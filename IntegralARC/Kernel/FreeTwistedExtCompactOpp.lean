/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Kernel.FreeTwistedExtCompact

/-! # Opposite compact localization preservation for `sqzToFreeExt`

Proves `sqzToFreeExt_compactLocalization_opp`: the graded opposite `oppHom ψ` of
`ψ := sqzToFreeExt …` is a compact localization whenever `oppHom φ` is (and `S` is homotopically
projective over `R`). We construct the canonical graded enveloping-algebra isomorphism
`envOpp A : (Env.E A).Hom (Env.E (oppAlgebra A))`, pass `GradedVertexBasis` and `FreeExtData` to
the graded opposite, build mutually inverse `AntiHom` pairs for the twisted square-zero extensions
and twisted free extensions, and apply `AntiHom.Inverse.localization` to
`sqzToFreeExt_compactLocalization`.
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule
  DifferentialGraded.Bimodule MulOpposite IntegralARC.Lift IntegralARC.Line
open scoped BigOperators DirectSum

variable {R : Type} [CommRing R]

/-! ## Enveloping-algebra swap `envOpp` -/

private lemma rev_one (A : DifferentialGradedAlgebra.{0, 0} R) : rev A 1 = 1 := Env.lo_one A

def envOppLin (A : DifferentialGradedAlgebra.{0, 0} R) :
    (Env.E A).A →ₗ[R] (Env.E (oppAlgebra A)).A :=
  Env.liftE A
    ((DirectSum.toModule R ℤ (A.A →ₗ[R] (Env.E (oppAlgebra A)).A) fun p ↦
      { toFun := fun r ↦
          { toFun := fun s ↦ Env.pt (oppAlgebra A) (rev A (Env.tw A p s)) (rev A r.1)
            map_add' := fun _ _ ↦ by simp only [map_add, Env.pt_add_left]
            map_smul' := fun c _ ↦ by simp only [map_smul, RingHom.id_apply, Env.pt_smul_left] }
        map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
          simp only [Submodule.coe_add, map_add, Env.pt_add_right, LinearMap.add_apply,
            LinearMap.coe_mk, AddHom.coe_mk]
        map_smul' := fun c _ ↦ LinearMap.ext fun _ ↦ by
          simp only [SetLike.val_smul, map_smul, Env.pt_smul_right, LinearMap.smul_apply,
            LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply] }).comp
      (DirectSum.decomposeLinearEquiv A.grading).toLinearMap)

private lemma envOppLin_pt_of_mem (A : DifferentialGradedAlgebra.{0, 0} R) {p q : ℤ} {r s : A.A}
    (hr : r ∈ A.grading p) (hs : s ∈ A.grading q) :
    envOppLin A (Env.pt A r s) =
      ((p * q).negOnePow : ℤ) • Env.pt (oppAlgebra A) (rev A s) (rev A r) := by
  dsimp only [envOppLin]
  rw [Env.liftE_pt]
  change (DirectSum.toModule R ℤ (A.A →ₗ[R] (Env.E (oppAlgebra A)).A) _ (DirectSum.decompose A.grading r)) s = _
  rw [DirectSum.decompose_of_mem A.grading hr,
    show DirectSum.of (fun i ↦ A.grading i) p ⟨r, hr⟩ =
      DirectSum.lof R ℤ (fun i ↦ A.grading i) p ⟨r, hr⟩ from rfl,
    DirectSum.toModule_lof]
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [Env.tw_of_mem A p hs, map_zsmul, Env.pt_zsmul_left, mul_comm q p]

private lemma envOppLin_pt_zero_left (A : DifferentialGradedAlgebra.{0, 0} R) {r : A.A}
    (hr : r ∈ A.grading 0) (s : A.A) :
    envOppLin A (Env.pt A r s) = Env.pt (oppAlgebra A) (rev A s) (rev A r) := by
  induction s using DirectSum.Decomposition.inductionOn A.grading with
  | zero => simp [Env.pt_zero_right, Env.pt_zero_left]
  | add _ _ h1 h2 => simp only [Env.pt_add_right, map_add, Env.pt_add_left, h1, h2]
  | @homogeneous q s =>
    rw [envOppLin_pt_of_mem A hr s.2, zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul]

private lemma envOppLin_pt_zero_right (A : DifferentialGradedAlgebra.{0, 0} R) (r : A.A) {s : A.A}
    (hs : s ∈ A.grading 0) :
    envOppLin A (Env.pt A r s) = Env.pt (oppAlgebra A) (rev A s) (rev A r) := by
  induction r using DirectSum.Decomposition.inductionOn A.grading with
  | zero => simp [Env.pt_zero_left, Env.pt_zero_right]
  | add _ _ h1 h2 => simp only [Env.pt_add_left, map_add, Env.pt_add_right, h1, h2]
  | @homogeneous p r =>
    rw [envOppLin_pt_of_mem A r.2 hs, mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul]

/-- Canonical strict DG algebra homomorphism `Aᵉ ⟶ (Aᵒᵖ)ᵉ`, swapping tensor factors with the
Koszul sign `(-1)^{|r| |s|}`. -/
def envOpp (A : DifferentialGradedAlgebra.{0, 0} R) :
    (Env.E A).Hom (Env.E (oppAlgebra A)) where
  toAlgebraHom := AlgHom.ofLinearMap (envOppLin A)
    (by
      rw [← Env.pt_one_one A, envOppLin_pt_of_mem A SetLike.GradedOne.one_mem SetLike.GradedOne.one_mem,
        mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul, rev_one A, Env.pt_one_one])
    fun x y ↦ by
      induction x using Env.induction_pt A generalizing y with
      | h0 => simp [zero_mul]
      | hadd _ _ h1 h2 => simp only [add_mul, map_add, h1, h2]
      | hpt p q r s hr hs =>
      induction y using Env.induction_pt A with
      | h0 => simp [mul_zero]
      | hadd _ _ h1 h2 => simp only [mul_add, map_add, h1, h2]
      | hpt p' q' r' s' hr' hs' =>
        have h1 : rev A s' * rev A s = (q * q').negOnePow • rev A (s * s') := rev_mul A hs hs'
        have h2 : rev A r * rev A r' = (p' * p).negOnePow • rev A (r' * r) := rev_mul A hr' hr
        rw [Env.pt_mul A hr hs hr' hs', Units.smul_def, map_zsmul,
          envOppLin_pt_of_mem A (SetLike.mul_mem_graded hr' hr) (SetLike.mul_mem_graded hs hs'),
          envOppLin_pt_of_mem A hr hs, envOppLin_pt_of_mem A hr' hs',
          smul_mul_assoc, mul_smul_comm,
          Env.pt_mul (oppAlgebra A) ((rev_mem A q s).mpr hs) ((rev_mem A p r).mpr hr)
            ((rev_mem A q' s').mpr hs') ((rev_mem A p' r').mpr hr'),
          h1, h2, Units.smul_def (q * q').negOnePow, Units.smul_def (p' * p).negOnePow,
          Env.pt_zsmul_left, Env.pt_zsmul_right]
        simp only [Units.smul_def, smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
        exact congrArg (· • _) (env_negOnePow_val_eq ⟨q * p' - q * q', by ring⟩)
  map_grading m x hx := by
    change x ∈ DifferentialGradedAlgebra.tensorProductGrading (oppAlgebra A) A m at hx
    refine Submodule.span_induction
      (p := fun z _ ↦ envOppLin A z ∈ (Env.E (oppAlgebra A)).grading m)
      ?_ (by simp) (fun _ _ _ _ h1 h2 ↦ by rw [map_add]; exact add_mem h1 h2)
      (fun c _ _ h ↦ by rw [map_smul]; exact Submodule.smul_mem _ c h) hx
    rintro _ ⟨p, q, r', s, hr', hs, hpq, rfl⟩
    obtain ⟨r, rfl⟩ := (Env.lo A).surjective r'
    have hr : r ∈ A.grading p := by
      have := ((opposite R A).mem_grading_iff p (Env.lo A r)).mp hr'
      rwa [Env.equiv_lo] at this
    change envOppLin A (Env.pt A r s) ∈ _
    rw [envOppLin_pt_of_mem A hr hs]
    refine Submodule.smul_of_tower_mem _ _ ?_
    exact (show q + p = m by omega) ▸
      Env.pt_mem (oppAlgebra A) ((rev_mem A q s).mpr hs) ((rev_mem A p r).mpr hr)
  map_d x := by
    induction x using Env.induction_pt A with
    | h0 => simp
    | hadd _ _ h1 h2 => simp only [map_add] at *; rw [h1, h2]
    | hpt p q r s hr hs =>
      change envOppLin A ((Env.E A).d (Env.pt A r s)) = (Env.E (oppAlgebra A)).d (envOppLin A (Env.pt A r s))
      rw [Env.pt_d A hr s, map_add, map_zsmul, envOppLin_pt_of_mem A hr hs, map_zsmul,
        Env.pt_d (oppAlgebra A) ((rev_mem A q s).mpr hs) (rev A r),
        envOppLin_pt_of_mem A (A.d_mem p r hr) hs, envOppLin_pt_of_mem A hr (A.d_mem q s hs),
        ← rev_d A r, ← rev_d A s, smul_add, smul_smul, smul_smul,
        ← Units.val_mul, ← Units.val_mul, ← Int.negOnePow_add, ← Int.negOnePow_add,
        add_comm]
      congr 1
      · exact congrArg (· • _) (env_negOnePow_val_eq ⟨p, by ring⟩)
      · exact congrArg (· • _) (env_negOnePow_val_eq ⟨0, by ring⟩)

lemma rev_envAct (A : DifferentialGradedAlgebra.{0, 0} R) {d : ℤ} {w : A.A} (hw : w ∈ A.grading d)
    (u : (Env.E A).A) :
    rev A (envAct A d w u) = envAct (oppAlgebra A) d (rev A w) ((envOpp A).toAlgebraHom u) := by
  induction u using Env.induction_pt A with
  | h0 => simp
  | hadd _ _ h1 h2 => simp only [map_add, h1, h2]
  | hpt p q r s hr hs =>
    change rev A (envAct A d w (Env.pt A r s)) =
      envAct (oppAlgebra A) d (rev A w) (envOppLin A (Env.pt A r s))
    rw [envAct_pt_of_mem A d w hr s, envOppLin_pt_of_mem A hr hs, map_zsmul, map_zsmul,
      envAct_pt_of_mem (oppAlgebra A) d (rev A w) ((rev_mem A q s).mpr hs) (rev A r),
      rev_mul A hw hs, smul_mul_assoc, rev_mul A hr (SetLike.mul_mem_graded hw hs)]
    simp only [Units.smul_def, smul_smul, ← Units.val_mul, ← Int.negOnePow_add, mul_assoc]
    exact congrArg (· • _) (env_negOnePow_val_eq ⟨-(p * q + q * d), by ring⟩)

lemma envOpp_comp_envMap {A B : DifferentialGradedAlgebra.{0, 0} R} (φ : A.Hom B) :
    (envOpp B).comp (envMap φ) = (envMap (DifferentialGradedAlgebra.oppHom φ)).comp (envOpp A) := by
  apply dgaHom_ext; intro x
  induction x using Env.induction_pt A with
  | h0 => simp
  | hadd _ _ h1 h2 => simp only [map_add] at *; rw [h1, h2]
  | hpt p q r s hr hs =>
    change envOppLin B ((envMap φ).toAlgebraHom (Env.pt A r s)) =
      (envMap (DifferentialGradedAlgebra.oppHom φ)).toAlgebraHom (envOppLin A (Env.pt A r s))
    rw [envMap_pt, envOppLin_pt_of_mem B (φ.map_grading p r hr) (φ.map_grading q s hs),
      envOppLin_pt_of_mem A hr hs, map_zsmul, envMap_pt]
    congr 1
    have hrev : ∀ a : A.A, (DifferentialGradedAlgebra.oppHom φ).toAlgebraHom (rev A a) =
        rev B (φ.toAlgebraHom a) := fun a ↦ by
      change rev B (φ.toAlgebraHom ((rev A).symm (rev A a))) = _; rw [LinearEquiv.symm_apply_apply]
    rw [hrev r, hrev s]

lemma envOpp_inv_left (A : DifferentialGradedAlgebra.{0, 0} R) :
    ((envMap (oppOppInv A)).comp (envOpp (oppAlgebra A))).comp (envOpp A) = (Env.E A).idHom := by
  apply dgaHom_ext; intro x
  induction x using Env.induction_pt A with
  | h0 => simp
  | hadd _ _ h1 h2 => simp only [map_add] at *; rw [h1, h2]
  | hpt p q r s hr hs =>
    change (envMap (oppOppInv A)).toAlgebraHom (envOppLin (oppAlgebra A) (envOppLin A (Env.pt A r s))) =
      Env.pt A r s
    rw [envOppLin_pt_of_mem A hr hs, map_zsmul,
      envOppLin_pt_of_mem (oppAlgebra A) ((rev_mem A q s).mpr hs) ((rev_mem A p r).mpr hr),
      map_zsmul, map_zsmul, envMap_pt, oppOppInv_apply, oppOppInv_apply, smul_smul, mul_comm q p,
      fte_negOnePow_sq, one_smul]

lemma envOpp_inv_right (A : DifferentialGradedAlgebra.{0, 0} R) :
    (envOpp A).comp ((envMap (oppOppInv A)).comp (envOpp (oppAlgebra A))) = (Env.E (oppAlgebra A)).idHom := by
  apply dgaHom_ext; intro x
  induction x using Env.induction_pt (oppAlgebra A) with
  | h0 => simp
  | hadd _ _ h1 h2 => simp only [map_add] at *; rw [h1, h2]
  | hpt p q r' s' hr' hs' =>
    obtain ⟨r, rfl⟩ := (rev A).surjective r'
    obtain ⟨s, rfl⟩ := (rev A).surjective s'
    have hr : r ∈ A.grading p := (rev_mem A p r).mp hr'
    have hs : s ∈ A.grading q := (rev_mem A q s).mp hs'
    change envOppLin A ((envMap (oppOppInv A)).toAlgebraHom
        (envOppLin (oppAlgebra A) (Env.pt (oppAlgebra A) (rev A r) (rev A s)))) = _
    rw [envOppLin_pt_of_mem (oppAlgebra A) hr' hs', map_zsmul, envMap_pt,
      oppOppInv_apply, oppOppInv_apply, map_zsmul, envOppLin_pt_of_mem A hs hr,
      smul_smul, mul_comm q p, fte_negOnePow_sq, one_smul]
    rfl

lemma envOpp_comp_oppOppInv (A : DifferentialGradedAlgebra.{0, 0} R) :
    (envOpp (oppAlgebra A)).comp (envOpp A) = envMap (AntiHom.doubleRev A) := by
  apply dgaHom_ext; intro x
  induction x using Env.induction_pt A with
  | h0 => simp
  | hadd _ _ h1 h2 => simp only [map_add] at *; rw [h1, h2]
  | hpt p q r s hr hs =>
    change envOppLin (oppAlgebra A) (envOppLin A (Env.pt A r s)) =
      (envMap (AntiHom.doubleRev A)).toAlgebraHom (Env.pt A r s)
    rw [envOppLin_pt_of_mem A hr hs, map_zsmul,
      envOppLin_pt_of_mem (oppAlgebra A) ((rev_mem A q s).mpr hs) ((rev_mem A p r).mpr hr),
      smul_smul, mul_comm q p, fte_negOnePow_sq, one_smul, envMap_pt]
    rfl

/-! ## Opposite `GradedVertexBasis` and `FreeExtData` -/

/-- Graded opposite of a `GradedVertexBasis`, reversing vertex indices via `Fin.rev`. -/
def GradedVertexBasis.opp {S : DifferentialGradedAlgebra.{0, 0} R} {n : ℕ} {β : Type}
    (BS : GradedVertexBasis S n β) : GradedVertexBasis (oppAlgebra S) n β where
  idem v := rev S (BS.idem v.rev)
  idem_mem v := (rev_mem S 0 _).mpr (BS.idem_mem v.rev)
  idem_mul u v := by
    rw [rev_mul_right S (BS.idem_mem u.rev), BS.idem_mul v.rev u.rev]
    by_cases h : u = v
    · subst h; simp
    · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h (Fin.rev_inj.mp h').symm), map_zero]
  idem_d v := by rw [← rev_d S, BS.idem_d, map_zero]
  idem_sum := by
    rw [← map_sum, show ∑ v : Fin n, BS.idem v.rev = ∑ v : Fin n, BS.idem (Fin.revPerm v) from rfl,
      Equiv.sum_comp Fin.revPerm BS.idem, BS.idem_sum]; exact Env.lo_one S
  basis := BS.basis.map (rev S)
  bDeg := BS.bDeg
  bLeft b := (BS.bRight b).rev
  bRight b := (BS.bLeft b).rev
  basis_mem b := (rev_mem S _ _).mpr (BS.basis_mem b)
  basis_left b := by
    change rev S (BS.idem (BS.bRight b).rev.rev) * rev S (BS.basis b) = rev S (BS.basis b)
    rw [Fin.rev_rev, rev_mul_right S (BS.idem_mem _), BS.basis_right]
  basis_right b := by
    change rev S (BS.basis b) * rev S (BS.idem (BS.bLeft b).rev.rev) = rev S (BS.basis b)
    rw [Fin.rev_rev, rev_mul_left S (BS.idem_mem _), BS.basis_left]

/-- Graded opposite of `FreeExtData`, pushed forward along `envOpp`. -/
def FreeExtData.opp {S : DifferentialGradedAlgebra.{0, 0} R} {n : ℕ}
    {idem : Fin n → S.A} {ι : Type} [Fintype ι] [DecidableEq ι]
    (hS_m : ∀ v, idem v ∈ S.grading 0) (F : FreeExtData S idem ι) :
    FreeExtData (oppAlgebra S) (fun v ↦ rev S (idem v.rev)) ι where
  K := TwistCol.push (envOpp S) F.K
  vL i := (F.vR i).rev
  vR i := (F.vL i).rev
  f_eq i := by
    change (envOpp S).toAlgebraHom (F.K.f i) = _
    rw [F.f_eq i, Fin.rev_rev, Fin.rev_rev]
    exact envOppLin_pt_zero_left S (hS_m _) _
  ω i := rev S (F.ω i)
  ω_mem i := (rev_mem S _ _).mpr (F.ω_mem i)
  ω_left i := by
    rw [Fin.rev_rev, rev_mul_right S (hS_m _), F.ω_right]
  ω_right i := by
    rw [Fin.rev_rev, rev_mul_left S (hS_m _), F.ω_left]
  ω_d i := by
    change (oppAlgebra S).d (rev S (F.ω i)) +
      ∑ j, envAct (oppAlgebra S) (F.K.deg j + 1) (rev S (F.ω j)) ((envOpp S).toAlgebraHom (F.K.δ j i)) = 0
    rw [← rev_d S, Finset.sum_congr rfl fun j _ ↦ (rev_envAct S (F.ω_mem j) (F.K.δ j i)).symm,
      ← map_sum, ← map_add, F.ω_d i, map_zero]

/-! ## Main theorem: `sqzToFreeExt_compactLocalization_opp` -/

/-- **Opposite compact localization preservation**: `oppHom (sqzToFreeExt …)` preserves
`CompactLocalization` whenever `oppHom φ` is a compact localization and `S` is homotopically
projective over `R`. -/
theorem sqzToFreeExt_compactLocalization_opp (C : FiniteDirectedDGA R)
    {S : DifferentialGradedAlgebra.{0, 0} R} {β : Type}
    (BS : GradedVertexBasis S C.numVertices β)
    (hS_kproj : kProj (groundDGA R) (restrictScalars (baseHom S) (regularModule S)))
    (φ : C.toDGA.Hom S) (hφ_idem : ∀ v, φ.toAlgebraHom (C.idem v) = BS.idem v)
    (hφ_opp : CompactLocalization (DifferentialGradedAlgebra.oppHom φ))
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (F_C : FreeExtData C.toDGA C.idem ι)
    (wt : ι → ℕ) (hwt : ∀ j i, F_C.K.δ j i ≠ 0 → wt j < wt i)
    (hsq : ∀ i j (c : C.toDGA.A), C.idem (F_C.vR i) * c * C.idem (F_C.vL j) = 0)
    (d : SquareZeroExtCarrier C.toDGA (bimOf (TwistCol.module F_C.K)) →ₗ[R]
      SquareZeroExtCarrier C.toDGA (bimOf (TwistCol.module F_C.K)))
    (hd_fst : ∀ x, (d x).fst =
      C.toDGA.d x.fst + ∑ i, envAct C.toDGA (F_C.K.deg i + 1) (F_C.ω i) (TwistCol.ent F_C.K x.snd i))
    (hd_snd : ∀ x, (d x).snd = (bimOf (TwistCol.module F_C.K)).rightModule.d x.snd)
    (hd_sq : d.comp d = 0)
    (hd_mem : ∀ m x, x ∈ SquareZeroExtCarrier.grading C.toDGA (bimOf (TwistCol.module F_C.K)) m →
      d x ∈ SquareZeroExtCarrier.grading C.toDGA (bimOf (TwistCol.module F_C.K)) (m + 1))
    (hd_leib : ∀ m p x y,
      x ∈ SquareZeroExtCarrier.grading C.toDGA (bimOf (TwistCol.module F_C.K)) m →
      y ∈ SquareZeroExtCarrier.grading C.toDGA (bimOf (TwistCol.module F_C.K)) p →
      d (x * y) = d x * y + (m.negOnePow : ℤ) • (x * d y)) :
    CompactLocalization (DifferentialGradedAlgebra.oppHom
      (sqzToFreeExt F_C BS φ hφ_idem hsq d hd_fst hd_snd hd_sq hd_mem hd_leib)) := by
  let C' := C.oppFD
  let S' := oppAlgebra S
  let BS' := BS.opp
  let φ' : C'.toDGA.Hom S' := DifferentialGradedAlgebra.oppHom φ
  have hφ'_idem : ∀ v, φ'.toAlgebraHom (C'.idem v) = BS'.idem v := fun v ↦ by
    change rev S (φ.toAlgebraHom ((rev C.toDGA).symm (rev C.toDGA (C.idem v.rev)))) = rev S (BS.idem v.rev)
    rw [LinearEquiv.symm_apply_apply, hφ_idem]
  let F_C' : FreeExtData C'.toDGA C'.idem ι := F_C.opp C.idem_deg0
  let F_S := F_C.push φ hφ_idem
  let F_S' := F_C'.push φ' hφ'_idem
  have hwt' : ∀ j i, F_C'.K.δ j i ≠ 0 → wt j < wt i := fun j i h ↦
    hwt j i fun h0 ↦ h (by change (envOpp C.toDGA).toAlgebraHom (F_C.K.δ j i) = 0; rw [h0, map_zero])
  have hsq' : ∀ i j (c' : C'.toDGA.A), C'.idem (F_C'.vR i) * c' * C'.idem (F_C'.vL j) = 0 := fun i j c' ↦ by
    obtain ⟨c, rfl⟩ := (rev C.toDGA).surjective c'
    change rev C.toDGA (C.idem (F_C.vL i).rev.rev) * rev C.toDGA c *
      rev C.toDGA (C.idem (F_C.vR j).rev.rev) = 0
    rw [Fin.rev_rev, Fin.rev_rev, rev_mul_right C.toDGA (C.idem_deg0 _),
      rev_mul_left C.toDGA (C.idem_deg0 _), ← mul_assoc, hsq j i c, map_zero]
  let J := bimOf (TwistCol.module F_C.K)
  let J' := bimOf (TwistCol.module F_C'.K)
  let envInv : (Env.E C'.toDGA).Hom (Env.E C.toDGA) :=
    (envMap (oppOppInv C.toDGA)).comp (envOpp C'.toDGA)
  have hinvL : ∀ u, envInv.toAlgebraHom ((envOpp C.toDGA).toAlgebraHom u) = u := fun u ↦
    congrArg (fun f : (Env.E C.toDGA).Hom (Env.E C.toDGA) ↦ f.toAlgebraHom u) (envOpp_inv_left C.toDGA)
  have hinvR : ∀ u', (envOpp C.toDGA).toAlgebraHom (envInv.toAlgebraHom u') = u' := fun u' ↦
    congrArg (fun f : (Env.E C'.toDGA).Hom (Env.E C'.toDGA) ↦ f.toAlgebraHom u') (envOpp_inv_right C.toDGA)
  let eK : J.rightModule.M ≃ₗ[R] J'.rightModule.M :=
    { toFun := fun k ↦ (⟨fun i ↦ (envOpp C.toDGA).toAlgebraHom (TwistCol.ent F_C.K k i), fun i ↦ by
        change (envOpp C.toDGA).toAlgebraHom (F_C.K.f i) * _ = _
        rw [← map_mul, TwistCol.f_ent]⟩ : TwistCol.sub F_C'.K)
      invFun := fun k' ↦ (⟨fun i ↦ envInv.toAlgebraHom (TwistCol.ent F_C'.K k' i), fun i ↦ by
        rw [← hinvL (F_C.K.f i), ← map_mul]
        exact congrArg envInv.toAlgebraHom (TwistCol.f_ent F_C'.K k' i)⟩ : TwistCol.sub F_C.K)
      left_inv := fun k ↦ TwistCol.ent_ext F_C.K (funext fun i ↦ hinvL _)
      right_inv := fun k' ↦ TwistCol.ent_ext F_C'.K (funext fun i ↦ hinvR _)
      map_add' := fun _ _ ↦ TwistCol.ent_ext F_C'.K (funext fun i ↦ map_add (envOpp C.toDGA).toAlgebraHom _ _)
      map_smul' := fun r _ ↦ TwistCol.ent_ext F_C'.K (funext fun i ↦ map_smul (envOpp C.toDGA).toAlgebraHom r _) }
  let eB : SquareZeroExtCarrier C.toDGA J ≃ₗ[R] SquareZeroExtCarrier C'.toDGA J' :=
    { toFun := fun x ↦ ⟨rev C.toDGA x.fst, eK x.snd⟩
      invFun := fun y ↦ ⟨(rev C.toDGA).symm y.fst, eK.symm y.snd⟩
      left_inv := fun x ↦ SquareZeroExtCarrier.ext ((rev C.toDGA).symm_apply_apply _) (eK.symm_apply_apply _)
      right_inv := fun y ↦ SquareZeroExtCarrier.ext ((rev C.toDGA).apply_symm_apply _) (eK.apply_symm_apply _)
      map_add' := fun _ _ ↦ SquareZeroExtCarrier.ext (map_add _ _ _) (map_add _ _ _)
      map_smul' := fun r _ ↦ SquareZeroExtCarrier.ext (map_smul _ r _) (map_smul _ r _) }
  have heB_mem : ∀ m x, x ∈ SquareZeroExtCarrier.grading C.toDGA J m ↔
      eB x ∈ SquareZeroExtCarrier.grading C'.toDGA J' m := fun m x ↦ by
    constructor
    · rintro ⟨hc, hk⟩
      exact ⟨(rev_mem C.toDGA m _).mpr hc, fun i ↦ (envOpp C.toDGA).map_grading (m - F_C.K.deg i) _ (hk i)⟩
    · rintro ⟨hc, hk⟩
      refine ⟨(rev_mem C.toDGA m _).mp hc, fun i ↦ ?_⟩
      change TwistCol.ent F_C.K x.snd i ∈ (Env.E C.toDGA).grading (m - F_C.K.deg i)
      rw [← hinvL (TwistCol.ent F_C.K x.snd i)]
      exact envInv.map_grading (m - F_C.K.deg i) _ (hk i)
  have heB_mul : ∀ p q x y,
      x ∈ SquareZeroExtCarrier.grading C.toDGA J p →
      y ∈ SquareZeroExtCarrier.grading C.toDGA J q →
      eB (x * y) = ((p * q).negOnePow : ℤ) • (eB y * eB x) := by
    intro p q ⟨c₁, k₁⟩ ⟨c₂, k₂⟩ ⟨hc₁, hk₁⟩ ⟨hc₂, hk₂⟩
    apply SquareZeroExtCarrier.ext
    · change rev C.toDGA (c₁ * c₂) = ((p * q).negOnePow : ℤ) • (rev C.toDGA c₂ * rev C.toDGA c₁)
      rw [rev_mul C.toDGA hc₁ hc₂, Units.smul_def, smul_smul, fte_negOnePow_sq, one_smul]
    · apply TwistCol.ent_ext F_C'.K; funext i
      rw [show TwistCol.ent F_C'.K (eB ({ fst := c₁, snd := k₁ } * { fst := c₂, snd := k₂ })).snd i =
          (envOpp C.toDGA).toAlgebraHom (TwistCol.ent F_C.K (SquareZeroExtCarrier.leftAct (J := J) c₁ k₂) i +
            TwistCol.ent F_C.K (J.rightModule.rmodule.toSMul.smul (op c₂) k₁) i) from
          congrArg (envOpp C.toDGA).toAlgebraHom (by
            change TwistCol.ent F_C.K (({ fst := c₁, snd := k₁ } * { fst := c₂, snd := k₂ } : SquareZeroExtCarrier C.toDGA J).snd) i = _
            rw [SquareZeroExtCarrier.mul_snd]; rfl)]
      rw [show TwistCol.ent F_C'.K ((((p * q).negOnePow : ℤ) • (eB { fst := c₂, snd := k₂ } * eB { fst := c₁, snd := k₁ })).snd) i =
          ((p * q).negOnePow : ℤ) • (TwistCol.ent F_C'.K (SquareZeroExtCarrier.leftAct (J := J') (rev C.toDGA c₂) (eK k₁)) i +
            TwistCol.ent F_C'.K (J'.rightModule.rmodule.toSMul.smul (op (rev C.toDGA c₁)) (eK k₂)) i) from by
          have hz : TwistCol.ent F_C'.K ((((p * q).negOnePow : ℤ) • (eB { fst := c₂, snd := k₂ } * eB { fst := c₁, snd := k₁ })).snd) i =
              ((p * q).negOnePow : ℤ) • TwistCol.ent F_C'.K (eB { fst := c₂, snd := k₂ } * eB { fst := c₁, snd := k₁ }).snd i := rfl
          rw [hz, SquareZeroExtCarrier.mul_snd]; rfl]
      have hL1 : TwistCol.ent F_C.K (SquareZeroExtCarrier.leftAct (J := J) c₁ k₂) i =
          ((p * q).negOnePow : ℤ) • (TwistCol.ent F_C.K k₂ i * Env.pt C.toDGA c₁ 1) := by
        rw [show SquareZeroExtCarrier.leftAct (J := J) c₁ k₂ =
            leftActionTotal C.toDGA C.toDGA J.rightModule J.leftAction.val c₁ k₂ from rfl,
          bimOf_leftAction (TwistCol.module F_C.K) ⟨c₁, hc₁⟩ hk₂]; rfl
      have hR1 : TwistCol.ent F_C.K (J.rightModule.rmodule.toSMul.smul (op c₂) k₁) i =
          TwistCol.ent F_C.K k₁ i * Env.pt C.toDGA 1 c₂ :=
        congrArg (fun k ↦ TwistCol.ent F_C.K k i) (bimOf_rightMul (TwistCol.module F_C.K) c₂ k₁)
      have hL2 : TwistCol.ent F_C'.K (SquareZeroExtCarrier.leftAct (J := J') (rev C.toDGA c₂) (eK k₁)) i =
          ((q * p).negOnePow : ℤ) • (TwistCol.ent F_C'.K (eK k₁) i * Env.pt C'.toDGA (rev C.toDGA c₂) 1) := by
        have hk₁' : eK k₁ ∈ J'.rightModule.grading p :=
          fun j ↦ (envOpp C.toDGA).map_grading (p - F_C.K.deg j) _ (hk₁ j)
        rw [show SquareZeroExtCarrier.leftAct (J := J') (rev C.toDGA c₂) (eK k₁) =
            leftActionTotal C'.toDGA C'.toDGA J'.rightModule J'.leftAction.val (rev C.toDGA c₂) (eK k₁) from rfl,
          bimOf_leftAction (TwistCol.module F_C'.K) ⟨rev C.toDGA c₂, (rev_mem C.toDGA q _).mpr hc₂⟩ hk₁']; rfl
      have hR2 : TwistCol.ent F_C'.K (J'.rightModule.rmodule.toSMul.smul (op (rev C.toDGA c₁)) (eK k₂)) i =
          TwistCol.ent F_C'.K (eK k₂) i * Env.pt C'.toDGA 1 (rev C.toDGA c₁) :=
        congrArg (fun k ↦ TwistCol.ent F_C'.K k i) (bimOf_rightMul (TwistCol.module F_C'.K) (rev C.toDGA c₁) (eK k₂))
      rw [hL1, hR1, hL2, hR2, map_add, map_zsmul, map_mul, map_mul,
        show (envOpp C.toDGA).toAlgebraHom (Env.pt C.toDGA c₁ 1) = Env.pt C'.toDGA 1 (rev C.toDGA c₁) from by
          rw [← Env.lo_one C.toDGA]; exact envOppLin_pt_zero_right C.toDGA c₁ SetLike.GradedOne.one_mem,
        show (envOpp C.toDGA).toAlgebraHom (Env.pt C.toDGA 1 c₂) = Env.pt C'.toDGA (rev C.toDGA c₂) 1 from by
          rw [← Env.lo_one C.toDGA]; exact envOppLin_pt_zero_left C.toDGA SetLike.GradedOne.one_mem c₂,
        smul_add, smul_smul, mul_comm q p, fte_negOnePow_sq, one_smul, add_comm]
      rfl
  let d' : SquareZeroExtCarrier C'.toDGA J' →ₗ[R] SquareZeroExtCarrier C'.toDGA J' :=
    eB.toLinearMap.comp (d.comp eB.symm.toLinearMap)
  have hd'_fst : ∀ y, (d' y).fst =
      C'.toDGA.d y.fst + ∑ i, envAct C'.toDGA (F_C'.K.deg i + 1) (F_C'.ω i) (TwistCol.ent F_C'.K y.snd i) := fun y ↦ by
    change rev C.toDGA (d (eB.symm y)).fst = _
    rw [hd_fst, map_add, map_sum, rev_d C.toDGA]
    change C'.toDGA.d (rev C.toDGA ((rev C.toDGA).symm y.fst)) + _ = _
    rw [(rev C.toDGA).apply_symm_apply]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [rev_envAct C.toDGA (F_C.ω_mem i)]
    exact congrArg (envAct C'.toDGA (F_C.K.deg i + 1) (rev C.toDGA (F_C.ω i))) (hinvR _)
  have hd'_snd : ∀ y, (d' y).snd = J'.rightModule.d y.snd := fun y ↦ by
    apply TwistCol.ent_ext F_C'.K; funext j
    change (envOpp C.toDGA).toAlgebraHom (TwistCol.ent F_C.K (d (eB.symm y)).snd j) =
      ∑ i, F_C'.K.δ j i * TwistCol.ent F_C'.K y.snd i + TwistCol.sgn F_C'.K j • (Env.E C'.toDGA).d (TwistCol.ent F_C'.K y.snd j)
    rw [hd_snd]
    have hed : TwistCol.ent F_C.K ((bimOf (TwistCol.module F_C.K)).rightModule.d (eB.symm y).snd) j =
        ∑ i, F_C.K.δ j i * TwistCol.ent F_C.K (eB.symm y).snd i +
          TwistCol.sgn F_C.K j • (Env.E C.toDGA).d (TwistCol.ent F_C.K (eB.symm y).snd j) :=
      TwistCol.ent_d F_C.K (eB.symm y).snd j
    rw [hed, map_add, map_sum, map_zsmul, (envOpp C.toDGA).map_d]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul]; exact congrArg (F_C'.K.δ j i * ·) (hinvR _)
    · exact congrArg (TwistCol.sgn F_C'.K j • (Env.E C'.toDGA).d ·) (hinvR _)
  have hd'_sq : d'.comp d' = 0 := LinearMap.ext fun y ↦ by
    change eB (d (eB.symm (eB (d (eB.symm y))))) = 0
    rw [eB.symm_apply_apply, show d (d (eB.symm y)) = 0 from LinearMap.congr_fun hd_sq _, map_zero]
  have hd'_mem : ∀ m y, y ∈ SquareZeroExtCarrier.grading C'.toDGA J' m →
      d' y ∈ SquareZeroExtCarrier.grading C'.toDGA J' (m + 1) := fun m y hy ↦ by
    apply (heB_mem (m + 1) (d (eB.symm y))).mp
    exact hd_mem m (eB.symm y) ((heB_mem m (eB.symm y)).mpr (by simpa using hy))
  have hd'_leib : ∀ p q y₁ y₂,
      y₁ ∈ SquareZeroExtCarrier.grading C'.toDGA J' p →
      y₂ ∈ SquareZeroExtCarrier.grading C'.toDGA J' q →
      d' (y₁ * y₂) = d' y₁ * y₂ + (p.negOnePow : ℤ) • (y₁ * d' y₂) := by
    intro p q y₁ y₂ hy₁ hy₂
    have hx₁ : eB.symm y₁ ∈ SquareZeroExtCarrier.grading C.toDGA J p := (heB_mem p _).mpr (by simpa using hy₁)
    have hx₂ : eB.symm y₂ ∈ SquareZeroExtCarrier.grading C.toDGA J q := (heB_mem q _).mpr (by simpa using hy₂)
    have hmul : y₁ * y₂ = ((q * p).negOnePow : ℤ) • eB (eB.symm y₂ * eB.symm y₁) := by
      rw [heB_mul q p _ _ hx₂ hx₁, eB.apply_symm_apply, eB.apply_symm_apply, smul_smul, fte_negOnePow_sq, one_smul]
    rw [hmul, map_zsmul]
    change ((q * p).negOnePow : ℤ) • eB (d (eB.symm (eB (eB.symm y₂ * eB.symm y₁)))) = _
    rw [eB.symm_apply_apply, hd_leib q p _ _ hx₂ hx₁, map_add, map_zsmul,
      heB_mul (q + 1) p _ _ (hd_mem q _ hx₂) hx₁, heB_mul q (p + 1) _ _ hx₂ (hd_mem p _ hx₁),
      eB.apply_symm_apply, eB.apply_symm_apply, smul_add, smul_smul, smul_smul, smul_smul,
      add_comm]
    simp only [← Units.val_mul, ← Int.negOnePow_add]
    congr 1
    · rw [show ((q * p + q + q * (p + 1)).negOnePow : ℤ) = 1 from
        (show ((q * p + q + q * (p + 1)).negOnePow : ℤ) = ((0 : ℤ).negOnePow : ℤ) from
          env_negOnePow_val_eq ⟨q * p + q, by ring⟩).trans (by simp), one_zsmul]; rfl
    · exact congrArg (fun c : ℤ ↦ c • _) (env_negOnePow_val_eq ⟨q * p, by ring⟩)
  let B := twistedSqzDGA F_C d hd_sq hd_mem hd_leib
  let B' := twistedSqzDGA F_C' d' hd'_sq hd'_mem hd'_leib
  let T := freeExtDGA BS F_S
  let T' := freeExtDGA BS' F_S'
  let aB : AntiHom B B' :=
    { hom :=
        { toAlgebraHom := AlgHom.ofLinearMap ((rev B').toLinearMap.comp eB.toLinearMap)
            (by
              change rev B' ⟨rev C.toDGA 1, eK 0⟩ = 1
              rw [rev_one C.toDGA, map_zero]; exact rev_one B')
            fun x y ↦ by
              induction x using DirectSum.Decomposition.inductionOn B.grading generalizing y with
              | zero => simp
              | add _ _ h1 h2 => simp only [add_mul, map_add, h1, h2]
              | @homogeneous p x =>
              induction y using DirectSum.Decomposition.inductionOn B.grading with
              | zero => simp
              | add _ _ h1 h2 => simp only [mul_add, map_add, h1, h2]
              | @homogeneous q y =>
                change rev B' (eB (x.1 * y.1)) = rev B' (eB x.1) * rev B' (eB y.1)
                rw [heB_mul p q _ _ x.2 y.2, map_zsmul,
                  rev_mul B' ((heB_mem q _).mp y.2) ((heB_mem p _).mp x.2),
                  Units.smul_def, mul_comm q p]
          map_grading := fun m x hx ↦ (rev_mem B' m _).mpr ((heB_mem m x).mp hx)
          map_d := fun x ↦ by
            change rev B' (eB (d x)) = (oppAlgebra B').d (rev B' (eB x))
            rw [← rev_d B']; change rev B' (eB (d x)) = rev B' (eB (d (eB.symm (eB x))))
            rw [eB.symm_apply_apply] } }
  let bB : AntiHom B' B :=
    { hom :=
        { toAlgebraHom := AlgHom.ofLinearMap ((rev B).toLinearMap.comp eB.symm.toLinearMap)
            (by
              change rev B ⟨(rev C.toDGA).symm 1, eK.symm 0⟩ = 1
              rw [show (rev C.toDGA).symm 1 = 1 from (opposite R C.toDGA).map_one, map_zero]; exact Env.lo_one B)
            fun x y ↦ by
              induction x using DirectSum.Decomposition.inductionOn B'.grading generalizing y with
              | zero => simp
              | add _ _ h1 h2 => simp only [add_mul, map_add, h1, h2]
              | @homogeneous p x =>
              induction y using DirectSum.Decomposition.inductionOn B'.grading with
              | zero => simp
              | add _ _ h1 h2 => simp only [mul_add, map_add, h1, h2]
              | @homogeneous q y =>
                have hx := (heB_mem p (eB.symm x.1)).mpr (by simpa using x.2)
                have hy := (heB_mem q (eB.symm y.1)).mpr (by simpa using y.2)
                have hxy : eB.symm (x.1 * y.1) = ((q * p).negOnePow : ℤ) • (eB.symm y.1 * eB.symm x.1) := by
                  apply eB.injective
                  rw [eB.apply_symm_apply, map_zsmul, heB_mul q p _ _ hy hx,
                    eB.apply_symm_apply, eB.apply_symm_apply, smul_smul, fte_negOnePow_sq, one_smul]
                change rev B (eB.symm (x.1 * y.1)) = rev B (eB.symm x.1) * rev B (eB.symm y.1)
                rw [hxy, map_zsmul, rev_mul B hy hx, Units.smul_def]
          map_grading := fun m y hy ↦ (rev_mem B m _).mpr ((heB_mem m (eB.symm y)).mpr (by simpa using hy))
          map_d := fun y ↦ by
            change rev B (eB.symm (eB (d (eB.symm y)))) = (oppAlgebra B).d (rev B (eB.symm y))
            rw [eB.symm_apply_apply, rev_d B] } }
  have hInvB : AntiHom.Inverse aB bB :=
    ⟨fun x ↦ by
      change (rev B).symm (rev B (eB.symm ((rev B').symm (rev B' (eB x))))) = x
      simp,
     fun y ↦ by
      change (rev B').symm (rev B' (eB ((rev B).symm (rev B (eB.symm y))))) = y
      simp⟩
  have hpush_comm : ∀ j i, (envMap φ').toAlgebraHom ((envOpp C.toDGA).toAlgebraHom (F_C.K.δ j i)) =
      (envOpp S).toAlgebraHom ((envMap φ).toAlgebraHom (F_C.K.δ j i)) := fun j i ↦
    (congrArg (fun f : (Env.E C.toDGA).Hom (Env.E S') ↦ f.toAlgebraHom (F_C.K.δ j i))
      (envOpp_comp_envMap φ)).symm
  let φ_T : S.Hom (oppAlgebra T') :=
    (DifferentialGradedAlgebra.oppHom (freeExtIncl BS' F_S')).comp (AntiHom.doubleRev S)
  have hφ_T : ∀ a : S.A, φ_T.toAlgebraHom a = rev T' ((freeExtIncl BS' F_S').toAlgebraHom (rev S a)) := fun a ↦
    ((AntiHom.ofRead (freeExtIncl BS' F_S')).apply a).trans (congrArg (rev T') (AntiHom.ofRead_val (freeExtIncl BS' F_S') a))
  let φ_T' : S'.Hom (oppAlgebra T) := DifferentialGradedAlgebra.oppHom (freeExtIncl BS F_S)
  have hφ_T' : ∀ a : S.A, φ_T'.toAlgebraHom (rev S a) = rev T ((freeExtIncl BS F_S).toAlgebraHom a) := fun a ↦ by
    change rev T ((freeExtIncl BS F_S).toAlgebraHom ((rev S).symm (rev S a))) = _
    rw [LinearEquiv.symm_apply_apply]
  have hφ'_rev : ∀ c : C.toDGA.A, φ'.toAlgebraHom (rev C.toDGA c) = rev S (φ.toAlgebraHom c) := fun c ↦ by
    change rev S (φ.toAlgebraHom ((rev C.toDGA).symm (rev C.toDGA c))) = _
    rw [LinearEquiv.symm_apply_apply]
  let aT : AntiHom T T' :=
    { hom := freeExtLift (B := BS) (F := F_S) φ_T (fun i ↦ rev T' (freeExtGen BS' F_S' i))
        (fun i ↦ (rev_mem T' _ _).mpr (freeExtGen_mem BS' F_S' i))
        (fun i ↦ by
          rw [hφ_T, rev_mul_right T' ((freeExtIncl BS' F_S').map_grading 0 _ ((rev_mem S 0 _).mpr (BS.idem_mem _)))]
          refine congrArg (rev T') ?_
          rw [show rev S (BS.idem (F_S.vL i)) = BS'.idem (F_S'.vR i) from by
            change rev S (BS.idem (F_C.vL i)) = rev S (BS.idem (F_C.vL i).rev.rev); rw [Fin.rev_rev]]
          exact freeExtGen_right BS' F_S' i)
        (fun i ↦ by
          rw [hφ_T, rev_mul_left T' ((freeExtIncl BS' F_S').map_grading 0 _ ((rev_mem S 0 _).mpr (BS.idem_mem _)))]
          refine congrArg (rev T') ?_
          rw [show rev S (BS.idem (F_S.vR i)) = BS'.idem (F_S'.vL i) from by
            change rev S (BS.idem (F_C.vR i)) = rev S (BS.idem (F_C.vR i).rev.rev); rw [Fin.rev_rev]]
          exact freeExtGen_left BS' F_S' i)
        (fun i ↦ by
          rw [← rev_d T', freeExtGen_d BS' F_S' i, map_add, map_sum, hφ_T]
          refine congrArg₂ (· + ·)
            (by change rev T' ((freeExtIncl BS' F_S').toAlgebraHom (φ'.toAlgebraHom (rev C.toDGA (F_C.ω i)))) = _; rw [hφ'_rev]; rfl)
            (Finset.sum_congr rfl fun j _ ↦ ?_)
          rw [rev_envAct T' (freeExtGen_mem BS' F_S' j)]
          congr 1
          have h1 := congrArg (fun f : (Env.E S').Hom (Env.E (oppAlgebra T')) ↦
              f.toAlgebraHom ((envMap φ').toAlgebraHom ((envOpp C.toDGA).toAlgebraHom (F_C.K.δ j i))))
            (envOpp_comp_envMap (freeExtIncl BS' F_S'))
          have h2 := congrArg (fun f : (Env.E C.toDGA).Hom (Env.E S') ↦ f.toAlgebraHom (F_C.K.δ j i))
            (envOpp_comp_envMap φ)
          have h3 := congrArg (fun f : (Env.E S).Hom (Env.E (oppAlgebra S')) ↦
              f.toAlgebraHom ((envMap φ).toAlgebraHom (F_C.K.δ j i)))
            (envOpp_comp_oppOppInv S)
          change ((envOpp T').comp (envMap (freeExtIncl BS' F_S'))).toAlgebraHom
              ((envMap φ').toAlgebraHom ((envOpp C.toDGA).toAlgebraHom (F_C.K.δ j i))) =
            (envMap ((DifferentialGradedAlgebra.oppHom (freeExtIncl BS' F_S')).comp (AntiHom.doubleRev S))).toAlgebraHom
              ((envMap φ).toAlgebraHom (F_C.K.δ j i))
          rw [h1, envMap_comp]
          change (envMap (DifferentialGradedAlgebra.oppHom (freeExtIncl BS' F_S'))).toAlgebraHom
              ((envOpp S').toAlgebraHom (((envMap φ').comp (envOpp C.toDGA)).toAlgebraHom (F_C.K.δ j i))) =
            (envMap (DifferentialGradedAlgebra.oppHom (freeExtIncl BS' F_S'))).toAlgebraHom
              ((envMap (AntiHom.doubleRev S)).toAlgebraHom ((envMap φ).toAlgebraHom (F_C.K.δ j i)))
          rw [← h2]
          change (envMap (DifferentialGradedAlgebra.oppHom (freeExtIncl BS' F_S'))).toAlgebraHom
              (((envOpp S').comp (envOpp S)).toAlgebraHom ((envMap φ).toAlgebraHom (F_C.K.δ j i))) = _
          rw [h3]) }
  let bT : AntiHom T' T :=
    { hom := freeExtLift (B := BS') (F := F_S') φ_T' (fun i ↦ rev T (freeExtGen BS F_S i))
        (fun i ↦ (rev_mem T _ _).mpr (freeExtGen_mem BS F_S i))
        (fun i ↦ by
          change φ_T'.toAlgebraHom (rev S (BS.idem (F_C.vR i).rev.rev)) * _ = _
          rw [Fin.rev_rev, hφ_T', rev_mul_right T ((freeExtIncl BS F_S).map_grading 0 _ (BS.idem_mem _))]
          exact congrArg (rev T) (freeExtGen_right BS F_S i))
        (fun i ↦ by
          change _ * φ_T'.toAlgebraHom (rev S (BS.idem (F_C.vL i).rev.rev)) = _
          rw [Fin.rev_rev, hφ_T', rev_mul_left T ((freeExtIncl BS F_S).map_grading 0 _ (BS.idem_mem _))]
          exact congrArg (rev T) (freeExtGen_left BS F_S i))
        (fun i ↦ by
          rw [← rev_d T, freeExtGen_d BS F_S i, map_add, map_sum]
          refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun j _ ↦ ?_)
          · change rev T ((freeExtIncl BS F_S).toAlgebraHom (φ.toAlgebraHom (F_C.ω i))) =
              φ_T'.toAlgebraHom (φ'.toAlgebraHom (rev C.toDGA (F_C.ω i)))
            rw [hφ'_rev, hφ_T']
          · rw [rev_envAct T (freeExtGen_mem BS F_S j)]
            congr 1
            have h1 := congrArg (fun f : (Env.E S).Hom (Env.E (oppAlgebra T)) ↦
                f.toAlgebraHom ((envMap φ).toAlgebraHom (F_C.K.δ j i)))
              (envOpp_comp_envMap (freeExtIncl BS F_S))
            exact h1.trans (by
              change (envMap φ_T').toAlgebraHom ((envOpp S).toAlgebraHom ((envMap φ).toAlgebraHom (F_C.K.δ j i))) =
                (envMap φ_T').toAlgebraHom ((envMap φ').toAlgebraHom ((envOpp C.toDGA).toAlgebraHom (F_C.K.δ j i)))
              rw [hpush_comm])) }
  have haT_incl : ∀ a : S.A, aT.val ((freeExtIncl BS F_S).toAlgebraHom a) =
      (freeExtIncl BS' F_S').toAlgebraHom (rev S a) := fun a ↦ by
    apply (rev T').injective; rw [← aT.apply]; dsimp only [aT]
    exact (freeExtLift_incl _ _ _ _ _ _ a).trans (hφ_T a)
  have haT_gen : ∀ i : ι, aT.val (freeExtGen BS F_S i) = freeExtGen BS' F_S' i := fun i ↦ by
    apply (rev T').injective; rw [← aT.apply]; dsimp only [aT]
    exact freeExtLift_gen _ _ _ _ _ _ i
  have hbT_incl : ∀ a : S.A, bT.val ((freeExtIncl BS' F_S').toAlgebraHom (rev S a)) =
      (freeExtIncl BS F_S).toAlgebraHom a := fun a ↦ by
    apply (rev T).injective; rw [← bT.apply]; dsimp only [bT]
    exact (freeExtLift_incl _ _ _ _ _ _ (rev S a)).trans (hφ_T' a)
  have hbT_gen : ∀ i : ι, bT.val (freeExtGen BS' F_S' i) = freeExtGen BS F_S i := fun i ↦ by
    apply (rev T).injective; rw [← bT.apply]; dsimp only [bT]
    exact freeExtLift_gen _ _ _ _ _ _ i
  have hInvT : AntiHom.Inverse aT bT := by
    have h1 : bT.read.comp aT.hom = T.idHom := by
      refine freeExtHom_ext (fun a ↦ ?_) (fun i ↦ ?_)
      · change bT.read.toAlgebraHom (aT.hom.toAlgebraHom ((freeExtIncl BS F_S).toAlgebraHom a)) = _
        rw [aT.apply, AntiHom.read_rev, haT_incl, hbT_incl]; rfl
      · change bT.read.toAlgebraHom (aT.hom.toAlgebraHom (freeExtGen BS F_S i)) = _
        rw [aT.apply, AntiHom.read_rev, haT_gen, hbT_gen]; rfl
    have h2 : aT.read.comp bT.hom = T'.idHom := by
      refine freeExtHom_ext (fun a' ↦ ?_) (fun i ↦ ?_)
      · obtain ⟨a, rfl⟩ := (rev S).surjective a'
        change aT.read.toAlgebraHom (bT.hom.toAlgebraHom ((freeExtIncl BS' F_S').toAlgebraHom (rev S a))) = _
        rw [bT.apply, AntiHom.read_rev, hbT_incl, haT_incl]; rfl
      · change aT.read.toAlgebraHom (bT.hom.toAlgebraHom (freeExtGen BS' F_S' i)) = _
        rw [bT.apply, AntiHom.read_rev, hbT_gen, haT_gen]; rfl
    exact ⟨fun x ↦ by
      have := congrArg (fun f : T.Hom T ↦ f.toAlgebraHom x) h1
      change bT.read.toAlgebraHom (aT.hom.toAlgebraHom x) = x at this
      rwa [aT.apply, AntiHom.read_rev] at this,
     fun y ↦ by
      have := congrArg (fun f : T'.Hom T' ↦ f.toAlgebraHom y) h2
      change aT.read.toAlgebraHom (bT.hom.toAlgebraHom y) = y at this
      rwa [bT.apply, AntiHom.read_rev] at this⟩
  let ψ := sqzToFreeExt F_C BS φ hφ_idem hsq d hd_fst hd_snd hd_sq hd_mem hd_leib
  let ψ' := sqzToFreeExt F_C' BS' φ' hφ'_idem hsq' d' hd'_fst hd'_snd hd'_sq hd'_mem hd'_leib
  refine hInvB.localization hInvT ψ ψ' (fun x ↦ ?_)
    (sqzToFreeExt_compactLocalization C' BS' (kProj_ground_opp hS_kproj) φ' hφ'_idem hφ_opp
      F_C' wt hwt' hsq' d' hd'_fst hd'_snd hd'_sq hd'_mem hd'_leib)
  have haB_val : aB.val x = eB x := by
    apply (rev B').injective; rw [← aB.apply]; rfl
  rw [haB_val]
  apply (rev T').injective
  rw [← aT.apply]
  have h1 : rev T' (ψ'.toAlgebraHom (eB x)) = aT.hom.toAlgebraHom (ψ.toAlgebraHom x) := by
    have hfst : x = ⟨x.fst, 0⟩ + ⟨0, x.snd⟩ :=
      SquareZeroExtCarrier.ext (add_zero _).symm (zero_add _).symm
    rw [hfst, map_add, map_add, map_add, map_add, map_add]
    congr 1
    · change rev T' (ψ'.toAlgebraHom ⟨rev C.toDGA x.fst, eK 0⟩) =
        aT.hom.toAlgebraHom (ψ.toAlgebraHom ⟨x.fst, 0⟩)
      rw [map_zero, sqzToFreeExt_incl, sqzToFreeExt_incl, hφ'_rev]
      rw [aT.apply, haT_incl]
    · change rev T' (ψ'.toAlgebraHom ⟨rev C.toDGA 0, eK x.snd⟩) =
        aT.hom.toAlgebraHom (ψ.toAlgebraHom ⟨0, x.snd⟩)
      rw [map_zero]
      rw [show ψ'.toAlgebraHom ⟨0, eK x.snd⟩ =
          sqzLiftAlgHom F_C'.K ((freeExtIncl BS' F_S').comp φ') (freeExtGen BS' F_S')
            (sqzToFreeExt_sq F_C' BS' φ' hφ'_idem hsq') ⟨0, eK x.snd⟩ from rfl,
        show ψ.toAlgebraHom ⟨0, x.snd⟩ =
          sqzLiftAlgHom F_C.K ((freeExtIncl BS F_S).comp φ) (freeExtGen BS F_S)
            (sqzToFreeExt_sq F_C BS φ hφ_idem hsq) ⟨0, x.snd⟩ from rfl,
        sqzLiftAlgHom_apply, sqzLiftAlgHom_apply, map_zero, map_zero, zero_add, zero_add]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change rev T' (envAct T' (F_S'.K.deg i) (freeExtGen BS' F_S' i)
          ((envMap ((freeExtIncl BS' F_S').comp φ')).toAlgebraHom ((envOpp C.toDGA).toAlgebraHom (TwistCol.ent F_C.K x.snd i)))) = _
      rw [envAct_map aT.hom, rev_envAct T' (freeExtGen_mem BS' F_S' i), envMap_comp]
      change envAct (oppAlgebra T') (F_C.K.deg i) (rev T' (freeExtGen BS' F_S' i))
          ((envOpp T').toAlgebraHom ((envMap (freeExtIncl BS' F_S')).toAlgebraHom
            ((envMap φ').toAlgebraHom ((envOpp C.toDGA).toAlgebraHom (TwistCol.ent F_C.K x.snd i))))) =
        envAct (oppAlgebra T') (F_C.K.deg i) (aT.hom.toAlgebraHom (freeExtGen BS F_S i))
          ((envMap aT.hom).toAlgebraHom ((envMap ((freeExtIncl BS F_S).comp φ)).toAlgebraHom
            (TwistCol.ent F_C.K x.snd i)))
      rw [aT.apply, haT_gen]
      congr 1
      have haT_incl_s : aT.hom.comp (freeExtIncl BS F_S) = φ_T :=
        dgaHom_ext fun s ↦ by
          change aT.hom.toAlgebraHom ((freeExtIncl BS F_S).toAlgebraHom s) = _
          rw [aT.apply, haT_incl]; exact (hφ_T s).symm
      rw [envMap_comp]
      change ((envOpp T').comp (envMap (freeExtIncl BS' F_S'))).toAlgebraHom
          ((envMap φ').toAlgebraHom ((envOpp C.toDGA).toAlgebraHom (TwistCol.ent F_C.K x.snd i))) =
        (envMap aT.hom).toAlgebraHom ((envMap (freeExtIncl BS F_S)).toAlgebraHom
          ((envMap φ).toAlgebraHom (TwistCol.ent F_C.K x.snd i)))
      rw [← envMap_comp aT.hom (freeExtIncl BS F_S), haT_incl_s]
      have h1' := congrArg (fun f : (Env.E S').Hom (Env.E (oppAlgebra T')) ↦
          f.toAlgebraHom ((envMap φ').toAlgebraHom ((envOpp C.toDGA).toAlgebraHom (TwistCol.ent F_C.K x.snd i))))
        (envOpp_comp_envMap (freeExtIncl BS' F_S'))
      have h2' := congrArg (fun f : (Env.E C.toDGA).Hom (Env.E S') ↦
          f.toAlgebraHom (TwistCol.ent F_C.K x.snd i)) (envOpp_comp_envMap φ)
      have h3' := congrArg (fun f : (Env.E S).Hom (Env.E (oppAlgebra S')) ↦
          f.toAlgebraHom ((envMap φ).toAlgebraHom (TwistCol.ent F_C.K x.snd i)))
        (envOpp_comp_oppOppInv S)
      change ((envOpp T').comp (envMap (freeExtIncl BS' F_S'))).toAlgebraHom _ =
        (envMap ((DifferentialGradedAlgebra.oppHom (freeExtIncl BS' F_S')).comp (AntiHom.doubleRev S))).toAlgebraHom _
      rw [h1', envMap_comp]
      change (envMap (DifferentialGradedAlgebra.oppHom (freeExtIncl BS' F_S'))).toAlgebraHom
          ((envOpp S').toAlgebraHom (((envMap φ').comp (envOpp C.toDGA)).toAlgebraHom (TwistCol.ent F_C.K x.snd i))) =
        (envMap (DifferentialGradedAlgebra.oppHom (freeExtIncl BS' F_S'))).toAlgebraHom
          ((envMap (AntiHom.doubleRev S)).toAlgebraHom ((envMap φ).toAlgebraHom (TwistCol.ent F_C.K x.snd i)))
      rw [← h2']
      change (envMap (DifferentialGradedAlgebra.oppHom (freeExtIncl BS' F_S'))).toAlgebraHom
          (((envOpp S').comp (envOpp S)).toAlgebraHom ((envMap φ).toAlgebraHom (TwistCol.ent F_C.K x.snd i))) = _
      rw [h3']
  exact h1

end IntegralARC.Kernel
