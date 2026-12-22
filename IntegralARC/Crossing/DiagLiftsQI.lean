/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Crossing.EvalDualQI
public import IntegralARC.Crossing.DiagLiftProof
public import IntegralARC.Crossing.DiagDualLift

/-! # Quasi-isomorphism of the diagonal and dual-diagonal lifts (Proposition 4.8)

Over an arbitrary commutative ring `R : Type`, this file proves:

1. `p1DiagDualLiftMap`: the `Env.E (TwistEnd.dga (p1SuccDataU R true))`-linear map induced by a
   `P1DiagDualLift R` via `twistColLiftMap` (mirroring `p1DiagLiftMap`).
2. `exists_p1DiagLift_qi`: assuming `∀ m, Function.Bijective ((p1SuccHom R true).cohomologyMap m)`,
   there exists `Ld : P1DiagLift R` such that `DGMQuasiIso (p1DiagLiftMap R Ld)`.
3. `exists_p1DiagDualLift_qi`: given `Ld : P1DiagLift R` with `DGMQuasiIso (p1DiagLiftMap R Ld)`
   and `IsIso (adjD (p1SuccBim R true)).counit`, there exists `Lv : P1DiagDualLift R` such that
   `DGMQuasiIso (p1DiagDualLiftMap R Lv)`.
4. `exists_p1DiagLifts_of_morita`: combines the two under the Morita hypotheses on
   `p1SuccHom R true` / `p1SuccBim R true`.
-/

@[expose] public noncomputable section

namespace IntegralARC.Crossing

open CategoryTheory DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule
  DifferentialGraded.Bimodule MulOpposite IntegralARC.Lift IntegralARC.Line IntegralARC.Kernel
  IntegralARC.Kernel.Env IntegralARC.ProjectiveLine TauCeti TauCeti.PathAlgebra
open scoped TensorProduct DirectSum GradedTensorProduct BigOperators

set_option backward.isDefEq.respectTransparency false

local instance (priority := high) dlqiAlgModHigh {R : Type 0} [CommRing R]
    (A : DifferentialGradedAlgebra.{0, 0} R) : Module R A.A := A.isAlg.toModule

local instance (priority := high) dlqiModModHigh {R : Type 0} [CommRing R]
    {A : DifferentialGradedAlgebra.{0, 0} R} (M : DifferentialGradedModule.{0, 0, 0} A) :
    Module R M.M := M.module

local instance (priority := high) dlqiModRModHigh {R : Type 0} [CommRing R]
    {A : DifferentialGradedAlgebra.{0, 0} R} (M : DifferentialGradedModule.{0, 0, 0} A) :
    Module A.Aᵐᵒᵖ M.M := M.rmodule

section Helpers

variable {R : Type} [CommRing R]

/-- If two morphisms of right DG `C`-modules differ by an `R`-linear degree-`-1` chain homotopy,
one is a quasi-isomorphism iff the other is. -/
private lemma dgmQuasiIso_of_chainHomotopy {C : DifferentialGradedAlgebra.{0, 0} R}
    {M N : DifferentialGradedModule.{0, 0, 0} C} {f g : M ⟶ N}
    (H : M.M →ₗ[R] N.M) (hH_mem : ∀ m x, x ∈ M.grading m → H x ∈ N.grading (m - 1))
    (hH_eq : ∀ x, f.toFun x - g.toFun x = N.d (H x) + H (M.d x))
    (hf : DGMQuasiIso f) : DGMQuasiIso g := by
  refine ⟨fun m y hy hdy ↦ ?_, fun m x hx hdx ⟨y, hy, hdy⟩ ↦ ?_⟩
  · obtain ⟨x, z, hx, hdx, hz, hdz⟩ := hf.1 m y hy hdy
    refine ⟨x, z - H x, hx, hdx, sub_mem hz (hH_mem m x hx), ?_⟩
    rw [map_sub, hdz]
    have hx' := hH_eq x; rw [hdx, map_zero, add_zero] at hx'
    rw [sub_eq_iff_eq_add] at hx'; rw [hx']; abel
  · refine hf.2 m x hx hdx ⟨y + H x, add_mem (by simpa [add_sub_cancel_right] using hy)
      (by simpa [add_sub_cancel_right] using hH_mem (m + 1) x hx), ?_⟩
    rw [map_add, hdy]
    have hx' := hH_eq x; rw [hdx, map_zero, add_zero] at hx'
    rw [sub_eq_iff_eq_add] at hx'; rw [hx']; abel

/-- On a `TwistCol.module`, a generator-wise homotopy `d (h s) = f (gen s) - g (gen s) - ∑ r, δ r s • h r`
extends to a chain homotopy `f - g = d H + H d`, transferring `DGMQuasiIso` from `f` to `g`. -/
private lemma dgmQuasiIso_of_twistCol_homotopy {C : DifferentialGradedAlgebra.{0, 0} R}
    {ι : Type} [Fintype ι] [DecidableEq ι] {T : TwistCol.Data C ι}
    {N : DifferentialGradedModule.{0, 0, 0} C} {f g : TwistCol.module T ⟶ N}
    (h : ι → N.M) (hh_mem : ∀ s, h s ∈ N.grading (T.deg s - 1))
    (hh_d : ∀ s, N.d (h s) = f.toFun (TwistCol.gen T s) - g.toFun (TwistCol.gen T s) -
      ∑ r : ι, op (T.δ r s) • h r)
    (hf : DGMQuasiIso f) : DGMQuasiIso g := by
  let H : (TwistCol.module T).M →ₗ[R] N.M :=
    { toFun := fun y ↦ ∑ s : ι, op (TwistCol.ent T y s) • h s
      map_add' := fun y₁ y₂ ↦ by
        simp only [TwistCol.ent_add, Pi.add_apply, MulOpposite.op_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c y ↦ by
        simp only [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        change op (c • TwistCol.ent T y s) • h s = c • (op (TwistCol.ent T y s) • h s)
        rw [MulOpposite.op_smul, smul_assoc] }
  refine dgmQuasiIso_of_chainHomotopy H (fun m y hy ↦ Submodule.sum_mem _ fun s _ ↦ by
    have hm := N.smul_mem (T.deg s - 1) (m - T.deg s) (h s) (TwistCol.ent T y s) (hh_mem s) (hy s)
    rwa [show T.deg s - 1 + (m - T.deg s) = m - 1 by ring] at hm) (fun y ↦ ?_) hf
  induction y using DirectSum.Decomposition.inductionOn (TwistCol.module T).grading with
  | zero => simp [map_zero]
  | add y₁ y₂ h₁ h₂ =>
    simp only [map_add] at h₁ h₂ ⊢
    rw [show f.toFun y₁ + f.toFun y₂ - (g.toFun y₁ + g.toFun y₂) =
        (f.toFun y₁ - g.toFun y₁) + (f.toFun y₂ - g.toFun y₂) by abel, h₁, h₂]
    abel
  | @homogeneous m y =>
    change f.toFun y.1 - g.toFun y.1 =
      N.d (∑ s : ι, op (TwistCol.ent T y.1 s) • h s) +
        ∑ r : ι, op (TwistCol.ent T ((TwistCol.module T).d y.1) r) • h r
    have h1 : N.d (∑ s : ι, op (TwistCol.ent T y.1 s) • h s) =
        ∑ s : ι, (op (TwistCol.ent T y.1 s) • (f.toFun (TwistCol.gen T s) - g.toFun (TwistCol.gen T s)) -
          ∑ r : ι, op (T.δ r s * TwistCol.ent T y.1 s) • h r +
          ((T.deg s - 1).negOnePow : ℤ) • (op (C.d (TwistCol.ent T y.1 s)) • h s)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [N.leibniz (T.deg s - 1) (m - T.deg s) (h s) (TwistCol.ent T y.1 s) (hh_mem s) (y.2 s),
        hh_d s, smul_sub, Finset.smul_sum]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun r _ ↦ by rw [smul_smul, ← op_mul]
    have h2 : ∑ r : ι, op (TwistCol.ent T ((TwistCol.module T).d y.1) r) • h r =
        (∑ s : ι, ∑ r : ι, op (T.δ r s * TwistCol.ent T y.1 s) • h r) +
        ∑ s : ι, ((T.deg s).negOnePow : ℤ) • (op (C.d (TwistCol.ent T y.1 s)) • h s) := by
      have ha : ∀ r : ι, op (TwistCol.ent T ((TwistCol.module T).d y.1) r) • h r =
          (∑ s : ι, op (T.δ r s * TwistCol.ent T y.1 s) • h r) +
          ((T.deg r).negOnePow : ℤ) • (op (C.d (TwistCol.ent T y.1 r)) • h r) := fun r ↦ by
        rw [TwistCol.ent_d, MulOpposite.op_add, add_smul,
          show op (∑ s : ι, T.δ r s * TwistCol.ent T y.1 s) = ∑ s : ι, op (T.δ r s * TwistCol.ent T y.1 s) from
            map_sum (MulOpposite.opAddEquiv (α := C.A)) _ _, Finset.sum_smul, TwistCol.sgn,
          MulOpposite.op_smul, smul_assoc]
      rw [Finset.sum_congr rfl fun r _ ↦ ha r, Finset.sum_add_distrib, Finset.sum_comm]
    have hfg : ∑ s : ι, op (TwistCol.ent T y.1 s) • (f.toFun (TwistCol.gen T s) - g.toFun (TwistCol.gen T s)) =
        f.toFun y.1 - g.toFun y.1 := by
      have hexp : ∀ φ : TwistCol.module T ⟶ N,
          ∑ s : ι, op (TwistCol.ent T y.1 s) • φ.toFun (TwistCol.gen T s) = φ.toFun y.1 := fun φ ↦ by
        conv_rhs => rw [← (TwistCol.basis T).expand y.1, map_sum]
        exact Finset.sum_congr rfl fun s _ ↦ (φ.map_smul (TwistCol.gen T s) (TwistCol.ent T y.1 s)).symm
      simp_rw [smul_sub, Finset.sum_sub_distrib, hexp]
    have hsgn : ∀ s : ι, ((T.deg s - 1).negOnePow : ℤ) • (op (C.d (TwistCol.ent T y.1 s)) • h s) +
        ((T.deg s).negOnePow : ℤ) • (op (C.d (TwistCol.ent T y.1 s)) • h s) = 0 := fun s ↦ by
      rw [← add_zsmul, show ((T.deg s - 1).negOnePow : ℤ) = -((T.deg s).negOnePow : ℤ) by
        rw [show T.deg s - 1 = T.deg s + (-1) by ring, Int.negOnePow_add, Units.val_mul]; simp,
        neg_add_cancel, zero_zsmul]
    rw [h1, h2, Finset.sum_add_distrib, Finset.sum_sub_distrib, hfg]
    have hcancel : (∑ s : ι, ((T.deg s - 1).negOnePow : ℤ) • (op (C.d (TwistCol.ent T y.1 s)) • h s)) +
        (∑ s : ι, ((T.deg s).negOnePow : ℤ) • (op (C.d (TwistCol.ent T y.1 s)) • h s)) = 0 := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_eq_zero fun s _ ↦ hsgn s
    rw [show f.toFun y.1 - g.toFun y.1 - (∑ s : ι, ∑ r : ι, op (T.δ r s * TwistCol.ent T y.1 s) • h r) +
        (∑ s : ι, ((T.deg s - 1).negOnePow : ℤ) • (op (C.d (TwistCol.ent T y.1 s)) • h s)) +
        ((∑ s : ι, ∑ r : ι, op (T.δ r s * TwistCol.ent T y.1 s) • h r) +
        (∑ s : ι, ((T.deg s).negOnePow : ℤ) • (op (C.d (TwistCol.ent T y.1 s)) • h s))) =
        (f.toFun y.1 - g.toFun y.1) +
        ((∑ s : ι, ((T.deg s - 1).negOnePow : ℤ) • (op (C.d (TwistCol.ent T y.1 s)) • h s)) +
        (∑ s : ι, ((T.deg s).negOnePow : ℤ) • (op (C.d (TwistCol.ent T y.1 s)) • h s))) by abel,
      hcancel, add_zero]

/-- View a DG algebra homomorphism `φ : V.Hom B` as a morphism of right DG `groundDGA R`-modules. -/
def dgaHomGround {V B : DifferentialGradedAlgebra.{0, 0} R} (φ : V.Hom B) :
    restrictScalars (baseHom V) (regularModule V) ⟶ restrictScalars (baseHom B) (regularModule B) where
  toFun := φ.toAlgebraHom.toLinearMap
  map_smul x r := by
    change φ.toAlgebraHom ((show V.A from x) * algebraMap R V.A (show R from r)) =
      φ.toAlgebraHom (show V.A from x) * algebraMap R B.A (show R from r)
    rw [map_mul, AlgHom.commutes]
  map_grading m x hx := φ.map_grading m x hx
  map_d := LinearMap.ext fun x ↦ φ.map_d x

/-- Bijectivity of `φ.cohomologyMap m` in every degree implies `DGMQuasiIso (dgaHomGround φ)`. -/
lemma dgmQuasiIso_dgaHomGround {V B : DifferentialGradedAlgebra.{0, 0} R} (φ : V.Hom B)
    (hφ : ∀ m : ℤ, Function.Bijective (φ.cohomologyMap m)) :
    DGMQuasiIso (dgaHomGround φ) := by
  refine ⟨fun m y hy hdy ↦ ?_, fun m x hx hdx ⟨y, hy, hdy⟩ ↦ ?_⟩
  · obtain ⟨c, hc⟩ := (hφ m).2 (Quotient.mk _ ⟨⟨y, hy⟩, hdy⟩)
    obtain ⟨a, rfl⟩ := Quotient.exists_rep c
    rw [Hom.cohomologyMap_mk, Cohomology.mk_eq_mk_iff B m] at hc
    obtain ⟨z, hz⟩ := hc
    exact ⟨a.1.1, z.1, a.1.2, a.2, z.2, hz.symm⟩
  · have hq : φ.cohomologyMap (m + 1) (Quotient.mk _ ⟨⟨x, hx⟩, hdx⟩) =
        φ.cohomologyMap (m + 1) (Quotient.mk _ ⟨⟨0, Submodule.zero_mem _⟩, map_zero _⟩) := by
      rw [Hom.cohomologyMap_mk, Hom.cohomologyMap_mk, Cohomology.mk_eq_mk_iff B (m + 1)]
      exact ⟨⟨y, by rwa [add_sub_cancel_right]⟩, by
        change φ.toAlgebraHom (show V.A from x) - φ.toAlgebraHom 0 = B.d (show B.A from y)
        rw [map_zero, sub_zero]
        exact hdy.symm⟩
    have ha := (hφ (m + 1)).1 hq
    rw [Cohomology.mk_eq_mk_iff V (m + 1)] at ha
    obtain ⟨u, hu⟩ := ha
    refine ⟨u.1, ?_, ?_⟩
    · show (u.1 : V.A) ∈ V.grading m
      simpa [add_sub_cancel_right] using u.2
    · change V.d (u.1 : V.A) = (show V.A from x)
      change (show V.A from x) - 0 = V.d (u.1 : V.A) at hu
      rw [sub_zero] at hu
      exact hu.symm

/-- `p1LocV R true` is homotopically projective over `groundDGA R`. -/
theorem kProj_ground_p1LocV (R : Type) [CommRing R] :
    kProj (groundDGA R) (restrictScalars (baseHom (p1LocV R true)) (regularModule (p1LocV R true))) := by
  let _ : Quiver.{0} (Fin 8) := p1DiagQuiver true
  have _ : ∀ i j : Fin 8, Finite (i ⟶ j) := fun i j ↦ inferInstanceAs (Finite (P1DiagHom true i j))
  obtain ⟨wt, hw⟩ := ordered_weights (p1Data R true)
  choose M hM using exists_drin_weight_bound (p1TestsV R true) wt
  exact kProj_ground_of_kProj_fd (C := p1PinFD R) (p1LocVHom R true)
    (@leftOrthogonal_restrictScalars_of_isWeighted R _ 8 (drinQuiver (p1TestsV R true)) _ _
      (drinCls (p1TestsV R true)) (drinWt (p1TestsV R true) wt M) (drinData (p1TestsV R true))
      (p1QD R true) (p1LocVHom R true) (fun q ↦ drinInclAlg_ofPath (p1TestsV R true) q)
      (fun _ ↦ rfl) (isWeighted_drinData (p1TestsV R true) wt M hw hM))

/-- Ground-DGA isomorphism between `oppAlgebra U` and `U`. -/
private def oppGroundIso (U : DifferentialGradedAlgebra.{0, 0} R) :
    restrictScalars (baseHom (oppAlgebra U)) (regularModule (oppAlgebra U)) ≅
      restrictScalars (baseHom U) (regularModule U) :=
  Hom.isoOfBijective
    { toFun := (opposite R U).equiv.toLinearMap
      map_smul x r := by
        change (opposite R U).equiv ((show (oppAlgebra U).A from x) * algebraMap R (oppAlgebra U).A (show R from r)) =
          (opposite R U).equiv (show (oppAlgebra U).A from x) * algebraMap R U.A (show R from r)
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
          mul_smul_comm, mul_smul_comm, mul_one, mul_one, map_smul]
      map_grading m x hx := ((opposite R U).mem_grading_iff m x).mp hx
      map_d := LinearMap.ext fun x ↦ by
        change (opposite R U).equiv ((oppAlgebra U).d x) = U.d ((opposite R U).equiv x)
        have := lo_d U ((opposite R U).equiv x)
        rw [show lo U ((opposite R U).equiv x) = x from (opposite R U).equiv.symm_apply_apply x] at this
        rw [this, equiv_lo] }
    (opposite R U).equiv.bijective

/-- `envMap φ` is a quasi-isomorphism when `φ` is a quasi-isomorphism between `groundDGA R`-K-projective
DG algebras. -/
lemma dgmQuasiIso_envMap {V B : DifferentialGradedAlgebra.{0, 0} R} (φ : V.Hom B)
    (hφ : DGMQuasiIso (dgaHomGround φ))
    (hV : kProj (groundDGA R) (restrictScalars (baseHom V) (regularModule V)))
    (hB : kProj (groundDGA R) (restrictScalars (baseHom B) (regularModule B))) :
    DGMQuasiIso (dgaHomGround (envMap φ)) := by
  let gV := restrictScalars (baseHom V) (regularModule V)
  let gB := restrictScalars (baseHom B) (regularModule B)
  let gVo := restrictScalars (baseHom (oppAlgebra V)) (regularModule (oppAlgebra V))
  let gBo := restrictScalars (baseHom (oppAlgebra B)) (regularModule (oppAlgebra B))
  let φo : gVo ⟶ gBo := (oppGroundIso V).hom ≫ dgaHomGround φ ≫ (oppGroundIso B).inv
  have hφo : DGMQuasiIso φo := dgmQuasiIso_comp (dgmQuasiIso_of_iso _)
    (dgmQuasiIso_comp hφ (dgmQuasiIso_of_iso (oppGroundIso B).symm))
  have hBo : kProj (groundDGA R) gBo := by
    intro Y f hY
    have e := (toHomotopyCategory (groundDGA R)).mapIso (oppGroundIso B)
    exact (cancel_epi e.inv).1 (by rw [Limits.comp_zero]; exact hB (e.inv ≫ f) hY)
  have hExt : DGMQuasiIso (extGroundMap φo (dgaHomGround φ)) :=
    extGroundMap_quasiIso φo hφo (dgaHomGround φ) hφ hBo hV
  let eV : extGround gVo gV ≅ restrictScalars (baseHom (E V)) (regularModule (E V)) :=
    (dgExtRestrictBaseIso (regularModule (oppAlgebra V)) (regularModule V)).symm ≪≫
      (restrictScalarsFunctor (baseHom (E V))).mapIso (dgExtRegularIso (oppAlgebra V) V)
  let eB : extGround gBo gB ≅ restrictScalars (baseHom (E B)) (regularModule (E B)) :=
    (dgExtRestrictBaseIso (regularModule (oppAlgebra B)) (regularModule B)).symm ≪≫
      (restrictScalarsFunctor (baseHom (E B))).mapIso (dgExtRegularIso (oppAlgebra B) B)
  have hinv_id : ∀ {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
      (M₁ : DifferentialGradedModule.{0, 0, 0} A₁) (M₂ : DifferentialGradedModule.{0, 0, 0} A₂)
      (z : M₁.M ⊗[R] M₂.M), (dgExtRestrictBaseIso M₁ M₂).inv.toFun z = z := fun M₁ M₂ z ↦
    LinearMap.congr_fun (congrArg Hom.toFun (dgExtRestrictBaseIso M₁ M₂).inv_hom_id) z
  have hsq : extGroundMap φo (dgaHomGround φ) ≫ eB.hom = eV.hom ≫ dgaHomGround (envMap φ) :=
    DifferentialGradedModule.Hom.ext (TensorProduct.ext' fun a b ↦ by
      have ha : a = lo V ((opposite R V).equiv a) := ((opposite R V).equiv.symm_apply_apply a).symm
      conv_lhs => rw [ha]
      conv_rhs => rw [ha]
      change (GradedTensorProduct.of R (oppAlgebra B).grading B.grading)
          ((dgExtRestrictBaseIso (regularModule (oppAlgebra B)) (regularModule B)).inv.toFun
            (φo.toFun (lo V ((opposite R V).equiv a)) ⊗ₜ[R] φ.toAlgebraHom b)) =
        (envMap φ).toAlgebraHom ((GradedTensorProduct.of R (oppAlgebra V).grading V.grading)
          ((dgExtRestrictBaseIso (regularModule (oppAlgebra V)) (regularModule V)).inv.toFun
            (lo V ((opposite R V).equiv a) ⊗ₜ[R] b)))
      rw [hinv_id, hinv_id]
      have hφo_a : φo.toFun (lo V ((opposite R V).equiv a)) =
          lo B (φ.toAlgebraHom ((opposite R V).equiv a)) := by
        apply (opposite R B).equiv.injective
        rw [equiv_lo]
        have := LinearMap.congr_fun (congrArg Hom.toFun (oppGroundIso B).inv_hom_id)
          ((dgaHomGround φ).toFun ((oppGroundIso V).hom.toFun (lo V ((opposite R V).equiv a))))
        change (oppGroundIso B).hom.toFun ((oppGroundIso B).inv.toFun
          ((dgaHomGround φ).toFun ((oppGroundIso V).hom.toFun (lo V ((opposite R V).equiv a))))) = _
        rw [show (oppGroundIso B).hom.toFun ((oppGroundIso B).inv.toFun _) = _ from this]
        exact congrArg φ.toAlgebraHom (equiv_lo V _)
      rw [hφo_a]
      exact (dlp_envMap_pt φ ((opposite R V).equiv a) b).symm)
  exact dgmQuasiIso_of_comp_left (dgmQuasiIso_of_iso eV)
    (hsq ▸ dgmQuasiIso_comp hExt (dgmQuasiIso_of_iso eB))

/-- `TwistCol` pushforward functoriality along a DGA map `σ : C₁.Hom C₂`. -/
def twistColPushMap {C₁ C₂ : DifferentialGradedAlgebra.{0, 0} R} (σ : C₁.Hom C₂)
    {ι : Type} [Fintype ι] [DecidableEq ι] (T : TwistCol.Data C₁ ι) :
    TwistCol.module T ⟶ restrictScalars σ (TwistCol.module (TwistCol.push σ T)) where
  toFun :=
    { toFun := fun y ↦ (⟨fun i ↦ σ.toAlgebraHom (TwistCol.ent T y i), fun i ↦ by
        change (σ.toAlgebraHom (T.f i)) * σ.toAlgebraHom (TwistCol.ent T y i) = σ.toAlgebraHom (TwistCol.ent T y i)
        rw [← map_mul, TwistCol.f_ent]⟩ : TwistCol.sub (TwistCol.push σ T))
      map_add' := fun _ _ ↦ TwistCol.ent_ext _ (funext fun _ ↦ map_add _ _ _)
      map_smul' := fun _ _ ↦ TwistCol.ent_ext _ (funext fun _ ↦ map_smul _ _ _) }
  map_smul y c := TwistCol.ent_ext _ (funext fun _ ↦ map_mul _ _ _)
  map_grading m y hy i := σ.map_grading (m - T.deg i) _ (hy i)
  map_d := LinearMap.ext fun y ↦ TwistCol.ent_ext _ (funext fun j ↦ by
    change σ.toAlgebraHom (∑ i, T.δ j i * TwistCol.ent T y i + TwistCol.sgn T j • C₁.d (TwistCol.ent T y j)) =
      ∑ i, σ.toAlgebraHom (T.δ j i) * σ.toAlgebraHom (TwistCol.ent T y i) +
        TwistCol.sgn T j • C₂.d (σ.toAlgebraHom (TwistCol.ent T y j))
    rw [map_add, map_sum, map_zsmul, σ.map_d]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ map_mul _ _ _)

/-- A direct sum of idempotent-cut shifted pieces of `σ : C₁ → C₂` is a quasi-isomorphism when
`dgaHomGround σ` is a quasi-isomorphism. -/
private lemma twistCol_layer_quasiIso {C₁ C₂ : DifferentialGradedAlgebra.{0, 0} R} (σ : C₁.Hom C₂)
    (hσ : DGMQuasiIso (dgaHomGround σ))
    {ι : Type} [Fintype ι] (T : TwistCol.Data C₁ ι) (w : ι → ℕ) (K : ℕ) :
    (∀ (m : ℤ) (y : ι → C₂.A), (∀ i, w i = K → σ.toAlgebraHom (T.f i) * y i = y i ∧ y i ∈ C₂.grading (m - T.deg i) ∧ C₂.d (y i) = 0) →
      ∃ (x : ι → C₁.A) (h : ι → C₂.A), ∀ i, w i = K →
        T.f i * x i = x i ∧ x i ∈ C₁.grading (m - T.deg i) ∧ C₁.d (x i) = 0 ∧
        σ.toAlgebraHom (T.f i) * h i = h i ∧ h i ∈ C₂.grading (m - 1 - T.deg i) ∧
        C₂.d (h i) = σ.toAlgebraHom (x i) - y i) ∧
    (∀ (m : ℤ) (x : ι → C₁.A) (y : ι → C₂.A),
      (∀ i, w i = K → T.f i * x i = x i ∧ x i ∈ C₁.grading (m + 1 - T.deg i) ∧ C₁.d (x i) = 0 ∧
        σ.toAlgebraHom (T.f i) * y i = y i ∧ y i ∈ C₂.grading (m - T.deg i) ∧
        C₂.d (y i) = σ.toAlgebraHom (x i)) →
      ∃ (u : ι → C₁.A), ∀ i, w i = K →
        T.f i * u i = u i ∧ u i ∈ C₁.grading (m - T.deg i) ∧ C₁.d (u i) = x i) := by
  constructor
  · intro m y hy
    have hch : ∀ i : ι, ∃ xh : C₁.A × C₂.A, w i = K →
        T.f i * xh.1 = xh.1 ∧ xh.1 ∈ C₁.grading (m - T.deg i) ∧ C₁.d xh.1 = 0 ∧
        σ.toAlgebraHom (T.f i) * xh.2 = xh.2 ∧ xh.2 ∈ C₂.grading (m - 1 - T.deg i) ∧
        C₂.d xh.2 = σ.toAlgebraHom xh.1 - y i := fun i ↦ by
      by_cases hi : w i = K
      · obtain ⟨hf, hm, hd⟩ := hy i hi
        obtain ⟨x', h', hxm, hxd, hhm, hhd⟩ := hσ.1 (m - T.deg i) (y i) hm hd
        let x : C₁.A := x'; let h : C₂.A := h'
        have hxd' : C₁.d x = 0 := hxd
        have hhd' : C₂.d h = σ.toAlgebraHom x - y i := hhd
        refine ⟨(T.f i * x, σ.toAlgebraHom (T.f i) * h), fun _ ↦ ⟨by rw [← mul_assoc, T.f_idem],
          by have := SetLike.mul_mem_graded (T.f_mem i) hxm; rwa [zero_add] at this,
          by rw [C₁.leibniz 0 (m - T.deg i) (T.f i) x (T.f_mem i) hxm, T.f_d, zero_mul, zero_add, hxd', mul_zero, smul_zero],
          by rw [← mul_assoc, ← map_mul, T.f_idem],
          by have := SetLike.mul_mem_graded (σ.map_grading 0 _ (T.f_mem i)) hhm
             rwa [show 0 + (m - T.deg i - 1) = m - 1 - T.deg i by ring] at this,
          by rw [C₂.leibniz 0 (m - T.deg i - 1) _ h (σ.map_grading 0 _ (T.f_mem i)) hhm, ← σ.map_d, T.f_d, map_zero,
            zero_mul, zero_add, Int.negOnePow_zero, Units.val_one, one_zsmul, hhd',
            mul_sub, hf, map_mul]⟩⟩
      · exact ⟨(0, 0), fun h ↦ absurd h hi⟩
    choose f hf using hch
    exact ⟨fun i ↦ (f i).1, fun i ↦ (f i).2, hf⟩
  · intro m x y hxy
    have hch : ∀ i : ι, ∃ u : C₁.A, w i = K →
        T.f i * u = u ∧ u ∈ C₁.grading (m - T.deg i) ∧ C₁.d u = x i := fun i ↦ by
      by_cases hi : w i = K
      · obtain ⟨hxf, hxm, hxd, _, hym, hyd⟩ := hxy i hi
        obtain ⟨u', hum, hud⟩ := hσ.2 (m - T.deg i) (x i)
          (by rwa [show m - T.deg i + 1 = m + 1 - T.deg i by ring]) hxd ⟨y i, hym, hyd⟩
        let u : C₁.A := u'
        have hud' : C₁.d u = x i := hud
        exact ⟨T.f i * u, fun _ ↦ ⟨by rw [← mul_assoc, T.f_idem],
          by have := SetLike.mul_mem_graded (T.f_mem i) hum; rwa [zero_add] at this,
          by rw [C₁.leibniz 0 (m - T.deg i) (T.f i) u (T.f_mem i) hum, T.f_d, zero_mul, zero_add, Int.negOnePow_zero,
            Units.val_one, one_zsmul, hud', hxf]⟩⟩
      · exact ⟨0, fun h ↦ absurd h hi⟩
    exact Classical.axiomOfChoice hch

/-- `twistColPushMap σ T` is a quasi-isomorphism when `σ` is a quasi-isomorphism and `T` is
strictly weighted. -/
lemma twistColPushMap_quasiIso {C₁ C₂ : DifferentialGradedAlgebra.{0, 0} R} (σ : C₁.Hom C₂)
    (hσ : DGMQuasiIso (dgaHomGround σ))
    {ι : Type} [Fintype ι] [DecidableEq ι] (T : TwistCol.Data C₁ ι)
    (w : ι → ℕ) (hw : ∀ j i, T.δ j i ≠ 0 → w j < w i) :
    DGMQuasiIso (twistColPushMap σ T) := by
  let T' := TwistCol.push σ T
  have ent_add : ∀ {C : DifferentialGradedAlgebra.{0, 0} R} (S : TwistCol.Data C ι)
      (a b : (TwistCol.module S).M) (i : ι), TwistCol.ent S (a + b) i = TwistCol.ent S a i + TwistCol.ent S b i :=
    fun _ _ _ _ ↦ rfl
  have ent_sub : ∀ {C : DifferentialGradedAlgebra.{0, 0} R} (S : TwistCol.Data C ι)
      (a b : (TwistCol.module S).M) (i : ι), TwistCol.ent S (a - b) i = TwistCol.ent S a i - TwistCol.ent S b i :=
    fun _ _ _ _ ↦ rfl
  have ent_neg : ∀ {C : DifferentialGradedAlgebra.{0, 0} R} (S : TwistCol.Data C ι)
      (a : (TwistCol.module S).M) (i : ι), TwistCol.ent S (-a) i = -TwistCol.ent S a i :=
    fun _ _ _ ↦ rfl
  let fP : (TwistCol.module T).M →ₗ[R] (TwistCol.module T').M := (twistColPushMap σ T).toFun
  have hfP_ent : ∀ z i, TwistCol.ent T' (fP z) i = σ.toAlgebraHom (TwistCol.ent T z i) := fun _ _ ↦ rfl
  have hfP_d : ∀ z, (TwistCol.module T').d (fP z) = fP ((TwistCol.module T).d z) :=
    fun z ↦ (LinearMap.congr_fun (twistColPushMap σ T).map_d z).symm
  have hfP_mem : ∀ m z, z ∈ (TwistCol.module T).grading m → fP z ∈ (TwistCol.module T').grading m :=
    fun m z hz ↦ (twistColPushMap σ T).map_grading m z hz
  have hfilt : ∀ K : ℕ,
      (∀ (m : ℤ) (y : (TwistCol.module T').M), y ∈ (TwistCol.module T').grading m →
        (TwistCol.module T').d y = 0 → (∀ i, K ≤ w i → TwistCol.ent T' y i = 0) →
        ∃ (x : (TwistCol.module T).M) (h : (TwistCol.module T').M),
          x ∈ (TwistCol.module T).grading m ∧ (TwistCol.module T).d x = 0 ∧
          (∀ i, K ≤ w i → TwistCol.ent T x i = 0) ∧
          h ∈ (TwistCol.module T').grading (m - 1) ∧
          (∀ i, K ≤ w i → TwistCol.ent T' h i = 0) ∧
          (TwistCol.module T').d h = fP x - y) ∧
      (∀ (m : ℤ) (x : (TwistCol.module T).M) (y : (TwistCol.module T').M),
        x ∈ (TwistCol.module T).grading (m + 1) → (TwistCol.module T).d x = 0 →
        (∀ i, K ≤ w i → TwistCol.ent T x i = 0) →
        y ∈ (TwistCol.module T').grading m → (∀ i, K ≤ w i → TwistCol.ent T' y i = 0) →
        (TwistCol.module T').d y = fP x →
        ∃ u : (TwistCol.module T).M, u ∈ (TwistCol.module T).grading m ∧
          (∀ i, K ≤ w i → TwistCol.ent T u i = 0) ∧ (TwistCol.module T).d u = x) := by
    intro K; induction K with
    | zero =>
      refine ⟨fun m y _ _ hy0 ↦ ⟨0, 0, Submodule.zero_mem _, map_zero _, fun _ _ ↦ rfl,
          Submodule.zero_mem _, fun _ _ ↦ rfl, TwistCol.ent_ext _ (funext fun i ↦ by
            rw [map_zero, map_zero, zero_sub, ent_neg, hy0 i (Nat.zero_le _), neg_zero]; rfl)⟩,
        fun m x _ _ _ hx0 _ _ _ ↦ ⟨0, Submodule.zero_mem _, fun _ _ ↦ rfl,
          TwistCol.ent_ext _ (funext fun i ↦ by rw [map_zero, hx0 i (Nat.zero_le _)]; rfl)⟩⟩
    | succ K ih =>
      have htop_d : ∀ {C : DifferentialGradedAlgebra.{0, 0} R} {S : TwistCol.Data C ι}
          (hS : ∀ j i, S.δ j i ≠ 0 → w j < w i) (z : (TwistCol.module S).M)
          (hz : ∀ i, K + 1 ≤ w i → TwistCol.ent S z i = 0) (j : ι) (hj : w j = K),
          TwistCol.ent S ((TwistCol.module S).d z) j = TwistCol.sgn S j • C.d (TwistCol.ent S z j) := by
        intro C S hS z hz j hj
        rw [TwistCol.ent_d, Finset.sum_eq_zero fun i _ ↦ ?_, zero_add]
        by_cases hδ : S.δ j i = 0
        · rw [hδ, zero_mul]
        · rw [hz i (by have := hS j i hδ; omega), mul_zero]
      have hT'w : ∀ j i, T'.δ j i ≠ 0 → w j < w i := fun j i hδ ↦ hw j i fun h0 ↦
        hδ (by change σ.toAlgebraHom (T.δ j i) = 0; rw [h0, map_zero])
      have hsgn_mul : ∀ {C : DifferentialGradedAlgebra.{0, 0} R} (k : ℤ) (a : C.A),
          ((k.negOnePow : ℤ)) • ((k.negOnePow : ℤ)) • a = a := fun k a ↦ by
        rw [smul_smul, ← Units.val_mul, ← Int.negOnePow_add, show k + k = 2 * k by ring,
          Int.negOnePow_two_mul, Units.val_one, one_zsmul]
      obtain ⟨hL_s, hL_i⟩ := twistCol_layer_quasiIso σ hσ T w K
      constructor
      · intro m y hym hyd hyK
        have hy_top : ∀ i, w i = K → σ.toAlgebraHom (T.f i) * TwistCol.ent T' y i = TwistCol.ent T' y i ∧
            TwistCol.ent T' y i ∈ C₂.grading (m - T.deg i) ∧ C₂.d (TwistCol.ent T' y i) = 0 := fun i hi ↦ by
          refine ⟨TwistCol.f_ent T' y i, hym i, ?_⟩
          have hd0 : TwistCol.ent T' ((TwistCol.module T').d y) i = 0 := by rw [hyd]; rfl
          rw [htop_d hT'w y hyK i hi] at hd0
          have := congrArg ((TwistCol.sgn T' i) • ·) hd0
          dsimp only [TwistCol.sgn] at this
          rwa [hsgn_mul, smul_zero] at this
        obtain ⟨x₀, h₀, hxh⟩ := hL_s m (fun i ↦ TwistCol.ent T' y i) hy_top
        let x1 : (TwistCol.module T).M := ⟨fun i ↦ if w i = K then x₀ i else 0, fun i ↦ by
          dsimp only; split_ifs with hi; exact (hxh i hi).1; exact mul_zero _⟩
        let h1 : (TwistCol.module T').M := ⟨fun i ↦ if w i = K then TwistCol.sgn T i • h₀ i else 0, fun i ↦ by
          dsimp only; split_ifs with hi
          · rw [mul_smul_comm]; exact congrArg _ (hxh i hi).2.2.2.1
          · exact mul_zero _⟩
        have hx1m : x1 ∈ (TwistCol.module T).grading m := fun i ↦ by
          dsimp only [x1]; split_ifs with hi; exact (hxh i hi).2.1; exact Submodule.zero_mem _
        have hx1K1 : ∀ i, K + 1 ≤ w i → TwistCol.ent T x1 i = 0 := fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ by omega
        have hh1m : h1 ∈ (TwistCol.module T').grading (m - 1) := fun i ↦ by
          dsimp only [h1]; split_ifs with hi
          · exact zsmul_mem (hxh i hi).2.2.2.2.1 _
          · exact Submodule.zero_mem _
        have hh1K1 : ∀ i, K + 1 ≤ w i → TwistCol.ent T' h1 i = 0 := fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ by omega
        let y' : (TwistCol.module T').M := y - fP x1 + (TwistCol.module T').d h1
        have hdx1_K : ∀ i, K ≤ w i → TwistCol.ent T ((TwistCol.module T).d x1) i = 0 := fun i hi ↦ by
          rw [TwistCol.ent_d, Finset.sum_eq_zero fun j _ ↦ ?_, zero_add]
          · change TwistCol.sgn T i • C₁.d (if w i = K then x₀ i else 0) = 0
            split_ifs with hj
            · rw [(hxh i hj).2.2.1, smul_zero]
            · rw [map_zero, smul_zero]
          · by_cases hδ : T.δ i j = 0; · rw [hδ, zero_mul]
            · rw [hx1K1 j (by have := hw i j hδ; omega), mul_zero]
        have hy'_K : ∀ i, K ≤ w i → TwistCol.ent T' y' i = 0 := fun i hi ↦ by
          dsimp only [y']
          rw [ent_add, ent_sub, hfP_ent]
          by_cases hK : w i = K
          · rw [htop_d hT'w h1 hh1K1 i hK]
            change TwistCol.ent T' y i - σ.toAlgebraHom (if w i = K then x₀ i else 0) +
              TwistCol.sgn T i • C₂.d (if w i = K then TwistCol.sgn T i • h₀ i else 0) = 0
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hK h, ite_eq_left_iff.mpr fun h ↦ absurd hK h,
              map_zsmul, TwistCol.sgn, hsgn_mul, (hxh i hK).2.2.2.2.2]; abel
          · have hi1 : K + 1 ≤ w i := by omega
            rw [hyK i hi1, hx1K1 i hi1, map_zero, TwistCol.ent_d, Finset.sum_eq_zero fun j _ ↦ ?_, zero_add,
              hh1K1 i hi1, map_zero, smul_zero, sub_zero, add_zero]
            by_cases hδ : T'.δ i j = 0; · rw [hδ, zero_mul]
            · rw [hh1K1 j (by have := hT'w i j hδ; omega), mul_zero]
        obtain ⟨x2, hx2m, hx2K, hx2d⟩ := ih.2 m (-(TwistCol.module T).d x1) y'
          (neg_mem ((TwistCol.module T).d_mem m x1 hx1m))
          (by rw [map_neg, ← LinearMap.comp_apply, (TwistCol.module T).d_comp_d]; simp)
          (fun i hi ↦ by rw [ent_neg, hdx1_K i hi, neg_zero])
          (add_mem (sub_mem hym (hfP_mem m x1 hx1m))
            (by have := (TwistCol.module T').d_mem (m - 1) h1 hh1m; rwa [sub_add_cancel] at this))
          hy'_K (by
            dsimp only [y']
            rw [map_add, map_sub, hyd, zero_sub, show (TwistCol.module T').d ((TwistCol.module T').d h1) = 0 from by
              rw [← LinearMap.comp_apply, (TwistCol.module T').d_comp_d]; rfl, add_zero, map_neg, hfP_d])
        obtain ⟨x3, h3, hx3m, hx3d, hx3K, hh3m, hh3K, hh3d⟩ := ih.1 m (y' - fP x2)
          (sub_mem (add_mem (sub_mem hym (hfP_mem m x1 hx1m))
            (by have := (TwistCol.module T').d_mem (m - 1) h1 hh1m; rwa [sub_add_cancel] at this))
            (hfP_mem m x2 hx2m))
          (by
            dsimp only [y']
            rw [map_sub, map_add, map_sub, hyd, zero_sub,
              show (TwistCol.module T').d ((TwistCol.module T').d h1) = 0 from by
                rw [← LinearMap.comp_apply, (TwistCol.module T').d_comp_d]; rfl, add_zero,
              hfP_d, hfP_d, hx2d, map_neg, sub_neg_eq_add, neg_add_cancel])
          (fun i hi ↦ by rw [ent_sub, hfP_ent, hy'_K i hi, hx2K i hi, map_zero, sub_self])
        refine ⟨x1 + x2 + x3, h3 + h1, add_mem (add_mem hx1m hx2m) hx3m,
          by rw [map_add, map_add, hx2d, hx3d, add_neg_cancel, add_zero],
          fun i hi ↦ by rw [ent_add, ent_add, hx1K1 i hi, hx2K i (by omega), hx3K i (by omega), add_zero, add_zero],
          add_mem hh3m hh1m,
          fun i hi ↦ by rw [ent_add, hh3K i (by omega), hh1K1 i hi, add_zero],
          by rw [map_add, hh3d, map_add, map_add]; dsimp only [y']; abel⟩
      · intro m x y hxm hxd hxK1 hym hyK1 hyd
        obtain ⟨u₀, hu₀⟩ := hL_i m (fun i ↦ TwistCol.ent T x i) (fun i ↦ TwistCol.sgn T i • TwistCol.ent T' y i) fun i hi ↦ by
          have hd0 : TwistCol.ent T ((TwistCol.module T).d x) i = 0 := by rw [hxd]; rfl
          rw [htop_d hw x hxK1 i hi] at hd0
          have hdx_i : C₁.d (TwistCol.ent T x i) = 0 := by
            have := congrArg (TwistCol.sgn T i • ·) hd0
            dsimp only [TwistCol.sgn] at this
            rwa [hsgn_mul, smul_zero] at this
          have hdi := congrArg (fun z ↦ TwistCol.ent T' z i) hyd
          rw [htop_d hT'w y hyK1 i hi] at hdi
          exact ⟨TwistCol.f_ent T x i, hxm i, hdx_i,
            by rw [mul_smul_comm]; exact congrArg _ (TwistCol.f_ent T' y i),
            zsmul_mem (hym i) _, by rw [map_zsmul]; exact hdi⟩
        let u1 : (TwistCol.module T).M := ⟨fun i ↦ if w i = K then TwistCol.sgn T i • u₀ i else 0, fun i ↦ by
          dsimp only; split_ifs with hi
          · rw [mul_smul_comm]; exact congrArg _ (hu₀ i hi).1
          · exact mul_zero _⟩
        have hu1m : u1 ∈ (TwistCol.module T).grading m := fun i ↦ by
          dsimp only [u1]; split_ifs with hi; exact zsmul_mem (hu₀ i hi).2.1 _; exact Submodule.zero_mem _
        have hu1K1 : ∀ i, K + 1 ≤ w i → TwistCol.ent T u1 i = 0 := fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ by omega
        have hxu_K : ∀ i, K ≤ w i → TwistCol.ent T (x - (TwistCol.module T).d u1) i = 0 := fun i hi ↦ by
          rw [ent_sub]
          by_cases hK : w i = K
          · rw [htop_d hw u1 hu1K1 i hK]
            change TwistCol.ent T x i - TwistCol.sgn T i • C₁.d (if w i = K then TwistCol.sgn T i • u₀ i else 0) = 0
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hK h, map_zsmul, TwistCol.sgn, hsgn_mul, (hu₀ i hK).2.2, sub_self]
          · have hi1 : K + 1 ≤ w i := by omega
            rw [hxK1 i hi1, TwistCol.ent_d, Finset.sum_eq_zero fun j _ ↦ ?_, zero_add, hu1K1 i hi1, map_zero, smul_zero, sub_self]
            by_cases hδ : T.δ i j = 0; · rw [hδ, zero_mul]
            · rw [hu1K1 j (by have := hw i j hδ; omega), mul_zero]
        let yu : (TwistCol.module T').M := y - fP u1
        have hyu_top : ∀ i, w i = K → σ.toAlgebraHom (T.f i) * TwistCol.ent T' yu i = TwistCol.ent T' yu i ∧
            TwistCol.ent T' yu i ∈ C₂.grading (m - T.deg i) ∧ C₂.d (TwistCol.ent T' yu i) = 0 := fun i hi ↦ by
          refine ⟨TwistCol.f_ent T' yu i, sub_mem hym (hfP_mem m u1 hu1m) i, ?_⟩
          have hd0 : TwistCol.ent T' ((TwistCol.module T').d yu) i = 0 := by
            dsimp only [yu]; rw [map_sub, hyd, hfP_d, ← map_sub, hfP_ent, hxu_K i (by omega), map_zero]
          rw [htop_d hT'w yu (fun j hj ↦ by dsimp only [yu]; rw [ent_sub, hfP_ent, hyK1 j hj, hu1K1 j hj, map_zero, sub_self]) i hi] at hd0
          have := congrArg (TwistCol.sgn T' i • ·) hd0
          dsimp only [TwistCol.sgn] at this
          rwa [hsgn_mul, smul_zero] at this
        obtain ⟨z₀, k₀, hzk⟩ := hL_s m (fun i ↦ TwistCol.ent T' yu i) hyu_top
        let z1 : (TwistCol.module T).M := ⟨fun i ↦ if w i = K then z₀ i else 0, fun i ↦ by
          dsimp only; split_ifs with hi; exact (hzk i hi).1; exact mul_zero _⟩
        let k1 : (TwistCol.module T').M := ⟨fun i ↦ if w i = K then TwistCol.sgn T i • k₀ i else 0, fun i ↦ by
          dsimp only; split_ifs with hi
          · rw [mul_smul_comm]; exact congrArg _ (hzk i hi).2.2.2.1
          · exact mul_zero _⟩
        have hz1m : z1 ∈ (TwistCol.module T).grading m := fun i ↦ by
          dsimp only [z1]; split_ifs with hi; exact (hzk i hi).2.1; exact Submodule.zero_mem _
        have hz1K1 : ∀ i, K + 1 ≤ w i → TwistCol.ent T z1 i = 0 := fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ by omega
        have hk1m : k1 ∈ (TwistCol.module T').grading (m - 1) := fun i ↦ by
          dsimp only [k1]; split_ifs with hi; exact zsmul_mem (hzk i hi).2.2.2.2.1 _; exact Submodule.zero_mem _
        have hk1K1 : ∀ i, K + 1 ≤ w i → TwistCol.ent T' k1 i = 0 := fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ by omega
        let x2 := x - (TwistCol.module T).d (u1 + z1)
        let y2 := y - fP (u1 + z1) + (TwistCol.module T').d k1
        have hx2K : ∀ i, K ≤ w i → TwistCol.ent T x2 i = 0 := fun i hi ↦ by
          dsimp only [x2]; rw [map_add, ← sub_sub, ent_sub, hxu_K i hi, zero_sub, neg_eq_zero,
            TwistCol.ent_d, Finset.sum_eq_zero fun j _ ↦ ?_, zero_add]
          · change TwistCol.sgn T i • C₁.d (if w i = K then z₀ i else 0) = 0
            split_ifs with hK; rw [(hzk i hK).2.2.1, smul_zero]; rw [map_zero, smul_zero]
          · by_cases hδ : T.δ i j = 0; · rw [hδ, zero_mul]
            · rw [hz1K1 j (by have := hw i j hδ; omega), mul_zero]
        have hy2K : ∀ i, K ≤ w i → TwistCol.ent T' y2 i = 0 := fun i hi ↦ by
          dsimp only [y2]; rw [map_add, ← sub_sub, ent_add, ent_sub, hfP_ent]
          by_cases hK : w i = K
          · rw [htop_d hT'w k1 hk1K1 i hK]
            change TwistCol.ent T' yu i - σ.toAlgebraHom (if w i = K then z₀ i else 0) +
              TwistCol.sgn T i • C₂.d (if w i = K then TwistCol.sgn T i • k₀ i else 0) = 0
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hK h, ite_eq_left_iff.mpr fun h ↦ absurd hK h,
              map_zsmul, TwistCol.sgn, hsgn_mul, (hzk i hK).2.2.2.2.2]; abel
          · have hi1 : K + 1 ≤ w i := by omega
            rw [ent_sub, hfP_ent, hyK1 i hi1, hu1K1 i hi1, map_zero, sub_self,
              hz1K1 i hi1, map_zero, TwistCol.ent_d, Finset.sum_eq_zero fun j _ ↦ ?_, zero_add,
              hk1K1 i hi1, map_zero, smul_zero, sub_zero, add_zero]
            by_cases hδ : T'.δ i j = 0; · rw [hδ, zero_mul]
            · rw [hk1K1 j (by have := hT'w i j hδ; omega), mul_zero]
        obtain ⟨u2, hu2m, hu2K, hu2d⟩ := ih.2 m x2 y2
          (sub_mem hxm ((TwistCol.module T).d_mem m _ (add_mem hu1m hz1m)))
          (by dsimp only [x2]; rw [map_sub, hxd, ← LinearMap.comp_apply, (TwistCol.module T).d_comp_d]; simp)
          hx2K
          (add_mem (sub_mem hym (hfP_mem m _ (add_mem hu1m hz1m)))
            (by have := (TwistCol.module T').d_mem (m - 1) k1 hk1m; rwa [sub_add_cancel] at this))
          hy2K
          (by
            dsimp only [y2, x2]
            rw [map_add, map_sub, hyd, hfP_d, show (TwistCol.module T').d ((TwistCol.module T').d k1) = 0 from by
              rw [← LinearMap.comp_apply, (TwistCol.module T').d_comp_d]; rfl, add_zero, map_sub])
        refine ⟨u1 + z1 + u2, add_mem (add_mem hu1m hz1m) hu2m, fun i hi ↦ by
          rw [ent_add, ent_add, hu1K1 i hi, hz1K1 i hi, hu2K i (by omega), add_zero, add_zero],
          by rw [map_add, hu2d]; dsimp only [x2]; abel⟩
  let W := Finset.univ.sup w + 1
  have hW : ∀ i : ι, ¬(W ≤ w i) := fun i hi ↦ by have := Finset.le_sup (f := w) (Finset.mem_univ i); omega
  obtain ⟨hs, hi⟩ := hfilt W
  exact ⟨fun m y hy hdy ↦ by
      obtain ⟨x, h, hxm, hxd, _, hhm, _, hhd⟩ := hs m y hy hdy (fun i h ↦ absurd h (hW i))
      exact ⟨x, h, hxm, hxd, hhm, hhd⟩,
    fun m x hx hdx ⟨y, hy, hdy⟩ ↦ by
      obtain ⟨u, hum, _, hud⟩ := hi m x y hx hdx (fun i h ↦ absurd h (hW i)) hy (fun i h ↦ absurd h (hW i)) hdy
      exact ⟨u, hum, hud⟩⟩

private lemma dlqi_reg_pt_act (U : DifferentialGradedAlgebra.{0, 0} R) {p q m : ℤ}
    {u v : U.A} (hu : u ∈ U.grading p) (hv : v ∈ U.grading q)
    {w : (regΔ U).M} (hw : w ∈ (regΔ U).grading m) :
    regToTensorEquiv U (op (pt U u v) • w) =
      ((p * m).negOnePow : ℤ) • (u * regToTensorEquiv U w * v) := by
  have hL : op (pt U u 1) • w =
      ((p * m).negOnePow : ℤ) • (regToTensorEquiv U).symm (u * regToTensorEquiv U w) := by
    have hl := regToTensor_left_smul U ⟨u, hu⟩ ⟨w, hw⟩
    simpa [Env.pt_def, Env.lo, GradedTensorProduct.tmul, Units.smul_def] using hl
  have hR : ∀ z : (regΔ U).M, regToTensorEquiv U (op (pt U 1 v) • z) = regToTensorEquiv U z * v := fun z ↦ by
    have hr := congrArg (regToTensorEquiv U) (regToTensor_right_smul U v z)
    rw [LinearEquiv.apply_symm_apply] at hr
    simpa [Env.pt_def, Env.lo_one, GradedTensorProduct.tmul] using hr
  rw [show pt U u v = pt U u 1 * pt U 1 v from by
      rw [Env.pt_mul U hu (SetLike.one_mem_graded U.grading) (SetLike.one_mem_graded U.grading) hv]; simp,
    op_mul, mul_smul, hR, hL, map_zsmul, LinearEquiv.apply_symm_apply, smul_mul_assoc]

private def dlqi_regHom {V B : DifferentialGradedAlgebra.{0, 0} R} (φ : V.Hom B) :
    regΔ V ⟶ restrictScalars (envMap φ) (regΔ B) where
  toFun := (regToTensorEquiv B).symm.toLinearMap.comp
    (φ.toAlgebraHom.toLinearMap.comp (regToTensorEquiv V).toLinearMap)
  map_smul y e := by
    induction e using Env.induction_pt V with
    | h0 =>
      rw [MulOpposite.op_zero, zero_smul (M₀ := (E V).Aᵐᵒᵖ), map_zero]
      change (0 : (regΔ B).M) = op ((envMap φ).toAlgebraHom 0) • _
      rw [map_zero, MulOpposite.op_zero, zero_smul (M₀ := (E B).Aᵐᵒᵖ)]
    | hadd e₁ e₂ h₁ h₂ => simp only [MulOpposite.op_add, add_smul, map_add, h₁, h₂]
    | hpt p q u v hu hv =>
      induction y using DirectSum.Decomposition.inductionOn (regΔ V).grading with
      | zero => simp [map_zero]
      | add y₁ y₂ h₁ h₂ => simp only [smul_add, map_add, h₁, h₂]
      | @homogeneous m y =>
        apply (regToTensorEquiv B).injective
        change φ.toAlgebraHom (regToTensorEquiv V (op (pt V u v) • y.1)) =
          regToTensorEquiv B (op ((envMap φ).toAlgebraHom (pt V u v)) •
            (regToTensorEquiv B).symm (φ.toAlgebraHom (regToTensorEquiv V y.1)))
        rw [dlp_envMap_pt, dlqi_reg_pt_act V hu hv y.2,
          dlqi_reg_pt_act B (φ.map_grading p u hu) (φ.map_grading q v hv)
            (regToTensorEquiv_symm_mem B (φ.map_grading m _ ((regToTensorEquiv_mem V).mp y.2))),
          LinearEquiv.apply_symm_apply, map_zsmul, map_mul, map_mul]
  map_grading m y hy := regToTensorEquiv_symm_mem B (φ.map_grading m _ ((regToTensorEquiv_mem V).mp hy))
  map_d := LinearMap.ext fun y ↦ by
    apply (regToTensorEquiv B).injective
    change φ.toAlgebraHom (regToTensorEquiv V ((regΔ V).d y)) =
      regToTensorEquiv B ((regΔ B).d ((regToTensorEquiv B).symm (φ.toAlgebraHom (regToTensorEquiv V y))))
    rw [regToTensorEquiv_d V y, show regToTensorEquiv B ((regΔ B).d _) = B.d _ from
      (regToTensorEquiv_d B _).trans (congrArg _ (LinearEquiv.apply_symm_apply _ _)), φ.map_d]

private lemma dlqi_regHom_quasiIso {V B : DifferentialGradedAlgebra.{0, 0} R} (φ : V.Hom B)
    (hφ_qi : DGMQuasiIso (dgaHomGround φ)) : DGMQuasiIso (dlqi_regHom φ) :=
  dgmQuasiIso_of_toFun_eq hφ_qi (regToTensorEquiv V).symm (regToTensorEquiv B).symm
    (fun m x ↦ ⟨regToTensorEquiv_symm_mem V, fun h ↦ by
      have h' : (regToTensorEquiv V) ((regToTensorEquiv V).symm (show V.A from x)) ∈ V.grading m :=
        (regToTensorEquiv_mem V).mp h
      rwa [(regToTensorEquiv V).apply_symm_apply] at h'⟩)
    (fun m y ↦ ⟨regToTensorEquiv_symm_mem B, fun h ↦ by
      have h' : (regToTensorEquiv B) ((regToTensorEquiv B).symm (show B.A from y)) ∈ B.grading m :=
        (regToTensorEquiv_mem B).mp h
      rwa [(regToTensorEquiv B).apply_symm_apply] at h'⟩)
    (fun x ↦ (regToTensorEquiv V).injective (by
      let xv : V.A := x
      change regToTensorEquiv V ((regToTensorEquiv V).symm (V.d xv)) =
        regToTensorEquiv V ((regΔ V).d ((regToTensorEquiv V).symm xv))
      rw [regToTensorEquiv_d, (regToTensorEquiv V).apply_symm_apply, (regToTensorEquiv V).apply_symm_apply]))
    (fun y ↦ (regToTensorEquiv B).injective (by
      let yb : B.A := y
      change regToTensorEquiv B ((regToTensorEquiv B).symm (B.d yb)) =
        regToTensorEquiv B ((regΔ B).d ((regToTensorEquiv B).symm yb))
      rw [regToTensorEquiv_d, (regToTensorEquiv B).apply_symm_apply, (regToTensorEquiv B).apply_symm_apply]))
    (fun x ↦ (regToTensorEquiv B).injective (by
      let xv : V.A := x
      change regToTensorEquiv B ((regToTensorEquiv B).symm (φ.toAlgebraHom xv)) =
        regToTensorEquiv B ((regToTensorEquiv B).symm (φ.toAlgebraHom (regToTensorEquiv V ((regToTensorEquiv V).symm xv))))
      rw [(regToTensorEquiv V).apply_symm_apply]))

/-- Isomorphism of right DG `E (TwistEnd.dga data)`-modules from `twistBimDGM data (regΔ U)` to
`regΔ (TwistEnd.dga data)` via `TwistBim.regEquiv`. -/
private def twistBimRegEquivDGM {U : DifferentialGradedAlgebra.{0, 0} R}
    {α : Type} [Fintype α] [DecidableEq α] (data : TwistCol.Data U α) :
    twistBimDGM data (regΔ U) ⟶ regΔ (TwistEnd.dga data) :=
  let B := TwistEnd.dga data
  { toFun := DirectSum.toModule R ℤ (regΔ B).M fun m ↦
      (regToTensorEquiv B).symm.toLinearMap.comp ((B.grading m).subtype.comp (TwistBim.regEquiv data m).toLinearMap)
    map_smul x e := by
      induction x using DirectSum.induction_on with
      | zero => simp [map_zero]
      | add x₁ x₂ h₁ h₂ => simp only [smul_add, map_add, h₁, h₂]
      | of m X =>
        induction e using Env.induction_pt B with
        | h0 => rw [MulOpposite.op_zero, zero_smul (M₀ := (E B).Aᵐᵒᵖ), map_zero, zero_smul (M₀ := (E B).Aᵐᵒᵖ)]
        | hadd e₁ e₂ h₁ h₂ => simp only [MulOpposite.op_add, add_smul, map_add, h₁, h₂]
        | hpt p q P Q hP hQ =>
          rw [twistBimDGM_of_smul data (regΔ U) X (pt_mem B hP hQ)]
          have hof : ∀ (k : ℤ) (Z : TwistBim data (regΔ U) k),
              DirectSum.toModule R ℤ (regΔ B).M
                (fun n ↦ (regToTensorEquiv B).symm.toLinearMap.comp ((B.grading n).subtype.comp (TwistBim.regEquiv data n).toLinearMap))
                (DirectSum.of (TwistBim data (regΔ U)) k Z) =
                (regToTensorEquiv B).symm (TwistBim.regEquiv data k Z).1 := fun k Z ↦ by
            rw [← DirectSum.lof_eq_of R (M := TwistBim data (regΔ U))]
            exact DirectSum.toModule_lof (M := TwistBim data (regΔ U)) R k Z
          erw [hof, hof]
          apply (regToTensorEquiv B).injective
          rw [LinearEquiv.apply_symm_apply,
            dlqi_reg_pt_act B hP hQ (regToTensorEquiv_symm_mem B (TwistBim.regEquiv data m X).2),
            LinearEquiv.apply_symm_apply]
          refine TwistEnd.ext data fun j l ↦ ?_
          change regToTensorEquiv U (TwistBim.envActEntry data (regΔ U) X j l (pt B P Q)) = _
          conv_lhs => rw [← (TwistBim.regEquiv data m).symm_apply_apply X]
          exact tbEnvAct_regEquiv_symm_pt data (TwistBim.regEquiv data m X) hP hQ j l
    map_grading m x hx := by
      obtain ⟨X, rfl⟩ := hx
      change DirectSum.toModule R ℤ (regΔ B).M _ (DirectSum.lof R ℤ (TwistBim data (regΔ U)) m X) ∈ _
      rw [DirectSum.toModule_lof (M := TwistBim data (regΔ U)) R m X]
      exact regToTensorEquiv_symm_mem B (TwistBim.regEquiv data m X).2
    map_d := LinearMap.ext fun x ↦ by
      induction x using DirectSum.induction_on with
      | zero => simp [map_zero]
      | add x₁ x₂ h₁ h₂ => simp only [LinearMap.comp_apply, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
      | of m X =>
        have hof : ∀ (k : ℤ) (Z : TwistBim data (regΔ U) k),
            DirectSum.toModule R ℤ (regΔ B).M
              (fun n ↦ (regToTensorEquiv B).symm.toLinearMap.comp ((B.grading n).subtype.comp (TwistBim.regEquiv data n).toLinearMap))
              (DirectSum.of (TwistBim data (regΔ U)) k Z) =
              (regToTensorEquiv B).symm (TwistBim.regEquiv data k Z).1 := fun k Z ↦ by
          rw [← DirectSum.lof_eq_of R (M := TwistBim data (regΔ U))]
          exact DirectSum.toModule_lof (M := TwistBim data (regΔ U)) R k Z
        rw [LinearMap.comp_apply, twistBimDGM_of_d, LinearMap.comp_apply]
        erw [hof, hof]
        apply (regToTensorEquiv B).injective
        rw [LinearEquiv.apply_symm_apply, regToTensorEquiv_d, LinearEquiv.apply_symm_apply]
        have hd := TwistBim.regEquiv_symm_d data (TwistBim.regEquiv data m X)
        rw [(TwistBim.regEquiv data m).symm_apply_apply] at hd
        rw [hd, (TwistBim.regEquiv data (m + 1)).apply_symm_apply] }

private lemma twistBimRegEquivDGM_bijective {U : DifferentialGradedAlgebra.{0, 0} R}
    {α : Type} [Fintype α] [DecidableEq α] (data : TwistCol.Data U α) :
    Function.Bijective (twistBimRegEquivDGM data).toFun := by
  let B := TwistEnd.dga data
  let inv : (regΔ B).M →ₗ[R] (twistBimDGM data (regΔ U)).M :=
    (DirectSum.toModule R ℤ (twistBimDGM data (regΔ U)).M fun m ↦
      (DirectSum.lof R ℤ (TwistBim data (regΔ U)) m).comp (TwistBim.regEquiv data m).symm.toLinearMap).comp
      ((DirectSum.decomposeLinearEquiv B.grading).toLinearMap.comp (regToTensorEquiv B).toLinearMap)
  refine Function.bijective_iff_has_inverse.mpr ⟨inv, fun x ↦ ?_, fun y ↦ ?_⟩
  · induction x using DirectSum.induction_on with
    | zero => simp [map_zero]
    | add x₁ x₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | of m X =>
      have h1 : (twistBimRegEquivDGM data).toFun (DirectSum.of (TwistBim data (regΔ U)) m X) =
          (regToTensorEquiv B).symm (TwistBim.regEquiv data m X).1 := by
        rw [← DirectSum.lof_eq_of R (M := TwistBim data (regΔ U))]
        exact DirectSum.toModule_lof (M := TwistBim data (regΔ U)) R m X
      rw [h1]; dsimp only [inv]
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
        LinearEquiv.apply_symm_apply, DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_coe B.grading,
        ← DirectSum.lof_eq_of R (M := fun i ↦ ↥(B.grading i))]
      exact (DirectSum.toModule_lof (M := fun i ↦ ↥(B.grading i)) R m _).trans
        (congrArg (DirectSum.of (TwistBim data (regΔ U)) m) ((TwistBim.regEquiv data m).symm_apply_apply X))
  · induction y using DirectSum.Decomposition.inductionOn (regΔ B).grading with
    | zero => simp [map_zero]
    | add y₁ y₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | @homogeneous m y =>
      have hy : regToTensorEquiv B y.1 ∈ B.grading m := (regToTensorEquiv_mem B).mp y.2
      dsimp only [inv]
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
        DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem B.grading hy,
        ← DirectSum.lof_eq_of R (M := fun i ↦ ↥(B.grading i))]
      erw [DirectSum.toModule_lof (M := fun i ↦ ↥(B.grading i)) R m ⟨regToTensorEquiv B y.1, hy⟩]
      dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      erw [DirectSum.toModule_lof (M := TwistBim data (regΔ U)) R m]
      dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Submodule.coe_subtype]
      rw [(TwistBim.regEquiv data m).apply_symm_apply, LinearEquiv.symm_apply_apply]

private lemma dlqi_envMult_mul_pt {A : DifferentialGradedAlgebra.{0, 0} R} (u e : (E A).A) :
    (regToTensorEquiv A).symm (envMult A (u * e)) =
      op e • (regToTensorEquiv A).symm (envMult A u) := by
  induction u using Env.induction_pt A generalizing e with
  | h0 => rw [zero_mul, map_zero, map_zero, smul_zero]
  | hadd u₁ u₂ h₁ h₂ =>
    rw [add_mul, map_add, map_add, map_add]
    exact (congrArg₂ (· + ·) (h₁ e) (h₂ e)).trans (smul_add _ _ _).symm
  | hpt p₁ q₁ r₁ s₁ hr₁ hs₁ =>
  induction e using Env.induction_pt A with
  | h0 => rw [mul_zero, map_zero, map_zero, op_zero, zero_smul (M₀ := (E A).Aᵐᵒᵖ)]
  | hadd e₁ e₂ h₁ h₂ =>
    rw [mul_add, map_add, map_add, h₁, h₂]
    exact (add_smul (op e₁) (op e₂) _).symm
  | hpt p₂ q₂ r₂ s₂ hr₂ hs₂ =>
    apply (regToTensorEquiv A).injective
    rw [LinearEquiv.apply_symm_apply, pt_mul A hr₁ hs₁ hr₂ hs₂, Units.smul_def, map_zsmul,
      dlp_envMult_pt, dlp_envMult_pt,
      show pt A r₂ s₂ = pt A r₂ 1 * pt A 1 s₂ by
        rw [pt_mul A hr₂ (SetLike.one_mem_graded A.grading) (SetLike.one_mem_graded A.grading) hs₂]; simp,
      op_mul, mul_smul]
    have hL : op (pt A r₂ 1) • (regToTensorEquiv A).symm (r₁ * s₁) =
        (regToTensorEquiv A).symm (((p₂ * (p₁ + q₁)).negOnePow : ℤ) • (r₂ * (r₁ * s₁))) := by
      apply (regToTensorEquiv A).injective
      rw [LinearEquiv.apply_symm_apply]
      have hl := dlp_regToTensor_left_smul_pt hr₂ (SetLike.mul_mem_graded hr₁ hs₁)
      rw [bimLMul_of_mem (regΔ A) hr₂, map_zsmul] at hl
      have hl' := congrArg (((p₂ * (p₁ + q₁)).negOnePow : ℤ) • ·) hl
      dsimp only at hl'
      rw [mul_comm (p₁ + q₁) p₂, smul_smul, ← Units.val_mul, ← Int.negOnePow_add,
        show p₂ * (p₁ + q₁) + p₂ * (p₁ + q₁) = 2 * (p₂ * (p₁ + q₁)) by ring,
        Int.negOnePow_two_mul, Units.val_one, one_zsmul] at hl'
      exact hl'
    rw [hL, show op (pt A 1 s₂) • _ = bimRMul (regΔ A) _ s₂ from rfl,
      dlp_regToTensor_right_smul_pt, smul_mul_assoc, mul_assoc, mul_assoc, mul_assoc]
    congr 1; congr 1; exact congrArg Int.negOnePow (by ring)

private lemma dlqi_envMult_mem {A : DifferentialGradedAlgebra.{0, 0} R} {m : ℤ} {u : (E A).A}
    (hu : u ∈ (E A).grading m) : envMult A u ∈ A.grading m := by
  change u ∈ DifferentialGradedAlgebra.tensorProductGrading (oppAlgebra A) A m at hu
  refine Submodule.span_induction (p := fun z _ ↦ envMult A z ∈ A.grading m)
    ?_ (by simp)
    (fun z₁ z₂ _ _ h₁ h₂ ↦ by rw [map_add]; exact add_mem h₁ h₂)
    (fun c z _ hz ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hz) hu
  rintro _ ⟨p, q, r', s, hr', hs, rfl, rfl⟩
  obtain ⟨r, rfl⟩ := (lo A).surjective r'
  have hr : r ∈ A.grading p := by
    have := ((opposite R A).mem_grading_iff p (lo A r)).mp hr'
    rwa [equiv_lo] at this
  change envMult A (pt A r s) ∈ A.grading (p + q)
  rw [dlp_envMult_pt]
  exact SetLike.mul_mem_graded hr hs

private lemma dlqi_envMult_d {A : DifferentialGradedAlgebra.{0, 0} R} (u : (E A).A) :
    envMult A ((E A).d u) = A.d (envMult A u) := by
  induction u using Env.induction_pt A with
  | h0 => simp [map_zero]
  | hadd u₁ u₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | hpt p q r s hr hs =>
    rw [pt_d A hr s, map_add, map_zsmul, dlp_envMult_pt, dlp_envMult_pt, dlp_envMult_pt,
      A.leibniz p q r s hr hs]

end Helpers

section MainTheorems

variable (R : Type) [CommRing R]

/-- The `Env.E (TwistEnd.dga (p1SuccDataU R true))`-linear map induced by a `P1DiagDualLift R`. -/
def p1DiagDualLiftMap (Lv : P1DiagDualLift R) :
    TwistCol.module (TwistCol.push (envMap (p1DualRho R)) (p1DiagResDualData R)) ⟶
      twistBimDGM (p1SuccDataU R true) (TwistCol.module (p1DiagResDualDataUT R)) :=
  twistColLiftMap (ψ := p1DualLocU R) Lv.toLift (p1DiagResDualData_f R)

set_option maxHeartbeats 800000 in
/-- **Existence of a quasi-isomorphic `P1DiagLift R`** assuming `p1SuccHom R true` induces a
bijection on cohomology in every degree. -/
theorem exists_p1DiagLift_qi
    (hρ : ∀ m : ℤ, Function.Bijective ((p1SuccHom R true).cohomologyMap m)) :
    ∃ Ld : P1DiagLift R, DGMQuasiIso (p1DiagLiftMap R Ld) := by
  let data := p1SuccDataU R true
  let V := p1LocV R true
  let B := TwistEnd.dga data
  let φ : V.Hom B := p1SuccHom R true
  let TB := TwistCol.push (envMap (p1DualRho R)) (p1DiagResData R)
  let _ : Quiver.{0} (Fin 8) := p1DiagQuiver true
  let _ : ∀ i j : Fin 8, DecidableEq (i ⟶ j) :=
    fun i j ↦ inferInstanceAs (DecidableEq (P1DiagHom true i j))
  let TV := drinQuiverDiagPushData (p1QD R true) (p1TestsV R true)
  -- 1. `augB : TwistCol.module TB ⟶ regΔ B`
  let augB : TwistCol.module TB ⟶ regΔ B :=
    { toFun :=
        { toFun := fun x ↦ (regToTensorEquiv B).symm (∑ v : Fin 8, envMult B (TwistCol.ent TB x (.inl v)))
          map_add' := fun _ _ ↦ by simp only [TwistCol.ent_add, Pi.add_apply, map_add, Finset.sum_add_distrib]
          map_smul' := fun _ _ ↦ by simp only [RingHom.id_apply, ← map_smul, Finset.smul_sum]; rfl }
      map_smul x e := by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, map_sum, TwistCol.ent_smul, Finset.smul_sum]
        exact Finset.sum_congr rfl fun v _ ↦ dlqi_envMult_mul_pt _ e
      map_grading m x hx := regToTensorEquiv_symm_mem B (Submodule.sum_mem _ fun v _ ↦ by
        have hv := hx (.inl v)
        change TwistCol.ent TB x (.inl v) ∈ (E B).grading (m - 0) at hv
        rw [sub_zero] at hv; exact dlqi_envMult_mem hv)
      map_d := LinearMap.ext fun x ↦ by
        apply (regToTensorEquiv B).injective
        have hregd : ∀ u : B.A, regToTensorEquiv B ((regΔ B).d ((regToTensorEquiv B).symm u)) = B.d u := fun u ↦ by
          rw [regToTensorEquiv_d, LinearEquiv.apply_symm_apply]
        change ∑ v : Fin 8, envMult B (TwistCol.ent TB ((TwistCol.module TB).d x) (.inl v)) =
          regToTensorEquiv B ((regΔ B).d ((regToTensorEquiv B).symm (∑ v : Fin 8, envMult B (TwistCol.ent TB x (.inl v)))))
        rw [hregd, map_sum]
        have hlhs : ∀ v : Fin 8, envMult B (TwistCol.ent TB ((TwistCol.module TB).d x) (.inl v)) =
            (∑ s : P1DiagIdx, envMult B (TB.δ (.inl v) s * TwistCol.ent TB x s)) +
            B.d (envMult B (TwistCol.ent TB x (.inl v))) := fun v ↦ by
          rw [TwistCol.ent_d, map_add, map_sum, map_zsmul, dlqi_envMult_d,
            show TwistCol.sgn TB (.inl v) = 1 from rfl, one_zsmul]
        simp_rw [hlhs]; rw [Finset.sum_add_distrib]
        suffices hz : ∑ v : Fin 8, ∑ s : P1DiagIdx, envMult B (TB.δ (.inl v) s * TwistCol.ent TB x s) = 0 by
          rw [hz, zero_add]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        cases s with
        | inl _ =>
          exact Finset.sum_eq_zero fun _ _ ↦ by
            change envMult B ((envMap (p1DualRho R)).toAlgebraHom 0 * _) = 0
            rw [map_zero, zero_mul, map_zero]
        | inr α =>
          have hterm : ∀ v : Fin 8, envMult B (TB.δ (.inl v) (.inr α) * TwistCol.ent TB x (.inr α)) =
              regToTensorEquiv B (op (TwistCol.ent TB x (.inr α)) •
                (regToTensorEquiv B).symm (envMult B (TB.δ (.inl v) (.inr α)))) := fun v ↦ by
            rw [← dlqi_envMult_mul_pt, LinearEquiv.apply_symm_apply]
          rw [show (∑ v : Fin 8, envMult B (TB.δ (.inl v) (.inr α) * TwistCol.ent TB x (.inr α))) =
              regToTensorEquiv B (op (TwistCol.ent TB x (.inr α)) •
                (regToTensorEquiv B).symm (∑ v : Fin 8, envMult B (TB.δ (.inl v) (.inr α)))) by
            rw [map_sum, Finset.smul_sum, map_sum]; exact Finset.sum_congr rfl fun v _ ↦ hterm v]
          have hs0 : ∑ v : Fin 8, envMult B (TB.δ (.inl v) (.inr α)) = 0 := by
            have h1 : ∀ v : Fin 8, envMult B (TB.δ (.inl v) (.inr α)) =
                (if v = α.2.1 then (p1DualRho R).toAlgebraHom (ofArrow α.2.2) else 0) -
                (if v = α.1 then (p1DualRho R).toAlgebraHom (ofArrow α.2.2) else 0) := fun v ↦ by
              change envMult B ((envMap (p1DualRho R)).toAlgebraHom (diagVertCoeff (p1QD R true) v α)) = _
              have hpt_mult : ∀ r s : (p1QD R true).algebra.A,
                  envMult B ((envMap (p1DualRho R)).toAlgebraHom (pt (p1PinFD R).toDGA r s)) =
                    (p1DualRho R).toAlgebraHom (r * s) := fun r s ↦ by
                rw [dlp_envMap_pt, dlp_envMult_pt, map_mul]
              unfold diagVertCoeff
              rw [map_sub, map_sub]
              refine congrArg₂ (· - ·) ?_ ?_
              · split_ifs with hv
                · subst hv
                  rw [show pt (p1QD R true).algebra (vertexIdempotent R _) (ofArrow α.2.2) =
                      pt (p1PinFD R).toDGA (vertexIdempotent R _) (ofArrow α.2.2) from rfl, hpt_mult]
                  congr 1; exact vertexIdempotent_mul_ofArrow_self α.2.2
                · rw [map_zero, map_zero]
              · split_ifs with hv
                · subst hv
                  rw [show pt (p1QD R true).algebra (ofArrow α.2.2) (vertexIdempotent R _) =
                      pt (p1PinFD R).toDGA (ofArrow α.2.2) (vertexIdempotent R _) from rfl, hpt_mult]
                  congr 1; exact ofArrow_mul_vertexIdempotent_self α.2.2
                · rw [map_zero, map_zero]
            simp [h1, Finset.sum_sub_distrib]
          rw [hs0, map_zero, smul_zero, map_zero] }
  -- 2. `augB` is a quasi-isomorphism via `TV → TB → regΔ B` and `TV → regΔ V → regΔ B`
  have hφ_qi : DGMQuasiIso (dgaHomGround φ) := dgmQuasiIso_dgaHomGround φ hρ
  have hB_kp : kProj (groundDGA R) (restrictScalars (baseHom B) (regularModule B)) :=
    kProj_ground_twistEnd data SuccIdx.wt (p1SuccDataU_wt R true) (kProj_ground_p1LocU R)
  have hEnv_qi : DGMQuasiIso (dgaHomGround (envMap φ)) :=
    dgmQuasiIso_envMap φ hφ_qi (kProj_ground_p1LocV R) hB_kp
  have hPush_qi : DGMQuasiIso (twistColPushMap (envMap φ) TV) :=
    twistColPushMap_quasiIso (envMap φ) hEnv_qi TV p1DiagRank fun j i hδ ↦
      p1DiagResData_delta_rank R j i fun h0 ↦ hδ (by
        change (envMap (p1LocVHom R true)).toAlgebraHom ((p1DiagResData R).δ j i) = 0; rw [h0, map_zero])
  have hcomp_eq : (envMap φ).comp (envMap (p1LocVHom R true)) = envMap (p1DualRho R) := by
    apply dgaHom_ext; intro e
    exact (dlp_envMap_comp φ (p1LocVHom R true) e).symm
  let pushVB : TwistCol.module TV ⟶ restrictScalars (envMap φ) (TwistCol.module TB) :=
    { toFun :=
        { toFun := fun y ↦ (⟨fun i ↦ (envMap φ).toAlgebraHom (TwistCol.ent TV y i), fun i ↦ by
            have := TwistCol.f_ent TV y i
            have := congrArg (envMap φ).toAlgebraHom this
            rw [map_mul] at this
            exact (congrArg (· * _) (congrArg (fun g : (E (p1PinFD R).toDGA).Hom (E B) ↦
              g.toAlgebraHom ((p1DiagResData R).f i)) hcomp_eq)).symm.trans this⟩ : TwistCol.sub TB)
          map_add' := fun _ _ ↦ TwistCol.ent_ext TB (funext fun _ ↦ map_add _ _ _)
          map_smul' := fun c y ↦ TwistCol.ent_ext TB (funext fun i ↦ by
            change (envMap φ).toAlgebraHom (c • TwistCol.ent TV y i) =
              c • (envMap φ).toAlgebraHom (TwistCol.ent TV y i)
            exact map_smul _ _ _) }
      map_smul y e := TwistCol.ent_ext TB (funext fun _ ↦ map_mul _ _ _)
      map_grading m y hy i := (envMap φ).map_grading (m - TV.deg i) _ (hy i)
      map_d := LinearMap.ext fun y ↦ TwistCol.ent_ext TB (funext fun j ↦ by
        show (envMap φ).toAlgebraHom (TwistCol.ent TV ((TwistCol.module TV).d y) j) =
          TwistCol.ent TB ((TwistCol.module TB).d ⟨fun i ↦ (envMap φ).toAlgebraHom (TwistCol.ent TV y i), _⟩) j
        rw [TwistCol.ent_d, TwistCol.ent_d, map_add, map_sum, map_zsmul, (envMap φ).map_d]
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_mul]; congr 1
        exact congrArg (fun g : (E (p1PinFD R).toDGA).Hom (E B) ↦ g.toAlgebraHom ((p1DiagResData R).δ j i)) hcomp_eq) }
  let TB' := TwistCol.push (envMap φ) TV
  have hfeq : ∀ i, TB'.f i = TB.f i := fun i ↦
    congrArg (fun g : (E (p1PinFD R).toDGA).Hom (E B) ↦ g.toAlgebraHom ((p1DiagResData R).f i)) hcomp_eq
  have hδeq : ∀ j i, TB'.δ j i = TB.δ j i := fun j i ↦
    congrArg (fun g : (E (p1PinFD R).toDGA).Hom (E B) ↦ g.toAlgebraHom ((p1DiagResData R).δ j i)) hcomp_eq
  let eN : (TwistCol.module TB').M ≃ₗ[R] (TwistCol.module TB).M :=
    { toFun := fun y ↦ ⟨fun i ↦ TwistCol.ent TB' y i, fun i ↦ by rw [← hfeq i]; exact TwistCol.f_ent TB' y i⟩
      invFun := fun y ↦ ⟨fun i ↦ TwistCol.ent TB y i, fun i ↦ by rw [hfeq i]; exact TwistCol.f_ent TB y i⟩
      left_inv := fun y ↦ TwistCol.ent_ext TB' rfl
      right_inv := fun y ↦ TwistCol.ent_ext TB rfl
      map_add' := fun _ _ ↦ TwistCol.ent_ext TB rfl
      map_smul' := fun _ _ ↦ TwistCol.ent_ext TB rfl }
  have hPushVB_qi : DGMQuasiIso pushVB :=
    dgmQuasiIso_of_toFun_eq hPush_qi (LinearEquiv.refl R _) eN
      (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ Iff.rfl) (fun _ ↦ rfl)
      (fun y ↦ TwistCol.ent_ext TB (funext fun j ↦ by
        show TwistCol.ent TB' ((TwistCol.module TB').d y) j = TwistCol.ent TB ((TwistCol.module TB).d (eN y)) j
        rw [TwistCol.ent_d, TwistCol.ent_d]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [hδeq j i]; rfl))
      (fun _ ↦ TwistCol.ent_ext TB rfl)
  let φReg : regΔ V ⟶ restrictScalars (envMap φ) (regΔ B) := dlqi_regHom φ
  have hφReg_qi : DGMQuasiIso φReg := dlqi_regHom_quasiIso φ hφ_qi
  have hsq : pushVB ≫ (restrictScalarsFunctor (envMap φ)).map augB =
      drinQuiverDiagAug (p1QD R true) (p1TestsV R true) ≫ φReg :=
    DifferentialGradedModule.Hom.ext (LinearMap.ext fun y ↦ by
      apply (regToTensorEquiv B).injective
      change regToTensorEquiv B ((regToTensorEquiv B).symm (∑ v : Fin 8, envMult B ((envMap φ).toAlgebraHom (TwistCol.ent TV y (.inl v))))) =
        regToTensorEquiv B ((regToTensorEquiv B).symm (φ.toAlgebraHom (regToTensorEquiv V
          ((drinQuiverDiagAug (p1QD R true) (p1TestsV R true)).toFun y))))
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      have haugV : regToTensorEquiv V ((drinQuiverDiagAug (p1QD R true) (p1TestsV R true)).toFun y) =
          ∑ v : Fin 8, envMult V (TwistCol.ent TV y (.inl v)) := by
        change regToTensorEquiv V ((regToTensorEquiv V).symm (∑ v : Fin 8, envMult V (TwistCol.ent TV y (.inl v)))) = _
        exact LinearEquiv.apply_symm_apply _ _
      rw [haugV, map_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      induction TwistCol.ent TV y (.inl v) using Env.induction_pt V with
      | h0 => simp [map_zero]
      | hadd _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
      | hpt _ _ a b _ _ => rw [dlp_envMap_pt, dlp_envMult_pt, dlp_envMult_pt, map_mul])
  have hAugB_qi : DGMQuasiIso augB := (dgmQuasiIso_restrict (envMap φ)).1
    (dgmQuasiIso_of_comp_left hPushVB_qi
      (hsq.symm ▸ dgmQuasiIso_comp (drinQuiverDiag_aug_quasiIso (p1QD R true) (p1TestsV R true)) hφReg_qi))
  -- 3. Apply `exists_p1DiagLift_with_homotopy` and compare with `augB`
  obtain ⟨Ld, h, hh_d⟩ := exists_p1DiagLift_with_homotopy R
  let hReg : P1DiagIdx → (regΔ B).M := fun s ↦ (regToTensorEquiv B).symm (TwistBim.regEquiv data _ (h s)).1
  have hcomp_qi : DGMQuasiIso (p1DiagLiftMap R Ld ≫ twistBimDGMMap data (p1DiagResAugT R) ≫ twistBimRegEquivDGM data) :=
    dgmQuasiIso_of_twistCol_homotopy hReg
      (fun s ↦ regToTensorEquiv_symm_mem B (TwistBim.regEquiv data _ (h s)).2)
      (fun s ↦ by
        apply (regToTensorEquiv B).injective
        have hLHS : regToTensorEquiv B ((regΔ B).d (hReg s)) =
            (TwistBim.regEquiv data _ (TwistBim.d (h s))).1 := by
          dsimp only [hReg]
          rw [regToTensorEquiv_d, LinearEquiv.apply_symm_apply]
          have hd := TwistBim.regEquiv_symm_d data (TwistBim.regEquiv data _ (h s))
          rw [(TwistBim.regEquiv data _).symm_apply_apply] at hd
          rw [hd, (TwistBim.regEquiv data _).apply_symm_apply]
        have hof : ∀ (k : ℤ) (Z : TwistBim data (regΔ (p1LocU R true)) k),
            (twistBimRegEquivDGM data).toFun (DirectSum.of (TwistBim data (regΔ (p1LocU R true))) k Z) =
              (regToTensorEquiv B).symm (TwistBim.regEquiv data k Z).1 := fun k Z ↦ by
          rw [← DirectSum.lof_eq_of R (M := TwistBim data (regΔ (p1LocU R true)))]
          exact DirectSum.toModule_lof (M := TwistBim data (regΔ (p1LocU R true))) R k Z
        have hg_s : regToTensorEquiv B ((p1DiagLiftMap R Ld ≫ twistBimDGMMap data (p1DiagResAugT R) ≫
            twistBimRegEquivDGM data).toFun (TwistCol.gen TB s)) =
            (TwistBim.regEquiv data _ (TwistBim.map (p1DiagResAugT R) (Ld.toLift.κ s))).1 := by
          change regToTensorEquiv B ((twistBimRegEquivDGM data).toFun ((twistBimDGMMap data (p1DiagResAugT R)).toFun
            ((twistColLiftMap (ψ := p1DualLocU R) Ld.toLift (p1DiagResData_f R)).toFun (TwistCol.gen TB s)))) = _
          rw [twistColLiftMap_gen, twistBimDGMMap_of, hof, LinearEquiv.apply_symm_apply]
        have hf_s : regToTensorEquiv B (augB.toFun (TwistCol.gen TB s)) =
            match s with | .inl v => (p1DualRho R).toAlgebraHom ((p1PinFD R).idem v) | .inr _ => 0 := by
          change regToTensorEquiv B ((regToTensorEquiv B).symm (∑ v : Fin 8, envMult B (TwistCol.ent TB (TwistCol.gen TB s) (.inl v)))) = _
          rw [LinearEquiv.apply_symm_apply]
          cases s with
          | inl v =>
            rw [Finset.sum_eq_single v (fun w _ hw ↦ by rw [TwistCol.ent_gen, Pi.single_eq_of_ne (fun h ↦ hw (Sum.inl.inj h)), map_zero]) (by simp),
              TwistCol.ent_gen, Pi.single_eq_same]
            change envMult B ((envMap (p1DualRho R)).toAlgebraHom (pt (p1PinFD R).toDGA ((p1PinFD R).idem v) ((p1PinFD R).idem v))) = _
            rw [dlp_envMap_pt, dlp_envMult_pt, ← map_mul, (p1PinFD R).idem_self]
          | inr α => exact Finset.sum_eq_zero fun v _ ↦ by rw [TwistCol.ent_gen, Pi.single_eq_of_ne Sum.inl_ne_inr, map_zero]
        have hsum_s : regToTensorEquiv B (∑ r : P1DiagIdx, op (TB.δ r s) • hReg r) =
            ∑ r : P1DiagIdx, regToTensorEquiv B ((twistBimRegEquivDGM data).toFun
              (DirectSum.of (TwistBim data (regΔ (p1LocU R true))) _
                (TwistBim.envAct data (regΔ (p1LocU R true)) (h r) (TB.δ_mem r s)))) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          have hsm := (twistBimRegEquivDGM data).map_smul (DirectSum.of (TwistBim data (regΔ (p1LocU R true))) _ (h r)) (TB.δ r s)
          rw [twistBimDGM_of_smul data (regΔ (p1LocU R true)) (h r) (TB.δ_mem r s)] at hsm
          congr 1
          rw [show hReg r = (twistBimRegEquivDGM data).toFun (DirectSum.of (TwistBim data (regΔ (p1LocU R true))) _ (h r)) from (hof _ _).symm]
          exact hsm.symm
        rw [hLHS, map_sub, map_sub, hg_s, hf_s, hsum_s]
        refine TwistEnd.ext data fun j l ↦ ?_
        have h1 := congrArg (regToTensorEquiv (p1LocU R true)) (hh_d s j l)
        have hval_sub : ∀ x y : B.A, TwistEnd.val data (x - y) j l = TwistEnd.val data x j l - TwistEnd.val data y j l := fun _ _ ↦ rfl
        have hval_sum : ∀ f : P1DiagIdx → B.A, TwistEnd.val data (∑ r, f r) j l = ∑ r, TwistEnd.val data (f r) j l := fun f ↦
          Finset.univ.induction_on rfl fun a s ha ih ↦ by simp only [Finset.sum_insert ha, ← ih]; rfl
        change regToTensorEquiv (p1LocU R true) ((TwistBim.d (h s)).val j l) = _
        rw [h1, map_sub, map_sub, map_sum, hval_sub, hval_sub, hval_sum]
        refine congrArg₂ (· - ·) (congrArg₂ (· - ·) ?_ rfl) (Finset.sum_congr rfl fun r _ ↦ ?_)
        · cases s with | inl v => exact LinearEquiv.apply_symm_apply _ _ | inr _ => exact map_zero _
        · rw [hof, LinearEquiv.apply_symm_apply]; rfl)
      hAugB_qi
  have hMap_qi : DGMQuasiIso (twistBimDGMMap data (p1DiagResAugT R)) := by
    obtain ⟨hs, hi⟩ := TwistBim.map_quasiIso (data := data) (p1DiagResAugT R) (p1DiagResAugT_quasiIso R)
      SuccIdx.wt (p1SuccDataU_wt R true)
    refine ⟨fun m y hy hdy ↦ ?_, fun m x hx hdx ⟨y, hy, hdy⟩ ↦ ?_⟩
    · obtain ⟨Y, hY⟩ := hy
      have hY' : y = DirectSum.of (TwistBim data (regΔ (p1LocU R true))) m Y := by
        rw [← hY, DirectSum.lof_eq_of R (M := TwistBim data (regΔ (p1LocU R true)))]
      rw [hY', twistBimDGM_of_d] at hdy
      obtain ⟨X, H, hXd, hHd⟩ := hs m Y (DirectSum.of_injective (m + 1) (hdy.trans (map_zero _).symm))
      refine ⟨DirectSum.of _ m X, DirectSum.of _ (m - 1) H, ⟨X, by rw [DirectSum.lof_eq_of R]⟩,
        by rw [twistBimDGM_of_d, hXd, map_zero], ⟨H, by rw [DirectSum.lof_eq_of R]⟩, ?_⟩
      rw [hY', twistBimDGM_of_d, twistBimDGMMap_of,
        ← map_sub (DirectSum.of (TwistBim data (regΔ (p1LocU R true))) m)]
      have hc : ∀ {a b : ℤ} (hab : a = b) (U₁ : TwistBim data (regΔ (p1LocU R true)) a)
          (U₂ : TwistBim data (regΔ (p1LocU R true)) b), (∀ j l, U₁.val j l = U₂.val j l) →
          DirectSum.of _ a U₁ = DirectSum.of _ b U₂ := by rintro a _ rfl U₁ U₂ hu; exact congrArg _ (TwistBim.ext hu)
      exact hc (sub_add_cancel m 1) _ _ hHd
    · obtain ⟨X, hX⟩ := hx
      obtain ⟨Y, hY⟩ := hy
      have hX' : x = DirectSum.of (TwistBim data (TwistCol.module (p1DiagResDataUT R))) (m + 1) X := by
        rw [← hX, DirectSum.lof_eq_of R (M := TwistBim data (TwistCol.module (p1DiagResDataUT R)))]
      have hY' : y = DirectSum.of (TwistBim data (regΔ (p1LocU R true))) m Y := by
        rw [← hY, DirectSum.lof_eq_of R (M := TwistBim data (regΔ (p1LocU R true)))]
      rw [hX', twistBimDGM_of_d] at hdx
      rw [hY', hX', twistBimDGM_of_d, twistBimDGMMap_of] at hdy
      obtain ⟨U₀, hUd⟩ := hi m X Y (DirectSum.of_injective (m + 1 + 1) (hdx.trans (map_zero _).symm))
        (DirectSum.of_injective (m + 1) hdy)
      exact ⟨DirectSum.of _ m U₀, ⟨U₀, by rw [DirectSum.lof_eq_of R]⟩, by
        rw [hX', twistBimDGM_of_d, hUd]⟩
  exact ⟨Ld, dgmQuasiIso_of_comp_right
    (dgmQuasiIso_comp hMap_qi (dgmQuasiIso_of_bijective (twistBimRegEquivDGM data) (twistBimRegEquivDGM_bijective data)))
    hcomp_qi⟩

/-- **Existence of a quasi-isomorphic `P1DiagDualLift R`** given a quasi-isomorphic `Ld : P1DiagLift R`
and invertibility of the counit of `adjD (p1SuccBim R true)`. -/
theorem exists_p1DiagDualLift_qi (Ld : P1DiagLift R)
    (hLd : DGMQuasiIso (p1DiagLiftMap R Ld))
    [hcounit : IsIso (adjD (p1SuccBim R true)).counit] :
    ∃ Lv : P1DiagDualLift R, DGMQuasiIso (p1DiagDualLiftMap R Lv) := by
  have hQI : P1EvalDualQI R Ld := p1EvalDualQI_of_kappaQI R Ld hLd hcounit
  obtain ⟨Lv, h, hh_mem, hh_d⟩ := exists_p1DiagDualLift_with_homotopy R Ld hQI
  let ev := evalDualDGM Ld.toLift (p1DiagResData_f R)
  have hev_qi : DGMQuasiIso ev := (evalDualQI_iff_dgmQuasiIso Ld.toLift (p1DiagResData_f R)).1 hQI
  have hcomp_qi : DGMQuasiIso (p1DiagDualLiftMap R Lv ≫ ev) :=
    dgmQuasiIso_of_twistCol_homotopy h hh_mem (fun s ↦ by
      refine (hh_d s).trans ?_
      congr 1; congr 1
      change p1EvalDual R Ld ((p1DiagResDualData R).deg s) (Lv.toLift.κ s) =
        ev.toFun ((p1DiagDualLiftMap R Lv).toFun (TwistCol.gen _ s))
      dsimp only [p1DiagDualLiftMap]
      rw [twistColLiftMap_gen]
      dsimp only [ev, evalDualDGM]
      rw [← DirectSum.lof_eq_of R (M := TwistBim (p1SuccDataU R true) (TwistCol.module (p1DiagResDualDataUT R)))]
      exact (DirectSum.toModule_lof R ((p1DiagResDualData R).deg s) (Lv.toLift.κ s)).symm)
      (dgmQuasiIso_id _)
  exact ⟨Lv, dgmQuasiIso_of_comp_right hev_qi hcomp_qi⟩

/-- **Existence of simultaneously quasi-isomorphic `P1DiagLift R` and `P1DiagDualLift R`** from
the Morita hypotheses on `p1SuccHom R true` / `p1SuccBim R true`. -/
theorem exists_p1DiagLifts_of_morita
    (hρ : ∀ m : ℤ, Function.Bijective ((p1SuccHom R true).cohomologyMap m))
    [IsIso (adjD (p1SuccBim R true)).counit] :
    ∃ (Ld : P1DiagLift R) (Lv : P1DiagDualLift R),
      DGMQuasiIso (p1DiagLiftMap R Ld) ∧ DGMQuasiIso (p1DiagDualLiftMap R Lv) :=
  let ⟨Ld, hLd⟩ := exists_p1DiagLift_qi R hρ
  let ⟨Lv, hLv⟩ := exists_p1DiagDualLift_qi R Ld hLd
  ⟨Ld, Lv, hLd, hLv⟩

end MainTheorems

end IntegralARC.Crossing

