/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Crossing.EvalDualHom
public import IntegralARC.Lift.ExteriorProduct
public import IntegralARC.Kernel.KProjExt

/-! # Exterior-product factorization and opposite duality for `singleEvalToHom`

Given a finite twisted complex `data : TwistCol.Data U α` with endomorphism DG algebra
`B := TwistEnd.dga data`, this file constructs:

1. `colOppMod data` (`M₁`, right DG `oppAlgebra B`-module, underlying `TwistCol.module data`)
   and `rowMod data` (`M₂`, right DG `B`-module, rows `(b ↦ u_b)` with `u_b * data.f b = u_b`),
   together with the strict right DG `Env.E B`-module isomorphism
   `twistBimRegIso data : dgExtModule M₁ M₂ ≅ twistBimDGM data (regularModule (E U))`
   carrying `x ⊗ₜ y` to the matrix `(a, b) ↦ pt U (x a) (y b)` (with sign `+1`).
2. The canonical ground-level cochain maps
   - `alpha0 data : M₁ ⟶ homDGM B M₂ (regularModule B)`,
   - `beta0 data : M₂ ⟶ homDGM (oppAlgebra B) M₁ (regularModule (oppAlgebra B))`,
   - `extHom B X₁ X₂ : extGround (homDGM B X₂ B) (homDGM Bᵒᵖ X₁ Bᵒᵖ) ⟶ homDGM (E B) (dgExtModule X₁ X₂) (regEnv B)`,
   together with naturality `extHom_natural` and the strict factorization
   `extHom_comp_alpha0_beta0` identifying `singleEvalToHom data` (conjugated by `twistBimRegIso data`)
   with `extGroundMap (alpha0 data) (beta0 data) ≫ extHom B M₁ M₂`.
3. Opposite-algebra duality: `twistColDataOpp data : TwistCol.Data (oppAlgebra U) α`
   (preserving strict weights in reverse order), `rowModToOppIso data`, and the strict DG algebra
   isomorphism `twistEndOppIso data : TwistEnd.dga (twistColDataOpp data) ≅ oppAlgebra B`
   intertwining `rowMod data` with `colOppMod (twistColDataOpp data)`.
-/

@[expose] public noncomputable section

namespace IntegralARC.Crossing

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule
  DifferentialGraded.Bimodule MulOpposite
open IntegralARC.Lift IntegralARC.Kernel IntegralARC.Kernel.Env
open scoped TensorProduct DirectSum GradedTensorProduct BigOperators

set_option backward.isDefEq.respectTransparency false

local instance (priority := high) edeAlgModHigh {R : Type 0} [CommRing R]
    (A : DifferentialGradedAlgebra.{0, 0} R) : Module R A.A := A.isAlg.toModule

local instance (priority := high) edeModModHigh {R : Type 0} [CommRing R]
    {A : DifferentialGradedAlgebra.{0, 0} R} (M : DifferentialGradedModule.{0, 0, 0} A) :
    Module R M.M := M.module

local instance (priority := high) edeModRModHigh {R : Type 0} [CommRing R]
    {A : DifferentialGradedAlgebra.{0, 0} R} (M : DifferentialGradedModule.{0, 0, 0} A) :
    Module A.Aᵐᵒᵖ M.M := M.rmodule

variable {R : Type} [CommRing R]

/-! ## Section 1: Sign helpers, `pt` identities, and `extGround` -/

section Helpers

lemma ede_negOnePow_eq {a b : ℤ} (h : Even (a - b)) :
    (a.negOnePow : ℤ) = (b.negOnePow : ℤ) :=
  dlp_negOnePow_eq h

lemma ede_negOnePow_mul (a b : ℤ) :
    (a.negOnePow : ℤ) * (b.negOnePow : ℤ) = ((a + b).negOnePow : ℤ) := by
  rw [← Units.val_mul, Int.negOnePow_add]

lemma ede_negOnePow_sq (a : ℤ) :
    (a.negOnePow : ℤ) * (a.negOnePow : ℤ) = 1 := dlp_negOnePow_sq a

lemma ede_gradedSign_smul {M : Type*} [AddCommGroup M] [Module R M] (z : ℤ) (v : M) :
    DifferentialGraded.gradedSign R z • v = (z.negOnePow : ℤ) • v := by
  rw [DifferentialGraded.gradedSign, ← Int.cast_smul_eq_zsmul R]
  rcases Int.even_or_odd z with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h1 : ((k + k).negOnePow : ℤ) = 1 := by rw [ede_negOnePow_eq (b := 0) ⟨k, by ring⟩]; rfl
    have h2 : Even (k + k).natAbs := ⟨k.natAbs, by omega⟩
    rw [h1, Int.cast_one, one_smul, h2.neg_one_pow, one_smul]
  · have h1 : ((2 * k + 1).negOnePow : ℤ) = -1 := by rw [ede_negOnePow_eq (b := 1) ⟨k, by ring⟩]; rfl
    have h2 : Odd (2 * k + 1).natAbs := ⟨(2 * k + 1).natAbs / 2, by omega⟩
    rw [h1, Int.cast_neg, Int.cast_one, h2.neg_one_pow]

lemma ede_pt_d (U : DifferentialGradedAlgebra.{0, 0} R) {p : ℤ} {r : U.A}
    (hr : r ∈ U.grading p) (s : U.A) :
    (E U).d (pt U r s) = pt U (U.d r) s + (p.negOnePow : ℤ) • pt U r (U.d s) := by
  rw [Env.pt_d U hr s]

lemma ede_bimLMul_pt (U : DifferentialGradedAlgebra.{0, 0} R) {p q r : ℤ}
    {u x y : U.A} (hu : u ∈ U.grading p) (hx : x ∈ U.grading q) (hy : y ∈ U.grading r)
    (d : ℤ) (hd : d = q + r) :
    bimLMul (regularModule (E U)) d u (pt U x y) = pt U (u * x) y := by
  subst hd
  rw [bimLMul_of_mem _ hu]
  change (((q + r) * p).negOnePow : ℤ) • (pt U x y * pt U u 1) = pt U (u * x) y
  rw [Env.pt_mul U hx hy hu (SetLike.one_mem_graded _), mul_one, Units.smul_def, smul_smul, ede_negOnePow_mul]
  have h0 : (((q + r) * p + (r * p + q * p)).negOnePow : ℤ) = 1 := by
    rw [ede_negOnePow_eq (b := 0) ⟨q * p + r * p, by ring⟩]; rfl
  rw [h0, one_zsmul]

lemma ede_bimRMul_pt (U : DifferentialGradedAlgebra.{0, 0} R) (x y v : U.A) :
    bimRMul (regularModule (E U)) (pt U x y) v = pt U x (y * v) :=
  Env.pt_mul_pt_one U x y v

lemma ede_envSwapLin_pt (B : DifferentialGradedAlgebra.{0, 0} R) {p q : ℤ}
    {r s : B.A} (hr : r ∈ B.grading p) (hs : s ∈ B.grading q) :
    envSwapLin B (pt B r s) = ((p * q).negOnePow : ℤ) • pt B s r :=
  envSwapLin_pt B hr hs

lemma ede_regEnv_pt_pt (B : DifferentialGradedAlgebra.{0, 0} R) {dx₁ dx₂ dP dQ : ℤ}
    {x₁ x₂ P Q : B.A} (hx₁ : x₁ ∈ B.grading dx₁) (hx₂ : x₂ ∈ B.grading dx₂)
    (hP : P ∈ B.grading dP) (hQ : Q ∈ B.grading dQ) :
    HSMul.hSMul (β := (regEnv B).M) (op (pt B P Q)) (pt B x₁ x₂) =
      (((dx₁ + dx₂) * (dP + dQ) + dP * dQ + dP * dx₁ + dQ * dx₁).negOnePow : ℤ) •
        pt B (x₁ * Q) (P * x₂) := by
  rw [regEnv_smul_of_mem B (pt_mem B hx₁ hx₂) (pt_mem B hP hQ),
    ede_envSwapLin_pt B hP hQ, smul_mul_assoc, Env.pt_mul B hQ hP hx₁ hx₂,
    Units.smul_def, smul_smul, smul_smul, ede_negOnePow_mul, ede_negOnePow_mul]
  exact congrArg (· • _) (ede_negOnePow_eq ⟨0, by ring⟩)

/-- Ground-level external tensor product of two `groundDGA R`-modules. -/
abbrev extGround (M₁ M₂ : DifferentialGradedModule.{0, 0, 0} (groundDGA R)) :
    DifferentialGradedModule.{0, 0, 0} (groundDGA R) :=
  restrictScalars (baseHom (tensorProduct (groundDGA R) (groundDGA R))) (dgExtModule M₁ M₂)

/-- Functoriality of `extGround` on morphisms. -/
abbrev extGroundMap {M₁ M₂ N₁ N₂ : DifferentialGradedModule.{0, 0, 0} (groundDGA R)}
    (f₁ : M₁ ⟶ N₁) (f₂ : M₂ ⟶ N₂) : extGround M₁ M₂ ⟶ extGround N₁ N₂ :=
  (restrictScalarsFunctor (baseHom (tensorProduct (groundDGA R) (groundDGA R)))).map (dgExtMap f₁ f₂)

lemma extGroundMap_tmul {M₁ M₂ N₁ N₂ : DifferentialGradedModule.{0, 0, 0} (groundDGA R)}
    (f₁ : M₁ ⟶ N₁) (f₂ : M₂ ⟶ N₂) (m₁ : M₁.M) (m₂ : M₂.M) :
    (extGroundMap f₁ f₂).toFun (m₁ ⊗ₜ[R] m₂) = f₁.toFun m₁ ⊗ₜ[R] f₂.toFun m₂ := rfl

lemma dgExtAct_pt {B : DifferentialGradedAlgebra.{0, 0} R}
    (M₁ : DifferentialGradedModule.{0, 0, 0} (oppAlgebra B))
    (M₂ : DifferentialGradedModule.{0, 0, 0} B)
    {dP q : ℤ} {P : B.A} (hP : P ∈ B.grading dP) (Q : B.A)
    (m₁ : M₁.M) {m₂ : M₂.M} (hm₂ : m₂ ∈ M₂.grading q) :
    HSMul.hSMul (β := (dgExtModule M₁ M₂).M) (op (pt B P Q)) (m₁ ⊗ₜ[R] m₂) =
      ((dP * q).negOnePow : ℤ) • ((op (lo B P) • m₁) ⊗ₜ[R] (op Q • m₂)) :=
  dgExtAct_tmul M₁ M₂ ⟨lo B P, lo_mem B hP⟩ Q m₁ ⟨m₂, hm₂⟩

/-- Restricting `dgExtModule M₁ M₂` to `groundDGA R` coincides with `extGround` of the
restrictions. -/
def dgExtRestrictBaseIso {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
    (M₁ : DifferentialGradedModule.{0, 0, 0} A₁) (M₂ : DifferentialGradedModule.{0, 0, 0} A₂) :
    restrictScalars (baseHom (tensorProduct A₁ A₂)) (dgExtModule M₁ M₂) ≅
      extGround (restrictScalars (baseHom A₁) M₁) (restrictScalars (baseHom A₂) M₂) :=
  Hom.isoOfBijective
    { toFun := LinearMap.id
      map_smul := fun x r ↦ by
        let rR : R := r
        have h1 : ∀ {C : DifferentialGradedAlgebra.{0, 0} R} (X : DifferentialGradedModule.{0, 0, 0} C)
            (z : X.M), op ((baseHom C).toAlgebraHom r) • z = rR • z := fun {C} X z ↦ by
          change op (algebraMap R C.A rR) • z = rR • z
          rw [Algebra.algebraMap_eq_smul_one, MulOpposite.op_smul, X.isScalarTower.smul_assoc, op_one, one_smul]
        exact (h1 (dgExtModule M₁ M₂) x).trans
          (h1 (dgExtModule (restrictScalars (baseHom A₁) M₁) (restrictScalars (baseHom A₂) M₂)) x).symm
      map_grading := fun _ _ hx ↦ hx
      map_d := rfl }
    Function.bijective_id

lemma ede_smul_ground {C : DifferentialGradedAlgebra.{0, 0} R}
    (X : DifferentialGradedModule.{0, 0, 0} C) (x : X.M) (r : (groundDGA R).A) :
    HSMul.hSMul (β := (restrictScalars (baseHom C) X).M) (op r) x = (show R from r) • x := by
  let rR : R := r
  change op (algebraMap R C.A rR) • x = rR • x
  rw [Algebra.algebraMap_eq_smul_one, MulOpposite.op_smul, smul_assoc, op_one, one_smul]

private lemma ede_val_add {U : DifferentialGradedAlgebra.{0, 0} R} {α : Type} [Fintype α] [DecidableEq α]
    (data : TwistCol.Data U α) (M N : TwistEnd.sub data) (j i : α) :
    TwistEnd.val data (M + N) j i = TwistEnd.val data M j i + TwistEnd.val data N j i := rfl

private lemma ede_val_sub {U : DifferentialGradedAlgebra.{0, 0} R} {α : Type} [Fintype α] [DecidableEq α]
    (data : TwistCol.Data U α) (M N : TwistEnd.sub data) (j i : α) :
    TwistEnd.val data (M - N) j i = TwistEnd.val data M j i - TwistEnd.val data N j i := rfl

private lemma ede_val_smul {U : DifferentialGradedAlgebra.{0, 0} R} {α : Type} [Fintype α] [DecidableEq α]
    (data : TwistCol.Data U α) (c : R) (M : TwistEnd.sub data) (j i : α) :
    TwistEnd.val data (c • M) j i = c • TwistEnd.val data M j i := rfl

private lemma ede_val_zsmul {U : DifferentialGradedAlgebra.{0, 0} R} {α : Type} [Fintype α] [DecidableEq α]
    (data : TwistCol.Data U α) (c : ℤ) (M : TwistEnd.sub data) (j i : α) :
    TwistEnd.val data (c • M) j i = c • TwistEnd.val data M j i := rfl

private lemma ede_val_addA {U : DifferentialGradedAlgebra.{0, 0} R} {α : Type} [Fintype α] [DecidableEq α]
    (data : TwistCol.Data U α) (M N : (TwistEnd.dga data).A) (j i : α) :
    TwistEnd.val data (M + N) j i = TwistEnd.val data M j i + TwistEnd.val data N j i := rfl

private lemma ede_val_smulA {U : DifferentialGradedAlgebra.{0, 0} R} {α : Type} [Fintype α] [DecidableEq α]
    (data : TwistCol.Data U α) (c : R) (M : (TwistEnd.dga data).A) (j i : α) :
    TwistEnd.val data (c • M) j i = c • TwistEnd.val data M j i := rfl

private lemma ede_val_sum {U : DifferentialGradedAlgebra.{0, 0} R} {α β : Type} [Fintype α] [DecidableEq α]
    (data : TwistCol.Data U α) (s : Finset β) (g : β → TwistEnd.sub data) (j i : α) :
    TwistEnd.val data (∑ b ∈ s, g b) j i = ∑ b ∈ s, TwistEnd.val data (g b) j i := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert b s hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, ede_val_add, ih]

private lemma ede_val_sumA {U : DifferentialGradedAlgebra.{0, 0} R} {α β : Type} [Fintype α] [DecidableEq α]
    (data : TwistCol.Data U α) (s : Finset β) (g : β → (TwistEnd.dga data).A) (j i : α) :
    TwistEnd.val data (∑ b ∈ s, g b) j i = ∑ b ∈ s, TwistEnd.val data (g b) j i := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert b s hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, ede_val_addA, ih]

private lemma ede_val_single {U : DifferentialGradedAlgebra.{0, 0} R} {α : Type} [Fintype α] [DecidableEq α]
    (data : TwistCol.Data U α) (j i : α) (r : U.A) (a b : α) :
    TwistEnd.val data (TwistEnd.single data j i r) a b =
      if a = j ∧ b = i then data.f j * r * data.f i else 0 := rfl

private lemma ede_val_zero {U : DifferentialGradedAlgebra.{0, 0} R} {α : Type} [Fintype α] [DecidableEq α]
    (data : TwistCol.Data U α) (j i : α) :
    TwistEnd.val data (0 : TwistEnd.sub data) j i = 0 := rfl

private lemma ede_val_mul {U : DifferentialGradedAlgebra.{0, 0} R} {α : Type} [Fintype α] [DecidableEq α]
    (data : TwistCol.Data U α) (M N : TwistEnd.sub data) (j i : α) :
    TwistEnd.val data (M * N) j i = ∑ r : α, TwistEnd.val data M j r * TwistEnd.val data N r i := rfl

private lemma te_single_smul {U : DifferentialGradedAlgebra.{0, 0} R} {α : Type} [Fintype α] [DecidableEq α]
    (data : TwistCol.Data U α) (j i : α) (c : R) (r : U.A) :
    (TwistEnd.single data j i (c • r) : TwistEnd.sub data) = c • TwistEnd.single data j i r :=
  TwistEnd.ext data fun a b ↦ by
    rw [ede_val_smul, ede_val_single, ede_val_single]; split_ifs
    · rw [mul_smul_comm, smul_mul_assoc]
    · rw [smul_zero]

private lemma ede_val_zsmulA {U : DifferentialGradedAlgebra.{0, 0} R} {α : Type} [Fintype α] [DecidableEq α]
    (data : TwistCol.Data U α) (c : ℤ) (M : (TwistEnd.dga data).A) (j i : α) :
    TwistEnd.val data (c • M) j i = c • TwistEnd.val data M j i := rfl

private lemma te_single_zsmul {U : DifferentialGradedAlgebra.{0, 0} R} {α : Type} [Fintype α] [DecidableEq α]
    (data : TwistCol.Data U α) (j i : α) (c : ℤ) (r : U.A) :
    (TwistEnd.single data j i (c • r) : TwistEnd.sub data) = c • TwistEnd.single data j i r :=
  TwistEnd.ext data fun a b ↦ by
    rw [ede_val_zsmul, ede_val_single, ede_val_single]; split_ifs
    · rw [mul_smul_comm, smul_mul_assoc]
    · rw [smul_zero]

private lemma te_expand {U : DifferentialGradedAlgebra.{0, 0} R} {α : Type} [Fintype α] [DecidableEq α]
    (data : TwistCol.Data U α) (M : (TwistEnd.dga data).A) :
    M = ∑ i : α, ∑ j : α, (TwistEnd.single data i j (TwistEnd.val data M i j) : (TwistEnd.dga data).A) := by
  refine TwistEnd.ext data fun a b ↦ ?_
  change TwistEnd.val data M a b =
    TwistEnd.val data (∑ i : α, ∑ j : α, (TwistEnd.single data i j (TwistEnd.val data M i j) : (TwistEnd.dga data).A)) a b
  rw [ede_val_sumA]
  refine Eq.trans ?_ (Finset.sum_congr rfl fun i _ ↦ (ede_val_sumA data _ _ a b).symm)
  rw [Finset.sum_eq_single a (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by
      rw [ede_val_single, if_neg fun h ↦ hi h.1.symm]) (by simp),
    Finset.sum_eq_single b (fun j _ hj ↦ by
      rw [ede_val_single, if_neg fun h ↦ hj h.2.symm]) (by simp),
    ede_val_single, if_pos ⟨rfl, rfl⟩]
  exact ((M.cut a b).2.symm).trans (congrArg (· * data.f b) (M.cut a b).1.symm)

private lemma te_single_zero {U : DifferentialGradedAlgebra.{0, 0} R} {α : Type} [Fintype α] [DecidableEq α]
    (data : TwistCol.Data U α) (j i : α) :
    (TwistEnd.single data j i 0 : TwistEnd.sub data) = 0 :=
  TwistEnd.ext data fun a b ↦ by
    rw [ede_val_single]; split_ifs
    · rw [mul_zero, zero_mul]; rfl
    · rfl

private lemma te_single_add {U : DifferentialGradedAlgebra.{0, 0} R} {α : Type} [Fintype α] [DecidableEq α]
    (data : TwistCol.Data U α) (j i : α) (r s : U.A) :
    (TwistEnd.single data j i (r + s) : TwistEnd.sub data) =
      TwistEnd.single data j i r + TwistEnd.single data j i s :=
  TwistEnd.ext data fun a b ↦ by rw [ede_val_add, ede_val_single, ede_val_single, ede_val_single]; split_ifs <;> simp [mul_add, add_mul]

private lemma ede_val_left {U : DifferentialGradedAlgebra.{0, 0} R} {α : Type} [Fintype α] [DecidableEq α]
    (data : TwistCol.Data U α) (M : TwistEnd.sub data) (j i : α) :
    data.f j * TwistEnd.val data M j i = TwistEnd.val data M j i := (M.cut j i).1

private lemma ede_val_right {U : DifferentialGradedAlgebra.{0, 0} R} {α : Type} [Fintype α] [DecidableEq α]
    (data : TwistCol.Data U α) (M : TwistEnd.sub data) (j i : α) :
    TwistEnd.val data M j i * data.f i = TwistEnd.val data M j i := (M.cut j i).2

end Helpers

/-! ## Section 2: `colOppMod`, `rowMod`, and `twistBimRegIso` -/

section ColRow

variable {U : DifferentialGradedAlgebra.{0, 0} R} {α : Type} [Fintype α] [DecidableEq α]

/-- Degree-`(dP)` right action of `P ∈ (TwistEnd.dga data)^dP` (in `oppAlgebra`) on
`TwistCol.module data`. -/
def colOppActDeg (data : TwistCol.Data U α) (dP : ℤ) (P : (TwistEnd.dga data).grading dP) :
    (TwistCol.module data).M →ₗ[R] (TwistCol.module data).M :=
  (DirectSum.toModule R ℤ (TwistCol.module data).M fun p ↦
    { toFun := fun x ↦ ((p * dP).negOnePow : ℤ) • TwistEnd.mulVec data P.1 x.1
      map_add' := fun _ _ ↦ by
        rw [← smul_add]; congr 1
        exact TwistCol.ent_ext data (funext fun j ↦ by
          simp only [TwistEnd.ent_mulVec, Submodule.coe_add, TwistCol.ent_add, Pi.add_apply, mul_add, Finset.sum_add_distrib])
      map_smul' := fun c x ↦ by
        rw [RingHom.id_apply, smul_comm c ((p * dP).negOnePow : ℤ) (TwistEnd.mulVec data P.1 x.1)]; congr 1
        exact TwistCol.ent_ext data (funext fun j ↦ by
          change ∑ i, TwistEnd.val data P.1 j i * (c • TwistCol.ent data x.1 i) =
            c • ∑ i, TwistEnd.val data P.1 j i * TwistCol.ent data x.1 i
          rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ mul_smul_comm c _ _) }).comp
    (DirectSum.decomposeLinearEquiv (TwistCol.module data).grading).toLinearMap

private lemma colOppActDeg_of_mem (data : TwistCol.Data U α) {dP p : ℤ}
    (P : (TwistEnd.dga data).grading dP) {x : (TwistCol.module data).M}
    (hx : x ∈ (TwistCol.module data).grading p) :
    colOppActDeg data dP P x = ((p * dP).negOnePow : ℤ) • TwistEnd.mulVec data P.1 x := by
  unfold colOppActDeg
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, DirectSum.decomposeLinearEquiv_apply,
    DirectSum.decompose_of_mem (TwistCol.module data).grading hx, ← DirectSum.lof_eq_of R]
  exact DirectSum.toModule_lof (M := fun i ↦ ↥((TwistCol.module data).grading i)) R p ⟨x, hx⟩

/-- Bilinear right action of `(TwistEnd.dga data).A` (in `oppAlgebra`) on `TwistCol.module data`. -/
def colOppActBil (data : TwistCol.Data U α) :
    (TwistEnd.dga data).A →ₗ[R] Module.End R (TwistCol.module data).M :=
  (DirectSum.toModule R ℤ (Module.End R (TwistCol.module data).M) fun dP ↦
    { toFun := colOppActDeg data dP
      map_add' := fun P₁ P₂ ↦ LinearMap.ext fun x ↦ by
        induction x using DirectSum.Decomposition.inductionOn (TwistCol.module data).grading with
        | zero => simp
        | add u v h₁ h₂ =>
          change colOppActDeg data dP (P₁ + P₂) (u + v) = colOppActDeg data dP P₁ (u + v) + colOppActDeg data dP P₂ (u + v)
          simp only [LinearMap.add_apply, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]; abel
        | @homogeneous p x =>
          rw [LinearMap.add_apply, colOppActDeg_of_mem data _ x.2, colOppActDeg_of_mem data _ x.2,
            colOppActDeg_of_mem data _ x.2, Submodule.coe_add, TwistEnd.mulVec_add, smul_add]
      map_smul' := fun c P ↦ LinearMap.ext fun x ↦ by
        induction x using DirectSum.Decomposition.inductionOn (TwistCol.module data).grading with
        | zero => simp
        | add _ _ h₁ h₂ => simp only [LinearMap.smul_apply] at h₁ h₂ ⊢; rw [map_add, map_add, h₁, h₂, smul_add]
        | @homogeneous p x =>
          rw [LinearMap.smul_apply, RingHom.id_apply, colOppActDeg_of_mem data _ x.2,
            colOppActDeg_of_mem data _ x.2, smul_comm c ((p * dP).negOnePow : ℤ) (TwistEnd.mulVec data P.1 x.1)]; congr 1
          exact TwistCol.ent_ext data (funext fun j ↦ by
            change ∑ i, (c • TwistEnd.val data P.1 j i) * TwistCol.ent data x.1 i =
              c • ∑ i, TwistEnd.val data P.1 j i * TwistCol.ent data x.1 i
            rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ smul_mul_assoc c _ _) }).comp
    (DirectSum.decomposeLinearEquiv (TwistEnd.dga data).grading).toLinearMap

private lemma colOppActBil_of_mem (data : TwistCol.Data U α) {dP p : ℤ}
    {P : (TwistEnd.dga data).A} (hP : P ∈ (TwistEnd.dga data).grading dP)
    {x : (TwistCol.module data).M} (hx : x ∈ (TwistCol.module data).grading p) :
    colOppActBil data P x = ((p * dP).negOnePow : ℤ) • TwistEnd.mulVec data P x := by
  unfold colOppActBil
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, DirectSum.decomposeLinearEquiv_apply,
    DirectSum.decompose_of_mem (TwistEnd.dga data).grading hP, ← DirectSum.lof_eq_of R,
    DirectSum.toModule_lof]
  exact colOppActDeg_of_mem data ⟨P, hP⟩ hx

/-- `TwistCol.module data` viewed as a right DG `oppAlgebra (TwistEnd.dga data)`-module via
`x ◂ lo P := (-1)^{|x| |P|} TwistEnd.mulVec data P x`. -/
def colOppMod (data : TwistCol.Data U α) :
    DifferentialGradedModule.{0, 0, 0} (oppAlgebra (TwistEnd.dga data)) :=
  let B := TwistEnd.dga data
  let M := TwistCol.module data
  let act : B.A →ₗ[R] Module.End R M.M := colOppActBil data
  have hmul_mem : ∀ {dP p : ℤ} {P : B.A} {x : M.M}, P ∈ B.grading dP → x ∈ M.grading p →
      TwistEnd.mulVec data P x ∈ M.grading (p + dP) := fun {dP p P x} hP hx a ↦
    Submodule.sum_mem _ fun b _ ↦ by
      have hm := SetLike.mul_mem_graded (hP a b) (hx b)
      rwa [show dP + data.deg b - data.deg a + (p - data.deg b) = p + dP - data.deg a from by ring] at hm
  have hact_one : ∀ x : M.M, act 1 x = x := fun x ↦ by
    induction x using DirectSum.Decomposition.inductionOn M.grading with
    | zero => simp
    | add _ _ h₁ h₂ => rw [map_add, h₁, h₂]
    | @homogeneous p x =>
      rw [colOppActBil_of_mem data (SetLike.one_mem_graded _) x.2, mul_zero,
        Int.negOnePow_zero, Units.val_one, one_zsmul]
      exact TwistCol.ent_ext data (funext fun j ↦ by
        rw [TwistEnd.ent_mulVec]
        change ∑ i, Matrix.diagonal data.f j i * TwistCol.ent data x.1 i = _
        rw [Finset.sum_eq_single j (fun i _ hi ↦ by rw [Matrix.diagonal_apply_ne _ hi.symm, zero_mul]) (by simp),
          Matrix.diagonal_apply_eq, TwistCol.f_ent])
  letI : Module (oppAlgebra B).Aᵐᵒᵖ M.M :=
    { smul := fun a x ↦ act ((opposite R B).equiv a.unop) x
      one_smul := fun x ↦ by
        change act ((opposite R B).equiv 1) x = x
        rw [(opposite R B).map_one]; exact hact_one x
      mul_smul := fun a b x ↦ by
        change act ((opposite R B).equiv (a * b).unop) x =
          act ((opposite R B).equiv a.unop) (act ((opposite R B).equiv b.unop) x)
        rw [unop_mul]
        set a0 := a.unop; set b0 := b.unop
        induction a0 using DirectSum.Decomposition.inductionOn (oppAlgebra B).grading with
        | zero => simp [map_zero]
        | add _ _ h₁ h₂ => simp [mul_add, map_add, h₁, h₂]
        | @homogeneous da a1 =>
        induction b0 using DirectSum.Decomposition.inductionOn (oppAlgebra B).grading with
        | zero => simp [map_zero]
        | add _ _ h₁ h₂ => simp [add_mul, map_add, h₁, h₂]
        | @homogeneous db b1 =>
        induction x using DirectSum.Decomposition.inductionOn M.grading with
        | zero => simp
        | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
        | @homogeneous p x1 =>
        have haP := ((opposite R B).mem_grading_iff da a1.1).mp a1.2
        have hbP := ((opposite R B).mem_grading_iff db b1.1).mp b1.2
        rw [(opposite R B).map_mul_of_mem db da b1.1 a1.1 b1.2 a1.2, Units.smul_def,
          map_zsmul, LinearMap.smul_apply,
          colOppActBil_of_mem data (SetLike.mul_mem_graded haP hbP) x1.2,
          colOppActBil_of_mem data hbP x1.2, map_zsmul,
          colOppActBil_of_mem data haP (hmul_mem hbP x1.2),
          TwistEnd.mulVec_mul, smul_smul, smul_smul, ede_negOnePow_mul, ede_negOnePow_mul]
        exact congrArg (· • _) (ede_negOnePow_eq ⟨0, by ring⟩)
      smul_zero := fun a ↦ map_zero _
      smul_add := fun a x y ↦ map_add _ x y
      add_smul := fun a b x ↦ by
        change act ((opposite R B).equiv (a + b).unop) x = _
        rw [MulOpposite.unop_add, map_add, map_add, LinearMap.add_apply]; rfl
      zero_smul := fun x ↦ by
        change act ((opposite R B).equiv (0 : (oppAlgebra B).Aᵐᵒᵖ).unop) x = 0
        rw [MulOpposite.unop_zero, map_zero, map_zero, LinearMap.zero_apply] }
  haveI : IsScalarTower R (oppAlgebra B).Aᵐᵒᵖ M.M := ⟨fun c a x ↦ by
    change act ((opposite R B).equiv (c • a).unop) x = c • act ((opposite R B).equiv a.unop) x
    rw [MulOpposite.unop_smul, map_smul, map_smul, LinearMap.smul_apply]⟩
  { M := M.M
    grading := M.grading
    decomposition := inferInstance
    d := M.d
    d_comp_d := M.d_comp_d
    d_mem := M.d_mem
    smul_mem := fun p dP x a hx ha ↦ by
      have hP := ((opposite R B).mem_grading_iff dP a).mp ha
      change act ((opposite R B).equiv a) x ∈ M.grading (p + dP)
      rw [colOppActBil_of_mem data hP hx]
      exact zsmul_mem (hmul_mem hP hx) _
    leibniz := fun p dP x a hx ha ↦ by
      have hP := ((opposite R B).mem_grading_iff dP a).mp ha
      have hda : (oppAlgebra B).d a ∈ (oppAlgebra B).grading (dP + 1) := (oppAlgebra B).d_mem dP a ha
      have hdP := ((opposite R B).mem_grading_iff (dP + 1) _).mp hda
      change M.d (act ((opposite R B).equiv a) x) =
        act ((opposite R B).equiv a) (M.d x) +
          (p.negOnePow : ℤ) • act ((opposite R B).equiv ((oppAlgebra B).d a)) x
      rw [colOppActBil_of_mem data hP hx, colOppActBil_of_mem data hP (M.d_mem p x hx),
        colOppActBil_of_mem data hdP hx, map_zsmul, smul_smul, ede_negOnePow_mul,
        show (opposite R B).equiv ((oppAlgebra B).d a) = B.d ((opposite R B).equiv a) from
          (opposite R B).map_d a]
      have hmv : TwistEnd.mulVec data (B.d ((opposite R B).equiv a)) x =
          M.d (TwistEnd.mulVec data ((opposite R B).equiv a) x) -
            (dP.negOnePow : ℤ) • TwistEnd.mulVec data ((opposite R B).equiv a) (M.d x) :=
        TwistEnd.mulVec_d data hP x
      rw [hmv, smul_sub, smul_smul, ede_negOnePow_mul]
      have h1 : (((p + p * (dP + 1)).negOnePow : ℤ)) = ((p * dP).negOnePow : ℤ) :=
        ede_negOnePow_eq ⟨p, by ring⟩
      have h2 : (((p + p * (dP + 1) + dP).negOnePow : ℤ)) = (((p + 1) * dP).negOnePow : ℤ) :=
        ede_negOnePow_eq ⟨p, by ring⟩
      rw [h1, h2, add_sub_cancel] }

lemma colOppMod_smul_lo (data : TwistCol.Data U α) {dP p : ℤ}
    {P : (TwistEnd.dga data).A} (hP : P ∈ (TwistEnd.dga data).grading dP)
    {x : (colOppMod data).M} (hx : x ∈ (colOppMod data).grading p) :
    HSMul.hSMul (β := (colOppMod data).M) (op (lo (TwistEnd.dga data) P)) x =
      ((p * dP).negOnePow : ℤ) • TwistEnd.mulVec data P x := by
  change colOppActBil data ((opposite R (TwistEnd.dga data)).equiv (lo (TwistEnd.dga data) P)) x = _
  rw [equiv_lo]
  exact colOppActBil_of_mem data hP hx

/-- Underlying `R`-submodule of row vectors `(b ↦ u_b)` cut on the right by `data.f b`. -/
def rowSub (data : TwistCol.Data U α) : Submodule R (α → U.A) where
  carrier := { y | ∀ b, y b * data.f b = y b }
  add_mem' {y₁ y₂} h₁ h₂ b := by change (y₁ b + y₂ b) * data.f b = y₁ b + y₂ b; rw [add_mul, h₁ b, h₂ b]
  zero_mem' b := zero_mul _
  smul_mem' c {y} hy b := by change (c • y b) * data.f b = c • y b; rw [smul_mul_assoc, hy b]

/-- Entry of a row vector. -/
def rowEnt (data : TwistCol.Data U α) (y : rowSub data) (b : α) : U.A := y.1 b

lemma rowEnt_f (data : TwistCol.Data U α) (y : rowSub data) (b : α) :
    rowEnt data y b * data.f b = rowEnt data y b := y.2 b

/-- Single-entry row vector supported at `b` with value `u * data.f b`. -/
def rowSingle (data : TwistCol.Data U α) (b : α) (u : U.A) : rowSub data :=
  ⟨Pi.single b (u * data.f b), fun b' ↦ by
    by_cases h : b' = b
    · subst h; rw [Pi.single_eq_same, mul_assoc, data.f_idem]
    · rw [Pi.single_eq_of_ne h, zero_mul]⟩

lemma rowEnt_single (data : TwistCol.Data U α) (b : α) (u : U.A) (b' : α) :
    rowEnt data (rowSingle data b u) b' = Pi.single (M := fun _ : α ↦ U.A) b (u * data.f b) b' := rfl

lemma row_expand (data : TwistCol.Data U α) (y : rowSub data) :
    y = ∑ b : α, rowSingle data b (rowEnt data y b) := by
  ext b'
  rw [Submodule.coe_sum, Finset.sum_apply,
    Finset.sum_eq_single b' (fun b _ hb ↦ by
      change Pi.single (M := fun _ : α ↦ U.A) b (rowEnt data y b * data.f b) b' = 0
      exact Pi.single_eq_of_ne hb.symm _) (by simp)]
  change rowEnt data y b' = Pi.single (M := fun _ : α ↦ U.A) b' (rowEnt data y b' * data.f b') b'
  rw [Pi.single_eq_same, rowEnt_f]

/-- Degree-`n` piece of `rowSub data`: `y b ∈ U.grading (n + data.deg b)`. -/
def rowGrading (data : TwistCol.Data U α) (n : ℤ) : Submodule R (rowSub data) where
  carrier := { y | ∀ b, rowEnt data y b ∈ U.grading (n + data.deg b) }
  add_mem' h₁ h₂ b := (U.grading _).add_mem (h₁ b) (h₂ b)
  zero_mem' _ := (U.grading _).zero_mem
  smul_mem' c _ hy b := (U.grading _).smul_mem c (hy b)

/-- Differential on `rowSub data`: `(d y) b' = U.d (y b') - ∑ b, (-1)^{-deg b} tw U 1 (y b) * δ b b'`. -/
def rowD (data : TwistCol.Data U α) : rowSub data →ₗ[R] rowSub data where
  toFun y :=
    ⟨fun b' ↦ U.d (rowEnt data y b') -
        ∑ b : α, (((-data.deg b).negOnePow : ℤ) • tw U 1 (rowEnt data y b)) * data.δ b b',
     fun b' ↦ by
       rw [sub_mul, Finset.sum_mul]
       refine congrArg₂ (· - ·) ?_ (Finset.sum_congr rfl fun b _ ↦ by
         rw [mul_assoc, data.δ_right])
       have h := congrArg U.d (rowEnt_f data y b')
       have hleib : ∀ u : U.A, U.d (u * data.f b') = U.d u * data.f b' := fun u ↦ by
         induction u using DirectSum.Decomposition.inductionOn U.grading with
         | zero => simp [zero_mul, map_zero]
         | add _ _ ha hb => simp [add_mul, map_add, ha, hb]
         | @homogeneous p u => rw [U.leibniz p 0 u.1 (data.f b') u.2 (data.f_mem b'), data.f_d b', mul_zero, smul_zero, add_zero]
       rw [hleib] at h; exact h⟩
  map_add' y₁ y₂ := Subtype.ext (funext fun b' ↦ by
    change U.d (rowEnt data y₁ b' + rowEnt data y₂ b') -
        ∑ b, (((-data.deg b).negOnePow : ℤ) • tw U 1 (rowEnt data y₁ b + rowEnt data y₂ b)) * data.δ b b' =
      (U.d (rowEnt data y₁ b') - ∑ b, (((-data.deg b).negOnePow : ℤ) • tw U 1 (rowEnt data y₁ b)) * data.δ b b') +
      (U.d (rowEnt data y₂ b') - ∑ b, (((-data.deg b).negOnePow : ℤ) • tw U 1 (rowEnt data y₂ b)) * data.δ b b')
    simp only [map_add, smul_add, add_mul, Finset.sum_add_distrib]
    abel)
  map_smul' c y := Subtype.ext (funext fun b' ↦ by
    change U.d (c • rowEnt data y b') -
        ∑ b, (((-data.deg b).negOnePow : ℤ) • tw U 1 (c • rowEnt data y b)) * data.δ b b' =
      c • (U.d (rowEnt data y b') -
        ∑ b, (((-data.deg b).negOnePow : ℤ) • tw U 1 (rowEnt data y b)) * data.δ b b')
    rw [map_smul, smul_sub, Finset.smul_sum]
    refine congrArg₂ (· - ·) rfl (Finset.sum_congr rfl fun b _ ↦ by
      rw [map_smul, smul_comm ((-data.deg b).negOnePow : ℤ) c, smul_mul_assoc]))

lemma rowEnt_d_of_mem (data : TwistCol.Data U α) {n : ℤ} {y : rowSub data}
    (hy : y ∈ rowGrading data n) (b' : α) :
    rowEnt data (rowD data y) b' = U.d (rowEnt data y b') -
      (n.negOnePow : ℤ) • ∑ b : α, rowEnt data y b * data.δ b b' := by
  change U.d (rowEnt data y b') -
      ∑ b : α, (((-data.deg b).negOnePow : ℤ) • tw U 1 (rowEnt data y b)) * data.δ b b' = _
  rw [Finset.smul_sum]
  refine congrArg₂ (· - ·) rfl (Finset.sum_congr rfl fun b _ ↦ ?_)
  rw [tw_of_mem U 1 (hy b), smul_smul, ede_negOnePow_mul, smul_mul_assoc]
  exact congrArg (· • _) (ede_negOnePow_eq ⟨0, by ring⟩)

/-- The row-vector right DG `TwistEnd.dga data`-module `M₂` (dual to `TwistCol.module data`). -/
def rowMod (data : TwistCol.Data U α) :
    DifferentialGradedModule.{0, 0, 0} (TwistEnd.dga data) :=
  let B := TwistEnd.dga data
  let decompSingle (b : α) : (⨁ i, U.grading i) →ₗ[R] (⨁ i, rowGrading data i) :=
    DirectSum.toModule R ℤ (⨁ i, rowGrading data i)
      (fun p ↦ DirectSum.lof R ℤ (fun i ↦ ↥(rowGrading data i)) (p - data.deg b) ∘ₗ
        { toFun := fun u ↦ ⟨rowSingle data b u.1, fun b' ↦ by
            rw [rowEnt_single]
            by_cases h : b' = b
            · subst b'; rw [Pi.single_eq_same]
              have hm := SetLike.mul_mem_graded u.2 (data.f_mem b)
              rwa [show p + 0 = p - data.deg b + data.deg b from by ring] at hm
            · rw [Pi.single_eq_of_ne h]; exact (U.grading _).zero_mem⟩
          map_add' := fun u v ↦ Subtype.ext (Subtype.ext (funext fun b' ↦ by
            change Pi.single (M := fun _ : α ↦ U.A) b ((u.1 + v.1) * data.f b) b' =
              Pi.single (M := fun _ : α ↦ U.A) b (u.1 * data.f b) b' + Pi.single (M := fun _ : α ↦ U.A) b (v.1 * data.f b) b'
            rw [add_mul, Pi.single_add, Pi.add_apply]))
          map_smul' := fun c u ↦ Subtype.ext (Subtype.ext (funext fun b' ↦ by
            change Pi.single (M := fun _ : α ↦ U.A) b ((c • u.1) * data.f b) b' =
              c • Pi.single (M := fun _ : α ↦ U.A) b (u.1 * data.f b) b'
            rw [smul_mul_assoc, Pi.single_smul, Pi.smul_apply])) })
  letI : DirectSum.Decomposition (rowGrading data) :=
    { decompose' := fun y ↦ ∑ b : α, decompSingle b (DirectSum.decomposeLinearEquiv U.grading (rowEnt data y b))
      left_inv := fun y ↦ by
        dsimp only
        rw [map_sum]
        conv_rhs => rw [row_expand data y]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        have h : ∀ z : ⨁ i, U.grading i,
            DirectSum.coeAddMonoidHom (rowGrading data) (decompSingle b z) =
              rowSingle data b (DirectSum.coeAddMonoidHom U.grading z) := fun z ↦ by
          induction z using DirectSum.induction_on with
          | zero => rw [map_zero, map_zero, map_zero]; ext b'; simp [rowSingle]
          | add u v h₁ h₂ =>
            rw [map_add, map_add, map_add, h₁, h₂]
            ext b'
            change Pi.single (M := fun _ : α ↦ U.A) b (DirectSum.coeAddMonoidHom U.grading u * data.f b) b' +
                Pi.single (M := fun _ : α ↦ U.A) b (DirectSum.coeAddMonoidHom U.grading v * data.f b) b' =
              Pi.single (M := fun _ : α ↦ U.A) b ((DirectSum.coeAddMonoidHom U.grading u + DirectSum.coeAddMonoidHom U.grading v) * data.f b) b'
            rw [add_mul, Pi.single_add, Pi.add_apply]
          | of p u =>
            dsimp only [decompSingle]
            rw [← DirectSum.lof_eq_of R (M := fun i ↦ ↥(U.grading i)),
              DirectSum.toModule_lof (M := fun i ↦ ↥(U.grading i)) R, LinearMap.comp_apply,
              DirectSum.lof_eq_of R (M := fun i ↦ ↥(rowGrading data i)), DirectSum.coeAddMonoidHom_of,
              DirectSum.lof_eq_of R (M := fun i ↦ ↥(U.grading i)), DirectSum.coeAddMonoidHom_of]; rfl
        exact (h _).trans (congrArg (rowSingle data b) (DirectSum.Decomposition.left_inv (ℳ := U.grading) _))
      right_inv := fun x ↦ by
        dsimp only
        induction x using DirectSum.induction_on with
        | zero =>
          rw [map_zero]
          refine Finset.sum_eq_zero fun b _ ↦ by
            change decompSingle b (DirectSum.decomposeLinearEquiv U.grading 0) = 0
            rw [map_zero, map_zero]
        | add u v h₁ h₂ =>
          rw [map_add]
          rw [show (∑ b : α, decompSingle b (DirectSum.decomposeLinearEquiv U.grading
                (rowEnt data (DirectSum.coeAddMonoidHom (rowGrading data) u + DirectSum.coeAddMonoidHom (rowGrading data) v) b))) =
              (∑ b : α, decompSingle b (DirectSum.decomposeLinearEquiv U.grading
                (rowEnt data (DirectSum.coeAddMonoidHom (rowGrading data) u) b))) +
              (∑ b : α, decompSingle b (DirectSum.decomposeLinearEquiv U.grading
                (rowEnt data (DirectSum.coeAddMonoidHom (rowGrading data) v) b))) from by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun b _ ↦ by
              change decompSingle b (DirectSum.decomposeLinearEquiv U.grading (rowEnt data _ b + rowEnt data _ b)) = _
              rw [map_add, map_add], h₁, h₂]
        | of n y =>
          rw [DirectSum.coeAddMonoidHom_of]
          have h1 : ∀ b : α,
              decompSingle b (DirectSum.decomposeLinearEquiv U.grading (rowEnt data y.1 b)) =
                DirectSum.of (fun i ↦ ↥(rowGrading data i)) n
                  ⟨rowSingle data b (rowEnt data y.1 b), fun b' ↦ by
                    rw [rowEnt_single]
                    by_cases h : b' = b
                    · subst b'; rw [Pi.single_eq_same, rowEnt_f]; exact y.2 b
                    · rw [Pi.single_eq_of_ne h]; exact (U.grading _).zero_mem⟩ := fun b ↦ by
            dsimp only [decompSingle]
            rw [DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem U.grading (y.2 b),
              ← DirectSum.lof_eq_of R (M := fun i ↦ ↥(U.grading i)),
              DirectSum.toModule_lof (M := fun i ↦ ↥(U.grading i)) R (n + data.deg b) ⟨rowEnt data y.1 b, y.2 b⟩]
            change DirectSum.of (fun i ↦ ↥(rowGrading data i)) (n + data.deg b - data.deg b) _ = _
            have hof : ∀ {p q : ℤ} (hpq : p = q) (u : rowGrading data p) (v : rowGrading data q),
                u.1 = v.1 → DirectSum.of (fun i ↦ ↥(rowGrading data i)) p u = DirectSum.of (fun i ↦ ↥(rowGrading data i)) q v := by
              rintro p _ rfl u v h; exact congrArg _ (Subtype.ext h)
            exact hof (add_sub_cancel_right n (data.deg b)) _ _ rfl
          rw [Finset.sum_congr rfl fun b _ ↦ h1 b, ← map_sum (DirectSum.of (fun i ↦ ↥(rowGrading data i)) n)]
          exact congrArg _ (Subtype.ext (by rw [Submodule.coe_sum]; exact (row_expand data y.1).symm)) }
  letI : Module B.Aᵐᵒᵖ (rowSub data) :=
    { smul := fun Q y ↦
        ⟨fun b' ↦ ∑ b : α, rowEnt data y b * TwistEnd.val data Q.unop b b',
         fun b' ↦ by
           rw [Finset.sum_mul]
           exact Finset.sum_congr rfl fun b _ ↦ by rw [mul_assoc, ede_val_right]⟩
      one_smul := fun y ↦ Subtype.ext (funext fun b' ↦ by
        change ∑ b : α, rowEnt data y b * Matrix.diagonal data.f b b' = rowEnt data y b'
        rw [Finset.sum_eq_single b' (fun b _ hb ↦ by rw [Matrix.diagonal_apply_ne _ hb, mul_zero]) (by simp),
          Matrix.diagonal_apply_eq, rowEnt_f])
      mul_smul := fun P Q y ↦ Subtype.ext (funext fun b' ↦ by
        change ∑ b, rowEnt data y b * (∑ i, TwistEnd.val data Q.unop b i * TwistEnd.val data P.unop i b') =
          ∑ i, (∑ b, rowEnt data y b * TwistEnd.val data Q.unop b i) * TwistEnd.val data P.unop i b'
        simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm)
      smul_zero := fun Q ↦ Subtype.ext (funext fun b' ↦ Finset.sum_eq_zero fun _ _ ↦ zero_mul _)
      smul_add := fun Q y₁ y₂ ↦ Subtype.ext (funext fun b' ↦ by
        change ∑ b, (rowEnt data y₁ b + rowEnt data y₂ b) * TwistEnd.val data Q.unop b b' =
          (∑ b, rowEnt data y₁ b * TwistEnd.val data Q.unop b b') + ∑ b, rowEnt data y₂ b * TwistEnd.val data Q.unop b b'
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun b _ ↦ add_mul _ _ _)
      add_smul := fun P Q y ↦ Subtype.ext (funext fun b' ↦ by
        change ∑ b, rowEnt data y b * (TwistEnd.val data P.unop b b' + TwistEnd.val data Q.unop b b') =
          (∑ b, rowEnt data y b * TwistEnd.val data P.unop b b') + ∑ b, rowEnt data y b * TwistEnd.val data Q.unop b b'
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun b _ ↦ mul_add _ _ _)
      zero_smul := fun y ↦ Subtype.ext (funext fun b' ↦ Finset.sum_eq_zero fun b _ ↦ mul_zero _) }
  haveI : IsScalarTower R B.Aᵐᵒᵖ (rowSub data) := ⟨fun c Q y ↦ Subtype.ext (funext fun b' ↦ by
    change ∑ b, rowEnt data y b * (c • TwistEnd.val data Q.unop b b') =
      c • ∑ b, rowEnt data y b * TwistEnd.val data Q.unop b b'
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ mul_smul_comm c _ _)⟩
  { M := rowSub data
    grading := rowGrading data
    decomposition := inferInstance
    d := rowD data
    d_comp_d := LinearMap.ext fun y ↦ by
      induction y using DirectSum.Decomposition.inductionOn (rowGrading data) with
      | zero => simp
      | add _ _ h₁ h₂ => simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h₁ h₂ ⊢; rw [map_add, map_add, h₁, h₂, add_zero]
      | @homogeneous n y =>
        refine Subtype.ext (funext fun l ↦ ?_)
        have hdy : rowD data y.1 ∈ rowGrading data (n + 1) := fun b' ↦ by
          rw [rowEnt_d_of_mem data y.2 b']
          refine (U.grading _).sub_mem ?_ (zsmul_mem (Submodule.sum_mem _ fun b _ ↦ ?_) _)
          · have hm := U.d_mem (n + data.deg b') _ (y.2 b')
            rwa [show n + data.deg b' + 1 = n + 1 + data.deg b' from by ring] at hm
          · have hm := SetLike.mul_mem_graded (y.2 b) (data.δ_mem b b')
            rwa [show n + data.deg b + (data.deg b' - data.deg b + 1) = n + 1 + data.deg b' from by ring] at hm
        change rowEnt data (rowD data (rowD data y.1)) l = 0
        rw [rowEnt_d_of_mem data hdy l, rowEnt_d_of_mem data y.2 l, map_sub, map_zsmul, map_sum,
          show U.d (U.d (rowEnt data y.1 l)) = 0 from LinearMap.congr_fun U.d_comp_d _, zero_sub]
        have hsum1 : ∑ i : α, rowEnt data (rowD data y.1) i * data.δ i l =
            (∑ i : α, U.d (rowEnt data y.1 i) * data.δ i l) -
              (n.negOnePow : ℤ) • ∑ b : α, ∑ i : α, rowEnt data y.1 b * (data.δ b i * data.δ i l) := by
          simp_rw [rowEnt_d_of_mem data y.2, sub_mul, Finset.sum_sub_distrib, smul_mul_assoc,
            Finset.sum_mul, ← Finset.smul_sum, mul_assoc]
          congr 2; exact Finset.sum_comm
        have hsum2 : ∑ b : α, U.d (rowEnt data y.1 b * data.δ b l) =
            (∑ b : α, U.d (rowEnt data y.1 b) * data.δ b l) +
              (n.negOnePow : ℤ) • ∑ b : α, rowEnt data y.1 b * (TwistCol.sgn data b • U.d (data.δ b l)) := by
          rw [Finset.smul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [U.leibniz (n + data.deg b) (data.deg l - data.deg b + 1) _ _ (y.2 b) (data.δ_mem b l),
            mul_smul_comm, TwistCol.sgn, smul_smul, ede_negOnePow_mul]
        rw [hsum1, hsum2, smul_sub, smul_add, smul_smul, smul_smul,
          ede_negOnePow_sq, one_zsmul, ede_negOnePow_mul,
          show ((n + 1 + n).negOnePow : ℤ) = -1 from by rw [ede_negOnePow_eq (b := 1) ⟨n, by ring⟩]; rfl,
          show ((n + 1).negOnePow : ℤ) = -(n.negOnePow : ℤ) from by
            rw [Int.negOnePow_succ]; simp]
        have hmc : ∀ b : α, TwistCol.sgn data b • U.d (data.δ b l) + ∑ i : α, data.δ b i * data.δ i l = 0 :=
          fun b ↦ (add_comm _ _).trans (data.mc b l)
        have htot : (∑ b : α, rowEnt data y.1 b * (TwistCol.sgn data b • U.d (data.δ b l))) +
            (∑ b : α, ∑ i : α, rowEnt data y.1 b * (data.δ b i * data.δ i l)) = 0 := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_eq_zero fun b _ ↦ by rw [← Finset.mul_sum, ← mul_add, hmc b, mul_zero]
        have hneg := congrArg Neg.neg htot
        rw [neg_zero] at hneg
        rw [← hneg]
        simp only [neg_smul, one_zsmul, neg_add, sub_neg_eq_add]
        abel
    d_mem := fun n y hy b' ↦ by
      rw [rowEnt_d_of_mem data hy b']
      refine (U.grading _).sub_mem ?_ (zsmul_mem (Submodule.sum_mem _ fun b _ ↦ ?_) _)
      · have hm := U.d_mem (n + data.deg b') _ (hy b')
        rwa [show n + data.deg b' + 1 = n + 1 + data.deg b' from by ring] at hm
      · have hm := SetLike.mul_mem_graded (hy b) (data.δ_mem b b')
        rwa [show n + data.deg b + (data.deg b' - data.deg b + 1) = n + 1 + data.deg b' from by ring] at hm
    smul_mem := fun n dQ y Q hy hQ b' ↦ Submodule.sum_mem _ fun b _ ↦ by
      have hm := SetLike.mul_mem_graded (hy b) (hQ b b')
      rwa [show n + data.deg b + (dQ + data.deg b' - data.deg b) = n + dQ + data.deg b' from by ring] at hm
    leibniz := fun n dQ y Q hy hQ ↦ Subtype.ext (funext fun b' ↦ by
      have hyQ : op Q • y ∈ rowGrading data (n + dQ) := fun c ↦ Submodule.sum_mem _ fun b _ ↦ by
        have hm := SetLike.mul_mem_graded (hy b) (hQ b c)
        rwa [show n + data.deg b + (dQ + data.deg c - data.deg b) = n + dQ + data.deg c from by ring] at hm
      change rowEnt data (rowD data (op Q • y)) b' =
        (∑ b, rowEnt data (rowD data y) b * TwistEnd.val data Q b b') +
          (n.negOnePow : ℤ) • ∑ b, rowEnt data y b * TwistEnd.val data (TwistEnd.dLin data Q) b b'
      rw [rowEnt_d_of_mem data hyQ b']
      change U.d (∑ b, rowEnt data y b * TwistEnd.val data Q b b') -
          ((n + dQ).negOnePow : ℤ) • ∑ i, (∑ b, rowEnt data y b * TwistEnd.val data Q b i) * data.δ i b' = _
      rw [map_sum]
      simp_rw [TwistEnd.val_dLin_homog data hQ, rowEnt_d_of_mem data hy, sub_mul, mul_sub, mul_add,
        smul_mul_assoc, mul_smul_comm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum,
        Finset.sum_mul, ← Finset.smul_sum, mul_assoc]
      have hleib_sum : ∑ b, U.d (rowEnt data y b * TwistEnd.val data Q b b') =
          (∑ b, U.d (rowEnt data y b) * TwistEnd.val data Q b b') +
            (n.negOnePow : ℤ) • ∑ b, rowEnt data y b * (TwistCol.sgn data b • U.d (TwistEnd.val data Q b b')) := by
        rw [Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [U.leibniz (n + data.deg b) (dQ + data.deg b' - data.deg b) _ _ (hy b) (hQ b b'),
          mul_smul_comm, smul_smul, TwistCol.sgn, ede_negOnePow_mul]
      rw [hleib_sum, smul_sub, smul_add, smul_smul, ede_negOnePow_mul]
      rw [Finset.sum_comm (f := fun i b ↦ rowEnt data y b * (TwistEnd.val data Q b i * data.δ i b')),
        Finset.sum_comm (f := fun x i ↦ rowEnt data y i * (data.δ i x * TwistEnd.val data Q x b'))]
      have hmid : (n.negOnePow : ℤ) • ∑ b, ∑ i, rowEnt data y b *
          ((TwistCol.sgn data b * TwistCol.sgn data i) • (signTwist U (TwistEnd.val data Q b i) * data.δ i b')) =
          ((n + dQ).negOnePow : ℤ) • ∑ b, ∑ i, rowEnt data y b * (TwistEnd.val data Q b i * data.δ i b') := by
        rw [Finset.smul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.smul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [show signTwist U (TwistEnd.val data Q b i) = (((dQ + data.deg i - data.deg b).negOnePow : ℤ)) • TwistEnd.val data Q b i from
            signTwist_of_mem U (hQ b i),
          smul_mul_assoc, smul_smul, mul_smul_comm, smul_smul, TwistCol.sgn, TwistCol.sgn,
          ede_negOnePow_mul, ede_negOnePow_mul, ede_negOnePow_mul]
        exact congrArg (· • _) (ede_negOnePow_eq ⟨data.deg i, by ring⟩)
      rw [← hmid]
      simp only [mul_smul_comm]
      abel) }

lemma rowMod_smul_ent (data : TwistCol.Data U α) (y : (rowMod data).M) (Q : (TwistEnd.dga data).A) (b' : α) :
    rowEnt data (HSMul.hSMul (β := (rowMod data).M) (op Q) y) b' =
      ∑ b : α, rowEnt data y b * TwistEnd.val data Q b b' := rfl

lemma rowMod_single_mem (data : TwistCol.Data U α) (b : α) {q : ℤ} {u : U.A} (hu : u ∈ U.grading q) :
    rowSingle data b u ∈ (rowMod data).grading (q - data.deg b) := fun b' ↦ by
  rw [rowEnt_single]
  by_cases h : b' = b
  · subst b'; rw [Pi.single_eq_same]
    have hm := SetLike.mul_mem_graded hu (data.f_mem b)
    rwa [show q + 0 = q - data.deg b + data.deg b from by ring] at hm
  · rw [Pi.single_eq_of_ne h]; exact (U.grading _).zero_mem

/-- Forward bilinear map `colOppMod data → rowMod data → twistBimDGM data (regularModule (E U))`
sending `(x, y)` to the matrix `(a, b) ↦ pt U (x a) (y b)`. -/
def twistBimRegFwdDeg (data : TwistCol.Data U α) (p₁ p₂ : ℤ)
    (x : (colOppMod data).grading p₁) (y : (rowMod data).grading p₂) :
    TwistBim data (regularModule (E U)) (p₁ + p₂) where
  val a b := pt U (TwistCol.ent data x.1 a) (rowEnt data y.1 b)
  mem a b := by
    have hm := pt_mem U (x.2 a) (y.2 b)
    rwa [show p₁ - data.deg a + (p₂ + data.deg b) = p₁ + p₂ + data.deg b - data.deg a from by ring] at hm
  cut a b := by
    change pt U (x.1.1 a) (rowEnt data y.1 b) * pt U (data.f a) (data.f b) = _
    rw [Env.pt_mul U (x.2 a) (y.2 b) (data.f_mem a) (data.f_mem b), mul_zero, mul_zero, add_zero,
      Int.negOnePow_zero, one_smul]
    exact congrArg₂ (pt U) (TwistCol.f_ent data x.1 a) (rowEnt_f data y.1 b)

def twistBimRegFwdBil (data : TwistCol.Data U α) (p₁ : ℤ) (x : (colOppMod data).grading p₁) :
    (rowMod data).M →ₗ[R] (twistBimDGM data (regularModule (E U))).M :=
  (DirectSum.toModule R ℤ (⨁ k, TwistBim data (regularModule (E U)) k) fun p₂ ↦
    (DirectSum.lof R ℤ (TwistBim data (regularModule (E U))) (p₁ + p₂)).comp
      ({ toFun := twistBimRegFwdDeg data p₁ p₂ x
         map_add' := fun _ _ ↦ TwistBim.ext fun a b ↦ by
           change pt U _ (_ + _) = pt U _ _ + pt U _ _; exact pt_add_right U _ _ _
         map_smul' := fun c _ ↦ TwistBim.ext fun a b ↦ by
           change pt U _ (c • _) = c • pt U _ _; exact pt_smul_right U c _ _ } :
        (rowMod data).grading p₂ →ₗ[R] TwistBim data (regularModule (E U)) (p₁ + p₂))).comp
    (DirectSum.decomposeLinearEquiv (rowMod data).grading).toLinearMap

def twistBimRegFwd (data : TwistCol.Data U α) :
    (colOppMod data).M ⊗[R] (rowMod data).M →ₗ[R] (twistBimDGM data (regularModule (E U))).M :=
  TensorProduct.lift <|
    (DirectSum.toModule R ℤ ((rowMod data).M →ₗ[R] (twistBimDGM data (regularModule (E U))).M) fun p₁ ↦
      { toFun := twistBimRegFwdBil data p₁
        map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by
          induction y using DirectSum.Decomposition.inductionOn (rowMod data).grading with
          | zero => simp
          | add u v h₁ h₂ =>
            change twistBimRegFwdBil data p₁ (x₁ + x₂) (u + v) = twistBimRegFwdBil data p₁ x₁ (u + v) + twistBimRegFwdBil data p₁ x₂ (u + v)
            simp only [LinearMap.add_apply, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]; abel
          | @homogeneous p₂ y =>
            have ho : ∀ x : (colOppMod data).grading p₁,
                twistBimRegFwdBil data p₁ x y.1 =
                  DirectSum.of (TwistBim data (regularModule (E U))) (p₁ + p₂) (twistBimRegFwdDeg data p₁ p₂ x y) := fun x ↦ by
              change DirectSum.toModule R ℤ (⨁ k, TwistBim data (regularModule (E U)) k) _
                  (DirectSum.decompose (rowMod data).grading y.1) = _
              rw [DirectSum.decompose_coe (rowMod data).grading y,
                ← DirectSum.lof_eq_of R (M := fun i ↦ ↥((rowMod data).grading i))]
              exact DirectSum.toModule_lof (M := fun i ↦ ↥((rowMod data).grading i)) R p₂ y
            rw [LinearMap.add_apply, ho, ho, ho, ← map_add (DirectSum.of (TwistBim data (regularModule (E U))) (p₁ + p₂))]
            exact congrArg _ (TwistBim.ext fun a b ↦ pt_add_left U _ _ _)
        map_smul' := fun c x ↦ LinearMap.ext fun y ↦ by
          induction y using DirectSum.Decomposition.inductionOn (rowMod data).grading with
          | zero => simp
          | add _ _ h₁ h₂ => simp only [LinearMap.smul_apply] at h₁ h₂ ⊢; rw [map_add, map_add, h₁, h₂, smul_add]
          | @homogeneous p₂ y =>
            have ho : ∀ x' : (colOppMod data).grading p₁,
                twistBimRegFwdBil data p₁ x' y.1 =
                  DirectSum.of (TwistBim data (regularModule (E U))) (p₁ + p₂) (twistBimRegFwdDeg data p₁ p₂ x' y) := fun x' ↦ by
              change DirectSum.toModule R ℤ (⨁ k, TwistBim data (regularModule (E U)) k) _
                  (DirectSum.decompose (rowMod data).grading y.1) = _
              rw [DirectSum.decompose_coe (rowMod data).grading y,
                ← DirectSum.lof_eq_of R (M := fun i ↦ ↥((rowMod data).grading i))]
              exact DirectSum.toModule_lof (M := fun i ↦ ↥((rowMod data).grading i)) R p₂ y
            rw [LinearMap.smul_apply, RingHom.id_apply, ho, ho, ← DirectSum.of_smul R]
            exact congrArg _ (TwistBim.ext fun a b ↦ pt_smul_left U c _ _) }).comp
      (DirectSum.decomposeLinearEquiv (colOppMod data).grading).toLinearMap

lemma twistBimRegFwd_tmul (data : TwistCol.Data U α) {p₁ p₂ : ℤ}
    {x : (colOppMod data).M} (hx : x ∈ (colOppMod data).grading p₁)
    {y : (rowMod data).M} (hy : y ∈ (rowMod data).grading p₂) :
    twistBimRegFwd data (x ⊗ₜ[R] y) =
      DirectSum.of (TwistBim data (regularModule (E U))) (p₁ + p₂)
        (twistBimRegFwdDeg data p₁ p₂ ⟨x, hx⟩ ⟨y, hy⟩) := by
  unfold twistBimRegFwd twistBimRegFwdBil
  rw [TensorProduct.lift.tmul, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem (colOppMod data).grading hx,
    ← DirectSum.lof_eq_of R, DirectSum.toModule_lof]
  change DirectSum.toModule R ℤ (⨁ k, TwistBim data (regularModule (E U)) k) _
      (DirectSum.decompose (rowMod data).grading y) = _
  rw [DirectSum.decompose_of_mem (rowMod data).grading hy,
    ← DirectSum.lof_eq_of R (M := fun i ↦ ↥((rowMod data).grading i))]
  exact DirectSum.toModule_lof (M := fun i ↦ ↥((rowMod data).grading i)) R p₂ ⟨y, hy⟩

/-- Inverse map `twistBimDGM data (regularModule (E U)) → colOppMod data ⊗ rowMod data`. -/
def twistBimRegInv (data : TwistCol.Data U α) :
    (twistBimDGM data (regularModule (E U))).M →ₗ[R] (colOppMod data).M ⊗[R] (rowMod data).M :=
  let pairEntry (a b : α) : (E U).A →ₗ[R] (colOppMod data).M ⊗[R] (rowMod data).M :=
    liftE U
      { toFun := fun u₁ ↦
          { toFun := fun u₂ ↦ (op u₁ • TwistCol.gen data a) ⊗ₜ[R] rowSingle data b u₂
            map_add' := fun _ _ ↦ by
              rw [← TensorProduct.tmul_add]
              congr 1; exact Subtype.ext (funext fun b' ↦ by
                change Pi.single (M := fun _ : α ↦ U.A) b ((_ + _) * _) b' = Pi.single (M := fun _ : α ↦ U.A) b _ b' + Pi.single (M := fun _ : α ↦ U.A) b _ b'
                rw [add_mul, Pi.single_add, Pi.add_apply])
            map_smul' := fun c _ ↦ by
              rw [RingHom.id_apply, ← TensorProduct.tmul_smul]
              congr 1; exact Subtype.ext (funext fun b' ↦ by
                change Pi.single (M := fun _ : α ↦ U.A) b ((c • _) * _) b' = c • Pi.single (M := fun _ : α ↦ U.A) b _ b'
                rw [smul_mul_assoc, Pi.single_smul, Pi.smul_apply]) }
        map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
          dsimp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
          rw [MulOpposite.op_add, add_smul, TensorProduct.add_tmul]
        map_smul' := fun c _ ↦ LinearMap.ext fun _ ↦ by
          dsimp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply]
          rw [MulOpposite.op_smul, smul_assoc, TensorProduct.smul_tmul'] }
  DirectSum.toModule R ℤ ((colOppMod data).M ⊗[R] (rowMod data).M) fun _ ↦
    { toFun := fun X ↦ ∑ a : α, ∑ b : α, pairEntry a b (X.val a b)
      map_add' := fun _ _ ↦ by
        simp only [TwistBim.val_add, map_add, Finset.sum_add_distrib]
      map_smul' := fun c _ ↦ by
        rw [RingHom.id_apply]
        simp only [TwistBim.val_smul, map_smul, Finset.smul_sum] }

/-- Strict right DG `Env.E (TwistEnd.dga data)`-module isomorphism
`dgExtModule (colOppMod data) (rowMod data) ≅ twistBimDGM data (regularModule (E U))`. -/
def twistBimRegIso (data : TwistCol.Data U α) :
    dgExtModule (colOppMod data) (rowMod data) ≅ twistBimDGM data (regularModule (E U)) :=
  let B := TwistEnd.dga data
  let fwd : dgExtModule (colOppMod data) (rowMod data) ⟶ twistBimDGM data (regularModule (E U)) :=
    { toFun := twistBimRegFwd data
      map_smul := fun z e ↦ by
        induction z using TensorProduct.induction_on with
        | zero => simp
        | add _ _ h₁ h₂ => simp [smul_add, map_add, h₁, h₂]
        | tmul x y =>
        induction x using DirectSum.Decomposition.inductionOn (colOppMod data).grading with
        | zero => simp
        | add _ _ h₁ h₂ => simp [TensorProduct.add_tmul, smul_add, map_add, h₁, h₂]
        | @homogeneous p₁ x =>
        induction y using DirectSum.Decomposition.inductionOn (rowMod data).grading with
        | zero => simp
        | add _ _ h₁ h₂ => simp [TensorProduct.tmul_add, smul_add, map_add, h₁, h₂]
        | @homogeneous p₂ y =>
        induction e using induction_pt B with
        | h0 => simp
        | hadd _ _ h₁ h₂ => simp [MulOpposite.op_add, add_smul, map_add, h₁, h₂]
        | hpt dP dQ P Q hP hQ =>
        have hPx : HSMul.hSMul (β := (colOppMod data).M) (op (lo B P)) x.1 ∈ (colOppMod data).grading (p₁ + dP) :=
          (colOppMod data).smul_mem p₁ dP x.1 (lo B P) x.2 (lo_mem B hP)
        have hQy : HSMul.hSMul (β := (rowMod data).M) (op Q) y.1 ∈ (rowMod data).grading (p₂ + dQ) :=
          (rowMod data).smul_mem p₂ dQ y.1 Q y.2 hQ
        rw [dgExtAct_pt (colOppMod data) (rowMod data) hP Q x.1 y.2, map_zsmul]
        refine (congrArg (((dP * p₂).negOnePow : ℤ) • ·) (twistBimRegFwd_tmul data hPx hQy)).trans ?_
        refine Eq.trans ?_ (congrArg (op (pt B P Q) • ·) (twistBimRegFwd_tmul data x.2 y.2).symm)
        rw [twistBimDGM_of_smul data _ _ (pt_mem B hP hQ),
          ← map_zsmul (DirectSum.of (TwistBim data (regularModule (E U))) _)]
        have hof : ∀ {p q : ℤ} (h : p = q) (u : TwistBim data (regularModule (E U)) p)
            (v : TwistBim data (regularModule (E U)) q),
            (∀ a b, u.val a b = v.val a b) →
            DirectSum.of (TwistBim data (regularModule (E U))) p u =
              DirectSum.of (TwistBim data (regularModule (E U))) q v := by
          rintro p _ rfl u v h; exact congrArg _ (TwistBim.ext h)
        refine hof (by ring) _ _ fun a b ↦ ?_
        change ((dP * p₂).negOnePow : ℤ) • pt U (TwistCol.ent data (HSMul.hSMul (β := (colOppMod data).M) (op (lo B P)) x.1) a)
            (rowEnt data (HSMul.hSMul (β := (rowMod data).M) (op Q) y.1) b) =
          TwistBim.envActEntry data (regularModule (E U)) _ a b (pt B P Q)
        rw [colOppMod_smul_lo data hP x.2, TwistCol.ent_zsmul, Pi.smul_apply, pt_zsmul_left,
          smul_smul, ede_negOnePow_mul, TwistBim.envActEntry_pt, tw_of_mem B (p₁ + p₂) hP]
        have hPsum : ∀ (z : ℤ) (a' b' : α), TwistEnd.val data (z • P) a' b' = z • TwistEnd.val data P a' b' := fun _ _ _ ↦ rfl
        rw [Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
          rw [hPsum, bimLMul_zsmul_left, bimRMul_zsmul_left]]
        simp_rw [← Finset.smul_sum]
        refine congrArg₂ (· • ·) (ede_negOnePow_eq ⟨0, by ring⟩) ?_
        change pt U (∑ u, TwistEnd.val data P a u * TwistCol.ent data x.1 u)
            (∑ v, rowEnt data y.1 v * TwistEnd.val data Q v b) = _
        simp_rw [pt_sum_left, pt_sum_right]
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
        change pt U _ _ = bimRMul (regularModule (E U))
          (bimLMul (regularModule (E U)) (p₁ + p₂ + data.deg v - data.deg u)
            (TwistEnd.val data P a u) (pt U (TwistCol.ent data x.1 u) (rowEnt data y.1 v)))
          (TwistEnd.val data Q v b)
        dsimp only [TwistCol.ent]
        rw [ede_bimLMul_pt U (hP a u) (x.2 u) (y.2 v) (p₁ + p₂ + data.deg v - data.deg u) (by ring), ede_bimRMul_pt U]
      map_grading := fun n z hz ↦ by
        refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h₁ h₂ ↦ by
          rw [map_add]; exact (twistBimDGM data _).grading _ |>.add_mem h₁ h₂) (fun c _ _ h₁ ↦ by
          rw [map_smul]; exact (twistBimDGM data _).grading _ |>.smul_mem c h₁) hz
        rintro _ ⟨p₁, p₂, x, y, hx, hy, rfl, rfl⟩
        exact (twistBimRegFwd_tmul data hx hy) ▸ ⟨twistBimRegFwdDeg data p₁ p₂ ⟨x, hx⟩ ⟨y, hy⟩, by
          rw [DirectSum.lof_eq_of R]⟩
      map_d := LinearMap.ext fun z ↦ by
        induction z using TensorProduct.induction_on with
        | zero => simp
        | add _ _ h₁ h₂ => simp [LinearMap.comp_apply, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
        | tmul x y =>
        induction x using DirectSum.Decomposition.inductionOn (colOppMod data).grading with
        | zero => simp
        | add _ _ h₁ h₂ => simp [TensorProduct.add_tmul, LinearMap.comp_apply, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
        | @homogeneous p₁ x =>
        induction y using DirectSum.Decomposition.inductionOn (rowMod data).grading with
        | zero => simp
        | add _ _ h₁ h₂ => simp [TensorProduct.tmul_add, LinearMap.comp_apply, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
        | @homogeneous p₂ y =>
        change twistBimRegFwd data (dgExtDifferential (colOppMod data) (rowMod data) (x.1 ⊗ₜ[R] y.1)) =
          (twistBimDGM data (regularModule (E U))).d (twistBimRegFwd data (x.1 ⊗ₜ[R] y.1))
        rw [dgExtDifferential_tmul (colOppMod data) (rowMod data) p₁ x y.1, map_add, map_zsmul,
          twistBimRegFwd_tmul data ((colOppMod data).d_mem p₁ x.1 x.2) y.2,
          twistBimRegFwd_tmul data x.2 ((rowMod data).d_mem p₂ y.1 y.2),
          twistBimRegFwd_tmul data x.2 y.2, twistBimDGM_of_d]
        have hof : ∀ {p q : ℤ} (h : p = q) (u : TwistBim data (regularModule (E U)) p)
            (v : TwistBim data (regularModule (E U)) q),
            (∀ a b, u.val a b = v.val a b) →
            DirectSum.of (TwistBim data (regularModule (E U))) p u =
              DirectSum.of (TwistBim data (regularModule (E U))) q v := by
          rintro p _ rfl u v h; exact congrArg _ (TwistBim.ext h)
        have hc : ∀ {p q : ℤ} (h : p = q) (W : TwistBim data (regularModule (E U)) p) (a b : α),
            (TwistBim.castDeg h W).val a b = W.val a b := by rintro p _ rfl _ _ _; rfl
        rw [show DirectSum.of (TwistBim data (regularModule (E U))) (p₁ + 1 + p₂) _ =
            DirectSum.of (TwistBim data (regularModule (E U))) (p₁ + p₂ + 1)
              (TwistBim.castDeg (by ring) _) from hof (by ring) _ _ fun a b ↦ (hc _ _ a b).symm,
          show DirectSum.of (TwistBim data (regularModule (E U))) (p₁ + (p₂ + 1)) _ =
            DirectSum.of (TwistBim data (regularModule (E U))) (p₁ + p₂ + 1)
              (TwistBim.castDeg (by ring) _) from hof (by ring) _ _ fun a b ↦ (hc _ _ a b).symm,
          ← map_zsmul (DirectSum.of (TwistBim data (regularModule (E U))) (p₁ + p₂ + 1)),
          ← map_add (DirectSum.of (TwistBim data (regularModule (E U))) (p₁ + p₂ + 1))]
        refine congrArg _ (TwistBim.ext fun a b ↦ ?_)
        change (TwistBim.castDeg _ _).val a b + (p₁.negOnePow : ℤ) • (TwistBim.castDeg _ _).val a b = _
        rw [hc, hc]
        dsimp only [twistBimRegFwdDeg, TwistBim.d]
        change pt U (TwistCol.ent data ((TwistCol.module data).d x.1) a) (rowEnt data y.1 b) +
            (p₁.negOnePow : ℤ) • pt U (TwistCol.ent data x.1 a) (rowEnt data (rowD data y.1) b) = _
        rw [TwistCol.ent_d, rowEnt_d_of_mem data y.2 b, pt_add_left, pt_sub_right, pt_zsmul_left,
          pt_zsmul_right, pt_sum_left, pt_sum_right, smul_sub, smul_smul, ede_negOnePow_mul,
          show (E U).d (pt U (TwistCol.ent data x.1 a) (rowEnt data y.1 b)) = _ from
            ede_pt_d U (x.2 a) (rowEnt data y.1 b), smul_add, TwistCol.sgn, smul_smul, ede_negOnePow_mul]
        have h1 : ∀ i : α, pt U (data.δ a i * TwistCol.ent data x.1 i) (rowEnt data y.1 b) =
            bimLMul (regularModule (E U)) (p₁ + p₂ + data.deg b - data.deg i)
              (data.δ a i) (pt U (TwistCol.ent data x.1 i) (rowEnt data y.1 b)) := fun i ↦
          (ede_bimLMul_pt U (data.δ_mem a i) (x.2 i) (y.2 b) _ (by ring)).symm
        have h2 : ∀ i : α, pt U (TwistCol.ent data x.1 a) (rowEnt data y.1 i * data.δ i b) =
            bimRMul (regularModule (E U)) (pt U (TwistCol.ent data x.1 a) (rowEnt data y.1 i)) (data.δ i b) :=
          fun i ↦ (ede_bimRMul_pt U _ _ _).symm
        simp_rw [h1, h2]
        rw [show ((data.deg a + (p₁ - data.deg a)).negOnePow : ℤ) = (p₁.negOnePow : ℤ) from
          ede_negOnePow_eq ⟨0, by ring⟩]
        simp only [Finset.smul_sum]; dsimp only [TwistCol.ent]; abel }
  Hom.isoOfBijective fwd <| Function.bijective_iff_has_inverse.mpr ⟨twistBimRegInv data, fun z ↦ by
    have key : (twistBimRegInv data).comp (twistBimRegFwd data) = LinearMap.id := by
      refine TensorProduct.ext' fun x y ↦ ?_
      induction x using DirectSum.Decomposition.inductionOn (colOppMod data).grading with
      | zero => simp
      | add _ _ h₁ h₂ => simp [TensorProduct.add_tmul, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
      | @homogeneous p₁ x =>
      induction y using DirectSum.Decomposition.inductionOn (rowMod data).grading with
      | zero => simp
      | add _ _ h₁ h₂ => simp [TensorProduct.tmul_add, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
      | @homogeneous p₂ y =>
      rw [LinearMap.comp_apply, LinearMap.id_apply, twistBimRegFwd_tmul data x.2 y.2]
      change DirectSum.toModule R ℤ ((colOppMod data).M ⊗[R] (rowMod data).M) _
          (DirectSum.lof R ℤ (TwistBim data (regularModule (E U))) (p₁ + p₂) _) = _
      rw [DirectSum.toModule_lof (M := TwistBim data (regularModule (E U))) R (p₁ + p₂)]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk, twistBimRegFwdDeg]
      simp only [liftE_pt, LinearMap.coe_mk, AddHom.coe_mk]
      simp_rw [← TensorProduct.tmul_sum, ← row_expand data y.1]
      rw [← TensorProduct.sum_tmul]
      exact congrArg (· ⊗ₜ[R] y.1) ((TwistCol.basis data).expand x.1)
    exact LinearMap.congr_fun key z, fun z ↦ by
    have key : (twistBimRegFwd data).comp (twistBimRegInv data) = LinearMap.id := by
      refine DirectSum.linearMap_ext R fun m ↦ LinearMap.ext fun X ↦ ?_
      change twistBimRegFwd data (DirectSum.toModule R ℤ ((colOppMod data).M ⊗[R] (rowMod data).M) _
          (DirectSum.lof R ℤ (TwistBim data (regularModule (E U))) m X)) = _
      rw [DirectSum.toModule_lof (M := TwistBim data (regularModule (E U))) R m X]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [map_sum]
      let pairEntry (a b : α) : (E U).A →ₗ[R] (colOppMod data).M ⊗[R] (rowMod data).M :=
        liftE U
          { toFun := fun u₁ ↦
              { toFun := fun u₂ ↦ (op u₁ • TwistCol.gen data a) ⊗ₜ[R] rowSingle data b u₂
                map_add' := fun _ _ ↦ by
                  rw [← TensorProduct.tmul_add]; congr 1
                  exact Subtype.ext (funext fun b' ↦ by
                    change Pi.single (M := fun _ : α ↦ U.A) b ((_ + _) * _) b' = Pi.single (M := fun _ : α ↦ U.A) b _ b' + Pi.single (M := fun _ : α ↦ U.A) b _ b'
                    rw [add_mul, Pi.single_add, Pi.add_apply])
                map_smul' := fun c _ ↦ by
                  rw [RingHom.id_apply, ← TensorProduct.tmul_smul]; congr 1
                  exact Subtype.ext (funext fun b' ↦ by
                    change Pi.single (M := fun _ : α ↦ U.A) b ((c • _) * _) b' = c • Pi.single (M := fun _ : α ↦ U.A) b _ b'
                    rw [smul_mul_assoc, Pi.single_smul, Pi.smul_apply]) }
            map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
              dsimp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
              rw [MulOpposite.op_add, add_smul, TensorProduct.add_tmul]
            map_smul' := fun c _ ↦ LinearMap.ext fun _ ↦ by
              dsimp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply]
              rw [MulOpposite.op_smul, smul_assoc, TensorProduct.smul_tmul'] }
      have hterm : ∀ (a b : α) (e : (E U).A) (he : e ∈ (E U).grading (m + data.deg b - data.deg a)),
          twistBimRegFwd data (pairEntry a b e) =
            DirectSum.of (TwistBim data (regularModule (E U))) m
              ⟨fun a' b' ↦ if a' = a ∧ b' = b then e * pt U (data.f a) (data.f b) else 0,
               fun a' b' ↦ by
                 split_ifs with h
                 · rcases h with ⟨ha, hb⟩; subst a'; subst b'
                   have hm := SetLike.mul_mem_graded he (by simpa using pt_mem U (data.f_mem a) (data.f_mem b))
                   rwa [add_zero] at hm
                 · exact (E U).grading _ |>.zero_mem,
               fun a' b' ↦ by
                 split_ifs with h
                 · rcases h with ⟨ha, hb⟩; subst a'; subst b'
                   change (e * pt U (data.f a) (data.f b)) * pt U (data.f a) (data.f b) = _
                   rw [mul_assoc, Env.pt_mul U (data.f_mem a) (data.f_mem b) (data.f_mem a) (data.f_mem b),
                     mul_zero, add_zero, Int.negOnePow_zero, one_smul, data.f_idem, data.f_idem]
                 · exact zero_mul _⟩ := fun a b e he ↦ by
        refine ed_induction_pt_mem U
          (by
            rw [map_zero, map_zero]
            exact ((congrArg (DirectSum.of (TwistBim data (regularModule (E U))) m)
              (TwistBim.ext fun a' b' ↦ by
                change (if a' = a ∧ b' = b then 0 * pt U (data.f a) (data.f b) else 0) = 0
                split_ifs <;> simp)).trans (map_zero _)).symm)
          (fun _ _ _ _ h₁ h₂ ↦ by
            rw [map_add, map_add, h₁, h₂, ← map_add (DirectSum.of (TwistBim data (regularModule (E U))) m)]
            exact congrArg _ (TwistBim.ext fun a' b' ↦ by
              change (if a' = a ∧ b' = b then _ * pt U (data.f a) (data.f b) else 0) +
                (if a' = a ∧ b' = b then _ * pt U (data.f a) (data.f b) else 0) =
                (if a' = a ∧ b' = b then (_ + _) * pt U (data.f a) (data.f b) else 0)
              split_ifs <;> simp [add_mul]))
          (fun c _ _ h₁ ↦ by
            rw [map_smul, map_smul, h₁, ← DirectSum.of_smul R]
            exact congrArg _ (TwistBim.ext fun a' b' ↦ by
              change c • (if a' = a ∧ b' = b then _ * pt U (data.f a) (data.f b) else 0) =
                (if a' = a ∧ b' = b then (c • _) * pt U (data.f a) (data.f b) else 0)
              split_ifs <;> simp [smul_mul_assoc]))
          (fun p₁ p₂ u₁ u₂ hu₁ hu₂ hpq ↦ by
            dsimp only [pairEntry]
            rw [liftE_pt]
            dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
            have hx : op u₁ • TwistCol.gen data a ∈ (colOppMod data).grading (data.deg a + p₁) :=
              (TwistCol.module data).smul_mem _ _ _ _ ((TwistCol.basis data).gen_mem a) hu₁
            have hy : rowSingle data b u₂ ∈ (rowMod data).grading (p₂ - data.deg b) :=
              rowMod_single_mem data b hu₂
            rw [twistBimRegFwd_tmul data hx hy]
            have hof : ∀ {p q' : ℤ} (h : p = q') (u : TwistBim data (regularModule (E U)) p)
                (v : TwistBim data (regularModule (E U)) q'),
                (∀ a' b', u.val a' b' = v.val a' b') →
                DirectSum.of (TwistBim data (regularModule (E U))) p u =
                  DirectSum.of (TwistBim data (regularModule (E U))) q' v := by
              rintro p _ rfl u v h; exact congrArg _ (TwistBim.ext h)
            refine hof (by omega) _ _ fun a' b' ↦ ?_
            dsimp only [twistBimRegFwdDeg]
            rw [TwistCol.ent_smul, TwistCol.ent_gen, rowEnt_single]
            split_ifs with h
            · rcases h with ⟨ha, hb⟩; subst a'; subst b'
              rw [Pi.single_eq_same, Pi.single_eq_same, Env.pt_mul U hu₁ hu₂ (data.f_mem a) (data.f_mem b),
                mul_zero, mul_zero, add_zero, Int.negOnePow_zero, one_smul]
            · by_cases ha : a' = a
              · have hb : b' ≠ b := fun hb ↦ h ⟨ha, hb⟩
                rw [Pi.single_eq_of_ne hb, pt_zero_right]
              · rw [Pi.single_eq_of_ne ha, zero_mul, pt_zero_left]) he
      rw [Finset.sum_congr rfl fun a _ ↦ by
            rw [map_sum, Finset.sum_congr rfl fun b _ ↦ hterm a b (X.val a b) (X.mem a b),
              ← map_sum (DirectSum.of (TwistBim data (regularModule (E U))) m)],
          ← map_sum (DirectSum.of (TwistBim data (regularModule (E U))) m)]
      refine congrArg (DirectSum.of (TwistBim data (regularModule (E U))) m)
        (TwistBim.ext fun a' b' ↦ ?_)
      have hvs : ∀ (s : Finset α) (g : α → TwistBim data (regularModule (E U)) m),
          (∑ i ∈ s, g i).val a' b' = ∑ i ∈ s, (g i).val a' b' := fun s g ↦ by
        induction s using Finset.induction_on with
        | empty => rfl
        | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, TwistBim.val_add, ih]
      simp_rw [hvs]
      change ∑ a : α, ∑ b : α, (if a' = a ∧ b' = b then X.val a b * pt U (data.f a) (data.f b) else 0) = X.val a' b'
      rw [Finset.sum_eq_single a' (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ if_neg fun h ↦ ha h.1.symm) (by simp),
        Finset.sum_eq_single b' (fun b _ hb ↦ if_neg fun h ↦ hb h.2.symm) (by simp),
        if_pos ⟨rfl, rfl⟩]
      exact X.cut a' b'
    exact LinearMap.congr_fun key z⟩

lemma twistBimRegIso_tmul (data : TwistCol.Data U α) {p₁ p₂ : ℤ}
    {x : (colOppMod data).M} (hx : x ∈ (colOppMod data).grading p₁)
    {y : (rowMod data).M} (hy : y ∈ (rowMod data).grading p₂) :
    (twistBimRegIso data).hom.toFun (x ⊗ₜ[R] y) =
      DirectSum.of (TwistBim data (regularModule (E U))) (p₁ + p₂)
        (twistBimRegFwdDeg data p₁ p₂ ⟨x, hx⟩ ⟨y, hy⟩) :=
  twistBimRegFwd_tmul data hx hy

end ColRow

/-! ## Section 3: `alpha0`, `beta0`, `extHom`, and factorization of `singleEvalToHom` -/

section AlphaBetaExt

variable {U : DifferentialGradedAlgebra.{0, 0} R} {α : Type} [Fintype α] [DecidableEq α]

/-- Outer-product matrix `x ⊗ y ↦ (c, b ↦ x c * y b)` in `TwistEnd.dga data`. -/
def outerMat (data : TwistCol.Data U α) (x : (TwistCol.module data).M) (y : (rowMod data).M) :
    (TwistEnd.dga data).A :=
  ⟨fun c b ↦ TwistCol.ent data x c * rowEnt data y b, fun c b ↦
    ⟨by rw [← mul_assoc, TwistCol.f_ent], by rw [mul_assoc, rowEnt_f]⟩⟩

lemma outerMat_mem (data : TwistCol.Data U α) {p₁ p₂ : ℤ}
    {x : (TwistCol.module data).M} (hx : x ∈ (TwistCol.module data).grading p₁)
    {y : (rowMod data).M} (hy : y ∈ (rowMod data).grading p₂) :
    outerMat data x y ∈ (TwistEnd.dga data).grading (p₁ + p₂) := fun c b ↦ by
  have hm := SetLike.mul_mem_graded (hx c) (hy b)
  rwa [show p₁ - data.deg c + (p₂ + data.deg b) = p₁ + p₂ + data.deg b - data.deg c from by ring] at hm

lemma outerMat_mul_right (data : TwistCol.Data U α) (x : (TwistCol.module data).M)
    (y : (rowMod data).M) (Q : (TwistEnd.dga data).A) :
    outerMat data x (HSMul.hSMul (β := (rowMod data).M) (op Q) y) = outerMat data x y * Q :=
  TwistEnd.ext data fun c b' ↦ by
    change TwistCol.ent data x c * ∑ b, rowEnt data y b * TwistEnd.val data Q b b' =
      ∑ b, (TwistCol.ent data x c * rowEnt data y b) * TwistEnd.val data Q b b'
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ (mul_assoc _ _ _).symm

lemma outerMat_mul_left (data : TwistCol.Data U α) (P : (TwistEnd.dga data).A)
    (x : (TwistCol.module data).M) (y : (rowMod data).M) :
    outerMat data (TwistEnd.mulVec data P x) y = P * outerMat data x y :=
  TwistEnd.ext data fun a' d ↦ by
    change (∑ a, TwistEnd.val data P a' a * TwistCol.ent data x a) * rowEnt data y d =
      ∑ a, TwistEnd.val data P a' a * (TwistCol.ent data x a * rowEnt data y d)
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ ↦ mul_assoc _ _ _

lemma outerMat_d (data : TwistCol.Data U α) {p₁ p₂ : ℤ}
    {x : (TwistCol.module data).M} (hx : x ∈ (TwistCol.module data).grading p₁)
    {y : (rowMod data).M} (hy : y ∈ (rowMod data).grading p₂) :
    (TwistEnd.dga data).d (outerMat data x y) =
      outerMat data ((TwistCol.module data).d x) y +
        (p₁.negOnePow : ℤ) • outerMat data x ((rowMod data).d y) :=
  TwistEnd.ext data fun c b ↦ by
    change TwistEnd.val data (TwistEnd.dLin data (outerMat data x y)) c b = _
    rw [TwistEnd.val_dLin_homog data (outerMat_mem data hx hy)]
    change ∑ i, data.δ c i * (TwistCol.ent data x i * rowEnt data y b) +
        TwistCol.sgn data c • U.d (TwistCol.ent data x c * rowEnt data y b) -
        ((p₁ + p₂).negOnePow : ℤ) • ∑ i, (TwistCol.ent data x c * rowEnt data y i) * data.δ i b =
      TwistCol.ent data ((TwistCol.module data).d x) c * rowEnt data y b +
        (p₁.negOnePow : ℤ) • (TwistCol.ent data x c * rowEnt data (rowD data y) b)
    rw [show U.d (TwistCol.ent data x c * rowEnt data y b) = _ from
          U.leibniz (p₁ - data.deg c) (p₂ + data.deg b) _ _ (hx c) (hy b),
      TwistCol.ent_d, rowEnt_d_of_mem data hy b, add_mul, mul_sub, mul_smul_comm, Finset.sum_mul, Finset.mul_sum,
      TwistCol.sgn, smul_add, smul_sub, smul_mul_assoc, smul_smul, smul_smul,
      ede_negOnePow_mul, ede_negOnePow_mul,
      show ((data.deg c + (p₁ - data.deg c)).negOnePow : ℤ) = (p₁.negOnePow : ℤ) from
        ede_negOnePow_eq ⟨0, by ring⟩]
    simp_rw [mul_assoc]; abel

/-- Degree-`p₁` map `alpha0Deg x : HomogeneousMap B (rowMod data) (regularModule B) p₁`. -/
def alpha0Deg (data : TwistCol.Data U α) (p₁ : ℤ) (x : (colOppMod data).grading p₁) :
    HomogeneousMap (TwistEnd.dga data) (rowMod data) (regularModule (TwistEnd.dga data)) p₁ :=
  ⟨{ toFun := fun y ↦ outerMat data x.1 y
     map_add' := fun _ _ ↦ TwistEnd.ext data fun _ _ ↦ mul_add _ _ _
     map_smul' := fun c _ ↦ TwistEnd.ext data fun _ _ ↦ mul_smul_comm c _ _ },
   fun p₂ y hy ↦ by
     have hm := outerMat_mem data x.2 hy
     rwa [add_comm] at hm,
   fun Q y ↦ outerMat_mul_right data x.1 y Q⟩

/-- Canonical cochain map `alpha0 data : colOppMod data ⟶ homDGM B (rowMod data) B`. -/
def alpha0 (data : TwistCol.Data U α) :
    restrictScalars (baseHom (oppAlgebra (TwistEnd.dga data))) (colOppMod data) ⟶
      homDGM (TwistEnd.dga data) (rowMod data) (regularModule (TwistEnd.dga data)) :=
  let B := TwistEnd.dga data
  let F := fun k ↦ ↥(HomogeneousMap B (rowMod data) (regularModule B) k)
  let f : (colOppMod data).M →ₗ[R] ⨁ k, F k :=
    (DirectSum.toModule R ℤ (⨁ k, F k) fun p₁ ↦
      (DirectSum.lof R ℤ F p₁).comp
        ({ toFun := alpha0Deg data p₁
           map_add' := fun _ _ ↦ Subtype.ext (LinearMap.ext fun _ ↦ TwistEnd.ext data fun _ _ ↦ add_mul _ _ _)
           map_smul' := fun c _ ↦ Subtype.ext (LinearMap.ext fun _ ↦ TwistEnd.ext data fun _ _ ↦ smul_mul_assoc c _ _) } :
          (colOppMod data).grading p₁ →ₗ[R] F p₁)).comp
      (DirectSum.decomposeLinearEquiv (colOppMod data).grading).toLinearMap
  have hf_of : ∀ (p₁ : ℤ) (x : (colOppMod data).grading p₁), f x.1 = DirectSum.of F p₁ (alpha0Deg data p₁ x) := fun p₁ x ↦ by
    dsimp only [f]
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, DirectSum.decomposeLinearEquiv_apply,
      DirectSum.decompose_coe (colOppMod data).grading x,
      ← DirectSum.lof_eq_of R (M := fun i ↦ ↥((colOppMod data).grading i))]
    exact DirectSum.toModule_lof (M := fun i ↦ ↥((colOppMod data).grading i)) R p₁ x
  { toFun := f
    map_smul := fun x r ↦ by rw [ede_smul_ground]; exact f.map_smul (show R from r) x
    map_grading := fun p₁ x hx ↦ ⟨alpha0Deg data p₁ ⟨x, hx⟩, by rw [DirectSum.lof_eq_of R (M := F)]; exact (hf_of p₁ ⟨x, hx⟩).symm⟩
    map_d := LinearMap.ext fun x ↦ by
      induction x using DirectSum.Decomposition.inductionOn (colOppMod data).grading with
      | zero => simp
      | add _ _ h₁ h₂ => simp [LinearMap.comp_apply, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
      | @homogeneous p₁ x =>
        change f ((colOppMod data).d x.1) = (homDGM B (rowMod data) (regularModule B)).d (f x.1)
        rw [hf_of (p₁ + 1) ⟨(colOppMod data).d x.1, (colOppMod data).d_mem p₁ x.1 x.2⟩,
          hf_of p₁ x, groundDGM_of_d]
        refine congrArg (DirectSum.of F (p₁ + 1)) (Subtype.ext (LinearMap.ext fun y ↦ ?_))
        induction y using DirectSum.Decomposition.inductionOn (rowMod data).grading with
        | zero => simp
        | add _ _ h₁ h₂ => simp [map_add, smul_add] at h₁ h₂ ⊢; rw [h₁, h₂]
        | @homogeneous p₂ y =>
          change outerMat data ((TwistCol.module data).d x.1) y.1 =
            B.d (outerMat data x.1 y.1) - DifferentialGraded.gradedSign R p₁ • outerMat data x.1 ((rowMod data).d y.1)
          rw [ede_gradedSign_smul, outerMat_d data x.2 y.2, add_sub_cancel_right] }

lemma alpha0_of_mem (data : TwistCol.Data U α) {p₁ : ℤ} {x : (colOppMod data).M}
    (hx : x ∈ (colOppMod data).grading p₁) :
    (alpha0 data).toFun x =
      DirectSum.of (fun k ↦ ↥(HomogeneousMap (TwistEnd.dga data) (rowMod data) (regularModule (TwistEnd.dga data)) k))
        p₁ (alpha0Deg data p₁ ⟨x, hx⟩) := by
  change DirectSum.toModule R ℤ
      (⨁ k, ↥(HomogeneousMap (TwistEnd.dga data) (rowMod data) (regularModule (TwistEnd.dga data)) k)) _
      (DirectSum.decompose (colOppMod data).grading x) = _
  rw [DirectSum.decompose_of_mem (colOppMod data).grading hx,
    ← DirectSum.lof_eq_of R (M := fun i ↦ ↥((colOppMod data).grading i))]
  exact DirectSum.toModule_lof (M := fun i ↦ ↥((colOppMod data).grading i)) R p₁ ⟨x, hx⟩

/-- Degree-`p₂` map `beta0Deg y : HomogeneousMap Bᵒᵖ (colOppMod data) (regularModule Bᵒᵖ) p₂`. -/
def beta0Deg (data : TwistCol.Data U α) (p₂ : ℤ) (y : (rowMod data).grading p₂) :
    HomogeneousMap (oppAlgebra (TwistEnd.dga data)) (colOppMod data)
      (regularModule (oppAlgebra (TwistEnd.dga data))) p₂ :=
  let B := TwistEnd.dga data
  let g : (colOppMod data).M →ₗ[R] (oppAlgebra B).A :=
    (DirectSum.toModule R ℤ (oppAlgebra B).A fun p₁ ↦
      { toFun := fun x ↦ ((p₁ * p₂).negOnePow : ℤ) • lo B (outerMat data x.1 y.1)
        map_add' := fun _ _ ↦ by
          rw [show outerMat data _ y.1 = outerMat data _ y.1 + outerMat data _ y.1 from
            TwistEnd.ext data fun _ _ ↦ add_mul _ _ _, map_add, smul_add]
        map_smul' := fun c _ ↦ by
          rw [RingHom.id_apply, show outerMat data _ y.1 = c • outerMat data _ y.1 from
            TwistEnd.ext data fun _ _ ↦ smul_mul_assoc c _ _, map_smul,
            smul_comm ((p₁ * p₂).negOnePow : ℤ) c] }).comp
      (DirectSum.decomposeLinearEquiv (colOppMod data).grading).toLinearMap
  have hg_of : ∀ {p₁ : ℤ} {x : (colOppMod data).M} (hx : x ∈ (colOppMod data).grading p₁),
      g x = ((p₁ * p₂).negOnePow : ℤ) • lo B (outerMat data x y.1) := fun {p₁ x} hx ↦ by
    dsimp only [g]
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, DirectSum.decomposeLinearEquiv_apply,
      DirectSum.decompose_of_mem (colOppMod data).grading hx,
      ← DirectSum.lof_eq_of R (M := fun i ↦ ↥((colOppMod data).grading i))]
    exact DirectSum.toModule_lof (M := fun i ↦ ↥((colOppMod data).grading i)) R p₁ ⟨x, hx⟩
  ⟨g, fun p₁ x hx ↦ by rw [hg_of hx]; exact zsmul_mem (lo_mem B (outerMat_mem data hx y.2)) _,
   fun a x ↦ by
     induction a using DirectSum.Decomposition.inductionOn (oppAlgebra B).grading with
     | zero => simp [map_zero]
     | add _ _ h₁ h₂ => simp [MulOpposite.op_add, add_smul, map_add, h₁, h₂]
     | @homogeneous dP a1 =>
     induction x using DirectSum.Decomposition.inductionOn (colOppMod data).grading with
     | zero => simp [map_zero]
     | add _ _ h₁ h₂ => simp [smul_add, map_add, h₁, h₂]
     | @homogeneous p₁ x =>
     set P := (opposite R B).equiv a1.1
     have hP : P ∈ B.grading dP := ((opposite R B).mem_grading_iff dP a1.1).mp a1.2
     have ha1 : a1.1 = lo B P := ((opposite R B).equiv.symm_apply_apply a1.1).symm
     change g (HSMul.hSMul (β := (colOppMod data).M) (op a1.1) x.1) = g x.1 * a1.1
     rw [ha1, colOppMod_smul_lo data hP x.2, map_zsmul,
       hg_of (by
         intro c; exact Submodule.sum_mem _ fun b _ ↦ by
           have hm := SetLike.mul_mem_graded (hP c b) (x.2 b)
           rwa [show dP + data.deg b - data.deg c + (p₁ - data.deg b) = p₁ + dP - data.deg c from by ring] at hm),
       hg_of x.2, outerMat_mul_left data P x.1 y.1, smul_mul_assoc,
       lo_mul B (outerMat_mem data x.2 y.2) hP, Units.smul_def, smul_smul, smul_smul,
       ede_negOnePow_mul, ede_negOnePow_mul]
     exact congrArg (· • _) (ede_negOnePow_eq ⟨0, by ring⟩)⟩

lemma beta0Deg_apply (data : TwistCol.Data U α) {p₁ p₂ : ℤ}
    {x : (colOppMod data).M} (hx : x ∈ (colOppMod data).grading p₁)
    (y : (rowMod data).grading p₂) :
    (beta0Deg data p₂ y).val x = ((p₁ * p₂).negOnePow : ℤ) • lo (TwistEnd.dga data) (outerMat data x y.1) := by
  dsimp only [beta0Deg]
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, DirectSum.decomposeLinearEquiv_apply,
    DirectSum.decompose_of_mem (colOppMod data).grading hx,
    ← DirectSum.lof_eq_of R (M := fun i ↦ ↥((colOppMod data).grading i))]
  exact DirectSum.toModule_lof (M := fun i ↦ ↥((colOppMod data).grading i)) R p₁ ⟨x, hx⟩

/-- Canonical cochain map `beta0 data : rowMod data ⟶ homDGM Bᵒᵖ (colOppMod data) Bᵒᵖ`. -/
def beta0 (data : TwistCol.Data U α) :
    restrictScalars (baseHom (TwistEnd.dga data)) (rowMod data) ⟶
      homDGM (oppAlgebra (TwistEnd.dga data)) (colOppMod data)
        (regularModule (oppAlgebra (TwistEnd.dga data))) :=
  let B := TwistEnd.dga data
  let F := fun k ↦ ↥(HomogeneousMap (oppAlgebra B) (colOppMod data) (regularModule (oppAlgebra B)) k)
  let f : (rowMod data).M →ₗ[R] ⨁ k, F k :=
    (DirectSum.toModule R ℤ (⨁ k, F k) fun p₂ ↦
      (DirectSum.lof R ℤ F p₂).comp
        ({ toFun := beta0Deg data p₂
           map_add' := fun y₁ y₂ ↦ Subtype.ext (LinearMap.ext fun x ↦ by
             induction x using DirectSum.Decomposition.inductionOn (colOppMod data).grading with
             | zero => simp
             | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
             | @homogeneous p₁ x =>
               change (beta0Deg data p₂ (y₁ + y₂)).val x.1 = (beta0Deg data p₂ y₁).val x.1 + (beta0Deg data p₂ y₂).val x.1
               rw [beta0Deg_apply data x.2, beta0Deg_apply data x.2, beta0Deg_apply data x.2,
                 show outerMat data x.1 (y₁ + y₂).1 = outerMat data x.1 y₁.1 + outerMat data x.1 y₂.1 from
                   TwistEnd.ext data fun _ _ ↦ mul_add _ _ _, map_add, smul_add])
           map_smul' := fun c y ↦ Subtype.ext (LinearMap.ext fun x ↦ by
             induction x using DirectSum.Decomposition.inductionOn (colOppMod data).grading with
             | zero => simp
             | add _ _ h₁ h₂ => simp [map_add, h₁, h₂, smul_add]
             | @homogeneous p₁ x =>
               change (beta0Deg data p₂ (c • y)).val x.1 = c • (beta0Deg data p₂ y).val x.1
               rw [beta0Deg_apply data x.2, beta0Deg_apply data x.2,
                 show outerMat data x.1 (c • y).1 = c • outerMat data x.1 y.1 from
                   TwistEnd.ext data fun _ _ ↦ mul_smul_comm c _ _, map_smul,
                 smul_comm ((p₁ * p₂).negOnePow : ℤ) c]) } :
          (rowMod data).grading p₂ →ₗ[R] F p₂)).comp
      (DirectSum.decomposeLinearEquiv (rowMod data).grading).toLinearMap
  have hf_of : ∀ (p₂ : ℤ) (y : (rowMod data).grading p₂), f y.1 = DirectSum.of F p₂ (beta0Deg data p₂ y) := fun p₂ y ↦ by
    dsimp only [f]
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, DirectSum.decomposeLinearEquiv_apply,
      DirectSum.decompose_coe (rowMod data).grading y,
      ← DirectSum.lof_eq_of R (M := fun i ↦ ↥((rowMod data).grading i))]
    exact DirectSum.toModule_lof (M := fun i ↦ ↥((rowMod data).grading i)) R p₂ y
  { toFun := f
    map_smul := fun y r ↦ by rw [ede_smul_ground]; exact f.map_smul (show R from r) y
    map_grading := fun p₂ y hy ↦ ⟨beta0Deg data p₂ ⟨y, hy⟩, by rw [DirectSum.lof_eq_of R (M := F)]; exact (hf_of p₂ ⟨y, hy⟩).symm⟩
    map_d := LinearMap.ext fun y ↦ by
      induction y using DirectSum.Decomposition.inductionOn (rowMod data).grading with
      | zero => simp
      | add _ _ h₁ h₂ => simp [LinearMap.comp_apply, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
      | @homogeneous p₂ y =>
        change f ((rowMod data).d y.1) = (homDGM (oppAlgebra B) (colOppMod data) (regularModule (oppAlgebra B))).d (f y.1)
        rw [hf_of (p₂ + 1) ⟨(rowMod data).d y.1, (rowMod data).d_mem p₂ y.1 y.2⟩,
          hf_of p₂ y, groundDGM_of_d]
        refine congrArg (DirectSum.of F (p₂ + 1)) (Subtype.ext (LinearMap.ext fun x ↦ ?_))
        induction x using DirectSum.Decomposition.inductionOn (colOppMod data).grading with
        | zero => simp
        | add _ _ h₁ h₂ => simp [map_add, smul_add] at h₁ h₂ ⊢; rw [h₁, h₂]
        | @homogeneous p₁ x =>
          change (beta0Deg data (p₂ + 1) _).val x.1 =
            (oppAlgebra B).d ((beta0Deg data p₂ y).val x.1) -
              DifferentialGraded.gradedSign R p₂ • (beta0Deg data p₂ y).val ((colOppMod data).d x.1)
          rw [ede_gradedSign_smul, beta0Deg_apply data x.2, beta0Deg_apply data x.2,
            beta0Deg_apply data ((colOppMod data).d_mem p₁ x.1 x.2),
            map_zsmul, lo_d B, outerMat_d data x.2 y.2, map_add, map_zsmul, smul_add,
            smul_smul, smul_smul, ede_negOnePow_mul, ede_negOnePow_mul]
          have h1 : (((p₂ + (p₁ + 1) * p₂).negOnePow : ℤ)) = ((p₁ * p₂).negOnePow : ℤ) :=
            ede_negOnePow_eq ⟨p₂, by ring⟩
          have h2 : (((p₁ * p₂ + p₁).negOnePow : ℤ)) = ((p₁ * (p₂ + 1)).negOnePow : ℤ) :=
            ede_negOnePow_eq ⟨0, by ring⟩
          rw [h1, h2]
          change ((p₁ * (p₂ + 1)).negOnePow : ℤ) • lo B (outerMat data x.1 ((rowMod data).d y.1)) =
            ((p₁ * p₂).negOnePow : ℤ) • lo B (outerMat data ((TwistCol.module data).d x.1) y.1) +
              ((p₁ * (p₂ + 1)).negOnePow : ℤ) • lo B (outerMat data x.1 ((rowMod data).d y.1)) -
              ((p₁ * p₂).negOnePow : ℤ) • lo B (outerMat data ((TwistCol.module data).d x.1) y.1)
          abel }

lemma beta0_of_mem (data : TwistCol.Data U α) {p₂ : ℤ} {y : (rowMod data).M}
    (hy : y ∈ (rowMod data).grading p₂) :
    (beta0 data).toFun y =
      DirectSum.of (fun k ↦ ↥(HomogeneousMap (oppAlgebra (TwistEnd.dga data)) (colOppMod data)
          (regularModule (oppAlgebra (TwistEnd.dga data))) k))
        p₂ (beta0Deg data p₂ ⟨y, hy⟩) := by
  change DirectSum.toModule R ℤ
      (⨁ k, ↥(HomogeneousMap (oppAlgebra (TwistEnd.dga data)) (colOppMod data)
        (regularModule (oppAlgebra (TwistEnd.dga data))) k)) _
      (DirectSum.decompose (rowMod data).grading y) = _
  rw [DirectSum.decompose_of_mem (rowMod data).grading hy,
    ← DirectSum.lof_eq_of R (M := fun i ↦ ↥((rowMod data).grading i))]
  exact DirectSum.toModule_lof (M := fun i ↦ ↥((rowMod data).grading i)) R p₂ ⟨y, hy⟩

/-- Degree-`(n₁ + n₂)` component of `extHom` on `g₁ : Hom(X₂, B)^{n₁}` and `g₂ : Hom(X₁, Bᵒᵖ)^{n₂}`,
sending `x₁ ⊗ₜ x₂` (degrees `k₁, k₂`) to `(-1)^{(n₂ + k₁) k₂} pt B (g₁ x₂) (equiv (g₂ x₁))`. -/
def extHomDeg (B : DifferentialGradedAlgebra.{0, 0} R)
    (X₁ : DifferentialGradedModule.{0, 0, 0} (oppAlgebra B))
    (X₂ : DifferentialGradedModule.{0, 0, 0} B)
    (n₁ n₂ : ℤ)
    (g₁ : HomogeneousMap B X₂ (regularModule B) n₁)
    (g₂ : HomogeneousMap (oppAlgebra B) X₁ (regularModule (oppAlgebra B)) n₂) :
    HomogeneousMap (E B) (dgExtModule X₁ X₂) (regEnv B) (n₁ + n₂) :=
  let pair (k₁ : ℤ) (x₁ : X₁.grading k₁) : X₂.M →ₗ[R] (regEnv B).M :=
    (DirectSum.toModule R ℤ (E B).A fun k₂ ↦
      { toFun := fun x₂ ↦ (((n₂ + k₁) * k₂).negOnePow : ℤ) • pt B (g₁.val x₂.1) ((opposite R B).equiv (g₂.val x₁.1))
        map_add' := fun _ _ ↦ by rw [Submodule.coe_add, map_add, pt_add_left, smul_add]
        map_smul' := fun c _ ↦ by rw [RingHom.id_apply, SetLike.val_smul, map_smul, pt_smul_left, smul_comm (((n₂ + k₁) * k₂).negOnePow : ℤ) c] }).comp
      (DirectSum.decomposeLinearEquiv X₂.grading).toLinearMap
  have hpair : ∀ {k₁ k₂ : ℤ} (x₁ : X₁.grading k₁) {x₂ : X₂.M} (hx₂ : x₂ ∈ X₂.grading k₂),
      pair k₁ x₁ x₂ = (((n₂ + k₁) * k₂).negOnePow : ℤ) • pt B (g₁.val x₂) ((opposite R B).equiv (g₂.val x₁.1)) := fun {k₁ k₂} x₁ {x₂} hx₂ ↦ by
    dsimp only [pair]
    change (DirectSum.toModule R ℤ (E B).A _) (DirectSum.decomposeLinearEquiv X₂.grading x₂) = _
    rw [DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem X₂.grading hx₂, ← DirectSum.lof_eq_of R]
    exact DirectSum.toModule_lof (M := fun i ↦ ↥(X₂.grading i)) R k₂ ⟨x₂, hx₂⟩
  let f : X₁.M ⊗[R] X₂.M →ₗ[R] (regEnv B).M :=
    TensorProduct.lift <|
      (DirectSum.toModule R ℤ (X₂.M →ₗ[R] (regEnv B).M) fun k₁ ↦
        { toFun := pair k₁
          map_add' := fun a b ↦ LinearMap.ext fun x₂ ↦ by
            induction x₂ using DirectSum.Decomposition.inductionOn X₂.grading with
            | zero => simp
            | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
            | @homogeneous k₂ x₂ =>
              rw [LinearMap.add_apply, hpair _ x₂.2, hpair _ x₂.2, hpair _ x₂.2,
                Submodule.coe_add, map_add, map_add, pt_add_right, smul_add]
          map_smul' := fun c a ↦ LinearMap.ext fun x₂ ↦ by
            induction x₂ using DirectSum.Decomposition.inductionOn X₂.grading with
            | zero => simp
            | add _ _ h₁ h₂ => simp [map_add, h₁, h₂, smul_add]
            | @homogeneous k₂ x₂ =>
              rw [LinearMap.smul_apply, RingHom.id_apply, hpair _ x₂.2, hpair _ x₂.2,
                SetLike.val_smul, map_smul, map_smul, pt_smul_right,
                smul_comm (((n₂ + k₁) * k₂).negOnePow : ℤ) c] }).comp
        (DirectSum.decomposeLinearEquiv X₁.grading).toLinearMap
  have hf_tmul : ∀ {k₁ k₂ : ℤ} {x₁ : X₁.M} (hx₁ : x₁ ∈ X₁.grading k₁) {x₂ : X₂.M} (hx₂ : x₂ ∈ X₂.grading k₂),
      f (x₁ ⊗ₜ[R] x₂) = (((n₂ + k₁) * k₂).negOnePow : ℤ) • pt B (g₁.val x₂) ((opposite R B).equiv (g₂.val x₁)) := fun {_ _ x₁} hx₁ {_} hx₂ ↦ by
    dsimp only [f]
    rw [TensorProduct.lift.tmul, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem X₁.grading hx₁,
      ← DirectSum.lof_eq_of R, DirectSum.toModule_lof]
    exact hpair ⟨x₁, hx₁⟩ hx₂
  ⟨f, fun m z hz ↦ by
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h₁ h₂ ↦ by
      rw [map_add]; exact (regEnv B).grading _ |>.add_mem h₁ h₂) (fun c _ _ h₁ ↦ by
      rw [map_smul]; exact (regEnv B).grading _ |>.smul_mem c h₁) hz
    rintro _ ⟨k₁, k₂, x₁, x₂, hx₁, hx₂, rfl, rfl⟩
    change f (x₁ ⊗ₜ[R] x₂) ∈ (regEnv B).grading (k₁ + k₂ + (n₁ + n₂))
    rw [show f (x₁ ⊗ₜ[R] x₂) = _ from hf_tmul hx₁ hx₂]
    refine zsmul_mem ?_ _
    have hm := pt_mem B (g₁.property.1 k₂ x₂ hx₂) (((opposite R B).mem_grading_iff _ _).mp (g₂.property.1 k₁ x₁ hx₁))
    rwa [show k₂ + n₁ + (k₁ + n₂) = k₁ + k₂ + (n₁ + n₂) from by ring] at hm,
   fun e z ↦ by
    induction e using induction_pt B with
    | h0 => simp [map_zero]
    | hadd _ _ h₁ h₂ => simp [MulOpposite.op_add, add_smul, map_add, h₁, h₂]
    | hpt dP dQ P Q hP hQ =>
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add _ _ h₁ h₂ => simp [smul_add, map_add, h₁, h₂]
    | tmul x₁ x₂ =>
    induction x₁ using DirectSum.Decomposition.inductionOn X₁.grading with
    | zero => simp
    | add _ _ h₁ h₂ => simp [TensorProduct.add_tmul, smul_add, map_add, h₁, h₂]
    | @homogeneous k₁ x₁ =>
    induction x₂ using DirectSum.Decomposition.inductionOn X₂.grading with
    | zero => simp
    | add _ _ h₁ h₂ => simp [TensorProduct.tmul_add, smul_add, map_add, h₁, h₂]
    | @homogeneous k₂ x₂ =>
    have hg₁x : g₁.val x₂.1 ∈ B.grading (k₂ + n₁) := g₁.property.1 k₂ x₂.1 x₂.2
    have hg₂x : g₂.val x₁.1 ∈ (oppAlgebra B).grading (k₁ + n₂) := g₂.property.1 k₁ x₁.1 x₁.2
    have hg₂x' : (opposite R B).equiv (g₂.val x₁.1) ∈ B.grading (k₁ + n₂) :=
      ((opposite R B).mem_grading_iff _ _).mp hg₂x
    rw [dgExtAct_pt X₁ X₂ hP Q x₁.1 x₂.2, map_zsmul]
    refine (congrArg (((dP * k₂).negOnePow : ℤ) • ·)
      (hf_tmul (X₁.smul_mem k₁ dP x₁.1 (lo B P) x₁.2 (lo_mem B hP)) (X₂.smul_mem k₂ dQ x₂.1 Q x₂.2 hQ))).trans ?_
    refine Eq.trans ?_ (congrArg (HSMul.hSMul (β := (regEnv B).M) (op (pt B P Q))) (hf_tmul x₁.2 x₂.2).symm)
    rw [g₁.property.2 Q x₂.1, g₂.property.2 (lo B P) x₁.1]
    change ((dP * k₂).negOnePow : ℤ) • (((n₂ + (k₁ + dP)) * (k₂ + dQ)).negOnePow : ℤ) •
        pt B (g₁.val x₂.1 * Q) ((opposite R B).equiv (g₂.val x₁.1 * lo B P)) =
      HSMul.hSMul (β := (regEnv B).M) (op (pt B P Q))
        ((((n₂ + k₁) * k₂).negOnePow : ℤ) • pt B (g₁.val x₂.1) ((opposite R B).equiv (g₂.val x₁.1)))
    rw [(opposite R B).map_mul_of_mem (k₁ + n₂) dP _ _ hg₂x (lo_mem B hP), equiv_lo, Units.smul_def,
      pt_zsmul_right, smul_comm (op (pt B P Q)), ede_regEnv_pt_pt B hg₁x hg₂x' hP hQ,
      smul_smul, smul_smul, smul_smul, ede_negOnePow_mul, ede_negOnePow_mul, ede_negOnePow_mul]
    exact congrArg (· • _) (ede_negOnePow_eq ⟨-(dP * n₁) - k₂ * dQ - dQ * n₁, by ring⟩)⟩

lemma extHomDeg_tmul (B : DifferentialGradedAlgebra.{0, 0} R)
    (X₁ : DifferentialGradedModule.{0, 0, 0} (oppAlgebra B))
    (X₂ : DifferentialGradedModule.{0, 0, 0} B)
    {n₁ n₂ k₁ k₂ : ℤ}
    (g₁ : HomogeneousMap B X₂ (regularModule B) n₁)
    (g₂ : HomogeneousMap (oppAlgebra B) X₁ (regularModule (oppAlgebra B)) n₂)
    {x₁ : X₁.M} (hx₁ : x₁ ∈ X₁.grading k₁) {x₂ : X₂.M} (hx₂ : x₂ ∈ X₂.grading k₂) :
    (extHomDeg B X₁ X₂ n₁ n₂ g₁ g₂).val (x₁ ⊗ₜ[R] x₂) =
      (((n₂ + k₁) * k₂).negOnePow : ℤ) • pt B (g₁.val x₂) ((opposite R B).equiv (g₂.val x₁)) := by
  change DirectSum.toModule R ℤ (X₂.M →ₗ[R] (regEnv B).M) _
      (DirectSum.decompose X₁.grading x₁) x₂ = _
  rw [DirectSum.decompose_of_mem X₁.grading hx₁,
    ← DirectSum.lof_eq_of R (M := fun i ↦ ↥(X₁.grading i)),
    DirectSum.toModule_lof (M := fun i ↦ ↥(X₁.grading i)) R k₁ ⟨x₁, hx₁⟩]
  change DirectSum.toModule R ℤ (E B).A _ (DirectSum.decompose X₂.grading x₂) = _
  rw [DirectSum.decompose_of_mem X₂.grading hx₂,
    ← DirectSum.lof_eq_of R (M := fun i ↦ ↥(X₂.grading i))]
  exact DirectSum.toModule_lof (M := fun i ↦ ↥(X₂.grading i)) R k₂ ⟨x₂, hx₂⟩

/-- Canonical comparison cochain map
`extGround (homDGM B X₂ B) (homDGM Bᵒᵖ X₁ Bᵒᵖ) ⟶ homDGM (E B) (dgExtModule X₁ X₂) (regEnv B)`. -/
def extHom (B : DifferentialGradedAlgebra.{0, 0} R)
    (X₁ : DifferentialGradedModule.{0, 0, 0} (oppAlgebra B))
    (X₂ : DifferentialGradedModule.{0, 0, 0} B) :
    extGround (homDGM B X₂ (regularModule B))
        (homDGM (oppAlgebra B) X₁ (regularModule (oppAlgebra B))) ⟶
      homDGM (E B) (dgExtModule X₁ X₂) (regEnv B) :=
  let F₁ := fun k ↦ ↥(HomogeneousMap B X₂ (regularModule B) k)
  let F₂ := fun k ↦ ↥(HomogeneousMap (oppAlgebra B) X₁ (regularModule (oppAlgebra B)) k)
  let F := fun k ↦ ↥(HomogeneousMap (E B) (dgExtModule X₁ X₂) (regEnv B) k)
  let bil (n₁ : ℤ) (g₁ : F₁ n₁) : (⨁ k, F₂ k) →ₗ[R] (⨁ k, F k) :=
    DirectSum.toModule R ℤ (⨁ k, F k) fun n₂ ↦
      (DirectSum.lof R ℤ F (n₁ + n₂)).comp
        ({ toFun := fun g₂ ↦ extHomDeg B X₁ X₂ n₁ n₂ g₁ g₂
           map_add' := fun a b ↦ Subtype.ext (TensorProduct.ext' fun x₁ x₂ ↦ by
             induction x₁ using DirectSum.Decomposition.inductionOn X₁.grading with
             | zero => simp | add _ _ h₁ h₂ => simp [TensorProduct.add_tmul, map_add, h₁, h₂]
             | @homogeneous k₁ x₁ =>
             induction x₂ using DirectSum.Decomposition.inductionOn X₂.grading with
             | zero => simp | add _ _ h₁ h₂ => simp [TensorProduct.tmul_add, map_add, h₁, h₂]
             | @homogeneous k₂ x₂ =>
               change (extHomDeg B X₁ X₂ n₁ n₂ g₁ (a + b)).val (x₁.1 ⊗ₜ[R] x₂.1) =
                 (extHomDeg B X₁ X₂ n₁ n₂ g₁ a).val (x₁.1 ⊗ₜ[R] x₂.1) + (extHomDeg B X₁ X₂ n₁ n₂ g₁ b).val (x₁.1 ⊗ₜ[R] x₂.1)
               rw [extHomDeg_tmul B X₁ X₂ _ _ x₁.2 x₂.2, extHomDeg_tmul B X₁ X₂ _ _ x₁.2 x₂.2,
                 extHomDeg_tmul B X₁ X₂ _ _ x₁.2 x₂.2, Submodule.coe_add, LinearMap.add_apply, map_add, pt_add_right, smul_add])
           map_smul' := fun c a ↦ Subtype.ext (TensorProduct.ext' fun x₁ x₂ ↦ by
             induction x₁ using DirectSum.Decomposition.inductionOn X₁.grading with
             | zero => simp | add _ _ h₁ h₂ => simp [TensorProduct.add_tmul, map_add, h₁, h₂, smul_add]
             | @homogeneous k₁ x₁ =>
             induction x₂ using DirectSum.Decomposition.inductionOn X₂.grading with
             | zero => simp | add _ _ h₁ h₂ => simp [TensorProduct.tmul_add, map_add, h₁, h₂, smul_add]
             | @homogeneous k₂ x₂ =>
               change (extHomDeg B X₁ X₂ n₁ n₂ g₁ (c • a)).val (x₁.1 ⊗ₜ[R] x₂.1) =
                 c • (extHomDeg B X₁ X₂ n₁ n₂ g₁ a).val (x₁.1 ⊗ₜ[R] x₂.1)
               rw [extHomDeg_tmul B X₁ X₂ _ _ x₁.2 x₂.2, extHomDeg_tmul B X₁ X₂ _ _ x₁.2 x₂.2,
                 SetLike.val_smul, LinearMap.smul_apply, map_smul, pt_smul_right,
                 smul_comm (((n₂ + k₁) * k₂).negOnePow : ℤ) c]) } : F₂ n₂ →ₗ[R] F (n₁ + n₂))
  let f : (⨁ k, F₁ k) ⊗[R] (⨁ k, F₂ k) →ₗ[R] (⨁ k, F k) :=
    TensorProduct.lift <|
      DirectSum.toModule R ℤ ((⨁ k, F₂ k) →ₗ[R] (⨁ k, F k)) fun n₁ ↦
        { toFun := bil n₁
          map_add' := fun a b ↦ DirectSum.linearMap_ext R fun n₂ ↦ LinearMap.ext fun g₂ ↦ by
            rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.add_apply]
            change bil n₁ (a + b) (DirectSum.lof R ℤ F₂ n₂ g₂) =
              bil n₁ a (DirectSum.lof R ℤ F₂ n₂ g₂) + bil n₁ b (DirectSum.lof R ℤ F₂ n₂ g₂)
            dsimp only [bil]
            rw [DirectSum.toModule_lof R n₂ g₂, DirectSum.toModule_lof R n₂ g₂, DirectSum.toModule_lof R n₂ g₂]
            dsimp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
            rw [← map_add]
            refine congrArg _ (Subtype.ext (TensorProduct.ext' fun x₁ x₂ ↦ ?_))
            induction x₁ using DirectSum.Decomposition.inductionOn X₁.grading with
            | zero => simp | add _ _ h₁ h₂ => simp [TensorProduct.add_tmul, map_add, h₁, h₂]
            | @homogeneous k₁ x₁ =>
            induction x₂ using DirectSum.Decomposition.inductionOn X₂.grading with
            | zero => simp | add _ _ h₁ h₂ => simp [TensorProduct.tmul_add, map_add, h₁, h₂]
            | @homogeneous k₂ x₂ =>
              change (extHomDeg B X₁ X₂ n₁ n₂ (a + b) g₂).val (x₁.1 ⊗ₜ[R] x₂.1) =
                (extHomDeg B X₁ X₂ n₁ n₂ a g₂).val (x₁.1 ⊗ₜ[R] x₂.1) + (extHomDeg B X₁ X₂ n₁ n₂ b g₂).val (x₁.1 ⊗ₜ[R] x₂.1)
              rw [extHomDeg_tmul B X₁ X₂ _ _ x₁.2 x₂.2, extHomDeg_tmul B X₁ X₂ _ _ x₁.2 x₂.2,
                extHomDeg_tmul B X₁ X₂ _ _ x₁.2 x₂.2, Submodule.coe_add, LinearMap.add_apply, pt_add_left, smul_add]
          map_smul' := fun c a ↦ DirectSum.linearMap_ext R fun n₂ ↦ LinearMap.ext fun g₂ ↦ by
            rw [LinearMap.comp_apply, LinearMap.comp_apply, RingHom.id_apply, LinearMap.smul_apply]
            change bil n₁ (c • a) (DirectSum.lof R ℤ F₂ n₂ g₂) = c • bil n₁ a (DirectSum.lof R ℤ F₂ n₂ g₂)
            dsimp only [bil]
            rw [DirectSum.toModule_lof R n₂ g₂, DirectSum.toModule_lof R n₂ g₂]
            dsimp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
            rw [← map_smul]
            refine congrArg _ (Subtype.ext (TensorProduct.ext' fun x₁ x₂ ↦ ?_))
            induction x₁ using DirectSum.Decomposition.inductionOn X₁.grading with
            | zero => simp | add _ _ h₁ h₂ => simp [TensorProduct.add_tmul, map_add, h₁, h₂, smul_add]
            | @homogeneous k₁ x₁ =>
            induction x₂ using DirectSum.Decomposition.inductionOn X₂.grading with
            | zero => simp | add _ _ h₁ h₂ => simp [TensorProduct.tmul_add, map_add, h₁, h₂, smul_add]
            | @homogeneous k₂ x₂ =>
              change (extHomDeg B X₁ X₂ n₁ n₂ (c • a) g₂).val (x₁.1 ⊗ₜ[R] x₂.1) =
                c • (extHomDeg B X₁ X₂ n₁ n₂ a g₂).val (x₁.1 ⊗ₜ[R] x₂.1)
              rw [extHomDeg_tmul B X₁ X₂ _ _ x₁.2 x₂.2, extHomDeg_tmul B X₁ X₂ _ _ x₁.2 x₂.2,
                SetLike.val_smul, LinearMap.smul_apply, pt_smul_left, smul_comm (((n₂ + k₁) * k₂).negOnePow : ℤ) c] }
  have hf_of : ∀ (n₁ n₂ : ℤ) (g₁ : F₁ n₁) (g₂ : F₂ n₂),
      f (DirectSum.of F₁ n₁ g₁ ⊗ₜ[R] DirectSum.of F₂ n₂ g₂) =
        DirectSum.of F (n₁ + n₂) (extHomDeg B X₁ X₂ n₁ n₂ g₁ g₂) := fun n₁ n₂ g₁ g₂ ↦ by
    dsimp only [f]
    rw [TensorProduct.lift.tmul, ← DirectSum.lof_eq_of R, DirectSum.toModule_lof]
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk, bil]
    rw [← DirectSum.lof_eq_of R]
    exact DirectSum.toModule_lof R n₂ g₂
  { toFun := f
    map_smul := fun z r ↦ by rw [ede_smul_ground]; exact f.map_smul (show R from r) z
    map_grading := fun m z hz ↦ by
      refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h₁ h₂ ↦ by
        rw [map_add]; exact (homDGM (E B) _ _).grading _ |>.add_mem h₁ h₂) (fun c _ _ h₁ ↦ by
        rw [map_smul]; exact (homDGM (E B) _ _).grading _ |>.smul_mem c h₁) hz
      rintro _ ⟨n₁, n₂, a₁, a₂, ⟨g₁, rfl⟩, ⟨g₂, rfl⟩, rfl, rfl⟩
      rw [DirectSum.lof_eq_of R (M := F₁), DirectSum.lof_eq_of R (M := F₂)]
      exact (hf_of n₁ n₂ g₁ g₂) ▸ ⟨extHomDeg B X₁ X₂ n₁ n₂ g₁ g₂, by rw [DirectSum.lof_eq_of R]⟩
    map_d := LinearMap.ext fun z ↦ by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add _ _ h₁ h₂ => simp [LinearMap.comp_apply, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
      | tmul a₁ a₂ =>
      induction a₁ using DirectSum.induction_on with
      | zero => simp
      | add _ _ h₁ h₂ => simp [TensorProduct.add_tmul, LinearMap.comp_apply, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
      | of n₁ g₁ =>
      induction a₂ using DirectSum.induction_on with
      | zero => simp
      | add _ _ h₁ h₂ => simp [TensorProduct.tmul_add, LinearMap.comp_apply, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
      | of n₂ g₂ =>
      change f (dgExtDifferential (homDGM B X₂ (regularModule B))
          (homDGM (oppAlgebra B) X₁ (regularModule (oppAlgebra B)))
          ((DirectSum.of F₁ n₁ g₁) ⊗ₜ[R] (DirectSum.of F₂ n₂ g₂))) =
        (homDGM (E B) (dgExtModule X₁ X₂) (regEnv B)).d
          (f ((DirectSum.of F₁ n₁ g₁) ⊗ₜ[R] (DirectSum.of F₂ n₂ g₂)))
      have hdd := dgExtDifferential_tmul (homDGM B X₂ (regularModule B))
        (homDGM (oppAlgebra B) X₁ (regularModule (oppAlgebra B))) n₁
        ⟨DirectSum.of F₁ n₁ g₁, groundDGM_of_mem _ _⟩ (DirectSum.of F₂ n₂ g₂)
      have hzs : ∀ (z : ℤ) (w₁ : ⨁ k, F₁ k) (w₂ : ⨁ k, F₂ k), f (z • (w₁ ⊗ₜ[R] w₂)) = z • f (w₁ ⊗ₜ[R] w₂) := fun z w₁ w₂ ↦ by
        rw [show z • (w₁ ⊗ₜ[R] w₂) = (z • w₁) ⊗ₜ[R] w₂ from rfl, ← Int.cast_smul_eq_zsmul R z w₁,
          ← TensorProduct.smul_tmul', f.map_smul, Int.cast_smul_eq_zsmul R z (f (w₁ ⊗ₜ[R] w₂))]
      rw [hdd, map_add, hzs, groundDGM_of_d, groundDGM_of_d, hf_of (n₁ + 1) n₂, hf_of n₁ (n₂ + 1),
        hf_of n₁ n₂, groundDGM_of_d]
      have hof : ∀ {p q : ℤ} (h : p = q) (u : F p) (v : F q),
          u.val = v.val → DirectSum.of F p u = DirectSum.of F q v := by
        rintro p _ rfl u v h; exact congrArg _ (Subtype.ext h)
      rw [hof (show n₁ + 1 + n₂ = n₁ + n₂ + 1 by ring) _ (homogeneousMapCongr (by ring) _) rfl,
        hof (show n₁ + (n₂ + 1) = n₁ + n₂ + 1 by ring) _ (homogeneousMapCongr (by ring) _) rfl,
        ← map_zsmul (DirectSum.of F (n₁ + n₂ + 1)), ← map_add]
      refine congrArg (DirectSum.of F (n₁ + n₂ + 1)) (Subtype.ext (TensorProduct.ext' fun x₁ x₂ ↦ ?_))
      induction x₁ using DirectSum.Decomposition.inductionOn X₁.grading with
      | zero => rw [TensorProduct.zero_tmul, map_zero, map_zero]
      | add _ _ h₁ h₂ => rw [TensorProduct.add_tmul, map_add, map_add, h₁, h₂]
      | @homogeneous k₁ x₁ =>
      induction x₂ using DirectSum.Decomposition.inductionOn X₂.grading with
      | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero]
      | add _ _ h₁ h₂ => rw [TensorProduct.tmul_add, map_add, map_add, h₁, h₂]
      | @homogeneous k₂ x₂ =>
      change (extHomDeg B X₁ X₂ (n₁ + 1) n₂ (homogeneousMapDifferential B g₁) g₂).val (x₁.1 ⊗ₜ[R] x₂.1) +
          (n₁.negOnePow : ℤ) • (extHomDeg B X₁ X₂ n₁ (n₂ + 1) g₁ (homogeneousMapDifferential (oppAlgebra B) g₂)).val (x₁.1 ⊗ₜ[R] x₂.1) =
        (regEnv B).d ((extHomDeg B X₁ X₂ n₁ n₂ g₁ g₂).val (x₁.1 ⊗ₜ[R] x₂.1)) -
          DifferentialGraded.gradedSign R (n₁ + n₂) •
            (extHomDeg B X₁ X₂ n₁ n₂ g₁ g₂).val (dgExtDifferential X₁ X₂ (x₁.1 ⊗ₜ[R] x₂.1))
      rw [dgExtDifferential_tmul X₁ X₂ k₁ x₁ x₂.1, map_add, map_zsmul,
        extHomDeg_tmul B X₁ X₂ _ _ x₁.2 x₂.2, extHomDeg_tmul B X₁ X₂ _ _ x₁.2 x₂.2,
        extHomDeg_tmul B X₁ X₂ _ _ x₁.2 x₂.2,
        extHomDeg_tmul B X₁ X₂ _ _ (X₁.d_mem k₁ x₁.1 x₁.2) x₂.2,
        extHomDeg_tmul B X₁ X₂ _ _ x₁.2 (X₂.d_mem k₂ x₂.1 x₂.2),
        map_zsmul, show (regEnv B).d (pt B (g₁.val x₂.1) ((opposite R B).equiv (g₂.val x₁.1))) = _ from
          ede_pt_d B (g₁.property.1 k₂ x₂.1 x₂.2) _,
        ede_gradedSign_smul]
      change (((n₂ + k₁) * k₂).negOnePow : ℤ) • pt B
            (B.d (g₁.val x₂.1) - DifferentialGraded.gradedSign R n₁ • g₁.val (X₂.d x₂.1))
            ((opposite R B).equiv (g₂.val x₁.1)) +
          (n₁.negOnePow : ℤ) • (((n₂ + 1 + k₁) * k₂).negOnePow : ℤ) • pt B (g₁.val x₂.1)
            ((opposite R B).equiv ((oppAlgebra B).d (g₂.val x₁.1) -
              DifferentialGraded.gradedSign R n₂ • g₂.val (X₁.d x₁.1))) = _
      rw [ede_gradedSign_smul, ede_gradedSign_smul, map_sub, map_zsmul, (opposite R B).map_d,
        pt_sub_left, pt_sub_right, pt_zsmul_left, pt_zsmul_right,
        smul_sub, smul_sub, smul_sub, smul_add, smul_add,
        smul_smul, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul,
        ede_negOnePow_mul, ede_negOnePow_mul, ede_negOnePow_mul, ede_negOnePow_mul]
      simp only [ede_negOnePow_mul]
      rw [show ((n₁ + (n₂ + 1 + k₁) * k₂).negOnePow : ℤ) = (((n₂ + k₁) * k₂ + (k₂ + n₁)).negOnePow : ℤ) from
            ede_negOnePow_eq ⟨0, by ring⟩,
          show ((n₁ + (n₂ + 1 + k₁) * k₂ + n₂).negOnePow : ℤ) = ((n₁ + n₂ + (n₂ + (k₁ + 1)) * k₂).negOnePow : ℤ) from
            ede_negOnePow_eq ⟨0, by ring⟩,
          show (((n₂ + k₁) * k₂ + n₁).negOnePow : ℤ) = ((n₁ + n₂ + (k₁ + (n₂ + k₁) * (k₂ + 1))).negOnePow : ℤ) from
            ede_negOnePow_eq ⟨-(n₂ + k₁), by ring⟩]
      abel }

lemma extHom_of_tmul (B : DifferentialGradedAlgebra.{0, 0} R)
    (X₁ : DifferentialGradedModule.{0, 0, 0} (oppAlgebra B))
    (X₂ : DifferentialGradedModule.{0, 0, 0} B)
    (n₁ n₂ : ℤ)
    (g₁ : HomogeneousMap B X₂ (regularModule B) n₁)
    (g₂ : HomogeneousMap (oppAlgebra B) X₁ (regularModule (oppAlgebra B)) n₂) :
    (extHom B X₁ X₂).toFun
      (DirectSum.of (fun k ↦ ↥(HomogeneousMap B X₂ (regularModule B) k)) n₁ g₁ ⊗ₜ[R]
       DirectSum.of (fun k ↦ ↥(HomogeneousMap (oppAlgebra B) X₁ (regularModule (oppAlgebra B)) k)) n₂ g₂) =
      DirectSum.of (fun k ↦ ↥(HomogeneousMap (E B) (dgExtModule X₁ X₂) (regEnv B) k)) (n₁ + n₂)
        (extHomDeg B X₁ X₂ n₁ n₂ g₁ g₂) := by
  let F₁ := fun k ↦ ↥(HomogeneousMap B X₂ (regularModule B) k)
  let F₂ := fun k ↦ ↥(HomogeneousMap (oppAlgebra B) X₁ (regularModule (oppAlgebra B)) k)
  unfold extHom; dsimp only
  erw [TensorProduct.lift.tmul]
  rw [← DirectSum.lof_eq_of R (M := F₁), DirectSum.toModule_lof (M := F₁) R n₁ g₁]
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [← DirectSum.lof_eq_of R (M := F₂)]
  exact DirectSum.toModule_lof (M := F₂) R n₂ g₂

lemma extHom_natural (B : DifferentialGradedAlgebra.{0, 0} R)
    {X₁ Y₁ : DifferentialGradedModule.{0, 0, 0} (oppAlgebra B)}
    {X₂ Y₂ : DifferentialGradedModule.{0, 0, 0} B}
    (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) :
    extHom B Y₁ Y₂ ≫ homDGMPrecomp (dgExtMap f₁ f₂) =
      extGroundMap (homDGMPrecomp f₂) (homDGMPrecomp f₁) ≫ extHom B X₁ X₂ := by
  refine DifferentialGradedModule.Hom.ext (TensorProduct.ext' fun a₁ a₂ ↦ ?_)
  induction a₁ using DirectSum.induction_on with
  | zero => simp | add _ _ h₁ h₂ => simp [TensorProduct.add_tmul, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
  | of n₁ g₁ =>
  induction a₂ using DirectSum.induction_on with
  | zero => simp | add _ _ h₁ h₂ => simp [TensorProduct.tmul_add, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
  | of n₂ g₂ =>
  change (homDGMPrecomp (dgExtMap f₁ f₂)).toFun ((extHom B Y₁ Y₂).toFun
      (DirectSum.of (fun k ↦ ↥(HomogeneousMap B Y₂ (regularModule B) k)) n₁ g₁ ⊗ₜ[R]
       DirectSum.of (fun k ↦ ↥(HomogeneousMap (oppAlgebra B) Y₁ (regularModule (oppAlgebra B)) k)) n₂ g₂)) =
    (extHom B X₁ X₂).toFun ((extGroundMap (homDGMPrecomp f₂) (homDGMPrecomp f₁)).toFun
      (DirectSum.of (fun k ↦ ↥(HomogeneousMap B Y₂ (regularModule B) k)) n₁ g₁ ⊗ₜ[R]
       DirectSum.of (fun k ↦ ↥(HomogeneousMap (oppAlgebra B) Y₁ (regularModule (oppAlgebra B)) k)) n₂ g₂))
  rw [extHom_of_tmul, homDGMPrecomp_of, extGroundMap_tmul, homDGMPrecomp_of, homDGMPrecomp_of,
    extHom_of_tmul]
  refine congrArg (DirectSum.of _ (n₁ + n₂)) (Subtype.ext (TensorProduct.ext' fun x₁ x₂ ↦ ?_))
  induction x₁ using DirectSum.Decomposition.inductionOn X₁.grading with
  | zero => rw [TensorProduct.zero_tmul, map_zero, map_zero] | add _ _ h₁ h₂ => simp [TensorProduct.add_tmul, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
  | @homogeneous k₁ x₁ =>
  induction x₂ using DirectSum.Decomposition.inductionOn X₂.grading with
  | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero] | add _ _ h₁ h₂ => simp [TensorProduct.tmul_add, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
  | @homogeneous k₂ x₂ =>
  change (extHomDeg B Y₁ Y₂ n₁ n₂ g₁ g₂).val (f₁.toFun x₁.1 ⊗ₜ[R] f₂.toFun x₂.1) =
    (extHomDeg B X₁ X₂ n₁ n₂ _ _).val (x₁.1 ⊗ₜ[R] x₂.1)
  rw [extHomDeg_tmul B Y₁ Y₂ g₁ g₂ (f₁.map_grading k₁ x₁.1 x₁.2) (f₂.map_grading k₂ x₂.1 x₂.2),
    extHomDeg_tmul B X₁ X₂ _ _ x₁.2 x₂.2]
  rfl

/-- Strict factorization of `singleEvalToHom data` (conjugated by `twistBimRegIso data`)
through `extGroundMap (alpha0 data) (beta0 data) ≫ extHom B M₁ M₂`. -/
theorem extHom_comp_alpha0_beta0 (data : TwistCol.Data U α) :
    (restrictScalarsFunctor (baseHom (E (TwistEnd.dga data)))).map (twistBimRegIso data).hom ≫
        singleEvalToHom data ≫ homDGMPrecomp (twistBimRegIso data).hom =
      (dgExtRestrictBaseIso (colOppMod data) (rowMod data)).hom ≫
        extGroundMap (alpha0 data) (beta0 data) ≫
        extHom (TwistEnd.dga data) (colOppMod data) (rowMod data) := by
  let B := TwistEnd.dga data
  let idU := DifferentialGradedAlgebra.idHom U
  let T1 := unitTwistData U
  refine DifferentialGradedModule.Hom.ext (TensorProduct.ext' fun v₁ v₂ ↦ ?_)
  induction v₁ using DirectSum.Decomposition.inductionOn (colOppMod data).grading with
  | zero => simp | add _ _ h₁ h₂ => simp [TensorProduct.add_tmul, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
  | @homogeneous P1p v₁ =>
  induction v₂ using DirectSum.Decomposition.inductionOn (rowMod data).grading with
  | zero => simp | add _ _ h₁ h₂ => simp [TensorProduct.tmul_add, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
  | @homogeneous P2p v₂ =>
  change (homDGMPrecomp (twistBimRegIso data).hom).toFun
      ((homDGMPrecomp (twistBimDGMMap data (unitRegToPrimalIso U).hom)).toFun
        ((evalDualToHom data idU T1).toFun
          ((twistBimDGMMap data (unitRegToDualIso U).hom).toFun
            ((twistBimRegIso data).hom.toFun (v₁.1 ⊗ₜ[R] v₂.1))))) =
    (extHom B (colOppMod data) (rowMod data)).toFun
      ((extGroundMap (alpha0 data) (beta0 data)).toFun (v₁.1 ⊗ₜ[R] v₂.1))
  rw [twistBimRegIso_tmul data v₁.2 v₂.2, twistBimDGMMap_of, evalDualToHom_of,
    homDGMPrecomp_of, homDGMPrecomp_of, extGroundMap_tmul, alpha0_of_mem data v₁.2,
    beta0_of_mem data v₂.2, extHom_of_tmul]
  refine congrArg (DirectSum.of _ (P1p + P2p)) (Subtype.ext (TensorProduct.ext' fun u₁ u₂ ↦ ?_))
  induction u₁ using DirectSum.Decomposition.inductionOn (colOppMod data).grading with
  | zero => rw [TensorProduct.zero_tmul, map_zero, map_zero] | add _ _ h₁ h₂ => simp [TensorProduct.add_tmul, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
  | @homogeneous P1 u₁ =>
  induction u₂ using DirectSum.Decomposition.inductionOn (rowMod data).grading with
  | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero] | add _ _ h₁ h₂ => simp [TensorProduct.tmul_add, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
  | @homogeneous P2 u₂ =>
  change (evalDualToHomDeg data idU T1 (P1p + P2p) _).val
      ((twistBimDGMMap data (unitRegToPrimalIso U).hom).toFun ((twistBimRegIso data).hom.toFun (u₁.1 ⊗ₜ[R] u₂.1))) =
    (extHomDeg B (colOppMod data) (rowMod data) P1p P2p (alpha0Deg data P1p v₁) (beta0Deg data P2p v₂)).val (u₁.1 ⊗ₜ[R] u₂.1)
  rw [twistBimRegIso_tmul data u₁.2 u₂.2, twistBimDGMMap_of, evalDualToHomDeg_apply,
    extHomDeg_tmul B _ _ _ _ u₁.2 u₂.2, beta0Deg_apply data u₁.2 v₂, map_zsmul, equiv_lo,
    pt_zsmul_right, smul_smul, ede_negOnePow_mul]
  have houter : ∀ (x : (TwistCol.module data).M) (y : rowSub data),
      (outerMat data x y : B.A) = ∑ i : α, ∑ j : α, (TwistEnd.single data i j (TwistCol.ent data x i * rowEnt data y j) : B.A) := fun x y ↦
    te_expand data (outerMat data x y)
  let v1T : (TwistCol.module data).M := v₁.1
  let u1T : (TwistCol.module data).M := u₁.1
  let u2S : rowSub data := u₂.1
  let v2S : rowSub data := v₂.1
  change (((P1p + P2p) * (P1 + P2)).negOnePow : ℤ) •
      evalDualMat data idU T1 (P1 + P2) (P1p + P2p) _ _ =
    (((P2p + P1) * P2 + P1 * P2p).negOnePow : ℤ) • pt B (outerMat data v1T u2S) (outerMat data u1T v2S)
  let sL : α → α → B.A := fun i j ↦ TwistEnd.single data i j (TwistCol.ent data v1T i * rowEnt data u2S j)
  let sR : α → α → B.A := fun i j ↦ TwistEnd.single data i j (TwistCol.ent data u1T i * rowEnt data v2S j)
  rw [show (outerMat data v1T u2S : B.A) = ∑ c : α, ∑ b : α, sL c b from houter v1T u2S,
      show (outerMat data u1T v2S : B.A) = ∑ a : α, ∑ d : α, sR a d from houter u1T v2S,
      pt_sum_left, Finset.smul_sum]
  simp_rw [pt_sum_left, pt_sum_right, Finset.smul_sum]
  unfold evalDualMat
  simp_rw [Finset.smul_sum, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
  rw [Finset.sum_comm (f := fun a b ↦ ∑ c, ∑ d, _),
    show (∑ c : α, ∑ b : α, ∑ a : α, ∑ d : α, (((P2p + P1) * P2 + P1 * P2p).negOnePow : ℤ) •
        pt B (TwistEnd.single data c b (TwistCol.ent data v₁.1 c * rowEnt data u₂.1 b))
          (TwistEnd.single data a d (TwistCol.ent data u₁.1 a * rowEnt data v₂.1 d))) =
      ∑ b : α, ∑ a : α, ∑ c : α, ∑ d : α, (((P2p + P1) * P2 + P1 * P2p).negOnePow : ℤ) •
        pt B (TwistEnd.single data c b (TwistCol.ent data v₁.1 c * rowEnt data u₂.1 b))
          (TwistEnd.single data a d (TwistCol.ent data u₁.1 a * rowEnt data v₂.1 d)) from by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦
    Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
  change (((P1p + P2p) * (P1 + P2)).negOnePow : ℤ) •
      evalDualPairE data (P1 + P2) 0 a b c d
        (pt U (TwistCol.ent data u₁.1 a) (rowEnt data u₂.1 b))
        (pt U (TwistCol.ent data v₁.1 c) (rowEnt data v₂.1 d)) = _
  dsimp only [TwistCol.ent]
  rw [evalDualPairE_pt_mem data (P1 + P2) 0 a b c d (u₁.2 a) (v₁.2 c) (rowEnt data u₂.1 b) (rowEnt data v₂.1 d),
    smul_smul, ede_negOnePow_mul]
  refine congrArg (· • _) (ede_negOnePow_eq ?_)
  obtain ⟨t, ht⟩ := Int.even_mul_succ_self P1
  exact ⟨P1p * P1 + P1p * P2 + t, by linear_combination ht⟩

end AlphaBetaExt

/-! ## Section 4: Opposite duality `twistColDataOpp`, `rowModToOppIso`, `twistEndOppIso` -/

section OppDual

variable {U : DifferentialGradedAlgebra.{0, 0} R} {α : Type} [Fintype α] [DecidableEq α]

/-- Opposite twisted complex `twistColDataOpp data : TwistCol.Data (oppAlgebra U) α`. -/
def twistColDataOpp (data : TwistCol.Data U α) : TwistCol.Data (oppAlgebra U) α where
  deg i := -data.deg i
  f i := lo U (data.f i)
  f_mem i := lo_mem U (data.f_mem i)
  f_idem i := by
    rw [lo_mul U (data.f_mem i) (data.f_mem i), mul_zero, Int.negOnePow_zero, one_smul, data.f_idem]
  f_d i := by rw [lo_d U, data.f_d i, map_zero]
  δ i j := (((data.deg j + data.deg i * data.deg j + 1) : ℤ).negOnePow : ℤ) • lo U (data.δ j i)
  δ_mem i j := zsmul_mem (by
    have hm := lo_mem U (data.δ_mem j i)
    rwa [show data.deg i - data.deg j + 1 = -data.deg j - -data.deg i + 1 from by ring] at hm) _
  δ_left i j := by
    rw [mul_smul_comm, lo_mul U (data.f_mem i) (data.δ_mem j i), zero_mul, Int.negOnePow_zero,
      one_smul, data.δ_right]
  δ_right i j := by
    rw [smul_mul_assoc, lo_mul U (data.δ_mem j i) (data.f_mem j), mul_zero, Int.negOnePow_zero,
      one_smul, data.δ_left]
  mc i k := by
    rw [map_zsmul, lo_d U, smul_smul]
    have hsum : ∑ j : α,
        ((((data.deg j + data.deg i * data.deg j + 1) : ℤ).negOnePow : ℤ) • lo U (data.δ j i)) *
        ((((data.deg k + data.deg j * data.deg k + 1) : ℤ).negOnePow : ℤ) • lo U (data.δ k j)) =
        (((data.deg i * data.deg k + data.deg i + 1) : ℤ).negOnePow : ℤ) •
          lo U (∑ j : α, data.δ k j * data.δ j i) := by
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, lo_mul U (data.δ_mem j i) (data.δ_mem k j),
        Units.smul_def, smul_smul, ede_negOnePow_mul, ede_negOnePow_mul]
      refine congrArg (· • _) (ede_negOnePow_eq ?_)
      obtain ⟨t, ht⟩ := Int.even_mul_succ_self (data.deg j)
      exact ⟨data.deg i * data.deg j + data.deg j * data.deg k - data.deg i * data.deg k + 1 + data.deg j - t, by
        have ht' : data.deg j * data.deg j + data.deg j = t + t := by linear_combination ht
        change _ - _ = _; linear_combination -ht'⟩
    rw [hsum, ede_negOnePow_mul,
      show (((-data.deg i + (data.deg k + data.deg i * data.deg k + 1)) : ℤ).negOnePow : ℤ) =
        (((data.deg i * data.deg k + data.deg i + 1) : ℤ).negOnePow : ℤ) * ((data.deg k).negOnePow : ℤ) from by
          rw [ede_negOnePow_mul]; exact ede_negOnePow_eq ⟨-data.deg i, by ring⟩,
      mul_smul, ← map_zsmul (lo U) ((data.deg k).negOnePow : ℤ),
      ← smul_add (((data.deg i * data.deg k + data.deg i + 1) : ℤ).negOnePow : ℤ),
      ← map_add (lo U)]
    rw [data.mc k i, map_zero, smul_zero]

/-- Reversed strict weight for `twistColDataOpp data`. -/
lemma twistColDataOpp_weight (data : TwistCol.Data U α) (w : α → ℕ)
    (hw : ∀ j i, data.δ j i ≠ 0 → w j < w i) (i j : α)
    (h : (twistColDataOpp data).δ i j ≠ 0) :
    Finset.univ.sup w - w i < Finset.univ.sup w - w j := by
  have hδ : data.δ j i ≠ 0 := fun h0 ↦ h (by
    change (((_ : ℤ).negOnePow : ℤ)) • lo U (data.δ j i) = 0; rw [h0, map_zero, smul_zero])
  have hlt := hw j i hδ
  have hi := Finset.le_sup (f := w) (Finset.mem_univ i)
  omega

/-- Single-entry sign `s(i, j, r)` for `twistEndOppIso`. -/
def teOppSign (data : TwistCol.Data U α) (i j : α) (q : ℤ) : ℤ :=
  (data.deg j + data.deg i * data.deg j + q * (data.deg i + data.deg j)).negOnePow

/-- Degree-`q` forward entry map for `twistEndOppIso`. -/
def teOppFwdEntry (data : TwistCol.Data U α) (i j : α) :
    (oppAlgebra U).A →ₗ[R] (oppAlgebra (TwistEnd.dga data)).A :=
  (DirectSum.toModule R ℤ (oppAlgebra (TwistEnd.dga data)).A fun q ↦
    { toFun := fun r ↦ teOppSign data i j q •
        lo (TwistEnd.dga data) (TwistEnd.single data j i ((opposite R U).equiv r.1))
      map_add' := fun _ _ ↦ by rw [Submodule.coe_add, map_add, te_single_add, map_add, smul_add]
      map_smul' := fun c _ ↦ by
        rw [RingHom.id_apply, SetLike.val_smul, map_smul, te_single_smul, map_smul, smul_comm (teOppSign data i j q) c] }).comp
    (DirectSum.decomposeLinearEquiv (oppAlgebra U).grading).toLinearMap

private lemma teOppFwdEntry_of_mem (data : TwistCol.Data U α) (i j : α) {q : ℤ} {u : U.A}
    (hu : u ∈ U.grading q) :
    teOppFwdEntry data i j (lo U u) =
      teOppSign data i j q • lo (TwistEnd.dga data) (TwistEnd.single data j i u) := by
  unfold teOppFwdEntry
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, DirectSum.decomposeLinearEquiv_apply,
    DirectSum.decompose_of_mem (oppAlgebra U).grading (lo_mem U hu), ← DirectSum.lof_eq_of R,
    DirectSum.toModule_lof]
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [equiv_lo]

/-- Strict DG algebra homomorphism `TwistEnd.dga (twistColDataOpp data) ⟶ oppAlgebra (TwistEnd.dga data)`. -/
def twistEndOppHom (data : TwistCol.Data U α) :
    (TwistEnd.dga (twistColDataOpp data)).Hom (oppAlgebra (TwistEnd.dga data)) :=
  let d' := twistColDataOpp data
  let B' := TwistEnd.dga d'
  let B := TwistEnd.dga data
  let f : B'.A →ₗ[R] (oppAlgebra B).A :=
    { toFun := fun M ↦ ∑ i : α, ∑ j : α, teOppFwdEntry data i j (TwistEnd.val d' M i j)
      map_add' := fun _ _ ↦ by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by rw [ede_val_addA, map_add]
      map_smul' := fun c _ ↦ by
        rw [RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by rw [ede_val_smulA, map_smul] }
  have hf_single : ∀ (i j : α) {q : ℤ} {u : U.A}, u ∈ U.grading q →
      f (TwistEnd.single d' i j (lo U u)) = teOppSign data i j q • lo B (TwistEnd.single data j i u) := fun i j {q u} hu ↦ by
    change ∑ a, ∑ b, teOppFwdEntry data a b (TwistEnd.val d' (TwistEnd.single d' i j (lo U u)) a b) = _
    simp_rw [ede_val_single]
    rw [Finset.sum_eq_single i (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by rw [if_neg fun h ↦ ha h.1, map_zero]) (by simp),
      Finset.sum_eq_single j (fun b _ hb ↦ by rw [if_neg fun h ↦ hb h.2, map_zero]) (by simp),
      if_pos ⟨rfl, rfl⟩]
    change teOppFwdEntry data i j (lo U (data.f i) * lo U u * lo U (data.f j)) = _
    rw [lo_mul U (data.f_mem i) hu, zero_mul, Int.negOnePow_zero, one_smul,
      lo_mul U (by have := SetLike.mul_mem_graded hu (data.f_mem i); rwa [add_zero] at this) (data.f_mem j),
      mul_zero, Int.negOnePow_zero, one_smul,
      teOppFwdEntry_of_mem data i j (by
        have := SetLike.mul_mem_graded (data.f_mem j) (SetLike.mul_mem_graded hu (data.f_mem i))
        simpa using this),
      show TwistEnd.single data j i (data.f j * (u * data.f i)) = TwistEnd.single data j i u from
        TwistEnd.ext data fun a b ↦ by
          simp only [ede_val_single]; split_ifs with h
          · rcases h with ⟨rfl, rfl⟩; rw [← mul_assoc, ← mul_assoc, data.f_idem, mul_assoc, mul_assoc, data.f_idem, ← mul_assoc]
          · rfl]
  have hM_expand : ∀ {m : ℤ} {M : B'.A}, M ∈ B'.grading m →
      f M = ∑ i : α, ∑ j : α, f (TwistEnd.single d' i j (TwistEnd.val d' M i j)) := fun {m M} _ ↦ by
    conv_lhs => rw [te_expand d' M]
    simp_rw [map_sum]
  { toAlgebraHom :=
      { toFun := f
        map_one' := by
          change ∑ i, ∑ j, teOppFwdEntry data i j (Matrix.diagonal d'.f i j) = 1
          rw [← lo_one B]
          have h1 : (1 : B.A) = ∑ i : α, TwistEnd.single data i i (data.f i) :=
            TwistEnd.ext data fun a b ↦ by
              simp_rw [ede_val_sum, ede_val_single]
              change Matrix.diagonal data.f a b = _
              by_cases h : a = b
              · subst h; rw [Matrix.diagonal_apply_eq, Finset.sum_eq_single a
                  (fun i _ hi ↦ if_neg fun h' ↦ hi h'.1.symm) (by simp), if_pos ⟨rfl, rfl⟩,
                  data.f_idem, data.f_idem]
              · rw [Matrix.diagonal_apply_ne _ h, Finset.sum_eq_zero fun i _ ↦ if_neg fun h' ↦ h (h'.1.trans h'.2.symm)]
          rw [h1, map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_eq_single i (fun j _ hj ↦ by rw [Matrix.diagonal_apply_ne _ hj.symm, map_zero]) (by simp),
            Matrix.diagonal_apply_eq]
          change teOppFwdEntry data i i (lo U (data.f i)) = _
          rw [teOppFwdEntry_of_mem data i i (data.f_mem i), teOppSign]
          obtain ⟨t, ht⟩ := Int.even_mul_succ_self (data.deg i)
          rw [show ((data.deg i + data.deg i * data.deg i + 0 * (data.deg i + data.deg i)).negOnePow : ℤ) = 1 from by
            rw [ede_negOnePow_eq (b := 0) ⟨t, by linear_combination ht⟩]; rfl, one_zsmul]
        map_mul' := fun M N ↦ by
          have hexp : ∀ X : B'.A, X = ∑ i : α, ∑ j : α, TwistEnd.single d' i j (TwistEnd.val d' X i j) := fun X ↦
            TwistEnd.ext d' fun a b ↦ by
              simp_rw [ede_val_sum, ede_val_single]
              rw [Finset.sum_eq_single a (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ if_neg fun h ↦ hi h.1.symm) (by simp),
                Finset.sum_eq_single b (fun j _ hj ↦ if_neg fun h ↦ hj h.2.symm) (by simp),
                if_pos ⟨rfl, rfl⟩, ede_val_left, ede_val_right]
          rw [show M * N = ∑ i : α, ∑ j : α, ∑ k : α, ∑ l : α,
                (TwistEnd.single d' i j (TwistEnd.val d' M i j) : B'.A) * TwistEnd.single d' k l (TwistEnd.val d' N k l) from by
              conv_lhs => rw [te_expand d' M, te_expand d' N]
              simp_rw [Finset.sum_mul, Finset.mul_sum],
            show f M * f N = ∑ i : α, ∑ j : α, ∑ k : α, ∑ l : α,
                f (TwistEnd.single d' i j (TwistEnd.val d' M i j)) * f (TwistEnd.single d' k l (TwistEnd.val d' N k l)) from by
              conv_lhs => rw [te_expand d' M, te_expand d' N]
              simp_rw [map_sum, Finset.sum_mul, Finset.mul_sum],
            map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [map_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
          set u0 := (opposite R U).equiv (TwistEnd.val d' M i j)
          set v0 := (opposite R U).equiv (TwistEnd.val d' N k l)
          rw [← (opposite R U).equiv.symm_apply_apply (TwistEnd.val d' M i j),
              ← (opposite R U).equiv.symm_apply_apply (TwistEnd.val d' N k l)]
          change f (TwistEnd.single d' i j (lo U u0) * TwistEnd.single d' k l (lo U v0)) =
            f (TwistEnd.single d' i j (lo U u0)) * f (TwistEnd.single d' k l (lo U v0))
          induction u0 using DirectSum.Decomposition.inductionOn U.grading with
          | zero => rw [map_zero, te_single_zero, zero_mul, map_zero, zero_mul]
          | add _ _ h₁ h₂ => rw [map_add, te_single_add, add_mul, map_add, map_add, add_mul, h₁, h₂]
          | @homogeneous q₁ u =>
          induction v0 using DirectSum.Decomposition.inductionOn U.grading with
          | zero => rw [map_zero, te_single_zero, mul_zero, map_zero, mul_zero]
          | add _ _ h₁ h₂ => rw [map_add, te_single_add, mul_add, map_add, map_add, mul_add, h₁, h₂]
          | @homogeneous q₂ v =>
          rw [hf_single i j u.2, hf_single k l v.2, smul_mul_assoc, mul_smul_comm, smul_smul,
            lo_mul B (TwistEnd.single_mem data j i u.2) (TwistEnd.single_mem data l k v.2),
            Units.smul_def, smul_smul]
          by_cases hjk : j = k
          · subst hjk
            have hm1 : TwistEnd.single d' i j (lo U u.1) * TwistEnd.single d' j l (lo U v.1) =
                ((q₁ * q₂).negOnePow : ℤ) • TwistEnd.single d' i l (lo U (v.1 * data.f j * u.1)) :=
              TwistEnd.ext d' fun a b ↦ by
                simp only [ede_val_mul, ede_val_single, ede_val_zsmul]
                rw [Finset.sum_eq_single j (fun r _ hr ↦ by rw [if_neg fun h ↦ hr h.2, zero_mul]) (by simp)]
                by_cases hai : a = i
                · subst a
                  by_cases hbl : b = l
                  · subst b
                    simp only [and_self, ↓reduceIte]
                    change (lo U (data.f i) * lo U u.1 * lo U (data.f j)) * (lo U (data.f j) * lo U v.1 * lo U (data.f l)) =
                      ((q₁ * q₂).negOnePow : ℤ) • (lo U (data.f i) * lo U (v.1 * data.f j * u.1) * lo U (data.f l))
                    rw [lo_mul U (data.f_mem i) u.2, zero_mul, Int.negOnePow_zero, one_smul,
                      lo_mul U (by simpa using SetLike.mul_mem_graded u.2 (data.f_mem i)) (data.f_mem j), mul_zero, Int.negOnePow_zero, one_smul,
                      lo_mul U (data.f_mem j) v.2, zero_mul, Int.negOnePow_zero, one_smul,
                      lo_mul U (by simpa using SetLike.mul_mem_graded v.2 (data.f_mem j)) (data.f_mem l), mul_zero, Int.negOnePow_zero, one_smul,
                      lo_mul U (by simpa using SetLike.mul_mem_graded (data.f_mem j) (SetLike.mul_mem_graded u.2 (data.f_mem i)))
                        (by simpa using SetLike.mul_mem_graded (data.f_mem l) (SetLike.mul_mem_graded v.2 (data.f_mem j))),
                      Units.smul_def,
                      lo_mul U (data.f_mem i) (SetLike.mul_mem_graded (by simpa using SetLike.mul_mem_graded v.2 (data.f_mem j)) u.2),
                      zero_mul, Int.negOnePow_zero, one_smul,
                      lo_mul U (by simpa using SetLike.mul_mem_graded (SetLike.mul_mem_graded (by simpa using SetLike.mul_mem_graded v.2 (data.f_mem j)) u.2) (data.f_mem i)) (data.f_mem l),
                      mul_zero, Int.negOnePow_zero, one_smul]
                    simp only [mul_assoc, ← mul_assoc (data.f j) (data.f j), data.f_idem]
                  · simp only [hbl, and_false, ↓reduceIte, mul_zero, smul_zero]
                · simp only [hai, false_and, ↓reduceIte, zero_mul, smul_zero]
            have hm2 : TwistEnd.single data l j v.1 * TwistEnd.single data j i u.1 =
                TwistEnd.single data l i (v.1 * data.f j * u.1) :=
              TwistEnd.ext data fun a b ↦ by
                simp only [ede_val_mul, ede_val_single]
                rw [Finset.sum_eq_single j (fun r _ hr ↦ by rw [if_neg fun h ↦ hr h.2, zero_mul]) (by simp)]
                by_cases hal : a = l
                · subst a
                  by_cases hbi : b = i
                  · subst b; simp only [and_self, ↓reduceIte, mul_assoc, ← mul_assoc (data.f j) (data.f j), data.f_idem]
                  · simp only [hbi, and_false, ↓reduceIte, mul_zero]
                · simp only [hal, false_and, ↓reduceIte, zero_mul]
            rw [hm1, hm2, map_zsmul, hf_single i l (SetLike.mul_mem_graded (by simpa using SetLike.mul_mem_graded v.2 (data.f_mem j)) u.2),
              smul_smul, teOppSign, teOppSign, teOppSign]
            simp only [ede_negOnePow_mul]
            refine congrArg (· • _) (ede_negOnePow_eq ?_)
            obtain ⟨tj, htj⟩ := Int.even_mul_succ_self (data.deg j)
            exact ⟨-tj - data.deg i * data.deg j + data.deg i * data.deg l + data.deg i * q₂ +
                data.deg j * data.deg j - data.deg j * data.deg l - data.deg j * q₂, by
              have htj' : data.deg j * data.deg j + data.deg j = tj + tj := by linear_combination htj
              linear_combination -htj'⟩
          · have hm1 : TwistEnd.single d' i j (lo U u.1) * TwistEnd.single d' k l (lo U v.1) = 0 :=
              TwistEnd.ext d' fun a b ↦ by
                simp only [ede_val_mul, ede_val_single, ede_val_zero]
                exact Finset.sum_eq_zero fun r _ ↦ by
                  by_cases h1 : a = i ∧ r = j
                  · rw [if_pos h1, if_neg fun h2 ↦ hjk (h1.2.symm.trans h2.1), mul_zero]
                  · rw [if_neg h1, zero_mul]
            have hm2 : TwistEnd.single data l k v.1 * TwistEnd.single data j i u.1 = 0 :=
              TwistEnd.ext data fun a b ↦ by
                simp only [ede_val_mul, ede_val_single, ede_val_zero]
                exact Finset.sum_eq_zero fun r _ ↦ by
                  by_cases h1 : a = l ∧ r = k
                  · rw [if_pos h1, if_neg fun h2 ↦ hjk (h2.1.symm.trans h1.2), mul_zero]
                  · rw [if_neg h1, zero_mul]
            rw [hm1, hm2, map_zero, map_zero, smul_zero]
        map_zero' := map_zero f
        map_add' := map_add f
        commutes' := fun r ↦ by
          change f (algebraMap R B'.A r) = algebraMap R (oppAlgebra B).A r
          rw [Algebra.algebraMap_eq_smul_one, map_smul, Algebra.algebraMap_eq_smul_one]
          congr 1
          change ∑ i, ∑ j, teOppFwdEntry data i j (Matrix.diagonal d'.f i j) = 1
          rw [← lo_one B]
          have h1 : (1 : B.A) = ∑ i : α, TwistEnd.single data i i (data.f i) :=
            TwistEnd.ext data fun a b ↦ by
              simp_rw [ede_val_sum, ede_val_single]
              change Matrix.diagonal data.f a b = _
              by_cases h : a = b
              · subst h; rw [Matrix.diagonal_apply_eq, Finset.sum_eq_single a
                  (fun i _ hi ↦ if_neg fun h' ↦ hi h'.1.symm) (by simp), if_pos ⟨rfl, rfl⟩,
                  data.f_idem, data.f_idem]
              · rw [Matrix.diagonal_apply_ne _ h, Finset.sum_eq_zero fun i _ ↦ if_neg fun h' ↦ h (h'.1.trans h'.2.symm)]
          rw [h1, map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_eq_single i (fun j _ hj ↦ by rw [Matrix.diagonal_apply_ne _ hj.symm, map_zero]) (by simp),
            Matrix.diagonal_apply_eq]
          change teOppFwdEntry data i i (lo U (data.f i)) = _
          rw [teOppFwdEntry_of_mem data i i (data.f_mem i), teOppSign]
          obtain ⟨t, ht⟩ := Int.even_mul_succ_self (data.deg i)
          rw [show ((data.deg i + data.deg i * data.deg i + 0 * (data.deg i + data.deg i)).negOnePow : ℤ) = 1 from by
            rw [ede_negOnePow_eq (b := 0) ⟨t, by linear_combination ht⟩]; rfl, one_zsmul] }
    map_grading := fun m M hM ↦ Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ by
      set u := (opposite R U).equiv (TwistEnd.val d' M i j)
      have hu : u ∈ U.grading (m + data.deg i - data.deg j) := by
        have h := ((opposite R U).mem_grading_iff _ _).mp (hM i j)
        rwa [show m + d'.deg j - d'.deg i = m + data.deg i - data.deg j from by
          change m + -data.deg j - -data.deg i = _; ring] at h
      rw [← (opposite R U).equiv.symm_apply_apply (TwistEnd.val d' M i j)]
      change teOppFwdEntry data i j (lo U u) ∈ (oppAlgebra B).grading m
      rw [teOppFwdEntry_of_mem data i j hu]
      refine zsmul_mem (lo_mem B ?_) _
      have hs := TwistEnd.single_mem data j i hu
      rwa [show m + data.deg i - data.deg j - data.deg i + data.deg j = m from by ring] at hs
    map_d := fun M ↦ by
      change f (B'.d M) = (oppAlgebra B).d (f M)
      have hexp : M = ∑ i : α, ∑ j : α, TwistEnd.single d' i j (TwistEnd.val d' M i j) :=
        TwistEnd.ext d' fun a b ↦ by
          simp_rw [ede_val_sum, ede_val_single]
          rw [Finset.sum_eq_single a (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ if_neg fun h ↦ hi h.1.symm) (by simp),
            Finset.sum_eq_single b (fun j _ hj ↦ if_neg fun h ↦ hj h.2.symm) (by simp),
            if_pos ⟨rfl, rfl⟩, ede_val_left, ede_val_right]
      conv_lhs => rw [hexp]
      conv_rhs => rw [hexp]
      simp_rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      set u0 := (opposite R U).equiv (TwistEnd.val d' M i j)
      rw [← (opposite R U).equiv.symm_apply_apply (TwistEnd.val d' M i j)]
      change f (B'.d (TwistEnd.single d' i j (lo U u0))) = (oppAlgebra B).d (f (TwistEnd.single d' i j (lo U u0)))
      induction u0 using DirectSum.Decomposition.inductionOn U.grading with
      | zero => rw [map_zero, te_single_zero, map_zero, map_zero, map_zero]
      | add _ _ h₁ h₂ => rw [map_add, te_single_add, map_add, map_add, map_add, map_add, h₁, h₂]
      | @homogeneous q u =>
      rw [hf_single i j u.2, map_zsmul, lo_d B]
      have hd_cut : ∀ {V : DifferentialGradedAlgebra.{0, 0} R} (S : TwistCol.Data V α)
          (p r : α) {deg : ℤ} {x : V.A} (hx : x ∈ V.grading deg),
          V.d (S.f p * x * S.f r) = S.f p * V.d x * S.f r := fun {V} S p r {deg} {x} hx ↦ by
        rw [V.leibniz (0 + deg) 0 _ _ (SetLike.mul_mem_graded (S.f_mem p) hx) (S.f_mem r),
          S.f_d r, mul_zero, smul_zero, add_zero,
          V.leibniz 0 deg _ _ (S.f_mem p) hx, S.f_d p, zero_mul, zero_add,
          Int.negOnePow_zero, Units.val_one, one_zsmul]
      have hd_single : ∀ {V : DifferentialGradedAlgebra.{0, 0} R} (S : TwistCol.Data V α)
          (p r : α) {deg : ℤ} {x : V.A} (hx : x ∈ V.grading deg),
          (TwistEnd.dga S).d (TwistEnd.single S p r x) =
            (∑ k : α, TwistEnd.single S k r (S.δ k p * x)) +
            ((S.deg p).negOnePow : ℤ) • TwistEnd.single S p r (V.d x) -
            (((deg + S.deg p - S.deg r).negOnePow : ℤ)) •
              ∑ k : α, TwistEnd.single S p k (x * S.δ r k) := fun {V} S p r {deg} {x} hx ↦
        TwistEnd.ext S fun a b ↦ by
          have hm := TwistEnd.single_mem S p r hx
          change TwistEnd.val S (TwistEnd.dLin S (TwistEnd.single S p r x)) a b = _
          rw [TwistEnd.val_dLin_homog S hm]
          simp only [ede_val_sub, ede_val_add, ede_val_zsmul, ede_val_sum, ede_val_single,
            Finset.smul_sum, TwistCol.sgn]
          refine congrArg₂ (· - ·) (congrArg₂ (· + ·) ?_ ?_) ?_
          · rw [Finset.sum_eq_single p (fun t _ ht ↦ by rw [if_neg fun h ↦ ht h.1, mul_zero]) (by simp),
              Finset.sum_eq_single a (fun k _ hk ↦ by rw [if_neg fun h ↦ hk h.1.symm]) (by simp)]
            by_cases hbr : b = r
            · subst b; simp only [and_self, ↓reduceIte, mul_assoc, ← mul_assoc (S.f a) (S.δ a p), S.δ_left,
                ← mul_assoc (S.δ a p) (S.f p), S.δ_right]
            · simp only [hbr, and_false, ↓reduceIte, mul_zero]
          · split_ifs with h
            · rcases h with ⟨rfl, rfl⟩; rw [hd_cut S a b hx]
            · simp only [map_zero, smul_zero]
          · rw [Finset.sum_eq_single r (fun t _ ht ↦ by rw [if_neg fun h ↦ ht h.2, zero_mul, smul_zero]) (by simp),
              Finset.sum_eq_single b (fun k _ hk ↦ by rw [if_neg fun h ↦ hk h.2.symm, smul_zero]) (by simp)]
            by_cases hap : a = p
            · subst a; simp only [and_self, ↓reduceIte, show deg - S.deg r + S.deg p = deg + S.deg p - S.deg r from by ring,
                mul_assoc, S.δ_left, S.δ_right]
            · simp only [hap, false_and, ↓reduceIte, zero_mul, smul_zero]
      rw [hd_single d' i j (lo_mem U u.2), hd_single data j i u.2,
        map_sub, map_add, map_zsmul, map_zsmul, map_sum, map_sum,
        map_sub, map_add, map_zsmul, map_zsmul, map_sum, map_sum,
        smul_sub, smul_add, Finset.smul_sum, Finset.smul_sum,
        lo_d U, hf_single i j (U.d_mem q u.1 u.2), smul_smul, smul_smul, smul_smul]
      have hmid : (d'.deg i).negOnePow • teOppSign data i j (q + 1) =
          teOppSign data i j q * ((data.deg j).negOnePow : ℤ) := by
        change ((-data.deg i).negOnePow : ℤ) * _ = _
        simp only [teOppSign, ede_negOnePow_mul]
        exact ede_negOnePow_eq ⟨0, by ring⟩
      have hterm1 : ∑ k : α, f (TwistEnd.single d' k j (d'.δ k i * lo U u.1)) =
          -(teOppSign data i j q * ((q + data.deg j - data.deg i).negOnePow : ℤ)) •
            ∑ k : α, lo B (TwistEnd.single data j k (u.1 * data.δ i k)) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        change f (TwistEnd.single d' k j
            ((((data.deg i + data.deg k * data.deg i + 1) : ℤ).negOnePow : ℤ) • lo U (data.δ i k) * lo U u.1)) = _
        rw [smul_mul_assoc, lo_mul U (data.δ_mem i k) u.2, Units.smul_def, smul_smul,
          te_single_zsmul, map_zsmul, hf_single k j (SetLike.mul_mem_graded u.2 (data.δ_mem i k)), smul_smul]
        rw [show -(teOppSign data i j q * ((q + data.deg j - data.deg i).negOnePow : ℤ)) =
            ((-1 : ℤ)) * (teOppSign data i j q * ((q + data.deg j - data.deg i).negOnePow : ℤ)) from by ring,
          show (-1 : ℤ) = ((1 : ℤ).negOnePow : ℤ) from rfl]
        simp only [teOppSign, ede_negOnePow_mul]
        refine congrArg (· • _) (ede_negOnePow_eq ?_)
        obtain ⟨tk, htk⟩ := Int.even_mul_succ_self (data.deg k)
        exact ⟨tk + data.deg i - data.deg i * data.deg j + data.deg k * data.deg j + q * data.deg k - q * data.deg i, by
          have htk' : data.deg k * data.deg k + data.deg k = tk + tk := by linear_combination htk
          linear_combination htk'⟩
      have hterm2 : -((q + d'.deg i - d'.deg j).negOnePow : ℤ) •
            ∑ k : α, f (TwistEnd.single d' i k (lo U u.1 * d'.δ j k)) =
          teOppSign data i j q • ∑ k : α, lo B (TwistEnd.single data k i (data.δ k j * u.1)) := by
        rw [Finset.smul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        change -((q + -data.deg i - -data.deg j).negOnePow : ℤ) • f (TwistEnd.single d' i k
            (lo U u.1 * ((((data.deg k + data.deg j * data.deg k + 1) : ℤ).negOnePow : ℤ) • lo U (data.δ k j)))) = _
        rw [mul_smul_comm, lo_mul U u.2 (data.δ_mem k j), Units.smul_def, smul_smul,
          te_single_zsmul, map_zsmul, hf_single i k (SetLike.mul_mem_graded (data.δ_mem k j) u.2), smul_smul, smul_smul,
          show -((q + -data.deg i - -data.deg j).negOnePow : ℤ) =
            ((1 : ℤ).negOnePow : ℤ) * ((q + -data.deg i - -data.deg j).negOnePow : ℤ) from by simp]
        simp only [teOppSign, ede_negOnePow_mul]
        refine congrArg (· • _) (ede_negOnePow_eq ?_)
        obtain ⟨tk, htk⟩ := Int.even_mul_succ_self (data.deg k)
        exact ⟨1 + q + tk + data.deg k - data.deg k * data.deg k + data.deg k * data.deg j, by
          have htk' : data.deg k * data.deg k + data.deg k = tk + tk := by linear_combination htk
          linear_combination htk'⟩
      rw [sub_eq_add_neg (b := (teOppSign data i j q * ((q + data.deg j - data.deg i).negOnePow : ℤ)) • _),
        ← neg_smul, ← hterm1, show ((d'.deg i).negOnePow : ℤ) * teOppSign data i j (q + 1) = (d'.deg i).negOnePow • teOppSign data i j (q + 1) from rfl,
        hmid, sub_eq_add_neg, ← Finset.smul_sum, ← neg_smul, hterm2, Finset.smul_sum]; abel }

lemma twistEndOppHom_single (data : TwistCol.Data U α) (i j : α) {q : ℤ} {u : U.A}
    (hu : u ∈ U.grading q) :
    (twistEndOppHom data).toAlgebraHom (TwistEnd.single (twistColDataOpp data) i j (lo U u)) =
      (((data.deg j + data.deg i * data.deg j + q * (data.deg i + data.deg j)) : ℤ).negOnePow : ℤ) •
        lo (TwistEnd.dga data) (TwistEnd.single data j i u) := by
  let d' := twistColDataOpp data
  dsimp only [twistEndOppHom]
  change ∑ a, ∑ b, teOppFwdEntry data a b (TwistEnd.val d' (TwistEnd.single d' i j (lo U u)) a b) = _
  simp_rw [ede_val_single]
  rw [Finset.sum_eq_single i (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by rw [if_neg fun h ↦ ha h.1, map_zero]) (by simp),
    Finset.sum_eq_single j (fun b _ hb ↦ by rw [if_neg fun h ↦ hb h.2, map_zero]) (by simp),
    if_pos ⟨rfl, rfl⟩]
  change teOppFwdEntry data i j (lo U (data.f i) * lo U u * lo U (data.f j)) = _
  rw [lo_mul U (data.f_mem i) hu, zero_mul, Int.negOnePow_zero, one_smul,
    lo_mul U (by simpa using SetLike.mul_mem_graded hu (data.f_mem i)) (data.f_mem j), mul_zero, Int.negOnePow_zero, one_smul,
    teOppFwdEntry_of_mem data i j (by simpa using SetLike.mul_mem_graded (data.f_mem j) (SetLike.mul_mem_graded hu (data.f_mem i))),
    show TwistEnd.single data j i (data.f j * (u * data.f i)) = TwistEnd.single data j i u from
      TwistEnd.ext data fun a b ↦ by
        simp only [ede_val_single]; split_ifs with h
        · rcases h with ⟨rfl, rfl⟩; rw [← mul_assoc, ← mul_assoc, data.f_idem, mul_assoc, mul_assoc, data.f_idem, ← mul_assoc]
        · rfl]
  rfl

/-- Inverse linear map `oppAlgebra (TwistEnd.dga data) → TwistEnd.dga (twistColDataOpp data)`. -/
def teOppInvEntry (data : TwistCol.Data U α) (i j : α) :
    U.A →ₗ[R] (TwistEnd.dga (twistColDataOpp data)).A :=
  (DirectSum.toModule R ℤ (TwistEnd.dga (twistColDataOpp data)).A fun q ↦
    { toFun := fun u ↦ teOppSign data i j q • TwistEnd.single (twistColDataOpp data) i j (lo U u.1)
      map_add' := fun _ _ ↦ by rw [Submodule.coe_add, map_add, te_single_add, smul_add]
      map_smul' := fun c _ ↦ by
        rw [RingHom.id_apply, SetLike.val_smul, map_smul, te_single_smul, smul_comm (teOppSign data i j q) c] }).comp
    (DirectSum.decomposeLinearEquiv U.grading).toLinearMap

lemma twistEndOppHom_bijective (data : TwistCol.Data U α) :
    Function.Bijective (twistEndOppHom data).toAlgebraHom := by
  let d' := twistColDataOpp data
  let B' := TwistEnd.dga d'
  let B := TwistEnd.dga data
  let inv : (oppAlgebra B).A →ₗ[R] B'.A :=
    { toFun := fun M ↦ ∑ i : α, ∑ j : α, teOppInvEntry data i j (TwistEnd.val data ((opposite R B).equiv M) j i)
      map_add' := fun _ _ ↦ by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_add, ede_val_addA, map_add]
      map_smul' := fun c _ ↦ by
        rw [RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, ede_val_smulA, map_smul] }
  have hinv_single : ∀ (i j : α) {q : ℤ} {u : U.A}, u ∈ U.grading q →
      inv (lo B (TwistEnd.single data j i u)) = teOppSign data i j q • TwistEnd.single d' i j (lo U u) := fun i j {q u} hu ↦ by
    change ∑ a, ∑ b, teOppInvEntry data a b (TwistEnd.val data ((opposite R B).equiv (lo B (TwistEnd.single data j i u))) b a) = _
    rw [equiv_lo]
    simp_rw [ede_val_single]
    rw [Finset.sum_eq_single i (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by rw [if_neg fun h ↦ ha h.2, map_zero]) (by simp),
      Finset.sum_eq_single j (fun b _ hb ↦ by rw [if_neg fun h ↦ hb h.1, map_zero]) (by simp),
      if_pos ⟨rfl, rfl⟩]
    unfold teOppInvEntry
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, DirectSum.decomposeLinearEquiv_apply,
      DirectSum.decompose_of_mem U.grading (by simpa using SetLike.mul_mem_graded (SetLike.mul_mem_graded (data.f_mem j) hu) (data.f_mem i)),
      ← DirectSum.lof_eq_of R, DirectSum.toModule_lof]
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    congr 1
    exact TwistEnd.ext d' fun a b ↦ by
      simp only [ede_val_single]; split_ifs with h
      · rcases h with ⟨rfl, rfl⟩
        change d'.f a * lo U (data.f b * u * data.f a) * d'.f b = d'.f a * lo U u * d'.f b
        have h1 : lo U (data.f b * u * data.f a) = lo U (data.f a) * lo U (data.f b * u) := by
          have h2' := SetLike.mul_mem_graded (data.f_mem b) hu; rw [zero_add] at h2'
          rw [lo_mul U (data.f_mem a) h2', zero_mul, Int.negOnePow_zero, one_smul]
        have h2 : lo U (data.f b * u) = lo U u * lo U (data.f b) := by
          rw [lo_mul U hu (data.f_mem b), mul_zero, Int.negOnePow_zero, one_smul]
        rw [h1, h2]
        simp only [← mul_assoc]; rw [show d'.f a * lo U (data.f a) = d'.f a from d'.f_idem a, mul_assoc (d'.f a * lo U u),
          show lo U (data.f b) * d'.f b = d'.f b from d'.f_idem b]
      · rfl
  refine Function.bijective_iff_has_inverse.mpr ⟨inv, fun M ↦ ?_, fun N ↦ ?_⟩
  · have hexp : M = ∑ i : α, ∑ j : α, TwistEnd.single d' i j (TwistEnd.val d' M i j) :=
      TwistEnd.ext d' fun a b ↦ by
        simp_rw [ede_val_sum, ede_val_single]
        rw [Finset.sum_eq_single a (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ if_neg fun h ↦ hi h.1.symm) (by simp),
          Finset.sum_eq_single b (fun j _ hj ↦ if_neg fun h ↦ hj h.2.symm) (by simp),
          if_pos ⟨rfl, rfl⟩, ede_val_left, ede_val_right]
    conv_lhs => rw [hexp]
    conv_rhs => rw [hexp]
    simp_rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    set u0 := (opposite R U).equiv (TwistEnd.val d' M i j)
    rw [← (opposite R U).equiv.symm_apply_apply (TwistEnd.val d' M i j)]
    change inv ((twistEndOppHom data).toAlgebraHom (TwistEnd.single d' i j (lo U u0))) = TwistEnd.single d' i j (lo U u0)
    induction u0 using DirectSum.Decomposition.inductionOn U.grading with
    | zero => rw [map_zero, te_single_zero, map_zero, map_zero]
    | add _ _ h₁ h₂ => rw [map_add, te_single_add, map_add, map_add, h₁, h₂]
    | @homogeneous q u =>
      rw [twistEndOppHom_single data i j u.2, map_zsmul, hinv_single i j u.2, smul_smul, teOppSign,
        ede_negOnePow_sq, one_zsmul]
  · set M := (opposite R B).equiv N
    rw [← (opposite R B).equiv.symm_apply_apply N]
    have hexp : M = ∑ i : α, ∑ j : α, TwistEnd.single data j i (TwistEnd.val data M j i) :=
      TwistEnd.ext data fun a b ↦ by
        simp_rw [ede_val_sum, ede_val_single]
        rw [Finset.sum_eq_single b (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ if_neg fun h ↦ hi h.2.symm) (by simp),
          Finset.sum_eq_single a (fun j _ hj ↦ if_neg fun h ↦ hj h.1.symm) (by simp),
          if_pos ⟨rfl, rfl⟩, ede_val_left, ede_val_right]
    change (twistEndOppHom data).toAlgebraHom (inv (lo B M)) = lo B M
    conv_lhs => rw [hexp]
    conv_rhs => rw [hexp]
    simp_rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    induction TwistEnd.val data M j i using DirectSum.Decomposition.inductionOn U.grading with
    | zero => rw [te_single_zero, map_zero, map_zero, map_zero]
    | add _ _ h₁ h₂ => rw [te_single_add, map_add, map_add, map_add, h₁, h₂]
    | @homogeneous q u =>
      rw [hinv_single i j u.2, map_zsmul, twistEndOppHom_single data i j u.2, smul_smul, teOppSign,
        ede_negOnePow_sq, one_zsmul]

/-- Strict ground-level isomorphism `rowMod data ≅ TwistCol.module (twistColDataOpp data)` sending
`(b, u₂)` to `(-1)^{deg b * |u₂|} (b, lo U u₂)`. -/
def rowToOppDeg (data : TwistCol.Data U α) (b : α) :
    U.A →ₗ[R] (TwistCol.module (twistColDataOpp data)).M :=
  (DirectSum.toModule R ℤ (TwistCol.module (twistColDataOpp data)).M fun q ↦
    { toFun := fun u ↦ ((data.deg b * q).negOnePow : ℤ) • (op (lo U u.1) • TwistCol.gen (twistColDataOpp data) b)
      map_add' := fun _ _ ↦ by rw [Submodule.coe_add, map_add, MulOpposite.op_add, add_smul, smul_add]
      map_smul' := fun c _ ↦ by rw [RingHom.id_apply, SetLike.val_smul, map_smul, MulOpposite.op_smul, smul_assoc, smul_comm ((data.deg b * q).negOnePow : ℤ) c] }).comp
    (DirectSum.decomposeLinearEquiv U.grading).toLinearMap

def rowModToOppIso (data : TwistCol.Data U α) :
    restrictScalars (baseHom (TwistEnd.dga data)) (rowMod data) ≅
      restrictScalars (baseHom (oppAlgebra (TwistEnd.dga (twistColDataOpp data)))) (colOppMod (twistColDataOpp data)) :=
  let d' := twistColDataOpp data
  let f : (rowMod data).M →ₗ[R] (TwistCol.module d').M :=
    { toFun := fun y ↦ ∑ b : α, rowToOppDeg data b (rowEnt data y b)
      map_add' := fun _ _ ↦ by
        simp_rw [show ∀ y₁ y₂ b, rowEnt data (y₁ + y₂) b = rowEnt data y₁ b + rowEnt data y₂ b from fun _ _ _ ↦ rfl,
          map_add, Finset.sum_add_distrib]
      map_smul' := fun c _ ↦ by
        rw [RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun b _ ↦ by
          change rowToOppDeg data b (c • rowEnt data _ b) = c • rowToOppDeg data b (rowEnt data _ b)
          exact map_smul _ c _ }
  have hf_ent : ∀ {n : ℤ} {y : (rowMod data).M} (hy : y ∈ (rowMod data).grading n) (b : α),
      TwistCol.ent d' (f y) b = ((data.deg b * (n + data.deg b)).negOnePow : ℤ) • lo U (rowEnt data y b) := fun {n y} hy b ↦ by
    change TwistCol.ent d' (∑ i, rowToOppDeg data i (rowEnt data y i)) b = _
    rw [TwistCol.ent_sum, Finset.sum_apply]
    have h1 : ∀ i : α, TwistCol.ent d' (rowToOppDeg data i (rowEnt data y i)) b =
        if b = i then ((data.deg i * (n + data.deg i)).negOnePow : ℤ) • lo U (rowEnt data y i) else 0 := fun i ↦ by
      unfold rowToOppDeg
      rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, DirectSum.decomposeLinearEquiv_apply,
        DirectSum.decompose_of_mem U.grading (hy i), ← DirectSum.lof_eq_of R, DirectSum.toModule_lof]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [TwistCol.ent_zsmul, Pi.smul_apply, TwistCol.ent_smul, TwistCol.ent_gen]
      split_ifs with h
      · subst h; rw [Pi.single_eq_same]
        change ((data.deg b * (n + data.deg b)).negOnePow : ℤ) • (lo U (data.f b) * lo U (rowEnt data y b)) = _
        rw [lo_mul U (data.f_mem b) (hy b), zero_mul, Int.negOnePow_zero, one_smul, rowEnt_f]
      · rw [Pi.single_eq_of_ne h, zero_mul, smul_zero]
    rw [Finset.sum_congr rfl fun i _ ↦ h1 i, Finset.sum_ite_eq, if_pos (Finset.mem_univ b)]
  let inv : (TwistCol.module d').M →ₗ[R] (rowMod data).M :=
    (DirectSum.toModule R ℤ (rowMod data).M fun n ↦
      { toFun := fun x ↦ ∑ b : α, ((data.deg b * (n + data.deg b)).negOnePow : ℤ) •
            rowSingle data b ((opposite R U).equiv (TwistCol.ent d' x.1 b))
        map_add' := fun _ _ ↦ by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [← smul_add]; congr 1
          exact Subtype.ext (funext fun b' ↦ by
            change Pi.single (M := fun _ : α ↦ U.A) b _ b' = Pi.single (M := fun _ : α ↦ U.A) b _ b' + Pi.single (M := fun _ : α ↦ U.A) b _ b'
            rw [Submodule.coe_add, TwistCol.ent_add, Pi.add_apply, map_add, add_mul, Pi.single_add, Pi.add_apply])
        map_smul' := fun c _ ↦ by
          rw [RingHom.id_apply, Finset.smul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [smul_comm c ((data.deg b * (n + data.deg b)).negOnePow : ℤ)]; congr 1
          exact Subtype.ext (funext fun b' ↦ by
            change Pi.single (M := fun _ : α ↦ U.A) b _ b' = c • Pi.single (M := fun _ : α ↦ U.A) b _ b'
            rw [SetLike.val_smul, show TwistCol.ent d' (c • _) b = c • TwistCol.ent d' _ b from rfl,
              map_smul, smul_mul_assoc, Pi.single_smul, Pi.smul_apply]) }).comp
      (DirectSum.decomposeLinearEquiv (TwistCol.module d').grading).toLinearMap
  Hom.isoOfBijective
    { toFun := f
      map_smul := fun y r ↦ by rw [ede_smul_ground, ede_smul_ground]; exact f.map_smul (show R from r) y
      map_grading := fun n y hy b ↦ by
        change TwistCol.ent d' (f y) b ∈ _
        rw [hf_ent hy b]
        refine zsmul_mem (by have hm := lo_mem U (hy b); rwa [show n + data.deg b = n - d'.deg b from by
          change n + data.deg b = n - -data.deg b; ring] at hm) _
      map_d := LinearMap.ext fun y ↦ by
        induction y using DirectSum.Decomposition.inductionOn (rowMod data).grading with
        | zero => simp
        | add _ _ h₁ h₂ => simp [LinearMap.comp_apply, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
        | @homogeneous n y =>
        refine TwistCol.ent_ext d' (funext fun b' ↦ ?_)
        have hfy : f y.1 ∈ (TwistCol.module d').grading n := fun b ↦ by
          change TwistCol.ent d' (f y.1) b ∈ _
          rw [hf_ent y.2 b]; refine zsmul_mem (by have hm := lo_mem U (y.2 b); rwa [show n + data.deg b = n - d'.deg b from by
            change n + data.deg b = n - -data.deg b; ring] at hm) _
        change TwistCol.ent d' (f ((rowMod data).d y.1)) b' = TwistCol.ent d' ((TwistCol.module d').d (f y.1)) b'
        rw [hf_ent ((rowMod data).d_mem n y.1 y.2) b', TwistCol.ent_d,
          show rowEnt data ((rowMod data).d y.1) b' = _ from rowEnt_d_of_mem data y.2 b',
          map_sub, map_zsmul, map_sum, smul_sub, smul_smul, Finset.smul_sum, hf_ent y.2 b',
          map_zsmul, lo_d U, smul_smul, TwistCol.sgn]
        have h1 : (((data.deg b' * (n + 1 + data.deg b')).negOnePow : ℤ)) =
            ((-data.deg b').negOnePow : ℤ) * ((data.deg b' * (n + data.deg b')).negOnePow : ℤ) := by
          rw [ede_negOnePow_mul]; exact ede_negOnePow_eq ⟨data.deg b', by ring⟩
        have h2 : ∑ b : α, ((((data.deg b' * (n + 1 + data.deg b')).negOnePow : ℤ) * (n.negOnePow : ℤ)) •
              lo U (rowEnt data y.1 b * data.δ b b')) =
            -(∑ b : α, d'.δ b' b * TwistCol.ent d' (f y.1) b) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [hf_ent y.2 b]
          change _ = -((((data.deg b + data.deg b' * data.deg b + 1) : ℤ).negOnePow : ℤ) • lo U (data.δ b b') *
              (((data.deg b * (n + data.deg b)).negOnePow : ℤ) • lo U (rowEnt data y.1 b)))
          rw [smul_mul_assoc, mul_smul_comm, smul_smul, lo_mul U (data.δ_mem b b') (y.2 b),
            Units.smul_def, smul_smul, ← neg_smul, neg_eq_neg_one_mul,
            show (-1 : ℤ) = ((1 : ℤ).negOnePow : ℤ) from rfl]
          simp only [ede_negOnePow_mul]
          refine congrArg (· • _) (ede_negOnePow_eq ?_)
          obtain ⟨t, ht⟩ := Int.even_mul_succ_self (data.deg b')
          exact ⟨-1 - data.deg b' * data.deg b - data.deg b + t, by
            have ht' : data.deg b' * data.deg b' + data.deg b' = t + t := by linear_combination ht
            linear_combination ht'⟩
        rw [h2, h1, show d'.deg b' = -data.deg b' from rfl]; abel }
    <| Function.bijective_iff_has_inverse.mpr ⟨inv, fun y ↦ by
      induction y using DirectSum.Decomposition.inductionOn (rowMod data).grading with
      | zero => simp
      | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
      | @homogeneous n y =>
      have hfy : f y.1 ∈ (TwistCol.module d').grading n := fun b ↦ by
        change TwistCol.ent d' (f y.1) b ∈ _
        rw [hf_ent y.2 b]; refine zsmul_mem (by have hm := lo_mem U (y.2 b); rwa [show n + data.deg b = n - d'.deg b from by
          change n + data.deg b = n - -data.deg b; ring] at hm) _
      dsimp only [inv]
      change DirectSum.toModule R ℤ (rowMod data).M _ (DirectSum.decomposeLinearEquiv (TwistCol.module d').grading (f y.1)) = y.1
      rw [DirectSum.decomposeLinearEquiv_apply,
        DirectSum.decompose_of_mem (TwistCol.module d').grading hfy, ← DirectSum.lof_eq_of R, DirectSum.toModule_lof]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      conv_rhs => rw [row_expand data y.1]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [hf_ent y.2 b, map_zsmul, equiv_lo]
      refine Subtype.ext (funext fun b' ↦ ?_)
      change ((data.deg b * (n + data.deg b)).negOnePow : ℤ) • Pi.single (M := fun _ : α ↦ U.A) b _ b' = _
      rw [smul_mul_assoc, Pi.single_smul, Pi.smul_apply, smul_smul, ede_negOnePow_sq, one_zsmul]
      rfl, fun x ↦ by
      induction x using DirectSum.Decomposition.inductionOn (TwistCol.module d').grading with
      | zero => simp
      | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
      | @homogeneous n x =>
      have hix : inv x.1 ∈ (rowMod data).grading n := by
        dsimp only [inv]
        rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, DirectSum.decomposeLinearEquiv_apply,
          DirectSum.decompose_coe (TwistCol.module d').grading x, ← DirectSum.lof_eq_of R, DirectSum.toModule_lof]
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        refine Submodule.sum_mem _ fun b _ ↦ zsmul_mem ?_ _
        have hx := ((opposite R U).mem_grading_iff _ _).mp (x.2 b)
        have hm := rowMod_single_mem data b hx
        rwa [show n - d'.deg b - data.deg b = n from by change n - -data.deg b - data.deg b = n; ring] at hm
      refine TwistCol.ent_ext d' (funext fun b ↦ ?_)
      change TwistCol.ent d' (f (inv x.1)) b = TwistCol.ent d' x.1 b
      rw [hf_ent hix b]
      dsimp only [inv]
      rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, DirectSum.decomposeLinearEquiv_apply,
        DirectSum.decompose_coe (TwistCol.module d').grading x, ← DirectSum.lof_eq_of R, DirectSum.toModule_lof]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      change ((data.deg b * (n + data.deg b)).negOnePow : ℤ) • lo U ((∑ i, ((data.deg i * (n + data.deg i)).negOnePow : ℤ) •
          rowSingle data i ((opposite R U).equiv (TwistCol.ent d' x.1 i)) : rowSub data).1 b) = _
      rw [Submodule.coe_sum, Finset.sum_apply,
        Finset.sum_eq_single b (fun i _ hi ↦ by
          change ((data.deg i * (n + data.deg i)).negOnePow : ℤ) • Pi.single (M := fun _ : α ↦ U.A) i _ b = 0
          rw [Pi.single_eq_of_ne hi.symm, smul_zero]) (by simp)]
      change ((data.deg b * (n + data.deg b)).negOnePow : ℤ) • lo U (((data.deg b * (n + data.deg b)).negOnePow : ℤ) •
          Pi.single (M := fun _ : α ↦ U.A) b ((opposite R U).equiv (TwistCol.ent d' x.1 b) * data.f b) b) = _
      rw [Pi.single_eq_same, map_zsmul, smul_smul, ede_negOnePow_sq, one_zsmul]
      have hcut := TwistCol.f_ent d' x.1 b
      rw [show lo U ((opposite R U).equiv (TwistCol.ent d' x.1 b) * data.f b) = TwistCol.ent d' x.1 b from by
        have hx := ((opposite R U).mem_grading_iff _ _).mp (x.2 b)
        have h := lo_mul U (data.f_mem b) hx
        rw [zero_mul, Int.negOnePow_zero, one_smul] at h
        change lo U ((opposite R U).equiv (x.1.1 b) * data.f b) = _
        rw [← h]; dsimp only [lo]; change d'.f b * (opposite R U).equiv.symm ((opposite R U).equiv (TwistCol.ent d' x.1 b)) = _
        rw [(opposite R U).equiv.symm_apply_apply]; exact hcut]⟩

lemma rowModToOppIso_ent (data : TwistCol.Data U α) {n : ℤ} {y : (rowMod data).M}
    (hy : y ∈ (rowMod data).grading n) (b : α) :
    TwistCol.ent (twistColDataOpp data) ((rowModToOppIso data).hom.toFun y) b =
      ((data.deg b * (n + data.deg b)).negOnePow : ℤ) • lo U (rowEnt data y b) := by
  let d' := twistColDataOpp data
  change TwistCol.ent d' (∑ i, rowToOppDeg data i (rowEnt data y i)) b = _
  rw [TwistCol.ent_sum, Finset.sum_apply]
  have h1 : ∀ i : α, TwistCol.ent d' (rowToOppDeg data i (rowEnt data y i)) b =
      if b = i then ((data.deg i * (n + data.deg i)).negOnePow : ℤ) • lo U (rowEnt data y i) else 0 := fun i ↦ by
    unfold rowToOppDeg
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, DirectSum.decomposeLinearEquiv_apply,
      DirectSum.decompose_of_mem U.grading (hy i), ← DirectSum.lof_eq_of R, DirectSum.toModule_lof]
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [TwistCol.ent_zsmul, Pi.smul_apply, TwistCol.ent_smul, TwistCol.ent_gen]
    split_ifs with h
    · subst h; rw [Pi.single_eq_same]
      change ((data.deg b * (n + data.deg b)).negOnePow : ℤ) • (lo U (data.f b) * lo U (rowEnt data y b)) = _
      rw [lo_mul U (data.f_mem b) (hy b), zero_mul, Int.negOnePow_zero, one_smul, rowEnt_f]
    · rw [Pi.single_eq_of_ne h, zero_mul, smul_zero]
  rw [Finset.sum_congr rfl fun i _ ↦ h1 i, Finset.sum_ite_eq, if_pos (Finset.mem_univ b)]

/-- `colOppMod data` (restricted along `twistEndOppHom data`) is strictly isomorphic as a right DG
`TwistEnd.dga (twistColDataOpp data)`-module to `rowMod (twistColDataOpp data)` via
`(a, u₁) ↦ (-1)^{deg a * p} (a, lo U u₁)`. -/
def colToRowOppIso (data : TwistCol.Data U α) :
    restrictScalars (twistEndOppHom data) (colOppMod data) ≅ rowMod (twistColDataOpp data) :=
  let d' := twistColDataOpp data
  let B' := TwistEnd.dga d'
  let B := TwistEnd.dga data
  let f : (colOppMod data).M →ₗ[R] (rowMod d').M :=
    (DirectSum.toModule R ℤ (rowMod d').M fun p ↦
      { toFun := fun x ↦ ∑ a : α, ((data.deg a * p).negOnePow : ℤ) •
            rowSingle d' a (lo U (TwistCol.ent data x.1 a))
        map_add' := fun _ _ ↦ by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [← smul_add]; congr 1
          exact Subtype.ext (funext fun a' ↦ by
            change Pi.single (M := fun _ : α ↦ (oppAlgebra U).A) a _ a' = Pi.single (M := fun _ : α ↦ (oppAlgebra U).A) a _ a' + Pi.single (M := fun _ : α ↦ (oppAlgebra U).A) a _ a'
            rw [Submodule.coe_add, TwistCol.ent_add, Pi.add_apply, map_add, add_mul, Pi.single_add, Pi.add_apply])
        map_smul' := fun c _ ↦ by
          rw [RingHom.id_apply, Finset.smul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [smul_comm c ((data.deg a * p).negOnePow : ℤ)]; congr 1
          exact Subtype.ext (funext fun a' ↦ by
            change Pi.single (M := fun _ : α ↦ (oppAlgebra U).A) a _ a' = c • Pi.single (M := fun _ : α ↦ (oppAlgebra U).A) a _ a'
            rw [SetLike.val_smul, show TwistCol.ent data (c • _) a = c • TwistCol.ent data _ a from rfl,
              map_smul, smul_mul_assoc, Pi.single_smul, Pi.smul_apply]) }).comp
      (DirectSum.decomposeLinearEquiv (colOppMod data).grading).toLinearMap
  have hf_ent : ∀ {p : ℤ} {x : (colOppMod data).M} (hx : x ∈ (colOppMod data).grading p) (a : α),
      rowEnt d' (f x) a = ((data.deg a * p).negOnePow : ℤ) • lo U (TwistCol.ent data x a) := fun {p x} hx a ↦ by
    dsimp only [f]
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, DirectSum.decomposeLinearEquiv_apply,
      DirectSum.decompose_of_mem (colOppMod data).grading hx, ← DirectSum.lof_eq_of R, DirectSum.toModule_lof]
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    change (∑ i, ((data.deg i * p).negOnePow : ℤ) • rowSingle d' i (lo U (TwistCol.ent data x i))).1 a = _
    rw [Submodule.coe_sum, Finset.sum_apply,
      Finset.sum_eq_single a (fun i _ hi ↦ by
        change ((data.deg i * p).negOnePow : ℤ) • Pi.single (M := fun _ : α ↦ (oppAlgebra U).A) i _ a = 0
        rw [Pi.single_eq_of_ne hi.symm, smul_zero]) (by simp)]
    change ((data.deg a * p).negOnePow : ℤ) • Pi.single (M := fun _ : α ↦ (oppAlgebra U).A) a (lo U (TwistCol.ent data x a) * lo U (data.f a)) a = _
    dsimp only [TwistCol.ent]
    rw [Pi.single_eq_same, lo_mul U (hx a) (data.f_mem a), mul_zero, Int.negOnePow_zero, one_smul]
    exact congrArg (fun u ↦ ((data.deg a * p).negOnePow : ℤ) • lo U u) (TwistCol.f_ent data x a)
  let inv : (rowMod d').M →ₗ[R] (colOppMod data).M :=
    (DirectSum.toModule R ℤ (colOppMod data).M fun p ↦
      { toFun := fun y ↦ ∑ a : α, ((data.deg a * p).negOnePow : ℤ) •
            (op ((opposite R U).equiv (rowEnt d' y.1 a)) • TwistCol.gen data a)
        map_add' := fun _ _ ↦ by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [← smul_add]; congr 1
          change op ((opposite R U).equiv (rowEnt d' _ a + rowEnt d' _ a)) • _ = _
          rw [map_add, MulOpposite.op_add, add_smul]
        map_smul' := fun c _ ↦ by
          rw [RingHom.id_apply, Finset.smul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [smul_comm c ((data.deg a * p).negOnePow : ℤ)]; congr 1
          change op ((opposite R U).equiv (c • rowEnt d' _ a)) • _ = _
          rw [map_smul, MulOpposite.op_smul, smul_assoc] }).comp
      (DirectSum.decomposeLinearEquiv (rowMod d').grading).toLinearMap
  Hom.isoOfBijective
    { toFun := f
      map_smul := fun x M ↦ by
        induction x using DirectSum.Decomposition.inductionOn (colOppMod data).grading with
        | zero => simp
        | add _ _ h₁ h₂ => simp [smul_add, map_add, h₁, h₂]
        | @homogeneous p x =>
        have hexp : M = ∑ a : α, ∑ c : α, TwistEnd.single d' a c (TwistEnd.val d' M a c) :=
          TwistEnd.ext d' fun r s ↦ by
            simp_rw [ede_val_sum, ede_val_single]
            rw [Finset.sum_eq_single r (fun a _ ha ↦ Finset.sum_eq_zero fun c _ ↦ if_neg fun h ↦ ha h.1.symm) (by simp),
              Finset.sum_eq_single s (fun c _ hc ↦ if_neg fun h ↦ hc h.2.symm) (by simp),
              if_pos ⟨rfl, rfl⟩, ede_val_left, ede_val_right]
        let L₁ : B'.A →ₗ[R] (rowMod d').M :=
          { toFun := fun S ↦ f (HSMul.hSMul (β := (colOppMod data).M) (op ((twistEndOppHom data).toAlgebraHom S)) x.1)
            map_add' := fun _ _ ↦ by rw [map_add, MulOpposite.op_add, add_smul, map_add]
            map_smul' := fun c _ ↦ by
              dsimp only [RingHom.id_apply]
              rw [show (twistEndOppHom data).toAlgebraHom (c • _) = c • (twistEndOppHom data).toAlgebraHom _ from map_smul _ c _,
                MulOpposite.op_smul, smul_assoc, map_smul] }
        let L₂ : B'.A →ₗ[R] (rowMod d').M :=
          { toFun := fun S ↦ HSMul.hSMul (β := (rowMod d').M) (op S) (f x.1)
            map_add' := fun _ _ ↦ by rw [MulOpposite.op_add, add_smul]
            map_smul' := fun c _ ↦ by rw [RingHom.id_apply, MulOpposite.op_smul, smul_assoc] }
        change L₁ M = L₂ M
        rw [hexp, map_sum, map_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        set u0 := (opposite R U).equiv (TwistEnd.val d' M a c)
        rw [← (opposite R U).equiv.symm_apply_apply (TwistEnd.val d' M a c)]
        change L₁ (TwistEnd.single d' a c (lo U u0)) = L₂ (TwistEnd.single d' a c (lo U u0))
        induction u0 using DirectSum.Decomposition.inductionOn U.grading with
        | zero => rw [map_zero, te_single_zero, map_zero, map_zero]
        | add _ _ h₁ h₂ => rw [map_add, te_single_add, map_add, map_add, h₁, h₂]
        | @homogeneous q u =>
        refine Subtype.ext (funext fun r ↦ ?_)
        change rowEnt d' (f (HSMul.hSMul (β := (colOppMod data).M)
            (op ((twistEndOppHom data).toAlgebraHom (TwistEnd.single d' a c (lo U u.1)))) x.1)) r =
          ∑ b : α, rowEnt d' (f x.1) b * TwistEnd.val d' (TwistEnd.single d' a c (lo U u.1)) b r
        have hre : ∀ (s t : ℤ) (z : (rowMod d').M), rowEnt d' (s • t • z) r = s • t • rowEnt d' z r := fun _ _ _ ↦ rfl
        rw [twistEndOppHom_single data a c u.2, MulOpposite.op_smul, smul_assoc,
          colOppMod_smul_lo data (TwistEnd.single_mem data c a u.2) x.2, map_zsmul, map_zsmul, hre,
          hf_ent (by
            intro s; exact Submodule.sum_mem _ fun b _ ↦ by
              have hm := SetLike.mul_mem_graded (TwistEnd.single_mem data c a u.2 s b) (x.2 b)
              rwa [show q - data.deg a + data.deg c + data.deg b - data.deg s + (p - data.deg b) =
                p + (q - data.deg a + data.deg c) - data.deg s from by ring] at hm) r]
        simp_rw [TwistEnd.ent_mulVec, ede_val_single, hf_ent x.2]
        by_cases hrc : r = c
        · subst r
          rw [Finset.sum_eq_single a (fun b _ hb ↦ by rw [if_neg fun h ↦ hb h.2, zero_mul]) (by simp),
            Finset.sum_eq_single a (fun b _ hb ↦ by rw [if_neg fun h ↦ hb h.1, mul_zero]) (by simp),
            if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩, smul_mul_assoc,
            show lo U (data.f c * u.1 * data.f a * TwistCol.ent data x.1 a) = lo U (data.f c * u.1 * TwistCol.ent data x.1 a) from by
              congr 1; simp only [mul_assoc, TwistCol.f_ent],
            show lo U (TwistCol.ent data x.1 a) * (d'.f a * lo U u.1 * d'.f c) =
              lo U (TwistCol.ent data x.1 a) * lo U u.1 * d'.f c from by
              simp only [← mul_assoc]; congr 2
              change lo U (TwistCol.ent data x.1 a) * lo U (data.f a) = _
              dsimp only [TwistCol.ent]
              rw [lo_mul U (x.2 a) (data.f_mem a), mul_zero, Int.negOnePow_zero, one_smul]
              exact congrArg (lo U) (TwistCol.f_ent data x.1 a),
            show lo U (TwistCol.ent data x.1 a) * lo U u.1 = _ from lo_mul U (x.2 a) u.2, Units.smul_def, smul_mul_assoc,
            show lo U (u.1 * TwistCol.ent data x.1 a) * d'.f c = lo U (data.f c * u.1 * TwistCol.ent data x.1 a) from by
              change lo U _ * lo U (data.f c) = _
              dsimp only [TwistCol.ent]
              rw [lo_mul U (SetLike.mul_mem_graded u.2 (x.2 a)) (data.f_mem c), mul_zero, Int.negOnePow_zero, one_smul, mul_assoc],
            smul_smul, smul_smul, smul_smul, ede_negOnePow_mul, ede_negOnePow_mul, ede_negOnePow_mul]
          refine congrArg (· • _) (ede_negOnePow_eq ?_)
          obtain ⟨tc, htc⟩ := Int.even_mul_succ_self (data.deg c)
          exact ⟨tc + q * data.deg a + data.deg c * q + data.deg c * p - data.deg a * p, by
            have htc' : data.deg c * data.deg c + data.deg c = tc + tc := by linear_combination htc
            linear_combination htc'⟩
        · rw [Finset.sum_eq_zero fun b _ ↦ by rw [if_neg fun h ↦ hrc h.1, zero_mul],
            Finset.sum_eq_zero fun b _ ↦ by rw [if_neg fun h ↦ hrc h.2, mul_zero],
            map_zero, smul_zero, smul_zero, smul_zero]
      map_grading := fun p x hx a ↦ by
        change rowEnt d' (f x) a ∈ _
        rw [hf_ent hx a]; refine zsmul_mem (by have hm := lo_mem U (hx a); rwa [show p - data.deg a = p + d'.deg a from by
          change p - data.deg a = p + -data.deg a; ring] at hm) _
      map_d := LinearMap.ext fun x ↦ by
        induction x using DirectSum.Decomposition.inductionOn (colOppMod data).grading with
        | zero => simp
        | add _ _ h₁ h₂ => simp [LinearMap.comp_apply, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
        | @homogeneous p x =>
        have hfx : f x.1 ∈ (rowMod d').grading p := fun a ↦ by
          change rowEnt d' (f x.1) a ∈ _
          rw [hf_ent x.2 a]; refine zsmul_mem (by have hm := lo_mem U (x.2 a); rwa [show p - data.deg a = p + d'.deg a from by
            change p - data.deg a = p + -data.deg a; ring] at hm) _
        refine Subtype.ext (funext fun c ↦ ?_)
        change rowEnt d' (f ((TwistCol.module data).d x.1)) c = rowEnt d' (rowD d' (f x.1)) c
        rw [hf_ent ((TwistCol.module data).d_mem p x.1 x.2) c, TwistCol.ent_d, rowEnt_d_of_mem d' hfx c,
          map_add, map_sum, map_zsmul, smul_add, Finset.smul_sum, smul_smul, hf_ent x.2 c,
          map_zsmul, lo_d U, TwistCol.sgn,
          show ((data.deg c * (p + 1)).negOnePow : ℤ) * ((data.deg c).negOnePow : ℤ) =
            ((data.deg c * p).negOnePow : ℤ) from by
            rw [ede_negOnePow_mul]; exact ede_negOnePow_eq ⟨data.deg c, by ring⟩]
        have hsum : ∑ a : α, ((data.deg c * (p + 1)).negOnePow : ℤ) • lo U (data.δ c a * TwistCol.ent data x.1 a) =
            -((p.negOnePow : ℤ) • ∑ a : α, rowEnt d' (f x.1) a * d'.δ a c) := by
          rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [hf_ent x.2 a]
          change _ = -((p.negOnePow : ℤ) • (((data.deg a * p).negOnePow : ℤ) • lo U (TwistCol.ent data x.1 a) *
              (((data.deg c + data.deg a * data.deg c + 1) : ℤ).negOnePow : ℤ) • lo U (data.δ c a)))
          dsimp only [TwistCol.ent]
          rw [smul_mul_assoc, mul_smul_comm, smul_smul, lo_mul U (x.2 a) (data.δ_mem c a),
            Units.smul_def, smul_smul, smul_smul, ← neg_smul, neg_eq_neg_one_mul,
            show (-1 : ℤ) = ((1 : ℤ).negOnePow : ℤ) from rfl]
          simp only [ede_negOnePow_mul]
          refine congrArg (· • _) (ede_negOnePow_eq ?_)
          obtain ⟨t, ht⟩ := Int.even_mul_succ_self (data.deg a)
          exact ⟨-1 + data.deg c * p - data.deg c * data.deg a - p - p * data.deg a + t, by
            have ht' : data.deg a * data.deg a + data.deg a = t + t := by linear_combination ht
            linear_combination ht'⟩
        rw [hsum]; abel }
    <| Function.bijective_iff_has_inverse.mpr ⟨inv, fun x ↦ by
      induction x using DirectSum.Decomposition.inductionOn (colOppMod data).grading with
      | zero => simp | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
      | @homogeneous p x =>
      have hfx : f x.1 ∈ (rowMod d').grading p := fun a ↦ by
        change rowEnt d' (f x.1) a ∈ _
        rw [hf_ent x.2 a]; refine zsmul_mem (by have hm := lo_mem U (x.2 a); rwa [show p - data.deg a = p + d'.deg a from by
          change p - data.deg a = p + -data.deg a; ring] at hm) _
      dsimp only [inv]
      change DirectSum.toModule R ℤ (colOppMod data).M _ (DirectSum.decomposeLinearEquiv (rowMod d').grading (f x.1)) = x.1
      rw [DirectSum.decomposeLinearEquiv_apply,
        DirectSum.decompose_of_mem (rowMod d').grading hfx, ← DirectSum.lof_eq_of R, DirectSum.toModule_lof]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      conv_rhs => rw [← (TwistCol.basis data).expand x.1]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hf_ent x.2 a, map_zsmul, equiv_lo, MulOpposite.op_smul, smul_assoc, smul_smul,
        ede_negOnePow_sq, one_zsmul]; rfl, fun y ↦ by
      induction y using DirectSum.Decomposition.inductionOn (rowMod d').grading with
      | zero => simp | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
      | @homogeneous p y =>
      have hiy : inv y.1 ∈ (colOppMod data).grading p := by
        dsimp only [inv]
        rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, DirectSum.decomposeLinearEquiv_apply,
          DirectSum.decompose_coe (rowMod d').grading y, ← DirectSum.lof_eq_of R, DirectSum.toModule_lof]
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        refine Submodule.sum_mem _ fun a _ ↦ zsmul_mem ?_ _
        have hy := ((opposite R U).mem_grading_iff _ _).mp (y.2 a)
        have hm := (TwistCol.module data).smul_mem _ _ _ _ ((TwistCol.basis data).gen_mem a) hy
        rwa [show (TwistCol.basis data).deg a + (p + d'.deg a) = p from by change data.deg a + (p + -data.deg a) = p; ring] at hm
      refine Subtype.ext (funext fun a ↦ ?_)
      change rowEnt d' (f (inv y.1)) a = rowEnt d' y.1 a
      rw [hf_ent hiy a]
      dsimp only [inv]
      rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, DirectSum.decomposeLinearEquiv_apply,
        DirectSum.decompose_coe (rowMod d').grading y, ← DirectSum.lof_eq_of R, DirectSum.toModule_lof]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [TwistCol.ent_sum, Finset.sum_apply, Finset.sum_eq_single a (fun i _ hi ↦ by
        rw [TwistCol.ent_zsmul, Pi.smul_apply, TwistCol.ent_smul, TwistCol.ent_gen,
          Pi.single_eq_of_ne hi.symm, zero_mul, smul_zero]) (by simp),
        TwistCol.ent_zsmul, Pi.smul_apply, TwistCol.ent_smul, TwistCol.ent_gen, Pi.single_eq_same,
        map_zsmul, smul_smul, ede_negOnePow_sq, one_zsmul]
      have hy := ((opposite R U).mem_grading_iff _ _).mp (y.2 a)
      have h := lo_mul U hy (data.f_mem a)
      rw [mul_zero, Int.negOnePow_zero, one_smul] at h
      rw [← h]; dsimp only [lo]; change (opposite R U).equiv.symm ((opposite R U).equiv (rowEnt d' y.1 a)) * d'.f a = _
      rw [(opposite R U).equiv.symm_apply_apply, rowEnt_f]⟩

lemma colToRowOppIso_ent (data : TwistCol.Data U α) {p : ℤ} {x : (colOppMod data).M}
    (hx : x ∈ (colOppMod data).grading p) (a : α) :
    rowEnt (twistColDataOpp data) ((colToRowOppIso data).hom.toFun x) a =
      ((data.deg a * p).negOnePow : ℤ) • lo U (TwistCol.ent data x a) := by
  let d' := twistColDataOpp data
  change rowEnt d' ((DirectSum.toModule R ℤ (rowMod d').M _)
      ((DirectSum.decomposeLinearEquiv (colOppMod data).grading) x)) a = _
  rw [DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem (colOppMod data).grading hx,
    ← DirectSum.lof_eq_of R (M := fun i ↦ ↥((colOppMod data).grading i)),
    DirectSum.toModule_lof (M := fun i ↦ ↥((colOppMod data).grading i)) R]
  change (∑ i : α, ((data.deg i * p).negOnePow : ℤ) • rowSingle d' i (lo U (TwistCol.ent data x i)) : rowSub d').1 a = _
  rw [Submodule.coe_sum, Finset.sum_apply, Finset.sum_eq_single a (fun i _ hi ↦ by
    change ((data.deg i * p).negOnePow : ℤ) • Pi.single (M := fun _ : α ↦ (oppAlgebra U).A) i _ a = 0
    rw [Pi.single_eq_of_ne hi.symm, smul_zero]) (by simp)]
  change ((data.deg a * p).negOnePow : ℤ) • Pi.single (M := fun _ : α ↦ (oppAlgebra U).A) a _ a = _
  rw [Pi.single_eq_same]
  congr 1
  change lo U (TwistCol.ent data x a) * lo U (data.f a) = _
  dsimp only [TwistCol.ent]
  rw [lo_mul U (hx a) (data.f_mem a), mul_zero, Int.negOnePow_zero, one_smul]
  exact congrArg (lo U) (TwistCol.f_ent data x a)

/-- Inverse DG algebra map to `twistEndOppHom data`. -/
def twistEndOppInv (data : TwistCol.Data U α) :
    (oppAlgebra (TwistEnd.dga data)).Hom (TwistEnd.dga (twistColDataOpp data)) :=
  let γ := twistEndOppHom data
  let e := Equiv.ofBijective γ.toAlgebraHom (twistEndOppHom_bijective data)
  have hes : ∀ z, γ.toAlgebraHom (e.symm z) = z := e.apply_symm_apply
  { toAlgebraHom :=
      { toFun := e.symm
        map_one' := e.injective (by change γ.toAlgebraHom (e.symm 1) = γ.toAlgebraHom 1; rw [hes, map_one])
        map_mul' := fun x y ↦ e.injective (by change γ.toAlgebraHom (e.symm (x * y)) = γ.toAlgebraHom (e.symm x * e.symm y); rw [hes, map_mul, hes, hes])
        map_zero' := e.injective (by change γ.toAlgebraHom (e.symm 0) = γ.toAlgebraHom 0; rw [hes, map_zero])
        map_add' := fun x y ↦ e.injective (by change γ.toAlgebraHom (e.symm (x + y)) = γ.toAlgebraHom (e.symm x + e.symm y); rw [hes, map_add, hes, hes])
        commutes' := fun r ↦ e.injective (by change γ.toAlgebraHom (e.symm (algebraMap R _ r)) = γ.toAlgebraHom (algebraMap R _ r); rw [hes, γ.toAlgebraHom.commutes]) }
    map_grading := fun n x hx ↦ by
      classical
      let B' := TwistEnd.dga (twistColDataOpp data)
      change e.symm x ∈ B'.grading n
      have heq : γ.toAlgebraHom (e.symm x) = x := e.apply_symm_apply x
      have hdecomp := (DirectSum.sum_support_decompose B'.grading (e.symm x)).symm
      rw [hdecomp] at heq ⊢
      refine Submodule.sum_mem _ fun k hk ↦ ?_
      by_cases hkn : k = n
      · subst hkn; exact (DirectSum.decompose B'.grading (e.symm x) k).2
      · have h0 : DirectSum.decomposeLinearEquiv (oppAlgebra (TwistEnd.dga data)).grading x k = 0 := by
          rw [DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem _ hx, DirectSum.of_eq_of_ne _ _ _ hkn]
        rw [map_sum] at heq
        rw [← heq, map_sum,
          show ∀ (s : Finset ℤ) (g : ℤ → ⨁ i, ↥((oppAlgebra (TwistEnd.dga data)).grading i)),
              (∑ j ∈ s, g j) k = ∑ j ∈ s, g j k from fun s g ↦ map_sum (DirectSum.component R ℤ _ k) g s,
          Finset.sum_eq_single k (fun j _ hj ↦ by
          rw [DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem _ (γ.map_grading j _ (DirectSum.decompose B'.grading (e.symm x) j).2),
            DirectSum.of_eq_of_ne _ _ _ hj.symm]) (fun h ↦ absurd hk h),
          DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem _ (γ.map_grading k _ (DirectSum.decompose B'.grading (e.symm x) k).2),
          DirectSum.of_eq_same] at h0
        have h0' : (DirectSum.decompose B'.grading (e.symm x) k : B'.A) = 0 :=
          e.injective (by simpa [e] using h0)
        rw [h0']; exact Submodule.zero_mem _
    map_d := fun x ↦ e.injective (by
      change γ.toAlgebraHom (e.symm ((oppAlgebra (TwistEnd.dga data)).d x)) =
        γ.toAlgebraHom ((TwistEnd.dga (twistColDataOpp data)).d (e.symm x))
      rw [hes, γ.map_d, hes]) }

lemma twistEndOppInv_comp_hom (data : TwistCol.Data U α) (x : (TwistEnd.dga (twistColDataOpp data)).A) :
    (twistEndOppInv data).toAlgebraHom ((twistEndOppHom data).toAlgebraHom x) = x :=
  (Equiv.ofBijective _ (twistEndOppHom_bijective data)).symm_apply_apply x

lemma twistEndOppHom_comp_inv (data : TwistCol.Data U α) (x : (oppAlgebra (TwistEnd.dga data)).A) :
    (twistEndOppHom data).toAlgebraHom ((twistEndOppInv data).toAlgebraHom x) = x :=
  (Equiv.ofBijective _ (twistEndOppHom_bijective data)).apply_symm_apply x

/-- Transport `homDGM (oppAlgebra B) X (regularModule (oppAlgebra B))` to
`homDGM B' Y (regularModule B')` along `twistEndOppHom data` and an isomorphism `restrictScalars γ X ≅ Y`. -/
def homDGMTwistOppIso (data : TwistCol.Data U α)
    {X : DifferentialGradedModule.{0, 0, 0} (oppAlgebra (TwistEnd.dga data))}
    {Y : DifferentialGradedModule.{0, 0, 0} (TwistEnd.dga (twistColDataOpp data))}
    (e : restrictScalars (twistEndOppHom data) X ≅ Y) :
    homDGM (oppAlgebra (TwistEnd.dga data)) X (regularModule (oppAlgebra (TwistEnd.dga data))) ≅
      homDGM (TwistEnd.dga (twistColDataOpp data)) Y (regularModule (TwistEnd.dga (twistColDataOpp data))) :=
  let γ := twistEndOppHom data
  let γi := twistEndOppInv data
  let B := TwistEnd.dga data
  let B' := TwistEnd.dga (twistColDataOpp data)
  let fwd : homDGM (oppAlgebra B) X (regularModule (oppAlgebra B)) ⟶ homDGM B' Y (regularModule B') :=
    groundDGMMap (fun n ↦
      { toFun := fun g ↦
          ⟨(γi.toAlgebraHom.toLinearMap.comp g.val).comp e.inv.toFun,
           fun k y hy ↦ γi.map_grading _ _ (g.property.1 k _ (e.inv.map_grading k y hy)),
           fun b' y ↦ by
             simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
             have he : e.inv.toFun (op b' • y) = HSMul.hSMul (β := X.M) (op (γ.toAlgebraHom b')) (e.inv.toFun y) := e.inv.map_smul y b'
             change γi.toAlgebraHom (g.val (e.inv.toFun (op b' • y))) = _
             rw [he, g.property.2]
             change γi.toAlgebraHom (g.val (e.inv.toFun y) * γ.toAlgebraHom b') = _
             rw [map_mul, twistEndOppInv_comp_hom]; rfl⟩
        map_add' := fun _ _ ↦ Subtype.ext (LinearMap.ext fun _ ↦ map_add γi.toAlgebraHom _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (LinearMap.ext fun _ ↦ map_smul γi.toAlgebraHom _ _) })
      (fun n g ↦ Subtype.ext (LinearMap.ext fun y ↦ by
        simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
        change γi.toAlgebraHom ((oppAlgebra B).d (g.val (e.inv.toFun y)) -
            DifferentialGraded.gradedSign R n • g.val (X.d (e.inv.toFun y))) =
          B'.d (γi.toAlgebraHom (g.val (e.inv.toFun y))) -
            DifferentialGraded.gradedSign R n • γi.toAlgebraHom (g.val (e.inv.toFun (Y.d y)))
        rw [map_sub, map_smul, γi.map_d, show X.d (e.inv.toFun y) = e.inv.toFun (Y.d y) from
          (LinearMap.congr_fun e.inv.map_d y).symm]))
  let bwd : homDGM B' Y (regularModule B') ⟶ homDGM (oppAlgebra B) X (regularModule (oppAlgebra B)) :=
    groundDGMMap (fun n ↦
      { toFun := fun g ↦
          ⟨(γ.toAlgebraHom.toLinearMap.comp g.val).comp e.hom.toFun,
           fun k x hx ↦ γ.map_grading _ _ (g.property.1 k _ (e.hom.map_grading k x hx)),
           fun a x ↦ by
             simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
             have he : e.hom.toFun (op a • x) = op (γi.toAlgebraHom a) • e.hom.toFun x := by
               have := e.hom.map_smul x (γi.toAlgebraHom a)
               change e.hom.toFun (op (γ.toAlgebraHom (γi.toAlgebraHom a)) • x) = _ at this
               rwa [twistEndOppHom_comp_inv] at this
             change γ.toAlgebraHom (g.val (e.hom.toFun (op a • x))) = _
             rw [he, g.property.2]
             change γ.toAlgebraHom (g.val (e.hom.toFun x) * γi.toAlgebraHom a) = _
             rw [map_mul, twistEndOppHom_comp_inv]; rfl⟩
        map_add' := fun _ _ ↦ Subtype.ext (LinearMap.ext fun _ ↦ map_add γ.toAlgebraHom _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (LinearMap.ext fun _ ↦ map_smul γ.toAlgebraHom _ _) })
      (fun n g ↦ Subtype.ext (LinearMap.ext fun x ↦ by
        simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
        change γ.toAlgebraHom (B'.d (g.val (e.hom.toFun x)) -
            DifferentialGraded.gradedSign R n • g.val (Y.d (e.hom.toFun x))) =
          (oppAlgebra B).d (γ.toAlgebraHom (g.val (e.hom.toFun x))) -
            DifferentialGraded.gradedSign R n • γ.toAlgebraHom (g.val (e.hom.toFun (X.d x)))
        rw [map_sub, map_smul, γ.map_d, show Y.d (e.hom.toFun x) = e.hom.toFun (X.d x) from
          (LinearMap.congr_fun e.hom.map_d x).symm]))
  { hom := fwd, inv := bwd
    hom_inv_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun z ↦ by
      induction z using DirectSum.induction_on with
      | zero => simp | add _ _ h₁ h₂ => simp only [Hom.comp_toFun_apply, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
      | of n g =>
        let F₁ := fun k ↦ ↥(HomogeneousMap (oppAlgebra B) X (regularModule (oppAlgebra B)) k)
        change bwd.toFun (fwd.toFun (DirectSum.of F₁ n g)) = DirectSum.of F₁ n g
        dsimp only [fwd, bwd]; rw [groundDGMMap_of, groundDGMMap_of]
        refine congrArg _ (Subtype.ext (LinearMap.ext fun x ↦ ?_))
        change γ.toAlgebraHom (γi.toAlgebraHom (g.val (e.inv.toFun (e.hom.toFun x)))) = g.val x
        rw [twistEndOppHom_comp_inv, show e.inv.toFun (e.hom.toFun x) = x from by
          have := LinearMap.congr_fun (congrArg Hom.toFun e.hom_inv_id) x; exact this])
    inv_hom_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun z ↦ by
      induction z using DirectSum.induction_on with
      | zero => simp | add _ _ h₁ h₂ => simp only [Hom.comp_toFun_apply, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
      | of n g =>
        let F₂ := fun k ↦ ↥(HomogeneousMap B' Y (regularModule B') k)
        change fwd.toFun (bwd.toFun (DirectSum.of F₂ n g)) = DirectSum.of F₂ n g
        dsimp only [fwd, bwd]; rw [groundDGMMap_of, groundDGMMap_of]
        refine congrArg _ (Subtype.ext (LinearMap.ext fun y ↦ ?_))
        change γi.toAlgebraHom (γ.toAlgebraHom (g.val (e.hom.toFun (e.inv.toFun y)))) = g.val y
        rw [twistEndOppInv_comp_hom, show e.hom.toFun (e.inv.toFun y) = y from by
          have := LinearMap.congr_fun (congrArg Hom.toFun e.inv_hom_id) y; exact this]) }

lemma homDGMTwistOppIso_precomp (data : TwistCol.Data U α)
    {X₁ X₂ : DifferentialGradedModule.{0, 0, 0} (oppAlgebra (TwistEnd.dga data))}
    {Y : DifferentialGradedModule.{0, 0, 0} (TwistEnd.dga (twistColDataOpp data))}
    (q : X₁ ⟶ X₂) (e : restrictScalars (twistEndOppHom data) X₂ ≅ Y) :
    homDGMPrecomp (P := regularModule (oppAlgebra (TwistEnd.dga data))) q ≫
        (homDGMTwistOppIso data (Iso.refl (restrictScalars (twistEndOppHom data) X₁))).hom =
      (homDGMTwistOppIso data e).hom ≫
        homDGMPrecomp (P := regularModule (TwistEnd.dga (twistColDataOpp data)))
          ((restrictScalarsFunctor (twistEndOppHom data)).map q ≫ e.hom) :=
  DifferentialGradedModule.Hom.ext (LinearMap.ext fun z ↦ by
    induction z using DirectSum.induction_on with
    | zero => simp | add _ _ h₁ h₂ => simp only [Hom.comp_toFun_apply, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
    | of n g =>
      let F₁ := fun k ↦ ↥(HomogeneousMap (oppAlgebra (TwistEnd.dga data)) X₂ (regularModule (oppAlgebra (TwistEnd.dga data))) k)
      change (homDGMTwistOppIso data (Iso.refl (restrictScalars (twistEndOppHom data) X₁))).hom.toFun
          ((homDGMPrecomp q).toFun (DirectSum.of F₁ n g)) =
        (homDGMPrecomp ((restrictScalarsFunctor (twistEndOppHom data)).map q ≫ e.hom)).toFun
          ((homDGMTwistOppIso data e).hom.toFun (DirectSum.of F₁ n g))
      dsimp only [homDGMTwistOppIso]
      rw [homDGMPrecomp_of, groundDGMMap_of, groundDGMMap_of, homDGMPrecomp_of]
      refine congrArg _ (Subtype.ext (LinearMap.ext fun x ↦ ?_))
      change (twistEndOppInv data).toAlgebraHom (g.val (q.toFun x)) =
        (twistEndOppInv data).toAlgebraHom (g.val (e.inv.toFun (e.hom.toFun (q.toFun x))))
      rw [show e.inv.toFun (e.hom.toFun (q.toFun x)) = q.toFun x from
        LinearMap.congr_fun (congrArg Hom.toFun e.hom_inv_id) _])

/-- `beta0 data` matches `alpha0 (twistColDataOpp data)` under `rowModToOppIso` and `homDGMTwistOppIso`. -/
lemma beta0_comp_homDGMTwistOppIso (data : TwistCol.Data U α) :
    beta0 data ≫ (homDGMTwistOppIso data (colToRowOppIso data)).hom =
      (rowModToOppIso data).hom ≫ alpha0 (twistColDataOpp data) := by
  let d' := twistColDataOpp data
  let B := TwistEnd.dga data
  let B' := TwistEnd.dga d'
  refine DifferentialGradedModule.Hom.ext (LinearMap.ext fun y ↦ ?_)
  induction y using DirectSum.Decomposition.inductionOn (rowMod data).grading with
  | zero => simp
  | add _ _ h₁ h₂ => simp only [Hom.comp_toFun_apply, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
  | @homogeneous p₂ y =>
    have hy' : (rowModToOppIso data).hom.toFun y.1 ∈ (colOppMod d').grading p₂ :=
      (rowModToOppIso data).hom.map_grading p₂ y.1 y.2
    change (homDGMTwistOppIso data (colToRowOppIso data)).hom.toFun ((beta0 data).toFun y.1) =
      (alpha0 d').toFun ((rowModToOppIso data).hom.toFun y.1)
    rw [beta0_of_mem data y.2, alpha0_of_mem d' hy']
    dsimp only [homDGMTwistOppIso]; rw [groundDGMMap_of]
    refine congrArg _ (Subtype.ext (LinearMap.ext fun x' ↦ ?_))
    set x := (colToRowOppIso data).inv.toFun x'
    have hx' : (colToRowOppIso data).hom.toFun x = x' :=
      LinearMap.congr_fun (congrArg Hom.toFun (colToRowOppIso data).inv_hom_id) x'
    rw [← hx']
    have hx'' : (colToRowOppIso data).inv.toFun ((colToRowOppIso data).hom.toFun x) = x :=
      LinearMap.congr_fun (congrArg Hom.toFun (colToRowOppIso data).hom_inv_id) x
    change (twistEndOppInv data).toAlgebraHom ((beta0Deg data p₂ y).val ((colToRowOppIso data).inv.toFun ((colToRowOppIso data).hom.toFun x))) =
      outerMat d' ((rowModToOppIso data).hom.toFun y.1) ((colToRowOppIso data).hom.toFun x)
    rw [hx'']
    induction x using DirectSum.Decomposition.inductionOn (colOppMod data).grading with
    | zero =>
      rw [map_zero, map_zero, map_zero]
      exact (TwistEnd.ext d' fun _ _ ↦ mul_zero _).symm
    | add _ _ h₁ h₂ =>
      rw [map_add, map_add, map_add,
        show outerMat d' _ (_ + _) = outerMat d' _ _ + outerMat d' _ _ from TwistEnd.ext d' fun _ _ ↦ mul_add _ _ _,
        h₁, h₂]
    | @homogeneous p₁ x =>
      apply (twistEndOppHom_bijective data).1
      rw [twistEndOppHom_comp_inv, beta0Deg_apply data x.2]
      have hexp : outerMat d' ((rowModToOppIso data).hom.toFun y.1) ((colToRowOppIso data).hom.toFun x.1) =
          ∑ i : α, ∑ j : α, TwistEnd.single d' i j
            (TwistCol.ent d' ((rowModToOppIso data).hom.toFun y.1) i *
              rowEnt d' ((colToRowOppIso data).hom.toFun x.1) j) :=
        TwistEnd.ext d' fun a b ↦ by
          simp_rw [ede_val_sum, ede_val_single]
          rw [Finset.sum_eq_single a (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ if_neg fun h ↦ hi h.1.symm) (by simp),
            Finset.sum_eq_single b (fun j _ hj ↦ if_neg fun h ↦ hj h.2.symm) (by simp), if_pos ⟨rfl, rfl⟩]
          change _ = d'.f a * (_ * _) * d'.f b
          rw [← mul_assoc, TwistCol.f_ent, mul_assoc, rowEnt_f]; rfl
      have hexp2 : outerMat data x.1 y.1 =
          ∑ i : α, ∑ j : α, TwistEnd.single data j i (TwistCol.ent data x.1 j * rowEnt data y.1 i) :=
        TwistEnd.ext data fun a b ↦ by
          simp_rw [ede_val_sum, ede_val_single]
          rw [Finset.sum_eq_single b (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ if_neg fun h ↦ hi h.2.symm) (by simp),
            Finset.sum_eq_single a (fun j _ hj ↦ if_neg fun h ↦ hj h.1.symm) (by simp), if_pos ⟨rfl, rfl⟩]
          change _ = data.f a * (_ * _) * data.f b
          rw [← mul_assoc, TwistCol.f_ent, mul_assoc, rowEnt_f]; rfl
      rw [hexp, hexp2, map_sum, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_sum, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [rowModToOppIso_ent data y.2 i, colToRowOppIso_ent data x.2 j,
        smul_mul_assoc, mul_smul_comm]
      dsimp only [TwistCol.ent]
      rw [lo_mul U (y.2 i) (x.2 j), Units.smul_def, smul_smul, smul_smul,
        te_single_zsmul, map_zsmul, twistEndOppHom_single data i j (SetLike.mul_mem_graded (x.2 j) (y.2 i)), smul_smul]
      refine (congrArg (· • _) ?_).symm
      simp only [teOppSign, ede_negOnePow_mul]
      refine ede_negOnePow_eq ?_
      obtain ⟨tj, htj⟩ := Int.even_mul_succ_self (data.deg j)
      exact ⟨data.deg i * data.deg i + data.deg i * p₁ + data.deg j * p₁ + data.deg i * p₂ + data.deg j - tj, by
        have htj' : data.deg j * data.deg j + data.deg j = tj + tj := by linear_combination htj
        change _ - _ = _; linear_combination -htj'⟩

end OppDual

end IntegralARC.Crossing

