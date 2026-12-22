/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Crossing.DiagLift
public import IntegralARC.Crossing.DrinDiagQI

/-! # Dual Evaluation Pairing `evalDual` for `TwistBim` Lifts

Over an arbitrary commutative ring `(R : Type) [CommRing R]`, given DG algebras `U, A`, a finite
twisted column `data : TwistCol.Data U α` (with endomorphism DG algebra `B := TwistEnd.dga data`),
DG algebra maps `ψ : A → U` and `ρ : A → B`, a finite twisted `Env.E A`-complex `T`, and a lift
`L : P1TwistLift data ρ (TwistCol.module T_U) T vL vR hvL hvR` (where
`T_U := TwistCol.push (envMap ψ) T` and `T.f j = Env.pt A (vL j) (vR j)`):

- Defines the packaged homogeneous enveloping action `TwistBim.envAct` and its standard grading,
  differential, associativity, and degree-`0` compatibility lemmas.
- Defines the explicit bilinear pairing `evalDualPairE data dj di a b c d : (E U) →ₗ (E U) →ₗ (E B)`
  sending `(pt u₁ u₂, pt v₁ v₂)` to
  `(-1)^{(d_a + di)(1 + dj) + d_c dj} • pt B (single c b (tw U (dj + di) v₁ * u₂)) (single a d (tw U (1 + dj + di) u₁ * v₂))`.
- Packages `evalDual L m : TwistBim data (TwistCol.module T_U^∨) m →ₗ[R] (TwistCol.module T_B^∨).M`
  (where `T_U^∨ := TwistCol.push (envMap ψ) (bimDualData A T)` and
  `T_B^∨ := TwistCol.push (envMap ρ) (bimDualData A T)`), proving:
  1. `evalDual_mem`: degree `0` (`evalDual L m G ∈ (TwistCol.module T_B^∨).grading m`).
  2. `evalDual_d`: strict cochain map (`d (evalDual L m G) = evalDual L (m + 1) (TwistBim.d G)`).
  3. `evalDual_envAct`: strict right `Env.E B`-linearity
     (`evalDual L (m + de) (TwistBim.envAct data _ G he) = op e • evalDual L m G`).
  4. `evalDual_ent_single_left`: evaluates `(evalDual L m G)_j` when `L.κ j` is a single-entry matrix
     at a generator `i`.
- Defines the degreewise quasi-isomorphism predicate `EvalDualQI L`.
-/

@[expose] public noncomputable section

namespace IntegralARC.Crossing

open CategoryTheory TauCeti MulOpposite
open DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule
  DifferentialGraded.Bimodule
open IntegralARC.Kernel IntegralARC.Kernel.Env
open scoped TensorProduct DirectSum GradedTensorProduct BigOperators

set_option backward.isDefEq.respectTransparency false

local instance (priority := high) edAlgModHigh {R : Type 0} [CommRing R]
    (A : DifferentialGradedAlgebra.{0, 0} R) : Module R A.A := A.isAlg.toModule

local instance (priority := high) edModModHigh {R : Type 0} [CommRing R]
    {A : DifferentialGradedAlgebra.{0, 0} R} (M : DifferentialGradedModule.{0, 0, 0} A) :
    Module R M.M := M.module

local instance (priority := high) edModRModHigh {R : Type 0} [CommRing R]
    {A : DifferentialGradedAlgebra.{0, 0} R} (M : DifferentialGradedModule.{0, 0, 0} A) :
    Module A.Aᵐᵒᵖ M.M := M.rmodule

/-! ## Section 1: Grading, `envSwapLin`, and `TwistEnd.single` helpers -/

section BasicHelpers

variable {R : Type} [CommRing R]

/-- Dependent induction on homogeneous elements of `Env.E A` of degree `d`. -/
@[elab_as_elim]
lemma ed_induction_pt_mem (A : DifferentialGradedAlgebra.{0, 0} R) {d : ℤ}
    {P : (e : (E A).A) → e ∈ (E A).grading d → Prop}
    (h0 : P 0 (Submodule.zero_mem _))
    (hadd : ∀ x y hx hy, P x hx → P y hy → P (x + y) (add_mem hx hy))
    (hsmul : ∀ (c : R) x hx, P x hx → P (c • x) (Submodule.smul_mem _ c hx))
    (hpt : ∀ (p q : ℤ) (r s : A.A) (hr : r ∈ A.grading p) (hs : s ∈ A.grading q) (hpq : p + q = d),
      P (pt A r s) (hpq ▸ pt_mem A hr hs))
    {e : (E A).A} (he : e ∈ (E A).grading d) : P e he := by
  change e ∈ DifferentialGradedAlgebra.tensorProductGrading (oppAlgebra A) A d at he
  refine Submodule.span_induction (p := fun z hz ↦ P z hz) ?_ h0
    (fun z₁ z₂ hz₁ hz₂ h₁ h₂ ↦ hadd z₁ z₂ hz₁ hz₂ h₁ h₂)
    (fun c z hz h ↦ hsmul c z hz h) he
  rintro _ ⟨p, q, r', s, hr', hs, hpq, rfl⟩
  obtain ⟨r, rfl⟩ := (lo A).surjective r'
  have hr : r ∈ A.grading p := by
    have := ((opposite R A).mem_grading_iff p (lo A r)).mp hr'
    rwa [equiv_lo] at this
  exact hpt p q r s hr hs hpq

@[elab_as_elim]
lemma ed_induction_pt_mem_mat {U : DifferentialGradedAlgebra.{0, 0} R}
    {α : Type} [Fintype α] [DecidableEq α] (data : TwistCol.Data U α) {d : ℤ}
    {P : (e : (E (TwistEnd.dga data)).A) → e ∈ (E (TwistEnd.dga data)).grading d → Prop}
    (h0 : P 0 (Submodule.zero_mem _))
    (hadd : ∀ x y hx hy, P x hx → P y hy → P (x + y) (add_mem hx hy))
    (hsmul : ∀ (c : R) x hx, P x hx → P (c • x) (Submodule.smul_mem _ c hx))
    (hpt : ∀ (p q : ℤ) (r s : TwistEnd.Mat data) (hr : r ∈ (TwistEnd.dga data).grading p)
      (hs : s ∈ (TwistEnd.dga data).grading q) (hpq : p + q = d),
      P (pt (TwistEnd.dga data) r s) (hpq ▸ pt_mem (TwistEnd.dga data) hr hs))
    {e : (E (TwistEnd.dga data)).A} (he : e ∈ (E (TwistEnd.dga data)).grading d) : P e he :=
  ed_induction_pt_mem (TwistEnd.dga data) h0 hadd hsmul hpt he

lemma ed_envMap_envSwapLin {A B : DifferentialGradedAlgebra.{0, 0} R} (φ : A.Hom B) (e : (E A).A) :
    (envMap φ).toAlgebraHom (envSwapLin A e) = envSwapLin B ((envMap φ).toAlgebraHom e) := by
  induction e using induction_pt A with
  | h0 => simp [map_zero]
  | hadd x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | hpt p q r s hr hs =>
    rw [envSwapLin_pt A hr hs, map_zsmul, dlp_envMap_pt, dlp_envMap_pt,
      envSwapLin_pt B (φ.map_grading p r hr) (φ.map_grading q s hs)]

lemma ed_bimDual_f (A : DifferentialGradedAlgebra.{0, 0} R) {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : TwistCol.Data (E A) ι) (i : ι) :
    (bimDualData A T).f i = envSwapLin A (T.f i) := by
  change envSwapLin A ((rev (E A)).symm (rev (E A) (T.f i))) = _
  rw [LinearEquiv.symm_apply_apply]

lemma ed_bimDual_δ (A : DifferentialGradedAlgebra.{0, 0} R) {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : TwistCol.Data (E A) ι) (i j : ι) :
    (bimDualData A T).δ i j =
      -(((T.deg i * (1 + T.deg j)).negOnePow : ℤ) • envSwapLin A (T.δ j i)) := by
  change envSwapLin A ((rev (E A)).symm
    (-(((T.deg i * (1 + T.deg j)).negOnePow : ℤ) • rev (E A) (T.δ j i)))) = _
  rw [map_neg, map_zsmul, LinearEquiv.symm_apply_apply, map_neg, map_zsmul]

lemma ed_bimLMul_twistCol {U : DifferentialGradedAlgebra.{0, 0} R} {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : TwistCol.Data (E U) ι) {p q : ℤ} {u : U.A} (hu : u ∈ U.grading p)
    (x : (TwistCol.module T).M) (i : ι) :
    TwistCol.ent T (bimLMul (TwistCol.module T) q u x) i =
      ((q * p).negOnePow : ℤ) • (TwistCol.ent T x i * pt U u 1) := by
  rw [bimLMul_of_mem _ hu, TwistCol.ent_zsmul, Pi.smul_apply, TwistCol.ent_smul]

lemma ed_bimRMul_twistCol {U : DifferentialGradedAlgebra.{0, 0} R} {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : TwistCol.Data (E U) ι) (x : (TwistCol.module T).M) (v : U.A) (i : ι) :
    TwistCol.ent T (bimRMul (TwistCol.module T) x v) i =
      TwistCol.ent T x i * pt U 1 v :=
  TwistCol.ent_smul _ _ _ _

lemma ed_te_val_single {U : DifferentialGradedAlgebra.{0, 0} R}
    {α : Type} [Fintype α] [DecidableEq α] (data : TwistCol.Data U α)
    (j i a b : α) (r : U.A) :
    TwistEnd.val data (TwistEnd.single data j i r) a b =
      if a = j ∧ b = i then data.f j * r * data.f i else 0 := rfl

lemma ed_te_single_zero {U : DifferentialGradedAlgebra.{0, 0} R}
    {α : Type} [Fintype α] [DecidableEq α] (data : TwistCol.Data U α) (j i : α) :
    TwistEnd.single data j i 0 = 0 :=
  TwistEnd.ext data fun a b ↦ by
    rw [ed_te_val_single, mul_zero, zero_mul, ite_self]; rfl

lemma ed_te_single_add {U : DifferentialGradedAlgebra.{0, 0} R}
    {α : Type} [Fintype α] [DecidableEq α] (data : TwistCol.Data U α) (j i : α) (r s : U.A) :
    TwistEnd.single data j i (r + s) = TwistEnd.single data j i r + TwistEnd.single data j i s :=
  TwistEnd.ext data fun a b ↦ by
    change (if a = j ∧ b = i then data.f j * (r + s) * data.f i else 0) =
      (if a = j ∧ b = i then data.f j * r * data.f i else 0) +
      (if a = j ∧ b = i then data.f j * s * data.f i else 0)
    split_ifs <;> simp [mul_add, add_mul]

lemma ed_te_single_smul {U : DifferentialGradedAlgebra.{0, 0} R}
    {α : Type} [Fintype α] [DecidableEq α] (data : TwistCol.Data U α) (j i : α) (c : R) (r : U.A) :
    TwistEnd.single data j i (c • r) = c • TwistEnd.single data j i r :=
  TwistEnd.ext data fun a b ↦ by
    change (if a = j ∧ b = i then data.f j * (c • r) * data.f i else 0) =
      c • (if a = j ∧ b = i then data.f j * r * data.f i else 0)
    split_ifs
    · rw [mul_smul_comm, smul_mul_assoc]
    · simp

lemma ed_te_single_zsmul {U : DifferentialGradedAlgebra.{0, 0} R}
    {α : Type} [Fintype α] [DecidableEq α] (data : TwistCol.Data U α) (j i : α) (c : ℤ) (r : U.A) :
    TwistEnd.single data j i (c • r) = c • TwistEnd.single data j i r :=
  TwistEnd.ext data fun a b ↦ by
    change (if a = j ∧ b = i then data.f j * (c • r) * data.f i else 0) =
      c • (if a = j ∧ b = i then data.f j * r * data.f i else 0)
    split_ifs
    · rw [mul_smul_comm, smul_mul_assoc]
    · simp

lemma ed_te_val_sum {U : DifferentialGradedAlgebra.{0, 0} R}
    {α β : Type} [Fintype α] [DecidableEq α] (data : TwistCol.Data U α)
    (s : Finset β) (F : β → TwistEnd.Mat data) (a b : α) :
    TwistEnd.val data (∑ k ∈ s, F k) a b = ∑ k ∈ s, TwistEnd.val data (F k) a b := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx]; exact congrArg (_ + ·) ih

lemma ed_ent_sub {U : DifferentialGradedAlgebra.{0, 0} R} {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : TwistCol.Data (E U) ι) (x y : (TwistCol.module T).M) (i : ι) :
    TwistCol.ent T (x - y) i = TwistCol.ent T x i - TwistCol.ent T y i := rfl

lemma ed_te_single_mul_single {U : DifferentialGradedAlgebra.{0, 0} R}
    {α : Type} [Fintype α] [DecidableEq α] (data : TwistCol.Data U α)
    (j i i' l : α) (r s : U.A) :
    TwistEnd.single data j i r * TwistEnd.single data i' l s =
      if i = i' then TwistEnd.single data j l (r * data.f i * s) else 0 :=
  TwistEnd.ext data fun a b ↦ by
    change ∑ k, (if a = j ∧ k = i then data.f j * r * data.f i else 0) *
      (if k = i' ∧ b = l then data.f i' * s * data.f l else 0) = _
    rw [Finset.sum_eq_single i (fun k _ hk ↦ by rw [ite_eq_right (fun h ↦ hk h.2), zero_mul]) (by simp)]
    by_cases hii : i = i'
    · subst hii; rw [ite_eq_left rfl, ed_te_val_single]
      by_cases haj : a = j <;> by_cases hbl : b = l
      · subst haj; subst hbl
        simp only [and_self, ite_true, ← mul_assoc]
        rw [mul_assoc (data.f a * r) (data.f i), data.f_idem]
      · simp [haj, hbl]
      · simp [haj, hbl]
      · simp [haj, hbl]
    · rw [ite_eq_right hii]
      rw [show (if i = i' ∧ b = l then data.f i' * s * data.f l else 0) = 0 from ite_eq_right (fun h ↦ hii h.1),
        mul_zero]; rfl

lemma ed_te_mul_single_sum {U : DifferentialGradedAlgebra.{0, 0} R}
    {α : Type} [Fintype α] [DecidableEq α] (data : TwistCol.Data U α)
    (P : TwistEnd.Mat data) (c b : α) (r : U.A) :
    P * TwistEnd.single data c b r =
      ∑ c' : α, TwistEnd.single data c' b (TwistEnd.val data P c' c * r) :=
  TwistEnd.ext data fun a d ↦ by
    rw [ed_te_val_sum, Finset.sum_eq_single a (fun c' _ hc' ↦ by
      rw [ed_te_val_single, ite_eq_right (fun h ↦ hc' h.1.symm)]) (by simp), ed_te_val_single]
    change ∑ k, TwistEnd.val data P a k *
      (if k = c ∧ d = b then data.f c * r * data.f b else 0) = _
    rw [Finset.sum_eq_single c (fun k _ hk ↦ by rw [ite_eq_right (fun h ↦ hk h.1), mul_zero]) (by simp)]
    by_cases hdb : d = b
    · subst hdb
      simp only [and_self, ite_true, ← mul_assoc, (P.cut a c).1, (P.cut a c).2]
    · simp [hdb]

lemma ed_te_single_mul_sum {U : DifferentialGradedAlgebra.{0, 0} R}
    {α : Type} [Fintype α] [DecidableEq α] (data : TwistCol.Data U α)
    (a d : α) (r : U.A) (Q : TwistEnd.Mat data) :
    TwistEnd.single data a d r * Q =
      ∑ d' : α, TwistEnd.single data a d' (r * TwistEnd.val data Q d d') :=
  TwistEnd.ext data fun c b ↦ by
    rw [ed_te_val_sum, Finset.sum_eq_single b (fun d' _ hd' ↦ by
      rw [ed_te_val_single, ite_eq_right (fun h ↦ hd' h.2.symm)]) (by simp), ed_te_val_single]
    change ∑ k, (if c = a ∧ k = d then data.f a * r * data.f d else 0) *
      TwistEnd.val data Q k b = _
    rw [Finset.sum_eq_single d (fun k _ hk ↦ by rw [ite_eq_right (fun h ↦ hk h.2), zero_mul]) (by simp)]
    by_cases hca : c = a
    · subst hca
      simp only [and_self, ite_true, mul_assoc, (Q.cut d b).1, (Q.cut d b).2]
    · simp [hca]

lemma ed_te_single_d {U : DifferentialGradedAlgebra.{0, 0} R}
    {α : Type} [Fintype α] [DecidableEq α] (data : TwistCol.Data U α)
    (j i : α) {q : ℤ} {r : U.A} (hr : r ∈ U.grading q) :
    (TwistEnd.dga data).d (TwistEnd.single data j i r) =
      (∑ c : α, TwistEnd.single data c i (data.δ c j * r)) +
      ((data.deg j).negOnePow : ℤ) • TwistEnd.single data j i (U.d r) -
      ((q - data.deg i + data.deg j).negOnePow : ℤ) •
        ∑ d : α, TwistEnd.single data j d (r * data.δ i d) := by
  have hm := TwistEnd.single_mem data j i hr
  refine TwistEnd.ext data fun a b ↦ ?_
  change TwistEnd.val data (TwistEnd.dLin data (TwistEnd.single data j i r)) a b = _
  rw [TwistEnd.val_dLin_homog data hm a b]
  have hrhs : TwistEnd.val data
      ((∑ c : α, TwistEnd.single data c i (data.δ c j * r)) +
        ((data.deg j).negOnePow : ℤ) • TwistEnd.single data j i (U.d r) -
        ((q - data.deg i + data.deg j).negOnePow : ℤ) •
          ∑ d : α, TwistEnd.single data j d (r * data.δ i d)) a b =
      (∑ c : α, TwistEnd.val data (TwistEnd.single data c i (data.δ c j * r)) a b) +
      ((data.deg j).negOnePow : ℤ) • TwistEnd.val data (TwistEnd.single data j i (U.d r)) a b -
      ((q - data.deg i + data.deg j).negOnePow : ℤ) •
        ∑ d : α, TwistEnd.val data (TwistEnd.single data j d (r * data.δ i d)) a b := by
    change TwistEnd.val data (∑ c : α, _) a b + TwistEnd.val data _ a b - TwistEnd.val data _ a b = _
    rw [ed_te_val_sum, dlp_twistEnd_val_zsmul, dlp_twistEnd_val_zsmul, ed_te_val_sum]
  rw [hrhs]
  refine congrArg₂ (· - ·) (congrArg₂ (· + ·) ?_ ?_) (congrArg _ ?_)
  · rw [Finset.sum_eq_single j (fun k _ hk ↦ by
        rw [ed_te_val_single, ite_eq_right (fun h ↦ hk h.1), mul_zero]) (by simp),
      Finset.sum_eq_single a (fun c _ hc ↦ by
        rw [ed_te_val_single, ite_eq_right (fun h ↦ hc h.1.symm)]) (by simp),
      ed_te_val_single, ed_te_val_single]
    by_cases hbi : b = i
    · subst hbi; simp only [and_self, ite_true, ← mul_assoc, data.δ_right, data.δ_left]
    · simp [hbi]
  · rw [ed_te_val_single, ed_te_val_single]
    by_cases h : a = j ∧ b = i
    · rcases h with ⟨rfl, rfl⟩
      simp only [and_self, ite_true, TwistCol.sgn]
      congr 1
      have hfr : data.f a * r ∈ U.grading q := by
        simpa using SetLike.mul_mem_graded (data.f_mem a) hr
      rw [U.leibniz q 0 _ _ hfr (data.f_mem b), data.f_d, mul_zero, smul_zero, add_zero,
        U.leibniz 0 q _ _ (data.f_mem a) hr, data.f_d, zero_mul, zero_add,
        Int.negOnePow_zero, Units.val_one, one_zsmul]
    · rw [ite_eq_right h, ite_eq_right h, map_zero, smul_zero, smul_zero]
  · rw [Finset.sum_eq_single i (fun k _ hk ↦ by
        rw [ed_te_val_single, ite_eq_right (fun h ↦ hk h.2), zero_mul]) (by simp),
      Finset.sum_eq_single b (fun d _ hd ↦ by
        rw [ed_te_val_single, ite_eq_right (fun h ↦ hd h.2.symm)]) (by simp),
      ed_te_val_single, ed_te_val_single]
    by_cases haj : a = j
    · subst haj; simp only [and_self, ite_true, mul_assoc, data.δ_left, data.δ_right]
    · simp [haj]

end BasicHelpers

/-! ## Section 2: Packaged `TwistBim.envAct` and degree-`0` action lemmas -/

section TwistBimAct

variable {R : Type} [CommRing R] {U : DifferentialGradedAlgebra.{0, 0} R}
  {α : Type} [Fintype α] [DecidableEq α]
  (data : TwistCol.Data U α) (M : DifferentialGradedModule.{0, 0, 0} (E U))

/-- Packaged homogeneous enveloping action `TwistBim data M m → TwistBim data M (m + d)`. -/
def TwistBim.envAct {m d : ℤ} (X : TwistBim data M m) {e : (E (TwistEnd.dga data)).A}
    (he : e ∈ (E (TwistEnd.dga data)).grading d) : TwistBim data M (m + d) where
  val j l := TwistBim.envActEntry data M X j l e
  mem j l := by
    refine ed_induction_pt_mem_mat data
      (by rw [map_zero]; exact Submodule.zero_mem _)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact add_mem h₁ h₂)
      (fun c _ _ hz ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hz)
      (fun p q P Q hP hQ hpq ↦ ?_) he
    rw [TwistBim.envActEntry_pt, tw_of_mem _ m hP]
    refine Submodule.sum_mem _ fun a _ ↦ Submodule.sum_mem _ fun b _ ↦ ?_
    rw [dlp_twistEnd_val_zsmul, bimLMul_zsmul_left, bimRMul_zsmul_left]
    refine zsmul_mem ?_ _
    have hm := bimRMul_mem M (bimLMul_mem M (hP j a) (X.mem a b)) (hQ b l)
    convert hm using 2; omega
  cut j l := by
    clear he
    induction e using induction_pt (TwistEnd.dga data) with
    | h0 => simp [map_zero, smul_zero]
    | hadd _ _ h₁ h₂ => rw [map_add, smul_add, h₁, h₂]
    | hpt _ _ P Q hP _ =>
      rw [TwistBim.envActEntry_pt, tw_of_mem _ m hP, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [pt_deg0_smul_eq M _ (data.f_mem j), bimLMul_rmul_deg0_left M _ (data.f_mem j),
        bimLMul_assoc_deg0_left M _ (data.f_mem j), dlp_twistEnd_val_zsmul,
        mul_smul_comm, (P.cut j a).1, bimRMul_assoc, (Q.cut b l).2]

lemma TwistBim.val_sum {m : ℤ} {ι : Type*} (s : Finset ι)
    (F : ι → TwistBim data M m) (j l : α) :
    (∑ r ∈ s, F r).val j l = ∑ r ∈ s, (F r).val j l := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, TwistBim.val_add, ih]

lemma TwistBim.d_sum_val {m : ℤ} {ι : Type*} (s : Finset ι)
    (F : ι → TwistBim data M m) (j l : α) :
    (TwistBim.d (∑ r ∈ s, F r)).val j l = ∑ r ∈ s, (TwistBim.d (F r)).val j l := by
  classical
  have aux : ∀ t : Finset ι,
      (TwistBim.dLin (data := data) (M := M) m (t.sum F)).val j l =
        t.sum fun r ↦ (TwistBim.dLin (data := data) (M := M) m (F r)).val j l := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => rw [Finset.sum_empty, map_zero, Finset.sum_empty]; rfl
    | insert a t ha ih => rw [Finset.sum_insert ha, map_add, TwistBim.val_add, ih, Finset.sum_insert ha]
  exact aux s

lemma TwistBim.envActEntry_sum {m : ℤ} {ι : Type*} (s : Finset ι)
    (F : ι → TwistBim data M m) (j l : α) (e : (E (TwistEnd.dga data)).A) :
    TwistBim.envActEntry data M (∑ r ∈ s, F r) j l e =
      ∑ r ∈ s, TwistBim.envActEntry data M (F r) j l e := by
  induction e using induction_pt (TwistEnd.dga data) with
  | h0 => simp [map_zero]
  | hadd e₁ e₂ h₁ h₂ => simp only [map_add, h₁, h₂, Finset.sum_add_distrib]
  | hpt _ _ P Q _ _ =>
    simp only [TwistBim.envActEntry_pt]
    simp_rw [TwistBim.val_sum data M s F, bimLMul_sum_right, bimRMul_sum_left]
    calc ∑ a : α, ∑ b : α, ∑ r ∈ s,
          bimRMul M (bimLMul M (m + data.deg b - data.deg a) (TwistEnd.val data (tw (TwistEnd.dga data) m P) j a) ((F r).val a b)) (TwistEnd.val data Q b l)
        = ∑ a : α, ∑ r ∈ s, ∑ b : α, _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ r ∈ s, ∑ a : α, ∑ b : α, _ := Finset.sum_comm

lemma TwistBim.envActEntry_castDeg {m₁ m₂ : ℤ} (h : m₁ = m₂) (X : TwistBim data M m₁)
    (j l : α) (e : (E (TwistEnd.dga data)).A) :
    TwistBim.envActEntry data M (TwistBim.castDeg h X) j l e =
      TwistBim.envActEntry data M X j l e := by
  subst h; rfl

lemma TwistBim.lmul0_rmul0_eq_envAct {m : ℤ} (X : TwistBim data M m)
    {P Q : (TwistEnd.dga data).A} (hP : P ∈ (TwistEnd.dga data).grading 0)
    (hQ : Q ∈ (TwistEnd.dga data).grading 0) (j l : α) :
    (TwistBim.lmul0 data M hP (TwistBim.rmul0 data M X hQ)).val j l =
      TwistBim.envActEntry data M X j l (pt (TwistEnd.dga data) P Q) := by
  rw [TwistBim.envActEntry_pt, tw_of_mem _ m hP, zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul]
  dsimp only [TwistBim.lmul0, TwistBim.rmul0]
  simp_rw [bimLMul_sum_right]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have h := bimLMul_rmul M (q := m + data.deg b - data.deg a) (hP j a) (hQ b l) (X.val a b)
  convert h using 2; ring

lemma TwistBim.lmul0_idem {m : ℤ} (X : TwistBim data M m) {P : (TwistEnd.dga data).A}
    (hP : P ∈ (TwistEnd.dga data).grading 0) (hP2 : P * P = P) :
    TwistBim.lmul0 data M hP (TwistBim.lmul0 data M hP X) = TwistBim.lmul0 data M hP X :=
  TwistBim.ext fun j l ↦ by
    dsimp only [TwistBim.lmul0]
    simp_rw [bimLMul_sum_right]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hi : ∀ i, bimLMul M (m + data.deg l - data.deg i) (TwistEnd.val data P j i)
        (bimLMul M (m + data.deg l - data.deg a) (TwistEnd.val data P i a) (X.val a l)) =
        bimLMul M (m + data.deg l - data.deg a) (TwistEnd.val data P j i * TwistEnd.val data P i a) (X.val a l) :=
      fun i ↦ by
        have h := bimLMul_assoc M (q := m + data.deg l - data.deg a) (hP j i) (hP i a) (X.val a l)
        convert h using 2; ring
    rw [Finset.sum_congr rfl fun i _ ↦ hi i, ← bimLMul_sum_left]
    exact congrArg (bimLMul M _ · _) (congrArg (fun Z : TwistEnd.Mat data ↦ TwistEnd.val data Z j a) hP2)

lemma TwistBim.rmul0_idem {m : ℤ} (X : TwistBim data M m) {Q : (TwistEnd.dga data).A}
    (hQ : Q ∈ (TwistEnd.dga data).grading 0) (hQ2 : Q * Q = Q) :
    TwistBim.rmul0 data M (TwistBim.rmul0 data M X hQ) hQ = TwistBim.rmul0 data M X hQ :=
  TwistBim.ext fun j l ↦ by
    dsimp only [TwistBim.rmul0]
    simp_rw [bimRMul_sum_left, bimRMul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← bimRMul_sum_right]
    exact congrArg (bimRMul M _) (congrArg (fun Z : TwistEnd.Mat data ↦ TwistEnd.val data Z b l) hQ2)

lemma TwistBim.lmul0_rmul0_comm {m : ℤ} (X : TwistBim data M m)
    {P Q : (TwistEnd.dga data).A} (hP : P ∈ (TwistEnd.dga data).grading 0)
    (hQ : Q ∈ (TwistEnd.dga data).grading 0) :
    TwistBim.rmul0 data M (TwistBim.lmul0 data M hP X) hQ =
      TwistBim.lmul0 data M hP (TwistBim.rmul0 data M X hQ) :=
  TwistBim.ext fun j l ↦ by
    dsimp only [TwistBim.lmul0, TwistBim.rmul0]
    simp_rw [bimRMul_sum_left, bimLMul_sum_right]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    have h := (bimLMul_rmul M (q := m + data.deg b - data.deg a) (hP j a) (hQ b l) (X.val a b)).symm
    convert h using 2; ring

lemma TwistBim.lmul0_d {m : ℤ} (X : TwistBim data M m) {P : (TwistEnd.dga data).A}
    (hP : P ∈ (TwistEnd.dga data).grading 0) (hdP : (TwistEnd.dga data).d P = 0) :
    TwistBim.d (TwistBim.lmul0 data M hP X) = TwistBim.lmul0 data M hP (TwistBim.d X) :=
  TwistBim.ext fun j l ↦ by
    dsimp only [TwistBim.d, TwistBim.lmul0]
    simp_rw [bimLMul_sum_right, map_sum, Finset.smul_sum, bimRMul_sum_left,
      dlp_bimLMul_sub_right, bimLMul_add_right, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      bimLMul_sum_right, bimLMul_zsmul_right, ← Finset.smul_sum]
    have hP0 : ∀ a, ∑ i, data.δ j i * TwistEnd.val data P i a +
        TwistCol.sgn data j • U.d (TwistEnd.val data P j a) -
        ∑ i, TwistEnd.val data P j i * data.δ i a = 0 := fun a ↦ by
      have h := TwistEnd.val_dLin_homog data hP j a
      rw [show TwistEnd.dLin data P = (TwistEnd.dga data).d P from rfl, hdP,
        Int.negOnePow_zero, Units.val_one, one_zsmul] at h
      exact h.symm
    have h1 : (∑ i, ∑ a, bimLMul M (m + data.deg l - data.deg i) (data.δ j i)
        (bimLMul M (m + data.deg l - data.deg a) (TwistEnd.val data P i a) (X.val a l))) =
        ∑ a, bimLMul M (m + data.deg l - data.deg a) (∑ i, data.δ j i * TwistEnd.val data P i a) (X.val a l) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [bimLMul_sum_left]
      exact Finset.sum_congr rfl fun i _ ↦ by
        have h := bimLMul_assoc M (q := m + data.deg l - data.deg a) (data.δ_mem j i) (hP i a) (X.val a l)
        convert h using 2; ring
    have h2 : ∀ a, TwistCol.sgn data j • M.d (bimLMul M _ (TwistEnd.val data P j a) (X.val a l)) =
        bimLMul M (m + data.deg l - data.deg a) (TwistCol.sgn data j • U.d (TwistEnd.val data P j a)) (X.val a l) +
        TwistCol.sgn data a • bimLMul M (m + 1 + data.deg l - data.deg a) (TwistEnd.val data P j a) (M.d (X.val a l)) := fun a ↦ by
      rw [bimLMul_d M (hP j a) (X.mem a l), smul_add, bimLMul_zsmul_left, smul_smul]
      refine congrArg₂ (· + ·) rfl ?_
      have hs : (TwistCol.sgn data j : ℤ) * (((0 + data.deg a - data.deg j).negOnePow : ℤ)) =
          TwistCol.sgn data a := by
        simp only [TwistCol.sgn, ← Units.val_mul, ← Int.negOnePow_add]
        exact dlp_negOnePow_eq ⟨0, by ring⟩
      have hd : m + data.deg l - data.deg a + 1 = m + 1 + data.deg l - data.deg a := by ring
      rw [hs, hd]
    have h3 : (∑ i, ∑ a, bimLMul M (m + 1 + data.deg l - data.deg i) (TwistEnd.val data P j i)
        (bimLMul M (m + data.deg l - data.deg a) (data.δ i a) (X.val a l))) =
        ∑ a, bimLMul M (m + data.deg l - data.deg a) (∑ i, TwistEnd.val data P j i * data.δ i a) (X.val a l) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [bimLMul_sum_left]
      exact Finset.sum_congr rfl fun i _ ↦ by
        have h := bimLMul_assoc M (q := m + data.deg l - data.deg a) (hP j i) (data.δ_mem i a) (X.val a l)
        convert h using 2; ring
    have h4 : (∑ i, ∑ a, bimRMul M (bimLMul M (m + data.deg i - data.deg a) (TwistEnd.val data P j a) (X.val a i)) (data.δ i l)) =
        ∑ a, ∑ i, bimLMul M (m + 1 + data.deg l - data.deg a) (TwistEnd.val data P j a) (bimRMul M (X.val a i) (data.δ i l)) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i _ ↦ by
        have h := (bimLMul_rmul M (q := m + data.deg i - data.deg a) (hP j a) (data.δ_mem i l) (X.val a i)).symm
        convert h using 2; ring
    have hcomb : (∑ a, bimLMul M (m + data.deg l - data.deg a) (∑ i, data.δ j i * TwistEnd.val data P i a) (X.val a l)) +
        (∑ a, bimLMul M (m + data.deg l - data.deg a) (TwistCol.sgn data j • U.d (TwistEnd.val data P j a)) (X.val a l)) -
        (∑ a, bimLMul M (m + data.deg l - data.deg a) (∑ i, TwistEnd.val data P j i * data.δ i a) (X.val a l)) = 0 := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_eq_zero fun a _ ↦ by
        rw [← bimLMul_add_left, ← dlp_bimLMul_sub_left, hP0 a, bimLMul_zero_left]
    have hL2 : TwistCol.sgn data j • ∑ a : α, M.d (bimLMul M (m + data.deg l - data.deg a) (TwistEnd.val data P j a) (X.val a l)) =
        ∑ a : α, TwistCol.sgn data j • M.d (bimLMul M (m + data.deg l - data.deg a) (TwistEnd.val data P j a) (X.val a l)) := Finset.smul_sum
    have hL3 : ∀ i : α, bimRMul M (∑ a : α, bimLMul M (m + data.deg i - data.deg a) (TwistEnd.val data P j a) (X.val a i)) (data.δ i l) =
        ∑ a : α, bimRMul M (bimLMul M (m + data.deg i - data.deg a) (TwistEnd.val data P j a) (X.val a i)) (data.δ i l) := fun _ ↦ bimRMul_sum_left M _ _ _
    have hR : ∀ i : α, bimLMul M (m + 1 + data.deg l - data.deg i) (TwistEnd.val data P j i)
        ((∑ a : α, bimLMul M (m + data.deg l - data.deg a) (data.δ i a) (X.val a l)) +
          TwistCol.sgn data i • M.d (X.val i l) -
          (m.negOnePow : ℤ) • ∑ a : α, bimRMul M (X.val i a) (data.δ a l)) =
        (∑ a : α, bimLMul M (m + 1 + data.deg l - data.deg i) (TwistEnd.val data P j i) (bimLMul M (m + data.deg l - data.deg a) (data.δ i a) (X.val a l))) +
          TwistCol.sgn data i • bimLMul M (m + 1 + data.deg l - data.deg i) (TwistEnd.val data P j i) (M.d (X.val i l)) -
          (m.negOnePow : ℤ) • ∑ a : α, bimLMul M (m + 1 + data.deg l - data.deg i) (TwistEnd.val data P j i) (bimRMul M (X.val i a) (data.δ a l)) := fun i ↦ by
      rw [dlp_bimLMul_sub_right, bimLMul_add_right, bimLMul_sum_right, bimLMul_zsmul_right, bimLMul_zsmul_right, bimLMul_sum_right]
    rw [h1, hL2, Finset.sum_congr rfl fun a _ ↦ h2 a, Finset.sum_add_distrib, h4, h3]
    exact sub_eq_zero.mp (by rw [← hcomb]; abel)

lemma TwistBim.rmul0_d {m : ℤ} (X : TwistBim data M m) {Q : (TwistEnd.dga data).A}
    (hQ : Q ∈ (TwistEnd.dga data).grading 0) (hdQ : (TwistEnd.dga data).d Q = 0) :
    TwistBim.d (TwistBim.rmul0 data M X hQ) = TwistBim.rmul0 data M (TwistBim.d X) hQ :=
  TwistBim.ext fun j l ↦ by
    dsimp only [TwistBim.d, TwistBim.rmul0]
    simp_rw [bimLMul_sum_right, map_sum, Finset.smul_sum, bimRMul_sum_left,
      dlp_bimRMul_sub_left, bimRMul_add_left, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      bimRMul_zsmul_left, ← Finset.smul_sum]
    have hQ0 : ∀ b, ∑ i, data.δ b i * TwistEnd.val data Q i l +
        TwistCol.sgn data b • U.d (TwistEnd.val data Q b l) -
        ∑ i, TwistEnd.val data Q b i * data.δ i l = 0 := fun b ↦ by
      have h := TwistEnd.val_dLin_homog data hQ b l
      rw [show TwistEnd.dLin data Q = (TwistEnd.dga data).d Q from rfl, hdQ,
        Int.negOnePow_zero, Units.val_one, one_zsmul] at h
      exact h.symm
    have h1 : (∑ i, ∑ b, bimLMul M (m + data.deg l - data.deg i) (data.δ j i)
        (bimRMul M (X.val i b) (TwistEnd.val data Q b l))) =
        ∑ b, ∑ i, bimRMul M (bimLMul M (m + data.deg b - data.deg i) (data.δ j i) (X.val i b)) (TwistEnd.val data Q b l) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun i _ ↦ by
        have h := bimLMul_rmul M (q := m + data.deg b - data.deg i) (data.δ_mem j i) (hQ b l) (X.val i b)
        convert h using 2; ring
    have h2 : ∀ b, TwistCol.sgn data j • M.d (bimRMul M (X.val j b) (TwistEnd.val data Q b l)) =
        TwistCol.sgn data j • bimRMul M (M.d (X.val j b)) (TwistEnd.val data Q b l) +
        (m.negOnePow : ℤ) • bimRMul M (X.val j b) (TwistCol.sgn data b • U.d (TwistEnd.val data Q b l)) := fun b ↦ by
      rw [bimRMul_d M (X.mem j b) (hQ b l), smul_add, bimRMul_zsmul_right, smul_smul, smul_smul]
      refine congrArg₂ (· + ·) rfl (congrArg (· • _) ?_)
      simp only [TwistCol.sgn, ← Units.val_mul, ← Int.negOnePow_add]
      exact dlp_negOnePow_eq ⟨0, by ring⟩
    have h3 : (∑ i, ∑ b, bimRMul M (bimRMul M (X.val j b) (TwistEnd.val data Q b i)) (data.δ i l)) =
        ∑ b, bimRMul M (X.val j b) (∑ i, TwistEnd.val data Q b i * data.δ i l) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ ↦ by
        rw [bimRMul_sum_right]; exact Finset.sum_congr rfl fun i _ ↦ bimRMul_assoc M _ _ _
    have h4 : (∑ b, ∑ i, bimRMul M (bimRMul M (X.val j i) (data.δ i b)) (TwistEnd.val data Q b l)) =
        ∑ i, bimRMul M (X.val j i) (∑ b, data.δ i b * TwistEnd.val data Q b l) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [bimRMul_sum_right]; exact Finset.sum_congr rfl fun b _ ↦ bimRMul_assoc M _ _ _
    have hcomb : (∑ b, bimRMul M (X.val j b) (TwistCol.sgn data b • U.d (TwistEnd.val data Q b l))) -
        (∑ b, bimRMul M (X.val j b) (∑ i, TwistEnd.val data Q b i * data.δ i l)) +
        (∑ b, bimRMul M (X.val j b) (∑ i, data.δ b i * TwistEnd.val data Q i l)) = 0 := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun b _ ↦ by
        rw [← dlp_bimRMul_sub_right, ← bimRMul_add_right,
          show ∀ x y z : U.A, x - y + z = z + x - y from fun _ _ _ ↦ by abel,
          hQ0 b, bimRMul_zero_right]
    have hcomb' := congrArg ((m.negOnePow : ℤ) • ·) hcomb
    rw [smul_zero, smul_add, smul_sub] at hcomb'
    have hL2 : TwistCol.sgn data j • ∑ x : α, M.d (bimRMul M (X.val j x) (TwistEnd.val data Q x l)) =
        ∑ b : α, TwistCol.sgn data j • M.d (bimRMul M (X.val j b) (TwistEnd.val data Q b l)) := Finset.smul_sum
    have hR1 : ∀ x : α, bimRMul M (∑ i : α, bimLMul M (m + data.deg x - data.deg i) (data.δ j i) (X.val i x)) (TwistEnd.val data Q x l) =
        ∑ i : α, bimRMul M (bimLMul M (m + data.deg x - data.deg i) (data.δ j i) (X.val i x)) (TwistEnd.val data Q x l) := fun _ ↦ bimRMul_sum_left M _ _ _
    have hR3 : ∀ x : α, bimRMul M ((m.negOnePow : ℤ) • ∑ x₁ : α, bimRMul M (X.val j x₁) (data.δ x₁ x)) (TwistEnd.val data Q x l) =
        (m.negOnePow : ℤ) • ∑ x₁ : α, bimRMul M (bimRMul M (X.val j x₁) (data.δ x₁ x)) (TwistEnd.val data Q x l) := fun _ ↦ by
      rw [bimRMul_zsmul_left, bimRMul_sum_left]
    rw [h1, hL2, Finset.sum_congr rfl fun b _ ↦ h2 b, Finset.sum_add_distrib,
      h3, Finset.sum_congr rfl fun x _ ↦ hR1 x, Finset.sum_congr rfl fun x _ ↦ hR3 x]
    have hpull1 : ∑ x : α, TwistCol.sgn data j • bimRMul M (M.d (X.val j x)) (TwistEnd.val data Q x l) =
        TwistCol.sgn data j • ∑ x : α, bimRMul M (M.d (X.val j x)) (TwistEnd.val data Q x l) := Finset.smul_sum.symm
    have hpull2 : ∑ x : α, (m.negOnePow : ℤ) • bimRMul M (X.val j x) (TwistCol.sgn data x • U.d (TwistEnd.val data Q x l)) =
        (m.negOnePow : ℤ) • ∑ x : α, bimRMul M (X.val j x) (TwistCol.sgn data x • U.d (TwistEnd.val data Q x l)) := Finset.smul_sum.symm
    have hpull3 : ∑ x : α, (m.negOnePow : ℤ) • ∑ x₁ : α, bimRMul M (bimRMul M (X.val j x₁) (data.δ x₁ x)) (TwistEnd.val data Q x l) =
        (m.negOnePow : ℤ) • ∑ x : α, ∑ x₁ : α, bimRMul M (bimRMul M (X.val j x₁) (data.δ x₁ x)) (TwistEnd.val data Q x l) := Finset.smul_sum.symm
    rw [hpull1, hpull2, hpull3, h4]
    exact sub_eq_zero.mp (by rw [← hcomb']; abel)

lemma TwistBim.envActEntry_mul {m d₁ d₂ : ℤ} (X : TwistBim data M m)
    {e₁ e₂ : (E (TwistEnd.dga data)).A}
    (h₁ : e₁ ∈ (E (TwistEnd.dga data)).grading d₁)
    (h₂ : e₂ ∈ (E (TwistEnd.dga data)).grading d₂) (j l : α) :
    TwistBim.envActEntry data M (TwistBim.envAct data M X h₁) j l e₂ =
      TwistBim.envActEntry data M X j l (e₁ * e₂) := by
  refine ed_induction_pt_mem_mat data
    (by simp [map_zero])
    (fun _ _ _ _ ha hb ↦ by rw [mul_add, map_add, map_add, ha, hb])
    (fun c _ _ ha ↦ by rw [mul_smul_comm, map_smul, map_smul, ha])
    (fun p₂ q₂ P₂ Q₂ hP₂ hQ₂ _ ↦ ?_) h₂
  rw [TwistBim.envActEntry_pt, tw_of_mem _ (m + d₁) hP₂]
  simp_rw [dlp_twistEnd_val_zsmul, bimLMul_zsmul_left, bimRMul_zsmul_left, ← Finset.smul_sum]
  change (((p₂ * (m + d₁)).negOnePow : ℤ) • ∑ a, ∑ b,
    bimRMul M (bimLMul M _ (TwistEnd.val data P₂ j a)
      (TwistBim.envActEntry data M X a b e₁)) (TwistEnd.val data Q₂ b l)) = _
  refine ed_induction_pt_mem_mat data
    (by simp [map_zero, zero_mul, bimLMul_zero_right, bimRMul_zero_left])
    (fun _ _ _ _ ha hb ↦ by
      rw [add_mul, map_add, ← ha, ← hb, ← smul_add]
      congr 1
      simp_rw [map_add, bimLMul_add_right, bimRMul_add_left, Finset.sum_add_distrib])
    (fun c _ _ ha ↦ by
      rw [smul_mul_assoc, map_smul, ← ha, smul_comm]
      congr 1
      simp_rw [map_smul, bimLMul_smul_right, bimRMul_smul_left, ← Finset.smul_sum])
    (fun p₁ q₁ P₁ Q₁ hP₁ hQ₁ hpq₁ ↦ ?_) h₁
  have hP1v : ∀ a b, TwistBim.envActEntry data M X a b (pt (TwistEnd.dga data) P₁ Q₁) =
      ((p₁ * m).negOnePow : ℤ) • ∑ c, ∑ d,
        bimRMul M (bimLMul M (m + data.deg d - data.deg c) (TwistEnd.val data P₁ a c) (X.val c d))
          (TwistEnd.val data Q₁ d b) := fun a b ↦ by
    rw [TwistBim.envActEntry_pt, tw_of_mem _ m hP₁]
    simp_rw [dlp_twistEnd_val_zsmul, bimLMul_zsmul_left, bimRMul_zsmul_left, ← Finset.smul_sum]
  have hP₂₁ : ∀ c d, bimRMul M (bimLMul M (m + data.deg d - data.deg c)
        (TwistEnd.val data ((((p₂ + p₁) * m).negOnePow : ℤ) • (P₂ * P₁ : TwistEnd.Mat data)) j c) (X.val c d))
        (TwistEnd.val data (Q₁ * Q₂ : TwistEnd.Mat data) d l) =
      (((p₂ + p₁) * m).negOnePow : ℤ) • bimRMul M (bimLMul M (m + data.deg d - data.deg c)
        (∑ a, TwistEnd.val data P₂ j a * TwistEnd.val data P₁ a c) (X.val c d))
        (∑ b, TwistEnd.val data Q₁ d b * TwistEnd.val data Q₂ b l) := fun c d ↦ by
    rw [dlp_twistEnd_val_zsmul, bimLMul_zsmul_left, bimRMul_zsmul_left]; rfl
  rw [pt_mul _ hP₁ hQ₁ hP₂ hQ₂, Units.smul_def, map_zsmul, TwistBim.envActEntry_pt,
    tw_of_mem _ m (SetLike.mul_mem_graded hP₂ hP₁)]
  have hLHS : ((p₂ * (m + d₁)).negOnePow : ℤ) • ∑ a, ∑ b,
        bimRMul M (bimLMul M (m + d₁ + data.deg b - data.deg a) (TwistEnd.val data P₂ j a)
          (TwistBim.envActEntry data M X a b (pt _ P₁ Q₁))) (TwistEnd.val data Q₂ b l) =
      (((p₂ * (m + d₁)).negOnePow : ℤ) * ((p₁ * m).negOnePow : ℤ)) • ∑ a, ∑ b, ∑ c, ∑ d,
        bimRMul M (bimLMul M (m + d₁ + data.deg b - data.deg a) (TwistEnd.val data P₂ j a)
          (bimRMul M (bimLMul M (m + data.deg d - data.deg c) (TwistEnd.val data P₁ a c) (X.val c d))
            (TwistEnd.val data Q₁ d b))) (TwistEnd.val data Q₂ b l) := by
    rw [mul_smul]; congr 1
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hP1v a b, bimLMul_zsmul_right, bimRMul_zsmul_left, bimLMul_sum_right, bimRMul_sum_left]
    congr 1; exact Finset.sum_congr rfl fun c _ ↦ by rw [bimLMul_sum_right, bimRMul_sum_left]
  rw [hLHS, Finset.sum_congr rfl fun c _ ↦ (Finset.sum_congr rfl fun d _ ↦ hP₂₁ c d).trans Finset.smul_sum.symm,
    ← Finset.smul_sum, smul_smul]
  have hsgn : ((p₂ * (m + d₁)).negOnePow : ℤ) * ((p₁ * m).negOnePow : ℤ) =
      ((q₁ * p₂ + p₁ * p₂).negOnePow : ℤ) * (((p₂ + p₁) * m).negOnePow : ℤ) := by
    simp only [← Units.val_mul, ← Int.negOnePow_add]
    exact dlp_negOnePow_eq ⟨0, by rw [← hpq₁]; ring⟩
  rw [hsgn]; congr 1
  simp_rw [bimLMul_sum_left, bimRMul_sum_left, bimRMul_sum_right]
  have hL : ∀ (a b c d : α),
      bimRMul M (bimLMul M (m + d₁ + data.deg b - data.deg a) (TwistEnd.val data P₂ j a)
        (bimRMul M (bimLMul M (m + data.deg d - data.deg c) (TwistEnd.val data P₁ a c) (X.val c d))
          (TwistEnd.val data Q₁ d b))) (TwistEnd.val data Q₂ b l) =
      bimRMul M (bimLMul M (m + data.deg d - data.deg c)
        (TwistEnd.val data P₂ j a * TwistEnd.val data P₁ a c) (X.val c d))
        (TwistEnd.val data Q₁ d b * TwistEnd.val data Q₂ b l) := fun a b c d ↦ by
    have h1 := bimLMul_rmul M (q := m + p₁ + data.deg d - data.deg a) (hP₂ j a) (hQ₁ d b) (bimLMul M (m + data.deg d - data.deg c) (TwistEnd.val data P₁ a c) (X.val c d))
    rw [← bimRMul_assoc]
    congr 1
    have h1' : bimLMul M (m + d₁ + data.deg b - data.deg a) (TwistEnd.val data P₂ j a)
        (bimRMul M (bimLMul M (m + data.deg d - data.deg c) (TwistEnd.val data P₁ a c) (X.val c d))
          (TwistEnd.val data Q₁ d b)) =
        bimRMul M (bimLMul M (m + p₁ + data.deg d - data.deg a) (TwistEnd.val data P₂ j a)
          (bimLMul M (m + data.deg d - data.deg c) (TwistEnd.val data P₁ a c) (X.val c d)))
          (TwistEnd.val data Q₁ d b) := by
      convert h1 using 2; omega
    rw [h1']
    congr 1
    have h2 := bimLMul_assoc M (q := m + data.deg d - data.deg c) (hP₂ j a) (hP₁ a c) (X.val c d)
    convert h2 using 2; ring
  simp_rw [hL]
  let F : α → α → α → α → M.M := fun a b c d ↦
    bimRMul M (bimLMul M (m + data.deg d - data.deg c)
      (TwistEnd.val data P₂ j a * TwistEnd.val data P₁ a c) (X.val c d))
      (TwistEnd.val data Q₁ d b * TwistEnd.val data Q₂ b l)
  change ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d
  calc ∑ a, ∑ b, ∑ c, ∑ d, F a b c d
      = ∑ a, ∑ c, ∑ b, ∑ d, F a b c d := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, ∑ d, F a b c d := Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, F a b c d := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

set_option maxHeartbeats 400000 in
lemma TwistBim.envAct_d {m d : ℤ} (X : TwistBim data M m)
    {e : (E (TwistEnd.dga data)).A} (he : e ∈ (E (TwistEnd.dga data)).grading d) (j l : α) :
    (TwistBim.d (TwistBim.envAct data M X he)).val j l =
      TwistBim.envActEntry data M (TwistBim.d X) j l e +
      (m.negOnePow : ℤ) • TwistBim.envActEntry data M X j l ((E (TwistEnd.dga data)).d e) := by
  refine ed_induction_pt_mem_mat data
    (by
      dsimp only [TwistBim.d, TwistBim.envAct]
      simp [map_zero, bimLMul_zero_right, bimRMul_zero_left])
    (fun e₁ e₂ he₁ he₂ h₁ h₂ ↦ by
      have ha : TwistBim.envAct data M X (add_mem he₁ he₂) =
          TwistBim.envAct data M X he₁ + TwistBim.envAct data M X he₂ :=
        TwistBim.ext fun _ _ ↦ map_add _ _ _
      rw [ha, show TwistBim.d (TwistBim.envAct data M X he₁ + TwistBim.envAct data M X he₂) =
          TwistBim.d (TwistBim.envAct data M X he₁) + TwistBim.d (TwistBim.envAct data M X he₂) from
        map_add (TwistBim.dLin (data := data) (M := M) (m + d)) _ _,
        TwistBim.val_add, h₁, h₂, map_add, map_add, map_add, smul_add]
      abel)
    (fun c e₁ he₁ h₁ ↦ by
      have hs : TwistBim.envAct data M X (Submodule.smul_mem _ c he₁) =
          c • TwistBim.envAct data M X he₁ :=
        TwistBim.ext fun _ _ ↦ map_smul _ _ _
      rw [hs, show TwistBim.d (c • TwistBim.envAct data M X he₁) =
          c • TwistBim.d (TwistBim.envAct data M X he₁) from
        map_smul (TwistBim.dLin (data := data) (M := M) (m + d)) _ _,
        TwistBim.val_smul, h₁, map_smul, map_smul, map_smul, smul_add, smul_comm c])
    (fun p q P Q hP hQ hpq ↦ ?_) he
  have hact : ∀ (a b : α), (TwistBim.envAct data M X (hpq ▸ pt_mem _ hP hQ)).val a b =
      ((p * m).negOnePow : ℤ) • ∑ u, ∑ v,
        bimRMul M (bimLMul M (m + data.deg v - data.deg u) (TwistEnd.val data P a u) (X.val u v))
          (TwistEnd.val data Q v b) := fun a b ↦ by
    change TwistBim.envActEntry data M X a b (pt _ P Q) = _
    rw [TwistBim.envActEntry_pt, tw_of_mem _ m hP]
    simp_rw [dlp_twistEnd_val_zsmul, bimLMul_zsmul_left, bimRMul_zsmul_left, ← Finset.smul_sum]
  conv_lhs => dsimp only [TwistBim.d]
  conv_rhs => dsimp only [TwistBim.envAct]
  rw [Finset.sum_congr rfl fun i _ ↦ congrArg (bimLMul M _ _) (hact i l),
    hact j l,
    Finset.sum_congr rfl fun i _ ↦ congrArg (bimRMul M · _) (hact j i),
    pt_d _ hP, map_add,
    TwistBim.envActEntry_pt data M _ j l P Q,
    TwistBim.envActEntry_pt data M X j l ((TwistEnd.dga data).d P) Q,
    LinearMap.map_smul_of_tower (TwistBim.envActEntry data M X j l) (p.negOnePow : ℤ) _,
    TwistBim.envActEntry_pt data M X j l P ((TwistEnd.dga data).d Q),
    tw_of_mem _ (m + 1) hP, tw_of_mem _ m ((TwistEnd.dga data).d_mem p P hP), tw_of_mem _ m hP]
  dsimp only [TwistBim.d]
  have hd_P : ∀ u, TwistEnd.val data ((TwistEnd.dga data).d P) j u =
      ∑ i, data.δ j i * TwistEnd.val data P i u + TwistCol.sgn data j • U.d (TwistEnd.val data P j u) -
      (p.negOnePow : ℤ) • ∑ i, TwistEnd.val data P j i * data.δ i u :=
    fun u ↦ TwistEnd.val_dLin_homog data hP j u
  have hd_Q : ∀ v, TwistEnd.val data ((TwistEnd.dga data).d Q) v l =
      ∑ i, data.δ v i * TwistEnd.val data Q i l + TwistCol.sgn data v • U.d (TwistEnd.val data Q v l) -
      (q.negOnePow : ℤ) • ∑ i, TwistEnd.val data Q v i * data.δ i l :=
    fun v ↦ TwistEnd.val_dLin_homog data hQ v l
  simp only [dlp_twistEnd_val_zsmul, hd_P, hd_Q,
    bimLMul_zsmul_left, bimLMul_zsmul_right, bimRMul_zsmul_left, bimRMul_zsmul_right,
    bimLMul_sum_right, bimRMul_sum_left, bimLMul_sum_left, bimRMul_sum_right,
    dlp_bimLMul_sub_left, bimLMul_add_left, dlp_bimLMul_sub_right, bimLMul_add_right,
    dlp_bimRMul_sub_left, bimRMul_add_left, dlp_bimRMul_sub_right, bimRMul_add_right,
    map_sum, map_zsmul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    smul_sub, smul_add, smul_smul, ← Finset.smul_sum]
  have hd_uv : ∀ u v, TwistCol.sgn data j • M.d
      (bimRMul M (bimLMul M (m + data.deg v - data.deg u) (TwistEnd.val data P j u) (X.val u v))
        (TwistEnd.val data Q v l)) =
      bimRMul M (bimLMul M (m + data.deg v - data.deg u)
        (TwistCol.sgn data j • U.d (TwistEnd.val data P j u)) (X.val u v)) (TwistEnd.val data Q v l) +
      (p.negOnePow : ℤ) • (TwistCol.sgn data u • bimRMul M (bimLMul M (m + 1 + data.deg v - data.deg u)
        (TwistEnd.val data P j u) (M.d (X.val u v))) (TwistEnd.val data Q v l)) +
      ((p + m).negOnePow : ℤ) • bimRMul M (bimLMul M (m + data.deg v - data.deg u)
        (TwistEnd.val data P j u) (X.val u v)) (TwistCol.sgn data v • U.d (TwistEnd.val data Q v l)) := fun u v ↦ by
    rw [bimRMul_d M (bimLMul_mem M (hP j u) (X.mem u v)) (hQ v l),
      bimLMul_d M (hP j u) (X.mem u v), bimRMul_add_left, bimRMul_zsmul_left,
      smul_add, smul_add, bimLMul_zsmul_left, bimRMul_zsmul_left,
      bimRMul_zsmul_right, smul_smul, smul_smul, smul_smul, smul_smul]
    congr 1
    · congr 1
      · congr 1
        · simp only [TwistCol.sgn, ← Units.val_mul, ← Int.negOnePow_add]
          exact dlp_negOnePow_eq ⟨0, by ring⟩
        · congr 2; ring
    · congr 1
      simp only [TwistCol.sgn, ← Units.val_mul, ← Int.negOnePow_add]
      exact dlp_negOnePow_eq ⟨0, by ring⟩
  have hMmid : (∑ u, ∑ v, TwistCol.sgn data j • M.d
      (bimRMul M (bimLMul M (m + data.deg v - data.deg u) (TwistEnd.val data P j u) (X.val u v))
        (TwistEnd.val data Q v l))) =
      (∑ u, ∑ v, bimRMul M (bimLMul M (m + data.deg v - data.deg u)
        (TwistCol.sgn data j • U.d (TwistEnd.val data P j u)) (X.val u v)) (TwistEnd.val data Q v l)) +
      (p.negOnePow : ℤ) • (∑ u, ∑ v, TwistCol.sgn data u • bimRMul M (bimLMul M (m + 1 + data.deg v - data.deg u)
        (TwistEnd.val data P j u) (M.d (X.val u v))) (TwistEnd.val data Q v l)) +
      ((p + m).negOnePow : ℤ) • (∑ u, ∑ v, bimRMul M (bimLMul M (m + data.deg v - data.deg u)
        (TwistEnd.val data P j u) (X.val u v)) (TwistCol.sgn data v • U.d (TwistEnd.val data Q v l))) := by
    simp_rw [hd_uv, Finset.sum_add_distrib, ← Finset.smul_sum]
  have hδL : ∀ i u v,
      bimLMul M (m + d + data.deg l - data.deg i) (data.δ j i)
        (bimRMul M (bimLMul M (m + data.deg v - data.deg u) (TwistEnd.val data P i u) (X.val u v))
          (TwistEnd.val data Q v l)) =
      bimRMul M (bimLMul M (m + data.deg v - data.deg u)
        (data.δ j i * TwistEnd.val data P i u) (X.val u v)) (TwistEnd.val data Q v l) := fun i u v ↦ by
    have h1 := bimLMul_rmul M (q := m + p + data.deg v - data.deg i) (data.δ_mem j i) (hQ v l) (bimLMul M (m + data.deg v - data.deg u) (TwistEnd.val data P i u) (X.val u v))
    have h1' : bimLMul M (m + d + data.deg l - data.deg i) (data.δ j i)
          (bimRMul M (bimLMul M (m + data.deg v - data.deg u) (TwistEnd.val data P i u) (X.val u v))
            (TwistEnd.val data Q v l)) =
        bimRMul M (bimLMul M (m + p + data.deg v - data.deg i) (data.δ j i)
          (bimLMul M (m + data.deg v - data.deg u) (TwistEnd.val data P i u) (X.val u v)))
          (TwistEnd.val data Q v l) := by convert h1 using 2; omega
    rw [h1']; congr 1
    have h2 := bimLMul_assoc M (q := m + data.deg v - data.deg u) (data.δ_mem j i) (hP i u) (X.val u v)
    convert h2 using 2; ring
  have hδR : ∀ i u v,
      bimRMul M (bimRMul M (bimLMul M (m + data.deg v - data.deg u) (TwistEnd.val data P j u) (X.val u v))
        (TwistEnd.val data Q v i)) (data.δ i l) =
      bimRMul M (bimLMul M (m + data.deg v - data.deg u) (TwistEnd.val data P j u) (X.val u v))
        (TwistEnd.val data Q v i * data.δ i l) := fun _ _ _ ↦ bimRMul_assoc M _ _ _
  have hδM1 : ∀ i u v,
      bimLMul M (m + 1 + data.deg v - data.deg u) (TwistEnd.val data P j u)
        (bimLMul M (m + data.deg v - data.deg i) (data.δ u i) (X.val i v)) =
      bimLMul M (m + data.deg v - data.deg i) (TwistEnd.val data P j u * data.δ u i) (X.val i v) := fun i u v ↦ by
    have h2 := bimLMul_assoc M (q := m + data.deg v - data.deg i) (hP j u) (data.δ_mem u i) (X.val i v)
    convert h2 using 2; ring
  have hδM2 : ∀ i u v,
      bimRMul M (bimLMul M (m + 1 + data.deg v - data.deg u) (TwistEnd.val data P j u)
        (bimRMul M (X.val u i) (data.δ i v))) (TwistEnd.val data Q v l) =
      bimRMul M (bimLMul M (m + data.deg i - data.deg u) (TwistEnd.val data P j u) (X.val u i))
        (data.δ i v * TwistEnd.val data Q v l) := fun i u v ↦ by
    have h1 := bimLMul_rmul M (q := m + data.deg i - data.deg u) (hP j u) (data.δ_mem i v) (X.val u i)
    rw [show bimLMul M (m + 1 + data.deg v - data.deg u) (TwistEnd.val data P j u) (bimRMul M (X.val u i) (data.δ i v)) =
        bimRMul M (bimLMul M (m + data.deg i - data.deg u) (TwistEnd.val data P j u) (X.val u i)) (data.δ i v) from by
      convert h1 using 2; ring, bimRMul_assoc]
  have hMmid' : (TwistCol.sgn data j * ((p * m).negOnePow : ℤ)) • (∑ u, ∑ v, M.d
      (bimRMul M (bimLMul M (m + data.deg v - data.deg u) (TwistEnd.val data P j u) (X.val u v))
        (TwistEnd.val data Q v l))) =
      (((p * m).negOnePow : ℤ) * TwistCol.sgn data j) • (∑ u, ∑ v, bimRMul M (bimLMul M (m + data.deg v - data.deg u)
        (U.d (TwistEnd.val data P j u)) (X.val u v)) (TwistEnd.val data Q v l)) +
      (((p * m).negOnePow : ℤ) * (p.negOnePow : ℤ)) • (∑ u, TwistCol.sgn data u • ∑ v, bimRMul M (bimLMul M (m + 1 + data.deg v - data.deg u)
        (TwistEnd.val data P j u) (M.d (X.val u v))) (TwistEnd.val data Q v l)) +
      (((p * m).negOnePow : ℤ) * ((p + m).negOnePow : ℤ)) • (∑ u, ∑ v, TwistCol.sgn data v • bimRMul M (bimLMul M (m + data.deg v - data.deg u)
        (TwistEnd.val data P j u) (X.val u v)) (U.d (TwistEnd.val data Q v l))) := by
    rw [mul_comm (TwistCol.sgn data j), mul_smul, Finset.smul_sum]
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.smul_sum, hMmid]
    simp only [bimLMul_zsmul_left, bimRMul_zsmul_left, bimRMul_zsmul_right, smul_add, smul_smul, ← Finset.smul_sum]
  rw [hMmid']
  simp_rw [hδL, hδR, hδM1, hδM2]
  have hs1 : (m.negOnePow : ℤ) * (((p + 1) * m).negOnePow : ℤ) = ((p * m).negOnePow : ℤ) := by
    simp only [← Units.val_mul, ← Int.negOnePow_add]; exact dlp_negOnePow_eq ⟨m, by ring⟩
  have hs2 : ((p * m).negOnePow : ℤ) * (p.negOnePow : ℤ) = ((p * (m + 1)).negOnePow : ℤ) := by
    simp only [← Units.val_mul, ← Int.negOnePow_add]; exact dlp_negOnePow_eq ⟨0, by ring⟩
  have hs3 : (m.negOnePow : ℤ) * ((p.negOnePow : ℤ) * ((p * m).negOnePow : ℤ)) =
      ((p * m).negOnePow : ℤ) * ((p + m).negOnePow : ℤ) := by
    simp only [← Units.val_mul, ← Int.negOnePow_add]; exact dlp_negOnePow_eq ⟨0, by ring⟩
  have hs4 : (m.negOnePow : ℤ) * ((p.negOnePow : ℤ) * ((q.negOnePow : ℤ) * ((p * m).negOnePow : ℤ))) =
      ((m + d).negOnePow : ℤ) * ((p * m).negOnePow : ℤ) := by
    simp only [← Units.val_mul, ← Int.negOnePow_add]; exact dlp_negOnePow_eq ⟨0, by rw [← hpq]; ring⟩
  have hs5 : (m.negOnePow : ℤ) * ((((p + 1) * m).negOnePow : ℤ) * (p.negOnePow : ℤ)) =
      ((p * (m + 1)).negOnePow : ℤ) := by
    simp only [← Units.val_mul, ← Int.negOnePow_add]; exact dlp_negOnePow_eq ⟨m, by ring⟩
  have hs6 : (m.negOnePow : ℤ) * ((p * (m + 1)).negOnePow : ℤ) =
      ((p * m).negOnePow : ℤ) * ((p + m).negOnePow : ℤ) := by
    simp only [← Units.val_mul, ← Int.negOnePow_add]; exact dlp_negOnePow_eq ⟨0, by ring⟩
  have hs_u : ∀ (f : α → M.M), ∑ x, (TwistCol.sgn data x * ((p * (m + 1)).negOnePow : ℤ)) • f x =
      ((p * (m + 1)).negOnePow : ℤ) • ∑ x, TwistCol.sgn data x • f x := fun f ↦ by
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by rw [smul_smul, mul_comm]
  have hs_v : ∀ (f : α → α → M.M), ((m.negOnePow : ℤ) * (p.negOnePow : ℤ)) •
        ∑ x, ∑ y, (TwistCol.sgn data y * ((p * m).negOnePow : ℤ)) • f x y =
      (((p * m).negOnePow : ℤ) * ((p + m).negOnePow : ℤ)) • ∑ x, ∑ y, TwistCol.sgn data y • f x y := fun f ↦ by
    simp only [Finset.smul_sum, smul_smul]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
      congr 1; simp only [TwistCol.sgn, ← Units.val_mul, ← Int.negOnePow_add]
      exact dlp_negOnePow_eq ⟨0, by ring⟩
  have hsw1 : ∀ (F : α → α → α → M.M), ∑ i, ∑ u, ∑ v, F i u v = ∑ u, ∑ v, ∑ i, F i u v := fun F ↦ by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have hsw2 : ∀ (F : α → α → α → M.M), ∑ u, ∑ v, ∑ i, F u v i = ∑ i, ∑ v, ∑ u, F u v i := fun F ↦ by
    calc ∑ u, ∑ v, ∑ i, F u v i
        = ∑ u, ∑ i, ∑ v, F u v i := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i, ∑ u, ∑ v, F u v i := Finset.sum_comm
      _ = ∑ i, ∑ v, ∑ u, F u v i := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have hsw3 : ∀ (F : α → α → α → M.M), ∑ u, ∑ v, ∑ i, F u v i = ∑ u, ∑ i, ∑ v, F u v i := fun F ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have hs1' : (m.negOnePow : ℤ) * ((((p + 1) * m).negOnePow : ℤ) * TwistCol.sgn data j) =
      ((p * m).negOnePow : ℤ) * TwistCol.sgn data j := by rw [← mul_assoc, hs1]
  rw [hsw1 (fun i u v ↦ bimRMul M (bimLMul M (m + data.deg v - data.deg u) (data.δ j i * TwistEnd.val data P i u) (X.val u v)) (TwistEnd.val data Q v l)),
    hsw1 (fun i u v ↦ bimRMul M (bimLMul M (m + data.deg v - data.deg u) (TwistEnd.val data P j u) (X.val u v)) (TwistEnd.val data Q v i * data.δ i l)),
    hsw2 (fun u v i ↦ bimRMul M (bimLMul M (m + data.deg v - data.deg i) (TwistEnd.val data P j u * data.δ u i) (X.val i v)) (TwistEnd.val data Q v l)),
    hsw3 (fun u v i ↦ bimRMul M (bimLMul M (m + data.deg i - data.deg u) (TwistEnd.val data P j u) (X.val u i)) (data.δ i v * TwistEnd.val data Q v l)),
    hs1, hs1', hs2, hs3, hs4, hs5, hs6, hs_u, hs_v]
  abel

end TwistBimAct

/-! ## Section 3: The dual evaluation pairing `evalDualPairE`, `evalDualMat`, and `evalDual` -/

section EvalDualDef

variable {R : Type} [CommRing R] {U : DifferentialGradedAlgebra.{0, 0} R}
  {α : Type} [Fintype α] [DecidableEq α]

/-- Elementary Koszul-signed pairing `(E U) →ₗ (E U) →ₗ (E (TwistEnd.dga data))` combining an
entry `u = pt u₁ u₂` of a degree-`dj` lift `X` (at generator index `i` of degree `di`, matrix
position `(a, b)`) with an entry `v = pt v₁ v₂` of a degree-`m` dual matrix `G` (at index `i`,
matrix position `(c, d)`). -/
def evalDualPairE (data : TwistCol.Data U α) (dj di : ℤ) (a b c d : α) :
    (E U).A →ₗ[R] (E U).A →ₗ[R] (E (TwistEnd.dga data)).A :=
  let sgn : ℤ := (((data.deg a + di) * (1 + dj) + data.deg c * dj).negOnePow : ℤ)
  let B := TwistEnd.dga data
  liftE U
    { toFun := fun u₁ ↦
        { toFun := fun u₂ ↦
            liftE U
              { toFun := fun v₁ ↦
                  { toFun := fun v₂ ↦
                      sgn • pt B
                        (TwistEnd.single data c b (tw U (dj + di) v₁ * u₂))
                        (TwistEnd.single data a d (tw U (1 + dj + di) u₁ * v₂))
                    map_add' := fun v₂' v₂'' ↦ by
                      rw [mul_add, ed_te_single_add, pt_add_right, smul_add]
                    map_smul' := fun r v₂' ↦ by
                      rw [mul_smul_comm, ed_te_single_smul, pt_smul_right B, RingHom.id_apply, smul_comm] }
                map_add' := fun v₁' v₁'' ↦ LinearMap.ext fun v₂ ↦ by
                  simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, add_mul,
                    ed_te_single_add]
                  rw [pt_add_left B, smul_add]
                map_smul' := fun r v₁' ↦ LinearMap.ext fun v₂ ↦ by
                  simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
                    map_smul, smul_mul_assoc, ed_te_single_smul]
                  rw [pt_smul_left B, smul_comm sgn r] }
          map_add' := fun u₂' u₂'' ↦ LinearMap.ext fun v ↦ by
            induction v using induction_pt U with
            | h0 => simp [map_zero]
            | hadd x y hx hy => simp only [LinearMap.add_apply, map_add] at hx hy ⊢; rw [hx, hy]
            | hpt _ _ v₁ v₂ _ _ =>
              simp only [LinearMap.add_apply, liftE_pt, LinearMap.coe_mk, AddHom.coe_mk,
                mul_add, ed_te_single_add]
              rw [pt_add_left B, smul_add]
          map_smul' := fun r u₂' ↦ LinearMap.ext fun v ↦ by
            induction v using induction_pt U with
            | h0 => simp [map_zero]
            | hadd x y hx hy => simp only [LinearMap.smul_apply, map_add, RingHom.id_apply] at hx hy ⊢; rw [hx, hy]
            | hpt _ _ v₁ v₂ _ _ =>
              simp only [LinearMap.smul_apply, RingHom.id_apply, liftE_pt, LinearMap.coe_mk, AddHom.coe_mk,
                mul_smul_comm, ed_te_single_smul]
              rw [pt_smul_left B, smul_comm sgn r] }
      map_add' := fun u₁' u₁'' ↦ LinearMap.ext fun u₂ ↦ LinearMap.ext fun v ↦ by
        induction v using induction_pt U with
        | h0 => simp [map_zero]
        | hadd x y hx hy => simp only [LinearMap.add_apply, map_add] at hx hy ⊢; rw [hx, hy]
        | hpt _ _ v₁ v₂ _ _ =>
          simp only [LinearMap.add_apply, liftE_pt, LinearMap.coe_mk, AddHom.coe_mk,
            map_add, add_mul, ed_te_single_add]
          rw [pt_add_right B, smul_add]
      map_smul' := fun r u₁' ↦ LinearMap.ext fun u₂ ↦ LinearMap.ext fun v ↦ by
        induction v using induction_pt U with
        | h0 => simp [map_zero]
        | hadd x y hx hy => simp only [LinearMap.smul_apply, map_add, RingHom.id_apply] at hx hy ⊢; rw [hx, hy]
        | hpt _ _ v₁ v₂ _ _ =>
          simp only [LinearMap.smul_apply, RingHom.id_apply, liftE_pt, LinearMap.coe_mk, AddHom.coe_mk,
            map_smul, smul_mul_assoc, ed_te_single_smul]
          rw [pt_smul_right B, smul_comm sgn r] }

lemma evalDualPairE_pt (data : TwistCol.Data U α) (dj di : ℤ) (a b c d : α)
    (u₁ u₂ v₁ v₂ : U.A) :
    evalDualPairE data dj di a b c d (pt U u₁ u₂) (pt U v₁ v₂) =
      (((data.deg a + di) * (1 + dj) + data.deg c * dj).negOnePow : ℤ) •
        pt (TwistEnd.dga data)
          (TwistEnd.single data c b (tw U (dj + di) v₁ * u₂))
          (TwistEnd.single data a d (tw U (1 + dj + di) u₁ * v₂)) := by
  simp only [evalDualPairE, liftE_pt, LinearMap.coe_mk, AddHom.coe_mk]

lemma evalDualPairE_pt_mem (data : TwistCol.Data U α) (dj di : ℤ) (a b c d : α)
    {p r : ℤ} {u₁ v₁ : U.A} (hu₁ : u₁ ∈ U.grading p) (hv₁ : v₁ ∈ U.grading r) (u₂ v₂ : U.A) :
    evalDualPairE data dj di a b c d (pt U u₁ u₂) (pt U v₁ v₂) =
      ((p * (1 + dj + di) + r * (dj + di) + (data.deg a + di) * (1 + dj) + data.deg c * dj).negOnePow : ℤ) •
        pt (TwistEnd.dga data)
          (TwistEnd.single data c b (v₁ * u₂))
          (TwistEnd.single data a d (u₁ * v₂)) := by
  rw [evalDualPairE_pt, tw_of_mem U (dj + di) hv₁, tw_of_mem U (1 + dj + di) hu₁,
    smul_mul_assoc, smul_mul_assoc, ed_te_single_zsmul, ed_te_single_zsmul,
    pt_zsmul_left, pt_zsmul_right, smul_smul, smul_smul]
  congr 1
  simp only [← Units.val_mul, ← Int.negOnePow_add]
  exact dlp_negOnePow_eq ⟨0, by ring⟩

private lemma evalDualPairE_zero_left (data : TwistCol.Data U α) (dj di : ℤ) (a b c d : α)
    (v : (E U).A) : evalDualPairE data dj di a b c d 0 v = 0 := by
  rw [map_zero, LinearMap.zero_apply]

private lemma evalDualPairE_add_left (data : TwistCol.Data U α) (dj di : ℤ) (a b c d : α)
    (u₁ u₂ v : (E U).A) :
    evalDualPairE data dj di a b c d (u₁ + u₂) v =
      evalDualPairE data dj di a b c d u₁ v + evalDualPairE data dj di a b c d u₂ v := by
  rw [map_add, LinearMap.add_apply]

private lemma evalDualPairE_sub_left (data : TwistCol.Data U α) (dj di : ℤ) (a b c d : α)
    (u₁ u₂ v : (E U).A) :
    evalDualPairE data dj di a b c d (u₁ - u₂) v =
      evalDualPairE data dj di a b c d u₁ v - evalDualPairE data dj di a b c d u₂ v := by
  rw [map_sub, LinearMap.sub_apply]

private lemma evalDualPairE_zsmul_left (data : TwistCol.Data U α) (dj di : ℤ) (a b c d : α)
    (k : ℤ) (u v : (E U).A) :
    evalDualPairE data dj di a b c d (k • u) v = k • evalDualPairE data dj di a b c d u v := by
  rw [map_zsmul, LinearMap.smul_apply]

private lemma evalDualPairE_sum_left (data : TwistCol.Data U α) (dj di : ℤ) (a b c d : α)
    {β : Type*} (s : Finset β) (f : β → (E U).A) (v : (E U).A) :
    evalDualPairE data dj di a b c d (∑ k ∈ s, f k) v =
      ∑ k ∈ s, evalDualPairE data dj di a b c d (f k) v := by
  rw [map_sum, LinearMap.sum_apply]

private lemma evalDualPairE_internal_delta (data : TwistCol.Data U α)
    (dj di dk : ℤ) (a b c d : α) {w u v : (E U).A}
    (hw : w ∈ (E U).grading (dk - di + 1)) :
    ((data.deg c).negOnePow : ℤ) •
      evalDualPairE data dj dk a b c d u
        ((-(((dk * (1 + di)).negOnePow : ℤ) • envSwapLin U w)) * v) +
    (dj.negOnePow : ℤ) •
      (((data.deg a).negOnePow : ℤ) • evalDualPairE data (dj + 1) di a b c d (w * u) v) = 0 := by
  induction u using induction_pt U with
  | h0 => simp [mul_zero, map_zero, evalDualPairE_zero_left]
  | hadd u₁ u₂ h₁ h₂ =>
    rw [evalDualPairE_add_left, smul_add, mul_add w u₁ u₂, evalDualPairE_add_left, smul_add, smul_add,
      show ∀ a₁ a₂ b₁ b₂ : (E (TwistEnd.dga data)).A, (a₁ + a₂) + (b₁ + b₂) = (a₁ + b₁) + (a₂ + b₂) from fun _ _ _ _ ↦ by abel, h₁, h₂, add_zero]
  | hpt p q u₁ u₂ hu₁ hu₂ =>
  induction v using induction_pt U with
  | h0 => simp [mul_zero, map_zero]
  | hadd v₁ v₂ h₁ h₂ =>
    rw [mul_add _ v₁ v₂, map_add, smul_add, map_add, smul_add, smul_add,
      show ∀ a₁ a₂ b₁ b₂ : (E (TwistEnd.dga data)).A, (a₁ + a₂) + (b₁ + b₂) = (a₁ + b₁) + (a₂ + b₂) from fun _ _ _ _ ↦ by abel, h₁, h₂, add_zero]
  | hpt r s v₁ v₂ hv₁ hv₂ =>
  refine ed_induction_pt_mem U
    (by simp [map_zero, zero_mul])
    (fun w₁ w₂ _ _ h₁ h₂ ↦ by
      rw [map_add (envSwapLin U) w₁ w₂, smul_add, neg_add, add_mul, map_add, smul_add,
        add_mul w₁ w₂, evalDualPairE_add_left, smul_add, smul_add,
        show ∀ x₁ x₂ y₁ y₂ : (E (TwistEnd.dga data)).A,
          (x₁ + x₂) + (y₁ + y₂) = (x₁ + y₁) + (x₂ + y₂) from fun _ _ _ _ ↦ by abel, h₁, h₂, add_zero])
    (fun k w' _ h₁ ↦ by
      have hm1 : ((data.deg c).negOnePow : ℤ) • evalDualPairE data dj dk a b c d (pt U u₁ u₂)
          ((-(((dk * (1 + di)).negOnePow : ℤ) • envSwapLin U (k • w'))) * pt U v₁ v₂) =
          k • (((data.deg c).negOnePow : ℤ) • evalDualPairE data dj dk a b c d (pt U u₁ u₂)
            ((-(((dk * (1 + di)).negOnePow : ℤ) • envSwapLin U w')) * pt U v₁ v₂)) := by
        rw [map_smul, smul_comm (_ : ℤ) k, ← smul_neg, smul_mul_assoc, map_smul, smul_comm (_ : ℤ) k]
      have hm2 : (dj.negOnePow : ℤ) • ((data.deg a).negOnePow : ℤ) •
          evalDualPairE data (dj + 1) di a b c d (k • w' * pt U u₁ u₂) (pt U v₁ v₂) =
          k • ((dj.negOnePow : ℤ) • ((data.deg a).negOnePow : ℤ) •
            evalDualPairE data (dj + 1) di a b c d (w' * pt U u₁ u₂) (pt U v₁ v₂)) := by
        rw [smul_mul_assoc, map_smul, LinearMap.smul_apply, smul_comm (_ : ℤ) k, smul_comm (_ : ℤ) k]
      rw [hm1, hm2, ← smul_add, h₁, smul_zero])
    (fun a₁ a₂ w₁ w₂ hw₁ hw₂ ha₁₂ ↦ ?_) hw
  rw [envSwapLin_pt U hw₁ hw₂, smul_smul, neg_mul, smul_mul_assoc,
    pt_mul U hw₂ hw₁ hv₁ hv₂, pt_mul U hw₁ hw₂ hu₁ hu₂,
    Units.smul_def, Units.smul_def, map_neg, map_zsmul, map_zsmul,
    evalDualPairE_zsmul_left,
    evalDualPairE_pt_mem data dj dk a b c d hu₁ (SetLike.mul_mem_graded hv₁ hw₂),
    evalDualPairE_pt_mem data (dj + 1) di a b c d (SetLike.mul_mem_graded hu₁ hw₁) hv₁]
  simp only [mul_assoc, smul_neg, smul_smul, neg_add_eq_zero]
  congr 1
  have hS : ∀ x y : ℤ, ((x : ℤ).negOnePow : ℤ) * ((y : ℤ).negOnePow : ℤ) = ((x + y).negOnePow : ℤ) :=
    fun x y ↦ by rw [← Units.val_mul, ← Int.negOnePow_add]
  have ha2 : a₂ = dk - di + 1 - a₁ := by omega
  simp only [hS]
  apply dlp_negOnePow_eq
  rw [ha2]
  have hdk := Int.even_mul_succ_self dk
  have ha1 := Int.even_mul_succ_self a₁
  obtain ⟨k1, hk1⟩ := hdk
  obtain ⟨k2, hk2⟩ := ha1
  exact ⟨k1 - k2 + (-a₁ * di - a₁ * dj - data.deg a - di - di * dj - di * r + dj * dk + dk + dk * r - p), by
    have h1' : dk * dk + dk = k1 + k1 := by linear_combination hk1
    have h2' : a₁ * a₁ + a₁ = k2 + k2 := by linear_combination hk2
    linear_combination h1' - h2'⟩

private lemma ed_pt_sub_left {A : DifferentialGradedAlgebra.{0, 0} R} (r₁ r₂ s : A.A) :
    pt A (r₁ - r₂) s = pt A r₁ s - pt A r₂ s := by
  rw [sub_eq_add_neg, pt_add_left, ← neg_one_smul ℤ r₂, pt_zsmul_left, neg_one_smul ℤ, sub_eq_add_neg]

private lemma ed_pt_sub_right {A : DifferentialGradedAlgebra.{0, 0} R} (r s₁ s₂ : A.A) :
    pt A r (s₁ - s₂) = pt A r s₁ - pt A r s₂ := by
  rw [sub_eq_add_neg, pt_add_right, ← neg_one_smul ℤ s₂, pt_zsmul_right, neg_one_smul ℤ, sub_eq_add_neg]

set_option maxHeartbeats 800000 in
private lemma evalDualPairE_d (data : TwistCol.Data U α)
    (dj di m : ℤ) (a b c d : α) {u v : (E U).A}
    (hu : u ∈ (E U).grading (dj + data.deg b - data.deg a - di))
    (hv : v ∈ (E U).grading (m + data.deg d - data.deg c + di)) :
    (dj.negOnePow : ℤ) • (E (TwistEnd.dga data)).d (evalDualPairE data dj di a b c d u v) =
      (∑ c' : α, evalDualPairE data dj di a b c' d u
        ((((m + data.deg d - data.deg c) * (data.deg c - data.deg c' + 1)).negOnePow : ℤ) •
          (v * pt U (data.δ c' c) 1))) +
      ((data.deg c + di).negOnePow : ℤ) • evalDualPairE data dj di a b c d u ((E U).d v) -
      (m.negOnePow : ℤ) • (∑ d' : α, evalDualPairE data dj di a b c d' u (v * pt U 1 (data.δ d d'))) +
      (dj.negOnePow : ℤ) • (∑ a' : α, evalDualPairE data (dj + 1) di a' b c d
        ((((dj + data.deg b - data.deg a) * (data.deg a - data.deg a' + 1)).negOnePow : ℤ) •
          (u * pt U (data.δ a' a) 1)) v) +
      ((dj + data.deg a + di).negOnePow : ℤ) • evalDualPairE data (dj + 1) di a b c d ((E U).d u) v -
      (∑ b' : α, evalDualPairE data (dj + 1) di a b' c d (u * pt U 1 (data.δ b b')) v) := by
  refine ed_induction_pt_mem U
    (by simp [evalDualPairE_zero_left, map_zero, zero_mul])
    (fun u₁ u₂ _ _ h₁ h₂ ↦ by
      have ha_c : ∀ c' : α, evalDualPairE data dj di a b c' d (u₁ + u₂)
          ((((m + data.deg d - data.deg c) * (data.deg c - data.deg c' + 1)).negOnePow : ℤ) • (v * pt U (data.δ c' c) 1)) =
          evalDualPairE data dj di a b c' d u₁ _ + evalDualPairE data dj di a b c' d u₂ _ :=
        fun _ ↦ evalDualPairE_add_left _ _ _ _ _ _ _ _ _ _
      have ha_d : ∀ d' : α, evalDualPairE data dj di a b c d' (u₁ + u₂) (v * pt U 1 (data.δ d d')) =
          evalDualPairE data dj di a b c d' u₁ _ + evalDualPairE data dj di a b c d' u₂ _ :=
        fun _ ↦ evalDualPairE_add_left _ _ _ _ _ _ _ _ _ _
      have ha_a : ∀ a' : α, evalDualPairE data (dj + 1) di a' b c d
          ((((dj + data.deg b - data.deg a) * (data.deg a - data.deg a' + 1)).negOnePow : ℤ) • ((u₁ + u₂) * pt U (data.δ a' a) 1)) v =
          evalDualPairE data (dj + 1) di a' b c d ((((dj + data.deg b - data.deg a) * (data.deg a - data.deg a' + 1)).negOnePow : ℤ) • (u₁ * pt U (data.δ a' a) 1)) v +
          evalDualPairE data (dj + 1) di a' b c d ((((dj + data.deg b - data.deg a) * (data.deg a - data.deg a' + 1)).negOnePow : ℤ) • (u₂ * pt U (data.δ a' a) 1)) v :=
        fun _ ↦ by rw [add_mul, smul_add, evalDualPairE_add_left]
      have ha_b : ∀ b' : α, evalDualPairE data (dj + 1) di a b' c d ((u₁ + u₂) * pt U 1 (data.δ b b')) v =
          evalDualPairE data (dj + 1) di a b' c d (u₁ * pt U 1 (data.δ b b')) v +
          evalDualPairE data (dj + 1) di a b' c d (u₂ * pt U 1 (data.δ b b')) v :=
        fun _ ↦ by rw [add_mul, evalDualPairE_add_left]
      rw [evalDualPairE_add_left, map_add, smul_add,
        Finset.sum_congr rfl fun c' _ ↦ ha_c c', Finset.sum_add_distrib,
        evalDualPairE_add_left, smul_add,
        Finset.sum_congr rfl fun d' _ ↦ ha_d d', Finset.sum_add_distrib, smul_add,
        Finset.sum_congr rfl fun a' _ ↦ ha_a a', Finset.sum_add_distrib, smul_add,
        map_add, evalDualPairE_add_left, smul_add,
        Finset.sum_congr rfl fun b' _ ↦ ha_b b', Finset.sum_add_distrib,
        h₁, h₂]
      abel)
    (fun k _ _ h₁ ↦ by
      simp only [map_smul, LinearMap.smul_apply, smul_mul_assoc, smul_comm (_ : ℤ) k,
        ← Finset.smul_sum, ← smul_add, ← smul_sub, ← h₁])
    (fun p q u₁ u₂ hu₁ hu₂ hpq ↦ ?_) hu
  refine ed_induction_pt_mem U
    (by simp [map_zero, zero_mul])
    (fun _ _ _ _ h₁ h₂ ↦ by
      simp only [map_add, add_mul, smul_add, Finset.sum_add_distrib]
      rw [show ∀ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ e₁ e₂ f₁ f₂ : (E (TwistEnd.dga data)).A,
        (a₁ + a₂) + (b₁ + b₂) - (c₁ + c₂) + (d₁ + d₂) + (e₁ + e₂) - (f₁ + f₂) =
        (a₁ + b₁ - c₁ + d₁ + e₁ - f₁) + (a₂ + b₂ - c₂ + d₂ + e₂ - f₂) from fun _ _ _ _ _ _ _ _ _ _ _ _ ↦ by abel,
        ← h₁, ← h₂])
    (fun k _ _ h₁ ↦ by
      simp only [map_smul, smul_mul_assoc, smul_comm (_ : ℤ) k,
        ← Finset.smul_sum, ← smul_add, ← smul_sub, ← h₁])
    (fun r s v₁ v₂ hv₁ hv₂ hrs ↦ ?_) hv
  let B := TwistEnd.dga data
  have h1 : (1 : U.A) ∈ U.grading 0 := SetLike.one_mem_graded U.grading
  have hvu_m : v₁ * u₂ ∈ U.grading (r + q) := SetLike.mul_mem_graded hv₁ hu₂
  have huv_m : u₁ * v₂ ∈ U.grading (p + s) := SetLike.mul_mem_graded hu₁ hv₂
  rw [evalDualPairE_pt_mem data dj di a b c d hu₁ hv₁, map_zsmul, smul_smul,
    pt_d B (TwistEnd.single_mem data c b hvu_m),
    ed_te_single_d data c b hvu_m, ed_te_single_d data a d huv_m,
    U.leibniz r q v₁ u₂ hv₁ hu₂, U.leibniz p s u₁ v₂ hu₁ hv₂,
    ed_te_single_add, ed_te_single_add, ed_te_single_zsmul, ed_te_single_zsmul]
  have hrc : ∀ c' : α, evalDualPairE data dj di a b c' d (pt U u₁ u₂)
      ((((m + data.deg d - data.deg c) * (data.deg c - data.deg c' + 1)).negOnePow : ℤ) •
        (pt U v₁ v₂ * pt U (data.δ c' c) 1)) =
      (((m + data.deg d - data.deg c) * (data.deg c - data.deg c' + 1)).negOnePow : ℤ) •
        (((s * (data.deg c - data.deg c' + 1) + r * (data.deg c - data.deg c' + 1)).negOnePow : ℤ) •
          ((p * (1 + dj + di) + (data.deg c - data.deg c' + 1 + r) * (dj + di) + (data.deg a + di) * (1 + dj) + data.deg c' * dj).negOnePow : ℤ) •
            pt B (TwistEnd.single data c' b (data.δ c' c * v₁ * u₂)) (TwistEnd.single data a d (u₁ * v₂))) := fun c' ↦ by
    rw [pt_mul U hv₁ hv₂ (data.δ_mem c' c) h1, Units.smul_def, mul_one, map_zsmul, map_zsmul,
      evalDualPairE_pt_mem data dj di a b c' d hu₁ (SetLike.mul_mem_graded (data.δ_mem c' c) hv₁)]
  have hrd : ∀ d' : α, evalDualPairE data dj di a b c d' (pt U u₁ u₂) (pt U v₁ v₂ * pt U 1 (data.δ d d')) =
      ((p * (1 + dj + di) + r * (dj + di) + (data.deg a + di) * (1 + dj) + data.deg c * dj).negOnePow : ℤ) •
        pt B (TwistEnd.single data c b (v₁ * u₂)) (TwistEnd.single data a d' (u₁ * (v₂ * data.δ d d'))) := fun d' ↦ by
    rw [pt_mul_pt_one, evalDualPairE_pt_mem data dj di a b c d' hu₁ hv₁]
  have hra : ∀ a' : α, evalDualPairE data (dj + 1) di a' b c d
      ((((dj + data.deg b - data.deg a) * (data.deg a - data.deg a' + 1)).negOnePow : ℤ) •
        (pt U u₁ u₂ * pt U (data.δ a' a) 1)) (pt U v₁ v₂) =
      (((dj + data.deg b - data.deg a) * (data.deg a - data.deg a' + 1)).negOnePow : ℤ) •
        (((q * (data.deg a - data.deg a' + 1) + p * (data.deg a - data.deg a' + 1)).negOnePow : ℤ) •
          (((data.deg a - data.deg a' + 1 + p) * (1 + (dj + 1) + di) + r * ((dj + 1) + di) + (data.deg a' + di) * (1 + (dj + 1)) + data.deg c * (dj + 1)).negOnePow : ℤ) •
            pt B (TwistEnd.single data c b (v₁ * u₂)) (TwistEnd.single data a' d (data.δ a' a * u₁ * v₂))) := fun a' ↦ by
    rw [pt_mul U hu₁ hu₂ (data.δ_mem a' a) h1, Units.smul_def, mul_one, evalDualPairE_zsmul_left, evalDualPairE_zsmul_left,
      evalDualPairE_pt_mem data (dj + 1) di a' b c d (SetLike.mul_mem_graded (data.δ_mem a' a) hu₁) hv₁]
  have hrb : ∀ b' : α, evalDualPairE data (dj + 1) di a b' c d (pt U u₁ u₂ * pt U 1 (data.δ b b')) (pt U v₁ v₂) =
      ((p * (1 + (dj + 1) + di) + r * ((dj + 1) + di) + (data.deg a + di) * (1 + (dj + 1)) + data.deg c * (dj + 1)).negOnePow : ℤ) •
        pt B (TwistEnd.single data c b' (v₁ * (u₂ * data.δ b b'))) (TwistEnd.single data a d (u₁ * v₂)) := fun b' ↦ by
    rw [pt_mul_pt_one, evalDualPairE_pt_mem data (dj + 1) di a b' c d hu₁ hv₁]
  rw [Finset.sum_congr rfl fun c' _ ↦ hrc c', Finset.sum_congr rfl fun d' _ ↦ hrd d',
    Finset.sum_congr rfl fun a' _ ↦ hra a', Finset.sum_congr rfl fun b' _ ↦ hrb b',
    pt_d U hv₁, map_add, map_zsmul, evalDualPairE_pt_mem data dj di a b c d hu₁ (U.d_mem r v₁ hv₁),
    evalDualPairE_pt_mem data dj di a b c d hu₁ hv₁,
    pt_d U hu₁, evalDualPairE_add_left, evalDualPairE_zsmul_left,
    evalDualPairE_pt_mem data (dj + 1) di a b c d (U.d_mem p u₁ hu₁) hv₁,
    evalDualPairE_pt_mem data (dj + 1) di a b c d hu₁ hv₁]
  rw [ed_pt_sub_left (A := B), pt_add_left B, pt_zsmul_left B, pt_add_left B, pt_zsmul_left B, pt_sum_left B, pt_zsmul_left B, pt_sum_left B,
    ed_pt_sub_right (A := B), pt_add_right B, pt_zsmul_right B, pt_add_right B, pt_zsmul_right B, pt_sum_right B, pt_zsmul_right B, pt_sum_right B]
  simp only [mul_assoc, smul_sub, smul_add, smul_smul, Finset.smul_sum]
  have hS : ∀ x y : ℤ, ((x : ℤ).negOnePow : ℤ) * ((y : ℤ).negOnePow : ℤ) = ((x + y).negOnePow : ℤ) :=
    fun x y ↦ by rw [← Units.val_mul, ← Int.negOnePow_add]
  have hdj : dj = p + q + data.deg a - data.deg b + di := by omega
  have hm : m = r + s + data.deg c - data.deg d - di := by omega
  have hc' : ∀ c', (dj.negOnePow : ℤ) * ((p * (1 + dj + di) + r * (dj + di) + (data.deg a + di) * (1 + dj) + data.deg c * dj).negOnePow : ℤ) =
      ((m + data.deg d - data.deg c) * (data.deg c - data.deg c' + 1)).negOnePow *
        (((s * (data.deg c - data.deg c' + 1) + r * (data.deg c - data.deg c' + 1)).negOnePow : ℤ) *
          (p * (1 + dj + di) + (data.deg c - data.deg c' + 1 + r) * (dj + di) + (data.deg a + di) * (1 + dj) + data.deg c' * dj).negOnePow) := fun c' ↦ by
    simp only [hS]; apply dlp_negOnePow_eq; rw [hm]
    exact ⟨-data.deg c * r - data.deg c * s + data.deg c' * r + data.deg c' * s - r - s, by ring⟩
  have hdv1 : (dj.negOnePow : ℤ) * ((p * (1 + dj + di) + r * (dj + di) + (data.deg a + di) * (1 + dj) + data.deg c * dj).negOnePow : ℤ) * (data.deg c).negOnePow =
      ((data.deg c + di).negOnePow : ℤ) * (p * (1 + dj + di) + (r + 1) * (dj + di) + (data.deg a + di) * (1 + dj) + data.deg c * dj).negOnePow := by
    simp only [hS]; exact dlp_negOnePow_eq ⟨-di, by ring⟩
  have hdu2 : (dj.negOnePow : ℤ) * ((p * (1 + dj + di) + r * (dj + di) + (data.deg a + di) * (1 + dj) + data.deg c * dj).negOnePow : ℤ) * ((data.deg c).negOnePow * r.negOnePow) =
      ((dj + data.deg a + di).negOnePow : ℤ) * (p.negOnePow * (p * (1 + (dj + 1) + di) + r * ((dj + 1) + di) + (data.deg a + di) * (1 + (dj + 1)) + data.deg c * (dj + 1)).negOnePow) := by
    simp only [hS]; exact dlp_negOnePow_eq ⟨-data.deg a - di - p, by ring⟩
  have hb' : (dj.negOnePow : ℤ) * ((p * (1 + dj + di) + r * (dj + di) + (data.deg a + di) * (1 + dj) + data.deg c * dj).negOnePow : ℤ) * (r + q - data.deg b + data.deg c).negOnePow =
      (p * (1 + (dj + 1) + di) + r * ((dj + 1) + di) + (data.deg a + di) * (1 + (dj + 1)) + data.deg c * (dj + 1)).negOnePow := by
    simp only [hS]; apply dlp_negOnePow_eq; rw [hdj]; exact ⟨-data.deg b + q, by ring⟩
  have ha' : ∀ a', (dj.negOnePow : ℤ) * ((p * (1 + dj + di) + r * (dj + di) + (data.deg a + di) * (1 + dj) + data.deg c * dj).negOnePow : ℤ) * (r + q - data.deg b + data.deg c).negOnePow =
      (dj.negOnePow : ℤ) * (((dj + data.deg b - data.deg a) * (data.deg a - data.deg a' + 1)).negOnePow *
        (((q * (data.deg a - data.deg a' + 1) + p * (data.deg a - data.deg a' + 1)).negOnePow : ℤ) *
          ((data.deg a - data.deg a' + 1 + p) * (1 + (dj + 1) + di) + r * ((dj + 1) + di) + (data.deg a' + di) * (1 + (dj + 1)) + data.deg c * (dj + 1)).negOnePow)) := fun a' ↦ by
    simp only [hS]; apply dlp_negOnePow_eq; rw [hdj]
    exact ⟨-1 - data.deg a - data.deg a * di - data.deg a * p - data.deg a * q +
      data.deg a' * di + data.deg a' * p + data.deg a' * q - 2 * di - 2 * p - q, by ring⟩
  have hdu1 : (dj.negOnePow : ℤ) * ((p * (1 + dj + di) + r * (dj + di) + (data.deg a + di) * (1 + dj) + data.deg c * dj).negOnePow : ℤ) * ((r + q - data.deg b + data.deg c).negOnePow * (data.deg a).negOnePow) =
      ((dj + data.deg a + di).negOnePow : ℤ) * ((p + 1) * (1 + (dj + 1) + di) + r * ((dj + 1) + di) + (data.deg a + di) * (1 + (dj + 1)) + data.deg c * (dj + 1)).negOnePow := by
    simp only [hS]; apply dlp_negOnePow_eq; rw [hdj]; exact ⟨-1 - data.deg a - 2 * di - p, by ring⟩
  have hdv2 : (dj.negOnePow : ℤ) * ((p * (1 + dj + di) + r * (dj + di) + (data.deg a + di) * (1 + dj) + data.deg c * dj).negOnePow : ℤ) * ((r + q - data.deg b + data.deg c).negOnePow * ((data.deg a).negOnePow * p.negOnePow)) =
      ((data.deg c + di).negOnePow : ℤ) * (r.negOnePow * (p * (1 + dj + di) + r * (dj + di) + (data.deg a + di) * (1 + dj) + data.deg c * dj).negOnePow) := by
    simp only [hS]; apply dlp_negOnePow_eq; rw [hdj]; exact ⟨data.deg a - data.deg b + p + q, by ring⟩
  have hd' : (dj.negOnePow : ℤ) * ((p * (1 + dj + di) + r * (dj + di) + (data.deg a + di) * (1 + dj) + data.deg c * dj).negOnePow : ℤ) * ((r + q - data.deg b + data.deg c).negOnePow * (p + s - data.deg d + data.deg a).negOnePow) =
      (m.negOnePow : ℤ) * (p * (1 + dj + di) + r * (dj + di) + (data.deg a + di) * (1 + dj) + data.deg c * dj).negOnePow := by
    simp only [hS]; apply dlp_negOnePow_eq; rw [hdj, hm]; exact ⟨data.deg a - data.deg b + di + p + q, by ring⟩
  simp only [mul_assoc] at hdu2 hdv1 hdv2 hdu1 hd' hb' hc' ha'
  rw [hdu2, hdv1, hdv2, hdu1, hd', hb',
    Finset.sum_congr rfl fun c' _ ↦ congrArg (· • pt B (TwistEnd.single data c' b (data.δ c' c * (v₁ * u₂))) (TwistEnd.single data a d (u₁ * v₂))) (hc' c'),
    Finset.sum_congr rfl fun a' _ ↦ congrArg (· • pt B (TwistEnd.single data c b (v₁ * u₂)) (TwistEnd.single data a' d (data.δ a' a * (u₁ * v₂)))) (hb'.symm.trans (ha' a'))]
  abel

/-- Componentwise matrix pairing of `X : TwistBim data (TwistCol.module T_U) dj` and
`G : TwistBim data (TwistCol.module T_U^∨) m` into `E (TwistEnd.dga data)`. -/
def evalDualMat {A : DifferentialGradedAlgebra.{0, 0} R} (data : TwistCol.Data U α)
    (ψ : A.Hom U) {ι : Type} [Fintype ι] [DecidableEq ι] (T : TwistCol.Data (E A) ι)
    (dj m : ℤ)
    (X : TwistBim data (TwistCol.module (TwistCol.push (envMap ψ) T)) dj)
    (G : TwistBim data (TwistCol.module (TwistCol.push (envMap ψ) (bimDualData A T))) m) :
    (E (TwistEnd.dga data)).A :=
  ∑ a : α, ∑ b : α, ∑ c : α, ∑ d : α, ∑ i : ι,
    evalDualPairE data dj (T.deg i) a b c d
      (TwistCol.ent (TwistCol.push (envMap ψ) T) (X.val a b) i)
      (TwistCol.ent (TwistCol.push (envMap ψ) (bimDualData A T)) (G.val c d) i)

lemma evalDualMat_mem {A : DifferentialGradedAlgebra.{0, 0} R} (data : TwistCol.Data U α)
    (ψ : A.Hom U) {ι : Type} [Fintype ι] [DecidableEq ι] (T : TwistCol.Data (E A) ι)
    (dj m : ℤ)
    (X : TwistBim data (TwistCol.module (TwistCol.push (envMap ψ) T)) dj)
    (G : TwistBim data (TwistCol.module (TwistCol.push (envMap ψ) (bimDualData A T))) m) :
    evalDualMat data ψ T dj m X G ∈ (E (TwistEnd.dga data)).grading (m + dj) := by
  refine Submodule.sum_mem _ fun a _ ↦ Submodule.sum_mem _ fun b _ ↦
    Submodule.sum_mem _ fun c _ ↦ Submodule.sum_mem _ fun d _ ↦ Submodule.sum_mem _ fun i _ ↦ ?_
  have hu : TwistCol.ent _ (X.val a b) i ∈ (E U).grading (dj + data.deg b - data.deg a - T.deg i) :=
    X.mem a b i
  have hv : TwistCol.ent _ (G.val c d) i ∈ (E U).grading (m + data.deg d - data.deg c + T.deg i) := by
    have h := G.mem c d i
    change TwistCol.ent _ (G.val c d) i ∈ (E U).grading (m + data.deg d - data.deg c - -T.deg i) at h
    rwa [sub_neg_eq_add] at h
  refine ed_induction_pt_mem U
    (by simp [evalDualPairE_zero_left])
    (fun _ _ _ _ h₁ h₂ ↦ by rw [evalDualPairE_add_left]; exact add_mem h₁ h₂)
    (fun r _ _ h₁ ↦ by rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ r h₁)
    (fun p q u₁ u₂ hu₁ hu₂ hpq ↦ ?_) hu
  refine ed_induction_pt_mem U
    (by simp [map_zero])
    (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact add_mem h₁ h₂)
    (fun r _ _ h₁ ↦ by rw [map_smul]; exact Submodule.smul_mem _ r h₁)
    (fun r s v₁ v₂ hv₁ hv₂ hrs ↦ ?_) hv
  rw [evalDualPairE_pt_mem data dj (T.deg i) a b c d hu₁ hv₁]
  refine zsmul_mem ?_ _
  have hpt := pt_mem (TwistEnd.dga data)
    (TwistEnd.single_mem data c b (SetLike.mul_mem_graded hv₁ hu₂))
    (TwistEnd.single_mem data a d (SetLike.mul_mem_graded hu₁ hv₂))
  convert hpt using 2; omega

lemma evalDualMat_envAct_right {A : DifferentialGradedAlgebra.{0, 0} R} (data : TwistCol.Data U α)
    (ψ : A.Hom U) {ι : Type} [Fintype ι] [DecidableEq ι] (T : TwistCol.Data (E A) ι)
    {dj m de : ℤ}
    (X : TwistBim data (TwistCol.module (TwistCol.push (envMap ψ) T)) dj)
    (G : TwistBim data (TwistCol.module (TwistCol.push (envMap ψ) (bimDualData A T))) m)
    {e : (E (TwistEnd.dga data)).A} (he : e ∈ (E (TwistEnd.dga data)).grading de) :
    evalDualMat data ψ T dj (m + de) X (TwistBim.envAct data _ G he) =
      evalDualMat data ψ T dj m X G * e := by
  let B := TwistEnd.dga data
  let TUd := TwistCol.push (envMap ψ) (bimDualData A T)
  have h1U : (1 : U.A) ∈ U.grading 0 := SetLike.one_mem_graded U.grading
  refine ed_induction_pt_mem_mat data
    (by
      have h0 : TwistBim.envAct data (TwistCol.module TUd) G (Submodule.zero_mem ((E B).grading de)) = 0 :=
        TwistBim.ext fun _ _ ↦ map_zero _
      rw [h0, mul_zero]; unfold evalDualMat
      exact Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun c _ ↦
        Finset.sum_eq_zero fun d _ ↦ Finset.sum_eq_zero fun i _ ↦ by
          change evalDualPairE data dj (T.deg i) a b c d _ 0 = 0; exact map_zero _)
    (fun e₁ e₂ he₁ he₂ h₁ h₂ ↦ by
      rw [mul_add, ← h₁, ← h₂]; unfold evalDualMat
      simp_rw [← Finset.sum_add_distrib, ← map_add]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
        Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      change evalDualPairE data dj (T.deg i) a b c d _ (TwistCol.ent TUd (TwistBim.envActEntry data _ G c d (e₁ + e₂)) i) = _
      rw [map_add, TwistCol.ent_add, Pi.add_apply]; rfl)
    (fun k e₁ he₁ h₁ ↦ by
      rw [mul_smul_comm, ← h₁]; unfold evalDualMat
      simp_rw [Finset.smul_sum, ← map_smul]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
        Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      change evalDualPairE data dj (T.deg i) a b c d _ (TwistCol.ent TUd (TwistBim.envActEntry data _ G c d (k • e₁)) i) = _
      rw [map_smul]; rfl)
    (fun tP tQ P Q hP hQ _ ↦ ?_) he
  unfold evalDualMat
  simp_rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have hterm : ∀ c' d' i,
      evalDualPairE data dj (T.deg i) a b c' d' (TwistCol.ent _ (X.val a b) i)
        (TwistCol.ent TUd (TwistBim.envActEntry data (TwistCol.module TUd) G c' d' (pt B P Q)) i) =
      ∑ c, ∑ d, evalDualPairE data dj (T.deg i) a b c' d' (TwistCol.ent _ (X.val a b) i)
        (((tP * m).negOnePow : ℤ) • (((m + data.deg d - data.deg c) * (tP + data.deg c - data.deg c')).negOnePow : ℤ) •
          (TwistCol.ent TUd (G.val c d) i * pt U (TwistEnd.val data P c' c) 1 * pt U 1 (TwistEnd.val data Q d d'))) := fun c' d' i ↦ by
    rw [TwistBim.envActEntry_pt, tw_of_mem B m hP, TwistCol.ent_sum, Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [TwistCol.ent_sum, Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [dlp_twistEnd_val_zsmul, bimLMul_zsmul_left, bimRMul_zsmul_left,
      TwistCol.ent_zsmul, Pi.smul_apply, ed_bimRMul_twistCol, ed_bimLMul_twistCol TUd (hP c' c),
      smul_mul_assoc]
  have hpair : ∀ c d c' d' i (u v : (E U).A),
      u ∈ (E U).grading (dj + data.deg b - data.deg a - T.deg i) →
      v ∈ (E U).grading (m + data.deg d - data.deg c + T.deg i) →
      evalDualPairE data dj (T.deg i) a b c' d' u
        (((tP * m).negOnePow : ℤ) • (((m + data.deg d - data.deg c) * (tP + data.deg c - data.deg c')).negOnePow : ℤ) •
          (v * pt U (TwistEnd.val data P c' c) 1 * pt U 1 (TwistEnd.val data Q d d'))) =
      evalDualPairE data dj (T.deg i) a b c d u v *
        pt B (TwistEnd.single data c' c (TwistEnd.val data P c' c))
          (TwistEnd.single data d d' (TwistEnd.val data Q d d')) := fun c d c' d' i u v hu hv ↦ by
    refine ed_induction_pt_mem U
      (by simp [evalDualPairE_zero_left, zero_mul])
      (fun _ _ _ _ h₁ h₂ ↦ by simp only [evalDualPairE_add_left, add_mul, h₁, h₂])
      (fun k _ _ h₁ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_mul_assoc, h₁])
      (fun p q u₁ u₂ hu₁ hu₂ hpq ↦ ?_) hu
    refine ed_induction_pt_mem U
      (by simp [zero_mul, map_zero])
      (fun _ _ _ _ h₁ h₂ ↦ by simp only [add_mul, smul_add, map_add, h₁, h₂])
      (fun k _ _ h₁ ↦ by simp only [smul_mul_assoc, smul_comm (_ : ℤ) k, map_smul, h₁])
      (fun r s v₁ v₂ hv₁ hv₂ hrs ↦ ?_) hv
    have hPm := hP c' c
    have hQm := hQ d d'
    rw [pt_mul U hv₁ hv₂ hPm h1U, Units.smul_def, mul_one, smul_mul_assoc, pt_mul_pt_one,
      map_zsmul, map_zsmul, map_zsmul,
      evalDualPairE_pt_mem data dj (T.deg i) a b c' d' hu₁ (SetLike.mul_mem_graded hPm hv₁),
      evalDualPairE_pt_mem data dj (T.deg i) a b c d hu₁ hv₁,
      smul_mul_assoc, pt_mul B
        (TwistEnd.single_mem data c b (SetLike.mul_mem_graded hv₁ hu₂))
        (TwistEnd.single_mem data a d (SetLike.mul_mem_graded hu₁ hv₂))
        (TwistEnd.single_mem data c' c hPm)
        (TwistEnd.single_mem data d d' hQm),
      Units.smul_def, ed_te_single_mul_single, ed_te_single_mul_single,
      ite_eq_left rfl, ite_eq_left rfl]
    have hL : TwistEnd.val data P c' c * data.f c * (v₁ * u₂) = TwistEnd.val data P c' c * v₁ * u₂ := by
      rw [(P.cut c' c).2, mul_assoc]
    have hR : u₁ * v₂ * data.f d * TwistEnd.val data Q d d' = u₁ * (v₂ * TwistEnd.val data Q d d') := by
      rw [mul_assoc (u₁ * v₂), (Q.cut d d').1, mul_assoc]
    rw [hL, hR]; simp only [smul_smul]
    congr 1
    have hS : ∀ x y : ℤ, ((x : ℤ).negOnePow : ℤ) * ((y : ℤ).negOnePow : ℤ) = ((x + y).negOnePow : ℤ) :=
      fun x y ↦ by rw [← Units.val_mul, ← Int.negOnePow_add]
    have hdj : dj = p + q + data.deg a - data.deg b + T.deg i := by omega
    have hm : m = r + s + data.deg c - data.deg d - T.deg i := by omega
    simp only [hS]; apply dlp_negOnePow_eq; rw [hdj, hm]
    exact ⟨data.deg c * r + data.deg c * s - data.deg c' * r - data.deg c' * s + r * tP + s * tP, by ring⟩
  have hsum_single : ∀ c d i,
      ∑ c' : α, ∑ d' : α,
        evalDualPairE data dj (T.deg i) a b c d (TwistCol.ent _ (X.val a b) i) (TwistCol.ent TUd (G.val c d) i) *
          pt B (TwistEnd.single data c' c (TwistEnd.val data P c' c))
            (TwistEnd.single data d d' (TwistEnd.val data Q d d')) =
      evalDualPairE data dj (T.deg i) a b c d (TwistCol.ent _ (X.val a b) i) (TwistCol.ent TUd (G.val c d) i) *
        pt B P Q := fun c d i ↦ by
    have h1 : ∀ c', ∑ d' : α, evalDualPairE data dj (T.deg i) a b c d (TwistCol.ent _ (X.val a b) i) (TwistCol.ent TUd (G.val c d) i) * pt B (TwistEnd.single data c' c (TwistEnd.val data P c' c)) (TwistEnd.single data d d' (TwistEnd.val data Q d d')) = evalDualPairE data dj (T.deg i) a b c d (TwistCol.ent _ (X.val a b) i) (TwistCol.ent TUd (G.val c d) i) * pt B (TwistEnd.single data c' c (TwistEnd.val data P c' c)) (∑ d' : α, TwistEnd.single data d d' (TwistEnd.val data Q d d')) := fun c' ↦ by rw [← Finset.mul_sum, ← pt_sum_right B]
    rw [Finset.sum_congr rfl fun c' _ ↦ h1 c', ← Finset.mul_sum, ← pt_sum_left B]
    generalize TwistCol.ent (TwistCol.push (envMap ψ) T) (X.val a b) i = u
    generalize TwistCol.ent TUd (G.val c d) i = v
    induction u using induction_pt U with
    | h0 => rw [evalDualPairE_zero_left, zero_mul, zero_mul]
    | hadd _ _ h₁ h₂ => rw [evalDualPairE_add_left, add_mul, add_mul, h₁, h₂]
    | hpt p q u₁ u₂ hu₁ hu₂ =>
    induction v using induction_pt U with
    | h0 => rw [map_zero, zero_mul, zero_mul]
    | hadd _ _ h₁ h₂ => rw [map_add, add_mul, add_mul, h₁, h₂]
    | hpt r s v₁ v₂ hv₁ hv₂ =>
    rw [evalDualPairE_pt_mem data dj (T.deg i) a b c d hu₁ hv₁, smul_mul_assoc, smul_mul_assoc]
    congr 1
    have hP_sum_mem : (∑ c' : α, (TwistEnd.single data c' c (TwistEnd.val data P c' c) : B.A)) ∈ B.grading tP :=
      Submodule.sum_mem _ fun c' _ ↦ by
        have h := TwistEnd.single_mem data c' c (hP c' c)
        rwa [show tP + data.deg c - data.deg c' - data.deg c + data.deg c' = tP from by ring] at h
    have hQ_sum_mem : (∑ d' : α, (TwistEnd.single data d d' (TwistEnd.val data Q d d') : B.A)) ∈ B.grading tQ :=
      Submodule.sum_mem _ fun d' _ ↦ by
        have h := TwistEnd.single_mem data d d' (hQ d d')
        rwa [show tQ + data.deg d' - data.deg d - data.deg d' + data.deg d = tQ from by ring] at h
    rw [pt_mul B (TwistEnd.single_mem data c b (SetLike.mul_mem_graded hv₁ hu₂))
        (TwistEnd.single_mem data a d (SetLike.mul_mem_graded hu₁ hv₂)) hP_sum_mem hQ_sum_mem,
      pt_mul B (TwistEnd.single_mem data c b (SetLike.mul_mem_graded hv₁ hu₂))
        (TwistEnd.single_mem data a d (SetLike.mul_mem_graded hu₁ hv₂)) hP hQ]
    congr 1
    refine congrArg₂ (pt B) ?_ ?_
    · rw [Finset.sum_mul, ed_te_mul_single_sum]
      exact Finset.sum_congr rfl fun c' _ ↦ by
        rw [ed_te_single_mul_single, ite_eq_left rfl, (P.cut c' c).2]
    · rw [Finset.mul_sum, ed_te_single_mul_sum]
      exact Finset.sum_congr rfl fun d' _ ↦ by
        rw [ed_te_single_mul_single, ite_eq_left rfl, mul_assoc (u₁ * v₂), (Q.cut d d').1]
  have hv_mem : ∀ c d i, TwistCol.ent TUd (G.val c d) i ∈ (E U).grading (m + data.deg d - data.deg c + T.deg i) :=
    fun c d i ↦ by
      have h := G.mem c d i
      change _ ∈ (E U).grading (m + data.deg d - data.deg c - -T.deg i) at h
      rwa [sub_neg_eq_add] at h
  calc ∑ c', ∑ d', ∑ i, evalDualPairE data dj (T.deg i) a b c' d' (TwistCol.ent _ (X.val a b) i)
        (TwistCol.ent TUd (TwistBim.envActEntry data (TwistCol.module TUd) G c' d' (pt B P Q)) i)
      = ∑ c', ∑ d', ∑ i, ∑ c, ∑ d,
          evalDualPairE data dj (T.deg i) a b c d (TwistCol.ent _ (X.val a b) i) (TwistCol.ent TUd (G.val c d) i) *
            pt B (TwistEnd.single data c' c (TwistEnd.val data P c' c))
              (TwistEnd.single data d d' (TwistEnd.val data Q d d')) := by
        refine Finset.sum_congr rfl fun c' _ ↦ Finset.sum_congr rfl fun d' _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hterm c' d' i]
        exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦
          hpair c d c' d' i _ _ (X.mem a b i) (hv_mem c d i)
    _ = ∑ c, ∑ d, ∑ i, ∑ c', ∑ d',
          evalDualPairE data dj (T.deg i) a b c d (TwistCol.ent _ (X.val a b) i) (TwistCol.ent TUd (G.val c d) i) *
            pt B (TwistEnd.single data c' c (TwistEnd.val data P c' c))
              (TwistEnd.single data d d' (TwistEnd.val data Q d d')) := by
        let F : α → α → ι → α → α → (E B).A := fun c' d' i c d ↦
          evalDualPairE data dj (T.deg i) a b c d (TwistCol.ent _ (X.val a b) i) (TwistCol.ent TUd (G.val c d) i) *
            pt B (TwistEnd.single data c' c (TwistEnd.val data P c' c))
              (TwistEnd.single data d d' (TwistEnd.val data Q d d'))
        change ∑ c', ∑ d', ∑ i, ∑ c, ∑ d, F c' d' i c d = ∑ c, ∑ d, ∑ i, ∑ c', ∑ d', F c' d' i c d
        have sw2 : ∀ {γ₁ γ₂ : Type} [Fintype γ₁] [Fintype γ₂] (g : γ₁ → γ₂ → (E B).A),
            ∑ x, ∑ y, g x y = ∑ y, ∑ x, g x y := fun _ ↦ Finset.sum_comm
        calc ∑ c', ∑ d', ∑ i, ∑ c, ∑ d, F c' d' i c d
            = ∑ c', ∑ d', ∑ c, ∑ i, ∑ d, F c' d' i c d := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ c', ∑ c, ∑ d', ∑ i, ∑ d, F c' d' i c d := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ c, ∑ c', ∑ d', ∑ i, ∑ d, F c' d' i c d := Finset.sum_comm
          _ = ∑ c, ∑ c', ∑ d', ∑ d, ∑ i, F c' d' i c d := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ c, ∑ c', ∑ d, ∑ d', ∑ i, F c' d' i c d := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ c, ∑ d, ∑ c', ∑ d', ∑ i, F c' d' i c d := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ c, ∑ d, ∑ c', ∑ i, ∑ d', F c' d' i c d := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ c, ∑ d, ∑ i, ∑ c', ∑ d', F c' d' i c d := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ i,
          evalDualPairE data dj (T.deg i) a b c d (TwistCol.ent _ (X.val a b) i) (TwistCol.ent TUd (G.val c d) i) *
            pt B P Q :=
        Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun i _ ↦
          hsum_single c d i

private lemma evalDualMat_envAct_left_pair (data : TwistCol.Data U α)
    {dj m de di tP tQ : ℤ} (hpq : tP + tQ = de)
    {P Q : TwistEnd.Mat data} (hP : P ∈ (TwistEnd.dga data).grading tP)
    (hQ : Q ∈ (TwistEnd.dga data).grading tQ)
    (a b a' b' c d : α) {u v : (E U).A}
    (hu : u ∈ (E U).grading (dj + data.deg b - data.deg a - di))
    (hv : v ∈ (E U).grading (m + data.deg d - data.deg c + di)) :
    evalDualPairE data (dj + de) di a' b' c d
      (((tP * dj).negOnePow : ℤ) • (((dj + data.deg b - data.deg a) * (tP + data.deg a - data.deg a')).negOnePow : ℤ) •
        (u * pt U (TwistEnd.val data P a' a) 1 * pt U 1 (TwistEnd.val data Q b b'))) v =
    (((dj * de).negOnePow : ℤ) * ((tP * tQ).negOnePow : ℤ)) •
      (pt (TwistEnd.dga data) (TwistEnd.single data b b' (TwistEnd.val data Q b b'))
        (TwistEnd.single data a' a (TwistEnd.val data P a' a)) *
      evalDualPairE data dj di a b c d u v) := by
  let B := TwistEnd.dga data
  have h1U : (1 : U.A) ∈ U.grading 0 := SetLike.one_mem_graded U.grading
  refine ed_induction_pt_mem U
    (by simp [zero_mul, mul_zero])
    (fun _ _ _ _ h₁ h₂ ↦ by simp only [add_mul, smul_add, evalDualPairE_add_left, mul_add, h₁, h₂])
    (fun k _ _ h₁ ↦ by
      simp only [smul_mul_assoc, smul_comm (_ : ℤ) k, map_smul, LinearMap.smul_apply, mul_smul_comm, h₁])
    (fun p q u₁ u₂ hu₁ hu₂ hpu ↦ ?_) hu
  refine ed_induction_pt_mem U
    (by simp [map_zero, mul_zero])
    (fun _ _ _ _ h₁ h₂ ↦ by simp only [map_add, mul_add, smul_add, h₁, h₂])
    (fun k _ _ h₁ ↦ by simp only [map_smul, mul_smul_comm, smul_comm (_ : ℤ) k, h₁])
    (fun r s v₁ v₂ hv₁ hv₂ _ ↦ ?_) hv
  have hPm := hP a' a
  have hQm := hQ b b'
  rw [pt_mul U hu₁ hu₂ hPm h1U, Units.smul_def, mul_one, smul_mul_assoc, pt_mul_pt_one,
    evalDualPairE_zsmul_left, evalDualPairE_zsmul_left, evalDualPairE_zsmul_left,
    evalDualPairE_pt_mem data (dj + de) di a' b' c d (SetLike.mul_mem_graded hPm hu₁) hv₁,
    evalDualPairE_pt_mem data dj di a b c d hu₁ hv₁,
    mul_smul_comm, pt_mul B
      (TwistEnd.single_mem data b b' hQm)
      (TwistEnd.single_mem data a' a hPm)
      (TwistEnd.single_mem data c b (SetLike.mul_mem_graded hv₁ hu₂))
      (TwistEnd.single_mem data a d (SetLike.mul_mem_graded hu₁ hv₂)),
    Units.smul_def, ed_te_single_mul_single, ed_te_single_mul_single,
    ite_eq_left rfl, ite_eq_left rfl, smul_smul, smul_smul, smul_smul, smul_smul]
  have hL : v₁ * u₂ * data.f b * TwistEnd.val data Q b b' = v₁ * (u₂ * TwistEnd.val data Q b b') := by
    rw [mul_assoc (v₁ * u₂), (Q.cut b b').1, mul_assoc]
  have hR : TwistEnd.val data P a' a * data.f a * (u₁ * v₂) = TwistEnd.val data P a' a * u₁ * v₂ := by
    rw [(P.cut a' a).2, mul_assoc]
  rw [hL, hR]; simp only [smul_smul]
  congr 1
  have hS : ∀ x y : ℤ, ((x : ℤ).negOnePow : ℤ) * ((y : ℤ).negOnePow : ℤ) = ((x + y).negOnePow : ℤ) :=
    fun x y ↦ by rw [← Units.val_mul, ← Int.negOnePow_add]
  have hdj : dj = p + q + data.deg a - data.deg b + di := by omega
  simp only [hS]; apply dlp_negOnePow_eq; rw [← hpq, hdj]
  obtain ⟨kt, hkt⟩ := Int.even_mul_succ_self tP
  exact ⟨kt + (data.deg a * di + data.deg a * p + data.deg a * q + data.deg a * tP -
    data.deg a' * di - data.deg a' * p - data.deg a' * q + data.deg b * tQ +
    2 * di * tP + 2 * p * tP + q * tP - q * tQ), by
    have hkt' : tP * tP + tP = kt + kt := by linear_combination hkt
    linear_combination hkt'⟩

private lemma evalDualMat_envAct_left_sum (data : TwistCol.Data U α)
    {dj di tP tQ : ℤ} {P Q : TwistEnd.Mat data}
    (hP : P ∈ (TwistEnd.dga data).grading tP) (hQ : Q ∈ (TwistEnd.dga data).grading tQ)
    (a b c d : α) (u v : (E U).A) :
    ∑ a' : α, ∑ b' : α,
      pt (TwistEnd.dga data) (TwistEnd.single data b b' (TwistEnd.val data Q b b'))
        (TwistEnd.single data a' a (TwistEnd.val data P a' a)) *
      evalDualPairE data dj di a b c d u v =
    pt (TwistEnd.dga data) Q P * evalDualPairE data dj di a b c d u v := by
  let B := TwistEnd.dga data
  have h1 : ∀ a', ∑ b' : α, pt B (TwistEnd.single data b b' (TwistEnd.val data Q b b'))
        (TwistEnd.single data a' a (TwistEnd.val data P a' a)) * evalDualPairE data dj di a b c d u v =
      pt B (∑ b' : α, TwistEnd.single data b b' (TwistEnd.val data Q b b'))
        (TwistEnd.single data a' a (TwistEnd.val data P a' a)) * evalDualPairE data dj di a b c d u v :=
    fun a' ↦ by rw [← Finset.sum_mul, ← pt_sum_left B]
  rw [Finset.sum_congr rfl fun a' _ ↦ h1 a', ← Finset.sum_mul, ← pt_sum_right B]
  clear h1
  induction u using induction_pt U with
  | h0 => rw [evalDualPairE_zero_left, mul_zero, mul_zero]
  | hadd _ _ h₁ h₂ => rw [evalDualPairE_add_left, mul_add, mul_add, h₁, h₂]
  | hpt p q u₁ u₂ hu₁ hu₂ =>
  induction v using induction_pt U with
  | h0 => rw [map_zero, mul_zero, mul_zero]
  | hadd _ _ h₁ h₂ => rw [map_add, mul_add, mul_add, h₁, h₂]
  | hpt r s v₁ v₂ hv₁ hv₂ =>
  rw [evalDualPairE_pt_mem data dj di a b c d hu₁ hv₁, mul_smul_comm, mul_smul_comm]
  congr 1
  have hP_sum_mem : (∑ a' : α, (TwistEnd.single data a' a (TwistEnd.val data P a' a) : B.A)) ∈ B.grading tP :=
    Submodule.sum_mem _ fun a' _ ↦ by
      have h := TwistEnd.single_mem data a' a (hP a' a)
      rwa [show tP + data.deg a - data.deg a' - data.deg a + data.deg a' = tP from by ring] at h
  have hQ_sum_mem : (∑ b' : α, (TwistEnd.single data b b' (TwistEnd.val data Q b b') : B.A)) ∈ B.grading tQ :=
    Submodule.sum_mem _ fun b' _ ↦ by
      have h := TwistEnd.single_mem data b b' (hQ b b')
      rwa [show tQ + data.deg b' - data.deg b - data.deg b' + data.deg b = tQ from by ring] at h
  rw [pt_mul B hQ_sum_mem hP_sum_mem
      (TwistEnd.single_mem data c b (SetLike.mul_mem_graded hv₁ hu₂))
      (TwistEnd.single_mem data a d (SetLike.mul_mem_graded hu₁ hv₂)),
    pt_mul B hQ hP
      (TwistEnd.single_mem data c b (SetLike.mul_mem_graded hv₁ hu₂))
      (TwistEnd.single_mem data a d (SetLike.mul_mem_graded hu₁ hv₂))]
  congr 1
  refine congrArg₂ (pt B) ?_ ?_
  · rw [Finset.mul_sum, ed_te_single_mul_sum]
    exact Finset.sum_congr rfl fun b' _ ↦ by
      rw [ed_te_single_mul_single, ite_eq_left rfl, mul_assoc (v₁ * u₂), (Q.cut b b').1]
  · rw [Finset.sum_mul, ed_te_mul_single_sum]
    exact Finset.sum_congr rfl fun a' _ ↦ by
      rw [ed_te_single_mul_single, ite_eq_left rfl, (P.cut a' a).2]

private lemma ed_sum5_rot {α ι M : Type*} [Fintype α] [Fintype ι] [AddCommMonoid M]
    (H : α → α → α → α → ι → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ i, H a b c d i = ∑ c, ∑ d, ∑ i, ∑ a, ∑ b, H a b c d i := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, ∑ i, H a b c d i
      = ∑ a, ∑ c, ∑ b, ∑ d, ∑ i, H a b c d i := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, ∑ d, ∑ i, H a b c d i := Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, ∑ i, H a b c d i := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, ∑ i, H a b c d i := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ i, ∑ b, H a b c d i := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ i, ∑ a, ∑ b, H a b c d i := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma ed_sum7_swap {α ι M : Type*} [Fintype α] [Fintype ι] [AddCommMonoid M]
    (F : α → α → α → α → ι → α → α → M) :
    ∑ a', ∑ b', ∑ c, ∑ d, ∑ i, ∑ a, ∑ b, F a' b' c d i a b =
      ∑ a, ∑ b, ∑ c, ∑ d, ∑ i, ∑ a', ∑ b', F a' b' c d i a b := by
  rw [ed_sum5_rot (fun a' b' c d i ↦ ∑ a, ∑ b, F a' b' c d i a b),
    ed_sum5_rot (fun a b c d i ↦ ∑ a', ∑ b', F a' b' c d i a b)]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  calc ∑ a', ∑ b', ∑ a, ∑ b, F a' b' c d i a b
      = ∑ a', ∑ a, ∑ b', ∑ b, F a' b' c d i a b := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ a, ∑ a', ∑ b', ∑ b, F a' b' c d i a b := Finset.sum_comm
    _ = ∑ a, ∑ a', ∑ b, ∑ b', F a' b' c d i a b := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ a', ∑ b', F a' b' c d i a b := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma evalDualMat_envAct_left_pt {A : DifferentialGradedAlgebra.{0, 0} R} (data : TwistCol.Data U α)
    (ψ : A.Hom U) {ι : Type} [Fintype ι] [DecidableEq ι] (T : TwistCol.Data (E A) ι)
    {dj m de tP tQ : ℤ} (hpq : tP + tQ = de)
    (X : TwistBim data (TwistCol.module (TwistCol.push (envMap ψ) T)) dj)
    (G : TwistBim data (TwistCol.module (TwistCol.push (envMap ψ) (bimDualData A T))) m)
    {P Q : TwistEnd.Mat data} (hP : P ∈ (TwistEnd.dga data).grading tP)
    (hQ : Q ∈ (TwistEnd.dga data).grading tQ) :
    evalDualMat data ψ T (dj + de) m (TwistBim.envAct data _ X (hpq ▸ pt_mem (TwistEnd.dga data) hP hQ)) G =
      ((dj * de).negOnePow : ℤ) • (envSwapLin (TwistEnd.dga data) (pt (TwistEnd.dga data) P Q) * evalDualMat data ψ T dj m X G) := by
  let B := TwistEnd.dga data
  let TU := TwistCol.push (envMap ψ) T
  let TUd := TwistCol.push (envMap ψ) (bimDualData A T)
  rw [envSwapLin_pt B hP hQ, smul_mul_assoc, smul_smul]
  unfold evalDualMat
  have hterm : ∀ a' b' c d i,
      evalDualPairE data (dj + de) (T.deg i) a' b' c d
        (TwistCol.ent TU (TwistBim.envActEntry data (TwistCol.module TU) X a' b' (pt B P Q)) i)
        (TwistCol.ent TUd (G.val c d) i) =
      ∑ a, ∑ b, evalDualPairE data (dj + de) (T.deg i) a' b' c d
        (((tP * dj).negOnePow : ℤ) • (((dj + data.deg b - data.deg a) * (tP + data.deg a - data.deg a')).negOnePow : ℤ) •
          (TwistCol.ent TU (X.val a b) i * pt U (TwistEnd.val data P a' a) 1 * pt U 1 (TwistEnd.val data Q b b')))
        (TwistCol.ent TUd (G.val c d) i) := fun a' b' c d i ↦ by
    rw [TwistBim.envActEntry_pt, tw_of_mem B dj hP, TwistCol.ent_sum, Finset.sum_apply, evalDualPairE_sum_left]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [TwistCol.ent_sum, Finset.sum_apply, evalDualPairE_sum_left]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [dlp_twistEnd_val_zsmul, bimLMul_zsmul_left, bimRMul_zsmul_left,
      TwistCol.ent_zsmul, Pi.smul_apply, ed_bimRMul_twistCol, ed_bimLMul_twistCol TU (hP a' a),
      smul_mul_assoc]
  have hv_mem : ∀ c d i, TwistCol.ent TUd (G.val c d) i ∈ (E U).grading (m + data.deg d - data.deg c + T.deg i) :=
    fun c d i ↦ by
      have h := G.mem c d i
      change _ ∈ (E U).grading (m + data.deg d - data.deg c - -T.deg i) at h
      rwa [sub_neg_eq_add] at h
  have hstep1 : ∑ a', ∑ b', ∑ c, ∑ d, ∑ i, evalDualPairE data (dj + de) (T.deg i) a' b' c d
        (TwistCol.ent TU (TwistBim.envActEntry data (TwistCol.module TU) X a' b' (pt B P Q)) i)
        (TwistCol.ent TUd (G.val c d) i) =
      (((dj * de).negOnePow : ℤ) * ((tP * tQ).negOnePow : ℤ)) •
        ∑ a', ∑ b', ∑ c, ∑ d, ∑ i, ∑ a, ∑ b,
          pt B (TwistEnd.single data b b' (TwistEnd.val data Q b b'))
            (TwistEnd.single data a' a (TwistEnd.val data P a' a)) *
          evalDualPairE data dj (T.deg i) a b c d (TwistCol.ent TU (X.val a b) i) (TwistCol.ent TUd (G.val c d) i) := by
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun a' _ ↦ ?_
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun b' _ ↦ ?_
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hterm a' b' c d i, Finset.smul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    exact evalDualMat_envAct_left_pair data hpq hP hQ a b a' b' c d (X.mem a b i) (hv_mem c d i)
  have hpush : pt B Q P * ∑ a, ∑ b, ∑ c, ∑ d, ∑ i,
        evalDualPairE data dj (T.deg i) a b c d (TwistCol.ent TU (X.val a b) i) (TwistCol.ent TUd (G.val c d) i) =
      ∑ a, ∑ b, ∑ c, ∑ d, ∑ i, ∑ a', ∑ b',
        pt B (TwistEnd.single data b b' (TwistEnd.val data Q b b'))
          (TwistEnd.single data a' a (TwistEnd.val data P a' a)) *
        evalDualPairE data dj (T.deg i) a b c d (TwistCol.ent TU (X.val a b) i) (TwistCol.ent TUd (G.val c d) i) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (evalDualMat_envAct_left_sum data hP hQ a b c d _ _).symm
  have hswap := ed_sum7_swap fun a' b' c d i a b ↦
    pt B (TwistEnd.single data b b' (TwistEnd.val data Q b b'))
      (TwistEnd.single data a' a (TwistEnd.val data P a' a)) *
    evalDualPairE data dj (T.deg i) a b c d (TwistCol.ent TU (X.val a b) i) (TwistCol.ent TUd (G.val c d) i)
  refine hstep1.trans ((congrArg (((((dj * de).negOnePow : ℤ) * ((tP * tQ).negOnePow : ℤ)) • ·)) hswap).trans ?_)
  exact congrArg _ hpush.symm

lemma evalDualMat_envAct_left {A : DifferentialGradedAlgebra.{0, 0} R} (data : TwistCol.Data U α)
    (ψ : A.Hom U) {ι : Type} [Fintype ι] [DecidableEq ι] (T : TwistCol.Data (E A) ι)
    {dj m de : ℤ}
    (X : TwistBim data (TwistCol.module (TwistCol.push (envMap ψ) T)) dj)
    (G : TwistBim data (TwistCol.module (TwistCol.push (envMap ψ) (bimDualData A T))) m)
    {e : (E (TwistEnd.dga data)).A} (he : e ∈ (E (TwistEnd.dga data)).grading de) :
    evalDualMat data ψ T (dj + de) m (TwistBim.envAct data _ X he) G =
      ((dj * de).negOnePow : ℤ) • (envSwapLin (TwistEnd.dga data) e * evalDualMat data ψ T dj m X G) := by
  let B := TwistEnd.dga data
  let TU := TwistCol.push (envMap ψ) T
  let TUd := TwistCol.push (envMap ψ) (bimDualData A T)
  refine ed_induction_pt_mem_mat data
    (by
      have h0 : TwistBim.envAct data (TwistCol.module TU) X (Submodule.zero_mem ((E B).grading de)) = 0 :=
        TwistBim.ext fun _ _ ↦ map_zero _
      rw [h0, map_zero, zero_mul, smul_zero]; unfold evalDualMat
      exact Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun c _ ↦
        Finset.sum_eq_zero fun d _ ↦ Finset.sum_eq_zero fun i _ ↦ by
          change evalDualPairE data (dj + de) (T.deg i) a b c d 0 _ = 0
          exact evalDualPairE_zero_left _ _ _ _ _ _ _ _)
    (fun e₁ e₂ he₁ he₂ h₁ h₂ ↦ by
      rw [map_add, add_mul, smul_add, ← h₁, ← h₂]; unfold evalDualMat
      simp_rw [← Finset.sum_add_distrib, ← evalDualPairE_add_left]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
        Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      change evalDualPairE data (dj + de) (T.deg i) a b c d (TwistCol.ent TU (TwistBim.envActEntry data _ X a b (e₁ + e₂)) i) _ = _
      rw [map_add, TwistCol.ent_add, Pi.add_apply]; rfl)
    (fun k e₁ he₁ h₁ ↦ by
      rw [map_smul, smul_mul_assoc, smul_comm (_ : ℤ) k, ← h₁]; unfold evalDualMat
      simp_rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
        Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show k • evalDualPairE data (dj + de) (T.deg i) a b c d _ (TwistCol.ent TUd (G.val c d) i) =
          evalDualPairE data (dj + de) (T.deg i) a b c d (k • _) (TwistCol.ent TUd (G.val c d) i) from
        (by rw [map_smul, LinearMap.smul_apply])]
      change evalDualPairE data (dj + de) (T.deg i) a b c d (TwistCol.ent TU (TwistBim.envActEntry data _ X a b (k • e₁)) i) _ = _
      rw [map_smul]; rfl)
    (fun _ _ _ _ hP hQ hpq ↦ evalDualMat_envAct_left_pt data ψ T hpq X G hP hQ) he

set_option maxHeartbeats 800000 in
lemma evalDualMat_d {A : DifferentialGradedAlgebra.{0, 0} R} (data : TwistCol.Data U α)
    (ψ : A.Hom U) {ι : Type} [Fintype ι] [DecidableEq ι] (T : TwistCol.Data (E A) ι)
    (dj m : ℤ)
    (X : TwistBim data (TwistCol.module (TwistCol.push (envMap ψ) T)) dj)
    (G : TwistBim data (TwistCol.module (TwistCol.push (envMap ψ) (bimDualData A T))) m) :
    (dj.negOnePow : ℤ) • (E (TwistEnd.dga data)).d (evalDualMat data ψ T dj m X G) =
      evalDualMat data ψ T dj (m + 1) X (TwistBim.d G) +
      (dj.negOnePow : ℤ) • evalDualMat data ψ T (dj + 1) m (TwistBim.d X) G := by
  let B := TwistEnd.dga data
  let TU := TwistCol.push (envMap ψ) T
  let TUd := TwistCol.push (envMap ψ) (bimDualData A T)
  have hv_mem : ∀ c d i, TwistCol.ent TUd (G.val c d) i ∈ (E U).grading (m + data.deg d - data.deg c + T.deg i) :=
    fun c d i ↦ by
      have h := G.mem c d i
      change _ ∈ (E U).grading (m + data.deg d - data.deg c - -T.deg i) at h
      rwa [sub_neg_eq_add] at h
  have hS : ∀ x y : ℤ, ((x : ℤ).negOnePow : ℤ) * ((y : ℤ).negOnePow : ℤ) = ((x + y).negOnePow : ℤ) :=
    fun x y ↦ by rw [← Units.val_mul, ← Int.negOnePow_add]
  have hdG : ∀ c d i, TwistCol.ent TUd ((TwistBim.d G).val c d) i =
      (∑ c' : α, (((m + data.deg d - data.deg c') * (data.deg c' - data.deg c + 1)).negOnePow : ℤ) •
        (TwistCol.ent TUd (G.val c' d) i * pt U (data.δ c c') 1)) +
      (∑ k : ι, TwistCol.sgn data c • (TUd.δ i k * TwistCol.ent TUd (G.val c d) k)) +
      ((data.deg c + T.deg i).negOnePow : ℤ) • (E U).d (TwistCol.ent TUd (G.val c d) i) -
      (m.negOnePow : ℤ) • (∑ d' : α, TwistCol.ent TUd (G.val c d') i * pt U 1 (data.δ d' d)) := fun c d i ↦ by
    dsimp only [TwistBim.d]
    rw [ed_ent_sub, TwistCol.ent_add, Pi.add_apply,
      TwistCol.ent_sum, Finset.sum_apply, TwistCol.ent_zsmul, Pi.smul_apply,
      TwistCol.ent_d, TwistCol.ent_zsmul, Pi.smul_apply, TwistCol.ent_sum, Finset.sum_apply,
      smul_add, Finset.smul_sum, smul_smul, ← add_assoc]
    rw [Finset.sum_congr rfl fun c' _ ↦ ed_bimLMul_twistCol TUd (data.δ_mem c c') _ _,
      Finset.sum_congr rfl fun d' _ ↦ ed_bimRMul_twistCol TUd _ _ _]
    congr 3
    simp only [TwistCol.sgn, hS]
    exact dlp_negOnePow_eq ⟨-T.deg i, by change data.deg c + -T.deg i - (data.deg c + T.deg i) = _; ring⟩
  have hdX : ∀ a b i, TwistCol.ent TU ((TwistBim.d X).val a b) i =
      (∑ a' : α, (((dj + data.deg b - data.deg a') * (data.deg a' - data.deg a + 1)).negOnePow : ℤ) •
        (TwistCol.ent TU (X.val a' b) i * pt U (data.δ a a') 1)) +
      (∑ k : ι, TwistCol.sgn data a • (TU.δ i k * TwistCol.ent TU (X.val a b) k)) +
      ((data.deg a + T.deg i).negOnePow : ℤ) • (E U).d (TwistCol.ent TU (X.val a b) i) -
      (dj.negOnePow : ℤ) • (∑ b' : α, TwistCol.ent TU (X.val a b') i * pt U 1 (data.δ b' b)) := fun a b i ↦ by
    dsimp only [TwistBim.d]
    rw [ed_ent_sub, TwistCol.ent_add, Pi.add_apply,
      TwistCol.ent_sum, Finset.sum_apply, TwistCol.ent_zsmul, Pi.smul_apply,
      TwistCol.ent_d, TwistCol.ent_zsmul, Pi.smul_apply, TwistCol.ent_sum, Finset.sum_apply,
      smul_add, Finset.smul_sum, smul_smul, ← add_assoc]
    rw [Finset.sum_congr rfl fun a' _ ↦ ed_bimLMul_twistCol TU (data.δ_mem a a') _ _,
      Finset.sum_congr rfl fun b' _ ↦ ed_bimRMul_twistCol TU _ _ _]
    congr 3
    simp only [TwistCol.sgn, hS]; rfl
  have hint : ∀ a b c d,
      (∑ i : ι, ∑ k : ι, TwistCol.sgn data c •
        evalDualPairE data dj (T.deg i) a b c d (TwistCol.ent TU (X.val a b) i) (TUd.δ i k * TwistCol.ent TUd (G.val c d) k)) +
      (dj.negOnePow : ℤ) • (∑ i : ι, ∑ k : ι, TwistCol.sgn data a •
        evalDualPairE data (dj + 1) (T.deg i) a b c d (TU.δ i k * TwistCol.ent TU (X.val a b) k) (TwistCol.ent TUd (G.val c d) i)) = 0 := fun a b c d ↦ by
    rw [Finset.sum_comm (f := fun i k ↦ TwistCol.sgn data c •
      evalDualPairE data dj (T.deg i) a b c d (TwistCol.ent TU (X.val a b) i) (TUd.δ i k * TwistCol.ent TUd (G.val c d) k)),
      Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hδ_eq : TUd.δ k i = -(((T.deg k * (1 + T.deg i)).negOnePow : ℤ) • envSwapLin U (TU.δ i k)) := by
      change (envMap ψ).toAlgebraHom ((bimDualData A T).δ k i) = _
      rw [ed_bimDual_δ, map_neg, map_zsmul, ed_envMap_envSwapLin]; rfl
    rw [hδ_eq]
    exact evalDualPairE_internal_delta data dj (T.deg i) (T.deg k) a b c d (TU.δ_mem i k)
  unfold evalDualMat
  change (dj.negOnePow : ℤ) • (E B).d (∑ a, ∑ b, ∑ c, ∑ d, ∑ i,
      evalDualPairE data dj (T.deg i) a b c d (TwistCol.ent TU (X.val a b) i) (TwistCol.ent TUd (G.val c d) i)) = _
  simp_rw [map_sum, Finset.smul_sum]
  have hLHS : ∑ a, ∑ b, ∑ c, ∑ d, ∑ i, (dj.negOnePow : ℤ) • (E B).d
        (evalDualPairE data dj (T.deg i) a b c d (TwistCol.ent TU (X.val a b) i) (TwistCol.ent TUd (G.val c d) i)) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ i, ∑ c', evalDualPairE data dj (T.deg i) a b c d (TwistCol.ent TU (X.val a b) i)
        ((((m + data.deg d - data.deg c') * (data.deg c' - data.deg c + 1)).negOnePow : ℤ) •
          (TwistCol.ent TUd (G.val c' d) i * pt U (data.δ c c') 1))) +
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ i, ((data.deg c + T.deg i).negOnePow : ℤ) •
        evalDualPairE data dj (T.deg i) a b c d (TwistCol.ent TU (X.val a b) i) ((E U).d (TwistCol.ent TUd (G.val c d) i))) -
      (m.negOnePow : ℤ) • (∑ a, ∑ b, ∑ c, ∑ d, ∑ i, ∑ d',
        evalDualPairE data dj (T.deg i) a b c d (TwistCol.ent TU (X.val a b) i)
          (TwistCol.ent TUd (G.val c d') i * pt U 1 (data.δ d' d))) +
      (dj.negOnePow : ℤ) • (∑ a, ∑ b, ∑ c, ∑ d, ∑ i, ∑ a',
        evalDualPairE data (dj + 1) (T.deg i) a b c d
          ((((dj + data.deg b - data.deg a') * (data.deg a' - data.deg a + 1)).negOnePow : ℤ) •
            (TwistCol.ent TU (X.val a' b) i * pt U (data.δ a a') 1))
          (TwistCol.ent TUd (G.val c d) i)) +
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ i, ((dj + data.deg a + T.deg i).negOnePow : ℤ) •
        evalDualPairE data (dj + 1) (T.deg i) a b c d ((E U).d (TwistCol.ent TU (X.val a b) i))
          (TwistCol.ent TUd (G.val c d) i)) -
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ i, ∑ b',
        evalDualPairE data (dj + 1) (T.deg i) a b c d
          (TwistCol.ent TU (X.val a b') i * pt U 1 (data.δ b' b))
          (TwistCol.ent TUd (G.val c d) i)) := by
    refine Eq.trans (Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun i _ ↦
        evalDualPairE_d data dj (T.deg i) m a b c d (X.mem a b i) (hv_mem c d i)) ?_
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum]
    have hsC : ∀ a b, ∑ c, ∑ d, ∑ i, ∑ c',
        evalDualPairE data dj (T.deg i) a b c' d (TwistCol.ent TU (X.val a b) i)
          ((((m + data.deg d - data.deg c) * (data.deg c - data.deg c' + 1)).negOnePow : ℤ) •
            (TwistCol.ent TUd (G.val c d) i * pt U (data.δ c' c) 1)) =
        ∑ c, ∑ d, ∑ i, ∑ c',
        evalDualPairE data dj (T.deg i) a b c d (TwistCol.ent TU (X.val a b) i)
          ((((m + data.deg d - data.deg c') * (data.deg c' - data.deg c + 1)).negOnePow : ℤ) •
            (TwistCol.ent TUd (G.val c' d) i * pt U (data.δ c c') 1)) := fun a b ↦ by
      have s1 : ∀ c d, ∑ i, ∑ c', evalDualPairE data dj (T.deg i) a b c' d (TwistCol.ent TU (X.val a b) i)
          ((((m + data.deg d - data.deg c) * (data.deg c - data.deg c' + 1)).negOnePow : ℤ) •
            (TwistCol.ent TUd (G.val c d) i * pt U (data.δ c' c) 1)) = ∑ c', ∑ i, _ := fun _ _ ↦ Finset.sum_comm
      rw [Finset.sum_congr rfl fun c _ ↦ (Finset.sum_congr rfl fun d _ ↦ s1 c d).trans Finset.sum_comm, Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)
    have hsD : ∀ a b c, ∑ d, ∑ i, ∑ d',
        evalDualPairE data dj (T.deg i) a b c d' (TwistCol.ent TU (X.val a b) i)
          (TwistCol.ent TUd (G.val c d) i * pt U 1 (data.δ d d')) =
        ∑ d, ∑ i, ∑ d',
        evalDualPairE data dj (T.deg i) a b c d (TwistCol.ent TU (X.val a b) i)
          (TwistCol.ent TUd (G.val c d') i * pt U 1 (data.δ d' d)) := fun a b c ↦ by
      rw [Finset.sum_congr rfl fun d _ ↦ Finset.sum_comm (f := fun i d' ↦ _), Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    have hsA : ∑ a, ∑ b, ∑ c, ∑ d, ∑ i, ∑ a',
        evalDualPairE data (dj + 1) (T.deg i) a' b c d
          ((((dj + data.deg b - data.deg a) * (data.deg a - data.deg a' + 1)).negOnePow : ℤ) •
            (TwistCol.ent TU (X.val a b) i * pt U (data.δ a' a) 1))
          (TwistCol.ent TUd (G.val c d) i) =
        ∑ a, ∑ b, ∑ c, ∑ d, ∑ i, ∑ a',
        evalDualPairE data (dj + 1) (T.deg i) a b c d
          ((((dj + data.deg b - data.deg a') * (data.deg a' - data.deg a + 1)).negOnePow : ℤ) •
            (TwistCol.ent TU (X.val a' b) i * pt U (data.δ a a') 1))
          (TwistCol.ent TUd (G.val c d) i) := by
      let G' : α → α → α → α → ι → α → (E B).A := fun a b c d i a' ↦
        evalDualPairE data (dj + 1) (T.deg i) a' b c d
          ((((dj + data.deg b - data.deg a) * (data.deg a - data.deg a' + 1)).negOnePow : ℤ) •
            (TwistCol.ent TU (X.val a b) i * pt U (data.δ a' a) 1))
          (TwistCol.ent TUd (G.val c d) i)
      have pull : ∀ a, ∑ b, ∑ c, ∑ d, ∑ i, ∑ a', G' a b c d i a' = ∑ a', ∑ b, ∑ c, ∑ d, ∑ i, G' a b c d i a' := fun a ↦ by
        calc ∑ b, ∑ c, ∑ d, ∑ i, ∑ a', G' a b c d i a'
            = ∑ b, ∑ c, ∑ d, ∑ a', ∑ i, G' a b c d i a' := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ b, ∑ c, ∑ a', ∑ d, ∑ i, G' a b c d i a' := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ b, ∑ a', ∑ c, ∑ d, ∑ i, G' a b c d i a' := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ a', ∑ b, ∑ c, ∑ d, ∑ i, G' a b c d i a' := Finset.sum_comm
      change ∑ a, ∑ b, ∑ c, ∑ d, ∑ i, ∑ a', G' a b c d i a' = ∑ a', ∑ b, ∑ c, ∑ d, ∑ i, ∑ a, G' a b c d i a'
      calc ∑ a, ∑ b, ∑ c, ∑ d, ∑ i, ∑ a', G' a b c d i a'
          = ∑ a, ∑ a', ∑ b, ∑ c, ∑ d, ∑ i, G' a b c d i a' := Finset.sum_congr rfl fun a _ ↦ pull a
        _ = ∑ a', ∑ a, ∑ b, ∑ c, ∑ d, ∑ i, G' a b c d i a' := Finset.sum_comm
        _ = ∑ a', ∑ b, ∑ a, ∑ c, ∑ d, ∑ i, G' a b c d i a' := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ a', ∑ b, ∑ c, ∑ a, ∑ d, ∑ i, G' a b c d i a' := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ a', ∑ b, ∑ c, ∑ d, ∑ a, ∑ i, G' a b c d i a' := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ a', ∑ b, ∑ c, ∑ d, ∑ i, ∑ a, G' a b c d i a' := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    have hsB : ∀ a, ∑ b, ∑ c, ∑ d, ∑ i, ∑ b',
        evalDualPairE data (dj + 1) (T.deg i) a b' c d
          (TwistCol.ent TU (X.val a b) i * pt U 1 (data.δ b b'))
          (TwistCol.ent TUd (G.val c d) i) =
        ∑ b, ∑ c, ∑ d, ∑ i, ∑ b',
        evalDualPairE data (dj + 1) (T.deg i) a b c d
          (TwistCol.ent TU (X.val a b') i * pt U 1 (data.δ b' b))
          (TwistCol.ent TUd (G.val c d) i) := fun a ↦ by
      let G' : α → α → α → ι → α → (E B).A := fun b c d i b' ↦
        evalDualPairE data (dj + 1) (T.deg i) a b' c d
          (TwistCol.ent TU (X.val a b) i * pt U 1 (data.δ b b'))
          (TwistCol.ent TUd (G.val c d) i)
      change ∑ b, ∑ c, ∑ d, ∑ i, ∑ b', G' b c d i b' = ∑ b', ∑ c, ∑ d, ∑ i, ∑ b, G' b c d i b'
      calc ∑ b, ∑ c, ∑ d, ∑ i, ∑ b', G' b c d i b'
          = ∑ b, ∑ c, ∑ d, ∑ b', ∑ i, G' b c d i b' := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ b, ∑ c, ∑ b', ∑ d, ∑ i, G' b c d i b' := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ b, ∑ b', ∑ c, ∑ d, ∑ i, G' b c d i b' := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ b', ∑ b, ∑ c, ∑ d, ∑ i, G' b c d i b' := Finset.sum_comm
        _ = ∑ b', ∑ c, ∑ b, ∑ d, ∑ i, G' b c d i b' := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ b', ∑ c, ∑ d, ∑ b, ∑ i, G' b c d i b' := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ b', ∑ c, ∑ d, ∑ i, ∑ b, G' b c d i b' := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    exact congrArg₂ (· - ·)
      (congrArg₂ (· + ·)
        (congrArg₂ (· + ·)
          (congrArg₂ (· - ·)
            (congrArg₂ (· + ·)
              (Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ hsC a b) rfl)
            (congrArg _ (Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ hsD a b c)))
          (congrArg _ hsA))
        rfl)
      (Finset.sum_congr rfl fun a _ ↦ hsB a)
  rw [hLHS]
  change _ = (∑ a, ∑ b, ∑ c, ∑ d, ∑ i,
      evalDualPairE data dj (T.deg i) a b c d (TwistCol.ent TU (X.val a b) i) (TwistCol.ent TUd ((TwistBim.d G).val c d) i)) +
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ i, (dj.negOnePow : ℤ) •
      evalDualPairE data (dj + 1) (T.deg i) a b c d (TwistCol.ent TU ((TwistBim.d X).val a b) i) (TwistCol.ent TUd (G.val c d) i))
  have hr1 : ∀ a b c d i, evalDualPairE data dj (T.deg i) a b c d (TwistCol.ent TU (X.val a b) i) (TwistCol.ent TUd ((TwistBim.d G).val c d) i) =
      (∑ c', evalDualPairE data dj (T.deg i) a b c d (TwistCol.ent TU (X.val a b) i)
        ((((m + data.deg d - data.deg c') * (data.deg c' - data.deg c + 1)).negOnePow : ℤ) •
          (TwistCol.ent TUd (G.val c' d) i * pt U (data.δ c c') 1))) +
      (∑ k, TwistCol.sgn data c • evalDualPairE data dj (T.deg i) a b c d (TwistCol.ent TU (X.val a b) i) (TUd.δ i k * TwistCol.ent TUd (G.val c d) k)) +
      ((data.deg c + T.deg i).negOnePow : ℤ) • evalDualPairE data dj (T.deg i) a b c d (TwistCol.ent TU (X.val a b) i) ((E U).d (TwistCol.ent TUd (G.val c d) i)) -
      (m.negOnePow : ℤ) • ∑ d', evalDualPairE data dj (T.deg i) a b c d (TwistCol.ent TU (X.val a b) i) (TwistCol.ent TUd (G.val c d') i * pt U 1 (data.δ d' d)) := fun a b c d i ↦ by
    rw [hdG c d i, map_sub, map_add, map_add, map_sum, map_sum, map_zsmul, map_zsmul, map_sum]
    refine congrArg₂ (· - ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun k _ ↦ map_zsmul _ _ _)) rfl) rfl
  have hr2 : ∀ a b c d i, (dj.negOnePow : ℤ) • evalDualPairE data (dj + 1) (T.deg i) a b c d (TwistCol.ent TU ((TwistBim.d X).val a b) i) (TwistCol.ent TUd (G.val c d) i) =
      (dj.negOnePow : ℤ) • (∑ a', evalDualPairE data (dj + 1) (T.deg i) a b c d
        ((((dj + data.deg b - data.deg a') * (data.deg a' - data.deg a + 1)).negOnePow : ℤ) •
          (TwistCol.ent TU (X.val a' b) i * pt U (data.δ a a') 1)) (TwistCol.ent TUd (G.val c d) i)) +
      (dj.negOnePow : ℤ) • (∑ k, TwistCol.sgn data a • evalDualPairE data (dj + 1) (T.deg i) a b c d (TU.δ i k * TwistCol.ent TU (X.val a b) k) (TwistCol.ent TUd (G.val c d) i)) +
      ((dj + data.deg a + T.deg i).negOnePow : ℤ) • evalDualPairE data (dj + 1) (T.deg i) a b c d ((E U).d (TwistCol.ent TU (X.val a b) i)) (TwistCol.ent TUd (G.val c d) i) -
      ∑ b', evalDualPairE data (dj + 1) (T.deg i) a b c d (TwistCol.ent TU (X.val a b') i * pt U 1 (data.δ b' b)) (TwistCol.ent TUd (G.val c d) i) := fun a b c d i ↦ by
    rw [hdX a b i, evalDualPairE_sub_left, evalDualPairE_add_left, evalDualPairE_add_left,
      evalDualPairE_sum_left, evalDualPairE_sum_left, evalDualPairE_zsmul_left, evalDualPairE_zsmul_left,
      evalDualPairE_sum_left, smul_sub, smul_add, smul_add, smul_smul, smul_smul, dlp_negOnePow_sq, one_zsmul,
      hS dj (data.deg a + T.deg i)]
    refine congrArg₂ (· - ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (congrArg _ (Finset.sum_congr rfl fun k _ ↦ evalDualPairE_zsmul_left _ _ _ _ _ _ _ _ _ _))) (by rw [add_assoc])) rfl
  rw [Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun i _ ↦ hr1 a b c d i,
    Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun i _ ↦ hr2 a b c d i]
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.smul_sum]
  have hint_all : (∑ a, ∑ b, ∑ c, TwistCol.sgn data c • ∑ d, ∑ i, ∑ k,
        evalDualPairE data dj (T.deg i) a b c d (TwistCol.ent TU (X.val a b) i) (TUd.δ i k * TwistCol.ent TUd (G.val c d) k)) +
      (dj.negOnePow : ℤ) • (∑ a, TwistCol.sgn data a • ∑ b, ∑ c, ∑ d, ∑ i, ∑ k,
        evalDualPairE data (dj + 1) (T.deg i) a b c d (TU.δ i k * TwistCol.ent TU (X.val a b) k) (TwistCol.ent TUd (G.val c d) i)) = 0 := by
    rw [Finset.smul_sum (f := fun a ↦ _), ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [Finset.smul_sum (f := fun b ↦ _), Finset.smul_sum (f := fun b ↦ _), ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [Finset.smul_sum (f := fun c ↦ _), Finset.smul_sum (f := fun c ↦ _), ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    rw [Finset.smul_sum (f := fun d ↦ _), Finset.smul_sum (f := fun d ↦ _),
      Finset.smul_sum (f := fun d ↦ _), ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun d _ ↦ by
      rw [Finset.smul_sum (f := fun i ↦ _), Finset.smul_sum (f := fun i ↦ _)]
      simp_rw [Finset.smul_sum (f := fun k ↦ _)]
      have h := hint a b c d
      rw [Finset.smul_sum] at h
      rwa [Finset.sum_congr rfl fun _ _ ↦ Finset.smul_sum] at h
  exact (show ∀ (a b c d e f g h : (E B).A), g + h = 0 →
      a + b - c + d + e - f = (a + g + b - c) + (d + h + e - f) from fun a b c d e f g h hgh ↦ by
    rw [show (a + g + b - c) + (d + h + e - f) = (a + b - c + d + e - f) + (g + h) from by abel, hgh, add_zero])
    _ _ _ _ _ _ _ _ hint_all

private lemma evalDualMat_castDeg_left {A : DifferentialGradedAlgebra.{0, 0} R} (data : TwistCol.Data U α)
    (ψ : A.Hom U) {ι : Type} [Fintype ι] [DecidableEq ι] (T : TwistCol.Data (E A) ι)
    {a b m : ℤ} (hab : a = b)
    (X : TwistBim data (TwistCol.module (TwistCol.push (envMap ψ) T)) a)
    (G : TwistBim data (TwistCol.module (TwistCol.push (envMap ψ) (bimDualData A T))) m) :
    evalDualMat data ψ T b m (TwistBim.castDeg hab X) G = evalDualMat data ψ T a m X G := by
  subst hab; rfl

/-- The dual evaluation map
`evalDual L hf m : TwistBim data (TwistCol.module T_U^∨) m →ₗ[R] (TwistCol.module T_B^∨).M`
induced by a `P1TwistLift` `L` of `T` along `ρ`. -/
def evalDual {A : DifferentialGradedAlgebra.{0, 0} R} {data : TwistCol.Data U α}
    {ρ : A.Hom (TwistEnd.dga data)} {ψ : A.Hom U} {ι : Type} [Fintype ι] [DecidableEq ι]
    {T : TwistCol.Data (E A) ι} {vL vR : ι → A.A}
    {hvL : ∀ i, vL i ∈ A.grading 0} {hvR : ∀ i, vR i ∈ A.grading 0}
    (L : P1TwistLift data ρ (TwistCol.module (TwistCol.push (envMap ψ) T)) T vL vR hvL hvR)
    (hf : ∀ i, T.f i = pt A (vL i) (vR i)) (m : ℤ) :
    TwistBim data (TwistCol.module (TwistCol.push (envMap ψ) (bimDualData A T))) m →ₗ[R]
      (TwistCol.module (TwistCol.push (envMap ρ) (bimDualData A T))).M where
  toFun G :=
    ⟨fun j ↦ evalDualMat data ψ T (T.deg j) m (L.κ j) G, fun j ↦ by
      have hfB : (TwistCol.push (envMap ρ) (bimDualData A T)).f j =
          envSwapLin (TwistEnd.dga data)
            (pt (TwistEnd.dga data) (ρ.toAlgebraHom (vL j)) (ρ.toAlgebraHom (vR j))) := by
        change (envMap ρ).toAlgebraHom ((bimDualData A T).f j) = _
        rw [ed_bimDual_f, hf j, ed_envMap_envSwapLin, dlp_envMap_pt]
      have hcut : TwistBim.envAct data _ (L.κ j)
          (by simpa using pt_mem (TwistEnd.dga data) (ρ.map_grading 0 _ (hvL j)) (ρ.map_grading 0 _ (hvR j)) :
            pt (TwistEnd.dga data) (ρ.toAlgebraHom (vL j)) (ρ.toAlgebraHom (vR j)) ∈
              (E (TwistEnd.dga data)).grading 0) =
          TwistBim.castDeg (by ring) (L.κ j) := by
        refine TwistBim.ext fun a b ↦ ?_
        change TwistBim.envActEntry data _ (L.κ j) a b _ = (L.κ j).val a b
        rw [← TwistBim.lmul0_rmul0_eq_envAct data _ (L.κ j) (ρ.map_grading 0 _ (hvL j)) (ρ.map_grading 0 _ (hvR j)),
          L.κ_right j, L.κ_left j]
      have hl := evalDualMat_envAct_left data ψ T (L.κ j) G
        (by simpa using pt_mem (TwistEnd.dga data) (ρ.map_grading 0 _ (hvL j)) (ρ.map_grading 0 _ (hvR j)) :
          pt (TwistEnd.dga data) (ρ.toAlgebraHom (vL j)) (ρ.toAlgebraHom (vR j)) ∈
            (E (TwistEnd.dga data)).grading 0)
      rw [hcut, mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul, ← hfB] at hl
      rw [← hl, evalDualMat_castDeg_left]⟩
  map_add' G₁ G₂ := TwistCol.ent_ext _ (funext fun j ↦ by
    change evalDualMat data ψ T (T.deg j) m (L.κ j) (G₁ + G₂) =
      evalDualMat data ψ T (T.deg j) m (L.κ j) G₁ + evalDualMat data ψ T (T.deg j) m (L.κ j) G₂
    unfold evalDualMat
    simp_rw [← Finset.sum_add_distrib, ← map_add]
    rfl)
  map_smul' k G := TwistCol.ent_ext _ (funext fun j ↦ by
    change evalDualMat data ψ T (T.deg j) m (L.κ j) (k • G) =
      k • evalDualMat data ψ T (T.deg j) m (L.κ j) G
    unfold evalDualMat
    simp_rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    exact map_smul (evalDualPairE data (T.deg j) (T.deg i) a b c d _) k _)

lemma evalDual_ent {A : DifferentialGradedAlgebra.{0, 0} R} {data : TwistCol.Data U α}
    {ρ : A.Hom (TwistEnd.dga data)} {ψ : A.Hom U} {ι : Type} [Fintype ι] [DecidableEq ι]
    {T : TwistCol.Data (E A) ι} {vL vR : ι → A.A}
    {hvL : ∀ i, vL i ∈ A.grading 0} {hvR : ∀ i, vR i ∈ A.grading 0}
    (L : P1TwistLift data ρ (TwistCol.module (TwistCol.push (envMap ψ) T)) T vL vR hvL hvR)
    (hf : ∀ i, T.f i = pt A (vL i) (vR i)) {m : ℤ}
    (G : TwistBim data (TwistCol.module (TwistCol.push (envMap ψ) (bimDualData A T))) m) (j : ι) :
    TwistCol.ent (TwistCol.push (envMap ρ) (bimDualData A T)) (evalDual L hf m G) j =
      evalDualMat data ψ T (T.deg j) m (L.κ j) G := rfl

lemma evalDual_mem {A : DifferentialGradedAlgebra.{0, 0} R} {data : TwistCol.Data U α}
    {ρ : A.Hom (TwistEnd.dga data)} {ψ : A.Hom U} {ι : Type} [Fintype ι] [DecidableEq ι]
    {T : TwistCol.Data (E A) ι} {vL vR : ι → A.A}
    {hvL : ∀ i, vL i ∈ A.grading 0} {hvR : ∀ i, vR i ∈ A.grading 0}
    (L : P1TwistLift data ρ (TwistCol.module (TwistCol.push (envMap ψ) T)) T vL vR hvL hvR)
    (hf : ∀ i, T.f i = pt A (vL i) (vR i)) {m : ℤ}
    (G : TwistBim data (TwistCol.module (TwistCol.push (envMap ψ) (bimDualData A T))) m) :
    evalDual L hf m G ∈ (TwistCol.module (TwistCol.push (envMap ρ) (bimDualData A T))).grading m :=
  fun j ↦ by
    change evalDualMat data ψ T (T.deg j) m (L.κ j) G ∈ (E (TwistEnd.dga data)).grading (m - -T.deg j)
    rw [sub_neg_eq_add]
    exact evalDualMat_mem data ψ T (T.deg j) m (L.κ j) G

lemma evalDual_envAct {A : DifferentialGradedAlgebra.{0, 0} R} {data : TwistCol.Data U α}
    {ρ : A.Hom (TwistEnd.dga data)} {ψ : A.Hom U} {ι : Type} [Fintype ι] [DecidableEq ι]
    {T : TwistCol.Data (E A) ι} {vL vR : ι → A.A}
    {hvL : ∀ i, vL i ∈ A.grading 0} {hvR : ∀ i, vR i ∈ A.grading 0}
    (L : P1TwistLift data ρ (TwistCol.module (TwistCol.push (envMap ψ) T)) T vL vR hvL hvR)
    (hf : ∀ i, T.f i = pt A (vL i) (vR i)) {m de : ℤ}
    (G : TwistBim data (TwistCol.module (TwistCol.push (envMap ψ) (bimDualData A T))) m)
    {e : (E (TwistEnd.dga data)).A} (he : e ∈ (E (TwistEnd.dga data)).grading de) :
    evalDual L hf (m + de) (TwistBim.envAct data _ G he) = op e • evalDual L hf m G :=
  TwistCol.ent_ext _ (funext fun j ↦ evalDualMat_envAct_right data ψ T (L.κ j) G he)

lemma evalDual_d {A : DifferentialGradedAlgebra.{0, 0} R} {data : TwistCol.Data U α}
    {ρ : A.Hom (TwistEnd.dga data)} {ψ : A.Hom U} {ι : Type} [Fintype ι] [DecidableEq ι]
    {T : TwistCol.Data (E A) ι} {vL vR : ι → A.A}
    {hvL : ∀ i, vL i ∈ A.grading 0} {hvR : ∀ i, vR i ∈ A.grading 0}
    (L : P1TwistLift data ρ (TwistCol.module (TwistCol.push (envMap ψ) T)) T vL vR hvL hvR)
    (hf : ∀ i, T.f i = pt A (vL i) (vR i)) {m : ℤ}
    (G : TwistBim data (TwistCol.module (TwistCol.push (envMap ψ) (bimDualData A T))) m) :
    (TwistCol.module (TwistCol.push (envMap ρ) (bimDualData A T))).d (evalDual L hf m G) =
      evalDual L hf (m + 1) (TwistBim.d G) := by
  let B := TwistEnd.dga data
  let TU := TwistCol.push (envMap ψ) T
  let TUd := TwistCol.push (envMap ψ) (bimDualData A T)
  let TBd := TwistCol.push (envMap ρ) (bimDualData A T)
  refine TwistCol.ent_ext TBd (funext fun l ↦ ?_)
  rw [TwistCol.ent_d, evalDual_ent, evalDual_ent]
  have hsgn : (TwistCol.sgn TBd l : ℤ) = (T.deg l).negOnePow := by
    simp only [TwistCol.sgn]
    exact dlp_negOnePow_eq ⟨-T.deg l, by change -T.deg l - T.deg l = _; ring⟩
  have hd_l := evalDualMat_d data ψ T (T.deg l) m (L.κ l) G
  rw [hsgn, hd_l, add_comm (evalDualMat data ψ T (T.deg l) (m + 1) (L.κ l) (TwistBim.d G))]
  rw [← add_assoc]
  suffices hcancel : (∑ j : ι, TBd.δ l j * evalDualMat data ψ T (T.deg j) m (L.κ j) G) +
      ((T.deg l).negOnePow : ℤ) • evalDualMat data ψ T (T.deg l + 1) m (TwistBim.d (L.κ l)) G = 0 by
    rw [Finset.sum_congr rfl fun j _ ↦ congrArg (TBd.δ l j * ·) (evalDual_ent L hf G j), hcancel, zero_add]
  have hterm : evalDualMat data ψ T (T.deg l + 1) m (TwistBim.d (L.κ l)) G =
      ∑ j : ι, evalDualMat data ψ T (T.deg j + (T.deg l - T.deg j + 1)) m
        (TwistBim.envAct data (TwistCol.module TU) (L.κ j) ((envMap ρ).map_grading _ _ (T.δ_mem j l))) G := by
    unfold evalDualMat
    have h1 : ∀ a b c d i,
        evalDualPairE data (T.deg l + 1) (T.deg i) a b c d (TwistCol.ent TU ((TwistBim.d (L.κ l)).val a b) i)
          (TwistCol.ent TUd (G.val c d) i) =
        ∑ j : ι, evalDualPairE data (T.deg j + (T.deg l - T.deg j + 1)) (T.deg i) a b c d
          (TwistCol.ent TU (TwistBim.envActEntry data (TwistCol.module TU) (L.κ j) a b
            ((envMap ρ).toAlgebraHom (T.δ j l))) i)
          (TwistCol.ent TUd (G.val c d) i) := fun a b c d i ↦ by
      rw [L.κ_d l a b, TwistCol.ent_sum, Finset.sum_apply, evalDualPairE_sum_left]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [show T.deg j + (T.deg l - T.deg j + 1) = T.deg l + 1 from by ring]
    rw [Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦
      Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun i _ ↦ h1 a b c d i]
    have sw : ∀ (G' : α → α → α → α → ι → ι → (E B).A),
        ∑ a, ∑ b, ∑ c, ∑ d, ∑ i, ∑ j, G' a b c d i j =
        ∑ j, ∑ a, ∑ b, ∑ c, ∑ d, ∑ i, G' a b c d i j := fun G' ↦ by
      calc ∑ a, ∑ b, ∑ c, ∑ d, ∑ i, ∑ j, G' a b c d i j
          = ∑ a, ∑ b, ∑ c, ∑ d, ∑ j, ∑ i, G' a b c d i j := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ a, ∑ b, ∑ c, ∑ j, ∑ d, ∑ i, G' a b c d i j := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ a, ∑ b, ∑ j, ∑ c, ∑ d, ∑ i, G' a b c d i j := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ a, ∑ j, ∑ b, ∑ c, ∑ d, ∑ i, G' a b c d i j := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ j, ∑ a, ∑ b, ∑ c, ∑ d, ∑ i, G' a b c d i j := Finset.sum_comm
    exact sw _
  rw [hterm, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [evalDualMat_envAct_left data ψ T (L.κ j) G ((envMap ρ).map_grading _ _ (T.δ_mem j l)),
    smul_smul]
  have hδ : TBd.δ l j =
      -(((T.deg l * (1 + T.deg j)).negOnePow : ℤ) • envSwapLin B ((envMap ρ).toAlgebraHom (T.δ j l))) := by
    change (envMap ρ).toAlgebraHom ((bimDualData A T).δ l j) = _
    rw [ed_bimDual_δ, map_neg, map_zsmul, ed_envMap_envSwapLin]
  rw [hδ, neg_mul, smul_mul_assoc, neg_add_eq_zero]
  congr 1
  rw [← Units.val_mul, ← Int.negOnePow_add]
  obtain ⟨k, hk⟩ := Int.even_mul_succ_self (T.deg j - 1)
  exact dlp_negOnePow_eq ⟨k, by
    have hk' : T.deg j * T.deg j - T.deg j = k + k := by linear_combination hk
    linear_combination hk'⟩

/-- Degreewise quasi-isomorphism predicate for `evalDual L hf`. -/
def EvalDualQI {A : DifferentialGradedAlgebra.{0, 0} R} {data : TwistCol.Data U α}
    {ρ : A.Hom (TwistEnd.dga data)} {ψ : A.Hom U} {ι : Type} [Fintype ι] [DecidableEq ι]
    {T : TwistCol.Data (E A) ι} {vL vR : ι → A.A}
    {hvL : ∀ i, vL i ∈ A.grading 0} {hvR : ∀ i, vR i ∈ A.grading 0}
    (L : P1TwistLift data ρ (TwistCol.module (TwistCol.push (envMap ψ) T)) T vL vR hvL hvR)
    (hf : ∀ i, T.f i = pt A (vL i) (vR i)) : Prop :=
  (∀ (m : ℤ) (y : (TwistCol.module (TwistCol.push (envMap ρ) (bimDualData A T))).M),
    y ∈ (TwistCol.module (TwistCol.push (envMap ρ) (bimDualData A T))).grading m →
    (TwistCol.module (TwistCol.push (envMap ρ) (bimDualData A T))).d y = 0 →
    ∃ (x : TwistBim data (TwistCol.module (TwistCol.push (envMap ψ) (bimDualData A T))) m)
      (h : (TwistCol.module (TwistCol.push (envMap ρ) (bimDualData A T))).M),
      TwistBim.d x = 0 ∧
      h ∈ (TwistCol.module (TwistCol.push (envMap ρ) (bimDualData A T))).grading (m - 1) ∧
      (TwistCol.module (TwistCol.push (envMap ρ) (bimDualData A T))).d h = evalDual L hf m x - y) ∧
  (∀ (m : ℤ)
    (x : TwistBim data (TwistCol.module (TwistCol.push (envMap ψ) (bimDualData A T))) (m + 1))
    (y : (TwistCol.module (TwistCol.push (envMap ρ) (bimDualData A T))).M),
    TwistBim.d x = 0 →
    y ∈ (TwistCol.module (TwistCol.push (envMap ρ) (bimDualData A T))).grading m →
    (TwistCol.module (TwistCol.push (envMap ρ) (bimDualData A T))).d y = evalDual L hf (m + 1) x →
    ∃ u : TwistBim data (TwistCol.module (TwistCol.push (envMap ψ) (bimDualData A T))) m,
      TwistBim.d u = x)

end EvalDualDef

end IntegralARC.Crossing


