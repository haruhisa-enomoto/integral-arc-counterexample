/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Crossing.Gr1Bim

/-! # Lifts of twisted complexes and acyclic cones over the enveloping algebra

Let `c : MCtx data Λ` be a full Morita context and let `L : P1TwistLift` be a lift of a twisted
complex `T` along `ρ : A → TwistEnd.dga data`. The matrix `liftCone c L` over `Env.E Λ` satisfies:

- `liftMap_quasiIso_of_cone`: if its cone is acyclic then `twistColLiftMap L` is a
  quasi-isomorphism;
- `cone_acyclic_of_liftMap`: conversely, if `data` is strictly weighted and weakly generates `D(U)`.
-/

@[expose] public noncomputable section

namespace IntegralARC.Crossing

open CategoryTheory DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule
  DifferentialGraded.Bimodule MulOpposite IntegralARC.Lift IntegralARC.Kernel
  IntegralARC.Lift.FiniteDirectedDGA IntegralARC.Kernel.Env TauCeti
open scoped TensorProduct DirectSum BigOperators

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

variable {R : Type} [CommRing R]

/-- A graded linear retraction identifying `A` with the corner `χ 1 · B · χ 1`. -/
structure NUHom.Ret {A B : DifferentialGradedAlgebra.{0, 0} R} (χ : NUHom A B) where
  ret : B.A →ₗ[R] A.A
  ret_mem : ∀ (n : ℤ) (x : B.A), x ∈ B.grading n → ret x ∈ A.grading n
  ret_app : ∀ a, ret (χ.toLin a) = a
  app_ret : ∀ x, χ.toLin (ret x) = χ.toLin 1 * x * χ.toLin 1

section Ret

variable {A B : DifferentialGradedAlgebra.{0, 0} R}

lemma NUHom.Ret.inj {χ : NUHom A B} (r : χ.Ret) {a b : A.A} (h : χ.toLin a = χ.toLin b) : a = b := by
  rw [← r.ret_app a, h, r.ret_app]

/-- The retraction of enveloping algebras. -/
def envRet {χ : NUHom A B} (r : χ.Ret) : (envNU χ χ).Ret where
  ret := Env.liftE B ((Env.ptL A).compl₁₂ r.ret r.ret)
  ret_mem m u hu := by
    induction hu using ed_induction_pt_mem B with
    | h0 => rw [map_zero]; exact Submodule.zero_mem _
    | hadd x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | hsmul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
    | hpt p q a b ha hb hpq =>
      subst hpq
      rw [Env.liftE_pt]
      exact Env.pt_mem A (r.ret_mem _ _ ha) (r.ret_mem _ _ hb)
  ret_app u := by
    induction u using Env.induction_pt A with
    | h0 => simp only [map_zero]
    | hadd u₁ u₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | hpt _ _ a b _ _ =>
      rw [envNU_pt, Env.liftE_pt]
      change pt A (r.ret _) (r.ret _) = _
      rw [r.ret_app, r.ret_app]
  app_ret u := by
    have h1 : (envNU χ χ).toLin 1 = pt B (χ.toLin 1) (χ.toLin 1) := by
      rw [← pt_one_one A, envNU_pt]
    induction u using Env.induction_pt B with
    | h0 => simp only [map_zero, mul_zero, zero_mul]
    | hadd u₁ u₂ h₁ h₂ => simp only [map_add, h₁, h₂, mul_add, add_mul]
    | hpt _ _ a b _ _ =>
      rw [Env.liftE_pt, h1, pt_mul_of_zero B χ.one_mem χ.one_mem,
        pt_mul_pt_zero B _ _ χ.one_mem χ.one_mem]
      change (envNU χ χ).toLin (pt A (r.ret a) (r.ret b)) = _
      rw [envNU_pt, r.app_ret, r.app_ret]
      simp only [mul_assoc]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma NUHom.Ret.pushLin_inj {χ : NUHom A B} (r : χ.Ret) (T : TwistCol.Data A ι)
    {x y : (TwistCol.module T).M} (h : χ.pushLin T x = χ.pushLin T y) : x = y :=
  TwistCol.ent_ext T (funext fun i ↦ r.inj (congrArg (fun z ↦ TwistCol.ent _ z i) h))

lemma NUHom.Ret.exists_pushLin {χ : NUHom A B} (r : χ.Ret) (T : TwistCol.Data A ι)
    (w : (TwistCol.module (χ.push T)).M) (hw : op (χ.toLin 1) • w = w) :
    ∃ x : (TwistCol.module T).M, χ.pushLin T x = w ∧
      ∀ n, w ∈ (TwistCol.module (χ.push T)).grading n → x ∈ (TwistCol.module T).grading n := by
  have hl : ∀ i, χ.toLin 1 * TwistCol.ent _ w i = TwistCol.ent _ w i := fun i ↦ by
    have h := TwistCol.f_ent (χ.push T) w i
    change χ.toLin (T.f i) * _ = _ at h
    conv_lhs => rw [← h]
    rw [← mul_assoc, ← χ.map_mul, one_mul, h]
  have hr : ∀ i, TwistCol.ent _ w i * χ.toLin 1 = TwistCol.ent _ w i := fun i ↦ by
    conv_rhs => rw [← hw]
    rw [TwistCol.ent_smul]
  have happ : ∀ i, χ.toLin (r.ret (TwistCol.ent _ w i)) = TwistCol.ent _ w i := fun i ↦ by
    rw [r.app_ret, hl, hr]
  refine ⟨(⟨fun i ↦ r.ret (TwistCol.ent _ w i), fun i ↦ r.inj ?_⟩ : TwistCol.sub T), ?_, ?_⟩
  · rw [χ.map_mul, happ]; exact TwistCol.f_ent (χ.push T) w i
  · exact TwistCol.ent_ext _ (funext happ)
  · exact fun n hn i ↦ r.ret_mem _ _ (hn i)

end Ret

namespace MCtx

variable {U Λ : DifferentialGradedAlgebra.{0, 0} R} {α : Type} [Fintype α] [DecidableEq α]
  {data : TwistCol.Data U α} (c : MCtx data Λ) {ι : Type} [Fintype ι] [DecidableEq ι]

lemma φ_one_p (j : α) : c.φ.toLin 1 * c.p j = c.p j := by
  conv_lhs => rw [← c.f_p j]
  rw [← mul_assoc, ← c.φ.map_mul, one_mul, c.f_p]

lemma q_φ_one (j : α) : c.q j * c.φ.toLin 1 = c.q j := by
  conv_lhs => rw [← c.q_f j]
  rw [mul_assoc, ← c.φ.map_mul, mul_one, c.q_f]

variable {c}

/-- The retraction onto the `U`-corner. -/
def Full.φRet (h : c.Full) : c.φ.Ret := ⟨h.ret, h.ret_mem, h.ret_φ, h.φ_ret⟩

/-- The retraction onto the matrix corner. -/
def Full.homRet (h : c.Full) : c.hom.Ret :=
  have hcorner : ∀ x j l, c.φ.toLin (h.ret (c.p j * x * c.q l)) = c.p j * x * c.q l := fun x j l ↦ by
    rw [h.φ_ret]
    simp only [← mul_assoc]
    rw [φ_one_p, mul_assoc _ (c.q l), q_φ_one]
  { ret :=
      { toFun := fun x ↦ (⟨Matrix.of fun j l ↦ h.ret (c.p j * x * c.q l), fun j l ↦ by
          dsimp only [Matrix.of_apply]
          constructor <;> apply h.φRet.inj <;> change c.φ.toLin _ = c.φ.toLin _ <;> rw [c.φ.map_mul, hcorner]
          · simp only [← mul_assoc]; rw [c.f_p]
          · rw [mul_assoc _ (c.q l), c.q_f]⟩ : TwistEnd.sub data)
        map_add' := fun x y ↦ TwistEnd.ext data fun j l ↦ by
          change h.ret (c.p j * (x + y) * c.q l) = h.ret (c.p j * x * c.q l) + h.ret (c.p j * y * c.q l)
          rw [mul_add, add_mul, map_add]
        map_smul' := fun r x ↦ TwistEnd.ext data fun j l ↦ by
          change h.ret (c.p j * (r • x) * c.q l) = r • h.ret (c.p j * x * c.q l)
          rw [mul_smul_comm, smul_mul_assoc, map_smul] }
    ret_mem := fun n x hx j l ↦ by
      have hm := h.ret_mem _ _ (SetLike.mul_mem_graded (SetLike.mul_mem_graded (c.p_mem j) hx) (c.q_mem l))
      change h.ret (c.p j * x * c.q l) ∈ _
      convert hm using 2; ring
    ret_app := fun M ↦ TwistEnd.ext data fun j l ↦ by
      change h.ret (c.p j * c.homLin M * c.q l) = _
      refine h.φRet.inj ?_
      change c.φ.toLin _ = c.φ.toLin _
      rw [hcorner, c.p_mul_homLin, Finset.sum_mul, Finset.sum_eq_single l]
      · rw [mul_assoc, c.f_pq l l _ (M.cut j l).2, if_pos rfl]
      · intro i _ hi; rw [mul_assoc, c.f_pq i l _ (M.cut j i).2, if_neg hi]
      · simp
    app_ret := fun x ↦ by
      change ∑ j, ∑ l, c.q j * c.φ.toLin (h.ret (c.p j * x * c.q l)) * c.p l = _
      rw [c.hom_one, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [hcorner]; simp only [mul_assoc] }

variable (c) (Y : TwistCol.Data (E U) ι)

lemma henv_J {m : ℤ} (X : TwistBim data (TwistCol.module Y) m) :
    op (c.henv.toLin 1) • c.J Y m X = c.J Y m X := by
  let M' := TwistCol.module (c.env.push Y)
  rw [henv_one, pt_deg0_smul_eq M' m c.hom.one_mem, J_apply, bimLMul_sum_right, bimRMul_sum_left]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [bimLMul_sum_right, bimRMul_sum_left]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [bimLMul_rmul_deg0_left M' m c.hom.one_mem,
    show bimLMul M' m (c.hom.toLin 1) (bimLMul M' (m + data.deg l - data.deg j) (c.q j)
        (c.env.pushLin Y (X.val j l))) = bimLMul M' (m + data.deg l - data.deg j) (c.hom.toLin 1)
        (bimLMul M' (m + data.deg l - data.deg j) (c.q j) (c.env.pushLin Y (X.val j l))) by
      rw [bimLMul_deg0 M' _ c.hom.one_mem, bimLMul_deg0 M' _ c.hom.one_mem],
    bimLMul_assoc_deg0_left M' _ c.hom.one_mem, hom_one_mul_q, bimRMul_assoc, p_mul_hom_one]

lemma J_castDeg {m n : ℤ} (h : m = n) (X : TwistBim data (TwistCol.module Y) m) :
    c.J Y n (X.castDeg h) = c.J Y m X := by subst h; rfl

variable {c}

lemma Full.J_inj (h : c.Full) {m : ℤ} {X Z : TwistBim data (TwistCol.module Y) m}
    (hXZ : c.J Y m X = c.J Y m Z) : X = Z :=
  TwistBim.ext fun j l ↦ (envRet h.φRet).pushLin_inj Y (by
    have h1 := c.p_J_q Y X j l
    have h2 := c.p_J_q Y Z j l
    rw [hXZ] at h1
    exact h1.symm.trans h2)

/-- Every element fixed by the matrix corner comes from a twisted bimodule. -/
lemma Full.exists_J (h : c.Full) {m : ℤ} (z : (TwistCol.module (c.env.push Y)).M)
    (hz : z ∈ (TwistCol.module (c.env.push Y)).grading m) (hze : op (c.henv.toLin 1) • z = z) :
    ∃ X : TwistBim data (TwistCol.module Y) m, c.J Y m X = z := by
  let M' := TwistCol.module (c.env.push Y)
  let w (j l : α) : M'.M := bimRMul M' (bimLMul M' m (c.p j) z) (c.q l)
  have hwφ : ∀ j l, op (c.env.toLin 1) • w j l = w j l := fun j l ↦ by
    rw [env_one, pt_deg0_smul_eq M' m c.φ.one_mem, bimLMul_rmul_deg0_left M' m c.φ.one_mem,
      bimLMul_assoc_deg0_left M' _ c.φ.one_mem, φ_one_p, bimRMul_assoc, q_φ_one]
  choose x hx hxm using fun j l ↦ (envRet h.φRet).exists_pushLin Y (w j l) (hwφ j l)
  have hwm : ∀ j l, w j l ∈ M'.grading (m + data.deg l - data.deg j) := fun j l ↦
    M'.mem_grading_congr (by ring) (bimRMul_mem M' (bimLMul_mem M' (c.p_mem j) hz) (c.q_mem l))
  refine ⟨⟨x, fun j l ↦ hxm j l _ (hwm j l), fun j l ↦ (envRet h.φRet).pushLin_inj Y ?_⟩, ?_⟩
  · change c.env.pushLin Y _ = c.env.pushLin Y _
    have hx' : c.env.pushLin Y (x j l) = w j l := hx j l
    rw [NUHom.pushLin_smul, hx', envNU_pt, pt_deg0_smul_eq M' m (c.φ.map_grading _ _ (data.f_mem j)),
      bimLMul_rmul_deg0_left M' m (c.φ.map_grading _ _ (data.f_mem j)),
      bimLMul_assoc_deg0_left M' _ (c.φ.map_grading _ _ (data.f_mem j)), c.f_p, bimRMul_assoc, c.q_f]
  · rw [J_apply]
    have hterm : ∀ j l, bimRMul M' (bimLMul M' (m + data.deg l - data.deg j) (c.q j)
        (c.env.pushLin Y (x j l))) (c.p l) =
        bimRMul M' (bimLMul M' m (c.q j * c.p j) z) (c.q l * c.p l) := fun j l ↦ by
      have hx' : c.env.pushLin Y (x j l) = w j l := hx j l
      have h1 := bimLMul_rmul M' (q := -data.deg j + m) (c.q_mem j) (c.q_mem l) (bimLMul M' m (c.p j) z)
      have h2 := bimLMul_assoc M' (q := m) (c.q_mem j) (c.p_mem j) z
      rw [hx', show m + data.deg l - data.deg j = -data.deg j + m + data.deg l by ring, h1, h2,
        bimRMul_assoc]
    refine (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ hterm j l).trans ?_
    conv_rhs => rw [← hze, henv_one, pt_deg0_smul_eq M' m c.hom.one_mem, hom_one, bimLMul_sum_left,
      bimRMul_sum_left]
    exact Finset.sum_congr rfl fun j _ ↦ (bimRMul_sum_right _ _ _ _).symm

section Lift

variable {A : DifferentialGradedAlgebra.{0, 0} R} {ρ : A.Hom (TwistEnd.dga data)} {ψ : A.Hom U}
  {T : TwistCol.Data (E A) ι} {vL vR : ι → A.A}
  {hvL : ∀ i, vL i ∈ A.grading 0} {hvR : ∀ i, vR i ∈ A.grading 0}
  (L : P1TwistLift data ρ (TwistCol.module (TwistCol.push (envMap ψ) T)) T vL vR hvL hvR)
  (hf : ∀ i, T.f i = pt A (vL i) (vR i))

variable (c)

include hf in
lemma lift_f (s : ι) : op (c.henv.toLin ((envMap ρ).toAlgebraHom (T.f s))) •
      c.J (TwistCol.push (envMap ψ) T) _ (L.κ s) = c.J (TwistCol.push (envMap ψ) T) _ (L.κ s) := by
  have hmem : (envMap ρ).toAlgebraHom (T.f s) ∈ (E (TwistEnd.dga data)).grading 0 :=
    (envMap ρ).map_grading 0 _ (T.f_mem s)
  rw [← J_envAct c (TwistCol.push (envMap ψ) T) (L.κ s) hmem]
  refine Eq.trans ?_ (c.J_castDeg _ (add_zero (T.deg s)).symm (L.κ s))
  refine congrArg _ (TwistBim.ext fun j l ↦ ?_)
  change TwistBim.envActEntry data _ (L.κ s) j l ((envMap ρ).toAlgebraHom (T.f s)) = (L.κ s).val j l
  have h1 := congrArg (fun X ↦ X.val j l) (L.κ_right s)
  have h2 := fun i ↦ congrArg (fun X ↦ X.val j i) (L.κ_left s)
  rw [hf, envMap_pt, TwistBim.envActEntry_pt, tw_of_mem _ _ (ρ.map_grading 0 _ (hvL s)), zero_mul,
    Int.negOnePow_zero, Units.val_one, one_smul, Finset.sum_comm]
  refine Eq.trans (Finset.sum_congr rfl fun b _ ↦ ?_) h1
  rw [← bimRMul_sum_left]
  exact congrArg (fun z ↦ bimRMul _ z _) (h2 b)

/-- The matrix of a lift over the enveloping algebra of `Λ`. -/
def liftCone : TwistCol.MapData (c.henv.push (TwistCol.push (envMap ρ) T))
    (c.env.push (TwistCol.push (envMap ψ) T)) where
  φ t s := TwistCol.ent _ (c.J (TwistCol.push (envMap ψ) T) _ (L.κ s)) t
  mem t s := c.J_mem _ (L.κ s) t
  left t s := TwistCol.f_ent _ _ t
  right t s := congrArg (fun z ↦ TwistCol.ent _ z t) (c.lift_f L hf s)
  chain t s := by
    let Y := TwistCol.push (envMap ψ) T
    have hsum : TwistBim.d (L.κ s) = ∑ i : ι, TwistBim.castDeg (by ring)
        (TwistBim.envAct data (TwistCol.module Y) (L.κ i) ((envMap ρ).map_grading _ _ (T.δ_mem i s))) :=
      TwistBim.ext fun a b ↦ by
        rw [L.κ_d s a b, TwistBim.val_sum]; rfl
    have h1 : (TwistCol.module (c.env.push Y)).d (c.J Y _ (L.κ s)) =
        ∑ i, op (c.henv.toLin ((envMap ρ).toAlgebraHom (T.δ i s))) • c.J Y _ (L.κ i) := by
      rw [← J_d, hsum, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [J_castDeg, J_envAct]
    have h2 := congrArg (fun z ↦ TwistCol.ent _ z t) h1
    simp only [TwistCol.ent_sum, Finset.sum_apply, TwistCol.ent_smul] at h2
    rw [TwistCol.ent_d] at h2
    exact h2

/-- The matrix of a lift computes `twistColLiftMap`. -/
lemma liftCone_apply {m : ℤ} (z : (TwistCol.module (TwistCol.push (envMap ρ) T)).M)
    (hz : z ∈ (TwistCol.module (TwistCol.push (envMap ρ) T)).grading m) :
    ∃ X : TwistBim data (TwistCol.module (TwistCol.push (envMap ψ) T)) m,
      (twistColLiftMap L hf).toFun z = DirectSum.of (TwistBim data _) m X ∧
      (TwistCol.map (c.liftCone L hf)).toFun (c.henv.pushLin _ z) = c.J _ m X := by
  let Y := TwistCol.push (envMap ψ) T
  have hzs : ∀ s, TwistCol.ent (TwistCol.push (envMap ρ) T) z s ∈
      (E (TwistEnd.dga data)).grading (m - T.deg s) := fun s ↦ hz s
  let X : TwistBim data (TwistCol.module Y) m := ∑ s : ι, TwistBim.castDeg (add_sub_cancel (T.deg s) m)
    (TwistBim.envAct data (TwistCol.module Y) (L.κ s) (hzs s))
  have hcast : ∀ {p q : ℤ} (h : p = q) (Z : TwistBim data (TwistCol.module Y) p),
      DirectSum.of (TwistBim data (TwistCol.module Y)) q (TwistBim.castDeg h Z) =
        DirectSum.of (TwistBim data (TwistCol.module Y)) p Z := by rintro p _ rfl _; rfl
  refine ⟨X, ?_, ?_⟩
  · change ∑ j : ι, HSMul.hSMul (β := (twistBimDGM data (TwistCol.module Y)).M)
      (op (TwistCol.ent _ z j)) (DirectSum.of (TwistBim data (TwistCol.module Y)) (T.deg j) (L.κ j)) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun s _ ↦
      (twistBimDGM_of_smul data (TwistCol.module Y) (L.κ s) (hzs s)).trans (hcast _ _).symm
  · refine TwistCol.ent_ext _ (funext fun t ↦ ?_)
    rw [TwistCol.ent_map, map_sum, TwistCol.ent_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [J_castDeg]
    have hJ := congrArg (fun y ↦ TwistCol.ent _ y t)
      (c.J_envAct (TwistCol.push (envMap ψ) T) (L.κ s) (hzs s))
    refine Eq.trans ?_ hJ.symm
    rw [TwistCol.ent_smul]
    rfl

variable {c}

/-- **Acyclic cone over `Env.E Λ` implies that the lift map is a quasi-isomorphism.** -/
theorem Full.liftMap_quasiIso_of_cone (h : c.Full)
    (hC : TwistCol.IsAcyclic (TwistCol.cone (c.liftCone L hf))) :
    DGMQuasiIso (twistColLiftMap L hf) := by
  let Y := TwistCol.push (envMap ψ) T
  let Z := TwistCol.push (envMap ρ) T
  let F := c.liftCone L hf
  let N := twistBimDGM data (TwistCol.module Y)
  have hg : DGMQuasiIso (TwistCol.map F) :=
    dgmQuasiIso_of_isQuasiIsomorphism (TwistCol.isQuasiIsomorphism_map F hC)
  have he0 := c.henv.one_mem
  have hed := c.henv.one_d
  have hee : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (W : TwistCol.Data (E Λ) κ) (x : (TwistCol.module W).M),
      op (c.henv.toLin 1) • op (c.henv.toLin 1) • x = op (c.henv.toLin 1) • x := fun W x ↦ by
    rw [← mul_smul, ← op_mul, c.henv.one_idem]
  have hof : ∀ {m : ℤ} {X X' : TwistBim data (TwistCol.module Y) m},
      DirectSum.of (TwistBim data (TwistCol.module Y)) m X =
        DirectSum.of (TwistBim data (TwistCol.module Y)) m X' → X = X' :=
    fun {m _ _} hh ↦ DirectSum.of_injective (β := TwistBim data (TwistCol.module Y)) m hh
  have hcast : ∀ {p q : ℤ} (h : p = q) (Z : TwistBim data (TwistCol.module Y) p),
      DirectSum.of (TwistBim data (TwistCol.module Y)) q (TwistBim.castDeg h Z) =
        DirectSum.of (TwistBim data (TwistCol.module Y)) p Z := by rintro p _ rfl _; rfl
  constructor
  · intro m y hy hdy
    obtain ⟨Y0, rfl⟩ := hy
    have hdY0 : TwistBim.d Y0 = 0 := hof ((twistBimDGM_of_d data _ Y0).symm.trans (hdy.trans (map_zero _).symm))
    have hJd : (TwistCol.module (c.env.push Y)).d (c.J Y m Y0) = 0 := by rw [← J_d, hdY0, map_zero]
    obtain ⟨x, k, hx, hdx, hk, hdk⟩ := hg.1 m _ (c.J_mem Y Y0) hJd
    obtain ⟨z, hz, hzm⟩ := (envRet h.homRet).exists_pushLin Z (op (c.henv.toLin 1) • x) (hee _ x)
    obtain ⟨H, hH⟩ := h.exists_J Y (op (c.henv.toLin 1) • k)
      ((TwistCol.module _).mem_grading_congr (add_zero (m - 1)) ((TwistCol.module _).smul_mem _ 0 _ _ hk he0)) (hee _ k)
    have hzm' := hzm m ((TwistCol.module _).mem_grading_congr (add_zero m) ((TwistCol.module _).smul_mem _ 0 _ _ hx he0))
    obtain ⟨X, hX1, hX2⟩ := c.liftCone_apply L hf z hzm'
    refine ⟨z, DirectSum.of (TwistBim data (TwistCol.module Y)) (m - 1) H, hzm', ?_, ⟨H, rfl⟩, ?_⟩
    · refine (envRet h.homRet).pushLin_inj Z ?_
      rw [NUHom.pushLin_d, hz, d_op_closed_smul _ he0 hed, hdx, smul_zero, map_zero]
    · refine (twistBimDGM_of_d data _ H).trans ?_
      refine Eq.trans ?_ (congrArg (· - DirectSum.of (TwistBim data (TwistCol.module Y)) m Y0) hX1.symm)
      refine (hcast (sub_add_cancel m 1) (TwistBim.d H)).symm.trans ?_
      refine Eq.trans (congrArg _ (h.J_inj Y ?_)) (map_sub (DirectSum.of (TwistBim data (TwistCol.module Y)) m) X Y0)
      rw [J_castDeg, J_d, hH, d_op_closed_smul _ he0 hed, hdk, map_sub, ← hX2,
        show c.henv.pushLin _ z = _ from hz, smul_sub, (TwistCol.map F).map_smul, henv_J]
  · intro m z hz hdz ⟨y, hy, hdy⟩
    obtain ⟨Y0, rfl⟩ := hy
    obtain ⟨X, hX1, hX2⟩ := c.liftCone_apply L hf z hz
    have hdY0 : TwistBim.d Y0 = X := hof ((twistBimDGM_of_d data _ Y0).symm.trans (hdy.trans hX1))
    obtain ⟨u, hu, hdu⟩ := hg.2 m (c.henv.pushLin Z z) (c.henv.pushLin_mem Z hz)
      (by rw [← NUHom.pushLin_d, hdz, map_zero]) ⟨c.J Y m Y0, c.J_mem Y Y0, by
        rw [← J_d, hdY0]; exact hX2.symm⟩
    obtain ⟨v, hv, hvm⟩ := (envRet h.homRet).exists_pushLin Z (op (c.henv.toLin 1) • u) (hee _ u)
    refine ⟨v, hvm m ((TwistCol.module _).mem_grading_congr (add_zero m)
      ((TwistCol.module _).smul_mem _ 0 _ _ hu he0)), (envRet h.homRet).pushLin_inj Z ?_⟩
    rw [NUHom.pushLin_d, hv, d_op_closed_smul _ he0 hed, hdu, NUHom.pushLin_one]

/-- The cone is acyclic on the matrix corner when the lift map is a quasi-isomorphism. -/
lemma Full.acyOn_cone (h : c.Full) (hL : DGMQuasiIso (twistColLiftMap L hf)) :
    AcyOn (TwistCol.module (TwistCol.cone (c.liftCone L hf))) (c.henv.toLin 1) := by
  let Y := TwistCol.push (envMap ψ) T
  let Z := TwistCol.push (envMap ρ) T
  let F := c.liftCone L hf
  let N := twistBimDGM data (TwistCol.module Y)
  let O (m : ℤ) (X : TwistBim data (TwistCol.module Y) m) : N.M :=
    DirectSum.of (TwistBim data (TwistCol.module Y)) m X
  have hOmem : ∀ m X, O m X ∈ N.grading m := fun m X ↦ ⟨X, rfl⟩
  have hOd : ∀ m X, N.d (O m X) = O (m + 1) (TwistBim.d X) := fun m X ↦ twistBimDGM_of_d data _ X
  have hOadd : ∀ m X X', O m (X + X') = O m X + O m X' := fun m X X' ↦ map_add _ _ _
  have hOneg : ∀ m X, O m (-X) = -O m X := fun m X ↦ map_neg _ _
  have hof : ∀ {m : ℤ} {X X' : TwistBim data (TwistCol.module Y) m}, O m X = O m X' → X = X' :=
    fun {m _ _} hh ↦ DirectSum.of_injective (β := TwistBim data (TwistCol.module Y)) m hh
  have hcast : ∀ {p q : ℤ} (h : p = q) (Z : TwistBim data (TwistCol.module Y) p),
      O q (TwistBim.castDeg h Z) = O p Z := by rintro p _ rfl _; rfl
  intro m w hw hdw hwe
  obtain ⟨hy, hx⟩ := (TwistCol.mem_cone_iff F).mp hw
  have hye : op (c.henv.toLin 1) • TwistCol.fstE F w = TwistCol.fstE F w :=
    TwistCol.ent_ext _ (funext fun t ↦ congrArg (fun z ↦ TwistCol.ent (TwistCol.cone F) z (.inl t)) hwe)
  have hxe : op (c.henv.toLin 1) • TwistCol.sndE F w = TwistCol.sndE F w :=
    TwistCol.ent_ext _ (funext fun t ↦ congrArg (fun z ↦ TwistCol.ent (TwistCol.cone F) z (.inr t)) hwe)
  have hd1 : (TwistCol.module _).d (TwistCol.fstE F w) + (TwistCol.map F).toFun (TwistCol.sndE F w) = 0 := by
    have := TwistCol.fstE_d F w
    rw [hdw] at this; exact this.symm
  have hd2 : (TwistCol.module _).d (TwistCol.sndE F w) = 0 := by
    have := TwistCol.sndE_d F w
    rw [hdw] at this; exact neg_eq_zero.mp this.symm
  obtain ⟨Y0, hY0⟩ := h.exists_J Y _ hy hye
  obtain ⟨z, hz, hzm⟩ := (envRet h.homRet).exists_pushLin Z _ hxe
  have hzm' := hzm _ hx
  obtain ⟨X, hX1, hX2⟩ := c.liftCone_apply L hf z hzm'
  have hzd : (TwistCol.module Z).d z = 0 := (envRet h.homRet).pushLin_inj Z (by
    rw [NUHom.pushLin_d, hz, hd2, map_zero])
  have hXd : X = -TwistBim.d Y0 := h.J_inj Y (by
    rw [← hX2, map_neg, J_d, hY0, show c.henv.pushLin _ z = _ from hz]
    exact eq_neg_of_add_eq_zero_right hd1)
  obtain ⟨u, hu, hdu⟩ := hL.2 (m + 1) z hzm' hzd ⟨O (m + 1) (-Y0), hOmem _ _, by
    rw [hOneg, map_neg, hOd, hX1, hXd, ← hOneg]⟩
  obtain ⟨Xu, hXu1, hXu2⟩ := c.liftCone_apply L hf u hu
  have hcl : N.d (O (m + 1) (Y0 + Xu)) = 0 := by
    rw [hOadd, map_add, hOd, show O (m + 1) Xu = _ from hXu1.symm]
    have h1 := LinearMap.congr_fun (twistColLiftMap L hf).map_d u
    simp only [LinearMap.comp_apply] at h1
    rw [← h1, hdu, hX1, hXd]
    exact (congrArg (O (m + 1 + 1) (TwistBim.d Y0) + ·) (hOneg _ _)).trans (add_neg_cancel _)
  obtain ⟨v, k, hv, hdv, hk, hdk⟩ := hL.1 (m + 1) _ (hOmem _ _) hcl
  obtain ⟨H, rfl⟩ := hk
  obtain ⟨Xv, hXv1, hXv2⟩ := c.liftCone_apply L hf v hv
  have hH : TwistBim.castDeg (sub_add_cancel (m + 1) 1) (TwistBim.d H) = Xv - (Y0 + Xu) := hof (by
    rw [hcast]
    refine (hOd _ H).symm.trans (hdk.trans ?_)
    rw [hXv1]
    exact (map_sub (DirectSum.of (TwistBim data (TwistCol.module Y)) (m + 1)) _ _).symm)
  have hJH : (TwistCol.module (c.env.push Y)).d (c.J Y _ H) =
      c.J Y (m + 1) Xv - (c.J Y (m + 1) Y0 + c.J Y (m + 1) Xu) := by
    rw [← J_d, ← J_castDeg c Y (sub_add_cancel (m + 1) 1), hH, map_sub, map_add]
  refine ⟨TwistCol.pairE F (-c.J Y _ H) (c.henv.pushLin Z (v - u)), ?_, ?_⟩
  · refine (TwistCol.mem_cone_iff F).mpr ⟨?_, c.henv.pushLin_mem Z (sub_mem hv hu)⟩
    exact neg_mem ((TwistCol.module _).mem_grading_congr (add_sub_cancel_right m 1) (c.J_mem Y H))
  · rw [← sub_eq_zero]
    refine TwistCol.eq_zero_of_parts F ?_ ?_
    · have h1 := TwistCol.fstE_d F (TwistCol.pairE F (-c.J Y _ H) (c.henv.pushLin Z (v - u)))
      rw [TwistCol.fstE_pairE, TwistCol.sndE_pairE, map_neg, hJH] at h1
      have h2 : TwistCol.mapLin F (c.henv.pushLin Z (v - u)) = c.J Y (m + 1) Xv - c.J Y (m + 1) Xu := by
        rw [map_sub, map_sub]
        exact congrArg₂ (· - ·) hXv2 hXu2
      rw [h2] at h1
      refine Eq.trans (b := TwistCol.fstE F ((TwistCol.module _).d _) - TwistCol.fstE F w) rfl ?_
      rw [h1, ← hY0]; abel
    · have h1 := TwistCol.sndE_d F (TwistCol.pairE F (-c.J Y _ H) (c.henv.pushLin Z (v - u)))
      have hvu : (TwistCol.module Z).d (v - u) = -z := by rw [map_sub, hdv, hdu, zero_sub]
      rw [TwistCol.sndE_pairE, ← NUHom.pushLin_d, hvu, map_neg, neg_neg] at h1
      refine Eq.trans (b := TwistCol.sndE F ((TwistCol.module _).d _) - TwistCol.sndE F w) rfl ?_
      rw [h1]
      exact sub_eq_zero.mpr hz

/-- **The lift map is a quasi-isomorphism implies that the cone over `Env.E Λ` is acyclic.** -/
theorem Full.cone_acyclic_of_liftMap (h : c.Full) (w : α → ℕ)
    (hw : ∀ j i, data.δ j i ≠ 0 → w j < w i)
    (hgen : ∀ X : derivedCategory' U,
      (∀ (n : ℤ) (f : (toDerivedCategory' U).obj (TwistCol.module data) ⟶ X⟦n⟧), f = 0) → Limits.IsZero X)
    (hL : DGMQuasiIso (twistColLiftMap L hf)) :
    TwistCol.IsAcyclic (TwistCol.cone (c.liftCone L hf)) :=
  c.acyclic_of_corner w hw hgen h.hone _ (henv_one c ▸ h.acyOn_cone L hf hL)

end Lift

end MCtx

end IntegralARC.Crossing
