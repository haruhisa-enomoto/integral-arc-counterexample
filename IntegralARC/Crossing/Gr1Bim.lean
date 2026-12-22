/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Crossing.Gr1Plus

/-! # Twisted bimodules as corners of columns over the enveloping algebra

Let `c : MCtx data Λ` and let `Y` be a twisted complex over `Env.E U`. The map
`MCtx.J : TwistBim data (module Y) m → module (c.env.push Y)`, `X ↦ Σ q j · X j l · p l`,
commutes with differentials and with the two-sided action of `TwistEnd.dga data`. If `c` is full it
identifies `TwistBim data (module Y)` with the two-sided matrix corner.
-/

@[expose] public noncomputable section

namespace IntegralARC.Crossing

open CategoryTheory DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule
  DifferentialGraded.Bimodule MulOpposite IntegralARC.Lift IntegralARC.Kernel
  IntegralARC.Lift.FiniteDirectedDGA IntegralARC.Kernel.Env TauCeti
open scoped TensorProduct DirectSum BigOperators

variable {R : Type} [CommRing R]

section PushMap

variable {A B : DifferentialGradedAlgebra.{0, 0} R} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Entrywise pushforward of module elements along a non-unital map. -/
def NUHom.pushLin (φ : NUHom A B) (T : TwistCol.Data A ι) :
    (TwistCol.module T).M →ₗ[R] (TwistCol.module (φ.push T)).M where
  toFun x := (⟨fun i ↦ φ.toLin (TwistCol.ent T x i), fun i ↦ by
    change φ.toLin (T.f i) * _ = _
    rw [← φ.map_mul, TwistCol.f_ent]⟩ : TwistCol.sub (φ.push T))
  map_add' _ _ := TwistCol.ent_ext _ (funext fun _ ↦ map_add _ _ _)
  map_smul' _ _ := TwistCol.ent_ext _ (funext fun _ ↦ map_smul _ _ _)

lemma NUHom.ent_pushLin (φ : NUHom A B) (T : TwistCol.Data A ι) (x : (TwistCol.module T).M) (i : ι) :
    TwistCol.ent (φ.push T) (φ.pushLin T x) i = φ.toLin (TwistCol.ent T x i) := rfl

lemma NUHom.pushLin_mem (φ : NUHom A B) (T : TwistCol.Data A ι) {n : ℤ} {x : (TwistCol.module T).M}
    (hx : x ∈ (TwistCol.module T).grading n) :
    φ.pushLin T x ∈ (TwistCol.module (φ.push T)).grading n :=
  fun i ↦ φ.map_grading _ _ (hx i)

lemma NUHom.pushLin_d (φ : NUHom A B) (T : TwistCol.Data A ι) (x : (TwistCol.module T).M) :
    φ.pushLin T ((TwistCol.module T).d x) = (TwistCol.module (φ.push T)).d (φ.pushLin T x) :=
  TwistCol.ent_ext _ (funext fun j ↦ by
    rw [ent_pushLin, TwistCol.ent_d, TwistCol.ent_d, map_add, map_sum, map_zsmul, φ.map_d]
    simp only [φ.map_mul]
    rfl)

lemma NUHom.pushLin_smul (φ : NUHom A B) (T : TwistCol.Data A ι) (a : A.A)
    (x : (TwistCol.module T).M) : φ.pushLin T (op a • x) = op (φ.toLin a) • φ.pushLin T x :=
  TwistCol.ent_ext _ (funext fun j ↦ by
    rw [ent_pushLin, TwistCol.ent_smul, TwistCol.ent_smul, φ.map_mul]; rfl)

lemma NUHom.pushLin_one (φ : NUHom A B) (T : TwistCol.Data A ι) (x : (TwistCol.module T).M) :
    op (φ.toLin 1) • φ.pushLin T x = φ.pushLin T x := by
  rw [← pushLin_smul, op_one, one_smul]

end PushMap

namespace MCtx

variable {U Λ : DifferentialGradedAlgebra.{0, 0} R} {α : Type} [Fintype α] [DecidableEq α]
  {data : TwistCol.Data U α} (c : MCtx data Λ) {ι : Type} [Fintype ι] [DecidableEq ι]
  (Y : TwistCol.Data (E U) ι)

/-- The induced map of enveloping algebras on the `U`-corner. -/
abbrev env : NUHom (E U) (E Λ) := envNU c.φ c.φ

/-- The induced map of enveloping algebras on the matrix corner. -/
abbrev henv : NUHom (E (TwistEnd.dga data)) (E Λ) := envNU c.hom c.hom

lemma env_one : c.env.toLin 1 = pt Λ (c.φ.toLin 1) (c.φ.toLin 1) := by
  rw [← pt_one_one U, envNU_pt]

lemma henv_one : c.henv.toLin 1 = pt Λ (c.hom.toLin 1) (c.hom.toLin 1) := by
  rw [← pt_one_one, envNU_pt]

lemma tw_φ (q : ℤ) (u : U.A) : c.φ.toLin (tw U q u) = tw Λ q (c.φ.toLin u) := by
  induction u using DirectSum.Decomposition.inductionOn U.grading with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | @homogeneous p u =>
    rw [tw_of_mem U q u.2, tw_of_mem Λ q (c.φ.map_grading _ _ u.2), map_zsmul]

lemma push_bimLMul (q : ℤ) (u : U.A) (x : (TwistCol.module Y).M) :
    c.env.pushLin Y (bimLMul _ q u x) = bimLMul _ q (c.φ.toLin u) (c.env.pushLin Y x) := by
  rw [bimLMul, bimLMul, NUHom.pushLin_smul]
  conv_rhs => rw [← NUHom.pushLin_one]
  rw [← mul_smul, ← op_mul, env_one, pt_mul_of_zero Λ c.φ.one_mem c.φ.one_mem, envNU_pt, tw_φ,
    mul_one, ← tw_φ, ← c.φ.map_mul, mul_one]

lemma push_bimRMul (v : U.A) (x : (TwistCol.module Y).M) :
    c.env.pushLin Y (bimRMul _ x v) = bimRMul _ (c.env.pushLin Y x) (c.φ.toLin v) := by
  rw [bimRMul, bimRMul, NUHom.pushLin_smul]
  conv_rhs => rw [← NUHom.pushLin_one]
  rw [← mul_smul, ← op_mul, env_one, pt_mul_of_zero Λ c.φ.one_mem c.φ.one_mem, envNU_pt, one_mul,
    ← c.φ.map_mul, one_mul]

/-- The column `Σ q j · X j l · p l`. -/
def J (m : ℤ) : TwistBim data (TwistCol.module Y) m →ₗ[R] (TwistCol.module (c.env.push Y)).M where
  toFun X := ∑ j, ∑ l, bimRMul _ (bimLMul _ (m + data.deg l - data.deg j) (c.q j)
    (c.env.pushLin Y (X.val j l))) (c.p l)
  map_add' X Z := by
    simp only [TwistBim.val_add, map_add, bimLMul_add_right, bimRMul_add_left, Finset.sum_add_distrib]
  map_smul' r X := by
    simp only [TwistBim.val_smul, map_smul, bimLMul_smul_right, bimRMul_smul_left, Finset.smul_sum,
      RingHom.id_apply]

lemma J_apply (m : ℤ) (X : TwistBim data (TwistCol.module Y) m) :
    c.J Y m X = ∑ j, ∑ l, bimRMul _ (bimLMul _ (m + data.deg l - data.deg j) (c.q j)
      (c.env.pushLin Y (X.val j l))) (c.p l) := rfl

lemma J_mem {m : ℤ} (X : TwistBim data (TwistCol.module Y) m) :
    c.J Y m X ∈ (TwistCol.module (c.env.push Y)).grading m :=
  Submodule.sum_mem _ fun j _ ↦ Submodule.sum_mem _ fun l _ ↦
    (TwistCol.module (c.env.push Y)).mem_grading_congr (by ring)
      (bimRMul_mem _ (bimLMul_mem _ (c.q_mem j) (c.env.pushLin_mem Y (X.mem j l))) (c.p_mem l))

/-- `p j · (J X) · q l = X j l`. -/
lemma p_J_q {m : ℤ} (X : TwistBim data (TwistCol.module Y) m) (j l : α) :
    bimRMul _ (bimLMul _ m (c.p j) (c.J Y m X)) (c.q l) = c.env.pushLin Y (X.val j l) := by
  have hterm : ∀ a b, bimRMul _ (bimLMul _ m (c.p j) (bimRMul _ (bimLMul _
      (m + data.deg b - data.deg a) (c.q a) (c.env.pushLin Y (X.val a b))) (c.p b))) (c.q l) =
      if j = a then if b = l then c.env.pushLin Y (X.val a b) else 0 else 0 := by
    intro a b
    have h1 := bimLMul_rmul (TwistCol.module (c.env.push Y)) (q := m + data.deg b) (c.p_mem j) (c.p_mem b)
      (bimLMul _ (m + data.deg b - data.deg a) (c.q a) (c.env.pushLin Y (X.val a b)))
    have h2 := bimLMul_assoc (TwistCol.module (c.env.push Y)) (q := m + data.deg b - data.deg a)
      (c.p_mem j) (c.q_mem a) (c.env.pushLin Y (X.val a b))
    rw [show m + data.deg b + -data.deg b = m by ring] at h1
    rw [show data.deg a + (m + data.deg b - data.deg a) = m + data.deg b by ring] at h2
    rw [h1, h2, bimRMul_assoc, c.pq, c.pq]
    split_ifs with ha hb hb
    · subst hb
      rw [← push_bimLMul, ← push_bimRMul, X.cut_left, X.cut_right]
    · exact bimRMul_zero_right _ _
    · rw [bimLMul_zero_left, bimRMul_zero_left]
    · exact bimRMul_zero_right _ _
  rw [J_apply, bimLMul_sum_right, bimRMul_sum_left, Finset.sum_eq_single j]
  · rw [bimLMul_sum_right, bimRMul_sum_left, Finset.sum_eq_single l]
    · rw [hterm, if_pos rfl, if_pos rfl]
    · intro b _ hb; rw [hterm, if_pos rfl, if_neg hb]
    · simp
  · intro a _ ha
    rw [bimLMul_sum_right, bimRMul_sum_left]
    exact Finset.sum_eq_zero fun b _ ↦ by rw [hterm, if_neg (Ne.symm ha)]
  · simp

lemma J_d {m : ℤ} (X : TwistBim data (TwistCol.module Y) m) :
    c.J Y (m + 1) (TwistBim.d X) = (TwistCol.module (c.env.push Y)).d (c.J Y m X) := by
  let M' := TwistCol.module (c.env.push Y)
  have hterm : ∀ j l, M'.d (bimRMul M' (bimLMul M' (m + data.deg l - data.deg j) (c.q j)
        (c.env.pushLin Y (X.val j l))) (c.p l)) =
      ∑ k, bimRMul M' (bimLMul M' (m + 1 + data.deg l - data.deg k) (c.q k)
        (c.env.pushLin Y (bimLMul _ (m + data.deg l - data.deg j) (data.δ k j) (X.val j l)))) (c.p l) +
      TwistCol.sgn data j • bimRMul M' (bimLMul M' (m + 1 + data.deg l - data.deg j) (c.q j)
        (c.env.pushLin Y ((TwistCol.module Y).d (X.val j l)))) (c.p l) -
      (m.negOnePow : ℤ) • ∑ k, bimRMul M' (bimLMul M' (m + 1 + data.deg k - data.deg j) (c.q j)
        (c.env.pushLin Y (bimRMul _ (X.val j l) (data.δ l k)))) (c.p k) := by
    intro j l
    have hx := c.env.pushLin_mem Y (X.mem j l)
    rw [bimRMul_d M' (bimLMul_mem M' (c.q_mem j) hx) (c.p_mem l), bimLMul_d M' (c.q_mem j) hx,
      c.d_q, c.d_p, bimRMul_add_left, bimRMul_zsmul_left, bimLMul_sum_left, bimRMul_sum_left,
      ← neg_smul, bimRMul_zsmul_right, smul_smul, mul_neg, gm_sign_mul,
      gm_sign (a := data.deg j + (m + data.deg l - data.deg j) + data.deg l) (b := m)
        ⟨data.deg l, by ring⟩, neg_smul, ← sub_eq_add_neg, bimRMul_sum_right,
      show m + data.deg l - data.deg j + 1 = m + 1 + data.deg l - data.deg j by ring,
      ← c.env.pushLin_d]
    refine congrArg₂ (· - ·) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ ?_) rfl)
      (congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_))
    · rw [push_bimLMul]
      have h := bimLMul_assoc M' (q := m + data.deg l - data.deg j) (c.q_mem k)
        (c.φ.map_grading _ _ (data.δ_mem k j)) (c.env.pushLin Y (X.val j l))
      rw [← h]
      congr 2; ring
    · rw [push_bimRMul]
      have h := bimLMul_rmul M' (q := m + data.deg l - data.deg j) (c.q_mem j)
        (c.φ.map_grading _ _ (data.δ_mem l k)) (c.env.pushLin Y (X.val j l))
      rw [show m + data.deg l - data.deg j + (data.deg k - data.deg l + 1) =
        m + 1 + data.deg k - data.deg j by ring] at h
      rw [h, bimRMul_assoc]
  have hL : ∀ j l, bimRMul M' (bimLMul M' (m + 1 + data.deg l - data.deg j) (c.q j)
        (c.env.pushLin Y ((TwistBim.d X).val j l))) (c.p l) =
      ∑ k, bimRMul M' (bimLMul M' (m + 1 + data.deg l - data.deg j) (c.q j)
        (c.env.pushLin Y (bimLMul _ (m + data.deg l - data.deg k) (data.δ j k) (X.val k l)))) (c.p l) +
      TwistCol.sgn data j • bimRMul M' (bimLMul M' (m + 1 + data.deg l - data.deg j) (c.q j)
        (c.env.pushLin Y ((TwistCol.module Y).d (X.val j l)))) (c.p l) -
      (m.negOnePow : ℤ) • ∑ k, bimRMul M' (bimLMul M' (m + 1 + data.deg l - data.deg j) (c.q j)
        (c.env.pushLin Y (bimRMul _ (X.val j k) (data.δ k l)))) (c.p l) := by
    intro j l
    simp only [TwistBim.d, sub_eq_add_neg, map_add, map_neg, map_sum, map_zsmul, bimLMul_add_right,
      bimLMul_neg_right, bimLMul_zsmul_right, bimLMul_sum_right, bimRMul_add_left, bimRMul_neg_left,
      bimRMul_zsmul_left, bimRMul_sum_left]
  rw [J_apply, J_apply, map_sum]
  simp_rw [map_sum]
  rw [Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ hL j l,
    Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ hterm j l]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.smul_sum]
  refine congrArg₂ (· - ·) (congrArg₂ (· + ·) ?_ rfl) (congrArg _ ?_)
  · rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_comm
  · exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm

lemma op_pt_smul {A : DifferentialGradedAlgebra.{0, 0} R} (M : DifferentialGradedModule.{0, 0, 0} (E A))
    {m p : ℤ} {r : A.A} (hr : r ∈ A.grading p) (s : A.A) (z : M.M) :
    op (pt A r s) • z = ((m * p).negOnePow : ℤ) • bimRMul M (bimLMul M m r z) s := by
  rw [bimLMul_of_mem M hr, bimRMul_zsmul_left, smul_smul, sgn_sq, one_smul, bimRMul, ← mul_smul,
    ← op_mul, pt_mul_pt_one, one_mul]

/-- `J` intertwines the two-sided action of `TwistEnd.dga data`. -/
lemma J_envAct {m : ℤ} (X : TwistBim data (TwistCol.module Y) m) {d : ℤ}
    {e : (E (TwistEnd.dga data)).A} (he : e ∈ (E (TwistEnd.dga data)).grading d) :
    c.J Y (m + d) (TwistBim.envAct data _ X he) = op (c.henv.toLin e) • c.J Y m X := by
  let M' := TwistCol.module (c.env.push Y)
  -- a version of `J` on raw matrices, with the total degree `n` of the source
  let J' (n : ℤ) (F : α → α → (TwistCol.module Y).M) : M'.M :=
    ∑ j, ∑ l, bimRMul M' (bimLMul M' (n + data.deg l - data.deg j) (c.q j) (c.env.pushLin Y (F j l))) (c.p l)
  change J' (m + d) (fun j l ↦ TwistBim.envActEntry data _ X j l e) = _
  refine ed_induction_pt_mem_mat data (P := fun e _ ↦
    J' (m + d) (fun j l ↦ TwistBim.envActEntry data _ X j l e) = op (c.henv.toLin e) • c.J Y m X)
    ?_ ?_ ?_ ?_ he
  · simp only [J', map_zero, bimLMul_zero_right, bimRMul_zero_left, Finset.sum_const_zero, op_zero,
      zero_smul]
  · intro x y _ _ hx hy
    rw [map_add, MulOpposite.op_add, add_smul, ← hx, ← hy]
    simp only [J', map_add, bimLMul_add_right, bimRMul_add_left, Finset.sum_add_distrib]
  · intro r x _ hx
    rw [map_smul, op_smul, smul_assoc, ← hx]
    simp only [J', map_smul, bimLMul_smul_right, bimRMul_smul_left, Finset.smul_sum]
  · intro p q P Q hP hQ hpq
    subst hpq
    have hhP := c.hom.map_grading _ _ hP
    rw [show c.henv.toLin (pt (TwistEnd.dga data) P Q) = pt Λ (c.hom.toLin P) (c.hom.toLin Q) from
      envNU_pt _ _ _ _, op_pt_smul M' (m := m) hhP]
    have hL : ∀ a b, bimRMul M' (bimLMul M' m (c.hom.toLin P) (bimRMul M' (bimLMul M'
          (m + data.deg b - data.deg a) (c.q a) (c.env.pushLin Y (X.val a b))) (c.p b))) (c.hom.toLin Q) =
        ∑ j, ∑ l, bimRMul M' (bimLMul M' (m + (p + q) + data.deg l - data.deg j) (c.q j)
          (c.env.pushLin Y (bimRMul _ (bimLMul _ (m + data.deg b - data.deg a)
            (TwistEnd.val data P j a) (X.val a b)) (TwistEnd.val data Q b l)))) (c.p l) := by
      intro a b
      have h1 := bimLMul_rmul M' (q := m + data.deg b) hhP (c.p_mem b)
        (bimLMul _ (m + data.deg b - data.deg a) (c.q a) (c.env.pushLin Y (X.val a b)))
      rw [show m + data.deg b + -data.deg b = m by ring] at h1
      have h2 := bimLMul_assoc M' (q := m + data.deg b - data.deg a)
        hhP (c.q_mem a) (c.env.pushLin Y (X.val a b))
      rw [show data.deg a + (m + data.deg b - data.deg a) = m + data.deg b by ring] at h2
      rw [h1, h2, bimRMul_assoc, show c.hom.toLin P * c.q a = _ from c.homLin_mul_q P a,
        show c.p b * c.hom.toLin Q = _ from c.p_mul_homLin Q b, bimLMul_sum_left, bimRMul_sum_left]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [bimRMul_sum_right]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hPja := c.φ.map_grading _ _ (hP j a)
      have hQbl := c.φ.map_grading _ _ (hQ b l)
      have h3 := bimLMul_assoc M' (q := m + data.deg b - data.deg a) (c.q_mem j) hPja
        (c.env.pushLin Y (X.val a b))
      have h4 := bimLMul_rmul M' (q := p + data.deg a - data.deg j + (m + data.deg b - data.deg a))
        (c.q_mem j) hQbl (bimLMul M' (m + data.deg b - data.deg a)
          (c.φ.toLin (TwistEnd.val data P j a)) (c.env.pushLin Y (X.val a b)))
      rw [push_bimRMul, push_bimLMul, ← bimRMul_assoc, ← h3, ← h4]
      congr 2; ring
    rw [J_apply, bimLMul_sum_right, bimRMul_sum_left, Finset.smul_sum]
    have hR : ∀ a, ((m * p).negOnePow : ℤ) • bimRMul M' (bimLMul M' m (c.hom.toLin P)
          (∑ b, bimRMul M' (bimLMul M' (m + data.deg b - data.deg a) (c.q a)
            (c.env.pushLin Y (X.val a b))) (c.p b))) (c.hom.toLin Q) =
        ∑ b, ∑ j, ∑ l, bimRMul M' (bimLMul M' (m + (p + q) + data.deg l - data.deg j) (c.q j)
          (c.env.pushLin Y (bimRMul _ (bimLMul _ (m + data.deg b - data.deg a)
            (TwistEnd.val data (tw (TwistEnd.dga data) m P) j a) (X.val a b)) (TwistEnd.val data Q b l)))) (c.p l) := by
      intro a
      rw [bimLMul_sum_right, bimRMul_sum_left, Finset.smul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [hL, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hz : TwistEnd.val data (tw (TwistEnd.dga data) m P) j a =
          ((m * p).negOnePow : ℤ) • TwistEnd.val data P j a := by
        rw [tw_of_mem (TwistEnd.dga data) m hP, mul_comm p m]; rfl
      rw [hz, bimLMul_zsmul_left, bimRMul_zsmul_left, map_zsmul, bimLMul_zsmul_right, bimRMul_zsmul_left]
    rw [Finset.sum_congr rfl fun a _ ↦ hR a]
    -- reorder the four sums
    have hord : ∀ F : α → α → α → α → M'.M,
        ∑ j, ∑ l, ∑ a, ∑ b, F j l a b = ∑ a, ∑ b, ∑ j, ∑ l, F j l a b := fun F ↦ by
      calc _ = ∑ j, ∑ a, ∑ l, ∑ b, F j l a b := Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
        _ = ∑ a, ∑ j, ∑ l, ∑ b, F j l a b := Finset.sum_comm
        _ = ∑ a, ∑ j, ∑ b, ∑ l, F j l a b :=
            Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
    refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_) (hord _)
    refine (congrArg (fun z ↦ bimRMul M' (bimLMul M' (m + (p + q) + data.deg l - data.deg j) (c.q j)
      (c.env.pushLin Y z)) (c.p l)) (TwistBim.envActEntry_pt data _ X j l P Q)).trans ?_
    simp only [map_sum, bimLMul_sum_right, bimRMul_sum_left]

end MCtx

end IntegralARC.Crossing
