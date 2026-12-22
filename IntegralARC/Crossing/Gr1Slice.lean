/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Crossing.Gr1Lift

/-! # Coordinate slices of Morita contexts

A slice `MCtx.Slice c c' s i` is a non-unital DG algebra map `ϑ : Λ → Γ` carrying the context `c`
for `data` to the coordinates `i` of the context `c'` for `data'`, along `s : U → U'`.
A pair of slices carries the cone of a lift over `Env.E Λ` to a block of the cone of another lift
over `Env.E Γ`, and hence transports acyclicity.
-/

@[expose] public noncomputable section

namespace IntegralARC.Crossing

open CategoryTheory DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule
  DifferentialGraded.Bimodule MulOpposite IntegralARC.Lift IntegralARC.Kernel
  IntegralARC.Lift.FiniteDirectedDGA IntegralARC.Kernel.Env TauCeti
open scoped TensorProduct DirectSum BigOperators

variable {R : Type} [CommRing R]

/-- Acyclicity is invariant under reindexing, degree shifts and signs. -/
lemma isAcyclic_of_match {B : DifferentialGradedAlgebra.{0, 0} R} {ι κ : Type}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {C : TwistCol.Data B ι}
    (hC : TwistCol.IsAcyclic C) (P : TwistCol.Data B κ) (e : κ ≃ ι) (k : ℤ) (ε : ι → ℤˣ)
    (hdeg : ∀ i, P.deg i = C.deg (e i) - k) (hf : ∀ i, P.f i = C.f (e i))
    (hδ : ∀ j i, P.δ j i = ((ε (e j) * ε (e i) : ℤˣ) : ℤ) • ((k.negOnePow : ℤ) • C.δ (e j) (e i))) :
    TwistCol.IsAcyclic P := by
  refine TwistCol.isAcyclic_of_congr (fun i ↦ ?_) (fun i ↦ ?_) (fun j i ↦ ?_)
    (TwistCol.isAcyclic_reindex e (TwistCol.isAcyclic_changeSign ε (TwistCol.isAcyclic_shift (-k) hC)))
  · exact (sub_eq_add_neg _ _).symm.trans (hdeg i).symm
  · exact (hf i).symm
  · rw [hδ, ← Int.negOnePow_neg]; rfl

/-- A twisted complex consisting of two cells and an invertible arrow is acyclic. -/
lemma isAcyclic_of_unit {B : DifferentialGradedAlgebra.{0, 0} R} {κ : Type}
    [Fintype κ] [DecidableEq κ] (T : TwistCol.Data B κ) (a b : κ) (hab : a ≠ b)
    (hall : ∀ i, i = a ∨ i = b) (hdeg : T.deg a = T.deg b + 1)
    (haa : T.δ a a = 0) (hbb : T.δ b b = 0) (hba : T.δ b a = 0)
    (v : B.A) (hv_mem : v ∈ B.grading 0)
    (huv : T.δ a b * v = T.f a) (hvu : v * T.δ a b = T.f b) : TwistCol.IsAcyclic T := by
  have hdab : B.d (T.δ a b) = 0 := by
    have h := T.mc a b
    have h0 : ∑ i, T.δ a i * T.δ i b = 0 := Finset.sum_eq_zero fun i _ ↦ by
      rcases hall i with rfl | rfl
      · rw [haa, zero_mul]
      · rw [hbb, mul_zero]
    rw [h0, zero_add] at h
    have h1 := congrArg (((T.deg a).negOnePow : ℤ) • ·) h
    simpa only [smul_smul, MCtx.sgn_sq, one_smul, smul_zero] using h1
  let v' := T.f b * v * T.f a
  have hl : T.f b * v' = v' := by
    change T.f b * (T.f b * v * T.f a) = T.f b * v * T.f a
    rw [← mul_assoc, ← mul_assoc, T.f_idem]
  have hr : v' * T.f a = v' := by
    change T.f b * v * T.f a * T.f a = T.f b * v * T.f a
    rw [mul_assoc, T.f_idem]
  have hm : v' ∈ B.grading 0 := by
    have h := SetLike.mul_mem_graded (SetLike.mul_mem_graded (T.f_mem b) hv_mem) (T.f_mem a)
    simpa using h
  have h1 : T.δ a b * v' = T.f a := by
    change T.δ a b * (T.f b * v * T.f a) = _
    rw [← mul_assoc, ← mul_assoc, T.δ_right, huv, T.f_idem]
  have h2 : v' * T.δ a b = T.f b := by
    change T.f b * v * T.f a * T.δ a b = _
    rw [mul_assoc, T.δ_left, mul_assoc, hvu, T.f_idem]
  have hd : B.d v' = 0 := by
    have h3 : B.d (T.δ a b * v') = 0 := by rw [h1, T.f_d]
    rw [DGA.leibniz_left B (T.δ_mem a b), hdab, zero_mul, zero_add] at h3
    have h4 : T.δ a b * B.d v' = 0 := by
      have h5 := congrArg (((T.deg b - T.deg a + 1).negOnePow : ℤ) • ·) h3
      simpa only [smul_smul, MCtx.sgn_sq, one_smul, smul_zero] using h5
    have h5 : B.d v' = T.f b * B.d v' := by
      conv_lhs => rw [← hl]
      rw [B.leibniz 0 0 _ _ (T.f_mem b) hm, T.f_d]
      simp
    rw [h5, ← h2, mul_assoc, h4, mul_zero]
  refine (TwistCol.isAcyclic_gaussian_iff T a b hab hdeg haa hbb hba hdab _ hm hd hl hr h1 h2).mpr ?_
  have : IsEmpty { i : κ // i ≠ a ∧ i ≠ b } := ⟨fun i ↦ (hall i.1).elim i.2.1 i.2.2⟩
  exact TwistCol.isAcyclic_of_isEmpty _

/-- A weight for the cone of a map of weighted twisted complexes. -/
lemma exists_cone_weight {B : DifferentialGradedAlgebra.{0, 0} R} {ι κ : Type} [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] {S : TwistCol.Data B ι} {T : TwistCol.Data B κ}
    (F : TwistCol.MapData S T) (w : ι → ℕ) (w' : κ → ℕ) (hw : ∀ j i, S.δ j i ≠ 0 → w j < w i)
    (hw' : ∀ j i, T.δ j i ≠ 0 → w' j < w' i) :
    ∃ W : κ ⊕ ι → ℕ, ∀ j i, (TwistCol.cone F).δ j i ≠ 0 → W j < W i := by
  refine ⟨Sum.elim w' (fun i ↦ w i + (∑ k, w' k) + 1), fun j i h ↦ ?_⟩
  rcases j with j | j <;> rcases i with i | i
  · exact hw' j i h
  · have h1 : w' j ≤ ∑ k, w' k := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    simp only [Sum.elim_inl, Sum.elim_inr]; omega
  · exact absurd rfl h
  · have h1 := hw j i fun h0 ↦ h (by change -S.δ j i = 0; rw [h0, neg_zero])
    simp only [Sum.elim_inr]; omega

/-- A DG algebra map followed by multiplication with a commuting closed idempotent. -/
def NUHom.cut {A B : DifferentialGradedAlgebra.{0, 0} R} (φ : A.Hom B) (e : B.A)
    (he : e ∈ B.grading 0) (hee : e * e = e) (hed : B.d e = 0)
    (hc : ∀ x, e * φ.toAlgebraHom x = φ.toAlgebraHom x * e) : NUHom A B where
  toLin := (LinearMap.mulRight R e).comp φ.toAlgebraHom.toLinearMap
  map_mul x y := by
    change φ.toAlgebraHom (x * y) * e = φ.toAlgebraHom x * e * (φ.toAlgebraHom y * e)
    rw [_root_.map_mul, mul_assoc _ e, ← mul_assoc e, hc, mul_assoc _ e e, hee, mul_assoc]
  map_grading n x hx := by
    have h := SetLike.mul_mem_graded (φ.map_grading n x hx) he
    rwa [add_zero] at h
  map_d x := by
    change φ.toAlgebraHom (A.d x) * e = B.d (φ.toAlgebraHom x * e)
    induction x using DirectSum.Decomposition.inductionOn A.grading with
    | zero => simp only [map_zero, zero_mul]
    | add x y hx hy => simp only [map_add, add_mul, hx, hy]
    | @homogeneous n x =>
      rw [DGA.leibniz_left B (φ.map_grading n _ x.2), hed, mul_zero, smul_zero, add_zero]
      exact congrArg (· * e) (φ.map_d x.1)

lemma NUHom.cut_toLin {A B : DifferentialGradedAlgebra.{0, 0} R} (φ : A.Hom B) (e : B.A)
    (he hee hed hc) (x : A.A) :
    (NUHom.cut φ e he hee hed hc).toLin x = φ.toAlgebraHom x * e := rfl

namespace MCtx

variable {U U' Λ Γ : DifferentialGradedAlgebra.{0, 0} R} {α α' : Type} [Fintype α] [DecidableEq α]
  [Fintype α'] [DecidableEq α'] {data : TwistCol.Data U α} {data' : TwistCol.Data U' α'}

/-- A coordinate slice of contexts. -/
structure Slice (c : MCtx data Λ) (c' : MCtx data' Γ) (s : NUHom U U') (i : α → α') where
  ϑ : NUHom Λ Γ
  ϑ_φ : ∀ u, ϑ.toLin (c.φ.toLin u) = c'.φ.toLin (s.toLin u)
  ϑ_q : ∀ j, ϑ.toLin (c.q j) = c'.q (i j)
  ϑ_p : ∀ j, ϑ.toLin (c.p j) = c'.p (i j)
  deg : ∀ j, data'.deg (i j) = data.deg j
  inj : Function.Injective i

/-- The slice of the universal context. -/
def plusSlice (data : TwistCol.Data U α) (c' : MCtx data' Γ)
    (hq : ∀ j, c'.φ.toLin 1 * c'.q j = 0) (hp : ∀ j, c'.p j * c'.φ.toLin 1 = 0)
    (s : NUHom U U') (i : α → α') (hi : Function.Injective i) (hdeg : ∀ j, data'.deg (i j) = data.deg j)
    (hf : ∀ j, data'.f (i j) = s.toLin (data.f j))
    (hδ : ∀ k j, data'.δ (i k) (i j) = s.toLin (data.δ k j))
    (hδq : ∀ k j, k ∉ Set.range i → data'.δ k (i j) = 0)
    (hδp : ∀ k j, k ∉ Set.range i → data'.δ (i j) k = 0) :
    Slice (plusCtx data) c' s i :=
  let c₁ := c'.slice data s i hi hdeg hf hδ hδq hδp
  have hq₁ : ∀ j, c₁.φ.toLin 1 * c₁.q j = 0 := fun j ↦ by
    change c'.φ.toLin (s.toLin 1) * c'.q (i j) = 0
    conv_lhs => rw [show s.toLin 1 = s.toLin 1 * 1 from (mul_one _).symm]
    rw [c'.φ.map_mul, mul_assoc, hq, mul_zero]
  have hp₁ : ∀ j, c₁.p j * c₁.φ.toLin 1 = 0 := fun j ↦ by
    change c'.p (i j) * c'.φ.toLin (s.toLin 1) = 0
    conv_lhs => rw [show s.toLin 1 = 1 * s.toLin 1 from (one_mul _).symm]
    rw [c'.φ.map_mul, ← mul_assoc, hp, zero_mul]
  let c₂ := c₁.plus hq₁ hp₁
  have hE : ∀ a b (r : U.A), c₂.hom.toLin (plusE data a b r) = c₂.q a * c₂.φ.toLin r * c₂.p b := fun a b r ↦ by
    rw [hom_toLin, Finset.sum_eq_single a, Finset.sum_eq_single b]
    · rw [plusE_val, if_pos ⟨rfl, rfl⟩, c₂.φ.map_mul, c₂.φ.map_mul, ← mul_assoc, ← mul_assoc, c₂.q_f,
        mul_assoc _ _ (c₂.p b), c₂.f_p]
    · intro l _ hl
      rw [plusE_val, if_neg (fun h ↦ hl h.2), map_zero, mul_zero, zero_mul]
    · simp
    · intro j _ hj
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [plusE_val, if_neg (fun h ↦ hj h.1), map_zero, mul_zero, zero_mul]
    · simp
  have hφ1 : ∀ u, c₁.φ.toLin 1 * c₁.φ.toLin u * c₁.φ.toLin 1 = c₁.φ.toLin u := fun u ↦ by
    rw [← c₁.φ.map_mul, ← c₁.φ.map_mul, one_mul, mul_one]
  { ϑ := c₂.hom
    ϑ_φ := fun u ↦ (hE none none u).trans (hφ1 u)
    ϑ_q := fun j ↦ (hE (some j) none 1).trans (by
      change c₁.q j * c₁.φ.toLin 1 * c₁.φ.toLin 1 = c₁.q j
      rw [q_φ_one, q_φ_one])
    ϑ_p := fun j ↦ (hE none (some j) 1).trans (by
      change c₁.φ.toLin 1 * c₁.φ.toLin 1 * c₁.p j = c₁.p j
      rw [mul_assoc, φ_one_p, φ_one_p])
    deg := hdeg
    inj := hi }

variable {c : MCtx data Λ} {c' : MCtx data' Γ} {se sh : NUHom U U'} {ie ih : α → α'}
  (Se : Slice c c' se ie) (Sh : Slice c c' sh ih)

lemma Slice.hom {s : NUHom U U'} {i : α → α'} (S : Slice c c' s i) (M : (TwistEnd.dga data).A)
    (M' : (TwistEnd.dga data').A)
    (hin : ∀ j l, TwistEnd.val data' M' (i j) (i l) = s.toLin (TwistEnd.val data M j l))
    (hout : ∀ a b, a ∉ Set.range i ∨ b ∉ Set.range i → TwistEnd.val data' M' a b = 0) :
    S.ϑ.toLin (c.hom.toLin M) = c'.hom.toLin M' := by
  rw [hom_toLin, hom_toLin, map_sum]
  refine Finset.sum_of_injOn (s := Finset.univ) i S.inj.injOn (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [hout a b (Or.inl (by simpa using ha)), map_zero, mul_zero, zero_mul]
  · intro j _
    rw [map_sum]
    refine Finset.sum_of_injOn (s := Finset.univ) i S.inj.injOn (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro b _ hb
      rw [hout (i j) b (Or.inr (by simpa using hb)), map_zero, mul_zero, zero_mul]
    · intro l _
      rw [hin, S.ϑ.map_mul, S.ϑ.map_mul, S.ϑ_φ, S.ϑ_q, S.ϑ_p]

/-- The map of enveloping algebras of two slices. -/
abbrev sliceEnv : NUHom (E Λ) (E Γ) := envNU Se.ϑ Sh.ϑ

lemma sliceEnv_env (u : (E U).A) :
    (sliceEnv Se Sh).toLin (c.env.toLin u) = c'.env.toLin ((envNU se sh).toLin u) := by
  induction u using Env.induction_pt U with
  | h0 => simp only [map_zero]
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hpt _ _ r s _ _ => rw [envNU_pt, envNU_pt, envNU_pt, envNU_pt, Se.ϑ_φ, Sh.ϑ_φ]

variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

lemma ent_J (Y : TwistCol.Data (E U) ι) {m : ℤ} (X : TwistBim data (TwistCol.module Y) m) (t : ι) :
    TwistCol.ent _ (c.J Y m X) t = ∑ j, ∑ l, (((m + data.deg l - data.deg j) * data.deg j).negOnePow : ℤ) •
      (c.env.toLin (TwistCol.ent Y (X.val j l) t) * pt Λ (c.q j) (c.p l)) := by
  rw [J_apply, TwistCol.ent_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [TwistCol.ent_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [bimLMul_of_mem _ (c.q_mem j), bimRMul_zsmul_left, TwistCol.ent_zsmul, Pi.smul_apply, bimRMul,
    ← mul_smul, ← op_mul, pt_mul_pt_one, one_mul]
  rfl

/-- The entries of the columns of two twisted bimodules which agree on a slice. -/
lemma sliceEnv_J (Y : TwistCol.Data (E U) ι) (Y' : TwistCol.Data (E U') ι') {m m' k : ℤ}
    (hm : m' = m - k) (X : TwistBim data (TwistCol.module Y) m)
    (X' : TwistBim data' (TwistCol.module Y') m') (t : ι) (t' : ι')
    (hin : ∀ j l, TwistCol.ent Y' (X'.val (ie j) (ih l)) t' = ((k * data.deg j).negOnePow : ℤ) •
      (envNU se sh).toLin (TwistCol.ent Y (X.val j l) t))
    (hout : ∀ a b, a ∉ Set.range ie ∨ b ∉ Set.range ih → TwistCol.ent Y' (X'.val a b) t' = 0) :
    TwistCol.ent _ (c'.J Y' m' X') t' = (sliceEnv Se Sh).toLin (TwistCol.ent _ (c.J Y m X) t) := by
  rw [ent_J, ent_J, map_sum]
  symm
  refine Finset.sum_of_injOn (s := Finset.univ) ie Se.inj.injOn (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [hout a b (Or.inl (by simpa using ha)), map_zero, zero_mul, smul_zero]
  · intro j _
    rw [map_sum]
    refine Finset.sum_of_injOn (s := Finset.univ) ih Sh.inj.injOn (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro b _ hb
      rw [hout (ie j) b (Or.inr (by simpa using hb)), map_zero, zero_mul, smul_zero]
    · intro l _
      rw [hin, map_zsmul, map_zsmul, (sliceEnv Se Sh).map_mul, sliceEnv_env, envNU_pt, Se.ϑ_q, Sh.ϑ_p,
        Se.deg, Sh.deg, smul_mul_assoc, smul_smul, gm_sign_mul]
      congr 1
      refine gm_sign ?_
      subst hm
      exact ⟨0, by ring⟩

end MCtx

section Block

variable {U U' Λ Γ A A' : DifferentialGradedAlgebra.{0, 0} R} {α α' : Type}
  [Fintype α] [DecidableEq α] [Fintype α'] [DecidableEq α']
  {data : TwistCol.Data U α} {data' : TwistCol.Data U' α'}
  {c : MCtx data Λ} {c' : MCtx data' Γ} {se sh : NUHom U U'} {ie ih : α → α'}
  (Se : c.Slice c' se ie) (Sh : c.Slice c' sh ih)
  {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {ρ : A.Hom (TwistEnd.dga data)} {ψ : A.Hom U} {ρ' : A'.Hom (TwistEnd.dga data')} {ψ' : A'.Hom U'}
  {T : TwistCol.Data (E A) ι} {T' : TwistCol.Data (E A') ι'}
  {vL vR : ι → A.A} {hvL : ∀ i, vL i ∈ A.grading 0} {hvR : ∀ i, vR i ∈ A.grading 0}
  {vL' vR' : ι' → A'.A} {hvL' : ∀ i, vL' i ∈ A'.grading 0} {hvR' : ∀ i, vR' i ∈ A'.grading 0}
  (L : P1TwistLift data ρ (TwistCol.module (TwistCol.push (envMap ψ) T)) T vL vR hvL hvR)
  (hf : ∀ i, T.f i = pt A (vL i) (vR i))
  (L' : P1TwistLift data' ρ' (TwistCol.module (TwistCol.push (envMap ψ') T')) T' vL' vR' hvL' hvR')
  (hf' : ∀ i, T'.f i = pt A' (vL' i) (vR' i))

/-- **Transport of acyclicity to a block.** A block of the cone of `L'` which is a slice of the cone
of `L`, up to a shift by `k`, is acyclic if the cone of `L` is. -/
theorem block_acyclic (hC : TwistCol.IsAcyclic (TwistCol.cone (c.liftCone L hf)))
    (w : ι ⊕ ι → ℕ) (hw : ∀ j i, (TwistCol.cone (c.liftCone L hf)).δ j i ≠ 0 → w j < w i)
    (σ : (E A).A → (E A').A)
    (hψ : ∀ u, (envMap ψ').toAlgebraHom (σ u) = (envNU se sh).toLin ((envMap ψ).toAlgebraHom u))
    (hρ : ∀ u, (MCtx.sliceEnv Se Sh).toLin (c.henv.toLin ((envMap ρ).toAlgebraHom u)) =
      c'.henv.toLin ((envMap ρ').toAlgebraHom (σ u)))
    (r : ι' ⊕ ι' → ℕ) (hr : ∀ j i, (TwistCol.cone (c'.liftCone L' hf')).δ j i ≠ 0 → r j ≤ r i) (n : ℕ)
    (emb : ι → ι') (e : { i : ι' ⊕ ι' // r i = n } ≃ ι ⊕ ι)
    (he : ∀ i, i.1 = Sum.map emb emb (e i)) (k : ℤ)
    (hdeg : ∀ t, T'.deg (emb t) = T.deg t - k) (hfT : ∀ t, T'.f (emb t) = σ (T.f t))
    (hδT : ∀ t s, T'.δ (emb t) (emb s) = (k.negOnePow : ℤ) • σ (T.δ t s))
    (hin : ∀ t s j l, TwistCol.ent (TwistCol.push (envMap ψ') T') ((L'.κ (emb s)).val (ie j) (ih l)) (emb t) =
      ((k * data.deg j).negOnePow : ℤ) •
        (envNU se sh).toLin (TwistCol.ent (TwistCol.push (envMap ψ) T) ((L.κ s).val j l) t))
    (hout : ∀ t s a b, a ∉ Set.range ie ∨ b ∉ Set.range ih →
      TwistCol.ent (TwistCol.push (envMap ψ') T') ((L'.κ (emb s)).val a b) (emb t) = 0) :
    TwistCol.IsAcyclic (pieceData (TwistCol.cone (c'.liftCone L' hf')) r hr n) := by
  let ε : ι ⊕ ι → ℤˣ := Sum.elim (fun _ ↦ 1) (fun _ ↦ k.negOnePow)
  have hkk : (k.negOnePow : ℤ) * (k.negOnePow : ℤ) = 1 := MCtx.sgn_sq k
  have hψ' : ∀ u, (MCtx.sliceEnv Se Sh).toLin (c.env.toLin ((envMap ψ).toAlgebraHom u)) =
      c'.env.toLin ((envMap ψ').toAlgebraHom (σ u)) := fun u ↦ by rw [MCtx.sliceEnv_env, hψ]
  refine isAcyclic_of_match (isAcyclic_push (MCtx.sliceEnv Se Sh) _ w hw hC) _ e k ε
    (fun i ↦ ?_) (fun i ↦ ?_) (fun j i ↦ ?_)
  · change (TwistCol.cone (c'.liftCone L' hf')).deg i.1 = _
    rw [he i]
    rcases e i with t | t
    · exact hdeg t
    · change T'.deg (emb t) - 1 = T.deg t - 1 - k
      rw [hdeg]; ring
  · change (TwistCol.cone (c'.liftCone L' hf')).f i.1 = _
    rw [he i]
    rcases e i with t | t
    · change c'.env.toLin ((envMap ψ').toAlgebraHom (T'.f (emb t))) =
        (MCtx.sliceEnv Se Sh).toLin (c.env.toLin ((envMap ψ).toAlgebraHom (T.f t)))
      rw [hψ', hfT]
    · change c'.henv.toLin ((envMap ρ').toAlgebraHom (T'.f (emb t))) =
        (MCtx.sliceEnv Se Sh).toLin (c.henv.toLin ((envMap ρ).toAlgebraHom (T.f t)))
      rw [hρ, hfT]
  · change (TwistCol.cone (c'.liftCone L' hf')).δ j.1 i.1 = _
    rw [he i, he j]
    rcases e j with t | t <;> rcases e i with s | s
    · change c'.env.toLin ((envMap ψ').toAlgebraHom (T'.δ (emb t) (emb s))) = ((1 * 1 : ℤˣ) : ℤ) •
        ((k.negOnePow : ℤ) • (MCtx.sliceEnv Se Sh).toLin (c.env.toLin ((envMap ψ).toAlgebraHom (T.δ t s))))
      rw [hψ', hδT, map_zsmul, map_zsmul, mul_one, Units.val_one, one_smul]
    · change TwistCol.ent _ (c'.J _ _ (L'.κ (emb s))) (emb t) = ((1 * k.negOnePow : ℤˣ) : ℤ) •
        ((k.negOnePow : ℤ) • (MCtx.sliceEnv Se Sh).toLin (TwistCol.ent _ (c.J _ _ (L.κ s)) t))
      rw [smul_smul, one_mul, hkk, one_smul]
      exact MCtx.sliceEnv_J Se Sh _ _ (hdeg s) _ _ t (emb t) (hin t s) (hout t s)
    · change (0 : (E Γ).A) = _ • (_ • (MCtx.sliceEnv Se Sh).toLin 0)
      rw [map_zero, smul_zero, smul_zero]
    · change -c'.henv.toLin ((envMap ρ').toAlgebraHom (T'.δ (emb t) (emb s))) =
        ((k.negOnePow * k.negOnePow : ℤˣ) : ℤ) •
        ((k.negOnePow : ℤ) • (MCtx.sliceEnv Se Sh).toLin (-c.henv.toLin ((envMap ρ).toAlgebraHom (T.δ t s))))
      rw [map_neg, hρ, hδT, map_zsmul, map_zsmul, Units.val_mul, hkk, one_smul, smul_neg]

end Block

section Cell

variable {U Λ A : DifferentialGradedAlgebra.{0, 0} R} {α : Type} [Fintype α] [DecidableEq α]
  {data : TwistCol.Data U α} (c : MCtx data Λ) {ι : Type} [Fintype ι] [DecidableEq ι]
  {ρ : A.Hom (TwistEnd.dga data)} {ψ : A.Hom U} {T : TwistCol.Data (E A) ι}
  {vL vR : ι → A.A} {hvL : ∀ i, vL i ∈ A.grading 0} {hvR : ∀ i, vR i ∈ A.grading 0}
  (L : P1TwistLift data ρ (TwistCol.module (TwistCol.push (envMap ψ) T)) T vL vR hvL hvR)
  (hf : ∀ i, T.f i = pt A (vL i) (vR i))

lemma MCtx.hom_single (M : (TwistEnd.dga data).A) (a : α)
    (hM : ∀ j l, TwistEnd.val data M j l = if j = a ∧ l = a then data.f a else 0) :
    c.hom.toLin M = c.q a * c.p a := by
  rw [MCtx.hom_toLin, Finset.sum_eq_single a, Finset.sum_eq_single a]
  · rw [hM, if_pos ⟨rfl, rfl⟩, c.q_f]
  · intro l _ hl; rw [hM, if_neg (fun h ↦ hl h.2), map_zero, mul_zero, zero_mul]
  · simp
  · intro j _ hj
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [hM, if_neg (fun h ↦ hj h.1), map_zero, mul_zero, zero_mul]
  · simp

lemma liftCone_entry (t s : ι) : (TwistCol.cone (c.liftCone L hf)).δ (.inl t) (.inr s) =
    TwistCol.ent _ (c.J (TwistCol.push (envMap ψ) T) _ (L.κ s)) t := rfl

/-- The connecting entry vanishes when all matrix entries vanish. -/
lemma liftCone_entry_zero (t s : ι)
    (h : ∀ a b, TwistCol.ent (TwistCol.push (envMap ψ) T) ((L.κ s).val a b) t = 0) :
    (TwistCol.cone (c.liftCone L hf)).δ (.inl t) (.inr s) = 0 := by
  rw [liftCone_entry, MCtx.ent_J]
  refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
  rw [h, map_zero, zero_mul, smul_zero]

/-- A block of the cone consisting of a single generator with an elementary lift is acyclic. -/
theorem cell_acyclic (r : ι ⊕ ι → ℕ) (hr : ∀ j i, (TwistCol.cone (c.liftCone L hf)).δ j i ≠ 0 → r j ≤ r i)
    (n : ℕ) (y : ι) (hy : ∀ i, r i = n ↔ i = .inl y ∨ i = .inr y) (hδ : T.δ y y = 0)
    (a b : α) (hda : data.deg a = 0) (hdb : data.deg b = 0)
    (hψ : (envMap ψ).toAlgebraHom (T.f y) = pt U (data.f a) (data.f b))
    (hρa : ∀ j l, TwistEnd.val data (ρ.toAlgebraHom (vL y)) j l = if j = a ∧ l = a then data.f a else 0)
    (hρb : ∀ j l, TwistEnd.val data (ρ.toAlgebraHom (vR y)) j l = if j = b ∧ l = b then data.f b else 0)
    (hX : ∀ j l, TwistCol.ent (TwistCol.push (envMap ψ) T) ((L.κ y).val j l) y =
      if j = a ∧ l = b then pt U (data.f a) (data.f b) else 0) :
    TwistCol.IsAcyclic (pieceData (TwistCol.cone (c.liftCone L hf)) r hr n) := by
  have hqa : c.q a ∈ Λ.grading 0 := hda ▸ c.q_mem a
  have hqb : c.q b ∈ Λ.grading 0 := hdb ▸ c.q_mem b
  have hpa : c.p a ∈ Λ.grading 0 := by have h := c.p_mem a; rwa [hda, neg_zero] at h
  have hpb : c.p b ∈ Λ.grading 0 := by have h := c.p_mem b; rwa [hdb, neg_zero] at h
  have hfa : c.φ.toLin (data.f a) ∈ Λ.grading 0 := c.φ.map_grading 0 _ (data.f_mem a)
  have hfb : c.φ.toLin (data.f b) ∈ Λ.grading 0 := c.φ.map_grading 0 _ (data.f_mem b)
  have hJ : TwistCol.ent _ (c.J (TwistCol.push (envMap ψ) T) _ (L.κ y)) y = pt Λ (c.q a) (c.p b) := by
    rw [MCtx.ent_J, Finset.sum_eq_single a, Finset.sum_eq_single b]
    · rw [hX, if_pos ⟨rfl, rfl⟩, hda, mul_zero, Int.negOnePow_zero, Units.val_one, one_smul, envNU_pt,
        pt_mul_of_zero Λ hfa hfb, c.q_f, c.f_p]
    · intro l _ hl
      rw [hX, if_neg (fun h ↦ hl h.2), map_zero, zero_mul, smul_zero]
    · simp
    · intro j _ hj
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [hX, if_neg (fun h ↦ hj h.1), map_zero, zero_mul, smul_zero]
    · simp
  refine isAcyclic_of_unit _ ⟨.inl y, (hy _).2 (Or.inl rfl)⟩ ⟨.inr y, (hy _).2 (Or.inr rfl)⟩
    (by simp) (fun i ↦ ?_) ?_ ?_ ?_ rfl (pt Λ (c.p a) (c.q b)) (pt_mem Λ hpa hqb) ?_ ?_
  · rcases (hy i.1).1 i.2 with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  · change T.deg y = T.deg y - 1 + 1
    ring
  · change c.env.toLin ((envMap ψ).toAlgebraHom (T.δ y y)) = 0
    rw [hδ, map_zero, map_zero]
  · change -c.henv.toLin ((envMap ρ).toAlgebraHom (T.δ y y)) = 0
    rw [hδ, map_zero, map_zero, neg_zero]
  · change TwistCol.ent _ (c.J (TwistCol.push (envMap ψ) T) _ (L.κ y)) y * _ =
      c.env.toLin ((envMap ψ).toAlgebraHom (T.f y))
    rw [hJ, pt_mul_of_zero Λ hqa hpb, hψ, envNU_pt, c.pq, c.pq, if_pos rfl, if_pos rfl]
  · change _ * TwistCol.ent _ (c.J (TwistCol.push (envMap ψ) T) _ (L.κ y)) y =
      c.henv.toLin ((envMap ρ).toAlgebraHom (T.f y))
    rw [hJ, pt_mul_of_zero Λ hpa hqb, hf, envMap_pt, envNU_pt, c.hom_single _ a hρa, c.hom_single _ b hρb]

end Cell

end IntegralARC.Crossing
