/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Crossing.EvalDualQI

/-! # Contractions of finite twisted complexes and non-unital pushforward

Over an arbitrary commutative ring `R`:

- `NUHom A B`: differential graded maps `A → B` which are multiplicative but need not preserve `1`.
- `envNU φ φ'`: the non-unital map `Env.E A → Env.E B` with `pt a b ↦ pt (φ a) (φ' b)`.
- `NUHom.push`: pushforward of `TwistCol.Data` along a `NUHom`.
- `exists_contraction`: a weighted acyclic twisted complex has a matrix contraction.
- `isAcyclic_push`: hence acyclicity is preserved by every non-unital pushforward.
- `isAcyclic_of_pieces`: a twisted complex with acyclic pieces for a monotone label is acyclic.
-/

@[expose] public noncomputable section

namespace IntegralARC.Crossing

open CategoryTheory DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule
  DifferentialGraded.Bimodule MulOpposite IntegralARC.Lift IntegralARC.Kernel
  IntegralARC.Lift.FiniteDirectedDGA IntegralARC.Kernel.Env TauCeti
open scoped TensorProduct DirectSum BigOperators

variable {R : Type} [CommRing R]

/-- A differential graded map which is multiplicative but not necessarily unital. -/
structure NUHom (A B : DifferentialGradedAlgebra.{0, 0} R) where
  toLin : A.A →ₗ[R] B.A
  map_mul : ∀ x y, toLin (x * y) = toLin x * toLin y
  map_grading : ∀ (n : ℤ) (x : A.A), x ∈ A.grading n → toLin x ∈ B.grading n
  map_d : ∀ x, toLin (A.d x) = B.d (toLin x)

namespace NUHom

variable {A B C : DifferentialGradedAlgebra.{0, 0} R}

/-- A DG algebra homomorphism, as a non-unital one. -/
def ofHom (f : A.Hom B) : NUHom A B where
  toLin := f.toAlgebraHom.toLinearMap
  map_mul := f.toAlgebraHom.map_mul
  map_grading := f.map_grading
  map_d := f.map_d

/-- Composition. -/
def comp (g : NUHom B C) (f : NUHom A B) : NUHom A C where
  toLin := g.toLin.comp f.toLin
  map_mul x y := by simp only [LinearMap.comp_apply, f.map_mul, g.map_mul]
  map_grading n x hx := g.map_grading n _ (f.map_grading n x hx)
  map_d x := by simp only [LinearMap.comp_apply, f.map_d, g.map_d]

lemma comp_toLin (g : NUHom B C) (f : NUHom A B) (x : A.A) :
    (g.comp f).toLin x = g.toLin (f.toLin x) := rfl

end NUHom

section EnvNU

variable {A B C : DifferentialGradedAlgebra.{0, 0} R}

/-- The underlying linear map of `envNU`. -/
def envNULin (φ φ' : NUHom A B) : (E A).A →ₗ[R] (E B).A :=
  Env.liftE A ((Env.ptL B).compl₁₂ φ.toLin φ'.toLin)

lemma envNULin_pt (φ φ' : NUHom A B) (r s : A.A) :
    envNULin φ φ' (pt A r s) = pt B (φ.toLin r) (φ'.toLin s) := Env.liftE_pt A _ r s

/-- The non-unital map `pt a b ↦ pt (φ a) (φ' b)` of enveloping algebras. -/
def envNU (φ φ' : NUHom A B) : NUHom (E A) (E B) where
  toLin := envNULin φ φ'
  map_mul u v := by
    induction u using Env.induction_pt A generalizing v with
    | h0 => rw [zero_mul, map_zero, zero_mul]
    | hadd u₁ u₂ h₁ h₂ => rw [add_mul, map_add, map_add, add_mul, h₁, h₂]
    | hpt p₁ q₁ r₁ s₁ hr₁ hs₁ =>
    induction v using Env.induction_pt A with
    | h0 => rw [mul_zero, map_zero, mul_zero]
    | hadd v₁ v₂ h₁ h₂ => rw [mul_add, map_add, map_add, mul_add, h₁, h₂]
    | hpt p₂ q₂ r₂ s₂ hr₂ hs₂ =>
      rw [Env.pt_mul A hr₁ hs₁ hr₂ hs₂, Units.smul_def, map_zsmul, envNULin_pt, envNULin_pt,
        envNULin_pt, φ.map_mul, φ'.map_mul,
        Env.pt_mul B (φ.map_grading _ _ hr₁) (φ'.map_grading _ _ hs₁)
          (φ.map_grading _ _ hr₂) (φ'.map_grading _ _ hs₂), Units.smul_def]
  map_grading m u hu := by
    induction hu using ed_induction_pt_mem A with
    | h0 => rw [map_zero]; exact Submodule.zero_mem _
    | hadd x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | hsmul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
    | hpt p q r s hr hs hpq =>
      subst hpq
      rw [envNULin_pt]
      exact Env.pt_mem B (φ.map_grading _ _ hr) (φ'.map_grading _ _ hs)
  map_d u := by
    induction u using Env.induction_pt A with
    | h0 => simp only [map_zero]
    | hadd u₁ u₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | hpt p q r s hr _ =>
      rw [Env.pt_d A hr s, map_add, map_zsmul, envNULin_pt, envNULin_pt, envNULin_pt,
        φ.map_d, φ'.map_d, Env.pt_d B (φ.map_grading _ _ hr)]

@[simp] lemma envNU_pt (φ φ' : NUHom A B) (r s : A.A) :
    (envNU φ φ').toLin (pt A r s) = pt B (φ.toLin r) (φ'.toLin s) := envNULin_pt φ φ' r s

lemma envNU_comp (ψ ψ' : NUHom B C) (φ φ' : NUHom A B) (u : (E A).A) :
    (envNU (ψ.comp φ) (ψ'.comp φ')).toLin u = (envNU ψ ψ').toLin ((envNU φ φ').toLin u) := by
  induction u using Env.induction_pt A with
  | h0 => simp only [map_zero]
  | hadd u₁ u₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | hpt _ _ r s _ _ => simp only [envNU_pt, NUHom.comp_toLin]

lemma envNU_envMap (ψ ψ' : NUHom B C) (φ : A.Hom B) (u : (E A).A) :
    (envNU ψ ψ').toLin ((envMap φ).toAlgebraHom u) =
      (envNU (ψ.comp (.ofHom φ)) (ψ'.comp (.ofHom φ))).toLin u := by
  induction u using Env.induction_pt A with
  | h0 => simp only [map_zero]
  | hadd u₁ u₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | hpt _ _ r s _ _ => rw [envMap_pt, envNU_pt, envNU_pt]; rfl

end EnvNU

section Push

variable {A B : DifferentialGradedAlgebra.{0, 0} R} {ι ι' : Type} [Fintype ι] [DecidableEq ι]
  [Fintype ι'] [DecidableEq ι']

/-- Pushforward of a twisted complex along a non-unital DG map. -/
def NUHom.push (φ : NUHom A B) (T : TwistCol.Data A ι) : TwistCol.Data B ι where
  deg := T.deg
  f i := φ.toLin (T.f i)
  f_mem i := φ.map_grading 0 _ (T.f_mem i)
  f_idem i := by rw [← φ.map_mul, T.f_idem]
  f_d i := by rw [← φ.map_d, T.f_d, map_zero]
  δ j i := φ.toLin (T.δ j i)
  δ_mem j i := φ.map_grading _ _ (T.δ_mem j i)
  δ_left j i := by rw [← φ.map_mul, T.δ_left]
  δ_right j i := by rw [← φ.map_mul, T.δ_right]
  mc j l := by
    have h := congrArg φ.toLin (T.mc j l)
    rw [map_add, map_sum, map_zsmul, map_zero, φ.map_d] at h
    simpa only [φ.map_mul] using h

/-- A weighted acyclic twisted complex has a matrix contraction. -/
theorem exists_contraction (T : TwistCol.Data A ι) (w : ι → ℕ)
    (hw : ∀ j i, T.δ j i ≠ 0 → w j < w i) (hT : TwistCol.IsAcyclic T) :
    ∃ h : ι → ι → A.A, (∀ j i, h j i ∈ A.grading (T.deg i - 1 - T.deg j)) ∧
      (∀ j i, T.f j * h j i = h j i) ∧
      ∀ j l, ∑ i, T.δ j i * h i l + TwistCol.sgn T j • A.d (h j l) + ∑ i, h j i * T.δ i l =
        if j = l then T.f l else 0 := by
  have hzero : Homotopic (𝟙 (TwistCol.module T)) 0 := edq_homotopic_of_map_eq
    ((TwistCol.leftOrthogonal T w hw _ (TwistCol.isAcyclic_toHomotopy hT)).trans
      (TwistCol.leftOrthogonal T w hw _ (TwistCol.isAcyclic_toHomotopy hT)).symm)
  obtain ⟨s⟩ := hzero
  have hs : ∀ i, (TwistCol.module T).d (s.toLinearMap (TwistCol.gen T i)) +
      ∑ k, op (T.δ k i) • s.toLinearMap (TwistCol.gen T k) = TwistCol.gen T i := fun i ↦ by
    have h := s.homotopy_eq (TwistCol.gen T i)
    rw [TwistCol.d_gen, map_sum] at h
    simp only [map_smul] at h
    rw [← h]
    exact sub_zero _
  refine ⟨fun j i ↦ TwistCol.ent T (s.toLinearMap (TwistCol.gen T i)) j, fun j i ↦ ?_,
    fun j i ↦ TwistCol.f_ent T _ j, fun j l ↦ ?_⟩
  · exact (TwistCol.mem_grading_iff T).mp
      (s.map_grading _ _ ((TwistCol.basis T).gen_mem i)) j
  · have h := congrArg (fun z ↦ TwistCol.ent T z j) (hs l)
    simp only [TwistCol.ent_add, Pi.add_apply, TwistCol.ent_d, TwistCol.ent_sum,
      Finset.sum_apply, TwistCol.ent_smul, TwistCol.ent_gen] at h
    rw [h]
    by_cases hjl : j = l
    · subst hjl; simp
    · rw [Pi.single_eq_of_ne hjl, if_neg hjl]

/-- A matrix contraction makes every non-unital pushforward acyclic. -/
theorem isAcyclic_push (φ : NUHom A B) (T : TwistCol.Data A ι) (w : ι → ℕ)
    (hw : ∀ j i, T.δ j i ≠ 0 → w j < w i) (hT : TwistCol.IsAcyclic T) :
    TwistCol.IsAcyclic (φ.push T) := by
  obtain ⟨h, hmem, hcut, hh⟩ := exists_contraction T w hw hT
  refine acyclic_of_exists_d_eq fun m x hx hdx ↦ ?_
  let y : (TwistCol.module (φ.push T)).M :=
    (⟨fun j ↦ ∑ i, φ.toLin (h j i) * TwistCol.ent _ x i, fun j ↦ by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        change φ.toLin (T.f j) * _ = _
        rw [← mul_assoc, ← φ.map_mul, hcut]⟩ : TwistCol.sub (φ.push T))
  have hye : ∀ j, TwistCol.ent _ y j = ∑ i, φ.toLin (h j i) * TwistCol.ent _ x i := fun _ ↦ rfl
  refine ⟨y, (TwistCol.mem_grading_iff _).mpr fun j ↦ ?_, TwistCol.ent_ext _ (funext fun j ↦ ?_)⟩
  · rw [hye]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    have := SetLike.mul_mem_graded (φ.map_grading _ _ (hmem j i)) ((TwistCol.mem_grading_iff _).mp hx i)
    convert this using 2
    change m - T.deg j = T.deg i - 1 - T.deg j + (m + 1 - T.deg i)
    ring
  · have hdxi : ∀ i, TwistCol.sgn T i • B.d (TwistCol.ent _ x i) =
        -∑ k, φ.toLin (T.δ i k) * TwistCol.ent _ x k := fun i ↦ by
      have h0 := congrArg (fun z ↦ TwistCol.ent _ z i) hdx
      simp only [TwistCol.ent_d] at h0
      exact eq_neg_of_add_eq_zero_right h0
    have hd : ∀ i, TwistCol.sgn T j • B.d (φ.toLin (h j i) * TwistCol.ent _ x i) =
        φ.toLin (TwistCol.sgn T j • A.d (h j i)) * TwistCol.ent _ x i +
          ∑ k, φ.toLin (h j i * T.δ i k) * TwistCol.ent _ x k := fun i ↦ by
      rw [DGA.leibniz_left B (φ.map_grading _ _ (hmem j i)), smul_add, ← φ.map_d, map_zsmul,
        smul_mul_assoc, smul_smul]
      congr 1
      have hs : TwistCol.sgn T j * ((T.deg i - 1 - T.deg j).negOnePow : ℤ) = -TwistCol.sgn T i := by
        rw [TwistCol.sgn, TwistCol.sgn, ede_negOnePow_mul,
          show T.deg j + (T.deg i - 1 - T.deg j) = T.deg i - 1 by ring, Int.negOnePow_sub]
        simp
      rw [hs, neg_smul, ← mul_smul_comm, hdxi, mul_neg, neg_neg, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [φ.map_mul, mul_assoc]
    rw [TwistCol.ent_d]
    change ∑ i, φ.toLin (T.δ j i) * TwistCol.ent _ y i + TwistCol.sgn T j • B.d (TwistCol.ent _ y j) = _
    simp only [hye, map_sum, Finset.smul_sum, hd, Finset.sum_add_distrib, Finset.mul_sum, ← mul_assoc,
      ← φ.map_mul]
    rw [Finset.sum_comm, Finset.sum_comm (f := fun i k ↦ φ.toLin (h j i * T.δ i k) * TwistCol.ent _ x k),
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hfin : ∀ l, (∑ i, φ.toLin (T.δ j i * h i l) * TwistCol.ent (φ.push T) x l +
        φ.toLin (TwistCol.sgn T j • A.d (h j l)) * TwistCol.ent _ x l) +
        ∑ i, φ.toLin (h j i * T.δ i l) * TwistCol.ent _ x l =
        if j = l then TwistCol.ent _ x l else 0 := fun l ↦ by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← map_sum, ← map_sum, ← add_mul, ← add_mul, ← map_add,
        ← map_add, hh]
      split_ifs with hjl
      · exact TwistCol.f_ent (φ.push T) x l
      · rw [map_zero, zero_mul]
    simp only [← add_assoc]
    rw [Finset.sum_congr rfl fun l _ ↦ hfin l]
    simp

/-- The piece of a twisted complex on one value of a monotone label. -/
def pieceData (T : TwistCol.Data A ι) (r : ι → ℕ) (hr : ∀ j i, T.δ j i ≠ 0 → r j ≤ r i) (c : ℕ) :
    TwistCol.Data A { i : ι // r i = c } where
  deg i := T.deg i.1
  f i := T.f i.1
  f_mem i := T.f_mem i.1
  f_idem i := T.f_idem i.1
  f_d i := T.f_d i.1
  δ j i := T.δ j.1 i.1
  δ_mem j i := T.δ_mem j.1 i.1
  δ_left j i := T.δ_left j.1 i.1
  δ_right j i := T.δ_right j.1 i.1
  mc j l := by
    rw [← TwistCol.sum_subtype_of_zero (fun i ↦ r i = c) (fun i ↦ T.δ j.1 i * T.δ i l.1) fun i hi ↦ by
      by_contra hne
      have h1 := hr _ _ (left_ne_zero_of_mul hne)
      have h2 := hr _ _ (right_ne_zero_of_mul hne)
      rw [j.2] at h1; rw [l.2] at h2
      exact hi (le_antisymm h2 h1)]
    exact T.mc j.1 l.1

/-- A twisted complex all of whose pieces are acyclic is acyclic. -/
theorem isAcyclic_of_pieces (T : TwistCol.Data A ι) (r : ι → ℕ)
    (hr : ∀ j i, T.δ j i ≠ 0 → r j ≤ r i)
    (hp : ∀ c, TwistCol.IsAcyclic (pieceData T r hr c)) : TwistCol.IsAcyclic T := by
  have key : ∀ (n : ℕ) (m : ℤ) (x : (TwistCol.module T).M), x ∈ (TwistCol.module T).grading (m + 1) →
      (TwistCol.module T).d x = 0 → (∀ i, n ≤ r i → TwistCol.ent T x i = 0) →
      ∃ y ∈ (TwistCol.module T).grading m, (TwistCol.module T).d y = x := by
    intro n
    induction n with
    | zero =>
      intro m x _ _ h0
      exact ⟨0, Submodule.zero_mem _, by
        rw [map_zero]; exact (TwistCol.ent_ext T (funext fun i ↦ h0 i (Nat.zero_le _))).symm⟩
    | succ n ih =>
      intro m x hx hdx h0
      let P := pieceData T r hr n
      let xn : (TwistCol.module P).M :=
        (⟨fun i ↦ TwistCol.ent T x i.1, fun i ↦ TwistCol.f_ent T x i.1⟩ : TwistCol.sub P)
      have hxn : xn ∈ (TwistCol.module P).grading (m + 1) := fun i ↦ hx i.1
      have hdxn : (TwistCol.module P).d xn = 0 := TwistCol.ent_ext P (funext fun j ↦ by
        have h := congrArg (fun z ↦ TwistCol.ent T z j.1) hdx
        simp only [TwistCol.ent_d] at h
        rw [TwistCol.ent_d]
        refine Eq.trans (congrArg (· + _) ?_) h
        refine (TwistCol.sum_subtype_of_zero (fun i ↦ r i = n)
          (fun i ↦ T.δ j.1 i * TwistCol.ent T x i) fun i hi ↦ ?_).symm
        by_cases hin : n + 1 ≤ r i
        · rw [h0 i hin, mul_zero]
        · by_contra hne
          have h1 := hr _ _ (left_ne_zero_of_mul hne)
          rw [j.2] at h1
          exact hi (by omega))
      obtain ⟨yn, hyn, hdyn⟩ := exists_d_eq_of_acyclic (hp n) m xn hxn hdxn
      let y : (TwistCol.module T).M :=
        (⟨fun i ↦ if h : r i = n then TwistCol.ent P yn ⟨i, h⟩ else 0, fun i ↦ by
          dsimp only
          split_ifs with h
          · exact TwistCol.f_ent P yn ⟨i, h⟩
          · exact mul_zero _⟩ : TwistCol.sub T)
      have hye : ∀ i, TwistCol.ent T y i = if h : r i = n then TwistCol.ent P yn ⟨i, h⟩ else 0 :=
        fun _ ↦ rfl
      have hy : y ∈ (TwistCol.module T).grading m := (TwistCol.mem_grading_iff T).mpr fun i ↦ by
        rw [hye]; split_ifs with h
        · exact hyn ⟨i, h⟩
        · exact Submodule.zero_mem _
      have hsum : ∀ j, ∑ i, T.δ j i * TwistCol.ent T y i =
          ∑ i : { i // r i = n }, T.δ j i.1 * TwistCol.ent P yn i := fun j ↦ by
        rw [TwistCol.sum_subtype_of_zero (fun i ↦ r i = n) _ fun i hi ↦ by
          rw [hye, dif_neg hi, mul_zero]]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hye, dif_pos i.2]
      obtain ⟨z, hz, hdz⟩ := ih m (x - (TwistCol.module T).d y)
        (sub_mem hx ((TwistCol.module T).d_mem _ _ hy))
        (by rw [map_sub, hdx, show (TwistCol.module T).d ((TwistCol.module T).d y) = 0 from
          LinearMap.congr_fun (TwistCol.module T).d_comp_d y, sub_zero])
        (fun j hj ↦ by
          have he : TwistCol.ent T (x - (TwistCol.module T).d y) j =
              TwistCol.ent T x j - TwistCol.ent T ((TwistCol.module T).d y) j := rfl
          rw [he, TwistCol.ent_d, hsum, hye]
          by_cases hjn : r j = n
          · have h := congrArg (fun z ↦ TwistCol.ent P z ⟨j, hjn⟩) hdyn
            rw [dif_pos hjn]
            exact sub_eq_zero.mpr (((TwistCol.ent_d P yn ⟨j, hjn⟩).symm.trans h).symm)
          · have hlt : n + 1 ≤ r j := by omega
            rw [h0 j hlt, dif_neg hjn, map_zero, smul_zero, add_zero, zero_sub, neg_eq_zero]
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            by_contra hne
            have h1 := hr _ _ (left_ne_zero_of_mul hne)
            rw [i.2] at h1; omega)
      exact ⟨z + y, add_mem hz hy, by rw [map_add, hdz, sub_add_cancel]⟩
  refine acyclic_of_exists_d_eq fun m x hx hdx ↦
    key (Finset.univ.sup r + 1) m x hx hdx fun i hi ↦ ?_
  have := Finset.le_sup (f := r) (Finset.mem_univ i)
  omega

end Push

end IntegralARC.Crossing
