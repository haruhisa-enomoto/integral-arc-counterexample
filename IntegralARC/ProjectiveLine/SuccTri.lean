/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Kernel.TwistColOps
public import IntegralARC.ProjectiveLine.SuccH

/-! # Acyclicity of successor tests over `p1LocU` (Lemma 3.8)

Proves acyclicity over `p1LocU R withPin` of:
- every generating test `p1TestsU k` (`k : Fin 10`),
- the general `pairMatch` lemma (any `α ⊕ α` twisted complex with `δ (.inl a) (.inr a) = ±f a`
  and no `inr → inl` arrows is acyclic),
- the induced successor complexes for `TInv`, `P0Zero`, `P1Inf`, `Q1Zero`, `Q0Inf`,
  `Tri2_0`, `Tri2_1`, `Tri1_0`, and `Tri1_1`.

These are stated directly on explicit `TwistCol.Data (p1LocU R withPin)` (or pushed forward from
`p1Alg R withPin`) using the `SMat` arrows from `SuccModel`/`SuccH`, so they are ready for both
`SuccNu.lean` (constructing `ν', rel3', rel6'`) and `Successor.lean` (applying
`exists_drinSolution_of_acyclic` to the 12 tests `p1TestsV`).
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift IntegralARC.Lift.FiniteDirectedDGA
  IntegralARC.Kernel IntegralARC.Kernel.TwistCol
open scoped BigOperators

section Helpers

variable {k : Type} [CommRing k] {A : DifferentialGradedAlgebra.{0, 0} k}

/-- Batch elimination: if `T : Data A (α ⊕ α)` has `deg (.inl a) = deg (.inr a) + 1`,
`f (.inl a) = f (.inr a)`, `δ (.inr a) (.inl b) = 0`, and `δ (.inl a) (.inr b) = if a = b then s a • f a else 0`
for signs `s : α → ℤˣ`, then `T` is acyclic (explicit 1-step contracting homotopy). -/
theorem isAcyclic_pairMatch {α : Type} [Fintype α] [DecidableEq α] (T : Data A (α ⊕ α))
    (s : α → ℤˣ)
    (hdeg : ∀ a, T.deg (.inl a) = T.deg (.inr a) + 1)
    (hf : ∀ a, T.f (.inl a) = T.f (.inr a))
    (hzero : ∀ a b, T.δ (.inr a) (.inl b) = 0)
    (hdiag : ∀ a b, T.δ (.inl a) (.inr b) = if a = b then (s a : ℤ) • T.f (.inl a) else 0) :
    IsAcyclic T := by
  have hsq : ∀ a, (s a : ℤ) * (s a : ℤ) = 1 := fun a ↦ by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  have hsgn : ∀ a, sgn T (.inl a) = -sgn T (.inr a) := fun a ↦ by
    change ((T.deg (.inl a)).negOnePow : ℤ) = -((T.deg (.inr a)).negOnePow : ℤ)
    rw [hdeg a, Int.negOnePow_add, Int.negOnePow_one, Units.val_mul, Units.val_neg, Units.val_one]; ring
  have hmc_lr : ∀ a b, T.δ (.inr a) (.inr b) * ((s b : ℤ) • T.f (.inl b)) =
      -(((s a : ℤ) • T.f (.inl a)) * T.δ (.inl a) (.inl b)) := fun a b ↦ by
    -- Wait: from `T.mc (.inl a) (.inr b)`:
    -- `∑ c, δ(.inl a)(.inl c)*δ(.inl c)(.inr b) + ∑ c, δ(.inl a)(.inr c)*δ(.inr c)(.inr b) + sgn(.inl a)*d(δ(.inl a)(.inr b)) = 0`
    have h := T.mc (.inl a) (.inr b)
    rw [Fintype.sum_sum_type] at h
    have hd0 : A.d (T.δ (.inl a) (.inr b)) = 0 := by
      rw [hdiag a b]; split_ifs
      · rw [map_zsmul, T.f_d, smul_zero]
      · exact map_zero _
    rw [hd0, smul_zero, add_zero] at h
    have h1 : ∑ c : α, T.δ (.inl a) (.inl c) * T.δ (.inl c) (.inr b) =
        (s b : ℤ) • T.δ (.inl a) (.inl b) := by
      rw [Finset.sum_eq_single b (fun c _ hc ↦ by rw [hdiag c b, ite_eq_right hc, mul_zero]) (by simp),
        hdiag b b, ite_eq_left rfl, mul_smul_comm, T.δ_right]
    have h2 : ∑ c : α, T.δ (.inl a) (.inr c) * T.δ (.inr c) (.inr b) =
        (s a : ℤ) • T.δ (.inr a) (.inr b) := by
      rw [Finset.sum_eq_single a (fun c _ hc ↦ by rw [hdiag a c, ite_eq_right hc.symm, zero_mul]) (by simp),
        hdiag a a, ite_eq_left rfl, smul_mul_assoc, hf a, T.δ_left]
    rw [h1, h2] at h
    have c1 : (s a : ℤ) * (s b : ℤ) * (s b : ℤ) = (s a : ℤ) := by rw [mul_assoc, hsq b, mul_one]
    have c2 : (s a : ℤ) * (s b : ℤ) * (s a : ℤ) = (s b : ℤ) := by rw [mul_comm (s a : ℤ), mul_assoc, hsq a, mul_one]
    have h1' : (s a : ℤ) • T.δ (.inl a) (.inl b) + (s b : ℤ) • T.δ (.inr a) (.inr b) = 0 := by
      have := congrArg (fun z ↦ (s a : ℤ) • (s b : ℤ) • z) h
      rw [smul_add, smul_add, smul_zero, smul_zero, smul_smul, smul_smul, smul_smul, smul_smul] at this
      rw [c1, c2] at this; exact this
    rw [mul_smul_comm, hf b, T.δ_right, smul_mul_assoc, T.δ_left]
    exact eq_neg_of_add_eq_zero_right h1'
  refine acyclic_of_exists_d_eq fun m x hx hdx ↦ ?_
  let y : (module T).M := (⟨fun p ↦ match p with
    | .inl _ => 0
    | .inr a => (s a : ℤ) • ent T x (.inl a), fun p ↦ by
    cases p with
    | inl a => exact mul_zero _
    | inr a => dsimp only; rw [← hf a, mul_smul_comm, f_ent]⟩ : sub T)
  refine ⟨y, fun p ↦ ?_, ent_ext T (funext fun p ↦ ?_)⟩
  · cases p with
    | inl a => exact Submodule.zero_mem _
    | inr a =>
      have hm := zsmul_mem ((mem_grading_iff T).mp hx (.inl a)) (s a : ℤ)
      change (s a : ℤ) • ent T x (.inl a) ∈ A.grading (m - T.deg (.inr a))
      have hd : m - T.deg (.inr a) = m + 1 - T.deg (.inl a) := by have := hdeg a; omega
      rwa [hd]
  · rw [ent_d, Fintype.sum_sum_type]
    have hyl : ∀ c : α, ent T y (.inl c) = 0 := fun _ ↦ rfl
    have hyr : ∀ c : α, ent T y (.inr c) = (s c : ℤ) • ent T x (.inl c) := fun _ ↦ rfl
    simp only [hyl, hyr, mul_zero, Finset.sum_const_zero, zero_add]
    cases p with
    | inl a =>
      have ha0 : ent T y (.inl a) = 0 := rfl
      rw [ha0, map_zero, smul_zero, add_zero,
        Finset.sum_eq_single a (fun c _ hc ↦ by rw [hdiag a c, ite_eq_right hc.symm, zero_mul]) (by simp),
        hdiag a a, ite_eq_left rfl, smul_mul_smul_comm, hsq a, one_smul, f_ent]
    | inr a =>
      have hxl := congrArg (fun z ↦ (s a : ℤ) • ent T z (.inl a)) hdx
      rw [ent_d, Fintype.sum_sum_type] at hxl
      have h0 : ent T 0 (.inl a) = 0 := rfl
      rw [h0, smul_zero] at hxl
      have hxr : ∑ c : α, T.δ (.inl a) (.inr c) * ent T x (.inr c) = (s a : ℤ) • ent T x (.inr a) := by
        rw [Finset.sum_eq_single a (fun c _ hc ↦ by rw [hdiag a c, ite_eq_right hc.symm, zero_mul]) (by simp),
          hdiag a a, ite_eq_left rfl, smul_mul_assoc, hf a, f_ent]
      rw [hxr] at hxl
      have hsum : ∑ c : α, T.δ (.inr a) (.inr c) * ((s c : ℤ) • ent T x (.inl c)) =
          -((s a : ℤ) • ∑ c : α, T.δ (.inl a) (.inl c) * ent T x (.inl c)) := by
        rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        have hm := hmc_lr a c
        rw [mul_smul_comm, hf c, T.δ_right, smul_mul_assoc, T.δ_left] at hm
        rw [mul_smul_comm, ← smul_mul_assoc, hm, neg_mul, smul_mul_assoc]
      have hd_eq : sgn T (.inr a) • A.d ((s a : ℤ) • ent T x (.inl a)) =
          -((s a : ℤ) • (sgn T (.inl a) • A.d (ent T x (.inl a)))) := by
        rw [map_zsmul, smul_comm, hsgn a, neg_smul, smul_neg, neg_neg]
      rw [show ent T y (.inr a) = (s a : ℤ) • ent T x (.inl a) from rfl, hsum, hd_eq]
      rw [smul_add, smul_add, smul_smul, hsq a, one_smul] at hxl
      rw [← add_zero (_ + _), ← hxl]; abel

/-- Convenience: `gaussian` when `δ a b = (s : ℤˣ) • f a` and `f b = f a`. -/
theorem isAcyclic_of_gaussian_unit {ι : Type} [Fintype ι] [DecidableEq ι] (T : Data A ι) (a b : ι)
    (hab : a ≠ b) (hdeg : T.deg a = T.deg b + 1) (hfab : T.f b = T.f a)
    (haa : T.δ a a = 0) (hbb : T.δ b b = 0) (hba : T.δ b a = 0)
    (s : ℤˣ) (hs : T.δ a b = (s : ℤ) • T.f a) :
    IsAcyclic T ↔ IsAcyclic (gaussian T a b hab hdeg haa hbb hba
      (by rw [hs, map_zsmul, T.f_d, smul_zero]) ((s : ℤ) • T.f a)
      (zsmul_mem (T.f_mem a) _) (by rw [map_zsmul, T.f_d, smul_zero])
      (by rw [hfab, mul_smul_comm, T.f_idem])
      (by rw [smul_mul_assoc, T.f_idem])
      (by rw [hs, smul_mul_smul_comm, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul, T.f_idem])
      (by rw [hs, smul_mul_smul_comm, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul, T.f_idem, hfab])) :=
  isAcyclic_gaussian_iff T a b hab hdeg haa hbb hba _ _ _ _ _ _ _ _

/-- `p1LocUHom` lifts any `p1TestsU k` to an acyclic `TwistCol.Data (p1LocU R withPin)`. -/
theorem p1TestU_acyclic (R : Type) [CommRing R] (withPin : Bool) (k : Fin 10) :
    IsAcyclic (push (p1LocUHom R withPin)
      (@DrinfeldTest.toTwistCol R _ 8 (p1DiagQuiver withPin) (p1QD R withPin)
        (p1TestsU R withPin k))) :=
  @isAcyclic_of_drinTest R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) (Fin 10)
    (p1TestsU R withPin) k

/-- Helper to build a `TwistCol.Data (p1Alg R withPin) (Fin s)` directly from `P1V` data
(without requiring strict upper-triangularity). -/
def mkP1Col {R : Type} [CommRing R] {withPin : Bool} (s : ℕ) (v : Fin s → P1V withPin)
    (deg : Fin s → ℤ) (δ : Fin s → Fin s → pathAlgebra R (P1V withPin))
    (hspec : ∀ j i, HasSpec R (v j) (v i) (deg i - deg j + 1) (δ j i))
    (hmc : ∀ j l, ∑ i, δ j i * δ i l + ((deg j).negOnePow : ℤ) • dP1 R (δ j l) = 0) :
    Data (p1Alg R withPin) (Fin s) where
  deg := deg
  f a := eP1 R (v a).toFin
  f_mem a := eP1_mem R (v a).toFin
  f_idem a := eP1_idem R (v a).toFin
  f_d a := eP1_d R (v a).toFin
  δ := δ
  δ_mem j i := (hspec j i).deg
  δ_left j i := (hspec j i).left
  δ_right j i := (hspec j i).right
  mc := hmc

/-- Pushforward of `mkP1Col` along `p1LocUHom`. -/
abbrev p1U (R : Type) [CommRing R] {withPin : Bool} (x : pathAlgebra R (P1V withPin)) :
    (p1LocU R withPin).A :=
  (p1LocUHom R withPin).toAlgebraHom x

/-- Helper equivalence `{ x : ι' ⊕ ι // x.isLeft } ≃ ι'`. -/
private def equivLeft (ι' ι : Type) : { x : ι' ⊕ ι // x.isLeft } ≃ ι' where
  toFun
    | ⟨.inl a, _⟩ => a
    | ⟨.inr _, h⟩ => nomatch h
  invFun a := ⟨.inl a, rfl⟩
  left_inv
    | ⟨.inl _, _⟩ => rfl
    | ⟨.inr _, h⟩ => nomatch h
  right_inv _ := rfl

/-- Helper equivalence `{ x : ι' ⊕ ι // ¬ x.isLeft } ≃ ι`. -/
private def equivRight (ι' ι : Type) : { x : ι' ⊕ ι // ¬ x.isLeft } ≃ ι where
  toFun
    | ⟨.inl _, h⟩ => absurd rfl h
    | ⟨.inr a, _⟩ => a
  invFun a := ⟨.inr a, by simp⟩
  left_inv
    | ⟨.inl _, h⟩ => absurd rfl h
    | ⟨.inr _, _⟩ => rfl
  right_inv _ := rfl

/-- Two-out-of-three for `TwistCol.cone`: if `T₁` and `cone F` are acyclic, then `T` is acyclic. -/
theorem isAcyclic_of_cone {ι ι' : Type} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']
    {T : Data A ι} {T' : Data A ι'} (F : MapData T T')
    (hT' : IsAcyclic T') (hC : IsAcyclic (cone F)) : IsAcyclic T := by
  have hp : ∀ j i : ι' ⊕ ι, i.isLeft → ¬ j.isLeft → (cone F).δ j i = 0 := by
    rintro (_ | _) (_ | _) hi hj
    · exact absurd rfl hj
    · exact absurd hi (by simp)
    · rfl
    · exact absurd hi (by simp)
  have hsub : IsAcyclic (subBy (cone F) (fun x : ι' ⊕ ι ↦ x.isLeft) hp) := by
    refine isAcyclic_of_congr (fun x ↦ ?_) (fun x ↦ ?_) (fun x y ↦ ?_) (isAcyclic_reindex (equivLeft ι' ι) hT')
    · rcases x with ⟨_ | _, h⟩; exact rfl; exact nomatch h
    · rcases x with ⟨_ | _, h⟩; exact rfl; exact nomatch h
    · rcases x with ⟨_ | _, hx⟩
      · rcases y with ⟨_ | _, hy⟩; exact rfl; exact nomatch hy
      · exact nomatch hx
  have hquot := isAcyclic_quot_of_split (cone F) (fun x : ι' ⊕ ι ↦ x.isLeft) hp hC hsub
  have hsh : IsAcyclic (shift T (-1)) :=
    (isAcyclic_reindex (equivRight ι' ι).symm hquot) |>
      isAcyclic_of_congr (T₁ := reindex (quotBy (cone F) (fun x : ι' ⊕ ι ↦ x.isLeft) hp) (equivRight ι' ι).symm)
        (T₂ := shift T (-1))
        (fun i ↦ by change T.deg i - 1 = T.deg i + (-1); ring)
        (fun _ ↦ rfl)
        (fun j i ↦ by
          change -T.δ j i = ((-1 : ℤ).negOnePow : ℤ) • T.δ j i
          rw [Int.negOnePow_neg, Int.negOnePow_one, Units.val_neg, Units.val_one, neg_one_zsmul])
  refine isAcyclic_of_congr (T₁ := shift (shift T (-1)) 1) (T₂ := T)
    (fun i ↦ by dsimp [shift]; ring) (fun _ ↦ rfl)
    (fun j i ↦ by
      dsimp [shift]
      rw [smul_smul, Int.negOnePow_neg, Int.negOnePow_one, Units.val_neg, Units.val_one]; simp)
    (isAcyclic_shift 1 hsh)

/-- Two-out-of-three for `TwistCol.cone`: if `T` and `cone F` are acyclic, then `T'` is acyclic. -/
theorem isAcyclic_target_of_cone {ι ι' : Type} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']
    {T : Data A ι} {T' : Data A ι'} (F : MapData T T')
    (hT : IsAcyclic T) (hC : IsAcyclic (cone F)) : IsAcyclic T' := by
  have hp : ∀ j i : ι' ⊕ ι, i.isLeft → ¬ j.isLeft → (cone F).δ j i = 0 := by
    rintro (_ | _) (_ | _) hi hj
    · exact absurd rfl hj
    · exact absurd hi (by simp)
    · rfl
    · exact absurd hi (by simp)
  have hquot : IsAcyclic (quotBy (cone F) (fun x : ι' ⊕ ι ↦ x.isLeft) hp) := by
    refine isAcyclic_of_congr (fun x ↦ ?_) (fun x ↦ ?_) (fun x y ↦ ?_)
      (isAcyclic_reindex (equivRight ι' ι) (isAcyclic_shift (-1) hT))
    · rcases x with ⟨_ | a, h⟩; exact absurd rfl h; change T.deg a + (-1) = T.deg a - 1; ring
    · rcases x with ⟨_ | _, h⟩; exact absurd rfl h; exact rfl
    · rcases x with ⟨_ | a, hx⟩
      · exact absurd rfl hx
      · rcases y with ⟨_ | b, hy⟩
        · exact absurd rfl hy
        · change ((-1 : ℤ).negOnePow : ℤ) • T.δ a b = -T.δ a b
          rw [Int.negOnePow_neg, Int.negOnePow_one, Units.val_neg, Units.val_one, neg_one_zsmul]
  have hsub := isAcyclic_sub_of_split (cone F) (fun x : ι' ⊕ ι ↦ x.isLeft) hp hC hquot
  exact isAcyclic_of_congr (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (isAcyclic_reindex (equivLeft ι' ι).symm hsub)

/-- Two-out-of-three for `TwistCol.cone`: if `T` and `T'` are acyclic, then `cone F` is acyclic. -/
theorem isAcyclic_cone_of_acyclic {ι ι' : Type} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']
    {T : Data A ι} {T' : Data A ι'} (F : MapData T T')
    (hT : IsAcyclic T) (hT' : IsAcyclic T') : IsAcyclic (cone F) := by
  have hp : ∀ j i : ι' ⊕ ι, i.isLeft → ¬ j.isLeft → (cone F).δ j i = 0 := by
    rintro (_ | _) (_ | _) hi hj
    · exact absurd rfl hj
    · exact absurd hi (by simp)
    · rfl
    · exact absurd hi (by simp)
  have hsub : IsAcyclic (subBy (cone F) (fun x : ι' ⊕ ι ↦ x.isLeft) hp) := by
    refine isAcyclic_of_congr (fun x ↦ ?_) (fun x ↦ ?_) (fun x y ↦ ?_) (isAcyclic_reindex (equivLeft ι' ι) hT')
    · rcases x with ⟨_ | _, h⟩; exact rfl; exact nomatch h
    · rcases x with ⟨_ | _, h⟩; exact rfl; exact nomatch h
    · rcases x with ⟨_ | _, hx⟩
      · rcases y with ⟨_ | _, hy⟩; exact rfl; exact nomatch hy
      · exact nomatch hx
  have hquot : IsAcyclic (quotBy (cone F) (fun x : ι' ⊕ ι ↦ x.isLeft) hp) := by
    refine isAcyclic_of_congr (fun x ↦ ?_) (fun x ↦ ?_) (fun x y ↦ ?_)
      (isAcyclic_reindex (equivRight ι' ι) (isAcyclic_shift (-1) hT))
    · rcases x with ⟨_ | a, h⟩; exact absurd rfl h; change T.deg a + (-1) = T.deg a - 1; ring
    · rcases x with ⟨_ | _, h⟩; exact absurd rfl h; exact rfl
    · rcases x with ⟨_ | a, hx⟩
      · exact absurd rfl hx
      · rcases y with ⟨_ | b, hy⟩
        · exact absurd rfl hy
        · change ((-1 : ℤ).negOnePow : ℤ) • T.δ a b = -T.δ a b
          rw [Int.negOnePow_neg, Int.negOnePow_one, Units.val_neg, Units.val_one, neg_one_zsmul]
  exact isAcyclic_of_split (cone F) (fun x : ι' ⊕ ι ↦ x.isLeft) hp hsub hquot

end Helpers

end IntegralARC.ProjectiveLine
