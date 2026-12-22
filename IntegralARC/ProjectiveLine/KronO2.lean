/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Kernel.TwistColOps

/-! # Unimodular `TwistCol` complexes and `RHom_K(𝒪(d), 𝒪(2))`

Provides:
- `intMatCol` / `isAcyclic_of_intMatInv`: any 2-layer `TwistCol.Data` over a DGA `A` given by an
  invertible integer matrix `M : Fin m → Fin m → ℤ` scaled by a closed degree-0 idempotent `e` is
  acyclic.
- `kronO2E3Mat` (`12 × 12`) and `isAcyclic_kronO2E3`: `RHom_K(E(3), E(2)) = 0` (used to lift `ν'`
  uniquely along `h' : P' → R'`).
- `kronO2E2InfMat` (`9 × 9`) and `isAcyclic_kronO2E2Inf`: `RHom_K(E(2), E(2))` with evaluation at
  `∞` (`(v = 2, j = 2)`) is acyclic (used to prove `ν' j = X ν` in `SuccNu.lean`).
- `KronTwist`: a pair of `TwistCol.Data` `(T₀, T₁)` with `MapData` `x, y : T₁ → T₀` and the
  associated `kronO2Data` (`4` copies of `T₀` and `3` copies of `T₁`), plus acyclicity when `T₀`
  and `T₁` are acyclic.
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift IntegralARC.Lift.FiniteDirectedDGA
  IntegralARC.Kernel IntegralARC.Kernel.TwistCol
open scoped BigOperators

section IntMat

variable {k : Type} [CommRing k] {A : DifferentialGradedAlgebra.{0, 0} k}

/-- Two-layer twisted complex `Fin m ⊕ Fin m` at a single closed degree-0 idempotent `e`, with
differential `δ (.inl i) (.inr j) = M i j • e`. -/
def intMatCol {m : ℕ} (e : A.A) (he_mem : e ∈ A.grading 0) (he_idem : e * e = e) (hde : A.d e = 0)
    (d : ℤ) (M : Fin m → Fin m → ℤ) : Data A (Fin m ⊕ Fin m) where
  deg
    | .inl _ => d
    | .inr _ => d - 1
  f _ := e
  f_mem _ := he_mem
  f_idem _ := he_idem
  f_d _ := hde
  δ
    | .inl i, .inr j => M i j • e
    | _, _ => 0
  δ_mem j i := by
    rcases j with j | j <;> rcases i with i | i
    · exact Submodule.zero_mem _
    · have hm := zsmul_mem he_mem (M j i)
      have hd : d - 1 - d + 1 = 0 := by ring
      rwa [hd]
    · exact Submodule.zero_mem _
    · exact Submodule.zero_mem _
  δ_left j i := by
    rcases j with j | j <;> rcases i with i | i <;>
      first | exact mul_zero _ | (dsimp only; rw [mul_smul_comm, he_idem])
  δ_right j i := by
    rcases j with j | j <;> rcases i with i | i <;>
      first | exact zero_mul _ | (dsimp only; rw [smul_mul_assoc, he_idem])
  mc j l := by
    rw [Fintype.sum_sum_type]
    rcases j with j | j <;> rcases l with l | l
    · simp
    · dsimp only; simp only [mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
      rw [map_zsmul A.d, hde, smul_zero, smul_zero]
    · simp
    · simp

/-- Any `intMatCol` whose integer matrix `M` has a two-sided integer inverse `Minv` is acyclic. -/
theorem isAcyclic_of_intMatInv {m : ℕ} (e : A.A) (he_mem : e ∈ A.grading 0) (he_idem : e * e = e)
    (hde : A.d e = 0) (d : ℤ) (M Minv : Fin m → Fin m → ℤ)
    (hLR : ∀ i l, ∑ j : Fin m, M i j * Minv j l = if i = l then 1 else 0)
    (hRL : ∀ i l, ∑ j : Fin m, Minv i j * M j l = if i = l then 1 else 0) :
    IsAcyclic (intMatCol e he_mem he_idem hde d M) := by
  let T := intMatCol e he_mem he_idem hde d M
  have hsgn_eq : ∀ i j : Fin m, sgn T (.inr i) = -sgn T (.inl j) := fun i j ↦ by
    change ((d - 1).negOnePow : ℤ) = -(d.negOnePow : ℤ)
    rw [Int.negOnePow_sub, Int.negOnePow_one, Units.val_mul, Units.val_neg, Units.val_one]; ring
  refine acyclic_of_exists_d_eq fun n x hx hdx ↦ ?_
  let y : (module T).M := (⟨fun p ↦ match p with
    | .inl _ => 0
    | .inr j => ∑ l : Fin m, Minv j l • ent T x (.inl l), fun p ↦ by
    cases p with
    | inl _ => exact mul_zero _
    | inr j =>
      dsimp only
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ by rw [mul_smul_comm]; exact congrArg _ (f_ent T x (.inl l))⟩ : sub T)
  refine ⟨y, fun p ↦ ?_, ent_ext T (funext fun p ↦ ?_)⟩
  · cases p with
    | inl _ => exact Submodule.zero_mem _
    | inr j =>
      change ∑ l : Fin m, Minv j l • ent T x (.inl l) ∈ A.grading (n - (d - 1))
      refine Submodule.sum_mem _ fun l _ ↦ ?_
      have hm := zsmul_mem ((mem_grading_iff T).mp hx (.inl l)) (Minv j l)
      rwa [show n - (d - 1) = n + 1 - d by ring]
  · rw [ent_d, Fintype.sum_sum_type]
    have hyl : ∀ c : Fin m, ent T y (.inl c) = 0 := fun _ ↦ rfl
    have hyr : ∀ c : Fin m, ent T y (.inr c) = ∑ l : Fin m, Minv c l • ent T x (.inl l) := fun _ ↦ rfl
    simp only [hyl, hyr, mul_zero, Finset.sum_const_zero, zero_add]
    cases p with
    | inl i =>
      have ha0 : ent T y (.inl i) = 0 := rfl
      rw [ha0, map_zero, smul_zero, add_zero]
      have hterm : ∀ j : Fin m, T.δ (.inl i) (.inr j) * ∑ l : Fin m, Minv j l • ent T x (.inl l) =
          ∑ l : Fin m, (M i j * Minv j l) • ent T x (.inl l) := fun j ↦ by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ by
          change (M i j • e) * (Minv j l • ent T x (.inl l)) = _
          rw [smul_mul_smul_comm]; exact congrArg _ (f_ent T x (.inl l))
      simp only [hterm]
      rw [Finset.sum_comm]
      have hinner : ∀ l : Fin m, ∑ j : Fin m, (M i j * Minv j l) • ent T x (.inl l) =
          (if i = l then (1 : ℤ) else 0) • ent T x (.inl l) := fun l ↦ by
        rw [← Finset.sum_smul, hLR i l]
      simp only [hinner]
      rw [Finset.sum_eq_single i (fun l _ hl ↦ by simp only [hl.symm, ↓reduceIte, zero_smul]) (by simp),
        ite_eq_left rfl, one_smul]
    | inr i =>
      have hzero_r : ∀ c : Fin m, T.δ (.inr i) (.inr c) = 0 := fun _ ↦ rfl
      simp only [hzero_r, zero_mul, Finset.sum_const_zero, zero_add]
      rw [show ent T y (.inr i) = ∑ l : Fin m, Minv i l • ent T x (.inl l) from rfl,
        map_sum, Finset.smul_sum]
      have hdx_l : ∀ l : Fin m, sgn T (.inl l) • A.d (ent T x (.inl l)) =
          -∑ j : Fin m, M l j • ent T x (.inr j) := fun l ↦ by
        have hl := congrArg (fun z ↦ ent T z (.inl l)) hdx
        rw [ent_d, Fintype.sum_sum_type] at hl
        have h0 : ent T 0 (.inl l) = 0 := rfl
        have hzl : ∀ c : Fin m, T.δ (.inl l) (.inl c) = 0 := fun _ ↦ rfl
        have htr : ∀ j : Fin m, T.δ (.inl l) (.inr j) * ent T x (.inr j) = M l j • ent T x (.inr j) :=
          fun j ↦ by change (M l j • e) * ent T x (.inr j) = _; rw [smul_mul_assoc]; exact congrArg _ (f_ent T x (.inr j))
        simp only [h0, hzl, htr, zero_mul, Finset.sum_const_zero, zero_add] at hl
        exact eq_neg_of_add_eq_zero_right hl
      have hterm : ∀ l : Fin m, sgn T (.inr i) • A.d (Minv i l • ent T x (.inl l)) =
          ∑ j : Fin m, (Minv i l * M l j) • ent T x (.inr j) := fun l ↦ by
        rw [map_zsmul, smul_comm, hsgn_eq i l, neg_smul, hdx_l l, neg_neg, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul]
      simp only [hterm]
      rw [Finset.sum_comm]
      have hinner : ∀ j : Fin m, ∑ l : Fin m, (Minv i l * M l j) • ent T x (.inr j) =
          (if i = j then (1 : ℤ) else 0) • ent T x (.inr j) := fun j ↦ by
        rw [← Finset.sum_smul, hRL i j]
      simp only [hinner]
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp only [hj.symm, ↓reduceIte, zero_smul]) (by simp),
        ite_eq_left rfl, one_smul]

/-- The `12 × 12` integer matrix of `RHom_K(E(3), E(2))` (`row = 3*r + i`, `col = 4*v + j`). -/
def kronO2E3Mat (row col : Fin 12) : ℤ :=
  let r := row.1 / 3; let i := row.1 % 3
  let v := col.1 / 4; let j := col.1 % 4
  (if r = 0 ∧ v = 0 ∧ j = i + 1 then 1 else 0) +
  (if r = 1 ∧ v = 0 ∧ j = i then 1 else 0) +
  (if r = 1 ∧ v = 1 ∧ j = i + 1 then -1 else 0) +
  (if r = 2 ∧ v = 1 ∧ j = i then 1 else 0) +
  (if r = 2 ∧ v = 2 ∧ j = i + 1 then -1 else 0) +
  (if r = 3 ∧ v = 2 ∧ j = i then 1 else 0)

/-- Explicit integer inverse of `kronO2E3Mat`. -/
def kronO2E3Inv (row col : Fin 12) : ℤ :=
  match row.1, col.1 with
  | 0, 3 | 0, 7 | 0, 11 => 1
  | 1, 0 => 1
  | 2, 1 => 1
  | 3, 2 => 1
  | 4, 6 | 4, 10 => 1
  | 5, 7 | 5, 11 => 1
  | 6, 0 => 1 | 6, 4 => -1
  | 7, 1 => 1 | 7, 5 => -1
  | 8, 9 => 1
  | 9, 10 => 1
  | 10, 11 => 1
  | 11, 0 => 1 | 11, 4 => -1 | 11, 8 => -1
  | _, _ => 0

theorem kronO2E3Mat_mul_inv (i l : Fin 12) :
    ∑ j : Fin 12, kronO2E3Mat i j * kronO2E3Inv j l = if i = l then 1 else 0 := by
  revert i l; decide

theorem kronO2E3Inv_mul_mat (i l : Fin 12) :
    ∑ j : Fin 12, kronO2E3Inv i j * kronO2E3Mat j l = if i = l then 1 else 0 := by
  revert i l; decide

/-- `RHom_K(E(3), E(2))` is acyclic over any DGA `A`. -/
theorem isAcyclic_kronO2E3 (e : A.A) (he_mem : e ∈ A.grading 0) (he_idem : e * e = e)
    (hde : A.d e = 0) (d : ℤ) :
    IsAcyclic (intMatCol e he_mem he_idem hde d kronO2E3Mat) :=
  isAcyclic_of_intMatInv e he_mem he_idem hde d kronO2E3Mat kronO2E3Inv
    kronO2E3Mat_mul_inv kronO2E3Inv_mul_mat

/-- The `9 × 9` integer matrix of `RHom_K(E(2), E(2))` augmented with evaluation at `∞` (`(2, 2)`). -/
def kronO2E2InfMat (row col : Fin 9) : ℤ :=
  if row.1 = 8 then (if col.1 = 8 then 1 else 0)
  else
    let r := row.1 / 2; let i := row.1 % 2
    let v := col.1 / 3; let j := col.1 % 3
    (if r = 0 ∧ v = 0 ∧ j = i + 1 then 1 else 0) +
    (if r = 1 ∧ v = 0 ∧ j = i then 1 else 0) +
    (if r = 1 ∧ v = 1 ∧ j = i + 1 then -1 else 0) +
    (if r = 2 ∧ v = 1 ∧ j = i then 1 else 0) +
    (if r = 2 ∧ v = 2 ∧ j = i + 1 then -1 else 0) +
    (if r = 3 ∧ v = 2 ∧ j = i then 1 else 0)

/-- Explicit integer inverse of `kronO2E2InfMat`. -/
def kronO2E2InfInv (row col : Fin 9) : ℤ :=
  match row.1, col.1 with
  | 0, 2 | 0, 5 | 0, 8 => 1
  | 1, 0 => 1
  | 2, 1 => 1
  | 3, 4 | 3, 7 => 1
  | 4, 5 | 4, 8 => 1
  | 5, 0 => 1 | 5, 3 => -1
  | 6, 6 => 1
  | 7, 7 => 1
  | 8, 8 => 1
  | _, _ => 0

theorem kronO2E2InfMat_mul_inv (i l : Fin 9) :
    ∑ j : Fin 9, kronO2E2InfMat i j * kronO2E2InfInv j l = if i = l then 1 else 0 := by
  revert i l; decide

theorem kronO2E2InfInv_mul_mat (i l : Fin 9) :
    ∑ j : Fin 9, kronO2E2InfInv i j * kronO2E2InfMat j l = if i = l then 1 else 0 := by
  revert i l; decide

/-- `RHom_K(E(2), E(2))` augmented with evaluation at `∞` is acyclic over any DGA `A`. -/
theorem isAcyclic_kronO2E2Inf (e : A.A) (he_mem : e ∈ A.grading 0) (he_idem : e * e = e)
    (hde : A.d e = 0) (d : ℤ) :
    IsAcyclic (intMatCol e he_mem he_idem hde d kronO2E2InfMat) :=
  isAcyclic_of_intMatInv e he_mem he_idem hde d kronO2E2InfMat kronO2E2InfInv
    kronO2E2InfMat_mul_inv kronO2E2InfInv_mul_mat

/-- A `Fin n`-indexed finite direct sum (block-diagonal) of acyclic `TwistCol.Data` is acyclic. -/
def sigmaCol {α : Type} [Fintype α] [DecidableEq α] {ι : α → Type}
    [∀ a, Fintype (ι a)] [∀ a, DecidableEq (ι a)] (T : ∀ a, Data A (ι a)) :
    Data A (Σ a, ι a) where
  deg p := (T p.1).deg p.2
  f p := (T p.1).f p.2
  f_mem p := (T p.1).f_mem p.2
  f_idem p := (T p.1).f_idem p.2
  f_d p := (T p.1).f_d p.2
  δ p q := if h : p.1 = q.1 then (T p.1).δ p.2 (h ▸ q.2) else 0
  δ_mem p q := by
    split_ifs with h
    · rcases p with ⟨a, j⟩; rcases q with ⟨b, i⟩; dsimp only at h ⊢; subst h; exact (T a).δ_mem j i
    · exact Submodule.zero_mem _
  δ_left p q := by
    split_ifs with h
    · rcases p with ⟨a, j⟩; rcases q with ⟨b, i⟩; dsimp only at h ⊢; subst h; exact (T a).δ_left j i
    · exact mul_zero _
  δ_right p q := by
    split_ifs with h
    · rcases p with ⟨a, j⟩; rcases q with ⟨b, i⟩; dsimp only at h ⊢; subst h; exact (T a).δ_right j i
    · exact zero_mul _
  mc p q := by
    rcases p with ⟨a, j⟩; rcases q with ⟨b, l⟩; dsimp only
    rw [Fintype.sum_sigma]
    by_cases hab : a = b
    · subst hab
      rw [dite_eq_left rfl,
        Finset.sum_eq_single a (fun c _ hc ↦ Finset.sum_eq_zero fun i _ ↦ by
          rw [dite_eq_right hc.symm, zero_mul]) (by simp)]
      simp only [dite_eq_left rfl]
      exact (T a).mc j l
    · rw [dite_eq_right hab, map_zero, smul_zero, add_zero]
      refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hac : a = c
      · subst hac; rw [dite_eq_right hab, mul_zero]
      · rw [dite_eq_right hac, zero_mul]

theorem isAcyclic_sigmaCol {α : Type} [Fintype α] [DecidableEq α] {ι : α → Type}
    [∀ a, Fintype (ι a)] [∀ a, DecidableEq (ι a)] {T : ∀ a, Data A (ι a)}
    (hT : ∀ a, IsAcyclic (T a)) : IsAcyclic (sigmaCol T) := by
  refine acyclic_of_exists_d_eq fun m x hx hdx ↦ ?_
  have hpart : ∀ a, ∃ ya ∈ (module (T a)).grading m, (module (T a)).d ya =
      (⟨fun i ↦ ent (sigmaCol T) x ⟨a, i⟩, fun i ↦ f_ent (sigmaCol T) x ⟨a, i⟩⟩ : sub (T a)) := by
    intro a
    let xa : (module (T a)).M := (⟨fun i ↦ ent (sigmaCol T) x ⟨a, i⟩, fun i ↦ f_ent (sigmaCol T) x ⟨a, i⟩⟩ : sub (T a))
    refine DifferentialGradedModule.exists_d_eq_of_acyclic (hT a) m xa (fun i ↦ hx ⟨a, i⟩) (ent_ext (T a) (funext fun j ↦ ?_))
    rw [ent_d]
    have h := congrArg (fun z ↦ ent (sigmaCol T) z ⟨a, j⟩) hdx
    rw [ent_d, Fintype.sum_sigma] at h
    have hsum : ∑ c : α, ∑ i : ι c, (sigmaCol T).δ ⟨a, j⟩ ⟨c, i⟩ * ent (sigmaCol T) x ⟨c, i⟩ =
        ∑ i : ι a, (T a).δ j i * ent (sigmaCol T) x ⟨a, i⟩ := by
      rw [Finset.sum_eq_single a (fun c _ hc ↦ Finset.sum_eq_zero fun i _ ↦ by
        change (if h : a = c then _ else 0) * _ = 0; rw [dite_eq_right hc.symm, zero_mul]) (by simp)]
      refine Finset.sum_congr rfl fun i _ ↦ by
        change (if h : a = a then _ else 0) * _ = _; rw [dite_eq_left rfl]
    rw [hsum] at h; exact h
  choose y hy hdy using hpart
  let Y : (module (sigmaCol T)).M := (⟨fun p ↦ ent (T p.1) (y p.1) p.2, fun p ↦ f_ent (T p.1) (y p.1) p.2⟩ : sub _)
  refine ⟨Y, fun p ↦ hy p.1 p.2, ent_ext _ (funext fun p ↦ ?_)⟩
  rcases p with ⟨a, j⟩
  rw [ent_d, Fintype.sum_sigma]
  have hsum : ∑ c : α, ∑ i : ι c, (sigmaCol T).δ ⟨a, j⟩ ⟨c, i⟩ * ent (sigmaCol T) Y ⟨c, i⟩ =
      ∑ i : ι a, (T a).δ j i * ent (T a) (y a) i := by
    rw [Finset.sum_eq_single a (fun c _ hc ↦ Finset.sum_eq_zero fun i _ ↦ by
      change (if h : a = c then _ else 0) * _ = 0; rw [dite_eq_right hc.symm, zero_mul]) (by simp)]
    refine Finset.sum_congr rfl fun i _ ↦ by
      change (if h : a = a then (T a).δ j (h ▸ i) else 0) * _ = _; simp; rfl
  rw [hsum]
  have h := congrArg (fun z ↦ ent (T a) z j) (hdy a)
  rw [ent_d] at h; exact h

/-- Two-column Kronecker representation `T₁ ⇉ T₀` over a DGA `A`, given by `MapData x y : T₁ → T₀`. -/
structure KronTwist (A : DifferentialGradedAlgebra.{0, 0} k) (ι₀ ι₁ : Type)
    [Fintype ι₀] [Fintype ι₁] [DecidableEq ι₀] [DecidableEq ι₁] where
  T₀ : Data A ι₀
  T₁ : Data A ι₁
  x : MapData T₁ T₀
  y : MapData T₁ T₀

/-- `RHom_K(M, 𝒪(2))` as a `TwistCol.Data` on `(Fin 4 × ι₀) ⊕ (Fin 3 × ι₁)`. -/
def KronTwist.o2Data {ι₀ ι₁ : Type} [Fintype ι₀] [Fintype ι₁] [DecidableEq ι₀] [DecidableEq ι₁]
    (M : KronTwist A ι₀ ι₁) : Data A ((Fin 4 × ι₀) ⊕ (Fin 3 × ι₁)) :=
  cone {
    φ := fun ⟨r, j⟩ ⟨v, i⟩ ↦
      (match r.1, v.1 with
        | 0, 0 => M.y.φ j i
        | 1, 0 => M.x.φ j i
        | 1, 1 => -(M.y.φ j i)
        | 2, 1 => M.x.φ j i
        | 2, 2 => -(M.y.φ j i)
        | 3, 2 => M.x.φ j i
        | _, _ => 0)
    mem := fun ⟨r, j⟩ ⟨v, i⟩ ↦ by
      fin_cases r <;> fin_cases v <;>
        first | exact Submodule.zero_mem _ | exact M.x.mem j i | exact M.y.mem j i
              | exact Submodule.neg_mem _ (M.y.mem j i)
    left := fun ⟨r, j⟩ ⟨v, i⟩ ↦ by
      fin_cases r <;> fin_cases v <;>
        first | exact mul_zero _ | exact M.x.left j i | exact M.y.left j i
              | (change M.T₀.f j * -(M.y.φ j i) = -(M.y.φ j i); rw [mul_neg, M.y.left j i])
    right := fun ⟨r, j⟩ ⟨v, i⟩ ↦ by
      fin_cases r <;> fin_cases v <;>
        first | exact zero_mul _ | exact M.x.right j i | exact M.y.right j i
              | (change -(M.y.φ j i) * M.T₁.f i = -(M.y.φ j i); rw [neg_mul, M.y.right j i])
    chain := fun ⟨r, j⟩ ⟨v, l⟩ ↦ by
      have hL : ∀ (f : Fin 4 × ι₀ → A.A),
          ∑ p : Fin 4 × ι₀, (reindex (sigmaCol (fun _ : Fin 4 ↦ M.T₀)) (Equiv.sigmaEquivProd (Fin 4) ι₀).symm).δ ⟨r, j⟩ p * f p =
          ∑ i : ι₀, M.T₀.δ j i * f ⟨r, i⟩ := fun f ↦ by
        rw [Fintype.sum_prod_type, Finset.sum_eq_single r (fun c _ hc ↦ Finset.sum_eq_zero fun i _ ↦ by
          change (if h : r = c then _ else 0) * _ = 0; rw [dite_eq_right hc.symm, zero_mul]) (by simp)]
        refine Finset.sum_congr rfl fun i _ ↦ by
          change (if h : r = r then M.T₀.δ j i else 0) * _ = _; simp
      have hR : ∀ (g : Fin 3 × ι₁ → A.A),
          ∑ p : Fin 3 × ι₁, g p * (reindex (sigmaCol (fun _ : Fin 3 ↦ M.T₁)) (Equiv.sigmaEquivProd (Fin 3) ι₁).symm).δ p ⟨v, l⟩ =
          ∑ i : ι₁, g ⟨v, i⟩ * M.T₁.δ i l := fun g ↦ by
        rw [Fintype.sum_prod_type, Finset.sum_eq_single v (fun c _ hc ↦ Finset.sum_eq_zero fun i _ ↦ by
          change _ * (if h : c = v then _ else 0) = 0; rw [dite_eq_right hc, mul_zero]) (by simp)]
        refine Finset.sum_congr rfl fun i _ ↦ by
          change _ * (if h : v = v then M.T₁.δ i l else 0) = _; simp
      rw [hL, hR]
      fin_cases r <;> fin_cases v
      all_goals dsimp only
      · exact M.y.chain j l
      · simp
      · simp
      · exact M.x.chain j l
      · simp only [mul_neg, neg_mul, map_neg, smul_neg, Finset.sum_neg_distrib, ← neg_add]
        exact congrArg Neg.neg (M.y.chain j l)
      · simp
      · simp
      · exact M.x.chain j l
      · simp only [mul_neg, neg_mul, map_neg, smul_neg, Finset.sum_neg_distrib, ← neg_add]
        exact congrArg Neg.neg (M.y.chain j l)
      · simp
      · simp
      · exact M.x.chain j l
  } (T := reindex (sigmaCol (fun _ : Fin 3 ↦ M.T₁)) (Equiv.sigmaEquivProd (Fin 3) ι₁).symm)
    (T' := reindex (sigmaCol (fun _ : Fin 4 ↦ M.T₀)) (Equiv.sigmaEquivProd (Fin 4) ι₀).symm)

theorem KronTwist.o2Data_isAcyclic {ι₀ ι₁ : Type} [Fintype ι₀] [Fintype ι₁]
    [DecidableEq ι₀] [DecidableEq ι₁] {M : KronTwist A ι₀ ι₁}
    (h0 : IsAcyclic M.T₀) (h1 : IsAcyclic M.T₁) : IsAcyclic M.o2Data := by
  have hp : ∀ j i : (Fin 4 × ι₀) ⊕ (Fin 3 × ι₁), i.isLeft → ¬ j.isLeft → M.o2Data.δ j i = 0 := by
    rintro (_ | _) (_ | _) hi hj
    · exact absurd rfl hj
    · exact absurd hi (by simp)
    · rfl
    · exact absurd hi (by simp)
  let eL : { p : (Fin 4 × ι₀) ⊕ (Fin 3 × ι₁) // p.isLeft } ≃ (Σ _ : Fin 4, ι₀) :=
    { toFun := fun | ⟨.inl ⟨r, j⟩, _⟩ => ⟨r, j⟩ | ⟨.inr _, h⟩ => nomatch h
      invFun := fun ⟨r, j⟩ ↦ ⟨.inl ⟨r, j⟩, rfl⟩
      left_inv := fun | ⟨.inl ⟨_, _⟩, _⟩ => rfl | ⟨.inr _, h⟩ => nomatch h
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  let eR : { p : (Fin 4 × ι₀) ⊕ (Fin 3 × ι₁) // ¬ p.isLeft } ≃ (Σ _ : Fin 3, ι₁) :=
    { toFun := fun | ⟨.inl _, h⟩ => absurd rfl h | ⟨.inr ⟨v, i⟩, _⟩ => ⟨v, i⟩
      invFun := fun ⟨v, i⟩ ↦ ⟨.inr ⟨v, i⟩, by simp⟩
      left_inv := fun | ⟨.inl _, h⟩ => absurd rfl h | ⟨.inr ⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  exact isAcyclic_of_split M.o2Data (fun p ↦ p.isLeft) hp
    (isAcyclic_of_congr
      (fun p ↦ by rcases p with ⟨_ | _, h⟩; exact rfl; exact nomatch h)
      (fun p ↦ by rcases p with ⟨_ | _, h⟩; exact rfl; exact nomatch h)
      (fun p q ↦ by
        rcases p with ⟨_ | ⟨r, j⟩, hp'⟩; swap; exact nomatch hp'
        rcases q with ⟨_ | ⟨v, i⟩, hq'⟩; swap; exact nomatch hq'
        rfl)
      (isAcyclic_reindex eL (isAcyclic_sigmaCol fun _ ↦ h0)))
    (isAcyclic_of_congr
      (fun p ↦ by rcases p with ⟨_ | ⟨v, i⟩, h⟩; exact absurd rfl h; change M.T₁.deg i + (-1) = M.T₁.deg i - 1; ring)
      (fun p ↦ by rcases p with ⟨_ | _, h⟩; exact absurd rfl h; exact rfl)
      (fun p q ↦ by
        rcases p with ⟨_ | ⟨r, j⟩, hp'⟩; exact absurd rfl hp'
        rcases q with ⟨_ | ⟨v, i⟩, hq'⟩; exact absurd rfl hq'
        change ((-1 : ℤ).negOnePow : ℤ) • (sigmaCol (fun _ : Fin 3 ↦ M.T₁)).δ ⟨r, j⟩ ⟨v, i⟩ =
          -(sigmaCol (fun _ : Fin 3 ↦ M.T₁)).δ ⟨r, j⟩ ⟨v, i⟩
        rw [Int.negOnePow_neg, Int.negOnePow_one, Units.val_neg, Units.val_one, neg_one_zsmul])
      (isAcyclic_reindex eR (isAcyclic_shift (-1) (isAcyclic_sigmaCol fun _ ↦ h1))))

end IntMat

end IntegralARC.ProjectiveLine
