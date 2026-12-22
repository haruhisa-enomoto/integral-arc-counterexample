/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.SuccRelAcyc
public import IntegralARC.ProjectiveLine.SuccNu

/-! # The successor `γ` with prescribed values at `∞`

`exists_succGamma_norm` gives `γ` with the cells `c1`, `c0` on `P(-1)`. Here the cells `g1 2`,
`g0 3`, `c1 1 + h₁ · g0 2` and `c0 2` get prescribed values. The only condition is that these values
satisfy their own equations. The correction is solved in the complex of the remaining cells.
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift IntegralARC.Lift.FiniteDirectedDGA
  IntegralARC.Kernel IntegralARC.Kernel.TwistCol
open scoped BigOperators

variable (R : Type) [CommRing R] {withPin : Bool}

section Rows

variable {E : Type} [Ring E] (φ : pathAlgebra R (P1V withPin) →+ E) (y : SRelIdx → E)

/-- A row of the complex outside `E`, applied to `y`. -/
def sRelRow (x : SRelIdx) : E := ∑ j, φ (sRelDelta R x j) * y j

/-- Cells of `P(-1)₀`. -/
abbrev sP0 (a : Fin 2) (p : Fin 3) : SRelIdx := .inl (a, p)
/-- The cell of `P(-1)₁`. -/
abbrev sP1 : SRelIdx := .inr (.inl ())
/-- Cells of `R(-1)₀`. -/
abbrev sR0 (a c : Fin 3) : SRelIdx := .inr (.inr (.inl (a, c)))
/-- Cells of `R(-1)₁`. -/
abbrev sR1 (a : Fin 2) : SRelIdx := .inr (.inr (.inr a))

lemma sum_sRelIdx {M : Type*} [AddCommMonoid M] (f : SRelIdx → M) :
    ∑ j, f j = (∑ p, f (sP0 0 p) + ∑ p, f (sP0 1 p)) + (f sP1 +
      ((∑ c, f (sR0 0 c) + ∑ c, f (sR0 1 c) + ∑ c, f (sR0 2 c)) + (f (sR1 0) + f (sR1 1)))) := by
  have h0 : ∑ x : Fin 2 × Fin 3, f (.inl x) = ∑ p, f (sP0 0 p) + ∑ p, f (sP0 1 p) :=
    (Fintype.sum_prod_type _).trans (Fin.sum_univ_two _)
  have h1 : ∑ x : Unit, f (.inr (.inl x)) = f sP1 := Fintype.sum_unique _
  have h2 : ∑ x : Fin 3 × Fin 3, f (.inr (.inr (.inl x))) =
      ∑ c, f (sR0 0 c) + ∑ c, f (sR0 1 c) + ∑ c, f (sR0 2 c) :=
    (Fintype.sum_prod_type _).trans (Fin.sum_univ_three _)
  have h3 : ∑ x : Fin 2, f (.inr (.inr (.inr x))) = f (sR1 0) + f (sR1 1) := Fin.sum_univ_two _
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, h0, h1, h2, h3]

private lemma sum_zero_col {ι : Type} [Fintype ι] (g : ι → pathAlgebra R (P1V withPin)) (v : ι → E)
    (h : ∀ i, g i = 0) : ∑ i, φ (g i) * v i = 0 :=
  Finset.sum_eq_zero fun i _ ↦ by rw [h, map_zero, zero_mul]

lemma sRelRow_P0_0 (p : Fin 3) :
    sRelRow R φ y (sP0 0 p) = ∑ q, φ (p0Delta R p q) * y (sP0 0 q) +
      (-(if p = 1 then φ (eP1 R 0) * y sP1 else 0) +
        (if p = 0 then ∑ c, φ (rm1H1 R c) * y (sR0 0 c) else 0) + φ (rm1H0 R p) * y (sR1 0)) := by
  unfold sRelRow
  rw [sum_sRelIdx]
  have e0 : ∑ q, φ (sRelDelta R (sP0 0 p) (sP0 0 q)) * y (sP0 0 q) =
      ∑ q, φ (p0Delta R p q) * y (sP0 0 q) := rfl
  have e1 := sum_zero_col R φ (fun q ↦ sRelDelta R (sP0 0 p) (sP0 1 q)) (fun q ↦ y (sP0 1 q)) fun _ ↦ rfl
  have e3 := sum_zero_col R φ (fun c ↦ sRelDelta R (sP0 0 p) (sR0 1 c)) (fun c ↦ y (sR0 1 c)) fun _ ↦ by
    fin_cases p <;> rfl
  have e4 := sum_zero_col R φ (fun c ↦ sRelDelta R (sP0 0 p) (sR0 2 c)) (fun c ↦ y (sR0 2 c)) fun _ ↦ by
    fin_cases p <;> rfl
  have e5 : φ (sRelDelta R (sP0 0 p) (sR1 1)) * y (sR1 1) = 0 := by
    rw [show sRelDelta (withPin := withPin) R (sP0 0 p) (sR1 1) = 0 from rfl, map_zero, zero_mul]
  have e6 : φ (sRelDelta R (sP0 0 p) sP1) * y sP1 = -(if p = 1 then φ (eP1 R 0) * y sP1 else 0) := by
    fin_cases p
    · exact (congrArg (· * _) (map_zero φ)).trans ((zero_mul _).trans neg_zero.symm)
    · exact (congrArg (· * _) (map_neg φ _)).trans (neg_mul _ _)
    · exact (congrArg (· * _) (map_zero φ)).trans ((zero_mul _).trans neg_zero.symm)
  have e7 : ∑ c, φ (sRelDelta R (sP0 0 p) (sR0 0 c)) * y (sR0 0 c) =
      if p = 0 then ∑ c, φ (rm1H1 R c) * y (sR0 0 c) else 0 := by
    fin_cases p
    · rfl
    · exact sum_zero_col R φ (fun _ ↦ 0) _ fun _ ↦ rfl
    · exact sum_zero_col R φ (fun _ ↦ 0) _ fun _ ↦ rfl
  rw [e0, e1, e3, e4, e5, e6, e7, show sRelDelta (withPin := withPin) R (sP0 0 p) (sR1 0) = rm1H0 R p from rfl]
  abel

lemma sRelRow_P0_1 (p : Fin 3) :
    sRelRow R φ y (sP0 1 p) = ∑ q, φ (p0Delta R p q) * y (sP0 1 q) +
      (-(if p = 0 then φ (eP1 R 0) * y sP1 else 0) +
        (if p = 1 then ∑ c, φ (rm1H1 R c) * y (sR0 2 c) else 0) +
        (if p = 0 then ∑ c, φ (rm1H1 R c) * y (sR0 1 c) else 0) - φ (rm1H0 R p) * y (sR1 1)) := by
  unfold sRelRow
  rw [sum_sRelIdx]
  have e0 : ∑ q, φ (sRelDelta R (sP0 1 p) (sP0 1 q)) * y (sP0 1 q) =
      ∑ q, φ (p0Delta R p q) * y (sP0 1 q) := rfl
  have e1 := sum_zero_col R φ (fun q ↦ sRelDelta R (sP0 1 p) (sP0 0 q)) (fun q ↦ y (sP0 0 q)) fun _ ↦ rfl
  have e3 := sum_zero_col R φ (fun c ↦ sRelDelta R (sP0 1 p) (sR0 0 c)) (fun c ↦ y (sR0 0 c)) fun _ ↦ by
    fin_cases p <;> rfl
  have e5 : φ (sRelDelta R (sP0 1 p) (sR1 0)) * y (sR1 0) = 0 := by
    rw [show sRelDelta (withPin := withPin) R (sP0 1 p) (sR1 0) = 0 from rfl, map_zero, zero_mul]
  have e6 : φ (sRelDelta R (sP0 1 p) sP1) * y sP1 = -(if p = 0 then φ (eP1 R 0) * y sP1 else 0) := by
    fin_cases p
    · exact (congrArg (· * _) (map_neg φ _)).trans (neg_mul _ _)
    · exact (congrArg (· * _) (map_zero φ)).trans ((zero_mul _).trans neg_zero.symm)
    · exact (congrArg (· * _) (map_zero φ)).trans ((zero_mul _).trans neg_zero.symm)
  have e7 : ∑ c, φ (sRelDelta R (sP0 1 p) (sR0 1 c)) * y (sR0 1 c) =
      if p = 0 then ∑ c, φ (rm1H1 R c) * y (sR0 1 c) else 0 := by
    fin_cases p
    · rfl
    · exact sum_zero_col R φ (fun _ ↦ 0) _ fun _ ↦ rfl
    · exact sum_zero_col R φ (fun _ ↦ 0) _ fun _ ↦ rfl
  have e8 : ∑ c, φ (sRelDelta R (sP0 1 p) (sR0 2 c)) * y (sR0 2 c) =
      if p = 1 then ∑ c, φ (rm1H1 R c) * y (sR0 2 c) else 0 := by
    fin_cases p
    · exact sum_zero_col R φ (fun _ ↦ 0) _ fun _ ↦ rfl
    · rfl
    · exact sum_zero_col R φ (fun _ ↦ 0) _ fun _ ↦ rfl
  rw [e0, e1, e3, e5, e6, e7, e8,
    show sRelDelta (withPin := withPin) R (sP0 1 p) (sR1 1) = -rm1H0 R p from rfl, map_neg, neg_mul]
  abel

lemma sRelRow_P1 : sRelRow R φ y sP1 = φ (xP R * ah1 R) * y (sR1 0) := by
  unfold sRelRow
  rw [sum_sRelIdx]
  have e : ∀ a, ∑ q, φ (sRelDelta R sP1 (sP0 a q)) * y (sP0 a q) = 0 := fun a ↦
    sum_zero_col R φ (fun _ ↦ 0) _ fun _ ↦ rfl
  have e' : ∀ a, ∑ q, φ (sRelDelta R sP1 (sR0 a q)) * y (sR0 a q) = 0 := fun a ↦
    sum_zero_col R φ (fun _ ↦ 0) _ fun _ ↦ rfl
  rw [e, e, e', e', e', show sRelDelta (withPin := withPin) R sP1 sP1 = 0 from rfl,
    show sRelDelta (withPin := withPin) R sP1 (sR1 1) = 0 from rfl, map_zero, zero_mul, zero_mul]
  simp only [zero_add, add_zero]; rfl

lemma sRelRow_R1 (a : Fin 2) : sRelRow R φ y (sR1 a) = 0 := by
  unfold sRelRow
  exact Finset.sum_eq_zero fun j _ ↦ by
    rw [show sRelDelta (withPin := withPin) R (sR1 a) j = 0 from by
      rcases j with _ | _ | _ | _ <;> rfl, map_zero, zero_mul]

/-- The Kronecker part of the rows at `R(-1)₀`. -/
def sRelKron (a c : Fin 3) : E :=
  match a with
  | 0 => φ (rm1YR0 R c) * y (sR1 0)
  | 1 => φ (rm1XR0 R c) * y (sR1 0) - φ (rm1YR0 R c) * y (sR1 1)
  | 2 => φ (rm1XR0 R c) * y (sR1 1)

lemma sRelRow_R0 (a c : Fin 3) :
    sRelRow R φ y (sR0 a c) =
      -∑ c', φ (rm1Delta0 R c c') * y (sR0 a c') + sRelKron R φ y a c := by
  unfold sRelRow
  rw [sum_sRelIdx]
  have e : ∀ b, ∑ q, φ (sRelDelta R (sR0 a c) (sP0 b q)) * y (sP0 b q) = 0 := fun b ↦
    sum_zero_col R φ (fun _ ↦ 0) _ fun _ ↦ rfl
  have e1 : φ (sRelDelta R (sR0 a c) sP1) * y sP1 = 0 := by
    rw [show sRelDelta (withPin := withPin) R (sR0 a c) sP1 = 0 from rfl, map_zero, zero_mul]
  have hs : ∑ q, φ (-rm1Delta0 R c q) * y (sR0 a q) = -∑ c', φ (rm1Delta0 R c c') * y (sR0 a c') := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_neg, neg_mul]
  have hn : ∀ b, a ≠ b → ∑ q, φ (sRelDelta R (sR0 a c) (sR0 b q)) * y (sR0 b q) = 0 := fun b hb ↦
    sum_zero_col R φ _ _ fun _ ↦ ite_eq_right hb
  have hm : ∑ q, φ (sRelDelta R (sR0 a c) (sR0 a q)) * y (sR0 a q) =
      -∑ c', φ (rm1Delta0 R c c') * y (sR0 a c') :=
    (Finset.sum_congr rfl fun q _ ↦ by rw [show sRelDelta (withPin := withPin) R (sR0 a c) (sR0 a q) =
      -rm1Delta0 R c q from ite_eq_left rfl]).trans hs
  rw [e, e, e1]
  have z : ∀ e : E, φ (0 : pathAlgebra R (P1V withPin)) * e = 0 := fun e ↦ by rw [map_zero, zero_mul]
  have hk : φ (sRelDelta R (sR0 a c) (sR1 0)) * y (sR1 0) + φ (sRelDelta R (sR0 a c) (sR1 1)) * y (sR1 1) =
      sRelKron R φ y a c := by
    fin_cases a
    · exact (congrArg _ (z _)).trans (add_zero _)
    · exact (congrArg _ ((congrArg (· * _) (map_neg φ _)).trans (neg_mul _ _))).trans (sub_eq_add_neg _ _).symm
    · exact (congrArg (· + _) (z _)).trans (zero_add _)
  rw [hk, ← hm]
  fin_cases a
  · rw [hn 1 (by decide), hn 2 (by decide)]; simp only [add_zero, zero_add]; rfl
  · rw [hn 0 (by decide), hn 2 (by decide)]; simp only [add_zero, zero_add]; rfl
  · rw [hn 0 (by decide), hn 1 (by decide)]; simp only [add_zero, zero_add]; rfl

end Rows

/-! ### Additivity of the equations -/

lemma succGammaP0Row_add (g1 k1 : Fin 3 → (p1LocU R withPin).A) (g0 k0 : Fin 4 → Fin 3 → (p1LocU R withPin).A)
    (c1 e1 : Fin 2 → (p1LocU R withPin).A) (k p : Fin 3) :
    succGammaP0Row R (fun j ↦ g1 j + k1 j) (fun j a ↦ g0 j a + k0 j a) (fun j ↦ c1 j + e1 j) k p =
      succGammaP0Row R g1 g0 c1 k p + succGammaP0Row R k1 k0 e1 k p := by
  fin_cases k <;> fin_cases p <;>
    simp [succGammaP0Row, mul_add, Finset.sum_add_distrib] <;> abel

lemma rm1KronDiff_add (g1 k1 : Fin 3 → (p1LocU R withPin).A) (k : Fin 4) (a : Fin 3) :
    rm1KronDiff R (fun j ↦ g1 j + k1 j) k a = rm1KronDiff R g1 k a + rm1KronDiff R k1 k a := by
  fin_cases k <;> simp only [rm1KronDiff, mul_add] <;> abel

/-! ### Elements of the localization between two vertices -/

/-- `x` goes from vertex `i` to vertex `j` and has degree `d`. -/
structure ULocSpec (j i : Fin 8) (d : ℤ) (x : (p1LocU R withPin).A) : Prop where
  left : p1U R (eP1 R j) * x = x
  right : x * p1U R (eP1 R i) = x
  mem : x ∈ (p1LocU R withPin).grading d

namespace ULocSpec

variable {R}
variable {i j k : Fin 8} {d e : ℤ} {x y : (p1LocU R withPin).A}

lemma ofSpec {u : pathAlgebra R (P1V withPin)} (h : HasSpec R (P1V.of withPin j) (P1V.of withPin i) d u) :
    ULocSpec R j i d (p1U R u) :=
  ⟨(p1U_mul R _ _).symm.trans (congrArg (p1U R) h.left),
    (p1U_mul R _ _).symm.trans (congrArg (p1U R) h.right), p1U_mem R h.deg⟩

lemma cast_deg (h : ULocSpec R j i d x) (hd : d = e) : ULocSpec R j i e x := hd ▸ h

lemma zero : ULocSpec R j i d (0 : (p1LocU R withPin).A) := ⟨mul_zero _, zero_mul _, Submodule.zero_mem _⟩

lemma add (hx : ULocSpec R j i d x) (hy : ULocSpec R j i d y) : ULocSpec R j i d (x + y) :=
  ⟨by rw [mul_add, hx.left, hy.left], by rw [add_mul, hx.right, hy.right], Submodule.add_mem _ hx.mem hy.mem⟩

lemma sub (hx : ULocSpec R j i d x) (hy : ULocSpec R j i d y) : ULocSpec R j i d (x - y) :=
  ⟨by rw [mul_sub, hx.left, hy.left], by rw [sub_mul, hx.right, hy.right], Submodule.sub_mem _ hx.mem hy.mem⟩

lemma neg (hx : ULocSpec R j i d x) : ULocSpec R j i d (-x) :=
  ⟨by rw [mul_neg, hx.left], by rw [neg_mul, hx.right], Submodule.neg_mem _ hx.mem⟩

lemma mul (hx : ULocSpec R j k d x) (hy : ULocSpec R k i e y) : ULocSpec R j i (d + e) (x * y) :=
  ⟨by rw [← mul_assoc, hx.left], by rw [mul_assoc, hy.right], SetLike.mul_mem_graded hx.mem hy.mem⟩

lemma sum {α : Type*} {s : Finset α} {f : α → (p1LocU R withPin).A} (h : ∀ a ∈ s, ULocSpec R j i d (f a)) :
    ULocSpec R j i d (∑ a ∈ s, f a) :=
  ⟨by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a ha ↦ (h a ha).left,
    by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a ha ↦ (h a ha).right,
    Submodule.sum_mem _ fun a ha ↦ (h a ha).mem⟩

end ULocSpec

private lemma ud_add (x y : (p1LocU R withPin).A) :
    (p1LocU R withPin).d (x + y) = (p1LocU R withPin).d x + (p1LocU R withPin).d y := map_add _ _ _
private lemma ud_sub (x y : (p1LocU R withPin).A) :
    (p1LocU R withPin).d (x - y) = (p1LocU R withPin).d x - (p1LocU R withPin).d y := map_sub _ _ _
private lemma ud_neg (x : (p1LocU R withPin).A) :
    (p1LocU R withPin).d (-x) = -(p1LocU R withPin).d x := map_neg _ _
private lemma ud_zero : (p1LocU R withPin).d 0 = 0 := map_zero _
private lemma pu_zero : p1U (withPin := withPin) R 0 = 0 := (p1LocUHom R withPin).toAlgebraHom.map_zero

/-! ### Sums with `h₁` -/

/-- The row vector `h₁` of `R(-1)₀` applied to `v`. -/
abbrev h1Sum (v : Fin 3 → (p1LocU R withPin).A) : (p1LocU R withPin).A := ∑ c : Fin 3, p1U R (rm1H1 R c) * v c

lemma d_h1Sum (v : Fin 3 → (p1LocU R withPin).A) :
    (p1LocU R withPin).d (h1Sum R v) = h1Sum R fun c ↦
      (∑ b : Fin 3, p1U R (rm1Delta0 R c b) * v b) + ((rm1Deg0 c).negOnePow : ℤ) • (p1LocU R withPin).d (v c) := by
  have hd : ∀ c, (p1LocU R withPin).d (p1U R (rm1H1 R c)) =
      ∑ s : Fin 3, p1U R (rm1H1 R s) * p1U R (rm1Delta0 R s c) := fun c ↦ by
    refine ((p1LocUHom R withPin).map_d _).symm.trans ((congrArg (p1U R) (d_rm1H1 R c)).trans ?_)
    refine (map_sum (p1LocUHom R withPin).toAlgebraHom _ _).trans ?_
    exact Finset.sum_congr rfl fun s _ ↦ p1U_mul R _ _
  unfold h1Sum
  rw [map_sum]
  have h1 : ∀ c, (p1LocU R withPin).d (p1U R (rm1H1 R c) * v c) =
      (∑ s : Fin 3, p1U R (rm1H1 R s) * (p1U R (rm1Delta0 R s c) * v c)) +
        p1U R (rm1H1 R c) * (((rm1Deg0 c).negOnePow : ℤ) • (p1LocU R withPin).d (v c)) := fun c ↦ by
    rw [DGA.leibniz_left (p1LocU R withPin) (p1U_mem R (rm1H1_spec R c).deg), hd, Finset.sum_mul, mul_smul_comm]
    simp_rw [mul_assoc]
  simp_rw [h1, Finset.sum_add_distrib, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm]

lemma h1Sum_YR0 (x : (p1LocU R withPin).A) :
    h1Sum R (fun c ↦ p1U R (rm1YR0 R c) * x) = p1U R (yP R * ah1 R) * x := by
  have h : ∀ c : Fin 3, p1U R (rm1H1 (withPin := withPin) R c) * (p1U R (rm1YR0 R c) * x) =
      if c = 1 then p1U R (yP R * ah1 R) * x else 0 := fun c ↦ by
    fin_cases c
    · exact (congrArg (_ * ·) ((congrArg (· * x) (pu_zero R)).trans (zero_mul _))).trans (mul_zero _)
    · refine (mul_assoc _ _ _).symm.trans (congrArg (· * x) ((p1U_mul R _ _).symm.trans (congrArg (p1U R) ?_)))
      exact mul_eP1_right R ((c0_yP R).mul (c0_h1 R)).spec 2
    · exact (congrArg (_ * ·) ((congrArg (· * x) (pu_zero R)).trans (zero_mul _))).trans (mul_zero _)
  exact (Finset.sum_congr rfl fun c _ ↦ h c).trans (by rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)])

lemma h1Sum_XR0 (x : (p1LocU R withPin).A) :
    h1Sum R (fun c ↦ p1U R (rm1XR0 R c) * x) = p1U R (xP R * ah1 R) * x := by
  have h : ∀ c : Fin 3, p1U R (rm1H1 (withPin := withPin) R c) * (p1U R (rm1XR0 R c) * x) =
      if c = 0 then p1U R (xP R * ah1 R) * x else 0 := fun c ↦ by
    fin_cases c
    · refine (mul_assoc _ _ _).symm.trans (congrArg (· * x) ((p1U_mul R _ _).symm.trans (congrArg (p1U R) ?_)))
      exact mul_eP1_right R ((c0_xP R).mul (c0_h1 R)).spec 2
    · exact (congrArg (_ * ·) ((congrArg (· * x) (pu_zero R)).trans (zero_mul _))).trans (mul_zero _)
    · exact (congrArg (_ * ·) ((congrArg (· * x) (pu_zero R)).trans (zero_mul _))).trans (mul_zero _)
  exact (Finset.sum_congr rfl fun c _ ↦ h c).trans (by rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)])

/-! ### The theorem -/

/-- Prescribed values of `γ` at `∞`, with their equations. `T1` is the value of
`c1 1 + h₁ · g0 2`. -/
structure SuccInfVal (D : SuccNuRel3Data R withPin) where
  κ : (p1LocU R withPin).A
  A1 : (p1LocU R withPin).A
  A0 : Fin 3 → (p1LocU R withPin).A
  T1 : (p1LocU R withPin).A
  T0 : Fin 3 → (p1LocU R withPin).A
  κ_spec : ULocSpec R 4 4 (-1) κ
  A1_spec : ULocSpec R 2 4 (-1) A1
  A0_spec : ∀ a, ULocSpec R (rm1Base0 a) 4 (-2 - rm1Deg0 a) (A0 a)
  T1_spec : ULocSpec R 0 4 (-2) T1
  T0_spec : ∀ p, ULocSpec R (p0Base p) 4 (-3 - p0Deg p) (T0 p)
  d_κ : (p1LocU R withPin).d κ = succInfW R D
  A0_y : A0 1 = -(p1U R (abR R 3) * κ)
  A0_r : A0 2 = -(p1U R (ab R 2) * κ)
  d_A1 : (p1LocU R withPin).d A1 = nuJ1 D 2 - p1U R (xNu1 R 2)
  d_A0 : ∀ a, (∑ b : Fin 3, p1U R (rm1Delta0 R a b) * A0 b) +
      ((rm1Deg0 a).negOnePow : ℤ) • (p1LocU R withPin).d (A0 a) =
    (nuJ0Tot D 3 a - p1U R (xNu0 R 3 a)) - p1U R (rm1XR0 R a) * A1
  d_T1 : (p1LocU R withPin).d T1 = h1Sum R (fun c ↦ nuJ0Tot D 2 c - p1U R (xNu0 R 2 c)) +
    p1U R (yP R * ah1 R) * A1 - succZP1 R D 1
  d_T0 : ∀ p, (∑ b : Fin 3, p1U R (p0Delta R p b) * T0 b) +
      (-(if p = 0 then T1 else 0) - (if p = 1 then h1Sum R A0 else 0) - p1U R (rm1H0 R p) * A1) +
      ((p0Deg p).negOnePow : ℤ) • (p1LocU R withPin).d (T0 p) = succZP0 R D 2 p

set_option maxHeartbeats 3200000 in
/-- The successor `γ` with prescribed values at `∞`. -/
theorem exists_succGamma_inf (D : SuccNuRel3Data R withPin) (I : SuccInfVal R D) :
    ∃ (G : SuccGammaData R withPin D) (GN : SuccGammaNorm R D G),
      G.g1 2 = I.A1 ∧ G.g0 3 = I.A0 ∧ GN.c1 1 = I.T1 - h1Sum R (G.g0 2) ∧ GN.c0 2 = I.T0 := by
  obtain ⟨G, ⟨GN⟩⟩ := exists_succGamma_norm R withPin D
  let U := p1LocU R withPin
  let φ : pathAlgebra R (P1V withPin) →+ U.A := (p1LocUHom R withPin).toAlgebraHom.toLinearMap.toAddMonoidHom
  have G1 : ∀ k, ULocSpec R 2 4 (-1) (G.g1 k) := fun k ↦ ⟨(G.g1_cut k).1, (G.g1_cut k).2, G.g1_mem k⟩
  have G0 : ∀ k a, ULocSpec R (rm1Base0 a) 4 (-2 - rm1Deg0 a) (G.g0 k a) := fun k a ↦
    ⟨(G.g0_cut k a).1, (G.g0_cut k a).2, G.g0_mem k a⟩
  have C1 : ∀ k, ULocSpec R 0 4 (-2) (GN.c1 k) := fun k ↦ ⟨(GN.c1_cut k).1, (GN.c1_cut k).2, GN.c1_mem k⟩
  have C0 : ∀ k p, ULocSpec R (p0Base p) 4 (-3 - p0Deg p) (GN.c0 k p) := fun k p ↦
    ⟨(GN.c0_cut k p).1, (GN.c0_cut k p).2, GN.c0_mem k p⟩
  have H1 : ∀ {v : Fin 3 → U.A}, (∀ a, ULocSpec R (rm1Base0 a) 4 (-2 - rm1Deg0 a) (v a)) →
      ULocSpec R 0 4 (-2) (h1Sum R v) := fun hv ↦ ULocSpec.sum fun c _ ↦
    ((ULocSpec.ofSpec (rm1H1_spec R c)).mul (hv c)).cast_deg (by ring)
  let a1 := I.A1 - G.g1 2
  let z := I.T1 - (GN.c1 1 + h1Sum R (G.g0 2))
  have ha1 : ULocSpec R 2 4 (-1) a1 := I.A1_spec.sub (G1 2)
  have hz : ULocSpec R 0 4 (-2) z := I.T1_spec.sub ((C1 1).add (H1 (G0 2)))
  have hda1 : U.d a1 = 0 := by
    dsimp only [a1, U]; rw [ud_sub, I.d_A1, G.d_g1, sub_self]
  have hk2 : ∀ c, rm1KronDiff R G.g1 2 c = p1U R (rm1XR0 R c) * G.g1 1 - p1U R (rm1YR0 R c) * G.g1 2 :=
    fun _ ↦ rfl
  have hdg2 : U.d (h1Sum R (G.g0 2)) = h1Sum R (fun c ↦ nuJ0Tot D 2 c - p1U R (xNu0 R 2 c)) -
      (p1U R (xP R * ah1 R) * G.g1 1 - p1U R (yP R * ah1 R) * G.g1 2) := by
    dsimp only [U]
    rw [d_h1Sum]
    simp_rw [G.d_g0, hk2]
    rw [← h1Sum_XR0, ← h1Sum_YR0]
    unfold h1Sum
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  have hdz : U.d z = p1U R (yP R * ah1 R) * a1 := by
    have hc := GN.d_c1 1
    rw [show (1 : Fin 2).castSucc = (1 : Fin 3) from rfl] at hc
    dsimp only [z, a1, U] at hdg2 ⊢
    rw [ud_sub, ud_add, I.d_T1, hc, hdg2, mul_sub]; abel
  -- the correction
  obtain ⟨C, hCdeg, hCf, hCδ⟩ := exists_sRelContr R withPin
  let x : SRelIdx → Unit → U.A := fun j _ ↦ match j with
    | .inl (1, 1) => -z
    | .inr (.inr (.inl (2, c))) => p1U R (rm1YR0 R c) * a1
    | _ => 0
  have hYs : ∀ c, ULocSpec R (rm1Base0 c) 4 (-1 - rm1Deg0 c) (p1U R (rm1YR0 (withPin := withPin) R c) * a1) :=
      fun c ↦ by
    fin_cases c
    · rw [show p1U R (rm1YR0 (withPin := withPin) R ((fun i ↦ i) ⟨0, by decide⟩)) = 0 from pu_zero R, zero_mul]
      exact ULocSpec.zero
    · exact ((ULocSpec.ofSpec (hs_eP1 R 2)).mul ha1).cast_deg (show (0 : ℤ) + -1 = -1 - 0 from by ring)
    · rw [show p1U R (rm1YR0 (withPin := withPin) R ((fun i ↦ i) ⟨2, by decide⟩)) = 0 from pu_zero R, zero_mul]
      exact ULocSpec.zero
  have hxs : ∀ j u, ULocSpec R (sRelBase j) 4 (0 - sRelDeg j) (x j u) := by
    rintro (⟨a, p⟩ | ⟨⟩ | ⟨a, c⟩ | b) u
    · fin_cases a <;> fin_cases p <;> first | exact ULocSpec.zero | exact hz.neg
    · exact ULocSpec.zero
    · fin_cases a
      · exact ULocSpec.zero
      · exact ULocSpec.zero
      · exact (hYs c).cast_deg (by dsimp only [sRelDeg]; ring)
    · exact ULocSpec.zero
  have hzero : ∀ {e : U.A}, p1U (withPin := withPin) R 0 * e = 0 := by intro e; rw [pu_zero, zero_mul]
  obtain ⟨y, hyM, hyL, hyR, hyd⟩ := C.exists_col_primitive (κ := Unit) (fun _ ↦ 0) (fun _ _ ↦ 0) (n := 0) x
    (fun j u ↦ by rw [hCdeg, show (0 : ℤ) + 0 - sRelDeg j = 0 - sRelDeg j from by ring]; exact (hxs j u).mem)
    (fun j u ↦ by rw [hCf]; exact (hxs j u).left)
    (fun j u ↦ by
      have hrow : ∑ i, p1U R (sRelDelta R j i) * x i u = sRelRow R φ (fun i ↦ x i u) j := rfl
      simp only [mul_zero, Finset.sum_const_zero, smul_zero]
      rw [hCδ, hCdeg, hrow]
      rcases j with ⟨a, p⟩ | ⟨⟩ | ⟨a, c⟩ | b
      · have hp0 : ∀ a q, q ≠ 1 → x (sP0 a q) u = 0 := fun a q hq ↦ by
          fin_cases a <;> fin_cases q <;> first | rfl | exact absurd rfl hq
        have hs : ∀ a, ∑ q, φ (p0Delta R p q) * x (sP0 a q) u = 0 := fun a ↦ Finset.sum_eq_zero fun q _ ↦ by
          by_cases hq : q = 1
          · subst hq
            exact (congrArg (· * _) (show φ (p0Delta R p 1) = 0 from by fin_cases p <;> exact pu_zero R)).trans
              (zero_mul _)
          · rw [hp0 a q hq, mul_zero]
        fin_cases a
        · change sRelRow R φ _ (sP0 0 p) + _ = 0
          rw [sRelRow_P0_0, hs 0]
          have e1 : ∑ c, φ (rm1H1 R c) * x (sR0 0 c) u = 0 := Finset.sum_eq_zero fun _ _ ↦ mul_zero _
          rw [e1, show x sP1 u = 0 from rfl,
            show x (.inl ((fun i ↦ i) ⟨0, by decide⟩, p)) u = 0 from by fin_cases p <;> rfl]
          simp only [mul_zero, ite_self, neg_zero, add_zero, U, ud_zero, smul_zero]
        · change sRelRow R φ _ (sP0 1 p) + _ = 0
          rw [sRelRow_P0_1, hs 1]
          have e1 : ∑ c, φ (rm1H1 R c) * x (sR0 1 c) u = 0 := Finset.sum_eq_zero fun _ _ ↦ mul_zero _
          have e2 : ∑ c, φ (rm1H1 R c) * x (sR0 2 c) u = p1U R (yP R * ah1 R) * a1 := h1Sum_YR0 R a1
          rw [e1, e2, show x sP1 u = 0 from rfl]
          simp only [mul_zero, ite_self, neg_zero, add_zero, zero_add, sub_zero]
          fin_cases p
          · refine (congrArg₂ (· + ·) (ite_eq_right (by decide)) ?_).trans (add_zero _)
            exact (congrArg _ (ud_zero R)).trans (smul_zero _)
          · refine (congrArg₂ (· + ·) (ite_eq_left rfl)
              ((one_zsmul _).trans ((ud_neg R z).trans (congrArg _ hdz)))).trans (add_neg_cancel _)
          · refine (congrArg₂ (· + ·) (ite_eq_right (by decide)) ?_).trans (add_zero _)
            exact (congrArg _ (ud_zero R)).trans (smul_zero _)
      · change sRelRow R φ _ sP1 + _ = 0
        rw [sRelRow_P1, show x (sR1 0) u = 0 from rfl, mul_zero, zero_add]
        exact (congrArg _ (ud_zero R)).trans (smul_zero _)
      · change sRelRow R φ _ (sR0 a c) + _ = 0
        rw [sRelRow_R0]
        have hk : sRelKron R φ (fun i ↦ x i u) a c = 0 := by
          have h0 : x (sR1 0) u = 0 := rfl
          have h1 : x (sR1 1) u = 0 := rfl
          fin_cases a <;> simp only [sRelKron, h0, h1, mul_zero, sub_zero]
        have hd : U.d (x (sR0 a c) u) = 0 := by
          fin_cases a
          · exact ud_zero R
          · exact ud_zero R
          · fin_cases c
            · exact (congrArg _ (hzero (e := a1))).trans (ud_zero R)
            · exact (congrArg _ ha1.left).trans hda1
            · exact (congrArg _ (hzero (e := a1))).trans (ud_zero R)
        have hs : ∑ c', φ (rm1Delta0 R c c') * x (sR0 a c') u = 0 := Finset.sum_eq_zero fun c' _ ↦ by
          by_cases hc : c' = 2
          · subst hc
            have : x (sR0 a 2) u = 0 := by
              fin_cases a
              · rfl
              · rfl
              · exact hzero (e := a1)
            rw [this, mul_zero]
          · exact (congrArg (· * _) (show φ (rm1Delta0 R c c') = 0 from by
              fin_cases c <;> fin_cases c' <;> first | exact pu_zero R | exact absurd rfl hc)).trans (zero_mul _)
        rw [hs, hk, hd, neg_zero, smul_zero, add_zero, add_zero]
      · change sRelRow R φ _ (sR1 b) + _ = 0
        rw [sRelRow_R1, zero_add]
        exact (congrArg _ (ud_zero R)).trans (smul_zero _))
  rw [hCdeg] at hyM hyd
  rw [hCf] at hyL
  rw [hCδ] at hyd
  have hspec : ∀ j, ULocSpec R (sRelBase j) 4 (-1 - sRelDeg j) (y j ()) := fun j ↦
    ⟨hyL j (), hyR () _ (fun i ↦ (hxs i ()).right) j, by
      have := hyM j ()
      rwa [show (0 : ℤ) - 1 + 0 - sRelDeg j = -1 - sRelDeg j from by ring] at this⟩
  have hrow : ∀ j, sRelRow R φ (fun i ↦ y i ()) j + ((sRelDeg j).negOnePow : ℤ) • U.d (y j ()) = x j () :=
    fun j ↦ by
      have h := hyd j ()
      simp only [mul_zero, Finset.sum_const_zero, smul_zero, add_zero] at h
      exact h
  -- the cells of the correction
  let k1 : Fin 3 → U.A := fun k ↦ match k with | 0 => y (sR1 0) () | 1 => y (sR1 1) () | 2 => a1
  let k0 : Fin 4 → Fin 3 → U.A := fun k c ↦ match k with
    | 0 => -y (sR0 0 c) () | 1 => -y (sR0 1 c) () | 2 => -y (sR0 2 c) () | 3 => I.A0 c - G.g0 3 c
  have hk1 : ∀ k, ULocSpec R 2 4 (-1) (k1 k) := fun k ↦ by
    fin_cases k
    exacts [hspec (sR1 0), hspec (sR1 1), ha1]
  have hk0 : ∀ k a, ULocSpec R (rm1Base0 a) 4 (-2 - rm1Deg0 a) (k0 k a) := fun k a ↦ by
    have h : ∀ b, ULocSpec R (rm1Base0 a) 4 (-2 - rm1Deg0 a) (-y (sR0 b a) ()) := fun b ↦
      ((hspec (sR0 b a)).cast_deg (by dsimp only [sRelDeg]; ring)).neg
    fin_cases k
    exacts [h 0, h 1, h 2, (I.A0_spec a).sub (G0 3 a)]
  have hR1 : ∀ b, U.d (y (sR1 b) ()) = 0 := fun b ↦ by
    have h := hrow (sR1 b)
    rw [sRelRow_R1, zero_add] at h
    exact (one_zsmul _).symm.trans h
  have hdk1 : ∀ k, U.d (k1 k) = 0 := fun k ↦ by
    fin_cases k
    exacts [hR1 0, hR1 1, hda1]
  have hR0 : ∀ b c, (∑ c', p1U R (rm1Delta0 R c c') * -y (sR0 b c') ()) +
      ((rm1Deg0 c).negOnePow : ℤ) • U.d (-y (sR0 b c) ()) =
        x (sR0 b c) () - sRelKron R φ (fun i ↦ y i ()) b c := fun b c ↦ by
    have h := hrow (sR0 b c)
    rw [sRelRow_R0, show ((sRelDeg (sR0 b c)).negOnePow : ℤ) = -((rm1Deg0 c).negOnePow : ℤ) from by
      rw [show sRelDeg (sR0 b c) = 1 + rm1Deg0 c from rfl, Int.negOnePow_add, Int.negOnePow_one]; simp,
      neg_smul] at h
    rw [← h]
    simp only [mul_neg, Finset.sum_neg_distrib, U, ud_neg, smul_neg]
    change -(∑ c', p1U R (rm1Delta0 R c c') * y (sR0 b c') ()) + _ =
      -(∑ c', p1U R (rm1Delta0 R c c') * y (sR0 b c') ()) + _ + _ - _
    abel
  have hdk0 : ∀ k c, (∑ b, p1U R (rm1Delta0 R c b) * k0 k b) +
      ((rm1Deg0 c).negOnePow : ℤ) • U.d (k0 k c) = -rm1KronDiff R k1 k c := fun k c ↦ by
    fin_cases k
    · refine (hR0 0 c).trans ?_
      exact zero_sub _
    · refine (hR0 1 c).trans ?_
      exact zero_sub _
    · refine (hR0 2 c).trans ?_
      exact (neg_sub (p1U R (rm1XR0 R c) * y (sR1 1) ()) (p1U R (rm1YR0 R c) * a1)).symm
    · have h := I.d_A0 c
      have h' := G.d_g0 3 c
      change (∑ b, p1U R (rm1Delta0 R c b) * (I.A0 b - G.g0 3 b)) +
        ((rm1Deg0 c).negOnePow : ℤ) • U.d (I.A0 c - G.g0 3 c) = -(p1U R (rm1XR0 R c) * (I.A1 - G.g1 2))
      change _ = (nuJ0Tot D 3 c - p1U R (xNu0 R 3 c)) - p1U R (rm1XR0 R c) * G.g1 2 at h'
      simp only [mul_sub, Finset.sum_sub_distrib, U, ud_sub, smul_sub]
      refine ((add_sub_add_comm _ _ _ _).symm.trans (congrArg₂ (· - ·) h h')).trans ?_
      abel
  have hP1 : U.d (y sP1 ()) = p1U R (xP R * ah1 R) * y (sR1 0) () := by
    have h := hrow sP1
    rw [sRelRow_P1, show (((sRelDeg sP1).negOnePow : ℤ)) = -1 from rfl, neg_one_zsmul] at h
    exact (eq_of_sub_eq_zero ((sub_eq_add_neg _ _).trans h)).symm
  have hP0 := fun p ↦ hrow (sP0 0 p)
  have hP0' := fun p ↦ hrow (sP0 1 p)
  simp only [sRelRow_P0_0] at hP0
  simp only [sRelRow_P0_1] at hP0'
  have hdeg : ∀ a p, ((sRelDeg (sP0 a p)).negOnePow : ℤ) = ((p0Deg p).negOnePow : ℤ) := fun a p ↦ by
    rw [show sRelDeg (sP0 a p) = 2 + p0Deg p from rfl, Int.negOnePow_add]
    simp [show (2 : ℤ).negOnePow = 1 from rfl]
  simp only [hdeg] at hP0 hP0'
  let G' : SuccGammaData R withPin D :=
    { g1 := fun k ↦ G.g1 k + k1 k
      g0 := fun k a ↦ G.g0 k a + k0 k a
      g1_mem := fun k ↦ ((G1 k).add (hk1 k)).mem
      g1_cut := fun k ↦ ⟨((G1 k).add (hk1 k)).left, ((G1 k).add (hk1 k)).right⟩
      g0_mem := fun k a ↦ ((G0 k a).add (hk0 k a)).mem
      g0_cut := fun k a ↦ ⟨((G0 k a).add (hk0 k a)).left, ((G0 k a).add (hk0 k a)).right⟩
      d_g1 := fun k ↦ (ud_add R _ _).trans ((congrArg₂ (· + ·) (G.d_g1 k) (hdk1 k)).trans (add_zero _))
      d_g0 := fun k a ↦ by
        rw [rm1KronDiff_add]
        have hd : (p1LocU R withPin).d (G.g0 k a + k0 k a) =
            (p1LocU R withPin).d (G.g0 k a) + (p1LocU R withPin).d (k0 k a) := ud_add R _ _
        simp only [mul_add, Finset.sum_add_distrib]
        rw [hd, smul_add]
        refine (add_add_add_comm _ _ _ _).trans ((congrArg₂ (· + ·) (G.d_g0 k a) (hdk0 k a)).trans ?_)
        abel }
  have hG1 : G'.g1 2 = I.A1 := add_sub_cancel _ _
  have hG0 : ∀ a, G'.g0 3 a = I.A0 a := fun a ↦ add_sub_cancel _ _
  have hG2 : h1Sum R (G'.g0 2) = h1Sum R (G.g0 2) - h1Sum R (fun c ↦ y (sR0 2 c) ()) := by
    change h1Sum R (fun c ↦ G.g0 2 c + -y (sR0 2 c) ()) = _
    unfold h1Sum
    simp only [mul_add, Finset.sum_add_distrib, mul_neg, Finset.sum_neg_distrib]; abel
  have G0' := fun k a ↦ (G0 k a).add (hk0 k a)
  have hdg2' : U.d (h1Sum R (G'.g0 2)) = h1Sum R (fun c ↦ nuJ0Tot D 2 c - p1U R (xNu0 R 2 c)) -
      (p1U R (xP R * ah1 R) * G'.g1 1 - p1U R (yP R * ah1 R) * G'.g1 2) := by
    have hk2' : ∀ c, rm1KronDiff R G'.g1 2 c = p1U R (rm1XR0 R c) * G'.g1 1 - p1U R (rm1YR0 R c) * G'.g1 2 :=
      fun _ ↦ rfl
    dsimp only [U]
    rw [d_h1Sum]
    simp_rw [G'.d_g0, hk2']
    rw [← h1Sum_XR0, ← h1Sum_YR0]
    unfold h1Sum
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  have he0 : ∀ {v : U.A}, ULocSpec R 0 4 (-2) v → p1U R (eP1 R 0) * v = v := fun h ↦ h.left
  have hc1s : ULocSpec R 0 4 (-2) (I.T1 - h1Sum R (G'.g0 2)) := I.T1_spec.sub (H1 (G0' 2))
  have hc0s : ∀ a p, ULocSpec R (p0Base p) 4 (-3 - p0Deg p) (y (sP0 a p) ()) := fun a p ↦
    (hspec (sP0 a p)).cast_deg (by dsimp only [sRelDeg]; ring)
  let c1' : Fin 2 → U.A := fun k ↦ match k with
    | 0 => GN.c1 0 + y sP1 ()
    | 1 => I.T1 - h1Sum R (G'.g0 2)
  let c0' : Fin 3 → Fin 3 → U.A := fun k p ↦ match k with
    | 0 => GN.c0 0 p + y (sP0 0 p) ()
    | 1 => GN.c0 1 p + y (sP0 1 p) ()
    | 2 => I.T0 p
  have hc1' : ∀ k, ULocSpec R 0 4 (-2) (c1' k) := fun k ↦ by
    fin_cases k
    exacts [(C1 0).add (hspec sP1), hc1s]
  have hc0' : ∀ k p, ULocSpec R (p0Base p) 4 (-3 - p0Deg p) (c0' k p) := fun k p ↦ by
    fin_cases k
    exacts [(C0 0 p).add (hc0s 0 p), (C0 1 p).add (hc0s 1 p), I.T0_spec p]
  let GN' : SuccGammaNorm R D G' :=
    { κ := I.κ
      κ_mem := I.κ_spec.mem
      κ_cut := ⟨I.κ_spec.left, I.κ_spec.right⟩
      d_κ := I.d_κ
      g0_y := (hG0 1).trans I.A0_y
      g0_r := (hG0 2).trans I.A0_r
      c1 := c1'
      c0 := c0'
      c1_mem := fun k ↦ (hc1' k).mem
      c1_cut := fun k ↦ ⟨(hc1' k).left, (hc1' k).right⟩
      c0_mem := fun k p ↦ (hc0' k p).mem
      c0_cut := fun k p ↦ ⟨(hc0' k p).left, (hc0' k p).right⟩
      d_c1 := fun k ↦ by
        fin_cases k
        · have h := GN.d_c1 0
          change U.d (GN.c1 0 + y sP1 ()) = p1U R (xP R * ah1 R) * (G.g1 0 + y (sR1 0) ()) - succZP1 R D 0
          rw [show (0 : Fin 2).castSucc = (0 : Fin 3) from rfl] at h
          dsimp only [U] at hP1 ⊢
          rw [ud_add, h, hP1, mul_add]; abel
        · change U.d (I.T1 - h1Sum R (G'.g0 2)) = p1U R (xP R * ah1 R) * G'.g1 1 - succZP1 R D 1
          dsimp only [U] at hdg2' ⊢
          rw [ud_sub, hdg2', I.d_T1, hG1]; abel
      d_c0 := fun k p ↦ by
        fin_cases k
        · have h := GN.d_c0 0 p
          have h' := hP0 p
          rw [show x (sP0 0 p) () = 0 from by fin_cases p <;> rfl] at h'
          change (∑ b : Fin 3, p1U R (p0Delta R p b) * (GN.c0 0 b + y (sP0 0 b) ())) +
            (-(if p = 1 then p1U R (eP1 R 0) * (GN.c1 0 + y sP1 ()) else 0) -
              (if p = 0 then ∑ c : Fin 3, p1U R (rm1H1 R c) * (G.g0 0 c + -y (sR0 0 c) ()) else 0) +
              p1U R (rm1H0 R p) * (G.g1 0 + y (sR1 0) ())) +
            ((p0Deg p).negOnePow : ℤ) • U.d (GN.c0 0 p + y (sP0 0 p) ()) = succZP0 R D 0 p
          change (∑ b : Fin 3, p1U R (p0Delta R p b) * GN.c0 0 b) +
            (-(if p = 1 then p1U R (eP1 R 0) * GN.c1 0 else 0) -
              (if p = 0 then ∑ c : Fin 3, p1U R (rm1H1 R c) * G.g0 0 c else 0) +
              p1U R (rm1H0 R p) * G.g1 0) + ((p0Deg p).negOnePow : ℤ) • U.d (GN.c0 0 p) = _ at h
          change (∑ b : Fin 3, p1U R (p0Delta R p b) * y (sP0 0 b) ()) +
            (-(if p = 1 then p1U R (eP1 R 0) * y sP1 () else 0) +
              (if p = 0 then ∑ c : Fin 3, p1U R (rm1H1 R c) * y (sR0 0 c) () else 0) +
              p1U R (rm1H0 R p) * y (sR1 0) ()) + ((p0Deg p).negOnePow : ℤ) • U.d (y (sP0 0 p) ()) = 0 at h'
          refine Eq.trans ?_ ((congrArg₂ (· + ·) h h').trans (add_zero _))
          simp only [mul_add, Finset.sum_add_distrib, U, ud_add, smul_add, mul_neg, Finset.sum_neg_distrib]
          split_ifs <;> abel
        · have h := GN.d_c0 1 p
          have h' := hP0' p
          change (∑ b : Fin 3, p1U R (p0Delta R p b) * (GN.c0 1 b + y (sP0 1 b) ())) +
            (-(if p = 0 then p1U R (eP1 R 0) * (GN.c1 0 + y sP1 ()) else 0) +
              (if p = 1 then p1U R (eP1 R 0) * (I.T1 - h1Sum R (G'.g0 2)) else 0) -
              (if p = 0 then ∑ c : Fin 3, p1U R (rm1H1 R c) * (G.g0 1 c + -y (sR0 1 c) ()) else 0) -
              p1U R (rm1H0 R p) * (G.g1 1 + y (sR1 1) ())) +
            ((p0Deg p).negOnePow : ℤ) • U.d (GN.c0 1 p + y (sP0 1 p) ()) = succZP0 R D 1 p
          change (∑ b : Fin 3, p1U R (p0Delta R p b) * GN.c0 1 b) +
            (-(if p = 0 then p1U R (eP1 R 0) * GN.c1 0 else 0) +
              (if p = 1 then p1U R (eP1 R 0) * GN.c1 1 else 0) -
              (if p = 0 then ∑ c : Fin 3, p1U R (rm1H1 R c) * G.g0 1 c else 0) -
              p1U R (rm1H0 R p) * G.g1 1) + ((p0Deg p).negOnePow : ℤ) • U.d (GN.c0 1 p) = _ at h
          change (∑ b : Fin 3, p1U R (p0Delta R p b) * y (sP0 1 b) ()) +
            (-(if p = 0 then p1U R (eP1 R 0) * y sP1 () else 0) +
              (if p = 1 then h1Sum R (fun c ↦ y (sR0 2 c) ()) else 0) +
              (if p = 0 then ∑ c : Fin 3, p1U R (rm1H1 R c) * y (sR0 1 c) () else 0) -
              p1U R (rm1H0 R p) * y (sR1 1) ()) + ((p0Deg p).negOnePow : ℤ) • U.d (y (sP0 1 p) ()) = _ at h'
          have hx1 : x (sP0 1 p) () = -(if p = 1 then z else 0) := by
            fin_cases p
            exacts [neg_zero.symm, rfl, neg_zero.symm]
          rw [hx1] at h'
          have h'' := (add_eq_zero_iff_eq_neg.mpr h')
          rw [he0 hc1s, hG2]
          rw [he0 (C1 1)] at h
          refine Eq.trans ?_ ((congrArg₂ (· + ·) h h'').trans (add_zero _))
          simp only [mul_add, Finset.sum_add_distrib, U, ud_add, smul_add, mul_neg, Finset.sum_neg_distrib, z]
          split_ifs <;> abel
        · have h := I.d_T0 p
          change (∑ b : Fin 3, p1U R (p0Delta R p b) * I.T0 b) +
            (-(if p = 0 then p1U R (eP1 R 0) * (I.T1 - h1Sum R (G'.g0 2)) else 0) -
              (if p = 0 then h1Sum R (G'.g0 2) else 0) -
              (if p = 1 then h1Sum R (G'.g0 3) else 0) - p1U R (rm1H0 R p) * G'.g1 2) +
            ((p0Deg p).negOnePow : ℤ) • U.d (I.T0 p) = succZP0 R D 2 p
          rw [he0 hc1s, hG1, show G'.g0 3 = I.A0 from funext hG0, ← h]
          split_ifs <;> abel }
  exact ⟨G', GN', hG1, funext hG0, rfl, rfl⟩

end IntegralARC.ProjectiveLine
