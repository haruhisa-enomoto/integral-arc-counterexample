/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.SuccIota

/-! # Factorization map `j : R(-1) → R'` for the successor `ν'` comparison

Defines the 8-generator twisted complex `rm1Data : TwistCol.Data (p1Alg R withPin) Rm1Idx`
combining `P(-1)` and `R(-1)`, together with the strict `p1Alg`-level factorization morphism
`j = (rm1J1, rm1J0, rm1JX, rm1JY) : R(-1) → R'` into the `R'` summand of `p1SuccData`.

Main contents:
1. `Rm1Idx`, `rm1Delta`, `rm1Data`, and the 3-generator slices `rm1Delta0` (`R(-1)₀`) and
   `p0Delta` (`P(-1)₀`), plus the Kronecker maps `rm1XR0`, `rm1YR0` and `rm1XP`, `rm1YP`,
   `rm1XR`, `rm1YR`.
2. `rm1J1` (`R(-1)₁ → R'₁`, deg `0`), `rm1J0` (`R(-1)₀ → R'₀`, deg `0`),
   `rm1JX`, `rm1JY` (`R(-1)₀ → R'₁`, deg `-1`), their `HasSpec` and vertex-support lemmas,
   and their exact Maurer–Cartan / chain-map / homotopy differential equations.
3. The strict `R(-1) → P(-1)` maps `rm1Iota1`, `rm1Iota01`, `rm1Iota00` (with zero Kronecker
   homotopies) and exact factorizations matching `succIota1`, `succIota01`, `succIota00`,
   `succIotaRX`, `succIotaR0`, and `succIotaRY` on the nose in `SMat`.
4. The strict `R(-1) → P(-1)` maps `rm1H1`, `rm1H0` and explicit chain homotopies
   `rm1HDiff1` (deg `-1`) and `rm1HDiff0` (deg `-2`) in `SMat` witnessing the exact identities
   relating `h(-1) ∘ j` to `succH1` and `succH0` over `p1Alg R withPin`.
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift IntegralARC.Kernel
open scoped BigOperators

/-! ## Section 1: The 8-generator twisted complex `P(-1) ⊕ R(-1)` -/

/-- The 8 generators of `P(-1)` and `R(-1)` in `TwistCol`. -/
inductive Rm1Idx : Type
  | p0x | p0y | p0r | p1
  | r0x | r0y | r0r | r1
  deriving DecidableEq

namespace Rm1Idx

/-- Complete list of the 8 generators. -/
def all : List Rm1Idx :=
  [.p0x, .p0y, .p0r, .p1, .r0x, .r0y, .r0r, .r1]

theorem nodup_all : all.Nodup := by decide

theorem mem_all (i : Rm1Idx) : i ∈ all := by cases i <;> decide

instance : Fintype Rm1Idx := Fintype.ofList all mem_all

/-- Target vertex `v ∈ Fin 8` (`0 = P₀, 1 = P₁, 2 = R₀, 3 = R₁`). -/
@[reducible] def vert : Rm1Idx → Fin 8
  | .p0x | .p0y | .p0r => 0
  | .p1 => 1
  | .r0x | .r0y | .r0r => 2
  | .r1 => 3

/-- Underlying vertex `base ∈ Fin 8` of `p1Alg`. -/
@[reducible] def base : Rm1Idx → Fin 8
  | .p0x | .p0y | .p1 => 0
  | .p0r => 1
  | .r0x | .r0y | .r1 => 2
  | .r0r => 3

/-- Cohomological degree of each generator in `TwistCol`. -/
@[reducible] def deg : Rm1Idx → ℤ
  | .p0r | .r0r => -1
  | _ => 0

/-- Strict weight function (`δ j i ≠ 0 → wt j < wt i`). -/
@[reducible] def wt : Rm1Idx → ℕ
  | .p0r | .r0r => 1
  | _ => 0

theorem wt_le_one (i : Rm1Idx) : i.wt ≤ 1 := by cases i <;> simp [wt]

end Rm1Idx

section Rm1Data

variable (R : Type) [CommRing R]

/-- Embedding of `Fin 3` into the `R(-1)₀` generators of `Rm1Idx`. -/
@[reducible] def rm1Idx0 : Fin 3 → Rm1Idx
  | 0 => .r0x
  | 1 => .r0y
  | 2 => .r0r

/-- Embedding of `Fin 3` into the `P(-1)₀` generators of `SuccIdx`. -/
@[reducible] def p0Idx : Fin 3 → SuccIdx
  | 0 => .p0x
  | 1 => .p0y
  | 2 => .p0r

/-- Underlying `Fin 8` vertex of `R(-1)₀` generator `a : Fin 3`. -/
@[reducible] def rm1Base0 (a : Fin 3) : Fin 8 :=
  match a.1 with
  | 0 | 1 => 2
  | _ => 3

/-- Cohomological degree of `R(-1)₀` generator `a : Fin 3`. -/
@[reducible] def rm1Deg0 (a : Fin 3) : ℤ :=
  match a.1 with
  | 0 | 1 => 0
  | _ => -1

/-- Underlying `Fin 8` vertex of `P(-1)₀` generator `p : Fin 3`. -/
@[reducible] def p0Base (p : Fin 3) : Fin 8 :=
  match p.1 with
  | 0 | 1 => 0
  | _ => 1

/-- Cohomological degree of `P(-1)₀` generator `p : Fin 3`. -/
@[reducible] def p0Deg (p : Fin 3) : ℤ :=
  match p.1 with
  | 0 | 1 => 0
  | _ => -1

/-- Internal differential matrix of `R(-1)₀` (`δ r0x r0r = yR`, `δ r0y r0r = -xR`). -/
def rm1Delta0 {withPin : Bool} (a b : Fin 3) : pathAlgebra R (P1V withPin) :=
  match a.1, b.1 with
  | 0, 2 => yR R
  | 1, 2 => -xR R
  | _, _ => 0

/-- Internal differential matrix of `P(-1)₀` (`δ p0x p0r = yP`, `δ p0y p0r = -xP`). -/
def p0Delta {withPin : Bool} (p q : Fin 3) : pathAlgebra R (P1V withPin) :=
  match p.1, q.1 with
  | 0, 2 => yP R
  | 1, 2 => -xP R
  | _, _ => 0

/-- Kronecker map `x_{R(-1)} : r0x → r1` (row vector indexed by `R(-1)₀`). -/
def rm1XR0 {withPin : Bool} (a : Fin 3) : pathAlgebra R (P1V withPin) :=
  if a.1 = 0 then eP1 R 2 else 0

/-- Kronecker map `y_{R(-1)} : r0y → r1` (row vector indexed by `R(-1)₀`). -/
def rm1YR0 {withPin : Bool} (a : Fin 3) : pathAlgebra R (P1V withPin) :=
  if a.1 = 1 then eP1 R 2 else 0

/-- Internal differential matrix of `rm1Data` over `p1Alg R withPin`. -/
def rm1Delta (withPin : Bool) (j i : Rm1Idx) : pathAlgebra R (P1V withPin) :=
  match j, i with
  | .p0x, .p0r => yP R
  | .p0y, .p0r => -xP R
  | .r0x, .r0r => yR R
  | .r0y, .r0r => -xR R
  | _, _ => 0

theorem rm1Delta_wt (withPin : Bool) (j i : Rm1Idx) (h : rm1Delta R withPin j i ≠ 0) :
    j.wt < i.wt := by
  unfold rm1Delta at h
  split at h
  all_goals first | exact (h rfl).elim | simp [Rm1Idx.wt]

theorem rm1Delta_spec (withPin : Bool) (j i : Rm1Idx) :
    HasSpec R (P1V.of withPin j.base) (P1V.of withPin i.base) (i.deg - j.deg + 1)
      (rm1Delta R withPin j i) := by
  unfold rm1Delta
  split
  · exact (c0_yP R).spec
  · exact (c0_xP R).spec.neg
  · exact (c0_yR R).spec
  · exact (c0_xR R).spec.neg
  · exact HasSpec.zero R

theorem rm1Delta_closed (withPin : Bool) (j i : Rm1Idx) :
    dP1 R (rm1Delta R withPin j i) = 0 := by
  unfold rm1Delta
  split
  · exact (c0_yP R).closed
  · exact (c0_xP R).neg.closed
  · exact (c0_yR R).closed
  · exact (c0_xR R).neg.closed
  · exact map_zero _

theorem rm1Delta_mul_zero (withPin : Bool) (j i l : Rm1Idx) :
    rm1Delta R withPin j i * rm1Delta R withPin i l = 0 := by
  by_cases h1 : rm1Delta R withPin j i = 0
  · rw [h1, zero_mul]
  · by_cases h2 : rm1Delta R withPin i l = 0
    · rw [h2, mul_zero]
    · have := rm1Delta_wt R withPin j i h1
      have := rm1Delta_wt R withPin i l h2
      have := j.wt_le_one; have := i.wt_le_one; have := l.wt_le_one
      omega

/-- The 8-generator `TwistCol.Data` for `P(-1) ⊕ R(-1)` over `p1Alg R withPin`. -/
def rm1Data (withPin : Bool) : TwistCol.Data (p1Alg R withPin) Rm1Idx where
  deg := Rm1Idx.deg
  f i := eP1 R i.base
  f_mem i := eP1_mem R i.base
  f_idem i := eP1_idem R i.base
  f_d i := eP1_d R i.base
  δ := rm1Delta R withPin
  δ_mem j i := (rm1Delta_spec R withPin j i).deg
  δ_left j i := (rm1Delta_spec R withPin j i).left
  δ_right j i := (rm1Delta_spec R withPin j i).right
  mc j l := by
    change ∑ i, rm1Delta R withPin j i * rm1Delta R withPin i l +
      ((j.deg).negOnePow : ℤ) • dP1 R (rm1Delta R withPin j l) = 0
    simp [rm1Delta_mul_zero, rm1Delta_closed]

/-- Kronecker endomorphisms on `rm1Data`. -/
def rm1XP {withPin : Bool} : TwistEnd.Mat (rm1Data R withPin) :=
  TwistEnd.single (rm1Data R withPin) .p0x .p1 (eP1 R 0)

def rm1YP {withPin : Bool} : TwistEnd.Mat (rm1Data R withPin) :=
  TwistEnd.single (rm1Data R withPin) .p0y .p1 (eP1 R 0)

def rm1XR {withPin : Bool} : TwistEnd.Mat (rm1Data R withPin) :=
  TwistEnd.single (rm1Data R withPin) .r0x .r1 (eP1 R 2)

def rm1YR {withPin : Bool} : TwistEnd.Mat (rm1Data R withPin) :=
  TwistEnd.single (rm1Data R withPin) .r0y .r1 (eP1 R 2)

end Rm1Data

/-! ## Section 2: Summation helpers for `SuccIdx` -/

section SumHelpers

variable (R : Type) [CommRing R] {withPin : Bool}

private lemma sum_succIdx {M : Type*} [AddCommMonoid M] (f : SuccIdx → M) :
    ∑ l : SuccIdx, f l =
      f .p0x + f .p0y + f .p0r + f .p1 +
      f (.r0a 0) + f (.r0a 1) + f (.r0b 0) + f (.r0b 1) +
        f (.r0c 0) + f (.r0c 1) + f (.r0c 2) + f .r0q +
      f (.r1a 0) + f (.r1a 1) + f (.r1a 2) + f (.r1b 0) + f (.r1b 1) + f (.r1b 2) +
        f (.r1c 0) + f (.r1c 1) + f (.r1c 2) + f (.r1c 3) + f .r1q +
      f .e + f .h + f .q0 + f .q1r + f .q1x + f .q1y := by
  change (SuccIdx.all.toFinset).sum f = _
  rw [List.sum_toFinset _ SuccIdx.nodup_all]
  simp only [SuccIdx.all, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    add_assoc]

private lemma sum_mul_p1SuccDelta (f : SuccIdx → pathAlgebra R (P1V withPin)) (i : SuccIdx) :
    ∑ l : SuccIdx, f l * p1SuccDelta R withPin l i =
      match i with
      | .p0r => f .p0x * yP R + f .p0y * -xP R
      | .r0q => (f (.r0a 0) * (at_ R * aq0 R 1) + f (.r0a 1) * (at_ R * aq0 R 2)) +
                (f (.r0b 0) * (at_ R * aq1 R 0) + f (.r0b 1) * (at_ R * aq1 R 1)) +
                (f (.r0c 0) * -(at_ R * aV R 1) + f (.r0c 1) * -(at_ R * aV R 2) +
                 f (.r0c 2) * -(at_ R * aV R 3))
      | .r1q => (f (.r1a 0) * (at_ R * aq0 R 0 * yQ R) + f (.r1a 1) * (at_ R * aq0 R 1 * yQ R) +
                 f (.r1a 2) * (at_ R * aq0 R 2 * yQ R)) +
                (f (.r1b 0) * (at_ R * aq1 R 0 * xQ R) + f (.r1b 1) * (at_ R * aq1 R 1 * xQ R) +
                 f (.r1b 2) * (at_ R * aq1 R 2 * xQ R)) +
                (f (.r1c 0) * -(at_ R * aV R 0 * yQ R) + f (.r1c 1) * -(at_ R * aV R 1 * yQ R) +
                 f (.r1c 2) * -(at_ R * aV R 2 * yQ R) + f (.r1c 3) * -(at_ R * aV R 3 * yQ R))
      | .q1x => f .q1r * yQ R
      | .q1y => f .q1r * -xQ R
      | _ => 0 := by
  rw [sum_succIdx]
  cases i <;>
    simp only [p1SuccDelta, mul_zero, add_zero, zero_add, Fin.reduceSucc, Fin.reduceCastSucc] <;>
    abel

private lemma sum_mul_sSingle_row (f : SuccIdx → pathAlgebra R (P1V withPin))
    {a b : SuccIdx} {va vb : P1V withPin} {q : ℤ} {x : pathAlgebra R (P1V withPin)}
    (hx : HasSpec R va vb q x)
    (hva : va = P1V.of withPin a.base := by rfl)
    (hvb : vb = P1V.of withPin b.base := by rfl) (i : SuccIdx) :
    ∑ l : SuccIdx, f l * sVal R (sSingle R a b x) l i =
      if i = b then f a * x else 0 := by
  subst hva hvb
  rw [Finset.sum_eq_single a (fun l _ hl ↦ by
    rw [val_sSingle_spec R hx, ite_eq_right (fun ⟨h, _⟩ ↦ hl h), mul_zero]) (by simp),
    val_sSingle_spec R hx]
  by_cases hib : i = b
  · subst hib; simp only [and_self, ↓reduceIte]
  · simp only [hib, and_false, ↓reduceIte, mul_zero]

private lemma sum_mul_succXR (f : SuccIdx → pathAlgebra R (P1V withPin))
    (hf : ∀ l, f l * eP1 R l.base = f l) (i : SuccIdx) :
    ∑ l : SuccIdx, f l * sVal R (succXR R) l i =
      match i with
      | .r1a 0 => f (.r0a 0)
      | .r1a 1 => f (.r0a 1)
      | .r1b 0 => f (.r0b 0)
      | .r1b 1 => f (.r0b 1)
      | .r1c 0 => f (.r0c 0)
      | .r1c 1 => f (.r0c 1)
      | .r1c 2 => f (.r0c 2)
      | .r1q => f (.r0a 0) * (at_ R * aq0R R 0) + f (.r0a 1) * (at_ R * aq0R R 1) +
                f (.r0c 0) * -(at_ R * aVR R 0) + f (.r0c 1) * -(at_ R * aVR R 1) +
                f (.r0c 2) * -(at_ R * aVR R 2) + f .r0q * xQ R
      | _ => 0 := by
  have h4 := hs_eP1 (withPin := withPin) R 4
  have ha0 : HasSpec (withPin := withPin) R 4 7 (-1) (at_ R * aq0R R 0) :=
    (c0_t R).spec.mul (HasSpec.ofLabel R (.qR 0 0) rfl)
  have ha1 : HasSpec (withPin := withPin) R 4 7 (-1) (at_ R * aq0R R 1) :=
    (c0_t R).spec.mul (HasSpec.ofLabel R (.qR 0 1) rfl)
  have hc0 : HasSpec (withPin := withPin) R 4 7 (-1) (-(at_ R * aVR R 0)) :=
    ((c0_t R).spec.mul (HasSpec.ofLabel R (.vzR 0 0) rfl)).neg
  have hc1 : HasSpec (withPin := withPin) R 4 7 (-1) (-(at_ R * aVR R 1)) :=
    ((c0_t R).spec.mul (HasSpec.ofLabel R (.vzR 0 1) rfl)).neg
  have hc2 : HasSpec (withPin := withPin) R 4 7 (-1) (-(at_ R * aVR R 2)) :=
    ((c0_t R).spec.mul (HasSpec.ofLabel R (.vzR 0 2) rfl)).neg
  unfold succXR
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, Fin.isValue, Fin.reduceCastSucc, sVal_add,
    mul_add, Finset.sum_add_distrib]
  rw [sum_mul_sSingle_row R f h4, sum_mul_sSingle_row R f h4,
    sum_mul_sSingle_row R f h4, sum_mul_sSingle_row R f h4,
    sum_mul_sSingle_row R f h4, sum_mul_sSingle_row R f h4, sum_mul_sSingle_row R f h4,
    sum_mul_sSingle_row R f (c0_xQ R).spec,
    sum_mul_sSingle_row R f ha0, sum_mul_sSingle_row R f ha1,
    sum_mul_sSingle_row R f hc0, sum_mul_sSingle_row R f hc1, sum_mul_sSingle_row R f hc2]
  cases i with
  | r1a k | r1b k =>
    fin_cases k <;>
      simp only [reduceCtorEq, SuccIdx.r1a.injEq, SuccIdx.r1b.injEq, Fin.isValue, Fin.zero_eta,
        Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte, add_zero, zero_add] <;>
      first | exact hf _ | rfl
  | r1c k =>
    fin_cases k <;>
      simp only [reduceCtorEq, SuccIdx.r1c.injEq, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte, add_zero, zero_add] <;>
      first | exact hf _ | rfl
  | r1q =>
    simp only [reduceCtorEq, ↓reduceIte, add_zero, zero_add]; abel
  | _ =>
    simp only [reduceCtorEq, ↓reduceIte, add_zero]

private lemma sum_mul_succYR (f : SuccIdx → pathAlgebra R (P1V withPin))
    (hf : ∀ l, f l * eP1 R l.base = f l) (i : SuccIdx) :
    ∑ l : SuccIdx, f l * sVal R (succYR R) l i =
      match i with
      | .r1a 1 => f (.r0a 0)
      | .r1a 2 => f (.r0a 1)
      | .r1b 1 => f (.r0b 0)
      | .r1b 2 => f (.r0b 1)
      | .r1c 1 => f (.r0c 0)
      | .r1c 2 => f (.r0c 1)
      | .r1c 3 => f (.r0c 2)
      | .r1q => f (.r0b 0) * -(at_ R * aq1R R 0) + f (.r0b 1) * -(at_ R * aq1R R 1) +
                f .r0q * yQ R
      | _ => 0 := by
  have h4 := hs_eP1 (withPin := withPin) R 4
  have hb0 : HasSpec (withPin := withPin) R 4 7 (-1) (-(at_ R * aq1R R 0)) :=
    ((c0_t R).spec.mul (HasSpec.ofLabel R (.qR 1 0) rfl)).neg
  have hb1 : HasSpec (withPin := withPin) R 4 7 (-1) (-(at_ R * aq1R R 1)) :=
    ((c0_t R).spec.mul (HasSpec.ofLabel R (.qR 1 1) rfl)).neg
  unfold succYR
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, Fin.isValue, Fin.reduceSucc, sVal_add,
    mul_add, Finset.sum_add_distrib]
  rw [sum_mul_sSingle_row R f h4, sum_mul_sSingle_row R f h4,
    sum_mul_sSingle_row R f h4, sum_mul_sSingle_row R f h4,
    sum_mul_sSingle_row R f h4, sum_mul_sSingle_row R f h4, sum_mul_sSingle_row R f h4,
    sum_mul_sSingle_row R f (c0_yQ R).spec,
    sum_mul_sSingle_row R f hb0, sum_mul_sSingle_row R f hb1]
  cases i with
  | r1a k | r1b k =>
    fin_cases k <;>
      simp only [reduceCtorEq, SuccIdx.r1a.injEq, SuccIdx.r1b.injEq, Fin.isValue, Fin.zero_eta,
        Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte, add_zero, zero_add] <;>
      first | exact hf _ | rfl
  | r1c k =>
    fin_cases k <;>
      simp only [reduceCtorEq, SuccIdx.r1c.injEq, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte, add_zero, zero_add] <;>
      first | exact hf _ | rfl
  | r1q =>
    simp only [reduceCtorEq, ↓reduceIte, add_zero, zero_add]; abel
  | _ =>
    simp only [reduceCtorEq, ↓reduceIte, add_zero]

private lemma np0 : ((0 : ℤ).negOnePow : ℤ) = 1 := by decide
private lemma npm1 : ((-1 : ℤ).negOnePow : ℤ) = -1 := by decide
private lemma npm2 : ((-2 : ℤ).negOnePow : ℤ) = 1 := by decide

end SumHelpers

/-! ## Section 3: The factorization map `j = (rm1J1, rm1J0, rm1JX, rm1JY)` -/

section Rm1JMap

variable (R : Type) [CommRing R] {withPin : Bool}

/-- The `.r1q` entry of `rm1J1` (`7 ⟶ 2`, deg `-1`). -/
def rm1J1_r1q : pathAlgebra R (P1V withPin) :=
  xR R * ar2 R * yQ R + tele3 R (ab R) (abR R) (at_ R) (aq1 R) (aq1R R)

lemma hs_rm1J1_r1q : HasSpec (withPin := withPin) R 2 7 (-1) (rm1J1_r1q R) :=
  (((c0_xR R).spec.mul (HasSpec.ofLabel R .rel2 rfl)).mul (c0_yQ R).spec).add (hs_tele3_bq1 R)

lemma dP1_rm1J1_r1q :
    dP1 (withPin := withPin) R (rm1J1_r1q R) =
      xR R * dot3 R (aa R) (at_ R) (aq0 R) * yQ R +
      yR R * dot3 R (ab R) (at_ R) (aq1 R) * xQ R -
      xR R * dot4 R (ac R) (at_ R) (aV R) * yQ R := by
  unfold rm1J1_r1q
  rw [map_add,
    dP1_mul_right_closed R ((c0_xR R).spec.mul (HasSpec.ofLabel R .rel2 rfl)) (c0_yQ R).closed,
    dP1_mul_deg0 R (c0_xR R).spec (c0_xR R).closed, dP1_ar2, dP1_tele3_bq1]
  simp only [add_mul, sub_mul, mul_add, mul_sub, mul_assoc]
  abel

/-- Degree-`0` chain map `j₁ : R(-1)₁ → R'₁` (`r1` row to `SuccIdx` column). -/
def rm1J1 : SuccIdx → pathAlgebra R (P1V withPin)
  | .r1a k => xR R * aa R k
  | .r1b k => yR R * ab R k
  | .r1c k => xR R * ac R k
  | .r1q => rm1J1_r1q R
  | _ => 0

theorem rm1J1_spec (i : SuccIdx) :
    HasSpec R (P1V.of withPin 2) (P1V.of withPin i.base) i.deg (rm1J1 R i) := by
  cases i with
  | r1a k => exact ((c0_xR R).mul (c0_aa R k)).spec
  | r1b k => exact ((c0_yR R).mul (c0_ab R k)).spec
  | r1c k => exact ((c0_xR R).mul (c0_ac R k)).spec
  | r1q => exact hs_rm1J1_r1q R
  | _ => exact HasSpec.zero R

theorem rm1J1_vert (i : SuccIdx) (h : i.vert ≠ 3) : rm1J1 (withPin := withPin) R i = 0 := by
  cases i <;> first | rfl | exact (h rfl).elim

theorem d_rm1J1 (i : SuccIdx) :
    dP1 (withPin := withPin) R (rm1J1 R i) =
      ∑ l : SuccIdx, rm1J1 R l * p1SuccDelta R withPin l i := by
  rw [sum_mul_p1SuccDelta]
  cases i with
  | r1a k => exact ((c0_xR R).mul (c0_aa R k)).closed
  | r1b k => exact ((c0_yR R).mul (c0_ab R k)).closed
  | r1c k => exact ((c0_xR R).mul (c0_ac R k)).closed
  | r1q =>
    simp only [rm1J1, dP1_rm1J1_r1q, dot3, dot4, add_mul, sub_mul, mul_add, mul_sub, mul_neg,
      mul_assoc]
    abel
  | _ => simp [rm1J1]

/-- The `(r0x, .r0q)` entry of `rm1J0` (`6 ⟶ 2`, deg `-1`). -/
def rm1J0_r0q_x : pathAlgebra R (P1V withPin) :=
  yR R * ar2 R -
  aaR R 0 * at_ R * aq0 R 0 +
  aaR R 1 * at_ R * aq0 R 1 +
  aaR R 2 * at_ R * aq0 R 2 +
  acR R 0 * at_ R * aV R 0 -
  acR R 1 * at_ R * aV R 1 -
  acR R 2 * at_ R * aV R 2 -
  acR R 3 * at_ R * aV R 3

lemma hs_rm1J0_r0q_x : HasSpec (withPin := withPin) R 2 6 (-1) (rm1J0_r0q_x R) := by
  unfold rm1J0_r0q_x
  exact (((((((((c0_yR R).spec.mul (HasSpec.ofLabel R .rel2 rfl)).sub
    (((HasSpec.ofLabel R (.abvR 0 0) rfl).mul (c0_t R).spec).mul (c0_aq0 R 0).spec)).add
    (((HasSpec.ofLabel R (.abvR 0 1) rfl).mul (c0_t R).spec).mul (c0_aq0 R 1).spec)).add
    (((HasSpec.ofLabel R (.abvR 0 2) rfl).mul (c0_t R).spec).mul (c0_aq0 R 2).spec)).add
    (((HasSpec.ofLabel R (.cR 0) rfl).mul (c0_t R).spec).mul (c0_aV R 0).spec)).sub
    (((HasSpec.ofLabel R (.cR 1) rfl).mul (c0_t R).spec).mul (c0_aV R 1).spec)).sub
    (((HasSpec.ofLabel R (.cR 2) rfl).mul (c0_t R).spec).mul (c0_aV R 2).spec)).sub
    (((HasSpec.ofLabel R (.cR 3) rfl).mul (c0_t R).spec).mul (c0_aV R 3).spec))

lemma dP1_rm1J0_r0q_x :
    dP1 (withPin := withPin) R (rm1J0_r0q_x R) =
      yR R * ab R 2 * at_ R * aq1 R 2 +
      xR R * aa R 0 * at_ R * aq0 R 1 +
      xR R * aa R 1 * at_ R * aq0 R 2 +
      yR R * ab R 0 * at_ R * aq1 R 0 +
      yR R * ab R 1 * at_ R * aq1 R 1 -
      xR R * ac R 0 * at_ R * aV R 1 -
      xR R * ac R 1 * at_ R * aV R 2 -
      xR R * ac R 2 * at_ R * aV R 3 := by
  unfold rm1J0_r0q_x
  simp only [map_add, map_sub]
  rw [dP1_mul_deg0 R (c0_yR R).spec (c0_yR R).closed, dP1_ar2,
    dP1_t_c0 R (HasSpec.ofLabel R (.abvR 0 0) rfl) (c0_aq0 R 0),
    dP1_t_c0 R (HasSpec.ofLabel R (.abvR 0 1) rfl) (c0_aq0 R 1),
    dP1_t_c0 R (HasSpec.ofLabel R (.abvR 0 2) rfl) (c0_aq0 R 2),
    dP1_t_c0 R (HasSpec.ofLabel R (.cR 0) rfl) (c0_aV R 0),
    dP1_t_c0 R (HasSpec.ofLabel R (.cR 1) rfl) (c0_aV R 1),
    dP1_t_c0 R (HasSpec.ofLabel R (.cR 2) rfl) (c0_aV R 2),
    dP1_t_c0 R (HasSpec.ofLabel R (.cR 3) rfl) (c0_aV R 3),
    dP1_pA, dP1_pA, dP1_pA, dP1_pA, dP1_pA, dP1_pA, dP1_pA]
  simp only [p1LabelBoundary, dot3, dot4, add_mul, sub_mul, mul_add, mul_sub, mul_assoc]
  abel

/-- Degree-`0` chain map `j₀ : R(-1)₀ → R'₀` (`0 = r0x, 1 = r0y, 2 = r0r`). -/
def rm1J0 (a : Fin 3) (i : SuccIdx) : pathAlgebra R (P1V withPin) :=
  match a.1, i with
  | 0, .r0a k => xR R * aa R k.castSucc
  | 0, .r0b k => yR R * ab R k.castSucc
  | 0, .r0c k => xR R * ac R k.castSucc
  | 0, .r0q => rm1J0_r0q_x R
  | 1, .r0q => -(abR R 3 * at_ R * aq1 R 2)
  | 2, .r0q => -(ab R 2 * at_ R * aq1 R 2)
  | _, _ => 0

theorem rm1J0_spec (a : Fin 3) (i : SuccIdx) :
    HasSpec R (P1V.of withPin (rm1Base0 a)) (P1V.of withPin i.base) (i.deg - rm1Deg0 a)
      (rm1J0 R a i) := by
  cases i with
  | r0a k =>
    fin_cases a
    · exact ((c0_xR R).mul (c0_aa R k.castSucc)).spec
    · exact HasSpec.zero R
    · exact HasSpec.zero R
  | r0b k =>
    fin_cases a
    · exact ((c0_yR R).mul (c0_ab R k.castSucc)).spec
    · exact HasSpec.zero R
    · exact HasSpec.zero R
  | r0c k =>
    fin_cases a
    · exact ((c0_xR R).mul (c0_ac R k.castSucc)).spec
    · exact HasSpec.zero R
    · exact HasSpec.zero R
  | r0q =>
    fin_cases a
    · exact hs_rm1J0_r0q_x R
    · exact (((HasSpec.ofLabel R (.abvR 1 3) rfl).mul (c0_t R).spec).mul (c0_aq1 R 2).spec).neg
    · exact (((c0_ab R 2).mul (c0_t R)).mul (c0_aq1 R 2)).spec.neg
  | _ => fin_cases a <;> exact HasSpec.zero R

theorem rm1J0_vert (a : Fin 3) (i : SuccIdx) (h : i.vert ≠ 2) :
    rm1J0 (withPin := withPin) R a i = 0 := by
  cases i with
  | r0a _ | r0b _ | r0c _ | r0q => exact (h rfl).elim
  | _ => fin_cases a <;> rfl

theorem d_rm1J0 (a : Fin 3) (i : SuccIdx) :
    (∑ b : Fin 3, rm1Delta0 R a b * rm1J0 R b i) +
      ((rm1Deg0 a).negOnePow : ℤ) • dP1 (withPin := withPin) R (rm1J0 R a i) =
    ∑ l : SuccIdx, rm1J0 R a l * p1SuccDelta R withPin l i := by
  rw [sum_mul_p1SuccDelta]
  have hb3 : dP1 (withPin := withPin) R (-(abR R 3 * at_ R * aq1 R 2)) =
      -(xR R * ab R 2 * at_ R * aq1 R 2) := by
    rw [map_neg, dP1_t_c0 R (HasSpec.ofLabel R (.abvR 1 3) rfl) (c0_aq1 R 2), dP1_pA]
    rfl
  cases i with
  | r0q =>
    fin_cases a <;> (
      simp only [Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
        rm1Delta0, rm1Deg0, rm1J0, np0, npm1, one_smul, neg_one_zsmul, zero_mul, add_zero,
        zero_add, Fin.reduceCastSucc]
      simp only [dP1_rm1J0_r0q_x, hb3, (((c0_ab R 2).mul (c0_t R)).mul (c0_aq1 R 2)).neg.closed,
        neg_zero] <;>
      simp only [mul_neg, neg_mul, neg_neg, mul_assoc] <;>
      abel)
  | r0a k =>
    fin_cases a <;>
      simp [Fin.sum_univ_three, rm1Delta0, rm1Deg0, rm1J0, ((c0_xR R).mul (c0_aa R _)).closed]
  | r0b k =>
    fin_cases a <;>
      simp [Fin.sum_univ_three, rm1Delta0, rm1Deg0, rm1J0, ((c0_yR R).mul (c0_ab R _)).closed]
  | r0c k =>
    fin_cases a <;>
      simp [Fin.sum_univ_three, rm1Delta0, rm1Deg0, rm1J0, ((c0_xR R).mul (c0_ac R _)).closed]
  | _ =>
    fin_cases a <;> simp [Fin.sum_univ_three, rm1Delta0, rm1Deg0, rm1J0]

/-- Degree-`-1` Kronecker homotopy `j_X : R(-1)₀ → R'₁` (`d j_X = j₀ x_{R'} - x_{R(-1)} j₁`). -/
def rm1JX (a : Fin 3) (i : SuccIdx) : pathAlgebra R (P1V withPin) :=
  match a.1, i with
  | 0, .r1a 2 => -aaR R 3
  | 0, .r1c 3 => -acR R 4
  | 0, .r1q => pA R .rel2S rfl
  | 1, .r1b 2 => -abR R 3
  | 2, .r1b 2 => -ab R 2
  | _, _ => 0

theorem rm1JX_spec (a : Fin 3) (i : SuccIdx) :
    HasSpec R (P1V.of withPin (rm1Base0 a)) (P1V.of withPin i.base) (-1 + i.deg - rm1Deg0 a)
      (rm1JX R a i) := by
  fin_cases a <;> cases i with
  | r1a k | r1b k =>
    fin_cases k <;> dsimp only [rm1JX, rm1Base0, rm1Deg0, SuccIdx.base, SuccIdx.deg] <;> first
      | exact HasSpec.zero R
      | exact (HasSpec.ofLabel R (.abvR 0 3) rfl).neg
      | exact (HasSpec.ofLabel R (.abvR 1 3) rfl).neg
      | exact (c0_ab R 2).spec.neg
  | r1c k =>
    fin_cases k <;> dsimp only [rm1JX, rm1Base0, rm1Deg0, SuccIdx.base, SuccIdx.deg] <;> first
      | exact HasSpec.zero R
      | exact (HasSpec.ofLabel R (.cR 4) rfl).neg
  | r1q =>
    dsimp only [rm1JX, rm1Base0, rm1Deg0, SuccIdx.base, SuccIdx.deg]
    first | exact HasSpec.zero R | exact HasSpec.ofLabel R .rel2S rfl
  | _ => exact HasSpec.zero R

theorem rm1JX_vert (a : Fin 3) (i : SuccIdx) (h : i.vert ≠ 3) :
    rm1JX (withPin := withPin) R a i = 0 := by
  fin_cases a <;> cases i with
  | r1a _ | r1b _ | r1c _ | r1q => exact (h rfl).elim
  | _ => rfl

private lemma d_rm1JX_r1q_0 :
    dP1 (withPin := withPin) R (pA R .rel2S rfl) +
      ((-aaR R 3) * (at_ R * aq0 R 2 * yQ R) + (-acR R 4) * -(at_ R * aV R 3 * yQ R)) =
    xR R * aa R 0 * (at_ R * aq0R R 0) + xR R * aa R 1 * (at_ R * aq0R R 1) +
      xR R * ac R 0 * -(at_ R * aVR R 0) + xR R * ac R 1 * -(at_ R * aVR R 1) +
      xR R * ac R 2 * -(at_ R * aVR R 2) + rm1J0_r0q_x R * xQ R - rm1J1_r1q R := by
  rw [dP1_ar2S]
  unfold rm1J0_r0q_x rm1J1_r1q tele3 tele4
  simp only [add_mul, sub_mul, mul_add, mul_sub, mul_neg, neg_mul, neg_neg, mul_assoc]
  abel

theorem d_rm1JX (a : Fin 3) (i : SuccIdx) :
    (∑ b : Fin 3, rm1Delta0 R a b * rm1JX R b i) +
      ((rm1Deg0 a).negOnePow : ℤ) • dP1 (withPin := withPin) R (rm1JX R a i) +
      (∑ l : SuccIdx, rm1JX R a l * p1SuccDelta R withPin l i) =
    (∑ l : SuccIdx, rm1J0 R a l * sVal R (succXR R) l i) - rm1XR0 R a * rm1J1 R i := by
  rw [sum_mul_p1SuccDelta, sum_mul_succXR R (rm1J0 R a) (fun l ↦ (rm1J0_spec R a l).right)]
  have he2 : ∀ x : SuccIdx, eP1 (withPin := withPin) R 2 * rm1J1 R x = rm1J1 R x :=
    fun x ↦ (rm1J1_spec R x).left
  fin_cases a <;> (
    simp only [Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      rm1Delta0, rm1Deg0, rm1XR0, ↓reduceIte, np0, npm1, one_smul, neg_one_zsmul,
      zero_mul, add_zero, zero_add, sub_zero, he2]
    cases i with
    | r1a k | r1b k =>
      fin_cases k <;>
        simp [rm1JX, rm1J0, rm1J1, dP1_pA, p1LabelBoundary, (c0_ab R 2).closed] <;> abel
    | r1c k =>
      fin_cases k <;>
        simp [rm1JX, rm1J0, rm1J1, dP1_pA, p1LabelBoundary] <;> abel
    | r1q =>
      simp only [rm1JX, rm1J0, rm1J1, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
        Fin.reduceCastSucc, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte,
        map_zero, zero_mul, mul_zero, zero_add, add_zero, zero_sub, sub_zero, neg_zero]
      first | exact d_rm1JX_r1q_0 R | simp only [mul_neg, neg_mul, mul_assoc]
    | _ =>
      simp [rm1JX, rm1J0, rm1J1])

/-- Degree-`-1` Kronecker homotopy `j_Y : R(-1)₀ → R'₁` (`d j_Y = j₀ y_{R'} - y_{R(-1)} j₁`). -/
def rm1JY (a : Fin 3) (i : SuccIdx) : pathAlgebra R (P1V withPin) :=
  match a.1, i with
  | 0, .r1a 0 => -aaR R 0
  | 0, .r1a 1 => aaR R 1
  | 0, .r1a 2 => aaR R 2
  | 0, .r1c 0 => -acR R 0
  | 0, .r1c 1 => acR R 1
  | 0, .r1c 2 => acR R 2
  | 0, .r1c 3 => acR R 3
  | 1, .r1b 0 => -abR R 0
  | 1, .r1b 1 => abR R 1
  | 1, .r1b 2 => abR R 2
  | 2, .r1a k => aa R k
  | 2, .r1b 1 => ab R 0
  | 2, .r1b 2 => ab R 1
  | 2, .r1c k => ac R k
  | 2, .r1q => iotaW R
  | _, _ => 0

theorem rm1JY_spec (a : Fin 3) (i : SuccIdx) :
    HasSpec R (P1V.of withPin (rm1Base0 a)) (P1V.of withPin i.base) (-1 + i.deg - rm1Deg0 a)
      (rm1JY R a i) := by
  fin_cases a <;> cases i with
  | r1a k | r1b k =>
    fin_cases k <;> dsimp only [rm1JY, rm1Base0, rm1Deg0, SuccIdx.base, SuccIdx.deg] <;> first
      | exact HasSpec.zero R
      | exact (HasSpec.ofLabel R (.abvR _ _) rfl).neg
      | exact HasSpec.ofLabel R (.abvR _ _) rfl
      | exact (c0_aa R _).spec
      | exact (c0_ab R _).spec
  | r1c k =>
    fin_cases k <;> dsimp only [rm1JY, rm1Base0, rm1Deg0, SuccIdx.base, SuccIdx.deg] <;> first
      | exact HasSpec.zero R
      | exact (HasSpec.ofLabel R (.cR _) rfl).neg
      | exact HasSpec.ofLabel R (.cR _) rfl
      | exact (c0_ac R _).spec
  | r1q =>
    dsimp only [rm1JY, rm1Base0, rm1Deg0, SuccIdx.base, SuccIdx.deg]
    first | exact HasSpec.zero R | exact hs_iotaW R
  | _ => exact HasSpec.zero R

theorem rm1JY_vert (a : Fin 3) (i : SuccIdx) (h : i.vert ≠ 3) :
    rm1JY (withPin := withPin) R a i = 0 := by
  fin_cases a <;> cases i with
  | r1a _ | r1b _ | r1c _ | r1q => exact (h rfl).elim
  | _ => rfl

private lemma d_rm1JY_r1q_0 :
    yR (withPin := withPin) R * iotaW R +
      ((-aaR R 0) * (at_ R * aq0 R 0 * yQ R) + aaR R 1 * (at_ R * aq0 R 1 * yQ R) +
        aaR R 2 * (at_ R * aq0 R 2 * yQ R) +
       ((-acR R 0) * -(at_ R * aV R 0 * yQ R) + acR R 1 * -(at_ R * aV R 1 * yQ R) +
        acR R 2 * -(at_ R * aV R 2 * yQ R) + acR R 3 * -(at_ R * aV R 3 * yQ R))) =
    yR R * ab R 0 * -(at_ R * aq1R R 0) + yR R * ab R 1 * -(at_ R * aq1R R 1) +
      rm1J0_r0q_x R * yQ R := by
  unfold iotaW rm1J0_r0q_x
  simp only [add_mul, sub_mul, mul_add, mul_sub, mul_neg, neg_mul, neg_neg, mul_assoc]
  abel

private lemma d_rm1JY_r1q_1 :
    (-xR (withPin := withPin) R) * iotaW R +
      ((-abR R 0) * (at_ R * aq1 R 0 * xQ R) + abR R 1 * (at_ R * aq1 R 1 * xQ R) +
        abR R 2 * (at_ R * aq1 R 2 * xQ R)) =
    -(abR R 3 * at_ R * aq1 R 2) * yQ R - rm1J1_r1q R := by
  unfold iotaW rm1J1_r1q tele3
  simp only [add_mul, sub_mul, mul_add, mul_sub, mul_neg, neg_mul, neg_neg, mul_assoc]
  abel

private lemma d_rm1JY_r1q_2 :
    -(dP1 (withPin := withPin) R (iotaW R)) +
      (aa R 0 * (at_ R * aq0 R 0 * yQ R) + aa R 1 * (at_ R * aq0 R 1 * yQ R) +
        aa R 2 * (at_ R * aq0 R 2 * yQ R) +
       (ab R 0 * (at_ R * aq1 R 1 * xQ R) + ab R 1 * (at_ R * aq1 R 2 * xQ R)) +
       (ac R 0 * -(at_ R * aV R 0 * yQ R) + ac R 1 * -(at_ R * aV R 1 * yQ R) +
        ac R 2 * -(at_ R * aV R 2 * yQ R) + ac R 3 * -(at_ R * aV R 3 * yQ R))) =
    -(ab R 2 * at_ R * aq1 R 2) * yQ R := by
  rw [dP1_iotaW]
  unfold dot3 dot4
  simp only [add_mul, sub_mul, mul_add, mul_sub, mul_neg, neg_mul, neg_neg, mul_assoc]
  abel

theorem d_rm1JY (a : Fin 3) (i : SuccIdx) :
    (∑ b : Fin 3, rm1Delta0 R a b * rm1JY R b i) +
      ((rm1Deg0 a).negOnePow : ℤ) • dP1 (withPin := withPin) R (rm1JY R a i) +
      (∑ l : SuccIdx, rm1JY R a l * p1SuccDelta R withPin l i) =
    (∑ l : SuccIdx, rm1J0 R a l * sVal R (succYR R) l i) - rm1YR0 R a * rm1J1 R i := by
  rw [sum_mul_p1SuccDelta, sum_mul_succYR R (rm1J0 R a) (fun l ↦ (rm1J0_spec R a l).right)]
  have he2 : ∀ x : SuccIdx, eP1 (withPin := withPin) R 2 * rm1J1 R x = rm1J1 R x :=
    fun x ↦ (rm1J1_spec R x).left
  fin_cases a <;> (
    simp only [Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      rm1Delta0, rm1Deg0, rm1YR0, ↓reduceIte, np0, npm1, one_smul, neg_one_zsmul,
      zero_mul, add_zero, zero_add, sub_zero, he2]
    cases i with
    | r1a k | r1b k =>
      fin_cases k <;>
        simp [rm1JY, rm1J0, rm1J1, dP1_pA, p1LabelBoundary,
          (c0_aa R _).closed, (c0_ab R _).closed] <;> abel
    | r1c k =>
      fin_cases k <;>
        simp [rm1JY, rm1J0, rm1J1, dP1_pA, p1LabelBoundary, (c0_ac R _).closed] <;> abel
    | r1q =>
      simp only [rm1JY, rm1J0, rm1J1, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
        Fin.reduceCastSucc, show (0 : ℕ) ≠ 1 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte,
        map_zero, zero_mul, mul_zero, zero_add, add_zero, zero_sub, sub_zero, neg_zero]
      first | exact d_rm1JY_r1q_0 R | exact d_rm1JY_r1q_1 R | exact d_rm1JY_r1q_2 R
    | _ =>
      simp [rm1JY, rm1J0, rm1J1])

end Rm1JMap

/-! ## Section 4: Composition helpers and `ι(-1) ∘ j = succIota` -/

section IotaFactorization

variable (R : Type) [CommRing R] {withPin : Bool}

/-- Left-compose a scalar `p1 ⟶ r1` coefficient with a `r1 → SuccIdx` row vector into `SMat`. -/
def rm1CompP1 (c : pathAlgebra R (P1V withPin)) (j : SuccIdx → pathAlgebra R (P1V withPin)) :
    SMat (withPin := withPin) R :=
  ∑ i : SuccIdx, sSingle R .p1 i (c * j i)

/-- Left-compose a `3 × 3` matrix `P(-1)₀ ← R(-1)₀` with a `3 × SuccIdx` matrix into `SMat`. -/
def rm1CompP0 (c : Fin 3 → Fin 3 → pathAlgebra R (P1V withPin))
    (j : Fin 3 → SuccIdx → pathAlgebra R (P1V withPin)) : SMat (withPin := withPin) R :=
  ∑ p : Fin 3, ∑ i : SuccIdx, sSingle R (p0Idx p) i (∑ r : Fin 3, c p r * j r i)

/-- Left-compose a `1 × 3` matrix `P(-1)₁ ← R(-1)₀` with a `3 × SuccIdx` matrix into `SMat`. -/
def rm1CompP1R0 (c : Fin 3 → pathAlgebra R (P1V withPin))
    (j : Fin 3 → SuccIdx → pathAlgebra R (P1V withPin)) : SMat (withPin := withPin) R :=
  ∑ i : SuccIdx, sSingle R .p1 i (∑ r : Fin 3, c r * j r i)

/-- Left-compose a `3 × 1` matrix `P(-1)₀ ← R(-1)₁` with a `1 × SuccIdx` matrix into `SMat`. -/
def rm1CompP0R1 (c : Fin 3 → pathAlgebra R (P1V withPin))
    (j : SuccIdx → pathAlgebra R (P1V withPin)) : SMat (withPin := withPin) R :=
  ∑ p : Fin 3, ∑ i : SuccIdx, sSingle R (p0Idx p) i (c p * j i)

/-- `ι₁(-1) : R(-1)₁ → P(-1)₁` (`2 ⟶ 0`, deg `0`). -/
def rm1Iota1 : pathAlgebra R (P1V withPin) := aiota01 R

/-- `ι₀₁(-1) : R(-1)₀ → P(-1)₀` (deg `0`, rows `.p0x, .p0y, .p0r`, cols `.r0x, .r0y, .r0r`). -/
def rm1Iota01 (p r : Fin 3) : pathAlgebra R (P1V withPin) :=
  match p.1, r.1 with
  | 0, 0 => aiota01 R
  | 0, 1 => aiota00 R
  | 0, 2 => -aiotaR0 R
  | _, _ => 0

/-- `ι₀₀(-1) : R(-1)₀ → P(-1)₀` (deg `0`, rows `.p0x, .p0y, .p0r`, cols `.r0x, .r0y, .r0r`). -/
def rm1Iota00 (p r : Fin 3) : pathAlgebra R (P1V withPin) :=
  match p.1, r.1 with
  | 0, 0 => aiota00 R
  | 0, 2 => aiotaRY R
  | 1, 1 => aiota01 R
  | 1, 2 => -aiotaRX R
  | 2, 2 => aiota1 R
  | _, _ => 0

theorem rm1Iota01_spec (p r : Fin 3) :
    HasSpec R (P1V.of withPin (p0Base p)) (P1V.of withPin (rm1Base0 r)) (rm1Deg0 r - p0Deg p)
      (rm1Iota01 R p r) := by
  fin_cases p <;> fin_cases r <;> dsimp only [rm1Iota01, p0Base, rm1Base0, p0Deg, rm1Deg0] <;> first
    | exact HasSpec.zero R
    | exact (c0_iota01 R).spec
    | exact (c0_iota00 R).spec
    | exact (HasSpec.ofLabel R .iotaR0 rfl).neg

theorem rm1Iota00_spec (p r : Fin 3) :
    HasSpec R (P1V.of withPin (p0Base p)) (P1V.of withPin (rm1Base0 r)) (rm1Deg0 r - p0Deg p)
      (rm1Iota00 R p r) := by
  fin_cases p <;> fin_cases r <;> dsimp only [rm1Iota00, p0Base, rm1Base0, p0Deg, rm1Deg0] <;> first
    | exact HasSpec.zero R
    | exact (c0_iota00 R).spec
    | exact (c0_iota01 R).spec
    | exact (c0_iota1 R).spec
    | exact HasSpec.ofLabel R .iotaRY rfl
    | exact (HasSpec.ofLabel R .iotaRX rfl).neg

theorem d_rm1Iota01 (p r : Fin 3) :
    (∑ q : Fin 3, p0Delta R p q * rm1Iota01 R q r) +
      ((p0Deg p).negOnePow : ℤ) • dP1 (withPin := withPin) R (rm1Iota01 R p r) =
    ∑ s : Fin 3, rm1Iota01 R p s * rm1Delta0 R s r := by
  fin_cases p <;> fin_cases r <;>
    simp only [Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      p0Delta, p0Deg, rm1Delta0, rm1Iota01, np0, npm1, one_smul, neg_one_zsmul, map_zero,
      map_neg, zero_mul, mul_zero, add_zero, zero_add, neg_zero, (c0_iota01 R).closed,
      (c0_iota00 R).closed, dP1_pA, p1LabelBoundary, mul_neg, neg_mul, neg_neg] <;>
    abel

theorem d_rm1Iota00 (p r : Fin 3) :
    (∑ q : Fin 3, p0Delta R p q * rm1Iota00 R q r) +
      ((p0Deg p).negOnePow : ℤ) • dP1 (withPin := withPin) R (rm1Iota00 R p r) =
    ∑ s : Fin 3, rm1Iota00 R p s * rm1Delta0 R s r := by
  fin_cases p <;> fin_cases r <;>
    simp only [Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      p0Delta, p0Deg, rm1Delta0, rm1Iota00, np0, npm1, one_smul, neg_one_zsmul, map_zero,
      map_neg, zero_mul, mul_zero, add_zero, zero_add, neg_zero, (c0_iota00 R).closed,
      (c0_iota01 R).closed, (c0_iota1 R).closed, dP1_pA, p1LabelBoundary,
      mul_neg, neg_mul, neg_neg] <;>
    abel

theorem succIota1_eq_rm1 :
    succIota1 (withPin := withPin) R = rm1CompP1 R (rm1Iota1 R) (rm1J1 R) := by
  unfold succIota1 rm1CompP1 rm1Iota1 iota1_r1q
  rw [sum_succIdx]
  simp only [rm1J1, rm1J1_r1q, mul_zero, sSingle_zero, add_zero, zero_add, mul_assoc]

theorem succIota01_eq_rm1 :
    succIota01 (withPin := withPin) R = rm1CompP0 R (rm1Iota01 R) (rm1J0 R) := by
  have hq : aiota01 (withPin := withPin) R * rm1J0_r0q_x R +
      aiota00 R * -(abR R 3 * at_ R * aq1 R 2) +
      -aiotaR0 R * -(ab R 2 * at_ R * aq1 R 2) = iota01_r0q R := by
    unfold rm1J0_r0q_x iota01_r0q
    simp only [mul_add, mul_sub, mul_neg, neg_mul, neg_neg, mul_assoc]
    abel
  unfold succIota01 rm1CompP0
  simp only [Fin.sum_univ_three, Fin.isValue, sum_succIdx, p0Idx, rm1Iota01, rm1J0,
    Fin.val_zero, Fin.val_one, Fin.val_two, Fin.reduceCastSucc,
    zero_mul, mul_zero, add_zero, zero_add, sSingle_zero]
  rw [hq]
  simp only [mul_assoc]

theorem succIota00_eq_rm1 :
    succIota00 (withPin := withPin) R = rm1CompP0 R (rm1Iota00 R) (rm1J0 R) := by
  have hx : aiota00 (withPin := withPin) R * rm1J0_r0q_x R +
      aiotaRY R * -(ab R 2 * at_ R * aq1 R 2) = iota00_r0q_x R := by
    unfold rm1J0_r0q_x iota00_r0q_x
    simp only [mul_add, mul_sub, mul_neg, mul_assoc]; abel
  have hy : aiota01 (withPin := withPin) R * -(abR R 3 * at_ R * aq1 R 2) +
      -aiotaRX R * -(ab R 2 * at_ R * aq1 R 2) = -(iotaB2Y R * at_ R * aq1 R 2) := by
    unfold iotaB2Y
    simp only [sub_mul, mul_neg, neg_mul, neg_neg, mul_assoc]; abel
  have hr : aiota1 (withPin := withPin) R * -(ab R 2 * at_ R * aq1 R 2) =
      -(aiota1 R * ab R 2 * at_ R * aq1 R 2) := by
    simp only [mul_neg, mul_assoc]
  unfold succIota00 rm1CompP0
  simp only [Fin.sum_univ_three, Fin.isValue, sum_succIdx, p0Idx, rm1Iota00, rm1J0,
    Fin.val_zero, Fin.val_one, Fin.val_two, Fin.reduceCastSucc,
    zero_mul, mul_zero, add_zero, zero_add, sSingle_zero]
  rw [hx, hy, hr]
  simp only [mul_assoc]
  abel

theorem succIotaRX_eq_rm1 :
    succIotaRX (withPin := withPin) R = rm1CompP0 R (rm1Iota01 R) (rm1JX R) := by
  unfold succIotaRX rm1CompP0
  simp only [Fin.sum_univ_three, Fin.isValue, sum_succIdx, p0Idx, rm1Iota01, rm1JX,
    Fin.val_zero, Fin.val_one, Fin.val_two, zero_mul, mul_zero, neg_zero, add_zero, zero_add,
    sSingle_zero, mul_neg, neg_mul, neg_neg]

theorem succIotaR0_eq_rm1 :
    succIotaR0 (withPin := withPin) R =
      rm1CompP0 R (rm1Iota00 R) (rm1JX R) - rm1CompP0 R (rm1Iota01 R) (rm1JY R) := by
  have hb2y : aiota01 (withPin := withPin) R * -abR R 3 + -aiotaRX R * -ab R 2 = -iotaB2Y R := by
    unfold iotaB2Y; simp only [mul_neg, neg_mul, neg_neg]; abel
  unfold succIotaR0 rm1CompP0
  simp only [Fin.sum_univ_three, Fin.isValue, sum_succIdx, p0Idx, rm1Iota00, rm1Iota01, rm1JX,
    rm1JY, Fin.val_zero, Fin.val_one, Fin.val_two, zero_mul, mul_zero, neg_zero, add_zero,
    zero_add, sSingle_zero, hb2y]
  refine sVal_ext R fun u v ↦ ?_
  change sVal R _ u v = sVal R _ u v
  simp only [sub_eq_add_neg, sVal_add, sVal_neg]
  cases u with
  | p0x | p0y | p0r =>
    cases v with
    | r1a k | r1b k =>
      fin_cases k <;>
        simp only [val_sSingle, reduceCtorEq, SuccIdx.r1a.injEq, SuccIdx.r1b.injEq,
          Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
          and_self, true_and, and_true, and_false, false_and, ↓reduceIte,
          add_zero, zero_add, neg_zero, mul_add, add_mul, mul_sub, sub_mul, mul_neg, neg_mul,
          neg_neg, mul_assoc] <;>
        abel
    | r1c k =>
      fin_cases k <;>
        simp only [val_sSingle, reduceCtorEq, SuccIdx.r1c.injEq, Fin.isValue, Fin.zero_eta,
          Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, and_self, true_and, and_true, and_false,
          false_and, ↓reduceIte, add_zero, zero_add, neg_zero, mul_add, add_mul, mul_sub, sub_mul,
          mul_neg, neg_mul, neg_neg, mul_assoc] <;>
        abel
    | r1q =>
      simp only [val_sSingle, reduceCtorEq, and_self, true_and, and_true, and_false, false_and,
        ↓reduceIte, add_zero, zero_add, neg_zero, mul_add, add_mul, mul_sub, sub_mul, mul_neg,
        neg_mul, neg_neg, mul_assoc] <;>
      abel
    | _ => simp only [val_sSingle, reduceCtorEq, and_false, ↓reduceIte, add_zero, neg_zero]
  | _ => simp only [val_sSingle, reduceCtorEq, false_and, ↓reduceIte, add_zero, neg_zero]

theorem succIotaRY_eq_rm1 :
    succIotaRY (withPin := withPin) R = rm1CompP0 R (rm1Iota00 R) (rm1JY R) := by
  unfold succIotaRY rm1CompP0
  simp only [Fin.sum_univ_three, Fin.isValue, sum_succIdx, p0Idx, rm1Iota00, rm1JY,
    Fin.val_zero, Fin.val_one, Fin.val_two, zero_mul, mul_zero, neg_zero, add_zero, zero_add,
    sSingle_zero, mul_neg, neg_mul, neg_neg, sub_eq_add_neg]
  abel

end IotaFactorization

/-! ## Section 5: `h(-1) ∘ j` versus `succH1, succH0` -/

section HFactorization

variable (R : Type) [CommRing R] {withPin : Bool}

/-- `h₁(-1) : R(-1)₀ → P(-1)₁` (`0 ↦ xP * h₁, 1 ↦ yP * h₁, 2 ↦ -h₀`, deg `0`). -/
def rm1H1 (r : Fin 3) : pathAlgebra R (P1V withPin) :=
  match r.1 with
  | 0 => xP R * ah1 R
  | 1 => yP R * ah1 R
  | _ => -ah0 R

/-- `h₀(-1) : R(-1)₁ → P(-1)₀` (`0 ↦ 0, 1 ↦ 0, 2 ↦ -h₁`, deg `-1`). -/
def rm1H0 (p : Fin 3) : pathAlgebra R (P1V withPin) :=
  match p.1 with
  | 2 => -ah1 R
  | _ => 0

theorem rm1H1_spec (r : Fin 3) :
    HasSpec R (P1V.of withPin 0) (P1V.of withPin (rm1Base0 r)) (rm1Deg0 r) (rm1H1 R r) := by
  fin_cases r <;> dsimp only [rm1H1, rm1Base0, rm1Deg0]
  · exact ((c0_xP R).mul (c0_h1 R)).spec
  · exact ((c0_yP R).mul (c0_h1 R)).spec
  · exact (HasSpec.ofLabel R .h0 rfl).neg

theorem rm1H0_spec (p : Fin 3) :
    HasSpec R (P1V.of withPin (p0Base p)) (P1V.of withPin 2) (-1 - p0Deg p) (rm1H0 R p) := by
  fin_cases p <;> dsimp only [rm1H0, p0Base, p0Deg]
  · exact HasSpec.zero R
  · exact HasSpec.zero R
  · exact (c0_h1 R).spec.neg

theorem d_rm1H1 (r : Fin 3) :
    dP1 (withPin := withPin) R (rm1H1 R r) =
      ∑ s : Fin 3, rm1H1 R s * rm1Delta0 R s r := by
  fin_cases r <;>
    simp only [Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      rm1H1, rm1Delta0, ((c0_xP R).mul (c0_h1 R)).closed, ((c0_yP R).mul (c0_h1 R)).closed,
      map_neg, dP1_pA, p1LabelBoundary, zero_mul, mul_zero, add_zero, zero_add,
      mul_neg, neg_mul, neg_neg, mul_assoc] <;>
    abel

theorem d_rm1H0 (p : Fin 3) :
    (∑ q : Fin 3, p0Delta R p q * rm1H0 R q) +
      ((p0Deg p).negOnePow : ℤ) • dP1 (withPin := withPin) R (rm1H0 R p) =
    (if p = 1 then eP1 R 0 else 0) * (∑ r : Fin 3, rm1H1 R r * rm1XR0 R r) -
    (if p = 0 then eP1 R 0 else 0) * (∑ r : Fin 3, rm1H1 R r * rm1YR0 R r) := by
  have hx : eP1 (withPin := withPin) R 0 * (xP R * ah1 R * eP1 R 2) = xP R * ah1 R := by
    rw [mul_eP1_right R ((c0_xP R).mul (c0_h1 R)).spec 2,
      eP1_mul_left R ((c0_xP R).mul (c0_h1 R)).spec 0]
  have hy : eP1 (withPin := withPin) R 0 * (yP R * ah1 R * eP1 R 2) = yP R * ah1 R := by
    rw [mul_eP1_right R ((c0_yP R).mul (c0_h1 R)).spec 2,
      eP1_mul_left R ((c0_yP R).mul (c0_h1 R)).spec 0]
  fin_cases p <;>
    simp [Fin.sum_univ_three, p0Delta, p0Deg, rm1H0, rm1H1, rm1XR0, rm1YR0, hx, hy, (c0_h1 R).closed]

/-- Composite `h₁(-1) ∘ j₀` (`2 ⟶ 1`, deg `0`) in `SMat`. -/
def rm1CompH1 : SMat (withPin := withPin) R :=
  rm1CompP1R0 R (rm1H1 R) (rm1J0 R)

/-- Composite homotopy `y_{P'} h₁(-1) j_X - x_{P'} h₁(-1) j_Y + h₀(-1) j₁` (`3 ⟶ 0`, deg `-1`). -/
def rm1CompH0 : SMat (withPin := withPin) R :=
  succYP R * rm1CompP1R0 R (rm1H1 R) (rm1JX R) -
  succXP R * rm1CompP1R0 R (rm1H1 R) (rm1JY R) +
  rm1CompP0R1 R (rm1H0 R) (rm1J1 R)

/-- The `(.p1, .r0q)` entry of the homotopy `rm1HDiff1` (`6 ⟶ 0`, deg `-2`). -/
def rm1HDiff1_r0q : pathAlgebra R (P1V withPin) :=
  ah0 R * ar2 R +
  pA R (.rel1S 0) rfl * at_ R * aV R 0 -
  pA R (.rel1S 1) rfl * at_ R * aV R 1 -
  pA R (.rel1S 2) rfl * at_ R * aV R 2 -
  pA R (.rel1S 3) rfl * at_ R * aV R 3

/-- Degree-`-1` homotopy (`2 ⟶ 1`) witnessing `succH1 = h₁(-1) ∘ j₀ + sD rm1HDiff1`. -/
def rm1HDiff1 : SMat (withPin := withPin) R :=
  sSingle R .p1 (.r0b 0) (ah0 R * ab R 0) +
  sSingle R .p1 (.r0b 1) (ah0 R * ab R 1) +
  sSingle R .p1 (.r0c 0) (-(xP R * ar1 R 0)) +
  sSingle R .p1 (.r0c 1) (-(xP R * ar1 R 1)) +
  sSingle R .p1 (.r0c 2) (-(xP R * ar1 R 2)) +
  sSingle R .p1 .r0q (rm1HDiff1_r0q R)

/-- Degree-`-2` homotopy (`3 ⟶ 0`) witnessing the compatibility of `succH0` with `h(-1) ∘ j`. -/
def rm1HDiff0 : SMat (withPin := withPin) R :=
  sSingle R .p0r (.r1a 2) (-(ah1 R * aaR R 3)) +
  sSingle R .p0r (.r1b 0) (-(ah1 R * abR R 0)) +
  sSingle R .p0r (.r1b 1) (ah1 R * abR R 1) +
  sSingle R .p0r (.r1b 2) (ah1 R * abR R 2) +
  sSingle R .p0r (.r1c 0) (-ar1 R 0) +
  sSingle R .p0r (.r1c 1) (-ar1 R 1) +
  sSingle R .p0r (.r1c 2) (-ar1 R 2) +
  sSingle R .p0r (.r1c 3) (-(ah1 R * acR R 4)) +
  sSingle R .p0x (.r1c 0) (pA R (.rel1S 0) rfl) +
  sSingle R .p0x (.r1c 1) (-pA R (.rel1S 1) rfl) +
  sSingle R .p0x (.r1c 2) (-pA R (.rel1S 2) rfl) +
  sSingle R .p0x (.r1c 3) (-pA R (.rel1S 3) rfl)

private lemma hs_rm1HDiff1_r0q : HasSpec (withPin := withPin) R 0 6 (-2) (rm1HDiff1_r0q R) :=
  (((((HasSpec.ofLabel R .h0 rfl).mul (HasSpec.ofLabel R .rel2 rfl)).add
    (((HasSpec.ofLabel R (.rel1S 0) rfl).mul (c0_t R).spec).mul (c0_aV R 0).spec)).sub
    (((HasSpec.ofLabel R (.rel1S 1) rfl).mul (c0_t R).spec).mul (c0_aV R 1).spec)).sub
    (((HasSpec.ofLabel R (.rel1S 2) rfl).mul (c0_t R).spec).mul (c0_aV R 2).spec)).sub
    (((HasSpec.ofLabel R (.rel1S 3) rfl).mul (c0_t R).spec).mul (c0_aV R 3).spec)

theorem rm1HDiff1_mem :
    rm1HDiff1 (withPin := withPin) R ∈ TwistEnd.gr (p1SuccData R withPin) (-1) := by
  unfold rm1HDiff1
  repeat apply add_mem
  · exact sSingle_mem_of_spec R ((HasSpec.ofLabel R .h0 rfl).mul (c0_ab R 0).spec) (by rfl)
  · exact sSingle_mem_of_spec R ((HasSpec.ofLabel R .h0 rfl).mul (c0_ab R 1).spec) (by rfl)
  · exact sSingle_mem_of_spec R ((c0_xP R).spec.mul (HasSpec.ofLabel R (.rel1 0) rfl)).neg (by rfl)
  · exact sSingle_mem_of_spec R ((c0_xP R).spec.mul (HasSpec.ofLabel R (.rel1 1) rfl)).neg (by rfl)
  · exact sSingle_mem_of_spec R ((c0_xP R).spec.mul (HasSpec.ofLabel R (.rel1 2) rfl)).neg (by rfl)
  · exact sSingle_mem_of_spec R (hs_rm1HDiff1_r0q R) (by rfl)

theorem rm1HDiff0_mem :
    rm1HDiff0 (withPin := withPin) R ∈ TwistEnd.gr (p1SuccData R withPin) (-2) := by
  unfold rm1HDiff0
  repeat apply add_mem
  · exact sSingle_mem_of_spec R ((c0_h1 R).spec.mul (HasSpec.ofLabel R (.abvR 0 3) rfl)).neg (by rfl)
  · exact sSingle_mem_of_spec R ((c0_h1 R).spec.mul (HasSpec.ofLabel R (.abvR 1 0) rfl)).neg (by rfl)
  · exact sSingle_mem_of_spec R ((c0_h1 R).spec.mul (HasSpec.ofLabel R (.abvR 1 1) rfl)) (by rfl)
  · exact sSingle_mem_of_spec R ((c0_h1 R).spec.mul (HasSpec.ofLabel R (.abvR 1 2) rfl)) (by rfl)
  · exact sSingle_mem_of_spec R (HasSpec.ofLabel R (.rel1 0) rfl).neg (by rfl)
  · exact sSingle_mem_of_spec R (HasSpec.ofLabel R (.rel1 1) rfl).neg (by rfl)
  · exact sSingle_mem_of_spec R (HasSpec.ofLabel R (.rel1 2) rfl).neg (by rfl)
  · exact sSingle_mem_of_spec R ((c0_h1 R).spec.mul (HasSpec.ofLabel R (.cR 4) rfl)).neg (by rfl)
  · exact sSingle_mem_of_spec R (HasSpec.ofLabel R (.rel1S 0) rfl) (by rfl)
  · exact sSingle_mem_of_spec R (HasSpec.ofLabel R (.rel1S 1) rfl).neg (by rfl)
  · exact sSingle_mem_of_spec R (HasSpec.ofLabel R (.rel1S 2) rfl).neg (by rfl)
  · exact sSingle_mem_of_spec R (HasSpec.ofLabel R (.rel1S 3) rfl).neg (by rfl)

private lemma dP1_h0_b (k : Fin 3) :
    dP1 (withPin := withPin) R (ah0 R * ab R k) =
      yP R * ah1 R * xR R * ab R k - xP R * ah1 R * yR R * ab R k := by
  rw [dP1_mul_right_closed R (HasSpec.ofLabel R .h0 rfl) (c0_ab R k).closed, dP1_pA]
  simp only [p1LabelBoundary, sub_mul, mul_assoc]

private lemma dP1_xP_ar1 (k : Fin 3) :
    dP1 (withPin := withPin) R (-(xP R * ar1 R k)) = -(xP R * ah1 R * xR R * ac R k.castSucc) := by
  rw [map_neg, dP1_mul_deg0 R (c0_xP R).spec (c0_xP R).closed, dP1_pA]
  fin_cases k <;> simp only [p1LabelBoundary, mul_assoc] <;> rfl

private lemma dP1_rel1S_t_V (k : Fin 4) :
    dP1 (withPin := withPin) R (pA R (.rel1S k) rfl * at_ R * aV R k) =
      p1LabelBoundary R (.rel1S k) * at_ R * aV R k := by
  rw [dP1_t_c0 R (HasSpec.ofLabel R (.rel1S k) rfl) (c0_aV R k), dP1_pA]

theorem succH1_eq_rm1 :
    succH1 (withPin := withPin) R = rm1CompH1 R + sD R (rm1HDiff1 R) := by
  have hb0 : HasSpec (withPin := withPin) R 0 4 (-1) (ah0 R * ab R 0) :=
    (HasSpec.ofLabel R .h0 rfl).mul (c0_ab R 0).spec
  have hb1 : HasSpec (withPin := withPin) R 0 4 (-1) (ah0 R * ab R 1) :=
    (HasSpec.ofLabel R .h0 rfl).mul (c0_ab R 1).spec
  have hc0 : HasSpec (withPin := withPin) R 0 4 (-1) (-(xP R * ar1 R 0)) :=
    ((c0_xP R).spec.mul (HasSpec.ofLabel R (.rel1 0) rfl)).neg
  have hc1 : HasSpec (withPin := withPin) R 0 4 (-1) (-(xP R * ar1 R 1)) :=
    ((c0_xP R).spec.mul (HasSpec.ofLabel R (.rel1 1) rfl)).neg
  have hc2 : HasSpec (withPin := withPin) R 0 4 (-1) (-(xP R * ar1 R 2)) :=
    ((c0_xP R).spec.mul (HasSpec.ofLabel R (.rel1 2) rfl)).neg
  have hdq : dP1 (withPin := withPin) R (rm1HDiff1_r0q R) =
      (yP R * ah1 R * xR R - xP R * ah1 R * yR R) * ar2 R -
      ah0 R * (dot3 R (aa R) (at_ R) (aq0 R) + dot3 R (ab R) (at_ R) (aq1 R) -
        dot4 R (ac R) (at_ R) (aV R)) +
      p1LabelBoundary R (.rel1S 0) * at_ R * aV R 0 -
      p1LabelBoundary R (.rel1S 1) * at_ R * aV R 1 -
      p1LabelBoundary R (.rel1S 2) * at_ R * aV R 2 -
      p1LabelBoundary R (.rel1S 3) * at_ R * aV R 3 := by
    unfold rm1HDiff1_r0q
    simp only [map_add, map_sub]
    rw [dP1_mul_neg1 R (HasSpec.ofLabel R .h0 rfl), dP1_pA, dP1_ar2,
      dP1_rel1S_t_V R 0, dP1_rel1S_t_V R 1, dP1_rel1S_t_V R 2, dP1_rel1S_t_V R 3]
    rfl
  unfold succH1 rm1CompH1 rm1CompP1R0 rm1HDiff1
  simp only [sum_succIdx, Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    rm1H1, rm1J0, zero_mul, mul_zero, neg_zero, add_zero, zero_add, sSingle_zero, sD_add,
    Fin.reduceCastSucc]
  rw [sD_sSingle R (a := .p1) (b := .r0b 0) hb0,
    sD_sSingle R (a := .p1) (b := .r0b 1) hb1,
    sD_sSingle R (a := .p1) (b := .r0c 0) hc0,
    sD_sSingle R (a := .p1) (b := .r0c 1) hc1,
    sD_sSingle R (a := .p1) (b := .r0c 2) hc2,
    sD_sSingle R (a := .p1) (b := .r0q) (hs_rm1HDiff1_r0q R)]
  simp only [sum_sSingle_deltaL, sum_sSingle_deltaR, dP1_h0_b, dP1_xP_ar1, hdq,
    SuccIdx.deg, show ((-2 : ℤ) - -1 + 0 = -1) from rfl, sub_zero, np0, npm1, one_smul,
    neg_one_smul_sMat, smul_zero, sub_neg_eq_add, add_zero, zero_add,
    Fin.reduceCastSucc, Fin.reduceSucc]
  refine sVal_ext R fun u v ↦ ?_
  cases u with
  | p1 =>
    cases v with
    | r0a k | r0b k =>
      fin_cases k <;>
        simp only [sVal_add, val_sSingle, reduceCtorEq, SuccIdx.r0a.injEq, SuccIdx.r0b.injEq,
          Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
          and_self, true_and, and_true, and_false, false_and, ↓reduceIte, add_zero, zero_add,
          pa0, pa1, pb0, pb1, mul_add, add_mul, mul_sub, sub_mul, mul_neg, neg_mul, neg_neg,
          mul_assoc] <;>
        abel
    | r0c k =>
      fin_cases k <;>
        simp only [sVal_add, val_sSingle, reduceCtorEq, SuccIdx.r0c.injEq, Fin.isValue,
          Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, and_self, true_and, and_true,
          and_false, false_and, ↓reduceIte, add_zero, zero_add,
          mul_add, add_mul, mul_sub, sub_mul, mul_neg, neg_mul, neg_neg, mul_assoc] <;>
        abel
    | r0q =>
      simp only [sVal_add, val_sSingle, reduceCtorEq, and_self, true_and, and_true, and_false,
        false_and, ↓reduceIte, add_zero, zero_add, succH1_r0q, rm1J0_r0q_x, spa0, spa1,
        p1LabelBoundary, dot3, dot4, mul_add, add_mul, mul_sub, sub_mul, mul_neg, neg_mul,
        neg_neg, mul_assoc]
      abel
    | _ => simp only [sVal_add, val_sSingle, reduceCtorEq, and_false, ↓reduceIte, add_zero]
  | _ => simp only [sVal_add, val_sSingle, reduceCtorEq, false_and, ↓reduceIte, add_zero]

private lemma rm1HDiff1_mul_succXR :
    rm1HDiff1 (withPin := withPin) R * succXR R =
      sSingle R .p1 (.r1b 0) (ah0 R * ab R 0) +
      sSingle R .p1 (.r1b 1) (ah0 R * ab R 1) +
      (sSingle R .p1 (.r1c 0) (-(xP R * ar1 R 0)) +
       sSingle R .p1 .r1q (-(-(xP R * ar1 R 0) * at_ R * aVR R 0))) +
      (sSingle R .p1 (.r1c 1) (-(xP R * ar1 R 1)) +
       sSingle R .p1 .r1q (-(-(xP R * ar1 R 1) * at_ R * aVR R 1))) +
      (sSingle R .p1 (.r1c 2) (-(xP R * ar1 R 2)) +
       sSingle R .p1 .r1q (-(-(xP R * ar1 R 2) * at_ R * aVR R 2))) +
      sSingle R .p1 .r1q (rm1HDiff1_r0q R * xQ R) := by
  unfold rm1HDiff1
  simp only [add_mul]
  rw [sSingle_r0b_mul_succXR R 0 ((HasSpec.ofLabel R .h0 rfl).mul (c0_ab R 0).spec),
    sSingle_r0b_mul_succXR R 1 ((HasSpec.ofLabel R .h0 rfl).mul (c0_ab R 1).spec),
    sSingle_r0c_mul_succXR R 0 ((c0_xP R).spec.mul (HasSpec.ofLabel R (.rel1 0) rfl)).neg,
    sSingle_r0c_mul_succXR R 1 ((c0_xP R).spec.mul (HasSpec.ofLabel R (.rel1 1) rfl)).neg,
    sSingle_r0c_mul_succXR R 2 ((c0_xP R).spec.mul (HasSpec.ofLabel R (.rel1 2) rfl)).neg,
    sSingle_r0q_mul_succXR R (hs_rm1HDiff1_r0q R)]
  rfl

private lemma rm1HDiff1_mul_succYR :
    rm1HDiff1 (withPin := withPin) R * succYR R =
      (sSingle R .p1 (.r1b 1) (ah0 R * ab R 0) +
       sSingle R .p1 .r1q (-(ah0 R * ab R 0 * at_ R * aq1R R 0))) +
      (sSingle R .p1 (.r1b 2) (ah0 R * ab R 1) +
       sSingle R .p1 .r1q (-(ah0 R * ab R 1 * at_ R * aq1R R 1))) +
      sSingle R .p1 (.r1c 1) (-(xP R * ar1 R 0)) +
      sSingle R .p1 (.r1c 2) (-(xP R * ar1 R 1)) +
      sSingle R .p1 (.r1c 3) (-(xP R * ar1 R 2)) +
      sSingle R .p1 .r1q (rm1HDiff1_r0q R * yQ R) := by
  unfold rm1HDiff1
  simp only [add_mul]
  rw [sSingle_r0b_mul_succYR R 0 ((HasSpec.ofLabel R .h0 rfl).mul (c0_ab R 0).spec),
    sSingle_r0b_mul_succYR R 1 ((HasSpec.ofLabel R .h0 rfl).mul (c0_ab R 1).spec),
    sSingle_r0c_mul_succYR R 0 ((c0_xP R).spec.mul (HasSpec.ofLabel R (.rel1 0) rfl)).neg,
    sSingle_r0c_mul_succYR R 1 ((c0_xP R).spec.mul (HasSpec.ofLabel R (.rel1 1) rfl)).neg,
    sSingle_r0c_mul_succYR R 2 ((c0_xP R).spec.mul (HasSpec.ofLabel R (.rel1 2) rfl)).neg,
    sSingle_r0q_mul_succYR R (hs_rm1HDiff1_r0q R)]
  rfl

private lemma succXP_mul_sSingle_p1 (b : SuccIdx) (x : pathAlgebra R (P1V withPin)) :
    succXP (withPin := withPin) R * sSingle R .p1 b x = sSingle R .p0x b x := by
  unfold succXP
  rw [sSingle_mul, ite_eq_left rfl]
  refine sVal_ext R fun j i ↦ ?_
  simp only [val_sSingle, ← mul_assoc, eP1_idem]

private lemma succYP_mul_sSingle_p1 (b : SuccIdx) (x : pathAlgebra R (P1V withPin)) :
    succYP (withPin := withPin) R * sSingle R .p1 b x = sSingle R .p0y b x := by
  unfold succYP
  rw [sSingle_mul, ite_eq_left rfl]
  refine sVal_ext R fun j i ↦ ?_
  simp only [val_sSingle, ← mul_assoc, eP1_idem]

set_option maxHeartbeats 800000 in
theorem succH0_eq_rm1 :
    succH0 (withPin := withPin) R =
      rm1CompH0 R +
      succYP R * rm1HDiff1 R * succXR R -
      succXP R * rm1HDiff1 R * succYR R +
      sD R (rm1HDiff0 R) := by
  have sa2 : HasSpec (withPin := withPin) R 1 4 (-1) (-(ah1 R * aaR R 3)) :=
    ((c0_h1 R).spec.mul (HasSpec.ofLabel R (.abvR 0 3) rfl)).neg
  have sb0 : HasSpec (withPin := withPin) R 1 4 (-1) (-(ah1 R * abR R 0)) :=
    ((c0_h1 R).spec.mul (HasSpec.ofLabel R (.abvR 1 0) rfl)).neg
  have sb1 : HasSpec (withPin := withPin) R 1 4 (-1) (ah1 R * abR R 1) :=
    (c0_h1 R).spec.mul (HasSpec.ofLabel R (.abvR 1 1) rfl)
  have sb2 : HasSpec (withPin := withPin) R 1 4 (-1) (ah1 R * abR R 2) :=
    (c0_h1 R).spec.mul (HasSpec.ofLabel R (.abvR 1 2) rfl)
  have sr : ∀ k : Fin 3, HasSpec (withPin := withPin) R 1 4 (-1) (-ar1 R k) :=
    fun k ↦ (HasSpec.ofLabel R (.rel1 k) rfl).neg
  have sc3 : HasSpec (withPin := withPin) R 1 4 (-1) (-(ah1 R * acR R 4)) :=
    ((c0_h1 R).spec.mul (HasSpec.ofLabel R (.cR 4) rfl)).neg
  have sx : ∀ k : Fin 4, HasSpec (withPin := withPin) R 0 4 (-2) (pA R (.rel1S k) rfl) :=
    fun k ↦ HasSpec.ofLabel R (.rel1S k) rfl
  have dh_a3 : dP1 (withPin := withPin) R (-(ah1 R * aaR R 3)) = -(ah1 R * (xR R * aa R 2)) := by
    rw [map_neg, dP1_mul_deg0 R (c0_h1 R).spec (c0_h1 R).closed, dP1_pA]; rfl
  have dh_b0 : dP1 (withPin := withPin) R (-(ah1 R * abR R 0)) = -(ah1 R * (yR R * ab R 0)) := by
    rw [map_neg, dP1_mul_deg0 R (c0_h1 R).spec (c0_h1 R).closed, dP1_pA]; rfl
  have dh_b1 : dP1 (withPin := withPin) R (ah1 R * abR R 1) = ah1 R * (xR R * ab R 0 - yR R * ab R 1) := by
    rw [dP1_mul_deg0 R (c0_h1 R).spec (c0_h1 R).closed, dP1_pA]; rfl
  have dh_b2 : dP1 (withPin := withPin) R (ah1 R * abR R 2) = ah1 R * (xR R * ab R 1 - yR R * ab R 2) := by
    rw [dP1_mul_deg0 R (c0_h1 R).spec (c0_h1 R).closed, dP1_pA]; rfl
  have dh_c4 : dP1 (withPin := withPin) R (-(ah1 R * acR R 4)) = -(ah1 R * (xR R * ac R 3)) := by
    rw [map_neg, dP1_mul_deg0 R (c0_h1 R).spec (c0_h1 R).closed, dP1_pA]; rfl
  rw [mul_assoc (succYP R) (rm1HDiff1 R), mul_assoc (succXP R) (rm1HDiff1 R),
    rm1HDiff1_mul_succXR, rm1HDiff1_mul_succYR]
  unfold succH0 rm1CompH0 rm1CompP1R0 rm1CompP0R1 rm1HDiff0
  simp only [sum_succIdx, Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    p0Idx, rm1H1, rm1H0, rm1JX, rm1JY, rm1J1,
    zero_mul, mul_zero, neg_zero, add_zero, zero_add, sSingle_zero, mul_add,
    succXP_mul_sSingle_p1, succYP_mul_sSingle_p1, sD_add]
  rw [sD_sSingle R (a := .p0r) (b := .r1a 2) sa2,
    sD_sSingle R (a := .p0r) (b := .r1b 0) sb0,
    sD_sSingle R (a := .p0r) (b := .r1b 1) sb1,
    sD_sSingle R (a := .p0r) (b := .r1b 2) sb2,
    sD_sSingle R (a := .p0r) (b := .r1c 0) (sr 0),
    sD_sSingle R (a := .p0r) (b := .r1c 1) (sr 1),
    sD_sSingle R (a := .p0r) (b := .r1c 2) (sr 2),
    sD_sSingle R (a := .p0r) (b := .r1c 3) sc3,
    sD_sSingle R (a := .p0x) (b := .r1c 0) (sx 0),
    sD_sSingle R (a := .p0x) (b := .r1c 1) (sx 1).neg,
    sD_sSingle R (a := .p0x) (b := .r1c 2) (sx 2).neg,
    sD_sSingle R (a := .p0x) (b := .r1c 3) (sx 3).neg]
  simp only [sum_sSingle_deltaL, sum_sSingle_deltaR,
    dh_a3, dh_b0, dh_b1, dh_b2, dh_c4, map_neg, dP1_pA,
    SuccIdx.deg, show ((-1 : ℤ) - 0 + -1 = -2) from rfl, show ((-1 : ℤ) + -1 = -2) from rfl,
    sub_zero, add_zero, zero_add, np0, npm1, npm2, one_smul, neg_one_smul_sMat, sSingle_neg]
  simp only [sub_eq_add_neg]
  refine sVal_ext R fun u v ↦ ?_
  cases u with
  | p0x | p0y | p0r =>
    cases v with
    | r1a k | r1b k =>
      fin_cases k <;>
        simp only [sVal_add, sVal_neg, val_sSingle, reduceCtorEq, SuccIdx.r1a.injEq,
          SuccIdx.r1b.injEq, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
          and_self, true_and, and_true, and_false, false_and, ↓reduceIte,
          add_zero, zero_add, neg_zero, pa0, pa1, pb0, pb1, spa0, spa1, spa2, spb0, spb1, spb2,
          mul_add, add_mul, mul_sub, sub_mul, mul_neg, neg_mul, neg_neg, mul_assoc] <;>
        abel
    | r1c k =>
      fin_cases k <;>
        simp only [sVal_add, sVal_neg, val_sSingle, reduceCtorEq, SuccIdx.r1c.injEq, Fin.isValue,
          Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, and_self, true_and, and_true,
          and_false, false_and, ↓reduceIte, add_zero, zero_add, neg_zero,
          p1LabelBoundary, mul_add, add_mul, mul_sub, sub_mul, mul_neg, neg_mul, neg_neg,
          mul_assoc] <;>
        abel
    | r1q =>
      simp only [sVal_add, sVal_neg, val_sSingle, reduceCtorEq, and_self, true_and, and_true,
        and_false, false_and, ↓reduceIte, add_zero, zero_add, neg_zero, succH0_r1q_r, succH0_r1q_y,
        rm1J1_r1q, rm1HDiff1_r0q, iotaW, tele3, pb0, pb1,
        mul_add, add_mul, mul_sub, sub_mul, mul_neg, neg_mul, neg_neg, mul_assoc] <;>
      abel
    | _ => simp only [sVal_add, sVal_neg, val_sSingle, reduceCtorEq, and_false, ↓reduceIte,
      add_zero, neg_zero]
  | _ => simp only [sVal_add, sVal_neg, val_sSingle, reduceCtorEq, false_and, ↓reduceIte,
    add_zero, neg_zero]

end HFactorization

end IntegralARC.ProjectiveLine
