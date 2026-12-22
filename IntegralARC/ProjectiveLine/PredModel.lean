/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.PredDiv
public import IntegralARC.ProjectiveLine.SuccBaseHom
public import IntegralARC.Kernel.TwistedEnd

/-! # Predecessor twisted-complex model `p1PredData` (Proposition 3.9, Step 4)

Defines the 35-generator strictly weighted finite twisted complex `p1PredData R D` over
`vAlg R := p1LocV R true` for any `D : PredData R`, representing the 8 shifted/fibre vertices of
the inverse (predecessor) functor in Proposition 3.9:
- `P̃ = P(1)` (`0`: `P₁`, `1`: `cone(P₀ → P₁²)`),
- `R̃ = fib(E² ⊕ E(1) → Q(-1))` (`2`: `E²⊗k² ⊕ E⊗k³ → fib(Q₀³ → Q₁²)`,
  `3`: `E²⊗k³ ⊕ E⊗k⁴ → fib(Q₀² → Q₁)`),
- `Ẽ = E` (`4`), `H̃ = H` (`5`),
- `Q̃ = Q(-1)` (`6`: `fib(Q₀² → Q₁)`, `7`: `Q₀`).

Also provides `pSingle` / `pIdem` / `dLin_pSingle` matrix helpers, and all basic `P1Label` arrow
images whose equations hold strictly from `D : PredData R` alone (`kron`, `t, g, η`, `a, b, c`
with `aR = bR = cR = 0`, `q, vz` with `qR = vzR = 0`, `mn, mnR`, `rel2` with `rel2S = 0`), plus
the divided `p̃₀, p̃₁` target composites `predPa0/1`, `predPb0/1`, `predSpa0..2`, `predSpb0..2`.
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra DifferentialGraded IntegralARC.Lift IntegralARC.Kernel
open scoped BigOperators

/-! ## Section 1: The 35-generator index `PredIdx` -/

/-- The 35 generators of the predecessor twisted complex (Proposition 3.9, Step 4). -/
inductive PredIdx : Type
  | p0
  | p1r | p1x | p1y
  | r0a (k : Fin 2) | r0b (k : Fin 2) | r0c (k : Fin 3)
  | r0q (j : Fin 3) | r0qr (j : Fin 2)
  | r1a (k : Fin 3) | r1b (k : Fin 3) | r1c (k : Fin 4)
  | r1qx | r1qy | r1qr
  | e | h
  | q0x | q0y | q0r
  | q1
  deriving DecidableEq

namespace PredIdx

/-- Complete duplicate-free list of the 35 generators. -/
def all : List PredIdx :=
  [.p0, .p1r, .p1x, .p1y,
   .r0a 0, .r0a 1, .r0b 0, .r0b 1, .r0c 0, .r0c 1, .r0c 2,
   .r0q 0, .r0q 1, .r0q 2, .r0qr 0, .r0qr 1,
   .r1a 0, .r1a 1, .r1a 2, .r1b 0, .r1b 1, .r1b 2, .r1c 0, .r1c 1, .r1c 2, .r1c 3,
   .r1qx, .r1qy, .r1qr,
   .e, .h, .q0x, .q0y, .q0r, .q1]

theorem nodup_all : all.Nodup := by decide

theorem mem_all (i : PredIdx) : i ∈ all := by
  cases i with
  | r0a k | r0b k | r0qr k => fin_cases k <;> decide
  | r0c k | r0q k | r1a k | r1b k => fin_cases k <;> decide
  | r1c k => fin_cases k <;> decide
  | _ => decide

instance : Fintype PredIdx := Fintype.ofList all mem_all

/-- Target vertex `v ∈ Fin 8` of the new 8-vertex predecessor diagram. -/
@[reducible] def vert : PredIdx → Fin 8
  | .p0 => 0
  | .p1r | .p1x | .p1y => 1
  | .r0a _ | .r0b _ | .r0c _ | .r0q _ | .r0qr _ => 2
  | .r1a _ | .r1b _ | .r1c _ | .r1qx | .r1qy | .r1qr => 3
  | .e => 4
  | .h => 5
  | .q0x | .q0y | .q0r => 6
  | .q1 => 7

/-- Underlying vertex `base ∈ Fin 8` of the localized algebra `vAlg R = p1LocV R true`. -/
@[reducible] def base : PredIdx → Fin 8
  | .p1r => 0
  | .p0 | .p1x | .p1y => 1
  | .r0a _ | .r0b _ | .r0c _ | .r1a _ | .r1b _ | .r1c _ | .e => 4
  | .h => 5
  | .r0q _ | .r1qx | .r1qy | .q0x | .q0y | .q1 => 6
  | .r0qr _ | .r1qr | .q0r => 7

/-- Cohomological degree of each generator in `TwistCol`. -/
@[reducible] def deg : PredIdx → ℤ
  | .p1r => 1
  | .r0q _ | .r1qx | .r1qy | .q0r => -1
  | .r0qr _ | .r1qr => -2
  | _ => 0

/-- Strict weight function (`δ j i ≠ 0 → wt j < wt i`). -/
@[reducible] def wt : PredIdx → ℕ
  | .p1x | .p1y | .r0q _ | .r1qx | .r1qy | .q0r => 1
  | .r0qr _ | .r1qr => 2
  | _ => 0

end PredIdx

/-! ## Section 2: `VSpec` and `R̃₀` helpers for `predQ0`, `predQ1`, `predV`, `predZ` -/

section QEntries

variable (R : Type) [CommRing R]

lemma predQ0_spec (D : PredZeroData R) (k : Fin 3) :
    VSpec R 5 6 0 (predQ0 R D k .q0x) ∧ VSpec R 5 6 0 (predQ0 R D k .q0y) ∧
    VSpec R 5 7 (-1) (predQ0 R D k .q0r) := by
  fin_cases k
  · exact ⟨D.q0.h₆_spec, VSpec.ofC0 (c0_aq0 R 0), D.q0.h₇_spec⟩
  · exact ⟨VSpec.ofC0 (c0_aq0 R 0), VSpec.ofC0 (c0_aq0 R 1),
      (VSpec.ofHS (HasSpec.ofLabel R (.qR 0 0) rfl)).neg⟩
  · exact ⟨VSpec.ofC0 (c0_aq0 R 1), VSpec.ofC0 (c0_aq0 R 2),
      (VSpec.ofHS (HasSpec.ofLabel R (.qR 0 1) rfl)).neg⟩

lemma predQ1_spec (D : PredInfData R) (k : Fin 3) :
    VSpec R 5 6 0 (predQ1 R D k .q0x) ∧ VSpec R 5 6 0 (predQ1 R D k .q0y) ∧
    VSpec R 5 7 (-1) (predQ1 R D k .q0r) := by
  fin_cases k
  · exact ⟨VSpec.ofC0 (c0_aq1 R 0), VSpec.ofC0 (c0_aq1 R 1),
      (VSpec.ofHS (HasSpec.ofLabel R (.qR 1 0) rfl)).neg⟩
  · exact ⟨VSpec.ofC0 (c0_aq1 R 1), VSpec.ofC0 (c0_aq1 R 2),
      (VSpec.ofHS (HasSpec.ofLabel R (.qR 1 1) rfl)).neg⟩
  · exact ⟨VSpec.ofC0 (c0_aq1 R 2), D.q1.h₆_spec, D.q1.h₇_spec.neg⟩

lemma predV_spec (D : PredZeroData R) (k : Fin 4) :
    VSpec R 5 6 0 (predV R D k .q0x) ∧ VSpec R 5 6 0 (predV R D k .q0y) ∧
    VSpec R 5 7 (-1) (predV R D k .q0r) := by
  fin_cases k
  · exact ⟨D.v.h₆_spec, VSpec.ofC0 (c0_aV R 0), D.v.h₇_spec⟩
  · exact ⟨VSpec.ofC0 (c0_aV R 0), VSpec.ofC0 (c0_aV R 1),
      (VSpec.ofHS (HasSpec.ofLabel R (.vzR 0 0) rfl)).neg⟩
  · exact ⟨VSpec.ofC0 (c0_aV R 1), VSpec.ofC0 (c0_aV R 2),
      (VSpec.ofHS (HasSpec.ofLabel R (.vzR 0 1) rfl)).neg⟩
  · exact ⟨VSpec.ofC0 (c0_aV R 2), VSpec.ofC0 (c0_aV R 3),
      (VSpec.ofHS (HasSpec.ofLabel R (.vzR 0 2) rfl)).neg⟩

lemma predZ_spec (D : PredInfData R) (k : Fin 4) :
    VSpec R 5 6 0 (predZ R D k .q0x) ∧ VSpec R 5 6 0 (predZ R D k .q0y) ∧
    VSpec R 5 7 (-1) (predZ R D k .q0r) := by
  fin_cases k
  · exact ⟨VSpec.ofC0 (c0_aZ R 0), VSpec.ofC0 (c0_aZ R 1),
      (VSpec.ofHS (HasSpec.ofLabel R (.vzR 1 0) rfl)).neg⟩
  · exact ⟨VSpec.ofC0 (c0_aZ R 1), VSpec.ofC0 (c0_aZ R 2),
      (VSpec.ofHS (HasSpec.ofLabel R (.vzR 1 1) rfl)).neg⟩
  · exact ⟨VSpec.ofC0 (c0_aZ R 2), VSpec.ofC0 (c0_aZ R 3),
      (VSpec.ofHS (HasSpec.ofLabel R (.vzR 1 2) rfl)).neg⟩
  · exact ⟨VSpec.ofC0 (c0_aZ R 3), D.z.h₆_spec, D.z.h₇_spec.neg⟩

lemma predQ0_overlap (D : PredZeroData R) (k : Fin 2) :
    predQ0 R D k.castSucc .q0y = predQ0 R D k.succ .q0x := by
  fin_cases k <;> rfl

lemma predQ1_overlap (D : PredInfData R) (k : Fin 2) :
    predQ1 R D k.castSucc .q0y = predQ1 R D k.succ .q0x := by
  fin_cases k <;> rfl

lemma predV_overlap (D : PredZeroData R) (k : Fin 3) :
    predV R D k.castSucc .q0y = predV R D k.succ .q0x := by
  fin_cases k <;> rfl

lemma predZ_overlap (D : PredInfData R) (k : Fin 3) :
    predZ R D k.castSucc .q0y = predZ R D k.succ .q0x := by
  fin_cases k <;> rfl

/-- Generic `r0q` (`Fin 3`) entry of a map `H → Q(-1)(-1)₀ = fib(Q₀³ → Q₁²)` built from an
overlapping family `f : Fin (n + 1) → PredQIdx → (vAlg R).A`. -/
def qR0S {n : ℕ} (f : Fin (n + 1) → PredQIdx → (vAlg R).A) (k : Fin n) : Fin 3 → (vAlg R).A
  | 0 => f k.castSucc .q0x
  | 1 => f k.castSucc .q0y
  | 2 => f k.succ .q0y

/-- Generic `r0qr` (`Fin 2`) entry of a map `H → Q(-1)(-1)₀ = fib(Q₀³ → Q₁²)`. -/
def qR0R {n : ℕ} (f : Fin (n + 1) → PredQIdx → (vAlg R).A) (k : Fin n) : Fin 2 → (vAlg R).A
  | 0 => f k.castSucc .q0r
  | 1 => f k.succ .q0r

private lemma qR0_spec {n : ℕ} (f : Fin (n + 1) → PredQIdx → (vAlg R).A)
    (hf : ∀ k, VSpec R 5 6 0 (f k .q0x) ∧ VSpec R 5 6 0 (f k .q0y) ∧ VSpec R 5 7 (-1) (f k .q0r))
    (k : Fin n) :
    (∀ j : Fin 3, VSpec R 5 6 0 (qR0S R f k j)) ∧
    (∀ j : Fin 2, VSpec R 5 7 (-1) (qR0R R f k j)) := by
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · fin_cases j
    · exact (hf k.castSucc).1
    · exact (hf k.castSucc).2.1
    · exact (hf k.succ).2.1
  · fin_cases j
    · exact (hf k.castSucc).2.2
    · exact (hf k.succ).2.2

private lemma qR0_closed {n : ℕ} (f : Fin (n + 1) → PredQIdx → (vAlg R).A)
    (hfc : ∀ k, (vAlg R).d (f k .q0x) = 0 ∧ (vAlg R).d (f k .q0y) = 0 ∧
      f k .q0x * p1V R (yQ R) - f k .q0y * p1V R (xQ R) + (vAlg R).d (f k .q0r) = 0)
    (hov : ∀ k : Fin n, f k.castSucc .q0y = f k.succ .q0x) (k : Fin n) :
    (∀ j : Fin 3, (vAlg R).d (qR0S R f k j) = 0) ∧
    (∀ j : Fin 2, qR0S R f k j.castSucc * p1V R (yQ R) - qR0S R f k j.succ * p1V R (xQ R) +
      (vAlg R).d (qR0R R f k j) = 0) := by
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · fin_cases j
    · exact (hfc k.castSucc).1
    · exact (hfc k.castSucc).2.1
    · exact (hfc k.succ).2.1
  · fin_cases j
    · exact (hfc k.castSucc).2.2
    · change f k.castSucc .q0y * p1V R (yQ R) - f k.succ .q0y * p1V R (xQ R) +
        (vAlg R).d (f k.succ .q0r) = 0
      rw [hov k]
      exact (hfc k.succ).2.2

/-- Exact MC cancellation helper for a single `E → fib(Q₀² → Q₁)` block (with `t` on the left). -/
private lemma mc_fibQ_block {fx fy fr : (vAlg R).A}
    (hcl : fx * p1V R (yQ R) - fy * p1V R (xQ R) + (vAlg R).d fr = 0) :
    p1V R (at_ R) * fx * -p1V R (yQ R) + p1V R (at_ R) * fy * p1V R (xQ R) +
      ((0 : ℤ).negOnePow : ℤ) • (vAlg R).d (-(p1V R (at_ R) * fr)) = 0 := by
  have ht := VClosed0.ofC0 (c0_t (withPin := true) R)
  rw [Int.negOnePow_zero, Units.val_one, one_zsmul, vd_neg,
    vd_mul0_cl R ht.spec.mem ht.closed]
  have h := congrArg (fun z ↦ -(p1V R (at_ R) * z)) hcl
  simp only [mul_add, mul_sub, mul_neg, neg_add, neg_sub, mul_zero, neg_zero, mul_assoc] at h ⊢
  rw [← h]; abel

private lemma mc_fibQ_block_neg {fx fy fr : (vAlg R).A}
    (hcl : fx * p1V R (yQ R) - fy * p1V R (xQ R) + (vAlg R).d fr = 0) :
    -(p1V R (at_ R) * fx) * -p1V R (yQ R) + -(p1V R (at_ R) * fy) * p1V R (xQ R) +
      ((0 : ℤ).negOnePow : ℤ) • (vAlg R).d (p1V R (at_ R) * fr) = 0 := by
  have h := congrArg Neg.neg (mc_fibQ_block R hcl)
  simp only [neg_add, neg_neg, neg_mul, smul_neg, vd_neg, neg_zero] at h ⊢
  exact h

end QEntries

/-! ## Section 3: `TwistCol.Data` for `p1PredData` -/

section PredDataDef

variable (R : Type) [CommRing R]

/-- Internal differential matrix of `p1PredData R D` over `vAlg R`. -/
def p1PredDelta (D : PredData R) (j i : PredIdx) : (vAlg R).A :=
  match j, i with
  -- `P(1)₁ = cone(P₀ → P₁²)`
  | .p1r, .p1x => p1V R (yP R)
  | .p1r, .p1y => -p1V R (xP R)
  -- `R̃₀ = fib(E²⊗k² ⊕ E⊗k³ → fib(Q₀³ → Q₁²))`
  | .r0a k, .r0q r => p1V R (at_ R) * qR0S R (predQ0 R D.zero) k r
  | .r0a k, .r0qr r => -(p1V R (at_ R) * qR0R R (predQ0 R D.zero) k r)
  | .r0b k, .r0q r => p1V R (at_ R) * qR0S R (predQ1 R D.inf) k r
  | .r0b k, .r0qr r => -(p1V R (at_ R) * qR0R R (predQ1 R D.inf) k r)
  | .r0c k, .r0q r => -(p1V R (at_ R) * qR0S R (predV R D.zero) k r)
  | .r0c k, .r0qr r => p1V R (at_ R) * qR0R R (predV R D.zero) k r
  | .r0q 0, .r0qr 0 => -p1V R (yQ R)
  | .r0q 1, .r0qr 0 => p1V R (xQ R)
  | .r0q 1, .r0qr 1 => -p1V R (yQ R)
  | .r0q 2, .r0qr 1 => p1V R (xQ R)
  -- `R̃₁ = fib(E²⊗k³ ⊕ E⊗k⁴ → fib(Q₀² → Q₁))`
  | .r1a k, .r1qx => p1V R (at_ R) * predQ0 R D.zero k .q0x
  | .r1a k, .r1qy => p1V R (at_ R) * predQ0 R D.zero k .q0y
  | .r1a k, .r1qr => -(p1V R (at_ R) * predQ0 R D.zero k .q0r)
  | .r1b k, .r1qx => p1V R (at_ R) * predQ1 R D.inf k .q0x
  | .r1b k, .r1qy => p1V R (at_ R) * predQ1 R D.inf k .q0y
  | .r1b k, .r1qr => -(p1V R (at_ R) * predQ1 R D.inf k .q0r)
  | .r1c k, .r1qx => -(p1V R (at_ R) * predV R D.zero k .q0x)
  | .r1c k, .r1qy => -(p1V R (at_ R) * predV R D.zero k .q0y)
  | .r1c k, .r1qr => p1V R (at_ R) * predV R D.zero k .q0r
  | .r1qx, .r1qr => -p1V R (yQ R)
  | .r1qy, .r1qr => p1V R (xQ R)
  -- `Q(-1)₀ = fib(Q₀² → Q₁)`
  | .q0x, .q0r => p1V R (yQ R)
  | .q0y, .q0r => -p1V R (xQ R)
  | _, _ => 0

theorem p1PredDelta_wt (D : PredData R) (j i : PredIdx) (h : p1PredDelta R D j i ≠ 0) :
    j.wt < i.wt := by
  unfold p1PredDelta at h
  split at h
  all_goals first | exact (h rfl).elim | simp [PredIdx.wt]

theorem p1PredDelta_vert (D : PredData R) (j i : PredIdx) (h : j.vert ≠ i.vert) :
    p1PredDelta R D j i = 0 := by
  unfold p1PredDelta
  split
  all_goals first | rfl | exact absurd rfl h

theorem p1PredDelta_spec (D : PredData R) (j i : PredIdx) :
    VSpec R j.base i.base (i.deg - j.deg + 1) (p1PredDelta R D j i) := by
  have ht : VSpec R 4 5 0 (p1V R (at_ R)) := VSpec.ofC0 (c0_t (withPin := true) R)
  have hq0 := qR0_spec R (predQ0 R D.zero) (predQ0_spec R D.zero)
  have hq1 := qR0_spec R (predQ1 R D.inf) (predQ1_spec R D.inf)
  have hv := qR0_spec R (predV R D.zero) (predV_spec R D.zero)
  unfold p1PredDelta
  split
  · exact VSpec.ofC0 (c0_yP R)
  · exact (VSpec.ofC0 (c0_xP R)).neg
  · exact ht.mul ((hq0 _).1 _)
  · exact (ht.mul ((hq0 _).2 _)).neg
  · exact ht.mul ((hq1 _).1 _)
  · exact (ht.mul ((hq1 _).2 _)).neg
  · exact (ht.mul ((hv _).1 _)).neg
  · exact ht.mul ((hv _).2 _)
  · exact (VSpec.ofC0 (c0_yQ R)).neg
  · exact VSpec.ofC0 (c0_xQ R)
  · exact (VSpec.ofC0 (c0_yQ R)).neg
  · exact VSpec.ofC0 (c0_xQ R)
  · exact ht.mul (predQ0_spec R D.zero _).1
  · exact ht.mul (predQ0_spec R D.zero _).2.1
  · exact (ht.mul (predQ0_spec R D.zero _).2.2).neg
  · exact ht.mul (predQ1_spec R D.inf _).1
  · exact ht.mul (predQ1_spec R D.inf _).2.1
  · exact (ht.mul (predQ1_spec R D.inf _).2.2).neg
  · exact (ht.mul (predV_spec R D.zero _).1).neg
  · exact (ht.mul (predV_spec R D.zero _).2.1).neg
  · exact ht.mul (predV_spec R D.zero _).2.2
  · exact (VSpec.ofC0 (c0_yQ R)).neg
  · exact VSpec.ofC0 (c0_xQ R)
  · exact VSpec.ofC0 (c0_yQ R)
  · exact (VSpec.ofC0 (c0_xQ R)).neg
  · exact VSpec.zero

lemma sum_predIdx {M : Type*} [AddCommMonoid M] (f : PredIdx → M) :
    ∑ l : PredIdx, f l =
      f .p0 + f .p1r + f .p1x + f .p1y +
      f (.r0a 0) + f (.r0a 1) + f (.r0b 0) + f (.r0b 1) +
        f (.r0c 0) + f (.r0c 1) + f (.r0c 2) +
        f (.r0q 0) + f (.r0q 1) + f (.r0q 2) + f (.r0qr 0) + f (.r0qr 1) +
      f (.r1a 0) + f (.r1a 1) + f (.r1a 2) + f (.r1b 0) + f (.r1b 1) + f (.r1b 2) +
        f (.r1c 0) + f (.r1c 1) + f (.r1c 2) + f (.r1c 3) +
        f .r1qx + f .r1qy + f .r1qr +
      f .e + f .h + f .q0x + f .q0y + f .q0r + f .q1 := by
  change PredIdx.all.toFinset.sum f = _
  rw [List.sum_toFinset _ PredIdx.nodup_all]
  simp only [PredIdx.all, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    add_assoc]

private lemma sum_eq_pair {α : Type*} [Fintype α] [DecidableEq α] {M : Type*} [AddCommMonoid M]
    (a b : α) (hab : a ≠ b) (f : α → M) (h : ∀ x, x ≠ a → x ≠ b → f x = 0) :
    ∑ x, f x = f a + f b := by
  rw [Finset.sum_eq_add a b hab (fun x _ hx ↦ h x hx.1 hx.2) (by simp) (by simp)]

private lemma p1PredDelta_closed_deg0 (D : PredData R) (j i : PredIdx) (hwt : j.wt + 1 = i.wt) :
    (vAlg R).d (p1PredDelta R D j i) = 0 := by
  have ht := VClosed0.ofC0 (c0_t (withPin := true) R)
  have hq0 := qR0_closed R (predQ0 R D.zero) (predQ0_closed R D.zero) (predQ0_overlap R D.zero)
  have hq1 := qR0_closed R (predQ1 R D.inf) (predQ1_closed R D.inf) (predQ1_overlap R D.inf)
  have hv := qR0_closed R (predV R D.zero) (predV_closed R D.zero) (predV_overlap R D.zero)
  unfold p1PredDelta
  split
  · exact (VClosed0.ofC0 (c0_yP R)).closed
  · rw [vd_neg, (VClosed0.ofC0 (c0_xP R)).closed, neg_zero]
  · exact vd_mul_cl R ht.spec.mem ht.closed ((hq0 _).1 _)
  · simp [PredIdx.wt] at hwt
  · exact vd_mul_cl R ht.spec.mem ht.closed ((hq1 _).1 _)
  · simp [PredIdx.wt] at hwt
  · rw [vd_neg, vd_mul_cl R ht.spec.mem ht.closed ((hv _).1 _), neg_zero]
  · simp [PredIdx.wt] at hwt
  · rw [vd_neg, (VClosed0.ofC0 (c0_yQ R)).closed, neg_zero]
  · exact (VClosed0.ofC0 (c0_xQ R)).closed
  · rw [vd_neg, (VClosed0.ofC0 (c0_yQ R)).closed, neg_zero]
  · exact (VClosed0.ofC0 (c0_xQ R)).closed
  · exact vd_mul_cl R ht.spec.mem ht.closed (predQ0_closed R D.zero _).1
  · exact vd_mul_cl R ht.spec.mem ht.closed (predQ0_closed R D.zero _).2.1
  · simp [PredIdx.wt] at hwt
  · exact vd_mul_cl R ht.spec.mem ht.closed (predQ1_closed R D.inf _).1
  · exact vd_mul_cl R ht.spec.mem ht.closed (predQ1_closed R D.inf _).2.1
  · simp [PredIdx.wt] at hwt
  · rw [vd_neg, vd_mul_cl R ht.spec.mem ht.closed (predV_closed R D.zero _).1, neg_zero]
  · rw [vd_neg, vd_mul_cl R ht.spec.mem ht.closed (predV_closed R D.zero _).2.1, neg_zero]
  · simp [PredIdx.wt] at hwt
  · rw [vd_neg, (VClosed0.ofC0 (c0_yQ R)).closed, neg_zero]
  · exact (VClosed0.ofC0 (c0_xQ R)).closed
  · exact (VClosed0.ofC0 (c0_yQ R)).closed
  · rw [vd_neg, (VClosed0.ofC0 (c0_xQ R)).closed, neg_zero]
  · exact vd_zero R

lemma p1PredDelta_in_wt0 (D : PredData R) (a : PredIdx) (h : a.wt = 0) (j : PredIdx) :
    p1PredDelta R D j a = 0 := by
  by_contra hne; have := p1PredDelta_wt R D j a hne; omega

lemma p1PredDelta_out_zero (D : PredData R) (b : PredIdx)
    (h : b = .p0 ∨ b = .p1x ∨ b = .p1y ∨ b = .r1qr ∨ b = .e ∨ b = .h ∨ b = .q0r ∨ b = .q1)
    (l : PredIdx) : p1PredDelta R D b l = 0 := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (cases l <;> rfl)

theorem p1PredDelta_mc (D : PredData R) (j l : PredIdx) :
    ∑ i : PredIdx, p1PredDelta R D j i * p1PredDelta R D i l +
      ((j.deg).negOnePow : ℤ) • (vAlg R).d (p1PredDelta R D j l) = 0 := by
  by_cases hstep : j.wt + 2 = l.wt
  · have hq0 := qR0_closed R (predQ0 R D.zero) (predQ0_closed R D.zero) (predQ0_overlap R D.zero)
    have hq1 := qR0_closed R (predQ1 R D.inf) (predQ1_closed R D.inf) (predQ1_overlap R D.inf)
    have hv := qR0_closed R (predV R D.zero) (predV_closed R D.zero) (predV_overlap R D.zero)
    have hr0_0 : ∀ j0 : PredIdx, j0.wt = 0 →
        ∑ i : PredIdx, p1PredDelta R D j0 i * p1PredDelta R D i (.r0qr 0) =
          p1PredDelta R D j0 (.r0q 0) * (-p1V R (yQ R)) +
          p1PredDelta R D j0 (.r0q 1) * p1V R (xQ R) := by
      intro j0 _
      rw [Finset.sum_eq_add (.r0q 0) (.r0q 1) (by decide) _ (by simp) (by simp)]
      · rfl
      · intro x _ hx
        by_cases hxv : x.vert = 2
        · cases x with
          | r0q r =>
            fin_cases r
            · exact absurd rfl hx.1
            · exact absurd rfl hx.2
            · change _ * 0 = 0; exact mul_zero _
          | r0a _ | r0b _ | r0c _ => rw [p1PredDelta_in_wt0 R D _ rfl, zero_mul]
          | r0qr r => fin_cases r <;> rw [show p1PredDelta R D (.r0qr _) (.r0qr 0) = 0 from rfl, mul_zero]
          | _ => simp [PredIdx.vert] at hxv
        · rw [p1PredDelta_vert R D x (.r0qr 0) hxv, mul_zero]
    have hr0_1 : ∀ j0 : PredIdx, j0.wt = 0 →
        ∑ i : PredIdx, p1PredDelta R D j0 i * p1PredDelta R D i (.r0qr 1) =
          p1PredDelta R D j0 (.r0q 1) * (-p1V R (yQ R)) +
          p1PredDelta R D j0 (.r0q 2) * p1V R (xQ R) := by
      intro j0 _
      rw [Finset.sum_eq_add (.r0q 1) (.r0q 2) (by decide) _ (by simp) (by simp)]
      · rfl
      · intro x _ hx
        by_cases hxv : x.vert = 2
        · cases x with
          | r0q r =>
            fin_cases r
            · change _ * 0 = 0; exact mul_zero _
            · exact absurd rfl hx.1
            · exact absurd rfl hx.2
          | r0a _ | r0b _ | r0c _ => rw [p1PredDelta_in_wt0 R D _ rfl, zero_mul]
          | r0qr r => fin_cases r <;> rw [show p1PredDelta R D (.r0qr _) (.r0qr 1) = 0 from rfl, mul_zero]
          | _ => simp [PredIdx.vert] at hxv
        · rw [p1PredDelta_vert R D x (.r0qr 1) hxv, mul_zero]
    have hr1 : ∀ j0 : PredIdx, j0.wt = 0 →
        ∑ i : PredIdx, p1PredDelta R D j0 i * p1PredDelta R D i .r1qr =
          p1PredDelta R D j0 .r1qx * (-p1V R (yQ R)) +
          p1PredDelta R D j0 .r1qy * p1V R (xQ R) := by
      intro j0 _
      rw [Finset.sum_eq_add .r1qx .r1qy (by decide) _ (by simp) (by simp)]
      · rfl
      · intro x _ hx
        by_cases hxv : x.vert = 3
        · cases x with
          | r1qx => exact absurd rfl hx.1
          | r1qy => exact absurd rfl hx.2
          | r1qr => rw [show p1PredDelta R D .r1qr .r1qr = 0 from rfl, mul_zero]
          | r1a _ | r1b _ | r1c _ => rw [p1PredDelta_in_wt0 R D _ rfl, zero_mul]
          | _ => simp [PredIdx.vert] at hxv
        · rw [p1PredDelta_vert R D x .r1qr hxv, mul_zero]
    cases l with
    | r0qr r =>
      have hjwt : j.wt = 0 := by simp [PredIdx.wt] at hstep; omega
      by_cases hjv : j.vert = 2
      · fin_cases r
        · change ∑ i, p1PredDelta R D j i * p1PredDelta R D i (.r0qr 0) + _ = 0
          rw [hr0_0 j hjwt]; cases j with
          | r0a k => exact mc_fibQ_block R ((hq0 k).2 0)
          | r0b k => exact mc_fibQ_block R ((hq1 k).2 0)
          | r0c k => exact mc_fibQ_block_neg R ((hv k).2 0)
          | _ => simp [PredIdx.vert, PredIdx.wt] at hjv hjwt
        · change ∑ i, p1PredDelta R D j i * p1PredDelta R D i (.r0qr 1) + _ = 0
          rw [hr0_1 j hjwt]; cases j with
          | r0a k => exact mc_fibQ_block R ((hq0 k).2 1)
          | r0b k => exact mc_fibQ_block R ((hq1 k).2 1)
          | r0c k => exact mc_fibQ_block_neg R ((hv k).2 1)
          | _ => simp [PredIdx.vert, PredIdx.wt] at hjv hjwt
      · fin_cases r
        · change ∑ i, p1PredDelta R D j i * p1PredDelta R D i (.r0qr 0) +
            ((j.deg).negOnePow : ℤ) • (vAlg R).d (p1PredDelta R D j (.r0qr 0)) = 0
          rw [hr0_0 j hjwt, p1PredDelta_vert R D j (.r0q 0) hjv,
            p1PredDelta_vert R D j (.r0q 1) hjv, p1PredDelta_vert R D j (.r0qr 0) hjv]
          simp [vd_zero]
        · change ∑ i, p1PredDelta R D j i * p1PredDelta R D i (.r0qr 1) +
            ((j.deg).negOnePow : ℤ) • (vAlg R).d (p1PredDelta R D j (.r0qr 1)) = 0
          rw [hr0_1 j hjwt, p1PredDelta_vert R D j (.r0q 1) hjv,
            p1PredDelta_vert R D j (.r0q 2) hjv, p1PredDelta_vert R D j (.r0qr 1) hjv]
          simp [vd_zero]
    | r1qr =>
      have hjwt : j.wt = 0 := by simp [PredIdx.wt] at hstep; omega
      by_cases hjv : j.vert = 3
      · rw [hr1 j hjwt]; cases j with
        | r1a k => exact mc_fibQ_block R (predQ0_closed R D.zero k).2.2
        | r1b k => exact mc_fibQ_block R (predQ1_closed R D.inf k).2.2
        | r1c k => exact mc_fibQ_block_neg R (predV_closed R D.zero k).2.2
        | _ => simp [PredIdx.vert, PredIdx.wt] at hjv hjwt
      · rw [hr1 j hjwt, p1PredDelta_vert R D j .r1qx hjv, p1PredDelta_vert R D j .r1qy hjv,
          p1PredDelta_vert R D j .r1qr hjv]; simp [vd_zero]
    | _ => simp [PredIdx.wt] at hstep
  · have hsum : ∑ i : PredIdx, p1PredDelta R D j i * p1PredDelta R D i l = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        by_cases h1 : p1PredDelta R D j i = 0
        · rw [h1, zero_mul]
        · by_cases h2 : p1PredDelta R D i l = 0
          · rw [h2, mul_zero]
          · have w1 := p1PredDelta_wt R D j i h1
            have w2 := p1PredDelta_wt R D i l h2
            have wl : l.wt ≤ 2 := by cases l <;> simp [PredIdx.wt]
            omega
    rw [hsum, zero_add]
    by_cases h1 : j.wt + 1 = l.wt
    · rw [p1PredDelta_closed_deg0 R D j l h1, smul_zero]
    · have h0 : p1PredDelta R D j l = 0 := by
        by_contra hne
        have w := p1PredDelta_wt R D j l hne
        have wl : l.wt ≤ 2 := by cases l <;> simp [PredIdx.wt]
        omega
      rw [h0, vd_zero, smul_zero]

/-- The 35-generator predecessor `TwistCol.Data` over `vAlg R` parameterized by `D : PredData R`. -/
def p1PredData (D : PredData R) : TwistCol.Data (vAlg R) PredIdx where
  deg := PredIdx.deg
  f i := eV R i.base
  f_mem i := eV_mem R i.base
  f_idem i := eV_idem R i.base
  f_d i := eV_d R i.base
  δ := p1PredDelta R D
  δ_mem j i := (p1PredDelta_spec R D j i).mem
  δ_left j i := (p1PredDelta_spec R D j i).left
  δ_right j i := (p1PredDelta_spec R D j i).right
  mc := p1PredDelta_mc R D

theorem p1PredData_wt (D : PredData R) (j i : PredIdx) (h : (p1PredData R D).δ j i ≠ 0) :
    j.wt < i.wt :=
  p1PredDelta_wt R D j i h

end PredDataDef

/-! ## Section 4: `pSingle` / `pIdem` matrix algebra over `vAlg R` -/

section PMatOps

variable (R : Type) [CommRing R] {D : PredData R}

/-- Shorthand for an endomorphism matrix of `p1PredData R D`. -/
abbrev PMat (R : Type) [CommRing R] (D : PredData R) := TwistEnd.Mat (p1PredData R D)

/-- Shorthand for a single-entry matrix `E_{a, b}(x)` cut by `eV a.base` and `eV b.base`. -/
abbrev pSingle (a b : PredIdx) (x : (vAlg R).A) : PMat R D :=
  TwistEnd.single (p1PredData R D) a b x

/-- Vertex idempotent `e_k` in `PMat R D`. -/
def pIdem (k : Fin 8) : PMat R D :=
  ∑ i : PredIdx, if i.vert = k then pSingle R (D := D) i i (eV R i.base) else 0

/-- View an entry of `PMat R D` as an element of `(vAlg R).A`. -/
abbrev pVal (M : PMat R D) (j i : PredIdx) : (vAlg R).A :=
  TwistEnd.val (p1PredData R D) M j i

/-- Differential on `PMat R D`. -/
abbrev pD (M : PMat R D) : PMat R D :=
  TwistEnd.dLin (p1PredData R D) M

/-- Entry of `pD M` for a homogeneous matrix `M` of degree `m`. -/
lemma val_pD_homog {m : ℤ} {M : PMat R D} (hM : M ∈ TwistEnd.gr (p1PredData R D) m)
    (j l : PredIdx) :
    pVal R (pD R M) j l =
      ∑ i : PredIdx, p1PredDelta R D j i * pVal R M i l +
        (j.deg.negOnePow : ℤ) • (vAlg R).d (pVal R M j l) -
        (m.negOnePow : ℤ) • ∑ i : PredIdx, pVal R M j i * p1PredDelta R D i l :=
  TwistEnd.val_dLin_homog (p1PredData R D) hM j l

lemma pVal_ext {M N : PMat R D} (h : ∀ j i, pVal R M j i = pVal R N j i) : M = N :=
  TwistEnd.ext _ h

lemma val_pSingle (a b j i : PredIdx) (x : (vAlg R).A) :
    pVal R (pSingle R (D := D) a b x) j i =
      if j = a ∧ i = b then eV R a.base * x * eV R b.base else 0 := rfl

lemma val_pSingle_spec {a b : PredIdx} {d : ℤ} {x : (vAlg R).A}
    (hx : VSpec R a.base b.base d x) (j i : PredIdx) :
    pVal R (pSingle R (D := D) a b x) j i = if j = a ∧ i = b then x else 0 := by
  rw [val_pSingle, hx.left, hx.right]

lemma pSingle_mem {a b : PredIdx} {m : ℤ} {x : (vAlg R).A}
    (hx : x ∈ (vAlg R).grading (m + b.deg - a.deg)) :
    pSingle R (D := D) a b x ∈ TwistEnd.gr (p1PredData R D) m := by
  have hm := TwistEnd.single_mem (p1PredData R D) a b hx
  have hd : m + b.deg - a.deg - b.deg + a.deg = m := by ring
  exact hd ▸ hm

lemma pSingle_mem_spec {a b : PredIdx} {va vb : Fin 8} {q m : ℤ} {x : (vAlg R).A}
    (hx : VSpec R va vb q x) (hm : q = m + b.deg - a.deg := by simp [PredIdx.deg]) :
    pSingle R (D := D) a b x ∈ TwistEnd.gr (p1PredData R D) m :=
  pSingle_mem R (hm ▸ hx.mem)

lemma pVal_add (M N : PMat R D) (j i : PredIdx) : pVal R (M + N) j i = pVal R M j i + pVal R N j i := rfl
lemma pVal_sub (M N : PMat R D) (j i : PredIdx) : pVal R (M - N) j i = pVal R M j i - pVal R N j i := rfl
lemma pVal_neg (M : PMat R D) (j i : PredIdx) : pVal R (-M) j i = -pVal R M j i := rfl
lemma pVal_zsmul (c : ℤ) (M : PMat R D) (j i : PredIdx) : pVal R (c • M) j i = c • pVal R M j i := rfl
lemma pVal_sum {α : Type*} (s : Finset α) (g : α → PMat R D) (j i : PredIdx) :
    pVal R (∑ a ∈ s, g a) j i = ∑ a ∈ s, pVal R (g a) j i := TwistEnd.val_sum _ s g j i
lemma pVal_mul (M N : PMat R D) (j i : PredIdx) :
    pVal R (M * N) j i = ∑ l, pVal R M j l * pVal R N l i := rfl

lemma pSingle_zero (a b : PredIdx) : pSingle R (D := D) a b 0 = 0 :=
  pVal_ext R fun j i ↦ by rw [val_pSingle, mul_zero, zero_mul, ite_self]; rfl

lemma pSingle_add (a b : PredIdx) (x y : (vAlg R).A) :
    pSingle R (D := D) a b (x + y) = pSingle R a b x + pSingle R a b y :=
  pVal_ext R fun j i ↦ by
    rw [pVal_add, val_pSingle, val_pSingle, val_pSingle]; split_ifs <;> simp [mul_add, add_mul]

lemma pSingle_neg (a b : PredIdx) (x : (vAlg R).A) :
    pSingle R (D := D) a b (-x) = -pSingle R a b x :=
  pVal_ext R fun j i ↦ by
    rw [pVal_neg, val_pSingle, val_pSingle]; split_ifs <;> simp

lemma pSingle_sub (a b : PredIdx) (x y : (vAlg R).A) :
    pSingle R (D := D) a b (x - y) = pSingle R a b x - pSingle R a b y := by
  rw [sub_eq_add_neg, pSingle_add, pSingle_neg, sub_eq_add_neg]

lemma pSingle_mul (a b a' b' : PredIdx) (x y : (vAlg R).A) :
    pSingle R (D := D) a b x * pSingle R a' b' y =
      if b = a' then pSingle R a b' (x * eV R b.base * y) else 0 := by
  refine pVal_ext R fun j i ↦ ?_
  rw [pVal_mul, Finset.sum_eq_single b
    (fun l _ hl ↦ by rw [val_pSingle, ite_eq_right (fun ⟨_, h⟩ ↦ hl h), zero_mul]) (by simp),
    val_pSingle, val_pSingle]
  by_cases hbc : b = a'
  · subst hbc; rw [ite_eq_left rfl, val_pSingle]
    by_cases hji : j = a ∧ i = b'
    · rcases hji with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte, mul_assoc]
      rw [← mul_assoc (eV R b.base), eV_idem]
    · rw [ite_eq_right hji]
      by_cases hja : j = a
      · have hib : i ≠ b' := fun h ↦ hji ⟨hja, h⟩
        simp [hja, hib]
      · simp [hja]
  · simp [hbc]; rfl

lemma pSingle_mul_eq (a b b' : PredIdx) {d : ℤ} {x : (vAlg R).A}
    (hx : VSpec R a.base b.base d x) (y : (vAlg R).A) :
    pSingle R (D := D) a b x * pSingle R b b' y = pSingle R a b' (x * y) := by
  rw [pSingle_mul, if_pos rfl, hx.right]

lemma pSingle_mul_ne {a b a' b' : PredIdx} (h : b ≠ a') (x y : (vAlg R).A) :
    pSingle R (D := D) a b x * pSingle R a' b' y = 0 := by
  rw [pSingle_mul, if_neg h]

lemma pSingle_mul_eL (a b : PredIdx) {d : ℤ} {y : (vAlg R).A}
    (hy : VSpec R a.base b.base d y) (a₀ : PredIdx) (ha : a₀.base = a.base) :
    pSingle R (D := D) a₀ a (eV R a.base) * pSingle R a b y = pSingle R a₀ b y := by
  rw [pSingle_mul, if_pos rfl, eV_idem, hy.left]

lemma pSingle_mul_eR (a b : PredIdx) {d : ℤ} {x : (vAlg R).A}
    (hx : VSpec R a.base b.base d x) (b₀ : PredIdx) :
    pSingle R (D := D) a b x * pSingle R b b₀ (eV R b.base) = pSingle R a b₀ x := by
  rw [pSingle_mul, if_pos rfl, hx.right, hx.right]

lemma val_pIdem (k : Fin 8) (j i : PredIdx) :
    pVal R (pIdem R (D := D) k) j i = if j = i ∧ j.vert = k then eV R j.base else 0 := by
  unfold pIdem; rw [pVal_sum]
  rw [Finset.sum_eq_single j (fun l _ hl ↦ by
    split_ifs
    · rw [val_pSingle, ite_eq_right (fun ⟨h, _⟩ ↦ hl h.symm)]
    · rfl) (by simp)]
  by_cases hv : j.vert = k
  · rw [ite_eq_left hv, val_pSingle]
    by_cases hji : j = i
    · subst hji; simp [hv, eV_idem]
    · simp [hji, Ne.symm hji]
  · rw [ite_eq_right hv]; change 0 = _; simp [hv]

lemma pIdem_mem (k : Fin 8) : pIdem R (D := D) k ∈ TwistEnd.gr (p1PredData R D) 0 := fun j i ↦ by
  change pVal R (pIdem R k) j i ∈ _; rw [val_pIdem]; split_ifs with h
  · rcases h with ⟨rfl, _⟩
    have hd : (0 : ℤ) + j.deg - j.deg = 0 := by ring
    change eV R j.base ∈ (vAlg R).grading (0 + j.deg - j.deg); rw [hd]; exact eV_mem R j.base
  · exact Submodule.zero_mem _

lemma pIdem_mul_pSingle_left (k : Fin 8) (a b : PredIdx) (x : (vAlg R).A) :
    pIdem R (D := D) k * pSingle R a b x = if a.vert = k then pSingle R a b x else 0 := by
  refine pVal_ext R fun j i ↦ ?_
  rw [pVal_mul, Finset.sum_eq_single a
    (fun l _ hl ↦ by rw [val_pSingle, ite_eq_right (fun ⟨h, _⟩ ↦ hl h), mul_zero]) (by simp),
    val_pIdem, val_pSingle]
  by_cases ha : a.vert = k
  · rw [ite_eq_left ha, val_pSingle]
    by_cases hja : j = a
    · subst hja; by_cases hib : i = b
      · subst hib; simp [ha, ← mul_assoc, eV_idem]
      · simp [hib]
    · simp [hja]
  · rw [ite_eq_right ha]; change _ = 0; by_cases hja : j = a <;> simp [hja, ha]

lemma pSingle_mul_pIdem_right (k : Fin 8) (a b : PredIdx) (x : (vAlg R).A) :
    pSingle R (D := D) a b x * pIdem R k = if b.vert = k then pSingle R a b x else 0 := by
  refine pVal_ext R fun j i ↦ ?_
  rw [pVal_mul, Finset.sum_eq_single b
    (fun l _ hl ↦ by rw [val_pSingle, ite_eq_right (fun ⟨_, h⟩ ↦ hl h), zero_mul]) (by simp),
    val_pIdem, val_pSingle]
  by_cases hb : b.vert = k
  · rw [ite_eq_left hb, val_pSingle]
    by_cases hja : j = a
    · subst hja; by_cases hbi : b = i
      · subst hbi; simp [hb, mul_assoc, eV_idem]
      · simp [hbi, Ne.symm hbi]
    · simp [hja]
  · rw [ite_eq_right hb]; change _ = 0; simp [hb]

lemma pIdem_idem (k : Fin 8) : pIdem R (D := D) k * pIdem R k = pIdem R k := by
  refine pVal_ext R fun j i ↦ ?_
  rw [pVal_mul, Finset.sum_eq_single j
    (fun l _ hl ↦ by rw [val_pIdem, ite_eq_right (fun ⟨h, _⟩ ↦ hl h.symm), zero_mul]) (by simp)]
  rw [val_pIdem, val_pIdem]
  by_cases h : j = i ∧ j.vert = k
  · rcases h with ⟨rfl, hv⟩; simp [hv, eV_idem]
  · simp only [h, ↓reduceIte, mul_zero, ite_self]

lemma pIdem_mul_ne {k l : Fin 8} (h : k ≠ l) : pIdem R (D := D) k * pIdem R l = 0 := by
  refine pVal_ext R fun j i ↦ ?_
  rw [pVal_mul, Finset.sum_eq_zero fun r _ ↦ ?_]; · rfl
  rw [val_pIdem, val_pIdem]
  by_cases h1 : j = r ∧ j.vert = k
  · rcases h1 with ⟨rfl, hk⟩
    have hl : ¬ (j = i ∧ j.vert = l) := fun ⟨_, hjl⟩ ↦ h (hk.symm.trans hjl)
    simp [hl]
  · simp [h1]

lemma sum_pIdem : ∑ k : Fin 8, pIdem R (D := D) k = 1 := by
  refine pVal_ext R fun j i ↦ ?_
  rw [pVal_sum, Finset.sum_eq_single j.vert
    (fun k _ hk ↦ by rw [val_pIdem, ite_eq_right (fun ⟨_, h⟩ ↦ hk h.symm)]) (by simp),
    val_pIdem]
  change (if j = i ∧ j.vert = j.vert then eV R j.base else 0) = Matrix.diagonal (fun l : PredIdx ↦ eV R l.base) j i
  by_cases hji : j = i <;> simp [hji]

lemma pIdem_d (k : Fin 8) : pD R (pIdem R (D := D) k) = 0 := by
  refine pVal_ext R fun j l ↦ ?_
  rw [val_pD_homog R (D := D) (pIdem_mem R (D := D) k) j l]
  change _ = 0
  have h1 : ∑ i : PredIdx, p1PredDelta R D j i * pVal R (D := D) (pIdem R (D := D) k) i l =
      if l.vert = k then p1PredDelta R D j l else 0 := by
    rw [Finset.sum_eq_single l
      (fun i _ hi ↦ by rw [val_pIdem, ite_eq_right (fun ⟨h, _⟩ ↦ hi h), mul_zero]) (by simp),
      val_pIdem]
    by_cases hl : l.vert = k
    · simp [hl, (p1PredDelta_spec R D j l).right]
    · simp [hl]
  have h2 : ∑ i : PredIdx, pVal R (D := D) (pIdem R (D := D) k) j i * p1PredDelta R D i l =
      if j.vert = k then p1PredDelta R D j l else 0 := by
    rw [Finset.sum_eq_single j
      (fun i _ hi ↦ by rw [val_pIdem, ite_eq_right (fun ⟨h, _⟩ ↦ hi h.symm), zero_mul]) (by simp),
      val_pIdem]
    by_cases hj : j.vert = k
    · simp [hj, (p1PredDelta_spec R D j l).left]
    · simp [hj]
  have hd : (vAlg R).d (pVal R (D := D) (pIdem R (D := D) k) j l) = 0 := by
    rw [val_pIdem]; split_ifs <;> first | exact eV_d R _ | exact vd_zero R
  rw [h1, h2, hd, smul_zero, add_zero, Int.negOnePow_zero, Units.val_one, one_zsmul]
  by_cases hjl : j.vert = l.vert
  · rw [hjl, sub_self]
  · rw [p1PredDelta_vert R D j l hjl, ite_self, ite_self, sub_self]

lemma pD_add (M N : PMat R D) : pD R (M + N) = pD R M + pD R N := map_add _ M N
lemma pD_sub (M N : PMat R D) : pD R (M - N) = pD R M - pD R N := map_sub _ M N
lemma pD_neg (M : PMat R D) : pD R (-M) = -pD R M := map_neg _ M
lemma pD_zero : pD R (0 : PMat R D) = 0 := map_zero _
lemma pD_sum {α : Type*} (s : Finset α) (g : α → PMat R D) :
    pD R (∑ a ∈ s, g a) = ∑ a ∈ s, pD R (g a) := map_sum _ g s

/-- Differential of `pSingle a b x` for homogeneous `x` of degree `q` (total degree `q - b.deg + a.deg`). -/
lemma dLin_pSingle {a b : PredIdx} {q : ℤ} {x : (vAlg R).A}
    (hx : VSpec R a.base b.base q x) :
    pD R (pSingle R (D := D) a b x) =
      (∑ j : PredIdx, pSingle R j b (p1PredDelta R D j a * x))
      + (a.deg.negOnePow : ℤ) • pSingle R a b ((vAlg R).d x)
      - ((q - b.deg + a.deg).negOnePow : ℤ) •
          (∑ l : PredIdx, pSingle R a l (x * p1PredDelta R D b l)) := by
  have hm : pSingle R (D := D) a b x ∈ TwistEnd.gr (p1PredData R D) (q - b.deg + a.deg) :=
    TwistEnd.single_mem (p1PredData R D) a b hx.mem
  have hdx := hx.d
  refine pVal_ext R fun j l ↦ ?_
  rw [val_pD_homog R (D := D) (M := pSingle R (D := D) a b x) hm j l]
  change _ = pVal R (∑ r : PredIdx, pSingle R r b (p1PredDelta R D r a * x)) j l +
    pVal R ((a.deg.negOnePow : ℤ) • pSingle R a b ((vAlg R).d x)) j l -
    pVal R (((q - b.deg + a.deg).negOnePow : ℤ) •
      ∑ r : PredIdx, pSingle R a r (x * p1PredDelta R D b r)) j l
  have h1 : ∑ i, p1PredDelta R D j i * pVal R (pSingle R (D := D) a b x) i l =
      pVal R (D := D) (∑ r : PredIdx, pSingle R (D := D) r b (p1PredDelta R D r a * x)) j l := by
    rw [pVal_sum,
      Finset.sum_eq_single a (fun i _ hi ↦ by rw [val_pSingle, ite_eq_right (fun ⟨h, _⟩ ↦ hi h), mul_zero]) (by simp),
      Finset.sum_eq_single j (fun r _ hr ↦ by rw [val_pSingle, ite_eq_right (fun ⟨h, _⟩ ↦ hr h.symm)]) (by simp),
      val_pSingle_spec R hx, val_pSingle]
    by_cases hlb : l = b
    · subst hlb; simp only [and_self, ↓reduceIte]; rw [← mul_assoc, (p1PredDelta_spec R D j a).left, mul_assoc, hx.right]
    · simp [hlb]
  have h2 : (j.deg.negOnePow : ℤ) • (vAlg R).d (pVal R (pSingle R (D := D) a b x) j l) =
      pVal R (D := D) ((a.deg.negOnePow : ℤ) • pSingle R (D := D) a b ((vAlg R).d x)) j l := by
    rw [pVal_zsmul, val_pSingle_spec R hx, val_pSingle, hdx.left, hdx.right]
    by_cases hjl : j = a ∧ l = b
    · rcases hjl with ⟨rfl, rfl⟩; simp
    · simp [hjl, vd_zero]
  have h3 : ∑ i, pVal R (pSingle R (D := D) a b x) j i * p1PredDelta R D i l =
      pVal R (D := D) (∑ r : PredIdx, pSingle R (D := D) a r (x * p1PredDelta R D b r)) j l := by
    rw [pVal_sum,
      Finset.sum_eq_single b (fun i _ hi ↦ by rw [val_pSingle, ite_eq_right (fun ⟨_, h⟩ ↦ hi h), zero_mul]) (by simp),
      Finset.sum_eq_single l (fun r _ hr ↦ by rw [val_pSingle, ite_eq_right (fun ⟨_, h⟩ ↦ hr h.symm)]) (by simp),
      val_pSingle_spec R hx, val_pSingle]
    by_cases hja : j = a
    · subst hja; simp only [and_self, ↓reduceIte]; rw [← mul_assoc, hx.left, mul_assoc, (p1PredDelta_spec R D b l).right]
    · simp [hja]
  rw [h1, h2, h3]; rfl

/-- Helper: reduce a `∑ j : PredIdx, pSingle j b (p1PredDelta j a * x)` when `δ _ a = 0`. -/
lemma pSingle_deltaL_zero {a b : PredIdx} (h : ∀ j, p1PredDelta R D j a = 0) (x : (vAlg R).A) :
    ∑ j : PredIdx, pSingle R (D := D) j b (p1PredDelta R D j a * x) = 0 :=
  Finset.sum_eq_zero fun j _ ↦ by rw [h j, zero_mul, pSingle_zero]

/-- Helper: reduce a `∑ l : PredIdx, pSingle a l (x * p1PredDelta b l)` when `δ b _ = 0`. -/
lemma pSingle_deltaR_zero {a b : PredIdx} (h : ∀ l, p1PredDelta R D b l = 0) (x : (vAlg R).A) :
    ∑ l : PredIdx, pSingle R (D := D) a l (x * p1PredDelta R D b l) = 0 :=
  Finset.sum_eq_zero fun l _ ↦ by rw [h l, mul_zero, pSingle_zero]

/-- Specialized `dLin_pSingle` for a generator pair with no incoming/outgoing `δ`. -/
lemma pD_pSingle_plain {a b : PredIdx} {q : ℤ} {x : (vAlg R).A}
    (hx : VSpec R a.base b.base q x)
    (hL : ∀ j, p1PredDelta R D j a = 0)
    (hR : ∀ l, p1PredDelta R D b l = 0) :
    pD R (pSingle R (D := D) a b x) = (a.deg.negOnePow : ℤ) • pSingle R a b ((vAlg R).d x) := by
  rw [dLin_pSingle R hx, pSingle_deltaL_zero R hL, pSingle_deltaR_zero R hR, zero_add,
    smul_zero, sub_zero]

lemma pD_pSingle_closed {a b : PredIdx} {q : ℤ} {x : (vAlg R).A}
    (hx : VSpec R a.base b.base q x) (hdx : (vAlg R).d x = 0)
    (hL : ∀ j, p1PredDelta R D j a = 0)
    (hR : ∀ l, p1PredDelta R D b l = 0) :
    pD R (pSingle R (D := D) a b x) = 0 := by
  rw [pD_pSingle_plain R hx hL hR, hdx, pSingle_zero, smul_zero]

/-- Vertex-idempotent map predicate for `p1PredData R D`. -/
abbrev P1PredDiagVertexMap (D : PredData R)
    (φ : (p1Alg R true).Hom (TwistEnd.dga (p1PredData R D))) : Prop :=
  @DiagVertexMap R _ 8 (p1DiagQuiver true) (p1QD R true) (vAlg R)
    PredIdx _ _ (p1PredData R D) PredIdx.vert φ

end PMatOps

/-! ## Section 5: Explicit basic arrow images (`kron`, `t, g, η`, `a, b, c`, `q, vz`, `mn`, `rel2`) -/

section BasicArrows

variable (R : Type) [CommRing R] (D : PredData R)

-- Kronecker arrows
def predXP : PMat R D := pSingle R .p0 .p1x (eV R 1)
def predYP : PMat R D := pSingle R .p0 .p1y (eV R 1)
def predXQ : PMat R D := pSingle R .q0x .q1 (eV R 6)
def predYQ : PMat R D := pSingle R .q0y .q1 (eV R 6)

def predXR : PMat R D :=
  (∑ k : Fin 2, pSingle R (.r0a k) (.r1a k.castSucc) (eV R 4)) +
  (∑ k : Fin 2, pSingle R (.r0b k) (.r1b k.castSucc) (eV R 4)) +
  (∑ k : Fin 3, pSingle R (.r0c k) (.r1c k.castSucc) (eV R 4)) +
  pSingle R (.r0q 0) .r1qx (eV R 6) +
  pSingle R (.r0q 1) .r1qy (eV R 6) +
  pSingle R (.r0qr 0) .r1qr (eV R 7)

def predYR : PMat R D :=
  (∑ k : Fin 2, pSingle R (.r0a k) (.r1a k.succ) (eV R 4)) +
  (∑ k : Fin 2, pSingle R (.r0b k) (.r1b k.succ) (eV R 4)) +
  (∑ k : Fin 3, pSingle R (.r0c k) (.r1c k.succ) (eV R 4)) +
  pSingle R (.r0q 1) .r1qx (eV R 6) +
  pSingle R (.r0q 2) .r1qy (eV R 6) +
  pSingle R (.r0qr 1) .r1qr (eV R 7)

-- Scalar arrows `t, g, η` (strictly fixed)
def predT : PMat R D := pSingle R .e .h (p1V R (at_ R))
def predG : PMat R D := pSingle R .e .h (p1V R (ag R))
def predEta : PMat R D := pSingle R .e .h (p1V R (aEta R))

-- Fibre projections `a, b, c` (`aR = bR = cR = 0`)
def predA (k : Fin 3) : PMat R D := pSingle R (.r1a k) .e (eV R 4)
def predB (k : Fin 3) : PMat R D := pSingle R (.r1b k) .e (eV R 4)
def predC (k : Fin 4) : PMat R D := pSingle R (.r1c k) .e (eV R 4)

/-- Build a degree-0 matrix `H → Q(-1)₀` from a `PredQIdx`-indexed vector `(fx, fy, fr)`.
Note the sign `-fr` on `.q0r` matching `predQ0_closed`: `fx * yQ - fy * xQ + d fr = 0`. -/
def mkQMat (f : PredQIdx → (vAlg R).A) : PMat R D :=
  pSingle R .h .q0x (f .q0x) + pSingle R .h .q0y (f .q0y) + pSingle R .h .q0r (-f .q0r)

def predQ0Mat (k : Fin 3) : PMat R D := mkQMat R D (predQ0 R D.zero k)
def predQ1Mat (k : Fin 3) : PMat R D := mkQMat R D (predQ1 R D.inf k)
def predVMat (k : Fin 4) : PMat R D := mkQMat R D (predV R D.zero k)
def predZMat (k : Fin 4) : PMat R D := mkQMat R D (predZ R D.inf k)

/-- Build a degree-0 matrix `P(1)₁ → b` from `(fx, fy, s)` with `d s = yP * fx - xP * fy`. -/
def mkP1Mat (b : PredIdx) (fx fy s : (vAlg R).A) : PMat R D :=
  pSingle R .p1x b fx + pSingle R .p1y b fy + pSingle R .p1r b s

-- Divided `α = (M, N)` (`M̃ = M / X`, `Ñ = N / Y`)
def predM : PMat R D := mkP1Mat R D .e (p1V R (aM R)) 0 (p1V R (aMR R false))
def predMR : Bool → PMat R D
  | false => 0
  | true => pSingle R .p0 .e D.inf.m.h₁

def predN : PMat R D := mkP1Mat R D .e 0 (p1V R (aN R)) (-p1V R (aNR R true))
def predNR : Bool → PMat R D
  | false => pSingle R .p0 .e D.zero.n.h₁
  | true => 0

-- Relation 2 (`rel2S = 0`)
def predRel2 : PMat R D :=
  pSingle R .r1qx .q0x (eV R 6) + pSingle R .r1qy .q0y (eV R 6) + pSingle R .r1qr .q0r (eV R 7)

-- Divided `p̃₀, p̃₁` target composites (`p̃₀ = p₀ / X`, `p̃₁ = p₁ / Y`)
def predPa0 : PMat R D := mkP1Mat R D .e (p1V R (pa0 R)) 0 (p1V R (spa0 R))
def predPa1 : PMat R D := mkP1Mat R D .e (p1V R (pa1 R)) (p1V R (pa0 R)) (-p1V R (spa1 R))
def predPb0 : PMat R D := mkP1Mat R D .e (p1V R (pb1 R)) (p1V R (pb0 R)) (-p1V R (spb1 R))
def predPb1 : PMat R D := mkP1Mat R D .e 0 (p1V R (pb1 R)) (-p1V R (spb2 R))

def predSpa0 : PMat R D := 0
def predSpa1 : PMat R D := 0
def predSpa2 : PMat R D := pSingle R .p0 .e D.inf.p0.h₁

def predSpb0 : PMat R D := pSingle R .p0 .e D.zero.p1.h₁
def predSpb1 : PMat R D := 0
def predSpb2 : PMat R D := 0

/-! ### Differential and membership verification for basic arrows -/

lemma predXP_mem : predXP R D ∈ TwistEnd.gr (p1PredData R D) 0 := pSingle_mem_spec R (eV_spec R 1)
lemma predYP_mem : predYP R D ∈ TwistEnd.gr (p1PredData R D) 0 := pSingle_mem_spec R (eV_spec R 1)
lemma predXQ_mem : predXQ R D ∈ TwistEnd.gr (p1PredData R D) 0 := pSingle_mem_spec R (eV_spec R 6)
lemma predYQ_mem : predYQ R D ∈ TwistEnd.gr (p1PredData R D) 0 := pSingle_mem_spec R (eV_spec R 6)
lemma predT_mem : predT R D ∈ TwistEnd.gr (p1PredData R D) 0 := pSingle_mem_spec R (VSpec.ofC0 (c0_t R))
lemma predG_mem : predG R D ∈ TwistEnd.gr (p1PredData R D) 0 := pSingle_mem_spec R (VSpec.ofC0 (c0_g R))
lemma predEta_mem : predEta R D ∈ TwistEnd.gr (p1PredData R D) (-1) := pSingle_mem_spec R (VSpec.ofHS (hs_aEta R))
lemma predA_mem (k : Fin 3) : predA R D k ∈ TwistEnd.gr (p1PredData R D) 0 := pSingle_mem_spec R (eV_spec R 4)
lemma predB_mem (k : Fin 3) : predB R D k ∈ TwistEnd.gr (p1PredData R D) 0 := pSingle_mem_spec R (eV_spec R 4)
lemma predC_mem (k : Fin 4) : predC R D k ∈ TwistEnd.gr (p1PredData R D) 0 := pSingle_mem_spec R (eV_spec R 4)

lemma predXR_mem : predXR R D ∈ TwistEnd.gr (p1PredData R D) 0 := by
  have he : ∀ (a b : PredIdx) (v : Fin 8), a.deg = b.deg →
      pSingle R (D := D) a b (eV R v) ∈ TwistEnd.gr (p1PredData R D) 0 := fun a b v h ↦
    pSingle_mem_spec R (a := a) (b := b) (m := 0) (eV_spec R v) (by omega)
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.add_mem _
      (Submodule.sum_mem _ fun k _ ↦ he (.r0a k) (.r1a k.castSucc) 4 rfl)
      (Submodule.sum_mem _ fun k _ ↦ he (.r0b k) (.r1b k.castSucc) 4 rfl))
      (Submodule.sum_mem _ fun k _ ↦ he (.r0c k) (.r1c k.castSucc) 4 rfl))
      (he (.r0q 0) .r1qx 6 rfl))
      (he (.r0q 1) .r1qy 6 rfl))
      (he (.r0qr 0) .r1qr 7 rfl)

lemma predYR_mem : predYR R D ∈ TwistEnd.gr (p1PredData R D) 0 := by
  have he : ∀ (a b : PredIdx) (v : Fin 8), a.deg = b.deg →
      pSingle R (D := D) a b (eV R v) ∈ TwistEnd.gr (p1PredData R D) 0 := fun a b v h ↦
    pSingle_mem_spec R (a := a) (b := b) (m := 0) (eV_spec R v) (by omega)
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.add_mem _
      (Submodule.sum_mem _ fun k _ ↦ he (.r0a k) (.r1a k.succ) 4 rfl)
      (Submodule.sum_mem _ fun k _ ↦ he (.r0b k) (.r1b k.succ) 4 rfl))
      (Submodule.sum_mem _ fun k _ ↦ he (.r0c k) (.r1c k.succ) 4 rfl))
      (he (.r0q 1) .r1qx 6 rfl))
      (he (.r0q 2) .r1qy 6 rfl))
      (he (.r0qr 1) .r1qr 7 rfl)

lemma mkQMat_mem {f : PredQIdx → (vAlg R).A}
    (hf : VSpec R 5 6 0 (f .q0x) ∧ VSpec R 5 6 0 (f .q0y) ∧ VSpec R 5 7 (-1) (f .q0r)) :
    mkQMat R D f ∈ TwistEnd.gr (p1PredData R D) 0 := by
  unfold mkQMat; repeat apply Submodule.add_mem
  · exact pSingle_mem_spec R hf.1
  · exact pSingle_mem_spec R hf.2.1
  · exact pSingle_mem_spec R hf.2.2.neg

lemma predQ0Mat_mem (k : Fin 3) : predQ0Mat R D k ∈ TwistEnd.gr (p1PredData R D) 0 :=
  mkQMat_mem R D (predQ0_spec R D.zero k)
lemma predQ1Mat_mem (k : Fin 3) : predQ1Mat R D k ∈ TwistEnd.gr (p1PredData R D) 0 :=
  mkQMat_mem R D (predQ1_spec R D.inf k)
lemma predVMat_mem (k : Fin 4) : predVMat R D k ∈ TwistEnd.gr (p1PredData R D) 0 :=
  mkQMat_mem R D (predV_spec R D.zero k)
lemma predZMat_mem (k : Fin 4) : predZMat R D k ∈ TwistEnd.gr (p1PredData R D) 0 :=
  mkQMat_mem R D (predZ_spec R D.inf k)

lemma mkP1Mat_mem {b : PredIdx} (hb : b.deg = 0) {fx fy s : (vAlg R).A}
    (hfx : VSpec R 1 b.base 0 fx) (hfy : VSpec R 1 b.base 0 fy) (hs : VSpec R 0 b.base (-1) s) :
    mkP1Mat R D b fx fy s ∈ TwistEnd.gr (p1PredData R D) 0 := by
  unfold mkP1Mat; repeat apply Submodule.add_mem
  · exact pSingle_mem R (show fx ∈ (vAlg R).grading (0 + b.deg - 0) by rw [hb]; exact hfx.mem)
  · exact pSingle_mem R (show fy ∈ (vAlg R).grading (0 + b.deg - 0) by rw [hb]; exact hfy.mem)
  · exact pSingle_mem R (show s ∈ (vAlg R).grading (0 + b.deg - 1) by rw [hb]; exact hs.mem)

lemma predM_mem : predM R D ∈ TwistEnd.gr (p1PredData R D) 0 :=
  mkP1Mat_mem R D rfl (VSpec.ofC0 (c0_aM R)) VSpec.zero (VSpec.ofHS (HasSpec.ofLabel R (.mnR 0 false) rfl))
lemma predN_mem : predN R D ∈ TwistEnd.gr (p1PredData R D) 0 :=
  mkP1Mat_mem R D rfl VSpec.zero (VSpec.ofC0 (c0_aN R)) (VSpec.ofHS (HasSpec.ofLabel R (.mnR 1 true) rfl)).neg
lemma predMR_mem (b : Bool) : predMR R D b ∈ TwistEnd.gr (p1PredData R D) (-1) := by
  cases b
  · exact Submodule.zero_mem _
  · exact pSingle_mem_spec R D.inf.m.h₁_spec
lemma predNR_mem (b : Bool) : predNR R D b ∈ TwistEnd.gr (p1PredData R D) (-1) := by
  cases b
  · exact pSingle_mem_spec R D.zero.n.h₁_spec
  · exact Submodule.zero_mem _

lemma predRel2_mem : predRel2 R D ∈ TwistEnd.gr (p1PredData R D) (-1) := by
  unfold predRel2; repeat apply Submodule.add_mem
  · exact pSingle_mem_spec R (eV_spec R 6)
  · exact pSingle_mem_spec R (eV_spec R 6)
  · exact pSingle_mem_spec R (eV_spec R 7)

lemma pD_predXP : pD R (predXP R D) = 0 :=
  pD_pSingle_closed R (eV_spec R 1) (eV_d R 1)
    (p1PredDelta_in_wt0 R D .p0 rfl) (p1PredDelta_out_zero R D .p1x (by simp))
lemma pD_predYP : pD R (predYP R D) = 0 :=
  pD_pSingle_closed R (eV_spec R 1) (eV_d R 1)
    (p1PredDelta_in_wt0 R D .p0 rfl) (p1PredDelta_out_zero R D .p1y (by simp))
lemma pD_predXQ : pD R (predXQ R D) = 0 :=
  pD_pSingle_closed R (eV_spec R 6) (eV_d R 6)
    (p1PredDelta_in_wt0 R D .q0x rfl) (p1PredDelta_out_zero R D .q1 (by simp))
lemma pD_predYQ : pD R (predYQ R D) = 0 :=
  pD_pSingle_closed R (eV_spec R 6) (eV_d R 6)
    (p1PredDelta_in_wt0 R D .q0y rfl) (p1PredDelta_out_zero R D .q1 (by simp))
lemma pD_predT : pD R (predT R D) = 0 :=
  pD_pSingle_closed R (VSpec.ofC0 (c0_t R)) (VClosed0.ofC0 (c0_t R)).closed
    (p1PredDelta_in_wt0 R D .e rfl) (p1PredDelta_out_zero R D .h (by simp))
lemma pD_predG : pD R (predG R D) = 0 :=
  pD_pSingle_closed R (VSpec.ofC0 (c0_g R)) (VClosed0.ofC0 (c0_g R)).closed
    (p1PredDelta_in_wt0 R D .e rfl) (p1PredDelta_out_zero R D .h (by simp))
lemma pD_predEta : pD R (predEta R D) = predG R D - predT R D := by
  rw [predEta, pD_pSingle_plain R (a := .e) (b := .h) (VSpec.ofHS (hs_aEta R))
    (p1PredDelta_in_wt0 R D .e rfl) (p1PredDelta_out_zero R D .h (by simp)),
    p1V_d_eta, Int.negOnePow_zero, Units.val_one, one_zsmul, pSingle_sub]; rfl
lemma pD_predA (k : Fin 3) : pD R (predA R D k) = 0 :=
  pD_pSingle_closed R (eV_spec R 4) (eV_d R 4)
    (p1PredDelta_in_wt0 R D (.r1a k) rfl) (p1PredDelta_out_zero R D .e (by simp))
lemma pD_predB (k : Fin 3) : pD R (predB R D k) = 0 :=
  pD_pSingle_closed R (eV_spec R 4) (eV_d R 4)
    (p1PredDelta_in_wt0 R D (.r1b k) rfl) (p1PredDelta_out_zero R D .e (by simp))
lemma pD_predC (k : Fin 4) : pD R (predC R D k) = 0 :=
  pD_pSingle_closed R (eV_spec R 4) (eV_d R 4)
    (p1PredDelta_in_wt0 R D (.r1c k) rfl) (p1PredDelta_out_zero R D .e (by simp))

lemma pD_mkQMat {f : PredQIdx → (vAlg R).A}
    (hf : VSpec R 5 6 0 (f .q0x) ∧ VSpec R 5 6 0 (f .q0y) ∧ VSpec R 5 7 (-1) (f .q0r))
    (hc : (vAlg R).d (f .q0x) = 0 ∧ (vAlg R).d (f .q0y) = 0 ∧
      f .q0x * p1V R (yQ R) - f .q0y * p1V R (xQ R) + (vAlg R).d (f .q0r) = 0) :
    pD R (mkQMat R D f) = 0 := by
  unfold mkQMat; rw [pD_add, pD_add]
  have hx := dLin_pSingle R (D := D) (a := .h) (b := .q0x) hf.1
  have hy := dLin_pSingle R (D := D) (a := .h) (b := .q0y) hf.2.1
  have hr := dLin_pSingle R (D := D) (a := .h) (b := .q0r) hf.2.2.neg
  rw [pSingle_deltaL_zero R (p1PredDelta_in_wt0 R D .h rfl), hc.1, pSingle_zero, smul_zero, zero_add,
    zero_sub, Finset.sum_eq_single .q0r (fun l _ hl ↦ by
      have h0 : p1PredDelta R D .q0x l = 0 := by cases l <;> first | exact absurd rfl hl | rfl
      rw [h0, mul_zero, pSingle_zero]) (by simp)] at hx
  rw [pSingle_deltaL_zero R (p1PredDelta_in_wt0 R D .h rfl), hc.2.1, pSingle_zero, smul_zero, zero_add,
    zero_sub, Finset.sum_eq_single .q0r (fun l _ hl ↦ by
      have h0 : p1PredDelta R D .q0y l = 0 := by cases l <;> first | exact absurd rfl hl | rfl
      rw [h0, mul_zero, pSingle_zero]) (by simp)] at hy
  rw [pSingle_deltaL_zero R (p1PredDelta_in_wt0 R D .h rfl),
    pSingle_deltaR_zero R (p1PredDelta_out_zero R D .q0r (by simp)), zero_add, smul_zero, sub_zero] at hr
  have hx' : pD R (pSingle R (D := D) .h .q0x (f .q0x)) =
      -pSingle R .h .q0r (f .q0x * p1V R (yQ R)) := by
    rw [hx]; dsimp [PredIdx.deg, p1PredDelta]; rw [one_zsmul]
  have hy' : pD R (pSingle R (D := D) .h .q0y (f .q0y)) =
      -pSingle R .h .q0r (f .q0y * -p1V R (xQ R)) := by
    rw [hy]; dsimp [PredIdx.deg, p1PredDelta]; rw [one_zsmul]
  have hr' : pD R (pSingle R (D := D) .h .q0r (-f .q0r)) =
      pSingle R .h .q0r ((vAlg R).d (-f .q0r)) := by
    rw [hr]; dsimp [PredIdx.deg]; rw [one_zsmul]
  rw [hx', hy', hr', ← pSingle_neg, ← pSingle_neg, ← pSingle_add, ← pSingle_add,
    vd_neg, mul_neg, neg_neg]
  have h0 : -(f .q0x * p1V R (yQ R)) + f .q0y * p1V R (xQ R) + -(vAlg R).d (f .q0r) = 0 := by
    have := congrArg Neg.neg hc.2.2; simp only [neg_add, neg_sub, neg_zero] at this; rw [← this]; abel
  rw [h0, pSingle_zero]

lemma pD_predQ0Mat (k : Fin 3) : pD R (predQ0Mat R D k) = 0 :=
  pD_mkQMat R D (predQ0_spec R D.zero k) (predQ0_closed R D.zero k)
lemma pD_predQ1Mat (k : Fin 3) : pD R (predQ1Mat R D k) = 0 :=
  pD_mkQMat R D (predQ1_spec R D.inf k) (predQ1_closed R D.inf k)
lemma pD_predVMat (k : Fin 4) : pD R (predVMat R D k) = 0 :=
  pD_mkQMat R D (predV_spec R D.zero k) (predV_closed R D.zero k)
lemma pD_predZMat (k : Fin 4) : pD R (predZMat R D k) = 0 :=
  pD_mkQMat R D (predZ_spec R D.inf k) (predZ_closed R D.inf k)

lemma predQ0_rel (k : Fin 2) :
    predQ0Mat R D k.castSucc * predYQ R D - predQ0Mat R D k.succ * predXQ R D = 0 := by
  unfold predQ0Mat mkQMat predXQ predYQ
  simp only [add_mul, pSingle_mul_ne R (by decide : PredIdx.q0x ≠ .q0y),
    pSingle_mul_ne R (by decide : PredIdx.q0y ≠ .q0x),
    pSingle_mul_ne R (by decide : PredIdx.q0r ≠ .q0x),
    pSingle_mul_ne R (by decide : PredIdx.q0r ≠ .q0y),
    pSingle_mul_eR R .h .q0x (predQ0_spec R D.zero _).1,
    pSingle_mul_eR R .h .q0y (predQ0_spec R D.zero _).2.1,
    zero_add, add_zero]; rw [predQ0_overlap, sub_self]

lemma predQ1_rel (k : Fin 2) :
    predQ1Mat R D k.castSucc * predYQ R D - predQ1Mat R D k.succ * predXQ R D = 0 := by
  unfold predQ1Mat mkQMat predXQ predYQ
  simp only [add_mul, pSingle_mul_ne R (by decide : PredIdx.q0x ≠ .q0y),
    pSingle_mul_ne R (by decide : PredIdx.q0y ≠ .q0x),
    pSingle_mul_ne R (by decide : PredIdx.q0r ≠ .q0x),
    pSingle_mul_ne R (by decide : PredIdx.q0r ≠ .q0y),
    pSingle_mul_eR R .h .q0x (predQ1_spec R D.inf _).1,
    pSingle_mul_eR R .h .q0y (predQ1_spec R D.inf _).2.1,
    zero_add, add_zero]; rw [predQ1_overlap, sub_self]

lemma predV_rel (k : Fin 3) :
    predVMat R D k.castSucc * predYQ R D - predVMat R D k.succ * predXQ R D = 0 := by
  unfold predVMat mkQMat predXQ predYQ
  simp only [add_mul, pSingle_mul_ne R (by decide : PredIdx.q0x ≠ .q0y),
    pSingle_mul_ne R (by decide : PredIdx.q0y ≠ .q0x),
    pSingle_mul_ne R (by decide : PredIdx.q0r ≠ .q0x),
    pSingle_mul_ne R (by decide : PredIdx.q0r ≠ .q0y),
    pSingle_mul_eR R .h .q0x (predV_spec R D.zero _).1,
    pSingle_mul_eR R .h .q0y (predV_spec R D.zero _).2.1,
    zero_add, add_zero]; rw [predV_overlap, sub_self]

lemma predZ_rel (k : Fin 3) :
    predZMat R D k.castSucc * predYQ R D - predZMat R D k.succ * predXQ R D = 0 := by
  unfold predZMat mkQMat predXQ predYQ
  simp only [add_mul, pSingle_mul_ne R (by decide : PredIdx.q0x ≠ .q0y),
    pSingle_mul_ne R (by decide : PredIdx.q0y ≠ .q0x),
    pSingle_mul_ne R (by decide : PredIdx.q0r ≠ .q0x),
    pSingle_mul_ne R (by decide : PredIdx.q0r ≠ .q0y),
    pSingle_mul_eR R .h .q0x (predZ_spec R D.inf _).1,
    pSingle_mul_eR R .h .q0y (predZ_spec R D.inf _).2.1,
    zero_add, add_zero]; rw [predZ_overlap, sub_self]

lemma pD_mkP1Mat_e {fx fy s : (vAlg R).A}
    (hfx : VSpec R 1 4 0 fx) (hfy : VSpec R 1 4 0 fy) (hs : VSpec R 0 4 (-1) s)
    (hdx : (vAlg R).d fx = 0) (hdy : (vAlg R).d fy = 0)
    (hds : (vAlg R).d s = p1V R (yP R) * fx - p1V R (xP R) * fy) :
    pD R (mkP1Mat R D .e fx fy s) = 0 := by
  unfold mkP1Mat; rw [pD_add, pD_add]
  have hx := dLin_pSingle R (D := D) (a := .p1x) (b := .e) hfx
  have hy := dLin_pSingle R (D := D) (a := .p1y) (b := .e) hfy
  have hr := dLin_pSingle R (D := D) (a := .p1r) (b := .e) hs
  rw [Finset.sum_eq_single .p1r (fun j _ hj ↦ by
      have h0 : p1PredDelta R D j .p1x = 0 := by
        by_cases hjv : j.vert = 1
        · cases j <;> first | exact absurd rfl hj | rfl | simp [PredIdx.vert] at hjv
        · exact p1PredDelta_vert R D j .p1x hjv
      rw [h0, zero_mul, pSingle_zero]) (by simp),
    pSingle_deltaR_zero R (p1PredDelta_out_zero R D .e (by simp)), hdx, pSingle_zero, smul_zero, add_zero,
    smul_zero, sub_zero] at hx
  rw [Finset.sum_eq_single .p1r (fun j _ hj ↦ by
      have h0 : p1PredDelta R D j .p1y = 0 := by
        by_cases hjv : j.vert = 1
        · cases j <;> first | exact absurd rfl hj | rfl | simp [PredIdx.vert] at hjv
        · exact p1PredDelta_vert R D j .p1y hjv
      rw [h0, zero_mul, pSingle_zero]) (by simp),
    pSingle_deltaR_zero R (p1PredDelta_out_zero R D .e (by simp)), hdy, pSingle_zero, smul_zero, add_zero,
    smul_zero, sub_zero] at hy
  rw [pSingle_deltaL_zero R (p1PredDelta_in_wt0 R D .p1r rfl),
    pSingle_deltaR_zero R (p1PredDelta_out_zero R D .e (by simp)), zero_add, smul_zero, sub_zero] at hr
  rw [hx, hy, hr]
  change pSingle R .p1r .e (p1V R (yP R) * fx) + pSingle R .p1r .e (-p1V R (xP R) * fy) +
    ((1 : ℤ).negOnePow : ℤ) • pSingle R .p1r .e ((vAlg R).d s) = 0
  rw [Int.negOnePow_one, Units.val_neg, Units.val_one, neg_one_zsmul, hds,
    ← pSingle_neg, ← pSingle_add, ← pSingle_add]
  have h0 : p1V R (yP R) * fx + -p1V R (xP R) * fy + -(p1V R (yP R) * fx - p1V R (xP R) * fy) = 0 := by
    rw [neg_mul]; abel
  rw [h0, pSingle_zero]

lemma predXP_mul_mkP1Mat_e {fx fy s : (vAlg R).A}
    (hfx : VSpec R 1 4 0 fx) :
    predXP R D * mkP1Mat R D .e fx fy s = pSingle R .p0 .e fx := by
  unfold predXP mkP1Mat
  simp only [mul_add, pSingle_mul_ne R (by decide : PredIdx.p1x ≠ .p1y),
    pSingle_mul_ne R (by decide : PredIdx.p1x ≠ .p1r),
    pSingle_mul_eL R .p1x .e hfx .p0 rfl, add_zero]

lemma predYP_mul_mkP1Mat_e {fx fy s : (vAlg R).A}
    (hfy : VSpec R 1 4 0 fy) :
    predYP R D * mkP1Mat R D .e fx fy s = pSingle R .p0 .e fy := by
  unfold predYP mkP1Mat
  simp only [mul_add, pSingle_mul_ne R (by decide : PredIdx.p1y ≠ .p1x),
    pSingle_mul_ne R (by decide : PredIdx.p1y ≠ .p1r),
    pSingle_mul_eL R .p1y .e hfy .p0 rfl, zero_add, add_zero]

lemma pD_predM : pD R (predM R D) = 0 :=
  pD_mkP1Mat_e R D (VSpec.ofC0 (c0_aM R)) VSpec.zero (VSpec.ofHS (HasSpec.ofLabel R (.mnR 0 false) rfl))
    (VClosed0.ofC0 (c0_aM R)).closed (vd_zero R)
    (by rw [p1V_d, dp_pA, mul_zero, sub_zero]; simp [p1LabelBoundary, p1V_mul])

lemma pD_predN : pD R (predN R D) = 0 :=
  pD_mkP1Mat_e R D VSpec.zero (VSpec.ofC0 (c0_aN R)) (VSpec.ofHS (HasSpec.ofLabel R (.mnR 1 true) rfl)).neg
    (vd_zero R) (VClosed0.ofC0 (c0_aN R)).closed
    (by rw [vd_neg, p1V_d, dp_pA, mul_zero, zero_sub]; simp [p1LabelBoundary, p1V_mul])

lemma pD_predMR_false : pD R (predMR R D false) = predYP R D * predM R D := by
  rw [predMR, pD_zero, predM, predYP_mul_mkP1Mat_e R D VSpec.zero, pSingle_zero]

lemma pD_predMR_true : pD R (predMR R D true) = predXP R D * predM R D := by
  rw [predMR, pD_pSingle_plain R (a := .p0) (b := .e) D.inf.m.h₁_spec
    (p1PredDelta_in_wt0 R D .p0 rfl) (p1PredDelta_out_zero R D .e (by simp)),
    D.inf.m.dh₁, Int.negOnePow_zero, Units.val_one, one_zsmul, predM,
    predXP_mul_mkP1Mat_e R D (VSpec.ofC0 (c0_aM R))]

lemma pD_predNR_false : pD R (predNR R D false) = predYP R D * predN R D := by
  rw [predNR, pD_pSingle_plain R (a := .p0) (b := .e) D.zero.n.h₁_spec
    (p1PredDelta_in_wt0 R D .p0 rfl) (p1PredDelta_out_zero R D .e (by simp)),
    D.zero.n.dh₁, Int.negOnePow_zero, Units.val_one, one_zsmul, predN,
    predYP_mul_mkP1Mat_e R D (VSpec.ofC0 (c0_aN R))]

lemma pD_predNR_true : pD R (predNR R D true) = predXP R D * predN R D := by
  rw [predNR, pD_zero, predN, predXP_mul_mkP1Mat_e R D VSpec.zero, pSingle_zero]

/-- `aR = bR = cR = 0` syzygy equations (all 13 hold strictly in `PMat R D`). -/
lemma predYR_mul_predA0 : predYR R D * predA R D 0 = 0 := by
  refine pVal_ext R fun j i ↦ ?_; rw [pVal_mul]
  rw [Finset.sum_eq_single (.r1a 0) (fun l _ hl ↦ by
    rw [predA, val_pSingle, ite_eq_right (fun ⟨h, _⟩ ↦ hl h), mul_zero]) (by simp)]
  have h0 : pVal R (predYR R D) j (.r1a 0) = 0 := by
    unfold predYR; simp only [pVal_add, pVal_sum, val_pSingle, Fin.sum_univ_two, Fin.sum_univ_three]
    simp [Fin.succ]
  rw [h0, zero_mul]; rfl

lemma predXR_mul_predA (k : Fin 2) :
    predXR R D * predA R D k.castSucc = pSingle R (.r0a k) .e (eV R 4) := by
  unfold predXR predA
  simp only [add_mul, Finset.sum_mul, Fin.sum_univ_two, Fin.sum_univ_three]
  fin_cases k <;> simp [pSingle_mul, eV_idem]

lemma predYR_mul_predA (k : Fin 2) :
    predYR R D * predA R D k.succ = pSingle R (.r0a k) .e (eV R 4) := by
  unfold predYR predA
  simp only [add_mul, Finset.sum_mul, Fin.sum_univ_two, Fin.sum_univ_three]
  fin_cases k <;> simp [pSingle_mul, eV_idem]

lemma predXR_mul_predA2 : predXR R D * predA R D 2 = 0 := by
  unfold predXR predA
  simp only [add_mul, Finset.sum_mul, Fin.sum_univ_two, Fin.sum_univ_three]
  simp [pSingle_mul]

lemma predYR_mul_predB0 : predYR R D * predB R D 0 = 0 := by
  unfold predYR predB
  simp only [add_mul, Finset.sum_mul, Fin.sum_univ_two, Fin.sum_univ_three]
  simp [pSingle_mul]

lemma predXR_mul_predB (k : Fin 2) :
    predXR R D * predB R D k.castSucc = pSingle R (.r0b k) .e (eV R 4) := by
  unfold predXR predB
  simp only [add_mul, Finset.sum_mul, Fin.sum_univ_two, Fin.sum_univ_three]
  fin_cases k <;> simp [pSingle_mul, eV_idem]

lemma predYR_mul_predB (k : Fin 2) :
    predYR R D * predB R D k.succ = pSingle R (.r0b k) .e (eV R 4) := by
  unfold predYR predB
  simp only [add_mul, Finset.sum_mul, Fin.sum_univ_two, Fin.sum_univ_three]
  fin_cases k <;> simp [pSingle_mul, eV_idem]

lemma predXR_mul_predB2 : predXR R D * predB R D 2 = 0 := by
  unfold predXR predB
  simp only [add_mul, Finset.sum_mul, Fin.sum_univ_two, Fin.sum_univ_three]
  simp [pSingle_mul]

lemma predYR_mul_predC0 : predYR R D * predC R D 0 = 0 := by
  unfold predYR predC
  simp only [add_mul, Finset.sum_mul, Fin.sum_univ_two, Fin.sum_univ_three]
  simp [pSingle_mul]

lemma predXR_mul_predC (k : Fin 3) :
    predXR R D * predC R D k.castSucc = pSingle R (.r0c k) .e (eV R 4) := by
  unfold predXR predC
  simp only [add_mul, Finset.sum_mul, Fin.sum_univ_two, Fin.sum_univ_three]
  fin_cases k <;> simp [pSingle_mul, eV_idem]

lemma predYR_mul_predC (k : Fin 3) :
    predYR R D * predC R D k.succ = pSingle R (.r0c k) .e (eV R 4) := by
  unfold predYR predC
  simp only [add_mul, Finset.sum_mul, Fin.sum_univ_two, Fin.sum_univ_three]
  fin_cases k <;> simp [pSingle_mul, eV_idem]

lemma predXR_mul_predC3 : predXR R D * predC R D 3 = 0 := by
  unfold predXR predC
  simp only [add_mul, Finset.sum_mul, Fin.sum_univ_two, Fin.sum_univ_three]
  simp [pSingle_mul]

private def xrMap : PredIdx → Option PredIdx
  | .r0a k => some (.r1a k.castSucc)
  | .r0b k => some (.r1b k.castSucc)
  | .r0c k => some (.r1c k.castSucc)
  | .r0q 0 => some .r1qx
  | .r0q 1 => some .r1qy
  | .r0qr 0 => some .r1qr
  | _ => none

private def yrMap : PredIdx → Option PredIdx
  | .r0a k => some (.r1a k.succ)
  | .r0b k => some (.r1b k.succ)
  | .r0c k => some (.r1c k.succ)
  | .r0q 1 => some .r1qx
  | .r0q 2 => some .r1qy
  | .r0qr 1 => some .r1qr
  | _ => none

/-- Generic `pD` of a single-entry idempotent-matching matrix `E_{a, b}(eV a.base)`. -/
private lemma val_pD_match (M : PMat R D) (hM : M ∈ TwistEnd.gr (p1PredData R D) 0)
    (f : PredIdx → Option PredIdx) (hf : ∀ a b, pVal R M a b = if f a = some b then eV R a.base else 0)
    (hfb : ∀ a b, f a = some b → a.base = b.base)
    (hfi : ∀ a₁ a₂ b, f a₁ = some b → f a₂ = some b → a₁ = a₂)
    (g : PredIdx → Option PredIdx) (hg : ∀ a b, f a = some b ↔ g b = some a)
    (hcomm : ∀ j l, (match g l with | some l' => p1PredDelta R D j l' | none => 0) =
      (match f j with | some j' => p1PredDelta R D j' l | none => 0)) :
    pD R M = 0 := by
  refine pVal_ext R fun j l ↦ ?_
  rw [val_pD_homog R hM j l, Int.negOnePow_zero, Units.val_one, one_zsmul]
  have hd0 : (vAlg R).d (pVal R M j l) = 0 := by
    rw [hf j l]; split_ifs <;> first | exact eV_d R _ | exact vd_zero R
  have hsL : ∑ i : PredIdx, p1PredDelta R D j i * pVal R M i l =
      match g l with | some l' => p1PredDelta R D j l' | none => 0 := by
    cases hgl : g l with
    | none =>
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [hf i l, ite_eq_right (fun h ↦ by have := (hg i l).mp h; simp [hgl] at this), mul_zero]
    | some l' =>
      rw [Finset.sum_eq_single l' (fun i _ hi ↦ by
        rw [hf i l, ite_eq_right (fun h ↦ hi (hfi i l' l h ((hg l' l).mpr hgl))), mul_zero]) (by simp),
        hf l' l, ite_eq_left ((hg l' l).mpr hgl), (p1PredDelta_spec R D j l').right]
  have hsR : ∑ i : PredIdx, pVal R M j i * p1PredDelta R D i l =
      match f j with | some j' => p1PredDelta R D j' l | none => 0 := by
    cases hfj : f j with
    | none =>
      exact Finset.sum_eq_zero fun i _ ↦ by rw [hf j i, hfj]; simp
    | some j' =>
      rw [Finset.sum_eq_single j' (fun i _ hi ↦ by
        rw [hf j i, hfj, ite_eq_right (fun h ↦ hi (Option.some.inj h.symm)), zero_mul]) (by simp),
        hf j j', hfj, ite_eq_left rfl, hfb j j' hfj, (p1PredDelta_spec R D j' l).left]
  rw [hd0, smul_zero, add_zero, hsL, hsR, hcomm j l, sub_self]; rfl

private def xrPre : PredIdx → Option PredIdx
  | .r1a 0 => some (.r0a 0) | .r1a 1 => some (.r0a 1)
  | .r1b 0 => some (.r0b 0) | .r1b 1 => some (.r0b 1)
  | .r1c 0 => some (.r0c 0) | .r1c 1 => some (.r0c 1) | .r1c 2 => some (.r0c 2)
  | .r1qx => some (.r0q 0) | .r1qy => some (.r0q 1) | .r1qr => some (.r0qr 0)
  | _ => none

private def yrPre : PredIdx → Option PredIdx
  | .r1a 1 => some (.r0a 0) | .r1a 2 => some (.r0a 1)
  | .r1b 1 => some (.r0b 0) | .r1b 2 => some (.r0b 1)
  | .r1c 1 => some (.r0c 0) | .r1c 2 => some (.r0c 1) | .r1c 3 => some (.r0c 2)
  | .r1qx => some (.r0q 1) | .r1qy => some (.r0q 2) | .r1qr => some (.r0qr 1)
  | _ => none

/-- `pD (predXR) = 0`. -/
lemma pD_predXR : pD R (predXR R D) = 0 := by
  have h1 : ∀ (a₀ b₀ a b : PredIdx), a₀.base = b₀.base →
      pVal R (pSingle R (D := D) a₀ b₀ (eV R a₀.base)) a b =
        if a = a₀ ∧ b = b₀ then eV R a₀.base else 0 := fun a₀ b₀ a b hb ↦ by
    rw [val_pSingle, hb, eV_idem, eV_idem]
  refine val_pD_match R D (predXR R D) (predXR_mem R D) xrMap ?_ ?_ ?_ xrPre ?_ ?_
  · intro a b
    unfold predXR; simp only [pVal_add, pVal_sum, Fin.sum_univ_two, Fin.sum_univ_three]
    simp only [val_pSingle, PredIdx.base, eV_idem]
    cases a with
    | r0a k | r0b k => fin_cases k <;> simp [xrMap, eq_comm]
    | r0c k | r0q k => fin_cases k <;> simp [xrMap, eq_comm]
    | r0qr k => fin_cases k <;> simp [xrMap, eq_comm]
    | _ => simp [xrMap]
  · intro a b h; cases a with
    | r0a k | r0b k | r0c k => simp [xrMap] at h; subst h; rfl
    | r0q k => fin_cases k <;> simp [xrMap] at h <;> subst h <;> rfl
    | r0qr k => fin_cases k <;> simp [xrMap] at h <;> subst h <;> rfl
    | _ => simp [xrMap] at h
  · intro a₁ a₂ b h1 h2
    have g1 : xrPre b = some a₁ := by
      cases a₁ with
      | r0a k | r0b k => fin_cases k <;> simp [xrMap] at h1 <;> subst h1 <;> rfl
      | r0c k | r0q k => fin_cases k <;> simp [xrMap] at h1 <;> subst h1 <;> rfl
      | r0qr k => fin_cases k <;> simp [xrMap] at h1 <;> subst h1 <;> rfl
      | _ => simp [xrMap] at h1
    have g2 : xrPre b = some a₂ := by
      cases a₂ with
      | r0a k | r0b k => fin_cases k <;> simp [xrMap] at h2 <;> subst h2 <;> rfl
      | r0c k | r0q k => fin_cases k <;> simp [xrMap] at h2 <;> subst h2 <;> rfl
      | r0qr k => fin_cases k <;> simp [xrMap] at h2 <;> subst h2 <;> rfl
      | _ => simp [xrMap] at h2
    exact Option.some.inj (g1.symm.trans g2)
  · intro a b; constructor
    · intro h; cases a with
      | r0a k | r0b k => fin_cases k <;> simp [xrMap] at h <;> subst h <;> rfl
      | r0c k | r0q k => fin_cases k <;> simp [xrMap] at h <;> subst h <;> rfl
      | r0qr k => fin_cases k <;> simp [xrMap] at h <;> subst h <;> rfl
      | _ => simp [xrMap] at h
    · intro h; cases b with
      | r1a k | r1b k => fin_cases k <;> simp [xrPre] at h <;> subst h <;> rfl
      | r1c k => fin_cases k <;> simp [xrPre] at h <;> subst h <;> rfl
      | _ => simp [xrPre] at h <;> subst h <;> rfl
  · intro j l
    by_cases hjl : j.vert = 2 ∧ l.vert = 3
    · rcases hjl with ⟨hj, hl⟩
      cases j with
      | r0a k | r0b k | r0c k | r0q k =>
        fin_cases k <;> (cases l with
          | r1a m | r1b m | r1c m => fin_cases m <;> rfl
          | r1qx | r1qy | r1qr => rfl
          | _ => simp [PredIdx.vert] at hl)
      | r0qr k =>
        fin_cases k <;> (cases l with
          | r1a m | r1b m | r1c m => fin_cases m <;> rfl
          | r1qx | r1qy | r1qr => rfl
          | _ => simp [PredIdx.vert] at hl)
      | _ => simp [PredIdx.vert] at hj
    · have hL : (match xrPre l with | some l' => p1PredDelta R D j l' | none => 0) = 0 := by
        cases hgl : xrPre l with
        | none => rfl
        | some l' =>
          have hv : l.vert = 3 ∧ l'.vert = 2 := by
            cases l with
            | r1a k | r1b k => fin_cases k <;> simp [xrPre] at hgl <;> subst hgl <;> simp [PredIdx.vert]
            | r1c k => fin_cases k <;> simp [xrPre] at hgl <;> subst hgl <;> simp [PredIdx.vert]
            | _ => simp [xrPre] at hgl <;> subst hgl <;> simp [PredIdx.vert]
          exact p1PredDelta_vert R D j l' (fun h ↦ hjl ⟨h.trans hv.2, hv.1⟩)
      have hR : (match xrMap j with | some j' => p1PredDelta R D j' l | none => 0) = 0 := by
        cases hfj : xrMap j with
        | none => rfl
        | some j' =>
          have hv : j.vert = 2 ∧ j'.vert = 3 := by
            cases j with
            | r0a k | r0b k | r0c k => simp [xrMap] at hfj; subst hfj; simp [PredIdx.vert]
            | r0q k => fin_cases k <;> simp [xrMap] at hfj <;> subst hfj <;> simp [PredIdx.vert]
            | r0qr k => fin_cases k <;> simp [xrMap] at hfj <;> subst hfj <;> simp [PredIdx.vert]
            | _ => simp [xrMap] at hfj
          exact p1PredDelta_vert R D j' l (fun h ↦ hjl ⟨hv.1, h.symm.trans hv.2⟩)
      rw [hL, hR]

/-- `pD (predYR) = 0`. -/
lemma pD_predYR : pD R (predYR R D) = 0 := by
  have h1 : ∀ (a₀ b₀ a b : PredIdx), a₀.base = b₀.base →
      pVal R (pSingle R (D := D) a₀ b₀ (eV R a₀.base)) a b =
        if a = a₀ ∧ b = b₀ then eV R a₀.base else 0 := fun a₀ b₀ a b hb ↦ by
    rw [val_pSingle, hb, eV_idem, eV_idem]
  refine val_pD_match R D (predYR R D) (predYR_mem R D) yrMap ?_ ?_ ?_ yrPre ?_ ?_
  · intro a b
    unfold predYR; simp only [pVal_add, pVal_sum, Fin.sum_univ_two, Fin.sum_univ_three]
    simp only [val_pSingle, PredIdx.base, eV_idem]
    cases a with
    | r0a k | r0b k => fin_cases k <;> simp [yrMap, eq_comm]
    | r0c k | r0q k => fin_cases k <;> simp [yrMap, eq_comm]
    | r0qr k => fin_cases k <;> simp [yrMap, eq_comm]
    | _ => simp [yrMap]
  · intro a b h; cases a with
    | r0a k | r0b k | r0c k => simp [yrMap] at h; subst h; rfl
    | r0q k => fin_cases k <;> simp [yrMap] at h <;> subst h <;> rfl
    | r0qr k => fin_cases k <;> simp [yrMap] at h <;> subst h <;> rfl
    | _ => simp [yrMap] at h
  · intro a₁ a₂ b h1 h2
    have g1 : yrPre b = some a₁ := by
      cases a₁ with
      | r0a k | r0b k => fin_cases k <;> simp [yrMap] at h1 <;> subst h1 <;> rfl
      | r0c k | r0q k => fin_cases k <;> simp [yrMap] at h1 <;> subst h1 <;> rfl
      | r0qr k => fin_cases k <;> simp [yrMap] at h1 <;> subst h1 <;> rfl
      | _ => simp [yrMap] at h1
    have g2 : yrPre b = some a₂ := by
      cases a₂ with
      | r0a k | r0b k => fin_cases k <;> simp [yrMap] at h2 <;> subst h2 <;> rfl
      | r0c k | r0q k => fin_cases k <;> simp [yrMap] at h2 <;> subst h2 <;> rfl
      | r0qr k => fin_cases k <;> simp [yrMap] at h2 <;> subst h2 <;> rfl
      | _ => simp [yrMap] at h2
    exact Option.some.inj (g1.symm.trans g2)
  · intro a b; constructor
    · intro h; cases a with
      | r0a k | r0b k => fin_cases k <;> simp [yrMap] at h <;> subst h <;> rfl
      | r0c k | r0q k => fin_cases k <;> simp [yrMap] at h <;> subst h <;> rfl
      | r0qr k => fin_cases k <;> simp [yrMap] at h <;> subst h <;> rfl
      | _ => simp [yrMap] at h
    · intro h; cases b with
      | r1a k | r1b k => fin_cases k <;> simp [yrPre] at h <;> subst h <;> rfl
      | r1c k => fin_cases k <;> simp [yrPre] at h <;> subst h <;> rfl
      | _ => simp [yrPre] at h <;> subst h <;> rfl
  · intro j l
    by_cases hjl : j.vert = 2 ∧ l.vert = 3
    · rcases hjl with ⟨hj, hl⟩
      cases j with
      | r0a k | r0b k | r0c k =>
        fin_cases k <;> (cases l with
          | r1a m | r1b m | r1c m => fin_cases m <;> rfl
          | r1qx | r1qy | r1qr => (first | rfl | simp [yrPre, yrMap, p1PredDelta, qR0S, predQ0_overlap, predQ1_overlap, predV_overlap])
          | _ => simp [PredIdx.vert] at hl)
      | r0q k | r0qr k =>
        fin_cases k <;> (cases l with
          | r1a m | r1b m | r1c m => fin_cases m <;> rfl
          | r1qx | r1qy | r1qr => rfl
          | _ => simp [PredIdx.vert] at hl)
      | _ => simp [PredIdx.vert] at hj
    · have hL : (match yrPre l with | some l' => p1PredDelta R D j l' | none => 0) = 0 := by
        cases hgl : yrPre l with
        | none => rfl
        | some l' =>
          have hv : l.vert = 3 ∧ l'.vert = 2 := by
            cases l with
            | r1a k | r1b k => fin_cases k <;> simp [yrPre] at hgl <;> subst hgl <;> simp [PredIdx.vert]
            | r1c k => fin_cases k <;> simp [yrPre] at hgl <;> subst hgl <;> simp [PredIdx.vert]
            | _ => simp [yrPre] at hgl <;> subst hgl <;> simp [PredIdx.vert]
          exact p1PredDelta_vert R D j l' (fun h ↦ hjl ⟨h.trans hv.2, hv.1⟩)
      have hR : (match yrMap j with | some j' => p1PredDelta R D j' l | none => 0) = 0 := by
        cases hfj : yrMap j with
        | none => rfl
        | some j' =>
          have hv : j.vert = 2 ∧ j'.vert = 3 := by
            cases j with
            | r0a k | r0b k | r0c k => simp [yrMap] at hfj; subst hfj; simp [PredIdx.vert]
            | r0q k => fin_cases k <;> simp [yrMap] at hfj <;> subst hfj <;> simp [PredIdx.vert]
            | r0qr k => fin_cases k <;> simp [yrMap] at hfj <;> subst hfj <;> simp [PredIdx.vert]
            | _ => simp [yrMap] at hfj
          exact p1PredDelta_vert R D j' l (fun h ↦ hjl ⟨hv.1, h.symm.trans hv.2⟩)
      rw [hL, hR]

lemma pD_predRel2 :
    pD R (predRel2 R D) =
      (∑ k : Fin 3, predA R D k * predT R D * predQ0Mat R D k) +
      (∑ k : Fin 3, predB R D k * predT R D * predQ1Mat R D k) -
      (∑ k : Fin 4, predC R D k * predT R D * predVMat R D k) := by
  have ht : VSpec R 4 5 0 (p1V R (at_ R)) := VSpec.ofC0 (c0_t (withPin := true) R)
  have hmul : ∀ (s : PredIdx) (f : PredQIdx → (vAlg R).A)
      (hf : VSpec R 5 6 0 (f .q0x) ∧ VSpec R 5 6 0 (f .q0y) ∧ VSpec R 5 7 (-1) (f .q0r)),
      s.base = 4 → ∀ j l,
      pVal R (pSingle R (D := D) s .e (eV R 4) * predT R D * mkQMat R D f) j l =
        if j = s then match l with
          | .q0x => p1V R (at_ R) * f .q0x
          | .q0y => p1V R (at_ R) * f .q0y
          | .q0r => -(p1V R (at_ R) * f .q0r)
          | _ => 0
        else 0 := fun s f hf hs j l ↦ by
    unfold predT mkQMat
    rw [pSingle_mul, ite_eq_left rfl, eV_idem, ht.left, mul_add, mul_add,
      pSingle_mul, ite_eq_left rfl, ht.right,
      pSingle_mul, ite_eq_left rfl, ht.right,
      pSingle_mul, ite_eq_left rfl, ht.right,
      pVal_add, pVal_add, val_pSingle, val_pSingle, val_pSingle, hs]
    change (if j = s ∧ l = .q0x then eV R 4 * (p1V R (at_ R) * f .q0x) * eV R 6 else 0) +
      (if j = s ∧ l = .q0y then eV R 4 * (p1V R (at_ R) * f .q0y) * eV R 6 else 0) +
      (if j = s ∧ l = .q0r then eV R 4 * (p1V R (at_ R) * -f .q0r) * eV R 7 else 0) = _
    rw [(ht.mul hf.1).left, (ht.mul hf.1).right, (ht.mul hf.2.1).left, (ht.mul hf.2.1).right,
      (ht.mul hf.2.2.neg).left, (ht.mul hf.2.2.neg).right, mul_neg]
    by_cases hjs : j = s
    · subst hjs; cases l <;> simp
    · simp [hjs]
  have hrel2 : ∀ a b, pVal R (predRel2 R D) a b =
      if (a = .r1qx ∧ b = .q0x) ∨ (a = .r1qy ∧ b = .q0y) then eV R 6
      else if a = .r1qr ∧ b = .q0r then eV R 7 else 0 := fun a b ↦ by
    unfold predRel2; rw [pVal_add, pVal_add, val_pSingle, val_pSingle, val_pSingle]
    by_cases h1 : a = .r1qx ∧ b = .q0x
    · rcases h1 with ⟨rfl, rfl⟩; simp [eV_idem]
    by_cases h2 : a = .r1qy ∧ b = .q0y
    · rcases h2 with ⟨rfl, rfl⟩; simp [eV_idem]
    by_cases h3 : a = .r1qr ∧ b = .q0r
    · rcases h3 with ⟨rfl, rfl⟩; simp [eV_idem]
    simp [h1, h2, h3]
  refine pVal_ext R fun j l ↦ ?_
  rw [val_pD_homog R (predRel2_mem R D) j l,
    show ((-1 : ℤ).negOnePow : ℤ) = -1 by decide, neg_one_zsmul, sub_neg_eq_add]
  have hd0 : (vAlg R).d (pVal R (predRel2 R D) j l) = 0 := by
    rw [hrel2]; split_ifs <;> first | exact eV_d R _ | exact vd_zero R
  rw [hd0, smul_zero, add_zero]
  have hsL : ∑ i : PredIdx, p1PredDelta R D j i * pVal R (predRel2 R D) i l =
      match l with
      | .q0x => p1PredDelta R D j .r1qx
      | .q0y => p1PredDelta R D j .r1qy
      | .q0r => p1PredDelta R D j .r1qr
      | _ => 0 := by
    cases l with
    | q0x =>
      rw [Finset.sum_eq_single .r1qx (fun i _ hi ↦ by rw [hrel2]; simp [hi]) (by simp),
        hrel2, ite_eq_left (Or.inl ⟨rfl, rfl⟩), (p1PredDelta_spec R D j .r1qx).right]
    | q0y =>
      rw [Finset.sum_eq_single .r1qy (fun i _ hi ↦ by rw [hrel2]; simp [hi]) (by simp),
        hrel2, ite_eq_left (Or.inr ⟨rfl, rfl⟩), (p1PredDelta_spec R D j .r1qy).right]
    | q0r =>
      rw [Finset.sum_eq_single .r1qr (fun i _ hi ↦ by rw [hrel2]; simp [hi]) (by simp),
        hrel2]; simp [(p1PredDelta_spec R D j .r1qr).right]
    | _ => exact Finset.sum_eq_zero fun i _ ↦ by rw [hrel2]; simp
  have hsR : ∀ j0 : PredIdx, ∑ i : PredIdx, pVal R (predRel2 R D) j0 i * p1PredDelta R D i l =
      match j0 with
      | .r1qx => p1PredDelta R D .q0x l
      | .r1qy => p1PredDelta R D .q0y l
      | .r1qr => p1PredDelta R D .q0r l
      | _ => 0 := by
    intro j0; clear hd0 hsL; cases j0 with
    | r1qx =>
      rw [Finset.sum_eq_single .q0x (fun i _ hi ↦ by rw [hrel2]; simp [hi]) (by simp),
        hrel2, ite_eq_left (Or.inl ⟨rfl, rfl⟩), (p1PredDelta_spec R D .q0x l).left]
    | r1qy =>
      rw [Finset.sum_eq_single .q0y (fun i _ hi ↦ by rw [hrel2]; simp [hi]) (by simp),
        hrel2, ite_eq_left (Or.inr ⟨rfl, rfl⟩), (p1PredDelta_spec R D .q0y l).left]
    | r1qr =>
      rw [Finset.sum_eq_single .q0r (fun i _ hi ↦ by rw [hrel2]; simp [hi]) (by simp),
        hrel2]; simp [(p1PredDelta_spec R D .q0r l).left]
    | _ => exact Finset.sum_eq_zero fun i _ ↦ by rw [hrel2]; simp
  rw [hsL, hsR j, pVal_sub, pVal_add, pVal_sum, pVal_sum, pVal_sum]
  dsimp only [predA, predB, predC, predQ0Mat, predQ1Mat, predVMat]
  rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_four]
  rw [hmul _ _ (predQ0_spec R D.zero 0) rfl, hmul _ _ (predQ0_spec R D.zero 1) rfl,
    hmul _ _ (predQ0_spec R D.zero 2) rfl,
    hmul _ _ (predQ1_spec R D.inf 0) rfl, hmul _ _ (predQ1_spec R D.inf 1) rfl,
    hmul _ _ (predQ1_spec R D.inf 2) rfl,
    hmul _ _ (predV_spec R D.zero 0) rfl, hmul _ _ (predV_spec R D.zero 1) rfl,
    hmul _ _ (predV_spec R D.zero 2) rfl, hmul _ _ (predV_spec R D.zero 3) rfl]
  by_cases hjv : j.vert = 3
  · cases j with
    | r1a k | r1b k | r1c k =>
      fin_cases k <;> cases l <;> simp [p1PredDelta]
    | r1qx => cases l <;> simp [p1PredDelta, neg_add_cancel]
    | r1qy => cases l <;> simp [p1PredDelta, add_neg_cancel]
    | r1qr => cases l <;> simp [p1PredDelta]
    | _ => simp [PredIdx.vert] at hjv
  · rw [p1PredDelta_vert R D j .r1qx hjv, p1PredDelta_vert R D j .r1qy hjv,
      p1PredDelta_vert R D j .r1qr hjv]
    have hne : ∀ s : PredIdx, s.vert = 3 → j ≠ s := fun s hs h ↦ hjv (h ▸ hs)
    simp only [hne (.r1a _) rfl, hne (.r1b _) rfl, hne (.r1c _) rfl, ↓reduceIte,
      add_zero, sub_self]
    cases j <;> cases l <;> simp [PredIdx.vert] at hjv ⊢

lemma predRel2S_eq :
    predYR R D * predRel2 R D * predXQ R D - predXR R D * predRel2 R D * predYQ R D = 0 := by
  have h1 : predYR R D * predRel2 R D * predXQ R D = pSingle R (.r0q 1) .q1 (eV R 6) := by
    unfold predYR predRel2 predXQ
    simp only [add_mul, mul_add, Finset.sum_mul, Fin.sum_univ_two, Fin.sum_univ_three]
    simp [pSingle_mul, eV_idem]
  have h2 : predXR R D * predRel2 R D * predYQ R D = pSingle R (.r0q 1) .q1 (eV R 6) := by
    unfold predXR predRel2 predYQ
    simp only [add_mul, mul_add, Finset.sum_mul, Fin.sum_univ_two, Fin.sum_univ_three]
    simp [pSingle_mul, eV_idem]
  rw [h1, h2, sub_self]

/-! ### Target `p̃₀, p̃₁` boundary lemmas -/

lemma pD_predPa0 : pD R (predPa0 R D) = 0 :=
  pD_mkP1Mat_e R D (VSpec.ofC0 (c0_pa0 R)) VSpec.zero (VSpec.ofHS (hs_spa0 R))
    (VClosed0.ofC0 (c0_pa0 R)).closed (vd_zero R)
    (by rw [p1V_d, dP1_spa0, mul_zero, sub_zero, p1V_mul])

lemma pD_predPa1 : pD R (predPa1 R D) = 0 :=
  pD_mkP1Mat_e R D (VSpec.ofC0 (c0_pa1 R)) (VSpec.ofC0 (c0_pa0 R)) (VSpec.ofHS (hs_spa1 R)).neg
    (VClosed0.ofC0 (c0_pa1 R)).closed (VClosed0.ofC0 (c0_pa0 R)).closed
    (by rw [vd_neg, p1V_d, dP1_spa1, p1V_sub, p1V_mul, p1V_mul, neg_sub])

lemma pD_predPb0 : pD R (predPb0 R D) = 0 :=
  pD_mkP1Mat_e R D (VSpec.ofC0 (c0_pb1 R)) (VSpec.ofC0 (c0_pb0 R)) (VSpec.ofHS (hs_spb1 R)).neg
    (VClosed0.ofC0 (c0_pb1 R)).closed (VClosed0.ofC0 (c0_pb0 R)).closed
    (by rw [vd_neg, p1V_d, dP1_spb1, p1V_sub, p1V_mul, p1V_mul, neg_sub])

lemma pD_predPb1 : pD R (predPb1 R D) = 0 :=
  pD_mkP1Mat_e R D VSpec.zero (VSpec.ofC0 (c0_pb1 R)) (VSpec.ofHS (hs_spb2 R)).neg
    (vd_zero R) (VClosed0.ofC0 (c0_pb1 R)).closed
    (by rw [vd_neg, p1V_d, dP1_spb2, mul_zero, zero_sub, p1V_mul])

lemma pD_predSpa0 : pD R (predSpa0 R D) = predYP R D * predPa0 R D := by
  rw [predSpa0, pD_zero, predPa0, predYP_mul_mkP1Mat_e R D VSpec.zero, pSingle_zero]

lemma pD_predSpa1 : pD R (predSpa1 R D) = predXP R D * predPa0 R D - predYP R D * predPa1 R D := by
  rw [predSpa1, pD_zero, predPa0, predPa1,
    predXP_mul_mkP1Mat_e R D (VSpec.ofC0 (c0_pa0 R)),
    predYP_mul_mkP1Mat_e R D (VSpec.ofC0 (c0_pa0 R)), sub_self]

lemma pD_predSpa2 : pD R (predSpa2 R D) = predXP R D * predPa1 R D := by
  rw [predSpa2, pD_pSingle_plain R (a := .p0) (b := .e) D.inf.p0.h₁_spec
    (p1PredDelta_in_wt0 R D .p0 rfl) (p1PredDelta_out_zero R D .e (by simp)),
    D.inf.p0.dh₁, Int.negOnePow_zero, Units.val_one, one_zsmul, predPa1,
    predXP_mul_mkP1Mat_e R D (VSpec.ofC0 (c0_pa1 R))]

lemma pD_predSpb0 : pD R (predSpb0 R D) = predYP R D * predPb0 R D := by
  rw [predSpb0, pD_pSingle_plain R (a := .p0) (b := .e) D.zero.p1.h₁_spec
    (p1PredDelta_in_wt0 R D .p0 rfl) (p1PredDelta_out_zero R D .e (by simp)),
    D.zero.p1.dh₁, Int.negOnePow_zero, Units.val_one, one_zsmul, predPb0,
    predYP_mul_mkP1Mat_e R D (VSpec.ofC0 (c0_pb0 R))]

lemma pD_predSpb1 : pD R (predSpb1 R D) = predXP R D * predPb0 R D - predYP R D * predPb1 R D := by
  rw [predSpb1, pD_zero, predPb0, predPb1,
    predXP_mul_mkP1Mat_e R D (VSpec.ofC0 (c0_pb1 R)),
    predYP_mul_mkP1Mat_e R D (VSpec.ofC0 (c0_pb1 R)), sub_self]

lemma pD_predSpb2 : pD R (predSpb2 R D) = predXP R D * predPb1 R D := by
  rw [predSpb2, pD_zero, predPb1, predXP_mul_mkP1Mat_e R D VSpec.zero, pSingle_zero]

end BasicArrows

end IntegralARC.ProjectiveLine
