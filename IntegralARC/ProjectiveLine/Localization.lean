/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.Graphs
public import IntegralARC.Kernel.DrinfeldQuotientCompact
public import IntegralARC.Kernel.DrinfeldQuotientLoc

/-! # Drinfeld DG localizations `𝒰, 𝒱` and `𝒰₀, 𝒱₀` (Definition 3.6)

Implements the open subcategories `𝒰` (10 compact tests) and `𝒱` (12 compact tests) of
`D(A)` and `D(A₀)` via Drinfeld DG quotients on `p1Data R withPin`:

- 1 test `tInv`: `t : E → H` is invertible.
- 4 point-restriction tests `p0Zero`, `p1Inf`, `q1Zero`, `q0Inf`:
  `p₀|_0`, `p₁|_∞`, `q₁|_0`, `q₀|_∞` are invertible.
- 2 triangle tests `tri1_0`, `tri1_1`: `P → R → E(1)` is a triangle (evaluated at `𝒪(-1)` and
  `𝒪(-2)`).
- 2 triangle tests `tri2_0`, `tri2_1`: `R → E² ⊕ E(1) → Q` is a triangle (evaluated at `𝒪(-2)` and
  `𝒪(-3)`), equivalent to `P → E² → Q` once `tri1` holds (Lemma 3.2).
- 1 infinity test `uInf`: `(tb, q₀t(c + ν) - Vtc)^t : R|_∞ → H ⊕ Q|_∞` is invertible.
- 2 extra tests for `𝒱`: `vInf` (`(tb, q₀t(c + ν) - Vtc + q₁tc)^t : R|_∞ → H ⊕ Q|_∞`) and
  `vZero` (`f^*p₀ - bι : (f^*P)|_0 → E`).

All 12 tests use only non-pin arrows, so they apply uniformly to both `A₀` (`withPin = false`) and
`A` (`withPin = true`). Both left and opposite-side `CompactLocalization` hold by
`drinHom_compactLocalization` and `drinHom_compactLocalization_opp`.
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra DifferentialGraded DifferentialGradedModule
  IntegralARC.Lift IntegralARC.Kernel
open scoped BigOperators

/-! ## Section 1: Path-algebra helpers and `DrinfeldTest` builder -/

/-- `QuiverDGData` view of `p1Data R withPin` with the `p1DiagQuiver withPin` instance explicit. -/
abbrev p1QD (R : Type) [CommRing R] (withPin : Bool) :
    @QuiverDGData R _ 8 (p1DiagQuiver withPin) :=
  @OrderedQuiverDGData.toQuiverDGData R _ 8 (p1DiagQuiver withPin) (p1Data R withPin)

/-- The underlying DG algebra of `p1Data R withPin`. -/
abbrev p1Alg (R : Type) [CommRing R] (withPin : Bool) : DifferentialGradedAlgebra.{0, 0} R :=
  @QuiverDGData.algebra R _ 8 (p1DiagQuiver withPin) (p1QD R withPin)

/-- A `DrinfeldTest` on `p1Data R withPin`. -/
abbrev P1Test (R : Type) [CommRing R] (withPin : Bool) : Type :=
  @DrinfeldTest R _ 8 (p1DiagQuiver withPin) (p1QD R withPin)

section Helpers

variable (R : Type) [CommRing R] {withPin : Bool}

/-- The quiver DG algebra differential on `pathAlgebra R (P1V withPin)`. -/
abbrev dP1 : pathAlgebra R (P1V withPin) →ₗ[R] pathAlgebra R (P1V withPin) :=
  liftDerivation R (p1DiagDeg (withPin := withPin)) (p1DiagBoundary R)

lemma dP1_pA (l : P1Label) (hl : l.isPin = false) :
    dP1 R (pA (withPin := withPin) R l hl) = p1LabelBoundary R l :=
  liftDerivation_ofArrow R (p1DiagDeg (withPin := withPin)) (p1DiagBoundary R)
    (p1DiagBoundary_right (withPin := withPin) R) (mkA (withPin := withPin) l hl)

lemma dP1_mul {x y : pathAlgebra R (P1V withPin)} {p : ℤ}
    (hx : x ∈ gradeBy R (p1DiagDeg (withPin := withPin)) p) :
    dP1 R (x * y) = dP1 R x * y + p.negOnePow • (x * dP1 R y) :=
  liftDerivation_mul R (p1DiagDeg (withPin := withPin)) (p1DiagBoundary R)
    (p1DiagBoundary_left R) (p1DiagBoundary_right R) hx y

lemma dP1_mul_deg0 {j k : P1V withPin} {x y : pathAlgebra R (P1V withPin)}
    (hx : HasSpec R j k 0 x) (hdx : dP1 R x = 0) :
    dP1 R (x * y) = x * dP1 R y := by
  rw [dP1_mul R hx.deg, hdx, zero_mul, zero_add, Int.negOnePow_zero, one_smul]

lemma dP1_mul_right_closed {j k : P1V withPin} {d₁ : ℤ} {x y : pathAlgebra R (P1V withPin)}
    (hx : HasSpec R j k d₁ x) (hdy : dP1 R y = 0) :
    dP1 R (x * y) = dP1 R x * y := by
  rw [dP1_mul R hx.deg, hdy, mul_zero, smul_zero, add_zero]

lemma dP1_mul_closed {j k : P1V withPin} {x y : pathAlgebra R (P1V withPin)}
    (hx : HasSpec R j k 0 x) (hdx : dP1 R x = 0) (hdy : dP1 R y = 0) :
    dP1 R (x * y) = 0 := by
  rw [dP1_mul_deg0 R hx hdx, hdy, mul_zero]

/-- Bundled `HasSpec` + `dP1 = 0` for closed degree-0 elements. -/
structure Closed0 (j i : P1V withPin) (x : pathAlgebra R (P1V withPin)) : Prop where
  spec : HasSpec R j i 0 x
  closed : dP1 R x = 0

lemma Closed0.ofLabel (l : P1Label) (hl : l.isPin = false)
    (hd : l.deg = 0) (hb : p1LabelBoundary (withPin := withPin) R l = 0) :
    Closed0 R (P1V.of withPin l.tgt) (P1V.of withPin l.src) (pA R l hl) :=
  ⟨hd ▸ HasSpec.ofLabel R l hl, by rw [dP1_pA, hb]⟩

lemma Closed0.mul {R : Type} [CommRing R] {withPin : Bool} {j k i : P1V withPin}
    {x y : pathAlgebra R (P1V withPin)} (hx : Closed0 R j k x) (hy : Closed0 R k i y) :
    Closed0 R j i (x * y) :=
  ⟨hx.spec.mul hy.spec, dP1_mul_closed R hx.spec hx.closed hy.closed⟩

lemma Closed0.add {R : Type} [CommRing R] {withPin : Bool} {j i : P1V withPin}
    {x y : pathAlgebra R (P1V withPin)} (hx : Closed0 R j i x) (hy : Closed0 R j i y) :
    Closed0 R j i (x + y) :=
  ⟨hx.spec.add hy.spec, by rw [map_add, hx.closed, hy.closed, add_zero]⟩

lemma Closed0.sub {R : Type} [CommRing R] {withPin : Bool} {j i : P1V withPin}
    {x y : pathAlgebra R (P1V withPin)} (hx : Closed0 R j i x) (hy : Closed0 R j i y) :
    Closed0 R j i (x - y) :=
  ⟨hx.spec.sub hy.spec, by rw [map_sub, hx.closed, hy.closed, sub_zero]⟩

lemma Closed0.neg {R : Type} [CommRing R] {withPin : Bool} {j i : P1V withPin}
    {x : pathAlgebra R (P1V withPin)} (hx : Closed0 R j i x) :
    Closed0 R j i (-x) :=
  ⟨hx.spec.neg, by rw [map_neg, hx.closed, neg_zero]⟩

lemma c0_xP : Closed0 (withPin := withPin) R 0 1 (xP R) :=
  Closed0.ofLabel R (.kron 0 true) rfl rfl rfl
lemma c0_yP : Closed0 (withPin := withPin) R 0 1 (yP R) :=
  Closed0.ofLabel R (.kron 0 false) rfl rfl rfl
lemma c0_xR : Closed0 (withPin := withPin) R 2 3 (xR R) :=
  Closed0.ofLabel R (.kron 1 true) rfl rfl rfl
lemma c0_yR : Closed0 (withPin := withPin) R 2 3 (yR R) :=
  Closed0.ofLabel R (.kron 1 false) rfl rfl rfl
lemma c0_xQ : Closed0 (withPin := withPin) R 6 7 (xQ R) :=
  Closed0.ofLabel R (.kron 2 true) rfl rfl rfl
lemma c0_yQ : Closed0 (withPin := withPin) R 6 7 (yQ R) :=
  Closed0.ofLabel R (.kron 2 false) rfl rfl rfl
lemma c0_h1 : Closed0 (withPin := withPin) R 1 2 (ah1 R) :=
  Closed0.ofLabel R .h1 rfl rfl rfl
lemma c0_iota1 : Closed0 (withPin := withPin) R 1 3 (aiota1 R) :=
  Closed0.ofLabel R .iota1 rfl rfl rfl
lemma c0_iota00 : Closed0 (withPin := withPin) R 0 2 (aiota00 R) :=
  Closed0.ofLabel R .iota00 rfl rfl rfl
lemma c0_aa (k : Fin 3) : Closed0 (withPin := withPin) R 3 4 (aa R k) :=
  Closed0.ofLabel R (.abv 0 k) rfl rfl rfl
lemma c0_ab (k : Fin 3) : Closed0 (withPin := withPin) R 3 4 (ab R k) :=
  Closed0.ofLabel R (.abv 1 k) rfl rfl rfl
lemma c0_av (k : Fin 3) : Closed0 (withPin := withPin) R 3 4 (av R k) :=
  Closed0.ofLabel R (.abv 2 k) rfl rfl rfl
lemma c0_ac (k : Fin 4) : Closed0 (withPin := withPin) R 3 4 (ac R k) :=
  Closed0.ofLabel R (.c k) rfl rfl rfl
lemma c0_t : Closed0 (withPin := withPin) R 4 5 (at_ R) :=
  Closed0.ofLabel R .t rfl rfl rfl
lemma c0_aq0 (k : Fin 3) : Closed0 (withPin := withPin) R 5 6 (aq0 R k) :=
  Closed0.ofLabel R (.q 0 k) rfl rfl rfl
lemma c0_aq1 (k : Fin 3) : Closed0 (withPin := withPin) R 5 6 (aq1 R k) :=
  Closed0.ofLabel R (.q 1 k) rfl rfl rfl
lemma c0_aV (k : Fin 4) : Closed0 (withPin := withPin) R 5 6 (aV R k) :=
  Closed0.ofLabel R (.vz 0 k) rfl rfl rfl
lemma c0_pa0 : Closed0 (withPin := withPin) R 1 4 (pa0 R) :=
  ((c0_h1 R).mul (c0_xR R)).mul (c0_aa R 0)
lemma c0_pb1 : Closed0 (withPin := withPin) R 1 4 (pb1 R) :=
  ((c0_h1 R).mul (c0_xR R)).mul (c0_ab R 1)

lemma hs_spa0 : HasSpec (withPin := withPin) R 0 4 (-1) (spa0 R) :=
  ((HasSpec.ofLabel R .h0 rfl).mul (c0_aa R 0).spec).add
    (((c0_xP R).mul (c0_h1 R)).spec.mul (HasSpec.ofLabel R (.abvR 0 0) rfl))

lemma hs_spb2 : HasSpec (withPin := withPin) R 0 4 (-1) (spb2 R) :=
  (((HasSpec.ofLabel R .h0 rfl).mul (c0_ab R 2).spec).neg.add
    (((c0_xP R).mul (c0_h1 R)).spec.mul (HasSpec.ofLabel R (.abvR 1 2) rfl))).add
    (((c0_yP R).mul (c0_h1 R)).spec.mul (HasSpec.ofLabel R (.abvR 1 3) rfl))

lemma dP1_spa0 : dP1 (withPin := withPin) R (spa0 R) = yP R * pa0 R := by
  unfold spa0 pa0
  rw [map_add,
    dP1_mul_right_closed R (HasSpec.ofLabel R .h0 rfl) (c0_aa R 0).closed,
    dP1_mul_deg0 R ((c0_xP R).mul (c0_h1 R)).spec ((c0_xP R).mul (c0_h1 R)).closed,
    dP1_pA, dP1_pA]
  simp only [p1LabelBoundary, sub_mul, mul_assoc]; abel

lemma dP1_spb2 : dP1 (withPin := withPin) R (spb2 R) = xP R * pb1 R := by
  unfold spb2 pb1
  rw [map_add, map_add, map_neg,
    dP1_mul_right_closed R (HasSpec.ofLabel R .h0 rfl) (c0_ab R 2).closed,
    dP1_mul_deg0 R ((c0_xP R).mul (c0_h1 R)).spec ((c0_xP R).mul (c0_h1 R)).closed,
    dP1_mul_deg0 R ((c0_yP R).mul (c0_h1 R)).spec ((c0_yP R).mul (c0_h1 R)).closed,
    dP1_pA, dP1_pA, dP1_pA]
  simp only [p1LabelBoundary, mul_sub, sub_mul, mul_assoc]; abel

lemma dP1_ar2 : dP1 (withPin := withPin) R (ar2 R) =
    dot3 R (aa R) (at_ R) (aq0 R) + dot3 R (ab R) (at_ R) (aq1 R) -
    dot4 R (ac R) (at_ R) (aV R) := dP1_pA R .rel2 rfl

lemma dP1_ar2S : dP1 (withPin := withPin) R (pA R .rel2S rfl) =
    yR R * ar2 R * xQ R - xR R * ar2 R * yQ R -
    (tele3 R (aa R) (aaR R) (at_ R) (aq0 R) (aq0R R) +
     tele3 R (ab R) (abR R) (at_ R) (aq1 R) (aq1R R) -
     tele4 R (ac R) (acR R) (at_ R) (aV R) (aVR R)) := dP1_pA R .rel2S rfl

/-- Build a `DrinfeldTest` on `p1Data R withPin` from `P1V withPin` data. -/
def mkP1Test (s : ℕ) (v : Fin s → P1V withPin) (deg : Fin s → ℤ)
    (δ : Fin s → Fin s → pathAlgebra R (P1V withPin))
    (hspec : ∀ j i, HasSpec R (v j) (v i) (deg i - deg j + 1) (δ j i))
    (htri : ∀ j i, i.1 ≤ j.1 → δ j i = 0)
    (hmc : ∀ j l, j.1 < l.1 →
      ∑ i, δ j i * δ i l + ((deg j).negOnePow : ℤ) • dP1 R (δ j l) = 0) :
    P1Test R withPin :=
  @DrinfeldTest.mk R _ 8 (p1DiagQuiver withPin) (p1QD R withPin)
    s (fun i ↦ (v i).toFin) deg δ
    (fun j i ↦ (hspec j i).deg)
    (fun j i ↦ (hspec j i).left)
    (fun j i ↦ (hspec j i).right)
    htri
    (fun j l ↦ by
      by_cases h : j.1 < l.1
      · exact hmc j l h
      · have hle : l.1 ≤ j.1 := Nat.not_lt.mp h
        have hsum : ∑ i : Fin s, δ j i * δ i l = 0 := Finset.sum_eq_zero fun i _ ↦ by
          by_cases hi : i.1 ≤ j.1
          · rw [htri j i hi, zero_mul]
          · rw [htri i l (by omega), mul_zero]
        change ∑ i : Fin s, δ j i * δ i l + ((deg j).negOnePow : ℤ) • dP1 R (δ j l) = 0
        rw [hsum, htri j l hle, map_zero, smul_zero, add_zero])

/-- Reusable 3-term test `v₀ --f--> v₁ --g--> v₂` with deg-`-1` homotopy `h : v₀ → v₂`
satisfying `f * g = d h`. -/
def mkCone3 (v₀ v₁ v₂ : P1V withPin) (f g h : pathAlgebra R (P1V withPin))
    (hf : Closed0 R v₀ v₁ f) (hg : Closed0 R v₁ v₂ g) (hh : HasSpec R v₀ v₂ (-1) h)
    (hdh : dP1 R h = f * g) :
    P1Test R withPin :=
  mkP1Test R 3 ![v₀, v₁, v₂] ![1, 0, -1]
    (fun j i ↦ match j.1, i.1 with
      | 0, 1 => f
      | 1, 2 => g
      | 0, 2 => h
      | _, _ => 0)
    (fun j i ↦ by fin_cases j <;> fin_cases i <;> first | exact HasSpec.zero R | exact hf.spec | exact hg.spec | exact hh)
    (fun j i hji ↦ by fin_cases j <;> fin_cases i <;> simp at hji ⊢)
    (fun j l hjl ↦ by
      fin_cases j <;> fin_cases l <;> try (simp at hjl; done)
      all_goals simp [Fin.sum_univ_three, hf.closed, hg.closed, hdh])

/-- Reusable 3-term test `v₀, v₁ --(f, g)--> v₂` (all degree `0`, `df = dg = 0`). -/
def mkFork3 (v₀ v₁ v₂ : P1V withPin) (f g : pathAlgebra R (P1V withPin))
    (hf : Closed0 R v₀ v₂ f) (hg : Closed0 R v₁ v₂ g) :
    P1Test R withPin :=
  mkP1Test R 3 ![v₀, v₁, v₂] ![0, 0, -1]
    (fun j i ↦ match j.1, i.1 with
      | 0, 2 => f
      | 1, 2 => g
      | _, _ => 0)
    (fun j i ↦ by fin_cases j <;> fin_cases i <;> first | exact HasSpec.zero R | exact hf.spec | exact hg.spec)
    (fun j i hji ↦ by fin_cases j <;> fin_cases i <;> simp at hji ⊢)
    (fun j l hjl ↦ by
      fin_cases j <;> fin_cases l <;> try (simp at hjl; done)
      all_goals simp [Fin.sum_univ_three, hf.closed, hg.closed])

/-- Helper: restrict a 5-term `R|_∞ → H ⊕ Q|_∞` test parameterized by the `R₁ → Q₁` map `f`
and homotopy `h : R₀ → Q₁` with `d h = xR * f`. -/
def mkInfTest (f h : pathAlgebra R (P1V withPin))
    (hf : Closed0 R 3 7 f) (hh : HasSpec R 2 7 (-1) h) (hdh : dP1 R h = xR R * f) :
    P1Test R withPin :=
  mkP1Test R 5 ![2, 3, 5, 6, 7] ![1, 0, -1, 0, -1]
    (fun j i ↦ match j.1, i.1 with
      | 0, 1 => xR R
      | 1, 2 => ab R 2 * at_ R
      | 0, 2 => abR R 3 * at_ R
      | 1, 4 => f
      | 0, 4 => h
      | 3, 4 => xQ R
      | _, _ => 0)
    (fun j i ↦ by
      fin_cases j <;> fin_cases i <;> first
        | exact HasSpec.zero R
        | exact (c0_xR R).spec
        | exact ((c0_ab R 2).mul (c0_t R)).spec
        | exact (HasSpec.ofLabel R (.abvR 1 3) rfl).mul (c0_t R).spec
        | exact hf.spec
        | exact hh
        | exact (c0_xQ R).spec)
    (fun j i hji ↦ by fin_cases j <;> fin_cases i <;> simp at hji ⊢)
    (fun j l hjl ↦ by
      have habR : dP1 R (abR (withPin := withPin) R 3 * at_ R) = xR R * (ab R 2 * at_ R) := by
        rw [dP1_mul_right_closed R (HasSpec.ofLabel R (.abvR 1 3) rfl) (c0_t R).closed, dP1_pA]
        simp [p1LabelBoundary, mul_assoc]
      fin_cases j <;> fin_cases l <;> try (simp at hjl; done)
      all_goals simp [Fin.sum_univ_five, (c0_xR R).closed, ((c0_ab R 2).mul (c0_t R)).closed,
        hf.closed, (c0_xQ R).closed, habR, hdh])

end Helpers

/-! ## Section 2: The 12 explicit Drinfeld tests -/

section Tests

variable (R : Type) [CommRing R] (withPin : Bool)

/-- Test 0: `t : E → H` is invertible. -/
def p1TestTInv : P1Test R withPin :=
  mkP1Test R 2 ![4, 5] ![0, -1]
    (fun j i ↦ match j.1, i.1 with | 0, 1 => at_ R | _, _ => 0)
    (fun j i ↦ by fin_cases j <;> fin_cases i <;> first | exact HasSpec.zero R | exact (c0_t R).spec)
    (fun j i hji ↦ by fin_cases j <;> fin_cases i <;> simp at hji ⊢)
    (fun j l hjl ↦ by
      fin_cases j <;> fin_cases l <;> try (simp at hjl; done)
      simp [Fin.sum_univ_two, (c0_t R).closed])

/-- Test 1: `p₀|_0 : P|_0 → E` is invertible. -/
def p1TestP0Zero : P1Test R withPin :=
  mkCone3 R 0 1 4 (yP R) (pa0 R) (spa0 R) (c0_yP R) (c0_pa0 R) (hs_spa0 R) (dP1_spa0 R)

/-- Test 2: `p₁|_∞ : P|_∞ → E` is invertible. -/
def p1TestP1Inf : P1Test R withPin :=
  mkCone3 R 0 1 4 (xP R) (pb1 R) (spb2 R) (c0_xP R) (c0_pb1 R) (hs_spb2 R) (dP1_spb2 R)

/-- Test 3: `q₁|_0 : H → Q|_0` is invertible. -/
def p1TestQ1Zero : P1Test R withPin :=
  mkFork3 R 5 6 7 (aq1 R 0 * xQ R) (yQ R) ((c0_aq1 R 0).mul (c0_xQ R)) (c0_yQ R)

/-- Test 4: `q₀|_∞ : H → Q|_∞` is invertible. -/
def p1TestQ0Inf : P1Test R withPin :=
  mkFork3 R 5 6 7 (aq0 R 2 * yQ R) (xQ R) ((c0_aq0 R 2).mul (c0_yQ R)) (c0_xQ R)

/-- Test 5: `RHom(𝒪(-1), P → R → E(1))` is acyclic. -/
def p1TestTri1_0 : P1Test R withPin :=
  mkP1Test R 5 ![1, 2, 4, 4, 4] ![1, 0, -1, -1, -1]
    (fun j i ↦ match j.1, i.1 with
      | 0, 1 => ah1 R
      | 1, 2 => xR R * ac R 0
      | 1, 3 => xR R * ac R 1
      | 1, 4 => xR R * ac R 2
      | 0, 2 => ar1 R 0
      | 0, 3 => ar1 R 1
      | 0, 4 => ar1 R 2
      | _, _ => 0)
    (fun j i ↦ by
      fin_cases j <;> fin_cases i <;> first
        | exact HasSpec.zero R
        | exact (c0_h1 R).spec
        | exact ((c0_xR R).mul (c0_ac R _)).spec
        | exact HasSpec.ofLabel R (.rel1 _) rfl)
    (fun j i hji ↦ by fin_cases j <;> fin_cases i <;> simp at hji ⊢)
    (fun j l hjl ↦ by
      fin_cases j <;> fin_cases l <;> try (simp at hjl; done)
      all_goals simp [Fin.sum_univ_five, (c0_h1 R).closed,
        ((c0_xR R).mul (c0_ac R _)).closed, dP1_pA, p1LabelBoundary, mul_assoc])

def tri1Alpha {withPin : Bool} : Fin 4 → pathAlgebra R (P1V withPin)
  | 0 => ar1 R 0
  | 1 => ar1 R 1
  | 2 => ar1 R 2
  | 3 => ah1 R * acR R 4

def tri1Beta {withPin : Bool} : Fin 4 → pathAlgebra R (P1V withPin)
  | 0 => ah1 R * acR R 0
  | 1 => ar1 R 0 - ah1 R * acR R 1
  | 2 => ar1 R 1 - ah1 R * acR R 2
  | 3 => ar1 R 2 - ah1 R * acR R 3

def tri1Gamma {withPin : Bool} : Fin 4 → pathAlgebra R (P1V withPin)
  | 0 => -(pA R (.rel1S 0) rfl)
  | 1 => pA R (.rel1S 1) rfl
  | 2 => pA R (.rel1S 2) rfl
  | 3 => pA R (.rel1S 3) rfl

lemma hs_tri1Alpha {withPin : Bool} (k : Fin 4) :
    HasSpec (withPin := withPin) R 1 4 (-1) (tri1Alpha R k) := by
  fin_cases k
  · exact HasSpec.ofLabel R (.rel1 0) rfl
  · exact HasSpec.ofLabel R (.rel1 1) rfl
  · exact HasSpec.ofLabel R (.rel1 2) rfl
  · exact (c0_h1 R).spec.mul (HasSpec.ofLabel R (.cR 4) rfl)

lemma hs_tri1Beta {withPin : Bool} (k : Fin 4) :
    HasSpec (withPin := withPin) R 1 4 (-1) (tri1Beta R k) := by
  fin_cases k
  · exact (c0_h1 R).spec.mul (HasSpec.ofLabel R (.cR 0) rfl)
  · exact (HasSpec.ofLabel R (.rel1 0) rfl).sub ((c0_h1 R).spec.mul (HasSpec.ofLabel R (.cR 1) rfl))
  · exact (HasSpec.ofLabel R (.rel1 1) rfl).sub ((c0_h1 R).spec.mul (HasSpec.ofLabel R (.cR 2) rfl))
  · exact (HasSpec.ofLabel R (.rel1 2) rfl).sub ((c0_h1 R).spec.mul (HasSpec.ofLabel R (.cR 3) rfl))

lemma hs_tri1Gamma {withPin : Bool} (k : Fin 4) :
    HasSpec (withPin := withPin) R 0 4 (-2) (tri1Gamma R k) := by
  fin_cases k
  · exact (HasSpec.ofLabel R (.rel1S 0) rfl).neg
  · exact HasSpec.ofLabel R (.rel1S 1) rfl
  · exact HasSpec.ofLabel R (.rel1S 2) rfl
  · exact HasSpec.ofLabel R (.rel1S 3) rfl

lemma dP1_tri1Alpha {withPin : Bool} (k : Fin 4) :
    dP1 (withPin := withPin) R (tri1Alpha R k) = ah1 R * xR R * ac R k := by
  fin_cases k
  · exact dP1_pA R (.rel1 0) rfl
  · exact dP1_pA R (.rel1 1) rfl
  · exact dP1_pA R (.rel1 2) rfl
  · dsimp [tri1Alpha]
    rw [dP1_mul_deg0 R (c0_h1 R).spec (c0_h1 R).closed, dP1_pA]
    simp [p1LabelBoundary, mul_assoc]

lemma dP1_tri1Beta {withPin : Bool} (k : Fin 4) :
    dP1 (withPin := withPin) R (tri1Beta R k) = ah1 R * yR R * ac R k := by
  fin_cases k <;> dsimp [tri1Beta]
  · rw [dP1_mul_deg0 R (c0_h1 R).spec (c0_h1 R).closed, dP1_pA]
    simp [p1LabelBoundary, mul_assoc]
  all_goals
    rw [map_sub, dP1_pA, dP1_mul_deg0 R (c0_h1 R).spec (c0_h1 R).closed, dP1_pA]
    simp [p1LabelBoundary, mul_sub, mul_assoc]

lemma dP1_tri1Gamma {withPin : Bool} (k : Fin 4) :
    dP1 (withPin := withPin) R (tri1Gamma R k) =
      -(yP R * tri1Alpha R k) + xP R * tri1Beta R k + ah0 R * ac R k := by
  fin_cases k <;> dsimp [tri1Gamma, tri1Alpha, tri1Beta]
  · rw [map_neg, dP1_pA]; simp only [p1LabelBoundary, mul_assoc]; abel
  all_goals
    rw [dP1_pA]; simp only [p1LabelBoundary, mul_sub, mul_assoc]; abel

/-- Test 6: `RHom(𝒪(-2), P → R → E(1))` is acyclic. -/
def p1TestTri1_1 : P1Test R withPin :=
  mkP1Test R 8 ![0, 1, 1, 3, 4, 4, 4, 4] ![1, 0, 0, -1, -2, -2, -2, -2]
    (fun j i ↦ match j.1, i.1 with
      | 0, 1 => yP R
      | 0, 2 => -(xP R)
      | 1, 3 => ah1 R * xR R
      | 2, 3 => ah1 R * yR R
      | 0, 3 => ah0 R
      | 3, 4 => ac R 0
      | 3, 5 => ac R 1
      | 3, 6 => ac R 2
      | 3, 7 => ac R 3
      | 1, 4 => -(tri1Alpha R 0)
      | 1, 5 => -(tri1Alpha R 1)
      | 1, 6 => -(tri1Alpha R 2)
      | 1, 7 => -(tri1Alpha R 3)
      | 2, 4 => -(tri1Beta R 0)
      | 2, 5 => -(tri1Beta R 1)
      | 2, 6 => -(tri1Beta R 2)
      | 2, 7 => -(tri1Beta R 3)
      | 0, 4 => tri1Gamma R 0
      | 0, 5 => tri1Gamma R 1
      | 0, 6 => tri1Gamma R 2
      | 0, 7 => tri1Gamma R 3
      | _, _ => 0)
    (fun j i ↦ by
      fin_cases j <;> fin_cases i <;> first
        | exact HasSpec.zero R
        | exact (c0_yP R).spec
        | exact (c0_xP R).neg.spec
        | exact ((c0_h1 R).mul (c0_xR R)).spec
        | exact ((c0_h1 R).mul (c0_yR R)).spec
        | exact HasSpec.ofLabel R .h0 rfl
        | exact (c0_ac R _).spec
        | exact (hs_tri1Alpha R _).neg
        | exact (hs_tri1Beta R _).neg
        | exact hs_tri1Gamma R _)
    (fun j i hji ↦ by fin_cases j <;> fin_cases i <;> simp at hji ⊢)
    (fun j l hjl ↦ by
      fin_cases j <;> fin_cases l <;> try (simp at hjl; done)
      all_goals
        simp [Fin.sum_univ_eight, (c0_yP R).closed, (c0_xP R).closed,
          ((c0_h1 R).mul (c0_xR R)).closed, ((c0_h1 R).mul (c0_yR R)).closed, (c0_ac R _).closed,
          dP1_tri1Alpha, dP1_tri1Beta, dP1_tri1Gamma, dP1_pA, p1LabelBoundary,
          mul_assoc, sub_eq_add_neg]
      all_goals abel)

/-- Helper entry for `tri2_0` middle-layer `E^{10}`. -/
def tri2_0In {withPin : Bool} : ℕ → pathAlgebra R (P1V withPin)
  | 1 => aa R 0 | 2 => aa R 1 | 3 => aa R 2
  | 4 => ab R 0 | 5 => ab R 1 | 6 => ab R 2
  | 7 => ac R 0 | 8 => ac R 1 | 9 => ac R 2 | 10 => ac R 3
  | _ => 0

def tri2_0Out {withPin : Bool} : ℕ → pathAlgebra R (P1V withPin)
  | 1 => at_ R * aq0 R 0 | 2 => at_ R * aq0 R 1 | 3 => at_ R * aq0 R 2
  | 4 => at_ R * aq1 R 0 | 5 => at_ R * aq1 R 1 | 6 => at_ R * aq1 R 2
  | 7 => -(at_ R * aV R 0) | 8 => -(at_ R * aV R 1)
  | 9 => -(at_ R * aV R 2) | 10 => -(at_ R * aV R 3)
  | _ => 0

lemma c0_tri2_0In {withPin : Bool} : ∀ k : ℕ,
    Closed0 (withPin := withPin) R 3 4 (tri2_0In R k)
  | 1 => c0_aa R 0 | 2 => c0_aa R 1 | 3 => c0_aa R 2
  | 4 => c0_ab R 0 | 5 => c0_ab R 1 | 6 => c0_ab R 2
  | 7 => c0_ac R 0 | 8 => c0_ac R 1 | 9 => c0_ac R 2 | 10 => c0_ac R 3
  | 0 | _ + 11 => ⟨HasSpec.zero R, map_zero _⟩

lemma c0_tri2_0Out {withPin : Bool} : ∀ k : ℕ,
    Closed0 (withPin := withPin) R 4 6 (tri2_0Out R k)
  | 1 => (c0_t R).mul (c0_aq0 R 0) | 2 => (c0_t R).mul (c0_aq0 R 1)
  | 3 => (c0_t R).mul (c0_aq0 R 2) | 4 => (c0_t R).mul (c0_aq1 R 0)
  | 5 => (c0_t R).mul (c0_aq1 R 1) | 6 => (c0_t R).mul (c0_aq1 R 2)
  | 7 => ((c0_t R).mul (c0_aV R 0)).neg | 8 => ((c0_t R).mul (c0_aV R 1)).neg
  | 9 => ((c0_t R).mul (c0_aV R 2)).neg | 10 => ((c0_t R).mul (c0_aV R 3)).neg
  | 0 | _ + 11 => ⟨HasSpec.zero R, map_zero _⟩

/-- Test 7: `RHom(𝒪(-2), R → E² ⊕ E(1) → Q)` is acyclic. -/
def p1TestTri2_0 : P1Test R withPin :=
  mkP1Test R 12
    (fun i ↦ if i.1 = 0 then 3 else if i.1 = 11 then 6 else 4)
    (fun i ↦ if i.1 = 0 then 1 else if i.1 = 11 then -1 else 0)
    (fun j i ↦ if j.1 = 0 ∧ i.1 = 11 then ar2 R
      else if j.1 = 0 then tri2_0In R i.1
      else if i.1 = 11 then tri2_0Out R j.1
      else 0)
    (fun j i ↦ by
      by_cases hj0 : j.1 = 0 <;> by_cases hi11 : i.1 = 11
      · simp only [hj0, hi11, ↓reduceIte, and_self, Nat.reduceEqDiff]
        exact HasSpec.ofLabel R .rel2 rfl
      · by_cases hi0 : i.1 = 0
        · simp [hj0, hi0, tri2_0In, HasSpec.zero]
        · simp only [hj0, hi11, hi0, ↓reduceIte, and_false]
          exact (c0_tri2_0In R i.1).spec
      · by_cases hj11 : j.1 = 11
        · simp [hi11, hj11, tri2_0Out, HasSpec.zero]
        · simp only [hj0, hi11, hj11, ↓reduceIte, false_and]
          exact (c0_tri2_0Out R j.1).spec
      · simp only [hj0, hi11, ↓reduceIte, false_and]
        exact HasSpec.zero R)
    (fun j i hji ↦ by
      by_cases hj0 : j.1 = 0
      · have hi0 : i.1 = 0 := by omega
        simp [hj0, hi0, tri2_0In]
      by_cases hi11 : i.1 = 11
      · have := j.2; have hj11 : j.1 = 11 := by omega
        simp [hi11, hj11, tri2_0Out]
      · simp [hj0, hi11])
    (fun j l hjl ↦ by
      by_cases hj0 : j.1 = 0 <;> by_cases hl11 : l.1 = 11
      · have hcongr := Finset.sum_congr (s₁ := Finset.univ)
          (f := fun i : Fin 12 ↦
            (if j.1 = 0 ∧ i.1 = 11 then ar2 (withPin := withPin) R
              else if j.1 = 0 then tri2_0In R i.1
              else if i.1 = 11 then tri2_0Out R j.1 else 0) *
            (if i.1 = 0 ∧ l.1 = 11 then ar2 R
              else if i.1 = 0 then tri2_0In R l.1
              else if l.1 = 11 then tri2_0Out R i.1 else 0))
          (g := fun i : Fin 12 ↦ tri2_0In (withPin := withPin) R i.1 * tri2_0Out R i.1)
          rfl fun i _ ↦ by
            by_cases hi11 : i.1 = 11 <;> by_cases hi0 : i.1 = 0 <;>
              simp [hj0, hl11, hi11, hi0, tri2_0In, tri2_0Out]
        rw [hcongr]
        simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, Fin.val_castSucc, Fin.val_last,
          zero_add, add_zero, tri2_0In, tri2_0Out, mul_zero, mul_neg,
          mul_assoc, hj0, hl11, ↓reduceIte, and_self, Int.negOnePow_one, Units.val_neg,
          Units.val_one, neg_one_zsmul, dP1_ar2, dot3, dot4]
        abel
      · have h0 : dP1 (withPin := withPin) R (tri2_0In R l.1) = 0 := by
          rcases l with ⟨l, hl⟩
          match l with
          | 1 => exact (c0_aa R 0).closed
          | 2 => exact (c0_aa R 1).closed
          | 3 => exact (c0_aa R 2).closed
          | 4 => exact (c0_ab R 0).closed
          | 5 => exact (c0_ab R 1).closed
          | 6 => exact (c0_ab R 2).closed
          | 7 => exact (c0_ac R 0).closed
          | 8 => exact (c0_ac R 1).closed
          | 9 => exact (c0_ac R 2).closed
          | 10 => exact (c0_ac R 3).closed
          | 0 | _ + 11 => exact map_zero _
        have hs : ∑ i : Fin 12,
            (if j.1 = 0 ∧ i.1 = 11 then ar2 (withPin := withPin) R else if j.1 = 0 then tri2_0In R i.1 else if i.1 = 11 then tri2_0Out R j.1 else 0) *
            (if i.1 = 0 ∧ l.1 = 11 then ar2 R else if i.1 = 0 then tri2_0In R l.1 else if l.1 = 11 then tri2_0Out R i.1 else 0) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by
            by_cases hi0 : i.1 = 0 <;> by_cases hi11 : i.1 = 11 <;>
              simp [hj0, hl11, hi0, hi11, tri2_0In]
        rw [hs]; simp [hj0, hl11, h0]
      · have h0 : dP1 (withPin := withPin) R (tri2_0Out R j.1) = 0 := (c0_tri2_0Out R j.1).closed
        have hs : ∑ i : Fin 12,
            (if j.1 = 0 ∧ i.1 = 11 then ar2 (withPin := withPin) R else if j.1 = 0 then tri2_0In R i.1 else if i.1 = 11 then tri2_0Out R j.1 else 0) *
            (if i.1 = 0 ∧ l.1 = 11 then ar2 R else if i.1 = 0 then tri2_0In R l.1 else if l.1 = 11 then tri2_0Out R i.1 else 0) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by
            by_cases hi0 : i.1 = 0 <;> by_cases hi11 : i.1 = 11 <;>
              simp [hj0, hl11, hi0, hi11, tri2_0Out]
        rw [hs]; simp [hj0, hl11, h0]
      · have hs : ∑ i : Fin 12,
            (if j.1 = 0 ∧ i.1 = 11 then ar2 (withPin := withPin) R else if j.1 = 0 then tri2_0In R i.1 else if i.1 = 11 then tri2_0Out R j.1 else 0) *
            (if i.1 = 0 ∧ l.1 = 11 then ar2 R else if i.1 = 0 then tri2_0In R l.1 else if l.1 = 11 then tri2_0Out R i.1 else 0) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by
            by_cases hi0 : i.1 = 0 <;> by_cases hi11 : i.1 = 11 <;>
              simp [hj0, hl11, hi0, hi11, tri2_0In]
        simp [hj0, hl11])

-- Middle layer (`3..15`) entries for `tri2_1` (`size = 17`).
def tri2_1In0 {withPin : Bool} : ℕ → pathAlgebra R (P1V withPin)
  | 3 => aaR R 0 | 4 => -(aaR R 1) | 5 => -(aaR R 2) | 6 => -(aaR R 3)
  | 7 => abR R 0 | 8 => -(abR R 1) | 9 => -(abR R 2) | 10 => -(abR R 3)
  | 11 => acR R 0 | 12 => -(acR R 1) | 13 => -(acR R 2) | 14 => -(acR R 3) | 15 => -(acR R 4)
  | _ => 0

def tri2_1In1 {withPin : Bool} : ℕ → pathAlgebra R (P1V withPin)
  | 3 => aa R 0 | 4 => aa R 1 | 5 => aa R 2 | 6 => 0
  | 7 => ab R 0 | 8 => ab R 1 | 9 => ab R 2 | 10 => 0
  | 11 => ac R 0 | 12 => ac R 1 | 13 => ac R 2 | 14 => ac R 3 | 15 => 0
  | _ => 0

def tri2_1In2 {withPin : Bool} : ℕ → pathAlgebra R (P1V withPin)
  | 3 => 0 | 4 => aa R 0 | 5 => aa R 1 | 6 => aa R 2
  | 7 => 0 | 8 => ab R 0 | 9 => ab R 1 | 10 => ab R 2
  | 11 => 0 | 12 => ac R 0 | 13 => ac R 1 | 14 => ac R 2 | 15 => ac R 3
  | _ => 0

def tri2_1Out {withPin : Bool} : ℕ → pathAlgebra R (P1V withPin)
  | 3 => at_ R * aq0 R 0 * xQ R | 4 => at_ R * aq0 R 1 * xQ R
  | 5 => at_ R * aq0 R 2 * xQ R | 6 => at_ R * aq0 R 2 * yQ R
  | 7 => at_ R * aq1 R 0 * xQ R | 8 => at_ R * aq1 R 1 * xQ R
  | 9 => at_ R * aq1 R 2 * xQ R | 10 => at_ R * aq1 R 2 * yQ R
  | 11 => -(at_ R * aV R 0 * xQ R) | 12 => -(at_ R * aV R 1 * xQ R)
  | 13 => -(at_ R * aV R 2 * xQ R) | 14 => -(at_ R * aV R 3 * xQ R)
  | 15 => -(at_ R * aV R 3 * yQ R)
  | _ => 0

def tri2_1Corr2 {withPin : Bool} : pathAlgebra R (P1V withPin) :=
  aa R 0 * at_ R * aq0R R 0 + aa R 1 * at_ R * aq0R R 1 +
  ab R 0 * at_ R * aq1R R 0 + ab R 1 * at_ R * aq1R R 1 -
  ac R 0 * at_ R * aVR R 0 - ac R 1 * at_ R * aVR R 1 - ac R 2 * at_ R * aVR R 2

def tri2_1Del {withPin : Bool} (j i : Fin 17) : pathAlgebra R (P1V withPin) :=
  if j.1 = 0 ∧ i.1 = 1 then yR R
  else if j.1 = 0 ∧ i.1 = 2 then -(xR R)
  else if j.1 = 0 ∧ i.1 = 16 then -(pA R .rel2S rfl)
  else if j.1 = 1 ∧ i.1 = 16 then -(ar2 R * xQ R)
  else if j.1 = 2 ∧ i.1 = 16 then -(ar2 R * yQ R) + tri2_1Corr2 R
  else if j.1 = 0 ∧ 3 ≤ i.1 ∧ i.1 ≤ 15 then tri2_1In0 R i.1
  else if j.1 = 1 ∧ 3 ≤ i.1 ∧ i.1 ≤ 15 then tri2_1In1 R i.1
  else if j.1 = 2 ∧ 3 ≤ i.1 ∧ i.1 ≤ 15 then tri2_1In2 R i.1
  else if (3 ≤ j.1 ∧ j.1 ≤ 15) ∧ i.1 = 16 then tri2_1Out R j.1
  else 0

lemma hs_tri2_1In0 {withPin : Bool} : ∀ k : ℕ, 3 ≤ k ∧ k ≤ 15 →
    HasSpec (withPin := withPin) R 2 4 (-1) (tri2_1In0 R k)
  | 3, _ => HasSpec.ofLabel R (.abvR 0 0) rfl
  | 4, _ => (HasSpec.ofLabel R (.abvR 0 1) rfl).neg
  | 5, _ => (HasSpec.ofLabel R (.abvR 0 2) rfl).neg
  | 6, _ => (HasSpec.ofLabel R (.abvR 0 3) rfl).neg
  | 7, _ => HasSpec.ofLabel R (.abvR 1 0) rfl
  | 8, _ => (HasSpec.ofLabel R (.abvR 1 1) rfl).neg
  | 9, _ => (HasSpec.ofLabel R (.abvR 1 2) rfl).neg
  | 10, _ => (HasSpec.ofLabel R (.abvR 1 3) rfl).neg
  | 11, _ => HasSpec.ofLabel R (.cR 0) rfl
  | 12, _ => (HasSpec.ofLabel R (.cR 1) rfl).neg
  | 13, _ => (HasSpec.ofLabel R (.cR 2) rfl).neg
  | 14, _ => (HasSpec.ofLabel R (.cR 3) rfl).neg
  | 15, _ => (HasSpec.ofLabel R (.cR 4) rfl).neg
  | 0, h | 1, h | 2, h | _ + 16, h => absurd h (by omega)

lemma c0_tri2_1In1 {withPin : Bool} : ∀ k : ℕ,
    Closed0 (withPin := withPin) R 3 4 (tri2_1In1 R k)
  | 3 => c0_aa R 0 | 4 => c0_aa R 1 | 5 => c0_aa R 2
  | 7 => c0_ab R 0 | 8 => c0_ab R 1 | 9 => c0_ab R 2
  | 11 => c0_ac R 0 | 12 => c0_ac R 1 | 13 => c0_ac R 2 | 14 => c0_ac R 3
  | 0 | 1 | 2 | 6 | 10 | 15 | _ + 16 => ⟨HasSpec.zero R, map_zero _⟩

lemma c0_tri2_1In2 {withPin : Bool} : ∀ k : ℕ,
    Closed0 (withPin := withPin) R 3 4 (tri2_1In2 R k)
  | 4 => c0_aa R 0 | 5 => c0_aa R 1 | 6 => c0_aa R 2
  | 8 => c0_ab R 0 | 9 => c0_ab R 1 | 10 => c0_ab R 2
  | 12 => c0_ac R 0 | 13 => c0_ac R 1 | 14 => c0_ac R 2 | 15 => c0_ac R 3
  | 0 | 1 | 2 | 3 | 7 | 11 | _ + 16 => ⟨HasSpec.zero R, map_zero _⟩

lemma c0_tri2_1Out {withPin : Bool} : ∀ k : ℕ,
    Closed0 (withPin := withPin) R 4 7 (tri2_1Out R k)
  | 3 => ((c0_t R).mul (c0_aq0 R 0)).mul (c0_xQ R)
  | 4 => ((c0_t R).mul (c0_aq0 R 1)).mul (c0_xQ R)
  | 5 => ((c0_t R).mul (c0_aq0 R 2)).mul (c0_xQ R)
  | 6 => ((c0_t R).mul (c0_aq0 R 2)).mul (c0_yQ R)
  | 7 => ((c0_t R).mul (c0_aq1 R 0)).mul (c0_xQ R)
  | 8 => ((c0_t R).mul (c0_aq1 R 1)).mul (c0_xQ R)
  | 9 => ((c0_t R).mul (c0_aq1 R 2)).mul (c0_xQ R)
  | 10 => ((c0_t R).mul (c0_aq1 R 2)).mul (c0_yQ R)
  | 11 => (((c0_t R).mul (c0_aV R 0)).mul (c0_xQ R)).neg
  | 12 => (((c0_t R).mul (c0_aV R 1)).mul (c0_xQ R)).neg
  | 13 => (((c0_t R).mul (c0_aV R 2)).mul (c0_xQ R)).neg
  | 14 => (((c0_t R).mul (c0_aV R 3)).mul (c0_xQ R)).neg
  | 15 => (((c0_t R).mul (c0_aV R 3)).mul (c0_yQ R)).neg
  | 0 | 1 | 2 | _ + 16 => ⟨HasSpec.zero R, map_zero _⟩

lemma dP1_tri2_1In0 {withPin : Bool} : ∀ k : ℕ, 3 ≤ k ∧ k ≤ 15 →
    dP1 (withPin := withPin) R (tri2_1In0 R k) =
      yR R * tri2_1In1 R k - xR R * tri2_1In2 R k
  | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => by
    simp [tri2_1In0, tri2_1In1, tri2_1In2, dP1_pA, p1LabelBoundary, sub_eq_add_neg, add_comm]
  | 0, h | 1, h | 2, h | _ + 16, h => absurd h (by omega)

lemma hs_tri2_1Corr2 {withPin : Bool} :
    HasSpec (withPin := withPin) R 3 7 (-1) (tri2_1Corr2 R) := by
  unfold tri2_1Corr2
  refine ((((((c0_aa R 0).mul (c0_t R)).spec.mul (HasSpec.ofLabel R (.qR 0 0) rfl)).add
    (((c0_aa R 1).mul (c0_t R)).spec.mul (HasSpec.ofLabel R (.qR 0 1) rfl))).add
    (((c0_ab R 0).mul (c0_t R)).spec.mul (HasSpec.ofLabel R (.qR 1 0) rfl))).add
    (((c0_ab R 1).mul (c0_t R)).spec.mul (HasSpec.ofLabel R (.qR 1 1) rfl))).sub
    (((c0_ac R 0).mul (c0_t R)).spec.mul (HasSpec.ofLabel R (.vzR 0 0) rfl)) |>.sub
    (((c0_ac R 1).mul (c0_t R)).spec.mul (HasSpec.ofLabel R (.vzR 0 1) rfl)) |>.sub
    (((c0_ac R 2).mul (c0_t R)).spec.mul (HasSpec.ofLabel R (.vzR 0 2) rfl))

lemma sum_fin17_mid (f : ℕ → pathAlgebra R (P1V withPin))
    (h0 : f 0 = 0) (h1 : f 1 = 0) (h2 : f 2 = 0) (h16 : f 16 = 0) :
    (∑ i : Fin 17, f i.1) =
      f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 := by
  simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, Fin.val_castSucc, Fin.val_last,
    h0, h1, h2, h16, zero_add, add_zero]

lemma dP1_tri2_1Corr2 {withPin : Bool} :
    dP1 (withPin := withPin) R (tri2_1Corr2 R) =
      (aa R 0 * at_ R * (aq0 R 0 * yQ R - aq0 R 1 * xQ R) +
       aa R 1 * at_ R * (aq0 R 1 * yQ R - aq0 R 2 * xQ R)) +
      (ab R 0 * at_ R * (aq1 R 0 * yQ R - aq1 R 1 * xQ R) +
       ab R 1 * at_ R * (aq1 R 1 * yQ R - aq1 R 2 * xQ R)) -
      (ac R 0 * at_ R * (aV R 0 * yQ R - aV R 1 * xQ R) +
       ac R 1 * at_ R * (aV R 1 * yQ R - aV R 2 * xQ R) +
       ac R 2 * at_ R * (aV R 2 * yQ R - aV R 3 * xQ R)) := by
  unfold tri2_1Corr2
  have hterm (x : pathAlgebra R (P1V withPin)) (hx : Closed0 (withPin := withPin) R 3 5 x)
      (l : P1Label) (hl : l.isPin = false) :
      dP1 (withPin := withPin) R (x * pA R l hl) = x * p1LabelBoundary R l := by
    rw [dP1_mul_deg0 R hx.spec hx.closed, dP1_pA]
  simp only [map_add, map_sub]
  rw [hterm _ ((c0_aa R 0).mul (c0_t R)) (.qR 0 0) rfl,
      hterm _ ((c0_aa R 1).mul (c0_t R)) (.qR 0 1) rfl,
      hterm _ ((c0_ab R 0).mul (c0_t R)) (.qR 1 0) rfl,
      hterm _ ((c0_ab R 1).mul (c0_t R)) (.qR 1 1) rfl,
      hterm _ ((c0_ac R 0).mul (c0_t R)) (.vzR 0 0) rfl,
      hterm _ ((c0_ac R 1).mul (c0_t R)) (.vzR 0 1) rfl,
      hterm _ ((c0_ac R 2).mul (c0_t R)) (.vzR 0 2) rfl]
  simp only [p1LabelBoundary]; abel

lemma tri2_1Del_eq_zero_of_ne {withPin : Bool} {a b : Fin 17}
    (h0 : a.1 ≠ 0) (h1 : a.1 ≠ 1) (h2 : a.1 ≠ 2) (h16 : b.1 ≠ 16) :
    tri2_1Del (withPin := withPin) R a b = 0 := by
  unfold tri2_1Del; simp [h0, h1, h2, h16]

lemma tri2_1Del_spec {withPin : Bool} (j i : Fin 17) :
    HasSpec (withPin := withPin) R
      (if j.1 = 0 then 2 else if j.1 = 1 ∨ j.1 = 2 then 3 else if j.1 = 16 then 7 else 4)
      (if i.1 = 0 then 2 else if i.1 = 1 ∨ i.1 = 2 then 3 else if i.1 = 16 then 7 else 4)
      ((if i.1 = 0 then 1 else if i.1 = 1 ∨ i.1 = 2 then 0 else if i.1 = 16 then -2 else -1) -
       (if j.1 = 0 then 1 else if j.1 = 1 ∨ j.1 = 2 then 0 else if j.1 = 16 then -2 else -1) + 1)
      (tri2_1Del R j i) := by
  dsimp only [tri2_1Del]
  by_cases h1 : j.1 = 0 ∧ i.1 = 1
  · simp only [h1.1, h1.2, and_self, ↓reduceIte, Nat.reduceEqDiff, true_or]; exact (c0_yR R).spec
  rw [ite_eq_right h1]
  by_cases h2 : j.1 = 0 ∧ i.1 = 2
  · simp only [h2.1, h2.2, and_self, ↓reduceIte, Nat.reduceEqDiff, or_true]; exact (c0_xR R).neg.spec
  rw [ite_eq_right h2]
  by_cases h3 : j.1 = 0 ∧ i.1 = 16
  · simp only [h3.1, h3.2, and_self, ↓reduceIte, Nat.reduceEqDiff, or_self]
    exact (HasSpec.ofLabel R .rel2S rfl).neg
  rw [ite_eq_right h3]
  by_cases h4 : j.1 = 1 ∧ i.1 = 16
  · simp only [h4.1, h4.2, and_self, ↓reduceIte, Nat.reduceEqDiff, true_or, or_self]
    exact ((HasSpec.ofLabel R .rel2 rfl).mul (c0_xQ R).spec).neg
  rw [ite_eq_right h4]
  by_cases h5 : j.1 = 2 ∧ i.1 = 16
  · simp only [h5.1, h5.2, and_self, ↓reduceIte, Nat.reduceEqDiff, or_true, or_self]
    exact ((HasSpec.ofLabel R .rel2 rfl).mul (c0_yQ R).spec).neg.add (hs_tri2_1Corr2 R)
  rw [ite_eq_right h5]
  by_cases h6 : j.1 = 0 ∧ 3 ≤ i.1 ∧ i.1 ≤ 15
  · have hi : i.1 ≠ 0 ∧ i.1 ≠ 1 ∧ i.1 ≠ 2 ∧ i.1 ≠ 16 := by omega
    simp only [h6.1, h6.2, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2, and_self, ↓reduceIte, or_self]
    exact hs_tri2_1In0 R i.1 h6.2
  rw [ite_eq_right h6]
  by_cases h7 : j.1 = 1 ∧ 3 ≤ i.1 ∧ i.1 ≤ 15
  · have hi : i.1 ≠ 0 ∧ i.1 ≠ 1 ∧ i.1 ≠ 2 ∧ i.1 ≠ 16 := by omega
    simp only [h7.1, h7.2, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2, and_self, ↓reduceIte, true_or, or_self,
      Nat.reduceEqDiff]
    exact (c0_tri2_1In1 R i.1).spec
  rw [ite_eq_right h7]
  by_cases h8 : j.1 = 2 ∧ 3 ≤ i.1 ∧ i.1 ≤ 15
  · have hi : i.1 ≠ 0 ∧ i.1 ≠ 1 ∧ i.1 ≠ 2 ∧ i.1 ≠ 16 := by omega
    simp only [h8.1, h8.2, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2, and_self, ↓reduceIte, or_true, or_self,
      Nat.reduceEqDiff]
    exact (c0_tri2_1In2 R i.1).spec
  rw [ite_eq_right h8]
  by_cases h9 : (3 ≤ j.1 ∧ j.1 ≤ 15) ∧ i.1 = 16
  · have hj : j.1 ≠ 0 ∧ j.1 ≠ 1 ∧ j.1 ≠ 2 ∧ j.1 ≠ 16 := by omega
    simp only [h9.1, h9.2, hj.1, hj.2.1, hj.2.2.1, hj.2.2.2, and_self, ↓reduceIte, or_self,
      Nat.reduceEqDiff]
    exact (c0_tri2_1Out R j.1).spec
  rw [ite_eq_right h9]
  exact HasSpec.zero R

set_option maxHeartbeats 800000 in
/-- Test 8: `RHom(𝒪(-3), R → E² ⊕ E(1) → Q)` is acyclic. -/
def p1TestTri2_1 : P1Test R withPin :=
  mkP1Test R 17
    (fun i ↦ if i.1 = 0 then 2 else if i.1 = 1 ∨ i.1 = 2 then 3 else if i.1 = 16 then 7 else 4)
    (fun i ↦ if i.1 = 0 then 1 else if i.1 = 1 ∨ i.1 = 2 then 0 else if i.1 = 16 then -2 else -1)
    (tri2_1Del R)
    (tri2_1Del_spec R)
    (fun j i hji ↦ by
      unfold tri2_1Del; split_ifs <;> first | rfl | omega)
    (fun j l _hjl ↦ by
      have hmid_eq (f : ℕ → pathAlgebra R (P1V withPin))
          (hf : ∀ i : Fin 17, 3 ≤ i.1 ∧ i.1 ≤ 15 → tri2_1Del (withPin := withPin) R j i * tri2_1Del R i l = f i.1)
          (h0 : ∀ i : Fin 17, ¬(3 ≤ i.1 ∧ i.1 ≤ 15) → tri2_1Del (withPin := withPin) R j i * tri2_1Del R i l = 0) :
          ∑ i : Fin 17, tri2_1Del (withPin := withPin) R j i * tri2_1Del R i l =
            f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 := by
        let g (k : ℕ) := if 3 ≤ k ∧ k ≤ 15 then f k else 0
        have := Finset.sum_congr (s₁ := Finset.univ)
          (f := fun i : Fin 17 ↦ tri2_1Del (withPin := withPin) R j i * tri2_1Del R i l)
          (g := fun i : Fin 17 ↦ g i.1) rfl fun i _ ↦ by
            by_cases hi : 3 ≤ i.1 ∧ i.1 ≤ 15
            · simp [g, hi, hf i hi]
            · simp [g, hi, h0 i hi]
        rw [this, sum_fin17_mid R withPin g (by simp [g]) (by simp [g]) (by simp [g]) (by simp [g])]
        simp [g]
      have hmul_eval {a b : Fin 17} :
          (a.1 = 0 ∧ b.1 = 1 → tri2_1Del (withPin := withPin) R a b = yR R) ∧
          (a.1 = 0 ∧ b.1 = 2 → tri2_1Del (withPin := withPin) R a b = -(xR R)) ∧
          (a.1 = 1 ∧ b.1 = 16 → tri2_1Del (withPin := withPin) R a b = -(ar2 R * xQ R)) ∧
          (a.1 = 2 ∧ b.1 = 16 → tri2_1Del (withPin := withPin) R a b = -(ar2 R * yQ R) + tri2_1Corr2 R) :=
        ⟨fun h ↦ by unfold tri2_1Del; simp [h.1, h.2],
         fun h ↦ by unfold tri2_1Del; simp [h.1, h.2],
         fun h ↦ by unfold tri2_1Del; simp [h.1, h.2],
         fun h ↦ by unfold tri2_1Del; simp [h.1, h.2]⟩
      have hmul_mid {a b : Fin 17} :
          (a.1 = 0 ∧ 3 ≤ b.1 ∧ b.1 ≤ 15 → tri2_1Del (withPin := withPin) R a b = tri2_1In0 R b.1) ∧
          (a.1 = 1 ∧ 3 ≤ b.1 ∧ b.1 ≤ 15 → tri2_1Del (withPin := withPin) R a b = tri2_1In1 R b.1) ∧
          (a.1 = 2 ∧ 3 ≤ b.1 ∧ b.1 ≤ 15 → tri2_1Del (withPin := withPin) R a b = tri2_1In2 R b.1) ∧
          ((3 ≤ a.1 ∧ a.1 ≤ 15) ∧ b.1 = 16 → tri2_1Del (withPin := withPin) R a b = tri2_1Out R a.1) :=
        ⟨fun h ↦ by
           have hb : b.1 ≠ 1 ∧ b.1 ≠ 2 ∧ b.1 ≠ 16 := by omega
           unfold tri2_1Del; simp only [h.1, h.2, hb.1, hb.2.1, hb.2.2, and_self, and_false, ↓reduceIte],
         fun h ↦ by
           have hb : b.1 ≠ 16 := by omega
           unfold tri2_1Del; simp only [h.1, h.2, hb, Nat.reduceEqDiff, and_self, and_false, false_and, ↓reduceIte],
         fun h ↦ by
           have hb : b.1 ≠ 16 := by omega
           unfold tri2_1Del; simp only [h.1, h.2, hb, Nat.reduceEqDiff, and_self, and_false, false_and, ↓reduceIte],
         fun h ↦ by
           have ha : a.1 ≠ 0 ∧ a.1 ≠ 1 ∧ a.1 ≠ 2 := by omega
           unfold tri2_1Del; simp only [h.1, h.2, ha.1, ha.2.1, ha.2.2, and_self, false_and, ↓reduceIte]⟩
      have hzero_le {a b : Fin 17} (h : b.1 ≤ a.1) : tri2_1Del (withPin := withPin) R a b = 0 := by
        unfold tri2_1Del; split_ifs <;> first | rfl | omega
      by_cases h1 : j.1 = 1 ∧ l.1 = 16
      · have hs := hmid_eq (fun k ↦ tri2_1In1 R k * tri2_1Out R k)
          (fun i hi ↦ by rw [hmul_mid.2.1 ⟨h1.1, hi⟩, hmul_mid.2.2.2 ⟨hi, h1.2⟩])
          (fun i hi ↦ by
            have : i.1 ≤ j.1 ∨ i.1 = 2 ∨ i.1 = 16 := by omega
            rcases this with h | h | h
            · rw [hzero_le h, zero_mul]
            · rw [show tri2_1Del R j i = 0 by unfold tri2_1Del; simp [h1.1, h], zero_mul]
            · rw [hzero_le (by omega : l.1 ≤ i.1), mul_zero])
        have hd : dP1 (withPin := withPin) R (tri2_1Del R j l) = -(dP1 R (ar2 R) * xQ R) := by
          unfold tri2_1Del; simp only [h1.1, h1.2, Nat.reduceEqDiff, and_self, ↓reduceIte,
            false_and, map_neg]
          rw [dP1_mul_right_closed R (HasSpec.ofLabel R .rel2 rfl) (c0_xQ R).closed]
        rw [hs, hd, dP1_ar2]
        simp only [h1.1, Nat.reduceEqDiff, ↓reduceIte, true_or, Int.negOnePow_zero, Units.val_one,
          one_zsmul, tri2_1In1, tri2_1Out, dot3, dot4, zero_mul, add_mul, sub_mul, mul_neg,
          mul_assoc]
        abel
      by_cases h2 : j.1 = 2 ∧ l.1 = 16
      · have hs := hmid_eq (fun k ↦ tri2_1In2 R k * tri2_1Out R k)
          (fun i hi ↦ by rw [hmul_mid.2.2.1 ⟨h2.1, hi⟩, hmul_mid.2.2.2 ⟨hi, h2.2⟩])
          (fun i hi ↦ by
            have : i.1 ≤ j.1 ∨ l.1 ≤ i.1 := by omega
            rcases this with h | h
            · rw [hzero_le h, zero_mul]
            · rw [hzero_le h, mul_zero])
        have hd : dP1 (withPin := withPin) R (tri2_1Del R j l) =
            -(dP1 R (ar2 R) * yQ R) + dP1 R (tri2_1Corr2 R) := by
          unfold tri2_1Del; simp only [h2.1, h2.2, Nat.reduceEqDiff, and_self, ↓reduceIte,
            false_and, map_add, map_neg]
          rw [dP1_mul_right_closed R (HasSpec.ofLabel R .rel2 rfl) (c0_yQ R).closed]
        rw [hs, hd, dP1_ar2, dP1_tri2_1Corr2]
        simp only [h2.1, Nat.reduceEqDiff, ↓reduceIte, or_true, Int.negOnePow_zero, Units.val_one,
          one_zsmul, tri2_1In2, tri2_1Out, dot3, dot4, zero_mul, add_mul, sub_mul,
          mul_sub, mul_neg, mul_assoc]
        abel
      by_cases h3 : j.1 = 0 ∧ l.1 = 16
      · let g (k : ℕ) := if k = 1 then yR (withPin := withPin) R * (-(ar2 R * xQ R))
          else if k = 2 then (-(xR R)) * (-(ar2 R * yQ R) + tri2_1Corr2 R)
          else if 3 ≤ k ∧ k ≤ 15 then tri2_1In0 R k * tri2_1Out R k
          else 0
        have hs : ∑ i : Fin 17, tri2_1Del (withPin := withPin) R j i * tri2_1Del R i l =
            yR R * (-(ar2 R * xQ R)) + (-(xR R)) * (-(ar2 R * yQ R) + tri2_1Corr2 R) +
            (tri2_1In0 R 3 * tri2_1Out R 3 + tri2_1In0 R 4 * tri2_1Out R 4 +
             tri2_1In0 R 5 * tri2_1Out R 5 + tri2_1In0 R 6 * tri2_1Out R 6 +
             tri2_1In0 R 7 * tri2_1Out R 7 + tri2_1In0 R 8 * tri2_1Out R 8 +
             tri2_1In0 R 9 * tri2_1Out R 9 + tri2_1In0 R 10 * tri2_1Out R 10 +
             tri2_1In0 R 11 * tri2_1Out R 11 + tri2_1In0 R 12 * tri2_1Out R 12 +
             tri2_1In0 R 13 * tri2_1Out R 13 + tri2_1In0 R 14 * tri2_1Out R 14 +
             tri2_1In0 R 15 * tri2_1Out R 15) := by
          have := Finset.sum_congr (s₁ := Finset.univ)
            (f := fun i : Fin 17 ↦ tri2_1Del (withPin := withPin) R j i * tri2_1Del R i l)
            (g := fun i : Fin 17 ↦ g i.1) rfl fun i _ ↦ by
              by_cases hi0 : i.1 = 0
              · rw [hzero_le (by omega : i.1 ≤ j.1), zero_mul]; simp [g, hi0]
              by_cases hi1 : i.1 = 1
              · rw [hmul_eval.1 ⟨h3.1, hi1⟩, hmul_eval.2.2.1 ⟨hi1, h3.2⟩]; simp [g, hi1]
              by_cases hi2 : i.1 = 2
              · rw [hmul_eval.2.1 ⟨h3.1, hi2⟩, hmul_eval.2.2.2 ⟨hi2, h3.2⟩]; simp [g, hi2]
              by_cases hi16 : i.1 = 16
              · rw [hzero_le (by omega : l.1 ≤ i.1), mul_zero]; simp [g, hi16]
              have := i.2; have him : 3 ≤ i.1 ∧ i.1 ≤ 15 := by omega
              rw [hmul_mid.1 ⟨h3.1, him⟩, hmul_mid.2.2.2 ⟨him, h3.2⟩]
              simp [g, hi1, hi2, him]
          have hsplit : ∑ i : Fin 17, g i.1 = g 1 + g 2 + ∑ i : Fin 17,
              (if i = 1 ∨ i = 2 then 0 else g i.1) := by
            have := Finset.sum_congr (s₁ := Finset.univ)
              (f := fun i : Fin 17 ↦ g i.1)
              (g := fun i : Fin 17 ↦ (if i = 1 then g 1 else 0) + (if i = 2 then g 2 else 0) +
                (if i = 1 ∨ i = 2 then 0 else g i.1)) rfl fun i _ ↦ by
                  by_cases h1 : i = 1
                  · subst h1; simp
                  by_cases h2 : i = 2
                  · subst h2; simp
                  · simp [h1, h2]
            rw [this, Finset.sum_add_distrib, Finset.sum_add_distrib]
            simp
          rw [this, hsplit]
          have hm := sum_fin17_mid R withPin (fun k ↦ if k = 1 ∨ k = 2 then 0 else g k)
            (by simp [g]) (by simp) (by simp) (by simp [g])
          have hfeq : ∑ i : Fin 17, (if i = 1 ∨ i = 2 then 0 else g i.1) =
              ∑ i : Fin 17, (if i.1 = 1 ∨ i.1 = 2 then 0 else g i.1) :=
            Finset.sum_congr rfl fun i _ ↦ by simp [Fin.ext_iff]
          rw [hfeq, hm]
          dsimp only [g]
          simp only [Nat.reduceEqDiff, or_self, ↓reduceIte, Nat.reduceLeDiff, and_self]
        have hd : dP1 (withPin := withPin) R (tri2_1Del R j l) = -dP1 R (pA R .rel2S rfl) := by
          unfold tri2_1Del; simp [h3.1, h3.2]
        rw [hs, hd, dP1_ar2S]
        simp only [h3.1, ↓reduceIte, Int.negOnePow_one, Units.val_neg, Units.val_one, neg_one_zsmul,
          neg_neg]
        dsimp only [tri2_1In0, tri2_1Out, tri2_1Corr2, tele3, tele4]
        simp only [neg_mul, mul_neg, mul_add, mul_sub, mul_assoc]
        abel
      by_cases h4 : j.1 = 0 ∧ 3 ≤ l.1 ∧ l.1 ≤ 15
      · have hs : ∑ i : Fin 17, tri2_1Del (withPin := withPin) R j i * tri2_1Del R i l =
            yR R * tri2_1In1 R l.1 + (-(xR R)) * tri2_1In2 R l.1 := by
          let g (k : Fin 17) :=
            (if k = 1 then yR (withPin := withPin) R * tri2_1In1 R l.1 else 0) +
            (if k = 2 then (-(xR R)) * tri2_1In2 R l.1 else 0)
          have := Finset.sum_congr (s₁ := Finset.univ)
            (f := fun i : Fin 17 ↦ tri2_1Del (withPin := withPin) R j i * tri2_1Del R i l)
            (g := g) rfl fun i _ ↦ by
              by_cases hi1 : i = 1
              · subst hi1; rw [hmul_eval.1 ⟨h4.1, rfl⟩, hmul_mid.2.1 ⟨rfl, h4.2⟩]; simp [g]
              by_cases hi2 : i = 2
              · subst hi2; rw [hmul_eval.2.1 ⟨h4.1, rfl⟩, hmul_mid.2.2.1 ⟨rfl, h4.2⟩]; simp [g]
              simp only [g, hi1, hi2, ↓reduceIte, add_zero]
              by_cases hi0 : i.1 = 0
              · rw [hzero_le (by omega : i.1 ≤ j.1), zero_mul]
              · have : i.1 ≠ 1 ∧ i.1 ≠ 2 := ⟨fun h ↦ hi1 (Fin.ext h), fun h ↦ hi2 (Fin.ext h)⟩
                rw [tri2_1Del_eq_zero_of_ne R hi0 this.1 this.2 (by omega), mul_zero]
          rw [this]; dsimp only [g]; rw [Finset.sum_add_distrib]; simp
        have hd : dP1 (withPin := withPin) R (tri2_1Del R j l) =
            yR R * tri2_1In1 R l.1 - xR R * tri2_1In2 R l.1 := by
          have hl' : l.1 ≠ 1 ∧ l.1 ≠ 2 ∧ l.1 ≠ 16 := by omega
          unfold tri2_1Del
          simp [h4.1, h4.2, hl'.1, hl'.2.1, hl'.2.2, dP1_tri2_1In0 R l.1 h4.2]
        rw [hs, hd]; simp [h4.1]; abel
      · have hzero_small {a b : Fin 17} (ha : a.1 = 1 ∨ a.1 = 2) (hb : b.1 ≤ 2) :
            tri2_1Del (withPin := withPin) R a b = 0 := by
          unfold tri2_1Del; split_ifs <;> first | rfl | omega
        have hzero : ∑ i : Fin 17, tri2_1Del (withPin := withPin) R j i * tri2_1Del R i l = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by
            by_cases hi16 : i.1 = 16
            · have := l.2; rw [hzero_le (by omega : l.1 ≤ i.1), mul_zero]
            by_cases hj3 : j.1 ≥ 3
            · rw [tri2_1Del_eq_zero_of_ne R (by omega) (by omega) (by omega) hi16, zero_mul]
            by_cases hi0 : i.1 = 0
            · rw [hzero_le (by omega : i.1 ≤ j.1), zero_mul]
            by_cases hi3 : i.1 ≥ 3
            · by_cases hl16 : l.1 = 16
              · omega
              · rw [tri2_1Del_eq_zero_of_ne R hi0 (by omega) (by omega) hl16, mul_zero]
            · by_cases hji : j.1 = 0
              · have := l.2; rw [hzero_small (a := i) (b := l) (by omega) (by omega), mul_zero]
              · rw [hzero_small (a := j) (b := i) (by omega) (by omega), zero_mul]
        rw [hzero]
        have hd0 : dP1 (withPin := withPin) R (tri2_1Del R j l) = 0 := by
          unfold tri2_1Del
          split_ifs
          · exact (c0_yR R).closed
          · exact (c0_xR R).neg.closed
          · exact (c0_tri2_1In1 R l.1).closed
          · exact (c0_tri2_1In2 R l.1).closed
          · exact (c0_tri2_1Out R j.1).closed
          · exact map_zero _
        rw [hd0, smul_zero, add_zero])

def uInfF {withPin : Bool} : pathAlgebra R (P1V withPin) :=
  (ac R 3 + av R 2) * at_ R * aq0 R 2 * yQ R - ac R 3 * at_ R * aV R 3 * yQ R

def uInfH {withPin : Bool} : pathAlgebra R (P1V withPin) :=
  (acR R 4 + avR R 3) * at_ R * aq0 R 2 * yQ R - acR R 4 * at_ R * aV R 3 * yQ R

lemma c0_uInfF {withPin : Bool} : Closed0 (withPin := withPin) R 3 7 (uInfF R) :=
  (((((c0_ac R 3).add (c0_av R 2)).mul (c0_t R)).mul (c0_aq0 R 2)).mul (c0_yQ R)).sub
    ((((c0_ac R 3).mul (c0_t R)).mul (c0_aV R 3)).mul (c0_yQ R))

lemma hs_uInfH {withPin : Bool} : HasSpec (withPin := withPin) R 2 7 (-1) (uInfH R) :=
  ((((((HasSpec.ofLabel R (.cR 4) rfl).add (HasSpec.ofLabel R (.abvR 2 3) rfl)).mul (c0_t R).spec).mul
    (c0_aq0 R 2).spec).mul (c0_yQ R).spec)).sub
    (((((HasSpec.ofLabel R (.cR 4) rfl).mul (c0_t R).spec).mul (c0_aV R 3).spec).mul (c0_yQ R).spec))

lemma dP1_uInfH {withPin : Bool} : dP1 (withPin := withPin) R (uInfH R) = xR R * uInfF R := by
  unfold uInfH uInfF
  have htq : Closed0 (withPin := withPin) R 4 7 (at_ R * aq0 R 2 * yQ R) :=
    ((c0_t R).mul (c0_aq0 R 2)).mul (c0_yQ R)
  have htv : Closed0 (withPin := withPin) R 4 7 (at_ R * aV R 3 * yQ R) :=
    ((c0_t R).mul (c0_aV R 3)).mul (c0_yQ R)
  have hcv : HasSpec (withPin := withPin) R 2 4 (-1) (acR R 4 + avR R 3) :=
    (HasSpec.ofLabel R (.cR 4) rfl).add (HasSpec.ofLabel R (.abvR 2 3) rfl)
  simp only [mul_assoc, map_sub]
  rw [show at_ R * (aq0 R 2 * yQ R) = at_ R * aq0 R 2 * yQ R by rw [mul_assoc],
      show at_ R * (aV R 3 * yQ R) = at_ R * aV R 3 * yQ R by rw [mul_assoc],
      dP1_mul_right_closed R hcv htq.closed,
      dP1_mul_right_closed R (HasSpec.ofLabel R (.cR 4) rfl) htv.closed,
      map_add, dP1_pA, dP1_pA]
  simp only [p1LabelBoundary, mul_sub, mul_add, add_mul, mul_assoc]

/-- Test 9 (`𝒰`): `(tb, q₀t(c + ν) - Vtc)^t : R|_∞ → H ⊕ Q|_∞` is invertible. -/
def p1TestUInf : P1Test R withPin :=
  mkInfTest R (uInfF R) (uInfH R) (c0_uInfF R) (hs_uInfH R) (dP1_uInfH R)

/-- Test 10 (`𝒱`): `(tb, q₀t(c + ν) - Vtc + q₁tc)^t : R|_∞ → H ⊕ Q|_∞` is invertible. -/
def p1TestVInf : P1Test R withPin :=
  let f := uInfF (withPin := withPin) R + ac R 3 * at_ R * aq1 R 2 * yQ R
  let h := uInfH (withPin := withPin) R + acR R 4 * at_ R * aq1 R 2 * yQ R
  let htq1 : Closed0 (withPin := withPin) R 4 7 (at_ R * aq1 R 2 * yQ R) :=
    ((c0_t R).mul (c0_aq1 R 2)).mul (c0_yQ R)
  mkInfTest R f h
    ((c0_uInfF R).add ((((c0_ac R 3).mul (c0_t R)).mul (c0_aq1 R 2)).mul (c0_yQ R)))
    ((hs_uInfH R).add ((((HasSpec.ofLabel R (.cR 4) rfl).mul (c0_t R).spec).mul
      (c0_aq1 R 2).spec).mul (c0_yQ R).spec))
    (by
      dsimp only [f, h]
      rw [map_add, dP1_uInfH,
        show acR R 4 * at_ R * aq1 R 2 * yQ R = acR R 4 * (at_ R * aq1 R 2 * yQ R) by simp [mul_assoc],
        dP1_mul_right_closed R (HasSpec.ofLabel R (.cR 4) rfl) htq1.closed, dP1_pA]
      simp [p1LabelBoundary, mul_add, mul_assoc])

/-- Test 11 (`𝒱`): `f^*p₀ - bι : (f^*P)|_0 → E` is invertible. -/
def p1TestVZero : P1Test R withPin :=
  let g := pa0 (withPin := withPin) R - aiota1 R * ab R 0
  let h := spa0 (withPin := withPin) R - (aiota00 R * abR R 0 - aiotaRY R * ab R 0)
  mkCone3 R 0 1 4 (yP R) g h (c0_yP R)
    ((c0_pa0 R).sub ((c0_iota1 R).mul (c0_ab R 0)))
    ((hs_spa0 R).sub (((c0_iota00 R).spec.mul (HasSpec.ofLabel R (.abvR 1 0) rfl)).sub
      ((HasSpec.ofLabel R .iotaRY rfl).mul (c0_ab R 0).spec)))
    (by
      dsimp only [g, h]
      rw [map_sub, map_sub, dP1_spa0,
        dP1_mul_deg0 R (c0_iota00 R).spec (c0_iota00 R).closed,
        dP1_mul_right_closed R (HasSpec.ofLabel R .iotaRY rfl) (c0_ab R 0).closed,
        dP1_pA, dP1_pA]
      simp only [p1LabelBoundary, mul_sub, sub_mul, mul_assoc]; abel)

/-- The 10 Drinfeld tests defining `𝒰` (and `𝒰₀`). -/
def p1TestsU : Fin 10 → P1Test R withPin
  | 0 => p1TestTInv R withPin
  | 1 => p1TestP0Zero R withPin
  | 2 => p1TestP1Inf R withPin
  | 3 => p1TestQ1Zero R withPin
  | 4 => p1TestQ0Inf R withPin
  | 5 => p1TestTri1_0 R withPin
  | 6 => p1TestTri1_1 R withPin
  | 7 => p1TestTri2_0 R withPin
  | 8 => p1TestTri2_1 R withPin
  | 9 => p1TestUInf R withPin

/-- The 12 Drinfeld tests defining `𝒱` (and `𝒱₀`): the 10 `𝒰` tests plus `vInf` and `vZero`. -/
def p1TestsV : Fin 10 ⊕ Fin 2 → P1Test R withPin
  | .inl k => p1TestsU R withPin k
  | .inr 0 => p1TestVInf R withPin
  | .inr 1 => p1TestVZero R withPin

end Tests

/-! ## Section 3: Localized DG algebras, comparison maps, and `CompactLocalization` -/

section Localizations

variable (R : Type) [CommRing R] (withPin : Bool)

/-- The Drinfeld DG localization for `𝒰` (`withPin = true`) or `𝒰₀` (`withPin = false`). -/
def p1LocU : DifferentialGradedAlgebra.{0, 0} R :=
  @drinAlg R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) (Fin 10) (p1TestsU R withPin)

/-- The Drinfeld DG localization for `𝒱` (`withPin = true`) or `𝒱₀` (`withPin = false`). -/
def p1LocV : DifferentialGradedAlgebra.{0, 0} R :=
  @drinAlg R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) (Fin 10 ⊕ Fin 2) (p1TestsV R withPin)

/-- The localization DG algebra homomorphism `A → 𝒰` (or `A₀ → 𝒰₀`). -/
def p1LocUHom : (p1Alg R withPin).Hom (p1LocU R withPin) :=
  @drinHom R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) (Fin 10) (p1TestsU R withPin)

/-- The localization DG algebra homomorphism `A → 𝒱` (or `A₀ → 𝒱₀`). -/
def p1LocVHom : (p1Alg R withPin).Hom (p1LocV R withPin) :=
  @drinHom R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) (Fin 10 ⊕ Fin 2) (p1TestsV R withPin)

theorem p1LocUHom_compactLocalization : CompactLocalization (p1LocUHom R withPin) :=
  @drinHom_compactLocalization R _ 8 (p1DiagQuiver withPin)
    (fun i j ↦ inferInstanceAs (Finite (P1DiagHom withPin i j)))
    (p1Data R withPin) (Fin 10) (p1TestsU R withPin)

theorem p1LocUHom_compactLocalization_opp :
    CompactLocalization (DifferentialGradedAlgebra.oppHom (p1LocUHom R withPin)) :=
  @drinHom_compactLocalization_opp R _ 8 (p1DiagQuiver withPin)
    (fun i j ↦ inferInstanceAs (Finite (P1DiagHom withPin i j)))
    (p1Data R withPin) (Fin 10) (p1TestsU R withPin)

theorem p1LocVHom_compactLocalization : CompactLocalization (p1LocVHom R withPin) :=
  @drinHom_compactLocalization R _ 8 (p1DiagQuiver withPin)
    (fun i j ↦ inferInstanceAs (Finite (P1DiagHom withPin i j)))
    (p1Data R withPin) (Fin 10 ⊕ Fin 2) (p1TestsV R withPin)

theorem p1LocVHom_compactLocalization_opp :
    CompactLocalization (DifferentialGradedAlgebra.oppHom (p1LocVHom R withPin)) :=
  @drinHom_compactLocalization_opp R _ 8 (p1DiagQuiver withPin)
    (fun i j ↦ inferInstanceAs (Finite (P1DiagHom withPin i j)))
    (p1Data R withPin) (Fin 10 ⊕ Fin 2) (p1TestsV R withPin)

/-- Canonical factorization `p1LocU → p1LocV` (since `p1TestsV (.inl k) = p1TestsU k` definitionally). -/
def p1LocUVHom : (p1LocU R withPin).Hom (p1LocV R withPin) :=
  let sol : @DrinSolution R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) (Fin 10)
      (p1TestsU R withPin) (p1LocV R withPin) (p1LocVHom R withPin) :=
    @DrinSolution.mk R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) (Fin 10)
      (p1TestsU R withPin) (p1LocV R withPin) (p1LocVHom R withPin)
      (fun k a b ↦
        @drinGen R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) (Fin 10 ⊕ Fin 2)
          (p1TestsV R withPin) (.inl k) a b)
      (fun k a b ↦
        @drinGen_mem R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) (Fin 10 ⊕ Fin 2)
          (p1TestsV R withPin) (.inl k) a b)
      (fun k a b ↦ by
        change @drinInclAlg R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) (Fin 10 ⊕ Fin 2)
          (p1TestsV R withPin) (@vertexIdempotent R (Fin 8) _ (p1DiagQuiver withPin) _) * _ = _
        rw [@drinInclAlg_vertexIdempotent R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) (Fin 10 ⊕ Fin 2)]
        exact @drinGen_l R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) (Fin 10 ⊕ Fin 2)
          (p1TestsV R withPin) (.inl k) a b)
      (fun k a b ↦ by
        change _ * @drinInclAlg R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) (Fin 10 ⊕ Fin 2)
          (p1TestsV R withPin) (@vertexIdempotent R (Fin 8) _ (p1DiagQuiver withPin) _) = _
        rw [@drinInclAlg_vertexIdempotent R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) (Fin 10 ⊕ Fin 2)]
        exact @drinGen_r R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) (Fin 10 ⊕ Fin 2)
          (p1TestsV R withPin) (.inl k) a b)
      (fun k a b ↦ by
        have hv := @drinInclAlg_vertexIdempotent R _ 8 (p1DiagQuiver withPin) (p1QD R withPin)
          (Fin 10 ⊕ Fin 2) (p1TestsV R withPin) (dtV (p1TestsU R withPin k) a)
        exact (@drin_d_gen R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) (Fin 10 ⊕ Fin 2)
          (p1TestsV R withPin) (.inl k) a b).trans (by
        dsimp only [drinGenBoundary, drinDelta, p1TestsV]
        exact congrArg₂ (fun x y ↦ x - y)
          (congrArg₂ (fun x y ↦ x - y)
            (by by_cases hab : a = b
                · exact (ite_eq_left (c := a = b) hab).trans
                    ((congrArg _ hv.symm).trans (ite_eq_left (c := a = b) hab).symm)
                · exact (ite_eq_right (c := a = b) hab).trans
                    (ite_eq_right (c := a = b) hab).symm)
            rfl)
          rfl))
  @DrinSolution.dgHom R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) (Fin 10)
    (p1TestsU R withPin) (p1LocV R withPin) (p1LocVHom R withPin) sol

end Localizations

end IntegralARC.ProjectiveLine
