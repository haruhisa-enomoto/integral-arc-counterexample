/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.PredTri1

/-! # Factorization map `j : R̃(-1) → R` for the predecessor `ν̃` comparison

Constructs the generic twisted row-contraction lemma `drinRow_contract_twist` for any
`TwistCol.Data (vAlg R) ι` and any Drinfeld test `p1TestsV R true k` (explicit formula
`y i b := ∑ a, x i a * drinGen k a b`), then applies it to:
1. `p1TestTri2_0` (`k = .inl 7`) on `R̃₀` (`R0Idx`, 12 generators) to obtain
   `predJ1 : R0Idx → Fin 12 → (vAlg R).A`, giving the chain map `j₁ : R̃₀ → R₁` and its
   homotopies `j₁ * (a, b, c) ≈ (X ã, Y b̃, X c̃)`.
2. `p1TestTri2_1` (`k = .inl 8`) on `R̃(-1)₀` (`PredRm1Idx`, 37 generators) to obtain
   `predJ0 : PredRm1Idx → Fin 17 → (vAlg R).A`, giving `j₀ : R̃(-1)₀ → R₀`, `jY, jX : R̃(-1)₀ → R₁`,
   and all compatible `(aR, bR, cR)` homotopies.
3. Also constructs the compatibility homotopies on `P` relating `h̃(-1) ∘ j` to `h` and
   `X ∘ ι̃(-1) ∘ j` to `ι` using `predJ1` and `predJ0`.
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift IntegralARC.Lift.FiniteDirectedDGA
  IntegralARC.Kernel IntegralARC.Kernel.TwistCol
open scoped BigOperators

abbrev p1VSize (R : Type) [CommRing R] (k : Fin 10 ⊕ Fin 2) : ℕ :=
  @DrinfeldTest.size R _ 8 (p1DiagQuiver true) (p1QD R true) (p1TestsV R true k)

abbrev p1VV (R : Type) [CommRing R] (k : Fin 10 ⊕ Fin 2) (a : Fin (p1VSize R k)) : Fin 8 :=
  @DrinfeldTest.v R _ 8 (p1DiagQuiver true) (p1QD R true) (p1TestsV R true k) a

abbrev p1VDeg (R : Type) [CommRing R] (k : Fin 10 ⊕ Fin 2) (a : Fin (p1VSize R k)) : ℤ :=
  @DrinfeldTest.deg R _ 8 (p1DiagQuiver true) (p1QD R true) (p1TestsV R true k) a

abbrev tri2_0Del (R : Type) [CommRing R] (a b : Fin 12) : pathAlgebra R (P1V true) :=
  @DrinfeldTest.δ R _ 8 (p1DiagQuiver true) (p1QD R true) (p1TestTri2_0 R true) a b

def p1VGen (R : Type) [CommRing R] (k : Fin 10 ⊕ Fin 2)
    (a b : Fin (p1VSize R k)) : (vAlg R).A :=
  @drinGen R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true) k a b

def p1VDrinDelta (R : Type) [CommRing R] (k : Fin 10 ⊕ Fin 2)
    (a b : Fin (p1VSize R k)) : (vAlg R).A :=
  @drinDelta R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true) k a b

/-! ## Section 1: Generic twisted row contraction for Drinfeld tests -/

section TwistedDrinRow

private lemma negOnePow_sq_zsmul {M : Type*} [AddCommGroup M] (m : ℤ) (x : M) :
    (m.negOnePow : ℤ) • ((m.negOnePow : ℤ) • x) = x := by
  rw [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_zsmul]

private lemma eV_eq_drin (R : Type) [CommRing R] (u : Fin 8) :
    eV R u = @vertexIdempotent R (Fin 8) _
      (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)) u :=
  @drinInclAlg_vertexIdempotent R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true) u

/-- Explicit row contraction of a cocycle `x : ι → Fin s → (vAlg R).A` against a `DrinfeldTest`
`p1TestsV R true k`, twisted on the left by any `T : Data (vAlg R) ι`. -/
def drinRowContract (R : Type) [CommRing R] {ι : Type}
    (k : Fin 10 ⊕ Fin 2)
    (x : ι → Fin (p1VSize R k) → (vAlg R).A)
    (i : ι) (b : Fin (p1VSize R k)) : (vAlg R).A :=
  ∑ a : Fin (p1VSize R k), x i a * p1VGen R k a b

theorem drinRowContract_spec {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]
    {T : Data (vAlg R) ι} {l : ι → Fin 8} {k : Fin 10 ⊕ Fin 2} {q : ℤ}
    {x : ι → Fin (p1VSize R k) → (vAlg R).A}
    (hx : ∀ i a, VSpec R (l i) (p1VV R k a) (q + p1VDeg R k a - T.deg i) (x i a))
    (i : ι) (b : Fin (p1VSize R k)) :
    VSpec R (l i) (p1VV R k b) (q - 1 + p1VDeg R k b - T.deg i)
      (drinRowContract R k x i b) := by
  let P := p1TestsV R true
  let h : Fin (p1VSize R k) → Fin (p1VSize R k) → (vAlg R).A := p1VGen R k
  refine ⟨?_, ?_, ?_⟩
  · change eV R (l i) * ∑ a, x i a * h a b = _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [← mul_assoc, (hx i a).left]
  · change (∑ a, x i a * h a b) * eV R (p1VV R k b) = _
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [mul_assoc, eV_eq_drin]
    exact congrArg (x i a * ·)
      (@drinGen_r R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) P k a b)
  · refine Submodule.sum_mem _ fun a _ ↦ ?_
    have hm := SetLike.mul_mem_graded (hx i a).mem
      (@drinGen_mem R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) P k a b)
    have hd : q + p1VDeg R k a - T.deg i + (p1VDeg R k b - p1VDeg R k a - 1) =
        q - 1 + p1VDeg R k b - T.deg i := by ring
    exact hd ▸ hm

theorem drinRowContract_eq {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]
    {T : Data (vAlg R) ι} {l : ι → Fin 8} {k : Fin 10 ⊕ Fin 2} {q : ℤ}
    {x : ι → Fin (p1VSize R k) → (vAlg R).A}
    (hx : ∀ i a, VSpec R (l i) (p1VV R k a) (q + p1VDeg R k a - T.deg i) (x i a))
    (hdx : ∀ i c,
      (∑ j : ι, T.δ i j * x j c) + ((T.deg i).negOnePow : ℤ) • (vAlg R).d (x i c) =
        (q.negOnePow : ℤ) • ∑ a, x i a * p1VDrinDelta R k a c)
    (i : ι) (b : Fin (p1VSize R k)) :
    x i b = (∑ c, drinRowContract R k x i c * p1VDrinDelta R k c b) +
      (q.negOnePow : ℤ) • ((∑ j : ι, T.δ i j * drinRowContract R k x j b) +
        ((T.deg i).negOnePow : ℤ) • (vAlg R).d (drinRowContract R k x i b)) := by
  let A := vAlg R
  let P := p1TestsV R true
  let h : Fin (p1VSize R k) → Fin (p1VSize R k) → (vAlg R).A := p1VGen R k
  let δ : Fin (p1VSize R k) → Fin (p1VSize R k) → (vAlg R).A := p1VDrinDelta R k
  have hdh : ∀ a, ((p1VDeg R k a).negOnePow : ℤ) • A.d (h a b) =
      (if a = b then eV R (p1VV R k a) else 0) - ∑ c, δ a c * h c b - ∑ c, h a c * δ c b := fun a ↦ by
    have hg : A.d (h a b) =
        @drinGenBoundary R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) P k a b :=
      @drin_d_gen R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) P k a b
    rw [hg]
    change @dSign R _ 8 (p1DiagQuiver true) (p1QD R true) (P k) a •
      ((if a = b then @dSign R _ 8 (p1DiagQuiver true) (p1QD R true) (P k) a • _ else 0) -
      @dSign R _ 8 (p1DiagQuiver true) (p1QD R true) (P k) a • ∑ c, δ a c * h c b -
      @dSign R _ 8 (p1DiagQuiver true) (p1QD R true) (P k) a • ∑ c, h a c * δ c b) = _
    rw [smul_sub, smul_sub, negOnePow_sq_zsmul, negOnePow_sq_zsmul]
    congr 2
    split_ifs with hab
    · rw [← eV_eq_drin R (p1VV R k a)]
      exact negOnePow_sq_zsmul (p1VDeg R k a) (eV R (p1VV R k a))
    · exact smul_zero _
  have hsgn : ∀ a, ((T.deg i).negOnePow : ℤ) * ((q + p1VDeg R k a - T.deg i).negOnePow : ℤ) =
      (q.negOnePow : ℤ) * ((p1VDeg R k a).negOnePow : ℤ) := fun a ↦ by
    rw [← Units.val_mul, ← Units.val_mul, ← Int.negOnePow_add, ← Int.negOnePow_add]
    congr 2; ring
  have hdy : ((T.deg i).negOnePow : ℤ) • A.d (drinRowContract R k x i b) =
      ∑ a, ((((T.deg i).negOnePow : ℤ) • A.d (x i a)) * h a b +
        (q.negOnePow : ℤ) • (x i a * (((p1VDeg R k a).negOnePow : ℤ) • A.d (h a b)))) := by
    unfold drinRowContract; rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [DGA.leibniz_left A (hx i a).mem (h a b), smul_add, ← smul_mul_assoc, smul_smul, hsgn a,
      mul_smul, ← mul_smul_comm]
  have hδsum : ∑ j : ι, T.δ i j * drinRowContract R k x j b =
      ∑ a, (∑ j : ι, T.δ i j * x j a) * h a b := by
    unfold drinRowContract
    simp only [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul ..).symm
  have htot : (q.negOnePow : ℤ) • ((∑ j : ι, T.δ i j * drinRowContract R k x j b) +
      ((T.deg i).negOnePow : ℤ) • A.d (drinRowContract R k x i b)) =
      (∑ c, ∑ a, x i a * δ a c * h c b) + x i b -
      (∑ a, ∑ c, x i a * δ a c * h c b) - (∑ a, ∑ c, x i a * h a c * δ c b) := by
    rw [hδsum, hdy, ← Finset.sum_add_distrib, Finset.smul_sum]
    have hterm : ∀ a, (q.negOnePow : ℤ) • ((∑ j : ι, T.δ i j * x j a) * h a b +
        ((((T.deg i).negOnePow : ℤ) • A.d (x i a)) * h a b +
          (q.negOnePow : ℤ) • (x i a * (((p1VDeg R k a).negOnePow : ℤ) • A.d (h a b))))) =
        (∑ c, x i c * δ c a * h a b) + (if a = b then x i a else 0) -
        (∑ c, x i a * δ a c * h c b) - (∑ c, x i a * h a c * δ c b) := fun a ↦ by
      rw [← add_assoc, ← add_mul, hdx i a, smul_add, smul_mul_assoc, negOnePow_sq_zsmul,
        negOnePow_sq_zsmul, Finset.sum_mul, hdh a, mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum]
      have hite : x i a * (if a = b then eV R (p1VV R k a) else 0) = if a = b then x i a else 0 := by
        split_ifs <;> first | exact (hx i a).right | exact mul_zero _
      rw [hite]; simp_rw [← mul_assoc]
      exact (fun {G : Type} [AddCommGroup G] (u v w z : G) ↦ (by abel : u + (v - w - z) = (u + v) - w - z)) _ _ _ _
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  rw [htot]
  have hc1 : ∑ c, ∑ a, x i a * δ a c * h c b = ∑ a, ∑ c, x i a * δ a c * h c b := Finset.sum_comm
  have hc2 : ∑ c, drinRowContract R k x i c * δ c b = ∑ a, ∑ c, x i a * h a c * δ c b := by
    unfold drinRowContract; simp_rw [Finset.sum_mul]; exact Finset.sum_comm
  rw [hc1, hc2]
  exact (fun {G : Type} [AddCommGroup G] (u v w : G) ↦ (by abel : v = w + (u + v - u - w))) _ _ _

theorem drinRowContract_zero_if {R : Type} [CommRing R] {ι : Type}
    (k : Fin 10 ⊕ Fin 2)
    (x : ι → Fin (p1VSize R k) → (vAlg R).A)
    (i : ι) (b : Fin (p1VSize R k)) (h : ∀ a, x i a = 0) :
    drinRowContract R k x i b = 0 :=
  Finset.sum_eq_zero fun a _ ↦ by rw [h a, zero_mul]

/-- The `drinDelta` entry of `p1TestsV R true (.inl k)` equals `p1V R ((p1TestsU R true k).δ a b)`. -/
lemma drinDelta_eq_p1V {R : Type} [CommRing R] (k : Fin 10)
    (a b : Fin (p1VSize R (.inl k))) :
    @drinDelta R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)
      (.inl k) a b = p1V R (@DrinfeldTest.δ R _ 8 (p1DiagQuiver true) (p1QD R true) (p1TestsU R true k) a b) := rfl

end TwistedDrinRow

/-! ## Section 2: Vertex slices `R0Idx`, `R1Idx`, and `PredRm1Idx` (`R̃(-1)₀`) -/

section PredRm1

variable (R : Type) [CommRing R] (D : PredData R)

/-- Index type of `R̃₀` (12 generators of `p1PredData R D` at vertex `2`). -/
abbrev R0Idx := { i : PredIdx // i.vert = 2 }

/-- Index type of `R̃₁` (13 generators of `p1PredData R D` at vertex `3`). -/
abbrev R1Idx := { i : PredIdx // i.vert = 3 }

/-- The 12-generator `TwistCol.Data` for `R̃₀`. -/
def predR0Data : Data (vAlg R) R0Idx :=
  subBy (p1PredData R D) (fun i ↦ i.vert = 2)
    (fun j i hi hj ↦ p1PredDelta_vert R D j i (fun h ↦ hj (h.trans hi)))

/-- The 13-generator `TwistCol.Data` for `R̃₁`. -/
def predR1Data : Data (vAlg R) R1Idx :=
  subBy (p1PredData R D) (fun i ↦ i.vert = 3)
    (fun j i hi hj ↦ p1PredDelta_vert R D j i (fun h ↦ hj (h.trans hi)))

/-- Index type of `R̃(-1)₀ = fib(R̃₀² --(ỹR, -x̃R)--> R̃₁)` (37 generators). -/
inductive PredRm1Idx : Type
  | r0x (i : R0Idx)
  | r0y (i : R0Idx)
  | r0r (j : R1Idx)
  deriving DecidableEq

namespace PredRm1Idx

def equiv : PredRm1Idx ≃ R0Idx ⊕ R0Idx ⊕ R1Idx where
  toFun
    | .r0x i => .inl i
    | .r0y i => .inr (.inl i)
    | .r0r j => .inr (.inr j)
  invFun
    | .inl i => .r0x i
    | .inr (.inl i) => .r0y i
    | .inr (.inr j) => .r0r j
  left_inv := fun | .r0x _ | .r0y _ | .r0r _ => rfl
  right_inv := fun | .inl _ | .inr (.inl _) | .inr (.inr _) => rfl

instance : Fintype PredRm1Idx := Fintype.ofEquiv _ equiv.symm

@[reducible] def base : PredRm1Idx → Fin 8
  | .r0x i | .r0y i => i.1.base
  | .r0r j => j.1.base

@[reducible] def deg : PredRm1Idx → ℤ
  | .r0x i | .r0y i => i.1.deg
  | .r0r j => j.1.deg - 1

end PredRm1Idx

/-- Internal differential of `R̃(-1)₀`. -/
def predRm1Delta : PredRm1Idx → PredRm1Idx → (vAlg R).A
  | .r0x i, .r0x l => p1PredDelta R D i.1 l.1
  | .r0y i, .r0y l => p1PredDelta R D i.1 l.1
  | .r0x i, .r0r j => pVal R (predYR R D) i.1 j.1
  | .r0y i, .r0r j => -pVal R (predXR R D) i.1 j.1
  | .r0r j, .r0r l => -p1PredDelta R D j.1 l.1
  | _, _ => 0

lemma sum_predRm1Idx {M : Type*} [AddCommMonoid M] (f : PredRm1Idx → M) :
    ∑ p : PredRm1Idx, f p =
      (∑ i : R0Idx, f (.r0x i)) + (∑ i : R0Idx, f (.r0y i)) + (∑ j : R1Idx, f (.r0r j)) := by
  rw [← PredRm1Idx.equiv.symm.sum_comp f, Fintype.sum_sum_type, Fintype.sum_sum_type, add_assoc]
  rfl

lemma predXR_chain (i : R0Idx) (l : R1Idx) :
    (∑ a : R0Idx, p1PredDelta R D i.1 a.1 * pVal R (predXR R D) a.1 l.1) +
      ((i.1.deg).negOnePow : ℤ) • (vAlg R).d (pVal R (predXR R D) i.1 l.1) -
      (∑ b : R1Idx, pVal R (predXR R D) i.1 b.1 * p1PredDelta R D b.1 l.1) = 0 := by
  have h := congrArg (fun M ↦ pVal R M i.1 l.1) (pD_predXR R D)
  change TwistEnd.val (p1PredData R D) (TwistEnd.dLin (p1PredData R D) (predXR R D)) i.1 l.1 = 0 at h
  rw [TwistEnd.val_dLin_homog (p1PredData R D) (predXR_mem R D) i.1 l.1,
    show ((0 : ℤ).negOnePow : ℤ) = 1 from rfl, one_zsmul] at h
  have h1 := (sum_subtype_of_zero (fun a : PredIdx ↦ a.vert = 2)
    (fun a ↦ p1PredDelta R D i.1 a * pVal R (predXR R D) a l.1) fun a ha ↦ by
      rw [p1PredDelta_vert R D i.1 a (i.2.symm ▸ Ne.symm ha), zero_mul]).symm
  have h2 := (sum_subtype_of_zero (fun b : PredIdx ↦ b.vert = 3)
    (fun b ↦ pVal R (predXR R D) i.1 b * p1PredDelta R D b l.1) fun b hb ↦ by
      rw [p1PredDelta_vert R D b l.1 (l.2.symm ▸ hb), mul_zero]).symm
  rw [h1, h2]; exact h

lemma predYR_chain (i : R0Idx) (l : R1Idx) :
    (∑ a : R0Idx, p1PredDelta R D i.1 a.1 * pVal R (predYR R D) a.1 l.1) +
      ((i.1.deg).negOnePow : ℤ) • (vAlg R).d (pVal R (predYR R D) i.1 l.1) -
      (∑ b : R1Idx, pVal R (predYR R D) i.1 b.1 * p1PredDelta R D b.1 l.1) = 0 := by
  have h := congrArg (fun M ↦ pVal R M i.1 l.1) (pD_predYR R D)
  change TwistEnd.val (p1PredData R D) (TwistEnd.dLin (p1PredData R D) (predYR R D)) i.1 l.1 = 0 at h
  rw [TwistEnd.val_dLin_homog (p1PredData R D) (predYR_mem R D) i.1 l.1,
    show ((0 : ℤ).negOnePow : ℤ) = 1 from rfl, one_zsmul] at h
  have h1 := (sum_subtype_of_zero (fun a : PredIdx ↦ a.vert = 2)
    (fun a ↦ p1PredDelta R D i.1 a * pVal R (predYR R D) a l.1) fun a ha ↦ by
      rw [p1PredDelta_vert R D i.1 a (i.2.symm ▸ Ne.symm ha), zero_mul]).symm
  have h2 := (sum_subtype_of_zero (fun b : PredIdx ↦ b.vert = 3)
    (fun b ↦ pVal R (predYR R D) i.1 b * p1PredDelta R D b l.1) fun b hb ↦ by
      rw [p1PredDelta_vert R D b l.1 (l.2.symm ▸ hb), mul_zero]).symm
  rw [h1, h2]; exact h

set_option maxHeartbeats 1600000 in
/-- The 37-generator `TwistCol.Data` for `R̃(-1)₀` over `vAlg R`. -/
def predRm1Data : Data (vAlg R) PredRm1Idx where
  deg := PredRm1Idx.deg
  f p := eV R p.base
  f_mem p := eV_mem R p.base
  f_idem p := eV_idem R p.base
  f_d p := eV_d R p.base
  δ := predRm1Delta R D
  δ_mem p q := by
    cases p <;> cases q <;> dsimp only [predRm1Delta, PredRm1Idx.deg]
    · exact (predR0Data R D).δ_mem _ _
    · exact Submodule.zero_mem _
    · rename_i i j; have := predYR_mem R D i.1 j.1
      convert this using 2; change j.1.deg - 1 - i.1.deg + 1 = 0 + j.1.deg - i.1.deg; omega
    · exact Submodule.zero_mem _
    · exact (predR0Data R D).δ_mem _ _
    · rename_i i j; have := Submodule.neg_mem _ (predXR_mem R D i.1 j.1)
      convert this using 2; change j.1.deg - 1 - i.1.deg + 1 = 0 + j.1.deg - i.1.deg; omega
    · exact Submodule.zero_mem _
    · exact Submodule.zero_mem _
    · rename_i j l; have := Submodule.neg_mem _ ((predR1Data R D).δ_mem j l)
      exact (show (predR1Data R D).deg l - (predR1Data R D).deg j + 1 = l.1.deg - 1 - (j.1.deg - 1) + 1 by
        change l.1.deg - j.1.deg + 1 = _; omega) ▸ this
  δ_left p q := by
    cases p <;> cases q <;> dsimp only [predRm1Delta, PredRm1Idx.base]
    · exact (predR0Data R D).δ_left _ _
    · exact mul_zero _
    · exact ((predYR R D).cut _ _).1
    · exact mul_zero _
    · exact (predR0Data R D).δ_left _ _
    · rw [mul_neg]; exact congrArg Neg.neg ((predXR R D).cut _ _).1
    · exact mul_zero _
    · exact mul_zero _
    · rw [mul_neg]; exact congrArg Neg.neg ((predR1Data R D).δ_left _ _)
  δ_right p q := by
    cases p <;> cases q <;> dsimp only [predRm1Delta, PredRm1Idx.base]
    · exact (predR0Data R D).δ_right _ _
    · exact zero_mul _
    · exact ((predYR R D).cut _ _).2
    · exact zero_mul _
    · exact (predR0Data R D).δ_right _ _
    · rw [neg_mul]; exact congrArg Neg.neg ((predXR R D).cut _ _).2
    · exact zero_mul _
    · exact zero_mul _
    · rw [neg_mul]; exact congrArg Neg.neg ((predR1Data R D).δ_right _ _)
  mc p q := by
    change ∑ r : PredRm1Idx, predRm1Delta R D p r * predRm1Delta R D r q +
      ((p.deg).negOnePow : ℤ) • (vAlg R).d (predRm1Delta R D p q) = 0
    rw [sum_predRm1Idx]
    cases p <;> cases q <;> dsimp only [predRm1Delta, PredRm1Idx.deg]
    · simp only [mul_zero, zero_mul, Finset.sum_const_zero, add_zero]; exact (predR0Data R D).mc _ _
    · simp [vd_zero]
    · rename_i i j
      simp only [mul_zero, zero_mul, Finset.sum_const_zero, add_zero, sub_zero, mul_neg, Finset.sum_neg_distrib,
        ← sub_eq_add_neg]
      have h := predYR_chain R D i j
      exact (fun {G : Type} [AddCommGroup G] {a b c : G} (h' : a + b - c = 0) ↦
        (by rw [sub_eq_zero] at h'; rw [← h']; abel : a - c + b = 0)) h
    · simp [vd_zero]
    · simp only [mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add]; exact (predR0Data R D).mc _ _
    · simp only [mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add, neg_mul, mul_neg,
        neg_neg, Finset.sum_neg_distrib, vd_neg, smul_neg]
      rename_i i j
      have h := predXR_chain R D i j
      exact (fun {G : Type} [AddCommGroup G] {a b c : G} (h' : a + b - c = 0) ↦
        (by rw [sub_eq_zero] at h'; rw [← h']; abel : -a + c + -b = 0)) h
    · simp [vd_zero]
    · simp [vd_zero]
    · rename_i j l
      have hsgn : ((j.1.deg - 1).negOnePow : ℤ) = -((j.1.deg).negOnePow : ℤ) := by
        rw [Int.negOnePow_sub, Int.negOnePow_one, Units.val_mul, Units.val_neg, Units.val_one]; ring
      simp only [zero_mul, Finset.sum_const_zero, zero_add, neg_mul, mul_neg, neg_neg, neg_zero, vd_neg,
        hsgn, neg_smul, smul_neg]
      exact (predR1Data R D).mc j l

/-! ### Explicit evaluation of `p1PredDelta`, `predXR`, `predYR` on `R0Idx` and `R1Idx` -/

lemma pVal_predXR_r0_r1 (i : R0Idx) (j : R1Idx) :
    pVal R (predXR R D) i.1 j.1 = match i.1, j.1 with
      | .r0a 0, .r1a 0 | .r0a 1, .r1a 1 => eV R 4
      | .r0b 0, .r1b 0 | .r0b 1, .r1b 1 => eV R 4
      | .r0c 0, .r1c 0 | .r0c 1, .r1c 1 | .r0c 2, .r1c 2 => eV R 4
      | .r0q 0, .r1qx | .r0q 1, .r1qy => eV R 6
      | .r0qr 0, .r1qr => eV R 7
      | _, _ => 0 := by
  unfold predXR
  simp only [pVal_add, Fin.sum_univ_two, Fin.sum_univ_three, val_pSingle,
    PredIdx.base, eV_idem, Fin.castSucc_zero, Fin.castSucc_one,
    show (2 : Fin 3).castSucc = (2 : Fin 4) from rfl]
  rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
  cases i with
  | r0a k | r0b k | r0qr k =>
    fin_cases k <;> simp only [reduceCtorEq, false_and, and_false, ↓reduceIte, add_zero, zero_add,
      true_and, Fin.isValue, Fin.reduceEq, PredIdx.r0a.injEq, PredIdx.r0b.injEq, PredIdx.r0qr.injEq,
      Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] <;>
    (cases j with
      | r1a m | r1b m => fin_cases m <;> (split_ifs <;> first | rfl | contradiction)
      | r1c m => fin_cases m <;> (split_ifs <;> first | rfl | contradiction)
      | _ => split_ifs <;> first | rfl | contradiction)
  | r0c k | r0q k =>
    fin_cases k <;> simp only [reduceCtorEq, false_and, and_false, ↓reduceIte, add_zero, zero_add,
      true_and, Fin.isValue, Fin.reduceEq, PredIdx.r0c.injEq, PredIdx.r0q.injEq,
      Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] <;>
    (cases j with
      | r1a m | r1b m => fin_cases m <;> (split_ifs <;> first | rfl | contradiction)
      | r1c m => fin_cases m <;> (split_ifs <;> first | rfl | contradiction)
      | _ => split_ifs <;> first | rfl | contradiction)
  | _ => simp [PredIdx.vert] at hi

lemma pVal_predYR_r0_r1 (i : R0Idx) (j : R1Idx) :
    pVal R (predYR R D) i.1 j.1 = match i.1, j.1 with
      | .r0a 0, .r1a 1 | .r0a 1, .r1a 2 => eV R 4
      | .r0b 0, .r1b 1 | .r0b 1, .r1b 2 => eV R 4
      | .r0c 0, .r1c 1 | .r0c 1, .r1c 2 | .r0c 2, .r1c 3 => eV R 4
      | .r0q 1, .r1qx | .r0q 2, .r1qy => eV R 6
      | .r0qr 1, .r1qr => eV R 7
      | _, _ => 0 := by
  unfold predYR
  simp only [pVal_add, Fin.sum_univ_two, Fin.sum_univ_three, val_pSingle,
    PredIdx.base, eV_idem, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show (2 : Fin 3).succ = (3 : Fin 4) from rfl]
  rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
  cases i with
  | r0a k | r0b k | r0qr k =>
    fin_cases k <;> simp only [reduceCtorEq, false_and, and_false, ↓reduceIte, add_zero, zero_add,
      true_and, Fin.isValue, Fin.reduceEq, PredIdx.r0a.injEq, PredIdx.r0b.injEq, PredIdx.r0qr.injEq,
      Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] <;>
    (cases j with
      | r1a m | r1b m => fin_cases m <;> (split_ifs <;> first | rfl | contradiction)
      | r1c m => fin_cases m <;> (split_ifs <;> first | rfl | contradiction)
      | _ => split_ifs <;> first | rfl | contradiction)
  | r0c k | r0q k =>
    fin_cases k <;> simp only [reduceCtorEq, false_and, and_false, ↓reduceIte, add_zero, zero_add,
      true_and, Fin.isValue, Fin.reduceEq, PredIdx.r0c.injEq, PredIdx.r0q.injEq,
      Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] <;>
    (cases j with
      | r1a m | r1b m => fin_cases m <;> (split_ifs <;> first | rfl | contradiction)
      | r1c m => fin_cases m <;> (split_ifs <;> first | rfl | contradiction)
      | _ => split_ifs <;> first | rfl | contradiction)
  | _ => simp [PredIdx.vert] at hi

lemma sum_r0Idx_single {M : Type*} [AddCommMonoid M] (a : R0Idx) (f : R0Idx → M)
    (h : ∀ i : R0Idx, i.1 ≠ a.1 → f i = 0) : ∑ i : R0Idx, f i = f a :=
  Finset.sum_eq_single a (fun i _ hi ↦ h i (fun heq ↦ hi (Subtype.ext heq))) (by simp)

lemma sum_r1Idx_single {M : Type*} [AddCommMonoid M] (a : R1Idx) (f : R1Idx → M)
    (h : ∀ i : R1Idx, i.1 ≠ a.1 → f i = 0) : ∑ i : R1Idx, f i = f a :=
  Finset.sum_eq_single a (fun i _ hi ↦ h i (fun heq ↦ hi (Subtype.ext heq))) (by simp)

/-! ## Section 3: `predJ1 : R̃₀ → Tri2_0` (`j₁ : R̃₀ → R₁` and `a, b, c` homotopies) -/

/-- Cocycle input `x₁ : R̃₀ → Tri2_0` encoding `(X ã, Y b̃, X c̃)` and `r0q 1 ↦ e_6`. -/
def predJ1Cocycle (i : R0Idx) (a : Fin 12) : (vAlg R).A :=
  match i.1, a.1 with
  | .r0a 0, 1 | .r0a 1, 2 => eV R 4
  | .r0b 0, 5 | .r0b 1, 6 => eV R 4
  | .r0c 0, 7 | .r0c 1, 8 | .r0c 2, 9 => eV R 4
  | .r0q 1, 11 => eV R 6
  | _, _ => 0

lemma predJ1Cocycle_spec (i : R0Idx) (a : Fin 12) :
    VSpec R i.1.base (p1VV R (.inl 7) a)
      (0 + p1VDeg R (.inl 7) a - (predR0Data R D).deg i)
      (predJ1Cocycle R i a) := by
  rcases i with ⟨i, hi⟩
  unfold predJ1Cocycle
  cases i with
  | r0a k | r0b k | r0qr k =>
    fin_cases k <;> fin_cases a <;>
      first | exact VSpec.zero | exact eV_spec R 4 | exact eV_spec R 6
  | r0c k | r0q k =>
    fin_cases k <;> fin_cases a <;>
      first | exact VSpec.zero | exact eV_spec R 4 | exact eV_spec R 6
  | _ => simp [PredIdx.vert] at hi

lemma predJ1Cocycle_d (i : R0Idx) (c : Fin 12) :
    (∑ j : R0Idx, (predR0Data R D).δ i j * predJ1Cocycle R j c) +
      (((predR0Data R D).deg i).negOnePow : ℤ) • (vAlg R).d (predJ1Cocycle R i c) =
      ((0 : ℤ).negOnePow : ℤ) • ∑ a : Fin 12, predJ1Cocycle R i a *
        p1VDrinDelta R (.inl 7) a c := by
  have hd0 : (vAlg R).d (predJ1Cocycle R i c) = 0 := by
    rcases i with ⟨i, hi⟩; unfold predJ1Cocycle
    cases i with
    | r0a k | r0b k | r0qr k => fin_cases k <;> fin_cases c <;> first | exact vd_zero R | exact eV_d R 4 | exact eV_d R 6
    | r0c k | r0q k => fin_cases k <;> fin_cases c <;> first | exact vd_zero R | exact eV_d R 4 | exact eV_d R 6
    | _ => simp [PredIdx.vert] at hi
  rw [hd0, smul_zero, add_zero, show ((0 : ℤ).negOnePow : ℤ) = 1 from rfl, one_zsmul]
  have hL : ∑ j : R0Idx, (predR0Data R D).δ i j * predJ1Cocycle R j c =
      if c = 11 then p1PredDelta R D i.1 (.r0q 1) else 0 := by
    by_cases hc : c = 11
    · subst hc; rw [ite_eq_left rfl, sum_r0Idx_single ⟨.r0q 1, rfl⟩]
      · exact (p1PredDelta_spec R D i.1 (.r0q 1)).right
      · rintro ⟨j, hj⟩ hne
        have : predJ1Cocycle R ⟨j, hj⟩ 11 = 0 := by
          cases j with
          | r0q k => fin_cases k <;> first | exact absurd rfl hne | rfl
          | r0a k | r0b k | r0qr k => fin_cases k <;> rfl
          | r0c k => fin_cases k <;> rfl
          | _ => rfl
        rw [this, mul_zero]
    · rw [ite_eq_right hc]
      refine Finset.sum_eq_zero fun ⟨j, hj⟩ _ ↦ ?_
      by_cases hwt : j.wt = 0
      · rw [show (predR0Data R D).δ i ⟨j, hj⟩ = 0 from p1PredDelta_in_wt0 R D j hwt i.1, zero_mul]
      · have : predJ1Cocycle R ⟨j, hj⟩ c = 0 := by
          cases j with
          | r0q k => fin_cases k <;> first | rfl | (fin_cases c <;> first | exact absurd rfl hc | rfl)
          | r0a k | r0b k | r0c k => simp [PredIdx.wt] at hwt
          | r0qr k => fin_cases k <;> rfl
          | _ => rfl
        rw [this, mul_zero]
  rw [hL]
  have hR : ∑ a : Fin 12, predJ1Cocycle R i a * p1V R (tri2_0Del R a c) =
      match i.1 with
      | .r0a 0 => p1V R (tri2_0Del R 1 c)
      | .r0a 1 => p1V R (tri2_0Del R 2 c)
      | .r0b 0 => p1V R (tri2_0Del R 5 c)
      | .r0b 1 => p1V R (tri2_0Del R 6 c)
      | .r0c 0 => p1V R (tri2_0Del R 7 c)
      | .r0c 1 => p1V R (tri2_0Del R 8 c)
      | .r0c 2 => p1V R (tri2_0Del R 9 c)
      | .r0q 1 => p1V R (tri2_0Del R 11 c)
      | _ => 0 := by
    have h1 : ∀ (a₀ : Fin 12) (v : Fin 8),
        (∀ a : Fin 12, predJ1Cocycle R i a = if a = a₀ then eV R v else 0) →
        eV R v * p1V R (tri2_0Del R a₀ c) = p1V R (tri2_0Del R a₀ c) →
        ∑ a : Fin 12, predJ1Cocycle R i a * p1V R (tri2_0Del R a c) =
          p1V R (tri2_0Del R a₀ c) := fun a₀ v ha he ↦ by
      rw [Finset.sum_eq_single a₀ (fun a _ h ↦ by rw [ha a, ite_eq_right h, zero_mul]) (by simp),
        ha a₀, ite_eq_left rfl, he]
    have hL4 : ∀ (a₀ : Fin 12), 1 ≤ a₀.1 → a₀.1 ≤ 10 →
        eV R 4 * p1V R (tri2_0Del R a₀ c) = p1V R (tri2_0Del R a₀ c) := by
      intro a₀ h1' h2'
      by_cases hc : c.1 = 11
      · have : tri2_0Del R a₀ c = tri2_0Out R a₀.1 := by
          have ha0 : a₀.1 ≠ 0 := by omega
          change (if a₀.1 = 0 ∧ c.1 = 11 then _ else if a₀.1 = 0 then _ else if c.1 = 11 then tri2_0Out R a₀.1 else 0) = _
          simp [ha0, hc]
        rw [this]; exact (VSpec.ofC0 (c0_tri2_0Out R a₀.1)).left
      · have : tri2_0Del R a₀ c = 0 := by
          have ha0 : a₀.1 ≠ 0 := by omega
          change (if a₀.1 = 0 ∧ c.1 = 11 then _ else if a₀.1 = 0 then _ else if c.1 = 11 then _ else 0) = _
          simp [ha0, hc]
        rw [this, p1V_zero, mul_zero]
    rcases i with ⟨i, hi⟩
    cases i with
    | r0a k =>
      fin_cases k
      · exact h1 1 4 (fun a ↦ by fin_cases a <;> rfl) (hL4 1 (by decide) (by decide))
      · exact h1 2 4 (fun a ↦ by fin_cases a <;> rfl) (hL4 2 (by decide) (by decide))
    | r0b k =>
      fin_cases k
      · exact h1 5 4 (fun a ↦ by fin_cases a <;> rfl) (hL4 5 (by decide) (by decide))
      · exact h1 6 4 (fun a ↦ by fin_cases a <;> rfl) (hL4 6 (by decide) (by decide))
    | r0c k =>
      fin_cases k
      · exact h1 7 4 (fun a ↦ by fin_cases a <;> rfl) (hL4 7 (by decide) (by decide))
      · exact h1 8 4 (fun a ↦ by fin_cases a <;> rfl) (hL4 8 (by decide) (by decide))
      · exact h1 9 4 (fun a ↦ by fin_cases a <;> rfl) (hL4 9 (by decide) (by decide))
    | r0q k =>
      fin_cases k
      · exact Finset.sum_eq_zero fun a _ ↦ by fin_cases a <;> exact zero_mul _
      · exact h1 11 6 (fun a ↦ by fin_cases a <;> rfl) (by
          rw [show tri2_0Del R 11 c = 0 by
            have h0 : (11 : Fin 12).1 ≠ 0 := by decide
            unfold tri2_0Del p1TestTri2_0 mkP1Test; simp [h0, tri2_0Out], p1V_zero, mul_zero])
      · exact Finset.sum_eq_zero fun a _ ↦ by fin_cases a <;> exact zero_mul _
    | r0qr k => fin_cases k <;> exact Finset.sum_eq_zero fun a _ ↦ by fin_cases a <;> exact zero_mul _
    | _ => simp [PredIdx.vert] at hi
  change _ = ∑ a : Fin 12, predJ1Cocycle R i a * p1V R (tri2_0Del R a c)
  rw [hR]; rcases i with ⟨i, hi⟩
  by_cases hc : c = 11
  · subst hc; rw [ite_eq_left rfl]
    cases i with
    | r0a k => fin_cases k <;> simp [p1PredDelta, qR0S, predQ0, tri2_0Del, p1TestTri2_0, mkP1Test, tri2_0Out, p1V_mul]
    | r0b k => fin_cases k <;> simp [p1PredDelta, qR0S, predQ1, tri2_0Del, p1TestTri2_0, mkP1Test, tri2_0Out, p1V_mul]
    | r0c k => fin_cases k <;> simp [p1PredDelta, qR0S, predV, tri2_0Del, p1TestTri2_0, mkP1Test, tri2_0Out, p1V_neg, p1V_mul]
    | r0q k => fin_cases k <;> simp [p1PredDelta, tri2_0Del, p1TestTri2_0, mkP1Test, tri2_0Out, p1V_zero]
    | r0qr k => fin_cases k <;> simp [p1PredDelta, tri2_0Del, p1TestTri2_0, mkP1Test, p1V_zero]
    | _ => simp [PredIdx.vert] at hi
  · rw [ite_eq_right hc]
    have hc11 : c.1 ≠ 11 := fun h ↦ hc (Fin.ext h)
    cases i with
    | r0a k | r0b k | r0qr k => fin_cases k <;> simp [tri2_0Del, p1TestTri2_0, mkP1Test, hc11, p1V_zero]
    | r0c k | r0q k => fin_cases k <;> simp [tri2_0Del, p1TestTri2_0, mkP1Test, hc11, p1V_zero]
    | _ => simp [PredIdx.vert] at hi

/-- The explicit `Tri2_0` row contraction on `R̃₀` (`j₁ := predJ1Row i 0`, `k₁ := predJ1Row i (1..10)`,
`kQ₁ := predJ1Row i 11`). -/
def predJ1Row (i : R0Idx) (b : Fin 12) : (vAlg R).A :=
  drinRowContract R (.inl 7) (predJ1Cocycle R) i b

lemma predJ1Row_spec (i : R0Idx) (b : Fin 12) :
    VSpec R i.1.base (p1VV R (.inl 7) b)
      (0 - 1 + p1VDeg R (.inl 7) b - i.1.deg) (predJ1Row R i b) := by
  obtain ⟨D⟩ := exists_predData R
  exact drinRowContract_spec (k := .inl 7) (predJ1Cocycle_spec R D) i b

/-- The degree-`0` chain map `j₁ : R̃₀ → R₁` (`R̃(-1)₁ → R₁`). -/
def predJ1 (i : R0Idx) : (vAlg R).A := predJ1Row R i 0

lemma predJ1_spec (i : R0Idx) : VSpec R i.1.base 3 (-i.1.deg) (predJ1 R i) :=
  (predJ1Row_spec R i 0).cast_deg (by change 0 - 1 + 1 - i.1.deg = -i.1.deg; omega)

lemma predJ1_k1_spec (i : R0Idx) (b : Fin 12) (h1 : 1 ≤ b.1) (h2 : b.1 ≤ 10) :
    VSpec R i.1.base 4 (-1 - i.1.deg) (predJ1Row R i b) := by
  have hs := predJ1Row_spec R i b
  have hv : p1VV R (.inl 7) b = 4 := by
    change (if b.1 = 0 then 3 else if b.1 = 11 then 6 else 4) = 4
    simp [show b.1 ≠ 0 by omega, show b.1 ≠ 11 by omega]
  have hd : 0 - 1 + p1VDeg R (.inl 7) b - i.1.deg = -1 - i.1.deg := by
    change 0 - 1 + (if b.1 = 0 then 1 else if b.1 = 11 then -1 else 0) - i.1.deg = -1 - i.1.deg
    simp [show b.1 ≠ 0 by omega, show b.1 ≠ 11 by omega]
  exact hv ▸ hs.cast_deg hd

lemma predJ1_kQ_spec (i : R0Idx) : VSpec R i.1.base 6 (-2 - i.1.deg) (predJ1Row R i 11) :=
  (predJ1Row_spec R i 11).cast_deg (by change 0 - 1 + (-1) - i.1.deg = -2 - i.1.deg; omega)

lemma predJ1_d (i : R0Idx) :
    (∑ j : R0Idx, p1PredDelta R D i.1 j.1 * predJ1 R j) +
      ((i.1.deg).negOnePow : ℤ) • (vAlg R).d (predJ1 R i) = 0 := by
  have h := drinRowContract_eq (k := .inl 7) (predJ1Cocycle_spec R D) (predJ1Cocycle_d R D) i ⟨0, by change 0 < 12; decide⟩
  have hx0 : predJ1Cocycle R i 0 = 0 := by
    rcases i with ⟨i, hi⟩; cases i with
    | r0a k | r0b k | r0qr k => fin_cases k <;> rfl
    | r0c k | r0q k => fin_cases k <;> rfl
    | _ => simp [PredIdx.vert] at hi
  have hs0 : ∑ c : Fin 12, predJ1Row R i c * p1V R (tri2_0Del R c 0) = 0 :=
    Finset.sum_eq_zero fun c _ ↦ by
      rw [show tri2_0Del R c 0 = 0 by change (if c.1 = 0 ∧ 0 = 11 then _ else if c.1 = 0 then tri2_0In R 0 else if 0 = 11 then _ else 0) = 0; simp [tri2_0In],
        p1V_zero, mul_zero]
  change predJ1Cocycle R i 0 = (∑ c : Fin 12, predJ1Row R i c * p1V R (tri2_0Del R c 0)) +
    ((0 : ℤ).negOnePow : ℤ) • ((∑ j : R0Idx, p1PredDelta R D i.1 j.1 * predJ1 R j) +
      ((i.1.deg).negOnePow : ℤ) • (vAlg R).d (predJ1 R i)) at h
  rw [hx0, hs0, zero_add, show ((0 : ℤ).negOnePow : ℤ) = 1 from rfl, one_zsmul] at h
  exact h.symm

lemma predJ1_k1_d (i : R0Idx) (b : Fin 12) (h1 : 1 ≤ b.1) (h2 : b.1 ≤ 10) :
    (∑ j : R0Idx, p1PredDelta R D i.1 j.1 * predJ1Row R j b) +
      ((i.1.deg).negOnePow : ℤ) • (vAlg R).d (predJ1Row R i b) =
      predJ1Cocycle R i b - predJ1 R i * p1V R (tri2_0In R b.1) := by
  have h := drinRowContract_eq (k := .inl 7) (predJ1Cocycle_spec R D) (predJ1Cocycle_d R D) i b
  have hs : ∑ c : Fin 12, predJ1Row R i c * p1V R (tri2_0Del R c b) =
      predJ1 R i * p1V R (tri2_0In R b.1) := by
    rw [Finset.sum_eq_single 0 (fun c _ hc ↦ by
      have hc0 : c.1 ≠ 0 := fun h' ↦ hc (Fin.ext h')
      have hb11 : b.1 ≠ 11 := by omega
      rw [show tri2_0Del R c b = 0 by
        change (if c.1 = 0 ∧ b.1 = 11 then _ else if c.1 = 0 then _ else if b.1 = 11 then _ else 0) = 0
        simp [hc0, hb11], p1V_zero, mul_zero]) (by simp)]
    have hb11 : b.1 ≠ 11 := by omega
    congr 2; change (if 0 = 0 ∧ b.1 = 11 then _ else if 0 = 0 then tri2_0In R b.1 else _) = _
    simp [hb11]
  change predJ1Cocycle R i b = (∑ c : Fin 12, predJ1Row R i c * p1V R (tri2_0Del R c b)) +
    ((0 : ℤ).negOnePow : ℤ) • _ at h
  rw [hs, show ((0 : ℤ).negOnePow : ℤ) = 1 from rfl, one_zsmul] at h
  exact (eq_sub_of_add_eq' h.symm)

lemma predJ1_kQ_d (i : R0Idx) :
    (∑ j : R0Idx, p1PredDelta R D i.1 j.1 * predJ1Row R j 11) +
      ((i.1.deg).negOnePow : ℤ) • (vAlg R).d (predJ1Row R i 11) =
      predJ1Cocycle R i 11 - predJ1 R i * p1V R (ar2 R) -
        ∑ c : Fin 12, predJ1Row R i c * (if 1 ≤ c.1 ∧ c.1 ≤ 10 then p1V R (tri2_0Out R c.1) else 0) := by
  have h := drinRowContract_eq (k := .inl 7) (predJ1Cocycle_spec R D) (predJ1Cocycle_d R D) i ⟨11, by change 11 < 12; decide⟩
  have hs : ∑ c : Fin 12, predJ1Row R i c * p1V R (tri2_0Del R c 11) =
      predJ1 R i * p1V R (ar2 R) +
        ∑ c : Fin 12, predJ1Row R i c * (if 1 ≤ c.1 ∧ c.1 ≤ 10 then p1V R (tri2_0Out R c.1) else 0) := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ (f := fun c : Fin 12 ↦ predJ1Row R i c * (if 1 ≤ c.1 ∧ c.1 ≤ 10 then p1V R (tri2_0Out R c.1) else 0)),
      ite_eq_right (by decide), mul_zero, zero_add]
    refine congrArg (predJ1 R i * p1V R (ar2 R) + ·) (Finset.sum_congr rfl fun c _ ↦ ?_)
    congr 1
    rcases c with ⟨cn, hcn⟩
    by_cases hc : cn = 10
    · subst hc; simp [tri2_0Del, p1TestTri2_0, mkP1Test, tri2_0Out, p1V_zero]
    · have : 1 ≤ cn + 1 ∧ cn + 1 ≤ 10 := by omega
      simp only [Fin.val_succ, this, and_self, ↓reduceIte]
      change p1V R (if cn + 1 = 0 ∧ 11 = 11 then ar2 R else if cn + 1 = 0 then tri2_0In R 11 else if 11 = 11 then tri2_0Out R (cn + 1) else 0) = _
      simp [show cn + 1 ≠ 0 by omega]
  change predJ1Cocycle R i 11 = (∑ c : Fin 12, predJ1Row R i c * p1V R (tri2_0Del R c 11)) +
    ((0 : ℤ).negOnePow : ℤ) • _ at h
  rw [hs, show ((0 : ℤ).negOnePow : ℤ) = 1 from rfl, one_zsmul] at h
  rw [sub_sub]; exact eq_sub_of_add_eq' h.symm

/-! ## Section 4: `predJ0 : R̃(-1)₀ → Tri2_1` (`j₀ : R̃(-1)₀ → R₀` and `jY, jX : R̃(-1)₀ → R₁`) -/

/-- Index map from `Tri2_1` `E`-slots `3..15` to `Tri2_0` `E`-slots `1..10` for `tri2_1In1`. -/
def tri2In1Map : ℕ → ℕ
  | 3 => 1 | 4 => 2 | 5 => 3
  | 7 => 4 | 8 => 5 | 9 => 6
  | 11 => 7 | 12 => 8 | 13 => 9 | 14 => 10
  | _ => 0

/-- Index map from `Tri2_1` `E`-slots `3..15` to `Tri2_0` `E`-slots `1..10` for `tri2_1In2`. -/
def tri2In2Map : ℕ → ℕ
  | 4 => 1 | 5 => 2 | 6 => 3
  | 8 => 4 | 9 => 5 | 10 => 6
  | 12 => 7 | 13 => 8 | 14 => 9 | 15 => 10
  | _ => 0

/-- Correction factors in `p1Alg` relating `tri2_0Out c * yQ` to `tri2_1Out` and `tri2_1Corr2`. -/
def tri2Corr16 : ℕ → pathAlgebra R (P1V true)
  | 1 => at_ R * aq0R R 0
  | 2 => at_ R * aq0R R 1
  | 4 => at_ R * aq1R R 0
  | 5 => at_ R * aq1R R 1
  | 7 => -(at_ R * aVR R 0)
  | 8 => -(at_ R * aVR R 1)
  | 9 => -(at_ R * aVR R 2)
  | _ => 0

lemma tri2Corr16_spec (k : ℕ) : HasSpec R 4 7 (-1) (tri2Corr16 R k) := by
  have ht := (c0_t (withPin := true) R).spec
  match k with
  | 1 => exact ht.mul (HasSpec.ofLabel R (.qR 0 0) rfl)
  | 2 => exact ht.mul (HasSpec.ofLabel R (.qR 0 1) rfl)
  | 4 => exact ht.mul (HasSpec.ofLabel R (.qR 1 0) rfl)
  | 5 => exact ht.mul (HasSpec.ofLabel R (.qR 1 1) rfl)
  | 7 => exact (ht.mul (HasSpec.ofLabel R (.vzR 0 0) rfl)).neg
  | 8 => exact (ht.mul (HasSpec.ofLabel R (.vzR 0 1) rfl)).neg
  | 9 => exact (ht.mul (HasSpec.ofLabel R (.vzR 0 2) rfl)).neg
  | 0 | 3 | 6 | 10 | _ + 11 => exact HasSpec.zero R

lemma tri2Corr16_sum :
    ∑ c : Fin 12, tri2_0In (withPin := true) R c.1 * tri2Corr16 R c.1 = tri2_1Corr2 R := by
  simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, Fin.val_castSucc, Fin.val_last,
    zero_add, add_zero, tri2_0In, tri2Corr16, tri2_1Corr2, mul_zero, zero_mul, mul_neg, mul_assoc]
  abel

/-- `R̃(-1)₀ → Tri2_1` cocycle input encoding `(j₁, k₁, kQ₁)` and the `E¹³` / `Q₁` fillers. -/
def predJ0Cocycle (p : PredRm1Idx) (a : Fin 17) : (vAlg R).A :=
  match p, a.1 with
  | .r0y i, 1 => predJ1 R i
  | .r0x i, 2 => -predJ1 R i
  | .r0y i, 3 => -predJ1Row R i 1
  | .r0y i, 4 => -predJ1Row R i 2
  | .r0y i, 5 => -predJ1Row R i 3
  | .r0y i, 7 => -predJ1Row R i 4
  | .r0y i, 8 => -predJ1Row R i 5
  | .r0y i, 9 => -predJ1Row R i 6
  | .r0y i, 11 => -predJ1Row R i 7
  | .r0y i, 12 => -predJ1Row R i 8
  | .r0y i, 13 => -predJ1Row R i 9
  | .r0y i, 14 => -predJ1Row R i 10
  | .r0x i, 4 => predJ1Row R i 1
  | .r0x i, 5 => predJ1Row R i 2
  | .r0x i, 6 => predJ1Row R i 3
  | .r0x i, 8 => predJ1Row R i 4
  | .r0x i, 9 => predJ1Row R i 5
  | .r0x i, 10 => predJ1Row R i 6
  | .r0x i, 12 => predJ1Row R i 7
  | .r0x i, 13 => predJ1Row R i 8
  | .r0x i, 14 => predJ1Row R i 9
  | .r0x i, 15 => predJ1Row R i 10
  | .r0r j, 3 => if j.1 = .r1a 0 then -eV R 4 else 0
  | .r0r j, 4 => if j.1 = .r1a 1 then -eV R 4 else 0
  | .r0r j, 5 => if j.1 = .r1a 2 then -eV R 4 else 0
  | .r0r j, 8 => if j.1 = .r1b 0 then -eV R 4 else 0
  | .r0r j, 9 => if j.1 = .r1b 1 then -eV R 4 else 0
  | .r0r j, 10 => if j.1 = .r1b 2 then -eV R 4 else 0
  | .r0r j, 11 => if j.1 = .r1c 0 then -eV R 4 else 0
  | .r0r j, 12 => if j.1 = .r1c 1 then -eV R 4 else 0
  | .r0r j, 13 => if j.1 = .r1c 2 then -eV R 4 else 0
  | .r0r j, 14 => if j.1 = .r1c 3 then -eV R 4 else 0
  | .r0y i, 16 => predJ1Row R i 11 * p1V R (xQ R)
  | .r0x i, 16 => -(predJ1Row R i 11 * p1V R (yQ R)) +
      (∑ c : Fin 12, predJ1Row R i c * p1V R (tri2Corr16 R c.1)) +
      (if i.1 = .r0qr 1 then -eV R 7 else 0)
  | .r0r j, 16 =>
      match j.1 with
      | .r1qy => p1V R (xQ R)
      | .r1b 2 => p1V R (at_ R) * D.inf.q1.h₇
      | _ => 0
  | _, _ => 0

lemma predJ0Cocycle_spec (p : PredRm1Idx) (a : Fin 17) :
    VSpec R p.base (p1VV R (.inl 8) a)
      (0 + p1VDeg R (.inl 8) a - (predRm1Data R D).deg p)
      (predJ0Cocycle R D p a) := by
  have hk1 : ∀ (i : R0Idx) (b : Fin 12), 1 ≤ b.1 → b.1 ≤ 10 →
      VSpec R i.1.base 4 (-1 - i.1.deg) (predJ1Row R i b) := predJ1_k1_spec R
  have hvsum : ∀ {l r : Fin 8} {d : ℤ} (f : Fin 12 → (vAlg R).A),
      (∀ c, VSpec R l r d (f c)) → VSpec R l r d (∑ c, f c) := fun _ hf ↦
    ⟨by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ ↦ (hf c).left,
     by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun c _ ↦ (hf c).right,
     Submodule.sum_mem _ fun c _ ↦ (hf c).mem⟩
  cases p with
  | r0y i =>
    rcases a with ⟨an, han⟩; interval_cases an <;>
      dsimp only [predJ0Cocycle, p1VV, p1VDeg, p1TestsV, p1TestsU, p1TestTri2_1, mkP1Test,
        PredRm1Idx.base, predRm1Data, PredRm1Idx.deg, Nat.reduceEqDiff, ↓reduceIte, or_self, or_true, true_or]
    all_goals first
      | exact VSpec.zero
      | exact (predJ1_spec R i).cast_deg (by omega)
      | exact ((hk1 i _ (by decide) (by decide)).neg).cast_deg (by omega)
      | exact ((predJ1_kQ_spec R i).mul (VSpec.ofC0 (c0_xQ R))).cast_deg (by omega)
  | r0x i =>
    have h16 : VSpec R i.1.base 7 (-2 - i.1.deg + 0) (predJ0Cocycle R D (.r0x i) 16) := by
      have hsum := hvsum (d := -2 - i.1.deg + 0) (fun c ↦ predJ1Row R i c * p1V R (tri2Corr16 R c.1)) fun c ↦ by
        by_cases hc : 1 ≤ c.1 ∧ c.1 ≤ 10
        · exact ((hk1 i c hc.1 hc.2).mul (VSpec.ofHS (tri2Corr16_spec R c.1))).cast_deg (by omega)
        · have h0 : tri2Corr16 R c.1 = 0 := by rcases c with ⟨cn, hcn⟩; simp only [Fin.val_mk] at hc; interval_cases cn <;> first | rfl | omega
          rw [h0, p1V_zero, mul_zero]; exact VSpec.zero
      have hite : VSpec R i.1.base 7 (-2 - i.1.deg + 0) (if i.1 = .r0qr 1 then -eV R 7 else 0) := by
        split_ifs with hi
        · rw [hi]; exact (eV_spec R 7).neg.cast_deg (by change (0 : ℤ) = -2 - (-2) + 0; omega)
        · exact VSpec.zero
      exact (((predJ1_kQ_spec R i).mul (VSpec.ofC0 (c0_yQ R))).neg.add hsum).add hite
    rcases a with ⟨an, han⟩; interval_cases an <;>
      dsimp only [predJ0Cocycle, p1VV, p1VDeg, p1TestsV, p1TestsU, p1TestTri2_1, mkP1Test,
        PredRm1Idx.base, predRm1Data, PredRm1Idx.deg, Nat.reduceEqDiff, ↓reduceIte, or_self, or_true, true_or]
    all_goals first
      | exact VSpec.zero
      | exact ((predJ1_spec R i).neg).cast_deg (by omega)
      | exact (hk1 i _ (by decide) (by decide)).cast_deg (by omega)
      | exact h16.cast_deg (by omega)
  | r0r j =>
    have he4 : ∀ (u : PredIdx), u.base = 4 → u.deg = 0 →
        VSpec R j.1.base 4 (0 + -1 - (j.1.deg - 1)) (if j.1 = u then -eV R 4 else 0) := by
      intro u hb hd; split_ifs with hj
      · rw [hj, hb, hd]; exact (eV_spec R 4).neg.cast_deg (by omega)
      · exact VSpec.zero
    rcases a with ⟨an, han⟩; interval_cases an <;>
      dsimp only [predJ0Cocycle, p1VV, p1VDeg, p1TestsV, p1TestsU, p1TestTri2_1, mkP1Test,
        PredRm1Idx.base, predRm1Data, PredRm1Idx.deg, Nat.reduceEqDiff, ↓reduceIte, or_self, or_true, true_or]
    all_goals first
      | exact VSpec.zero
      | exact (he4 _ rfl rfl).cast_deg (by omega)
      | (rcases j with ⟨j, hj⟩; cases j with
          | r1qy => exact (VSpec.ofC0 (c0_xQ R)).cast_deg (by dsimp only [PredIdx.deg, Nat.reduceEqDiff, ↓reduceIte, or_self]; omega)
          | r1b k =>
            fin_cases k <;> first | exact VSpec.zero |
              exact ((VSpec.ofC0 (c0_t (withPin := true) R)).mul D.inf.q1.h₇_spec).cast_deg (by dsimp only [PredIdx.deg, Nat.reduceEqDiff, ↓reduceIte, or_self]; omega)
          | _ => exact VSpec.zero)

private lemma fin12_val :
    (0 : Fin 12).1 = 0 ∧ (1 : Fin 12).1 = 1 ∧ (2 : Fin 12).1 = 2 ∧ (3 : Fin 12).1 = 3 ∧
    (4 : Fin 12).1 = 4 ∧ (5 : Fin 12).1 = 5 ∧ (6 : Fin 12).1 = 6 ∧ (7 : Fin 12).1 = 7 ∧
    (8 : Fin 12).1 = 8 ∧ (9 : Fin 12).1 = 9 ∧ (10 : Fin 12).1 = 10 ∧ (11 : Fin 12).1 = 11 := by
  decide

private lemma fin17_val :
    (0 : Fin 17).1 = 0 ∧ (1 : Fin 17).1 = 1 ∧ (2 : Fin 17).1 = 2 ∧ (3 : Fin 17).1 = 3 ∧
    (4 : Fin 17).1 = 4 ∧ (5 : Fin 17).1 = 5 ∧ (6 : Fin 17).1 = 6 ∧ (7 : Fin 17).1 = 7 ∧
    (8 : Fin 17).1 = 8 ∧ (9 : Fin 17).1 = 9 ∧ (10 : Fin 17).1 = 10 ∧ (11 : Fin 17).1 = 11 ∧
    (12 : Fin 17).1 = 12 ∧ (13 : Fin 17).1 = 13 ∧ (14 : Fin 17).1 = 14 ∧ (15 : Fin 17).1 = 15 ∧
    (16 : Fin 17).1 = 16 := by
  decide

private lemma predJ0_sum12 (g : Fin 12 → (vAlg R).A) :
    ∑ a : Fin 12, g a = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 + g 10 + g 11 := by
  simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]; rfl

private lemma predJ0_sum17 (g : Fin 17 → (vAlg R).A) :
    ∑ a : Fin 17, g a = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 +
      g 10 + g 11 + g 12 + g 13 + g 14 + g 15 + g 16 := by
  simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]; rfl

private lemma predJ0_mul_cl (i : R0Idx) (f : R0Idx → (vAlg R).A) {m : ℤ} {s : Fin 8}
    (z : (vAlg R).A) (hf : ∀ l, VSpec R l.1.base s (m - l.1.deg) (f l)) (hdz : (vAlg R).d z = 0) :
    (∑ j : R0Idx, p1PredDelta R D i.1 j.1 * (f j * z)) +
      ((i.1.deg).negOnePow : ℤ) • (vAlg R).d (f i * z) =
    ((∑ j : R0Idx, p1PredDelta R D i.1 j.1 * f j) +
      ((i.1.deg).negOnePow : ℤ) • (vAlg R).d (f i)) * z := by
  rw [vd_mul_rcl R (hf i).mem hdz, ← smul_mul_assoc, add_mul, Finset.sum_mul]
  simp_rw [mul_assoc]

private lemma predJ0_mul_m1 (i : R0Idx) (f : R0Idx → (vAlg R).A) {s : Fin 8}
    (z : (vAlg R).A) (hf : ∀ l, VSpec R l.1.base s (-1 - l.1.deg) (f l)) :
    (∑ j : R0Idx, p1PredDelta R D i.1 j.1 * (f j * z)) +
      ((i.1.deg).negOnePow : ℤ) • (vAlg R).d (f i * z) =
    ((∑ j : R0Idx, p1PredDelta R D i.1 j.1 * f j) +
      ((i.1.deg).negOnePow : ℤ) • (vAlg R).d (f i)) * z - f i * (vAlg R).d z := by
  have hsgn : ((i.1.deg).negOnePow : ℤ) * ((-1 - i.1.deg).negOnePow : ℤ) = -1 := by
    rw [← Units.val_mul, ← Int.negOnePow_add, show i.1.deg + (-1 - i.1.deg) = -1 by ring]; rfl
  rw [DGA.leibniz_left (vAlg R) (hf i).mem z, smul_add, ← smul_mul_assoc, smul_smul, hsgn,
    neg_one_zsmul, add_mul, Finset.sum_mul, ← add_assoc, sub_eq_add_neg]
  simp_rw [mul_assoc]

private lemma predJ0_d_corr (k : Fin 12) : (vAlg R).d (p1V R (tri2Corr16 R k.1)) =
    match k.1 with
    | 1 => p1V R (tri2_0Out R 1 * yQ R) - p1V R (tri2_1Out R 4)
    | 2 => p1V R (tri2_0Out R 2 * yQ R) - p1V R (tri2_1Out R 5)
    | 4 => p1V R (tri2_0Out R 4 * yQ R) - p1V R (tri2_1Out R 8)
    | 5 => p1V R (tri2_0Out R 5 * yQ R) - p1V R (tri2_1Out R 9)
    | 7 => p1V R (tri2_0Out R 7 * yQ R) - p1V R (tri2_1Out R 12)
    | 8 => p1V R (tri2_0Out R 8 * yQ R) - p1V R (tri2_1Out R 13)
    | 9 => p1V R (tri2_0Out R 9 * yQ R) - p1V R (tri2_1Out R 14)
    | _ => 0 := by
  have ht := c0_t (withPin := true) R
  fin_cases k <;> simp only [tri2Corr16, tri2_0Out, tri2_1Out, p1V_zero, vd_zero, p1V_d,
    dP1_mul_deg0 R ht.spec ht.closed, dP1_pA, map_neg, p1LabelBoundary, mul_sub, sub_mul,
    neg_mul, neg_sub, p1V_sub, p1V_neg, mul_assoc, Fin.isValue, Fin.val_zero, Fin.val_one,
    Fin.val_two, Fin.val_mk]
  all_goals first | rfl | abel

private lemma tri2_1Del_mid_zero (a c : Fin 17) (ha : 3 ≤ a.1 ∧ a.1 ≤ 15) (hc : c.1 ≠ 16) :
    tri2_1Del (withPin := true) R a c = 0 := by
  unfold tri2_1Del
  simp only [show a.1 ≠ 0 by omega, show a.1 ≠ 1 by omega, show a.1 ≠ 2 by omega, hc,
    false_and, and_false, ↓reduceIte]

private lemma tri2_1Del_col0_zero (a : Fin 17) :
    tri2_1Del (withPin := true) R a 0 = 0 := by
  unfold tri2_1Del
  simp only [Fin.isValue, Fin.val_zero, Nat.reduceEqDiff, Nat.reduceLeDiff, false_and, and_false, ↓reduceIte]

private lemma tri2_1Del_row16_zero (a c : Fin 17) (ha : a.1 = 16) :
    tri2_1Del (withPin := true) R a c = 0 := by
  unfold tri2_1Del
  simp only [ha, Nat.reduceEqDiff, Nat.reduceLeDiff, false_and, and_false, ↓reduceIte]

private lemma predJ0Cocycle_d_r0r (j : R1Idx) (c : Fin 17) :
    (∑ q : PredRm1Idx, predRm1Delta R D (.r0r j) q * predJ0Cocycle R D q c) +
      (((PredRm1Idx.r0r j).deg).negOnePow : ℤ) • (vAlg R).d (predJ0Cocycle R D (.r0r j) c) =
    ∑ a : Fin 17, predJ0Cocycle R D (.r0r j) a * p1V R (tri2_1Del R a c) := by
    have hsum17 := predJ0_sum17 R
    rw [sum_predRm1Idx]
    have hL0 : ∑ q : R0Idx, predRm1Delta R D (.r0r j) (.r0x q) * predJ0Cocycle R D (.r0x q) c = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ zero_mul _
    have hL1 : ∑ q : R0Idx, predRm1Delta R D (.r0r j) (.r0y q) * predJ0Cocycle R D (.r0y q) c = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ zero_mul _
    rw [hL0, hL1, zero_add, zero_add]
    have hsgn : ((j.1.deg - 1).negOnePow : ℤ) = -((j.1.deg).negOnePow : ℤ) := by
      rw [Int.negOnePow_sub, Int.negOnePow_one, Units.val_mul, Units.val_neg, Units.val_one]; ring
    by_cases hc16 : c = 16
    · subst hc16
      have hL : ∑ l : R1Idx, (-p1PredDelta R D j.1 l.1) * predJ0Cocycle R D (.r0r l) 16 =
          -(p1PredDelta R D j.1 .r1qy * p1V R (xQ R)) := by
        rw [sum_r1Idx_single ⟨.r1qy, rfl⟩]
        · rw [neg_mul]; rfl
        · rintro ⟨l, hl⟩ hne
          by_cases hlb : l = .r1b 2
          · subst hlb; rw [p1PredDelta_in_wt0 R D (.r1b 2) rfl j.1, neg_zero, zero_mul]
          · have : predJ0Cocycle R D (.r0r ⟨l, hl⟩) 16 = 0 := by
              dsimp only [predJ0Cocycle]; cases l with
              | r1qy => exact absurd rfl hne
              | r1b k =>
                fin_cases k <;> first | rfl | exact absurd rfl hlb
              | _ => rfl
            rw [this, mul_zero]
      have ht_l : ∀ k : ℕ, 3 ≤ k → k ≤ 15 → (-eV R 4) * p1V R (tri2_1Out R k) = -p1V R (tri2_1Out R k) := by
        intro k h1 h2; rw [neg_mul]; congr 1
        have : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [tri2_1Out, p1V_mul, p1V_neg, mul_neg, ← mul_assoc,
            show eV R 4 * p1V R (at_ R) = p1V R (at_ R) from (VSpec.ofC0 (c0_t R)).left]
      have hR : ∑ a : Fin 17, predJ0Cocycle R D (.r0r j) a * p1V R (tri2_1Del R a 16) =
          match j.1 with
          | .r1a 0 => -p1V R (tri2_1Out R 3) | .r1a 1 => -p1V R (tri2_1Out R 4) | .r1a 2 => -p1V R (tri2_1Out R 5)
          | .r1b 0 => -p1V R (tri2_1Out R 8) | .r1b 1 => -p1V R (tri2_1Out R 9) | .r1b 2 => -p1V R (tri2_1Out R 10)
          | .r1c 0 => -p1V R (tri2_1Out R 11) | .r1c 1 => -p1V R (tri2_1Out R 12)
          | .r1c 2 => -p1V R (tri2_1Out R 13) | .r1c 3 => -p1V R (tri2_1Out R 14)
          | _ => 0 := by
        rw [hsum17]; rcases j with ⟨j, hj⟩
        cases j with
        | r1a k | r1b k => fin_cases k <;> simp [predJ0Cocycle, tri2_1Del, p1V_zero, ht_l]
        | r1c k => fin_cases k <;> simp [predJ0Cocycle, tri2_1Del, p1V_zero, ht_l]
        | r1qx | r1qy | r1qr => simp [predJ0Cocycle, tri2_1Del, p1V_zero]
        | _ => simp [PredIdx.vert] at hj
      change (∑ l : R1Idx, (-p1PredDelta R D j.1 l.1) * predJ0Cocycle R D (.r0r l) 16) +
        ((j.1.deg - 1).negOnePow : ℤ) • (vAlg R).d (predJ0Cocycle R D (.r0r j) 16) = _
      rw [hL, hR, hsgn]
      rcases j with ⟨j, hj⟩
      cases j with
      | r1a k => fin_cases k <;> simp [predJ0Cocycle, vd_zero, p1PredDelta, predQ0, tri2_1Out, p1V_mul, mul_assoc]
      | r1b k =>
        fin_cases k
        · simp [predJ0Cocycle, vd_zero, p1PredDelta, predQ1, tri2_1Out, p1V_mul, mul_assoc]
        · simp [predJ0Cocycle, vd_zero, p1PredDelta, predQ1, tri2_1Out, p1V_mul, mul_assoc]
        · change -(p1PredDelta R D (.r1b 2) .r1qy * p1V R (xQ R)) +
            -((0 : ℤ).negOnePow : ℤ) • (vAlg R).d (p1V R (at_ R) * D.inf.q1.h₇) = -p1V R (tri2_1Out R 10)
          rw [vd_mul0_cl R (VClosed0.ofC0 (c0_t (withPin := true) R)).spec.mem (VClosed0.ofC0 (c0_t (withPin := true) R)).closed, D.inf.q1.dh₇]
          simp only [p1PredDelta, predQ1, tri2_1Out, p1V_mul, mul_sub, mul_assoc,
            show ((0 : ℤ).negOnePow : ℤ) = 1 from rfl, neg_one_zsmul]
          abel
      | r1c k => fin_cases k <;> simp [predJ0Cocycle, vd_zero, p1PredDelta, predV, tri2_1Out, p1V_neg, p1V_mul, mul_assoc]
      | r1qx | r1qr => simp [predJ0Cocycle, vd_zero, p1PredDelta]
      | r1qy => simp [predJ0Cocycle, p1PredDelta, (VClosed0.ofC0 (c0_xQ R)).closed]
      | _ => simp [PredIdx.vert] at hj
    · have hL : ∑ l : R1Idx, predRm1Delta R D (.r0r j) (.r0r l) * predJ0Cocycle R D (.r0r l) c = 0 :=
        Finset.sum_eq_zero fun ⟨l, hl⟩ _ ↦ by
          by_cases hwt : l.wt = 0
          · change (-p1PredDelta R D j.1 l) * _ = 0
            rw [p1PredDelta_in_wt0 R D l hwt j.1, neg_zero, zero_mul]
          · have : predJ0Cocycle R D (.r0r ⟨l, hl⟩) c = 0 := by
              rcases c with ⟨cn, hcn⟩
              have hc16' : cn ≠ 16 := fun h ↦ hc16 (Fin.ext h)
              interval_cases cn <;> simp only [predJ0Cocycle, Fin.val_mk] <;>
                first | rfl | exact absurd rfl hc16' |
                  exact ite_eq_right fun h ↦ by subst h; simp [PredIdx.wt] at hwt
            rw [this, mul_zero]
      have hd0 : (vAlg R).d (predJ0Cocycle R D (.r0r j) c) = 0 := by
        rcases c with ⟨cn, hcn⟩
        have hc16' : cn ≠ 16 := fun h ↦ hc16 (Fin.ext h)
        interval_cases cn <;> simp only [predJ0Cocycle, Fin.val_mk] <;>
          first | exact vd_zero R | exact absurd rfl hc16' |
            (split_ifs <;> first | (rw [vd_neg, eV_d, neg_zero]) | exact vd_zero R)
      have hR0 : ∑ a : Fin 17, predJ0Cocycle R D (.r0r j) a * p1V R (tri2_1Del R a c) = 0 :=
        Finset.sum_eq_zero fun a _ ↦ by
          by_cases ha3 : 3 ≤ a.1 ∧ a.1 ≤ 15
          · have hc16' : c.1 ≠ 16 := fun h ↦ hc16 (Fin.ext h)
            rw [tri2_1Del_mid_zero R a c ha3 hc16', p1V_zero, mul_zero]
          · by_cases ha16 : a.1 = 16
            · rw [tri2_1Del_row16_zero R a c ha16, p1V_zero, mul_zero]
            · have : predJ0Cocycle R D (.r0r j) a = 0 := by
                rcases a with ⟨an, han⟩; simp only [Fin.val_mk] at *; interval_cases an <;> simp only [predJ0Cocycle, Fin.val_mk] <;> first | omega | rfl
              rw [this, zero_mul]
      rw [hL, hd0, smul_zero, add_zero, hR0]

set_option maxHeartbeats 800000 in
private lemma predJ0Cocycle_d_r0y (i : R0Idx) (c : Fin 17) :
    (∑ q : PredRm1Idx, predRm1Delta R D (.r0y i) q * predJ0Cocycle R D q c) +
      (((PredRm1Idx.r0y i).deg).negOnePow : ℤ) • (vAlg R).d (predJ0Cocycle R D (.r0y i) c) =
    ∑ a : Fin 17, predJ0Cocycle R D (.r0y i) a * p1V R (tri2_1Del R a c) := by
    have hsum12 := predJ0_sum12 R
    have hsum17 := predJ0_sum17 R
    have hmul_cl := predJ0_mul_cl R D
    rw [sum_predRm1Idx]
    have hLx : ∑ q : R0Idx, predRm1Delta R D (.r0y i) (.r0x q) * predJ0Cocycle R D (.r0x q) c = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ zero_mul _
    rw [hLx, zero_add]
    have hRy : ∀ a : Fin 17, a ≠ 1 → c ≠ 16 → predJ0Cocycle R D (.r0y i) a * p1V R (tri2_1Del R a c) = 0 := by
      intro a ha1 hc16
      have ha1' : a.1 ≠ 1 := fun h ↦ ha1 (Fin.ext h)
      have hc16' : c.1 ≠ 16 := fun h ↦ hc16 (Fin.ext h)
      by_cases ha3 : 3 ≤ a.1 ∧ a.1 ≤ 15
      · rw [tri2_1Del_mid_zero R a c ha3 hc16', p1V_zero, mul_zero]
      · by_cases ha16 : a.1 = 16
        · rw [tri2_1Del_row16_zero R a c ha16, p1V_zero, mul_zero]
        · have : predJ0Cocycle R D (.r0y i) a = 0 := by
            rcases a with ⟨an, han⟩; simp only [Fin.val_mk] at *; interval_cases an <;> simp only [predJ0Cocycle, Fin.val_mk] <;> first | omega | rfl
          rw [this, zero_mul]
    have hStep : ∀ (b : Fin 12) (h1 : 1 ≤ b.1) (h2 : b.1 ≤ 10)
        (hr : ∑ j : R1Idx, (-pVal R (predXR R D) i.1 j.1) * predJ0Cocycle R D (.r0r j) c = predJ1Cocycle R i b),
        (∑ q : R0Idx, p1PredDelta R D i.1 q.1 * (-predJ1Row R q b)) +
        (∑ j : R1Idx, (-pVal R (predXR R D) i.1 j.1) * predJ0Cocycle R D (.r0r j) c) +
        ((i.1.deg).negOnePow : ℤ) • (vAlg R).d (-predJ1Row R i b) =
        predJ1 R i * p1V R (tri2_0In R b.1) := by
      intro b h1 h2 hr
      have hk := predJ1_k1_d R D i b h1 h2
      simp only [mul_neg, Finset.sum_neg_distrib, vd_neg, smul_neg, hr]
      exact (fun {G : Type} [AddCommGroup G] {u v w z : G} (h : u + v = w - z) ↦
        (by rw [eq_sub_iff_add_eq] at h; rw [← h]; abel : -u + w + -v = z)) hk
    have hXr : ∀ (u : PredIdx) (hu : u.vert = 3) (b : Fin 12) (h1 : 1 ≤ b.1) (h2 : b.1 ≤ 10),
        (∀ l : R1Idx, predJ0Cocycle R D (.r0r l) c = if l.1 = u then -eV R 4 else 0) →
        pVal R (predXR R D) i.1 u = predJ1Cocycle R i b →
        ∑ j : R1Idx, (-pVal R (predXR R D) i.1 j.1) * predJ0Cocycle R D (.r0r j) c = predJ1Cocycle R i b := by
      intro u hu b h1 h2 hc_eq hval
      rw [sum_r1Idx_single ⟨u, hu⟩ _ (fun j hj ↦ by rw [hc_eq j, ite_eq_right hj, mul_zero]),
        hc_eq ⟨u, hu⟩, ite_eq_left rfl, neg_mul_neg, hval]
      have hs := predJ1Cocycle_spec R D i b
      have hv : p1VV R (.inl 7) b = 4 := by
        dsimp only [p1VV, p1TestsV, p1TestsU, p1TestTri2_0, mkP1Test]; split_ifs <;> first | rfl | omega
      exact hv ▸ hs.right
    have hXr_eq : ∀ (b : Fin 12) (u : PredIdx) (hu : u.vert = 3),
        (b = 1 ∧ u = .r1a 0 ∨ b = 2 ∧ u = .r1a 1 ∨ b = 5 ∧ u = .r1b 0 ∨ b = 6 ∧ u = .r1b 1 ∨
         b = 7 ∧ u = .r1c 0 ∨ b = 8 ∧ u = .r1c 1 ∨ b = 9 ∧ u = .r1c 2) →
        pVal R (predXR R D) i.1 u = predJ1Cocycle R i b := by
      rintro b u hu h; rw [show pVal R (predXR R D) i.1 u = pVal R (predXR R D) i.1 (⟨u, hu⟩ : R1Idx).1 from rfl,
        pVal_predXR_r0_r1]
      rcases i with ⟨i, hi⟩
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        cases i with
        | r0a k | r0b k | r0qr k => fin_cases k <;> rfl
        | r0c k | r0q k => fin_cases k <;> rfl
        | _ => simp [PredIdx.vert] at hi
    have hXr_z : ∀ (u : PredIdx) (hu : u.vert = 3),
        (u = .r1a 2 ∨ u = .r1b 2 ∨ u = .r1c 3) → pVal R (predXR R D) i.1 u = 0 := by
      intro u hu h; rw [show pVal R (predXR R D) i.1 u = pVal R (predXR R D) i.1 (⟨u, hu⟩ : R1Idx).1 from rfl,
        pVal_predXR_r0_r1]
      rcases i with ⟨i, hi⟩
      rcases h with rfl | rfl | rfl <;> cases i with
        | r0a k | r0b k | r0qr k => fin_cases k <;> rfl
        | r0c k | r0q k => fin_cases k <;> rfl
        | _ => simp [PredIdx.vert] at hi
    by_cases hc16 : c = 16
    · subst hc16
      have hRr : ∑ j : R1Idx, (-pVal R (predXR R D) i.1 j.1) * predJ0Cocycle R D (.r0r j) 16 =
          -(predJ1Cocycle R i 11 * p1V R (xQ R)) := by
        rw [sum_r1Idx_single ⟨.r1qy, rfl⟩]
        · rw [pVal_predXR_r0_r1, neg_mul]; congr 1
          rcases i with ⟨i, hi⟩; cases i with
          | r0a k | r0b k | r0qr k => fin_cases k <;> rfl
          | r0c k | r0q k => fin_cases k <;> rfl
          | _ => simp [PredIdx.vert] at hi
        · rintro ⟨l, hl⟩ hne
          cases l with
          | r1qy => exact absurd rfl hne
          | r1b k =>
            fin_cases k <;> first | exact mul_zero _ |
              (change (-pVal R (predXR R D) i.1 (.r1b 2)) * _ = 0; rw [hXr_z (.r1b 2) rfl (Or.inr (Or.inl rfl)), neg_zero, zero_mul])
          | _ => exact mul_zero _
      have hL : (∑ q : R0Idx, p1PredDelta R D i.1 q.1 * (predJ1Row R q 11 * p1V R (xQ R))) +
          ((i.1.deg).negOnePow : ℤ) • (vAlg R).d (predJ1Row R i 11 * p1V R (xQ R)) =
          (predJ1Cocycle R i 11 - predJ1 R i * p1V R (ar2 R) -
            ∑ b : Fin 12, predJ1Row R i b * (if 1 ≤ b.1 ∧ b.1 ≤ 10 then p1V R (tri2_0Out R b.1) else 0)) *
            p1V R (xQ R) := by
        rw [hmul_cl i (fun q ↦ predJ1Row R q 11) (p1V R (xQ R)) (predJ1_kQ_spec R) (VClosed0.ofC0 (c0_xQ R)).closed,
          predJ1_kQ_d R D i]
      change ((∑ q : R0Idx, p1PredDelta R D i.1 q.1 * (predJ1Row R q 11 * p1V R (xQ R))) +
          (∑ j : R1Idx, (-pVal R (predXR R D) i.1 j.1) * predJ0Cocycle R D (.r0r j) 16)) +
          ((i.1.deg).negOnePow : ℤ) • (vAlg R).d (predJ1Row R i 11 * p1V R (xQ R)) = _
      rw [add_right_comm, hL, hRr, sub_mul, sub_mul, Finset.sum_mul, hsum12, hsum17]
      simp only [predJ0Cocycle, tri2_1Del, tri2_0Out, tri2_1Out, p1V_zero, p1V_neg, p1V_mul,
        mul_zero, zero_mul, mul_neg, neg_mul, neg_neg, zero_add, add_zero, ↓reduceIte,
        fin12_val, fin17_val, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk,
        Nat.reduceEqDiff, Nat.reduceLeDiff, and_self, and_false, false_and, mul_assoc]
      abel
    · rw [Finset.sum_eq_single 1 (fun a _ ha ↦ hRy a ha hc16) (by simp)]
      rcases c with ⟨cn, hcn⟩
      have hc16' : cn ≠ 16 := fun h ↦ hc16 (Fin.ext h)
      have hz_y : ∀ (s : ℕ) (hs : s < 17), (s = 0 ∨ s = 2 ∨ s = 6 ∨ s = 15) →
          (∑ q : R0Idx, predRm1Delta R D (.r0y i) (.r0y q) * predJ0Cocycle R D (.r0y q) ⟨s, hs⟩) +
          (∑ j : R1Idx, predRm1Delta R D (.r0y i) (.r0r j) * predJ0Cocycle R D (.r0r j) ⟨s, hs⟩) +
          ((PredRm1Idx.r0y i).deg.negOnePow : ℤ) • (vAlg R).d (predJ0Cocycle R D (.r0y i) ⟨s, hs⟩) =
          predJ0Cocycle R D (.r0y i) 1 * p1V R (tri2_1Del R 1 ⟨s, hs⟩) := fun s hs h ↦ by
        rcases h with rfl | rfl | rfl | rfl <;>
          simp [predJ0Cocycle, tri2_1Del, tri2_1In1, p1V_zero, vd_zero]
      interval_cases cn
      · exact hz_y 0 (by decide) (Or.inl rfl)
      · change (∑ q : R0Idx, p1PredDelta R D i.1 q.1 * predJ1 R q) + (∑ j : R1Idx, _ * 0) +
          ((i.1.deg).negOnePow : ℤ) • (vAlg R).d (predJ1 R i) = predJ1 R i * p1V R 0
        simp only [mul_zero, Finset.sum_const_zero, add_zero, p1V_zero]; exact predJ1_d R D i
      · exact hz_y 2 (by decide) (Or.inr (Or.inl rfl))
      · exact (hStep 1 (by decide) (by decide) (hXr (.r1a 0) rfl 1 (by decide) (by decide) (fun _ ↦ rfl) (hXr_eq 1 _ rfl (by simp)))).trans (by simp only [predJ0Cocycle, tri2_1Del, tri2_1In1, tri2_0In, Fin.val_mk, Fin.val_zero, Fin.val_one, Fin.val_two, fin12_val, fin17_val, Nat.reduceEqDiff, Nat.reduceLeDiff, and_self, and_false, false_and, ↓reduceIte, neg_mul, mul_neg, neg_neg, p1V_neg])
      · exact (hStep 2 (by decide) (by decide) (hXr (.r1a 1) rfl 2 (by decide) (by decide) (fun _ ↦ rfl) (hXr_eq 2 _ rfl (by simp)))).trans (by simp only [predJ0Cocycle, tri2_1Del, tri2_1In1, tri2_0In, Fin.val_mk, Fin.val_zero, Fin.val_one, Fin.val_two, fin12_val, fin17_val, Nat.reduceEqDiff, Nat.reduceLeDiff, and_self, and_false, false_and, ↓reduceIte, neg_mul, mul_neg, neg_neg, p1V_neg])
      · have h0 : predJ1Cocycle R i 3 = 0 := by rcases i with ⟨i, hi⟩; cases i with | r0a k | r0b k | r0qr k => (fin_cases k <;> rfl) | r0c k | r0q k => (fin_cases k <;> rfl) | _ => simp [PredIdx.vert] at hi
        exact (hStep 3 (by decide) (by decide) (hXr (.r1a 2) rfl 3 (by decide) (by decide) (fun _ ↦ rfl) (by rw [h0]; exact hXr_z _ rfl (Or.inl rfl)))).trans (by simp only [predJ0Cocycle, tri2_1Del, tri2_1In1, tri2_0In, Fin.val_mk, Fin.val_zero, Fin.val_one, Fin.val_two, fin12_val, fin17_val, Nat.reduceEqDiff, Nat.reduceLeDiff, and_self, and_false, false_and, ↓reduceIte, neg_mul, mul_neg, neg_neg, p1V_neg])
      · exact hz_y 6 (by decide) (Or.inr (Or.inr (Or.inl rfl)))
      · have h0 : predJ1Cocycle R i 4 = 0 := by rcases i with ⟨i, hi⟩; cases i with | r0a k | r0b k | r0qr k => (fin_cases k <;> rfl) | r0c k | r0q k => (fin_cases k <;> rfl) | _ => simp [PredIdx.vert] at hi
        exact (hStep 4 (by decide) (by decide) (by rw [h0]; exact Finset.sum_eq_zero fun _ _ ↦ mul_zero _)).trans (by simp only [predJ0Cocycle, tri2_1Del, tri2_1In1, tri2_0In, Fin.val_mk, Fin.val_zero, Fin.val_one, Fin.val_two, fin12_val, fin17_val, Nat.reduceEqDiff, Nat.reduceLeDiff, and_self, and_false, false_and, ↓reduceIte, neg_mul, mul_neg, neg_neg, p1V_neg])
      · exact (hStep 5 (by decide) (by decide) (hXr (.r1b 0) rfl 5 (by decide) (by decide) (fun _ ↦ rfl) (hXr_eq 5 _ rfl (by simp)))).trans (by simp only [predJ0Cocycle, tri2_1Del, tri2_1In1, tri2_0In, Fin.val_mk, Fin.val_zero, Fin.val_one, Fin.val_two, fin12_val, fin17_val, Nat.reduceEqDiff, Nat.reduceLeDiff, and_self, and_false, false_and, ↓reduceIte, neg_mul, mul_neg, neg_neg, p1V_neg])
      · exact (hStep 6 (by decide) (by decide) (hXr (.r1b 1) rfl 6 (by decide) (by decide) (fun _ ↦ rfl) (hXr_eq 6 _ rfl (by simp)))).trans (by simp only [predJ0Cocycle, tri2_1Del, tri2_1In1, tri2_0In, Fin.val_mk, Fin.val_zero, Fin.val_one, Fin.val_two, fin12_val, fin17_val, Nat.reduceEqDiff, Nat.reduceLeDiff, and_self, and_false, false_and, ↓reduceIte, neg_mul, mul_neg, neg_neg, p1V_neg])
      · have : ∑ j : R1Idx, (-pVal R (predXR R D) i.1 j.1) * (if j.1 = .r1b 2 then -eV R 4 else 0) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by split_ifs with hj <;> first | (rw [hj, hXr_z _ rfl (Or.inr (Or.inl rfl)), neg_zero, zero_mul]) | exact mul_zero _
        change (∑ q : R0Idx, _ * 0) + (∑ j : R1Idx, (-pVal R (predXR R D) i.1 j.1) * (if j.1 = .r1b 2 then -eV R 4 else 0)) + _ • (vAlg R).d 0 = _ * p1V R 0
        rw [this]; simp [vd_zero, p1V_zero]
      · exact (hStep 7 (by decide) (by decide) (hXr (.r1c 0) rfl 7 (by decide) (by decide) (fun _ ↦ rfl) (hXr_eq 7 _ rfl (by simp)))).trans (by simp only [predJ0Cocycle, tri2_1Del, tri2_1In1, tri2_0In, Fin.val_mk, Fin.val_zero, Fin.val_one, Fin.val_two, fin12_val, fin17_val, Nat.reduceEqDiff, Nat.reduceLeDiff, and_self, and_false, false_and, ↓reduceIte, neg_mul, mul_neg, neg_neg, p1V_neg])
      · exact (hStep 8 (by decide) (by decide) (hXr (.r1c 1) rfl 8 (by decide) (by decide) (fun _ ↦ rfl) (hXr_eq 8 _ rfl (by simp)))).trans (by simp only [predJ0Cocycle, tri2_1Del, tri2_1In1, tri2_0In, Fin.val_mk, Fin.val_zero, Fin.val_one, Fin.val_two, fin12_val, fin17_val, Nat.reduceEqDiff, Nat.reduceLeDiff, and_self, and_false, false_and, ↓reduceIte, neg_mul, mul_neg, neg_neg, p1V_neg])
      · exact (hStep 9 (by decide) (by decide) (hXr (.r1c 2) rfl 9 (by decide) (by decide) (fun _ ↦ rfl) (hXr_eq 9 _ rfl (by simp)))).trans (by simp only [predJ0Cocycle, tri2_1Del, tri2_1In1, tri2_0In, Fin.val_mk, Fin.val_zero, Fin.val_one, Fin.val_two, fin12_val, fin17_val, Nat.reduceEqDiff, Nat.reduceLeDiff, and_self, and_false, false_and, ↓reduceIte, neg_mul, mul_neg, neg_neg, p1V_neg])
      · have h0 : predJ1Cocycle R i 10 = 0 := by rcases i with ⟨i, hi⟩; cases i with | r0a k | r0b k | r0qr k => (fin_cases k <;> rfl) | r0c k | r0q k => (fin_cases k <;> rfl) | _ => simp [PredIdx.vert] at hi
        exact (hStep 10 (by decide) (by decide) (hXr (.r1c 3) rfl 10 (by decide) (by decide) (fun _ ↦ rfl) (by rw [h0]; exact hXr_z _ rfl (Or.inr (Or.inr rfl))))).trans (by simp only [predJ0Cocycle, tri2_1Del, tri2_1In1, tri2_0In, Fin.val_mk, Fin.val_zero, Fin.val_one, Fin.val_two, fin12_val, fin17_val, Nat.reduceEqDiff, Nat.reduceLeDiff, and_self, and_false, false_and, ↓reduceIte, neg_mul, mul_neg, neg_neg, p1V_neg])
      · exact hz_y 15 (by decide) (Or.inr (Or.inr (Or.inr rfl)))
      · exact absurd rfl hc16'

set_option maxHeartbeats 800000 in
private lemma predJ0Cocycle_d_r0x_16 (i : R0Idx) :
    (∑ q : PredRm1Idx, predRm1Delta R D (.r0x i) q * predJ0Cocycle R D q 16) +
      (((PredRm1Idx.r0x i).deg).negOnePow : ℤ) • (vAlg R).d (predJ0Cocycle R D (.r0x i) 16) =
    ∑ a : Fin 17, predJ0Cocycle R D (.r0x i) a * p1V R (tri2_1Del R a 16) := by
      have hsum12 := predJ0_sum12 R
      have hsum17 := predJ0_sum17 R
      have hmul_cl := predJ0_mul_cl R D
      have hmul_m1 := predJ0_mul_m1 R D
      have hd_corr := predJ0_d_corr R
      rw [sum_predRm1Idx]
      have hLy : ∑ q : R0Idx, predRm1Delta R D (.r0x i) (.r0y q) * predJ0Cocycle R D (.r0y q) 16 = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ zero_mul _
      rw [hLy, add_zero]
      have hLq : (∑ q : R0Idx, p1PredDelta R D i.1 q.1 * (-(predJ1Row R q 11 * p1V R (yQ R)))) +
          ((i.1.deg).negOnePow : ℤ) • (vAlg R).d (-(predJ1Row R i 11 * p1V R (yQ R))) =
          -((predJ1Cocycle R i 11 - predJ1 R i * p1V R (ar2 R) -
            ∑ b : Fin 12, predJ1Row R i b * (if 1 ≤ b.1 ∧ b.1 ≤ 10 then p1V R (tri2_0Out R b.1) else 0)) *
            p1V R (yQ R)) := by
        simp only [mul_neg, Finset.sum_neg_distrib, vd_neg, smul_neg, ← neg_add]
        congr 1
        rw [hmul_cl i (fun q ↦ predJ1Row R q 11) (p1V R (yQ R)) (predJ1_kQ_spec R) (VClosed0.ofC0 (c0_yQ R)).closed,
          predJ1_kQ_d R D i]
      have hLc : ∀ b : Fin 12,
          (∑ q : R0Idx, p1PredDelta R D i.1 q.1 * (predJ1Row R q b * p1V R (tri2Corr16 R b.1))) +
          ((i.1.deg).negOnePow : ℤ) • (vAlg R).d (predJ1Row R i b * p1V R (tri2Corr16 R b.1)) =
          (predJ1Cocycle R i b - predJ1 R i * p1V R (tri2_0In R b.1)) * p1V R (tri2Corr16 R b.1) -
            predJ1Row R i b * (vAlg R).d (p1V R (tri2Corr16 R b.1)) := fun b ↦ by
        by_cases hb : 1 ≤ b.1 ∧ b.1 ≤ 10
        · rw [hmul_m1 i (fun q ↦ predJ1Row R q b) (p1V R (tri2Corr16 R b.1))
            (fun l ↦ predJ1_k1_spec R l b hb.1 hb.2), predJ1_k1_d R D i b hb.1 hb.2]
        · have h0 : tri2Corr16 R b.1 = 0 := by rcases b with ⟨bn, hbn⟩; simp only [Fin.val_mk] at hb; interval_cases bn <;> first | rfl | omega
          simp [h0, p1V_zero, vd_zero]
      have hLqr : (∑ q : R0Idx, p1PredDelta R D i.1 q.1 * (if q.1 = .r0qr 1 then -eV R 7 else 0)) +
          ((i.1.deg).negOnePow : ℤ) • (vAlg R).d (if i.1 = .r0qr 1 then -eV R 7 else 0) =
          -p1PredDelta R D i.1 (.r0qr 1) := by
        rw [sum_r0Idx_single ⟨.r0qr 1, rfl⟩ _ (fun q hq ↦ by rw [ite_eq_right hq, mul_zero]),
          ite_eq_left rfl, mul_neg, (p1PredDelta_spec R D i.1 (.r0qr 1)).right]
        have : (vAlg R).d (if i.1 = .r0qr 1 then -eV R 7 else 0) = 0 := by
          split_ifs <;> first | (rw [vd_neg, eV_d, neg_zero]) | exact vd_zero R
        rw [this, smul_zero, add_zero]
      have hRr : ∑ j : R1Idx, pVal R (predYR R D) i.1 j.1 * predJ0Cocycle R D (.r0r j) 16 =
          pVal R (predYR R D) i.1 .r1qy * p1V R (xQ R) +
            pVal R (predYR R D) i.1 (.r1b 2) * (p1V R (at_ R) * D.inf.q1.h₇) := by
        rw [Finset.sum_eq_add ⟨.r1qy, rfl⟩ ⟨.r1b 2, rfl⟩ (by decide) (fun ⟨l, hl⟩ _ hne ↦ by
          have : predJ0Cocycle R D (.r0r ⟨l, hl⟩) 16 = 0 := by
            dsimp only [predJ0Cocycle]; cases l with
            | r1qy => exact absurd rfl hne.1
            | r1b k =>
              fin_cases k <;> first | rfl | exact absurd rfl hne.2
            | _ => rfl
          rw [this, mul_zero]) (by simp) (by simp)]
        rfl
      have hX_cancel : -(predJ1Cocycle R i 11 * p1V R (yQ R)) +
          (∑ b : Fin 12, predJ1Cocycle R i b * p1V R (tri2Corr16 R b.1)) +
          (-p1PredDelta R D i.1 (.r0qr 1)) +
          (pVal R (predYR R D) i.1 .r1qy * p1V R (xQ R) +
            pVal R (predYR R D) i.1 (.r1b 2) * (p1V R (at_ R) * D.inf.q1.h₇)) = 0 := by
        rw [show pVal R (predYR R D) i.1 .r1qy = pVal R (predYR R D) i.1 (⟨.r1qy, rfl⟩ : R1Idx).1 from rfl,
          show pVal R (predYR R D) i.1 (.r1b 2) = pVal R (predYR R D) i.1 (⟨.r1b 2, rfl⟩ : R1Idx).1 from rfl,
          pVal_predYR_r0_r1, pVal_predYR_r0_r1, hsum12]
        have ht4 : eV R 4 * p1V R (at_ R) = p1V R (at_ R) := (VSpec.ofC0 (c0_t R)).left
        have hx6 : eV R 6 * p1V R (xQ R) = p1V R (xQ R) := (VSpec.ofC0 (c0_xQ R)).left
        have hy6 : eV R 6 * p1V R (yQ R) = p1V R (yQ R) := (VSpec.ofC0 (c0_yQ R)).left
        rcases i with ⟨i, hi⟩
        cases i with
        | r0a k => fin_cases k <;> simp only [predJ1Cocycle, tri2Corr16, p1PredDelta, qR0R, predQ0,
            p1V_zero, p1V_mul, p1V_neg, mul_zero, zero_mul, mul_neg, neg_mul, neg_zero, neg_neg,
            add_zero, zero_add, sub_zero, ← mul_assoc, ht4, fin12_val, Fin.isValue, Fin.val_zero,
            Fin.val_one, Fin.val_two, Fin.val_mk, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk,
            Nat.reduceEqDiff, ↓reduceIte, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
            show (2 : Fin 3).succ = (3 : Fin 4) from rfl] <;> abel
        | r0b k => fin_cases k <;> simp only [predJ1Cocycle, tri2Corr16, p1PredDelta, qR0R, predQ1,
            p1V_zero, p1V_mul, p1V_neg, mul_zero, zero_mul, mul_neg, neg_mul, neg_zero, neg_neg,
            add_zero, zero_add, sub_zero, ← mul_assoc, ht4, fin12_val, Fin.isValue, Fin.val_zero,
            Fin.val_one, Fin.val_two, Fin.val_mk, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk,
            Nat.reduceEqDiff, ↓reduceIte, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
            show (2 : Fin 3).succ = (3 : Fin 4) from rfl] <;> abel
        | r0c k => fin_cases k <;> simp only [predJ1Cocycle, tri2Corr16, p1PredDelta, qR0R, predV,
            p1V_zero, p1V_mul, p1V_neg, mul_zero, zero_mul, mul_neg, neg_mul, neg_zero, neg_neg,
            add_zero, zero_add, sub_zero, ← mul_assoc, ht4, fin12_val, Fin.isValue, Fin.val_zero,
            Fin.val_one, Fin.val_two, Fin.val_mk, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk,
            Nat.reduceEqDiff, ↓reduceIte, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
            show (2 : Fin 3).succ = (3 : Fin 4) from rfl] <;> abel
        | r0q k => fin_cases k <;> simp only [predJ1Cocycle, tri2Corr16, p1PredDelta,
            p1V_zero, mul_zero, zero_mul, mul_neg, neg_mul, neg_zero, neg_neg, add_zero, zero_add,
            hx6, hy6, fin12_val, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk,
            Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk, Nat.reduceEqDiff, ↓reduceIte] <;> abel
        | r0qr k => fin_cases k <;> simp only [predJ1Cocycle, tri2Corr16, p1PredDelta,
            p1V_zero, mul_zero, zero_mul, neg_zero, add_zero, zero_add,
            fin12_val, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk,
            Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk, Nat.reduceEqDiff, ↓reduceIte]
        | _ => simp [PredIdx.vert] at hi
      have hCorr_sum : ∑ b : Fin 12, predJ1 R i * p1V R (tri2_0In R b.1) * p1V R (tri2Corr16 R b.1) =
          predJ1 R i * p1V R (tri2_1Corr2 R) := by
        simp_rw [mul_assoc, ← p1V_mul]
        rw [← Finset.mul_sum, show (∑ b : Fin 12, p1V R (tri2_0In R b.1 * tri2Corr16 R b.1)) =
            p1V R (∑ b : Fin 12, tri2_0In R b.1 * tri2Corr16 R b.1) from (map_sum (p1LocVHom R true).toAlgebraHom _ _).symm,
          tri2Corr16_sum]
      have hLtot : (∑ q : R0Idx, predRm1Delta R D (.r0x i) (.r0x q) * predJ0Cocycle R D (.r0x q) 16) +
          ((PredRm1Idx.r0x i).deg.negOnePow : ℤ) • (vAlg R).d (predJ0Cocycle R D (.r0x i) 16) =
          -(predJ1Cocycle R i 11 * p1V R (yQ R)) + predJ1 R i * p1V R (ar2 R) * p1V R (yQ R) +
          (∑ b : Fin 12, predJ1Row R i b * (if 1 ≤ b.1 ∧ b.1 ≤ 10 then p1V R (tri2_0Out R b.1) else 0) * p1V R (yQ R)) +
          (∑ b : Fin 12, predJ1Cocycle R i b * p1V R (tri2Corr16 R b.1)) -
          predJ1 R i * p1V R (tri2_1Corr2 R) -
          (∑ b : Fin 12, predJ1Row R i b * (vAlg R).d (p1V R (tri2Corr16 R b.1))) +
          (-p1PredDelta R D i.1 (.r0qr 1)) := by
        have hLswap : (∑ q : R0Idx, ∑ b : Fin 12, p1PredDelta R D i.1 q.1 * (predJ1Row R q b * p1V R (tri2Corr16 R b.1))) +
            (∑ b : Fin 12, ((i.1.deg).negOnePow : ℤ) • (vAlg R).d (predJ1Row R i b * p1V R (tri2Corr16 R b.1))) =
            ∑ b : Fin 12, ((predJ1Cocycle R i b - predJ1 R i * p1V R (tri2_0In R b.1)) * p1V R (tri2Corr16 R b.1) -
              predJ1Row R i b * (vAlg R).d (p1V R (tri2Corr16 R b.1))) := by
          rw [Finset.sum_comm, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun b _ ↦ hLc b
        change ((∑ q : R0Idx, p1PredDelta R D i.1 q.1 * (-(predJ1Row R q 11 * p1V R (yQ R)) +
              (∑ b : Fin 12, predJ1Row R q b * p1V R (tri2Corr16 R b.1)) +
              if q.1 = .r0qr 1 then -eV R 7 else 0))) +
            ((i.1.deg).negOnePow : ℤ) • (vAlg R).d (-(predJ1Row R i 11 * p1V R (yQ R)) +
              (∑ b : Fin 12, predJ1Row R i b * p1V R (tri2Corr16 R b.1)) +
              if i.1 = .r0qr 1 then -eV R 7 else 0) = _
        simp only [mul_add, Finset.sum_add_distrib, vd_add, smul_add, Finset.mul_sum, map_sum, Finset.smul_sum]
        rw [show ∀ a b c a' b' c' : (vAlg R).A, a + b + c + (a' + b' + c') = (a + a') + (b + b') + (c + c') from fun _ _ _ _ _ _ ↦ by abel,
          hLq, hLswap, hLqr]
        simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
        rw [hCorr_sum]; abel
      change ((∑ q : R0Idx, predRm1Delta R D (.r0x i) (.r0x q) * predJ0Cocycle R D (.r0x q) 16) +
          (∑ j : R1Idx, pVal R (predYR R D) i.1 j.1 * predJ0Cocycle R D (.r0r j) 16)) +
          ((PredRm1Idx.r0x i).deg.negOnePow : ℤ) • (vAlg R).d (predJ0Cocycle R D (.r0x i) 16) = _
      rw [add_right_comm, hLtot, hRr]
      rw [show -(predJ1Cocycle R i 11 * p1V R (yQ R)) + predJ1 R i * p1V R (ar2 R) * p1V R (yQ R) +
            (∑ b : Fin 12, predJ1Row R i b * (if 1 ≤ b.1 ∧ b.1 ≤ 10 then p1V R (tri2_0Out R b.1) else 0) * p1V R (yQ R)) +
            (∑ b : Fin 12, predJ1Cocycle R i b * p1V R (tri2Corr16 R b.1)) -
            predJ1 R i * p1V R (tri2_1Corr2 R) -
            (∑ b : Fin 12, predJ1Row R i b * (vAlg R).d (p1V R (tri2Corr16 R b.1))) +
            (-p1PredDelta R D i.1 (.r0qr 1)) +
            (pVal R (predYR R D) i.1 .r1qy * p1V R (xQ R) +
              pVal R (predYR R D) i.1 (.r1b 2) * (p1V R (at_ R) * D.inf.q1.h₇)) =
            (-(predJ1Cocycle R i 11 * p1V R (yQ R)) +
              (∑ b : Fin 12, predJ1Cocycle R i b * p1V R (tri2Corr16 R b.1)) +
              (-p1PredDelta R D i.1 (.r0qr 1)) +
              (pVal R (predYR R D) i.1 .r1qy * p1V R (xQ R) +
                pVal R (predYR R D) i.1 (.r1b 2) * (p1V R (at_ R) * D.inf.q1.h₇))) +
            (predJ1 R i * p1V R (ar2 R) * p1V R (yQ R) - predJ1 R i * p1V R (tri2_1Corr2 R)) +
            ∑ b : Fin 12, predJ1Row R i b * ((if 1 ≤ b.1 ∧ b.1 ≤ 10 then p1V R (tri2_0Out R b.1) else 0) * p1V R (yQ R) -
              (vAlg R).d (p1V R (tri2Corr16 R b.1))) by
              simp_rw [mul_sub, Finset.sum_sub_distrib, mul_assoc]; abel,
        hX_cancel, zero_add, hsum12, hsum17]
      simp_rw [hd_corr]
      simp only [predJ0Cocycle, tri2_1Del, tri2_0Out, tri2_1Out, p1V_zero, p1V_add, p1V_neg, p1V_mul,
        mul_zero, zero_mul, mul_add, mul_neg, neg_mul, neg_add, neg_neg, zero_add, add_zero,
        sub_zero, sub_sub_cancel, ↓reduceIte, fin12_val, fin17_val, Fin.isValue, Fin.val_zero,
        Fin.val_one, Fin.val_two, Fin.val_mk, Nat.reduceEqDiff, Nat.reduceLeDiff, and_self,
        and_false, false_and, mul_assoc]
      abel

set_option maxHeartbeats 800000 in
private lemma predJ0Cocycle_d_r0x_ne16 (i : R0Idx) (c : Fin 17) (hc16 : c ≠ 16) :
    (∑ q : PredRm1Idx, predRm1Delta R D (.r0x i) q * predJ0Cocycle R D q c) +
      (((PredRm1Idx.r0x i).deg).negOnePow : ℤ) • (vAlg R).d (predJ0Cocycle R D (.r0x i) c) =
    ∑ a : Fin 17, predJ0Cocycle R D (.r0x i) a * p1V R (tri2_1Del R a c) := by
      rw [sum_predRm1Idx]
      have hLy : ∑ q : R0Idx, predRm1Delta R D (.r0x i) (.r0y q) * predJ0Cocycle R D (.r0y q) c = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ zero_mul _
      rw [hLy, add_zero]
      have hRx : ∀ a : Fin 17, a ≠ 2 → c ≠ 16 → predJ0Cocycle R D (.r0x i) a * p1V R (tri2_1Del R a c) = 0 := by
        intro a ha2 hc16'
        have ha2' : a.1 ≠ 2 := fun h ↦ ha2 (Fin.ext h)
        have hc16'' : c.1 ≠ 16 := fun h ↦ hc16' (Fin.ext h)
        by_cases ha3 : 3 ≤ a.1 ∧ a.1 ≤ 15
        · rw [tri2_1Del_mid_zero R a c ha3 hc16'', p1V_zero, mul_zero]
        · by_cases ha16 : a.1 = 16
          · rw [tri2_1Del_row16_zero R a c ha16, p1V_zero, mul_zero]
          · have : predJ0Cocycle R D (.r0x i) a = 0 := by rcases a with ⟨an, han⟩; simp only [Fin.val_mk] at ha2' ha3 ha16; interval_cases an <;> simp only [predJ0Cocycle, Fin.val_mk] <;> first | exact absurd rfl ha2' | omega | rfl
            rw [this, zero_mul]
      have hStep : ∀ (b : Fin 12) (h1 : 1 ≤ b.1) (h2 : b.1 ≤ 10)
          (hr : ∑ j : R1Idx, pVal R (predYR R D) i.1 j.1 * predJ0Cocycle R D (.r0r j) c = -predJ1Cocycle R i b),
          (∑ q : R0Idx, p1PredDelta R D i.1 q.1 * predJ1Row R q b) +
          (∑ j : R1Idx, pVal R (predYR R D) i.1 j.1 * predJ0Cocycle R D (.r0r j) c) +
          ((i.1.deg).negOnePow : ℤ) • (vAlg R).d (predJ1Row R i b) =
          (-predJ1 R i) * p1V R (tri2_0In R b.1) := by
        intro b h1 h2 hr
        have hk := predJ1_k1_d R D i b h1 h2
        rw [hr, neg_mul]
        exact (fun {G : Type} [AddCommGroup G] {u v w z : G} (h : u + v = w - z) ↦
          (by rw [add_right_comm, h]; abel : u + -w + v = -z)) hk
      have hYr : ∀ (u : PredIdx) (hu : u.vert = 3) (b : Fin 12) (h1 : 1 ≤ b.1) (h2 : b.1 ≤ 10),
          (∀ l : R1Idx, predJ0Cocycle R D (.r0r l) c = if l.1 = u then -eV R 4 else 0) →
          pVal R (predYR R D) i.1 u = predJ1Cocycle R i b →
          ∑ j : R1Idx, pVal R (predYR R D) i.1 j.1 * predJ0Cocycle R D (.r0r j) c = -predJ1Cocycle R i b := by
        intro u hu b h1 h2 hc_eq hval
        rw [sum_r1Idx_single ⟨u, hu⟩ _ (fun j hj ↦ by rw [hc_eq j, ite_eq_right hj, mul_zero]),
          hc_eq ⟨u, hu⟩, ite_eq_left rfl, mul_neg, hval]
        congr 1
        have hs := predJ1Cocycle_spec R D i b
        have hv : p1VV R (.inl 7) b = 4 := by
          dsimp only [p1VV, p1TestsV, p1TestsU, p1TestTri2_0, mkP1Test]; split_ifs <;> first | rfl | omega
        exact hv ▸ hs.right
      have hYr_eq : ∀ (b : Fin 12) (u : PredIdx) (hu : u.vert = 3),
          (b = 1 ∧ u = .r1a 1 ∨ b = 2 ∧ u = .r1a 2 ∨ b = 5 ∧ u = .r1b 1 ∨ b = 6 ∧ u = .r1b 2 ∨
           b = 7 ∧ u = .r1c 1 ∨ b = 8 ∧ u = .r1c 2 ∨ b = 9 ∧ u = .r1c 3) →
          pVal R (predYR R D) i.1 u = predJ1Cocycle R i b := by
        rintro b u hu h; rw [show pVal R (predYR R D) i.1 u = pVal R (predYR R D) i.1 (⟨u, hu⟩ : R1Idx).1 from rfl,
          pVal_predYR_r0_r1]
        rcases i with ⟨i, hi⟩
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          cases i with
          | r0a k | r0b k | r0qr k => fin_cases k <;> rfl
          | r0c k | r0q k => fin_cases k <;> rfl
          | _ => simp [PredIdx.vert] at hi
      have hYr_z : ∀ (u : PredIdx) (hu : u.vert = 3),
          (u = .r1a 0 ∨ u = .r1b 0 ∨ u = .r1c 0) → pVal R (predYR R D) i.1 u = 0 := by
        intro u hu h; rw [show pVal R (predYR R D) i.1 u = pVal R (predYR R D) i.1 (⟨u, hu⟩ : R1Idx).1 from rfl,
          pVal_predYR_r0_r1]
        rcases i with ⟨i, hi⟩
        rcases h with rfl | rfl | rfl <;> cases i with
          | r0a k | r0b k | r0qr k => fin_cases k <;> rfl
          | r0c k | r0q k => fin_cases k <;> rfl
          | _ => simp [PredIdx.vert] at hi
      rw [Finset.sum_eq_single 2 (fun a _ ha ↦ hRx a ha hc16) (by simp)]
      rcases c with ⟨cn, hcn⟩
      have hc16' : cn ≠ 16 := fun h ↦ hc16 (Fin.ext h)
      have hz_x : ∀ (s : ℕ) (hs : s < 17), (s = 0 ∨ s = 1 ∨ s = 7) →
          (∑ q : R0Idx, predRm1Delta R D (.r0x i) (.r0x q) * predJ0Cocycle R D (.r0x q) ⟨s, hs⟩) +
          (∑ j : R1Idx, predRm1Delta R D (.r0x i) (.r0r j) * predJ0Cocycle R D (.r0r j) ⟨s, hs⟩) +
          ((PredRm1Idx.r0x i).deg.negOnePow : ℤ) • (vAlg R).d (predJ0Cocycle R D (.r0x i) ⟨s, hs⟩) =
          predJ0Cocycle R D (.r0x i) 2 * p1V R (tri2_1Del R 2 ⟨s, hs⟩) := fun s hs h ↦ by
        rcases h with rfl | rfl | rfl <;>
          simp [predJ0Cocycle, tri2_1Del, tri2_1In2, p1V_zero, vd_zero]
      interval_cases cn
      · exact hz_x 0 (by decide) (Or.inl rfl)
      · exact hz_x 1 (by decide) (Or.inr (Or.inl rfl))
      · change (∑ q : R0Idx, p1PredDelta R D i.1 q.1 * (-predJ1 R q)) + (∑ j : R1Idx, _ * 0) +
          ((i.1.deg).negOnePow : ℤ) • (vAlg R).d (-predJ1 R i) = (-predJ1 R i) * p1V R 0
        simp only [mul_zero, Finset.sum_const_zero, add_zero, mul_neg, Finset.sum_neg_distrib, vd_neg, smul_neg, p1V_zero, ← neg_add, neg_eq_zero]
        exact predJ1_d R D i
      · have : ∑ j : R1Idx, pVal R (predYR R D) i.1 j.1 * (if j.1 = .r1a 0 then -eV R 4 else 0) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by split_ifs with hj <;> first | (rw [hj, hYr_z _ rfl (Or.inl rfl), zero_mul]) | exact mul_zero _
        change (∑ q : R0Idx, _ * 0) + (∑ j : R1Idx, pVal R (predYR R D) i.1 j.1 * (if j.1 = .r1a 0 then -eV R 4 else 0)) + _ • (vAlg R).d 0 = _ * p1V R 0
        rw [this]; simp [vd_zero, p1V_zero]
      · exact (hStep 1 (by decide) (by decide) (hYr (.r1a 1) rfl 1 (by decide) (by decide) (fun _ ↦ rfl) (hYr_eq 1 _ rfl (by simp)))).trans (by simp only [predJ0Cocycle, tri2_1Del, tri2_1In2, tri2_0In, Fin.val_mk, Fin.val_zero, Fin.val_one, Fin.val_two, fin12_val, fin17_val, Nat.reduceEqDiff, Nat.reduceLeDiff, and_self, and_false, false_and, ↓reduceIte, neg_mul, mul_neg, neg_neg, p1V_neg])
      · exact (hStep 2 (by decide) (by decide) (hYr (.r1a 2) rfl 2 (by decide) (by decide) (fun _ ↦ rfl) (hYr_eq 2 _ rfl (by simp)))).trans (by simp only [predJ0Cocycle, tri2_1Del, tri2_1In2, tri2_0In, Fin.val_mk, Fin.val_zero, Fin.val_one, Fin.val_two, fin12_val, fin17_val, Nat.reduceEqDiff, Nat.reduceLeDiff, and_self, and_false, false_and, ↓reduceIte, neg_mul, mul_neg, neg_neg, p1V_neg])
      · have h0 : predJ1Cocycle R i 3 = 0 := by rcases i with ⟨i, hi⟩; cases i with | r0a k | r0b k | r0qr k => (fin_cases k <;> rfl) | r0c k | r0q k => (fin_cases k <;> rfl) | _ => simp [PredIdx.vert] at hi
        exact (hStep 3 (by decide) (by decide) (by rw [h0, neg_zero]; exact Finset.sum_eq_zero fun _ _ ↦ mul_zero _)).trans (by simp only [predJ0Cocycle, tri2_1Del, tri2_1In2, tri2_0In, Fin.val_mk, Fin.val_zero, Fin.val_one, Fin.val_two, fin12_val, fin17_val, Nat.reduceEqDiff, Nat.reduceLeDiff, and_self, and_false, false_and, ↓reduceIte, neg_mul, mul_neg, neg_neg, p1V_neg])
      · exact hz_x 7 (by decide) (Or.inr (Or.inr rfl))
      · have h0 : predJ1Cocycle R i 4 = 0 := by rcases i with ⟨i, hi⟩; cases i with | r0a k | r0b k | r0qr k => (fin_cases k <;> rfl) | r0c k | r0q k => (fin_cases k <;> rfl) | _ => simp [PredIdx.vert] at hi
        exact (hStep 4 (by decide) (by decide) (hYr (.r1b 0) rfl 4 (by decide) (by decide) (fun _ ↦ rfl) (by rw [h0]; exact hYr_z _ rfl (Or.inr (Or.inl rfl))))).trans (by simp only [predJ0Cocycle, tri2_1Del, tri2_1In2, tri2_0In, Fin.val_mk, Fin.val_zero, Fin.val_one, Fin.val_two, fin12_val, fin17_val, Nat.reduceEqDiff, Nat.reduceLeDiff, and_self, and_false, false_and, ↓reduceIte, neg_mul, mul_neg, neg_neg, p1V_neg])
      · exact (hStep 5 (by decide) (by decide) (hYr (.r1b 1) rfl 5 (by decide) (by decide) (fun _ ↦ rfl) (hYr_eq 5 _ rfl (by simp)))).trans (by simp only [predJ0Cocycle, tri2_1Del, tri2_1In2, tri2_0In, Fin.val_mk, Fin.val_zero, Fin.val_one, Fin.val_two, fin12_val, fin17_val, Nat.reduceEqDiff, Nat.reduceLeDiff, and_self, and_false, false_and, ↓reduceIte, neg_mul, mul_neg, neg_neg, p1V_neg])
      · exact (hStep 6 (by decide) (by decide) (hYr (.r1b 2) rfl 6 (by decide) (by decide) (fun _ ↦ rfl) (hYr_eq 6 _ rfl (by simp)))).trans (by simp only [predJ0Cocycle, tri2_1Del, tri2_1In2, tri2_0In, Fin.val_mk, Fin.val_zero, Fin.val_one, Fin.val_two, fin12_val, fin17_val, Nat.reduceEqDiff, Nat.reduceLeDiff, and_self, and_false, false_and, ↓reduceIte, neg_mul, mul_neg, neg_neg, p1V_neg])
      · have : ∑ j : R1Idx, pVal R (predYR R D) i.1 j.1 * (if j.1 = .r1c 0 then -eV R 4 else 0) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by split_ifs with hj <;> first | (rw [hj, hYr_z _ rfl (Or.inr (Or.inr rfl)), zero_mul]) | exact mul_zero _
        change (∑ q : R0Idx, _ * 0) + (∑ j : R1Idx, pVal R (predYR R D) i.1 j.1 * (if j.1 = .r1c 0 then -eV R 4 else 0)) + _ • (vAlg R).d 0 = _ * p1V R 0
        rw [this]; simp [vd_zero, p1V_zero]
      · exact (hStep 7 (by decide) (by decide) (hYr (.r1c 1) rfl 7 (by decide) (by decide) (fun _ ↦ rfl) (hYr_eq 7 _ rfl (by simp)))).trans (by simp only [predJ0Cocycle, tri2_1Del, tri2_1In2, tri2_0In, Fin.val_mk, Fin.val_zero, Fin.val_one, Fin.val_two, fin12_val, fin17_val, Nat.reduceEqDiff, Nat.reduceLeDiff, and_self, and_false, false_and, ↓reduceIte, neg_mul, mul_neg, neg_neg, p1V_neg])
      · exact (hStep 8 (by decide) (by decide) (hYr (.r1c 2) rfl 8 (by decide) (by decide) (fun _ ↦ rfl) (hYr_eq 8 _ rfl (by simp)))).trans (by simp only [predJ0Cocycle, tri2_1Del, tri2_1In2, tri2_0In, Fin.val_mk, Fin.val_zero, Fin.val_one, Fin.val_two, fin12_val, fin17_val, Nat.reduceEqDiff, Nat.reduceLeDiff, and_self, and_false, false_and, ↓reduceIte, neg_mul, mul_neg, neg_neg, p1V_neg])
      · exact (hStep 9 (by decide) (by decide) (hYr (.r1c 3) rfl 9 (by decide) (by decide) (fun _ ↦ rfl) (hYr_eq 9 _ rfl (by simp)))).trans (by simp only [predJ0Cocycle, tri2_1Del, tri2_1In2, tri2_0In, Fin.val_mk, Fin.val_zero, Fin.val_one, Fin.val_two, fin12_val, fin17_val, Nat.reduceEqDiff, Nat.reduceLeDiff, and_self, and_false, false_and, ↓reduceIte, neg_mul, mul_neg, neg_neg, p1V_neg])
      · have h0 : predJ1Cocycle R i 10 = 0 := by rcases i with ⟨i, hi⟩; cases i with | r0a k | r0b k | r0qr k => (fin_cases k <;> rfl) | r0c k | r0q k => (fin_cases k <;> rfl) | _ => simp [PredIdx.vert] at hi
        exact (hStep 10 (by decide) (by decide) (by rw [h0, neg_zero]; exact Finset.sum_eq_zero fun _ _ ↦ mul_zero _)).trans (by simp only [predJ0Cocycle, tri2_1Del, tri2_1In2, tri2_0In, Fin.val_mk, Fin.val_zero, Fin.val_one, Fin.val_two, fin12_val, fin17_val, Nat.reduceEqDiff, Nat.reduceLeDiff, and_self, and_false, false_and, ↓reduceIte, neg_mul, mul_neg, neg_neg, p1V_neg])
      · exact absurd rfl hc16'

lemma predJ0Cocycle_d (p : PredRm1Idx) (c : Fin 17) :
    (∑ q : PredRm1Idx, (predRm1Data R D).δ p q * predJ0Cocycle R D q c) +
      (((predRm1Data R D).deg p).negOnePow : ℤ) • (vAlg R).d (predJ0Cocycle R D p c) =
      ((0 : ℤ).negOnePow : ℤ) • ∑ a : Fin 17, predJ0Cocycle R D p a *
        p1VDrinDelta R (.inl 8) a c := by
  rw [show ((0 : ℤ).negOnePow : ℤ) = 1 from rfl, one_zsmul]
  cases p with
  | r0r j => exact predJ0Cocycle_d_r0r R D j c
  | r0y i => exact predJ0Cocycle_d_r0y R D i c
  | r0x i =>
    by_cases hc : c = 16
    · subst hc; exact predJ0Cocycle_d_r0x_16 R D i
    · exact predJ0Cocycle_d_r0x_ne16 R D i c hc

/-- The explicit `Tri2_1` row contraction on `R̃(-1)₀` (`j₀ := predJ0Row p 0`, `jY := predJ0Row p 1`,
`jX := predJ0Row p 2`, `k₀ := predJ0Row p (3..15)`, `kQ₀ := predJ0Row p 16`). -/
def predJ0Row (p : PredRm1Idx) (b : Fin 17) : (vAlg R).A :=
  drinRowContract R (.inl 8) (predJ0Cocycle R D) p b

lemma predJ0Row_spec (p : PredRm1Idx) (b : Fin 17) :
    VSpec R p.base (p1VV R (.inl 8) b)
      (0 - 1 + p1VDeg R (.inl 8) b - p.deg) (predJ0Row R D p b) :=
  drinRowContract_spec (k := .inl 8) (predJ0Cocycle_spec R D) p b

/-- Degree-`0` chain map `j₀ : R̃(-1)₀ → R₀`. -/
def predJ0 (p : PredRm1Idx) : (vAlg R).A := predJ0Row R D p 0

/-- Degree-`-1` homotopy `jY : R̃(-1)₀ → R₁` (`j₀ * yR + d(jY) = (0, j₁, 0)`). -/
def predJY (p : PredRm1Idx) : (vAlg R).A := predJ0Row R D p 1

/-- Degree-`-1` homotopy `jX : R̃(-1)₀ → R₁` (`j₀ * (-xR) + d(jX) = (-j₁, 0, 0)`). -/
def predJX (p : PredRm1Idx) : (vAlg R).A := predJ0Row R D p 2

lemma predJ0_spec (p : PredRm1Idx) : VSpec R p.base 2 (-p.deg) (predJ0 R D p) :=
  (predJ0Row_spec R D p 0).cast_deg (by change 0 - 1 + 1 - p.deg = -p.deg; omega)

lemma predJY_spec (p : PredRm1Idx) : VSpec R p.base 3 (-1 - p.deg) (predJY R D p) :=
  (predJ0Row_spec R D p 1).cast_deg (by change 0 - 1 + 0 - p.deg = -1 - p.deg; omega)

lemma predJX_spec (p : PredRm1Idx) : VSpec R p.base 3 (-1 - p.deg) (predJX R D p) :=
  (predJ0Row_spec R D p 2).cast_deg (by change 0 - 1 + 0 - p.deg = -1 - p.deg; omega)

lemma predJ0_d (p : PredRm1Idx) :
    (∑ q : PredRm1Idx, predRm1Delta R D p q * predJ0 R D q) +
      ((p.deg).negOnePow : ℤ) • (vAlg R).d (predJ0 R D p) = 0 := by
  have h := drinRowContract_eq (k := .inl 8) (predJ0Cocycle_spec R D) (predJ0Cocycle_d R D) p ⟨0, by change 0 < 17; decide⟩
  have hx0 : predJ0Cocycle R D p 0 = 0 := by cases p <;> rfl
  have hs0 : ∑ c : Fin 17, predJ0Row R D p c * p1V R (tri2_1Del (withPin := true) R c 0) = 0 :=
    Finset.sum_eq_zero fun c _ ↦ by
      rw [tri2_1Del_col0_zero R c, p1V_zero, mul_zero]
  change predJ0Cocycle R D p 0 = (∑ c : Fin 17, predJ0Row R D p c * p1V R (tri2_1Del (withPin := true) R c 0)) +
    ((0 : ℤ).negOnePow : ℤ) • _ at h
  rw [hx0, hs0, zero_add, show ((0 : ℤ).negOnePow : ℤ) = 1 from rfl, one_zsmul] at h
  exact h.symm

lemma predJY_d (p : PredRm1Idx) :
    (∑ q : PredRm1Idx, predRm1Delta R D p q * predJY R D q) +
      ((p.deg).negOnePow : ℤ) • (vAlg R).d (predJY R D p) =
      (match p with | .r0y i => predJ1 R i | _ => 0) - predJ0 R D p * p1V R (yR R) := by
  have hx : predJ0Cocycle R D p 1 = (match p with | .r0y i => predJ1 R i | _ => 0) := by cases p <;> rfl
  have h : predJ0Cocycle R D p 1 =
      (∑ c : Fin 17, predJ0Row R D p c * p1V R (tri2_1Del (withPin := true) R c 1)) +
      ((0 : ℤ).negOnePow : ℤ) • ((∑ q : PredRm1Idx, predRm1Delta R D p q * predJY R D q) +
        ((p.deg).negOnePow : ℤ) • (vAlg R).d (predJY R D p)) :=
    drinRowContract_eq (k := .inl 8) (predJ0Cocycle_spec R D) (predJ0Cocycle_d R D) p ⟨1, show 1 < 17 by decide⟩
  have hs : ∑ c : Fin 17, predJ0Row R D p c * p1V R (tri2_1Del (withPin := true) R c 1) = predJ0 R D p * p1V R (yR R) := by
    rw [Finset.sum_eq_single 0 (fun c _ hc ↦ by
      have hc0 : c.1 ≠ 0 := fun h' ↦ hc (Fin.ext h')
      rw [show tri2_1Del (withPin := true) R c 1 = 0 by unfold tri2_1Del; simp [hc0], p1V_zero, mul_zero]) (by simp)]
    rfl
  rw [hx, hs, show ((0 : ℤ).negOnePow : ℤ) = 1 from rfl, one_zsmul] at h
  exact eq_sub_of_add_eq' h.symm

lemma predJX_d (p : PredRm1Idx) :
    (∑ q : PredRm1Idx, predRm1Delta R D p q * predJX R D q) +
      ((p.deg).negOnePow : ℤ) • (vAlg R).d (predJX R D p) =
      (match p with | .r0x i => -predJ1 R i | _ => 0) + predJ0 R D p * p1V R (xR R) := by
  have hx : predJ0Cocycle R D p 2 = (match p with | .r0x i => -predJ1 R i | _ => 0) := by cases p <;> rfl
  have h : predJ0Cocycle R D p 2 =
      (∑ c : Fin 17, predJ0Row R D p c * p1V R (tri2_1Del (withPin := true) R c 2)) +
      ((0 : ℤ).negOnePow : ℤ) • ((∑ q : PredRm1Idx, predRm1Delta R D p q * predJX R D q) +
        ((p.deg).negOnePow : ℤ) • (vAlg R).d (predJX R D p)) :=
    drinRowContract_eq (k := .inl 8) (predJ0Cocycle_spec R D) (predJ0Cocycle_d R D) p ⟨2, show 2 < 17 by decide⟩
  have hs : ∑ c : Fin 17, predJ0Row R D p c * p1V R (tri2_1Del (withPin := true) R c 2) = -(predJ0 R D p * p1V R (xR R)) := by
    rw [Finset.sum_eq_single 0 (fun c _ hc ↦ by
      have hc0 : c.1 ≠ 0 := fun h' ↦ hc (Fin.ext h')
      rw [show tri2_1Del (withPin := true) R c 2 = 0 by unfold tri2_1Del; simp [hc0], p1V_zero, mul_zero]) (by simp)]
    change predJ0 R D p * p1V R (-xR R) = _; rw [p1V_neg, mul_neg]
  rw [hx, hs, show ((0 : ℤ).negOnePow : ℤ) = 1 from rfl, one_zsmul] at h
  exact (eq_sub_of_add_eq' h.symm).trans (sub_neg_eq_add _ _)

end PredRm1

end IntegralARC.ProjectiveLine
