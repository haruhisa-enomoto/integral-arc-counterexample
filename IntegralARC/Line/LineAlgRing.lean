module

public import IntegralARC.Line.LineAlgDef

/-! # Ring and `Algebra R` structure on `LineAlg T d`

Under `[IsSupportedIn T d]`, this file proves associativity of `LineAlg.mul`, equips
`LineAlg T d` with `Ring` and `Algebra R` instances, and defines the layer idempotents
`idem i`, pure arrows `pureElem i j a`, and differential arrows `diffElem i j b` together
with their basic multiplication formulas. -/

@[expose] public noncomputable section

namespace IntegralARC.Line

open scoped BigOperators

universe u

variable {R : Type u} [CommRing R] {T : DifferentialGradedAlgebra.{u, u} R} {d : ℕ}

namespace LineAlg

section AssocHelpers

lemma d_mul_d_of_mem {m n : ℤ} {a b : T.A} (ha : a ∈ T.grading m) (hb : b ∈ T.grading n) :
    T.d (a * T.d b) = T.d a * T.d b := by
  have h := T.leibniz m (n + 1) a (T.d b) ha (T.d_mem n b hb)
  simpa [d_d] using h

lemma d_d_mul_of_mem {m n : ℤ} {a b : T.A} (ha : a ∈ T.grading m) (hb : b ∈ T.grading n) :
    T.d (T.d a * b) = ((m + 1).negOnePow : ℤ) • (T.d a * T.d b) := by
  have h := T.leibniz (m + 1) n (T.d a) b (T.d_mem m a ha) hb
  simpa [d_d] using h

lemma d_mul_of_d_left_zero {m n : ℤ} {a b : T.A} (ha : a ∈ T.grading m) (hb : b ∈ T.grading n)
    (hda : T.d a = 0) : T.d (a * b) = (m.negOnePow : ℤ) • (a * T.d b) := by
  have h := T.leibniz m n a b ha hb
  simpa [hda] using h

lemma d_mul_eq_neg_mul_d_of_mul_zero {m n : ℤ} {a b : T.A}
    (ha : a ∈ T.grading m) (hb : b ∈ T.grading n) (hab : a * b = 0) :
    T.d a * b = -((m.negOnePow : ℤ) • (a * T.d b)) := by
  have h := T.leibniz m n a b ha hb
  rw [hab, map_zero] at h
  exact eq_neg_of_add_eq_zero_left h.symm

lemma pVal_mul_qVal_mem (z y : LineAlg T d) (k j : Fin d) :
    z.pVal k.succ 0 * y.qVal j k ∈ T.grading (-((j.val : ℤ) + 1)) := by
  have hz : z.pVal k.succ 0 ∈ T.grading (0 - ((k.val : ℤ) + 1)) := by
    simpa [pVal] using (z.pure k.succ 0).2
  have hy : y.qVal j k ∈ T.grading ((k.val : ℤ) - (j.val : ℤ)) := (y.diff j k).2
  have h := SetLike.mul_mem_graded hz hy
  convert h using 2
  ring

lemma d_mul_pVal_castSucc (x y : LineAlg T d) (i : Fin (d + 1)) (k : Fin d) :
    T.d ((mul x y).pVal i k.castSucc) =
      (∑ j : Fin (d + 1), T.d (y.pVal j k.castSucc) * x.pVal i j)
      + (∑ j : Fin (d + 1), (((k.val : ℤ) - (j.val : ℤ)).negOnePow : ℤ) •
          (y.pVal j k.castSucc * T.d (x.pVal i j)))
      - (if hk : 0 < k.val then
          ∑ j : Fin d, sgn j.val • (T.d (y.qVal j ⟨k.val - 1, by omega⟩) * T.d (x.pVal i j.castSucc))
        else 0) := by
  rw [mul_pVal, map_add, map_sub, map_sum]
  have hterm3 : T.d (if hli : k.castSucc.val = 0 ∧ i.val < d then
      ∑ j : Fin d, T.d (y.pVal j.succ 0 * x.qVal ⟨i.val, hli.2⟩ j) else 0) = 0 := by
    split_ifs with hli
    · rw [map_sum]
      exact Finset.sum_eq_zero fun j _ ↦ d_d _
    · exact map_zero T.d
  rw [hterm3, add_zero]
  have hterm1 : (∑ j : Fin (d + 1), T.d (y.pVal j k.castSucc * x.pVal i j)) =
      (∑ j : Fin (d + 1), T.d (y.pVal j k.castSucc) * x.pVal i j) +
      (∑ j : Fin (d + 1), (((k.val : ℤ) - (j.val : ℤ)).negOnePow : ℤ) •
        (y.pVal j k.castSucc * T.d (x.pVal i j))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simpa [pVal] using T.leibniz ((k.val : ℤ) - (j.val : ℤ)) ((j.val : ℤ) - (i.val : ℤ))
      (y.pVal j k.castSucc) (x.pVal i j) (y.pure j k.castSucc).2 (x.pure i j).2
  have hterm2 : T.d (if hl : 0 < k.castSucc.val then
      ∑ j : Fin d, sgn j.val • (y.qVal j ⟨k.castSucc.val - 1, by omega⟩ * T.d (x.pVal i j.castSucc))
      else 0) =
      if hk : 0 < k.val then
        ∑ j : Fin d, sgn j.val • (T.d (y.qVal j ⟨k.val - 1, by omega⟩) * T.d (x.pVal i j.castSucc))
      else 0 := by
    simp only [Fin.val_castSucc]
    split_ifs with hk
    · rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_zsmul]
      congr 1
      exact d_mul_d_of_mem (y.diff j ⟨k.val - 1, by omega⟩).2 (x.pure i j.castSucc).2
    · exact map_zero T.d
  rw [hterm1, hterm2]

lemma mul_assoc_pVal_succ [IsSupportedIn T d] (x y z : LineAlg T d)
    (i : Fin (d + 1)) (r : Fin d) :
    (mul (mul x y) z).pVal i r.succ = (mul x (mul y z)).pVal i r.succ := by
  rw [mul_pVal_succ, mul_pVal_succ]
  -- Expand LHS term 1 (split k = 0 and k = k'.succ)
  have hL1 : (∑ k : Fin (d + 1), z.pVal k r.succ * (mul x y).pVal i k) =
      (∑ k : Fin d, ∑ j : Fin (d + 1), z.pVal k.succ r.succ * (y.pVal j k.succ * x.pVal i j))
      - (∑ k : Fin d, ∑ j : Fin d, sgn j.val •
          (z.pVal k.succ r.succ * (y.qVal j k * T.d (x.pVal i j.castSucc)))) := by
    rw [Fin.sum_univ_succ, pVal_zero_succ_eq_zero, zero_mul, zero_add]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pVal_succ, mul_sub, Finset.mul_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_smul_comm]
  -- Expand LHS term 2 using d_mul_pVal_castSucc
  have hL2 : (∑ k : Fin d, sgn k.val • (z.qVal k r * T.d ((mul x y).pVal i k.castSucc))) =
      (∑ k : Fin d, ∑ j : Fin (d + 1), sgn k.val •
          (z.qVal k r * (T.d (y.pVal j k.castSucc) * x.pVal i j)))
      + (∑ k : Fin d, ∑ j : Fin d, sgn j.val •
          (z.qVal k r * (y.pVal j.castSucc k.castSucc * T.d (x.pVal i j.castSucc))))
      - (∑ k : Fin d, if hk : 0 < k.val then
          ∑ j : Fin d, (sgn k.val * sgn j.val) •
            (z.qVal k r * (T.d (y.qVal j ⟨k.val - 1, by omega⟩) * T.d (x.pVal i j.castSucc)))
        else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [d_mul_pVal_castSucc, mul_sub, mul_add, smul_sub, smul_add]
    congr 1
    · congr 1
      · rw [Finset.mul_sum, Finset.smul_sum]
      · rw [Fin.sum_univ_castSucc, d_pVal_last_eq_zero, mul_zero, smul_zero, add_zero,
          Finset.mul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_smul_comm, ← mul_smul]
        congr 1
        exact sgn_mul_negOnePow_sub k.val j.val
    · split_ifs with hk
      · rw [Finset.mul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_smul_comm, ← mul_smul]
      · simp
  -- Expand RHS term 1
  have hR1 : (∑ j : Fin (d + 1), (mul y z).pVal j r.succ * x.pVal i j) =
      (∑ j : Fin (d + 1), ∑ k : Fin d, (z.pVal k.succ r.succ * y.pVal j k.succ) * x.pVal i j)
      - (∑ j : Fin (d + 1), ∑ k : Fin d, sgn k.val •
          ((z.qVal k r * T.d (y.pVal j k.castSucc)) * x.pVal i j)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_pVal_succ, sub_mul, Fin.sum_univ_succ, pVal_zero_succ_eq_zero, zero_mul, zero_add,
      Finset.sum_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_mul_assoc]
  -- Expand RHS term 2
  have hR2 : (∑ j : Fin d, sgn j.val • ((mul y z).qVal j r * T.d (x.pVal i j.castSucc))) =
      (∑ j : Fin d, ∑ k : Fin d, sgn j.val •
          ((z.pVal k.succ r.succ * y.qVal j k) * T.d (x.pVal i j.castSucc)))
      + (∑ j : Fin d, ∑ k : Fin d, sgn j.val •
          ((z.qVal k r * y.pVal j.castSucc k.castSucc) * T.d (x.pVal i j.castSucc)))
      - (∑ j : Fin d, ∑ k : Fin d, if hk : 0 < k.val then
          (sgn j.val * sgn k.val) •
            ((z.qVal k r * T.d (y.qVal j ⟨k.val - 1, by omega⟩)) * T.d (x.pVal i j.castSucc))
        else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_qVal, sub_mul, add_mul, smul_sub, smul_add,
      Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
      Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hk
    · rw [smul_mul_assoc, ← mul_smul]
    · simp
  rw [hL1, hL2, hR1, hR2]
  have e1 : (∑ k : Fin d, ∑ j : Fin (d + 1), z.pVal k.succ r.succ * (y.pVal j k.succ * x.pVal i j)) =
      ∑ j : Fin (d + 1), ∑ k : Fin d, (z.pVal k.succ r.succ * y.pVal j k.succ) * x.pVal i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ (mul_assoc _ _ _).symm
  have e2 : (∑ k : Fin d, ∑ j : Fin d, sgn j.val •
        (z.pVal k.succ r.succ * (y.qVal j k * T.d (x.pVal i j.castSucc)))) =
      ∑ j : Fin d, ∑ k : Fin d, sgn j.val •
        ((z.pVal k.succ r.succ * y.qVal j k) * T.d (x.pVal i j.castSucc)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by rw [mul_assoc]
  have e3 : (∑ k : Fin d, ∑ j : Fin (d + 1), sgn k.val •
        (z.qVal k r * (T.d (y.pVal j k.castSucc) * x.pVal i j))) =
      ∑ j : Fin (d + 1), ∑ k : Fin d, sgn k.val •
        ((z.qVal k r * T.d (y.pVal j k.castSucc)) * x.pVal i j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by rw [mul_assoc]
  have e4 : (∑ k : Fin d, ∑ j : Fin d, sgn j.val •
        (z.qVal k r * (y.pVal j.castSucc k.castSucc * T.d (x.pVal i j.castSucc)))) =
      ∑ j : Fin d, ∑ k : Fin d, sgn j.val •
        ((z.qVal k r * y.pVal j.castSucc k.castSucc) * T.d (x.pVal i j.castSucc)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by rw [mul_assoc]
  have e5 : (∑ k : Fin d, if hk : 0 < k.val then
        ∑ j : Fin d, (sgn k.val * sgn j.val) •
          (z.qVal k r * (T.d (y.qVal j ⟨k.val - 1, by omega⟩) * T.d (x.pVal i j.castSucc)))
        else 0) =
      ∑ j : Fin d, ∑ k : Fin d, if hk : 0 < k.val then
        (sgn j.val * sgn k.val) •
          ((z.qVal k r * T.d (y.qVal j ⟨k.val - 1, by omega⟩)) * T.d (x.pVal i j.castSucc))
        else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hk
    · refine Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm (sgn k.val) (sgn j.val), mul_assoc]
    · simp
  rw [e1, e2, e3, e4, e5]
  abel

lemma mul_assoc_pVal_zero_last [IsSupportedIn T d] (x y z : LineAlg T d) :
    (mul (mul x y) z).pVal (Fin.last d) 0 = (mul x (mul y z)).pVal (Fin.last d) 0 := by
  rw [mul_pVal_zero_last, mul_pVal_zero_last]
  -- LHS: split k = 0 and k = k'.succ
  have hL : (∑ k : Fin (d + 1), z.pVal k 0 * (mul x y).pVal (Fin.last d) k) =
      (∑ k : Fin (d + 1), ∑ j : Fin (d + 1), z.pVal k 0 * (y.pVal j k * x.pVal (Fin.last d) j))
      - (∑ k : Fin d, ∑ j : Fin d, sgn j.val •
          (z.pVal k.succ 0 * (y.qVal j k * T.d (x.pVal (Fin.last d) j.castSucc)))) := by
    rw [Fin.sum_univ_succ, mul_pVal_zero_last, Finset.mul_sum]
    conv_rhs => rw [Fin.sum_univ_succ]
    have hsucc : (∑ k : Fin d, z.pVal k.succ 0 * (mul x y).pVal (Fin.last d) k.succ) =
        (∑ k : Fin d, ∑ j : Fin (d + 1), z.pVal k.succ 0 * (y.pVal j k.succ * x.pVal (Fin.last d) j))
        - (∑ k : Fin d, ∑ j : Fin d, sgn j.val •
            (z.pVal k.succ 0 * (y.qVal j k * T.d (x.pVal (Fin.last d) j.castSucc)))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_pVal_succ, mul_sub, Finset.mul_sum, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_smul_comm]
    rw [hsucc]
    abel
  -- RHS: split j = j'.castSucc and j = Fin.last d
  have hR : (∑ j : Fin (d + 1), (mul y z).pVal j 0 * x.pVal (Fin.last d) j) =
      (∑ j : Fin (d + 1), ∑ k : Fin (d + 1), (z.pVal k 0 * y.pVal j k) * x.pVal (Fin.last d) j)
      + (∑ j : Fin d, ∑ k : Fin d,
          T.d (z.pVal k.succ 0 * y.qVal j k) * x.pVal (Fin.last d) j.castSucc) := by
    rw [Fin.sum_univ_castSucc, mul_pVal_zero_last, Finset.sum_mul]
    conv_rhs => rw [Fin.sum_univ_castSucc]
    have hcast : (∑ j : Fin d, (mul y z).pVal j.castSucc 0 * x.pVal (Fin.last d) j.castSucc) =
        (∑ j : Fin d, ∑ k : Fin (d + 1),
            (z.pVal k 0 * y.pVal j.castSucc k) * x.pVal (Fin.last d) j.castSucc)
        + (∑ j : Fin d, ∑ k : Fin d,
            T.d (z.pVal k.succ 0 * y.qVal j k) * x.pVal (Fin.last d) j.castSucc) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_pVal_zero_castSucc, add_mul, Finset.sum_mul, Finset.sum_mul]
    rw [hcast]
    abel
  rw [hL, hR]
  have e1 : (∑ k : Fin (d + 1), ∑ j : Fin (d + 1),
        z.pVal k 0 * (y.pVal j k * x.pVal (Fin.last d) j)) =
      ∑ j : Fin (d + 1), ∑ k : Fin (d + 1),
        (z.pVal k 0 * y.pVal j k) * x.pVal (Fin.last d) j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ (mul_assoc _ _ _).symm
  have e2 : -(∑ k : Fin d, ∑ j : Fin d, sgn j.val •
        (z.pVal k.succ 0 * (y.qVal j k * T.d (x.pVal (Fin.last d) j.castSucc)))) =
      ∑ j : Fin d, ∑ k : Fin d,
        T.d (z.pVal k.succ 0 * y.qVal j k) * x.pVal (Fin.last d) j.castSucc := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmem1 := pVal_mul_qVal_mem z y k j
    have hmem2 : x.pVal (Fin.last d) j.castSucc ∈ T.grading ((j.val : ℤ) - (d : ℤ)) := by
      simp
    have hzero : (z.pVal k.succ 0 * y.qVal j k) * x.pVal (Fin.last d) j.castSucc = 0 := by
      apply IsSupportedIn.eq_zero_of_lt (d := d) (n := -((d : ℤ) + 1)) (by omega)
      have hprod := SetLike.mul_mem_graded hmem1 hmem2
      convert hprod using 2
      ring
    have hleib := d_mul_eq_neg_mul_d_of_mul_zero hmem1 hmem2 hzero
    rw [hleib, mul_assoc]
  rw [e1, sub_eq_add_neg, e2]

lemma mul_assoc_pVal_zero_castSucc [IsSupportedIn T d] (x y z : LineAlg T d) (i : Fin d) :
    (mul (mul x y) z).pVal i.castSucc 0 = (mul x (mul y z)).pVal i.castSucc 0 := by
  rw [mul_pVal_zero_castSucc, mul_pVal_zero_castSucc]
  -- LHS term 1: split k = 0 and k = k'.succ
  have hL1 : (∑ k : Fin (d + 1), z.pVal k 0 * (mul x y).pVal i.castSucc k) =
      (∑ k : Fin (d + 1), ∑ j : Fin (d + 1), z.pVal k 0 * (y.pVal j k * x.pVal i.castSucc j))
      + (∑ j : Fin d, T.d (z.pVal 0 0 * (y.pVal j.succ 0 * x.qVal i j)))
      - (∑ k : Fin d, ∑ j : Fin d, sgn j.val •
          (z.pVal k.succ 0 * (y.qVal j k * T.d (x.pVal i.castSucc j.castSucc)))) := by
    rw [Fin.sum_univ_succ, mul_pVal_zero_castSucc, mul_add, Finset.mul_sum, Finset.mul_sum]
    conv_rhs => rw [Fin.sum_univ_succ]
    have hzero : (∑ j : Fin d, z.pVal 0 0 * T.d (y.pVal j.succ 0 * x.qVal i j)) =
        ∑ j : Fin d, T.d (z.pVal 0 0 * (y.pVal j.succ 0 * x.qVal i j)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h0 : z.pVal 0 0 ∈ T.grading 0 := by simpa [pVal] using (z.pure 0 0).2
      have h1 := pVal_mul_qVal_mem y x j i
      have h := d_mul_of_d_left_zero h0 h1 (d_pVal_zero_zero z)
      simpa using h.symm
    have hsucc : (∑ k : Fin d, z.pVal k.succ 0 * (mul x y).pVal i.castSucc k.succ) =
        (∑ k : Fin d, ∑ j : Fin (d + 1),
            z.pVal k.succ 0 * (y.pVal j k.succ * x.pVal i.castSucc j))
        - (∑ k : Fin d, ∑ j : Fin d, sgn j.val •
            (z.pVal k.succ 0 * (y.qVal j k * T.d (x.pVal i.castSucc j.castSucc)))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_pVal_succ, mul_sub, Finset.mul_sum, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_smul_comm]
    rw [hzero, hsucc]
    abel
  -- LHS term 2: expand (mul x y).qVal i k
  have hL2 : (∑ k : Fin d, T.d (z.pVal k.succ 0 * (mul x y).qVal i k)) =
      (∑ k : Fin d, ∑ j : Fin d, T.d (z.pVal k.succ 0 * (y.pVal j.succ k.succ * x.qVal i j)))
      + (∑ k : Fin d, ∑ j : Fin d,
          T.d (z.pVal k.succ 0 * y.qVal j k) * x.pVal i.castSucc j.castSucc)
      + (∑ k : Fin d, ∑ j : Fin d, sgn j.val •
          (z.pVal k.succ 0 * (y.qVal j k * T.d (x.pVal i.castSucc j.castSucc))))
      - (∑ k : Fin d, ∑ j : Fin d, if hj : 0 < j.val then
          sgn j.val • (T.d (z.pVal k.succ 0 * y.qVal j k) * T.d (x.qVal i ⟨j.val - 1, by omega⟩))
        else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_qVal, mul_sub, mul_add, map_sub, map_add,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, map_sum, map_sum, map_sum]
    congr 1
    · rw [add_assoc]
      congr 1
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← mul_assoc]
      have h1 := pVal_mul_qVal_mem z y k j
      have h2 : x.pVal i.castSucc j.castSucc ∈ T.grading ((j.val : ℤ) - (i.val : ℤ)) :=
        (x.pure i.castSucc j.castSucc).2
      have h := T.leibniz _ _ _ _ h1 h2
      rw [h, mul_assoc]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hj
      · rw [mul_smul_comm, map_zsmul, ← mul_assoc]
        congr 1
        exact d_mul_d_of_mem (pVal_mul_qVal_mem z y k j) (x.diff i ⟨j.val - 1, by omega⟩).2
      · simp
  -- RHS term 1: split j = j'.castSucc and j = Fin.last d
  have hR1 : (∑ j : Fin (d + 1), (mul y z).pVal j 0 * x.pVal i.castSucc j) =
      (∑ j : Fin (d + 1), ∑ k : Fin (d + 1), (z.pVal k 0 * y.pVal j k) * x.pVal i.castSucc j)
      + (∑ j : Fin d, ∑ k : Fin d,
          T.d (z.pVal k.succ 0 * y.qVal j k) * x.pVal i.castSucc j.castSucc) := by
    rw [Fin.sum_univ_castSucc, mul_pVal_zero_last, Finset.sum_mul]
    conv_rhs => rw [Fin.sum_univ_castSucc]
    have hcast : (∑ j : Fin d, (mul y z).pVal j.castSucc 0 * x.pVal i.castSucc j.castSucc) =
        (∑ j : Fin d, ∑ k : Fin (d + 1),
            (z.pVal k 0 * y.pVal j.castSucc k) * x.pVal i.castSucc j.castSucc)
        + (∑ j : Fin d, ∑ k : Fin d,
            T.d (z.pVal k.succ 0 * y.qVal j k) * x.pVal i.castSucc j.castSucc) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_pVal_zero_castSucc, add_mul, Finset.sum_mul, Finset.sum_mul]
    rw [hcast]
    abel
  -- RHS term 2: expand (mul y z).pVal j.succ 0
  have hR2 : (∑ j : Fin d, T.d ((mul y z).pVal j.succ 0 * x.qVal i j)) =
      (∑ j : Fin d, T.d ((z.pVal 0 0 * y.pVal j.succ 0) * x.qVal i j))
      + (∑ j : Fin d, ∑ k : Fin d, T.d ((z.pVal k.succ 0 * y.pVal j.succ k.succ) * x.qVal i j))
      + (∑ j : Fin d, if hj : j.val + 1 < d then
          ∑ k : Fin d, sgn j.val •
            (T.d (z.pVal k.succ 0 * y.qVal ⟨j.val + 1, hj⟩ k) * T.d (x.qVal i j))
        else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_pVal]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, sub_zero, Fin.val_succ, true_and]
    rw [add_mul, map_add, Fin.sum_univ_succ, add_mul, map_add, Finset.sum_mul, map_sum]
    congr 1
    split_ifs with hj
    · rw [Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have h1 := pVal_mul_qVal_mem z y k ⟨j.val + 1, hj⟩
      have h2 := (x.diff i j).2
      have h := d_d_mul_of_mem h1 h2
      have hdeg : -(((⟨j.val + 1, hj⟩ : Fin d).val : ℤ) + 1) + 1 = -((j.val : ℤ) + 1) := by
        simp
      rw [hdeg] at h
      exact h
    · simp
  rw [hL1, hL2, hR1, hR2]
  have e1 : (∑ k : Fin (d + 1), ∑ j : Fin (d + 1),
        z.pVal k 0 * (y.pVal j k * x.pVal i.castSucc j)) =
      ∑ j : Fin (d + 1), ∑ k : Fin (d + 1),
        (z.pVal k 0 * y.pVal j k) * x.pVal i.castSucc j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ (mul_assoc _ _ _).symm
  have e2 : (∑ j : Fin d, T.d (z.pVal 0 0 * (y.pVal j.succ 0 * x.qVal i j))) =
      ∑ j : Fin d, T.d ((z.pVal 0 0 * y.pVal j.succ 0) * x.qVal i j) := by
    refine Finset.sum_congr rfl fun j _ ↦ by rw [mul_assoc]
  have e3 : (∑ k : Fin d, ∑ j : Fin d, T.d (z.pVal k.succ 0 * (y.pVal j.succ k.succ * x.qVal i j))) =
      ∑ j : Fin d, ∑ k : Fin d, T.d ((z.pVal k.succ 0 * y.pVal j.succ k.succ) * x.qVal i j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by rw [mul_assoc]
  have e4 : (∑ k : Fin d, ∑ j : Fin d,
        T.d (z.pVal k.succ 0 * y.qVal j k) * x.pVal i.castSucc j.castSucc) =
      ∑ j : Fin d, ∑ k : Fin d,
        T.d (z.pVal k.succ 0 * y.qVal j k) * x.pVal i.castSucc j.castSucc :=
    Finset.sum_comm
  have e5 : -(∑ k : Fin d, ∑ j : Fin d, if hj : 0 < j.val then
        sgn j.val • (T.d (z.pVal k.succ 0 * y.qVal j k) * T.d (x.qVal i ⟨j.val - 1, by omega⟩))
        else 0) =
      ∑ j : Fin d, if hj : j.val + 1 < d then
        ∑ k : Fin d, sgn j.val •
          (T.d (z.pVal k.succ 0 * y.qVal ⟨j.val + 1, hj⟩ k) * T.d (x.qVal i j))
        else 0 := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    trans (∑ j : Fin d, if hj : 0 < j.val then
        -(∑ k : Fin d, sgn j.val •
          (T.d (z.pVal k.succ 0 * y.qVal j k) * T.d (x.qVal i ⟨j.val - 1, by omega⟩)))
        else 0)
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hj <;> simp
    · rw [sum_pos_eq_sum_lt]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hj
      · rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Nat.add_sub_cancel, Fin.eta, sgn_succ, neg_smul, neg_neg]
      · rfl
  rw [e1, e2, e3, e4]
  calc
    _ = ((∑ j : Fin (d + 1), ∑ k : Fin (d + 1),
            (z.pVal k 0 * y.pVal j k) * x.pVal i.castSucc j)
        + (∑ j : Fin d, ∑ k : Fin d,
            T.d (z.pVal k.succ 0 * y.qVal j k) * x.pVal i.castSucc j.castSucc))
      + ((∑ j : Fin d, T.d ((z.pVal 0 0 * y.pVal j.succ 0) * x.qVal i j))
        + (∑ j : Fin d, ∑ k : Fin d, T.d ((z.pVal k.succ 0 * y.pVal j.succ k.succ) * x.qVal i j))
        - (∑ k : Fin d, ∑ j : Fin d, if hj : 0 < j.val then
            sgn j.val • (T.d (z.pVal k.succ 0 * y.qVal j k) * T.d (x.qVal i ⟨j.val - 1, by omega⟩))
          else 0)) := by abel
    _ = _ := by rw [sub_eq_add_neg, e5]

lemma mul_assoc_qVal [IsSupportedIn T d] (x y z : LineAlg T d) (i r : Fin d) :
    (mul (mul x y) z).qVal i r = (mul x (mul y z)).qVal i r := by
  have hd : 0 < d := Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 i)
  rw [mul_qVal, mul_qVal]
  -- LHS term 1
  have hL1 : (∑ k : Fin d, z.pVal k.succ r.succ * (mul x y).qVal i k) =
      (∑ k : Fin d, ∑ j : Fin d, z.pVal k.succ r.succ * (y.pVal j.succ k.succ * x.qVal i j))
      + (∑ k : Fin d, ∑ j : Fin d, z.pVal k.succ r.succ * (y.qVal j k * x.pVal i.castSucc j.castSucc))
      - (∑ k : Fin d, ∑ j : Fin d, if hj : 0 < j.val then
          sgn j.val • (z.pVal k.succ r.succ * (y.qVal j k * T.d (x.qVal i ⟨j.val - 1, by omega⟩)))
        else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_qVal, mul_sub, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hj
    · rw [mul_smul_comm]
    · simp
  -- LHS term 2
  have hL2 : (∑ k : Fin d, z.qVal k r * (mul x y).pVal i.castSucc k.castSucc) =
      (∑ k : Fin d, ∑ j : Fin d, z.qVal k r * (y.pVal j.castSucc k.castSucc * x.pVal i.castSucc j.castSucc))
      - (∑ k : Fin d, if hk : 0 < k.val then
          ∑ j : Fin d, sgn j.val •
            (z.qVal k r * (y.qVal j ⟨k.val - 1, by omega⟩ * T.d (x.pVal i.castSucc j.castSucc)))
        else 0)
      + (∑ j : Fin d, z.qVal ⟨0, hd⟩ r * (T.d (y.pVal j.succ 0) * x.qVal i j))
      + (∑ j : Fin d, if hj : 0 < j.val then
          -(sgn j.val • (z.qVal ⟨0, hd⟩ r * (y.pVal j.castSucc 0 * T.d (x.qVal i ⟨j.val - 1, by omega⟩))))
        else 0) := by
    have hbase : (∑ k : Fin d, z.qVal k r * (mul x y).pVal i.castSucc k.castSucc) =
        (∑ k : Fin d, ∑ j : Fin d, z.qVal k r * (y.pVal j.castSucc k.castSucc * x.pVal i.castSucc j.castSucc))
        - (∑ k : Fin d, if hk : 0 < k.val then
            ∑ j : Fin d, sgn j.val •
              (z.qVal k r * (y.qVal j ⟨k.val - 1, by omega⟩ * T.d (x.pVal i.castSucc j.castSucc)))
          else 0)
        + (∑ k : Fin d, if hk : k.val = 0 then
            ∑ j : Fin d, z.qVal k r * T.d (y.pVal j.succ 0 * x.qVal i j)
          else 0) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_pVal, mul_add, mul_sub]
      simp only [Fin.val_castSucc, i.isLt, and_true]
      congr 1
      · congr 1
        · rw [Fin.sum_univ_castSucc, pVal_last_eq_zero, mul_zero, add_zero, Finset.mul_sum]
        · split_ifs with hk
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [mul_smul_comm]
          · simp
      · split_ifs with hk
        · rw [Finset.mul_sum]
        · simp
    have hk0 : (∑ k : Fin d, if hk : k.val = 0 then
          ∑ j : Fin d, z.qVal k r * T.d (y.pVal j.succ 0 * x.qVal i j)
          else 0) =
        ∑ j : Fin d, z.qVal ⟨0, hd⟩ r * T.d (y.pVal j.succ 0 * x.qVal i j) := by
      rw [Finset.sum_eq_single ⟨0, hd⟩]
      · simp
      · intro k _ hne
        have : k.val ≠ 0 := fun h ↦ hne (Fin.ext h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hleib0 : (∑ j : Fin d, z.qVal ⟨0, hd⟩ r * T.d (y.pVal j.succ 0 * x.qVal i j)) =
        (∑ j : Fin d, z.qVal ⟨0, hd⟩ r * (T.d (y.pVal j.succ 0) * x.qVal i j))
        + (∑ j : Fin d, if hj : 0 < j.val then
            -(sgn j.val • (z.qVal ⟨0, hd⟩ r * (y.pVal j.castSucc 0 * T.d (x.qVal i ⟨j.val - 1, by omega⟩))))
          else 0) := by
      have h1 : (∑ j : Fin d, z.qVal ⟨0, hd⟩ r * T.d (y.pVal j.succ 0 * x.qVal i j)) =
          (∑ j : Fin d, z.qVal ⟨0, hd⟩ r * (T.d (y.pVal j.succ 0) * x.qVal i j))
          + (∑ j : Fin d, sgn j.val • (z.qVal ⟨0, hd⟩ r * (y.pVal j.succ 0 * T.d (x.qVal i j)))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hy : y.pVal j.succ 0 ∈ T.grading (-((j.val : ℤ) + 1)) := by
          have := (y.pure j.succ 0).2
          convert this using 2; simp
        have h := T.leibniz _ _ _ _ hy (x.diff i j).2
        rw [h, mul_add, mul_smul_comm]
      rw [h1]
      congr 1
      rw [sum_pos_eq_sum_lt]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hj
      · simp only [Nat.add_sub_cancel, Fin.eta, sgn_succ, neg_smul, neg_neg]
        congr 2
      · have hlast : j = ⟨d - 1, by omega⟩ := Fin.ext (by have := j.isLt; simp; omega)
        rw [hlast, d_qVal_last x i hd, mul_zero, mul_zero, smul_zero]
    rw [hbase, hk0, hleib0, add_assoc]
  -- LHS term 3
  have hL3 : (∑ k : Fin d, if hk : 0 < k.val then
        sgn k.val • (z.qVal k r * T.d ((mul x y).qVal i ⟨k.val - 1, by omega⟩))
        else 0) =
      (∑ k : Fin d, if hk : 0 < k.val then
        ∑ j : Fin d, sgn k.val • (z.qVal k r * (T.d (y.pVal j.succ k.castSucc) * x.qVal i j))
        else 0)
      + (∑ k : Fin d, if hk : 0 < k.val then
        ∑ j : Fin d, if hj : 0 < j.val then
          sgn j.val • (z.qVal k r * (y.pVal j.castSucc k.castSucc * T.d (x.qVal i ⟨j.val - 1, by omega⟩)))
        else 0
        else 0)
      + (∑ k : Fin d, if hk : 0 < k.val then
        ∑ j : Fin d, sgn k.val • (z.qVal k r * (T.d (y.qVal j ⟨k.val - 1, by omega⟩) * x.pVal i.castSucc j.castSucc))
        else 0)
      - (∑ k : Fin d, if hk : 0 < k.val then
        ∑ j : Fin d, sgn j.val • (z.qVal k r * (y.qVal j ⟨k.val - 1, by omega⟩ * T.d (x.pVal i.castSucc j.castSucc)))
        else 0)
      - (∑ k : Fin d, if hk : 0 < k.val then
        ∑ j : Fin d, if hj : 0 < j.val then
          (sgn k.val * sgn j.val) •
            (z.qVal k r * (T.d (y.qVal j ⟨k.val - 1, by omega⟩) * T.d (x.qVal i ⟨j.val - 1, by omega⟩)))
        else 0
        else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hk
    · have hksucc : (⟨k.val - 1, by omega⟩ : Fin d).succ = k.castSucc :=
        Fin.ext (by simp; omega)
      rw [mul_qVal, map_sub, map_add, mul_sub, mul_add, smul_sub, smul_add,
        map_sum, map_sum, map_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
      have ha : (∑ j : Fin d, sgn k.val • (z.qVal k r * T.d (y.pVal j.succ (⟨k.val - 1, by omega⟩ : Fin d).succ * x.qVal i j))) =
          (∑ j : Fin d, sgn k.val • (z.qVal k r * (T.d (y.pVal j.succ k.castSucc) * x.qVal i j)))
          + (∑ j : Fin d, if hj : 0 < j.val then
              sgn j.val • (z.qVal k r * (y.pVal j.castSucc k.castSucc * T.d (x.qVal i ⟨j.val - 1, by omega⟩)))
            else 0) := by
        have hsplit : (∑ j : Fin d, sgn k.val • (z.qVal k r * T.d (y.pVal j.succ k.castSucc * x.qVal i j))) =
            (∑ j : Fin d, sgn k.val • (z.qVal k r * (T.d (y.pVal j.succ k.castSucc) * x.qVal i j)))
            + (∑ j : Fin d, (-sgn j.val) • (z.qVal k r * (y.pVal j.succ k.castSucc * T.d (x.qVal i j)))) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hy : y.pVal j.succ k.castSucc ∈ T.grading ((k.val : ℤ) - (j.val : ℤ) - 1) := by
            have := (y.pure j.succ k.castSucc).2
            convert this using 2; simp; ring
          have h := T.leibniz _ _ _ _ hy (x.diff i j).2
          rw [h, mul_add, smul_add, mul_smul_comm, ← mul_smul, sgn_mul_negOnePow_sub_one]
        rw [hksucc, hsplit]
        congr 1
        rw [sum_pos_eq_sum_lt]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs with hj
        · simp only [Nat.add_sub_cancel, Fin.eta, sgn_succ]
          congr 2
        · have hlast : j = ⟨d - 1, by omega⟩ := Fin.ext (by have := j.isLt; simp; omega)
          rw [hlast, d_qVal_last x i hd, mul_zero, mul_zero, smul_zero]
      have hb : (∑ j : Fin d, sgn k.val • (z.qVal k r * T.d (y.qVal j ⟨k.val - 1, by omega⟩ * x.pVal i.castSucc j.castSucc))) =
          (∑ j : Fin d, sgn k.val • (z.qVal k r * (T.d (y.qVal j ⟨k.val - 1, by omega⟩) * x.pVal i.castSucc j.castSucc)))
          - (∑ j : Fin d, sgn j.val • (z.qVal k r * (y.qVal j ⟨k.val - 1, by omega⟩ * T.d (x.pVal i.castSucc j.castSucc)))) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hy : y.qVal j ⟨k.val - 1, by omega⟩ ∈ T.grading ((k.val : ℤ) - (j.val : ℤ) - 1) := by
          have := (y.diff j ⟨k.val - 1, by omega⟩).2
          convert this using 2; simp; omega
        have hx : x.pVal i.castSucc j.castSucc ∈ T.grading ((j.val : ℤ) - (i.val : ℤ)) :=
          (x.pure i.castSucc j.castSucc).2
        have h := T.leibniz _ _ _ _ hy hx
        rw [h, mul_add, smul_add, mul_smul_comm, ← mul_smul, sgn_mul_negOnePow_sub_one, neg_smul,
          sub_eq_add_neg]
      have hc : (∑ j : Fin d, sgn k.val • (z.qVal k r * T.d (if hj : 0 < j.val then
            sgn j.val • (y.qVal j ⟨k.val - 1, by omega⟩ * T.d (x.qVal i ⟨j.val - 1, by omega⟩))
            else 0))) =
          ∑ j : Fin d, if hj : 0 < j.val then
            (sgn k.val * sgn j.val) •
              (z.qVal k r * (T.d (y.qVal j ⟨k.val - 1, by omega⟩) * T.d (x.qVal i ⟨j.val - 1, by omega⟩)))
          else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs with hj
        · rw [map_zsmul, mul_smul_comm, ← mul_smul]
          congr 2
          exact d_mul_d_of_mem (y.diff j ⟨k.val - 1, by omega⟩).2 (x.diff i ⟨j.val - 1, by omega⟩).2
        · simp
      rw [ha, hb, hc]
      abel
    · simp
  -- RHS term 1
  have hR1 : (∑ j : Fin d, (mul y z).pVal j.succ r.succ * x.qVal i j) =
      (∑ j : Fin d, ∑ k : Fin d, (z.pVal k.succ r.succ * y.pVal j.succ k.succ) * x.qVal i j)
      + (∑ j : Fin d, (z.qVal ⟨0, hd⟩ r * T.d (y.pVal j.succ 0)) * x.qVal i j)
      - (∑ j : Fin d, ∑ k : Fin d, if hk : 0 < k.val then
          sgn k.val • ((z.qVal k r * T.d (y.pVal j.succ k.castSucc)) * x.qVal i j)
        else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_pVal_succ, sub_mul, Fin.sum_univ_succ, pVal_zero_succ_eq_zero, zero_mul, zero_add,
      Finset.sum_mul, Finset.sum_mul]
    have hsplit : (∑ k : Fin d, sgn k.val • (z.qVal k r * T.d (y.pVal j.succ k.castSucc)) * x.qVal i j) =
        -((z.qVal ⟨0, hd⟩ r * T.d (y.pVal j.succ 0)) * x.qVal i j)
        + (∑ k : Fin d, if hk : 0 < k.val then
            sgn k.val • ((z.qVal k r * T.d (y.pVal j.succ k.castSucc)) * x.qVal i j)
          else 0) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hd⟩ : Fin d))]
      have h0 : sgn (⟨0, hd⟩ : Fin d).val • (z.qVal ⟨0, hd⟩ r * T.d (y.pVal j.succ (⟨0, hd⟩ : Fin d).castSucc)) * x.qVal i j =
          -((z.qVal ⟨0, hd⟩ r * T.d (y.pVal j.succ 0)) * x.qVal i j) := by
        have hcast : (⟨0, hd⟩ : Fin d).castSucc = 0 := Fin.ext rfl
        rw [hcast, sgn_zero, neg_one_zsmul, neg_mul]
      have hrest : (∑ k ∈ Finset.univ.erase ⟨0, hd⟩,
            sgn k.val • (z.qVal k r * T.d (y.pVal j.succ k.castSucc)) * x.qVal i j) =
          ∑ k : Fin d, if hk : 0 < k.val then
            sgn k.val • ((z.qVal k r * T.d (y.pVal j.succ k.castSucc)) * x.qVal i j)
          else 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hd⟩ : Fin d))]
        simp only [lt_self_iff_false, ↓reduceDIte, zero_add]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkpos : 0 < k.val := Nat.pos_of_ne_zero fun h ↦
          (Finset.mem_erase.mp hk).1 (Fin.ext h)
        simp only [hkpos, ↓reduceDIte, smul_mul_assoc]
      rw [h0, hrest]
    rw [hsplit]
    abel
  -- RHS term 2
  have hR2 : (∑ j : Fin d, (mul y z).qVal j r * x.pVal i.castSucc j.castSucc) =
      (∑ j : Fin d, ∑ k : Fin d, (z.pVal k.succ r.succ * y.qVal j k) * x.pVal i.castSucc j.castSucc)
      + (∑ j : Fin d, ∑ k : Fin d, (z.qVal k r * y.pVal j.castSucc k.castSucc) * x.pVal i.castSucc j.castSucc)
      - (∑ j : Fin d, ∑ k : Fin d, if hk : 0 < k.val then
          sgn k.val • ((z.qVal k r * T.d (y.qVal j ⟨k.val - 1, by omega⟩)) * x.pVal i.castSucc j.castSucc)
        else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_qVal, sub_mul, add_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hk
    · rw [smul_mul_assoc]
    · simp
  -- RHS term 3
  have hR3 : (∑ j : Fin d, if hj : 0 < j.val then
        sgn j.val • ((mul y z).qVal j r * T.d (x.qVal i ⟨j.val - 1, by omega⟩))
        else 0) =
      (∑ j : Fin d, if hj : 0 < j.val then
        ∑ k : Fin d, sgn j.val • ((z.pVal k.succ r.succ * y.qVal j k) * T.d (x.qVal i ⟨j.val - 1, by omega⟩))
        else 0)
      + (∑ j : Fin d, if hj : 0 < j.val then
        sgn j.val • ((z.qVal ⟨0, hd⟩ r * y.pVal j.castSucc 0) * T.d (x.qVal i ⟨j.val - 1, by omega⟩))
        else 0)
      + (∑ j : Fin d, if hj : 0 < j.val then
        ∑ k : Fin d, if hk : 0 < k.val then
          sgn j.val • ((z.qVal k r * y.pVal j.castSucc k.castSucc) * T.d (x.qVal i ⟨j.val - 1, by omega⟩))
        else 0
        else 0)
      - (∑ j : Fin d, if hj : 0 < j.val then
        ∑ k : Fin d, if hk : 0 < k.val then
          (sgn j.val * sgn k.val) •
            ((z.qVal k r * T.d (y.qVal j ⟨k.val - 1, by omega⟩)) * T.d (x.qVal i ⟨j.val - 1, by omega⟩))
        else 0
        else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hj
    · rw [mul_qVal, sub_mul, add_mul, smul_sub, smul_add,
        Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
        Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
      have hmid : (∑ k : Fin d, sgn j.val • ((z.qVal k r * y.pVal j.castSucc k.castSucc) * T.d (x.qVal i ⟨j.val - 1, by omega⟩))) =
          sgn j.val • ((z.qVal ⟨0, hd⟩ r * y.pVal j.castSucc 0) * T.d (x.qVal i ⟨j.val - 1, by omega⟩))
          + (∑ k : Fin d, if hk : 0 < k.val then
              sgn j.val • ((z.qVal k r * y.pVal j.castSucc k.castSucc) * T.d (x.qVal i ⟨j.val - 1, by omega⟩))
            else 0) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hd⟩ : Fin d))]
        have hcast : (⟨0, hd⟩ : Fin d).castSucc = 0 := Fin.ext rfl
        rw [hcast]
        congr 1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hd⟩ : Fin d))]
        simp only [lt_self_iff_false, ↓reduceDIte, zero_add]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkpos : 0 < k.val := Nat.pos_of_ne_zero fun h ↦
          (Finset.mem_erase.mp hk).1 (Fin.ext h)
        simp only [hkpos, ↓reduceDIte]
      have hlast : (∑ k : Fin d, sgn j.val • ((if hk : 0 < k.val then
            sgn k.val • (z.qVal k r * T.d (y.qVal j ⟨k.val - 1, by omega⟩)) else 0) *
              T.d (x.qVal i ⟨j.val - 1, by omega⟩))) =
          ∑ k : Fin d, if hk : 0 < k.val then
            (sgn j.val * sgn k.val) •
              ((z.qVal k r * T.d (y.qVal j ⟨k.val - 1, by omega⟩)) * T.d (x.qVal i ⟨j.val - 1, by omega⟩))
          else 0 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs with hk
        · rw [smul_mul_assoc, ← mul_smul]
        · simp
      rw [hmid, hlast]
      abel
    · simp
  rw [hL1, hL2, hL3, hR1, hR2, hR3]
  -- Match every pair of sums
  have e1 : (∑ k : Fin d, ∑ j : Fin d, z.pVal k.succ r.succ * (y.pVal j.succ k.succ * x.qVal i j)) =
      ∑ j : Fin d, ∑ k : Fin d, (z.pVal k.succ r.succ * y.pVal j.succ k.succ) * x.qVal i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ (mul_assoc _ _ _).symm
  have e2 : (∑ k : Fin d, ∑ j : Fin d, z.pVal k.succ r.succ * (y.qVal j k * x.pVal i.castSucc j.castSucc)) =
      ∑ j : Fin d, ∑ k : Fin d, (z.pVal k.succ r.succ * y.qVal j k) * x.pVal i.castSucc j.castSucc := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ (mul_assoc _ _ _).symm
  have e3 : (∑ k : Fin d, ∑ j : Fin d, if hj : 0 < j.val then
        sgn j.val • (z.pVal k.succ r.succ * (y.qVal j k * T.d (x.qVal i ⟨j.val - 1, by omega⟩)))
        else 0) =
      ∑ j : Fin d, if hj : 0 < j.val then
        ∑ k : Fin d, sgn j.val • ((z.pVal k.succ r.succ * y.qVal j k) * T.d (x.qVal i ⟨j.val - 1, by omega⟩))
        else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hj
    · refine Finset.sum_congr rfl fun k _ ↦ by rw [mul_assoc]
    · simp
  have e4 : (∑ k : Fin d, ∑ j : Fin d, z.qVal k r * (y.pVal j.castSucc k.castSucc * x.pVal i.castSucc j.castSucc)) =
      ∑ j : Fin d, ∑ k : Fin d, (z.qVal k r * y.pVal j.castSucc k.castSucc) * x.pVal i.castSucc j.castSucc := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ (mul_assoc _ _ _).symm
  have e5 : (∑ j : Fin d, z.qVal ⟨0, hd⟩ r * (T.d (y.pVal j.succ 0) * x.qVal i j)) =
      ∑ j : Fin d, (z.qVal ⟨0, hd⟩ r * T.d (y.pVal j.succ 0)) * x.qVal i j := by
    refine Finset.sum_congr rfl fun j _ ↦ (mul_assoc _ _ _).symm
  have e6 : (∑ j : Fin d, if hj : 0 < j.val then
        -(sgn j.val • (z.qVal ⟨0, hd⟩ r * (y.pVal j.castSucc 0 * T.d (x.qVal i ⟨j.val - 1, by omega⟩))))
        else 0) =
      -(∑ j : Fin d, if hj : 0 < j.val then
        sgn j.val • ((z.qVal ⟨0, hd⟩ r * y.pVal j.castSucc 0) * T.d (x.qVal i ⟨j.val - 1, by omega⟩))
        else 0) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hj
    · rw [mul_assoc]
    · simp
  have e7 : (∑ k : Fin d, if hk : 0 < k.val then
        ∑ j : Fin d, sgn k.val • (z.qVal k r * (T.d (y.pVal j.succ k.castSucc) * x.qVal i j))
        else 0) =
      ∑ j : Fin d, ∑ k : Fin d, if hk : 0 < k.val then
        sgn k.val • ((z.qVal k r * T.d (y.pVal j.succ k.castSucc)) * x.qVal i j)
        else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hk
    · refine Finset.sum_congr rfl fun j _ ↦ by rw [mul_assoc]
    · simp
  have e8 : (∑ k : Fin d, if hk : 0 < k.val then
        ∑ j : Fin d, if hj : 0 < j.val then
          sgn j.val • (z.qVal k r * (y.pVal j.castSucc k.castSucc * T.d (x.qVal i ⟨j.val - 1, by omega⟩)))
        else 0
        else 0) =
      ∑ j : Fin d, if hj : 0 < j.val then
        ∑ k : Fin d, if hk : 0 < k.val then
          sgn j.val • ((z.qVal k r * y.pVal j.castSucc k.castSucc) * T.d (x.qVal i ⟨j.val - 1, by omega⟩))
        else 0
        else 0 := by
    trans (∑ k : Fin d, ∑ j : Fin d, if hk : 0 < k.val then if hj : 0 < j.val then
        sgn j.val • (z.qVal k r * (y.pVal j.castSucc k.castSucc * T.d (x.qVal i ⟨j.val - 1, by omega⟩)))
        else 0 else 0)
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with hk <;> simp
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hj
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs with hk
        · rw [mul_assoc]
        · rfl
      · simp
  have e9 : (∑ k : Fin d, if hk : 0 < k.val then
        ∑ j : Fin d, sgn k.val • (z.qVal k r * (T.d (y.qVal j ⟨k.val - 1, by omega⟩) * x.pVal i.castSucc j.castSucc))
        else 0) =
      ∑ j : Fin d, ∑ k : Fin d, if hk : 0 < k.val then
        sgn k.val • ((z.qVal k r * T.d (y.qVal j ⟨k.val - 1, by omega⟩)) * x.pVal i.castSucc j.castSucc)
        else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hk
    · refine Finset.sum_congr rfl fun j _ ↦ by rw [mul_assoc]
    · simp
  have e10 : (∑ k : Fin d, if hk : 0 < k.val then
        ∑ j : Fin d, if hj : 0 < j.val then
          (sgn k.val * sgn j.val) •
            (z.qVal k r * (T.d (y.qVal j ⟨k.val - 1, by omega⟩) * T.d (x.qVal i ⟨j.val - 1, by omega⟩)))
        else 0
        else 0) =
      ∑ j : Fin d, if hj : 0 < j.val then
        ∑ k : Fin d, if hk : 0 < k.val then
          (sgn j.val * sgn k.val) •
            ((z.qVal k r * T.d (y.qVal j ⟨k.val - 1, by omega⟩)) * T.d (x.qVal i ⟨j.val - 1, by omega⟩))
        else 0
        else 0 := by
    trans (∑ k : Fin d, ∑ j : Fin d, if hk : 0 < k.val then if hj : 0 < j.val then
        (sgn k.val * sgn j.val) •
          (z.qVal k r * (T.d (y.qVal j ⟨k.val - 1, by omega⟩) * T.d (x.qVal i ⟨j.val - 1, by omega⟩)))
        else 0 else 0)
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with hk <;> simp
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hj
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs with hk
        · rw [mul_comm (sgn k.val) (sgn j.val), mul_assoc]
        · rfl
      · simp
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10]
  abel

lemma mul_assoc_eq [IsSupportedIn T d] (x y z : LineAlg T d) :
    mul (mul x y) z = mul x (mul y z) := by
  apply ext_val
  · intro i l
    refine Fin.cases ?_ (fun r ↦ mul_assoc_pVal_succ x y z i r) l
    refine Fin.lastCases (mul_assoc_pVal_zero_last x y z)
      (fun i' ↦ mul_assoc_pVal_zero_castSucc x y z i') i
  · intro i r
    exact mul_assoc_qVal x y z i r

end AssocHelpers

section RingAndAlgebra

instance [IsSupportedIn T d] : Ring (LineAlg T d) where
  mul := mul
  one := one
  mul_assoc := mul_assoc_eq
  one_mul := one_mul_eq
  mul_one := mul_one_eq
  left_distrib := mul_add_eq
  right_distrib := add_mul_eq
  zero_mul x := by
    have h := add_mul_eq (0 : LineAlg T d) 0 x
    rw [add_zero] at h
    exact left_eq_add.mp h
  mul_zero x := by
    have h := mul_add_eq x (0 : LineAlg T d) 0
    rw [add_zero] at h
    exact left_eq_add.mp h

@[simp] lemma mul_def [IsSupportedIn T d] (x y : LineAlg T d) : x * y = mul x y := rfl
@[simp] lemma one_def [IsSupportedIn T d] : (1 : LineAlg T d) = one := rfl

instance [IsSupportedIn T d] : IsScalarTower R (LineAlg T d) (LineAlg T d) where
  smul_assoc r x y := smul_mul_eq r x y

instance [IsSupportedIn T d] : SMulCommClass R (LineAlg T d) (LineAlg T d) where
  smul_comm r x y := (mul_smul_eq r x y).symm

instance [IsSupportedIn T d] : Algebra R (LineAlg T d) :=
  Algebra.ofModule (fun r x y ↦ smul_mul_eq r x y) (fun r x y ↦ mul_smul_eq r x y)

end RingAndAlgebra

section Generators

/-- The idempotent projecting onto layer `i : Fin (d + 1)` (cohomological degree `-i`). -/
def idem (i : Fin (d + 1)) : LineAlg T d where
  pure i' j' :=
    if h : i' = i ∧ j' = i then
      ⟨1, by rw [h.1, h.2, sub_self]; exact SetLike.one_mem_graded T.grading⟩
    else 0
  diff _ _ := 0

/-- The pure arrow `R_a : X^j → X^i` for `a ∈ T^{j - i}`. -/
def pureElem (i j : Fin (d + 1)) (a : T.grading ((j.val : ℤ) - (i.val : ℤ))) : LineAlg T d where
  pure i' j' := if h : i' = i ∧ j' = j then h.1 ▸ h.2 ▸ a else 0
  diff _ _ := 0

/-- The differential arrow `δ ∘ R_b : X^{j+1} → X^{i+1} → X^i` for `b ∈ T^{j - i}`. -/
def diffElem (i j : Fin d) (b : T.grading ((j.val : ℤ) - (i.val : ℤ))) : LineAlg T d where
  pure _ _ := 0
  diff i' j' := if h : i' = i ∧ j' = j then h.1 ▸ h.2 ▸ b else 0

/-- The pure differential `δ_i : X^{i+1} → X^i` (`diffElem i i 1`). -/
def deltaElem (i : Fin d) : LineAlg T d :=
  diffElem i i ⟨1, by rw [sub_self]; exact SetLike.one_mem_graded T.grading⟩

@[simp] lemma idem_pVal (i i' j' : Fin (d + 1)) :
    (idem (T := T) (d := d) i).pVal i' j' = if i' = i ∧ j' = i then 1 else 0 := by
  simp only [idem, pVal]; split_ifs <;> rfl

@[simp] lemma idem_qVal (i : Fin (d + 1)) (i' j' : Fin d) :
    (idem (T := T) (d := d) i).qVal i' j' = 0 := rfl

@[simp] lemma pureElem_pVal (i j : Fin (d + 1)) (a : T.grading ((j.val : ℤ) - (i.val : ℤ)))
    (i' j' : Fin (d + 1)) :
    (pureElem i j a).pVal i' j' = if i' = i ∧ j' = j then (a : T.A) else 0 := by
  simp only [pureElem, pVal]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩; rfl
  · rfl

@[simp] lemma pureElem_qVal (i j : Fin (d + 1)) (a : T.grading ((j.val : ℤ) - (i.val : ℤ)))
    (i' j' : Fin d) :
    (pureElem i j a).qVal i' j' = 0 := rfl

@[simp] lemma diffElem_pVal (i j : Fin d) (b : T.grading ((j.val : ℤ) - (i.val : ℤ)))
    (i' j' : Fin (d + 1)) :
    (diffElem i j b).pVal i' j' = 0 := rfl

@[simp] lemma diffElem_qVal (i j : Fin d) (b : T.grading ((j.val : ℤ) - (i.val : ℤ)))
    (i' j' : Fin d) :
    (diffElem i j b).qVal i' j' = if i' = i ∧ j' = j then (b : T.A) else 0 := by
  simp only [diffElem, qVal]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩; rfl
  · rfl

@[simp] lemma deltaElem_pVal (i : Fin d) (i' j' : Fin (d + 1)) :
    (deltaElem (T := T) (d := d) i).pVal i' j' = 0 := rfl

@[simp] lemma deltaElem_qVal (i i' j' : Fin d) :
    (deltaElem (T := T) (d := d) i).qVal i' j' = if i' = i ∧ j' = i then 1 else 0 := by
  simp [deltaElem]

lemma sum_pVal {ι : Type*} (s : Finset ι) (f : ι → LineAlg T d) (i j : Fin (d + 1)) :
    (∑ a ∈ s, f a).pVal i j = ∑ a ∈ s, (f a).pVal i j := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [ih]

lemma sum_qVal {ι : Type*} (s : Finset ι) (f : ι → LineAlg T d) (i j : Fin d) :
    (∑ a ∈ s, f a).qVal i j = ∑ a ∈ s, (f a).qVal i j := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [ih]

lemma sum_idem [IsSupportedIn T d] :
    (∑ i : Fin (d + 1), idem (T := T) (d := d) i) = 1 := by
  apply ext_val
  · intro i' j'
    rw [one_def, one_pVal, sum_pVal]
    by_cases h : i' = j'
    · subst h
      rw [Finset.sum_eq_single i'] <;> simp
    · simp only [h, ↓reduceIte]
      exact Finset.sum_eq_zero fun i _ ↦ by
        simp only [idem_pVal]
        split_ifs with hi
        · exact absurd (hi.1.trans hi.2.symm) h
        · rfl
  · intro i' j'
    rw [sum_qVal]
    simp [one_def, one_qVal]

lemma idem_mul_idem [IsSupportedIn T d] (i j : Fin (d + 1)) :
    idem (T := T) (d := d) i * idem j = if i = j then idem i else 0 := by
  apply ext_val
  · intro i' j'
    rw [mul_def, mul_pVal]
    simp only [idem_pVal, idem_qVal, zero_mul, smul_zero, Finset.sum_const_zero, dite_eq_ite,
      ite_self, sub_zero, mul_zero, map_zero, add_zero]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, idem_pVal]
      rw [Finset.sum_eq_single i]
      · split_ifs <;> simp_all
      · intro k _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hij, ↓reduceIte, zero_pVal]
      exact Finset.sum_eq_zero fun k _ ↦ by
        split_ifs with h1 h2
        · exact absurd (h2.2.symm.trans h1.1) hij
        · simp
        · simp
        · simp
  · intro i' j'
    rw [mul_def, mul_qVal]
    simp only [idem_qVal, mul_zero, zero_mul, map_zero, smul_zero, dite_eq_ite, ite_self,
      Finset.sum_const_zero, add_zero, sub_zero]
    split_ifs <;> simp

lemma idem_mul [IsSupportedIn T d] (i : Fin (d + 1)) (x : LineAlg T d) :
    (∀ i' l, (idem i * x).pVal i' l = if i' = i then x.pVal i l else 0) ∧
    (∀ i'' l'' : Fin d, (idem i * x).qVal i'' l'' = if i''.castSucc = i then x.qVal i'' l'' else 0) := by
  constructor
  · intro i' l
    rw [mul_def, mul_pVal]
    simp only [idem_pVal, idem_qVal, mul_zero, map_zero, Finset.sum_const_zero, dite_eq_ite,
      ite_self, add_zero]
    have h1 : (∑ k : Fin (d + 1), x.pVal k l * (if i' = i ∧ k = i then 1 else 0)) =
        if i' = i then x.pVal i l else 0 := by
      rw [Finset.sum_eq_single i]
      · split_ifs <;> simp_all
      · intro k _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h2 : (if hl : 0 < l.val then
        ∑ k : Fin d, sgn k.val • (x.qVal k ⟨l.val - 1, by omega⟩ *
          T.d (if i' = i ∧ k.castSucc = i then 1 else 0))
        else 0) = 0 := by
      split_ifs with hl
      · exact Finset.sum_eq_zero fun k _ ↦ by
          split_ifs <;> simp [d_one]
      · rfl
    rw [h1, h2, sub_zero]
  · intro i'' l''
    rw [mul_def, mul_qVal]
    simp only [idem_pVal, idem_qVal, mul_zero, map_zero, smul_zero, dite_eq_ite, ite_self,
      Finset.sum_const_zero, zero_add, sub_zero]
    by_cases hi : i''.castSucc = i
    · subst hi
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single i'']
      · simp
      · intro k _ hne
        have : k.castSucc ≠ i''.castSucc := fun h ↦ hne (Fin.castSucc_inj.mp h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hi, ↓reduceIte]
      exact Finset.sum_eq_zero fun k _ ↦ by
        simp

lemma mul_idem [IsSupportedIn T d] (x : LineAlg T d) (j : Fin (d + 1)) :
    (∀ i l, (x * idem j).pVal i l = if l = j then x.pVal i j else 0) ∧
    (∀ i l : Fin d, (x * idem j).qVal i l = if l.succ = j then x.qVal i l else 0) := by
  constructor
  · intro i l
    rw [mul_def, mul_pVal]
    simp only [idem_pVal, idem_qVal, zero_mul, smul_zero, Finset.sum_const_zero, dite_eq_ite,
      ite_self, sub_zero]
    have h1 : (∑ k : Fin (d + 1), (if k = j ∧ l = j then 1 else 0) * x.pVal i k) =
        if l = j then x.pVal i j else 0 := by
      rw [Finset.sum_eq_single j]
      · split_ifs <;> simp_all
      · intro k _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h3 : (if hli : l.val = 0 ∧ i.val < d then
        ∑ k : Fin d, T.d ((if k.succ = j ∧ 0 = j then 1 else 0) * x.qVal ⟨i.val, hli.2⟩ k)
        else 0) = 0 := by
      split_ifs with hli
      · exact Finset.sum_eq_zero fun k _ ↦ by
          have : ¬ (k.succ = j ∧ (0 : Fin (d + 1)) = j) := fun h ↦
            Fin.succ_ne_zero k (h.1.trans h.2.symm)
          simp [this]
      · rfl
    rw [h1, h3, add_zero]
  · intro i l
    rw [mul_def, mul_qVal]
    simp only [idem_pVal, idem_qVal, zero_mul, smul_zero, dite_eq_ite, ite_self,
      Finset.sum_const_zero, add_zero, sub_zero]
    by_cases hl : l.succ = j
    · subst hl
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single l]
      · simp
      · intro k _ hne
        have : k.succ ≠ l.succ := fun h ↦ hne (Fin.succ_inj.mp h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hl, ↓reduceIte]
      exact Finset.sum_eq_zero fun k _ ↦ by
        simp

lemma decompose [IsSupportedIn T d] (x : LineAlg T d) :
    x = (∑ i : Fin (d + 1), ∑ j : Fin (d + 1), pureElem i j (x.pure i j))
      + (∑ i : Fin d, ∑ j : Fin d, diffElem i j (x.diff i j)) := by
  apply ext_val
  · intro i' j'
    rw [add_pVal, sum_pVal, sum_pVal]
    simp only [sum_pVal, pureElem_pVal, diffElem_pVal, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single i', Finset.sum_eq_single j']
    · simp [pVal]
    · intro j _ hj; simp [hj.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hi
      exact Finset.sum_eq_zero fun j _ ↦ by simp [hi.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro i' j'
    rw [add_qVal, sum_qVal, sum_qVal]
    simp only [sum_qVal, pureElem_qVal, diffElem_qVal, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_eq_single i', Finset.sum_eq_single j']
    · simp [qVal]
    · intro j _ hj; simp [hj.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hi
      exact Finset.sum_eq_zero fun j _ ↦ by simp [hi.symm]
    · intro h; exact absurd (Finset.mem_univ _) h

lemma pureElem_mul_pureElem [IsSupportedIn T d]
    (i j k : Fin (d + 1)) (a : T.grading ((j.val : ℤ) - (i.val : ℤ)))
    (b : T.grading ((k.val : ℤ) - (j.val : ℤ))) :
    pureElem i j a * pureElem j k b = pureElem i k (grMul (by ring) b a) := by
  apply ext_val
  · intro i' l'
    rw [mul_def, mul_pVal]
    simp only [pureElem_pVal, pureElem_qVal, zero_mul, smul_zero, Finset.sum_const_zero,
      dite_eq_ite, ite_self, sub_zero, mul_zero, map_zero, add_zero, grMul_val]
    rw [Finset.sum_eq_single j]
    · split_ifs <;> simp_all
    · intro m _ hne
      have : ¬ (m = j ∧ l' = k) := fun h ↦ hne h.1
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro i' l'
    rw [mul_def, mul_qVal]
    simp

lemma deltaElem_mul_pureElem [IsSupportedIn T d] (i j : Fin d)
    (b : T.grading ((j.val : ℤ) - (i.val : ℤ))) :
    deltaElem i * pureElem i.succ j.succ ⟨b.1, by
      have hb := b.2; convert hb using 2; simp⟩ = diffElem i j b := by
  apply ext_val
  · intro i' l'
    rw [mul_def, mul_pVal]
    simp only [deltaElem_pVal, deltaElem_qVal, pureElem_pVal, pureElem_qVal, mul_zero, zero_mul,
      smul_zero, Finset.sum_const_zero, dite_eq_ite, ite_self, sub_zero, zero_add, diffElem_pVal]
    split_ifs with hli
    · exact Finset.sum_eq_zero fun k _ ↦ by
        have hne : (0 : Fin (d + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
        simp [hne]
    · rfl
  · intro i' l'
    rw [mul_def, mul_qVal]
    simp only [deltaElem_pVal, deltaElem_qVal, pureElem_pVal, pureElem_qVal, zero_mul, mul_zero,
      smul_zero, dite_eq_ite, ite_self, Finset.sum_const_zero, add_zero, sub_zero, diffElem_qVal]
    rw [Finset.sum_eq_single i]
    · by_cases h1 : i' = i ∧ l' = j
      · rcases h1 with ⟨rfl, rfl⟩; simp
      · simp only [h1, ↓reduceIte]
        split_ifs with ha hb
        · exact absurd ⟨hb.1, Fin.succ_inj.mp ha.2⟩ h1
        · simp
        · simp
        · simp
    · intro k _ hne
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h

lemma deltaElem_mul_deltaElem [IsSupportedIn T d] (i j : Fin d) :
    deltaElem (T := T) (d := d) i * deltaElem j = 0 := by
  apply ext_val
  · intro i' l'
    rw [mul_def, mul_pVal]
    simp only [deltaElem_pVal, deltaElem_qVal, mul_zero, zero_mul, map_zero, smul_zero,
      Finset.sum_const_zero, dite_eq_ite, ite_self, sub_zero, add_zero, zero_pVal]
  · intro i' l'
    rw [mul_def, mul_qVal]
    simp only [deltaElem_pVal, deltaElem_qVal, mul_zero, zero_mul, Finset.sum_const_zero,
      zero_add, zero_sub, zero_qVal, neg_eq_zero]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    split_ifs <;> simp [d_one]

end Generators

end LineAlg

end IntegralARC.Line
