/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.SuccRel3

/-! # The `rel3` slot complex with one twist less

A `rel3` complex has twelve slots: three copies of `P₀`, two of `P₁`, four of `R₀`, three of `R₁`
(polynomials in `x, y` of degrees `2, 1, 3, 2`). The top copy of each kind is the value at `∞`.
Fixing the values at `∞` leaves a complex with eight slots `2, 1, 3, 2`. The remaining value of the
second copy of `P₁` is determined by the third copy of `R₀`; this gives the entry `y h₁` at `(1, 5)`.
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift IntegralARC.Lift.FiniteDirectedDGA
  IntegralARC.Kernel IntegralARC.Kernel.TwistCol
open DifferentialGradedModule hiding shift cone
open scoped BigOperators

variable {k : Type} [CommRing k] {A : DifferentialGradedAlgebra.{0, 0} k}

/-- Vertices of the eight slots. -/
def relSlotVert : Fin 8 → Fin 8
  | 0 | 1 => 0
  | 2 => 1
  | 3 | 4 | 5 => 2
  | 6 | 7 => 3

/-- Degrees of the eight slots. -/
def relSlotDeg : Fin 8 → ℤ
  | 0 | 1 => 2
  | 2 | 3 | 4 | 5 => 1
  | 6 | 7 => 0

/-- Positions of the nonzero entries of a `rel3` slot matrix. -/
def rel3Supp (a b : Fin 12) : Bool :=
  match a.1, b.1 with
  | 0, 3 | 0, 5 | 0, 9 | 1, 3 | 1, 4 | 1, 6 | 1, 10 | 2, 4 | 2, 7 | 2, 8 | 2, 11
  | 3, 9 | 4, 10 | 5, 9 | 6, 9 | 6, 10 | 7, 10 | 7, 11 | 8, 11 => true
  | _, _ => false

/-- The eight-slot matrix, made of entries of the twelve-slot one. -/
def relSlotMat {M : Type} [Zero M] (m : Fin 12 → Fin 12 → M) (a b : Fin 8) : M :=
  match a.1, b.1 with
  | 0, 2 => m 0 3 | 0, 3 => m 0 5 | 0, 6 => m 0 9
  | 1, 2 => m 1 3 | 1, 4 => m 1 6 | 1, 5 => m 2 8 | 1, 7 => m 1 10
  | 2, 6 => m 3 9
  | 3, 6 => m 5 9 | 4, 6 => m 6 9 | 4, 7 => m 6 10 | 5, 7 => m 7 10
  | _, _ => 0

lemma relSlotMat_tri {M : Type} [Zero M] (m : Fin 12 → Fin 12 → M) (a b : Fin 8) (h : b ≤ a) :
    relSlotMat m a b = 0 := by
  have : b.1 ≤ a.1 := h
  unfold relSlotMat; split <;> first | rfl | omega

variable {ι : Type} [Fintype ι] [DecidableEq ι] {T : Data A ι} {v : ι → Fin 8}

set_option maxHeartbeats 1600000 in
/-- The eight-slot datum of a `rel3` datum. -/
def relSlotData (S : SlotData T 8 v 12) (hsv : S.sv = rel3SlotVert) (hsd : S.sd = rel3SlotDeg)
    (hz : ∀ a b, rel3Supp a b = false → S.mat a b = 0)
    (hxy : S.mat 1 4 * S.mat 4 10 = S.mat 2 8 * S.mat 7 10) : SlotData T 8 v 8 where
  sv := relSlotVert
  sd := relSlotDeg
  mat := relSlotMat S.mat
  mem a b := by
    have hm : ∀ a b, S.mat a b ∈ TwistEnd.gr T (rel3SlotDeg b - rel3SlotDeg a + 1) := hsd ▸ S.mem
    fin_cases a <;> fin_cases b <;> first
      | exact Submodule.zero_mem _
      | exact hm 0 3 | exact hm 0 5 | exact hm 0 9 | exact hm 1 3 | exact hm 1 6 | exact hm 2 8
      | exact hm 1 10 | exact hm 3 9 | exact hm 5 9 | exact hm 6 9 | exact hm 6 10 | exact hm 7 10
  cut a b j i h := by
    have hc : ∀ a b j i, (v j ≠ rel3SlotVert a ∨ v i ≠ rel3SlotVert b) →
        TwistEnd.val T (S.mat a b) j i = 0 := hsv ▸ S.cut
    fin_cases a <;> fin_cases b <;> first
      | rfl
      | exact hc 0 3 j i h | exact hc 0 5 j i h | exact hc 0 9 j i h | exact hc 1 3 j i h
      | exact hc 1 6 j i h | exact hc 2 8 j i h | exact hc 1 10 j i h | exact hc 3 9 j i h
      | exact hc 5 9 j i h | exact hc 6 9 j i h | exact hc 6 10 j i h | exact hc 7 10 j i h
  mc a c := by
    have h12 : ∀ a c : Fin 12, (∑ b, S.mat a b * S.mat b c) +
        ((rel3SlotDeg a).negOnePow : ℤ) • TwistEnd.dLin T (S.mat a c) = 0 := hsd ▸ S.mc
    have hsum : ∀ g : Fin 12 → TwistEnd.Mat T,
        ∑ b, g b = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 + g 10 + g 11 :=
      fun g ↦ by simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]; rfl
    have hsum8 : ∀ g : Fin 8 → TwistEnd.Mat T,
        ∑ b, g b = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 :=
      fun g ↦ by simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]; rfl
    simp only [hsum] at h12
    have e03 := h12 0 3; have e05 := h12 0 5; have e09 := h12 0 9; have e13 := h12 1 3
    have e16 := h12 1 6; have e19 := h12 1 9; have e1t := h12 1 10; have e28 := h12 2 8
    have e39 := h12 3 9; have e59 := h12 5 9; have e69 := h12 6 9; have e6t := h12 6 10
    have e7t := h12 7 10
    simp (discharger := decide) only [hz, zero_mul, mul_zero, add_zero, zero_add, map_zero,
      smul_zero] at e03 e05 e09 e13 e16 e19 e1t e28 e39 e59 e69 e6t e7t
    have hD : TwistEnd.dLin T (0 : TwistEnd.Mat T) = 0 := map_zero _
    rw [hsum8]
    fin_cases a <;> fin_cases c <;>
      simp only [relSlotMat, relSlotDeg, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 8).1 = 3 from rfl, show (4 : Fin 8).1 = 4 from rfl,
        show (5 : Fin 8).1 = 5 from rfl, show (6 : Fin 8).1 = 6 from rfl,
        show (7 : Fin 8).1 = 7 from rfl,
        zero_mul, mul_zero, add_zero, zero_add, hD, smul_zero] <;>
      first
        | exact e03 | exact e05 | exact e09 | exact e13 | exact e16 | exact e19
        | exact e28 | exact e39 | exact e59 | exact e69 | exact e6t | exact e7t
        | (rw [← hxy, add_comm (S.mat 1 6 * S.mat 6 10)]; exact e1t)

end IntegralARC.ProjectiveLine
