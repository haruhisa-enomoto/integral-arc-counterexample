/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.PredNuCmp

/-! # Existence of the normalized comparison homotopy `γ : X ∘ ν̃ ≈ j^* ν`

Assembles the degree-`0` cocycle `z = F - G` comparing `X ∘ ν̃` (from `N : PredNuRel3Data R D H`)
and `j^* ν` (from `PredNuMap.lean`), shifts slots `8, 11` by `K(8), K(11)` (using
`U : PredNuInfData R`), solves the `abq`-quotient via `predCmpAbqCx_acyclic`, gauges `y_abq(11) = 0`
and `y_abq(8) = 0` via `h2Cone_v2_acyclic` and `eH0Cone_acyclic`, and solves the `c`-subcomplex
(`E(3)(-1)`) in closed form (18 explicit linear formulas) with `y_c(8) = 0, y_c(11) = 0`.
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift IntegralARC.Lift.FiniteDirectedDGA
  IntegralARC.Kernel IntegralARC.Kernel.TwistCol
open DifferentialGradedModule hiding shift cone
open scoped BigOperators

section GammaDefs

variable (R : Type) [CommRing R] (D : PredData R) (H : PredHData R D)
  (N : PredNuRel3Data R D H)

/-- `X ∘ ν̃` on `R̃(-1)₁ = R̃₀` (`k : Fin 3`, deg `-r.deg`). -/
def cmpF1 (k : Fin 3) (r : R0Idx) : (vAlg R).A :=
  pVal R (predXR R D * N.nu k) r.1 .e

/-- `j^* ν` on `R̃(-1)₁ = R̃₀` (`k : Fin 3`, deg `-r.deg`). -/
def cmpG1 (k : Fin 3) (r : R0Idx) : (vAlg R).A :=
  predJ1 R r * p1V R (av R k)

/-- `X ∘ ν̃` on `R̃(-1)₀ = PredRm1Idx` (`k : Fin 4`, deg `-1 - p.deg`). -/
def cmpF0 (k : Fin 4) (p : PredRm1Idx) : (vAlg R).A :=
  match p with
  | .r0x r => pVal R (N.nuR k) r.1 .e
  | .r0y _ => 0
  | .r0r j => match k.1 with
      | 0 => -pVal R (N.nu 0) j.1 .e
      | 1 => pVal R (N.nu 1) j.1 .e
      | 2 => pVal R (N.nu 2) j.1 .e
      | _ => 0

/-- `j^* ν` on `R̃(-1)₀ = PredRm1Idx` (`k : Fin 4`, deg `-1 - p.deg`). -/
def cmpG0 (k : Fin 4) (p : PredRm1Idx) : (vAlg R).A :=
  match k.1 with
  | 0 => predJ0 R D p * p1V R (avR R 0) + predJY R D p * p1V R (av R 0)
  | 1 => predJ0 R D p * p1V R (avR R 1) - predJX R D p * p1V R (av R 0) - predJY R D p * p1V R (av R 1)
  | 2 => predJ0 R D p * p1V R (avR R 2) - predJX R D p * p1V R (av R 1) - predJY R D p * p1V R (av R 2)
  | _ => predJ0 R D p * p1V R (avR R 3) - predJX R D p * p1V R (av R 2)

/-- Kronecker coboundary `(x, y)` mapping `(g1 : Fin 3 → R0Idx → A)` to `Fin 4 → PredRm1Idx → A`. -/
def cmpKron (g1 : Fin 3 → R0Idx → (vAlg R).A) (k : Fin 4) (p : PredRm1Idx) : (vAlg R).A :=
  match k.1, p with
  | 0, .r0y r => g1 0 r
  | 1, .r0x r => g1 0 r
  | 1, .r0y r => -g1 1 r
  | 2, .r0x r => g1 1 r
  | 2, .r0y r => -g1 2 r
  | 3, .r0x r => g1 2 r
  | _, _ => 0

/-- `F` on `P₁` (`k : Fin 2`, slots `3, 4`). -/
def cmpFP1 (k : Fin 2) : (vAlg R).A := pVal R (N.rel3 k) .p1x .e

/-- `G` on `P₁` (`k : Fin 2`, slots `3, 4`). -/
def cmpGP1 (k : Fin 2) : (vAlg R).A := p1V R (ar3 R k) + hDiff1X R D H * p1V R (av R k.castSucc)

/-- `F` on `P₀` (`k : Fin 3`, slots `0, 1, 2`). -/
def cmpFP0 (k : Fin 3) : (vAlg R).A :=
  match k.1 with
  | 0 => p1V R (xP R) * pVal R (N.rel3S 0) .p0 .e + pVal R (N.rel3 0) .p1r .e
  | 1 => p1V R (xP R) * pVal R (N.rel3S 1) .p0 .e + D.inf.m.h₀ - pVal R (N.rel3 1) .p1r .e
  | _ => p1V R (xP R) * pVal R (N.rel3S 2) .p0 .e -
      ∑ r : R0Idx, pVal R (predH1 R D H) .p1r r.1 * pVal R (N.nuR 3) r.1 .e

/-- `G` on `P₀` (`k : Fin 3`, slots `0, 1, 2`). -/
def cmpGP0 (k : Fin 3) : (vAlg R).A :=
  let h0 := hDiff0 R D H; let hx := hDiff0X R D H; let hy := hDiff0Y R D H
  let g00 := h0 * p1V R (avR R 0) + hy * p1V R (av R 0)
  let g01 := h0 * p1V R (avR R 1) - hx * p1V R (av R 0) - hy * p1V R (av R 1)
  let g02 := h0 * p1V R (avR R 2) - hx * p1V R (av R 1) - hy * p1V R (av R 2)
  let g03 := h0 * p1V R (avR R 3) - hx * p1V R (av R 2)
  match k.1 with
  | 0 => p1V R (pA R (.rel3S 0) rfl) + hDiff1R R D H * p1V R (av R 0) - p1V R (xP R) * g00
  | 1 => p1V R (pA R (.rel3S 1) rfl) - hDiff1R R D H * p1V R (av R 1) - p1V R (xP R) * g01
  | _ => p1V R (pA R (.rel3S 2) rfl) - hDiff1R R D H * p1V R (av R 2) - p1V R (xP R) * g02 - p1V R (yP R) * g03

/-- Normalized slot-`11` value `K(11) : R̃₀ → E`. -/
def cmpK1 (U : PredNuInfData R) (r : R0Idx) : (vAlg R).A :=
  pVal R (N.nuR 3) r.1 .e + predJ1Row R r 10 * U.dInf - predJ1 R r * U.lam3

/-- Normalized slot-`8` value `K(8) : R̃(-1)₀ → E`. -/
def cmpK0 (U : PredNuInfData R) (p : PredRm1Idx) : (vAlg R).A :=
  predJ0Row R D p 15 * U.dInf + predJ0 R D p * U.lam2 + predJX R D p * U.lam3

/-- Package of the normalized comparison homotopy `γ = (g1, g0) : X ∘ ν̃ ≈ j^* ν` on `R̃(-1)`. -/
structure PredGammaData (U : PredNuInfData R) : Type where
  g1 : Fin 3 → R0Idx → (vAlg R).A
  g0 : Fin 4 → PredRm1Idx → (vAlg R).A
  g1_spec : ∀ k r, VSpec R r.1.base 4 (-1 - r.1.deg) (g1 k r)
  g0_spec : ∀ k p, VSpec R p.base 4 (-2 - p.deg) (g0 k p)
  d_g1 : ∀ k r,
    (∑ s : R0Idx, p1PredDelta R D r.1 s.1 * g1 k s) + ((r.1.deg).negOnePow : ℤ) • (vAlg R).d (g1 k r) =
      cmpF1 R D H N k r - cmpG1 R k r
  d_g0 : ∀ k p,
    (∑ q : PredRm1Idx, predRm1Delta R D p q * g0 k q) + ((p.deg).negOnePow : ℤ) • (vAlg R).d (g0 k p) =
      -(cmpF0 R D H N k p - cmpG0 R D k p) + cmpKron R g1 k p
  g1_two : ∀ r, g1 2 r = cmpK1 R D H N U r
  g0_three : ∀ p, g0 3 p = cmpK0 R D U p

/-- `P₀` row (`k : Fin 3`) of `(g1, g0)` and of the cells `c1` on `P(-1)₁`. -/
def predGammaP0Row (g1 : Fin 3 → R0Idx → (vAlg R).A) (g0 : Fin 4 → PredRm1Idx → (vAlg R).A)
    (c1 : Fin 2 → (vAlg R).A) (k : Fin 3) : (vAlg R).A :=
  p1V R (xP R) * (∑ p : PredRm1Idx, eH0 R D H p * g0 k.castSucc p) +
  match k.1 with
  | 0 => -(p1V R (yP R) * c1 0) + ∑ r : R0Idx, pVal R (predH1 R D H) .p1r r.1 * g1 0 r
  | 1 => -(p1V R (xP R) * c1 0) + p1V R (yP R) * c1 1 -
      ∑ r : R0Idx, pVal R (predH1 R D H) .p1r r.1 * g1 1 r
  | _ => -(p1V R (xP R) * c1 1) + p1V R (yP R) * (∑ p : PredRm1Idx, eH0 R D H p * g0 3 p) -
      ∑ r : R0Idx, pVal R (predH1 R D H) .p1r r.1 * g1 2 r

/-- **Normalization of the predecessor `γ` on `P(-1)`.** The cells `c1`, `c0` say that `γ` restricts
to the given homotopy on `P(-1)`. The normalization at `∞` is `g1_two`, `g0_three`. -/
structure PredGammaNorm {U : PredNuInfData R} (G : PredGammaData R D H N U) : Type where
  c1 : Fin 2 → (vAlg R).A
  c0 : Fin 3 → (vAlg R).A
  c1_spec : ∀ k, VSpec R 1 4 (-2) (c1 k)
  c0_spec : ∀ k, VSpec R 0 4 (-3) (c0 k)
  d_c1 : ∀ k, (vAlg R).d (c1 k) =
    (∑ r : R0Idx, pVal R (predH1 R D H) .p1x r.1 * G.g1 k.castSucc r) -
      (cmpFP1 R D H N k - cmpGP1 R D H k)
  d_c0 : ∀ k, (vAlg R).d (c0 k) + predGammaP0Row R D H G.g1 G.g0 c1 k =
    cmpFP0 R D H N k - cmpGP0 R D H k

end GammaDefs

/-! ## Closed-form solver for the `E(3)(-1)` `c`-subcomplex -/

section CSolver

variable (R : Type) [CommRing R]

private lemma vspec_sum_g {ι : Type} [Fintype ι] {l r : Fin 8} {d : ℤ} {f : ι → (vAlg R).A}
    (hf : ∀ i, VSpec R l r d (f i)) : VSpec R l r d (∑ i, f i) :=
  ⟨by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ (hf i).left,
   by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ (hf i).right,
   Submodule.sum_mem _ fun i _ ↦ (hf i).mem⟩

/-- Given a cocycle `(Z, ZX, ZY, ZR)` on the `E(3)(-1)` subcomplex of slots `5..11` vanishing on
slots `8` and `11`, returns an explicit solution `(v, w)` (`x_a = y_a = 0`, `v 2 = 0`, `w 3 = 0`)
via the 18 closed-form linear combinations. -/
lemma solve_c_subcomplex
    (Z : Fin 3 → Fin 3 → (vAlg R).A)
    (ZX ZY : Fin 4 → Fin 3 → (vAlg R).A)
    (ZR : Fin 4 → Fin 4 → (vAlg R).A)
    (hZX : ∀ a k, VSpec R 4 4 (-1) (ZX a k))
    (hZY : ∀ a k, VSpec R 4 4 (-1) (ZY a k))
    (hZ2 : ∀ k, Z 2 k = 0)
    (hZX3 : ∀ k, ZX 3 k = 0) (hZY3 : ∀ k, ZY 3 k = 0) (hZR3 : ∀ l, ZR 3 l = 0)
    (hdZX : ∀ a k, (vAlg R).d (ZX a k) =
      (match a.1 with | 1 => Z 0 k | 2 => Z 1 k | 3 => Z 2 k | _ => 0) - ZR a k.succ)
    (hdZY : ∀ a k, (vAlg R).d (ZY a k) =
      (match a.1 with | 0 => Z 0 k | 1 => -Z 1 k | 2 => -Z 2 k | _ => 0) + ZR a k.castSucc) :
    ∃ (v : Fin 3 → Fin 3 → (vAlg R).A) (w : Fin 4 → Fin 4 → (vAlg R).A),
      (∀ b k, VSpec R 4 4 (-1) (v b k)) ∧
      (∀ a l, VSpec R 4 4 (-1) (w a l)) ∧
      (∀ k, v 2 k = 0) ∧ (∀ l, w 3 l = 0) ∧
      (∀ b k, (vAlg R).d (v b k) = Z b k) ∧
      (∀ a l, (vAlg R).d (w a l) = ZR a l) ∧
      (∀ a k, -w a k.succ + (match a.1 with | 1 => v 0 k | 2 => v 1 k | 3 => v 2 k | _ => 0) = ZX a k) ∧
      (∀ a k, w a k.castSucc + (match a.1 with | 0 => v 0 k | 1 => -v 1 k | 2 => -v 2 k | _ => 0) = ZY a k) := by
  let v1_0 := ZX 2 0 + ZY 2 1
  let v1_1 := ZX 2 1 + ZY 2 2
  let v1_2 := ZY 0 1 + ZX 0 0 - ZX 1 1 - ZY 1 2
  let v0_0 := ZX 1 0 + ZY 1 1 + v1_1
  let v0_1 := ZY 0 1 + ZX 0 0
  let v0_2 := ZY 0 2 + ZX 0 1
  let v : Fin 3 → Fin 3 → (vAlg R).A := fun b k ↦ match b.1, k.1 with
    | 0, 0 => v0_0 | 0, 1 => v0_1 | 0, 2 => v0_2
    | 1, 0 => v1_0 | 1, 1 => v1_1 | 1, 2 => v1_2
    | _, _ => 0
  let w : Fin 4 → Fin 4 → (vAlg R).A := fun a l ↦ match a.1, l.1 with
    | 0, 0 => ZY 0 0 - v0_0 | 0, 1 => -ZX 0 0 | 0, 2 => -ZX 0 1 | 0, 3 => -ZX 0 2
    | 1, 0 => ZY 1 0 + v1_0 | 1, 1 => ZY 1 1 + v1_1 | 1, 2 => ZY 1 2 + v1_2 | 1, 3 => v0_2 - ZX 1 2
    | 2, 0 => ZY 2 0 | 2, 1 => ZY 2 1 | 2, 2 => ZY 2 2 | 2, 3 => v1_2 - ZX 2 2
    | _, _ => 0
  have hv1_0 : VSpec R 4 4 (-1) v1_0 := (hZX 2 0).add (hZY 2 1)
  have hv1_1 : VSpec R 4 4 (-1) v1_1 := (hZX 2 1).add (hZY 2 2)
  have hv1_2 : VSpec R 4 4 (-1) v1_2 := (((hZY 0 1).add (hZX 0 0)).sub (hZX 1 1)).sub (hZY 1 2)
  have hv0_0 : VSpec R 4 4 (-1) v0_0 := ((hZX 1 0).add (hZY 1 1)).add hv1_1
  have hv0_1 : VSpec R 4 4 (-1) v0_1 := (hZY 0 1).add (hZX 0 0)
  have hv0_2 : VSpec R 4 4 (-1) v0_2 := (hZY 0 2).add (hZX 0 1)
  have hf3 : (0 : Fin 3).1 = 0 ∧ (1 : Fin 3).1 = 1 ∧ (2 : Fin 3).1 = 2 := by decide
  have hf4 : (0 : Fin 4).1 = 0 ∧ (1 : Fin 4).1 = 1 ∧ (2 : Fin 4).1 = 2 ∧ (3 : Fin 4).1 = 3 := by decide
  have hmk3_2 : ∀ h : 2 < 3, (⟨2, h⟩ : Fin 3) = 2 := fun _ ↦ rfl
  have hmk4_2 : ∀ h : 2 < 4, (⟨2, h⟩ : Fin 4) = 2 := fun _ ↦ rfl
  have hmk4_3 : ∀ h : 3 < 4, (⟨3, h⟩ : Fin 4) = 3 := fun _ ↦ rfl
  have hdv : ∀ b k, (vAlg R).d (v b k) = Z b k := fun b k ↦ by
    have zx := fun a i ↦ hdZX a i; have zy := fun a i ↦ hdZY a i
    fin_cases b <;> fin_cases k <;>
      simp only [v, v0_0, v0_1, v0_2, v1_0, v1_1, v1_2, vd_add, vd_sub, vd_zero, zx, zy, hZ2,
        hf3, hf4, hmk3_2, hmk4_2, hmk4_3, Fin.isValue, Fin.val_mk, Fin.mk_zero, Fin.mk_one,
        Fin.castSucc_zero, Fin.castSucc_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
        show (2 : Fin 3).castSucc = (2 : Fin 4) from rfl,
        show (2 : Fin 3).succ = (3 : Fin 4) from rfl] <;> abel
  refine ⟨v, w, ?_, ?_, fun k ↦ by fin_cases k <;> rfl, fun l ↦ by fin_cases l <;> rfl, hdv, ?_, ?_, ?_⟩
  · intro b k; fin_cases b <;> fin_cases k <;> first
      | exact hv0_0 | exact hv0_1 | exact hv0_2 | exact hv1_0 | exact hv1_1 | exact hv1_2 | exact VSpec.zero
  · intro a l; fin_cases a <;> fin_cases l <;> first
      | exact (hZY 0 0).sub hv0_0 | exact (hZX 0 _).neg | exact (hZY 1 0).add hv1_0
      | exact (hZY 1 1).add hv1_1 | exact (hZY 1 2).add hv1_2 | exact hv0_2.sub (hZX 1 2)
      | exact hZY 2 _ | exact hv1_2.sub (hZX 2 2) | exact VSpec.zero
  · intro a l
    have d00 : (vAlg R).d v0_0 = Z 0 0 := hdv 0 0
    have d02 : (vAlg R).d v0_2 = Z 0 2 := hdv 0 2
    have d10 : (vAlg R).d v1_0 = Z 1 0 := hdv 1 0
    have d11 : (vAlg R).d v1_1 = Z 1 1 := hdv 1 1
    have d12 : (vAlg R).d v1_2 = Z 1 2 := hdv 1 2
    fin_cases a <;> fin_cases l <;>
      simp only [w, v, vd_add, vd_sub, vd_neg, vd_zero, hdZX, hdZY, hZ2, hZR3, d00, d02, d10, d11, d12,
        hf3, hf4, hmk3_2, hmk4_2, hmk4_3, Fin.isValue, Fin.val_mk, Fin.mk_zero, Fin.mk_one,
        Fin.castSucc_zero, Fin.castSucc_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
        show (2 : Fin 3).castSucc = (2 : Fin 4) from rfl,
        show (2 : Fin 3).succ = (3 : Fin 4) from rfl] <;> abel
  · intro a k; fin_cases a <;> fin_cases k <;>
      simp only [w, v, v0_0, v0_1, v0_2, v1_0, v1_1, v1_2, hZX3,
        hf3, hf4, hmk3_2, hmk4_2, hmk4_3, Fin.isValue, Fin.val_mk, Fin.mk_zero, Fin.mk_one,
        Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
        show (2 : Fin 3).succ = (3 : Fin 4) from rfl] <;> abel
  · intro a k; fin_cases a <;> fin_cases k <;>
      simp only [w, v, v0_0, v0_1, v0_2, v1_0, v1_1, v1_2, hZY3,
        hf3, hf4, hmk3_2, hmk4_2, hmk4_3, Fin.isValue, Fin.val_mk, Fin.mk_zero, Fin.mk_one,
        Fin.castSucc_zero, Fin.castSucc_one,
        show (2 : Fin 3).castSucc = (2 : Fin 4) from rfl] <;> abel

end CSolver

/-! ## Existence of `PredGammaData` -/

section ExistsGamma

variable (R : Type) [CommRing R] (D : PredData R) (H : PredHData R D)
  (N : PredNuRel3Data R D H) (U : PredNuInfData R)

private lemma np_0_g : ((0 : ℤ).negOnePow : ℤ) = 1 := rfl
private lemma np_1_g : ((1 : ℤ).negOnePow : ℤ) = -1 := rfl
private lemma np_2_g : ((2 : ℤ).negOnePow : ℤ) = 1 := rfl
private lemma np_m1_g : ((-1 : ℤ).negOnePow : ℤ) = -1 := rfl

private lemma tval_zero {ι : Type} [Fintype ι] [DecidableEq ι] (T : Data (vAlg R) ι) (i j : ι) :
    TwistEnd.val T 0 i j = 0 := rfl
private lemma tval_neg {ι : Type} [Fintype ι] [DecidableEq ι] (T : Data (vAlg R) ι) (M : TwistEnd.Mat T) (i j : ι) :
    TwistEnd.val T (-M) i j = -TwistEnd.val T M i j := rfl
private lemma tval_mul {ι : Type} [Fintype ι] [DecidableEq ι] (T : Data (vAlg R) ι) (M N : TwistEnd.Mat T) (i j : ι) :
    TwistEnd.val T (M * N) i j = ∑ k : ι, TwistEnd.val T M i k * TwistEnd.val T N k j := rfl
private lemma tval_single {ι : Type} [Fintype ι] [DecidableEq ι] (T : Data (vAlg R) ι) (a b : ι) (x : (vAlg R).A) (i j : ι) :
    TwistEnd.val T (TwistEnd.single T a b x) i j = if i = a ∧ j = b then T.f a * x * T.f b else 0 := rfl

private lemma pVal_vspec {M : PMat R D} {m : ℤ} (hM : M ∈ TwistEnd.gr (p1PredData R D) m)
    (a b : PredIdx) : VSpec R a.base b.base (m + b.deg - a.deg) (pVal R M a b) :=
  ⟨(M.cut a b).1, (M.cut a b).2, hM a b⟩

lemma eH0_zero_of_isC (p : PredRm1Idx) (hp : isCRm1 p = true) : eH0 R D H p = 0 := by
  cases p with
  | r0x i =>
    rcases i with ⟨i, hi⟩; cases i with
    | r0c k => fin_cases k <;> rw [eH0, pVal_predH1_eq R .p1x (by simp)]
    | r1c _ => simp [PredIdx.vert] at hi
    | _ => simp [isCRm1, isCIdx] at hp
  | r0y i =>
    rcases i with ⟨i, hi⟩; cases i with
    | r0c k => fin_cases k <;> rw [eH0, pVal_predH1_eq R .p1y (by simp)]
    | r1c _ => simp [PredIdx.vert] at hi
    | _ => simp [isCRm1, isCIdx] at hp
  | r0r j =>
    rcases j with ⟨j, _⟩; rw [eH0, pVal_predH0_eq]; cases j <;> simp [isCRm1, isCIdx] at hp ⊢

lemma sum_eH0_abq (f : PredRm1Idx → (vAlg R).A) :
    ∑ p : PredRm1Idx, eH0 R D H p * f p = ∑ p : Rm1AbqIdx, eH0 R D H (rm1AbqToRm1 p) * f (rm1AbqToRm1 p) := by
  let e : Rm1AbqIdx ≃ { p : PredRm1Idx // ¬ isCRm1 p = true } :=
    { toFun := fun p ↦ ⟨rm1AbqToRm1 p, by rcases p with i | i | i <;> exact i.1.2⟩
      invFun := fun
        | ⟨.r0x ⟨i, hi⟩, h⟩ => .inl ⟨⟨i, h⟩, hi⟩
        | ⟨.r0y ⟨i, hi⟩, h⟩ => .inr (.inl ⟨⟨i, h⟩, hi⟩)
        | ⟨.r0r ⟨j, hj⟩, h⟩ => .inr (.inr ⟨⟨j, h⟩, hj⟩)
      left_inv := fun | .inl ⟨⟨_, _⟩, _⟩ | .inr (.inl ⟨⟨_, _⟩, _⟩) | .inr (.inr ⟨⟨_, _⟩, _⟩) => rfl
      right_inv := fun | ⟨.r0x ⟨_, _⟩, _⟩ | ⟨.r0y ⟨_, _⟩, _⟩ | ⟨.r0r ⟨_, _⟩, _⟩ => rfl }
  rw [sum_subtype_of_zero (fun p : PredRm1Idx ↦ ¬ isCRm1 p = true) (fun p ↦ eH0 R D H p * f p) fun p hp ↦ by
    rw [eH0_zero_of_isC R D H p (by simpa using hp), zero_mul]]
  exact (Fintype.sum_equiv e _ _ (fun _ ↦ rfl)).symm

lemma sum_p1r_abq (f : R0Idx → (vAlg R).A) :
    ∑ r : R0Idx, pVal R (predH1 R D H) .p1r r.1 * f r =
      ∑ r : AbqR0, pVal R (predH1 R D H) .p1r r.1.1 * f (abqR0ToR0 r) := by
  let e : AbqR0 ≃ { r : R0Idx // ¬ isCIdx r.1 = true } :=
    { toFun := fun ⟨⟨r, h⟩, hr⟩ ↦ ⟨⟨r, hr⟩, h⟩, invFun := fun ⟨⟨r, hr⟩, h⟩ ↦ ⟨⟨r, h⟩, hr⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [sum_subtype_of_zero (fun r : R0Idx ↦ ¬ isCIdx r.1 = true) (fun r ↦ pVal R (predH1 R D H) .p1r r.1 * f r) fun r hr ↦ by
    rcases r with ⟨r, hrv⟩; cases r with
    | r0c k => fin_cases k <;> (rw [pVal_predH1_eq R .p1r (by simp)]; exact zero_mul _)
    | r1c _ => simp [PredIdx.vert] at hrv
    | _ => simp [isCIdx] at hr]
  exact (Fintype.sum_equiv e _ _ (fun _ ↦ rfl)).symm

private lemma d_r0_mul {m₁ : ℤ} {s : Fin 8} (f : R0Idx → (vAlg R).A) (z : (vAlg R).A)
    (hf : ∀ r, VSpec R r.1.base s (m₁ - r.1.deg) (f r)) (r : R0Idx) :
    (∑ q : R0Idx, p1PredDelta R D r.1 q.1 * (f q * z)) + ((r.1.deg).negOnePow : ℤ) • (vAlg R).d (f r * z) =
      ((∑ q : R0Idx, p1PredDelta R D r.1 q.1 * f q) + ((r.1.deg).negOnePow : ℤ) • (vAlg R).d (f r)) * z +
        (m₁.negOnePow : ℤ) • (f r * (vAlg R).d z) := by
  have hsgn : ((r.1.deg).negOnePow : ℤ) * ((m₁ - r.1.deg).negOnePow : ℤ) = (m₁.negOnePow : ℤ) := by
    rw [← Units.val_mul, ← Int.negOnePow_add, show r.1.deg + (m₁ - r.1.deg) = m₁ by ring]
  rw [DGA.leibniz_left (vAlg R) (hf r).mem z, smul_add, ← smul_mul_assoc, smul_smul, hsgn,
    add_mul, Finset.sum_mul, ← add_assoc]; simp_rw [mul_assoc]

private lemma d_rm1_mul {m₁ : ℤ} {s : Fin 8} (f : PredRm1Idx → (vAlg R).A) (z : (vAlg R).A)
    (hf : ∀ p, VSpec R p.base s (m₁ - p.deg) (f p)) (p : PredRm1Idx) :
    (∑ q : PredRm1Idx, predRm1Delta R D p q * (f q * z)) + ((p.deg).negOnePow : ℤ) • (vAlg R).d (f p * z) =
      ((∑ q : PredRm1Idx, predRm1Delta R D p q * f q) + ((p.deg).negOnePow : ℤ) • (vAlg R).d (f p)) * z +
        (m₁.negOnePow : ℤ) • (f p * (vAlg R).d z) := by
  have hsgn : ((p.deg).negOnePow : ℤ) * ((m₁ - p.deg).negOnePow : ℤ) = (m₁.negOnePow : ℤ) := by
    rw [← Units.val_mul, ← Int.negOnePow_add, show p.deg + (m₁ - p.deg) = m₁ by ring]
  rw [DGA.leibniz_left (vAlg R) (hf p).mem z, smul_add, ← smul_mul_assoc, smul_smul, hsgn,
    add_mul, Finset.sum_mul, ← add_assoc]; simp_rw [mul_assoc]

private lemma d_pmat_col {M : PMat R D} {m : ℤ} (hM : M ∈ TwistEnd.gr (p1PredData R D) m)
    {v : Fin 8} (hcut : ∀ j, j.vert ≠ v → pVal R M j .e = 0) (j : PredIdx) (hj : j.vert = v) :
    (∑ i : { i : PredIdx // i.vert = v }, p1PredDelta R D j i.1 * pVal R M i.1 .e) +
      ((j.deg).negOnePow : ℤ) • (vAlg R).d (pVal R M j .e) = pVal R (pD R M) j .e := by
  have h : pVal R (pD R M) j .e =
      (∑ i : PredIdx, p1PredDelta R D j i * pVal R M i .e) +
        ((j.deg).negOnePow : ℤ) • (vAlg R).d (pVal R M j .e) -
        (m.negOnePow : ℤ) • (∑ i : PredIdx, pVal R M j i * p1PredDelta R D i .e) :=
    TwistEnd.val_dLin_homog (p1PredData R D) hM j .e
  have h0 : ∑ i : PredIdx, pVal R M j i * p1PredDelta R D i .e = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      by_cases hi : i.vert = 4
      · cases i <;> (try simp [PredIdx.vert] at hi)
        rw [show p1PredDelta R D .e .e = 0 from by by_contra hne; exact Nat.lt_irrefl _ (p1PredDelta_wt R D .e .e hne), mul_zero]
      · rw [p1PredDelta_vert R D i .e hi, mul_zero]
  rw [h0, smul_zero, sub_zero] at h
  rw [h]; congr 1
  exact (sum_subtype_of_zero (fun i : PredIdx ↦ i.vert = v) (fun i ↦ p1PredDelta R D j i * pVal R M i .e)
    fun i hi ↦ by rw [hcut i hi, mul_zero]).symm

private lemma predJ0Row15_spec (p : PredRm1Idx) :
    VSpec R p.base 4 (-2 - p.deg) (predJ0Row R D p 15) :=
  (predJ0Row_spec R D p 15).cast_deg (by change 0 - 1 + (-1) - p.deg = -2 - p.deg; omega)

private lemma predJ0Row15_d (p : PredRm1Idx) :
    (∑ q : PredRm1Idx, predRm1Delta R D p q * predJ0Row R D q 15) +
      ((p.deg).negOnePow : ℤ) • (vAlg R).d (predJ0Row R D p 15) =
      (match p with | .r0x r => predJ1Row R r 10 | _ => 0) +
        predJ0 R D p * p1V R (acR R 4) - predJX R D p * p1V R (ac R 3) := by
  have hx : predJ0Cocycle R D p 15 = match p with | .r0x r => predJ1Row R r 10 | _ => 0 := by cases p <;> rfl
  have h := drinRowContract_eq (k := .inl 8) (predJ0Cocycle_spec R D) (predJ0Cocycle_d R D) p
    ⟨15, by change 15 < 17; decide⟩
  have hsum17 : ∀ g : Fin 17 → (vAlg R).A, ∑ c : Fin 17, g c =
      g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 + g 10 + g 11 + g 12 + g 13 + g 14 + g 15 + g 16 :=
    fun g ↦ by simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]; rfl
  have hf17 : (0 : Fin 17).1 = 0 ∧ (1 : Fin 17).1 = 1 ∧ (2 : Fin 17).1 = 2 ∧ (3 : Fin 17).1 = 3 ∧
      (4 : Fin 17).1 = 4 ∧ (5 : Fin 17).1 = 5 ∧ (6 : Fin 17).1 = 6 ∧ (7 : Fin 17).1 = 7 ∧
      (8 : Fin 17).1 = 8 ∧ (9 : Fin 17).1 = 9 ∧ (10 : Fin 17).1 = 10 ∧ (11 : Fin 17).1 = 11 ∧
      (12 : Fin 17).1 = 12 ∧ (13 : Fin 17).1 = 13 ∧ (14 : Fin 17).1 = 14 ∧ (15 : Fin 17).1 = 15 ∧
      (16 : Fin 17).1 = 16 := by decide
  have hs : ∑ c : Fin 17, predJ0Row R D p c * p1V R (tri2_1Del R c 15) =
      -(predJ0 R D p * p1V R (acR R 4)) + predJX R D p * p1V R (ac R 3) := by
    rw [hsum17]
    simp only [tri2_1Del, tri2_1In0, tri2_1In1, tri2_1In2, p1V_zero, p1V_neg, mul_zero, mul_neg,
      add_zero, zero_add, hf17, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk,
      Nat.reduceEqDiff, Nat.reduceLeDiff, and_self, and_false, false_and, ↓reduceIte, predJ0, predJX]
  change predJ0Cocycle R D p 15 = (∑ c : Fin 17, predJ0Row R D p c * p1V R (tri2_1Del R c 15)) +
    ((0 : ℤ).negOnePow : ℤ) • _ at h
  rw [hs, np_0_g, one_zsmul] at h; rw [hx] at h
  exact (fun {M : Type} [AddCommGroup M] {a b c d : M} (h' : a = -b + c + d) ↦
    (by rw [h']; abel : d = a + b - c)) h

lemma cmpK1_spec (r : R0Idx) : VSpec R r.1.base 4 (-1 - r.1.deg) (cmpK1 R D H N U r) :=
  (((pVal_vspec R D (N.nuR_mem 3) r.1 .e).cast_deg (by ring)).add
    (((predJ1_k1_spec R r 10 (by decide) (by decide)).mul U.dInf_spec).cast_deg (by ring))).sub
    (((predJ1_spec R r).mul U.lam3_spec).cast_deg (by ring))

lemma cmpK0_spec (p : PredRm1Idx) : VSpec R p.base 4 (-2 - p.deg) (cmpK0 R D U p) :=
  (((predJ0Row15_spec R D p).mul U.dInf_spec |>.cast_deg (by ring)).add
    (((predJ0_spec R D p).mul U.lam2_spec).cast_deg (by ring))).add
    (((predJX_spec R D p).mul U.lam3_spec).cast_deg (by ring))

private lemma cmpK1_d (r : R0Idx) :
    (∑ s : R0Idx, p1PredDelta R D r.1 s.1 * cmpK1 R D H N U s) +
      ((r.1.deg).negOnePow : ℤ) • (vAlg R).d (cmpK1 R D H N U r) =
      cmpF1 R D H N 2 r - cmpG1 R 2 r := by
  have hnuR3 := d_pmat_col R D (N.nuR_mem 3) (v := 2) (fun j hj ↦ by
    have h := congrArg (fun M ↦ pVal R M j .e) (N.nuR_cut 3).1
    rw [← h, show pVal R (pIdem R 2 * N.nuR 3) j .e = ∑ i : PredIdx, pVal R (pIdem R 2) j i * pVal R (N.nuR 3) i .e from rfl]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [val_pIdem]; split_ifs with h' <;> first | exact absurd h'.2 hj | exact zero_mul _) r.1 r.2
  rw [N.d_nuR3] at hnuR3
  have hj10 := d_r0_mul R D (fun s ↦ predJ1Row R s 10) U.dInf
    (fun s ↦ predJ1_k1_spec R s 10 (by decide) (by decide)) r
  rw [predJ1_k1_d R D r 10 (by decide) (by decide), U.d_dInf, mul_zero, smul_zero, add_zero] at hj10
  have hc0 : predJ1Cocycle R r 10 = 0 := by
    rcases r with ⟨r, hr⟩; cases r with
    | r0a k | r0b k | r0qr k => fin_cases k <;> rfl
    | r0c k | r0q k => fin_cases k <;> rfl
    | _ => simp [PredIdx.vert] at hr
  rw [hc0, zero_sub] at hj10
  have hj1 := d_r0_mul R D (predJ1 R) U.lam3 (m₁ := 0) (fun s ↦ (predJ1_spec R s).cast_deg (by omega)) r
  rw [predJ1_d R D r, zero_mul, zero_add, np_0_g, one_zsmul, U.d_lam3] at hj1
  have htri : tri2_0In (withPin := true) R (10 : Fin 12).1 = ac R 3 := rfl
  simp only [cmpK1, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, vd_add, vd_sub,
    smul_add, smul_sub]
  rw [show ∀ a b c a' b' c' : (vAlg R).A, a + b - c + (a' + b' - c') = (a + a') + (b + b') - (c + c') from fun _ _ _ _ _ _ ↦ by abel,
    hnuR3, hj10, hj1, htri]
  simp only [cmpF1, cmpG1, neg_mul, mul_sub, mul_assoc]; abel

private lemma cmpK0_d (p : PredRm1Idx) :
    (∑ q : PredRm1Idx, predRm1Delta R D p q * cmpK0 R D U q) +
      ((p.deg).negOnePow : ℤ) • (vAlg R).d (cmpK0 R D U p) =
      -(cmpF0 R D H N 3 p - cmpG0 R D 3 p) + cmpKron R (fun _ r ↦ cmpK1 R D H N U r) 3 p := by
  have hj15 := d_rm1_mul R D (fun q ↦ predJ0Row R D q 15) U.dInf (predJ0Row15_spec R D) p
  rw [predJ0Row15_d R D p, U.d_dInf, mul_zero, smul_zero, add_zero] at hj15
  have hj0 := d_rm1_mul R D (predJ0 R D) U.lam2 (m₁ := 0) (fun q ↦ (predJ0_spec R D q).cast_deg (by omega)) p
  rw [predJ0_d R D p, zero_mul, zero_add, np_0_g, one_zsmul, U.d_lam2] at hj0
  have hjX := d_rm1_mul R D (predJX R D) U.lam3 (predJX_spec R D) p
  rw [predJX_d R D p, np_m1_g, neg_one_zsmul, U.d_lam3] at hjX
  simp only [cmpK0, mul_add, Finset.sum_add_distrib, vd_add, smul_add]
  rw [show ∀ a b c a' b' c' : (vAlg R).A, a + b + c + (a' + b' + c') = (a + a') + (b + b') + (c + c') from fun _ _ _ _ _ _ ↦ by abel,
    hj15, hj0, hjX]
  cases p <;> simp only [cmpF0, cmpG0, cmpKron, cmpK1, Fin.isValue,
    show (3 : Fin 4).1 = 3 from rfl, Fin.val_zero, Fin.val_one, Fin.val_two,
    add_mul, sub_mul, mul_sub, neg_mul, zero_add, zero_sub, mul_assoc] <;> abel

private abbrev cmpT : Data (vAlg R) { p : Fin 12 × CmpAbqIdx // cmpAbqVert p.2 = (cmpAbqRel3SlotData R D H).sv p.1 } :=
  induceSlot (cmpAbqData R D) 8 cmpAbqVert (cmpAbqRel3SlotData R D H) (cmpAbqDelta_vert R D)

private lemma cmpT_delta (p q : { p : Fin 12 × CmpAbqIdx // cmpAbqVert p.2 = (cmpAbqRel3SlotData R D H).sv p.1 }) :
    (cmpT R D H).δ p q =
      (if p.1.1 = q.1.1 then (((cmpAbqRel3SlotData R D H).sd p.1.1).negOnePow : ℤ) • cmpAbqDelta R D p.1.2 q.1.2 else 0) +
      TwistEnd.val (cmpAbqData R D) ((cmpAbqRel3SlotData R D H).mat p.1.1 q.1.1) p.1.2 q.1.2 := rfl

private lemma cmpT_sgn (p : { p : Fin 12 × CmpAbqIdx // cmpAbqVert p.2 = (cmpAbqRel3SlotData R D H).sv p.1 }) :
    sgn (cmpT R D H) p = (((cmpAbqRel3SlotData R D H).sd p.1.1 + cmpAbqDeg p.1.2).negOnePow : ℤ) := rfl

private lemma cmpSm_ge9 (b : Fin 12) :
    (cmpAbqRel3SlotData R D H).mat 9 b = 0 ∧
    (cmpAbqRel3SlotData R D H).mat 10 b = 0 ∧
    (cmpAbqRel3SlotData R D H).mat 11 b = 0 := by
  rcases b with ⟨bn, hbn⟩
  refine ⟨?_, ?_, ?_⟩ <;> (match bn with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => rfl)

private lemma cmpSm_5 (b : Fin 12) :
    (cmpAbqRel3SlotData R D H).mat 5 b = if b = 9 then cmpAbqYR R D else 0 := by
  rcases b with ⟨bn, hbn⟩
  match bn with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => rfl

private lemma cmpSm_6 (b : Fin 12) :
    (cmpAbqRel3SlotData R D H).mat 6 b =
      if b = 9 then cmpAbqXR R D else if b = 10 then -cmpAbqYR R D else 0 := by
  rcases b with ⟨bn, hbn⟩
  match bn with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => rfl

private lemma cmpSm_7 (b : Fin 12) :
    (cmpAbqRel3SlotData R D H).mat 7 b =
      if b = 10 then cmpAbqXR R D else if b = 11 then -cmpAbqYR R D else 0 := by
  rcases b with ⟨bn, hbn⟩
  match bn with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => rfl

private lemma cmpSm_8 (b : Fin 12) :
    (cmpAbqRel3SlotData R D H).mat 8 b = if b = 11 then cmpAbqXR R D else 0 := by
  rcases b with ⟨bn, hbn⟩
  match bn with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => rfl

private lemma cmpSm_4 (b : Fin 12) :
    (cmpAbqRel3SlotData R D H).mat 4 b = if b = 10 then cmpAbqH1 R D H * cmpAbqXR R D else 0 := by
  rcases b with ⟨bn, hbn⟩
  match bn with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => rfl

private lemma cmpSm_3 (b : Fin 12) :
    (cmpAbqRel3SlotData R D H).mat 3 b = if b = 9 then cmpAbqH1 R D H * cmpAbqXR R D else 0 := by
  rcases b with ⟨bn, hbn⟩
  match bn with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => rfl

private lemma cmpSm_0 (b : Fin 12) :
    (cmpAbqRel3SlotData R D H).mat 0 b =
      if b = 3 then -cmpAbqYP R D
      else if b = 5 then cmpAbqXP R D * cmpAbqH1 R D H
      else if b = 9 then cmpAbqH0 R D H else 0 := by
  rcases b with ⟨bn, hbn⟩
  match bn with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => rfl

private lemma cmpSm_1 (b : Fin 12) :
    (cmpAbqRel3SlotData R D H).mat 1 b =
      if b = 3 then -cmpAbqXP R D
      else if b = 4 then cmpAbqYP R D
      else if b = 6 then cmpAbqXP R D * cmpAbqH1 R D H
      else if b = 10 then -cmpAbqH0 R D H else 0 := by
  rcases b with ⟨bn, hbn⟩
  match bn with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => rfl

private lemma cmpSm_2 (b : Fin 12) :
    (cmpAbqRel3SlotData R D H).mat 2 b =
      if b = 4 then -cmpAbqXP R D
      else if b = 7 then cmpAbqXP R D * cmpAbqH1 R D H
      else if b = 8 then cmpAbqYP R D * cmpAbqH1 R D H
      else if b = 11 then -cmpAbqH0 R D H else 0 := by
  rcases b with ⟨bn, hbn⟩
  match bn with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => rfl

private lemma tval_h1_xr (r : AbqR0) :
    TwistEnd.val (cmpAbqData R D) (cmpAbqH1 R D H * cmpAbqXR R D) (.inr (.inl ())) (.inr (.inr (.inr r))) =
      pVal R (predH1 R D H) .p1x r.1.1 := by
  rw [tval_mul, Finset.sum_eq_single (.inr (.inr (.inl (.inl r)))) _ (by simp)]
  · dsimp only [TwistEnd.val, cmpAbqH1, cmpAbqXR, mkCmpMat]
    rw [if_pos rfl]; exact (eH0_spec R D H (.r0x (abqR0ToR0 r))).right
  · rintro y _ hy
    rcases y with ⟨⟩ | ⟨⟩ | (i | _ | _) | _ <;>
      first | exact zero_mul _ | exact mul_zero _ |
        (dsimp only [TwistEnd.val, cmpAbqXR, mkCmpMat]; rw [if_neg (fun h ↦ hy (by subst h; rfl)), mul_zero])

private lemma tval_xp_h1 (p : Rm1AbqIdx) :
    TwistEnd.val (cmpAbqData R D) (cmpAbqXP R D * cmpAbqH1 R D H) (.inl ()) (.inr (.inr (.inl p))) =
      p1V R (xP R) * eH0 R D H (rm1AbqToRm1 p) := by
  rw [tval_mul, Finset.sum_eq_single (.inr (.inl ())) _ (by simp)]
  · rfl
  · rintro y _ hy; rcases y with ⟨⟩ | ⟨⟩ | _ | _ <;>
      first | exact zero_mul _ | exact mul_zero _ | exact absurd rfl hy

private lemma tval_yp_h1 (p : Rm1AbqIdx) :
    TwistEnd.val (cmpAbqData R D) (cmpAbqYP R D * cmpAbqH1 R D H) (.inl ()) (.inr (.inr (.inl p))) =
      p1V R (yP R) * eH0 R D H (rm1AbqToRm1 p) := by
  rw [tval_mul, Finset.sum_eq_single (.inr (.inl ())) _ (by simp)]
  · rfl
  · rintro y _ hy; rcases y with ⟨⟩ | ⟨⟩ | _ | _ <;>
      first | exact zero_mul _ | exact mul_zero _ | exact absurd rfl hy

private lemma tval_xp :
    TwistEnd.val (cmpAbqData R D) (cmpAbqXP R D) (.inl ()) (.inr (.inl ())) = p1V R (xP R) := rfl

private lemma tval_yp :
    TwistEnd.val (cmpAbqData R D) (cmpAbqYP R D) (.inl ()) (.inr (.inl ())) = p1V R (yP R) := rfl

private lemma tval_h0 (r : AbqR0) :
    TwistEnd.val (cmpAbqData R D) (cmpAbqH0 R D H) (.inl ()) (.inr (.inr (.inr r))) =
      pVal R (predH1 R D H) .p1r r.1.1 := rfl

lemma sum_r0_abq_eq (f : R0Idx → (vAlg R).A) (hf : ∀ k : Fin 3, f ⟨.r0c k, rfl⟩ = 0) :
    ∑ r : R0Idx, f r = ∑ r : AbqR0, f (abqR0ToR0 r) := by
  let e : AbqR0 ≃ { r : R0Idx // ¬ isCIdx r.1 = true } :=
    { toFun := fun ⟨⟨r, h⟩, hr⟩ ↦ ⟨⟨r, hr⟩, h⟩
      invFun := fun ⟨⟨r, hr⟩, h⟩ ↦ ⟨⟨r, h⟩, hr⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [sum_subtype_of_zero (fun r : R0Idx ↦ ¬ isCIdx r.1 = true) f fun ⟨r, hrv⟩ hr ↦ by
    cases r with | r0c k => exact hf k | r1c _ => simp [PredIdx.vert] at hrv | _ => simp [isCIdx] at hr]
  exact (Fintype.sum_equiv e (fun r ↦ f (abqR0ToR0 r)) (fun r ↦ f r.1) (fun _ ↦ rfl)).symm

lemma sum_r1_abq_eq (f : R1Idx → (vAlg R).A) (hf : ∀ l : Fin 4, f ⟨.r1c l, rfl⟩ = 0) :
    ∑ j : R1Idx, f j = ∑ j : AbqR1, f (abqR1ToR1 j) := by
  let e : AbqR1 ≃ { j : R1Idx // ¬ isCIdx j.1 = true } :=
    { toFun := fun ⟨⟨j, h⟩, hj⟩ ↦ ⟨⟨j, hj⟩, h⟩
      invFun := fun ⟨⟨j, hj⟩, h⟩ ↦ ⟨⟨j, h⟩, hj⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [sum_subtype_of_zero (fun j : R1Idx ↦ ¬ isCIdx j.1 = true) f fun ⟨j, hjv⟩ hj ↦ by
    cases j with | r1c l => exact hf l | r0c _ => simp [PredIdx.vert] at hjv | _ => simp [isCIdx] at hj]
  exact (Fintype.sum_equiv e (fun j ↦ f (abqR1ToR1 j)) (fun j ↦ f j.1) (fun _ ↦ rfl)).symm

lemma pVal_predYR_r0c_eq (k : Fin 3) (j : R1Idx) :
    pVal R (predYR R D) (.r0c k) j.1 = if j = ⟨.r1c k.succ, rfl⟩ then eV R 4 else 0 := by
  rcases j with ⟨j, hjj⟩
  change pVal R (predYR R D) (⟨.r0c k, rfl⟩ : R0Idx).1 (⟨j, hjj⟩ : R1Idx).1 = _
  rw [pVal_predYR_r0_r1]
  cases j with
  | r1c m => fin_cases k <;> fin_cases m <;> simp only [Fin.succ, Subtype.mk.injEq, PredIdx.r1c.injEq, Fin.mk.injEq, Nat.reduceEqDiff, ↓reduceIte] <;> rfl
  | r1a m | r1b m => fin_cases k <;> fin_cases m <;> simp [reduceCtorEq] <;> rfl
  | r1qx | r1qy | r1qr => fin_cases k <;> simp [reduceCtorEq] <;> rfl
  | _ => simp [PredIdx.vert] at hjj

lemma pVal_predXR_r0c_eq (k : Fin 3) (j : R1Idx) :
    pVal R (predXR R D) (.r0c k) j.1 = if j = ⟨.r1c k.castSucc, rfl⟩ then eV R 4 else 0 := by
  rcases j with ⟨j, hjj⟩
  change pVal R (predXR R D) (⟨.r0c k, rfl⟩ : R0Idx).1 (⟨j, hjj⟩ : R1Idx).1 = _
  rw [pVal_predXR_r0_r1]
  cases j with
  | r1c m => fin_cases k <;> fin_cases m <;> simp only [Fin.castSucc, Subtype.mk.injEq, PredIdx.r1c.injEq, Fin.mk.injEq, Nat.reduceEqDiff, ↓reduceIte] <;> rfl
  | r1a m | r1b m => fin_cases k <;> fin_cases m <;> simp [reduceCtorEq] <;> rfl
  | r1qx | r1qy | r1qr => fin_cases k <;> simp [reduceCtorEq] <;> rfl
  | _ => simp [PredIdx.vert] at hjj

private lemma hrm1_mc_sum_aux (p : PredRm1Idx) (hp : p.deg = 0) (f : Rm1AbqIdx → (vAlg R).A) :
    (vAlg R).d (∑ q : Rm1AbqIdx, predRm1Delta R D p (rm1AbqToRm1 q) * f q) =
      -(∑ s : Rm1AbqIdx, predRm1Delta R D p (rm1AbqToRm1 s) *
        ((∑ q : Rm1AbqIdx, (rm1AbqData R D).δ s q * f q) + ((rm1AbqToRm1 s).deg.negOnePow : ℤ) • (vAlg R).d (f s))) -
      ∑ s : { s : PredRm1Idx // isCRm1 s = true }, predRm1Delta R D p s.1 *
        ∑ q : Rm1AbqIdx, predRm1Delta R D s.1 (rm1AbqToRm1 q) * f q := by
  have hmc : ∀ q : Rm1AbqIdx, (vAlg R).d (predRm1Delta R D p (rm1AbqToRm1 q)) =
      -(∑ s : PredRm1Idx, predRm1Delta R D p s * predRm1Delta R D s (rm1AbqToRm1 q)) := fun q ↦ by
    have h := (predRm1Data R D).mc p (rm1AbqToRm1 q)
    change (∑ s, predRm1Delta R D p s * predRm1Delta R D s (rm1AbqToRm1 q)) +
      ((p.deg).negOnePow : ℤ) • (vAlg R).d (predRm1Delta R D p (rm1AbqToRm1 q)) = 0 at h
    rw [hp, np_0_g, one_zsmul] at h; exact eq_neg_of_add_eq_zero_right h
  have hsg : ∀ q : Rm1AbqIdx, (((rm1AbqToRm1 q).deg - p.deg + 1).negOnePow : ℤ) = -((rm1AbqToRm1 q).deg.negOnePow : ℤ) := fun q ↦ by
    rw [hp, sub_zero, Int.negOnePow_add, Int.negOnePow_one, Units.val_mul, Units.val_neg, Units.val_one]; ring
  rw [map_sum]
  have ht : ∀ q : Rm1AbqIdx, (vAlg R).d (predRm1Delta R D p (rm1AbqToRm1 q) * f q) =
      -(∑ s : PredRm1Idx, predRm1Delta R D p s * predRm1Delta R D s (rm1AbqToRm1 q) * f q) -
        predRm1Delta R D p (rm1AbqToRm1 q) * (((rm1AbqToRm1 q).deg.negOnePow : ℤ) • (vAlg R).d (f q)) := fun q ↦ by
    have hdm : predRm1Delta R D p (rm1AbqToRm1 q) ∈ (vAlg R).grading ((rm1AbqToRm1 q).deg - p.deg + 1) :=
      (predRm1Data R D).δ_mem p (rm1AbqToRm1 q)
    rw [DGA.leibniz_left (vAlg R) hdm (f q),
      hmc q, hsg q, neg_mul, Finset.sum_mul, neg_smul, ← mul_smul_comm, ← sub_eq_add_neg]
  simp_rw [ht, Finset.sum_sub_distrib, Finset.sum_neg_distrib, mul_assoc]
  rw [Finset.sum_comm]
  let eS : Rm1AbqIdx ⊕ { s : PredRm1Idx // isCRm1 s = true } ≃ PredRm1Idx :=
    { toFun := fun | .inl s => rm1AbqToRm1 s | .inr s => s.1
      invFun := fun s ↦ if hs : isCRm1 s = true then .inr ⟨s, hs⟩ else match s, hs with
        | .r0x ⟨i, hi⟩, h => .inl (.inl ⟨⟨i, h⟩, hi⟩)
        | .r0y ⟨i, hi⟩, h => .inl (.inr (.inl ⟨⟨i, h⟩, hi⟩))
        | .r0r ⟨j, hj⟩, h => .inl (.inr (.inr ⟨⟨j, h⟩, hj⟩))
      left_inv := fun
        | .inl (.inl ⟨⟨_, h⟩, _⟩) | .inl (.inr (.inl ⟨⟨_, h⟩, _⟩)) | .inl (.inr (.inr ⟨⟨_, h⟩, _⟩)) => by simp [isCRm1, h]
        | .inr ⟨_, h⟩ => by simp [h]
      right_inv := fun s ↦ by by_cases h : isCRm1 s = true <;> (try simp [h]); cases s <;> simp [isCRm1, h] }
  rw [← Fintype.sum_equiv eS _ _ (fun _ ↦ rfl), Fintype.sum_sum_type]
  simp only [eS, Equiv.coe_fn_mk, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  exact (fun {G : Type} [AddCommGroup G] (a b c : G) ↦ (by abel : -(a + b) - c = -(a + c) - b)) _ _ _

private lemma hsum_cmpT (f : { q : Fin 12 × CmpAbqIdx // cmpAbqVert q.2 = (cmpAbqRel3SlotData R D H).sv q.1 } → (vAlg R).A) :
    ∑ q, f q =
      f ⟨(0, .inl ()), rfl⟩ + f ⟨(1, .inl ()), rfl⟩ + f ⟨(2, .inl ()), rfl⟩ +
      f ⟨(3, .inr (.inl ())), rfl⟩ + f ⟨(4, .inr (.inl ())), rfl⟩ +
      (∑ p : Rm1AbqIdx, f ⟨(5, .inr (.inr (.inl p))), rfl⟩) +
      (∑ p : Rm1AbqIdx, f ⟨(6, .inr (.inr (.inl p))), rfl⟩) +
      (∑ p : Rm1AbqIdx, f ⟨(7, .inr (.inr (.inl p))), rfl⟩) +
      (∑ p : Rm1AbqIdx, f ⟨(8, .inr (.inr (.inl p))), rfl⟩) +
      (∑ r : AbqR0, f ⟨(9, .inr (.inr (.inr r))), rfl⟩) +
      (∑ r : AbqR0, f ⟨(10, .inr (.inr (.inr r))), rfl⟩) +
      (∑ r : AbqR0, f ⟨(11, .inr (.inr (.inr r))), rfl⟩) := by
  let I := Fin 3 ⊕ Fin 2 ⊕ (Fin 4 × Rm1AbqIdx) ⊕ (Fin 3 × AbqR0)
  let e : I ≃ { q : Fin 12 × CmpAbqIdx // cmpAbqVert q.2 = (cmpAbqRel3SlotData R D H).sv q.1 } :=
    { toFun := fun
        | .inl 0 => ⟨(0, .inl ()), rfl⟩ | .inl 1 => ⟨(1, .inl ()), rfl⟩ | .inl 2 => ⟨(2, .inl ()), rfl⟩
        | .inr (.inl 0) => ⟨(3, .inr (.inl ())), rfl⟩ | .inr (.inl 1) => ⟨(4, .inr (.inl ())), rfl⟩
        | .inr (.inr (.inl (0, p))) => ⟨(5, .inr (.inr (.inl p))), rfl⟩
        | .inr (.inr (.inl (1, p))) => ⟨(6, .inr (.inr (.inl p))), rfl⟩
        | .inr (.inr (.inl (2, p))) => ⟨(7, .inr (.inr (.inl p))), rfl⟩
        | .inr (.inr (.inl (3, p))) => ⟨(8, .inr (.inr (.inl p))), rfl⟩
        | .inr (.inr (.inr (0, r))) => ⟨(9, .inr (.inr (.inr r))), rfl⟩
        | .inr (.inr (.inr (1, r))) => ⟨(10, .inr (.inr (.inr r))), rfl⟩
        | .inr (.inr (.inr (2, r))) => ⟨(11, .inr (.inr (.inr r))), rfl⟩
      invFun := fun ⟨⟨⟨bn, _⟩, y⟩, _⟩ ↦ match bn, y with
        | 0, .inl () => .inl 0 | 1, .inl () => .inl 1 | 2, .inl () => .inl 2
        | 3, .inr (.inl ()) => .inr (.inl 0) | 4, .inr (.inl ()) => .inr (.inl 1)
        | 5, .inr (.inr (.inl p)) => .inr (.inr (.inl (0, p)))
        | 6, .inr (.inr (.inl p)) => .inr (.inr (.inl (1, p)))
        | 7, .inr (.inr (.inl p)) => .inr (.inr (.inl (2, p)))
        | 8, .inr (.inr (.inl p)) => .inr (.inr (.inl (3, p)))
        | 9, .inr (.inr (.inr r)) => .inr (.inr (.inr (0, r)))
        | 10, .inr (.inr (.inr r)) => .inr (.inr (.inr (1, r)))
        | 11, .inr (.inr (.inr r)) => .inr (.inr (.inr (2, r)))
        | _, _ => .inl 0
      left_inv := fun
        | .inl k | .inr (.inl k) | .inr (.inr (.inl (k, _))) | .inr (.inr (.inr (k, _))) => by fin_cases k <;> rfl
      right_inv := fun ⟨⟨⟨bn, hbn⟩, y⟩, hvy⟩ ↦ by
        interval_cases bn <;> rcases y with ⟨⟩ | ⟨⟩ | _ | _ <;> first | rfl | simp [cmpAbqVert, cmpAbqRel3SlotData, mkRel3SlotData, rel3SlotVert] at hvy }
  rw [← Fintype.sum_equiv e (fun i ↦ f (e i)) f (fun _ ↦ rfl)]
  change ∑ i : (Fin 3) ⊕ (Fin 2) ⊕ (Fin 4 × Rm1AbqIdx) ⊕ (Fin 3 × AbqR0), f (e i) = _
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three,
    Fin.sum_univ_four, e, Equiv.coe_fn_mk, add_assoc]

private lemma hd_cmpT_911 (y : (module (cmpT R D H)).M) (b : Fin 3) (r : AbqR0) :
    ent (cmpT R D H) ((module (cmpT R D H)).d y) ⟨(⟨9 + b.1, by omega⟩, .inr (.inr (.inr r))), by fin_cases b <;> rfl⟩ =
      (∑ s : AbqR0, p1PredDelta R D r.1.1 s.1.1 *
          ent (cmpT R D H) y ⟨(⟨9 + b.1, by omega⟩, .inr (.inr (.inr s))), by fin_cases b <;> rfl⟩) +
        ((r.1.1.deg).negOnePow : ℤ) • (vAlg R).d
          (ent (cmpT R D H) y ⟨(⟨9 + b.1, by omega⟩, .inr (.inr (.inr r))), by fin_cases b <;> rfl⟩) := by
  have hmk : (⟨9 + 0, by omega⟩ : Fin 12) = 9 ∧ (⟨9 + 1, by omega⟩ : Fin 12) = 10 ∧
      (⟨9 + 2, by omega⟩ : Fin 12) = 11 := ⟨rfl, rfl, rfl⟩
  rw [ent_d, hsum_cmpT]
  fin_cases b <;> simp only [cmpT, induceSlot, sgn, cmpAbqDeg, hmk,
      show (cmpAbqRel3SlotData R D H).sd 9 = 0 from rfl,
      show (cmpAbqRel3SlotData R D H).sd 10 = 0 from rfl,
      show (cmpAbqRel3SlotData R D H).sd 11 = 0 from rfl,
      (cmpSm_ge9 R D H _).1, (cmpSm_ge9 R D H _).2.1, (cmpSm_ge9 R D H _).2.2,
      tval_zero, Fin.reduceEq, ↓reduceIte, zero_mul, mul_zero, add_zero, zero_add,
      Finset.sum_const_zero, np_0_g, one_zsmul] <;> rfl

private lemma hd_cmpT_58 (y : (module (cmpT R D H)).M) (k : Fin 4) (p : Rm1AbqIdx) :
    ent (cmpT R D H) ((module (cmpT R D H)).d y) ⟨(⟨5 + k.1, by omega⟩, .inr (.inr (.inl p))), by fin_cases k <;> rfl⟩ =
      -((∑ q : Rm1AbqIdx, (rm1AbqData R D).δ p q *
          ent (cmpT R D H) y ⟨(⟨5 + k.1, by omega⟩, .inr (.inr (.inl q))), by fin_cases k <;> rfl⟩) +
        ((rm1AbqToRm1 p).deg.negOnePow : ℤ) • (vAlg R).d
          (ent (cmpT R D H) y ⟨(⟨5 + k.1, by omega⟩, .inr (.inr (.inl p))), by fin_cases k <;> rfl⟩)) +
      match k.1, p with
      | 0, .inr (.inl r) => ent (cmpT R D H) y ⟨(9, .inr (.inr (.inr r))), rfl⟩
      | 1, .inl r => ent (cmpT R D H) y ⟨(9, .inr (.inr (.inr r))), rfl⟩
      | 1, .inr (.inl r) => -ent (cmpT R D H) y ⟨(10, .inr (.inr (.inr r))), rfl⟩
      | 2, .inl r => ent (cmpT R D H) y ⟨(10, .inr (.inr (.inr r))), rfl⟩
      | 2, .inr (.inl r) => -ent (cmpT R D H) y ⟨(11, .inr (.inr (.inr r))), rfl⟩
      | 3, .inl r => ent (cmpT R D H) y ⟨(11, .inr (.inr (.inr r))), rfl⟩
      | _, _ => 0 := by
  have hsg : ∀ z : ℤ, ((1 + z).negOnePow : ℤ) = -(z.negOnePow : ℤ) := fun z ↦ by
    rw [Int.negOnePow_add, Int.negOnePow_one, Units.val_mul, Units.val_neg, Units.val_one]; ring
  have hxr : ∀ (f : AbqR0 → (vAlg R).A), (∀ r, eV R r.1.1.base * f r = f r) →
      ∀ (r : AbqR0), ∑ s : AbqR0, TwistEnd.val (cmpAbqData R D) (cmpAbqXR R D) (.inr (.inr (.inl (.inl r)))) (.inr (.inr (.inr s))) *
        f s = f r := fun f hf r ↦ by
    rw [Finset.sum_eq_single r (fun s _ hs ↦ by dsimp only [TwistEnd.val, cmpAbqXR, mkCmpMat]; rw [if_neg hs.symm, zero_mul]) (by simp)]
    dsimp only [TwistEnd.val, cmpAbqXR, mkCmpMat]; rw [if_pos rfl]; exact hf r
  have hyr : ∀ (f : AbqR0 → (vAlg R).A), (∀ r, eV R r.1.1.base * f r = f r) →
      ∀ (r : AbqR0), ∑ s : AbqR0, TwistEnd.val (cmpAbqData R D) (cmpAbqYR R D) (.inr (.inr (.inl (.inr (.inl r))))) (.inr (.inr (.inr s))) *
        f s = f r := fun f hf r ↦ by
    rw [Finset.sum_eq_single r (fun s _ hs ↦ by dsimp only [TwistEnd.val, cmpAbqYR, mkCmpMat]; rw [if_neg hs.symm, zero_mul]) (by simp)]
    dsimp only [TwistEnd.val, cmpAbqYR, mkCmpMat]; rw [if_pos rfl]; exact hf r
  have hmk : (⟨5 + 0, by omega⟩ : Fin 12) = 5 ∧ (⟨5 + 1, by omega⟩ : Fin 12) = 6 ∧
      (⟨5 + 2, by omega⟩ : Fin 12) = 7 ∧ (⟨5 + 3, by omega⟩ : Fin 12) = 8 := ⟨rfl, rfl, rfl, rfl⟩
  rw [ent_d, hsum_cmpT]
  fin_cases k
  · simp only [cmpT_delta, cmpT_sgn, cmpAbqDeg, cmpAbqDelta, hmk,
      show (cmpAbqRel3SlotData R D H).sd 5 = 1 from rfl, cmpSm_5,
      tval_zero, Fin.reduceEq, ↓reduceIte, zero_mul, mul_zero, add_zero, zero_add,
      Finset.sum_const_zero, np_1_g, neg_one_zsmul, one_zsmul, neg_mul, Finset.sum_neg_distrib, hsg, neg_smul, ← neg_add]
    rcases p with r | r | j
    · simp only [TwistEnd.val, cmpAbqYR, mkCmpMat, zero_mul, Finset.sum_const_zero, add_zero]; abel
    · rw [hyr _ (fun s ↦ f_ent (cmpT R D H) y ⟨(9, .inr (.inr (.inr s))), rfl⟩) r]
      exact (fun {G : Type} [AddCommGroup G] (a b c : G) ↦ (by abel : -a + c + -b = -(a + b) + c)) _ _ _
    · simp only [TwistEnd.val, cmpAbqYR, mkCmpMat, zero_mul, Finset.sum_const_zero, add_zero]; abel
  · simp only [cmpT_delta, cmpT_sgn, cmpAbqDeg, cmpAbqDelta, hmk,
      show (cmpAbqRel3SlotData R D H).sd 6 = 1 from rfl, cmpSm_6,
      tval_zero, tval_neg, Fin.reduceEq, ↓reduceIte, zero_mul, mul_zero, add_zero, zero_add,
      Finset.sum_const_zero, np_1_g, neg_one_zsmul, one_zsmul, neg_mul, Finset.sum_neg_distrib, hsg, neg_smul, ← neg_add]
    rcases p with r | r | j
    · rw [hxr _ (fun s ↦ f_ent (cmpT R D H) y ⟨(9, .inr (.inr (.inr s))), rfl⟩) r]
      simp only [TwistEnd.val, cmpAbqYR, mkCmpMat, zero_mul, Finset.sum_const_zero, neg_zero, add_zero]; abel
    · rw [hyr _ (fun s ↦ f_ent (cmpT R D H) y ⟨(10, .inr (.inr (.inr s))), rfl⟩) r]
      simp only [TwistEnd.val, cmpAbqXR, mkCmpMat, zero_mul, Finset.sum_const_zero, add_zero]; abel
    · simp only [TwistEnd.val, cmpAbqXR, cmpAbqYR, mkCmpMat, zero_mul, Finset.sum_const_zero, neg_zero, add_zero]; abel
  · simp only [cmpT_delta, cmpT_sgn, cmpAbqDeg, cmpAbqDelta, hmk,
      show (cmpAbqRel3SlotData R D H).sd 7 = 1 from rfl, cmpSm_7,
      tval_zero, tval_neg, Fin.reduceEq, ↓reduceIte, zero_mul, mul_zero, add_zero, zero_add,
      Finset.sum_const_zero, np_1_g, neg_one_zsmul, one_zsmul, neg_mul, Finset.sum_neg_distrib, hsg, neg_smul, ← neg_add]
    rcases p with r | r | j
    · rw [hxr _ (fun s ↦ f_ent (cmpT R D H) y ⟨(10, .inr (.inr (.inr s))), rfl⟩) r]
      simp only [TwistEnd.val, cmpAbqYR, mkCmpMat, zero_mul, Finset.sum_const_zero, neg_zero, add_zero]; abel
    · rw [hyr _ (fun s ↦ f_ent (cmpT R D H) y ⟨(11, .inr (.inr (.inr s))), rfl⟩) r]
      simp only [TwistEnd.val, cmpAbqXR, mkCmpMat, zero_mul, Finset.sum_const_zero, add_zero]; abel
    · simp only [TwistEnd.val, cmpAbqXR, cmpAbqYR, mkCmpMat, zero_mul, Finset.sum_const_zero, neg_zero, add_zero]; abel
  · simp only [cmpT_delta, cmpT_sgn, cmpAbqDeg, cmpAbqDelta, hmk,
      show (cmpAbqRel3SlotData R D H).sd 8 = 1 from rfl, cmpSm_8,
      tval_zero, Fin.reduceEq, ↓reduceIte, zero_mul, mul_zero, add_zero, zero_add,
      Finset.sum_const_zero, np_1_g, neg_one_zsmul, one_zsmul, neg_mul, Finset.sum_neg_distrib, hsg, neg_smul, ← neg_add]
    rcases p with r | r | j
    · rw [hxr _ (fun s ↦ f_ent (cmpT R D H) y ⟨(11, .inr (.inr (.inr s))), rfl⟩) r]
      exact (fun {G : Type} [AddCommGroup G] (a b c : G) ↦ (by abel : -a + c + -b = -(a + b) + c)) _ _ _
    · simp only [TwistEnd.val, cmpAbqXR, mkCmpMat, zero_mul, Finset.sum_const_zero, add_zero]; abel
    · simp only [TwistEnd.val, cmpAbqXR, mkCmpMat, zero_mul, Finset.sum_const_zero, add_zero]; abel

private lemma hd_cmpT_4 (y : (module (cmpT R D H)).M) :
    ent (cmpT R D H) ((module (cmpT R D H)).d y) ⟨(4, .inr (.inl ())), rfl⟩ =
      -(vAlg R).d (ent (cmpT R D H) y ⟨(4, .inr (.inl ())), rfl⟩) +
        ∑ r : AbqR0, pVal R (predH1 R D H) .p1x r.1.1 * ent (cmpT R D H) y ⟨(10, .inr (.inr (.inr r))), rfl⟩ := by
  rw [ent_d, hsum_cmpT]
  simp only [cmpT_delta, cmpT_sgn, show (cmpAbqRel3SlotData R D H).sd 4 = 1 from rfl, cmpSm_4,
    tval_zero, tval_h1_xr, cmpAbqDeg, cmpAbqDelta,
    Fin.reduceEq, ↓reduceIte, zero_mul, add_zero, zero_add, smul_zero,
    Finset.sum_const_zero, np_1_g, neg_one_zsmul]
  exact add_comm _ _

private lemma hd_cmpT_2 (y : (module (cmpT R D H)).M) :
    ent (cmpT R D H) ((module (cmpT R D H)).d y) ⟨(2, .inl ()), rfl⟩ =
      (vAlg R).d (ent (cmpT R D H) y ⟨(2, .inl ()), rfl⟩) - p1V R (xP R) * ent (cmpT R D H) y ⟨(4, .inr (.inl ())), rfl⟩ +
        p1V R (xP R) * (∑ p : Rm1AbqIdx, eH0 R D H (rm1AbqToRm1 p) * ent (cmpT R D H) y ⟨(7, .inr (.inr (.inl p))), rfl⟩) +
        p1V R (yP R) * (∑ p : Rm1AbqIdx, eH0 R D H (rm1AbqToRm1 p) * ent (cmpT R D H) y ⟨(8, .inr (.inr (.inl p))), rfl⟩) -
        ∑ r : AbqR0, pVal R (predH1 R D H) .p1r r.1.1 * ent (cmpT R D H) y ⟨(11, .inr (.inr (.inr r))), rfl⟩ := by
  rw [ent_d, hsum_cmpT]
  simp only [cmpT_delta, cmpT_sgn, show (cmpAbqRel3SlotData R D H).sd 2 = 2 from rfl, cmpSm_2,
    tval_zero, tval_neg, tval_xp, tval_h0, tval_xp_h1, tval_yp_h1, cmpAbqDeg, cmpAbqDelta,
    Fin.reduceEq, ↓reduceIte, zero_mul, add_zero, zero_add, smul_zero, Finset.sum_const_zero,
    np_2_g, one_zsmul, neg_mul, Finset.sum_neg_distrib, mul_assoc, ← Finset.mul_sum]
  abel

private lemma hd_cmpT_3 (y : (module (cmpT R D H)).M) :
    ent (cmpT R D H) ((module (cmpT R D H)).d y) ⟨(3, .inr (.inl ())), rfl⟩ =
      -(vAlg R).d (ent (cmpT R D H) y ⟨(3, .inr (.inl ())), rfl⟩) +
        ∑ r : AbqR0, pVal R (predH1 R D H) .p1x r.1.1 * ent (cmpT R D H) y ⟨(9, .inr (.inr (.inr r))), rfl⟩ := by
  rw [ent_d, hsum_cmpT]
  simp only [cmpT_delta, cmpT_sgn, show (cmpAbqRel3SlotData R D H).sd 3 = 1 from rfl, cmpSm_3,
    tval_zero, tval_h1_xr, cmpAbqDeg, cmpAbqDelta,
    Fin.reduceEq, ↓reduceIte, zero_mul, add_zero, zero_add, smul_zero,
    Finset.sum_const_zero, np_1_g, neg_one_zsmul]
  exact add_comm _ _

private lemma hd_cmpT_0 (y : (module (cmpT R D H)).M) :
    ent (cmpT R D H) ((module (cmpT R D H)).d y) ⟨(0, .inl ()), rfl⟩ =
      (vAlg R).d (ent (cmpT R D H) y ⟨(0, .inl ()), rfl⟩) - p1V R (yP R) * ent (cmpT R D H) y ⟨(3, .inr (.inl ())), rfl⟩ +
        p1V R (xP R) * (∑ p : Rm1AbqIdx, eH0 R D H (rm1AbqToRm1 p) * ent (cmpT R D H) y ⟨(5, .inr (.inr (.inl p))), rfl⟩) +
        ∑ r : AbqR0, pVal R (predH1 R D H) .p1r r.1.1 * ent (cmpT R D H) y ⟨(9, .inr (.inr (.inr r))), rfl⟩ := by
  rw [ent_d, hsum_cmpT]
  simp only [cmpT_delta, cmpT_sgn, show (cmpAbqRel3SlotData R D H).sd 0 = 2 from rfl, cmpSm_0,
    tval_zero, tval_neg, tval_xp, tval_yp, tval_h0, tval_xp_h1, cmpAbqDeg, cmpAbqDelta,
    Fin.reduceEq, ↓reduceIte, zero_mul, add_zero, zero_add, smul_zero, Finset.sum_const_zero,
    np_2_g, one_zsmul, neg_mul, Finset.sum_neg_distrib, mul_assoc, ← Finset.mul_sum]
  abel

private lemma hd_cmpT_1 (y : (module (cmpT R D H)).M) :
    ent (cmpT R D H) ((module (cmpT R D H)).d y) ⟨(1, .inl ()), rfl⟩ =
      (vAlg R).d (ent (cmpT R D H) y ⟨(1, .inl ()), rfl⟩) - p1V R (xP R) * ent (cmpT R D H) y ⟨(3, .inr (.inl ())), rfl⟩ + p1V R (yP R) * ent (cmpT R D H) y ⟨(4, .inr (.inl ())), rfl⟩ +
        p1V R (xP R) * (∑ p : Rm1AbqIdx, eH0 R D H (rm1AbqToRm1 p) * ent (cmpT R D H) y ⟨(6, .inr (.inr (.inl p))), rfl⟩) -
        ∑ r : AbqR0, pVal R (predH1 R D H) .p1r r.1.1 * ent (cmpT R D H) y ⟨(10, .inr (.inr (.inr r))), rfl⟩ := by
  rw [ent_d, hsum_cmpT]
  simp only [cmpT_delta, cmpT_sgn, show (cmpAbqRel3SlotData R D H).sd 1 = 2 from rfl, cmpSm_1,
    tval_zero, tval_neg, tval_xp, tval_yp, tval_h0, tval_xp_h1, cmpAbqDeg, cmpAbqDelta,
    Fin.reduceEq, ↓reduceIte, zero_mul, add_zero, zero_add, smul_zero, Finset.sum_const_zero,
    np_2_g, one_zsmul, neg_mul, Finset.sum_neg_distrib, mul_assoc, ← Finset.mul_sum]
  abel

private abbrev cmpZ1 (k : Fin 3) (r : R0Idx) : (vAlg R).A :=
  if k = 2 then 0 else cmpF1 R D H N k r - cmpG1 R k r

private abbrev cmpZ0 (k : Fin 4) (p : PredRm1Idx) : (vAlg R).A :=
  if k = 3 then 0
  else (cmpF0 R D H N k p - cmpG0 R D k p) +
    (if k = 2 then (match p with | .r0y r => cmpK1 R D H N U r | _ => 0) else 0)

set_option maxHeartbeats 8000000 in
/-- Steps 1–2 of `exists_predGamma`: solve the normalized ABQ comparison cocycle. -/
private lemma exists_predGamma_step12 :
    ∃ (yb1 : Fin 3 → AbqR0 → (vAlg R).A) (yb0 : Fin 4 → Rm1AbqIdx → (vAlg R).A),
      (∀ k p, VSpec R p.base 4 (-1 - p.deg) (cmpZ0 R D H N U k p)) ∧
      (∀ k p, (∑ q : PredRm1Idx, predRm1Delta R D p q * cmpZ0 R D H N U k q) +
        ((p.deg).negOnePow : ℤ) • (vAlg R).d (cmpZ0 R D H N U k p) = cmpKron R (cmpZ1 R D H N) k p) ∧
      (∀ r, yb1 2 r = 0) ∧
      (∀ p, yb0 3 p = 0) ∧
      (∀ b r, VSpec R r.1.1.base 4 (-1 - r.1.1.deg) (yb1 b r)) ∧
      (∀ a p, VSpec R (rm1AbqToRm1 p).base 4 (-2 - (rm1AbqToRm1 p).deg) (yb0 a p)) ∧
      (∀ a p, (∑ q : Rm1AbqIdx, (rm1AbqData R D).δ p q * yb0 a q) +
        ((rm1AbqToRm1 p).deg.negOnePow : ℤ) • (vAlg R).d (yb0 a p) =
          -cmpZ0 R D H N U a (rm1AbqToRm1 p) +
            match a.1, p with
            | 0, .inr (.inl r) => yb1 0 r
            | 1, .inl r => yb1 0 r | 1, .inr (.inl r) => -yb1 1 r
            | 2, .inl r => yb1 1 r | 2, .inr (.inl r) => -yb1 2 r
            | 3, .inl r => yb1 2 r | _, _ => 0) ∧
      (∀ b r, (∑ s : AbqR0, p1PredDelta R D r.1.1 s.1.1 * yb1 b s) +
        ((r.1.1.deg).negOnePow : ℤ) • (vAlg R).d (yb1 b r) = cmpZ1 R D H N b (abqR0ToR0 r)) ∧
      ∃ (c1 : Fin 2 → (vAlg R).A) (c0 : Fin 3 → (vAlg R).A),
        (∀ k, VSpec R 1 4 (-2) (c1 k)) ∧ (∀ k, VSpec R 0 4 (-3) (c0 k)) ∧
        (∀ k : Fin 2, (vAlg R).d (c1 k) =
          (∑ r : AbqR0, pVal R (predH1 R D H) .p1x r.1.1 * yb1 k.castSucc r) -
            (cmpFP1 R D H N k - cmpGP1 R D H k)) ∧
        (∀ k : Fin 3, (vAlg R).d (c0 k) +
          (p1V R (xP R) * (∑ p : Rm1AbqIdx, eH0 R D H (rm1AbqToRm1 p) * yb0 k.castSucc p) +
            match k.1 with
            | 0 => -(p1V R (yP R) * c1 0) + ∑ r : AbqR0, pVal R (predH1 R D H) .p1r r.1.1 * yb1 0 r
            | 1 => -(p1V R (xP R) * c1 0) + p1V R (yP R) * c1 1 -
                ∑ r : AbqR0, pVal R (predH1 R D H) .p1r r.1.1 * yb1 1 r
            | _ => -(p1V R (xP R) * c1 1) +
                p1V R (yP R) * (∑ p : Rm1AbqIdx, eH0 R D H (rm1AbqToRm1 p) * yb0 3 p) -
                ∑ r : AbqR0, pVal R (predH1 R D H) .p1r r.1.1 * yb1 2 r) =
          (cmpFP0 R D H N k - cmpGP0 R D H k) +
          (if k = 2 then -(p1V R (yP R) * ∑ p : PredRm1Idx, eH0 R D H p * cmpK0 R D U p) +
            ∑ r : R0Idx, pVal R (predH1 R D H) .p1r r.1 * cmpK1 R D H N U r else 0)) := by
  let h0 := hDiff0 R D H; let hx := hDiff0X R D H; let hy := hDiff0Y R D H
  let z1 : Fin 3 → R0Idx → (vAlg R).A := fun k r ↦ if k = 2 then 0 else cmpF1 R D H N k r - cmpG1 R k r
  let z0 : Fin 4 → PredRm1Idx → (vAlg R).A := fun k p ↦
    if k = 3 then 0
    else (cmpF0 R D H N k p - cmpG0 R D k p) +
      (if k = 2 then (match p with | .r0y r => cmpK1 R D H N U r | _ => 0) else 0)
  let zP1 : Fin 2 → (vAlg R).A := fun k ↦ cmpFP1 R D H N k - cmpGP1 R D H k
  let zP0 : Fin 3 → (vAlg R).A := fun k ↦
    (cmpFP0 R D H N k - cmpGP0 R D H k) +
      (if k = 2 then -(p1V R (yP R) * ∑ p : PredRm1Idx, eH0 R D H p * cmpK0 R D U p) +
        ∑ r : R0Idx, pVal R (predH1 R D H) .p1r r.1 * cmpK1 R D H N U r else 0)
  -- Helper: `d(eH0 * f)` for any `f : PredRm1Idx → A` of degree `m - p.deg`.
  have hd_eH0 : ∀ {m : ℤ} (f : PredRm1Idx → (vAlg R).A),
      (∀ p, VSpec R p.base 4 (m - p.deg) (f p)) →
      (vAlg R).d (∑ p : PredRm1Idx, eH0 R D H p * f p) =
        ∑ p : PredRm1Idx, eH0 R D H p * ((∑ q : PredRm1Idx, predRm1Delta R D p q * f q) +
          ((p.deg).negOnePow : ℤ) • (vAlg R).d (f p)) := fun {m} f hf ↦ by
    rw [map_sum]
    have h1 : ∀ p, (vAlg R).d (eH0 R D H p * f p) =
        (∑ q : PredRm1Idx, eH0 R D H q * predRm1Delta R D q p) * f p +
          eH0 R D H p * (((p.deg).negOnePow : ℤ) • (vAlg R).d (f p)) := fun p ↦ by
      rw [DGA.leibniz_left (vAlg R) (eH0_spec R D H p).mem (f p), eH0_d R D H p, mul_smul_comm]
    rw [Finset.sum_congr rfl fun p _ ↦ h1 p, Finset.sum_add_distrib]
    simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact congrArg (· + _) Finset.sum_comm
  -- `d_{R0}` of `predXR * N.nu k` is `0`, `d_{R1}` of `N.nu k` is `0`.
  have hnu_cut : ∀ (k : Fin 3) (j : PredIdx), j.vert ≠ 3 → pVal R (N.nu k) j .e = 0 := fun k j hj ↦ by
    have h := congrArg (fun M ↦ pVal R M j .e) (N.nu_cut k).1
    rw [← h, show pVal R (pIdem R 3 * N.nu k) j .e = ∑ i : PredIdx, pVal R (pIdem R 3) j i * pVal R (N.nu k) i .e from rfl]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [val_pIdem]; split_ifs with h' <;> first | exact absurd h'.2 hj | exact zero_mul _
  have hnuR_cut : ∀ (k : Fin 4) (j : PredIdx), j.vert ≠ 2 → pVal R (N.nuR k) j .e = 0 := fun k j hj ↦ by
    have h := congrArg (fun M ↦ pVal R M j .e) (N.nuR_cut k).1
    rw [← h, show pVal R (pIdem R 2 * N.nuR k) j .e = ∑ i : PredIdx, pVal R (pIdem R 2) j i * pVal R (N.nuR k) i .e from rfl]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [val_pIdem]; split_ifs with h' <;> first | exact absurd h'.2 hj | exact zero_mul _
  have hxnu_mem : ∀ k : Fin 3, predXR R D * N.nu k ∈ TwistEnd.gr (p1PredData R D) 0 := fun k ↦ by
    simpa using SetLike.mul_mem_graded (predXR_mem R D) (N.nu_mem k)
  have hd_F1 : ∀ k r, (∑ s : R0Idx, p1PredDelta R D r.1 s.1 * cmpF1 R D H N k s) +
      ((r.1.deg).negOnePow : ℤ) • (vAlg R).d (cmpF1 R D H N k r) = 0 := fun k r ↦ by
    have h := d_pmat_col R D (hxnu_mem k) (v := 2) (fun j hj ↦ by
      rw [show pVal R (predXR R D * N.nu k) j .e = ∑ i : PredIdx, pVal R (predXR R D) j i * pVal R (N.nu k) i .e from rfl]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [pVal_predXR_cut R j i (Or.inl hj), zero_mul]) r.1 r.2
    have hd : pD R (predXR R D * N.nu k) = 0 := by
      have hl := (TwistEnd.dga (p1PredData R D)).leibniz 0 0 (predXR R D) (N.nu k) (predXR_mem R D) (N.nu_mem k)
      change pD R (predXR R D * N.nu k) = pD R (predXR R D) * N.nu k + (1 : ℤ) • (predXR R D * pD R (N.nu k)) at hl
      rw [hl, pD_predXR, N.d_nu k, zero_mul, mul_zero, smul_zero, add_zero]
    rw [hd] at h; exact h
  have hd_G1 : ∀ k r, (∑ s : R0Idx, p1PredDelta R D r.1 s.1 * cmpG1 R k s) +
      ((r.1.deg).negOnePow : ℤ) • (vAlg R).d (cmpG1 R k r) = 0 := fun k r ↦ by
    have h := d_r0_mul R D (predJ1 R) (p1V R (av R k)) (m₁ := 0) (fun s ↦ (predJ1_spec R s).cast_deg (by omega)) r
    rw [predJ1_d R D r, (VClosed0.ofC0 (c0_av R k)).closed, zero_mul, mul_zero, smul_zero, add_zero] at h
    exact (by simpa only [cmpG1] using h)
  have hd_F0 : ∀ k p, (∑ q : PredRm1Idx, predRm1Delta R D p q * cmpF0 R D H N k q) +
      ((p.deg).negOnePow : ℤ) • (vAlg R).d (cmpF0 R D H N k p) = cmpKron R (cmpF1 R D H N) k p := by
    intro k p
    have hnu_d : ∀ (a : Fin 3) (j : R1Idx),
        (∑ l : R1Idx, p1PredDelta R D j.1 l.1 * pVal R (N.nu a) l.1 .e) +
          ((j.1.deg).negOnePow : ℤ) • (vAlg R).d (pVal R (N.nu a) j.1 .e) = 0 := fun a j ↦ by
      have h := d_pmat_col R D (N.nu_mem a) (v := 3) (hnu_cut a) j.1 j.2; rw [N.d_nu a] at h; exact h
    have hnuR_d : ∀ (a : Fin 4) (r : R0Idx),
        (∑ s : R0Idx, p1PredDelta R D r.1 s.1 * pVal R (N.nuR a) s.1 .e) +
          ((r.1.deg).negOnePow : ℤ) • (vAlg R).d (pVal R (N.nuR a) r.1 .e) = pVal R (pD R (N.nuR a)) r.1 .e :=
      fun a r ↦ d_pmat_col R D (N.nuR_mem a) (v := 2) (hnuR_cut a) r.1 r.2
    have hmulX : ∀ (a : Fin 3) (r : R0Idx),
        ∑ j : R1Idx, pVal R (predXR R D) r.1 j.1 * pVal R (N.nu a) j.1 .e = pVal R (predXR R D * N.nu a) r.1 .e :=
      fun a r ↦ (sum_subtype_of_zero (fun j : PredIdx ↦ j.vert = 3)
        (fun j ↦ pVal R (predXR R D) r.1 j * pVal R (N.nu a) j .e)
        fun j hj ↦ by rw [pVal_predXR_cut R r.1 j (Or.inr hj), zero_mul]).symm
    have hmulY : ∀ (a : Fin 3) (r : R0Idx),
        ∑ j : R1Idx, pVal R (predYR R D) r.1 j.1 * pVal R (N.nu a) j.1 .e = pVal R (predYR R D * N.nu a) r.1 .e :=
      fun a r ↦ (sum_subtype_of_zero (fun j : PredIdx ↦ j.vert = 3)
        (fun j ↦ pVal R (predYR R D) r.1 j * pVal R (N.nu a) j .e)
        fun j hj ↦ by rw [pVal_predYR_cut R r.1 j (Or.inr hj), zero_mul]).symm
    rw [sum_predRm1Idx]
    cases p with
    | r0x r =>
      simp only [predRm1Delta, cmpF0, mul_zero, Finset.sum_const_zero, add_zero, PredRm1Idx.deg]
      rw [add_right_comm, hnuR_d k r]
      have hmk4 : ∀ k : Fin 4, (match k.1 with | 0 => pVal R (pD R (N.nuR 0)) r.1 .e | 1 => pVal R (pD R (N.nuR 1)) r.1 .e | 2 => pVal R (pD R (N.nuR 2)) r.1 .e | _ => pVal R (pD R (N.nuR 3)) r.1 .e) = pVal R (pD R (N.nuR k)) r.1 .e := fun k ↦ by fin_cases k <;> rfl
      rw [← hmk4 k]
      have hf4 : (0 : Fin 4).1 = 0 ∧ (1 : Fin 4).1 = 1 ∧ (2 : Fin 4).1 = 2 ∧ (3 : Fin 4).1 = 3 := by decide
      fin_cases k <;> dsimp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk]
      · simp only [mul_neg, Finset.sum_neg_distrib, hmulY 0 r, N.d_nuR0, cmpKron, hf4, add_neg_cancel]
      · simp only [hmulY 1 r, N.d_nuR1, cmpKron, cmpF1, hf4, Fin.isValue]; change (pVal R _ _ _ - pVal R _ _ _) + pVal R _ _ _ = _; abel
      · simp only [hmulY 2 r, N.d_nuR2, cmpKron, cmpF1, hf4, Fin.isValue]; change (pVal R _ _ _ - pVal R _ _ _) + pVal R _ _ _ = _; abel
      · simp only [mul_zero, Finset.sum_const_zero, add_zero, N.d_nuR3, cmpKron, cmpF1, hf4]
    | r0y r =>
      have hf4 : (0 : Fin 4).1 = 0 ∧ (1 : Fin 4).1 = 1 ∧ (2 : Fin 4).1 = 2 ∧ (3 : Fin 4).1 = 3 := by decide
      simp only [predRm1Delta, cmpF0, mul_zero, zero_mul, Finset.sum_const_zero, zero_add, add_zero, vd_zero, smul_zero]
      fin_cases k <;> dsimp only [Fin.isValue, Fin.val_mk] <;> simp only [hf4,
        neg_mul, mul_neg, neg_neg, mul_zero, Finset.sum_const_zero, Finset.sum_neg_distrib,
        hmulX, cmpKron, cmpF1]
    | r0r j =>
      have hsgn : ((j.1.deg - 1).negOnePow : ℤ) = -((j.1.deg).negOnePow : ℤ) := by
        rw [Int.negOnePow_sub, Int.negOnePow_one, Units.val_mul, Units.val_neg, Units.val_one]; ring
      simp only [predRm1Delta, cmpF0, zero_mul, Finset.sum_const_zero, zero_add, PredRm1Idx.deg, hsgn]
      fin_cases k <;> simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_ofNat,
        neg_mul, mul_neg, neg_neg, mul_zero, vd_neg, vd_zero, smul_neg, neg_smul, smul_zero, add_zero,
        Finset.sum_const_zero, Finset.sum_neg_distrib, ← neg_add, neg_eq_zero, hnu_d, cmpKron]
  have hd_G0 : ∀ k p, (∑ q : PredRm1Idx, predRm1Delta R D p q * cmpG0 R D k q) +
      ((p.deg).negOnePow : ℤ) • (vAlg R).d (cmpG0 R D k p) = cmpKron R (cmpG1 R) k p := by
    intro k p
    have m0 := fun (a : Fin 4) ↦ d_rm1_mul R D (predJ0 R D) (p1V R (avR R a)) (m₁ := 0) (fun q ↦ (predJ0_spec R D q).cast_deg (by omega)) p
    have mX := fun (a : Fin 3) ↦ d_rm1_mul R D (predJX R D) (p1V R (av R a)) (predJX_spec R D) p
    have mY := fun (a : Fin 3) ↦ d_rm1_mul R D (predJY R D) (p1V R (av R a)) (predJY_spec R D) p
    simp_rw [predJ0_d R D p, zero_mul, zero_add, np_0_g, one_zsmul] at m0
    simp_rw [predJX_d R D p, (VClosed0.ofC0 (c0_av R _)).closed, mul_zero, smul_zero, add_zero] at mX
    simp_rw [predJY_d R D p, (VClosed0.ofC0 (c0_av R _)).closed, mul_zero, smul_zero, add_zero] at mY
    fin_cases k <;> dsimp only [cmpG0, cmpKron, cmpG1, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_ofNat]
    · simp only [mul_add, Finset.sum_add_distrib, vd_add, smul_add]
      rw [show ∀ a b a' b' : (vAlg R).A, a + b + (a' + b') = (a + a') + (b + b') from fun _ _ _ _ ↦ by abel, m0 0, mY 0]
      rw [p1V_d, dp_pA]; cases p <;> simp [p1LabelBoundary, p1V_mul, sub_mul, mul_assoc]
    · simp only [mul_sub, Finset.sum_sub_distrib, vd_sub, smul_sub]
      rw [show ∀ a b c a' b' c' : (vAlg R).A, a - b - c + (a' - b' - c') = (a + a') - (b + b') - (c + c') from fun _ _ _ _ _ _ ↦ by abel,
        m0 1, mX 0, mY 1, p1V_d, dp_pA]
      cases p <;> simp [p1LabelBoundary, p1V_sub, p1V_mul, mul_sub, sub_mul, add_mul, mul_assoc] <;> abel
    · simp only [mul_sub, Finset.sum_sub_distrib, vd_sub, smul_sub]
      rw [show ∀ a b c a' b' c' : (vAlg R).A, a - b - c + (a' - b' - c') = (a + a') - (b + b') - (c + c') from fun _ _ _ _ _ _ ↦ by abel,
        m0 2, mX 1, mY 2, p1V_d, dp_pA]
      cases p <;> simp [p1LabelBoundary, p1V_sub, p1V_mul, mul_sub, sub_mul, add_mul, mul_assoc] <;> abel
    · simp only [mul_sub, Finset.sum_sub_distrib, vd_sub, smul_sub]
      rw [show ∀ a b a' b' : (vAlg R).A, a - b + (a' - b') = (a + a') - (b + b') from fun _ _ _ _ ↦ by abel,
        m0 3, mX 2, p1V_d, dp_pA]
      cases p <;> simp [p1LabelBoundary, p1V_mul, add_mul, mul_assoc] <;> abel
  -- Exact `hDiff0` companion for `cmpG0`!
  have hg0_eq : ∀ k : Fin 4,
      (vAlg R).d (match k.1 with
        | 0 => h0 * p1V R (avR R 0) + hy * p1V R (av R 0)
        | 1 => h0 * p1V R (avR R 1) - hx * p1V R (av R 0) - hy * p1V R (av R 1)
        | 2 => h0 * p1V R (avR R 2) - hx * p1V R (av R 1) - hy * p1V R (av R 2)
        | _ => h0 * p1V R (avR R 3) - hx * p1V R (av R 2)) =
      (∑ p : PredRm1Idx, eH0 R D H p * cmpG0 R D k p) - p1V R (ah1 R * avR R k) +
        (match k.1 with
         | 0 => -hDiff1Y R D H * p1V R (av R 0)
         | 1 => -hDiff1X R D H * p1V R (av R 0) + hDiff1Y R D H * p1V R (av R 1)
         | 2 => -hDiff1X R D H * p1V R (av R 1) + hDiff1Y R D H * p1V R (av R 2)
         | _ => -hDiff1X R D H * p1V R (av R 2)) := by
    intro k
    fin_cases k <;> simp only [cmpG0, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk,
      vd_add, vd_sub, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_mul, mul_assoc, h0, hx, hy,
      show ∀ a : Fin 4, (vAlg R).d (hDiff0 R D H * p1V R (avR R a)) =
        ((∑ p, eH0 R D H p * predJ0 R D p) - p1V R (ah1 R)) * p1V R (avR R a) +
          -(hDiff0 R D H * p1V R (p1LabelBoundary R (.abvR 2 a))) from fun a ↦ by
            rw [DGA.leibniz_left (vAlg R) (hDiff0_spec R D H).mem, np_m1_g, neg_one_zsmul, hDiff0_d, p1V_d, dp_pA],
      show ∀ a : Fin 3, (vAlg R).d (hDiff0X R D H * p1V R (av R a)) =
        ((∑ p, eH0 R D H p * predJX R D p) + hDiff1X R D H - hDiff0 R D H * p1V R (xR R)) * p1V R (av R a) from fun a ↦ by
          rw [vd_mul_rcl R (hDiff0X_spec R D H).mem (VClosed0.ofC0 (c0_av R a)).closed, hDiff0X_d],
      show ∀ a : Fin 3, (vAlg R).d (hDiff0Y R D H * p1V R (av R a)) =
        ((∑ p, eH0 R D H p * predJY R D p) - hDiff1Y R D H + hDiff0 R D H * p1V R (yR R)) * p1V R (av R a) from fun a ↦ by
          rw [vd_mul_rcl R (hDiff0Y_spec R D H).mem (VClosed0.ofC0 (c0_av R a)).closed, hDiff0Y_d],
      p1LabelBoundary, p1V_sub, p1V_mul, mul_sub, sub_mul, add_mul, Finset.sum_mul, neg_mul, mul_assoc,
      Fin.mk_zero, Fin.mk_one, show (⟨2, by omega⟩ : Fin 4) = 2 from rfl,
      show (⟨3, by omega⟩ : Fin 4) = 3 from rfl,
      show (⟨2, by omega⟩ : Fin 3) = 2 from rfl] <;> abel
  -- Exact `d` of `zP1` and `zP0`
  have hdelta_e : ∀ i : PredIdx, p1PredDelta R D i .e = 0 := fun i ↦ by
    by_cases hi : i.vert = 4
    · cases i <;> (try simp [PredIdx.vert] at hi); by_contra hne; exact Nat.lt_irrefl _ (p1PredDelta_wt R D .e .e hne)
    · exact p1PredDelta_vert R D i .e hi
  have hrel3_d : ∀ (k : Fin 2) (u : PredIdx), u = .p1x ∨ u = .p1y ∨ u = .p1r →
      (match u with | .p1r => p1V R (yP R) * pVal R (N.rel3 k) .p1x .e - p1V R (xP R) * pVal R (N.rel3 k) .p1y .e | _ => 0) +
        ((u.deg).negOnePow : ℤ) • (vAlg R).d (pVal R (N.rel3 k) u .e) = pVal R (pD R (N.rel3 k)) u .e := by
    intro k u hu
    have h : pVal R (pD R (N.rel3 k)) u .e =
        (∑ i : PredIdx, p1PredDelta R D u i * pVal R (N.rel3 k) i .e) +
          ((u.deg).negOnePow : ℤ) • (vAlg R).d (pVal R (N.rel3 k) u .e) -
          ((-1 : ℤ).negOnePow : ℤ) • (∑ i : PredIdx, pVal R (N.rel3 k) u i * p1PredDelta R D i .e) :=
      TwistEnd.val_dLin_homog (p1PredData R D) (N.rel3_mem k) u .e
    have h0 : ∑ i : PredIdx, pVal R (N.rel3 k) u i * p1PredDelta R D i .e = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hdelta_e i, mul_zero]
    rw [h0, smul_zero, sub_zero] at h; rw [h]; congr 1
    rcases hu with rfl | rfl | rfl
    · exact (Finset.sum_eq_zero fun i _ ↦ by rw [show p1PredDelta R D .p1x i = 0 from by cases i <;> first | rfl | exact p1PredDelta_vert R D .p1x _ (by decide), zero_mul]).symm
    · exact (Finset.sum_eq_zero fun i _ ↦ by rw [show p1PredDelta R D .p1y i = 0 from by cases i <;> first | rfl | exact p1PredDelta_vert R D .p1y _ (by decide), zero_mul]).symm
    · rw [Finset.sum_eq_add .p1x .p1y (by decide) (fun i _ hi ↦ by
        rw [show p1PredDelta R D .p1r i = 0 from by cases i <;> first | exact absurd rfl hi.1 | exact absurd rfl hi.2 | rfl | exact p1PredDelta_vert R D .p1r _ (by decide), zero_mul]) (by simp) (by simp)]
      simp [p1PredDelta, neg_mul, sub_eq_add_neg]
  have hrel3S_d : ∀ k : Fin 3, (vAlg R).d (pVal R (N.rel3S k) .p0 .e) = pVal R (pD R (N.rel3S k)) .p0 .e := by
    intro k
    have h : pVal R (pD R (N.rel3S k)) .p0 .e =
        (∑ i : PredIdx, p1PredDelta R D .p0 i * pVal R (N.rel3S k) i .e) +
          ((0 : ℤ).negOnePow : ℤ) • (vAlg R).d (pVal R (N.rel3S k) .p0 .e) -
          ((-2 : ℤ).negOnePow : ℤ) • (∑ i : PredIdx, pVal R (N.rel3S k) .p0 i * p1PredDelta R D i .e) :=
      TwistEnd.val_dLin_homog (p1PredData R D) (N.rel3S_mem k) .p0 .e
    have h1 : ∑ i : PredIdx, p1PredDelta R D .p0 i * pVal R (N.rel3S k) i .e = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [show p1PredDelta R D .p0 i = 0 from by cases i <;> first | rfl | exact p1PredDelta_vert R D .p0 _ (by decide), zero_mul]
    have h2 : ∑ i : PredIdx, pVal R (N.rel3S k) .p0 i * p1PredDelta R D i .e = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hdelta_e i, mul_zero]
    rw [h1, h2, smul_zero, sub_zero, zero_add, np_0_g, one_zsmul] at h; exact h.symm
  have hH1_r0 : ∀ (u : PredIdx) (M : PMat R D), (∀ j, j.vert ≠ 2 → pVal R M j .e = 0) →
      pVal R (predH1 R D H * M) u .e = ∑ r : R0Idx, pVal R (predH1 R D H) u r.1 * pVal R M r.1 .e :=
    fun u M hM ↦ sum_subtype_of_zero (fun j : PredIdx ↦ j.vert = 2) (fun j ↦ pVal R (predH1 R D H) u j * pVal R M j .e) fun j hj ↦ by rw [hM j hj, mul_zero]
  have hH0_r1 : ∀ (a : Fin 3), pVal R (predH0 R D * N.nu a) .p0 .e =
      ∑ j : R1Idx, pVal R (predH0 R D) .p0 j.1 * pVal R (N.nu a) j.1 .e :=
    fun a ↦ sum_subtype_of_zero (fun j : PredIdx ↦ j.vert = 3) (fun j ↦ pVal R (predH0 R D) .p0 j * pVal R (N.nu a) j .e) fun j hj ↦ by rw [hnu_cut a j hj, mul_zero]
  have hxrel3_cut : ∀ (a : Fin 3) (j : PredIdx), j.vert ≠ 2 → pVal R (predXR R D * N.nu a) j .e = 0 :=
    fun a j hj ↦ by rw [show pVal R (predXR R D * N.nu a) j .e = ∑ i : PredIdx, pVal R (predXR R D) j i * pVal R (N.nu a) i .e from rfl]; exact Finset.sum_eq_zero fun i _ ↦ by rw [pVal_predXR_cut R j i (Or.inl hj), zero_mul]
  have hp1_d_eH0F : ∀ k : Fin 4,
      ∑ p : PredRm1Idx, eH0 R D H p * cmpF0 R D H N k p =
        pVal R (predH1 R D H * N.nuR k) .p1x .e +
          match k.1 with
          | 0 => pVal R (predH0 R D * N.nu 0) .p0 .e
          | 1 => -pVal R (predH0 R D * N.nu 1) .p0 .e
          | 2 => -pVal R (predH0 R D * N.nu 2) .p0 .e
          | _ => 0 := by
    intro k; rw [sum_predRm1Idx]
    simp only [eH0, cmpF0, mul_zero, Finset.sum_const_zero, add_zero, hH1_r0 .p1x _ (hnuR_cut k), hH0_r1]
    fin_cases k <;> simp [Fin.isValue, neg_mul, mul_neg, Finset.sum_neg_distrib]
  have hd_F_p1 : ∀ k : Fin 2, (vAlg R).d (cmpFP1 R D H N k) =
      ∑ r : R0Idx, pVal R (predH1 R D H) .p1x r.1 * cmpF1 R D H N k.castSucc r -
        (if k = 0 then p1V R (aM R) else 0) := by
    intro k; have h := hrel3_d k .p1x (Or.inl rfl); simp only [PredIdx.deg, np_0_g, one_zsmul, zero_add] at h
    fin_cases k <;> dsimp only [Fin.isValue, Fin.mk_zero, Fin.mk_one] at h ⊢
    · rw [cmpFP1, h, N.d_rel3_0]; change pVal R (predH1 R D H * predXR R D * N.nu 0) .p1x .e - pVal R (predM R D) .p1x .e = _
      rw [mul_assoc, hH1_r0 .p1x _ (hxrel3_cut 0)]; congr 1
      have hM := VSpec.ofC0 (c0_aM R); dsimp only [P1V.toFin] at hM; unfold predM mkP1Mat
      simp only [pVal_add, val_pSingle, PredIdx.base, true_and, false_and, and_self, reduceCtorEq, ↓reduceIte, add_zero, zero_add]
      exact (congrArg (· * eV R 4) hM.left).trans hM.right
    · rw [cmpFP1, h, N.d_rel3_1]; change pVal R (predH1 R D H * predXR R D * N.nu 1) .p1x .e = _ - 0
      rw [mul_assoc, hH1_r0 .p1x _ (hxrel3_cut 1), sub_zero]; rfl
  have hd_G_p1 : ∀ k : Fin 2, (vAlg R).d (cmpGP1 R D H k) =
      ∑ r : R0Idx, pVal R (predH1 R D H) .p1x r.1 * cmpG1 R k.castSucc r -
        (if k = 0 then p1V R (aM R) else 0) := by
    intro k; unfold cmpGP1
    rw [vd_add, p1V_d, dp_pA, vd_mul_rcl R (hDiff1X_spec R D H).mem (VClosed0.ofC0 (c0_av R _)).closed, hDiff1X_d]
    fin_cases k <;> simp [cmpG1, p1LabelBoundary, p1V_sub, p1V_mul, sub_mul, Finset.sum_mul, mul_assoc] <;> abel
  -- Exact differential of `∑ r, predH1 .p1r r * N.nuR 3 r`.
  have hd_p1r_nuR3 : (vAlg R).d (∑ r : R0Idx, pVal R (predH1 R D H) .p1r r.1 * pVal R (N.nuR 3) r.1 .e) =
      pVal R (predH1 R D H * N.nuR 3) .p1y .e * 0 +
      p1V R (yP R) * pVal R (predH1 R D H * N.nuR 3) .p1x .e -
      p1V R (xP R) * pVal R (predH1 R D H * N.nuR 3) .p1y .e -
      ∑ r : R0Idx, pVal R (predH1 R D H) .p1r r.1 * cmpF1 R D H N 2 r := by
    have hch : ∀ r : R0Idx, (vAlg R).d (pVal R (predH1 R D H) .p1r r.1) =
        p1V R (yP R) * pVal R (predH1 R D H) .p1x r.1 - p1V R (xP R) * pVal R (predH1 R D H) .p1y r.1 -
          ∑ s : R0Idx, pVal R (predH1 R D H) .p1r s.1 * p1PredDelta R D s.1 r.1 := by
      intro r
      have h : pVal R (pD R (predH1 R D H)) .p1r r.1 =
          (∑ i : PredIdx, p1PredDelta R D .p1r i * pVal R (predH1 R D H) i r.1) +
            ((PredIdx.p1r.deg).negOnePow : ℤ) • (vAlg R).d (pVal R (predH1 R D H) .p1r r.1) -
            ((0 : ℤ).negOnePow : ℤ) • (∑ i : PredIdx, pVal R (predH1 R D H) .p1r i * p1PredDelta R D i r.1) :=
        TwistEnd.val_dLin_homog (p1PredData R D) (predH1_mem R D H) .p1r r.1
      rw [pD_predH1] at h
      have hL : ∑ i : PredIdx, p1PredDelta R D .p1r i * pVal R (predH1 R D H) i r.1 =
          p1V R (yP R) * pVal R (predH1 R D H) .p1x r.1 - p1V R (xP R) * pVal R (predH1 R D H) .p1y r.1 := by
        rw [Finset.sum_eq_add .p1x .p1y (by decide) (fun i _ hi ↦ by
          rw [show p1PredDelta R D .p1r i = 0 by cases i <;> first | exact absurd rfl hi.1 | exact absurd rfl hi.2 | rfl, zero_mul]) (by simp) (by simp)]
        simp [p1PredDelta, neg_mul, sub_eq_add_neg]
      have hR : ∑ i : PredIdx, pVal R (predH1 R D H) .p1r i * p1PredDelta R D i r.1 =
          ∑ s : R0Idx, pVal R (predH1 R D H) .p1r s.1 * p1PredDelta R D s.1 r.1 :=
        sum_subtype_of_zero (fun i : PredIdx ↦ i.vert = 2)
          (fun i ↦ pVal R (predH1 R D H) .p1r i * p1PredDelta R D i r.1)
          fun i hi ↦ by rw [pVal_predH1_cut R .p1r i (Or.inr hi), zero_mul]
      change (0 : (vAlg R).A) = _ at h
      rw [hL, hR] at h; simp only [PredIdx.deg, np_0_g, np_1_g, one_zsmul, neg_one_zsmul] at h
      exact (fun {M : Type} [AddCommGroup M] {a b c d : M} (h' : 0 = a - b + -d - c) ↦
        (eq_of_sub_eq_zero (by rw [show d - (a - b - c) = -(a - b + -d - c) by abel, ← h', neg_zero]) : d = a - b - c)) h
    have hnuR3 := fun (s : R0Idx) ↦ d_pmat_col R D (N.nuR_mem 3) (v := 2) (hnuR_cut 3) s.1 s.2
    simp_rw [N.d_nuR3] at hnuR3
    rw [map_sum]
    have hterm : ∀ r : R0Idx, (vAlg R).d (pVal R (predH1 R D H) .p1r r.1 * pVal R (N.nuR 3) r.1 .e) =
        (p1V R (yP R) * pVal R (predH1 R D H) .p1x r.1 - p1V R (xP R) * pVal R (predH1 R D H) .p1y r.1 -
          ∑ s : R0Idx, pVal R (predH1 R D H) .p1r s.1 * p1PredDelta R D s.1 r.1) * pVal R (N.nuR 3) r.1 .e -
          pVal R (predH1 R D H) .p1r r.1 * (((r.1.deg).negOnePow : ℤ) • (vAlg R).d (pVal R (N.nuR 3) r.1 .e)) := by
      intro r
      have hsgn : ((r.1.deg - 1).negOnePow : ℤ) = -((r.1.deg).negOnePow : ℤ) := by
        rw [Int.negOnePow_sub, Int.negOnePow_one, Units.val_mul, Units.val_neg, Units.val_one]; ring
      rw [DGA.leibniz_left (vAlg R) ((pVal_vspec R D (predH1_mem R D H) .p1r r.1).cast_deg (by change 0 + r.1.deg - 1 = r.1.deg - 1; omega)).mem,
        hch r, hsgn, neg_smul, ← mul_smul_comm, ← sub_eq_add_neg]
    simp_rw [hterm, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, mul_assoc, ← Finset.mul_sum,
      ← hH1_r0 .p1x _ (hnuR_cut 3), ← hH1_r0 .p1y _ (hnuR_cut 3)]
    rw [mul_zero, zero_add]
    have hsw : ∑ r : R0Idx, ∑ s : R0Idx, pVal R (predH1 R D H) .p1r s.1 * (p1PredDelta R D s.1 r.1 * pVal R (N.nuR 3) r.1 .e) =
        ∑ s : R0Idx, pVal R (predH1 R D H) .p1r s.1 * ∑ r : R0Idx, p1PredDelta R D s.1 r.1 * pVal R (N.nuR 3) r.1 .e := by
      rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
    rw [hsw, sub_sub, ← Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl fun s _ ↦ by rw [← mul_add, hnuR3 s]; rfl
  -- Exact differential of `b_y` and `b_r` for the `h2Cone_v2` gauge!
  let g02 := h0 * p1V R (avR R 2) - hx * p1V R (av R 1) - hy * p1V R (av R 2)
  let byG := U.mu2 - g02 + hDiff1Row R D H ⟨.p1y, rfl⟩ 10 * U.dInf - hDiff1Y R D H * U.lam3
  let bY := pVal R (N.rel3S 2) .p0 .e - byG
  let bR := -(U.mu0 - hDiff1R R D H * U.lam3 + hDiff1Row R D H ⟨.p1r, rfl⟩ 10 * U.dInf +
    p1V R (yP R) * (h0 * U.lam2 + hx * U.lam3 + hDiff0Row R D H 15 * U.dInf))
  have hd_hDiff1Row10_y : (vAlg R).d (hDiff1Row R D H ⟨.p1y, rfl⟩ 10) =
      (∑ r : R0Idx, pVal R (predH1 R D H) .p1y r.1 * predJ1Row R r 10) -
        p1V R (ah1 R * acR R 3 - ar1 R 2) + hDiff1Y R D H * p1V R (ac R 3) := by
    have h := hDiff1Row_d R D H ⟨.p1y, rfl⟩ 10
    have hsum12 : ∀ g : Fin 12 → (vAlg R).A, ∑ c : Fin 12, g c =
        g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 + g 10 + g 11 :=
      fun g ↦ by simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]; rfl
    have hL : ∑ q : P1Gen, p1PredDelta R D .p1y q.1 * hDiff1Row R D H q 10 = 0 :=
      Finset.sum_eq_zero fun ⟨q, _⟩ _ ↦ by rw [show p1PredDelta R D .p1y q = 0 by cases q <;> rfl, zero_mul]
    rw [hL, zero_add, hsum12] at h
    simpa [tri2_0DiffCocycle, hDiff1E, tri2_0Del, p1TestTri2_0, mkP1Test, tri2_0In, hDiff1Y,
      p1V_zero, mul_zero, add_zero, zero_add, PredIdx.deg, np_0_g, one_zsmul] using h
  have hd_hDiff1Row10_r : (vAlg R).d (hDiff1Row R D H ⟨.p1r, rfl⟩ 10) =
      p1V R (yP R) * hDiff1Row R D H ⟨.p1x, rfl⟩ 10 - p1V R (xP R) * hDiff1Row R D H ⟨.p1y, rfl⟩ 10 -
        ((∑ r : R0Idx, pVal R (predH1 R D H) .p1r r.1 * predJ1Row R r 10) -
          p1V R (pA R (.rel1S 3) rfl) + hDiff1R R D H * p1V R (ac R 3)) := by
    have h := hDiff1Row_d R D H ⟨.p1r, rfl⟩ 10
    have hsum12 : ∀ g : Fin 12 → (vAlg R).A, ∑ c : Fin 12, g c =
        g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 + g 10 + g 11 :=
      fun g ↦ by simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]; rfl
    have hL : ∑ q : P1Gen, p1PredDelta R D .p1r q.1 * hDiff1Row R D H q 10 =
        p1V R (yP R) * hDiff1Row R D H ⟨.p1x, rfl⟩ 10 - p1V R (xP R) * hDiff1Row R D H ⟨.p1y, rfl⟩ 10 := by
      rw [Finset.sum_eq_add ⟨.p1x, rfl⟩ ⟨.p1y, rfl⟩ (by decide) (fun ⟨q, hq⟩ _ hne ↦ by
        rw [show p1PredDelta R D .p1r q = 0 from by cases q with | p1r => rfl | p1x => exact absurd rfl hne.1 | p1y => exact absurd rfl hne.2 | _ => exact p1PredDelta_vert R D .p1r _ (fun h ↦ by cases h), zero_mul]) (by simp) (by simp)]
      simp [p1PredDelta, neg_mul, sub_eq_add_neg]
    rw [hL, hsum12] at h
    have hf12 : (0 : Fin 12).1 = 0 ∧ (1 : Fin 12).1 = 1 ∧ (2 : Fin 12).1 = 2 ∧ (3 : Fin 12).1 = 3 ∧
      (4 : Fin 12).1 = 4 ∧ (5 : Fin 12).1 = 5 ∧ (6 : Fin 12).1 = 6 ∧ (7 : Fin 12).1 = 7 ∧
      (8 : Fin 12).1 = 8 ∧ (9 : Fin 12).1 = 9 ∧ (10 : Fin 12).1 = 10 ∧ (11 : Fin 12).1 = 11 := by decide
    simp only [tri2_0DiffCocycle, hDiff1E, tri2_0Del, p1TestTri2_0, mkP1Test, tri2_0In, hDiff1R,
      p1V_zero, mul_zero, add_zero, zero_add, PredIdx.deg, np_1_g, neg_one_zsmul, hf12,
      Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk,
      Nat.reduceEqDiff, and_false, false_and, ↓reduceIte] at h
    exact (fun {M : Type} [AddCommGroup M] {a b c d : M} (h' : a - b + -d = c) ↦
      (by rw [← h']; abel : d = a - b - c)) h
  have hd_hDiff0Row15 : (vAlg R).d (hDiff0Row R D H 15) =
      (∑ p : PredRm1Idx, eH0 R D H p * predJ0Row R D p 15) - hDiff1Row R D H ⟨.p1x, rfl⟩ 10 -
        h0 * p1V R (acR R 4) + hx * p1V R (ac R 3) := by
    have h := hDiff0Row_d R D H 15
    have hsum17 : ∀ g : Fin 17 → (vAlg R).A, ∑ c : Fin 17, g c =
        g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 + g 10 + g 11 + g 12 + g 13 + g 14 + g 15 + g 16 :=
      fun g ↦ by simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]; rfl
    have hf17 : (0 : Fin 17).1 = 0 ∧ (1 : Fin 17).1 = 1 ∧ (2 : Fin 17).1 = 2 ∧ (3 : Fin 17).1 = 3 ∧
      (4 : Fin 17).1 = 4 ∧ (5 : Fin 17).1 = 5 ∧ (6 : Fin 17).1 = 6 ∧ (7 : Fin 17).1 = 7 ∧
      (8 : Fin 17).1 = 8 ∧ (9 : Fin 17).1 = 9 ∧ (10 : Fin 17).1 = 10 ∧ (11 : Fin 17).1 = 11 ∧
      (12 : Fin 17).1 = 12 ∧ (13 : Fin 17).1 = 13 ∧ (14 : Fin 17).1 = 14 ∧ (15 : Fin 17).1 = 15 ∧
      (16 : Fin 17).1 = 16 := by decide
    rw [hsum17] at h
    simp only [hDiff0Cocycle, hDiff0Beta, tri2In1Map, tri2In2Map, tri2_1Del, tri2_1In0, tri2_1In1, tri2_1In2,
      hf17, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk, Nat.reduceEqDiff, Nat.reduceLeDiff,
      and_self, and_false, false_and, ↓reduceIte, ↓reduceDIte,
      p1V_zero, p1V_neg, mul_zero, mul_neg, add_zero, zero_add, h0, hx, hDiff0, hDiff0X] at h ⊢
    rw [h, show (⟨10, by omega⟩ : Fin 12) = 10 from rfl]
    exact (fun {G : Type} [AddCommGroup G] (a b c d : G) ↦ (by abel : a - b + (-c + d) = a - b - c + d)) _ _ _ _
  -- Note: `predXP * M` and `predYP * M` pick out `.p1x` and `.p1y`!
  have hXP_pick : ∀ (M : PMat R D), pVal R (predXP R D * M) .p0 .e = pVal R M .p1x .e := fun M ↦ by
    change ∑ i, pVal R (predXP R D) .p0 i * pVal R M i .e = _
    rw [Finset.sum_eq_single .p1x (fun i _ hi ↦ by rw [pVal_predXP, ite_eq_right (fun h ↦ hi h.2), zero_mul]) (by simp),
      pVal_predXP, ite_eq_left ⟨rfl, rfl⟩]; exact (M.cut .p1x .e).1
  have hYP_pick : ∀ (M : PMat R D), pVal R (predYP R D * M) .p0 .e = pVal R M .p1y .e := fun M ↦ by
    change ∑ i, pVal R (predYP R D) .p0 i * pVal R M i .e = _
    rw [Finset.sum_eq_single .p1y (fun i _ hi ↦ by rw [pVal_predYP, ite_eq_right (fun h ↦ hi h.2), zero_mul]) (by simp),
      pVal_predYP, ite_eq_left ⟨rfl, rfl⟩]; exact (M.cut .p1y .e).1
  have hd_bY : (vAlg R).d bY = zP1 1 - ∑ p : PredRm1Idx, eH0 R D H p * z0 2 p := by
    have hF : (vAlg R).d (pVal R (N.rel3S 2) .p0 .e) =
        cmpFP1 R D H N 1 - (∑ p : PredRm1Idx, eH0 R D H p * cmpF0 R D H N 2 p) -
          ∑ r : R0Idx, pVal R (predH1 R D H) .p1y r.1 * pVal R (N.nuR 3) r.1 .e := by
      rw [hrel3S_d 2, N.d_rel3S_2, hp1_d_eH0F 2, cmpFP1, ← hH1_r0 .p1y _ (hnuR_cut 3),
        ← hXP_pick (N.rel3 1), ← hXP_pick (predH1 R D H * N.nuR 2), ← hYP_pick (predH1 R D H * N.nuR 3),
        ← mul_assoc (predXP R D), ← mul_assoc (predYP R D)]
      simp only [pVal_add, pVal_sub, pVal_neg, Fin.isValue, Fin.val_two]
      exact (fun {G : Type} [AddCommGroup G] (a b c d : G) ↦ (by abel : a - (-c + b + d) = a - (b + -c) - d)) _ _ _ _
    have hG : (vAlg R).d byG = cmpGP1 R D H 1 - (∑ p : PredRm1Idx, eH0 R D H p * cmpG0 R D 2 p) +
        ∑ r : R0Idx, pVal R (predH1 R D H) .p1y r.1 * (predJ1Row R r 10 * U.dInf - predJ1 R r * U.lam3) := by
      dsimp only [byG, g02]
      have hg2 := hg0_eq 2; simp only [Fin.isValue, Fin.val_two] at hg2
      change (vAlg R).d (h0 * p1V R (avR R 2) - hx * p1V R (av R 1) - hy * p1V R (av R 2)) = _ at hg2
      rw [vd_sub, vd_add, vd_sub, U.d_mu2, hg2,
        vd_mul_rcl R ((hDiff1Row_spec R D H ⟨.p1y, rfl⟩ 10).cast_deg (by change -2 + 0 - 0 = -2; omega)).mem U.d_dInf,
        hd_hDiff1Row10_y, DGA.leibniz_left (vAlg R) (hDiff1Y_spec R D H).mem U.lam3,
        np_m1_g, neg_one_zsmul, hDiff1Y_d, U.d_lam3]
      simp only [cmpGP1, tri1Beta, Fin.isValue, Fin.castSucc_one, Fin.val_two,
        p1V_sub, mul_sub, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_mul,
        neg_mul, mul_assoc]; abel
    have hz : ∑ p : PredRm1Idx, eH0 R D H p * z0 2 p =
        (∑ p : PredRm1Idx, eH0 R D H p * cmpF0 R D H N 2 p) -
        (∑ p : PredRm1Idx, eH0 R D H p * cmpG0 R D 2 p) +
        ∑ r : R0Idx, pVal R (predH1 R D H) .p1y r.1 * cmpK1 R D H N U r := by
      simp only [z0, Fin.reduceEq, ↓reduceIte, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      congr 1; rw [sum_predRm1Idx]; simp [eH0]
    rw [show bY = pVal R (N.rel3S 2) .p0 .e - byG from rfl, vd_sub, hF, hG, hz]
    simp only [zP1, cmpK1, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]; abel
  have hd_bR : (vAlg R).d bR = zP0 2 - p1V R (xP R) * bY := by
    have hK_r : ∑ r : R0Idx, pVal R (predH1 R D H) .p1r r.1 * cmpK1 R D H N U r =
        (∑ r : R0Idx, pVal R (predH1 R D H) .p1r r.1 * pVal R (N.nuR 3) r.1 .e) +
        (∑ r : R0Idx, pVal R (predH1 R D H) .p1r r.1 * predJ1Row R r 10) * U.dInf -
        (∑ r : R0Idx, pVal R (predH1 R D H) .p1r r.1 * predJ1 R r) * U.lam3 := by
      simp only [cmpK1, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_mul, mul_assoc]
    have hK_0 : ∑ p : PredRm1Idx, eH0 R D H p * cmpK0 R D U p =
        (∑ p : PredRm1Idx, eH0 R D H p * predJ0Row R D p 15) * U.dInf +
        (∑ p : PredRm1Idx, eH0 R D H p * predJ0 R D p) * U.lam2 +
        (∑ p : PredRm1Idx, eH0 R D H p * predJX R D p) * U.lam3 := by
      simp only [cmpK0, mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
    dsimp only [bR, bY, byG, zP0, cmpFP0, cmpGP0, g02]
    rw [Fin.val_two, if_pos rfl, hK_r, hK_0, vd_neg, vd_add, vd_add, vd_sub, U.d_mu0,
      DGA.leibniz_left (vAlg R) (hDiff1R_spec R D H).mem U.lam3, hDiff1R_d, U.d_lam3,
      vd_mul_rcl R ((hDiff1Row_spec R D H ⟨.p1r, rfl⟩ 10).cast_deg (by change -2 + 0 - 1 = -3; omega)).mem U.d_dInf,
      hd_hDiff1Row10_r,
      vd_mul0_cl R (VSpec.ofC0 (c0_yP R)).mem (VClosed0.ofC0 (c0_yP R)).closed,
      vd_add, vd_add,
      DGA.leibniz_left (vAlg R) (hDiff0_spec R D H).mem U.lam2, hDiff0_d, U.d_lam2,
      DGA.leibniz_left (vAlg R) (hDiff0X_spec R D H).mem U.lam3, hDiff0X_d, U.d_lam3,
      vd_mul_rcl R ((hDiff0Row_spec R D H 15).cast_deg (by change -2 + (-1) - 0 = -3; omega)).mem U.d_dInf,
      hd_hDiff0Row15]
    simp only [tri1Gamma, show ((-2 : ℤ).negOnePow : ℤ) = 1 from rfl, np_m1_g, one_zsmul, neg_one_zsmul,
      p1V_mul, mul_add, mul_sub, add_mul, sub_mul, neg_mul, mul_neg, mul_assoc, h0, hx, hy]; abel
  -- Specs of `z1, z0, zP1, zP0`
  have hz1_s : ∀ k r, VSpec R r.1.base 4 (-r.1.deg) (z1 k r) := fun k r ↦ by
    dsimp only [z1]; split_ifs
    · exact VSpec.zero
    · exact ((pVal_vspec R D (hxnu_mem k) r.1 .e).cast_deg (by ring)).sub
        (((predJ1_spec R r).mul (VSpec.ofC0 (c0_av R k))).cast_deg (by ring))
  have hz0_s : ∀ k p, VSpec R p.base 4 (-1 - p.deg) (z0 k p) := fun k p ↦ by
    dsimp only [z0]; by_cases hk3 : k = 3
    · rw [if_pos hk3]; exact VSpec.zero
    · rw [if_neg hk3]
      refine VSpec.add (VSpec.sub ?_ ?_) ?_
      · cases p with
        | r0x r => exact (pVal_vspec R D (N.nuR_mem k) r.1 .e).cast_deg (by ring)
        | r0y _ => exact VSpec.zero
        | r0r j =>
          fin_cases k <;> dsimp only [cmpF0, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk] <;>
            first
            | exact ((pVal_vspec R D (N.nu_mem _) j.1 .e).neg).cast_deg (by change 0 + 0 - j.1.deg = -1 - (j.1.deg - 1); ring)
            | exact (pVal_vspec R D (N.nu_mem _) j.1 .e).cast_deg (by change 0 + 0 - j.1.deg = -1 - (j.1.deg - 1); ring)
            | exact VSpec.zero
      · fin_cases k <;> dsimp only [cmpG0, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk] <;>
          first
          | exact (((predJ0_spec R D p).mul (VSpec.ofHS (HasSpec.ofLabel R (.abvR 2 0) rfl))).cast_deg (by ring)).add (((predJY_spec R D p).mul (VSpec.ofC0 (c0_av R 0))).cast_deg (by ring))
          | exact ((((predJ0_spec R D p).mul (VSpec.ofHS (HasSpec.ofLabel R (.abvR 2 1) rfl))).cast_deg (by ring)).sub (((predJX_spec R D p).mul (VSpec.ofC0 (c0_av R 0))).cast_deg (by ring))).sub (((predJY_spec R D p).mul (VSpec.ofC0 (c0_av R 1))).cast_deg (by ring))
          | exact ((((predJ0_spec R D p).mul (VSpec.ofHS (HasSpec.ofLabel R (.abvR 2 2) rfl))).cast_deg (by ring)).sub (((predJX_spec R D p).mul (VSpec.ofC0 (c0_av R 1))).cast_deg (by ring))).sub (((predJY_spec R D p).mul (VSpec.ofC0 (c0_av R 2))).cast_deg (by ring))
          | exact (((predJ0_spec R D p).mul (VSpec.ofHS (HasSpec.ofLabel R (.abvR 2 3) rfl))).cast_deg (by ring)).sub (((predJX_spec R D p).mul (VSpec.ofC0 (c0_av R 2))).cast_deg (by ring))
      · by_cases hk2 : k = 2
        · rw [if_pos hk2]; cases p with | r0y r => exact cmpK1_spec R D H N U r | _ => exact VSpec.zero
        · rw [if_neg hk2]; exact VSpec.zero
  have hzP1_s : ∀ k, VSpec R 1 4 (-1) (zP1 k) := fun k ↦
    ((pVal_vspec R D (N.rel3_mem k) .p1x .e).cast_deg (by change (-1 : ℤ) + 0 - 0 = -1; rfl)).sub
      ((VSpec.ofHS (HasSpec.ofLabel R (.rel3 k) rfl)).add ((hDiff1X_spec R D H).mul (VSpec.ofC0 (c0_av R _)) |>.cast_deg (by change (-1 : ℤ) + 0 = -1; rfl)))
  have hzP0_s : ∀ k, VSpec R 0 4 (-2) (zP0 k) := fun k ↦ by
    have hg_s : ∀ a : Fin 4, VSpec R 1 4 (-2) (match a.1 with
        | 0 => h0 * p1V R (avR R 0) + hy * p1V R (av R 0)
        | 1 => h0 * p1V R (avR R 1) - hx * p1V R (av R 0) - hy * p1V R (av R 1)
        | 2 => h0 * p1V R (avR R 2) - hx * p1V R (av R 1) - hy * p1V R (av R 2)
        | _ => h0 * p1V R (avR R 3) - hx * p1V R (av R 2)) := fun a ↦ by
      fin_cases a <;> dsimp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk]
      · exact ((hDiff0_spec R D H).mul (VSpec.ofHS (HasSpec.ofLabel R (.abvR 2 0) rfl)) |>.cast_deg (by change (-1 : ℤ) + -1 = -2; rfl)).add ((hDiff0Y_spec R D H).mul (VSpec.ofC0 (c0_av R 0)) |>.cast_deg (by change (-2 : ℤ) + 0 = -2; rfl))
      · exact (((hDiff0_spec R D H).mul (VSpec.ofHS (HasSpec.ofLabel R (.abvR 2 1) rfl)) |>.cast_deg (by change (-1 : ℤ) + -1 = -2; rfl)).sub ((hDiff0X_spec R D H).mul (VSpec.ofC0 (c0_av R 0)) |>.cast_deg (by change (-2 : ℤ) + 0 = -2; rfl))).sub ((hDiff0Y_spec R D H).mul (VSpec.ofC0 (c0_av R 1)) |>.cast_deg (by change (-2 : ℤ) + 0 = -2; rfl))
      · exact (((hDiff0_spec R D H).mul (VSpec.ofHS (HasSpec.ofLabel R (.abvR 2 2) rfl)) |>.cast_deg (by change (-1 : ℤ) + -1 = -2; rfl)).sub ((hDiff0X_spec R D H).mul (VSpec.ofC0 (c0_av R 1)) |>.cast_deg (by change (-2 : ℤ) + 0 = -2; rfl))).sub ((hDiff0Y_spec R D H).mul (VSpec.ofC0 (c0_av R 2)) |>.cast_deg (by change (-2 : ℤ) + 0 = -2; rfl))
      · exact ((hDiff0_spec R D H).mul (VSpec.ofHS (HasSpec.ofLabel R (.abvR 2 3) rfl)) |>.cast_deg (by change (-1 : ℤ) + -1 = -2; rfl)).sub ((hDiff0X_spec R D H).mul (VSpec.ofC0 (c0_av R 2)) |>.cast_deg (by change (-2 : ℤ) + 0 = -2; rfl))
    have hfp : VSpec R 0 4 (-2) (cmpFP0 R D H N k) := by
      fin_cases k <;> simp only [cmpFP0, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
      · exact ((VSpec.ofC0 (c0_xP R)).mul (pVal_vspec R D (N.rel3S_mem 0) .p0 .e) |>.cast_deg (by decide)).add
          ((pVal_vspec R D (N.rel3_mem 0) .p1r .e).cast_deg (by decide))
      · exact (((VSpec.ofC0 (c0_xP R)).mul (pVal_vspec R D (N.rel3S_mem 1) .p0 .e) |>.cast_deg (by decide)).add
          (D.inf.m.h₀_spec.cast_deg (by decide))).sub ((pVal_vspec R D (N.rel3_mem 1) .p1r .e).cast_deg (by decide))
      · exact ((VSpec.ofC0 (c0_xP R)).mul (pVal_vspec R D (N.rel3S_mem 2) .p0 .e) |>.cast_deg (by decide)).sub
          (vspec_sum_g R fun r ↦ ((pVal_vspec R D (predH1_mem R D H) .p1r r.1).mul (pVal_vspec R D (N.nuR_mem 3) r.1 .e)).cast_deg (by change 0 + r.1.deg - 1 + (-1 + 0 - r.1.deg) = -2; omega))
    have hgp : VSpec R 0 4 (-2) (cmpGP0 R D H k) := by
      fin_cases k <;> simp only [cmpGP0, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
      · exact ((VSpec.ofHS (HasSpec.ofLabel R (.rel3S 0) rfl)).add ((hDiff1R_spec R D H).mul (VSpec.ofC0 (c0_av R 0)) |>.cast_deg (by decide))).sub
          ((VSpec.ofC0 (c0_xP R)).mul (hg_s 0) |>.cast_deg (by decide))
      · exact ((VSpec.ofHS (HasSpec.ofLabel R (.rel3S 1) rfl)).sub ((hDiff1R_spec R D H).mul (VSpec.ofC0 (c0_av R 1)) |>.cast_deg (by decide))).sub
          ((VSpec.ofC0 (c0_xP R)).mul (hg_s 1) |>.cast_deg (by decide))
      · exact (((VSpec.ofHS (HasSpec.ofLabel R (.rel3S 2) rfl)).sub ((hDiff1R_spec R D H).mul (VSpec.ofC0 (c0_av R 2)) |>.cast_deg (by decide))).sub
          ((VSpec.ofC0 (c0_xP R)).mul (hg_s 2) |>.cast_deg (by decide))).sub
          ((VSpec.ofC0 (c0_yP R)).mul (hg_s 3) |>.cast_deg (by decide))
    refine (hfp.sub hgp).add ?_
    split_ifs
    · exact ((VSpec.ofC0 (c0_yP R)).mul (vspec_sum_g R fun p ↦ ((eH0_spec R D H p).mul (cmpK0_spec R D U p)).cast_deg (by change p.deg + (-2 - p.deg) = -2; omega)) |>.cast_deg (by change (0 : ℤ) + -2 = -2; rfl)).neg.add
        (vspec_sum_g R fun r ↦ ((pVal_vspec R D (predH1_mem R D H) .p1r r.1).mul (cmpK1_spec R D H N U r)).cast_deg (by change 0 + r.1.deg - 1 + (-1 - r.1.deg) = -2; omega))
    · exact VSpec.zero
  -- Cocycle `d` of `z1, z0, zP0`
  have hz0_d : ∀ k p, (∑ q : PredRm1Idx, predRm1Delta R D p q * z0 k q) +
      ((p.deg).negOnePow : ℤ) • (vAlg R).d (z0 k p) = cmpKron R z1 k p := by
    intro k p
    fin_cases k <;> simp only [z0, z1, cmpKron, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk, Fin.mk_zero, Fin.mk_one,
      show (⟨2, by omega⟩ : Fin 4) = 2 from rfl, show (⟨3, by omega⟩ : Fin 4) = 3 from rfl,
      show (3 : Fin 4).1 = 3 from rfl, mul_zero, mul_add, mul_sub, add_zero,
      Finset.sum_const_zero, Finset.sum_add_distrib, Finset.sum_sub_distrib, vd_zero, vd_add, vd_sub,
      smul_zero, smul_add, smul_sub]
    · rw [show ∀ a b a' b' : (vAlg R).A, a - b + (a' - b') = (a + a') - (b + b') from fun _ _ _ _ ↦ by abel,
        hd_F0 0 p, hd_G0 0 p]; cases p <;> simp [cmpKron]
    · rw [show ∀ a b a' b' : (vAlg R).A, a - b + (a' - b') = (a + a') - (b + b') from fun _ _ _ _ ↦ by abel,
        hd_F0 1 p, hd_G0 1 p]; cases p <;> simp [cmpKron] <;> abel
    · rw [show ∀ a b c a' b' c' : (vAlg R).A, a - b + c + (a' - b' + c') = (a + a') - (b + b') + (c + c') from fun _ _ _ _ _ _ ↦ by abel,
        hd_F0 2 p, hd_G0 2 p]
      have hk : (∑ q : PredRm1Idx, predRm1Delta R D p q * (match q with | .r0y r => cmpK1 R D H N U r | _ => 0)) +
          ((p.deg).negOnePow : ℤ) • (vAlg R).d (match p with | .r0y r => cmpK1 R D H N U r | _ => 0) =
          match p with | .r0y r => cmpF1 R D H N 2 r - cmpG1 R 2 r | _ => 0 := by
        rw [sum_predRm1Idx]
        cases p with
        | r0x _ | r0r _ => simp [predRm1Delta, vd_zero]
        | r0y r => simp only [predRm1Delta, mul_zero, Finset.sum_const_zero, zero_add, add_zero, PredRm1Idx.deg]; exact cmpK1_d R D H N U r
      rw [hk]; cases p <;> simp [cmpKron] <;> abel
    · cases p <;> simp only [cmpKron]
  have hzP0_d : ∀ k : Fin 3, (vAlg R).d (zP0 k) = match k.1 with
      | 0 => p1V R (yP R) * zP1 0 - p1V R (xP R) * (∑ p, eH0 R D H p * z0 0 p) - ∑ r, pVal R (predH1 R D H) .p1r r.1 * z1 0 r
      | 1 => p1V R (xP R) * zP1 0 - p1V R (yP R) * zP1 1 - p1V R (xP R) * (∑ p, eH0 R D H p * z0 1 p) + ∑ r, pVal R (predH1 R D H) .p1r r.1 * z1 1 r
      | _ => p1V R (xP R) * zP1 1 - p1V R (xP R) * (∑ p, eH0 R D H p * z0 2 p) := by
    intro k
    fin_cases k
    · simp only [zP0, zP1, z0, z1, cmpFP0, cmpGP0, cmpFP1, cmpGP1, Fin.isValue, Fin.val_zero, Fin.reduceEq, ↓reduceIte, Fin.mk_zero, Fin.mk_one]
      have hr0 := hrel3_d 0 .p1r (Or.inr (Or.inr rfl))
      simp only [PredIdx.deg, np_1_g, neg_one_zsmul, N.d_rel3_0] at hr0
      have hmr0 : pVal R (predM R D) .p1r .e = p1V R (aMR R false) := by
        have hM := VSpec.ofHS (HasSpec.ofLabel R (.mnR 0 false) rfl); dsimp only [P1V.toFin] at hM; unfold predM mkP1Mat
        simp only [pVal_add, val_pSingle, PredIdx.base, true_and, false_and, and_self, reduceCtorEq, ↓reduceIte, add_zero, zero_add]
        exact (congrArg (· * eV R 4) hM.left).trans hM.right
      have hdr0 : (vAlg R).d (pVal R (N.rel3 0) .p1r .e) = p1V R (yP R) * pVal R (N.rel3 0) .p1x .e -
          p1V R (xP R) * pVal R (N.rel3 0) .p1y .e - (∑ r, pVal R (predH1 R D H) .p1r r.1 * cmpF1 R D H N 0 r) + p1V R (aMR R false) := by
        change _ = pVal R (predH1 R D H * predXR R D * N.nu 0) .p1r .e - pVal R (predM R D) .p1r .e at hr0
        rw [mul_assoc, hH1_r0 .p1r _ (hxrel3_cut 0), hmr0] at hr0
        exact (fun {M : Type} [AddCommGroup M] {a b c d : M} (h' : a + -d = b - c) ↦
          (eq_of_sub_eq_zero (by rw [show d - (a - b + c) = (b - c) - (a + -d) by abel, h', sub_self]) : d = a - b + c)) hr0
      have hg0 := hg0_eq 0; simp only [Fin.isValue, Fin.val_zero] at hg0
      rw [add_zero, vd_sub, vd_add, vd_mul0_cl R (VSpec.ofC0 (c0_xP R)).mem (VClosed0.ofC0 (c0_xP R)).closed,
        hrel3S_d 0, N.d_rel3S_0, hdr0, vd_sub, vd_add, p1V_d, dp_pA,
        vd_mul_rcl R (hDiff1R_spec R D H).mem (VClosed0.ofC0 (c0_av R 0)).closed, hDiff1R_d,
        vd_mul0_cl R (VSpec.ofC0 (c0_xP R)).mem (VClosed0.ofC0 (c0_xP R)).closed, hg0]
      have hs0 := hp1_d_eH0F 0; simp only [Fin.val_zero] at hs0
      simp only [hYP_pick, hXP_pick, pVal_add, pVal_sub, pVal_neg,
        show pVal R (predMR R D false) .p0 .e = 0 from rfl, sub_zero,
        p1LabelBoundary, cmpG1, p1V_add, p1V_sub, p1V_mul, mul_add, mul_sub, sub_mul, add_mul,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const_zero, Finset.sum_mul,
        Fin.castSucc_zero, Fin.castSucc_one, mul_zero, add_zero, neg_mul, mul_neg, mul_assoc, hs0]; abel
    · simp only [zP0, zP1, z0, z1, cmpFP0, cmpGP0, cmpFP1, cmpGP1, Fin.isValue, Fin.val_one, Fin.reduceEq, ↓reduceIte, Fin.mk_zero, Fin.mk_one]
      have hr1 := hrel3_d 1 .p1r (Or.inr (Or.inr rfl))
      simp only [PredIdx.deg, np_1_g, neg_one_zsmul, N.d_rel3_1] at hr1
      have hdr1 : (vAlg R).d (pVal R (N.rel3 1) .p1r .e) = p1V R (yP R) * pVal R (N.rel3 1) .p1x .e -
          p1V R (xP R) * pVal R (N.rel3 1) .p1y .e - ∑ r, pVal R (predH1 R D H) .p1r r.1 * cmpF1 R D H N 1 r := by
        rw [mul_assoc, hH1_r0 .p1r _ (hxrel3_cut 1)] at hr1
        exact (fun {M : Type} [AddCommGroup M] {a b d : M} (h' : a + -d = b) ↦
          (eq_of_sub_eq_zero (by rw [show d - (a - b) = b - (a + -d) by abel, h', sub_self]) : d = a - b)) hr1
      have hg1 := hg0_eq 1; simp only [Fin.isValue, Fin.val_one] at hg1
      rw [add_zero, vd_sub, vd_sub, vd_add, vd_mul0_cl R (VSpec.ofC0 (c0_xP R)).mem (VClosed0.ofC0 (c0_xP R)).closed,
        hrel3S_d 1, N.d_rel3S_1, D.inf.m.dh₀, hdr1, vd_sub, vd_sub, p1V_d, dp_pA,
        vd_mul_rcl R (hDiff1R_spec R D H).mem (VClosed0.ofC0 (c0_av R 1)).closed, hDiff1R_d,
        vd_mul0_cl R (VSpec.ofC0 (c0_xP R)).mem (VClosed0.ofC0 (c0_xP R)).closed, hg1]
      have hs1 := hp1_d_eH0F 1; simp only [Fin.val_one] at hs1
      have hmr1 : pVal R (predMR R D true) .p0 .e = D.inf.m.h₁ := by
        have hM := D.inf.m.h₁_spec; unfold predMR
        simp only [val_pSingle, PredIdx.base, true_and, and_self, ↓reduceIte]
        exact (congrArg (· * eV R 4) hM.left).trans hM.right
      simp only [hYP_pick, hXP_pick, pVal_add, pVal_sub, pVal_neg, hmr1, hs1,
        p1LabelBoundary, cmpG1, p1V_add, p1V_sub, p1V_neg, p1V_mul,
        mul_add, mul_sub, sub_mul, add_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const_zero, Finset.sum_mul, Fin.castSucc_zero, Fin.castSucc_one,
        mul_zero, add_zero, neg_mul, mul_neg, mul_assoc]; abel
    · simp only [zP0, zP1, z0, z1, cmpFP0, cmpGP0, cmpFP1, cmpGP1, Fin.isValue, Fin.val_two, Fin.reduceEq, ↓reduceIte, Fin.mk_zero, Fin.mk_one, show (⟨2, by omega⟩ : Fin 3) = 2 from rfl]
      have hk0 := vd_mul0_cl R (VSpec.ofC0 (c0_yP R)).mem (VClosed0.ofC0 (c0_yP R)).closed
        (y := ∑ p, eH0 R D H p * cmpK0 R D U p)
      rw [hd_eH0 (cmpK0 R D U) (cmpK0_spec R D U)] at hk0
      simp_rw [cmpK0_d R D H N U] at hk0
      have hk1 : (vAlg R).d (∑ r : R0Idx, pVal R (predH1 R D H) .p1r r.1 * cmpK1 R D H N U r) =
          p1V R (yP R) * (∑ r : R0Idx, pVal R (predH1 R D H) .p1x r.1 * cmpK1 R D H N U r) -
          p1V R (xP R) * (∑ r : R0Idx, pVal R (predH1 R D H) .p1y r.1 * cmpK1 R D H N U r) -
          ∑ r : R0Idx, pVal R (predH1 R D H) .p1r r.1 * (cmpF1 R D H N 2 r - cmpG1 R 2 r) := by
        rw [map_sum]
        have hch : ∀ r : R0Idx, (vAlg R).d (pVal R (predH1 R D H) .p1r r.1) =
            p1V R (yP R) * pVal R (predH1 R D H) .p1x r.1 - p1V R (xP R) * pVal R (predH1 R D H) .p1y r.1 -
              ∑ s : R0Idx, pVal R (predH1 R D H) .p1r s.1 * p1PredDelta R D s.1 r.1 := fun r ↦ by
          have h : pVal R (pD R (predH1 R D H)) .p1r r.1 =
              (∑ i : PredIdx, p1PredDelta R D .p1r i * pVal R (predH1 R D H) i r.1) +
                ((PredIdx.p1r.deg).negOnePow : ℤ) • (vAlg R).d (pVal R (predH1 R D H) .p1r r.1) -
                ((0 : ℤ).negOnePow : ℤ) • (∑ i : PredIdx, pVal R (predH1 R D H) .p1r i * p1PredDelta R D i r.1) :=
            TwistEnd.val_dLin_homog (p1PredData R D) (predH1_mem R D H) .p1r r.1
          rw [pD_predH1] at h
          have hL : ∑ i : PredIdx, p1PredDelta R D .p1r i * pVal R (predH1 R D H) i r.1 =
              p1V R (yP R) * pVal R (predH1 R D H) .p1x r.1 - p1V R (xP R) * pVal R (predH1 R D H) .p1y r.1 := by
            rw [Finset.sum_eq_add .p1x .p1y (by decide) (fun i _ hi ↦ by
              rw [show p1PredDelta R D .p1r i = 0 by cases i <;> first | exact absurd rfl hi.1 | exact absurd rfl hi.2 | rfl, zero_mul]) (by simp) (by simp)]
            simp [p1PredDelta, neg_mul, sub_eq_add_neg]
          have hR := sum_subtype_of_zero (fun i : PredIdx ↦ i.vert = 2)
            (fun i ↦ pVal R (predH1 R D H) .p1r i * p1PredDelta R D i r.1)
            fun i hi ↦ by rw [pVal_predH1_cut R .p1r i (Or.inr hi), zero_mul]
          change (0 : (vAlg R).A) = _ at h
          rw [hL, hR] at h; simp only [PredIdx.deg, np_0_g, np_1_g, one_zsmul, neg_one_zsmul] at h
          exact (fun {M : Type} [AddCommGroup M] {a b c d : M} (h' : 0 = a - b + -d - c) ↦
            (eq_of_sub_eq_zero (by rw [show d - (a - b - c) = -(a - b + -d - c) by abel, ← h', neg_zero]) : d = a - b - c)) h
        have ht : ∀ r : R0Idx, (vAlg R).d (pVal R (predH1 R D H) .p1r r.1 * cmpK1 R D H N U r) =
            (p1V R (yP R) * pVal R (predH1 R D H) .p1x r.1 - p1V R (xP R) * pVal R (predH1 R D H) .p1y r.1 -
              ∑ s : R0Idx, pVal R (predH1 R D H) .p1r s.1 * p1PredDelta R D s.1 r.1) * cmpK1 R D H N U r -
              pVal R (predH1 R D H) .p1r r.1 * (((r.1.deg).negOnePow : ℤ) • (vAlg R).d (cmpK1 R D H N U r)) := fun r ↦ by
          have hsgn : ((r.1.deg - 1).negOnePow : ℤ) = -((r.1.deg).negOnePow : ℤ) := by
            rw [Int.negOnePow_sub, Int.negOnePow_one, Units.val_mul, Units.val_neg, Units.val_one]; ring
          rw [DGA.leibniz_left (vAlg R) ((pVal_vspec R D (predH1_mem R D H) .p1r r.1).cast_deg (by change 0 + r.1.deg - 1 = r.1.deg - 1; omega)).mem,
            hch r, hsgn, neg_smul, ← mul_smul_comm, ← sub_eq_add_neg]
        simp_rw [ht, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, mul_assoc, ← Finset.mul_sum]
        rw [show ∑ r : R0Idx, ∑ s : R0Idx, pVal R (predH1 R D H) .p1r s.1 * (p1PredDelta R D s.1 r.1 * cmpK1 R D H N U r) =
            ∑ s : R0Idx, pVal R (predH1 R D H) .p1r s.1 * ∑ r : R0Idx, p1PredDelta R D s.1 r.1 * cmpK1 R D H N U r from by
          rw [Finset.sum_comm]; simp_rw [Finset.mul_sum], sub_sub, ← Finset.sum_add_distrib]
        congr 1; exact Finset.sum_congr rfl fun s _ ↦ by rw [← mul_add, cmpK1_d R D H N U s]
      have hg2 := hg0_eq 2; have hg3 := hg0_eq 3
      simp only [Fin.isValue, Fin.val_two, show (3 : Fin 4).1 = 3 from rfl] at hg2 hg3
      rw [vd_add, vd_add, vd_neg, hk0, hk1, vd_sub, vd_sub, vd_sub, vd_sub, vd_sub,
        vd_mul0_cl R (VSpec.ofC0 (c0_xP R)).mem (VClosed0.ofC0 (c0_xP R)).closed,
        hrel3S_d 2, N.d_rel3S_2, hd_p1r_nuR3, p1V_d, dp_pA,
        vd_mul_rcl R (hDiff1R_spec R D H).mem (VClosed0.ofC0 (c0_av R 2)).closed, hDiff1R_d,
        vd_mul0_cl R (VSpec.ofC0 (c0_xP R)).mem (VClosed0.ofC0 (c0_xP R)).closed, hg2,
        vd_mul0_cl R (VSpec.ofC0 (c0_yP R)).mem (VClosed0.ofC0 (c0_yP R)).closed, hg3]
      have hs2 := hp1_d_eH0F 2; have hs3 := hp1_d_eH0F 3
      have hkr3 : ∑ p : PredRm1Idx, eH0 R D H p * cmpKron R (fun _ r ↦ cmpK1 R D H N U r) 3 p =
          ∑ r : R0Idx, pVal R (predH1 R D H) .p1x r.1 * cmpK1 R D H N U r := by
        rw [sum_predRm1Idx]; simp [eH0, cmpKron]
      have hkr2 : ∑ p : PredRm1Idx, eH0 R D H p * (match p with | .r0y r => cmpK1 R D H N U r | _ => 0) =
          ∑ r : R0Idx, pVal R (predH1 R D H) .p1y r.1 * cmpK1 R D H N U r := by
        rw [sum_predRm1Idx]; simp [eH0]
      simp only [Fin.val_two, show (3 : Fin 4).1 = 3 from rfl, add_zero] at hs2 hs3
      simp only [hXP_pick, hYP_pick, pVal_add, pVal_sub, pVal_neg,
        show pVal R (predXP R D * predH1 R D H * N.nuR 2) .p0 .e = pVal R (predH1 R D H * N.nuR 2) .p1x .e from by rw [mul_assoc, hXP_pick],
        show pVal R (predYP R D * predH1 R D H * N.nuR 3) .p0 .e = pVal R (predH1 R D H * N.nuR 3) .p1y .e from by rw [mul_assoc, hYP_pick],
        p1LabelBoundary, cmpG1, p1V_add, p1V_sub, p1V_neg, p1V_mul,
        mul_add, mul_sub, sub_mul, add_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_neg_distrib, Finset.sum_mul, neg_mul, mul_neg, mul_zero, zero_add,
        hkr3, hkr2, hs2, hs3, Fin.castSucc_zero, Fin.castSucc_one, mul_assoc]
      abel
  -- Step 1: Solve `d(y_abq) = z'_abq` on `predCmpAbqCx`!
  let T := cmpT R D H
  let zEnt : { p : Fin 12 × CmpAbqIdx // cmpAbqVert p.2 = rel3SlotVert p.1 } → (vAlg R).A := fun ⟨⟨a, x⟩, _⟩ ↦
    match a.1, x with
    | 0, .inl () => zP0 0 | 1, .inl () => zP0 1 | 2, .inl () => zP0 2
    | 3, .inr (.inl ()) => zP1 0 | 4, .inr (.inl ()) => zP1 1
    | 5, .inr (.inr (.inl p)) => z0 0 (rm1AbqToRm1 p) | 6, .inr (.inr (.inl p)) => z0 1 (rm1AbqToRm1 p)
    | 7, .inr (.inr (.inl p)) => z0 2 (rm1AbqToRm1 p) | 8, .inr (.inr (.inl p)) => z0 3 (rm1AbqToRm1 p)
    | 9, .inr (.inr (.inr r)) => z1 0 (abqR0ToR0 r) | 10, .inr (.inr (.inr r)) => z1 1 (abqR0ToR0 r)
    | 11, .inr (.inr (.inr r)) => z1 2 (abqR0ToR0 r)
    | _, _ => 0
  have hzEnt_s : ∀ q, VSpec R (cmpAbqBase q.1.2) 4 (-T.deg q) (zEnt q) := by
    rintro ⟨⟨⟨an, han⟩, x⟩, hv⟩
    have hv' : cmpAbqVert x = rel3SlotVert ⟨an, han⟩ := hv
    rcases x with u | u | p | r
    · cases u
      interval_cases an <;> simp only [cmpAbqVert, rel3SlotVert, Fin.val_mk] at hv' <;> (try exact absurd (congrArg Fin.val hv') (by decide))
      · exact (hzP0_s 0).cast_deg (by change (-2 : ℤ) = -(2 + 0); rfl)
      · exact (hzP0_s 1).cast_deg (by change (-2 : ℤ) = -(2 + 0); rfl)
      · exact (hzP0_s 2).cast_deg (by change (-2 : ℤ) = -(2 + 0); rfl)
    · cases u
      interval_cases an <;> simp only [cmpAbqVert, rel3SlotVert, Fin.val_mk] at hv' <;> (try exact absurd (congrArg Fin.val hv') (by decide))
      · exact (hzP1_s 0).cast_deg (by change (-1 : ℤ) = -(1 + 0); rfl)
      · exact (hzP1_s 1).cast_deg (by change (-1 : ℤ) = -(1 + 0); rfl)
    · interval_cases an <;> simp only [cmpAbqVert, rel3SlotVert, Fin.val_mk] at hv' <;> (try exact absurd (congrArg Fin.val hv') (by decide))
      · exact (hz0_s 0 (rm1AbqToRm1 p)).cast_deg (by change -1 - (rm1AbqToRm1 p).deg = -(1 + (rm1AbqToRm1 p).deg); ring)
      · exact (hz0_s 1 (rm1AbqToRm1 p)).cast_deg (by change -1 - (rm1AbqToRm1 p).deg = -(1 + (rm1AbqToRm1 p).deg); ring)
      · exact (hz0_s 2 (rm1AbqToRm1 p)).cast_deg (by change -1 - (rm1AbqToRm1 p).deg = -(1 + (rm1AbqToRm1 p).deg); ring)
      · exact (hz0_s 3 (rm1AbqToRm1 p)).cast_deg (by change -1 - (rm1AbqToRm1 p).deg = -(1 + (rm1AbqToRm1 p).deg); ring)
    · interval_cases an <;> simp only [cmpAbqVert, rel3SlotVert, Fin.val_mk] at hv' <;> (try exact absurd (congrArg Fin.val hv') (by decide))
      · exact (hz1_s 0 (abqR0ToR0 r)).cast_deg (by change -r.1.1.deg = -(0 + r.1.1.deg); ring)
      · exact (hz1_s 1 (abqR0ToR0 r)).cast_deg (by change -r.1.1.deg = -(0 + r.1.1.deg); ring)
      · exact (hz1_s 2 (abqR0ToR0 r)).cast_deg (by change -r.1.1.deg = -(0 + r.1.1.deg); ring)
  let xAbq : (module T).M := (⟨zEnt, fun q ↦ (hzEnt_s q).left⟩ : sub T)
  have hxAbq_d : (module T).d xAbq = 0 := by
    refine ent_ext T (funext fun q ↦ ?_)
    rw [ent_d, show ent T 0 q = 0 from rfl]
    rcases q with ⟨⟨⟨an, han⟩, x⟩, hv⟩
    have hsum : ∀ (f : { q : Fin 12 × CmpAbqIdx // cmpAbqVert q.2 = (cmpAbqRel3SlotData R D H).sv q.1 } → (vAlg R).A),
        ∑ q, f q =
          f ⟨(0, .inl ()), rfl⟩ + f ⟨(1, .inl ()), rfl⟩ + f ⟨(2, .inl ()), rfl⟩ +
          f ⟨(3, .inr (.inl ())), rfl⟩ + f ⟨(4, .inr (.inl ())), rfl⟩ +
          (∑ p : Rm1AbqIdx, f ⟨(5, .inr (.inr (.inl p))), rfl⟩) +
          (∑ p : Rm1AbqIdx, f ⟨(6, .inr (.inr (.inl p))), rfl⟩) +
          (∑ p : Rm1AbqIdx, f ⟨(7, .inr (.inr (.inl p))), rfl⟩) +
          (∑ p : Rm1AbqIdx, f ⟨(8, .inr (.inr (.inl p))), rfl⟩) +
          (∑ r : AbqR0, f ⟨(9, .inr (.inr (.inr r))), rfl⟩) +
          (∑ r : AbqR0, f ⟨(10, .inr (.inr (.inr r))), rfl⟩) +
          (∑ r : AbqR0, f ⟨(11, .inr (.inr (.inr r))), rfl⟩) := by
      intro f
      let I := (Fin 3) ⊕ (Fin 2) ⊕ (Fin 4 × Rm1AbqIdx) ⊕ (Fin 3 × AbqR0)
      let e : I ≃ { q : Fin 12 × CmpAbqIdx // cmpAbqVert q.2 = (cmpAbqRel3SlotData R D H).sv q.1 } :=
        { toFun := fun
            | .inl 0 => ⟨(0, .inl ()), rfl⟩ | .inl 1 => ⟨(1, .inl ()), rfl⟩ | .inl 2 => ⟨(2, .inl ()), rfl⟩
            | .inr (.inl 0) => ⟨(3, .inr (.inl ())), rfl⟩ | .inr (.inl 1) => ⟨(4, .inr (.inl ())), rfl⟩
            | .inr (.inr (.inl (0, p))) => ⟨(5, .inr (.inr (.inl p))), rfl⟩
            | .inr (.inr (.inl (1, p))) => ⟨(6, .inr (.inr (.inl p))), rfl⟩
            | .inr (.inr (.inl (2, p))) => ⟨(7, .inr (.inr (.inl p))), rfl⟩
            | .inr (.inr (.inl (3, p))) => ⟨(8, .inr (.inr (.inl p))), rfl⟩
            | .inr (.inr (.inr (0, r))) => ⟨(9, .inr (.inr (.inr r))), rfl⟩
            | .inr (.inr (.inr (1, r))) => ⟨(10, .inr (.inr (.inr r))), rfl⟩
            | .inr (.inr (.inr (2, r))) => ⟨(11, .inr (.inr (.inr r))), rfl⟩
          invFun := fun ⟨⟨⟨bn, _⟩, y⟩, _⟩ ↦ match bn, y with
            | 0, .inl () => .inl 0 | 1, .inl () => .inl 1 | 2, .inl () => .inl 2
            | 3, .inr (.inl ()) => .inr (.inl 0) | 4, .inr (.inl ()) => .inr (.inl 1)
            | 5, .inr (.inr (.inl p)) => .inr (.inr (.inl (0, p)))
            | 6, .inr (.inr (.inl p)) => .inr (.inr (.inl (1, p)))
            | 7, .inr (.inr (.inl p)) => .inr (.inr (.inl (2, p)))
            | 8, .inr (.inr (.inl p)) => .inr (.inr (.inl (3, p)))
            | 9, .inr (.inr (.inr r)) => .inr (.inr (.inr (0, r)))
            | 10, .inr (.inr (.inr r)) => .inr (.inr (.inr (1, r)))
            | 11, .inr (.inr (.inr r)) => .inr (.inr (.inr (2, r)))
            | _, _ => .inl 0
          left_inv := fun
            | .inl k => by fin_cases k <;> rfl
            | .inr (.inl k) => by fin_cases k <;> rfl
            | .inr (.inr (.inl (k, _))) => by fin_cases k <;> rfl
            | .inr (.inr (.inr (k, _))) => by fin_cases k <;> rfl
          right_inv := fun ⟨⟨⟨bn, hbn⟩, y⟩, hvy⟩ ↦ by
            interval_cases bn <;> rcases y with ⟨⟩ | ⟨⟩ | _ | _ <;> first | rfl | simp [cmpAbqVert, cmpAbqRel3SlotData, mkRel3SlotData, rel3SlotVert] at hvy }
      rw [← Fintype.sum_equiv e (fun i ↦ f (e i)) f (fun _ ↦ rfl)]
      change ∑ i : (Fin 3) ⊕ (Fin 2) ⊕ (Fin 4 × Rm1AbqIdx) ⊕ (Fin 3 × AbqR0), f (e i) = _
      simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three,
        Fin.sum_univ_four, e, Equiv.coe_fn_mk, add_assoc]
    have hsum_r0_abq : ∀ (r : AbqR0) (g : R0Idx → (vAlg R).A),
        ∑ s : AbqR0, p1PredDelta R D r.1.1 s.1.1 * g (abqR0ToR0 s) =
          ∑ s : R0Idx, p1PredDelta R D r.1.1 s.1 * g s := fun r g ↦ by
      let e : AbqR0 ≃ { s : R0Idx // ¬ isCIdx s.1 = true } :=
        { toFun := fun ⟨⟨s, h⟩, hs⟩ ↦ ⟨⟨s, hs⟩, h⟩, invFun := fun ⟨⟨s, hs⟩, h⟩ ↦ ⟨⟨s, h⟩, hs⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      rw [sum_subtype_of_zero (fun s : R0Idx ↦ ¬ isCIdx s.1 = true)
        (fun s ↦ p1PredDelta R D r.1.1 s.1 * g s) fun s hs ↦ by
        rw [show p1PredDelta R D r.1.1 s.1 = 0 from isCIdx_hp R D r.1.1 s.1 (by simpa using hs) r.1.2, zero_mul]]
      exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
    have hsum_rm1_abq : ∀ (p : Rm1AbqIdx) (g : PredRm1Idx → (vAlg R).A),
        ∑ s : Rm1AbqIdx, predRm1Delta R D (rm1AbqToRm1 p) (rm1AbqToRm1 s) * g (rm1AbqToRm1 s) =
          ∑ s : PredRm1Idx, predRm1Delta R D (rm1AbqToRm1 p) s * g s := fun p g ↦ by
      let e : Rm1AbqIdx ≃ { s : PredRm1Idx // ¬ isCRm1 s = true } :=
        { toFun := fun s ↦ ⟨rm1AbqToRm1 s, by rcases s with i | i | j; exact i.1.2; exact i.1.2; exact j.1.2⟩
          invFun := fun
            | ⟨.r0x ⟨i, hi⟩, h⟩ => .inl ⟨⟨i, h⟩, hi⟩
            | ⟨.r0y ⟨i, hi⟩, h⟩ => .inr (.inl ⟨⟨i, h⟩, hi⟩)
            | ⟨.r0r ⟨j, hj⟩, h⟩ => .inr (.inr ⟨⟨j, h⟩, hj⟩)
          left_inv := fun | .inl ⟨⟨_, _⟩, _⟩ | .inr (.inl ⟨⟨_, _⟩, _⟩) | .inr (.inr ⟨⟨_, _⟩, _⟩) => rfl
          right_inv := fun | ⟨.r0x ⟨_, _⟩, _⟩ | ⟨.r0y ⟨_, _⟩, _⟩ | ⟨.r0r ⟨_, _⟩, _⟩ => rfl }
      rw [sum_subtype_of_zero (fun s : PredRm1Idx ↦ ¬ isCRm1 s = true)
        (fun s ↦ predRm1Delta R D (rm1AbqToRm1 p) s * g s) fun s hs ↦ by
        rw [isCRm1_hp R D _ s (by simpa using hs) (by rcases p with i | i | j; exact i.1.2; exact i.1.2; exact j.1.2), zero_mul]]
      exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
    -- Close each of the 12 slots using `hzP0_d`, `hd_F_p1`/`hd_G_p1`, `hz0_d`, `hd_F1`/`hd_G1`!
    rw [hsum]
    have hf12 : (0 : Fin 12).1 = 0 ∧ (1 : Fin 12).1 = 1 ∧ (2 : Fin 12).1 = 2 ∧ (3 : Fin 12).1 = 3 ∧
        (4 : Fin 12).1 = 4 ∧ (5 : Fin 12).1 = 5 ∧ (6 : Fin 12).1 = 6 ∧ (7 : Fin 12).1 = 7 ∧
        (8 : Fin 12).1 = 8 ∧ (9 : Fin 12).1 = 9 ∧ (10 : Fin 12).1 = 10 ∧ (11 : Fin 12).1 = 11 := by decide
    have hmk12 : (⟨2, by omega⟩ : Fin 12) = 2 ∧ (⟨3, by omega⟩ : Fin 12) = 3 ∧ (⟨4, by omega⟩ : Fin 12) = 4 ∧
        (⟨5, by omega⟩ : Fin 12) = 5 ∧ (⟨6, by omega⟩ : Fin 12) = 6 ∧ (⟨7, by omega⟩ : Fin 12) = 7 ∧
        (⟨8, by omega⟩ : Fin 12) = 8 ∧ (⟨9, by omega⟩ : Fin 12) = 9 ∧ (⟨10, by omega⟩ : Fin 12) = 10 ∧
        (⟨11, by omega⟩ : Fin 12) = 11 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hsum_cmp : ∀ g : CmpAbqIdx → (vAlg R).A, ∑ y : CmpAbqIdx, g y =
        g (.inl ()) + g (.inr (.inl ())) + (∑ p : Rm1AbqIdx, g (.inr (.inr (.inl p)))) +
          ∑ r : AbqR0, g (.inr (.inr (.inr r))) := fun g ↦ by
      change ∑ y : Unit ⊕ Unit ⊕ Rm1AbqIdx ⊕ AbqR0, g y = _
      simp only [Fintype.sum_sum_type, Fintype.sum_unique, add_assoc]
    interval_cases an <;> rcases x with ⟨⟩ | ⟨⟩ | p | r <;> (try simp [cmpAbqVert, cmpAbqRel3SlotData, mkRel3SlotData, rel3SlotVert] at hv)
    all_goals
      simp only [T, induceSlot, cmpAbqRel3SlotData, mkRel3SlotData, mkRel3SlotMat, cmpAbqData, cmpAbqDelta,
        rm1AbqData, cmpAbqXP, cmpAbqYP, cmpAbqXR, cmpAbqYR, cmpAbqH1, cmpAbqH0, mkCmpMat,
        rel3SlotDeg, cmpAbqDeg, cmpAbqBase, tval_single, tval_neg, tval_zero, tval_mul,
        zEnt, xAbq, ent, sgn, hf12, hmk12, Fin.mk_zero, Fin.mk_one, hsum_cmp, Fintype.sum_unique,
        Fin.isValue, Fin.reduceEq, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk,
        reduceCtorEq, false_and, and_false, and_self, ↓reduceIte,
        zero_mul, mul_zero, neg_zero, add_zero, zero_add, smul_zero, Finset.sum_const_zero,
        np_0_g, np_1_g, np_2_g, one_zsmul, neg_one_zsmul, neg_mul, Finset.sum_neg_distrib,
        mul_assoc, ← Finset.mul_sum,
        (VSpec.ofC0 (c0_xP R)).left, (VSpec.ofC0 (c0_xP R)).right,
        (VSpec.ofC0 (c0_yP R)).left, (VSpec.ofC0 (c0_yP R)).right, eV_idem]
      try simp only [TwistEnd.val, Submodule.coe_zero, Pi.zero_apply, zero_mul, mul_zero, neg_zero, add_zero, zero_add, Finset.sum_const_zero, mul_assoc, ← Finset.mul_sum]
    · rw [← sum_eH0_abq, ← sum_p1r_abq, hzP0_d 0]; simp only [Fin.val_zero]; abel
    · rw [← sum_eH0_abq, ← sum_p1r_abq, hzP0_d 1]; simp only [Fin.val_one]; abel
    · rw [← sum_eH0_abq, ← sum_p1r_abq, hzP0_d 2]; simp only [z0, z1, Fin.val_two, ↓reduceIte, mul_zero, Finset.sum_const_zero]; abel
    · have h : (vAlg R).d (zP1 0) = (∑ r, pVal R (predH1 R D H) .p1x r.1 * cmpF1 R D H N 0 r) -
          ∑ r, pVal R (predH1 R D H) .p1x r.1 * cmpG1 R 0 r := by
        dsimp only [zP1]; rw [vd_sub, hd_F_p1 0, hd_G_p1 0]; simp only [Fin.castSucc_zero, ↓reduceIte]; abel
      trans (∑ r : AbqR0, pVal R (predH1 R D H) .p1x r.1.1 * z1 0 (abqR0ToR0 r)) + -(vAlg R).d (zP1 0)
      · refine congrArg (· + _) (Finset.sum_congr rfl fun r _ ↦ congrArg (· * _) ?_)
        rw [Finset.sum_eq_single (.inl r) (fun p _ hp ↦ by rcases p with i | _ | _ <;> first | exact mul_zero _ | (dsimp only; rw [if_neg (fun h ↦ hp (congrArg Sum.inl h)), mul_zero])) (by simp)]
        dsimp only; rw [if_pos rfl]; exact (eH0_spec R D H (.r0x (abqR0ToR0 r))).right
      rw [← sum_r0_abq_eq R (fun r ↦ pVal R (predH1 R D H) .p1x r.1 * z1 0 r) fun k ↦ by
            fin_cases k <;> (rw [pVal_predH1_eq R .p1x (by simp)]; exact zero_mul _)]
      simp only [z1, Fin.reduceEq, ↓reduceIte]
      rw [h]; simp only [mul_sub, Finset.sum_sub_distrib]; abel
    · have h : (vAlg R).d (zP1 1) = (∑ r, pVal R (predH1 R D H) .p1x r.1 * cmpF1 R D H N 1 r) -
          ∑ r, pVal R (predH1 R D H) .p1x r.1 * cmpG1 R 1 r := by
        dsimp only [zP1]; rw [vd_sub, hd_F_p1 1, hd_G_p1 1]; abel
      trans (∑ r : AbqR0, pVal R (predH1 R D H) .p1x r.1.1 * z1 1 (abqR0ToR0 r)) + -(vAlg R).d (zP1 1)
      · refine congrArg (· + _) (Finset.sum_congr rfl fun r _ ↦ congrArg (· * _) ?_)
        rw [Finset.sum_eq_single (.inl r) (fun p _ hp ↦ by rcases p with i | _ | _ <;> first | exact mul_zero _ | (dsimp only; rw [if_neg (fun h ↦ hp (congrArg Sum.inl h)), mul_zero])) (by simp)]
        dsimp only; rw [if_pos rfl]; exact (eH0_spec R D H (.r0x (abqR0ToR0 r))).right
      rw [← sum_r0_abq_eq R (fun r ↦ pVal R (predH1 R D H) .p1x r.1 * z1 1 r) fun k ↦ by
            fin_cases k <;> (rw [pVal_predH1_eq R .p1x (by simp)]; exact zero_mul _)]
      simp only [z1, Fin.reduceEq, ↓reduceIte]
      rw [h]; simp only [mul_sub, Finset.sum_sub_distrib]; abel
    · rw [hsum_rm1_abq p (z0 0), Int.negOnePow_add, Units.val_mul, show ((1 : ℤ).negOnePow : ℤ) = -1 from rfl,
        neg_one_mul, neg_smul]
      have hz := hz0_d 0 (rm1AbqToRm1 p)
      rcases p with i | i | j <;> simp only [cmpKron, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Finset.sum_const_zero, zero_mul, add_zero, zero_add] at hz ⊢
      · exact (fun {M : Type} [AddCommGroup M] {a b : M} (h : a + b = 0) ↦ (by rw [show -a + -b = -(a + b) by abel, h, neg_zero] : -a + -b = 0)) hz
      · rw [Finset.sum_eq_single i (fun r _ hr ↦ by rw [ite_eq_right hr.symm, zero_mul]) (by simp), ite_eq_left rfl, (hz1_s 0 (abqR0ToR0 i)).left]
        exact (fun {M : Type} [AddCommGroup M] {a b c : M} (h : a + b = c) ↦ (by rw [show -a + c + -b = c - (a + b) by abel, h, sub_self] : -a + c + -b = 0)) hz
      · exact (fun {M : Type} [AddCommGroup M] {a b : M} (h : a + b = 0) ↦ (by rw [show -a + -b = -(a + b) by abel, h, neg_zero] : -a + -b = 0)) hz
    · rw [hsum_rm1_abq p (z0 1), Int.negOnePow_add, Units.val_mul, show ((1 : ℤ).negOnePow : ℤ) = -1 from rfl,
        neg_one_mul, neg_smul]
      have hz := hz0_d 1 (rm1AbqToRm1 p)
      rcases p with i | i | j <;> simp only [cmpKron, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Finset.sum_const_zero, zero_mul, add_zero, zero_add, neg_mul, neg_zero, Finset.sum_neg_distrib] at hz ⊢
      · rw [Finset.sum_eq_single i (fun r _ hr ↦ by rw [ite_eq_right hr.symm, zero_mul]) (by simp), ite_eq_left rfl, (hz1_s 0 (abqR0ToR0 i)).left]
        exact (fun {M : Type} [AddCommGroup M] {a b c : M} (h : a + b = c) ↦ (by rw [show -a + c + -b = c - (a + b) by abel, h, sub_self] : -a + c + -b = 0)) hz
      · rw [Finset.sum_eq_single i (fun r _ hr ↦ by rw [ite_eq_right hr.symm, zero_mul]) (by simp), ite_eq_left rfl, (hz1_s 1 (abqR0ToR0 i)).left]
        exact (fun {M : Type} [AddCommGroup M] {a b c : M} (h : a + b = -c) ↦ (by rw [show -a + -c + -b = -(c + (a + b)) by abel, h, add_neg_cancel, neg_zero] : -a + -c + -b = 0)) hz
      · exact (fun {M : Type} [AddCommGroup M] {a b : M} (h : a + b = 0) ↦ (by rw [show -a + -b = -(a + b) by abel, h, neg_zero] : -a + -b = 0)) hz
    · rw [hsum_rm1_abq p (z0 2), Int.negOnePow_add, Units.val_mul, show ((1 : ℤ).negOnePow : ℤ) = -1 from rfl,
        neg_one_mul, neg_smul]
      have hz := hz0_d 2 (rm1AbqToRm1 p)
      have hz2 : ∀ r, z1 2 r = 0 := fun _ ↦ rfl
      rcases p with i | i | j <;> simp only [cmpKron, hz2, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Finset.sum_const_zero, zero_mul, mul_zero, add_zero, zero_add, neg_zero] at hz ⊢
      · rw [Finset.sum_eq_single i (fun r _ hr ↦ by rw [ite_eq_right hr.symm, zero_mul]) (by simp), ite_eq_left rfl, (hz1_s 1 (abqR0ToR0 i)).left]
        exact (fun {M : Type} [AddCommGroup M] {a b c : M} (h : a + b = c) ↦ (by rw [show -a + c + -b = c - (a + b) by abel, h, sub_self] : -a + c + -b = 0)) hz
      · exact (fun {M : Type} [AddCommGroup M] {a b : M} (h : a + b = 0) ↦ (by rw [show -a + -b = -(a + b) by abel, h, neg_zero] : -a + -b = 0)) hz
      · exact (fun {M : Type} [AddCommGroup M] {a b : M} (h : a + b = 0) ↦ (by rw [show -a + -b = -(a + b) by abel, h, neg_zero] : -a + -b = 0)) hz
    · simp [z0, z1, vd_zero]
    · rw [hsum_r0_abq r (z1 0)]; simp only [z1, Fin.reduceEq, ↓reduceIte, mul_sub, Finset.sum_sub_distrib, vd_sub, smul_sub, zero_add]
      rw [show ∀ a b a' b' : (vAlg R).A, a - b + (a' - b') = (a + a') - (b + b') from fun _ _ _ _ ↦ by abel, hd_F1 0 (abqR0ToR0 r), hd_G1 0 (abqR0ToR0 r), sub_self]
    · rw [hsum_r0_abq r (z1 1)]; simp only [z1, Fin.reduceEq, ↓reduceIte, mul_sub, Finset.sum_sub_distrib, vd_sub, smul_sub, zero_add]
      rw [show ∀ a b a' b' : (vAlg R).A, a - b + (a' - b') = (a + a') - (b + b') from fun _ _ _ _ ↦ by abel, hd_F1 1 (abqR0ToR0 r), hd_G1 1 (abqR0ToR0 r), sub_self]
    · simp [z1, vd_zero]
  obtain ⟨yAbq, hyAbq, hdyAbq, hyAbqR⟩ := exists_d_eq_right (predCmpAbqCx_acyclic R D H)
    (eV_mem R 4) (eV_idem R 4) (eV_d R 4) (m := -1)
    (fun q ↦ ((hzEnt_s q).cast_deg (by ring)).mem) hxAbq_d (fun q ↦ (hzEnt_s q).right)
  -- Step 2: Gauge `yAbq(11) = 0` via `h2Cone_v2_acyclic`, then `yAbq'(8) = 0` via `eH0Cone_acyclic`!
  let ye11 : AbqR0 → (vAlg R).A := fun r ↦ ent T yAbq ⟨(11, .inr (.inr (.inr r))), rfl⟩
  let ye8 : Rm1AbqIdx → (vAlg R).A := fun p ↦ ent T yAbq ⟨(8, .inr (.inr (.inl p))), rfl⟩
  let ye7 : Rm1AbqIdx → (vAlg R).A := fun p ↦ ent T yAbq ⟨(7, .inr (.inr (.inl p))), rfl⟩
  let ye4 : (vAlg R).A := ent T yAbq ⟨(4, .inr (.inl ())), rfl⟩
  let ye2 : (vAlg R).A := ent T yAbq ⟨(2, .inl ()), rfl⟩
  let aX : (vAlg R).A := -∑ p : Rm1AbqIdx, eH0 R D H (rm1AbqToRm1 p) * ye8 p
  let aY : (vAlg R).A := (∑ p : Rm1AbqIdx, eH0 R D H (rm1AbqToRm1 p) * ye7 p) - ye4 - bY
  let aR : (vAlg R).A := ye2 - bR
  let C2 := cone (vertSliceMap (predAbqDelta_vert R D) (p2Delta_vert R) (h2Map R D H) (h2Phi_vert R D H) 2)
  have hye_s : ∀ q, VSpec R (cmpAbqBase q.1.2) 4 (-1 - T.deg q) (ent T yAbq q) := fun q ↦
    ⟨f_ent T yAbq q, hyAbqR q, (mem_grading_iff T).mp hyAbq q⟩
  have hbY_s : VSpec R 1 4 (-2) bY :=
    ((pVal_vspec R D (N.rel3S_mem 2) .p0 .e).cast_deg (by decide)).sub
      (((U.mu2_spec.sub
        ((((hDiff0_spec R D H).mul (VSpec.ofHS (HasSpec.ofLabel R (.abvR 2 2) rfl)) |>.cast_deg (by decide)).sub
          ((hDiff0X_spec R D H).mul (VSpec.ofC0 (c0_av R 1)) |>.cast_deg (by decide))).sub
          ((hDiff0Y_spec R D H).mul (VSpec.ofC0 (c0_av R 2)) |>.cast_deg (by decide)))).add
        ((hDiff1Row_spec R D H ⟨.p1y, rfl⟩ 10).mul U.dInf_spec |>.cast_deg (by change (-2 : ℤ) + 0 - 0 + 0 = -2; rfl))).sub
        ((hDiff1Y_spec R D H).mul U.lam3_spec |>.cast_deg (by decide)))
  have hbR_s : VSpec R 0 4 (-3) bR :=
    (((U.mu0_spec.sub ((hDiff1R_spec R D H).mul U.lam3_spec |>.cast_deg (by decide))).add
      ((hDiff1Row_spec R D H ⟨.p1r, rfl⟩ 10).mul U.dInf_spec |>.cast_deg (by change (-2 : ℤ) + 0 - 1 + 0 = -3; rfl))).add
      ((VSpec.ofC0 (c0_yP R)).mul
        ((((hDiff0_spec R D H).mul U.lam2_spec |>.cast_deg (by change (-1 : ℤ) + -2 = -3; rfl)).add
          ((hDiff0X_spec R D H).mul U.lam3_spec |>.cast_deg (by change (-2 : ℤ) + -1 = -3; rfl))).add
          ((hDiff0Row_spec R D H 15).mul U.dInf_spec |>.cast_deg (by change (-2 : ℤ) + -1 - 0 + 0 = -3; rfl))) |>.cast_deg (by change (0 : ℤ) + -3 = -3; rfl))).neg
  let xC2 : (module C2).M := (⟨fun
    | .inl ⟨.q0r, _⟩ => aR | .inl ⟨.q0x, _⟩ => aX | .inl ⟨.q0y, _⟩ => aY | .inl _ => 0
    | .inr r => ye11 r, fun q ↦ by
      rcases q with ⟨v, h⟩ | r
      · cases v with
        | q0r => exact ((hye_s ⟨(2, .inl ()), rfl⟩).sub hbR_s).left
        | q0x => exact (vspec_sum_g R fun p ↦ ((eH0_spec R D H (rm1AbqToRm1 p)).mul (hye_s ⟨(8, .inr (.inr (.inl p))), rfl⟩)).cast_deg (by change (rm1AbqToRm1 p).deg + (-1 - (1 + (rm1AbqToRm1 p).deg)) = -2; ring)).neg.left
        | q0y => exact (((vspec_sum_g R fun p ↦ ((eH0_spec R D H (rm1AbqToRm1 p)).mul (hye_s ⟨(7, .inr (.inr (.inl p))), rfl⟩)).cast_deg (by change (rm1AbqToRm1 p).deg + (-1 - (1 + (rm1AbqToRm1 p).deg)) = -2; ring)).sub ((hye_s ⟨(4, .inr (.inl ())), rfl⟩).cast_deg (by change (-1 : ℤ) - (1 + 0) = -2; rfl))).sub hbY_s).left
        | _ => simp [P2Idx.vert] at h
      · exact (hye_s ⟨(11, .inr (.inr (.inr r))), rfl⟩).left⟩ : sub C2)
  -- Reuse extracted slot-differential helpers for `cmpT R D H`.
  have hmk12' : (⟨2, by omega⟩ : Fin 12) = 2 ∧ (⟨3, by omega⟩ : Fin 12) = 3 ∧ (⟨4, by omega⟩ : Fin 12) = 4 ∧
      (⟨5, by omega⟩ : Fin 12) = 5 ∧ (⟨6, by omega⟩ : Fin 12) = 6 ∧ (⟨7, by omega⟩ : Fin 12) = 7 ∧
      (⟨8, by omega⟩ : Fin 12) = 8 ∧ (⟨9, by omega⟩ : Fin 12) = 9 ∧ (⟨10, by omega⟩ : Fin 12) = 10 ∧
      (⟨11, by omega⟩ : Fin 12) = 11 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hd_T_11 : ∀ (y : (module T).M) (r : AbqR0),
      ent T ((module T).d y) ⟨(11, .inr (.inr (.inr r))), rfl⟩ =
        (∑ s : AbqR0, p1PredDelta R D r.1.1 s.1.1 * ent T y ⟨(11, .inr (.inr (.inr s))), rfl⟩) +
          ((r.1.1.deg).negOnePow : ℤ) • (vAlg R).d (ent T y ⟨(11, .inr (.inr (.inr r))), rfl⟩) :=
    fun y r ↦ hd_cmpT_911 R D H y 2 r
  let hd_T_58 := fun (y : (module T).M) (k : Fin 4) (p : Rm1AbqIdx) ↦ hd_cmpT_58 R D H y k p
  let hd_T_4 := fun (y : (module T).M) ↦ hd_cmpT_4 R D H y
  let hd_T_2 := fun (y : (module T).M) ↦ hd_cmpT_2 R D H y
  have hd_eH0_abq : ∀ (f : Rm1AbqIdx → (vAlg R).A) {m : ℤ},
      (∀ s, VSpec R (rm1AbqToRm1 s).base 4 (m - (rm1AbqToRm1 s).deg) (f s)) →
      (vAlg R).d (∑ s : Rm1AbqIdx, eH0 R D H (rm1AbqToRm1 s) * f s) =
        ∑ s : Rm1AbqIdx, eH0 R D H (rm1AbqToRm1 s) *
          ((∑ t : Rm1AbqIdx, (rm1AbqData R D).δ s t * f t) + ((rm1AbqToRm1 s).deg.negOnePow : ℤ) • (vAlg R).d (f s)) := by
    intro f m hf; rw [map_sum]
    have h1 : ∀ s : Rm1AbqIdx, (vAlg R).d (eH0 R D H (rm1AbqToRm1 s) * f s) =
        (∑ t : Rm1AbqIdx, eH0 R D H (rm1AbqToRm1 t) * (rm1AbqData R D).δ t s) * f s +
          eH0 R D H (rm1AbqToRm1 s) * (((rm1AbqToRm1 s).deg.negOnePow : ℤ) • (vAlg R).d (f s)) := fun s ↦ by
      have hch := (eH0AbqMap R D H).chain () s
      rw [Fintype.sum_unique, show (unitCol R 1).δ () () = 0 from rfl, zero_mul, zero_add, show sgn (unitCol R 1) () = 1 from rfl, one_zsmul] at hch
      rw [DGA.leibniz_left (vAlg R) (eH0_spec R D H _).mem (f s), show (vAlg R).d (eH0 R D H (rm1AbqToRm1 s)) = _ from hch, mul_smul_comm]
      rfl
    rw [Finset.sum_congr rfl fun s _ ↦ h1 s, Finset.sum_add_distrib]
    simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact congrArg (· + _) Finset.sum_comm
  have hy11_d : ∀ r : AbqR0, (∑ s : AbqR0, p1PredDelta R D r.1.1 s.1.1 * ye11 s) +
      ((r.1.1.deg).negOnePow : ℤ) • (vAlg R).d (ye11 r) = 0 := fun r ↦ by
    have h : ent T ((module T).d yAbq) ⟨(11, .inr (.inr (.inr r))), rfl⟩ = ent T xAbq ⟨(11, .inr (.inr (.inr r))), rfl⟩ :=
      congrArg (fun z ↦ ent T z ⟨(11, .inr (.inr (.inr r))), rfl⟩) hdyAbq
    rw [hd_T_11] at h; simpa [xAbq, ent, zEnt, z1, ye11] using h
  have hy8_d : ∀ p : Rm1AbqIdx, (∑ q : Rm1AbqIdx, (rm1AbqData R D).δ p q * ye8 q) +
      ((rm1AbqToRm1 p).deg.negOnePow : ℤ) • (vAlg R).d (ye8 p) =
        match p with | .inl r => ye11 r | _ => 0 := fun p ↦ by
    have h := congrArg (fun z ↦ ent T z ⟨(8, .inr (.inr (.inl p))), rfl⟩) hdyAbq
    have h' := hd_T_58 yAbq 3 p; simp only [show (3 : Fin 4).1 = 3 from rfl, hmk12'] at h'; rw [h'] at h
    change -_ + _ = z0 3 (rm1AbqToRm1 p) at h
    rcases p with r | r | j <;> simp only [z0, ↓reduceIte] at h ⊢ <;>
      exact (fun {M : Type} [AddCommGroup M] {a b : M} (h'' : -a + b = 0) ↦
        (eq_of_sub_eq_zero (by rw [show a - b = -(-a + b) by abel, h'', neg_zero]) : a = b)) h
  have hy7_d : ∀ p : Rm1AbqIdx, (∑ q : Rm1AbqIdx, (rm1AbqData R D).δ p q * ye7 q) +
      ((rm1AbqToRm1 p).deg.negOnePow : ℤ) • (vAlg R).d (ye7 p) =
        -z0 2 (rm1AbqToRm1 p) +
          match p with
          | .inl r => ent T yAbq ⟨(10, .inr (.inr (.inr r))), rfl⟩
          | .inr (.inl r) => -ye11 r
          | _ => 0 := fun p ↦ by
    have h := congrArg (fun z ↦ ent T z ⟨(7, .inr (.inr (.inl p))), rfl⟩) hdyAbq
    have h' := hd_T_58 yAbq 2 p; simp only [Fin.val_two, hmk12'] at h'; rw [h'] at h
    change -_ + _ = z0 2 (rm1AbqToRm1 p) at h
    rcases p with r | r | j <;> simp only at h ⊢ <;>
      exact (fun {M : Type} [AddCommGroup M] {a b c : M} (h'' : -a + b = c) ↦
        (eq_of_sub_eq_zero (by rw [show a - (-c + b) = c - (-a + b) by abel, h'', sub_self]) : a = -c + b)) h
  have hy4_d : (vAlg R).d ye4 = -zP1 1 +
      ∑ r : AbqR0, pVal R (predH1 R D H) .p1x r.1.1 * ent T yAbq ⟨(10, .inr (.inr (.inr r))), rfl⟩ := by
    have h := congrArg (fun z ↦ ent T z ⟨(4, .inr (.inl ())), rfl⟩) hdyAbq
    rw [hd_T_4] at h; exact (fun {M : Type} [AddCommGroup M] {a b c : M} (h'' : -a + b = c) ↦
      (eq_of_sub_eq_zero (by rw [show a - (-c + b) = c - (-a + b) by abel, h'', sub_self]) : a = -c + b)) h
  have hy2_d : (vAlg R).d ye2 = zP0 2 + p1V R (xP R) * ye4 -
      p1V R (xP R) * (∑ p : Rm1AbqIdx, eH0 R D H (rm1AbqToRm1 p) * ye7 p) -
      p1V R (yP R) * (∑ p : Rm1AbqIdx, eH0 R D H (rm1AbqToRm1 p) * ye8 p) +
      ∑ r : AbqR0, pVal R (predH1 R D H) .p1r r.1.1 * ye11 r := by
    have h := congrArg (fun z ↦ ent T z ⟨(2, .inl ()), rfl⟩) hdyAbq
    rw [hd_T_2] at h; exact (fun {M : Type} [AddCommGroup M] {a b c d e f : M} (h'' : a - b + c + d - e = f) ↦
      (eq_of_sub_eq_zero (by rw [show a - (f + b - c - d + e) = (a - b + c + d - e) - f by abel, h'', sub_self]) : a = f + b - c - d + e)) h
  have hxC2_d : (module C2).d xC2 = 0 := by
    refine ent_ext C2 (funext fun p ↦ ?_)
    rw [ent_d, Fintype.sum_sum_type]
    let e2 : Fin 3 ≃ P2V2 :=
      { toFun := fun | 0 => ⟨.q0r, rfl⟩ | 1 => ⟨.q0x, rfl⟩ | 2 => ⟨.q0y, rfl⟩
        invFun := fun | ⟨.q0r, _⟩ => 0 | ⟨.q0x, _⟩ => 1 | _ => 2
        left_inv := fun k ↦ by fin_cases k <;> rfl
        right_inv := fun ⟨a, ha⟩ ↦ by cases a <;> first | rfl | simp [P2Idx.vert] at ha }
    rcases p with ⟨a, ha⟩ | r
    · rw [← Fintype.sum_equiv e2 _ _ (fun _ ↦ rfl), Fin.sum_univ_three]
      cases a <;> (try simp [P2Idx.vert] at ha)
      · change 0 * aR + p1V R (yP R) * aX + (-p1V R (xP R)) * aY +
            (∑ r : AbqR0, pVal R (predH1 R D H) .p1r r.1.1 * ye11 r) + (-1 : ℤ) • (vAlg R).d aR = 0
        rw [zero_mul, zero_add, show aR = ye2 - bR from rfl, vd_sub, hy2_d, hd_bR]
        dsimp only [aX, aY]; simp only [neg_one_zsmul, neg_mul, mul_neg, mul_sub]; abel
      · change (0 + 0 + 0) + (∑ r : AbqR0, pVal R (predH1 R D H) .p1x r.1.1 * ye11 r) + (1 : ℤ) • (vAlg R).d aX = 0
        dsimp only [aX]; rw [vd_neg, hd_eH0_abq ye8 (m := -2) (fun s ↦ (hye_s ⟨(8, .inr (.inr (.inl s))), rfl⟩).cast_deg (by change -1 - (1 + (rm1AbqToRm1 s).deg) = -2 - (rm1AbqToRm1 s).deg; omega))]
        simp_rw [hy8_d]; rw [Fintype.sum_sum_type, Fintype.sum_sum_type]; simp [eH0]
      · change (0 + 0 + 0) + (∑ r : AbqR0, pVal R (predH1 R D H) .p1y r.1.1 * ye11 r) + (1 : ℤ) • (vAlg R).d aY = 0
        dsimp only [aY]; rw [vd_sub, vd_sub, hd_eH0_abq ye7 (m := -2) (fun s ↦ (hye_s ⟨(7, .inr (.inr (.inl s))), rfl⟩).cast_deg (by change -1 - (1 + (rm1AbqToRm1 s).deg) = -2 - (rm1AbqToRm1 s).deg; omega)),
          hy4_d, hd_bY, sum_eH0_abq]
        simp_rw [hy7_d, mul_add, Finset.sum_add_distrib]
        rw [show (∑ s : Rm1AbqIdx, eH0 R D H (rm1AbqToRm1 s) *
              match s with | .inl r => ent T yAbq ⟨(10, .inr (.inr (.inr r))), rfl⟩ | .inr (.inl r) => -ye11 r | _ => 0) =
            (∑ r : AbqR0, pVal R (predH1 R D H) .p1x r.1.1 * ent T yAbq ⟨(10, .inr (.inr (.inr r))), rfl⟩) -
              ∑ r : AbqR0, pVal R (predH1 R D H) .p1y r.1.1 * ye11 r from by
          rw [Fintype.sum_sum_type, Fintype.sum_sum_type]; simp [eH0, sub_eq_add_neg]]
        simp only [mul_neg, Finset.sum_neg_distrib, one_zsmul, add_zero, zero_add]; abel
    · have hsgn : ((r.1.1.deg - 1).negOnePow : ℤ) = -((r.1.1.deg).negOnePow : ℤ) := by
        rw [Int.negOnePow_sub, Int.negOnePow_one, Units.val_mul, Units.val_neg, Units.val_one]; ring
      change (∑ _ : P2V2, (0 : (vAlg R).A) * _) + (∑ s : AbqR0, (-p1PredDelta R D r.1.1 s.1.1) * ye11 s) +
        ((r.1.1.deg - 1).negOnePow : ℤ) • (vAlg R).d (ye11 r) = 0
      simp only [zero_mul, Finset.sum_const_zero, zero_add, neg_mul, Finset.sum_neg_distrib,
        hsgn, neg_smul, ← neg_add, neg_eq_zero, hy11_d r]
  obtain ⟨uC2, huC2, hduC2, huC2R⟩ := exists_d_eq_right (h2Cone_v2_acyclic R D H)
    (eV_mem R 4) (eV_idem R 4) (eV_d R 4) (m := -3) (x := xC2)
    (fun q ↦ by
      rcases q with ⟨v, h⟩ | r
      · cases v with
        | q0r => exact ((hye_s ⟨(2, .inl ()), rfl⟩).sub hbR_s |>.cast_deg (by change (-1 : ℤ) - (2 + 0) = -3 + 1 - 1; rfl)).mem
        | q0x => exact ((vspec_sum_g R fun p ↦ ((eH0_spec R D H (rm1AbqToRm1 p)).mul (hye_s ⟨(8, .inr (.inr (.inl p))), rfl⟩)).cast_deg (by change (rm1AbqToRm1 p).deg + (-1 - (1 + (rm1AbqToRm1 p).deg)) = -2; ring)).neg.cast_deg (by change (-2 : ℤ) = -3 + 1 - 0; rfl)).mem
        | q0y => exact ((((vspec_sum_g R fun p ↦ ((eH0_spec R D H (rm1AbqToRm1 p)).mul (hye_s ⟨(7, .inr (.inr (.inl p))), rfl⟩)).cast_deg (by change (rm1AbqToRm1 p).deg + (-1 - (1 + (rm1AbqToRm1 p).deg)) = -2; ring)).sub ((hye_s ⟨(4, .inr (.inl ())), rfl⟩).cast_deg (by change (-1 : ℤ) - (1 + 0) = -2; rfl))).sub hbY_s).cast_deg (by change (-2 : ℤ) = -3 + 1 - 0; rfl)).mem
        | _ => simp [P2Idx.vert] at h
      · have hm := (hye_s ⟨(11, .inr (.inr (.inr r))), rfl⟩).mem; rwa [show -1 - T.deg ⟨(11, .inr (.inr (.inr r))), rfl⟩ = -3 + 1 - (r.1.1.deg - 1) by change -1 - (0 + r.1.1.deg) = _; ring] at hm)
    hxC2_d
    (fun q ↦ by
      rcases q with ⟨v, h⟩ | r
      · cases v with
        | q0r => exact ((hye_s ⟨(2, .inl ()), rfl⟩).sub hbR_s).right
        | q0x => exact (vspec_sum_g R fun p ↦ ((eH0_spec R D H (rm1AbqToRm1 p)).mul (hye_s ⟨(8, .inr (.inr (.inl p))), rfl⟩)).cast_deg (by change (rm1AbqToRm1 p).deg + (-1 - (1 + (rm1AbqToRm1 p).deg)) = -2; ring)).neg.right
        | q0y => exact (((vspec_sum_g R fun p ↦ ((eH0_spec R D H (rm1AbqToRm1 p)).mul (hye_s ⟨(7, .inr (.inr (.inl p))), rfl⟩)).cast_deg (by change (rm1AbqToRm1 p).deg + (-1 - (1 + (rm1AbqToRm1 p).deg)) = -2; ring)).sub ((hye_s ⟨(4, .inr (.inl ())), rfl⟩).cast_deg (by change (-1 : ℤ) - (1 + 0) = -2; rfl))).sub hbY_s).right
        | _ => simp [P2Idx.vert] at h
      · exact hyAbqR _)
  let u11 : (module T).M := (⟨fun
    | ⟨(a, .inr (.inr (.inr r))), _⟩ => if a.1 = 11 then ent C2 uC2 (.inr r) else 0
    | _ => 0, fun q ↦ by
      rcases q with ⟨⟨a, x⟩, _⟩
      rcases x with _ | _ | _ | r
      · exact mul_zero _
      · exact mul_zero _
      · exact mul_zero _
      · dsimp only; split_ifs <;> first | exact f_ent C2 uC2 (.inr r) | exact mul_zero _⟩ : sub T)
  have hu11_mem : u11 ∈ (module T).grading (-2) := fun q ↦ by
    rcases q with ⟨⟨a, x⟩, _⟩
    rcases x with _ | _ | _ | r
    · exact Submodule.zero_mem _
    · exact Submodule.zero_mem _
    · exact Submodule.zero_mem _
    · dsimp only [u11, ent]; split_ifs with ha
      · have hm := (mem_grading_iff C2).mp huC2 (.inr r)
        rwa [show -2 - T.deg ⟨(a, .inr (.inr (.inr r))), _⟩ = -3 - C2.deg (.inr r) by
          have ha' : a = 11 := Fin.ext ha; subst ha'
          change -2 - (0 + r.1.1.deg) = -3 - (r.1.1.deg - 1); ring]
      · exact Submodule.zero_mem _
  let yAbq1 : (module T).M := yAbq + (module T).d u11
  have hyAbq1_mem : yAbq1 ∈ (module T).grading (-1) := Submodule.add_mem _ hyAbq ((module T).d_mem (-2) u11 hu11_mem)
  have hdyAbq1 : (module T).d yAbq1 = xAbq := by
    rw [map_add, show (module T).d ((module T).d u11) = 0 from LinearMap.congr_fun (module T).d_comp_d u11, add_zero, hdyAbq]
  have hyAbq1_11 : ∀ r : AbqR0, ent T yAbq1 ⟨(11, .inr (.inr (.inr r))), rfl⟩ = 0 := fun r ↦ by
    have h := congrArg (fun z ↦ ent C2 z (.inr r)) hduC2
    rw [ent_d, Fintype.sum_sum_type] at h
    have hsgn : ((r.1.1.deg - 1).negOnePow : ℤ) = -((r.1.1.deg).negOnePow : ℤ) := by
      rw [Int.negOnePow_sub, Int.negOnePow_one, Units.val_mul, Units.val_neg, Units.val_one]; ring
    change (∑ _ : P2V2, (0 : (vAlg R).A) * _) + (∑ s : AbqR0, (-p1PredDelta R D r.1.1 s.1.1) * ent C2 uC2 (.inr s)) +
      ((r.1.1.deg - 1).negOnePow : ℤ) • (vAlg R).d (ent C2 uC2 (.inr r)) = ye11 r at h
    simp only [zero_mul, Finset.sum_const_zero, zero_add, neg_mul, Finset.sum_neg_distrib, hsgn, neg_smul, ← neg_add] at h
    change ye11 r + ent T ((module T).d u11) ⟨(11, .inr (.inr (.inr r))), rfl⟩ = 0
    rw [hd_T_11 u11 r]; change ye11 r + ((∑ s, p1PredDelta R D r.1.1 s.1.1 * ent C2 uC2 (.inr s)) + _) = 0
    rw [← h]; exact neg_add_cancel _
  -- Now gauge `yAbq1(8) = 0` via `eH0Cone_acyclic`!
  let Ce := cone (eH0AbqMap R D H)
  let xCe : (module Ce).M := (⟨fun
    | .inl () => ent C2 uC2 (.inl ⟨.q0x, rfl⟩)
    | .inr p => ent T yAbq1 ⟨(8, .inr (.inr (.inl p))), rfl⟩, fun
    | .inl () => f_ent C2 uC2 (.inl ⟨.q0x, rfl⟩)
    | .inr p => f_ent T yAbq1 _⟩ : sub Ce)
  have hxCe_d : (module Ce).d xCe = 0 := by
    refine ent_ext Ce (funext fun q ↦ ?_)
    rw [ent_d, Fintype.sum_sum_type, Fintype.sum_unique]
    rcases q with ⟨⟩ | p
    · have h := congrArg (fun z ↦ ent C2 z (.inl ⟨.q0x, rfl⟩)) hduC2
      rw [ent_d, Fintype.sum_sum_type] at h
      have h0 : ∑ a : P2V2, p2Delta R .q0x a.1 * ent C2 uC2 (.inl a) = 0 :=
        Finset.sum_eq_zero fun ⟨a, _⟩ _ ↦ by rw [show p2Delta R .q0x a = 0 by cases a <;> rfl, zero_mul]
      change (∑ a : P2V2, p2Delta R .q0x a.1 * ent C2 uC2 (.inl a)) +
        (∑ r : AbqR0, pVal R (predH1 R D H) .p1x r.1.1 * ent C2 uC2 (.inr r)) +
        (1 : ℤ) • (vAlg R).d (ent C2 uC2 (.inl ⟨.q0x, rfl⟩)) = aX at h
      rw [h0, zero_add, one_zsmul] at h
      have h8 : ∑ s : Rm1AbqIdx, eH0 R D H (rm1AbqToRm1 s) * ent T yAbq1 ⟨(8, .inr (.inr (.inl s))), rfl⟩ =
          (∑ s : Rm1AbqIdx, eH0 R D H (rm1AbqToRm1 s) * ye8 s) +
            ∑ r : AbqR0, pVal R (predH1 R D H) .p1x r.1.1 * ent C2 uC2 (.inr r) := by
        have hstep : ∀ s, ent T yAbq1 ⟨(8, .inr (.inr (.inl s))), rfl⟩ =
            ye8 s + match s with | .inl r => ent C2 uC2 (.inr r) | _ => 0 := fun s ↦ by
          change ye8 s + ent T ((module T).d u11) ⟨(8, .inr (.inr (.inl s))), rfl⟩ = _
          have h' := hd_T_58 u11 3 s; simp only [show (3 : Fin 4).1 = 3 from rfl, hmk12'] at h'
          rw [h']; rcases s with r | _ | _ <;> simp [u11, ent, vd_zero]
        simp_rw [hstep, mul_add, Finset.sum_add_distrib]; congr 1
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type]; simp [eH0]
      change 0 * _ + (∑ s : Rm1AbqIdx, eH0 R D H (rm1AbqToRm1 s) * ent T yAbq1 ⟨(8, .inr (.inr (.inl s))), rfl⟩) +
        (1 : ℤ) • (vAlg R).d (ent C2 uC2 (.inl ⟨.q0x, rfl⟩)) = 0
      rw [zero_mul, zero_add, one_zsmul, h8]; dsimp only [aX] at h
      exact (fun {M : Type} [AddCommGroup M] {a b c : M} (h' : b + c = -a) ↦
        (by rw [show a + b + c = a + (b + c) by abel, h', add_neg_cancel] : a + b + c = 0)) h
    · have hsgn : (((rm1AbqToRm1 p).deg - 1).negOnePow : ℤ) = -((rm1AbqToRm1 p).deg.negOnePow : ℤ) := by
        rw [Int.negOnePow_sub, Int.negOnePow_one, Units.val_mul, Units.val_neg, Units.val_one]; ring
      have h := congrArg (fun z ↦ ent T z ⟨(8, .inr (.inr (.inl p))), rfl⟩) hdyAbq1
      have h' := hd_T_58 yAbq1 3 p; simp only [show (3 : Fin 4).1 = 3 from rfl, hmk12'] at h'
      rw [h'] at h
      have hz8 : ent T xAbq ⟨(8, .inr (.inr (.inl p))), rfl⟩ = 0 := by simp [xAbq, ent, zEnt, z0]
      rw [hz8] at h
      have h11 : (match p with | .inl r => ent T yAbq1 ⟨(11, .inr (.inr (.inr r))), rfl⟩ | _ => 0) = 0 := by
        rcases p with r | _ | _ <;> simp [hyAbq1_11]
      change (0 : (vAlg R).A) * _ + (∑ s, (-(rm1AbqData R D).δ p s) * ent T yAbq1 ⟨(8, .inr (.inr (.inl s))), rfl⟩) +
        (((rm1AbqToRm1 p).deg - 1).negOnePow : ℤ) • (vAlg R).d (ent T yAbq1 ⟨(8, .inr (.inr (.inl p))), rfl⟩) = 0
      simp only [zero_mul, zero_add, neg_mul, Finset.sum_neg_distrib, hsgn, neg_smul, ← neg_add]
      rcases p with r | r | j
      · simp only at h ⊢; rw [hyAbq1_11 r, add_zero] at h; exact h
      · simp only [add_zero] at h ⊢; exact h
      · simp only [add_zero] at h ⊢; exact h
  obtain ⟨vCe, hvCe, hdvCe, hvCeR⟩ := exists_d_eq_right (eH0Cone_acyclic R D H)
    (eV_mem R 4) (eV_idem R 4) (eV_d R 4) (m := -4) (x := xCe)
    (fun
      | .inl () => by
          have hm := (mem_grading_iff C2).mp huC2 (.inl ⟨.q0x, rfl⟩)
          rwa [show -3 - C2.deg (.inl ⟨.q0x, rfl⟩) = -4 + 1 - Ce.deg (.inl ()) by change (-3 : ℤ) - 0 = -4 + 1 - 0; rfl] at hm
      | .inr p => by have hm := (mem_grading_iff T).mp hyAbq1_mem ⟨(8, .inr (.inr (.inl p))), rfl⟩; rwa [show -1 - T.deg _ = -4 + 1 - Ce.deg (.inr p) by change -1 - (1 + (rm1AbqToRm1 p).deg) = -4 + 1 - ((rm1AbqToRm1 p).deg - 1); ring] at hm)
    hxCe_d
    (fun
      | .inl () => huC2R (.inl ⟨.q0x, rfl⟩)
      | .inr p => by
          have hr1 : ent T yAbq ⟨(8, .inr (.inr (.inl p))), rfl⟩ * eV R 4 = _ := hyAbqR _
          change (ent T yAbq ⟨(8, .inr (.inr (.inl p))), rfl⟩ + ent T ((module T).d u11) ⟨(8, .inr (.inr (.inl p))), rfl⟩) * eV R 4 =
            ent T yAbq ⟨(8, .inr (.inr (.inl p))), rfl⟩ + ent T ((module T).d u11) ⟨(8, .inr (.inr (.inl p))), rfl⟩
          have h' := hd_T_58 u11 3 p; simp only [show (3 : Fin 4).1 = 3 from rfl, hmk12'] at h'
          rw [add_mul, hr1, h']
          rcases p with r | _ | _ <;>
            simp only [u11, ent, show (11 : Fin 12).1 = 11 from rfl, ↓reduceIte, mul_zero, zero_mul,
              add_zero, zero_add, neg_zero, vd_zero, smul_zero, Finset.sum_const_zero] <;>
            first | rfl | exact congrArg (_ + ·) (huC2R (.inr r)))
  let v8 : (module T).M := (⟨fun
    | ⟨(a, .inr (.inr (.inl p))), _⟩ => if a.1 = 8 then ent Ce vCe (.inr p) else 0
    | _ => 0, fun q ↦ by
      rcases q with ⟨⟨a, x⟩, _⟩
      rcases x with _ | _ | p | _
      · exact mul_zero _
      · exact mul_zero _
      · dsimp only; split_ifs <;> first | exact f_ent Ce vCe (.inr p) | exact mul_zero _
      · exact mul_zero _⟩ : sub T)
  have hv8_mem : v8 ∈ (module T).grading (-2) := fun q ↦ by
    rcases q with ⟨⟨a, x⟩, _⟩
    rcases x with _ | _ | p | _
    · exact Submodule.zero_mem _
    · exact Submodule.zero_mem _
    · dsimp only [v8, ent]; split_ifs with ha
      · have hm := (mem_grading_iff Ce).mp hvCe (.inr p)
        rwa [show -2 - T.deg ⟨(a, .inr (.inr (.inl p))), _⟩ = -4 - Ce.deg (.inr p) by
          have ha' : a = 8 := Fin.ext ha; subst ha'
          change -2 - (1 + (rm1AbqToRm1 p).deg) = -4 - ((rm1AbqToRm1 p).deg - 1); ring]
      · exact Submodule.zero_mem _
    · exact Submodule.zero_mem _
  let yAbq2 : (module T).M := yAbq1 - (module T).d v8
  have hyAbq2_mem : yAbq2 ∈ (module T).grading (-1) := Submodule.sub_mem _ hyAbq1_mem ((module T).d_mem (-2) v8 hv8_mem)
  have hdyAbq2 : (module T).d yAbq2 = xAbq := by
    rw [map_sub, show (module T).d ((module T).d v8) = 0 from LinearMap.congr_fun (module T).d_comp_d v8, sub_zero, hdyAbq1]
  have hyAbq2R : ∀ q, ent T yAbq2 q * eV R 4 = ent T yAbq2 q := fun q ↦ by
    have hd_r : ∀ (m : (module T).M) (k : ℤ), m ∈ (module T).grading k → (∀ s, ent T m s * eV R 4 = ent T m s) →
        ent T ((module T).d m) q * eV R 4 = ent T ((module T).d m) q := fun m k hmk hm ↦ by
      rw [ent_d, add_mul, Finset.sum_mul, smul_mul_assoc,
        show (vAlg R).d (ent T m q) * eV R 4 = (vAlg R).d (ent T m q) from by
          have := congrArg (vAlg R).d (hm q); rwa [vd_mul_rcl R ((mem_grading_iff T).mp hmk q) (eV_d R 4)] at this]
      refine congrArg (· + _) (Finset.sum_congr rfl fun s _ ↦ by rw [mul_assoc, hm s])
    have hu11R : ∀ s, ent T u11 s * eV R 4 = ent T u11 s := fun s ↦ by
      rcases s with ⟨⟨a, x⟩, _⟩; rcases x with _ | _ | _ | r
      · exact zero_mul _
      · exact zero_mul _
      · exact zero_mul _
      · dsimp only [u11, ent]; split_ifs <;> first | exact huC2R (.inr r) | exact zero_mul _
    have hv8R : ∀ s, ent T v8 s * eV R 4 = ent T v8 s := fun s ↦ by
      rcases s with ⟨⟨a, x⟩, _⟩; rcases x with _ | _ | p | _
      · exact zero_mul _
      · exact zero_mul _
      · dsimp only [v8, ent]; split_ifs <;> first | exact hvCeR (.inr p) | exact zero_mul _
      · exact zero_mul _
    change (ent T yAbq q + ent T ((module T).d u11) q - ent T ((module T).d v8) q) * eV R 4 =
      ent T yAbq q + ent T ((module T).d u11) q - ent T ((module T).d v8) q
    rw [sub_mul, add_mul, show ent T yAbq q * eV R 4 = ent T yAbq q from hyAbqR q, hd_r u11 (-2) hu11_mem hu11R, hd_r v8 (-2) hv8_mem hv8R]
  let yb1 : Fin 3 → AbqR0 → (vAlg R).A := fun b r ↦
    ent T yAbq2 ⟨(⟨9 + b.1, by omega⟩, .inr (.inr (.inr r))), by fin_cases b <;> rfl⟩
  let yb0 : Fin 4 → Rm1AbqIdx → (vAlg R).A := fun a p ↦
    ent T yAbq2 ⟨(⟨5 + a.1, by omega⟩, .inr (.inr (.inl p))), by fin_cases a <;> rfl⟩
  have hyb1_2 : ∀ r, yb1 2 r = 0 := fun r ↦ by
    change ent T yAbq1 ⟨(11, .inr (.inr (.inr r))), rfl⟩ - ent T ((module T).d v8) ⟨(11, .inr (.inr (.inr r))), rfl⟩ = 0
    rw [hyAbq1_11 r, hd_T_11 v8 r]; simp [v8, ent, vd_zero]
  have hyb0_3 : ∀ p, yb0 3 p = 0 := fun p ↦ by
    have h := congrArg (fun z ↦ ent Ce z (.inr p)) hdvCe
    rw [ent_d, Fintype.sum_sum_type, Fintype.sum_unique] at h
    have hsgn : (((rm1AbqToRm1 p).deg - 1).negOnePow : ℤ) = -((rm1AbqToRm1 p).deg.negOnePow : ℤ) := by
      rw [Int.negOnePow_sub, Int.negOnePow_one, Units.val_mul, Units.val_neg, Units.val_one]; ring
    change 0 * _ + (∑ s, (-(rm1AbqData R D).δ p s) * ent Ce vCe (.inr s)) +
      (((rm1AbqToRm1 p).deg - 1).negOnePow : ℤ) • (vAlg R).d (ent Ce vCe (.inr p)) =
      ent T yAbq1 ⟨(8, .inr (.inr (.inl p))), rfl⟩ at h
    simp only [zero_mul, zero_add, neg_mul, Finset.sum_neg_distrib, hsgn, neg_smul, ← neg_add] at h
    change ent T yAbq1 ⟨(8, .inr (.inr (.inl p))), rfl⟩ - ent T ((module T).d v8) ⟨(8, .inr (.inr (.inl p))), rfl⟩ = 0
    have h' := hd_T_58 v8 3 p; simp only [show (3 : Fin 4).1 = 3 from rfl, hmk12'] at h'
    rw [h']; simp only [v8, ent, show (8 : Fin 12).1 = 8 from rfl, ↓reduceIte, ite_self]
    have h0 : (match (3 : ℕ), p with | 0, .inr (.inl _) => (0 : (vAlg R).A) | 1, .inl _ => 0 | 1, .inr (.inl _) => -0 | 2, .inl _ => 0 | 2, .inr (.inl _) => -0 | 3, .inl _ => 0 | _, _ => 0) = 0 := by rcases p with _ | _ | _ <;> rfl
    rw [h0, add_zero]; dsimp only [ent] at h; rw [h, sub_self]
  have hyb1_s : ∀ b r, VSpec R r.1.1.base 4 (-1 - r.1.1.deg) (yb1 b r) := fun b r ↦
    ⟨f_ent T yAbq2 _, hyAbq2R _, by
      have hm := (mem_grading_iff T).mp hyAbq2_mem ⟨(⟨9 + b.1, by omega⟩, .inr (.inr (.inr r))), by fin_cases b <;> rfl⟩
      rwa [show -1 - T.deg _ = -1 - r.1.1.deg by fin_cases b <;> (change -1 - (0 + r.1.1.deg) = -1 - r.1.1.deg; ring)] at hm⟩
  have hyb0_s : ∀ a p, VSpec R (rm1AbqToRm1 p).base 4 (-2 - (rm1AbqToRm1 p).deg) (yb0 a p) := fun a p ↦
    ⟨f_ent T yAbq2 _, hyAbq2R _, by
      have hm := (mem_grading_iff T).mp hyAbq2_mem ⟨(⟨5 + a.1, by omega⟩, .inr (.inr (.inl p))), by fin_cases a <;> rfl⟩
      rwa [show -1 - T.deg _ = -2 - (rm1AbqToRm1 p).deg by fin_cases a <;> (change -1 - (1 + (rm1AbqToRm1 p).deg) = -2 - (rm1AbqToRm1 p).deg; ring)] at hm⟩
  have hyb0_d : ∀ a p, (∑ q : Rm1AbqIdx, (rm1AbqData R D).δ p q * yb0 a q) +
      ((rm1AbqToRm1 p).deg.negOnePow : ℤ) • (vAlg R).d (yb0 a p) =
        -z0 a (rm1AbqToRm1 p) +
          match a.1, p with
          | 0, .inr (.inl r) => yb1 0 r
          | 1, .inl r => yb1 0 r | 1, .inr (.inl r) => -yb1 1 r
          | 2, .inl r => yb1 1 r | 2, .inr (.inl r) => -yb1 2 r
          | 3, .inl r => yb1 2 r | _, _ => 0 := fun a p ↦ by
    have h := congrArg (fun z ↦ ent T z ⟨(⟨5 + a.1, by omega⟩, .inr (.inr (.inl p))), by fin_cases a <;> rfl⟩) hdyAbq2
    rw [hd_T_58 yAbq2 a p] at h
    have hz : ent T xAbq ⟨(⟨5 + a.1, by omega⟩, .inr (.inr (.inl p))), by fin_cases a <;> rfl⟩ = z0 a (rm1AbqToRm1 p) := by
      fin_cases a <;> rfl
    rw [hz] at h
    exact (fun {M : Type} [AddCommGroup M] {u v w : M} (h' : -u + v = w) ↦
      (eq_of_sub_eq_zero (by rw [show u - (-w + v) = w - (-u + v) by abel, h', sub_self]) : u = -w + v)) h
  have hyb1_d : ∀ b r, (∑ s : AbqR0, p1PredDelta R D r.1.1 s.1.1 * yb1 b s) +
      ((r.1.1.deg).negOnePow : ℤ) • (vAlg R).d (yb1 b r) = z1 b (abqR0ToR0 r) := fun b r ↦ by
    have h := congrArg (fun z ↦ ent T z ⟨(⟨9 + b.1, by omega⟩, .inr (.inr (.inr r))), by fin_cases b <;> rfl⟩) hdyAbq2
    rw [hd_cmpT_911 R D H yAbq2 b r] at h
    have hz : ent T xAbq ⟨(⟨9 + b.1, by omega⟩, .inr (.inr (.inr r))), by fin_cases b <;> rfl⟩ = z1 b (abqR0ToR0 r) := by
      fin_cases b <;> rfl
    exact h.trans hz
  let c1 : Fin 2 → (vAlg R).A := fun
    | 0 => ent T yAbq2 ⟨(3, .inr (.inl ())), rfl⟩ | 1 => ent T yAbq2 ⟨(4, .inr (.inl ())), rfl⟩
  let c0 : Fin 3 → (vAlg R).A := fun
    | 0 => ent T yAbq2 ⟨(0, .inl ()), rfl⟩ | 1 => ent T yAbq2 ⟨(1, .inl ()), rfl⟩
    | 2 => ent T yAbq2 ⟨(2, .inl ()), rfl⟩
  have hsp : ∀ q, VSpec R (cmpAbqBase q.1.2) 4 (-1 - T.deg q) (ent T yAbq2 q) := fun q ↦
    ⟨f_ent T yAbq2 q, hyAbq2R q, (mem_grading_iff T).mp hyAbq2_mem q⟩
  have flip : ∀ {M : Type} [AddCommGroup M] {a b c : M}, -a + b = c → a = b - c := by
    intro M _ a b c h; rw [← h]; abel
  refine ⟨yb1, yb0, hz0_s, hz0_d, hyb1_2, hyb0_3, hyb1_s, hyb0_s, hyb0_d, hyb1_d, c1, c0,
    fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
  · fin_cases k
    · exact (hsp ⟨(3, .inr (.inl ())), rfl⟩).cast_deg (by change (-1 : ℤ) - (1 + 0) = -2; rfl)
    · exact (hsp ⟨(4, .inr (.inl ())), rfl⟩).cast_deg (by change (-1 : ℤ) - (1 + 0) = -2; rfl)
  · fin_cases k
    · exact (hsp ⟨(0, .inl ()), rfl⟩).cast_deg (by change (-1 : ℤ) - (2 + 0) = -3; rfl)
    · exact (hsp ⟨(1, .inl ()), rfl⟩).cast_deg (by change (-1 : ℤ) - (2 + 0) = -3; rfl)
    · exact (hsp ⟨(2, .inl ()), rfl⟩).cast_deg (by change (-1 : ℤ) - (2 + 0) = -3; rfl)
  · fin_cases k
    · have h := congrArg (fun z ↦ ent T z ⟨(3, .inr (.inl ())), rfl⟩) hdyAbq2
      rw [hd_cmpT_3 R D H yAbq2] at h; exact flip h
    · have h := congrArg (fun z ↦ ent T z ⟨(4, .inr (.inl ())), rfl⟩) hdyAbq2
      rw [hd_cmpT_4 R D H yAbq2] at h; exact flip h
  · fin_cases k
    · have h := congrArg (fun z ↦ ent T z ⟨(0, .inl ()), rfl⟩) hdyAbq2
      rw [hd_cmpT_0 R D H yAbq2] at h
      refine Eq.trans ?_ h
      exact (fun {M : Type} [AddCommGroup M] (a b c d : M) ↦
        (by abel : a + (c + (-b + d)) = a - b + c + d)) _ _ _ _
    · have h := congrArg (fun z ↦ ent T z ⟨(1, .inl ()), rfl⟩) hdyAbq2
      rw [hd_cmpT_1 R D H yAbq2] at h
      refine Eq.trans ?_ h
      exact (fun {M : Type} [AddCommGroup M] (a b c d e : M) ↦
        (by abel : a + (d + (-b + c - e)) = a - b + c + d - e)) _ _ _ _ _
    · have h := congrArg (fun z ↦ ent T z ⟨(2, .inl ()), rfl⟩) hdyAbq2
      rw [hd_cmpT_2 R D H yAbq2] at h
      refine Eq.trans ?_ h
      exact (fun {M : Type} [AddCommGroup M] (a b c d e : M) ↦
        (by abel : a + (c + (-b + d - e)) = a - b + c + d - e)) _ _ _ _ _

set_option maxHeartbeats 12800000 in
/-- Main existence theorem: given `N : PredNuRel3Data R D H` and `U : PredNuInfData R`, produces
a normalized comparison homotopy `γ : X ∘ ν̃ ≈ j^* ν` on `R̃(-1)` with `g1 2 = K(11)` and
`g0 3 = K(8)` strictly. -/
theorem exists_predGamma_norm :
    ∃ G : PredGammaData R D H N U, Nonempty (PredGammaNorm R D H N G) := by
  let z1 : Fin 3 → R0Idx → (vAlg R).A := fun k r ↦ if k = 2 then 0 else cmpF1 R D H N k r - cmpG1 R k r
  let z0 : Fin 4 → PredRm1Idx → (vAlg R).A := fun k p ↦
    if k = 3 then 0
    else (cmpF0 R D H N k p - cmpG0 R D k p) +
      (if k = 2 then (match p with | .r0y r => cmpK1 R D H N U r | _ => 0) else 0)
  obtain ⟨yb1, yb0, hz0_s, hz0_d, hyb1_2, hyb0_3, hyb1_s, hyb0_s, hyb0_d, hyb1_d, c1, c0,
    hc1_s, hc0_s, hc1_d, hc0_d⟩ :=
    exists_predGamma_step12 R D H N U
  -- Step 3: Solve the `c`-subcomplex (`E(3)(-1)`) via `solve_c_subcomplex`!
  let Z : Fin 3 → Fin 3 → (vAlg R).A := fun b k ↦
    z1 b ⟨.r0c k, rfl⟩ - ∑ s : AbqR0, p1PredDelta R D (.r0c k) s.1.1 * yb1 b s
  let ZX : Fin 4 → Fin 3 → (vAlg R).A := fun a k ↦
    z0 a (.r0x ⟨.r0c k, rfl⟩) + ∑ q : Rm1AbqIdx, predRm1Delta R D (.r0x ⟨.r0c k, rfl⟩) (rm1AbqToRm1 q) * yb0 a q
  let ZY : Fin 4 → Fin 3 → (vAlg R).A := fun a k ↦
    z0 a (.r0y ⟨.r0c k, rfl⟩) + ∑ q : Rm1AbqIdx, predRm1Delta R D (.r0y ⟨.r0c k, rfl⟩) (rm1AbqToRm1 q) * yb0 a q
  let ZR : Fin 4 → Fin 4 → (vAlg R).A := fun a l ↦
    z0 a (.r0r ⟨.r1c l, rfl⟩) + ∑ q : Rm1AbqIdx, predRm1Delta R D (.r0r ⟨.r1c l, rfl⟩) (rm1AbqToRm1 q) * yb0 a q
  have hrm1_mc_sum : ∀ (p : PredRm1Idx), p.deg = 0 → ∀ (f : Rm1AbqIdx → (vAlg R).A)
      (_ : ∀ q, VSpec R (rm1AbqToRm1 q).base 4 (-2 - (rm1AbqToRm1 q).deg) (f q)),
      (vAlg R).d (∑ q : Rm1AbqIdx, predRm1Delta R D p (rm1AbqToRm1 q) * f q) =
        -(∑ s : Rm1AbqIdx, predRm1Delta R D p (rm1AbqToRm1 s) *
          ((∑ q : Rm1AbqIdx, (rm1AbqData R D).δ s q * f q) + ((rm1AbqToRm1 s).deg.negOnePow : ℤ) • (vAlg R).d (f s))) -
        ∑ s : { s : PredRm1Idx // isCRm1 s = true }, predRm1Delta R D p s.1 *
          ∑ q : Rm1AbqIdx, predRm1Delta R D s.1 (rm1AbqToRm1 q) * f q :=
    fun p hp f _ ↦ hrm1_mc_sum_aux R D p hp f
  have hdZX : ∀ a k, (vAlg R).d (ZX a k) =
      (match a.1 with | 1 => Z 0 k | 2 => Z 1 k | 3 => Z 2 k | _ => 0) - ZR a k.succ := fun a k ↦ by
    dsimp only [ZX, ZR]; rw [vd_add, hrm1_mc_sum (.r0x ⟨.r0c k, rfl⟩) rfl (yb0 a) (hyb0_s a)]
    simp_rw [hyb0_d a]
    have h1 := hz0_d a (.r0x ⟨.r0c k, rfl⟩); simp only [PredRm1Idx.deg, PredIdx.deg, np_0_g, one_zsmul] at h1
    have hdx : (vAlg R).d (z0 a (.r0x ⟨.r0c k, rfl⟩)) = cmpKron R z1 a (.r0x ⟨.r0c k, rfl⟩) -
        ∑ s : PredRm1Idx, predRm1Delta R D (.r0x ⟨.r0c k, rfl⟩) s * z0 a s := eq_sub_of_add_eq' h1
    have hsp : ∀ g : PredRm1Idx → (vAlg R).A,
        ∑ s : PredRm1Idx, predRm1Delta R D (.r0x ⟨.r0c k, rfl⟩) s * g s =
          eV R 4 * g (.r0r ⟨.r1c k.succ, rfl⟩) +
            ∑ s : Rm1AbqIdx, predRm1Delta R D (.r0x ⟨.r0c k, rfl⟩) (rm1AbqToRm1 s) * g (rm1AbqToRm1 s) := fun g ↦ by
      rw [sum_predRm1Idx, Fintype.sum_sum_type, Fintype.sum_sum_type]
      have hx : ∑ r : R0Idx, predRm1Delta R D (.r0x ⟨.r0c k, rfl⟩) (.r0x r) * g (.r0x r) =
          ∑ r : AbqR0, predRm1Delta R D (.r0x ⟨.r0c k, rfl⟩) (.r0x (abqR0ToR0 r)) * g (.r0x (abqR0ToR0 r)) :=
        sum_r0_abq_eq R _ fun m ↦ by change p1PredDelta R D (.r0c k) (.r0c m) * _ = 0; rw [show p1PredDelta R D (.r0c k) (.r0c m) = 0 from rfl, zero_mul]
      have hr : ∑ j : R1Idx, predRm1Delta R D (.r0x ⟨.r0c k, rfl⟩) (.r0r j) * g (.r0r j) =
          eV R 4 * g (.r0r ⟨.r1c k.succ, rfl⟩) +
            ∑ j : AbqR1, predRm1Delta R D (.r0x ⟨.r0c k, rfl⟩) (.r0r (abqR1ToR1 j)) * g (.r0r (abqR1ToR1 j)) := by
        rw [Finset.sum_eq_single ⟨.r1c k.succ, rfl⟩ (fun j _ hj ↦ by
              change pVal R (predYR R D) (.r0c k) j.1 * _ = 0; rw [pVal_predYR_r0c_eq, if_neg hj, zero_mul]) (by simp),
            show ∑ j : AbqR1, predRm1Delta R D (.r0x ⟨.r0c k, rfl⟩) (.r0r (abqR1ToR1 j)) * g (.r0r (abqR1ToR1 j)) = 0 from
              Finset.sum_eq_zero fun j _ ↦ by
                change pVal R (predYR R D) (.r0c k) (abqR1ToR1 j).1 * _ = 0
                rw [pVal_predYR_r0c_eq, if_neg (fun h ↦ j.1.2 (by rw [show j.1.1 = .r1c k.succ from congrArg Subtype.val h])), zero_mul],
            add_zero]; change pVal R (predYR R D) (.r0c k) (⟨.r1c k.succ, rfl⟩ : R1Idx).1 * _ = _; rw [pVal_predYR_r0c_eq, if_pos rfl]
      simp only [predRm1Delta, zero_mul, Finset.sum_const_zero, add_zero, zero_add] at hx hr ⊢
      rw [hx, hr]; abel
    have hcs : ∀ g : { s : PredRm1Idx // isCRm1 s = true } → (vAlg R).A,
        ∑ s, predRm1Delta R D (.r0x ⟨.r0c k, rfl⟩) s.1 * g s = eV R 4 * g ⟨.r0r ⟨.r1c k.succ, rfl⟩, rfl⟩ := fun g ↦ by
      rw [Finset.sum_eq_single ⟨.r0r ⟨.r1c k.succ, rfl⟩, rfl⟩ (fun ⟨s, hs⟩ _ hne ↦ by
            cases s with
            | r0x i => rcases i with ⟨i, hi⟩; cases i with | r0c m => exact (by change p1PredDelta R D (.r0c k) (.r0c m) * _ = 0; rw [show p1PredDelta R D (.r0c k) (.r0c m) = 0 from rfl, zero_mul]) | r1c _ => simp [PredIdx.vert] at hi | _ => simp [isCRm1, isCIdx] at hs
            | r0y _ => exact zero_mul _
            | r0r j => rcases j with ⟨j, hj⟩; cases j with
              | r1c m => change pVal R (predYR R D) (.r0c k) (.r1c m) * _ = 0; rw [pVal_predYR_r0c]; split_ifs with hm <;> first | exact absurd (Subtype.ext (by subst hm; rfl)) hne | exact zero_mul _
              | r0c _ => simp [PredIdx.vert] at hj
              | _ => simp [isCRm1, isCIdx] at hs) (by simp)]
      change pVal R (predYR R D) (.r0c k) (.r1c k.succ) * _ = _; rw [pVal_predYR_r0c, if_pos rfl]
    rw [hdx, hsp (z0 a), hcs, show eV R 4 * z0 a (.r0r ⟨.r1c k.succ, rfl⟩) = z0 a (.r0r ⟨.r1c k.succ, rfl⟩) from (hz0_s a _).left,
      show eV R 4 * ∑ q : Rm1AbqIdx, predRm1Delta R D (.r0r ⟨.r1c k.succ, rfl⟩) (rm1AbqToRm1 q) * yb0 a q =
          ∑ q : Rm1AbqIdx, predRm1Delta R D (.r0r ⟨.r1c k.succ, rfl⟩) (rm1AbqToRm1 q) * yb0 a q from by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by rw [← mul_assoc]; exact congrArg (· * _) ((predRm1Data R D).δ_left (.r0r ⟨.r1c k.succ, rfl⟩) _)]
    have hspRm1 : ∀ c : Rm1AbqIdx → (vAlg R).A, ∑ x : Rm1AbqIdx, c x =
        (∑ r : AbqR0, c (.inl r)) + (∑ r : AbqR0, c (.inr (.inl r))) + ∑ j : AbqR1, c (.inr (.inr j)) := fun c ↦ by
      change ∑ x : AbqR0 ⊕ AbqR0 ⊕ AbqR1, c x = _; simp only [Fintype.sum_sum_type, add_assoc]
    simp only [mul_add, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    refine eq_of_sub_eq_zero ?_
    try rw [show ∀ A B S M W R' : (vAlg R).A, A - (B + S) + (-(-S + M) - W) - (R' - (B + W)) = (A - M) - R' from fun _ _ _ _ _ _ ↦ by abel]
    try rw [show ∀ A B S M W R' : (vAlg R).A, A - (-B + S) + (-(-S + M) - -W) - (R' + (B + W)) = (A - M) - R' from fun _ _ _ _ _ _ ↦ by abel]
    rw [hspRm1]
    fin_cases a <;>
      simp only [Z, cmpKron, predRm1Delta, rm1AbqToRm1, abqR0ToR0, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 4).1 = 3 from rfl, mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero, zero_sub,
        Finset.sum_const_zero, mul_neg, Finset.sum_neg_distrib] <;> abel
  have hdZY : ∀ a k, (vAlg R).d (ZY a k) =
      (match a.1 with | 0 => Z 0 k | 1 => -Z 1 k | 2 => -Z 2 k | _ => 0) + ZR a k.castSucc := fun a k ↦ by
    dsimp only [ZY, ZR]; rw [vd_add, hrm1_mc_sum (.r0y ⟨.r0c k, rfl⟩) rfl (yb0 a) (hyb0_s a)]
    simp_rw [hyb0_d a]
    have h1 := hz0_d a (.r0y ⟨.r0c k, rfl⟩); simp only [PredRm1Idx.deg, PredIdx.deg, np_0_g, one_zsmul] at h1
    have hdy : (vAlg R).d (z0 a (.r0y ⟨.r0c k, rfl⟩)) = cmpKron R z1 a (.r0y ⟨.r0c k, rfl⟩) -
        ∑ s : PredRm1Idx, predRm1Delta R D (.r0y ⟨.r0c k, rfl⟩) s * z0 a s := eq_sub_of_add_eq' h1
    have hsp : ∀ g : PredRm1Idx → (vAlg R).A,
        ∑ s : PredRm1Idx, predRm1Delta R D (.r0y ⟨.r0c k, rfl⟩) s * g s =
          (-eV R 4) * g (.r0r ⟨.r1c k.castSucc, rfl⟩) +
            ∑ s : Rm1AbqIdx, predRm1Delta R D (.r0y ⟨.r0c k, rfl⟩) (rm1AbqToRm1 s) * g (rm1AbqToRm1 s) := fun g ↦ by
      rw [sum_predRm1Idx, Fintype.sum_sum_type, Fintype.sum_sum_type]
      have hy : ∑ r : R0Idx, predRm1Delta R D (.r0y ⟨.r0c k, rfl⟩) (.r0y r) * g (.r0y r) =
          ∑ r : AbqR0, predRm1Delta R D (.r0y ⟨.r0c k, rfl⟩) (.r0y (abqR0ToR0 r)) * g (.r0y (abqR0ToR0 r)) :=
        sum_r0_abq_eq R _ fun m ↦ by change p1PredDelta R D (.r0c k) (.r0c m) * _ = 0; rw [show p1PredDelta R D (.r0c k) (.r0c m) = 0 from rfl, zero_mul]
      have hr : ∑ j : R1Idx, predRm1Delta R D (.r0y ⟨.r0c k, rfl⟩) (.r0r j) * g (.r0r j) =
          (-eV R 4) * g (.r0r ⟨.r1c k.castSucc, rfl⟩) +
            ∑ j : AbqR1, predRm1Delta R D (.r0y ⟨.r0c k, rfl⟩) (.r0r (abqR1ToR1 j)) * g (.r0r (abqR1ToR1 j)) := by
        rw [Finset.sum_eq_single ⟨.r1c k.castSucc, rfl⟩ (fun j _ hj ↦ by
              change (-pVal R (predXR R D) (.r0c k) j.1) * _ = 0; rw [pVal_predXR_r0c_eq, if_neg hj, neg_zero, zero_mul]) (by simp),
            show ∑ j : AbqR1, predRm1Delta R D (.r0y ⟨.r0c k, rfl⟩) (.r0r (abqR1ToR1 j)) * g (.r0r (abqR1ToR1 j)) = 0 from
              Finset.sum_eq_zero fun j _ ↦ by
                change (-pVal R (predXR R D) (.r0c k) (abqR1ToR1 j).1) * _ = 0
                rw [pVal_predXR_r0c_eq, if_neg (fun h ↦ j.1.2 (by rw [show j.1.1 = .r1c k.castSucc from congrArg Subtype.val h])), neg_zero, zero_mul],
            add_zero]; change (-pVal R (predXR R D) (.r0c k) (⟨.r1c k.castSucc, rfl⟩ : R1Idx).1) * _ = _; rw [pVal_predXR_r0c_eq, if_pos rfl]
      simp only [predRm1Delta, zero_mul, Finset.sum_const_zero, add_zero, zero_add] at hy hr ⊢
      rw [hy, hr]; abel
    have hcs : ∀ g : { s : PredRm1Idx // isCRm1 s = true } → (vAlg R).A,
        ∑ s, predRm1Delta R D (.r0y ⟨.r0c k, rfl⟩) s.1 * g s = (-eV R 4) * g ⟨.r0r ⟨.r1c k.castSucc, rfl⟩, rfl⟩ := fun g ↦ by
      rw [Finset.sum_eq_single ⟨.r0r ⟨.r1c k.castSucc, rfl⟩, rfl⟩ (fun ⟨s, hs⟩ _ hne ↦ by
            cases s with
            | r0x _ => exact zero_mul _
            | r0y i => rcases i with ⟨i, hi⟩; cases i with | r0c m => exact (by change p1PredDelta R D (.r0c k) (.r0c m) * _ = 0; rw [show p1PredDelta R D (.r0c k) (.r0c m) = 0 from rfl, zero_mul]) | r1c _ => simp [PredIdx.vert] at hi | _ => simp [isCRm1, isCIdx] at hs
            | r0r j => rcases j with ⟨j, hj⟩; cases j with
              | r1c m => change (-pVal R (predXR R D) (.r0c k) (.r1c m)) * _ = 0; rw [pVal_predXR_r0c]; split_ifs with hm <;> first | exact absurd (Subtype.ext (by subst hm; rfl)) hne | (rw [neg_zero, zero_mul])
              | r0c _ => simp [PredIdx.vert] at hj
              | _ => simp [isCRm1, isCIdx] at hs) (by simp)]
      change (-pVal R (predXR R D) (.r0c k) (.r1c k.castSucc)) * _ = _; rw [pVal_predXR_r0c, if_pos rfl]
    rw [hdy, hsp (z0 a), hcs, neg_mul, neg_mul, show eV R 4 * z0 a (.r0r ⟨.r1c k.castSucc, rfl⟩) = z0 a (.r0r ⟨.r1c k.castSucc, rfl⟩) from (hz0_s a _).left,
      show eV R 4 * ∑ q : Rm1AbqIdx, predRm1Delta R D (.r0r ⟨.r1c k.castSucc, rfl⟩) (rm1AbqToRm1 q) * yb0 a q =
          ∑ q : Rm1AbqIdx, predRm1Delta R D (.r0r ⟨.r1c k.castSucc, rfl⟩) (rm1AbqToRm1 q) * yb0 a q from by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by rw [← mul_assoc]; exact congrArg (· * _) ((predRm1Data R D).δ_left (.r0r ⟨.r1c k.castSucc, rfl⟩) _)]
    have hspRm1 : ∀ c : Rm1AbqIdx → (vAlg R).A, ∑ x : Rm1AbqIdx, c x =
        (∑ r : AbqR0, c (.inl r)) + (∑ r : AbqR0, c (.inr (.inl r))) + ∑ j : AbqR1, c (.inr (.inr j)) := fun c ↦ by
      change ∑ x : AbqR0 ⊕ AbqR0 ⊕ AbqR1, c x = _; simp only [Fintype.sum_sum_type, add_assoc]
    simp only [mul_add, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    refine eq_of_sub_eq_zero ?_
    try rw [show ∀ A B S M W R' : (vAlg R).A, A - (B + S) + (-(-S + M) - W) - (R' - (B + W)) = (A - M) - R' from fun _ _ _ _ _ _ ↦ by abel]
    try rw [show ∀ A B S M W R' : (vAlg R).A, A - (-B + S) + (-(-S + M) - -W) - (R' + (B + W)) = (A - M) - R' from fun _ _ _ _ _ _ ↦ by abel]
    rw [hspRm1]
    fin_cases a <;>
      simp only [Z, cmpKron, predRm1Delta, rm1AbqToRm1, abqR0ToR0, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 4).1 = 3 from rfl, mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero, zero_sub,
        Finset.sum_const_zero, mul_neg, Finset.sum_neg_distrib] <;> abel
  have hZX_s : ∀ a k, VSpec R 4 4 (-1) (ZX a k) := fun a k ↦
    VSpec.add
      ((hz0_s a (.r0x ⟨.r0c k, rfl⟩)).cast_deg (by change (-1 : ℤ) - 0 = -1; rfl))
      (vspec_sum_g R fun q : Rm1AbqIdx ↦
        (VSpec.mul
          (⟨(predRm1Data R D).δ_left (.r0x ⟨.r0c k, rfl⟩) (rm1AbqToRm1 q),
            (predRm1Data R D).δ_right (.r0x ⟨.r0c k, rfl⟩) (rm1AbqToRm1 q),
            (predRm1Data R D).δ_mem (.r0x ⟨.r0c k, rfl⟩) (rm1AbqToRm1 q)⟩ :
              VSpec R 4 (rm1AbqToRm1 q).base ((rm1AbqToRm1 q).deg - 0 + 1) _)
          (hyb0_s a q)).cast_deg (by ring))
  have hZY_s : ∀ a k, VSpec R 4 4 (-1) (ZY a k) := fun a k ↦
    VSpec.add
      ((hz0_s a (.r0y ⟨.r0c k, rfl⟩)).cast_deg (by change (-1 : ℤ) - 0 = -1; rfl))
      (vspec_sum_g R fun q : Rm1AbqIdx ↦
        (VSpec.mul
          (⟨(predRm1Data R D).δ_left (.r0y ⟨.r0c k, rfl⟩) (rm1AbqToRm1 q),
            (predRm1Data R D).δ_right (.r0y ⟨.r0c k, rfl⟩) (rm1AbqToRm1 q),
            (predRm1Data R D).δ_mem (.r0y ⟨.r0c k, rfl⟩) (rm1AbqToRm1 q)⟩ :
              VSpec R 4 (rm1AbqToRm1 q).base ((rm1AbqToRm1 q).deg - 0 + 1) _)
          (hyb0_s a q)).cast_deg (by ring))
  obtain ⟨v, w, hv_s, hw_s, hv2, hw3, hdv, hdw, hwx, hwy⟩ := solve_c_subcomplex R Z ZX ZY ZR hZX_s hZY_s
    (fun k ↦ by simp [Z, z1, hyb1_2]) (fun k ↦ by simp [ZX, z0, hyb0_3])
    (fun k ↦ by simp [ZY, z0, hyb0_3]) (fun l ↦ by simp [ZR, z0, hyb0_3]) hdZX hdZY
  -- Step 4: Assemble `g1` and `g0` = `K + yb + yc`!
  let g1 : Fin 3 → R0Idx → (vAlg R).A := fun b r ↦
    (if b = 2 then cmpK1 R D H N U r else 0) +
      if hr : isCIdx r.1 = true then match r.1, hr with | .r0c k, _ => v b k | _, _ => 0
      else yb1 b ⟨⟨r.1, hr⟩, r.2⟩
  let g0 : Fin 4 → PredRm1Idx → (vAlg R).A := fun a p ↦
    (if a = 3 then cmpK0 R D U p else 0) +
      if hp : isCRm1 p = true then match p, hp with
        | .r0r ⟨.r1c l, _⟩, _ => w a l | _, _ => 0
      else yb0 a (match p, hp with
        | .r0x ⟨i, hi⟩, h => .inl ⟨⟨i, h⟩, hi⟩
        | .r0y ⟨i, hi⟩, h => .inr (.inl ⟨⟨i, h⟩, hi⟩)
        | .r0r ⟨j, hj⟩, h => .inr (.inr ⟨⟨j, h⟩, hj⟩))
  have hg1 : ∀ b (r : AbqR0), g1 b (abqR0ToR0 r) =
      (if b = 2 then cmpK1 R D H N U (abqR0ToR0 r) else 0) + yb1 b r := fun b r ↦ by
    simp only [g1, abqR0ToR0, dif_neg r.1.2]
  have hg0 : ∀ a (p : Rm1AbqIdx), g0 a (rm1AbqToRm1 p) =
      (if a = 3 then cmpK0 R D U (rm1AbqToRm1 p) else 0) + yb0 a p := fun a p ↦ by
    rcases p with r | r | j
    · simp only [g0, rm1AbqToRm1, dif_neg (show ¬ isCRm1 (.r0x ⟨r.1.1, r.2⟩) = true from r.1.2)]
    · simp only [g0, rm1AbqToRm1, dif_neg (show ¬ isCRm1 (.r0y ⟨r.1.1, r.2⟩) = true from r.1.2)]
    · simp only [g0, rm1AbqToRm1, dif_neg (show ¬ isCRm1 (.r0r ⟨j.1.1, j.2⟩) = true from j.1.2)]
  have hp1x : ∀ f : R0Idx → (vAlg R).A, ∑ r : R0Idx, pVal R (predH1 R D H) .p1x r.1 * f r =
      ∑ r : AbqR0, pVal R (predH1 R D H) .p1x r.1.1 * f (abqR0ToR0 r) := fun f ↦
    sum_r0_abq_eq R _ fun k ↦ by
      fin_cases k <;> (rw [pVal_predH1_eq R .p1x (by simp)]; exact zero_mul _)
  refine ⟨⟨g1, g0, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨⟨c1, c0, hc1_s, hc0_s, fun k ↦ ?_, fun k ↦ ?_⟩⟩⟩
  · intro b ⟨r, hr⟩; refine VSpec.add (by split_ifs <;> first | exact cmpK1_spec R D H N U _ | exact VSpec.zero) ?_
    split_ifs with hc
    · cases r with | r0c k => exact (hv_s b k).cast_deg (by change (-1 : ℤ) = -1 - 0; rfl) | r1c _ => simp [PredIdx.vert] at hr | _ => simp [isCIdx] at hc
    · exact hyb1_s b ⟨⟨r, hc⟩, hr⟩
  · intro a p; refine VSpec.add (by split_ifs <;> first | exact cmpK0_spec R D U _ | exact VSpec.zero) ?_
    split_ifs with hc
    · cases p with
      | r0r j => rcases j with ⟨j, hj⟩; cases j with | r1c l => exact (hw_s a l).cast_deg (by change (-1 : ℤ) = -2 - (0 - 1); rfl) | _ => exact VSpec.zero
      | _ => exact VSpec.zero
    · cases p with
      | r0x i => rcases i with ⟨i, hi⟩; exact hyb0_s a (.inl ⟨⟨i, hc⟩, hi⟩)
      | r0y i => rcases i with ⟨i, hi⟩; exact hyb0_s a (.inr (.inl ⟨⟨i, hc⟩, hi⟩))
      | r0r j => rcases j with ⟨j, hj⟩; exact hyb0_s a (.inr (.inr ⟨⟨j, hc⟩, hj⟩))
  · intro b r
    fin_cases b <;> dsimp only <;>
      simp only [Fin.mk_zero, Fin.mk_one, show (⟨2, by omega⟩ : Fin 3) = 2 from rfl]
    · by_cases hr : isCIdx r.1 = true
      · rcases r with ⟨r, hrv⟩; cases r with
        | r0c k =>
          have hsum : ∑ s : R0Idx, p1PredDelta R D (.r0c k) s.1 * g1 0 s =
              ∑ s : AbqR0, p1PredDelta R D (.r0c k) s.1.1 * yb1 0 s :=
            (sum_r0_abq_eq R _ fun m ↦ by rw [show p1PredDelta R D (.r0c k) (.r0c m) = 0 from rfl, zero_mul]).trans
              (Finset.sum_congr rfl fun s _ ↦ by simp [g1, abqR0ToR0, s.1.2])
          rw [hsum]; simp only [g1, isCIdx, Fin.reduceEq, ↓reduceIte, ↓reduceDIte, zero_add, PredIdx.deg, np_0_g, one_zsmul, hdv 0 k, Z, z1]; abel
        | r1c _ => simp [PredIdx.vert] at hrv
        | _ => simp [isCIdx] at hr
      · have hsum : ∑ s : R0Idx, p1PredDelta R D r.1 s.1 * g1 0 s =
            ∑ s : AbqR0, p1PredDelta R D r.1 s.1.1 * yb1 0 s :=
          (sum_r0_abq_eq R _ fun m ↦ by rw [show p1PredDelta R D r.1 (.r0c m) = 0 from isCIdx_hp R D r.1 (.r0c m) rfl hr, zero_mul]).trans
            (Finset.sum_congr rfl fun s _ ↦ by simp [g1, abqR0ToR0, s.1.2])
        rw [hsum]; simp only [g1, hr, Bool.false_eq_true, Fin.reduceEq, ↓reduceIte, ↓reduceDIte, zero_add, hyb1_d 0 ⟨⟨r.1, hr⟩, r.2⟩, z1, cmpZ1]
    · by_cases hr : isCIdx r.1 = true
      · rcases r with ⟨r, hrv⟩; cases r with
        | r0c k =>
          have hsum : ∑ s : R0Idx, p1PredDelta R D (.r0c k) s.1 * g1 1 s =
              ∑ s : AbqR0, p1PredDelta R D (.r0c k) s.1.1 * yb1 1 s :=
            (sum_r0_abq_eq R _ fun m ↦ by rw [show p1PredDelta R D (.r0c k) (.r0c m) = 0 from rfl, zero_mul]).trans
              (Finset.sum_congr rfl fun s _ ↦ by simp [g1, abqR0ToR0, s.1.2])
          rw [hsum]; simp only [g1, isCIdx, Fin.reduceEq, ↓reduceIte, ↓reduceDIte, zero_add, PredIdx.deg, np_0_g, one_zsmul, hdv 1 k, Z, z1]; abel
        | r1c _ => simp [PredIdx.vert] at hrv
        | _ => simp [isCIdx] at hr
      · have hsum : ∑ s : R0Idx, p1PredDelta R D r.1 s.1 * g1 1 s =
            ∑ s : AbqR0, p1PredDelta R D r.1 s.1.1 * yb1 1 s :=
          (sum_r0_abq_eq R _ fun m ↦ by rw [show p1PredDelta R D r.1 (.r0c m) = 0 from isCIdx_hp R D r.1 (.r0c m) rfl hr, zero_mul]).trans
            (Finset.sum_congr rfl fun s _ ↦ by simp [g1, abqR0ToR0, s.1.2])
        rw [hsum]; simp only [g1, hr, Bool.false_eq_true, Fin.reduceEq, ↓reduceIte, ↓reduceDIte, zero_add, hyb1_d 1 ⟨⟨r.1, hr⟩, r.2⟩, z1, cmpZ1]
    · have hg2 : ∀ s, g1 2 s = cmpK1 R D H N U s := fun s ↦ by
        simp only [g1, ↓reduceIte]; split_ifs with hc
        · rcases s with ⟨s, hs⟩; cases s with | r0c k => simp [hv2] | r1c _ => simp [PredIdx.vert] at hs | _ => simp [isCIdx] at hc
        · simp [hyb1_2]
      simp_rw [hg2]; exact cmpK1_d R D H N U r
  · intro a p
    have hg1_2 : ∀ r, g1 2 r = cmpK1 R D H N U r := fun r ↦ by
      simp only [g1, ↓reduceIte]; split_ifs with hc
      · rcases r with ⟨r, hr⟩; cases r with | r0c k => simp [hv2] | r1c _ => simp [PredIdx.vert] at hr | _ => simp [isCIdx] at hc
      · simp [hyb1_2]
    have hg0_3 : ∀ q, g0 3 q = cmpK0 R D U q := fun q ↦ by
      simp only [g0, ↓reduceIte]; split_ifs with hc
      · cases q with | r0r j => (rcases j with ⟨j, _⟩; cases j with | r1c l => simp [hw3] | _ => simp) | _ => simp
      · cases q <;> simp [hyb0_3]
    by_cases ha3 : a = 3
    · subst ha3; simp_rw [hg0_3, cmpK0_d R D H N U]
      cases p <;> simp [cmpKron, hg1_2]
    have ha3' : a.1 ≠ 3 := fun h ↦ ha3 (Fin.ext h)
    by_cases hp : isCRm1 p = true
    · cases p with
      | r0x i => rcases i with ⟨i, hi⟩; cases i with
        | r0c k =>
          have hsum : ∑ q : PredRm1Idx, predRm1Delta R D (.r0x ⟨.r0c k, rfl⟩) q * g0 a q =
              w a k.succ + ∑ q : Rm1AbqIdx, predRm1Delta R D (.r0x ⟨.r0c k, rfl⟩) (rm1AbqToRm1 q) * yb0 a q := by
            rw [sum_predRm1Idx, Fintype.sum_sum_type, Fintype.sum_sum_type]
            simp only [predRm1Delta, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
            have h1 : ∑ r : R0Idx, p1PredDelta R D (.r0c k) r.1 * g0 a (.r0x r) =
                ∑ r : AbqR0, p1PredDelta R D (.r0c k) r.1.1 * yb0 a (.inl r) :=
              (sum_r0_abq_eq R _ fun m ↦ by rw [show p1PredDelta R D (.r0c k) (.r0c m) = 0 from rfl, zero_mul]).trans
                (Finset.sum_congr rfl fun r _ ↦ by simp [g0, ha3, isCRm1, abqR0ToR0, r.1.2])
            have h2 : ∑ j : R1Idx, pVal R (predYR R D) (.r0c k) j.1 * g0 a (.r0r j) = w a k.succ := by
              rw [Finset.sum_eq_single ⟨.r1c k.succ, rfl⟩ (fun j _ hj ↦ by rw [pVal_predYR_r0c_eq, if_neg hj, zero_mul]) (by simp),
                pVal_predYR_r0c, if_pos rfl]; simp [g0, ha3, isCRm1, isCIdx, (hw_s a k.succ).left]
            have h3 : ∑ j : AbqR1, pVal R (predYR R D) (.r0c k) j.1.1 * yb0 a (.inr (.inr j)) = 0 :=
              Finset.sum_eq_zero fun j _ ↦ by
                rw [show j.1.1 = (abqR1ToR1 j).1 from rfl, pVal_predYR_r0c_eq,
                  if_neg (fun h ↦ j.1.2 (by rw [show j.1.1 = .r1c k.succ from congrArg Subtype.val h])), zero_mul]
            rw [h1, h2, h3, add_zero, add_comm]
          rw [hsum]; have h := hwx a k
          simp only [g0, ha3, isCRm1, isCIdx, ↓reduceIte, ↓reduceDIte, zero_add, add_zero, vd_zero, smul_zero, ZX] at h ⊢
          fin_cases a <;> dsimp only at h ⊢ <;>
            simp only [cmpKron, z0, g1, isCIdx, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk,
              Fin.reduceEq, ↓reduceIte, ↓reduceDIte, zero_add, add_zero, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two] at h ⊢
          · exact (fun {G : Type} [AddCommGroup G] {w f s : G} (h' : -w = f + s) ↦ (eq_of_sub_eq_zero (by rw [show w + s - -f = (f + s) - -w by abel, h', sub_self]) : w + s = -f)) h
          · exact (fun {G : Type} [AddCommGroup G] {w v f s : G} (h' : -w + v = f + s) ↦ (eq_of_sub_eq_zero (by rw [show w + s - (-f + v) = (f + s) - (-w + v) by abel, h', sub_self]) : w + s = -f + v)) h
          · exact (fun {G : Type} [AddCommGroup G] {w v f s : G} (h' : -w + v = f + s) ↦ (eq_of_sub_eq_zero (by rw [show w + s - (-f + v) = (f + s) - (-w + v) by abel, h', sub_self]) : w + s = -f + v)) h
          · exact absurd rfl ha3
        | r1c _ => simp [PredIdx.vert] at hi
        | _ => simp [isCRm1, isCIdx] at hp
      | r0y i => rcases i with ⟨i, hi⟩; cases i with
        | r0c k =>
          have hsum : ∑ q : PredRm1Idx, predRm1Delta R D (.r0y ⟨.r0c k, rfl⟩) q * g0 a q =
              -w a k.castSucc + ∑ q : Rm1AbqIdx, predRm1Delta R D (.r0y ⟨.r0c k, rfl⟩) (rm1AbqToRm1 q) * yb0 a q := by
            rw [sum_predRm1Idx, Fintype.sum_sum_type, Fintype.sum_sum_type]
            simp only [predRm1Delta, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
            have h1 : ∑ r : R0Idx, p1PredDelta R D (.r0c k) r.1 * g0 a (.r0y r) =
                ∑ r : AbqR0, p1PredDelta R D (.r0c k) r.1.1 * yb0 a (.inr (.inl r)) :=
              (sum_r0_abq_eq R _ fun m ↦ by rw [show p1PredDelta R D (.r0c k) (.r0c m) = 0 from rfl, zero_mul]).trans
                (Finset.sum_congr rfl fun r _ ↦ by simp [g0, ha3, isCRm1, abqR0ToR0, r.1.2])
            have h2 : ∑ j : R1Idx, (-pVal R (predXR R D) (.r0c k) j.1) * g0 a (.r0r j) = -w a k.castSucc := by
              rw [Finset.sum_eq_single ⟨.r1c k.castSucc, rfl⟩ (fun j _ hj ↦ by rw [pVal_predXR_r0c_eq, if_neg hj, neg_zero, zero_mul]) (by simp),
                pVal_predXR_r0c, if_pos rfl]; simp [g0, ha3, isCRm1, isCIdx, neg_mul, (hw_s a k.castSucc).left]
            have h3 : ∑ j : AbqR1, (-pVal R (predXR R D) (.r0c k) j.1.1) * yb0 a (.inr (.inr j)) = 0 :=
              Finset.sum_eq_zero fun j _ ↦ by
                rw [show j.1.1 = (abqR1ToR1 j).1 from rfl, pVal_predXR_r0c_eq,
                  if_neg (fun h ↦ j.1.2 (by rw [show j.1.1 = .r1c k.castSucc from congrArg Subtype.val h])), neg_zero, zero_mul]
            rw [h1, h2, h3, add_zero, add_comm]
          rw [hsum]; have h := hwy a k
          simp only [g0, ha3, isCRm1, isCIdx, ↓reduceIte, ↓reduceDIte, zero_add, add_zero, vd_zero, smul_zero, ZY] at h ⊢
          fin_cases a <;> dsimp only at h ⊢ <;>
            simp only [cmpKron, z0, g1, isCIdx, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk,
              Fin.reduceEq, ↓reduceIte, ↓reduceDIte, zero_add, add_zero, neg_zero, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, hv2] at h ⊢
          · exact (fun {G : Type} [AddCommGroup G] {w v f s : G} (h' : w + v = f + s) ↦ (eq_of_sub_eq_zero (by rw [show -w + s - (-f + v) = (f + s) - (w + v) by abel, h', sub_self]) : -w + s = -f + v)) h
          · exact (fun {G : Type} [AddCommGroup G] {w v f s : G} (h' : w + -v = f + s) ↦ (eq_of_sub_eq_zero (by rw [show -w + s - (-f + -v) = (f + s) - (w + -v) by abel, h', sub_self]) : -w + s = -f + -v)) h
          · exact (fun {G : Type} [AddCommGroup G] {w f s k : G} (h' : w = f + k + s) ↦ (eq_of_sub_eq_zero (by rw [show -w + s - (-f + -k) = (f + k + s) - w by abel, h', sub_self]) : -w + s = -f + -k)) h
          · exact absurd rfl ha3
        | r1c _ => simp [PredIdx.vert] at hi
        | _ => simp [isCRm1, isCIdx] at hp
      | r0r j => rcases j with ⟨j, hj⟩; cases j with
        | r1c l =>
          have hsum : ∑ q : PredRm1Idx, predRm1Delta R D (.r0r ⟨.r1c l, rfl⟩) q * g0 a q =
              ∑ q : Rm1AbqIdx, predRm1Delta R D (.r0r ⟨.r1c l, rfl⟩) (rm1AbqToRm1 q) * yb0 a q := by
            rw [sum_predRm1Idx, Fintype.sum_sum_type, Fintype.sum_sum_type]
            simp only [predRm1Delta, zero_mul, Finset.sum_const_zero, zero_add]
            exact (sum_r1_abq_eq R _ fun m ↦ by rw [show p1PredDelta R D (.r1c l) (.r1c m) = 0 from rfl, neg_zero, zero_mul]).trans
              (Finset.sum_congr rfl fun m _ ↦ by simp [g0, ha3, isCRm1, abqR1ToR1, m.1.2])
          rw [hsum]
          fin_cases a <;> dsimp only <;>
            simp only [g0, ha3, isCRm1, isCIdx, ↓reduceIte, ↓reduceDIte, zero_add, add_zero, PredRm1Idx.deg, PredIdx.deg,
              show ((0 - 1 : ℤ).negOnePow : ℤ) = -1 from rfl, neg_one_zsmul, hdw, ZR, z0, cmpKron,
              Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two] <;>
            first | exact absurd rfl ha3 | abel
        | r0c _ => simp [PredIdx.vert] at hj
        | _ => simp [isCRm1, isCIdx] at hp
    · let e : Rm1AbqIdx ≃ { q : PredRm1Idx // ¬ isCRm1 q = true } :=
        { toFun := fun q ↦ ⟨rm1AbqToRm1 q, by rcases q with i | i | i <;> exact i.1.2⟩
          invFun := fun
            | ⟨.r0x ⟨i, hi⟩, h⟩ => .inl ⟨⟨i, h⟩, hi⟩
            | ⟨.r0y ⟨i, hi⟩, h⟩ => .inr (.inl ⟨⟨i, h⟩, hi⟩)
            | ⟨.r0r ⟨j, hj⟩, h⟩ => .inr (.inr ⟨⟨j, h⟩, hj⟩)
          left_inv := fun | .inl ⟨⟨_, _⟩, _⟩ | .inr (.inl ⟨⟨_, _⟩, _⟩) | .inr (.inr ⟨⟨_, _⟩, _⟩) => rfl
          right_inv := fun | ⟨.r0x ⟨_, _⟩, _⟩ | ⟨.r0y ⟨_, _⟩, _⟩ | ⟨.r0r ⟨_, _⟩, _⟩ => rfl }
      let p' : Rm1AbqIdx := e.symm ⟨p, hp⟩
      have hp' : rm1AbqToRm1 p' = p := congrArg Subtype.val (e.apply_symm_apply ⟨p, hp⟩)
      have hsum : ∑ q : PredRm1Idx, predRm1Delta R D p q * g0 a q =
          ∑ q : Rm1AbqIdx, (rm1AbqData R D).δ p' q * yb0 a q := by
        rw [sum_subtype_of_zero (fun q : PredRm1Idx ↦ ¬ isCRm1 q = true) _ fun q hq ↦ by
          rw [isCRm1_hp R D p q (by simpa using hq) hp, zero_mul]]
        exact (Fintype.sum_equiv e _ _ fun q ↦ by
          change (rm1AbqData R D).δ p' q * yb0 a q = predRm1Delta R D p (rm1AbqToRm1 q) * g0 a (rm1AbqToRm1 q)
          rw [← hp']; rcases q with ⟨⟨_, hq⟩, _⟩ | ⟨⟨_, hq⟩, _⟩ | ⟨⟨_, hq⟩, _⟩ <;> simp [rm1AbqData, g0, ha3, isCRm1, hq]).symm
      rw [hsum, show g0 a p = yb0 a p' from by cases p <;> simp [g0, ha3, hp, p', e], ← hp', hyb0_d a p']
      rcases p' with r | r | j
      · fin_cases a <;> dsimp only <;>
          simp only [z0, cmpZ0, cmpKron, g1, rm1AbqToRm1, abqR0ToR0, r.1.2, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk,
            Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.reduceEq, ↓reduceIte, ↓reduceDIte,
            zero_add, add_zero, neg_zero, neg_add, neg_sub, sub_eq_add_neg, hyb1_2] <;>
          first | exact absurd rfl ha3 | abel
      · fin_cases a <;> dsimp only <;>
          simp only [z0, cmpZ0, cmpKron, g1, rm1AbqToRm1, abqR0ToR0, r.1.2, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk,
            Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.reduceEq, ↓reduceIte, ↓reduceDIte,
            zero_add, add_zero, neg_zero, neg_add, neg_sub, sub_eq_add_neg, hyb1_2] <;>
          first | exact absurd rfl ha3 | abel
      · fin_cases a <;> dsimp only <;>
          simp only [z0, cmpZ0, cmpKron, g1, rm1AbqToRm1, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk,
            Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.reduceEq, ↓reduceIte, ↓reduceDIte,
            zero_add, add_zero, neg_zero, neg_add, neg_sub, sub_eq_add_neg, hyb1_2] <;>
          first | exact absurd rfl ha3 | abel
  · intro r; simp only [g1, ↓reduceIte]; split_ifs with hc
    · rcases r with ⟨r, hr⟩; cases r with | r0c k => simp [hv2] | r1c _ => simp [PredIdx.vert] at hr | _ => simp [isCIdx] at hc
    · simp [hyb1_2]
  · intro p; simp only [g0, ↓reduceIte]; split_ifs with hc
    · cases p with | r0r j => (rcases j with ⟨j, _⟩; cases j with | r1c l => simp [hw3] | _ => simp) | _ => simp
    · cases p <;> simp [hyb0_3]
  · rw [hc1_d k, hp1x]
    refine congrArg (· - _) (Finset.sum_congr rfl fun r _ ↦ ?_)
    change _ = pVal R (predH1 R D H) .p1x r.1.1 * g1 k.castSucc (abqR0ToR0 r)
    rw [hg1]; fin_cases k <;> exact congrArg (_ * ·) (zero_add _).symm
  · have h := hc0_d k
    have hr : ∀ b, ∑ r : R0Idx, pVal R (predH1 R D H) .p1r r.1 * g1 b r =
        (if b = 2 then ∑ r : R0Idx, pVal R (predH1 R D H) .p1r r.1 * cmpK1 R D H N U r else 0) +
          ∑ r : AbqR0, pVal R (predH1 R D H) .p1r r.1.1 * yb1 b r := fun b ↦ by
      rw [sum_p1r_abq, sum_p1r_abq]; simp only [hg1, mul_add, Finset.sum_add_distrib]
      split_ifs <;> simp
    have he : ∀ a, ∑ p : PredRm1Idx, eH0 R D H p * g0 a p =
        (if a = 3 then ∑ p : PredRm1Idx, eH0 R D H p * cmpK0 R D U p else 0) +
          ∑ p : Rm1AbqIdx, eH0 R D H (rm1AbqToRm1 p) * yb0 a p := fun a ↦ by
      rw [sum_eH0_abq, sum_eH0_abq]; simp only [hg0, mul_add, Finset.sum_add_distrib]
      split_ifs <;> simp
    change _ + predGammaP0Row R D H g1 g0 c1 k = _
    fin_cases k
    · simp only [predGammaP0Row, hr, he] at h ⊢
      simpa using h
    · simp only [predGammaP0Row, hr, he] at h ⊢
      simpa using h
    · simp only [predGammaP0Row, hr, he] at h ⊢
      simp only [Fin.reduceFinMk, Fin.isValue, ↓reduceIte, Fin.reduceCastSucc, Fin.reduceEq,
        zero_add, mul_add] at h ⊢
      refine (fun {M : Type} [AddCommGroup M] {a b c d e f g z : M}
        (h' : a + (b + (-c + d - e)) = z + (-f + g)) ↦
        (by rw [← sub_eq_zero, ← sub_eq_zero.mpr h']; abel :
          a + (b + (-c + (f + d) - (g + e))) = z)) h

/-- Existence of a normalized comparison homotopy. -/
theorem exists_predGamma : Nonempty (PredGammaData R D H N U) :=
  let ⟨G, _⟩ := exists_predGamma_norm R D H N U; ⟨G⟩

end ExistsGamma

end IntegralARC.ProjectiveLine
