/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.PredNuRel6Data
public import IntegralARC.ProjectiveLine.PredNuJ

/-! # `ι`-comparison homotopies `iotaDiff00` and `iotaDiff01` (Proposition 3.9, Step 4)

Given `R6 : PredRel6Data R D I U`, constructs:
1. `cancelT_m1_dp1`, `cancelT_m1_dp0`: degree-`m = -1` coherence 2-cells for `PNullAt.cancelT`.
2. `iotaDiff00`: `Tri2_0` homotopy comparing `predIota00 .p0 * j₁` against `R6.z1_0 * yR` (using
   `R6.r2_diff.v₁ + cancelT_dp1 (hc2tNull) * aV 3` on slot `11`).
3. `eIota01 : P₁ → R̃(-1)₀` (`(predIota01 .p0, predIota00 .p0, 0)`) and `iotaDiff01`: `Tri2_1`
   homotopy comparing `eIota01 * (j₀, jY, jX)` against `(R6.z1_0, -iotaDiff00, iotaDiff1 + R6.z1_1)`.
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra DifferentialGraded IntegralARC.Lift IntegralARC.Kernel
  IntegralARC.Kernel.TwistCol
open scoped BigOperators

/-! ## Section 1: `m = -1` `cancelT` coherence and `z`-comparison 2-cells on vertex `4` -/

section CancelTM1

variable (R : Type) [CommRing R]

private lemma np0_r6a : ((Int.negOnePow 0 : ℤˣ) : ℤ) = 1 := rfl
private lemma npm1_r6a : ((Int.negOnePow (-1) : ℤˣ) : ℤ) = -1 := rfl

private lemma vd_mul_m3' {x : (vAlg R).A} (hx : x ∈ (vAlg R).grading (-3)) (y : (vAlg R).A) :
    (vAlg R).d (x * y) = (vAlg R).d x * y - x * (vAlg R).d y := by
  rw [vd_mul R hx, show ((-3 : ℤ).negOnePow : ℤ) = -1 from rfl, neg_one_zsmul, ← sub_eq_add_neg]

private lemma vspec_sum_r6 {ι : Type} [Fintype ι] {l r : Fin 8} {d : ℤ} {f : ι → (vAlg R).A}
    (hf : ∀ i, VSpec R l r d (f i)) : VSpec R l r d (∑ i, f i) :=
  ⟨by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ (hf i).left,
   by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ (hf i).right,
   Submodule.sum_mem _ fun i _ ↦ (hf i).mem⟩

/-- Coherence 2-cell comparing `p5.h₁` and `(p5.cancelT ...).h₁ * t` at degree `m = -1`. -/
def cancelT_m1_dp1 {sP x₁ x₀ : (vAlg R).A}
    (p5 : PNullAt R 5 sP (-1) (x₁ * p1V R (at_ R)) (x₀ * p1V R (at_ R))) : (vAlg R).A :=
  -(p5.h₁ * tHomL R) + x₁ * tHom2 R

/-- Coherence 2-cell comparing `p5.h₀` and `(p5.cancelT ...).h₀ * t` at degree `m = -1`. -/
def cancelT_m1_dp0 {sP x₁ x₀ : (vAlg R).A}
    (p5 : PNullAt R 5 sP (-1) (x₁ * p1V R (at_ R)) (x₀ * p1V R (at_ R))) : (vAlg R).A :=
  p5.h₀ * tHomL R + x₀ * tHom2 R

lemma cancelT_m1_dp1_spec {sP x₁ x₀ : (vAlg R).A} (hx₁ : VSpec R 1 4 (-1) x₁)
    (p5 : PNullAt R 5 sP (-1) (x₁ * p1V R (at_ R)) (x₀ * p1V R (at_ R))) :
    VSpec R 1 5 (-3) (cancelT_m1_dp1 R p5) :=
  (p5.h₁_spec.mul (tHomL_spec R)).neg.add ((hx₁.mul (tHom2_spec R)).cast_deg (by ring))

lemma cancelT_m1_dp0_spec {sP x₁ x₀ : (vAlg R).A} (hx₀ : VSpec R 0 4 (-2) x₀)
    (p5 : PNullAt R 5 sP (-1) (x₁ * p1V R (at_ R)) (x₀ * p1V R (at_ R))) :
    VSpec R 0 5 (-4) (cancelT_m1_dp0 R p5) :=
  (p5.h₀_spec.mul (tHomL_spec R)).add ((hx₀.mul (tHom2_spec R)).cast_deg (by ring))

lemma cancelT_m1_dp1_d {sP x₁ x₀ : (vAlg R).A}
    (hx₁ : VSpec R 1 4 (-1) x₁) (hx₀ : VSpec R 0 4 (-2) x₀)
    (hdx₁ : (vAlg R).d x₁ = 0) (hdx₀ : (vAlg R).d x₀ = sP * x₁)
    (p5 : PNullAt R 5 sP (-1) (x₁ * p1V R (at_ R)) (x₀ * p1V R (at_ R))) :
    (vAlg R).d (cancelT_m1_dp1 R p5) =
      p5.h₁ - (p5.cancelT hx₁ hx₀ hdx₁ hdx₀).h₁ * p1V R (at_ R) := by
  dsimp only [cancelT_m1_dp1, PNullAt.cancelT, PNullAt.cancelRight]
  rw [npm1_r6a, neg_one_zsmul, vd_add, vd_neg, vd_mul_m2 R p5.h₁_spec.mem, p5.dh₁, tInv_mul_t,
    vd_mul_m1 R hx₁.mem, hdx₁, zero_mul, zero_sub, tHom2_d]
  simp only [mul_sub, sub_mul, neg_mul, mul_neg, p5.h₁_spec.right, mul_assoc]; abel

lemma cancelT_m1_dp0_d {sP x₁ x₀ : (vAlg R).A}
    (hx₁ : VSpec R 1 4 (-1) x₁) (hx₀ : VSpec R 0 4 (-2) x₀)
    (hdx₁ : (vAlg R).d x₁ = 0) (hdx₀ : (vAlg R).d x₀ = sP * x₁)
    (p5 : PNullAt R 5 sP (-1) (x₁ * p1V R (at_ R)) (x₀ * p1V R (at_ R))) :
    (vAlg R).d (cancelT_m1_dp0 R p5) =
      p5.h₀ - (p5.cancelT hx₁ hx₀ hdx₁ hdx₀).h₀ * p1V R (at_ R) + sP * cancelT_m1_dp1 R p5 := by
  dsimp only [cancelT_m1_dp0, cancelT_m1_dp1, PNullAt.cancelT, PNullAt.cancelRight]
  rw [npm1_r6a, neg_one_zsmul, vd_add, vd_mul_m3' R p5.h₀_spec.mem, p5.dh₀, tInv_mul_t,
    vd_mul_m2 R hx₀.mem, hdx₀, tHom2_d]
  simp only [mul_sub, sub_mul, mul_add, add_mul, neg_mul, mul_neg, p5.h₀_spec.right, mul_assoc]; abel

end CancelTM1

/-! ## Section 2: `iotaDiff00 : predIota00 .p0 * j₁ ≈ z1_0 * yR` via `Tri2_0` -/

section IotaDiff00

variable (R : Type) [CommRing R] (D : PredData R) (I : PredIotaData R D)
  (U : PredNuInfData R) (R6 : PredRel6Data R D I U)

/-- `E`-slot comparison coefficients for `predIota00 .p0 * j₁ ≈ z1_0 * yR`. -/
def iotaDiff00E (c : Fin 12) : (vAlg R).A :=
  match c.1 with
  | 1 => -(R6.z1_0 * p1V R (aaR R 0))
  | 2 => R6.z1_0 * p1V R (aaR R 1) + R6.z1_1 * p1V R (aa R 0)
  | 3 => R6.z1_0 * p1V R (aaR R 2) + R6.z1_1 * p1V R (aa R 1) - D.inf.wSecond.h₁
  | 4 => -(R6.z1_0 * p1V R (abR R 0))
  | 5 => R6.z1_0 * p1V R (abR R 1) + R6.z1_1 * p1V R (ab R 0) - D.zero.u.h₁
  | 6 => R6.z1_0 * p1V R (abR R 2) + R6.z1_1 * p1V R (ab R 1)
  | 7 => -(R6.z1_0 * p1V R (acR R 0))
  | 8 => R6.z1_0 * p1V R (acR R 1) + R6.z1_1 * p1V R (ac R 0)
  | 9 => R6.z1_0 * p1V R (acR R 2) + R6.z1_1 * p1V R (ac R 1)
  | 10 => R6.z1_0 * p1V R (acR R 3) + R6.z1_1 * p1V R (ac R 2) - (hc2Null R).h₁
  | _ => 0

/-- Slot-`11` (`Q₀`) filler for `iotaDiff00`. -/
def iotaDiff00K11 : (vAlg R).A :=
  R6.r2_diff.v₁ + cancelT_dp1 R (hc2tNull R) * p1V R (aV R 3)

lemma iotaDiff00K11_spec : VSpec R 1 6 (-2) (iotaDiff00K11 R D I U R6) :=
  R6.r2_diff.v₁_spec.add ((cancelT_dp1_spec R (VSpec.ofC0 (c0_c2i R)) (hc2tNull R)).mul
    (VSpec.ofC0 (c0_aV R 3)) |>.cast_deg (by ring))

def iotaDiff00Beta (a : Fin 12) : (vAlg R).A :=
  match a.1 with
  | 0 => R6.z1_0 * p1V R (yR R)
  | 11 => iotaDiff00K11 R D I U R6
  | _ => iotaDiff00E R D I U R6 a

def iotaDiff00Cocycle (_ : Unit) (a : Fin 12) : (vAlg R).A :=
  (∑ r : R0Idx, pVal R (predIota00 R D I) .p0 r.1 * predJ1Row R r a) - iotaDiff00Beta R D I U R6 a

/-- Explicit `Tri2_0` homotopy rows comparing `predIota00 .p0 * j₁` to `R6.z1_0 * yR`. -/
def iotaDiff00Row (b : Fin 12) : (vAlg R).A :=
  -drinRowContract R (.inl 7) (iotaDiff00Cocycle R D I U R6) PUnit.unit b

def iotaDiff00 : (vAlg R).A := iotaDiff00Row R D I U R6 0

lemma pVal_predIota00_r0 (r : R0Idx) :
    pVal R (predIota00 R D I) .p0 r.1 = match r.1 with
      | .r0a 1 => p1V R (w0 R) | .r0b 1 => p1V R (u1 R)
      | .r0c 1 => p1V R (c0i R) | .r0c 2 => p1V R (c1i R)
      | .r0q 0 => ioQ1 R D
      | .r0q 1 => ioQ2 R D I
      | .r0q 2 => eV R 1 * ioQ3 R D I * eV R 6
      | .r0qr 0 => eV R 1 * ioR1 R D I * eV R 7
      | .r0qr 1 => ioR2 R D I
      | _ => 0 := by
  have he : ∀ {v : Fin 8} {d : ℤ} {x : (vAlg R).A}, VSpec R 1 v d x → eV R 1 * x * eV R v = x :=
    fun hx ↦ by rw [hx.left, hx.right]
  have hioQ1 : VSpec R 1 6 (-1) (ioQ1 R D) := by
    unfold ioQ1 io1Kx2
    exact ((VSpec.ofHS ((c0_iota1 R).spec.mul (HasSpec.ofLabel R .rel2 rfl))).sub
      ((D.zero.u.h₁_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aq1 R 0)))).cast_deg (by ring))).sub
      ((((D.inf.wSecond.h₁_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aq0 R 1)))).add
        (D.inf.wFirst.h₁_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aq0 R 2))))).add
        (D.inf.u.h₁_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aq1 R 2))))).sub
        ((hc2Null R).h₁_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aV R 2)))) |>.sub
        ((hc3Null R D.inf.p0).h₁_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aV R 3)))))
  have hioQ2 : VSpec R 1 6 (-1) (ioQ2 R D I) := by
    unfold ioQ2 io1Ky1
    exact ((I.r2I.k₁_spec.sub (D.inf.wSecond.h₁_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aq0 R 2))))).add
      ((VSpec.ofHS (HasSpec.ofLabel R (.rel5 2) rfl)).mul (VSpec.ofC0 (c0_aV R 3)))).sub
      (D.zero.u.h₁_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aq1 R 1))))
  have hioR2 : VSpec R 1 7 (-2) (ioR2 R D I) := by
    unfold ioR2 io1Wy
    exact I.r2IL.w₁_spec.neg.sub (D.zero.u.h₁_spec.mul (VSpec.ofHS ((c0_t R).spec.mul (HasSpec.ofLabel R (.qR 1 1) rfl))))
  unfold predIota00
  simp only [pVal_add, val_pSingle, PredIdx.base, true_and]
  rcases r with ⟨r, hr⟩
  cases r with
  | r0a k | r0b k | r0qr k =>
    fin_cases k <;> simp only [reduceCtorEq, ↓reduceIte, add_zero, zero_add, Fin.isValue, Fin.reduceEq,
      Fin.mk_zero, Fin.mk_one, PredIdx.r0a.injEq, PredIdx.r0b.injEq, PredIdx.r0qr.injEq] <;>
    first | rfl | exact he (VSpec.ofC0 (c0_w0 R)) | exact he (VSpec.ofC0 (c0_u1 R)) | exact he hioR2
  | r0c k =>
    fin_cases k <;> simp only [reduceCtorEq, ↓reduceIte, add_zero, zero_add, Fin.isValue, Fin.reduceEq,
      Fin.mk_zero, Fin.mk_one, show (⟨2, by omega⟩ : Fin 3) = 2 from rfl, PredIdx.r0c.injEq]
    · exact he (VSpec.ofC0 ((c0_iota1 R).mul (c0_ac R 0)))
    · exact he (VSpec.ofC0 ((c0_iota1 R).mul (c0_ac R 1)))
  | r0q k =>
    fin_cases k <;> simp only [reduceCtorEq, ↓reduceIte, add_zero, zero_add, Fin.isValue, Fin.reduceEq,
      Fin.mk_zero, Fin.mk_one, show (⟨2, by omega⟩ : Fin 3) = 2 from rfl, PredIdx.r0q.injEq] <;>
    first | rfl | exact he hioQ1 | exact he hioQ2
  | _ => simp [PredIdx.vert] at hr

lemma iotaDiff00_phi_spec (r : R0Idx) :
    VSpec R 1 r.1.base r.1.deg (pVal R (predIota00 R D I) .p0 r.1) :=
  ⟨((predIota00 R D I).cut .p0 r.1).1, ((predIota00 R D I).cut .p0 r.1).2,
   by have := predIota00_mem R D I .p0 r.1
      change pVal R (predIota00 R D I) .p0 r.1 ∈ (vAlg R).grading (0 + r.1.deg - 0) at this
      rwa [show 0 + r.1.deg - 0 = r.1.deg by omega] at this⟩

lemma iotaDiff00_phi_d (r : R0Idx) :
    (vAlg R).d (pVal R (predIota00 R D I) .p0 r.1) =
      ∑ s : R0Idx, pVal R (predIota00 R D I) .p0 s.1 * p1PredDelta R D s.1 r.1 := by
  have h := congrArg (fun M ↦ pVal R M .p0 r.1) (pD_predIota00 R D I)
  change TwistEnd.val (p1PredData R D) (TwistEnd.dLin (p1PredData R D) (predIota00 R D I)) .p0 r.1 = 0 at h
  rw [TwistEnd.val_dLin_homog (p1PredData R D) (predIota00_mem R D I) .p0 r.1,
    show sgn (p1PredData R D) .p0 = 1 from rfl, np0_r6a, one_zsmul] at h
  have hL0 : ∑ q : PredIdx, (p1PredData R D).δ .p0 q * TwistEnd.val (p1PredData R D) (predIota00 R D I) q r.1 = 0 :=
    Finset.sum_eq_zero fun q _ ↦ by rw [show (p1PredData R D).δ .p0 q = 0 from by cases q <;> rfl, zero_mul]
  have hR0 : ∑ s : R0Idx, pVal R (predIota00 R D I) .p0 s.1 * p1PredDelta R D s.1 r.1 =
      ∑ s : PredIdx, pVal R (predIota00 R D I) .p0 s * p1PredDelta R D s r.1 :=
    (sum_subtype_of_zero (fun s : PredIdx ↦ s.vert = 2)
      (fun s ↦ pVal R (predIota00 R D I) .p0 s * p1PredDelta R D s r.1) fun s hs ↦ by
        rw [p1PredDelta_vert R D s r.1 (r.2.symm ▸ hs), mul_zero]).symm
  rw [hL0, zero_add, one_zsmul] at h; rw [hR0]; exact sub_eq_zero.mp h

lemma iotaDiff00E_spec (c : Fin 12) (h1 : 1 ≤ c.1) (h2 : c.1 ≤ 10) :
    VSpec R 1 4 (-1) (iotaDiff00E R D I U R6 c) := by
  have h0 : ∀ {x : PA R}, HasSpec R 2 4 (-1) x → VSpec R 1 4 (-1) (R6.z1_0 * p1V R x) :=
    fun hx ↦ (R6.z1_0_spec.mul (VSpec.ofHS hx)).cast_deg (by ring)
  have h1s : ∀ {x : PA R}, Closed0 R 3 4 x → VSpec R 1 4 (-1) (R6.z1_1 * p1V R x) :=
    fun hx ↦ (R6.z1_1_spec.mul (VSpec.ofC0 hx)).cast_deg (by ring)
  rcases c with ⟨cn, hcn⟩; interval_cases cn <;> dsimp only [iotaDiff00E]
  · exact (h0 (HasSpec.ofLabel R (.abvR 0 0) rfl)).neg
  · exact (h0 (HasSpec.ofLabel R (.abvR 0 1) rfl)).add (h1s (c0_aa R 0))
  · exact ((h0 (HasSpec.ofLabel R (.abvR 0 2) rfl)).add (h1s (c0_aa R 1))).sub D.inf.wSecond.h₁_spec
  · exact (h0 (HasSpec.ofLabel R (.abvR 1 0) rfl)).neg
  · exact ((h0 (HasSpec.ofLabel R (.abvR 1 1) rfl)).add (h1s (c0_ab R 0))).sub D.zero.u.h₁_spec
  · exact (h0 (HasSpec.ofLabel R (.abvR 1 2) rfl)).add (h1s (c0_ab R 1))
  · exact (h0 (HasSpec.ofLabel R (.cR 0) rfl)).neg
  · exact (h0 (HasSpec.ofLabel R (.cR 1) rfl)).add (h1s (c0_ac R 0))
  · exact (h0 (HasSpec.ofLabel R (.cR 2) rfl)).add (h1s (c0_ac R 1))
  · exact ((h0 (HasSpec.ofLabel R (.cR 3) rfl)).add (h1s (c0_ac R 2))).sub (hc2Null R).h₁_spec

private lemma iotaDiff00Cocycle_spec (_ : Unit) (a : Fin 12) :
    VSpec R 1 (p1VV R (.inl 7) a) (-1 + p1VDeg R (.inl 7) a - (unitCol R 1).deg PUnit.unit)
      (iotaDiff00Cocycle R D I U R6 PUnit.unit a) := by
  refine (vspec_sum_r6 R fun r ↦ ((iotaDiff00_phi_spec R D I r).mul (predJ1Row_spec R r a)).cast_deg (by dsimp only [unitCol]; ring)).sub ?_
  by_cases ha0 : a.1 = 0
  · have : a = 0 := Fin.ext ha0; subst this
    exact (R6.z1_0_spec.mul (VSpec.ofC0 (c0_yR R))).cast_deg (by change (0 : ℤ) + 0 = -1 + 1 - 0; rfl)
  · by_cases ha11 : a.1 = 11
    · have : a = 11 := Fin.ext ha11; subst this
      exact (iotaDiff00K11_spec R D I U R6).cast_deg (by change (-2 : ℤ) = -1 + -1 - 0; rfl)
    · have hm : 1 ≤ a.1 ∧ a.1 ≤ 10 := by omega
      have hv : p1VV R (.inl 7) a = 4 := by
        change (if a.1 = 0 then 3 else if a.1 = 11 then 6 else 4) = 4; simp [ha0, ha11]
      have hd : p1VDeg R (.inl 7) a = 0 := by
        change (if a.1 = 0 then 1 else if a.1 = 11 then -1 else 0) = 0; simp [ha0, ha11]
      rw [hv, hd]; dsimp only [iotaDiff00Beta]; split
      · omega
      · omega
      · exact (iotaDiff00E_spec R D I U R6 a hm.1 hm.2).cast_deg (by change (-1 : ℤ) = -1 + 0 - 0; rfl)

lemma iotaDiff00Row_spec (b : Fin 12) :
    VSpec R 1 (p1VV R (.inl 7) b) (-2 + p1VDeg R (.inl 7) b) (iotaDiff00Row R D I U R6 b) :=
  ((drinRowContract_spec (T := unitCol R 1) (k := .inl 7) (q := -1)
    (iotaDiff00Cocycle_spec R D I U R6) PUnit.unit b).neg).cast_deg (by dsimp only [unitCol]; ring)

lemma iotaDiff00_spec : VSpec R 1 3 (-1) (iotaDiff00 R D I U R6) :=
  (iotaDiff00Row_spec R D I U R6 0).cast_deg (by change (-2 : ℤ) + 1 = -1; rfl)

set_option maxHeartbeats 800000 in
private lemma iotaDiff00Cocycle_d (_ : Unit) (c : Fin 12) :
    (∑ j : PUnit, (unitCol R 1).δ PUnit.unit j * iotaDiff00Cocycle R D I U R6 j c) +
      (((unitCol R 1).deg PUnit.unit).negOnePow : ℤ) • (vAlg R).d (iotaDiff00Cocycle R D I U R6 PUnit.unit c) =
      ((-1 : ℤ).negOnePow : ℤ) • ∑ a : Fin 12, iotaDiff00Cocycle R D I U R6 PUnit.unit a *
        p1VDrinDelta R (.inl 7) a c := by
  simp only [unitCol, zero_mul, Finset.sum_const_zero, zero_add, np0_r6a, npm1_r6a, one_zsmul, neg_one_zsmul]
  dsimp only [iotaDiff00Cocycle]
  rw [vd_sub, map_sum]
  have hdψ : ∑ r : R0Idx, (vAlg R).d (pVal R (predIota00 R D I) .p0 r.1 * predJ1Row R r c) =
      ∑ r : R0Idx, pVal R (predIota00 R D I) .p0 r.1 * ((∑ s : R0Idx, p1PredDelta R D r.1 s.1 * predJ1Row R s c) +
        ((r.1.deg).negOnePow : ℤ) • (vAlg R).d (predJ1Row R r c)) := by
    simp_rw [fun r ↦ DGA.leibniz_left (vAlg R) (iotaDiff00_phi_spec R D I r).mem (predJ1Row R r c),
      Finset.sum_add_distrib, iotaDiff00_phi_d R D I, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    simp only [mul_add, ← Finset.mul_sum, ← Finset.sum_add_distrib, ← mul_smul_comm]
  have hR : -(∑ a : Fin 12, ((∑ r : R0Idx, pVal R (predIota00 R D I) .p0 r.1 * predJ1Row R r a) -
      iotaDiff00Beta R D I U R6 a) * p1V R (tri2_0Del R a c)) =
      (∑ a : Fin 12, iotaDiff00Beta R D I U R6 a * p1V R (tri2_0Del R a c)) -
      ∑ a : Fin 12, (∑ r : R0Idx, pVal R (predIota00 R D I) .p0 r.1 * predJ1Row R r a) * p1V R (tri2_0Del R a c) := by
    simp only [sub_mul, Finset.sum_sub_distrib, neg_sub]
  change _ = -(∑ a : Fin 12, _ * p1V R (tri2_0Del R a c))
  rw [hdψ, hR]
  by_cases hc0 : c.1 = 0
  · have : c = 0 := Fin.ext hc0; subst this
    have hd0 : ∀ a : Fin 12, p1V R (tri2_0Del R a 0) = 0 := fun a ↦ by
      rw [show tri2_0Del R a 0 = 0 by
        change (if a.1 = 0 ∧ 0 = 11 then _ else if a.1 = 0 then tri2_0In R 0 else if 0 = 11 then _ else 0) = 0
        simp [tri2_0In], p1V_zero]
    have hdb : (vAlg R).d (iotaDiff00Beta R D I U R6 0) = 0 :=
      vd_mul_cl R R6.z1_0_spec.mem R6.dz1_0 (VClosed0.ofC0 (c0_yR R)).closed
    have hj0 : ∀ r : R0Idx, (∑ s : R0Idx, p1PredDelta R D r.1 s.1 * predJ1Row R s 0) +
        ((r.1.deg).negOnePow : ℤ) • (vAlg R).d (predJ1Row R r 0) = 0 := predJ1_d R D
    simp only [hj0, mul_zero, Finset.sum_const_zero, hdb, hd0, sub_self]
  · by_cases hc11 : c.1 = 11
    · have : c = 11 := Fin.ext hc11; subst this
      simp only [predJ1_kQ_d R D, mul_sub, Finset.sum_sub_distrib, mul_assoc]
      have hx11 : ∑ r : R0Idx, pVal R (predIota00 R D I) .p0 r.1 * predJ1Cocycle R r 11 = ioQ2 R D I := by
        rw [sum_r0Idx_single ⟨.r0q 1, rfl⟩ _ fun ⟨r, _⟩ hne ↦ by
          have : predJ1Cocycle R ⟨r, ‹_›⟩ 11 = 0 := by
            cases r with
            | r0q k => fin_cases k <;> first | exact absurd rfl hne | rfl
            | r0a k | r0b k | r0qr k => fin_cases k <;> rfl
            | r0c k => fin_cases k <;> rfl
            | _ => rfl
          rw [this, mul_zero],
          show predJ1Cocycle R ⟨.r0q 1, rfl⟩ 11 = eV R 6 from rfl,
          (iotaDiff00_phi_spec R D I ⟨.r0q 1, rfl⟩).right]
        exact pVal_predIota00_r0 R D I ⟨.r0q 1, rfl⟩
      have hdb : (vAlg R).d (iotaDiff00Beta R D I U R6 11) =
          I.r2I.k₁ - (R6.z1_0 * p1V R (rel2R2 R) + R6.z1_1 * p1V R (rel2R3 R)) +
          (p1V R (ar5 R 2) - (hc2Null R).h₁ * p1V R (at_ R)) * p1V R (aV R 3) := by
        change (vAlg R).d (R6.r2_diff.v₁ + cancelT_dp1 R (hc2tNull R) * p1V R (aV R 3)) = _
        rw [vd_add, R6.r2_diff.dv₁,
          vd_mul_rcl R (cancelT_dp1_spec R (VSpec.ofC0 (c0_c2i R)) (hc2tNull R)).mem (VClosed0.ofC0 (c0_aV R 3)).closed,
          cancelT_dp1_d R (VSpec.ofC0 (c0_c2i R)) (VSpec.ofHS (hs_sc2i R))
            (VClosed0.ofC0 (c0_c2i R)).closed (by rw [p1V_d, d_sc2i, p1V_mul]) (hc2tNull R)]
        rfl
      have hβsum : ∑ a : Fin 12, iotaDiff00Beta R D I U R6 a * p1V R (tri2_0Del R a 11) =
          R6.z1_0 * p1V R (rel2R2 R) + R6.z1_1 * p1V R (rel2R3 R) -
          D.inf.wSecond.h₁ * p1V R (at_ R * aq0 R 2) - D.zero.u.h₁ * p1V R (at_ R * aq1 R 1) +
          (hc2Null R).h₁ * p1V R (at_ R * aV R 3) := by
        simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, Fin.val_castSucc, Fin.val_last,
          Fin.isValue, Fin.val_mk, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk,
          show (11 : Fin 12).1 = 11 from rfl,
          iotaDiff00Beta, iotaDiff00E, tri2_0Del, p1TestTri2_0, mkP1Test, tri2_0Out, rel2R2, rel2R3,
          Nat.reduceEqDiff, and_self, and_false, false_and, ↓reduceIte,
          p1V_zero, p1V_add, p1V_sub, p1V_neg, p1V_mul, zero_mul, mul_zero,
          add_mul, sub_mul, mul_add, mul_sub, neg_mul, mul_neg, add_zero, zero_add, mul_assoc]; abel
      have hψsum : ∑ a : Fin 12, (∑ r : R0Idx, pVal R (predIota00 R D I) .p0 r.1 * predJ1Row R r a) * p1V R (tri2_0Del R a 11) =
          (∑ r : R0Idx, pVal R (predIota00 R D I) .p0 r.1 * (predJ1 R r * p1V R (ar2 R))) +
          ∑ r : R0Idx, ∑ a : Fin 12, pVal R (predIota00 R D I) .p0 r.1 * (predJ1Row R r a *
            (if 1 ≤ a.1 ∧ a.1 ≤ 10 then p1V R (tri2_0Out R a.1) else 0)) := by
        rw [Fin.sum_univ_succ]; congr 1
        · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ mul_assoc ..
        · refine Eq.symm ?_
          rw [Finset.sum_comm, Fin.sum_univ_succ]
          rw [ite_eq_right (by change ¬ (1 ≤ (0 : Fin 12).1 ∧ (0 : Fin 12).1 ≤ 10); decide)]
          simp only [mul_zero, Finset.sum_const_zero, zero_add]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ ↦ (mul_assoc _ _ _).symm.trans (congrArg _ ?_)
          by_cases ha : a.succ.1 = 11
          · rw [ite_eq_right (by omega), show a.succ = 11 from Fin.ext ha,
              show tri2_0Del R 11 11 = 0 from rfl, p1V_zero]
          · rw [ite_eq_left (by simp only [Fin.val_succ] at ha ⊢; omega)]
            congr 1
      rw [hx11, hdb, hβsum, hψsum]
      unfold ioQ2 io1Ky1
      simp only [Finset.mul_sum, p1V_mul, sub_mul, mul_assoc]; abel
    · have hm : 1 ≤ c.1 ∧ c.1 ≤ 10 := by omega
      simp_rw [predJ1_k1_d R D _ c hm.1 hm.2, mul_sub, Finset.sum_sub_distrib]
      have hdel : ∀ g : Fin 12 → (vAlg R).A,
          ∑ a : Fin 12, g a * p1V R (tri2_0Del R a c) = g 0 * p1V R (tri2_0In R c.1) := fun g ↦ by
        rw [Finset.sum_eq_single 0 (fun a _ ha ↦ by
          rw [show tri2_0Del R a c = 0 by
            change (if a.1 = 0 ∧ c.1 = 11 then _ else if a.1 = 0 then _ else if c.1 = 11 then _ else 0) = 0
            simp [show a.1 ≠ 0 from fun h' ↦ ha (Fin.ext h'), hc11], p1V_zero, mul_zero]) (by simp)]
        congr 2; change (if 0 = 0 ∧ c.1 = 11 then _ else if 0 = 0 then tri2_0In R c.1 else _) = _; simp [hc11]
      rw [hdel, hdel, Finset.sum_mul]
      simp_rw [mul_assoc]
      suffices he : (vAlg R).d (iotaDiff00E R D I U R6 c) =
          (∑ r : R0Idx, pVal R (predIota00 R D I) .p0 r.1 * predJ1Cocycle R r c) -
            R6.z1_0 * (p1V R (yR R) * p1V R (tri2_0In R c.1)) by
        have hb : iotaDiff00Beta R D I U R6 c = iotaDiff00E R D I U R6 c := by
          dsimp only [iotaDiff00Beta]; split <;> first | omega | rfl
        rw [hb, he, show iotaDiff00Beta R D I U R6 0 = R6.z1_0 * p1V R (yR R) from rfl, mul_assoc]
        exact (fun {G : Type} [AddCommGroup G] (u v w : G) ↦ (by abel : (u - v) - (u - w) = w - v)) _ _ _
      have hs : ∀ (a : PredIdx) (ha : a.vert = 2), a.base = 4 →
          (∀ r : R0Idx, r.1 ≠ a → predJ1Cocycle R r c = 0) → predJ1Cocycle R ⟨a, ha⟩ c = eV R 4 →
          ∑ r : R0Idx, pVal R (predIota00 R D I) .p0 r.1 * predJ1Cocycle R r c =
            pVal R (predIota00 R D I) .p0 a := fun a ha hb hne heq ↦ by
        rw [sum_r0Idx_single ⟨a, ha⟩ _ fun r hr ↦ by rw [hne r hr, mul_zero], heq, ← hb]
        exact ((predIota00 R D I).cut .p0 a).2
      have hz : (∀ r : R0Idx, predJ1Cocycle R r c = 0) →
          ∑ r : R0Idx, pVal R (predIota00 R D I) .p0 r.1 * predJ1Cocycle R r c = 0 := fun h0 ↦
        Finset.sum_eq_zero fun r _ ↦ by rw [h0 r, mul_zero]
      have hd_blk : ∀ (lblR : P1Label) (lbl0 lbl1 : PA R),
          (hpin : lblR.isPin = false) → dP1 (withPin := true) R (pA R lblR hpin) = xR R * lbl0 - yR R * lbl1 →
          Closed0 R 3 4 lbl0 →
          (vAlg R).d (R6.z1_0 * p1V R (pA R lblR hpin) + R6.z1_1 * p1V R lbl0) =
            p1V R (aiota1 R * lbl0) - R6.z1_0 * (p1V R (yR R) * p1V R lbl1) := fun lblR lbl0 lbl1 _ hdr hc0 ↦ by
        rw [vd_add, vd_mul0_cl R R6.z1_0_spec.mem R6.dz1_0, p1V_d, hdr,
          vd_mul_rcl R R6.z1_1_spec.mem (VClosed0.ofC0 hc0).closed, R6.dz1_1]
        simp only [p1V_sub, p1V_mul, mul_sub, sub_mul, mul_assoc]; abel
      rcases c with ⟨cn, hcn⟩; simp only [Fin.val_mk] at hm hc0 hc11 ⊢
      rcases hm with ⟨hm1, hm2⟩
      interval_cases cn
      · rw [hs (.r0a 0) rfl rfl (fun ⟨r, hr⟩ h ↦ by cases r with | r0a k => (fin_cases k <;> dsimp only <;> first | exact absurd rfl h | rfl) | r0b k | r0qr k => (fin_cases k <;> rfl) | r0c k | r0q k => (fin_cases k <;> rfl) | _ => simp [PredIdx.vert] at hr) rfl,
          show pVal R (predIota00 R D I) .p0 (.r0a 0) = 0 from pVal_predIota00_r0 R D I ⟨.r0a 0, rfl⟩]
        simp only [iotaDiff00E, vd_neg, vd_mul0_cl R R6.z1_0_spec.mem R6.dz1_0, p1V_d, dp_pA,
          p1LabelBoundary, tri2_0In, p1V_mul, zero_sub]
      · rw [hs (.r0a 1) rfl rfl (fun ⟨r, hr⟩ h ↦ by cases r with | r0a k => (fin_cases k <;> dsimp only <;> first | exact absurd rfl h | rfl) | r0b k | r0qr k => (fin_cases k <;> rfl) | r0c k | r0q k => (fin_cases k <;> rfl) | _ => simp [PredIdx.vert] at hr) rfl,
          show pVal R (predIota00 R D I) .p0 (.r0a 1) = p1V R (w0 R) from pVal_predIota00_r0 R D I ⟨.r0a 1, rfl⟩]
        exact hd_blk (.abvR 0 1) (aa R 0) (aa R 1) rfl (by rw [dp_pA]; rfl) (c0_aa R 0)
      · rw [hz (fun ⟨r, hr⟩ ↦ by cases r with | r0a k | r0b k | r0qr k => fin_cases k <;> rfl | r0c k | r0q k => fin_cases k <;> rfl | _ => simp [PredIdx.vert] at hr)]
        simp only [iotaDiff00E, Fin.val_mk]; rw [vd_sub, hd_blk (.abvR 0 2) (aa R 1) (aa R 2) rfl (by rw [dp_pA]; rfl) (c0_aa R 1), D.inf.wSecond.dh₁]
        simp only [tri2_0In, w1]; abel
      · rw [hz (fun ⟨r, hr⟩ ↦ by cases r with | r0a k | r0b k | r0qr k => fin_cases k <;> rfl | r0c k | r0q k => fin_cases k <;> rfl | _ => simp [PredIdx.vert] at hr)]
        simp only [iotaDiff00E, vd_neg, vd_mul0_cl R R6.z1_0_spec.mem R6.dz1_0, p1V_d, dp_pA,
          p1LabelBoundary, tri2_0In, p1V_mul, zero_sub]
      · rw [hs (.r0b 0) rfl rfl (fun ⟨r, hr⟩ h ↦ by cases r with | r0b k => (fin_cases k <;> dsimp only <;> first | exact absurd rfl h | rfl) | r0a k | r0qr k => (fin_cases k <;> rfl) | r0c k | r0q k => (fin_cases k <;> rfl) | _ => simp [PredIdx.vert] at hr) rfl,
          show pVal R (predIota00 R D I) .p0 (.r0b 0) = 0 from pVal_predIota00_r0 R D I ⟨.r0b 0, rfl⟩]
        simp only [iotaDiff00E, Fin.val_mk]; rw [vd_sub, hd_blk (.abvR 1 1) (ab R 0) (ab R 1) rfl (by rw [dp_pA]; rfl) (c0_ab R 0), D.zero.u.dh₁]
        simp only [tri2_0In, u0]; abel
      · rw [hs (.r0b 1) rfl rfl (fun ⟨r, hr⟩ h ↦ by cases r with | r0b k => (fin_cases k <;> dsimp only <;> first | exact absurd rfl h | rfl) | r0a k | r0qr k => (fin_cases k <;> rfl) | r0c k | r0q k => (fin_cases k <;> rfl) | _ => simp [PredIdx.vert] at hr) rfl,
          show pVal R (predIota00 R D I) .p0 (.r0b 1) = p1V R (u1 R) from pVal_predIota00_r0 R D I ⟨.r0b 1, rfl⟩]
        exact hd_blk (.abvR 1 2) (ab R 1) (ab R 2) rfl (by rw [dp_pA]; rfl) (c0_ab R 1)
      · rw [hs (.r0c 0) rfl rfl (fun ⟨r, hr⟩ h ↦ by cases r with | r0c k => (fin_cases k <;> dsimp only <;> first | exact absurd rfl h | rfl) | r0a k | r0b k | r0qr k => (fin_cases k <;> rfl) | r0q k => (fin_cases k <;> rfl) | _ => simp [PredIdx.vert] at hr) rfl,
          show pVal R (predIota00 R D I) .p0 (.r0c 0) = 0 from pVal_predIota00_r0 R D I ⟨.r0c 0, rfl⟩]
        simp only [iotaDiff00E, vd_neg, vd_mul0_cl R R6.z1_0_spec.mem R6.dz1_0, p1V_d, dp_pA,
          p1LabelBoundary, tri2_0In, p1V_mul, zero_sub]
      · rw [hs (.r0c 1) rfl rfl (fun ⟨r, hr⟩ h ↦ by cases r with | r0c k => (fin_cases k <;> dsimp only <;> first | exact absurd rfl h | rfl) | r0a k | r0b k | r0qr k => (fin_cases k <;> rfl) | r0q k => (fin_cases k <;> rfl) | _ => simp [PredIdx.vert] at hr) rfl,
          show pVal R (predIota00 R D I) .p0 (.r0c 1) = p1V R (c0i R) from pVal_predIota00_r0 R D I ⟨.r0c 1, rfl⟩]
        exact hd_blk (.cR 1) (ac R 0) (ac R 1) rfl (by rw [dp_pA]; rfl) (c0_ac R 0)
      · rw [hs (.r0c 2) rfl rfl (fun ⟨r, hr⟩ h ↦ by cases r with | r0c k => (fin_cases k <;> dsimp only <;> first | exact absurd rfl h | rfl) | r0a k | r0b k | r0qr k => (fin_cases k <;> rfl) | r0q k => (fin_cases k <;> rfl) | _ => simp [PredIdx.vert] at hr) rfl,
          show pVal R (predIota00 R D I) .p0 (.r0c 2) = p1V R (c1i R) from pVal_predIota00_r0 R D I ⟨.r0c 2, rfl⟩]
        exact hd_blk (.cR 2) (ac R 1) (ac R 2) rfl (by rw [dp_pA]; rfl) (c0_ac R 1)
      · rw [hz (fun ⟨r, hr⟩ ↦ by cases r with | r0a k | r0b k | r0qr k => fin_cases k <;> rfl | r0c k | r0q k => fin_cases k <;> rfl | _ => simp [PredIdx.vert] at hr)]
        simp only [iotaDiff00E, Fin.val_mk]; rw [vd_sub, hd_blk (.cR 3) (ac R 2) (ac R 3) rfl (by rw [dp_pA]; rfl) (c0_ac R 2), (hc2Null R).dh₁]
        simp only [tri2_0In, c2i]; abel

lemma iotaDiff00Row_d (b : Fin 12) :
    (vAlg R).d (iotaDiff00Row R D I U R6 b) =
      iotaDiff00Cocycle R D I U R6 PUnit.unit b +
        ∑ c : Fin 12, iotaDiff00Row R D I U R6 c * p1V R (tri2_0Del R c b) := by
  have h := drinRowContract_eq (T := unitCol R 1) (k := .inl 7) (q := -1)
    (iotaDiff00Cocycle_spec R D I U R6) (iotaDiff00Cocycle_d R D I U R6) PUnit.unit b
  simp only [unitCol, zero_mul, Finset.sum_const_zero, zero_add, np0_r6a, npm1_r6a,
    one_zsmul, neg_one_zsmul] at h
  rw [show (fun _ : Unit ↦ iotaDiff00Cocycle R D I U R6 PUnit.unit) = iotaDiff00Cocycle R D I U R6 from funext fun () ↦ rfl] at h
  change iotaDiff00Cocycle R D I U R6 () b =
    (∑ c : Fin 12, drinRowContract R (.inl 7) (iotaDiff00Cocycle R D I U R6) () c * p1V R (tri2_0Del R c b)) +
      (-((vAlg R).d (drinRowContract R (.inl 7) (iotaDiff00Cocycle R D I U R6) () b))) at h
  dsimp only [iotaDiff00Row]; simp only [vd_neg, neg_mul, Finset.sum_neg_distrib]
  exact (fun {G : Type} [AddCommGroup G] {x s d : G} (h' : x = s + -d) ↦
    (eq_of_sub_eq_zero (by rw [show -d - (x + -s) = (s + -d) - x by abel, ← h', sub_self]) : -d = x + -s)) h

lemma iotaDiff00_d :
    (vAlg R).d (iotaDiff00 R D I U R6) =
      (∑ r : R0Idx, pVal R (predIota00 R D I) .p0 r.1 * predJ1 R r) - R6.z1_0 * p1V R (yR R) := by
  have h := iotaDiff00Row_d R D I U R6 0
  have hd0 : ∀ c : Fin 12, p1V R (tri2_0Del R c 0) = 0 := fun c ↦ by
    rw [show tri2_0Del R c 0 = 0 by
      change (if c.1 = 0 ∧ 0 = 11 then _ else if c.1 = 0 then tri2_0In R 0 else if 0 = 11 then _ else 0) = 0
      simp [tri2_0In], p1V_zero]
  simp only [hd0, mul_zero, Finset.sum_const_zero, add_zero] at h; exact h

lemma iotaDiff00Row_10_d :
    (vAlg R).d (iotaDiff00Row R D I U R6 10) =
      (∑ r : R0Idx, pVal R (predIota00 R D I) .p0 r.1 * predJ1Row R r 10) -
        (R6.z1_0 * p1V R (acR R 3) + R6.z1_1 * p1V R (ac R 2) - (hc2Null R).h₁) +
        iotaDiff00 R D I U R6 * p1V R (ac R 3) := by
  have h := iotaDiff00Row_d R D I U R6 10
  have hs : ∑ c : Fin 12, iotaDiff00Row R D I U R6 c * p1V R (tri2_0Del R c 10) =
      iotaDiff00 R D I U R6 * p1V R (ac R 3) := by
    rw [Finset.sum_eq_single 0 (fun c _ hc ↦ by
      rw [show tri2_0Del R c 10 = 0 by
        change (if c.1 = 0 ∧ 10 = 11 then _ else if c.1 = 0 then _ else if 10 = 11 then _ else 0) = 0
        simp [show c.1 ≠ 0 from fun h' ↦ hc (Fin.ext h')], p1V_zero, mul_zero]) (by simp)]
    rfl
  rw [hs] at h; exact h

end IotaDiff00

/-! ## Section 3: `eIota01 : P₁ → R̃(-1)₀` and `iotaDiff01` via `Tri2_1` -/

section IotaDiff01

variable (R : Type) [CommRing R] (D : PredData R) (I : PredIotaData R D)
  (U : PredNuInfData R) (R6 : PredRel6Data R D I U)

/-- `t`-multiplied `a|_∞` comparison `PNullAt` (`R6.r2_diff.u`). -/
def a2Diff5 : PNullAt R 5 (p1V R (xP R)) (-1)
    ((D.inf.wFirst.h₁ - R6.z1_0 * p1V R (aaR R 3) - R6.z1_1 * p1V R (aa R 2)) * p1V R (at_ R))
    (-((D.inf.wFirst.h₀ + R6.z0_0 * p1V R (aaR R 3) + R6.z0_1 * p1V R (aa R 2)) * p1V R (at_ R))) where
  h₁ := R6.r2_diff.u₁; h₀ := R6.r2_diff.u₀
  h₁_spec := R6.r2_diff.u₁_spec; h₀_spec := R6.r2_diff.u₀_spec
  dh₁ := R6.r2_diff.du₁; dh₀ := R6.r2_diff.du₀

/-- `t`-multiplied `c|_∞` comparison `PNullAt` shifted to `hc3Null` via `cancelT_dp1/0`. -/
def c3Diff5 : PNullAt R 5 (p1V R (xP R)) (-1)
    (((hc3Null R D.inf.p0).h₁ - R6.z1_0 * p1V R (acR R 4) - R6.z1_1 * p1V R (ac R 3)) * p1V R (at_ R))
    (-(((hc3Null R D.inf.p0).h₀ + R6.z0_0 * p1V R (acR R 4) + R6.z0_1 * p1V R (ac R 3)) * p1V R (at_ R))) where
  h₁ := R6.c3_diff.h₁ - cancelT_dp1 R (hc3tNull R D.inf.p0)
  h₀ := R6.c3_diff.h₀ + cancelT_dp0 R (hc3tNull R D.inf.p0)
  h₁_spec := R6.c3_diff.h₁_spec.sub (cancelT_dp1_spec R (VSpec.ofC0 (c0_c3i R)) (hc3tNull R D.inf.p0))
  h₀_spec := R6.c3_diff.h₀_spec.add (cancelT_dp0_spec R (VSpec.ofHS (hs_sc3i R)) (hc3tNull R D.inf.p0))
  dh₁ := by
    rw [vd_sub, R6.c3_diff.dh₁, cancelT_dp1_d R (VSpec.ofC0 (c0_c3i R)) (VSpec.ofHS (hs_sc3i R))
      (VClosed0.ofC0 (c0_c3i R)).closed (by rw [p1V_d, d_sc3i, p1V_mul]) (hc3tNull R D.inf.p0)]
    simp only [add_mul, sub_mul]; abel
  dh₀ := by
    rw [vd_add, R6.c3_diff.dh₀, cancelT_dp0_d R (VSpec.ofC0 (c0_c3i R)) (VSpec.ofHS (hs_sc3i R))
      (VClosed0.ofC0 (c0_c3i R)).closed (by rw [p1V_d, d_sc3i, p1V_mul]) (hc3tNull R D.inf.p0)]
    simp only [hc3Null, add_mul, mul_sub]; abel

lemma a2Diff4_x1_spec : VSpec R 1 4 (-1) (D.inf.wFirst.h₁ - R6.z1_0 * p1V R (aaR R 3) - R6.z1_1 * p1V R (aa R 2)) :=
  (D.inf.wFirst.h₁_spec.sub (R6.z1_0_spec.mul (VSpec.ofHS (HasSpec.ofLabel R (.abvR 0 3) rfl)) |>.cast_deg (by ring))).sub
    (R6.z1_1_spec.mul (VSpec.ofC0 (c0_aa R 2)) |>.cast_deg (by ring))

lemma a2Diff4_x0_spec : VSpec R 0 4 (-2) (-(D.inf.wFirst.h₀ + R6.z0_0 * p1V R (aaR R 3) + R6.z0_1 * p1V R (aa R 2))) :=
  ((D.inf.wFirst.h₀_spec.add (R6.z0_0_spec.mul (VSpec.ofHS (HasSpec.ofLabel R (.abvR 0 3) rfl)) |>.cast_deg (by ring))).add
    (R6.z0_1_spec.mul (VSpec.ofC0 (c0_aa R 2)) |>.cast_deg (by ring))).neg

lemma b2Diff4_x1_spec : VSpec R 1 4 (-1) (D.inf.u.h₁ - R6.z1_0 * p1V R (abR R 3) - R6.z1_1 * p1V R (ab R 2)) :=
  (D.inf.u.h₁_spec.sub (R6.z1_0_spec.mul (VSpec.ofHS (HasSpec.ofLabel R (.abvR 1 3) rfl)) |>.cast_deg (by ring))).sub
    (R6.z1_1_spec.mul (VSpec.ofC0 (c0_ab R 2)) |>.cast_deg (by ring))

lemma b2Diff4_x0_spec : VSpec R 0 4 (-2) (-(D.inf.u.h₀ + R6.z0_0 * p1V R (abR R 3) + R6.z0_1 * p1V R (ab R 2))) :=
  ((D.inf.u.h₀_spec.add (R6.z0_0_spec.mul (VSpec.ofHS (HasSpec.ofLabel R (.abvR 1 3) rfl)) |>.cast_deg (by ring))).add
    (R6.z0_1_spec.mul (VSpec.ofC0 (c0_ab R 2)) |>.cast_deg (by ring))).neg

lemma c3Diff4_x1_spec : VSpec R 1 4 (-1) ((hc3Null R D.inf.p0).h₁ - R6.z1_0 * p1V R (acR R 4) - R6.z1_1 * p1V R (ac R 3)) :=
  ((hc3Null R D.inf.p0).h₁_spec.sub (R6.z1_0_spec.mul (VSpec.ofHS (HasSpec.ofLabel R (.cR 4) rfl)) |>.cast_deg (by ring))).sub
    (R6.z1_1_spec.mul (VSpec.ofC0 (c0_ac R 3)) |>.cast_deg (by ring))

lemma c3Diff4_x0_spec : VSpec R 0 4 (-2) (-((hc3Null R D.inf.p0).h₀ + R6.z0_0 * p1V R (acR R 4) + R6.z0_1 * p1V R (ac R 3))) :=
  (((hc3Null R D.inf.p0).h₀_spec.add (R6.z0_0_spec.mul (VSpec.ofHS (HasSpec.ofLabel R (.cR 4) rfl)) |>.cast_deg (by ring))).add
    (R6.z0_1_spec.mul (VSpec.ofC0 (c0_ac R 3)) |>.cast_deg (by ring))).neg

lemma a2Diff4_dx1 : (vAlg R).d (D.inf.wFirst.h₁ - R6.z1_0 * p1V R (aaR R 3) - R6.z1_1 * p1V R (aa R 2)) = 0 := by
  rw [vd_sub, vd_sub, D.inf.wFirst.dh₁, vd_mul0_cl R R6.z1_0_spec.mem R6.dz1_0, p1V_d, dp_pA,
    vd_mul_rcl R R6.z1_1_spec.mem (VClosed0.ofC0 (c0_aa R 2)).closed, R6.dz1_1]
  simp only [p1LabelBoundary, w2, p1V_mul, sub_mul, mul_assoc]; abel

lemma a2Diff4_dx0 : (vAlg R).d (-(D.inf.wFirst.h₀ + R6.z0_0 * p1V R (aaR R 3) + R6.z0_1 * p1V R (aa R 2))) =
    p1V R (xP R) * (D.inf.wFirst.h₁ - R6.z1_0 * p1V R (aaR R 3) - R6.z1_1 * p1V R (aa R 2)) := by
  rw [vd_neg, vd_add, vd_add, D.inf.wFirst.dh₀, vd_mul_m1 R R6.z0_0_spec.mem, R6.dz0_0, p1V_d, dp_pA,
    vd_mul_rcl R R6.z0_1_spec.mem (VClosed0.ofC0 (c0_aa R 2)).closed, R6.dz0_1]
  simp only [p1LabelBoundary, sw2, p1V_sub, p1V_mul, add_mul, sub_mul, mul_add, mul_sub, mul_assoc]; abel

lemma b2Diff4_dx1 : (vAlg R).d (D.inf.u.h₁ - R6.z1_0 * p1V R (abR R 3) - R6.z1_1 * p1V R (ab R 2)) = 0 := by
  rw [vd_sub, vd_sub, D.inf.u.dh₁, vd_mul0_cl R R6.z1_0_spec.mem R6.dz1_0, p1V_d, dp_pA,
    vd_mul_rcl R R6.z1_1_spec.mem (VClosed0.ofC0 (c0_ab R 2)).closed, R6.dz1_1]
  simp only [p1LabelBoundary, u2, p1V_mul, sub_mul, mul_assoc]; abel

lemma b2Diff4_dx0 : (vAlg R).d (-(D.inf.u.h₀ + R6.z0_0 * p1V R (abR R 3) + R6.z0_1 * p1V R (ab R 2))) =
    p1V R (xP R) * (D.inf.u.h₁ - R6.z1_0 * p1V R (abR R 3) - R6.z1_1 * p1V R (ab R 2)) := by
  rw [vd_neg, vd_add, vd_add, D.inf.u.dh₀, vd_mul_m1 R R6.z0_0_spec.mem, R6.dz0_0, p1V_d, dp_pA,
    vd_mul_rcl R R6.z0_1_spec.mem (VClosed0.ofC0 (c0_ab R 2)).closed, R6.dz0_1]
  simp only [p1LabelBoundary, su2, p1V_sub, p1V_mul, add_mul, sub_mul, mul_add, mul_sub, mul_assoc]; abel

lemma c3Diff4_dx1 : (vAlg R).d ((hc3Null R D.inf.p0).h₁ - R6.z1_0 * p1V R (acR R 4) - R6.z1_1 * p1V R (ac R 3)) = 0 := by
  rw [vd_sub, vd_sub, (hc3Null R D.inf.p0).dh₁, vd_mul0_cl R R6.z1_0_spec.mem R6.dz1_0, p1V_d, dp_pA,
    vd_mul_rcl R R6.z1_1_spec.mem (VClosed0.ofC0 (c0_ac R 3)).closed, R6.dz1_1]
  simp only [p1LabelBoundary, c3i, p1V_mul, sub_mul, mul_assoc]; abel

lemma c3Diff4_dx0 : (vAlg R).d (-((hc3Null R D.inf.p0).h₀ + R6.z0_0 * p1V R (acR R 4) + R6.z0_1 * p1V R (ac R 3))) =
    p1V R (xP R) * ((hc3Null R D.inf.p0).h₁ - R6.z1_0 * p1V R (acR R 4) - R6.z1_1 * p1V R (ac R 3)) := by
  rw [vd_neg, vd_add, vd_add, (hc3Null R D.inf.p0).dh₀, vd_mul_m1 R R6.z0_0_spec.mem, R6.dz0_0, p1V_d, dp_pA,
    vd_mul_rcl R R6.z0_1_spec.mem (VClosed0.ofC0 (c0_ac R 3)).closed, R6.dz0_1]
  simp only [p1LabelBoundary, sc3i, p1V_sub, p1V_mul, add_mul, sub_mul, mul_add, mul_sub, mul_assoc]; abel

def a2Diff5' := (a2Diff5 R D I U R6).congr rfl (neg_mul _ _).symm
def b2Diff5' := R6.b2_diff.congr rfl (neg_mul _ _).symm
def c3Diff5' := (c3Diff5 R D I U R6).congr rfl (neg_mul _ _).symm

def a2Diff4 := (a2Diff5' R D I U R6).cancelT (a2Diff4_x1_spec R D I U R6) (a2Diff4_x0_spec R D I U R6)
  (a2Diff4_dx1 R D I U R6) (a2Diff4_dx0 R D I U R6)

def b2Diff4 := (b2Diff5' R D I U R6).cancelT (b2Diff4_x1_spec R D I U R6) (b2Diff4_x0_spec R D I U R6)
  (b2Diff4_dx1 R D I U R6) (b2Diff4_dx0 R D I U R6)

def c3Diff4 := (c3Diff5' R D I U R6).cancelT (c3Diff4_x1_spec R D I U R6) (c3Diff4_x0_spec R D I U R6)
  (c3Diff4_dx1 R D I U R6) (c3Diff4_dx0 R D I U R6)

/-- Degree-`0` chain map `eIota01 : P₁ → R̃(-1)₀` (`(predIota01 .p0, predIota00 .p0, 0)`). -/
def eIota01 (p : PredRm1Idx) : (vAlg R).A :=
  match p with
  | .r0x r => pVal R (predIota01 R D I) .p0 r.1
  | .r0y r => pVal R (predIota00 R D I) .p0 r.1
  | .r0r _ => 0

lemma eIota01_spec (p : PredRm1Idx) : VSpec R 1 p.base p.deg (eIota01 R D I p) := by
  cases p with
  | r0x r =>
    exact ⟨((predIota01 R D I).cut .p0 r.1).1, ((predIota01 R D I).cut .p0 r.1).2,
      by have := predIota01_mem R D I .p0 r.1
         change pVal R (predIota01 R D I) .p0 r.1 ∈ (vAlg R).grading (0 + r.1.deg - 0) at this
         rwa [show 0 + r.1.deg - 0 = r.1.deg by omega] at this⟩
  | r0y r => exact iotaDiff00_phi_spec R D I r
  | r0r _ => exact VSpec.zero

lemma eIota01_d (q : PredRm1Idx) :
    (vAlg R).d (eIota01 R D I q) = ∑ p : PredRm1Idx, eIota01 R D I p * predRm1Delta R D p q := by
  rw [sum_predRm1Idx]
  cases q with
  | r0x r =>
    simp only [eIota01, predRm1Delta, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
    have h := congrArg (fun M ↦ pVal R M .p0 r.1) (pD_predIota01 R D I)
    change TwistEnd.val (p1PredData R D) (TwistEnd.dLin (p1PredData R D) (predIota01 R D I)) .p0 r.1 = 0 at h
    rw [TwistEnd.val_dLin_homog (p1PredData R D) (predIota01_mem R D I) .p0 r.1,
      show sgn (p1PredData R D) .p0 = 1 from rfl, np0_r6a, one_zsmul] at h
    have hL0 : ∑ q : PredIdx, (p1PredData R D).δ .p0 q * TwistEnd.val (p1PredData R D) (predIota01 R D I) q r.1 = 0 :=
      Finset.sum_eq_zero fun q _ ↦ by rw [show (p1PredData R D).δ .p0 q = 0 from by cases q <;> rfl, zero_mul]
    have hR0 : ∑ s : R0Idx, pVal R (predIota01 R D I) .p0 s.1 * p1PredDelta R D s.1 r.1 =
        ∑ s : PredIdx, pVal R (predIota01 R D I) .p0 s * p1PredDelta R D s r.1 :=
      (sum_subtype_of_zero (fun s : PredIdx ↦ s.vert = 2)
        (fun s ↦ pVal R (predIota01 R D I) .p0 s * p1PredDelta R D s r.1) fun s hs ↦ by
          rw [p1PredDelta_vert R D s r.1 (r.2.symm ▸ hs), mul_zero]).symm
    rw [hL0, zero_add, one_zsmul] at h; rw [hR0]; exact sub_eq_zero.mp h
  | r0y r =>
    simp only [eIota01, predRm1Delta, mul_zero, zero_mul, Finset.sum_const_zero, zero_add, add_zero]
    exact iotaDiff00_phi_d R D I r
  | r0r s =>
    simp only [eIota01, predRm1Delta, vd_zero, mul_neg, zero_mul, Finset.sum_neg_distrib,
      Finset.sum_const_zero, add_zero]
    have h := congrArg (fun M ↦ pVal R M .p0 s.1) (pD_predIotaR0 R D I)
    rw [predIotaR0, pD_zero, pVal_sub] at h
    change (0 : (vAlg R).A) = _ at h
    have h1 : pVal R (predIota00 R D I * predXR R D) .p0 s.1 =
        ∑ r : R0Idx, pVal R (predIota00 R D I) .p0 r.1 * pVal R (predXR R D) r.1 s.1 :=
      sum_subtype_of_zero (fun r : PredIdx ↦ r.vert = 2)
        (fun r ↦ pVal R (predIota00 R D I) .p0 r * pVal R (predXR R D) r s.1) fun r hr ↦ by
        rw [pVal_predXR_cut R r s.1 (Or.inl hr), mul_zero]
    have h2 : pVal R (predIota01 R D I * predYR R D) .p0 s.1 =
        ∑ r : R0Idx, pVal R (predIota01 R D I) .p0 r.1 * pVal R (predYR R D) r.1 s.1 :=
      sum_subtype_of_zero (fun r : PredIdx ↦ r.vert = 2)
        (fun r ↦ pVal R (predIota01 R D I) .p0 r * pVal R (predYR R D) r s.1) fun r hr ↦ by
        rw [pVal_predYR_cut R r s.1 (Or.inl hr), mul_zero]
    rw [h1, h2] at h; rw [neg_zero, add_zero]
    exact (fun {G : Type} [AddCommGroup G] {a b : G} (h' : 0 = a - b) ↦
      (eq_of_sub_eq_zero (by rw [show (0 : G) - (b + -a) = a - b by abel, ← h']) : 0 = b + -a)) h

def iotaDiff01Extra (a : Fin 17) : (vAlg R).A :=
  match a.1 with
  | 6 => -(a2Diff4 R D I U R6).h₁
  | 10 => -(b2Diff4 R D I U R6).h₁
  | 15 => -(c3Diff4 R D I U R6).h₁
  | _ => 0

def iotaDiff01Beta (a : Fin 17) : (vAlg R).A :=
  match a.1 with
  | 0 => R6.z1_0
  | 1 => iotaDiff00 R D I U R6
  | 2 => -(iotaDiff1 R D I + R6.z1_1)
  | 16 => iotaDiff00Row R D I U R6 11 * p1V R (xQ R) - iotaDiff1Row R D I 11 * p1V R (yQ R) +
      (∑ c : Fin 12, iotaDiff1Row R D I c * p1V R (tri2Corr16 R c.1)) - R6.r2_diff.w₁ -
      cancelT_m1_dp1 R (a2Diff5' R D I U R6) * p1V R (aq0 R 2 * yQ R) -
      cancelT_m1_dp1 R (b2Diff5' R D I U R6) * p1V R (aq1 R 2 * yQ R) +
      cancelT_m1_dp1 R (c3Diff5' R D I U R6) * p1V R (aV R 3 * yQ R)
  | k =>
      (if hm : 1 ≤ tri2In1Map k ∧ tri2In1Map k ≤ 10 then
        -iotaDiff00Row R D I U R6 ⟨tri2In1Map k, by omega⟩ else 0) +
      (if hn : 1 ≤ tri2In2Map k ∧ tri2In2Map k ≤ 10 then
        iotaDiff1Row R D I ⟨tri2In2Map k, by omega⟩ else 0) +
      iotaDiff01Extra R D I U R6 a

def iotaDiff01Cocycle (_ : Unit) (a : Fin 17) : (vAlg R).A :=
  (∑ p : PredRm1Idx, eIota01 R D I p * predJ0Row R D p a) - iotaDiff01Beta R D I U R6 a

/-- Explicit `Tri2_1` homotopy rows comparing `eIota01 * (j₀, jY, jX)` to `(z1_0, -iotaDiff00, iotaDiff1 + z1_1)`. -/
def iotaDiff01Row (b : Fin 17) : (vAlg R).A :=
  -drinRowContract R (.inl 8) (iotaDiff01Cocycle R D I U R6) PUnit.unit b

def iotaDiff01 : (vAlg R).A := iotaDiff01Row R D I U R6 0
def iotaDiff01Y : (vAlg R).A := iotaDiff01Row R D I U R6 1
def iotaDiff01X : (vAlg R).A := iotaDiff01Row R D I U R6 2

private lemma iotaDiff00Row_mid_spec (c : Fin 12) (h1 : 1 ≤ c.1) (h2 : c.1 ≤ 10) :
    VSpec R 1 4 (-2) (iotaDiff00Row R D I U R6 c) := by
  have hs := iotaDiff00Row_spec R D I U R6 c
  have hv : p1VV R (.inl 7) c = 4 := by
    change (if c.1 = 0 then 3 else if c.1 = 11 then 6 else 4) = 4
    simp [show c.1 ≠ 0 by omega, show c.1 ≠ 11 by omega]
  have hd : p1VDeg R (.inl 7) c = 0 := by
    change (if c.1 = 0 then 1 else if c.1 = 11 then -1 else 0) = 0
    simp [show c.1 ≠ 0 by omega, show c.1 ≠ 11 by omega]
  rw [hv, hd] at hs; exact hs.cast_deg (by ring)

private lemma iotaDiff1Row_mid_spec' (c : Fin 12) (h1 : 1 ≤ c.1) (h2 : c.1 ≤ 10) :
    VSpec R 1 4 (-2) (iotaDiff1Row R D I c) := by
  have hs := iotaDiff1Row_spec R D I c
  have hv : p1VV R (.inl 7) c = 4 := by
    change (if c.1 = 0 then 3 else if c.1 = 11 then 6 else 4) = 4
    simp [show c.1 ≠ 0 by omega, show c.1 ≠ 11 by omega]
  have hd : p1VDeg R (.inl 7) c = 0 := by
    change (if c.1 = 0 then 1 else if c.1 = 11 then -1 else 0) = 0
    simp [show c.1 ≠ 0 by omega, show c.1 ≠ 11 by omega]
  rw [hv, hd] at hs; exact hs.cast_deg (by ring)

private lemma iotaDiff01Extra_spec (a : Fin 17) : VSpec R 1 4 (-2) (iotaDiff01Extra R D I U R6 a) := by
  unfold iotaDiff01Extra
  rcases a with ⟨an, han⟩; dsimp only
  match an with
  | 6 => exact (a2Diff4 R D I U R6).h₁_spec.neg
  | 10 => exact (b2Diff4 R D I U R6).h₁_spec.neg
  | 15 => exact (c3Diff4 R D I U R6).h₁_spec.neg
  | 0 | 1 | 2 | 3 | 4 | 5 | 7 | 8 | 9 | 11 | 12 | 13 | 14 | 16 => exact VSpec.zero
  | n + 17 => omega

private lemma iotaDiff01Cocycle_spec (_ : Unit) (a : Fin 17) :
    VSpec R 1 (p1VV R (.inl 8) a) (-1 + p1VDeg R (.inl 8) a - (unitCol R 1).deg PUnit.unit)
      (iotaDiff01Cocycle R D I U R6 PUnit.unit a) := by
  refine (vspec_sum_r6 R fun p ↦ ((eIota01_spec R D I p).mul (predJ0Row_spec R D p a)).cast_deg (by dsimp only [unitCol]; ring)).sub ?_
  have hyk := iotaDiff00Row_mid_spec R D I U R6
  have hxk := iotaDiff1Row_mid_spec' R D I
  have hek := iotaDiff01Extra_spec R D I U R6
  rcases a with ⟨an, han⟩
  interval_cases an <;>
    dsimp only [iotaDiff01Beta, tri2In1Map, tri2In2Map, p1VV, p1VDeg, p1TestsV, p1TestsU, p1TestTri2_1,
      mkP1Test, unitCol]
  · exact R6.z1_0_spec.cast_deg (by omega)
  · exact (iotaDiff00_spec R D I U R6).cast_deg (by omega)
  · exact ((iotaDiff1_spec R D I).add R6.z1_1_spec).neg.cast_deg (by omega)
  · exact (((hyk 1 (by decide) (by decide)).neg.add VSpec.zero).add (hek 3)).cast_deg (by omega)
  · exact (((hyk 2 (by decide) (by decide)).neg.add (hxk 1 (by decide) (by decide))).add (hek 4)).cast_deg (by omega)
  · exact (((hyk 3 (by decide) (by decide)).neg.add (hxk 2 (by decide) (by decide))).add (hek 5)).cast_deg (by omega)
  · exact ((VSpec.zero.add (hxk 3 (by decide) (by decide))).add (hek 6)).cast_deg (by omega)
  · exact (((hyk 4 (by decide) (by decide)).neg.add VSpec.zero).add (hek 7)).cast_deg (by omega)
  · exact (((hyk 5 (by decide) (by decide)).neg.add (hxk 4 (by decide) (by decide))).add (hek 8)).cast_deg (by omega)
  · exact (((hyk 6 (by decide) (by decide)).neg.add (hxk 5 (by decide) (by decide))).add (hek 9)).cast_deg (by omega)
  · exact ((VSpec.zero.add (hxk 6 (by decide) (by decide))).add (hek 10)).cast_deg (by omega)
  · exact (((hyk 7 (by decide) (by decide)).neg.add VSpec.zero).add (hek 11)).cast_deg (by omega)
  · exact (((hyk 8 (by decide) (by decide)).neg.add (hxk 7 (by decide) (by decide))).add (hek 12)).cast_deg (by omega)
  · exact (((hyk 9 (by decide) (by decide)).neg.add (hxk 8 (by decide) (by decide))).add (hek 13)).cast_deg (by omega)
  · exact (((hyk 10 (by decide) (by decide)).neg.add (hxk 9 (by decide) (by decide))).add (hek 14)).cast_deg (by omega)
  · exact ((VSpec.zero.add (hxk 10 (by decide) (by decide))).add (hek 15)).cast_deg (by omega)
  · have hy11 : VSpec R 1 6 (-3) (iotaDiff00Row R D I U R6 11) := (iotaDiff00Row_spec R D I U R6 11).cast_deg (by change (-2 : ℤ) + -1 = -3; rfl)
    have hx11 : VSpec R 1 6 (-3) (iotaDiff1Row R D I 11) := (iotaDiff1Row_spec R D I 11).cast_deg (by change (-2 : ℤ) + -1 = -3; rfl)
    exact ((((((hy11.mul (VSpec.ofC0 (c0_xQ R))).sub (hx11.mul (VSpec.ofC0 (c0_yQ R)))).add
      (vspec_sum_r6 R fun c ↦ by
        rcases c with ⟨cn, hcn⟩
        by_cases hm : 1 ≤ cn ∧ cn ≤ 10
        · exact ((hxk ⟨cn, hcn⟩ hm.1 hm.2).mul (VSpec.ofHS (tri2Corr16_spec R cn))).cast_deg (by change (-2 : ℤ) + -1 = -3 + 0; rfl)
        · have hz : tri2Corr16 R cn = 0 := by interval_cases cn <;> first | rfl | omega
          rw [show (⟨cn, hcn⟩ : Fin 12).1 = cn from rfl, hz, p1V_zero, mul_zero]; exact VSpec.zero)).sub
      R6.r2_diff.w₁_spec).sub
      ((cancelT_m1_dp1_spec R (a2Diff4_x1_spec R D I U R6) (a2Diff5' R D I U R6)).mul (VSpec.ofC0 ((c0_aq0 R 2).mul (c0_yQ R))))).sub
      ((cancelT_m1_dp1_spec R (b2Diff4_x1_spec R D I U R6) (b2Diff5' R D I U R6)).mul (VSpec.ofC0 ((c0_aq1 R 2).mul (c0_yQ R)))) |>.add
      ((cancelT_m1_dp1_spec R (c3Diff4_x1_spec R D I U R6) (c3Diff5' R D I U R6)).mul (VSpec.ofC0 ((c0_aV R 3).mul (c0_yQ R))))).cast_deg (by omega)

private lemma predJ0Row_d_r6 (p : PredRm1Idx) (b : Fin 17) :
    (∑ q : PredRm1Idx, predRm1Delta R D p q * predJ0Row R D q b) +
      ((p.deg).negOnePow : ℤ) • (vAlg R).d (predJ0Row R D p b) =
      predJ0Cocycle R D p b - ∑ c : Fin 17, predJ0Row R D p c * p1V R (tri2_1Del R c b) := by
  have h := drinRowContract_eq (T := predRm1Data R D) (k := .inl 8) (q := 0)
    (predJ0Cocycle_spec R D) (predJ0Cocycle_d R D) p b
  rw [np0_r6a, one_zsmul] at h; exact eq_sub_of_add_eq' h.symm

set_option maxHeartbeats 2400000 in
private lemma iotaDiff01Cocycle_d (_ : Unit) (c : Fin 17) :
    (∑ j : PUnit, (unitCol R 1).δ PUnit.unit j * iotaDiff01Cocycle R D I U R6 j c) +
      (((unitCol R 1).deg PUnit.unit).negOnePow : ℤ) • (vAlg R).d (iotaDiff01Cocycle R D I U R6 PUnit.unit c) =
      ((-1 : ℤ).negOnePow : ℤ) • ∑ a : Fin 17, iotaDiff01Cocycle R D I U R6 PUnit.unit a *
        p1VDrinDelta R (.inl 8) a c := by
  let ψ0 : Fin 17 → (vAlg R).A := fun a ↦ ∑ p : PredRm1Idx, eIota01 R D I p * predJ0Row R D p a
  have hdψ0 : (vAlg R).d (ψ0 c) =
      (∑ p : PredRm1Idx, eIota01 R D I p * predJ0Cocycle R D p c) -
        ∑ a : Fin 17, ψ0 a * p1V R (tri2_1Del R a c) := by
    dsimp only [ψ0]; rw [map_sum]
    have hstep : ∀ p : PredRm1Idx, (vAlg R).d (eIota01 R D I p * predJ0Row R D p c) =
        (∑ q : PredRm1Idx, eIota01 R D I q * predRm1Delta R D q p * predJ0Row R D p c) +
          eIota01 R D I p * (((p.deg).negOnePow : ℤ) • (vAlg R).d (predJ0Row R D p c)) := fun p ↦ by
      rw [DGA.leibniz_left (vAlg R) (eIota01_spec R D I p).mem, eIota01_d R D I p, Finset.sum_mul, ← mul_smul_comm]
    simp_rw [hstep, Finset.sum_add_distrib]; rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_add_distrib, ← mul_add,
      predJ0Row_d_r6 R D, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1; rw [Finset.sum_comm]; simp_rw [Finset.sum_mul, mul_assoc]
  have hL : (∑ j : PUnit, (unitCol R 1).δ PUnit.unit j * iotaDiff01Cocycle R D I U R6 j c) +
      (((unitCol R 1).deg PUnit.unit).negOnePow : ℤ) • (vAlg R).d (iotaDiff01Cocycle R D I U R6 PUnit.unit c) =
      (vAlg R).d (ψ0 c) - (vAlg R).d (iotaDiff01Beta R D I U R6 c) := by
    simp only [unitCol, zero_mul, Finset.sum_const_zero, zero_add, np0_r6a, one_zsmul]
    exact vd_sub R (ψ0 c) (iotaDiff01Beta R D I U R6 c)
  have hR : ((-1 : ℤ).negOnePow : ℤ) • ∑ a : Fin 17, iotaDiff01Cocycle R D I U R6 PUnit.unit a *
      p1VDrinDelta R (.inl 8) a c =
      (∑ a : Fin 17, iotaDiff01Beta R D I U R6 a * p1V R (tri2_1Del R a c)) -
        ∑ a : Fin 17, ψ0 a * p1V R (tri2_1Del R a c) := by
    rw [npm1_r6a, neg_one_zsmul]
    change -(∑ a : Fin 17, (ψ0 a - iotaDiff01Beta R D I U R6 a) * p1V R (tri2_1Del R a c)) = _
    simp only [sub_mul, Finset.sum_sub_distrib, neg_sub]
  rw [hL, hdψ0, hR]
  suffices hβ : (vAlg R).d (iotaDiff01Beta R D I U R6 c) =
      (∑ p : PredRm1Idx, eIota01 R D I p * predJ0Cocycle R D p c) -
        ∑ a : Fin 17, iotaDiff01Beta R D I U R6 a * p1V R (tri2_1Del R a c) by rw [hβ]; abel
  let hy := iotaDiff00Row R D I U R6
  let hx := iotaDiff1Row R D I
  have hsum12 : ∀ g : Fin 12 → (vAlg R).A,
      ∑ a : Fin 12, g a = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 + g 10 + g 11 :=
    fun g ↦ by simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]; rfl
  have hsum17 : ∀ g : Fin 17 → (vAlg R).A,
      ∑ a : Fin 17, g a = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 + g 10 +
        g 11 + g 12 + g 13 + g 14 + g 15 + g 16 :=
    fun g ↦ by simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]; rfl
  have hdel_mid : ∀ (f : Fin 12 → (vAlg R).A) (m : Fin 12), 1 ≤ m.1 → m.1 ≤ 10 →
      ∑ a : Fin 12, f a * p1V R (tri2_0Del R a m) = f 0 * p1V R (tri2_0In R m.1) := fun f m _ h2 ↦ by
    rw [Finset.sum_eq_single 0 (fun a _ ha ↦ by
      rw [show tri2_0Del R a m = 0 by change (if a.1 = 0 ∧ m.1 = 11 then _ else if a.1 = 0 then _ else if m.1 = 11 then _ else 0) = 0; simp [show a.1 ≠ 0 from fun h' ↦ ha (Fin.ext h'), show m.1 ≠ 11 by omega], p1V_zero, mul_zero]) (by simp)]
    congr 2; change (if 0 = 0 ∧ m.1 = 11 then _ else if 0 = 0 then tri2_0In R m.1 else _) = _; simp [show m.1 ≠ 11 by omega]
  have hdy : ∀ m : Fin 12, 1 ≤ m.1 → m.1 ≤ 10 →
      (vAlg R).d (hy m) = (∑ r : R0Idx, pVal R (predIota00 R D I) .p0 r.1 * predJ1Row R r m) -
        iotaDiff00E R D I U R6 m + iotaDiff00 R D I U R6 * p1V R (tri2_0In R m.1) := fun m h1 h2 ↦ by
    have h := iotaDiff00Row_d R D I U R6 m; rw [hdel_mid hy m h1 h2] at h
    have hb : iotaDiff00Beta R D I U R6 m = iotaDiff00E R D I U R6 m := by dsimp only [iotaDiff00Beta]; split <;> first | omega | rfl
    simpa only [iotaDiff00Cocycle, hb, hy, iotaDiff00] using h
  have hdx : ∀ m : Fin 12, 1 ≤ m.1 → m.1 ≤ 10 →
      (vAlg R).d (hx m) = (∑ r : R0Idx, pVal R (predIota01 R D I) .p0 r.1 * predJ1Row R r m) -
        iotaDiff1E R D PUnit.unit m + iotaDiff1 R D I * p1V R (tri2_0In R m.1) := fun m h1 h2 ↦ by
    have h := iotaDiff1Row_d R D I m; rw [hdel_mid hx m h1 h2] at h
    have hm11 : m.1 ≠ 11 := by omega
    simpa only [tri2_0DiffCocycle, show m.1 ≠ 0 by omega, hm11, ↓reduceIte, hx, iotaDiff1] using h
  have hmid : ∀ (k : Fin 17), 3 ≤ k.1 → k.1 ≤ 15 →
      (vAlg R).d (iotaDiff01Extra R D I U R6 k) =
        (if h2 : 1 ≤ tri2In2Map k.1 ∧ tri2In2Map k.1 ≤ 10 then iotaDiff1E R D PUnit.unit ⟨tri2In2Map k.1, by omega⟩ else 0) -
        (if h1 : 1 ≤ tri2In1Map k.1 ∧ tri2In1Map k.1 ≤ 10 then iotaDiff00E R D I U R6 ⟨tri2In1Map k.1, by omega⟩ else 0) -
        R6.z1_0 * p1V R (tri2_1In0 R k.1) + R6.z1_1 * p1V R (tri2_1In2 R k.1) →
      (vAlg R).d (iotaDiff01Beta R D I U R6 k) =
        (∑ p : PredRm1Idx, eIota01 R D I p * predJ0Cocycle R D p k) -
          ∑ a : Fin 17, iotaDiff01Beta R D I U R6 a * p1V R (tri2_1Del R a k) := fun k h1 h2 hek ↦ by
    have hf17 : (0 : Fin 17).1 = 0 ∧ (1 : Fin 17).1 = 1 ∧ (2 : Fin 17).1 = 2 ∧ (3 : Fin 17).1 = 3 ∧
        (4 : Fin 17).1 = 4 ∧ (5 : Fin 17).1 = 5 ∧ (6 : Fin 17).1 = 6 ∧ (7 : Fin 17).1 = 7 ∧
        (8 : Fin 17).1 = 8 ∧ (9 : Fin 17).1 = 9 ∧ (10 : Fin 17).1 = 10 ∧ (11 : Fin 17).1 = 11 ∧
        (12 : Fin 17).1 = 12 ∧ (13 : Fin 17).1 = 13 ∧ (14 : Fin 17).1 = 14 ∧ (15 : Fin 17).1 = 15 ∧
        (16 : Fin 17).1 = 16 := by decide
    have hRk : ∑ a : Fin 17, iotaDiff01Beta R D I U R6 a * p1V R (tri2_1Del R a k) =
        R6.z1_0 * p1V R (tri2_1In0 R k.1) + iotaDiff00 R D I U R6 * p1V R (tri2_1In1 R k.1) -
        (iotaDiff1 R D I + R6.z1_1) * p1V R (tri2_1In2 R k.1) := by
      rw [hsum17]; rcases k with ⟨kn, hkn⟩; simp only [Fin.val_mk] at h1 h2 ⊢
      simp only [iotaDiff01Beta, tri2_1Del, hf17, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk,
        h1, h2, show kn ≠ 0 by omega, show kn ≠ 1 by omega,
        show kn ≠ 2 by omega, show kn ≠ 16 by omega, Nat.reduceEqDiff, Nat.reduceLeDiff,
        and_self, true_and, and_true, and_false, false_and, ↓reduceIte,
        p1V_zero, p1V_neg, mul_zero, mul_neg, add_zero, zero_add, neg_mul, sub_eq_add_neg]
    rw [hRk]
    have hf12 : (0 : Fin 12).1 = 0 ∧ (1 : Fin 12).1 = 1 ∧ (2 : Fin 12).1 = 2 ∧ (3 : Fin 12).1 = 3 ∧
        (4 : Fin 12).1 = 4 ∧ (5 : Fin 12).1 = 5 ∧ (6 : Fin 12).1 = 6 ∧ (7 : Fin 12).1 = 7 ∧
        (8 : Fin 12).1 = 8 ∧ (9 : Fin 12).1 = 9 ∧ (10 : Fin 12).1 = 10 ∧ (11 : Fin 12).1 = 11 := by decide
    have hdy' : ∀ (m : Fin 12) (h1 : 1 ≤ m.1) (h2 : m.1 ≤ 10), (vAlg R).d (iotaDiff00Row R D I U R6 m) =
        (∑ r : R0Idx, pVal R (predIota00 R D I) .p0 r.1 * predJ1Row R r m) -
          iotaDiff00E R D I U R6 m + iotaDiff00 R D I U R6 * p1V R (tri2_0In R m.1) := hdy
    have hdx' : ∀ (m : Fin 12) (h1 : 1 ≤ m.1) (h2 : m.1 ≤ 10), (vAlg R).d (iotaDiff1Row R D I m) =
        (∑ r : R0Idx, pVal R (predIota01 R D I) .p0 r.1 * predJ1Row R r m) -
          iotaDiff1E R D PUnit.unit m + iotaDiff1 R D I * p1V R (tri2_0In R m.1) := hdx
    rcases k with ⟨kn, hkn⟩; simp only [Fin.val_mk] at h1 h2 hek ⊢
    interval_cases kn <;>
      (simp only [iotaDiff01Beta, tri2In1Map, tri2In2Map, ↓reduceDIte, Nat.reduceLeDiff, and_self, and_false, false_and, Fin.val_mk] at hek ⊢
       rw [vd_add, vd_add, hek]
       simp only [vd_neg, vd_zero, hf12, Fin.val_mk, Fin.mk_one,
         show (⟨2, by omega⟩ : Fin 12) = 2 from rfl, show (⟨3, by omega⟩ : Fin 12) = 3 from rfl,
         show (⟨4, by omega⟩ : Fin 12) = 4 from rfl, show (⟨5, by omega⟩ : Fin 12) = 5 from rfl,
         show (⟨6, by omega⟩ : Fin 12) = 6 from rfl, show (⟨7, by omega⟩ : Fin 12) = 7 from rfl,
         show (⟨8, by omega⟩ : Fin 12) = 8 from rfl, show (⟨9, by omega⟩ : Fin 12) = 9 from rfl,
         show (⟨10, by omega⟩ : Fin 12) = 10 from rfl,
         hdy' 1 (by decide) (by decide), hdy' 2 (by decide) (by decide), hdy' 3 (by decide) (by decide),
         hdy' 4 (by decide) (by decide), hdy' 5 (by decide) (by decide), hdy' 6 (by decide) (by decide),
         hdy' 7 (by decide) (by decide), hdy' 8 (by decide) (by decide), hdy' 9 (by decide) (by decide),
         hdy' 10 (by decide) (by decide),
         hdx' 1 (by decide) (by decide), hdx' 2 (by decide) (by decide), hdx' 3 (by decide) (by decide),
         hdx' 4 (by decide) (by decide), hdx' 5 (by decide) (by decide), hdx' 6 (by decide) (by decide),
         hdx' 7 (by decide) (by decide), hdx' 8 (by decide) (by decide), hdx' 9 (by decide) (by decide),
         hdx' 10 (by decide) (by decide),
         sum_predRm1Idx, eIota01, predJ0Cocycle, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
         mul_neg, Finset.sum_neg_distrib, tri2_1In1, tri2_1In2, tri2_0In, p1V_zero, mul_zero,
         add_mul, sub_mul, neg_mul, neg_add, neg_sub, neg_neg] <;> abel)
  have hf17 : (0 : Fin 17).1 = 0 ∧ (1 : Fin 17).1 = 1 ∧ (2 : Fin 17).1 = 2 ∧ (3 : Fin 17).1 = 3 ∧
      (4 : Fin 17).1 = 4 ∧ (5 : Fin 17).1 = 5 ∧ (6 : Fin 17).1 = 6 ∧ (7 : Fin 17).1 = 7 ∧
      (8 : Fin 17).1 = 8 ∧ (9 : Fin 17).1 = 9 ∧ (10 : Fin 17).1 = 10 ∧ (11 : Fin 17).1 = 11 ∧
      (12 : Fin 17).1 = 12 ∧ (13 : Fin 17).1 = 13 ∧ (14 : Fin 17).1 = 14 ∧ (15 : Fin 17).1 = 15 ∧
      (16 : Fin 17).1 = 16 := by decide
  rcases c with ⟨cn, hcn⟩
  interval_cases cn
  · simp only [iotaDiff01Beta, R6.dz1_0, sum_predRm1Idx, eIota01, predJ0Cocycle, hsum17, tri2_1Del, hf17,
      Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk,
      Nat.reduceEqDiff, Nat.reduceLeDiff, true_and, and_false, false_and, ↓reduceIte, p1V_zero, mul_zero, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add, sub_self]
  · rw [Fin.mk_one, show iotaDiff01Beta R D I U R6 1 = iotaDiff00 R D I U R6 from rfl, iotaDiff00_d, sum_predRm1Idx, hsum17]
    simp only [iotaDiff01Beta, eIota01, predJ0Cocycle, tri2_1Del, hf17, Fin.isValue, Fin.val_zero, Fin.val_one,
      Fin.val_two, Fin.val_mk, Nat.reduceEqDiff, Nat.reduceLeDiff, true_and, and_self, and_false, false_and,
      ↓reduceIte, p1V_zero, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  · rw [show (⟨2, hcn⟩ : Fin 17) = 2 from rfl, show iotaDiff01Beta R D I U R6 2 = -(iotaDiff1 R D I + R6.z1_1) from rfl, vd_neg, vd_add,
      iotaDiff1_d, R6.dz1_1, sum_predRm1Idx, hsum17]
    simp only [iotaDiff01Beta, eIota01, predJ0Cocycle, tri2_1Del, hf17, Fin.isValue, Fin.val_zero, Fin.val_one,
      Fin.val_two, Fin.val_mk, Nat.reduceEqDiff, Nat.reduceLeDiff, true_and, and_self, and_false, false_and,
      ↓reduceIte, p1V_zero, p1V_neg, mul_zero, zero_mul, mul_neg, Finset.sum_neg_distrib,
      Finset.sum_const_zero, add_zero, zero_add]; abel
  · exact hmid 3 (by decide) (by decide) (by simp only [hf17, iotaDiff01Extra, tri2In1Map, tri2In2Map, iotaDiff00E, iotaDiff1E, tri2_1In0, tri2_1In2, vd_zero, p1V_zero, mul_zero, ↓reduceDIte, Nat.reduceLeDiff, and_self, and_false, false_and]; abel)
  · exact hmid 4 (by decide) (by decide) (by simp only [hf17, iotaDiff01Extra, tri2In1Map, tri2In2Map, iotaDiff00E, iotaDiff1E, tri2_1In0, tri2_1In2, vd_zero, p1V_neg, mul_neg, ↓reduceDIte, Nat.reduceLeDiff, and_self]; abel)
  · exact hmid 5 (by decide) (by decide) (by simp only [hf17, iotaDiff01Extra, tri2In1Map, tri2In2Map, iotaDiff00E, iotaDiff1E, tri2_1In0, tri2_1In2, vd_zero, p1V_neg, mul_neg, ↓reduceDIte, Nat.reduceLeDiff, and_self]; abel)
  · exact hmid 6 (by decide) (by decide) (by simp only [hf17, iotaDiff01Extra, tri2In1Map, tri2In2Map, iotaDiff00E, iotaDiff1E, tri2_1In0, tri2_1In2, vd_neg, (a2Diff4 R D I U R6).dh₁, p1V_neg, mul_neg, ↓reduceDIte, Nat.reduceLeDiff, and_self, and_false, false_and]; abel)
  · exact hmid 7 (by decide) (by decide) (by simp only [hf17, iotaDiff01Extra, tri2In1Map, tri2In2Map, iotaDiff00E, iotaDiff1E, tri2_1In0, tri2_1In2, vd_zero, p1V_zero, mul_zero, ↓reduceDIte, Nat.reduceLeDiff, and_self, and_false, false_and]; abel)
  · exact hmid 8 (by decide) (by decide) (by simp only [hf17, iotaDiff01Extra, tri2In1Map, tri2In2Map, iotaDiff00E, iotaDiff1E, tri2_1In0, tri2_1In2, vd_zero, p1V_neg, mul_neg, ↓reduceDIte, Nat.reduceLeDiff, and_self]; abel)
  · exact hmid 9 (by decide) (by decide) (by simp only [hf17, iotaDiff01Extra, tri2In1Map, tri2In2Map, iotaDiff00E, iotaDiff1E, tri2_1In0, tri2_1In2, vd_zero, p1V_neg, mul_neg, ↓reduceDIte, Nat.reduceLeDiff, and_self]; abel)
  · exact hmid 10 (by decide) (by decide) (by simp only [hf17, iotaDiff01Extra, tri2In1Map, tri2In2Map, iotaDiff00E, iotaDiff1E, tri2_1In0, tri2_1In2, vd_neg, (b2Diff4 R D I U R6).dh₁, p1V_neg, mul_neg, ↓reduceDIte, Nat.reduceLeDiff, and_self, and_false, false_and]; abel)
  · exact hmid 11 (by decide) (by decide) (by simp only [hf17, iotaDiff01Extra, tri2In1Map, tri2In2Map, iotaDiff00E, iotaDiff1E, tri2_1In0, tri2_1In2, vd_zero, p1V_zero, mul_zero, ↓reduceDIte, Nat.reduceLeDiff, and_self, and_false, false_and]; abel)
  · exact hmid 12 (by decide) (by decide) (by simp only [hf17, iotaDiff01Extra, tri2In1Map, tri2In2Map, iotaDiff00E, iotaDiff1E, tri2_1In0, tri2_1In2, vd_zero, p1V_neg, mul_neg, ↓reduceDIte, Nat.reduceLeDiff, and_self]; abel)
  · exact hmid 13 (by decide) (by decide) (by simp only [hf17, iotaDiff01Extra, tri2In1Map, tri2In2Map, iotaDiff00E, iotaDiff1E, tri2_1In0, tri2_1In2, vd_zero, p1V_neg, mul_neg, ↓reduceDIte, Nat.reduceLeDiff, and_self]; abel)
  · exact hmid 14 (by decide) (by decide) (by simp only [hf17, iotaDiff01Extra, tri2In1Map, tri2In2Map, iotaDiff00E, iotaDiff1E, tri2_1In0, tri2_1In2, vd_zero, p1V_neg, mul_neg, ↓reduceDIte, Nat.reduceLeDiff, and_self]; abel)
  · exact hmid 15 (by decide) (by decide) (by simp only [hf17, iotaDiff01Extra, tri2In1Map, tri2In2Map, iotaDiff00E, iotaDiff1E, tri2_1In0, tri2_1In2, vd_neg, (c3Diff4 R D I U R6).dh₁, p1V_neg, mul_neg, ↓reduceDIte, Nat.reduceLeDiff, and_self, and_false, false_and]; abel)
  · -- `cn = 16`
    have hdel11 : ∀ f : Fin 12 → (vAlg R).A,
        ∑ m : Fin 12, f m * p1V R (tri2_0Del R m 11) =
          f 0 * p1V R (ar2 R) + ∑ m : Fin 12, f m * (if 1 ≤ m.1 ∧ m.1 ≤ 10 then p1V R (tri2_0Out R m.1) else 0) := fun f ↦ by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ (f := fun m : Fin 12 ↦ f m * (if 1 ≤ m.1 ∧ m.1 ≤ 10 then p1V R (tri2_0Out R m.1) else 0)),
        ite_eq_right (by decide), mul_zero, zero_add]
      congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_; congr 1
      by_cases hm11 : m.succ.1 = 11
      · rw [ite_eq_right (by omega), show tri2_0Del R m.succ 11 = 0 by
          simp only [tri2_0Del, p1TestTri2_0, mkP1Test, hm11, tri2_0Out, Fin.val_mk, Nat.reduceEqDiff, false_and, and_false, ↓reduceIte, show (11 : Fin 12).1 = 11 from rfl], p1V_zero]
      · rw [ite_eq_left (by simp only [Fin.val_succ] at hm11 ⊢; omega)]
        congr 1
    have hdy11 : (vAlg R).d (hy 11) =
        (∑ r : R0Idx, pVal R (predIota00 R D I) .p0 r.1 * predJ1Row R r 11) - iotaDiff00K11 R D I U R6 +
          iotaDiff00 R D I U R6 * p1V R (ar2 R) +
          ∑ m : Fin 12, hy m * (if 1 ≤ m.1 ∧ m.1 ≤ 10 then p1V R (tri2_0Out R m.1) else 0) := by
      have h := iotaDiff00Row_d R D I U R6 11; rw [hdel11] at h; simpa only [iotaDiff00Cocycle, iotaDiff00Beta, show (11 : Fin 12).1 = 11 from rfl, hy, iotaDiff00, add_assoc] using h
    have hdx11 : (vAlg R).d (hx 11) =
        (∑ r : R0Idx, pVal R (predIota01 R D I) .p0 r.1 * predJ1Row R r 11) +
          iotaDiff1 R D I * p1V R (ar2 R) +
          ∑ m : Fin 12, hx m * (if 1 ≤ m.1 ∧ m.1 ≤ 10 then p1V R (tri2_0Out R m.1) else 0) := by
      have h := iotaDiff1Row_d R D I 11; rw [hdel11] at h
      simpa only [tri2_0DiffCocycle, show (11 : Fin 12).1 = 11 from rfl, Nat.reduceEqDiff, ↓reduceIte, sub_zero, hx, iotaDiff1, add_assoc] using h
    have hqr1 : ∑ r : R0Idx, pVal R (predIota01 R D I) .p0 r.1 * (if r.1 = .r0qr 1 then -eV R 7 else 0) = -ioR1 R D I := by
      rw [sum_r0Idx_single ⟨.r0qr 1, rfl⟩ _ fun r hr ↦ by rw [ite_eq_right hr, mul_zero], ite_eq_left rfl, mul_neg]
      have h' := pVal_predIota01_r0 R D I ⟨.r0qr 1, rfl⟩
      simp only at h'; rw [h', mul_assoc, eV_idem]
      have hio : VSpec R 1 7 (-2) (ioR1 R D I) := by
        unfold ioR1
        exact ((((I.r2I.w₁_spec.neg.sub (D.inf.wSecond.h₁_spec.mul (VSpec.ofHS ((c0_t R).spec.mul (HasSpec.ofLabel R (.qR 0 1) rfl))))).sub
          (D.zero.u.h₁_spec.mul (VSpec.ofHS ((c0_t R).spec.mul (HasSpec.ofLabel R (.qR 1 0) rfl))))).add
          ((hc2Null R).h₁_spec.mul (VSpec.ofHS ((c0_t R).spec.mul (HasSpec.ofLabel R (.vzR 0 2) rfl))))).add
          ((cancelT_dp1_spec R (VSpec.ofC0 (c0_c2i R)) (hc2tNull R)).mul (VSpec.ofC0 ((c0_aV R 3).mul (c0_xQ R))))).add
          ((cancelT_dp1_spec R (VSpec.ofC0 (c0_c3i R)) (hc3tNull R D.inf.p0)).mul (VSpec.ofC0 ((c0_aV R 3).mul (c0_yQ R))))
      rw [hio.left, hio.right]
    have hterm : ∀ m : Fin 12, 1 ≤ m.1 → m.1 ≤ 10 →
        (vAlg R).d (hx m * p1V R (tri2Corr16 R m.1)) =
          (vAlg R).d (hx m) * p1V R (tri2Corr16 R m.1) + hx m * p1V R (dP1 R (tri2Corr16 R m.1)) := fun m h1 h2 ↦ by
      rw [DGA.leibniz_left (vAlg R) (iotaDiff1Row_mid_spec' R D I m h1 h2).mem,
        show ((-2 : ℤ).negOnePow : ℤ) = 1 from rfl, one_zsmul, p1V_d]
    have ha2_d := cancelT_m1_dp1_d R (a2Diff4_x1_spec R D I U R6) (a2Diff4_x0_spec R D I U R6)
      (a2Diff4_dx1 R D I U R6) (a2Diff4_dx0 R D I U R6) (a2Diff5' R D I U R6)
    have hb2_d := cancelT_m1_dp1_d R (b2Diff4_x1_spec R D I U R6) (b2Diff4_x0_spec R D I U R6)
      (b2Diff4_dx1 R D I U R6) (b2Diff4_dx0 R D I U R6) (b2Diff5' R D I U R6)
    have hc3_d := cancelT_m1_dp1_d R (c3Diff4_x1_spec R D I U R6) (c3Diff4_x0_spec R D I U R6)
      (c3Diff4_dx1 R D I U R6) (c3Diff4_dx0 R D I U R6) (c3Diff5' R D I U R6)
    have pcongr_h₁ : ∀ {r : Fin 8} {sP : (vAlg R).A} {m : ℤ} {x₁ x₀ y₁ y₀ : (vAlg R).A}
        (hx : PNullAt R r sP m x₁ x₀) (h₁ : x₁ = y₁) (h₀ : x₀ = y₀), (hx.congr h₁ h₀).h₁ = hx.h₁ := by
      rintro _ _ _ _ _ _ _ _ rfl rfl; rfl
    rw [show (a2Diff5' R D I U R6).h₁ = R6.r2_diff.u₁ from pcongr_h₁ ..] at ha2_d
    rw [show (b2Diff5' R D I U R6).h₁ = R6.b2_diff.h₁ from pcongr_h₁ ..] at hb2_d
    rw [show (c3Diff5' R D I U R6).h₁ = R6.c3_diff.h₁ - cancelT_dp1 R (hc3tNull R D.inf.p0) from pcongr_h₁ ..] at hc3_d
    rw [show ((a2Diff5' R D I U R6).cancelT _ _ _ _).h₁ = (a2Diff4 R D I U R6).h₁ from rfl] at ha2_d
    rw [show ((b2Diff5' R D I U R6).cancelT _ _ _ _).h₁ = (b2Diff4 R D I U R6).h₁ from rfl] at hb2_d
    rw [show ((c3Diff5' R D I U R6).cancelT _ _ _ _).h₁ = (c3Diff4 R D I U R6).h₁ from rfl] at hc3_d
    simp only [iotaDiff01Beta, Fin.val_mk]
    rw [vd_add, vd_sub, vd_sub, vd_sub, vd_add, vd_sub,
      vd_mul_rcl R (iotaDiff00Row_spec R D I U R6 11).mem (VClosed0.ofC0 (c0_xQ R)).closed,
      vd_mul_rcl R (iotaDiff1Row_spec R D I 11).mem (VClosed0.ofC0 (c0_yQ R)).closed,
      map_sum, R6.r2_diff.dw₁,
      vd_mul_rcl R (cancelT_m1_dp1_spec R (a2Diff4_x1_spec R D I U R6) (a2Diff5' R D I U R6)).mem (VClosed0.ofC0 ((c0_aq0 R 2).mul (c0_yQ R))).closed,
      vd_mul_rcl R (cancelT_m1_dp1_spec R (b2Diff4_x1_spec R D I U R6) (b2Diff5' R D I U R6)).mem (VClosed0.ofC0 ((c0_aq1 R 2).mul (c0_yQ R))).closed,
      vd_mul_rcl R (cancelT_m1_dp1_spec R (c3Diff4_x1_spec R D I U R6) (c3Diff5' R D I U R6)).mem (VClosed0.ofC0 ((c0_aV R 3).mul (c0_yQ R))).closed,
      sum_predRm1Idx, hsum17, hsum12]
    dsimp only [hy] at hdy11
    dsimp only [hx] at hdx11 hterm
    have hdx' : ∀ (m : Fin 12) (_ : 1 ≤ m.1) (_ : m.1 ≤ 10), (vAlg R).d (iotaDiff1Row R D I m) =
        (∑ r : R0Idx, pVal R (predIota01 R D I) .p0 r.1 * predJ1Row R r m) -
          iotaDiff1E R D PUnit.unit m + iotaDiff1 R D I * p1V R (tri2_0In R m.1) := hdx
    rw [hdy11, hdx11, ha2_d, hb2_d, hc3_d,
      hterm 1 (by decide) (by decide), hterm 2 (by decide) (by decide),
      hterm 4 (by decide) (by decide), hterm 5 (by decide) (by decide),
      hterm 7 (by decide) (by decide), hterm 8 (by decide) (by decide),
      hterm 9 (by decide) (by decide),
      hdx' 1 (by decide) (by decide), hdx' 2 (by decide) (by decide),
      hdx' 4 (by decide) (by decide), hdx' 5 (by decide) (by decide),
      hdx' 7 (by decide) (by decide), hdx' 8 (by decide) (by decide),
      hdx' 9 (by decide) (by decide)]
    have ht := c0_t (withPin := true) R
    have hf12 : (0 : Fin 12).1 = 0 ∧ (1 : Fin 12).1 = 1 ∧ (2 : Fin 12).1 = 2 ∧ (3 : Fin 12).1 = 3 ∧
        (4 : Fin 12).1 = 4 ∧ (5 : Fin 12).1 = 5 ∧ (6 : Fin 12).1 = 6 ∧ (7 : Fin 12).1 = 7 ∧
        (8 : Fin 12).1 = 8 ∧ (9 : Fin 12).1 = 9 ∧ (10 : Fin 12).1 = 10 ∧ (11 : Fin 12).1 = 11 := by decide
    simp only [hf12, hf17,
      eIota01, predJ0Cocycle, mul_add, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      zero_mul, Finset.sum_const_zero, hqr1, hsum12, iotaDiff01Beta, iotaDiff01Extra,
      iotaDiff00K11, ioR1, tri2In1Map, tri2In2Map, iotaDiff1E,
      tri2_1Del, tri2_1Out, tri2_1Corr2, tri2_0In, tri2_0Out, tri2Corr16, rel2C3,
      dp_c0_m R ht, map_neg, dp_pA, p1LabelBoundary,
      Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk,
      Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte, ↓reduceDIte, and_self, and_false, false_and, true_and,
      p1V_zero, p1V_add, p1V_sub, p1V_neg, p1V_mul, zero_mul, mul_zero, vd_zero,
      add_mul, sub_mul, mul_sub, neg_mul, neg_add, neg_neg, zero_add, add_zero,
      Finset.sum_mul, Finset.mul_sum, mul_assoc]
    abel

lemma iotaDiff01Row_spec (b : Fin 17) :
    VSpec R 1 (p1VV R (.inl 8) b) (-2 + p1VDeg R (.inl 8) b) (iotaDiff01Row R D I U R6 b) :=
  ((drinRowContract_spec (T := unitCol R 1) (k := .inl 8) (q := -1)
    (iotaDiff01Cocycle_spec R D I U R6) PUnit.unit b).neg).cast_deg (by dsimp only [unitCol]; ring)

lemma iotaDiff01_spec : VSpec R 1 2 (-1) (iotaDiff01 R D I U R6) :=
  (iotaDiff01Row_spec R D I U R6 0).cast_deg (by change (-2 : ℤ) + 1 = -1; rfl)

lemma iotaDiff01Y_spec : VSpec R 1 3 (-2) (iotaDiff01Y R D I U R6) :=
  (iotaDiff01Row_spec R D I U R6 1).cast_deg (by change (-2 : ℤ) + 0 = -2; rfl)

lemma iotaDiff01X_spec : VSpec R 1 3 (-2) (iotaDiff01X R D I U R6) :=
  (iotaDiff01Row_spec R D I U R6 2).cast_deg (by change (-2 : ℤ) + 0 = -2; rfl)

lemma iotaDiff01Row_d (b : Fin 17) :
    (vAlg R).d (iotaDiff01Row R D I U R6 b) =
      iotaDiff01Cocycle R D I U R6 PUnit.unit b + ∑ c : Fin 17, iotaDiff01Row R D I U R6 c * p1V R (tri2_1Del R c b) := by
  have h := drinRowContract_eq (T := unitCol R 1) (k := .inl 8) (q := -1)
    (iotaDiff01Cocycle_spec R D I U R6) (iotaDiff01Cocycle_d R D I U R6) PUnit.unit b
  simp only [unitCol, zero_mul, Finset.sum_const_zero, zero_add, np0_r6a, npm1_r6a, one_zsmul, neg_one_zsmul] at h
  rw [show (fun _ : Unit ↦ iotaDiff01Cocycle R D I U R6 PUnit.unit) = iotaDiff01Cocycle R D I U R6 from funext fun () ↦ rfl] at h
  change iotaDiff01Cocycle R D I U R6 () b =
    (∑ c : Fin 17, drinRowContract R (.inl 8) (iotaDiff01Cocycle R D I U R6) () c * p1V R (tri2_1Del R c b)) +
      (-((vAlg R).d (drinRowContract R (.inl 8) (iotaDiff01Cocycle R D I U R6) () b))) at h
  dsimp only [iotaDiff01Row]; simp only [vd_neg, neg_mul, Finset.sum_neg_distrib]
  exact (fun {G : Type} [AddCommGroup G] {x s d : G} (h' : x = s + -d) ↦
    (eq_of_sub_eq_zero (by rw [show -d - (x + -s) = (s + -d) - x by abel, ← h', sub_self]) : -d = x + -s)) h

lemma iotaDiff01_d :
    (vAlg R).d (iotaDiff01 R D I U R6) =
      (∑ p : PredRm1Idx, eIota01 R D I p * predJ0 R D p) - R6.z1_0 := by
  have h := iotaDiff01Row_d R D I U R6 0
  have hs : ∑ c : Fin 17, iotaDiff01Row R D I U R6 c * p1V R (tri2_1Del R c 0) = 0 :=
    Finset.sum_eq_zero fun c _ ↦ by
      rw [show tri2_1Del R c 0 = 0 by unfold tri2_1Del; simp only [Fin.isValue, Fin.val_zero, Nat.reduceEqDiff, Nat.reduceLeDiff, false_and, and_false, ↓reduceIte], p1V_zero, mul_zero]
  rw [hs, add_zero] at h; exact h

lemma iotaDiff01Y_d :
    (vAlg R).d (iotaDiff01Y R D I U R6) =
      (∑ p : PredRm1Idx, eIota01 R D I p * predJY R D p) - iotaDiff00 R D I U R6 + iotaDiff01 R D I U R6 * p1V R (yR R) := by
  have h := iotaDiff01Row_d R D I U R6 1
  have hs : ∑ c : Fin 17, iotaDiff01Row R D I U R6 c * p1V R (tri2_1Del R c 1) = iotaDiff01 R D I U R6 * p1V R (yR R) := by
    rw [Finset.sum_eq_single 0 (fun c _ hc ↦ by
      rw [show tri2_1Del R c 1 = 0 by unfold tri2_1Del; simp [show c.1 ≠ 0 from fun h' ↦ hc (Fin.ext h')],
        p1V_zero, mul_zero]) (by simp)]
    rfl
  rw [hs] at h; exact h

lemma iotaDiff01X_d :
    (vAlg R).d (iotaDiff01X R D I U R6) =
      (∑ p : PredRm1Idx, eIota01 R D I p * predJX R D p) + (iotaDiff1 R D I + R6.z1_1) - iotaDiff01 R D I U R6 * p1V R (xR R) := by
  have h := iotaDiff01Row_d R D I U R6 2
  have hs : ∑ c : Fin 17, iotaDiff01Row R D I U R6 c * p1V R (tri2_1Del R c 2) = -(iotaDiff01 R D I U R6 * p1V R (xR R)) := by
    rw [Finset.sum_eq_single 0 (fun c _ hc ↦ by
      rw [show tri2_1Del R c 2 = 0 by unfold tri2_1Del; simp [show c.1 ≠ 0 from fun h' ↦ hc (Fin.ext h')],
        p1V_zero, mul_zero]) (by simp)]
    change iotaDiff01 R D I U R6 * p1V R (-xR R) = _; rw [p1V_neg, mul_neg]
  rw [hs] at h; change _ = (_ - (-(iotaDiff1 R D I + R6.z1_1))) + _ at h; rw [sub_neg_eq_add, ← sub_eq_add_neg] at h
  exact h

end IotaDiff01

end IntegralARC.ProjectiveLine
