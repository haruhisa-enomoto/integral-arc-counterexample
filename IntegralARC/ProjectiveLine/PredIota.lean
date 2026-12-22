/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.PredIotaData

/-! # Predecessor images for `ι`, `rel5`, `rel5S`, `rel7_1`, `rel7_0`, and `rel7S` (Prop. 3.9, Step 4)

Given any compatible `(D, H, I)` over `vAlg R := p1LocV R true` (produced by `exists_predFullData`
in `PredIotaData.lean`), constructs the exact predecessor matrices and verifies their grading
memberships and `pD` differential identities matching `p1LabelBoundary`:
- `predIota1`, `predIota01`, `predIota00` (deg `0`),
- `predIotaR0` (`= 0`), `predIotaRY` (1 entry), `predIotaRX` (5 entries) (deg `-1`),
- `predRel5 (k : Fin 4)` (deg `-1`) and `predRel5S (k : Fin 6)` (deg `-2`, 4 strictly `0`),
- `predRel7_1`, `predRel7_0` (deg `-1`), and `predRel7S` (`= 0`, deg `-2`).
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra DifferentialGraded IntegralARC.Lift IntegralARC.Kernel
open scoped BigOperators

/-! ## Section 1: Path-algebra `ι`-syzygies and `mkP1Mat` helpers -/

section Syzygies

variable (R : Type) [CommRing R]

abbrev ioSY0 (φ φR : PA R) : PA R := -(aiotaRY R * φ) + aiota00 R * φR
abbrev ioSY1 (φ₀ φ₁ φR₀ φR₁ : PA R) : PA R :=
  -(aiotaRY R * φ₁) - aiota00 R * φR₁ + aiotaR0 R * φ₀ + aiota01 R * φR₀
abbrev ioSMid (φ₀ φ₂ φ₁ φR₁ φR₂ : PA R) : PA R :=
  aiotaRX R * φ₀ - aiotaRY R * φ₂ - aiota01 R * φR₁ + aiotaR0 R * φ₁ - aiota00 R * φR₂

abbrev c0i : PA R := aiota1 R * ac R 0
abbrev c1i : PA R := aiota1 R * ac R 1
abbrev u0i : PA R := u0 R
abbrev w0i : PA R := w0 R
abbrev sc0i : PA R := ioSY0 R (ac R 0) (acR R 0)
abbrev sc1i : PA R := ioSY1 R (ac R 0) (ac R 1) (acR R 0) (acR R 1)
abbrev sc2m : PA R := ioSMid R (ac R 0) (ac R 2) (ac R 1) (acR R 1) (acR R 2)
abbrev sc3m : PA R := ioSMid R (ac R 1) (ac R 3) (ac R 2) (acR R 2) (acR R 3)
abbrev sw1y : PA R := ioSY1 R (aa R 0) (aa R 1) (aaR R 0) (aaR R 1)
abbrev sw2m : PA R := ioSMid R (aa R 0) (aa R 2) (aa R 1) (aaR R 1) (aaR R 2)
abbrev su1y : PA R := ioSY1 R (ab R 0) (ab R 1) (abR R 0) (abR R 1)
abbrev su2m : PA R := ioSMid R (ab R 0) (ab R 2) (ab R 1) (abR R 1) (abR R 2)

private lemma hs_ioSY0 {φ φR : PA R} (h : Closed0 R 3 4 φ) (hr : HasSpec R 2 4 (-1) φR) :
    HasSpec (withPin := true) R 0 4 (-1) (ioSY0 R φ φR) :=
  ((HasSpec.ofLabel R .iotaRY rfl).mul h.spec).neg.add ((c0_iota00 R).spec.mul hr)

private lemma d_ioSY0 {φ φR : PA R} (h : Closed0 R 3 4 φ) (hdr : dP1 R φR = yR R * φ) :
    dP1 (withPin := true) R (ioSY0 R φ φR) = yP R * (aiota1 R * φ) := by
  unfold ioSY0; rw [map_add, map_neg, dp_m_c0 R (HasSpec.ofLabel R .iotaRY rfl) h.closed,
    dp_c0_m R (c0_iota00 R), hdr, dp_pA]
  simp only [p1LabelBoundary, sub_mul, mul_assoc]; abel

private lemma hs_ioSY1 {φ₀ φ₁ φR₀ φR₁ : PA R} (h0 : Closed0 R 3 4 φ₀) (h1 : Closed0 R 3 4 φ₁)
    (hr0 : HasSpec R 2 4 (-1) φR₀) (hr1 : HasSpec R 2 4 (-1) φR₁) :
    HasSpec (withPin := true) R 0 4 (-1) (ioSY1 R φ₀ φ₁ φR₀ φR₁) :=
  ((((HasSpec.ofLabel R .iotaRY rfl).mul h1.spec).neg.sub ((c0_iota00 R).spec.mul hr1)).add
    ((HasSpec.ofLabel R .iotaR0 rfl).mul h0.spec)).add ((c0_iota01 R).spec.mul hr0)

private lemma d_ioSY1 {φ₀ φ₁ φR₀ φR₁ : PA R} (h0 : Closed0 R 3 4 φ₀) (h1 : Closed0 R 3 4 φ₁)
    (hdr0 : dP1 R φR₀ = yR R * φ₀) (hdr1 : dP1 R φR₁ = xR R * φ₀ - yR R * φ₁) :
    dP1 (withPin := true) R (ioSY1 R φ₀ φ₁ φR₀ φR₁) = yP R * (aiota1 R * φ₁) := by
  unfold ioSY1; simp only [map_add, map_sub, map_neg]
  rw [dp_m_c0 R (HasSpec.ofLabel R .iotaRY rfl) h1.closed, dp_c0_m R (c0_iota00 R), hdr1,
    dp_m_c0 R (HasSpec.ofLabel R .iotaR0 rfl) h0.closed, dp_c0_m R (c0_iota01 R), hdr0, dp_pA, dp_pA]
  simp only [p1LabelBoundary, mul_sub, sub_mul, mul_assoc]; abel

private lemma hs_ioSMid {φ₀ φ₂ φ₁ φR₁ φR₂ : PA R}
    (h0 : Closed0 R 3 4 φ₀) (h2 : Closed0 R 3 4 φ₂) (h1 : Closed0 R 3 4 φ₁)
    (hr1 : HasSpec R 2 4 (-1) φR₁) (hr2 : HasSpec R 2 4 (-1) φR₂) :
    HasSpec (withPin := true) R 0 4 (-1) (ioSMid R φ₀ φ₂ φ₁ φR₁ φR₂) :=
  (((((HasSpec.ofLabel R .iotaRX rfl).mul h0.spec).sub ((HasSpec.ofLabel R .iotaRY rfl).mul h2.spec)).sub
    ((c0_iota01 R).spec.mul hr1)).add ((HasSpec.ofLabel R .iotaR0 rfl).mul h1.spec)).sub
    ((c0_iota00 R).spec.mul hr2)

private lemma d_ioSMid {φ₀ φ₂ φ₁ φR₁ φR₂ : PA R}
    (h0 : Closed0 R 3 4 φ₀) (h2 : Closed0 R 3 4 φ₂) (h1 : Closed0 R 3 4 φ₁)
    (hdr1 : dP1 R φR₁ = xR R * φ₀ - yR R * φ₁) (hdr2 : dP1 R φR₂ = xR R * φ₁ - yR R * φ₂) :
    dP1 (withPin := true) R (ioSMid R φ₀ φ₂ φ₁ φR₁ φR₂) =
      yP R * (aiota1 R * φ₂) - xP R * (aiota1 R * φ₀) := by
  unfold ioSMid; simp only [map_add, map_sub]
  rw [dp_m_c0 R (HasSpec.ofLabel R .iotaRX rfl) h0.closed,
    dp_m_c0 R (HasSpec.ofLabel R .iotaRY rfl) h2.closed,
    dp_c0_m R (c0_iota01 R), hdr1,
    dp_m_c0 R (HasSpec.ofLabel R .iotaR0 rfl) h1.closed,
    dp_c0_m R (c0_iota00 R), hdr2, dp_pA, dp_pA, dp_pA]
  simp only [p1LabelBoundary, mul_sub, sub_mul, mul_assoc]; abel

private lemma mkP1Mat_mem' {D : PredData R} (b : PredIdx) {m : ℤ} {fx fy s : (vAlg R).A}
    (hfx : VSpec R 1 b.base (m + b.deg) fx) (hfy : VSpec R 1 b.base (m + b.deg) fy)
    (hs : VSpec R 0 b.base (m + b.deg - 1) s) :
    mkP1Mat R D b fx fy s ∈ TwistEnd.gr (p1PredData R D) m :=
  Submodule.add_mem _ (Submodule.add_mem _
    (pSingle_mem_spec R (D := D) (a := .p1x) (b := b) (m := m) hfx (by simp [PredIdx.deg]))
    (pSingle_mem_spec R (D := D) (a := .p1y) (b := b) (m := m) hfy (by simp [PredIdx.deg])))
    (pSingle_mem_spec R (D := D) (a := .p1r) (b := b) (m := m) hs (by simp [PredIdx.deg]))

private lemma val_pD_mkP1 {D : PredData R} {m : ℤ} {M : PMat R D}
    (hm : M ∈ TwistEnd.gr (p1PredData R D) m) (j l : PredIdx) :
    pVal R (pD R M) j l =
      (∑ i : PredIdx, p1PredDelta R D j i * pVal R M i l) +
      (j.deg.negOnePow : ℤ) • (vAlg R).d (pVal R M j l) -
      (m.negOnePow : ℤ) • (∑ i : PredIdx, pVal R M j i * p1PredDelta R D i l) :=
  val_pD_homog R hm j l

private lemma val_mkP1_eq {D : PredData R} (b : PredIdx) {fx fy s : (vAlg R).A} {m : ℤ}
    (hfx : VSpec R 1 b.base (m + b.deg) fx) (hfy : VSpec R 1 b.base (m + b.deg) fy)
    (hs : VSpec R 0 b.base (m + b.deg - 1) s) (j l : PredIdx) :
    pVal R (mkP1Mat R D b fx fy s) j l =
      if l = b then match j with | .p1x => fx | .p1y => fy | .p1r => s | _ => 0 else 0 := by
  unfold mkP1Mat
  rw [pVal_add, pVal_add, val_pSingle_spec R (a := .p1x) (b := b) hfx,
    val_pSingle_spec R (a := .p1y) (b := b) hfy, val_pSingle_spec R (a := .p1r) (b := b) hs]
  by_cases hlb : l = b
  · subst hlb; cases j <;> simp
  · simp [hlb]

private lemma val_mkP1_zero {D : PredData R} (b : PredIdx) (fx fy s : (vAlg R).A)
    (j l : PredIdx) (h : j.vert ≠ 1 ∨ l ≠ b) : pVal R (mkP1Mat R D b fx fy s) j l = 0 := by
  unfold mkP1Mat; rw [pVal_add, pVal_add, val_pSingle, val_pSingle, val_pSingle]
  rcases h with hj | hl
  · have h1 : j ≠ .p1x := fun c ↦ hj (by subst c; rfl)
    have h2 : j ≠ .p1y := fun c ↦ hj (by subst c; rfl)
    have h3 : j ≠ .p1r := fun c ↦ hj (by subst c; rfl)
    simp [h1, h2, h3]
  · simp [hl]

private lemma np0_p : ((0 : ℤ).negOnePow : ℤ) = 1 := by decide
private lemma np1_p : ((1 : ℤ).negOnePow : ℤ) = -1 := by decide
private lemma npm1_p : ((-1 : ℤ).negOnePow : ℤ) = -1 := by decide

private lemma sum_predIdx_r1_left {M : Type*} [AddCommMonoid M] (f : PredIdx → M)
    (hf : ∀ i : PredIdx, i.vert ≠ 3 → f i = 0) :
    (∑ i : PredIdx, f i) =
      f (.r1a 0) + f (.r1a 1) + f (.r1a 2) +
      f (.r1b 0) + f (.r1b 1) + f (.r1b 2) +
      f (.r1c 0) + f (.r1c 1) + f (.r1c 2) + f (.r1c 3) +
      f .r1qx + f .r1qy + f .r1qr := by
  have hmem : ∀ i : PredIdx, i ∉ ({.r1a 0, .r1a 1, .r1a 2, .r1b 0, .r1b 1, .r1b 2,
      .r1c 0, .r1c 1, .r1c 2, .r1c 3, .r1qx, .r1qy, .r1qr} : Finset PredIdx) → f i = 0 := by
    intro i hi
    cases i with
    | r1a k | r1b k => fin_cases k <;> simp at hi
    | r1c k => fin_cases k <;> simp at hi
    | r1qx | r1qy | r1qr => simp at hi
    | _ => exact hf _ (by simp [PredIdx.vert])
  rw [← Finset.sum_subset (Finset.subset_univ _) (fun i _ hi ↦ hmem i hi)]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    reduceCtorEq, PredIdx.r1a.injEq, PredIdx.r1b.injEq, PredIdx.r1c.injEq, Fin.reduceEq,
    or_self, not_false_eq_true, add_assoc]

private lemma sum_predIdx_r0_left {M : Type*} [AddCommMonoid M] (f : PredIdx → M)
    (hf : ∀ i : PredIdx, i.vert ≠ 2 → f i = 0) :
    (∑ i : PredIdx, f i) =
      f (.r0a 0) + f (.r0a 1) + f (.r0b 0) + f (.r0b 1) +
      f (.r0c 0) + f (.r0c 1) + f (.r0c 2) +
      f (.r0q 0) + f (.r0q 1) + f (.r0q 2) +
      f (.r0qr 0) + f (.r0qr 1) := by
  have hmem : ∀ i : PredIdx, i ∉ ({.r0a 0, .r0a 1, .r0b 0, .r0b 1,
      .r0c 0, .r0c 1, .r0c 2, .r0q 0, .r0q 1, .r0q 2, .r0qr 0, .r0qr 1} : Finset PredIdx) → f i = 0 := by
    intro i hi
    cases i with
    | r0a k | r0b k | r0qr k => fin_cases k <;> simp at hi
    | r0c k | r0q k => fin_cases k <;> simp at hi
    | _ => exact hf _ (by simp [PredIdx.vert])
  rw [← Finset.sum_subset (Finset.subset_univ _) (fun i _ hi ↦ hmem i hi)]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    reduceCtorEq, PredIdx.r0a.injEq, PredIdx.r0b.injEq, PredIdx.r0c.injEq,
    PredIdx.r0q.injEq, PredIdx.r0qr.injEq, Fin.reduceEq, or_self, not_false_eq_true, add_assoc]

private lemma sum_predIdx_p1_left (f : PredIdx → (vAlg R).A)
    (hf : ∀ i : PredIdx, i ≠ .p1x → i ≠ .p1y → i ≠ .p1r → f i = 0) :
    (∑ i : PredIdx, f i) = f .p1x + f .p1y + f .p1r := by
  rw [← Finset.sum_subset (s₁ := {.p1x, .p1y, .p1r}) (Finset.subset_univ _)
    (fun i _ hi ↦ by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi; exact hf i hi.1 hi.2.1 hi.2.2)]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    reduceCtorEq, or_self, not_false_eq_true]; abel

private lemma sum_predIdx_q0_left (f : PredIdx → (vAlg R).A)
    (hf : ∀ i : PredIdx, i ≠ .q0x → i ≠ .q0y → i ≠ .q0r → f i = 0) :
    (∑ i : PredIdx, f i) = f .q0x + f .q0y + f .q0r := by
  rw [← Finset.sum_subset (s₁ := {.q0x, .q0y, .q0r}) (Finset.subset_univ _)
    (fun i _ hi ↦ by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi; exact hf i hi.1 hi.2.1 hi.2.2)]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    reduceCtorEq, or_self, not_false_eq_true]; abel

private lemma vd_rel5S (k : Fin 6) :
    (vAlg R).d (p1V R (pA R (.rel5S k) rfl)) = p1V R (p1LabelBoundary R (.rel5S k)) := by
  rw [p1V_d, dp_pA]

private lemma vd_ar5 (k : Fin 4) :
    (vAlg R).d (p1V R (ar5 R k)) = p1V R (p1LabelBoundary R (.rel5 k)) := by
  rw [p1V_d, dp_pA]

private lemma vd_ar7_1 :
    (vAlg R).d (p1V R (ar7_1 R)) = p1V R (p1LabelBoundary R .rel7_1) := by
  rw [p1V_d, dp_pA]

end Syzygies

/-! ## Section 2: `predIota1`, `predIotaRX`, `predIotaRY`, `predIotaR0`, `predIota01`, `predIota00` -/

section PredIotaDef

variable (R : Type) [CommRing R] (D : PredData R) (I : PredIotaData R D)

/-- The `Q`-components of `predIota1 : P(1)₁ → R̃₁`. -/
def io1Kx1 : (vAlg R).A := I.r20.k₁ - p1V R (ar5 R 0) * D.zero.v.h₆
def io1Ky1 : (vAlg R).A := I.r2I.k₁ - D.inf.wSecond.h₁ * p1V R (at_ R * aq0 R 2) + p1V R (ar5 R 2) * p1V R (aV R 3)
def io1Kr1 : (vAlg R).A :=
  -I.r20.k₀ + I.r2I.k₀ - D.inf.wSecond.h₀ * p1V R (at_ R * aq0 R 2) -
  p1V R (pA R (.rel5S 0) rfl) * D.zero.v.h₆ - p1V R (pA R (.rel5S 2) rfl) * p1V R (aV R 3)

def io1Kx2 : (vAlg R).A := p1V R (aiota1 R * ar2 R) - D.zero.u.h₁ * p1V R (at_ R * aq1 R 0)
def io1Ky2 : (vAlg R).A := I.r2IL.k₁
def io1Kr2 : (vAlg R).A :=
  I.r2IL.k₀ - p1V R (aiotaRY R * ar2 R) + D.zero.u.h₀ * p1V R (at_ R * aq1 R 0)

def io1Wx : (vAlg R).A := I.r20.w₁ + p1V R (ar5 R 0) * D.zero.v.h₇
def io1Wy : (vAlg R).A := -I.r2IL.w₁
def io1Wr : (vAlg R).A := I.r20.w₀ + I.r2IL.w₀ + p1V R (pA R (.rel5S 0) rfl) * D.zero.v.h₇

/-- Predecessor `ι̃₁ : P(1)₁ → R̃₁` (deg `0`). -/
def predIota1 : PMat R D :=
  mkP1Mat R D (.r1a 0) (p1V R (w0 R)) 0 (p1V R (sw0 R)) +
  mkP1Mat R D (.r1a 1) (p1V R (w1 R)) 0 (p1V R (sw1y R)) +
  mkP1Mat R D (.r1a 2) (p1V R (w2 R)) (p1V R (w0 R)) (p1V R (sw2m R)) +
  mkP1Mat R D (.r1b 0) (p1V R (u1 R)) 0 (p1V R (su1y R)) +
  mkP1Mat R D (.r1b 1) (p1V R (u2 R)) (p1V R (u0 R)) (p1V R (su2m R)) +
  mkP1Mat R D (.r1b 2) 0 (p1V R (u1 R)) (-p1V R (su1 R)) +
  mkP1Mat R D (.r1c 0) (p1V R (c0i R)) 0 (p1V R (sc0i R)) +
  mkP1Mat R D (.r1c 1) (p1V R (c1i R)) 0 (p1V R (sc1i R)) +
  mkP1Mat R D (.r1c 2) (p1V R (c2i R)) (p1V R (c0i R)) (p1V R (sc2m R)) +
  mkP1Mat R D (.r1c 3) (p1V R (c3i R)) (p1V R (c1i R)) (p1V R (sc3m R)) +
  mkP1Mat R D .r1qx (io1Kx1 R D I) (io1Ky1 R D I) (io1Kr1 R D I) +
  mkP1Mat R D .r1qy (io1Kx2 R D) (io1Ky2 R D I) (io1Kr2 R D I) +
  mkP1Mat R D .r1qr (io1Wx R D I) (io1Wy R D I) (io1Wr R D I)

/-- Predecessor `ι̃_R0 : P(1)₀ → R̃₁` (deg `-1`): strictly zero! -/
def predIotaR0 : PMat R D := 0

/-- Predecessor `ι̃_RY : P(1)₀ → R̃₁` (deg `-1`): single entry! -/
def predIotaRY : PMat R D := pSingle R .p0 (.r1b 1) (-D.zero.u.h₁)

/-- Predecessor `ι̃_RX : P(1)₀ → R̃₁` (deg `-1`): five `E`-entries! -/
def predIotaRX : PMat R D :=
  pSingle R .p0 (.r1a 1) (-D.inf.wSecond.h₁) +
  pSingle R .p0 (.r1a 2) (-D.inf.wFirst.h₁) +
  pSingle R .p0 (.r1b 1) (-D.inf.u.h₁) +
  pSingle R .p0 (.r1c 2) (-(hc2Null R).h₁) +
  pSingle R .p0 (.r1c 3) (-(hc3Null R D.inf.p0).h₁)

/-- The `Q`-components of `predIota01` and `predIota00` (chosen so `predIota00 * x̃R = predIota01 * ỹR`
and `predIotaRX`, `predIotaRY` have zero `Q`-entries). -/
def ioQ0 : (vAlg R).A :=
  io1Kx1 R D I - (D.inf.wSecond.h₁ * p1V R (at_ R * aq0 R 0) + D.inf.wFirst.h₁ * p1V R (at_ R * aq0 R 1) +
    D.inf.u.h₁ * p1V R (at_ R * aq1 R 1) - (hc2Null R).h₁ * p1V R (at_ R * aV R 1) -
    (hc3Null R D.inf.p0).h₁ * p1V R (at_ R * aV R 2))

def ioQ1 : (vAlg R).A :=
  io1Kx2 R D - (D.inf.wSecond.h₁ * p1V R (at_ R * aq0 R 1) + D.inf.wFirst.h₁ * p1V R (at_ R * aq0 R 2) +
    D.inf.u.h₁ * p1V R (at_ R * aq1 R 2) - (hc2Null R).h₁ * p1V R (at_ R * aV R 2) -
    (hc3Null R D.inf.p0).h₁ * p1V R (at_ R * aV R 3))

def ioQ2 : (vAlg R).A := io1Ky1 R D I - D.zero.u.h₁ * p1V R (at_ R * aq1 R 1)
def ioQ3 : (vAlg R).A := io1Ky2 R D I - D.zero.u.h₁ * p1V R (at_ R * aq1 R 2)

def ioR0 : (vAlg R).A :=
  io1Wx R D I - (D.inf.wSecond.h₁ * p1V R (at_ R * aq0R R 0) + D.inf.wFirst.h₁ * p1V R (at_ R * aq0R R 1) +
    D.inf.u.h₁ * p1V R (at_ R * aq1R R 1) - (hc2Null R).h₁ * p1V R (at_ R * aVR R 1) -
    (hc3Null R D.inf.p0).h₁ * p1V R (at_ R * aVR R 2))

def ioR1 : (vAlg R).A :=
  -I.r2I.w₁ - D.inf.wSecond.h₁ * p1V R (at_ R * aq0R R 1) - D.zero.u.h₁ * p1V R (at_ R * aq1R R 0) +
  (hc2Null R).h₁ * p1V R (at_ R * aVR R 2) +
  cancelT_dp1 R (hc2tNull R) * p1V R (aV R 3 * xQ R) +
  cancelT_dp1 R (hc3tNull R D.inf.p0) * p1V R (aV R 3 * yQ R)

def ioR2 : (vAlg R).A := io1Wy R D I - D.zero.u.h₁ * p1V R (at_ R * aq1R R 1)

/-- Predecessor `ι̃₀₁ : P(1)₀ → R̃₀` (deg `0`). -/
def predIota01 : PMat R D :=
  pSingle R .p0 (.r0a 0) (p1V R (w0 R)) +
  pSingle R .p0 (.r0b 0) (p1V R (u1 R)) +
  pSingle R .p0 (.r0c 0) (p1V R (c0i R)) +
  pSingle R .p0 (.r0c 1) (p1V R (c1i R)) +
  pSingle R .p0 (.r0q 0) (ioQ0 R D I) +
  pSingle R .p0 (.r0q 1) (ioQ1 R D) +
  pSingle R .p0 (.r0q 2) (ioQ2 R D I) +
  pSingle R .p0 (.r0qr 0) (ioR0 R D I) +
  pSingle R .p0 (.r0qr 1) (ioR1 R D I)

/-- Predecessor `ι̃₀₀ : P(1)₀ → R̃₀` (deg `0`). -/
def predIota00 : PMat R D :=
  pSingle R .p0 (.r0a 1) (p1V R (w0 R)) +
  pSingle R .p0 (.r0b 1) (p1V R (u1 R)) +
  pSingle R .p0 (.r0c 1) (p1V R (c0i R)) +
  pSingle R .p0 (.r0c 2) (p1V R (c1i R)) +
  pSingle R .p0 (.r0q 0) (ioQ1 R D) +
  pSingle R .p0 (.r0q 1) (ioQ2 R D I) +
  pSingle R .p0 (.r0q 2) (ioQ3 R D I) +
  pSingle R .p0 (.r0qr 0) (ioR1 R D I) +
  pSingle R .p0 (.r0qr 1) (ioR2 R D I)

/-! ### `VSpec` and grading memberships for `predIota*` -/

private lemma io1_specs :
    VSpec R 1 6 (-1) (io1Kx1 R D I) ∧ VSpec R 1 6 (-1) (io1Ky1 R D I) ∧ VSpec R 0 6 (-2) (io1Kr1 R D I) ∧
    VSpec R 1 6 (-1) (io1Kx2 R D) ∧ VSpec R 1 6 (-1) (io1Ky2 R D I) ∧ VSpec R 0 6 (-2) (io1Kr2 R D I) ∧
    VSpec R 1 7 (-2) (io1Wx R D I) ∧ VSpec R 1 7 (-2) (io1Wy R D I) ∧ VSpec R 0 7 (-3) (io1Wr R D I) := by
  have ht := (c0_t (withPin := true) R).spec
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact I.r20.k₁_spec.sub (((VSpec.ofHS (HasSpec.ofLabel R (.rel5 0) rfl)).mul D.zero.v.h₆_spec).cast_deg (by ring))
  · exact (I.r2I.k₁_spec.sub ((D.inf.wSecond.h₁_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aq0 R 2)))).cast_deg (by ring))).add
      (((VSpec.ofHS (HasSpec.ofLabel R (.rel5 2) rfl)).mul (VSpec.ofC0 (c0_aV R 3))).cast_deg (by ring))
  · exact (((I.r20.k₀_spec.neg.add I.r2I.k₀_spec).sub
      ((D.inf.wSecond.h₀_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aq0 R 2)))).cast_deg (by ring))).sub
      (((VSpec.ofHS (HasSpec.ofLabel R (.rel5S 0) rfl)).mul D.zero.v.h₆_spec).cast_deg (by ring))).sub
      (((VSpec.ofHS (HasSpec.ofLabel R (.rel5S 2) rfl)).mul (VSpec.ofC0 (c0_aV R 3))).cast_deg (by ring))
  · exact (VSpec.ofHS ((c0_iota1 R).spec.mul (HasSpec.ofLabel R .rel2 rfl))).sub
      ((D.zero.u.h₁_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aq1 R 0)))).cast_deg (by ring))
  · exact I.r2IL.k₁_spec
  · exact (I.r2IL.k₀_spec.sub (VSpec.ofHS ((HasSpec.ofLabel R .iotaRY rfl).mul (HasSpec.ofLabel R .rel2 rfl)))).add
      ((D.zero.u.h₀_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aq1 R 0)))).cast_deg (by ring))
  · exact I.r20.w₁_spec.add ((VSpec.ofHS (HasSpec.ofLabel R (.rel5 0) rfl)).mul D.zero.v.h₇_spec)
  · exact I.r2IL.w₁_spec.neg
  · exact (I.r20.w₀_spec.add I.r2IL.w₀_spec).add
      ((VSpec.ofHS (HasSpec.ofLabel R (.rel5S 0) rfl)).mul D.zero.v.h₇_spec)

private lemma io1_e_specs :
    VSpec R 0 4 (-1) (p1V R (sw1y R)) ∧ VSpec R 0 4 (-1) (p1V R (sw2m R)) ∧
    VSpec R 0 4 (-1) (p1V R (su1y R)) ∧ VSpec R 0 4 (-1) (p1V R (su2m R)) ∧
    VSpec R 0 4 (-1) (p1V R (sc0i R)) ∧ VSpec R 0 4 (-1) (p1V R (sc1i R)) ∧
    VSpec R 0 4 (-1) (p1V R (sc2m R)) ∧ VSpec R 0 4 (-1) (p1V R (sc3m R)) :=
  ⟨VSpec.ofHS (hs_ioSY1 R (c0_aa R 0) (c0_aa R 1) (HasSpec.ofLabel R (.abvR 0 0) rfl) (HasSpec.ofLabel R (.abvR 0 1) rfl)),
   VSpec.ofHS (hs_ioSMid R (c0_aa R 0) (c0_aa R 2) (c0_aa R 1) (HasSpec.ofLabel R (.abvR 0 1) rfl) (HasSpec.ofLabel R (.abvR 0 2) rfl)),
   VSpec.ofHS (hs_ioSY1 R (c0_ab R 0) (c0_ab R 1) (HasSpec.ofLabel R (.abvR 1 0) rfl) (HasSpec.ofLabel R (.abvR 1 1) rfl)),
   VSpec.ofHS (hs_ioSMid R (c0_ab R 0) (c0_ab R 2) (c0_ab R 1) (HasSpec.ofLabel R (.abvR 1 1) rfl) (HasSpec.ofLabel R (.abvR 1 2) rfl)),
   VSpec.ofHS (hs_ioSY0 R (c0_ac R 0) (HasSpec.ofLabel R (.cR 0) rfl)),
   VSpec.ofHS (hs_ioSY1 R (c0_ac R 0) (c0_ac R 1) (HasSpec.ofLabel R (.cR 0) rfl) (HasSpec.ofLabel R (.cR 1) rfl)),
   VSpec.ofHS (hs_ioSMid R (c0_ac R 0) (c0_ac R 2) (c0_ac R 1) (HasSpec.ofLabel R (.cR 1) rfl) (HasSpec.ofLabel R (.cR 2) rfl)),
   VSpec.ofHS (hs_ioSMid R (c0_ac R 1) (c0_ac R 3) (c0_ac R 2) (HasSpec.ofLabel R (.cR 2) rfl) (HasSpec.ofLabel R (.cR 3) rfl))⟩

lemma predIota1_mem : predIota1 R D I ∈ TwistEnd.gr (p1PredData R D) 0 := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ := io1_e_specs R
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9⟩ := io1_specs R D I
  unfold predIota1
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact mkP1Mat_mem' R (m := 0) (.r1a 0) (VSpec.ofC0 (c0_w0 R)) VSpec.zero (VSpec.ofHS (hs_sw0 R))
  · exact mkP1Mat_mem' R (m := 0) (.r1a 1) (VSpec.ofC0 (c0_w1 R)) VSpec.zero s1
  · exact mkP1Mat_mem' R (m := 0) (.r1a 2) (VSpec.ofC0 (c0_w2 R)) (VSpec.ofC0 (c0_w0 R)) s2
  · exact mkP1Mat_mem' R (m := 0) (.r1b 0) (VSpec.ofC0 (c0_u1 R)) VSpec.zero s3
  · exact mkP1Mat_mem' R (m := 0) (.r1b 1) (VSpec.ofC0 (c0_u2 R)) (VSpec.ofC0 (c0_u0 R)) s4
  · exact mkP1Mat_mem' R (m := 0) (.r1b 2) VSpec.zero (VSpec.ofC0 (c0_u1 R)) (VSpec.ofHS (hs_su1 R)).neg
  · exact mkP1Mat_mem' R (m := 0) (.r1c 0) (VSpec.ofC0 ((c0_iota1 R).mul (c0_ac R 0))) VSpec.zero s5
  · exact mkP1Mat_mem' R (m := 0) (.r1c 1) (VSpec.ofC0 ((c0_iota1 R).mul (c0_ac R 1))) VSpec.zero s6
  · exact mkP1Mat_mem' R (m := 0) (.r1c 2) (VSpec.ofC0 (c0_c2i R)) (VSpec.ofC0 ((c0_iota1 R).mul (c0_ac R 0))) s7
  · exact mkP1Mat_mem' R (m := 0) (.r1c 3) (VSpec.ofC0 (c0_c3i R)) (VSpec.ofC0 ((c0_iota1 R).mul (c0_ac R 1))) s8
  · exact mkP1Mat_mem' R (m := 0) .r1qx q1 q2 q3
  · exact mkP1Mat_mem' R (m := 0) .r1qy q4 q5 q6
  · exact mkP1Mat_mem' R (m := 0) .r1qr q7 q8 q9

lemma predIotaR0_mem : predIotaR0 R D ∈ TwistEnd.gr (p1PredData R D) (-1) := Submodule.zero_mem _

lemma predIotaRY_mem : predIotaRY R D ∈ TwistEnd.gr (p1PredData R D) (-1) :=
  pSingle_mem_spec R D.zero.u.h₁_spec.neg

lemma predIotaRX_mem : predIotaRX R D ∈ TwistEnd.gr (p1PredData R D) (-1) := by
  unfold predIotaRX; repeat apply Submodule.add_mem
  · exact pSingle_mem_spec R D.inf.wSecond.h₁_spec.neg
  · exact pSingle_mem_spec R D.inf.wFirst.h₁_spec.neg
  · exact pSingle_mem_spec R D.inf.u.h₁_spec.neg
  · exact pSingle_mem_spec R (hc2Null R).h₁_spec.neg
  · exact pSingle_mem_spec R (hc3Null R D.inf.p0).h₁_spec.neg

private lemma io0_q_specs :
    VSpec R 1 6 (-1) (ioQ0 R D I) ∧ VSpec R 1 6 (-1) (ioQ1 R D) ∧
    VSpec R 1 6 (-1) (ioQ2 R D I) ∧ VSpec R 1 6 (-1) (ioQ3 R D I) ∧
    VSpec R 1 7 (-2) (ioR0 R D I) ∧ VSpec R 1 7 (-2) (ioR1 R D I) ∧
    VSpec R 1 7 (-2) (ioR2 R D I) := by
  obtain ⟨q1, q2, _, q4, q5, _, q7, q8, _⟩ := io1_specs R D I
  have ht := (c0_t (withPin := true) R).spec
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact q1.sub (((((D.inf.wSecond.h₁_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aq0 R 0)))).cast_deg (by ring)).add
      ((D.inf.wFirst.h₁_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aq0 R 1)))).cast_deg (by ring))).add
      ((D.inf.u.h₁_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aq1 R 1)))).cast_deg (by ring))).sub
      (((hc2Null R).h₁_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aV R 1)))).cast_deg (by ring)) |>.sub
      (((hc3Null R D.inf.p0).h₁_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aV R 2)))).cast_deg (by ring)))
  · exact q4.sub (((((D.inf.wSecond.h₁_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aq0 R 1)))).cast_deg (by ring)).add
      ((D.inf.wFirst.h₁_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aq0 R 2)))).cast_deg (by ring))).add
      ((D.inf.u.h₁_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aq1 R 2)))).cast_deg (by ring))).sub
      (((hc2Null R).h₁_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aV R 2)))).cast_deg (by ring)) |>.sub
      (((hc3Null R D.inf.p0).h₁_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aV R 3)))).cast_deg (by ring)))
  · exact q2.sub ((D.zero.u.h₁_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aq1 R 1)))).cast_deg (by ring))
  · exact q5.sub ((D.zero.u.h₁_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aq1 R 2)))).cast_deg (by ring))
  · exact q7.sub ((((D.inf.wSecond.h₁_spec.mul (VSpec.ofHS (ht.mul (HasSpec.ofLabel R (.qR 0 0) rfl)))).add
      (D.inf.wFirst.h₁_spec.mul (VSpec.ofHS (ht.mul (HasSpec.ofLabel R (.qR 0 1) rfl))))).add
      (D.inf.u.h₁_spec.mul (VSpec.ofHS (ht.mul (HasSpec.ofLabel R (.qR 1 1) rfl))))).sub
      ((hc2Null R).h₁_spec.mul (VSpec.ofHS (ht.mul (HasSpec.ofLabel R (.vzR 0 1) rfl)))) |>.sub
      ((hc3Null R D.inf.p0).h₁_spec.mul (VSpec.ofHS (ht.mul (HasSpec.ofLabel R (.vzR 0 2) rfl)))))
  · exact (((I.r2I.w₁_spec.neg.sub
      (D.inf.wSecond.h₁_spec.mul (VSpec.ofHS (ht.mul (HasSpec.ofLabel R (.qR 0 1) rfl))))).sub
      (D.zero.u.h₁_spec.mul (VSpec.ofHS (ht.mul (HasSpec.ofLabel R (.qR 1 0) rfl))))).add
      ((hc2Null R).h₁_spec.mul (VSpec.ofHS (ht.mul (HasSpec.ofLabel R (.vzR 0 2) rfl))))).add
      (((cancelT_dp1_spec R (VSpec.ofC0 (c0_c2i R)) (hc2tNull R)).mul
        (VSpec.ofC0 ((c0_aV R 3).mul (c0_xQ R)))).cast_deg (by ring)) |>.add
      (((cancelT_dp1_spec R (VSpec.ofC0 (c0_c3i R)) (hc3tNull R D.inf.p0)).mul
        (VSpec.ofC0 ((c0_aV R 3).mul (c0_yQ R)))).cast_deg (by ring))
  · exact q8.sub (D.zero.u.h₁_spec.mul (VSpec.ofHS (ht.mul (HasSpec.ofLabel R (.qR 1 1) rfl))))

lemma predIota01_mem : predIota01 R D I ∈ TwistEnd.gr (p1PredData R D) 0 := by
  obtain ⟨h0, h1, h2, _, r0, r1, _⟩ := io0_q_specs R D I
  unfold predIota01; repeat apply Submodule.add_mem
  · exact pSingle_mem_spec R (VSpec.ofC0 (c0_w0 R))
  · exact pSingle_mem_spec R (VSpec.ofC0 (c0_u1 R))
  · exact pSingle_mem_spec R (VSpec.ofC0 ((c0_iota1 R).mul (c0_ac R 0)))
  · exact pSingle_mem_spec R (VSpec.ofC0 ((c0_iota1 R).mul (c0_ac R 1)))
  · exact pSingle_mem_spec R h0
  · exact pSingle_mem_spec R h1
  · exact pSingle_mem_spec R h2
  · exact pSingle_mem_spec R r0
  · exact pSingle_mem_spec R r1

lemma predIota00_mem : predIota00 R D I ∈ TwistEnd.gr (p1PredData R D) 0 := by
  obtain ⟨_, h1, h2, h3, _, r1, r2⟩ := io0_q_specs R D I
  unfold predIota00; repeat apply Submodule.add_mem
  · exact pSingle_mem_spec R (VSpec.ofC0 (c0_w0 R))
  · exact pSingle_mem_spec R (VSpec.ofC0 (c0_u1 R))
  · exact pSingle_mem_spec R (VSpec.ofC0 ((c0_iota1 R).mul (c0_ac R 0)))
  · exact pSingle_mem_spec R (VSpec.ofC0 ((c0_iota1 R).mul (c0_ac R 1)))
  · exact pSingle_mem_spec R h1
  · exact pSingle_mem_spec R h2
  · exact pSingle_mem_spec R h3
  · exact pSingle_mem_spec R r1
  · exact pSingle_mem_spec R r2

/-! ### Fast entry lookup and differential verification for `predIota*` -/

private lemma val_predIota1_zero (j l : PredIdx) (h : j.vert ≠ 1 ∨ l.vert ≠ 3) :
    pVal R (predIota1 R D I) j l = 0 := by
  have h1 : ∀ b : PredIdx, b.vert = 3 → ∀ fx fy s : (vAlg R).A,
      pVal R (mkP1Mat R D b fx fy s) j l = 0 := fun b hb fx fy s ↦
    val_mkP1_zero R b fx fy s j l (h.imp_right fun hl heq ↦ hl (by rw [heq, hb]))
  unfold predIota1
  simp only [pVal_add, h1 (.r1a _) rfl, h1 (.r1b _) rfl, h1 (.r1c _) rfl,
    h1 .r1qx rfl, h1 .r1qy rfl, h1 .r1qr rfl, add_zero]

private lemma val_predIota1_r1 (j : PredIdx) :
    (pVal R (predIota1 R D I) j (.r1a 0) = match j with | .p1x => p1V R (w0 R) | .p1r => p1V R (sw0 R) | _ => 0) ∧
    (pVal R (predIota1 R D I) j (.r1a 1) = match j with | .p1x => p1V R (w1 R) | .p1r => p1V R (sw1y R) | _ => 0) ∧
    (pVal R (predIota1 R D I) j (.r1a 2) = match j with | .p1x => p1V R (w2 R) | .p1y => p1V R (w0 R) | .p1r => p1V R (sw2m R) | _ => 0) ∧
    (pVal R (predIota1 R D I) j (.r1b 0) = match j with | .p1x => p1V R (u1 R) | .p1r => p1V R (su1y R) | _ => 0) ∧
    (pVal R (predIota1 R D I) j (.r1b 1) = match j with | .p1x => p1V R (u2 R) | .p1y => p1V R (u0 R) | .p1r => p1V R (su2m R) | _ => 0) ∧
    (pVal R (predIota1 R D I) j (.r1b 2) = match j with | .p1y => p1V R (u1 R) | .p1r => -p1V R (su1 R) | _ => 0) ∧
    (pVal R (predIota1 R D I) j (.r1c 0) = match j with | .p1x => p1V R (c0i R) | .p1r => p1V R (sc0i R) | _ => 0) ∧
    (pVal R (predIota1 R D I) j (.r1c 1) = match j with | .p1x => p1V R (c1i R) | .p1r => p1V R (sc1i R) | _ => 0) ∧
    (pVal R (predIota1 R D I) j (.r1c 2) = match j with | .p1x => p1V R (c2i R) | .p1y => p1V R (c0i R) | .p1r => p1V R (sc2m R) | _ => 0) ∧
    (pVal R (predIota1 R D I) j (.r1c 3) = match j with | .p1x => p1V R (c3i R) | .p1y => p1V R (c1i R) | .p1r => p1V R (sc3m R) | _ => 0) ∧
    (pVal R (predIota1 R D I) j .r1qx = match j with | .p1x => io1Kx1 R D I | .p1y => io1Ky1 R D I | .p1r => io1Kr1 R D I | _ => 0) ∧
    (pVal R (predIota1 R D I) j .r1qy = match j with | .p1x => io1Kx2 R D | .p1y => io1Ky2 R D I | .p1r => io1Kr2 R D I | _ => 0) ∧
    (pVal R (predIota1 R D I) j .r1qr = match j with | .p1x => io1Wx R D I | .p1y => io1Wy R D I | .p1r => io1Wr R D I | _ => 0) := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ := io1_e_specs R
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9⟩ := io1_specs R D I
  unfold predIota1
  simp only [pVal_add,
    val_mkP1_eq R (m := 0) (.r1a 0) (VSpec.ofC0 (c0_w0 R)) VSpec.zero (VSpec.ofHS (hs_sw0 R)),
    val_mkP1_eq R (m := 0) (.r1a 1) (VSpec.ofC0 (c0_w1 R)) VSpec.zero s1,
    val_mkP1_eq R (m := 0) (.r1a 2) (VSpec.ofC0 (c0_w2 R)) (VSpec.ofC0 (c0_w0 R)) s2,
    val_mkP1_eq R (m := 0) (.r1b 0) (VSpec.ofC0 (c0_u1 R)) VSpec.zero s3,
    val_mkP1_eq R (m := 0) (.r1b 1) (VSpec.ofC0 (c0_u2 R)) (VSpec.ofC0 (c0_u0 R)) s4,
    val_mkP1_eq R (m := 0) (.r1b 2) VSpec.zero (VSpec.ofC0 (c0_u1 R)) (VSpec.ofHS (hs_su1 R)).neg,
    val_mkP1_eq R (m := 0) (.r1c 0) (VSpec.ofC0 ((c0_iota1 R).mul (c0_ac R 0))) VSpec.zero s5,
    val_mkP1_eq R (m := 0) (.r1c 1) (VSpec.ofC0 ((c0_iota1 R).mul (c0_ac R 1))) VSpec.zero s6,
    val_mkP1_eq R (m := 0) (.r1c 2) (VSpec.ofC0 (c0_c2i R)) (VSpec.ofC0 ((c0_iota1 R).mul (c0_ac R 0))) s7,
    val_mkP1_eq R (m := 0) (.r1c 3) (VSpec.ofC0 (c0_c3i R)) (VSpec.ofC0 ((c0_iota1 R).mul (c0_ac R 1))) s8,
    val_mkP1_eq R (m := 0) .r1qx q1 q2 q3,
    val_mkP1_eq R (m := 0) .r1qy q4 q5 q6,
    val_mkP1_eq R (m := 0) .r1qr q7 q8 q9]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [reduceCtorEq, PredIdx.r1a.injEq, PredIdx.r1b.injEq, PredIdx.r1c.injEq,
      Fin.reduceEq, ↓reduceIte, add_zero, zero_add]; try (cases j <;> rfl))

private lemma p1V_d_c0 {a b : P1V true} {x : PA R} (hx : Closed0 R a b x) :
    (vAlg R).d (p1V R x) = 0 := by rw [p1V_d, hx.closed, p1V_zero]

private lemma d_io1_kr1_pa :
    -(rel2Zero_pq R).b₀ + p1V R (rel2I_D0 R) - p1V R (sw1 R * at_ R * aq0 R 2) +
      p1V R (sc2i R * at_ R * aV R 3) +
      (p1V R (sw1y R) * p1V R (at_ R * aq0 R 0) + p1V R (sw2m R) * p1V R (at_ R * aq0 R 1) +
       p1V R (su1y R) * p1V R (at_ R * aq1 R 0) + p1V R (su2m R) * p1V R (at_ R * aq1 R 1) -
       p1V R (su1 R) * p1V R (at_ R * aq1 R 2) -
       p1V R (sc1i R) * p1V R (at_ R * aV R 0) - p1V R (sc2m R) * p1V R (at_ R * aV R 1) -
       p1V R (sc3m R) * p1V R (at_ R * aV R 2)) = 0 := by
  unfold rel2Zero_pq rel2I_D0 blk0 blkS sw1 sc2i sw1y sw2m su1y su2m su1 sc1i sc2m sc3m
    ioSY1 ioSMid PQNullAt.ofPath
  simp only [p1V_add, p1V_sub, p1V_neg, p1V_mul, add_mul, sub_mul, neg_mul, mul_add, mul_sub,
    mul_neg, mul_assoc]
  abel

private lemma d_io1_kr2_pa :
    (rel2I_lin_path R).b₀ - p1V R ((aiota00 R * yR R - yP R * aiota1 R) * ar2 R -
      aiotaRY R * p1LabelBoundary R .rel2) -
      (p1V R (yP R) * p1V R (aiota1 R * ar2 R)) + p1V R (su0 R * at_ R * aq1 R 0) +
      (p1V R (sw0 R) * p1V R (at_ R * aq0 R 0) + p1V R (sw1y R) * p1V R (at_ R * aq0 R 1) +
       p1V R (sw2m R) * p1V R (at_ R * aq0 R 2) + p1V R (su1y R) * p1V R (at_ R * aq1 R 1) +
       p1V R (su2m R) * p1V R (at_ R * aq1 R 2) -
       p1V R (sc0i R) * p1V R (at_ R * aV R 0) - p1V R (sc1i R) * p1V R (at_ R * aV R 1) -
       p1V R (sc2m R) * p1V R (at_ R * aV R 2) - p1V R (sc3m R) * p1V R (at_ R * aV R 3)) = 0 := by
  unfold rel2I_lin_path blk0 blkS sw0 sw1y sw2m su0 su1y su2m sc0i sc1i sc2m sc3m
    ioSY0 ioSY1 ioSMid PQNullAt.ofPath p1LabelBoundary dot3 dot4
  simp only [p1V_add, p1V_sub, p1V_neg, p1V_mul, add_mul, sub_mul, neg_mul, mul_add, mul_sub,
    mul_neg, mul_assoc]
  abel

private lemma d_io1_wr_pa :
    (rel2Zero_pq R).c₀ + (rel2I_lin_path R).c₀ +
      p1V R (pA R (.rel5S 0) rfl) * p1V R (aV R 0 * xQ R) -
      p1V R (aiotaRY R * ar2 R * xQ R) +
      (p1V R (sw1y R) * p1V R (at_ R * aq0R R 0) + p1V R (sw2m R) * p1V R (at_ R * aq0R R 1) +
       p1V R (su1y R) * p1V R (at_ R * aq1R R 0) + p1V R (su2m R) * p1V R (at_ R * aq1R R 1) -
       p1V R (sc1i R) * p1V R (at_ R * aVR R 0) - p1V R (sc2m R) * p1V R (at_ R * aVR R 1) -
       p1V R (sc3m R) * p1V R (at_ R * aVR R 2)) = 0 := by
  unfold rel2Zero_pq rel2I_lin_path blk0 blkS sw1y sw2m su1y su2m sc1i sc2m sc3m
    ioSY1 ioSMid PQNullAt.ofPath
  simp only [p1V_add, p1V_sub, p1V_neg, p1V_mul, add_mul, sub_mul, neg_mul, mul_add, mul_sub,
    mul_neg, mul_assoc]
  abel

private lemma io1_d_q :
    ((vAlg R).d (io1Kx1 R D I) =
      p1V R (w0 R) * (p1V R (at_ R) * D.zero.q0.h₆) + p1V R (w1 R) * p1V R (at_ R * aq0 R 0) +
      p1V R (w2 R) * p1V R (at_ R * aq0 R 1) + p1V R (u1 R) * p1V R (at_ R * aq1 R 0) +
      p1V R (u2 R) * p1V R (at_ R * aq1 R 1) - p1V R (c0i R) * (p1V R (at_ R) * D.zero.v.h₆) -
      p1V R (c1i R) * p1V R (at_ R * aV R 0) - p1V R (c2i R) * p1V R (at_ R * aV R 1) -
      p1V R (c3i R) * p1V R (at_ R * aV R 2)) ∧
    ((vAlg R).d (io1Ky1 R D I) =
      p1V R (w0 R) * p1V R (at_ R * aq0 R 1) + p1V R (u0 R) * p1V R (at_ R * aq1 R 1) +
      p1V R (u1 R) * p1V R (at_ R * aq1 R 2) - p1V R (c0i R) * p1V R (at_ R * aV R 1) -
      p1V R (c1i R) * p1V R (at_ R * aV R 2)) ∧
    ((vAlg R).d (io1Kx2 R D) =
      p1V R (w0 R) * p1V R (at_ R * aq0 R 0) + p1V R (w1 R) * p1V R (at_ R * aq0 R 1) +
      p1V R (w2 R) * p1V R (at_ R * aq0 R 2) + p1V R (u1 R) * p1V R (at_ R * aq1 R 1) +
      p1V R (u2 R) * p1V R (at_ R * aq1 R 2) - p1V R (c0i R) * p1V R (at_ R * aV R 0) -
      p1V R (c1i R) * p1V R (at_ R * aV R 1) - p1V R (c2i R) * p1V R (at_ R * aV R 2) -
      p1V R (c3i R) * p1V R (at_ R * aV R 3)) ∧
    ((vAlg R).d (io1Ky2 R D I) =
      p1V R (w0 R) * p1V R (at_ R * aq0 R 2) + p1V R (u0 R) * p1V R (at_ R * aq1 R 2) +
      p1V R (u1 R) * (p1V R (at_ R) * D.inf.q1.h₆) - p1V R (c0i R) * p1V R (at_ R * aV R 2) -
      p1V R (c1i R) * p1V R (at_ R * aV R 3)) ∧
    ((vAlg R).d (io1Kr1 R D I) =
      p1V R (yP R) * io1Kx1 R D I - p1V R (xP R) * io1Ky1 R D I -
      (p1V R (sw0 R) * (p1V R (at_ R) * D.zero.q0.h₆) + p1V R (sw1y R) * p1V R (at_ R * aq0 R 0) +
       p1V R (sw2m R) * p1V R (at_ R * aq0 R 1) + p1V R (su1y R) * p1V R (at_ R * aq1 R 0) +
       p1V R (su2m R) * p1V R (at_ R * aq1 R 1) - p1V R (su1 R) * p1V R (at_ R * aq1 R 2) -
       p1V R (sc0i R) * (p1V R (at_ R) * D.zero.v.h₆) - p1V R (sc1i R) * p1V R (at_ R * aV R 0) -
       p1V R (sc2m R) * p1V R (at_ R * aV R 1) - p1V R (sc3m R) * p1V R (at_ R * aV R 2))) ∧
    ((vAlg R).d (io1Kr2 R D I) =
      p1V R (yP R) * io1Kx2 R D - p1V R (xP R) * io1Ky2 R D I -
      (p1V R (sw0 R) * p1V R (at_ R * aq0 R 0) + p1V R (sw1y R) * p1V R (at_ R * aq0 R 1) +
       p1V R (sw2m R) * p1V R (at_ R * aq0 R 2) + p1V R (su1y R) * p1V R (at_ R * aq1 R 1) +
       p1V R (su2m R) * p1V R (at_ R * aq1 R 2) - p1V R (su1 R) * (p1V R (at_ R) * D.inf.q1.h₆) -
       p1V R (sc0i R) * p1V R (at_ R * aV R 0) - p1V R (sc1i R) * p1V R (at_ R * aV R 1) -
       p1V R (sc2m R) * p1V R (at_ R * aV R 2) - p1V R (sc3m R) * p1V R (at_ R * aV R 3))) ∧
    ((vAlg R).d (io1Wx R D I) =
      -io1Kx1 R D I * p1V R (yQ R) + io1Kx2 R D * p1V R (xQ R) +
      (-(p1V R (w0 R) * (p1V R (at_ R) * D.zero.q0.h₇)) + p1V R (w1 R) * p1V R (at_ R * aq0R R 0) +
       p1V R (w2 R) * p1V R (at_ R * aq0R R 1) + p1V R (u1 R) * p1V R (at_ R * aq1R R 0) +
       p1V R (u2 R) * p1V R (at_ R * aq1R R 1) + p1V R (c0i R) * (p1V R (at_ R) * D.zero.v.h₇) -
       p1V R (c1i R) * p1V R (at_ R * aVR R 0) - p1V R (c2i R) * p1V R (at_ R * aVR R 1) -
       p1V R (c3i R) * p1V R (at_ R * aVR R 2))) ∧
    ((vAlg R).d (io1Wy R D I) =
      -io1Ky1 R D I * p1V R (yQ R) + io1Ky2 R D I * p1V R (xQ R) +
      (p1V R (w0 R) * p1V R (at_ R * aq0R R 1) + p1V R (u0 R) * p1V R (at_ R * aq1R R 1) +
       p1V R (u1 R) * (p1V R (at_ R) * D.inf.q1.h₇) -
       p1V R (c0i R) * p1V R (at_ R * aVR R 1) - p1V R (c1i R) * p1V R (at_ R * aVR R 2))) ∧
    ((vAlg R).d (io1Wr R D I) =
      p1V R (yP R) * io1Wx R D I - p1V R (xP R) * io1Wy R D I +
      io1Kr1 R D I * p1V R (yQ R) - io1Kr2 R D I * p1V R (xQ R) -
      (-(p1V R (sw0 R) * (p1V R (at_ R) * D.zero.q0.h₇)) + p1V R (sw1y R) * p1V R (at_ R * aq0R R 0) +
       p1V R (sw2m R) * p1V R (at_ R * aq0R R 1) + p1V R (su1y R) * p1V R (at_ R * aq1R R 0) +
       p1V R (su2m R) * p1V R (at_ R * aq1R R 1) - p1V R (su1 R) * (p1V R (at_ R) * D.inf.q1.h₇) +
       p1V R (sc0i R) * (p1V R (at_ R) * D.zero.v.h₇) - p1V R (sc1i R) * p1V R (at_ R * aVR R 0) -
       p1V R (sc2m R) * p1V R (at_ R * aVR R 1) - p1V R (sc3m R) * p1V R (at_ R * aVR R 2))) := by
  have ht := c0_t (withPin := true) R
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold io1Kx1
    rw [vd_sub, I.r20.dk₁, vd_mul_rcl R (VSpec.ofHS (HasSpec.ofLabel R (.rel5 0) rfl)).mem D.zero.v.dh₆, vd_ar5]
    unfold rel2Zero_pq PQNullAt.ofPath w0 w1 w2 u1 u2 c0i c1i c2i c3i
    simp only [p1LabelBoundary, p1V_add, p1V_sub, p1V_mul, add_mul, sub_mul, mul_assoc]; abel
  · unfold io1Ky1
    rw [vd_add, vd_sub, I.r2I.dk₁,
      vd_mul_rcl R D.inf.wSecond.h₁_spec.mem (p1V_d_c0 R (ht.mul (c0_aq0 R 2))), D.inf.wSecond.dh₁,
      vd_mul_rcl R (VSpec.ofHS (HasSpec.ofLabel R (.rel5 2) rfl)).mem (p1V_d_c0 R (c0_aV R 3)), vd_ar5]
    unfold rel2I_D1 w0 w1 u0 u1 c0i c1i
    simp only [p1LabelBoundary, p1V_add, p1V_sub, p1V_mul, add_mul, sub_mul, mul_assoc]; abel
  · unfold io1Kx2
    rw [vd_sub, p1V_d, dp_c0_m R (c0_iota1 R), dp_pA,
      vd_mul_rcl R D.zero.u.h₁_spec.mem (p1V_d_c0 R (ht.mul (c0_aq1 R 0))), D.zero.u.dh₁]
    unfold w0 w1 w2 u0 u1 u2 c0i c1i c2i c3i
    simp only [p1LabelBoundary, dot3, dot4, p1V_add, p1V_sub, p1V_mul, mul_add, mul_sub, add_mul, sub_mul, mul_assoc]; abel
  · unfold io1Ky2; rw [I.r2IL.dk₁]
    unfold rel2I_lin_path PQNullAt.ofPath w0 u0 u1 c0i c1i
    simp only [p1V_add, p1V_sub, p1V_mul, mul_assoc]; abel
  · unfold io1Kr1 io1Kx1 io1Ky1
    simp only [vd_add, vd_sub, vd_neg]
    rw [I.r20.dk₀, I.r2I.dk₀,
      vd_mul_rcl R D.inf.wSecond.h₀_spec.mem (p1V_d_c0 R (ht.mul (c0_aq0 R 2))), D.inf.wSecond.dh₀,
      vd_mul_rcl R (VSpec.ofHS (HasSpec.ofLabel R (.rel5S 0) rfl)).mem D.zero.v.dh₆, vd_rel5S,
      vd_mul_rcl R (VSpec.ofHS (HasSpec.ofLabel R (.rel5S 2) rfl)).mem (p1V_d_c0 R (c0_aV R 3)), vd_rel5S]
    have hpa := d_io1_kr1_pa R
    unfold sc0i ioSY0
    simp only [p1LabelBoundary, dP1_pA, zero_mul, mul_zero, p1V_add, p1V_sub, p1V_neg, p1V_zero, p1V_mul,
      add_mul, sub_mul, neg_mul, mul_add, mul_sub, mul_neg, mul_assoc] at hpa ⊢
    have h0 : p1V R (sw0 R * at_ R) = p1V R (sw0 R) * p1V R (at_ R) := p1V_mul R _ _
    have hcR0 : p1V R (acR R 0) * p1V R (at_ R) * D.zero.v.h₆ = p1V R (acR R 0) * (p1V R (at_ R) * D.zero.v.h₆) := mul_assoc _ _ _
    generalize I.r20.k₁ = _a; generalize I.r2I.k₁ = _b; generalize D.inf.wSecond.h₁ = _c; generalize D.zero.v.h₆ = _d
    rw [← sub_eq_zero] at hpa ⊢; rw [← hpa]; abel
  · unfold io1Kr2 io1Kx2 io1Ky2
    simp only [vd_add, vd_sub]
    rw [I.r2IL.dk₀, p1V_d, dp_m1 R (HasSpec.ofLabel R .iotaRY rfl), dp_pA, dp_pA,
      vd_mul_rcl R D.zero.u.h₀_spec.mem (p1V_d_c0 R (ht.mul (c0_aq1 R 0))), D.zero.u.dh₀]
    have hpa := d_io1_kr2_pa R
    simp only [p1LabelBoundary, p1V_add, p1V_sub, p1V_neg, p1V_mul, add_mul, sub_mul, neg_mul,
      mul_add, mul_sub, mul_neg, mul_assoc] at hpa ⊢
    generalize I.r2IL.k₁ = _a; generalize D.zero.u.h₁ = _b; generalize D.inf.q1.h₆ = _c
    rw [← sub_eq_zero]; rw [← hpa]; abel
  · unfold io1Wx io1Kx1 io1Kx2
    rw [vd_add, I.r20.dw₁, vd_mul_m1 R (VSpec.ofHS (HasSpec.ofLabel R (.rel5 0) rfl)).mem, vd_ar5, D.zero.v.dh₇]
    have h0 : p1V R (ar5 R 0) = p1V R (pA R (.rel5 0) rfl) := rfl
    unfold rel2Zero_pq PQNullAt.ofPath w0 w1 w2 u1 u2 c0i c1i c2i c3i
    simp only [p1LabelBoundary, p1V_add, p1V_sub, p1V_neg, p1V_mul, add_mul, sub_mul, neg_mul,
      mul_add, mul_sub, mul_neg, mul_assoc, h0]
    abel
  · unfold io1Wy io1Ky1 io1Ky2
    rw [vd_neg, I.r2IL.dw₁]
    unfold rel2I_lin_path PQNullAt.ofPath w0 u0 u1 c0i c1i
    simp only [p1V_add, p1V_sub, p1V_neg, p1V_mul, add_mul, sub_mul, neg_mul, mul_assoc]; abel
  · unfold io1Wr io1Wx io1Wy io1Kr1 io1Kr2
    simp only [vd_add, vd_sub, vd_neg]
    rw [I.r20.dw₀, I.r2IL.dw₀, vd_mul_m2 R (VSpec.ofHS (HasSpec.ofLabel R (.rel5S 0) rfl)).mem,
      vd_rel5S, D.zero.v.dh₇]
    have hpa := d_io1_wr_pa R
    unfold sc0i ioSY0
    simp only [p1LabelBoundary, zero_mul, mul_zero, p1V_add, p1V_sub, p1V_neg, p1V_zero, p1V_mul,
      add_mul, sub_mul, neg_mul, mul_add, mul_sub, mul_neg, mul_assoc] at hpa ⊢
    rw [← sub_eq_zero, ← hpa]; abel

lemma pD_predIota1 : pD R (predIota1 R D I) = 0 := by
  refine pVal_ext R fun j l ↦ ?_
  rw [val_pD_mkP1 R (predIota1_mem R D I)]
  change _ = 0
  by_cases hjl : j.vert = 1 ∧ l.vert = 3
  swap
  · rw [Finset.sum_eq_zero (fun i _ ↦ by
        by_cases hi : i.vert = 1
        · by_cases hj : j.vert = 1
          · rw [val_predIota1_zero R D I i l (Or.inr fun hl ↦ hjl ⟨hj, hl⟩), mul_zero]
          · rw [p1PredDelta_vert R D j i (by rw [hi]; exact hj), zero_mul]
        · rw [val_predIota1_zero R D I i l (Or.inl hi), mul_zero]),
      val_predIota1_zero R D I j l (by tauto), vd_zero, smul_zero,
      Finset.sum_eq_zero (fun i _ ↦ by
        by_cases hi : i.vert = 3
        · by_cases hl : l.vert = 3
          · rw [val_predIota1_zero R D I j i (Or.inl fun hj ↦ hjl ⟨hj, hl⟩), zero_mul]
          · rw [p1PredDelta_vert R D i l (by rw [hi]; exact Ne.symm hl), mul_zero]
        · rw [val_predIota1_zero R D I j i (Or.inr hi), zero_mul]),
      smul_zero, add_zero, sub_zero]
  rw [sum_predIdx_p1_left R _ (fun i h1 h2 h3 ↦ by
        rw [val_predIota1_zero R D I i l (Or.inl (by cases i <;> simp [PredIdx.vert] at h1 h2 h3 ⊢)), mul_zero]),
      sum_predIdx_r1_left _ (fun i hi ↦ by rw [val_predIota1_zero R D I j i (Or.inr hi), zero_mul]),
      np0_p, one_zsmul]
  have hv := val_predIota1_r1 R D I
  have hd_sw1y : (vAlg R).d (p1V R (sw1y R)) = p1V R (yP R) * p1V R (w1 R) := by
    rw [p1V_d, d_ioSY1 R (c0_aa R 0) (c0_aa R 1) (dp_pA R (.abvR 0 0) rfl) (dp_pA R (.abvR 0 1) rfl), p1V_mul]
  have hd_sw2m : (vAlg R).d (p1V R (sw2m R)) = p1V R (yP R) * p1V R (w2 R) - p1V R (xP R) * p1V R (w0 R) := by
    rw [p1V_d, d_ioSMid R (c0_aa R 0) (c0_aa R 2) (c0_aa R 1) (dp_pA R (.abvR 0 1) rfl) (dp_pA R (.abvR 0 2) rfl), p1V_sub, p1V_mul, p1V_mul, p1V_mul, p1V_mul]
  have hd_su1y : (vAlg R).d (p1V R (su1y R)) = p1V R (yP R) * p1V R (u1 R) := by
    rw [p1V_d, d_ioSY1 R (c0_ab R 0) (c0_ab R 1) (dp_pA R (.abvR 1 0) rfl) (dp_pA R (.abvR 1 1) rfl), p1V_mul]
  have hd_su2m : (vAlg R).d (p1V R (su2m R)) = p1V R (yP R) * p1V R (u2 R) - p1V R (xP R) * p1V R (u0 R) := by
    rw [p1V_d, d_ioSMid R (c0_ab R 0) (c0_ab R 2) (c0_ab R 1) (dp_pA R (.abvR 1 1) rfl) (dp_pA R (.abvR 1 2) rfl), p1V_sub, p1V_mul, p1V_mul, p1V_mul, p1V_mul]
  have hd_sc0i : (vAlg R).d (p1V R (sc0i R)) = p1V R (yP R) * p1V R (c0i R) := by
    rw [p1V_d, d_ioSY0 R (c0_ac R 0) (dp_pA R (.cR 0) rfl), p1V_mul]
  have hd_sc1i : (vAlg R).d (p1V R (sc1i R)) = p1V R (yP R) * p1V R (c1i R) := by
    rw [p1V_d, d_ioSY1 R (c0_ac R 0) (c0_ac R 1) (dp_pA R (.cR 0) rfl) (dp_pA R (.cR 1) rfl), p1V_mul]
  have hd_sc2m : (vAlg R).d (p1V R (sc2m R)) = p1V R (yP R) * p1V R (c2i R) - p1V R (xP R) * p1V R (c0i R) := by
    rw [p1V_d, d_ioSMid R (c0_ac R 0) (c0_ac R 2) (c0_ac R 1) (dp_pA R (.cR 1) rfl) (dp_pA R (.cR 2) rfl), p1V_sub, p1V_mul, p1V_mul, p1V_mul, p1V_mul]
  have hd_sc3m : (vAlg R).d (p1V R (sc3m R)) = p1V R (yP R) * p1V R (c3i R) - p1V R (xP R) * p1V R (c1i R) := by
    rw [p1V_d, d_ioSMid R (c0_ac R 1) (c0_ac R 3) (c0_ac R 2) (dp_pA R (.cR 2) rfl) (dp_pA R (.cR 3) rfl), p1V_sub, p1V_mul, p1V_mul, p1V_mul, p1V_mul]
  have hd_sw0 : (vAlg R).d (p1V R (sw0 R)) = p1V R (yP R) * p1V R (w0 R) := by rw [p1V_d, d_sw0, p1V_mul]
  have hd_su1 : (vAlg R).d (p1V R (su1 R)) = p1V R (xP R) * p1V R (u1 R) := by rw [p1V_d, d_su1, p1V_mul]
  obtain ⟨dq1, dq2, dq3, dq4, dq5, dq6, dq7, dq8, dq9⟩ := io1_d_q R D I
  cases j with
  | p1x | p1y | p1r =>
    cases l with
    | r1a k | r1b k =>
  fin_cases k <;>
        simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk, hv, p1PredDelta, PredIdx.deg, np0_p, np1_p,
          one_zsmul, neg_one_zsmul, zero_mul, mul_zero, add_zero, zero_add, sub_zero, vd_zero, vd_neg,
          neg_mul, p1V_d_c0 R (c0_w0 R), p1V_d_c0 R (c0_w1 R), p1V_d_c0 R (c0_w2 R),
          p1V_d_c0 R (c0_u0 R), p1V_d_c0 R (c0_u1 R), p1V_d_c0 R (c0_u2 R),
          hd_sw0, hd_sw1y, hd_sw2m, hd_su1y, hd_su2m, hd_su1] <;> abel
    | r1c k =>
      fin_cases k <;>
        simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk, hv, p1PredDelta, PredIdx.deg, np0_p, np1_p,
          one_zsmul, neg_one_zsmul, zero_mul, mul_zero, add_zero, zero_add, sub_zero, vd_zero, neg_mul,
          p1V_d_c0 R ((c0_iota1 R).mul (c0_ac R 0)), p1V_d_c0 R ((c0_iota1 R).mul (c0_ac R 1)),
          p1V_d_c0 R (c0_c2i R), p1V_d_c0 R (c0_c3i R),
          hd_sc0i, hd_sc1i, hd_sc2m, hd_sc3m] <;> abel
    | r1qx | r1qy | r1qr =>
      simp only [hv, p1PredDelta, PredIdx.deg, predQ0, predQ1, predV, np0_p, np1_p,
        one_zsmul, neg_one_zsmul, zero_mul, mul_zero, add_zero, zero_add, sub_zero,
        dq1, dq2, dq3, dq4, dq5, dq6, dq7, dq8, dq9,
        mul_neg, neg_mul, p1V_mul, mul_assoc] <;> abel
    | _ => simp [PredIdx.vert] at hjl
  | _ => simp [PredIdx.vert] at hjl

lemma pD_predIotaR0 :
    pD R (predIotaR0 R D) = predIota00 R D I * predXR R D - predIota01 R D I * predYR R D := by
  rw [predIotaR0, pD_zero, eq_comm, sub_eq_zero]
  unfold predIota00 predIota01 predXR predYR
  simp only [add_mul, mul_add, Fin.sum_univ_two, Fin.sum_univ_three, pSingle_mul,
    PredIdx.base, reduceCtorEq, PredIdx.r0a.injEq, PredIdx.r0b.injEq, PredIdx.r0c.injEq,
    PredIdx.r0q.injEq, PredIdx.r0qr.injEq, Fin.reduceEq, ↓reduceIte, add_zero, zero_add,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  have he : ∀ (b : PredIdx) (v : Fin 8) (x : (vAlg R).A), b.base = v →
      pSingle R (D := D) .p0 b (x * eV R v) = pSingle R .p0 b x := fun b v x hb ↦
    pVal_ext R fun j l ↦ by simp only [val_pSingle, hb]; split_ifs <;> first | rfl | simp [mul_assoc, eV_idem]
  have hc2 : (2 : Fin 3).castSucc = (2 : Fin 4) := rfl
  simp only [he _ _ _ rfl, hc2, c1i, add_assoc]

lemma pD_predIotaRY :
    pD R (predIotaRY R D) = predIota00 R D I * predYR R D - predYP R D * predIota1 R D I := by
  have he : ∀ (b : PredIdx) (v : Fin 8) (x : (vAlg R).A), b.base = v →
      pSingle R (D := D) .p0 b (x * eV R v) = pSingle R .p0 b x := fun b v x hb ↦
    pVal_ext R fun j l ↦ by simp only [val_pSingle, hb]; split_ifs <;> first | rfl | simp [mul_assoc, eV_idem]
  have he1 : ∀ (b : PredIdx) (x : (vAlg R).A),
      pSingle R (D := D) .p0 b (eV R 1 * x) = pSingle R .p0 b x := fun b x ↦
    pVal_ext R fun j l ↦ by simp only [val_pSingle]; split_ifs <;> first | rfl | simp [← mul_assoc, eV_idem]
  unfold predIotaRY
  rw [dLin_pSingle R (a := .p0) (b := .r1b 1) D.zero.u.h₁_spec.neg,
    pSingle_deltaL_zero R (fun j ↦ by by_contra h; have := p1PredDelta_wt R D j .p0 h; simp [PredIdx.wt] at this),
    sum_predIdx_r1_left _ (fun i hi ↦ by rw [p1PredDelta_vert R D (.r1b 1) i (by intro h; exact hi h.symm), mul_zero, pSingle_zero])]
  have hnp : (((-1 : ℤ).negOnePow : ℤ)) = -1 := rfl
  have hnp' : ((((0 : ℤ) - 0 + (-1)).negOnePow : ℤ)) = -1 := rfl
  have hnp'' : ((((0 : ℤ) - (-1)).negOnePow : ℤ)) = -1 := rfl
  simp only [PredIdx.deg, sub_zero, sub_self, neg_zero, zero_sub, zero_add, add_zero,
    np0_p, npm1_p, hnp, hnp', hnp'', one_zsmul, neg_one_zsmul, vd_neg, D.zero.u.dh₁,
    p1PredDelta, predQ1, mul_zero, pSingle_zero, sub_neg_eq_add,
    neg_mul, mul_neg, neg_neg, ← p1V_mul, ← mul_assoc]
  unfold predIota00 predYR predYP predIota1 mkP1Mat
  simp only [add_mul, mul_add, Fin.sum_univ_two, Fin.sum_univ_three, pSingle_mul,
    PredIdx.base, reduceCtorEq, PredIdx.r0a.injEq, PredIdx.r0b.injEq, PredIdx.r0c.injEq,
    PredIdx.r0q.injEq, PredIdx.r0qr.injEq, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk,
    ↓reduceIte, add_zero, zero_add, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.reduceEq, he _ _ _ rfl, he1, pSingle_zero, ioQ2, ioQ3, ioR2]
  have hs2 : (1 : Fin 3).succ = (2 : Fin 4) := rfl
  have hs3 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  simp only [hs2, hs3, c1i, eV_idem, ← mul_assoc, he1, mul_assoc, pSingle_sub, pSingle_add, pSingle_neg]
  abel

set_option maxHeartbeats 800000 in
lemma pD_predIotaRX :
    pD R (predIotaRX R D) = predIota01 R D I * predXR R D - predXP R D * predIota1 R D I := by
  have he : ∀ (b : PredIdx) (v : Fin 8) (x : (vAlg R).A), b.base = v →
      pSingle R (D := D) .p0 b (x * eV R v) = pSingle R .p0 b x := fun b v x hb ↦
    pVal_ext R fun j l ↦ by simp only [val_pSingle, hb]; split_ifs <;> first | rfl | simp [mul_assoc, eV_idem]
  have he1 : ∀ (b : PredIdx) (x : (vAlg R).A),
      pSingle R (D := D) .p0 b (eV R 1 * x) = pSingle R .p0 b x := fun b x ↦
    pVal_ext R fun j l ↦ by simp only [val_pSingle]; split_ifs <;> first | rfl | simp [← mul_assoc, eV_idem]
  have h1 : ∀ (b : PredIdx) (x : (vAlg R).A), b.vert = 3 → b.base = 4 → b.deg = 0 →
      VSpec R 1 4 (-1) x →
      pD R (pSingle R (D := D) .p0 b (-x)) = pSingle R .p0 b (-(vAlg R).d x) +
        pSingle R .p0 .r1qx (-(x * p1PredDelta R D b .r1qx)) +
        pSingle R .p0 .r1qy (-(x * p1PredDelta R D b .r1qy)) +
        pSingle R .p0 .r1qr (-(x * p1PredDelta R D b .r1qr)) := fun b x hbv hbb hbd hx ↦ by
    have hx' : VSpec R PredIdx.p0.base b.base (-1) (-x) := by rw [hbb]; exact hx.neg
    rw [dLin_pSingle R hx', pSingle_deltaL_zero R (fun j ↦ by by_contra h; have := p1PredDelta_wt R D j .p0 h; simp [PredIdx.wt] at this),
      sum_predIdx_r1_left _ (fun i hi ↦ by rw [p1PredDelta_vert R D b i (by rw [hbv]; exact hi.symm), mul_zero, pSingle_zero])]
    have h0 : ∀ i : PredIdx, i.wt = 0 → p1PredDelta R D b i = 0 := fun i hi ↦ by
      by_contra hne; have := p1PredDelta_wt R D b i hne; omega
    simp only [h0 (.r1a _) rfl, h0 (.r1b _) rfl, h0 (.r1c _) rfl, PredIdx.deg, hbd,
      sub_zero, sub_self, neg_zero, zero_sub, zero_add, add_zero,
      show (((-1 : ℤ).negOnePow : ℤ)) = -1 from rfl,
      np0_p, npm1_p, one_zsmul, neg_one_zsmul, vd_neg, mul_zero, pSingle_zero,
      sub_neg_eq_add, neg_mul]
    abel
  unfold predIotaRX
  simp only [pD_add]
  rw [h1 (.r1a 1) _ rfl rfl rfl D.inf.wSecond.h₁_spec,
      h1 (.r1a 2) _ rfl rfl rfl D.inf.wFirst.h₁_spec,
      h1 (.r1b 1) _ rfl rfl rfl D.inf.u.h₁_spec,
      h1 (.r1c 2) _ rfl rfl rfl (hc2Null R).h₁_spec,
      h1 (.r1c 3) _ rfl rfl rfl (hc3Null R D.inf.p0).h₁_spec,
      D.inf.wSecond.dh₁, D.inf.wFirst.dh₁, D.inf.u.dh₁, (hc2Null R).dh₁, (hc3Null R D.inf.p0).dh₁]
  simp only [p1PredDelta, predQ0, predQ1, predV, mul_neg, neg_neg, ← mul_assoc, ← p1V_mul,
    pSingle_neg]
  unfold predIota01 predXR predXP predIota1 mkP1Mat
  simp only [add_mul, mul_add, Fin.sum_univ_two, Fin.sum_univ_three, pSingle_mul,
    PredIdx.base, reduceCtorEq, PredIdx.r0a.injEq, PredIdx.r0b.injEq, PredIdx.r0c.injEq,
    PredIdx.r0q.injEq, PredIdx.r0qr.injEq, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk,
    ↓reduceIte, add_zero, zero_add, Fin.castSucc_zero,
    Fin.castSucc_one, Fin.reduceEq, he _ _ _ rfl, eV_idem, ← mul_assoc, he1, mul_assoc,
    pSingle_zero, ioQ0, ioQ1, ioR0]
  simp only [pSingle_add, pSingle_sub, pSingle_neg, eV_idem, ← mul_assoc, he1, mul_assoc]; abel

lemma pD_predIota01 : pD R (predIota01 R D I) = 0 := by
  have ht := c0_t (withPin := true) R
  have he : ∀ (a : PredIdx) (x : (vAlg R).A), a.vert = 2 → a.base = 4 → a.deg = 0 →
      VSpec R 1 4 0 x → (vAlg R).d x = 0 →
      pD R (pSingle R (D := D) .p0 a x) =
        -(pSingle R .p0 (.r0q 0) (x * p1PredDelta R D a (.r0q 0)) +
          pSingle R .p0 (.r0q 1) (x * p1PredDelta R D a (.r0q 1)) +
          pSingle R .p0 (.r0q 2) (x * p1PredDelta R D a (.r0q 2)) +
          pSingle R .p0 (.r0qr 0) (x * p1PredDelta R D a (.r0qr 0)) +
          pSingle R .p0 (.r0qr 1) (x * p1PredDelta R D a (.r0qr 1))) := fun a x hav hab had hx hdx ↦ by
    have hx' : VSpec R PredIdx.p0.base a.base 0 x := by rw [hab]; exact hx
    rw [dLin_pSingle R hx', pSingle_deltaL_zero R (fun j ↦ by by_contra h; have := p1PredDelta_wt R D j .p0 h; simp [PredIdx.wt] at this),
      sum_predIdx_r0_left _ (fun i hi ↦ by rw [p1PredDelta_vert R D a i (by rw [hav]; exact hi.symm), mul_zero, pSingle_zero])]
    have h0 : ∀ i : PredIdx, i.wt = 0 → p1PredDelta R D a i = 0 := fun i hi ↦ by
      by_contra hne; have := p1PredDelta_wt R D a i hne; omega
    simp only [h0 (.r0a _) rfl, h0 (.r0b _) rfl, h0 (.r0c _) rfl, PredIdx.deg, had,
      hdx, pSingle_zero, smul_zero, zero_add, mul_zero, add_zero, sub_self, neg_zero, np0_p, one_zsmul, zero_sub]
  have hq : ∀ (j : Fin 3) (x : (vAlg R).A), VSpec R 1 6 (-1) x →
      pD R (pSingle R (D := D) .p0 (.r0q j) x) =
        pSingle R .p0 (.r0q j) ((vAlg R).d x) -
        pSingle R .p0 (.r0qr 0) (x * p1PredDelta R D (.r0q j) (.r0qr 0)) -
        pSingle R .p0 (.r0qr 1) (x * p1PredDelta R D (.r0q j) (.r0qr 1)) := fun j x hx ↦ by
    rw [dLin_pSingle R (a := .p0) (b := .r0q j) hx, pSingle_deltaL_zero R (fun l ↦ by by_contra h; have := p1PredDelta_wt R D l .p0 h; simp [PredIdx.wt] at this),
      sum_predIdx_r0_left _ (fun i hi ↦ by rw [p1PredDelta_vert R D (.r0q j) i (by intro h; exact hi h.symm), mul_zero, pSingle_zero])]
    have h0 : ∀ i : PredIdx, i.wt ≤ 1 → p1PredDelta R D (.r0q j) i = 0 := fun i hi ↦ by
      by_contra hne; have := p1PredDelta_wt R D (.r0q j) i hne; simp [PredIdx.wt] at this hi; omega
    simp only [h0 (.r0a 0) (by decide), h0 (.r0a 1) (by decide),
      h0 (.r0b 0) (by decide), h0 (.r0b 1) (by decide),
      h0 (.r0c 0) (by decide), h0 (.r0c 1) (by decide), h0 (.r0c 2) (by decide),
      h0 (.r0q 0) (by decide), h0 (.r0q 1) (by decide), h0 (.r0q 2) (by decide),
      PredIdx.deg, sub_self, neg_zero, np0_p, one_zsmul, zero_add, mul_zero, pSingle_zero, add_zero]
    abel
  have hr : ∀ (j : Fin 2) (x : (vAlg R).A), VSpec R 1 7 (-2) x →
      pD R (pSingle R (D := D) .p0 (.r0qr j) x) = pSingle R .p0 (.r0qr j) ((vAlg R).d x) := fun j x hx ↦ by
    rw [dLin_pSingle R (a := .p0) (b := .r0qr j) hx, pSingle_deltaL_zero R (fun l ↦ by by_contra h; have := p1PredDelta_wt R D l .p0 h; simp [PredIdx.wt] at this),
      pSingle_deltaR_zero R (fun i ↦ by by_contra hne; have := p1PredDelta_wt R D (.r0qr j) i hne; cases i <;> simp [PredIdx.wt] at this)]
    simp [PredIdx.deg, np0_p]
  obtain ⟨s0, s1, s2, _, sr0, sr1, _⟩ := io0_q_specs R D I
  obtain ⟨dq1, dq2, dq3, _, _, _, dq7, _, _⟩ := io1_d_q R D I
  have hd_dp2 := cancelT_dp1_d R (VSpec.ofC0 (c0_c2i R)) (VSpec.ofHS (hs_sc2i R))
    (VClosed0.ofC0 (c0_c2i R)).closed (by rw [p1V_d, d_sc2i, p1V_mul]) (hc2tNull R)
  have hd_dp3 := cancelT_dp1_d R (VSpec.ofC0 (c0_c3i R)) (VSpec.ofHS (hs_sc3i R))
    (VClosed0.ofC0 (c0_c3i R)).closed (by rw [p1V_d, d_sc3i, p1V_mul]) (hc3tNull R D.inf.p0)
  change _ = p1V R (ar5 R 2) - (hc2Null R).h₁ * p1V R (at_ R) at hd_dp2
  change _ = (hc3tNull R D.inf.p0).h₁ - (hc3Null R D.inf.p0).h₁ * p1V R (at_ R) at hd_dp3
  unfold predIota01; simp only [pD_add]
  rw [he (.r0a 0) _ rfl rfl rfl (VSpec.ofC0 (c0_w0 R)) (p1V_d_c0 R (c0_w0 R)),
      he (.r0b 0) _ rfl rfl rfl (VSpec.ofC0 (c0_u1 R)) (p1V_d_c0 R (c0_u1 R)),
      he (.r0c 0) _ rfl rfl rfl (VSpec.ofC0 ((c0_iota1 R).mul (c0_ac R 0))) (p1V_d_c0 R ((c0_iota1 R).mul (c0_ac R 0))),
      he (.r0c 1) _ rfl rfl rfl (VSpec.ofC0 ((c0_iota1 R).mul (c0_ac R 1))) (p1V_d_c0 R ((c0_iota1 R).mul (c0_ac R 1))),
      hq 0 _ s0, hq 1 _ s1, hq 2 _ s2, hr 0 _ sr0, hr 1 _ sr1]
  have hd_q0 : (vAlg R).d (ioQ0 R D I) =
      p1V R (w0 R) * (p1V R (at_ R) * D.zero.q0.h₆) + p1V R (u1 R) * (p1V R (at_ R) * p1V R (aq1 R 0)) -
      p1V R (c0i R) * (p1V R (at_ R) * D.zero.v.h₆) - p1V R (c1i R) * (p1V R (at_ R) * p1V R (aV R 0)) := by
    unfold ioQ0; simp only [vd_add, vd_sub]
    rw [dq1, vd_mul_rcl R D.inf.wSecond.h₁_spec.mem (p1V_d_c0 R (ht.mul (c0_aq0 R 0))), D.inf.wSecond.dh₁,
      vd_mul_rcl R D.inf.wFirst.h₁_spec.mem (p1V_d_c0 R (ht.mul (c0_aq0 R 1))), D.inf.wFirst.dh₁,
      vd_mul_rcl R D.inf.u.h₁_spec.mem (p1V_d_c0 R (ht.mul (c0_aq1 R 1))), D.inf.u.dh₁,
      vd_mul_rcl R (hc2Null R).h₁_spec.mem (p1V_d_c0 R (ht.mul (c0_aV R 1))), (hc2Null R).dh₁,
      vd_mul_rcl R (hc3Null R D.inf.p0).h₁_spec.mem (p1V_d_c0 R (ht.mul (c0_aV R 2))), (hc3Null R D.inf.p0).dh₁]
    simp only [p1V_mul, mul_assoc]; abel
  have hd_q1 : (vAlg R).d (ioQ1 R D) =
      p1V R (w0 R) * (p1V R (at_ R) * p1V R (aq0 R 0)) + p1V R (u1 R) * (p1V R (at_ R) * p1V R (aq1 R 1)) -
      p1V R (c0i R) * (p1V R (at_ R) * p1V R (aV R 0)) - p1V R (c1i R) * (p1V R (at_ R) * p1V R (aV R 1)) := by
    unfold ioQ1; simp only [vd_add, vd_sub]
    rw [dq3, vd_mul_rcl R D.inf.wSecond.h₁_spec.mem (p1V_d_c0 R (ht.mul (c0_aq0 R 1))), D.inf.wSecond.dh₁,
      vd_mul_rcl R D.inf.wFirst.h₁_spec.mem (p1V_d_c0 R (ht.mul (c0_aq0 R 2))), D.inf.wFirst.dh₁,
      vd_mul_rcl R D.inf.u.h₁_spec.mem (p1V_d_c0 R (ht.mul (c0_aq1 R 2))), D.inf.u.dh₁,
      vd_mul_rcl R (hc2Null R).h₁_spec.mem (p1V_d_c0 R (ht.mul (c0_aV R 2))), (hc2Null R).dh₁,
      vd_mul_rcl R (hc3Null R D.inf.p0).h₁_spec.mem (p1V_d_c0 R (ht.mul (c0_aV R 3))), (hc3Null R D.inf.p0).dh₁]
    simp only [p1V_mul, mul_assoc]; abel
  have hd_q2 : (vAlg R).d (ioQ2 R D I) =
      p1V R (w0 R) * (p1V R (at_ R) * p1V R (aq0 R 1)) + p1V R (u1 R) * (p1V R (at_ R) * p1V R (aq1 R 2)) -
      p1V R (c0i R) * (p1V R (at_ R) * p1V R (aV R 1)) - p1V R (c1i R) * (p1V R (at_ R) * p1V R (aV R 2)) := by
    unfold ioQ2; rw [vd_sub, dq2, vd_mul_rcl R D.zero.u.h₁_spec.mem (p1V_d_c0 R (ht.mul (c0_aq1 R 1))), D.zero.u.dh₁]
    simp only [p1V_mul, mul_assoc]; abel
  have hd_r0 : (vAlg R).d (ioR0 R D I) = -(ioQ0 R D I * p1V R (yQ R)) + ioQ1 R D * p1V R (xQ R) -
      p1V R (w0 R) * (p1V R (at_ R) * D.zero.q0.h₇) + p1V R (u1 R) * (p1V R (at_ R) * p1V R (aq1R R 0)) +
      p1V R (c0i R) * (p1V R (at_ R) * D.zero.v.h₇) - p1V R (c1i R) * (p1V R (at_ R) * p1V R (aVR R 0)) := by
    unfold ioR0 ioQ0 ioQ1; simp only [vd_add, vd_sub]
    rw [dq7, vd_mul_m1 R D.inf.wSecond.h₁_spec.mem, D.inf.wSecond.dh₁,
      vd_mul_m1 R D.inf.wFirst.h₁_spec.mem, D.inf.wFirst.dh₁,
      vd_mul_m1 R D.inf.u.h₁_spec.mem, D.inf.u.dh₁,
      vd_mul_m1 R (hc2Null R).h₁_spec.mem, (hc2Null R).dh₁,
      vd_mul_m1 R (hc3Null R D.inf.p0).h₁_spec.mem, (hc3Null R D.inf.p0).dh₁]
    simp only [p1V_d, dp_c0_m R ht, dp_pA, p1LabelBoundary]
    simp only [p1V_sub, p1V_mul, add_mul, sub_mul, neg_mul, mul_sub, mul_add, mul_neg, mul_assoc]; abel
  have hd_r1 : (vAlg R).d (ioR1 R D I) = -(ioQ1 R D * p1V R (yQ R)) + ioQ2 R D I * p1V R (xQ R) +
      p1V R (w0 R) * (p1V R (at_ R) * p1V R (aq0R R 0)) + p1V R (u1 R) * (p1V R (at_ R) * p1V R (aq1R R 1)) -
      p1V R (c0i R) * (p1V R (at_ R) * p1V R (aVR R 0)) - p1V R (c1i R) * (p1V R (at_ R) * p1V R (aVR R 1)) := by
    unfold ioR1 ioQ1 ioQ2 io1Kx2 io1Ky1; simp only [vd_add, vd_sub, vd_neg]
    rw [I.r2I.dw₁, vd_mul_m1 R D.inf.wSecond.h₁_spec.mem, D.inf.wSecond.dh₁,
      vd_mul_m1 R D.zero.u.h₁_spec.mem, D.zero.u.dh₁,
      vd_mul_m1 R (hc2Null R).h₁_spec.mem, (hc2Null R).dh₁,
      vd_mul_rcl R (cancelT_dp1_spec R (VSpec.ofC0 (c0_c2i R)) (hc2tNull R)).mem (p1V_d_c0 R ((c0_aV R 3).mul (c0_xQ R))), hd_dp2,
      vd_mul_rcl R (cancelT_dp1_spec R (VSpec.ofC0 (c0_c3i R)) (hc3tNull R D.inf.p0)).mem (p1V_d_c0 R ((c0_aV R 3).mul (c0_yQ R))), hd_dp3]
    unfold rel2Inf_pq PQNullAt.ofPath w0 w1 u0 u1 c0i c1i
    simp only [p1V_d, dp_c0_m R ht, dp_pA, p1LabelBoundary]
    simp only [p1V_add, p1V_sub, p1V_mul, add_mul, sub_mul, neg_mul, mul_add, mul_sub, mul_neg, mul_assoc]
    generalize I.r2I.k₁ = _k1; generalize D.inf.wSecond.h₁ = _w2; generalize D.inf.wFirst.h₁ = _w1
    generalize D.inf.u.h₁ = _ui; generalize D.zero.u.h₁ = _uz; generalize (hc2Null R).h₁ = _c2
    generalize (hc3Null R D.inf.p0).h₁ = _c3; abel
  simp only [p1PredDelta, qR0S, qR0R, predQ0, predQ1, predV, Fin.castSucc_zero, Fin.castSucc_one,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, mul_zero, pSingle_zero, add_zero, zero_add,
    hd_q0, hd_q1, hd_q2, hd_r0, hd_r1, mul_neg, neg_neg, pSingle_add, pSingle_sub, pSingle_neg]
  abel

lemma pD_predIota00 : pD R (predIota00 R D I) = 0 := by
  have ht := c0_t (withPin := true) R
  have he : ∀ (a : PredIdx) (x : (vAlg R).A), a.vert = 2 → a.base = 4 → a.deg = 0 →
      VSpec R 1 4 0 x → (vAlg R).d x = 0 →
      pD R (pSingle R (D := D) .p0 a x) =
        -(pSingle R .p0 (.r0q 0) (x * p1PredDelta R D a (.r0q 0)) +
          pSingle R .p0 (.r0q 1) (x * p1PredDelta R D a (.r0q 1)) +
          pSingle R .p0 (.r0q 2) (x * p1PredDelta R D a (.r0q 2)) +
          pSingle R .p0 (.r0qr 0) (x * p1PredDelta R D a (.r0qr 0)) +
          pSingle R .p0 (.r0qr 1) (x * p1PredDelta R D a (.r0qr 1))) := fun a x hav hab had hx hdx ↦ by
    have hx' : VSpec R PredIdx.p0.base a.base 0 x := by rw [hab]; exact hx
    rw [dLin_pSingle R hx', pSingle_deltaL_zero R (fun j ↦ by by_contra h; have := p1PredDelta_wt R D j .p0 h; simp [PredIdx.wt] at this),
      sum_predIdx_r0_left _ (fun i hi ↦ by rw [p1PredDelta_vert R D a i (by rw [hav]; exact hi.symm), mul_zero, pSingle_zero])]
    have h0 : ∀ i : PredIdx, i.wt = 0 → p1PredDelta R D a i = 0 := fun i hi ↦ by
      by_contra hne; have := p1PredDelta_wt R D a i hne; omega
    simp only [h0 (.r0a _) rfl, h0 (.r0b _) rfl, h0 (.r0c _) rfl, PredIdx.deg, had,
      hdx, pSingle_zero, smul_zero, zero_add, mul_zero, add_zero, sub_self, neg_zero, np0_p, one_zsmul, zero_sub]
  have hq : ∀ (j : Fin 3) (x : (vAlg R).A), VSpec R 1 6 (-1) x →
      pD R (pSingle R (D := D) .p0 (.r0q j) x) =
        pSingle R .p0 (.r0q j) ((vAlg R).d x) -
        pSingle R .p0 (.r0qr 0) (x * p1PredDelta R D (.r0q j) (.r0qr 0)) -
        pSingle R .p0 (.r0qr 1) (x * p1PredDelta R D (.r0q j) (.r0qr 1)) := fun j x hx ↦ by
    rw [dLin_pSingle R (a := .p0) (b := .r0q j) hx, pSingle_deltaL_zero R (fun l ↦ by by_contra h; have := p1PredDelta_wt R D l .p0 h; simp [PredIdx.wt] at this),
      sum_predIdx_r0_left _ (fun i hi ↦ by rw [p1PredDelta_vert R D (.r0q j) i (by intro h; exact hi h.symm), mul_zero, pSingle_zero])]
    have h0 : ∀ i : PredIdx, i.wt ≤ 1 → p1PredDelta R D (.r0q j) i = 0 := fun i hi ↦ by
      by_contra hne; have := p1PredDelta_wt R D (.r0q j) i hne; simp [PredIdx.wt] at this hi; omega
    simp only [h0 (.r0a 0) (by decide), h0 (.r0a 1) (by decide),
      h0 (.r0b 0) (by decide), h0 (.r0b 1) (by decide),
      h0 (.r0c 0) (by decide), h0 (.r0c 1) (by decide), h0 (.r0c 2) (by decide),
      h0 (.r0q 0) (by decide), h0 (.r0q 1) (by decide), h0 (.r0q 2) (by decide),
      PredIdx.deg, sub_self, neg_zero, np0_p, one_zsmul, zero_add, mul_zero, pSingle_zero, add_zero]
    abel
  have hr : ∀ (j : Fin 2) (x : (vAlg R).A), VSpec R 1 7 (-2) x →
      pD R (pSingle R (D := D) .p0 (.r0qr j) x) = pSingle R .p0 (.r0qr j) ((vAlg R).d x) := fun j x hx ↦ by
    rw [dLin_pSingle R (a := .p0) (b := .r0qr j) hx, pSingle_deltaL_zero R (fun l ↦ by by_contra h; have := p1PredDelta_wt R D l .p0 h; simp [PredIdx.wt] at this),
      pSingle_deltaR_zero R (fun i ↦ by by_contra hne; have := p1PredDelta_wt R D (.r0qr j) i hne; cases i <;> simp [PredIdx.wt] at this)]
    simp [PredIdx.deg, np0_p]
  obtain ⟨_, s1, s2, s3, _, sr1, sr2⟩ := io0_q_specs R D I
  obtain ⟨_, dq2, dq3, dq4, _, _, _, dq8, _⟩ := io1_d_q R D I
  have hd_dp2 := cancelT_dp1_d R (VSpec.ofC0 (c0_c2i R)) (VSpec.ofHS (hs_sc2i R))
    (VClosed0.ofC0 (c0_c2i R)).closed (by rw [p1V_d, d_sc2i, p1V_mul]) (hc2tNull R)
  have hd_dp3 := cancelT_dp1_d R (VSpec.ofC0 (c0_c3i R)) (VSpec.ofHS (hs_sc3i R))
    (VClosed0.ofC0 (c0_c3i R)).closed (by rw [p1V_d, d_sc3i, p1V_mul]) (hc3tNull R D.inf.p0)
  change _ = p1V R (ar5 R 2) - (hc2Null R).h₁ * p1V R (at_ R) at hd_dp2
  change _ = (hc3tNull R D.inf.p0).h₁ - (hc3Null R D.inf.p0).h₁ * p1V R (at_ R) at hd_dp3
  unfold predIota00; simp only [pD_add]
  rw [he (.r0a 1) _ rfl rfl rfl (VSpec.ofC0 (c0_w0 R)) (p1V_d_c0 R (c0_w0 R)),
      he (.r0b 1) _ rfl rfl rfl (VSpec.ofC0 (c0_u1 R)) (p1V_d_c0 R (c0_u1 R)),
      he (.r0c 1) _ rfl rfl rfl (VSpec.ofC0 ((c0_iota1 R).mul (c0_ac R 0))) (p1V_d_c0 R ((c0_iota1 R).mul (c0_ac R 0))),
      he (.r0c 2) _ rfl rfl rfl (VSpec.ofC0 ((c0_iota1 R).mul (c0_ac R 1))) (p1V_d_c0 R ((c0_iota1 R).mul (c0_ac R 1))),
      hq 0 _ s1, hq 1 _ s2, hq 2 _ s3, hr 0 _ sr1, hr 1 _ sr2]
  have hd_q1 : (vAlg R).d (ioQ1 R D) =
      p1V R (w0 R) * (p1V R (at_ R) * p1V R (aq0 R 0)) + p1V R (u1 R) * (p1V R (at_ R) * p1V R (aq1 R 1)) -
      p1V R (c0i R) * (p1V R (at_ R) * p1V R (aV R 0)) - p1V R (c1i R) * (p1V R (at_ R) * p1V R (aV R 1)) := by
    unfold ioQ1; simp only [vd_add, vd_sub]
    rw [dq3, vd_mul_rcl R D.inf.wSecond.h₁_spec.mem (p1V_d_c0 R (ht.mul (c0_aq0 R 1))), D.inf.wSecond.dh₁,
      vd_mul_rcl R D.inf.wFirst.h₁_spec.mem (p1V_d_c0 R (ht.mul (c0_aq0 R 2))), D.inf.wFirst.dh₁,
      vd_mul_rcl R D.inf.u.h₁_spec.mem (p1V_d_c0 R (ht.mul (c0_aq1 R 2))), D.inf.u.dh₁,
      vd_mul_rcl R (hc2Null R).h₁_spec.mem (p1V_d_c0 R (ht.mul (c0_aV R 2))), (hc2Null R).dh₁,
      vd_mul_rcl R (hc3Null R D.inf.p0).h₁_spec.mem (p1V_d_c0 R (ht.mul (c0_aV R 3))), (hc3Null R D.inf.p0).dh₁]
    simp only [p1V_mul, mul_assoc]; abel
  have hd_q2 : (vAlg R).d (ioQ2 R D I) =
      p1V R (w0 R) * (p1V R (at_ R) * p1V R (aq0 R 1)) + p1V R (u1 R) * (p1V R (at_ R) * p1V R (aq1 R 2)) -
      p1V R (c0i R) * (p1V R (at_ R) * p1V R (aV R 1)) - p1V R (c1i R) * (p1V R (at_ R) * p1V R (aV R 2)) := by
    unfold ioQ2; rw [vd_sub, dq2, vd_mul_rcl R D.zero.u.h₁_spec.mem (p1V_d_c0 R (ht.mul (c0_aq1 R 1))), D.zero.u.dh₁]
    simp only [p1V_mul, mul_assoc]; abel
  have hd_q3 : (vAlg R).d (ioQ3 R D I) =
      p1V R (w0 R) * (p1V R (at_ R) * p1V R (aq0 R 2)) + p1V R (u1 R) * (p1V R (at_ R) * D.inf.q1.h₆) -
      p1V R (c0i R) * (p1V R (at_ R) * p1V R (aV R 2)) - p1V R (c1i R) * (p1V R (at_ R) * p1V R (aV R 3)) := by
    unfold ioQ3; rw [vd_sub, dq4, vd_mul_rcl R D.zero.u.h₁_spec.mem (p1V_d_c0 R (ht.mul (c0_aq1 R 2))), D.zero.u.dh₁]
    simp only [p1V_mul, mul_assoc]; abel
  have hd_r1 : (vAlg R).d (ioR1 R D I) = -(ioQ1 R D * p1V R (yQ R)) + ioQ2 R D I * p1V R (xQ R) +
      p1V R (w0 R) * (p1V R (at_ R) * p1V R (aq0R R 0)) + p1V R (u1 R) * (p1V R (at_ R) * p1V R (aq1R R 1)) -
      p1V R (c0i R) * (p1V R (at_ R) * p1V R (aVR R 0)) - p1V R (c1i R) * (p1V R (at_ R) * p1V R (aVR R 1)) := by
    unfold ioR1 ioQ1 ioQ2 io1Kx2 io1Ky1; simp only [vd_add, vd_sub, vd_neg]
    rw [I.r2I.dw₁, vd_mul_m1 R D.inf.wSecond.h₁_spec.mem, D.inf.wSecond.dh₁,
      vd_mul_m1 R D.zero.u.h₁_spec.mem, D.zero.u.dh₁,
      vd_mul_m1 R (hc2Null R).h₁_spec.mem, (hc2Null R).dh₁,
      vd_mul_rcl R (cancelT_dp1_spec R (VSpec.ofC0 (c0_c2i R)) (hc2tNull R)).mem (p1V_d_c0 R ((c0_aV R 3).mul (c0_xQ R))), hd_dp2,
      vd_mul_rcl R (cancelT_dp1_spec R (VSpec.ofC0 (c0_c3i R)) (hc3tNull R D.inf.p0)).mem (p1V_d_c0 R ((c0_aV R 3).mul (c0_yQ R))), hd_dp3]
    unfold rel2Inf_pq PQNullAt.ofPath w0 w1 u0 u1 c0i c1i
    simp only [p1V_d, dp_c0_m R ht, dp_pA, p1LabelBoundary]
    simp only [p1V_add, p1V_sub, p1V_mul, add_mul, sub_mul, mul_add, mul_sub, mul_assoc]
    generalize I.r2I.k₁ = _k1; generalize D.inf.wSecond.h₁ = _w2; generalize D.inf.wFirst.h₁ = _w1
    generalize D.inf.u.h₁ = _ui; generalize D.zero.u.h₁ = _uz; generalize (hc2Null R).h₁ = _c2
    generalize (hc3Null R D.inf.p0).h₁ = _c3; abel
  have hd_r2 : (vAlg R).d (ioR2 R D I) = -(ioQ2 R D I * p1V R (yQ R)) + ioQ3 R D I * p1V R (xQ R) +
      p1V R (w0 R) * (p1V R (at_ R) * p1V R (aq0R R 1)) + p1V R (u1 R) * (p1V R (at_ R) * D.inf.q1.h₇) -
      p1V R (c0i R) * (p1V R (at_ R) * p1V R (aVR R 1)) - p1V R (c1i R) * (p1V R (at_ R) * p1V R (aVR R 2)) := by
    unfold ioR2 ioQ2 ioQ3; rw [vd_sub, dq8, vd_mul_m1 R D.zero.u.h₁_spec.mem, D.zero.u.dh₁]
    simp only [p1V_d, dp_c0_m R ht, dp_pA, p1LabelBoundary]
    simp only [p1V_sub, p1V_mul, sub_mul, mul_sub, neg_mul, mul_neg, mul_assoc]; abel
  have hc2 : (2 : Fin 3).castSucc = (2 : Fin 4) := rfl
  have hs3 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  simp only [p1PredDelta, qR0S, qR0R, predQ0, predQ1, predV, Fin.castSucc_zero, Fin.castSucc_one,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hc2, hs3, mul_zero, pSingle_zero, add_zero, zero_add,
    hd_q1, hd_q2, hd_q3, hd_r1, hd_r2, mul_neg, neg_neg, pSingle_add, pSingle_sub, pSingle_neg, c1i]
  abel

end PredIotaDef

/-! ## Section 3: `predRel5` and `predRel5S` -/

section PredRel5

variable (R : Type) [CommRing R] (D : PredData R)

/-- Predecessor `rel5̃ k : P(1)₁ → H̃` (`k : Fin 4`, deg `-1`). -/
def predRel5 : Fin 4 → PMat R D
  | 0 => mkP1Mat R D .h (p1V R (ar5 R 0)) 0 (p1V R (pA R (.rel5S 0) rfl))
  | 1 => mkP1Mat R D .h (p1V R (ar5 R 1)) 0 (p1V R (pA R (.rel5S 1) rfl))
  | 2 => mkP1Mat R D .h (p1V R (ar5 R 2)) (p1V R (ar5 R 0)) (-p1V R (pA R (.rel5S 4) rfl))
  | 3 => mkP1Mat R D .h (p1V R (ar5 R 3)) (p1V R (ar5 R 1)) (-p1V R (pA R (.rel5S 5) rfl))

/-- Predecessor `rel5̃S k : P(1)₀ → H̃` (`k : Fin 6`, deg `-2`): strictly zero except `k = 2, 3`. -/
def predRel5S : Fin 6 → PMat R D
  | 2 => pSingle R .p0 .h (cancelT_dp1 R (hc2tNull R))
  | 3 => pSingle R .p0 .h (cancelT_dp1 R (hc3tNull R D.inf.p0))
  | _ => 0

lemma predRel5_mem (k : Fin 4) : predRel5 R D k ∈ TwistEnd.gr (p1PredData R D) (-1) := by
  fin_cases k
  · exact mkP1Mat_mem' R (m := -1) .h (VSpec.ofHS (HasSpec.ofLabel R (.rel5 0) rfl)) VSpec.zero (VSpec.ofHS (HasSpec.ofLabel R (.rel5S 0) rfl))
  · exact mkP1Mat_mem' R (m := -1) .h (VSpec.ofHS (HasSpec.ofLabel R (.rel5 1) rfl)) VSpec.zero (VSpec.ofHS (HasSpec.ofLabel R (.rel5S 1) rfl))
  · exact mkP1Mat_mem' R (m := -1) .h (VSpec.ofHS (HasSpec.ofLabel R (.rel5 2) rfl)) (VSpec.ofHS (HasSpec.ofLabel R (.rel5 0) rfl)) (VSpec.ofHS (HasSpec.ofLabel R (.rel5S 4) rfl)).neg
  · exact mkP1Mat_mem' R (m := -1) .h (VSpec.ofHS (HasSpec.ofLabel R (.rel5 3) rfl)) (VSpec.ofHS (HasSpec.ofLabel R (.rel5 1) rfl)) (VSpec.ofHS (HasSpec.ofLabel R (.rel5S 5) rfl)).neg

lemma predRel5S_mem (k : Fin 6) : predRel5S R D k ∈ TwistEnd.gr (p1PredData R D) (-2) := by
  fin_cases k
  · exact Submodule.zero_mem _
  · exact Submodule.zero_mem _
  · exact pSingle_mem_spec R (cancelT_dp1_spec R (VSpec.ofC0 (c0_c2i R)) (hc2tNull R))
  · exact pSingle_mem_spec R (cancelT_dp1_spec R (VSpec.ofC0 (c0_c3i R)) (hc3tNull R D.inf.p0))
  · exact Submodule.zero_mem _
  · exact Submodule.zero_mem _

private lemma predIota1_mul_c (I : PredIotaData R D) (k : Fin 4) :
    predIota1 R D I * predC R D k =
      match k with
      | 0 => mkP1Mat R D .e (p1V R (c0i R)) 0 (p1V R (sc0i R))
      | 1 => mkP1Mat R D .e (p1V R (c1i R)) 0 (p1V R (sc1i R))
      | 2 => mkP1Mat R D .e (p1V R (c2i R)) (p1V R (c0i R)) (p1V R (sc2m R))
      | 3 => mkP1Mat R D .e (p1V R (c3i R)) (p1V R (c1i R)) (p1V R (sc3m R)) := by
  have he : ∀ (a : PredIdx) (x : (vAlg R).A),
      pSingle R (D := D) a .e (x * eV R 4) = pSingle R a .e x := fun a x ↦
    pVal_ext R fun j l ↦ by simp only [val_pSingle]; split_ifs <;> first | rfl | simp [mul_assoc, eV_idem]
  unfold predIota1 predC mkP1Mat
  fin_cases k <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk, add_mul, pSingle_mul,
    PredIdx.base, reduceCtorEq, PredIdx.r1c.injEq, Fin.reduceEq, ↓reduceIte, add_zero, zero_add, he, pSingle_zero]

private lemma mkP1Mat_e_mul_s (fx fy s : (vAlg R).A) (c : PA R) (hc : Closed0 R 4 5 c) :
    mkP1Mat R D .e fx fy s * pSingle R .e .h (p1V R c) =
      mkP1Mat R D .h (fx * p1V R c) (fy * p1V R c) (s * p1V R c) := by
  have he4 : eV R 4 * p1V R c = p1V R c := (VSpec.ofC0 hc).left
  unfold mkP1Mat; simp only [add_mul, pSingle_mul, PredIdx.base, ↓reduceIte, mul_assoc, he4, pSingle_zero]

private lemma pD_mkP1Mat_h {fx fy s : (vAlg R).A}
    (hfx : VSpec R 1 5 (-1) fx) (hfy : VSpec R 1 5 (-1) fy) (hs : VSpec R 0 5 (-2) s) :
    pD R (mkP1Mat R D .h fx fy s) =
      mkP1Mat R D .h ((vAlg R).d fx) ((vAlg R).d fy)
        (p1V R (yP R) * fx - p1V R (xP R) * fy - (vAlg R).d s) := by
  unfold mkP1Mat; simp only [pD_add]
  rw [dLin_pSingle R (a := .p1x) (b := .h) hfx,
      dLin_pSingle R (a := .p1y) (b := .h) hfy,
      dLin_pSingle R (a := .p1r) (b := .h) hs]
  have hL : ∀ (a : PredIdx) (x : (vAlg R).A), a = .p1x ∨ a = .p1y ∨ a = .p1r →
      ∑ j : PredIdx, pSingle R (D := D) j .h (p1PredDelta R D j a * x) =
        pSingle R .p1r .h (p1PredDelta R D .p1r a * x) := fun a x ha ↦
    Finset.sum_eq_single (PredIdx.p1r) (fun j _ hj ↦ by
      rw [show p1PredDelta R D j a = 0 from by
          rcases ha with rfl | rfl | rfl <;>
            (by_cases hjv : j.vert = 1
             · cases j with | p1r => exact absurd rfl hj | p1x | p1y => rfl | _ => simp [PredIdx.vert] at hjv
             · exact p1PredDelta_vert R D j _ hjv),
        zero_mul, pSingle_zero]) (by simp)
  have hRh : ∀ a x, ∑ l : PredIdx, pSingle R (D := D) a l (x * p1PredDelta R D .h l) = 0 :=
    fun a x ↦ Finset.sum_eq_zero fun l _ ↦ by cases l <;> simp [p1PredDelta, pSingle_zero]
  rw [hL .p1x _ (Or.inl rfl), hL .p1y _ (Or.inr (Or.inl rfl)), hL .p1r _ (Or.inr (Or.inr rfl)), hRh, hRh, hRh]
  simp only [p1PredDelta, PredIdx.deg, np0_p, np1_p, one_zsmul, neg_one_zsmul, zero_mul, pSingle_zero,
    smul_zero, sub_zero, zero_add, add_zero, neg_mul, pSingle_sub, pSingle_neg]; abel

lemma pD_predRel5 (I : PredIotaData R D) :
    (pD R (predRel5 R D 0) = predIota1 R D I * predC R D 0 * predT R D) ∧
    (pD R (predRel5 R D 1) = predIota1 R D I * predC R D 1 * predT R D - predPa0 R D * predG R D) ∧
    (pD R (predRel5 R D 2) = predIota1 R D I * predC R D 2 * predT R D) ∧
    (pD R (predRel5 R D 3) = predIota1 R D I * predC R D 3 * predT R D - predPa1 R D * predG R D) := by
  have ht := c0_t (withPin := true) R; have hg := c0_g (withPin := true) R
  have hmk : ∀ a₁ b₁ c₁ a₂ b₂ c₂ : (vAlg R).A, a₁ = a₂ → b₁ = b₂ → c₁ = c₂ →
      mkP1Mat R D .h a₁ b₁ c₁ = mkP1Mat R D .h a₂ b₂ c₂ := by
    rintro _ _ _ _ _ _ rfl rfl rfl; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [predIota1_mul_c, predRel5, predT, mkP1Mat_e_mul_s R D _ _ _ _ ht,
      pD_mkP1Mat_h R D (VSpec.ofHS (HasSpec.ofLabel R (.rel5 0) rfl)) VSpec.zero (VSpec.ofHS (HasSpec.ofLabel R (.rel5S 0) rfl))]
    refine hmk _ _ _ _ _ _ ?_ ?_ ?_
    · rw [vd_ar5]; simp [p1LabelBoundary, c0i, p1V_mul]
    · simp [vd_zero]
    · rw [vd_rel5S]; simp only [p1LabelBoundary, sc0i, ioSY0, zero_mul, mul_zero, p1V_zero, p1V_add, p1V_sub, p1V_neg, p1V_mul, add_mul, neg_mul, mul_assoc]; abel
  · rw [predIota1_mul_c, predRel5, predT, predG, predPa0, mkP1Mat_e_mul_s R D _ _ _ _ ht, mkP1Mat_e_mul_s R D _ _ _ _ hg,
      pD_mkP1Mat_h R D (VSpec.ofHS (HasSpec.ofLabel R (.rel5 1) rfl)) VSpec.zero (VSpec.ofHS (HasSpec.ofLabel R (.rel5S 1) rfl))]
    rw [show mkP1Mat R D .h (p1V R (c1i R) * p1V R (at_ R)) (0 * p1V R (at_ R)) (p1V R (sc1i R) * p1V R (at_ R)) -
        mkP1Mat R D .h (p1V R (pa0 R) * p1V R (ag R)) (0 * p1V R (ag R)) (p1V R (spa0 R) * p1V R (ag R)) =
      mkP1Mat R D .h (p1V R (c1i R) * p1V R (at_ R) - p1V R (pa0 R) * p1V R (ag R)) 0
        (p1V R (sc1i R) * p1V R (at_ R) - p1V R (spa0 R) * p1V R (ag R)) by
      unfold mkP1Mat; simp only [zero_mul, pSingle_zero, pSingle_sub]; abel]
    refine hmk _ _ _ _ _ _ ?_ ?_ ?_
    · rw [vd_ar5]; simp [p1LabelBoundary, c1i, p1V_sub, p1V_mul]
    · exact vd_zero R
    · rw [vd_rel5S]; simp only [p1LabelBoundary, sc1i, ioSY1, zero_mul, mul_zero, p1V_zero, p1V_add, p1V_sub, p1V_neg, p1V_mul, add_mul, sub_mul, neg_mul, mul_assoc]; abel
  · rw [predIota1_mul_c, predRel5, predT, mkP1Mat_e_mul_s R D _ _ _ _ ht,
      pD_mkP1Mat_h R D (VSpec.ofHS (HasSpec.ofLabel R (.rel5 2) rfl)) (VSpec.ofHS (HasSpec.ofLabel R (.rel5 0) rfl)) (VSpec.ofHS (HasSpec.ofLabel R (.rel5S 4) rfl)).neg]
    refine hmk _ _ _ _ _ _ ?_ ?_ ?_
    · rw [vd_ar5]; simp [p1LabelBoundary, c2i, p1V_mul]
    · rw [vd_ar5]; simp [p1LabelBoundary, c0i, p1V_mul]
    · rw [vd_neg, vd_rel5S]; simp only [p1LabelBoundary, sc2m, ioSMid, zero_mul, p1V_zero, p1V_add, p1V_sub, p1V_neg, p1V_mul, add_mul, sub_mul, neg_mul, mul_assoc]; abel
  · rw [predIota1_mul_c, predRel5, predT, predG, predPa1, mkP1Mat_e_mul_s R D _ _ _ _ ht, mkP1Mat_e_mul_s R D _ _ _ _ hg,
      pD_mkP1Mat_h R D (VSpec.ofHS (HasSpec.ofLabel R (.rel5 3) rfl)) (VSpec.ofHS (HasSpec.ofLabel R (.rel5 1) rfl)) (VSpec.ofHS (HasSpec.ofLabel R (.rel5S 5) rfl)).neg]
    rw [show mkP1Mat R D .h (p1V R (c3i R) * p1V R (at_ R)) (p1V R (c1i R) * p1V R (at_ R)) (p1V R (sc3m R) * p1V R (at_ R)) -
        mkP1Mat R D .h (p1V R (pa1 R) * p1V R (ag R)) (p1V R (pa0 R) * p1V R (ag R)) (-p1V R (spa1 R) * p1V R (ag R)) =
      mkP1Mat R D .h (p1V R (c3i R) * p1V R (at_ R) - p1V R (pa1 R) * p1V R (ag R))
        (p1V R (c1i R) * p1V R (at_ R) - p1V R (pa0 R) * p1V R (ag R))
        (p1V R (sc3m R) * p1V R (at_ R) + p1V R (spa1 R) * p1V R (ag R)) by
      unfold mkP1Mat; simp only [neg_mul, pSingle_neg, pSingle_sub, pSingle_add]; abel]
    refine hmk _ _ _ _ _ _ ?_ ?_ ?_
    · rw [vd_ar5]; simp [p1LabelBoundary, c3i, p1V_sub, p1V_mul]
    · rw [vd_ar5]; simp [p1LabelBoundary, c1i, p1V_sub, p1V_mul]
    · rw [vd_neg, vd_rel5S]; simp only [p1LabelBoundary, sc3m, ioSMid, zero_mul, p1V_zero, p1V_add, p1V_sub, p1V_neg, p1V_mul, add_mul, sub_mul, neg_mul, mul_assoc]; abel

lemma pD_predRel5S :
    (pD R (predRel5S R D 0) = predYP R D * predRel5 R D 0 - -(predIotaRY R D * predC R D 0 * predT R D)) ∧
    (pD R (predRel5S R D 1) = predYP R D * predRel5 R D 1 -
      (-(predIotaRY R D * predC R D 1 * predT R D) + predIotaR0 R D * predC R D 0 * predT R D - predSpa0 R D * predG R D)) ∧
    (pD R (predRel5S R D 2) = predXP R D * predRel5 R D 2 -
      (-(predIotaRX R D * predC R D 2 * predT R D) - predIotaR0 R D * predC R D 3 * predT R D)) ∧
    (pD R (predRel5S R D 3) = predXP R D * predRel5 R D 3 -
      (-(predIotaRX R D * predC R D 3 * predT R D) - predSpa2 R D * predG R D)) ∧
    (pD R (predRel5S R D 4) = predXP R D * predRel5 R D 0 - predYP R D * predRel5 R D 2 -
      (-(predIotaRX R D * predC R D 0 * predT R D) + predIotaRY R D * predC R D 2 * predT R D - predIotaR0 R D * predC R D 1 * predT R D)) ∧
    (pD R (predRel5S R D 5) = predXP R D * predRel5 R D 1 - predYP R D * predRel5 R D 3 -
      (-(predIotaRX R D * predC R D 1 * predT R D) + predIotaRY R D * predC R D 3 * predT R D - predIotaR0 R D * predC R D 2 * predT R D - predSpa1 R D * predG R D)) := by
  have hdh : ∀ {x : (vAlg R).A}, VSpec R 1 5 (-2) x →
      pD R (pSingle R (D := D) .p0 .h x) = pSingle R .p0 .h ((vAlg R).d x) := fun hx ↦ by
    rw [dLin_pSingle R (a := .p0) (b := .h) hx,
      pSingle_deltaL_zero R (fun j ↦ by by_contra h; have := p1PredDelta_wt R D j .p0 h; simp [PredIdx.wt] at this),
      pSingle_deltaR_zero R (fun l ↦ by cases l <;> rfl)]; simp [PredIdx.deg, np0_p]
  have hd2 := cancelT_dp1_d R (VSpec.ofC0 (c0_c2i R)) (VSpec.ofHS (hs_sc2i R))
    (VClosed0.ofC0 (c0_c2i R)).closed (by rw [p1V_d, d_sc2i, p1V_mul]) (hc2tNull R)
  have hd3 := cancelT_dp1_d R (VSpec.ofC0 (c0_c3i R)) (VSpec.ofHS (hs_sc3i R))
    (VClosed0.ofC0 (c0_c3i R)).closed (by rw [p1V_d, d_sc3i, p1V_mul]) (hc3tNull R D.inf.p0)
  have hrx : ∀ k : Fin 4, predIotaRX R D * predC R D k =
      match k with | 2 => pSingle R .p0 .e (-(hc2Null R).h₁) | 3 => pSingle R .p0 .e (-(hc3Null R D.inf.p0).h₁) | _ => 0 := fun k ↦ by
    unfold predIotaRX predC; fin_cases k <;> simp [add_mul, pSingle_mul, PredIdx.base, (hc2Null R).h₁_spec.right, (hc3Null R D.inf.p0).h₁_spec.right]
  have hry : ∀ k : Fin 4, predIotaRY R D * predC R D k = 0 := fun k ↦ by
    unfold predIotaRY predC; simp [pSingle_mul]
  have he1 : ∀ x : (vAlg R).A, pSingle R (D := D) .p0 .h (eV R 1 * x) = pSingle R .p0 .h x := fun x ↦
    pVal_ext R fun j l ↦ by simp only [val_pSingle]; split_ifs <;> first | rfl | simp [← mul_assoc, eV_idem]
  have he4t : ∀ x : (vAlg R).A, pSingle R (D := D) .p0 .h (x * eV R 4 * p1V R (at_ R)) = pSingle R .p0 .h (x * p1V R (at_ R)) := fun x ↦ by
    have ht4 : eV R 4 * p1V R (at_ R) = p1V R (at_ R) := (VSpec.ofC0 (c0_t R)).left
    rw [mul_assoc, ht4]
  have he4g : ∀ x : (vAlg R).A, pSingle R (D := D) .p0 .h (x * eV R 4 * p1V R (ag R)) = pSingle R .p0 .h (x * p1V R (ag R)) := fun x ↦ by
    have hg4 : eV R 4 * p1V R (ag R) = p1V R (ag R) := (VSpec.ofC0 (c0_g R)).left
    rw [mul_assoc, hg4]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [predRel5S, predYP, predRel5, mkP1Mat, mul_add, pSingle_mul, hry, pSingle_zero]
  · simp [predRel5S, predYP, predRel5, mkP1Mat, mul_add, pSingle_mul, hry, predIotaR0, predSpa0, pSingle_zero]
  · simp only [predRel5S, predXP, predRel5, mkP1Mat, mul_add, pSingle_mul, PredIdx.base,
      reduceCtorEq, ↓reduceIte, add_zero, hrx, predT, predIotaR0, zero_mul, sub_zero, he1, he4t]
    rw [hdh (cancelT_dp1_spec R (VSpec.ofC0 (c0_c2i R)) (hc2tNull R))]
    change pSingle R .p0 .h ((vAlg R).d (cancelT_dp1 R (hc2tNull R))) = _
    rw [hd2]; simp [hc2tNull, hc2Null, pSingle_sub, pSingle_neg, neg_mul, eV_idem, he1]
  · simp only [predRel5S, predXP, predRel5, mkP1Mat, mul_add, pSingle_mul, PredIdx.base,
      reduceCtorEq, ↓reduceIte, add_zero, hrx, predT, predG, predSpa2, he1, he4t, he4g]
    rw [hdh (cancelT_dp1_spec R (VSpec.ofC0 (c0_c3i R)) (hc3tNull R D.inf.p0))]
    change pSingle R .p0 .h ((vAlg R).d (cancelT_dp1 R (hc3tNull R D.inf.p0))) = _
    rw [hd3]; simp only [hc3tNull, hc3Null, pSingle_add, pSingle_sub, pSingle_neg, neg_mul, eV_idem, he1]; abel
  · simp [predRel5S, predXP, predYP, predRel5, mkP1Mat, mul_add, pSingle_mul, hrx, hry, predIotaR0]
  · simp [predRel5S, predXP, predYP, predRel5, mkP1Mat, mul_add, pSingle_mul, hrx, hry, predIotaR0, predSpa1]

end PredRel5

/-! ## Section 4: `predRel7_1`, `predRel7_0`, and `predRel7S` -/

section PredRel7

variable (R : Type) [CommRing R] (D : PredData R) (H : PredHData R D) (I : PredIotaData R D)

/-- Entry components of `predRel7_1 : P(1)₁ → Q(-1)₀` (deg `-1`). -/
def r7X1 : (vAlg R).A := I.r70L.k₁
def r7Y1 : (vAlg R).A := p1V R (ar7_1 R) - D.inf.u.h₁ * p1V R (at_ R * aq0 R 2)
def r7R1 : (vAlg R).A := -I.r70L.k₀ - D.inf.u.h₀ * p1V R (at_ R * aq0 R 2)

def r7X2 : (vAlg R).A := I.r70.k₁ + D.zero.n.h₁ * p1V R (ag R * aq1 R 0)
def r7Y2 : (vAlg R).A := I.r7I.k₁ + H.qpInf.k₁ + p1V R (pb1 R * aEta R) * D.inf.q1.h₆
def r7R2 : (vAlg R).A :=
  -I.r70.k₀ + I.r7I.k₀ + H.qpInf.k₀ - D.zero.n.h₀ * p1V R (ag R * aq1 R 0) -
  p1V R (spb2 R * aEta R) * D.inf.q1.h₆

def r7Wx : (vAlg R).A := I.r70L.w₁
def r7Wy : (vAlg R).A := -(I.r7I.w₁ + H.qpInf.w₁) + p1V R (pb1 R * aEta R) * D.inf.q1.h₇
def r7Wr : (vAlg R).A :=
  I.r70L.w₀ + I.r7I.w₀ + H.qpInf.w₀ - p1V R (spb2 R * aEta R) * D.inf.q1.h₇

/-- Predecessor `rel7̃₁ : P(1)₁ → Q(-1)₀` (deg `-1`). -/
def predRel7_1 : PMat R D :=
  mkP1Mat R D .q0x (r7X1 R D I) (r7Y1 R D) (r7R1 R D I) +
  mkP1Mat R D .q0y (r7X2 R D I) (r7Y2 R D H I) (r7R2 R D H I) +
  mkP1Mat R D .q0r (r7Wx R D I) (r7Wy R D H I) (r7Wr R D H I)

/-- Entry components of `predRel7_0 : P(1)₀ → Q(-1)₀` (deg `-1`). -/
def r70X : (vAlg R).A := r7X2 R D I - D.inf.u.h₁ * p1V R (at_ R * aq0 R 1)
def r70Y : (vAlg R).A :=
  r7Y1 R D - D.zero.u.h₁ * p1V R (at_ R * aq0 R 0) - D.zero.p1.h₁ * p1V R (ag R * aq1 R 0) +
  D.zero.n.h₁ * p1V R (ag R * aq1 R 1)
def r70R : (vAlg R).A :=
  I.r70.w₁ + D.zero.n.h₁ * p1V R (ag R * aq1R R 0) - D.inf.u.h₁ * p1V R (at_ R * aq0R R 1)

/-- Predecessor `rel7̃₀ : P(1)₀ → Q(-1)₀` (deg `-1`). -/
def predRel7_0 : PMat R D :=
  pSingle R .p0 .q0x (r70X R D I) +
  pSingle R .p0 .q0y (r70Y R D) +
  pSingle R .p0 .q0r (r70R R D I)

/-- Predecessor `rel7̃S : P(1)₀ → Q(-1)₁` (deg `-2`): strictly zero! -/
def predRel7S : Bool → PMat R D := fun _ ↦ 0

private lemma r7_specs :
    VSpec R 1 6 (-1) (r7X1 R D I) ∧ VSpec R 1 6 (-1) (r7Y1 R D) ∧ VSpec R 0 6 (-2) (r7R1 R D I) ∧
    VSpec R 1 6 (-1) (r7X2 R D I) ∧ VSpec R 1 6 (-1) (r7Y2 R D H I) ∧ VSpec R 0 6 (-2) (r7R2 R D H I) ∧
    VSpec R 1 7 (-2) (r7Wx R D I) ∧ VSpec R 1 7 (-2) (r7Wy R D H I) ∧ VSpec R 0 7 (-3) (r7Wr R D H I) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact I.r70L.k₁_spec
  · exact (VSpec.ofHS (HasSpec.ofLabel R .rel7_1 rfl)).sub ((D.inf.u.h₁_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aq0 R 2)))).cast_deg (by ring))
  · exact I.r70L.k₀_spec.neg.sub ((D.inf.u.h₀_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aq0 R 2)))).cast_deg (by ring))
  · exact I.r70.k₁_spec.add ((D.zero.n.h₁_spec.mul (VSpec.ofC0 ((c0_g R).mul (c0_aq1 R 0)))).cast_deg (by ring))
  · exact (I.r7I.k₁_spec.add H.qpInf.k₁_spec).add (((VSpec.ofHS ((c0_pb1 R).spec.mul (hs_aEta R))).mul D.inf.q1.h₆_spec).cast_deg (by ring))
  · exact (((I.r70.k₀_spec.neg.add I.r7I.k₀_spec).add H.qpInf.k₀_spec).sub
      ((D.zero.n.h₀_spec.mul (VSpec.ofC0 ((c0_g R).mul (c0_aq1 R 0)))).cast_deg (by ring))).sub
      (((VSpec.ofHS ((hs_spb2 R).mul (hs_aEta R))).mul D.inf.q1.h₆_spec).cast_deg (by ring))
  · exact I.r70L.w₁_spec
  · exact (I.r7I.w₁_spec.add H.qpInf.w₁_spec).neg.add ((VSpec.ofHS ((c0_pb1 R).spec.mul (hs_aEta R))).mul D.inf.q1.h₇_spec)
  · exact ((I.r70L.w₀_spec.add I.r7I.w₀_spec).add H.qpInf.w₀_spec).sub
      ((VSpec.ofHS ((hs_spb2 R).mul (hs_aEta R))).mul D.inf.q1.h₇_spec)

lemma predRel7_1_mem : predRel7_1 R D H I ∈ TwistEnd.gr (p1PredData R D) (-1) := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9⟩ := r7_specs R D H I
  exact Submodule.add_mem _ (Submodule.add_mem _
    (mkP1Mat_mem' R (m := -1) .q0x s1 s2 s3) (mkP1Mat_mem' R (m := -1) .q0y s4 s5 s6))
    (mkP1Mat_mem' R (m := -1) .q0r s7 s8 s9)

private lemma r70_specs :
    VSpec R 1 6 (-1) (r70X R D I) ∧ VSpec R 1 6 (-1) (r70Y R D) ∧ VSpec R 1 7 (-2) (r70R R D I) := by
  have ht := (c0_t (withPin := true) R).spec; have hg := (c0_g (withPin := true) R).spec
  have sy1 : VSpec R 1 6 (-1) (r7Y1 R D) :=
    (VSpec.ofHS (HasSpec.ofLabel R .rel7_1 rfl)).sub
      ((D.inf.u.h₁_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aq0 R 2)))).cast_deg (by ring))
  have sx2 : VSpec R 1 6 (-1) (r7X2 R D I) :=
    I.r70.k₁_spec.add ((D.zero.n.h₁_spec.mul (VSpec.ofC0 ((c0_g R).mul (c0_aq1 R 0)))).cast_deg (by ring))
  refine ⟨?_, ?_, ?_⟩
  · exact sx2.sub ((D.inf.u.h₁_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aq0 R 1)))).cast_deg (by ring))
  · exact ((sy1.sub ((D.zero.u.h₁_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aq0 R 0)))).cast_deg (by ring))).sub
      ((D.zero.p1.h₁_spec.mul (VSpec.ofC0 ((c0_g R).mul (c0_aq1 R 0)))).cast_deg (by ring))).add
      ((D.zero.n.h₁_spec.mul (VSpec.ofC0 ((c0_g R).mul (c0_aq1 R 1)))).cast_deg (by ring))
  · exact (I.r70.w₁_spec.add (D.zero.n.h₁_spec.mul (VSpec.ofHS (hg.mul (HasSpec.ofLabel R (.qR 1 0) rfl))))).sub
      (D.inf.u.h₁_spec.mul (VSpec.ofHS (ht.mul (HasSpec.ofLabel R (.qR 0 1) rfl))))

lemma predRel7_0_mem : predRel7_0 R D I ∈ TwistEnd.gr (p1PredData R D) (-1) := by
  obtain ⟨sx, sy, sr⟩ := r70_specs R D I
  exact Submodule.add_mem _ (Submodule.add_mem _ (pSingle_mem_spec R sx) (pSingle_mem_spec R sy))
    (pSingle_mem_spec R sr)

lemma predRel7S_mem (b : Bool) : predRel7S R D b ∈ TwistEnd.gr (p1PredData R D) (-2) := Submodule.zero_mem _

private lemma d_r7_r2_pa :
    -(p1V R (rel7Z_B0 R)) + (rel7Inf_pq R).b₀ +
      p1V R (su1y R) * p1V R (at_ R * aq0 R 0) + p1V R (su2m R) * p1V R (at_ R * aq0 R 1) -
      p1V R (su1 R) * p1V R (at_ R * aq0 R 2) -
      p1V R (aNR R false) * p1V R (ag R * aq1 R 0) -
      p1V R (spb1 R) * p1V R (ag R * aq1 R 1) +
      p1V R (aNR R true) * p1V R (ag R * aq1 R 2) = 0 := by
  unfold rel7Z_B0 rel7Inf_pq su1y su2m su1 ioSY1 ioSMid PQNullAt.ofPath
  simp only [p1V_add, p1V_sub, p1V_neg, p1V_mul, add_mul, sub_mul, neg_mul, mul_add, mul_sub,
    mul_neg, mul_assoc]; abel

private lemma d_r7_wr_pa :
    -(p1V R (r7zD0 R)) + (rel7Inf_pq R).c₀ +
      p1V R (su2m R) * p1V R (at_ R * aq0R R 0) - p1V R (su1 R) * p1V R (at_ R * aq0R R 1) -
      p1V R (spb1 R) * p1V R (ag R * aq1R R 0) +
      p1V R (aNR R true) * p1V R (ag R * aq1R R 1) = 0 := by
  unfold r7zD0 rel7Inf_pq su2m su1 ioSMid PQNullAt.ofPath
  simp only [p1V_add, p1V_sub, p1V_neg, p1V_mul, add_mul, sub_mul, neg_mul, mul_add, mul_sub,
    mul_neg, mul_assoc]; abel

set_option maxHeartbeats 800000 in
lemma pD_predRel7_1 :
    pD R (predRel7_1 R D H I) =
      predIota1 R D I *
        (predB R D 0 * predT R D * predQ0Mat R D 0 +
         predB R D 1 * predT R D * predQ0Mat R D 1 +
         predB R D 2 * predT R D * predQ0Mat R D 2) +
      (predPb0 R D * predG R D * predQ1Mat R D 0 -
       predN R D * predG R D * predQ1Mat R D 1 +
       predPb1 R D * predG R D * predQ1Mat R D 2) := by
  have ht := c0_t (withPin := true) R; have hg := c0_g (withPin := true) R
  have hrhs_b : ∀ k : Fin 3, predIota1 R D I * predB R D k =
      match k with
      | 0 => mkP1Mat R D .e (p1V R (u1 R)) 0 (p1V R (su1y R))
      | 1 => mkP1Mat R D .e (p1V R (u2 R)) (p1V R (u0 R)) (p1V R (su2m R))
      | 2 => mkP1Mat R D .e 0 (p1V R (u1 R)) (-p1V R (su1 R)) := fun k ↦ by
    have h4 : ∀ a x, pSingle R (D := D) a .e (x * eV R 4) = pSingle R a .e x := fun a x ↦
      pVal_ext R fun j l ↦ by simp only [val_pSingle]; split_ifs <;> first | rfl | simp [mul_assoc, eV_idem]
    unfold predIota1 predB mkP1Mat
    fin_cases k <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk, add_mul, pSingle_mul,
      PredIdx.base, reduceCtorEq, PredIdx.r1b.injEq, Fin.reduceEq, ↓reduceIte, add_zero, zero_add, h4, pSingle_zero]
  have hmul : ∀ (fx fy s : (vAlg R).A) (c : PA R) (hc : Closed0 R 4 5 c) (f : PredQIdx → (vAlg R).A),
      mkP1Mat R D .e fx fy s * pSingle R .e .h (p1V R c) * mkQMat R D f =
        mkP1Mat R D .q0x (fx * (p1V R c * f .q0x)) (fy * (p1V R c * f .q0x)) (s * (p1V R c * f .q0x)) +
        mkP1Mat R D .q0y (fx * (p1V R c * f .q0y)) (fy * (p1V R c * f .q0y)) (s * (p1V R c * f .q0y)) +
        mkP1Mat R D .q0r (-(fx * (p1V R c * f .q0r))) (-(fy * (p1V R c * f .q0r))) (-(s * (p1V R c * f .q0r))) := by
    intro fx fy s c hc f
    have hc5 : p1V R c * eV R 5 = p1V R c := (VSpec.ofC0 hc).right
    rw [mkP1Mat_e_mul_s R D _ _ _ _ hc]; unfold mkP1Mat mkQMat
    simp only [add_mul, mul_add, pSingle_mul, PredIdx.base, ↓reduceIte, mul_neg, mul_assoc,
      ← mul_assoc _ _ (eV R 5), hc5]
  have hd_lhs : pD R (predRel7_1 R D H I) =
      mkP1Mat R D .q0x ((vAlg R).d (r7X1 R D I)) ((vAlg R).d (r7Y1 R D))
        (p1V R (yP R) * r7X1 R D I - p1V R (xP R) * r7Y1 R D - (vAlg R).d (r7R1 R D I)) +
      mkP1Mat R D .q0y ((vAlg R).d (r7X2 R D I)) ((vAlg R).d (r7Y2 R D H I))
        (p1V R (yP R) * r7X2 R D I - p1V R (xP R) * r7Y2 R D H I - (vAlg R).d (r7R2 R D H I)) +
      mkP1Mat R D .q0r ((vAlg R).d (r7Wx R D I) + r7X1 R D I * p1V R (yQ R) - r7X2 R D I * p1V R (xQ R))
        ((vAlg R).d (r7Wy R D H I) + r7Y1 R D * p1V R (yQ R) - r7Y2 R D H I * p1V R (xQ R))
        (p1V R (yP R) * r7Wx R D I - p1V R (xP R) * r7Wy R D H I - (vAlg R).d (r7Wr R D H I) +
          r7R1 R D I * p1V R (yQ R) - r7R2 R D H I * p1V R (xQ R)) := by
    obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9⟩ := r7_specs R D H I
    have hL : ∀ (a b : PredIdx) (x : (vAlg R).A), a = .p1x ∨ a = .p1y ∨ a = .p1r →
        ∑ j : PredIdx, pSingle R (D := D) j b (p1PredDelta R D j a * x) =
          pSingle R .p1r b (p1PredDelta R D .p1r a * x) := fun a b x ha ↦
      Finset.sum_eq_single (PredIdx.p1r) (fun j _ hj ↦ by
        rw [show p1PredDelta R D j a = 0 from by
            rcases ha with rfl | rfl | rfl <;>
            (by_cases hjv : j.vert = 1
             · cases j with | p1r => exact absurd rfl hj | p1x | p1y => rfl | _ => simp [PredIdx.vert] at hjv
             · exact p1PredDelta_vert R D j _ hjv),
          zero_mul, pSingle_zero]) (by simp)
    have hR : ∀ (a b : PredIdx) (x : (vAlg R).A), b = .q0x ∨ b = .q0y ∨ b = .q0r →
        ∑ l : PredIdx, pSingle R (D := D) a l (x * p1PredDelta R D b l) =
          pSingle R a .q0r (x * p1PredDelta R D b .q0r) := fun a b x hb ↦
      Finset.sum_eq_single (PredIdx.q0r) (fun l _ hl ↦ by
        rcases hb with rfl | rfl | rfl <;>
          rw [show p1PredDelta R D _ l = 0 from by cases l <;> first | rfl | exact absurd rfl hl, mul_zero, pSingle_zero]) (by simp)
    have hmkD : ∀ (b : PredIdx) (fx fy r : (vAlg R).A), b = .q0x ∨ b = .q0y ∨ b = .q0r →
        VSpec R 1 b.base (-1 + b.deg) fx → VSpec R 1 b.base (-1 + b.deg) fy → VSpec R 0 b.base (-1 + b.deg - 1) r →
        pD R (mkP1Mat R D b fx fy r) =
          mkP1Mat R D b ((vAlg R).d fx) ((vAlg R).d fy) (p1V R (yP R) * fx - p1V R (xP R) * fy - (vAlg R).d r) +
          mkP1Mat R D .q0r (fx * p1PredDelta R D b .q0r) (fy * p1PredDelta R D b .q0r) (r * p1PredDelta R D b .q0r) := by
      intro b fx fy r hb hfx hfy hr
      have hfx' : VSpec R PredIdx.p1x.base b.base (-1 + b.deg - PredIdx.p1x.deg) fx := by simpa [PredIdx.base, PredIdx.deg] using hfx
      have hfy' : VSpec R PredIdx.p1y.base b.base (-1 + b.deg - PredIdx.p1y.deg) fy := by simpa [PredIdx.base, PredIdx.deg] using hfy
      have hr' : VSpec R PredIdx.p1r.base b.base (-1 + b.deg - PredIdx.p1r.deg) r := by simpa [PredIdx.base, PredIdx.deg] using hr
      unfold mkP1Mat; simp only [pD_add]
      rw [dLin_pSingle R hfx', dLin_pSingle R hfy', dLin_pSingle R hr',
        hL .p1x b _ (Or.inl rfl), hL .p1y b _ (Or.inr (Or.inl rfl)), hL .p1r b _ (Or.inr (Or.inr rfl)),
        hR .p1x b _ hb, hR .p1y b _ hb, hR .p1r b _ hb]
      rcases hb with rfl | rfl | rfl <;>
        (simp only [p1PredDelta, PredIdx.deg, Int.reduceAdd, Int.reduceSub, Int.reduceNeg,
          Int.negOnePow_zero, Int.negOnePow_one, Int.negOnePow_neg, Units.val_one, Units.val_neg,
          one_zsmul, neg_one_zsmul, zero_mul, mul_zero, pSingle_zero, zero_add, add_zero,
          sub_zero, sub_self, neg_zero, sub_neg_eq_add, neg_mul, mul_neg, pSingle_add, pSingle_sub,
          pSingle_neg]; abel)
    rw [show pD R (predRel7_1 R D H I) = pD R (mkP1Mat R D .q0x (r7X1 R D I) (r7Y1 R D) (r7R1 R D I)) +
        pD R (mkP1Mat R D .q0y (r7X2 R D I) (r7Y2 R D H I) (r7R2 R D H I)) +
        pD R (mkP1Mat R D .q0r (r7Wx R D I) (r7Wy R D H I) (r7Wr R D H I)) from by unfold predRel7_1; simp only [pD_add],
      hmkD .q0x _ _ _ (Or.inl rfl) s1 s2 s3,
      hmkD .q0y _ _ _ (Or.inr (Or.inl rfl)) s4 s5 s6,
      hmkD .q0r _ _ _ (Or.inr (Or.inr rfl)) s7 s8 s9]
    have hadd3 : ∀ a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : (vAlg R).A,
        mkP1Mat R D .q0r a₁ b₁ c₁ + mkP1Mat R D .q0r a₂ b₂ c₂ + mkP1Mat R D .q0r a₃ b₃ c₃ =
          mkP1Mat R D .q0r (a₁ + a₂ + a₃) (b₁ + b₂ + b₃) (c₁ + c₂ + c₃) := by
      intros; unfold mkP1Mat; simp only [pSingle_add]; abel
    have hrearr : ∀ (u v w : PMat R D) (a₁ b₁ c₁ a₂ b₂ c₂ : (vAlg R).A),
        u + mkP1Mat R D .q0r a₁ b₁ c₁ + (v + mkP1Mat R D .q0r a₂ b₂ c₂) + (w + 0) =
          u + v + (w + mkP1Mat R D .q0r (a₁ + a₂) (b₁ + b₂) (c₁ + c₂)) := by
      intro u v w a₁ b₁ c₁ a₂ b₂ c₂
      rw [show mkP1Mat R D .q0r (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) =
        mkP1Mat R D .q0r a₁ b₁ c₁ + mkP1Mat R D .q0r a₂ b₂ c₂ from by unfold mkP1Mat; simp only [pSingle_add]; abel]; abel
    simp only [p1PredDelta, mul_zero, show mkP1Mat R D .q0r 0 0 0 = 0 from by unfold mkP1Mat; simp [pSingle_zero]]
    rw [hrearr]
    congr 1; unfold mkP1Mat; simp only [pSingle_add, pSingle_sub, pSingle_neg, mul_neg]; abel
  rw [hd_lhs]
  simp only [mul_add, ← mul_assoc, hrhs_b, predT, predG, predPb0, predN, predPb1,
    predQ0Mat, predQ1Mat, hmul _ _ _ _ ht, hmul _ _ _ _ hg]
  have hcomb : ∀ x₁ y₁ r₁ x₂ y₂ r₂ : (vAlg R).A,
      ∀ b : PredIdx, mkP1Mat R D b x₁ y₁ r₁ + mkP1Mat R D b x₂ y₂ r₂ = mkP1Mat R D b (x₁ + x₂) (y₁ + y₂) (r₁ + r₂) := by
    intro _ _ _ _ _ _ _; unfold mkP1Mat; simp only [pSingle_add]; abel
  have hsub : ∀ x₁ y₁ r₁ x₂ y₂ r₂ : (vAlg R).A,
      ∀ b : PredIdx, mkP1Mat R D b x₁ y₁ r₁ - mkP1Mat R D b x₂ y₂ r₂ = mkP1Mat R D b (x₁ - x₂) (y₁ - y₂) (r₁ - r₂) := by
    intro _ _ _ _ _ _ _; unfold mkP1Mat; simp only [pSingle_sub]; abel
  refine pVal_ext R fun j l ↦ ?_
  have hzero : ∀ b : PredIdx, b ≠ l → ∀ x y r : (vAlg R).A, pVal R (mkP1Mat R D b x y r) j l = 0 :=
    fun b hb x y r ↦ val_mkP1_zero R b x y r j l (Or.inr hb.symm)
  by_cases hj : j.vert = 1
  swap
  · simp only [pVal_add, pVal_sub, val_mkP1_zero R _ _ _ _ _ _ (Or.inl hj), add_zero, sub_zero]
  by_cases hl : l = .q0x ∨ l = .q0y ∨ l = .q0r
  swap
  · push_neg at hl
    simp only [pVal_add, pVal_sub, hzero .q0x (Ne.symm hl.1), hzero .q0y (Ne.symm hl.2.1),
      hzero .q0r (Ne.symm hl.2.2), add_zero, sub_zero]
  have hmk : ∀ b x y r, j = .p1x ∨ j = .p1y ∨ j = .p1r →
      pVal R (mkP1Mat R D b x y r) j b =
        eV R j.base * (match j with | .p1x => x | .p1y => y | .p1r => r | _ => 0) * eV R b.base := fun b x y r _ ↦ by
    unfold mkP1Mat; cases j <;> simp [pVal_add, val_pSingle, PredIdx.base]
  have hj3 : j = .p1x ∨ j = .p1y ∨ j = .p1r := by cases j <;> simp [PredIdx.vert] at hj ⊢
  rcases hl with rfl | rfl | rfl
  · simp only [pVal_add, pVal_sub, hzero .q0y (by decide), hzero .q0r (by decide), add_zero, zero_add, sub_zero, hmk _ _ _ _ hj3]
    simp only [← mul_add, ← mul_sub, ← add_mul, ← sub_mul]
    congr 1; congr 1
    rcases hj3 with rfl | rfl | rfl
    · unfold r7X1; rw [I.r70L.dk₁]; unfold r7zE1 r7zQ1 u1 u2 predQ0 predQ1
      simp only [zero_mul, p1V_add, p1V_mul, mul_assoc]; abel
    · unfold r7Y1; rw [vd_sub, vd_ar7_1, vd_mul_rcl R D.inf.u.h₁_spec.mem (p1V_d_c0 R (ht.mul (c0_aq0 R 2))), D.inf.u.dh₁]
      unfold u0 u1 u2 predQ0 predQ1 p1LabelBoundary dot3
      simp only [zero_mul, p1V_add, p1V_sub, p1V_mul, mul_add, add_mul, mul_assoc]; abel
    · unfold r7R1 r7X1 r7Y1; simp only [vd_sub, vd_neg]
      rw [I.r70L.dk₀, vd_mul_rcl R D.inf.u.h₀_spec.mem (p1V_d_c0 R (ht.mul (c0_aq0 R 2))), D.inf.u.dh₀]
      unfold r7zE0 r7zQ0 su1y su2m su1 su2 ioSY1 ioSMid predQ0 predQ1 dot3
      simp only [p1V_add, p1V_sub, p1V_neg, p1V_mul, add_mul, sub_mul, neg_mul, mul_add, mul_sub, mul_neg, mul_assoc]
      generalize I.r70L.k₁ = _k; generalize D.inf.u.h₁ = _u; generalize D.zero.q0.h₆ = _q; abel
  · simp only [pVal_add, pVal_sub, hzero .q0x (by decide), hzero .q0r (by decide), add_zero, zero_add, sub_zero, hmk _ _ _ _ hj3]
    simp only [← mul_add, ← mul_sub, ← add_mul, ← sub_mul]
    congr 1; congr 1
    rcases hj3 with rfl | rfl | rfl
    · unfold r7X2; rw [vd_add, I.r70.dk₁, vd_mul_rcl R D.zero.n.h₁_spec.mem (p1V_d_c0 R (hg.mul (c0_aq1 R 0))), D.zero.n.dh₁]
      unfold rel7Z_B1 u1 u2 predQ0 predQ1; simp only [zero_mul, p1V_add, p1V_sub, p1V_mul, mul_assoc]; abel
    · unfold r7Y2; simp only [vd_add]
      rw [I.r7I.dk₁, H.qpInf.dk₁, vd_mul_rcl R (VSpec.ofHS ((c0_pb1 R).spec.mul (hs_aEta R))).mem D.inf.q1.dh₆,
        p1V_d, dp_c0_m R (c0_pb1 R), dP1_aEta]
      unfold rel7Inf_pq PQNullAt.ofPath u0 u1 predQ0 predQ1
      simp only [zero_mul, p1V_add, p1V_sub, p1V_mul, mul_sub, sub_mul, mul_assoc]; abel
    · unfold r7R2 r7X2 r7Y2; simp only [vd_add, vd_sub, vd_neg]
      rw [I.r70.dk₀, I.r7I.dk₀, H.qpInf.dk₀,
        vd_mul_rcl R D.zero.n.h₀_spec.mem (p1V_d_c0 R (hg.mul (c0_aq1 R 0))), D.zero.n.dh₀,
        vd_mul_rcl R (VSpec.ofHS ((hs_spb2 R).mul (hs_aEta R))).mem D.inf.q1.dh₆,
        p1V_d, dp_m1 R (hs_spb2 R), dP1_spb2, dP1_aEta]
      have hpa := d_r7_r2_pa R
      unfold predQ0 predQ1
      simp only [p1V_add, p1V_sub, p1V_neg, p1V_mul, add_mul, sub_mul, neg_mul, mul_add, mul_sub, mul_neg, mul_assoc] at hpa ⊢
      generalize I.r70.k₁ = _a; generalize I.r7I.k₁ = _b; generalize H.qpInf.k₁ = _c
      generalize D.zero.n.h₁ = _d; generalize D.inf.q1.h₆ = _e
      rw [← sub_eq_zero]; refine Eq.trans ?_ ((congrArg Neg.neg hpa).trans neg_zero); abel
  · simp only [pVal_add, pVal_sub, hzero .q0x (by decide), hzero .q0y (by decide), add_zero, zero_add, sub_zero, hmk _ _ _ _ hj3]
    simp only [← mul_add, ← mul_sub, ← add_mul, ← sub_mul]
    congr 1; congr 1
    rcases hj3 with rfl | rfl | rfl
    · unfold r7Wx r7X1 r7X2; rw [I.r70L.dw₁]
      unfold r7zD1 r7zQ1 u1 u2 predQ0 predQ1
      simp only [zero_mul, p1V_sub, p1V_neg, p1V_mul, add_mul, mul_neg, neg_neg, mul_assoc]; abel
    · unfold r7Wy r7Y1 r7Y2; simp only [vd_sub, vd_neg, vd_add]
      rw [I.r7I.dw₁, H.qpInf.dw₁, vd_mul_m1 R (VSpec.ofHS ((c0_pb1 R).spec.mul (hs_aEta R))).mem,
        p1V_d, dp_c0_m R (c0_pb1 R), dP1_aEta, D.inf.q1.dh₇]
      unfold rel7Inf_pq PQNullAt.ofPath u0 u1 predQ0 predQ1
      simp only [zero_mul, p1V_add, p1V_sub, p1V_mul, add_mul, sub_mul, mul_sub, mul_neg, neg_neg, mul_assoc]; abel
    · unfold r7Wr r7Wx r7Wy r7R1 r7R2; simp only [vd_add, vd_sub]
      rw [I.r70L.dw₀, I.r7I.dw₀, H.qpInf.dw₀, vd_mul_m2 R (VSpec.ofHS ((hs_spb2 R).mul (hs_aEta R))).mem,
        p1V_d, dp_m1 R (hs_spb2 R), dP1_spb2, dP1_aEta, D.inf.q1.dh₇]
      have hpa := d_r7_wr_pa R
      unfold predQ0 predQ1
      simp only [p1V_add, p1V_sub, p1V_neg, p1V_mul, add_mul, sub_mul, neg_mul, mul_add, mul_sub, mul_neg, mul_assoc] at hpa ⊢
      generalize I.r70L.w₁ = _w1; generalize I.r7I.w₁ = _w2; generalize H.qpInf.w₁ = _w3
      generalize I.r70L.k₀ = _k1; generalize I.r70.k₀ = _k2; generalize I.r7I.k₀ = _k3; generalize H.qpInf.k₀ = _k4
      generalize D.inf.u.h₀ = _u; generalize D.zero.n.h₀ = _n; generalize D.inf.p0.h₀ = _p0
      generalize D.zero.q0.h₇ = _q0; generalize D.inf.q1.h₆ = _q16; generalize D.inf.q1.h₇ = _q17
      rw [← sub_eq_zero]; refine Eq.trans ?_ ((congrArg Neg.neg hpa).trans neg_zero); abel

lemma pD_predRel7_0 :
    pD R (predRel7_0 R D I) =
      predIota00 R D I * predXR R D *
        (predB R D 0 * predT R D * predQ0Mat R D 0 +
         predB R D 1 * predT R D * predQ0Mat R D 1 +
         predB R D 2 * predT R D * predQ0Mat R D 2) +
      predXP R D * predPb0 R D * predG R D * predQ1Mat R D 1 := by
  have ht := c0_t (withPin := true) R; have hg := c0_g (withPin := true) R
  obtain ⟨sx, sy, sr⟩ := r70_specs R D I
  have hq : ∀ (b : PredIdx) (x : (vAlg R).A), b = .q0x ∨ b = .q0y → VSpec R 1 6 (-1) x →
      pD R (pSingle R (D := D) .p0 b x) =
        pSingle R .p0 b ((vAlg R).d x) + pSingle R .p0 .q0r (x * p1PredDelta R D b .q0r) := by
    intro b x hb hx
    have hx' : VSpec R PredIdx.p0.base b.base (-1) x := by rcases hb with rfl | rfl <;> exact hx
    rw [dLin_pSingle R hx', pSingle_deltaL_zero R (fun j ↦ by by_contra h; have := p1PredDelta_wt R D j .p0 h; simp [PredIdx.wt] at this),
      Finset.sum_eq_single (PredIdx.q0r) (fun l _ hl ↦ by
        rcases hb with rfl | rfl <;>
          rw [show p1PredDelta R D _ l = 0 from by cases l <;> first | rfl | exact absurd rfl hl, mul_zero, pSingle_zero]) (by simp)]
    rcases hb with rfl | rfl <;> simp [PredIdx.deg, np0_p, npm1_p]
  have hr : pD R (pSingle R (D := D) .p0 .q0r (r70R R D I)) = pSingle R .p0 .q0r ((vAlg R).d (r70R R D I)) := by
    rw [dLin_pSingle R (a := .p0) (b := .q0r) sr,
      pSingle_deltaL_zero R (fun j ↦ by by_contra h; have := p1PredDelta_wt R D j .p0 h; simp [PredIdx.wt] at this),
      pSingle_deltaR_zero R (fun l ↦ by cases l <;> rfl)]; simp [PredIdx.deg, np0_p]
  have hdx : (vAlg R).d (r70X R D I) = p1V R (u1 R) * p1V R (at_ R * aq0 R 0) + p1V R (pb1 R) * p1V R (ag R * aq1 R 1) := by
    unfold r70X r7X2; simp only [vd_add, vd_sub]
    rw [I.r70.dk₁, vd_mul_rcl R D.zero.n.h₁_spec.mem (p1V_d_c0 R (hg.mul (c0_aq1 R 0))), D.zero.n.dh₁,
      vd_mul_rcl R D.inf.u.h₁_spec.mem (p1V_d_c0 R (ht.mul (c0_aq0 R 1))), D.inf.u.dh₁]
    unfold rel7Z_B1 u1 u2; simp only [p1V_add, p1V_sub, p1V_mul, mul_assoc]; abel
  have hdy : (vAlg R).d (r70Y R D) = p1V R (u1 R) * p1V R (at_ R * aq0 R 1) + p1V R (pb1 R) * p1V R (ag R * aq1 R 2) := by
    unfold r70Y r7Y1; simp only [vd_add, vd_sub]
    rw [vd_ar7_1, vd_mul_rcl R D.inf.u.h₁_spec.mem (p1V_d_c0 R (ht.mul (c0_aq0 R 2))), D.inf.u.dh₁,
      vd_mul_rcl R D.zero.u.h₁_spec.mem (p1V_d_c0 R (ht.mul (c0_aq0 R 0))), D.zero.u.dh₁,
      vd_mul_rcl R D.zero.p1.h₁_spec.mem (p1V_d_c0 R (hg.mul (c0_aq1 R 0))), D.zero.p1.dh₁,
      vd_mul_rcl R D.zero.n.h₁_spec.mem (p1V_d_c0 R (hg.mul (c0_aq1 R 1))), D.zero.n.dh₁]
    unfold u0 u1 u2 p1LabelBoundary dot3; simp only [p1V_add, p1V_sub, p1V_mul, mul_add, add_mul, mul_assoc]; abel
  have hdr : (vAlg R).d (r70R R D I) + r70X R D I * p1V R (yQ R) - r70Y R D * p1V R (xQ R) =
      p1V R (u1 R) * p1V R (at_ R * aq0R R 0) + p1V R (pb1 R) * p1V R (ag R * aq1R R 1) := by
    unfold r70R r70X r70Y r7X2 r7Y1; simp only [vd_add, vd_sub]
    rw [I.r70.dw₁, vd_mul_m1 R D.zero.n.h₁_spec.mem, D.zero.n.dh₁,
      vd_mul_m1 R D.inf.u.h₁_spec.mem, D.inf.u.dh₁]
    unfold rel7Zero_pq PQNullAt.ofPath u0 u1 u2
    simp only [p1V_d, dp_c0_m R ht, dp_c0_m R hg, dp_pA, p1LabelBoundary]
    simp only [p1V_add, p1V_sub, p1V_mul, add_mul, sub_mul, mul_sub, mul_add, mul_assoc]; abel
  have hi00_b : ∀ k : Fin 3, predIota00 R D I * predXR R D * predB R D k =
      if k = 1 then pSingle R .p0 .e (p1V R (u1 R)) else 0 := fun k ↦ by
    unfold predIota00 predXR predB
    have hu4 : p1V R (u1 R) * eV R 4 = p1V R (u1 R) := (VSpec.ofC0 (c0_u1 R)).right
    fin_cases k <;> simp [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk, add_mul, mul_add, Fin.sum_univ_two,
      Fin.sum_univ_three, pSingle_mul, PredIdx.base, hu4]
  have hxp : predXP R D * predPb0 R D = pSingle R .p0 .e (p1V R (pb1 R)) := by
    unfold predXP predPb0 mkP1Mat
    have hp1 : eV R 1 * p1V R (pb1 R) = p1V R (pb1 R) := (VSpec.ofC0 (c0_pb1 R)).left
    simp [mul_add, pSingle_mul, PredIdx.base, eV_idem, hp1]
  unfold predRel7_0; simp only [pD_add]
  rw [hq .q0x _ (Or.inl rfl) sx, hq .q0y _ (Or.inr rfl) sy, hr, hdx, hdy]
  simp only [p1PredDelta, mul_neg, pSingle_neg]
  rw [show pSingle R (D := D) .p0 .q0x _ + pSingle R .p0 .q0r (r70X R D I * p1V R (yQ R)) +
      (pSingle R .p0 .q0y _ + -pSingle R .p0 .q0r (r70Y R D * p1V R (xQ R))) +
      pSingle R .p0 .q0r ((vAlg R).d (r70R R D I)) =
    pSingle R .p0 .q0x (p1V R (u1 R) * p1V R (at_ R * aq0 R 0) + p1V R (pb1 R) * p1V R (ag R * aq1 R 1)) +
    pSingle R .p0 .q0y (p1V R (u1 R) * p1V R (at_ R * aq0 R 1) + p1V R (pb1 R) * p1V R (ag R * aq1 R 2)) +
    pSingle R .p0 .q0r ((vAlg R).d (r70R R D I) + r70X R D I * p1V R (yQ R) - r70Y R D * p1V R (xQ R)) by
    simp only [pSingle_add, pSingle_sub]; abel, hdr]
  simp only [mul_add, ← mul_assoc, hi00_b, hxp, ↓reduceIte, Fin.reduceEq, zero_mul, zero_add, add_zero]
  unfold predT predG predQ0Mat predQ1Mat mkQMat predQ0 predQ1
  have ht4 : eV R 4 * p1V R (at_ R) = p1V R (at_ R) := (VSpec.ofC0 ht).left
  have hg4 : eV R 4 * p1V R (ag R) = p1V R (ag R) := (VSpec.ofC0 hg).left
  have ht5 : ∀ x, x * p1V R (at_ R) * eV R 5 = x * p1V R (at_ R) := fun x ↦ by
    have h : p1V R (at_ R) * eV R 5 = p1V R (at_ R) := (VSpec.ofC0 ht).right; rw [mul_assoc, h]
  have hg5 : ∀ x, x * p1V R (ag R) * eV R 5 = x * p1V R (ag R) := fun x ↦ by
    have h : p1V R (ag R) * eV R 5 = p1V R (ag R) := (VSpec.ofC0 hg).right; rw [mul_assoc, h]
  simp only [mul_add, ← mul_assoc, pSingle_mul, PredIdx.base, ↓reduceIte, pSingle_neg,
    mul_neg, neg_mul, neg_neg, pSingle_add, ht5, hg5,
    show ∀ x : (vAlg R).A, x * eV R 4 * p1V R (at_ R) = x * p1V R (at_ R) from fun x ↦ by rw [mul_assoc, ht4],
    show ∀ x : (vAlg R).A, x * eV R 4 * p1V R (ag R) = x * p1V R (ag R) from fun x ↦ by rw [mul_assoc, hg4],
    p1V_mul, u1]
  abel

lemma pD_predRel7S :
    (pD R (predRel7S R D true) =
      predRel7_0 R D I * predXQ R D - predXP R D * predRel7_1 R D H I * predYQ R D -
      (predIotaRX R D * (predB R D 0 * predT R D * predQ0Mat R D 0 +
         predB R D 1 * predT R D * predQ0Mat R D 1 +
         predB R D 2 * predT R D * predQ0Mat R D 2) * predYQ R D +
       predNR R D true * predG R D * predQ1Mat R D 1 * predYQ R D -
       predSpb2 R D * predG R D * predQ1Mat R D 2 * predYQ R D)) ∧
    (pD R (predRel7S R D false) =
      predRel7_0 R D I * predYQ R D - predYP R D * predRel7_1 R D H I * predXQ R D -
      (predIotaRY R D * (predB R D 0 * predT R D * predQ0Mat R D 0 +
         predB R D 1 * predT R D * predQ0Mat R D 1 +
         predB R D 2 * predT R D * predQ0Mat R D 2) * predXQ R D +
       predSpb1 R D * predG R D * predQ1Mat R D 1 * predYQ R D -
       predSpb0 R D * predG R D * predQ1Mat R D 0 * predXQ R D +
       predNR R D false * predG R D * predQ1Mat R D 1 * predXQ R D)) := by
  have ht := c0_t (withPin := true) R; have hg := c0_g (withPin := true) R
  have h1 : ∀ (x : (vAlg R).A), pSingle R (D := D) .p0 .q1 (eV R 1 * x) = pSingle R .p0 .q1 x := fun x ↦
    pVal_ext R fun j l ↦ by simp only [val_pSingle]; split_ifs <;> first | rfl | simp [← mul_assoc, eV_idem]
  have h6 : ∀ (x : (vAlg R).A), pSingle R (D := D) .p0 .q1 (x * eV R 6) = pSingle R .p0 .q1 x := fun x ↦
    pVal_ext R fun j l ↦ by simp only [val_pSingle]; split_ifs <;> first | rfl | simp [mul_assoc, eV_idem]
  have hrx : ∀ k : Fin 3, predIotaRX R D * predB R D k = if k = 1 then pSingle R .p0 .e (-D.inf.u.h₁) else 0 := fun k ↦ by
    unfold predIotaRX predB; fin_cases k <;> simp [add_mul, pSingle_mul, PredIdx.base, D.inf.u.h₁_spec.right]
  have hry : ∀ k : Fin 3, predIotaRY R D * predB R D k = if k = 1 then pSingle R .p0 .e (-D.zero.u.h₁) else 0 := fun k ↦ by
    unfold predIotaRY predB; fin_cases k <;> simp [pSingle_mul, PredIdx.base, D.zero.u.h₁_spec.right]
  constructor
  · rw [predRel7S, pD_zero, predNR, predSpb2]
    simp only [mul_add, add_mul, ← mul_assoc, hrx, ↓reduceIte, Fin.reduceEq, zero_mul, zero_add, add_zero, sub_zero]
    unfold predRel7_0 predRel7_1 predXQ predYQ predXP predT predQ0Mat mkQMat predQ0 mkP1Mat
    have he4u : D.inf.u.h₁ * eV R 4 = D.inf.u.h₁ := D.inf.u.h₁_spec.right
    have he5t : ∀ x, x * p1V R (at_ R) * eV R 5 = x * p1V R (at_ R) := fun x ↦ by
      have h : p1V R (at_ R) * eV R 5 = p1V R (at_ R) := (VSpec.ofC0 ht).right; rw [mul_assoc, h]
    have he6 : ∀ x, pSingle R (D := D) .p0 .q1 (x * eV R 6) = pSingle R .p0 .q1 x := h6
    simp only [r70X, add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg, pSingle_sub, pSingle_add,
      pSingle_neg, pSingle_mul, PredIdx.base, reduceCtorEq, ↓reduceIte, zero_add, add_zero,
      mul_zero, zero_mul, sub_zero, eV_idem, ← mul_assoc, h1, he4u, he5t, he6, p1V_mul, pSingle_zero]
    abel
  · rw [predRel7S, pD_zero, predNR, predSpb0, predSpb1]
    simp only [mul_add, add_mul, ← mul_assoc, hry, ↓reduceIte, Fin.reduceEq, zero_mul, zero_add, add_zero]
    unfold predRel7_0 predRel7_1 predXQ predYQ predYP predT predG predQ0Mat predQ1Mat mkQMat predQ0 predQ1 mkP1Mat
    have he4u : D.zero.u.h₁ * eV R 4 = D.zero.u.h₁ := D.zero.u.h₁_spec.right
    have he4p : D.zero.p1.h₁ * eV R 4 = D.zero.p1.h₁ := D.zero.p1.h₁_spec.right
    have he4n : D.zero.n.h₁ * eV R 4 = D.zero.n.h₁ := D.zero.n.h₁_spec.right
    have he5t : ∀ x, x * p1V R (at_ R) * eV R 5 = x * p1V R (at_ R) := fun x ↦ by
      have h : p1V R (at_ R) * eV R 5 = p1V R (at_ R) := (VSpec.ofC0 ht).right; rw [mul_assoc, h]
    have he5g : ∀ x, x * p1V R (ag R) * eV R 5 = x * p1V R (ag R) := fun x ↦ by
      have h : p1V R (ag R) * eV R 5 = p1V R (ag R) := (VSpec.ofC0 hg).right; rw [mul_assoc, h]
    simp only [r70Y, add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg, pSingle_sub, pSingle_add,
      pSingle_neg, pSingle_mul, PredIdx.base, reduceCtorEq, ↓reduceIte, zero_add, add_zero,
      mul_zero, zero_mul, sub_zero, eV_idem, ← mul_assoc, h1, he4u, he4p, he4n, he5t, he5g, h6,
      p1V_mul, pSingle_zero]
    abel

end PredRel7

end IntegralARC.ProjectiveLine

