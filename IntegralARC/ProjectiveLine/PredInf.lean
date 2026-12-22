/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Crossing.Gr1Push
public import IntegralARC.Kernel.TwistColGauss
public import IntegralARC.ProjectiveLine.InfReduction
public import IntegralARC.ProjectiveLine.PredInfSplit
public import IntegralARC.ProjectiveLine.PredTests
public import IntegralARC.ProjectiveLine.SuccInf

/-! # The test at `∞` for the predecessor

The test `p1TestUInf` evaluated at the predecessor diagram is a twisted complex with 30 generators.
After the splitting of `ν̃₂` (`exists_predNuTildeInf`) eleven pairs of generators cancel, and the
remaining eight are filtered by `t`, the three-term complex `tInf3` with entry `(1 + D) t q₀ - t V`,
and the test for `q₀` at `∞`.
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift IntegralARC.Lift.FiniteDirectedDGA
  IntegralARC.Kernel IntegralARC.Kernel.TwistCol
open scoped BigOperators

/-! ## The eight-generator complex -/

section Small

variable (R : Type) [CommRing R]

/-- `t q₀` at `∞`, before composing with `y_Q`. -/
abbrev predAlp : (vAlg R).A := p1V R (at_ R * aq0 R 2)
/-- `t V` at `∞`, before composing with `y_Q`. -/
abbrev predBet : (vAlg R).A := p1V R (at_ R * aV R 3)

lemma predAlp_cl : VClosed0 R 4 6 (predAlp R) := VClosed0.ofC0 ((c0_t R).mul (c0_aq0 R 2))
lemma predBet_cl : VClosed0 R 4 6 (predBet R) := VClosed0.ofC0 ((c0_t R).mul (c0_aV R 3))

end Small

/-! ## Indices -/

/-- Generators of the induced test at `∞`. -/
abbrev PInfIdx : Type := { p : Fin 5 × PredIdx // p.2.vert = (![2, 3, 5, 6, 7] : Fin 5 → Fin 8) p.1 }

/-- Generators surviving the elimination. -/
inductive PInfS : Type
  | q2 | qr1 | a2 | b2 | c3 | h | qy | qr
  deriving DecidableEq

/-- Pairs of cancelling generators. -/
inductive PInfP : Type
  | a0 | a1 | b0 | b1 | c0 | c1 | c2 | q0 | q1 | qr | x
  deriving DecidableEq

instance : Fintype PInfS := Fintype.ofList [.q2, .qr1, .a2, .b2, .c3, .h, .qy, .qr]
  (fun x ↦ by cases x <;> decide)
instance : Fintype PInfP := Fintype.ofList [.a0, .a1, .b0, .b1, .c0, .c1, .c2, .q0, .q1, .qr, .x]
  (fun x ↦ by cases x <;> decide)

@[reducible] def PInfS.idx : PInfS → Fin 5 × PredIdx
  | .q2 => (0, .r0q 2) | .qr1 => (0, .r0qr 1) | .a2 => (1, .r1a 2) | .b2 => (1, .r1b 2)
  | .c3 => (1, .r1c 3) | .h => (2, .h) | .qy => (3, .q0y) | .qr => (3, .q0r)

@[reducible] def PInfP.idxL : PInfP → Fin 5 × PredIdx
  | .a0 => (0, .r0a 0) | .a1 => (0, .r0a 1) | .b0 => (0, .r0b 0) | .b1 => (0, .r0b 1)
  | .c0 => (0, .r0c 0) | .c1 => (0, .r0c 1) | .c2 => (0, .r0c 2)
  | .q0 => (0, .r0q 0) | .q1 => (0, .r0q 1) | .qr => (0, .r0qr 0) | .x => (3, .q0x)

@[reducible] def PInfP.idxR : PInfP → Fin 5 × PredIdx
  | .a0 => (1, .r1a 0) | .a1 => (1, .r1a 1) | .b0 => (1, .r1b 0) | .b1 => (1, .r1b 1)
  | .c0 => (1, .r1c 0) | .c1 => (1, .r1c 1) | .c2 => (1, .r1c 2)
  | .q0 => (1, .r1qx) | .q1 => (1, .r1qy) | .qr => (1, .r1qr) | .x => (4, .q1)

def pInfFun : PInfS ⊕ (PInfP ⊕ PInfP) → PInfIdx
  | .inl s => ⟨s.idx, by cases s <;> rfl⟩
  | .inr (.inl c) => ⟨c.idxL, by cases c <;> rfl⟩
  | .inr (.inr c) => ⟨c.idxR, by cases c <;> rfl⟩

def pInfInv : PredIdx → PInfS ⊕ (PInfP ⊕ PInfP)
  | .r0a 0 => .inr (.inl .a0) | .r0a 1 => .inr (.inl .a1)
  | .r0b 0 => .inr (.inl .b0) | .r0b 1 => .inr (.inl .b1)
  | .r0c 0 => .inr (.inl .c0) | .r0c 1 => .inr (.inl .c1) | .r0c 2 => .inr (.inl .c2)
  | .r0q 0 => .inr (.inl .q0) | .r0q 1 => .inr (.inl .q1) | .r0q 2 => .inl .q2
  | .r0qr 0 => .inr (.inl .qr) | .r0qr 1 => .inl .qr1
  | .r1a 0 => .inr (.inr .a0) | .r1a 1 => .inr (.inr .a1) | .r1a 2 => .inl .a2
  | .r1b 0 => .inr (.inr .b0) | .r1b 1 => .inr (.inr .b1) | .r1b 2 => .inl .b2
  | .r1c 0 => .inr (.inr .c0) | .r1c 1 => .inr (.inr .c1) | .r1c 2 => .inr (.inr .c2)
  | .r1c 3 => .inl .c3
  | .r1qx => .inr (.inr .q0) | .r1qy => .inr (.inr .q1) | .r1qr => .inr (.inr .qr)
  | .h => .inl .h | .q0x => .inr (.inl .x) | .q0y => .inl .qy | .q0r => .inl .qr
  | .q1 => .inr (.inr .x)
  | _ => .inl .h

lemma pInfInv_fun (x : PInfS ⊕ (PInfP ⊕ PInfP)) : pInfInv (pInfFun x).1.2 = x := by
  rcases x with s | c | c
  · cases s <;> rfl
  · cases c <;> rfl
  · cases c <;> rfl

lemma pInfFun_inv (p : PInfIdx) : pInfFun (pInfInv p.1.2) = p := by
  have key : ∀ i : PredIdx, (i.vert = 2 ∨ i.vert = 3 ∨ i.vert = 5 ∨ i.vert = 6 ∨ i.vert = 7) →
      (pInfFun (pInfInv i)).1.2 = i := by
    intro i hi
    cases i with
    | r0a k | r0b k | r0c k | r0q k | r0qr k | r1a k | r1b k | r1c k => fin_cases k <;> rfl
    | p0 | p1r | p1x | p1y | e => exact absurd hi (by decide)
    | _ => rfl
  have hinj : ∀ a b : Fin 5, (![2, 3, 5, 6, 7] : Fin 5 → Fin 8) a = (![2, 3, 5, 6, 7] : Fin 5 → Fin 8) b → a = b := by
    decide
  obtain ⟨⟨a, i⟩, hp⟩ := p
  have hi : i.vert = 2 ∨ i.vert = 3 ∨ i.vert = 5 ∨ i.vert = 6 ∨ i.vert = 7 := by
    change i.vert = _ at hp
    rw [hp]; fin_cases a <;> simp
  have h2 := key i hi
  refine Subtype.ext (Prod.ext (hinj _ _ ?_) h2)
  exact (pInfFun (pInfInv i)).2.symm.trans ((congrArg PredIdx.vert h2).trans hp)

def pInfEquiv : PInfS ⊕ (PInfP ⊕ PInfP) ≃ PInfIdx where
  toFun := pInfFun
  invFun p := pInfInv p.1.2
  left_inv := pInfInv_fun
  right_inv := pInfFun_inv

/-! ## Entries of the induced test -/

section Entries

variable (R : Type) [CommRing R] (D : PredData R) (H : PredHData R D)
  (φ : (p1Alg R true).Hom (TwistEnd.dga (p1PredData R D)))
  (hv : P1PredDiagVertexMap R D φ)

/-- The induced test at `∞`. -/
abbrev predInfT : Data (vAlg R) PInfIdx := p1PredInduceSub R D φ hv (p1TestUInf R true)

/-- Test differential of `p1TestUInf`. -/
private abbrev infDel (a b : Fin 5) : pathAlgebra R (P1V true) :=
  @DrinfeldTest.δ R _ 8 (p1DiagQuiver true) (p1QD R true) (p1TestUInf R true) a b

private lemma φ_zero : φ.toAlgebraHom (0 : pathAlgebra R (P1V true)) = 0 := map_zero φ.toAlgebraHom
private lemma φ_mul (x y : pathAlgebra R (P1V true)) :
    φ.toAlgebraHom (x * y) = φ.toAlgebraHom x * φ.toAlgebraHom y := map_mul φ.toAlgebraHom x y
private lemma φ_add (x y : pathAlgebra R (P1V true)) :
    φ.toAlgebraHom (x + y) = φ.toAlgebraHom x + φ.toAlgebraHom y := map_add φ.toAlgebraHom x y
private lemma φ_sub (x y : pathAlgebra R (P1V true)) :
    φ.toAlgebraHom (x - y) = φ.toAlgebraHom x - φ.toAlgebraHom y := map_sub φ.toAlgebraHom x y

private lemma infT_δ (p q : PInfIdx) : (predInfT R D φ hv).δ p q =
    (if p.1.1 = q.1.1 then (((![1, 0, -1, 0, -1] : Fin 5 → ℤ) p.1.1).negOnePow : ℤ) •
      p1PredDelta R D p.1.2 q.1.2 else 0) +
      pVal R (φ.toAlgebraHom (infDel R p.1.1 q.1.1)) p.1.2 q.1.2 := rfl

variable {φ}

private lemma pVal_zero_mul (M : PMat R D) (j i : PredIdx) :
    pVal R ((0 : PMat R D) * M) j i = 0 := by
  rw [pVal_mul]
  exact Finset.sum_eq_zero fun l _ ↦ zero_mul _

private lemma val_alpha (hφ : PredBasicAgree R D H φ) :
    φ.toAlgebraHom (at_ R * aq0 R 2 * yQ R) = pSingle R .e .q1 (predAlp R) := by
  refine (φ_mul R D φ _ _).trans ((congrArg₂ (· * ·) ((φ_mul R D φ _ _).trans
    (congrArg₂ (· * ·) hφ.t (hφ.q0 2))) hφ.yQ).trans ?_)
  change predT R D * predQ0Mat R D 2 * predYQ R D = _
  have ht : VSpec R 4 5 0 (p1V R (at_ R)) := VSpec.ofC0 (c0_t R)
  have hq : VSpec R 5 6 0 (p1V R (aq0 R 2)) := VSpec.ofC0 (c0_aq0 R 2)
  rw [predT, predQ0Mat, mkQMat, predYQ]
  simp only [mul_add, add_mul, pSingle_mul, reduceCtorEq, ↓reduceIte, add_zero, zero_add,
    PredIdx.base]
  refine congrArg (pSingle R PredIdx.e PredIdx.q1) ?_
  change p1V R (at_ R) * eV R 5 * p1V R (aq0 R 2) * eV R 6 * eV R 6 = _
  rw [ht.right, mul_assoc, mul_assoc, eV_idem, hq.right, predAlp, p1V_mul]

private lemma val_beta (hφ : PredBasicAgree R D H φ) :
    φ.toAlgebraHom (at_ R * aV R 3 * yQ R) = pSingle R .e .q1 (predBet R) := by
  refine (φ_mul R D φ _ _).trans ((congrArg₂ (· * ·) ((φ_mul R D φ _ _).trans
    (congrArg₂ (· * ·) hφ.t (hφ.v 3))) hφ.yQ).trans ?_)
  change predT R D * predVMat R D 3 * predYQ R D = _
  have ht : VSpec R 4 5 0 (p1V R (at_ R)) := VSpec.ofC0 (c0_t R)
  have hq : VSpec R 5 6 0 (p1V R (aV R 3)) := VSpec.ofC0 (c0_aV R 3)
  rw [predT, predVMat, mkQMat, predYQ]
  simp only [mul_add, add_mul, pSingle_mul, reduceCtorEq, ↓reduceIte, add_zero, zero_add,
    PredIdx.base]
  refine congrArg (pSingle R PredIdx.e PredIdx.q1) ?_
  change p1V R (at_ R) * eV R 5 * p1V R (aV R 3) * eV R 6 * eV R 6 = _
  rw [ht.right, mul_assoc, mul_assoc, eV_idem, hq.right, predBet, p1V_mul]

private lemma mul_pSingle_val (M : PMat R D) {x : (vAlg R).A} (hx : VSpec R 4 6 0 x) (j i : PredIdx) :
    pVal R (M * pSingle R .e .q1 x) j i = if i = .q1 then pVal R M j .e * x else 0 := by
  rw [pVal_mul, Finset.sum_eq_single PredIdx.e
    (fun l _ hl ↦ by rw [val_pSingle, ite_eq_right (fun h ↦ hl h.1), mul_zero]) (by simp), val_pSingle]
  split_ifs with h1 h2 h2
  · change _ * (eV R 4 * x * eV R 6) = _; rw [hx.left, hx.right]
  · exact absurd h1.2 h2
  · exact absurd ⟨rfl, h2⟩ h1
  · exact mul_zero _

private lemma val_f (hφ : PredBasicAgree R D H φ) {N2 : PMat R D}
    (hN2 : φ.toAlgebraHom (av R 2) = N2) (j i : PredIdx) :
    pVal R (φ.toAlgebraHom (uInfF R)) j i = if i = .q1 then
      pVal R N2 j .e * predAlp R + (if j = .r1c 3 then predAlp R - predBet R else 0) else 0 := by
  have h : uInfF (withPin := true) R = ac R 3 * (at_ R * aq0 R 2 * yQ R) +
      av R 2 * (at_ R * aq0 R 2 * yQ R) - ac R 3 * (at_ R * aV R 3 * yQ R) := by
    unfold uInfF; simp only [add_mul, mul_assoc]
  have h2 : φ.toAlgebraHom (uInfF R) = predC R D 3 * pSingle R .e .q1 (predAlp R) +
      N2 * pSingle R .e .q1 (predAlp R) - predC R D 3 * pSingle R .e .q1 (predBet R) :=
    (congrArg φ.toAlgebraHom h).trans ((φ_sub R D φ _ _).trans (congrArg₂ (· - ·)
      ((φ_add R D φ _ _).trans (congrArg₂ (· + ·)
        ((φ_mul R D φ _ _).trans (congrArg₂ (· * ·) (hφ.c 3) (val_alpha R D H hφ)))
        ((φ_mul R D φ _ _).trans (congrArg₂ (· * ·) hN2 (val_alpha R D H hφ)))))
      ((φ_mul R D φ _ _).trans (congrArg₂ (· * ·) (hφ.c 3) (val_beta R D H hφ)))))
  rw [h2]
  change pVal R (predC R D 3 * pSingle R .e .q1 (predAlp R)) j i +
    pVal R (N2 * pSingle R .e .q1 (predAlp R)) j i -
    pVal R (predC R D 3 * pSingle R .e .q1 (predBet R)) j i = _
  rw [mul_pSingle_val R D _ (predAlp_cl R).spec, mul_pSingle_val R D _ (predAlp_cl R).spec,
    mul_pSingle_val R D _ (predBet_cl R).spec, predC, val_pSingle]
  by_cases hi : i = .q1
  · simp only [hi, ↓reduceIte, and_true]
    by_cases hj : j = .r1c 3
    · simp only [hj, ↓reduceIte]
      change eV R 4 * eV R 4 * eV R 4 * _ + _ - eV R 4 * eV R 4 * eV R 4 * _ = _
      rw [eV_idem, eV_idem, (predAlp_cl R).spec.left, (predBet_cl R).spec.left]; abel
    · simp only [hj, ↓reduceIte, zero_mul, zero_add, sub_zero, add_zero]
  · simp only [hi, ↓reduceIte, add_zero, sub_zero]

private lemma val_h (hφ : PredBasicAgree R D H φ) {N3 : PMat R D}
    (hN3 : φ.toAlgebraHom (avR R 3) = N3) (j i : PredIdx) :
    pVal R (φ.toAlgebraHom (uInfH R)) j i =
      if i = .q1 then pVal R N3 j .e * predAlp R else 0 := by
  have h : uInfH (withPin := true) R = acR R 4 * (at_ R * aq0 R 2 * yQ R) +
      avR R 3 * (at_ R * aq0 R 2 * yQ R) - acR R 4 * (at_ R * aV R 3 * yQ R) := by
    unfold uInfH; simp only [add_mul, mul_assoc]
  have h2 : φ.toAlgebraHom (uInfH R) = 0 * pSingle R .e .q1 (predAlp R) +
      N3 * pSingle R .e .q1 (predAlp R) - 0 * pSingle R .e .q1 (predBet R) :=
    (congrArg φ.toAlgebraHom h).trans ((φ_sub R D φ _ _).trans (congrArg₂ (· - ·)
      ((φ_add R D φ _ _).trans (congrArg₂ (· + ·)
        ((φ_mul R D φ _ _).trans (congrArg₂ (· * ·) (hφ.cR 4) (val_alpha R D H hφ)))
        ((φ_mul R D φ _ _).trans (congrArg₂ (· * ·) hN3 (val_alpha R D H hφ)))))
      ((φ_mul R D φ _ _).trans (congrArg₂ (· * ·) (hφ.cR 4) (val_beta R D H hφ)))))
  refine (congrArg (fun M : PMat R D ↦ pVal R M j i) h2).trans ?_
  refine Eq.trans ?_ (mul_pSingle_val R D N3 (predAlp_cl R).spec j i)
  change pVal R (0 * pSingle R .e .q1 (predAlp R)) j i + pVal R (N3 * _) j i -
    pVal R (0 * pSingle R .e .q1 (predBet R)) j i = _
  rw [pVal_zero_mul, pVal_zero_mul, zero_add, sub_zero]

private lemma val_bt (hφ : PredBasicAgree R D H φ) (j i : PredIdx) :
    pVal R (φ.toAlgebraHom (ab R 2 * at_ R)) j i =
      if j = .r1b 2 ∧ i = .h then p1V R (at_ R) else 0 := by
  have ht : VSpec R 4 5 0 (p1V R (at_ R)) := VSpec.ofC0 (c0_t R)
  refine (congrArg (fun M : PMat R D ↦ pVal R M j i)
    ((φ_mul R D φ _ _).trans (congrArg₂ (· * ·) (hφ.b 2) hφ.t))).trans ?_
  change pVal R (predB R D 2 * predT R D) j i = _
  rw [predB, predT, pSingle_mul, ite_eq_left rfl, val_pSingle]
  refine if_congr Iff.rfl ?_ rfl
  change eV R 4 * (eV R 4 * eV R 4 * p1V R (at_ R)) * eV R 5 = _
  rw [eV_idem, ht.left, ht.left, ht.right]

private lemma val_bRt (hφ : PredBasicAgree R D H φ) (j i : PredIdx) :
    pVal R (φ.toAlgebraHom (abR R 3 * at_ R)) j i = 0 := by
  refine (congrArg (fun M : PMat R D ↦ pVal R M j i)
    ((φ_mul R D φ _ _).trans (congrArg₂ (· * ·) (hφ.bR 3) hφ.t))).trans ?_
  exact pVal_zero_mul R D (predT R D) j i

private lemma val_xq (hφ : PredBasicAgree R D H φ) (j i : PredIdx) :
    pVal R (φ.toAlgebraHom (xQ R)) j i = if j = .q0x ∧ i = .q1 then eV R 6 else 0 := by
  rw [hφ.xQ, predXQ, val_pSingle]
  refine if_congr Iff.rfl ?_ rfl
  change eV R 6 * eV R 6 * eV R 6 = _
  rw [eV_idem, eV_idem]

/-- Entries of the induced test. `n2`, `n3` are the columns of `ν̃₂` and `X ν̃₂`. -/
def infE (n2 n3 : PredIdx → (vAlg R).A) (a : Fin 5) (j : PredIdx) (b : Fin 5) (i : PredIdx) :
    (vAlg R).A :=
  match a.1, b.1 with
  | 0, 0 => -p1PredDelta R D j i
  | 1, 1 => p1PredDelta R D j i
  | 2, 2 => -p1PredDelta R D j i
  | 3, 3 => p1PredDelta R D j i
  | 4, 4 => -p1PredDelta R D j i
  | 0, 1 => pVal R (predXR R D) j i
  | 1, 2 => if j = .r1b 2 ∧ i = .h then p1V R (at_ R) else 0
  | 1, 4 => if i = .q1 then n2 j * predAlp R +
      (if j = .r1c 3 then predAlp R - predBet R else 0) else 0
  | 0, 4 => if i = .q1 then n3 j * predAlp R else 0
  | 3, 4 => if j = .q0x ∧ i = .q1 then eV R 6 else 0
  | _, _ => 0

private lemma infT_eq (hφ : PredBasicAgree R D H φ) {N2 N3 : PMat R D}
    (hN2 : φ.toAlgebraHom (av R 2) = N2) (hN3 : φ.toAlgebraHom (avR R 3) = N3) (p q : PInfIdx) :
    (predInfT R D φ hv).δ p q =
      infE R D (fun j ↦ pVal R N2 j .e) (fun j ↦ pVal R N3 j .e) p.1.1 p.1.2 q.1.1 q.1.2 := by
  rw [infT_δ]
  obtain ⟨⟨a, j⟩, hp⟩ := p
  obtain ⟨⟨b, i⟩, hq⟩ := q
  change (if a = b then (((![1, 0, -1, 0, -1] : Fin 5 → ℤ) a).negOnePow : ℤ) •
    p1PredDelta R D j i else 0) + pVal R (φ.toAlgebraHom (infDel R a b)) j i =
      infE R D _ _ a j b i
  clear hp hq
  have h0 : ∀ c : pathAlgebra R (P1V true), c = 0 → pVal R (φ.toAlgebraHom c) j i = 0 :=
    fun c hc ↦ by rw [hc, φ_zero]; rfl
  have np0 : ((0 : ℤ).negOnePow : ℤ) = 1 := by decide
  have np1 : ((1 : ℤ).negOnePow : ℤ) = -1 := by decide
  have npm1 : ((-1 : ℤ).negOnePow : ℤ) = -1 := by decide
  fin_cases a <;> fin_cases b
  case «0».«0» =>
    refine (congrArg₂ (· + ·) (ite_eq_left rfl) (h0 _ rfl)).trans ((add_zero _).trans ?_)
    change ((1 : ℤ).negOnePow : ℤ) • p1PredDelta R D j i = -p1PredDelta R D j i
    rw [np1, neg_one_zsmul]
  case «1».«1» =>
    refine (congrArg₂ (· + ·) (ite_eq_left rfl) (h0 _ rfl)).trans ((add_zero _).trans ?_)
    change ((0 : ℤ).negOnePow : ℤ) • p1PredDelta R D j i = p1PredDelta R D j i
    rw [np0, one_zsmul]
  case «2».«2» =>
    refine (congrArg₂ (· + ·) (ite_eq_left rfl) (h0 _ rfl)).trans ((add_zero _).trans ?_)
    change ((-1 : ℤ).negOnePow : ℤ) • p1PredDelta R D j i = -p1PredDelta R D j i
    rw [npm1, neg_one_zsmul]
  case «3».«3» =>
    refine (congrArg₂ (· + ·) (ite_eq_left rfl) (h0 _ rfl)).trans ((add_zero _).trans ?_)
    change ((0 : ℤ).negOnePow : ℤ) • p1PredDelta R D j i = p1PredDelta R D j i
    rw [np0, one_zsmul]
  case «4».«4» =>
    refine (congrArg₂ (· + ·) (ite_eq_left rfl) (h0 _ rfl)).trans ((add_zero _).trans ?_)
    change ((-1 : ℤ).negOnePow : ℤ) • p1PredDelta R D j i = -p1PredDelta R D j i
    rw [npm1, neg_one_zsmul]
  case «0».«1» =>
    rw [ite_eq_right (by decide), zero_add]
    exact congrArg (fun M : PMat R D ↦ pVal R M j i) hφ.xR
  case «1».«2» => rw [ite_eq_right (by decide), zero_add]; exact val_bt R D H hφ j i
  case «0».«2» => rw [ite_eq_right (by decide), zero_add]; exact val_bRt R D H hφ j i
  case «1».«4» => rw [ite_eq_right (by decide), zero_add]; exact val_f R D H hφ hN2 j i
  case «0».«4» => rw [ite_eq_right (by decide), zero_add]; exact val_h R D H hφ hN3 j i
  case «3».«4» => rw [ite_eq_right (by decide), zero_add]; exact val_xq R D H hφ j i
  all_goals
    rw [ite_eq_right (by decide), zero_add]
    exact h0 _ rfl

end Entries

/-! ## The splitting of `ν̃₂` as a change of basis -/

section Shift

variable (R : Type) [CommRing R] (D : PredData R) (H : PredHData R D)
  (φ : (p1Alg R true).Hom (TwistEnd.dga (p1PredData R D)))
  (hv : P1PredDiagVertexMap R D φ)

private def xrTab (j i : PredIdx) : (vAlg R).A :=
  match j, i with
  | .r0a 0, .r1a 0 | .r0a 1, .r1a 1 => eV R 4
  | .r0b 0, .r1b 0 | .r0b 1, .r1b 1 => eV R 4
  | .r0c 0, .r1c 0 | .r0c 1, .r1c 1 | .r0c 2, .r1c 2 => eV R 4
  | .r0q 0, .r1qx | .r0q 1, .r1qy => eV R 6
  | .r0qr 0, .r1qr => eV R 7
  | _, _ => 0

/-- Last column of the test after the change of basis. -/
private def colTab (D0 D2 : (vAlg R).A) (j i : PredIdx) : (vAlg R).A :=
  match j, i with
  | .r1c 3, .q1 => D0 * predAlp R + predAlp R - predBet R
  | .r1b 2, .q1 => D2 * predAlp R
  | _, _ => 0

private def btTab (j i : PredIdx) : (vAlg R).A :=
  match j, i with
  | .r1b 2, .h => p1V R (at_ R)
  | _, _ => 0

private def xqTab (j i : PredIdx) : (vAlg R).A :=
  match j, i with
  | .q0x, .q1 => eV R 6
  | _, _ => 0

/-- Entries of the test after the change of basis. -/
private def infF (D0 D2 : (vAlg R).A) (a : Fin 5) (j : PredIdx) (b : Fin 5) (i : PredIdx) :
    (vAlg R).A :=
  match a.1, b.1 with
  | 0, 0 => -p1PredDelta R D j i
  | 1, 1 => p1PredDelta R D j i
  | 2, 2 => -p1PredDelta R D j i
  | 3, 3 => p1PredDelta R D j i
  | 4, 4 => -p1PredDelta R D j i
  | 0, 1 => xrTab R j i
  | 1, 2 => btTab R j i
  | 1, 4 => colTab R D0 D2 j i
  | 3, 4 => xqTab R j i
  | _, _ => 0

private def infMu (l3 : R1Idx → (vAlg R).A) (l2 : R0Idx → (vAlg R).A) (a : Fin 5) (j : PredIdx) :
    (vAlg R).A :=
  match a.1 with
  | 0 => if h : j.vert = 2 then -(l2 ⟨j, h⟩ * predAlp R) else 0
  | 1 => if h : j.vert = 3 then l3 ⟨j, h⟩ * predAlp R else 0
  | _ => 0

private def infB : PInfIdx := ⟨(4, .q1), rfl⟩

variable {D φ}

private lemma sum_infE (n2 n3 : PredIdx → (vAlg R).A) (l3 : R1Idx → (vAlg R).A)
    (l2 : R0Idx → (vAlg R).A) (a : Fin 5) (j : PredIdx) :
    ∑ q : PInfIdx, infE R D n2 n3 a j q.1.1 q.1.2 * infMu R l3 l2 q.1.1 q.1.2 =
      ∑ r : R0Idx, infE R D n2 n3 a j 0 r.1 * -(l2 r * predAlp R) +
        ∑ r : R1Idx, infE R D n2 n3 a j 1 r.1 * (l3 r * predAlp R) := by
  have h0 : ∀ i : PredIdx, ¬ i.vert = 2 → infMu R l3 l2 0 i = 0 := fun i hi ↦ dif_neg hi
  have h1 : ∀ i : PredIdx, ¬ i.vert = 3 → infMu R l3 l2 1 i = 0 := fun i hi ↦ dif_neg hi
  have h2 : ∀ i : PredIdx, infMu R l3 l2 2 i = 0 := fun _ ↦ rfl
  have h3 : ∀ i : PredIdx, infMu R l3 l2 3 i = 0 := fun _ ↦ rfl
  have h4 : ∀ i : PredIdx, infMu R l3 l2 4 i = 0 := fun _ ↦ rfl
  rw [← sum_subtype_of_zero (fun q : Fin 5 × PredIdx ↦ q.2.vert = (![2, 3, 5, 6, 7] : Fin 5 → Fin 8) q.1)
    (fun q ↦ infE R D n2 n3 a j q.1 q.2 * infMu R l3 l2 q.1 q.2) ?_, Fintype.sum_prod_type,
    Fin.sum_univ_five]
  · simp only [h2, h3, h4, mul_zero, Finset.sum_const_zero, add_zero]
    rw [sum_subtype_of_zero (fun i : PredIdx ↦ i.vert = 2) _ fun i hi ↦ by rw [h0 i hi, mul_zero],
      sum_subtype_of_zero (fun i : PredIdx ↦ i.vert = 3) _ fun i hi ↦ by rw [h1 i hi, mul_zero]]
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun r _ ↦ congrArg (_ * ·) (dif_pos r.2))
      (Finset.sum_congr rfl fun r _ ↦ congrArg (_ * ·) (dif_pos r.2))
  · rintro ⟨b, i⟩ hi
    have : infMu R l3 l2 b i = 0 := by
      fin_cases b
      · exact h0 i hi
      · exact h1 i hi
      · exact h2 i
      · exact h3 i
      · exact h4 i
    exact (congrArg (_ * ·) this).trans (mul_zero _)

/-- The splitting data of `ν̃₂`. -/
structure PredInfSplit (N2 N3 : PMat R D) (D0 D2 : (vAlg R).A) where
  l3 : R1Idx → (vAlg R).A
  l2 : R0Idx → (vAlg R).A
  l3_spec : ∀ j, VSpec R j.1.base 4 (-1 - j.1.deg) (l3 j)
  l2_spec : ∀ r, VSpec R r.1.base 4 (-2 - r.1.deg) (l2 r)
  d_l3 : ∀ j, (∑ l : R1Idx, p1PredDelta R D j.1 l.1 * l3 l) +
      ((j.1.deg).negOnePow : ℤ) • (vAlg R).d (l3 j) =
    pVal R N2 j.1 .e - (if j.1 = .r1c 3 then D0 else 0) - (if j.1 = .r1b 2 then D2 else 0)
  d_l2 : ∀ r, (∑ l : R0Idx, p1PredDelta R D r.1 l.1 * l2 l) +
      ((r.1.deg).negOnePow : ℤ) • (vAlg R).d (l2 r) =
    pVal R N3 r.1 .e - ∑ j : R1Idx, pVal R (predXR R D) r.1 j.1 * l3 j

variable {N2 N3 : PMat R D} {D0 D2 : (vAlg R).A} (L : PredInfSplit R N2 N3 D0 D2)

private def infShiftMu (p : PInfIdx) : (vAlg R).A := infMu R L.l3 L.l2 p.1.1 p.1.2

private lemma infShiftMu_0 (j : PredIdx) (hj : j.vert = 2) :
    infShiftMu R L ⟨(0, j), hj⟩ = -(L.l2 ⟨j, hj⟩ * predAlp R) := dif_pos hj

private lemma infShiftMu_1 (j : PredIdx) (hj : j.vert = 3) :
    infShiftMu R L ⟨(1, j), hj⟩ = L.l3 ⟨j, hj⟩ * predAlp R := dif_pos hj

private lemma infShiftMu_spec (p : PInfIdx) :
    VSpec R p.1.2.base 6 ((predInfT R D φ hv).deg infB - (predInfT R D φ hv).deg p)
      (infShiftMu R L p) := by
  obtain ⟨⟨a, j⟩, hp⟩ := p
  have hα := (predAlp_cl R).spec
  fin_cases a
  · refine (infShiftMu_0 R L j hp).symm ▸ (((L.l2_spec ⟨j, hp⟩).mul hα).neg.cast_deg ?_)
    change -2 - j.deg + 0 = (-1 + 0) - (1 + j.deg); ring
  · refine (infShiftMu_1 R L j hp).symm ▸ (((L.l3_spec ⟨j, hp⟩).mul hα).cast_deg ?_)
    change -1 - j.deg + 0 = (-1 + 0) - (0 + j.deg); ring
  · exact VSpec.zero
  · exact VSpec.zero
  · exact VSpec.zero

private lemma infT_B (hφ : PredBasicAgree R D H φ)
    (hN2 : φ.toAlgebraHom (av R 2) = N2) (hN3 : φ.toAlgebraHom (avR R 3) = N3) (q : PInfIdx) :
    (predInfT R D φ hv).δ infB q = 0 := by
  rw [infT_eq R D H hv hφ hN2 hN3]
  obtain ⟨⟨b, i⟩, hq⟩ := q
  fin_cases b
  · rfl
  · rfl
  · rfl
  · rfl
  · exact neg_eq_zero.mpr rfl

private lemma d_mul_alp (x : (vAlg R).A) {m : ℤ} (hx : x ∈ (vAlg R).grading m) :
    (vAlg R).d (x * predAlp R) = (vAlg R).d x * predAlp R :=
  vd_mul_rcl R hx (predAlp_cl R).closed

private lemma infT_colD (hφ : PredBasicAgree R D H φ)
    (hN2 : φ.toAlgebraHom (av R 2) = N2) (hN3 : φ.toAlgebraHom (avR R 3) = N3) (p : PInfIdx) :
    (predInfT R D φ hv).δ p infB - TwistCol.colD (predInfT R D φ hv) (infShiftMu R L) p =
      infF R D D0 D2 p.1.1 p.1.2 4 .q1 := by
  have hs : ∑ q, (predInfT R D φ hv).δ p q * infShiftMu R L q =
      ∑ r : R0Idx, infE R D (fun j ↦ pVal R N2 j .e) (fun j ↦ pVal R N3 j .e) p.1.1 p.1.2 0 r.1 *
          -(L.l2 r * predAlp R) +
        ∑ r : R1Idx, infE R D (fun j ↦ pVal R N2 j .e) (fun j ↦ pVal R N3 j .e) p.1.1 p.1.2 1 r.1 *
          (L.l3 r * predAlp R) :=
    (Finset.sum_congr rfl fun q _ ↦
      congrArg (· * _) (infT_eq R D H hv hφ hN2 hN3 p q)).trans (sum_infE R _ _ L.l3 L.l2 _ _)
  rw [TwistCol.colD, hs, infT_eq R D H hv hφ hN2 hN3]
  obtain ⟨⟨a, j⟩, hp⟩ := p
  fin_cases a
  · have hj : j.vert = 2 := hp
    change pVal R N3 j .e * predAlp R -
      (∑ r : R0Idx, -p1PredDelta R D j r.1 * -(L.l2 r * predAlp R) +
        ∑ r : R1Idx, pVal R (predXR R D) j r.1 * (L.l3 r * predAlp R) +
        ((1 + j.deg).negOnePow : ℤ) • (vAlg R).d (infShiftMu R L ⟨(0, j), hj⟩)) = 0
    have hsg : ((1 + j.deg).negOnePow : ℤ) = -((j.deg).negOnePow : ℤ) := by
      rw [Int.negOnePow_add, Int.negOnePow_one]; simp
    have h := congrArg (· * predAlp R) (L.d_l2 ⟨j, hp⟩)
    simp only [add_mul, sub_mul, Finset.sum_mul, smul_mul_assoc, mul_assoc] at h
    rw [infShiftMu_0, vd_neg, d_mul_alp R _ (L.l2_spec ⟨j, hp⟩).mem, hsg]
    simp only [neg_mul_neg, smul_neg, neg_smul, neg_neg]
    rw [add_right_comm, h]; abel
  · have hj : j.vert = 3 := hp
    change pVal R N2 j .e * predAlp R + (if j = .r1c 3 then predAlp R - predBet R else 0) -
      (∑ r : R0Idx, 0 * -(L.l2 r * predAlp R) +
        ∑ r : R1Idx, p1PredDelta R D j r.1 * (L.l3 r * predAlp R) +
        ((0 + j.deg).negOnePow : ℤ) • (vAlg R).d (infShiftMu R L ⟨(1, j), hj⟩)) =
      colTab R D0 D2 j .q1
    have h := congrArg (· * predAlp R) (L.d_l3 ⟨j, hp⟩)
    simp only [add_mul, sub_mul, Finset.sum_mul, smul_mul_assoc, mul_assoc, ite_mul, zero_mul] at h
    rw [infShiftMu_1, d_mul_alp R _ (L.l3_spec ⟨j, hp⟩).mem, zero_add]
    simp only [zero_mul, Finset.sum_const_zero, zero_add]
    rw [h]
    have ht : colTab R D0 D2 j .q1 = (if j = .r1c 3 then D0 * predAlp R + predAlp R - predBet R else 0) +
        (if j = .r1b 2 then D2 * predAlp R else 0) := by
      cases j with
      | r1a k | r1b k | r1c k | r0a k | r0b k | r0c k | r0q k | r0qr k =>
        fin_cases k <;> first | exact (add_zero _).symm | exact (zero_add _).symm
      | _ => exact (add_zero _).symm
    rw [ht]
    split_ifs <;> abel
  all_goals
    refine (congrArg (_ - ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (Finset.sum_eq_zero fun r _ ↦ zero_mul _) (Finset.sum_eq_zero fun r _ ↦ zero_mul _))
      ((congrArg (_ • ·) ((vAlg R).d.map_zero)).trans (smul_zero _)))).trans ?_
    rw [add_zero, add_zero, sub_zero]
  · rfl
  · cases j <;> first | rfl | exact absurd hp (by decide) | exact ite_eq_left ⟨rfl, rfl⟩ |
      exact ite_eq_right (by rintro ⟨h, _⟩; exact nomatch h)
  · rfl

private lemma infE_eq_infF (n2 n3 : PredIdx → (vAlg R).A) (a : Fin 5) (j : PredIdx)
    (hj : j.vert = (![2, 3, 5, 6, 7] : Fin 5 → Fin 8) a) (b : Fin 5) (i : PredIdx)
    (hi : i.vert = (![2, 3, 5, 6, 7] : Fin 5 → Fin 8) b) (hb : b ≠ 4) :
    infE R D n2 n3 a j b i = infF R D D0 D2 a j b i := by
  fin_cases b
  · fin_cases a <;> rfl
  · fin_cases a
    · exact pVal_predXR_r0_r1 R D ⟨j, hj⟩ ⟨i, hi⟩
    all_goals rfl
  · fin_cases a
    case «1» =>
      change (if j = .r1b 2 ∧ i = .h then p1V R (at_ R) else 0) = btTab R j i
      cases j with
      | r1a k | r1b k | r1c k | r0a k | r0b k | r0c k | r0q k | r0qr k =>
        fin_cases k <;> cases i <;> first
          | exact ite_eq_right (by rintro ⟨h, _⟩; exact absurd h (by decide))
          | exact ite_eq_right (by rintro ⟨_, h⟩; exact nomatch h)
          | exact ite_eq_left ⟨rfl, rfl⟩
      | _ => exact ite_eq_right (by rintro ⟨h, _⟩; exact nomatch h)
    all_goals rfl
  · fin_cases a <;> rfl
  · exact absurd rfl hb

/-- The test after the change of basis. -/
private def infT2 (hφ : PredBasicAgree R D H φ)
    (hN2 : φ.toAlgebraHom (av R 2) = N2) (hN3 : φ.toAlgebraHom (avR R 3) = N3) :
    Data (vAlg R) PInfIdx :=
  sinkShift (predInfT R D φ hv) infB (infShiftMu R L) (infT_B R H hv hφ hN2 hN3) rfl
    (fun p ↦ (infShiftMu_spec R hv L p).mem) (fun p ↦ (infShiftMu_spec R hv L p).left)
    (fun p ↦ (infShiftMu_spec R hv L p).right)

private lemma infT2_δ (hφ : PredBasicAgree R D H φ)
    (hN2 : φ.toAlgebraHom (av R 2) = N2) (hN3 : φ.toAlgebraHom (avR R 3) = N3) (p q : PInfIdx) :
    (infT2 R H hv L hφ hN2 hN3).δ p q = infF R D D0 D2 p.1.1 p.1.2 q.1.1 q.1.2 := by
  change (if q = infB then _ else _) = _
  by_cases hq : q = infB
  · rw [ite_eq_left hq, infT_colD R H hv L hφ hN2 hN3, hq]; rfl
  · rw [ite_eq_right hq, infT_eq R D H hv hφ hN2 hN3]
    refine infE_eq_infF R _ _ _ _ p.2 _ _ q.2 fun h4 ↦ hq ?_
    obtain ⟨⟨b, i⟩, hi⟩ := q
    change b = 4 at h4
    subst h4
    cases i <;> first | rfl | (change (_ : Fin 8) = 7 at hi; exact absurd hi (by simp [PredIdx.vert]))

end Shift

/-! ## Elimination of eleven pairs -/

section Elim

variable (R : Type) [CommRing R] (D : PredData R)

@[reducible] private def PInfS.deg : PInfS → ℤ
  | .qr1 | .h | .qr => -1
  | _ => 0

@[reducible] private def PInfS.base : PInfS → Fin 8
  | .q2 | .qy => 6
  | .qr1 | .qr => 7
  | .a2 | .b2 | .c3 => 4
  | .h => 5

/-- Entries of the reduced complex. -/
private def smallE (D0 D2 : (vAlg R).A) (j i : PInfS) : (vAlg R).A :=
  match j, i with
  | .q2, .qr1 => -p1V R (xQ R)
  | .a2, .qr1 => -(predAlp R * p1V R (yQ R))
  | .b2, .qr1 => -(p1V R (at_ R) * D.inf.q1.h₆ * p1V R (yQ R))
  | .c3, .qr1 => predBet R * p1V R (yQ R)
  | .b2, .h => p1V R (at_ R)
  | .b2, .qr => -(D2 * predAlp R * p1V R (yQ R))
  | .c3, .qr => -((D0 * predAlp R + predAlp R - predBet R) * p1V R (yQ R))
  | .qy, .qr => -p1V R (xQ R)
  | _, _ => 0

variable {D0 D2 : (vAlg R).A} (h0 : VClosed0 R 4 4 D0) (h2 : VClosed0 R 4 4 D2)

include h0 h2 in
private lemma smallE_spec (j i : PInfS) :
    VSpec R j.base i.base (i.deg - j.deg + 1) (smallE R D D0 D2 j i) ∧
      (vAlg R).d (smallE R D D0 D2 j i) = 0 := by
  have hx : VClosed0 R 6 7 (p1V R (xQ R)) := VClosed0.ofC0 (c0_xQ R)
  have hy : VClosed0 R 6 7 (p1V R (yQ R)) := VClosed0.ofC0 (c0_yQ R)
  have ht : VClosed0 R 4 5 (p1V R (at_ R)) := VClosed0.ofC0 (c0_t R)
  have hq : VClosed0 R 5 6 D.inf.q1.h₆ := ⟨D.inf.q1.h₆_spec, D.inf.q1.dh₆⟩
  have ha := predAlp_cl R
  have hb := predBet_cl R
  have key : ∀ {a b : Fin 8} {x : (vAlg R).A}, VClosed0 R a b x →
      VSpec R a b 0 x ∧ (vAlg R).d x = 0 := fun h ↦ ⟨h.spec, h.closed⟩
  cases j <;> cases i
  case q2.qr1 => exact key hx.neg
  case a2.qr1 => exact key (ha.mul hy).neg
  case b2.qr1 => exact key ((ht.mul hq).mul hy).neg
  case c3.qr1 => exact key (hb.mul hy)
  case b2.h => exact key ht
  case b2.qr => exact key ((h2.mul ha).mul hy).neg
  case c3.qr => exact key ((((h0.mul ha).add ha).sub hb).mul hy).neg
  case qy.qr => exact key hx.neg
  all_goals exact ⟨VSpec.zero, vd_zero R⟩

/-- The reduced complex on eight generators. -/
private def smallT : Data (vAlg R) PInfS where
  deg := PInfS.deg
  f j := eV R j.base
  f_mem j := eV_mem R _
  f_idem j := eV_idem R _
  f_d j := eV_d R _
  δ := smallE R D D0 D2
  δ_mem j i := (smallE_spec R D h0 h2 j i).1.mem
  δ_left j i := (smallE_spec R D h0 h2 j i).1.left
  δ_right j i := (smallE_spec R D h0 h2 j i).1.right
  mc j l := by
    rw [(smallE_spec R D h0 h2 j l).2, smul_zero, add_zero]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have : smallE R D D0 D2 j i = 0 ∨ smallE R D D0 D2 i l = 0 := by
      cases i
      case qr1 | h | qr => exact Or.inr (by cases l <;> rfl)
      all_goals exact Or.inl (by cases j <;> rfl)
    rcases this with h | h
    · rw [h, zero_mul]
    · rw [h, mul_zero]

variable {D}
variable (H : PredHData R D)
  {φ : (p1Alg R true).Hom (TwistEnd.dga (p1PredData R D))}
  (hv : P1PredDiagVertexMap R D φ) {N2 N3 : PMat R D} (L : PredInfSplit R N2 N3 D0 D2)

private lemma isAcyclic_infT2 (hφ : PredBasicAgree R D H φ)
    (hN2 : φ.toAlgebraHom (av R 2) = N2) (hN3 : φ.toAlgebraHom (avR R 3) = N3)
    (hS : IsAcyclic (smallT R D h0 h2)) :
    IsAcyclic (infT2 R H hv L hφ hN2 hN3) := by
  let T2 := infT2 R H hv L hφ hN2 hN3
  have hδ : ∀ p q, T2.δ p q = infF R D D0 D2 p.1.1 p.1.2 q.1.1 q.1.2 :=
    infT2_δ R H hv L hφ hN2 hN3
  have hT : IsAcyclic (reindex T2 pInfEquiv) := by
    refine isAcyclic_of_batchGauss (reindex T2 pInfEquiv) (smallT R D h0 h2) (fun _ ↦ 1)
      (fun j ↦ by cases j <;> rfl) (fun j ↦ by cases j <;> rfl) (fun c ↦ by cases c <;> rfl)
      (fun c ↦ by cases c <;> rfl) (fun c₁ c₂ ↦ ?_) (fun j i ↦ ?_) hS
    · refine (hδ _ _).trans ?_
      rw [Units.val_one, one_zsmul]
      cases c₁ <;> cases c₂ <;> rfl
    · have hδ' : ∀ x y, (reindex T2 pInfEquiv).δ x y =
          infF R D D0 D2 (pInfFun x).1.1 (pInfFun x).1.2 (pInfFun y).1.1 (pInfFun y).1.2 :=
        fun x y ↦ hδ _ _
      have hsum : ∑ c : PInfP, ((1 : ℤˣ) : ℤ) • ((reindex T2 pInfEquiv).δ (.inl j) (.inr (.inr c)) *
          (reindex T2 pInfEquiv).δ (.inr (.inl c)) (.inl i)) =
          infF R D D0 D2 j.idx.1 j.idx.2 1 .r1qy * infF R D D0 D2 0 (.r0q 1) i.idx.1 i.idx.2 +
          infF R D D0 D2 j.idx.1 j.idx.2 4 .q1 * infF R D D0 D2 3 .q0x i.idx.1 i.idx.2 := by
        rw [Finset.sum_eq_add PInfP.q1 PInfP.x (by decide) (fun c _ hc ↦ ?_) (by simp) (by simp)]
        · rw [Units.val_one, one_zsmul, one_zsmul, hδ', hδ', hδ', hδ']; rfl
        · rw [Units.val_one, one_zsmul, hδ', hδ']
          have : infF R D D0 D2 j.idx.1 j.idx.2 c.idxR.1 c.idxR.2 = 0 ∨
              infF R D D0 D2 c.idxL.1 c.idxL.2 i.idx.1 i.idx.2 = 0 := by
            cases c
            case q1 => exact absurd rfl hc.1
            case x => exact absurd rfl hc.2
            case q0 | qr => exact Or.inr (by cases i <;> first | rfl | exact neg_zero)
            all_goals exact Or.inl (by cases j <;> first | rfl | exact neg_zero)
          rcases this with h | h
          · exact (congrArg (· * _) h).trans (zero_mul _)
          · exact (congrArg (_ * ·) h).trans (mul_zero _)
      refine Eq.trans ?_ (congrArg₂ (· - ·) (hδ' (.inl j) (.inl i)) hsum).symm
      change smallE R D D0 D2 j i = infF R D D0 D2 j.idx.1 j.idx.2 i.idx.1 i.idx.2 - _
      have e1 : ∀ i : PInfS, infF R D D0 D2 0 (.r0q 1) i.idx.1 i.idx.2 =
          if i = .qr1 then p1V R (yQ R) else 0 := fun i ↦ by
        cases i <;> first | rfl | exact neg_zero | exact neg_neg _
      have e2 : ∀ i : PInfS, infF R D D0 D2 3 .q0x i.idx.1 i.idx.2 =
          if i = .qr then p1V R (yQ R) else 0 := fun i ↦ by cases i <;> rfl
      rw [e1, e2]
      have hal : p1V R (at_ R) * p1V R (aq0 R 2) = predAlp R := (p1V_mul R _ _).symm
      have hbe : p1V R (at_ R) * p1V R (aV R 3) = predBet R := (p1V_mul R _ _).symm
      cases i
      case qr1 =>
        rw [ite_eq_left rfl, ite_eq_right (by decide), mul_zero, add_zero]
        cases j
        case q2 =>
          change -p1V R (xQ R) = -p1V R (xQ R) - 0 * _
          rw [zero_mul, sub_zero]
        case a2 =>
          change -(predAlp R * p1V R (yQ R)) = 0 - p1V R (at_ R) * p1V R (aq0 R 2) * p1V R (yQ R)
          rw [hal, zero_sub]
        case b2 => exact (zero_sub _).symm
        case c3 =>
          change predBet R * p1V R (yQ R) = 0 - -(p1V R (at_ R) * p1V R (aV R 3)) * p1V R (yQ R)
          rw [hbe, neg_mul, zero_sub, neg_neg]
        all_goals
          refine Eq.symm ((congrArg₂ (· - ·) ?_ (zero_mul _)).trans (sub_zero _))
          first | rfl | exact neg_zero
      case qr =>
        rw [ite_eq_left rfl, ite_eq_right (by decide), mul_zero, zero_add]
        cases j
        case b2 => exact (zero_sub _).symm
        case c3 => exact (zero_sub _).symm
        all_goals
          refine Eq.symm ((congrArg₂ (· - ·) ?_ (zero_mul _)).trans (sub_zero _))
          first | rfl | exact neg_zero
      all_goals
        rw [ite_eq_right (by decide), ite_eq_right (by decide), mul_zero, mul_zero, add_zero, sub_zero]
        cases j <;> first | rfl | exact neg_zero.symm
  have h' := isAcyclic_reindex pInfEquiv.symm hT
  exact isAcyclic_of_congr (T₂ := T2) (fun i ↦ by simp [reindex]) (fun i ↦ by simp [reindex])
    (fun j i ↦ by simp [reindex]) h'

end Elim

/-! ## The three layers -/

section Layers

variable (R : Type) [CommRing R] (D : PredData R) {D0 D2 : (vAlg R).A}
  (h0 : VClosed0 R 4 4 D0) (h2 : VClosed0 R 4 4 D2)

private def PInfS.layer : PInfS → Fin 3
  | .b2 | .h => 0
  | .c3 | .qy | .qr => 1
  | .q2 | .qr1 | .a2 => 2

private lemma smallT_layer (j i : PInfS) (h : i.layer < j.layer) :
    (smallT R D h0 h2).δ j i = 0 := by
  cases j <;> cases i <;> first | rfl | exact absurd h (by decide)

private def lay0 : Fin 2 ≃ { i : PInfS // i.layer = 0 } where
  toFun k := match k with | 0 => ⟨.b2, rfl⟩ | 1 => ⟨.h, rfl⟩
  invFun p := match p.1 with | .b2 => 0 | _ => 1
  left_inv k := by fin_cases k <;> rfl
  right_inv p := by rcases p with ⟨i, hi⟩; cases i <;> first | rfl | exact absurd hi (by decide)

private def lay1 : Fin 3 ≃ { i : PInfS // i.layer = 1 } where
  toFun k := match k with | 0 => ⟨.c3, rfl⟩ | 1 => ⟨.qy, rfl⟩ | 2 => ⟨.qr, rfl⟩
  invFun p := match p.1 with | .c3 => 0 | .qy => 1 | _ => 2
  left_inv k := by fin_cases k <;> rfl
  right_inv p := by rcases p with ⟨i, hi⟩; cases i <;> first | rfl | exact absurd hi (by decide)

private def lay2 : Fin 3 ≃ { i : PInfS // i.layer = 2 } where
  toFun k := match k with | 0 => ⟨.q2, rfl⟩ | 1 => ⟨.a2, rfl⟩ | 2 => ⟨.qr1, rfl⟩
  invFun p := match p.1 with | .q2 => 0 | .a2 => 1 | _ => 2
  left_inv k := by fin_cases k <;> rfl
  right_inv p := by rcases p with ⟨i, hi⟩; cases i <;> first | rfl | exact absurd hi (by decide)

private lemma acyclic_of_reindex {ι ι' : Type} [Fintype ι] [Fintype ι']
    [DecidableEq ι] [DecidableEq ι'] {T : Data (vAlg R) ι}
    (e : ι' ≃ ι) (h : IsAcyclic (reindex T e)) : IsAcyclic T :=
  isAcyclic_of_congr (fun i ↦ by simp [reindex]) (fun i ↦ by simp [reindex])
    (fun j i ↦ by simp [reindex]) (isAcyclic_reindex e.symm h)

private lemma smul_one_neg (x : (vAlg R).A) : ((1 * -1 : ℤˣ) : ℤ) • x = -x := by
  rw [one_mul, Units.val_neg, Units.val_one, neg_one_zsmul]

private lemma isAcyclic_smallT
    (hT0 : IsAcyclic (push (p1LocVHom R true)
      (@DrinfeldTest.toTwistCol R _ 8 (p1DiagQuiver true) (p1QD R true) (p1TestsU R true 0))))
    (hT3 : IsAcyclic (tInf3 (p1LocVHom R true) D0 h0.spec.mem h0.spec.left h0.closed))
    (hQ : IsAcyclic (push (p1LocVHom R true) (q0InfT R true))) :
    IsAcyclic (smallT R D h0 h2) := by
  refine isAcyclic_of_layers (smallT R D h0 h2) PInfS.layer (smallT_layer R D h0 h2) fun c ↦ ?_
  have hs : ∀ x : (vAlg R).A, x = 0 → ∀ e : ℤˣ, (e : ℤ) • x = 0 := fun x hx e ↦ by
    rw [hx, smul_zero]
  have p0 : (p1LocVHom R true).toAlgebraHom (0 : pathAlgebra R (P1V true)) = 0 := p1V_zero R
  fin_cases c
  · refine acyclic_of_reindex R lay0 (isAcyclic_of_congr (fun i ↦ ?_) (fun i ↦ ?_)
      (fun j i ↦ ?_) hT0)
    · fin_cases i <;> rfl
    · fin_cases i <;> rfl
    · fin_cases j <;> fin_cases i <;> first | rfl | exact p0
  · let ε : Fin 3 → ℤˣ := ![1, 1, -1]
    refine acyclic_of_reindex R lay1 (isAcyclic_of_congr (T₁ := changeSign _ ε) (fun i ↦ ?_)
      (fun i ↦ ?_) (fun j i ↦ ?_) (isAcyclic_changeSign ε hT3))
    · fin_cases i <;> rfl
    · fin_cases i <;> rfl
    · fin_cases j <;> fin_cases i
      case «0».«2» =>
        refine (smul_one_neg R _).trans (congrArg Neg.neg ?_)
        change D0 * p1V R (at_ R * aq0 R 2 * yQ R) + p1V R (at_ R * aq0 R 2 * yQ R) -
          p1V R (at_ R * aV R 3 * yQ R) = (D0 * predAlp R + predAlp R - predBet R) * p1V R (yQ R)
        rw [p1V_mul R (at_ R * aq0 R 2), p1V_mul R (at_ R * aV R 3), sub_mul, add_mul, mul_assoc]
      case «1».«2» => exact smul_one_neg R _
      all_goals exact hs _ rfl _
  · let ε : Fin 3 → ℤˣ := ![1, 1, -1]
    refine acyclic_of_reindex R lay2 (isAcyclic_of_congr (T₁ := changeSign _ ε) (fun i ↦ ?_)
      (fun i ↦ ?_) (fun j i ↦ ?_) (isAcyclic_changeSign ε hQ))
    · fin_cases i <;> rfl
    · fin_cases i <;> rfl
    · fin_cases j <;> fin_cases i
      case «0».«2» => exact smul_one_neg R _
      case «1».«2» =>
        refine (smul_one_neg R _).trans (congrArg Neg.neg ?_)
        exact p1V_mul R (at_ R * aq0 R 2) (yQ R)
      all_goals exact hs _ p0 _

end Layers

/-! ## Transport from `p1LocU` to `p1LocV` -/

section Transport

theorem isAcyclic_push_hom {R : Type} [CommRing R] {A B : DifferentialGradedAlgebra.{0, 0} R}
    (g : A.Hom B) {ι : Type} [Fintype ι] [DecidableEq ι] (T : Data A ι) (w : ι → ℕ)
    (hw : ∀ j i, T.δ j i ≠ 0 → w j < w i) (hT : IsAcyclic T) : IsAcyclic (push g T) :=
  isAcyclic_of_congr (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (Crossing.isAcyclic_push (Crossing.NUHom.ofHom g) T w hw hT)

end Transport


/-! ## Conclusion -/

section Main

variable (R : Type) [CommRing R]

private theorem testV_acyclic (k : Fin 10) :
    IsAcyclic (push (p1LocVHom R true)
      (@DrinfeldTest.toTwistCol R _ 8 (p1DiagQuiver true) (p1QD R true) (p1TestsU R true k))) :=
  @isAcyclic_of_drinTest R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2)
    (p1TestsV R true) (.inl k)

theorem p1LocUVHom_comp (x : pathAlgebra R (P1V true)) :
    (p1LocUVHom R true).toAlgebraHom ((p1LocUHom R true).toAlgebraHom x) = p1V R x :=
  @DrinSolution.incl R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10)
    (p1TestsU R true) (p1LocV R true) (p1LocVHom R true) _ x

private lemma push_UV {ι : Type} [Fintype ι] [DecidableEq ι] (T : Data (p1Alg R true) ι)
    (w : ι → ℕ) (hw : ∀ j i, (push (p1LocUHom R true) T).δ j i ≠ 0 → w j < w i)
    (hT : IsAcyclic (push (p1LocUHom R true) T)) : IsAcyclic (push (p1LocVHom R true) T) :=
  isAcyclic_of_congr (T₁ := push (p1LocUVHom R true) (push (p1LocUHom R true) T)) (fun _ ↦ rfl)
    (fun _ ↦ p1LocUVHom_comp R _) (fun _ _ ↦ p1LocUVHom_comp R _)
    (isAcyclic_push_hom (p1LocUVHom R true) _ w hw hT)

theorem q0InfT_acyclicV : IsAcyclic (push (p1LocVHom R true) (q0InfT R true)) := by
  refine push_UV R _ (![0, 0, 1]) (fun j i h ↦ ?_) (q0InfT_acyclic R true)
  fin_cases j <;> fin_cases i <;> first
    | exact absurd (map_zero (p1LocUHom R true).toAlgebraHom) h
    | decide

theorem isAcyclic_kInfV : IsAcyclic (push (p1LocVHom R true) (kInf R true)) := by
  refine push_UV R _ (![0, 1, 2, 2]) (fun j i h ↦ ?_) (isAcyclic_kInf R true)
  fin_cases j <;> fin_cases i <;> first
    | exact absurd (map_zero (p1LocUHom R true).toAlgebraHom) h
    | decide

/-- The complex with entry `(1 + D) t q₀ - t V` is acyclic over `p1LocV`. -/
theorem tInf3_acyclicV (U : PredNuInfData R) :
    IsAcyclic (tInf3 (p1LocVHom R true) U.dInf U.dInf_spec.mem U.dInf_spec.left U.d_dInf) := by
  have hb : (0 : (vAlg R).A) ∈ (vAlg R).grading 0 := Submodule.zero_mem _
  refine tInf3_acyclic (p1LocVHom R true) (testV_acyclic R 0) (isAcyclic_kInfV R) U.dInf 0
    U.dInf_spec.mem U.dInf_spec.left U.d_dInf hb (mul_zero _) (vd_zero R)
    (uInfMod_acyclic (p1LocVHom R true) (testV_acyclic R 9) U.dInf 0 (-U.lam3) U.lam2
      U.dInf_spec.mem U.d_dInf hb (vd_zero R) U.lam3_spec.neg.mem U.lam2_spec.mem
      U.lam3_spec.neg.left U.lam2_spec.left ?_ ?_)
  · rw [mul_zero, add_zero]
    refine (vd_neg R _).trans ((congrArg Neg.neg U.d_lam3).trans ?_)
    exact neg_sub _ _
  · rw [mul_zero, add_zero, mul_neg]
    refine (congrArg (_ - ·) U.d_lam2).trans ?_
    abel

variable {R} {D : PredData R} (H : PredHData R D)
  {φ : (p1Alg R true).Hom (TwistEnd.dga (p1PredData R D))}
  (hv : P1PredDiagVertexMap R D φ)

/-- Test 9 (`uInf`) is acyclic at the predecessor diagram. -/
theorem predTestUInf_acyclic (N : PredNuRel3Data R D H) {U : PredNuInfData R}
    (V : PredNuDblData R U) (G : PredGammaData R D H N U)
    (hφ : PredBasicAgree R D H φ)
    (hN2 : φ.toAlgebraHom (av R 2) = N.nu 2) (hN3 : φ.toAlgebraHom (avR R 3) = N.nuR 3) :
    IsAcyclic (p1PredInduceSub R D φ hv (p1TestUInf R true)) := by
  obtain ⟨l3, l2, h3, h2, d3, d2⟩ := exists_predNuTildeInf R D H N V G
  let L : PredInfSplit R (N.nu 2) (N.nuR 3) U.dInf V.D2 := ⟨l3, l2, h3, h2, d3, d2⟩
  have hD0 : VClosed0 R 4 4 U.dInf := ⟨U.dInf_spec, U.d_dInf⟩
  have hD2 : VClosed0 R 4 4 V.D2 := ⟨V.D2_spec, V.d_D2⟩
  exact isAcyclic_of_sinkShift' _ _ _ _ _ _ _ _
    (isAcyclic_infT2 R hD0 hD2 H hv L hφ hN2 hN3
      (isAcyclic_smallT R D hD0 hD2 (testV_acyclic R 0) (tInf3_acyclicV R U) (q0InfT_acyclicV R)))

end Main

end IntegralARC.ProjectiveLine
