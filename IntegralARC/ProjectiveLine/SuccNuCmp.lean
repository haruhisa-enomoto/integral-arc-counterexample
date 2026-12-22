/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.SuccRel3
public import IntegralARC.ProjectiveLine.SuccNuMap
public import IntegralARC.ProjectiveLine.SuccNuJ

/-! # Acyclic comparison complex for `ν' ∘ j = X ∘ ν` (Lemma 3.8 / eq. (3.11))

Builds the 13-generator twisted complex `rm1EData R withPin` extending `rm1Data` (`P(-1) ⊕ R(-1)`)
by `E(1)` (`e0 : Fin 2`, `e1 : Fin 3`) along `c(-1) : R(-1) → E(1)`, induces the 43-vertex 12-slot
complex `nuCmpTotal R withPin` over `p1Alg R withPin`, and proves:

1. `nuCmpTotal_isAcyclic`: `push (p1LocUHom R withPin) (nuCmpTotal R withPin)` is acyclic, via a
   3-layer filtration into `4 × rm1C0` (shifted and signed), `pairMatch (Fin 2)`, and
   `3 × p1TestTri1_0`.
2. `exists_rm1_solution_of_cocycle`: any degree-`0` cocycle `z` in `nuCmpTotal` over
   `p1LocU R withPin` vanishing on the `E(1)` entries and having `z(8, r0y) = abR 3 * w`,
   `z(8, r0r) = ab 2 * w` (for a closed degree-`0` element `w` with `e_4 * w = w`) is the
   differential of a degree-`-1` cochain `y` whose `E(1)` entries vanish identically (using
   `isAcyclic_kInf` and `kronO2E2InfInv`).
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift IntegralARC.Kernel IntegralARC.Kernel.TwistCol
open scoped BigOperators

section Rm1EData

/-- The 13 generators of `P(-1) ⊕ (R(-1) → E(1))`. -/
inductive Rm1EIdx : Type
  | p0x | p0y | p0r | p1
  | r0x | r0y | r0r | r1
  | e0 (k : Fin 2)
  | e1 (k : Fin 3)
  deriving DecidableEq

namespace Rm1EIdx

def all : List Rm1EIdx :=
  [.p0x, .p0y, .p0r, .p1, .r0x, .r0y, .r0r, .r1, .e0 0, .e0 1, .e1 0, .e1 1, .e1 2]

theorem nodup_all : all.Nodup := by decide

theorem mem_all (i : Rm1EIdx) : i ∈ all := by
  cases i with
  | e0 k => fin_cases k <;> decide
  | e1 k => fin_cases k <;> decide
  | _ => decide

instance : Fintype Rm1EIdx := Fintype.ofList all mem_all

@[reducible] def vert : Rm1EIdx → Fin 8
  | .p0x | .p0y | .p0r => 0
  | .p1 => 1
  | .r0x | .r0y | .r0r | .e0 _ => 2
  | .r1 | .e1 _ => 3

@[reducible] def base : Rm1EIdx → Fin 8
  | .p0x | .p0y | .p1 => 0
  | .p0r => 1
  | .r0x | .r0y | .r1 => 2
  | .r0r => 3
  | .e0 _ | .e1 _ => 4

@[reducible] def deg : Rm1EIdx → ℤ
  | .p0r | .r0r | .e0 _ | .e1 _ => -1
  | _ => 0

@[reducible] def isE : Rm1EIdx → Bool
  | .e0 _ | .e1 _ => true
  | _ => false

end Rm1EIdx

variable (R : Type) [CommRing R] {withPin : Bool}

private lemma sum_rm1EIdx {M : Type*} [AddCommMonoid M] (f : Rm1EIdx → M) :
    ∑ i : Rm1EIdx, f i =
      f .p0x + f .p0y + f .p0r + f .p1 +
      f .r0x + f .r0y + f .r0r + f .r1 +
      f (.e0 0) + f (.e0 1) + f (.e1 0) + f (.e1 1) + f (.e1 2) := by
  change Rm1EIdx.all.toFinset.sum f = _
  rw [List.sum_toFinset _ Rm1EIdx.nodup_all]
  simp only [Rm1EIdx.all, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    add_assoc]

/-- Internal twisted-complex differential of `P(-1) ⊕ (R(-1) → E(1))`. -/
def rm1EDelta (withPin : Bool) (j i : Rm1EIdx) : pathAlgebra R (P1V withPin) :=
  match j, i with
  | .p0x, .p0r => yP R
  | .p0y, .p0r => -xP R
  | .r0x, .r0r => yR R
  | .r0y, .r0r => -xR R
  | .r0x, .e0 k => xR R * ac R k.castSucc.castSucc
  | .r1, .e1 k => xR R * ac R k.castSucc
  | _, _ => 0

lemma rm1EDelta_eq_zero_of_vert_ne {j i : Rm1EIdx} (h : j.vert ≠ i.vert) :
    rm1EDelta R withPin j i = 0 := by
  unfold rm1EDelta; split <;> first | rfl | exact absurd rfl h

lemma rm1EDelta_spec (j i : Rm1EIdx) :
    HasSpec R (P1V.of withPin j.base) (P1V.of withPin i.base) (i.deg - j.deg + 1)
      (rm1EDelta R withPin j i) := by
  cases j <;> cases i <;> first
    | exact HasSpec.zero R
    | exact (c0_yP R).spec
    | exact (c0_xP R).spec.neg
    | exact (c0_yR R).spec
    | exact (c0_xR R).spec.neg
    | exact ((c0_xR R).mul (c0_ac R _)).spec

lemma rm1EDelta_closed (j i : Rm1EIdx) : dP1 (withPin := withPin) R (rm1EDelta R withPin j i) = 0 := by
  cases j <;> cases i <;> first
    | exact map_zero _
    | exact (c0_yP R).closed
    | exact (c0_xP R).neg.closed
    | exact (c0_yR R).closed
    | exact (c0_xR R).neg.closed
    | exact ((c0_xR R).mul (c0_ac R _)).closed

lemma rm1EDelta_mul_zero (j i l : Rm1EIdx) :
    rm1EDelta R withPin j i * rm1EDelta R withPin i l = 0 := by
  cases j <;> cases i <;> cases l <;>
    simp only [rm1EDelta, mul_zero, zero_mul]

/-- The 13-generator `TwistCol.Data` for `P(-1) ⊕ (R(-1) → E(1))`. -/
def rm1EData (withPin : Bool) : Data (p1Alg R withPin) Rm1EIdx where
  deg i := i.deg
  f i := eP1 R i.base
  f_mem i := eP1_mem R i.base
  f_idem i := eP1_idem R i.base
  f_d i := eP1_d R i.base
  δ j i := rm1EDelta R withPin j i
  δ_mem j i := (rm1EDelta_spec R j i).deg
  δ_left j i := (rm1EDelta_spec R j i).left
  δ_right j i := (rm1EDelta_spec R j i).right
  mc j l := by
    change ∑ i, rm1EDelta R withPin j i * rm1EDelta R withPin i l +
      ((j.deg).negOnePow : ℤ) • dP1 R (rm1EDelta R withPin j l) = 0
    simp only [rm1EDelta_mul_zero, Finset.sum_const_zero, rm1EDelta_closed, smul_zero, add_zero]

abbrev EMat (R : Type) [CommRing R] (withPin : Bool) := TwistEnd.Mat (rm1EData R withPin)

abbrev eSingle (a b : Rm1EIdx) (x : pathAlgebra R (P1V withPin)) : EMat R withPin :=
  TwistEnd.single (rm1EData R withPin) a b x

abbrev eVal (M : EMat R withPin) (j i : Rm1EIdx) : pathAlgebra R (P1V withPin) :=
  TwistEnd.val (rm1EData R withPin) M j i

abbrev eD (M : EMat R withPin) : EMat R withPin :=
  TwistEnd.dLin (rm1EData R withPin) M

private lemma eSingle_mem_spec {a b : Rm1EIdx} {m : ℤ} {x : pathAlgebra R (P1V withPin)}
    (hx : HasSpec R (P1V.of withPin a.base) (P1V.of withPin b.base) (m + b.deg - a.deg) x) :
    eSingle R a b x ∈ TwistEnd.gr (rm1EData R withPin) m := by
  have hm := TwistEnd.single_mem (rm1EData R withPin) a b hx.deg
  have hd : m + b.deg - a.deg - b.deg + a.deg = m := by ring
  exact hd ▸ hm

/-- Build an `EMat` directly from an entry function `val` with `HasSpec` bounds. -/
def mkEMat (m : ℤ) (v : Rm1EIdx → Rm1EIdx → pathAlgebra R (P1V withPin))
    (hspec : ∀ j i, HasSpec R (P1V.of withPin j.base) (P1V.of withPin i.base) (m + i.deg - j.deg) (v j i)) :
    EMat R withPin where
  mat := v
  cut j i := ⟨(hspec j i).left, (hspec j i).right⟩

lemma mkEMat_mem (m : ℤ) (v : Rm1EIdx → Rm1EIdx → pathAlgebra R (P1V withPin))
    (hspec : ∀ j i, HasSpec R (P1V.of withPin j.base) (P1V.of withPin i.base) (m + i.deg - j.deg) (v j i)) :
    mkEMat R m v hspec ∈ TwistEnd.gr (rm1EData R withPin) m :=
  fun j i ↦ (hspec j i).deg

lemma eVal_mkEMat (m : ℤ) (v : Rm1EIdx → Rm1EIdx → pathAlgebra R (P1V withPin))
    (hspec : ∀ j i, HasSpec R (P1V.of withPin j.base) (P1V.of withPin i.base) (m + i.deg - j.deg) (v j i))
    (j i : Rm1EIdx) : eVal R (mkEMat R m v hspec) j i = v j i := rfl

private lemma eVal_ext {M N : EMat R withPin} (h : ∀ j i, eVal R M j i = eVal R N j i) :
    M = N := TwistEnd.ext _ h

lemma eVal_zero (j i : Rm1EIdx) : eVal (withPin := withPin) R 0 j i = 0 := rfl

lemma eVal_neg (M : EMat R withPin) (j i : Rm1EIdx) :
    TwistEnd.val (rm1EData R withPin) (-M) j i = -eVal R M j i := rfl

def rm1EXPVal : Rm1EIdx → Rm1EIdx → pathAlgebra R (P1V withPin)
  | .p0x, .p1 => eP1 R 0
  | _, _ => 0

def rm1EYPVal : Rm1EIdx → Rm1EIdx → pathAlgebra R (P1V withPin)
  | .p0y, .p1 => eP1 R 0
  | _, _ => 0

def rm1EXRVal : Rm1EIdx → Rm1EIdx → pathAlgebra R (P1V withPin)
  | .r0x, .r1 => eP1 R 2
  | .e0 0, .e1 0 => eP1 R 4
  | .e0 1, .e1 1 => eP1 R 4
  | .r0r, .e1 2 => ac R 3
  | .r0x, .e1 2 => acR R 3
  | .r0y, .e1 2 => acR R 4
  | _, _ => 0

def rm1EYRVal : Rm1EIdx → Rm1EIdx → pathAlgebra R (P1V withPin)
  | .r0y, .r1 => eP1 R 2
  | .e0 0, .e1 1 => eP1 R 4
  | .e0 1, .e1 2 => eP1 R 4
  | .r0r, .e1 k => -ac R k.castSucc
  | .r0x, .e1 0 => acR R 0
  | .r0x, .e1 1 => -acR R 1
  | .r0x, .e1 2 => -acR R 2
  | _, _ => 0

def rm1EH1Val : Rm1EIdx → Rm1EIdx → pathAlgebra R (P1V withPin)
  | .p1, .r0x => xP R * ah1 R
  | .p1, .r0y => yP R * ah1 R
  | .p1, .r0r => -ah0 R
  | .p1, .e0 k => xP R * ar1 R k.castSucc
  | _, _ => 0

def rm1EH0Val : Rm1EIdx → Rm1EIdx → pathAlgebra R (P1V withPin)
  | .p0r, .r1 => -ah1 R
  | .p0r, .e1 k => -ar1 R k
  | .p0x, .e1 0 => pA R (.rel1S 0) rfl
  | .p0x, .e1 1 => -pA R (.rel1S 1) rfl
  | .p0x, .e1 2 => -pA R (.rel1S 2) rfl
  | .p0y, .e1 2 => -pA R (.rel1S 3) rfl
  | _, _ => 0

lemma rm1EXP_spec (j i : Rm1EIdx) :
    HasSpec R (P1V.of withPin j.base) (P1V.of withPin i.base) (0 + i.deg - j.deg) (rm1EXPVal R j i) := by
  unfold rm1EXPVal; split <;> first | exact HasSpec.zero R | exact hs_eP1 R 0

lemma rm1EYP_spec (j i : Rm1EIdx) :
    HasSpec R (P1V.of withPin j.base) (P1V.of withPin i.base) (0 + i.deg - j.deg) (rm1EYPVal R j i) := by
  unfold rm1EYPVal; split <;> first | exact HasSpec.zero R | exact hs_eP1 R 0

lemma rm1EXR_spec (j i : Rm1EIdx) :
    HasSpec R (P1V.of withPin j.base) (P1V.of withPin i.base) (0 + i.deg - j.deg) (rm1EXRVal R j i) := by
  unfold rm1EXRVal; split <;> first
    | exact HasSpec.zero R | exact hs_eP1 R 2 | exact hs_eP1 R 4
    | exact (c0_ac R 3).spec | exact HasSpec.ofLabel R (.cR 3) rfl | exact HasSpec.ofLabel R (.cR 4) rfl

lemma rm1EYR_spec (j i : Rm1EIdx) :
    HasSpec R (P1V.of withPin j.base) (P1V.of withPin i.base) (0 + i.deg - j.deg) (rm1EYRVal R j i) := by
  unfold rm1EYRVal; split <;> first
    | exact HasSpec.zero R | exact hs_eP1 R 2 | exact hs_eP1 R 4
    | exact (c0_ac R _).spec.neg | exact HasSpec.ofLabel R (.cR 0) rfl
    | exact (HasSpec.ofLabel R (.cR 1) rfl).neg | exact (HasSpec.ofLabel R (.cR 2) rfl).neg

lemma rm1EH1_spec (j i : Rm1EIdx) :
    HasSpec R (P1V.of withPin j.base) (P1V.of withPin i.base) (0 + i.deg - j.deg) (rm1EH1Val R j i) := by
  unfold rm1EH1Val; split <;> first
    | exact HasSpec.zero R | exact ((c0_xP R).mul (c0_h1 R)).spec
    | exact ((c0_yP R).mul (c0_h1 R)).spec | exact (HasSpec.ofLabel R .h0 rfl).neg
    | exact (c0_xP R).spec.mul (HasSpec.ofLabel R (.rel1 _) rfl)

lemma rm1EH0_spec (j i : Rm1EIdx) :
    HasSpec R (P1V.of withPin j.base) (P1V.of withPin i.base) (-1 + i.deg - j.deg) (rm1EH0Val R j i) := by
  unfold rm1EH0Val; split <;> first
    | exact HasSpec.zero R | exact (c0_h1 R).spec.neg
    | exact (HasSpec.ofLabel R (.rel1 _) rfl).neg
    | exact HasSpec.ofLabel R (.rel1S 0) rfl
    | exact (HasSpec.ofLabel R (.rel1S 1) rfl).neg
    | exact (HasSpec.ofLabel R (.rel1S 2) rfl).neg
    | exact (HasSpec.ofLabel R (.rel1S 3) rfl).neg

def rm1EXP : EMat R withPin := mkEMat R 0 (rm1EXPVal R) (rm1EXP_spec R)
def rm1EYP : EMat R withPin := mkEMat R 0 (rm1EYPVal R) (rm1EYP_spec R)
def rm1EXR : EMat R withPin := mkEMat R 0 (rm1EXRVal R) (rm1EXR_spec R)
def rm1EYR : EMat R withPin := mkEMat R 0 (rm1EYRVal R) (rm1EYR_spec R)
def rm1EH1 : EMat R withPin := mkEMat R 0 (rm1EH1Val R) (rm1EH1_spec R)
def rm1EH0 : EMat R withPin := mkEMat R (-1) (rm1EH0Val R) (rm1EH0_spec R)

lemma rm1EXP_mem : rm1EXP (withPin := withPin) R ∈ TwistEnd.gr (rm1EData R withPin) 0 := mkEMat_mem R _ _ _
lemma rm1EYP_mem : rm1EYP (withPin := withPin) R ∈ TwistEnd.gr (rm1EData R withPin) 0 := mkEMat_mem R _ _ _
lemma rm1EXR_mem : rm1EXR (withPin := withPin) R ∈ TwistEnd.gr (rm1EData R withPin) 0 := mkEMat_mem R _ _ _
lemma rm1EYR_mem : rm1EYR (withPin := withPin) R ∈ TwistEnd.gr (rm1EData R withPin) 0 := mkEMat_mem R _ _ _
lemma rm1EH1_mem : rm1EH1 (withPin := withPin) R ∈ TwistEnd.gr (rm1EData R withPin) 0 := mkEMat_mem R _ _ _
lemma rm1EH0_mem : rm1EH0 (withPin := withPin) R ∈ TwistEnd.gr (rm1EData R withPin) (-1) := mkEMat_mem R _ _ _

private lemma eVal_d_eq {m : ℤ} {M : EMat R withPin} (hM : M ∈ TwistEnd.gr (rm1EData R withPin) m)
    (j l : Rm1EIdx) :
    eVal R (eD R M) j l =
      (∑ i : Rm1EIdx, rm1EDelta R withPin j i * eVal R M i l) +
      ((j.deg).negOnePow : ℤ) • dP1 R (eVal R M j l) -
      (m.negOnePow : ℤ) • ∑ i : Rm1EIdx, eVal R M j i * rm1EDelta R withPin i l :=
  TwistEnd.val_dLin_homog (rm1EData R withPin) hM j l

private lemma dP1_xP_ar1' (k : Fin 3) :
    dP1 (withPin := withPin) R (xP R * ar1 R k) = xP R * ah1 R * xR R * ac R k.castSucc := by
  fin_cases k <;> rw [dP1_mul_deg0 R (c0_xP R).spec (c0_xP R).closed, dP1_pA] <;>
    simp only [p1LabelBoundary, mul_assoc] <;> rfl

private lemma eP1_mul_xR_ac (k : Fin 4) : eP1 (withPin := withPin) R 2 * (xR R * ac R k) = xR R * ac R k :=
  eP1_mul_left R ((c0_xR R).mul (c0_ac R k)).spec 2

private lemma xR_ac_mul_eP1 (k : Fin 4) : (xR (withPin := withPin) R * ac R k) * eP1 R 4 = xR R * ac R k :=
  mul_eP1_right R ((c0_xR R).mul (c0_ac R k)).spec 4

private lemma eD_eq_zero_of_vert {m : ℤ} {M : EMat R withPin}
    (hM : M ∈ TwistEnd.gr (rm1EData R withPin) m) {p q : Fin 8}
    (hcut : ∀ j i, (j.vert ≠ p ∨ i.vert ≠ q) → eVal R M j i = 0)
    {j l : Rm1EIdx} (h : j.vert ≠ p ∨ l.vert ≠ q) :
    eVal R (eD R M) j l = 0 := by
  rw [eVal_d_eq R hM]
  have hs1 : ∑ i : Rm1EIdx, rm1EDelta R withPin j i * eVal R M i l = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rcases h with hj | hl
      · by_cases hji : j.vert = i.vert
        · rw [hcut i l (Or.inl (hji ▸ hj)), mul_zero]
        · rw [rm1EDelta_eq_zero_of_vert_ne R hji, zero_mul]
      · rw [hcut i l (Or.inr hl), mul_zero]
  have hs2 : ∑ i : Rm1EIdx, eVal R M j i * rm1EDelta R withPin i l = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rcases h with hj | hl
      · rw [hcut j i (Or.inl hj), zero_mul]
      · by_cases hil : i.vert = l.vert
        · rw [hcut j i (Or.inr (hil.symm ▸ hl)), zero_mul]
        · rw [rm1EDelta_eq_zero_of_vert_ne R hil, mul_zero]
  rw [hs1, hs2, hcut j l h, map_zero, smul_zero, smul_zero, add_zero, sub_zero]

private lemma eVal_rm1EXP_cut (x y : Rm1EIdx) (h : x.vert ≠ 0 ∨ y.vert ≠ 1) :
    eVal R (rm1EXP (withPin := withPin) R) x y = 0 := by
  change rm1EXPVal R x y = 0; unfold rm1EXPVal; split <;> first | rfl | (rcases h with h | h <;> exact absurd rfl h)

private lemma eVal_rm1EYP_cut (x y : Rm1EIdx) (h : x.vert ≠ 0 ∨ y.vert ≠ 1) :
    eVal R (rm1EYP (withPin := withPin) R) x y = 0 := by
  change rm1EYPVal R x y = 0; unfold rm1EYPVal; split <;> first | rfl | (rcases h with h | h <;> exact absurd rfl h)

private lemma eVal_rm1EXR_cut (x y : Rm1EIdx) (h : x.vert ≠ 2 ∨ y.vert ≠ 3) :
    eVal R (rm1EXR (withPin := withPin) R) x y = 0 := by
  change rm1EXRVal R x y = 0; unfold rm1EXRVal; split <;> first | rfl | (rcases h with h | h <;> exact absurd rfl h)

private lemma eVal_rm1EYR_cut (x y : Rm1EIdx) (h : x.vert ≠ 2 ∨ y.vert ≠ 3) :
    eVal R (rm1EYR (withPin := withPin) R) x y = 0 := by
  change rm1EYRVal R x y = 0; unfold rm1EYRVal; split <;> first | rfl | (rcases h with h | h <;> exact absurd rfl h)

private lemma eVal_rm1EH1_cut (x y : Rm1EIdx) (h : x.vert ≠ 1 ∨ y.vert ≠ 2) :
    eVal R (rm1EH1 (withPin := withPin) R) x y = 0 := by
  change rm1EH1Val R x y = 0; unfold rm1EH1Val; split <;> first | rfl | (rcases h with h | h <;> exact absurd rfl h)

private lemma eVal_rm1EH0_cut (x y : Rm1EIdx) (h : x.vert ≠ 0 ∨ y.vert ≠ 3) :
    eVal R (rm1EH0 (withPin := withPin) R) x y = 0 := by
  change rm1EH0Val R x y = 0; unfold rm1EH0Val; split <;> first | rfl | (rcases h with h | h <;> exact absurd rfl h)

private lemma eD_rm1EXP : eD R (rm1EXP (withPin := withPin) R) = 0 := by
  refine eVal_ext R fun j l ↦ ?_
  by_cases h : j.vert ≠ 0 ∨ l.vert ≠ 1
  · exact eD_eq_zero_of_vert R (rm1EXP_mem R) (eVal_rm1EXP_cut R) h
  · push_neg at h; rw [eVal_d_eq R (rm1EXP_mem R), sum_rm1EIdx, sum_rm1EIdx]
    cases j <;> (try exact absurd h.1 (by dsimp [Rm1EIdx.vert]; decide)) <;> cases l <;> (try exact absurd h.2 (by dsimp [Rm1EIdx.vert]; decide)) <;>
      simp [rm1EXP, eVal_mkEMat, eVal_zero, rm1EXPVal, rm1EDelta, eP1_d]

private lemma eD_rm1EYP : eD R (rm1EYP (withPin := withPin) R) = 0 := by
  refine eVal_ext R fun j l ↦ ?_
  by_cases h : j.vert ≠ 0 ∨ l.vert ≠ 1
  · exact eD_eq_zero_of_vert R (rm1EYP_mem R) (eVal_rm1EYP_cut R) h
  · push_neg at h; rw [eVal_d_eq R (rm1EYP_mem R), sum_rm1EIdx, sum_rm1EIdx]
    cases j <;> (try exact absurd h.1 (by dsimp [Rm1EIdx.vert]; decide)) <;> cases l <;> (try exact absurd h.2 (by dsimp [Rm1EIdx.vert]; decide)) <;>
      simp [rm1EYP, eVal_mkEMat, eVal_zero, rm1EYPVal, rm1EDelta, eP1_d]

private lemma eD_rm1EXR : eD R (rm1EXR (withPin := withPin) R) = 0 := by
  refine eVal_ext R fun j l ↦ ?_
  by_cases h : j.vert ≠ 2 ∨ l.vert ≠ 3
  · exact eD_eq_zero_of_vert R (rm1EXR_mem R) (eVal_rm1EXR_cut R) h
  · push_neg at h; rw [eVal_d_eq R (rm1EXR_mem R), sum_rm1EIdx, sum_rm1EIdx]
    cases j with
    | r0x | r0y | r0r =>
      cases l with
      | r1 => simp [rm1EXR, eVal_mkEMat, eVal_zero, rm1EXRVal, rm1EDelta, eP1_d]
      | e1 k =>
        fin_cases k <;>
          (simp only [rm1EXR, eVal_mkEMat, eVal_zero, rm1EXRVal, rm1EDelta, Rm1EIdx.deg, Fin.isValue, Fin.reduceCastSucc,
             Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, zero_mul, mul_zero, add_zero, zero_add, sub_zero,
             map_zero, eP1_d, (c0_ac R _).closed, dP1_pA, p1LabelBoundary, eP1_mul_xR_ac, xR_ac_mul_eP1,
             Int.negOnePow_zero, Int.negOnePow_neg, Int.negOnePow_one, Units.val_one, Units.val_neg,
             one_smul, neg_one_zsmul, neg_zero, smul_zero, neg_mul, mul_neg, sub_self, sub_eq_add_neg];
           try abel)
      | _ => exact absurd h.2 (by dsimp [Rm1EIdx.vert]; decide)
    | e0 k₀ =>
      fin_cases k₀ <;> cases l with
      | e1 k => fin_cases k <;> simp [rm1EXR, eVal_mkEMat, eVal_zero, rm1EXRVal, rm1EDelta, eP1_d]
      | r1 => simp [rm1EXR, eVal_mkEMat, eVal_zero, rm1EXRVal, rm1EDelta, eP1_d]
      | _ => exact absurd h.2 (by dsimp [Rm1EIdx.vert]; decide)
    | _ => exact absurd h.1 (by dsimp [Rm1EIdx.vert]; decide)

private lemma eD_rm1EYR : eD R (rm1EYR (withPin := withPin) R) = 0 := by
  refine eVal_ext R fun j l ↦ ?_
  by_cases h : j.vert ≠ 2 ∨ l.vert ≠ 3
  · exact eD_eq_zero_of_vert R (rm1EYR_mem R) (eVal_rm1EYR_cut R) h
  · push_neg at h; rw [eVal_d_eq R (rm1EYR_mem R), sum_rm1EIdx, sum_rm1EIdx]
    cases j with
    | r0x | r0y | r0r =>
      cases l with
      | r1 => simp [rm1EYR, eVal_mkEMat, eVal_zero, rm1EYRVal, rm1EDelta, eP1_d]
      | e1 k =>
        fin_cases k <;>
          (simp only [rm1EYR, eVal_mkEMat, eVal_zero, rm1EYRVal, rm1EDelta, Rm1EIdx.deg, Fin.isValue, Fin.reduceCastSucc,
             Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, zero_mul, mul_zero, add_zero, zero_add, sub_zero,
             map_zero, map_neg, eP1_d, (c0_ac R _).closed, dP1_pA, p1LabelBoundary, eP1_mul_xR_ac,
             xR_ac_mul_eP1, Int.negOnePow_zero, Int.negOnePow_neg, Int.negOnePow_one, Units.val_one,
             Units.val_neg, one_smul, neg_one_zsmul, neg_zero, smul_zero, neg_mul, mul_neg, neg_neg,
             sub_eq_add_neg];
           try abel)
      | _ => exact absurd h.2 (by dsimp [Rm1EIdx.vert]; decide)
    | e0 k₀ =>
      fin_cases k₀ <;> cases l with
      | e1 k => fin_cases k <;> simp [rm1EYR, eVal_mkEMat, eVal_zero, rm1EYRVal, rm1EDelta, eP1_d]
      | r1 => simp [rm1EYR, eVal_mkEMat, eVal_zero, rm1EYRVal, rm1EDelta, eP1_d]
      | _ => exact absurd h.2 (by dsimp [Rm1EIdx.vert]; decide)
    | _ => exact absurd h.1 (by dsimp [Rm1EIdx.vert]; decide)

private lemma eD_rm1EH1 : eD R (rm1EH1 (withPin := withPin) R) = 0 := by
  refine eVal_ext R fun j l ↦ ?_
  by_cases h : j.vert ≠ 1 ∨ l.vert ≠ 2
  · exact eD_eq_zero_of_vert R (rm1EH1_mem R) (eVal_rm1EH1_cut R) h
  · push_neg at h; rw [eVal_d_eq R (rm1EH1_mem R), sum_rm1EIdx, sum_rm1EIdx]
    cases j with
    | p1 =>
      cases l with
      | e0 k =>
        fin_cases k <;>
          simp only [rm1EH1, eVal_mkEMat, eVal_zero, rm1EH1Val, rm1EDelta, Rm1EIdx.deg, Fin.isValue, Fin.reduceCastSucc,
            Fin.zero_eta, Fin.mk_one, zero_mul, mul_zero, add_zero, zero_add, dP1_xP_ar1',
            Int.negOnePow_zero, Units.val_one, one_smul, mul_assoc, sub_self]
      | r0x | r0y | r0r =>
        simp only [rm1EH1, eVal_mkEMat, eVal_zero, rm1EH1Val, rm1EDelta, Rm1EIdx.deg, zero_mul, mul_zero, add_zero,
          zero_add, sub_zero, map_zero, map_neg, ((c0_xP R).mul (c0_h1 R)).closed,
          ((c0_yP R).mul (c0_h1 R)).closed, dP1_pA, p1LabelBoundary, Int.negOnePow_zero, Units.val_one,
          one_smul, smul_zero, mul_neg, neg_mul, neg_neg, sub_eq_add_neg, mul_assoc]
        try abel
      | _ => exact absurd h.2 (by dsimp [Rm1EIdx.vert]; decide)
    | _ => exact absurd h.1 (by dsimp [Rm1EIdx.vert]; decide)

private lemma eVal_xph1 (u v : Rm1EIdx) :
    TwistEnd.val (rm1EData R withPin) (rm1EXP R * rm1EH1 R) u v =
      if u = .p0x then rm1EH1Val R .p1 v else 0 := by
  change ∑ i, eVal R (rm1EXP R) u i * eVal R (rm1EH1 R) i v = _
  rw [Finset.sum_eq_single .p1 (fun i _ hi ↦ by
    have : rm1EXPVal (withPin := withPin) R u i = 0 := by cases u <;> cases i <;> first | rfl | exact absurd rfl hi
    change rm1EXPVal R u i * _ = 0; rw [this, zero_mul]) (by simp)]
  by_cases hu : u = .p0x
  · subst hu; rw [ite_eq_left rfl]; exact (rm1EH1_spec R .p1 v).left
  · rw [ite_eq_right hu]
    have : rm1EXPVal (withPin := withPin) R u .p1 = 0 := by cases u <;> first | rfl | exact absurd rfl hu
    change rm1EXPVal R u .p1 * _ = 0; rw [this, zero_mul]

private lemma eVal_yph1 (u v : Rm1EIdx) :
    TwistEnd.val (rm1EData R withPin) (rm1EYP R * rm1EH1 R) u v =
      if u = .p0y then rm1EH1Val R .p1 v else 0 := by
  change ∑ i, eVal R (rm1EYP R) u i * eVal R (rm1EH1 R) i v = _
  rw [Finset.sum_eq_single .p1 (fun i _ hi ↦ by
    have : rm1EYPVal (withPin := withPin) R u i = 0 := by cases u <;> cases i <;> first | rfl | exact absurd rfl hi
    change rm1EYPVal R u i * _ = 0; rw [this, zero_mul]) (by simp)]
  by_cases hu : u = .p0y
  · subst hu; rw [ite_eq_left rfl]; exact (rm1EH1_spec R .p1 v).left
  · rw [ite_eq_right hu]
    have : rm1EYPVal (withPin := withPin) R u .p1 = 0 := by cases u <;> first | rfl | exact absurd rfl hu
    change rm1EYPVal R u .p1 * _ = 0; rw [this, zero_mul]

set_option maxHeartbeats 800000 in
private lemma eD_rm1EH0 :
    eD R (rm1EH0 (withPin := withPin) R) =
      rm1EYP R * rm1EH1 R * rm1EXR R - rm1EXP R * rm1EH1 R * rm1EYR R := by
  have he0_l : ∀ {v : P1V withPin} {q : ℤ} {x : pathAlgebra R (P1V withPin)},
      HasSpec R 0 v q x → eP1 R 0 * x = x := fun hx ↦ hx.left
  have he2_r : ∀ {v : P1V withPin} {q : ℤ} {x : pathAlgebra R (P1V withPin)},
      HasSpec R v 2 q x → x * eP1 R 2 = x := fun hx ↦ hx.right
  have he4_r : ∀ {v : P1V withPin} {q : ℤ} {x : pathAlgebra R (P1V withPin)},
      HasSpec R v 4 q x → x * eP1 R 4 = x := fun hx ↦ hx.right
  have h1 : eP1 (withPin := withPin) R 0 * (xP R * ah1 R) * eP1 R 2 = xP R * ah1 R := by
    rw [he0_l ((c0_xP R).mul (c0_h1 R)).spec, he2_r ((c0_xP R).mul (c0_h1 R)).spec]
  have h2 : eP1 (withPin := withPin) R 0 * (yP R * ah1 R) * eP1 R 2 = yP R * ah1 R := by
    rw [he0_l ((c0_yP R).mul (c0_h1 R)).spec, he2_r ((c0_yP R).mul (c0_h1 R)).spec]
  have h3 : ∀ k : Fin 3, eP1 (withPin := withPin) R 0 * (xP R * ar1 R k) * eP1 R 4 = xP R * ar1 R k := fun k ↦ by
    rw [he0_l ((c0_xP R).spec.mul (HasSpec.ofLabel R (.rel1 k) rfl)),
      he4_r ((c0_xP R).spec.mul (HasSpec.ofLabel R (.rel1 k) rfl))]
  have h4 : ∀ z : pathAlgebra R (P1V withPin), eP1 R 0 * (xP R * z) = xP R * z :=
    fun z ↦ (mul_assoc _ _ _).symm.trans (congrArg (· * z) (eP1_mul_left R (c0_xP R).spec 0))
  have h5 : ∀ z : pathAlgebra R (P1V withPin), eP1 R 0 * (yP R * z) = yP R * z :=
    fun z ↦ (mul_assoc _ _ _).symm.trans (congrArg (· * z) (eP1_mul_left R (c0_yP R).spec 0))
  have h6 : ∀ z : pathAlgebra R (P1V withPin), eP1 R 0 * (ah0 R * z) = ah0 R * z :=
    fun z ↦ (mul_assoc _ _ _).symm.trans (congrArg (· * z) (eP1_mul_left R (HasSpec.ofLabel R .h0 rfl) 0))
  refine eVal_ext R fun j l ↦ ?_
  have hmul_cut : ∀ {M N : EMat R withPin} {p q r : Fin 8},
      (∀ x y, (x.vert ≠ p ∨ y.vert ≠ q) → eVal R M x y = 0) →
      (∀ x y, (x.vert ≠ q ∨ y.vert ≠ r) → eVal R N x y = 0) →
      ∀ x y, (x.vert ≠ p ∨ y.vert ≠ r) → eVal R (M * N) x y = 0 := by
    intro M N p q r hM hN x y hxy; change ∑ i, eVal R M x i * eVal R N i y = 0
    exact Finset.sum_eq_zero fun i _ ↦ by
      rcases hxy with hx | hy
      · rw [hM x i (Or.inl hx), zero_mul]
      · rw [hN i y (Or.inr hy), mul_zero]
  by_cases h : j.vert ≠ 0 ∨ l.vert ≠ 3
  · rw [eD_eq_zero_of_vert R (rm1EH0_mem R) (eVal_rm1EH0_cut R) h]
    change 0 = eVal R (rm1EYP R * rm1EH1 R * rm1EXR R) j l - eVal R (rm1EXP R * rm1EH1 R * rm1EYR R) j l
    rw [hmul_cut (hmul_cut (eVal_rm1EYP_cut R) (eVal_rm1EH1_cut R)) (eVal_rm1EXR_cut R) j l h,
      hmul_cut (hmul_cut (eVal_rm1EXP_cut R) (eVal_rm1EH1_cut R)) (eVal_rm1EYR_cut R) j l h, sub_self]
  push_neg at h
  rw [eVal_d_eq R (rm1EH0_mem R)]
  change _ = (∑ i, eVal (withPin := withPin) R (rm1EYP R * rm1EH1 R) j i * eVal (withPin := withPin) R (rm1EXR R) i l) -
    (∑ i, eVal (withPin := withPin) R (rm1EXP R * rm1EH1 R) j i * eVal (withPin := withPin) R (rm1EYR R) i l)
  simp_rw [eVal_xph1, eVal_yph1]
  cases j with
  | p0x | p0y | p0r =>
    cases l with
    | r1 =>
      simp only [sum_rm1EIdx, rm1EH0, rm1EXR, rm1EYR, eVal_mkEMat, eVal_zero,
        rm1EH0Val, rm1EH1Val, rm1EXRVal, rm1EYRVal, rm1EDelta, Rm1EIdx.deg,
        reduceCtorEq, ↓reduceIte, zero_mul, mul_zero, add_zero, zero_add, sub_zero, map_zero,
        map_neg, (c0_h1 R).closed, Int.negOnePow_zero, Int.negOnePow_neg, Int.negOnePow_one,
        Units.val_one, Units.val_neg, one_smul, neg_one_zsmul, smul_zero, neg_zero,
        mul_eP1_right R ((c0_xP R).mul (c0_h1 R)).spec 2,
        mul_eP1_right R ((c0_yP R).mul (c0_h1 R)).spec 2,
        mul_neg, neg_mul, neg_neg, sub_eq_add_neg]
      try abel
    | e1 k =>
      fin_cases k <;>
        (simp only [sum_rm1EIdx, rm1EH0, rm1EXR, rm1EYR, eVal_mkEMat, eVal_zero,
           rm1EH0Val, rm1EH1Val, rm1EXRVal, rm1EYRVal, rm1EDelta, Rm1EIdx.deg,
           Fin.isValue, Fin.reduceCastSucc, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
           reduceCtorEq, ↓reduceIte, zero_mul, mul_zero, add_zero, zero_add, sub_zero,
           map_zero, map_neg, dP1_pA, p1LabelBoundary,
           Int.negOnePow_zero, Int.negOnePow_neg, Int.negOnePow_one, Units.val_one, Units.val_neg,
           one_smul, neg_one_zsmul, smul_zero, neg_zero,
           mul_eP1_right R ((c0_xP R).spec.mul (HasSpec.ofLabel R (.rel1 0) rfl)) 4,
           mul_eP1_right R ((c0_xP R).spec.mul (HasSpec.ofLabel R (.rel1 1) rfl)) 4,
           mul_neg, neg_mul, neg_neg, add_mul, mul_add, sub_mul, mul_sub, sub_eq_add_neg, mul_assoc];
         try abel)
    | _ => exact absurd h.2 (by dsimp [Rm1EIdx.vert]; decide)
  | _ => exact absurd h.1 (by dsimp [Rm1EIdx.vert]; decide)

/-- The 12-slot matrix over `rm1EData R withPin` (same shape as `rel3SlotMat`). -/
def nuCmpSlotMat (a b : Fin 12) : EMat R withPin :=
  match a.1, b.1 with
  | 0, 3 => -rm1EYP R
  | 0, 5 => rm1EXP R * rm1EH1 R
  | 0, 9 => rm1EH0 R
  | 1, 3 => -rm1EXP R
  | 1, 4 => rm1EYP R
  | 1, 6 => rm1EXP R * rm1EH1 R
  | 1, 10 => -rm1EH0 R
  | 2, 4 => -rm1EXP R
  | 2, 7 => rm1EXP R * rm1EH1 R
  | 2, 8 => rm1EYP R * rm1EH1 R
  | 2, 11 => -rm1EH0 R
  | 3, 9 => rm1EH1 R * rm1EXR R
  | 4, 10 => rm1EH1 R * rm1EXR R
  | 5, 9 => rm1EYR R
  | 6, 9 => rm1EXR R
  | 6, 10 => -rm1EYR R
  | 7, 10 => rm1EXR R
  | 7, 11 => -rm1EYR R
  | 8, 11 => rm1EXR R
  | _, _ => 0

set_option maxHeartbeats 800000 in
/-- The 12-slot `SlotData` over `rm1EData R withPin`. -/
def nuCmpSlotData (withPin : Bool) : SlotData (rm1EData R withPin) 8 Rm1EIdx.vert 12 where
  sv := rel3SlotVert
  sd := rel3SlotDeg
  mat := nuCmpSlotMat R
  mem a b := by
    have hXPH1 : rm1EXP (withPin := withPin) R * rm1EH1 R ∈ TwistEnd.gr (rm1EData R withPin) 0 := by
      simpa using SetLike.mul_mem_graded (rm1EXP_mem R) (rm1EH1_mem R)
    have hYPH1 : rm1EYP (withPin := withPin) R * rm1EH1 R ∈ TwistEnd.gr (rm1EData R withPin) 0 := by
      simpa using SetLike.mul_mem_graded (rm1EYP_mem R) (rm1EH1_mem R)
    have hH1XR : rm1EH1 (withPin := withPin) R * rm1EXR R ∈ TwistEnd.gr (rm1EData R withPin) 0 := by
      simpa using SetLike.mul_mem_graded (rm1EH1_mem R) (rm1EXR_mem R)
    unfold nuCmpSlotMat; split
    case h_20 => exact Submodule.zero_mem _
    case h_1 => rw [show a = 0 from Fin.ext (by assumption), show b = 3 from Fin.ext (by assumption)]; exact Submodule.neg_mem _ (rm1EYP_mem R)
    case h_2 => rw [show a = 0 from Fin.ext (by assumption), show b = 5 from Fin.ext (by assumption)]; exact hXPH1
    case h_3 => rw [show a = 0 from Fin.ext (by assumption), show b = 9 from Fin.ext (by assumption)]; exact rm1EH0_mem R
    case h_4 => rw [show a = 1 from Fin.ext (by assumption), show b = 3 from Fin.ext (by assumption)]; exact Submodule.neg_mem _ (rm1EXP_mem R)
    case h_5 => rw [show a = 1 from Fin.ext (by assumption), show b = 4 from Fin.ext (by assumption)]; exact rm1EYP_mem R
    case h_6 => rw [show a = 1 from Fin.ext (by assumption), show b = 6 from Fin.ext (by assumption)]; exact hXPH1
    case h_7 => rw [show a = 1 from Fin.ext (by assumption), show b = 10 from Fin.ext (by assumption)]; exact Submodule.neg_mem _ (rm1EH0_mem R)
    case h_8 => rw [show a = 2 from Fin.ext (by assumption), show b = 4 from Fin.ext (by assumption)]; exact Submodule.neg_mem _ (rm1EXP_mem R)
    case h_9 => rw [show a = 2 from Fin.ext (by assumption), show b = 7 from Fin.ext (by assumption)]; exact hXPH1
    case h_10 => rw [show a = 2 from Fin.ext (by assumption), show b = 8 from Fin.ext (by assumption)]; exact hYPH1
    case h_11 => rw [show a = 2 from Fin.ext (by assumption), show b = 11 from Fin.ext (by assumption)]; exact Submodule.neg_mem _ (rm1EH0_mem R)
    case h_12 => rw [show a = 3 from Fin.ext (by assumption), show b = 9 from Fin.ext (by assumption)]; exact hH1XR
    case h_13 => rw [show a = 4 from Fin.ext (by assumption), show b = 10 from Fin.ext (by assumption)]; exact hH1XR
    case h_14 => rw [show a = 5 from Fin.ext (by assumption), show b = 9 from Fin.ext (by assumption)]; exact rm1EYR_mem R
    case h_15 => rw [show a = 6 from Fin.ext (by assumption), show b = 9 from Fin.ext (by assumption)]; exact rm1EXR_mem R
    case h_16 => rw [show a = 6 from Fin.ext (by assumption), show b = 10 from Fin.ext (by assumption)]; exact Submodule.neg_mem _ (rm1EYR_mem R)
    case h_17 => rw [show a = 7 from Fin.ext (by assumption), show b = 10 from Fin.ext (by assumption)]; exact rm1EXR_mem R
    case h_18 => rw [show a = 7 from Fin.ext (by assumption), show b = 11 from Fin.ext (by assumption)]; exact Submodule.neg_mem _ (rm1EYR_mem R)
    case h_19 => rw [show a = 8 from Fin.ext (by assumption), show b = 11 from Fin.ext (by assumption)]; exact rm1EXR_mem R
  cut a b j i h := by
    have hmul : ∀ {M N : EMat R withPin} {p q r : Fin 8},
        (∀ x y, (x.vert ≠ p ∨ y.vert ≠ q) → eVal R M x y = 0) →
        (∀ x y, (x.vert ≠ q ∨ y.vert ≠ r) → eVal R N x y = 0) →
        ∀ x y, (x.vert ≠ p ∨ y.vert ≠ r) → eVal R (M * N) x y = 0 := by
      intro M N p q r hM hN x y hxy
      change ∑ l : Rm1EIdx, eVal R M x l * eVal R N l y = 0
      exact Finset.sum_eq_zero fun l _ ↦ by
        rcases hxy with hx | hy
        · rw [hM x l (Or.inl hx), zero_mul]
        · rw [hN l y (Or.inr hy), mul_zero]
    have hXP := eVal_rm1EXP_cut (withPin := withPin) R
    have hYP := eVal_rm1EYP_cut (withPin := withPin) R
    have hXR := eVal_rm1EXR_cut (withPin := withPin) R
    have hYR := eVal_rm1EYR_cut (withPin := withPin) R
    have hH1 := eVal_rm1EH1_cut (withPin := withPin) R
    have hH0 := eVal_rm1EH0_cut (withPin := withPin) R
    have hneg : ∀ {M : EMat R withPin} {x y : Rm1EIdx}, eVal R M x y = 0 → eVal R (-M) x y = 0 := by
      intro M x y hM; change -eVal R M x y = 0; rw [hM, neg_zero]
    unfold nuCmpSlotMat; split
    case h_20 => rfl
    case h_1 => rw [show a = 0 from Fin.ext (by assumption), show b = 3 from Fin.ext (by assumption)] at h; exact hneg (hYP j i h)
    case h_2 => rw [show a = 0 from Fin.ext (by assumption), show b = 5 from Fin.ext (by assumption)] at h; exact hmul hXP hH1 j i h
    case h_3 => rw [show a = 0 from Fin.ext (by assumption), show b = 9 from Fin.ext (by assumption)] at h; exact hH0 j i h
    case h_4 => rw [show a = 1 from Fin.ext (by assumption), show b = 3 from Fin.ext (by assumption)] at h; exact hneg (hXP j i h)
    case h_5 => rw [show a = 1 from Fin.ext (by assumption), show b = 4 from Fin.ext (by assumption)] at h; exact hYP j i h
    case h_6 => rw [show a = 1 from Fin.ext (by assumption), show b = 6 from Fin.ext (by assumption)] at h; exact hmul hXP hH1 j i h
    case h_7 => rw [show a = 1 from Fin.ext (by assumption), show b = 10 from Fin.ext (by assumption)] at h; exact hneg (hH0 j i h)
    case h_8 => rw [show a = 2 from Fin.ext (by assumption), show b = 4 from Fin.ext (by assumption)] at h; exact hneg (hXP j i h)
    case h_9 => rw [show a = 2 from Fin.ext (by assumption), show b = 7 from Fin.ext (by assumption)] at h; exact hmul hXP hH1 j i h
    case h_10 => rw [show a = 2 from Fin.ext (by assumption), show b = 8 from Fin.ext (by assumption)] at h; exact hmul hYP hH1 j i h
    case h_11 => rw [show a = 2 from Fin.ext (by assumption), show b = 11 from Fin.ext (by assumption)] at h; exact hneg (hH0 j i h)
    case h_12 => rw [show a = 3 from Fin.ext (by assumption), show b = 9 from Fin.ext (by assumption)] at h; exact hmul hH1 hXR j i h
    case h_13 => rw [show a = 4 from Fin.ext (by assumption), show b = 10 from Fin.ext (by assumption)] at h; exact hmul hH1 hXR j i h
    case h_14 => rw [show a = 5 from Fin.ext (by assumption), show b = 9 from Fin.ext (by assumption)] at h; exact hYR j i h
    case h_15 => rw [show a = 6 from Fin.ext (by assumption), show b = 9 from Fin.ext (by assumption)] at h; exact hXR j i h
    case h_16 => rw [show a = 6 from Fin.ext (by assumption), show b = 10 from Fin.ext (by assumption)] at h; exact hneg (hYR j i h)
    case h_17 => rw [show a = 7 from Fin.ext (by assumption), show b = 10 from Fin.ext (by assumption)] at h; exact hXR j i h
    case h_18 => rw [show a = 7 from Fin.ext (by assumption), show b = 11 from Fin.ext (by assumption)] at h; exact hneg (hYR j i h)
    case h_19 => rw [show a = 8 from Fin.ext (by assumption), show b = 11 from Fin.ext (by assumption)] at h; exact hXR j i h
  mc a c := by
    have hD_neg : ∀ M : EMat R withPin, eD R (-M) = -eD R M := fun M ↦ (TwistEnd.dga (rm1EData R withPin)).d.map_neg M
    have hd_prod : ∀ M N : EMat R withPin, M ∈ TwistEnd.gr (rm1EData R withPin) 0 →
        eD R M = 0 → eD R N = 0 → eD R (M * N) = 0 := fun M N hM h1 h2 ↦ by
      have hl := DGA.leibniz_left (TwistEnd.dga (rm1EData R withPin)) hM N
      change eD R (M * N) = eD R M * N + ((0 : ℤ).negOnePow : ℤ) • (M * eD R N) at hl
      rw [hl, h1, h2, zero_mul, mul_zero, smul_zero, add_zero]
    have hsum : ∑ b : Fin 12, nuCmpSlotMat (withPin := withPin) R a b * nuCmpSlotMat R b c =
        if (a, c) = (0, 9) then -(rm1EYP R * rm1EH1 R * rm1EXR R - rm1EXP R * rm1EH1 R * rm1EYR R)
        else if (a, c) = (1, 10) then rm1EYP R * rm1EH1 R * rm1EXR R - rm1EXP R * rm1EH1 R * rm1EYR R
        else if (a, c) = (2, 11) then rm1EYP R * rm1EH1 R * rm1EXR R - rm1EXP R * rm1EH1 R * rm1EYR R
        else 0 := by
      have hz_sum : ∀ (a' c' : Fin 12), (3 ≤ a'.1 ∨ c'.1 < 9) →
          ∑ b : Fin 12, nuCmpSlotMat (withPin := withPin) R a' b * nuCmpSlotMat R b c' = 0 := fun a' c' h ↦
        Finset.sum_eq_zero fun b _ ↦ by
          rcases h with ha | hc
          · by_cases hb : b.1 < 9
            · have : nuCmpSlotMat (withPin := withPin) R a' b = 0 := by
                fin_cases a' <;> (try (dsimp at ha; omega)) <;> fin_cases b <;> (try (dsimp at hb; omega)) <;> rfl
              rw [this, zero_mul]
            · have : nuCmpSlotMat (withPin := withPin) R b c' = 0 := by
                fin_cases b <;> (try (dsimp at hb; omega)) <;> fin_cases c' <;> rfl
              rw [this, mul_zero]
          · by_cases hb : b.1 < 3
            · have : nuCmpSlotMat (withPin := withPin) R a' b = 0 := by
                fin_cases a' <;> fin_cases b <;> (try (dsimp at hb; omega)) <;> rfl
              rw [this, zero_mul]
            · have : nuCmpSlotMat (withPin := withPin) R b c' = 0 := by
                fin_cases b <;> (try (dsimp at hb; omega)) <;> fin_cases c' <;> (try (dsimp at hc; omega)) <;> rfl
              rw [this, mul_zero]
      by_cases h : 3 ≤ a.1 ∨ c.1 < 9
      · rw [hz_sum a c h]
        split_ifs with h1 h2 h3
        · cases h1; omega
        · cases h2; omega
        · cases h3; omega
        · rfl
      · push_neg at h
        fin_cases a <;> (try (dsimp at h; omega)) <;> fin_cases c <;> (try (dsimp at h; omega))
        all_goals
          rw [Fin.sum_univ_def]; simp only [List.finRange_succ,
            List.finRange_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            Function.comp_apply, nuCmpSlotMat, Fin.val_zero, Fin.val_succ, Fin.isValue, Fin.reduceFinMk,
            Prod.mk.injEq, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte,
            zero_mul, mul_zero, add_zero, zero_add, neg_mul, mul_neg, neg_neg, sub_eq_add_neg,
            mul_assoc]
          try abel
    rw [hsum]
    by_cases h09 : (a, c) = (0, 9)
    · rcases Prod.mk.inj h09 with ⟨rfl, rfl⟩
      simp only [h09, ↓reduceIte, nuCmpSlotMat, rel3SlotDeg, Fin.val_zero,
        show (9 : Fin 12).1 = 9 from rfl,
        show TwistEnd.dLin (rm1EData R withPin) (rm1EH0 R) = eD R (rm1EH0 R) from rfl, eD_rm1EH0,
        show ((2 : ℤ).negOnePow : ℤ) = 1 from rfl, one_smul]; abel
    by_cases h110 : (a, c) = (1, 10)
    · rcases Prod.mk.inj h110 with ⟨rfl, rfl⟩
      simp only [h09, h110, ↓reduceIte, nuCmpSlotMat, rel3SlotDeg, Fin.val_one,
        show (10 : Fin 12).1 = 10 from rfl, hD_neg,
        show TwistEnd.dLin (rm1EData R withPin) (rm1EH0 R) = eD R (rm1EH0 R) from rfl, eD_rm1EH0,
        show ((2 : ℤ).negOnePow : ℤ) = 1 from rfl, one_smul]; abel
    by_cases h211 : (a, c) = (2, 11)
    · rcases Prod.mk.inj h211 with ⟨rfl, rfl⟩
      simp only [h09, h110, h211, ↓reduceIte, nuCmpSlotMat, rel3SlotDeg, Fin.val_two,
        show (11 : Fin 12).1 = 11 from rfl, hD_neg,
        show TwistEnd.dLin (rm1EData R withPin) (rm1EH0 R) = eD R (rm1EH0 R) from rfl, eD_rm1EH0,
        show ((2 : ℤ).negOnePow : ℤ) = 1 from rfl, one_smul]; abel
    simp only [h09, h110, h211, ↓reduceIte, zero_add]
    have hd0 : eD R (nuCmpSlotMat (withPin := withPin) R a c) = 0 := by
      unfold nuCmpSlotMat; split
      case h_3 => exact absurd (Prod.ext (Fin.ext (by assumption)) (Fin.ext (by assumption))) h09
      case h_7 => exact absurd (Prod.ext (Fin.ext (by assumption)) (Fin.ext (by assumption))) h110
      case h_11 => exact absurd (Prod.ext (Fin.ext (by assumption)) (Fin.ext (by assumption))) h211
      case h_20 => exact map_zero _
      case h_1 => rw [hD_neg, eD_rm1EYP, neg_zero]
      case h_2 | h_6 | h_9 => exact hd_prod _ _ (rm1EXP_mem R) (eD_rm1EXP R) (eD_rm1EH1 R)
      case h_4 | h_8 => rw [hD_neg, eD_rm1EXP, neg_zero]
      case h_5 => exact eD_rm1EYP R
      case h_10 => exact hd_prod _ _ (rm1EYP_mem R) (eD_rm1EYP R) (eD_rm1EH1 R)
      case h_12 | h_13 => exact hd_prod _ _ (rm1EH1_mem R) (eD_rm1EH1 R) (eD_rm1EXR R)
      case h_14 => exact eD_rm1EYR R
      case h_15 | h_17 | h_19 => exact eD_rm1EXR R
      case h_16 | h_18 => rw [hD_neg, eD_rm1EYR, neg_zero]
    rw [show TwistEnd.dLin (rm1EData R withPin) (nuCmpSlotMat R a c) = eD R (nuCmpSlotMat R a c) from rfl,
      hd0, smul_zero]

/-- Index type of `nuCmpTotal` (`43` generators). -/
abbrev NuCmpIdx := { p : Fin 12 × Rm1EIdx // p.2.vert = rel3SlotVert p.1 }

/-- The 43-vertex comparison complex over `p1Alg R withPin`. -/
def nuCmpTotal (withPin : Bool) : Data (p1Alg R withPin) NuCmpIdx :=
  induceSlot (rm1EData R withPin) 8 Rm1EIdx.vert (nuCmpSlotData R withPin)
    (fun _ _ h ↦ rm1EDelta_eq_zero_of_vert_ne R h)

end Rm1EData

section Acyclicity

variable (R : Type) [CommRing R]

/-- 3-layer topological filtration of `nuCmpTotal`:
- `0`: `4 × rm1C0` (`(0..2, p0x), (2, p0y), (5..8, r0*/e0*)`), 24 verts.
- `1`: `pairMatch (Fin 2)` (`(0..1, p0y), (3..4, p1)`), 4 verts.
- `2`: `3 × p1TestTri1_0` (`(0..2, p0r), (9..11, r1/e1*)`), 15 verts. -/
@[reducible] def nuCmpLayer : Fin 12 × Rm1EIdx → Fin 3
  | (0, .p0y) | (1, .p0y) | (3, .p1) | (4, .p1) => 1
  | (_, .p0r) | (_, .r1) | (_, .e1 _) => 2
  | _ => 0

private lemma nuCmpTotal_layer_mono (withPin : Bool) (j i : NuCmpIdx)
    (h : nuCmpLayer i.1 < nuCmpLayer j.1) :
    (nuCmpTotal R withPin).δ j i = 0 := by
  rcases j with ⟨⟨a, u⟩, hu⟩; rcases i with ⟨⟨b, v⟩, hv⟩
  change (if a = b then ((rel3SlotDeg a).negOnePow : ℤ) • rm1EDelta R withPin u v else 0) +
    eVal R (nuCmpSlotMat R a b) u v = 0
  have h1 : (if a = b then ((rel3SlotDeg a).negOnePow : ℤ) • rm1EDelta R withPin u v else 0) = 0 := by
    by_cases hab : a = b
    · subst hab; rw [ite_eq_left rfl]
      have : rm1EDelta R withPin u v = 0 := by
        cases u <;> cases v <;> first | rfl | (fin_cases a <;> simp [nuCmpLayer] at h)
      rw [this, smul_zero]
    · exact ite_eq_right hab
  have h2 : eVal R (nuCmpSlotMat (withPin := withPin) R a b) u v = 0 := by
    cases u with
    | p0r =>
      have hv0 : v.vert ≠ 3 → eVal R (nuCmpSlotMat (withPin := withPin) R a b) .p0r v = 0 := fun hv3 ↦ by
        have hb9 : b.1 < 9 := by
          by_contra hge; apply hv3; rw [hv]
          fin_cases b <;> first | (dsimp at hge; omega) | rfl
        unfold nuCmpSlotMat; split
        case h_20 => rfl
        all_goals
          first
            | omega
            | simp only [eVal_xph1, eVal_yph1, reduceCtorEq, ↓reduceIte]
            | simp only [eVal_neg, rm1EXP, rm1EYP, eVal_mkEMat, eVal_zero,
                rm1EXPVal, rm1EYPVal, neg_zero]
      by_cases hv3 : v.vert = 3
      · exfalso; cases v <;> simp [Rm1EIdx.vert, nuCmpLayer] at hv3 h
      · exact hv0 hv3
    | r1 | e1 _ =>
      have ha9 : 9 ≤ a.1 := by fin_cases a <;> first | (dsimp; decide) | simp [Rm1EIdx.vert, rel3SlotVert] at hu
      have hm : nuCmpSlotMat (withPin := withPin) R a b = 0 := by
        unfold nuCmpSlotMat; split <;> first | rfl | omega
      rw [hm]; rfl
    | p0y =>
      have ha01 : a = 0 ∨ a = 1 := by
        fin_cases a <;> first | exact Or.inl rfl | exact Or.inr rfl | simp [nuCmpLayer] at h
      have hv_ne : b.1 ≠ 3 ∧ b.1 ≠ 4 := by
        constructor <;> intro hb
        · have hb3 : b = 3 := Fin.ext hb; subst hb3
          have : v = .p1 := by cases v <;> first | rfl | simp [Rm1EIdx.vert, rel3SlotVert] at hv
          subst this; rcases ha01 with rfl | rfl <;> simp [nuCmpLayer] at h
        · have hb4 : b = 4 := Fin.ext hb; subst hb4
          have : v = .p1 := by cases v <;> first | rfl | simp [Rm1EIdx.vert, rel3SlotVert] at hv
          subst this; rcases ha01 with rfl | rfl <;> simp [nuCmpLayer] at h
      have ha_le : a.1 ≤ 1 := by rcases ha01 with rfl | rfl <;> decide
      have hb_lt9 : b.1 < 9 := by
        by_contra hge
        have : v.vert = 3 := hv.trans (by fin_cases b <;> first | (dsimp at hge; omega) | rfl)
        cases v <;> (try simp [Rm1EIdx.vert] at this) <;> rcases ha01 with rfl | rfl <;> simp [nuCmpLayer] at h
      unfold nuCmpSlotMat; split
      case h_20 => rfl
      all_goals
        first
          | omega
          | simp only [eVal_xph1, reduceCtorEq, ↓reduceIte]
    | p1 =>
      have ha34 : a.1 = 3 ∨ a.1 = 4 := by
        fin_cases a <;> first | exact Or.inl rfl | exact Or.inr rfl | simp [nuCmpLayer] at h
      have hb_lt9 : b.1 < 9 := by
        by_contra hge
        have : v.vert = 3 := hv.trans (by fin_cases b <;> first | (dsimp at hge; omega) | rfl)
        cases v <;> (try simp [Rm1EIdx.vert] at this) <;> fin_cases a <;> simp [nuCmpLayer] at h
      unfold nuCmpSlotMat; split <;> first | rfl | omega
    | p0x | r0x | r0y | r0r | e0 _ => exfalso; fin_cases a <;> simp [nuCmpLayer] at h
  rw [h1, h2]; exact add_zero (M := pathAlgebra R (P1V withPin)) 0

set_option maxHeartbeats 800000 in
private lemma nuCmpLayer0_acyc (withPin : Bool) :
    IsAcyclic (push (p1LocUHom R withPin)
      (layerSlice (nuCmpTotal R withPin) (fun p ↦ nuCmpLayer p.1)
        (nuCmpTotal_layer_mono R withPin) 0)) := by
  let f := p1LocUHom R withPin
  let sgn0 : Fin 6 → ℤˣ := fun | 4 | 5 => -1 | _ => 1
  let block : Fin 4 → Data (p1LocU R withPin) (Fin 6) :=
    fun _ ↦ changeSign (shift (push f (rm1C0 R withPin)) 1) sgn0
  have hblock : IsAcyclic (sigmaCol block) :=
    isAcyclic_sigmaCol fun _ ↦
      isAcyclic_changeSign sgn0 (isAcyclic_shift 1 (isAcyclic_rm1C0 R withPin))
  let bwd : (Σ _ : Fin 4, Fin 6) → { p : NuCmpIdx // nuCmpLayer p.1 = 0 }
    | ⟨0, 0⟩ => ⟨⟨(0, .p0x), rfl⟩, rfl⟩ | ⟨0, 1⟩ => ⟨⟨(5, .r0x), rfl⟩, rfl⟩
    | ⟨0, 2⟩ => ⟨⟨(5, .r0y), rfl⟩, rfl⟩ | ⟨0, 3⟩ => ⟨⟨(5, .r0r), rfl⟩, rfl⟩
    | ⟨0, 4⟩ => ⟨⟨(5, .e0 0), rfl⟩, rfl⟩ | ⟨0, 5⟩ => ⟨⟨(5, .e0 1), rfl⟩, rfl⟩
    | ⟨1, 0⟩ => ⟨⟨(1, .p0x), rfl⟩, rfl⟩ | ⟨1, 1⟩ => ⟨⟨(6, .r0x), rfl⟩, rfl⟩
    | ⟨1, 2⟩ => ⟨⟨(6, .r0y), rfl⟩, rfl⟩ | ⟨1, 3⟩ => ⟨⟨(6, .r0r), rfl⟩, rfl⟩
    | ⟨1, 4⟩ => ⟨⟨(6, .e0 0), rfl⟩, rfl⟩ | ⟨1, 5⟩ => ⟨⟨(6, .e0 1), rfl⟩, rfl⟩
    | ⟨2, 0⟩ => ⟨⟨(2, .p0x), rfl⟩, rfl⟩ | ⟨2, 1⟩ => ⟨⟨(7, .r0x), rfl⟩, rfl⟩
    | ⟨2, 2⟩ => ⟨⟨(7, .r0y), rfl⟩, rfl⟩ | ⟨2, 3⟩ => ⟨⟨(7, .r0r), rfl⟩, rfl⟩
    | ⟨2, 4⟩ => ⟨⟨(7, .e0 0), rfl⟩, rfl⟩ | ⟨2, 5⟩ => ⟨⟨(7, .e0 1), rfl⟩, rfl⟩
    | ⟨3, 0⟩ => ⟨⟨(2, .p0y), rfl⟩, rfl⟩ | ⟨3, 1⟩ => ⟨⟨(8, .r0x), rfl⟩, rfl⟩
    | ⟨3, 2⟩ => ⟨⟨(8, .r0y), rfl⟩, rfl⟩ | ⟨3, 3⟩ => ⟨⟨(8, .r0r), rfl⟩, rfl⟩
    | ⟨3, 4⟩ => ⟨⟨(8, .e0 0), rfl⟩, rfl⟩ | ⟨3, 5⟩ => ⟨⟨(8, .e0 1), rfl⟩, rfl⟩
  have hbij : Function.Bijective bwd := by
    let fwd : { p : NuCmpIdx // nuCmpLayer p.1 = 0 } → Σ _ : Fin 4, Fin 6
      | ⟨⟨(0, .p0x), _⟩, _⟩ => ⟨0, 0⟩ | ⟨⟨(5, .r0x), _⟩, _⟩ => ⟨0, 1⟩
      | ⟨⟨(5, .r0y), _⟩, _⟩ => ⟨0, 2⟩ | ⟨⟨(5, .r0r), _⟩, _⟩ => ⟨0, 3⟩
      | ⟨⟨(5, .e0 0), _⟩, _⟩ => ⟨0, 4⟩ | ⟨⟨(5, .e0 1), _⟩, _⟩ => ⟨0, 5⟩
      | ⟨⟨(1, .p0x), _⟩, _⟩ => ⟨1, 0⟩ | ⟨⟨(6, .r0x), _⟩, _⟩ => ⟨1, 1⟩
      | ⟨⟨(6, .r0y), _⟩, _⟩ => ⟨1, 2⟩ | ⟨⟨(6, .r0r), _⟩, _⟩ => ⟨1, 3⟩
      | ⟨⟨(6, .e0 0), _⟩, _⟩ => ⟨1, 4⟩ | ⟨⟨(6, .e0 1), _⟩, _⟩ => ⟨1, 5⟩
      | ⟨⟨(2, .p0x), _⟩, _⟩ => ⟨2, 0⟩ | ⟨⟨(7, .r0x), _⟩, _⟩ => ⟨2, 1⟩
      | ⟨⟨(7, .r0y), _⟩, _⟩ => ⟨2, 2⟩ | ⟨⟨(7, .r0r), _⟩, _⟩ => ⟨2, 3⟩
      | ⟨⟨(7, .e0 0), _⟩, _⟩ => ⟨2, 4⟩ | ⟨⟨(7, .e0 1), _⟩, _⟩ => ⟨2, 5⟩
      | ⟨⟨(2, .p0y), _⟩, _⟩ => ⟨3, 0⟩ | ⟨⟨(8, .r0x), _⟩, _⟩ => ⟨3, 1⟩
      | ⟨⟨(8, .r0y), _⟩, _⟩ => ⟨3, 2⟩ | ⟨⟨(8, .r0r), _⟩, _⟩ => ⟨3, 3⟩
      | ⟨⟨(8, .e0 0), _⟩, _⟩ => ⟨3, 4⟩ | ⟨⟨(8, .e0 1), _⟩, _⟩ => ⟨3, 5⟩
      | _ => ⟨0, 0⟩
    refine Function.bijective_iff_has_inverse.mpr ⟨fwd,
      fun ⟨a, i⟩ ↦ by fin_cases a <;> fin_cases i <;> rfl,
      fun ⟨⟨⟨a, u⟩, hu⟩, hl⟩ ↦ by
        fin_cases a <;> cases u with
        | e0 k => fin_cases k <;> (try simp [Rm1EIdx.vert, rel3SlotVert] at hu) <;> rfl
        | e1 k => fin_cases k <;> simp [nuCmpLayer] at hl
        | _ => (try simp [Rm1EIdx.vert, rel3SlotVert] at hu) <;> (try simp [nuCmpLayer] at hl) <;> rfl⟩
  let e : (Σ _ : Fin 4, Fin 6) ≃ { p : NuCmpIdx // nuCmpLayer p.1 = 0 } := Equiv.ofBijective bwd hbij
  have hre : IsAcyclic (reindex (push f (layerSlice (nuCmpTotal R withPin)
      (fun p ↦ nuCmpLayer p.1) (nuCmpTotal_layer_mono R withPin) 0)) e) := by
    have hf0 : f.toAlgebraHom (0 : pathAlgebra R (P1V withPin)) = 0 := f.toAlgebraHom.map_zero
    have hf_neg : ∀ x : pathAlgebra R (P1V withPin), -f.toAlgebraHom x = f.toAlgebraHom (-x) :=
      fun x ↦ (f.toAlgebraHom.map_neg x).symm
    have he0_xph : eP1 (withPin := withPin) R 0 * (xP R * ah1 R) = xP R * ah1 R :=
      ((c0_xP R).mul (c0_h1 R)).spec.left
    have he0_yph : eP1 (withPin := withPin) R 0 * (yP R * ah1 R) = yP R * ah1 R :=
      ((c0_yP R).mul (c0_h1 R)).spec.left
    have he0_h0 : eP1 (withPin := withPin) R 0 * (-ah0 R) = -ah0 R :=
      (HasSpec.ofLabel R .h0 rfl).neg.left
    have he0_r1 : ∀ k : Fin 3, eP1 (withPin := withPin) R 0 * (xP R * ar1 R k) = xP R * ar1 R k :=
      fun k ↦ ((c0_xP R).spec.mul (HasSpec.ofLabel R (.rel1 k) rfl)).left
    have hsm0 : ∀ (z : ℤ), z • (0 : pathAlgebra R (P1V withPin)) = 0 := fun _ ↦ smul_zero _
    have ha0 : (0 : pathAlgebra R (P1V withPin)) + 0 = 0 := add_zero _
    have ha0_A : (0 : (p1Alg R withPin).A) + 0 = 0 := add_zero _
    have hsm0_A : ∀ (z : ℤ), z • (0 : (p1Alg R withPin).A) = 0 := fun _ ↦ smul_zero _
    have hza_A : ∀ x : (p1Alg R withPin).A, 0 + x = x := zero_add
    have haz_A : ∀ x : (p1Alg R withPin).A, x + 0 = x := add_zero
    have hf0_A : f.toAlgebraHom (0 : (p1Alg R withPin).A) = 0 := f.toAlgebraHom.map_zero
    have hf_add_A : ∀ x y : (p1Alg R withPin).A, f.toAlgebraHom (x + y) = f.toAlgebraHom x + f.toAlgebraHom y := f.toAlgebraHom.map_add
    have hf_zsmul_A : ∀ (z : ℤ) (x : (p1Alg R withPin).A), f.toAlgebraHom (z • x) = z • f.toAlgebraHom x := fun z x ↦ map_zsmul f.toAlgebraHom z x
    have hf_neg_A : ∀ x : (p1Alg R withPin).A, f.toAlgebraHom (-x) = -f.toAlgebraHom x := f.toAlgebraHom.map_neg
    have h1s_A : ∀ x : (p1Alg R withPin).A, (1 : ℤ) • x = x := one_smul ℤ
    have hns_A : ∀ x : (p1Alg R withPin).A, (-1 : ℤ) • x = -x := neg_one_zsmul
    have hnn_A : ∀ x : (p1Alg R withPin).A, -(-x) = x := neg_neg
    have hnz_A : -(0 : (p1Alg R withPin).A) = 0 := neg_zero
    have hneg_add0_A : ∀ x : (p1Alg R withPin).A, (-1 : ℤ) • x + 0 = -x := fun x ↦ by rw [hns_A, haz_A]
    have h1_add0_A : ∀ x : (p1Alg R withPin).A, (1 : ℤ) • x + 0 = x := fun x ↦ by rw [h1s_A, haz_A]
    have hnn_add0_A : ∀ x : (p1Alg R withPin).A, (-1 : ℤ) • (-x) + 0 = x := fun x ↦ by rw [hns_A, hnn_A, haz_A]
    refine isAcyclic_of_congr
      (fun ⟨a, i⟩ ↦ by fin_cases a <;> fin_cases i <;> rfl)
      (fun ⟨a, i⟩ ↦ by fin_cases a <;> fin_cases i <;> rfl)
      (fun ⟨a, i⟩ ⟨b, j⟩ ↦ ?_) hblock
    by_cases hab : a = b
    · subst hab
      fin_cases a <;> fin_cases i <;> fin_cases j <;>
        (dsimp only [sigmaCol, block, changeSign, shift, push, reindex, layerSlice, nuCmpTotal,
           induceSlot, rm1C0, mkP1Col, sgn0, e, Equiv.ofBijective_apply, bwd];
         simp only [↓reduceDIte, ↓reduceIte, nuCmpSlotData, nuCmpSlotMat, rm1C0Mat, rm1EDelta,
           rm1EData, rel3SlotDeg, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
           show (3 : Fin 6).1 = 3 from rfl, show (4 : Fin 6).1 = 4 from rfl, show (5 : Fin 6).1 = 5 from rfl,
           show (5 : Fin 12).1 = 5 from rfl, show (6 : Fin 12).1 = 6 from rfl,
           show (7 : Fin 12).1 = 7 from rfl, show (8 : Fin 12).1 = 8 from rfl,
           eVal_xph1, eVal_yph1, rm1EH1Val, eVal_zero,
           Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceCastSucc, reduceCtorEq, Fin.reduceEq,
           mul_one, one_mul, neg_mul, mul_neg, neg_neg, zero_mul, mul_zero, add_zero, zero_add,
           Units.val_one, Units.val_neg, Int.negOnePow_zero, Int.negOnePow_one, Int.negOnePow_neg,
           one_smul, neg_one_zsmul, smul_zero, hsm0, hsm0_A, ha0, ha0_A, hza_A, haz_A,
           h1s_A, hns_A, hnn_A, hnz_A, hneg_add0_A, h1_add0_A,
           show ((2 : ℤ).negOnePow : ℤ) = 1 by decide,
           neg_zero, hf0, hf0_A, hf_neg,
           he0_xph, he0_yph, he0_h0, he0_r1];
         first
           | rfl
           | exact hf0.symm
           | exact hf0_A.symm
           | exact (hf0_A.symm.trans (congrArg f.toAlgebraHom (show (0 : (p1Alg R withPin).A) = 0 + 0 by simp)))
           | exact (hf0_A.symm.trans (congrArg f.toAlgebraHom (show (0 : (p1Alg R withPin).A) = (1 : ℤ) • 0 + 0 by simp)))
           | exact (hf0_A.symm.trans (congrArg f.toAlgebraHom (show (0 : (p1Alg R withPin).A) = (-1 : ℤ) • 0 + 0 by simp)))
           | exact (hf0_A.symm.trans (congrArg f.toAlgebraHom (show (0 : (p1Alg R withPin).A) = -0 + 0 by simp)))
           | exact (congrArg f.toAlgebraHom (h1_add0_A _).symm)
           | exact (congrArg f.toAlgebraHom (hneg_add0_A _).symm)
           | exact (congrArg f.toAlgebraHom (hnn_add0_A _).symm)
           | exact (congrArg f.toAlgebraHom (hza_A _).symm)
           | exact (congrArg f.toAlgebraHom (haz_A _).symm)
           | (try rw [hf_add_A]; try rw [hf_zsmul_A]; try rw [hf_neg_A]; try erw [hf_add_A]; try erw [hf_zsmul_A]; try erw [hf_neg_A];
              try erw [hf0]; try erw [hf0_A]; try erw [hf0]; try erw [hf0_A];
              try simp only [one_smul, neg_one_zsmul, smul_zero, add_zero, zero_add, neg_neg, neg_zero]
              try erw [add_zero]; try erw [zero_add]; try erw [one_smul]; try erw [neg_one_zsmul]; try erw [neg_neg]
              rfl))
    · have hl : (sigmaCol block).δ ⟨a, i⟩ ⟨b, j⟩ = 0 := dite_eq_right hab
      rw [hl]
      symm
      have h0_mat : (nuCmpTotal R withPin).δ (bwd ⟨a, i⟩).1 (bwd ⟨b, j⟩).1 = 0 := by
        by_cases hi0 : i = 0
        · subst hi0
          by_cases hj0 : j = 0
          · subst hj0
            fin_cases a <;> fin_cases b <;> (try exact absurd rfl hab) <;>
              first
                | exact (show (0 : (p1Alg R withPin).A) + 0 = 0 from ha0_A)
                | exact (show ((2 : ℤ).negOnePow : ℤ) • (0 : (p1Alg R withPin).A) + 0 = 0 by rw [hsm0_A, ha0_A])
          · fin_cases a <;> fin_cases b <;> (try exact absurd rfl hab) <;>
              fin_cases j <;> (try exact absurd rfl hj0) <;>
              (dsimp only [bwd, nuCmpTotal, induceSlot, nuCmpSlotData];
               simp only [Fin.reduceEq, ↓reduceIte, nuCmpSlotMat, eVal_zero, eVal_xph1, eVal_yph1,
                 reduceCtorEq, ha0_A, ha0, add_zero, Fin.val_zero, Fin.val_one, Fin.val_two,
                 show (5 : Fin 12).1 = 5 from rfl, show (6 : Fin 12).1 = 6 from rfl,
                 show (7 : Fin 12).1 = 7 from rfl, show (8 : Fin 12).1 = 8 from rfl];
               try first | rfl | exact ha0_A | exact ha0)
        · have ha5 : 5 ≤ (bwd ⟨a, i⟩).1.1.1.1 := by fin_cases a <;> fin_cases i <;> first | exact absurd rfl hi0 | decide
          have hb8 : (bwd ⟨b, j⟩).1.1.1.1 ≤ 8 := by fin_cases b <;> fin_cases j <;> decide
          have hne : (bwd ⟨a, i⟩).1.1.1 ≠ (bwd ⟨b, j⟩).1.1.1 := by
            fin_cases a <;> fin_cases b <;> (try exact absurd rfl hab) <;> fin_cases i <;>
              (try exact absurd rfl hi0) <;> fin_cases j <;> decide
          have hm : nuCmpSlotMat (withPin := withPin) R (bwd ⟨a, i⟩).1.1.1 (bwd ⟨b, j⟩).1.1.1 = 0 := by
            unfold nuCmpSlotMat; split <;> first | rfl | omega
          change (if (bwd ⟨a, i⟩).1.1.1 = (bwd ⟨b, j⟩).1.1.1 then
            ((rel3SlotDeg (bwd ⟨a, i⟩).1.1.1).negOnePow : ℤ) • (rm1EData R withPin).δ (bwd ⟨a, i⟩).1.1.2 (bwd ⟨b, j⟩).1.1.2 else 0) +
            TwistEnd.val (rm1EData R withPin) (nuCmpSlotMat R (bwd ⟨a, i⟩).1.1.1 (bwd ⟨b, j⟩).1.1.1) (bwd ⟨a, i⟩).1.1.2 (bwd ⟨b, j⟩).1.1.2 = 0
          rw [ite_eq_right hne, hm]; exact ha0_A
      exact (congrArg f.toAlgebraHom h0_mat).trans hf0
  exact isAcyclic_of_congr (fun _ ↦ by simp only [reindex, Equiv.apply_symm_apply]; rfl)
    (fun _ ↦ by simp only [reindex, Equiv.apply_symm_apply]; rfl)
    (fun _ _ ↦ by simp only [reindex, Equiv.apply_symm_apply]; rfl) (isAcyclic_reindex e.symm hre)

private lemma nuCmpLayer1_acyc (withPin : Bool) :
    IsAcyclic (push (p1LocUHom R withPin)
      (layerSlice (nuCmpTotal R withPin) (fun p ↦ nuCmpLayer p.1)
        (nuCmpTotal_layer_mono R withPin) 1)) := by
  let f := p1LocUHom R withPin
  let bwd : Fin 2 ⊕ Fin 2 → { p : NuCmpIdx // nuCmpLayer p.1 = 1 }
    | .inl 0 => ⟨⟨(0, .p0y), rfl⟩, rfl⟩ | .inl 1 => ⟨⟨(1, .p0y), rfl⟩, rfl⟩
    | .inr 0 => ⟨⟨(3, .p1), rfl⟩, rfl⟩ | .inr 1 => ⟨⟨(4, .p1), rfl⟩, rfl⟩
  let fwd : { p : NuCmpIdx // nuCmpLayer p.1 = 1 } → Fin 2 ⊕ Fin 2 := fun ⟨⟨⟨a, u⟩, _⟩, hl⟩ ↦
    match a, u with
    | 0, .p0y => .inl 0 | 1, .p0y => .inl 1
    | 3, .p1 => .inr 0 | 4, .p1 => .inr 1
    | _, _ => .inl 0
  let e : Fin 2 ⊕ Fin 2 ≃ { p : NuCmpIdx // nuCmpLayer p.1 = 1 } :=
    { toFun := bwd, invFun := fwd
      left_inv := fun x ↦ by
        rcases x with r | v
        · fin_cases r <;> rfl
        · fin_cases v <;> rfl
      right_inv := fun ⟨⟨⟨a, u⟩, hu⟩, hl⟩ ↦ by
        fin_cases a <;> cases u <;> simp [nuCmpLayer] at hl <;> rfl }
  have hPM := isAcyclic_pairMatch
    (reindex (push f (layerSlice (nuCmpTotal R withPin) (fun p ↦ nuCmpLayer p.1)
      (nuCmpTotal_layer_mono R withPin) 1)) e)
    (fun | 0 => -1 | 1 => 1)
    (fun r ↦ by fin_cases r <;> rfl)
    (fun r ↦ by fin_cases r <;> rfl)
    (fun r v ↦ by
      fin_cases r <;> fin_cases v <;>
        exact (congrArg f.toAlgebraHom (by
          change (0 : (p1Alg R withPin).A) + 0 = 0; exact add_zero 0)).trans f.toAlgebraHom.map_zero)
    (fun r v ↦ by
      fin_cases r <;> fin_cases v
      · exact (congrArg f.toAlgebraHom (by
          change (0 : pathAlgebra R (P1V withPin)) + -eP1 R 0 = -eP1 R 0; exact zero_add _)).trans
          ((f.toAlgebraHom.map_neg _).trans (neg_one_zsmul _).symm)
      · exact (congrArg f.toAlgebraHom (by
          change (0 : pathAlgebra R (P1V withPin)) + 0 = 0; exact add_zero _)).trans f.toAlgebraHom.map_zero
      · exact (congrArg f.toAlgebraHom (by
          change (0 : pathAlgebra R (P1V withPin)) + -0 = 0; simp)).trans f.toAlgebraHom.map_zero
      · exact (congrArg f.toAlgebraHom (by
          change (0 : pathAlgebra R (P1V withPin)) + eP1 R 0 = eP1 R 0; exact zero_add _)).trans
          (one_smul ℤ _).symm)
  exact isAcyclic_of_congr (fun _ ↦ by simp only [reindex, Equiv.apply_symm_apply]; rfl)
    (fun _ ↦ by simp only [reindex, Equiv.apply_symm_apply]; rfl)
    (fun _ _ ↦ by simp only [reindex, Equiv.apply_symm_apply]; rfl) (isAcyclic_reindex e.symm hPM)

set_option maxHeartbeats 1600000 in
private lemma nuCmpLayer2_acyc (withPin : Bool) :
    IsAcyclic (push (p1LocUHom R withPin)
      (layerSlice (nuCmpTotal R withPin) (fun p ↦ nuCmpLayer p.1)
        (nuCmpTotal_layer_mono R withPin) 2)) := by
  let f := p1LocUHom R withPin
  let sgn2 : Fin 3 → Fin 5 → ℤˣ
    | 0, 0 => -1 | _, _ => 1
  let tri1_0 : Data (p1LocU R withPin) (Fin 5) :=
    push f (@DrinfeldTest.toTwistCol R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) (p1TestTri1_0 R withPin))
  let block : Fin 3 → Data (p1LocU R withPin) (Fin 5) :=
    fun c ↦ changeSign tri1_0 (sgn2 c)
  have hblock : IsAcyclic (sigmaCol block) :=
    isAcyclic_sigmaCol fun c ↦ isAcyclic_changeSign (sgn2 c) (p1TestU_acyclic R withPin 5)
  let bwd : (Σ _ : Fin 3, Fin 5) → { p : NuCmpIdx // nuCmpLayer p.1 = 2 }
    | ⟨0, 0⟩ => ⟨⟨(0, .p0r), rfl⟩, rfl⟩ | ⟨0, 1⟩ => ⟨⟨(9, .r1), rfl⟩, rfl⟩
    | ⟨0, 2⟩ => ⟨⟨(9, .e1 0), rfl⟩, rfl⟩ | ⟨0, 3⟩ => ⟨⟨(9, .e1 1), rfl⟩, rfl⟩
    | ⟨0, 4⟩ => ⟨⟨(9, .e1 2), rfl⟩, rfl⟩
    | ⟨1, 0⟩ => ⟨⟨(1, .p0r), rfl⟩, rfl⟩ | ⟨1, 1⟩ => ⟨⟨(10, .r1), rfl⟩, rfl⟩
    | ⟨1, 2⟩ => ⟨⟨(10, .e1 0), rfl⟩, rfl⟩ | ⟨1, 3⟩ => ⟨⟨(10, .e1 1), rfl⟩, rfl⟩
    | ⟨1, 4⟩ => ⟨⟨(10, .e1 2), rfl⟩, rfl⟩
    | ⟨2, 0⟩ => ⟨⟨(2, .p0r), rfl⟩, rfl⟩ | ⟨2, 1⟩ => ⟨⟨(11, .r1), rfl⟩, rfl⟩
    | ⟨2, 2⟩ => ⟨⟨(11, .e1 0), rfl⟩, rfl⟩ | ⟨2, 3⟩ => ⟨⟨(11, .e1 1), rfl⟩, rfl⟩
    | ⟨2, 4⟩ => ⟨⟨(11, .e1 2), rfl⟩, rfl⟩
  have hbij : Function.Bijective bwd := by
    refine ⟨?_, ?_⟩
    · rintro ⟨a, i⟩ ⟨b, j⟩ h
      fin_cases a <;> fin_cases i <;> fin_cases b <;> fin_cases j <;> first | rfl | cases h
    · rintro ⟨⟨⟨a, u⟩, hu⟩, hl⟩
      fin_cases a <;> cases u with
      | e1 k => fin_cases k <;> (try simp [Rm1EIdx.vert, rel3SlotVert] at hu) <;>
          first | exact ⟨⟨0, 2⟩, rfl⟩ | exact ⟨⟨0, 3⟩, rfl⟩ | exact ⟨⟨0, 4⟩, rfl⟩
                | exact ⟨⟨1, 2⟩, rfl⟩ | exact ⟨⟨1, 3⟩, rfl⟩ | exact ⟨⟨1, 4⟩, rfl⟩
                | exact ⟨⟨2, 2⟩, rfl⟩ | exact ⟨⟨2, 3⟩, rfl⟩ | exact ⟨⟨2, 4⟩, rfl⟩
      | e0 k => fin_cases k <;> simp [nuCmpLayer] at hl
      | _ =>
        try simp [Rm1EIdx.vert, rel3SlotVert] at hu
        try simp [nuCmpLayer] at hl
        try
          first | exact ⟨⟨0, 0⟩, rfl⟩ | exact ⟨⟨0, 1⟩, rfl⟩ | exact ⟨⟨1, 0⟩, rfl⟩
                | exact ⟨⟨1, 1⟩, rfl⟩ | exact ⟨⟨2, 0⟩, rfl⟩ | exact ⟨⟨2, 1⟩, rfl⟩
  let e : (Σ _ : Fin 3, Fin 5) ≃ { p : NuCmpIdx // nuCmpLayer p.1 = 2 } := Equiv.ofBijective bwd hbij
  have hf0 : f.toAlgebraHom (0 : pathAlgebra R (P1V withPin)) = 0 := f.toAlgebraHom.map_zero
  have hf0_A : f.toAlgebraHom (0 : (p1Alg R withPin).A) = 0 := f.toAlgebraHom.map_zero
  have hsm0_A : ∀ (z : ℤ), z • (0 : (p1Alg R withPin).A) = 0 := fun _ ↦ smul_zero _
  have ha0_A : (0 : (p1Alg R withPin).A) + 0 = 0 := add_zero _
  have hza_A : ∀ x : (p1Alg R withPin).A, 0 + x = x := zero_add
  have haz_A : ∀ x : (p1Alg R withPin).A, x + 0 = x := add_zero
  have hf_neg : ∀ x : pathAlgebra R (P1V withPin), -f.toAlgebraHom x = f.toAlgebraHom (-x) :=
    fun x ↦ (f.toAlgebraHom.map_neg x).symm
  have hre : IsAcyclic (reindex (push f (layerSlice (nuCmpTotal R withPin)
      (fun p ↦ nuCmpLayer p.1) (nuCmpTotal_layer_mono R withPin) 2)) e) := by
    have hsm0 : ∀ (z : ℤ), z • (0 : pathAlgebra R (P1V withPin)) = 0 := fun _ ↦ smul_zero _
    have ha0 : (0 : pathAlgebra R (P1V withPin)) + 0 = 0 := add_zero _
    have ha0_A : (0 : (p1Alg R withPin).A) + 0 = 0 := add_zero _
    have hsm0_A : ∀ (z : ℤ), z • (0 : (p1Alg R withPin).A) = 0 := fun _ ↦ smul_zero _
    have hza_A : ∀ x : (p1Alg R withPin).A, 0 + x = x := zero_add
    have haz_A : ∀ x : (p1Alg R withPin).A, x + 0 = x := add_zero
    have hf0_A : f.toAlgebraHom (0 : (p1Alg R withPin).A) = 0 := f.toAlgebraHom.map_zero
    have hf_add_A : ∀ x y : (p1Alg R withPin).A, f.toAlgebraHom (x + y) = f.toAlgebraHom x + f.toAlgebraHom y := f.toAlgebraHom.map_add
    have hf_zsmul_A : ∀ (z : ℤ) (x : (p1Alg R withPin).A), f.toAlgebraHom (z • x) = z • f.toAlgebraHom x := fun z x ↦ map_zsmul f.toAlgebraHom z x
    have hf_neg_A : ∀ x : (p1Alg R withPin).A, f.toAlgebraHom (-x) = -f.toAlgebraHom x := f.toAlgebraHom.map_neg
    have h1s_A : ∀ x : (p1Alg R withPin).A, (1 : ℤ) • x = x := one_smul ℤ
    have hns_A : ∀ x : (p1Alg R withPin).A, (-1 : ℤ) • x = -x := neg_one_zsmul
    have hnn_A : ∀ x : (p1Alg R withPin).A, -(-x) = x := neg_neg
    have hnz_A : -(0 : (p1Alg R withPin).A) = 0 := neg_zero
    have hneg_add0_A : ∀ x : (p1Alg R withPin).A, (-1 : ℤ) • x + 0 = -x := fun x ↦ by rw [hns_A, haz_A]
    have h1_add0_A : ∀ x : (p1Alg R withPin).A, (1 : ℤ) • x + 0 = x := fun x ↦ by rw [h1s_A, haz_A]
    have hnn_add0_A : ∀ x : (p1Alg R withPin).A, (-1 : ℤ) • (-x) + 0 = x := fun x ↦ by rw [hns_A, hnn_A, haz_A]
    refine isAcyclic_of_congr
      (fun ⟨a, i⟩ ↦ by fin_cases a <;> fin_cases i <;> rfl)
      (fun ⟨a, i⟩ ↦ by fin_cases a <;> fin_cases i <;> rfl)
      (fun ⟨a, i⟩ ⟨b, j⟩ ↦ ?_) hblock
    by_cases hab : a = b
    · subst hab
      fin_cases a <;> fin_cases i <;> fin_cases j <;>
        (dsimp only [sigmaCol, block, changeSign, tri1_0, DrinfeldTest.toTwistCol, p1TestTri1_0,
           mkP1Test, push, reindex, layerSlice, nuCmpTotal,
           induceSlot, sgn2, e, Equiv.ofBijective_apply, bwd];
         simp only [↓reduceDIte, ↓reduceIte, nuCmpSlotData, nuCmpSlotMat, eVal_neg, eVal_zero,
           Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
           show (9 : Fin 12).1 = 9 from rfl, show (10 : Fin 12).1 = 10 from rfl,
           show (11 : Fin 12).1 = 11 from rfl, reduceCtorEq, Fin.reduceEq,
           rm1EH0, eVal_mkEMat, rm1EH0Val];
         simp only [rm1EDelta, rm1EData, rel3SlotDeg, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
           Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceCastSucc,
           reduceCtorEq, Fin.reduceEq,
           mul_one, one_mul, neg_mul, mul_neg, neg_neg, zero_mul, mul_zero, add_zero, zero_add,
           Units.val_one, Units.val_neg, Int.negOnePow_zero, Int.negOnePow_one, Int.negOnePow_neg,
           one_smul, neg_one_zsmul, smul_zero, hsm0_A, hza_A, haz_A, ha0_A, ha0,
           h1s_A, hns_A, hnn_A, hnz_A, hneg_add0_A, h1_add0_A,
           show ((2 : ℤ).negOnePow : ℤ) = 1 by decide, neg_zero, hf0, hf0_A, hf_neg];
         first
           | rfl
           | exact hf0.symm
           | exact hf0_A.symm
           | exact (hf0_A.symm.trans (congrArg f.toAlgebraHom (show (0 : (p1Alg R withPin).A) = 0 + 0 by simp)))
           | exact (hf0_A.symm.trans (congrArg f.toAlgebraHom (show (0 : (p1Alg R withPin).A) = (1 : ℤ) • 0 + 0 by simp)))
           | exact (hf0_A.symm.trans (congrArg f.toAlgebraHom (show (0 : (p1Alg R withPin).A) = (-1 : ℤ) • 0 + 0 by simp)))
           | exact (hf0_A.symm.trans (congrArg f.toAlgebraHom (show (0 : (p1Alg R withPin).A) = -0 + 0 by simp)))
           | exact (congrArg f.toAlgebraHom (h1_add0_A _).symm)
           | exact (congrArg f.toAlgebraHom (hneg_add0_A _).symm)
           | exact (congrArg f.toAlgebraHom (hnn_add0_A _).symm)
           | exact (congrArg f.toAlgebraHom (hza_A _).symm)
           | exact (congrArg f.toAlgebraHom (haz_A _).symm)
           | (try rw [hf_add_A]; try rw [hf_zsmul_A]; try rw [hf_neg_A]; try erw [hf_add_A]; try erw [hf_zsmul_A]; try erw [hf_neg_A];
              try erw [hf0]; try erw [hf0_A]; try erw [hf0]; try erw [hf0_A];
              try simp only [one_smul, neg_one_zsmul, smul_zero, add_zero, zero_add, neg_neg, neg_zero]
              try erw [add_zero]; try erw [zero_add]; try erw [one_smul]; try erw [neg_one_zsmul]; try erw [neg_neg]
              rfl))
    · rw [show (sigmaCol block).δ ⟨a, i⟩ ⟨b, j⟩ = 0 from dite_eq_right hab]; symm
      have hne : (bwd ⟨a, i⟩).1.1.1 ≠ (bwd ⟨b, j⟩).1.1.1 := by
        fin_cases a <;> fin_cases b <;> (try exact absurd rfl hab) <;> fin_cases i <;> fin_cases j <;> decide
      have hm : nuCmpSlotMat (withPin := withPin) R (bwd ⟨a, i⟩).1.1.1 (bwd ⟨b, j⟩).1.1.1 = 0 := by
        fin_cases a <;> fin_cases b <;> (try exact absurd rfl hab) <;> fin_cases i <;> fin_cases j <;> rfl
      have h0 : (nuCmpTotal R withPin).δ (bwd ⟨a, i⟩).1 (bwd ⟨b, j⟩).1 = 0 := by
        change (if (bwd ⟨a, i⟩).1.1.1 = (bwd ⟨b, j⟩).1.1.1 then
          ((rel3SlotDeg (bwd ⟨a, i⟩).1.1.1).negOnePow : ℤ) • (rm1EData R withPin).δ (bwd ⟨a, i⟩).1.1.2 (bwd ⟨b, j⟩).1.1.2 else 0) +
          TwistEnd.val (rm1EData R withPin) (nuCmpSlotMat R (bwd ⟨a, i⟩).1.1.1 (bwd ⟨b, j⟩).1.1.1) (bwd ⟨a, i⟩).1.1.2 (bwd ⟨b, j⟩).1.1.2 = 0
        rw [ite_eq_right hne, hm]; exact ha0_A
      exact (congrArg f.toAlgebraHom h0).trans hf0_A
  exact isAcyclic_of_congr (fun _ ↦ by simp only [reindex, Equiv.apply_symm_apply]; rfl)
    (fun _ ↦ by simp only [reindex, Equiv.apply_symm_apply]; rfl)
    (fun _ _ ↦ by simp only [reindex, Equiv.apply_symm_apply]; rfl) (isAcyclic_reindex e.symm hre)

/-- `nuCmpTotal` is acyclic over `p1LocU R withPin`. -/
theorem nuCmpTotal_isAcyclic (withPin : Bool) :
    IsAcyclic (push (p1LocUHom R withPin) (nuCmpTotal R withPin)) := by
  let f := p1LocUHom R withPin
  have hmono : ∀ j i : NuCmpIdx, nuCmpLayer i.1 < nuCmpLayer j.1 →
      (push f (nuCmpTotal R withPin)).δ j i = 0 := fun j i h ↦
    (congrArg f.toAlgebraHom (nuCmpTotal_layer_mono R withPin j i h)).trans f.toAlgebraHom.map_zero
  refine isAcyclic_of_layers (push f (nuCmpTotal R withPin)) (fun p ↦ nuCmpLayer p.1) hmono fun c ↦ ?_
  fin_cases c
  · exact isAcyclic_of_congr (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (nuCmpLayer0_acyc R withPin)
  · exact isAcyclic_of_congr (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (nuCmpLayer1_acyc R withPin)
  · exact isAcyclic_of_congr (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (nuCmpLayer2_acyc R withPin)

end Acyclicity

section SolveRm1

variable (R : Type) [CommRing R]

private def e0Idx (i : Fin 8) : NuCmpIdx :=
  ⟨(⟨5 + i.1 / 2, by omega⟩, .e0 ⟨i.1 % 2, by omega⟩), by fin_cases i <;> rfl⟩

private def e1Idx (l : Fin 9) : NuCmpIdx :=
  ⟨(⟨9 + l.1 / 3, by omega⟩, .e1 ⟨l.1 % 3, by omega⟩), by fin_cases l <;> rfl⟩

def r0y8 : NuCmpIdx := ⟨(8, .r0y), rfl⟩
def r0r8 : NuCmpIdx := ⟨(8, .r0r), rfl⟩

private lemma exists_e1Idx (a : Fin 12) (k : Fin 3) (hu : (Rm1EIdx.e1 k).vert = rel3SlotVert a) :
    ∃ l : Fin 9, (⟨(a, .e1 k), hu⟩ : NuCmpIdx) = e1Idx l := by
  fin_cases a <;> (try simp [Rm1EIdx.vert, rel3SlotVert] at hu) <;> fin_cases k
  all_goals first
    | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩
    | exact ⟨5, rfl⟩ | exact ⟨6, rfl⟩ | exact ⟨7, rfl⟩ | exact ⟨8, rfl⟩

private lemma exists_e0Idx (a : Fin 12) (k : Fin 2) (hu : (Rm1EIdx.e0 k).vert = rel3SlotVert a) :
    ∃ i : Fin 8, (⟨(a, .e0 k), hu⟩ : NuCmpIdx) = e0Idx i := by
  fin_cases a <;> (try simp [Rm1EIdx.vert, rel3SlotVert] at hu) <;> fin_cases k
  all_goals first
    | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
    | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩ | exact ⟨6, rfl⟩ | exact ⟨7, rfl⟩

set_option maxHeartbeats 800000 in
private lemma nuCmpTotal_δ_e0_e1 {withPin : Bool} (i : Fin 8) (l : Fin 9) :
    (nuCmpTotal R withPin).δ (e0Idx i) (e1Idx l) =
      kronO2E2InfMat ⟨i.1, by omega⟩ l • (eP1 (withPin := withPin) R 4) := by
  have hne : (e0Idx i).1.1 ≠ (e1Idx l).1.1 := by fin_cases i <;> fin_cases l <;> decide
  have hstep : (nuCmpTotal R withPin).δ (e0Idx i) (e1Idx l) =
      eVal (withPin := withPin) R (nuCmpSlotMat R (e0Idx i).1.1 (e1Idx l).1.1) (e0Idx i).1.2 (e1Idx l).1.2 := by
    change (if (e0Idx i).1.1 = (e1Idx l).1.1 then _ else 0) + _ = _
    rw [ite_eq_right hne]; exact zero_add (M := (p1Alg R withPin).A) _
  rw [hstep]
  have hval : ∀ (a : Fin 4) (b : Fin 3) (k₀ : Fin 2) (k₁ : Fin 3),
      eVal (withPin := withPin) R (nuCmpSlotMat R ⟨5 + a.1, by omega⟩ ⟨9 + b.1, by omega⟩) (.e0 k₀) (.e1 k₁) =
        kronO2E2InfMat ⟨2 * a.1 + k₀.1, by omega⟩ ⟨3 * b.1 + k₁.1, by omega⟩ • eP1 R 4 := by
    intro a b k₀ k₁
    fin_cases a <;> fin_cases b <;> fin_cases k₀ <;> fin_cases k₁ <;>
      simp [nuCmpSlotMat, rm1EXR, rm1EYR, eVal_mkEMat, eVal_zero, eVal_neg, rm1EXRVal, rm1EYRVal, kronO2E2InfMat]
  have h1 : (⟨2 * (i.1 / 2) + i.1 % 2, by omega⟩ : Fin 9) = ⟨i.1, by omega⟩ := Fin.ext (by dsimp; omega)
  have h2 : (⟨3 * (l.1 / 3) + l.1 % 3, by omega⟩ : Fin 9) = l := Fin.ext (by dsimp; omega)
  have hv := hval ⟨i.1 / 2, by omega⟩ ⟨l.1 / 3, by omega⟩ ⟨i.1 % 2, by omega⟩ ⟨l.1 % 3, by omega⟩
  rw [h1, h2] at hv
  exact hv

lemma nuCmpTotal_δ_e_zero {withPin : Bool} (p q : NuCmpIdx)
    (hp : p.1.2.isE = true) (hq : q.1.2.isE = false) :
    (nuCmpTotal R withPin).δ p q = 0 := by
  rcases p with ⟨⟨a, u⟩, hu⟩; rcases q with ⟨⟨b, v⟩, hv⟩
  change (if a = b then ((rel3SlotDeg a).negOnePow : ℤ) • rm1EDelta R withPin u v else 0) +
    eVal (withPin := withPin) R (nuCmpSlotMat R a b) u v = 0
  have hd : rm1EDelta R withPin u v = 0 := by
    cases u <;> first | rfl | (simp [Rm1EIdx.isE] at hp)
  have hm : eVal (withPin := withPin) R (nuCmpSlotMat R a b) u v = 0 := by
    have hcut := (nuCmpSlotData R withPin).cut a b u v
    cases u with
    | e0 k₀ =>
      have ha5 : 5 ≤ a.1 ∧ a.1 ≤ 8 := by fin_cases a <;> first | (dsimp; decide) | simp [Rm1EIdx.vert, rel3SlotVert] at hu
      cases v with
      | r1 =>
        unfold nuCmpSlotMat; split
        case h_20 => rfl
        all_goals
          first | omega | simp only [eVal_neg, rm1EXR, rm1EYR, eVal_mkEMat, rm1EXRVal, rm1EYRVal, neg_zero]
      | e0 _ | e1 _ => simp [Rm1EIdx.isE] at hq
      | p0x | p0y | p0r | p1 | r0x | r0y | r0r =>
        have hb9 : b.1 < 9 := by
          by_contra hge
          have h3 : rel3SlotVert b = 3 := by fin_cases b <;> first | (dsimp at hge; omega) | rfl
          rw [h3] at hv; simp [Rm1EIdx.vert] at hv
        unfold nuCmpSlotMat; split <;> first | rfl | omega
    | e1 _ =>
      have ha9 : 9 ≤ a.1 := by fin_cases a <;> first | (dsimp; decide) | simp [Rm1EIdx.vert, rel3SlotVert] at hu
      unfold nuCmpSlotMat; split <;> first | rfl | omega
    | _ => simp [Rm1EIdx.isE] at hp
  rw [hd, smul_zero, ite_self, hm]; exact add_zero (M := (p1Alg R withPin).A) 0

private lemma nuCmpTotal_δ_e1_all_zero {withPin : Bool} (l : Fin 9) (q : NuCmpIdx) :
    (nuCmpTotal R withPin).δ (e1Idx l) q = 0 := by
  rcases q with ⟨⟨b, v⟩, hv⟩
  have ha : 9 ≤ (e1Idx l).1.1.1 := by fin_cases l <;> decide
  have hm : nuCmpSlotMat (withPin := withPin) R (e1Idx l).1.1 b = 0 := by
    unfold nuCmpSlotMat; split <;> first | rfl | omega
  have hd : (rm1EData R withPin).δ (e1Idx l).1.2 v = 0 := by fin_cases l <;> rfl
  change (if (e1Idx l).1.1 = b then ((rel3SlotDeg (e1Idx l).1.1).negOnePow : ℤ) • (rm1EData R withPin).δ (e1Idx l).1.2 v else 0) +
    TwistEnd.val (rm1EData R withPin) (nuCmpSlotMat R (e1Idx l).1.1 b) (e1Idx l).1.2 v = 0
  rw [hd, smul_zero, ite_self, hm]; exact add_zero (M := (p1Alg R withPin).A) 0

/-- The row of `nuCmpTotal` at `r0y8`. -/
private lemma nuCmp_row_r0y8 {withPin : Bool}
    (y : (module (push (p1LocUHom R withPin) (nuCmpTotal R withPin))).M) :
    ∑ q : NuCmpIdx, (push (p1LocUHom R withPin) (nuCmpTotal R withPin)).δ r0y8 q *
        ent (push (p1LocUHom R withPin) (nuCmpTotal R withPin)) y q =
      (p1LocUHom R withPin).toAlgebraHom (xR R) *
          ent (push (p1LocUHom R withPin) (nuCmpTotal R withPin)) y r0r8 +
        (p1LocUHom R withPin).toAlgebraHom (acR R 4) *
          ent (push (p1LocUHom R withPin) (nuCmpTotal R withPin)) y (e1Idx 8) := by
  let f := p1LocUHom R withPin
  let T := push f (nuCmpTotal R withPin)
  have hf0_A : f.toAlgebraHom (0 : (p1Alg R withPin).A) = 0 := f.toAlgebraHom.map_zero
  change ∑ q : NuCmpIdx, T.δ r0y8 q * ent T y q =
    f.toAlgebraHom (xR R) * ent T y r0r8 + f.toAlgebraHom (acR R 4) * ent T y (e1Idx 8)
  rw [Finset.sum_eq_add r0r8 (e1Idx 8) (by dsimp [Rm1EIdx.vert]; decide)
    (fun q _ h12 ↦ by
      rcases h12 with ⟨h1, h2⟩
      rcases q with ⟨⟨b, v⟩, hv⟩
      have h0 : (nuCmpTotal R withPin).δ r0y8 ⟨(b, v), hv⟩ = 0 := by
        by_cases hb8 : b = 8
        · subst hb8
          have : v ≠ .r0r := fun hv' ↦ h1 (Subtype.ext (Prod.ext rfl hv'))
          cases v with
          | r0r => exact absurd rfl this
          | r0x | r0y | e0 _ =>
            change ((rel3SlotDeg 8).negOnePow : ℤ) • (0 : (p1Alg R withPin).A) + 0 = 0
            rw [smul_zero, add_zero]
          | _ => simp [Rm1EIdx.vert, rel3SlotVert] at hv
        · by_cases hb11 : b = 11
          · subst hb11
            have : v ≠ .e1 2 := fun hv' ↦ h2 (Subtype.ext (Prod.ext rfl hv'))
            cases v with
            | e1 k => fin_cases k <;> first | exact absurd rfl this | exact (show (0 : (p1Alg R withPin).A) + 0 = 0 from add_zero 0)
            | r1 => exact (show (0 : (p1Alg R withPin).A) + 0 = 0 from add_zero 0)
            | _ => simp [Rm1EIdx.vert, rel3SlotVert] at hv
          · have hm : nuCmpSlotMat (withPin := withPin) R 8 b = 0 := by
              have hne11 : b.1 ≠ 11 := fun h ↦ hb11 (Fin.ext h)
              unfold nuCmpSlotMat; split <;> first | rfl | omega
            change (if (8 : Fin 12) = b then _ else 0) + TwistEnd.val (rm1EData R withPin) (nuCmpSlotMat R 8 b) .r0y v = 0
            rw [ite_eq_right (Ne.symm hb8), hm]; exact add_zero (M := (p1Alg R withPin).A) 0
      change f.toAlgebraHom ((nuCmpTotal R withPin).δ r0y8 ⟨(b, v), hv⟩) * _ = 0
      rw [h0, hf0_A, zero_mul])
    (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
  have hδ1 : (nuCmpTotal R withPin).δ r0y8 r0r8 = xR R := by
    have : ((-1 : ℤ) • (-xR (withPin := withPin) R)) + 0 = xR R := by
      rw [neg_one_zsmul, neg_neg, add_zero]
    exact this
  have hδ2 : (nuCmpTotal R withPin).δ r0y8 (e1Idx 8) = acR R 4 := by
    exact zero_add (acR (withPin := withPin) R 4)
  change f.toAlgebraHom _ * _ + f.toAlgebraHom _ * _ = _
  rw [hδ1, hδ2]

/-- The row of `nuCmpTotal` at `r0r8`. -/
private lemma nuCmp_row_r0r8 {withPin : Bool}
    (y : (module (push (p1LocUHom R withPin) (nuCmpTotal R withPin))).M) :
    ∑ q : NuCmpIdx, (push (p1LocUHom R withPin) (nuCmpTotal R withPin)).δ r0r8 q *
        ent (push (p1LocUHom R withPin) (nuCmpTotal R withPin)) y q =
      (p1LocUHom R withPin).toAlgebraHom (ac R 3) *
        ent (push (p1LocUHom R withPin) (nuCmpTotal R withPin)) y (e1Idx 8) := by
  let f := p1LocUHom R withPin
  let T := push f (nuCmpTotal R withPin)
  have hf0_A : f.toAlgebraHom (0 : (p1Alg R withPin).A) = 0 := f.toAlgebraHom.map_zero
  change ∑ q : NuCmpIdx, T.δ r0r8 q * ent T y q = f.toAlgebraHom (ac R 3) * ent T y (e1Idx 8)
  rw [Finset.sum_eq_single (e1Idx 8)
    (fun q _ h1 ↦ by
      rcases q with ⟨⟨b, v⟩, hv⟩
      have h0 : (nuCmpTotal R withPin).δ r0r8 ⟨(b, v), hv⟩ = 0 := by
        by_cases hb8 : b = 8
        · subst hb8; change ((rel3SlotDeg 8).negOnePow : ℤ) • (0 : (p1Alg R withPin).A) + 0 = 0
          rw [smul_zero, add_zero]
        · by_cases hb11 : b = 11
          · subst hb11
            have : v ≠ .e1 2 := fun hv' ↦ h1 (Subtype.ext (Prod.ext rfl hv'))
            cases v with
            | e1 k => fin_cases k <;> first | exact absurd rfl this | exact (show (0 : (p1Alg R withPin).A) + 0 = 0 from add_zero 0)
            | r1 => exact (show (0 : (p1Alg R withPin).A) + 0 = 0 from add_zero 0)
            | _ => simp [Rm1EIdx.vert, rel3SlotVert] at hv
          · have hm : nuCmpSlotMat (withPin := withPin) R 8 b = 0 := by
              have hne11 : b.1 ≠ 11 := fun h ↦ hb11 (Fin.ext h)
              unfold nuCmpSlotMat; split <;> first | rfl | omega
            change (if (8 : Fin 12) = b then _ else 0) + TwistEnd.val (rm1EData R withPin) (nuCmpSlotMat R 8 b) .r0r v = 0
            rw [ite_eq_right (Ne.symm hb8), hm]; exact add_zero (M := (p1Alg R withPin).A) 0
      change f.toAlgebraHom _ * _ = 0; rw [h0, hf0_A, zero_mul]) (by simp)]
  have hδ : (nuCmpTotal R withPin).δ r0r8 (e1Idx 8) = ac R 3 :=
    zero_add (ac (withPin := withPin) R 3)
  change f.toAlgebraHom _ * _ = _; rw [hδ]

set_option maxHeartbeats 1600000 in
/-- Solve `d y = z` in `nuCmpTotal` over `p1LocU R withPin` with `y` vanishing identically on all
`E(1)` coordinates, using `isAcyclic_kInf` and `kronO2E2InfInv`. At `∞` the solution is normalized: its two
entries `r0y8, r0r8` are the multiples of one nullhomotopy `κ` of `w`. -/
theorem exists_rm1_solution_of_cocycle (withPin : Bool)
    (z : (module (push (p1LocUHom R withPin) (nuCmpTotal R withPin))).M)
    (hz_mem : z ∈ (module (push (p1LocUHom R withPin) (nuCmpTotal R withPin))).grading 0)
    (hdz : (module (push (p1LocUHom R withPin) (nuCmpTotal R withPin))).d z = 0)
    (hzE : ∀ p : NuCmpIdx, p.1.2.isE = true →
      ent (push (p1LocUHom R withPin) (nuCmpTotal R withPin)) z p = 0)
    (w : (p1LocU R withPin).A)
    (hw_mem : w ∈ (p1LocU R withPin).grading 0)
    (hw_left : (p1LocUHom R withPin).toAlgebraHom (eP1 R 4) * w = w)
    (hdw : (p1LocU R withPin).d w = 0)
    (hz_r0y : ent (push (p1LocUHom R withPin) (nuCmpTotal R withPin)) z r0y8 =
      (p1LocUHom R withPin).toAlgebraHom (abR R 3) * w)
    (hz_r0r : ent (push (p1LocUHom R withPin) (nuCmpTotal R withPin)) z r0r8 =
      (p1LocUHom R withPin).toAlgebraHom (ab R 2) * w) :
    ∃ y : (module (push (p1LocUHom R withPin) (nuCmpTotal R withPin))).M,
      y ∈ (module (push (p1LocUHom R withPin) (nuCmpTotal R withPin))).grading (-1) ∧
      (module (push (p1LocUHom R withPin) (nuCmpTotal R withPin))).d y = z ∧
      (∀ p : NuCmpIdx, p.1.2.isE = true →
        ent (push (p1LocUHom R withPin) (nuCmpTotal R withPin)) y p = 0) ∧
      ∃ κ ∈ (p1LocU R withPin).grading (-1),
        (p1LocUHom R withPin).toAlgebraHom (eP1 R 4) * κ = κ ∧ (p1LocU R withPin).d κ = w ∧
        ent (push (p1LocUHom R withPin) (nuCmpTotal R withPin)) y r0y8 =
          (p1LocUHom R withPin).toAlgebraHom (abR R 3) * κ ∧
        ent (push (p1LocUHom R withPin) (nuCmpTotal R withPin)) y r0r8 =
          (p1LocUHom R withPin).toAlgebraHom (ab R 2) * κ := by
  let f := p1LocUHom R withPin
  let U := p1LocU R withPin
  let T := push f (nuCmpTotal R withPin)
  obtain ⟨y₀, hy₀_mem, hdy₀⟩ := DifferentialGradedModule.exists_d_eq_of_acyclic (nuCmpTotal_isAcyclic R withPin) (-1) z
    (by rwa [show (-1 : ℤ) + 1 = 0 by ring]) hdz
  have hf0_A : f.toAlgebraHom (0 : (p1Alg R withPin).A) = 0 := f.toAlgebraHom.map_zero
  have hf_neg_A : ∀ x : (p1Alg R withPin).A, f.toAlgebraHom (-x) = -f.toAlgebraHom x := f.toAlgebraHom.map_neg
  have hf_zsmul_A : ∀ (z : ℤ) (x : pathAlgebra R (P1V withPin)),
      f.toAlgebraHom (z • x) = z • f.toAlgebraHom x := fun z x ↦ map_zsmul f.toAlgebraHom z x
  let yE1 : Fin 9 → U.A := fun l ↦ ent T y₀ (e1Idx l)
  let yE0 : Fin 8 → U.A := fun i ↦ ent T y₀ (e0Idx i)
  have hyE1_d : ∀ l : Fin 9, U.d (yE1 l) = 0 := fun l ↦ by
    have h := congrArg (ent T · (e1Idx l)) hdy₀
    rw [ent_d, hzE (e1Idx l) (by fin_cases l <;> rfl)] at h
    have hs : ∑ q : NuCmpIdx, T.δ (e1Idx l) q * ent T y₀ q = 0 :=
      Finset.sum_eq_zero fun q _ ↦ by
        change f.toAlgebraHom ((nuCmpTotal R withPin).δ (e1Idx l) q) * _ = 0
        rw [nuCmpTotal_δ_e1_all_zero, hf0_A, zero_mul]
    rw [hs, zero_add] at h
    have hsgn : (sgn T (e1Idx l) : ℤ) = -1 := by fin_cases l <;> rfl
    rw [hsgn, neg_one_zsmul, neg_eq_zero] at h
    exact h
  have hyE0_d : ∀ i : Fin 8, U.d (-yE0 i) = ∑ l : Fin 9, kronO2E2InfMat ⟨i.1, by omega⟩ l • yE1 l := fun i ↦ by
    have h := congrArg (ent T · (e0Idx i)) hdy₀
    rw [ent_d, hzE (e0Idx i) (by fin_cases i <;> rfl)] at h
    have hs : ∑ q : NuCmpIdx, T.δ (e0Idx i) q * ent T y₀ q =
        ∑ l : Fin 9, kronO2E2InfMat ⟨i.1, by omega⟩ l • yE1 l := by
      have hsplit : ∑ q : NuCmpIdx, T.δ (e0Idx i) q * ent T y₀ q =
          ∑ l : Fin 9, T.δ (e0Idx i) (e1Idx l) * ent T y₀ (e1Idx l) := by
        symm
        refine Finset.sum_bij_ne_zero (fun l _ _ ↦ e1Idx l) (fun _ _ _ ↦ Finset.mem_univ _)
          (fun l₁ _ _ l₂ _ _ h ↦ by fin_cases l₁ <;> fin_cases l₂ <;> first | rfl | cases h) ?_ (fun _ _ _ ↦ rfl)
        intro q _ hq
        rcases q with ⟨⟨b, v⟩, hv⟩
        cases v with
        | e1 k =>
          obtain ⟨l, hl⟩ := exists_e1Idx b k hv
          exact ⟨l, Finset.mem_univ _, by rwa [hl.symm], hl.symm⟩
        | e0 k =>
          exfalso; apply hq
          have ha5 : 5 ≤ (e0Idx i).1.1.1 ∧ (e0Idx i).1.1.1 ≤ 8 := by fin_cases i <;> decide
          have hb8 : 5 ≤ b.1 ∧ b.1 ≤ 8 := by fin_cases b <;> first | (dsimp; decide) | simp [Rm1EIdx.vert, rel3SlotVert] at hv
          have hm : nuCmpSlotMat (withPin := withPin) R (e0Idx i).1.1 b = 0 := by unfold nuCmpSlotMat; split <;> first | rfl | omega
          have hd : (rm1EData R withPin).δ (e0Idx i).1.2 (.e0 k) = 0 := by fin_cases i <;> rfl
          have h0 : (nuCmpTotal R withPin).δ (e0Idx i) ⟨(b, .e0 k), hv⟩ = 0 := by
            change (if _ = _ then _ • (rm1EData R withPin).δ _ _ else 0) + TwistEnd.val _ (nuCmpSlotMat R _ _) _ _ = 0
            rw [hd, smul_zero, ite_self, hm]; exact add_zero (M := (p1Alg R withPin).A) 0
          change f.toAlgebraHom _ * _ = 0; rw [h0, hf0_A, zero_mul]
        | _ =>
          exfalso; apply hq
          change f.toAlgebraHom ((nuCmpTotal R withPin).δ (e0Idx i) ⟨(b, _), hv⟩) * _ = 0
          rw [nuCmpTotal_δ_e_zero R (e0Idx i) ⟨(b, _), hv⟩ (by fin_cases i <;> rfl) rfl, hf0_A, zero_mul]
      rw [hsplit]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      change f.toAlgebraHom ((nuCmpTotal R withPin).δ (e0Idx i) (e1Idx l)) * yE1 l = _
      rw [nuCmpTotal_δ_e0_e1, hf_zsmul_A, smul_mul_assoc]
      have hfe : f.toAlgebraHom (eP1 R 4) * yE1 l = yE1 l := by
        have := f_ent T y₀ (e1Idx l); fin_cases l <;> exact this
      rw [hfe]
    rw [hs] at h
    have hsgn : (sgn T (e0Idx i) : ℤ) = 1 := by fin_cases i <;> rfl
    rw [hsgn, one_smul] at h
    rw [map_neg]
    exact neg_eq_iff_eq_neg.mpr (eq_neg_of_add_eq_zero_right h)
  -- Kill `yE1 8` via `isAcyclic_kInf`.
  let K := push f (kInf R withPin)
  let cVal : Fin 4 → U.A
    | 0 => -ent T y₀ r0y8
    | 1 => -ent T y₀ r0r8
    | 2 => -w
    | 3 => yE1 8
  have hc_left : ∀ p : Fin 4, K.f p * cVal p = cVal p := fun p ↦ by
    fin_cases p
    · rw [mul_neg]; exact congrArg Neg.neg (f_ent T y₀ r0y8)
    · rw [mul_neg]; exact congrArg Neg.neg (f_ent T y₀ r0r8)
    · rw [mul_neg]; exact congrArg Neg.neg hw_left
    · exact f_ent T y₀ (e1Idx 8)
  let cK : (module K).M := (⟨cVal, hc_left⟩ : sub K)
  have hcK_mem : cK ∈ (module K).grading ((-3 : ℤ) + 1) := fun p ↦ by
    fin_cases p
    · exact Submodule.neg_mem _ ((mem_grading_iff T).mp hy₀_mem r0y8)
    · exact Submodule.neg_mem _ ((mem_grading_iff T).mp hy₀_mem r0r8)
    · exact Submodule.neg_mem _ hw_mem
    · exact (mem_grading_iff T).mp hy₀_mem (e1Idx 8)
  have hdcK : (module K).d cK = 0 := by
    refine ent_ext K (funext fun p ↦ ?_)
    rw [ent_d, Fin.sum_univ_four]
    fin_cases p
    · have hy := congrArg (ent T · r0y8) hdy₀
      rw [ent_d, hz_r0y] at hy
      have hs := nuCmp_row_r0y8 R y₀
      rw [hs, show (sgn T r0y8 : ℤ) = -1 from rfl, neg_one_zsmul] at hy
      have hf_negx : f.toAlgebraHom (-xR (withPin := withPin) R) = -f.toAlgebraHom (xR R) :=
        f.toAlgebraHom.map_neg (xR R : (p1Alg R withPin).A)
      change f.toAlgebraHom (0 : (p1Alg R withPin).A) * _ + f.toAlgebraHom (-xR (withPin := withPin) R) * (-ent T y₀ r0r8) +
        f.toAlgebraHom (abR R 3) * (-w) + f.toAlgebraHom (acR R 4) * yE1 8 +
        (1 : ℤ) • U.d (-ent T y₀ r0y8) = 0
      change f.toAlgebraHom (xR R) * ent T y₀ r0r8 + f.toAlgebraHom (acR R 4) * yE1 8 + -U.d (ent T y₀ r0y8) =
        f.toAlgebraHom (abR R 3) * w at hy
      simp only [hf0_A, zero_mul, zero_add, add_zero, hf_negx, neg_mul, mul_neg,
        neg_neg, one_smul, map_neg, ← hy]; abel
    · have hy := congrArg (ent T · r0r8) hdy₀
      rw [ent_d, hz_r0r] at hy
      have hs := nuCmp_row_r0r8 R y₀
      rw [hs, show (sgn T r0r8 : ℤ) = 1 from rfl, one_smul] at hy
      change f.toAlgebraHom (0 : (p1Alg R withPin).A) * _ + f.toAlgebraHom (0 : (p1Alg R withPin).A) * _ + f.toAlgebraHom (ab R 2) * (-w) +
        f.toAlgebraHom (ac R 3) * yE1 8 + (-1 : ℤ) • U.d (-ent T y₀ r0r8) = 0
      change f.toAlgebraHom (ac R 3) * yE1 8 + U.d (ent T y₀ r0r8) = f.toAlgebraHom (ab R 2) * w at hy
      simp only [hf0_A, zero_mul, zero_add, add_zero, mul_neg, map_neg, neg_one_zsmul, neg_neg, ← hy]; abel
    · change f.toAlgebraHom (0 : (p1Alg R withPin).A) * _ + f.toAlgebraHom (0 : (p1Alg R withPin).A) * _ +
        f.toAlgebraHom (0 : (p1Alg R withPin).A) * _ + f.toAlgebraHom (0 : (p1Alg R withPin).A) * _ +
        (1 : ℤ) • U.d (-w) = 0
      have hdw' : U.d w = 0 := hdw
      simp only [hf0_A, zero_mul, zero_add, add_zero, one_smul, map_neg, hdw', neg_zero]
    · change f.toAlgebraHom (0 : (p1Alg R withPin).A) * _ + f.toAlgebraHom (0 : (p1Alg R withPin).A) * _ +
        f.toAlgebraHom (0 : (p1Alg R withPin).A) * _ + f.toAlgebraHom (0 : (p1Alg R withPin).A) * _ +
        (1 : ℤ) • U.d (yE1 8) = 0
      simp only [hf0_A, zero_mul, zero_add, add_zero, one_smul, hyE1_d 8]
  obtain ⟨uK, huK_mem, hduK⟩ := DifferentialGradedModule.exists_d_eq_of_acyclic (isAcyclic_kInf R withPin) (-3) cK hcK_mem hdcK
  let μ : U.A := ent K uK 3
  have hμ_mem : μ ∈ U.grading (-1) := (mem_grading_iff K).mp huK_mem 3
  have hμ_left : f.toAlgebraHom (eP1 R 4) * μ = μ := f_ent K uK 3
  have hdμ : U.d μ = yE1 8 := by
    have h := congrArg (ent K · 3) hduK
    rw [ent_d, Fin.sum_univ_four] at h
    change f.toAlgebraHom (0 : (p1Alg R withPin).A) * _ + f.toAlgebraHom (0 : (p1Alg R withPin).A) * _ +
      f.toAlgebraHom (0 : (p1Alg R withPin).A) * _ + f.toAlgebraHom (0 : (p1Alg R withPin).A) * _ +
      (1 : ℤ) • U.d μ = yE1 8 at h
    simpa only [hf0_A, zero_mul, zero_add, add_zero, one_smul] using h
  -- Invert `kronO2E2InfMat` to build `uE` eliminating both `yE0` and `yE1`.
  let b : Fin 9 → U.A := fun i ↦ if h : i.1 < 8 then -yE0 ⟨i.1, h⟩ else μ
  have hb_mem : ∀ i : Fin 9, b i ∈ U.grading (-1) := fun i ↦ by
    dsimp only [b]; split_ifs with h
    · have hm : ∀ j : Fin 8, yE0 j ∈ U.grading (-1) := fun j ↦ by
        have := (mem_grading_iff T).mp hy₀_mem (e0Idx j); fin_cases j <;> exact this
      exact Submodule.neg_mem _ (hm ⟨i.1, h⟩)
    · exact hμ_mem
  have hb_left : ∀ i : Fin 9, f.toAlgebraHom (eP1 R 4) * b i = b i := fun i ↦ by
    dsimp only [b]; split_ifs with h
    · have hl : ∀ j : Fin 8, f.toAlgebraHom (eP1 R 4) * yE0 j = yE0 j := fun j ↦ by
        have := f_ent T y₀ (e0Idx j); fin_cases j <;> exact this
      rw [mul_neg]; exact congrArg Neg.neg (hl ⟨i.1, h⟩)
    · exact hμ_left
  have hdb : ∀ i : Fin 9, U.d (b i) = ∑ l : Fin 9, kronO2E2InfMat i l • yE1 l := fun i ↦ by
    dsimp only [b]; split_ifs with h
    · exact hyE0_d ⟨i.1, h⟩
    · have hi8 : i = 8 := Fin.ext (by omega); subst hi8
      rw [hdμ, Finset.sum_eq_single 8 (fun l _ hl ↦ by
        fin_cases l <;> first | exact absurd rfl hl | (simp [kronO2E2InfMat])) (by simp)]
      simp [kronO2E2InfMat]
  let v : Fin 9 → U.A := fun l ↦ ∑ i : Fin 9, kronO2E2InfInv l i • b i
  have hv_d : ∀ l : Fin 9, U.d (v l) = yE1 l := fun l ↦ by
    dsimp only [v]; rw [map_sum]
    simp_rw [map_zsmul, hdb, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, kronO2E2InfInv_mul_mat]
    simp
  have hv_mul : ∀ i : Fin 8, ∑ l : Fin 9, kronO2E2InfMat ⟨i.1, by omega⟩ l • v l = -yE0 i := fun i ↦ by
    dsimp only [v]; simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, kronO2E2InfMat_mul_inv]
    rw [Finset.sum_eq_single ⟨i.1, by omega⟩ (fun j _ hj ↦ by rw [ite_eq_right hj.symm, zero_smul]) (by simp),
      ite_eq_left rfl, one_smul]
    dsimp only [b]; rw [dite_eq_left i.2]
  let uVal : NuCmpIdx → U.A := fun p ↦
    match p.1.2, p.1.1 with
    | .e1 k, 9 => -v ⟨k.1, by omega⟩
    | .e1 k, 10 => -v ⟨3 + k.1, by omega⟩
    | .e1 k, 11 => -v ⟨6 + k.1, by omega⟩
    | _, _ => 0
  have huVal_e1 : ∀ l : Fin 9, uVal (e1Idx l) = -v l := fun l ↦ by fin_cases l <;> rfl
  have hu_left : ∀ p : NuCmpIdx, T.f p * uVal p = uVal p := fun ⟨⟨a, u⟩, hu⟩ ↦ by
    cases u with
    | e1 k =>
      obtain ⟨l, hl⟩ := exists_e1Idx a k hu
      rw [hl, huVal_e1 l, mul_neg]; refine congrArg Neg.neg ?_
      dsimp only [v]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by
        rw [mul_smul_comm]; exact congrArg _ (by fin_cases l <;> exact hb_left i)
    | _ => exact mul_zero _
  let uE : (module T).M := (⟨uVal, hu_left⟩ : sub T)
  have huE_mem : uE ∈ (module T).grading (-2) := fun ⟨⟨a, u⟩, hu⟩ ↦ by
    cases u with
    | e1 k =>
      obtain ⟨l, hl⟩ := exists_e1Idx a k hu
      rw [hl]; change uVal (e1Idx l) ∈ U.grading (-2 - T.deg (e1Idx l))
      rw [huVal_e1 l]
      have hm : -v l ∈ U.grading (-1) :=
        Submodule.neg_mem _ (Submodule.sum_mem _ fun i _ ↦ zsmul_mem (hb_mem i) (kronO2E2InfInv l i))
      fin_cases l <;> exact hm
    | _ => exact Submodule.zero_mem _
  obtain ⟨y₁, hy₁, hy₁_mem, hdy₁, hy₁E⟩ : ∃ y₁ : (module T).M, y₁ = y₀ - (module T).d uE ∧
      y₁ ∈ (module T).grading (-1) ∧ (module T).d y₁ = z ∧
      ∀ p : NuCmpIdx, p.1.2.isE = true → ent T y₁ p = 0 := by
    refine ⟨y₀ - (module T).d uE, rfl, Submodule.sub_mem _ hy₀_mem ((module T).d_mem (-2) uE huE_mem), ?_, ?_⟩
    · rw [map_sub, hdy₀, show (module T).d ((module T).d uE) = 0 from by
        simpa using LinearMap.congr_fun (module T).d_comp_d uE, sub_zero]
    · intro p hp
      change ent T y₀ p - ent T ((module T).d uE) p = 0
      rw [sub_eq_zero, ent_d]
      rcases p with ⟨⟨a, u⟩, hu⟩
      cases u with
      | e1 k =>
        obtain ⟨l, hl⟩ := exists_e1Idx a k hu; rw [hl]
        have hs : ∑ q : NuCmpIdx, T.δ (e1Idx l) q * ent T uE q = 0 :=
          Finset.sum_eq_zero fun q _ ↦ by
            change f.toAlgebraHom _ * _ = 0; rw [nuCmpTotal_δ_e1_all_zero, hf0_A, zero_mul]
        rw [hs, zero_add, show (sgn T (e1Idx l) : ℤ) = -1 from by fin_cases l <;> rfl,
          neg_one_zsmul, show ent T uE (e1Idx l) = -v l from huVal_e1 l, map_neg, neg_neg, hv_d l]
      | e0 k =>
        obtain ⟨i, hi⟩ := exists_e0Idx a k hu; rw [hi]
        have hu0 : ent T uE (e0Idx i) = 0 := by fin_cases i <;> rfl
        rw [hu0, map_zero, smul_zero, add_zero]
        have hs : ∑ q : NuCmpIdx, T.δ (e0Idx i) q * ent T uE q =
            ∑ l : Fin 9, T.δ (e0Idx i) (e1Idx l) * ent T uE (e1Idx l) := by
          symm
          refine Finset.sum_bij_ne_zero (fun l _ _ ↦ e1Idx l) (fun _ _ _ ↦ Finset.mem_univ _)
            (fun l₁ _ _ l₂ _ _ h ↦ by fin_cases l₁ <;> fin_cases l₂ <;> first | rfl | cases h) ?_ (fun _ _ _ ↦ rfl)
          intro q _ hq
          rcases q with ⟨⟨b, v'⟩, hv'⟩
          cases v' with
          | e1 k' =>
            obtain ⟨l, hl⟩ := exists_e1Idx b k' hv'
            exact ⟨l, Finset.mem_univ _, by rwa [hl.symm], hl.symm⟩
          | _ => exact absurd (mul_zero _) hq
        rw [hs]
        have hterm : ∀ l : Fin 9, T.δ (e0Idx i) (e1Idx l) * ent T uE (e1Idx l) =
            -(kronO2E2InfMat ⟨i.1, by omega⟩ l • v l) := fun l ↦ by
          rw [show ent T uE (e1Idx l) = -v l from huVal_e1 l, mul_neg]
          change -(f.toAlgebraHom ((nuCmpTotal R withPin).δ (e0Idx i) (e1Idx l)) * v l) = _
          rw [nuCmpTotal_δ_e0_e1, hf_zsmul_A, smul_mul_assoc]
          have hfv : f.toAlgebraHom (eP1 R 4) * v l = v l := by
            dsimp only [v]; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_smul_comm]; exact congrArg _ (hb_left j)
          rw [hfv]
        simp_rw [hterm, Finset.sum_neg_distrib, hv_mul, neg_neg]
        rfl
      | _ => simp [Rm1EIdx.isE] at hp
  -- Second gauge: use the remaining entries of `uK` to normalize the entries at `∞`.
  have hv8 : v 8 = μ := by
    change ∑ i : Fin 9, kronO2E2InfInv 8 i • b i = μ
    rw [Finset.sum_eq_single 8 (fun i _ hi ↦ by
      have : kronO2E2InfInv 8 i = 0 := by fin_cases i <;> first | rfl | exact absurd rfl hi
      rw [this, zero_smul]) (by simp), show kronO2E2InfInv 8 8 = 1 from rfl, one_smul]
    rfl
  have hne : r0r8 ≠ r0y8 := by decide
  have hK0 : f.toAlgebraHom (-xR (withPin := withPin) R) * ent K uK 1 +
      f.toAlgebraHom (abR R 3) * ent K uK 2 + f.toAlgebraHom (acR R 4) * μ + U.d (ent K uK 0) =
      -ent T y₀ r0y8 := by
    have h := congrArg (ent K · 0) hduK
    rw [ent_d, Fin.sum_univ_four] at h
    change f.toAlgebraHom (0 : (p1Alg R withPin).A) * _ +
      f.toAlgebraHom (-xR (withPin := withPin) R) * ent K uK 1 +
      f.toAlgebraHom (abR R 3) * ent K uK 2 + f.toAlgebraHom (acR R 4) * μ +
      (1 : ℤ) • U.d (ent K uK 0) = -ent T y₀ r0y8 at h
    rwa [hf0_A, zero_mul, zero_add, one_smul] at h
  have hK1 : f.toAlgebraHom (ab R 2) * ent K uK 2 + f.toAlgebraHom (ac R 3) * μ - U.d (ent K uK 1) =
      -ent T y₀ r0r8 := by
    have h := congrArg (ent K · 1) hduK
    rw [ent_d, Fin.sum_univ_four] at h
    change f.toAlgebraHom (0 : (p1Alg R withPin).A) * _ + f.toAlgebraHom (0 : (p1Alg R withPin).A) * _ +
      f.toAlgebraHom (ab R 2) * ent K uK 2 + f.toAlgebraHom (ac R 3) * μ +
      (-1 : ℤ) • U.d (ent K uK 1) = -ent T y₀ r0r8 at h
    rwa [hf0_A, zero_mul, zero_mul, zero_add, zero_add, neg_one_zsmul, ← sub_eq_add_neg] at h
  have hK2 : U.d (ent K uK 2) = -w := by
    have h := congrArg (ent K · 2) hduK
    rw [ent_d, Fin.sum_univ_four] at h
    change f.toAlgebraHom (0 : (p1Alg R withPin).A) * _ + f.toAlgebraHom (0 : (p1Alg R withPin).A) * _ +
      f.toAlgebraHom (0 : (p1Alg R withPin).A) * _ + f.toAlgebraHom (0 : (p1Alg R withPin).A) * _ +
      (1 : ℤ) • U.d (ent K uK 2) = -w at h
    simpa only [hf0_A, zero_mul, zero_add, one_smul] using h
  have huE8 : ent T uE (e1Idx 8) = -μ := (huVal_e1 8).trans (congrArg Neg.neg hv8)
  have hy₁r : ent T y₁ r0r8 = -(f.toAlgebraHom (ab R 2) * ent K uK 2) + U.d (ent K uK 1) := by
    rw [hy₁]
    change ent T y₀ r0r8 - ent T ((module T).d uE) r0r8 = _
    rw [ent_d, nuCmp_row_r0r8 R uE]
    change ent T y₀ r0r8 - (f.toAlgebraHom (ac R 3) * ent T uE (e1Idx 8) +
      (1 : ℤ) • U.d (0 : U.A)) = _
    rw [huE8, map_zero, smul_zero, add_zero, mul_neg, ← neg_neg (ent T y₀ r0r8), ← hK1]; abel
  have hy₁y : ent T y₁ r0y8 = f.toAlgebraHom (xR R) * ent K uK 1 -
      f.toAlgebraHom (abR R 3) * ent K uK 2 - U.d (ent K uK 0) := by
    have hf_negx : f.toAlgebraHom (-xR (withPin := withPin) R) = -f.toAlgebraHom (xR R) :=
      f.toAlgebraHom.map_neg (xR R : (p1Alg R withPin).A)
    rw [hy₁]
    change ent T y₀ r0y8 - ent T ((module T).d uE) r0y8 = _
    rw [ent_d, nuCmp_row_r0y8 R uE]
    change ent T y₀ r0y8 - (f.toAlgebraHom (xR R) * (0 : U.A) +
      f.toAlgebraHom (acR R 4) * ent T uE (e1Idx 8) + (-1 : ℤ) • U.d (0 : U.A)) = _
    rw [huE8, map_zero, smul_zero, add_zero, mul_zero, zero_add, mul_neg,
      ← neg_neg (ent T y₀ r0y8), ← hK0, hf_negx, neg_mul]; abel
  let gVal : NuCmpIdx → U.A := fun p ↦
    if p = r0y8 then ent K uK 0 else if p = r0r8 then ent K uK 1 else 0
  have hg_y : gVal r0y8 = ent K uK 0 := if_pos rfl
  have hg_r : gVal r0r8 = ent K uK 1 := (if_neg hne).trans (if_pos rfl)
  have hg_0 : ∀ p, p ≠ r0y8 → p ≠ r0r8 → gVal p = 0 := fun p h1 h2 ↦ (if_neg h1).trans (if_neg h2)
  have hg_left : ∀ p : NuCmpIdx, T.f p * gVal p = gVal p := fun p ↦ by
    by_cases h1 : p = r0y8
    · subst h1; rw [hg_y]; exact f_ent K uK 0
    · by_cases h2 : p = r0r8
      · subst h2; rw [hg_r]; exact f_ent K uK 1
      · rw [hg_0 p h1 h2, mul_zero]
  let gE : (module T).M := (⟨gVal, hg_left⟩ : sub T)
  have hgE_mem : gE ∈ (module T).grading (-2) := fun p ↦ by
    change gVal p ∈ U.grading (-2 - T.deg p)
    by_cases h1 : p = r0y8
    · subst h1; rw [hg_y]; exact (mem_grading_iff K).mp huK_mem 0
    · by_cases h2 : p = r0r8
      · subst h2; rw [hg_r]; exact (mem_grading_iff K).mp huK_mem 1
      · rw [hg_0 p h1 h2]; exact Submodule.zero_mem _
  have hgE1 : ent T gE (e1Idx 8) = 0 :=
    show gVal (e1Idx 8) = 0 from hg_0 (e1Idx 8) (by decide) (by decide)
  have hgEE : ∀ q : NuCmpIdx, q.1.2.isE = true → ent T gE q = 0 := fun q hq ↦
    hg_0 q (fun h ↦ by subst h; exact absurd hq (by decide))
      (fun h ↦ by subst h; exact absurd hq (by decide))
  refine ⟨y₁ - (module T).d gE, Submodule.sub_mem _ hy₁_mem ((module T).d_mem (-2) gE hgE_mem), ?_,
    fun p hp ↦ ?_, -ent K uK 2, Submodule.neg_mem _ ((mem_grading_iff K).mp huK_mem 2), ?_, ?_, ?_, ?_⟩
  · rw [map_sub, hdy₁, show (module T).d ((module T).d gE) = 0 from by
      simpa using LinearMap.congr_fun (module T).d_comp_d gE, sub_zero]
  · change ent T y₁ p - ent T ((module T).d gE) p = 0
    rw [hy₁E p hp, ent_d, hgEE p hp, map_zero, smul_zero, add_zero, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    by_cases hq : q.1.2.isE = true
    · rw [hgEE q hq, mul_zero]
    · change f.toAlgebraHom ((nuCmpTotal R withPin).δ p q) * _ = 0
      rw [nuCmpTotal_δ_e_zero R p q hp (Bool.eq_false_iff.mpr hq), hf0_A, zero_mul]
  · rw [mul_neg]; exact congrArg Neg.neg (f_ent K uK 2)
  · rw [map_neg, hK2, neg_neg]
  · change ent T y₁ r0y8 - ent T ((module T).d gE) r0y8 = _
    rw [ent_d, nuCmp_row_r0y8 R gE, hgE1, mul_zero, add_zero, hy₁y,
      show ent T gE r0r8 = _ from hg_r, show ent T gE r0y8 = _ from hg_y,
      show (sgn T r0y8 : ℤ) = -1 from rfl, neg_one_zsmul, mul_neg]; abel
  · change ent T y₁ r0r8 - ent T ((module T).d gE) r0r8 = _
    rw [ent_d, nuCmp_row_r0r8 R gE, hgE1, mul_zero, zero_add, hy₁r,
      show ent T gE r0r8 = _ from hg_r, show (sgn T r0r8 : ℤ) = 1 from rfl, one_smul, mul_neg]; abel

end SolveRm1

end IntegralARC.ProjectiveLine
