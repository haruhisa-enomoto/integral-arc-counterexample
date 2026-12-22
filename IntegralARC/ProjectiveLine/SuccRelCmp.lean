/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.RelSlot
public import IntegralARC.ProjectiveLine.SuccNuCmp

/-! # The comparison complex of the successor with the values at `∞` fixed

`nuRelTotal` is the eight-slot complex of `nuCmpTotal` (see `RelSlot.lean`). It is acyclic over
`p1LocU R withPin`. So a comparison homotopy `γ` with prescribed values at `∞` exists.
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift IntegralARC.Lift.FiniteDirectedDGA
  IntegralARC.Kernel IntegralARC.Kernel.TwistCol
open DifferentialGradedModule hiding shift cone
open scoped BigOperators

section Def

variable (R : Type) [CommRing R] {withPin : Bool}

/-- The eight-slot matrix over `rm1EData R withPin`. -/
def nuRelMat (a b : Fin 8) : EMat R withPin :=
  match a.1, b.1 with
  | 0, 2 => -rm1EYP R
  | 0, 3 => rm1EXP R * rm1EH1 R
  | 0, 6 => rm1EH0 R
  | 1, 2 => -rm1EXP R
  | 1, 4 => rm1EXP R * rm1EH1 R
  | 1, 5 => rm1EYP R * rm1EH1 R
  | 1, 7 => -rm1EH0 R
  | 2, 6 => rm1EH1 R * rm1EXR R
  | 3, 6 => rm1EYR R
  | 4, 6 => rm1EXR R
  | 4, 7 => -rm1EYR R
  | 5, 7 => rm1EXR R
  | _, _ => 0

lemma relSlotMat_nuCmp : relSlotMat (nuCmpSlotMat (withPin := withPin) R) = nuRelMat R :=
  funext fun a ↦ funext fun b ↦ by fin_cases a <;> fin_cases b <;> rfl

/-- `nuRelSlotData` as the restriction of `nuCmpSlotData`. -/
def nuRelSlotData₀ (withPin : Bool) : SlotData (rm1EData R withPin) 8 Rm1EIdx.vert 8 :=
  relSlotData (nuCmpSlotData R withPin) rfl rfl
    (fun a b h ↦ by fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide))
    (mul_assoc (rm1EYP R) (rm1EH1 R) (rm1EXR R)).symm

/-- The eight-slot datum over `rm1EData R withPin`. -/
def nuRelSlotData (withPin : Bool) : SlotData (rm1EData R withPin) 8 Rm1EIdx.vert 8 where
  sv := relSlotVert
  sd := relSlotDeg
  mat := nuRelMat R
  mem := relSlotMat_nuCmp (withPin := withPin) R ▸ (nuRelSlotData₀ R withPin).mem
  cut := relSlotMat_nuCmp (withPin := withPin) R ▸ (nuRelSlotData₀ R withPin).cut
  mc := relSlotMat_nuCmp (withPin := withPin) R ▸ (nuRelSlotData₀ R withPin).mc

/-- Index type of `nuRelTotal` (`30` generators). -/
abbrev NuRelIdx := { p : Fin 8 × Rm1EIdx // p.2.vert = relSlotVert p.1 }

/-- The comparison complex with the values at `∞` fixed. -/
def nuRelTotal (withPin : Bool) : Data (p1Alg R withPin) NuRelIdx :=
  induceSlot (rm1EData R withPin) 8 Rm1EIdx.vert (nuRelSlotData R withPin)
    (fun _ _ h ↦ rm1EDelta_eq_zero_of_vert_ne R h)

end Def

section Acyclicity

variable (R : Type) [CommRing R]

section Values

variable {withPin : Bool}

lemma eVal_xph1 (u v : Rm1EIdx) :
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

lemma eVal_yph1 (u v : Rm1EIdx) :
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

end Values

/-- 3-layer filtration of `nuRelTotal`:
- `0`: `3 × rm1C0` (`(0, p0x), (1, p0x), (1, p0y)` with the slots `3, 4, 5`), 18 vertices.
- `1`: the unit pair `(0, p0y), (2, p1)`.
- `2`: `2 × p1TestTri1_0` (`(0..1, p0r)` with the slots `6, 7`), 10 vertices. -/
@[reducible] def nuRelLayer : Fin 8 × Rm1EIdx → Fin 3
  | (0, .p0y) | (2, .p1) => 1
  | (_, .p0r) | (_, .r1) | (_, .e1 _) => 2
  | _ => 0

private lemma nuRelTotal_layer_mono (withPin : Bool) (j i : NuRelIdx)
    (h : nuRelLayer i.1 < nuRelLayer j.1) :
    (nuRelTotal R withPin).δ j i = 0 := by
  rcases j with ⟨⟨a, u⟩, hu⟩; rcases i with ⟨⟨b, v⟩, hv⟩
  change (if a = b then ((relSlotDeg a).negOnePow : ℤ) • rm1EDelta R withPin u v else 0) +
    eVal R (nuRelMat R a b) u v = 0
  have h1 : (if a = b then ((relSlotDeg a).negOnePow : ℤ) • rm1EDelta R withPin u v else 0) = 0 := by
    by_cases hab : a = b
    · subst hab; rw [ite_eq_left rfl]
      have : rm1EDelta R withPin u v = 0 := by
        cases u <;> cases v <;> first | rfl | (fin_cases a <;> simp [nuRelLayer] at h)
      rw [this, smul_zero]
    · exact ite_eq_right hab
  have h2 : eVal R (nuRelMat (withPin := withPin) R a b) u v = 0 := by
    cases u with
    | p0r =>
      have hv0 : v.vert ≠ 3 → eVal R (nuRelMat (withPin := withPin) R a b) .p0r v = 0 := fun hv3 ↦ by
        have hb9 : b.1 < 6 := by
          by_contra hge; apply hv3; rw [hv]
          fin_cases b <;> first | (dsimp at hge; omega) | rfl
        unfold nuRelMat; split
        case h_13 => rfl
        all_goals
          first
            | omega
            | simp only [eVal_xph1, eVal_yph1, reduceCtorEq, ↓reduceIte]
            | simp only [eVal_neg, rm1EXP, rm1EYP, eVal_mkEMat, eVal_zero,
                rm1EXPVal, rm1EYPVal, neg_zero]
      by_cases hv3 : v.vert = 3
      · exfalso; cases v <;> simp [Rm1EIdx.vert, nuRelLayer] at hv3 h
      · exact hv0 hv3
    | r1 | e1 _ =>
      have ha9 : 6 ≤ a.1 := by fin_cases a <;> first | (dsimp; decide) | simp [Rm1EIdx.vert, relSlotVert] at hu
      have hm : nuRelMat (withPin := withPin) R a b = 0 := by
        unfold nuRelMat; split <;> first | rfl | omega
      rw [hm]; rfl
    | p0y =>
      have ha0 : a = 0 := by fin_cases a <;> first | rfl | simp [nuRelLayer] at h
      subst ha0
      have hb2 : b.1 ≠ 2 := fun hb ↦ by
        have hb' : b = 2 := Fin.ext hb
        subst hb'
        have : v = .p1 := by cases v <;> first | rfl | simp [Rm1EIdx.vert, relSlotVert] at hv
        subst this; simp [nuRelLayer] at h
      have hb_lt : b.1 < 6 := by
        by_contra hge
        have : v.vert = 3 := hv.trans (by fin_cases b <;> first | (dsimp at hge; omega) | rfl)
        cases v <;> (try simp [Rm1EIdx.vert] at this) <;> simp [nuRelLayer] at h
      unfold nuRelMat; split
      case h_13 => rfl
      all_goals
        first
          | omega
          | (simp only [Fin.val_zero, Fin.isValue] at *; omega)
          | simp only [eVal_xph1, reduceCtorEq, ↓reduceIte]
    | p1 =>
      have ha2 : a.1 = 2 := by fin_cases a <;> first | rfl | simp [nuRelLayer] at h
      have hb_lt : b.1 < 6 := by
        by_contra hge
        have : v.vert = 3 := hv.trans (by fin_cases b <;> first | (dsimp at hge; omega) | rfl)
        cases v <;> (try simp [Rm1EIdx.vert] at this) <;> fin_cases a <;> simp [nuRelLayer] at h
      unfold nuRelMat; split <;> first | rfl | omega
    | p0x | r0x | r0y | r0r | e0 _ => exfalso; fin_cases a <;> simp [nuRelLayer] at h
  rw [h1, h2]; exact add_zero (M := pathAlgebra R (P1V withPin)) 0

set_option maxHeartbeats 800000 in
private lemma nuRelLayer0_acyc (withPin : Bool) :
    IsAcyclic (push (p1LocUHom R withPin)
      (layerSlice (nuRelTotal R withPin) (fun p ↦ nuRelLayer p.1)
        (nuRelTotal_layer_mono R withPin) 0)) := by
  let f := p1LocUHom R withPin
  let sgn0 : Fin 6 → ℤˣ := fun | 4 | 5 => -1 | _ => 1
  let block : Fin 3 → Data (p1LocU R withPin) (Fin 6) :=
    fun _ ↦ changeSign (shift (push f (rm1C0 R withPin)) 1) sgn0
  have hblock : IsAcyclic (sigmaCol block) :=
    isAcyclic_sigmaCol fun _ ↦
      isAcyclic_changeSign sgn0 (isAcyclic_shift 1 (isAcyclic_rm1C0 R withPin))
  let bwd : (Σ _ : Fin 3, Fin 6) → { p : NuRelIdx // nuRelLayer p.1 = 0 }
    | ⟨0, 0⟩ => ⟨⟨(0, .p0x), rfl⟩, rfl⟩
    | ⟨0, 1⟩ => ⟨⟨(3, .r0x), rfl⟩, rfl⟩
    | ⟨0, 2⟩ => ⟨⟨(3, .r0y), rfl⟩, rfl⟩
    | ⟨0, 3⟩ => ⟨⟨(3, .r0r), rfl⟩, rfl⟩
    | ⟨0, 4⟩ => ⟨⟨(3, .e0 0), rfl⟩, rfl⟩
    | ⟨0, 5⟩ => ⟨⟨(3, .e0 1), rfl⟩, rfl⟩
    | ⟨1, 0⟩ => ⟨⟨(1, .p0x), rfl⟩, rfl⟩
    | ⟨1, 1⟩ => ⟨⟨(4, .r0x), rfl⟩, rfl⟩
    | ⟨1, 2⟩ => ⟨⟨(4, .r0y), rfl⟩, rfl⟩
    | ⟨1, 3⟩ => ⟨⟨(4, .r0r), rfl⟩, rfl⟩
    | ⟨1, 4⟩ => ⟨⟨(4, .e0 0), rfl⟩, rfl⟩
    | ⟨1, 5⟩ => ⟨⟨(4, .e0 1), rfl⟩, rfl⟩
    | ⟨2, 0⟩ => ⟨⟨(1, .p0y), rfl⟩, rfl⟩
    | ⟨2, 1⟩ => ⟨⟨(5, .r0x), rfl⟩, rfl⟩
    | ⟨2, 2⟩ => ⟨⟨(5, .r0y), rfl⟩, rfl⟩
    | ⟨2, 3⟩ => ⟨⟨(5, .r0r), rfl⟩, rfl⟩
    | ⟨2, 4⟩ => ⟨⟨(5, .e0 0), rfl⟩, rfl⟩
    | ⟨2, 5⟩ => ⟨⟨(5, .e0 1), rfl⟩, rfl⟩
  have hbij : Function.Bijective bwd := by
    let fwd : { p : NuRelIdx // nuRelLayer p.1 = 0 } → Σ _ : Fin 3, Fin 6
      | ⟨⟨(0, .p0x), _⟩, _⟩ => ⟨0, 0⟩
      | ⟨⟨(3, .r0x), _⟩, _⟩ => ⟨0, 1⟩
      | ⟨⟨(3, .r0y), _⟩, _⟩ => ⟨0, 2⟩
      | ⟨⟨(3, .r0r), _⟩, _⟩ => ⟨0, 3⟩
      | ⟨⟨(3, .e0 0), _⟩, _⟩ => ⟨0, 4⟩
      | ⟨⟨(3, .e0 1), _⟩, _⟩ => ⟨0, 5⟩
      | ⟨⟨(1, .p0x), _⟩, _⟩ => ⟨1, 0⟩
      | ⟨⟨(4, .r0x), _⟩, _⟩ => ⟨1, 1⟩
      | ⟨⟨(4, .r0y), _⟩, _⟩ => ⟨1, 2⟩
      | ⟨⟨(4, .r0r), _⟩, _⟩ => ⟨1, 3⟩
      | ⟨⟨(4, .e0 0), _⟩, _⟩ => ⟨1, 4⟩
      | ⟨⟨(4, .e0 1), _⟩, _⟩ => ⟨1, 5⟩
      | ⟨⟨(1, .p0y), _⟩, _⟩ => ⟨2, 0⟩
      | ⟨⟨(5, .r0x), _⟩, _⟩ => ⟨2, 1⟩
      | ⟨⟨(5, .r0y), _⟩, _⟩ => ⟨2, 2⟩
      | ⟨⟨(5, .r0r), _⟩, _⟩ => ⟨2, 3⟩
      | ⟨⟨(5, .e0 0), _⟩, _⟩ => ⟨2, 4⟩
      | ⟨⟨(5, .e0 1), _⟩, _⟩ => ⟨2, 5⟩
      | _ => ⟨0, 0⟩
    refine Function.bijective_iff_has_inverse.mpr ⟨fwd,
      fun ⟨a, i⟩ ↦ by fin_cases a <;> fin_cases i <;> rfl,
      fun ⟨⟨⟨a, u⟩, hu⟩, hl⟩ ↦ by
        fin_cases a <;> cases u with
        | e0 k => fin_cases k <;> (try simp [Rm1EIdx.vert, relSlotVert] at hu) <;> rfl
        | e1 k => fin_cases k <;> simp [nuRelLayer] at hl
        | _ => (try simp [Rm1EIdx.vert, relSlotVert] at hu) <;> (try simp [nuRelLayer] at hl) <;> rfl⟩
  let e : (Σ _ : Fin 3, Fin 6) ≃ { p : NuRelIdx // nuRelLayer p.1 = 0 } := Equiv.ofBijective bwd hbij
  have hre : IsAcyclic (reindex (push f (layerSlice (nuRelTotal R withPin)
      (fun p ↦ nuRelLayer p.1) (nuRelTotal_layer_mono R withPin) 0)) e) := by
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
        (dsimp only [sigmaCol, block, changeSign, shift, push, reindex, layerSlice, nuRelTotal,
           induceSlot, rm1C0, mkP1Col, sgn0, e, Equiv.ofBijective_apply, bwd];
         simp only [↓reduceDIte, ↓reduceIte, nuRelSlotData, nuRelMat, rm1C0Mat, rm1EDelta,
           rm1EData, relSlotDeg, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
           show (3 : Fin 6).1 = 3 from rfl, show (4 : Fin 6).1 = 4 from rfl, show (5 : Fin 6).1 = 5 from rfl,
           show (3 : Fin 8).1 = 3 from rfl, show (4 : Fin 8).1 = 4 from rfl, show (5 : Fin 8).1 = 5 from rfl,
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
      have h0_mat : (nuRelTotal R withPin).δ (bwd ⟨a, i⟩).1 (bwd ⟨b, j⟩).1 = 0 := by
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
              (dsimp only [bwd, nuRelTotal, induceSlot, nuRelSlotData];
               simp only [Fin.reduceEq, ↓reduceIte, nuRelMat, eVal_zero, eVal_xph1, eVal_yph1,
                 reduceCtorEq, ha0_A, ha0, add_zero, Fin.val_zero, Fin.val_one, Fin.val_two,
           show (3 : Fin 8).1 = 3 from rfl, show (4 : Fin 8).1 = 4 from rfl, show (5 : Fin 8).1 = 5 from rfl];
               try first | rfl | exact ha0_A | exact ha0)
        · have ha5 : 3 ≤ (bwd ⟨a, i⟩).1.1.1.1 := by fin_cases a <;> fin_cases i <;> first | exact absurd rfl hi0 | decide
          have hb8 : (bwd ⟨b, j⟩).1.1.1.1 ≤ 5 := by fin_cases b <;> fin_cases j <;> decide
          have hne : (bwd ⟨a, i⟩).1.1.1 ≠ (bwd ⟨b, j⟩).1.1.1 := by
            fin_cases a <;> fin_cases b <;> (try exact absurd rfl hab) <;> fin_cases i <;>
              (try exact absurd rfl hi0) <;> fin_cases j <;> decide
          have hm : nuRelMat (withPin := withPin) R (bwd ⟨a, i⟩).1.1.1 (bwd ⟨b, j⟩).1.1.1 = 0 := by
            unfold nuRelMat; split <;> first | rfl | omega
          change (if (bwd ⟨a, i⟩).1.1.1 = (bwd ⟨b, j⟩).1.1.1 then
            ((relSlotDeg (bwd ⟨a, i⟩).1.1.1).negOnePow : ℤ) • (rm1EData R withPin).δ (bwd ⟨a, i⟩).1.1.2 (bwd ⟨b, j⟩).1.1.2 else 0) +
            TwistEnd.val (rm1EData R withPin) (nuRelMat R (bwd ⟨a, i⟩).1.1.1 (bwd ⟨b, j⟩).1.1.1) (bwd ⟨a, i⟩).1.1.2 (bwd ⟨b, j⟩).1.1.2 = 0
          rw [ite_eq_right hne, hm]; exact ha0_A
      exact (congrArg f.toAlgebraHom h0_mat).trans hf0
  exact isAcyclic_of_congr (fun _ ↦ by simp only [reindex, Equiv.apply_symm_apply]; rfl)
    (fun _ ↦ by simp only [reindex, Equiv.apply_symm_apply]; rfl)
    (fun _ _ ↦ by simp only [reindex, Equiv.apply_symm_apply]; rfl) (isAcyclic_reindex e.symm hre)

private lemma nuRelLayer1_acyc (withPin : Bool) :
    IsAcyclic (push (p1LocUHom R withPin)
      (layerSlice (nuRelTotal R withPin) (fun p ↦ nuRelLayer p.1)
        (nuRelTotal_layer_mono R withPin) 1)) := by
  let f := p1LocUHom R withPin
  let bwd : Unit ⊕ Unit → { p : NuRelIdx // nuRelLayer p.1 = 1 }
    | .inl _ => ⟨⟨(0, .p0y), rfl⟩, rfl⟩ | .inr _ => ⟨⟨(2, .p1), rfl⟩, rfl⟩
  let fwd : { p : NuRelIdx // nuRelLayer p.1 = 1 } → Unit ⊕ Unit := fun ⟨⟨⟨_, u⟩, _⟩, _⟩ ↦
    match u with
    | .p0y => .inl () | _ => .inr ()
  let e : Unit ⊕ Unit ≃ { p : NuRelIdx // nuRelLayer p.1 = 1 } :=
    { toFun := bwd, invFun := fwd
      left_inv := fun x ↦ by rcases x with r | v <;> rfl
      right_inv := fun ⟨⟨⟨a, u⟩, hu⟩, hl⟩ ↦ by
        fin_cases a <;> cases u <;> simp [nuRelLayer] at hl <;> rfl }
  have hPM := isAcyclic_pairMatch
    (reindex (push f (layerSlice (nuRelTotal R withPin) (fun p ↦ nuRelLayer p.1)
      (nuRelTotal_layer_mono R withPin) 1)) e)
    (fun _ ↦ -1) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ (congrArg f.toAlgebraHom (by
      change (0 : (p1Alg R withPin).A) + 0 = 0; exact add_zero 0)).trans f.toAlgebraHom.map_zero)
    (fun _ _ ↦ (congrArg f.toAlgebraHom (by
      change (0 : pathAlgebra R (P1V withPin)) + -eP1 R 0 = -eP1 R 0; exact zero_add _)).trans
      ((f.toAlgebraHom.map_neg _).trans (neg_one_zsmul _).symm))
  exact isAcyclic_of_congr (fun _ ↦ by simp only [reindex, Equiv.apply_symm_apply]; rfl)
    (fun _ ↦ by simp only [reindex, Equiv.apply_symm_apply]; rfl)
    (fun _ _ ↦ by simp only [reindex, Equiv.apply_symm_apply]; rfl) (isAcyclic_reindex e.symm hPM)

set_option maxHeartbeats 1600000 in
private lemma nuRelLayer2_acyc (withPin : Bool) :
    IsAcyclic (push (p1LocUHom R withPin)
      (layerSlice (nuRelTotal R withPin) (fun p ↦ nuRelLayer p.1)
        (nuRelTotal_layer_mono R withPin) 2)) := by
  let f := p1LocUHom R withPin
  let sgn2 : Fin 2 → Fin 5 → ℤˣ
    | 0, 0 => -1 | _, _ => 1
  let tri1_0 : Data (p1LocU R withPin) (Fin 5) :=
    push f (@DrinfeldTest.toTwistCol R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) (p1TestTri1_0 R withPin))
  let block : Fin 2 → Data (p1LocU R withPin) (Fin 5) :=
    fun c ↦ changeSign tri1_0 (sgn2 c)
  have hblock : IsAcyclic (sigmaCol block) :=
    isAcyclic_sigmaCol fun c ↦ isAcyclic_changeSign (sgn2 c) (p1TestU_acyclic R withPin 5)
  let bwd : (Σ _ : Fin 2, Fin 5) → { p : NuRelIdx // nuRelLayer p.1 = 2 }
    | ⟨0, 0⟩ => ⟨⟨(0, .p0r), rfl⟩, rfl⟩
    | ⟨0, 1⟩ => ⟨⟨(6, .r1), rfl⟩, rfl⟩
    | ⟨0, 2⟩ => ⟨⟨(6, .e1 0), rfl⟩, rfl⟩
    | ⟨0, 3⟩ => ⟨⟨(6, .e1 1), rfl⟩, rfl⟩
    | ⟨0, 4⟩ => ⟨⟨(6, .e1 2), rfl⟩, rfl⟩
    | ⟨1, 0⟩ => ⟨⟨(1, .p0r), rfl⟩, rfl⟩
    | ⟨1, 1⟩ => ⟨⟨(7, .r1), rfl⟩, rfl⟩
    | ⟨1, 2⟩ => ⟨⟨(7, .e1 0), rfl⟩, rfl⟩
    | ⟨1, 3⟩ => ⟨⟨(7, .e1 1), rfl⟩, rfl⟩
    | ⟨1, 4⟩ => ⟨⟨(7, .e1 2), rfl⟩, rfl⟩
  have hbij : Function.Bijective bwd := by
    refine ⟨?_, ?_⟩
    · rintro ⟨a, i⟩ ⟨b, j⟩ h
      fin_cases a <;> fin_cases i <;> fin_cases b <;> fin_cases j <;> first | rfl | cases h
    · rintro ⟨⟨⟨a, u⟩, hu⟩, hl⟩
      fin_cases a <;> cases u with
      | e1 k => fin_cases k <;> (try simp [Rm1EIdx.vert, relSlotVert] at hu) <;>
          first | exact ⟨⟨0, 2⟩, rfl⟩ | exact ⟨⟨0, 3⟩, rfl⟩ | exact ⟨⟨0, 4⟩, rfl⟩
                | exact ⟨⟨1, 2⟩, rfl⟩ | exact ⟨⟨1, 3⟩, rfl⟩ | exact ⟨⟨1, 4⟩, rfl⟩
      | e0 k => fin_cases k <;> simp [nuRelLayer] at hl
      | _ =>
        try simp [Rm1EIdx.vert, relSlotVert] at hu
        try simp [nuRelLayer] at hl
        try
          first | exact ⟨⟨0, 0⟩, rfl⟩ | exact ⟨⟨0, 1⟩, rfl⟩ | exact ⟨⟨1, 0⟩, rfl⟩ | exact ⟨⟨1, 1⟩, rfl⟩
  let e : (Σ _ : Fin 2, Fin 5) ≃ { p : NuRelIdx // nuRelLayer p.1 = 2 } := Equiv.ofBijective bwd hbij
  have hf0 : f.toAlgebraHom (0 : pathAlgebra R (P1V withPin)) = 0 := f.toAlgebraHom.map_zero
  have hf0_A : f.toAlgebraHom (0 : (p1Alg R withPin).A) = 0 := f.toAlgebraHom.map_zero
  have hsm0_A : ∀ (z : ℤ), z • (0 : (p1Alg R withPin).A) = 0 := fun _ ↦ smul_zero _
  have ha0_A : (0 : (p1Alg R withPin).A) + 0 = 0 := add_zero _
  have hza_A : ∀ x : (p1Alg R withPin).A, 0 + x = x := zero_add
  have haz_A : ∀ x : (p1Alg R withPin).A, x + 0 = x := add_zero
  have hf_neg : ∀ x : pathAlgebra R (P1V withPin), -f.toAlgebraHom x = f.toAlgebraHom (-x) :=
    fun x ↦ (f.toAlgebraHom.map_neg x).symm
  have hre : IsAcyclic (reindex (push f (layerSlice (nuRelTotal R withPin)
      (fun p ↦ nuRelLayer p.1) (nuRelTotal_layer_mono R withPin) 2)) e) := by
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
           mkP1Test, push, reindex, layerSlice, nuRelTotal,
           induceSlot, sgn2, e, Equiv.ofBijective_apply, bwd];
         simp only [↓reduceDIte, ↓reduceIte, nuRelSlotData, nuRelMat, eVal_neg, eVal_zero,
           Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
           show (6 : Fin 8).1 = 6 from rfl, show (7 : Fin 8).1 = 7 from rfl, reduceCtorEq, Fin.reduceEq,
           rm1EH0, eVal_mkEMat, rm1EH0Val];
         simp only [rm1EDelta, rm1EData, relSlotDeg, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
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
      have hm : nuRelMat (withPin := withPin) R (bwd ⟨a, i⟩).1.1.1 (bwd ⟨b, j⟩).1.1.1 = 0 := by
        fin_cases a <;> fin_cases b <;> (try exact absurd rfl hab) <;> fin_cases i <;> fin_cases j <;> rfl
      have h0 : (nuRelTotal R withPin).δ (bwd ⟨a, i⟩).1 (bwd ⟨b, j⟩).1 = 0 := by
        change (if (bwd ⟨a, i⟩).1.1.1 = (bwd ⟨b, j⟩).1.1.1 then
          ((relSlotDeg (bwd ⟨a, i⟩).1.1.1).negOnePow : ℤ) • (rm1EData R withPin).δ (bwd ⟨a, i⟩).1.1.2 (bwd ⟨b, j⟩).1.1.2 else 0) +
          TwistEnd.val (rm1EData R withPin) (nuRelMat R (bwd ⟨a, i⟩).1.1.1 (bwd ⟨b, j⟩).1.1.1) (bwd ⟨a, i⟩).1.1.2 (bwd ⟨b, j⟩).1.1.2 = 0
        rw [ite_eq_right hne, hm]; exact ha0_A
      exact (congrArg f.toAlgebraHom h0).trans hf0_A
  exact isAcyclic_of_congr (fun _ ↦ by simp only [reindex, Equiv.apply_symm_apply]; rfl)
    (fun _ ↦ by simp only [reindex, Equiv.apply_symm_apply]; rfl)
    (fun _ _ ↦ by simp only [reindex, Equiv.apply_symm_apply]; rfl) (isAcyclic_reindex e.symm hre)

/-- `nuRelTotal` is acyclic over `p1LocU R withPin`. -/
theorem nuRelTotal_isAcyclic (withPin : Bool) :
    IsAcyclic (push (p1LocUHom R withPin) (nuRelTotal R withPin)) := by
  let f := p1LocUHom R withPin
  have hmono : ∀ j i : NuRelIdx, nuRelLayer i.1 < nuRelLayer j.1 →
      (push f (nuRelTotal R withPin)).δ j i = 0 := fun j i h ↦
    (congrArg f.toAlgebraHom (nuRelTotal_layer_mono R withPin j i h)).trans f.toAlgebraHom.map_zero
  refine isAcyclic_of_layers (push f (nuRelTotal R withPin)) (fun p ↦ nuRelLayer p.1) hmono fun c ↦ ?_
  fin_cases c
  · exact isAcyclic_of_congr (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (nuRelLayer0_acyc R withPin)
  · exact isAcyclic_of_congr (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (nuRelLayer1_acyc R withPin)
  · exact isAcyclic_of_congr (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (nuRelLayer2_acyc R withPin)

end Acyclicity

end IntegralARC.ProjectiveLine
