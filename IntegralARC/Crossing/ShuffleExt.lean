/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Kernel.FreeTwistedExt
public import IntegralARC.Crossing.Algebra
public import IntegralARC.PuncturedSquare.ShuffleCompact
public import IntegralARC.PuncturedSquare.SquareSucc

/-! # Shuffle-extended crossing DG algebras `S_B, T_B` and `freeExtLift` scaffold (Prop. 4.8)

Constructs the quotient-free twisted free tensor-algebra extensions of `psShuffleU R` and
`psShuffleV R` by the crossing bimodule `K` (`crossingKData R`) over an arbitrary commutative
ring `(R : Type) [CommRing R]`, together with the pushed-forward successor twisted complex and
the `freeExtLift` / 1-coordinate reduction scaffolds for Proposition 4.8:

1. **`crossingFreeExtData R`, `crossingShuffleU R`, `crossingShuffleV R`:**
   - `crossingFreeExtData R : FreeExtData (puncturedSquareFD R).toDGA (puncturedSquareFD R).idem CrossingKIdx`
     with `ω .xy = psOmega R` and `ω i = 0` for `i ≠ .xy`.
   - `crossingFreeExtDataU R`, `crossingFreeExtDataV R` via `FreeExtData.push`.
   - `crossingShuffleU R`, `crossingShuffleV R` via `freeExtDGA`.
   - Inclusions `crossingShuffleUInclC`, `crossingShuffleVInclC`, square-zero comparison maps
     `crossingShuffleUHom`, `crossingShuffleVHom` via `sqzToFreeExt`, and identification lemmas
     `crossingShuffleUHom_eq_sqzToFreeExt`, `crossingShuffleVHom_eq_sqzToFreeExt`,
     `crossingShuffleUHom_comp_inclC`, `crossingShuffleVHom_comp_inclC`,
     `crossingShuffleUHom_idem`, `crossingShuffleVHom_idem`, `crossingShuffleUHom_gen`,
     `crossingShuffleVHom_gen`.
2. **Pushed-forward successor twisted complex on `crossingShuffleU R`:**
   - `crossingSuccDataU R`, `crossingSuccDataU_weight_lt`, `crossingSuccBase`,
     `crossingSuccVert`, `crossingSuccDataU_f`, `crossingSuccBaseHom R`,
     `crossingSuccBaseHom_psOmega`, `crossingSuccBaseHom_idem`.
3. **General `freeExtLift` builder & 1-coordinate reduction:**
   - `CrossingKLift R`, `crossingSuccHomOf`, `crossingSuccHomOf_comp_inclC`,
     `crossingSuccHomOf_gen`, `crossingSuccHomOf_idem`.
   - `crossingSuccInclUL R`, `p1SuccDataCU R`, `crossingSuccRhoA R`, `crossingSuccSliceMat R`,
     `CrossingP1Lift R`, `crossingKLiftOfP1`.
   - Explicit `.xy`, `.yy`, `.b5` generator matrices `crossingSuccGenMat`, `crossingSuccXYMat`,
     `crossingSuccYYMat`, `crossingSuccB5Mat`, plus the direct `.xy` differential equation
     `crossingSuccXYMat_d` (and `crossingSuccXY_d` directly in `TwistEnd.dga (crossingSuccDataU R)`).
-/

@[expose] public noncomputable section

namespace IntegralARC.Crossing

open CategoryTheory TauCeti TauCeti.PathAlgebra MulOpposite
open DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule
  DifferentialGraded.Bimodule
open IntegralARC.Lift IntegralARC.Line IntegralARC.Kernel IntegralARC.Kernel.Env
  IntegralARC.ProjectiveLine IntegralARC.PuncturedSquare
open scoped TensorProduct DirectSum GradedTensorProduct BigOperators

set_option backward.isDefEq.respectTransparency false

local instance (priority := high) crShufAlgModHigh {R : Type 0} [CommRing R]
    (A : DifferentialGradedAlgebra.{0, 0} R) : Module R A.A := A.isAlg.toModule

/-! ## Section 1: `crossingFreeExtData`, `crossingShuffleU`, `crossingShuffleV` -/

section FreeExtSetup

variable (R : Type) [CommRing R]

/-- Left vertex in `Fin 64` (first-coordinate-first, matching `puncturedSquareFD R`) of a
generator `i : CrossingKIdx`. -/
abbrev crossingKVertL (i : CrossingKIdx) : Fin 64 :=
  finProdFinEquiv (crossingKLeft1 i, (4 : Fin 8))

/-- Right vertex in `Fin 64` (first-coordinate-first, matching `puncturedSquareFD R`) of a
generator `i : CrossingKIdx`. -/
abbrev crossingKVertR (i : CrossingKIdx) : Fin 64 :=
  finProdFinEquiv (crossingKRight1 i, (5 : Fin 8))

/-- Twisting datum `ω : CrossingKIdx → (puncturedSquareFD R).toDGA.A` sending `.xy` to `psOmega R`
and all other generators to `0`. -/
def crossingKOmega (i : CrossingKIdx) : (puncturedSquareFD R).toDGA.A :=
  if i = .xy then psOmega R else 0

lemma crossingKOmega_left (i : CrossingKIdx) :
    (puncturedSquareFD R).idem (crossingKVertL i) * crossingKOmega R i = crossingKOmega R i := by
  unfold crossingKOmega
  split_ifs with h
  · subst h
    have hω : (puncturedSquareFD R).idem (crossingKVertL .xy) * psOmega R *
        (puncturedSquareFD R).idem (crossingKVertR .xy) = psOmega R := psOmega_idem R
    calc (puncturedSquareFD R).idem (crossingKVertL .xy) * psOmega R
        = (puncturedSquareFD R).idem (crossingKVertL .xy) *
            ((puncturedSquareFD R).idem (crossingKVertL .xy) * psOmega R *
              (puncturedSquareFD R).idem (crossingKVertR .xy)) := congrArg _ hω.symm
      _ = ((puncturedSquareFD R).idem (crossingKVertL .xy) *
            (puncturedSquareFD R).idem (crossingKVertL .xy)) * psOmega R *
            (puncturedSquareFD R).idem (crossingKVertR .xy) := by simp only [mul_assoc]
      _ = psOmega R := by rw [(puncturedSquareFD R).idem_self, hω]
  · exact mul_zero _

lemma crossingKOmega_right (i : CrossingKIdx) :
    crossingKOmega R i * (puncturedSquareFD R).idem (crossingKVertR i) = crossingKOmega R i := by
  unfold crossingKOmega
  split_ifs with h
  · subst h
    have hω : (puncturedSquareFD R).idem (crossingKVertL .xy) * psOmega R *
        (puncturedSquareFD R).idem (crossingKVertR .xy) = psOmega R := psOmega_idem R
    calc psOmega R * (puncturedSquareFD R).idem (crossingKVertR .xy)
        = ((puncturedSquareFD R).idem (crossingKVertL .xy) * psOmega R *
            (puncturedSquareFD R).idem (crossingKVertR .xy)) *
            (puncturedSquareFD R).idem (crossingKVertR .xy) := congrArg (· * _) hω.symm
      _ = (puncturedSquareFD R).idem (crossingKVertL .xy) * psOmega R *
            ((puncturedSquareFD R).idem (crossingKVertR .xy) *
              (puncturedSquareFD R).idem (crossingKVertR .xy)) := by simp only [mul_assoc]
      _ = psOmega R := by rw [(puncturedSquareFD R).idem_self, hω]
  · exact zero_mul _

/-- `FreeExtData` packaging `crossingKData R` and `crossingKOmega R` over `puncturedSquareFD R`. -/
def crossingFreeExtData :
    FreeExtData (puncturedSquareFD R).toDGA (puncturedSquareFD R).idem CrossingKIdx where
  K := crossingKData R
  vL := crossingKVertL
  vR := crossingKVertR
  f_eq i := p1SliceEnv_pt_idem R (crossingKLeft1 i) (crossingKRight1 i)
  ω := crossingKOmega R
  ω_mem i := by
    unfold crossingKOmega
    split_ifs with h
    · subst h; exact psOmega_mem_grading R
    · exact Submodule.zero_mem _
  ω_left := crossingKOmega_left R
  ω_right := crossingKOmega_right R
  ω_d i := by
    have hd : (puncturedSquareFD R).toDGA.d (crossingKOmega R i) = 0 := by
      unfold crossingKOmega
      split_ifs with h
      · exact psOmega_d R
      · exact map_zero _
    have hs : ∑ j : CrossingKIdx,
        envAct (puncturedSquareFD R).toDGA ((crossingKData R).deg j + 1)
          (crossingKOmega R j) ((crossingKData R).δ j i) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hj : j = .xy
      · subst hj; rw [crossingKData_delta_xy_zero R i, map_zero]
      · simp [crossingKOmega, hj, envAct_zero_w]
    rw [hd, hs, add_zero]

/-- Pushed-forward `FreeExtData` over `psShuffleU R`. -/
def crossingFreeExtDataU :
    FreeExtData (psShuffleU R) (psShuffleUBasis R).idem CrossingKIdx :=
  (crossingFreeExtData R).push (psShuffleUHom R) (fun v ↦ (psShuffleUBasis_idem R v).symm)

/-- Pushed-forward `FreeExtData` over `psShuffleV R`. -/
def crossingFreeExtDataV :
    FreeExtData (psShuffleV R) (psShuffleVBasis R).idem CrossingKIdx :=
  (crossingFreeExtData R).push (psShuffleVHom R) (fun v ↦ (psShuffleVBasis_idem R v).symm)

/-- Quotient-free shuffle-extended crossing DG algebra `S_B = T_{psShuffleU}(K_U)`. -/
def crossingShuffleU : DifferentialGradedAlgebra.{0, 0} R :=
  freeExtDGA (psShuffleUBasis R) (crossingFreeExtDataU R)

/-- Quotient-free shuffle-extended crossing DG algebra `T_B = T_{psShuffleV}(K_V)`. -/
def crossingShuffleV : DifferentialGradedAlgebra.{0, 0} R :=
  freeExtDGA (psShuffleVBasis R) (crossingFreeExtDataV R)

/-- Canonical inclusion `psShuffleU R → crossingShuffleU R`. -/
def crossingShuffleUInclC : (psShuffleU R).Hom (crossingShuffleU R) :=
  freeExtIncl (psShuffleUBasis R) (crossingFreeExtDataU R)

/-- Canonical inclusion `psShuffleV R → crossingShuffleV R`. -/
def crossingShuffleVInclC : (psShuffleV R).Hom (crossingShuffleV R) :=
  freeExtIncl (psShuffleVBasis R) (crossingFreeExtDataV R)

/-- Generator `g_i` of `crossingShuffleU R` for `i : CrossingKIdx`. -/
abbrev crossingGenU (i : CrossingKIdx) : (crossingShuffleU R).A :=
  freeExtGen (psShuffleUBasis R) (crossingFreeExtDataU R) i

/-- Generator `g_i` of `crossingShuffleV R` for `i : CrossingKIdx`. -/
abbrev crossingGenV (i : CrossingKIdx) : (crossingShuffleV R).A :=
  freeExtGen (psShuffleVBasis R) (crossingFreeExtDataV R) i

lemma crossingFreeExtData_hsq (i j : CrossingKIdx) (c : (puncturedSquareFD R).toDGA.A) :
    (puncturedSquareFD R).idem ((crossingFreeExtData R).vR i) * c *
      (puncturedSquareFD R).idem ((crossingFreeExtData R).vL j) = 0 :=
  ps_directed_coord R (crossingKRight1 i) 5 (crossingKLeft1 j) 4 (Or.inr (by decide)) c

lemma crossingFreeExtData_hd_fst
    (x : SquareZeroExtCarrier (puncturedSquareFD R).toDGA
      (bimOf (TwistCol.module (crossingFreeExtData R).K))) :
    (crossingDiff R x).fst =
      (puncturedSquareFD R).toDGA.d x.fst +
        ∑ i, envAct (puncturedSquareFD R).toDGA ((crossingFreeExtData R).K.deg i + 1)
          ((crossingFreeExtData R).ω i) (TwistCol.ent (crossingFreeExtData R).K x.snd i) := by
  change (puncturedSquareFD R).toDGA.d x.fst + crossingOmegaMap R x.snd = _
  congr 1
  rw [Finset.sum_eq_single .xy
    (fun i _ hi ↦ by simp [crossingFreeExtData, crossingKOmega, hi, envAct_zero_w])
    (by simp)]
  change envSandwich R (puncturedSquareFD R).toDGA (psOmega R) (TwistCol.ent (crossingKData R) x.snd .xy) =
    envAct (puncturedSquareFD R).toDGA ((-3 : ℤ) + 1) (psOmega R)
      (TwistCol.ent (crossingKData R) x.snd .xy)
  generalize TwistCol.ent (crossingKData R) x.snd .xy = u
  induction u using Env.induction_pt (puncturedSquareFD R).toDGA with
  | h0 => simp [map_zero]
  | hadd u₁ u₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | hpt _ _ r s _ _ =>
    rw [envSandwich_pt, envAct_pt_of_even _ ⟨-1, by ring⟩]

lemma crossingFreeExtData_hd_snd
    (x : SquareZeroExtCarrier (puncturedSquareFD R).toDGA
      (bimOf (TwistCol.module (crossingFreeExtData R).K))) :
    (crossingDiff R x).snd =
      (bimOf (TwistCol.module (crossingFreeExtData R).K)).rightModule.d x.snd := rfl

lemma crossingFreeExtData_hd_sq : (crossingDiff R).comp (crossingDiff R) = 0 :=
  (crossingDGA R).d_comp_d

lemma crossingFreeExtData_hd_mem (m : ℤ)
    (x : SquareZeroExtCarrier (puncturedSquareFD R).toDGA
      (bimOf (TwistCol.module (crossingFreeExtData R).K)))
    (hx : x ∈ SquareZeroExtCarrier.grading (puncturedSquareFD R).toDGA
      (bimOf (TwistCol.module (crossingFreeExtData R).K)) m) :
    crossingDiff R x ∈ SquareZeroExtCarrier.grading (puncturedSquareFD R).toDGA
      (bimOf (TwistCol.module (crossingFreeExtData R).K)) (m + 1) :=
  (crossingDGA R).d_mem m x hx

lemma crossingFreeExtData_hd_leib (m p : ℤ)
    (x y : SquareZeroExtCarrier (puncturedSquareFD R).toDGA (crossingKBim R))
    (hx : x ∈ SquareZeroExtCarrier.grading (puncturedSquareFD R).toDGA (crossingKBim R) m)
    (hy : y ∈ SquareZeroExtCarrier.grading (puncturedSquareFD R).toDGA (crossingKBim R) p) :
    crossingDiff R (x * y) = crossingDiff R x * y + (m.negOnePow : ℤ) • (x * crossingDiff R y) :=
  (crossingDGA R).leibniz m p x y hx hy

/-- Canonical strict DG algebra map `crossingFD R → crossingShuffleU R` via `sqzToFreeExt`. -/
def crossingShuffleUHom : (crossingFD R).toDGA.Hom (crossingShuffleU R) :=
  sqzToFreeExt (crossingFreeExtData R) (psShuffleUBasis R) (psShuffleUHom R)
    (fun v ↦ (psShuffleUBasis_idem R v).symm) (crossingFreeExtData_hsq R)
    (crossingDiff R) (crossingFreeExtData_hd_fst R) (crossingFreeExtData_hd_snd R)
    (crossingFreeExtData_hd_sq R) (crossingFreeExtData_hd_mem R) (crossingFreeExtData_hd_leib R)

/-- Canonical strict DG algebra map `crossingFD R → crossingShuffleV R` via `sqzToFreeExt`. -/
def crossingShuffleVHom : (crossingFD R).toDGA.Hom (crossingShuffleV R) :=
  sqzToFreeExt (crossingFreeExtData R) (psShuffleVBasis R) (psShuffleVHom R)
    (fun v ↦ (psShuffleVBasis_idem R v).symm) (crossingFreeExtData_hsq R)
    (crossingDiff R) (crossingFreeExtData_hd_fst R) (crossingFreeExtData_hd_snd R)
    (crossingFreeExtData_hd_sq R) (crossingFreeExtData_hd_mem R) (crossingFreeExtData_hd_leib R)

lemma crossingShuffleUHom_eq_sqzToFreeExt :
    crossingShuffleUHom R =
      sqzToFreeExt (crossingFreeExtData R) (psShuffleUBasis R) (psShuffleUHom R)
        (fun v ↦ (psShuffleUBasis_idem R v).symm) (crossingFreeExtData_hsq R)
        (crossingDiff R) (crossingFreeExtData_hd_fst R) (crossingFreeExtData_hd_snd R)
        (crossingFreeExtData_hd_sq R) (crossingFreeExtData_hd_mem R)
        (crossingFreeExtData_hd_leib R) := rfl

lemma crossingShuffleVHom_eq_sqzToFreeExt :
    crossingShuffleVHom R =
      sqzToFreeExt (crossingFreeExtData R) (psShuffleVBasis R) (psShuffleVHom R)
        (fun v ↦ (psShuffleVBasis_idem R v).symm) (crossingFreeExtData_hsq R)
        (crossingDiff R) (crossingFreeExtData_hd_fst R) (crossingFreeExtData_hd_snd R)
        (crossingFreeExtData_hd_sq R) (crossingFreeExtData_hd_mem R)
        (crossingFreeExtData_hd_leib R) := rfl

lemma crossingShuffleUHom_comp_inclC :
    (crossingShuffleUHom R).comp (crossingInclC R) =
      (crossingShuffleUInclC R).comp (psShuffleUHom R) := by
  apply dgaHom_ext; intro c
  exact sqzToFreeExt_incl (crossingFreeExtData R) (psShuffleUBasis R) (psShuffleUHom R)
    (fun v ↦ (psShuffleUBasis_idem R v).symm) (crossingFreeExtData_hsq R)
    (crossingDiff R) (crossingFreeExtData_hd_fst R) (crossingFreeExtData_hd_snd R)
    (crossingFreeExtData_hd_sq R) (crossingFreeExtData_hd_mem R)
    (crossingFreeExtData_hd_leib R) c

lemma crossingShuffleVHom_comp_inclC :
    (crossingShuffleVHom R).comp (crossingInclC R) =
      (crossingShuffleVInclC R).comp (psShuffleVHom R) := by
  apply dgaHom_ext; intro c
  exact sqzToFreeExt_incl (crossingFreeExtData R) (psShuffleVBasis R) (psShuffleVHom R)
    (fun v ↦ (psShuffleVBasis_idem R v).symm) (crossingFreeExtData_hsq R)
    (crossingDiff R) (crossingFreeExtData_hd_fst R) (crossingFreeExtData_hd_snd R)
    (crossingFreeExtData_hd_sq R) (crossingFreeExtData_hd_mem R)
    (crossingFreeExtData_hd_leib R) c

lemma crossingShuffleUHom_gen (i : CrossingKIdx) :
    (crossingShuffleUHom R).toAlgebraHom
        (⟨0, TwistCol.gen (crossingKData R) i⟩ : (crossingFD R).toDGA.A) =
      crossingGenU R i :=
  sqzToFreeExt_gen (fun v ↦ (puncturedSquareFD R).idem_deg0 v)
    (crossingFreeExtData R) (psShuffleUBasis R) (psShuffleUHom R)
    (fun v ↦ (psShuffleUBasis_idem R v).symm) (crossingFreeExtData_hsq R)
    (crossingDiff R) (crossingFreeExtData_hd_fst R) (crossingFreeExtData_hd_snd R)
    (crossingFreeExtData_hd_sq R) (crossingFreeExtData_hd_mem R)
    (crossingFreeExtData_hd_leib R) i

lemma crossingShuffleVHom_gen (i : CrossingKIdx) :
    (crossingShuffleVHom R).toAlgebraHom
        (⟨0, TwistCol.gen (crossingKData R) i⟩ : (crossingFD R).toDGA.A) =
      crossingGenV R i :=
  sqzToFreeExt_gen (fun v ↦ (puncturedSquareFD R).idem_deg0 v)
    (crossingFreeExtData R) (psShuffleVBasis R) (psShuffleVHom R)
    (fun v ↦ (psShuffleVBasis_idem R v).symm) (crossingFreeExtData_hsq R)
    (crossingDiff R) (crossingFreeExtData_hd_fst R) (crossingFreeExtData_hd_snd R)
    (crossingFreeExtData_hd_sq R) (crossingFreeExtData_hd_mem R)
    (crossingFreeExtData_hd_leib R) i

lemma crossingShuffleUHom_idem (k : Fin 64) :
    (crossingShuffleUHom R).toAlgebraHom ((crossingFD R).idem (k : Fin (crossingFD R).numVertices)) =
      (crossingShuffleUInclC R).toAlgebraHom ((psShuffleUBasis R).idem (crossingToPS k)) := by
  have h := congrArg (fun g ↦ g.toAlgebraHom ((puncturedSquareFD R).idem (crossingToPS k)))
    (crossingShuffleUHom_comp_inclC R)
  exact h.trans (congrArg (crossingShuffleUInclC R).toAlgebraHom (psShuffleUBasis_idem R (crossingToPS k)).symm)

lemma crossingShuffleVHom_idem (k : Fin 64) :
    (crossingShuffleVHom R).toAlgebraHom ((crossingFD R).idem (k : Fin (crossingFD R).numVertices)) =
      (crossingShuffleVInclC R).toAlgebraHom ((psShuffleVBasis R).idem (crossingToPS k)) := by
  have h := congrArg (fun g ↦ g.toAlgebraHom ((puncturedSquareFD R).idem (crossingToPS k)))
    (crossingShuffleVHom_comp_inclC R)
  exact h.trans (congrArg (crossingShuffleVInclC R).toAlgebraHom (psShuffleVBasis_idem R (crossingToPS k)).symm)

end FreeExtSetup

/-! ## Section 2: Pushed-forward successor twisted complex on `crossingShuffleU R` -/

section PushedSucc

variable (R : Type) [CommRing R]

/-- The 29 × 29-generator successor `TwistCol.Data` over `crossingShuffleU R`. -/
def crossingSuccDataU : TwistCol.Data (crossingShuffleU R) (SuccIdx × SuccIdx) :=
  TwistCol.push (crossingShuffleUInclC R) (psSuccDataU R)

lemma crossingSuccDataU_weight_lt (j i : SuccIdx × SuccIdx) (h : (crossingSuccDataU R).δ j i ≠ 0) :
    psSuccWeight j < psSuccWeight i :=
  psSuccDataU_weight_lt R j i fun h0 ↦ h (by
    change (crossingShuffleUInclC R).toAlgebraHom ((psSuccDataU R).δ j i) = 0
    rw [h0, map_zero])

/-- Underlying base vertex in `Fin 64` (second-coordinate-first, matching `crossingFD R`) cutting
`(crossingSuccDataU R).f p`. -/
abbrev crossingSuccBase (p : SuccIdx × SuccIdx) : Fin 64 :=
  crossingToPS.symm (psSuccBase p)

/-- Target vertex in `Fin 64` (second-coordinate-first, matching `crossingFD R`) assigned to `p`. -/
abbrev crossingSuccVert (p : SuccIdx × SuccIdx) : Fin 64 :=
  crossingToPS.symm (psSuccVert p)

lemma crossingSuccDataU_f (p : SuccIdx × SuccIdx) :
    (crossingSuccDataU R).f p =
      (crossingShuffleUHom R).toAlgebraHom
        ((crossingFD R).idem (crossingSuccBase p : Fin (crossingFD R).numVertices)) := by
  change (crossingShuffleUInclC R).toAlgebraHom ((psSuccDataU R).f p) = _
  rw [psSuccDataU_f R p, crossingShuffleUHom_idem R, crossingSuccBase,
    Equiv.apply_symm_apply, psShuffleUBasis_idem]

/-- Base strict DG algebra map `psShuffleV R → TwistEnd.dga (crossingSuccDataU R)`. -/
def crossingSuccBaseHom : (psShuffleV R).Hom (TwistEnd.dga (crossingSuccDataU R)) :=
  (TwistEnd.pushHom (crossingShuffleUInclC R) (psSuccDataU R)).comp (psSuccHom R)

lemma crossingSuccBaseHom_val (x : (psShuffleV R).A) (j i : SuccIdx × SuccIdx) :
    TwistEnd.val (crossingSuccDataU R) ((crossingSuccBaseHom R).toAlgebraHom x) j i =
      (crossingShuffleUInclC R).toAlgebraHom
        (TwistEnd.val (psSuccDataU R) ((psSuccHom R).toAlgebraHom x) j i) := rfl

lemma crossingSuccBaseHom_psOmega (j i : SuccIdx × SuccIdx) :
    TwistEnd.val (crossingSuccDataU R)
        ((crossingSuccBaseHom R).toAlgebraHom ((psShuffleVHom R).toAlgebraHom (psOmega R))) j i =
      if j = (.e, .e) ∧ i = (.h, .h) then
        (crossingShuffleUInclC R).toAlgebraHom ((psShuffleUHom R).toAlgebraHom (psOmega R))
      else 0 := by
  rw [crossingSuccBaseHom_val,
    show (psSuccHom R).toAlgebraHom ((psShuffleVHom R).toAlgebraHom (psOmega R)) =
        ((psSuccHom R).comp (psShuffleVHom R)).toAlgebraHom (psOmega R) from rfl,
    psSuccHom_psOmega R j i]
  split_ifs <;> simp

lemma crossingSuccBaseHom_idem (k : Fin 64) (j i : SuccIdx × SuccIdx) :
    TwistEnd.val (crossingSuccDataU R)
        ((crossingSuccBaseHom R).toAlgebraHom ((psShuffleVBasis R).idem (crossingToPS k))) j i =
      if j = i ∧ crossingSuccVert j = k then (crossingSuccDataU R).f j else 0 := by
  rw [crossingSuccBaseHom_val, psShuffleVBasis_idem R (crossingToPS k),
    show (psSuccHom R).toAlgebraHom ((psShuffleVHom R).toAlgebraHom _) =
        ((psSuccHom R).comp (psShuffleVHom R)).toAlgebraHom _ from rfl,
    psSuccHom_idem R (crossingToPS k) j i]
  have hv : psSuccVert j = crossingToPS k ↔ crossingSuccVert j = k := by
    simp [crossingSuccVert, Equiv.symm_apply_eq]
  split_ifs with h1 h2 h2
  · rfl
  · exact (h2 ⟨h1.1, hv.mp h1.2⟩).elim
  · exact (h1 ⟨h2.1, hv.mpr h2.2⟩).elim
  · exact map_zero _

end PushedSucc

/-! ## Section 3: `CrossingKLift`, `crossingSuccHomOf`, and the 1-coordinate slice reduction -/

section FreeExtLiftScaffold

variable (R : Type) [CommRing R]

/-- Generator-lift data extending `crossingSuccBaseHom R` to a strict DG algebra homomorphism
`crossingShuffleV R → TwistEnd.dga (crossingSuccDataU R)`. -/
structure CrossingKLift where
  κ : CrossingKIdx → (TwistEnd.dga (crossingSuccDataU R)).A
  κ_mem : ∀ i, κ i ∈ (TwistEnd.dga (crossingSuccDataU R)).grading ((crossingKData R).deg i)
  κ_left : ∀ i,
    (crossingSuccBaseHom R).toAlgebraHom ((psShuffleVBasis R).idem (crossingKVertL i)) * κ i = κ i
  κ_right : ∀ i,
    κ i * (crossingSuccBaseHom R).toAlgebraHom ((psShuffleVBasis R).idem (crossingKVertR i)) = κ i
  κ_d : ∀ i,
    (TwistEnd.dga (crossingSuccDataU R)).d (κ i) =
      (crossingSuccBaseHom R).toAlgebraHom ((crossingFreeExtDataV R).ω i) +
        ∑ j, envAct (TwistEnd.dga (crossingSuccDataU R)) ((crossingKData R).deg j) (κ j)
          ((envMap (crossingSuccBaseHom R)).toAlgebraHom ((crossingFreeExtDataV R).K.δ j i))

/-- Lift `L : CrossingKLift R` to a strict DG algebra map
`crossingShuffleV R → TwistEnd.dga (crossingSuccDataU R)` via `freeExtLift`. -/
def crossingSuccHomOf {R : Type} [CommRing R] (L : CrossingKLift R) :
    (crossingShuffleV R).Hom (TwistEnd.dga (crossingSuccDataU R)) :=
  freeExtLift (B := psShuffleVBasis R) (F := crossingFreeExtDataV R)
    (crossingSuccBaseHom R) L.κ L.κ_mem L.κ_left L.κ_right L.κ_d

lemma crossingSuccHomOf_comp_inclC {R : Type} [CommRing R] (L : CrossingKLift R) :
    (crossingSuccHomOf L).comp (crossingShuffleVInclC R) = crossingSuccBaseHom R :=
  freeExtLift_comp_incl (B := psShuffleVBasis R) (F := crossingFreeExtDataV R)
    (crossingSuccBaseHom R) L.κ L.κ_mem L.κ_left L.κ_right L.κ_d

lemma crossingSuccHomOf_gen {R : Type} [CommRing R] (L : CrossingKLift R) (i : CrossingKIdx) :
    (crossingSuccHomOf L).toAlgebraHom (crossingGenV R i) = L.κ i :=
  freeExtLift_gen (B := psShuffleVBasis R) (F := crossingFreeExtDataV R)
    (crossingSuccBaseHom R) L.κ L.κ_mem L.κ_left L.κ_right L.κ_d i

/-- Vertex-idempotent evaluation of `(crossingSuccHomOf L) ∘ (crossingShuffleVHom R)` (matches the
`hv` hypothesis of `pairKernel_of_twisted_equiv_fwd`). -/
lemma crossingSuccHomOf_idem {R : Type} [CommRing R] (L : CrossingKLift R)
    (k : Fin 64) (j i : SuccIdx × SuccIdx) :
    TwistEnd.val (crossingSuccDataU R)
        (((crossingSuccHomOf L).comp (crossingShuffleVHom R)).toAlgebraHom
          ((crossingFD R).idem (k : Fin (crossingFD R).numVertices))) j i =
      if j = i ∧ crossingSuccVert j = k then (crossingSuccDataU R).f j else 0 := by
  change TwistEnd.val (crossingSuccDataU R)
      ((crossingSuccHomOf L).toAlgebraHom
        ((crossingShuffleVHom R).toAlgebraHom ((crossingFD R).idem (k : Fin (crossingFD R).numVertices)))) j i = _
  rw [crossingShuffleVHom_idem R k]
  have hc := congrArg (fun g ↦ g.toAlgebraHom ((psShuffleVBasis R).idem (crossingToPS k)))
    (crossingSuccHomOf_comp_inclC L)
  change TwistEnd.val (crossingSuccDataU R)
      (((crossingSuccHomOf L).comp (crossingShuffleVInclC R)).toAlgebraHom _) j i = _
  rw [show ((crossingSuccHomOf L).comp (crossingShuffleVInclC R)).toAlgebraHom _ = _ from hc]
  exact crossingSuccBaseHom_idem R k j i

/-- Left inclusion `p1LocU R true → crossingShuffleU R`. -/
def crossingSuccInclUL : (p1LocU R true).Hom (crossingShuffleU R) :=
  (crossingShuffleUInclC R).comp (psShuffleUInclL R)

/-- Right-coordinate idempotent `1 ⊗ e_4` in `crossingShuffleU R`. -/
abbrev crossingIdemRE : (crossingShuffleU R).A :=
  (crossingShuffleUInclC R).toAlgebraHom ((psShuffleUInclR R).toAlgebraHom ((p1SuccDataU R true).f .e))

/-- Right-coordinate idempotent `1 ⊗ e_5` in `crossingShuffleU R`. -/
abbrev crossingIdemRH : (crossingShuffleU R).A :=
  (crossingShuffleUInclC R).toAlgebraHom ((psShuffleUInclR R).toAlgebraHom ((p1SuccDataU R true).f .h))

/-- The 29-generator successor `TwistCol.Data` pushed into `crossingShuffleU R` along the left
coordinate. -/
def p1SuccDataCU : TwistCol.Data (crossingShuffleU R) SuccIdx :=
  TwistCol.push (crossingSuccInclUL R) (p1SuccDataU R true)

/-- The 1-coordinate successor action `p1PinFD R → TwistEnd.dga (p1SuccDataCU R)`. -/
def crossingSuccRhoA : (p1PinFD R).toDGA.Hom (TwistEnd.dga (p1SuccDataCU R)) :=
  (TwistEnd.pushHom (crossingSuccInclUL R) (p1SuccDataU R true)).comp
    ((p1SuccHom R true).comp (p1LocVHom R true))

private lemma te_val_mul {A : DifferentialGradedAlgebra.{0, 0} R} {α : Type} [Fintype α] [DecidableEq α]
    (T : TwistCol.Data A α) (M₁ M₂ : (TwistEnd.dga T).A) (j i : α) :
    TwistEnd.val T (M₁ * M₂) j i = ∑ l, TwistEnd.val T M₁ j l * TwistEnd.val T M₂ l i := rfl

private lemma te_val_add {A : DifferentialGradedAlgebra.{0, 0} R} {α : Type} [Fintype α] [DecidableEq α]
    (T : TwistCol.Data A α) (M₁ M₂ : (TwistEnd.dga T).A) (j i : α) :
    TwistEnd.val T (M₁ + M₂) j i = TwistEnd.val T M₁ j i + TwistEnd.val T M₂ j i := rfl

private lemma te_val_zero {A : DifferentialGradedAlgebra.{0, 0} R} {α : Type} [Fintype α] [DecidableEq α]
    (T : TwistCol.Data A α) (j i : α) :
    TwistEnd.val T (0 : (TwistEnd.dga T).A) j i = 0 := rfl

lemma crossingIdemR_comm_inclUL (x : SuccIdx) {m : ℤ} {a : (p1LocU R true).A}
    (ha : a ∈ (p1LocU R true).grading m) :
    (crossingShuffleUInclC R).toAlgebraHom ((psShuffleUInclR R).toAlgebraHom ((p1SuccDataU R true).f x)) *
        (crossingSuccInclUL R).toAlgebraHom a =
      (crossingSuccInclUL R).toAlgebraHom a *
        (crossingShuffleUInclC R).toAlgebraHom ((psShuffleUInclR R).toAlgebraHom ((p1SuccDataU R true).f x)) := by
  change (crossingShuffleUInclC R).toAlgebraHom _ * (crossingShuffleUInclC R).toAlgebraHom _ =
    (crossingShuffleUInclC R).toAlgebraHom _ * (crossingShuffleUInclC R).toAlgebraHom _
  rw [← map_mul, ← map_mul]
  congr 1
  have h := @shuffleInclL_comm_R R _ 8
    (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true))
    (p1DrinUData R) (p1DrinUIsPin R) (p1DrinU_pinFree R) m 0 a ((p1SuccDataU R true).f x)
    ha ((p1SuccDataU R true).f_mem x) (Or.inr ((p1SuccDataU_pinFree R).1 x))
  rw [mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul] at h
  exact h

/-- Embed a 1-coordinate matrix `N : TwistEnd.Mat (p1SuccDataCU R)` whose entries are cut on the
left by `1 ⊗ e_4` and on the right by `1 ⊗ e_5` into the `(.e, .h)` second-coordinate block of
`TwistEnd.Mat (crossingSuccDataU R)`. -/
def crossingSuccSliceMat (N : (TwistEnd.dga (p1SuccDataCU R)).A)
    (hL : ∀ j₁ i₁, crossingIdemRE R * TwistEnd.val (p1SuccDataCU R) N j₁ i₁ =
      TwistEnd.val (p1SuccDataCU R) N j₁ i₁)
    (hR : ∀ j₁ i₁, TwistEnd.val (p1SuccDataCU R) N j₁ i₁ * crossingIdemRH R =
      TwistEnd.val (p1SuccDataCU R) N j₁ i₁) :
    (TwistEnd.dga (crossingSuccDataU R)).A :=
  ⟨Matrix.of fun j i ↦
      if j.2 = .e ∧ i.2 = .h then TwistEnd.val (p1SuccDataCU R) N j.1 i.1 else 0,
   fun ⟨j₁, j₂⟩ ⟨i₁, i₂⟩ ↦ by
    dsimp only [Matrix.of_apply]
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩
      have hfE : (crossingSuccDataU R).f (j₁, .e) =
          (p1SuccDataCU R).f j₁ * crossingIdemRE R :=
        (crossingShuffleUInclC R).toAlgebraHom.map_mul _ _
      have hfH : (crossingSuccDataU R).f (i₁, .h) =
          crossingIdemRH R * (p1SuccDataCU R).f i₁ := by
        have hm : (crossingSuccDataU R).f (i₁, .h) =
            (p1SuccDataCU R).f i₁ * crossingIdemRH R :=
          (crossingShuffleUInclC R).toAlgebraHom.map_mul _ _
        exact hm.trans (crossingIdemR_comm_inclUL R .h ((p1SuccDataU R true).f_mem i₁)).symm
      constructor
      · rw [hfE, mul_assoc, hL j₁ i₁, (N.cut j₁ i₁).1]
      · rw [hfH, ← mul_assoc, hR j₁ i₁, (N.cut j₁ i₁).2]
    · exact ⟨mul_zero _, zero_mul _⟩⟩

lemma crossingSuccSliceMat_val (N : TwistEnd.Mat (p1SuccDataCU R)) (hL hR)
    (j i : SuccIdx × SuccIdx) :
    TwistEnd.val (crossingSuccDataU R) (crossingSuccSliceMat R N hL hR) j i =
      if j.2 = .e ∧ i.2 = .h then TwistEnd.val (p1SuccDataCU R) N j.1 i.1 else 0 := rfl

lemma crossingSuccSliceMat_mem {m : ℤ} {N : TwistEnd.Mat (p1SuccDataCU R)}
    (hN : N ∈ (TwistEnd.dga (p1SuccDataCU R)).grading m) (hL hR) :
    crossingSuccSliceMat R N hL hR ∈ (TwistEnd.dga (crossingSuccDataU R)).grading m := by
  intro ⟨j₁, j₂⟩ ⟨i₁, i₂⟩
  change (if j₂ = .e ∧ i₂ = .h then TwistEnd.val (p1SuccDataCU R) N j₁ i₁ else 0) ∈ _
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    have hdeg : m + (p1SuccDataCU R).deg i₁ - (p1SuccDataCU R).deg j₁ =
        m + (crossingSuccDataU R).deg (i₁, .h) - (crossingSuccDataU R).deg (j₁, .e) := by
      change m + i₁.deg - j₁.deg = m + (i₁.deg + 0) - (j₁.deg + 0); omega
    exact hdeg ▸ hN j₁ i₁
  · exact Submodule.zero_mem _

private lemma p1SuccDelta_e_left (i : SuccIdx) : p1SuccDelta R true .e i = 0 := by
  cases i <;> rfl

private lemma p1SuccDelta_h_right (j : SuccIdx) : p1SuccDelta R true j .h = 0 := by
  cases j <;> rfl

lemma crossingSuccSliceMat_d {m : ℤ} {N : TwistEnd.Mat (p1SuccDataCU R)}
    (hN : N ∈ (TwistEnd.dga (p1SuccDataCU R)).grading m) (hL hR)
    (hdL : ∀ j₁ i₁, crossingIdemRE R * TwistEnd.val (p1SuccDataCU R) ((TwistEnd.dga (p1SuccDataCU R)).d N) j₁ i₁ =
      TwistEnd.val (p1SuccDataCU R) ((TwistEnd.dga (p1SuccDataCU R)).d N) j₁ i₁)
    (hdR : ∀ j₁ i₁, TwistEnd.val (p1SuccDataCU R) ((TwistEnd.dga (p1SuccDataCU R)).d N) j₁ i₁ * crossingIdemRH R =
      TwistEnd.val (p1SuccDataCU R) ((TwistEnd.dga (p1SuccDataCU R)).d N) j₁ i₁) :
    (TwistEnd.dga (crossingSuccDataU R)).d (crossingSuccSliceMat R N hL hR) =
      crossingSuccSliceMat R ((TwistEnd.dga (p1SuccDataCU R)).d N) hdL hdR := by
  refine TwistEnd.ext (crossingSuccDataU R) fun ⟨j₁, j₂⟩ ⟨l₁, l₂⟩ ↦ ?_
  rw [show (TwistEnd.dga (crossingSuccDataU R)).d _ = TwistEnd.dLin (crossingSuccDataU R) _ from rfl,
    TwistEnd.val_dLin_homog (crossingSuccDataU R) (crossingSuccSliceMat_mem R hN hL hR),
    crossingSuccSliceMat_val]
  simp only [Fintype.sum_prod_type, crossingSuccSliceMat_val]
  have hδ_e : ∀ (a₁ b₁ a₂ : SuccIdx),
      (crossingSuccDataU R).δ (a₁, a₂) (b₁, .e) =
        if a₂ = .e then (p1SuccDataCU R).δ a₁ b₁ * crossingIdemRE R else 0 := fun a₁ b₁ a₂ ↦ by
    have h0 : (TwistCol.push (psShuffleUInclR R) (p1SuccDataU R true)).δ a₂ .e = 0 := by
      change (psShuffleUInclR R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom (p1SuccDelta R true a₂ .e)) = 0
      cases a₂ <;> simp [p1SuccDelta]
    change (crossingShuffleUInclC R).toAlgebraHom
      (TwistCol.commProdDelta (TwistCol.push (psShuffleUInclL R) (p1SuccDataU R true))
        (TwistCol.push (psShuffleUInclR R) (p1SuccDataU R true)) (a₁, a₂) (b₁, .e)) = _
    dsimp only [TwistCol.commProdDelta]
    rw [h0]
    by_cases ha : a₂ = .e
    · subst ha
      rw [ite_eq_left rfl, ite_eq_left rfl]
      have h2 : (if a₁ = b₁ then ((TwistCol.push (psShuffleUInclL R) (p1SuccDataU R true)).deg b₁).negOnePow.1 •
          ((TwistCol.push (psShuffleUInclL R) (p1SuccDataU R true)).f b₁ * (0 : (psShuffleU R).A)) else 0) = 0 := by
        split_ifs <;> simp
      rw [h2, add_zero]
      have hs : ((TwistCol.push (psShuffleUInclR R) (p1SuccDataU R true)).deg .e *
          ((TwistCol.push (psShuffleUInclL R) (p1SuccDataU R true)).deg b₁ -
            (TwistCol.push (psShuffleUInclL R) (p1SuccDataU R true)).deg a₁ + 1)).negOnePow.1 = 1 := by
        change ((0 * (b₁.deg - a₁.deg + 1) : ℤ).negOnePow : ℤ) = 1; simp
      rw [hs, one_zsmul]
      exact (crossingShuffleUInclC R).toAlgebraHom.map_mul _ _
    · rw [ite_eq_right ha, ite_eq_right ha, zero_add]
      have h2 : (if a₁ = b₁ then ((TwistCol.push (psShuffleUInclL R) (p1SuccDataU R true)).deg b₁).negOnePow.1 •
          ((TwistCol.push (psShuffleUInclL R) (p1SuccDataU R true)).f b₁ * (0 : (psShuffleU R).A)) else 0) = 0 := by
        split_ifs <;> simp
      rw [h2, map_zero]
  have hδ_h : ∀ (a₁ b₁ b₂ : SuccIdx),
      (crossingSuccDataU R).δ (a₁, .h) (b₁, b₂) =
        if b₂ = .h then crossingIdemRH R * (p1SuccDataCU R).δ a₁ b₁ else 0 := fun a₁ b₁ b₂ ↦ by
    have h0 : (TwistCol.push (psShuffleUInclR R) (p1SuccDataU R true)).δ .h b₂ = 0 := by
      change (psShuffleUInclR R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom (p1SuccDelta R true .h b₂)) = 0
      cases b₂ <;> simp [p1SuccDelta]
    change (crossingShuffleUInclC R).toAlgebraHom
      (TwistCol.commProdDelta (TwistCol.push (psShuffleUInclL R) (p1SuccDataU R true))
        (TwistCol.push (psShuffleUInclR R) (p1SuccDataU R true)) (a₁, .h) (b₁, b₂)) = _
    dsimp only [TwistCol.commProdDelta]
    rw [h0]
    by_cases hb : b₂ = .h
    · subst hb
      rw [ite_eq_left rfl, ite_eq_left rfl]
      have h2 : (if a₁ = b₁ then ((TwistCol.push (psShuffleUInclL R) (p1SuccDataU R true)).deg b₁).negOnePow.1 •
          ((TwistCol.push (psShuffleUInclL R) (p1SuccDataU R true)).f b₁ * (0 : (psShuffleU R).A)) else 0) = 0 := by
        split_ifs <;> simp
      rw [h2, add_zero]
      have hs : ((TwistCol.push (psShuffleUInclR R) (p1SuccDataU R true)).deg .h *
          ((TwistCol.push (psShuffleUInclL R) (p1SuccDataU R true)).deg b₁ -
            (TwistCol.push (psShuffleUInclL R) (p1SuccDataU R true)).deg a₁ + 1)).negOnePow.1 = 1 := by
        change ((0 * (b₁.deg - a₁.deg + 1) : ℤ).negOnePow : ℤ) = 1; simp
      rw [hs, one_zsmul]
      exact ((crossingShuffleUInclC R).toAlgebraHom.map_mul _ _).trans
        (crossingIdemR_comm_inclUL R .h ((p1SuccDataU R true).δ_mem a₁ b₁)).symm
    · rw [ite_eq_right (Ne.symm hb), ite_eq_right hb, zero_add]
      have h2 : (if a₁ = b₁ then ((TwistCol.push (psShuffleUInclL R) (p1SuccDataU R true)).deg b₁).negOnePow.1 •
          ((TwistCol.push (psShuffleUInclL R) (p1SuccDataU R true)).f b₁ * (0 : (psShuffleU R).A)) else 0) = 0 := by
        split_ifs <;> simp
      rw [h2, map_zero]
  by_cases h2 : j₂ = .e ∧ l₂ = .h
  · rcases h2 with ⟨rfl, rfl⟩
    rw [ite_eq_left ⟨rfl, rfl⟩,
      show (TwistEnd.dga (p1SuccDataCU R)).d N = TwistEnd.dLin (p1SuccDataCU R) N from rfl,
      TwistEnd.val_dLin_homog (p1SuccDataCU R) hN j₁ l₁]
    have hsL : ∀ i₁, ∑ i₂ : SuccIdx,
        (crossingSuccDataU R).δ (j₁, .e) (i₁, i₂) *
          (if i₂ = .e ∧ SuccIdx.h = .h then TwistEnd.val (p1SuccDataCU R) N i₁ l₁ else 0) =
        (p1SuccDataCU R).δ j₁ i₁ * TwistEnd.val (p1SuccDataCU R) N i₁ l₁ := fun i₁ ↦ by
      rw [Finset.sum_eq_single .e (fun i₂ _ hi₂ ↦ by simp [hi₂]) (by simp),
        ite_eq_left ⟨rfl, rfl⟩, hδ_e, ite_eq_left rfl, mul_assoc, hL]
    have hsR : ∀ i₁, ∑ i₂ : SuccIdx,
        (if SuccIdx.e = .e ∧ i₂ = .h then TwistEnd.val (p1SuccDataCU R) N j₁ i₁ else 0) *
          (crossingSuccDataU R).δ (i₁, i₂) (l₁, .h) =
        TwistEnd.val (p1SuccDataCU R) N j₁ i₁ * (p1SuccDataCU R).δ i₁ l₁ := fun i₁ ↦ by
      rw [Finset.sum_eq_single .h (fun i₂ _ hi₂ ↦ by simp [hi₂]) (by simp),
        ite_eq_left ⟨rfl, rfl⟩, hδ_h, ite_eq_left rfl, ← mul_assoc, hR]
    refine congrArg₂ (· - ·) (congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun i₁ _ ↦ hsL i₁)
      (congrArg (· • _) (show TwistCol.sgn (crossingSuccDataU R) (j₁, .e) =
        TwistCol.sgn (p1SuccDataCU R) j₁ by
        change ((j₁.deg + 0 : ℤ).negOnePow : ℤ) = (j₁.deg.negOnePow : ℤ); rw [add_zero])))
      (congrArg _ (Finset.sum_congr rfl fun i₁ _ ↦ hsR i₁))
  · rw [ite_eq_right h2, map_zero, smul_zero]
    have hsL0 : ∑ i₁ : SuccIdx, ∑ i₂ : SuccIdx,
        (crossingSuccDataU R).δ (j₁, j₂) (i₁, i₂) *
          (if i₂ = .e ∧ l₂ = .h then TwistEnd.val (p1SuccDataCU R) N i₁ l₁ else 0) = 0 := by
      refine Finset.sum_eq_zero fun i₁ _ ↦ Finset.sum_eq_zero fun i₂ _ ↦ ?_
      split_ifs with hi
      · rw [hi.1, hδ_e, ite_eq_right (fun hj ↦ h2 ⟨hj, hi.2⟩), zero_mul]
      · exact mul_zero _
    have hsR0 : ∑ i₁ : SuccIdx, ∑ i₂ : SuccIdx,
        (if j₂ = .e ∧ i₂ = .h then TwistEnd.val (p1SuccDataCU R) N j₁ i₁ else 0) *
          (crossingSuccDataU R).δ (i₁, i₂) (l₁, l₂) = 0 := by
      refine Finset.sum_eq_zero fun i₁ _ ↦ Finset.sum_eq_zero fun i₂ _ ↦ ?_
      split_ifs with hi
      · rw [hi.2, hδ_h, ite_eq_right (fun hl ↦ h2 ⟨hi.1, hl⟩), mul_zero]
      · exact zero_mul _
    rw [hsL0, hsR0, add_zero, smul_zero, sub_zero, ite_eq_right h2]

/-- Single-entry matrix in `TwistEnd.Mat (p1SuccDataCU R)` from a generator `x` cut on the left by
`1 ⊗ e_4` and on the right by `1 ⊗ e_5`. -/
def crossingSuccGenMat (a b : SuccIdx) (x : (crossingShuffleU R).A) :
    (TwistEnd.dga (p1SuccDataCU R)).A :=
  TwistEnd.single (p1SuccDataCU R) a b x

/-- Explicit `.xy` generator lift in `TwistEnd.Mat (crossingSuccDataU R)` sending `((.e, .e), (.h, .h))`
to `crossingGenU R .xy`. -/
def crossingSuccXY : (TwistEnd.dga (crossingSuccDataU R)).A :=
  TwistEnd.single (crossingSuccDataU R) (.e, .e) (.h, .h) (crossingGenU R .xy)

/-- Explicit `.yy` generator lift in `TwistEnd.Mat (crossingSuccDataU R)` sending `((.h, .e), (.h, .h))`
to `crossingGenU R .yy`. -/
def crossingSuccYY : (TwistEnd.dga (crossingSuccDataU R)).A :=
  TwistEnd.single (crossingSuccDataU R) (.h, .e) (.h, .h) (crossingGenU R .yy)

/-- Explicit `.b5` generator lift in `TwistEnd.Mat (crossingSuccDataU R)` sending `((.h, .e), (.e, .h))`
to `crossingGenU R .b5`. -/
def crossingSuccB5 : (TwistEnd.dga (crossingSuccDataU R)).A :=
  TwistEnd.single (crossingSuccDataU R) (.h, .e) (.e, .h) (crossingGenU R .b5)

lemma crossingGenU_cut_re_rh (i : CrossingKIdx) :
    crossingIdemRE R * crossingGenU R i = crossingGenU R i ∧
    crossingGenU R i * crossingIdemRH R = crossingGenU R i := by
  have hl := freeExtGen_left (psShuffleUBasis R) (crossingFreeExtDataU R) i
  have hr := freeExtGen_right (psShuffleUBasis R) (crossingFreeExtDataU R) i
  constructor
  · have h_idem : (psShuffleUBasis R).idem (crossingKVertL i) =
        (psShuffleUInclL R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom (eP1 (withPin := true) R (crossingKLeft1 i))) *
        (psShuffleUInclR R).toAlgebraHom ((p1SuccDataU R true).f .e) := by
      refine (psShuffleUBasis_idem R (crossingKVertL i)).trans ?_
      refine (psShuffleUHom_idem R (crossingKLeft1 i) 4).trans ?_
      refine (@shuffleInclL_idem_mul_inclR_idem R _ 8
        (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true))
        (p1DrinUData R) (p1DrinUIsPin R) (p1DrinU_pinFree R) (crossingKLeft1 i) 4).symm.trans ?_
      exact congrArg₂ (· * ·)
        (congrArg (psShuffleUInclL R).toAlgebraHom
          (@drinInclAlg_vertexIdempotent R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true) _).symm)
        (congrArg (psShuffleUInclR R).toAlgebraHom
          (@drinInclAlg_vertexIdempotent R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true) _).symm)
    have hid : (crossingShuffleUInclC R).toAlgebraHom ((psShuffleUBasis R).idem (crossingKVertL i)) =
        crossingIdemRE R *
          (crossingSuccInclUL R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom (eP1 (withPin := true) R (crossingKLeft1 i))) :=
      (congrArg (crossingShuffleUInclC R).toAlgebraHom h_idem).trans
        (((crossingShuffleUInclC R).toAlgebraHom.map_mul _ _).trans
          (crossingIdemR_comm_inclUL R .e ((p1LocUHom R true).map_grading 0 _ (eP1_mem R (crossingKLeft1 i)))).symm)
    calc crossingIdemRE R * crossingGenU R i
        = crossingIdemRE R * ((crossingShuffleUInclC R).toAlgebraHom ((psShuffleUBasis R).idem (crossingKVertL i)) *
            crossingGenU R i) := congrArg _ hl.symm
      _ = (crossingIdemRE R * crossingIdemRE R) *
            ((crossingSuccInclUL R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom (eP1 (withPin := true) R (crossingKLeft1 i))) *
              crossingGenU R i) := by rw [hid]; simp only [mul_assoc]
      _ = (crossingShuffleUInclC R).toAlgebraHom ((psShuffleUBasis R).idem (crossingKVertL i)) *
            crossingGenU R i := by
          rw [show crossingIdemRE R * crossingIdemRE R = crossingIdemRE R by
            rw [← map_mul, ← map_mul, (p1SuccDataU R true).f_idem], ← mul_assoc, ← hid]
      _ = crossingGenU R i := hl
  · have h_idem : (psShuffleUBasis R).idem (crossingKVertR i) =
        (psShuffleUInclL R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom (eP1 (withPin := true) R (crossingKRight1 i))) *
        (psShuffleUInclR R).toAlgebraHom ((p1SuccDataU R true).f .h) := by
      refine (psShuffleUBasis_idem R (crossingKVertR i)).trans ?_
      refine (psShuffleUHom_idem R (crossingKRight1 i) 5).trans ?_
      refine (@shuffleInclL_idem_mul_inclR_idem R _ 8
        (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true))
        (p1DrinUData R) (p1DrinUIsPin R) (p1DrinU_pinFree R) (crossingKRight1 i) 5).symm.trans ?_
      exact congrArg₂ (· * ·)
        (congrArg (psShuffleUInclL R).toAlgebraHom
          (@drinInclAlg_vertexIdempotent R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true) _).symm)
        (congrArg (psShuffleUInclR R).toAlgebraHom
          (@drinInclAlg_vertexIdempotent R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true) _).symm)
    have hid : (crossingShuffleUInclC R).toAlgebraHom ((psShuffleUBasis R).idem (crossingKVertR i)) =
        (crossingSuccInclUL R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom (eP1 (withPin := true) R (crossingKRight1 i))) *
          crossingIdemRH R :=
      (congrArg (crossingShuffleUInclC R).toAlgebraHom h_idem).trans
        ((crossingShuffleUInclC R).toAlgebraHom.map_mul _ _)
    calc crossingGenU R i * crossingIdemRH R
        = (crossingGenU R i * (crossingShuffleUInclC R).toAlgebraHom ((psShuffleUBasis R).idem (crossingKVertR i))) *
            crossingIdemRH R := congrArg (· * _) hr.symm
      _ = (crossingGenU R i *
            (crossingSuccInclUL R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom (eP1 (withPin := true) R (crossingKRight1 i)))) *
            (crossingIdemRH R * crossingIdemRH R) := by rw [hid]; simp only [mul_assoc]
      _ = crossingGenU R i * (crossingShuffleUInclC R).toAlgebraHom ((psShuffleUBasis R).idem (crossingKVertR i)) := by
          rw [show crossingIdemRH R * crossingIdemRH R = crossingIdemRH R by
            rw [← map_mul, ← map_mul, (p1SuccDataU R true).f_idem], mul_assoc, ← hid]
      _ = crossingGenU R i := hr

private lemma crossingSuccBaseHom_envAct_slice {d : ℤ}
    (N : (TwistEnd.dga (p1SuccDataCU R)).A)
    (hL : ∀ j₁ i₁, crossingIdemRE R * TwistEnd.val (p1SuccDataCU R) N j₁ i₁ =
      TwistEnd.val (p1SuccDataCU R) N j₁ i₁)
    (hR : ∀ j₁ i₁, TwistEnd.val (p1SuccDataCU R) N j₁ i₁ * crossingIdemRH R =
      TwistEnd.val (p1SuccDataCU R) N j₁ i₁)
    (u : (Env.E (p1PinFD R).toDGA).A) (j i : SuccIdx × SuccIdx) :
    TwistEnd.val (crossingSuccDataU R)
        (envAct (TwistEnd.dga (crossingSuccDataU R)) d (crossingSuccSliceMat R N hL hR)
          ((envMap (crossingSuccBaseHom R)).toAlgebraHom
            ((envMap (psShuffleVHom R)).toAlgebraHom ((p1SliceEnv R).toLinearMap u)))) j i =
      if j.2 = .e ∧ i.2 = .h then
        TwistEnd.val (p1SuccDataCU R)
          (envAct (TwistEnd.dga (p1SuccDataCU R)) d N
            ((envMap (crossingSuccRhoA R)).toAlgebraHom u)) j.1 i.1
      else 0 := by
  induction u using Env.induction_pt (p1PinFD R).toDGA with
  | h0 => simp only [map_zero, te_val_zero]; split_ifs <;> rfl
  | hadd u₁ u₂ h₁ h₂ =>
    simp only [map_add, te_val_add, h₁, h₂]
    split_ifs
    · rfl
    · exact add_zero _
  | hpt p q r s hr hs =>
    let rC : (puncturedSquareFD R).toDGA.A :=
      (psIncl1 R).toAlgebraHom (r ᵍ⊗ₜ[R] (p1DiagFD R).idem (4 : Fin 8) :
        (p1PinFD R).toDGA.grading ᵍ⊗[R] (p1DiagFD R).toDGA.grading)
    let sC : (puncturedSquareFD R).toDGA.A :=
      (psIncl1 R).toAlgebraHom (s ᵍ⊗ₜ[R] (p1DiagFD R).idem (5 : Fin 8) :
        (p1PinFD R).toDGA.grading ᵍ⊗[R] (p1DiagFD R).toDGA.grading)
    rw [show (p1SliceEnv R).toLinearMap (Env.pt (p1PinFD R).toDGA r s) =
        Env.pt (puncturedSquareFD R).toDGA rC sC from Env.liftE_pt _ _ r s,
      envMap_pt, envMap_pt, envMap_pt]
    have hr_slice : (crossingSuccBaseHom R).toAlgebraHom ((psShuffleVHom R).toAlgebraHom rC) ∈
        (TwistEnd.dga (crossingSuccDataU R)).grading p := by
      have hm := DifferentialGradedAlgebra.tmul_mem_grading (p1PinFD R).toDGA (p1DiagFD R).toDGA
        p 0 r ((p1DiagFD R).idem (4 : Fin 8)) hr (eP1_mem (withPin := false) R 4)
      rw [add_zero] at hm
      exact (crossingSuccBaseHom R).map_grading p _ ((psShuffleVHom R).map_grading p _ ((psIncl1 R).map_grading p _ hm))
    rw [envAct_pt_of_mem _ d _ hr_slice,
      envAct_pt_of_mem _ d _ ((crossingSuccRhoA R).map_grading p r hr)]
    change ((p * d).negOnePow : ℤ) • TwistEnd.val (crossingSuccDataU R)
        ((crossingSuccBaseHom R).toAlgebraHom ((psShuffleVHom R).toAlgebraHom rC) *
          crossingSuccSliceMat R N hL hR *
          (crossingSuccBaseHom R).toAlgebraHom ((psShuffleVHom R).toAlgebraHom sC)) j i =
      if j.2 = .e ∧ i.2 = .h then
        ((p * d).negOnePow : ℤ) • TwistEnd.val (p1SuccDataCU R)
          ((crossingSuccRhoA R).toAlgebraHom r * N * (crossingSuccRhoA R).toAlgebraHom s) j.1 i.1
      else 0
    have hmul : TwistEnd.val (crossingSuccDataU R)
        ((crossingSuccBaseHom R).toAlgebraHom ((psShuffleVHom R).toAlgebraHom rC) *
          crossingSuccSliceMat R N hL hR *
          (crossingSuccBaseHom R).toAlgebraHom ((psShuffleVHom R).toAlgebraHom sC)) j i =
        if j.2 = .e ∧ i.2 = .h then
          TwistEnd.val (p1SuccDataCU R)
            ((crossingSuccRhoA R).toAlgebraHom r * N * (crossingSuccRhoA R).toAlgebraHom s) j.1 i.1
        else 0 := by
      rw [te_val_mul, Fintype.sum_prod_type]
      simp_rw [te_val_mul, Fintype.sum_prod_type, crossingSuccBaseHom_val,
        show ∀ x : (puncturedSquareFD R).toDGA.A,
          (psSuccHom R).toAlgebraHom ((psShuffleVHom R).toAlgebraHom x) =
            ((psSuccHom R).comp (psShuffleVHom R)).toAlgebraHom x from fun _ ↦ rfl]
      have hrE : ∀ a b, TwistEnd.val (psSuccDataU R)
          (((psSuccHom R).comp (psShuffleVHom R)).toAlgebraHom rC) a b =
          if a.2 = .e ∧ b.2 = .e then
            (psShuffleUInclL R).toAlgebraHom (TwistEnd.val (p1SuccDataU R true)
              ((p1SuccHom R true).toAlgebraHom ((p1LocVHom R true).toAlgebraHom r)) a.1 b.1) *
            (psShuffleUInclR R).toAlgebraHom ((p1SuccDataU R true).f .e)
          else 0 := fun a b ↦ (psSuccHom_e_h_slice R r a b).1
      have hsH : ∀ a b, TwistEnd.val (psSuccDataU R)
          (((psSuccHom R).comp (psShuffleVHom R)).toAlgebraHom sC) a b =
          if a.2 = .h ∧ b.2 = .h then
            (psShuffleUInclL R).toAlgebraHom (TwistEnd.val (p1SuccDataU R true)
              ((p1SuccHom R true).toAlgebraHom ((p1LocVHom R true).toAlgebraHom s)) a.1 b.1) *
            (psShuffleUInclR R).toAlgebraHom ((p1SuccDataU R true).f .h)
          else 0 := fun a b ↦ (psSuccHom_e_h_slice R s a b).2.1
      simp only [hrE, hsH, crossingSuccSliceMat_val]
      by_cases h2 : j.2 = .e ∧ i.2 = .h
      · rw [ite_eq_left h2, h2.1, h2.2]
        refine (Finset.sum_congr rfl fun m₁ _ ↦ ?_).trans
          (te_val_mul R (p1SuccDataCU R) ((crossingSuccRhoA R).toAlgebraHom r * N)
            ((crossingSuccRhoA R).toAlgebraHom s) j.1 i.1).symm
        rw [Finset.sum_eq_single .h (fun m₂ _ hm₂ ↦ by simp [hm₂]) (by simp),
          ite_eq_left ⟨rfl, rfl⟩,
          te_val_mul R (p1SuccDataCU R) ((crossingSuccRhoA R).toAlgebraHom r) N j.1 m₁]
        have hinner : ∑ l₁ : SuccIdx, ∑ l₂ : SuccIdx,
            (crossingShuffleUInclC R).toAlgebraHom
              (if SuccIdx.e = .e ∧ l₂ = .e then
                (psShuffleUInclL R).toAlgebraHom (TwistEnd.val (p1SuccDataU R true)
                  ((p1SuccHom R true).toAlgebraHom ((p1LocVHom R true).toAlgebraHom r)) j.1 l₁) *
                (psShuffleUInclR R).toAlgebraHom ((p1SuccDataU R true).f .e)
              else 0) *
            (if l₂ = .e ∧ SuccIdx.h = .h then TwistEnd.val (p1SuccDataCU R) N l₁ m₁ else 0) =
            ∑ l₁ : SuccIdx, TwistEnd.val (p1SuccDataCU R) ((crossingSuccRhoA R).toAlgebraHom r) j.1 l₁ *
              TwistEnd.val (p1SuccDataCU R) N l₁ m₁ := by
          refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
          rw [Finset.sum_eq_single .e (fun l₂ _ hl₂ ↦ by simp [hl₂]) (by simp),
            ite_eq_left ⟨rfl, rfl⟩, ite_eq_left ⟨rfl, rfl⟩, map_mul, mul_assoc, hL l₁ m₁]
          rfl
        rw [hinner, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
        rw [map_mul]
        have hcm := crossingIdemR_comm_inclUL R .h
          ((p1SuccHom R true).map_grading q _ ((p1LocVHom R true).map_grading q s hs) m₁ i.1)
        exact (congrArg₂ (· * ·) rfl hcm.symm).trans (by
          change (TwistEnd.val (p1SuccDataCU R) ((crossingSuccRhoA R).toAlgebraHom r) j.1 l₁ *
              TwistEnd.val (p1SuccDataCU R) N l₁ m₁) *
            (crossingIdemRH R * TwistEnd.val (p1SuccDataCU R) ((crossingSuccRhoA R).toAlgebraHom s) m₁ i.1) = _
          rw [mul_assoc, ← mul_assoc (TwistEnd.val (p1SuccDataCU R) N l₁ m₁), hR l₁ m₁, ← mul_assoc])
      · rw [ite_eq_right h2]
        refine Finset.sum_eq_zero fun m₁ _ ↦ Finset.sum_eq_zero fun m₂ _ ↦ ?_
        by_cases hi : i.2 = .h
        · by_cases hm : m₂ = .h
          · refine (congrArg (· * _) (Finset.sum_eq_zero fun l₁ _ ↦ Finset.sum_eq_zero fun l₂ _ ↦ ?_)).trans (zero_mul _)
            rw [ite_eq_right (fun h ↦ h2 ⟨h.1, hi⟩), map_zero, zero_mul]
          · simp [hm]
        · simp [hi]
    rw [hmul]
    split_ifs <;> simp

/-- 1-coordinate lift data reducing `CrossingKLift R` to a matrix family in
`TwistEnd.Mat (p1SuccDataCU R)` (purely in the first coordinate, over `Env.E (p1PinFD R)`). -/
structure CrossingP1Lift where
  N : CrossingKIdx → (TwistEnd.dga (p1SuccDataCU R)).A
  N_mem : ∀ i, N i ∈ (TwistEnd.dga (p1SuccDataCU R)).grading ((p1ConeData R).deg i)
  N_cut_e : ∀ i j₁ i₁, crossingIdemRE R * TwistEnd.val (p1SuccDataCU R) (N i) j₁ i₁ =
    TwistEnd.val (p1SuccDataCU R) (N i) j₁ i₁
  N_cut_h : ∀ i j₁ i₁, TwistEnd.val (p1SuccDataCU R) (N i) j₁ i₁ * crossingIdemRH R =
    TwistEnd.val (p1SuccDataCU R) (N i) j₁ i₁
  N_left : ∀ i, (crossingSuccRhoA R).toAlgebraHom ((p1PinFD R).idem (crossingKLeft1 i : Fin 8)) * N i = N i
  N_right : ∀ i, N i * (crossingSuccRhoA R).toAlgebraHom ((p1PinFD R).idem (crossingKRight1 i : Fin 8)) = N i
  N_d : ∀ i, (TwistEnd.dga (p1SuccDataCU R)).d (N i) =
    ((if i = .xy then
      TwistEnd.single (p1SuccDataCU R) .e .h
        ((crossingShuffleUInclC R).toAlgebraHom ((psShuffleUHom R).toAlgebraHom (psOmega R)))
    else 0) : (TwistEnd.dga (p1SuccDataCU R)).A) +
    ∑ j, envAct (TwistEnd.dga (p1SuccDataCU R)) ((p1ConeData R).deg j) (N j)
      ((envMap (crossingSuccRhoA R)).toAlgebraHom ((p1ConeData R).δ j i))

set_option maxHeartbeats 800000 in
/-- Convert a 1-coordinate `CrossingP1Lift R` into a full 2-coordinate `CrossingKLift R`. -/
def crossingKLiftOfP1 {R : Type} [CommRing R] (L : CrossingP1Lift R) : CrossingKLift R where
  κ i := crossingSuccSliceMat R (L.N i) (L.N_cut_e i) (L.N_cut_h i)
  κ_mem i := crossingSuccSliceMat_mem R (L.N_mem i) (L.N_cut_e i) (L.N_cut_h i)
  κ_left i := by
    refine TwistEnd.ext (crossingSuccDataU R) fun j l ↦ ?_
    rw [te_val_mul, Fintype.sum_prod_type]
    have hidV : ∀ a b, TwistEnd.val (crossingSuccDataU R)
        ((crossingSuccBaseHom R).toAlgebraHom ((psShuffleVBasis R).idem (crossingKVertL i))) a b =
        (crossingShuffleUInclC R).toAlgebraHom
          (if a.2 = .e ∧ b.2 = .e then
            (psShuffleUInclL R).toAlgebraHom (TwistEnd.val (p1SuccDataU R true)
              ((p1SuccHom R true).toAlgebraHom ((p1LocVHom R true).toAlgebraHom
                ((p1PinFD R).idem (crossingKLeft1 i : Fin 8)))) a.1 b.1) *
            (psShuffleUInclR R).toAlgebraHom ((p1SuccDataU R true).f .e)
          else 0) := fun a b ↦ by
      rw [crossingSuccBaseHom_val, psShuffleVBasis_idem]
      congr 1
      have hs : (p1Slice R 4).toLinearMap ((p1PinFD R).idem (crossingKLeft1 i : Fin 8)) =
          (puncturedSquareFD R).idem (crossingKVertL i) := p1Slice_idem R 4 (crossingKLeft1 i)
      have hev := (psSuccHom_e_h_slice R ((p1PinFD R).idem (crossingKLeft1 i : Fin 8)) a b).1
      rw [← hs]; exact hev
    simp only [hidV, crossingSuccSliceMat_val]
    by_cases h2 : j.2 = .e ∧ l.2 = .h
    · rw [ite_eq_left h2, h2.1, h2.2]
      have hL := congrArg (fun M ↦ TwistEnd.val (p1SuccDataCU R) M j.1 l.1) (L.N_left i)
      refine (Finset.sum_congr rfl fun m₁ _ ↦ ?_).trans hL
      rw [Finset.sum_eq_single .e (fun m₂ _ hm₂ ↦ by simp [hm₂]) (by simp),
        ite_eq_left ⟨rfl, rfl⟩, ite_eq_left ⟨rfl, rfl⟩, map_mul]
      change (TwistEnd.val (p1SuccDataCU R) ((crossingSuccRhoA R).toAlgebraHom _) j.1 m₁ * crossingIdemRE R) *
        TwistEnd.val (p1SuccDataCU R) (L.N i) m₁ l.1 = _
      rw [mul_assoc, L.N_cut_e]
    · rw [ite_eq_right h2]
      refine Finset.sum_eq_zero fun m₁ _ ↦ Finset.sum_eq_zero fun m₂ _ ↦ ?_
      split_ifs with h1 h3
      · exact (h2 ⟨h1.1, h3.2⟩).elim
      · exact mul_zero _
      · exact (congrArg (· * _) (map_zero _)).trans (zero_mul _)
      · exact mul_zero _
  κ_right i := by
    refine TwistEnd.ext (crossingSuccDataU R) fun j l ↦ ?_
    rw [te_val_mul, Fintype.sum_prod_type]
    have hidV : ∀ a b, TwistEnd.val (crossingSuccDataU R)
        ((crossingSuccBaseHom R).toAlgebraHom ((psShuffleVBasis R).idem (crossingKVertR i))) a b =
        (crossingShuffleUInclC R).toAlgebraHom
          (if a.2 = .h ∧ b.2 = .h then
            (psShuffleUInclL R).toAlgebraHom (TwistEnd.val (p1SuccDataU R true)
              ((p1SuccHom R true).toAlgebraHom ((p1LocVHom R true).toAlgebraHom
                ((p1PinFD R).idem (crossingKRight1 i : Fin 8)))) a.1 b.1) *
            (psShuffleUInclR R).toAlgebraHom ((p1SuccDataU R true).f .h)
          else 0) := fun a b ↦ by
      rw [crossingSuccBaseHom_val, psShuffleVBasis_idem]
      congr 1
      have hs : (p1Slice R 5).toLinearMap ((p1PinFD R).idem (crossingKRight1 i : Fin 8)) =
          (puncturedSquareFD R).idem (crossingKVertR i) := p1Slice_idem R 5 (crossingKRight1 i)
      have hev := (psSuccHom_e_h_slice R ((p1PinFD R).idem (crossingKRight1 i : Fin 8)) a b).2.1
      rw [← hs]; exact hev
    simp only [hidV, crossingSuccSliceMat_val]
    by_cases h2 : j.2 = .e ∧ l.2 = .h
    · rw [ite_eq_left h2, h2.1, h2.2]
      have hR := congrArg (fun M ↦ TwistEnd.val (p1SuccDataCU R) M j.1 l.1) (L.N_right i)
      refine (Finset.sum_congr rfl fun m₁ _ ↦ ?_).trans hR
      rw [Finset.sum_eq_single .h (fun m₂ _ hm₂ ↦ by simp [hm₂]) (by simp),
        ite_eq_left ⟨rfl, rfl⟩, ite_eq_left ⟨rfl, rfl⟩, map_mul]
      have hcm := crossingIdemR_comm_inclUL R .h
        ((p1SuccHom R true).map_grading 0 _
          ((p1LocVHom R true).map_grading 0 _ ((p1PinFD R).idem_deg0 (crossingKRight1 i : Fin 8))) m₁ l.1)
      exact (congrArg (TwistEnd.val (p1SuccDataCU R) (L.N i) j.1 m₁ * ·) hcm.symm).trans (by
        change TwistEnd.val (p1SuccDataCU R) (L.N i) j.1 m₁ *
          (crossingIdemRH R * TwistEnd.val (p1SuccDataCU R) ((crossingSuccRhoA R).toAlgebraHom _) m₁ l.1) = _
        rw [← mul_assoc, L.N_cut_h])
    · rw [ite_eq_right h2]
      refine Finset.sum_eq_zero fun m₁ _ ↦ Finset.sum_eq_zero fun m₂ _ ↦ ?_
      split_ifs with h1 h3
      · exact (h2 ⟨h1.1, h3.2⟩).elim
      · exact (congrArg (_ * ·) (map_zero _)).trans (mul_zero _)
      · exact zero_mul _
      · exact zero_mul _
  κ_d i := by
    have hdL : ∀ j₁ i₁, crossingIdemRE R *
        TwistEnd.val (p1SuccDataCU R) ((TwistEnd.dga (p1SuccDataCU R)).d (L.N i)) j₁ i₁ =
        TwistEnd.val (p1SuccDataCU R) ((TwistEnd.dga (p1SuccDataCU R)).d (L.N i)) j₁ i₁ := fun j₁ i₁ ↦ by
      rw [show (TwistEnd.dga (p1SuccDataCU R)).d (L.N i) = TwistEnd.dLin (p1SuccDataCU R) (L.N i) from rfl,
        TwistEnd.val_dLin_homog (p1SuccDataCU R) (L.N_mem i) j₁ i₁,
        mul_sub, mul_add, Finset.mul_sum, mul_smul_comm, mul_smul_comm, Finset.mul_sum]
      refine congrArg₂ (· - ·) (congrArg₂ (· + ·) ?_ ?_) ?_
      · refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
        rw [← mul_assoc]
        exact (congrArg (· * _) (crossingIdemR_comm_inclUL R .e ((p1SuccDataU R true).δ_mem j₁ m₁))).trans
          ((mul_assoc _ _ _).trans (congrArg _ (L.N_cut_e i m₁ i₁)))
      · refine congrArg _ ?_
        have hl := (crossingShuffleU R).leibniz 0 _ (crossingIdemRE R)
          (TwistEnd.val (p1SuccDataCU R) (L.N i) j₁ i₁)
          ((crossingShuffleUInclC R).map_grading 0 _ ((psShuffleUInclR R).map_grading 0 _ ((p1SuccDataU R true).f_mem .e)))
          (L.N_mem i j₁ i₁)
        rw [L.N_cut_e, ← (crossingShuffleUInclC R).map_d, ← (psShuffleUInclR R).map_d,
          (p1SuccDataU R true).f_d, map_zero, map_zero, zero_mul, zero_add,
          Int.negOnePow_zero, Units.val_one, one_zsmul] at hl
        exact hl.symm
      · refine congrArg _ (Finset.sum_congr rfl fun m₁ _ ↦ ?_)
        rw [← mul_assoc, L.N_cut_e]
    have hdR : ∀ j₁ i₁,
        TwistEnd.val (p1SuccDataCU R) ((TwistEnd.dga (p1SuccDataCU R)).d (L.N i)) j₁ i₁ * crossingIdemRH R =
        TwistEnd.val (p1SuccDataCU R) ((TwistEnd.dga (p1SuccDataCU R)).d (L.N i)) j₁ i₁ := fun j₁ i₁ ↦ by
      rw [show (TwistEnd.dga (p1SuccDataCU R)).d (L.N i) = TwistEnd.dLin (p1SuccDataCU R) (L.N i) from rfl,
        TwistEnd.val_dLin_homog (p1SuccDataCU R) (L.N_mem i) j₁ i₁,
        sub_mul, add_mul, Finset.sum_mul, smul_mul_assoc, smul_mul_assoc, Finset.sum_mul]
      refine congrArg₂ (· - ·) (congrArg₂ (· + ·) ?_ ?_) ?_
      · refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
        rw [mul_assoc, L.N_cut_h]
      · refine congrArg _ ?_
        have hl := (crossingShuffleU R).leibniz _ 0
          (TwistEnd.val (p1SuccDataCU R) (L.N i) j₁ i₁) (crossingIdemRH R)
          (L.N_mem i j₁ i₁)
          ((crossingShuffleUInclC R).map_grading 0 _ ((psShuffleUInclR R).map_grading 0 _ ((p1SuccDataU R true).f_mem .h)))
        rw [L.N_cut_h, ← (crossingShuffleUInclC R).map_d, ← (psShuffleUInclR R).map_d,
          (p1SuccDataU R true).f_d, map_zero, map_zero, mul_zero, smul_zero, add_zero] at hl
        exact hl.symm
      · refine congrArg _ (Finset.sum_congr rfl fun m₁ _ ↦ ?_)
        rw [mul_assoc]
        exact (congrArg (_ * ·) (crossingIdemR_comm_inclUL R .h ((p1SuccDataU R true).δ_mem m₁ i₁)).symm).trans
          ((mul_assoc _ _ _).symm.trans (congrArg (· * _) (L.N_cut_h i j₁ m₁)))
    refine TwistEnd.ext (crossingSuccDataU R) fun j l ↦ ?_
    rw [crossingSuccSliceMat_d R (L.N_mem i) (L.N_cut_e i) (L.N_cut_h i) hdL hdR,
      crossingSuccSliceMat_val, L.N_d i, te_val_add, TwistEnd.val_sum,
      te_val_add, TwistEnd.val_sum]
    have hω_eq : (if j.2 = .e ∧ l.2 = .h then
        TwistEnd.val (p1SuccDataCU R)
          (if i = .xy then
            TwistEnd.single (p1SuccDataCU R) .e .h
              ((crossingShuffleUInclC R).toAlgebraHom ((psShuffleUHom R).toAlgebraHom (psOmega R)))
          else 0) j.1 l.1 else 0) =
        TwistEnd.val (crossingSuccDataU R)
          ((crossingSuccBaseHom R).toAlgebraHom ((crossingFreeExtDataV R).ω i)) j l := by
      by_cases hi : i = .xy
      · subst hi
        rw [ite_eq_left rfl]
        change (if j.2 = .e ∧ l.2 = .h then _ else 0) =
          TwistEnd.val (crossingSuccDataU R)
            ((crossingSuccBaseHom R).toAlgebraHom ((psShuffleVHom R).toAlgebraHom (psOmega R))) j l
        rw [crossingSuccBaseHom_psOmega R j l]
        change (if j.2 = .e ∧ l.2 = .h then
            if j.1 = .e ∧ l.1 = .h then (p1SuccDataCU R).f .e * _ * (p1SuccDataCU R).f .h else 0 else 0) = _
        have hcut : (p1SuccDataCU R).f .e *
            (crossingShuffleUInclC R).toAlgebraHom ((psShuffleUHom R).toAlgebraHom (psOmega R)) *
            (p1SuccDataCU R).f .h =
            (crossingShuffleUInclC R).toAlgebraHom ((psShuffleUHom R).toAlgebraHom (psOmega R)) := by
          have hl := crossingKOmega_left R .xy
          have hr := crossingKOmega_right R .xy
          change (puncturedSquareFD R).idem (crossingKVertL .xy) * psOmega R = psOmega R at hl
          change psOmega R * (puncturedSquareFD R).idem (crossingKVertR .xy) = psOmega R at hr
          have hl' : (p1SuccDataCU R).f .e *
              (crossingShuffleUInclC R).toAlgebraHom ((psShuffleUHom R).toAlgebraHom (psOmega R)) =
              (crossingShuffleUInclC R).toAlgebraHom ((psShuffleUHom R).toAlgebraHom (psOmega R)) := by
            conv_lhs => rw [← hl, map_mul, map_mul]
            change (crossingShuffleUInclC R).toAlgebraHom _ *
              ((crossingShuffleUInclC R).toAlgebraHom _ * _) = _
            rw [← mul_assoc, ← map_mul]
            have hi44 : (psShuffleUHom R).toAlgebraHom ((puncturedSquareFD R).idem (crossingKVertL .xy)) =
                (psShuffleUInclL R).toAlgebraHom ((p1SuccDataU R true).f .e) *
                  (psShuffleUInclR R).toAlgebraHom ((p1SuccDataU R true).f .e) := by
              refine (psShuffleUHom_idem R 4 4).trans ?_
              refine (@shuffleInclL_idem_mul_inclR_idem R _ 8
                (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true))
                (p1DrinUData R) (p1DrinUIsPin R) (p1DrinU_pinFree R) 4 4).symm.trans ?_
              exact congrArg₂ (· * ·)
                (congrArg (psShuffleUInclL R).toAlgebraHom
                  (@drinInclAlg_vertexIdempotent R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true) 4).symm)
                (congrArg (psShuffleUInclR R).toAlgebraHom
                  (@drinInclAlg_vertexIdempotent R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true) 4).symm)
            have hstep : (crossingShuffleUInclC R).toAlgebraHom
                  ((psShuffleUInclL R).toAlgebraHom ((p1SuccDataU R true).f .e) *
                    (psShuffleUHom R).toAlgebraHom ((puncturedSquareFD R).idem (crossingKVertL .xy))) =
                (crossingShuffleUInclC R).toAlgebraHom
                  ((psShuffleUHom R).toAlgebraHom ((puncturedSquareFD R).idem (crossingKVertL .xy))) := by
              rw [hi44]
              refine congrArg (crossingShuffleUInclC R).toAlgebraHom ?_
              rw [← mul_assoc]
              exact congrArg (· * _) ((map_mul (psShuffleUInclL R).toAlgebraHom _ _).symm.trans
                (congrArg (psShuffleUInclL R).toAlgebraHom ((p1SuccDataU R true).f_idem .e)))
            exact (congrArg (· * _) hstep).trans (by rw [← map_mul, ← map_mul, hl])
          have hr' : (crossingShuffleUInclC R).toAlgebraHom ((psShuffleUHom R).toAlgebraHom (psOmega R)) *
              (p1SuccDataCU R).f .h =
              (crossingShuffleUInclC R).toAlgebraHom ((psShuffleUHom R).toAlgebraHom (psOmega R)) := by
            conv_lhs => rw [← hr, map_mul, map_mul]
            change (_ * (crossingShuffleUInclC R).toAlgebraHom _) *
              (crossingShuffleUInclC R).toAlgebraHom _ = _
            rw [mul_assoc, ← map_mul]
            congr 1
            have hi55 : (psShuffleUHom R).toAlgebraHom ((puncturedSquareFD R).idem (crossingKVertR .xy)) =
                (psShuffleUInclL R).toAlgebraHom ((p1SuccDataU R true).f .h) *
                  (psShuffleUInclR R).toAlgebraHom ((p1SuccDataU R true).f .h) := by
              refine (psShuffleUHom_idem R 5 5).trans ?_
              refine (@shuffleInclL_idem_mul_inclR_idem R _ 8
                (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true))
                (p1DrinUData R) (p1DrinUIsPin R) (p1DrinU_pinFree R) 5 5).symm.trans ?_
              exact congrArg₂ (· * ·)
                (congrArg (psShuffleUInclL R).toAlgebraHom
                  (@drinInclAlg_vertexIdempotent R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true) 5).symm)
                (congrArg (psShuffleUInclR R).toAlgebraHom
                  (@drinInclAlg_vertexIdempotent R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true) 5).symm)
            have hc : (psShuffleUInclR R).toAlgebraHom ((p1SuccDataU R true).f .h) *
                (psShuffleUInclL R).toAlgebraHom ((p1SuccDataU R true).f .h) =
              (psShuffleUInclL R).toAlgebraHom ((p1SuccDataU R true).f .h) *
                (psShuffleUInclR R).toAlgebraHom ((p1SuccDataU R true).f .h) :=
              (@shuffleCommProd_commute R _ 8
                (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true))
                (p1DrinUData R) (p1DrinUIsPin R) (p1DrinU_pinFree R) SuccIdx _ _
                (p1SuccDataU R true) (p1SuccDataU_pinFree R).1 (p1SuccDataU_pinFree R).2).ff .h .h
            have hstep : (crossingShuffleUInclC R).toAlgebraHom
                  ((psShuffleUHom R).toAlgebraHom ((puncturedSquareFD R).idem (crossingKVertR .xy)) *
                    (psShuffleUInclL R).toAlgebraHom ((p1SuccDataU R true).f .h)) =
                (crossingShuffleUInclC R).toAlgebraHom
                  ((psShuffleUHom R).toAlgebraHom ((puncturedSquareFD R).idem (crossingKVertR .xy))) := by
              rw [hi55]
              refine congrArg (crossingShuffleUInclC R).toAlgebraHom ?_
              rw [mul_assoc, hc, ← mul_assoc, ← map_mul, (p1SuccDataU R true).f_idem]
            exact (congrArg (_ * ·) hstep).trans (by rw [← map_mul, ← map_mul, hr])
          rw [hl', hr']
        by_cases hji : j = (.e, .e) ∧ l = (.h, .h)
        · rw [hji.1, hji.2, ite_eq_left ⟨rfl, rfl⟩, ite_eq_left ⟨rfl, rfl⟩, ite_eq_left ⟨rfl, rfl⟩, hcut]
        · rw [ite_eq_right hji]
          split_ifs with h1 h2
          · exact (hji ⟨Prod.ext h2.1 h1.1, Prod.ext h2.2 h1.2⟩).elim
          · rfl
          · rfl
      · rw [ite_eq_right hi]
        change (if j.2 = .e ∧ l.2 = .h then TwistEnd.val (p1SuccDataCU R) 0 j.1 l.1 else 0) =
          TwistEnd.val (crossingSuccDataU R)
            ((crossingSuccBaseHom R).toAlgebraHom ((psShuffleVHom R).toAlgebraHom (crossingKOmega R i))) j l
        simp only [crossingKOmega, ite_eq_right hi, map_zero]
        split_ifs <;> rfl
    have hsum_eq : (if j.2 = .e ∧ l.2 = .h then
        ∑ r : CrossingKIdx, TwistEnd.val (p1SuccDataCU R)
          (envAct (TwistEnd.dga (p1SuccDataCU R)) ((p1ConeData R).deg r) (L.N r)
            ((envMap (crossingSuccRhoA R)).toAlgebraHom ((p1ConeData R).δ r i))) j.1 l.1 else 0) =
        ∑ r : CrossingKIdx, TwistEnd.val (crossingSuccDataU R)
          (envAct (TwistEnd.dga (crossingSuccDataU R)) ((crossingKData R).deg r)
            (crossingSuccSliceMat R (L.N r) (L.N_cut_e r) (L.N_cut_h r))
            ((envMap (crossingSuccBaseHom R)).toAlgebraHom ((crossingFreeExtDataV R).K.δ r i))) j l := by
      refine (?_ : _ = ∑ r : CrossingKIdx, if j.2 = .e ∧ l.2 = .h then
          TwistEnd.val (p1SuccDataCU R)
            (envAct (TwistEnd.dga (p1SuccDataCU R)) ((p1ConeData R).deg r) (L.N r)
              ((envMap (crossingSuccRhoA R)).toAlgebraHom ((p1ConeData R).δ r i))) j.1 l.1 else 0).trans
        (Finset.sum_congr rfl fun r _ ↦
          (crossingSuccBaseHom_envAct_slice R (L.N r) (L.N_cut_e r) (L.N_cut_h r)
            ((p1ConeData R).δ r i) j l).symm)
      split_ifs <;> simp
    by_cases h2 : j.2 = .e ∧ l.2 = .h
    · rw [ite_eq_left h2] at hω_eq hsum_eq ⊢
      exact congrArg₂ (· + ·) hω_eq hsum_eq
    · rw [ite_eq_right h2] at hω_eq hsum_eq ⊢
      rw [← hω_eq, ← hsum_eq, add_zero]

/-- Differential of the explicit `.xy` generator lift `crossingSuccXY R` matches
`crossingSuccBaseHom R (psOmega R)` plus the `.yy → .xy` action of `p1PtTE5 R` on `crossingSuccYY R`. -/
lemma crossingSuccXY_mem :
    crossingSuccXY R ∈ (TwistEnd.dga (crossingSuccDataU R)).grading ((crossingKData R).deg .xy) := by
  intro j i
  change (if j = (.e, .e) ∧ i = (.h, .h) then _ else 0) ∈ _
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    have hm := freeExtGen_mem (psShuffleUBasis R) (crossingFreeExtDataU R) .xy
    have hfl := (crossingSuccDataU R).f_mem (.e, .e)
    have hfr := (crossingSuccDataU R).f_mem (.h, .h)
    have hdeg : 0 + (crossingFreeExtDataU R).K.deg .xy + 0 =
        (crossingKData R).deg .xy + (crossingSuccDataU R).deg (.h, .h) -
          (crossingSuccDataU R).deg (.e, .e) := by
      change 0 + (-3 : ℤ) + 0 = (-3 : ℤ) + (0 + 0) - (0 + 0); rfl
    exact hdeg ▸ SetLike.mul_mem_graded (SetLike.mul_mem_graded hfl hm) hfr
  · exact Submodule.zero_mem _

lemma crossingSuccXY_left :
    (crossingSuccBaseHom R).toAlgebraHom ((psShuffleVBasis R).idem (crossingKVertL .xy)) *
        crossingSuccXY R = crossingSuccXY R := by
  refine TwistEnd.ext (crossingSuccDataU R) fun j i ↦ ?_
  rw [te_val_mul, Finset.sum_eq_single (.e, .e)
    (fun l _ hl ↦ by
      change _ * (if l = (.e, .e) ∧ i = (.h, .h) then _ else 0) = 0
      simp [hl]) (by simp),
    crossingSuccBaseHom_val, psShuffleVBasis_idem,
    show (psSuccHom R).toAlgebraHom ((psShuffleVHom R).toAlgebraHom _) =
        ((psSuccHom R).comp (psShuffleVHom R)).toAlgebraHom _ from rfl, psSuccHom_idem]
  by_cases hj : j = (.e, .e)
  · subst hj
    rw [ite_eq_left ⟨rfl, rfl⟩]
    by_cases hi : i = (.h, .h)
    · subst hi
      change (crossingSuccDataU R).f (.e, .e) *
          ((crossingSuccDataU R).f (.e, .e) * crossingGenU R .xy * (crossingSuccDataU R).f (.h, .h)) =
        (crossingSuccDataU R).f (.e, .e) * crossingGenU R .xy * (crossingSuccDataU R).f (.h, .h)
      rw [← mul_assoc, ← mul_assoc, (crossingSuccDataU R).f_idem]
    · change _ * (if (.e, .e) = (SuccIdx.e, SuccIdx.e) ∧ i = (.h, .h) then _ else 0) =
        if (.e, .e) = (SuccIdx.e, SuccIdx.e) ∧ i = (.h, .h) then _ else 0
      simp [hi]
  · rw [ite_eq_right (fun h ↦ hj h.1), map_zero, zero_mul]
    change (0 : (crossingShuffleU R).A) = if j = (.e, .e) ∧ i = (.h, .h) then _ else 0
    simp [hj]

lemma crossingSuccXY_right :
    crossingSuccXY R *
        (crossingSuccBaseHom R).toAlgebraHom ((psShuffleVBasis R).idem (crossingKVertR .xy)) =
      crossingSuccXY R := by
  refine TwistEnd.ext (crossingSuccDataU R) fun j i ↦ ?_
  rw [te_val_mul, Finset.sum_eq_single (.h, .h)
    (fun l _ hl ↦ by
      change (if j = (.e, .e) ∧ l = (.h, .h) then _ else 0) * _ = 0
      simp [hl]) (by simp),
    crossingSuccBaseHom_val, psShuffleVBasis_idem,
    show (psSuccHom R).toAlgebraHom ((psShuffleVHom R).toAlgebraHom _) =
        ((psSuccHom R).comp (psShuffleVHom R)).toAlgebraHom _ from rfl, psSuccHom_idem]
  by_cases hi : i = (.h, .h)
  · subst hi
    rw [ite_eq_left ⟨rfl, rfl⟩]
    by_cases hj : j = (.e, .e)
    · subst hj
      change ((crossingSuccDataU R).f (.e, .e) * crossingGenU R .xy * (crossingSuccDataU R).f (.h, .h)) *
          (crossingSuccDataU R).f (.h, .h) =
        (crossingSuccDataU R).f (.e, .e) * crossingGenU R .xy * (crossingSuccDataU R).f (.h, .h)
      rw [mul_assoc, (crossingSuccDataU R).f_idem]
    · change (if j = (.e, .e) ∧ (.h, .h) = (SuccIdx.h, SuccIdx.h) then _ else 0) * _ =
        if j = (.e, .e) ∧ (.h, .h) = (SuccIdx.h, SuccIdx.h) then _ else 0
      simp [hj]
  · rw [ite_eq_right (fun h ↦ hi h.1.symm), map_zero, mul_zero]
    change (0 : (crossingShuffleU R).A) = if j = (.e, .e) ∧ i = (.h, .h) then _ else 0
    simp [hi]

set_option maxHeartbeats 800000 in
lemma crossingSuccXY_d :
    (TwistEnd.dga (crossingSuccDataU R)).d (crossingSuccXY R) =
      (crossingSuccBaseHom R).toAlgebraHom ((crossingFreeExtDataV R).ω .xy) +
        ∑ j, envAct (TwistEnd.dga (crossingSuccDataU R)) ((crossingKData R).deg j)
          (if j = .yy then crossingSuccYY R else 0)
          ((envMap (crossingSuccBaseHom R)).toAlgebraHom ((crossingFreeExtDataV R).K.δ j .xy)) := by
  have hcommF : ∀ x y : SuccIdx,
      (crossingShuffleUInclC R).toAlgebraHom ((psShuffleUInclR R).toAlgebraHom ((p1SuccDataU R true).f x)) *
          (p1SuccDataCU R).f y =
        (p1SuccDataCU R).f y *
          (crossingShuffleUInclC R).toAlgebraHom ((psShuffleUInclR R).toAlgebraHom ((p1SuccDataU R true).f x)) :=
    fun x y ↦ crossingIdemR_comm_inclUL R x ((p1SuccDataU R true).f_mem y)
  have hLy : ∀ j₁ i₁, crossingIdemRE R *
      TwistEnd.val (p1SuccDataCU R) (crossingSuccGenMat R .h .h (crossingGenU R .yy)) j₁ i₁ =
      TwistEnd.val (p1SuccDataCU R) (crossingSuccGenMat R .h .h (crossingGenU R .yy)) j₁ i₁ := by
    intro j₁ i₁
    change crossingIdemRE R * (if j₁ = .h ∧ i₁ = .h then (p1SuccDataCU R).f .h * crossingGenU R .yy * (p1SuccDataCU R).f .h else 0) =
      if j₁ = .h ∧ i₁ = .h then (p1SuccDataCU R).f .h * crossingGenU R .yy * (p1SuccDataCU R).f .h else 0
    split_ifs
    · rw [← mul_assoc, ← mul_assoc, hcommF .e .h, mul_assoc ((p1SuccDataCU R).f .h),
        show (crossingShuffleUInclC R).toAlgebraHom ((psShuffleUInclR R).toAlgebraHom ((p1SuccDataU R true).f .e)) *
          crossingGenU R .yy = crossingGenU R .yy from (crossingGenU_cut_re_rh R .yy).1]
    · exact mul_zero _
  have hRy : ∀ j₁ i₁,
      TwistEnd.val (p1SuccDataCU R) (crossingSuccGenMat R .h .h (crossingGenU R .yy)) j₁ i₁ * crossingIdemRH R =
      TwistEnd.val (p1SuccDataCU R) (crossingSuccGenMat R .h .h (crossingGenU R .yy)) j₁ i₁ := by
    intro j₁ i₁
    change (if j₁ = .h ∧ i₁ = .h then (p1SuccDataCU R).f .h * crossingGenU R .yy * (p1SuccDataCU R).f .h else 0) * crossingIdemRH R =
      if j₁ = .h ∧ i₁ = .h then (p1SuccDataCU R).f .h * crossingGenU R .yy * (p1SuccDataCU R).f .h else 0
    split_ifs
    · rw [mul_assoc, ← hcommF .h .h, ← mul_assoc, mul_assoc ((p1SuccDataCU R).f .h),
        show crossingGenU R .yy *
          (crossingShuffleUInclC R).toAlgebraHom ((psShuffleUInclR R).toAlgebraHom ((p1SuccDataU R true).f .h)) =
          crossingGenU R .yy from (crossingGenU_cut_re_rh R .yy).2]
    · exact zero_mul _
  have hxy_l : (crossingSuccDataU R).f (.e, .e) * crossingGenU R .xy = crossingGenU R .xy := by
    have hf : (crossingSuccDataU R).f (.e, .e) =
        (freeExtIncl (psShuffleUBasis R) (crossingFreeExtDataU R)).toAlgebraHom
          ((psShuffleUBasis R).idem (crossingKVertL .xy)) := by
      rw [crossingSuccDataU_f, crossingShuffleUHom_idem]; rfl
    exact (congrArg (· * _) hf).trans (freeExtGen_left (psShuffleUBasis R) (crossingFreeExtDataU R) .xy)
  have hxy_r : crossingGenU R .xy * (crossingSuccDataU R).f (.h, .h) = crossingGenU R .xy := by
    have hf : (crossingSuccDataU R).f (.h, .h) =
        (freeExtIncl (psShuffleUBasis R) (crossingFreeExtDataU R)).toAlgebraHom
          ((psShuffleUBasis R).idem (crossingKVertR .xy)) := by
      rw [crossingSuccDataU_f, crossingShuffleUHom_idem]; rfl
    exact (congrArg (_ * ·) hf).trans (freeExtGen_right (psShuffleUBasis R) (crossingFreeExtDataU R) .xy)
  have hxy_val : ∀ j i, TwistEnd.val (crossingSuccDataU R) (crossingSuccXY R) j i =
      if j = (.e, .e) ∧ i = (.h, .h) then crossingGenU R .xy else 0 := fun j i ↦ by
    change (if j = (.e, .e) ∧ i = (.h, .h) then _ else 0) = _
    split_ifs
    · rw [hxy_l, hxy_r]
    · rfl
  have hyy_eq : crossingSuccYY R =
      crossingSuccSliceMat R (crossingSuccGenMat R .h .h (crossingGenU R .yy)) hLy hRy := by
    refine TwistEnd.ext (crossingSuccDataU R) fun j i ↦ ?_
    change (if j = (.h, .e) ∧ i = (.h, .h) then _ else 0) =
      if j.2 = .e ∧ i.2 = .h then (if j.1 = .h ∧ i.1 = .h then _ else 0) else 0
    have hfl1_yy : (p1SuccDataCU R).f .h * crossingGenU R .yy = crossingGenU R .yy := by
      have hfl : (crossingSuccDataU R).f (.h, .e) * crossingGenU R .yy = crossingGenU R .yy := by
        have hf : (crossingSuccDataU R).f (.h, .e) =
            (freeExtIncl (psShuffleUBasis R) (crossingFreeExtDataU R)).toAlgebraHom
              ((psShuffleUBasis R).idem (crossingKVertL .yy)) := by
          rw [crossingSuccDataU_f, crossingShuffleUHom_idem]; rfl
        exact (congrArg (· * _) hf).trans (freeExtGen_left (psShuffleUBasis R) (crossingFreeExtDataU R) .yy)
      conv_lhs => rw [← (crossingGenU_cut_re_rh R .yy).1]
      rw [← mul_assoc]
      have hf : (p1SuccDataCU R).f .h * crossingIdemRE R = (crossingSuccDataU R).f (.h, .e) :=
        ((crossingShuffleUInclC R).toAlgebraHom.map_mul _ _).symm
      rw [hf, hfl]
    have hfr1_yy : crossingGenU R .yy * (p1SuccDataCU R).f .h = crossingGenU R .yy := by
      have hfr : crossingGenU R .yy * (crossingSuccDataU R).f (.h, .h) = crossingGenU R .yy := by
        have hf : (crossingSuccDataU R).f (.h, .h) =
            (freeExtIncl (psShuffleUBasis R) (crossingFreeExtDataU R)).toAlgebraHom
              ((psShuffleUBasis R).idem (crossingKVertR .yy)) := by
          rw [crossingSuccDataU_f, crossingShuffleUHom_idem]; rfl
        exact (congrArg (_ * ·) hf).trans (freeExtGen_right (psShuffleUBasis R) (crossingFreeExtDataU R) .yy)
      conv_lhs => rw [← (crossingGenU_cut_re_rh R .yy).2]
      rw [mul_assoc, hcommF .h .h, ← mul_assoc]
      have hf : (p1SuccDataCU R).f .h * crossingIdemRH R = (crossingSuccDataU R).f (.h, .h) :=
        ((crossingShuffleUInclC R).toAlgebraHom.map_mul _ _).symm
      rw [mul_assoc, hf, hfr]
    have hfl : (crossingSuccDataU R).f (.h, .e) * crossingGenU R .yy = crossingGenU R .yy := by
      have hf : (crossingSuccDataU R).f (.h, .e) =
          (freeExtIncl (psShuffleUBasis R) (crossingFreeExtDataU R)).toAlgebraHom
            ((psShuffleUBasis R).idem (crossingKVertL .yy)) := by
        rw [crossingSuccDataU_f, crossingShuffleUHom_idem]; rfl
      exact (congrArg (· * _) hf).trans (freeExtGen_left (psShuffleUBasis R) (crossingFreeExtDataU R) .yy)
    have hfr : crossingGenU R .yy * (crossingSuccDataU R).f (.h, .h) = crossingGenU R .yy := by
      have hf : (crossingSuccDataU R).f (.h, .h) =
          (freeExtIncl (psShuffleUBasis R) (crossingFreeExtDataU R)).toAlgebraHom
            ((psShuffleUBasis R).idem (crossingKVertR .yy)) := by
        rw [crossingSuccDataU_f, crossingShuffleUHom_idem]; rfl
      exact (congrArg (_ * ·) hf).trans (freeExtGen_right (psShuffleUBasis R) (crossingFreeExtDataU R) .yy)
    by_cases hji : j = (.h, .e) ∧ i = (.h, .h)
    · rw [hji.1, hji.2, ite_eq_left ⟨rfl, rfl⟩, ite_eq_left ⟨rfl, rfl⟩, ite_eq_left ⟨rfl, rfl⟩,
        hfl, hfr, hfl1_yy, hfr1_yy]
    · rw [ite_eq_right hji]
      split_ifs with h1 h2
      · exact (hji ⟨Prod.ext h2.1 h1.1, Prod.ext h2.2 h1.2⟩).elim
      · rfl
      · rfl
  rw [Finset.sum_eq_single .yy
    (fun j _ hj ↦ by rw [ite_eq_right hj, envAct_zero_w]) (by simp),
    ite_eq_left rfl, hyy_eq]
  refine TwistEnd.ext (crossingSuccDataU R) fun j l ↦ ?_
  rw [show (TwistEnd.dga (crossingSuccDataU R)).d _ = TwistEnd.dLin (crossingSuccDataU R) _ from rfl,
    TwistEnd.val_dLin_homog (crossingSuccDataU R) (crossingSuccXY_mem R) j l,
    TwistEnd.val_add,
    show TwistEnd.val (crossingSuccDataU R)
        ((crossingSuccBaseHom R).toAlgebraHom ((crossingFreeExtDataV R).ω .xy)) j l =
        if j = (.e, .e) ∧ l = (.h, .h) then
          (crossingShuffleUInclC R).toAlgebraHom ((psShuffleUHom R).toAlgebraHom (psOmega R))
        else 0 from crossingSuccBaseHom_psOmega R j l]
  rw [show TwistEnd.val (crossingSuccDataU R)
        (envAct (TwistEnd.dga (crossingSuccDataU R)) ((crossingKData R).deg .yy)
          (crossingSuccSliceMat R (crossingSuccGenMat R .h .h (crossingGenU R .yy)) hLy hRy)
          ((envMap (crossingSuccBaseHom R)).toAlgebraHom ((crossingFreeExtDataV R).K.δ .yy .xy))) j l =
        if j.2 = .e ∧ l.2 = .h then
          TwistEnd.val (p1SuccDataCU R)
            (envAct (TwistEnd.dga (p1SuccDataCU R)) ((crossingKData R).deg .yy)
              (crossingSuccGenMat R .h .h (crossingGenU R .yy))
              ((envMap (crossingSuccRhoA R)).toAlgebraHom ((p1ConeData R).δ .yy .xy))) j.1 l.1
        else 0 from crossingSuccBaseHom_envAct_slice R _ hLy hRy ((p1ConeData R).δ .yy .xy) j l]
  have hsumL : ∑ i, (crossingSuccDataU R).δ j i * TwistEnd.val (crossingSuccDataU R) (crossingSuccXY R) i l = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [hxy_val]
    split_ifs with hi
    · rw [hi.1]
      change (crossingShuffleUInclC R).toAlgebraHom
        (TwistCol.commProdDelta (TwistCol.push (psShuffleUInclL R) (p1SuccDataU R true))
          (TwistCol.push (psShuffleUInclR R) (p1SuccDataU R true)) j (.e, .e)) * _ = 0
      dsimp only [TwistCol.commProdDelta]
      have h0L : (TwistCol.push (psShuffleUInclL R) (p1SuccDataU R true)).δ j.1 .e = 0 := by
        change (psShuffleUInclL R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom (p1SuccDelta R true j.1 .e)) = 0
        cases j.1 <;> simp [p1SuccDelta]
      have h0R : (TwistCol.push (psShuffleUInclR R) (p1SuccDataU R true)).δ j.2 .e = 0 := by
        change (psShuffleUInclR R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom (p1SuccDelta R true j.2 .e)) = 0
        cases j.2 <;> simp [p1SuccDelta]
      simp [h0L, h0R]
    · exact mul_zero _
  have hsumR : ∑ i, TwistEnd.val (crossingSuccDataU R) (crossingSuccXY R) j i * (crossingSuccDataU R).δ i l = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [hxy_val]
    split_ifs with hi
    · rw [hi.2]
      change _ * (crossingShuffleUInclC R).toAlgebraHom
        (TwistCol.commProdDelta (TwistCol.push (psShuffleUInclL R) (p1SuccDataU R true))
          (TwistCol.push (psShuffleUInclR R) (p1SuccDataU R true)) (.h, .h) l) = 0
      dsimp only [TwistCol.commProdDelta]
      have h0L : (TwistCol.push (psShuffleUInclL R) (p1SuccDataU R true)).δ .h l.1 = 0 := by
        change (psShuffleUInclL R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom (p1SuccDelta R true .h l.1)) = 0
        cases l.1 <;> simp [p1SuccDelta]
      have h0R : (TwistCol.push (psShuffleUInclR R) (p1SuccDataU R true)).δ .h l.2 = 0 := by
        change (psShuffleUInclR R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom (p1SuccDelta R true .h l.2)) = 0
        cases l.2 <;> simp [p1SuccDelta]
      simp [h0L, h0R]
    · exact zero_mul _
  rw [hsumL, hsumR, zero_add, smul_zero, sub_zero, hxy_val]
  have hact_rhs : ∀ (j₁ l₁ : SuccIdx),
      TwistEnd.val (p1SuccDataCU R)
        (envAct (TwistEnd.dga (p1SuccDataCU R)) ((crossingKData R).deg .yy)
          (crossingSuccGenMat R .h .h (crossingGenU R .yy))
          ((envMap (crossingSuccRhoA R)).toAlgebraHom ((p1ConeData R).δ .yy .xy))) j₁ l₁ =
      if j₁ = .e ∧ l₁ = .h then
        (crossingSuccInclUL R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom (at_ R)) *
          crossingGenU R .yy
      else 0 := fun j₁ l₁ ↦ by
    change TwistEnd.val (p1SuccDataCU R)
      (envAct (TwistEnd.dga (p1SuccDataCU R)) (-2) _ ((envMap (crossingSuccRhoA R)).toAlgebraHom
        (Env.pt (p1PinFD R).toDGA (p1T R) ((p1PinFD R).idem (5 : Fin 8))))) j₁ l₁ = _
    rw [envMap_pt, envAct_pt_of_even _ ⟨-1, by ring⟩]
    have hvm1 : ∀ (M₁ M₂ : TwistEnd.Mat (p1SuccDataCU R)) (a b : SuccIdx),
        TwistEnd.val (p1SuccDataCU R) (M₁ * M₂) a b =
          ∑ m, TwistEnd.val (p1SuccDataCU R) M₁ a m * TwistEnd.val (p1SuccDataCU R) M₂ m b :=
      fun _ _ _ _ ↦ rfl
    rw [hvm1, Finset.sum_eq_single .h
      (fun m _ hm ↦ by
        rw [hvm1, Finset.sum_eq_zero fun r _ ↦ by
          change _ * (if r = .h ∧ m = .h then _ else 0) = 0; simp [hm], zero_mul]) (by simp),
      hvm1, Finset.sum_eq_single .h
      (fun r _ hr ↦ by
        change _ * (if r = .h ∧ SuccIdx.h = .h then _ else 0) = 0; simp [hr]) (by simp)]
    have ht : TwistEnd.val (p1SuccDataCU R) ((crossingSuccRhoA R).toAlgebraHom (p1T R)) j₁ .h =
        if j₁ = .e then (crossingSuccInclUL R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom (at_ R)) else 0 := by
      change (crossingSuccInclUL R).toAlgebraHom
        (TwistEnd.val (p1SuccDataU R true) ((p1SuccHom R true).toAlgebraHom ((p1LocVHom R true).toAlgebraHom (at_ R))) j₁ .h) = _
      rw [p1SuccHom_t R true]
      change (crossingSuccInclUL R).toAlgebraHom
        ((p1LocUHom R true).toAlgebraHom (sVal R (sSingle R .e .h (at_ R)) j₁ .h)) = _
      rw [val_sSingle_spec (a := .e) (b := .h) R (c0_t (withPin := true) R).spec]
      simp only [and_true]; split_ifs <;> simp
    have he5 : TwistEnd.val (p1SuccDataCU R) ((crossingSuccRhoA R).toAlgebraHom ((p1PinFD R).idem (5 : Fin 8))) .h l₁ =
        if l₁ = .h then (p1SuccDataCU R).f .h else 0 := by
      change (crossingSuccInclUL R).toAlgebraHom
        (TwistEnd.val (p1SuccDataU R true) ((p1SuccHom R true).toAlgebraHom
          ((p1LocVHom R true).toAlgebraHom (eP1 (withPin := true) R 5))) .h l₁) = _
      rw [show TwistEnd.val (p1SuccDataU R true) ((p1SuccHom R true).toAlgebraHom
          ((p1LocVHom R true).toAlgebraHom (eP1 (withPin := true) R 5))) .h l₁ =
          if SuccIdx.h = l₁ ∧ SuccIdx.h.vert = 5 then (p1SuccDataU R true).f .h else 0 from
          p1SuccHom_idem R true 5 .h l₁]
      by_cases hl : l₁ = .h
      · subst hl; simp [SuccIdx.vert]; rfl
      · rw [ite_eq_right (fun h ↦ hl h.1.symm), ite_eq_right hl, map_zero]
    have hgen_hh : TwistEnd.val (p1SuccDataCU R) (crossingSuccGenMat R .h .h (crossingGenU R .yy)) .h .h =
        (p1SuccDataCU R).f .h * crossingGenU R .yy * (p1SuccDataCU R).f .h := by
      change (if SuccIdx.h = .h ∧ SuccIdx.h = .h then
        (p1SuccDataCU R).f .h * crossingGenU R .yy * (p1SuccDataCU R).f .h else 0) = _
      exact ite_eq_left ⟨rfl, rfl⟩
    rw [ht, he5, hgen_hh]
    by_cases h1 : j₁ = .e ∧ l₁ = .h
    · rw [ite_eq_left h1.1, ite_eq_left h1.2, ite_eq_left h1]
      have hfl1 : (p1SuccDataCU R).f .h * crossingGenU R .yy = crossingGenU R .yy := by
        conv_lhs => rw [← (crossingGenU_cut_re_rh R .yy).1]
        rw [← mul_assoc]
        have hf : (p1SuccDataCU R).f .h * crossingIdemRE R =
            (freeExtIncl (psShuffleUBasis R) (crossingFreeExtDataU R)).toAlgebraHom
              ((psShuffleUBasis R).idem (crossingKVertL .yy)) := by
          have h1 : (p1SuccDataCU R).f .h * crossingIdemRE R = (crossingSuccDataU R).f (.h, .e) :=
            ((crossingShuffleUInclC R).toAlgebraHom.map_mul _ _).symm
          rw [h1, crossingSuccDataU_f, crossingShuffleUHom_idem]; rfl
        exact (congrArg (· * _) hf).trans (freeExtGen_left (psShuffleUBasis R) (crossingFreeExtDataU R) .yy)
      have hfr1 : crossingGenU R .yy * (p1SuccDataCU R).f .h = crossingGenU R .yy := by
        conv_lhs => rw [← (crossingGenU_cut_re_rh R .yy).2]
        rw [mul_assoc, hcommF .h .h, ← mul_assoc]
        have hf : (p1SuccDataCU R).f .h * crossingIdemRH R =
            (freeExtIncl (psShuffleUBasis R) (crossingFreeExtDataU R)).toAlgebraHom
              ((psShuffleUBasis R).idem (crossingKVertR .yy)) := by
          have h1 : (p1SuccDataCU R).f .h * crossingIdemRH R = (crossingSuccDataU R).f (.h, .h) :=
            ((crossingShuffleUInclC R).toAlgebraHom.map_mul _ _).symm
          rw [h1, crossingSuccDataU_f, crossingShuffleUHom_idem]; rfl
        exact (mul_assoc _ _ _).trans ((congrArg (_ * ·) hf).trans
          (freeExtGen_right (psShuffleUBasis R) (crossingFreeExtDataU R) .yy))
      rw [hfl1, hfr1, mul_assoc, hfr1]
    · by_cases hj1 : j₁ = .e
      · have hl1 : l₁ ≠ .h := fun h ↦ h1 ⟨hj1, h⟩
        simp [hl1]
      · simp [hj1]
  rw [hact_rhs j.1 l.1]
  by_cases hji : j = (.e, .e) ∧ l = (.h, .h)
  · rw [hji.1, hji.2, ite_eq_left ⟨rfl, rfl⟩, ite_eq_left ⟨rfl, rfl⟩, ite_eq_left ⟨rfl, rfl⟩,
      ite_eq_left ⟨rfl, rfl⟩,
      show TwistCol.sgn (crossingSuccDataU R) (.e, .e) = 1 from by
        change (((0 + 0 : ℤ).negOnePow : ℤ)) = 1; rfl, one_zsmul]
    refine (freeExtGen_d (psShuffleUBasis R) (crossingFreeExtDataU R) .xy).trans ?_
    congr 1
    rw [Finset.sum_eq_single .yy
      (fun r _ hr ↦ by
        have h0 : (p1ConeData R).δ r .xy = 0 := by cases r <;> first | exact absurd rfl hr | rfl
        change envAct _ _ _ ((envMap _).toAlgebraHom ((envMap _).toAlgebraHom ((p1SliceEnv R).toLinearMap _))) = 0
        rw [h0, map_zero, map_zero, map_zero, map_zero]) (by simp)]
    change envAct (crossingShuffleU R) (-2) (crossingGenU R .yy)
      ((envMap (crossingShuffleUInclC R)).toAlgebraHom
        ((envMap (psShuffleUHom R)).toAlgebraHom
          ((p1SliceEnv R).toLinearMap (Env.pt (p1PinFD R).toDGA (p1T R) ((p1PinFD R).idem (5 : Fin 8)))))) = _
    rw [show (p1SliceEnv R).toLinearMap (Env.pt (p1PinFD R).toDGA (p1T R) ((p1PinFD R).idem (5 : Fin 8))) =
        Env.pt (puncturedSquareFD R).toDGA
          ((psIncl1 R).toAlgebraHom (p1T R ᵍ⊗ₜ[R] (p1DiagFD R).idem (4 : Fin 8) :
            (p1PinFD R).toDGA.grading ᵍ⊗[R] (p1DiagFD R).toDGA.grading))
          ((psIncl1 R).toAlgebraHom ((p1PinFD R).idem (5 : Fin 8) ᵍ⊗ₜ[R] (p1DiagFD R).idem (5 : Fin 8) :
            (p1PinFD R).toDGA.grading ᵍ⊗[R] (p1DiagFD R).toDGA.grading)) from Env.liftE_pt _ _ _ _,
      envMap_pt, envMap_pt, envAct_pt_of_even _ ⟨-1, by ring⟩,
      psShuffleUHom_incl1_tmul, psShuffleUHom_incl1_tmul,
      show (p1ForgetHom R).toAlgebraHom ((p1DiagFD R).idem (4 : Fin 8)) = eP1 (withPin := true) R 4 from
        p1ForgetAlgHom_eP1 R 4,
      show (p1ForgetHom R).toAlgebraHom ((p1DiagFD R).idem (5 : Fin 8)) = eP1 (withPin := true) R 5 from
        p1ForgetAlgHom_eP1 R 5,
      map_mul, map_mul]
    have hlt : (crossingShuffleUInclC R).toAlgebraHom ((psShuffleUInclL R).toAlgebraHom
            ((p1LocUHom R true).toAlgebraHom (p1T R))) *
          (crossingShuffleUInclC R).toAlgebraHom ((psShuffleUInclR R).toAlgebraHom
            ((p1LocUHom R true).toAlgebraHom (eP1 (withPin := true) R 4))) *
          crossingGenU R .yy =
        (crossingSuccInclUL R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom (at_ R)) *
          crossingGenU R .yy := by
      rw [mul_assoc]
      exact congrArg _ (crossingGenU_cut_re_rh R .yy).1
    rw [hlt, mul_assoc]
    congr 1
    have hfr1 : crossingGenU R .yy * (p1SuccDataCU R).f .h = crossingGenU R .yy := by
      conv_lhs => rw [← (crossingGenU_cut_re_rh R .yy).2]
      rw [mul_assoc, hcommF .h .h, ← mul_assoc]
      have hf : (p1SuccDataCU R).f .h * crossingIdemRH R =
          (freeExtIncl (psShuffleUBasis R) (crossingFreeExtDataU R)).toAlgebraHom
            ((psShuffleUBasis R).idem (crossingKVertR .yy)) := by
        have h1 : (p1SuccDataCU R).f .h * crossingIdemRH R = (crossingSuccDataU R).f (.h, .h) :=
          ((crossingShuffleUInclC R).toAlgebraHom.map_mul _ _).symm
        rw [h1, crossingSuccDataU_f, crossingShuffleUHom_idem]; rfl
      exact (mul_assoc _ _ _).trans ((congrArg (_ * ·) hf).trans
        (freeExtGen_right (psShuffleUBasis R) (crossingFreeExtDataU R) .yy))
    rw [← mul_assoc]
    exact (congrArg (· * _) hfr1).trans (crossingGenU_cut_re_rh R .yy).2
  · rw [ite_eq_right hji, ite_eq_right hji, map_zero, smul_zero, zero_add]
    split_ifs with h1 h2
    · exact (hji ⟨Prod.ext h2.1 h1.1, Prod.ext h2.2 h1.2⟩).elim
    · rfl
    · rfl

end FreeExtLiftScaffold

end IntegralARC.Crossing
