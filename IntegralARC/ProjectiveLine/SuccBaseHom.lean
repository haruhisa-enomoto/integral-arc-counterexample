/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.SuccTriBasic
public import IntegralARC.Kernel.TwistedEnd

/-! # Base DG algebra homomorphism for the successor model (Construction 3.7)

Packages the localized `(ν', ν'R, rel3', rel3'S, rel6', rel6'S)` matrices over `p1LocU R withPin`
into `SuccNuFullData R withPin`, and combines them with the explicit `ν`-free successor matrices
from `SuccModel`, `SuccBasicD`, `SuccH`, `SuccRel4`, and `SuccIota` (setting `a'R = b'R = c'R = 0`,
`rel1' = rel1'S = 0`) via `quiverEvalToDGAHom` to construct a DG algebra homomorphism
`p1SuccBaseHom R withPin D : (p1Alg R withPin).Hom (TwistEnd.dga (p1SuccDataU R withPin))`.

Also establishes `P1DiagVertexMap`, `SuccBasicAgree`, and arrow/idempotent evaluation lemmas.
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift IntegralARC.Kernel
open scoped BigOperators

/-! ## Section 1: Localized `(ν', rel3', rel6')` data package -/

/-- Pushforward of an endomorphism matrix in `SMat R` along `p1LocUHom R withPin`, typed in
`TwistEnd.Mat (p1SuccDataU R withPin)` so ring/grading/differential instances align directly
(definitionally equal to `sToU R withPin` and `SuccRel3.uOf R`). -/
abbrev sToUMat (R : Type) [CommRing R] (withPin : Bool) :
    SMat (withPin := withPin) R →ₐ[R] TwistEnd.Mat (p1SuccDataU R withPin) :=
  twistEndMapAlg (p1LocUHom R withPin) (p1SuccData R withPin)

/-- Full package of localized `(ν', ν'R, rel3', rel3'S, rel6', rel6'S)` matrices in
`TwistEnd.Mat (p1SuccDataU R withPin)` satisfying all degrees, idempotent cuts, and
`p1LabelBoundary` equations (with `a'R = b'R = c'R = 0` and `pa0/1`, `spa0..2` pushed forward from
`SuccRel4` via `sToU`). The `nu`/`nuR`/`rel3`/`rel3S` fields are definitionally compatible with
`SuccNuRel3Data` in `SuccRel3.lean`. -/
structure SuccNuFullData (R : Type) [CommRing R] (withPin : Bool) where
  nu : Fin 3 → TwistEnd.Mat (p1SuccDataU R withPin)
  nuR : Fin 4 → TwistEnd.Mat (p1SuccDataU R withPin)
  rel3 : Fin 2 → TwistEnd.Mat (p1SuccDataU R withPin)
  rel3S : Fin 3 → TwistEnd.Mat (p1SuccDataU R withPin)
  rel6 : Fin 3 → TwistEnd.Mat (p1SuccDataU R withPin)
  rel6S : Fin 5 → TwistEnd.Mat (p1SuccDataU R withPin)
  nu_mem : ∀ k, nu k ∈ TwistEnd.gr (p1SuccDataU R withPin) 0
  nuR_mem : ∀ k, nuR k ∈ TwistEnd.gr (p1SuccDataU R withPin) (-1)
  rel3_mem : ∀ k, rel3 k ∈ TwistEnd.gr (p1SuccDataU R withPin) (-1)
  rel3S_mem : ∀ k, rel3S k ∈ TwistEnd.gr (p1SuccDataU R withPin) (-2)
  rel6_mem : ∀ k, rel6 k ∈ TwistEnd.gr (p1SuccDataU R withPin) (-1)
  rel6S_mem : ∀ k, rel6S k ∈ TwistEnd.gr (p1SuccDataU R withPin) (-2)
  nu_cut : ∀ k,
    sToUMat R withPin (sIdem R 3) * nu k = nu k ∧ nu k * sToUMat R withPin (sIdem R 4) = nu k
  nuR_cut : ∀ k,
    sToUMat R withPin (sIdem R 2) * nuR k = nuR k ∧ nuR k * sToUMat R withPin (sIdem R 4) = nuR k
  rel3_cut : ∀ k,
    sToUMat R withPin (sIdem R 1) * rel3 k = rel3 k ∧ rel3 k * sToUMat R withPin (sIdem R 4) = rel3 k
  rel3S_cut : ∀ k,
    sToUMat R withPin (sIdem R 0) * rel3S k = rel3S k ∧ rel3S k * sToUMat R withPin (sIdem R 4) = rel3S k
  rel6_cut : ∀ k,
    sToUMat R withPin (sIdem R 1) * rel6 k = rel6 k ∧ rel6 k * sToUMat R withPin (sIdem R 5) = rel6 k
  rel6S_cut : ∀ k,
    sToUMat R withPin (sIdem R 0) * rel6S k = rel6S k ∧ rel6S k * sToUMat R withPin (sIdem R 5) = rel6S k
  d_nu : ∀ k, TwistEnd.dLin (p1SuccDataU R withPin) (nu k) = 0
  d_nuR0 : TwistEnd.dLin (p1SuccDataU R withPin) (nuR 0) = sToUMat R withPin (succYR R) * nu 0
  d_nuR1 : TwistEnd.dLin (p1SuccDataU R withPin) (nuR 1) =
    sToUMat R withPin (succXR R) * nu 0 - sToUMat R withPin (succYR R) * nu 1
  d_nuR2 : TwistEnd.dLin (p1SuccDataU R withPin) (nuR 2) =
    sToUMat R withPin (succXR R) * nu 1 - sToUMat R withPin (succYR R) * nu 2
  d_nuR3 : TwistEnd.dLin (p1SuccDataU R withPin) (nuR 3) = sToUMat R withPin (succXR R) * nu 2
  d_rel3_0 : TwistEnd.dLin (p1SuccDataU R withPin) (rel3 0) =
    sToUMat R withPin (succH1 R) * sToUMat R withPin (succXR R) * nu 0 - sToUMat R withPin (succM R)
  d_rel3_1 : TwistEnd.dLin (p1SuccDataU R withPin) (rel3 1) =
    sToUMat R withPin (succH1 R) * sToUMat R withPin (succXR R) * nu 1
  d_rel3S_0 : TwistEnd.dLin (p1SuccDataU R withPin) (rel3S 0) =
    sToUMat R withPin (succYP R) * rel3 0 -
      (sToUMat R withPin (succH0 R) * nu 0 +
        sToUMat R withPin (succXP R) * sToUMat R withPin (succH1 R) * nuR 0 -
        sToUMat R withPin (succMR R false))
  d_rel3S_1 : TwistEnd.dLin (p1SuccDataU R withPin) (rel3S 1) =
    sToUMat R withPin (succXP R) * rel3 0 - sToUMat R withPin (succYP R) * rel3 1 -
      (-(sToUMat R withPin (succH0 R) * nu 1) +
        sToUMat R withPin (succXP R) * sToUMat R withPin (succH1 R) * nuR 1 -
        sToUMat R withPin (succMR R true))
  d_rel3S_2 : TwistEnd.dLin (p1SuccDataU R withPin) (rel3S 2) =
    sToUMat R withPin (succXP R) * rel3 1 -
      (-(sToUMat R withPin (succH0 R) * nu 2) +
        sToUMat R withPin (succXP R) * sToUMat R withPin (succH1 R) * nuR 2 +
        sToUMat R withPin (succYP R) * sToUMat R withPin (succH1 R) * nuR 3)
  d_rel6_0 : TwistEnd.dLin (p1SuccDataU R withPin) (rel6 0) =
    sToUMat R withPin (succIota1 R) * (sToUMat R withPin (succA R 0) - nu 0) * sToUMat R withPin (succT R) -
      sToUMat R withPin (sPa0 R) * sToUMat R withPin (succG R)
  d_rel6_1 : TwistEnd.dLin (p1SuccDataU R withPin) (rel6 1) =
    sToUMat R withPin (succIota1 R) * (sToUMat R withPin (succA R 1) - nu 1) * sToUMat R withPin (succT R) +
      sToUMat R withPin (succM R) * sToUMat R withPin (succG R)
  d_rel6_2 : TwistEnd.dLin (p1SuccDataU R withPin) (rel6 2) =
    sToUMat R withPin (succIota1 R) * (sToUMat R withPin (succA R 2) - nu 2) * sToUMat R withPin (succT R) -
      sToUMat R withPin (sPa1 R) * sToUMat R withPin (succG R)
  d_rel6S_0 : TwistEnd.dLin (p1SuccDataU R withPin) (rel6S 0) =
    sToUMat R withPin (succYP R) * rel6 0 -
      (-(sToUMat R withPin (succIotaRY R) * (sToUMat R withPin (succA R 0) - nu 0) *
          sToUMat R withPin (succT R)) +
        sToUMat R withPin (succIota00 R) * (-nuR 0) * sToUMat R withPin (succT R) -
        sToUMat R withPin (sSpa0 R) * sToUMat R withPin (succG R))
  d_rel6S_1 : TwistEnd.dLin (p1SuccDataU R withPin) (rel6S 1) =
    sToUMat R withPin (succYP R) * rel6 1 -
      (-(sToUMat R withPin (succIotaRY R) * (sToUMat R withPin (succA R 1) - nu 1) *
          sToUMat R withPin (succT R)) -
        sToUMat R withPin (succIota00 R) * (-nuR 1) * sToUMat R withPin (succT R) +
        sToUMat R withPin (succIotaR0 R) * (sToUMat R withPin (succA R 0) - nu 0) *
          sToUMat R withPin (succT R) +
        sToUMat R withPin (succIota01 R) * (-nuR 0) * sToUMat R withPin (succT R) +
        sToUMat R withPin (succMR R false) * sToUMat R withPin (succG R))
  d_rel6S_2 : TwistEnd.dLin (p1SuccDataU R withPin) (rel6S 2) =
    sToUMat R withPin (succXP R) * rel6 1 -
      (-(sToUMat R withPin (succIotaRX R) * (sToUMat R withPin (succA R 1) - nu 1) *
          sToUMat R withPin (succT R)) +
        sToUMat R withPin (succIota01 R) * (-nuR 2) * sToUMat R withPin (succT R) -
        sToUMat R withPin (succIotaR0 R) * (sToUMat R withPin (succA R 2) - nu 2) *
          sToUMat R withPin (succT R) +
        sToUMat R withPin (succIota00 R) * (-nuR 3) * sToUMat R withPin (succT R) +
        sToUMat R withPin (succMR R true) * sToUMat R withPin (succG R))
  d_rel6S_3 : TwistEnd.dLin (p1SuccDataU R withPin) (rel6S 3) =
    sToUMat R withPin (succXP R) * rel6 2 -
      (-(sToUMat R withPin (succIotaRX R) * (sToUMat R withPin (succA R 2) - nu 2) *
          sToUMat R withPin (succT R)) +
        sToUMat R withPin (succIota01 R) * (-nuR 3) * sToUMat R withPin (succT R) -
        sToUMat R withPin (sSpa2 R) * sToUMat R withPin (succG R))
  d_rel6S_4 : TwistEnd.dLin (p1SuccDataU R withPin) (rel6S 4) =
    sToUMat R withPin (succXP R) * rel6 0 - sToUMat R withPin (succYP R) * rel6 2 -
      (-(sToUMat R withPin (succIotaRX R) * (sToUMat R withPin (succA R 0) - nu 0) *
          sToUMat R withPin (succT R)) +
        sToUMat R withPin (succIotaRY R) * (sToUMat R withPin (succA R 2) - nu 2) *
          sToUMat R withPin (succT R) +
        sToUMat R withPin (succIota01 R) * (-nuR 1) * sToUMat R withPin (succT R) -
        sToUMat R withPin (succIotaR0 R) * (sToUMat R withPin (succA R 1) - nu 1) *
          sToUMat R withPin (succT R) +
        sToUMat R withPin (succIota00 R) * (-nuR 2) * sToUMat R withPin (succT R) -
        sToUMat R withPin (sSpa1 R) * sToUMat R withPin (succG R))

/-! ## Section 2: Arrow label assignment -/

/-- Image of every `P1Label` in `TwistEnd.Mat (p1SuccDataU R withPin)` (with `.eta` mapped to
`sToUMat R true (succEta R)` when `withPin = true` and `0` when `withPin = false`). -/
def p1SuccLabelImg (R : Type) [CommRing R] (withPin : Bool) (D : SuccNuFullData R withPin) :
    P1Label → TwistEnd.Mat (p1SuccDataU R withPin)
  | .kron 0 true => sToUMat R withPin (succXP R)
  | .kron 0 false => sToUMat R withPin (succYP R)
  | .kron 1 true => sToUMat R withPin (succXR R)
  | .kron 1 false => sToUMat R withPin (succYR R)
  | .kron 2 true => sToUMat R withPin (succXQ R)
  | .kron 2 false => sToUMat R withPin (succYQ R)
  | .h1 => sToUMat R withPin (succH1 R)
  | .h0 => sToUMat R withPin (succH0 R)
  | .iota1 => sToUMat R withPin (succIota1 R)
  | .iota00 => sToUMat R withPin (succIota00 R)
  | .iota01 => sToUMat R withPin (succIota01 R)
  | .iotaR0 => sToUMat R withPin (succIotaR0 R)
  | .iotaRX => sToUMat R withPin (succIotaRX R)
  | .iotaRY => sToUMat R withPin (succIotaRY R)
  | .abv 0 k => sToUMat R withPin (succA R k)
  | .abv 1 k => sToUMat R withPin (succB R k)
  | .abv 2 k => D.nu k
  | .abvR 0 _ => 0
  | .abvR 1 _ => 0
  | .abvR 2 k => D.nuR k
  | .c k => sToUMat R withPin (succC R k)
  | .cR _ => 0
  | .mn 0 => sToUMat R withPin (succM R)
  | .mn 1 => sToUMat R withPin (succN R)
  | .mnR 0 isX => sToUMat R withPin (succMR R isX)
  | .mnR 1 isX => sToUMat R withPin (succNR R isX)
  | .t => sToUMat R withPin (succT R)
  | .g => sToUMat R withPin (succG R)
  | .eta =>
    match (motive := ∀ b, TwistEnd.Mat (p1SuccDataU R b)) withPin with
    | true => sToUMat R true (succEta R)
    | false => 0
  | .q 0 k => sToUMat R withPin (succQ0 R k)
  | .q 1 k => sToUMat R withPin (succQ1 R k)
  | .qR 0 k => sToUMat R withPin (succQ0R R k)
  | .qR 1 k => sToUMat R withPin (succQ1R R k)
  | .vz 0 k => sToUMat R withPin (succV R k)
  | .vz 1 k => sToUMat R withPin (succZ R k)
  | .vzR 0 k => sToUMat R withPin (succVR R k)
  | .vzR 1 k => sToUMat R withPin (succZR R k)
  | .rel1 _ => 0
  | .rel1S _ => 0
  | .rel2 => sToUMat R withPin (succRel2 R)
  | .rel2S => sToUMat R withPin (succRel2S R)
  | .rel3 k => D.rel3 k
  | .rel3S k => D.rel3S k
  | .rel4 k => sToUMat R withPin (succRel4 R k)
  | .rel4S k => sToUMat R withPin (succRel4S R k)
  | .rel4U k => sToUMat R withPin (succRel4U R k)
  | .rel4W => sToUMat R withPin (succRel4W R)
  | .rel5 k => sToUMat R withPin (succRel5 R k)
  | .rel5S k => sToUMat R withPin (succRel5S R k)
  | .rel6 k => D.rel6 k
  | .rel6S k => D.rel6S k
  | .rel7_1 => sToUMat R withPin (succRel7_1 R)
  | .rel7_0 => sToUMat R withPin (succRel7_0 R)
  | .rel7S isX => sToUMat R withPin (succRel7S R isX)

/-! ## Section 3: Idempotent-cut, grading, and differential helpers -/

section Helpers

variable {R : Type} [CommRing R] {withPin : Bool}

private def SCut (vL vR : Fin 8) (M : SMat (withPin := withPin) R) : Prop :=
  sIdem R vL * M = M ∧ M * sIdem R vR = M

private lemma sCut_zero {vL vR : Fin 8} : SCut (R := R) (withPin := withPin) vL vR 0 :=
  ⟨mul_zero _, zero_mul _⟩

private lemma sCut_single {vL vR : Fin 8} {a b : SuccIdx} {x : pathAlgebra R (P1V withPin)}
    (ha : a.vert = vL := by rfl) (hb : b.vert = vR := by rfl) :
    SCut (R := R) (withPin := withPin) vL vR (sSingle R a b x) :=
  ⟨by rw [sIdem_mul_sSingle_left, ite_eq_left ha], by rw [sSingle_mul_sIdem_right, ite_eq_left hb]⟩

private lemma sCut_add {vL vR : Fin 8} {M N : SMat (withPin := withPin) R}
    (hM : SCut vL vR M) (hN : SCut vL vR N) : SCut vL vR (M + N) :=
  ⟨by rw [mul_add, hM.1, hN.1], by rw [add_mul, hM.2, hN.2]⟩

private lemma sCut_sum {vL vR : Fin 8} {α : Type*} {s : Finset α}
    {f : α → SMat (withPin := withPin) R} (hf : ∀ i ∈ s, SCut vL vR (f i)) :
    SCut vL vR (∑ i ∈ s, f i) :=
  ⟨by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i hi ↦ (hf i hi).1,
   by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i hi ↦ (hf i hi).2⟩

private lemma sToU_cut {vL vR : Fin 8} {M : SMat (withPin := withPin) R} (hM : SCut vL vR M) :
    sToUMat R withPin (sIdem R vL) * sToUMat R withPin M = sToUMat R withPin M ∧
      sToUMat R withPin M * sToUMat R withPin (sIdem R vR) = sToUMat R withPin M :=
  ⟨by rw [← map_mul, hM.1], by rw [← map_mul, hM.2]⟩

private lemma uCut_zero {vL vR : Fin 8} :
    sToUMat R withPin (sIdem R vL) * (0 : TwistEnd.Mat (p1SuccDataU R withPin)) = 0 ∧
      (0 : TwistEnd.Mat (p1SuccDataU R withPin)) * sToUMat R withPin (sIdem R vR) = 0 :=
  ⟨mul_zero _, zero_mul _⟩

lemma sToUMat_mem {m : ℤ} {M : SMat (withPin := withPin) R}
    (hM : M ∈ TwistEnd.gr (p1SuccData R withPin) m) :
    sToUMat R withPin M ∈ TwistEnd.gr (p1SuccDataU R withPin) m :=
  (twistEndMapHom (p1LocUHom R withPin) (p1SuccData R withPin)).map_grading m M hM

lemma sToUMat_d (M : SMat (withPin := withPin) R) :
    TwistEnd.dLin (p1SuccDataU R withPin) (sToUMat R withPin M) = sToUMat R withPin (sD R M) :=
  ((twistEndMapHom (p1LocUHom R withPin) (p1SuccData R withPin)).map_d M).symm

local macro "solve_scut" : tactic =>
  `(tactic| repeat first
    | with_reducible refine sCut_add ?_ ?_
    | with_reducible refine sCut_sum fun _ _ ↦ ?_
    | with_reducible exact sCut_single
    | with_reducible exact sCut_zero)

lemma sToUMat_idem_ortho :
    CompleteOrthogonalIdempotents (fun v : Fin 8 ↦ sToUMat R withPin (sIdem R v)) where
  idem v := by change _ * _ = _; rw [← map_mul, sIdem_mul_self]
  ortho _ _ h := by dsimp only; rw [← map_mul, sIdem_mul_of_ne R h, map_zero]
  complete := by rw [← map_sum, sum_sIdem, map_one]

lemma p1SuccLabelImg_cut (D : SuccNuFullData R withPin) (l : P1Label) :
    sToUMat R withPin (sIdem R l.tgt) * p1SuccLabelImg R withPin D l =
        p1SuccLabelImg R withPin D l ∧
      p1SuccLabelImg R withPin D l * sToUMat R withPin (sIdem R l.src) =
        p1SuccLabelImg R withPin D l := by
  cases l with
  | kron b isX =>
    fin_cases b <;> cases isX
    · exact sToU_cut (M := succYP R) (by unfold succYP; solve_scut)
    · exact sToU_cut (M := succXP R) (by unfold succXP; solve_scut)
    · exact sToU_cut (M := succYR R) (by unfold succYR; solve_scut)
    · exact sToU_cut (M := succXR R) (by unfold succXR; solve_scut)
    · exact sToU_cut (M := succYQ R) (by unfold succYQ; solve_scut)
    · exact sToU_cut (M := succXQ R) (by unfold succXQ; solve_scut)
  | h1 => dsimp only [p1SuccLabelImg, P1Label.tgt, P1Label.src]; exact sToU_cut (by unfold succH1; solve_scut)
  | h0 => dsimp only [p1SuccLabelImg, P1Label.tgt, P1Label.src]; exact sToU_cut (by unfold succH0; solve_scut)
  | iota1 => dsimp only [p1SuccLabelImg, P1Label.tgt, P1Label.src]; exact sToU_cut (by unfold succIota1; solve_scut)
  | iota00 => dsimp only [p1SuccLabelImg, P1Label.tgt, P1Label.src]; exact sToU_cut (by unfold succIota00; solve_scut)
  | iota01 => dsimp only [p1SuccLabelImg, P1Label.tgt, P1Label.src]; exact sToU_cut (by unfold succIota01; solve_scut)
  | iotaR0 => dsimp only [p1SuccLabelImg, P1Label.tgt, P1Label.src]; exact sToU_cut (by unfold succIotaR0; solve_scut)
  | iotaRX => dsimp only [p1SuccLabelImg, P1Label.tgt, P1Label.src]; exact sToU_cut (by unfold succIotaRX; solve_scut)
  | iotaRY => dsimp only [p1SuccLabelImg, P1Label.tgt, P1Label.src]; exact sToU_cut (by unfold succIotaRY; solve_scut)
  | abv w k =>
    fin_cases w
    · dsimp only [p1SuccLabelImg, P1Label.tgt, P1Label.src]; exact sToU_cut (by unfold succA; solve_scut)
    · dsimp only [p1SuccLabelImg, P1Label.tgt, P1Label.src]; exact sToU_cut (by unfold succB; solve_scut)
    · exact D.nu_cut k
  | abvR w k =>
    fin_cases w
    · exact uCut_zero
    · exact uCut_zero
    · exact D.nuR_cut k
  | c k => dsimp only [p1SuccLabelImg, P1Label.tgt, P1Label.src]; exact sToU_cut (by unfold succC; solve_scut)
  | cR _ => exact uCut_zero
  | mn w =>
    fin_cases w
    · dsimp only [p1SuccLabelImg, P1Label.tgt, P1Label.src]; exact sToU_cut (by unfold succM; solve_scut)
    · dsimp only [p1SuccLabelImg, P1Label.tgt, P1Label.src]; exact sToU_cut (by unfold succN; solve_scut)
  | mnR w isX =>
    fin_cases w <;> cases isX
    · dsimp only [p1SuccLabelImg, P1Label.tgt, P1Label.src]; exact sToU_cut (by unfold succMR; solve_scut)
    · dsimp only [p1SuccLabelImg, P1Label.tgt, P1Label.src]; exact sToU_cut (by unfold succMR; solve_scut)
    · dsimp only [p1SuccLabelImg, P1Label.tgt, P1Label.src]; exact sToU_cut (by unfold succNR; solve_scut)
    · dsimp only [p1SuccLabelImg, P1Label.tgt, P1Label.src]; exact sToU_cut (by unfold succNR; solve_scut)
  | t => dsimp only [p1SuccLabelImg, P1Label.tgt, P1Label.src]; exact sToU_cut (by unfold succT; solve_scut)
  | g => dsimp only [p1SuccLabelImg, P1Label.tgt, P1Label.src]; exact sToU_cut (by unfold succG; solve_scut)
  | eta =>
    cases withPin with
    | false => exact uCut_zero
    | true => dsimp only [p1SuccLabelImg, P1Label.tgt, P1Label.src]; exact sToU_cut (by unfold succEta; solve_scut)
  | q w k =>
    fin_cases w
    · dsimp only [p1SuccLabelImg, P1Label.tgt, P1Label.src]; exact sToU_cut (by unfold succQ0; solve_scut)
    · dsimp only [p1SuccLabelImg, P1Label.tgt, P1Label.src]; exact sToU_cut (by unfold succQ1; solve_scut)
  | qR w k =>
    fin_cases w
    · dsimp only [p1SuccLabelImg, P1Label.tgt, P1Label.src]; exact sToU_cut (by unfold succQ0R; solve_scut)
    · dsimp only [p1SuccLabelImg, P1Label.tgt, P1Label.src]; exact sToU_cut (by unfold succQ1R; solve_scut)
  | vz w k =>
    fin_cases w
    · dsimp only [p1SuccLabelImg, P1Label.tgt, P1Label.src]; exact sToU_cut (by unfold succV; solve_scut)
    · dsimp only [p1SuccLabelImg, P1Label.tgt, P1Label.src]; exact sToU_cut (by unfold succZ; solve_scut)
  | vzR w k =>
    fin_cases w
    · dsimp only [p1SuccLabelImg, P1Label.tgt, P1Label.src]; exact sToU_cut (by unfold succVR; solve_scut)
    · dsimp only [p1SuccLabelImg, P1Label.tgt, P1Label.src]; exact sToU_cut (by unfold succZR; solve_scut)
  | rel1 _ => exact uCut_zero
  | rel1S _ => exact uCut_zero
  | rel2 => dsimp only [p1SuccLabelImg, P1Label.tgt, P1Label.src]; exact sToU_cut (by unfold succRel2; solve_scut)
  | rel2S => dsimp only [p1SuccLabelImg, P1Label.tgt, P1Label.src]; exact sToU_cut (by unfold succRel2S; solve_scut)
  | rel3 k => exact D.rel3_cut k
  | rel3S k => exact D.rel3S_cut k
  | rel4 k => dsimp only [p1SuccLabelImg, P1Label.tgt, P1Label.src]; exact sToU_cut (by unfold succRel4; solve_scut)
  | rel4S k => dsimp only [p1SuccLabelImg, P1Label.tgt, P1Label.src]; exact sToU_cut (by unfold succRel4S; solve_scut)
  | rel4U k => dsimp only [p1SuccLabelImg, P1Label.tgt, P1Label.src]; exact sToU_cut (by unfold succRel4U; solve_scut)
  | rel4W => dsimp only [p1SuccLabelImg, P1Label.tgt, P1Label.src]; exact sToU_cut (by unfold succRel4W; solve_scut)
  | rel5 k => dsimp only [p1SuccLabelImg, P1Label.tgt, P1Label.src]; exact sToU_cut (by unfold succRel5; solve_scut)
  | rel5S k => fin_cases k <;> (dsimp only [p1SuccLabelImg, P1Label.tgt, P1Label.src]; exact sToU_cut (by unfold succRel5S; solve_scut))
  | rel6 k => exact D.rel6_cut k
  | rel6S k => exact D.rel6S_cut k
  | rel7_1 => dsimp only [p1SuccLabelImg, P1Label.tgt, P1Label.src]; exact sToU_cut (by unfold succRel7_1; solve_scut)
  | rel7_0 => dsimp only [p1SuccLabelImg, P1Label.tgt, P1Label.src]; exact sToU_cut (by unfold succRel7_0; solve_scut)
  | rel7S isX => cases isX <;> (dsimp only [p1SuccLabelImg, P1Label.tgt, P1Label.src]; exact sToU_cut (by unfold succRel7S; solve_scut))

lemma p1SuccLabelImg_mem (D : SuccNuFullData R withPin) (l : P1Label) :
    p1SuccLabelImg R withPin D l ∈ TwistEnd.gr (p1SuccDataU R withPin) l.deg := by
  cases l with
  | kron b isX =>
    fin_cases b <;> cases isX
    · exact sToUMat_mem (succYP_mem R)
    · exact sToUMat_mem (succXP_mem R)
    · exact sToUMat_mem (succYR_mem R)
    · exact sToUMat_mem (succXR_mem R)
    · exact sToUMat_mem (succYQ_mem R)
    · exact sToUMat_mem (succXQ_mem R)
  | h1 => exact sToUMat_mem (succH1_mem R)
  | h0 => exact sToUMat_mem (succH0_mem R)
  | iota1 => exact sToUMat_mem (succIota1_mem R)
  | iota00 => exact sToUMat_mem (succIota00_mem R)
  | iota01 => exact sToUMat_mem (succIota01_mem R)
  | iotaR0 => exact sToUMat_mem (succIotaR0_mem R)
  | iotaRX => exact sToUMat_mem (succIotaRX_mem R)
  | iotaRY => exact sToUMat_mem (succIotaRY_mem R)
  | abv w k =>
    fin_cases w
    · exact sToUMat_mem (succA_mem R k)
    · exact sToUMat_mem (succB_mem R k)
    · exact D.nu_mem k
  | abvR w k =>
    fin_cases w
    · exact zero_mem _
    · exact zero_mem _
    · exact D.nuR_mem k
  | c k => exact sToUMat_mem (succC_mem R k)
  | cR _ => exact zero_mem _
  | mn w =>
    fin_cases w
    · exact sToUMat_mem (succM_mem R)
    · exact sToUMat_mem (succN_mem R)
  | mnR w isX =>
    fin_cases w
    · exact sToUMat_mem (succMR_mem R isX)
    · exact sToUMat_mem (succNR_mem R isX)
  | t => exact sToUMat_mem (succT_mem R)
  | g => exact sToUMat_mem (succG_mem R)
  | eta =>
    cases withPin with
    | false => exact zero_mem _
    | true => exact sToUMat_mem (succEta_mem R)
  | q w k =>
    fin_cases w
    · exact sToUMat_mem (succQ0_mem R k)
    · exact sToUMat_mem (succQ1_mem R k)
  | qR w k =>
    fin_cases w
    · exact sToUMat_mem (succQ0R_mem R k)
    · exact sToUMat_mem (succQ1R_mem R k)
  | vz w k =>
    fin_cases w
    · exact sToUMat_mem (succV_mem R k)
    · exact sToUMat_mem (succZ_mem R k)
  | vzR w k =>
    fin_cases w
    · exact sToUMat_mem (succVR_mem R k)
    · exact sToUMat_mem (succZR_mem R k)
  | rel1 _ => exact zero_mem _
  | rel1S _ => exact zero_mem _
  | rel2 => exact sToUMat_mem (succRel2_mem R)
  | rel2S => exact sToUMat_mem (succRel2S_mem R)
  | rel3 k => exact D.rel3_mem k
  | rel3S k => exact D.rel3S_mem k
  | rel4 k => exact sToUMat_mem (succRel4_mem R k)
  | rel4S k => exact sToUMat_mem (succRel4S_mem R k)
  | rel4U k => exact sToUMat_mem (succRel4U_mem R k)
  | rel4W => exact sToUMat_mem (succRel4W_mem R)
  | rel5 k => exact sToUMat_mem (succRel5_mem R k)
  | rel5S k => exact sToUMat_mem (succRel5S_mem R k)
  | rel6 k => exact D.rel6_mem k
  | rel6S k => exact D.rel6S_mem k
  | rel7_1 => exact sToUMat_mem (succRel7_1_mem R)
  | rel7_0 => exact sToUMat_mem (succRel7_0_mem R)
  | rel7S isX => exact sToUMat_mem (succRel7S_mem R isX)

end Helpers

/-! ## Section 4: `QuiverEvaluation` and DG algebra homomorphism -/

/-- Underlying `QuiverEvaluation` of `p1DiagQuiver withPin` into `TwistEnd.dga (p1SuccDataU R withPin)`. -/
def p1SuccBaseEval (R : Type) [CommRing R] (withPin : Bool) (D : SuccNuFullData R withPin) :
    @QuiverEvaluation R _ 8 (p1DiagQuiver withPin)
      (TwistEnd.Mat (p1SuccDataU R withPin)) _ _ :=
  @QuiverEvaluation.mk R _ 8 (p1DiagQuiver withPin)
    (TwistEnd.Mat (p1SuccDataU R withPin)) _ _
    (fun v ↦ sToUMat R withPin (sIdem R v))
    sToUMat_idem_ortho
    (fun a ↦ p1SuccLabelImg R withPin D a.1)
    (fun ⟨l, _, _, ht⟩ ↦ by cases ht; exact (p1SuccLabelImg_cut D l).1)
    (fun ⟨l, _, hs, _⟩ ↦ by cases hs; exact (p1SuccLabelImg_cut D l).2)

section DiffCheck

variable {R : Type} [CommRing R] {withPin : Bool}

private abbrev baseEv (D : SuccNuFullData R withPin) :
    pathAlgebra R (P1V withPin) →ₐ[R] TwistEnd.Mat (p1SuccDataU R withPin) :=
  @QuiverEvaluation.algHom R _ 8 (p1DiagQuiver withPin) _ _ _ (p1SuccBaseEval R withPin D)

private lemma baseEv_pA (D : SuccNuFullData R withPin) (l : P1Label) (hl : l.isPin = false) :
    baseEv D (pA (withPin := withPin) R l hl) = p1SuccLabelImg R withPin D l :=
  @QuiverEvaluation.algHom_arrow R _ 8 (p1DiagQuiver withPin) _ _ _
    (p1SuccBaseEval R withPin D) l.src l.tgt ⟨l, Or.inr hl, rfl, rfl⟩

private lemma baseEv_pa0 (D : SuccNuFullData R withPin) :
    baseEv D (pa0 (withPin := withPin) R) = sToUMat R withPin (sPa0 R) := by
  conv_lhs => unfold pa0
  rw [map_mul, map_mul, baseEv_pA, baseEv_pA, baseEv_pA]
  simp only [p1SuccLabelImg, ← map_mul, succPa0_eq, sPa0]

private lemma baseEv_pa1 (D : SuccNuFullData R withPin) :
    baseEv D (pa1 (withPin := withPin) R) = sToUMat R withPin (sPa1 R) := by
  conv_lhs => unfold pa1
  rw [map_mul, map_mul, baseEv_pA, baseEv_pA, baseEv_pA]
  simp only [p1SuccLabelImg, ← map_mul, succPa1_eq, sPa1]

private lemma baseEv_pb0 (D : SuccNuFullData R withPin) :
    baseEv D (pb0 (withPin := withPin) R) = sToUMat R withPin (sPb0 R) := by
  conv_lhs => unfold pb0
  rw [map_mul, map_mul, baseEv_pA, baseEv_pA, baseEv_pA]
  simp only [p1SuccLabelImg, ← map_mul, succPb0_eq, sPb0]

private lemma baseEv_pb1 (D : SuccNuFullData R withPin) :
    baseEv D (pb1 (withPin := withPin) R) = sToUMat R withPin (sPb1 R) := by
  conv_lhs => unfold pb1
  rw [map_mul, map_mul, baseEv_pA, baseEv_pA, baseEv_pA]
  simp only [p1SuccLabelImg, ← map_mul, succPb1_eq, sPb1]

private lemma baseEv_spa0 (D : SuccNuFullData R withPin) :
    baseEv D (spa0 (withPin := withPin) R) = sToUMat R withPin (sSpa0 R) := by
  conv_lhs => unfold spa0; simp only [map_add, map_mul, baseEv_pA, p1SuccLabelImg, mul_zero, add_zero]
  rw [← map_mul, succSpa0_eq]

private lemma baseEv_spa1 (D : SuccNuFullData R withPin) :
    baseEv D (spa1 (withPin := withPin) R) = sToUMat R withPin (sSpa1 R) := by
  conv_lhs => unfold spa1; simp only [map_add, map_neg, map_mul, baseEv_pA, p1SuccLabelImg, mul_zero, add_zero]
  rw [← map_mul, succSpa1_eq, ← map_neg]
  congr 1; rw [neg_add, ← sSingle_neg, ← sSingle_neg, neg_neg, neg_neg]

private lemma baseEv_spa2 (D : SuccNuFullData R withPin) :
    baseEv D (spa2 (withPin := withPin) R) = sToUMat R withPin (sSpa2 R) := by
  conv_lhs => unfold spa2; simp only [map_add, map_neg, map_mul, baseEv_pA, p1SuccLabelImg, mul_zero, add_zero]
  rw [← map_mul, succSpa2_eq, ← map_neg]
  congr 1; rw [← sSingle_neg, neg_neg]

private lemma baseEv_spb0 (D : SuccNuFullData R withPin) :
    baseEv D (spb0 (withPin := withPin) R) = sToUMat R withPin (sSpb0 R) := by
  conv_lhs => unfold spb0; simp only [map_add, map_mul, baseEv_pA, p1SuccLabelImg, mul_zero, add_zero]
  rw [← map_mul, succSpb0_eq]

private lemma baseEv_spb1 (D : SuccNuFullData R withPin) :
    baseEv D (spb1 (withPin := withPin) R) = sToUMat R withPin (sSpb1 R) := by
  conv_lhs => unfold spb1; simp only [map_add, map_neg, map_mul, baseEv_pA, p1SuccLabelImg, mul_zero, add_zero]
  rw [← map_mul, succSpb1_eq, ← map_neg]
  congr 1; rw [neg_add, ← sSingle_neg, ← sSingle_neg, neg_neg, neg_neg]

private lemma baseEv_spb2 (D : SuccNuFullData R withPin) :
    baseEv D (spb2 (withPin := withPin) R) = sToUMat R withPin (sSpb2 R) := by
  conv_lhs => unfold spb2; simp only [map_add, map_neg, map_mul, baseEv_pA, p1SuccLabelImg, mul_zero, add_zero]
  rw [← map_mul, succSpb2_eq, ← map_neg]
  congr 1; rw [neg_add, ← sSingle_neg, ← sSingle_neg, neg_neg, neg_neg]

lemma p1SuccBaseEval_boundary (D : SuccNuFullData R withPin) {i j : Fin 8}
    (a : @Quiver.Hom (Fin 8) (p1DiagQuiver withPin) i j) :
    TwistEnd.dLin (p1SuccDataU R withPin) (p1SuccLabelImg R withPin D a.1) =
      (@QuiverEvaluation.algHom R _ 8 (p1DiagQuiver withPin) _ _ _ (p1SuccBaseEval R withPin D))
        (p1LabelBoundary (withPin := withPin) R a.1) := by
  change _ = baseEv D (p1LabelBoundary (withPin := withPin) R a.1)
  rcases a with ⟨l, hl, _, _⟩
  dsimp only
  cases l with
  | kron b isX =>
    fin_cases b <;> cases isX <;>
      simp only [p1SuccLabelImg, p1LabelBoundary, sToUMat_d, map_zero,
        sD_succXP, sD_succYP, sD_succXR, sD_succYR, sD_succXQ, sD_succYQ]
  | h1 => simp only [p1SuccLabelImg, p1LabelBoundary, sToUMat_d, sD_succH1, map_zero]
  | h0 => simp only [p1SuccLabelImg, p1LabelBoundary, sToUMat_d, sD_succH0, map_sub, map_mul, baseEv_pA]
  | iota1 => simp only [p1SuccLabelImg, p1LabelBoundary, sToUMat_d, sD_succIota1, map_zero]
  | iota00 => simp only [p1SuccLabelImg, p1LabelBoundary, sToUMat_d, sD_succIota00, map_zero]
  | iota01 => simp only [p1SuccLabelImg, p1LabelBoundary, sToUMat_d, sD_succIota01, map_zero]
  | iotaR0 =>
    simp only [p1SuccLabelImg, p1LabelBoundary, sToUMat_d, sD_succIotaR0, map_sub, map_mul, baseEv_pA]
  | iotaRX =>
    simp only [p1SuccLabelImg, p1LabelBoundary, sToUMat_d, sD_succIotaRX, map_sub, map_mul, baseEv_pA]
  | iotaRY =>
    simp only [p1SuccLabelImg, p1LabelBoundary, sToUMat_d, sD_succIotaRY, map_sub, map_mul, baseEv_pA]
  | abv w k =>
    fin_cases w
    · simp only [p1SuccLabelImg, p1LabelBoundary, sToUMat_d, sD_succA, map_zero]
    · simp only [p1SuccLabelImg, p1LabelBoundary, sToUMat_d, sD_succB, map_zero]
    · simp only [p1SuccLabelImg, p1LabelBoundary, D.d_nu, map_zero]
  | abvR w k =>
    fin_cases w <;> fin_cases k
    · simp only [p1SuccLabelImg, p1LabelBoundary, map_zero, map_mul, baseEv_pA, Fin.isValue]
      rw [← map_mul, succYR_mul_succA_zero, map_zero]
    · simp only [p1SuccLabelImg, p1LabelBoundary, map_zero, map_sub, map_mul, baseEv_pA, Fin.isValue]
      rw [← map_mul, ← map_mul, ← map_sub]
      exact ((congrArg (sToUMat R withPin) (succXR_succA_sub_succYR_succA (withPin := withPin) R 0)).trans (map_zero _)).symm
    · simp only [p1SuccLabelImg, p1LabelBoundary, map_zero, map_sub, map_mul, baseEv_pA, Fin.isValue]
      rw [← map_mul, ← map_mul, ← map_sub]
      exact ((congrArg (sToUMat R withPin) (succXR_succA_sub_succYR_succA (withPin := withPin) R 1)).trans (map_zero _)).symm
    · simp only [p1SuccLabelImg, p1LabelBoundary, map_zero, map_mul, baseEv_pA, Fin.isValue]
      rw [← map_mul, succXR_mul_succA_two, map_zero]
    · simp only [p1SuccLabelImg, p1LabelBoundary, map_zero, map_mul, baseEv_pA, Fin.isValue]
      rw [← map_mul, succYR_mul_succB_zero, map_zero]
    · simp only [p1SuccLabelImg, p1LabelBoundary, map_zero, map_sub, map_mul, baseEv_pA, Fin.isValue]
      rw [← map_mul, ← map_mul, ← map_sub]
      exact ((congrArg (sToUMat R withPin) (succXR_succB_sub_succYR_succB (withPin := withPin) R 0)).trans (map_zero _)).symm
    · simp only [p1SuccLabelImg, p1LabelBoundary, map_zero, map_sub, map_mul, baseEv_pA, Fin.isValue]
      rw [← map_mul, ← map_mul, ← map_sub]
      exact ((congrArg (sToUMat R withPin) (succXR_succB_sub_succYR_succB (withPin := withPin) R 1)).trans (map_zero _)).symm
    · simp only [p1SuccLabelImg, p1LabelBoundary, map_zero, map_mul, baseEv_pA, Fin.isValue]
      rw [← map_mul, succXR_mul_succB_two, map_zero]
    · simpa only [p1SuccLabelImg, p1LabelBoundary, map_mul, baseEv_pA, Fin.zero_eta, Fin.isValue] using D.d_nuR0
    · simpa only [p1SuccLabelImg, p1LabelBoundary, map_sub, map_mul, baseEv_pA, Fin.mk_one, Fin.isValue] using D.d_nuR1
    · simpa only [p1SuccLabelImg, p1LabelBoundary, map_sub, map_mul, baseEv_pA, Fin.reduceFinMk, Fin.isValue] using D.d_nuR2
    · simpa only [p1SuccLabelImg, p1LabelBoundary, map_mul, baseEv_pA, Fin.reduceFinMk, Fin.isValue] using D.d_nuR3
  | c k => simp only [p1SuccLabelImg, p1LabelBoundary, sToUMat_d, sD_succC, map_zero]
  | cR k =>
    fin_cases k
    · simp only [p1SuccLabelImg, p1LabelBoundary, map_zero, map_mul, baseEv_pA, Fin.isValue]
      rw [← map_mul, succYR_mul_succC_zero, map_zero]
    · simp only [p1SuccLabelImg, p1LabelBoundary, map_zero, map_sub, map_mul, baseEv_pA, Fin.isValue]
      rw [← map_mul, ← map_mul, ← map_sub]
      exact ((congrArg (sToUMat R withPin) (succXR_succC_sub_succYR_succC (withPin := withPin) R 0)).trans (map_zero _)).symm
    · simp only [p1SuccLabelImg, p1LabelBoundary, map_zero, map_sub, map_mul, baseEv_pA, Fin.isValue]
      rw [← map_mul, ← map_mul, ← map_sub]
      exact ((congrArg (sToUMat R withPin) (succXR_succC_sub_succYR_succC (withPin := withPin) R 1)).trans (map_zero _)).symm
    · simp only [p1SuccLabelImg, p1LabelBoundary, map_zero, map_sub, map_mul, baseEv_pA, Fin.isValue]
      rw [← map_mul, ← map_mul, ← map_sub]
      exact ((congrArg (sToUMat R withPin) (succXR_succC_sub_succYR_succC (withPin := withPin) R 2)).trans (map_zero _)).symm
    · simp only [p1SuccLabelImg, p1LabelBoundary, map_zero, map_mul, baseEv_pA, Fin.isValue]
      rw [← map_mul, succXR_mul_succC_three, map_zero]
  | mn w =>
    fin_cases w
    · simp only [p1SuccLabelImg, p1LabelBoundary, sToUMat_d, sD_succM, map_zero]
    · simp only [p1SuccLabelImg, p1LabelBoundary, sToUMat_d, sD_succN, map_zero]
  | mnR w isX =>
    fin_cases w <;> cases isX
    · simp only [p1SuccLabelImg, p1LabelBoundary, sToUMat_d, sD_succMR_false, map_mul, baseEv_pA]
    · simp only [p1SuccLabelImg, p1LabelBoundary, sToUMat_d, sD_succMR_true, map_mul, baseEv_pA]
    · simp only [p1SuccLabelImg, p1LabelBoundary, sToUMat_d, sD_succNR_false, map_mul, baseEv_pA]
    · simp only [p1SuccLabelImg, p1LabelBoundary, sToUMat_d, sD_succNR_true, map_mul, baseEv_pA]
  | t => simp only [p1SuccLabelImg, p1LabelBoundary, sToUMat_d, sD_succT, map_zero]
  | g => simp only [p1SuccLabelImg, p1LabelBoundary, sToUMat_d, sD_succG, map_zero]
  | eta =>
    cases withPin with
    | false => cases hl with
      | inl h => cases h
      | inr h => cases h
    | true =>
      simp only [p1SuccLabelImg, p1LabelBoundary, sToUMat_d, sD_succEta, map_sub, baseEv_pA]
  | q w k =>
    fin_cases w
    · simp only [p1SuccLabelImg, p1LabelBoundary, sToUMat_d, sD_succQ0, map_zero]
    · simp only [p1SuccLabelImg, p1LabelBoundary, sToUMat_d, sD_succQ1, map_zero]
  | qR w k =>
    fin_cases w <;> fin_cases k
    · simp only [p1SuccLabelImg, p1LabelBoundary, sToUMat_d, map_sub, map_mul, baseEv_pA,
        Fin.zero_eta, Fin.isValue, sD_succQ0R, Fin.castSucc_zero, Fin.succ_zero_eq_one]
    · simp only [p1SuccLabelImg, p1LabelBoundary, sToUMat_d, map_sub, map_mul, baseEv_pA,
        Fin.mk_one, Fin.isValue, sD_succQ0R, Fin.castSucc_one, Fin.succ_one_eq_two]
    · simp only [p1SuccLabelImg, p1LabelBoundary, sToUMat_d, map_sub, map_mul, baseEv_pA,
        Fin.zero_eta, Fin.isValue, sD_succQ1R, Fin.castSucc_zero, Fin.succ_zero_eq_one]
    · simp only [p1SuccLabelImg, p1LabelBoundary, sToUMat_d, map_sub, map_mul, baseEv_pA,
        Fin.mk_one, Fin.isValue, sD_succQ1R, Fin.castSucc_one, Fin.succ_one_eq_two]
  | vz w k =>
    fin_cases w
    · simp only [p1SuccLabelImg, p1LabelBoundary, sToUMat_d, sD_succV, map_zero]
    · simp only [p1SuccLabelImg, p1LabelBoundary, sToUMat_d, sD_succZ, map_zero]
  | vzR w k =>
    fin_cases w <;> fin_cases k
    · simp only [p1SuccLabelImg, p1LabelBoundary, sToUMat_d, map_sub, map_mul, baseEv_pA,
        Fin.zero_eta, Fin.isValue, sD_succVR, Fin.castSucc_zero, Fin.succ_zero_eq_one]
    · simp only [p1SuccLabelImg, p1LabelBoundary, sToUMat_d, map_sub, map_mul, baseEv_pA,
        Fin.mk_one, Fin.isValue, sD_succVR, Fin.castSucc_one, Fin.succ_one_eq_two]
    · simp only [p1SuccLabelImg, p1LabelBoundary, sToUMat_d, map_sub, map_mul, baseEv_pA,
        Fin.reduceFinMk, Fin.isValue, sD_succVR, Fin.reduceCastSucc, Fin.reduceSucc]
    · simp only [p1SuccLabelImg, p1LabelBoundary, sToUMat_d, map_sub, map_mul, baseEv_pA,
        Fin.zero_eta, Fin.isValue, sD_succZR, Fin.castSucc_zero, Fin.succ_zero_eq_one]
    · simp only [p1SuccLabelImg, p1LabelBoundary, sToUMat_d, map_sub, map_mul, baseEv_pA,
        Fin.mk_one, Fin.isValue, sD_succZR, Fin.castSucc_one, Fin.succ_one_eq_two]
    · simp only [p1SuccLabelImg, p1LabelBoundary, sToUMat_d, map_sub, map_mul, baseEv_pA,
        Fin.reduceFinMk, Fin.isValue, sD_succZR, Fin.reduceCastSucc, Fin.reduceSucc]
  | rel1 k =>
    fin_cases k
    · simp only [p1SuccLabelImg, p1LabelBoundary, map_zero, map_mul, baseEv_pA]
      rw [← map_mul, ← map_mul, show (0 : Fin 4) = (0 : Fin 3).castSucc from rfl, succRel1_eq, map_zero]
    · simp only [p1SuccLabelImg, p1LabelBoundary, map_zero, map_mul, baseEv_pA]
      rw [← map_mul, ← map_mul, show (1 : Fin 4) = (1 : Fin 3).castSucc from rfl, succRel1_eq, map_zero]
    · simp only [p1SuccLabelImg, p1LabelBoundary, map_zero, map_mul, baseEv_pA]
      rw [← map_mul, ← map_mul, show (2 : Fin 4) = (2 : Fin 3).castSucc from rfl, succRel1_eq, map_zero]
  | rel1S k =>
    fin_cases k <;> (
      simp only [p1SuccLabelImg, p1LabelBoundary, map_zero, map_sub, map_add, map_neg, map_mul,
        baseEv_pA, mul_zero, add_zero, sub_zero]
      rw [← map_mul, succRel1S_eq, map_zero]
      simp)
  | rel2 =>
    simp only [p1SuccLabelImg, p1LabelBoundary, sToUMat_d, sD_succRel2, dot3, dot4,
      Fin.sum_univ_three, Fin.sum_univ_four, map_add, map_sub, map_mul, baseEv_pA]
  | rel2S =>
    simp only [p1SuccLabelImg, p1LabelBoundary, sToUMat_d, sD_succRel2S, tele3, tele4,
      succTele3, succTele4, map_add, map_sub, map_mul, map_zero, baseEv_pA]
  | rel3 k =>
    fin_cases k
    · simpa only [p1SuccLabelImg, p1LabelBoundary, map_sub, map_mul, baseEv_pA, Fin.zero_eta] using D.d_rel3_0
    · simpa only [p1SuccLabelImg, p1LabelBoundary, map_mul, baseEv_pA, Fin.mk_one] using D.d_rel3_1
  | rel3S k =>
    fin_cases k
    · simpa only [p1SuccLabelImg, p1LabelBoundary, map_sub, map_add, map_mul, baseEv_pA, Fin.zero_eta] using
        D.d_rel3S_0
    · simpa only [p1SuccLabelImg, p1LabelBoundary, map_sub, map_add, map_neg, map_mul,
        baseEv_pA, Fin.mk_one] using D.d_rel3S_1
    · simpa only [p1SuccLabelImg, p1LabelBoundary, map_sub, map_add, map_neg, map_mul,
        baseEv_pA, Fin.reduceFinMk] using D.d_rel3S_2
  | rel4 k =>
    simp only [p1SuccLabelImg, p1LabelBoundary, sToUMat_d, sD_succRel4, lhs4, sLhs4,
      map_add, map_sub, map_mul, baseEv_pA, baseEv_pa0, baseEv_pa1, baseEv_pb0, baseEv_pb1]
  | rel4S k =>
    simp only [p1SuccLabelImg, p1LabelBoundary, sToUMat_d, sD_succRel4S, corrS4, sCorrS4,
      map_add, map_sub, map_mul, baseEv_pA, baseEv_pa0, baseEv_pa1, baseEv_pb0, baseEv_pb1]
  | rel4U k =>
    simp only [p1SuccLabelImg, p1LabelBoundary, sToUMat_d, sD_succRel4U, corrU4, sCorrU4,
      map_add, map_sub, map_mul, baseEv_pA,
      baseEv_spa0, baseEv_spa1, baseEv_spa2, baseEv_spb0, baseEv_spb1, baseEv_spb2]
  | rel4W =>
    simp only [p1SuccLabelImg, p1LabelBoundary, sToUMat_d, sD_succRel4W, corrW4, sCorrW4,
      map_add, map_sub, map_mul, baseEv_pA,
      baseEv_spa0, baseEv_spa1, baseEv_spa2, baseEv_spb0, baseEv_spb1, baseEv_spb2]
  | rel5 k =>
    fin_cases k <;>
      simp only [p1SuccLabelImg, p1LabelBoundary, sToUMat_d, sD_succRel5, sRel5Boundary,
        map_sub, map_mul, baseEv_pA, baseEv_pa0, baseEv_pa1]
  | rel5S k =>
    fin_cases k <;>
      simp only [p1SuccLabelImg, p1LabelBoundary, sToUMat_d, sD_succRel5S, sRel5SBoundary,
        map_add, map_sub, map_neg, map_mul, baseEv_pA, mul_zero, zero_mul, add_zero, sub_zero,
        baseEv_spa0, baseEv_spa1, baseEv_spa2]
  | rel6 k =>
    fin_cases k
    · simpa only [p1SuccLabelImg, p1LabelBoundary, map_sub, map_mul, baseEv_pA, baseEv_pa0, Fin.zero_eta] using
        D.d_rel6_0
    · simpa only [p1SuccLabelImg, p1LabelBoundary, map_add, map_sub, map_mul, baseEv_pA, Fin.mk_one] using
        D.d_rel6_1
    · simpa only [p1SuccLabelImg, p1LabelBoundary, map_sub, map_mul, baseEv_pA, baseEv_pa1, Fin.reduceFinMk] using
        D.d_rel6_2
  | rel6S k =>
    fin_cases k
    · simpa only [p1SuccLabelImg, p1LabelBoundary, map_add, map_sub, map_neg, map_mul,
        baseEv_pA, zero_sub, baseEv_spa0, Fin.zero_eta] using D.d_rel6S_0
    · simpa only [p1SuccLabelImg, p1LabelBoundary, map_add, map_sub, map_neg, map_mul,
        baseEv_pA, zero_sub, Fin.mk_one] using D.d_rel6S_1
    · simpa only [p1SuccLabelImg, p1LabelBoundary, map_add, map_sub, map_neg, map_mul,
        baseEv_pA, zero_sub, Fin.reduceFinMk] using D.d_rel6S_2
    · simpa only [p1SuccLabelImg, p1LabelBoundary, map_add, map_sub, map_neg, map_mul,
        baseEv_pA, zero_sub, baseEv_spa2, Fin.reduceFinMk] using D.d_rel6S_3
    · simpa only [p1SuccLabelImg, p1LabelBoundary, map_add, map_sub, map_neg, map_mul,
        baseEv_pA, zero_sub, baseEv_spa1, Fin.reduceFinMk] using D.d_rel6S_4
  | rel7_1 =>
    simp only [p1SuccLabelImg, p1LabelBoundary, sToUMat_d, sD_succRel7_1, dot3, sDot3,
      map_add, map_sub, map_mul, baseEv_pA, baseEv_pb0, baseEv_pb1]
  | rel7_0 =>
    simp only [p1SuccLabelImg, p1LabelBoundary, sToUMat_d, sD_succRel7_0, dot3, sDot3,
      map_add, map_mul, baseEv_pA, baseEv_pb0]
  | rel7S isX =>
    cases isX <;>
      simp only [p1SuccLabelImg, p1LabelBoundary, sToUMat_d, sD_succRel7S, sRel7SBoundary,
        dot3, sDot3, tele3, succTele3, map_add, map_sub, map_neg, map_mul, map_zero,
        baseEv_pA, baseEv_pb0, baseEv_pb1, baseEv_spb0, baseEv_spb1, baseEv_spb2]

end DiffCheck

/-- The base DG algebra homomorphism `p1Alg R withPin → TwistEnd.dga (p1SuccDataU R withPin)`
realizing the successor 8-vertex diagram of Construction 3.7 from a `SuccNuFullData` witness. -/
def p1SuccBaseHom (R : Type) [CommRing R] (withPin : Bool) (D : SuccNuFullData R withPin) :
    (p1Alg R withPin).Hom (TwistEnd.dga (p1SuccDataU R withPin)) :=
  @quiverEvalToDGAHom R _ 8 (p1DiagQuiver withPin)
    (p1QD R withPin)
    (TwistEnd.dga (p1SuccDataU R withPin))
    (p1SuccBaseEval R withPin D)
    (fun v ↦ sToUMat_mem (withPin := withPin) (sIdem_mem R v))
    (fun v ↦ by
      change TwistEnd.dLin (p1SuccDataU R withPin) (sToUMat R withPin (sIdem R v)) = 0
      rw [sToUMat_d, sIdem_d, map_zero])
    (fun a ↦ p1SuccLabelImg_mem D a.1)
    (fun a ↦ p1SuccBaseEval_boundary D a)

/-! ## Section 5: Evaluation, vertex-map, and basic-agreement lemmas -/

@[simp] lemma p1SuccBaseHom_idem (R : Type) [CommRing R] (withPin : Bool)
    (D : SuccNuFullData R withPin) (v : Fin 8) :
    (p1SuccBaseHom R withPin D).toAlgebraHom (eP1 (withPin := withPin) R v) =
      sToUMat R withPin (sIdem R v) :=
  @QuiverEvaluation.algHom_idem R _ 8 (p1DiagQuiver withPin) _ _ _
    (p1SuccBaseEval R withPin D) v

@[simp] lemma p1SuccBaseHom_pA (R : Type) [CommRing R] (withPin : Bool)
    (D : SuccNuFullData R withPin) (l : P1Label) (hl : l.isPin = false) :
    (p1SuccBaseHom R withPin D).toAlgebraHom (pA (withPin := withPin) R l hl) =
      p1SuccLabelImg R withPin D l :=
  @QuiverEvaluation.algHom_arrow R _ 8 (p1DiagQuiver withPin) _ _ _
    (p1SuccBaseEval R withPin D) l.src l.tgt ⟨l, Or.inr hl, rfl, rfl⟩

@[simp] lemma p1SuccBaseHom_aEta (R : Type) [CommRing R] (D : SuccNuFullData R true) :
    (p1SuccBaseHom R true D).toAlgebraHom (aEta R) = sToUMat R true (succEta R) :=
  @QuiverEvaluation.algHom_arrow R _ 8 (p1DiagQuiver true) _ _ _
    (p1SuccBaseEval R true D) 5 4 mkEta

lemma p1SuccBaseHom_ofArrow (R : Type) [CommRing R] (withPin : Bool)
    (D : SuccNuFullData R withPin) {i j : Fin 8}
    (a : @Quiver.Hom (Fin 8) (p1DiagQuiver withPin) i j) :
    (p1SuccBaseHom R withPin D).toAlgebraHom
        (@ofArrow R (Fin 8) _ (p1DiagQuiver withPin) i j a) =
      p1SuccLabelImg R withPin D a.1 :=
  @QuiverEvaluation.algHom_arrow R _ 8 (p1DiagQuiver withPin) _ _ _
    (p1SuccBaseEval R withPin D) i j a

/-- `p1SuccBaseHom` maps each vertex idempotent `e_k` to the diagonal projection onto `j.vert = k`. -/
theorem p1SuccBaseHom_vertexMap (R : Type) [CommRing R] (withPin : Bool)
    (D : SuccNuFullData R withPin) :
    P1DiagVertexMap R withPin (p1SuccBaseHom R withPin D) := by
  intro k j i
  change TwistEnd.val (p1SuccDataU R withPin)
      ((p1SuccBaseHom R withPin D).toAlgebraHom (eP1 (withPin := withPin) R k)) j i = _
  rw [p1SuccBaseHom_idem]
  change (p1LocUHom R withPin).toAlgebraHom (sVal R (sIdem (withPin := withPin) R k) j i) = _
  rw [val_sIdem]
  split_ifs
  · rfl
  · exact map_zero (p1LocUHom R withPin).toAlgebraHom

/-- `p1SuccBaseHom` agrees with all `ν`-free successor matrices used by `SuccTriBasic`. -/
theorem p1SuccBaseHom_basicAgree (R : Type) [CommRing R] (withPin : Bool)
    (D : SuccNuFullData R withPin) :
    SuccBasicAgree R withPin (p1SuccBaseHom R withPin D) where
  xP := p1SuccBaseHom_pA R withPin D (.kron 0 true) rfl
  yP := p1SuccBaseHom_pA R withPin D (.kron 0 false) rfl
  xR := p1SuccBaseHom_pA R withPin D (.kron 1 true) rfl
  yR := p1SuccBaseHom_pA R withPin D (.kron 1 false) rfl
  xQ := p1SuccBaseHom_pA R withPin D (.kron 2 true) rfl
  yQ := p1SuccBaseHom_pA R withPin D (.kron 2 false) rfl
  t := p1SuccBaseHom_pA R withPin D .t rfl
  h0 := p1SuccBaseHom_pA R withPin D .h0 rfl
  iotaRY := p1SuccBaseHom_pA R withPin D .iotaRY rfl
  a k := p1SuccBaseHom_pA R withPin D (.abv 0 k) rfl
  b k := p1SuccBaseHom_pA R withPin D (.abv 1 k) rfl
  c k := p1SuccBaseHom_pA R withPin D (.c k) rfl
  aR k := p1SuccBaseHom_pA R withPin D (.abvR 0 k) rfl
  bR k := p1SuccBaseHom_pA R withPin D (.abvR 1 k) rfl
  cR k := p1SuccBaseHom_pA R withPin D (.cR k) rfl
  q0 k := p1SuccBaseHom_pA R withPin D (.q 0 k) rfl
  q1 k := p1SuccBaseHom_pA R withPin D (.q 1 k) rfl
  rel2 := p1SuccBaseHom_pA R withPin D .rel2 rfl
  rel2S := p1SuccBaseHom_pA R withPin D .rel2S rfl

end IntegralARC.ProjectiveLine
