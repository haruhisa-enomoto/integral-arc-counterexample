/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.DivisionSPProj
public import IntegralARC.ProjectiveLine.PredIota

/-! # Non-`ν` basic arrow homotopies for `Succ ∘ Pred` (`SPProjBimMap`)

Over an arbitrary commutative ring `R : Type`, packages `PredSPAgree` (extending
`spDiagHyp` and `PredBasicAgree` with the remaining non-`ν` `PredModel`/`PredRel`/`PredIota`
equalities for `σ.comp (p1LocUHom R true)`), defines the explicit projection-homotopy row
`spAlphaBasic` for all Group A and Group B `P1Label`s:

- Group A: `kron` (`xP, yP, xR, yR, xQ, yQ`), `t, g, eta`, `abv 0/1` (`a, b`), `c`,
  `abvR 0/1` (`aR, bR`), `cR`, `mn 0/1` (`M, N`), `mnR 0/1` (`MR, NR`), `q`, `qR`,
  `vz`, `vzR`, `rel2`, `rel2S`.
- Group B: `h1`, `rel1`, `h0`, `rel1S`.

and verifies `SPProjBimMap`'s grading, vertex-support, left/right idempotent cut, and
differential chain equations for every Group A and Group B label, delegating Group C
(`iota*, rel4*, rel5*, rel7*`) and Group D (`abv 2, abvR 2, rel3*, rel6*`) to a callback
`αRest` (none of whose labels appear in Group A/B boundaries).
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra
open DifferentialGraded DifferentialGradedAlgebra
open IntegralARC.Kernel IntegralARC.Kernel.TwistCol IntegralARC.Crossing

/-! ## Section 1: `PredSPAgree` and entry-evaluation helpers -/

set_option backward.isDefEq.respectTransparency false

section Helpers

variable (R : Type) [CommRing R]

/-- Full non-`ν` agreement of `σ : p1LocU R true → TwistEnd (p1PredData R D)` with the explicit
predecessor matrices from `PredModel`, `PredRel`, and `PredIota`. -/
structure PredSPAgree (D : PredData R) (H : PredHData R D) (R4 : PredRel4Data R D)
    (I : PredIotaData R D)
    (σ : (p1LocU R true).Hom (TwistEnd.dga (p1PredData R D))) : Prop where
  hv : spDiagHyp R D σ
  basic : PredBasicAgree R D H (σ.comp (p1LocUHom R true))
  g : (σ.comp (p1LocUHom R true)).toAlgebraHom (ag (withPin := true) R) = predG R D
  eta : (σ.comp (p1LocUHom R true)).toAlgebraHom (aEta R) = predEta R D
  m : (σ.comp (p1LocUHom R true)).toAlgebraHom (aM (withPin := true) R) = predM R D
  n : (σ.comp (p1LocUHom R true)).toAlgebraHom (aN (withPin := true) R) = predN R D
  mR : ∀ isX : Bool, (σ.comp (p1LocUHom R true)).toAlgebraHom (aMR (withPin := true) R isX) = predMR R D isX
  nR : ∀ isX : Bool, (σ.comp (p1LocUHom R true)).toAlgebraHom (aNR (withPin := true) R isX) = predNR R D isX
  iota1 : (σ.comp (p1LocUHom R true)).toAlgebraHom (aiota1 (withPin := true) R) = predIota1 R D I
  iota01 : (σ.comp (p1LocUHom R true)).toAlgebraHom (aiota01 (withPin := true) R) = predIota01 R D I
  iota00 : (σ.comp (p1LocUHom R true)).toAlgebraHom (aiota00 (withPin := true) R) = predIota00 R D I
  iotaR0 : (σ.comp (p1LocUHom R true)).toAlgebraHom (aiotaR0 (withPin := true) R) = 0
  iotaRX : (σ.comp (p1LocUHom R true)).toAlgebraHom (aiotaRX (withPin := true) R) = predIotaRX R D
  iotaRY : (σ.comp (p1LocUHom R true)).toAlgebraHom (aiotaRY (withPin := true) R) = predIotaRY R D
  rel1 : ∀ k : Fin 3, (σ.comp (p1LocUHom R true)).toAlgebraHom (ar1 (withPin := true) R k) = 0
  rel1S : ∀ k : Fin 4, (σ.comp (p1LocUHom R true)).toAlgebraHom (pA (withPin := true) R (.rel1S k) rfl) = 0
  rel4 : ∀ k : Fin 3, (σ.comp (p1LocUHom R true)).toAlgebraHom (ar4 (withPin := true) R k) = predRel4 R D R4 k
  rel4S : ∀ k : Fin 2, (σ.comp (p1LocUHom R true)).toAlgebraHom (ar4S (withPin := true) R k) = 0
  rel4U : ∀ k : Fin 2, (σ.comp (p1LocUHom R true)).toAlgebraHom (ar4U (withPin := true) R k) = 0
  rel4W : (σ.comp (p1LocUHom R true)).toAlgebraHom (pA (withPin := true) R .rel4W rfl) = 0
  rel5 : ∀ k : Fin 4, (σ.comp (p1LocUHom R true)).toAlgebraHom (ar5 (withPin := true) R k) = predRel5 R D k
  rel5S : ∀ k : Fin 6, (σ.comp (p1LocUHom R true)).toAlgebraHom (pA (withPin := true) R (.rel5S k) rfl) = predRel5S R D k
  rel7_1 : (σ.comp (p1LocUHom R true)).toAlgebraHom (ar7_1 (withPin := true) R) = predRel7_1 R D H I
  rel7_0 : (σ.comp (p1LocUHom R true)).toAlgebraHom (ar7_0 (withPin := true) R) = predRel7_0 R D I
  rel7S : ∀ isX : Bool, (σ.comp (p1LocUHom R true)).toAlgebraHom (pA (withPin := true) R (.rel7S isX) rfl) = 0

variable {R}

/-- Whether `l : P1Label` belongs to Group A or Group B (handled by `DivisionSPBasic`). -/
def isBasicSPLabel : P1Label → Bool
  | .kron _ _ | .h1 | .h0 | .abv 0 _ | .abv 1 _ | .abvR 0 _ | .abvR 1 _
  | .c _ | .cR _ | .mn _ | .mnR _ _ | .t | .g | .eta
  | .q _ _ | .qR _ _ | .vz _ _ | .vzR _ _
  | .rel1 _ | .rel1S _ | .rel2 | .rel2S => true
  | _ => false

/-- Convenience notation for the composite `σ ∘ p1LocUHom`. -/
abbrev spPhi {D : PredData R} (σ : (p1LocU R true).Hom (TwistEnd.dga (p1PredData R D))) :
    (p1Alg R true).Hom (TwistEnd.dga (p1PredData R D)) :=
  σ.comp (p1LocUHom R true)

/-- Entry formula for `spRho` in terms of `p1SuccBaseHom`. -/
lemma spRho_val {D : PredData R} {σ : (p1LocU R true).Hom (TwistEnd.dga (p1PredData R D))}
    {hv : spDiagHyp R D σ} (x : (p1Alg R true).A) (j i : SPIdx) :
    TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom x) j i =
      pVal R (D := D) (σ.toAlgebraHom
        (TwistEnd.val (p1SuccDataU R true)
          ((p1SuccBaseHom R true (p1SuccNu R true)).toAlgebraHom x) j.1.1 i.1.1)) j.1.2 i.1.2 := by
  change pVal R (σ.toAlgebraHom (TwistEnd.val (p1SuccDataU R true)
    (((p1SuccHom R true).comp (p1LocVHom R true)).toAlgebraHom x) j.1.1 i.1.1)) j.1.2 i.1.2 = _
  rw [p1SuccHom_comp_incl]

/-- Entry formula for `spData.δ`. -/
lemma sp_δ_eq_pub {D : PredData R} {σ : (p1LocU R true).Hom (TwistEnd.dga (p1PredData R D))}
    {hv : spDiagHyp R D σ} (j i : SPIdx) :
    (spData R D σ hv).δ j i =
      pVal R (D := D) ((spPhi σ).toAlgebraHom (p1SuccDelta R true j.1.1 i.1.1)) j.1.2 i.1.2 +
        if j.1.1 = i.1.1 then (i.1.1.deg.negOnePow : ℤ) • p1PredDelta R D j.1.2 i.1.2 else 0 := rfl

lemma spPhi_zero {D : PredData R} {σ : (p1LocU R true).Hom (TwistEnd.dga (p1PredData R D))} :
    (spPhi σ).toAlgebraHom (0 : pathAlgebra R (P1V true)) = 0 := map_zero _

lemma spPhi_neg {D : PredData R} {σ : (p1LocU R true).Hom (TwistEnd.dga (p1PredData R D))}
    (x : pathAlgebra R (P1V true)) :
    (spPhi σ).toAlgebraHom (-x) = -(spPhi σ).toAlgebraHom x := map_neg _ x

lemma spPhi_add {D : PredData R} {σ : (p1LocU R true).Hom (TwistEnd.dga (p1PredData R D))}
    (x y : pathAlgebra R (P1V true)) :
    (spPhi σ).toAlgebraHom (x + y) = (spPhi σ).toAlgebraHom x + (spPhi σ).toAlgebraHom y := map_add _ x y

lemma spPhi_sub {D : PredData R} {σ : (p1LocU R true).Hom (TwistEnd.dga (p1PredData R D))}
    (x y : pathAlgebra R (P1V true)) :
    (spPhi σ).toAlgebraHom (x - y) = (spPhi σ).toAlgebraHom x - (spPhi σ).toAlgebraHom y := map_sub _ x y

lemma spPhi_mul {D : PredData R} {σ : (p1LocU R true).Hom (TwistEnd.dga (p1PredData R D))}
    (x y : pathAlgebra R (P1V true)) :
    (spPhi σ).toAlgebraHom (x * y) = (spPhi σ).toAlgebraHom x * (spPhi σ).toAlgebraHom y := map_mul _ x y

/-- Entry formula for `spRho` applied to `x` whose `p1SuccBaseHom` image is `sToUMat M`. -/
lemma spRho_sToU {D : PredData R} {σ : (p1LocU R true).Hom (TwistEnd.dga (p1PredData R D))}
    {hv : spDiagHyp R D σ} {x : (p1Alg R true).A} {M : SMat (withPin := true) R}
    (hx : (p1SuccBaseHom R true (p1SuccNu R true)).toAlgebraHom x = sToUMat R true M)
    (j i : SPIdx) :
    TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom x) j i =
      pVal R (D := D) ((spPhi σ).toAlgebraHom (sVal R M j.1.1 i.1.1)) j.1.2 i.1.2 := by
  rw [spRho_val, hx]; rfl

/-- Entry formula for `spRho` applied to a non-pin label `l` whose `p1SuccLabelImg` is `sToUMat M`. -/
lemma spRho_pA_sToU {D : PredData R} {σ : (p1LocU R true).Hom (TwistEnd.dga (p1PredData R D))}
    {hv : spDiagHyp R D σ} (l : P1Label) (hl : l.isPin = false)
    {M : SMat (withPin := true) R}
    (hM : p1SuccLabelImg R true (p1SuccNu R true) l = sToUMat R true M) (j i : SPIdx) :
    TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom (p1ArrowElem R l)) j i =
      pVal R (D := D) ((spPhi σ).toAlgebraHom (sVal R M j.1.1 i.1.1)) j.1.2 i.1.2 :=
  spRho_sToU ((p1SuccBaseHom_pA R true (p1SuccNu R true) l hl).trans hM) j i

/-- Entry formula for `spRho` applied to a non-pin label `l` whose `p1SuccLabelImg` is `0`. -/
lemma spRho_pA_zero {D : PredData R} {σ : (p1LocU R true).Hom (TwistEnd.dga (p1PredData R D))}
    {hv : spDiagHyp R D σ} (l : P1Label) (hl : l.isPin = false)
    (hM : p1SuccLabelImg R true (p1SuccNu R true) l = 0) (j i : SPIdx) :
    TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom (p1ArrowElem R l)) j i = 0 := by
  rw [spRho_val]
  have h1 : (p1SuccBaseHom R true (p1SuccNu R true)).toAlgebraHom (p1ArrowElem R l) = 0 :=
    (p1SuccBaseHom_pA R true (p1SuccNu R true) l hl).trans hM
  rw [h1]; change pVal R (σ.toAlgebraHom 0) _ _ = 0; rw [map_zero]; rfl

/-- Entry formula for `spRho` applied to `.eta`. -/
lemma spRho_eta {D : PredData R} {σ : (p1LocU R true).Hom (TwistEnd.dga (p1PredData R D))}
    {hv : spDiagHyp R D σ} (j i : SPIdx) :
    TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom (p1ArrowElem R .eta)) j i =
      pVal R (D := D) ((spPhi σ).toAlgebraHom (sVal R (succEta R) j.1.1 i.1.1)) j.1.2 i.1.2 := by
  have heta : (p1SuccHom R true).toAlgebraHom ((p1LocVHom R true).toAlgebraHom (aEta R)) =
      sToUMat R true (succEta R) := p1SuccHom_eta R
  rw [spRho_val]
  have h := congrArg (fun f : (p1Alg R true).Hom (TwistEnd.dga (p1SuccDataU R true)) ↦ f.toAlgebraHom (aEta R))
    (p1SuccHom_comp_incl R true)
  exact congrArg (fun M ↦ pVal R (σ.toAlgebraHom (TwistEnd.val (p1SuccDataU R true) M j.1.1 i.1.1)) j.1.2 i.1.2)
    (h.symm.trans heta)

/-- Left-idempotent image under `spPhi σ`. -/
lemma spPhi_eP1 {D : PredData R} {σ : (p1LocU R true).Hom (TwistEnd.dga (p1PredData R D))}
    (hv : spDiagHyp R D σ) (v : Fin 8) :
    (spPhi σ).toAlgebraHom (eP1 (withPin := true) R v) = pIdem R v := by
  refine pVal_ext R fun j i ↦ ?_
  rw [val_pIdem]
  exact hv v j i

/-- `p1ArrowElem R l = pA R l hl` for every non-pin label. -/
lemma p1ArrowElem_eq_pA (l : P1Label) (hl : l.isPin = false) :
    p1ArrowElem R l = pA (withPin := true) R l hl := rfl

/-- `pVal` of `p1ArrowElem` for a label `l` in terms of `sSingle a b x`. -/
lemma spRho_single {D : PredData R} {σ : (p1LocU R true).Hom (TwistEnd.dga (p1PredData R D))}
    {hv : spDiagHyp R D σ} (l : P1Label) (hl : l.isPin = false)
    {a b : SuccIdx} {dx : ℤ} {x : pathAlgebra R (P1V true)}
    (hx : HasSpec R (P1V.of true a.base) (P1V.of true b.base) dx x)
    (hM : p1SuccLabelImg R true (p1SuccNu R true) l = sToUMat R true (sSingle R a b x))
    (j i : SPIdx) :
    TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom (p1ArrowElem R l)) j i =
      if j.1.1 = a ∧ i.1.1 = b then pVal R (D := D) ((spPhi σ).toAlgebraHom x) j.1.2 i.1.2 else 0 := by
  rw [spRho_pA_sToU l hl hM, val_sSingle_spec R hx]
  split_ifs
  · rfl
  · rw [spPhi_zero]; rfl

/-- Degree of the algebra element attached to a label. -/
private lemma p1ArrowElem_mem (l : P1Label) :
    p1ArrowElem R l ∈ (p1Alg R true).grading l.deg := by
  letI : Quiver.{0} (Fin 8) := p1DiagQuiver true
  exact ofArrow_mem_gradeBy (p1DiagDeg (withPin := true)) ⟨l, Or.inl rfl, rfl, rfl⟩

/-- The diagonal entry of `spData.δ` at a generator with no self-loop in either factor. -/
private lemma sp_d_singleton (R : Type) [CommRing R] (D : PredData R)
    (σ : (p1LocU R true).Hom (TwistEnd.dga (p1PredData R D))) (hv : spDiagHyp R D σ)
    {a : SuccIdx} {b : PredIdx} (hab : b.vert = a.base)
    (h1 : p1SuccDelta R true a a = 0) (h2 : p1PredDelta R D b b = 0) :
    (spData R D σ hv).δ (mkSP a b hab) (mkSP a b hab) = 0 := by
  change TwistEnd.val (p1PredData R D) (σ.toAlgebraHom ((p1LocUHom R true).toAlgebraHom (p1SuccDelta R true a a))) b b +
    (if a = a then sgn (p1SuccDataU R true) a • p1PredDelta R D b b else 0) = 0
  rw [h1, map_zero, map_zero, ite_eq_left rfl, h2, smul_zero, add_zero]; rfl

/-- Singleton `spPiRaw` sum helper for target vertices `1, 4, 5, 6`. -/
lemma spPiSum_single {D : PredData R} {H : PredHData R D}
    {σ : (p1LocU R true).Hom (TwistEnd.dga (p1PredData R D))} {hv : spDiagHyp R D σ}
    {hφ : PredBasicAgree R D H (spPhi σ)} {v : Fin 8} {g₀ : SPIdx}
    (hv₀ : ∀ g' : SPIdx, spPiRaw R D H σ hv hφ v g' = if g' = g₀ then (spData R D σ hv).f g₀ else 0)
    (x : (p1Alg R true).A) (g : SPIdx) :
    ∑ g' : SPIdx, spPiRaw R D H σ hv hφ v g' *
        TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom x) g' g =
      TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom x) g₀ g := by
  rw [Finset.sum_eq_single g₀ (fun g' _ hg' ↦ by rw [hv₀ g', ite_eq_right hg', zero_mul]) (by simp),
    hv₀ g₀, ite_eq_left rfl, (((spRho R D σ hv).toAlgebraHom x).cut g₀ g).1]

lemma spPiRaw_eq_single_1 {D : PredData R} {H : PredHData R D}
    {σ : (p1LocU R true).Hom (TwistEnd.dga (p1PredData R D))} {hv : spDiagHyp R D σ}
    {hφ : PredBasicAgree R D H (spPhi σ)} (g' : SPIdx) :
    spPiRaw R D H σ hv hφ 1 g' = if g' = mkSP .p1 .p0 then (spData R D σ hv).f (mkSP .p1 .p0) else 0 := rfl

lemma spPiRaw_eq_single_4 {D : PredData R} {H : PredHData R D}
    {σ : (p1LocU R true).Hom (TwistEnd.dga (p1PredData R D))} {hv : spDiagHyp R D σ}
    {hφ : PredBasicAgree R D H (spPhi σ)} (g' : SPIdx) :
    spPiRaw R D H σ hv hφ 4 g' = if g' = mkSP .e .e then (spData R D σ hv).f (mkSP .e .e) else 0 := rfl

lemma spPiRaw_eq_single_5 {D : PredData R} {H : PredHData R D}
    {σ : (p1LocU R true).Hom (TwistEnd.dga (p1PredData R D))} {hv : spDiagHyp R D σ}
    {hφ : PredBasicAgree R D H (spPhi σ)} (g' : SPIdx) :
    spPiRaw R D H σ hv hφ 5 g' = if g' = mkSP .h .h then (spData R D σ hv).f (mkSP .h .h) else 0 := rfl

lemma spPiRaw_eq_single_6 {D : PredData R} {H : PredHData R D}
    {σ : (p1LocU R true).Hom (TwistEnd.dga (p1PredData R D))} {hv : spDiagHyp R D σ}
    {hφ : PredBasicAgree R D H (spPhi σ)} (g' : SPIdx) :
    spPiRaw R D H σ hv hφ 6 g' = if g' = mkSP .q0 .q1 then (spData R D σ hv).f (mkSP .q0 .q1) else 0 := rfl

/-- Target-vertex-0 `spPiRaw` sum expansion (only 3 nonzero terms). -/
lemma spPiSum_0 {D : PredData R} {H : PredHData R D}
    {σ : (p1LocU R true).Hom (TwistEnd.dga (p1PredData R D))} {hv : spDiagHyp R D σ}
    {hφ : PredBasicAgree R D H (spPhi σ)} (x : (p1Alg R true).A) (g : SPIdx) :
    ∑ g' : SPIdx, spPiRaw R D H σ hv hφ 0 g' *
        TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom x) g' g =
      -TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom x) (mkSP .p0r .p1r) g +
      p1V R (xP R) * TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom x) (mkSP .p0x .p0) g +
      p1V R (yP R) * TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom x) (mkSP .p0y .p0) g := by
  let S : Finset SPIdx := {mkSP .p0r .p1r, mkSP .p0x .p0, mkSP .p0y .p0}
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun g' _ hg' ↦ by
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hg'
    change (if g' = mkSP .p0r .p1r then -eV R 0 else if g' = mkSP .p0x .p0 then p1V R (xP R)
      else if g' = mkSP .p0y .p0 then p1V R (yP R) else 0) * _ = 0
    simp only [hg'.1, hg'.2.1, hg'.2.2, ↓reduceIte, zero_mul])]
  simp only [S, Finset.sum_insert (by decide : mkSP .p0r .p1r ∉ ({mkSP .p0x .p0, mkSP .p0y .p0} : Finset SPIdx)),
    Finset.sum_insert (by decide : mkSP .p0x .p0 ∉ ({mkSP .p0y .p0} : Finset SPIdx)),
    Finset.sum_singleton]
  have h1 : spPiRaw R D H σ hv hφ 0 (mkSP .p0r .p1r) *
      TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom x) (mkSP .p0r .p1r) g =
      -TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom x) (mkSP .p0r .p1r) g := by
    change (-eV R 0) * _ = _; rw [neg_mul]
    exact congrArg Neg.neg (((spRho R D σ hv).toAlgebraHom x).cut (mkSP .p0r .p1r) g).1
  rw [h1]; change _ + (p1V R (xP R) * _ + p1V R (yP R) * _) = _; rw [add_assoc]

/-- The 4 singleton source vertices `1, 4, 5, 6`. -/
lemma spIdx_eq_of_vert_1 {g : SPIdx} (hg : g.vert = 1) : g = mkSP .p1 .p0 := by
  rcases g with ⟨⟨a, b⟩, hab⟩; cases a <;> try (simp [SPIdx.vert, SuccIdx.vert] at hg; done)
  cases b <;> simp [SuccIdx.base, PredIdx.vert] at hab; rfl

lemma spIdx_eq_of_vert_4 {g : SPIdx} (hg : g.vert = 4) : g = mkSP .e .e := by
  rcases g with ⟨⟨a, b⟩, hab⟩; cases a <;> try (simp [SPIdx.vert, SuccIdx.vert] at hg; done)
  cases b <;> simp [SuccIdx.base, PredIdx.vert] at hab; rfl

lemma spIdx_eq_of_vert_5 {g : SPIdx} (hg : g.vert = 5) : g = mkSP .h .h := by
  rcases g with ⟨⟨a, b⟩, hab⟩; cases a <;> try (simp [SPIdx.vert, SuccIdx.vert] at hg; done)
  cases b <;> simp [SuccIdx.base, PredIdx.vert] at hab; rfl

lemma spIdx_eq_of_vert_6 {g : SPIdx} (hg : g.vert = 6) : g = mkSP .q0 .q1 := by
  rcases g with ⟨⟨a, b⟩, hab⟩; cases a <;> try (simp [SPIdx.vert, SuccIdx.vert] at hg; done)
  cases b <;> simp [SuccIdx.base, PredIdx.vert] at hab; rfl

/-- Case split on `g.vert = 7` (5 elements). -/
lemma spIdx_cases_vert_7 {g : SPIdx} (hg : g.vert = 7) :
    g = mkSP .q1r .q0x ∨ g = mkSP .q1r .q0y ∨ g = mkSP .q1r .q0r ∨
    g = mkSP .q1x .q1 ∨ g = mkSP .q1y .q1 := by
  rcases g with ⟨⟨a, b⟩, hab⟩; cases a <;> try (simp [SPIdx.vert, SuccIdx.vert] at hg; done)
  all_goals cases b <;> try (simp [SuccIdx.base, PredIdx.vert] at hab; done)
  all_goals simp [mkSP]

/-- Case split on `g.vert = 3` (11 elements via `sp3OfNat`). -/
lemma spIdx_cases_vert_3 {g : SPIdx} (hg : g.vert = 3) :
    (∃ k : Fin 3, g = mkSP (.r1a k) .e) ∨ (∃ k : Fin 3, g = mkSP (.r1b k) .e) ∨
    (∃ k : Fin 4, g = mkSP (.r1c k) .e) ∨ g = mkSP .r1q .q1 := by
  rcases g with ⟨⟨a, b⟩, hab⟩; cases a <;> try (simp [SPIdx.vert, SuccIdx.vert] at hg; done)
  all_goals cases b <;> try (simp [SuccIdx.base, PredIdx.vert] at hab; done)
  all_goals simp [mkSP]

/-- Case split on `g.vert = 2` (10 elements via `sp2ToSub`). -/
lemma spIdx_cases_vert_2 {g : SPIdx} (hg : g.vert = 2) :
    (∃ k : Fin 2, g = mkSP (.r0a k) .e) ∨ (∃ k : Fin 2, g = mkSP (.r0b k) .e) ∨
    (∃ k : Fin 3, g = mkSP (.r0c k) .e) ∨
    g = mkSP .r0q .q0x ∨ g = mkSP .r0q .q0y ∨ g = mkSP .r0q .q0r := by
  rcases g with ⟨⟨a, b⟩, hab⟩; cases a <;> try (simp [SPIdx.vert, SuccIdx.vert] at hg; done)
  all_goals cases b <;> try (simp [SuccIdx.base, PredIdx.vert] at hab; done)
  all_goals simp [mkSP]

/-- Convenience `d` of `p1ArrowElem` for a non-pin label. -/
lemma d_p1ArrowElem (l : P1Label) (hl : l.isPin = false) :
    (p1Alg R true).d (p1ArrowElem R l) = p1LabelBoundary R l :=
  dP1_pA R l hl

/-- `p1V` respects `p1ArrowElem` differential. -/
lemma vd_p1V_pA (l : P1Label) (hl : l.isPin = false) :
    (vAlg R).d (p1V R (pA (withPin := true) R l hl)) = p1V R (p1LabelBoundary R l) := by
  rw [p1V_d, dP1_pA R l hl]

/-- Target chain equation for a single label `l` in `SPProjBimMap`. -/
def SPRowEq {D : PredData R} {H : PredHData R D}
    {σ : (p1LocU R true).Hom (TwistEnd.dga (p1PredData R D))} (hv : spDiagHyp R D σ)
    (hφ : PredBasicAgree R D H (spPhi σ))
    (α : P1Label → SPIdx → (vAlg R).A) (l : P1Label) : Prop :=
  ∀ g : SPIdx, g.vert = l.src →
    (vAlg R).d (α l g) - ((l.deg - 1).negOnePow : ℤ) •
        ∑ g' : SPIdx, α l g' * (spData R D σ hv).δ g' g =
      (∑ g' : SPIdx, spPiRaw R D H σ hv hφ l.tgt g' *
        TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom (p1ArrowElem R l)) g' g) -
      p1V R (p1ArrowElem R l) * spPiRaw R D H σ hv hφ l.src g -
      spProjFox R D σ hv α ((p1Alg R true).d (p1ArrowElem R l)) g

/-- Shortcut when `α l = 0`. -/
lemma spRowEq_of_zero {D : PredData R} {H : PredHData R D}
    {σ : (p1LocU R true).Hom (TwistEnd.dga (p1PredData R D))} {hv : spDiagHyp R D σ}
    {hφ : PredBasicAgree R D H (spPhi σ)} {α : P1Label → SPIdx → (vAlg R).A} {l : P1Label}
    (hα : ∀ g, α l g = 0)
    (h : ∀ g : SPIdx, g.vert = l.src →
      (∑ g' : SPIdx, spPiRaw R D H σ hv hφ l.tgt g' *
        TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom (p1ArrowElem R l)) g' g) -
      p1V R (p1ArrowElem R l) * spPiRaw R D H σ hv hφ l.src g -
      spProjFox R D σ hv α ((p1Alg R true).d (p1ArrowElem R l)) g = 0) :
    SPRowEq hv hφ α l := fun g hg ↦ by
  simp only [hα, vd_zero, zero_mul, Finset.sum_const_zero, smul_zero, sub_self]
  exact (h g hg).symm

/-- Shortcut when `α l = 0` and `d (p1ArrowElem l) = 0`. -/
lemma spRowEq_of_zero_closed {D : PredData R} {H : PredHData R D}
    {σ : (p1LocU R true).Hom (TwistEnd.dga (p1PredData R D))} {hv : spDiagHyp R D σ}
    {hφ : PredBasicAgree R D H (spPhi σ)} {α : P1Label → SPIdx → (vAlg R).A} {l : P1Label}
    (hα : ∀ g, α l g = 0) (hd : (p1Alg R true).d (p1ArrowElem R l) = 0)
    (h : ∀ g : SPIdx, g.vert = l.src →
      (∑ g' : SPIdx, spPiRaw R D H σ hv hφ l.tgt g' *
        TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom (p1ArrowElem R l)) g' g) =
      p1V R (p1ArrowElem R l) * spPiRaw R D H σ hv hφ l.src g) :
    SPRowEq hv hφ α l :=
  spRowEq_of_zero hα fun g hg ↦ by
    rw [hd, spProjFox_zero, sub_zero, h g hg, sub_self]

/-- Helper for `spProjFox α (a * b)` when `a` has degree `0` and `spProjFox α a = 0`. -/
lemma spProjFox_mul_deg0_left {D : PredData R}
    {σ : (p1LocU R true).Hom (TwistEnd.dga (p1PredData R D))} {hv : spDiagHyp R D σ}
    {α : P1Label → SPIdx → (vAlg R).A} {q : ℤ} {a b : (p1Alg R true).A}
    (ha : a ∈ (p1Alg R true).grading 0) (hb : b ∈ (p1Alg R true).grading q)
    (hfa : ∀ g', spProjFox R D σ hv α a g' = 0) (g : SPIdx) :
    spProjFox R D σ hv α (a * b) g = p1V R a * spProjFox R D σ hv α b g := by
  rw [spProjFox_mul R D σ hv α ha hb]
  simp only [hfa, zero_mul, Finset.sum_const_zero, zero_add, Int.negOnePow_zero, Units.val_one, one_zsmul]

/-- Helper for `spProjFox α (a * b)` when `spProjFox α b = 0`. -/
lemma spProjFox_mul_zero_right {D : PredData R}
    {σ : (p1LocU R true).Hom (TwistEnd.dga (p1PredData R D))} {hv : spDiagHyp R D σ}
    {α : P1Label → SPIdx → (vAlg R).A} {p q : ℤ} {a b : (p1Alg R true).A} {g : SPIdx}
    (ha : a ∈ (p1Alg R true).grading p) (hb : b ∈ (p1Alg R true).grading q)
    (hfb : spProjFox R D σ hv α b g = 0) :
    spProjFox R D σ hv α (a * b) g =
      ∑ g' : SPIdx, spProjFox R D σ hv α a g' *
        TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom b) g' g := by
  rw [spProjFox_mul R D σ hv α ha hb, hfb, mul_zero, smul_zero, add_zero]

/-- Single-label evaluation of `spProjFox` without needing hypotheses on other labels. -/
lemma spProjFox_ofLabel_single {D : PredData R}
    {σ : (p1LocU R true).Hom (TwistEnd.dga (p1PredData R D))} {hv : spDiagHyp R D σ}
    (α : P1Label → SPIdx → (vAlg R).A) (l : P1Label)
    (hα_v : ∀ g, g.vert ≠ l.src → α l g = 0)
    (hα_L : ∀ g, eV R l.tgt * α l g = α l g)
    (hα_R : ∀ g, α l g * (spData R D σ hv).f g = α l g) (g : SPIdx) :
    spProjFox R D σ hv α (p1ArrowElem R l) g = α l g := by
  unfold spProjFox
  rw [Finset.sum_eq_single (p1LabelEquivArrow l) (fun β _ hβ ↦ ?_) (by simp)]
  · rw [Equiv.symm_apply_apply]
    letI : Quiver.{0} (Fin 8) := p1DiagQuiver true
    letI : ∀ i j : Fin 8, DecidableEq (i ⟶ j) := fun i j ↦ inferInstanceAs (DecidableEq (P1DiagHom true i j))
    rw [show p1ArrowElem R l = ofArrow (⟨l, Or.inl rfl, rfl, rfl⟩ : l.src ⟶ l.tgt) from rfl,
      foxDeriv_ofArrow]
    change spProjAct R D σ hv (α l) (l.deg - 1) g
      (if p1LabelEquivArrow l = p1LabelEquivArrow l then
        Env.pt (p1PinFD R).toDGA (eP1 (withPin := true) R l.tgt) (eP1 (withPin := true) R l.src) else 0) = α l g
    rw [if_pos rfl, spProjAct_pt_zero R D σ hv _ _ _ (eP1_mem R l.tgt)]
    rw [Finset.sum_eq_single g (fun g' _ hg' ↦ by
          rw [spRho_idem R D σ hv l.src g' g, ite_eq_right (fun h ↦ hg' h.1), mul_zero]) (by simp),
      spRho_idem R D σ hv l.src g g]
    by_cases hg : g.vert = l.src
    · rw [ite_eq_left ⟨rfl, hg⟩, hα_R, hα_L]
    · rw [ite_eq_right (fun h ↦ hg h.2), mul_zero, mul_zero, hα_v g hg]
  · letI : Quiver.{0} (Fin 8) := p1DiagQuiver true
    letI : ∀ i j : Fin 8, DecidableEq (i ⟶ j) := fun i j ↦ inferInstanceAs (DecidableEq (P1DiagHom true i j))
    rw [show p1ArrowElem R l = ofArrow (⟨l, Or.inl rfl, rfl, rfl⟩ : l.src ⟶ l.tgt) from rfl,
      foxDeriv_ofArrow]
    change spProjAct R D σ hv _ _ g (if β = p1LabelEquivArrow l then _ else 0) = 0
    rw [if_neg hβ, map_zero]

/-- Helper for `spData.δ` at `(.q1r, .q0y)` / `(.q1r, .q0x)` inside vertex 7. -/
lemma sp7_delta_pub {D : PredData R} {H : PredHData R D}
    {σ : (p1LocU R true).Hom (TwistEnd.dga (p1PredData R D))} {hv : spDiagHyp R D σ}
    (hφ : PredBasicAgree R D H (spPhi σ)) (g h : SPIdx) (hg : g.vert = 7) (hh : h.vert = 7) :
    (spData R D σ hv).δ g h =
      if g = mkSP .q1r .q0x ∧ h = mkSP .q1r .q0r then -p1V R (yQ R)
      else if g = mkSP .q1r .q0y ∧ h = mkSP .q1r .q0r then p1V R (xQ R)
      else if g = mkSP .q1r .q0y ∧ h = mkSP .q1x .q1 then eV R 6
      else if g = mkSP .q1r .q0x ∧ h = mkSP .q1y .q1 then -eV R 6
      else 0 := by
  exact sp7_delta R D H σ hv hφ g h hg hh

/-- Helper: `(spData R D σ hv).δ` at vertex 3 (`r1a/b/c → r1q`). -/
lemma sp3_delta_r1q_pub {D : PredData R} {H : PredHData R D}
    {σ : (p1LocU R true).Hom (TwistEnd.dga (p1PredData R D))} {hv : spDiagHyp R D σ}
    (hφ : PredBasicAgree R D H (spPhi σ)) (g' : SPIdx) (hg' : g'.vert = 3) :
    (spData R D σ hv).δ g' (mkSP .r1q .q1) =
      match g'.1.1 with
      | .r1a k => p1V R (at_ R * aq0 R k)
      | .r1b k => p1V R (at_ R * aq1 R k)
      | .r1c k => -p1V R (at_ R * aV R k)
      | _ => 0 := by
  have h := sp3_delta_r1q R D H σ hv hφ ⟨g', hg'⟩
  rcases g' with ⟨⟨a, b⟩, hab⟩
  cases a with
  | r1c k => exact h.trans (p1V_neg R _)
  | _ => exact h

/-- `spData.δ g' g = 0` when `g.vert = 3` and `g ≠ mkSP .r1q .q1`. -/
lemma sp3_delta_nonq_pub {D : PredData R}
    {σ : (p1LocU R true).Hom (TwistEnd.dga (p1PredData R D))} {hv : spDiagHyp R D σ}
    {g' g : SPIdx} (hg' : g'.vert = 3) (hg : g.vert = 3) (hne : g ≠ mkSP .r1q .q1) :
    (spData R D σ hv).δ g' g = 0 := by
  exact sp3_delta_nonq R D σ hv ⟨g', hg'⟩ ⟨g, hg⟩ hne

/-- `pVal (predQ0Mat k * predYQ) .h .q1 = p1V (aq0 k)` and similar for `q1, V, Z`. -/
lemma pVal_mkQ_mul_yQ {D : PredData R} {f : PredQIdx → (vAlg R).A}
    (hf : VSpec R 5 6 0 (f .q0x) ∧ VSpec R 5 6 0 (f .q0y) ∧ VSpec R 5 7 (-1) (f .q0r)) :
    pVal R (D := D) (mkQMat R D f * predYQ R D) .h .q1 = f .q0y := by
  simp only [mkQMat, predYQ, add_mul, pSingle_mul_eq R .h .q0y .q1 hf.2.1,
    pSingle_mul_ne R (by decide : PredIdx.q0x ≠ .q0y),
    pSingle_mul_ne R (by decide : PredIdx.q0r ≠ .q0y), zero_add, add_zero, val_pSingle]
  simp [hf.2.1.left, hf.2.1.right]

lemma pVal_mkQ_mul_xQ {D : PredData R} {f : PredQIdx → (vAlg R).A}
    (hf : VSpec R 5 6 0 (f .q0x) ∧ VSpec R 5 6 0 (f .q0y) ∧ VSpec R 5 7 (-1) (f .q0r)) :
    pVal R (D := D) (mkQMat R D f * predXQ R D) .h .q1 = f .q0x := by
  simp only [mkQMat, predXQ, add_mul, pSingle_mul_eq R .h .q0x .q1 hf.1,
    pSingle_mul_ne R (by decide : PredIdx.q0y ≠ .q0x),
    pSingle_mul_ne R (by decide : PredIdx.q0r ≠ .q0x), add_zero, val_pSingle]
  simp [hf.1.left, hf.1.right]

/-- Column `(.e, .e)` of `spRho` at a label whose successor image is a unit entry `a₀ ← .e`. -/
lemma spRho_col_e {D : PredData R} {σ : (p1LocU R true).Hom (TwistEnd.dga (p1PredData R D))}
    (hv : spDiagHyp R D σ) (l : P1Label) (hl : l.isPin = false) (a₀ : SuccIdx)
    (h₀ : PredIdx.e.vert = a₀.base)
    (hM : p1SuccLabelImg R true (p1SuccNu R true) l = sToUMat R true (sSingle R a₀ .e (eP1 R 4)))
    (hb : a₀.base = 4) (g' : SPIdx) :
    TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom (p1ArrowElem R l)) g' (mkSP .e .e) =
      if g' = mkSP a₀ .e h₀ then eV R 4 else 0 := by
  have hs : HasSpec R (P1V.of true a₀.base) (P1V.of true SuccIdx.e.base) 0 (eP1 (withPin := true) R 4) := by
    rw [hb]; exact hs_eP1 R 4
  rw [spRho_single l hl hs hM, spPhi_eP1 hv 4, val_pIdem]
  rcases g' with ⟨⟨a, b⟩, hab⟩
  by_cases ha : a = a₀
  · subst ha
    cases b <;> first
      | (simp [mkSP, PredIdx.vert, PredIdx.base]; done)
      | (exfalso; rw [hb] at hab; simp [PredIdx.vert] at hab; done)
  · simp [mkSP, ha]

/-! ### Two-sided idempotent cuts of the matrix entries used below -/

lemma spCut {a b : P1V true} {d : ℤ} {x : pathAlgebra R (P1V true)} (u v : Fin 8)
    (hx : HasSpec R a b d x) (ha : a = P1V.of true u) (hb : b = P1V.of true v) :
    eP1 R u * x * eP1 R v = x := by
  rw [eP1_mul_left R hx u ha, mul_eP1_right R hx v hb]

lemma spVCut {u v : Fin 8} {d : ℤ} {x : (vAlg R).A} (hx : VSpec R u v d x) :
    eV R u * x * eV R v = x := by rw [hx.left, hx.right]

lemma cut_e4 : eP1 R 4 * (eP1 (withPin := true) R 4) * eP1 R 4 = eP1 (withPin := true) R 4 :=
  spCut 4 4 (hs_eP1 R 4) rfl rfl
lemma cut_e4_neg : eP1 R 4 * (-(eP1 (withPin := true) R 4)) * eP1 R 4 = -(eP1 (withPin := true) R 4) :=
  spCut 4 4 (HasSpec.neg (hs_eP1 R 4)) rfl rfl
lemma cut_e6 : eP1 R 6 * (eP1 (withPin := true) R 6) * eP1 R 6 = eP1 (withPin := true) R 6 :=
  spCut 6 6 (hs_eP1 R 6) rfl rfl
lemma cut_e6_neg : eP1 R 6 * (-(eP1 (withPin := true) R 6)) * eP1 R 6 = -(eP1 (withPin := true) R 6) :=
  spCut 6 6 (HasSpec.neg (hs_eP1 R 6)) rfl rfl
lemma cut_e7 : eP1 R 7 * (eP1 (withPin := true) R 7) * eP1 R 7 = eP1 (withPin := true) R 7 :=
  spCut 7 7 (hs_eP1 R 7) rfl rfl
lemma cut_e7_neg : eP1 R 7 * (-(eP1 (withPin := true) R 7)) * eP1 R 7 = -(eP1 (withPin := true) R 7) :=
  spCut 7 7 (HasSpec.neg (hs_eP1 R 7)) rfl rfl
lemma cut_xQ : eP1 R 6 * (xQ (withPin := true) R) * eP1 R 7 = xQ (withPin := true) R :=
  spCut 6 7 (c0_xQ R).spec rfl rfl
lemma cut_xQ_neg : eP1 R 6 * (-(xQ (withPin := true) R)) * eP1 R 7 = -(xQ (withPin := true) R) :=
  spCut 6 7 (HasSpec.neg (c0_xQ R).spec) rfl rfl
lemma cut_yQ : eP1 R 6 * (yQ (withPin := true) R) * eP1 R 7 = yQ (withPin := true) R :=
  spCut 6 7 (c0_yQ R).spec rfl rfl
lemma cut_yQ_neg : eP1 R 6 * (-(yQ (withPin := true) R)) * eP1 R 7 = -(yQ (withPin := true) R) :=
  spCut 6 7 (HasSpec.neg (c0_yQ R).spec) rfl rfl
lemma cut_t : eP1 R 4 * (at_ (withPin := true) R) * eP1 R 5 = at_ (withPin := true) R :=
  spCut 4 5 (c0_t R).spec rfl rfl
lemma cut_t_neg : eP1 R 4 * (-(at_ (withPin := true) R)) * eP1 R 5 = -(at_ (withPin := true) R) :=
  spCut 4 5 (HasSpec.neg (c0_t R).spec) rfl rfl
lemma cut_g : eP1 R 4 * (ag (withPin := true) R) * eP1 R 5 = ag (withPin := true) R :=
  spCut 4 5 (c0_g R).spec rfl rfl
lemma cut_g_neg : eP1 R 4 * (-(ag (withPin := true) R)) * eP1 R 5 = -(ag (withPin := true) R) :=
  spCut 4 5 (HasSpec.neg (c0_g R).spec) rfl rfl
lemma cut_eta : eP1 R 4 * (aEta R) * eP1 R 5 = aEta R :=
  spCut 4 5 (hs_aEta R) rfl rfl
lemma cut_eta_neg : eP1 R 4 * (-(aEta R)) * eP1 R 5 = -(aEta R) :=
  spCut 4 5 (HasSpec.neg (hs_aEta R)) rfl rfl
lemma cut_tq0R (k : Fin 2) : eP1 R 4 * (at_ (withPin := true) R * aq0R R k) * eP1 R 7 = at_ (withPin := true) R * aq0R R k :=
  spCut 4 7 ((c0_t R).spec.mul (HasSpec.ofLabel R (.qR 0 k) rfl)) rfl rfl
lemma cut_tq0R_neg (k : Fin 2) : eP1 R 4 * (-(at_ (withPin := true) R * aq0R R k)) * eP1 R 7 = -(at_ (withPin := true) R * aq0R R k) :=
  spCut 4 7 (HasSpec.neg ((c0_t R).spec.mul (HasSpec.ofLabel R (.qR 0 k) rfl))) rfl rfl
lemma cut_tq1R (k : Fin 2) : eP1 R 4 * (at_ (withPin := true) R * aq1R R k) * eP1 R 7 = at_ (withPin := true) R * aq1R R k :=
  spCut 4 7 ((c0_t R).spec.mul (HasSpec.ofLabel R (.qR 1 k) rfl)) rfl rfl
lemma cut_tq1R_neg (k : Fin 2) : eP1 R 4 * (-(at_ (withPin := true) R * aq1R R k)) * eP1 R 7 = -(at_ (withPin := true) R * aq1R R k) :=
  spCut 4 7 (HasSpec.neg ((c0_t R).spec.mul (HasSpec.ofLabel R (.qR 1 k) rfl))) rfl rfl
lemma cut_tvR (k : Fin 3) : eP1 R 4 * (at_ (withPin := true) R * aVR R k) * eP1 R 7 = at_ (withPin := true) R * aVR R k :=
  spCut 4 7 ((c0_t R).spec.mul (HasSpec.ofLabel R (.vzR 0 k) rfl)) rfl rfl
lemma cut_tvR_neg (k : Fin 3) : eP1 R 4 * (-(at_ (withPin := true) R * aVR R k)) * eP1 R 7 = -(at_ (withPin := true) R * aVR R k) :=
  spCut 4 7 (HasSpec.neg ((c0_t R).spec.mul (HasSpec.ofLabel R (.vzR 0 k) rfl))) rfl rfl
lemma cut_xpa0 : eP1 R 0 * (xP (withPin := true) R * pa0 R) * eP1 R 4 = xP (withPin := true) R * pa0 R :=
  spCut 0 4 ((c0_xP R).mul (c0_pa0 R)).spec rfl rfl
lemma cut_xpa0_neg : eP1 R 0 * (-(xP (withPin := true) R * pa0 R)) * eP1 R 4 = -(xP (withPin := true) R * pa0 R) :=
  spCut 0 4 (HasSpec.neg ((c0_xP R).mul (c0_pa0 R)).spec) rfl rfl
lemma cut_xpa1 : eP1 R 0 * (xP (withPin := true) R * pa1 R) * eP1 R 4 = xP (withPin := true) R * pa1 R :=
  spCut 0 4 ((c0_xP R).mul (c0_pa1 R)).spec rfl rfl
lemma cut_xpa1_neg : eP1 R 0 * (-(xP (withPin := true) R * pa1 R)) * eP1 R 4 = -(xP (withPin := true) R * pa1 R) :=
  spCut 0 4 (HasSpec.neg ((c0_xP R).mul (c0_pa1 R)).spec) rfl rfl
lemma cut_ypb0 : eP1 R 0 * (yP (withPin := true) R * pb0 R) * eP1 R 4 = yP (withPin := true) R * pb0 R :=
  spCut 0 4 ((c0_yP R).mul (c0_pb0 R)).spec rfl rfl
lemma cut_ypb0_neg : eP1 R 0 * (-(yP (withPin := true) R * pb0 R)) * eP1 R 4 = -(yP (withPin := true) R * pb0 R) :=
  spCut 0 4 (HasSpec.neg ((c0_yP R).mul (c0_pb0 R)).spec) rfl rfl
lemma cut_ypb1 : eP1 R 0 * (yP (withPin := true) R * pb1 R) * eP1 R 4 = yP (withPin := true) R * pb1 R :=
  spCut 0 4 ((c0_yP R).mul (c0_pb1 R)).spec rfl rfl
lemma cut_ypb1_neg : eP1 R 0 * (-(yP (withPin := true) R * pb1 R)) * eP1 R 4 = -(yP (withPin := true) R * pb1 R) :=
  spCut 0 4 (HasSpec.neg ((c0_yP R).mul (c0_pb1 R)).spec) rfl rfl
lemma cut_pa0 : eP1 R 1 * (pa0 (withPin := true) R) * eP1 R 4 = pa0 (withPin := true) R :=
  spCut 1 4 (c0_pa0 R).spec rfl rfl
lemma cut_pa0_neg : eP1 R 1 * (-(pa0 (withPin := true) R)) * eP1 R 4 = -(pa0 (withPin := true) R) :=
  spCut 1 4 (HasSpec.neg (c0_pa0 R).spec) rfl rfl
lemma cut_pa1 : eP1 R 1 * (pa1 (withPin := true) R) * eP1 R 4 = pa1 (withPin := true) R :=
  spCut 1 4 (c0_pa1 R).spec rfl rfl
lemma cut_pa1_neg : eP1 R 1 * (-(pa1 (withPin := true) R)) * eP1 R 4 = -(pa1 (withPin := true) R) :=
  spCut 1 4 (HasSpec.neg (c0_pa1 R).spec) rfl rfl
lemma cut_pb0 : eP1 R 1 * (pb0 (withPin := true) R) * eP1 R 4 = pb0 (withPin := true) R :=
  spCut 1 4 (c0_pb0 R).spec rfl rfl
lemma cut_pb0_neg : eP1 R 1 * (-(pb0 (withPin := true) R)) * eP1 R 4 = -(pb0 (withPin := true) R) :=
  spCut 1 4 (HasSpec.neg (c0_pb0 R).spec) rfl rfl
lemma cut_pb1 : eP1 R 1 * (pb1 (withPin := true) R) * eP1 R 4 = pb1 (withPin := true) R :=
  spCut 1 4 (c0_pb1 R).spec rfl rfl
lemma cut_pb1_neg : eP1 R 1 * (-(pb1 (withPin := true) R)) * eP1 R 4 = -(pb1 (withPin := true) R) :=
  spCut 1 4 (HasSpec.neg (c0_pb1 R).spec) rfl rfl
lemma cut_spa0 : eP1 R 0 * (spa0 (withPin := true) R) * eP1 R 4 = spa0 (withPin := true) R :=
  spCut 0 4 (hs_spa0 R) rfl rfl
lemma cut_spa0_neg : eP1 R 0 * (-(spa0 (withPin := true) R)) * eP1 R 4 = -(spa0 (withPin := true) R) :=
  spCut 0 4 (HasSpec.neg (hs_spa0 R)) rfl rfl
lemma cut_spa1 : eP1 R 0 * (spa1 (withPin := true) R) * eP1 R 4 = spa1 (withPin := true) R :=
  spCut 0 4 (hs_spa1 R) rfl rfl
lemma cut_spa1_neg : eP1 R 0 * (-(spa1 (withPin := true) R)) * eP1 R 4 = -(spa1 (withPin := true) R) :=
  spCut 0 4 (HasSpec.neg (hs_spa1 R)) rfl rfl
lemma cut_spa2 : eP1 R 0 * (spa2 (withPin := true) R) * eP1 R 4 = spa2 (withPin := true) R :=
  spCut 0 4 (hs_spa2 R) rfl rfl
lemma cut_spa2_neg : eP1 R 0 * (-(spa2 (withPin := true) R)) * eP1 R 4 = -(spa2 (withPin := true) R) :=
  spCut 0 4 (HasSpec.neg (hs_spa2 R)) rfl rfl
lemma cut_spb0 : eP1 R 0 * (spb0 (withPin := true) R) * eP1 R 4 = spb0 (withPin := true) R :=
  spCut 0 4 (hs_spb0 R) rfl rfl
lemma cut_spb0_neg : eP1 R 0 * (-(spb0 (withPin := true) R)) * eP1 R 4 = -(spb0 (withPin := true) R) :=
  spCut 0 4 (HasSpec.neg (hs_spb0 R)) rfl rfl
lemma cut_spb1 : eP1 R 0 * (spb1 (withPin := true) R) * eP1 R 4 = spb1 (withPin := true) R :=
  spCut 0 4 (hs_spb1 R) rfl rfl
lemma cut_spb1_neg : eP1 R 0 * (-(spb1 (withPin := true) R)) * eP1 R 4 = -(spb1 (withPin := true) R) :=
  spCut 0 4 (HasSpec.neg (hs_spb1 R)) rfl rfl
lemma cut_spb2 : eP1 R 0 * (spb2 (withPin := true) R) * eP1 R 4 = spb2 (withPin := true) R :=
  spCut 0 4 (hs_spb2 R) rfl rfl
lemma cut_spb2_neg : eP1 R 0 * (-(spb2 (withPin := true) R)) * eP1 R 4 = -(spb2 (withPin := true) R) :=
  spCut 0 4 (HasSpec.neg (hs_spb2 R)) rfl rfl
lemma cut_h0r : eP1 R 1 * (succH0_r1q_r (withPin := true) R) * eP1 R 7 = succH0_r1q_r (withPin := true) R :=
  spCut 1 7 (hs_succH0_r1q_r R) rfl rfl
lemma cut_h0r_neg : eP1 R 1 * (-(succH0_r1q_r (withPin := true) R)) * eP1 R 7 = -(succH0_r1q_r (withPin := true) R) :=
  spCut 1 7 (HasSpec.neg (hs_succH0_r1q_r R)) rfl rfl
lemma cut_h0y : eP1 R 0 * (succH0_r1q_y (withPin := true) R) * eP1 R 7 = succH0_r1q_y (withPin := true) R :=
  spCut 0 7 (hs_succH0_r1q_y R) rfl rfl
lemma cut_h0y_neg : eP1 R 0 * (-(succH0_r1q_y (withPin := true) R)) * eP1 R 7 = -(succH0_r1q_y (withPin := true) R) :=
  spCut 0 7 (HasSpec.neg (hs_succH0_r1q_y R)) rfl rfl
lemma cut_h1r : eP1 R 0 * (succH1_r0q (withPin := true) R) * eP1 R 6 = succH1_r0q (withPin := true) R :=
  spCut 0 6 (hs_succH1_r0q R) rfl rfl
lemma cut_h1r_neg : eP1 R 0 * (-(succH1_r0q (withPin := true) R)) * eP1 R 6 = -(succH1_r0q (withPin := true) R) :=
  spCut 0 6 (HasSpec.neg (hs_succH1_r0q R)) rfl rfl
lemma vcut_pa0 : eV R 1 * p1V R (pa0 R) * eV R 4 = p1V R (pa0 R) := spVCut (VSpec.ofC0 (c0_pa0 R))
lemma vcut_pa1 : eV R 1 * p1V R (pa1 R) * eV R 4 = p1V R (pa1 R) := spVCut (VSpec.ofC0 (c0_pa1 R))
lemma vcut_pb0 : eV R 1 * p1V R (pb0 R) * eV R 4 = p1V R (pb0 R) := spVCut (VSpec.ofC0 (c0_pb0 R))
lemma vcut_pb1 : eV R 1 * p1V R (pb1 R) * eV R 4 = p1V R (pb1 R) := spVCut (VSpec.ofC0 (c0_pb1 R))
lemma vcut_spa0 : eV R 0 * p1V R (spa0 R) * eV R 4 = p1V R (spa0 R) := spVCut (VSpec.ofHS (hs_spa0 R))
lemma vcut_spa0_neg : eV R 0 * (-p1V R (spa0 R)) * eV R 4 = -p1V R (spa0 R) := spVCut (VSpec.ofHS (hs_spa0 R)).neg
lemma vcut_spa1 : eV R 0 * p1V R (spa1 R) * eV R 4 = p1V R (spa1 R) := spVCut (VSpec.ofHS (hs_spa1 R))
lemma vcut_spa1_neg : eV R 0 * (-p1V R (spa1 R)) * eV R 4 = -p1V R (spa1 R) := spVCut (VSpec.ofHS (hs_spa1 R)).neg
lemma vcut_spb1 : eV R 0 * p1V R (spb1 R) * eV R 4 = p1V R (spb1 R) := spVCut (VSpec.ofHS (hs_spb1 R))
lemma vcut_spb1_neg : eV R 0 * (-p1V R (spb1 R)) * eV R 4 = -p1V R (spb1 R) := spVCut (VSpec.ofHS (hs_spb1 R)).neg
lemma vcut_spb2 : eV R 0 * p1V R (spb2 R) * eV R 4 = p1V R (spb2 R) := spVCut (VSpec.ofHS (hs_spb2 R))
lemma vcut_spb2_neg : eV R 0 * (-p1V R (spb2 R)) * eV R 4 = -p1V R (spb2 R) := spVCut (VSpec.ofHS (hs_spb2 R)).neg
lemma vcut_e6 : eV R 6 * eV R 6 * eV R 6 = eV R 6 := spVCut (eV_spec R 6)

end Helpers

/-! ## Section 2: Explicit `spAlphaBasic` for Group A and Group B -/

section AlphaDef

variable (R : Type) [CommRing R] (D : PredData R)

/-- Explicit row-homotopy values for all Group A and Group B `P1Label`s,
delegating Group C (`iota*, rel4*, rel5*, rel7*`) and Group D (`nu*`) to `αRest`. -/
def spAlphaBasic (αRest : P1Label → SPIdx → (vAlg R).A) : P1Label → SPIdx → (vAlg R).A
  -- `xQ, yQ` (`7 ⟶ 6`, deg `0`)
  | .kron 2 true, g => if g = mkSP .q1r .q0y then eV R 6 else 0
  | .kron 2 false, g => if g = mkSP .q1r .q0x then -eV R 6 else 0
  -- `xR` (`3 ⟶ 2`, deg `0`)
  | .kron 1 true, g =>
      if g = mkSP (.r1a 2) .e then -p1V R (aaR R 3)
      else if g = mkSP (.r1b 2) .e then -p1V R (abR R 3)
      else if g = mkSP (.r1c 3) .e then -p1V R (acR R 4)
      else 0
  -- `yR` (`3 ⟶ 2`, deg `0`)
  | .kron 1 false, g =>
      match g.1.1, g.1.2 with
      | .r1a 0, .e => -p1V R (aaR R 0)
      | .r1a 1, .e => p1V R (aaR R 1)
      | .r1a 2, .e => p1V R (aaR R 2)
      | .r1b 0, .e => -p1V R (abR R 0)
      | .r1b 1, .e => p1V R (abR R 1)
      | .r1b 2, .e => p1V R (abR R 2)
      | .r1c 0, .e => -p1V R (acR R 0)
      | .r1c 1, .e => p1V R (acR R 1)
      | .r1c 2, .e => p1V R (acR R 2)
      | .r1c 3, .e => p1V R (acR R 3)
      | _, _ => 0
  -- `MR true`, `NR false` (`4 ⟶ 0`, deg `-1`)
  | .mnR 0 true, g => if g = mkSP .e .e then -D.inf.m.h₀ else 0
  | .mnR 1 false, g => if g = mkSP .e .e then -D.zero.n.h₀ else 0
  -- `h1` (`2 ⟶ 1`, deg `0`)
  | .h1, g =>
      match g.1.1, g.1.2 with
      | .r0c k, .e => -p1V R (ar1 R k)
      | _, _ => 0
  -- `h0` (`3 ⟶ 0`, deg `-1`)
  | .h0, g =>
      match g.1.1, g.1.2 with
      | .r1a 2, .e => D.inf.p0.h₀
      | .r1b 0, .e => -D.zero.p1.h₀
      | .r1c 0, .e => p1V R (pA R (.rel1S 0) rfl)
      | .r1c 1, .e => -p1V R (pA R (.rel1S 1) rfl)
      | .r1c 2, .e => -p1V R (pA R (.rel1S 2) rfl)
      | .r1c 3, .e => -p1V R (pA R (.rel1S 3) rfl)
      | _, _ => 0
  -- All other Group A and Group B labels vanish identically
  | .kron 0 _, _ | .t, _ | .g, _ | .eta, _
  | .abv 0 _, _ | .abv 1 _, _ | .c _, _
  | .abvR 0 _, _ | .abvR 1 _, _ | .cR _, _
  | .mn _, _ | .mnR 0 false, _ | .mnR 1 true, _
  | .q _ _, _ | .qR _ _, _ | .vz _ _, _ | .vzR _ _, _
  | .rel2, _ | .rel2S, _ | .rel1 _, _ | .rel1S _, _ => 0
  -- Group C and Group D
  | l, g => αRest l g

end AlphaDef

/-! ## Section 3: Grading, vertex support, and idempotent cuts for `spAlphaBasic` -/

section AlphaSpecs

variable {R : Type} [CommRing R] {D : PredData R}
  {σ : (p1LocU R true).Hom (TwistEnd.dga (p1PredData R D))} {hv : spDiagHyp R D σ}

/-- Helper: `spAlphaBasic` preserves `VSpec l.tgt g.base (l.deg - 1 + g.deg)` on all Group A/B labels. -/
lemma spAlphaBasic_spec (αRest : P1Label → SPIdx → (vAlg R).A) (l : P1Label)
    (hl : isBasicSPLabel l = true) (g : SPIdx) :
    (g.vert ≠ l.src → spAlphaBasic R D αRest l g = 0) ∧
    VSpec R l.tgt g.1.2.base (l.deg - 1 + (spData R D σ hv).deg g)
      (spAlphaBasic R D αRest l g) := by
  have hmk_ite : ∀ (g₀ : SPIdx) (hg₀ : g₀.vert = l.src) (x : (vAlg R).A)
      (hx : VSpec R l.tgt g₀.1.2.base (l.deg - 1 + (spData R D σ hv).deg g₀) x),
      (g.vert ≠ l.src → (if g = g₀ then x else 0) = 0) ∧
      VSpec R l.tgt g.1.2.base (l.deg - 1 + (spData R D σ hv).deg g) (if g = g₀ then x else 0) := by
    intro g₀ hg₀ x hx; by_cases h : g = g₀
    · subst h; exact ⟨fun hne ↦ absurd hg₀ hne, by simpa using hx⟩
    · rw [ite_eq_right h]; exact ⟨fun _ ↦ rfl, VSpec.zero⟩
  have hdeg : ∀ (a : SuccIdx) (b : PredIdx) (hab : b.vert = a.base),
      (spData R D σ hv).deg (mkSP a b hab) = a.deg + b.deg := fun _ _ _ ↦ rfl
  cases l with
  | kron b isX =>
    fin_cases b
    · cases isX <;> exact ⟨fun _ ↦ rfl, VSpec.zero⟩
    · cases isX
      · rcases g with ⟨⟨a, b⟩, hab⟩
        cases a with
        | r1a k =>
          cases b <;> try (simp [SuccIdx.base, PredIdx.vert] at hab; done)
          fin_cases k
          · exact ⟨fun h ↦ absurd rfl h, (VSpec.ofHS (HasSpec.ofLabel R (.abvR 0 0) rfl)).neg.cast_deg (by rw [hdeg]; rfl)⟩
          · exact ⟨fun h ↦ absurd rfl h, (VSpec.ofHS (HasSpec.ofLabel R (.abvR 0 1) rfl)).cast_deg (by rw [hdeg]; rfl)⟩
          · exact ⟨fun h ↦ absurd rfl h, (VSpec.ofHS (HasSpec.ofLabel R (.abvR 0 2) rfl)).cast_deg (by rw [hdeg]; rfl)⟩
        | r1b k =>
          cases b <;> try (simp [SuccIdx.base, PredIdx.vert] at hab; done)
          fin_cases k
          · exact ⟨fun h ↦ absurd rfl h, (VSpec.ofHS (HasSpec.ofLabel R (.abvR 1 0) rfl)).neg.cast_deg (by rw [hdeg]; rfl)⟩
          · exact ⟨fun h ↦ absurd rfl h, (VSpec.ofHS (HasSpec.ofLabel R (.abvR 1 1) rfl)).cast_deg (by rw [hdeg]; rfl)⟩
          · exact ⟨fun h ↦ absurd rfl h, (VSpec.ofHS (HasSpec.ofLabel R (.abvR 1 2) rfl)).cast_deg (by rw [hdeg]; rfl)⟩
        | r1c k =>
          cases b <;> try (simp [SuccIdx.base, PredIdx.vert] at hab; done)
          fin_cases k
          · exact ⟨fun h ↦ absurd rfl h, (VSpec.ofHS (HasSpec.ofLabel R (.cR 0) rfl)).neg.cast_deg (by rw [hdeg]; rfl)⟩
          · exact ⟨fun h ↦ absurd rfl h, (VSpec.ofHS (HasSpec.ofLabel R (.cR 1) rfl)).cast_deg (by rw [hdeg]; rfl)⟩
          · exact ⟨fun h ↦ absurd rfl h, (VSpec.ofHS (HasSpec.ofLabel R (.cR 2) rfl)).cast_deg (by rw [hdeg]; rfl)⟩
          · exact ⟨fun h ↦ absurd rfl h, (VSpec.ofHS (HasSpec.ofLabel R (.cR 3) rfl)).cast_deg (by rw [hdeg]; rfl)⟩
        | _ => exact ⟨fun _ ↦ rfl, VSpec.zero⟩
      · by_cases h1 : g = mkSP (.r1a 2) .e
        · subst h1; exact ⟨fun h ↦ absurd rfl h, by
            simp only [spAlphaBasic, ↓reduceIte]
            exact (VSpec.ofHS (HasSpec.ofLabel R (.abvR 0 3) rfl)).neg.cast_deg (by rw [hdeg]; rfl)⟩
        · by_cases h2 : g = mkSP (.r1b 2) .e
          · subst h2; exact ⟨fun h ↦ absurd rfl h, by
              simp only [spAlphaBasic, h1, ↓reduceIte]
              exact (VSpec.ofHS (HasSpec.ofLabel R (.abvR 1 3) rfl)).neg.cast_deg (by rw [hdeg]; rfl)⟩
          · by_cases h3 : g = mkSP (.r1c 3) .e
            · subst h3; exact ⟨fun h ↦ absurd rfl h, by
                simp only [spAlphaBasic, h1, h2, ↓reduceIte]
                exact (VSpec.ofHS (HasSpec.ofLabel R (.cR 4) rfl)).neg.cast_deg (by rw [hdeg]; rfl)⟩
            · have h0 : spAlphaBasic R D αRest (.kron 1 true) g = 0 := by
                change (if g = _ then _ else if g = _ then _ else if g = _ then _ else 0) = _
                rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
              exact ⟨fun _ ↦ h0, by rw [show spAlphaBasic R D αRest (.kron ((fun i ↦ i) ⟨1, by decide⟩) true) g = 0 from h0]; exact VSpec.zero⟩
    · cases isX
      · exact hmk_ite (mkSP .q1r .q0x) rfl (-eV R 6) ((eV_spec R 6).neg.cast_deg (by rw [hdeg]; rfl))
      · exact hmk_ite (mkSP .q1r .q0y) rfl (eV R 6) ((eV_spec R 6).cast_deg (by rw [hdeg]; rfl))
  | mnR w isX =>
    fin_cases w <;> cases isX
    · exact ⟨fun _ ↦ rfl, VSpec.zero⟩
    · exact hmk_ite (mkSP .e .e) rfl (-D.inf.m.h₀) (D.inf.m.h₀_spec.neg.cast_deg (by rw [hdeg]; rfl))
    · exact hmk_ite (mkSP .e .e) rfl (-D.zero.n.h₀) (D.zero.n.h₀_spec.neg.cast_deg (by rw [hdeg]; rfl))
    · exact ⟨fun _ ↦ rfl, VSpec.zero⟩
  | h1 =>
    rcases g with ⟨⟨a, b⟩, hab⟩
    cases a with
    | r0c k =>
      cases b <;> try (simp [SuccIdx.base, PredIdx.vert] at hab; done)
      exact ⟨fun h ↦ absurd rfl h, (VSpec.ofHS (HasSpec.ofLabel R (.rel1 k) rfl)).neg.cast_deg (by rw [hdeg]; rfl)⟩
    | _ => exact ⟨fun _ ↦ rfl, VSpec.zero⟩
  | h0 =>
    rcases g with ⟨⟨a, b⟩, hab⟩
    cases a with
    | r1a k =>
      cases b <;> try (simp [SuccIdx.base, PredIdx.vert] at hab; done)
      fin_cases k
      · exact ⟨fun _ ↦ rfl, VSpec.zero⟩
      · exact ⟨fun _ ↦ rfl, VSpec.zero⟩
      · exact ⟨fun h ↦ absurd rfl h, D.inf.p0.h₀_spec.cast_deg (by rw [hdeg]; rfl)⟩
    | r1b k =>
      cases b <;> try (simp [SuccIdx.base, PredIdx.vert] at hab; done)
      fin_cases k
      · exact ⟨fun h ↦ absurd rfl h, D.zero.p1.h₀_spec.neg.cast_deg (by rw [hdeg]; rfl)⟩
      · exact ⟨fun _ ↦ rfl, VSpec.zero⟩
      · exact ⟨fun _ ↦ rfl, VSpec.zero⟩
    | r1c k =>
      cases b <;> try (simp [SuccIdx.base, PredIdx.vert] at hab; done)
      fin_cases k
      · exact ⟨fun h ↦ absurd rfl h, (VSpec.ofHS (HasSpec.ofLabel R (.rel1S 0) rfl)).cast_deg (by rw [hdeg]; rfl)⟩
      · exact ⟨fun h ↦ absurd rfl h, (VSpec.ofHS (HasSpec.ofLabel R (.rel1S 1) rfl)).neg.cast_deg (by rw [hdeg]; rfl)⟩
      · exact ⟨fun h ↦ absurd rfl h, (VSpec.ofHS (HasSpec.ofLabel R (.rel1S 2) rfl)).neg.cast_deg (by rw [hdeg]; rfl)⟩
      · exact ⟨fun h ↦ absurd rfl h, (VSpec.ofHS (HasSpec.ofLabel R (.rel1S 3) rfl)).neg.cast_deg (by rw [hdeg]; rfl)⟩
    | _ => exact ⟨fun _ ↦ rfl, VSpec.zero⟩
  | abv w _ | abvR w _ =>
    fin_cases w
    · exact ⟨fun _ ↦ rfl, VSpec.zero⟩
    · exact ⟨fun _ ↦ rfl, VSpec.zero⟩
    · simp [isBasicSPLabel] at hl
  | t | g | eta | c _ | cR _ | mn _ | q _ _ | qR _ _ | vz _ _ | vzR _ _
  | rel1 _ | rel1S _ | rel2 | rel2S => exact ⟨fun _ ↦ rfl, VSpec.zero⟩
  | _ => simp [isBasicSPLabel] at hl

/-- Full `mem, vert, left, right` wrapper for `spAlphaBasic R D αRest` given the same on `αRest`. -/
lemma spAlphaBasic_wf {αRest : P1Label → SPIdx → (vAlg R).A}
    (hmR : ∀ l, isBasicSPLabel l = false → ∀ g, αRest l g ∈ (vAlg R).grading (l.deg - 1 + (spData R D σ hv).deg g))
    (hvR : ∀ l, isBasicSPLabel l = false → ∀ g, g.vert ≠ l.src → αRest l g = 0)
    (hlR : ∀ l, isBasicSPLabel l = false → ∀ g, eV R l.tgt * αRest l g = αRest l g)
    (hrR : ∀ l, isBasicSPLabel l = false → ∀ g, αRest l g * (spData R D σ hv).f g = αRest l g) :
    (∀ l g, spAlphaBasic R D αRest l g ∈ (vAlg R).grading (l.deg - 1 + (spData R D σ hv).deg g)) ∧
    (∀ l g, g.vert ≠ l.src → spAlphaBasic R D αRest l g = 0) ∧
    (∀ l g, eV R l.tgt * spAlphaBasic R D αRest l g = spAlphaBasic R D αRest l g) ∧
    (∀ l g, spAlphaBasic R D αRest l g * (spData R D σ hv).f g = spAlphaBasic R D αRest l g) := by
  have heq_rest : ∀ l, isBasicSPLabel l = false → ∀ g, spAlphaBasic R D αRest l g = αRest l g := by
    intro l hl g; cases l with
    | kron b _ | abv b _ | abvR b _ | mn b | mnR b _ | q b _ | qR b _ | vz b _ | vzR b _ =>
      fin_cases b <;> first | (simp [isBasicSPLabel] at hl; done) | rfl
    | _ => first | (simp [isBasicSPLabel] at hl; done) | rfl
  refine ⟨fun l g ↦ ?_, fun l g hg ↦ ?_, fun l g ↦ ?_, fun l g ↦ ?_⟩
  · cases hl : isBasicSPLabel l
    · rw [heq_rest l hl g]; exact hmR l hl g
    · exact (spAlphaBasic_spec (hv := hv) αRest l hl g).2.mem
  · cases hl : isBasicSPLabel l
    · rw [heq_rest l hl g]; exact hvR l hl g hg
    · exact (spAlphaBasic_spec (hv := hv) αRest l hl g).1 hg
  · cases hl : isBasicSPLabel l
    · rw [heq_rest l hl g]; exact hlR l hl g
    · exact (spAlphaBasic_spec (hv := hv) αRest l hl g).2.left
  · cases hl : isBasicSPLabel l
    · rw [heq_rest l hl g]; exact hrR l hl g
    · exact (spAlphaBasic_spec (hv := hv) αRest l hl g).2.right

/-- `spProjFox` evaluation on `spAlphaBasic` for any basic label `l` (independent of `αRest`). -/
lemma spProjFox_basic_ofLabel {αRest : P1Label → SPIdx → (vAlg R).A}
    (l : P1Label) (hl : isBasicSPLabel l = true) (g : SPIdx) :
    spProjFox R D σ hv (spAlphaBasic R D αRest) (p1ArrowElem R l) g = spAlphaBasic R D αRest l g :=
  spProjFox_ofLabel_single (spAlphaBasic R D αRest) l
    (fun g' hg' ↦ (spAlphaBasic_spec (hv := hv) αRest l hl g').1 hg')
    (fun g' ↦ (spAlphaBasic_spec (hv := hv) αRest l hl g').2.left)
    (fun g' ↦ (spAlphaBasic_spec (hv := hv) αRest l hl g').2.right) g

end AlphaSpecs

/-! ## Section 4: `SPRowEq` for Group A (`kron`, `t, g, eta`, `a, b, c`, `M, N`, `q, vz`, `rel2`) -/

section GroupA

variable {R : Type} [CommRing R] {D : PredData R} {H : PredHData R D}
  {R4 : PredRel4Data R D} {I : PredIotaData R D}
  {σ : (p1LocU R true).Hom (TwistEnd.dga (p1PredData R D))}
  (hSP : PredSPAgree R D H R4 I σ)
  {αRest : P1Label → SPIdx → (vAlg R).A}

private lemma spRowEq_xP : SPRowEq hSP.hv hSP.basic (spAlphaBasic R D αRest) (.kron 0 true) :=
  spRowEq_of_zero_closed (fun _ ↦ rfl) (d_p1ArrowElem (.kron 0 true) rfl) fun g hg ↦ by
    obtain rfl := spIdx_eq_of_vert_1 hg
    rw [spPiSum_0, spRho_single (.kron 0 true) rfl (hs_eP1 R 0) rfl,
      spRho_single (.kron 0 true) rfl (hs_eP1 R 0) rfl,
      spRho_single (.kron 0 true) rfl (hs_eP1 R 0) rfl]
    simp only [mkSP, Subtype.mk.injEq, Prod.mk.injEq, reduceCtorEq, false_and, ↓reduceIte, neg_zero, zero_add, mul_zero, add_zero,
      spPhi_eP1 hSP.hv 0, val_pIdem, PredIdx.vert, PredIdx.base, and_self]
    change p1V R (xP R) * eV R 1 = p1V R (xP R) * eV R 1; rfl

private lemma spRowEq_yP : SPRowEq hSP.hv hSP.basic (spAlphaBasic R D αRest) (.kron 0 false) :=
  spRowEq_of_zero_closed (fun _ ↦ rfl) (d_p1ArrowElem (.kron 0 false) rfl) fun g hg ↦ by
    obtain rfl := spIdx_eq_of_vert_1 hg
    rw [spPiSum_0, spRho_single (.kron 0 false) rfl (hs_eP1 R 0) rfl,
      spRho_single (.kron 0 false) rfl (hs_eP1 R 0) rfl,
      spRho_single (.kron 0 false) rfl (hs_eP1 R 0) rfl]
    simp only [mkSP, Subtype.mk.injEq, Prod.mk.injEq, reduceCtorEq, false_and, ↓reduceIte, neg_zero, zero_add, mul_zero,
      spPhi_eP1 hSP.hv 0, val_pIdem, PredIdx.vert, PredIdx.base, and_self]
    rfl

private lemma spRowEq_xQ : SPRowEq hSP.hv hSP.basic (spAlphaBasic R D αRest) (.kron 2 true) := by
  intro g hg
  rw [d_p1ArrowElem (.kron 2 true) rfl, p1LabelBoundary, spProjFox_zero, sub_zero,
    spPiSum_single (spPiRaw_eq_single_6 (hv := hSP.hv) (hφ := hSP.basic)),
    spRho_single (.kron 2 true) rfl (hs_eP1 R 7) rfl, spPhi_eP1 hSP.hv 7, val_pIdem]
  rw [Finset.sum_eq_single (mkSP .q1r .q0y) (fun g' _ hg' ↦ by
    change (if g' = mkSP .q1r .q0y then eV R 6 else 0) * _ = 0
    rw [ite_eq_right hg', zero_mul]) (by simp)]
  change (vAlg R).d (if g = mkSP .q1r .q0y then eV R 6 else 0) -
      ((-1 : ℤ).negOnePow : ℤ) • ((if mkSP .q1r .q0y = mkSP .q1r .q0y then eV R 6 else 0) *
        (spData R D σ hSP.hv).δ (mkSP .q1r .q0y) g) = _
  rw [ite_eq_left rfl, show ((-1 : ℤ).negOnePow : ℤ) = -1 from rfl, neg_one_zsmul, sub_neg_eq_add,
    sp7_delta_pub hSP.basic (mkSP .q1r .q0y) g rfl hg]
  rcases spIdx_cases_vert_7 hg with rfl | rfl | rfl | rfl | rfl
  · simp [mkSP, spPiRaw, vd_zero]
  · simp [mkSP, spPiRaw, eV_d]
  · simp only [mkSP, Subtype.mk.injEq, Prod.mk.injEq, reduceCtorEq, and_false, false_and, and_self, ↓reduceIte, vd_zero, zero_add,
      spPiRaw, mul_neg, sub_neg_eq_add]
    have e1 : eV R 6 * p1V R (xQ R) = p1V R (xQ R) := (VSpec.ofC0 (c0_xQ R)).left
    have e2 : p1V R (xQ R) * eV R 7 = p1V R (xQ R) := (VSpec.ofC0 (c0_xQ R)).right
    rw [e1]; exact e2.symm
  · simp only [mkSP, Subtype.mk.injEq, Prod.mk.injEq, reduceCtorEq, and_false, false_and, and_self, ↓reduceIte, vd_zero, zero_add,
      spPiRaw, mul_zero, sub_zero, PredIdx.vert, PredIdx.base, eV_idem]
  · simp [mkSP, spPiRaw, vd_zero]

private lemma spRowEq_yQ : SPRowEq hSP.hv hSP.basic (spAlphaBasic R D αRest) (.kron 2 false) := by
  intro g hg
  rw [d_p1ArrowElem (.kron 2 false) rfl, p1LabelBoundary, spProjFox_zero, sub_zero,
    spPiSum_single (spPiRaw_eq_single_6 (hv := hSP.hv) (hφ := hSP.basic)),
    spRho_single (.kron 2 false) rfl (hs_eP1 R 7) rfl, spPhi_eP1 hSP.hv 7, val_pIdem]
  rw [Finset.sum_eq_single (mkSP .q1r .q0x) (fun g' _ hg' ↦ by
    change (if g' = mkSP .q1r .q0x then -eV R 6 else 0) * _ = 0
    rw [ite_eq_right hg', zero_mul]) (by simp)]
  change (vAlg R).d (if g = mkSP .q1r .q0x then -eV R 6 else 0) -
      ((-1 : ℤ).negOnePow : ℤ) • ((if mkSP .q1r .q0x = mkSP .q1r .q0x then -eV R 6 else 0) *
        (spData R D σ hSP.hv).δ (mkSP .q1r .q0x) g) = _
  rw [ite_eq_left rfl, show ((-1 : ℤ).negOnePow : ℤ) = -1 from rfl, neg_one_zsmul, sub_neg_eq_add,
    sp7_delta_pub hSP.basic (mkSP .q1r .q0x) g rfl hg]
  rcases spIdx_cases_vert_7 hg with rfl | rfl | rfl | rfl | rfl
  · simp [mkSP, spPiRaw, vd_neg, eV_d]
  · simp [mkSP, spPiRaw, vd_zero]
  · simp only [mkSP, Subtype.mk.injEq, Prod.mk.injEq, reduceCtorEq, and_false, false_and, and_self, ↓reduceIte, vd_zero, zero_add,
      spPiRaw, neg_mul, mul_neg, neg_neg, sub_neg_eq_add]
    have e1 : eV R 6 * p1V R (yQ R) = p1V R (yQ R) := (VSpec.ofC0 (c0_yQ R)).left
    have e2 : p1V R (yQ R) * eV R 7 = p1V R (yQ R) := (VSpec.ofC0 (c0_yQ R)).right
    rw [e1]; exact e2.symm
  · simp [mkSP, spPiRaw, vd_zero]
  · simp only [mkSP, Subtype.mk.injEq, Prod.mk.injEq, reduceCtorEq, and_false, false_and, and_self, ↓reduceIte, vd_zero, zero_add,
      spPiRaw, mul_zero, sub_zero, PredIdx.vert, PredIdx.base, neg_mul, mul_neg, neg_neg, eV_idem]

private lemma spRowEq_t : SPRowEq hSP.hv hSP.basic (spAlphaBasic R D αRest) .t :=
  spRowEq_of_zero_closed (fun _ ↦ rfl) (d_p1ArrowElem .t rfl) fun g hg ↦ by
    obtain rfl := spIdx_eq_of_vert_5 hg
    rw [spPiSum_single (spPiRaw_eq_single_4 (hv := hSP.hv) (hφ := hSP.basic)),
      spRho_single .t rfl (c0_t R).spec rfl, hSP.basic.t, predT,
      val_pSingle_spec R (a := .e) (b := .h) (VSpec.ofC0 (c0_t R))]
    simp only [mkSP, and_self, ↓reduceIte, spPiRaw]
    exact (VSpec.ofC0 (c0_t R)).right.symm

private lemma spRowEq_g : SPRowEq hSP.hv hSP.basic (spAlphaBasic R D αRest) .g :=
  spRowEq_of_zero_closed (fun _ ↦ rfl) (d_p1ArrowElem .g rfl) fun g hg ↦ by
    obtain rfl := spIdx_eq_of_vert_5 hg
    rw [spPiSum_single (spPiRaw_eq_single_4 (hv := hSP.hv) (hφ := hSP.basic)),
      spRho_single .g rfl (c0_g R).spec rfl, hSP.g, predG,
      val_pSingle_spec R (a := .e) (b := .h) (VSpec.ofC0 (c0_g R))]
    simp only [mkSP, and_self, ↓reduceIte, spPiRaw]
    exact (VSpec.ofC0 (c0_g R)).right.symm

private lemma spRowEq_eta :
    SPRowEq hSP.hv hSP.basic (spAlphaBasic R D αRest) .eta :=
  spRowEq_of_zero (fun _ ↦ rfl) fun g hg ↦ by
    obtain rfl := spIdx_eq_of_vert_5 hg
    have hd : (p1Alg R true).d (p1ArrowElem R .eta) = ag R - at_ R := dP1_aEta R
    rw [hd, spProjFox_sub,
      show spProjFox R D σ hSP.hv (spAlphaBasic R D αRest) (ag R) (mkSP .h .h) = 0 from
        spProjFox_basic_ofLabel (hv := hSP.hv) .g rfl _,
      show spProjFox R D σ hSP.hv (spAlphaBasic R D αRest) (at_ R) (mkSP .h .h) = 0 from
        spProjFox_basic_ofLabel (hv := hSP.hv) .t rfl _,
      sub_self, sub_zero, spPiSum_single (spPiRaw_eq_single_4 (hv := hSP.hv) (hφ := hSP.basic)),
      spRho_eta, succEta, val_sSingle_spec R (a := .e) (b := .h) (hs_aEta R)]
    simp only [mkSP, and_self, ↓reduceIte, hSP.eta, predEta,
      val_pSingle_spec R (a := .e) (b := .h) (VSpec.ofHS (hs_aEta R)), spPiRaw]
    change p1V R (aEta R) - p1V R (aEta R) * eV R 5 = 0
    exact sub_eq_zero.mpr (VSpec.ofHS (hs_aEta R)).right.symm

private lemma spRowEq_a (k : Fin 3) : SPRowEq hSP.hv hSP.basic (spAlphaBasic R D αRest) (.abv 0 k) :=
  spRowEq_of_zero_closed (fun _ ↦ rfl) (d_p1ArrowElem (.abv 0 k) rfl) fun g hg ↦ by
    obtain rfl := spIdx_eq_of_vert_4 hg
    rw [Finset.sum_eq_single (mkSP (.r1a k) .e) (fun g' _ hg' ↦ by
      rw [spRho_single (.abv 0 k) rfl (hs_eP1 R 4) rfl]
      by_cases h1 : g'.1.1 = .r1a k
      · rcases g' with ⟨⟨a, b⟩, hab⟩; dsimp only at h1; subst h1
        cases b <;> try (simp [SuccIdx.base, PredIdx.vert] at hab; done)
        exact absurd rfl hg'
      · simp [h1]) (by simp),
      spRho_single (.abv 0 k) rfl (hs_eP1 R 4) rfl, spPhi_eP1 hSP.hv 4, val_pIdem]
    simp only [mkSP, and_self, ↓reduceIte, PredIdx.vert, PredIdx.base]
    change p1V R (aa R k) * eV R 4 = p1V R (aa R k) * eV R 4; rfl

private lemma spRowEq_b (k : Fin 3) : SPRowEq hSP.hv hSP.basic (spAlphaBasic R D αRest) (.abv 1 k) :=
  spRowEq_of_zero_closed (fun _ ↦ rfl) (d_p1ArrowElem (.abv 1 k) rfl) fun g hg ↦ by
    obtain rfl := spIdx_eq_of_vert_4 hg
    rw [Finset.sum_eq_single (mkSP (.r1b k) .e) (fun g' _ hg' ↦ by
      rw [spRho_single (.abv 1 k) rfl (hs_eP1 R 4) rfl]
      by_cases h1 : g'.1.1 = .r1b k
      · rcases g' with ⟨⟨a, b⟩, hab⟩; dsimp only at h1; subst h1
        cases b <;> try (simp [SuccIdx.base, PredIdx.vert] at hab; done)
        exact absurd rfl hg'
      · simp [h1]) (by simp),
      spRho_single (.abv 1 k) rfl (hs_eP1 R 4) rfl, spPhi_eP1 hSP.hv 4, val_pIdem]
    simp only [mkSP, and_self, ↓reduceIte, PredIdx.vert, PredIdx.base]
    change p1V R (ab R k) * eV R 4 = p1V R (ab R k) * eV R 4; rfl

private lemma spRowEq_c (k : Fin 4) : SPRowEq hSP.hv hSP.basic (spAlphaBasic R D αRest) (.c k) :=
  spRowEq_of_zero_closed (fun _ ↦ rfl) (d_p1ArrowElem (.c k) rfl) fun g hg ↦ by
    obtain rfl := spIdx_eq_of_vert_4 hg
    rw [Finset.sum_eq_single (mkSP (.r1c k) .e) (fun g' _ hg' ↦ by
      rw [spRho_single (.c k) rfl (hs_eP1 R 4) rfl]
      by_cases h1 : g'.1.1 = .r1c k
      · rcases g' with ⟨⟨a, b⟩, hab⟩; dsimp only at h1; subst h1
        cases b <;> try (simp [SuccIdx.base, PredIdx.vert] at hab; done)
        exact absurd rfl hg'
      · simp [h1]) (by simp),
      spRho_single (.c k) rfl (hs_eP1 R 4) rfl, spPhi_eP1 hSP.hv 4, val_pIdem]
    simp only [mkSP, and_self, ↓reduceIte, PredIdx.vert, PredIdx.base]
    change p1V R (ac R k) * eV R 4 = p1V R (ac R k) * eV R 4; rfl

private lemma spRowEq_M : SPRowEq hSP.hv hSP.basic (spAlphaBasic R D αRest) (.mn 0) :=
  spRowEq_of_zero_closed (fun _ ↦ rfl) (d_p1ArrowElem (.mn 0) rfl) fun g hg ↦ by
    obtain rfl := spIdx_eq_of_vert_4 hg
    rw [spPiSum_single (spPiRaw_eq_single_1 (hv := hSP.hv) (hφ := hSP.basic)),
      spRho_single (.mn 0) rfl ((c0_xP R).mul (c0_aM R)).spec rfl]
    have e : (spPhi σ).toAlgebraHom (xP R * aM R) = predXP R D * predM R D :=
      (map_mul (spPhi σ).toAlgebraHom _ _).trans (congrArg₂ (· * ·) hSP.basic.xP hSP.m)
    rw [e]
    simp only [mkSP, and_self, ↓reduceIte]
    unfold predXP predM mkP1Mat
    simp only [mul_add, pSingle_mul, reduceCtorEq, ↓reduceIte, add_zero, zero_add,
      val_pSingle, PredIdx.base, (VSpec.ofC0 (c0_aM R)).left, (VSpec.ofC0 (c0_aM R)).right]
    have h1 : eV R 1 * p1V R (aM R) = p1V R (aM R) := (VSpec.ofC0 (c0_aM R)).left
    have h2 : p1V R (aM R) * eV R 4 = p1V R (aM R) := (VSpec.ofC0 (c0_aM R)).right
    rw [ite_eq_left ⟨trivial, trivial⟩, eV_idem, h1, h1]; rfl

private lemma spRowEq_N : SPRowEq hSP.hv hSP.basic (spAlphaBasic R D αRest) (.mn 1) :=
  spRowEq_of_zero_closed (fun _ ↦ rfl) (d_p1ArrowElem (.mn 1) rfl) fun g hg ↦ by
    obtain rfl := spIdx_eq_of_vert_4 hg
    rw [spPiSum_single (spPiRaw_eq_single_1 (hv := hSP.hv) (hφ := hSP.basic)),
      spRho_single (.mn 1) rfl ((c0_yP R).mul (c0_aN R)).spec rfl]
    have e : (spPhi σ).toAlgebraHom (yP R * aN R) = predYP R D * predN R D :=
      (map_mul (spPhi σ).toAlgebraHom _ _).trans (congrArg₂ (· * ·) hSP.basic.yP hSP.n)
    rw [e]
    simp only [mkSP, and_self, ↓reduceIte]
    unfold predYP predN mkP1Mat
    simp only [mul_add, pSingle_mul, reduceCtorEq, ↓reduceIte, add_zero, zero_add,
      val_pSingle, PredIdx.base, (VSpec.ofC0 (c0_aN R)).left, (VSpec.ofC0 (c0_aN R)).right]
    have h1 : eV R 1 * p1V R (aN R) = p1V R (aN R) := (VSpec.ofC0 (c0_aN R)).left
    have h2 : p1V R (aN R) * eV R 4 = p1V R (aN R) := (VSpec.ofC0 (c0_aN R)).right
    rw [ite_eq_left ⟨trivial, trivial⟩, eV_idem, h1, h1]; rfl

private lemma spRowEq_q (w : Fin 2) (k : Fin 3) :
    SPRowEq hSP.hv hSP.basic (spAlphaBasic R D αRest) (.q w k) :=
  spRowEq_of_zero_closed (fun _ ↦ rfl) (d_p1ArrowElem (.q w k) rfl) fun g hg ↦ by
    obtain rfl := spIdx_eq_of_vert_6 hg
    rw [spPiSum_single (spPiRaw_eq_single_5 (hv := hSP.hv) (hφ := hSP.basic))]
    rcases (by decide : ∀ w : Fin 2, w = 0 ∨ w = 1) w with rfl | rfl
    · rw [spRho_single (.q 0 k) rfl ((c0_aq0 R k).mul (c0_yQ R)).spec rfl]
      have e : (spPhi σ).toAlgebraHom (aq0 R k * yQ R) = predQ0Mat R D k * predYQ R D :=
        (map_mul (spPhi σ).toAlgebraHom _ _).trans (congrArg₂ (· * ·) (hSP.basic.q0 k) hSP.basic.yQ)
      rw [e, predQ0Mat, pVal_mkQ_mul_yQ (predQ0_spec R D.zero k)]
      simp only [mkSP, and_self, ↓reduceIte]
      change predQ0 R D.zero k .q0y = p1V R (aq0 R k) * eV R 6
      refine Eq.trans ?_ (VSpec.ofC0 (c0_aq0 R k)).right.symm; fin_cases k <;> rfl
    · rw [spRho_single (.q 1 k) rfl ((c0_aq1 R k).mul (c0_xQ R)).spec rfl]
      have e : (spPhi σ).toAlgebraHom (aq1 R k * xQ R) = predQ1Mat R D k * predXQ R D :=
        (map_mul (spPhi σ).toAlgebraHom _ _).trans (congrArg₂ (· * ·) (hSP.basic.q1 k) hSP.basic.xQ)
      rw [e, predQ1Mat, pVal_mkQ_mul_xQ (predQ1_spec R D.inf k)]
      simp only [mkSP, and_self, ↓reduceIte]
      change predQ1 R D.inf k .q0x = p1V R (aq1 R k) * eV R 6
      refine Eq.trans ?_ (VSpec.ofC0 (c0_aq1 R k)).right.symm; fin_cases k <;> rfl

private lemma spRowEq_vz (w : Fin 2) (k : Fin 4) :
    SPRowEq hSP.hv hSP.basic (spAlphaBasic R D αRest) (.vz w k) :=
  spRowEq_of_zero_closed (fun _ ↦ rfl) (d_p1ArrowElem (.vz w k) rfl) fun g hg ↦ by
    obtain rfl := spIdx_eq_of_vert_6 hg
    rw [spPiSum_single (spPiRaw_eq_single_5 (hv := hSP.hv) (hφ := hSP.basic))]
    rcases (by decide : ∀ w : Fin 2, w = 0 ∨ w = 1) w with rfl | rfl
    · rw [spRho_single (.vz 0 k) rfl ((c0_aV R k).mul (c0_yQ R)).spec rfl]
      have e : (spPhi σ).toAlgebraHom (aV R k * yQ R) = predVMat R D k * predYQ R D :=
        (map_mul (spPhi σ).toAlgebraHom _ _).trans (congrArg₂ (· * ·) (hSP.basic.v k) hSP.basic.yQ)
      rw [e, predVMat, pVal_mkQ_mul_yQ (predV_spec R D.zero k)]
      simp only [mkSP, and_self, ↓reduceIte]
      change predV R D.zero k .q0y = p1V R (aV R k) * eV R 6
      refine Eq.trans ?_ (VSpec.ofC0 (c0_aV R k)).right.symm; fin_cases k <;> rfl
    · rw [spRho_single (.vz 1 k) rfl ((c0_aZ R k).mul (c0_xQ R)).spec rfl]
      have e : (spPhi σ).toAlgebraHom (aZ R k * xQ R) = predZMat R D k * predXQ R D :=
        (map_mul (spPhi σ).toAlgebraHom _ _).trans (congrArg₂ (· * ·) (hSP.basic.z k) hSP.basic.xQ)
      rw [e, predZMat, pVal_mkQ_mul_xQ (predZ_spec R D.inf k)]
      simp only [mkSP, and_self, ↓reduceIte]
      change predZ R D.inf k .q0x = p1V R (aZ R k) * eV R 6
      refine Eq.trans ?_ (VSpec.ofC0 (c0_aZ R k)).right.symm; fin_cases k <;> rfl

private lemma gmul {p q r : ℤ} (h : p + q = r) {a b : (p1Alg R true).A} (ha : a ∈ (p1Alg R true).grading p)
    (hb : b ∈ (p1Alg R true).grading q) : a * b ∈ (p1Alg R true).grading r := h ▸ SetLike.mul_mem_graded ha hb
private lemma pA_gr (l : P1Label) (hl : l.isPin = false) : (pA R l hl : pathAlgebra R (P1V true)) ∈ (p1Alg R true).grading l.deg :=
  p1ArrowElem_mem l
private lemma p1V_mulA (x y : (p1Alg R true).A) : p1V R (x * y) = p1V R x * p1V R y := p1V_mul R x y
private lemma spRho_A_sToU {D : PredData R} {σ : (p1LocU R true).Hom (TwistEnd.dga (p1PredData R D))}
    {hv : spDiagHyp R D σ} (l : P1Label) (hl : l.isPin = false) {M : SMat (withPin := true) R}
    (hM : p1SuccLabelImg R true (p1SuccNu R true) l = sToUMat R true M) (j i : SPIdx) :
    TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom (pA R l hl)) j i =
      pVal R (D := D) ((spPhi σ).toAlgebraHom (sVal R M j.1.1 i.1.1)) j.1.2 i.1.2 := spRho_pA_sToU l hl hM j i
private lemma spRho_A_zero {D : PredData R} {σ : (p1LocU R true).Hom (TwistEnd.dga (p1PredData R D))}
    {hv : spDiagHyp R D σ} (l : P1Label) (hl : l.isPin = false)
    (hM : p1SuccLabelImg R true (p1SuccNu R true) l = 0) (j i : SPIdx) :
    TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom (pA R l hl)) j i = 0 := spRho_pA_zero l hl hM j i
private lemma spRho_A_single {D : PredData R} {σ : (p1LocU R true).Hom (TwistEnd.dga (p1PredData R D))}
    {hv : spDiagHyp R D σ} (l : P1Label) (hl : l.isPin = false)
    {a b : SuccIdx} {dx : ℤ} {x : pathAlgebra R (P1V true)}
    (hx : HasSpec R (P1V.of true a.base) (P1V.of true b.base) dx x)
    (hM : p1SuccLabelImg R true (p1SuccNu R true) l = sToUMat R true (sSingle R a b x)) (j i : SPIdx) :
    TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom (pA R l hl)) j i =
      if j.1.1 = a ∧ i.1.1 = b then pVal R (D := D) ((spPhi σ).toAlgebraHom x) j.1.2 i.1.2 else 0 := spRho_single l hl hx hM j i
private lemma fox_A {D : PredData R} {σ : (p1LocU R true).Hom (TwistEnd.dga (p1PredData R D))}
    {hv : spDiagHyp R D σ} {αRest : P1Label → SPIdx → (vAlg R).A} (l : P1Label) (hl : l.isPin = false)
    (hb : isBasicSPLabel l = true) (g : SPIdx) :
    spProjFox R D σ hv (spAlphaBasic R D αRest) (pA R l hl) g = spAlphaBasic R D αRest l g := spProjFox_basic_ofLabel l hb g
private lemma pV_neg {D : PredData R} (M : (TwistEnd.dga (p1PredData R D)).A) (j i : PredIdx) :
    pVal R (D := D) (-M) j i = -pVal R (D := D) M j i := rfl
private lemma pV_add {D : PredData R} (M N : (TwistEnd.dga (p1PredData R D)).A) (j i : PredIdx) :
    pVal R (D := D) (M + N) j i = pVal R (D := D) M j i + pVal R (D := D) N j i := rfl
private lemma pV_sub {D : PredData R} (M N : (TwistEnd.dga (p1PredData R D)).A) (j i : PredIdx) :
    pVal R (D := D) (M - N) j i = pVal R (D := D) M j i - pVal R (D := D) N j i := rfl
private lemma pV_zero {D : PredData R} (j i : PredIdx) :
    pVal R (D := D) (0 : (TwistEnd.dga (p1PredData R D)).A) j i = 0 := rfl

/-- Enumerate the `SP2Idx` entries of one column of `succXR` or `succYR`. -/
local macro "succK_table" : tactic => `(tactic| (
  intro j
  cases j with
  | a m | b m | c m =>
    fin_cases m <;> simp [succXR, succYR, sp2ToSub, mkSP, Fin.sum_univ_two, Fin.sum_univ_three, sVal_add,
      val_sSingle, SuccIdx.base, cut_e4]
  | _ =>
    simp [succXR, succYR, sp2ToSub, mkSP, Fin.sum_univ_two, Fin.sum_univ_three, sVal_add, val_sSingle,
      SuccIdx.base]))

private lemma spCol_one {D : PredData R} {σ : (p1LocU R true).Hom (TwistEnd.dga (p1PredData R D))}
    (hv : spDiagHyp R D σ) (M : SMat (withPin := true) R) (i : SuccIdx) (j₀ : SP2Idx)
    (hb : (sp2ToSub j₀).1.1.2 = .e)
    (h : ∀ j : SP2Idx, sVal R M (sp2ToSub j).1.1.1 i = if j = j₀ then eP1 R 4 else 0) :
    ∑ j : SP2Idx, p1V R (spPi2Raw R j) *
      pVal R (D := D) ((spPhi σ).toAlgebraHom (sVal R M (sp2ToSub j).1.1.1 i)) (sp2ToSub j).1.1.2 .e =
      p1V R (spPi2Raw R j₀) := by
  rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ by rw [h j, if_neg hj, map_zero]; exact mul_zero _) (by simp),
    h j₀, if_pos rfl, spPhi_eP1 hv 4, val_pIdem, hb, if_pos ⟨rfl, rfl⟩]
  cases j₀ with
  | a k | b k | c k => exact (VSpec.ofHS (spPi2Raw_spec R _)).right
  | _ => cases hb

private lemma spCol_zero {D : PredData R} {σ : (p1LocU R true).Hom (TwistEnd.dga (p1PredData R D))}
    (M : SMat (withPin := true) R) (i : SuccIdx)
    (h : ∀ j : SP2Idx, sVal R M (sp2ToSub j).1.1.1 i = 0) :
    ∑ j : SP2Idx, p1V R (spPi2Raw R j) *
      pVal R (D := D) ((spPhi σ).toAlgebraHom (sVal R M (sp2ToSub j).1.1.1 i)) (sp2ToSub j).1.1.2 .e = 0 :=
  Finset.sum_eq_zero fun j _ ↦ by rw [h j, map_zero]; exact mul_zero _

private lemma spRowEq_xR : SPRowEq hSP.hv hSP.basic (spAlphaBasic R D αRest) (.kron 1 true) := by
  intro g hg
  rw [d_p1ArrowElem (.kron 1 true) rfl, p1LabelBoundary, spProjFox_zero, sub_zero,
    show (((P1Label.kron 1 true).deg - 1).negOnePow : ℤ) = -1 from rfl, neg_one_zsmul, sub_neg_eq_add]
  have hpi2_sum : ∀ x : (p1Alg R true).A, ∑ g' : SPIdx, spPiRaw R D H σ hSP.hv hSP.basic 2 g' *
      TwistEnd.val (spData R D σ hSP.hv) ((spRho R D σ hSP.hv).toAlgebraHom x) g' g =
      ∑ j : SP2Idx, p1V R (spPi2Raw R j) *
        TwistEnd.val (spData R D σ hSP.hv) ((spRho R D σ hSP.hv).toAlgebraHom x) (sp2ToSub j).1 g := fun x ↦ by
    rw [sum_subtype_of_zero (fun g' : SPIdx ↦ g'.vert = 2) _ (fun g' hg' ↦ by
        rw [spPiRaw_eq_zero_of_ne R D H σ hSP.hv hSP.basic hg', zero_mul]),
      ← Equiv.sum_comp sp2Equiv]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change spPiRaw R D H σ hSP.hv hSP.basic 2 (sp2ToSub j).1 * _ = _
    rw [show spPiRaw R D H σ hSP.hv hSP.basic 2 (sp2ToSub j).1 = (spPi2 R D H σ hSP.hv hSP.basic).φ () (sp2ToSub j) from
      dite_eq_left (sp2ToSub j).2]
    exact congrArg (fun t ↦ p1V R (spPi2Raw R t) * _) (sp2Equiv.symm_apply_apply j)
  rw [hpi2_sum]
  have hxR_val : ∀ j : SP2Idx, TwistEnd.val (spData R D σ hSP.hv) ((spRho R D σ hSP.hv).toAlgebraHom (p1ArrowElem R (.kron 1 true))) (sp2ToSub j).1 g =
      pVal R (D := D) ((spPhi σ).toAlgebraHom (sVal R (succXR R) (sp2ToSub j).1.1.1 g.1.1)) (sp2ToSub j).1.1.2 g.1.2 :=
    fun j ↦ spRho_pA_sToU (.kron 1 true) rfl rfl (sp2ToSub j).1 g
  simp_rw [hxR_val]
  have hnq : ∀ g : SPIdx, g.vert = 3 → g ≠ mkSP .r1q .q1 →
      ∑ g' : SPIdx, spAlphaBasic R D αRest (.kron 1 true) g' * (spData R D σ hSP.hv).δ g' g = 0 := fun g hg hne ↦
    Finset.sum_eq_zero fun g' _ ↦ by
      by_cases hg' : g'.vert = 3
      · rw [sp3_delta_nonq_pub hg' hg hne, mul_zero]
      · rw [(spAlphaBasic_spec (hv := hSP.hv) αRest (.kron 1 true) rfl g').1 hg', zero_mul]
  have hsVal_q : ∀ (j : SP2Idx), sVal R (succXR (withPin := true) R) (sp2ToSub j).1.1.1 .r1q =
      match j with
      | .a k => at_ R * aq0R R k
      | .c k => -(at_ R * aVR R k)
      | .qx | .qy | .qr => xQ R
      | _ => 0 := by
    intro j
    cases j with
    | a m | b m | c m =>
      fin_cases m <;> simp [succXR, sp2ToSub, mkSP, Fin.sum_univ_two, Fin.sum_univ_three, sVal_add, val_sSingle,
        SuccIdx.base, cut_xQ, cut_tq0R, cut_tvR]
    | _ =>
      simp [succXR, sp2ToSub, mkSP, Fin.sum_univ_two, Fin.sum_univ_three, sVal_add, val_sSingle,
        SuccIdx.base, cut_xQ]
  rcases spIdx_cases_vert_3 hg with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | rfl
  · rw [hnq _ rfl (by intro h; cases h)]
    rcases (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) k with rfl | rfl | rfl
    · refine Eq.trans ?_ (congrArg (· - p1V R (xR R) * p1V R (aa R 0)) (spCol_one hSP.hv (succXR R) (.r1a 0) (.a 0) rfl (by succK_table)).symm)
      change (vAlg R).d 0 + 0 = p1V R (xR R * aa R 0) - p1V R (xR R) * p1V R (aa R 0)
      rw [vd_zero, add_zero, p1V_mul, sub_self]
    · refine Eq.trans ?_ (congrArg (· - p1V R (xR R) * p1V R (aa R 1)) (spCol_one hSP.hv (succXR R) (.r1a 1) (.a 1) rfl (by succK_table)).symm)
      change (vAlg R).d 0 + 0 = p1V R (xR R * aa R 1) - p1V R (xR R) * p1V R (aa R 1)
      rw [vd_zero, add_zero, p1V_mul, sub_self]
    · refine Eq.trans ?_ (congrArg (· - p1V R (xR R) * p1V R (aa R 2)) (spCol_zero (σ := σ) (succXR R) (.r1a 2) (by succK_table)).symm)
      change (vAlg R).d (-p1V R (aaR R 3)) + 0 = 0 - p1V R (xR R) * p1V R (aa R 2)
      rw [vd_neg, vd_p1V_pA (.abvR 0 3) rfl]
      simp [p1LabelBoundary, p1V_sub, p1V_mul]
  · rw [hnq _ rfl (by intro h; cases h)]
    rcases (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) k with rfl | rfl | rfl
    · refine Eq.trans ?_ (congrArg (· - p1V R (xR R) * p1V R (ab R 0)) (spCol_one hSP.hv (succXR R) (.r1b 0) (.b 0) rfl (by succK_table)).symm)
      change (vAlg R).d 0 + 0 = p1V R (xR R * ab R 0) - p1V R (xR R) * p1V R (ab R 0)
      rw [vd_zero, add_zero, p1V_mul, sub_self]
    · refine Eq.trans ?_ (congrArg (· - p1V R (xR R) * p1V R (ab R 1)) (spCol_one hSP.hv (succXR R) (.r1b 1) (.b 1) rfl (by succK_table)).symm)
      change (vAlg R).d 0 + 0 = p1V R (xR R * ab R 1) - p1V R (xR R) * p1V R (ab R 1)
      rw [vd_zero, add_zero, p1V_mul, sub_self]
    · refine Eq.trans ?_ (congrArg (· - p1V R (xR R) * p1V R (ab R 2)) (spCol_zero (σ := σ) (succXR R) (.r1b 2) (by succK_table)).symm)
      change (vAlg R).d (-p1V R (abR R 3)) + 0 = 0 - p1V R (xR R) * p1V R (ab R 2)
      rw [vd_neg, vd_p1V_pA (.abvR 1 3) rfl]
      simp [p1LabelBoundary, p1V_sub, p1V_mul]
  · rw [hnq _ rfl (by intro h; cases h)]
    rcases (by decide : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) k with rfl | rfl | rfl | rfl
    · refine Eq.trans ?_ (congrArg (· - p1V R (xR R) * p1V R (ac R 0)) (spCol_one hSP.hv (succXR R) (.r1c 0) (.c 0) rfl (by succK_table)).symm)
      change (vAlg R).d 0 + 0 = p1V R (xR R * ac R 0) - p1V R (xR R) * p1V R (ac R 0)
      rw [vd_zero, add_zero, p1V_mul, sub_self]
    · refine Eq.trans ?_ (congrArg (· - p1V R (xR R) * p1V R (ac R 1)) (spCol_one hSP.hv (succXR R) (.r1c 1) (.c 1) rfl (by succK_table)).symm)
      change (vAlg R).d 0 + 0 = p1V R (xR R * ac R 1) - p1V R (xR R) * p1V R (ac R 1)
      rw [vd_zero, add_zero, p1V_mul, sub_self]
    · refine Eq.trans ?_ (congrArg (· - p1V R (xR R) * p1V R (ac R 2)) (spCol_one hSP.hv (succXR R) (.r1c 2) (.c 2) rfl (by succK_table)).symm)
      change (vAlg R).d 0 + 0 = p1V R (xR R * ac R 2) - p1V R (xR R) * p1V R (ac R 2)
      rw [vd_zero, add_zero, p1V_mul, sub_self]
    · refine Eq.trans ?_ (congrArg (· - p1V R (xR R) * p1V R (ac R 3)) (spCol_zero (σ := σ) (succXR R) (.r1c 3) (by succK_table)).symm)
      change (vAlg R).d (-p1V R (acR R 4)) + 0 = 0 - p1V R (xR R) * p1V R (ac R 3)
      rw [vd_neg, vd_p1V_pA (.cR 4) rfl]
      simp [p1LabelBoundary, p1V_sub, p1V_mul]
  · -- `mkSP .r1q .q1`
    have hsum_α : ∑ g' : SPIdx, spAlphaBasic R D αRest (.kron 1 true) g' * (spData R D σ hSP.hv).δ g' (mkSP .r1q .q1) =
        (-p1V R (aaR R 3)) * (spData R D σ hSP.hv).δ (mkSP (.r1a 2) .e) (mkSP .r1q .q1) +
        (-p1V R (abR R 3)) * (spData R D σ hSP.hv).δ (mkSP (.r1b 2) .e) (mkSP .r1q .q1) +
        (-p1V R (acR R 4)) * (spData R D σ hSP.hv).δ (mkSP (.r1c 3) .e) (mkSP .r1q .q1) := by
      let S : Finset SPIdx := {mkSP (.r1a 2) .e, mkSP (.r1b 2) .e, mkSP (.r1c 3) .e}
      rw [← Finset.sum_subset (Finset.subset_univ S) (fun g' _ hg' ↦ by
        simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hg'
        change (if g' = mkSP (.r1a 2) .e then -p1V R (aaR R 3) else if g' = mkSP (.r1b 2) .e then -p1V R (abR R 3)
          else if g' = mkSP (.r1c 3) .e then -p1V R (acR R 4) else 0) * _ = 0
        simp [hg'.1, hg'.2.1, hg'.2.2])]
      simp [S, spAlphaBasic, mkSP, add_assoc]
    rw [hsum_α]
    refine Eq.trans ?_ (congrArg (· - p1V R (xR R) * p1V R (ar2 R)) (Finset.sum_eq_single (SP2Idx.qx) (fun j _ hj ↦ ?_) (by simp)).symm)
    swap
    · change _ * pVal R ((spPhi σ).toAlgebraHom (sVal R (succXR R) (sp2ToSub j).1.1.1 .r1q)) (sp2ToSub j).1.1.2 .q1 = 0
      rw [hsVal_q j]
      cases j with
      | a k => rw [map_mul, hSP.basic.qR 0 k, mul_zero]; exact mul_zero _
      | b k => rw [map_zero]; exact mul_zero _
      | c k => rw [map_neg, map_mul, hSP.basic.vzR 0 k, mul_zero, neg_zero]; exact mul_zero _
      | qx => exact absurd rfl hj
      | qy | qr =>
        change _ * pVal R ((spPhi σ).toAlgebraHom (xQ R)) _ _ = 0
        rw [hSP.basic.xQ, predXQ, val_pSingle, ite_eq_right (by simp [sp2ToSub, mkSP]), mul_zero]
    change _ = p1V R (spPi2Raw R .qx) * pVal R ((spPhi σ).toAlgebraHom (sVal R (succXR R) (sp2ToSub .qx).1.1.1 .r1q)) (sp2ToSub .qx).1.1.2 .q1 - _
    rw [hsVal_q .qx, hSP.basic.xQ, predXQ, val_pSingle_spec R (a := .q0x) (b := .q1) (eV_spec R 6)]
    have hdA : (spData R D σ hSP.hv).δ (mkSP (.r1a 2) .e) (mkSP .r1q .q1) = p1V R (at_ R * aq0 R 2) := sp3_delta_r1q_pub hSP.basic _ rfl
    have hdB : (spData R D σ hSP.hv).δ (mkSP (.r1b 2) .e) (mkSP .r1q .q1) = p1V R (at_ R * aq1 R 2) := sp3_delta_r1q_pub hSP.basic _ rfl
    have hdC : (spData R D σ hSP.hv).δ (mkSP (.r1c 3) .e) (mkSP .r1q .q1) = -p1V R (at_ R * aV R 3) := sp3_delta_r1q_pub hSP.basic _ rfl
    rw [hdA, hdB, hdC]
    change (vAlg R).d 0 + (-p1V R (aaR R 3) * _ + -p1V R (abR R 3) * _ + -p1V R (acR R 4) * _) = _
    rw [vd_zero, zero_add]
    simp only [sp2ToSub, mkSP, and_self, ↓reduceIte]
    rw [show p1V R (spPi2Raw R .qx) * eV R 6 = p1V R (spPi2Raw R .qx) from (VSpec.ofHS (spPi2Raw_spec R .qx)).right]
    unfold spPi2Raw; simp only [p1V_sub, p1V_add, p1V_mul, mul_neg, neg_mul, neg_neg, mul_assoc]; abel

private lemma spRowEq_yR : SPRowEq hSP.hv hSP.basic (spAlphaBasic R D αRest) (.kron 1 false) := by
  intro g hg
  rw [d_p1ArrowElem (.kron 1 false) rfl, p1LabelBoundary, spProjFox_zero, sub_zero,
    show (((P1Label.kron 1 false).deg - 1).negOnePow : ℤ) = -1 from rfl, neg_one_zsmul, sub_neg_eq_add]
  have hpi2_sum : ∀ x : (p1Alg R true).A, ∑ g' : SPIdx, spPiRaw R D H σ hSP.hv hSP.basic 2 g' *
      TwistEnd.val (spData R D σ hSP.hv) ((spRho R D σ hSP.hv).toAlgebraHom x) g' g =
      ∑ j : SP2Idx, p1V R (spPi2Raw R j) *
        TwistEnd.val (spData R D σ hSP.hv) ((spRho R D σ hSP.hv).toAlgebraHom x) (sp2ToSub j).1 g := fun x ↦ by
    rw [sum_subtype_of_zero (fun g' : SPIdx ↦ g'.vert = 2) _ (fun g' hg' ↦ by
        rw [spPiRaw_eq_zero_of_ne R D H σ hSP.hv hSP.basic hg', zero_mul]),
      ← Equiv.sum_comp sp2Equiv]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change spPiRaw R D H σ hSP.hv hSP.basic 2 (sp2ToSub j).1 * _ = _
    rw [show spPiRaw R D H σ hSP.hv hSP.basic 2 (sp2ToSub j).1 = (spPi2 R D H σ hSP.hv hSP.basic).φ () (sp2ToSub j) from
      dite_eq_left (sp2ToSub j).2]
    exact congrArg (fun t ↦ p1V R (spPi2Raw R t) * _) (sp2Equiv.symm_apply_apply j)
  rw [hpi2_sum]
  have hyR_val : ∀ j : SP2Idx, TwistEnd.val (spData R D σ hSP.hv) ((spRho R D σ hSP.hv).toAlgebraHom (p1ArrowElem R (.kron 1 false))) (sp2ToSub j).1 g =
      pVal R (D := D) ((spPhi σ).toAlgebraHom (sVal R (succYR R) (sp2ToSub j).1.1.1 g.1.1)) (sp2ToSub j).1.1.2 g.1.2 :=
    fun j ↦ spRho_pA_sToU (.kron 1 false) rfl rfl (sp2ToSub j).1 g
  simp_rw [hyR_val]
  have hnq : ∀ g : SPIdx, g.vert = 3 → g ≠ mkSP .r1q .q1 →
      ∑ g' : SPIdx, spAlphaBasic R D αRest (.kron 1 false) g' * (spData R D σ hSP.hv).δ g' g = 0 := fun g hg hne ↦
    Finset.sum_eq_zero fun g' _ ↦ by
      by_cases hg' : g'.vert = 3
      · rw [sp3_delta_nonq_pub hg' hg hne, mul_zero]
      · rw [(spAlphaBasic_spec (hv := hSP.hv) αRest (.kron 1 false) rfl g').1 hg', zero_mul]
  rcases spIdx_cases_vert_3 hg with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | rfl
  · rw [hnq _ rfl (by intro h; cases h)]
    rcases (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) k with rfl | rfl | rfl
    · refine Eq.trans ?_ (congrArg (· - p1V R (yR R) * p1V R (aa R 0)) (spCol_zero (σ := σ) (succYR R) (.r1a 0) (by succK_table)).symm)
      change (vAlg R).d (-p1V R (aaR R 0)) + 0 = 0 - p1V R (yR R) * p1V R (aa R 0)
      rw [vd_neg, vd_p1V_pA (.abvR 0 0) rfl]
      simp [p1LabelBoundary, p1V_sub, p1V_mul]
    · refine Eq.trans ?_ (congrArg (· - p1V R (yR R) * p1V R (aa R 1)) (spCol_one hSP.hv (succYR R) (.r1a 1) (.a 0) rfl (by succK_table)).symm)
      change (vAlg R).d (p1V R (aaR R 1)) + 0 = p1V R (xR R * aa R 0) - p1V R (yR R) * p1V R (aa R 1)
      rw [vd_p1V_pA (.abvR 0 1) rfl]
      simp [p1LabelBoundary, p1V_sub, p1V_mul]
    · refine Eq.trans ?_ (congrArg (· - p1V R (yR R) * p1V R (aa R 2)) (spCol_one hSP.hv (succYR R) (.r1a 2) (.a 1) rfl (by succK_table)).symm)
      change (vAlg R).d (p1V R (aaR R 2)) + 0 = p1V R (xR R * aa R 1) - p1V R (yR R) * p1V R (aa R 2)
      rw [vd_p1V_pA (.abvR 0 2) rfl]
      simp [p1LabelBoundary, p1V_sub, p1V_mul]
  · rw [hnq _ rfl (by intro h; cases h)]
    rcases (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) k with rfl | rfl | rfl
    · refine Eq.trans ?_ (congrArg (· - p1V R (yR R) * p1V R (ab R 0)) (spCol_zero (σ := σ) (succYR R) (.r1b 0) (by succK_table)).symm)
      change (vAlg R).d (-p1V R (abR R 0)) + 0 = 0 - p1V R (yR R) * p1V R (ab R 0)
      rw [vd_neg, vd_p1V_pA (.abvR 1 0) rfl]
      simp [p1LabelBoundary, p1V_sub, p1V_mul]
    · refine Eq.trans ?_ (congrArg (· - p1V R (yR R) * p1V R (ab R 1)) (spCol_one hSP.hv (succYR R) (.r1b 1) (.b 0) rfl (by succK_table)).symm)
      change (vAlg R).d (p1V R (abR R 1)) + 0 = p1V R (xR R * ab R 0) - p1V R (yR R) * p1V R (ab R 1)
      rw [vd_p1V_pA (.abvR 1 1) rfl]
      simp [p1LabelBoundary, p1V_sub, p1V_mul]
    · refine Eq.trans ?_ (congrArg (· - p1V R (yR R) * p1V R (ab R 2)) (spCol_one hSP.hv (succYR R) (.r1b 2) (.b 1) rfl (by succK_table)).symm)
      change (vAlg R).d (p1V R (abR R 2)) + 0 = p1V R (xR R * ab R 1) - p1V R (yR R) * p1V R (ab R 2)
      rw [vd_p1V_pA (.abvR 1 2) rfl]
      simp [p1LabelBoundary, p1V_sub, p1V_mul]
  · rw [hnq _ rfl (by intro h; cases h)]
    rcases (by decide : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) k with rfl | rfl | rfl | rfl
    · refine Eq.trans ?_ (congrArg (· - p1V R (yR R) * p1V R (ac R 0)) (spCol_zero (σ := σ) (succYR R) (.r1c 0) (by succK_table)).symm)
      change (vAlg R).d (-p1V R (acR R 0)) + 0 = 0 - p1V R (yR R) * p1V R (ac R 0)
      rw [vd_neg, vd_p1V_pA (.cR 0) rfl]
      simp [p1LabelBoundary, p1V_sub, p1V_mul]
    · refine Eq.trans ?_ (congrArg (· - p1V R (yR R) * p1V R (ac R 1)) (spCol_one hSP.hv (succYR R) (.r1c 1) (.c 0) rfl (by succK_table)).symm)
      change (vAlg R).d (p1V R (acR R 1)) + 0 = p1V R (xR R * ac R 0) - p1V R (yR R) * p1V R (ac R 1)
      rw [vd_p1V_pA (.cR 1) rfl]
      simp [p1LabelBoundary, p1V_sub, p1V_mul]
    · refine Eq.trans ?_ (congrArg (· - p1V R (yR R) * p1V R (ac R 2)) (spCol_one hSP.hv (succYR R) (.r1c 2) (.c 1) rfl (by succK_table)).symm)
      change (vAlg R).d (p1V R (acR R 2)) + 0 = p1V R (xR R * ac R 1) - p1V R (yR R) * p1V R (ac R 2)
      rw [vd_p1V_pA (.cR 2) rfl]
      simp [p1LabelBoundary, p1V_sub, p1V_mul]
    · refine Eq.trans ?_ (congrArg (· - p1V R (yR R) * p1V R (ac R 3)) (spCol_one hSP.hv (succYR R) (.r1c 3) (.c 2) rfl (by succK_table)).symm)
      change (vAlg R).d (p1V R (acR R 3)) + 0 = p1V R (xR R * ac R 2) - p1V R (yR R) * p1V R (ac R 3)
      rw [vd_p1V_pA (.cR 3) rfl]
      simp [p1LabelBoundary, p1V_sub, p1V_mul]
  · -- `mkSP .r1q .q1`
    have hsVal_q : ∀ (j : SP2Idx), sVal R (succYR (withPin := true) R) (sp2ToSub j).1.1.1 .r1q =
        match j with
        | .b k => -(at_ R * aq1R R k)
        | .qx | .qy | .qr => yQ R
        | _ => 0 := by
      intro j
      cases j with
      | a m | b m | c m =>
        fin_cases m <;> simp [succYR, sp2ToSub, mkSP, Fin.sum_univ_two, Fin.sum_univ_three, sVal_add, val_sSingle,
          SuccIdx.base, cut_yQ, cut_tq1R]
      | _ =>
        simp [succYR, sp2ToSub, mkSP, Fin.sum_univ_two, Fin.sum_univ_three, sVal_add, val_sSingle,
          SuccIdx.base, cut_yQ]
    refine Eq.trans ?_ (congrArg (· - p1V R (yR R) * p1V R (ar2 R)) (Finset.sum_eq_single (SP2Idx.qy) (fun j _ hj ↦ ?_) (by simp)).symm)
    swap
    · change _ * pVal R ((spPhi σ).toAlgebraHom (sVal R (succYR R) (sp2ToSub j).1.1.1 .r1q)) (sp2ToSub j).1.1.2 .q1 = 0
      rw [hsVal_q j]
      cases j with
      | b k => rw [map_neg, map_mul, hSP.basic.qR 1 k, mul_zero, neg_zero]; exact mul_zero _
      | a k | c k => rw [map_zero]; exact mul_zero _
      | qy => exact absurd rfl hj
      | qx | qr =>
        change _ * pVal R ((spPhi σ).toAlgebraHom (yQ R)) _ _ = 0
        rw [hSP.basic.yQ, predYQ, val_pSingle, ite_eq_right (by simp [sp2ToSub, mkSP]), mul_zero]
    change _ = p1V R (spPi2Raw R .qy) * pVal R ((spPhi σ).toAlgebraHom (sVal R (succYR R) (sp2ToSub .qy).1.1.1 .r1q)) (sp2ToSub .qy).1.1.2 .q1 - _
    rw [hsVal_q .qy, hSP.basic.yQ, predYQ, val_pSingle_spec R (a := .q0y) (b := .q1) (eV_spec R 6)]
    simp only [sp2ToSub, mkSP, and_self, ↓reduceIte]
    rw [sum_subtype_of_zero (fun g' : SPIdx ↦ g'.vert = 3) _ (fun g' hg' ↦ by
      rw [(spAlphaBasic_spec (hv := hSP.hv) αRest (.kron 1 false) rfl g').1 hg', zero_mul])]
    let e3 : Fin 11 ≃ { g' : SPIdx // g'.vert = 3 } :=
      { toFun := sp3OfNat
        invFun := fun ⟨⟨⟨a, b⟩, _⟩, _⟩ ↦ match a, b with
          | .r1a k, .e => ⟨k.1, by omega⟩
          | .r1b k, .e => ⟨3 + k.1, by omega⟩
          | .r1c k, .e => ⟨6 + k.1, by omega⟩
          | .r1q, .q1 => 10
          | _, _ => 0
        left_inv := fun i ↦ by fin_cases i <;> rfl
        right_inv := fun ⟨⟨⟨a, b⟩, hab⟩, hav⟩ ↦ by
          cases a with
          | r1a k | r1b k => fin_cases k <;> (cases b <;> simp [SuccIdx.base, PredIdx.vert, sp3OfNat] at hab ⊢)
          | r1c k => fin_cases k <;> (cases b <;> simp [SuccIdx.base, PredIdx.vert, sp3OfNat] at hab ⊢)
          | r1q => cases b <;> simp [SuccIdx.base, PredIdx.vert, sp3OfNat] at hab ⊢
          | _ => simp [SPIdx.vert, SuccIdx.vert] at hav }
    rw [← Equiv.sum_comp e3]
    simp_rw [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    have hdA : ∀ k, (spData R D σ hSP.hv).δ (mkSP (.r1a k) .e) (mkSP .r1q .q1) = p1V R (at_ R * aq0 R k) :=
      fun k ↦ sp3_delta_r1q_pub hSP.basic _ rfl
    have hdB : ∀ k, (spData R D σ hSP.hv).δ (mkSP (.r1b k) .e) (mkSP .r1q .q1) = p1V R (at_ R * aq1 R k) :=
      fun k ↦ sp3_delta_r1q_pub hSP.basic _ rfl
    have hdC : ∀ k, (spData R D σ hSP.hv).δ (mkSP (.r1c k) .e) (mkSP .r1q .q1) = -p1V R (at_ R * aV R k) :=
      fun k ↦ sp3_delta_r1q_pub hSP.basic _ rfl
    have hdQ : (spData R D σ hSP.hv).δ (mkSP .r1q .q1) (mkSP .r1q .q1) = 0 :=
      sp3_delta_r1q_pub hSP.basic _ rfl
    change (vAlg R).d 0 + (-p1V R (aaR R 0) * _ + (p1V R (aaR R 1) * _ + (p1V R (aaR R 2) * _ +
      (-p1V R (abR R 0) * _ + (p1V R (abR R 1) * _ + (p1V R (abR R 2) * _ +
      (-p1V R (acR R 0) * _ + (p1V R (acR R 1) * _ + (p1V R (acR R 2) * _ + (p1V R (acR R 3) * _ + 0 * _)))))))))) = _
    simp only [e3, Equiv.coe_fn_mk, sp3OfNat]
    erw [hdA 0, hdA 1, hdA 2, hdB 0, hdB 1, hdB 2, hdC 0, hdC 1, hdC 2, hdC 3]
    rw [vd_zero, zero_add, zero_mul, add_zero]
    rw [show p1V R (spPi2Raw R .qy) * eV R 6 = p1V R (spPi2Raw R .qy) from (VSpec.ofHS (spPi2Raw_spec R .qy)).right]
    unfold spPi2Raw; simp only [p1V_add, p1V_sub, p1V_mul, mul_neg, neg_mul, neg_neg, mul_assoc]; abel

/-- `spProjFox` of `x_R φ` or `y_R φ` for a unit-entry label `φ : 4 ⟶ 3`. -/
private lemma spFox_kronR_mul (isX : Bool) (φ : P1Label) (hφ : φ.isPin = false)
    (hbφ : isBasicSPLabel φ = true) (hdφ : φ.deg = 0) (a₀ : SuccIdx) (h₀ : PredIdx.e.vert = a₀.base)
    (hM : p1SuccLabelImg R true (p1SuccNu R true) φ = sToUMat R true (sSingle R a₀ .e (eP1 R 4)))
    (hz : ∀ g, spAlphaBasic R D αRest φ g = 0) :
    spProjFox R D σ hSP.hv (spAlphaBasic R D αRest)
        (p1ArrowElem R (.kron 1 isX) * p1ArrowElem R φ) (mkSP .e .e) =
      spAlphaBasic R D αRest (.kron 1 isX) (mkSP a₀ .e h₀) := by
  have hbk : isBasicSPLabel (.kron 1 isX) = true := rfl
  rw [spProjFox_mul_zero_right (p1ArrowElem_mem (.kron 1 isX)) (hdφ ▸ p1ArrowElem_mem φ)
    (by rw [spProjFox_basic_ofLabel (hv := hSP.hv) φ hbφ, hz])]
  simp_rw [spProjFox_basic_ofLabel (hv := hSP.hv) (.kron 1 isX) hbk,
    spRho_col_e hSP.hv φ hφ a₀ h₀ hM h₀.symm]
  rw [Finset.sum_eq_single (mkSP a₀ .e h₀) (fun g' _ hg' ↦ by rw [ite_eq_right hg', mul_zero])
    (by simp), ite_eq_left rfl]
  exact (spAlphaBasic_spec (hv := hSP.hv) αRest (.kron 1 isX) hbk (mkSP a₀ .e h₀)).2.right

/-- `SPRowEq` for a label `4 ⟶ 2` with zero `spRho` image and zero homotopy. -/
private lemma spRowEq_of_fox (l : P1Label) (hl : l.isPin = false) (hsrc : l.src = 4)
    (hM : p1SuccLabelImg R true (p1SuccNu R true) l = 0)
    (hz : ∀ g, spAlphaBasic R D αRest l g = 0)
    (hf : spProjFox R D σ hSP.hv (spAlphaBasic R D αRest) (p1LabelBoundary R l) (mkSP .e .e) =
      -p1V R (pA R l hl)) :
    SPRowEq hSP.hv hSP.basic (spAlphaBasic R D αRest) l :=
  spRowEq_of_zero hz fun g hg ↦ by
    rw [hsrc] at hg
    obtain rfl := spIdx_eq_of_vert_4 hg
    rw [Finset.sum_eq_zero fun g' _ ↦ by rw [spRho_pA_zero l hl hM, mul_zero],
      zero_sub, d_p1ArrowElem l hl, hf, hsrc]
    have h : p1V R (pA R l hl) * eV R 4 = p1V R (pA R l hl) :=
      hsrc ▸ (VSpec.ofHS (HasSpec.ofLabel R l hl)).right
    change -(p1V R (pA R l hl) * eV R 4) - _ = 0
    rw [h]; exact sub_self _

private lemma spRowEq_abvR_cR :
    (∀ (k : Fin 4), SPRowEq hSP.hv hSP.basic (spAlphaBasic R D αRest) (.abvR 0 k)) ∧
    (∀ (k : Fin 4), SPRowEq hSP.hv hSP.basic (spAlphaBasic R D αRest) (.abvR 1 k)) ∧
    (∀ (k : Fin 5), SPRowEq hSP.hv hSP.basic (spAlphaBasic R D αRest) (.cR k)) := by
  have ha := fun (isX : Bool) (k : Fin 3) ↦
    spFox_kronR_mul hSP (αRest := αRest) isX (.abv 0 k) rfl rfl rfl (.r1a k) rfl rfl (fun _ ↦ rfl)
  have hb := fun (isX : Bool) (k : Fin 3) ↦
    spFox_kronR_mul hSP (αRest := αRest) isX (.abv 1 k) rfl rfl rfl (.r1b k) rfl rfl (fun _ ↦ rfl)
  have hc := fun (isX : Bool) (k : Fin 4) ↦
    spFox_kronR_mul hSP (αRest := αRest) isX (.c k) rfl rfl rfl (.r1c k) rfl rfl (fun _ ↦ rfl)
  have hsub : ∀ {x y : (p1Alg R true).A} {u v w : (vAlg R).A},
      spProjFox R D σ hSP.hv (spAlphaBasic R D αRest) x (mkSP .e .e) = u →
      spProjFox R D σ hSP.hv (spAlphaBasic R D αRest) y (mkSP .e .e) = v → u - v = w →
      spProjFox R D σ hSP.hv (spAlphaBasic R D αRest) (x - y) (mkSP .e .e) = w :=
    fun hx hy h ↦ by rw [spProjFox_sub, hx, hy, h]
  have hxv : ∀ (a₀ : SuccIdx) (h₀ : PredIdx.e.vert = a₀.base), a₀ ≠ .r1a 2 → a₀ ≠ .r1b 2 → a₀ ≠ .r1c 3 →
      spAlphaBasic R D αRest (.kron 1 true) (mkSP a₀ .e h₀) = 0 := by
    intro a₀ h₀ h1 h2 h3
    have hne : ∀ (a' : SuccIdx) (h' : PredIdx.e.vert = a'.base), a₀ ≠ a' → mkSP a₀ .e h₀ ≠ mkSP a' .e h' :=
      fun a' h' hn hc ↦ hn (congrArg (fun g : SPIdx ↦ g.1.1) hc)
    change (if _ = _ then _ else if _ = _ then _ else if _ = _ then _ else 0) = _
    rw [ite_eq_right (hne _ _ h1), ite_eq_right (hne _ _ h2), ite_eq_right (hne _ _ h3)]
  have hxa : spAlphaBasic R D αRest (.kron 1 true) (mkSP (.r1a 2) .e) = -p1V R (aaR R 3) := by
    change (if _ = _ then _ else if _ = _ then _ else if _ = _ then _ else 0) = _
    rw [ite_eq_left rfl]
  have hxb : spAlphaBasic R D αRest (.kron 1 true) (mkSP (.r1b 2) .e) = -p1V R (abR R 3) := by
    change (if _ = _ then _ else if _ = _ then _ else if _ = _ then _ else 0) = _
    rw [ite_eq_right (by simp [mkSP]), ite_eq_left rfl]
  have hxc : spAlphaBasic R D αRest (.kron 1 true) (mkSP (.r1c 3) .e) = -p1V R (acR R 4) := by
    change (if _ = _ then _ else if _ = _ then _ else if _ = _ then _ else 0) = _
    rw [ite_eq_right (by simp [mkSP]), ite_eq_right (by simp [mkSP]), ite_eq_left rfl]
  refine ⟨fun k ↦ spRowEq_of_fox hSP _ rfl rfl rfl (fun _ ↦ rfl) ?_,
          fun k ↦ spRowEq_of_fox hSP _ rfl rfl rfl (fun _ ↦ rfl) ?_,
          fun k ↦ spRowEq_of_fox hSP _ rfl rfl rfl (fun _ ↦ rfl) ?_⟩
  · fin_cases k
    · exact ha false 0
    · exact hsub ((ha true 0).trans (hxv _ _ (by decide) (by decide) (by decide))) (ha false 1) (zero_sub _)
    · exact hsub ((ha true 1).trans (hxv _ _ (by decide) (by decide) (by decide))) (ha false 2) (zero_sub _)
    · exact (ha true 2).trans hxa
  · fin_cases k
    · exact hb false 0
    · exact hsub ((hb true 0).trans (hxv _ _ (by decide) (by decide) (by decide))) (hb false 1) (zero_sub _)
    · exact hsub ((hb true 1).trans (hxv _ _ (by decide) (by decide) (by decide))) (hb false 2) (zero_sub _)
    · exact (hb true 2).trans hxb
  · fin_cases k
    · exact hc false 0
    · exact hsub ((hc true 0).trans (hxv _ _ (by decide) (by decide) (by decide))) (hc false 1) (zero_sub _)
    · exact hsub ((hc true 1).trans (hxv _ _ (by decide) (by decide) (by decide))) (hc false 2) (zero_sub _)
    · exact hsub ((hc true 2).trans (hxv _ _ (by decide) (by decide) (by decide))) (hc false 3) (zero_sub _)
    · exact (hc true 3).trans hxc

private lemma spRowEq_mnR (hvR : ∀ l, isBasicSPLabel l = false → ∀ g, g.vert ≠ l.src → αRest l g = 0)
    (w : Fin 2) (isX : Bool) :
    SPRowEq hSP.hv hSP.basic (spAlphaBasic R D αRest) (.mnR w isX) := by
  intro g hg; obtain rfl := spIdx_eq_of_vert_4 hg
  rw [d_p1ArrowElem (.mnR w isX) rfl, spPiSum_0]
  have hfox0 : spProjFox R D σ hSP.hv (spAlphaBasic R D αRest) (p1LabelBoundary R (.mnR w isX)) (mkSP .e .e) = 0 := by
    have h : spProjFox R D σ hSP.hv (spAlphaBasic R D αRest)
        (p1ArrowElem R (.kron 0 isX) * p1ArrowElem R (.mn w)) (mkSP .e .e) = 0 := by
      rw [spProjFox_mul_deg0_left (p1ArrowElem_mem (.kron 0 isX)) (p1ArrowElem_mem (.mn w))
        (fun g' ↦ spProjFox_basic_ofLabel (hv := hSP.hv) (.kron 0 isX) rfl g'),
        spProjFox_basic_ofLabel (hv := hSP.hv) (.mn w) rfl]
      exact mul_zero _
    cases isX <;> exact h
  rw [hfox0, sub_zero]
  have hδ0 : ∀ g' : SPIdx, spAlphaBasic R D αRest (.mnR w isX) g' * (spData R D σ hSP.hv).δ g' (mkSP .e .e) = 0 :=
    fun g' ↦ by
      by_cases hg' : g'.vert = 4
      · obtain rfl := spIdx_eq_of_vert_4 hg'
        rw [sp_d_singleton R D σ hSP.hv (a := .e) (b := .e) rfl rfl (by simp [p1PredDelta]), mul_zero]
      · rw [(spAlphaBasic_spec (hv := hSP.hv) αRest (.mnR w isX) rfl g').1 hg', zero_mul]
  rw [Finset.sum_eq_zero fun g' _ ↦ hδ0 g', smul_zero, sub_zero]
  rcases (by decide : ∀ w : Fin 2, w = 0 ∨ w = 1) w with rfl | rfl <;> cases isX
  · -- `MR false`
    rw [spRho_pA_sToU (.mnR 0 false) rfl rfl, spRho_pA_sToU (.mnR 0 false) rfl rfl,
      spRho_pA_sToU (.mnR 0 false) rfl rfl]
    unfold succMR
    simp only [sVal_add, val_sSingle_spec R (a := .p0x) (b := .e) (HasSpec.ofLabel R (.mnR 0 false) rfl),
      val_sSingle_spec R (a := .p0r) (b := .e) (c0_aM R).spec.neg, mkSP, reduceCtorEq, and_false, false_and, and_self,
      ↓reduceIte, add_zero, zero_add, map_zero, map_neg, hSP.mR false, hSP.m, predMR, predM, mkP1Mat,
      pV_neg, pVal_neg, pVal_add, pV_zero, val_pSingle, mul_zero, zero_mul, ite_self,
      spAlphaBasic, vd_zero, spPiRaw, neg_neg]
    have e := VSpec.ofHS (HasSpec.ofLabel (withPin := true) R (.mnR 0 false) rfl)
    change 0 = eV R 0 * p1V R (aMR R false) * eV R 4 - p1V R (aMR R false) * eV R 4
    rw [show eV R 0 * p1V R (aMR R false) = p1V R (aMR R false) from e.left, sub_self]
  · -- `MR true`
    rw [spRho_single (.mnR 0 true) rfl (HasSpec.ofLabel R (.mnR 0 true) rfl) rfl,
      spRho_single (.mnR 0 true) rfl (HasSpec.ofLabel R (.mnR 0 true) rfl) rfl,
      spRho_single (.mnR 0 true) rfl (HasSpec.ofLabel R (.mnR 0 true) rfl) rfl]
    simp only [mkSP, Subtype.mk.injEq, Prod.mk.injEq, reduceCtorEq, false_and, and_self, ↓reduceIte, neg_zero, zero_add, mul_zero,
      add_zero, hSP.mR true, predMR, val_pSingle_spec R (a := .p0) (b := .e) D.inf.m.h₁_spec, spAlphaBasic, spPiRaw]
    change (vAlg R).d (-D.inf.m.h₀) = p1V R (xP R) * D.inf.m.h₁ - p1V R (aMR R true) * eV R 4
    have e : p1V R (aMR R true) * eV R 4 = p1V R (aMR R true) := (VSpec.ofHS (HasSpec.ofLabel R (.mnR 0 true) rfl)).right
    rw [vd_neg, D.inf.m.dh₀, e]; abel
  · -- `NR false`
    rw [spRho_single (.mnR 1 false) rfl (HasSpec.ofLabel R (.mnR 1 false) rfl) rfl,
      spRho_single (.mnR 1 false) rfl (HasSpec.ofLabel R (.mnR 1 false) rfl) rfl,
      spRho_single (.mnR 1 false) rfl (HasSpec.ofLabel R (.mnR 1 false) rfl) rfl]
    simp only [mkSP, Subtype.mk.injEq, Prod.mk.injEq, reduceCtorEq, false_and, and_self, ↓reduceIte, neg_zero, zero_add, mul_zero,
      hSP.nR false, predNR, val_pSingle_spec R (a := .p0) (b := .e) D.zero.n.h₁_spec, spAlphaBasic, spPiRaw]
    change (vAlg R).d (-D.zero.n.h₀) = p1V R (yP R) * D.zero.n.h₁ - p1V R (aNR R false) * eV R 4
    have e : p1V R (aNR R false) * eV R 4 = p1V R (aNR R false) := (VSpec.ofHS (HasSpec.ofLabel R (.mnR 1 false) rfl)).right
    rw [vd_neg, D.zero.n.dh₀, e]; abel
  · -- `NR true`
    rw [spRho_pA_sToU (.mnR 1 true) rfl rfl, spRho_pA_sToU (.mnR 1 true) rfl rfl,
      spRho_pA_sToU (.mnR 1 true) rfl rfl]
    unfold succNR
    simp only [sVal_add, val_sSingle_spec R (a := .p0y) (b := .e) (HasSpec.ofLabel R (.mnR 1 true) rfl),
      val_sSingle_spec R (a := .p0r) (b := .e) (c0_aN R).spec, mkSP, reduceCtorEq, and_false, false_and, and_self,
      ↓reduceIte, add_zero, zero_add, map_zero, hSP.nR true, hSP.n, predNR, predN, mkP1Mat,
      pV_neg, pVal_neg, pVal_add, pV_zero, val_pSingle, mul_zero, zero_mul, ite_self,
      spAlphaBasic, vd_zero, spPiRaw, neg_neg]
    have e := VSpec.ofHS (HasSpec.ofLabel (withPin := true) R (.mnR 1 true) rfl)
    change 0 = -(eV R 0 * -p1V R (aNR R true) * eV R 4) - p1V R (aNR R true) * eV R 4
    rw [mul_neg, neg_mul, neg_neg, show eV R 0 * p1V R (aNR R true) = p1V R (aNR R true) from e.left, sub_self]

private lemma spRowEq_qR_vzR (hvR : ∀ l, isBasicSPLabel l = false → ∀ g, g.vert ≠ l.src → αRest l g = 0) :
    (∀ (w : Fin 2) (k : Fin 2), SPRowEq hSP.hv hSP.basic (spAlphaBasic R D αRest) (.qR w k)) ∧
    (∀ (w : Fin 2) (k : Fin 3), SPRowEq hSP.hv hSP.basic (spAlphaBasic R D αRest) (.vzR w k)) := by
  have hgen : ∀ (l : P1Label) (hαl : ∀ g, spAlphaBasic R D αRest l g = 0) (l₀ l₁ : P1Label)
      (hl₀ : isBasicSPLabel l₀ = true) (hl₁ : isBasicSPLabel l₁ = true)
      (hα0 : ∀ g', spAlphaBasic R D αRest l₀ g' = 0) (hα1 : ∀ g', spAlphaBasic R D αRest l₁ g' = 0)
      (hd : (p1Alg R true).d (p1ArrowElem R l) = p1ArrowElem R l₀ * p1ArrowElem R (.kron 2 false) - p1ArrowElem R l₁ * p1ArrowElem R (.kron 2 true))
      (hl₀0 : l₀.deg = 0) (hl₁0 : l₁.deg = 0)
      (hL0 : p1V R (p1ArrowElem R l₀) * eV R 6 = p1V R (p1ArrowElem R l₀))
      (hL1 : p1V R (p1ArrowElem R l₁) * eV R 6 = p1V R (p1ArrowElem R l₁))
      (hLR : p1V R (p1ArrowElem R l) * eV R 7 = p1V R (p1ArrowElem R l))
      (hsrc : l.src = 7) (htgt : l.tgt = 5)
      (hR : ∀ g : SPIdx, g.vert = 7 →
        TwistEnd.val (spData R D σ hSP.hv) ((spRho R D σ hSP.hv).toAlgebraHom (p1ArrowElem R l)) (mkSP .h .h) g =
          if g = mkSP .q1r .q0x then -p1V R (p1ArrowElem R l₀)
          else if g = mkSP .q1r .q0y then -p1V R (p1ArrowElem R l₁)
          else if g = mkSP .q1r .q0r then -p1V R (p1ArrowElem R l) else 0),
      SPRowEq hSP.hv hSP.basic (spAlphaBasic R D αRest) l := by
    intro l hαl l₀ l₁ hl₀ hl₁ hα0 hα1 hd hl₀0 hl₁0 hL0 hL1 hLR hsrc htgt hR
    refine spRowEq_of_zero hαl fun g hg ↦ ?_
    rw [hsrc] at hg; rw [htgt, hsrc,
      spPiSum_single (spPiRaw_eq_single_5 (hv := hSP.hv) (hφ := hSP.basic)),
      hR g hg, hd, spProjFox_sub,
      spProjFox_mul_deg0_left (hl₀0 ▸ p1ArrowElem_mem l₀) (p1ArrowElem_mem (.kron 2 false))
        (fun g' ↦ by rw [spProjFox_basic_ofLabel (hv := hSP.hv) l₀ hl₀ g', hα0 g']),
      spProjFox_mul_deg0_left (hl₁0 ▸ p1ArrowElem_mem l₁) (p1ArrowElem_mem (.kron 2 true))
        (fun g' ↦ by rw [spProjFox_basic_ofLabel (hv := hSP.hv) l₁ hl₁ g', hα1 g']),
      spProjFox_basic_ofLabel (hv := hSP.hv) (.kron 2 false) rfl g,
      spProjFox_basic_ofLabel (hv := hSP.hv) (.kron 2 true) rfl g]
    rcases spIdx_cases_vert_7 hg with rfl | rfl | rfl | rfl | rfl
    · simp only [mkSP, spPiRaw, spAlphaBasic, Subtype.mk.injEq, Prod.mk.injEq, and_false, false_and, and_self, reduceCtorEq, ↓reduceIte, mul_zero, mul_neg, hL0]; abel
    · simp only [mkSP, spPiRaw, spAlphaBasic, Subtype.mk.injEq, Prod.mk.injEq, and_false, false_and, and_self, reduceCtorEq, ↓reduceIte, mul_zero, hL1]; abel
    · simp only [mkSP, spPiRaw, spAlphaBasic, Subtype.mk.injEq, Prod.mk.injEq, and_false, false_and, and_self, reduceCtorEq, ↓reduceIte, mul_zero, mul_neg, hLR]; abel
    · simp [mkSP, spPiRaw, spAlphaBasic]
    · simp [mkSP, spPiRaw, spAlphaBasic]
  have hmkQ_val : ∀ (f : PredQIdx → (vAlg R).A)
      (hf : VSpec R 5 6 0 (f .q0x) ∧ VSpec R 5 6 0 (f .q0y) ∧ VSpec R 5 7 (-1) (f .q0r))
      (b : PredIdx),
      pVal R (D := D) (mkQMat R D f) .h b =
        if b = .q0x then f .q0x else if b = .q0y then f .q0y else if b = .q0r then -f .q0r else 0 :=
    fun f hf b ↦ by
      unfold mkQMat
      simp only [pVal_add, val_pSingle_spec R (a := .h) (b := .q0x) hf.1, val_pSingle_spec R (a := .h) (b := .q0y) hf.2.1,
        val_pSingle_spec R (a := .h) (b := .q0r) hf.2.2.neg,
        true_and]
      cases b <;> simp
  refine ⟨fun w k ↦ ?_, fun w k ↦ ?_⟩
  · fin_cases w
    · refine hgen (.qR 0 k) (fun _ ↦ rfl) (.q 0 k.castSucc) (.q 0 k.succ) rfl rfl (fun _ ↦ rfl) (fun _ ↦ rfl)
        (by rw [d_p1ArrowElem (.qR 0 k) rfl]; fin_cases k <;> rfl) rfl rfl
        (VSpec.ofC0 (c0_aq0 R k.castSucc)).right (VSpec.ofC0 (c0_aq0 R k.succ)).right
        (VSpec.ofHS (HasSpec.ofLabel R (.qR 0 k) rfl)).right rfl rfl (fun g hg ↦ ?_)
      rw [spRho_pA_sToU (.qR 0 k) rfl rfl]
      unfold succQ0R
      simp only [sVal_add, val_sSingle_spec R (a := .h) (b := .q1r) (c0_aq0 R k.succ).spec.neg,
        val_sSingle_spec R (a := .h) (b := .q1y) (HasSpec.ofLabel R (.qR 0 k) rfl), mkSP, true_and]
      rcases spIdx_cases_vert_7 hg with rfl | rfl | rfl | rfl | rfl
      · simp only [mkSP, Subtype.mk.injEq, Prod.mk.injEq, reduceCtorEq, ↓reduceIte, add_zero, map_neg, hSP.basic.q0, predQ0Mat,
          pV_neg, hmkQ_val _ (predQ0_spec R D.zero k.succ)]; fin_cases k <;> rfl
      · simp only [mkSP, Subtype.mk.injEq, Prod.mk.injEq, reduceCtorEq, ↓reduceIte, add_zero, map_neg, hSP.basic.q0, predQ0Mat,
          pV_neg, hmkQ_val _ (predQ0_spec R D.zero k.succ)]; fin_cases k <;> rfl
      · simp only [mkSP, Subtype.mk.injEq, Prod.mk.injEq, reduceCtorEq, ↓reduceIte, add_zero, map_neg, hSP.basic.q0, predQ0Mat,
          pV_neg, hmkQ_val _ (predQ0_spec R D.zero k.succ)]; fin_cases k <;> simp [predQ0, predQ1, predV, predZ] <;> rfl
      · simp [mkSP, pV_zero]
      · simp only [mkSP, Subtype.mk.injEq, Prod.mk.injEq, reduceCtorEq, ↓reduceIte, zero_add, hSP.basic.qR 0 k]; rfl
    · refine hgen (.qR 1 k) (fun _ ↦ rfl) (.q 1 k.castSucc) (.q 1 k.succ) rfl rfl (fun _ ↦ rfl) (fun _ ↦ rfl)
        (by rw [d_p1ArrowElem (.qR 1 k) rfl]; fin_cases k <;> rfl) rfl rfl
        (VSpec.ofC0 (c0_aq1 R k.castSucc)).right (VSpec.ofC0 (c0_aq1 R k.succ)).right
        (VSpec.ofHS (HasSpec.ofLabel R (.qR 1 k) rfl)).right rfl rfl (fun g hg ↦ ?_)
      rw [spRho_pA_sToU (.qR 1 k) rfl rfl]
      unfold succQ1R
      simp only [sVal_add, val_sSingle_spec R (a := .h) (b := .q1r) (c0_aq1 R k.castSucc).spec.neg,
        val_sSingle_spec R (a := .h) (b := .q1x) (HasSpec.ofLabel R (.qR 1 k) rfl), mkSP, true_and]
      rcases spIdx_cases_vert_7 hg with rfl | rfl | rfl | rfl | rfl
      · simp only [mkSP, Subtype.mk.injEq, Prod.mk.injEq, reduceCtorEq, ↓reduceIte, add_zero, map_neg, hSP.basic.q1, predQ1Mat,
          pV_neg, hmkQ_val _ (predQ1_spec R D.inf k.castSucc)]; fin_cases k <;> rfl
      · simp only [mkSP, Subtype.mk.injEq, Prod.mk.injEq, reduceCtorEq, ↓reduceIte, add_zero, map_neg, hSP.basic.q1, predQ1Mat,
          pV_neg, hmkQ_val _ (predQ1_spec R D.inf k.castSucc)]; fin_cases k <;> rfl
      · simp only [mkSP, Subtype.mk.injEq, Prod.mk.injEq, reduceCtorEq, ↓reduceIte, add_zero, map_neg, hSP.basic.q1, predQ1Mat,
          pV_neg, hmkQ_val _ (predQ1_spec R D.inf k.castSucc)]; fin_cases k <;> simp [predQ0, predQ1, predV, predZ] <;> rfl
      · simp only [mkSP, Subtype.mk.injEq, Prod.mk.injEq, reduceCtorEq, ↓reduceIte, zero_add, hSP.basic.qR 1 k]; rfl
      · simp [mkSP, pV_zero]
  · fin_cases w
    · refine hgen (.vzR 0 k) (fun _ ↦ rfl) (.vz 0 k.castSucc) (.vz 0 k.succ) rfl rfl (fun _ ↦ rfl) (fun _ ↦ rfl)
        (by rw [d_p1ArrowElem (.vzR 0 k) rfl]; fin_cases k <;> rfl) rfl rfl
        (VSpec.ofC0 (c0_aV R k.castSucc)).right (VSpec.ofC0 (c0_aV R k.succ)).right
        (VSpec.ofHS (HasSpec.ofLabel R (.vzR 0 k) rfl)).right rfl rfl (fun g hg ↦ ?_)
      rw [spRho_pA_sToU (.vzR 0 k) rfl rfl]
      unfold succVR
      simp only [sVal_add, val_sSingle_spec R (a := .h) (b := .q1r) (c0_aV R k.succ).spec.neg,
        val_sSingle_spec R (a := .h) (b := .q1y) (HasSpec.ofLabel R (.vzR 0 k) rfl), mkSP, true_and]
      rcases spIdx_cases_vert_7 hg with rfl | rfl | rfl | rfl | rfl
      · simp only [mkSP, Subtype.mk.injEq, Prod.mk.injEq, reduceCtorEq, ↓reduceIte, add_zero, map_neg, hSP.basic.v, predVMat,
          pV_neg, hmkQ_val _ (predV_spec R D.zero k.succ)]; fin_cases k <;> rfl
      · simp only [mkSP, Subtype.mk.injEq, Prod.mk.injEq, reduceCtorEq, ↓reduceIte, add_zero, map_neg, hSP.basic.v, predVMat,
          pV_neg, hmkQ_val _ (predV_spec R D.zero k.succ)]; fin_cases k <;> rfl
      · simp only [mkSP, Subtype.mk.injEq, Prod.mk.injEq, reduceCtorEq, ↓reduceIte, add_zero, map_neg, hSP.basic.v, predVMat,
          pV_neg, hmkQ_val _ (predV_spec R D.zero k.succ)]; fin_cases k <;> simp [predQ0, predQ1, predV, predZ] <;> rfl
      · simp [mkSP, pV_zero]
      · simp only [mkSP, Subtype.mk.injEq, Prod.mk.injEq, reduceCtorEq, ↓reduceIte, zero_add, hSP.basic.vzR 0 k]; rfl
    · refine hgen (.vzR 1 k) (fun _ ↦ rfl) (.vz 1 k.castSucc) (.vz 1 k.succ) rfl rfl (fun _ ↦ rfl) (fun _ ↦ rfl)
        (by rw [d_p1ArrowElem (.vzR 1 k) rfl]; fin_cases k <;> rfl) rfl rfl
        (VSpec.ofC0 (c0_aZ R k.castSucc)).right (VSpec.ofC0 (c0_aZ R k.succ)).right
        (VSpec.ofHS (HasSpec.ofLabel R (.vzR 1 k) rfl)).right rfl rfl (fun g hg ↦ ?_)
      rw [spRho_pA_sToU (.vzR 1 k) rfl rfl]
      unfold succZR
      simp only [sVal_add, val_sSingle_spec R (a := .h) (b := .q1r) (c0_aZ R k.castSucc).spec.neg,
        val_sSingle_spec R (a := .h) (b := .q1x) (HasSpec.ofLabel R (.vzR 1 k) rfl), mkSP, true_and]
      rcases spIdx_cases_vert_7 hg with rfl | rfl | rfl | rfl | rfl
      · simp only [mkSP, Subtype.mk.injEq, Prod.mk.injEq, reduceCtorEq, ↓reduceIte, add_zero, map_neg, hSP.basic.z, predZMat,
          pV_neg, hmkQ_val _ (predZ_spec R D.inf k.castSucc)]; fin_cases k <;> rfl
      · simp only [mkSP, Subtype.mk.injEq, Prod.mk.injEq, reduceCtorEq, ↓reduceIte, add_zero, map_neg, hSP.basic.z, predZMat,
          pV_neg, hmkQ_val _ (predZ_spec R D.inf k.castSucc)]; fin_cases k <;> rfl
      · simp only [mkSP, Subtype.mk.injEq, Prod.mk.injEq, reduceCtorEq, ↓reduceIte, add_zero, map_neg, hSP.basic.z, predZMat,
          pV_neg, hmkQ_val _ (predZ_spec R D.inf k.castSucc)]; fin_cases k <;> simp [predQ0, predQ1, predV, predZ] <;> rfl
      · simp only [mkSP, Subtype.mk.injEq, Prod.mk.injEq, reduceCtorEq, ↓reduceIte, zero_add, hSP.basic.vzR 1 k]; rfl
      · simp [mkSP, pV_zero]

private lemma fox_add (α : P1Label → SPIdx → (vAlg R).A) (hv : spDiagHyp R D σ) (x y : pathAlgebra R (P1V true)) (g : SPIdx) :
    spProjFox R D σ hv α (x + y) g = spProjFox R D σ hv α x g + spProjFox R D σ hv α y g := spProjFox_add R D σ hv α x y g
private lemma fox_sub (α : P1Label → SPIdx → (vAlg R).A) (hv : spDiagHyp R D σ) (x y : pathAlgebra R (P1V true)) (g : SPIdx) :
    spProjFox R D σ hv α (x - y) g = spProjFox R D σ hv α x g - spProjFox R D σ hv α y g := spProjFox_sub R D σ hv α x y g
private lemma fox_neg (α : P1Label → SPIdx → (vAlg R).A) (hv : spDiagHyp R D σ) (x : pathAlgebra R (P1V true)) (g : SPIdx) :
    spProjFox R D σ hv α (-x) g = -spProjFox R D σ hv α x g := spProjFox_neg R D σ hv α x g

private lemma spRowEq_rel2 (hvR : ∀ l, isBasicSPLabel l = false → ∀ g, g.vert ≠ l.src → αRest l g = 0) :
    SPRowEq hSP.hv hSP.basic (spAlphaBasic R D αRest) .rel2 :=
  spRowEq_of_zero (fun _ ↦ rfl) fun g hg ↦ by
    obtain rfl := spIdx_eq_of_vert_6 hg
    have htrip : ∀ (l₁ l₂ l₃ : P1Label) (h1 : isBasicSPLabel l₁ = true) (h2 : isBasicSPLabel l₂ = true)
        (h3 : isBasicSPLabel l₃ = true) (d1 : l₁.deg = 0) (d2 : l₂.deg = 0) (d3 : l₃.deg = 0)
        (z1 : ∀ x, spAlphaBasic R D αRest l₁ x = 0) (z2 : ∀ x, spAlphaBasic R D αRest l₂ x = 0)
        (z3 : ∀ x, spAlphaBasic R D αRest l₃ x = 0),
        spProjFox R D σ hSP.hv (spAlphaBasic R D αRest)
          (p1ArrowElem R l₁ * p1ArrowElem R l₂ * p1ArrowElem R l₃) (mkSP .q0 .q1) = 0 := by
      intro l₁ l₂ l₃ h1 h2 h3 d1 d2 d3 z1 z2 z3
      have hm12 : p1ArrowElem R l₁ * p1ArrowElem R l₂ ∈ (p1Alg R true).grading 0 := by
        exact gmul (p := 0) (q := 0) rfl (d1 ▸ p1ArrowElem_mem l₁) (d2 ▸ p1ArrowElem_mem l₂)
      rw [spProjFox_mul_deg0_left hm12 (d3 ▸ p1ArrowElem_mem l₃) (fun x ↦ by
          rw [spProjFox_mul_deg0_left (d1 ▸ p1ArrowElem_mem l₁) (d2 ▸ p1ArrowElem_mem l₂)
            (fun y ↦ by rw [spProjFox_basic_ofLabel (hv := hSP.hv) l₁ h1 y, z1 y]),
            spProjFox_basic_ofLabel (hv := hSP.hv) l₂ h2 x, z2 x, mul_zero]),
        spProjFox_basic_ofLabel (hv := hSP.hv) l₃ h3 _, z3 _, mul_zero]
    have htA : ∀ k, spProjFox R D σ hSP.hv (spAlphaBasic R D αRest) (aa R k * at_ R * aq0 R k) (mkSP .q0 .q1) = 0 :=
      fun k ↦ htrip (.abv 0 k) .t (.q 0 k) rfl rfl rfl rfl rfl rfl (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    have htB : ∀ k, spProjFox R D σ hSP.hv (spAlphaBasic R D αRest) (ab R k * at_ R * aq1 R k) (mkSP .q0 .q1) = 0 :=
      fun k ↦ htrip (.abv 1 k) .t (.q 1 k) rfl rfl rfl rfl rfl rfl (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    have htC : ∀ k, spProjFox R D σ hSP.hv (spAlphaBasic R D αRest) (ac R k * at_ R * aV R k) (mkSP .q0 .q1) = 0 :=
      fun k ↦ htrip (.c k) .t (.vz 0 k) rfl rfl rfl rfl rfl rfl (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    rw [d_p1ArrowElem .rel2 rfl]
    simp only [p1LabelBoundary, dot3, dot4, fox_add, fox_sub,
      htA, htB, htC,
      add_zero, sub_zero]
    rw [Finset.sum_eq_single (mkSP .r1q .q1) (fun g' _ hg' ↦ by
      rw [spRho_single .rel2 rfl (hs_eP1 R 7) rfl]
      by_cases h1 : g'.1.1 = .r1q
      · rcases g' with ⟨⟨a, b⟩, hab⟩; dsimp only at h1; subst h1
        cases b <;> try (simp [SuccIdx.base, PredIdx.vert] at hab; done)
        exact absurd rfl hg'
      · simp [h1]) (by simp),
      spRho_single .rel2 rfl (hs_eP1 R 7) rfl, spPhi_eP1 hSP.hv 7, val_pIdem]
    simp only [mkSP, and_self, ↓reduceIte, PredIdx.vert, PredIdx.base]
    change p1V R (ar2 R) * eV R 6 - p1V R (ar2 R) * eV R 6 = 0
    exact sub_self _

private lemma spRowEq_rel2S (hvR : ∀ l, isBasicSPLabel l = false → ∀ g, g.vert ≠ l.src → αRest l g = 0) :
    SPRowEq hSP.hv hSP.basic (spAlphaBasic R D αRest) .rel2S :=
  spRowEq_of_zero (fun _ ↦ rfl) fun g hg ↦ by
    have hα := fun l hl g' ↦ spProjFox_basic_ofLabel (αRest := αRest) (hv := hSP.hv) l hl g'
    -- `spProjFox α (x * q) g` when `deg x = -1`, `spProjFox α x = 0`, and `q ∈ {xQ, yQ}`.
    have ht0 : p1ArrowElem R .t ∈ (p1Alg R true).grading 0 := p1ArrowElem_mem .t
    have hαt : ∀ x, spAlphaBasic R D αRest .t x = 0 := fun _ ↦ rfl
    have hx0 : p1ArrowElem R (.kron 1 true) ∈ (p1Alg R true).grading 0 := p1ArrowElem_mem (.kron 1 true)
    have h2m : p1ArrowElem R .rel2 ∈ (p1Alg R true).grading (-1) := p1ArrowElem_mem .rel2
    have hm1Q : ∀ (l₁ l₂ : P1Label) (h1 : isBasicSPLabel l₁ = true) (h2 : isBasicSPLabel l₂ = true)
        (d1 : l₁.deg = -1) (d2 : l₂.deg = 0)
        (z1 : ∀ x, spAlphaBasic R D αRest l₁ x = 0) (z2 : ∀ x, spAlphaBasic R D αRest l₂ x = 0)
        (isX : Bool) (g : SPIdx),
        spProjFox R D σ hSP.hv (spAlphaBasic R D αRest)
          (p1ArrowElem R l₁ * p1ArrowElem R .t * p1ArrowElem R l₂ * p1ArrowElem R (.kron 2 isX)) g =
          -(p1V R (p1ArrowElem R l₁) * p1V R (p1ArrowElem R .t) * p1V R (p1ArrowElem R l₂) *
            spAlphaBasic R D αRest (.kron 2 isX) g) := by
      intro l₁ l₂ h1 h2 d1 d2 z1 z2 isX g'
      have hm1 : p1ArrowElem R l₁ * p1ArrowElem R .t ∈ (p1Alg R true).grading (-1) := by
        exact gmul (p := -1) (q := 0) rfl (d1 ▸ p1ArrowElem_mem l₁) ht0
      have hm2 : p1ArrowElem R l₁ * p1ArrowElem R .t * p1ArrowElem R l₂ ∈ (p1Alg R true).grading (-1) := by
        exact gmul (p := -1) (q := 0) rfl hm1 (d2 ▸ p1ArrowElem_mem l₂)
      have hf1 : ∀ x, spProjFox R D σ hSP.hv (spAlphaBasic R D αRest) (p1ArrowElem R l₁ * p1ArrowElem R .t) x = 0 := fun x ↦ by
        rw [spProjFox_mul R D σ hSP.hv _ (d1 ▸ p1ArrowElem_mem l₁) ht0]
        simp [hα l₁ h1, z1, hα .t rfl, hαt]
      have hf2 : ∀ x, spProjFox R D σ hSP.hv (spAlphaBasic R D αRest) (p1ArrowElem R l₁ * p1ArrowElem R .t * p1ArrowElem R l₂) x = 0 := fun x ↦ by
        rw [spProjFox_mul R D σ hSP.hv _ hm1 (d2 ▸ p1ArrowElem_mem l₂)]
        simp [hf1, hα l₂ h2, z2]
      rw [spProjFox_mul R D σ hSP.hv _ hm2 (p1ArrowElem_mem (.kron 2 isX))]
      simp only [hf2, zero_mul, Finset.sum_const_zero, zero_add,
        show ((-1 : ℤ).negOnePow : ℤ) = -1 from rfl, neg_one_zsmul,
        hα (.kron 2 isX) (by cases isX <;> rfl)]
      exact congrArg (fun t ↦ -(t * _)) ((p1V_mulA _ _).trans (congrArg (· * _) (p1V_mulA _ _)))
    -- `spProjFox α (xR * φ * t * ψR) g = 0` for `φ ∈ {a 0/1, b 0/1, c 0/1/2}` (since `α xR` vanishes on those).
    have hxt : ∀ (φ ψR : P1Label) (hφl : isBasicSPLabel φ = true) (hψl : isBasicSPLabel ψR = true)
        (dφ : φ.deg = 0) (dψ : ψR.deg = -1)
        (zφ : ∀ x, spAlphaBasic R D αRest φ x = 0) (zψ : ∀ x, spAlphaBasic R D αRest ψR x = 0)
        (hzero : ∀ g' : SPIdx, spAlphaBasic R D αRest (.kron 1 true) g' *
          TwistEnd.val (spData R D σ hSP.hv) ((spRho R D σ hSP.hv).toAlgebraHom (p1ArrowElem R φ * p1ArrowElem R .t * p1ArrowElem R ψR)) g' g = 0),
        spProjFox R D σ hSP.hv (spAlphaBasic R D αRest)
          (p1ArrowElem R (.kron 1 true) * p1ArrowElem R φ * p1ArrowElem R .t * p1ArrowElem R ψR) g = 0 := by
      intro φ ψR hφl hψl dφ dψ zφ zψ hzero
      have heq : p1ArrowElem R (.kron 1 true) * p1ArrowElem R φ * p1ArrowElem R .t * p1ArrowElem R ψR =
          p1ArrowElem R (.kron 1 true) * (p1ArrowElem R φ * p1ArrowElem R .t * p1ArrowElem R ψR) := by simp only [mul_assoc]
      have hm1 : p1ArrowElem R φ * p1ArrowElem R .t ∈ (p1Alg R true).grading 0 := by
        exact gmul (p := 0) (q := 0) rfl (dφ ▸ p1ArrowElem_mem φ) ht0
      have hm2 : p1ArrowElem R φ * p1ArrowElem R .t * p1ArrowElem R ψR ∈ (p1Alg R true).grading (-1) := by
        exact gmul (p := 0) (q := -1) rfl hm1 (dψ ▸ p1ArrowElem_mem ψR)
      rw [heq, spProjFox_mul_zero_right hx0 hm2 (by
        rw [spProjFox_mul_deg0_left hm1 (dψ ▸ p1ArrowElem_mem ψR) (fun x ↦ by
            rw [spProjFox_mul_deg0_left (dφ ▸ p1ArrowElem_mem φ) ht0
              (fun y ↦ by rw [hα φ hφl y, zφ y]), hα .t rfl x, hαt, mul_zero]),
          hα ψR hψl g, zψ g, mul_zero])]
      exact Finset.sum_eq_zero fun g' _ ↦ by
        rw [hα (.kron 1 true) rfl g', hzero g']
    have hxt_zero : ∀ (φ ψR : P1Label) (hφl : isBasicSPLabel φ = true) (hψl : isBasicSPLabel ψR = true)
        (dφ : φ.deg = 0) (dψ : ψR.deg = -1)
        (zφ : ∀ x, spAlphaBasic R D αRest φ x = 0) (zψ : ∀ x, spAlphaBasic R D αRest ψR x = 0)
        (hρφ : ∀ g' g₂ : SPIdx, (g' = mkSP (.r1a 2) .e ∨ g' = mkSP (.r1b 2) .e ∨ g' = mkSP (.r1c 3) .e) →
          TwistEnd.val (spData R D σ hSP.hv) ((spRho R D σ hSP.hv).toAlgebraHom (p1ArrowElem R φ)) g' g₂ = 0),
        spProjFox R D σ hSP.hv (spAlphaBasic R D αRest)
          (p1ArrowElem R (.kron 1 true) * p1ArrowElem R φ * p1ArrowElem R .t * p1ArrowElem R ψR) g = 0 := by
      intro φ ψR hφl hψl dφ dψ zφ zψ hρφ
      refine hxt φ ψR hφl hψl dφ dψ zφ zψ fun g' ↦ ?_
      by_cases hg' : g' = mkSP (.r1a 2) .e ∨ g' = mkSP (.r1b 2) .e ∨ g' = mkSP (.r1c 3) .e
      · have hval : ∀ (M N : (TwistEnd.dga (spData R D σ hSP.hv)).A) (a b : SPIdx),
            TwistEnd.val (spData R D σ hSP.hv) (M * N) a b =
              ∑ c, TwistEnd.val (spData R D σ hSP.hv) M a c * TwistEnd.val (spData R D σ hSP.hv) N c b := fun _ _ _ _ ↦ rfl
        rw [map_mul, map_mul]
        refine mul_eq_zero_of_right _ ?_
        rw [hval]
        refine Finset.sum_eq_zero fun g₁ _ ↦ ?_
        rw [hval]
        refine mul_eq_zero_of_left (Finset.sum_eq_zero fun g₂ _ ↦ ?_) _
        rw [hρφ g' g₂ hg', zero_mul]
      · push_neg at hg'
        change (if g' = mkSP (.r1a 2) .e then -p1V R (aaR R 3) else if g' = mkSP (.r1b 2) .e then -p1V R (abR R 3)
          else if g' = mkSP (.r1c 3) .e then -p1V R (acR R 4) else 0) * _ = 0
        simp [hg'.1, hg'.2.1, hg'.2.2]
    have hρa_ne : ∀ (k : Fin 2) (g' g₂ : SPIdx),
        (g' = mkSP (.r1a 2) .e ∨ g' = mkSP (.r1b 2) .e ∨ g' = mkSP (.r1c 3) .e) →
        TwistEnd.val (spData R D σ hSP.hv) ((spRho R D σ hSP.hv).toAlgebraHom (p1ArrowElem R (.abv 0 k.castSucc))) g' g₂ = 0 := by
      intro k g' g₂ hg'; rw [spRho_single (.abv 0 k.castSucc) rfl (hs_eP1 R 4) rfl]
      rcases hg' with rfl | rfl | rfl
      · fin_cases k <;> simp [mkSP]
      · simp [mkSP]
      · simp [mkSP]
    have hρb_ne : ∀ (k : Fin 2) (g' g₂ : SPIdx),
        (g' = mkSP (.r1a 2) .e ∨ g' = mkSP (.r1b 2) .e ∨ g' = mkSP (.r1c 3) .e) →
        TwistEnd.val (spData R D σ hSP.hv) ((spRho R D σ hSP.hv).toAlgebraHom (p1ArrowElem R (.abv 1 k.castSucc))) g' g₂ = 0 := by
      intro k g' g₂ hg'; rw [spRho_single (.abv 1 k.castSucc) rfl (hs_eP1 R 4) rfl]
      rcases hg' with rfl | rfl | rfl
      · simp [mkSP]
      · fin_cases k <;> simp [mkSP]
      · simp [mkSP]
    have hρc_ne : ∀ (k : Fin 3) (g' g₂ : SPIdx),
        (g' = mkSP (.r1a 2) .e ∨ g' = mkSP (.r1b 2) .e ∨ g' = mkSP (.r1c 3) .e) →
        TwistEnd.val (spData R D σ hSP.hv) ((spRho R D σ hSP.hv).toAlgebraHom (p1ArrowElem R (.c k.castSucc))) g' g₂ = 0 := by
      intro k g' g₂ hg'; rw [spRho_single (.c k.castSucc) rfl (hs_eP1 R 4) rfl]
      rcases hg' with rfl | rfl | rfl
      · simp [mkSP]
      · simp [mkSP]
      · fin_cases k <;> simp [mkSP]
    have hkr2Q : ∀ (isXR isXQ : Bool),
        spProjFox R D σ hSP.hv (spAlphaBasic R D αRest)
          (p1ArrowElem R (.kron 1 isXR) * p1ArrowElem R .rel2 * p1ArrowElem R (.kron 2 isXQ)) g =
          -(p1V R (p1ArrowElem R (.kron 1 isXR)) * p1V R (p1ArrowElem R .rel2) * spAlphaBasic R D αRest (.kron 2 isXQ) g) := by
      intro isXR isXQ
      have hm : p1ArrowElem R (.kron 1 isXR) * p1ArrowElem R .rel2 ∈ (p1Alg R true).grading (-1) := by
        exact gmul (p := 0) (q := -1) rfl (p1ArrowElem_mem (.kron 1 isXR)) h2m
      have hf1 : ∀ x, spProjFox R D σ hSP.hv (spAlphaBasic R D αRest) (p1ArrowElem R (.kron 1 isXR) * p1ArrowElem R .rel2) x = 0 := fun x ↦ by
        rw [spProjFox_mul_zero_right (p1ArrowElem_mem (.kron 1 isXR)) h2m (hα .rel2 rfl x)]
        refine Finset.sum_eq_zero fun g' _ ↦ ?_
        rw [hα (.kron 1 isXR) (by cases isXR <;> rfl) g', spRho_single .rel2 rfl (hs_eP1 R 7) rfl]
        split_ifs with h
        · obtain ⟨h, -⟩ := h; rcases g' with ⟨⟨a, b⟩, hab⟩; dsimp only at h; subst h
          cases b <;> try (simp [SuccIdx.base, PredIdx.vert] at hab; done)
          cases isXR <;> simp [spAlphaBasic, mkSP]
        · exact mul_zero _
      rw [spProjFox_mul R D σ hSP.hv _ hm (p1ArrowElem_mem (.kron 2 isXQ))]
      simp only [hf1, zero_mul, Finset.sum_const_zero, zero_add,
        show ((-1 : ℤ).negOnePow : ℤ) = -1 from rfl, neg_one_zsmul,
        hα (.kron 2 isXQ) (by cases isXQ <;> rfl)]
      exact congrArg (fun t ↦ -(t * _)) (p1V_mulA _ _)
    have hL : ∑ g' : SPIdx, spPiRaw R D H σ hSP.hv hSP.basic 2 g' *
        TwistEnd.val (spData R D σ hSP.hv) ((spRho R D σ hSP.hv).toAlgebraHom (p1ArrowElem R .rel2S)) g' g =
        if g = mkSP .q1r .q0x then -p1V R (spPi2Raw R .qx)
        else if g = mkSP .q1r .q0y then -p1V R (spPi2Raw R .qy)
        else if g = mkSP .q1r .q0r then -p1V R (spPi2Raw R .qr) else 0 := by
      have hrho : ∀ g' : SPIdx, TwistEnd.val (spData R D σ hSP.hv) ((spRho R D σ hSP.hv).toAlgebraHom (p1ArrowElem R .rel2S)) g' g =
          if g'.1.1 = .r0q ∧ g.1.1 = .q1r ∧ g'.1.2 = g.1.2 ∧ g'.1.2.vert = 6 then -eV R g'.1.2.base else 0 := fun g' ↦ by
        rw [spRho_single .rel2S rfl (hs_eP1 R 6).neg rfl, map_neg, spPhi_eP1 hSP.hv 6, pVal_neg, val_pIdem]
        by_cases hA : g'.1.1 = .r0q ∧ g.1.1 = .q1r
        · rw [ite_eq_left hA]
          by_cases hB : g'.1.2 = g.1.2 ∧ g'.1.2.vert = 6
          · rw [ite_eq_left hB, ite_eq_left ⟨hA.1, hA.2, hB.1, hB.2⟩]
          · rw [ite_eq_right hB, neg_zero, ite_eq_right (fun h ↦ hB ⟨h.2.2.1, h.2.2.2⟩)]
        · rw [ite_eq_right hA, ite_eq_right (fun h ↦ hA ⟨h.1, h.2.1⟩)]
      simp_rw [hrho]
      rcases spIdx_cases_vert_7 hg with rfl | rfl | rfl | rfl | rfl
      · rw [Finset.sum_eq_single (mkSP .r0q .q0x) (fun g' _ hg' ↦ by
          by_cases h : g'.1.1 = .r0q ∧ g'.1.2 = .q0x
          · exact absurd (Subtype.ext (Prod.ext h.1 h.2)) hg'
          · rw [ite_eq_right (fun hc ↦ h ⟨hc.1, hc.2.2.1⟩), mul_zero]) (by simp)]
        simp only [mkSP, and_self, ↓reduceIte, PredIdx.vert, PredIdx.base, mul_neg]
        change -(p1V R (spPi2Raw R .qx) * eV R 6) = -p1V R (spPi2Raw R .qx)
        rw [show p1V R (spPi2Raw R .qx) * eV R 6 = p1V R (spPi2Raw R .qx) from (VSpec.ofHS (spPi2Raw_spec R .qx)).right]
      · rw [Finset.sum_eq_single (mkSP .r0q .q0y) (fun g' _ hg' ↦ by
          by_cases h : g'.1.1 = .r0q ∧ g'.1.2 = .q0y
          · exact absurd (Subtype.ext (Prod.ext h.1 h.2)) hg'
          · rw [ite_eq_right (fun hc ↦ h ⟨hc.1, hc.2.2.1⟩), mul_zero]) (by simp)]
        simp only [mkSP, and_self, reduceCtorEq, ↓reduceIte, PredIdx.vert, PredIdx.base, mul_neg]
        change -(p1V R (spPi2Raw R .qy) * eV R 6) = -p1V R (spPi2Raw R .qy)
        rw [show p1V R (spPi2Raw R .qy) * eV R 6 = p1V R (spPi2Raw R .qy) from (VSpec.ofHS (spPi2Raw_spec R .qy)).right]
      · rw [Finset.sum_eq_single (mkSP .r0q .q0r) (fun g' _ hg' ↦ by
          by_cases h : g'.1.1 = .r0q ∧ g'.1.2 = .q0r
          · exact absurd (Subtype.ext (Prod.ext h.1 h.2)) hg'
          · rw [ite_eq_right (fun hc ↦ h ⟨hc.1, hc.2.2.1⟩), mul_zero]) (by simp)]
        simp only [mkSP, and_self, reduceCtorEq, ↓reduceIte, PredIdx.vert, PredIdx.base, mul_neg]
        change -(p1V R (spPi2Raw R .qr) * eV R 7) = -p1V R (spPi2Raw R .qr)
        rw [show p1V R (spPi2Raw R .qr) * eV R 7 = p1V R (spPi2Raw R .qr) from (VSpec.ofHS (spPi2Raw_spec R .qr)).right]
      · exact Finset.sum_eq_zero fun g' _ ↦ by simp [mkSP]
      · exact Finset.sum_eq_zero fun g' _ ↦ by simp [mkSP]
    rw [hL, d_p1ArrowElem .rel2S rfl]
    have hmA : ∀ (k : Fin 4) (m : Fin 3) (isX : Bool), spProjFox R D σ hSP.hv (spAlphaBasic R D αRest) (aaR R k * at_ R * aq0 R m * pA R (.kron 2 isX) rfl) g =
        -(p1V R (aaR R k) * p1V R (at_ R) * p1V R (aq0 R m) * spAlphaBasic R D αRest (.kron 2 isX) g) :=
      fun k m isX ↦ hm1Q (.abvR 0 k) (.q 0 m) rfl rfl rfl rfl (fun _ ↦ rfl) (fun _ ↦ rfl) isX g
    have hmB : ∀ (k : Fin 4) (m : Fin 3) (isX : Bool), spProjFox R D σ hSP.hv (spAlphaBasic R D αRest) (abR R k * at_ R * aq1 R m * pA R (.kron 2 isX) rfl) g =
        -(p1V R (abR R k) * p1V R (at_ R) * p1V R (aq1 R m) * spAlphaBasic R D αRest (.kron 2 isX) g) :=
      fun k m isX ↦ hm1Q (.abvR 1 k) (.q 1 m) rfl rfl rfl rfl (fun _ ↦ rfl) (fun _ ↦ rfl) isX g
    have hmC : ∀ (k : Fin 5) (m : Fin 4) (isX : Bool), spProjFox R D σ hSP.hv (spAlphaBasic R D αRest) (acR R k * at_ R * aV R m * pA R (.kron 2 isX) rfl) g =
        -(p1V R (acR R k) * p1V R (at_ R) * p1V R (aV R m) * spAlphaBasic R D αRest (.kron 2 isX) g) :=
      fun k m isX ↦ hm1Q (.cR k) (.vz 0 m) rfl rfl rfl rfl (fun _ ↦ rfl) (fun _ ↦ rfl) isX g
    have hk2 : ∀ isXR isXQ : Bool, spProjFox R D σ hSP.hv (spAlphaBasic R D αRest) (pA R (.kron 1 isXR) rfl * ar2 R * pA R (.kron 2 isXQ) rfl) g =
        -(p1V R (pA R (.kron 1 isXR) rfl) * p1V R (ar2 R) * spAlphaBasic R D αRest (.kron 2 isXQ) g) := hkr2Q
    have hnA0 : spProjFox R D σ hSP.hv (spAlphaBasic R D αRest) (xR R * aa R 0 * at_ R * aq0R R 0) g = 0 :=
      hxt_zero (.abv 0 0) (.qR 0 0) rfl rfl rfl rfl (fun _ ↦ rfl) (fun _ ↦ rfl) (hρa_ne 0)
    have hnA1 : spProjFox R D σ hSP.hv (spAlphaBasic R D αRest) (xR R * aa R 1 * at_ R * aq0R R 1) g = 0 :=
      hxt_zero (.abv 0 1) (.qR 0 1) rfl rfl rfl rfl (fun _ ↦ rfl) (fun _ ↦ rfl) (hρa_ne 1)
    have hnB0 : spProjFox R D σ hSP.hv (spAlphaBasic R D αRest) (xR R * ab R 0 * at_ R * aq1R R 0) g = 0 :=
      hxt_zero (.abv 1 0) (.qR 1 0) rfl rfl rfl rfl (fun _ ↦ rfl) (fun _ ↦ rfl) (hρb_ne 0)
    have hnB1 : spProjFox R D σ hSP.hv (spAlphaBasic R D αRest) (xR R * ab R 1 * at_ R * aq1R R 1) g = 0 :=
      hxt_zero (.abv 1 1) (.qR 1 1) rfl rfl rfl rfl (fun _ ↦ rfl) (fun _ ↦ rfl) (hρb_ne 1)
    have hnC0 : spProjFox R D σ hSP.hv (spAlphaBasic R D αRest) (xR R * ac R 0 * at_ R * aVR R 0) g = 0 :=
      hxt_zero (.c 0) (.vzR 0 0) rfl rfl rfl rfl (fun _ ↦ rfl) (fun _ ↦ rfl) (hρc_ne 0)
    have hnC1 : spProjFox R D σ hSP.hv (spAlphaBasic R D αRest) (xR R * ac R 1 * at_ R * aVR R 1) g = 0 :=
      hxt_zero (.c 1) (.vzR 0 1) rfl rfl rfl rfl (fun _ ↦ rfl) (fun _ ↦ rfl) (hρc_ne 1)
    have hnC2 : spProjFox R D σ hSP.hv (spAlphaBasic R D αRest) (xR R * ac R 2 * at_ R * aVR R 2) g = 0 :=
      hxt_zero (.c 2) (.vzR 0 2) rfl rfl rfl rfl (fun _ ↦ rfl) (fun _ ↦ rfl) (hρc_ne 2)
    simp only [p1LabelBoundary, tele3, tele4, fox_sub, fox_add, hmA, hmB, hmC, hk2, hnA0, hnA1, hnB0, hnB1, hnC0, hnC1, hnC2]
    have hq0 : ∀ k, p1V R (aq0 R k) * eV R 6 = p1V R (aq0 R k) := fun k ↦ (VSpec.ofC0 (c0_aq0 R k)).right
    have hq1 : ∀ k, p1V R (aq1 R k) * eV R 6 = p1V R (aq1 R k) := fun k ↦ (VSpec.ofC0 (c0_aq1 R k)).right
    have hqV : ∀ k, p1V R (aV R k) * eV R 6 = p1V R (aV R k) := fun k ↦ (VSpec.ofC0 (c0_aV R k)).right
    have hr2 : p1V R (ar2 R) * eV R 6 = p1V R (ar2 R) := (VSpec.ofHS (HasSpec.ofLabel R .rel2 rfl)).right
    rcases spIdx_cases_vert_7 hg with rfl | rfl | rfl | rfl | rfl
    · simp only [mkSP, spPiRaw, spAlphaBasic, Subtype.mk.injEq, Prod.mk.injEq, reduceCtorEq, and_false, false_and, and_self, ↓reduceIte, spPi2Raw,
        mul_zero, mul_neg, neg_zero, add_zero, zero_add, sub_zero, p1V_add, p1V_sub, p1V_mul,
        hq0, hq1, hqV, hr2, mul_assoc]; abel
    · simp only [mkSP, spPiRaw, spAlphaBasic, Subtype.mk.injEq, Prod.mk.injEq, reduceCtorEq, and_false, false_and, and_self, ↓reduceIte, spPi2Raw,
        mul_zero, mul_neg, neg_zero, add_zero, zero_add, sub_zero, p1V_add, p1V_sub, p1V_mul,
        hq0, hq1, hqV, hr2, mul_assoc]; abel
    · simp only [mkSP, spPiRaw, spAlphaBasic, Subtype.mk.injEq, Prod.mk.injEq, reduceCtorEq, and_false, false_and, and_self, ↓reduceIte, spPi2Raw,
        mul_zero, mul_neg, neg_zero, add_zero, zero_add, sub_zero,
        mul_neg, neg_neg, sub_neg_eq_add]; rw [show p1V R (p1ArrowElem R .rel2S) * eV R 7 = p1V R (pA R .rel2S rfl) from (VSpec.ofHS (HasSpec.ofLabel R .rel2S rfl)).right]; abel
    · simp [mkSP, spPiRaw, spAlphaBasic]
    · simp [mkSP, spPiRaw, spAlphaBasic]

end GroupA

/-! ## Section 5: `SPRowEq` for Group B (`h1`, `rel1`, `h0`, `rel1S`) and master theorem -/

section GroupB

variable {R : Type} [CommRing R] {D : PredData R} {H : PredHData R D}
  {R4 : PredRel4Data R D} {I : PredIotaData R D}
  {σ : (p1LocU R true).Hom (TwistEnd.dga (p1PredData R D))}
  (hSP : PredSPAgree R D H R4 I σ)
  {αRest : P1Label → SPIdx → (vAlg R).A}

include hSP in
/-- Reusable helper: `spPhi σ` of `pa0, pa1, pb0, pb1` equals `predPa0, predPa1, predPb0, predPb1`. -/
lemma spPhi_pa_pb :
    (spPhi σ).toAlgebraHom (pa0 (withPin := true) R) = predPa0 R D ∧
    (spPhi σ).toAlgebraHom (pa1 (withPin := true) R) = predPa1 R D ∧
    (spPhi σ).toAlgebraHom (pb0 (withPin := true) R) = predPb0 R D ∧
    (spPhi σ).toAlgebraHom (pb1 (withPin := true) R) = predPb1 R D := by
  have hp := predH1_mul_predPa R D H
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold pa0; rw [map_mul, map_mul, hSP.basic.h1, hSP.basic.xR, hSP.basic.a]; exact hp.1
  · unfold pa1; rw [map_mul, map_mul, hSP.basic.h1, hSP.basic.xR, hSP.basic.a]; exact hp.2.1
  · unfold pb0; rw [map_mul, map_mul, hSP.basic.h1, hSP.basic.xR, hSP.basic.b]; exact hp.2.2.1
  · unfold pb1; rw [map_mul, map_mul, hSP.basic.h1, hSP.basic.xR, hSP.basic.b]; exact hp.2.2.2

include hSP in
/-- Reusable helper: `spPhi σ` of `spa0, spa1, spa2, spb0, spb1, spb2`. -/
lemma spPhi_spa_spb :
    (spPhi σ).toAlgebraHom (spa0 (withPin := true) R) = 0 ∧
    (spPhi σ).toAlgebraHom (spa1 (withPin := true) R) = 0 ∧
    (spPhi σ).toAlgebraHom (spa2 (withPin := true) R) = pSingle R .p0 .e D.inf.p0.h₁ ∧
    (spPhi σ).toAlgebraHom (spb0 (withPin := true) R) = pSingle R .p0 .e D.zero.p1.h₁ ∧
    (spPhi σ).toAlgebraHom (spb1 (withPin := true) R) = 0 ∧
    (spPhi σ).toAlgebraHom (spb2 (withPin := true) R) = 0 := by
  have hba := hSP.basic
  have hp := predH0_mul_predSpa R D
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold spa0; simp only [map_add, map_neg, map_mul, hba.h0, hba.a, hba.aR, mul_zero, add_zero]; exact hp.1
  · unfold spa1; simp only [map_add, map_neg, map_mul, hba.h0, hba.a, hba.aR, mul_zero, add_zero]; exact hp.2.1
  · unfold spa2; simp only [map_add, map_neg, map_mul, hba.h0, hba.a, hba.aR, mul_zero, add_zero]; exact hp.2.2.1
  · unfold spb0; simp only [map_add, map_neg, map_mul, hba.h0, hba.b, hba.bR, mul_zero, add_zero]; exact hp.2.2.2.1
  · unfold spb1; simp only [map_add, map_neg, map_mul, hba.h0, hba.b, hba.bR, mul_zero, add_zero]; exact hp.2.2.2.2.1
  · unfold spb2; simp only [map_add, map_neg, map_mul, hba.h0, hba.b, hba.bR, mul_zero, add_zero]; exact hp.2.2.2.2.2

/-- Reusable helper: `sp2` delta from `(.r0c k, .e)` to `g`. -/
lemma sp2_delta_r0c (k : Fin 3) (g : SPIdx) (hg : g.vert = 2) :
    (spData R D σ hSP.hv).δ (mkSP (.r0c k) .e) g =
      if g = mkSP .r0q .q0x then -p1V R (at_ R * aV R k.castSucc)
      else if g = mkSP .r0q .q0y then -p1V R (at_ R * aV R k.succ)
      else if g = mkSP .r0q .q0r then -p1V R (at_ R * aVR R k) else 0 := by
  have key : ∀ i : SP2Idx, (spData R D σ hSP.hv).δ (mkSP (.r0c k) .e) (sp2ToSub i).1 =
      p1V R (sp2DeltaRaw R (.c k) i) := fun i ↦ sp2_delta_eq R D H σ hSP.hv hSP.basic (.c k) i
  rcases spIdx_cases_vert_2 hg with ⟨m, rfl⟩ | ⟨m, rfl⟩ | ⟨m, rfl⟩ | rfl | rfl | rfl
  · refine (key (.a m)).trans ?_; simp [sp2DeltaRaw, mkSP, p1V_zero]
  · refine (key (.b m)).trans ?_; simp [sp2DeltaRaw, mkSP, p1V_zero]
  · refine (key (.c m)).trans ?_; simp [sp2DeltaRaw, mkSP, p1V_zero]
  · refine (key .qx).trans ?_; simp [sp2DeltaRaw, mkSP, p1V_neg]
  · refine (key .qy).trans ?_; simp [sp2DeltaRaw, mkSP, p1V_neg]
  · refine (key .qr).trans ?_; simp [sp2DeltaRaw, mkSP, p1V_neg]

private lemma spPiRaw_2 {D : PredData R} {H : PredHData R D}
    {σ : (p1LocU R true).Hom (TwistEnd.dga (p1PredData R D))} {hv : spDiagHyp R D σ}
    {hφ : PredBasicAgree R D H (spPhi σ)} (j : SP2Idx) :
    spPiRaw R D H σ hv hφ 2 (sp2ToSub j).1 = p1V R (spPi2Raw R j) := by
  rw [show spPiRaw R D H σ hv hφ 2 (sp2ToSub j).1 = (spPi2 R D H σ hv hφ).φ () (sp2ToSub j) from
    dite_eq_left (sp2ToSub j).2]
  exact congrArg (fun t ↦ p1V R (spPi2Raw R t)) (sp2Equiv.symm_apply_apply j)

private lemma pV_mkP1r {D : PredData R} (fx fy : (vAlg R).A) {d : ℤ} {s : (vAlg R).A} (h : VSpec R 0 4 d s) :
    pVal R (mkP1Mat R D .e fx fy s) .p1r .e = s := by
  unfold mkP1Mat
  rw [pVal_add, pVal_add, val_pSingle, val_pSingle, val_pSingle_spec R (a := .p1r) (b := .e) h]
  simp
private lemma pV_mkP1x {D : PredData R} (fy s : (vAlg R).A) {d : ℤ} {fx : (vAlg R).A} (h : VSpec R 1 4 d fx) :
    pVal R (mkP1Mat R D .e fx fy s) .p1x .e = fx := by
  unfold mkP1Mat
  rw [pVal_add, pVal_add, val_pSingle_spec R (a := .p1x) (b := .e) h, val_pSingle, val_pSingle]
  simp
private lemma pV_mkP1y {D : PredData R} (fx s : (vAlg R).A) {d : ℤ} {fy : (vAlg R).A} (h : VSpec R 1 4 d fy) :
    pVal R (mkP1Mat R D .e fx fy s) .p1y .e = fy := by
  unfold mkP1Mat
  rw [pVal_add, pVal_add, val_pSingle, val_pSingle_spec R (a := .p1y) (b := .e) h, val_pSingle]
  simp

private lemma pV_mul_single {D : PredData R} (M : PMat R D) (x b a c : PredIdx) (y : (vAlg R).A) :
    pVal R (D := D) (M * pSingle R x b y) a c =
      if c = b then pVal R M a x * (eV R x.base * y * eV R b.base) else 0 := by
  rw [pVal_mul, Finset.sum_eq_single x (fun l _ hl ↦ by
    rw [val_pSingle, ite_eq_right (fun h ↦ hl h.1), mul_zero]) (by simp), val_pSingle]
  by_cases h : c = b
  · rw [ite_eq_left ⟨rfl, h⟩, ite_eq_left h]
  · rw [ite_eq_right (fun h' ↦ h h'.2), ite_eq_right h, mul_zero]

private lemma pV_single_mul {D : PredData R} (M : PMat R D) (a x c : PredIdx) (y : (vAlg R).A) :
    pVal R (D := D) (pSingle R a x y * M) a c = eV R a.base * y * eV R x.base * pVal R M x c := by
  rw [pVal_mul, Finset.sum_eq_single x (fun l _ hl ↦ by
    rw [val_pSingle, ite_eq_right (fun h ↦ hl h.2), zero_mul]) (by simp), val_pSingle, ite_eq_left ⟨rfl, rfl⟩]

private lemma pV_predYP_mul {D : PredData R} (M : PMat R D) (b : PredIdx) :
    pVal R (D := D) (predYP R D * M) .p0 b = eV R 1 * pVal R M .p1y b := by
  unfold predYP; rw [pV_single_mul]; change eV R 1 * eV R 1 * eV R 1 * _ = _; rw [eV_idem, eV_idem]

private lemma pV_predXP_mul {D : PredData R} (M : PMat R D) (b : PredIdx) :
    pVal R (D := D) (predXP R D * M) .p0 b = eV R 1 * pVal R M .p1x b := by
  unfold predXP; rw [pV_single_mul]; change eV R 1 * eV R 1 * eV R 1 * _ = _; rw [eV_idem, eV_idem]

private lemma predXR_mul_predRel2 {D : PredData R} : predXR R D * predRel2 R D =
    pSingle R (.r0q 0) .q0x (eV R 6) + pSingle R (.r0q 1) .q0y (eV R 6) + pSingle R (.r0qr 0) .q0r (eV R 7) := by
  unfold predXR predRel2
  simp [Fin.sum_univ_two, Fin.sum_univ_three, add_mul, mul_add, pSingle_mul, PredIdx.base, eV_idem]

private lemma spVal_predH1_y (R : Type) [CommRing R] (D : PredData R) (H : PredHData R D) :
    eV R 1 * pVal R (predH1 R D H) .p1y (.r0q 0) * (eV R 6 * eV R 6 * eV R 6) = predH1Qy R D H 0 ∧
    eV R 1 * pVal R (predH1 R D H) .p1y (.r0q 1) * (eV R 6 * eV R 6 * eV R 6) = predH1Qy R D H 1 ∧
    eV R 1 * pVal R (predH1 R D H) .p1y (.r0qr 0) * (eV R 7 * eV R 7 * eV R 7) = predH1RRy R D H 0 := by
  have h0 : VSpec R 1 6 (-1) (predH1Qy R D H 0) :=
    (VSpec.ofHS (hs_qpK1 R)).sub ((D.inf.p0.h₁_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aq0 R 1)))).cast_deg (by ring))
  have h1 : VSpec R 1 6 (-1) (predH1Qy R D H 1) :=
    (VSpec.ofHS (hs_qpK2 R)).sub ((D.inf.p0.h₁_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aq0 R 2)))).cast_deg (by ring))
  have h2 : VSpec R 1 7 (-2) (predH1RRy R D H 0) :=
    (VSpec.ofHS (hs_qp12 R)).sub ((D.inf.p0.h₁_spec.mul (VSpec.ofHS ((c0_t R).spec.mul (HasSpec.ofLabel R (.qR 0 1) rfl)))).cast_deg (by ring))
  unfold predH1 mkP1Mat
  simp only [pVal_add, pVal_sum, Fin.sum_univ_three, Fin.sum_univ_two, val_pSingle, reduceCtorEq, false_and, and_false,
    PredIdx.r0q.injEq, PredIdx.r0qr.injEq, Fin.reduceEq, Fin.isValue, zero_ne_one, one_ne_zero, and_self,
    ↓reduceIte, add_zero, zero_add, PredIdx.base, eV_idem, h0.left, h0.right, h1.left, h1.right, h2.left, h2.right]

include hSP in
set_option maxRecDepth 4000 in
private lemma spPhi_succH1_q : (spPhi σ).toAlgebraHom (succH1_r0q (withPin := true) R) =
    predYP R D * predH1 R D H * predXR R D * predRel2 R D - predH0 R D * predA R D 2 * predT R D * predQ0Mat R D 2 := by
  have ⟨hspa0, hspa1, _, _, _, _⟩ := spPhi_spa_spb hSP
  unfold succH1_r0q
  simp only [map_add, map_sub, map_neg, map_mul,
    hSP.basic.yP, hSP.basic.xP, hSP.basic.h1, hSP.basic.h0, hSP.basic.xR, hSP.basic.rel2,
    hSP.basic.a, hSP.basic.t, hSP.basic.q0, hSP.basic.aR, hSP.basic.bR, hSP.basic.cR,
    hSP.rel1, hspa0, hspa1, zero_mul, mul_zero, add_zero, sub_zero]
  exact (congrArg (_ + ·) ((congrArg (· * _) (neg_mul _ _)).trans (neg_mul _ _))).trans (sub_eq_add_neg _ _).symm

include hSP in
set_option maxRecDepth 4000 in
private lemma spPhi_succH0_r : (spPhi σ).toAlgebraHom (succH0_r1q_r (withPin := true) R) =
    -(predH1 R D H * predXR R D * predRel2 R D * predYQ R D) := by
  unfold succH0_r1q_r
  simp only [map_add, map_sub, map_neg, map_mul, hSP.basic.h1, hSP.basic.xR, hSP.basic.rel2,
    hSP.basic.yQ, hSP.basic.aR, hSP.basic.bR, hSP.basic.cR, hSP.basic.qR, hSP.rel1,
    mul_zero, zero_mul, add_zero, sub_zero]

include hSP in
set_option maxRecDepth 4000 in
private lemma spPhi_succH0_y : (spPhi σ).toAlgebraHom (succH0_r1q_y (withPin := true) R) = 0 := by
  have e : predH0 R D * predRel2 R D = 0 := by unfold predH0 predRel2; simp [add_mul, mul_add, pSingle_mul]
  unfold succH0_r1q_y
  simp only [map_add, map_sub, map_mul, hSP.basic.h0, hSP.basic.rel2, hSP.basic.xQ,
    hSP.basic.rel2S, hSP.rel1S, hSP.rel1, mul_zero, zero_mul, add_zero, sub_zero]
  exact (congrArg (· * predXQ R D) e).trans (zero_mul _)

private lemma val_H1XRRel2YQ : pVal R (D := D) (predH1 R D H * predXR R D * predRel2 R D * predYQ R D) .p1r .q1 =
    predH1Qr R D H 1 := by
  have hspec : VSpec R 0 6 (-2) (predH1Qr R D H 1) :=
    ((VSpec.ofHS (hs_qpS R)).add ((D.zero.p1.h₀_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aq1 R 0)))).cast_deg (by ring))).sub
      ((D.inf.p0.h₀_spec.mul (VSpec.ofC0 ((c0_t R).mul (c0_aq0 R 2)))).cast_deg (by ring))
  have e : (pSingle R (D := D) (.r0q 0) .q0x (eV R 6) + pSingle R (.r0q 1) .q0y (eV R 6) + pSingle R (.r0qr 0) .q0r (eV R 7)) *
      predYQ R D = pSingle R (.r0q 1) .q1 (eV R 6) := by
    unfold predYQ; simp [add_mul, pSingle_mul, PredIdx.base, eV_idem]
  rw [mul_assoc (predH1 R D H), predXR_mul_predRel2, mul_assoc (predH1 R D H), e, pV_mul_single, ite_eq_left rfl]
  change _ * (eV R 6 * eV R 6 * eV R 6) = _
  rw [eV_idem, eV_idem]
  unfold predH1 mkP1Mat
  simp only [pVal_add, pVal_sum, Fin.sum_univ_three, Fin.sum_univ_two, val_pSingle, reduceCtorEq, false_and, and_false,
    PredIdx.r0q.injEq, Fin.reduceEq, Fin.isValue, zero_ne_one, and_self,
    ↓reduceIte, add_zero, zero_add, PredIdx.base, hspec.left, hspec.right]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma spRowEq_h1 : SPRowEq hSP.hv hSP.basic (spAlphaBasic R D αRest) .h1 := by
  intro g hg
  rw [d_p1ArrowElem .h1 rfl, p1LabelBoundary, spProjFox_zero, sub_zero,
    show (((P1Label.h1).deg - 1).negOnePow : ℤ) = -1 from rfl, neg_one_zsmul, sub_neg_eq_add,
    spPiSum_single (spPiRaw_eq_single_1 (hv := hSP.hv) (hφ := hSP.basic)),
    spRho_pA_sToU .h1 rfl rfl]
  have hsum_α : ∑ g' : SPIdx, spAlphaBasic R D αRest .h1 g' * (spData R D σ hSP.hv).δ g' g =
      ∑ k : Fin 3, (-p1V R (ar1 R k)) * (spData R D σ hSP.hv).δ (mkSP (.r0c k) .e) g := by
    let S : Finset SPIdx := {mkSP (.r0c 0) .e, mkSP (.r0c 1) .e, mkSP (.r0c 2) .e}
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun g' _ hg' ↦ by
      simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hg'
      rcases g' with ⟨⟨a, b⟩, hab⟩
      cases a with
      | r0c k =>
        cases b <;> try (simp [SuccIdx.base, PredIdx.vert] at hab; done)
        fin_cases k
        · exact absurd rfl hg'.1
        · exact absurd rfl hg'.2.1
        · exact absurd rfl hg'.2.2
      | _ => exact zero_mul _)]
    simp [S, Fin.sum_univ_three, spAlphaBasic, mkSP]; abel
  rw [hsum_α]
  simp_rw [sp2_delta_r0c hSP _ g hg]
  have ⟨hpa0, hpa1, hpb0, hpb1⟩ := spPhi_pa_pb hSP
  have ⟨hspa0, hspa1, _, _, _, _⟩ := spPhi_spa_spb hSP
  rcases spIdx_cases_vert_2 hg with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | rfl | rfl | rfl
  · -- `.r0a k`
    rw [show spPiRaw R D H σ hSP.hv hSP.basic P1Label.h1.src (mkSP (.r0a k) .e) = p1V R (spPi2Raw R (.a k)) from spPiRaw_2 (.a k)]
    simp only [mkSP, Subtype.mk.injEq, Prod.mk.injEq, reduceCtorEq, and_false, false_and, and_self, ↓reduceIte, mul_zero, Finset.sum_const_zero, spAlphaBasic, vd_zero, add_zero]
    rcases (by decide : ∀ k : Fin 2, k = 0 ∨ k = 1) k with rfl | rfl
    · have hs : sVal R (succH1 (withPin := true) R) .p1 (.r0a 0) = xP R * pa0 R := by
        unfold succH1; simp [sVal_add, val_sSingle, SuccIdx.base, cut_xpa0, cut_xpa1, cut_ypb0, cut_ypb1, cut_h1r]
      rw [hs, map_mul, hSP.basic.xP, hpa0]
      change 0 = pVal R (predXP R D * predPa0 R D) .p0 .e - p1V R (ah1 R) * p1V R (xR R * aa R 0)
      have e : VSpec R 1 4 0 (p1V R (pa0 R)) := VSpec.ofC0 (c0_pa0 R)
      rw [pV_predXP_mul, predPa0, pV_mkP1x _ _ e, e.left]
      unfold pa0; rw [p1V_mul, p1V_mul, p1V_mul, mul_assoc, sub_self]
    · have hs : sVal R (succH1 (withPin := true) R) .p1 (.r0a 1) = xP R * pa1 R := by
        unfold succH1; simp [sVal_add, val_sSingle, SuccIdx.base, cut_xpa0, cut_xpa1, cut_ypb0, cut_ypb1, cut_h1r]
      rw [hs, map_mul, hSP.basic.xP, hpa1]
      change 0 = pVal R (predXP R D * predPa1 R D) .p0 .e - p1V R (ah1 R) * p1V R (xR R * aa R 1)
      have e : VSpec R 1 4 0 (p1V R (pa1 R)) := VSpec.ofC0 (c0_pa1 R)
      rw [pV_predXP_mul, predPa1, pV_mkP1x _ _ e, e.left]
      unfold pa1; rw [p1V_mul, p1V_mul, p1V_mul, mul_assoc, sub_self]
  · -- `.r0b k`
    rw [show spPiRaw R D H σ hSP.hv hSP.basic P1Label.h1.src (mkSP (.r0b k) .e) = p1V R (spPi2Raw R (.b k)) from spPiRaw_2 (.b k)]
    simp only [mkSP, Subtype.mk.injEq, Prod.mk.injEq, reduceCtorEq, and_false, false_and, and_self, ↓reduceIte, mul_zero, Finset.sum_const_zero, spAlphaBasic, vd_zero, add_zero]
    rcases (by decide : ∀ k : Fin 2, k = 0 ∨ k = 1) k with rfl | rfl
    · have hs : sVal R (succH1 (withPin := true) R) .p1 (.r0b 0) = yP R * pb0 R := by
        unfold succH1; simp [sVal_add, val_sSingle, SuccIdx.base, cut_xpa0, cut_xpa1, cut_ypb0, cut_ypb1, cut_h1r]
      rw [hs, map_mul, hSP.basic.yP, hpb0]
      change 0 = pVal R (predYP R D * predPb0 R D) .p0 .e - p1V R (ah1 R) * p1V R (xR R * ab R 0)
      have e : VSpec R 1 4 0 (p1V R (pb0 R)) := VSpec.ofC0 (c0_pb0 R)
      rw [pV_predYP_mul, predPb0, pV_mkP1y _ _ e, e.left]
      unfold pb0; rw [p1V_mul, p1V_mul, p1V_mul, mul_assoc, sub_self]
    · have hs : sVal R (succH1 (withPin := true) R) .p1 (.r0b 1) = yP R * pb1 R := by
        unfold succH1; simp [sVal_add, val_sSingle, SuccIdx.base, cut_xpa0, cut_xpa1, cut_ypb0, cut_ypb1, cut_h1r]
      rw [hs, map_mul, hSP.basic.yP, hpb1]
      change 0 = pVal R (predYP R D * predPb1 R D) .p0 .e - p1V R (ah1 R) * p1V R (xR R * ab R 1)
      have e : VSpec R 1 4 0 (p1V R (pb1 R)) := VSpec.ofC0 (c0_pb1 R)
      rw [pV_predYP_mul, predPb1, pV_mkP1y _ _ e, e.left]
      unfold pb1; rw [p1V_mul, p1V_mul, p1V_mul, mul_assoc, sub_self]
  · -- `.r0c k`
    rw [show spPiRaw R D H σ hSP.hv hSP.basic P1Label.h1.src (mkSP (.r0c k) .e) = p1V R (spPi2Raw R (.c k)) from spPiRaw_2 (.c k)]
    simp only [mkSP, Subtype.mk.injEq, Prod.mk.injEq, reduceCtorEq, and_false, false_and, and_self, ↓reduceIte, mul_zero, Finset.sum_const_zero, add_zero]
    have hs : sVal R (succH1 (withPin := true) R) .p1 (.r0c k) = 0 := by
      unfold succH1; simp [sVal_add, val_sSingle, SuccIdx.base, cut_xpa0, cut_xpa1, cut_ypb0, cut_ypb1, cut_h1r]
    rw [hs, map_zero]
    change (vAlg R).d (-p1V R (ar1 R k)) = 0 - p1V R (ah1 R) * p1V R (xR R * ac R k.castSucc)
    rw [vd_neg, vd_p1V_pA (.rel1 k) rfl]; fin_cases k <;> simp [p1LabelBoundary, p1V_mul, mul_assoc]
  -- `.r0q .q0x`, `.r0q .q0y`, `.r0q .q0r` share `sVal succH1 .p1 .r0q = succH1_r0q`
  all_goals
      have hs : sVal R (succH1 (withPin := true) R) .p1 .r0q = succH1_r0q R := by
        unfold succH1; simp [sVal_add, val_sSingle, SuccIdx.base, cut_h1r]
      have hphi_q := spPhi_succH1_q hSP
      have hterm1 : ∀ b : PredIdx, pVal R (D := D) (predYP R D * predH1 R D H * predXR R D * predRel2 R D) .p0 b =
          (if b = .q0x then predH1Qy R D H 0 else 0) + (if b = .q0y then predH1Qy R D H 1 else 0) +
            if b = .q0r then predH1RRy R D H 0 else 0 := fun b ↦ by
        have hy := spVal_predH1_y R D H
        rw [mul_assoc (predYP R D * predH1 R D H), predXR_mul_predRel2, mul_add, mul_add, pVal_add, pVal_add,
          pV_mul_single, pV_mul_single, pV_mul_single, pV_predYP_mul, pV_predYP_mul, pV_predYP_mul, hy.1, hy.2.1, hy.2.2]
      have hterm2 : ∀ b : PredIdx, pVal R (D := D) (predH0 R D * predA R D 2 * predT R D * predQ0Mat R D 2) .p0 b =
          -D.inf.p0.h₁ * pVal R (D := D) (predT R D * predQ0Mat R D 2) .e b := fun b ↦ by
        have e : predH0 R D * predA R D 2 = pSingle R .p0 .e (-D.inf.p0.h₁) := by
          rw [pSingle_neg, ← neg_eq_iff_eq_neg]; exact (predH0_mul_predSpa R D).2.2.1
        rw [e, mul_assoc, pV_single_mul, D.inf.p0.h₁_spec.neg.left, D.inf.p0.h₁_spec.neg.right]
      have hq2 := pVal_predT_mul_mkQ D (predQ0_spec R D.zero 2)
  · rw [show spPiRaw R D H σ hSP.hv hSP.basic P1Label.h1.src (mkSP .r0q .q0x) = p1V R (spPi2Raw R .qx) from spPiRaw_2 .qx,
      show spAlphaBasic R D αRest .h1 (mkSP .r0q .q0x) = 0 from rfl,
      show p1ArrowElem R .h1 = ah1 R from rfl]
    simp only [mkSP]
    rw [hs, hphi_q, pV_sub, hterm1, hterm2, show predQ0Mat R D 2 = mkQMat R D (predQ0 R D.zero 2) from rfl, hq2.1]
    simp only [mkSP, Subtype.mk.injEq, Prod.mk.injEq, reduceCtorEq, and_false, false_and, and_self, ↓reduceIte, Fin.sum_univ_three, vd_zero, zero_add, add_zero,
      mul_neg, neg_mul, neg_neg]
    simp only [predH1Qy, predH1RRy, qpK1, spPi2Raw, predQ0, p1V_add, p1V_sub, p1V_mul, mul_add, mul_sub, add_mul, sub_mul, mul_neg, neg_neg, mul_assoc,
      Fin.reduceCastSucc, Fin.reduceSucc, Fin.isValue]; abel
  · rw [show spPiRaw R D H σ hSP.hv hSP.basic P1Label.h1.src (mkSP .r0q .q0y) = p1V R (spPi2Raw R .qy) from spPiRaw_2 .qy,
      show spAlphaBasic R D αRest .h1 (mkSP .r0q .q0y) = 0 from rfl,
      show p1ArrowElem R .h1 = ah1 R from rfl]
    simp only [mkSP]
    rw [hs, hphi_q, pV_sub, hterm1, hterm2, show predQ0Mat R D 2 = mkQMat R D (predQ0 R D.zero 2) from rfl, hq2.2.1]
    simp only [mkSP, Subtype.mk.injEq, Prod.mk.injEq, reduceCtorEq, and_false, false_and, and_self, ↓reduceIte, Fin.sum_univ_three, vd_zero, zero_add, add_zero,
      mul_neg, neg_mul, neg_neg]
    simp only [predH1Qy, predH1RRy, qpK2, spPi2Raw, predQ0, p1V_add, p1V_sub, p1V_mul, mul_add, mul_sub, add_mul, sub_mul, mul_neg, neg_neg, mul_assoc,
      Fin.reduceCastSucc, Fin.reduceSucc, Fin.isValue]; abel
  · rw [show spPiRaw R D H σ hSP.hv hSP.basic P1Label.h1.src (mkSP .r0q .q0r) = p1V R (spPi2Raw R .qr) from spPiRaw_2 .qr,
      show spAlphaBasic R D αRest .h1 (mkSP .r0q .q0r) = 0 from rfl,
      show p1ArrowElem R .h1 = ah1 R from rfl]
    simp only [mkSP]
    rw [hs, hphi_q, pV_sub, hterm1, hterm2, show predQ0Mat R D 2 = mkQMat R D (predQ0 R D.zero 2) from rfl, hq2.2.2]
    simp only [mkSP, Subtype.mk.injEq, Prod.mk.injEq, reduceCtorEq, and_false, false_and, and_self, ↓reduceIte, Fin.sum_univ_three, vd_zero, zero_add, add_zero,
      mul_neg, neg_mul, neg_neg]
    simp only [predH1Qy, predH1RRy, qp12, spPi2Raw, predQ0, p1V_add, p1V_sub, p1V_mul, mul_add, mul_sub, add_mul, sub_mul, mul_neg, neg_neg, mul_assoc,
      Fin.reduceCastSucc, Fin.reduceSucc, Fin.isValue]; abel

private lemma succXR_col_c (a : SuccIdx) (k : Fin 3) : sVal R (succXR (withPin := true) R) a (.r1c k.castSucc) =
    if a = .r0c k then eP1 R 4 else 0 := by
  cases a with
  | r0a m | r0b m | r0c m =>
    fin_cases m <;> fin_cases k <;> simp [succXR, sVal_add, Fin.sum_univ_two, Fin.sum_univ_three, val_sSingle, SuccIdx.base, cut_e4]
  | _ => simp [succXR, sVal_add, Fin.sum_univ_two, Fin.sum_univ_three, val_sSingle, SuccIdx.base]

private lemma succXR_c_c (m : Fin 3) (k : Fin 4) : sVal R (succXR (withPin := true) R) (.r0c m) (.r1c k) =
    if m.castSucc = k then eP1 R 4 else 0 := by
  fin_cases m <;> fin_cases k <;> simp [succXR, sVal_add, Fin.sum_univ_two, Fin.sum_univ_three, val_sSingle, SuccIdx.base, cut_e4]

private lemma succYR_c_c (m : Fin 3) (k : Fin 4) : sVal R (succYR (withPin := true) R) (.r0c m) (.r1c k) =
    if m.succ = k then eP1 R 4 else 0 := by
  fin_cases m <;> fin_cases k <;> simp [succYR, sVal_add, Fin.sum_univ_two, Fin.sum_univ_three, val_sSingle, SuccIdx.base, cut_e4]

private lemma spRowEq_rel1 (hvR : ∀ l, isBasicSPLabel l = false → ∀ g, g.vert ≠ l.src → αRest l g = 0)
    (k : Fin 3) : SPRowEq hSP.hv hSP.basic (spAlphaBasic R D αRest) (.rel1 k) :=
  spRowEq_of_zero (fun _ ↦ rfl) fun g hg ↦ by
    obtain rfl := spIdx_eq_of_vert_4 hg
    have hα := fun l hl hb g' ↦ fox_A (αRest := αRest) (hv := hSP.hv) l hl hb g'
    rw [Finset.sum_eq_zero fun g' _ ↦ by rw [spRho_pA_zero (.rel1 k) rfl rfl, mul_zero],
      zero_sub, d_p1ArrowElem (.rel1 k) rfl]
    have hbd : p1LabelBoundary (withPin := true) R (.rel1 k) = ah1 R * (xR R * ac R k.castSucc) := by
      fin_cases k <;> simp [p1LabelBoundary, mul_assoc]
    rw [hbd, spProjFox_mul R D σ hSP.hv _ (c0_h1 R).spec.deg
      (by exact gmul rfl (c0_xR R).spec.deg (c0_ac R k.castSucc).spec.deg)]
    have hf2 : spProjFox R D σ hSP.hv (spAlphaBasic R D αRest) (xR R * ac R k.castSucc) (mkSP .e .e) = 0 := by
      rw [spProjFox_mul_zero_right (c0_xR R).spec.deg (c0_ac R k.castSucc).spec.deg (hα (.c k.castSucc) rfl rfl _)]
      refine Finset.sum_eq_zero fun g' _ ↦ ?_
      rw [hα (.kron 1 true) rfl rfl g', spRho_A_single (.c k.castSucc) rfl (hs_eP1 R 4) rfl]
      split_ifs with h
      · obtain ⟨h, -⟩ := h; rcases g' with ⟨⟨a, b⟩, hab⟩; dsimp only at h; subst h
        cases b <;> try (simp [SuccIdx.base, PredIdx.vert] at hab; done)
        fin_cases k <;> simp [spAlphaBasic, mkSP]
      · exact mul_zero _
    rw [hf2, mul_zero, smul_zero, add_zero]
    have hxc : ∀ g' : SPIdx, TwistEnd.val (spData R D σ hSP.hv) ((spRho R D σ hSP.hv).toAlgebraHom (xR R * ac R k.castSucc)) g' (mkSP .e .e) =
        if g' = mkSP (.r0c k) .e then eV R 4 else 0 := fun g' ↦ by
      rw [map_mul]
      change ∑ g₁, TwistEnd.val _ ((spRho R D σ hSP.hv).toAlgebraHom (xR R)) g' g₁ *
          TwistEnd.val _ ((spRho R D σ hSP.hv).toAlgebraHom (ac R k.castSucc)) g₁ (mkSP .e .e) = _
      rw [Finset.sum_eq_single (mkSP (.r1c k.castSucc) .e) (fun g₁ _ hg₁ ↦ by
        rw [spRho_A_single (.c k.castSucc) rfl (hs_eP1 R 4) rfl]
        by_cases h1 : g₁.1.1 = .r1c k.castSucc
        · rcases g₁ with ⟨⟨a, b⟩, hab⟩; dsimp only at h1; subst h1
          cases b <;> try (simp [SuccIdx.base, PredIdx.vert] at hab; done)
          exact absurd rfl hg₁
        · simp [h1]) (by simp),
        spRho_A_single (.c k.castSucc) rfl (hs_eP1 R 4) rfl, spPhi_eP1 hSP.hv 4, val_pIdem,
        spRho_A_sToU (.kron 1 true) rfl rfl]
      rw [show sVal R (succXR (withPin := true) R) g'.1.1 (mkSP (.r1c k.castSucc) .e).1.1 =
        if g'.1.1 = .r0c k then eP1 R 4 else 0 from succXR_col_c _ _]
      rcases g' with ⟨⟨a, b⟩, hab⟩
      by_cases ha : a = .r0c k
      · subst ha
        cases b <;> try (simp [SuccIdx.base, PredIdx.vert] at hab; done)
        rw [ite_eq_left rfl, ite_eq_left rfl, spPhi_eP1 hSP.hv 4, val_pIdem]
        rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left ⟨rfl, rfl⟩]
        exact eV_idem R 4
      · rw [ite_eq_right ha, ite_eq_right (fun h ↦ ha (congrArg (fun x : SPIdx ↦ x.1.1) h)), map_zero]
        exact zero_mul _
    simp_rw [hxc, hα .h1 rfl rfl]
    rw [Finset.sum_eq_single (mkSP (.r0c k) .e) (fun g' _ hg' ↦ by rw [ite_eq_right hg', mul_zero]) (by simp),
      ite_eq_left rfl]
    change -(p1V R (ar1 R k) * eV R 4) - (-p1V R (ar1 R k) * eV R 4) = 0
    rw [neg_mul, sub_self]

/-- Evaluate one entry of `succH0`. -/
local macro "succH0_table" : tactic => `(tactic| (
  simp [succH0, sVal_add, val_sSingle, SuccIdx.base, cut_spa0, cut_pa0, cut_spa1, cut_pa1, cut_spa2, cut_spb0,
    cut_spb1, cut_pb0, cut_spb2, cut_pb1, cut_h0r, cut_h0y]))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
private lemma spRowEq_h0 (hvR : ∀ l, isBasicSPLabel l = false → ∀ g, g.vert ≠ l.src → αRest l g = 0) :
    SPRowEq hSP.hv hSP.basic (spAlphaBasic R D αRest) .h0 := by
  intro g hg
  have hα := fun l hl hb g' ↦ fox_A (αRest := αRest) (hv := hSP.hv) l hl hb g'
  rw [d_p1ArrowElem .h0 rfl, show ((-1 - 1 : ℤ).negOnePow : ℤ) = 1 from rfl, one_zsmul, spPiSum_0]
  have ⟨hpa0, hpa1, hpb0, hpb1⟩ := spPhi_pa_pb hSP
  have ⟨hspa0, hspa1, hspa2, hspb0, hspb1, hspb2⟩ := spPhi_spa_spb hSP
  have hv0 : ∀ a b, pVal R (D := D) ((spPhi σ).toAlgebraHom 0) a b = 0 := fun a b ↦ by rw [map_zero]; rfl
  have v1 : pVal R (D := D) ((spPhi σ).toAlgebraHom (-pa0 R)) .p1r .e = -p1V R (spa0 R) := by
    rw [map_neg, hpa0, pV_neg, predPa0, pV_mkP1r _ _ (VSpec.ofHS (hs_spa0 R))]
  have v2 : pVal R (D := D) ((spPhi σ).toAlgebraHom (-pa1 R)) .p1r .e = p1V R (spa1 R) := by
    rw [map_neg, hpa1, pV_neg, predPa1, pV_mkP1r _ _ (VSpec.ofHS (hs_spa1 R)).neg, neg_neg]
  have v3 : pVal R (D := D) ((spPhi σ).toAlgebraHom (-pb0 R)) .p1r .e = p1V R (spb1 R) := by
    rw [map_neg, hpb0, pV_neg, predPb0, pV_mkP1r _ _ (VSpec.ofHS (hs_spb1 R)).neg, neg_neg]
  have v4 : pVal R (D := D) ((spPhi σ).toAlgebraHom (-pb1 R)) .p1r .e = p1V R (spb2 R) := by
    rw [map_neg, hpb1, pV_neg, predPb1, pV_mkP1r _ _ (VSpec.ofHS (hs_spb2 R)).neg, neg_neg]
  have w1 : pVal R (D := D) ((spPhi σ).toAlgebraHom (spa0 R)) .p0 .e = 0 := by rw [hspa0]; rfl
  have w2 : pVal R (D := D) ((spPhi σ).toAlgebraHom (-spa1 R)) .p0 .e = 0 := by rw [map_neg, hspa1, neg_zero]; rfl
  have w3 : pVal R (D := D) ((spPhi σ).toAlgebraHom (-spa2 R)) .p0 .e = -D.inf.p0.h₁ := by
    rw [map_neg, hspa2, pV_neg, val_pSingle_spec R (a := .p0) (b := .e) D.inf.p0.h₁_spec, ite_eq_left ⟨rfl, rfl⟩]
  have w4 : pVal R (D := D) ((spPhi σ).toAlgebraHom (spb0 R)) .p0 .e = D.zero.p1.h₁ := by
    rw [hspb0, val_pSingle_spec R (a := .p0) (b := .e) D.zero.p1.h₁_spec, ite_eq_left ⟨rfl, rfl⟩]
  have w5 : pVal R (D := D) ((spPhi σ).toAlgebraHom (-spb1 R)) .p0 .e = 0 := by rw [map_neg, hspb1, neg_zero]; rfl
  have w6 : pVal R (D := D) ((spPhi σ).toAlgebraHom (-spb2 R)) .p0 .e = 0 := by rw [map_neg, hspb2, neg_zero]; rfl
  -- Fox derivative of `d h0 = yP * h1 * xR - xP * h1 * yR`
  have hfox_h0 : ∀ (g : SPIdx),
      spProjFox R D σ hSP.hv (spAlphaBasic R D αRest) (yP R * ah1 R * xR R - xP R * ah1 R * yR R) g =
        p1V R (yP R) * (∑ g' : SPIdx, spAlphaBasic R D αRest .h1 g' *
          TwistEnd.val (spData R D σ hSP.hv) ((spRho R D σ hSP.hv).toAlgebraHom (xR R)) g' g) +
        p1V R (yP R * ah1 R) * spAlphaBasic R D αRest (.kron 1 true) g -
        (p1V R (xP R) * (∑ g' : SPIdx, spAlphaBasic R D αRest .h1 g' *
          TwistEnd.val (spData R D σ hSP.hv) ((spRho R D σ hSP.hv).toAlgebraHom (yR R)) g' g) +
        p1V R (xP R * ah1 R) * spAlphaBasic R D αRest (.kron 1 false) g) := fun g' ↦ by
    have h1 : ∀ (isP isR : Bool),
        spProjFox R D σ hSP.hv (spAlphaBasic R D αRest) (pA R (.kron 0 isP) rfl * ah1 R * pA R (.kron 1 isR) rfl) g' =
          p1V R (pA R (.kron 0 isP) rfl) * (∑ g₁ : SPIdx, spAlphaBasic R D αRest .h1 g₁ *
            TwistEnd.val (spData R D σ hSP.hv) ((spRho R D σ hSP.hv).toAlgebraHom (pA R (.kron 1 isR) rfl)) g₁ g') +
          p1V R (pA R (.kron 0 isP) rfl * ah1 R) * spAlphaBasic R D αRest (.kron 1 isR) g' := fun isP isR ↦ by
      have hm : pA R (.kron 0 isP) rfl * ah1 R ∈ (p1Alg R true).grading 0 := by
        exact gmul rfl (pA_gr (.kron 0 isP) rfl) (c0_h1 R).spec.deg
      rw [spProjFox_mul R D σ hSP.hv _ hm (pA_gr (.kron 1 isR) rfl),
        Int.negOnePow_zero, Units.val_one, one_zsmul, hα (.kron 1 isR) rfl (by cases isR <;> rfl)]
      congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g₁ _ ↦ ?_
      rw [spProjFox_mul_deg0_left (pA_gr (.kron 0 isP) rfl) (c0_h1 R).spec.deg
        (fun x ↦ hα (.kron 0 isP) rfl (by cases isP <;> rfl) x), hα .h1 rfl rfl g₁, mul_assoc]
    rw [spProjFox_sub, h1 false true, h1 true false]
  change _ = _ - _ - spProjFox R D σ hSP.hv (spAlphaBasic R D αRest) (yP R * ah1 R * xR R - xP R * ah1 R * yR R) g
  rw [hfox_h0 g]
  have hsum_α_nonq : ∀ (g : SPIdx), g.vert = 3 → g ≠ mkSP .r1q .q1 →
      ∑ g' : SPIdx, spAlphaBasic R D αRest .h0 g' * (spData R D σ hSP.hv).δ g' g = 0 := fun g hg hne ↦
    Finset.sum_eq_zero fun g' _ ↦ by
      by_cases hg' : g'.vert = 3
      · rw [sp3_delta_nonq_pub hg' hg hne, mul_zero]
      · rw [(spAlphaBasic_spec (hv := hSP.hv) αRest .h0 rfl g').1 hg', zero_mul]
  have hsum_h1 : ∀ (isR : Bool) (g : SPIdx),
      ∑ g' : SPIdx, spAlphaBasic R D αRest .h1 g' *
        TwistEnd.val (spData R D σ hSP.hv) ((spRho R D σ hSP.hv).toAlgebraHom (pA R (.kron 1 isR) rfl)) g' g =
      ∑ k : Fin 3, (-p1V R (ar1 R k)) *
        TwistEnd.val (spData R D σ hSP.hv) ((spRho R D σ hSP.hv).toAlgebraHom (pA R (.kron 1 isR) rfl)) (mkSP (.r0c k) .e) g :=
    fun isR g' ↦ by
      let S : Finset SPIdx := {mkSP (.r0c 0) .e, mkSP (.r0c 1) .e, mkSP (.r0c 2) .e}
      rw [← Finset.sum_subset (Finset.subset_univ S) (fun g₁ _ hg₁ ↦ by
        simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hg₁
        rcases g₁ with ⟨⟨a, b⟩, hab⟩
        cases a with
        | r0c k =>
          cases b <;> try (simp [SuccIdx.base, PredIdx.vert] at hab; done)
          fin_cases k
          · exact absurd rfl hg₁.1
          · exact absurd rfl hg₁.2.1
          · exact absurd rfl hg₁.2.2
        | _ => exact zero_mul _)]
      simp [S, Fin.sum_univ_three, spAlphaBasic, mkSP]; abel
  rw [hsum_h1 true g, hsum_h1 false g]
  rw [spRho_pA_sToU (hv := hSP.hv) .h0 rfl rfl (mkSP .p0r .p1r) g, spRho_pA_sToU (hv := hSP.hv) .h0 rfl rfl (mkSP .p0x .p0) g,
    spRho_pA_sToU (hv := hSP.hv) .h0 rfl rfl (mkSP .p0y .p0) g]
  rcases spIdx_cases_vert_3 hg with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | rfl
  · -- `mkSP (.r1a k) .e`
    rw [hsum_α_nonq _ rfl (by intro h; cases h), sub_zero]
    have hxRc : ∀ m : Fin 3, TwistEnd.val (spData R D σ hSP.hv) ((spRho R D σ hSP.hv).toAlgebraHom (xR R)) (mkSP (.r0c m) .e) (mkSP (.r1a k) .e) = 0 := by
      intro m; rw [spRho_A_sToU (.kron 1 true) rfl rfl]
      rw [show sVal R (succXR (withPin := true) R) (.r0c m) (.r1a k) = 0 by
        fin_cases m <;> fin_cases k <;> (unfold succXR; simp [sVal_add, Fin.sum_univ_two, Fin.sum_univ_three, val_sSingle, SuccIdx.base, cut_e4]), map_zero]; rfl
    have hyRc : ∀ m : Fin 3, TwistEnd.val (spData R D σ hSP.hv) ((spRho R D σ hSP.hv).toAlgebraHom (yR R)) (mkSP (.r0c m) .e) (mkSP (.r1a k) .e) = 0 := by
      intro m; rw [spRho_A_sToU (.kron 1 false) rfl rfl]
      rw [show sVal R (succYR (withPin := true) R) (.r0c m) (.r1a k) = 0 by
        fin_cases m <;> fin_cases k <;> (unfold succYR; simp [sVal_add, Fin.sum_univ_two, Fin.sum_univ_three, val_sSingle, SuccIdx.base, cut_e4]), map_zero]; rfl
    simp only [hxRc, hyRc, mul_zero, Finset.sum_const_zero, zero_add]
    rcases (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) k with rfl | rfl | rfl
    · change (vAlg R).d (0) = -(pVal R (D := D) ((spPhi σ).toAlgebraHom (sVal R (succH0 (withPin := true) R) .p0r (.r1a 0))) .p1r .e) + p1V R (xP R) * pVal R (D := D) ((spPhi σ).toAlgebraHom (sVal R (succH0 (withPin := true) R) .p0x (.r1a 0))) .p0 .e +
          p1V R (yP R) * pVal R (D := D) ((spPhi σ).toAlgebraHom (sVal R (succH0 (withPin := true) R) .p0y (.r1a 0))) .p0 .e - p1V R (ah0 R) * p1V R (aa R 0) -
          (p1V R (yP R * ah1 R) * 0 - p1V R (xP R * ah1 R) * (-p1V R (aaR R 0)))
      rw [show sVal R (succH0 (withPin := true) R) .p0r (.r1a 0) = -pa0 R by succH0_table]
      rw [show sVal R (succH0 (withPin := true) R) .p0x (.r1a 0) = spa0 R by succH0_table]
      rw [show sVal R (succH0 (withPin := true) R) .p0y (.r1a 0) = 0 by succH0_table]
      rw [v1, w1, hv0, vd_zero]
      simp only [spa0, p1V_add, p1V_neg, p1V_mul, mul_zero, mul_neg, neg_mul, neg_neg, neg_zero, add_zero, zero_add, sub_zero, zero_sub, mul_assoc]; abel
    · change (vAlg R).d (0) = -(pVal R (D := D) ((spPhi σ).toAlgebraHom (sVal R (succH0 (withPin := true) R) .p0r (.r1a 1))) .p1r .e) + p1V R (xP R) * pVal R (D := D) ((spPhi σ).toAlgebraHom (sVal R (succH0 (withPin := true) R) .p0x (.r1a 1))) .p0 .e +
          p1V R (yP R) * pVal R (D := D) ((spPhi σ).toAlgebraHom (sVal R (succH0 (withPin := true) R) .p0y (.r1a 1))) .p0 .e - p1V R (ah0 R) * p1V R (aa R 1) -
          (p1V R (yP R * ah1 R) * 0 - p1V R (xP R * ah1 R) * (p1V R (aaR R 1)))
      rw [show sVal R (succH0 (withPin := true) R) .p0r (.r1a 1) = -pa1 R by succH0_table]
      rw [show sVal R (succH0 (withPin := true) R) .p0x (.r1a 1) = -spa1 R by succH0_table]
      rw [show sVal R (succH0 (withPin := true) R) .p0y (.r1a 1) = 0 by succH0_table]
      rw [v2, w2, hv0, vd_zero]
      simp only [spa1, p1V_add, p1V_neg, p1V_mul, mul_zero, mul_neg, neg_mul, neg_neg, neg_zero, add_zero, zero_add, sub_zero, zero_sub, mul_assoc]; abel
    · change (vAlg R).d (D.inf.p0.h₀) = -(pVal R (D := D) ((spPhi σ).toAlgebraHom (sVal R (succH0 (withPin := true) R) .p0r (.r1a 2))) .p1r .e) + p1V R (xP R) * pVal R (D := D) ((spPhi σ).toAlgebraHom (sVal R (succH0 (withPin := true) R) .p0x (.r1a 2))) .p0 .e +
          p1V R (yP R) * pVal R (D := D) ((spPhi σ).toAlgebraHom (sVal R (succH0 (withPin := true) R) .p0y (.r1a 2))) .p0 .e - p1V R (ah0 R) * p1V R (aa R 2) -
          (p1V R (yP R * ah1 R) * (-p1V R (aaR R 3)) - p1V R (xP R * ah1 R) * (p1V R (aaR R 2)))
      rw [show sVal R (succH0 (withPin := true) R) .p0r (.r1a 2) = 0 by succH0_table]
      rw [show sVal R (succH0 (withPin := true) R) .p0x (.r1a 2) = -spa2 R by succH0_table]
      rw [show sVal R (succH0 (withPin := true) R) .p0y (.r1a 2) = 0 by succH0_table]
      rw [hv0, w3, hv0, D.inf.p0.dh₀]
      simp only [spa2, p1V_add, p1V_neg, p1V_mul, mul_zero, mul_neg, neg_mul, neg_neg, neg_zero, add_zero, zero_add, sub_zero, zero_sub, mul_assoc]; abel
  · -- `mkSP (.r1b k) .e`
    rw [hsum_α_nonq _ rfl (by intro h; cases h), sub_zero]
    have hxRc : ∀ m : Fin 3, TwistEnd.val (spData R D σ hSP.hv) ((spRho R D σ hSP.hv).toAlgebraHom (xR R)) (mkSP (.r0c m) .e) (mkSP (.r1b k) .e) = 0 := by
      intro m; rw [spRho_A_sToU (.kron 1 true) rfl rfl]
      rw [show sVal R (succXR (withPin := true) R) (.r0c m) (.r1b k) = 0 by
        fin_cases m <;> fin_cases k <;> (unfold succXR; simp [sVal_add, Fin.sum_univ_two, Fin.sum_univ_three, val_sSingle, SuccIdx.base, cut_e4]), map_zero]; rfl
    have hyRc : ∀ m : Fin 3, TwistEnd.val (spData R D σ hSP.hv) ((spRho R D σ hSP.hv).toAlgebraHom (yR R)) (mkSP (.r0c m) .e) (mkSP (.r1b k) .e) = 0 := by
      intro m; rw [spRho_A_sToU (.kron 1 false) rfl rfl]
      rw [show sVal R (succYR (withPin := true) R) (.r0c m) (.r1b k) = 0 by
        fin_cases m <;> fin_cases k <;> (unfold succYR; simp [sVal_add, Fin.sum_univ_two, Fin.sum_univ_three, val_sSingle, SuccIdx.base, cut_e4]), map_zero]; rfl
    simp only [hxRc, hyRc, mul_zero, Finset.sum_const_zero, zero_add]
    rcases (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) k with rfl | rfl | rfl
    · change (vAlg R).d (-D.zero.p1.h₀) = -(pVal R (D := D) ((spPhi σ).toAlgebraHom (sVal R (succH0 (withPin := true) R) .p0r (.r1b 0))) .p1r .e) + p1V R (xP R) * pVal R (D := D) ((spPhi σ).toAlgebraHom (sVal R (succH0 (withPin := true) R) .p0x (.r1b 0))) .p0 .e +
          p1V R (yP R) * pVal R (D := D) ((spPhi σ).toAlgebraHom (sVal R (succH0 (withPin := true) R) .p0y (.r1b 0))) .p0 .e - p1V R (ah0 R) * p1V R (ab R 0) -
          (p1V R (yP R * ah1 R) * 0 - p1V R (xP R * ah1 R) * (-p1V R (abR R 0)))
      rw [show sVal R (succH0 (withPin := true) R) .p0r (.r1b 0) = 0 by succH0_table]
      rw [show sVal R (succH0 (withPin := true) R) .p0x (.r1b 0) = 0 by succH0_table]
      rw [show sVal R (succH0 (withPin := true) R) .p0y (.r1b 0) = spb0 R by succH0_table]
      rw [hv0, hv0, w4, vd_neg, D.zero.p1.dh₀]
      simp only [spb0, p1V_add, p1V_neg, p1V_mul, mul_zero, mul_neg, neg_mul, neg_neg, neg_zero, add_zero, zero_add, sub_zero, zero_sub, mul_assoc]; abel
    · change (vAlg R).d (0) = -(pVal R (D := D) ((spPhi σ).toAlgebraHom (sVal R (succH0 (withPin := true) R) .p0r (.r1b 1))) .p1r .e) + p1V R (xP R) * pVal R (D := D) ((spPhi σ).toAlgebraHom (sVal R (succH0 (withPin := true) R) .p0x (.r1b 1))) .p0 .e +
          p1V R (yP R) * pVal R (D := D) ((spPhi σ).toAlgebraHom (sVal R (succH0 (withPin := true) R) .p0y (.r1b 1))) .p0 .e - p1V R (ah0 R) * p1V R (ab R 1) -
          (p1V R (yP R * ah1 R) * 0 - p1V R (xP R * ah1 R) * (p1V R (abR R 1)))
      rw [show sVal R (succH0 (withPin := true) R) .p0r (.r1b 1) = -pb0 R by succH0_table]
      rw [show sVal R (succH0 (withPin := true) R) .p0x (.r1b 1) = 0 by succH0_table]
      rw [show sVal R (succH0 (withPin := true) R) .p0y (.r1b 1) = -spb1 R by succH0_table]
      rw [v3, hv0, w5, vd_zero]
      simp only [spb1, p1V_add, p1V_neg, p1V_mul, mul_zero, mul_neg, neg_mul, neg_neg, neg_zero, add_zero, zero_add, sub_zero, zero_sub, mul_assoc]; abel
    · change (vAlg R).d (0) = -(pVal R (D := D) ((spPhi σ).toAlgebraHom (sVal R (succH0 (withPin := true) R) .p0r (.r1b 2))) .p1r .e) + p1V R (xP R) * pVal R (D := D) ((spPhi σ).toAlgebraHom (sVal R (succH0 (withPin := true) R) .p0x (.r1b 2))) .p0 .e +
          p1V R (yP R) * pVal R (D := D) ((spPhi σ).toAlgebraHom (sVal R (succH0 (withPin := true) R) .p0y (.r1b 2))) .p0 .e - p1V R (ah0 R) * p1V R (ab R 2) -
          (p1V R (yP R * ah1 R) * (-p1V R (abR R 3)) - p1V R (xP R * ah1 R) * (p1V R (abR R 2)))
      rw [show sVal R (succH0 (withPin := true) R) .p0r (.r1b 2) = -pb1 R by succH0_table]
      rw [show sVal R (succH0 (withPin := true) R) .p0x (.r1b 2) = 0 by succH0_table]
      rw [show sVal R (succH0 (withPin := true) R) .p0y (.r1b 2) = -spb2 R by succH0_table]
      rw [v4, hv0, w6, vd_zero]
      simp only [spb2, p1V_add, p1V_neg, p1V_mul, mul_zero, mul_neg, neg_mul, neg_neg, neg_zero, add_zero, zero_add, sub_zero, zero_sub, mul_assoc]; abel
  · -- `mkSP (.r1c k) .e`
    rw [hsum_α_nonq _ rfl (by intro h; cases h), sub_zero]
    have hsval : ∀ a : SuccIdx, sVal R (succH0 (withPin := true) R) a (.r1c k) = 0 := fun a ↦ by succH0_table
    have hr1 : ∀ m, p1V R (ar1 R m) * eV R 4 = p1V R (ar1 R m) := fun m ↦ (VSpec.ofHS (HasSpec.ofLabel R (.rel1 m) rfl)).right
    have hid : pVal R (D := D) ((spPhi σ).toAlgebraHom (eP1 R 4)) .e .e = eV R 4 := by
      rw [spPhi_eP1 hSP.hv 4, val_pIdem]; exact ite_eq_left ⟨rfl, rfl⟩
    have hxRc : ∀ m : Fin 3, TwistEnd.val (spData R D σ hSP.hv) ((spRho R D σ hSP.hv).toAlgebraHom (xR R)) (mkSP (.r0c m) .e) (mkSP (.r1c k) .e) =
        if m.castSucc = k then eV R 4 else 0 := fun m ↦ by
      rw [spRho_A_sToU (.kron 1 true) rfl rfl]
      change pVal R ((spPhi σ).toAlgebraHom (sVal R (succXR R) (.r0c m) (.r1c k))) .e .e = _
      rw [succXR_c_c]; split_ifs
      · exact hid
      · exact hv0 _ _
    have hyRc : ∀ m : Fin 3, TwistEnd.val (spData R D σ hSP.hv) ((spRho R D σ hSP.hv).toAlgebraHom (yR R)) (mkSP (.r0c m) .e) (mkSP (.r1c k) .e) =
        if m.succ = k then eV R 4 else 0 := fun m ↦ by
      rw [spRho_A_sToU (.kron 1 false) rfl rfl]
      change pVal R ((spPhi σ).toAlgebraHom (sVal R (succYR R) (.r0c m) (.r1c k))) .e .e = _
      rw [succYR_c_c]; split_ifs
      · exact hid
      · exact hv0 _ _
    have hone : ∀ (p : Fin 3 → Prop) [DecidablePred p] (m₀ : Fin 3), (∀ m, p m ↔ m = m₀) →
        ∑ m : Fin 3, -p1V R (ar1 R m) * (if p m then eV R 4 else 0) = -p1V R (ar1 R m₀) := fun p _ m₀ hp ↦ by
      rw [Finset.sum_eq_single m₀ (fun m _ hm ↦ by rw [ite_eq_right (fun h ↦ hm ((hp m).1 h)), mul_zero]) (by simp),
        ite_eq_left ((hp m₀).2 rfl), neg_mul, hr1]
    have hnone : ∀ (p : Fin 3 → Prop) [DecidablePred p], (∀ m, ¬ p m) →
        ∑ m : Fin 3, -p1V R (ar1 R m) * (if p m then eV R 4 else 0) = 0 := fun p _ hp ↦
      Finset.sum_eq_zero fun m _ ↦ by rw [ite_eq_right (hp m), mul_zero]
    simp_rw [hxRc, hyRc]
    rcases (by decide : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) k with rfl | rfl | rfl | rfl
    · change (vAlg R).d (p1V R (pA R (.rel1S 0) rfl)) = -(pVal R (D := D) ((spPhi σ).toAlgebraHom (sVal R (succH0 (withPin := true) R) .p0r (.r1c 0))) .p1r .e) + p1V R (xP R) * pVal R (D := D) ((spPhi σ).toAlgebraHom (sVal R (succH0 (withPin := true) R) .p0x (.r1c 0))) .p0 .e +
          p1V R (yP R) * pVal R (D := D) ((spPhi σ).toAlgebraHom (sVal R (succH0 (withPin := true) R) .p0y (.r1c 0))) .p0 .e - p1V R (ah0 R) * p1V R (ac R 0) -
          (p1V R (yP R) * (∑ m : Fin 3, -p1V R (ar1 R m) * (if m.castSucc = (0 : Fin 4) then eV R 4 else 0)) + p1V R (yP R * ah1 R) * 0 -
            (p1V R (xP R) * (∑ m : Fin 3, -p1V R (ar1 R m) * (if m.succ = (0 : Fin 4) then eV R 4 else 0)) + p1V R (xP R * ah1 R) * (-p1V R (acR R 0))))
      rw [hsval, hsval, hsval, hv0, hv0,
        hone (fun m ↦ m.castSucc = (0 : Fin 4)) 0 (by decide),
        hnone (fun m ↦ m.succ = (0 : Fin 4)) (by decide), vd_p1V_pA (.rel1S 0) rfl]
      simp only [p1LabelBoundary, p1V_sub, p1V_add, p1V_neg, p1V_mul, mul_zero, mul_neg, neg_mul, neg_neg, neg_zero, add_zero, zero_add, sub_zero, zero_sub, mul_assoc]; abel
    · change (vAlg R).d (-p1V R (pA R (.rel1S 1) rfl)) = -(pVal R (D := D) ((spPhi σ).toAlgebraHom (sVal R (succH0 (withPin := true) R) .p0r (.r1c 1))) .p1r .e) + p1V R (xP R) * pVal R (D := D) ((spPhi σ).toAlgebraHom (sVal R (succH0 (withPin := true) R) .p0x (.r1c 1))) .p0 .e +
          p1V R (yP R) * pVal R (D := D) ((spPhi σ).toAlgebraHom (sVal R (succH0 (withPin := true) R) .p0y (.r1c 1))) .p0 .e - p1V R (ah0 R) * p1V R (ac R 1) -
          (p1V R (yP R) * (∑ m : Fin 3, -p1V R (ar1 R m) * (if m.castSucc = (1 : Fin 4) then eV R 4 else 0)) + p1V R (yP R * ah1 R) * 0 -
            (p1V R (xP R) * (∑ m : Fin 3, -p1V R (ar1 R m) * (if m.succ = (1 : Fin 4) then eV R 4 else 0)) + p1V R (xP R * ah1 R) * (p1V R (acR R 1))))
      rw [hsval, hsval, hsval, hv0, hv0,
        hone (fun m ↦ m.castSucc = (1 : Fin 4)) 1 (by decide),
        hone (fun m ↦ m.succ = (1 : Fin 4)) 0 (by decide), vd_neg, vd_p1V_pA (.rel1S 1) rfl]
      simp only [p1LabelBoundary, p1V_sub, p1V_add, p1V_neg, p1V_mul, mul_zero, mul_neg, neg_mul, neg_neg, neg_zero, add_zero, zero_add, sub_zero, zero_sub, mul_assoc]; abel
    · change (vAlg R).d (-p1V R (pA R (.rel1S 2) rfl)) = -(pVal R (D := D) ((spPhi σ).toAlgebraHom (sVal R (succH0 (withPin := true) R) .p0r (.r1c 2))) .p1r .e) + p1V R (xP R) * pVal R (D := D) ((spPhi σ).toAlgebraHom (sVal R (succH0 (withPin := true) R) .p0x (.r1c 2))) .p0 .e +
          p1V R (yP R) * pVal R (D := D) ((spPhi σ).toAlgebraHom (sVal R (succH0 (withPin := true) R) .p0y (.r1c 2))) .p0 .e - p1V R (ah0 R) * p1V R (ac R 2) -
          (p1V R (yP R) * (∑ m : Fin 3, -p1V R (ar1 R m) * (if m.castSucc = (2 : Fin 4) then eV R 4 else 0)) + p1V R (yP R * ah1 R) * 0 -
            (p1V R (xP R) * (∑ m : Fin 3, -p1V R (ar1 R m) * (if m.succ = (2 : Fin 4) then eV R 4 else 0)) + p1V R (xP R * ah1 R) * (p1V R (acR R 2))))
      rw [hsval, hsval, hsval, hv0, hv0,
        hone (fun m ↦ m.castSucc = (2 : Fin 4)) 2 (by decide),
        hone (fun m ↦ m.succ = (2 : Fin 4)) 1 (by decide), vd_neg, vd_p1V_pA (.rel1S 2) rfl]
      simp only [p1LabelBoundary, p1V_sub, p1V_add, p1V_neg, p1V_mul, mul_zero, mul_neg, neg_mul, neg_neg, neg_zero, add_zero, zero_add, sub_zero, zero_sub, mul_assoc]; abel
    · change (vAlg R).d (-p1V R (pA R (.rel1S 3) rfl)) = -(pVal R (D := D) ((spPhi σ).toAlgebraHom (sVal R (succH0 (withPin := true) R) .p0r (.r1c 3))) .p1r .e) + p1V R (xP R) * pVal R (D := D) ((spPhi σ).toAlgebraHom (sVal R (succH0 (withPin := true) R) .p0x (.r1c 3))) .p0 .e +
          p1V R (yP R) * pVal R (D := D) ((spPhi σ).toAlgebraHom (sVal R (succH0 (withPin := true) R) .p0y (.r1c 3))) .p0 .e - p1V R (ah0 R) * p1V R (ac R 3) -
          (p1V R (yP R) * (∑ m : Fin 3, -p1V R (ar1 R m) * (if m.castSucc = (3 : Fin 4) then eV R 4 else 0)) + p1V R (yP R * ah1 R) * (-p1V R (acR R 4)) -
            (p1V R (xP R) * (∑ m : Fin 3, -p1V R (ar1 R m) * (if m.succ = (3 : Fin 4) then eV R 4 else 0)) + p1V R (xP R * ah1 R) * (p1V R (acR R 3))))
      rw [hsval, hsval, hsval, hv0, hv0,
        hnone (fun m ↦ m.castSucc = (3 : Fin 4)) (by decide),
        hone (fun m ↦ m.succ = (3 : Fin 4)) 2 (by decide), vd_neg, vd_p1V_pA (.rel1S 3) rfl]
      simp only [p1LabelBoundary, p1V_sub, p1V_add, p1V_neg, p1V_mul, mul_zero, mul_neg, neg_mul, neg_neg, neg_zero, add_zero, zero_add, sub_zero, zero_sub, mul_assoc]; abel
  · -- `mkSP .r1q .q1`
    have hxRc : ∀ m : Fin 3, TwistEnd.val (spData R D σ hSP.hv) ((spRho R D σ hSP.hv).toAlgebraHom (xR R)) (mkSP (.r0c m) .e) (mkSP .r1q .q1) = 0 := by
      intro m; rw [spRho_A_sToU (.kron 1 true) rfl rfl]
      rw [show sVal R (succXR (withPin := true) R) (.r0c m) .r1q = -(at_ R * aVR R m) by
        fin_cases m <;> (unfold succXR; simp [sVal_add, Fin.sum_univ_two, Fin.sum_univ_three, val_sSingle, SuccIdx.base, cut_e4,
          val_sSingle, SuccIdx.base, cut_xQ, val_sSingle, SuccIdx.base, cut_tq0R,
          val_sSingle, SuccIdx.base, cut_tvR_neg, cut_tvR]),
        map_neg, map_mul, hSP.basic.vzR 0 m, mul_zero, neg_zero]; rfl
    have hyRc : ∀ m : Fin 3, TwistEnd.val (spData R D σ hSP.hv) ((spRho R D σ hSP.hv).toAlgebraHom (yR R)) (mkSP (.r0c m) .e) (mkSP .r1q .q1) = 0 := by
      intro m; rw [spRho_A_sToU (.kron 1 false) rfl rfl]
      rw [show sVal R (succYR (withPin := true) R) (.r0c m) .r1q = 0 by
        fin_cases m <;> (unfold succYR; simp [sVal_add, Fin.sum_univ_two, Fin.sum_univ_three, val_sSingle, SuccIdx.base, cut_e4,
          val_sSingle, SuccIdx.base, cut_yQ, val_sSingle, SuccIdx.base, cut_tq1R_neg]),
        map_zero]; rfl
    simp only [hxRc, hyRc, mul_zero, Finset.sum_const_zero, zero_add]
    have hs_r : sVal R (succH0 (withPin := true) R) .p0r .r1q = succH0_r1q_r R := by succH0_table
    have hs_x : sVal R (succH0 (withPin := true) R) .p0x .r1q = 0 := by succH0_table
    have hs_y : sVal R (succH0 (withPin := true) R) .p0y .r1q = succH0_r1q_y R := by succH0_table
    rw [hs_r, hs_x, hs_y]
    have hphi_r : pVal R (D := D) ((spPhi σ).toAlgebraHom (succH0_r1q_r R)) .p1r .q1 = -predH1Qr R D H 1 := by
      rw [spPhi_succH0_r hSP, pV_neg]; exact congrArg Neg.neg val_H1XRRel2YQ
    have hphi_y : pVal R (D := D) ((spPhi σ).toAlgebraHom (succH0_r1q_y R)) .p0 .q1 = 0 := by
      rw [spPhi_succH0_y hSP]; rfl
    have hphi_x : pVal R (D := D) ((spPhi σ).toAlgebraHom 0) .p0 .q1 = 0 := hv0 _ _
    rw [hphi_r, hphi_x, hphi_y]
    -- Expand `∑ g', α h0 g' * δ g' (.r1q .q1)` over its 6 nonzero entries
    let S : Finset SPIdx := {mkSP (.r1a 2) .e, mkSP (.r1b 0) .e,
      mkSP (.r1c 0) .e, mkSP (.r1c 1) .e, mkSP (.r1c 2) .e, mkSP (.r1c 3) .e}
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun g' _ hg' ↦ by
      simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hg'
      rcases g' with ⟨⟨a, b⟩, hab⟩
      cases a with
      | r1a m =>
        cases b <;> try (simp [SuccIdx.base, PredIdx.vert] at hab; done)
        fin_cases m <;> first | exact zero_mul _ | exact absurd rfl hg'.1
      | r1b m =>
        cases b <;> try (simp [SuccIdx.base, PredIdx.vert] at hab; done)
        fin_cases m <;> first | exact zero_mul _ | exact absurd rfl hg'.2.1
      | r1c m =>
        cases b <;> try (simp [SuccIdx.base, PredIdx.vert] at hab; done)
        fin_cases m
        · exact absurd rfl hg'.2.2.1
        · exact absurd rfl hg'.2.2.2.1
        · exact absurd rfl hg'.2.2.2.2.1
        · exact absurd rfl hg'.2.2.2.2.2
      | _ => exact zero_mul _)]
    have hdA : ∀ k, (spData R D σ hSP.hv).δ (mkSP (.r1a k) .e) (mkSP .r1q .q1) = p1V R (at_ R * aq0 R k) :=
      fun k ↦ sp3_delta_r1q_pub hSP.basic _ rfl
    have hdB : ∀ k, (spData R D σ hSP.hv).δ (mkSP (.r1b k) .e) (mkSP .r1q .q1) = p1V R (at_ R * aq1 R k) :=
      fun k ↦ sp3_delta_r1q_pub hSP.basic _ rfl
    have hdC : ∀ k, (spData R D σ hSP.hv).δ (mkSP (.r1c k) .e) (mkSP .r1q .q1) = -p1V R (at_ R * aV R k) :=
      fun k ↦ sp3_delta_r1q_pub hSP.basic _ rfl
    simp only [S]
    rw [Finset.sum_insert (by simp [mkSP]), Finset.sum_insert (by simp [mkSP]), Finset.sum_insert (by simp [mkSP]),
      Finset.sum_insert (by simp [mkSP]), Finset.sum_insert (by simp [mkSP]), Finset.sum_singleton,
      hdA, hdB, hdC, hdC, hdC, hdC]
    change (vAlg R).d 0 - (D.inf.p0.h₀ * _ + (-D.zero.p1.h₀ * _ + (p1V R (pA R (.rel1S 0) rfl) * _ +
      (-p1V R (pA R (.rel1S 1) rfl) * _ + (-p1V R (pA R (.rel1S 2) rfl) * _ + -p1V R (pA R (.rel1S 3) rfl) * _))))) =
      _ - p1V R (ah0 R) * p1V R (ar2 R) - (p1V R (yP R * ah1 R) * 0 - p1V R (xP R * ah1 R) * 0)
    simp only [vd_zero, zero_sub, mul_zero, add_zero, sub_zero, neg_neg, predH1Qr, qpS, p1V_add, p1V_sub, p1V_mul,
      mul_neg, neg_mul, mul_assoc]
    abel

private lemma spRowEq_rel1S (hvR : ∀ l, isBasicSPLabel l = false → ∀ g, g.vert ≠ l.src → αRest l g = 0)
    (k : Fin 4) : SPRowEq hSP.hv hSP.basic (spAlphaBasic R D αRest) (.rel1S k) :=
  spRowEq_of_zero (fun _ ↦ rfl) fun g hg ↦ by
    obtain rfl := spIdx_eq_of_vert_4 hg
    have hα := fun l hl hb g' ↦ fox_A (αRest := αRest) (hv := hSP.hv) l hl hb g'
    rw [Finset.sum_eq_zero fun g' _ ↦ by rw [spRho_pA_zero (.rel1S k) rfl rfl, mul_zero],
      zero_sub, d_p1ArrowElem (.rel1S k) rfl]
    have hpr : ∀ (isP : Bool) (m : Fin 3),
        spProjFox R D σ hSP.hv (spAlphaBasic R D αRest) (pA R (.kron 0 isP) rfl * ar1 R m) (mkSP .e .e) = 0 := fun isP m ↦ by
      rw [spProjFox_mul_deg0_left (pA_gr (.kron 0 isP) rfl) (HasSpec.ofLabel R (.rel1 m) rfl).deg
        (fun x ↦ hα (.kron 0 isP) rfl (by cases isP <;> rfl) x), hα (.rel1 m) rfl rfl _]; exact mul_zero _
    have hphcR : ∀ (isP : Bool) (m : Fin 5),
        spProjFox R D σ hSP.hv (spAlphaBasic R D αRest) (pA R (.kron 0 isP) rfl * ah1 R * acR R m) (mkSP .e .e) = 0 := fun isP m ↦ by
      have hm : pA R (.kron 0 isP) rfl * ah1 R ∈ (p1Alg R true).grading 0 := by
        exact gmul rfl (pA_gr (.kron 0 isP) rfl) (c0_h1 R).spec.deg
      rw [spProjFox_mul_zero_right hm (HasSpec.ofLabel R (.cR m) rfl).deg (hα (.cR m) rfl rfl _)]
      refine Finset.sum_eq_zero fun g' _ ↦ ?_
      rw [spRho_A_zero (.cR m) rfl rfl, mul_zero]
    have hh0c : ∀ (m : Fin 4),
        spProjFox R D σ hSP.hv (spAlphaBasic R D αRest) (ah0 R * ac R m) (mkSP .e .e) =
          spAlphaBasic R D αRest .h0 (mkSP (.r1c m) .e) := fun m ↦ by
      rw [spProjFox_mul_zero_right (HasSpec.ofLabel R .h0 rfl).deg (c0_ac R m).spec.deg (hα (.c m) rfl rfl _),
        Finset.sum_eq_single (mkSP (.r1c m) .e) (fun g' _ hg' ↦ by
          rw [spRho_A_single (.c m) rfl (hs_eP1 R 4) rfl]
          by_cases h1 : g'.1.1 = .r1c m
          · rcases g' with ⟨⟨a, b⟩, hab⟩; dsimp only at h1; subst h1
            cases b <;> try (simp [SuccIdx.base, PredIdx.vert] at hab; done)
            exact absurd rfl hg'
          · simp [h1]) (by simp),
        hα .h0 rfl rfl _, spRho_A_single (.c m) rfl (hs_eP1 R 4) rfl, spPhi_eP1 hSP.hv 4, val_pIdem]
      simp only [mkSP, and_self, ↓reduceIte, PredIdx.vert, PredIdx.base]
      exact (spAlphaBasic_spec (hv := hSP.hv) αRest .h0 rfl (mkSP (.r1c m) .e)).2.right
    change -(p1V R (pA R (.rel1S k) rfl) * eV R 4) - _ = 0
    rw [show p1V R (pA R (.rel1S k) rfl) * eV R 4 = p1V R (pA R (.rel1S k) rfl) from (VSpec.ofHS (HasSpec.ofLabel R (.rel1S k) rfl)).right]
    have hA0 : spAlphaBasic R D αRest .h0 (mkSP (.r1c 0) .e) = p1V R (pA R (.rel1S 0) rfl) := rfl
    have hA1 : spAlphaBasic R D αRest .h0 (mkSP (.r1c 1) .e) = -p1V R (pA R (.rel1S 1) rfl) := rfl
    have hA2 : spAlphaBasic R D αRest .h0 (mkSP (.r1c 2) .e) = -p1V R (pA R (.rel1S 2) rfl) := rfl
    have hA3 : spAlphaBasic R D αRest .h0 (mkSP (.r1c 3) .e) = -p1V R (pA R (.rel1S 3) rfl) := rfl
    rcases (by decide : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) k with rfl | rfl | rfl | rfl
    · simp only [p1LabelBoundary, fox_sub, fox_add, fox_neg, hpr, hphcR, hh0c, hA0, hA1, hA2, hA3]; abel
    · simp only [p1LabelBoundary, fox_sub, fox_add, fox_neg, hpr, hphcR, hh0c, hA0, hA1, hA2, hA3]; abel
    · simp only [p1LabelBoundary, fox_sub, fox_add, fox_neg, hpr, hphcR, hh0c, hA0, hA1, hA2, hA3]; abel
    · simp only [p1LabelBoundary, fox_sub, fox_add, fox_neg, hpr, hphcR, hh0c, hA0, hA1, hA2, hA3]; abel

/-- Master verification of `SPRowEq` for every Group A and Group B label (`isBasicSPLabel l = true`). -/
theorem spAlphaBasic_rowEq (hvR : ∀ l, isBasicSPLabel l = false → ∀ g, g.vert ≠ l.src → αRest l g = 0)
    (l : P1Label) (hl : isBasicSPLabel l = true) :
    SPRowEq hSP.hv hSP.basic (spAlphaBasic R D αRest) l := by
  cases l with
  | kron b isX =>
    fin_cases b <;> cases isX
    · exact spRowEq_yP hSP
    · exact spRowEq_xP hSP
    · exact spRowEq_yR hSP
    · exact spRowEq_xR hSP
    · exact spRowEq_yQ hSP
    · exact spRowEq_xQ hSP
  | h1 => exact spRowEq_h1 hSP
  | h0 => exact spRowEq_h0 hSP hvR
  | abv w k =>
    fin_cases w
    · exact spRowEq_a hSP k
    · exact spRowEq_b hSP k
    · simp [isBasicSPLabel] at hl
  | abvR w k =>
    fin_cases w
    · exact (spRowEq_abvR_cR hSP).1 k
    · exact (spRowEq_abvR_cR hSP).2.1 k
    · simp [isBasicSPLabel] at hl
  | c k => exact spRowEq_c hSP k
  | cR k => exact (spRowEq_abvR_cR hSP).2.2 k
  | mn w =>
    fin_cases w
    · exact spRowEq_M hSP
    · exact spRowEq_N hSP
  | mnR w isX => exact spRowEq_mnR hSP hvR w isX
  | t => exact spRowEq_t hSP
  | g => exact spRowEq_g hSP
  | eta => exact spRowEq_eta hSP
  | q w k => exact spRowEq_q hSP w k
  | qR w k => exact (spRowEq_qR_vzR hSP hvR).1 w k
  | vz w k => exact spRowEq_vz hSP w k
  | vzR w k => exact (spRowEq_qR_vzR hSP hvR).2 w k
  | rel1 k => exact spRowEq_rel1 hSP hvR k
  | rel1S k => exact spRowEq_rel1S hSP hvR k
  | rel2 => exact spRowEq_rel2 hSP hvR
  | rel2S => exact spRowEq_rel2S hSP hvR
  | _ => simp [isBasicSPLabel] at hl

end GroupB

end IntegralARC.ProjectiveLine

