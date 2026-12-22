/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.PredNu
public import IntegralARC.ProjectiveLine.PredTests
public import IntegralARC.ProjectiveLine.PredTri1
public import IntegralARC.ProjectiveLine.Diagram

/-! # Base Predecessor DG Algebra Homomorphism `p1PredBaseHom`

Assembles the full DG algebra homomorphism
`p1PredBaseHom R D H R4 I N : (p1Alg R true).Hom (TwistEnd.dga (p1PredData R D))`
via `quiverEvalToDGAHom` from a compatible tuple `(D, H, R4, I, N)` (where `N : PredNuFullData R D H I`).

Exports:
- `p1PredLabelImg`: explicit assignment of every `P1Label` in `PMat R D`,
- `p1PredBaseHom`: the base DG algebra homomorphism `p1Alg R true → TwistEnd.dga (p1PredData R D)`,
- `p1PredBaseHom_vertexMap`: `P1PredDiagVertexMap R D (p1PredBaseHom R D H R4 I N)`,
- `p1PredBaseHom_basicAgree`: `PredBasicAgree R D H (p1PredBaseHom R D H R4 I N)`,
- Exact evaluation lemmas on idempotents and all arrow labels (`p1PredBaseHom_idem`,
  `p1PredBaseHom_pA`, `p1PredBaseHom_aEta`, `p1PredBaseHom_ofArrow`, plus named lemmas for
  `t, g, eta, nu, nuR, rel1, rel1S, rel2S, rel3, rel3S, rel4, rel4S, rel4U, rel4W, rel5, rel5S,
  rel6, rel6S, rel7_1, rel7_0, rel7S, qR, vzR`).
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift IntegralARC.Kernel IntegralARC.Kernel.TwistCol
open scoped BigOperators

/-! ## Section 1: Label image in `PMat R D` -/

section LabelImg

variable (R : Type) [CommRing R] (D : PredData R) (H : PredHData R D) (R4 : PredRel4Data R D)
  (I : PredIotaData R D) (N : PredNuFullData R D H I)

/-- Image of every `P1Label` in `PMat R D := TwistEnd.Mat (p1PredData R D)`. -/
def p1PredLabelImg : P1Label → PMat R D
  | .kron 0 true => predXP R D
  | .kron 0 false => predYP R D
  | .kron 1 true => predXR R D
  | .kron 1 false => predYR R D
  | .kron 2 true => predXQ R D
  | .kron 2 false => predYQ R D
  | .h1 => predH1 R D H
  | .h0 => predH0 R D
  | .iota1 => predIota1 R D I
  | .iota00 => predIota00 R D I
  | .iota01 => predIota01 R D I
  | .iotaR0 => predIotaR0 R D
  | .iotaRX => predIotaRX R D
  | .iotaRY => predIotaRY R D
  | .abv 0 k => predA R D k
  | .abv 1 k => predB R D k
  | .abv 2 k => N.nu k
  | .abvR 0 _ => 0
  | .abvR 1 _ => 0
  | .abvR 2 k => N.nuR k
  | .c k => predC R D k
  | .cR _ => 0
  | .mn 0 => predM R D
  | .mn 1 => predN R D
  | .mnR 0 isX => predMR R D isX
  | .mnR 1 isX => predNR R D isX
  | .t => predT R D
  | .g => predG R D
  | .eta => predEta R D
  | .q 0 k => predQ0Mat R D k
  | .q 1 k => predQ1Mat R D k
  | .qR _ _ => 0
  | .vz 0 k => predVMat R D k
  | .vz 1 k => predZMat R D k
  | .vzR _ _ => 0
  | .rel1 _ => 0
  | .rel1S _ => 0
  | .rel2 => predRel2 R D
  | .rel2S => 0
  | .rel3 k => N.rel3 k
  | .rel3S k => N.rel3S k
  | .rel4 k => predRel4 R D R4 k
  | .rel4S _ => 0
  | .rel4U _ => 0
  | .rel4W => 0
  | .rel5 k => predRel5 R D k
  | .rel5S k => predRel5S R D k
  | .rel6 k => N.rel6 k
  | .rel6S k => N.rel6S k
  | .rel7_1 => predRel7_1 R D H I
  | .rel7_0 => predRel7_0 R D I
  | .rel7S b => predRel7S R D b

end LabelImg

/-! ## Section 2: Idempotent cuts and homogeneous degree -/

section CutsAndMem

variable {R : Type} [CommRing R] {D : PredData R} {H : PredHData R D} {R4 : PredRel4Data R D}
  {I : PredIotaData R D} (N : PredNuFullData R D H I)

private lemma pSingle_cut_both (a b : PredIdx) (x : (vAlg R).A) {u v : Fin 8}
    (ha : a.vert = u := by rfl) (hb : b.vert = v := by rfl) :
    pIdem R (D := D) u * pSingle R a b x = pSingle R a b x ∧
    pSingle R (D := D) a b x * pIdem R v = pSingle R a b x :=
  ⟨by rw [pIdem_mul_pSingle_left, ite_eq_left ha], by rw [pSingle_mul_pIdem_right, ite_eq_left hb]⟩

private lemma cut_add {u v : Fin 8} {M₁ M₂ : PMat R D}
    (h₁ : pIdem R u * M₁ = M₁ ∧ M₁ * pIdem R v = M₁)
    (h₂ : pIdem R u * M₂ = M₂ ∧ M₂ * pIdem R v = M₂) :
    pIdem R u * (M₁ + M₂) = M₁ + M₂ ∧ (M₁ + M₂) * pIdem R v = M₁ + M₂ :=
  ⟨by rw [mul_add, h₁.1, h₂.1], by rw [add_mul, h₁.2, h₂.2]⟩

private lemma cut_zero {u v : Fin 8} :
    pIdem R (D := D) u * (0 : PMat R D) = 0 ∧ (0 : PMat R D) * pIdem R v = 0 :=
  ⟨mul_zero _, zero_mul _⟩

private lemma cut_sum {ι : Type} (s : Finset ι) {u v : Fin 8} (f : ι → PMat R D)
    (hf : ∀ i ∈ s, pIdem R u * f i = f i ∧ f i * pIdem R v = f i) :
    pIdem R u * (∑ i ∈ s, f i) = ∑ i ∈ s, f i ∧ (∑ i ∈ s, f i) * pIdem R v = ∑ i ∈ s, f i :=
  ⟨by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i hi ↦ (hf i hi).1,
   by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i hi ↦ (hf i hi).2⟩

private lemma mkP1Mat_cut (b : PredIdx) (fx fy s : (vAlg R).A) {v : Fin 8}
    (hb : b.vert = v := by rfl) :
    pIdem R (D := D) 1 * mkP1Mat R D b fx fy s = mkP1Mat R D b fx fy s ∧
    mkP1Mat R D b fx fy s * pIdem R v = mkP1Mat R D b fx fy s := by
  unfold mkP1Mat
  exact cut_add (cut_add (pSingle_cut_both .p1x b fx rfl hb) (pSingle_cut_both .p1y b fy rfl hb))
    (pSingle_cut_both .p1r b s rfl hb)

private lemma mkQMat_cut (f : PredQIdx → (vAlg R).A) :
    pIdem R (D := D) 5 * mkQMat R D f = mkQMat R D f ∧
    mkQMat R D f * pIdem R 6 = mkQMat R D f := by
  unfold mkQMat
  exact cut_add (cut_add (pSingle_cut_both .h .q0x _ rfl rfl) (pSingle_cut_both .h .q0y _ rfl rfl))
    (pSingle_cut_both .h .q0r _ rfl rfl)

set_option maxHeartbeats 800000 in
lemma p1PredLabelImg_cut (l : P1Label) :
    pIdem R (D := D) l.tgt * p1PredLabelImg R D H R4 I N l = p1PredLabelImg R D H R4 I N l ∧
    p1PredLabelImg R D H R4 I N l * pIdem R l.src = p1PredLabelImg R D H R4 I N l := by
  cases l with
  | kron b isX =>
    fin_cases b <;> cases isX
    · exact pSingle_cut_both .p0 .p1y _
    · exact pSingle_cut_both .p0 .p1x _
    · unfold p1PredLabelImg predYR
      exact cut_add (cut_add (cut_add (cut_add (cut_add
        (cut_sum _ _ fun k _ ↦ pSingle_cut_both (.r0a k) (.r1a k.succ) _ rfl rfl)
        (cut_sum _ _ fun k _ ↦ pSingle_cut_both (.r0b k) (.r1b k.succ) _ rfl rfl))
        (cut_sum _ _ fun k _ ↦ pSingle_cut_both (.r0c k) (.r1c k.succ) _ rfl rfl))
        (pSingle_cut_both (.r0q 1) .r1qx _ rfl rfl))
        (pSingle_cut_both (.r0q 2) .r1qy _ rfl rfl))
        (pSingle_cut_both (.r0qr 1) .r1qr _ rfl rfl)
    · unfold p1PredLabelImg predXR
      exact cut_add (cut_add (cut_add (cut_add (cut_add
        (cut_sum _ _ fun k _ ↦ pSingle_cut_both (.r0a k) (.r1a k.castSucc) _ rfl rfl)
        (cut_sum _ _ fun k _ ↦ pSingle_cut_both (.r0b k) (.r1b k.castSucc) _ rfl rfl))
        (cut_sum _ _ fun k _ ↦ pSingle_cut_both (.r0c k) (.r1c k.castSucc) _ rfl rfl))
        (pSingle_cut_both (.r0q 0) .r1qx _ rfl rfl))
        (pSingle_cut_both (.r0q 1) .r1qy _ rfl rfl))
        (pSingle_cut_both (.r0qr 0) .r1qr _ rfl rfl)
    · exact pSingle_cut_both .q0y .q1 _
    · exact pSingle_cut_both .q0x .q1 _
  | h1 =>
    unfold p1PredLabelImg predH1
    exact cut_add (cut_add (cut_add (cut_add (cut_add
      (mkP1Mat_cut (.r0a 0) _ _ _ rfl)
      (mkP1Mat_cut (.r0a 1) _ _ _ rfl))
      (mkP1Mat_cut (.r0b 0) _ _ _ rfl))
      (mkP1Mat_cut (.r0b 1) _ _ _ rfl))
      (cut_sum _ _ fun k _ ↦ mkP1Mat_cut (.r0q k) _ _ _ rfl))
      (cut_sum _ _ fun k _ ↦ mkP1Mat_cut (.r0qr k) _ _ _ rfl)
  | h0 =>
    unfold p1PredLabelImg predH0
    exact cut_add (pSingle_cut_both .p0 (.r1a 2) _) (pSingle_cut_both .p0 (.r1b 0) _)
  | iota1 =>
    unfold p1PredLabelImg predIota1
    exact cut_add (cut_add (cut_add (cut_add (cut_add (cut_add (cut_add (cut_add (cut_add (cut_add (cut_add (cut_add
      (mkP1Mat_cut (.r1a 0) _ _ _ rfl) (mkP1Mat_cut (.r1a 1) _ _ _ rfl))
      (mkP1Mat_cut (.r1a 2) _ _ _ rfl)) (mkP1Mat_cut (.r1b 0) _ _ _ rfl))
      (mkP1Mat_cut (.r1b 1) _ _ _ rfl)) (mkP1Mat_cut (.r1b 2) _ _ _ rfl))
      (mkP1Mat_cut (.r1c 0) _ _ _ rfl)) (mkP1Mat_cut (.r1c 1) _ _ _ rfl))
      (mkP1Mat_cut (.r1c 2) _ _ _ rfl)) (mkP1Mat_cut (.r1c 3) _ _ _ rfl))
      (mkP1Mat_cut .r1qx _ _ _ rfl)) (mkP1Mat_cut .r1qy _ _ _ rfl))
      (mkP1Mat_cut .r1qr _ _ _ rfl)
  | iota00 =>
    unfold p1PredLabelImg predIota00
    exact cut_add (cut_add (cut_add (cut_add (cut_add (cut_add (cut_add (cut_add (pSingle_cut_both .p0 (.r0a 1) _)
      (pSingle_cut_both .p0 (.r0b 1) _))
      (pSingle_cut_both .p0 (.r0c 1) _))
      (pSingle_cut_both .p0 (.r0c 2) _))
      (pSingle_cut_both .p0 (.r0q 0) _))
      (pSingle_cut_both .p0 (.r0q 1) _))
      (pSingle_cut_both .p0 (.r0q 2) _))
      (pSingle_cut_both .p0 (.r0qr 0) _))
      (pSingle_cut_both .p0 (.r0qr 1) _)
  | iota01 =>
    unfold p1PredLabelImg predIota01
    exact cut_add (cut_add (cut_add (cut_add (cut_add (cut_add (cut_add (cut_add (pSingle_cut_both .p0 (.r0a 0) _)
      (pSingle_cut_both .p0 (.r0b 0) _))
      (pSingle_cut_both .p0 (.r0c 0) _))
      (pSingle_cut_both .p0 (.r0c 1) _))
      (pSingle_cut_both .p0 (.r0q 0) _))
      (pSingle_cut_both .p0 (.r0q 1) _))
      (pSingle_cut_both .p0 (.r0q 2) _))
      (pSingle_cut_both .p0 (.r0qr 0) _))
      (pSingle_cut_both .p0 (.r0qr 1) _)
  | iotaR0 => exact cut_zero
  | iotaRX =>
    unfold p1PredLabelImg predIotaRX
    exact cut_add (cut_add (cut_add (cut_add (pSingle_cut_both .p0 (.r1a 1) _)
      (pSingle_cut_both .p0 (.r1a 2) _))
      (pSingle_cut_both .p0 (.r1b 1) _))
      (pSingle_cut_both .p0 (.r1c 2) _))
      (pSingle_cut_both .p0 (.r1c 3) _)
  | iotaRY => exact pSingle_cut_both .p0 (.r1b 1) _
  | abv w k =>
    fin_cases w
    · exact pSingle_cut_both (.r1a k) .e _
    · exact pSingle_cut_both (.r1b k) .e _
    · exact N.nu_cut k
  | abvR w k =>
    fin_cases w
    · exact cut_zero
    · exact cut_zero
    · exact N.nuR_cut k
  | c k => exact pSingle_cut_both (.r1c k) .e _
  | cR _ => exact cut_zero
  | mn w =>
    fin_cases w
    · exact mkP1Mat_cut .e _ _ _ rfl
    · exact mkP1Mat_cut .e _ _ _ rfl
  | mnR w isX =>
    fin_cases w <;> cases isX
    · exact cut_zero
    · exact pSingle_cut_both .p0 .e _
    · exact pSingle_cut_both .p0 .e _
    · exact cut_zero
  | t | g | eta => exact pSingle_cut_both .e .h _
  | q w k => fin_cases w <;> exact mkQMat_cut _
  | qR _ _ => exact cut_zero
  | vz w k => fin_cases w <;> exact mkQMat_cut _
  | vzR _ _ => exact cut_zero
  | rel1 _ | rel1S _ => exact cut_zero
  | rel2 =>
    unfold p1PredLabelImg predRel2
    exact cut_add (cut_add (pSingle_cut_both .r1qx .q0x _) (pSingle_cut_both .r1qy .q0y _))
      (pSingle_cut_both .r1qr .q0r _)
  | rel2S => exact cut_zero
  | rel3 k => exact N.rel3_cut k
  | rel3S k => exact N.rel3S_cut k
  | rel4 k =>
    unfold p1PredLabelImg predRel4
    exact cut_add (cut_add (mkP1Mat_cut .q0x _ _ _ rfl) (mkP1Mat_cut .q0y _ _ _ rfl))
      (mkP1Mat_cut .q0r _ _ _ rfl)
  | rel4S _ | rel4U _ | rel4W => exact cut_zero
  | rel5 k => fin_cases k <;> exact mkP1Mat_cut .h _ _ _ rfl
  | rel5S k =>
    fin_cases k
    · exact cut_zero
    · exact cut_zero
    · exact pSingle_cut_both .p0 .h _
    · exact pSingle_cut_both .p0 .h _
    · exact cut_zero
    · exact cut_zero
  | rel6 k => exact N.rel6_cut k
  | rel6S k => exact N.rel6S_cut k
  | rel7_1 =>
    unfold p1PredLabelImg predRel7_1
    exact cut_add (cut_add (mkP1Mat_cut .q0x _ _ _ rfl) (mkP1Mat_cut .q0y _ _ _ rfl))
      (mkP1Mat_cut .q0r _ _ _ rfl)
  | rel7_0 =>
    unfold p1PredLabelImg predRel7_0
    exact cut_add (cut_add (pSingle_cut_both .p0 .q0x _) (pSingle_cut_both .p0 .q0y _))
      (pSingle_cut_both .p0 .q0r _)
  | rel7S _ => exact cut_zero

lemma p1PredLabelImg_mem (l : P1Label) :
    p1PredLabelImg R D H R4 I N l ∈ TwistEnd.gr (p1PredData R D) l.deg := by
  cases l with
  | kron b isX =>
    fin_cases b <;> cases isX
    · exact predYP_mem R D
    · exact predXP_mem R D
    · exact predYR_mem R D
    · exact predXR_mem R D
    · exact predYQ_mem R D
    · exact predXQ_mem R D
  | h1 => exact predH1_mem R D H
  | h0 => exact predH0_mem R D
  | iota1 => exact predIota1_mem R D I
  | iota00 => exact predIota00_mem R D I
  | iota01 => exact predIota01_mem R D I
  | iotaR0 => exact predIotaR0_mem R D
  | iotaRX => exact predIotaRX_mem R D
  | iotaRY => exact predIotaRY_mem R D
  | abv w k =>
    fin_cases w
    · exact predA_mem R D k
    · exact predB_mem R D k
    · exact N.nu_mem k
  | abvR w k =>
    fin_cases w
    · exact Submodule.zero_mem _
    · exact Submodule.zero_mem _
    · exact N.nuR_mem k
  | c k => exact predC_mem R D k
  | cR _ => exact Submodule.zero_mem _
  | mn w =>
    fin_cases w
    · exact predM_mem R D
    · exact predN_mem R D
  | mnR w isX =>
    fin_cases w
    · exact predMR_mem R D isX
    · exact predNR_mem R D isX
  | t => exact predT_mem R D
  | g => exact predG_mem R D
  | eta => exact predEta_mem R D
  | q w k =>
    fin_cases w
    · exact predQ0Mat_mem R D k
    · exact predQ1Mat_mem R D k
  | qR _ _ => exact Submodule.zero_mem _
  | vz w k =>
    fin_cases w
    · exact predVMat_mem R D k
    · exact predZMat_mem R D k
  | vzR _ _ => exact Submodule.zero_mem _
  | rel1 _ | rel1S _ => exact Submodule.zero_mem _
  | rel2 => exact predRel2_mem R D
  | rel2S => exact Submodule.zero_mem _
  | rel3 k => exact N.rel3_mem k
  | rel3S k => exact N.rel3S_mem k
  | rel4 k => exact predRel4_mem R D R4 k
  | rel4S _ | rel4U _ | rel4W => exact Submodule.zero_mem _
  | rel5 k => exact predRel5_mem R D k
  | rel5S k => exact predRel5S_mem R D k
  | rel6 k => exact N.rel6_mem k
  | rel6S k => exact N.rel6S_mem k
  | rel7_1 => exact predRel7_1_mem R D H I
  | rel7_0 => exact predRel7_0_mem R D I
  | rel7S b => exact predRel7S_mem R D b

end CutsAndMem

/-! ## Section 3: Quiver evaluation and boundary compatibility -/

section BaseEval

variable (R : Type) [CommRing R] (D : PredData R) (H : PredHData R D) (R4 : PredRel4Data R D)
  (I : PredIotaData R D) (N : PredNuFullData R D H I)

lemma pIdem_ortho :
    CompleteOrthogonalIdempotents (fun v : Fin 8 ↦ pIdem R (D := D) v) where
  idem := fun v ↦ pIdem_idem R v
  ortho := fun _ _ h ↦ pIdem_mul_ne R h
  complete := sum_pIdem R

/-- `QuiverEvaluation` of `p1DiagQuiver true` into `TwistEnd.dga (p1PredData R D)`. -/
def p1PredBaseEval :
    @QuiverEvaluation R _ 8 (p1DiagQuiver true) (PMat R D) _ _ :=
  @QuiverEvaluation.mk R _ 8 (p1DiagQuiver true) (PMat R D) _ _
    (fun v ↦ pIdem R (D := D) v)
    (pIdem_ortho R D)
    (fun a ↦ p1PredLabelImg R D H R4 I N a.1)
    (fun ⟨l, _, _, ht⟩ ↦ by cases ht; exact (p1PredLabelImg_cut N l).1)
    (fun ⟨l, _, hs, _⟩ ↦ by cases hs; exact (p1PredLabelImg_cut N l).2)

/-- The algebra homomorphism underlying `p1PredBaseEval`. -/
abbrev predBaseEv : pathAlgebra R (P1V true) →ₐ[R] PMat R D :=
  @QuiverEvaluation.algHom R _ 8 (p1DiagQuiver true) _ _ _ (p1PredBaseEval R D H R4 I N)

private lemma baseEv_pA (l : P1Label) (hl : l.isPin = false) :
    predBaseEv R D H R4 I N (pA (withPin := true) R l hl) =
      p1PredLabelImg R D H R4 I N l :=
  @QuiverEvaluation.algHom_arrow R _ 8 (p1DiagQuiver true) _ _ _
    (p1PredBaseEval R D H R4 I N) l.src l.tgt ⟨l, Or.inr hl, rfl, rfl⟩

private lemma baseEv_pa0 :
    predBaseEv R D H R4 I N (pa0 (withPin := true) R) = predPa0 R D := by
  unfold pa0; simp only [map_mul, baseEv_pA, p1PredLabelImg]
  exact (predH1_mul_predPa R D H).1

private lemma baseEv_pa1 :
    predBaseEv R D H R4 I N (pa1 (withPin := true) R) = predPa1 R D := by
  unfold pa1; simp only [map_mul, baseEv_pA, p1PredLabelImg]
  exact (predH1_mul_predPa R D H).2.1

private lemma baseEv_pb0 :
    predBaseEv R D H R4 I N (pb0 (withPin := true) R) = predPb0 R D := by
  unfold pb0; simp only [map_mul, baseEv_pA, p1PredLabelImg]
  exact (predH1_mul_predPa R D H).2.2.1

private lemma baseEv_pb1 :
    predBaseEv R D H R4 I N (pb1 (withPin := true) R) = predPb1 R D := by
  unfold pb1; simp only [map_mul, baseEv_pA, p1PredLabelImg]
  exact (predH1_mul_predPa R D H).2.2.2

private lemma baseEv_spa0 :
    predBaseEv R D H R4 I N (spa0 (withPin := true) R) = predSpa0 R D := by
  unfold spa0; simp only [map_add, map_mul, baseEv_pA, p1PredLabelImg, mul_zero, add_zero]
  exact (predH0_mul_predSpa R D).1

private lemma baseEv_spa1 :
    predBaseEv R D H R4 I N (spa1 (withPin := true) R) = predSpa1 R D := by
  unfold spa1; simp only [map_add, map_neg, map_mul, baseEv_pA, p1PredLabelImg, mul_zero, add_zero]
  exact (predH0_mul_predSpa R D).2.1

private lemma baseEv_spa2 :
    predBaseEv R D H R4 I N (spa2 (withPin := true) R) = predSpa2 R D := by
  unfold spa2; simp only [map_add, map_neg, map_mul, baseEv_pA, p1PredLabelImg, mul_zero, add_zero]
  exact (predH0_mul_predSpa R D).2.2.1

private lemma baseEv_spb0 :
    predBaseEv R D H R4 I N (spb0 (withPin := true) R) = predSpb0 R D := by
  unfold spb0; simp only [map_add, map_mul, baseEv_pA, p1PredLabelImg, mul_zero, add_zero]
  exact (predH0_mul_predSpa R D).2.2.2.1

private lemma baseEv_spb1 :
    predBaseEv R D H R4 I N (spb1 (withPin := true) R) = predSpb1 R D := by
  unfold spb1; simp only [map_add, map_neg, map_mul, baseEv_pA, p1PredLabelImg, mul_zero, add_zero]
  exact (predH0_mul_predSpa R D).2.2.2.2.1

private lemma baseEv_spb2 :
    predBaseEv R D H R4 I N (spb2 (withPin := true) R) = predSpb2 R D := by
  unfold spb2; simp only [map_add, map_neg, map_mul, baseEv_pA, p1PredLabelImg, mul_zero, add_zero]
  exact (predH0_mul_predSpa R D).2.2.2.2.2

set_option maxHeartbeats 800000 in
/-- Differential compatibility on every arrow of `p1DiagQuiver true`. -/
lemma p1PredBaseEval_boundary {i j : Fin 8}
    (a : @Quiver.Hom (Fin 8) (p1DiagQuiver true) i j) :
    pD R (p1PredLabelImg R D H R4 I N a.1) =
      predBaseEv R D H R4 I N (p1LabelBoundary (withPin := true) R a.1) := by
  rcases a with ⟨l, _, _, _⟩
  cases l with
  | kron b isX =>
    fin_cases b <;> cases isX
    · simp only [p1PredLabelImg, p1LabelBoundary, pD_predYP, map_zero]
    · simp only [p1PredLabelImg, p1LabelBoundary, pD_predXP, map_zero]
    · simp only [p1PredLabelImg, p1LabelBoundary, pD_predYR, map_zero]
    · simp only [p1PredLabelImg, p1LabelBoundary, pD_predXR, map_zero]
    · simp only [p1PredLabelImg, p1LabelBoundary, pD_predYQ, map_zero]
    · simp only [p1PredLabelImg, p1LabelBoundary, pD_predXQ, map_zero]
  | h1 => simp only [p1PredLabelImg, p1LabelBoundary, pD_predH1, map_zero]
  | h0 => simp only [p1PredLabelImg, p1LabelBoundary, pD_predH0 R D H, map_sub, map_mul, baseEv_pA]
  | iota1 => simp only [p1PredLabelImg, p1LabelBoundary, pD_predIota1, map_zero]
  | iota00 => simp only [p1PredLabelImg, p1LabelBoundary, pD_predIota00, map_zero]
  | iota01 => simp only [p1PredLabelImg, p1LabelBoundary, pD_predIota01, map_zero]
  | iotaR0 =>
    simp only [p1PredLabelImg, p1LabelBoundary, pD_predIotaR0 R D I, map_sub, map_mul, baseEv_pA]
  | iotaRX =>
    simp only [p1PredLabelImg, p1LabelBoundary, pD_predIotaRX R D I, map_sub, map_mul, baseEv_pA]
  | iotaRY =>
    simp only [p1PredLabelImg, p1LabelBoundary, pD_predIotaRY R D I, map_sub, map_mul, baseEv_pA]
  | abv w k =>
    fin_cases w
    · simp only [p1PredLabelImg, p1LabelBoundary, pD_predA, map_zero]
    · simp only [p1PredLabelImg, p1LabelBoundary, pD_predB, map_zero]
    · simp only [p1PredLabelImg, p1LabelBoundary, N.d_nu, map_zero]
  | abvR w k =>
    fin_cases w <;> fin_cases k
    · simp only [p1PredLabelImg, p1LabelBoundary, pD_zero, map_mul, baseEv_pA, Fin.isValue]
      exact (predYR_mul_predA0 R D).symm
    · simp only [p1PredLabelImg, p1LabelBoundary, pD_zero, map_sub, map_mul, baseEv_pA, Fin.isValue]
      rw [show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl,
          show (1 : Fin 3) = (0 : Fin 2).succ from rfl,
          predXR_mul_predA, predYR_mul_predA, sub_self]
    · simp only [p1PredLabelImg, p1LabelBoundary, pD_zero, map_sub, map_mul, baseEv_pA, Fin.isValue]
      rw [show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl,
          show (2 : Fin 3) = (1 : Fin 2).succ from rfl,
          predXR_mul_predA, predYR_mul_predA, sub_self]
    · simp only [p1PredLabelImg, p1LabelBoundary, pD_zero, map_mul, baseEv_pA, Fin.isValue]
      exact (predXR_mul_predA2 R D).symm
    · simp only [p1PredLabelImg, p1LabelBoundary, pD_zero, map_mul, baseEv_pA, Fin.isValue]
      exact (predYR_mul_predB0 R D).symm
    · simp only [p1PredLabelImg, p1LabelBoundary, pD_zero, map_sub, map_mul, baseEv_pA, Fin.isValue]
      rw [show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl,
          show (1 : Fin 3) = (0 : Fin 2).succ from rfl,
          predXR_mul_predB, predYR_mul_predB, sub_self]
    · simp only [p1PredLabelImg, p1LabelBoundary, pD_zero, map_sub, map_mul, baseEv_pA, Fin.isValue]
      rw [show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl,
          show (2 : Fin 3) = (1 : Fin 2).succ from rfl,
          predXR_mul_predB, predYR_mul_predB, sub_self]
    · simp only [p1PredLabelImg, p1LabelBoundary, pD_zero, map_mul, baseEv_pA, Fin.isValue]
      exact (predXR_mul_predB2 R D).symm
    · simpa only [p1PredLabelImg, p1LabelBoundary, map_mul, baseEv_pA, Fin.zero_eta, Fin.isValue] using N.d_nuR0
    · simpa only [p1PredLabelImg, p1LabelBoundary, map_sub, map_mul, baseEv_pA, Fin.mk_one, Fin.isValue] using N.d_nuR1
    · simpa only [p1PredLabelImg, p1LabelBoundary, map_sub, map_mul, baseEv_pA, Fin.reduceFinMk, Fin.isValue] using N.d_nuR2
    · simpa only [p1PredLabelImg, p1LabelBoundary, map_mul, baseEv_pA, Fin.reduceFinMk, Fin.isValue] using N.d_nuR3
  | c k => simp only [p1PredLabelImg, p1LabelBoundary, pD_predC, map_zero]
  | cR k =>
    fin_cases k
    · simp only [p1PredLabelImg, p1LabelBoundary, pD_zero, map_mul, baseEv_pA, Fin.isValue]
      exact (predYR_mul_predC0 R D).symm
    · simp only [p1PredLabelImg, p1LabelBoundary, pD_zero, map_sub, map_mul, baseEv_pA, Fin.isValue]
      rw [show (0 : Fin 4) = (0 : Fin 3).castSucc from rfl,
          show (1 : Fin 4) = (0 : Fin 3).succ from rfl,
          predXR_mul_predC, predYR_mul_predC, sub_self]
    · simp only [p1PredLabelImg, p1LabelBoundary, pD_zero, map_sub, map_mul, baseEv_pA, Fin.isValue]
      rw [show (1 : Fin 4) = (1 : Fin 3).castSucc from rfl,
          show (2 : Fin 4) = (1 : Fin 3).succ from rfl,
          predXR_mul_predC, predYR_mul_predC, sub_self]
    · simp only [p1PredLabelImg, p1LabelBoundary, pD_zero, map_sub, map_mul, baseEv_pA, Fin.isValue]
      rw [show (2 : Fin 4) = (2 : Fin 3).castSucc from rfl,
          show (3 : Fin 4) = (2 : Fin 3).succ from rfl,
          predXR_mul_predC, predYR_mul_predC, sub_self]
    · simp only [p1PredLabelImg, p1LabelBoundary, pD_zero, map_mul, baseEv_pA, Fin.isValue]
      exact (predXR_mul_predC3 R D).symm
  | mn w =>
    fin_cases w
    · simp only [p1PredLabelImg, p1LabelBoundary, pD_predM, map_zero]
    · simp only [p1PredLabelImg, p1LabelBoundary, pD_predN, map_zero]
  | mnR w isX =>
    fin_cases w <;> cases isX
    · simp only [p1PredLabelImg, p1LabelBoundary, pD_predMR_false, map_mul, baseEv_pA]
    · simp only [p1PredLabelImg, p1LabelBoundary, pD_predMR_true, map_mul, baseEv_pA]
    · simp only [p1PredLabelImg, p1LabelBoundary, pD_predNR_false, map_mul, baseEv_pA]
    · simp only [p1PredLabelImg, p1LabelBoundary, pD_predNR_true, map_mul, baseEv_pA]
  | t => simp only [p1PredLabelImg, p1LabelBoundary, pD_predT, map_zero]
  | g => simp only [p1PredLabelImg, p1LabelBoundary, pD_predG, map_zero]
  | eta => simp only [p1PredLabelImg, p1LabelBoundary, pD_predEta, map_sub, baseEv_pA]
  | q w k =>
    fin_cases w
    · simp only [p1PredLabelImg, p1LabelBoundary, pD_predQ0Mat, map_zero]
    · simp only [p1PredLabelImg, p1LabelBoundary, pD_predQ1Mat, map_zero]
  | qR w k =>
    fin_cases w <;> fin_cases k
    · simp only [p1PredLabelImg, p1LabelBoundary, pD_zero, map_sub, map_mul, baseEv_pA, Fin.isValue]
      exact (predQ0_rel R D 0).symm
    · simp only [p1PredLabelImg, p1LabelBoundary, pD_zero, map_sub, map_mul, baseEv_pA, Fin.isValue]
      exact (predQ0_rel R D 1).symm
    · simp only [p1PredLabelImg, p1LabelBoundary, pD_zero, map_sub, map_mul, baseEv_pA, Fin.isValue]
      exact (predQ1_rel R D 0).symm
    · simp only [p1PredLabelImg, p1LabelBoundary, pD_zero, map_sub, map_mul, baseEv_pA, Fin.isValue]
      exact (predQ1_rel R D 1).symm
  | vz w k =>
    fin_cases w
    · simp only [p1PredLabelImg, p1LabelBoundary, pD_predVMat, map_zero]
    · simp only [p1PredLabelImg, p1LabelBoundary, pD_predZMat, map_zero]
  | vzR w k =>
    fin_cases w <;> fin_cases k
    · simp only [p1PredLabelImg, p1LabelBoundary, pD_zero, map_sub, map_mul, baseEv_pA, Fin.isValue]
      exact (predV_rel R D 0).symm
    · simp only [p1PredLabelImg, p1LabelBoundary, pD_zero, map_sub, map_mul, baseEv_pA, Fin.isValue]
      exact (predV_rel R D 1).symm
    · simp only [p1PredLabelImg, p1LabelBoundary, pD_zero, map_sub, map_mul, baseEv_pA, Fin.isValue]
      exact (predV_rel R D 2).symm
    · simp only [p1PredLabelImg, p1LabelBoundary, pD_zero, map_sub, map_mul, baseEv_pA, Fin.isValue]
      exact (predZ_rel R D 0).symm
    · simp only [p1PredLabelImg, p1LabelBoundary, pD_zero, map_sub, map_mul, baseEv_pA, Fin.isValue]
      exact (predZ_rel R D 1).symm
    · simp only [p1PredLabelImg, p1LabelBoundary, pD_zero, map_sub, map_mul, baseEv_pA, Fin.isValue]
      exact (predZ_rel R D 2).symm
  | rel1 k =>
    fin_cases k <;> (
      simp only [p1PredLabelImg, p1LabelBoundary, pD_zero, map_mul, baseEv_pA]
      exact (predH1_mul_predC R D H _).1.symm)
  | rel1S k =>
    fin_cases k <;> (
      simp only [p1PredLabelImg, p1LabelBoundary, pD_zero, map_sub, map_add, map_neg, map_mul,
        baseEv_pA, mul_zero, zero_mul, add_zero, sub_zero, predH0_mul_predC, neg_zero])
  | rel2 =>
    simp only [p1PredLabelImg, p1LabelBoundary, pD_predRel2, dot3, dot4,
      Fin.sum_univ_three, Fin.sum_univ_four, map_add, map_sub, map_mul, baseEv_pA]
  | rel2S =>
    simp only [p1PredLabelImg, p1LabelBoundary, pD_zero, tele3, tele4,
      map_add, map_sub, map_mul, baseEv_pA, zero_mul, mul_zero, add_zero, sub_zero]
    exact (predRel2S_eq R D).symm
  | rel3 k =>
    fin_cases k
    · simpa only [p1PredLabelImg, p1LabelBoundary, map_sub, map_mul, baseEv_pA, Fin.zero_eta] using N.d_rel3_0
    · simpa only [p1PredLabelImg, p1LabelBoundary, map_mul, baseEv_pA, Fin.mk_one] using N.d_rel3_1
  | rel3S k =>
    fin_cases k
    · simpa only [p1PredLabelImg, p1LabelBoundary, map_sub, map_add, map_mul, baseEv_pA, Fin.zero_eta] using N.d_rel3S_0
    · simpa only [p1PredLabelImg, p1LabelBoundary, map_sub, map_add, map_neg, map_mul,
        baseEv_pA, Fin.mk_one] using N.d_rel3S_1
    · simpa only [p1PredLabelImg, p1LabelBoundary, map_sub, map_add, map_neg, map_mul,
        baseEv_pA, Fin.reduceFinMk] using N.d_rel3S_2
  | rel4 k =>
    simp only [p1PredLabelImg, p1LabelBoundary, pD_predRel4, lhs4, predLhs4,
      map_add, map_sub, map_mul, baseEv_pA, baseEv_pa0, baseEv_pa1, baseEv_pb0, baseEv_pb1]
  | rel4S k =>
    simp only [p1PredLabelImg, p1LabelBoundary, pD_zero, corrS4, map_add, map_sub, map_mul,
      baseEv_pA, mul_zero, add_zero, sub_zero]
    exact (predRel4S_eq R D R4 k).symm
  | rel4U k =>
    simp only [p1PredLabelImg, p1LabelBoundary, pD_zero, corrU4, map_add, map_sub, map_mul,
      baseEv_pA, baseEv_spa0, baseEv_spa1, baseEv_spa2, baseEv_spb0, baseEv_spb1, baseEv_spb2]
    exact (predRel4U_eq R D R4 k).symm
  | rel4W =>
    simp only [p1PredLabelImg, p1LabelBoundary, pD_zero, corrW4, map_add, map_sub, map_mul,
      baseEv_pA, zero_mul, mul_zero, add_zero, sub_zero]
  | rel5 k =>
    fin_cases k
    · simpa only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, p1PredLabelImg, p1LabelBoundary, map_mul, baseEv_pA] using (pD_predRel5 R D I).1
    · simpa only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, p1PredLabelImg, p1LabelBoundary, map_sub, map_mul, baseEv_pA, baseEv_pa0] using
        (pD_predRel5 R D I).2.1
    · simpa only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, p1PredLabelImg, p1LabelBoundary, map_mul, baseEv_pA] using (pD_predRel5 R D I).2.2.1
    · simpa only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, p1PredLabelImg, p1LabelBoundary, map_sub, map_mul, baseEv_pA, baseEv_pa1] using
        (pD_predRel5 R D I).2.2.2
  | rel5S k =>
    fin_cases k
    · simpa only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, p1PredLabelImg, p1LabelBoundary, map_add, map_sub, map_neg, map_mul,
        baseEv_pA, zero_mul, mul_zero, add_zero, sub_zero] using (pD_predRel5S R D).1
    · simpa only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, p1PredLabelImg, p1LabelBoundary, map_add, map_sub, map_neg, map_mul,
        baseEv_pA, baseEv_spa0, zero_mul, mul_zero, add_zero, sub_zero] using (pD_predRel5S R D).2.1
    · simpa only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, p1PredLabelImg, p1LabelBoundary, map_add, map_sub, map_neg, map_mul,
        baseEv_pA, zero_mul, mul_zero, add_zero, sub_zero] using (pD_predRel5S R D).2.2.1
    · simpa only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, p1PredLabelImg, p1LabelBoundary, map_add, map_sub, map_neg, map_mul,
        baseEv_pA, baseEv_spa2, zero_mul, mul_zero, add_zero, sub_zero] using (pD_predRel5S R D).2.2.2.1
    · simpa only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, p1PredLabelImg, p1LabelBoundary, map_add, map_sub, map_neg, map_mul,
        baseEv_pA, zero_mul, mul_zero, add_zero, sub_zero] using (pD_predRel5S R D).2.2.2.2.1
    · simpa only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, p1PredLabelImg, p1LabelBoundary, map_add, map_sub, map_neg, map_mul,
        baseEv_pA, baseEv_spa1, zero_mul, mul_zero, add_zero, sub_zero] using (pD_predRel5S R D).2.2.2.2.2
  | rel6 k =>
    fin_cases k
    · simpa only [p1PredLabelImg, p1LabelBoundary, map_sub, map_mul, baseEv_pA, baseEv_pa0, Fin.zero_eta] using
        N.d_rel6_0
    · simpa only [p1PredLabelImg, p1LabelBoundary, map_add, map_sub, map_mul, baseEv_pA, Fin.mk_one] using
        N.d_rel6_1
    · simpa only [p1PredLabelImg, p1LabelBoundary, map_sub, map_mul, baseEv_pA, baseEv_pa1, Fin.reduceFinMk] using
        N.d_rel6_2
  | rel6S k =>
    fin_cases k
    · simpa only [p1PredLabelImg, p1LabelBoundary, map_add, map_sub, map_neg, map_mul,
        baseEv_pA, zero_sub, baseEv_spa0, Fin.zero_eta] using N.d_rel6S_0
    · simpa only [p1PredLabelImg, p1LabelBoundary, map_add, map_sub, map_neg, map_mul,
        baseEv_pA, zero_sub, Fin.mk_one] using N.d_rel6S_1
    · simpa only [p1PredLabelImg, p1LabelBoundary, map_add, map_sub, map_neg, map_mul,
        baseEv_pA, zero_sub, Fin.reduceFinMk] using N.d_rel6S_2
    · simpa only [p1PredLabelImg, p1LabelBoundary, map_add, map_sub, map_neg, map_mul,
        baseEv_pA, zero_sub, baseEv_spa2, Fin.reduceFinMk] using N.d_rel6S_3
    · simpa only [p1PredLabelImg, p1LabelBoundary, map_add, map_sub, map_neg, map_mul,
        baseEv_pA, zero_sub, baseEv_spa1, Fin.reduceFinMk] using N.d_rel6S_4
  | rel7_1 =>
    simpa only [p1PredLabelImg, p1LabelBoundary, dot3, map_add, map_sub, map_mul,
      baseEv_pA, baseEv_pb0, baseEv_pb1] using pD_predRel7_1 R D H I
  | rel7_0 =>
    simpa only [p1PredLabelImg, p1LabelBoundary, dot3, map_add, map_mul,
      baseEv_pA, baseEv_pb0] using pD_predRel7_0 R D I
  | rel7S isX =>
    cases isX
    · refine (pD_predRel7S R D H I).2.trans ?_
      simp only [p1LabelBoundary, dot3, tele3, map_add, map_sub, map_neg, map_mul,
        baseEv_pA, baseEv_pb1, baseEv_spb0, baseEv_spb1, p1PredLabelImg, predIotaR0,
        zero_mul, mul_zero, add_zero, sub_zero, neg_zero, zero_add]
      simp only [sub_eq_add_neg, add_assoc]
    · refine (pD_predRel7S R D H I).1.trans ?_
      simp only [p1LabelBoundary, dot3, tele3, map_add, map_sub, map_neg, map_mul,
        baseEv_pA, baseEv_pb0, baseEv_spb2, p1PredLabelImg, predIotaR0,
        zero_mul, mul_zero, add_zero, sub_zero, neg_zero, zero_add]
      simp only [sub_eq_add_neg, add_assoc]

end BaseEval

/-! ## Section 4: `p1PredBaseHom` and evaluation/agreement exports -/

/-- The base predecessor DG algebra homomorphism
`p1Alg R true → TwistEnd.dga (p1PredData R D)` from a compatible `(D, H, R4, I, N)` tuple. -/
def p1PredBaseHom (R : Type) [CommRing R] (D : PredData R) (H : PredHData R D)
    (R4 : PredRel4Data R D) (I : PredIotaData R D) (N : PredNuFullData R D H I) :
    (p1Alg R true).Hom (TwistEnd.dga (p1PredData R D)) :=
  @quiverEvalToDGAHom R _ 8 (p1DiagQuiver true)
    (p1QD R true)
    (TwistEnd.dga (p1PredData R D))
    (p1PredBaseEval R D H R4 I N)
    (fun v ↦ pIdem_mem R v)
    (fun v ↦ pIdem_d R v)
    (fun a ↦ p1PredLabelImg_mem N a.1)
    (fun a ↦ p1PredBaseEval_boundary R D H R4 I N a)

section Exports

variable (R : Type) [CommRing R] (D : PredData R) (H : PredHData R D) (R4 : PredRel4Data R D)
  (I : PredIotaData R D) (N : PredNuFullData R D H I)

@[simp] lemma p1PredBaseHom_idem (v : Fin 8) :
    (p1PredBaseHom R D H R4 I N).toAlgebraHom (eP1 (withPin := true) R v) = pIdem R (D := D) v :=
  @QuiverEvaluation.algHom_idem R _ 8 (p1DiagQuiver true) _ _ _
    (p1PredBaseEval R D H R4 I N) v

@[simp] lemma p1PredBaseHom_pA (l : P1Label) (hl : l.isPin = false) :
    (p1PredBaseHom R D H R4 I N).toAlgebraHom (pA (withPin := true) R l hl) =
      p1PredLabelImg R D H R4 I N l :=
  @QuiverEvaluation.algHom_arrow R _ 8 (p1DiagQuiver true) _ _ _
    (p1PredBaseEval R D H R4 I N) l.src l.tgt ⟨l, Or.inr hl, rfl, rfl⟩

@[simp] lemma p1PredBaseHom_aEta :
    (p1PredBaseHom R D H R4 I N).toAlgebraHom (aEta R) = predEta R D :=
  @QuiverEvaluation.algHom_arrow R _ 8 (p1DiagQuiver true) _ _ _
    (p1PredBaseEval R D H R4 I N) 5 4 mkEta

lemma p1PredBaseHom_ofArrow {i j : Fin 8}
    (a : @Quiver.Hom (Fin 8) (p1DiagQuiver true) i j) :
    (p1PredBaseHom R D H R4 I N).toAlgebraHom
        (@ofArrow R (Fin 8) _ (p1DiagQuiver true) i j a) =
      p1PredLabelImg R D H R4 I N a.1 :=
  @QuiverEvaluation.algHom_arrow R _ 8 (p1DiagQuiver true) _ _ _
    (p1PredBaseEval R D H R4 I N) i j a

/-- `p1PredBaseHom` maps each vertex idempotent `e_k` to the diagonal projection onto `j.vert = k`. -/
theorem p1PredBaseHom_vertexMap :
    P1PredDiagVertexMap R D (p1PredBaseHom R D H R4 I N) := by
  intro k j i
  change TwistEnd.val (p1PredData R D)
    ((p1PredBaseHom R D H R4 I N).toAlgebraHom (eP1 (withPin := true) R k)) j i = _
  rw [p1PredBaseHom_idem]
  exact val_pIdem R k j i

/-- `p1PredBaseHom` satisfies `PredBasicAgree` on all `ν`-free arrows used by `PredTests`/`PredTri1`. -/
theorem p1PredBaseHom_basicAgree :
    PredBasicAgree R D H (p1PredBaseHom R D H R4 I N) where
  xP := p1PredBaseHom_pA R D H R4 I N (.kron 0 true) rfl
  yP := p1PredBaseHom_pA R D H R4 I N (.kron 0 false) rfl
  xR := p1PredBaseHom_pA R D H R4 I N (.kron 1 true) rfl
  yR := p1PredBaseHom_pA R D H R4 I N (.kron 1 false) rfl
  xQ := p1PredBaseHom_pA R D H R4 I N (.kron 2 true) rfl
  yQ := p1PredBaseHom_pA R D H R4 I N (.kron 2 false) rfl
  t := p1PredBaseHom_pA R D H R4 I N .t rfl
  h1 := p1PredBaseHom_pA R D H R4 I N .h1 rfl
  h0 := p1PredBaseHom_pA R D H R4 I N .h0 rfl
  a k := p1PredBaseHom_pA R D H R4 I N (.abv 0 k) rfl
  b k := p1PredBaseHom_pA R D H R4 I N (.abv 1 k) rfl
  c k := p1PredBaseHom_pA R D H R4 I N (.c k) rfl
  aR k := p1PredBaseHom_pA R D H R4 I N (.abvR 0 k) rfl
  bR k := p1PredBaseHom_pA R D H R4 I N (.abvR 1 k) rfl
  cR k := p1PredBaseHom_pA R D H R4 I N (.cR k) rfl
  q0 k := p1PredBaseHom_pA R D H R4 I N (.q 0 k) rfl
  q1 k := p1PredBaseHom_pA R D H R4 I N (.q 1 k) rfl
  v k := p1PredBaseHom_pA R D H R4 I N (.vz 0 k) rfl
  z k := p1PredBaseHom_pA R D H R4 I N (.vz 1 k) rfl
  qR w k := p1PredBaseHom_pA R D H R4 I N (.qR w k) rfl
  vzR w k := p1PredBaseHom_pA R D H R4 I N (.vzR w k) rfl
  rel2 := p1PredBaseHom_pA R D H R4 I N .rel2 rfl
  rel2S := p1PredBaseHom_pA R D H R4 I N .rel2S rfl

-- Named arrow evaluation lemmas for downstream `PredInf`, `PredHom`, and `Division*` files.
lemma p1PredBaseHom_t :
    (p1PredBaseHom R D H R4 I N).toAlgebraHom (at_ (withPin := true) R) = predT R D :=
  p1PredBaseHom_pA R D H R4 I N .t rfl

lemma p1PredBaseHom_g :
    (p1PredBaseHom R D H R4 I N).toAlgebraHom (ag (withPin := true) R) = predG R D :=
  p1PredBaseHom_pA R D H R4 I N .g rfl

lemma p1PredBaseHom_eta :
    (p1PredBaseHom R D H R4 I N).toAlgebraHom (aEta R) = predEta R D :=
  p1PredBaseHom_aEta R D H R4 I N

lemma p1PredBaseHom_nu (k : Fin 3) :
    (p1PredBaseHom R D H R4 I N).toAlgebraHom (av (withPin := true) R k) = N.nu k :=
  p1PredBaseHom_pA R D H R4 I N (.abv 2 k) rfl

lemma p1PredBaseHom_nuR (k : Fin 4) :
    (p1PredBaseHom R D H R4 I N).toAlgebraHom (avR (withPin := true) R k) = N.nuR k :=
  p1PredBaseHom_pA R D H R4 I N (.abvR 2 k) rfl

lemma p1PredBaseHom_rel1 (k : Fin 3) :
    (p1PredBaseHom R D H R4 I N).toAlgebraHom (ar1 (withPin := true) R k) = 0 :=
  p1PredBaseHom_pA R D H R4 I N (.rel1 k) rfl

lemma p1PredBaseHom_rel1S (k : Fin 4) :
    (p1PredBaseHom R D H R4 I N).toAlgebraHom (pA (withPin := true) R (.rel1S k) rfl) = 0 :=
  p1PredBaseHom_pA R D H R4 I N (.rel1S k) rfl

lemma p1PredBaseHom_rel2S :
    (p1PredBaseHom R D H R4 I N).toAlgebraHom (pA (withPin := true) R .rel2S rfl) = 0 :=
  p1PredBaseHom_pA R D H R4 I N .rel2S rfl

lemma p1PredBaseHom_rel3 (k : Fin 2) :
    (p1PredBaseHom R D H R4 I N).toAlgebraHom (ar3 (withPin := true) R k) = N.rel3 k :=
  p1PredBaseHom_pA R D H R4 I N (.rel3 k) rfl

lemma p1PredBaseHom_rel3S (k : Fin 3) :
    (p1PredBaseHom R D H R4 I N).toAlgebraHom (pA (withPin := true) R (.rel3S k) rfl) = N.rel3S k :=
  p1PredBaseHom_pA R D H R4 I N (.rel3S k) rfl

lemma p1PredBaseHom_rel4 (k : Fin 3) :
    (p1PredBaseHom R D H R4 I N).toAlgebraHom (ar4 (withPin := true) R k) = predRel4 R D R4 k :=
  p1PredBaseHom_pA R D H R4 I N (.rel4 k) rfl

lemma p1PredBaseHom_rel4S (k : Fin 2) :
    (p1PredBaseHom R D H R4 I N).toAlgebraHom (ar4S (withPin := true) R k) = 0 :=
  p1PredBaseHom_pA R D H R4 I N (.rel4S k) rfl

lemma p1PredBaseHom_rel4U (k : Fin 2) :
    (p1PredBaseHom R D H R4 I N).toAlgebraHom (ar4U (withPin := true) R k) = 0 :=
  p1PredBaseHom_pA R D H R4 I N (.rel4U k) rfl

lemma p1PredBaseHom_rel4W :
    (p1PredBaseHom R D H R4 I N).toAlgebraHom (pA (withPin := true) R .rel4W rfl) = 0 :=
  p1PredBaseHom_pA R D H R4 I N .rel4W rfl

lemma p1PredBaseHom_rel5 (k : Fin 4) :
    (p1PredBaseHom R D H R4 I N).toAlgebraHom (ar5 (withPin := true) R k) = predRel5 R D k :=
  p1PredBaseHom_pA R D H R4 I N (.rel5 k) rfl

lemma p1PredBaseHom_rel5S (k : Fin 6) :
    (p1PredBaseHom R D H R4 I N).toAlgebraHom (pA (withPin := true) R (.rel5S k) rfl) = predRel5S R D k :=
  p1PredBaseHom_pA R D H R4 I N (.rel5S k) rfl

lemma p1PredBaseHom_rel6 (k : Fin 3) :
    (p1PredBaseHom R D H R4 I N).toAlgebraHom (ar6 (withPin := true) R k) = N.rel6 k :=
  p1PredBaseHom_pA R D H R4 I N (.rel6 k) rfl

lemma p1PredBaseHom_rel6S (k : Fin 5) :
    (p1PredBaseHom R D H R4 I N).toAlgebraHom (pA (withPin := true) R (.rel6S k) rfl) = N.rel6S k :=
  p1PredBaseHom_pA R D H R4 I N (.rel6S k) rfl

lemma p1PredBaseHom_iota1 :
    (p1PredBaseHom R D H R4 I N).toAlgebraHom (aiota1 (withPin := true) R) = predIota1 R D I :=
  p1PredBaseHom_pA R D H R4 I N .iota1 rfl

lemma p1PredBaseHom_iota00 :
    (p1PredBaseHom R D H R4 I N).toAlgebraHom (aiota00 (withPin := true) R) = predIota00 R D I :=
  p1PredBaseHom_pA R D H R4 I N .iota00 rfl

lemma p1PredBaseHom_iota01 :
    (p1PredBaseHom R D H R4 I N).toAlgebraHom (aiota01 (withPin := true) R) = predIota01 R D I :=
  p1PredBaseHom_pA R D H R4 I N .iota01 rfl

lemma p1PredBaseHom_iotaR0 :
    (p1PredBaseHom R D H R4 I N).toAlgebraHom (aiotaR0 (withPin := true) R) = 0 :=
  p1PredBaseHom_pA R D H R4 I N .iotaR0 rfl

lemma p1PredBaseHom_iotaRX :
    (p1PredBaseHom R D H R4 I N).toAlgebraHom (aiotaRX (withPin := true) R) = predIotaRX R D :=
  p1PredBaseHom_pA R D H R4 I N .iotaRX rfl

lemma p1PredBaseHom_iotaRY :
    (p1PredBaseHom R D H R4 I N).toAlgebraHom (aiotaRY (withPin := true) R) = predIotaRY R D :=
  p1PredBaseHom_pA R D H R4 I N .iotaRY rfl

lemma p1PredBaseHom_rel7_1 :
    (p1PredBaseHom R D H R4 I N).toAlgebraHom (ar7_1 (withPin := true) R) = predRel7_1 R D H I :=
  p1PredBaseHom_pA R D H R4 I N .rel7_1 rfl

lemma p1PredBaseHom_rel7_0 :
    (p1PredBaseHom R D H R4 I N).toAlgebraHom (ar7_0 (withPin := true) R) = predRel7_0 R D I :=
  p1PredBaseHom_pA R D H R4 I N .rel7_0 rfl

lemma p1PredBaseHom_rel7S (b : Bool) :
    (p1PredBaseHom R D H R4 I N).toAlgebraHom (pA (withPin := true) R (.rel7S b) rfl) = 0 :=
  p1PredBaseHom_pA R D H R4 I N (.rel7S b) rfl

lemma p1PredBaseHom_m :
    (p1PredBaseHom R D H R4 I N).toAlgebraHom (aM (withPin := true) R) = predM R D :=
  p1PredBaseHom_pA R D H R4 I N (.mn 0) rfl

lemma p1PredBaseHom_n :
    (p1PredBaseHom R D H R4 I N).toAlgebraHom (aN (withPin := true) R) = predN R D :=
  p1PredBaseHom_pA R D H R4 I N (.mn 1) rfl

lemma p1PredBaseHom_mR (isX : Bool) :
    (p1PredBaseHom R D H R4 I N).toAlgebraHom (aMR (withPin := true) R isX) = predMR R D isX :=
  p1PredBaseHom_pA R D H R4 I N (.mnR 0 isX) rfl

lemma p1PredBaseHom_nR (isX : Bool) :
    (p1PredBaseHom R D H R4 I N).toAlgebraHom (aNR (withPin := true) R isX) = predNR R D isX :=
  p1PredBaseHom_pA R D H R4 I N (.mnR 1 isX) rfl

end Exports

end IntegralARC.ProjectiveLine
