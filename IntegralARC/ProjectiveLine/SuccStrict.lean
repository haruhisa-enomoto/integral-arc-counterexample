/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.SuccInf
public import IntegralARC.ProjectiveLine.SuccInfValue
public import IntegralARC.ProjectiveLine.NuInf

/-! # The choice of the successor `γ`

The twelve tests of `p1LocV R false` do not contain `rel6`, and `γ` enters the successor only through
`rel6`. So a solution of the tests for one `γ` is a solution for every `γ`. We start from an
arbitrary `succGamma0`, apply the resulting homomorphism to the factorization of `ν` at infinity, and
choose `p1SuccGamma` with the values at infinity computed from these images. -/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift IntegralARC.Kernel IntegralARC.Kernel.TwistCol
  IntegralARC.Kernel.LetterSys IntegralARC.Tables
open scoped BigOperators

/-! ### Homomorphisms that agree on the labels other than `rel6` -/

section Agree

variable {R : Type} [CommRing R] {withPin : Bool} {B : DifferentialGradedAlgebra.{0, 0} R}

/-- Two DG homomorphisms agree on the vertices and on the labels other than `rel6, rel6S, η`. -/
structure Agree0 (f g : (p1Alg R withPin).Hom B) : Prop where
  vert : ∀ v, f.toAlgebraHom (eP1 R v) = g.toAlgebraHom (eP1 R v)
  lab : ∀ l (hl : l.isPin = false), l.isRel6 = false →
    f.toAlgebraHom (pA R l hl) = g.toAlgebraHom (pA R l hl)

variable {f g : (p1Alg R withPin).Hom B}

set_option maxRecDepth 100000 in
lemma Agree0.table (H : Agree0 f g) : ∀ a < 120, L0.rho R withPin B f a = L0.rho R withPin B g a := by
  intro a ha
  interval_cases a
  iterate 8 exact H.vert _
  all_goals exact H.lab _ rfl rfl

private lemma below_T00 : ∀ i j : Fin 2, below 120 (T00.L (i * 2 + j)) = true := by decide +kernel
private lemma below_T01 : ∀ i j : Fin 3, below 120 (T01.L (i * 3 + j)) = true := by decide +kernel
private lemma below_T02 : ∀ i j : Fin 3, below 120 (T02.L (i * 3 + j)) = true := by decide +kernel
private lemma below_T03 : ∀ i j : Fin 3, below 120 (T03.L (i * 3 + j)) = true := by decide +kernel
private lemma below_T04 : ∀ i j : Fin 3, below 120 (T04.L (i * 3 + j)) = true := by decide +kernel
private lemma below_T05 : ∀ i j : Fin 5, below 120 (T05.L (i * 5 + j)) = true := by decide +kernel
private lemma below_T06 : ∀ i j : Fin 8, below 120 (T06.L (i * 8 + j)) = true := by decide +kernel
private lemma below_T07 : ∀ i j : Fin 12, below 120 (T07.L (i * 12 + j)) = true := by decide +kernel
private lemma below_T08 : ∀ i j : Fin 17, below 120 (T08.L (i * 17 + j)) = true := by decide +kernel
private lemma below_T09 : ∀ i j : Fin 5, below 120 (T09.L (i * 5 + j)) = true := by decide +kernel
private lemma below_T010 : ∀ i j : Fin 5, below 120 (T010.L (i * 5 + j)) = true := by decide +kernel
private lemma below_T011 : ∀ i j : Fin 3, below 120 (T011.L (i * 3 + j)) = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The entries of the tests have the same images. -/
lemma Agree0.test (H : Agree0 f g) (k : Fin 10 ⊕ Fin 2)
    (i j : Fin (@DrinfeldTest.size R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) (p1TestsV R withPin k))) :
    f.toAlgebraHom (@DrinfeldTest.δ R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) (p1TestsV R withPin k) i j) =
      g.toAlgebraHom (@DrinfeldTest.δ R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) (p1TestsV R withPin k) i j) := by
  have h := H.table
  rcases k with k | k
  · fin_cases k
    · exact (T00.L_eq R withPin B f i j).trans ((eval_congr h _ (below_T00 i j)).trans (T00.L_eq R withPin B g i j).symm)
    · exact (T01.L_eq R withPin B f i j).trans ((eval_congr h _ (below_T01 i j)).trans (T01.L_eq R withPin B g i j).symm)
    · exact (T02.L_eq R withPin B f i j).trans ((eval_congr h _ (below_T02 i j)).trans (T02.L_eq R withPin B g i j).symm)
    · exact (T03.L_eq R withPin B f i j).trans ((eval_congr h _ (below_T03 i j)).trans (T03.L_eq R withPin B g i j).symm)
    · exact (T04.L_eq R withPin B f i j).trans ((eval_congr h _ (below_T04 i j)).trans (T04.L_eq R withPin B g i j).symm)
    · exact (T05.L_eq R withPin B f i j).trans ((eval_congr h _ (below_T05 i j)).trans (T05.L_eq R withPin B g i j).symm)
    · exact (T06.L_eq R withPin B f i j).trans ((eval_congr h _ (below_T06 i j)).trans (T06.L_eq R withPin B g i j).symm)
    · exact (T07.L_eq R withPin B f i j).trans ((eval_congr h _ (below_T07 i j)).trans (T07.L_eq R withPin B g i j).symm)
    · exact (T08.L_eq R withPin B f i j).trans ((eval_congr h _ (below_T08 i j)).trans (T08.L_eq R withPin B g i j).symm)
    · exact (T09.L_eq R withPin B f i j).trans ((eval_congr h _ (below_T09 i j)).trans (T09.L_eq R withPin B g i j).symm)
  · fin_cases k
    · exact (T010.L_eq R withPin B f i j).trans ((eval_congr h _ (below_T010 i j)).trans (T010.L_eq R withPin B g i j).symm)
    · exact (T011.L_eq R withPin B f i j).trans ((eval_congr h _ (below_T011 i j)).trans (T011.L_eq R withPin B g i j).symm)

/-- Transport of a solution of the tests. -/
def drinSolMove (H : Agree0 f g)
    (s : @DrinSolution R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) (Fin 10 ⊕ Fin 2) (p1TestsV R withPin) B f) :
    @DrinSolution R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) (Fin 10 ⊕ Fin 2) (p1TestsV R withPin) B g :=
  @DrinSolution.mk R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) (Fin 10 ⊕ Fin 2) (p1TestsV R withPin) B g
    (@DrinSolution.H R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) _ _ B f s)
    (@DrinSolution.H_mem R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) _ _ B f s)
    (fun k a b ↦ (congrArg (· * _) (H.vert _)).symm.trans
      (@DrinSolution.H_left R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) _ _ B f s k a b))
    (fun k a b ↦ (congrArg (_ * ·) (H.vert _)).symm.trans
      (@DrinSolution.H_right R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) _ _ B f s k a b))
    (fun k a b ↦ by
      refine (@DrinSolution.H_d R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) _ _ B f s k a b).trans ?_
      refine congrArg₂ (· - ·) (congrArg₂ (· - ·) ?_ (congrArg _ ?_)) (congrArg _ ?_)
      · split_ifs
        · exact congrArg _ (H.vert _)
        · rfl
      · exact Finset.sum_congr rfl fun c _ ↦ congrArg (· * _) (H.test k a c)
      · exact Finset.sum_congr rfl fun c _ ↦ congrArg (_ * ·) (H.test k c b))

end Agree

section Witness

variable (R : Type) [CommRing R]

/-- Chosen `(ν', ν'R, rel3', rel3'S)` witness over `p1LocU R false`. -/
def p1SuccNuRel3 : SuccNuRel3Data R false :=
  Classical.choice (exists_succNuRel3 R false (rel3C0_acyclic R false) (rel3C1_acyclic R false))

/-- The base homomorphism for given data. -/
abbrev succPhi (D3 : SuccNuRel3Data R false) (G : SuccGammaData R false D3) :=
  p1SuccBaseHom R false (mkSuccNuFull R false D3 G)

/-- The image of a label other than `rel6, rel6S` does not depend on `rel6`. -/
lemma p1SuccLabelImg_congr {D D' : SuccNuFullData R false} (h1 : D.nu = D'.nu) (h2 : D.nuR = D'.nuR)
    (h3 : D.rel3 = D'.rel3) (h4 : D.rel3S = D'.rel3S) (l : P1Label) (h6 : l.isRel6 = false) :
    p1SuccLabelImg R false D l = p1SuccLabelImg R false D' l := by
  cases l with
  | kron b x => fin_cases b <;> cases x <;> rfl
  | abv w k =>
    fin_cases w
    · rfl
    · rfl
    · exact congrFun h1 k
  | abvR w k =>
    fin_cases w
    · rfl
    · rfl
    · exact congrFun h2 k
  | mn w => fin_cases w <;> rfl
  | mnR w x => fin_cases w <;> rfl
  | q w k => fin_cases w <;> rfl
  | qR w k => fin_cases w <;> rfl
  | vz w k => fin_cases w <;> rfl
  | vzR w k => fin_cases w <;> rfl
  | rel3 k => exact congrFun h3 k
  | rel3S k => exact congrFun h4 k
  | rel6 k => exact Bool.noConfusion h6
  | rel6S k => exact Bool.noConfusion h6
  | _ => rfl

lemma succPhi_agree (D3 : SuccNuRel3Data R false) (G G' : SuccGammaData R false D3) :
    Agree0 (succPhi R D3 G) (succPhi R D3 G') where
  vert v := (p1SuccBaseHom_idem R false _ v).trans (p1SuccBaseHom_idem R false _ v).symm
  lab l hl h6 := (p1SuccBaseHom_pA R false _ l hl).trans <|
    (p1SuccLabelImg_congr R (D := mkSuccNuFull R false D3 G) (D' := mkSuccNuFull R false D3 G')
      rfl rfl rfl rfl l h6).trans (p1SuccBaseHom_pA R false _ l hl).symm

/-- Solutions of the twelve tests for given data. -/
def succSolOf (D3 : SuccNuRel3Data R false) (G : SuccGammaData R false D3) :
    @DrinSolution R _ 8 (p1DiagQuiver false) (p1QD R false) (Fin 10 ⊕ Fin 2)
      (p1TestsV R false) (TwistEnd.dga (p1SuccDataU R false)) (succPhi R D3 G) :=
  let D := mkSuccNuFull R false D3 G
  let φ := p1SuccBaseHom R false D
  let hv := p1SuccBaseHom_vertexMap R false D
  let hφ := p1SuccBaseHom_basicAgree R false D
  Classical.choice <|
    @exists_drinSolution_of_acyclic R _ 8 (p1DiagQuiver false) (p1QD R false)
      (p1LocU R false) SuccIdx _ _ (p1SuccDataU R false) SuccIdx.vert φ hv
      SuccIdx.wt (p1SuccDataU_wt R false) (Fin 10 ⊕ Fin 2) (p1TestsV R false) fun k ↦
      TwistCol.isAcyclic_toHomotopy <| by
        rcases k with k | k
        · fin_cases k
          · exact succTestTInv_acyclic R false φ hv hφ
          · exact succTestP0Zero_acyclic R false φ hv hφ
          · exact succTestP1Inf_acyclic R false φ hv hφ
          · exact succTestQ1Zero_acyclic R false φ hv hφ
          · exact succTestQ0Inf_acyclic R false φ hv hφ
          · exact induceTestSub_tri1_0_acyclic R false φ hv
              (p1SuccBaseHom_pA R false D (.kron 1 true) rfl)
              (p1SuccBaseHom_pA R false D .h1 rfl)
              (fun j ↦ p1SuccBaseHom_pA R false D (.c j) rfl)
              (fun j ↦ p1SuccBaseHom_pA R false D (.rel1 j) rfl)
          · exact induceTestSub_tri1_1_acyclic R false φ hv
              (p1SuccBaseHom_pA R false D (.kron 0 true) rfl)
              (p1SuccBaseHom_pA R false D (.kron 0 false) rfl)
              (p1SuccBaseHom_pA R false D (.kron 1 true) rfl)
              (p1SuccBaseHom_pA R false D (.kron 1 false) rfl)
              (p1SuccBaseHom_pA R false D .h1 rfl)
              (p1SuccBaseHom_pA R false D .h0 rfl)
              (fun j ↦ p1SuccBaseHom_pA R false D (.c j) rfl)
              (fun j ↦ p1SuccBaseHom_pA R false D (.cR j) rfl)
              (fun j ↦ p1SuccBaseHom_pA R false D (.rel1 j) rfl)
              (fun j ↦ p1SuccBaseHom_pA R false D (.rel1S j) rfl)
          · exact succTestTri2_0_acyclic R false φ hv hφ
          · exact succTestTri2_1_acyclic R false φ hv hφ
          · exact succTestUInf_acyclic R D3 G
        · fin_cases k
          · exact succTestVInf_acyclic R D3 G
          · exact succTestVZero_acyclic R false φ hv hφ

/-- The same solution for another `γ`. -/
def succSolMove (D3 : SuccNuRel3Data R false) (G G' : SuccGammaData R false D3)
    (s : @DrinSolution R _ 8 (p1DiagQuiver false) (p1QD R false) (Fin 10 ⊕ Fin 2)
      (p1TestsV R false) (TwistEnd.dga (p1SuccDataU R false)) (succPhi R D3 G)) :
    @DrinSolution R _ 8 (p1DiagQuiver false) (p1QD R false) (Fin 10 ⊕ Fin 2)
      (p1TestsV R false) (TwistEnd.dga (p1SuccDataU R false)) (succPhi R D3 G') :=
  drinSolMove (succPhi_agree R D3 G G') s

/-- An arbitrary first choice of `γ`. -/
def succGamma0 : SuccGammaData R false (p1SuccNuRel3 R) :=
  (exists_succGamma_norm R false (p1SuccNuRel3 R)).choose

/-- Solutions of the tests; they are used for every `γ`. -/
def succSol0 :
    @DrinSolution R _ 8 (p1DiagQuiver false) (p1QD R false) (Fin 10 ⊕ Fin 2)
      (p1TestsV R false) (TwistEnd.dga (p1SuccDataU R false)) (succPhi R (p1SuccNuRel3 R) (succGamma0 R)) :=
  succSolOf R _ _

/-- The homomorphism for the first choice. -/
def succHom0 : (p1LocV R false).Hom (TwistEnd.dga (p1SuccDataU R false)) :=
  @DrinSolution.dgHom R _ 8 (p1DiagQuiver false) (p1QD R false) (Fin 10 ⊕ Fin 2)
    (p1TestsV R false) (TwistEnd.dga (p1SuccDataU R false)) _ (succSol0 R)

/-- The factorization of `ν` at infinity over `p1LocV R false`. -/
def nuInfF : NuInfVal R false := (exists_nuInfVal R false).choose

lemma nuInfF_in (A : Subalgebra R (p1LocV R false).A) (hv : ∀ v, qV R false (eP1 R v) ∈ A)
    (hl : ∀ l (hl : l.isPin = false), l.isRel6 = false → qV R false (pA R l hl) ∈ A)
    (hh : ∀ k a b, (vContr R false k).H a b ∈ A) : (nuInfF R).In A :=
  (exists_nuInfVal R false).choose_spec A hv hl hh

lemma succHom0_qV (x : pathAlgebra R (P1V false)) : (succHom0 R).toAlgebraHom (qV R false x) =
    (succPhi R (p1SuccNuRel3 R) (succGamma0 R)).toAlgebraHom x :=
  @DrinSolution.incl R _ 8 (p1DiagQuiver false) (p1QD R false) (Fin 10 ⊕ Fin 2)
    (p1TestsV R false) _ _ (succSol0 R) x

lemma succHom0_lab (l : P1Label) (hl : l.isPin = false) : (succHom0 R).toAlgebraHom (qV R false (pA R l hl)) =
    p1SuccLabelImg R false (mkSuccNuFull R false (p1SuccNuRel3 R) (succGamma0 R)) l :=
  (succHom0_qV R _).trans (p1SuccBaseHom_pA R false _ l hl)

lemma succHom0_d (x : (p1LocV R false).A) : sDU R ((succHom0 R).toAlgebraHom x) =
    (succHom0 R).toAlgebraHom ((p1LocV R false).d x) := ((succHom0 R).map_d x).symm

section HomLemmas

variable {k A B : Type} [CommRing k] [Ring A] [Ring B] [Algebra k A] [Algebra k B] (F : A →ₐ[k] B)
  {a b c d e j u l m i : A} {a' b' c' d' e' : B}

lemma hom_l3 (ha : F a = a') (hb : F b = b') : F (a - b * i) = a' - b' * F i := by
  rw [map_sub, map_mul, ha, hb]

lemma hom_l2 (ha : F a = a') (hb : F b = 0) (hc : F c = c') :
    F (a - b * i - c * l) = a' - c' * F l := by
  rw [map_sub, map_sub, map_mul, map_mul, ha, hb, hc, zero_mul, sub_zero]

lemma hom_m2 (ha : F a = a') (hb : F b = b') (hc : F c = c') (hd : F d = d') (he : F e = 0)
    (hj : F j = 0) : F (a - b * c - b * d * l - (e - b * j) * i) = a' - b' * c' - b' * d' * F l := by
  simp only [map_sub, map_mul, ha, hb, hc, hd, he, hj, mul_zero, sub_zero, zero_mul]

lemma hom_m0 (ha : F a = a') (hb : F b = b') (hc : F c = c') (hd : F d = d') (he : F e = e')
    (hj : F j = 0) : F (a - b * m + c * d * u + e * l - j * i) =
      a' - b' * F m + c' * d' * F u + e' * F l := by
  simp only [map_sub, map_add, map_mul, ha, hb, hc, hd, he, hj, sub_zero, zero_mul]

end HomLemmas

set_option maxHeartbeats 1000000 in
/-- Images of the factorization of `ν` at infinity under the successor. -/
def succCols : SuccInfCols R (p1SuccNuRel3 R) where
  dI := (succHom0 R).toAlgebraHom (nuInfF R).dInf
  l3 := (succHom0 R).toAlgebraHom (nuInfF R).lam3
  l2 := (succHom0 R).toAlgebraHom (nuInfF R).lam2
  m2 := (succHom0 R).toAlgebraHom (nuInfF R).mu2
  m0 := (succHom0 R).toAlgebraHom (nuInfF R).mu0
  dI_mem := (succHom0 R).map_grading _ _ (nuInfF R).dInf_spec.mem
  l3_mem := (succHom0 R).map_grading _ _ (nuInfF R).lam3_spec.mem
  l2_mem := (succHom0 R).map_grading _ _ (nuInfF R).lam2_spec.mem
  m2_mem := (succHom0 R).map_grading _ _ (nuInfF R).mu2_spec.mem
  m0_mem := (succHom0 R).map_grading _ _ (nuInfF R).mu0_spec.mem
  d_dI := (succHom0_d R _).trans ((congrArg _ (nuInfF R).d_dInf).trans (map_zero (succHom0 R).toAlgebraHom))
  d_l3 := (succHom0_d R _).trans ((congrArg _ (nuInfF R).d_lam3).trans
    (hom_l3 _ (succHom0_lab R (.abv 2 2) rfl) (succHom0_lab R (.c 3) rfl)))
  d_l2 := (succHom0_d R _).trans ((congrArg _ (nuInfF R).d_lam2).trans
    (hom_l2 _ (succHom0_lab R (.abvR 2 3) rfl) (succHom0_lab R (.cR 4) rfl) (succHom0_lab R (.kron 1 true) rfl)))
  d_m2 := (succHom0_d R _).trans ((congrArg _ ((nuInfF R).d_mu2.trans (by
      dsimp only [tri1Beta]; rw [qV_sub, qV_sub, qV_mul, qV_mul, qV_mul]))).trans
    (hom_m2 (i := (nuInfF R).dInf) _ (succHom0_lab R (.rel3 1) rfl) (succHom0_lab R .h1 rfl) (succHom0_lab R (.abvR 2 2) rfl)
      (succHom0_lab R (.kron 1 false) rfl) (succHom0_lab R (.rel1 2) rfl) (succHom0_lab R (.cR 3) rfl)))
  d_m0 := (succHom0_d R _).trans ((congrArg _ ((nuInfF R).d_mu0.trans (by
      dsimp only [tri1Gamma]; rw [qV_mul]))).trans
    (hom_m0 (i := (nuInfF R).dInf) _ (succHom0_lab R (.rel3S 2) rfl) (succHom0_lab R (.kron 0 true) rfl)
      (succHom0_lab R (.kron 0 false) rfl) (succHom0_lab R .h1 rfl) (succHom0_lab R .h0 rfl)
      (succHom0_lab R (.rel1S 3) rfl)))

/-- The values of `γ` at infinity. -/
abbrev succInfVal : SuccInfVal R (p1SuccNuRel3 R) := (succCols R).infVal

/-- Chosen normalized chain homotopy `γ : ν' ∘ j ≈ X ∘ ν` over `p1LocU R false`. -/
def p1SuccGamma : SuccGammaData R false (p1SuccNuRel3 R) :=
  (exists_succGamma_inf R (p1SuccNuRel3 R) (succInfVal R)).choose

/-- The normalization of `p1SuccGamma`. -/
def p1SuccGammaNorm : SuccGammaNorm R (p1SuccNuRel3 R) (p1SuccGamma R) :=
  (exists_succGamma_inf R (p1SuccNuRel3 R) (succInfVal R)).choose_spec.choose

/-- The prescribed values at infinity. -/
theorem p1SuccGamma_inf : (p1SuccGamma R).g1 2 = (succCols R).a1 ∧ (p1SuccGamma R).g0 3 = (succCols R).a0 ∧
    (p1SuccGammaNorm R).c1 1 = (succCols R).t1 - h1Sum R ((p1SuccGamma R).g0 2) ∧
    (p1SuccGammaNorm R).c0 2 = (succCols R).t0 :=
  (exists_succGamma_inf R (p1SuccNuRel3 R) (succInfVal R)).choose_spec.choose_spec

end Witness

end IntegralARC.ProjectiveLine
