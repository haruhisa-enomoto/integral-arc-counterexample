/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.GraphHomTwist1

/-! # Layer-F Twist Evaluation — Part Lam (`cocycleLam`)

This module proves **Part Lam** of the Layer-F twist calculation:
`(fSDR R i j).p 2 ((splitRest R i j).δ 1 (cocycleLam R i j lam)) ⟨rfl⟩ = -(smallD1 R i j (0, lam, 0))`
for all `i, j : ℕ` and `lam : Fin (i + j) → R`.

By `R`-linearity of `(fSDR R i j).p 2 ∘ (splitRest R i j).δ 1` on `RestX R i j 1`, we split
`cocycleLam R i j lam = ((nLam, 0), 0) + ((0, gLam), 0) + ((0, 0), abLam)`
into three completely independent pieces matching the 4 `λ`-terms of `-(smallD1 (0, lam, 0))`:
1. `twist_F_abLam`: `((0, 0), abLam) ↦ -tM2 + tN2`
2. `twist_F_nLam`:  `((nLam, 0), 0)  ↦ +tM1`
3. `twist_F_gLam`:  `((0, gLam), 0)  ↦ +tV1`
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra DifferentialGraded
open scoped BigOperators

section TwistLam

variable (R : Type) [CommRing R]

/-! ## Shared helper lemmas on `graphRaw` actions and `restToP1Var` -/

private lemma pSrcVec1_mem_deg0 {i : ℕ} (hi : i = 0 ∨ i = 1) (r : Fin (pSrcDim1 i)) :
    pSrcVec1 R i r ∈ (graphRaw R i).degSub 0 := fun w ↦ by
  rcases hi with rfl | rfl
  · by_cases hw : w = 1
    · subst hw; simp [pSrcVec1, singleV]
    · simp [pSrcVec1, singleV, hw]
  · by_cases hw : w = 1
    · subst hw; simp [pSrcVec1, singleV]
    · simp [pSrcVec1, singleV, hw]

private lemma pSrcVec0_mem_deg1 (m : ℕ) (r : Fin (m + 1)) :
    pSrcVec0 R (m + 2) r ∈ (graphRaw R (m + 2)).degSub 1 := fun w ↦ by
  by_cases hw : w = 0
  · subst hw; simp [pSrcVec0, singleV]
  · simp [pSrcVec0, singleV, hw]

private lemma graphRaw_g_on_4 (n : ℕ) (c : R) :
    ((graphRaw R n).action false (ag R)).unop (singleV R (graphRaw R n) 4 (fun _ ↦ c, 0)) =
      singleV R (graphRaw R n) 5 (fun _ ↦ c, 0) := by
  change ((graphRaw R n).action false (ofArrow (k := R) (Q := P1V false)
    (mkA (withPin := false) .g rfl))).unop _ = _
  rw [(graphRaw R n).action_ofArrow]
  funext w
  change (graphRaw R n).labelEnd .g _ w = _
  by_cases hw : w = 5
  · subst hw; rw [(graphRaw R n).labelEnd_apply_self, singleV_apply_self]
    refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0)
    fin_cases r; dsimp [graphAct00]; rw [singleV_apply_self]
  · rw [(graphRaw R n).labelEnd_apply_ne hw, singleV_apply_ne R _ hw]

private lemma graphRaw_t_on_4 (n : ℕ) (c : R) :
    ((graphRaw R n).action false (at_ R)).unop (singleV R (graphRaw R n) 4 (fun _ ↦ c, 0)) =
      singleV R (graphRaw R n) 5 (fun _ ↦ c, 0) := by
  change ((graphRaw R n).action false (ofArrow (k := R) (Q := P1V false)
    (mkA (withPin := false) .t rfl))).unop _ = _
  rw [(graphRaw R n).action_ofArrow]
  funext w
  change (graphRaw R n).labelEnd .t _ w = _
  by_cases hw : w = 5
  · subst hw; rw [(graphRaw R n).labelEnd_apply_self, singleV_apply_self]
    refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0)
    fin_cases r; dsimp [graphAct00]; rw [singleV_apply_self]
  · rw [(graphRaw R n).labelEnd_apply_ne hw, singleV_apply_ne R _ hw]

private lemma graphRaw_q1_on_5_eval (n : ℕ) (k : Fin 3) (c : R) (u : Fin (n + 3)) :
    ((((graphRaw R n).action false (aq1 R k)).unop
      (singleV R (graphRaw R n) 5 (fun _ ↦ c, 0))) 6).1 u =
      if u.1 = k.1 then c else 0 := by
  change (((graphRaw R n).action false (ofArrow (k := R) (Q := P1V false)
    (mkA (withPin := false) (.q 1 k) rfl))).unop _ 6).1 u = _
  rw [(graphRaw R n).action_ofArrow]
  change ((graphRaw R n).labelEnd (.q 1 k) _ 6).1 u = _
  rw [(graphRaw R n).labelEnd_apply_self]
  change (graphAct00 R n (.q 1 k) rfl ((singleV R (graphRaw R n) 5 (fun _ ↦ c, 0) 5).1)) u = _
  rw [singleV_apply_self]
  dsimp only [graphAct00, mkLM, LinearMap.coe_mk, AddHom.coe_mk]

private lemma graphRaw_q0_on_5_eval (n : ℕ) (k : Fin 3) (c : R) (u : Fin (n + 3)) :
    ((((graphRaw R n).action false (aq0 R k)).unop
      (singleV R (graphRaw R n) 5 (fun _ ↦ c, 0))) 6).1 u =
      if u.1 = n + k.1 then -c else 0 := by
  change (((graphRaw R n).action false (ofArrow (k := R) (Q := P1V false)
    (mkA (withPin := false) (.q 0 k) rfl))).unop _ 6).1 u = _
  rw [(graphRaw R n).action_ofArrow]
  change ((graphRaw R n).labelEnd (.q 0 k) _ 6).1 u = _
  rw [(graphRaw R n).labelEnd_apply_self]
  change (graphAct00 R n (.q 0 k) rfl ((singleV R (graphRaw R n) 5 (fun _ ↦ c, 0) 5).1)) u = _
  rw [singleV_apply_self]
  dsimp only [graphAct00, mkLM, LinearMap.coe_mk, AddHom.coe_mk]

private lemma graphRaw_kron2_on_6_eval (n : ℕ) (isX : Bool) (v : Fin (n + 3) → R) (u : Fin (n + 4)) :
    ((((graphRaw R n).action false (pA R (.kron 2 isX) rfl)).unop
      (singleV R (graphRaw R n) 6 (v, 0))) 7).1 u =
      if isX then (if h : u.1 < n + 3 then v ⟨u.1, h⟩ else 0)
      else (if h : 0 < u.1 then v ⟨u.1 - 1, by omega⟩ else 0) := by
  change (((graphRaw R n).action false (ofArrow (k := R) (Q := P1V false)
    (mkA (withPin := false) (.kron 2 isX) rfl))).unop _ 7).1 u = _
  rw [(graphRaw R n).action_ofArrow]
  change ((graphRaw R n).labelEnd (.kron 2 isX) _ 7).1 u = _
  rw [(graphRaw R n).labelEnd_apply_self]
  change (graphAct00 R n (.kron 2 isX) rfl ((singleV R (graphRaw R n) 6 (v, 0) 6).1)) u = _
  rw [singleV_apply_self]
  cases isX
  · dsimp only [graphAct00, polyMulY, LinearMap.coe_mk, AddHom.coe_mk]; simp
  · dsimp only [graphAct00, polyMulX, LinearMap.coe_mk, AddHom.coe_mk]; simp

private lemma graphRaw_g_q1_xQ_on_4 (n : ℕ) (k : Fin 3) (isX : Bool) (c : R) (u : Fin (n + 4)) :
    ((((graphRaw R n).action false (ag R * aq1 R k * pA R (.kron 2 isX) rfl)).unop
      (singleV R (graphRaw R n) 4 (fun _ ↦ c, 0))) 7).1 u =
      if isX then (if u.1 = k.1 then c else 0)
      else (if u.1 = k.1 + 1 then c else 0) := by
  rw [map_mul, MulOpposite.unop_mul, map_mul, MulOpposite.unop_mul]
  change (((graphRaw R n).action false (pA R (.kron 2 isX) rfl)).unop
    (((graphRaw R n).action false (aq1 R k)).unop
      (((graphRaw R n).action false (ag R)).unop (singleV R (graphRaw R n) 4 (fun _ ↦ c, 0)))) 7).1 u = _
  rw [graphRaw_g_on_4]
  have hq : ((graphRaw R n).action false (aq1 R k)).unop (singleV R (graphRaw R n) 5 (fun _ ↦ c, 0)) =
      singleV R (graphRaw R n) 6 (fun t ↦ if t.1 = k.1 then c else 0, 0) := by
    funext w
    change ((graphRaw R n).action false (ofArrow (k := R) (Q := P1V false)
      (mkA (withPin := false) (.q 1 k) rfl))).unop _ w = _
    rw [(graphRaw R n).action_ofArrow]
    change (graphRaw R n).labelEnd (.q 1 k) _ w = _
    by_cases hw : w = 6
    · subst hw; rw [(graphRaw R n).labelEnd_apply_self, singleV_apply_self]
      refine Prod.ext (funext fun t ↦ ?_) (funext fun t ↦ t.elim0)
      rw [singleV_apply_self]; rfl
    · rw [(graphRaw R n).labelEnd_apply_ne hw, singleV_apply_ne R _ hw]
  rw [hq, graphRaw_kron2_on_6_eval]
  cases isX <;> dsimp only <;> split_ifs <;> first | rfl | omega

private lemma graphRaw_t_q0_xQ_on_4 (n : ℕ) (k : Fin 3) (c : R) (u : Fin (n + 4)) :
    ((((graphRaw R n).action false (at_ R * aq0 R k * xQ R)).unop
      (singleV R (graphRaw R n) 4 (fun _ ↦ c, 0))) 7).1 u =
      if u.1 = n + k.1 then -c else 0 := by
  rw [map_mul, MulOpposite.unop_mul, map_mul, MulOpposite.unop_mul]
  change (((graphRaw R n).action false (xQ R)).unop
    (((graphRaw R n).action false (aq0 R k)).unop
      (((graphRaw R n).action false (at_ R)).unop (singleV R (graphRaw R n) 4 (fun _ ↦ c, 0)))) 7).1 u = _
  rw [graphRaw_t_on_4]
  have hq : ((graphRaw R n).action false (aq0 R k)).unop (singleV R (graphRaw R n) 5 (fun _ ↦ c, 0)) =
      singleV R (graphRaw R n) 6 (fun t ↦ if t.1 = n + k.1 then -c else 0, 0) := by
    funext w
    change ((graphRaw R n).action false (ofArrow (k := R) (Q := P1V false)
      (mkA (withPin := false) (.q 0 k) rfl))).unop _ w = _
    rw [(graphRaw R n).action_ofArrow]
    change (graphRaw R n).labelEnd (.q 0 k) _ w = _
    by_cases hw : w = 6
    · subst hw; rw [(graphRaw R n).labelEnd_apply_self, singleV_apply_self]
      refine Prod.ext (funext fun t ↦ ?_) (funext fun t ↦ t.elim0)
      rw [singleV_apply_self]; rfl
    · rw [(graphRaw R n).labelEnd_apply_ne hw, singleV_apply_ne R _ hw]
  rw [hq]
  change (((graphRaw R n).action false (pA R (.kron 2 true) rfl)).unop
    (singleV R (graphRaw R n) 6 (fun t ↦ if t.1 = n + k.1 then -c else 0, 0)) 7).1 u = _
  rw [graphRaw_kron2_on_6_eval]
  simp only [↓reduceIte]
  split_ifs <;> first | rfl | omega

private lemma p1AVal_dot3_zero {i j : ℕ} {s : ℤ} (f : P1Var0 R i j s)
    (φ ψ : Fin 3 → pathAlgebra R (P1V false)) (s_ : pathAlgebra R (P1V false))
    (hφ : ∀ k x, p1AVal f (φ k) x = 0) (hs : ∀ x, p1AVal f s_ x = 0)
    (hψ : ∀ k x, p1AVal f (ψ k) x = 0) (x : (graphRaw R i).Carrier) :
    p1AVal f (dot3 R φ s_ ψ) x = 0 :=
  p1AVal_add_zero R f
    (p1AVal_add_zero R f
      (p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (hφ 0) hs) (hψ 0))
      (p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (hφ 1) hs) (hψ 1)))
    (p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (hφ 2) hs) (hψ 2)) x

private lemma p1AVal_tele3_zero {i j : ℕ} {s : ℤ} (f : P1Var0 R i j s)
    (φ ψ : Fin 3 → pathAlgebra R (P1V false)) (φR : Fin 4 → pathAlgebra R (P1V false))
    (s_ : pathAlgebra R (P1V false)) (ψR : Fin 2 → pathAlgebra R (P1V false))
    (hφ : ∀ k x, p1AVal f (φ k) x = 0) (hφR : ∀ k x, p1AVal f (φR k) x = 0)
    (hs : ∀ x, p1AVal f s_ x = 0) (hψ : ∀ k x, p1AVal f (ψ k) x = 0)
    (hψR : ∀ k x, p1AVal f (ψR k) x = 0)
    (hxR : ∀ x, p1AVal f (xR R) x = 0) (hxQ : ∀ x, p1AVal f (xQ R) x = 0)
    (hyQ : ∀ x, p1AVal f (yQ R) x = 0) (x : (graphRaw R i).Carrier) :
    p1AVal f (tele3 R φ φR s_ ψ ψR) x = 0 := by
  have hm : ∀ {a b : pathAlgebra R (P1V false)},
      (∀ y, p1AVal f a y = 0) → (∀ y, p1AVal f b y = 0) → ∀ y, p1AVal f (a * b) y = 0 :=
    fun ha hb ↦ p1AVal_mul_zero_of_both R f ha hb
  dsimp only [tele3]
  refine p1AVal_sub_zero R f (p1AVal_sub_zero R f (p1AVal_sub_zero R f ?_ ?_) ?_) ?_ x
  · exact hm (hm (hm (hφR 0) hs) (hψ 0)) hxQ
  · exact hm (hm (hm (hφR 3) hs) (hψ 2)) hyQ
  · exact p1AVal_add_zero R f (hm (hm (hm (hφR 1) hs) (hψ 1)) hxQ) (hm (hm (hm hxR (hφ 0)) hs) (hψR 0))
  · exact p1AVal_add_zero R f (hm (hm (hm (hφR 2) hs) (hψ 2)) hxQ) (hm (hm (hm hxR (hφ 1)) hs) (hψR 1))

private lemma hom2_eq_zero_of_toLM_eq_zero {a0 a1 b0 b1 : ℕ} {d : ℤ}
    {f : Hom2 R a0 a1 b0 b1 d} (hf : f.toLM = 0) : f = 0 := by
  have h1 := Hom2.ofLM_toLM f
  rw [hf, Hom2.ofLM_zero] at h1
  exact h1.symm

private lemma p1AVal_mul_left_only {i j : ℕ} {s : ℤ} (f : P1Var0 R i j s)
    (a b : pathAlgebra R (P1V false)) (hb : ∀ y, p1AVal f b y = 0)
    (x : (graphRaw R i).Carrier) :
    p1AVal f (a * b) x = ((graphRaw R j).action false b).unop (p1AVal f a x) := by
  rw [p1AVal_mul_path, hb, zero_add]

private lemma p1AVal_mul_right_only {i j : ℕ} {s : ℤ} (f : P1Var0 R i j s)
    (a b : pathAlgebra R (P1V false)) (ha : ∀ y, p1AVal f a y = 0)
    (x : (graphRaw R i).Carrier) :
    p1AVal f (a * b) x = p1AVal f b (((graphRaw R i).action false a).unop x) := by
  rw [p1AVal_mul_path, ha, map_zero, add_zero]

/-! ## Section 1: Part Lam-AB — `((0, 0), abLam) ↦ -tM2 + tN2` -/

private lemma p1VVal_restAB_zero {i j : ℕ} (ab : LayerABX R i j 1) :
    p1VVal (restToP1Var R i j 1 ((0, 0), ab)) = 0 := by
  apply LinearMap.ext; intro v; funext w
  change p1VVal (coordToP1Var R i j 1 ((fullCoordSplitEquiv R i j 1).symm (((0, 0), 0), ab))) v w = 0
  rw [p1VVal_coordToP1Var]
  change (0 : Hom2 R _ _ _ _ 1).toLM (v w) = 0
  rw [Hom2.toLM_zero]; rfl

private lemma p1AVal_restAB_ne3_zero {i j : ℕ} (ab : LayerABX R i j 1)
    (l : P1Label) (hl0 : l.isPin = false) (hl3 : labelLayer l ≠ 3)
    (x : (graphRaw R i).Carrier) :
    p1AVal (restToP1Var R i j 1 ((0, 0), ab)) (pA R (withPin := false) l hl0) x = 0 := by
  change p1AVal (coordToP1Var R i j 1 ((fullCoordSplitEquiv R i j 1).symm (((0, 0), 0), ab)))
    (pA R (withPin := false) l hl0) x = 0
  rw [p1AVal_coordToP1Var]
  have hcoord : ((fullCoordSplitEquiv R i j 1).symm (((0, 0), 0), ab)).2 ⟨l, hl0⟩ = 0 := by
    have hcases : labelLayer l = 0 ∨ labelLayer l = 1 ∨ labelLayer l = 2 ∨ labelLayer l = 3 := by
      cases l with
      | abv w _ | abvR w _ => fin_cases w <;> simp [labelLayer]
      | _ => simp [labelLayer]
    rcases hcases with h0 | h1 | h2 | h3
    · exact fullCoordSplitEquiv_symm_snd_0 R (((0, 0), 0), ab) ⟨l, hl0⟩ h0
    · exact fullCoordSplitEquiv_symm_snd_1 R (((0, 0), 0), ab) ⟨l, hl0⟩ h1
    · exact fullCoordSplitEquiv_symm_snd_2 R (((0, 0), 0), ab) ⟨l, hl0⟩ h2
    · exact absurd h3 hl3
  rw [hcoord, Hom2.toLM_zero, LinearMap.zero_apply, map_zero]

private lemma p1AVal_abLam_mn_zero (j : ℕ) (lam : Fin (0 + j) → R) (w : Fin 2)
    (x : (graphRaw R 0).Carrier) :
    p1AVal (restToP1Var R 0 j 1 ((0, 0), abLam R 0 j lam)) (pA R (.mn w) rfl) x = 0 := by
  change p1AVal (coordToP1Var R 0 j 1 ((fullCoordSplitEquiv R 0 j 1).symm (((0, 0), 0), abLam R 0 j lam)))
    (pA R (.mn w) rfl) x = 0
  rw [p1AVal_coordToP1Var, fullCoordSplitEquiv_symm_snd_3 R (((0, 0), 0), abLam R 0 j lam) ⟨.mn w, rfl⟩ rfl]
  dsimp only [abLam]
  rw [abSDR_i_mn_zero, Hom2.toLM_zero, LinearMap.zero_apply, map_zero]

private lemma p1AVal_abLam_mn_one (j : ℕ) (lam : Fin (1 + j) → R) (w : Fin 2) :
    p1AVal (restToP1Var R 1 j 1 ((0, 0), abLam R 1 j lam)) (pA R (.mn w) rfl) (pSrcVec1 R 1 0) =
      singleV R (graphRaw R j) 4 (fun _ ↦
        if w.1 = 0 then finRevFunEquiv R (1 + j) lam ⟨j, by omega⟩
        else finRevFunEquiv R (1 + j) lam ⟨0, by omega⟩, 0) := by
  change p1AVal (coordToP1Var R 1 j 1 ((fullCoordSplitEquiv R 1 j 1).symm (((0, 0), 0), abLam R 1 j lam)))
    (pA R (.mn w) rfl) (pSrcVec1 R 1 0) = _
  rw [p1AVal_coordToP1Var, fullCoordSplitEquiv_symm_snd_3 R (((0, 0), 0), abLam R 1 j lam) ⟨.mn w, rfl⟩ rfl]
  congr 1
  refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0)
  fin_cases r
  change (((abLam R 1 j lam ⟨⟨.mn w, rfl⟩, rfl⟩).toLM (pSrcVec1 R 1 0 1)).1 0) = _
  dsimp only [pSrcVec1]; rw [singleV_apply_self]
  change ((((abSDR R 1 j).i 1 (fun _ ↦ finRevFunEquiv R (1 + j) lam)) ⟨⟨.mn w, rfl⟩, rfl⟩).f00 ⟨by norm_num⟩ (Pi.single 0 1)) 0 = _
  exact abSDR_i_mn_one R j (finRevFunEquiv R (1 + j) lam) w

private lemma p1AVal_abLam_mn_succ2 (m j : ℕ) (lam : Fin (m + 2 + j) → R) (w : Fin 2)
    (x : (graphRaw R (m + 2)).Carrier) :
    p1AVal (restToP1Var R (m + 2) j 1 ((0, 0), abLam R (m + 2) j lam)) (pA R (.mn w) rfl) x = 0 := by
  change p1AVal (coordToP1Var R (m + 2) j 1
    ((fullCoordSplitEquiv R (m + 2) j 1).symm (((0, 0), 0), abLam R (m + 2) j lam)))
    (pA R (.mn w) rfl) x = 0
  rw [p1AVal_coordToP1Var, fullCoordSplitEquiv_symm_snd_3 R (((0, 0), 0), abLam R (m + 2) j lam) ⟨.mn w, rfl⟩ rfl]
  dsimp only [abLam]
  rw [abSDR_i_mn_succ2, Hom2.toLM_zero, LinearMap.zero_apply, map_zero]

private lemma p1AVal_abLam_mnR_succ2 (m j : ℕ) (lam : Fin (m + 2 + j) → R)
    (w : Fin 2) (isX : Bool) (u : Fin (m + 1)) :
    p1AVal (restToP1Var R (m + 2) j 1 ((0, 0), abLam R (m + 2) j lam)) (pA R (.mnR w isX) rfl)
      (pSrcVec0 R (m + 2) u) =
      singleV R (graphRaw R j) 4 (fun _ ↦
        let P := finRevFunEquiv R (m + 2 + j) lam
        if !isX then (if w.1 = 0 then P ⟨j + u.1, by omega⟩ else P ⟨u.1, by omega⟩)
        else if u.1 = m then -(if w.1 = 0 then P ⟨j + (m + 1), by omega⟩ else P ⟨m + 1, by omega⟩)
        else 0, 0) := by
  change p1AVal (coordToP1Var R (m + 2) j 1
    ((fullCoordSplitEquiv R (m + 2) j 1).symm (((0, 0), 0), abLam R (m + 2) j lam)))
    (pA R (.mnR w isX) rfl) (pSrcVec0 R (m + 2) u) = _
  rw [p1AVal_coordToP1Var, fullCoordSplitEquiv_symm_snd_3 R (((0, 0), 0), abLam R (m + 2) j lam) ⟨.mnR w isX, rfl⟩ rfl]
  congr 1
  refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0)
  fin_cases r
  change (((abLam R (m + 2) j lam ⟨⟨.mnR w isX, rfl⟩, rfl⟩).toLM (pSrcVec0 R (m + 2) u 0)).1 0) = _
  dsimp only [pSrcVec0]; rw [singleV_apply_self]
  change ((((abSDR R (m + 2) j).i 1 (fun _ ↦ finRevFunEquiv R (m + 2 + j) lam)) ⟨⟨.mnR w isX, rfl⟩, rfl⟩).f10 ⟨by norm_num⟩ (Pi.single u 1)) 0 = _
  exact abSDR_i_mnR_succ2 R m j (finRevFunEquiv R (m + 2 + j) lam) w isX u

private lemma p1AVal_restAB_pa_pb_zero {i j : ℕ} (ab : LayerABX R i j 1) :
    (∀ x, p1AVal (restToP1Var R i j 1 ((0, 0), ab)) (pa0 R) x = 0) ∧
    (∀ x, p1AVal (restToP1Var R i j 1 ((0, 0), ab)) (pa1 R) x = 0) ∧
    (∀ x, p1AVal (restToP1Var R i j 1 ((0, 0), ab)) (pb0 R) x = 0) ∧
    (∀ x, p1AVal (restToP1Var R i j 1 ((0, 0), ab)) (pb1 R) x = 0) ∧
    (∀ x, p1AVal (restToP1Var R i j 1 ((0, 0), ab)) (spa0 R) x = 0) ∧
    (∀ x, p1AVal (restToP1Var R i j 1 ((0, 0), ab)) (spa1 R) x = 0) ∧
    (∀ x, p1AVal (restToP1Var R i j 1 ((0, 0), ab)) (spa2 R) x = 0) ∧
    (∀ x, p1AVal (restToP1Var R i j 1 ((0, 0), ab)) (spb0 R) x = 0) ∧
    (∀ x, p1AVal (restToP1Var R i j 1 ((0, 0), ab)) (spb1 R) x = 0) ∧
    (∀ x, p1AVal (restToP1Var R i j 1 ((0, 0), ab)) (spb2 R) x = 0) := by
  let f := restToP1Var R i j 1 ((0, 0), ab)
  have hne : ∀ (l : P1Label) (hl0 : l.isPin = false), labelLayer l ≠ 3 →
      ∀ x, p1AVal f (pA R (withPin := false) l hl0) x = 0 :=
    fun l hl0 h ↦ p1AVal_restAB_ne3_zero R ab l hl0 h
  have hm : ∀ {a b : pathAlgebra R (P1V false)},
      (∀ x, p1AVal f a x = 0) → (∀ x, p1AVal f b x = 0) → ∀ x, p1AVal f (a * b) x = 0 :=
    fun ha hb ↦ p1AVal_mul_zero_of_both R f ha hb
  refine ⟨hm (hm (hne _ rfl (by decide)) (hne _ rfl (by decide))) (hne _ rfl (by decide)),
    hm (hm (hne _ rfl (by decide)) (hne _ rfl (by decide))) (hne _ rfl (by decide)),
    hm (hm (hne _ rfl (by decide)) (hne _ rfl (by decide))) (hne _ rfl (by decide)),
    hm (hm (hne _ rfl (by decide)) (hne _ rfl (by decide))) (hne _ rfl (by decide)),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact p1AVal_add_zero R f (hm (hne _ rfl (by decide)) (hne _ rfl (by decide)))
      (hm (hm (hne _ rfl (by decide)) (hne _ rfl (by decide))) (hne _ rfl (by decide)))
  · exact p1AVal_add_zero R f (p1AVal_neg_zero R f (hm (hne _ rfl (by decide)) (hne _ rfl (by decide))))
      (hm (hm (hne _ rfl (by decide)) (hne _ rfl (by decide))) (hne _ rfl (by decide)))
  · exact p1AVal_add_zero R f
      (p1AVal_add_zero R f (p1AVal_neg_zero R f (hm (hne _ rfl (by decide)) (hne _ rfl (by decide))))
        (hm (hm (hne _ rfl (by decide)) (hne _ rfl (by decide))) (hne _ rfl (by decide))))
      (hm (hm (hne _ rfl (by decide)) (hne _ rfl (by decide))) (hne _ rfl (by decide)))
  · exact p1AVal_add_zero R f (hm (hne _ rfl (by decide)) (hne _ rfl (by decide)))
      (hm (hm (hne _ rfl (by decide)) (hne _ rfl (by decide))) (hne _ rfl (by decide)))
  · exact p1AVal_add_zero R f (p1AVal_neg_zero R f (hm (hne _ rfl (by decide)) (hne _ rfl (by decide))))
      (hm (hm (hne _ rfl (by decide)) (hne _ rfl (by decide))) (hne _ rfl (by decide)))
  · exact p1AVal_add_zero R f
      (p1AVal_add_zero R f (p1AVal_neg_zero R f (hm (hne _ rfl (by decide)) (hne _ rfl (by decide))))
        (hm (hm (hne _ rfl (by decide)) (hne _ rfl (by decide))) (hne _ rfl (by decide))))
      (hm (hm (hne _ rfl (by decide)) (hne _ rfl (by decide))) (hne _ rfl (by decide)))

/-- Case `i = 0` of Part Lam-AB (`-tM2 + tN2 = 0`). -/
private lemma twist_F_abLam_zero (j : ℕ) (lam : Fin (0 + j) → R) (d : Fin (2 * (0 + j) + 1)) :
    (fSDR R 0 j).p 2 ((splitRest R 0 j).δ 1 ((0, 0), abLam R 0 j lam)) ⟨rfl⟩ d = 0 := by
  let f := restToP1Var R 0 j 1 ((0, 0), abLam R 0 j lam)
  have hV : p1VVal f = 0 := p1VVal_restAB_zero R (abLam R 0 j lam)
  have hne : ∀ (l : P1Label) (hl0 : l.isPin = false), labelLayer l ≠ 3 →
      ∀ x, p1AVal f (pA R (withPin := false) l hl0) x = 0 :=
    fun l hl0 h ↦ p1AVal_restAB_ne3_zero R (abLam R 0 j lam) l hl0 h
  have hm : ∀ {a b : pathAlgebra R (P1V false)},
      (∀ x, p1AVal f a x = 0) → (∀ x, p1AVal f b x = 0) → ∀ x, p1AVal f (a * b) x = 0 :=
    fun ha hb ↦ p1AVal_mul_zero_of_both R f ha hb
  obtain ⟨hpa0, hpa1, hpb0, hpb1, _⟩ := p1AVal_restAB_pa_pb_zero R (abLam R 0 j lam)
  have hiota : p1AVal (p1VarD f) (aiota1 R) = 0 :=
    p1AVal_d_eq_zero_of_v_and_bdry R f ⟨.iota1, rfl⟩ (fun x ↦ by rw [hV]; simp) (fun x ↦ p1AVal_zero_path R f x)
  have hrel6 : ∀ k : Fin 3, p1AVal (p1VarD f) (ar6 R k) = 0 := fun k ↦
    p1AVal_d_eq_zero_of_v_and_bdry R f ⟨.rel6 k, rfl⟩ (fun x ↦ by rw [hV]; simp) (fun x ↦ by
      fin_cases k
      · exact p1AVal_sub_zero R f
          (hm (hm (hne _ rfl (by decide)) (p1AVal_sub_zero R f (hne _ rfl (by decide)) (hne _ rfl (by decide))))
            (hne _ rfl (by decide)))
          (hm hpa0 (hne _ rfl (by decide))) x
      · exact p1AVal_add_zero R f
          (hm (hm (hne _ rfl (by decide)) (p1AVal_sub_zero R f (hne _ rfl (by decide)) (hne _ rfl (by decide))))
            (hne _ rfl (by decide)))
          (hm (p1AVal_abLam_mn_zero R j lam 0) (hne _ rfl (by decide))) x
      · exact p1AVal_sub_zero R f
          (hm (hm (hne _ rfl (by decide)) (p1AVal_sub_zero R f (hne _ rfl (by decide)) (hne _ rfl (by decide))))
            (hne _ rfl (by decide)))
          (hm hpa1 (hne _ rfl (by decide))) x)
  have hrel7 : p1AVal (p1VarD f) (ar7_1 R) = 0 :=
    p1AVal_d_eq_zero_of_v_and_bdry R f ⟨.rel7_1, rfl⟩ (fun x ↦ by rw [hV]; simp) (fun x ↦
      p1AVal_add_zero R f
        (hm (hne _ rfl (by decide)) (p1AVal_dot3_zero R f _ _ _
          (fun _ ↦ hne _ rfl (by simp [labelLayer])) (hne _ rfl (by decide)) (fun _ ↦ hne _ rfl (by simp [labelLayer]))))
        (p1AVal_add_zero R f
          (p1AVal_sub_zero R f
            (hm (hm hpb0 (hne _ rfl (by decide))) (hne _ rfl (by decide)))
            (hm (hm (p1AVal_abLam_mn_zero R j lam 1) (hne _ rfl (by decide))) (hne _ rfl (by decide))))
          (hm (hm hpb1 (hne _ rfl (by decide))) (hne _ rfl (by decide)))) x)
  rcases j with _ | _ | _ | n
  · rw [fSDR_p_δ_le1_le2 R (Or.inl rfl) (by omega)]
    change (if h : d.1 < 0 + 3 then (p1AVal (p1VarD f) (ar7_1 R) (pSrcVec1 R 0 0) 6).1 ⟨d.1, h⟩ else 0) +
      (if h : 2 * 0 ≤ d.1 then (p1AVal (p1VarD f) (ar6 R ⟨d.1 - 2 * 0, by omega⟩) (pSrcVec1 R 0 0) 5).1 0 else 0) = 0
    simp only [hrel6, hrel7, LinearMap.zero_apply, Pi.zero_apply, Prod.fst_zero]; split_ifs <;> ring
  · rw [fSDR_p_δ_le1_le2 R (Or.inl rfl) (by omega)]
    change (if h : d.1 < 1 + 3 then (p1AVal (p1VarD f) (ar7_1 R) (pSrcVec1 R 0 0) 6).1 ⟨d.1, h⟩ else 0) +
      (if h : 2 * 1 ≤ d.1 then (p1AVal (p1VarD f) (ar6 R ⟨d.1 - 2 * 1, by omega⟩) (pSrcVec1 R 0 0) 5).1 0 else 0) = 0
    simp only [hrel6, hrel7, LinearMap.zero_apply, Pi.zero_apply, Prod.fst_zero]; split_ifs <;> ring
  · rw [fSDR_p_δ_le1_le2 R (Or.inl rfl) (by omega)]
    change (if h : d.1 < 2 + 3 then (p1AVal (p1VarD f) (ar7_1 R) (pSrcVec1 R 0 0) 6).1 ⟨d.1, h⟩ else 0) +
      (if h : 2 * 2 ≤ d.1 then (p1AVal (p1VarD f) (ar6 R ⟨d.1 - 2 * 2, by omega⟩) (pSrcVec1 R 0 0) 5).1 0 else 0) = 0
    simp only [hrel6, hrel7, LinearMap.zero_apply, Pi.zero_apply, Prod.fst_zero]; split_ifs <;> ring
  · rw [fSDR_p_δ_le1_ge3 R (Or.inl rfl)]
    change (if h1 : d.1 < n + 6 then (p1AVal (p1VarD f) (ar7_1 R) (pSrcVec1 R 0 0) 6).1 ⟨d.1, h1⟩
      else if h2 : d.1 < 2 * n + 6 then (p1AVal (p1VarD f) (aiota1 R) (pSrcVec1 R 0 0) 3).2 ⟨2 * n + 5 - d.1, by change 2 * n + 5 - d.1 < n; omega⟩
      else (p1AVal (p1VarD f) (ar6 R ⟨d.1 - (2 * n + 6), by omega⟩) (pSrcVec1 R 0 0) 5).1 0) = 0
    simp only [hrel6, hrel7, hiota, LinearMap.zero_apply, Pi.zero_apply, Prod.fst_zero, Prod.snd_zero]
    split_ifs <;> rfl

/-- Case `i = 1` of Part Lam-AB (`d = 2j + 1 ↦ -P j`, `d = 1 ↦ +P 0`). -/
private lemma twist_F_abLam_one (j : ℕ) (lam : Fin (1 + j) → R) (d : Fin (2 * (1 + j) + 1)) :
    (fSDR R 1 j).p 2 ((splitRest R 1 j).δ 1 ((0, 0), abLam R 1 j lam)) ⟨rfl⟩ d =
      (if d.1 = 2 * j + 1 then -(finRevFunEquiv R (1 + j) lam ⟨j, by omega⟩) else 0) +
      (if d.1 = 1 then finRevFunEquiv R (1 + j) lam ⟨0, by omega⟩ else 0) := by
  let f := restToP1Var R 1 j 1 ((0, 0), abLam R 1 j lam)
  let P := finRevFunEquiv R (1 + j) lam
  have hV : p1VVal f = 0 := p1VVal_restAB_zero R (abLam R 1 j lam)
  have hne : ∀ (l : P1Label) (hl0 : l.isPin = false), labelLayer l ≠ 3 →
      ∀ x, p1AVal f (pA R (withPin := false) l hl0) x = 0 :=
    fun l hl0 h ↦ p1AVal_restAB_ne3_zero R (abLam R 1 j lam) l hl0 h
  have hm : ∀ {a b : pathAlgebra R (P1V false)},
      (∀ x, p1AVal f a x = 0) → (∀ x, p1AVal f b x = 0) → ∀ x, p1AVal f (a * b) x = 0 :=
    fun ha hb ↦ p1AVal_mul_zero_of_both R f ha hb
  obtain ⟨hpa0, hpa1, hpb0, hpb1, _⟩ := p1AVal_restAB_pa_pb_zero R (abLam R 1 j lam)
  have hgs : DifferentialGraded.gradedSign R 1 = (-1 : R) := by simp [DifferentialGraded.gradedSign]
  have hiota : p1AVal (p1VarD f) (aiota1 R) = 0 :=
    p1AVal_d_eq_zero_of_v_and_bdry R f ⟨.iota1, rfl⟩ (fun x ↦ by rw [hV]; simp) (fun x ↦ p1AVal_zero_path R f x)
  have hrel6 : ∀ k : Fin 3, (p1AVal (p1VarD f) (ar6 R k) (pSrcVec1 R 1 0) 5).1 0 =
      if k.1 = 1 then -(P ⟨j, by omega⟩) else 0 := by
    intro k
    rw [p1AVal_d f (ar6 R k) (pSrcVec1_mem_deg0 R (Or.inr rfl) 0), hV]
    simp only [LinearMap.zero_apply, map_zero, sub_self, zero_add, hgs, Int.negOnePow_zero, one_smul,
      neg_one_smul, Pi.neg_apply, Prod.fst_neg]
    change -(p1AVal f (liftDerivation R (p1DiagDeg (withPin := false)) (p1DiagBoundary R)
      (ofArrow (k := R) (Q := P1V false) (mkA (withPin := false) (.rel6 k) rfl))) (pSrcVec1 R 1 0) 5).1 0 = _
    rw [liftDerivation_ofArrow R _ _ (p1DiagBoundary_right R)]
    fin_cases k
    · change -(p1AVal f (aiota1 R * (aa R 0 - av R 0) * at_ R - pa0 R * ag R) (pSrcVec1 R 1 0) 5).1 0 = _
      rw [p1AVal_sub_zero R f
        (hm (hm (hne _ rfl (by decide)) (p1AVal_sub_zero R f (hne _ rfl (by decide)) (hne _ rfl (by decide))))
          (hne _ rfl (by decide)))
        (hm hpa0 (hne _ rfl (by decide)))]; simp
    · change -(p1AVal f (aiota1 R * (aa R 1 - av R 1) * at_ R + aM R * ag R) (pSrcVec1 R 1 0) 5).1 0 = _
      rw [p1AVal_add_path,
        hm (hm (hne _ rfl (by decide)) (p1AVal_sub_zero R f (hne _ rfl (by decide)) (hne _ rfl (by decide))))
          (hne _ rfl (by decide)), zero_add,
        p1AVal_mul_left_only R f (aM R) (ag R) (hne _ rfl (by decide)),
        p1AVal_abLam_mn_one R j lam 0]
      simp only [Fin.val_zero, ↓reduceIte]
      rw [graphRaw_g_on_4, singleV_apply_self]
    · change -(p1AVal f (aiota1 R * (aa R 2 - av R 2) * at_ R - pa1 R * ag R) (pSrcVec1 R 1 0) 5).1 0 = _
      rw [p1AVal_sub_zero R f
        (hm (hm (hne _ rfl (by decide)) (p1AVal_sub_zero R f (hne _ rfl (by decide)) (hne _ rfl (by decide))))
          (hne _ rfl (by decide)))
        (hm hpa1 (hne _ rfl (by decide)))]; simp
  have hrel7 : ∀ t : Fin (j + 3), (p1AVal (p1VarD f) (ar7_1 R) (pSrcVec1 R 1 0) 6).1 t =
      if t.1 = 1 then P ⟨0, by omega⟩ else 0 := by
    intro t
    rw [p1AVal_d f (ar7_1 R) (pSrcVec1_mem_deg0 R (Or.inr rfl) 0), hV]
    simp only [LinearMap.zero_apply, map_zero, sub_self, zero_add, hgs, Int.negOnePow_zero, one_smul,
      neg_one_smul, Pi.neg_apply, Prod.fst_neg]
    change -(p1AVal f (liftDerivation R (p1DiagDeg (withPin := false)) (p1DiagBoundary R)
      (ofArrow (k := R) (Q := P1V false) (mkA (withPin := false) .rel7_1 rfl))) (pSrcVec1 R 1 0) 6).1 t = _
    rw [liftDerivation_ofArrow R _ _ (p1DiagBoundary_right R)]
    change -(p1AVal f (aiota1 R * dot3 R (ab R) (at_ R) (aq0 R) +
      (pb0 R * ag R * aq1 R 0 - aN R * ag R * aq1 R 1 + pb1 R * ag R * aq1 R 2)) (pSrcVec1 R 1 0) 6).1 t = _
    rw [p1AVal_add_path, hm (hne _ rfl (by decide))
      (p1AVal_dot3_zero R f _ _ _ (fun _ ↦ hne _ rfl (by simp [labelLayer])) (hne _ rfl (by decide)) (fun _ ↦ hne _ rfl (by simp [labelLayer]))),
      zero_add, p1AVal_add_path, p1AVal_sub_path,
      hm (hm hpb0 (hne _ rfl (by decide))) (hne _ rfl (by decide)),
      hm (hm hpb1 (hne _ rfl (by decide))) (hne _ rfl (by decide)),
      zero_sub, add_zero, Pi.neg_apply, Prod.fst_neg, Pi.neg_apply, neg_neg,
      p1AVal_mul_left_only R f (aN R * ag R) (aq1 R 1) (hne _ rfl (by decide)),
      p1AVal_mul_left_only R f (aN R) (ag R) (hne _ rfl (by decide)),
      p1AVal_abLam_mn_one R j lam 1]
    simp only [Fin.val_one, one_ne_zero, ↓reduceIte]
    rw [graphRaw_g_on_4, graphRaw_q1_on_5_eval]; rfl
  rcases j with _ | _ | _ | n
  · rw [fSDR_p_δ_le1_le2 R (Or.inr rfl) (by omega)]
    change (if h : d.1 < 0 + 3 then (p1AVal (p1VarD f) (ar7_1 R) (pSrcVec1 R 1 0) 6).1 ⟨d.1, h⟩ else 0) +
      (if h : 2 * 0 ≤ d.1 then (p1AVal (p1VarD f) (ar6 R ⟨d.1 - 2 * 0, by omega⟩) (pSrcVec1 R 1 0) 5).1 0 else 0) = _
    simp only [hrel6, hrel7]; split_ifs <;> first | omega | ring
  · rw [fSDR_p_δ_le1_le2 R (Or.inr rfl) (by omega)]
    change (if h : d.1 < 1 + 3 then (p1AVal (p1VarD f) (ar7_1 R) (pSrcVec1 R 1 0) 6).1 ⟨d.1, h⟩ else 0) +
      (if h : 2 * 1 ≤ d.1 then (p1AVal (p1VarD f) (ar6 R ⟨d.1 - 2 * 1, by omega⟩) (pSrcVec1 R 1 0) 5).1 0 else 0) = _
    simp only [hrel6, hrel7]; split_ifs <;> first | omega | ring
  · rw [fSDR_p_δ_le1_le2 R (Or.inr rfl) (by omega)]
    change (if h : d.1 < 2 + 3 then (p1AVal (p1VarD f) (ar7_1 R) (pSrcVec1 R 1 0) 6).1 ⟨d.1, h⟩ else 0) +
      (if h : 2 * 2 ≤ d.1 then (p1AVal (p1VarD f) (ar6 R ⟨d.1 - 2 * 2, by omega⟩) (pSrcVec1 R 1 0) 5).1 0 else 0) = _
    simp only [hrel6, hrel7]; split_ifs <;> first | omega | ring
  · rw [fSDR_p_δ_le1_ge3 R (Or.inr rfl)]
    change (if h1 : d.1 < n + 6 then (p1AVal (p1VarD f) (ar7_1 R) (pSrcVec1 R 1 0) 6).1 ⟨d.1, h1⟩
      else if h2 : d.1 < 2 * n + 6 then (p1AVal (p1VarD f) (aiota1 R) (pSrcVec1 R 1 0) 3).2 ⟨2 * n + 5 - d.1, by change 2 * n + 5 - d.1 < n; omega⟩
      else (p1AVal (p1VarD f) (ar6 R ⟨d.1 - (2 * n + 6), by omega⟩) (pSrcVec1 R 1 0) 5).1 0) = _
    simp only [hrel6, hrel7, hiota, LinearMap.zero_apply, Pi.zero_apply, Prod.snd_zero]
    split_ifs <;> first | omega | ring

/-- Evaluation of `p1AVal (p1VarD (restToP1Var ((0, 0), abLam)))` on `rel6S` for `i = m + 2`. -/
private lemma p1AVal_d_abLam_rel6S (m j : ℕ) (lam : Fin (m + 2 + j) → R)
    (k : Fin 5) (r : Fin (m + 1)) :
    (p1AVal (p1VarD (restToP1Var R (m + 2) j 1 ((0, 0), abLam R (m + 2) j lam)))
      (pA R (.rel6S k) rfl) (pSrcVec0 R (m + 2) r) 5).1 0 =
      let P := finRevFunEquiv R (m + 2 + j) lam
      if k.1 = 1 then -(P ⟨j + r.1, by omega⟩)
      else if k.1 = 2 then (if r.1 = m then P ⟨j + m + 1, by omega⟩ else 0)
      else 0 := by
  let f := restToP1Var R (m + 2) j 1 ((0, 0), abLam R (m + 2) j lam)
  let P := finRevFunEquiv R (m + 2 + j) lam
  have hV : p1VVal f = 0 := p1VVal_restAB_zero R (abLam R (m + 2) j lam)
  have hne : ∀ (l : P1Label) (hl0 : l.isPin = false), labelLayer l ≠ 3 →
      ∀ x, p1AVal f (pA R (withPin := false) l hl0) x = 0 :=
    fun l hl0 h ↦ p1AVal_restAB_ne3_zero R (abLam R (m + 2) j lam) l hl0 h
  have hm : ∀ {a b : pathAlgebra R (P1V false)},
      (∀ x, p1AVal f a x = 0) → (∀ x, p1AVal f b x = 0) → ∀ x, p1AVal f (a * b) x = 0 :=
    fun ha hb ↦ p1AVal_mul_zero_of_both R f ha hb
  obtain ⟨_, _, _, _, hspa0, hspa1, hspa2, _, _, _⟩ := p1AVal_restAB_pa_pb_zero R (abLam R (m + 2) j lam)
  have hgs : DifferentialGraded.gradedSign R 1 = (-1 : R) := by simp [DifferentialGraded.gradedSign]
  have hneg1 : ((1 : ℤ).negOnePow : ℤˣ) = -1 := by decide
  rw [p1AVal_d f (pA R (.rel6S k) rfl) (pSrcVec0_mem_deg1 R m r), hV]
  simp only [LinearMap.zero_apply, map_zero, sub_self, zero_add, hgs, hneg1, Units.neg_smul,
    one_smul, neg_one_smul, neg_neg]
  change (p1AVal f (liftDerivation R (p1DiagDeg (withPin := false)) (p1DiagBoundary R)
    (ofArrow (k := R) (Q := P1V false) (mkA (withPin := false) (.rel6S k) rfl))) (pSrcVec0 R (m + 2) r) 5).1 0 = _
  rw [liftDerivation_ofArrow R _ _ (p1DiagBoundary_right R)]
  have hterm : ∀ (l1 l2 l3 : P1Label) (h1 : l1.isPin = false) (h2 : l2.isPin = false) (h3 : l3.isPin = false),
      labelLayer l1 ≠ 3 → labelLayer l2 ≠ 3 → labelLayer l3 ≠ 3 →
      ∀ x, p1AVal f (pA R l1 h1 * (pA R l2 h2 - pA R l3 h3) * at_ R) x = 0 :=
    fun l1 l2 l3 h1 h2 h3 hl1 hl2 hl3 ↦
      hm (hm (hne l1 h1 hl1) (p1AVal_sub_zero R f (hne l2 h2 hl2) (hne l3 h3 hl3))) (hne _ rfl (by decide))
  fin_cases k
  · change (p1AVal f (yP R * ar6 R 0 - (-(aiotaRY R * (aa R 0 - av R 0) * at_ R) +
      aiota00 R * (aaR R 0 - avR R 0) * at_ R - spa0 R * ag R)) (pSrcVec0 R (m + 2) r) 5).1 0 = 0
    rw [p1AVal_sub_zero R f (hm (hne _ rfl (by decide)) (hne _ rfl (by decide)))
      (p1AVal_sub_zero R f
        (p1AVal_add_zero R f (p1AVal_neg_zero R f (hterm _ _ _ rfl rfl rfl (by decide) (by decide) (by decide)))
          (hterm _ _ _ rfl rfl rfl (by decide) (by decide) (by decide)))
        (hm hspa0 (hne _ rfl (by decide))))]; rfl
  · change (p1AVal f (yP R * ar6 R 1 - (-(aiotaRY R * (aa R 1 - av R 1) * at_ R) -
      aiota00 R * (aaR R 1 - avR R 1) * at_ R + aiotaR0 R * (aa R 0 - av R 0) * at_ R +
      aiota01 R * (aaR R 0 - avR R 0) * at_ R + aMR R false * ag R)) (pSrcVec0 R (m + 2) r) 5).1 0 = _
    rw [p1AVal_sub_path, hm (hne _ rfl (by decide)) (hne _ rfl (by decide)), zero_sub,
      p1AVal_add_path, p1AVal_add_zero R f
        (p1AVal_add_zero R f
          (p1AVal_sub_zero R f (p1AVal_neg_zero R f (hterm _ _ _ rfl rfl rfl (by decide) (by decide) (by decide)))
            (hterm _ _ _ rfl rfl rfl (by decide) (by decide) (by decide)))
          (hterm _ _ _ rfl rfl rfl (by decide) (by decide) (by decide)))
        (hterm _ _ _ rfl rfl rfl (by decide) (by decide) (by decide)), zero_add,
      p1AVal_mul_left_only R f (aMR R false) (ag R) (hne _ rfl (by decide)),
      p1AVal_abLam_mnR_succ2 R m j lam 0 false r]
    simp only [Bool.not_false, ↓reduceIte, Fin.val_zero]
    rw [graphRaw_g_on_4, Pi.neg_apply, Prod.fst_neg, singleV_apply_self]
    change -(P ⟨j + r.1, by omega⟩) = -(P ⟨j + r.1, by omega⟩); rfl
  · change (p1AVal f (xP R * ar6 R 1 - (-(aiotaRX R * (aa R 1 - av R 1) * at_ R) +
      aiota01 R * (aaR R 2 - avR R 2) * at_ R - aiotaR0 R * (aa R 2 - av R 2) * at_ R +
      aiota00 R * (aaR R 3 - avR R 3) * at_ R + aMR R true * ag R)) (pSrcVec0 R (m + 2) r) 5).1 0 = _
    rw [p1AVal_sub_path, hm (hne _ rfl (by decide)) (hne _ rfl (by decide)), zero_sub,
      p1AVal_add_path, p1AVal_add_zero R f
        (p1AVal_sub_zero R f
          (p1AVal_add_zero R f (p1AVal_neg_zero R f (hterm _ _ _ rfl rfl rfl (by decide) (by decide) (by decide)))
            (hterm _ _ _ rfl rfl rfl (by decide) (by decide) (by decide)))
          (hterm _ _ _ rfl rfl rfl (by decide) (by decide) (by decide)))
        (hterm _ _ _ rfl rfl rfl (by decide) (by decide) (by decide)), zero_add,
      p1AVal_mul_left_only R f (aMR R true) (ag R) (hne _ rfl (by decide)),
      p1AVal_abLam_mnR_succ2 R m j lam 0 true r]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Fin.val_zero]
    rw [graphRaw_g_on_4, Pi.neg_apply, Prod.fst_neg, singleV_apply_self]
    change -(if r.1 = m then -(P ⟨j + (m + 1), by omega⟩) else 0) = _
    simp only [show ¬ (2 = 1) by decide, ↓reduceIte]
    split_ifs <;> first | omega | simp [P, Nat.add_assoc]
  · change (p1AVal f (xP R * ar6 R 2 - (-(aiotaRX R * (aa R 2 - av R 2) * at_ R) +
      aiota01 R * (aaR R 3 - avR R 3) * at_ R - spa2 R * ag R)) (pSrcVec0 R (m + 2) r) 5).1 0 = 0
    rw [p1AVal_sub_zero R f (hm (hne _ rfl (by decide)) (hne _ rfl (by decide)))
      (p1AVal_sub_zero R f
        (p1AVal_add_zero R f (p1AVal_neg_zero R f (hterm _ _ _ rfl rfl rfl (by decide) (by decide) (by decide)))
          (hterm _ _ _ rfl rfl rfl (by decide) (by decide) (by decide)))
        (hm hspa2 (hne _ rfl (by decide))))]; rfl
  · change (p1AVal f (xP R * ar6 R 0 - yP R * ar6 R 2 - (-(aiotaRX R * (aa R 0 - av R 0) * at_ R) +
      aiotaRY R * (aa R 2 - av R 2) * at_ R + aiota01 R * (aaR R 1 - avR R 1) * at_ R -
      aiotaR0 R * (aa R 1 - av R 1) * at_ R + aiota00 R * (aaR R 2 - avR R 2) * at_ R -
      spa1 R * ag R)) (pSrcVec0 R (m + 2) r) 5).1 0 = 0
    rw [p1AVal_sub_zero R f
      (p1AVal_sub_zero R f (hm (hne _ rfl (by decide)) (hne _ rfl (by decide)))
        (hm (hne _ rfl (by decide)) (hne _ rfl (by decide))))
      (p1AVal_sub_zero R f
        (p1AVal_add_zero R f
          (p1AVal_sub_zero R f
            (p1AVal_add_zero R f
              (p1AVal_add_zero R f (p1AVal_neg_zero R f (hterm _ _ _ rfl rfl rfl (by decide) (by decide) (by decide)))
                (hterm _ _ _ rfl rfl rfl (by decide) (by decide) (by decide)))
              (hterm _ _ _ rfl rfl rfl (by decide) (by decide) (by decide)))
            (hterm _ _ _ rfl rfl rfl (by decide) (by decide) (by decide)))
          (hterm _ _ _ rfl rfl rfl (by decide) (by decide) (by decide)))
        (hm hspa1 (hne _ rfl (by decide))))]; rfl

/-- Evaluation of `p1AVal (p1VarD (restToP1Var ((0, 0), abLam)))` on `rel7S` for `i = m + 2`. -/
private lemma p1AVal_d_abLam_rel7S (m j : ℕ) (lam : Fin (m + 2 + j) → R)
    (isX : Bool) (r : Fin (m + 1)) (u : Fin (j + 4)) :
    (p1AVal (p1VarD (restToP1Var R (m + 2) j 1 ((0, 0), abLam R (m + 2) j lam)))
      (pA R (.rel7S isX) rfl) (pSrcVec0 R (m + 2) r) 7).1 u =
      let P := finRevFunEquiv R (m + 2 + j) lam
      if isX then (if u.1 = 2 ∧ r.1 = m then P ⟨m + 1, by omega⟩ else 0)
      else (if u.1 = 1 then -(P ⟨r.1, by omega⟩) else 0) := by
  let f := restToP1Var R (m + 2) j 1 ((0, 0), abLam R (m + 2) j lam)
  let P := finRevFunEquiv R (m + 2 + j) lam
  have hV : p1VVal f = 0 := p1VVal_restAB_zero R (abLam R (m + 2) j lam)
  have hne : ∀ (l : P1Label) (hl0 : l.isPin = false), labelLayer l ≠ 3 →
      ∀ x, p1AVal f (pA R (withPin := false) l hl0) x = 0 :=
    fun l hl0 h ↦ p1AVal_restAB_ne3_zero R (abLam R (m + 2) j lam) l hl0 h
  have hm : ∀ {a b : pathAlgebra R (P1V false)},
      (∀ x, p1AVal f a x = 0) → (∀ x, p1AVal f b x = 0) → ∀ x, p1AVal f (a * b) x = 0 :=
    fun ha hb ↦ p1AVal_mul_zero_of_both R f ha hb
  obtain ⟨_, _, hpb0, hpb1, _, _, _, hspb0, hspb1, hspb2⟩ := p1AVal_restAB_pa_pb_zero R (abLam R (m + 2) j lam)
  have hdot : ∀ x, p1AVal f (dot3 R (ab R) (at_ R) (aq0 R)) x = 0 :=
    p1AVal_dot3_zero R f _ _ _ (fun _ ↦ hne _ rfl (by simp [labelLayer])) (hne _ rfl (by decide)) (fun _ ↦ hne _ rfl (by simp [labelLayer]))
  have htele : ∀ x, p1AVal f (tele3 R (ab R) (abR R) (at_ R) (aq0 R) (aq0R R)) x = 0 :=
    p1AVal_tele3_zero R f _ _ _ _ _ (fun _ ↦ hne _ rfl (by simp [labelLayer])) (fun _ ↦ hne _ rfl (by simp [labelLayer]))
      (hne _ rfl (by decide)) (fun _ ↦ hne _ rfl (by simp [labelLayer])) (fun _ ↦ hne _ rfl (by simp [labelLayer]))
      (hne _ rfl (by decide)) (hne _ rfl (by decide)) (hne _ rfl (by decide))
  have hgs : DifferentialGraded.gradedSign R 1 = (-1 : R) := by simp [DifferentialGraded.gradedSign]
  have hneg1 : ((1 : ℤ).negOnePow : ℤˣ) = -1 := by decide
  rw [p1AVal_d f (pA R (.rel7S isX) rfl) (pSrcVec0_mem_deg1 R m r), hV]
  simp only [LinearMap.zero_apply, map_zero, sub_self, zero_add, hgs, hneg1, Units.neg_smul,
    one_smul, neg_one_smul, neg_neg]
  change (p1AVal f (liftDerivation R (p1DiagDeg (withPin := false)) (p1DiagBoundary R)
    (ofArrow (k := R) (Q := P1V false) (mkA (withPin := false) (.rel7S isX) rfl))) (pSrcVec0 R (m + 2) r) 7).1 u = _
  rw [liftDerivation_ofArrow R _ _ (p1DiagBoundary_right R)]
  cases isX
  · change (p1AVal f (ar7_0 R * yQ R - yP R * ar7_1 R * xQ R -
      (-(aiota00 R * tele3 R (ab R) (abR R) (at_ R) (aq0 R) (aq0R R)) +
       aiotaRY R * dot3 R (ab R) (at_ R) (aq0 R) * xQ R +
       (spb1 R * ag R * aq1 R 1 * yQ R + yP R * pb1 R * ag R * aq1R R 1 -
        spb0 R * ag R * aq1 R 0 * xQ R + aNR R false * ag R * aq1 R 1 * xQ R)))
      (pSrcVec0 R (m + 2) r) 7).1 u = _
    rw [p1AVal_sub_path,
      p1AVal_sub_zero R f (hm (hne _ rfl (by decide)) (hne _ rfl (by decide)))
        (hm (hm (hne _ rfl (by decide)) (hne _ rfl (by decide))) (hne _ rfl (by decide))),
      zero_sub, p1AVal_add_path,
      p1AVal_add_zero R f (p1AVal_neg_zero R f (hm (hne _ rfl (by decide)) htele))
        (hm (hm (hne _ rfl (by decide)) hdot) (hne _ rfl (by decide))), zero_add,
      p1AVal_add_path,
      p1AVal_sub_zero R f
        (p1AVal_add_zero R f
          (hm (hm (hm hspb1 (hne _ rfl (by decide))) (hne _ rfl (by decide))) (hne _ rfl (by decide)))
          (hm (hm (hm (hne _ rfl (by decide)) hpb1) (hne _ rfl (by decide))) (hne _ rfl (by decide))))
        (hm (hm (hm hspb0 (hne _ rfl (by decide))) (hne _ rfl (by decide))) (hne _ rfl (by decide))),
      zero_add, mul_assoc (aNR R false), mul_assoc (aNR R false),
      p1AVal_mul_left_only R f (aNR R false) (ag R * aq1 R 1 * xQ R)
        (hm (hm (hne _ rfl (by decide)) (hne _ rfl (by decide))) (hne _ rfl (by decide))),
      p1AVal_abLam_mnR_succ2 R m j lam 1 false r]
    simp only [Bool.not_false, ↓reduceIte, Fin.val_one, one_ne_zero]
    rw [Pi.neg_apply, Prod.fst_neg, Pi.neg_apply, graphRaw_g_q1_xQ_on_4 R j 1 true]
    simp only [Bool.false_eq_true, ↓reduceIte, Fin.val_one]
    split_ifs <;> first | rfl | simp
  · change (p1AVal f (ar7_0 R * xQ R - xP R * ar7_1 R * yQ R -
      (aiotaR0 R * dot3 R (ab R) (at_ R) (aq0 R) * xQ R +
       aiota01 R * tele3 R (ab R) (abR R) (at_ R) (aq0 R) (aq0R R) +
       aiotaRX R * dot3 R (ab R) (at_ R) (aq0 R) * yQ R +
       (-(xP R * pb0 R * ag R * aq1R R 0) + aNR R true * ag R * aq1 R 1 * yQ R -
        spb2 R * ag R * aq1 R 2 * yQ R))) (pSrcVec0 R (m + 2) r) 7).1 u = _
    rw [p1AVal_sub_path,
      p1AVal_sub_zero R f (hm (hne _ rfl (by decide)) (hne _ rfl (by decide)))
        (hm (hm (hne _ rfl (by decide)) (hne _ rfl (by decide))) (hne _ rfl (by decide))),
      zero_sub, p1AVal_add_path,
      p1AVal_add_zero R f
        (p1AVal_add_zero R f (hm (hm (hne _ rfl (by decide)) hdot) (hne _ rfl (by decide)))
          (hm (hne _ rfl (by decide)) htele))
        (hm (hm (hne _ rfl (by decide)) hdot) (hne _ rfl (by decide))), zero_add,
      p1AVal_sub_path,
      hm (hm (hm hspb2 (hne _ rfl (by decide))) (hne _ rfl (by decide))) (hne _ rfl (by decide)),
      sub_zero, p1AVal_add_path,
      p1AVal_neg_zero R f (hm (hm (hm (hne _ rfl (by decide)) hpb0) (hne _ rfl (by decide))) (hne _ rfl (by decide))),
      zero_add, mul_assoc (aNR R true), mul_assoc (aNR R true),
      p1AVal_mul_left_only R f (aNR R true) (ag R * aq1 R 1 * yQ R)
        (hm (hm (hne _ rfl (by decide)) (hne _ rfl (by decide))) (hne _ rfl (by decide))),
      p1AVal_abLam_mnR_succ2 R m j lam 1 true r]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Fin.val_one, one_ne_zero]
    rw [Pi.neg_apply, Prod.fst_neg, Pi.neg_apply, graphRaw_g_q1_xQ_on_4 R j 1 false]
    simp only [Bool.false_eq_true, ↓reduceIte, Fin.val_one]
    change -(if u.1 = 2 then if r.1 = m then -(P ⟨m + 1, by omega⟩) else 0 else 0) = _
    split_ifs <;> first | omega | (dsimp only [P]; rfl) | simp [P]

/-- `w0SDR.p 2` evaluation of `((0, 0), abLam)` for `i = m + 2`. -/
private lemma w0SDR_p_δ_abLam_succ2 (m j : ℕ) (lam : Fin (m + 2 + j) → R)
    (t : Fin (2 * j + 5)) (r : Fin (m + 1)) :
    (w0SDR R (m + 2) j).p 2 ((layerFSplitEquiv R (m + 2) j 2
      ((splitRest R (m + 2) j).δ 1 ((0, 0), abLam R (m + 2) j lam))).2.1) ⟨rfl⟩ t r =
      let P := finRevFunEquiv R (m + 2 + j) lam
      (if t.1 = 2 * j + 1 then -(P ⟨j + r.1, by omega⟩) else 0) +
      (if t.1 = 2 * j + 3 ∧ r.1 = m then -(P ⟨j + m + 1, by omega⟩) else 0) +
      (if t.1 = 1 then P ⟨r.1, by omega⟩ else 0) +
      (if t.1 = 3 ∧ r.1 = m then P ⟨m + 1, by omega⟩ else 0) := by
  let f := restToP1Var R (m + 2) j 1 ((0, 0), abLam R (m + 2) j lam)
  have hV : p1VVal f = 0 := p1VVal_restAB_zero R (abLam R (m + 2) j lam)
  have hne : ∀ (l : P1Label) (hl0 : l.isPin = false), labelLayer l ≠ 3 →
      ∀ x, p1AVal f (pA R (withPin := false) l hl0) x = 0 :=
    fun l hl0 h ↦ p1AVal_restAB_ne3_zero R (abLam R (m + 2) j lam) l hl0 h
  have hm : ∀ {a b : pathAlgebra R (P1V false)},
      (∀ x, p1AVal f a x = 0) → (∀ x, p1AVal f b x = 0) → ∀ x, p1AVal f (a * b) x = 0 :=
    fun ha hb ↦ p1AVal_mul_zero_of_both R f ha hb
  have hiR0 : p1AVal (p1VarD (restToP1Var R (m + 2) j 1 ((0, 0), abLam R (m + 2) j lam))) (aiotaR0 R) = 0 :=
    p1AVal_d_eq_zero_of_v_and_bdry R f ⟨.iotaR0, rfl⟩ (fun x ↦ by rw [hV]; simp)
      (fun x ↦ p1AVal_sub_zero R f (hm (hne _ rfl (by decide)) (hne _ rfl (by decide)))
        (hm (hne _ rfl (by decide)) (hne _ rfl (by decide))) x)
  have hiRX : p1AVal (p1VarD (restToP1Var R (m + 2) j 1 ((0, 0), abLam R (m + 2) j lam))) (aiotaRX R) = 0 :=
    p1AVal_d_eq_zero_of_v_and_bdry R f ⟨.iotaRX, rfl⟩ (fun x ↦ by rw [hV]; simp)
      (fun x ↦ p1AVal_sub_zero R f (hm (hne _ rfl (by decide)) (hne _ rfl (by decide)))
        (hm (hne _ rfl (by decide)) (hne _ rfl (by decide))) x)
  have hiRY : p1AVal (p1VarD (restToP1Var R (m + 2) j 1 ((0, 0), abLam R (m + 2) j lam))) (aiotaRY R) = 0 :=
    p1AVal_d_eq_zero_of_v_and_bdry R f ⟨.iotaRY, rfl⟩ (fun x ↦ by rw [hV]; simp)
      (fun x ↦ p1AVal_sub_zero R f (hm (hne _ rfl (by decide)) (hne _ rfl (by decide)))
        (hm (hne _ rfl (by decide)) (hne _ rfl (by decide))) x)
  have hr6 := p1AVal_d_abLam_rel6S R m j lam
  have hr7 := p1AVal_d_abLam_rel7S R m j lam
  clear f hV hne hm
  match j, lam, t, hiR0, hiRX, hiRY, hr6, hr7 with
  | 0, lam, t, _, _, _, hr6, hr7 =>
    rw [w0SDR_p_δ_succ2_le2 R (by omega)]
    simp only [hr6, hr7]
    rcases t with ⟨t, ht⟩
    interval_cases t <;> simp <;> split_ifs <;> ring
  | 1, lam, t, _, _, _, hr6, hr7 =>
    rw [w0SDR_p_δ_succ2_le2 R (by omega)]
    simp only [hr6, hr7]
    rcases t with ⟨t, ht⟩
    interval_cases t <;> simp <;> split_ifs <;> ring
  | 2, lam, t, _, _, _, hr6, hr7 =>
    rw [w0SDR_p_δ_succ2_le2 R (by omega)]
    simp only [hr6, hr7]
    rcases t with ⟨t, ht⟩
    interval_cases t <;> simp <;> split_ifs <;> ring
  | n + 3, lam, t, hiR0, hiRX, hiRY, hr6, hr7 =>
    rw [w0SDR_p_δ_succ2_ge3 R]
    dsimp only
    simp only [hr6, hr7, hiR0, hiRX, hiRY, LinearMap.zero_apply, Pi.zero_apply, Prod.snd_zero]
    by_cases h1 : t.1 < n + 6
    · rw [dite_eq_left h1]
      have hne1 : ¬ (t.1 = 2 * (n + 3) + 1) := by omega
      have hne2 : ¬ (t.1 = 2 * (n + 3) + 3 ∧ r.1 = m) := by omega
      simp only [hne1, hne2, ↓reduceIte, zero_add]
      by_cases h0 : 0 < t.1
      · rw [dite_eq_left h0]
        by_cases ht1 : t.1 = 1
        · simp [ht1]
        · by_cases ht3 : t.1 = 3
          · simp [ht3]
          · have h3' : ¬ (t.1 - 1 = 2) := by omega
            simp [ht1, ht3, h3']
      · have hne1' : ¬ (t.1 = 1) := by omega
        have hne3' : ¬ (t.1 = 3 ∧ r.1 = m) := by omega
        rw [dite_eq_right h0]
        simp [hne1', hne3']
    · rw [dite_eq_right h1]
      have hne1' : ¬ (t.1 = 1) := by omega
      have hne3' : ¬ (t.1 = 3 ∧ r.1 = m) := by omega
      simp only [hne1', hne3', ↓reduceIte, add_zero]
      by_cases h2 : t.1 = n + 6
      · rw [dite_eq_left h2]
        have hne_a : ¬ (t.1 = 2 * (n + 3) + 1) := by omega
        have hne_b : ¬ (t.1 = 2 * (n + 3) + 3 ∧ r.1 = m) := by omega
        have hne_c : ¬ (n + 6 = 1) := by omega
        have hne_d : ¬ (n + 5 = 2) := by omega
        simp only [hne_a, hne_b, hne_c, hne_d, false_and, ↓reduceIte]
        by_cases hn : n = 0 <;> simp [hn]
      · rw [dite_eq_right h2]
        by_cases h3 : t.1 < 2 * n + 7
        · rw [dite_eq_left h3]
          have hne_a : ¬ (t.1 = 2 * (n + 3) + 1) := by omega
          have hne_b : ¬ (t.1 = 2 * (n + 3) + 3 ∧ r.1 = m) := by omega
          have hne_c : ¬ (n + 6 = 2) := by omega
          simp only [hne_a, hne_b, hne_c, false_and, ↓reduceIte, Fin.val_zero, zero_ne_one,
            show ¬ ((0 : ℕ) = 2) by decide]
          split_ifs <;> simp
        · rw [dite_eq_right h3]
          by_cases h4 : t.1 = 2 * n + 7
          · rw [dite_eq_left h4]
            have hne_b : ¬ (t.1 = 2 * (n + 3) + 3 ∧ r.1 = m) := by omega
            have heq_a : t.1 = 2 * (n + 3) + 1 := by omega
            simp only [hne_b, ↓reduceIte]
            simp only [heq_a, ↓reduceIte, add_zero, Fin.val_one]
            by_cases hn : n = 0 <;> simp [hn]
          · rw [dite_eq_right h4]
            by_cases h5 : t.1 = 2 * n + 8
            · rw [dite_eq_left h5]
              have hne_a : ¬ (t.1 = 2 * (n + 3) + 1) := by omega
              have hne_b : ¬ (t.1 = 2 * (n + 3) + 3 ∧ r.1 = m) := by omega
              simp only [hne_a, hne_b, ↓reduceIte, add_zero, neg_zero,
                show (4 : Fin 5).1 = 4 from rfl, show ¬ (4 = 1) by decide, show ¬ (4 = 2) by decide]
            · rw [dite_eq_right h5]
              by_cases h6 : t.1 = 2 * n + 9
              · rw [dite_eq_left h6]
                have hne_a : ¬ (t.1 = 2 * (n + 3) + 1) := by omega
                have heq_b : t.1 = 2 * (n + 3) + 3 := by omega
                simp only [hne_a, ↓reduceIte]
                simp only [heq_b, true_and, ↓reduceIte, zero_add,
                  show (2 : Fin 5).1 = 2 from rfl, show ¬ (2 = 1) by decide]
                split_ifs <;> simp
              · rw [dite_eq_right h6]
                have hne_a : ¬ (t.1 = 2 * (n + 3) + 1) := by omega
                have hne_b : ¬ (t.1 = 2 * (n + 3) + 3 ∧ r.1 = m) := by omega
                simp only [hne_a, hne_b, ↓reduceIte, add_zero, neg_zero,
                  show (3 : Fin 5).1 = 3 from rfl, show ¬ (3 = 1) by decide, show ¬ (3 = 2) by decide]

/-- Case `i = m + 2` of Part Lam-AB (`-tM2 + tN2`). -/
private lemma twist_F_abLam_succ2 (m j : ℕ) (lam : Fin (m + 2 + j) → R)
    (d : Fin (2 * (m + 2 + j) + 1)) :
    (fSDR R (m + 2) j).p 2 ((splitRest R (m + 2) j).δ 1 ((0, 0), abLam R (m + 2) j lam)) ⟨rfl⟩ d =
      let P := finRevFunEquiv R (m + 2 + j) lam
      (if h : 2 * j + 1 ≤ d.1 ∧ d.1 < 2 * (m + 2 + j) ∧ d.1 % 2 = 1 then
        -(P ⟨j + (d.1 - 2 * j - 1) / 2, by omega⟩) else 0) +
      (if h : 1 ≤ d.1 ∧ d.1 < 2 * (m + 2) ∧ d.1 % 2 = 1 then
        P ⟨(d.1 - 1) / 2, by omega⟩ else 0) := by
  let P := finRevFunEquiv R (m + 2 + j) lam
  rw [fSDR_p_succ2]
  have hw : (w0SDR R (m + 2) j).p 2
      ((layerFSplitEquiv R (m + 2) j 2 ((splitRest R (m + 2) j).δ 1 ((0, 0), abLam R (m + 2) j lam))).2.1) ⟨rfl⟩ =
      fun (t : Fin (2 * j + 5)) (r : Fin (m + 1)) ↦
        (if t.1 = 2 * j + 1 then -(P ⟨j + r.1, by omega⟩) else 0) +
        (if t.1 = 2 * j + 3 ∧ r.1 = m then -(P ⟨j + m + 1, by omega⟩) else 0) +
        (if t.1 = 1 then P ⟨r.1, by omega⟩ else 0) +
        (if t.1 = 3 ∧ r.1 = m then P ⟨m + 1, by omega⟩ else 0) :=
    funext fun t ↦ funext fun r ↦ w0SDR_p_δ_abLam_succ2 R m j lam t r
  rw [hw]
  dsimp only [step2InjProj, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [Fin.val_cast]
  have hsplit : (∑ r : Fin (m + 1),
        if _ : 2 * r.1 ≤ d.1 ∧ d.1 - 2 * r.1 < 2 * j + 3 + 2 then
          (if d.1 - 2 * r.1 = 2 * j + 1 then -(P ⟨j + r.1, by omega⟩) else 0) +
          (if d.1 - 2 * r.1 = 2 * j + 3 ∧ r.1 = m then -(P ⟨j + m + 1, by omega⟩) else 0) +
          (if d.1 - 2 * r.1 = 1 then P ⟨r.1, by omega⟩ else 0) +
          (if d.1 - 2 * r.1 = 3 ∧ r.1 = m then P ⟨m + 1, by omega⟩ else 0)
        else 0) =
      (∑ r : Fin (m + 1),
        ((if d.1 = 2 * j + 1 + 2 * r.1 then -(P ⟨j + r.1, by omega⟩) else 0) +
         (if d.1 = 2 * j + 3 + 2 * m ∧ r.1 = m then -(P ⟨j + m + 1, by omega⟩) else 0))) +
      (∑ r : Fin (m + 1),
        ((if d.1 = 1 + 2 * r.1 then P ⟨r.1, by omega⟩ else 0) +
         (if d.1 = 3 + 2 * m ∧ r.1 = m then P ⟨m + 1, by omega⟩ else 0))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    split_ifs <;> first | omega | ring
  rw [hsplit]
  congr 1
  · by_cases h : 2 * j + 1 ≤ d.1 ∧ d.1 < 2 * (m + 2 + j) ∧ d.1 % 2 = 1
    · rw [dite_eq_left h]
      by_cases hlast : d.1 = 2 * j + 3 + 2 * m
      · rw [Finset.sum_eq_single (Fin.last m)]
        · simp only [Fin.val_last, hlast, true_and, ↓reduceIte]
          have hne : ¬ (2 * j + 3 + 2 * m = 2 * j + 1 + 2 * m) := by omega
          simp only [hne, ↓reduceIte, zero_add]
          congr 2; apply Fin.ext; dsimp only; omega
        · intro r _ hr
          have hrm : r.1 ≠ m := fun h' ↦ hr (Fin.ext (by simp [h']))
          have hne1 : ¬ (d.1 = 2 * j + 1 + 2 * r.1) := by omega
          simp [hne1, hrm]
        · intro ha; exact absurd (Finset.mem_univ _) ha
      · let r0 : Fin (m + 1) := ⟨(d.1 - 2 * j - 1) / 2, by omega⟩
        rw [Finset.sum_eq_single r0]
        · have heq : d.1 = 2 * j + 1 + 2 * r0.1 := by dsimp [r0]; omega
          simp only [hlast, false_and, ↓reduceIte, add_zero]
          simp only [heq, ↓reduceIte]
          exact congrArg (fun x ↦ -(finRevFunEquiv R (m + 2 + j) lam x)) (Fin.ext (by dsimp [r0]; omega))
        · intro r _ hr
          have hne1 : ¬ (d.1 = 2 * j + 1 + 2 * r.1) := by
            intro heq; apply hr; apply Fin.ext; dsimp [r0]; omega
          simp [hne1, hlast]
        · intro ha; exact absurd (Finset.mem_univ _) ha
    · rw [dite_eq_right h]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have h1 : ¬ (d.1 = 2 * j + 1 + 2 * r.1) := by omega
      have h2 : ¬ (d.1 = 2 * j + 3 + 2 * m ∧ r.1 = m) := by omega
      simp [h1, h2]
  · by_cases h : 1 ≤ d.1 ∧ d.1 < 2 * (m + 2) ∧ d.1 % 2 = 1
    · rw [dite_eq_left h]
      by_cases hlast : d.1 = 3 + 2 * m
      · rw [Finset.sum_eq_single (Fin.last m)]
        · simp only [Fin.val_last, hlast, true_and, ↓reduceIte]
          have hne : ¬ (3 + 2 * m = 1 + 2 * m) := by omega
          simp only [hne, ↓reduceIte, zero_add]
          congr 1; apply Fin.ext; dsimp only; omega
        · intro r _ hr
          have hrm : r.1 ≠ m := fun h' ↦ hr (Fin.ext (by simp [h']))
          have hne1 : ¬ (d.1 = 1 + 2 * r.1) := by omega
          simp [hne1, hrm]
        · intro ha; exact absurd (Finset.mem_univ _) ha
      · let r0 : Fin (m + 1) := ⟨(d.1 - 1) / 2, by omega⟩
        rw [Finset.sum_eq_single r0]
        · have heq : d.1 = 1 + 2 * r0.1 := by dsimp [r0]; omega
          simp only [hlast, false_and, ↓reduceIte, add_zero]
          simp only [heq, ↓reduceIte]
          exact congrArg (finRevFunEquiv R (m + 2 + j) lam) (Fin.ext (by dsimp [r0]; omega))
        · intro r _ hr
          have hne1 : ¬ (d.1 = 1 + 2 * r.1) := by
            intro heq; apply hr; apply Fin.ext; dsimp [r0]; omega
          simp [hne1, hlast]
        · intro ha; exact absurd (Finset.mem_univ _) ha
    · rw [dite_eq_right h]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have h1 : ¬ (d.1 = 1 + 2 * r.1) := by omega
      have h2 : ¬ (d.1 = 3 + 2 * m ∧ r.1 = m) := by omega
      simp [h1, h2]

/-- **Part Lam-AB**: Layer-F twist of `((0, 0), abLam)` equals `-tM2 + tN2` for ALL `i, j`. -/
lemma twist_F_abLam (i j : ℕ) (lam : Fin (i + j) → R) (d : Fin (2 * (i + j) + 1)) :
    (fSDR R i j).p 2 ((splitRest R i j).δ 1 ((0, 0), abLam R i j lam)) ⟨rfl⟩ d =
      let P := finRevFunEquiv R (i + j) lam
      (if h : 2 * j + 1 ≤ d.1 ∧ d.1 < 2 * (i + j) ∧ d.1 % 2 = 1 then
        -(P ⟨j + (d.1 - 2 * j - 1) / 2, by omega⟩) else 0) +
      (if h : 1 ≤ d.1 ∧ d.1 < 2 * i ∧ d.1 % 2 = 1 then
        P ⟨(d.1 - 1) / 2, by omega⟩ else 0) := by
  match i with
  | 0 =>
    rw [twist_F_abLam_zero]
    dsimp only
    have h1 : ¬ (2 * j + 1 ≤ d.1 ∧ d.1 < 2 * (0 + j) ∧ d.1 % 2 = 1) := by omega
    have h2 : ¬ (1 ≤ d.1 ∧ d.1 < 2 * 0 ∧ d.1 % 2 = 1) := by omega
    simp only [h1, h2, ↓reduceDIte, add_zero]
  | 1 =>
    rw [twist_F_abLam_one]
    dsimp only
    congr 1
    · by_cases h : d.1 = 2 * j + 1
      · have h' : 2 * j + 1 ≤ d.1 ∧ d.1 < 2 * (1 + j) ∧ d.1 % 2 = 1 := by omega
        rw [dite_eq_left h']; simp only [h, ↓reduceIte]
        exact congrArg (fun x ↦ -(finRevFunEquiv R (1 + j) lam x)) (Fin.ext (by dsimp only; omega))
      · have h' : ¬ (2 * j + 1 ≤ d.1 ∧ d.1 < 2 * (1 + j) ∧ d.1 % 2 = 1) := by omega
        rw [dite_eq_right h']; simp only [h, ↓reduceIte]
    · by_cases h : d.1 = 1
      · have h' : 1 ≤ d.1 ∧ d.1 < 2 * 1 ∧ d.1 % 2 = 1 := by omega
        rw [dite_eq_left h']; simp only [h, ↓reduceIte]
      · have h' : ¬ (1 ≤ d.1 ∧ d.1 < 2 * 1 ∧ d.1 % 2 = 1) := by omega
        rw [dite_eq_right h']; simp only [h, ↓reduceIte]
  | m + 2 => exact twist_F_abLam_succ2 R m j lam d

/-! ## Section 2: Part Lam-N — `((nLam, 0), 0) ↦ +tM1` -/

/-- `δNLam` has zero `NAbv` (`av, avR`) component. -/
private lemma δNLam_abv_zero (i j : ℕ) (lam : Fin (i + j) → R) :
    (layerNSplitEquiv R i j (1 + 1) (δNLam R i j lam)).2 = 0 := by
  let f := restToP1Var R i j 1 ((0, 0), abLam R i j lam)
  have hV : p1VVal f = 0 := p1VVal_restAB_zero R (abLam R i j lam)
  have hne : ∀ (l : P1Label) (hl0 : l.isPin = false), labelLayer l ≠ 3 →
      ∀ x, p1AVal f (pA R (withPin := false) l hl0) x = 0 :=
    fun l hl0 h ↦ p1AVal_restAB_ne3_zero R (abLam R i j lam) l hl0 h
  have hm : ∀ {a b : pathAlgebra R (P1V false)},
      (∀ x, p1AVal f a x = 0) → (∀ x, p1AVal f b x = 0) → ∀ x, p1AVal f (a * b) x = 0 :=
    fun ha hb ↦ p1AVal_mul_zero_of_both R f ha hb
  have hzero : ∀ (l : P1Label) (hl0 : l.isPin = false) (hl1 : labelLayer l = 1)
      (hbd : ∀ x, p1AVal f (p1LabelBoundary R (withPin := false) l) x = 0),
      δNLam R i j lam ⟨⟨l, hl0⟩, hl1⟩ = 0 := fun l hl0 hl1 hbd ↦ by
    have hp := p1AVal_d_eq_zero_of_v_and_bdry R f ⟨l, hl0⟩ (fun x ↦ by rw [hV]; simp) hbd
    apply hom2_eq_zero_of_toLM_eq_zero
    apply LinearMap.ext; intro v
    have hc : (δNLam R i j lam ⟨⟨l, hl0⟩, hl1⟩).toLM v =
        p1AVal (p1VarD f) (pA R (withPin := false) l hl0) (singleV R (graphRaw R i) l.tgt v) l.src :=
      p1VarToCoord_aVal_toLM R (p1VarD f) l hl0 v
    rw [hc, hp]; rfl
  refine Prod.ext (funext fun k ↦ hzero (.abv 2 k) rfl rfl (fun x ↦ p1AVal_zero_path R f x))
    (funext fun k ↦ hzero (.abvR 2 k) rfl rfl (fun x ↦ by
      fin_cases k
      · exact hm (hne _ rfl (by decide)) (hne _ rfl (by decide)) x
      · exact p1AVal_sub_zero R f (hm (hne _ rfl (by decide)) (hne _ rfl (by decide)))
          (hm (hne _ rfl (by decide)) (hne _ rfl (by decide))) x
      · exact p1AVal_sub_zero R f (hm (hne _ rfl (by decide)) (hne _ rfl (by decide)))
          (hm (hne _ rfl (by decide)) (hne _ rfl (by decide))) x
      · exact hm (hne _ rfl (by decide)) (hne _ rfl (by decide)) x))

/-- Generic SDR helper: second component of `h (q + 1)` on `x` with zero quotient component. -/
private lemma splitTwistMerge_twoTerm_h_snd {C : GradedComplex R}
    {AX BX : ℤ → Type} [∀ s, AddCommGroup (AX s)] [∀ s, Module R (AX s)]
    [∀ s, AddCommGroup (BX s)] [∀ s, Module R (BX s)]
    (sp : SDR.SplitTwist C AX BX) (q : ℤ) {M N : Type} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]
    (SA : SDR ⟨AX, sp.dA, sp.hdA⟩ (SDR.singleComplex (R := R) (q + 1) M))
    (SB : SDR ⟨BX, sp.dB, sp.hdB⟩ (SDR.singleComplex (R := R) q N))
    (inv : M →ₗ[R] N)
    (hL : (twistSingleMap q (SDR.mergedTwist SA SB sp.δ)).comp inv = LinearMap.id)
    (hR : inv.comp (twistSingleMap q (SDR.mergedTwist SA SB sp.δ)) = LinearMap.id)
    (x : C.X (q + 1)) (hx : (sp.iso.e (q + 1) x).2 = 0) :
    let eTw : N ≃ₗ[R] M := LinearEquiv.ofLinearMap (twistSingleMap q (SDR.mergedTwist SA SB sp.δ)) inv hL hR
    let sMerge := SDR.merge SA SB sp.δ sp.hδ
    let sTwo := ((SDR.ofIso sp.iso).trans sMerge).trans
      (SDR.ofIso (twistSingleToTwoTermIso q (SDR.mergedTwist SA SB sp.δ) (SDR.mergedTwist_anti SA SB sp.δ sp.hδ)))
    let S := sTwo.trans (twoTermEquivZeroSDR q eTw)
    (sp.iso.e ((q + 1) - 1) (S.h (q + 1) x)).2 =
      SB.i ((q + 1) - 1) (fun _ ↦ inv (SA.p (q + 1) (sp.iso.e (q + 1) x).1 ⟨rfl⟩)) := by
  intro eTw sMerge sTwo S
  have htr : S.h (q + 1) x =
      sTwo.h (q + 1) x + sTwo.i ((q + 1) - 1) ((twoTermEquivZeroSDR q eTw).h (q + 1) (sTwo.p (q + 1) x)) :=
    sdr_trans_h R sTwo (twoTermEquivZeroSDR q eTw) (q + 1) x
  have h1 : (sp.iso.e ((q + 1) - 1) (sTwo.h (q + 1) x)).2 = 0 := by
    have hs1 : sTwo.h (q + 1) x = ((SDR.ofIso sp.iso).trans sMerge).h (q + 1) x :=
      sdr_trans_ofIso_h R ((SDR.ofIso sp.iso).trans sMerge) _ (q + 1) x
    have hs2 : ((SDR.ofIso sp.iso).trans sMerge).h (q + 1) x =
        (sp.iso.e ((q + 1) - 1)).symm (sMerge.h (q + 1) (sp.iso.e (q + 1) x)) :=
      sdr_ofIso_trans_h R sp.iso sMerge (q + 1) x
    rw [hs1, hs2, (sp.iso.e ((q + 1) - 1)).apply_symm_apply]
    change SB.normalize.1.h (q + 1) (sp.iso.e (q + 1) x).2 = 0
    rw [hx, map_zero]
  have hp : sTwo.p (q + 1) x =
      (fun h ↦ by exfalso; have := h.down; omega,
       fun _ ↦ SA.p (q + 1) (sp.iso.e (q + 1) x).1 ⟨rfl⟩) := by
    refine Prod.ext (funext fun h ↦ by exfalso; have := h.down; omega) (funext fun _ ↦ ?_)
    have hmp : (sMerge.p (q + 1) (sp.iso.e (q + 1) x)).1 = SA.p (q + 1) (sp.iso.e (q + 1) x).1 := by
      change SA.normalize.1.p (q + 1) (sp.iso.e (q + 1) x).1 -
        (SDR.singleComplex (R := R) (q + 1) M).cast (by omega)
          (SA.normalize.1.p ((q + 1) - 1 + 1) (sp.δ ((q + 1) - 1) (SB.normalize.1.h (q + 1) (sp.iso.e (q + 1) x).2))) = _
      rw [hx, map_zero, map_zero, map_zero, map_zero, sub_zero, SA.normalize.2.2.1]
    exact congrFun hmp ⟨rfl⟩
  have hh2 : (twoTermEquivZeroSDR q eTw).h (q + 1) (sTwo.p (q + 1) x) =
      (fun _ ↦ inv (SA.p (q + 1) (sp.iso.e (q + 1) x).1 ⟨rfl⟩),
       fun h ↦ by exfalso; have := h.down; omega) := by
    have htr2 : (twoTermEquivZeroSDR q eTw).h (q + 1) (sTwo.p (q + 1) x) =
        (SDR.splitSurjSDR q eTw.toLinearMap eTw.symm.toLinearMap 0 0
          (fun y ↦ eTw.apply_symm_apply y) (fun _ ↦ rfl) (fun _ ↦ map_zero eTw)
          (fun y ↦ by simp [eTw.symm_apply_apply])).h (q + 1) (sTwo.p (q + 1) x) :=
      sdr_trans_ofIso_h R _ _ (q + 1) (sTwo.p (q + 1) x)
    rw [htr2, hp]
    refine Prod.ext (funext fun _ ↦ rfl) (funext fun h ↦ by exfalso; have := h.down; omega)
  rw [htr, map_add]
  change (sp.iso.e ((q + 1) - 1) (sTwo.h (q + 1) x)).2 +
    (sp.iso.e ((q + 1) - 1) (sTwo.i ((q + 1) - 1) ((twoTermEquivZeroSDR q eTw).h (q + 1) (sTwo.p (q + 1) x)))).2 = _
  rw [h1, zero_add, hh2]
  have hi : sTwo.i ((q + 1) - 1)
      (fun _ ↦ inv (SA.p (q + 1) (sp.iso.e (q + 1) x).1 ⟨rfl⟩),
       fun h ↦ by exfalso; have := h.down; omega) =
      (sp.iso.e ((q + 1) - 1)).symm
        (sMerge.i ((q + 1) - 1)
          (fun h ↦ by exfalso; have := h.down; omega,
           fun _ ↦ inv (SA.p (q + 1) (sp.iso.e (q + 1) x).1 ⟨rfl⟩))) := rfl
  rw [hi, (sp.iso.e ((q + 1) - 1)).apply_symm_apply]
  change SB.normalize.1.i ((q + 1) - 1) (fun _ ↦ inv (SA.p (q + 1) (sp.iso.e (q + 1) x).1 ⟨rfl⟩)) = _
  rw [SB.normalize.2.1]

/-- For any `x : LayerNX R i j 2` with zero `NAbv` part, the `NAbv` component of `(nSDR R i j).h 2 x`
is `(nAbvSDR R i j).i 1 (fun _ ↦ nConnectInv R i ((nRel3SDR R i j).p 2 a ⟨rfl⟩))`. -/
private lemma nSDR_h2_abv_of_abv_zero (i j : ℕ) (x : LayerNX R i j (1 + 1))
    (hx : (layerNSplitEquiv R i j (1 + 1) x).2 = 0) :
    (layerNSplitEquiv R i j ((1 + 1) - 1) ((nSDR R i j).h (1 + 1) x)).2 =
      (nAbvSDR R i j).i ((1 + 1) - 1) (fun _ ↦
        nConnectInv R i ((nRel3SDR R i j).p (1 + 1) (layerNSplitEquiv R i j (1 + 1) x).1 ⟨rfl⟩)) :=
  splitTwistMerge_twoTerm_h_snd R (splitNSub R i j) 1 (nRel3SDR R i j) (nAbvSDR R i j)
    (nConnectInv R i) (LinearMap.ext fun y ↦ (nConnectEquiv R i j).apply_symm_apply y)
    (LinearMap.ext fun y ↦ (nConnectEquiv R i j).symm_apply_apply y) x hx

/-- Exact `nRel3SDR.p 2` projection of `δNLam` for all `i, j`:
returns `fun d ↦ if h : d.1 < i then ± P (j + d.1) else 0`, so `-(nConnectInv R i u)` is
`fun d ↦ if h : d.1 < i then P (j + d.1) else 0`. -/
private lemma nLam_connect_coeff : ∀ (i j : ℕ) (lam : Fin (i + j) → R) (d : Fin (i + 1)),
    -(nConnectInv R i ((nRel3SDR R i j).p (1 + 1) (layerNSplitEquiv R i j (1 + 1) (δNLam R i j lam)).1 ⟨rfl⟩)) d =
      if h : d.1 < i then finRevFunEquiv R (i + j) lam ⟨j + d.1, by omega⟩ else 0
  | 0, j, lam, d => by
    let f := restToP1Var R 0 j 1 ((0, 0), abLam R 0 j lam)
    have hV : p1VVal f = 0 := p1VVal_restAB_zero R (abLam R 0 j lam)
    have hne : ∀ (l : P1Label) (hl0 : l.isPin = false), labelLayer l ≠ 3 →
        ∀ x, p1AVal f (pA R (withPin := false) l hl0) x = 0 :=
      fun l hl0 h ↦ p1AVal_restAB_ne3_zero R (abLam R 0 j lam) l hl0 h
    have hm : ∀ {a b : pathAlgebra R (P1V false)},
        (∀ x, p1AVal f a x = 0) → (∀ x, p1AVal f b x = 0) → ∀ x, p1AVal f (a * b) x = 0 :=
      fun ha hb ↦ p1AVal_mul_zero_of_both R f ha hb
    fin_cases d
    change -(-(nRel3SDR R 0 j).p 2 (layerNSplitEquiv R 0 j 2 (δNLam R 0 j lam)).1 ⟨rfl⟩ 0) = 0
    rw [neg_neg]
    change (((layerNSplitEquiv R 0 j 2 (δNLam R 0 j lam)).1.1 0).f00 ⟨by norm_num⟩ (Pi.single 0 1)) 0 = 0
    have hc : (((layerNSplitEquiv R 0 j 2 (δNLam R 0 j lam)).1.1 0).toLM (Pi.single 0 1, 0)).1 0 =
        (p1AVal (p1VarD f) (ar3 R 0) (pSrcVec1 R 0 0) 4).1 0 :=
      congrArg (fun p ↦ p.1 0) (p1VarToCoord_aVal_toLM R (p1VarD f) (.rel3 0) rfl (Pi.single 0 1, 0))
    have h0 : p1AVal (p1VarD f) (ar3 R 0) = 0 :=
      p1AVal_d_eq_zero_of_v_and_bdry R f ⟨.rel3 0, rfl⟩ (fun x ↦ by rw [hV]; simp) (fun x ↦
        p1AVal_sub_zero R f (hm (hm (hne _ rfl (by decide)) (hne _ rfl (by decide))) (hne _ rfl (by decide)))
          (p1AVal_abLam_mn_zero R j lam 0) x)
    rw [h0] at hc; exact hc
  | 1, j, lam, d => by
    let f := restToP1Var R 1 j 1 ((0, 0), abLam R 1 j lam)
    have hV : p1VVal f = 0 := p1VVal_restAB_zero R (abLam R 1 j lam)
    have hne : ∀ (l : P1Label) (hl0 : l.isPin = false), labelLayer l ≠ 3 →
        ∀ x, p1AVal f (pA R (withPin := false) l hl0) x = 0 :=
      fun l hl0 h ↦ p1AVal_restAB_ne3_zero R (abLam R 1 j lam) l hl0 h
    have hm : ∀ {a b : pathAlgebra R (P1V false)},
        (∀ x, p1AVal f a x = 0) → (∀ x, p1AVal f b x = 0) → ∀ x, p1AVal f (a * b) x = 0 :=
      fun ha hb ↦ p1AVal_mul_zero_of_both R f ha hb
    have hgs : DifferentialGraded.gradedSign R 1 = (-1 : R) := by simp [DifferentialGraded.gradedSign]
    change -(-(nRel3SDR R 1 j).p 2 (layerNSplitEquiv R 1 j 2 (δNLam R 1 j lam)).1 ⟨rfl⟩ d) = _
    rw [neg_neg]
    change (((layerNSplitEquiv R 1 j 2 (δNLam R 1 j lam)).1.1 d).f00 ⟨by norm_num⟩ (Pi.single 0 1)) 0 = _
    have hc : (((layerNSplitEquiv R 1 j 2 (δNLam R 1 j lam)).1.1 d).toLM (Pi.single 0 1, 0)).1 0 =
        (p1AVal (p1VarD f) (ar3 R d) (pSrcVec1 R 1 0) 4).1 0 :=
      congrArg (fun p ↦ p.1 0) (p1VarToCoord_aVal_toLM R (p1VarD f) (.rel3 d) rfl (Pi.single 0 1, 0))
    change (((layerNSplitEquiv R 1 j 2 (δNLam R 1 j lam)).1.1 d).toLM (Pi.single 0 1, 0)).1 0 = _
    rw [hc, p1AVal_d f (ar3 R d) (pSrcVec1_mem_deg0 R (Or.inr rfl) 0), hV]
    simp only [LinearMap.zero_apply, map_zero, sub_self, zero_add, hgs, Int.negOnePow_zero, one_smul,
      neg_one_smul, Pi.neg_apply, Prod.fst_neg]
    change -(p1AVal f (liftDerivation R (p1DiagDeg (withPin := false)) (p1DiagBoundary R)
      (ofArrow (k := R) (Q := P1V false) (mkA (withPin := false) (.rel3 d) rfl))) (pSrcVec1 R 1 0) 4).1 0 = _
    rw [liftDerivation_ofArrow R _ _ (p1DiagBoundary_right R)]
    fin_cases d
    · change -(p1AVal f (ah1 R * xR R * av R 0 - aM R) (pSrcVec1 R 1 0) 4).1 0 = _
      rw [p1AVal_sub_path, hm (hm (hne _ rfl (by decide)) (hne _ rfl (by decide))) (hne _ rfl (by decide)),
        zero_sub, Pi.neg_apply, Prod.fst_neg, Pi.neg_apply, neg_neg,
        p1AVal_abLam_mn_one R j lam 0]
      simp only [Fin.val_zero, ↓reduceIte]; rfl
    · change -(p1AVal f (ah1 R * xR R * av R 1) (pSrcVec1 R 1 0) 4).1 0 = _
      rw [hm (hm (hne _ rfl (by decide)) (hne _ rfl (by decide))) (hne _ rfl (by decide))]
      simp
  | m + 2, j, lam, d => by
    let f := restToP1Var R (m + 2) j 1 ((0, 0), abLam R (m + 2) j lam)
    let P := finRevFunEquiv R (m + 2 + j) lam
    have hV : p1VVal f = 0 := p1VVal_restAB_zero R (abLam R (m + 2) j lam)
    have hne : ∀ (l : P1Label) (hl0 : l.isPin = false), labelLayer l ≠ 3 →
        ∀ x, p1AVal f (pA R (withPin := false) l hl0) x = 0 :=
      fun l hl0 h ↦ p1AVal_restAB_ne3_zero R (abLam R (m + 2) j lam) l hl0 h
    have hm : ∀ {a b : pathAlgebra R (P1V false)},
        (∀ x, p1AVal f a x = 0) → (∀ x, p1AVal f b x = 0) → ∀ x, p1AVal f (a * b) x = 0 :=
      fun ha hb ↦ p1AVal_mul_zero_of_both R f ha hb
    have hgs : DifferentialGraded.gradedSign R 1 = (-1 : R) := by simp [DifferentialGraded.gradedSign]
    change -((nRel3SDR R (m + 2) j).p 2 (layerNSplitEquiv R (m + 2) j 2 (δNLam R (m + 2) j lam)).1 ⟨rfl⟩ d) = _
    have hneg1 : ((1 : ℤ).negOnePow : ℤˣ) = -1 := by decide
    have hr3S : ∀ (k : Fin 3) (u : Fin (m + 1)),
        (((layerNSplitEquiv R (m + 2) j 2 (δNLam R (m + 2) j lam)).1.2 k).f10 ⟨by norm_num⟩ (Pi.single u 1)) 0 =
          if k.1 = 0 then P ⟨j + u.1, by omega⟩
          else if k.1 = 1 then (if u.1 = m then -(P ⟨j + (m + 1), by omega⟩) else 0)
          else 0 := by
      intro k u
      have hc : (((layerNSplitEquiv R (m + 2) j 2 (δNLam R (m + 2) j lam)).1.2 k).toLM (0, Pi.single u 1)).1 0 =
          (p1AVal (p1VarD f) (pA R (.rel3S k) rfl) (pSrcVec0 R (m + 2) u) 4).1 0 :=
        congrArg (fun p ↦ p.1 0) (p1VarToCoord_aVal_toLM R (p1VarD f) (.rel3S k) rfl (0, Pi.single u 1))
      change (((layerNSplitEquiv R (m + 2) j 2 (δNLam R (m + 2) j lam)).1.2 k).toLM (0, Pi.single u 1)).1 0 = _
      rw [hc, p1AVal_d f (pA R (.rel3S k) rfl) (pSrcVec0_mem_deg1 R m u), hV]
      simp only [LinearMap.zero_apply, map_zero, sub_self, zero_add, hgs, hneg1, Units.neg_smul,
        one_smul, neg_one_smul, neg_neg]
      change (p1AVal f (liftDerivation R (p1DiagDeg (withPin := false)) (p1DiagBoundary R)
        (ofArrow (k := R) (Q := P1V false) (mkA (withPin := false) (.rel3S k) rfl))) (pSrcVec0 R (m + 2) u) 4).1 0 = _
      rw [liftDerivation_ofArrow R _ _ (p1DiagBoundary_right R)]
      fin_cases k
      · change (p1AVal f (yP R * ar3 R 0 - (ah0 R * av R 0 + xP R * ah1 R * avR R 0 - aMR R false))
          (pSrcVec0 R (m + 2) u) 4).1 0 = _
        rw [p1AVal_sub_path, hm (hne _ rfl (by decide)) (hne _ rfl (by decide)), zero_sub,
          p1AVal_sub_path, p1AVal_add_zero R f (hm (hne _ rfl (by decide)) (hne _ rfl (by decide)))
            (hm (hm (hne _ rfl (by decide)) (hne _ rfl (by decide))) (hne _ rfl (by decide))),
          zero_sub, Pi.neg_apply, Prod.fst_neg, Pi.neg_apply, Pi.neg_apply, Prod.fst_neg,
          Pi.neg_apply, neg_neg, p1AVal_abLam_mnR_succ2 R m j lam 0 false u]
        simp only [Bool.not_false, ↓reduceIte, Fin.val_zero]; rfl
      · change (p1AVal f (xP R * ar3 R 0 - yP R * ar3 R 1 - (-(ah0 R * av R 1) +
          xP R * ah1 R * avR R 1 - aMR R true)) (pSrcVec0 R (m + 2) u) 4).1 0 = _
        rw [p1AVal_sub_path, p1AVal_sub_zero R f (hm (hne _ rfl (by decide)) (hne _ rfl (by decide)))
            (hm (hne _ rfl (by decide)) (hne _ rfl (by decide))), zero_sub,
          p1AVal_sub_path, p1AVal_add_zero R f (p1AVal_neg_zero R f (hm (hne _ rfl (by decide)) (hne _ rfl (by decide))))
            (hm (hm (hne _ rfl (by decide)) (hne _ rfl (by decide))) (hne _ rfl (by decide))),
          zero_sub, Pi.neg_apply, Prod.fst_neg, Pi.neg_apply, Pi.neg_apply, Prod.fst_neg,
          Pi.neg_apply, neg_neg, p1AVal_abLam_mnR_succ2 R m j lam 0 true u]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Fin.val_zero]; rfl
      · change (p1AVal f (xP R * ar3 R 1 - (-(ah0 R * av R 2) + xP R * ah1 R * avR R 2 +
          yP R * ah1 R * avR R 3)) (pSrcVec0 R (m + 2) u) 4).1 0 = 0
        rw [p1AVal_sub_zero R f (hm (hne _ rfl (by decide)) (hne _ rfl (by decide)))
          (p1AVal_add_zero R f
            (p1AVal_add_zero R f (p1AVal_neg_zero R f (hm (hne _ rfl (by decide)) (hne _ rfl (by decide))))
              (hm (hm (hne _ rfl (by decide)) (hne _ rfl (by decide))) (hne _ rfl (by decide))))
            (hm (hm (hne _ rfl (by decide)) (hne _ rfl (by decide))) (hne _ rfl (by decide))))]; rfl
    change -(diagInjProj R R 2 m (negateIdx0 R 2 (Fin (m + 1) → R)
      (fun k u ↦ finLinEquiv R (m + 1) (Fin 1 → R)
        (((layerNSplitEquiv R (m + 2) j 2 (δNLam R (m + 2) j lam)).1.2 k).f10 ⟨by norm_num⟩) u 0))
      (d.cast (by omega))) = _
    dsimp only [diagInjProj, negateIdx0, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.coe_mk]
    rw [Fin.sum_univ_three]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_cast,
      Nat.zero_le, Nat.sub_zero, true_and, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero,
      Pi.neg_apply, finLinEquiv_apply]
    simp only [hr3S]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero,
      show ¬ (2 = 1) by decide]
    by_cases hd1 : d.1 < m + 1
    · have hle0 : d.1 ≤ m := by omega
      simp only [hle0, ↓reduceDIte, show d.1 < m + 2 by omega]
      split_ifs <;> first | omega | ring
    · by_cases hd2 : d.1 = m + 1
      · have hd_lt : d.1 < m + 3 := d.2
        have hnot0 : ¬ (d.1 ≤ m) := by omega
        have h1 : 1 ≤ d.1 ∧ d.1 - 1 ≤ m := by omega
        have heq1 : d.1 - 1 = m := by omega
        simp only [hnot0, h1, ↓reduceDIte, heq1, ↓reduceIte, show d.1 < m + 2 by omega, le_refl, and_self]
        split_ifs <;> simp only [zero_add, add_zero, neg_neg]
        · congr 1; apply Fin.ext; dsimp only; omega
        · congr 1; apply Fin.ext; dsimp only; omega
      · have hnot0 : ¬ (d.1 ≤ m) := by omega
        have hnot1 : ¬ (1 ≤ d.1 ∧ d.1 - 1 ≤ m) := by omega
        have hnotlt : ¬ (d.1 < m + 2) := by omega
        simp only [hnot0, hnot1, hnotlt, ↓reduceDIte]
        split_ifs <;> ring

/-- Exact `NAbv` component of `nLam`: `(nAbvSDR R i j).i 1 c` where `c d = P (j + d)` for `d < i`. -/
private lemma nLam_abv_eq (i j : ℕ) (lam : Fin (i + j) → R) :
    (layerNSplitEquiv R i j 1 (nLam R i j lam)).2 =
      (nAbvSDR R i j).i 1 (fun _ d ↦
        if h : d.1 < i then finRevFunEquiv R (i + j) lam ⟨j + d.1, by omega⟩ else 0) := by
  let x : LayerNX R i j (1 + 1) := δNLam R i j lam
  let hN : LayerNX R i j ((1 + 1) - 1) := (nSDR R i j).h (1 + 1) x
  change (layerNSplitEquiv R i j ((1 + 1) - 1) (-hN)).2 = _
  rw [map_neg, Prod.snd_neg]
  have hh : (layerNSplitEquiv R i j ((1 + 1) - 1) hN).2 =
      (nAbvSDR R i j).i ((1 + 1) - 1) (fun _ ↦
        nConnectInv R i ((nRel3SDR R i j).p (1 + 1) (layerNSplitEquiv R i j (1 + 1) x).1 ⟨rfl⟩)) :=
    nSDR_h2_abv_of_abv_zero R i j x (δNLam_abv_zero R i j lam)
  refine (congrArg Neg.neg hh).trans ?_
  refine (map_neg ((nAbvSDR R i j).i ((1 + 1) - 1)) _).symm.trans ?_
  exact congrArg ((nAbvSDR R i j).i 1) (funext fun _ ↦ funext fun d ↦ nLam_connect_coeff R i j lam d)

/-- Evaluate `nAbvSDR.i 1 c` on `av k` for `i = 1` (both `P'_1` and `𝒪(2)` summands). -/
private lemma nAbvSDR_i_one_eval (j : ℕ) (c : Fin 2 → R) (k : Fin 3) (u : Fin 6) :
    (((((nAbvSDR R 1 j).i 1 (fun _ ↦ c)).1 k).f00 ⟨by norm_num⟩) (Pi.single u 1)) 0 =
      if _h : u.1 < 2 then
        if h2 : u.1 ≤ k.1 ∧ k.1 < u.1 + 2 then c ⟨k.1 - u.1, by omega⟩ else 0
      else 0 := by
  change (finLinEquiv R 6 (Fin 1 → R) ((((nAbvSDR R 1 j).i 1 (fun _ ↦ c)).1 k).f00 ⟨by norm_num⟩)) u 0 = _
  change (finLinEquiv R 6 (Fin 1 → R) ((finLinEquiv R 6 (Fin 1 → R)).symm _)) u 0 = _
  rw [(finLinEquiv R 6 (Fin 1 → R)).apply_symm_apply]
  by_cases hu : u.1 < 2
  · have hu' : u.1 < r1Dim0_3 1 := hu
    simp only [hu, hu', ↓reduceDIte]
    change diagSurjIncl R R 1 3 (fun a ↦ c (a.cast (by omega))) ⟨u.1, hu⟩ k = _
    dsimp only [diagSurjIncl, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases h2 : u.1 ≤ k.1 ∧ k.1 < u.1 + 2
    · rw [dite_eq_left h2, dite_eq_left h2]; rfl
    · rw [dite_eq_right h2, dite_eq_right h2]
  · have hu' : ¬ (u.1 < r1Dim0_3 1) := hu
    simp only [hu, hu', ↓reduceDIte]
    have hdim : r1Dim0_3 1 = 2 := rfl
    change ((nAbvOSDR R).i 1 0).1 ⟨by norm_num⟩ k ⟨u.1 - r1Dim0_3 1, by rw [hdim]; omega⟩ = 0
    rw [map_zero]; rfl

/-- Evaluate `nAbvSDR.i 1 c` on `av k` for `i = 2` (both `P'_2` and `𝒪(2)` summands). -/
private lemma nAbvSDR_i_two_eval (j : ℕ) (c : Fin 3 → R) (k : Fin 3) (u : Fin 5) :
    (((((nAbvSDR R 2 j).i 1 (fun _ ↦ c)).1 k).f00 ⟨by norm_num⟩) (Pi.single u 1)) 0 =
      if u.1 = 0 then c k else 0 := by
  have hdim : r1Dim0_3 2 = 1 := rfl
  change (finLinEquiv R 5 (Fin 1 → R) ((((nAbvSDR R 2 j).i 1 (fun _ ↦ c)).1 k).f00 ⟨by norm_num⟩)) u 0 = _
  change (finLinEquiv R 5 (Fin 1 → R) ((finLinEquiv R 5 (Fin 1 → R)).symm _)) u 0 = _
  rw [(finLinEquiv R 5 (Fin 1 → R)).apply_symm_apply]
  by_cases hu : u.1 = 0
  · have hu' : u.1 < r1Dim0_3 2 := by rw [hdim]; omega
    simp only [hu', ↓reduceDIte]
    simp only [hu, ↓reduceIte]
    change diagSurjIncl R R 0 3 (fun a ↦ c (a.cast (by omega))) ⟨0, by decide⟩ k = c k
    dsimp only [diagSurjIncl, LinearMap.coe_mk, AddHom.coe_mk]
    have h2 : 0 ≤ k.1 ∧ k.1 < 0 + (3 - 0) := by omega
    rw [dite_eq_left h2]; exact congrArg c (Fin.ext (by simp only [Fin.val_cast]; omega))
  · have hu' : ¬ (u.1 < r1Dim0_3 2) := by rw [hdim]; omega
    simp only [hu', ↓reduceDIte]
    simp only [hu, ↓reduceIte]
    change ((nAbvOSDR R).i 1 0).1 ⟨by norm_num⟩ k ⟨u.1 - r1Dim0_3 2, by rw [hdim]; omega⟩ = 0
    rw [map_zero]; rfl

private lemma nAbvSDR_i_two_avR_zero (j : ℕ) (c : Fin 3 → R) (k : Fin 4) :
    ((nAbvSDR R 2 j).i 1 (fun _ ↦ c)).2 k = 0 := by
  apply Hom2.ext
  · funext hd; exfalso; have := hd.down; dsimp [P1Label.deg] at this; omega
  · funext _; apply LinearMap.ext; intro _; funext t; exact t.elim0
  · funext _; apply LinearMap.ext; intro _; funext t; exact t.elim0
  · funext _; apply LinearMap.ext; intro _; rfl

private lemma nAbvSDR_i_succ3_av_zero (m' j : ℕ) (c : Fin (m' + 4) → R) (k : Fin 3) :
    ((nAbvSDR R (m' + 3) j).i 1 (fun _ ↦ c)).1 k = 0 := by
  apply Hom2.ext
  · funext hd; apply (finLinEquiv R 4 (Fin 1 → R)).injective
    change (finLinEquiv R 4 (Fin 1 → R) ((finLinEquiv R 4 (Fin 1 → R)).symm _)) =
      (finLinEquiv R 4 (Fin 1 → R)) 0
    rw [(finLinEquiv R 4 (Fin 1 → R)).apply_symm_apply, map_zero]
    funext u t
    change ((nAbvOSDR R).i 1 0).1 ⟨by norm_num⟩ k u = 0
    rw [map_zero]; rfl
  · funext _; apply LinearMap.ext; intro _; funext t; exact t.elim0
  · funext _; apply LinearMap.ext; intro _; funext t; exact t.elim0
  · funext hd; exfalso; have := hd.down; dsimp [P1Label.deg] at this; omega

private lemma nAbvSDR_i_succ3_avR_eval (m' j : ℕ) (c : Fin (m' + 4) → R) (k : Fin 4) (u : Fin (m' + 1)) :
    (((((nAbvSDR R (m' + 3) j).i 1 (fun _ ↦ c)).2 k).f10 ⟨by norm_num⟩) (Pi.single u 1)) 0 =
      -(if k.1 = 0 then -(diagInjIncl R R 3 m' (fun a ↦ c (a.cast (by omega))) k u)
        else diagInjIncl R R 3 m' (fun a ↦ c (a.cast (by omega))) k u) := by
  change (finLinEquiv R (m' + 1) (Fin 1 → R)
    ((((nAbvSDR R (m' + 3) j).i 1 (fun _ ↦ c)).2 k).f10 ⟨by norm_num⟩)) u 0 = _
  change (finLinEquiv R (m' + 1) (Fin 1 → R) ((finLinEquiv R (m' + 1) (Fin 1 → R)).symm _)) u 0 = _
  rw [(finLinEquiv R (m' + 1) (Fin 1 → R)).apply_symm_apply]
  change (((-1 : ℤˣ) • (negateIdx0 R 3 (Fin (m' + 1) → R)
    (diagInjIncl R R 3 m' (finFunCongr R R (by omega) c)))) k u) = _
  simp only [Units.neg_smul, one_smul, Pi.neg_apply, negateIdx0, LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk, finFunCongr]
  by_cases hk : k.1 = 0 <;> simp [hk]

private lemma p1VVal_restN_zero {i j : ℕ} (n : LayerNX R i j 1) :
    p1VVal (restToP1Var R i j 1 ((n, 0), 0)) = 0 :=
  p1VVal_layerNToP1Var R n

private lemma p1AVal_restN_ne1_zero {i j : ℕ} (n : LayerNX R i j 1)
    (l : P1Label) (hl0 : l.isPin = false) (hl1 : labelLayer l ≠ 1)
    (x : (graphRaw R i).Carrier) :
    p1AVal (restToP1Var R i j 1 ((n, 0), 0)) (pA R (withPin := false) l hl0) x = 0 :=
  p1AVal_layerNToP1Var_of_ne1 R n ⟨l, hl0⟩ hl1 x

private lemma p1AVal_restN_pa_pb_zero {i j : ℕ} (n : LayerNX R i j 1) :
    (∀ x, p1AVal (restToP1Var R i j 1 ((n, 0), 0)) (pa0 R) x = 0) ∧
    (∀ x, p1AVal (restToP1Var R i j 1 ((n, 0), 0)) (pa1 R) x = 0) ∧
    (∀ x, p1AVal (restToP1Var R i j 1 ((n, 0), 0)) (pb0 R) x = 0) ∧
    (∀ x, p1AVal (restToP1Var R i j 1 ((n, 0), 0)) (pb1 R) x = 0) ∧
    (∀ x, p1AVal (restToP1Var R i j 1 ((n, 0), 0)) (spa0 R) x = 0) ∧
    (∀ x, p1AVal (restToP1Var R i j 1 ((n, 0), 0)) (spa1 R) x = 0) ∧
    (∀ x, p1AVal (restToP1Var R i j 1 ((n, 0), 0)) (spa2 R) x = 0) ∧
    (∀ x, p1AVal (restToP1Var R i j 1 ((n, 0), 0)) (spb0 R) x = 0) ∧
    (∀ x, p1AVal (restToP1Var R i j 1 ((n, 0), 0)) (spb1 R) x = 0) ∧
    (∀ x, p1AVal (restToP1Var R i j 1 ((n, 0), 0)) (spb2 R) x = 0) := by
  let f := restToP1Var R i j 1 ((n, 0), 0)
  have hne : ∀ (l : P1Label) (hl0 : l.isPin = false), labelLayer l ≠ 1 →
      ∀ x, p1AVal f (pA R (withPin := false) l hl0) x = 0 :=
    fun l hl0 h ↦ p1AVal_restN_ne1_zero R n l hl0 h
  have hm : ∀ {a b : pathAlgebra R (P1V false)},
      (∀ x, p1AVal f a x = 0) → (∀ x, p1AVal f b x = 0) → ∀ x, p1AVal f (a * b) x = 0 :=
    fun ha hb ↦ p1AVal_mul_zero_of_both R f ha hb
  refine ⟨hm (hm (hne _ rfl (by decide)) (hne _ rfl (by decide))) (hne _ rfl (by decide)),
    hm (hm (hne _ rfl (by decide)) (hne _ rfl (by decide))) (hne _ rfl (by decide)),
    hm (hm (hne _ rfl (by decide)) (hne _ rfl (by decide))) (hne _ rfl (by decide)),
    hm (hm (hne _ rfl (by decide)) (hne _ rfl (by decide))) (hne _ rfl (by decide)),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact p1AVal_add_zero R f (hm (hne _ rfl (by decide)) (hne _ rfl (by decide)))
      (hm (hm (hne _ rfl (by decide)) (hne _ rfl (by decide))) (hne _ rfl (by decide)))
  · exact p1AVal_add_zero R f (p1AVal_neg_zero R f (hm (hne _ rfl (by decide)) (hne _ rfl (by decide))))
      (hm (hm (hne _ rfl (by decide)) (hne _ rfl (by decide))) (hne _ rfl (by decide)))
  · exact p1AVal_add_zero R f
      (p1AVal_add_zero R f (p1AVal_neg_zero R f (hm (hne _ rfl (by decide)) (hne _ rfl (by decide))))
        (hm (hm (hne _ rfl (by decide)) (hne _ rfl (by decide))) (hne _ rfl (by decide))))
      (hm (hm (hne _ rfl (by decide)) (hne _ rfl (by decide))) (hne _ rfl (by decide)))
  · exact p1AVal_add_zero R f (hm (hne _ rfl (by decide)) (hne _ rfl (by decide)))
      (hm (hm (hne _ rfl (by decide)) (hne _ rfl (by decide))) (hne _ rfl (by decide)))
  · exact p1AVal_add_zero R f (p1AVal_neg_zero R f (hm (hne _ rfl (by decide)) (hne _ rfl (by decide))))
      (hm (hm (hne _ rfl (by decide)) (hne _ rfl (by decide))) (hne _ rfl (by decide)))
  · exact p1AVal_add_zero R f
      (p1AVal_add_zero R f (p1AVal_neg_zero R f (hm (hne _ rfl (by decide)) (hne _ rfl (by decide))))
        (hm (hm (hne _ rfl (by decide)) (hne _ rfl (by decide))) (hne _ rfl (by decide))))
      (hm (hm (hne _ rfl (by decide)) (hne _ rfl (by decide))) (hne _ rfl (by decide)))

/-- For any Layer-1 element `n`, `rel7_1`, `rel7S`, `iota1`, `iotaR0`, `iotaRX`, `iotaRY` all vanish in `p1VarD`. -/
private lemma p1AVal_d_restN_non_rel6_zero {i j : ℕ} (n : LayerNX R i j 1) :
    p1AVal (p1VarD (restToP1Var R i j 1 ((n, 0), 0))) (aiota1 R) = 0 ∧
    p1AVal (p1VarD (restToP1Var R i j 1 ((n, 0), 0))) (aiotaR0 R) = 0 ∧
    p1AVal (p1VarD (restToP1Var R i j 1 ((n, 0), 0))) (aiotaRX R) = 0 ∧
    p1AVal (p1VarD (restToP1Var R i j 1 ((n, 0), 0))) (aiotaRY R) = 0 ∧
    p1AVal (p1VarD (restToP1Var R i j 1 ((n, 0), 0))) (ar7_1 R) = 0 ∧
    ∀ isX : Bool, p1AVal (p1VarD (restToP1Var R i j 1 ((n, 0), 0))) (pA R (.rel7S isX) rfl) = 0 := by
  let f := restToP1Var R i j 1 ((n, 0), 0)
  have hV : p1VVal f = 0 := p1VVal_restN_zero R n
  have hne : ∀ (l : P1Label) (hl0 : l.isPin = false), labelLayer l ≠ 1 →
      ∀ x, p1AVal f (pA R (withPin := false) l hl0) x = 0 :=
    fun l hl0 h ↦ p1AVal_restN_ne1_zero R n l hl0 h
  have hm : ∀ {a b : pathAlgebra R (P1V false)},
      (∀ x, p1AVal f a x = 0) → (∀ x, p1AVal f b x = 0) → ∀ x, p1AVal f (a * b) x = 0 :=
    fun ha hb ↦ p1AVal_mul_zero_of_both R f ha hb
  obtain ⟨_, _, hpb0, hpb1, _, _, _, hspb0, hspb1, hspb2⟩ := p1AVal_restN_pa_pb_zero R n
  have hdot : ∀ x, p1AVal f (dot3 R (ab R) (at_ R) (aq0 R)) x = 0 :=
    p1AVal_dot3_zero R f _ _ _ (fun _ ↦ hne _ rfl (by simp [labelLayer])) (hne _ rfl (by decide)) (fun _ ↦ hne _ rfl (by simp [labelLayer]))
  have htele : ∀ x, p1AVal f (tele3 R (ab R) (abR R) (at_ R) (aq0 R) (aq0R R)) x = 0 :=
    p1AVal_tele3_zero R f _ _ _ _ _ (fun _ ↦ hne _ rfl (by simp [labelLayer])) (fun _ ↦ hne _ rfl (by simp [labelLayer]))
      (hne _ rfl (by decide)) (fun _ ↦ hne _ rfl (by simp [labelLayer])) (fun _ ↦ hne _ rfl (by simp [labelLayer]))
      (hne _ rfl (by decide)) (hne _ rfl (by decide)) (hne _ rfl (by decide))
  refine ⟨p1AVal_d_eq_zero_of_v_and_bdry R f ⟨.iota1, rfl⟩ (fun x ↦ by rw [hV]; simp) (fun x ↦ p1AVal_zero_path R f x),
    p1AVal_d_eq_zero_of_v_and_bdry R f ⟨.iotaR0, rfl⟩ (fun x ↦ by rw [hV]; simp)
      (fun x ↦ p1AVal_sub_zero R f (hm (hne _ rfl (by decide)) (hne _ rfl (by decide)))
        (hm (hne _ rfl (by decide)) (hne _ rfl (by decide))) x),
    p1AVal_d_eq_zero_of_v_and_bdry R f ⟨.iotaRX, rfl⟩ (fun x ↦ by rw [hV]; simp)
      (fun x ↦ p1AVal_sub_zero R f (hm (hne _ rfl (by decide)) (hne _ rfl (by decide)))
        (hm (hne _ rfl (by decide)) (hne _ rfl (by decide))) x),
    p1AVal_d_eq_zero_of_v_and_bdry R f ⟨.iotaRY, rfl⟩ (fun x ↦ by rw [hV]; simp)
      (fun x ↦ p1AVal_sub_zero R f (hm (hne _ rfl (by decide)) (hne _ rfl (by decide)))
        (hm (hne _ rfl (by decide)) (hne _ rfl (by decide))) x),
    p1AVal_d_eq_zero_of_v_and_bdry R f ⟨.rel7_1, rfl⟩ (fun x ↦ by rw [hV]; simp) (fun x ↦
      p1AVal_add_zero R f (hm (hne _ rfl (by decide)) hdot)
        (p1AVal_add_zero R f
          (p1AVal_sub_zero R f (hm (hm hpb0 (hne _ rfl (by decide))) (hne _ rfl (by decide)))
            (hm (hm (hne _ rfl (by decide)) (hne _ rfl (by decide))) (hne _ rfl (by decide))))
          (hm (hm hpb1 (hne _ rfl (by decide))) (hne _ rfl (by decide)))) x),
    fun isX ↦ p1AVal_d_eq_zero_of_v_and_bdry R f ⟨.rel7S isX, rfl⟩ (fun x ↦ by rw [hV]; simp) (fun x ↦ by
      cases isX
      · exact p1AVal_sub_zero R f
          (p1AVal_sub_zero R f (hm (hne _ rfl (by decide)) (hne _ rfl (by decide)))
            (hm (hm (hne _ rfl (by decide)) (hne _ rfl (by decide))) (hne _ rfl (by decide))))
          (p1AVal_add_zero R f
            (p1AVal_add_zero R f (p1AVal_neg_zero R f (hm (hne _ rfl (by decide)) htele))
              (hm (hm (hne _ rfl (by decide)) hdot) (hne _ rfl (by decide))))
            (p1AVal_add_zero R f
              (p1AVal_sub_zero R f
                (p1AVal_add_zero R f
                  (hm (hm (hm hspb1 (hne _ rfl (by decide))) (hne _ rfl (by decide))) (hne _ rfl (by decide)))
                  (hm (hm (hm (hne _ rfl (by decide)) hpb1) (hne _ rfl (by decide))) (hne _ rfl (by decide))))
                (hm (hm (hm hspb0 (hne _ rfl (by decide))) (hne _ rfl (by decide))) (hne _ rfl (by decide))))
              (hm (hm (hm (hne _ rfl (by decide)) (hne _ rfl (by decide))) (hne _ rfl (by decide))) (hne _ rfl (by decide))))) x
      · exact p1AVal_sub_zero R f
          (p1AVal_sub_zero R f (hm (hne _ rfl (by decide)) (hne _ rfl (by decide)))
            (hm (hm (hne _ rfl (by decide)) (hne _ rfl (by decide))) (hne _ rfl (by decide))))
          (p1AVal_add_zero R f
            (p1AVal_add_zero R f
              (p1AVal_add_zero R f (hm (hm (hne _ rfl (by decide)) hdot) (hne _ rfl (by decide)))
                (hm (hne _ rfl (by decide)) htele))
              (hm (hm (hne _ rfl (by decide)) hdot) (hne _ rfl (by decide))))
            (p1AVal_sub_zero R f
              (p1AVal_add_zero R f
                (p1AVal_neg_zero R f (hm (hm (hm (hne _ rfl (by decide)) hpb0) (hne _ rfl (by decide))) (hne _ rfl (by decide))))
                (hm (hm (hm (hne _ rfl (by decide)) (hne _ rfl (by decide))) (hne _ rfl (by decide))) (hne _ rfl (by decide))))
              (hm (hm (hm hspb2 (hne _ rfl (by decide))) (hne _ rfl (by decide))) (hne _ rfl (by decide))))) x)⟩

/-- Case `i = 0` of Part Lam-N (`+tM1 = 0`). -/
private lemma twist_F_nLam_zero (j : ℕ) (lam : Fin (0 + j) → R) (d : Fin (2 * (0 + j) + 1)) :
    (fSDR R 0 j).p 2 ((splitRest R 0 j).δ 1 ((nLam R 0 j lam, 0), 0)) ⟨rfl⟩ d = 0 := by
  have hδ0 : δNLam R 0 j lam = 0 := by
    apply (layerNSplitEquiv R 0 j (1 + 1)).injective
    refine Eq.trans ?_ (map_zero _).symm
    change (layerNSplitEquiv R 0 j (1 + 1) (δNLam R 0 j lam)) = (0, 0)
    refine Prod.ext ?_ (δNLam_abv_zero R 0 j lam)
    let f := restToP1Var R 0 j 1 ((0, 0), abLam R 0 j lam)
    have hV : p1VVal f = 0 := p1VVal_restAB_zero R (abLam R 0 j lam)
    have hne : ∀ (l : P1Label) (hl0 : l.isPin = false), labelLayer l ≠ 3 →
        ∀ x, p1AVal f (pA R (withPin := false) l hl0) x = 0 :=
      fun l hl0 h ↦ p1AVal_restAB_ne3_zero R (abLam R 0 j lam) l hl0 h
    have hm : ∀ {a b : pathAlgebra R (P1V false)},
        (∀ x, p1AVal f a x = 0) → (∀ x, p1AVal f b x = 0) → ∀ x, p1AVal f (a * b) x = 0 :=
      fun ha hb ↦ p1AVal_mul_zero_of_both R f ha hb
    have hzero : ∀ (l : P1Label) (hl0 : l.isPin = false) (hl1 : labelLayer l = 1)
        (hbd : ∀ x, p1AVal f (p1LabelBoundary R (withPin := false) l) x = 0),
        δNLam R 0 j lam ⟨⟨l, hl0⟩, hl1⟩ = 0 := fun l hl0 hl1 hbd ↦ by
      have hp := p1AVal_d_eq_zero_of_v_and_bdry R f ⟨l, hl0⟩ (fun x ↦ by rw [hV]; simp) hbd
      apply hom2_eq_zero_of_toLM_eq_zero
      apply LinearMap.ext; intro v
      have hc : (δNLam R 0 j lam ⟨⟨l, hl0⟩, hl1⟩).toLM v =
          p1AVal (p1VarD f) (pA R (withPin := false) l hl0) (singleV R (graphRaw R 0) l.tgt v) l.src :=
        p1VarToCoord_aVal_toLM R (p1VarD f) l hl0 v
      rw [hc, hp]; rfl
    refine Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_)
    · fin_cases k
      · exact hzero (.rel3 0) rfl rfl (fun x ↦ p1AVal_sub_zero R f
          (hm (hm (hne _ rfl (by decide)) (hne _ rfl (by decide))) (hne _ rfl (by decide)))
          (p1AVal_abLam_mn_zero R j lam 0) x)
      · exact hzero (.rel3 1) rfl rfl (fun x ↦
          hm (hm (hne _ rfl (by decide)) (hne _ rfl (by decide))) (hne _ rfl (by decide)) x)
    · fin_cases k
      · exact hzero (.rel3S 0) rfl rfl (fun x ↦ p1AVal_sub_zero R f
          (hm (hne _ rfl (by decide)) (hne _ rfl (by decide)))
          (p1AVal_sub_zero R f (p1AVal_add_zero R f (hm (hne _ rfl (by decide)) (hne _ rfl (by decide)))
            (hm (hm (hne _ rfl (by decide)) (hne _ rfl (by decide))) (hne _ rfl (by decide))))
            (fun y ↦ by
              have hc : p1AVal f (aMR R false) y = 0 := by
                change p1AVal (coordToP1Var R 0 j 1 ((fullCoordSplitEquiv R 0 j 1).symm (((0, 0), 0), abLam R 0 j lam)))
                  (pA R (.mnR 0 false) rfl) y = 0
                rw [p1AVal_coordToP1Var, fullCoordSplitEquiv_symm_snd_3 R (((0, 0), 0), abLam R 0 j lam) ⟨.mnR 0 false, rfl⟩ rfl]
                dsimp only
                have hmnR : abLam R 0 j lam ⟨⟨.mnR 0 false, rfl⟩, rfl⟩ = 0 := by
                  apply Hom2.ext
                  · funext hd; exfalso; have := hd.down; dsimp [P1Label.deg] at this; omega
                  · funext _; apply LinearMap.ext; intro _; funext t; exact t.elim0
                  · funext _; apply LinearMap.ext; intro _; funext t; exact t.elim0
                  · funext _; apply LinearMap.ext; intro v
                    have hv : v = 0 := funext fun t ↦ t.elim0
                    rw [hv, map_zero]; rfl
                rw [hmnR, Hom2.toLM_zero, LinearMap.zero_apply, map_zero]
              exact hc)) x)
      · exact hzero (.rel3S 1) rfl rfl (fun x ↦ p1AVal_sub_zero R f
          (p1AVal_sub_zero R f (hm (hne _ rfl (by decide)) (hne _ rfl (by decide)))
            (hm (hne _ rfl (by decide)) (hne _ rfl (by decide))))
          (p1AVal_sub_zero R f (p1AVal_add_zero R f
            (p1AVal_neg_zero R f (hm (hne _ rfl (by decide)) (hne _ rfl (by decide))))
            (hm (hm (hne _ rfl (by decide)) (hne _ rfl (by decide))) (hne _ rfl (by decide))))
            (fun y ↦ by
              have hc : p1AVal f (aMR R true) y = 0 := by
                change p1AVal (coordToP1Var R 0 j 1 ((fullCoordSplitEquiv R 0 j 1).symm (((0, 0), 0), abLam R 0 j lam)))
                  (pA R (.mnR 0 true) rfl) y = 0
                rw [p1AVal_coordToP1Var, fullCoordSplitEquiv_symm_snd_3 R (((0, 0), 0), abLam R 0 j lam) ⟨.mnR 0 true, rfl⟩ rfl]
                dsimp only
                have hmnR : abLam R 0 j lam ⟨⟨.mnR 0 true, rfl⟩, rfl⟩ = 0 := by
                  apply Hom2.ext
                  · funext hd; exfalso; have := hd.down; dsimp [P1Label.deg] at this; omega
                  · funext _; apply LinearMap.ext; intro _; funext t; exact t.elim0
                  · funext _; apply LinearMap.ext; intro _; funext t; exact t.elim0
                  · funext _; apply LinearMap.ext; intro v
                    have hv : v = 0 := funext fun t ↦ t.elim0
                    rw [hv, map_zero]; rfl
                rw [hmnR, Hom2.toLM_zero, LinearMap.zero_apply, map_zero]
              exact hc)) x)
      · exact hzero (.rel3S 2) rfl rfl (fun x ↦ p1AVal_sub_zero R f
          (hm (hne _ rfl (by decide)) (hne _ rfl (by decide)))
          (p1AVal_add_zero R f (p1AVal_add_zero R f
            (p1AVal_neg_zero R f (hm (hne _ rfl (by decide)) (hne _ rfl (by decide))))
            (hm (hm (hne _ rfl (by decide)) (hne _ rfl (by decide))) (hne _ rfl (by decide))))
            (hm (hm (hne _ rfl (by decide)) (hne _ rfl (by decide))) (hne _ rfl (by decide)))) x)
  have hn0 : nLam R 0 j lam = 0 := by
    change -((nSDR R 0 j).h (1 + 1) (δNLam R 0 j lam)) = 0
    rw [hδ0, map_zero, neg_zero]
  rw [hn0]
  have h0 : ((splitRest R 0 j).δ 1 (((0, 0), 0) : RestX R 0 j 1) : (fComplex R 0 j).X 2) = 0 :=
    map_zero ((splitRest R 0 j).δ 1)
  change ((fSDR R 0 j).p 2 ((splitRest R 0 j).δ 1 (((0, 0), 0) : RestX R 0 j 1))) ⟨rfl⟩ d = 0
  rw [h0]
  exact congrFun (congrFun (map_zero ((fSDR R 0 j).p 2)) ⟨rfl⟩) d

/-- Case `i = 1` of Part Lam-N (`d = 2j ↦ +P j`). -/
private lemma twist_F_nLam_one (j : ℕ) (lam : Fin (1 + j) → R) (d : Fin (2 * (1 + j) + 1)) :
    (fSDR R 1 j).p 2 ((splitRest R 1 j).δ 1 ((nLam R 1 j lam, 0), 0)) ⟨rfl⟩ d =
      if d.1 = 2 * j then finRevFunEquiv R (1 + j) lam ⟨j, by omega⟩ else 0 := by
  let f := restToP1Var R 1 j 1 ((nLam R 1 j lam, 0), 0)
  let P := finRevFunEquiv R (1 + j) lam
  have hV : p1VVal f = 0 := p1VVal_restN_zero R (nLam R 1 j lam)
  have hne : ∀ (l : P1Label) (hl0 : l.isPin = false), labelLayer l ≠ 1 →
      ∀ x, p1AVal f (pA R (withPin := false) l hl0) x = 0 :=
    fun l hl0 h ↦ p1AVal_restN_ne1_zero R (nLam R 1 j lam) l hl0 h
  have hm : ∀ {a b : pathAlgebra R (P1V false)},
      (∀ x, p1AVal f a x = 0) → (∀ x, p1AVal f b x = 0) → ∀ x, p1AVal f (a * b) x = 0 :=
    fun ha hb ↦ p1AVal_mul_zero_of_both R f ha hb
  obtain ⟨hpa0, hpa1, _⟩ := p1AVal_restN_pa_pb_zero R (nLam R 1 j lam)
  obtain ⟨hiota, _, _, _, hrel7, _⟩ := p1AVal_d_restN_non_rel6_zero R (nLam R 1 j lam)
  have hgs : DifferentialGraded.gradedSign R 1 = (-1 : R) := by simp [DifferentialGraded.gradedSign]
  have hiota_act : ((graphRaw R 1).action false (aiota1 R)).unop (pSrcVec1 R 1 0) =
      singleV R (graphRaw R 1) 3 (Pi.single 0 1 + Pi.single 3 1, 0) := by
    change ((graphRaw R 1).action false (ofArrow (k := R) (Q := P1V false)
      (mkA (withPin := false) .iota1 rfl))).unop _ = _
    rw [(graphRaw R 1).action_ofArrow]
    funext w; change (graphRaw R 1).labelEnd .iota1 _ w = _
    by_cases hw : w = 3
    · subst hw; rw [(graphRaw R 1).labelEnd_apply_self, singleV_apply_self]
      refine Prod.ext (funext fun u ↦ ?_) (funext fun u ↦ u.elim0)
      rcases u with ⟨u, hu⟩
      change u < 6 at hu
      change (graphAct00 R 1 .iota1 rfl ((pSrcVec1 R 1 0 1).1)) ⟨u, hu⟩ =
        Pi.single (M := fun _ : Fin 6 ↦ R) 0 (1 : R) ⟨u, hu⟩ +
        Pi.single (M := fun _ : Fin 6 ↦ R) 3 (1 : R) ⟨u, hu⟩
      dsimp only [pSrcVec1]; rw [singleV_apply_self]
      dsimp only [graphAct00, mkLM, LinearMap.coe_mk, AddHom.coe_mk]
      interval_cases u <;> simp [Pi.single_apply, Fin.ext_iff]
    · rw [(graphRaw R 1).labelEnd_apply_ne hw, singleV_apply_ne R _ hw]
  have hav_eval : ∀ (k : Fin 3) (u : Fin 6),
      (p1AVal f (av R k) (singleV R (graphRaw R 1) 3 (Pi.single u 1, 0)) 4).1 0 =
        if u.1 < 2 ∧ u.1 = k.1 then P ⟨j, by omega⟩ else 0 := by
    intro k u
    change (p1AVal (layerNToP1Var R 1 j 1 (nLam R 1 j lam)) (pA R (.abv 2 k) rfl)
      (singleV R (graphRaw R 1) 3 (Pi.single u 1, 0)) 4).1 0 = _
    rw [p1AVal_layerNToP1Var_of_layer1 R (nLam R 1 j lam) ⟨.abv 2 k, rfl⟩ rfl, singleV_apply_self,
      singleV_apply_self]
    have hEq : nLam R 1 j lam ⟨⟨.abv 2 k, rfl⟩, rfl⟩ =
        ((layerNSplitEquiv R 1 j 1 (nLam R 1 j lam)).2).1 k := rfl
    rw [hEq, nLam_abv_eq]
    change (((((nAbvSDR R 1 j).i 1 (fun _ d ↦ if h : d.1 < 1 then P ⟨j + d.1, by omega⟩ else 0)).1 k).f00
      ⟨by norm_num⟩) (Pi.single u 1)) 0 = _
    rw [nAbvSDR_i_one_eval]
    fin_cases u <;> fin_cases k <;> simp
  have hrel6 : ∀ k : Fin 3, (p1AVal (p1VarD f) (ar6 R k) (pSrcVec1 R 1 0) 5).1 0 =
      if k.1 = 0 then P ⟨j, by omega⟩ else 0 := by
    intro k
    rw [p1AVal_d f (ar6 R k) (pSrcVec1_mem_deg0 R (Or.inr rfl) 0), hV]
    simp only [LinearMap.zero_apply, map_zero, sub_self, zero_add, hgs, Int.negOnePow_zero, one_smul,
      neg_one_smul, Pi.neg_apply, Prod.fst_neg]
    change -(p1AVal f (liftDerivation R (p1DiagDeg (withPin := false)) (p1DiagBoundary R)
      (ofArrow (k := R) (Q := P1V false) (mkA (withPin := false) (.rel6 k) rfl))) (pSrcVec1 R 1 0) 5).1 0 = _
    rw [liftDerivation_ofArrow R _ _ (p1DiagBoundary_right R)]
    have hmain : -(p1AVal f (aiota1 R * (aa R k - av R k) * at_ R) (pSrcVec1 R 1 0) 5).1 0 =
        if k.1 = 0 then P ⟨j, by omega⟩ else 0 := by
      rw [p1AVal_mul_left_only R f _ (at_ R) (hne _ rfl (by decide)),
        p1AVal_mul_right_only R f (aiota1 R) _ (hne _ rfl (by decide)),
        p1AVal_sub_path, hne (.abv 0 k) rfl (by simp [labelLayer]), zero_sub, map_neg, hiota_act]
      have hadd : singleV R (graphRaw R 1) 3 (Pi.single 0 1 + Pi.single 3 1, 0) =
          singleV R (graphRaw R 1) 3 (Pi.single 0 1, 0) + singleV R (graphRaw R 1) 3 (Pi.single 3 1, 0) := by
        rw [← map_add]; congr 1; exact Prod.ext rfl (add_zero 0).symm
      rw [hadd, map_add, map_add, Pi.neg_apply, Prod.fst_neg, Pi.neg_apply, neg_neg]
      have ht4 : ∀ u : Fin 6,
          (((graphRaw R j).action false (at_ R)).unop (p1AVal f (av R k) (singleV R (graphRaw R 1) 3 (Pi.single u 1, 0))) 5).1 0 =
          (p1AVal f (av R k) (singleV R (graphRaw R 1) 3 (Pi.single u 1, 0)) 4).1 0 := fun u ↦ by
        have hv : p1AVal f (av R k) (singleV R (graphRaw R 1) 3 (Pi.single u 1, 0)) =
            singleV R (graphRaw R j) 4 (fun _ ↦ (p1AVal f (av R k) (singleV R (graphRaw R 1) 3 (Pi.single u 1, 0)) 4).1 0, 0) := by
          funext w
          by_cases hw : w = 4
          · subst hw; rw [singleV_apply_self]
            refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0)
            fin_cases r; rfl
          · rw [singleV_apply_ne R _ hw]
            change p1AVal (layerNToP1Var R 1 j 1 (nLam R 1 j lam)) (pA R (.abv 2 k) rfl)
              (singleV R (graphRaw R 1) 3 (Pi.single u 1, 0)) w = 0
            rw [p1AVal_layerNToP1Var_of_layer1 R (nLam R 1 j lam) ⟨.abv 2 k, rfl⟩ rfl, singleV_apply_ne R _ hw]
        conv_lhs => rw [hv, graphRaw_t_on_4, singleV_apply_self]
      change (((graphRaw R j).action false (at_ R)).unop _ 5).1 0 +
          (((graphRaw R j).action false (at_ R)).unop _ 5).1 0 = _
      rw [ht4 0, ht4 3, hav_eval k 0, hav_eval k 3]
      simp [eq_comm]
    fin_cases k
    · change -(p1AVal f (aiota1 R * (aa R 0 - av R 0) * at_ R - pa0 R * ag R) (pSrcVec1 R 1 0) 5).1 0 = _
      rw [p1AVal_sub_path, hm hpa0 (hne _ rfl (by decide)), sub_zero]; exact hmain
    · change -(p1AVal f (aiota1 R * (aa R 1 - av R 1) * at_ R + aM R * ag R) (pSrcVec1 R 1 0) 5).1 0 = _
      rw [p1AVal_add_path, hm (hne _ rfl (by decide)) (hne _ rfl (by decide)), add_zero]; exact hmain
    · change -(p1AVal f (aiota1 R * (aa R 2 - av R 2) * at_ R - pa1 R * ag R) (pSrcVec1 R 1 0) 5).1 0 = _
      rw [p1AVal_sub_path, hm hpa1 (hne _ rfl (by decide)), sub_zero]; exact hmain
  dsimp only [f, P] at hiota hrel7 hrel6
  clear f P hV hne hm hpa0 hpa1 hiota_act hav_eval hgs
  match j, lam, d, hiota, hrel7, hrel6 with
  | 0, lam, d, _, hrel7, hrel6 =>
    rw [fSDR_p_δ_le1_le2 R (Or.inr rfl) (by omega)]
    change (if h : d.1 < 0 + 3 then (p1AVal (p1VarD _) (ar7_1 R) (pSrcVec1 R 1 0) 6).1 ⟨d.1, h⟩ else 0) +
      (if h : 2 * 0 ≤ d.1 then (p1AVal (p1VarD _) (ar6 R ⟨d.1 - 2 * 0, by omega⟩) (pSrcVec1 R 1 0) 5).1 0 else 0) = _
    simp only [hrel6, hrel7, LinearMap.zero_apply, Pi.zero_apply, Prod.fst_zero]
    split_ifs <;> first | omega | rfl | ring
  | 1, lam, d, _, hrel7, hrel6 =>
    rw [fSDR_p_δ_le1_le2 R (Or.inr rfl) (by omega)]
    change (if h : d.1 < 1 + 3 then (p1AVal (p1VarD _) (ar7_1 R) (pSrcVec1 R 1 0) 6).1 ⟨d.1, h⟩ else 0) +
      (if h : 2 * 1 ≤ d.1 then (p1AVal (p1VarD _) (ar6 R ⟨d.1 - 2 * 1, by omega⟩) (pSrcVec1 R 1 0) 5).1 0 else 0) = _
    simp only [hrel6, hrel7, LinearMap.zero_apply, Pi.zero_apply, Prod.fst_zero]
    split_ifs <;> first | omega | rfl | ring
  | 2, lam, d, _, hrel7, hrel6 =>
    rw [fSDR_p_δ_le1_le2 R (Or.inr rfl) (by omega)]
    change (if h : d.1 < 2 + 3 then (p1AVal (p1VarD _) (ar7_1 R) (pSrcVec1 R 1 0) 6).1 ⟨d.1, h⟩ else 0) +
      (if h : 2 * 2 ≤ d.1 then (p1AVal (p1VarD _) (ar6 R ⟨d.1 - 2 * 2, by omega⟩) (pSrcVec1 R 1 0) 5).1 0 else 0) = _
    simp only [hrel6, hrel7, LinearMap.zero_apply, Pi.zero_apply, Prod.fst_zero]
    split_ifs <;> first | omega | rfl | ring
  | n + 3, lam, d, hiota, hrel7, hrel6 =>
    rw [fSDR_p_δ_le1_ge3 R (Or.inr rfl)]
    change (if h1 : d.1 < n + 6 then (p1AVal (p1VarD _) (ar7_1 R) (pSrcVec1 R 1 0) 6).1 ⟨d.1, h1⟩
      else if h2 : d.1 < 2 * n + 6 then (p1AVal (p1VarD _) (aiota1 R) (pSrcVec1 R 1 0) 3).2 ⟨2 * n + 5 - d.1, by change 2 * n + 5 - d.1 < n; omega⟩
      else (p1AVal (p1VarD _) (ar6 R ⟨d.1 - (2 * n + 6), by omega⟩) (pSrcVec1 R 1 0) 5).1 0) = _
    simp only [hrel6, hrel7, hiota, LinearMap.zero_apply, Pi.zero_apply, Prod.fst_zero, Prod.snd_zero]
    split_ifs <;> first | omega | rfl | ring

/-- Evaluation of `rel6S` for `nLam` at `i = 2`. -/
private lemma p1AVal_d_nLam_two_rel6S (j : ℕ) (lam : Fin (2 + j) → R) (k : Fin 5) :
    (p1AVal (p1VarD (restToP1Var R 2 j 1 ((nLam R 2 j lam, 0), 0)))
      (pA R (.rel6S k) rfl) (pSrcVec0 R 2 0) 5).1 0 =
      let P := finRevFunEquiv R (2 + j) lam
      if k.1 = 0 then P ⟨j, by omega⟩
      else if k.1 = 1 then P ⟨j + 1, by omega⟩
      else 0 := by
  let f := restToP1Var R 2 j 1 ((nLam R 2 j lam, 0), 0)
  let P := finRevFunEquiv R (2 + j) lam
  have hV : p1VVal f = 0 := p1VVal_restN_zero R (nLam R 2 j lam)
  have hne : ∀ (l : P1Label) (hl0 : l.isPin = false), labelLayer l ≠ 1 →
      ∀ x, p1AVal f (pA R (withPin := false) l hl0) x = 0 :=
    fun l hl0 h ↦ p1AVal_restN_ne1_zero R (nLam R 2 j lam) l hl0 h
  have hm : ∀ {a b : pathAlgebra R (P1V false)},
      (∀ x, p1AVal f a x = 0) → (∀ x, p1AVal f b x = 0) → ∀ x, p1AVal f (a * b) x = 0 :=
    fun ha hb ↦ p1AVal_mul_zero_of_both R f ha hb
  obtain ⟨_, _, _, _, hspa0, hspa1, hspa2, _, _, _⟩ := p1AVal_restN_pa_pb_zero R (nLam R 2 j lam)
  have havR0 : ∀ (r : Fin 4) (x : (graphRaw R 2).Carrier), p1AVal f (avR R r) x = 0 := fun r x ↦ by
    change p1AVal (layerNToP1Var R 2 j 1 (nLam R 2 j lam)) (pA R (.abvR 2 r) rfl) x = 0
    rw [p1AVal_layerNToP1Var_of_layer1 R (nLam R 2 j lam) ⟨.abvR 2 r, rfl⟩ rfl]
    have hEq : nLam R 2 j lam ⟨⟨.abvR 2 r, rfl⟩, rfl⟩ =
        ((layerNSplitEquiv R 2 j 1 (nLam R 2 j lam)).2).2 r := rfl
    rw [hEq, nLam_abv_eq, nAbvSDR_i_two_avR_zero, Hom2.toLM_zero, LinearMap.zero_apply, map_zero]
  have htermR : ∀ (l1 : P1Label) (h1 : l1.isPin = false) (r : Fin 4), labelLayer l1 ≠ 1 →
      ∀ x, p1AVal f (pA R l1 h1 * (aaR R r - avR R r) * at_ R) x = 0 := fun l1 h1 r hl1 ↦
    hm (hm (hne l1 h1 hl1) (p1AVal_sub_zero R f (hne _ rfl (by simp [labelLayer])) (havR0 r))) (hne _ rfl (by decide))
  have hiR0_act : ((graphRaw R 2).action false (aiotaR0 R)).unop (pSrcVec0 R 2 0) =
      singleV R (graphRaw R 2) 3 (Pi.single 1 1, 0) := by
    change ((graphRaw R 2).action false (ofArrow (k := R) (Q := P1V false)
      (mkA (withPin := false) .iotaR0 rfl))).unop _ = _
    rw [(graphRaw R 2).action_ofArrow]
    funext w; change (graphRaw R 2).labelEnd .iotaR0 _ w = _
    by_cases hw : w = 3
    · subst hw; rw [(graphRaw R 2).labelEnd_apply_self, singleV_apply_self]
      refine Prod.ext (funext fun u ↦ ?_) (funext fun u ↦ u.elim0)
      change (graphAct10 R 2 .iotaR0 rfl ((pSrcVec0 R 2 0 0).2)) u = _
      dsimp only [pSrcVec0]; rw [singleV_apply_self]
      fin_cases u <;> simp [graphAct10, mkLM]
    · rw [(graphRaw R 2).labelEnd_apply_ne hw, singleV_apply_ne R _ hw]
  have hiRX_act : ((graphRaw R 2).action false (aiotaRX R)).unop (pSrcVec0 R 2 0) = 0 := by
    change ((graphRaw R 2).action false (ofArrow (k := R) (Q := P1V false)
      (mkA (withPin := false) .iotaRX rfl))).unop _ = 0
    rw [(graphRaw R 2).action_ofArrow]
    funext w; change (graphRaw R 2).labelEnd .iotaRX _ w = 0
    by_cases hw : w = 3
    · subst hw; rw [(graphRaw R 2).labelEnd_apply_self]; rfl
    · rw [(graphRaw R 2).labelEnd_apply_ne hw]
  have hiRY_act : ((graphRaw R 2).action false (aiotaRY R)).unop (pSrcVec0 R 2 0) =
      -(singleV R (graphRaw R 2) 3 (Pi.single 0 1, 0)) := by
    change ((graphRaw R 2).action false (ofArrow (k := R) (Q := P1V false)
      (mkA (withPin := false) .iotaRY rfl))).unop _ = _
    rw [(graphRaw R 2).action_ofArrow]
    funext w; change (graphRaw R 2).labelEnd .iotaRY _ w = _
    by_cases hw : w = 3
    · subst hw; rw [(graphRaw R 2).labelEnd_apply_self, Pi.neg_apply, singleV_apply_self]
      refine Prod.ext (funext fun u ↦ ?_) (funext fun u ↦ u.elim0)
      change (graphAct10 R 2 .iotaRY rfl ((pSrcVec0 R 2 0 0).2)) u = _
      dsimp only [pSrcVec0]; rw [singleV_apply_self]
      fin_cases u <;> simp [graphAct10, mkLM]
    · rw [(graphRaw R 2).labelEnd_apply_ne hw, Pi.neg_apply, singleV_apply_ne R _ hw, neg_zero]
  have hav_at : ∀ (r : Fin 3) (u : Fin 5),
      p1AVal f (av R r) (singleV R (graphRaw R 2) 3 (Pi.single u 1, 0)) =
        singleV R (graphRaw R j) 4 (fun _ ↦
          if u.1 = 0 then (if h : r.1 < 2 then P ⟨j + r.1, by omega⟩ else 0) else 0, 0) := by
    intro r u
    change p1AVal (layerNToP1Var R 2 j 1 (nLam R 2 j lam)) (pA R (.abv 2 r) rfl) _ = _
    rw [p1AVal_layerNToP1Var_of_layer1 R (nLam R 2 j lam) ⟨.abv 2 r, rfl⟩ rfl]
    congr 1; refine Prod.ext (funext fun t ↦ ?_) (funext fun t ↦ t.elim0)
    fin_cases t
    have hEq : nLam R 2 j lam ⟨⟨.abv 2 r, rfl⟩, rfl⟩ =
        ((layerNSplitEquiv R 2 j 1 (nLam R 2 j lam)).2).1 r := rfl
    rw [singleV_apply_self, hEq, nLam_abv_eq]
    change (((((nAbvSDR R 2 j).i 1 (fun _ d ↦ if h : d.1 < 2 then P ⟨j + d.1, by omega⟩ else 0)).1 r).f00
      ⟨by norm_num⟩) (Pi.single u 1)) 0 = _
    rw [nAbvSDR_i_two_eval]
  have hiR0_t : ∀ r : Fin 3,
      p1AVal f (aiotaR0 R * (aa R r - av R r) * at_ R) (pSrcVec0 R 2 0) = 0 := fun r ↦ by
    rw [p1AVal_mul_left_only R f _ (at_ R) (hne _ rfl (by decide)),
      p1AVal_mul_right_only R f (aiotaR0 R) _ (hne _ rfl (by decide)),
      p1AVal_sub_path, hne (.abv 0 r) rfl (by simp [labelLayer]), zero_sub, hiR0_act, hav_at r 1]
    simp only [Fin.val_one, one_ne_zero, ↓reduceIte]
    have hz : singleV R (graphRaw R j) 4 (fun _ ↦ (0 : R), 0) = 0 := map_zero _
    rw [hz, neg_zero, map_zero]
  have hiRX_t : ∀ r : Fin 3,
      p1AVal f (aiotaRX R * (aa R r - av R r) * at_ R) (pSrcVec0 R 2 0) = 0 := fun r ↦ by
    rw [p1AVal_mul_left_only R f _ (at_ R) (hne _ rfl (by decide)),
      p1AVal_mul_right_only R f (aiotaRX R) _ (hne _ rfl (by decide)),
      hiRX_act, map_zero, map_zero]
  have hiRY_t : ∀ r : Fin 3,
      p1AVal f (aiotaRY R * (aa R r - av R r) * at_ R) (pSrcVec0 R 2 0) =
        singleV R (graphRaw R j) 5 (fun _ ↦ if h : r.1 < 2 then P ⟨j + r.1, by omega⟩ else 0, 0) := fun r ↦ by
    rw [p1AVal_mul_left_only R f _ (at_ R) (hne _ rfl (by decide)),
      p1AVal_mul_right_only R f (aiotaRY R) _ (hne _ rfl (by decide)),
      p1AVal_sub_path, hne (.abv 0 r) rfl (by simp [labelLayer]), zero_sub, hiRY_act, map_neg, map_neg, map_neg, neg_neg,
      hav_at r 0]
    simp only [Fin.val_zero, ↓reduceIte]
    exact graphRaw_t_on_4 R j _
  have hgs : DifferentialGraded.gradedSign R 1 = (-1 : R) := by simp [DifferentialGraded.gradedSign]
  have hneg1 : ((1 : ℤ).negOnePow : ℤˣ) = -1 := by decide
  rw [p1AVal_d f (pA R (.rel6S k) rfl) (pSrcVec0_mem_deg1 R 0 0), hV]
  simp only [LinearMap.zero_apply, map_zero, sub_self, zero_add, hgs, hneg1, Units.neg_smul,
    one_smul, neg_one_smul, neg_neg]
  change (p1AVal f (liftDerivation R (p1DiagDeg (withPin := false)) (p1DiagBoundary R)
    (ofArrow (k := R) (Q := P1V false) (mkA (withPin := false) (.rel6S k) rfl))) (pSrcVec0 R 2 0) 5).1 0 = _
  rw [liftDerivation_ofArrow R _ _ (p1DiagBoundary_right R)]
  fin_cases k
  · change (p1AVal f (yP R * ar6 R 0 - (-(aiotaRY R * (aa R 0 - av R 0) * at_ R) +
      aiota00 R * (aaR R 0 - avR R 0) * at_ R - spa0 R * ag R)) (pSrcVec0 R 2 0) 5).1 0 = _
    rw [p1AVal_sub_path, hm (hne _ rfl (by decide)) (hne _ rfl (by decide)), zero_sub,
      p1AVal_sub_path, hm hspa0 (hne _ rfl (by decide)), sub_zero,
      p1AVal_add_path, htermR .iota00 rfl 0 (by decide), add_zero, p1AVal_neg_path, hiRY_t 0]
    simp only [Fin.val_zero, show (0 : ℕ) < 2 by decide, ↓reduceDIte, ↓reduceIte,
      Pi.neg_apply, neg_neg]; rfl
  · change (p1AVal f (yP R * ar6 R 1 - (-(aiotaRY R * (aa R 1 - av R 1) * at_ R) -
      aiota00 R * (aaR R 1 - avR R 1) * at_ R + aiotaR0 R * (aa R 0 - av R 0) * at_ R +
      aiota01 R * (aaR R 0 - avR R 0) * at_ R + aMR R false * ag R)) (pSrcVec0 R 2 0) 5).1 0 = _
    rw [p1AVal_sub_path, hm (hne _ rfl (by decide)) (hne _ rfl (by decide)), zero_sub,
      p1AVal_add_path, hm (hne _ rfl (by decide)) (hne _ rfl (by decide)), add_zero,
      p1AVal_add_path, htermR .iota01 rfl 0 (by decide), add_zero,
      p1AVal_add_path, hiR0_t 0, add_zero,
      p1AVal_sub_path, htermR .iota00 rfl 1 (by decide), sub_zero,
      p1AVal_neg_path, hiRY_t 1]
    simp only [Fin.val_one, show (1 : ℕ) < 2 by decide, one_ne_zero, ↓reduceDIte, ↓reduceIte,
      Pi.neg_apply, neg_neg]; rfl
  · change (p1AVal f (xP R * ar6 R 1 - (-(aiotaRX R * (aa R 1 - av R 1) * at_ R) +
      aiota01 R * (aaR R 2 - avR R 2) * at_ R - aiotaR0 R * (aa R 2 - av R 2) * at_ R +
      aiota00 R * (aaR R 3 - avR R 3) * at_ R + aMR R true * ag R)) (pSrcVec0 R 2 0) 5).1 0 = 0
    rw [p1AVal_sub_path, hm (hne _ rfl (by decide)) (hne _ rfl (by decide)), zero_sub,
      p1AVal_add_path, hm (hne _ rfl (by decide)) (hne _ rfl (by decide)), add_zero,
      p1AVal_add_path, htermR .iota00 rfl 3 (by decide), add_zero,
      p1AVal_sub_path, hiR0_t 2, sub_zero,
      p1AVal_add_path, htermR .iota01 rfl 2 (by decide), add_zero,
      p1AVal_neg_path, hiRX_t 1]; simp
  · change (p1AVal f (xP R * ar6 R 2 - (-(aiotaRX R * (aa R 2 - av R 2) * at_ R) +
      aiota01 R * (aaR R 3 - avR R 3) * at_ R - spa2 R * ag R)) (pSrcVec0 R 2 0) 5).1 0 = 0
    rw [p1AVal_sub_path, hm (hne _ rfl (by decide)) (hne _ rfl (by decide)), zero_sub,
      p1AVal_sub_path, hm hspa2 (hne _ rfl (by decide)), sub_zero,
      p1AVal_add_path, htermR .iota01 rfl 3 (by decide), add_zero,
      p1AVal_neg_path, hiRX_t 2]; simp
  · change (p1AVal f (xP R * ar6 R 0 - yP R * ar6 R 2 - (-(aiotaRX R * (aa R 0 - av R 0) * at_ R) +
      aiotaRY R * (aa R 2 - av R 2) * at_ R + aiota01 R * (aaR R 1 - avR R 1) * at_ R -
      aiotaR0 R * (aa R 1 - av R 1) * at_ R + aiota00 R * (aaR R 2 - avR R 2) * at_ R -
      spa1 R * ag R)) (pSrcVec0 R 2 0) 5).1 0 = 0
    rw [p1AVal_sub_path, p1AVal_sub_zero R f (hm (hne _ rfl (by decide)) (hne _ rfl (by decide)))
        (hm (hne _ rfl (by decide)) (hne _ rfl (by decide))), zero_sub,
      p1AVal_sub_path, hm hspa1 (hne _ rfl (by decide)), sub_zero,
      p1AVal_add_path, htermR .iota00 rfl 2 (by decide), add_zero,
      p1AVal_sub_path, hiR0_t 1, sub_zero,
      p1AVal_add_path, htermR .iota01 rfl 1 (by decide), add_zero,
      p1AVal_add_path, p1AVal_neg_path, hiRX_t 0, neg_zero, zero_add, hiRY_t 2]
    simp only [Fin.val_two, show ¬ ((2 : ℕ) < 2) by decide, ↓reduceDIte,
      Pi.neg_apply, Prod.fst_neg]
    rw [singleV_apply_self]; exact neg_zero

/-- Case `i = 2` of Part Lam-N (`+tM1`). -/
private lemma twist_F_nLam_two (j : ℕ) (lam : Fin (2 + j) → R) (d : Fin (2 * (2 + j) + 1)) :
    (fSDR R 2 j).p 2 ((splitRest R 2 j).δ 1 ((nLam R 2 j lam, 0), 0)) ⟨rfl⟩ d =
      if h : 2 * j ≤ d.1 ∧ d.1 < 2 + 2 * j then
        finRevFunEquiv R (2 + j) lam ⟨d.1 - j, by omega⟩
      else 0 := by
  have hw : (w0SDR R 2 j).p 2 ((layerFSplitEquiv R 2 j 2
      ((splitRest R 2 j).δ 1 ((nLam R 2 j lam, 0), 0))).2.1) ⟨rfl⟩ =
      fun t _ ↦ (if t.1 = 2 * j then finRevFunEquiv R (2 + j) lam ⟨j, by omega⟩ else 0) +
        (if t.1 = 2 * j + 1 then finRevFunEquiv R (2 + j) lam ⟨j + 1, by omega⟩ else 0) := by
    obtain ⟨_, hiR0, hiRX, hiRY, _, hr7S⟩ := p1AVal_d_restN_non_rel6_zero R (nLam R 2 j lam)
    have hr6 := p1AVal_d_nLam_two_rel6S R j lam
    funext t r
    have hr0 : r = (0 : Fin (pSrcDim0 2)) := Fin.ext (by
      have h1 : r.1 < 1 := r.2
      have h2 : (0 : Fin (pSrcDim0 2)).1 = 0 := rfl
      omega)
    subst hr0
    match j, lam, t, hiR0, hiRX, hiRY, hr7S, hr6 with
    | 0, lam, t, _, _, _, hr7S, hr6 =>
      rw [w0SDR_p_δ_succ2_le2 R (by omega)]
      have hr6' : ∀ k : Fin 5, (p1AVal (p1VarD (restToP1Var R (0 + 2) 0 1 ((nLam R 2 0 lam, 0), 0)))
          (pA R (.rel6S k) rfl) (pSrcVec0 R (0 + 2) 0) 5).1 0 =
          if k.1 = 0 then finRevFunEquiv R 2 lam ⟨0, by omega⟩
          else if k.1 = 1 then finRevFunEquiv R 2 lam ⟨1, by omega⟩ else 0 := hr6
      have hr7S' : ∀ isX : Bool, p1AVal (p1VarD (restToP1Var R (0 + 2) 0 1 ((nLam R 2 0 lam, 0), 0)))
          (pA R (.rel7S isX) rfl) = 0 := hr7S
      simp only [hr6', hr7S', LinearMap.zero_apply, Pi.zero_apply, Prod.fst_zero]
      rcases t with ⟨t, ht⟩; interval_cases t <;> simp <;> rfl
    | 1, lam, t, _, _, _, hr7S, hr6 =>
      rw [w0SDR_p_δ_succ2_le2 R (by omega)]
      have hr6' : ∀ k : Fin 5, (p1AVal (p1VarD (restToP1Var R (0 + 2) 1 1 ((nLam R 2 1 lam, 0), 0)))
          (pA R (.rel6S k) rfl) (pSrcVec0 R (0 + 2) 0) 5).1 0 =
          if k.1 = 0 then finRevFunEquiv R 3 lam ⟨1, by omega⟩
          else if k.1 = 1 then finRevFunEquiv R 3 lam ⟨2, by omega⟩ else 0 := hr6
      have hr7S' : ∀ isX : Bool, p1AVal (p1VarD (restToP1Var R (0 + 2) 1 1 ((nLam R 2 1 lam, 0), 0)))
          (pA R (.rel7S isX) rfl) = 0 := hr7S
      simp only [hr6', hr7S', LinearMap.zero_apply, Pi.zero_apply, Prod.fst_zero]
      rcases t with ⟨t, ht⟩; interval_cases t <;> simp <;> rfl
    | 2, lam, t, _, _, _, hr7S, hr6 =>
      rw [w0SDR_p_δ_succ2_le2 R (by omega)]
      have hr6' : ∀ k : Fin 5, (p1AVal (p1VarD (restToP1Var R (0 + 2) 2 1 ((nLam R 2 2 lam, 0), 0)))
          (pA R (.rel6S k) rfl) (pSrcVec0 R (0 + 2) 0) 5).1 0 =
          if k.1 = 0 then finRevFunEquiv R 4 lam ⟨2, by omega⟩
          else if k.1 = 1 then finRevFunEquiv R 4 lam ⟨3, by omega⟩ else 0 := hr6
      have hr7S' : ∀ isX : Bool, p1AVal (p1VarD (restToP1Var R (0 + 2) 2 1 ((nLam R 2 2 lam, 0), 0)))
          (pA R (.rel7S isX) rfl) = 0 := hr7S
      simp only [hr6', hr7S', LinearMap.zero_apply, Pi.zero_apply, Prod.fst_zero]
      rcases t with ⟨t, ht⟩; interval_cases t <;> simp <;> rfl
    | n + 3, lam, t, hiR0, hiRX, hiRY, hr7S, hr6 =>
      rw [w0SDR_p_δ_succ2_ge3 R]; dsimp only
      have hr6' : ∀ k : Fin 5, (p1AVal (p1VarD (restToP1Var R (0 + 2) (n + 3) 1 ((nLam R 2 (n + 3) lam, 0), 0)))
          (pA R (.rel6S k) rfl) (pSrcVec0 R (0 + 2) 0) 5).1 0 =
          if k.1 = 0 then finRevFunEquiv R (2 + (n + 3)) lam ⟨n + 3, by omega⟩
          else if k.1 = 1 then finRevFunEquiv R (2 + (n + 3)) lam ⟨n + 3 + 1, by omega⟩ else 0 := hr6
      have hr7S' : ∀ isX : Bool, p1AVal (p1VarD (restToP1Var R (0 + 2) (n + 3) 1 ((nLam R 2 (n + 3) lam, 0), 0)))
          (pA R (.rel7S isX) rfl) = 0 := hr7S
      have hiR0' : p1AVal (p1VarD (restToP1Var R (0 + 2) (n + 3) 1 ((nLam R 2 (n + 3) lam, 0), 0))) (aiotaR0 R) = 0 := hiR0
      have hiRX' : p1AVal (p1VarD (restToP1Var R (0 + 2) (n + 3) 1 ((nLam R 2 (n + 3) lam, 0), 0))) (aiotaRX R) = 0 := hiRX
      have hiRY' : p1AVal (p1VarD (restToP1Var R (0 + 2) (n + 3) 1 ((nLam R 2 (n + 3) lam, 0), 0))) (aiotaRY R) = 0 := hiRY
      simp only [hr6', hr7S', hiR0', hiRX', hiRY', LinearMap.zero_apply, Pi.zero_apply,
        Prod.fst_zero, Prod.snd_zero]
      by_cases h1 : t.1 < n + 6
      · rw [dite_eq_left h1]
        have ha : ¬ (t.1 = 2 * (n + 3)) := by omega
        have hb : ¬ (t.1 = 2 * (n + 3) + 1) := by omega
        simp [ha, hb]
      · rw [dite_eq_right h1]
        by_cases h2 : t.1 = n + 6
        · rw [dite_eq_left h2]
          by_cases hn : n = 0
          · subst hn
            have ha : t.1 = 2 * (0 + 3) := by omega
            have hb : ¬ (t.1 = 2 * (0 + 3) + 1) := by omega
            rw [dite_eq_left rfl]
            simp only [hb, ↓reduceIte, ha, Fin.val_zero, zero_add, add_zero, sub_neg_eq_add, neg_zero]
            simp
          · have ha : ¬ (t.1 = 2 * (n + 3)) := by omega
            have hb : ¬ (t.1 = 2 * (n + 3) + 1) := by omega
            rw [dite_eq_right hn]
            simp [ha, hb]
        · rw [dite_eq_right h2]
          by_cases h3 : t.1 < 2 * n + 7
          · rw [dite_eq_left h3]
            by_cases hk : 2 * n + 6 - t.1 = 0
            · have ha : t.1 = 2 * (n + 3) := by omega
              have hb : ¬ (t.1 = 2 * (n + 3) + 1) := by omega
              rw [dite_eq_left hk]
              simp only [hb, ↓reduceIte, ha, Fin.val_zero, zero_sub, neg_neg, add_zero]
              simp
            · have ha : ¬ (t.1 = 2 * (n + 3)) := by omega
              have hb : ¬ (t.1 = 2 * (n + 3) + 1) := by omega
              rw [dite_eq_right hk]
              simp only [ha, hb, ↓reduceIte, sub_zero, add_zero]
              split_ifs <;> simp
          · rw [dite_eq_right h3]
            by_cases h4 : t.1 = 2 * n + 7
            · rw [dite_eq_left h4]
              have ha : ¬ (t.1 = 2 * (n + 3)) := by omega
              have hb : t.1 = 2 * (n + 3) + 1 := by omega
              simp only [ha, ↓reduceIte, zero_add]
              simp only [hb, ↓reduceIte, Fin.val_one, one_ne_zero]
              split_ifs <;> simp
            · rw [dite_eq_right h4]
              have ha : ¬ (t.1 = 2 * (n + 3)) := by omega
              have hb : ¬ (t.1 = 2 * (n + 3) + 1) := by omega
              simp only [ha, hb, ↓reduceIte, add_zero]
              by_cases h5 : t.1 = 2 * n + 8
              · rw [dite_eq_left h5]; simp
              · rw [dite_eq_right h5]
                by_cases h6 : t.1 = 2 * n + 9
                · rw [dite_eq_left h6]; simp
                · rw [dite_eq_right h6]; simp
  rw [fSDR_p_succ2, hw]
  dsimp only [step2InjProj, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Fin.sum_univ_one]
  simp only [Fin.val_cast, Fin.val_zero, mul_zero, Nat.zero_le, Nat.sub_zero, true_and]
  have hlt : d.1 < 2 * j + 3 + 2 := by omega
  simp only [hlt, ↓reduceDIte]
  by_cases h : 2 * j ≤ d.1 ∧ d.1 < 2 + 2 * j
  · rw [dite_eq_left h]
    have hcases : d.1 = 2 * j ∨ d.1 = 2 * j + 1 := by omega
    rcases hcases with hd | hd
    · simp only [hd, ↓reduceIte, show ¬ (2 * j = 2 * j + 1) by omega, add_zero]
      exact congrArg (finRevFunEquiv R (2 + j) lam) (Fin.ext (by dsimp only; omega))
    · simp only [hd, ↓reduceIte, show ¬ (2 * j + 1 = 2 * j) by omega, zero_add]
      exact congrArg (finRevFunEquiv R (2 + j) lam) (Fin.ext (by dsimp only; omega))
  · rw [dite_eq_right h]
    have h1 : d.1 ≠ 2 * j := by omega
    have h2 : d.1 ≠ 2 * j + 1 := by omega
    simp [h1, h2]

/-- Evaluation of `rel6S` for `nLam` at `i = m' + 3`. -/
private lemma p1AVal_d_nLam_succ3_rel6S (m' j : ℕ) (lam : Fin (m' + 3 + j) → R)
    (k : Fin 5) (r : Fin (m' + 2)) :
    (p1AVal (p1VarD (restToP1Var R (m' + 3) j 1 ((nLam R (m' + 3) j lam, 0), 0)))
      (pA R (.rel6S k) rfl) (pSrcVec0 R (m' + 3) r) 5).1 0 =
      let P := finRevFunEquiv R (m' + 3 + j) lam
      match k with
      | ⟨0, _⟩ => if h : 2 * r.1 < m' + 1 then P ⟨j + 2 * r.1, by omega⟩ else 0
      | ⟨1, _⟩ => (if h : 2 * r.1 + 1 < m' + 1 then P ⟨j + 2 * r.1 + 1, by omega⟩ else 0) +
                  (if 2 * r.1 = m' then P ⟨j + m' + 1, by omega⟩ else 0)
      | ⟨2, _⟩ => if 2 * r.1 + 1 = m' then -(P ⟨j + m' + 2, by omega⟩) else 0
      | ⟨3, _⟩ => 0
      | ⟨4, _⟩ => (if 2 * r.1 + 1 = m' then -(P ⟨j + m' + 1, by omega⟩) else 0) +
                  (if 2 * r.1 = m' then -(P ⟨j + m' + 2, by omega⟩) else 0) := by
  let f := restToP1Var R (m' + 3) j 1 ((nLam R (m' + 3) j lam, 0), 0)
  let P := finRevFunEquiv R (m' + 3 + j) lam
  have hV : p1VVal f = 0 := p1VVal_restN_zero R (nLam R (m' + 3) j lam)
  have hne : ∀ (l : P1Label) (hl0 : l.isPin = false), labelLayer l ≠ 1 →
      ∀ x, p1AVal f (pA R (withPin := false) l hl0) x = 0 :=
    fun l hl0 h ↦ p1AVal_restN_ne1_zero R (nLam R (m' + 3) j lam) l hl0 h
  have hm : ∀ {a b : pathAlgebra R (P1V false)},
      (∀ x, p1AVal f a x = 0) → (∀ x, p1AVal f b x = 0) → ∀ x, p1AVal f (a * b) x = 0 :=
    fun ha hb ↦ p1AVal_mul_zero_of_both R f ha hb
  obtain ⟨_, _, _, _, hspa0, hspa1, hspa2, _, _, _⟩ := p1AVal_restN_pa_pb_zero R (nLam R (m' + 3) j lam)
  have hav0 : ∀ (a : Fin 3) (x : (graphRaw R (m' + 3)).Carrier), p1AVal f (av R a) x = 0 := fun a x ↦ by
    change p1AVal (layerNToP1Var R (m' + 3) j 1 (nLam R (m' + 3) j lam)) (pA R (.abv 2 a) rfl) x = 0
    rw [p1AVal_layerNToP1Var_of_layer1 R (nLam R (m' + 3) j lam) ⟨.abv 2 a, rfl⟩ rfl]
    have hEq : nLam R (m' + 3) j lam ⟨⟨.abv 2 a, rfl⟩, rfl⟩ =
        ((layerNSplitEquiv R (m' + 3) j 1 (nLam R (m' + 3) j lam)).2).1 a := rfl
    rw [hEq, nLam_abv_eq, nAbvSDR_i_succ3_av_zero, Hom2.toLM_zero, LinearMap.zero_apply, map_zero]
  have hterm_av : ∀ (l1 : P1Label) (h1 : l1.isPin = false) (a : Fin 3), labelLayer l1 ≠ 1 →
      ∀ x, p1AVal f (pA R l1 h1 * (aa R a - av R a) * at_ R) x = 0 := fun l1 h1 a hl1 ↦
    hm (hm (hne l1 h1 hl1) (p1AVal_sub_zero R f (hne _ rfl (by simp [labelLayer])) (hav0 a))) (hne _ rfl (by decide))
  have hi00_act : ((graphRaw R (m' + 3)).action false (aiota00 R)).unop (pSrcVec0 R (m' + 3) r) =
      if h : 2 * r.1 < m' + 1 then singleV R (graphRaw R (m' + 3)) 2 (0, Pi.single ⟨2 * r.1, h⟩ 1) else 0 := by
    change ((graphRaw R (m' + 3)).action false (ofArrow (k := R) (Q := P1V false)
      (mkA (withPin := false) .iota00 rfl))).unop _ = _
    rw [(graphRaw R (m' + 3)).action_ofArrow]
    funext w; change (graphRaw R (m' + 3)).labelEnd .iota00 _ w = _
    by_cases hw : w = 2
    · subst hw; rw [(graphRaw R (m' + 3)).labelEnd_apply_self]
      by_cases hr : 2 * r.1 < m' + 1
      · simp only [hr, ↓reduceDIte]; rw [singleV_apply_self]
        refine Prod.ext (funext fun u ↦ ?_) (funext fun u ↦ ?_)
        · change (graphAct00 R (m' + 3) .iota00 rfl ((pSrcVec0 R (m' + 3) r 0).1)) u = 0; rfl
        · have hu : u.1 < m' + 1 := by change u.1 < graphDim1 (m' + 3) 2; exact u.2
          change (graphAct11 R (m' + 3) .iota00 rfl ((pSrcVec0 R (m' + 3) r 0).2)) u =
            Pi.single (M := fun _ : Fin (m' + 1) ↦ R) ⟨2 * r.1, hr⟩ (1 : R) u
          dsimp only [pSrcVec0]; rw [singleV_apply_self]
          dsimp only [graphAct11, mkLM, LinearMap.coe_mk, AddHom.coe_mk]
          simp only [Pi.single_apply, Fin.ext_iff]
          by_cases he : u.1 = 2 * r.1
          · have h1 : u.1 % 2 = 0 := by omega
            have h2 : u.1 / 2 = r.1 := by omega
            simp [he, h1, h2]
          · split_ifs with h1 h2 <;> first | rfl | omega
      · simp only [hr, ↓reduceDIte, Pi.zero_apply]
        refine Prod.ext (funext fun u ↦ rfl) (funext fun u ↦ ?_)
        have hu : u.1 < m' + 1 := by change u.1 < graphDim1 (m' + 3) 2; exact u.2
        change (graphAct11 R (m' + 3) .iota00 rfl ((pSrcVec0 R (m' + 3) r 0).2)) u = 0
        dsimp only [pSrcVec0]; rw [singleV_apply_self]
        dsimp only [graphAct11, mkLM, LinearMap.coe_mk, AddHom.coe_mk]
        simp only [Pi.single_apply, Fin.ext_iff]
        split_ifs with h1 h2 <;> first | rfl | omega
    · rw [(graphRaw R (m' + 3)).labelEnd_apply_ne hw]
      split_ifs <;> simp [singleV_apply_ne R _ hw]
  have hi01_act : ((graphRaw R (m' + 3)).action false (aiota01 R)).unop (pSrcVec0 R (m' + 3) r) =
      if h : 2 * r.1 + 1 < m' + 1 then singleV R (graphRaw R (m' + 3)) 2 (0, Pi.single ⟨2 * r.1 + 1, h⟩ 1) else 0 := by
    change ((graphRaw R (m' + 3)).action false (ofArrow (k := R) (Q := P1V false)
      (mkA (withPin := false) .iota01 rfl))).unop _ = _
    rw [(graphRaw R (m' + 3)).action_ofArrow]
    funext w; change (graphRaw R (m' + 3)).labelEnd .iota01 _ w = _
    by_cases hw : w = 2
    · subst hw; rw [(graphRaw R (m' + 3)).labelEnd_apply_self]
      by_cases hr : 2 * r.1 + 1 < m' + 1
      · simp only [hr, ↓reduceDIte]; rw [singleV_apply_self]
        refine Prod.ext (funext fun u ↦ rfl) (funext fun u ↦ ?_)
        have hu : u.1 < m' + 1 := by change u.1 < graphDim1 (m' + 3) 2; exact u.2
        change (graphAct11 R (m' + 3) .iota01 rfl ((pSrcVec0 R (m' + 3) r 0).2)) u =
          Pi.single (M := fun _ : Fin (m' + 1) ↦ R) ⟨2 * r.1 + 1, hr⟩ (1 : R) u
        dsimp only [pSrcVec0]; rw [singleV_apply_self]
        dsimp only [graphAct11, mkLM, LinearMap.coe_mk, AddHom.coe_mk]
        simp only [Pi.single_apply, Fin.ext_iff]
        by_cases he : u.1 = 2 * r.1 + 1
        · have h1 : u.1 % 2 = 1 := by omega
          have h2 : u.1 / 2 = r.1 := by omega
          simp only [h1, h2, he, ↓reduceIte, show (2 * r.1 + 1) % 2 = 1 by omega,
            show (2 * r.1 + 1) / 2 = r.1 by omega]
        · split_ifs with h1 h2 <;> first | rfl | omega
      · simp only [hr, ↓reduceDIte, Pi.zero_apply]
        refine Prod.ext (funext fun u ↦ rfl) (funext fun u ↦ ?_)
        have hu : u.1 < m' + 1 := by change u.1 < graphDim1 (m' + 3) 2; exact u.2
        change (graphAct11 R (m' + 3) .iota01 rfl ((pSrcVec0 R (m' + 3) r 0).2)) u = 0
        dsimp only [pSrcVec0]; rw [singleV_apply_self]
        dsimp only [graphAct11, mkLM, LinearMap.coe_mk, AddHom.coe_mk]
        simp only [Pi.single_apply, Fin.ext_iff]
        split_ifs with h1 h2 <;> first | rfl | omega
    · rw [(graphRaw R (m' + 3)).labelEnd_apply_ne hw]
      split_ifs <;> simp [singleV_apply_ne R _ hw]
  have havR_eval : ∀ (a : Fin 4) (u : Fin (m' + 1)),
      p1AVal f (avR R a) (singleV R (graphRaw R (m' + 3)) 2 (0, Pi.single u 1)) =
        singleV R (graphRaw R j) 4 (fun _ ↦
          match a with
          | ⟨0, _⟩ => P ⟨j + u.1, by omega⟩
          | ⟨1, _⟩ => if u.1 = m' then -(P ⟨j + m' + 1, by omega⟩) else 0
          | ⟨2, _⟩ => if u.1 = m' then -(P ⟨j + m' + 2, by omega⟩) else 0
          | ⟨3, _⟩ => 0, 0) := by
    intro a u
    change p1AVal (layerNToP1Var R (m' + 3) j 1 (nLam R (m' + 3) j lam)) (pA R (.abvR 2 a) rfl) _ = _
    rw [p1AVal_layerNToP1Var_of_layer1 R (nLam R (m' + 3) j lam) ⟨.abvR 2 a, rfl⟩ rfl]
    congr 1; refine Prod.ext (funext fun t ↦ ?_) (funext fun t ↦ t.elim0)
    fin_cases t
    have hEq : nLam R (m' + 3) j lam ⟨⟨.abvR 2 a, rfl⟩, rfl⟩ =
        ((layerNSplitEquiv R (m' + 3) j 1 (nLam R (m' + 3) j lam)).2).2 a := rfl
    rw [singleV_apply_self, hEq, nLam_abv_eq]
    change (((((nAbvSDR R (m' + 3) j).i 1 (fun _ d ↦ if h : d.1 < m' + 3 then P ⟨j + d.1, by omega⟩ else 0)).2 a).f10
      ⟨by norm_num⟩) (Pi.single u 1)) 0 = _
    rw [nAbvSDR_i_succ3_avR_eval]
    dsimp only [diagInjIncl, LinearMap.coe_mk, AddHom.coe_mk]
    fin_cases a
    · simp only [↓reduceIte, true_or, zero_add, neg_neg, Fin.val_cast, show u.1 < m' + 3 by omega, ↓reduceDIte]
    · simp only [one_ne_zero, ↓reduceIte, false_or]
      by_cases hu : u.1 = m'
      · simp only [hu, ↓reduceIte, Fin.val_cast, show 1 + m' < m' + 3 by omega, ↓reduceDIte]
        congr 2; apply Fin.ext; dsimp only; omega
      · simp [hu]
    · simp only [OfNat.ofNat_ne_zero, ↓reduceIte, false_or]
      by_cases hu : u.1 = m'
      · simp only [hu, ↓reduceIte, Fin.val_cast, show 2 + m' < m' + 3 by omega, ↓reduceDIte]
        congr 2; apply Fin.ext; dsimp only; omega
      · simp [hu]
    · simp only [OfNat.ofNat_ne_zero, ↓reduceIte, false_or]
      by_cases hu : u.1 = m'
      · simp only [hu, ↓reduceIte, Fin.val_cast, show ¬ (3 + m' < m' + 3) by omega, ↓reduceDIte, neg_zero]
      · simp [hu]
  have h00_term : ∀ a : Fin 4,
      (p1AVal f (aiota00 R * (aaR R a - avR R a) * at_ R) (pSrcVec0 R (m' + 3) r) 5).1 0 =
        match a with
        | ⟨0, _⟩ => if h : 2 * r.1 < m' + 1 then -(P ⟨j + 2 * r.1, by omega⟩) else 0
        | ⟨1, _⟩ => if 2 * r.1 = m' then P ⟨j + m' + 1, by omega⟩ else 0
        | ⟨2, _⟩ => if 2 * r.1 = m' then P ⟨j + m' + 2, by omega⟩ else 0
        | ⟨3, _⟩ => 0 := fun a ↦ by
    rw [p1AVal_mul_left_only R f _ (at_ R) (hne _ rfl (by decide)),
      p1AVal_mul_right_only R f (aiota00 R) _ (hne _ rfl (by decide)),
      hi00_act]
    by_cases hr : 2 * r.1 < m' + 1
    · simp only [hr, ↓reduceDIte]
      rw [p1AVal_sub_path, hne (.abvR 0 a) rfl (by simp [labelLayer]), zero_sub, map_neg, havR_eval a ⟨2 * r.1, hr⟩,
        graphRaw_t_on_4, Pi.neg_apply, Prod.fst_neg, singleV_apply_self]
      fin_cases a <;> (dsimp only; try split_ifs) <;> simp [hr]
    · simp only [hr, ↓reduceDIte, map_zero, Pi.zero_apply, Prod.fst_zero]
      have hne' : ¬ (2 * r.1 = m') := by omega
      fin_cases a <;> simp [hne']
  have h01_term : ∀ a : Fin 4,
      (p1AVal f (aiota01 R * (aaR R a - avR R a) * at_ R) (pSrcVec0 R (m' + 3) r) 5).1 0 =
        match a with
        | ⟨0, _⟩ => if h : 2 * r.1 + 1 < m' + 1 then -(P ⟨j + 2 * r.1 + 1, by omega⟩) else 0
        | ⟨1, _⟩ => if 2 * r.1 + 1 = m' then P ⟨j + m' + 1, by omega⟩ else 0
        | ⟨2, _⟩ => if 2 * r.1 + 1 = m' then P ⟨j + m' + 2, by omega⟩ else 0
        | ⟨3, _⟩ => 0 := fun a ↦ by
    rw [p1AVal_mul_left_only R f _ (at_ R) (hne _ rfl (by decide)),
      p1AVal_mul_right_only R f (aiota01 R) _ (hne _ rfl (by decide)),
      hi01_act]
    by_cases hr : 2 * r.1 + 1 < m' + 1
    · simp only [hr, ↓reduceDIte]
      rw [p1AVal_sub_path, hne (.abvR 0 a) rfl (by simp [labelLayer]), zero_sub, map_neg, havR_eval a ⟨2 * r.1 + 1, hr⟩,
        graphRaw_t_on_4, Pi.neg_apply, Prod.fst_neg, singleV_apply_self]
      fin_cases a
      · dsimp only; simp only [Pi.neg_apply]; exact congrArg (fun x ↦ -(P x)) (Fin.ext (by dsimp only; omega))
      · simp only [Pi.neg_apply]; split_ifs <;> simp
      · simp only [Pi.neg_apply]; split_ifs <;> simp
      · simp
    · simp only [hr, ↓reduceDIte, map_zero, Pi.zero_apply, Prod.fst_zero]
      have hne' : ¬ (2 * r.1 + 1 = m') := by omega
      fin_cases a <;> simp [hne']
  have hgs : DifferentialGraded.gradedSign R 1 = (-1 : R) := by simp [DifferentialGraded.gradedSign]
  have hneg1 : ((1 : ℤ).negOnePow : ℤˣ) = -1 := by decide
  rw [p1AVal_d f (pA R (.rel6S k) rfl) (pSrcVec0_mem_deg1 R (m' + 1) r), hV]
  simp only [LinearMap.zero_apply, map_zero, sub_self, zero_add, hgs, hneg1, Units.neg_smul,
    one_smul, neg_one_smul, neg_neg]
  change (p1AVal f (liftDerivation R (p1DiagDeg (withPin := false)) (p1DiagBoundary R)
    (ofArrow (k := R) (Q := P1V false) (mkA (withPin := false) (.rel6S k) rfl))) (pSrcVec0 R (m' + 3) r) 5).1 0 = _
  rw [liftDerivation_ofArrow R _ _ (p1DiagBoundary_right R)]
  fin_cases k
  · change (p1AVal f (yP R * ar6 R 0 - (-(aiotaRY R * (aa R 0 - av R 0) * at_ R) +
      aiota00 R * (aaR R 0 - avR R 0) * at_ R - spa0 R * ag R)) (pSrcVec0 R (m' + 3) r) 5).1 0 = _
    rw [p1AVal_sub_path, hm (hne _ rfl (by decide)) (hne _ rfl (by decide)), zero_sub,
      p1AVal_sub_path, hm hspa0 (hne _ rfl (by decide)), sub_zero,
      p1AVal_add_path, p1AVal_neg_zero R f (hterm_av .iotaRY rfl 0 (by decide)), zero_add,
      Pi.neg_apply, Prod.fst_neg, Pi.neg_apply, h00_term 0]
    dsimp only [P]; split_ifs <;> simp
  · change (p1AVal f (yP R * ar6 R 1 - (-(aiotaRY R * (aa R 1 - av R 1) * at_ R) -
      aiota00 R * (aaR R 1 - avR R 1) * at_ R + aiotaR0 R * (aa R 0 - av R 0) * at_ R +
      aiota01 R * (aaR R 0 - avR R 0) * at_ R + aMR R false * ag R)) (pSrcVec0 R (m' + 3) r) 5).1 0 = _
    rw [p1AVal_sub_path, hm (hne _ rfl (by decide)) (hne _ rfl (by decide)), zero_sub,
      p1AVal_add_path, hm (hne _ rfl (by decide)) (hne _ rfl (by decide)), add_zero,
      p1AVal_add_path, p1AVal_add_path, hterm_av .iotaR0 rfl 0 (by decide), add_zero,
      p1AVal_sub_path, p1AVal_neg_zero R f (hterm_av .iotaRY rfl 1 (by decide)), zero_sub]
    change -(-(p1AVal f (aiota00 R * (aaR R 1 - avR R 1) * at_ R) (pSrcVec0 R (m' + 3) r) 5).1 0 +
      (p1AVal f (aiota01 R * (aaR R 0 - avR R 0) * at_ R) (pSrcVec0 R (m' + 3) r) 5).1 0) = _
    rw [h00_term 1, h01_term 0]; dsimp only; split_ifs <;> ring
  · change (p1AVal f (xP R * ar6 R 1 - (-(aiotaRX R * (aa R 1 - av R 1) * at_ R) +
      aiota01 R * (aaR R 2 - avR R 2) * at_ R - aiotaR0 R * (aa R 2 - av R 2) * at_ R +
      aiota00 R * (aaR R 3 - avR R 3) * at_ R + aMR R true * ag R)) (pSrcVec0 R (m' + 3) r) 5).1 0 = _
    rw [p1AVal_sub_path, hm (hne _ rfl (by decide)) (hne _ rfl (by decide)), zero_sub,
      p1AVal_add_path, hm (hne _ rfl (by decide)) (hne _ rfl (by decide)), add_zero,
      p1AVal_add_path, p1AVal_sub_path, hterm_av .iotaR0 rfl 2 (by decide), sub_zero,
      p1AVal_add_path, p1AVal_neg_zero R f (hterm_av .iotaRX rfl 1 (by decide)), zero_add]
    change -((p1AVal f (aiota01 R * (aaR R 2 - avR R 2) * at_ R) (pSrcVec0 R (m' + 3) r) 5).1 0 +
      (p1AVal f (aiota00 R * (aaR R 3 - avR R 3) * at_ R) (pSrcVec0 R (m' + 3) r) 5).1 0) = _
    rw [h01_term 2, h00_term 3]; dsimp only; split_ifs <;> ring
  · change (p1AVal f (xP R * ar6 R 2 - (-(aiotaRX R * (aa R 2 - av R 2) * at_ R) +
      aiota01 R * (aaR R 3 - avR R 3) * at_ R - spa2 R * ag R)) (pSrcVec0 R (m' + 3) r) 5).1 0 = _
    rw [p1AVal_sub_path, hm (hne _ rfl (by decide)) (hne _ rfl (by decide)), zero_sub,
      p1AVal_sub_path, hm hspa2 (hne _ rfl (by decide)), sub_zero,
      p1AVal_add_path, p1AVal_neg_zero R f (hterm_av .iotaRX rfl 2 (by decide)), zero_add,
      Pi.neg_apply, Prod.fst_neg, Pi.neg_apply, h01_term 3]; simp
  · change (p1AVal f (xP R * ar6 R 0 - yP R * ar6 R 2 - (-(aiotaRX R * (aa R 0 - av R 0) * at_ R) +
      aiotaRY R * (aa R 2 - av R 2) * at_ R + aiota01 R * (aaR R 1 - avR R 1) * at_ R -
      aiotaR0 R * (aa R 1 - av R 1) * at_ R + aiota00 R * (aaR R 2 - avR R 2) * at_ R -
      spa1 R * ag R)) (pSrcVec0 R (m' + 3) r) 5).1 0 = _
    rw [p1AVal_sub_path, p1AVal_sub_zero R f (hm (hne _ rfl (by decide)) (hne _ rfl (by decide)))
        (hm (hne _ rfl (by decide)) (hne _ rfl (by decide))), zero_sub,
      p1AVal_sub_path, hm hspa1 (hne _ rfl (by decide)), sub_zero,
      p1AVal_add_path, p1AVal_sub_path, hterm_av .iotaR0 rfl 1 (by decide), sub_zero,
      p1AVal_add_path, p1AVal_add_zero R f (p1AVal_neg_zero R f (hterm_av .iotaRX rfl 0 (by decide)))
        (hterm_av .iotaRY rfl 2 (by decide)), zero_add]
    change -((p1AVal f (aiota01 R * (aaR R 1 - avR R 1) * at_ R) (pSrcVec0 R (m' + 3) r) 5).1 0 +
      (p1AVal f (aiota00 R * (aaR R 2 - avR R 2) * at_ R) (pSrcVec0 R (m' + 3) r) 5).1 0) = _
    rw [h01_term 1, h00_term 2]; dsimp only; split_ifs <;> ring

/-- `w0SDR.p 2` evaluation of `((nLam, 0), 0)` for `i = m' + 3`. -/
private lemma w0SDR_p_δ_nLam_succ3 (m' j : ℕ) (lam : Fin (m' + 3 + j) → R)
    (t : Fin (2 * j + 5)) (r : Fin (m' + 2)) :
    (w0SDR R (m' + 3) j).p 2 ((layerFSplitEquiv R (m' + 3) j 2
      ((splitRest R (m' + 3) j).δ 1 ((nLam R (m' + 3) j lam, 0), 0))).2.1) ⟨rfl⟩ t r =
      let P := finRevFunEquiv R (m' + 3 + j) lam
      (if h : t.1 = 2 * j ∧ 2 * r.1 < m' + 1 then P ⟨j + 2 * r.1, by omega⟩ else 0) +
      (if h : t.1 = 2 * j + 1 ∧ 2 * r.1 + 1 < m' + 1 then P ⟨j + 2 * r.1 + 1, by omega⟩ else 0) +
      (if t.1 = 2 * j + 1 ∧ 2 * r.1 = m' then P ⟨j + m' + 1, by omega⟩ else 0) +
      (if t.1 = 2 * j + 2 ∧ 2 * r.1 + 1 = m' then P ⟨j + m' + 1, by omega⟩ else 0) +
      (if t.1 = 2 * j + 2 ∧ 2 * r.1 = m' then P ⟨j + m' + 2, by omega⟩ else 0) +
      (if t.1 = 2 * j + 3 ∧ 2 * r.1 + 1 = m' then P ⟨j + m' + 2, by omega⟩ else 0) := by
  obtain ⟨_, hiR0, hiRX, hiRY, _, hr7S⟩ := p1AVal_d_restN_non_rel6_zero R (nLam R (m' + 3) j lam)
  have hr6 := p1AVal_d_nLam_succ3_rel6S R m' j lam
  match j with
  | 0 =>
    rw [w0SDR_p_δ_succ2_le2 R (by omega)]
    simp only [hr6, hr7S, LinearMap.zero_apply, Pi.zero_apply, Prod.fst_zero]
    rcases t with ⟨t, ht⟩; interval_cases t <;> simp <;> split_ifs <;> ring
  | 1 =>
    rw [w0SDR_p_δ_succ2_le2 R (by omega)]
    simp only [hr6, hr7S, LinearMap.zero_apply, Pi.zero_apply, Prod.fst_zero]
    rcases t with ⟨t, ht⟩; interval_cases t <;> simp <;> split_ifs <;> ring
  | 2 =>
    rw [w0SDR_p_δ_succ2_le2 R (by omega)]
    simp only [hr6, hr7S, LinearMap.zero_apply, Pi.zero_apply, Prod.fst_zero]
    rcases t with ⟨t, ht⟩; interval_cases t <;> simp <;> split_ifs <;> ring
  | n + 3 =>
    rw [w0SDR_p_δ_succ2_ge3 R]; dsimp only
    simp only [hr6, hr7S, hiR0, hiRX, hiRY, LinearMap.zero_apply, Pi.zero_apply,
      Prod.fst_zero, Prod.snd_zero]
    by_cases h1 : t.1 < n + 6
    · rw [dite_eq_left h1]
      have ha : ¬ (t.1 = 2 * (n + 3) ∧ 2 * r.1 < m' + 1) := by omega
      have hb : ¬ (t.1 = 2 * (n + 3) + 1 ∧ 2 * r.1 + 1 < m' + 1) := by omega
      have hc : ¬ (t.1 = 2 * (n + 3) + 1 ∧ 2 * r.1 = m') := by omega
      have hd : ¬ (t.1 = 2 * (n + 3) + 2 ∧ 2 * r.1 + 1 = m') := by omega
      have he : ¬ (t.1 = 2 * (n + 3) + 2 ∧ 2 * r.1 = m') := by omega
      have hf : ¬ (t.1 = 2 * (n + 3) + 3 ∧ 2 * r.1 + 1 = m') := by omega
      rw [dite_eq_right ha, dite_eq_right hb]
      simp only [hc, hd, he, hf, ↓reduceIte, add_zero, neg_zero, sub_zero]
      simp
    · rw [dite_eq_right h1]
      by_cases h2 : t.1 = n + 6
      · rw [dite_eq_left h2]
        by_cases hn : n = 0
        · subst hn
          have hb : ¬ (t.1 = 2 * (0 + 3) + 1 ∧ 2 * r.1 + 1 < m' + 1) := by omega
          have hc : ¬ (t.1 = 2 * (0 + 3) + 1 ∧ 2 * r.1 = m') := by omega
          have hd : ¬ (t.1 = 2 * (0 + 3) + 2 ∧ 2 * r.1 + 1 = m') := by omega
          have he : ¬ (t.1 = 2 * (0 + 3) + 2 ∧ 2 * r.1 = m') := by omega
          have hf : ¬ (t.1 = 2 * (0 + 3) + 3 ∧ 2 * r.1 + 1 = m') := by omega
          rw [dite_eq_left rfl, dite_eq_right hb]
          simp only [hc, hd, he, hf, ↓reduceIte, zero_add, add_zero, neg_zero, sub_neg_eq_add]
          by_cases hr : 2 * r.1 < m' + 1
          · have ha : t.1 = 2 * (0 + 3) ∧ 2 * r.1 < m' + 1 := ⟨by omega, hr⟩
            rw [dite_eq_left hr, dite_eq_left ha]
          · have ha : ¬ (t.1 = 2 * (0 + 3) ∧ 2 * r.1 < m' + 1) := fun h ↦ hr h.2
            rw [dite_eq_right hr, dite_eq_right ha]
        · have ha : ¬ (t.1 = 2 * (n + 3) ∧ 2 * r.1 < m' + 1) := by omega
          have hb : ¬ (t.1 = 2 * (n + 3) + 1 ∧ 2 * r.1 + 1 < m' + 1) := by omega
          have hc : ¬ (t.1 = 2 * (n + 3) + 1 ∧ 2 * r.1 = m') := by omega
          have hd : ¬ (t.1 = 2 * (n + 3) + 2 ∧ 2 * r.1 + 1 = m') := by omega
          have he : ¬ (t.1 = 2 * (n + 3) + 2 ∧ 2 * r.1 = m') := by omega
          have hf : ¬ (t.1 = 2 * (n + 3) + 3 ∧ 2 * r.1 + 1 = m') := by omega
          rw [dite_eq_right hn, dite_eq_right ha, dite_eq_right hb]
          simp only [hc, hd, he, hf, ↓reduceIte, add_zero, neg_zero, sub_zero]
      · rw [dite_eq_right h2]
        by_cases h3 : t.1 < 2 * n + 7
        · rw [dite_eq_left h3]
          have hb : ¬ (t.1 = 2 * (n + 3) + 1 ∧ 2 * r.1 + 1 < m' + 1) := by omega
          have hc : ¬ (t.1 = 2 * (n + 3) + 1 ∧ 2 * r.1 = m') := by omega
          have hd : ¬ (t.1 = 2 * (n + 3) + 2 ∧ 2 * r.1 + 1 = m') := by omega
          have he : ¬ (t.1 = 2 * (n + 3) + 2 ∧ 2 * r.1 = m') := by omega
          have hf : ¬ (t.1 = 2 * (n + 3) + 3 ∧ 2 * r.1 + 1 = m') := by omega
          rw [dite_eq_right hb]
          simp only [hc, hd, he, hf, ↓reduceIte, add_zero]
          by_cases hk : 2 * n + 6 - t.1 = 0
          · rw [dite_eq_left hk]
            by_cases hr : 2 * r.1 < m' + 1
            · have ha : t.1 = 2 * (n + 3) ∧ 2 * r.1 < m' + 1 := ⟨by omega, hr⟩
              rw [dite_eq_left hr, dite_eq_left ha]; split_ifs <;> ring
            · have ha : ¬ (t.1 = 2 * (n + 3) ∧ 2 * r.1 < m' + 1) := fun h ↦ hr h.2
              rw [dite_eq_right hr, dite_eq_right ha]; split_ifs <;> ring
          · have ha : ¬ (t.1 = 2 * (n + 3) ∧ 2 * r.1 < m' + 1) := by omega
            rw [dite_eq_right hk, dite_eq_right ha]; split_ifs <;> ring
        · rw [dite_eq_right h3]
          by_cases h4 : t.1 = 2 * n + 7
          · rw [dite_eq_left h4]
            have ha : ¬ (t.1 = 2 * (n + 3) ∧ 2 * r.1 < m' + 1) := by omega
            have hd : ¬ (t.1 = 2 * (n + 3) + 2 ∧ 2 * r.1 + 1 = m') := by omega
            have he : ¬ (t.1 = 2 * (n + 3) + 2 ∧ 2 * r.1 = m') := by omega
            have hf : ¬ (t.1 = 2 * (n + 3) + 3 ∧ 2 * r.1 + 1 = m') := by omega
            have ht : t.1 = 2 * (n + 3) + 1 := by omega
            rw [dite_eq_right ha, ite_eq_right hd, ite_eq_right he, ite_eq_right hf]
            simp only [ht, true_and, ↓reduceIte, zero_add, add_zero]
            split_ifs <;> ring
          · rw [dite_eq_right h4]
            by_cases h5 : t.1 = 2 * n + 8
            · rw [dite_eq_left h5]
              have ha : ¬ (t.1 = 2 * (n + 3) ∧ 2 * r.1 < m' + 1) := by omega
              have hb : ¬ (t.1 = 2 * (n + 3) + 1 ∧ 2 * r.1 + 1 < m' + 1) := by omega
              have hc : ¬ (t.1 = 2 * (n + 3) + 1 ∧ 2 * r.1 = m') := by omega
              have hf : ¬ (t.1 = 2 * (n + 3) + 3 ∧ 2 * r.1 + 1 = m') := by omega
              have ht : t.1 = 2 * (n + 3) + 2 := by omega
              rw [dite_eq_right ha, dite_eq_right hb, ite_eq_right hc, ite_eq_right hf]
              simp only [ht, true_and, ↓reduceIte, zero_add, add_zero]
              split_ifs <;> ring
            · rw [dite_eq_right h5]
              by_cases h6 : t.1 = 2 * n + 9
              · rw [dite_eq_left h6]
                have ha : ¬ (t.1 = 2 * (n + 3) ∧ 2 * r.1 < m' + 1) := by omega
                have hb : ¬ (t.1 = 2 * (n + 3) + 1 ∧ 2 * r.1 + 1 < m' + 1) := by omega
                have hc : ¬ (t.1 = 2 * (n + 3) + 1 ∧ 2 * r.1 = m') := by omega
                have hd : ¬ (t.1 = 2 * (n + 3) + 2 ∧ 2 * r.1 + 1 = m') := by omega
                have he : ¬ (t.1 = 2 * (n + 3) + 2 ∧ 2 * r.1 = m') := by omega
                have ht : t.1 = 2 * (n + 3) + 3 := by omega
                rw [dite_eq_right ha, dite_eq_right hb, ite_eq_right hc, ite_eq_right hd, ite_eq_right he]
                simp only [ht, true_and, ↓reduceIte, zero_add, add_zero]
                split_ifs <;> ring
              · rw [dite_eq_right h6]
                have ha : ¬ (t.1 = 2 * (n + 3) ∧ 2 * r.1 < m' + 1) := by omega
                have hb : ¬ (t.1 = 2 * (n + 3) + 1 ∧ 2 * r.1 + 1 < m' + 1) := by omega
                have hc : ¬ (t.1 = 2 * (n + 3) + 1 ∧ 2 * r.1 = m') := by omega
                have hd : ¬ (t.1 = 2 * (n + 3) + 2 ∧ 2 * r.1 + 1 = m') := by omega
                have he : ¬ (t.1 = 2 * (n + 3) + 2 ∧ 2 * r.1 = m') := by omega
                have hf : ¬ (t.1 = 2 * (n + 3) + 3 ∧ 2 * r.1 + 1 = m') := by omega
                rw [dite_eq_right ha, dite_eq_right hb]
                simp only [hc, hd, he, hf, ↓reduceIte, add_zero, neg_zero]

/-- Case `i = m' + 3` of Part Lam-N (`+tM1`). -/
private lemma twist_F_nLam_succ3 (m' j : ℕ) (lam : Fin (m' + 3 + j) → R)
    (d : Fin (2 * (m' + 3 + j) + 1)) :
    (fSDR R (m' + 3) j).p 2 ((splitRest R (m' + 3) j).δ 1 ((nLam R (m' + 3) j lam, 0), 0)) ⟨rfl⟩ d =
      if h : 2 * j ≤ d.1 ∧ d.1 < (m' + 3) + 2 * j then
        finRevFunEquiv R (m' + 3 + j) lam ⟨d.1 - j, by omega⟩
      else 0 := by
  let P := finRevFunEquiv R (m' + 3 + j) lam
  rw [fSDR_p_succ2]
  have hw : (w0SDR R (m' + 3) j).p 2 ((layerFSplitEquiv R (m' + 3) j 2
      ((splitRest R (m' + 3) j).δ 1 ((nLam R (m' + 3) j lam, 0), 0))).2.1) ⟨rfl⟩ =
      fun (t : Fin (2 * j + 5)) (r : Fin (m' + 2)) ↦
        (if h : t.1 = 2 * j ∧ 2 * r.1 < m' + 1 then P ⟨j + 2 * r.1, by omega⟩ else 0) +
        (if h : t.1 = 2 * j + 1 ∧ 2 * r.1 + 1 < m' + 1 then P ⟨j + 2 * r.1 + 1, by omega⟩ else 0) +
        (if t.1 = 2 * j + 1 ∧ 2 * r.1 = m' then P ⟨j + m' + 1, by omega⟩ else 0) +
        (if t.1 = 2 * j + 2 ∧ 2 * r.1 + 1 = m' then P ⟨j + m' + 1, by omega⟩ else 0) +
        (if t.1 = 2 * j + 2 ∧ 2 * r.1 = m' then P ⟨j + m' + 2, by omega⟩ else 0) +
        (if t.1 = 2 * j + 3 ∧ 2 * r.1 + 1 = m' then P ⟨j + m' + 2, by omega⟩ else 0) :=
    funext fun t ↦ funext fun r ↦ w0SDR_p_δ_nLam_succ3 R m' j lam t r
  rw [hw]
  dsimp only [step2InjProj, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [Fin.val_cast]
  by_cases hd : 2 * j ≤ d.1 ∧ d.1 < m' + 3 + 2 * j
  · rw [dite_eq_left hd]
    have hcases : (d.1 - 2 * j < m' + 1) ∨ (d.1 - 2 * j = m' + 1) ∨ (d.1 - 2 * j = m' + 2) := by omega
    rcases hcases with hk | hk | hk
    · let r0 : Fin (m' + 2) := ⟨(d.1 - 2 * j) / 2, by omega⟩
      rw [Finset.sum_eq_single r0]
      · have hle : 2 * r0.1 ≤ d.1 ∧ d.1 - 2 * r0.1 < 2 * j + 3 + 2 := by dsimp [r0]; omega
        rw [dite_eq_left hle]
        by_cases hp : (d.1 - 2 * j) % 2 = 0
        · have h1 : d.1 - 2 * r0.1 = 2 * j ∧ 2 * r0.1 < m' + 1 := by dsimp [r0]; omega
          have h2 : ¬ (d.1 - 2 * r0.1 = 2 * j + 1 ∧ 2 * r0.1 + 1 < m' + 1) := by dsimp [r0]; omega
          have h3 : ¬ (d.1 - 2 * r0.1 = 2 * j + 1 ∧ 2 * r0.1 = m') := by dsimp [r0]; omega
          have h4 : ¬ (d.1 - 2 * r0.1 = 2 * j + 2 ∧ 2 * r0.1 + 1 = m') := by dsimp [r0]; omega
          have h5 : ¬ (d.1 - 2 * r0.1 = 2 * j + 2 ∧ 2 * r0.1 = m') := by dsimp [r0]; omega
          have h6 : ¬ (d.1 - 2 * r0.1 = 2 * j + 3 ∧ 2 * r0.1 + 1 = m') := by dsimp [r0]; omega
          rw [dite_eq_left h1, dite_eq_right h2]
          simp only [h3, h4, h5, h6, ↓reduceIte, add_zero]
          congr 1; apply Fin.ext; dsimp [r0]; omega
        · have h1 : ¬ (d.1 - 2 * r0.1 = 2 * j ∧ 2 * r0.1 < m' + 1) := by dsimp [r0]; omega
          have h2 : d.1 - 2 * r0.1 = 2 * j + 1 ∧ 2 * r0.1 + 1 < m' + 1 := by dsimp [r0]; omega
          have h3 : ¬ (d.1 - 2 * r0.1 = 2 * j + 1 ∧ 2 * r0.1 = m') := by dsimp [r0]; omega
          have h4 : ¬ (d.1 - 2 * r0.1 = 2 * j + 2 ∧ 2 * r0.1 + 1 = m') := by dsimp [r0]; omega
          have h5 : ¬ (d.1 - 2 * r0.1 = 2 * j + 2 ∧ 2 * r0.1 = m') := by dsimp [r0]; omega
          have h6 : ¬ (d.1 - 2 * r0.1 = 2 * j + 3 ∧ 2 * r0.1 + 1 = m') := by dsimp [r0]; omega
          rw [dite_eq_right h1, dite_eq_left h2]
          simp only [h3, h4, h5, h6, ↓reduceIte, zero_add, add_zero]
          congr 1; apply Fin.ext; dsimp [r0]; omega
      · intro r _ hr
        by_cases hcond : 2 * r.1 ≤ d.1 ∧ d.1 - 2 * r.1 < 2 * j + 3 + 2
        · rw [dite_eq_left hcond]
          have hne : r.1 ≠ (d.1 - 2 * j) / 2 := fun h' ↦ hr (Fin.ext h')
          have h1 : ¬ (d.1 - 2 * r.1 = 2 * j ∧ 2 * r.1 < m' + 1) := by omega
          have h2 : ¬ (d.1 - 2 * r.1 = 2 * j + 1 ∧ 2 * r.1 + 1 < m' + 1) := by omega
          have h3 : ¬ (d.1 - 2 * r.1 = 2 * j + 1 ∧ 2 * r.1 = m') := by omega
          have h4 : ¬ (d.1 - 2 * r.1 = 2 * j + 2 ∧ 2 * r.1 + 1 = m') := by omega
          have h5 : ¬ (d.1 - 2 * r.1 = 2 * j + 2 ∧ 2 * r.1 = m') := by omega
          have h6 : ¬ (d.1 - 2 * r.1 = 2 * j + 3 ∧ 2 * r.1 + 1 = m') := by omega
          rw [dite_eq_right h1, dite_eq_right h2]
          simp only [h3, h4, h5, h6, ↓reduceIte, add_zero]
        · rw [dite_eq_right hcond]
      · intro ha; exact absurd (Finset.mem_univ _) ha
    · let r0 : Fin (m' + 2) := ⟨m' / 2, by omega⟩
      rw [Finset.sum_eq_single r0]
      · have hle : 2 * r0.1 ≤ d.1 ∧ d.1 - 2 * r0.1 < 2 * j + 3 + 2 := by dsimp [r0]; omega
        rw [dite_eq_left hle]
        by_cases hp : m' % 2 = 0
        · have h1 : ¬ (d.1 - 2 * r0.1 = 2 * j ∧ 2 * r0.1 < m' + 1) := by dsimp [r0]; omega
          have h2 : ¬ (d.1 - 2 * r0.1 = 2 * j + 1 ∧ 2 * r0.1 + 1 < m' + 1) := by dsimp [r0]; omega
          have h3 : d.1 - 2 * r0.1 = 2 * j + 1 ∧ 2 * r0.1 = m' := by dsimp [r0]; omega
          have h4 : ¬ (d.1 - 2 * r0.1 = 2 * j + 2 ∧ 2 * r0.1 + 1 = m') := by dsimp [r0]; omega
          have h5 : ¬ (d.1 - 2 * r0.1 = 2 * j + 2 ∧ 2 * r0.1 = m') := by dsimp [r0]; omega
          have h6 : ¬ (d.1 - 2 * r0.1 = 2 * j + 3 ∧ 2 * r0.1 + 1 = m') := by dsimp [r0]; omega
          rw [dite_eq_right h1, dite_eq_right h2, ite_eq_left h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6]
          simp only [zero_add, add_zero]
          exact congrArg (finRevFunEquiv R (m' + 3 + j) lam) (Fin.ext (by dsimp only; omega))
        · have h1 : ¬ (d.1 - 2 * r0.1 = 2 * j ∧ 2 * r0.1 < m' + 1) := by dsimp [r0]; omega
          have h2 : ¬ (d.1 - 2 * r0.1 = 2 * j + 1 ∧ 2 * r0.1 + 1 < m' + 1) := by dsimp [r0]; omega
          have h3 : ¬ (d.1 - 2 * r0.1 = 2 * j + 1 ∧ 2 * r0.1 = m') := by dsimp [r0]; omega
          have h4 : d.1 - 2 * r0.1 = 2 * j + 2 ∧ 2 * r0.1 + 1 = m' := by dsimp [r0]; omega
          have h5 : ¬ (d.1 - 2 * r0.1 = 2 * j + 2 ∧ 2 * r0.1 = m') := by dsimp [r0]; omega
          have h6 : ¬ (d.1 - 2 * r0.1 = 2 * j + 3 ∧ 2 * r0.1 + 1 = m') := by dsimp [r0]; omega
          rw [dite_eq_right h1, dite_eq_right h2, ite_eq_right h3, ite_eq_left h4, ite_eq_right h5, ite_eq_right h6]
          simp only [zero_add, add_zero]
          exact congrArg (finRevFunEquiv R (m' + 3 + j) lam) (Fin.ext (by dsimp only; omega))
      · intro r _ hr
        by_cases hcond : 2 * r.1 ≤ d.1 ∧ d.1 - 2 * r.1 < 2 * j + 3 + 2
        · rw [dite_eq_left hcond]
          have hne : r.1 ≠ m' / 2 := fun h' ↦ hr (Fin.ext h')
          have h1 : ¬ (d.1 - 2 * r.1 = 2 * j ∧ 2 * r.1 < m' + 1) := by omega
          have h2 : ¬ (d.1 - 2 * r.1 = 2 * j + 1 ∧ 2 * r.1 + 1 < m' + 1) := by omega
          have h3 : ¬ (d.1 - 2 * r.1 = 2 * j + 1 ∧ 2 * r.1 = m') := by omega
          have h4 : ¬ (d.1 - 2 * r.1 = 2 * j + 2 ∧ 2 * r.1 + 1 = m') := by omega
          have h5 : ¬ (d.1 - 2 * r.1 = 2 * j + 2 ∧ 2 * r.1 = m') := by omega
          have h6 : ¬ (d.1 - 2 * r.1 = 2 * j + 3 ∧ 2 * r.1 + 1 = m') := by omega
          rw [dite_eq_right h1, dite_eq_right h2]
          simp only [h3, h4, h5, h6, ↓reduceIte, add_zero]
        · rw [dite_eq_right hcond]
      · intro ha; exact absurd (Finset.mem_univ _) ha
    · let r0 : Fin (m' + 2) := ⟨m' / 2, by omega⟩
      rw [Finset.sum_eq_single r0]
      · have hle : 2 * r0.1 ≤ d.1 ∧ d.1 - 2 * r0.1 < 2 * j + 3 + 2 := by dsimp [r0]; omega
        rw [dite_eq_left hle]
        by_cases hp : m' % 2 = 0
        · have h1 : ¬ (d.1 - 2 * r0.1 = 2 * j ∧ 2 * r0.1 < m' + 1) := by dsimp [r0]; omega
          have h2 : ¬ (d.1 - 2 * r0.1 = 2 * j + 1 ∧ 2 * r0.1 + 1 < m' + 1) := by dsimp [r0]; omega
          have h3 : ¬ (d.1 - 2 * r0.1 = 2 * j + 1 ∧ 2 * r0.1 = m') := by dsimp [r0]; omega
          have h4 : ¬ (d.1 - 2 * r0.1 = 2 * j + 2 ∧ 2 * r0.1 + 1 = m') := by dsimp [r0]; omega
          have h5 : d.1 - 2 * r0.1 = 2 * j + 2 ∧ 2 * r0.1 = m' := by dsimp [r0]; omega
          have h6 : ¬ (d.1 - 2 * r0.1 = 2 * j + 3 ∧ 2 * r0.1 + 1 = m') := by dsimp [r0]; omega
          rw [dite_eq_right h1, dite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_left h5, ite_eq_right h6]
          simp only [zero_add, add_zero]
          exact congrArg (finRevFunEquiv R (m' + 3 + j) lam) (Fin.ext (by dsimp only; omega))
        · have h1 : ¬ (d.1 - 2 * r0.1 = 2 * j ∧ 2 * r0.1 < m' + 1) := by dsimp [r0]; omega
          have h2 : ¬ (d.1 - 2 * r0.1 = 2 * j + 1 ∧ 2 * r0.1 + 1 < m' + 1) := by dsimp [r0]; omega
          have h3 : ¬ (d.1 - 2 * r0.1 = 2 * j + 1 ∧ 2 * r0.1 = m') := by dsimp [r0]; omega
          have h4 : ¬ (d.1 - 2 * r0.1 = 2 * j + 2 ∧ 2 * r0.1 + 1 = m') := by dsimp [r0]; omega
          have h5 : ¬ (d.1 - 2 * r0.1 = 2 * j + 2 ∧ 2 * r0.1 = m') := by dsimp [r0]; omega
          have h6 : d.1 - 2 * r0.1 = 2 * j + 3 ∧ 2 * r0.1 + 1 = m' := by dsimp [r0]; omega
          rw [dite_eq_right h1, dite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_left h6]
          simp only [zero_add, add_zero]
          exact congrArg (finRevFunEquiv R (m' + 3 + j) lam) (Fin.ext (by dsimp only; omega))
      · intro r _ hr
        by_cases hcond : 2 * r.1 ≤ d.1 ∧ d.1 - 2 * r.1 < 2 * j + 3 + 2
        · rw [dite_eq_left hcond]
          have hne : r.1 ≠ m' / 2 := fun h' ↦ hr (Fin.ext h')
          have h1 : ¬ (d.1 - 2 * r.1 = 2 * j ∧ 2 * r.1 < m' + 1) := by omega
          have h2 : ¬ (d.1 - 2 * r.1 = 2 * j + 1 ∧ 2 * r.1 + 1 < m' + 1) := by omega
          have h3 : ¬ (d.1 - 2 * r.1 = 2 * j + 1 ∧ 2 * r.1 = m') := by omega
          have h4 : ¬ (d.1 - 2 * r.1 = 2 * j + 2 ∧ 2 * r.1 + 1 = m') := by omega
          have h5 : ¬ (d.1 - 2 * r.1 = 2 * j + 2 ∧ 2 * r.1 = m') := by omega
          have h6 : ¬ (d.1 - 2 * r.1 = 2 * j + 3 ∧ 2 * r.1 + 1 = m') := by omega
          rw [dite_eq_right h1, dite_eq_right h2]
          simp only [h3, h4, h5, h6, ↓reduceIte, add_zero]
        · rw [dite_eq_right hcond]
      · intro ha; exact absurd (Finset.mem_univ _) ha
  · rw [dite_eq_right hd]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hcond : 2 * r.1 ≤ d.1 ∧ d.1 - 2 * r.1 < 2 * j + 3 + 2
    · rw [dite_eq_left hcond]
      have h1 : ¬ (d.1 - 2 * r.1 = 2 * j ∧ 2 * r.1 < m' + 1) := by omega
      have h2 : ¬ (d.1 - 2 * r.1 = 2 * j + 1 ∧ 2 * r.1 + 1 < m' + 1) := by omega
      have h3 : ¬ (d.1 - 2 * r.1 = 2 * j + 1 ∧ 2 * r.1 = m') := by omega
      have h4 : ¬ (d.1 - 2 * r.1 = 2 * j + 2 ∧ 2 * r.1 + 1 = m') := by omega
      have h5 : ¬ (d.1 - 2 * r.1 = 2 * j + 2 ∧ 2 * r.1 = m') := by omega
      have h6 : ¬ (d.1 - 2 * r.1 = 2 * j + 3 ∧ 2 * r.1 + 1 = m') := by omega
      rw [dite_eq_right h1, dite_eq_right h2]
      simp only [h3, h4, h5, h6, ↓reduceIte, add_zero]
    · rw [dite_eq_right hcond]

/-- **Part Lam-N**: Layer-F twist of `((nLam, 0), 0)` equals `+tM1` for ALL `i, j`. -/
lemma twist_F_nLam (i j : ℕ) (lam : Fin (i + j) → R) (d : Fin (2 * (i + j) + 1)) :
    (fSDR R i j).p 2 ((splitRest R i j).δ 1 ((nLam R i j lam, 0), 0)) ⟨rfl⟩ d =
      if h : 2 * j ≤ d.1 ∧ d.1 < i + 2 * j then
        finRevFunEquiv R (i + j) lam ⟨d.1 - j, by omega⟩
      else 0 := by
  match i with
  | 0 =>
    rw [twist_F_nLam_zero]
    have h : ¬ (2 * j ≤ d.1 ∧ d.1 < 0 + 2 * j) := by omega
    rw [dite_eq_right h]
  | 1 =>
    rw [twist_F_nLam_one]
    by_cases h : d.1 = 2 * j
    · have h' : 2 * j ≤ d.1 ∧ d.1 < 1 + 2 * j := by omega
      rw [dite_eq_left h']; simp only [h, ↓reduceIte]
      exact congrArg (finRevFunEquiv R (1 + j) lam) (Fin.ext (by dsimp only; omega))
    · have h' : ¬ (2 * j ≤ d.1 ∧ d.1 < 1 + 2 * j) := by omega
      rw [dite_eq_right h']; simp only [h, ↓reduceIte]
  | 2 => exact twist_F_nLam_two R j lam d
  | m' + 3 => exact twist_F_nLam_succ3 R m' j lam d

/-! ## Section 3: Part Lam-G — `((0, gLam), 0) ↦ +tV1` -/

/-- Explicit evaluation of `(gOdomAOZeroSDR R).h 2 (0, w)` at row `u = 1`. -/
private lemma gOdomAOZeroSDR_h2_u1 (w : Fin 4 → Fin 3 → R) (k : Fin 3) :
    ((gOdomAOZeroSDR R).h 2 (0, fun _ ↦ w)).1 ⟨rfl⟩ k 1 =
      match k with
      | ⟨0, _⟩ => -(w 0 0)
      | ⟨1, _⟩ => -(w 2 1 + w 3 2)
      | ⟨2, _⟩ => -(w 3 1) := by
  let x : (SDR.twoTermComplex (R := R) 1 ((-1 : ℤˣ) • leftSymPolyOp R R 3 3)).X 2 := (0, fun _ ↦ w)
  let s1 := (SDR.ofIso (twoTermSignIso 1 (leftSymPolyOp R R 3 3) (-1))).trans (leftSymPolySDR R R 1 3 3 le_rfl)
  have htr : (gOdomAOZeroSDR R).h 2 x = s1.h 2 x + s1.i (2 - 1) ((singleFin0ZeroSDR 1 R).h 2 (s1.p 2 x)) :=
    sdr_trans_h R s1 (singleFin0ZeroSDR 1 R) 2 x
  have h0 : (singleFin0ZeroSDR 1 R).h 2 (s1.p 2 x) = 0 := rfl
  have h1 : (gOdomAOZeroSDR R).h 2 x = s1.h 2 x := by rw [htr, h0, map_zero, add_zero]
  have h2 : s1.h 2 x =
      ((twoTermSignIso 1 (leftSymPolyOp R R 3 3) (-1)).e (2 - 1)).symm
        ((leftSymPolySDR R R 1 3 3 le_rfl).h 2 ((twoTermSignIso 1 (leftSymPolyOp R R 3 3) (-1)).e 2 x)) :=
    sdr_ofIso_trans_h R (twoTermSignIso 1 (leftSymPolyOp R R 3 3) (-1)) (leftSymPolySDR R R 1 3 3 le_rfl) 2 x
  have h3 : (leftSymPolySDR R R 1 3 3 le_rfl).h 2 ((twoTermSignIso 1 (leftSymPolyOp R R 3 3) (-1)).e 2 x) =
      ((twoTermComplexIso 1 (transposeFin R R 3 (3 + 1))
        ((negateIdx0 R 3 (Fin 3 → R)).trans (transposeFin R R (3 + 1) 3))
        (leftSymPolyOp_eq_diagSurjOp R R 3 3)).e (2 - 1)).symm
        ((diagSurjSDR R R 1 3 3 le_rfl).h 2
          ((twoTermComplexIso 1 (transposeFin R R 3 (3 + 1))
            ((negateIdx0 R 3 (Fin 3 → R)).trans (transposeFin R R (3 + 1) 3))
            (leftSymPolyOp_eq_diagSurjOp R R 3 3)).e 2
            ((twoTermSignIso 1 (leftSymPolyOp R R 3 3) (-1)).e 2 x))) :=
    sdr_ofIso_trans_h R _ (diagSurjSDR R R 1 3 3 le_rfl) 2 _
  have hstep1 : ((twoTermSignIso 1 (leftSymPolyOp R R 3 3) (-1)).e 2 x) = (0, fun _ ↦ -w) :=
    Prod.ext rfl (funext fun _ ↦ by change (-1 : ℤˣ) • w = -w; simp)
  have hstep2 : ((twoTermComplexIso 1 (transposeFin R R 3 (3 + 1))
      ((negateIdx0 R 3 (Fin 3 → R)).trans (transposeFin R R (3 + 1) 3))
      (leftSymPolyOp_eq_diagSurjOp R R 3 3)).e 2 (0, fun _ ↦ -w)) =
      (0, fun _ j (r : Fin 4) ↦ if r = 0 then w 0 j else -(w r j)) := by
    refine Prod.ext rfl (funext fun _ ↦ funext fun j ↦ funext fun r ↦ ?_)
    change (if r.1 = 0 then -((-w) r) else (-w) r) j = _
    by_cases hr : r.1 = 0
    · have hr0 : r = 0 := Fin.ext hr
      subst hr0; simp
    · have hr0 : r ≠ 0 := fun h ↦ hr (congrArg Fin.val h)
      simp [hr, hr0]
  have hstep3 : ((gOdomAOZeroSDR R).h 2 x).1 ⟨rfl⟩ k 1 =
      diagSurjSec R R 3 3 le_rfl (fun j (r : Fin 4) ↦ if r = 0 then w 0 j else -(w r j)) 1 k := by
    rw [h1, h2, h3, hstep1, hstep2]; rfl
  change ((gOdomAOZeroSDR R).h 2 x).1 ⟨rfl⟩ k 1 = _
  rw [hstep3]
  dsimp only [diagSurjSec, LinearMap.coe_mk, AddHom.coe_mk]
  fin_cases k
  · simp
  · simp [Fin.sum_univ_two]
  · simp

/-- Explicit values of `r = (gOdomROPSDR R i j).i 1 (fun _ ↦ η)` for `j = 1, 2, 3, n' + 4`. -/
private lemma gOdomROPSDR_i_one (i : ℕ) (η : Fin 1 → R) :
    (((gOdomROPSDR R i 1).i 1 (fun _ ↦ η)).2 ⟨rfl⟩).1 = 0 ∧
    (((gOdomROPSDR R i 1).i 1 (fun _ ↦ η)).2 ⟨rfl⟩).2 =
      fun u v ↦ if u.1 = 1 ∧ v.1 = 1 then η 0 else 0 := by
  let u1 : (SDR.singleComplex (R := R) 1 (Fin 1 → R)).X 1 := fun _ ↦ η
  let p := (SDR.mergeZeroRight (diagSurjOpInjSDR R R 0 2 1 (by omega))
    (twoTermEquivZeroSDR 0 (LinearEquiv.refl R (Fin 4 → Fin 2 → R)))
    (fun _ ↦ 0) (fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, add_zero])).i 1 u1
  have hp : p = ((diagSurjOpInjSDR R R 0 2 1 (by omega)).i 1 u1, 0) :=
    mergeZeroRight_i R (diagSurjOpInjSDR R R 0 2 1 (by omega))
      (twoTermEquivZeroSDR 0 (LinearEquiv.refl R (Fin 4 → Fin 2 → R)))
      (fun _ ↦ 0) (fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, add_zero]) 1 u1
  have hr2 : ((gOdomROPSDR R i 1).i 1 (fun _ ↦ η)).2 ⟨rfl⟩ =
      (1 : ℤˣ) • (((kronRHomPolyPolyElim R 2 1).e 1).symm p).2 ⟨rfl⟩ := rfl
  rw [one_smul, hp] at hr2
  rw [hr2]
  constructor
  · funext u v; rfl
  · funext u v
    change (if h : u.1 < 2 then ((diagSurjOpInjSDR R R 0 2 1 (by omega)).i 1 u1).2 ⟨rfl⟩ ⟨u.1, h⟩ v + 0 else 0) = _
    fin_cases u <;> fin_cases v <;> simp [diagSurjOpInjSDR, SDR.splitInjSDR, diagSurjInjSec, u1] <;> rfl

private lemma gOdomROPSDR_i_two (i : ℕ) (η : Fin 2 → R) :
    (((gOdomROPSDR R i 2).i 1 (fun _ ↦ η)).2 ⟨rfl⟩).1 = 0 ∧
    (((gOdomROPSDR R i 2).i 1 (fun _ ↦ η)).2 ⟨rfl⟩).2 =
      fun u _ ↦ if hu : u.1 < 2 then η ⟨u.1, hu⟩ else 0 := by
  let u1 : (SDR.singleComplex (R := R) 1 (Fin 2 → R)).X 1 := fun _ ↦ η
  let p := (SDR.mergeZeroRight (diagSurjOpInjSDR R R 0 2 0 (by omega))
    (twoTermEquivZeroSDR 0 (LinearEquiv.refl R (Fin 4 → Fin 1 → R)))
    (fun _ ↦ 0) (fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, add_zero])).i 1 u1
  have hp : p = ((diagSurjOpInjSDR R R 0 2 0 (by omega)).i 1 u1, 0) :=
    mergeZeroRight_i R (diagSurjOpInjSDR R R 0 2 0 (by omega))
      (twoTermEquivZeroSDR 0 (LinearEquiv.refl R (Fin 4 → Fin 1 → R)))
      (fun _ ↦ 0) (fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, add_zero]) 1 u1
  have hr2 : ((gOdomROPSDR R i 2).i 1 (fun _ ↦ η)).2 ⟨rfl⟩ =
      (1 : ℤˣ) • (((kronRHomPolyPolyElim R 2 0).e 1).symm p).2 ⟨rfl⟩ := rfl
  rw [one_smul, hp] at hr2
  rw [hr2]
  constructor
  · funext u v; rfl
  · funext u v
    change (if h : u.1 < 2 then ((diagSurjOpInjSDR R R 0 2 0 (by omega)).i 1 u1).2 ⟨rfl⟩ ⟨u.1, h⟩ v + 0 else 0) = _
    fin_cases u <;> fin_cases v <;> simp [diagSurjOpInjSDR, SDR.splitInjSDR, diagSurjInjSec, u1] <;> rfl

private lemma gOdomROPSDR_i_three (i : ℕ) (η : Fin 3 → R) :
    (((gOdomROPSDR R i 3).i 1 (fun _ ↦ η)).1 ⟨rfl⟩).1 = fun u _ ↦ η u := by
  dsimp only [gOdomROPSDR, SDR.trans, SDR.ofIso, twoTermSignIso, twoTermComplexIso,
    kronRHomSDR_gt, singleComplexIso, finFunCongr, LinearEquiv.refl, LinearMap.comp_apply,
    LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.coe_symm_mk, LinearEquiv.coe_mk,
    Equiv.coe_fn_mk, LinearEquiv.coe_toLinearMap]
  funext u v; fin_cases v; rfl

private lemma gOdomROPSDR_i_succ4 (i n' : ℕ) (η : Fin (n' + 4) → R) :
    (((gOdomROPSDR R i (n' + 4)).i 1 (fun _ ↦ η)).1 ⟨rfl⟩).2 =
      (fun u v ↦ η ⟨u.1 + v.1, by dsimp [KronKind.pPrimeKind, KronKind.dimSrc] at *; omega⟩) ∧
    (∀ u : Fin 3, (((gOdomROPSDR R i (n' + 4)).i 1 (fun _ ↦ η)).1 ⟨rfl⟩).1 u 0 =
      η ⟨u.1, by omega⟩) ∧
    (∀ u : Fin 3, (((gOdomROPSDR R i (n' + 4)).i 1 (fun _ ↦ η)).1 ⟨rfl⟩).1 u (Fin.last (n' + 1)) =
      η ⟨u.1 + 1 + n', by omega⟩) := by
  let u1 : (SDR.singleComplex (R := R) 1 (Fin (3 + n' + 1) → R)).X 1 :=
    fun _ k ↦ η ⟨k.1, by omega⟩
  let p := (SDR.mergeZeroRight (antiDiagSurjSDR R R 1 3 n')
    (twoTermEquivZeroSDR 1 (LinearEquiv.refl R (Fin 3 → Fin (n' + 2) → R)))
    (fun _ ↦ 0) (fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, add_zero])).i 1 u1
  have hp : p = ((antiDiagSurjSDR R R 1 3 n').i 1 u1, 0) :=
    mergeZeroRight_i R (antiDiagSurjSDR R R 1 3 n')
      (twoTermEquivZeroSDR 1 (LinearEquiv.refl R (Fin 3 → Fin (n' + 2) → R)))
      (fun _ ↦ 0) (fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, add_zero]) 1 u1
  have hr1 : ((gOdomROPSDR R i (n' + 4)).i 1 (fun _ ↦ η)).1 ⟨rfl⟩ =
      (((kronRHomPolyDualElim R 3 n').e 1).symm p).1 ⟨rfl⟩ := rfl
  rw [hr1, hp]
  refine ⟨funext fun u ↦ funext fun v ↦ rfl, fun u ↦ ?_, fun u ↦ ?_⟩
  · change (if h : (0 : Fin (n' + 2)).1 < n' + 1 then
        (0 : R) + antiDiagSurjIncl R R 3 n' (u1 ⟨rfl⟩) u.castSucc ⟨0, h⟩
      else (0 : R) + antiDiagSurjIncl R R 3 n' (u1 ⟨rfl⟩) u.succ ⟨n', by omega⟩) = _
    have h0 : (0 : Fin (n' + 2)).1 < n' + 1 := Nat.zero_lt_succ n'
    simp only [h0, ↓reduceDIte, zero_add, antiDiagSurjIncl, u1, LinearMap.coe_mk, AddHom.coe_mk]
    congr 1
  · change (if h : (Fin.last (n' + 1)).1 < n' + 1 then
        (0 : R) + antiDiagSurjIncl R R 3 n' (u1 ⟨rfl⟩) u.castSucc ⟨(Fin.last (n' + 1)).1, h⟩
      else (0 : R) + antiDiagSurjIncl R R 3 n' (u1 ⟨rfl⟩) u.succ ⟨n', by omega⟩) = _
    have hnl : ¬ ((Fin.last (n' + 1)).1 < n' + 1) := by simp
    simp only [hnl, ↓reduceDIte, zero_add, antiDiagSurjIncl, u1, LinearMap.coe_mk, AddHom.coe_mk]
    congr 1

/-- Bridge: `restToP1Var R i j 1 ((0, gBlocksELift R i j 1 b 0), 0) = gBlocksToP1Var R i j 1 b`. -/
private lemma restToP1Var_gBlocksELift_zero {i j : ℕ} (b : GBlocksX R i j 1) :
    restToP1Var R i j 1 ((0, gBlocksELift R i j 1 b 0), 0) = gBlocksToP1Var R i j 1 b := rfl

/-- Helper: the non-`GOdom` blocks of `gRawSplitEquiv (gRawToBlocksEquiv.symm b)` vanish for pure `GOdom` `b`. -/
private lemma gRawSplit_gRawToBlocks_symm_gOdom {i j : ℕ}
    (aO bO : (SDR.twoTermComplex (R := R) (1 - 0) (leftSymKronOp R 3 (.poly 3))).X 1)
    (rOP : (kronRHomComplex R (.poly 3) (.pPrimeKind j)).X 1) :
    let y := gRawSplitEquiv R i j 1 ((gRawToBlocksEquiv R i j 1).symm ((0, ((0, (aO, bO)), rOP)), (0, 0)))
    y.1.1 = 0 ∧ y.1.2.1.1 = 0 ∧ y.2 = 0 := by
  dsimp only
  let x0 := (gRawToBlocksEquiv R i j 1).symm ((0, ((0, (aO, bO)), rOP)), (0, 0))
  have hfwd : gRawToBlocksEquiv R i j 1 x0 = ((0, ((0, (aO, bO)), rOP)), (0, 0)) :=
    (gRawToBlocksEquiv R i j 1).apply_symm_apply _
  have h1 : (gRawToBlocksEquiv R i j 1 x0).1.1 = 0 := congrArg (fun p ↦ p.1.1) hfwd
  have h2 : (gRawToBlocksEquiv R i j 1 x0).1.2.1.1 = 0 := congrArg (fun p ↦ p.1.2.1.1) hfwd
  have h3 : (gRawToBlocksEquiv R i j 1 x0).2 = 0 := congrArg Prod.snd hfwd
  dsimp only [gRawToBlocksEquiv, LinearEquiv.trans_apply] at h1 h2 h3
  rw [LinearEquiv.prodCongr_apply] at h1; dsimp only at h1
  rw [LinearEquiv.prodCongr_apply] at h1; dsimp only at h1
  dsimp only [LinearEquiv.prodCongr_apply, Prod.map_apply] at h2
  rw [LinearEquiv.prodCongr_apply] at h3; dsimp only at h3
  exact ⟨(LinearEquiv.map_eq_zero_iff _).mp h1,
    (LinearEquiv.map_eq_zero_iff _).mp h2,
    (LinearEquiv.map_eq_zero_iff _).mp h3⟩

/-- Generic `p1VVal` of a pure `GOdom` block `b = ((0, ((0, (aO, bO)), rOP)), (0, 0))` in degree 1:
vanishes at vertices `0, 1, 4, 5, 6, 7`, on `P'_i` at vertices `2, 3`, and on `oSrcVec i u` equals
`rOP.1 ⟨rfl⟩.2 u` in degree 1 when `j = n + 3` (and `0` when `j ≤ 2`). -/
private lemma p1VVal_gOdom_zero_verts {i j : ℕ}
    (aO bO : (SDR.twoTermComplex (R := R) (1 - 0) (leftSymKronOp R 3 (.poly 3))).X 1)
    (rOP : (kronRHomComplex R (.poly 3) (.pPrimeKind j)).X 1)
    (w : Fin 8) (hw : w ≠ 2 ∧ w ≠ 3) (v : (Fin (graphDim0 i w) → R) × (Fin (graphDim1 i w) → R)) :
    p1VVal (gBlocksToP1Var R i j 1 ((0, ((0, (aO, bO)), rOP)), (0, 0)))
      (singleV R (graphRaw R i) w v) = 0 := by
  let b : GBlocksX R i j 1 := ((0, ((0, (aO, bO)), rOP)), (0, 0))
  funext w'
  by_cases hw' : w' = w
  · subst hw'
    let p := gNoTUnpackEquiv R i j 1 ((gNoTToBlocksEquiv R i j 1).symm b)
    let y := gRawSplitEquiv R i j 1 p
    have hp_eq : p = (gRawSplitEquiv R i j 1).symm y := ((gRawSplitEquiv R i j 1).symm_apply_apply p).symm
    have hy2 : y.2 = 0 := by
      have hsub : p = (gRawToBlocksEquiv R i j 1).symm b := (gNoTUnpackEquiv R i j 1).apply_symm_apply _
      change (gRawSplitEquiv R i j 1 p).2 = 0
      rw [hsub]
      exact (gRawSplit_gRawToBlocks_symm_gOdom R aO bO rOP).2.2
    fin_cases w'
    · change p1VVal (gBlocksToP1Var R i j 1 b) (singleV R (graphRaw R i) 0 v) 0 = 0
      rw [p1VVal_gBlocksToP1Var R b 0 (by decide) v]
      change p.1.1.1.1.toLM v = 0
      rw [hp_eq]; change y.2.2.1.2.1.1.toLM v = 0
      rw [hy2]; exact LinearMap.zero_apply v
    · change p1VVal (gBlocksToP1Var R i j 1 b) (singleV R (graphRaw R i) 1 v) 1 = 0
      rw [p1VVal_gBlocksToP1Var R b 1 (by decide) v]
      change p.1.1.1.2.toLM v = 0
      rw [hp_eq]; change y.2.2.1.2.1.2.toLM v = 0
      rw [hy2]; exact LinearMap.zero_apply v
    · exact absurd rfl hw.1
    · exact absurd rfl hw.2
    · change p1VVal (gBlocksToP1Var R i j 1 b) (singleV R (graphRaw R i) 4 v) 4 = 0
      rw [p1VVal_gBlocksToP1Var R b 4 (by decide) v]
      change p.1.2.2.2.toLM v = 0
      rw [hp_eq]; change y.2.2.2.2.2.toLM v = 0
      rw [hy2]; exact LinearMap.zero_apply v
    · change p1VVal (gBlocksToP1Var R i j 1 b) (singleV R (graphRaw R i) 5 v) 5 = 0
      refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0)
      fin_cases r
      have hv5 := hEval_vVal_gBlocks R b
      have hv_eq : singleV R (graphRaw R i) 5 v = (v.1 0) • hVec R i := by
        funext u; by_cases hu : u = 5
        · subst hu; rw [Pi.smul_apply, singleV_apply_self, hVec, singleV_apply_self]
          refine Prod.ext (funext fun t ↦ ?_) (funext fun t ↦ t.elim0)
          fin_cases t; simp
        · rw [Pi.smul_apply, singleV_apply_ne R _ hu, hVec, singleV_apply_ne R _ hu, smul_zero]
      rw [hv_eq, map_smul]; change v.1 0 * hEval R j (p1VVal (gBlocksToP1Var R i j 1 b) (hVec R i)) = 0
      rw [hv5]; simp
    · change p1VVal (gBlocksToP1Var R i j 1 b) (singleV R (graphRaw R i) 6 v) 6 = 0
      rw [p1VVal_gBlocksToP1Var R b 6 (by decide) v]
      change p.1.2.2.1.1.1.toLM v = 0
      rw [hp_eq]; change y.2.2.2.2.1.2.1.1.toLM v = 0
      rw [hy2]; exact LinearMap.zero_apply v
    · change p1VVal (gBlocksToP1Var R i j 1 b) (singleV R (graphRaw R i) 7 v) 7 = 0
      rw [p1VVal_gBlocksToP1Var R b 7 (by decide) v]
      change p.1.2.2.1.1.2.toLM v = 0
      rw [hp_eq]; change y.2.2.2.2.1.2.1.2.toLM v = 0
      rw [hy2]; exact LinearMap.zero_apply v
  · unfold gBlocksToP1Var gNoTToP1Var
    rw [p1VVal_layerGToP1Var, singleV_apply_ne R _ hw', map_zero]; rfl

/-- `p1VVal` of a pure `GOdom` block vanishes on `ppSrcVec` (vertex 3, `P'_i` summand). -/
private lemma p1VVal_gOdom_ppSrc_zero {i j : ℕ}
    (aO bO : (SDR.twoTermComplex (R := R) (1 - 0) (leftSymKronOp R 3 (.poly 3))).X 1)
    (rOP : (kronRHomComplex R (.poly 3) (.pPrimeKind j)).X 1)
    (u : Fin (KronKind.pPrimeKind i).dimSrc) :
    p1VVal (gBlocksToP1Var R i j 1 ((0, ((0, (aO, bO)), rOP)), (0, 0))) (ppSrcVec R i u) = 0 := by
  let b : GBlocksX R i j 1 := ((0, ((0, (aO, bO)), rOP)), (0, 0))
  have hpp := ppSrcEval_vVal_ppSrc R b u
  have ho := oSrcEval_vVal_ppSrc R b u
  have h3 : ∀ w : Fin 8, w ≠ 3 → p1VVal (gBlocksToP1Var R i j 1 b) (ppSrcVec R i u) w = 0 := fun w hw ↦ by
    unfold gBlocksToP1Var gNoTToP1Var ppSrcVec
    rw [p1VVal_layerGToP1Var, singleV_apply_ne R _ hw, map_zero]
  funext w
  by_cases hw : w = 3
  · subst hw
    refine Prod.ext ?_ ?_
    · apply (finSplitEquiv R (r1Dim0_3 j) 4).injective
      change finSplitEquiv R (r1Dim0_3 j) 4 (p1VVal (gBlocksToP1Var R i j 1 b) (ppSrcVec R i u) 3).1 =
        finSplitEquiv R (r1Dim0_3 j) 4 0
      rw [map_zero]
      refine Prod.ext (funext fun v ↦ ?_) (funext fun v ↦ ?_)
      · change (((finSplitEquiv R (r1Dim0_3 j) 4) (p1VVal (gBlocksToP1Var R i j 1 b) (ppSrcVec R i u) 3).1).1) v = 0
        rcases j with _ | _ | _ | n
        · have hv := hpp v
          change (((finSplitEquiv R (r1Dim0_3 0) 4) (p1VVal (gBlocksToP1Var R i 0 1 b) (ppSrcVec R i u) 3).1).1) v = _ at hv
          rw [hv]; dsimp only [b]; split_ifs <;> rfl
        · have hv := hpp v
          change (((finSplitEquiv R (r1Dim0_3 1) 4) (p1VVal (gBlocksToP1Var R i 1 1 b) (ppSrcVec R i u) 3).1).1) v = _ at hv
          rw [hv]; dsimp only [b]; split_ifs <;> rfl
        · have hv := hpp v
          change (((finSplitEquiv R (r1Dim0_3 2) 4) (p1VVal (gBlocksToP1Var R i 2 1 b) (ppSrcVec R i u) 3).1).1) v = _ at hv
          rw [hv]; dsimp only [b]; split_ifs <;> rfl
        · exact v.elim0
      · exact (ho v).trans (by dsimp only [b]; split_ifs <;> rfl)
    · funext v
      rcases j with _ | _ | _ | n
      · exact v.elim0
      · exact v.elim0
      · exact v.elim0
      · have hv := hpp v
        change (p1VVal (gBlocksToP1Var R i (n + 3) 1 b) (ppSrcVec R i u) 3).2 v = _ at hv
        rw [hv]; dsimp only [b]; split_ifs <;> rfl
  · exact h3 w hw

/-- `p1VVal` of a pure `GOdom` block on `oSrcVec i u` at vertex 3 deg 1 (for `j = n + 3`). -/
private lemma p1VVal_gOdom_oSrc_deg1 {i n : ℕ}
    (aO bO : (SDR.twoTermComplex (R := R) (1 - 0) (leftSymKronOp R 3 (.poly 3))).X 1)
    (rOP : (kronRHomComplex R (.poly 3) (.pPrimeKind (n + 3))).X 1)
    (u : Fin 4) (k : Fin n) :
    (p1VVal (gBlocksToP1Var R i (n + 3) 1 ((0, ((0, (aO, bO)), rOP)), (0, 0))) (oSrcVec R i u) 3).2 k =
      (rOP.1 ⟨rfl⟩).2 u k := by
  let b : GBlocksX R i (n + 3) 1 := ((0, ((0, (aO, bO)), rOP)), (0, 0))
  have h := ppSrcEval_vVal_oSrc R b u k
  change (p1VVal (gBlocksToP1Var R i (n + 3) 1 b) (oSrcVec R i u) 3).2 k = _ at h
  rw [h]; simp [b]

/-- Arrow vanishing for a pure `GOdom` block `b = ((0, ((0, (aO, bO)), rOP)), (0, 0))` in degree 1:
vanishes on EVERY arrow except `aa, ab` (on `𝒪(2)`) and `kron 1` (on `𝒪(2)`). -/
private lemma p1AVal_gOdom_zero_arrows {i j : ℕ}
    (aO bO : (SDR.twoTermComplex (R := R) (1 - 0) (leftSymKronOp R 3 (.poly 3))).X 1)
    (rOP : (kronRHomComplex R (.poly 3) (.pPrimeKind j)).X 1)
    (l : P1Label) (hl0 : l.isPin = false)
    (hl : (∀ k, l ≠ .abv 0 k) ∧ (∀ k, l ≠ .abv 1 k) ∧ (∀ isX, l ≠ .kron 1 isX))
    (x : (graphRaw R i).Carrier) :
    p1AVal (gBlocksToP1Var R i j 1 ((0, ((0, (aO, bO)), rOP)), (0, 0))) (pA R (withPin := false) l hl0) x = 0 := by
  let b : GBlocksX R i j 1 := ((0, ((0, (aO, bO)), rOP)), (0, 0))
  by_cases hl2 : labelLayer l = 2
  · by_cases hlg : l = .g
    · subst hlg; exact p1AVal_gBlocks_g_zero R b x
    · by_cases hlt : l = .t
      · subst hlt; exact p1AVal_gBlocks_t_zero R b x
      · have hzero : ((gNoTToBlocksEquiv R i j 1).symm b).2 ⟨⟨⟨⟨l, hl0⟩, hl2⟩, hlg⟩, hlt⟩ = 0 := by
          let p := gNoTUnpackEquiv R i j 1 ((gNoTToBlocksEquiv R i j 1).symm b)
          let y := gRawSplitEquiv R i j 1 p
          have hp_eq : p = (gRawSplitEquiv R i j 1).symm y := ((gRawSplitEquiv R i j 1).symm_apply_apply p).symm
          have hsub : p = (gRawToBlocksEquiv R i j 1).symm b := (gNoTUnpackEquiv R i j 1).apply_symm_apply _
          have hy_all := gRawSplit_gRawToBlocks_symm_gOdom R (i := i) aO bO rOP
          have hy11 : y.1.1 = 0 := by change (gRawSplitEquiv R i j 1 p).1.1 = 0; rw [hsub]; exact hy_all.1
          have hy1211 : y.1.2.1.1 = 0 := by change (gRawSplitEquiv R i j 1 p).1.2.1.1 = 0; rw [hsub]; exact hy_all.2.1
          have hy2 : y.2 = 0 := by change (gRawSplitEquiv R i j 1 p).2 = 0; rw [hsub]; exact hy_all.2.2
          have hsub_hom : ∀ u : Hom2 R 3 0 1 0 (-1 + (1 - 1)), u = 0 := fun u ↦ by
            apply Hom2.ext
            · funext h; exfalso; have := h.down; omega
            · funext h; exfalso; have := h.down; omega
            · funext h; exfalso; have := h.down; omega
            · funext _; apply LinearMap.ext; intro v
              have hv : v = 0 := funext fun t ↦ t.elim0
              rw [hv, map_zero]; rfl
          cases l with
          | kron w isX =>
            fin_cases w
            · cases isX
              · change p.1.1.2.2 = 0; rw [hp_eq]; change y.2.2.1.2.2.2 = 0; rw [hy2]; rfl
              · change p.1.1.2.1 = 0; rw [hp_eq]; change y.2.2.1.2.2.1 = 0; rw [hy2]; rfl
            · exact absurd rfl (hl.2.2 isX)
            · cases isX
              · change p.1.2.2.1.2.2 = 0; rw [hp_eq]; change y.2.2.2.2.1.2.2.2 = 0; rw [hy2]; rfl
              · change p.1.2.2.1.2.1 = 0; rw [hp_eq]; change y.2.2.2.2.1.2.2.1 = 0; rw [hy2]; rfl
          | h1 =>
            change p.2.1.1 = 0; rw [hp_eq]
            change (hom2SplitCod0 R (graphDim0 i 1) (graphDim1 i 1) (r1Dim0_2 j) 3 (graphDim1 j 2) (0 + (1 - 1))).symm
              (y.2.2.1.1.1, y.1.1.1.2.1) = 0
            rw [hy2, hy11]; exact map_zero _
          | h0 =>
            change p.2.1.2 = 0; rw [hp_eq]
            change (hom2SplitCod0 R (graphDim0 i 0) (graphDim1 i 0) (r1Dim0_3 j) 4 (graphDim1 j 3) (-1 + (1 - 1))).symm
              (y.2.2.1.1.2, y.1.1.1.2.2) = 0
            rw [hy2, hy11]; exact map_zero _
          | abv w k =>
            fin_cases w
            · exact absurd rfl (hl.1 k)
            · exact absurd rfl (hl.2.1 k)
            · simp [labelLayer] at hl2
          | abvR w k =>
            fin_cases w
            · change p.2.2.1.2 k = 0; rw [hp_eq]
              change (hom2SplitDom0 R (r1Dim0_2 i) 3 (graphDim1 i 2) 1 0 (-1 + (1 - 1))).symm
                (y.2.2.2.1.2.1.1.2 k, y.1.2.1.2.1.2 k) = 0
              rw [hy2, hsub_hom (y.1.2.1.2.1.2 k)]; exact map_zero _
            · change p.2.2.2.1.2 k = 0; rw [hp_eq]
              change (hom2SplitDom0 R (r1Dim0_2 i) 3 (graphDim1 i 2) 1 0 (-1 + (1 - 1))).symm
                (y.2.2.2.1.2.1.2.2 k, y.1.2.1.2.2.2 k) = 0
              rw [hy2, hsub_hom (y.1.2.1.2.2.2 k)]; exact map_zero _
            · simp [labelLayer] at hl2
          | c k =>
            change p.2.2.2.2.1.1 k = 0; rw [hp_eq]
            change (hom2SplitDom0 R (r1Dim0_3 i) 4 (graphDim1 i 3) 1 0 (0 + (1 - 1))).symm
              (y.1.1.2.1.1 k, y.2.1.1.1 k) = 0
            rw [hy11, hy2]; exact map_zero _
          | cR k =>
            change p.2.2.2.2.1.2 k = 0; rw [hp_eq]
            change (hom2SplitDom0 R (r1Dim0_2 i) 3 (graphDim1 i 2) 1 0 (-1 + (1 - 1))).symm
              (y.1.1.2.1.2 k, y.2.1.1.2 k) = 0
            rw [hy11, hy2]; exact map_zero _
          | q w k =>
            fin_cases w
            · change p.2.2.2.2.2.1.1 k = 0; rw [hp_eq]; change y.2.2.2.2.1.1.1.1 k = 0; rw [hy2]; rfl
            · change p.2.2.2.2.2.2.1.1 k = 0; rw [hp_eq]; change y.2.2.2.2.1.1.2.1 k = 0; rw [hy2]; rfl
          | qR w k =>
            fin_cases w
            · change p.2.2.2.2.2.1.2 k = 0; rw [hp_eq]; change y.2.2.2.2.1.1.1.2 k = 0; rw [hy2]; rfl
            · change p.2.2.2.2.2.2.1.2 k = 0; rw [hp_eq]; change y.2.2.2.2.1.1.2.2 k = 0; rw [hy2]; rfl
          | rel1 k =>
            change p.2.2.2.2.2.2.2.1.1 k = 0; rw [hp_eq]; change y.1.1.1.1.1 k = 0; rw [hy11]; rfl
          | rel1S k =>
            change p.2.2.2.2.2.2.2.1.2 k = 0; rw [hp_eq]; change y.1.1.1.1.2 k = 0; rw [hy11]; rfl
          | rel2 =>
            change p.2.2.2.2.2.2.2.2.1 = 0; rw [hp_eq]
            change (hom2SplitDom0 R (r1Dim0_3 i) 4 (graphDim1 i 3) (j + 3) 0 (-1 + (1 - 1))).symm
              (y.2.2.2.1.1.1, y.1.2.1.1.1) = 0
            rw [hy2, hy1211]; exact map_zero _
          | rel2S =>
            change p.2.2.2.2.2.2.2.2.2 = 0; rw [hp_eq]
            change (hom2SplitDom0 R (r1Dim0_2 i) 3 (graphDim1 i 2) (j + 4) 0 (-2 + (1 - 1))).symm
              (y.2.2.2.1.1.2, y.1.2.1.1.2) = 0
            rw [hy2, hy1211]; exact map_zero _
          | t => exact absurd rfl hlt
          | g => exact absurd rfl hlg
          | eta => cases hl0
          | _ => simp [labelLayer] at hl2
        change p1AVal (gBlocksToP1Var R i j 1 b) (pA R (withPin := false) l hl0) x = 0
        unfold gBlocksToP1Var gNoTToP1Var
        rw [p1AVal_layerGToP1Var_of_layer2 R _ ⟨l, hl0⟩ hl2 x]
        have hcomp : ((layerGSplitEEquiv R i j 1).symm
            ((gCoreSplitTEquiv R i j 1).symm ((gNoTToBlocksEquiv R i j 1).symm b, 0), 0)).2 ⟨⟨l, hl0⟩, hl2⟩ =
            ((gNoTToBlocksEquiv R i j 1).symm b).2 ⟨⟨⟨⟨l, hl0⟩, hl2⟩, hlg⟩, hlt⟩ := by
          dsimp only [layerGSplitEEquiv, gCoreSplitTEquiv, LinearEquiv.coe_symm_mk]
          simp [hlg, hlt]
        rw [hcomp, hzero, Hom2.toLM_zero, LinearMap.zero_apply, map_zero]
  · exact p1AVal_gBlocks_nonlayer2_zero R b l hl0 hl2 x

/-- On a pure `GOdom` block `b = ((0, ((0, (aO, bO)), rOP)), (0, 0))`, `aa k`, `ab k`, `kron 1` vanish on `P'_i`,
and `aa k`, `ab k` on `oSrcVec i u` evaluate to `aO.1 ⟨rfl⟩ k u` and `bO.1 ⟨rfl⟩ k u`! -/
private lemma p1AVal_gOdom_ab_eval {i j : ℕ}
    (aO bO : (SDR.twoTermComplex (R := R) (1 - 0) (leftSymKronOp R 3 (.poly 3))).X 1)
    (rOP : (kronRHomComplex R (.poly 3) (.pPrimeKind j)).X 1) :
    let f := gBlocksToP1Var R i j 1 ((0, ((0, (aO, bO)), rOP)), (0, 0))
    (∀ (k : Fin 3) (u : Fin (KronKind.pPrimeKind i).dimSrc), p1AVal f (aa R k) (ppSrcVec R i u) = 0) ∧
    (∀ (k : Fin 3) (u : Fin (KronKind.pPrimeKind i).dimSrc), p1AVal f (ab R k) (ppSrcVec R i u) = 0) ∧
    (∀ (k : Fin 3) (u : Fin 4),
      p1AVal f (aa R k) (oSrcVec R i u) = singleV R (graphRaw R j) 4 (fun _ ↦ aO.1 ⟨rfl⟩ k u, 0)) ∧
    (∀ (k : Fin 3) (u : Fin 4),
      p1AVal f (ab R k) (oSrcVec R i u) = singleV R (graphRaw R j) 4 (fun _ ↦ bO.1 ⟨rfl⟩ k u, 0)) ∧
    (∀ (isX : Bool) (u : Fin (KronKind.pPrimeKind i).dimTgt),
      p1AVal f (pA R (.kron 1 isX) rfl) (ppTgtVec R i u) = 0) := by
  let b : GBlocksX R i j 1 := ((0, ((0, (aO, bO)), rOP)), (0, 0))
  let f := gBlocksToP1Var R i j 1 b
  have h4_0 : ∀ (k : Fin 3) (x : (graphRaw R i).Carrier),
      p1AVal f (aa R k) x = singleV R (graphRaw R j) 4 (fun _ ↦ eEval R j (p1AVal f (aa R k) x), 0) := by
    intro k x
    change p1AVal (gBlocksToP1Var R i j 1 b) (pA R (.abv 0 k) rfl) x = _
    unfold gBlocksToP1Var gNoTToP1Var
    rw [p1AVal_layerGToP1Var_of_layer2 R _ ⟨.abv 0 k, rfl⟩ rfl x]
    congr 1; refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0)
    fin_cases r; dsimp only [eEval, f]; unfold gBlocksToP1Var gNoTToP1Var
    rw [p1AVal_layerGToP1Var_of_layer2 R _ ⟨.abv 0 k, rfl⟩ rfl x, singleV_apply_self]; rfl
  have h4_1 : ∀ (k : Fin 3) (x : (graphRaw R i).Carrier),
      p1AVal f (ab R k) x = singleV R (graphRaw R j) 4 (fun _ ↦ eEval R j (p1AVal f (ab R k) x), 0) := by
    intro k x
    change p1AVal (gBlocksToP1Var R i j 1 b) (pA R (.abv 1 k) rfl) x = _
    unfold gBlocksToP1Var gNoTToP1Var
    rw [p1AVal_layerGToP1Var_of_layer2 R _ ⟨.abv 1 k, rfl⟩ rfl x]
    congr 1; refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0)
    fin_cases r; dsimp only [eEval, f]; unfold gBlocksToP1Var gNoTToP1Var
    rw [p1AVal_layerGToP1Var_of_layer2 R _ ⟨.abv 1 k, rfl⟩ rfl x, singleV_apply_self]; rfl
  refine ⟨fun k u ↦ ?_, fun k u ↦ ?_, fun k u ↦ ?_, fun k u ↦ ?_, fun isX u ↦ ?_⟩
  · rw [h4_0 k, eEval_aVal_abv0_pp]
    have h0 : (fun _ : Fin 1 ↦ if h : (1 : ℤ) = 1 - (KronKind.pPrimeKind i).deg then
        b.2.2.2.1.2.1.1.1 ⟨h⟩ k u else (0 : R)) = 0 := funext fun _ ↦ by dsimp only [b]; split_ifs <;> rfl
    rw [h0]; exact map_zero _
  · rw [h4_1 k, eEval_aVal_abv1_pp]
    have h0 : (fun _ : Fin 1 ↦ if h : (1 : ℤ) = 1 - (KronKind.pPrimeKind i).deg then
        b.2.2.2.1.2.1.2.1 ⟨h⟩ k u else (0 : R)) = 0 := funext fun _ ↦ by dsimp only [b]; split_ifs <;> rfl
    rw [h0]; exact map_zero _
  · rw [h4_0 k, eEval_aVal_abv0_o]
    rfl
  · rw [h4_1 k, eEval_aVal_abv1_o]
    rfl
  · have hpp := ppSrcEval_aVal_kron1_pp R b isX u
    have ho := oSrcEval_aVal_kron1_pp R b isX u
    funext w
    by_cases hw : w = 3
    · subst hw
      refine Prod.ext ?_ ?_
      · apply (finSplitEquiv R (r1Dim0_3 j) 4).injective
        change finSplitEquiv R (r1Dim0_3 j) 4 (p1AVal f (pA R (.kron 1 isX) rfl) (ppTgtVec R i u) 3).1 =
          finSplitEquiv R (r1Dim0_3 j) 4 0
        rw [map_zero]
        refine Prod.ext (funext fun v ↦ ?_) (funext fun v ↦ ?_)
        · rcases j with _ | _ | _ | n
          · have hv := hpp v
            change (((finSplitEquiv R (r1Dim0_3 0) 4) (p1AVal f (pA R (.kron 1 isX) rfl) (ppTgtVec R i u) 3).1).1) v = _ at hv
            rw [hv]; dsimp only [b]; split_ifs <;> rfl
          · have hv := hpp v
            change (((finSplitEquiv R (r1Dim0_3 1) 4) (p1AVal f (pA R (.kron 1 isX) rfl) (ppTgtVec R i u) 3).1).1) v = _ at hv
            rw [hv]; dsimp only [b]; split_ifs <;> rfl
          · have hv := hpp v
            change (((finSplitEquiv R (r1Dim0_3 2) 4) (p1AVal f (pA R (.kron 1 isX) rfl) (ppTgtVec R i u) 3).1).1) v = _ at hv
            rw [hv]; dsimp only [b]; split_ifs <;> rfl
          · exact v.elim0
        · exact (ho v).trans (by dsimp only [b]; split_ifs <;> rfl)
      · funext v
        rcases j with _ | _ | _ | n
        · exact v.elim0
        · exact v.elim0
        · exact v.elim0
        · have hv := hpp v
          change (p1AVal f (pA R (.kron 1 isX) rfl) (ppTgtVec R i u) 3).2 v = _ at hv
          rw [hv]; dsimp only [b]; split_ifs <;> rfl
    · change p1AVal (gBlocksToP1Var R i j 1 b) (pA R (.kron 1 isX) rfl) (ppTgtVec R i u) w = 0
      unfold gBlocksToP1Var gNoTToP1Var
      rw [p1AVal_layerGToP1Var_of_layer2 R _ ⟨.kron 1 isX, rfl⟩ rfl, singleV_apply_ne R _ hw]

/-- `pa0, pa1, pb0, pb1, spa*, spb*` all vanish on a pure `GOdom` block at `pSrcVec1` / `pSrcVec0`! -/
private lemma p1AVal_gOdom_pa_pb_zero {i j : ℕ}
    (aO bO : (SDR.twoTermComplex (R := R) (1 - 0) (leftSymKronOp R 3 (.poly 3))).X 1)
    (rOP : (kronRHomComplex R (.poly 3) (.pPrimeKind j)).X 1) :
    let f := gBlocksToP1Var R i j 1 ((0, ((0, (aO, bO)), rOP)), (0, 0))
    (∀ (hi : i = 0 ∨ i = 1),
      p1AVal f (pa0 R) (pSrcVec1 R i ⟨0, by rcases hi with rfl | rfl <;> decide⟩) = 0 ∧
      p1AVal f (pa1 R) (pSrcVec1 R i ⟨0, by rcases hi with rfl | rfl <;> decide⟩) = 0 ∧
      p1AVal f (pb0 R) (pSrcVec1 R i ⟨0, by rcases hi with rfl | rfl <;> decide⟩) = 0 ∧
      p1AVal f (pb1 R) (pSrcVec1 R i ⟨0, by rcases hi with rfl | rfl <;> decide⟩) = 0) ∧
    (∀ (m : ℕ) (hm : i = m + 2) (r : Fin (m + 1)),
      p1AVal f (spa0 R) (hm ▸ pSrcVec0 R (m + 2) r) = 0 ∧
      p1AVal f (spa1 R) (hm ▸ pSrcVec0 R (m + 2) r) = 0 ∧
      p1AVal f (spa2 R) (hm ▸ pSrcVec0 R (m + 2) r) = 0 ∧
      p1AVal f (spb0 R) (hm ▸ pSrcVec0 R (m + 2) r) = 0 ∧
      p1AVal f (spb1 R) (hm ▸ pSrcVec0 R (m + 2) r) = 0 ∧
      p1AVal f (spb2 R) (hm ▸ pSrcVec0 R (m + 2) r) = 0 ∧
      p1AVal f (xP R * pb0 R) (hm ▸ pSrcVec0 R (m + 2) r) = 0 ∧
      p1AVal f (yP R * pb1 R) (hm ▸ pSrcVec0 R (m + 2) r) = 0) := by
  let b : GBlocksX R i j 1 := ((0, ((0, (aO, bO)), rOP)), (0, 0))
  let f := gBlocksToP1Var R i j 1 b
  have hzero := p1AVal_gOdom_zero_arrows R (i := i) aO bO rOP
  obtain ⟨haa_pp, hab_pp, _, _, hk1_pp⟩ := p1AVal_gOdom_ab_eval R (i := i) aO bO rOP
  have h_h1_xR_ab : ∀ (w : Fin 3) (_hw : w = 0 ∨ w = 1) (k : Fin 3) (isX : Bool) (u : Fin (KronKind.pKind i).dimSrc),
      p1AVal f (ah1 R * pA R (.kron 1 isX) rfl * pA R (.abv w k) rfl) (pSrcVec R i u) = 0 := by
    intro w hw k isX u
    have hstep : ∀ (u' : Fin (KronKind.pPrimeKind i).dimTgt),
        ((graphRaw R i).action false (ah1 R)).unop (pSrcVec R i u) = ppTgtVec R i u' →
        p1AVal f (ah1 R * pA R (.kron 1 isX) rfl * pA R (.abv w k) rfl) (pSrcVec R i u) = 0 := by
      intro u' hh1
      rw [p1AVal_mul_path, p1AVal_mul_right_only R f (ah1 R) _ (hzero .h1 rfl ⟨(fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩)]
      rw [hh1, hk1_pp isX u', map_zero, add_zero, map_mul, MulOpposite.unop_mul]
      change p1AVal f (pA R (.abv w k) rfl) (((graphRaw R i).action false (pA R (.kron 1 isX) rfl)).unop
        (((graphRaw R i).action false (ah1 R)).unop (pSrcVec R i u))) = 0
      rw [hh1, P1ZeroDiffRaw.action_pA]
      have hact := labelEnd_kron1_ppTgt R i u'
      have hpp_zero : ∀ v : Fin (KronKind.pPrimeKind i).dimSrc,
          p1AVal f (pA R (.abv w k) rfl) (ppSrcVec R i v) = 0 := fun v ↦ by
        rcases hw with rfl | rfl; exact haa_pp k v; exact hab_pp k v
      cases isX
      · rw [hact.2]
        rcases i with _ | _ | _ | m'
        · exact hpp_zero _
        · exact hpp_zero _
        · exact u'.elim0
        · dsimp only; split_ifs <;> first | exact hpp_zero _ | exact map_zero _
      · rw [hact.1]
        rcases i with _ | _ | _ | m'
        · exact hpp_zero _
        · exact hpp_zero _
        · exact u'.elim0
        · dsimp only; split_ifs <;> first | exact hpp_zero _ | exact map_zero _
    rcases i with _ | _ | _ | m'
    · exact hstep u (by rw [P1ZeroDiffRaw.action_pA]; exact labelEnd_h1_pSrc R 0 u)
    · exact hstep u (by rw [P1ZeroDiffRaw.action_pA]; exact labelEnd_h1_pSrc R 1 u)
    · exact u.elim0
    · exact hstep u (by rw [P1ZeroDiffRaw.action_pA]; exact labelEnd_h1_pSrc R (m' + 3) u)
  have h_h0_ab : ∀ (w : Fin 3) (_hw : w = 0 ∨ w = 1) (k : Fin 3) (u : Fin (KronKind.pKind i).dimTgt),
      p1AVal f (ah0 R * pA R (.abv w k) rfl) (pTgtVec R i u) = 0 := by
    intro w hw k u
    rw [p1AVal_mul_right_only R f (ah0 R) _ (hzero .h0 rfl ⟨(fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩),
      P1ZeroDiffRaw.action_pA, labelEnd_h0_pTgt]
    rcases i with _ | _ | _ | m'
    · exact map_zero _
    · exact u.elim0
    · rcases hw with rfl | rfl; exact haa_pp k 0; exact hab_pp k 0
    · exact map_zero _
  have h_xP_h1_abR : ∀ (isX : Bool) (w : Fin 3) (k : Fin 4) (x : (graphRaw R i).Carrier),
      p1AVal f (pA R (.kron 0 isX) rfl * ah1 R * pA R (.abvR w k) rfl) x = 0 := fun isX w k ↦
    p1AVal_mul_zero_of_both R f
      (p1AVal_mul_zero_of_both R f
        (hzero (.kron 0 isX) rfl ⟨(fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩)
        (hzero .h1 rfl ⟨(fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩))
      (hzero (.abvR w k) rfl ⟨(fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩)
  constructor
  · intro hi
    rcases hi with rfl | rfl
    · refine ⟨h_h1_xR_ab 0 (Or.inl rfl) 0 true 0, h_h1_xR_ab 0 (Or.inl rfl) 1 true 0,
        h_h1_xR_ab 1 (Or.inr rfl) 0 true 0, h_h1_xR_ab 1 (Or.inr rfl) 1 true 0⟩
    · refine ⟨h_h1_xR_ab 0 (Or.inl rfl) 0 true 0, h_h1_xR_ab 0 (Or.inl rfl) 1 true 0,
        h_h1_xR_ab 1 (Or.inr rfl) 0 true 0, h_h1_xR_ab 1 (Or.inr rfl) 1 true 0⟩
  · intro m hm r
    subst hm
    have hxP_pab : ∀ (isX : Bool) (w : Fin 3) (_hw : w = 0 ∨ w = 1) (k : Fin 3) (isX1 : Bool),
        p1AVal f (pA R (.kron 0 isX) rfl * (ah1 R * pA R (.kron 1 isX1) rfl * pA R (.abv w k) rfl))
          (pSrcVec0 R (m + 2) r) = 0 := by
      intro isX w hw k isX1
      rw [p1AVal_mul_right_only R f (pA R (.kron 0 isX) rfl) _
        (hzero (.kron 0 isX) rfl ⟨(fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩),
        P1ZeroDiffRaw.action_pA]
      change p1AVal f _ ((graphRaw R (m + 2)).labelEnd (.kron 0 isX) (pTgtVec R (m + 2) r)) = 0
      have hact := labelEnd_kron0_pTgt R (m + 2) r
      cases isX
      · rw [hact.2]; dsimp only; split_ifs <;> first | exact h_h1_xR_ab w hw k isX1 _ | exact map_zero _
      · rw [hact.1]; dsimp only; split_ifs <;> first | exact h_h1_xR_ab w hw k isX1 _ | exact map_zero _
    refine ⟨by change p1AVal f (ah0 R * aa R 0 + xP R * ah1 R * aaR R 0) (pSrcVec0 R (m + 2) r) = 0
               rw [p1AVal_add_path, show p1AVal f (ah0 R * aa R 0) (pSrcVec0 R (m + 2) r) = 0 from h_h0_ab 0 (Or.inl rfl) 0 r,
                 h_xP_h1_abR true 0 0, add_zero],
      by change p1AVal f (-(ah0 R * aa R 1) + xP R * ah1 R * aaR R 1) (pSrcVec0 R (m + 2) r) = 0
         rw [p1AVal_add_path, p1AVal_neg_path,
           show p1AVal f (ah0 R * aa R 1) (pSrcVec0 R (m + 2) r) = 0 from h_h0_ab 0 (Or.inl rfl) 1 r,
           neg_zero, h_xP_h1_abR true 0 1, add_zero],
      by change p1AVal f (-(ah0 R * aa R 2) + xP R * ah1 R * aaR R 2 + yP R * ah1 R * aaR R 3) (pSrcVec0 R (m + 2) r) = 0
         rw [p1AVal_add_path, p1AVal_add_path, p1AVal_neg_path,
           show p1AVal f (ah0 R * aa R 2) (pSrcVec0 R (m + 2) r) = 0 from h_h0_ab 0 (Or.inl rfl) 2 r,
           neg_zero, h_xP_h1_abR true 0 2, h_xP_h1_abR false 0 3, add_zero, add_zero],
      by change p1AVal f (ah0 R * ab R 0 + xP R * ah1 R * abR R 0) (pSrcVec0 R (m + 2) r) = 0
         rw [p1AVal_add_path, show p1AVal f (ah0 R * ab R 0) (pSrcVec0 R (m + 2) r) = 0 from h_h0_ab 1 (Or.inr rfl) 0 r,
           h_xP_h1_abR true 1 0, add_zero],
      by change p1AVal f (-(ah0 R * ab R 1) + xP R * ah1 R * abR R 1) (pSrcVec0 R (m + 2) r) = 0
         rw [p1AVal_add_path, p1AVal_neg_path,
           show p1AVal f (ah0 R * ab R 1) (pSrcVec0 R (m + 2) r) = 0 from h_h0_ab 1 (Or.inr rfl) 1 r,
           neg_zero, h_xP_h1_abR true 1 1, add_zero],
      by change p1AVal f (-(ah0 R * ab R 2) + xP R * ah1 R * abR R 2 + yP R * ah1 R * abR R 3) (pSrcVec0 R (m + 2) r) = 0
         rw [p1AVal_add_path, p1AVal_add_path, p1AVal_neg_path,
           show p1AVal f (ah0 R * ab R 2) (pSrcVec0 R (m + 2) r) = 0 from h_h0_ab 1 (Or.inr rfl) 2 r,
           neg_zero, h_xP_h1_abR true 1 2, h_xP_h1_abR false 1 3, add_zero, add_zero],
      hxP_pab true 1 (Or.inr rfl) 0 true, hxP_pab false 1 (Or.inr rfl) 1 true⟩

/-- Helper: `rel6` and `rel7_1` (plus `iota1` action) for a pure `GOdom` block when `i = 0, 1`. -/
private lemma p1AVal_d_gOdom_le1_parts {i j : ℕ} (hi : i = 0 ∨ i = 1)
    (aO bO : (SDR.twoTermComplex (R := R) (1 - 0) (leftSymKronOp R 3 (.poly 3))).X 1)
    (rOP : (kronRHomComplex R (.poly 3) (.pPrimeKind j)).X 1) :
    let f := gBlocksToP1Var R i j 1 ((0, ((0, (aO, bO)), rOP)), (0, 0))
    let r0 : Fin (pSrcDim1 i) := ⟨0, by rcases hi with rfl | rfl <;> decide⟩
    let p0 : Fin (KronKind.pPrimeKind i).dimSrc := ⟨0, by rcases hi with rfl | rfl <;> decide⟩
    (((graphRaw R i).action false (aiota1 R)).unop (pSrcVec1 R i r0) = ppSrcVec R i p0 + oSrcVec R i 1) ∧
    (∀ k : Fin 3, (p1AVal (p1VarD f) (ar6 R k) (pSrcVec1 R i r0) 5).1 0 = -(aO.1 ⟨rfl⟩ k 1)) ∧
    (∀ t : Fin (j + 3), (p1AVal (p1VarD f) (ar7_1 R) (pSrcVec1 R i r0) 6).1 t =
      if h : j ≤ t.1 ∧ t.1 < j + 3 then bO.1 ⟨rfl⟩ ⟨t.1 - j, by omega⟩ 1 else 0) := by
  let b : GBlocksX R i j 1 := ((0, ((0, (aO, bO)), rOP)), (0, 0))
  let f := gBlocksToP1Var R i j 1 b
  have hzero := p1AVal_gOdom_zero_arrows R (i := i) aO bO rOP
  obtain ⟨haa_pp, hab_pp, haa_o, hab_o, _⟩ := p1AVal_gOdom_ab_eval R (i := i) aO bO rOP
  obtain ⟨hpa0, hpa1, hpb0, hpb1⟩ := (p1AVal_gOdom_pa_pb_zero R (i := i) aO bO rOP).1 hi
  let r0 : Fin (pSrcDim1 i) := ⟨0, by rcases hi with rfl | rfl <;> decide⟩
  let p0 : Fin (KronKind.pPrimeKind i).dimSrc := ⟨0, by rcases hi with rfl | rfl <;> decide⟩
  have hgs : DifferentialGraded.gradedSign R 1 = (-1 : R) := by simp [DifferentialGraded.gradedSign]
  have hV_pSrc : p1VVal f (pSrcVec1 R i r0) = 0 := by
    rcases hi with rfl | rfl <;> exact p1VVal_gOdom_zero_verts R aO bO rOP 1 ⟨by decide, by decide⟩ _
  have hiota_act : ((graphRaw R i).action false (aiota1 R)).unop (pSrcVec1 R i r0) =
      ppSrcVec R i p0 + oSrcVec R i 1 := by
    change ((graphRaw R i).action false (ofArrow (k := R) (Q := P1V false)
      (mkA (withPin := false) .iota1 rfl))).unop _ = _
    rw [(graphRaw R i).action_ofArrow]
    rcases hi with rfl | rfl
    · funext w; change (graphRaw R 0).labelEnd .iota1 _ w = _
      by_cases hw : w = 3
      · subst hw; rw [(graphRaw R 0).labelEnd_apply_self, Pi.add_apply]
        dsimp only [ppSrcVec, oSrcVec, pSrcVec1, p0, r0]
        rw [singleV_apply_self, singleV_apply_self, singleV_apply_self]
        refine Prod.ext (funext fun u ↦ ?_) (funext fun u ↦ u.elim0)
        change (graphAct00 R 0 .iota1 rfl (Pi.single 0 1)) u = _
        fin_cases u <;> simp [graphAct00, mkLM, leftSumPair, rightSumPair, finSplitEquiv,
          kronPairVec, r1Dim0_3, Pi.single_apply]
      · rw [(graphRaw R 0).labelEnd_apply_ne hw, Pi.add_apply]
        dsimp only [ppSrcVec, oSrcVec]
        rw [singleV_apply_ne R _ hw, singleV_apply_ne R _ hw, add_zero]
    · funext w; change (graphRaw R 1).labelEnd .iota1 _ w = _
      by_cases hw : w = 3
      · subst hw; rw [(graphRaw R 1).labelEnd_apply_self, Pi.add_apply]
        dsimp only [ppSrcVec, oSrcVec, pSrcVec1, p0, r0]
        rw [singleV_apply_self, singleV_apply_self, singleV_apply_self]
        refine Prod.ext (funext fun u ↦ ?_) (funext fun u ↦ u.elim0)
        change (graphAct00 R 1 .iota1 rfl (Pi.single 0 1)) u = _
        fin_cases u <;> simp [graphAct00, mkLM, leftSumPair, rightSumPair, finSplitEquiv,
          kronPairVec, r1Dim0_3, Pi.single_apply]
      · rw [(graphRaw R 1).labelEnd_apply_ne hw, Pi.add_apply]
        dsimp only [ppSrcVec, oSrcVec]
        rw [singleV_apply_ne R _ hw, singleV_apply_ne R _ hw, add_zero]
  have hrel6 : ∀ k : Fin 3, (p1AVal (p1VarD f) (ar6 R k) (pSrcVec1 R i r0) 5).1 0 = -(aO.1 ⟨rfl⟩ k 1) := by
    intro k
    rw [p1AVal_d f (ar6 R k) (pSrcVec1_mem_deg0 R hi r0), hV_pSrc, map_zero, zero_sub]
    have hV2 : p1VVal f (((graphRaw R i).action false (ar6 R k)).unop (pSrcVec1 R i r0)) = 0 := by
      rw [P1ZeroDiffRaw.action_pA]; change p1VVal f ((graphRaw R i).labelEnd (.rel6 k) (pSrcVec1 R i r0)) = 0
      have hle : (graphRaw R i).labelEnd (.rel6 k) (pSrcVec1 R i r0) = 0 := by
        funext w; by_cases hw : w = 5
        · subst hw; rw [(graphRaw R i).labelEnd_apply_self]; rfl
        · rw [(graphRaw R i).labelEnd_apply_ne hw]; rfl
      rw [hle, map_zero]
    rw [hV2, neg_zero, zero_add]
    simp only [hgs, Int.negOnePow_zero, one_smul, neg_one_smul, Pi.neg_apply, Prod.fst_neg]
    change -(p1AVal f (liftDerivation R (p1DiagDeg (withPin := false)) (p1DiagBoundary R)
      (ofArrow (k := R) (Q := P1V false) (mkA (withPin := false) (.rel6 k) rfl))) (pSrcVec1 R i r0) 5).1 0 = _
    rw [liftDerivation_ofArrow R _ _ (p1DiagBoundary_right R)]
    have hmain : ∀ c : Fin 3, p1AVal f (aiota1 R * (aa R c - av R c) * at_ R) (pSrcVec1 R i r0) =
        singleV R (graphRaw R j) 5 (fun _ ↦ aO.1 ⟨rfl⟩ c 1, 0) := fun c ↦ by
      rw [p1AVal_mul_left_only R f _ (at_ R) (hzero .t rfl ⟨(fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩),
        p1AVal_mul_right_only R f (aiota1 R) _ (hzero .iota1 rfl ⟨(fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩),
        p1AVal_sub_path, hzero (.abv 2 c) rfl ⟨(fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩,
        sub_zero, hiota_act, map_add, haa_pp c p0, zero_add, haa_o c 1]
      exact graphRaw_t_on_4 R j _
    have hg0 : ∀ a : pathAlgebra R (P1V false), p1AVal f a (pSrcVec1 R i r0) = 0 →
        p1AVal f (a * ag R) (pSrcVec1 R i r0) = 0 := fun a ha ↦ by
      rw [p1AVal_mul_left_only R f a (ag R) (hzero .g rfl ⟨(fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩),
        ha, map_zero]
    fin_cases k
    · change -(p1AVal f (aiota1 R * (aa R 0 - av R 0) * at_ R - pa0 R * ag R) (pSrcVec1 R i r0) 5).1 0 = _
      rw [p1AVal_sub_path, hg0 _ hpa0, sub_zero, hmain 0, singleV_apply_self]; rfl
    · change -(p1AVal f (aiota1 R * (aa R 1 - av R 1) * at_ R + aM R * ag R) (pSrcVec1 R i r0) 5).1 0 = _
      rw [p1AVal_add_path, hg0 _ (hzero (.mn 0) rfl ⟨(fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩ _),
        add_zero, hmain 1, singleV_apply_self]; rfl
    · change -(p1AVal f (aiota1 R * (aa R 2 - av R 2) * at_ R - pa1 R * ag R) (pSrcVec1 R i r0) 5).1 0 = _
      rw [p1AVal_sub_path, hg0 _ hpa1, sub_zero, hmain 2, singleV_apply_self]; rfl
  have hrel7 : ∀ t : Fin (j + 3), (p1AVal (p1VarD f) (ar7_1 R) (pSrcVec1 R i r0) 6).1 t =
      if h : j ≤ t.1 ∧ t.1 < j + 3 then bO.1 ⟨rfl⟩ ⟨t.1 - j, by omega⟩ 1 else 0 := by
    intro t
    rw [p1AVal_d f (ar7_1 R) (pSrcVec1_mem_deg0 R hi r0), hV_pSrc, map_zero, zero_sub]
    have hV2 : p1VVal f (((graphRaw R i).action false (ar7_1 R)).unop (pSrcVec1 R i r0)) = 0 := by
      rw [P1ZeroDiffRaw.action_pA]; change p1VVal f ((graphRaw R i).labelEnd .rel7_1 (pSrcVec1 R i r0)) = 0
      have hle : (graphRaw R i).labelEnd .rel7_1 (pSrcVec1 R i r0) = 0 := by
        funext w; by_cases hw : w = 6
        · subst hw; rw [(graphRaw R i).labelEnd_apply_self]
          rcases hi with rfl | rfl <;> rfl
        · rw [(graphRaw R i).labelEnd_apply_ne hw]; rfl
      rw [hle, map_zero]
    rw [hV2, neg_zero, zero_add]
    simp only [hgs, Int.negOnePow_zero, one_smul, neg_one_smul, Pi.neg_apply, Prod.fst_neg]
    change -(p1AVal f (liftDerivation R (p1DiagDeg (withPin := false)) (p1DiagBoundary R)
      (ofArrow (k := R) (Q := P1V false) (mkA (withPin := false) .rel7_1 rfl))) (pSrcVec1 R i r0) 6).1 t = _
    rw [liftDerivation_ofArrow R _ _ (p1DiagBoundary_right R)]
    have hq1_0 : ∀ (a : pathAlgebra R (P1V false)) (k : Fin 3), p1AVal f a (pSrcVec1 R i r0) = 0 →
        p1AVal f (a * ag R * aq1 R k) (pSrcVec1 R i r0) = 0 := fun a k ha ↦ by
      rw [p1AVal_mul_left_only R f _ (aq1 R k) (hzero (.q 1 k) rfl ⟨(fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩),
        p1AVal_mul_left_only R f a (ag R) (hzero .g rfl ⟨(fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩),
        ha, map_zero, map_zero]
    change -(p1AVal f (aiota1 R * dot3 R (ab R) (at_ R) (aq0 R) +
      (pb0 R * ag R * aq1 R 0 - aN R * ag R * aq1 R 1 + pb1 R * ag R * aq1 R 2)) (pSrcVec1 R i r0) 6).1 t = _
    rw [p1AVal_add_path, p1AVal_add_path, p1AVal_sub_path,
      hq1_0 _ 0 hpb0, hq1_0 _ 1 (hzero (.mn 1) rfl ⟨(fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩ _),
      hq1_0 _ 2 hpb1, sub_zero, add_zero, add_zero,
      p1AVal_mul_right_only R f (aiota1 R) _ (hzero .iota1 rfl ⟨(fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩),
      hiota_act]
    have hterm : ∀ k : Fin 3,
        (p1AVal f (ab R k * at_ R * aq0 R k) (ppSrcVec R i p0 + oSrcVec R i 1) 6).1 t =
          if t.1 = j + k.1 then -(bO.1 ⟨rfl⟩ k 1) else 0 := fun k ↦ by
      rw [p1AVal_mul_left_only R f _ (aq0 R k) (hzero (.q 0 k) rfl ⟨(fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩),
        p1AVal_mul_left_only R f (ab R k) (at_ R) (hzero .t rfl ⟨(fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩),
        map_add, hab_pp k p0, zero_add, hab_o k 1, graphRaw_t_on_4, graphRaw_q0_on_5_eval]
    dsimp only [dot3]
    rw [p1AVal_add_path, p1AVal_add_path]
    change -(((p1AVal f (ab R 0 * at_ R * aq0 R 0) _ 6).1 t +
      (p1AVal f (ab R 1 * at_ R * aq0 R 1) _ 6).1 t) +
      (p1AVal f (ab R 2 * at_ R * aq0 R 2) _ 6).1 t) = _
    rw [hterm 0, hterm 1, hterm 2]
    by_cases h : j ≤ t.1 ∧ t.1 < j + 3
    · rw [dite_eq_left h]
      have hc : t.1 = j ∨ t.1 = j + 1 ∨ t.1 = j + 2 := by omega
      rcases hc with ht | ht | ht
      · rw [ite_eq_left (by omega : t.1 = j + (0 : Fin 3).1),
            ite_eq_right (by omega : ¬ (t.1 = j + (1 : Fin 3).1)),
            ite_eq_right (by omega : ¬ (t.1 = j + (2 : Fin 3).1)),
            add_zero, add_zero, neg_neg]
        exact congrArg (fun a ↦ bO.1 ⟨rfl⟩ a 1) (Fin.ext (by dsimp only; omega))
      · rw [ite_eq_right (by omega : ¬ (t.1 = j + (0 : Fin 3).1)),
            ite_eq_left (by omega : t.1 = j + (1 : Fin 3).1),
            ite_eq_right (by omega : ¬ (t.1 = j + (2 : Fin 3).1)),
            zero_add, add_zero, neg_neg]
        exact congrArg (fun a ↦ bO.1 ⟨rfl⟩ a 1) (Fin.ext (by dsimp only; omega))
      · rw [ite_eq_right (by omega : ¬ (t.1 = j + (0 : Fin 3).1)),
            ite_eq_right (by omega : ¬ (t.1 = j + (1 : Fin 3).1)),
            ite_eq_left (by omega : t.1 = j + (2 : Fin 3).1),
            zero_add, zero_add, neg_neg]
        exact congrArg (fun a ↦ bO.1 ⟨rfl⟩ a 1) (Fin.ext (by dsimp only; omega))
    · rw [dite_eq_right h,
          ite_eq_right (by omega : ¬ (t.1 = j + (0 : Fin 3).1)),
          ite_eq_right (by omega : ¬ (t.1 = j + (1 : Fin 3).1)),
          ite_eq_right (by omega : ¬ (t.1 = j + (2 : Fin 3).1)),
          add_zero, add_zero, neg_zero]
  exact ⟨hiota_act, hrel6, hrel7⟩

/-- Master Layer-F projection of a pure `GOdom` block `b = ((0, ((0, (aO, bO)), rOP)), (0, 0))` for `i = 0, 1`. -/
private lemma fSDR_p_δ_gOdom_le1 {i j : ℕ} (hi : i = 0 ∨ i = 1)
    (aO bO : (SDR.twoTermComplex (R := R) (1 - 0) (leftSymKronOp R 3 (.poly 3))).X 1)
    (rOP : (kronRHomComplex R (.poly 3) (.pPrimeKind j)).X 1)
    (d : Fin (2 * (i + j) + 1)) :
    (fSDR R i j).p 2 ((splitRest R i j).δ 1
      ((0, gBlocksELift R i j 1 ((0, ((0, (aO, bO)), rOP)), (0, 0)) 0), 0)) ⟨rfl⟩ d =
      (if h : j ≤ d.1 ∧ d.1 < j + 3 then bO.1 ⟨rfl⟩ ⟨d.1 - j, by omega⟩ 1 else 0) +
      (if h : 2 * j ≤ d.1 ∧ d.1 < 2 * j + 3 then -(aO.1 ⟨rfl⟩ ⟨d.1 - 2 * j, by omega⟩ 1) else 0) +
      (match j, rOP with
       | 0, _ | 1, _ | 2, _ => 0
       | n + 3, rOP =>
         if h : n + 6 ≤ d.1 ∧ d.1 < 2 * n + 6 then
           (rOP.1 ⟨rfl⟩).2 1 ⟨2 * n + 5 - d.1, by change 2 * n + 5 - d.1 < n; omega⟩
         else 0) := by
  let b : GBlocksX R i j 1 := ((0, ((0, (aO, bO)), rOP)), (0, 0))
  let f := gBlocksToP1Var R i j 1 b
  have hf_eq : restToP1Var R i j 1 ((0, gBlocksELift R i j 1 b 0), 0) = f := rfl
  let r0 : Fin (pSrcDim1 i) := ⟨0, by rcases hi with rfl | rfl <;> decide⟩
  obtain ⟨hiota_act, hrel6, hrel7⟩ := p1AVal_d_gOdom_le1_parts R hi aO bO rOP
  obtain rfl | rfl | rfl | ⟨n, rfl⟩ : j = 0 ∨ j = 1 ∨ j = 2 ∨ ∃ n, j = n + 3 := by
    rcases j with _ | _ | _ | n
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr ⟨n, rfl⟩))
  · rw [fSDR_p_δ_le1_le2 R hi (by omega), hf_eq]
    have h7 : (if h : d.1 < 0 + 3 then (p1AVal (p1VarD f) (ar7_1 R) (pSrcVec1 R i r0) 6).1 ⟨d.1, h⟩ else 0) =
        if h : 0 ≤ d.1 ∧ d.1 < 0 + 3 then bO.1 ⟨rfl⟩ ⟨d.1 - 0, by omega⟩ 1 else 0 := by
      by_cases h1 : d.1 < 0 + 3
      · rw [dite_eq_left h1, hrel7, dite_eq_left (by omega)]
      · rw [dite_eq_right h1, dite_eq_right (by omega)]
    have h6 : (if h : 2 * 0 ≤ d.1 then (p1AVal (p1VarD f) (ar6 R ⟨d.1 - 2 * 0, by omega⟩) (pSrcVec1 R i r0) 5).1 0 else 0) =
        if h : 2 * 0 ≤ d.1 ∧ d.1 < 2 * 0 + 3 then -(aO.1 ⟨rfl⟩ ⟨d.1 - 2 * 0, by omega⟩ 1) else 0 := by
      have hd : d.1 < 2 * 0 + 3 := by have := d.2; rcases hi with rfl | rfl <;> omega
      rw [dite_eq_left (by omega), hrel6, dite_eq_left (by omega)]
    exact (congrArg₂ (· + ·) h7 h6).trans (add_zero _).symm
  · rw [fSDR_p_δ_le1_le2 R hi (by omega), hf_eq]
    have h7 : (if h : d.1 < 1 + 3 then (p1AVal (p1VarD f) (ar7_1 R) (pSrcVec1 R i r0) 6).1 ⟨d.1, h⟩ else 0) =
        if h : 1 ≤ d.1 ∧ d.1 < 1 + 3 then bO.1 ⟨rfl⟩ ⟨d.1 - 1, by omega⟩ 1 else 0 := by
      by_cases h1 : d.1 < 1 + 3
      · rw [dite_eq_left h1, hrel7]
      · rw [dite_eq_right h1, dite_eq_right (by omega)]
    have h6 : (if h : 2 * 1 ≤ d.1 then (p1AVal (p1VarD f) (ar6 R ⟨d.1 - 2 * 1, by omega⟩) (pSrcVec1 R i r0) 5).1 0 else 0) =
        if h : 2 * 1 ≤ d.1 ∧ d.1 < 2 * 1 + 3 then -(aO.1 ⟨rfl⟩ ⟨d.1 - 2 * 1, by omega⟩ 1) else 0 := by
      have hd : d.1 < 2 * 1 + 3 := by have := d.2; rcases hi with rfl | rfl <;> omega
      by_cases h1 : 2 * 1 ≤ d.1
      · rw [dite_eq_left h1, hrel6, dite_eq_left (by omega)]
      · rw [dite_eq_right h1, dite_eq_right (by omega)]
    exact (congrArg₂ (· + ·) h7 h6).trans (add_zero _).symm
  · rw [fSDR_p_δ_le1_le2 R hi (by omega), hf_eq]
    have h7 : (if h : d.1 < 2 + 3 then (p1AVal (p1VarD f) (ar7_1 R) (pSrcVec1 R i r0) 6).1 ⟨d.1, h⟩ else 0) =
        if h : 2 ≤ d.1 ∧ d.1 < 2 + 3 then bO.1 ⟨rfl⟩ ⟨d.1 - 2, by omega⟩ 1 else 0 := by
      by_cases h1 : d.1 < 2 + 3
      · rw [dite_eq_left h1, hrel7]
      · rw [dite_eq_right h1, dite_eq_right (by omega)]
    have h6 : (if h : 2 * 2 ≤ d.1 then (p1AVal (p1VarD f) (ar6 R ⟨d.1 - 2 * 2, by omega⟩) (pSrcVec1 R i r0) 5).1 0 else 0) =
        if h : 2 * 2 ≤ d.1 ∧ d.1 < 2 * 2 + 3 then -(aO.1 ⟨rfl⟩ ⟨d.1 - 2 * 2, by omega⟩ 1) else 0 := by
      have hd : d.1 < 2 * 2 + 3 := by have := d.2; rcases hi with rfl | rfl <;> omega
      by_cases h1 : 2 * 2 ≤ d.1
      · rw [dite_eq_left h1, hrel6, dite_eq_left (by omega)]
      · rw [dite_eq_right h1, dite_eq_right (by omega)]
    exact (congrArg₂ (· + ·) h7 h6).trans (add_zero _).symm
  · rw [fSDR_p_δ_le1_ge3 R hi, hf_eq]
    have hgs : DifferentialGraded.gradedSign R 1 = (-1 : R) := by simp [DifferentialGraded.gradedSign]
    have hV_pSrc : p1VVal f (pSrcVec1 R i r0) = 0 := by
      rcases hi with rfl | rfl <;> exact p1VVal_gOdom_zero_verts R aO bO rOP 1 ⟨by decide, by decide⟩ _
    have hiota : ∀ k : Fin n, (p1AVal (p1VarD f) (aiota1 R) (pSrcVec1 R i r0) 3).2 k = (rOP.1 ⟨rfl⟩).2 1 k := by
      intro k
      rw [p1AVal_d f (aiota1 R) (pSrcVec1_mem_deg0 R hi r0), hV_pSrc, map_zero, zero_sub]
      change ((DifferentialGraded.gradedSign R 1 •
        (-(p1VVal f (((graphRaw R i).action false (aiota1 R)).unop (pSrcVec1 R i r0))) +
          (0 : ℤ).negOnePow • p1AVal f (liftDerivation R (p1DiagDeg (withPin := false)) (p1DiagBoundary R)
            (ofArrow (k := R) (Q := P1V false) (mkA (withPin := false) .iota1 rfl))) (pSrcVec1 R i r0))) 3).2 k = _
      rw [liftDerivation_ofArrow R _ _ (p1DiagBoundary_right R)]
      change ((DifferentialGraded.gradedSign R 1 • (-(p1VVal f _) + (0 : ℤ).negOnePow • p1AVal f 0 _)) 3).2 k = _
      have hnn : ∀ z : (graphRaw R (n + 3)).Carrier, (-1 : R) • (-z) = z := fun z ↦ by
        rw [neg_one_smul, neg_neg]
      rw [p1AVal_zero_path, smul_zero, add_zero, hgs, hnn, hiota_act, map_add,
        p1VVal_gOdom_ppSrc_zero, zero_add]
      exact p1VVal_gOdom_oSrc_deg1 R aO bO rOP 1 k
    dsimp only
    by_cases h1 : d.1 < n + 6
    · rw [dite_eq_left h1, hrel7,
          dite_eq_right (by omega : ¬ (2 * (n + 3) ≤ d.1 ∧ d.1 < 2 * (n + 3) + 3)),
          dite_eq_right (by omega : ¬ (n + 6 ≤ d.1 ∧ d.1 < 2 * n + 6)),
          add_zero, add_zero]
    · rw [dite_eq_right h1]
      by_cases h2 : d.1 < 2 * n + 6
      · rw [dite_eq_left h2, hiota,
            dite_eq_right (by omega : ¬ (n + 3 ≤ d.1 ∧ d.1 < n + 3 + 3)),
            dite_eq_right (by omega : ¬ (2 * (n + 3) ≤ d.1 ∧ d.1 < 2 * (n + 3) + 3)),
            dite_eq_left (by omega : n + 6 ≤ d.1 ∧ d.1 < 2 * n + 6),
            add_zero, zero_add]
      · have hd : d.1 < 2 * (n + 3) + 3 := by have := d.2; rcases hi with rfl | rfl <;> omega
        rw [dite_eq_right h2, hrel6,
            dite_eq_right (by omega : ¬ (n + 3 ≤ d.1 ∧ d.1 < n + 3 + 3)),
            dite_eq_left (by omega : 2 * (n + 3) ≤ d.1 ∧ d.1 < 2 * (n + 3) + 3),
            dite_eq_right (by omega : ¬ (n + 6 ≤ d.1 ∧ d.1 < 2 * n + 6)),
            zero_add, add_zero]
        exact congrArg (fun a ↦ -(aO.1 ⟨rfl⟩ a 1)) (Fin.ext (by dsimp only; omega))

/-- Helper: action of `iotaR0`, `iotaRX`, `iotaRY`, `iota00`, `iota01` on `pSrcVec0 (m + 2) r`. -/
private lemma graphRaw_iotas_on_pSrcVec0 (m : ℕ) (r : Fin (m + 1)) :
    ((graphRaw R (m + 2)).action false (aiotaR0 R)).unop (pSrcVec0 R (m + 2) r) =
      (if r.1 = 0 then oSrcVec R (m + 2) 0 else 0) ∧
    ((graphRaw R (m + 2)).action false (aiotaRX R)).unop (pSrcVec0 R (m + 2) r) = 0 ∧
    ((graphRaw R (m + 2)).action false (aiotaRY R)).unop (pSrcVec0 R (m + 2) r) =
      (match m with | 0 => -(ppSrcVec R 2 0) | _ + 1 => 0) ∧
    (∃ v : Fin (KronKind.pPrimeKind (m + 2)).dimTgt → R,
      ((graphRaw R (m + 2)).action false (aiota00 R)).unop (pSrcVec0 R (m + 2) r) =
        ∑ u, v u • ppTgtVec R (m + 2) u) ∧
    (∃ v : Fin (KronKind.pPrimeKind (m + 2)).dimTgt → R,
      ((graphRaw R (m + 2)).action false (aiota01 R)).unop (pSrcVec0 R (m + 2) r) =
        ∑ u, v u • ppTgtVec R (m + 2) u) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change ((graphRaw R (m + 2)).action false (ofArrow (k := R) (Q := P1V false)
      (mkA (withPin := false) .iotaR0 rfl))).unop _ = _
    rw [(graphRaw R (m + 2)).action_ofArrow]
    funext w; change (graphRaw R (m + 2)).labelEnd .iotaR0 _ w = _
    by_cases hw : w = 3
    · subst hw; rw [(graphRaw R (m + 2)).labelEnd_apply_self]
      rcases m with _ | m'
      · fin_cases r; simp only [↓reduceIte]
        dsimp only [oSrcVec]; rw [singleV_apply_self]
        refine Prod.ext (funext fun u ↦ ?_) (funext fun u ↦ u.elim0)
        change (graphAct10 R 2 .iotaR0 rfl ((pSrcVec0 R 2 0 0).2)) u = _
        dsimp only [pSrcVec0]; rw [singleV_apply_self]
        fin_cases u <;> simp [graphAct10, mkLM, rightSumPair, finSplitEquiv, r1Dim0_3, Pi.single_apply]
      · by_cases hr : r.1 = 0
        · simp only [hr, ↓reduceIte]; dsimp only [oSrcVec]; rw [singleV_apply_self]
          refine Prod.ext (funext fun u ↦ ?_) (funext fun u ↦ rfl)
          change (graphAct10 R (m' + 3) .iotaR0 rfl ((pSrcVec0 R (m' + 3) r 0).2)) u = _
          dsimp only [pSrcVec0]; rw [singleV_apply_self]
          have hr0 : r = 0 := Fin.ext hr; subst hr0
          fin_cases u <;> simp [graphAct10, mkLM, rightSumPair, finSplitEquiv, r1Dim0_3, Pi.single_apply]
        · simp only [hr, ↓reduceIte, Pi.zero_apply]
          refine Prod.ext (funext fun u ↦ ?_) (funext fun u ↦ rfl)
          change (graphAct10 R (m' + 3) .iotaR0 rfl ((pSrcVec0 R (m' + 3) r 0).2)) u = 0
          dsimp only [pSrcVec0]; rw [singleV_apply_self]
          have hr0 : (0 : Fin (m' + 2)) ≠ r := fun h ↦ hr (congrArg Fin.val h).symm
          dsimp only [graphAct10, mkLM, LinearMap.coe_mk, AddHom.coe_mk]
          simp [hr0]
    · rw [(graphRaw R (m + 2)).labelEnd_apply_ne hw]
      split_ifs <;> simp [oSrcVec, singleV_apply_ne R _ hw]
  · change ((graphRaw R (m + 2)).action false (ofArrow (k := R) (Q := P1V false)
      (mkA (withPin := false) .iotaRX rfl))).unop _ = 0
    rw [(graphRaw R (m + 2)).action_ofArrow]
    funext w; change (graphRaw R (m + 2)).labelEnd .iotaRX _ w = 0
    by_cases hw : w = 3
    · subst hw; rw [(graphRaw R (m + 2)).labelEnd_apply_self]; rfl
    · rw [(graphRaw R (m + 2)).labelEnd_apply_ne hw]
  · change ((graphRaw R (m + 2)).action false (ofArrow (k := R) (Q := P1V false)
      (mkA (withPin := false) .iotaRY rfl))).unop _ = _
    rw [(graphRaw R (m + 2)).action_ofArrow]
    rcases m with _ | m'
    · fin_cases r; funext w; change (graphRaw R 2).labelEnd .iotaRY _ w = (-ppSrcVec R 2 0) w
      by_cases hw : w = 3
      · subst hw; rw [(graphRaw R 2).labelEnd_apply_self, Pi.neg_apply]
        dsimp only [ppSrcVec]; rw [singleV_apply_self]
        refine Prod.ext (funext fun u ↦ ?_) (funext fun u ↦ u.elim0)
        change (graphAct10 R 2 .iotaRY rfl ((pSrcVec0 R 2 0 0).2)) u = _
        dsimp only [pSrcVec0]; rw [singleV_apply_self]
        fin_cases u <;> simp [graphAct10, mkLM, leftSumPair, finSplitEquiv, kronPairVec, r1Dim0_3, Pi.single_apply]
      · rw [(graphRaw R 2).labelEnd_apply_ne hw, Pi.neg_apply, ppSrcVec, singleV_apply_ne R _ hw, neg_zero]
    · funext w; change (graphRaw R (m' + 3)).labelEnd .iotaRY _ w = 0
      by_cases hw : w = 3
      · subst hw; rw [(graphRaw R (m' + 3)).labelEnd_apply_self]; rfl
      · rw [(graphRaw R (m' + 3)).labelEnd_apply_ne hw]
  · rcases m with _ | m'
    · refine ⟨0, ?_⟩
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero]
      change ((graphRaw R 2).action false (ofArrow (k := R) (Q := P1V false)
        (mkA (withPin := false) .iota00 rfl))).unop _ = 0
      rw [(graphRaw R 2).action_ofArrow]
      funext w; change (graphRaw R 2).labelEnd .iota00 _ w = 0
      by_cases hw : w = 2
      · subst hw; rw [(graphRaw R 2).labelEnd_apply_self]; rfl
      · rw [(graphRaw R 2).labelEnd_apply_ne hw]
    · refine ⟨fun u ↦ if u.1 = 2 * r.1 then 1 else 0, ?_⟩
      change ((graphRaw R (m' + 3)).action false (ofArrow (k := R) (Q := P1V false)
        (mkA (withPin := false) .iota00 rfl))).unop _ = _
      rw [(graphRaw R (m' + 3)).action_ofArrow]
      funext w; change (graphRaw R (m' + 3)).labelEnd .iota00 _ w = _
      rw [Finset.sum_apply]
      by_cases hw : w = 2
      · subst hw; rw [(graphRaw R (m' + 3)).labelEnd_apply_self]
        refine Prod.ext (funext fun t ↦ ?_) (funext fun t ↦ ?_)
        · change (graphAct00 R (m' + 3) .iota00 rfl ((pSrcVec0 R (m' + 3) r 0).1)) t = _
          simp only [Prod.fst_sum, Finset.sum_apply, Pi.smul_apply, Prod.smul_fst, smul_eq_mul]
          symm; refine Finset.sum_eq_zero fun u _ ↦ ?_
          dsimp only [ppTgtVec]; rw [singleV_apply_self]
          change _ * (leftSumPair R (kronPairVec R (.pPrimeKind (m' + 3)) (graphDim_r2 (m' + 3)).1 (graphDim_r2 (m' + 3)).2 u)).1 t = 0
          simp [leftSumPair, kronPairVec, KronKind.pPrimeKind, finSplitEquiv, r1Dim0_2]
        · change (graphAct11 R (m' + 3) .iota00 rfl ((pSrcVec0 R (m' + 3) r 0).2)) t = _
          dsimp only [pSrcVec0]; rw [singleV_apply_self]
          dsimp only [graphAct11, mkLM, LinearMap.coe_mk, AddHom.coe_mk]
          simp only [Prod.snd_sum, Finset.sum_apply, Pi.smul_apply, Prod.smul_snd, smul_eq_mul]
          rw [Finset.sum_eq_single t]
          · dsimp only [ppTgtVec]; rw [singleV_apply_self]
            have h1 : (leftSumPair R (c := 3) (kronPairVec R (.pPrimeKind (m' + 3)) (graphDim_r2 (m' + 3)).1 (graphDim_r2 (m' + 3)).2 t)).2 t = 1 := by
              simp [leftSumPair, kronPairVec, KronKind.pPrimeKind, Pi.single_apply]
            rw [h1, mul_one]; simp only [Pi.single_apply, Fin.ext_iff]
            split_ifs <;> first | rfl | omega
          · intro u _ hut
            dsimp only [ppTgtVec]; rw [singleV_apply_self]
            have h0 : (leftSumPair R (c := 3) (kronPairVec R (.pPrimeKind (m' + 3)) (graphDim_r2 (m' + 3)).1 (graphDim_r2 (m' + 3)).2 u)).2 t = 0 := by
              simp [leftSumPair, kronPairVec, KronKind.pPrimeKind, Pi.single_apply, Fin.ext_iff]
              intro h; exact absurd (Fin.ext h) hut.symm
            rw [h0, mul_zero]
          · intro ha; exact absurd (Finset.mem_univ _) ha
      · rw [(graphRaw R (m' + 3)).labelEnd_apply_ne hw]
        symm; refine Finset.sum_eq_zero fun u _ ↦ ?_
        dsimp only [ppTgtVec]; rw [Pi.smul_apply, singleV_apply_ne R _ hw, smul_zero]
  · rcases m with _ | m'
    · refine ⟨0, ?_⟩
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero]
      change ((graphRaw R 2).action false (ofArrow (k := R) (Q := P1V false)
        (mkA (withPin := false) .iota01 rfl))).unop _ = 0
      rw [(graphRaw R 2).action_ofArrow]
      funext w; change (graphRaw R 2).labelEnd .iota01 _ w = 0
      by_cases hw : w = 2
      · subst hw; rw [(graphRaw R 2).labelEnd_apply_self]; rfl
      · rw [(graphRaw R 2).labelEnd_apply_ne hw]
    · refine ⟨fun u ↦ if u.1 = 2 * r.1 + 1 then 1 else 0, ?_⟩
      change ((graphRaw R (m' + 3)).action false (ofArrow (k := R) (Q := P1V false)
        (mkA (withPin := false) .iota01 rfl))).unop _ = _
      rw [(graphRaw R (m' + 3)).action_ofArrow]
      funext w; change (graphRaw R (m' + 3)).labelEnd .iota01 _ w = _
      rw [Finset.sum_apply]
      by_cases hw : w = 2
      · subst hw; rw [(graphRaw R (m' + 3)).labelEnd_apply_self]
        refine Prod.ext (funext fun t ↦ ?_) (funext fun t ↦ ?_)
        · change (graphAct00 R (m' + 3) .iota01 rfl ((pSrcVec0 R (m' + 3) r 0).1)) t = _
          simp only [Prod.fst_sum, Finset.sum_apply, Pi.smul_apply, Prod.smul_fst, smul_eq_mul]
          symm; refine Finset.sum_eq_zero fun u _ ↦ ?_
          dsimp only [ppTgtVec]; rw [singleV_apply_self]
          change _ * (leftSumPair R (kronPairVec R (.pPrimeKind (m' + 3)) (graphDim_r2 (m' + 3)).1 (graphDim_r2 (m' + 3)).2 u)).1 t = 0
          simp [leftSumPair, kronPairVec, KronKind.pPrimeKind, finSplitEquiv, r1Dim0_2]
        · change (graphAct11 R (m' + 3) .iota01 rfl ((pSrcVec0 R (m' + 3) r 0).2)) t = _
          dsimp only [pSrcVec0]; rw [singleV_apply_self]
          dsimp only [graphAct11, mkLM, LinearMap.coe_mk, AddHom.coe_mk]
          simp only [Prod.snd_sum, Finset.sum_apply, Pi.smul_apply, Prod.smul_snd, smul_eq_mul]
          rw [Finset.sum_eq_single t]
          · dsimp only [ppTgtVec]; rw [singleV_apply_self]
            have h1 : (leftSumPair R (c := 3) (kronPairVec R (.pPrimeKind (m' + 3)) (graphDim_r2 (m' + 3)).1 (graphDim_r2 (m' + 3)).2 t)).2 t = 1 := by
              simp [leftSumPair, kronPairVec, KronKind.pPrimeKind, Pi.single_apply]
            rw [h1, mul_one]; simp only [Pi.single_apply, Fin.ext_iff]
            split_ifs <;> first | rfl | omega
          · intro u _ hut
            dsimp only [ppTgtVec]; rw [singleV_apply_self]
            have h0 : (leftSumPair R (c := 3) (kronPairVec R (.pPrimeKind (m' + 3)) (graphDim_r2 (m' + 3)).1 (graphDim_r2 (m' + 3)).2 u)).2 t = 0 := by
              simp [leftSumPair, kronPairVec, KronKind.pPrimeKind, Pi.single_apply, Fin.ext_iff]
              intro h; exact absurd (Fin.ext h) hut.symm
            rw [h0, mul_zero]
          · intro ha; exact absurd (Finset.mem_univ _) ha
      · rw [(graphRaw R (m' + 3)).labelEnd_apply_ne hw]
        symm; refine Finset.sum_eq_zero fun u _ ↦ ?_
        dsimp only [ppTgtVec]; rw [Pi.smul_apply, singleV_apply_ne R _ hw, smul_zero]

/-- Helper: `rel6S` and `rel7S` evaluation for a pure `GOdom` block when `i = m + 2` and `aO k 0 = 0`. -/
private lemma p1AVal_d_gOdom_succ2_rel6S_rel7S {m j : ℕ}
    (aO bO : (SDR.twoTermComplex (R := R) (1 - 0) (leftSymKronOp R 3 (.poly 3))).X 1)
    (rOP : (kronRHomComplex R (.poly 3) (.pPrimeKind j)).X 1)
    (haO0 : ∀ k : Fin 3, aO.1 ⟨rfl⟩ k 0 = 0)
    (r : Fin (m + 1)) :
    let f := gBlocksToP1Var R (m + 2) j 1 ((0, ((0, (aO, bO)), rOP)), (0, 0))
    (∀ k : Fin 5, (p1AVal (p1VarD f) (pA R (.rel6S k) rfl) (pSrcVec0 R (m + 2) r) 5).1 0 = 0) ∧
    (∀ (isX : Bool) (u : Fin (j + 4)),
      (p1AVal (p1VarD f) (pA R (.rel7S isX) rfl) (pSrcVec0 R (m + 2) r) 7).1 u =
        if isX then (if h : r.1 = 0 ∧ j ≤ u.1 ∧ u.1 < j + 3 then bO.1 ⟨rfl⟩ ⟨u.1 - j, by omega⟩ 0 else 0)
        else 0) := by
  let b : GBlocksX R (m + 2) j 1 := ((0, ((0, (aO, bO)), rOP)), (0, 0))
  let f := gBlocksToP1Var R (m + 2) j 1 b
  have hzero := p1AVal_gOdom_zero_arrows R (i := m + 2) aO bO rOP
  obtain ⟨haa_pp, hab_pp, haa_o, hab_o, _⟩ := p1AVal_gOdom_ab_eval R (i := m + 2) aO bO rOP
  obtain ⟨hspa0, hspa1, hspa2, hspb0, hspb1, hspb2, hxPpb0, hyPpb1⟩ :=
    (p1AVal_gOdom_pa_pb_zero R (i := m + 2) aO bO rOP).2 m rfl r
  obtain ⟨hiR0_act, hiRX_act, hiRY_act, ⟨v00, hi00_act⟩, ⟨v01, hi01_act⟩⟩ := graphRaw_iotas_on_pSrcVec0 R m r
  have hgs : DifferentialGraded.gradedSign R 1 = (-1 : R) := by simp [DifferentialGraded.gradedSign]
  have hneg1 : ((1 : ℤ).negOnePow : ℤˣ) = -1 := by decide
  have hV_pSrc : p1VVal f (pSrcVec0 R (m + 2) r) = 0 :=
    p1VVal_gOdom_zero_verts R aO bO rOP 0 ⟨by decide, by decide⟩ _
  have hm : ∀ {a c : pathAlgebra R (P1V false)},
      (∀ x, p1AVal f a x = 0) → (∀ x, p1AVal f c x = 0) → ∀ x, p1AVal f (a * c) x = 0 :=
    fun ha hc ↦ p1AVal_mul_zero_of_both R f ha hc
  -- Helper: `aiota* * (aa - av) * at_` all vanish at `pSrcVec0` (because `aO k 0 = 0`!)
  have hiR0_aa : ∀ k : Fin 3, p1AVal f (aiotaR0 R * (aa R k - av R k) * at_ R) (pSrcVec0 R (m + 2) r) = 0 := fun k ↦ by
    rw [p1AVal_mul_left_only R f _ (at_ R) (hzero .t rfl ⟨(fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩),
      p1AVal_mul_right_only R f (aiotaR0 R) _ (hzero .iotaR0 rfl ⟨(fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩),
      p1AVal_sub_path, hzero (.abv 2 k) rfl ⟨(fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩,
      sub_zero, hiR0_act]
    split_ifs
    · rw [haa_o k 0, haO0 k]; have hz : singleV R (graphRaw R j) 4 (fun _ ↦ (0 : R), 0) = 0 := map_zero _
      rw [hz, map_zero]
    · rw [map_zero, map_zero]
  have hiRX_aa : ∀ k : Fin 3, p1AVal f (aiotaRX R * (aa R k - av R k) * at_ R) (pSrcVec0 R (m + 2) r) = 0 := fun k ↦ by
    rw [p1AVal_mul_left_only R f _ (at_ R) (hzero .t rfl ⟨(fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩),
      p1AVal_mul_right_only R f (aiotaRX R) _ (hzero .iotaRX rfl ⟨(fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩),
      hiRX_act, map_zero, map_zero]
  have hiRY_aa : ∀ k : Fin 3, p1AVal f (aiotaRY R * (aa R k - av R k) * at_ R) (pSrcVec0 R (m + 2) r) = 0 := fun k ↦ by
    rw [p1AVal_mul_left_only R f _ (at_ R) (hzero .t rfl ⟨(fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩),
      p1AVal_mul_right_only R f (aiotaRY R) _ (hzero .iotaRY rfl ⟨(fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩),
      p1AVal_sub_path, hzero (.abv 2 k) rfl ⟨(fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩,
      sub_zero, hiRY_act]
    rcases m with _ | m'
    · rw [map_neg, haa_pp k 0, neg_zero, map_zero]
    · rw [map_zero, map_zero]
  have htermR_0 : ∀ (l1 : P1Label) (h1 : l1.isPin = false) (k : Fin 4),
      (∀ a, l1 ≠ .abv 0 a) → (∀ a, l1 ≠ .abv 1 a) → (∀ isX, l1 ≠ .kron 1 isX) →
      ∀ x, p1AVal f (pA R l1 h1 * (aaR R k - avR R k) * at_ R) x = 0 := fun l1 h1 k ha1 ha2 hk1 ↦
    hm (hm (hzero l1 h1 ⟨ha1, ha2, hk1⟩)
      (p1AVal_sub_zero R f (hzero (.abvR 0 k) rfl ⟨(fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩)
        (hzero (.abvR 2 k) rfl ⟨(fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩)))
      (hzero .t rfl ⟨(fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩)
  -- Helper: `p1AVal (p1VarD f) (rel6S k) (pSrcVec0) = 0` for all `k : Fin 5`!
  have hrel6S : ∀ k : Fin 5, (p1AVal (p1VarD f) (pA R (.rel6S k) rfl) (pSrcVec0 R (m + 2) r) 5).1 0 = 0 := by
    intro k
    rw [p1AVal_d f (pA R (.rel6S k) rfl) (pSrcVec0_mem_deg1 R m r), hV_pSrc, map_zero, zero_sub]
    have hV2 : p1VVal f (((graphRaw R (m + 2)).action false (pA R (.rel6S k) rfl)).unop (pSrcVec0 R (m + 2) r)) = 0 := by
      rw [P1ZeroDiffRaw.action_pA]; change p1VVal f ((graphRaw R (m + 2)).labelEnd (.rel6S k) _) = 0
      have hle : (graphRaw R (m + 2)).labelEnd (.rel6S k) (pSrcVec0 R (m + 2) r) = 0 := by
        funext w; by_cases hw : w = 5
        · subst hw; rw [(graphRaw R (m + 2)).labelEnd_apply_self]; rfl
        · rw [(graphRaw R (m + 2)).labelEnd_apply_ne hw]; rfl
      rw [hle, map_zero]
    rw [hV2, neg_zero, zero_add]
    simp only [hgs, hneg1, Units.neg_smul, one_smul, neg_one_smul, neg_neg]
    change (p1AVal f (liftDerivation R (p1DiagDeg (withPin := false)) (p1DiagBoundary R)
      (ofArrow (k := R) (Q := P1V false) (mkA (withPin := false) (.rel6S k) rfl))) (pSrcVec0 R (m + 2) r) 5).1 0 = 0
    rw [liftDerivation_ofArrow R _ _ (p1DiagBoundary_right R)]
    have hg0 : ∀ a : pathAlgebra R (P1V false), p1AVal f a (pSrcVec0 R (m + 2) r) = 0 →
        p1AVal f (a * ag R) (pSrcVec0 R (m + 2) r) = 0 := fun a ha ↦ by
      rw [p1AVal_mul_left_only R f a (ag R) (hzero .g rfl ⟨(fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩),
        ha, map_zero]
    have hx6 : ∀ (isX : Bool) (c : Fin 3),
        p1AVal f (pA R (.kron 0 isX) rfl * ar6 R c) (pSrcVec0 R (m + 2) r) = 0 := fun isX c ↦
      hm (hzero (.kron 0 isX) rfl ⟨(fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩)
        (hzero (.rel6 c) rfl ⟨(fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩) _
    fin_cases k
    · change (p1AVal f (yP R * ar6 R 0 - (-(aiotaRY R * (aa R 0 - av R 0) * at_ R) +
        aiota00 R * (aaR R 0 - avR R 0) * at_ R - spa0 R * ag R)) (pSrcVec0 R (m + 2) r) 5).1 0 = 0
      rw [p1AVal_sub_path, hx6 false 0, zero_sub, p1AVal_sub_path, hg0 _ hspa0, sub_zero,
        p1AVal_add_path, p1AVal_neg_path, hiRY_aa 0, htermR_0 .iota00 rfl 0 (fun _ ↦ P1Label.noConfusion) (fun _ ↦ P1Label.noConfusion) (fun _ ↦ P1Label.noConfusion)]
      simp
    · change (p1AVal f (yP R * ar6 R 1 - (-(aiotaRY R * (aa R 1 - av R 1) * at_ R) -
        aiota00 R * (aaR R 1 - avR R 1) * at_ R + aiotaR0 R * (aa R 0 - av R 0) * at_ R +
        aiota01 R * (aaR R 0 - avR R 0) * at_ R + aMR R false * ag R)) (pSrcVec0 R (m + 2) r) 5).1 0 = 0
      rw [p1AVal_sub_path, hx6 false 1, zero_sub, p1AVal_add_path,
        hg0 _ (hzero (.mnR 0 false) rfl ⟨fun _ ↦ P1Label.noConfusion, fun _ ↦ P1Label.noConfusion, fun _ ↦ P1Label.noConfusion⟩ _), add_zero,
        p1AVal_add_path, htermR_0 .iota01 rfl 0 (fun _ ↦ P1Label.noConfusion) (fun _ ↦ P1Label.noConfusion) (fun _ ↦ P1Label.noConfusion), add_zero,
        p1AVal_add_path, hiR0_aa 0, add_zero, p1AVal_sub_path,
        htermR_0 .iota00 rfl 1 (fun _ ↦ P1Label.noConfusion) (fun _ ↦ P1Label.noConfusion) (fun _ ↦ P1Label.noConfusion), sub_zero,
        p1AVal_neg_path, hiRY_aa 1]; simp
    · change (p1AVal f (xP R * ar6 R 1 - (-(aiotaRX R * (aa R 1 - av R 1) * at_ R) +
        aiota01 R * (aaR R 2 - avR R 2) * at_ R - aiotaR0 R * (aa R 2 - av R 2) * at_ R +
        aiota00 R * (aaR R 3 - avR R 3) * at_ R + aMR R true * ag R)) (pSrcVec0 R (m + 2) r) 5).1 0 = 0
      rw [p1AVal_sub_path, hx6 true 1, zero_sub, p1AVal_add_path,
        hg0 _ (hzero (.mnR 0 true) rfl ⟨fun _ ↦ P1Label.noConfusion, fun _ ↦ P1Label.noConfusion, fun _ ↦ P1Label.noConfusion⟩ _), add_zero,
        p1AVal_add_path, htermR_0 .iota00 rfl 3 (fun _ ↦ P1Label.noConfusion) (fun _ ↦ P1Label.noConfusion) (fun _ ↦ P1Label.noConfusion), add_zero,
        p1AVal_sub_path, hiR0_aa 2, sub_zero, p1AVal_add_path,
        htermR_0 .iota01 rfl 2 (fun _ ↦ P1Label.noConfusion) (fun _ ↦ P1Label.noConfusion) (fun _ ↦ P1Label.noConfusion), add_zero,
        p1AVal_neg_path, hiRX_aa 1]; simp
    · change (p1AVal f (xP R * ar6 R 2 - (-(aiotaRX R * (aa R 2 - av R 2) * at_ R) +
        aiota01 R * (aaR R 3 - avR R 3) * at_ R - spa2 R * ag R)) (pSrcVec0 R (m + 2) r) 5).1 0 = 0
      rw [p1AVal_sub_path, hx6 true 2, zero_sub, p1AVal_sub_path, hg0 _ hspa2, sub_zero,
        p1AVal_add_path, htermR_0 .iota01 rfl 3 (fun _ ↦ P1Label.noConfusion) (fun _ ↦ P1Label.noConfusion) (fun _ ↦ P1Label.noConfusion), add_zero,
        p1AVal_neg_path, hiRX_aa 2]; simp
    · change (p1AVal f (xP R * ar6 R 0 - yP R * ar6 R 2 - (-(aiotaRX R * (aa R 0 - av R 0) * at_ R) +
        aiotaRY R * (aa R 2 - av R 2) * at_ R + aiota01 R * (aaR R 1 - avR R 1) * at_ R -
        aiotaR0 R * (aa R 1 - av R 1) * at_ R + aiota00 R * (aaR R 2 - avR R 2) * at_ R -
        spa1 R * ag R)) (pSrcVec0 R (m + 2) r) 5).1 0 = 0
      rw [p1AVal_sub_path, p1AVal_sub_path, hx6 true 0, hx6 false 2, sub_self, zero_sub,
        p1AVal_sub_path, hg0 _ hspa1, sub_zero, p1AVal_add_path,
        htermR_0 .iota00 rfl 2 (fun _ ↦ P1Label.noConfusion) (fun _ ↦ P1Label.noConfusion) (fun _ ↦ P1Label.noConfusion), add_zero,
        p1AVal_sub_path, hiR0_aa 1, sub_zero, p1AVal_add_path,
        htermR_0 .iota01 rfl 1 (fun _ ↦ P1Label.noConfusion) (fun _ ↦ P1Label.noConfusion) (fun _ ↦ P1Label.noConfusion), add_zero,
        p1AVal_add_path, p1AVal_neg_path, hiRX_aa 0, hiRY_aa 2]; simp
  -- Helper: `tele3` on `aiota00`/`aiota01` vanishes (because `abR` vanishes on `gOdom` and `aq0R` acts as `0` on `graphRaw`)
  have htele_pp : ∀ (v : Fin (KronKind.pPrimeKind (m + 2)).dimTgt → R),
      p1AVal f (tele3 R (ab R) (abR R) (at_ R) (aq0 R) (aq0R R)) (∑ u, v u • ppTgtVec R (m + 2) u) = 0 := by
    intro v
    have hq_ab : ∀ (a : Fin 3) (c : Fin 2) (x : (graphRaw R (m + 2)).Carrier),
        p1AVal f (xR R * ab R a * at_ R * aq0R R c) x = 0 := fun a c x ↦ by
      rw [p1AVal_mul_left_only R f _ (aq0R R c) (hzero (.qR 0 c) rfl ⟨(fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩),
        P1ZeroDiffRaw.action_pA, labelEnd_qR_zero, LinearMap.zero_apply]
    have h_abR : ∀ (a : Fin 4) (c : Fin 3) (isXQ : Bool) (x : (graphRaw R (m + 2)).Carrier),
        p1AVal f (abR R a * at_ R * aq0 R c * pA R (.kron 2 isXQ) rfl) x = 0 := fun a c isXQ ↦
      hm (hm (hm (hzero (.abvR 1 a) rfl ⟨(fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩)
        (hzero .t rfl ⟨(fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩))
        (hzero (.q 0 c) rfl ⟨(fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩))
        (hzero (.kron 2 isXQ) rfl ⟨(fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩)
    dsimp only [tele3]
    rw [p1AVal_sub_path, p1AVal_sub_path, p1AVal_sub_path, p1AVal_add_path, p1AVal_add_path,
      h_abR 0 0 true, h_abR 3 2 false, h_abR 1 1 true, h_abR 2 2 true, hq_ab 0 0, hq_ab 1 1]; simp
  have hdot_pp : ∀ x, (∀ k : Fin 3, p1AVal f (ab R k) x = 0) →
      p1AVal f (dot3 R (ab R) (at_ R) (aq0 R)) x = 0 := fun x habx ↦ by
    have hterm : ∀ k : Fin 3, p1AVal f (ab R k * at_ R * aq0 R k) x = 0 := fun k ↦ by
      rw [p1AVal_mul_left_only R f _ (aq0 R k) (hzero (.q 0 k) rfl ⟨(fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩),
        p1AVal_mul_left_only R f (ab R k) (at_ R) (hzero .t rfl ⟨(fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩),
        habx k, map_zero, map_zero]
    dsimp only [dot3]; rw [p1AVal_add_path, p1AVal_add_path, hterm 0, hterm 1, hterm 2]; simp
  -- Helper: `rel7S` evaluation!
  have hrel7S : ∀ (isX : Bool) (u : Fin (j + 4)),
      (p1AVal (p1VarD f) (pA R (.rel7S isX) rfl) (pSrcVec0 R (m + 2) r) 7).1 u =
        if isX then (if h : r.1 = 0 ∧ j ≤ u.1 ∧ u.1 < j + 3 then bO.1 ⟨rfl⟩ ⟨u.1 - j, by omega⟩ 0 else 0)
        else 0 := by
    intro isX u
    rw [p1AVal_d f (pA R (.rel7S isX) rfl) (pSrcVec0_mem_deg1 R m r), hV_pSrc, map_zero, zero_sub]
    have hV2 : p1VVal f (((graphRaw R (m + 2)).action false (pA R (.rel7S isX) rfl)).unop (pSrcVec0 R (m + 2) r)) = 0 := by
      rw [P1ZeroDiffRaw.action_pA]; change p1VVal f ((graphRaw R (m + 2)).labelEnd (.rel7S isX) _) = 0
      have hle : (graphRaw R (m + 2)).labelEnd (.rel7S isX) (pSrcVec0 R (m + 2) r) = 0 := by
        funext w; by_cases hw : w = 7
        · subst hw; rw [(graphRaw R (m + 2)).labelEnd_apply_self]; rfl
        · rw [(graphRaw R (m + 2)).labelEnd_apply_ne hw]; rfl
      rw [hle, map_zero]
    rw [hV2, neg_zero, zero_add]
    simp only [hgs, hneg1, Units.neg_smul, one_smul, neg_one_smul, neg_neg]
    change (p1AVal f (liftDerivation R (p1DiagDeg (withPin := false)) (p1DiagBoundary R)
      (ofArrow (k := R) (Q := P1V false) (mkA (withPin := false) (.rel7S isX) rfl))) (pSrcVec0 R (m + 2) r) 7).1 u = _
    rw [liftDerivation_ofArrow R _ _ (p1DiagBoundary_right R)]
    have h70 : ∀ isXQ : Bool, p1AVal f (ar7_0 R * pA R (.kron 2 isXQ) rfl) (pSrcVec0 R (m + 2) r) = 0 := fun isXQ ↦
      hm (hzero .rel7_0 rfl ⟨(fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩)
        (hzero (.kron 2 isXQ) rfl ⟨(fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩) _
    have h71 : ∀ (isXP isXQ : Bool),
        p1AVal f (pA R (.kron 0 isXP) rfl * ar7_1 R * pA R (.kron 2 isXQ) rfl) (pSrcVec0 R (m + 2) r) = 0 := fun isXP isXQ ↦
      hm (hm (hzero (.kron 0 isXP) rfl ⟨(fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩)
        (hzero .rel7_1 rfl ⟨(fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩))
        (hzero (.kron 2 isXQ) rfl ⟨(fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩) _
    have htail4 : ∀ (a : pathAlgebra R (P1V false)) (k : Fin 3) (isXQ : Bool),
        p1AVal f a (pSrcVec0 R (m + 2) r) = 0 →
        p1AVal f (a * ag R * aq1 R k * pA R (.kron 2 isXQ) rfl) (pSrcVec0 R (m + 2) r) = 0 := fun a k isXQ ha ↦ by
      rw [p1AVal_mul_left_only R f _ (pA R (.kron 2 isXQ) rfl) (hzero (.kron 2 isXQ) rfl ⟨(fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩),
        p1AVal_mul_left_only R f _ (aq1 R k) (hzero (.q 1 k) rfl ⟨(fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩),
        p1AVal_mul_left_only R f a (ag R) (hzero .g rfl ⟨(fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩),
        ha, map_zero, map_zero, map_zero]
    have htailR : ∀ (a : pathAlgebra R (P1V false)) (k : Fin 2),
        p1AVal f a (pSrcVec0 R (m + 2) r) = 0 →
        p1AVal f (a * ag R * aq1R R k) (pSrcVec0 R (m + 2) r) = 0 := fun a k ha ↦ by
      rw [p1AVal_mul_left_only R f _ (aq1R R k) (hzero (.qR 1 k) rfl ⟨(fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩),
        p1AVal_mul_left_only R f a (ag R) (hzero .g rfl ⟨(fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩),
        ha, map_zero, map_zero]
    cases isX
    · change (p1AVal f (ar7_0 R * yQ R - yP R * ar7_1 R * xQ R -
        (-(aiota00 R * tele3 R (ab R) (abR R) (at_ R) (aq0 R) (aq0R R)) +
         aiotaRY R * dot3 R (ab R) (at_ R) (aq0 R) * xQ R +
         (spb1 R * ag R * aq1 R 1 * yQ R + yP R * pb1 R * ag R * aq1R R 1 -
          spb0 R * ag R * aq1 R 0 * xQ R + aNR R false * ag R * aq1 R 1 * xQ R))) (pSrcVec0 R (m + 2) r) 7).1 u = 0
      have hi00_tele : p1AVal f (aiota00 R * tele3 R (ab R) (abR R) (at_ R) (aq0 R) (aq0R R)) (pSrcVec0 R (m + 2) r) = 0 := by
        rw [p1AVal_mul_right_only R f (aiota00 R) _ (hzero .iota00 rfl ⟨(fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩),
          hi00_act]; exact htele_pp v00
      have hiRY_dot : p1AVal f (aiotaRY R * dot3 R (ab R) (at_ R) (aq0 R) * xQ R) (pSrcVec0 R (m + 2) r) = 0 := by
        rw [p1AVal_mul_left_only R f _ (xQ R) (hzero (.kron 2 true) rfl ⟨(fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩),
          p1AVal_mul_right_only R f (aiotaRY R) _ (hzero .iotaRY rfl ⟨(fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩),
          hiRY_act]
        rcases m with _ | m'
        · rw [hdot_pp _ (fun k ↦ by rw [map_neg, hab_pp k 0, neg_zero]), map_zero]
        · rw [map_zero, map_zero]
      rw [p1AVal_sub_path, p1AVal_sub_path, h70 false, h71 false true, sub_self, zero_sub,
        p1AVal_add_path, p1AVal_add_path, p1AVal_neg_path, hi00_tele, hiRY_dot,
        p1AVal_add_path, p1AVal_sub_path, p1AVal_add_path,
        htail4 _ 1 false hspb1, htailR _ 1 hyPpb1, htail4 _ 0 true hspb0,
        htail4 _ 1 true (hzero (.mnR 1 false) rfl ⟨(fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩ _)]
      simp
    · change (p1AVal f (ar7_0 R * xQ R - xP R * ar7_1 R * yQ R -
        (aiotaR0 R * dot3 R (ab R) (at_ R) (aq0 R) * xQ R +
         aiota01 R * tele3 R (ab R) (abR R) (at_ R) (aq0 R) (aq0R R) +
         aiotaRX R * dot3 R (ab R) (at_ R) (aq0 R) * yQ R +
         (-(xP R * pb0 R * ag R * aq1R R 0) + aNR R true * ag R * aq1 R 1 * yQ R -
          spb2 R * ag R * aq1 R 2 * yQ R))) (pSrcVec0 R (m + 2) r) 7).1 u = _
      have hi01_tele : p1AVal f (aiota01 R * tele3 R (ab R) (abR R) (at_ R) (aq0 R) (aq0R R)) (pSrcVec0 R (m + 2) r) = 0 := by
        rw [p1AVal_mul_right_only R f (aiota01 R) _ (hzero .iota01 rfl ⟨(fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩),
          hi01_act]; exact htele_pp v01
      have hiRX_dot : p1AVal f (aiotaRX R * dot3 R (ab R) (at_ R) (aq0 R) * yQ R) (pSrcVec0 R (m + 2) r) = 0 := by
        rw [p1AVal_mul_left_only R f _ (yQ R) (hzero (.kron 2 false) rfl ⟨(fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩),
          p1AVal_mul_right_only R f (aiotaRX R) _ (hzero .iotaRX rfl ⟨(fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩),
          hiRX_act, map_zero, map_zero]
      rw [p1AVal_sub_path, p1AVal_sub_path, h70 true, h71 true false, sub_self, zero_sub,
        p1AVal_add_path, p1AVal_add_path, p1AVal_add_path, p1AVal_sub_path, p1AVal_add_path, p1AVal_neg_path,
        htailR _ 0 hxPpb0,
        htail4 _ 1 false (hzero (.mnR 1 true) rfl ⟨(fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩ _),
        htail4 _ 2 false hspb2, neg_zero, zero_add, sub_zero, add_zero,
        hiRX_dot, add_zero, hi01_tele, add_zero,
        Pi.neg_apply, Prod.fst_neg, Pi.neg_apply,
        p1AVal_mul_left_only R f _ (xQ R) (hzero (.kron 2 true) rfl ⟨(fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩),
        p1AVal_mul_right_only R f (aiotaR0 R) _ (hzero .iotaR0 rfl ⟨(fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩),
        hiR0_act]
      by_cases hr0 : r.1 = 0
      · simp only [hr0, true_and, ↓reduceIte]
        have hterm : ∀ k : Fin 3,
            (((graphRaw R j).action false (xQ R)).unop
              (p1AVal f (ab R k * at_ R * aq0 R k) (oSrcVec R (m + 2) 0)) 7).1 u =
              if u.1 = j + k.1 then -(bO.1 ⟨rfl⟩ k 0) else 0 := fun k ↦ by
          rw [p1AVal_mul_left_only R f _ (aq0 R k) (hzero (.q 0 k) rfl ⟨fun _ ↦ P1Label.noConfusion, fun _ ↦ P1Label.noConfusion, fun _ ↦ P1Label.noConfusion⟩),
            p1AVal_mul_left_only R f (ab R k) (at_ R) (hzero .t rfl ⟨fun _ ↦ P1Label.noConfusion, fun _ ↦ P1Label.noConfusion, fun _ ↦ P1Label.noConfusion⟩),
            hab_o k 0]
          have hc : ((graphRaw R j).action false (xQ R)).unop
              (((graphRaw R j).action false (aq0 R k)).unop
                (((graphRaw R j).action false (at_ R)).unop (singleV R (graphRaw R j) 4 (fun _ ↦ bO.1 ⟨rfl⟩ k 0, 0)))) =
              ((graphRaw R j).action false (at_ R * aq0 R k * xQ R)).unop (singleV R (graphRaw R j) 4 (fun _ ↦ bO.1 ⟨rfl⟩ k 0, 0)) := by
            simp only [map_mul, MulOpposite.unop_mul]; rfl
          rw [hc, graphRaw_t_q0_xQ_on_4]
        dsimp only [dot3]
        rw [p1AVal_add_path, p1AVal_add_path, map_add, map_add]
        change -(((((graphRaw R j).action false (xQ R)).unop _ 7).1 u +
          (((graphRaw R j).action false (xQ R)).unop _ 7).1 u) +
          (((graphRaw R j).action false (xQ R)).unop _ 7).1 u) = _
        rw [hterm 0, hterm 1, hterm 2]
        by_cases hu : j ≤ u.1 ∧ u.1 < j + 3
        · rw [dite_eq_left hu]
          have hc : u.1 = j ∨ u.1 = j + 1 ∨ u.1 = j + 2 := by omega
          rcases hc with hu0 | hu0 | hu0
          · rw [ite_eq_left (by omega : u.1 = j + (0 : Fin 3).1),
                ite_eq_right (by omega : ¬ (u.1 = j + (1 : Fin 3).1)),
                ite_eq_right (by omega : ¬ (u.1 = j + (2 : Fin 3).1)),
                add_zero, add_zero, neg_neg]
            exact congrArg (fun a ↦ bO.1 ⟨rfl⟩ a 0) (Fin.ext (by dsimp only; omega))
          · rw [ite_eq_right (by omega : ¬ (u.1 = j + (0 : Fin 3).1)),
                ite_eq_left (by omega : u.1 = j + (1 : Fin 3).1),
                ite_eq_right (by omega : ¬ (u.1 = j + (2 : Fin 3).1)),
                zero_add, add_zero, neg_neg]
            exact congrArg (fun a ↦ bO.1 ⟨rfl⟩ a 0) (Fin.ext (by dsimp only; omega))
          · rw [ite_eq_right (by omega : ¬ (u.1 = j + (0 : Fin 3).1)),
                ite_eq_right (by omega : ¬ (u.1 = j + (1 : Fin 3).1)),
                ite_eq_left (by omega : u.1 = j + (2 : Fin 3).1),
                zero_add, zero_add, neg_neg]
            exact congrArg (fun a ↦ bO.1 ⟨rfl⟩ a 0) (Fin.ext (by dsimp only; omega))
        · rw [dite_eq_right hu,
              ite_eq_right (by omega : ¬ (u.1 = j + (0 : Fin 3).1)),
              ite_eq_right (by omega : ¬ (u.1 = j + (1 : Fin 3).1)),
              ite_eq_right (by omega : ¬ (u.1 = j + (2 : Fin 3).1)),
              add_zero, add_zero, neg_zero]
      · simp only [hr0, false_and, ↓reduceIte, ↓reduceDIte, map_zero, Pi.zero_apply, Prod.fst_zero, neg_zero]
  exact ⟨hrel6S, hrel7S⟩

/-- Master `w0SDR.p 2` evaluation of a pure `GOdom` block `b = ((0, ((0, (aO, bO)), rOP)), (0, 0))` for `i = m + 2`,
specialized to the case `aO.1 ⟨rfl⟩ k 0 = 0` for all `k : Fin 3` (which holds for `gLam`!). -/
private lemma w0SDR_p_δ_gOdom_succ2 {m j : ℕ}
    (aO bO : (SDR.twoTermComplex (R := R) (1 - 0) (leftSymKronOp R 3 (.poly 3))).X 1)
    (rOP : (kronRHomComplex R (.poly 3) (.pPrimeKind j)).X 1)
    (haO0 : ∀ k : Fin 3, aO.1 ⟨rfl⟩ k 0 = 0)
    (t : Fin (2 * j + 5)) (r : Fin (m + 1)) :
    (w0SDR R (m + 2) j).p 2 ((layerFSplitEquiv R (m + 2) j 2 ((splitRest R (m + 2) j).δ 1
      ((0, gBlocksELift R (m + 2) j 1 ((0, ((0, (aO, bO)), rOP)), (0, 0)) 0), 0))).2.1) ⟨rfl⟩ t r =
      if r.1 = 0 then
        (if h : j + 1 ≤ t.1 ∧ t.1 < j + 4 then bO.1 ⟨rfl⟩ ⟨t.1 - j - 1, by omega⟩ 0 else 0) +
        (match j, rOP with
         | 0, _ | 1, _ | 2, _ => 0
         | n + 3, rOP =>
           if h : n + 7 ≤ t.1 ∧ t.1 < 2 * n + 7 then
             (rOP.1 ⟨rfl⟩).2 0 ⟨2 * n + 6 - t.1, by change 2 * n + 6 - t.1 < n; omega⟩
           else 0)
      else 0 := by
  let b : GBlocksX R (m + 2) j 1 := ((0, ((0, (aO, bO)), rOP)), (0, 0))
  let f := gBlocksToP1Var R (m + 2) j 1 b
  obtain ⟨hrel6S, hrel7S⟩ := p1AVal_d_gOdom_succ2_rel6S_rel7S R aO bO rOP haO0 r
  -- Now finish across `j ≤ 2` and `j = n + 3`!
  have hle2 : ∀ (hj : j ≤ 2),
      (w0SDR R (m + 2) j).p 2 ((layerFSplitEquiv R (m + 2) j 2 ((splitRest R (m + 2) j).δ 1
        ((0, gBlocksELift R (m + 2) j 1 b 0), 0))).2.1) ⟨rfl⟩ t r =
        if r.1 = 0 then
          (if h : j + 1 ≤ t.1 ∧ t.1 < j + 4 then bO.1 ⟨rfl⟩ ⟨t.1 - j - 1, by omega⟩ 0 else 0)
        else 0 := fun hj ↦ by
    have hf_eq : restToP1Var R (m + 2) j 1 ((0, gBlocksELift R (m + 2) j 1 b 0), 0) = f := rfl
    rw [w0SDR_p_δ_succ2_le2 R hj, hf_eq]
    have h7F : ∀ u : Fin (j + 4), (p1AVal (p1VarD f) (pA R (.rel7S false) rfl) (pSrcVec0 R (m + 2) r) 7).1 u = 0 :=
      fun u ↦ hrel7S false u
    have h7T : ∀ u : Fin (j + 4), (p1AVal (p1VarD f) (pA R (.rel7S true) rfl) (pSrcVec0 R (m + 2) r) 7).1 u =
        if h : r.1 = 0 ∧ j ≤ u.1 ∧ u.1 < j + 3 then bO.1 ⟨rfl⟩ ⟨u.1 - j, by omega⟩ 0 else 0 :=
      fun u ↦ hrel7S true u
    have ht1 : (if h : t.1 < j + 4 then -((p1AVal (p1VarD f) (pA R (.rel7S false) rfl) (pSrcVec0 R (m + 2) r) 7).1 ⟨t.1, h⟩) else 0) = 0 := by
      by_cases h : t.1 < j + 4
      · rw [dite_eq_left h, h7F, neg_zero]
      · rw [dite_eq_right h]
    have ht3 : (if 2 * j ≤ t.1 then match t.1 - 2 * j with
        | 0 => (p1AVal (p1VarD f) (pA R (.rel6S 0) rfl) (pSrcVec0 R (m + 2) r) 5).1 0
        | 1 => (p1AVal (p1VarD f) (pA R (.rel6S 1) rfl) (pSrcVec0 R (m + 2) r) 5).1 0
        | 2 => -((p1AVal (p1VarD f) (pA R (.rel6S 4) rfl) (pSrcVec0 R (m + 2) r) 5).1 0)
        | 3 => -((p1AVal (p1VarD f) (pA R (.rel6S 2) rfl) (pSrcVec0 R (m + 2) r) 5).1 0)
        | 4 => -((p1AVal (p1VarD f) (pA R (.rel6S 3) rfl) (pSrcVec0 R (m + 2) r) 5).1 0)
        | _ => 0 else 0) = 0 := by
      by_cases h : 2 * j ≤ t.1
      · rw [ite_eq_left h]
        rcases hq : t.1 - 2 * j with _ | _ | _ | _ | _ | _
        · exact hrel6S 0
        · exact hrel6S 1
        · dsimp only; rw [hrel6S 4, neg_zero]; rfl
        · dsimp only; rw [hrel6S 2, neg_zero]; rfl
        · dsimp only; rw [hrel6S 3, neg_zero]; rfl
        · rfl
      · rw [ite_eq_right h]
    have ht2 : (if h : 0 < t.1 ∧ t.1 - 1 < j + 4 then (p1AVal (p1VarD f) (pA R (.rel7S true) rfl) (pSrcVec0 R (m + 2) r) 7).1 ⟨t.1 - 1, h.2⟩ else 0) =
        if r.1 = 0 then (if h : j + 1 ≤ t.1 ∧ t.1 < j + 4 then bO.1 ⟨rfl⟩ ⟨t.1 - j - 1, by omega⟩ 0 else 0) else 0 := by
      by_cases h : 0 < t.1 ∧ t.1 - 1 < j + 4
      · rw [dite_eq_left h, h7T]
        by_cases hr : r.1 = 0
        · rw [ite_eq_left hr]
          by_cases hrg : j + 1 ≤ t.1 ∧ t.1 < j + 4
          · rw [dite_eq_left (by omega : r.1 = 0 ∧ j ≤ t.1 - 1 ∧ t.1 - 1 < j + 3), dite_eq_left hrg]
            exact congrArg (fun a ↦ bO.1 ⟨rfl⟩ a 0) (Fin.ext (by dsimp only; omega))
          · rw [dite_eq_right (by omega : ¬ (r.1 = 0 ∧ j ≤ t.1 - 1 ∧ t.1 - 1 < j + 3)), dite_eq_right hrg]
        · rw [ite_eq_right hr, dite_eq_right (by omega)]
      · rw [dite_eq_right h]
        by_cases hr : r.1 = 0
        · rw [ite_eq_left hr, dite_eq_right (by omega)]
        · rw [ite_eq_right hr]
    exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) ht1 ht2) ht3).trans
      ((congrArg (· + 0) (zero_add _)).trans (add_zero _))
  obtain rfl | rfl | rfl | ⟨n, rfl⟩ : j = 0 ∨ j = 1 ∨ j = 2 ∨ ∃ n, j = n + 3 := by
    rcases j with _ | _ | _ | n
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr ⟨n, rfl⟩))
  · exact (hle2 (by omega)).trans (by by_cases hr : r.1 = 0 <;> [rw [ite_eq_left hr, ite_eq_left hr, add_zero]; rw [ite_eq_right hr, ite_eq_right hr]])
  · exact (hle2 (by omega)).trans (by by_cases hr : r.1 = 0 <;> [rw [ite_eq_left hr, ite_eq_left hr, add_zero]; rw [ite_eq_right hr, ite_eq_right hr]])
  · exact (hle2 (by omega)).trans (by by_cases hr : r.1 = 0 <;> [rw [ite_eq_left hr, ite_eq_left hr, add_zero]; rw [ite_eq_right hr, ite_eq_right hr]])
  · -- `j = n + 3`: also compute `r0, rX, rY`!
    have hzero := p1AVal_gOdom_zero_arrows R (i := m + 2) aO bO rOP
    obtain ⟨_, _, _, _, hk1_pp⟩ := p1AVal_gOdom_ab_eval R (i := m + 2) aO bO rOP
    obtain ⟨hiR0_act, hiRX_act, hiRY_act, ⟨v00, hi00_act⟩, ⟨v01, hi01_act⟩⟩ := graphRaw_iotas_on_pSrcVec0 R m r
    have hgs : DifferentialGraded.gradedSign R 1 = (-1 : R) := by simp [DifferentialGraded.gradedSign]
    have hV_pSrc : p1VVal f (pSrcVec0 R (m + 2) r) = 0 :=
      p1VVal_gOdom_zero_verts R aO bO rOP 0 ⟨by decide, by decide⟩ _
    have hm : ∀ {a c : pathAlgebra R (P1V false)},
        (∀ x, p1AVal f a x = 0) → (∀ x, p1AVal f c x = 0) → ∀ x, p1AVal f (a * c) x = 0 :=
      fun ha hc ↦ p1AVal_mul_zero_of_both R f ha hc
    have hi00_k1 : ∀ isX : Bool, p1AVal f (aiota00 R * pA R (.kron 1 isX) rfl) (pSrcVec0 R (m + 2) r) = 0 := fun isX ↦ by
      rw [p1AVal_mul_right_only R f (aiota00 R) _ (hzero .iota00 rfl ⟨(fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩),
        hi00_act, map_sum]
      refine Finset.sum_eq_zero fun u _ ↦ ?_; rw [map_smul, hk1_pp isX u, smul_zero]
    have hi01_k1 : ∀ isX : Bool, p1AVal f (aiota01 R * pA R (.kron 1 isX) rfl) (pSrcVec0 R (m + 2) r) = 0 := fun isX ↦ by
      rw [p1AVal_mul_right_only R f (aiota01 R) _ (hzero .iota01 rfl ⟨(fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩),
        hi01_act, map_sum]
      refine Finset.sum_eq_zero fun u _ ↦ ?_; rw [map_smul, hk1_pp isX u, smul_zero]
    have hr0 : ∀ k : Fin n, (p1AVal (p1VarD f) (aiotaR0 R) (pSrcVec0 R (m + 2) r) 3).2 k =
        if r.1 = 0 then (rOP.1 ⟨rfl⟩).2 0 k else 0 := by
      intro k
      rw [p1AVal_d f (aiotaR0 R) (pSrcVec0_mem_deg1 R m r), hV_pSrc, map_zero, zero_sub]
      change ((DifferentialGraded.gradedSign R 1 •
        (-(p1VVal f (((graphRaw R (m + 2)).action false (aiotaR0 R)).unop (pSrcVec0 R (m + 2) r))) +
          (1 : ℤ).negOnePow • p1AVal f (liftDerivation R (p1DiagDeg (withPin := false)) (p1DiagBoundary R)
            (ofArrow (k := R) (Q := P1V false) (mkA (withPin := false) .iotaR0 rfl))) (pSrcVec0 R (m + 2) r))) 3).2 k = _
      rw [liftDerivation_ofArrow R _ _ (p1DiagBoundary_right R)]
      change ((DifferentialGraded.gradedSign R 1 • (-(p1VVal f _) +
        (1 : ℤ).negOnePow • p1AVal f (aiota00 R * xR R - aiota01 R * yR R) (pSrcVec0 R (m + 2) r))) 3).2 k = _
      have hnn : ∀ z : (graphRaw R (n + 3)).Carrier, (-1 : R) • (-z) = z := fun z ↦ by
        rw [neg_one_smul, neg_neg]
      rw [p1AVal_sub_path, hi00_k1 true, hi01_k1 false, sub_self, smul_zero, add_zero, hgs, hnn, hiR0_act]
      split_ifs
      · exact p1VVal_gOdom_oSrc_deg1 R aO bO rOP 0 k
      · rw [map_zero]; rfl
    have hrX : ∀ k : Fin n, (p1AVal (p1VarD f) (aiotaRX R) (pSrcVec0 R (m + 2) r) 3).2 k = 0 := by
      intro k
      rw [p1AVal_d f (aiotaRX R) (pSrcVec0_mem_deg1 R m r), hV_pSrc, map_zero, zero_sub]
      change ((DifferentialGraded.gradedSign R 1 •
        (-(p1VVal f (((graphRaw R (m + 2)).action false (aiotaRX R)).unop (pSrcVec0 R (m + 2) r))) +
          (1 : ℤ).negOnePow • p1AVal f (liftDerivation R (p1DiagDeg (withPin := false)) (p1DiagBoundary R)
            (ofArrow (k := R) (Q := P1V false) (mkA (withPin := false) .iotaRX rfl))) (pSrcVec0 R (m + 2) r))) 3).2 k = _
      rw [liftDerivation_ofArrow R _ _ (p1DiagBoundary_right R)]
      change ((DifferentialGraded.gradedSign R 1 • (-(p1VVal f _) +
        (1 : ℤ).negOnePow • p1AVal f (aiota01 R * xR R - xP R * aiota1 R) (pSrcVec0 R (m + 2) r))) 3).2 k = _
      rw [p1AVal_sub_path, hi01_k1 true,
        hm (hzero (.kron 0 true) rfl ⟨(fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩)
          (hzero .iota1 rfl ⟨(fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩),
        sub_self, smul_zero, add_zero, hiRX_act, map_zero, neg_zero, smul_zero]; rfl
    have hrY : ∀ k : Fin n, (p1AVal (p1VarD f) (aiotaRY R) (pSrcVec0 R (m + 2) r) 3).2 k = 0 := by
      intro k
      rw [p1AVal_d f (aiotaRY R) (pSrcVec0_mem_deg1 R m r), hV_pSrc, map_zero, zero_sub]
      change ((DifferentialGraded.gradedSign R 1 •
        (-(p1VVal f (((graphRaw R (m + 2)).action false (aiotaRY R)).unop (pSrcVec0 R (m + 2) r))) +
          (1 : ℤ).negOnePow • p1AVal f (liftDerivation R (p1DiagDeg (withPin := false)) (p1DiagBoundary R)
            (ofArrow (k := R) (Q := P1V false) (mkA (withPin := false) .iotaRY rfl))) (pSrcVec0 R (m + 2) r))) 3).2 k = _
      rw [liftDerivation_ofArrow R _ _ (p1DiagBoundary_right R)]
      change ((DifferentialGraded.gradedSign R 1 • (-(p1VVal f _) +
        (1 : ℤ).negOnePow • p1AVal f (aiota00 R * yR R - yP R * aiota1 R) (pSrcVec0 R (m + 2) r))) 3).2 k = _
      rw [p1AVal_sub_path, hi00_k1 false,
        hm (hzero (.kron 0 false) rfl ⟨(fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩)
          (hzero .iota1 rfl ⟨(fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩),
        sub_self, smul_zero, add_zero, hiRY_act]
      rcases m with _ | m'
      · rw [map_neg, p1VVal_gOdom_ppSrc_zero, neg_zero, neg_zero, smul_zero]; rfl
      · rw [map_zero, neg_zero, smul_zero]; rfl
    have hf_eq : restToP1Var R (m + 2) (n + 3) 1 ((0, gBlocksELift R (m + 2) (n + 3) 1 b 0), 0) = f := rfl
    rw [w0SDR_p_δ_succ2_ge3 R, hf_eq]
    dsimp only
    have h7F : ∀ u : Fin (n + 7), (p1AVal (p1VarD f) (pA R (.rel7S false) rfl) (pSrcVec0 R (m + 2) r) 7).1 u = 0 :=
      fun u ↦ hrel7S false u
    have h7T : ∀ u : Fin (n + 7), (p1AVal (p1VarD f) (pA R (.rel7S true) rfl) (pSrcVec0 R (m + 2) r) 7).1 u =
        if h : r.1 = 0 ∧ n + 3 ≤ u.1 ∧ u.1 < n + 3 + 3 then bO.1 ⟨rfl⟩ ⟨u.1 - (n + 3), by omega⟩ 0 else 0 :=
      fun u ↦ hrel7S true u
    by_cases h1 : t.1 < n + 6
    · rw [dite_eq_left h1, h7F, neg_zero, zero_add]
      by_cases h0 : 0 < t.1
      · rw [dite_eq_left h0, h7T]
        by_cases hr : r.1 = 0
        · rw [ite_eq_left hr, dite_eq_right (by omega : ¬ (n + 7 ≤ t.1 ∧ t.1 < 2 * n + 7)), add_zero]
          by_cases ht : n + 3 + 1 ≤ t.1 ∧ t.1 < n + 3 + 4
          · rw [dite_eq_left (by omega : r.1 = 0 ∧ n + 3 ≤ t.1 - 1 ∧ t.1 - 1 < n + 3 + 3), dite_eq_left ht]
            exact congrArg (fun a ↦ bO.1 ⟨rfl⟩ a 0) (Fin.ext (by dsimp only; omega))
          · rw [dite_eq_right (by omega : ¬ (r.1 = 0 ∧ n + 3 ≤ t.1 - 1 ∧ t.1 - 1 < n + 3 + 3)), dite_eq_right ht]
        · rw [ite_eq_right hr, dite_eq_right (by omega : ¬ (r.1 = 0 ∧ n + 3 ≤ t.1 - 1 ∧ t.1 - 1 < n + 3 + 3))]
      · rw [dite_eq_right h0]
        by_cases hr : r.1 = 0
        · rw [ite_eq_left hr, dite_eq_right (by omega : ¬ (n + 3 + 1 ≤ t.1 ∧ t.1 < n + 3 + 4)),
              dite_eq_right (by omega : ¬ (n + 7 ≤ t.1 ∧ t.1 < 2 * n + 7)), add_zero]
        · rw [ite_eq_right hr]
    · rw [dite_eq_right h1]
      by_cases h2 : t.1 = n + 6
      · rw [dite_eq_left h2, h7F, h7T, neg_zero, zero_add]
        have htail : (if hn : n = 0 then -((p1AVal (p1VarD f) (pA R (.rel6S 0) rfl) (pSrcVec0 R (m + 2) r) 5).1 0)
            else (p1AVal (p1VarD f) (aiotaRY R) (pSrcVec0 R (m + 2) r) 3).2 ⟨n - 1, by change n - 1 < n; omega⟩) = 0 := by
          by_cases hn : n = 0
          · rw [dite_eq_left hn, hrel6S 0, neg_zero]
          · rw [dite_eq_right hn, hrY]
        rw [htail, sub_zero]
        by_cases hr : r.1 = 0
        · rw [ite_eq_left hr, dite_eq_left (by omega : r.1 = 0 ∧ n + 3 ≤ n + 5 ∧ n + 5 < n + 3 + 3),
              dite_eq_left (by omega : n + 3 + 1 ≤ t.1 ∧ t.1 < n + 3 + 4),
              dite_eq_right (by omega : ¬ (n + 7 ≤ t.1 ∧ t.1 < 2 * n + 7)), add_zero]
          exact congrArg (fun a ↦ bO.1 ⟨rfl⟩ a 0) (Fin.ext (by dsimp only; omega))
        · rw [ite_eq_right hr, dite_eq_right (by omega : ¬ (r.1 = 0 ∧ n + 3 ≤ n + 5 ∧ n + 5 < n + 3 + 3))]
      · rw [dite_eq_right h2]
        by_cases h3 : t.1 < 2 * n + 7
        · rw [dite_eq_left h3, hr0]
          have hsub : (if hk : 2 * n + 6 - t.1 = 0 then -((p1AVal (p1VarD f) (pA R (.rel6S 0) rfl) (pSrcVec0 R (m + 2) r) 5).1 0)
              else (p1AVal (p1VarD f) (aiotaRY R) (pSrcVec0 R (m + 2) r) 3).2 ⟨2 * n + 6 - t.1 - 1, by change 2 * n + 6 - t.1 - 1 < n; omega⟩) = 0 := by
            by_cases hk : 2 * n + 6 - t.1 = 0
            · rw [dite_eq_left hk, hrel6S 0, neg_zero]
            · rw [dite_eq_right hk, hrY]
          have hadd : (if hk1 : 2 * n + 6 - t.1 + 1 < n then (p1AVal (p1VarD f) (aiotaRX R) (pSrcVec0 R (m + 2) r) 3).2 ⟨2 * n + 6 - t.1 + 1, hk1⟩
              else (p1AVal (p1VarD f) (pA R (.rel7S true) rfl) (pSrcVec0 R (m + 2) r) 7).1 ⟨n + 6, by change n + 6 < n + 7; omega⟩) = 0 := by
            by_cases hk1 : 2 * n + 6 - t.1 + 1 < n
            · rw [dite_eq_left hk1, hrX]
            · rw [dite_eq_right hk1, h7T, dite_eq_right (by change ¬ (r.1 = 0 ∧ n + 3 ≤ n + 6 ∧ n + 6 < n + 3 + 3); omega)]
          rw [hsub, hadd, sub_zero, add_zero]
          by_cases hr : r.1 = 0
          · rw [ite_eq_left hr, ite_eq_left hr,
                dite_eq_right (by omega : ¬ (n + 3 + 1 ≤ t.1 ∧ t.1 < n + 3 + 4)),
                dite_eq_left (by omega : n + 7 ≤ t.1 ∧ t.1 < 2 * n + 7), zero_add]
          · rw [ite_eq_right hr, ite_eq_right hr]
        · rw [dite_eq_right h3]
          have hRHS : (if r.1 = 0 then
              (if h : n + 3 + 1 ≤ t.1 ∧ t.1 < n + 3 + 4 then bO.1 ⟨rfl⟩ ⟨t.1 - (n + 3) - 1, by omega⟩ 0 else 0) +
              (if h : n + 7 ≤ t.1 ∧ t.1 < 2 * n + 7 then (rOP.1 ⟨rfl⟩).2 0 ⟨2 * n + 6 - t.1, by change 2 * n + 6 - t.1 < n; omega⟩ else 0)
            else 0) = 0 := by
            by_cases hr : r.1 = 0
            · rw [ite_eq_left hr, dite_eq_right (by omega), dite_eq_right (by omega), add_zero]
            · rw [ite_eq_right hr]
          rw [hRHS]
          by_cases h4 : t.1 = 2 * n + 7
          · rw [dite_eq_left h4, hrel6S 1, zero_add]
            by_cases hn : n = 0
            · rw [dite_eq_left hn, h7T, dite_eq_right (by change ¬ (r.1 = 0 ∧ n + 3 ≤ 6 ∧ 6 < n + 3 + 3); omega)]
            · rw [dite_eq_right hn, hrX]
          · rw [dite_eq_right h4]
            by_cases h5 : t.1 = 2 * n + 8
            · rw [dite_eq_left h5, hrel6S 4, neg_zero]
            · rw [dite_eq_right h5]
              by_cases h6 : t.1 = 2 * n + 9
              · rw [dite_eq_left h6, hrel6S 2, neg_zero]
              · rw [dite_eq_right h6, hrel6S 3, neg_zero]

/-- Unpack `gLam R i j lam` into `gBlocksELift R i j 1 ((0, ((0, (a_h, b_h)), -r)), (0, 0)) 0`. -/
private lemma gLam_eq_gBlocksELift (i j : ℕ) (lam : Fin (i + j) → R) :
    let P := finRevFunEquiv R (i + j) lam
    let η : Fin j → R := fun d ↦ -(P ⟨d.rev.1, by omega⟩)
    let r : (kronRHomComplex R (.poly 3) (.pPrimeKind j)).X 1 := (gOdomROPSDR R i j).i 1 (fun _ ↦ η)
    let a_h : (SDR.twoTermComplex (R := R) (1 - 0) (leftSymKronOp R 3 (.poly 3))).X 1 :=
      (gOdomAOZeroSDR R).h 2 (0, fun _ k u ↦ -(aROFromROP R j r ⟨rfl⟩ k u))
    let b_h : (SDR.twoTermComplex (R := R) (1 - 0) (leftSymKronOp R 3 (.poly 3))).X 1 :=
      (gOdomAOZeroSDR R).h 2 (0, fun _ k u ↦ -(bROFromROP R j r ⟨rfl⟩ k u))
    gLam R i j lam = gBlocksELift R i j 1 ((0, ((0, (a_h, b_h)), -r)), (0, 0)) 0 := by
  intro P η r a_h b_h
  have hη : (fun d : Fin j ↦ -((r2OLam R i j lam).1 ⟨rfl⟩ 0 ⟨d.rev.1, by dsimp [KronKind.dimTgt]; omega⟩)) = η := by
    funext d
    rw [r2OLam_eval]
    dsimp only [Fin.val_zero]
    have hc : 0 ≤ d.rev.1 ∧ d.rev.1 < 0 + j := by dsimp [Fin.rev]; omega
    rw [dite_eq_left hc]; simp only [Nat.sub_zero]; rfl
  have hh := gOdomSDR_h2_rel2O R i j (r2OLam R i j lam)
  dsimp only at hh
  rw [hη] at hh
  have hhd : ((gOdomSDR R i j).h (1 + 1) (r2OLamOdom R i j lam) : GOdomX R j 1) =
      (gOdomSDR R i j).h 2 ((r2OLam R i j lam, 0), 0) := by
    have hstep : ∀ {F G : ℤ → Type} (fn : ∀ s, F s → G s)
        {s1 s2 : ℤ} (hs : s1 = s2) (x1 : F s1) (x2 : F s2),
        HEq x1 x2 → HEq (fn s1 x1) (fn s2 x2) := by
      rintro F G fn s _ rfl x1 x2 h; cases h; rfl
    exact eq_of_heq (hstep (F := (gOdomComplex R i j).X) (G := fun t ↦ (gOdomComplex R i j).X (t - 1))
      (fun s x ↦ (gOdomSDR R i j).h s x) (by decide : (1 + 1 : ℤ) = 2)
      (r2OLamOdom R i j lam) ((r2OLam R i j lam, 0), 0) HEq.rfl)
  have hall : (gOdomSDR R i j).h (1 + 1) (r2OLamOdom R i j lam) =
      (((0,
        (-((gOdomAOZeroSDR R).h 2 (0, fun _ k u ↦ -(aROFromROP R j r ⟨rfl⟩ k u))),
         -((gOdomAOZeroSDR R).h 2 (0, fun _ k u ↦ -(bROFromROP R j r ⟨rfl⟩ k u))))),
       r) : GOdomX R j 1) := hhd.trans hh
  refine (congrArg (fun x : GOdomX R j 1 ↦ gBlocksELift R i j 1 ((0, -x), (0, 0)) 0) hall).trans ?_
  congr 1; refine Prod.ext (Prod.ext rfl ?_) rfl
  refine Prod.ext (Prod.ext neg_zero (Prod.ext ?_ ?_)) rfl
  · exact Prod.ext (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ neg_neg _)
      (funext fun h ↦ by exfalso; have := h.down; omega)
  · exact Prod.ext (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ neg_neg _)
      (funext fun h ↦ by exfalso; have := h.down; omega)

/-- Closed-form evaluation of `a_h` and `b_h` for `gLam` at `u = 0` and `u = 1` across ALL `j : ℕ`! -/
private lemma gLam_ab_eval (i j : ℕ) (lam : Fin (i + j) → R) :
    let P := finRevFunEquiv R (i + j) lam
    let η : Fin j → R := fun d ↦ -(P ⟨d.rev.1, by omega⟩)
    let r : (kronRHomComplex R (.poly 3) (.pPrimeKind j)).X 1 := (gOdomROPSDR R i j).i 1 (fun _ ↦ η)
    let a_h : (SDR.twoTermComplex (R := R) (1 - 0) (leftSymKronOp R 3 (.poly 3))).X 1 :=
      (gOdomAOZeroSDR R).h 2 (0, fun _ k u ↦ -(aROFromROP R j r ⟨rfl⟩ k u))
    let b_h : (SDR.twoTermComplex (R := R) (1 - 0) (leftSymKronOp R 3 (.poly 3))).X 1 :=
      (gOdomAOZeroSDR R).h 2 (0, fun _ k u ↦ -(bROFromROP R j r ⟨rfl⟩ k u))
    (∀ k : Fin 3, a_h.1 ⟨rfl⟩ k 0 = 0) ∧
    (∀ k : Fin 3, a_h.1 ⟨rfl⟩ k 1 =
      if h : k.1 = 0 ∧ 2 ≤ j then -(P ⟨j - 1, by omega⟩) else 0) ∧
    (∀ k : Fin 3, b_h.1 ⟨rfl⟩ k 0 =
      if h : k.1 < j then P ⟨k.1, by omega⟩ else 0) ∧
    (∀ k : Fin 3, b_h.1 ⟨rfl⟩ k 1 =
      if h : (k.1 = 1 ∧ 1 ≤ j) ∨ (k.1 = 2 ∧ 3 ≤ j) then P ⟨k.1 - 1, by omega⟩ else 0) := by
  intro P η r a_h b_h
  have ha0 : ∀ k : Fin 3, a_h.1 ⟨rfl⟩ k 0 =
      match k with
      | ⟨0, _⟩ => aROFromROP R j r ⟨rfl⟩ 1 0 + aROFromROP R j r ⟨rfl⟩ 2 1 + aROFromROP R j r ⟨rfl⟩ 3 2
      | ⟨1, _⟩ => aROFromROP R j r ⟨rfl⟩ 2 0 + aROFromROP R j r ⟨rfl⟩ 3 1
      | ⟨2, _⟩ => aROFromROP R j r ⟨rfl⟩ 3 0 := fun k ↦ by
    rw [gOdomAOZeroSDR_h2_u0]; fin_cases k <;> simp <;> ring
  have ha1 : ∀ k : Fin 3, a_h.1 ⟨rfl⟩ k 1 =
      match k with
      | ⟨0, _⟩ => aROFromROP R j r ⟨rfl⟩ 0 0
      | ⟨1, _⟩ => aROFromROP R j r ⟨rfl⟩ 2 1 + aROFromROP R j r ⟨rfl⟩ 3 2
      | ⟨2, _⟩ => aROFromROP R j r ⟨rfl⟩ 3 1 := fun k ↦ by
    rw [gOdomAOZeroSDR_h2_u1]; fin_cases k <;> simp <;> ring
  have hb0 : ∀ k : Fin 3, b_h.1 ⟨rfl⟩ k 0 =
      match k with
      | ⟨0, _⟩ => bROFromROP R j r ⟨rfl⟩ 1 0 + bROFromROP R j r ⟨rfl⟩ 2 1 + bROFromROP R j r ⟨rfl⟩ 3 2
      | ⟨1, _⟩ => bROFromROP R j r ⟨rfl⟩ 2 0 + bROFromROP R j r ⟨rfl⟩ 3 1
      | ⟨2, _⟩ => bROFromROP R j r ⟨rfl⟩ 3 0 := fun k ↦ by
    rw [gOdomAOZeroSDR_h2_u0]; fin_cases k <;> simp <;> ring
  have hb1 : ∀ k : Fin 3, b_h.1 ⟨rfl⟩ k 1 =
      match k with
      | ⟨0, _⟩ => bROFromROP R j r ⟨rfl⟩ 0 0
      | ⟨1, _⟩ => bROFromROP R j r ⟨rfl⟩ 2 1 + bROFromROP R j r ⟨rfl⟩ 3 2
      | ⟨2, _⟩ => bROFromROP R j r ⟨rfl⟩ 3 1 := fun k ↦ by
    rw [gOdomAOZeroSDR_h2_u1]; fin_cases k <;> simp <;> ring
  obtain rfl | rfl | rfl | rfl | ⟨n', rfl⟩ : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ ∃ n', j = n' + 4 := by
    rcases j with _ | _ | _ | _ | n'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨n', rfl⟩)))
  · -- j = 0: `η = 0`, `r = 0`!
    have hr0 : r = 0 := by
      have hη0 : ((fun _ ↦ η) : (SDR.singleComplex (R := R) 1 (Fin 0 → R)).X 1) = 0 :=
        funext fun _ ↦ funext fun d ↦ d.elim0
      exact (congrArg ((gOdomROPSDR R i 0).i 1) hη0).trans (map_zero _)
    have hr2 : (r.2 ⟨rfl⟩).1 = 0 ∧ (r.2 ⟨rfl⟩).2 = 0 := by rw [hr0]; exact ⟨rfl, rfl⟩
    refine ⟨fun k ↦ by rw [ha0]; fin_cases k <;> simp [aROFromROP, hr2.1, hr2.2],
      fun k ↦ by rw [ha1]; fin_cases k <;> simp [aROFromROP, hr2.1, hr2.2],
      fun k ↦ by rw [hb0]; fin_cases k <;> simp [bROFromROP, hr2.1, hr2.2],
      fun k ↦ by rw [hb1]; fin_cases k <;> simp [bROFromROP, hr2.1, hr2.2]⟩
  · -- j = 1
    obtain ⟨hr1, hr2⟩ := gOdomROPSDR_i_one R i η
    refine ⟨fun k ↦ by rw [ha0]; fin_cases k <;> (simp only [aROFromROP, r, hr1, hr2]; simp),
      fun k ↦ by rw [ha1]; fin_cases k <;> (simp only [aROFromROP, r, hr1, hr2]; simp),
      fun k ↦ by rw [hb0]; fin_cases k <;> (simp only [bROFromROP, r, hr1, hr2]; simp [η, Fin.rev]),
      fun k ↦ by rw [hb1]; fin_cases k <;> (simp only [bROFromROP, r, hr1, hr2]; simp [η, Fin.rev])⟩
  · -- j = 2
    obtain ⟨hr1, hr2⟩ := gOdomROPSDR_i_two R i η
    refine ⟨fun k ↦ by rw [ha0]; fin_cases k <;> (simp only [aROFromROP, r, hr1, hr2]; simp),
      fun k ↦ by rw [ha1]; fin_cases k <;> (simp only [aROFromROP, r, hr1, hr2]; simp [η, Fin.rev]),
      fun k ↦ by rw [hb0]; fin_cases k <;> (simp only [bROFromROP, r, hr1, hr2]; simp [η, Fin.rev]),
      fun k ↦ by rw [hb1]; fin_cases k <;> (simp only [bROFromROP, r, hr1, hr2]; simp [η, Fin.rev])⟩
  · -- j = 3
    have hr1 := gOdomROPSDR_i_three R i η
    refine ⟨fun k ↦ by rw [ha0]; fin_cases k <;> (simp only [aROFromROP, r, hr1]; simp),
      fun k ↦ by rw [ha1]; fin_cases k <;> (simp only [aROFromROP, r, hr1]; simp [η, Fin.rev]),
      fun k ↦ by rw [hb0]; fin_cases k <;> (simp only [bROFromROP, r, hr1]; simp [η, Fin.rev]),
      fun k ↦ by rw [hb1]; fin_cases k <;> (simp only [bROFromROP, r, hr1]; simp [η, Fin.rev])⟩
  · -- j = n' + 4
    obtain ⟨_, hr1_0, hr1_last⟩ := gOdomROPSDR_i_succ4 R i n' η
    refine ⟨fun k ↦ by rw [ha0]; fin_cases k <;> simp [aROFromROP],
      fun k ↦ by
        rw [ha1]; fin_cases k
        · simp only [aROFromROP, Fin.val_zero, ↓reduceIte, r, hr1_0,
            show 2 ≤ n' + 4 by omega, and_self, ↓reduceDIte]
          simp only [η, Fin.rev]
        · simp [aROFromROP]
        · simp [aROFromROP],
      fun k ↦ by
        rw [hb0]; fin_cases k
        · simp only [bROFromROP, r, hr1_last,
            show (0 : Fin 3).1 = 0 from rfl, show (1 : Fin 4).1 = 1 from rfl,
            show (2 : Fin 4).1 = 2 from rfl, show (3 : Fin 4).1 = 3 from rfl,
            show ¬ (1 = 3) by decide, show ¬ (2 = 3) by decide, ↓reduceIte, zero_add,
            show 0 < n' + 4 by omega, ↓reduceDIte]
          simp only [η, Fin.rev, neg_neg]
          exact congrArg P (Fin.ext (by dsimp only; omega))
        · simp only [bROFromROP, r, hr1_last,
            show (1 : Fin 3).1 = 1 from rfl, show (2 : Fin 4).1 = 2 from rfl, show (3 : Fin 4).1 = 3 from rfl,
            show ¬ (2 = 3) by decide, ↓reduceIte, zero_add,
            show 1 < n' + 4 by omega, ↓reduceDIte]
          simp only [η, Fin.rev, neg_neg]
          exact congrArg P (Fin.ext (by dsimp only; omega))
        · simp only [bROFromROP, r, hr1_last,
            show (2 : Fin 3).1 = 2 from rfl, show (3 : Fin 4).1 = 3 from rfl, ↓reduceIte,
            show 2 < n' + 4 by omega, ↓reduceDIte]
          simp only [η, Fin.rev, neg_neg]
          exact congrArg P (Fin.ext (by dsimp only; omega)),
      fun k ↦ by
        rw [hb1]; fin_cases k
        · simp [bROFromROP]
        · simp only [bROFromROP, r, hr1_last,
            show (1 : Fin 3).1 = 1 from rfl, show (2 : Fin 4).1 = 2 from rfl, show (3 : Fin 4).1 = 3 from rfl,
            show ¬ (2 = 3) by decide, ↓reduceIte, zero_add,
            show (1 = 1 ∧ 1 ≤ n' + 4) ∨ (1 = 2 ∧ 3 ≤ n' + 4) by omega, ↓reduceDIte]
          simp only [η, Fin.rev, neg_neg]
          exact congrArg P (Fin.ext (by dsimp only; omega))
        · simp only [bROFromROP, r, hr1_last,
            show (2 : Fin 3).1 = 2 from rfl, show (3 : Fin 4).1 = 3 from rfl, ↓reduceIte,
            show (2 = 1 ∧ 1 ≤ n' + 4) ∨ (2 = 2 ∧ 3 ≤ n' + 4) by omega, ↓reduceDIte]
          simp only [η, Fin.rev, neg_neg]
          exact congrArg P (Fin.ext (by dsimp only; omega))⟩

/-- **Part Lam-G**: Layer-F twist of `((0, gLam), 0)` equals `+tV1` for ALL `i, j`. -/
lemma twist_F_gLam (i j : ℕ) (lam : Fin (i + j) → R) (d : Fin (2 * (i + j) + 1)) :
    (fSDR R i j).p 2 ((splitRest R i j).δ 1 ((0, gLam R i j lam), 0)) ⟨rfl⟩ d =
      if h : j + 1 ≤ d.1 ∧ d.1 ≤ 2 * j then
        finRevFunEquiv R (i + j) lam ⟨d.1 - j - 1, by omega⟩
      else 0 := by
  obtain rfl | rfl | ⟨m, rfl⟩ : i = 0 ∨ i = 1 ∨ ∃ m, i = m + 2 := by
    rcases i with _ | _ | m
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨m, rfl⟩)
  · let P := finRevFunEquiv R (0 + j) lam
    let η : Fin j → R := fun d ↦ -(P ⟨d.rev.1, by omega⟩)
    let r : (kronRHomComplex R (.poly 3) (.pPrimeKind j)).X 1 := (gOdomROPSDR R 0 j).i 1 (fun _ ↦ η)
    let a_h : (SDR.twoTermComplex (R := R) (1 - 0) (leftSymKronOp R 3 (.poly 3))).X 1 :=
      (gOdomAOZeroSDR R).h 2 (0, fun _ k u ↦ -(aROFromROP R j r ⟨rfl⟩ k u))
    let b_h : (SDR.twoTermComplex (R := R) (1 - 0) (leftSymKronOp R 3 (.poly 3))).X 1 :=
      (gOdomAOZeroSDR R).h 2 (0, fun _ k u ↦ -(bROFromROP R j r ⟨rfl⟩ k u))
    have hg := gLam_eq_gBlocksELift R 0 j lam
    obtain ⟨_, ha1, _, hb1⟩ := gLam_ab_eval R 0 j lam
    rw [hg, fSDR_p_δ_gOdom_le1 R (Or.inl rfl) a_h b_h (-r) d]
    have hb1' : (if h : j ≤ d.1 ∧ d.1 < j + 3 then b_h.1 ⟨rfl⟩ ⟨d.1 - j, by omega⟩ 1 else 0) =
        (if h : j ≤ d.1 ∧ d.1 < j + 3 then
          if h' : (d.1 - j = 1 ∧ 1 ≤ j) ∨ (d.1 - j = 2 ∧ 3 ≤ j) then P ⟨d.1 - j - 1, by omega⟩ else 0
        else 0) := by
      by_cases h : j ≤ d.1 ∧ d.1 < j + 3
      · rw [dite_eq_left h, dite_eq_left h]; exact hb1 ⟨d.1 - j, by omega⟩
      · rw [dite_eq_right h, dite_eq_right h]
    have ha1' : (if h : 2 * j ≤ d.1 ∧ d.1 < 2 * j + 3 then -(a_h.1 ⟨rfl⟩ ⟨d.1 - 2 * j, by omega⟩ 1) else 0) =
        (if h : 2 * j ≤ d.1 ∧ d.1 < 2 * j + 3 then
          -(if h' : d.1 - 2 * j = 0 ∧ 2 ≤ j then -(P ⟨j - 1, by omega⟩) else 0)
        else 0) := by
      by_cases h : 2 * j ≤ d.1 ∧ d.1 < 2 * j + 3
      · rw [dite_eq_left h, dite_eq_left h]; exact congrArg Neg.neg (ha1 ⟨d.1 - 2 * j, by omega⟩)
      · rw [dite_eq_right h, dite_eq_right h]
    rw [hb1', ha1']
    obtain rfl | rfl | rfl | rfl | ⟨n', rfl⟩ : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ ∃ n', j = n' + 4 := by
      rcases j with _ | _ | _ | _ | n'
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨n', rfl⟩)))
    · split_ifs <;> first | omega | ring
    · split_ifs <;> first | omega | exact congrArg P (Fin.ext (by dsimp only; omega)) | ring
    · split_ifs <;> first | omega | (simp only [neg_neg, zero_add, add_zero]; exact congrArg P (Fin.ext (by dsimp only; omega))) | ring
    · have h3z : (match (3 : ℕ), (-r), d with
          | 0, _, _ | 1, _, _ | 2, _, _ => (0 : R)
          | n + 3, rOP, d =>
            if h : n + 6 ≤ d.1 ∧ d.1 < 2 * n + 6 then
              (rOP.1 ⟨rfl⟩).2 1 ⟨2 * n + 5 - d.1, by change 2 * n + 5 - d.1 < n; omega⟩
            else 0) = 0 := dite_eq_right (show ¬ (0 + 6 ≤ d.1 ∧ d.1 < 2 * 0 + 6) by omega)
      refine ((congrArg (_ + ·) h3z).trans (add_zero _)).trans ?_
      split_ifs <;> first | omega | (simp only [neg_neg, zero_add, add_zero]; exact congrArg P (Fin.ext (by dsimp only; omega))) | ring
    · obtain ⟨hr2, _, _⟩ := gOdomROPSDR_i_succ4 R 0 n' η
      have hneg : ((-r).1 ⟨rfl⟩).2 1 = fun v ↦ P ⟨n' + 2 - v.1, by have hv : v.1 < n' + 1 := v.2; omega⟩ := funext fun v ↦ by
        change -(r.1 ⟨rfl⟩).2 1 v = _
        have hv : v.1 < n' + 1 := v.2
        rw [hr2]; simp only [η, Fin.rev, neg_neg, Fin.val_one]
        exact congrArg P (Fin.ext (by dsimp only; omega))
      change (if h : n' + 4 ≤ d.1 ∧ d.1 < n' + 4 + 3 then
          if h' : (d.1 - (n' + 4) = 1 ∧ 1 ≤ n' + 4) ∨ (d.1 - (n' + 4) = 2 ∧ 3 ≤ n' + 4) then P ⟨d.1 - (n' + 4) - 1, by omega⟩ else 0
        else 0) +
        (if h : 2 * (n' + 4) ≤ d.1 ∧ d.1 < 2 * (n' + 4) + 3 then
          -(if h' : d.1 - 2 * (n' + 4) = 0 ∧ 2 ≤ n' + 4 then -(P ⟨n' + 4 - 1, by omega⟩) else 0)
        else 0) +
        (if h : (n' + 1) + 6 ≤ d.1 ∧ d.1 < 2 * (n' + 1) + 6 then
          ((-r).1 ⟨rfl⟩).2 1 ⟨2 * (n' + 1) + 5 - d.1, by change 2 * (n' + 1) + 5 - d.1 < n' + 1; omega⟩
        else 0) = _
      rw [hneg]
      split_ifs <;> first | omega | (simp only [neg_neg, zero_add, add_zero]; exact congrArg P (Fin.ext (by dsimp only; omega))) | ring
  · let P := finRevFunEquiv R (1 + j) lam
    let η : Fin j → R := fun d ↦ -(P ⟨d.rev.1, by omega⟩)
    let r : (kronRHomComplex R (.poly 3) (.pPrimeKind j)).X 1 := (gOdomROPSDR R 1 j).i 1 (fun _ ↦ η)
    let a_h : (SDR.twoTermComplex (R := R) (1 - 0) (leftSymKronOp R 3 (.poly 3))).X 1 :=
      (gOdomAOZeroSDR R).h 2 (0, fun _ k u ↦ -(aROFromROP R j r ⟨rfl⟩ k u))
    let b_h : (SDR.twoTermComplex (R := R) (1 - 0) (leftSymKronOp R 3 (.poly 3))).X 1 :=
      (gOdomAOZeroSDR R).h 2 (0, fun _ k u ↦ -(bROFromROP R j r ⟨rfl⟩ k u))
    have hg := gLam_eq_gBlocksELift R 1 j lam
    obtain ⟨_, ha1, _, hb1⟩ := gLam_ab_eval R 1 j lam
    rw [hg, fSDR_p_δ_gOdom_le1 R (Or.inr rfl) a_h b_h (-r) d]
    have hb1' : (if h : j ≤ d.1 ∧ d.1 < j + 3 then b_h.1 ⟨rfl⟩ ⟨d.1 - j, by omega⟩ 1 else 0) =
        (if h : j ≤ d.1 ∧ d.1 < j + 3 then
          if h' : (d.1 - j = 1 ∧ 1 ≤ j) ∨ (d.1 - j = 2 ∧ 3 ≤ j) then P ⟨d.1 - j - 1, by omega⟩ else 0
        else 0) := by
      by_cases h : j ≤ d.1 ∧ d.1 < j + 3
      · rw [dite_eq_left h, dite_eq_left h]; exact hb1 ⟨d.1 - j, by omega⟩
      · rw [dite_eq_right h, dite_eq_right h]
    have ha1' : (if h : 2 * j ≤ d.1 ∧ d.1 < 2 * j + 3 then -(a_h.1 ⟨rfl⟩ ⟨d.1 - 2 * j, by omega⟩ 1) else 0) =
        (if h : 2 * j ≤ d.1 ∧ d.1 < 2 * j + 3 then
          -(if h' : d.1 - 2 * j = 0 ∧ 2 ≤ j then -(P ⟨j - 1, by omega⟩) else 0)
        else 0) := by
      by_cases h : 2 * j ≤ d.1 ∧ d.1 < 2 * j + 3
      · rw [dite_eq_left h, dite_eq_left h]; exact congrArg Neg.neg (ha1 ⟨d.1 - 2 * j, by omega⟩)
      · rw [dite_eq_right h, dite_eq_right h]
    rw [hb1', ha1']
    obtain rfl | rfl | rfl | rfl | ⟨n', rfl⟩ : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ ∃ n', j = n' + 4 := by
      rcases j with _ | _ | _ | _ | n'
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨n', rfl⟩)))
    · split_ifs <;> first | omega | ring
    · split_ifs <;> first | omega | exact congrArg P (Fin.ext (by dsimp only; omega)) | ring
    · split_ifs <;> first | omega | (simp only [neg_neg, zero_add, add_zero]; exact congrArg P (Fin.ext (by dsimp only; omega))) | ring
    · have h3z : (match (3 : ℕ), (-r), d with
          | 0, _, _ | 1, _, _ | 2, _, _ => (0 : R)
          | n + 3, rOP, d =>
            if h : n + 6 ≤ d.1 ∧ d.1 < 2 * n + 6 then
              (rOP.1 ⟨rfl⟩).2 1 ⟨2 * n + 5 - d.1, by change 2 * n + 5 - d.1 < n; omega⟩
            else 0) = 0 := dite_eq_right (show ¬ (0 + 6 ≤ d.1 ∧ d.1 < 2 * 0 + 6) by omega)
      refine ((congrArg (_ + ·) h3z).trans (add_zero _)).trans ?_
      split_ifs <;> first | omega | (simp only [neg_neg, zero_add, add_zero]; exact congrArg P (Fin.ext (by dsimp only; omega))) | ring
    · obtain ⟨hr2, _, _⟩ := gOdomROPSDR_i_succ4 R 1 n' η
      have hneg : ((-r).1 ⟨rfl⟩).2 1 = fun v ↦ P ⟨n' + 2 - v.1, by have hv : v.1 < n' + 1 := v.2; omega⟩ := funext fun v ↦ by
        change -(r.1 ⟨rfl⟩).2 1 v = _
        have hv : v.1 < n' + 1 := v.2
        rw [hr2]; simp only [η, Fin.rev, neg_neg, Fin.val_one]
        exact congrArg P (Fin.ext (by dsimp only; omega))
      change (if h : n' + 4 ≤ d.1 ∧ d.1 < n' + 4 + 3 then
          if h' : (d.1 - (n' + 4) = 1 ∧ 1 ≤ n' + 4) ∨ (d.1 - (n' + 4) = 2 ∧ 3 ≤ n' + 4) then P ⟨d.1 - (n' + 4) - 1, by omega⟩ else 0
        else 0) +
        (if h : 2 * (n' + 4) ≤ d.1 ∧ d.1 < 2 * (n' + 4) + 3 then
          -(if h' : d.1 - 2 * (n' + 4) = 0 ∧ 2 ≤ n' + 4 then -(P ⟨n' + 4 - 1, by omega⟩) else 0)
        else 0) +
        (if h : (n' + 1) + 6 ≤ d.1 ∧ d.1 < 2 * (n' + 1) + 6 then
          ((-r).1 ⟨rfl⟩).2 1 ⟨2 * (n' + 1) + 5 - d.1, by change 2 * (n' + 1) + 5 - d.1 < n' + 1; omega⟩
        else 0) = _
      rw [hneg]
      split_ifs <;> first | omega | (simp only [neg_neg, zero_add, add_zero]; exact congrArg P (Fin.ext (by dsimp only; omega))) | ring
  · let P := finRevFunEquiv R (m + 2 + j) lam
    let η : Fin j → R := fun d ↦ -(P ⟨d.rev.1, by omega⟩)
    let r : (kronRHomComplex R (.poly 3) (.pPrimeKind j)).X 1 := (gOdomROPSDR R (m + 2) j).i 1 (fun _ ↦ η)
    let a_h : (SDR.twoTermComplex (R := R) (1 - 0) (leftSymKronOp R 3 (.poly 3))).X 1 :=
      (gOdomAOZeroSDR R).h 2 (0, fun _ k u ↦ -(aROFromROP R j r ⟨rfl⟩ k u))
    let b_h : (SDR.twoTermComplex (R := R) (1 - 0) (leftSymKronOp R 3 (.poly 3))).X 1 :=
      (gOdomAOZeroSDR R).h 2 (0, fun _ k u ↦ -(bROFromROP R j r ⟨rfl⟩ k u))
    have hg := gLam_eq_gBlocksELift R (m + 2) j lam
    obtain ⟨ha0, _, hb0, _⟩ := gLam_ab_eval R (m + 2) j lam
    rw [hg, fSDR_p_succ2]
    have hw : (w0SDR R (m + 2) j).p 2 ((layerFSplitEquiv R (m + 2) j 2 ((splitRest R (m + 2) j).δ 1
        ((0, gBlocksELift R (m + 2) j 1 ((0, ((0, (a_h, b_h)), -r)), (0, 0)) 0), 0))).2.1) ⟨rfl⟩ =
        fun t u ↦ if u.1 = 0 then
          (if h : j + 1 ≤ t.1 ∧ t.1 ≤ 2 * j then P ⟨t.1 - j - 1, by omega⟩ else 0)
        else 0 := by
      funext t u
      rw [w0SDR_p_δ_gOdom_succ2 R a_h b_h (-r) ha0 t u]
      by_cases hu : u.1 = 0
      · simp only [hu, ↓reduceIte]
        have hb0' : (if h : j + 1 ≤ t.1 ∧ t.1 < j + 4 then b_h.1 ⟨rfl⟩ ⟨t.1 - j - 1, by omega⟩ 0 else 0) =
            (if h : j + 1 ≤ t.1 ∧ t.1 < j + 4 then
              if h' : t.1 - j - 1 < j then P ⟨t.1 - j - 1, by omega⟩ else 0
            else 0) := by
          by_cases h : j + 1 ≤ t.1 ∧ t.1 < j + 4
          · rw [dite_eq_left h, dite_eq_left h]; exact hb0 ⟨t.1 - j - 1, by omega⟩
          · rw [dite_eq_right h, dite_eq_right h]
        rw [hb0']
        obtain rfl | rfl | rfl | rfl | ⟨n', rfl⟩ : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ ∃ n', j = n' + 4 := by
          rcases j with _ | _ | _ | _ | n'
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨n', rfl⟩)))
        · split_ifs <;> first | omega | ring
        · split_ifs <;> first | omega | (simp only [add_zero]; exact congrArg P (Fin.ext (by dsimp only; omega))) | ring
        · split_ifs <;> first | omega | (simp only [add_zero]; exact congrArg P (Fin.ext (by dsimp only; omega))) | ring
        · have h3z : (match (3 : ℕ), (-r), t with
              | 0, _, _ | 1, _, _ | 2, _, _ => (0 : R)
              | n + 3, rOP, t =>
                if h : n + 7 ≤ t.1 ∧ t.1 < 2 * n + 7 then
                  (rOP.1 ⟨rfl⟩).2 0 ⟨2 * n + 6 - t.1, by change 2 * n + 6 - t.1 < n; omega⟩
                else 0) = 0 := dite_eq_right (show ¬ (0 + 7 ≤ t.1 ∧ t.1 < 2 * 0 + 7) by omega)
          refine ((congrArg (_ + ·) h3z).trans (add_zero _)).trans ?_
          split_ifs <;> first | omega | exact congrArg P (Fin.ext (by dsimp only; omega)) | ring
        · obtain ⟨hr2, _, _⟩ := gOdomROPSDR_i_succ4 R (m + 2) n' η
          have hneg : ((-r).1 ⟨rfl⟩).2 0 = fun v ↦ P ⟨n' + 3 - v.1, by have hv : v.1 < n' + 1 := v.2; omega⟩ := funext fun v ↦ by
            change -(r.1 ⟨rfl⟩).2 0 v = _
            have hv : v.1 < n' + 1 := v.2
            rw [hr2]; simp only [η, Fin.rev, neg_neg, Fin.val_zero]
            exact congrArg P (Fin.ext (by dsimp only; omega))
          change (if h : n' + 4 + 1 ≤ t.1 ∧ t.1 < n' + 4 + 4 then
              if h' : t.1 - (n' + 4) - 1 < n' + 4 then P ⟨t.1 - (n' + 4) - 1, by omega⟩ else 0
            else 0) +
            (if h : (n' + 1) + 7 ≤ t.1 ∧ t.1 < 2 * (n' + 1) + 7 then
              ((-r).1 ⟨rfl⟩).2 0 ⟨2 * (n' + 1) + 6 - t.1, by change 2 * (n' + 1) + 6 - t.1 < n' + 1; omega⟩
            else 0) = _
          rw [hneg]
          split_ifs <;> first | omega | (simp only [zero_add, add_zero]; exact congrArg P (Fin.ext (by dsimp only; omega))) | ring
      · simp only [hu, ↓reduceIte]
    change step2InjProj R (2 * j + 3) m ((w0SDR R (m + 2) j).p 2 ((layerFSplitEquiv R (m + 2) j 2
      ((splitRest R (m + 2) j).δ 1 ((0, gBlocksELift R (m + 2) j 1 ((0, ((0, (a_h, b_h)), -r)), (0, 0)) 0), 0))).2.1) ⟨rfl⟩) _ = _
    rw [hw]
    dsimp only [step2InjProj, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [Fin.val_cast]
    rw [Finset.sum_eq_single (0 : Fin (m + 1))]
    · simp only [Fin.val_zero, mul_zero, Nat.zero_le, Nat.sub_zero, true_and, ↓reduceIte]
      split_ifs <;> first | omega | rfl
    · intro u _ hu
      have hne : u.1 ≠ 0 := fun h ↦ hu (Fin.ext h)
      split_ifs <;> simp [hne]
    · intro ha; exact absurd (Finset.mem_univ _) ha

/-! ## Section 4: Part Lam Assembly — `twist_F_cocycleLam` -/

/-- **Part Lam**: `(fSDR R i j).p 2 ((splitRest R i j).δ 1 (cocycleLam R i j lam)) ⟨rfl⟩ = -(smallD1 R i j (0, lam, 0))`
for ALL `i, j : ℕ` and `lam : Fin (i + j) → R`! -/
theorem twist_F_cocycleLam (i j : ℕ) (lam : Fin (i + j) → R) :
    (fSDR R i j).p 2 ((splitRest R i j).δ 1 (cocycleLam R i j lam)) ⟨rfl⟩ =
      -(smallD1 R i j (0, lam, 0)) := by
  have hsplit : cocycleLam R i j lam =
      ((nLam R i j lam, 0), 0) + ((0, gLam R i j lam), 0) + ((0, 0), abLam R i j lam) := by
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · change nLam R i j lam = nLam R i j lam + 0 + 0; simp
    · change gLam R i j lam = 0 + gLam R i j lam + 0; simp
    · change abLam R i j lam = 0 + 0 + abLam R i j lam; simp
  let x1 : (fComplex R i j).X 2 := (splitRest R i j).δ 1 ((nLam R i j lam, 0), 0)
  let x2 : (fComplex R i j).X 2 := (splitRest R i j).δ 1 ((0, gLam R i j lam), 0)
  let x3 : (fComplex R i j).X 2 := (splitRest R i j).δ 1 ((0, 0), abLam R i j lam)
  have hδ : ((splitRest R i j).δ 1 (cocycleLam R i j lam) : (fComplex R i j).X 2) = x1 + x2 + x3 := by
    change (splitRest R i j).δ 1 (cocycleLam R i j lam) =
      (splitRest R i j).δ 1 ((nLam R i j lam, 0), 0) +
      (splitRest R i j).δ 1 ((0, gLam R i j lam), 0) +
      (splitRest R i j).δ 1 ((0, 0), abLam R i j lam)
    rw [hsplit, map_add, map_add]
  have hp : (fSDR R i j).p 2 ((splitRest R i j).δ 1 (cocycleLam R i j lam)) =
      (fSDR R i j).p 2 x1 + (fSDR R i j).p 2 x2 + (fSDR R i j).p 2 x3 := by
    exact (congrArg ((fSDR R i j).p 2) hδ).trans ((map_add ((fSDR R i j).p 2) (x1 + x2) x3).trans
      (congrArg (· + (fSDR R i j).p 2 x3) (map_add ((fSDR R i j).p 2) x1 x2)))
  rw [hp]
  funext d
  change (fSDR R i j).p 2 ((splitRest R i j).δ 1 ((nLam R i j lam, 0), 0)) ⟨rfl⟩ d +
      (fSDR R i j).p 2 ((splitRest R i j).δ 1 ((0, gLam R i j lam), 0)) ⟨rfl⟩ d +
      (fSDR R i j).p 2 ((splitRest R i j).δ 1 ((0, 0), abLam R i j lam)) ⟨rfl⟩ d =
    -(smallD1Fun R i j (0, lam, 0) d)
  rw [twist_F_nLam, twist_F_gLam, twist_F_abLam]
  dsimp only [smallD1Fun, Pi.zero_apply, finRevFunEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk]
  have hM1 : (if h : 2 * j ≤ d.1 ∧ d.1 < i + 2 * j then
        lam ⟨i + j - 1 - (d.1 - j), by omega⟩ else 0) =
      (if h : 2 * j ≤ d.1 ∧ d.1 < i + 2 * j then
        lam ⟨i + 2 * j - 1 - d.1, by omega⟩ else 0) := by
    by_cases h : 2 * j ≤ d.1 ∧ d.1 < i + 2 * j
    · rw [dite_eq_left h, dite_eq_left h]; exact congrArg lam (Fin.ext (by dsimp only; omega))
    · rw [dite_eq_right h, dite_eq_right h]
  have hV1 : (if h : j + 1 ≤ d.1 ∧ d.1 ≤ 2 * j then
        lam ⟨i + j - 1 - (d.1 - j - 1), by omega⟩ else 0) =
      (if h : j + 1 ≤ d.1 ∧ d.1 ≤ 2 * j then
        lam ⟨i + 2 * j - d.1, by omega⟩ else 0) := by
    by_cases h : j + 1 ≤ d.1 ∧ d.1 ≤ 2 * j
    · rw [dite_eq_left h, dite_eq_left h]; exact congrArg lam (Fin.ext (by dsimp only; omega))
    · rw [dite_eq_right h, dite_eq_right h]
  have hM2 : (if h : 2 * j + 1 ≤ d.1 ∧ d.1 < 2 * (i + j) ∧ d.1 % 2 = 1 then
        -(lam ⟨i + j - 1 - (j + (d.1 - 2 * j - 1) / 2), by omega⟩) else 0) =
      -(if h : 2 * j + 1 ≤ d.1 ∧ d.1 < 2 * (i + j) ∧ d.1 % 2 = 1 then
        lam ⟨(2 * (i + j) - 1 - d.1) / 2, by omega⟩ else 0) := by
    by_cases h : 2 * j + 1 ≤ d.1 ∧ d.1 < 2 * (i + j) ∧ d.1 % 2 = 1
    · rw [dite_eq_left h, dite_eq_left h]; exact congrArg (fun x ↦ -(lam x)) (Fin.ext (by dsimp only; omega))
    · rw [dite_eq_right h, dite_eq_right h, neg_zero]
  rw [hM1, hV1, hM2]
  split_ifs <;> ring

end TwistLam

end IntegralARC.ProjectiveLine
