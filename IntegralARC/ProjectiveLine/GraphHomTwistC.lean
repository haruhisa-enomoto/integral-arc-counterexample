/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.GraphHomTwistC1

/-! # Part C (Regime 4 and Full Assembly `twist_F_cocycleC`)

This module completes Part C of the Layer-F twist calculation:
- **Section 1**: Local helpers (`dif_t`, `p1AVal_mul_*_zero`, `p1AVal_gCoreP_ab_vecs`,
  `graphRaw_iota1_pa_on_pSrcVec1`, `graphRaw_src0_ops`) and the universal `rPP`-supported
  cocycle builder `exists_gCoreP_cocycle_of_rPP` (for explicit sparse `pB`, `rB`, `ab0`, `c0`
  with `hP = 0` and `Q = 0`).
- **Section 2**: Exact additive Layer-F twists for arbitrary `a0` (with `a0 k 0 = 0`) and `b0`
  at `i = 0, 1`, plus sparse `pB`/`rB` evaluation lemmas and `graphRaw` action lemmas for
  `rel7_1`, `iota1`, `xQ`, `h1`, `h0`.
- **Section 3**: **Regime 4** (`i < k.1 ∧ k.1 < j`, so `i + 2 ≤ j`), proved in 5 explicit
  sparse cases with `hP = 0` and `A = B = 0`:
  1. `i = 0, j = 2` (`k = 1`)
  2. `i = 0, j = mj + 3` (`1 ≤ k ≤ mj + 2`)
  3. `i = 1, j = mj + 3` (`2 ≤ k ≤ mj + 2`)
  4. `i = 2, j = mj + 3` (`3 ≤ k ≤ mj + 2`)
  5. `i = mi + 3, j = mj + 3` (`mi + 3 < k < mj + 3`)
- **Section 4**: Full assembly `twist_F_cocycleC` across all four regimes.
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra DifferentialGraded
open scoped BigOperators

section PartC

variable (R : Type) [CommRing R]

private lemma dif_t {α : Sort*} {p : Prop} [Decidable p] (h : p) {a : p → α} {b : ¬ p → α} :
    (if hp : p then a hp else b hp) = a h := by split_ifs; rfl

private lemma dif_f {α : Sort*} {p : Prop} [Decidable p] (h : ¬ p) {a : p → α} {b : ¬ p → α} :
    (if hp : p then a hp else b hp) = b h := by split_ifs; rfl

private lemma if_t {α : Sort*} {p : Prop} [Decidable p] (h : p) {a b : α} :
    (if p then a else b) = a := ite_eq_left_iff.mpr fun hn ↦ absurd h hn

private lemma if_f {α : Sort*} {p : Prop} [Decidable p] (h : ¬ p) {a b : α} :
    (if p then a else b) = b := ite_eq_right_iff.mpr fun hp ↦ absurd hp h

private lemma act_mul {i : ℕ} (a b : pathAlgebra R (P1V false)) (x : (graphRaw R i).Carrier) :
    ((graphRaw R i).action false (a * b)).unop x =
      ((graphRaw R i).action false b).unop (((graphRaw R i).action false a).unop x) := by
  rw [map_mul, MulOpposite.unop_mul]; rfl

private lemma act_pA {i : ℕ} (l : P1Label) (hl0 : l.isPin = false) (x : (graphRaw R i).Carrier) :
    ((graphRaw R i).action false (pA R (withPin := false) l hl0)).unop x =
      (graphRaw R i).labelEnd l x :=
  congrArg (fun f ↦ f x) ((graphRaw R i).action_pA false l hl0)

private lemma p1AVal_mul_lz {i j : ℕ} {s : ℤ} (f : P1Var0 R i j s)
    (a b : pathAlgebra R (P1V false)) (ha : ∀ x, p1AVal f a x = 0) (x : (graphRaw R i).Carrier) :
    p1AVal f (a * b) x = p1AVal f b (((graphRaw R i).action false a).unop x) := by
  rw [p1AVal_mul_path, ha, map_zero, add_zero]

private lemma p1AVal_mul_rz {i j : ℕ} {s : ℤ} (f : P1Var0 R i j s)
    (a b : pathAlgebra R (P1V false)) (hb : ∀ x, p1AVal f b x = 0) (x : (graphRaw R i).Carrier) :
    p1AVal f (a * b) x = ((graphRaw R j).action false b).unop (p1AVal f a x) := by
  rw [p1AVal_mul_path, hb, zero_add]

private lemma p1AVal_mul_zb {i j : ℕ} {s : ℤ} (f : P1Var0 R i j s)
    (a b : pathAlgebra R (P1V false)) (ha : ∀ x, p1AVal f a x = 0) (hb : ∀ x, p1AVal f b x = 0)
    (x : (graphRaw R i).Carrier) : p1AVal f (a * b) x = 0 := by
  rw [p1AVal_mul_path, ha, hb, map_zero, add_zero]

private lemma p1AVal_dot3_z {i j : ℕ} {s : ℤ} (f : P1Var0 R i j s)
    (a c : Fin 3 → pathAlgebra R (P1V false)) (b : pathAlgebra R (P1V false))
    (ha : ∀ k x, p1AVal f (a k) x = 0) (hb : ∀ x, p1AVal f b x = 0) (hc : ∀ k x, p1AVal f (c k) x = 0)
    (x : (graphRaw R i).Carrier) : p1AVal f (dot3 R a b c) x = 0 := by
  dsimp only [dot3]
  rw [p1AVal_add_path, p1AVal_add_path,
    p1AVal_mul_zb R f _ _ (fun y ↦ p1AVal_mul_zb R f _ _ (ha 0) hb y) (hc 0),
    p1AVal_mul_zb R f _ _ (fun y ↦ p1AVal_mul_zb R f _ _ (ha 1) hb y) (hc 1),
    p1AVal_mul_zb R f _ _ (fun y ↦ p1AVal_mul_zb R f _ _ (ha 2) hb y) (hc 2), add_zero, add_zero]

private lemma p1AVal_tele3_z {i j : ℕ} {s : ℤ} (f : P1Var0 R i j s)
    (a : Fin 3 → pathAlgebra R (P1V false)) (aR : Fin 4 → pathAlgebra R (P1V false))
    (b : pathAlgebra R (P1V false))
    (c : Fin 3 → pathAlgebra R (P1V false)) (cR : Fin 2 → pathAlgebra R (P1V false))
    (ha : ∀ k x, p1AVal f (a k) x = 0) (haR : ∀ k x, p1AVal f (aR k) x = 0)
    (hb : ∀ x, p1AVal f b x = 0) (hc : ∀ k x, p1AVal f (c k) x = 0)
    (hcR : ∀ k x, p1AVal f (cR k) x = 0) (hxR : ∀ x, p1AVal f (xR R) x = 0)
    (hxQ : ∀ x, p1AVal f (xQ R) x = 0) (hyQ : ∀ x, p1AVal f (yQ R) x = 0)
    (x : (graphRaw R i).Carrier) : p1AVal f (tele3 R a aR b c cR) x = 0 := by
  dsimp only [tele3]
  have m3 : ∀ p q r, (∀ y, p1AVal f p y = 0) → (∀ y, p1AVal f q y = 0) →
      (∀ y, p1AVal f r y = 0) → ∀ y, p1AVal f (p * q * r) y = 0 :=
    fun p q r hp hq hr y ↦ p1AVal_mul_zb R f _ _ (fun z ↦ p1AVal_mul_zb R f _ _ hp hq z) hr y
  have m4 : ∀ p q r t, (∀ y, p1AVal f p y = 0) → (∀ y, p1AVal f q y = 0) →
      (∀ y, p1AVal f r y = 0) → (∀ y, p1AVal f t y = 0) → ∀ y, p1AVal f (p * q * r * t) y = 0 :=
    fun p q r t hp hq hr ht y ↦ p1AVal_mul_zb R f _ _ (m3 p q r hp hq hr) ht y
  rw [p1AVal_sub_path, p1AVal_sub_path, p1AVal_sub_path, p1AVal_add_path, p1AVal_add_path,
    m4 _ _ _ _ (haR 0) hb (hc 0) hxQ, m4 _ _ _ _ (haR 3) hb (hc 2) hyQ,
    m4 _ _ _ _ (haR 1) hb (hc 1) hxQ, m4 _ _ _ _ hxR (ha 0) hb (hcR 0),
    m4 _ _ _ _ (haR 2) hb (hc 2) hxQ, m4 _ _ _ _ hxR (ha 1) hb (hcR 1)]; abel

private lemma pSrcVec1_mem_deg0 (i : ℕ) (hi : i = 0 ∨ i = 1) (u : Fin (pSrcDim1 i)) :
    pSrcVec1 R i u ∈ (graphRaw R i).degSub 0 := by
  intro w; rcases hi with rfl | rfl <;> (by_cases h : w = 1 <;> [subst h; skip] <;> simp [pSrcVec1, singleV])
  all_goals (split_ifs <;> [contradiction; rfl])

private lemma graphRaw_g_eVec (n : ℕ) : (graphRaw R n).labelEnd .g (eVec R n) = hVec R n := by
  funext w; by_cases hw : w = 5
  · subst hw; rw [(graphRaw R n).labelEnd_apply_self]
    dsimp [eVec, hVec, graphRaw, graphAct00]; rw [singleV_apply_self, singleV_apply_self]
    exact Prod.ext rfl (map_zero _)
  · rw [(graphRaw R n).labelEnd_apply_ne hw, hVec, singleV_apply_ne R _ hw]

private lemma graphRaw_t_eVec (n : ℕ) : (graphRaw R n).labelEnd .t (eVec R n) = hVec R n := by
  funext w; by_cases hw : w = 5
  · subst hw; rw [(graphRaw R n).labelEnd_apply_self]
    dsimp [eVec, hVec, graphRaw, graphAct00]; rw [singleV_apply_self, singleV_apply_self]
    exact Prod.ext rfl (map_zero _)
  · rw [(graphRaw R n).labelEnd_apply_ne hw, hVec, singleV_apply_ne R _ hw]

private lemma graphRaw_labelEnd_eq_zero (n : ℕ) (l : P1Label)
    (h0 : ∀ h : l.deg = 0, graphAct00 R n l h = 0 ∧ graphAct11 R n l h = 0)
    (h1 : ∀ h : l.deg = -1, graphAct10 R n l h = 0) :
    (graphRaw R n).labelEnd l = 0 := by
  apply LinearMap.ext; intro x; funext w; by_cases hw : w = l.src
  · subst hw; rw [(graphRaw R n).labelEnd_apply_self]; dsimp only [graphRaw]
    split_ifs with hd0 hd1
    · rw [(h0 hd0).1, (h0 hd0).2]; rfl
    · rw [h1 hd1]; rfl
    · rfl
  · exact (graphRaw R n).labelEnd_apply_ne hw x

private lemma pSrcVec0_eq_pTgtVec (m : ℕ) (r : Fin (m + 1)) :
    pSrcVec0 R (m + 2) r = pTgtVec R (m + 2) r := rfl

private lemma p1AVal_d_eq_zero_of_all_zero {i j : ℕ} (f : P1Var0 R i j 1)
    (l : P1Label) (hl0 : l.isPin = false)
    (hV : ∀ x, (graphRaw R j).labelEnd l (p1VVal f x) = p1VVal f ((graphRaw R i).labelEnd l x))
    (hB : ∀ x, p1AVal f (p1LabelBoundary (withPin := false) R l) x = 0) :
    ∀ x, p1AVal (p1VarD f) (pA R (withPin := false) l hl0) x = 0 := fun x ↦ by
  rw [show p1AVal (p1VarD f) (pA R (withPin := false) l hl0) = 0 from
    p1AVal_d_eq_zero_of_v_and_bdry R f ⟨l, hl0⟩ hV hB]; rfl

private lemma p1AVal_gBlocks_kron0_zero {i j : ℕ} (cp : GCorePX R i j 1) (isX : Bool)
    (h : ∀ hd, if isX then (cp.1.2.2 hd).1 = 0 else (cp.1.2.2 hd).2 = 0)
    (x : (graphRaw R i).Carrier) :
    p1AVal (gBlocksToP1Var R i j 1 ((0, 0), (0, cp))) (pA R (.kron 0 isX) rfl) x = 0 := by
  let b : GBlocksX R i j 1 := ((0, 0), (0, cp))
  have hx0 : x = singleV R (graphRaw R i) 0 (x 0) + (x - singleV R (graphRaw R i) 0 (x 0)) := (add_sub_cancel _ _).symm
  funext w; by_cases hw : w = 1
  · subst hw
    have hne : p1AVal (gBlocksToP1Var R i j 1 b) (pA R (.kron 0 isX) rfl) x =
        p1AVal (gBlocksToP1Var R i j 1 b) (pA R (.kron 0 isX) rfl) (singleV R (graphRaw R i) 0 (x 0)) := by
      funext t; by_cases ht : t = 1
      · subst ht; unfold gBlocksToP1Var gNoTToP1Var
        rw [p1AVal_layerGToP1Var_of_layer2 R _ ⟨.kron 0 isX, rfl⟩ rfl,
          p1AVal_layerGToP1Var_of_layer2 R _ ⟨.kron 0 isX, rfl⟩ rfl,
          singleV_apply_self, singleV_apply_self, singleV_apply_self]
      · rw [p1AVal_gBlocksToP1Var_ne_src R b (.kron 0 isX) rfl rfl _ ht,
          p1AVal_gBlocksToP1Var_ne_src R b (.kron 0 isX) rfl rfl _ ht]
    rw [hne]
    have hsum : singleV R (graphRaw R i) 0 (x 0) =
        ∑ u : Fin (KronKind.pKind i).dimTgt, (pTgtEval R i (singleV R (graphRaw R i) 0 (x 0)) u) • pTgtVec R i u := by
      funext t; rw [Finset.sum_apply]; by_cases ht : t = 0
      · subst ht; rw [singleV_apply_self]; rcases i with _ | _ | mi
        · refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0)
          fin_cases r; simp [pTgtEval, pTgtVec, kronPairEval, kronPairVec, KronKind.pKind, singleV]
        · refine Prod.ext (funext fun r ↦ r.elim0) (funext fun r ↦ r.elim0)
        · refine Prod.ext (funext fun r ↦ r.elim0) (funext fun r ↦ ?_)
          rw [Prod.snd_sum, Finset.sum_apply, Finset.sum_eq_single r]
          · simp [pTgtEval, pTgtVec, kronPairEval, kronPairVec, KronKind.pKind, singleV]
          · intro u _ hu; rw [Pi.smul_apply, Prod.smul_snd, Pi.smul_apply, pTgtVec, singleV_apply_self]
            dsimp [kronPairVec, KronKind.pKind]; rw [Pi.single_apply, if_f (fun hc ↦ hu (Fin.ext (congrArg Fin.val hc)).symm), mul_zero]
          · intro ha; exact absurd (Finset.mem_univ r) ha
      · rw [singleV_apply_ne R _ ht]; exact (Finset.sum_eq_zero fun u _ ↦ by
          rw [Pi.smul_apply, pTgtVec, singleV_apply_ne R _ ht, smul_zero]).symm
    rw [hsum, map_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    rw [map_smul, Pi.smul_apply]
    suffices p1AVal (gBlocksToP1Var R i j 1 b) (pA R (.kron 0 isX) rfl) (pTgtVec R i u) 1 = 0 by rw [this, smul_zero]
    have hev : ∀ v, pSrcEval R j (p1AVal (gBlocksToP1Var R i j 1 b) (pA R (.kron 0 isX) rfl) (pTgtVec R i u)) v = 0 := fun v ↦ by
      rw [pSrcEval_aVal_kron0]; by_cases hd : 1 = (KronKind.pKind j).deg - (KronKind.pKind i).deg + 1
      · rw [dif_t hd]; have hh := h ⟨hd⟩; cases isX <;> simp only [Bool.false_eq_true, ↓reduceIte] at hh ⊢ <;> rw [show b.2.2.1.2 = cp.1.2 from rfl, hh] <;> rfl
      · rw [dif_f hd]
    rcases j with _ | _ | mj
    · exact Prod.ext (funext fun v ↦ hev v) (funext fun v ↦ v.elim0)
    · exact Prod.ext (funext fun v ↦ hev v) (funext fun v ↦ v.elim0)
    · exact Prod.ext (funext fun v ↦ v.elim0) (funext fun v ↦ hev v)
  · exact p1AVal_gBlocksToP1Var_ne_src R b (.kron 0 isX) rfl rfl x hw

private lemma p1AVal_gBlocks_kron1_zero {i j : ℕ} (cp : GCorePX R i j 1) (isX : Bool)
    (h : ∀ hd, if isX then (cp.2.1.2.2.2 hd).1 = 0 else (cp.2.1.2.2.2 hd).2 = 0)
    (x : (graphRaw R i).Carrier) :
    p1AVal (gBlocksToP1Var R i j 1 ((0, 0), (0, cp))) (pA R (.kron 1 isX) rfl) x = 0 := by
  let b : GBlocksX R i j 1 := ((0, 0), (0, cp))
  funext w; by_cases hw : w = 3
  · subst hw
    have hne : p1AVal (gBlocksToP1Var R i j 1 b) (pA R (.kron 1 isX) rfl) x =
        p1AVal (gBlocksToP1Var R i j 1 b) (pA R (.kron 1 isX) rfl) (singleV R (graphRaw R i) 2 (x 2)) := by
      funext t; by_cases ht : t = 3
      · subst ht; unfold gBlocksToP1Var gNoTToP1Var
        rw [p1AVal_layerGToP1Var_of_layer2 R _ ⟨.kron 1 isX, rfl⟩ rfl,
          p1AVal_layerGToP1Var_of_layer2 R _ ⟨.kron 1 isX, rfl⟩ rfl,
          singleV_apply_self, singleV_apply_self, singleV_apply_self]
      · rw [p1AVal_gBlocksToP1Var_ne_src R b (.kron 1 isX) rfl rfl _ ht,
          p1AVal_gBlocksToP1Var_ne_src R b (.kron 1 isX) rfl rfl _ ht]
    rw [hne]
    have hzero_vec : ∀ y : (graphRaw R i).Carrier,
        (∀ v, ppSrcEval R j (p1AVal (gBlocksToP1Var R i j 1 b) (pA R (.kron 1 isX) rfl) y) v = 0) →
        (∀ v, oSrcEval R j (p1AVal (gBlocksToP1Var R i j 1 b) (pA R (.kron 1 isX) rfl) y) v = 0) →
        p1AVal (gBlocksToP1Var R i j 1 b) (pA R (.kron 1 isX) rfl) y 3 = 0 := fun y hpp ho ↦ by
      apply Prod.ext
      · apply (finSplitEquiv R (r1Dim0_3 j) 4).injective; simp only [Prod.fst_zero, map_zero]
        refine Prod.ext (funext fun v ↦ ?_) (funext fun v ↦ ho v)
        rcases j with _ | _ | _ | _ <;> first | exact hpp v | exact v.elim0
      · funext v; rcases j with _ | _ | _ | _ <;> first | exact v.elim0 | exact hpp v
    have hpp_z : ∀ u, p1AVal (gBlocksToP1Var R i j 1 b) (pA R (.kron 1 isX) rfl) (ppTgtVec R i u) 3 = 0 := fun u ↦
      hzero_vec _ (fun v ↦ by
        rw [ppSrcEval_aVal_kron1_pp]; by_cases hd : 1 = (KronKind.pPrimeKind j).deg - (KronKind.pPrimeKind i).deg + 1
        · rw [dif_t hd]; have hh := h ⟨hd⟩; cases isX <;> simp only [Bool.false_eq_true, ↓reduceIte] at hh ⊢ <;> rw [show b.2.2.2.1.2.2 = cp.2.1.2.2 from rfl, hh] <;> rfl
        · rw [dif_f hd])
        (fun v ↦ by rw [oSrcEval_aVal_kron1_pp]; split_ifs <;> rfl)
    have ho_z : ∀ u, p1AVal (gBlocksToP1Var R i j 1 b) (pA R (.kron 1 isX) rfl) (oTgtVec R i u) 3 = 0 := fun u ↦
      hzero_vec _ (fun v ↦ by rw [ppSrcEval_aVal_kron1_o]; split_ifs <;> rfl)
        (fun v ↦ by rw [oSrcEval_aVal_kron1_o]; split_ifs <;> rfl)
    have hsum : singleV R (graphRaw R i) 2 (x 2) =
        (∑ u : Fin (KronKind.pPrimeKind i).dimTgt, (ppTgtEval R i (singleV R (graphRaw R i) 2 (x 2)) u) • ppTgtVec R i u) +
        (∑ u : Fin 3, (oTgtEval R i (singleV R (graphRaw R i) 2 (x 2)) u) • oTgtVec R i u) := by
      funext t; by_cases ht : t = 2
      · subst ht; rw [Pi.add_apply, Finset.sum_apply, Finset.sum_apply, singleV_apply_self]
        apply Prod.ext
        · apply (finSplitEquiv R (r1Dim0_2 i) 3).injective
          simp only [Prod.fst_add, map_add, Prod.fst_sum, map_sum, Pi.smul_apply, Prod.smul_fst, map_smul,
            ppTgtVec, oTgtVec, singleV, dite_eq_ite, ↓reduceIte, leftSumPair, rightSumPair, LinearEquiv.apply_symm_apply]
          refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ ?_)
          · simp only [Prod.fst_add, Finset.sum_apply, Prod.fst_sum, Prod.smul_fst, Pi.zero_apply, smul_zero, Finset.sum_const_zero, add_zero]
            rcases i with _ | _ | _ | mi
            · fin_cases r <;> simp [Fin.sum_univ_two, ppTgtEval, kronPairEval, kronPairVec, KronKind.pPrimeKind, singleV, leftSumPair, Pi.single_apply]
            · fin_cases r; simp [ppTgtEval, kronPairEval, kronPairVec, KronKind.pPrimeKind, singleV, leftSumPair]
            · exact r.elim0
            · exact r.elim0
          · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, Pi.zero_apply, smul_zero, Finset.sum_const_zero, zero_add]
            have hs : (∑ u : Fin 3, oTgtEval R i (singleV R (graphRaw R i) 2 (x 2)) u • Pi.single (M := fun _ ↦ R) u 1) r =
                oTgtEval R i (singleV R (graphRaw R i) 2 (x 2)) r := by
              rw [Finset.sum_apply, Finset.sum_eq_single r]
              · simp
              · intro u _ hu; rw [Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hu), smul_zero]
              · intro ha; exact absurd (Finset.mem_univ r) ha
            exact hs.symm.trans (by simp [oTgtEval, singleV])
        · funext r; simp only [Prod.snd_add, Pi.add_apply, Prod.snd_sum, Finset.sum_apply, Pi.smul_apply, Prod.smul_snd,
            ppTgtVec, oTgtVec, singleV, rightSumPair, smul_zero, Finset.sum_const_zero, add_zero]
          rcases i with _ | _ | _ | mi
          · exact r.elim0
          · exact r.elim0
          · exact r.elim0
          · rw [Finset.sum_eq_single r]
            · simp [ppTgtEval, kronPairEval, kronPairVec, KronKind.pPrimeKind, leftSumPair, singleV]
            · intro u _ hu; dsimp [leftSumPair, kronPairVec, KronKind.pPrimeKind]
              rw [Pi.single_eq_of_ne (fun hc ↦ hu (Fin.ext (congrArg Fin.val hc)).symm), mul_zero]
            · intro ha; exact absurd (Finset.mem_univ r) ha
      · rw [singleV_apply_ne R _ ht, Pi.add_apply, Finset.sum_apply, Finset.sum_apply,
          Finset.sum_eq_zero (fun u _ ↦ by rw [Pi.smul_apply, ppTgtVec, singleV_apply_ne R _ ht, smul_zero]),
          Finset.sum_eq_zero (fun u _ ↦ by rw [Pi.smul_apply, oTgtVec, singleV_apply_ne R _ ht, smul_zero]), add_zero]
    rw [hsum, map_add, map_sum, map_sum, Pi.add_apply, Finset.sum_apply, Finset.sum_apply,
      Finset.sum_eq_zero (fun u _ ↦ by rw [map_smul, Pi.smul_apply, hpp_z u, smul_zero]),
      Finset.sum_eq_zero (fun u _ ↦ by rw [map_smul, Pi.smul_apply, ho_z u, smul_zero]), add_zero]; rfl
  · exact p1AVal_gBlocksToP1Var_ne_src R b (.kron 1 isX) rfl rfl x hw

private lemma labelEnd_iotaR0_ge3 (mi : ℕ) (r : Fin (mi + 2)) :
    (graphRaw R (mi + 3)).labelEnd .iotaR0 (pSrcVec0 R (mi + 3) r) =
      if r.1 = 0 then oSrcVec R (mi + 3) 0 else 0 := by
  funext w; by_cases hw : w = 3
  · subst hw; rw [(graphRaw R (mi + 3)).labelEnd_apply_self]
    dsimp [pSrcVec0, oSrcVec, graphRaw, graphAct10, mkLM]; rw [singleV_apply_self]
    by_cases hr0 : r.1 = 0
    · rw [if_t hr0, singleV_apply_self]; have hr : r = 0 := Fin.ext hr0; subst hr
      refine Prod.ext (funext fun t ↦ ?_) (funext fun _ ↦ rfl)
      fin_cases t <;> simp [rightSumPair, finSplitEquiv, r1Dim0_3, Pi.single_apply]
    · rw [if_f hr0]; have hr : (0 : Fin (mi + 2)) ≠ r := fun h ↦ hr0 (congrArg Fin.val h).symm
      refine Prod.ext (funext fun _ ↦ by simp [Pi.single_apply, hr]) (funext fun _ ↦ rfl)
  · rw [(graphRaw R (mi + 3)).labelEnd_apply_ne hw]; dsimp only
    split_ifs <;> [exact (singleV_apply_ne R _ hw _).symm; rfl]

/-! ## Section 1: Universal Sparse `rPP` Cocycle Builder -/

/-- Whenever `Q = 0` and `u = 0`, the `(q01, 0)` block has zero differential into `aP, bP, rPP`. -/
private lemma gFinal_d_ab_of_q0 (i j : ℕ) (c0 : Fin (j + 1) → R) :
    let qB : GQBlockX R i j 1 := ((gQ01SDR R i j).i 1 (fun _ ↦ (c0, 0)), 0)
    ((gFinalComplex R i j).d 1 (0, (qB, 0))).1.2 = 0 := by
  intro qB
  let cp : GCorePX R i j 1 := (0, (0, (qB, 0)))
  let f : P1Var0 R i j 1 := gBlocksToP1Var R i j 1 ((0, 0), (0, cp))
  have hV : p1VVal f = 0 := p1VVal_gCoreP_zero R cp rfl rfl rfl rfl
  have hA' : ∀ (l : P1Label) (hl0 : l.isPin = false),
      (l = .kron 1 true ∨ l = .kron 1 false ∨
       (∃ k, l = .abv 0 k) ∨ (∃ k, l = .abv 1 k)) →
      ∀ x, p1AVal f (pA R (withPin := false) l hl0) x = 0 := fun l hl0 hl x ↦
    p1AVal_gCoreP_zero_of_label R cp l hl0
      ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl,
       (fun _ h ↦ by rcases hl with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases h),
       fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
       (fun _ h ↦ by rcases hl with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases h),
       (fun _ h ↦ by rcases hl with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases h),
       (fun _ h ↦ by rcases hl with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases h),
       (fun _ h ↦ by rcases hl with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases h),
       fun _ ↦ rfl⟩ x
  have hxR := hA' (.kron 1 true) rfl (Or.inl rfl)
  have hyR := hA' (.kron 1 false) rfl (Or.inr (Or.inl rfl))
  have ha0 : ∀ k, ∀ x, p1AVal f (pA R (.abv 0 k) rfl) x = 0 := fun k ↦ hA' _ rfl (Or.inr (Or.inr (Or.inl ⟨k, rfl⟩)))
  have hb0 : ∀ k, ∀ x, p1AVal f (pA R (.abv 1 k) rfl) x = 0 := fun k ↦ hA' _ rfl (Or.inr (Or.inr (Or.inr ⟨k, rfl⟩)))
  have hdv : ∀ (w : Fin 2) (k : Fin 3) (u : Fin (KronKind.pPrimeKind i).dimSrc),
      p1AVal (p1VarD f) (pA R (.abv ⟨w.1, by omega⟩ k) rfl) (ppSrcVec R i u) = 0 := fun w k u ↦ by
    rw [p1AVal_d_pA R f _ rfl (ppSrcVec_mem R i u), hV]
    simp only [LinearMap.zero_apply, map_zero, sub_self, zero_add, p1LabelBoundary, p1AVal_zero_path, smul_zero]
  have hdR : ∀ (w : Fin 2) (k : Fin 4) (u : Fin (KronKind.pPrimeKind i).dimTgt),
      p1AVal (p1VarD f) (pA R (.abvR ⟨w.1, by omega⟩ k) rfl) (ppTgtVec R i u) = 0 := fun w k u ↦ by
    rw [p1AVal_d_pA R f _ rfl (ppTgtVec_mem R i u), hV]
    simp only [LinearMap.zero_apply, map_zero, sub_self, zero_add]
    have hbd : p1AVal f (p1LabelBoundary (withPin := false) R (.abvR ⟨w.1, by omega⟩ k)) (ppTgtVec R i u) = 0 := by
      rcases w with ⟨_ | _ | _, hw⟩
      · fin_cases k <;>
          (dsimp only [p1LabelBoundary, xR, yR, aa, ab];
           simp only [show (⟨0, by omega⟩ : Fin 3) = 0 from rfl, Fin.zero_eta,
             p1AVal_sub_path, p1AVal_add_path, p1AVal_neg_path, p1AVal_mul_path,
             hxR, hyR, ha0, map_zero, add_zero, sub_self, neg_zero])
      · fin_cases k <;>
          (dsimp only [p1LabelBoundary, xR, yR, aa, ab];
           simp only [show (⟨1, by omega⟩ : Fin 3) = 1 from rfl, Fin.mk_one,
             p1AVal_sub_path, p1AVal_add_path, p1AVal_neg_path, p1AVal_mul_path,
             hxR, hyR, hb0, map_zero, add_zero, sub_self, neg_zero])
      · omega
    rw [hbd, smul_zero, smul_zero]
  refine Prod.ext (Prod.ext
    (Prod.ext (funext fun h ↦ funext fun k ↦ funext fun u ↦ by
      change ((gCorePComplex R i j).d 1 cp).2.1.2.1.1.1 h k u = 0
      rw [gCorePComplex_d_eq, (gBlocks_d_aP R _ h k u).1]; exact (congrArg (eEval R j) (hdv 0 k u)).trans (eEval_zero R j))
    (funext fun h ↦ funext fun k ↦ funext fun u ↦ by
      change ((gCorePComplex R i j).d 1 cp).2.1.2.1.1.2 h k u = 0
      rw [gCorePComplex_d_eq, (gBlocks_d_aRP R _ h k u).1]; exact (congrArg (eEval R j) (hdR 0 k u)).trans (eEval_zero R j)))
    (Prod.ext (funext fun h ↦ funext fun k ↦ funext fun u ↦ by
      change ((gCorePComplex R i j).d 1 cp).2.1.2.1.2.1 h k u = 0
      rw [gCorePComplex_d_eq, (gBlocks_d_aP R _ h k u).2]; exact (congrArg (eEval R j) (hdv 1 k u)).trans (eEval_zero R j))
    (funext fun h ↦ funext fun k ↦ funext fun u ↦ by
      change ((gCorePComplex R i j).d 1 cp).2.1.2.1.2.2 h k u = 0
      rw [gCorePComplex_d_eq, (gBlocks_d_aRP R _ h k u).2]; exact (congrArg (eEval R j) (hdR 1 k u)).trans (eEval_zero R j)))) ?_
  change ((gCorePComplex R i j).d 1 cp).2.1.2.2 = 0
  rw [gCoreP_d_rPP_eq]
  exact (congrArg _ (map_zero ((kronRHomComplex R (.pPrimeKind i) (.pPrimeKind j)).d 1))).trans (smul_zero _)

/-- Any `GCorePX` with `hP = 0, pB = 0, rPP = 0, Q = 0, u = 0` has zero differential into `hP`. -/
private lemma gCoreP_d_hP_of_rest_only (i j : ℕ)
    (rel2P : (gRel2PSubComplex R i j).X 1) (ab0 : GAPBPX R i 1)
    (c0 : Fin (j + 1) → R) :
    let qB : GQBlockX R i j 1 := ((gQ01SDR R i j).i 1 (fun _ ↦ (c0, 0)), 0)
    ((gCorePComplex R i j).d 1 (0, ((rel2P, (ab0, 0)), (qB, 0)))).1.1 = 0 := by
  intro qB
  let cp : GCorePX R i j 1 := (0, ((rel2P, (ab0, 0)), (qB, 0)))
  let f : P1Var0 R i j 1 := gBlocksToP1Var R i j 1 ((0, 0), (0, cp))
  have hV : p1VVal f = 0 := p1VVal_gCoreP_zero R cp rfl rfl rfl rfl
  have hA : ∀ (l : P1Label) (hl0 : l.isPin = false),
      (l = .h1 ∨ l = .kron 0 true ∨ l = .kron 0 false ∨ l = .kron 1 true ∨ l = .kron 1 false) →
      ∀ x, p1AVal f (pA R (withPin := false) l hl0) x = 0 := fun l hl0 hl x ↦
    p1AVal_gCoreP_zero_of_label R cp l hl0
      ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl,
       (fun _ h ↦ by rcases hl with rfl | rfl | rfl | rfl | rfl <;> cases h),
       fun _ ↦ rfl,
       (fun _ h ↦ by rcases hl with rfl | rfl | rfl | rfl | rfl <;> cases h),
       (fun _ h ↦ by rcases hl with rfl | rfl | rfl | rfl | rfl <;> cases h),
       (fun _ h ↦ by rcases hl with rfl | rfl | rfl | rfl | rfl <;> cases h),
       (fun _ h ↦ by rcases hl with rfl | rfl | rfl | rfl | rfl <;> cases h),
       (fun _ h ↦ by rcases hl with rfl | rfl | rfl | rfl | rfl <;> cases h),
       (fun _ h ↦ by rcases hl with rfl | rfl | rfl | rfl | rfl <;> cases h),
       (fun _ h ↦ by rcases hl with rfl | rfl | rfl | rfl | rfl <;> cases h),
       (fun _ h ↦ by rcases hl with rfl | rfl | rfl | rfl | rfl <;> cases h),
       (fun h ↦ by rcases hl with rfl | rfl | rfl | rfl | rfl <;> rcases h with h | h <;> cases h)⟩ x
  refine Prod.ext (funext fun h ↦ funext fun u ↦ funext fun v ↦ ?_)
    (funext fun h ↦ funext fun u ↦ funext fun v ↦ ?_)
  · rw [gCorePComplex_d_eq, gBlocks_d_hP1 R _ h u v, p1AVal_d_pA R f .h1 rfl (pSrcVec_mem R i u), hV]
    simp only [LinearMap.zero_apply, map_zero, sub_self, zero_add, p1LabelBoundary, p1AVal_zero_path, smul_zero, ppTgtEval_zero]; rfl
  · rw [gCorePComplex_d_eq, gBlocks_d_hP0 R _ h u v, p1AVal_d_pA R f .h0 rfl (pTgtVec_mem R i u), hV]
    simp only [LinearMap.zero_apply, map_zero, sub_self, zero_add]
    have hbd : p1AVal f (p1LabelBoundary (withPin := false) R .h0) (pTgtVec R i u) = 0 := by
      dsimp only [p1LabelBoundary, xP, yP, xR, yR, ah1]
      rw [p1AVal_sub_path,
        p1AVal_mul_zb R f _ _ (fun z ↦ p1AVal_mul_zb R f _ _ (hA (.kron 0 false) rfl (by simp)) (hA .h1 rfl (by simp)) z) (hA (.kron 1 true) rfl (by simp)),
        p1AVal_mul_zb R f _ _ (fun z ↦ p1AVal_mul_zb R f _ _ (hA (.kron 0 true) rfl (by simp)) (hA .h1 rfl (by simp)) z) (hA (.kron 1 false) rfl (by simp)),
        sub_self]
    rw [hbd, smul_zero, smul_zero, ppSrcEval_zero]; rfl

/-- Fast `SplitTwist` fst-component helper. -/
private lemma splitTwist_d_fst_eq {C : GradedComplex R} {AX BX : ℤ → Type}
    [∀ s, AddCommGroup (AX s)] [∀ s, Module R (AX s)]
    [∀ s, AddCommGroup (BX s)] [∀ s, Module R (BX s)]
    (sp : SDR.SplitTwist C AX BX) (s : ℤ) (a : AX s) (b : BX s) (x : C.X s)
    (hx : sp.iso.e s x = (a, b)) :
    (sp.iso.e (s + 1) (C.d s x)).1 = sp.dA s a + sp.δ s b := by
  have h := (congrArg Prod.fst (sp.iso.comm s x)).symm; rw [hx] at h; exact h

/-- Fast `SplitTwist` snd-component helper. -/
private lemma splitTwist_d_snd_eq {C : GradedComplex R} {AX BX : ℤ → Type}
    [∀ s, AddCommGroup (AX s)] [∀ s, Module R (AX s)]
    [∀ s, AddCommGroup (BX s)] [∀ s, Module R (BX s)]
    (sp : SDR.SplitTwist C AX BX) (s : ℤ) (a : AX s) (b : BX s) (x : C.X s)
    (hx : sp.iso.e s x = (a, b)) :
    (sp.iso.e (s + 1) (C.d s x)).2 = sp.dB s b := by
  have h := (congrArg Prod.snd (sp.iso.comm s x)).symm; rw [hx] at h; exact h

private lemma splitTwist_d_fst_z {C : GradedComplex R} {AX BX : ℤ → Type}
    [∀ s, AddCommGroup (AX s)] [∀ s, Module R (AX s)]
    [∀ s, AddCommGroup (BX s)] [∀ s, Module R (BX s)]
    (sp : SDR.SplitTwist C AX BX) (s : ℤ) (a : AX s) (x : C.X s)
    (hx : sp.iso.e s x = (a, 0)) :
    (sp.iso.e (s + 1) (C.d s x)).1 = sp.dA s a := by
  rw [splitTwist_d_fst_eq R sp s a 0 x hx, map_zero, add_zero]

private lemma splitTwist_d_fst_l {C : GradedComplex R} {AX BX : ℤ → Type}
    [∀ s, AddCommGroup (AX s)] [∀ s, Module R (AX s)]
    [∀ s, AddCommGroup (BX s)] [∀ s, Module R (BX s)]
    (sp : SDR.SplitTwist C AX BX) (s : ℤ) (b : BX s) (x : C.X s)
    (hx : sp.iso.e s x = (0, b)) :
    (sp.iso.e (s + 1) (C.d s x)).1 = sp.δ s b := by
  rw [splitTwist_d_fst_eq R sp s 0 b x hx, map_zero, zero_add]

set_option maxHeartbeats 800000 in
/-- **Universal Sparse `rPP` Cocycle Builder** (for Regime 4 with `hP = 0`, `Q = 0`):
given explicit `c0`, `ab0`, `rB`, `pB` satisfying the 4 linear equations + `rel2P` projection,
eliminates `rel2P` opaquely via `gRel2PSDR` and computes the Layer-F twist additively! -/
lemma twist_F_C_of_sparse_rPP (i j : ℕ) (k : Fin (i + j + 1)) (hkj : k.1 ≤ j)
    (ab0 : GAPBPX R i 1)
    (rB : (kronRHomComplex R (.pPrimeKind i) (.pPrimeKind j)).X 1)
    (pB : (kronRHomComplex R (.pKind i) (.pKind j)).X 1)
    (hd_pB : (kronRHomComplex R (.pKind i) (.pKind j)).d 1 pB = 0)
    (hd_rB : (kronRHomComplex R (.pPrimeKind i) (.pPrimeKind j)).d 1 rB = 0)
    (hd_ab : (gAPBPSubComplex R i j).d 1 ab0 + (splitGABlock R i j).δ 1 rB = 0)
    (hd_hP : ((gCorePComplex R i j).d 1 ((0, pB), ((0, (0, rB)), 0))).1.1 = 0)
    (hrel2_p : (gRel2PSDR R i j).p (1 + 1) ((splitGRel2A R i j).δ 1 (ab0, rB)) ⟨rfl⟩ = Pi.single k 1)
    (htw_sum : ∀ d : Fin (2 * (i + j) + 1),
      gCorePTwist R i j ((0, pB), ((0, (0, rB)), 0)) d +
      gCorePTwist R i j (0, ((0, (ab0, 0)), 0)) d =
        (if d.1 = 2 * k.1 then 1 else 0) - (if d.1 = j + k.1 then 1 else 0)) :
    (fSDR R i j).p 2 ((splitRest R i j).δ 1 ((restSDR R i j).i 1 (0, fun _ ↦ (Pi.single k 1, 0, 0)))) ⟨rfl⟩ =
      smallD1 R i j (Pi.single k 1, 0, 0) := by
  let c0 : Fin (j + 1) → R := Pi.single ⟨k.1, by omega⟩ 1
  let qB : GQBlockX R i j 1 := ((gQ01SDR R i j).i 1 (fun _ ↦ (c0, 0)), 0)
  have hq01_poly : q01ToPolyMap R i j (c0, 0) = Pi.single k 1 := by
    funext d; dsimp only [q01ToPolyMap, LinearMap.coe_mk, AddHom.coe_mk, c0]
    simp only [Pi.zero_apply, dite_eq_ite, ite_self, add_zero, Pi.single_apply]
    by_cases hd : d = k
    · subst hd; rw [dif_t (by omega : d.1 < j + 1), if_t rfl, if_t rfl]
    · by_cases hlt : d.1 < j + 1
      · rw [dif_t hlt]
        have hne : (⟨d.1, hlt⟩ : Fin (j + 1)) ≠ ⟨k.1, by omega⟩ := fun hc ↦ hd (Fin.ext (by have := congrArg Fin.val hc; exact this))
        rw [if_f hne, if_f hd]
      · rw [dif_f hlt, if_f hd]
  have hqB_d : (gQBlockComplex R i j).d 1 qB = 0 :=
    splitTwist_d_zero_right R (splitGQBlock R i j) 1 _ qB rfl
      (((gQ01SDR R i j).d_i 1 _).trans (map_zero _))
  let fin0 : GFinalX R i j 1 := ((0, (ab0, rB)), (qB, 0))
  have hfin0_qu : ((gFinalComplex R i j).d 1 fin0).2 = 0 := by
    have h1 : ((gFinalComplex R i j).d 1 fin0).2 = (gQUComplex R i j).d 1 (qB, 0) :=
      (congrArg Prod.snd ((splitGFinal R i j).iso.comm 1 fin0)).symm
    rw [h1]
    exact splitTwist_d_zero_right R (splitGQU R i j) 1 qB (qB, 0) rfl hqB_d
  have hfin0_ab : ((gFinalComplex R i j).d 1 fin0).1.2 = 0 := by
    have hadd : fin0 = ((0, (ab0, rB)), (0 : GQUX R i j 1)) + ((0 : GRel2AX R i j 1), (qB, 0)) :=
      Prod.ext (Prod.ext (add_zero 0).symm (add_zero _).symm) (zero_add _).symm
    rw [hadd, map_add]
    have h1 : ((gFinalComplex R i j).d 1 ((0, (ab0, rB)), 0)).1.2 = 0 := by
      have hrel : ((gFinalComplex R i j).d 1 ((0, (ab0, rB)), 0)).1 = (gRel2AComplex R i j).d 1 (0, (ab0, rB)) :=
        splitTwist_d_fst_z R (splitGFinal R i j) 1 (0, (ab0, rB)) ((0, (ab0, rB)), 0) rfl
      have hgab : ((gRel2AComplex R i j).d 1 (0, (ab0, rB))).2 = (gABlockComplex R i j).d 1 (ab0, rB) :=
        splitTwist_d_snd_eq R (splitGRel2A R i j) 1 0 (ab0, rB) (0, (ab0, rB)) rfl
      rw [hrel, hgab]
      refine Prod.ext ((splitTwist_d_fst_eq R (splitGABlock R i j) 1 ab0 rB (ab0, rB) rfl).trans hd_ab)
        ((splitTwist_d_snd_eq R (splitGABlock R i j) 1 ab0 rB (ab0, rB) rfl).trans ?_)
      change ((gCorePComplex R i j).d 1 (0, ((0, (0, rB)), 0))).2.1.2.2 = 0
      rw [gCoreP_d_rPP_eq]; exact (congrArg _ hd_rB).trans (smul_zero _)
    have h2 : ((gFinalComplex R i j).d 1 (0, (qB, 0))).1.2 = 0 := gFinal_d_ab_of_q0 R i j c0
    change ((gFinalComplex R i j).d 1 _).1.2 + ((gFinalComplex R i j).d 1 _).1.2 = 0
    rw [h1, h2, add_zero]
  let rhs : (gRel2PSubComplex R i j).X (1 + 1) := ((gFinalComplex R i j).d 1 fin0).1.1
  have hrhs_cocycle : (gRel2PSubComplex R i j).d (1 + 1) rhs = 0 := by
    have hd2 := (gFinalComplex R i j).d_comp 1 fin0
    have heq : (gFinalComplex R i j).d 1 fin0 = ((rhs, 0), 0) :=
      Prod.ext (Prod.ext rfl hfin0_ab) hfin0_qu
    rw [heq] at hd2
    have h1 := splitTwist_d_fst_z R (splitGFinal R i j) (1 + 1) (rhs, 0) ((rhs, 0), 0) rfl
    have h2 := splitTwist_d_fst_z R (splitGRel2A R i j) (1 + 1) rhs (rhs, 0) rfl
    exact h2.symm.trans ((congrArg Prod.fst h1.symm).trans (by rw [hd2]; rfl))
  have hrhs_eq : rhs = (splitGRel2A R i j).δ 1 (ab0, rB) + ((splitGFinal R i j).δ 1 (qB, 0)).1 := by
    have h1 := splitTwist_d_fst_eq R (splitGFinal R i j) 1 (0, (ab0, rB)) (qB, 0) fin0 rfl
    have h2 := splitTwist_d_fst_l R (splitGRel2A R i j) 1 (ab0, rB) (0, (ab0, rB)) rfl
    exact (congrArg Prod.fst h1).trans (congrArg (· + _) h2)
  have hrhs_p0 : (gRel2PSDR R i j).p (1 + 1) rhs = 0 := by
    funext h
    have h1 := congrFun ((congrArg ((gRel2PSDR R i j).p (1 + 1)) hrhs_eq).trans
      (map_add ((gRel2PSDR R i j).p (1 + 1)) _ _)) h
    exact h1.trans (by
      change (gRel2PSDR R i j).p (1 + 1) _ ⟨rfl⟩ + (gRel2PSDR R i j).p (1 + 1) _ ⟨rfl⟩ = 0
      rw [hrel2_p, gRel2PSDR_p_δ_q01, hq01_poly, add_neg_cancel])
  obtain ⟨rel2P, hrel2_d⟩ := exists_d_eq_neg R
    (SDR.isCoboundary_of_sdr (gRel2PSDR R i j) hrhs_cocycle ⟨0, by rw [hrhs_p0]; exact map_zero _⟩)
  let cp : GCorePX R i j 1 := ((0, pB), ((rel2P, (ab0, rB)), (qB, 0)))
  have hd_ph : ((gCorePComplex R i j).d 1 cp).1 = 0 := by
    refine Prod.ext ?_ ?_
    · have hsp : cp = ((0, pB), ((0, (0, rB)), 0)) + (0, ((rel2P, (ab0, 0)), (qB, 0))) :=
        Prod.ext (Prod.ext (add_zero 0).symm (add_zero pB).symm)
          (Prod.ext (Prod.ext (zero_add rel2P).symm
            (Prod.ext (zero_add ab0).symm (add_zero rB).symm)) (zero_add _).symm)
      rw [hsp, map_add]
      change ((gCorePComplex R i j).d 1 _).1.1 + ((gCorePComplex R i j).d 1 _).1.1 = 0
      rw [hd_hP, gCoreP_d_hP_of_rest_only, add_zero]
    · rw [gCoreP_d_pBlock_eq]
      exact (congrArg _ hd_pB).trans (smul_zero _)
  have hd_fin : ((gCorePComplex R i j).d 1 cp).2 = 0 := by
    rw [gCoreP_d_snd_eq R i j cp]
    have hsp : cp.2 = ((rel2P, 0), 0) + fin0 :=
      Prod.ext (Prod.ext (add_zero _).symm (zero_add _).symm) (zero_add _).symm
    rw [hsp, map_add]
    have h1 : (gFinalComplex R i j).d 1 ((rel2P, 0), 0) = (((gRel2PSubComplex R i j).d 1 rel2P, 0), 0) := by
      have hsub1 := splitTwist_sub_zero R (splitGFinal R i j) 1 (rel2P, 0)
      have hsub2 := splitTwist_sub_zero R (splitGRel2A R i j) 1 rel2P
      exact Prod.ext (Prod.ext rfl hsub2) hsub1
    have h2 : (gFinalComplex R i j).d 1 fin0 = ((rhs, 0), 0) :=
      Prod.ext (Prod.ext rfl hfin0_ab) hfin0_qu
    rw [h1, h2, hrel2_d]
    exact Prod.ext (Prod.ext (neg_add_cancel rhs) (add_zero 0)) (add_zero 0)
  have hp : (gQBlockSDR R i j).p 1 qB ⟨rfl⟩ = Pi.single k 1 := by
    rw [gQBlockSDR_p_of_zero]
    exact (congrArg (fun f ↦ q01ToPolyMap R i j (f ⟨rfl⟩)) ((gQ01SDR R i j).p_i 1 (fun _ ↦ (c0, 0)))).trans hq01_poly
  rw [twist_F_C_of_gCoreP_cocycle R i j (Pi.single k 1) cp (Prod.ext hd_ph hd_fin) hp]
  have hdec : cp = ((0, pB), ((0, (0, rB)), 0)) + ((0, ((0, (ab0, 0)), 0)) +
      ((0, ((rel2P, 0), 0)) + gCoreP_q0 R i j c0)) :=
    Prod.ext (Prod.ext (by dsimp [cp, gCoreP_q0]; simp) (by dsimp [cp, gCoreP_q0]; simp))
      (Prod.ext (Prod.ext (by dsimp [cp, gCoreP_q0]; simp)
        (Prod.ext (by dsimp [cp, gCoreP_q0]; simp) (by dsimp [cp, gCoreP_q0]; simp)))
        (by dsimp [cp, gCoreP_q0, qB]; simp))
  rw [hdec, gCorePTwist_add, gCorePTwist_add, gCorePTwist_add, gCorePTwist_rel2P_zero, zero_add]
  funext d
  simp only [Pi.add_apply]
  rw [← add_assoc, htw_sum d, twist_F_q0, smallD1_single_C]
  have hq : (if h : i ≤ d.1 ∧ d.1 - i < j + 1 then -(c0 ⟨d.1 - i, h.2⟩) else 0) =
      -(if d.1 = i + k.1 then 1 else 0) := by
    dsimp only [c0]; simp only [Pi.single_apply]
    by_cases hdk : d.1 = i + k.1
    · rw [dif_t (by omega), if_t (Fin.ext (by dsimp only; omega)), if_t hdk]
    · rw [if_f hdk, neg_zero]; split_ifs with hA hB
      · exact absurd (by have := congrArg Fin.val hB; dsimp only at this; omega) hdk
      · exact neg_zero
      · rfl
  rw [hq]; ring

/-! ## Section 2: General `a0`/`b0` (`i = 0, 1`) and `graphRaw` Action Lemmas -/

private lemma graphRaw_iota1_pa_le1 (i : ℕ) (hi : i = 0 ∨ i = 1) :
    ((graphRaw R i).labelEnd .iota1 (pSrcVec1 R i ⟨0, by rcases hi with rfl | rfl <;> decide⟩) =
      ppSrcVec R i ⟨0, by rcases hi with rfl | rfl <;> decide⟩ + oSrcVec R i ⟨1, by decide⟩) ∧
    (((graphRaw R i).action false (ah1 R * xR R)).unop
      (pSrcVec1 R i ⟨0, by rcases hi with rfl | rfl <;> decide⟩) =
      ppSrcVec R i ⟨0, by rcases hi with rfl | rfl <;> decide⟩) := by
  rcases hi with rfl | rfl
  · constructor
    · funext w; by_cases hw : w = 3
      · subst hw; rw [(graphRaw R 0).labelEnd_apply_self, Pi.add_apply]
        dsimp only [pSrcVec1, ppSrcVec, oSrcVec, P1Label.deg, P1Label.tgt, ↓reduceDIte,
          graphRaw, graphAct00, mkLM, LinearMap.coe_mk, AddHom.coe_mk]
        rw [singleV_apply_self, singleV_apply_self, singleV_apply_self]
        refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0)
        fin_cases r <;> simp [leftSumPair, rightSumPair, finSplitEquiv, kronPairVec, r1Dim0_3, Pi.single_apply]
      · rw [(graphRaw R 0).labelEnd_apply_ne hw, Pi.add_apply, ppSrcVec, oSrcVec,
          singleV_apply_ne R _ hw, singleV_apply_ne R _ hw, add_zero]
    · rw [act_mul, act_pA, act_pA]; funext w; by_cases hw : w = 3
      · subst hw; rw [(graphRaw R 0).labelEnd_apply_self]
        dsimp only [ppSrcVec, P1Label.deg, P1Label.tgt, ↓reduceDIte, graphRaw, graphAct00, mkLM, LinearMap.coe_mk, AddHom.coe_mk]
        rw [singleV_apply_self, (graphRaw R 0).labelEnd_apply_self]
        dsimp only [pSrcVec1, P1Label.deg, P1Label.tgt, ↓reduceDIte, graphRaw, graphAct00, mkLM, LinearMap.coe_mk, AddHom.coe_mk]
        rw [singleV_apply_self]; refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0)
        fin_cases r <;> simp [leftSumPair, finSplitEquiv, kronPairVec, r1Dim0_3, Pi.single_apply]
      · rw [(graphRaw R 0).labelEnd_apply_ne hw, ppSrcVec, singleV_apply_ne R _ hw]
  · constructor
    · funext w; by_cases hw : w = 3
      · subst hw; rw [(graphRaw R 1).labelEnd_apply_self, Pi.add_apply]
        dsimp only [pSrcVec1, ppSrcVec, oSrcVec, P1Label.deg, P1Label.tgt, ↓reduceDIte,
          graphRaw, graphAct00, mkLM, LinearMap.coe_mk, AddHom.coe_mk]
        rw [singleV_apply_self, singleV_apply_self, singleV_apply_self]
        refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0)
        fin_cases r <;> simp [leftSumPair, rightSumPair, finSplitEquiv, kronPairVec, r1Dim0_3, Pi.single_apply]
      · rw [(graphRaw R 1).labelEnd_apply_ne hw, Pi.add_apply, ppSrcVec, oSrcVec,
          singleV_apply_ne R _ hw, singleV_apply_ne R _ hw, add_zero]
    · rw [act_mul, act_pA, act_pA]; funext w; by_cases hw : w = 3
      · subst hw; rw [(graphRaw R 1).labelEnd_apply_self]
        dsimp only [ppSrcVec, P1Label.deg, P1Label.tgt, ↓reduceDIte, graphRaw, graphAct00, mkLM, LinearMap.coe_mk, AddHom.coe_mk]
        rw [singleV_apply_self, (graphRaw R 1).labelEnd_apply_self]
        dsimp only [pSrcVec1, P1Label.deg, P1Label.tgt, ↓reduceDIte, graphRaw, graphAct00, mkLM, LinearMap.coe_mk, AddHom.coe_mk]
        rw [singleV_apply_self]; refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0)
        fin_cases r <;> simp [leftSumPair, finSplitEquiv, kronPairVec, r1Dim0_3, Pi.single_apply]
      · rw [(graphRaw R 1).labelEnd_apply_ne hw, ppSrcVec, singleV_apply_ne R _ hw]

private lemma p1AVal_gCoreP_ab0_vecs {i j : ℕ} (hi : i = 0 ∨ i = 1) (ab0 : GAPBPX R i 1) :
    let f := gBlocksToP1Var R i j 1 ((0, 0), (0, (0, ((0, (ab0, 0)), 0))))
    (∀ k u, p1AVal f (pA R (.abv 0 k) rfl) (ppSrcVec R i u) =
      (ab0.1.1 ⟨by rcases hi with rfl | rfl <;> rfl⟩ k u) • eVec R j) ∧
    (∀ k u, p1AVal f (pA R (.abv 1 k) rfl) (ppSrcVec R i u) =
      (ab0.2.1 ⟨by rcases hi with rfl | rfl <;> rfl⟩ k u) • eVec R j) ∧
    (∀ k u, p1AVal f (pA R (.abv 0 k) rfl) (oSrcVec R i u) = 0) ∧
    (∀ k u, p1AVal f (pA R (.abv 1 k) rfl) (oSrcVec R i u) = 0) := by
  let b : GBlocksX R i j 1 := ((0, 0), (0, (0, ((0, (ab0, 0)), 0))))
  have heVec : ∀ (x : (graphRaw R j).Carrier) (c : R),
      (∀ w ≠ 4, x w = 0) → eEval R j x = c → x = c • eVec R j := fun x c hne hc ↦ by
    funext w; by_cases hw : w = 4
    · subst hw; rw [Pi.smul_apply, eVec, singleV_apply_self]
      refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0)
      fin_cases r; change eEval R j x = c * 1; rw [hc, mul_one]
    · rw [hne w hw, Pi.smul_apply, eVec, singleV_apply_ne R _ hw, smul_zero]
  have hd0 : (1 : ℤ) = 1 - (KronKind.pPrimeKind i).deg := by rcases hi with rfl | rfl <;> rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k u; exact heVec _ _ (fun w hw ↦ p1AVal_gBlocksToP1Var_ne_src R b (.abv 0 k) rfl rfl _ hw)
      (by rw [eEval_aVal_abv0_pp, dif_t hd0])
  · intro k u; exact heVec _ _ (fun w hw ↦ p1AVal_gBlocksToP1Var_ne_src R b (.abv 1 k) rfl rfl _ hw)
      (by rw [eEval_aVal_abv1_pp, dif_t hd0])
  · intro k u; rw [← zero_smul R (eVec R j)]
    exact heVec _ _ (fun w hw ↦ p1AVal_gBlocksToP1Var_ne_src R b (.abv 0 k) rfl rfl _ hw)
      (by rw [eEval_aVal_abv0_o]; split_ifs <;> rfl)
  · intro k u; rw [← zero_smul R (eVec R j)]
    exact heVec _ _ (fun w hw ↦ p1AVal_gBlocksToP1Var_ne_src R b (.abv 1 k) rfl rfl _ hw)
      (by rw [eEval_aVal_abv1_o]; split_ifs <;> rfl)

/-- At `i = 0, 1`, any `ab0 = ((a0, 0), (b0, 0))` with `a0 k 0 = 0` for all `k` has Layer-F twist
`-(b0 0 0) - (b0 1 0) z^2 + ∑_{m < 3} (b0 m 0) z^{j + m}`! -/
private lemma twist_F_ab0_le1 {i j : ℕ} (hi : i = 0 ∨ i = 1) (ab0 : GAPBPX R i 1)
    (ha0 : ∀ k : Fin 3, ab0.1.1 ⟨by rcases hi with rfl | rfl <;> rfl⟩ k
      ⟨0, by rcases hi with rfl | rfl <;> decide⟩ = 0)
    (d : Fin (2 * (i + j) + 1)) :
    gCorePTwist R i j (0, ((0, (ab0, 0)), 0)) d =
      let b0 (m : Fin 3) := ab0.2.1 ⟨by rcases hi with rfl | rfl <;> rfl⟩ m
        ⟨0, by rcases hi with rfl | rfl <;> decide⟩
      (if d.1 = 0 then -(b0 0) else 0) +
      (if d.1 = 2 then -(b0 1) else 0) +
      (if h : j ≤ d.1 ∧ d.1 - j < 3 then b0 ⟨d.1 - j, h.2⟩ else 0) := by
  let cp : GCorePX R i j 1 := (0, ((0, (ab0, 0)), 0))
  let f : P1Var0 R i j 1 := gBlocksToP1Var R i j 1 ((0, 0), (0, cp))
  have hV : p1VVal f = 0 := p1VVal_gCoreP_zero R cp rfl rfl rfl rfl
  have haR0 : ab0.1.2 = 0 := funext fun h ↦ by rcases hi with rfl | rfl <;> (have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega)
  have hbR0 : ab0.2.2 = 0 := funext fun h ↦ by rcases hi with rfl | rfl <;> (have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega)
  have hAne : ∀ (l : P1Label) (hl0 : l.isPin = false), (∀ k, l ≠ .abv 0 k) → (∀ k, l ≠ .abv 1 k) →
      ∀ x, p1AVal f (pA R (withPin := false) l hl0) x = 0 := fun l hl0 ha hb x ↦
    p1AVal_gCoreP_zero_of_label R cp l hl0
      ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl,
       fun k h ↦ absurd h (ha k), fun _ _ ↦ haR0,
       fun k h ↦ absurd h (hb k), fun _ _ ↦ hbR0,
       fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl⟩ x
  have hab := p1AVal_gCoreP_ab0_vecs R (j := j) hi ab0
  have hip := graphRaw_iota1_pa_le1 R i hi
  let p0 : (graphRaw R i).Carrier := pSrcVec1 R i ⟨0, by rcases hi with rfl | rfl <;> decide⟩
  let u0 : Fin (KronKind.pPrimeKind i).dimSrc := ⟨0, by rcases hi with rfl | rfl <;> decide⟩
  have hia0 : ∀ m : Fin 3, p1AVal f (aa R m) (ppSrcVec R i u0) = 0 := fun m ↦ by
    rw [hab.1 m u0, ha0 m, zero_smul]
  have hiota_a0 : ∀ m : Fin 3, p1AVal f (aiota1 R * (aa R m - av R m) * at_ R) p0 = 0 := fun m ↦ by
    dsimp only [p0]
    rw [p1AVal_mul_rz R f _ _ (hAne .t rfl (by intro _ h; cases h) (by intro _ h; cases h)),
      p1AVal_mul_lz R f _ _ (hAne .iota1 rfl (by intro _ h; cases h) (by intro _ h; cases h)),
      act_pA, act_pA, hip.1, p1AVal_sub_path, hAne (.abv 2 m) rfl (by intro _ h; cases h) (by intro _ h; cases h),
      sub_zero, map_add, hia0 m, hab.2.2.1, add_zero, map_zero]
  have hpa_a0 : ∀ m : Fin 3, p1AVal f (ah1 R * xR R * aa R m * ag R) p0 = 0 := fun m ↦ by
    dsimp only [p0]
    rw [p1AVal_mul_rz R f _ _ (hAne .g rfl (by intro _ h; cases h) (by intro _ h; cases h)),
      p1AVal_mul_lz R f _ _ (fun y ↦ p1AVal_mul_zb R f _ _ (hAne .h1 rfl (by intro _ h; cases h) (by intro _ h; cases h))
        (hAne (.kron 1 true) rfl (by intro _ h; cases h) (by intro _ h; cases h)) y),
      hip.2, hia0 m, map_zero]
  have hr6_0 : ∀ k : Fin 3, p1AVal (p1VarD f) (ar6 R k) p0 = 0 := fun k ↦ by
    rw [p1AVal_d_pA R f (.rel6 k) rfl (pSrcVec1_mem_deg0 R i hi _), hV]
    simp only [LinearMap.zero_apply, map_zero, sub_self, zero_add]
    have hbd : p1AVal f (p1LabelBoundary (withPin := false) R (.rel6 k)) p0 = 0 := by
      fin_cases k
      · dsimp only [p1LabelBoundary, pa0]; rw [p1AVal_sub_path, hiota_a0 0, hpa_a0 0, sub_self]
      · dsimp only [p1LabelBoundary]; rw [p1AVal_add_path, hiota_a0 1,
          p1AVal_mul_zb R f _ _ (hAne (.mn 0) rfl (by intro _ h; cases h) (by intro _ h; cases h))
            (hAne .g rfl (by intro _ h; cases h) (by intro _ h; cases h)), add_zero]
      · dsimp only [p1LabelBoundary, pa1]; rw [p1AVal_sub_path, hiota_a0 2, hpa_a0 1, sub_self]
    rw [hbd, smul_zero, smul_zero]
  have hi1_0 : ∀ x, p1AVal (p1VarD f) (aiota1 R) x = 0 := fun x ↦
    p1AVal_d_eq_zero_of_all_zero R f .iota1 rfl (fun y ↦ by rw [hV]; simp) (fun y ↦ p1AVal_zero_path R f y) x
  have h71 : ∀ u : Fin (j + 3), (p1AVal (p1VarD f) (ar7_1 R) p0 6).1 u =
      let b0 (m : Fin 3) := ab0.2.1 ⟨by rcases hi with rfl | rfl <;> rfl⟩ m u0
      (if u.1 = 0 then -(b0 0) else 0) + (if u.1 = 2 then -(b0 1) else 0) +
      (if h : j ≤ u.1 ∧ u.1 - j < 3 then b0 ⟨u.1 - j, h.2⟩ else 0) := fun u ↦ by
    rw [p1AVal_d_pA R f .rel7_1 rfl (pSrcVec1_mem_deg0 R i hi _), hV]
    simp only [LinearMap.zero_apply, map_zero, sub_self, zero_add, gradedSign_smul_eq,
      Int.negOnePow_one, Int.negOnePow_zero, one_smul]
    change (((-1 : ℤˣ) • p1AVal f (p1LabelBoundary R .rel7_1) p0) 6).1 u = _
    have hdot_t : ∀ m : Fin 3, (p1AVal f (ab R m * at_ R * aq0 R m) (ppSrcVec R i u0 + oSrcVec R i 1) 6).1 u =
        if u.1 = j + m.1 then -(ab0.2.1 ⟨by rcases hi with rfl | rfl <;> rfl⟩ m u0) else 0 := fun m ↦ by
      rw [p1AVal_mul_rz R f _ _ (hAne (.q 0 m) rfl (by intro _ h; cases h) (by intro _ h; cases h)),
        p1AVal_mul_rz R f _ _ (hAne .t rfl (by intro _ h; cases h) (by intro _ h; cases h)),
        map_add, hab.2.2.2, add_zero, hab.2.1 m u0, act_pA, act_pA, map_smul, map_smul,
        graphRaw_t_eVec, labelEnd_q0_hVec, Pi.smul_apply, Prod.smul_fst, Pi.smul_apply,
        Pi.neg_apply, Prod.fst_neg, Pi.neg_apply, qTgtVec, singleV_apply_self, smul_eq_mul]
      dsimp only; rw [Pi.single_apply]
      by_cases h1 : u.1 = j + m.1
      · rw [if_t h1, if_t (Fin.ext h1)]; ring
      · rw [if_f h1, if_f (fun hc ↦ h1 (congrArg Fin.val hc))]; ring
    have hpb_t : ∀ (m q : Fin 3), (p1AVal f (ah1 R * xR R * ab R m * ag R * aq1 R q) p0 6).1 u =
        if u.1 = q.1 then ab0.2.1 ⟨by rcases hi with rfl | rfl <;> rfl⟩ m u0 else 0 := fun m q ↦ by
      rw [p1AVal_mul_rz R f _ _ (hAne (.q 1 q) rfl (by intro _ h; cases h) (by intro _ h; cases h)),
        p1AVal_mul_rz R f _ _ (hAne .g rfl (by intro _ h; cases h) (by intro _ h; cases h)),
        p1AVal_mul_lz R f _ _ (fun y ↦ p1AVal_mul_zb R f _ _ (hAne .h1 rfl (by intro _ h; cases h) (by intro _ h; cases h))
          (hAne (.kron 1 true) rfl (by intro _ h; cases h) (by intro _ h; cases h)) y),
        hip.2, hab.2.1 m u0, act_pA, act_pA, map_smul, map_smul,
        graphRaw_g_eVec, labelEnd_q1_hVec, Pi.smul_apply, Prod.smul_fst, Pi.smul_apply,
        qTgtVec, singleV_apply_self, smul_eq_mul]
      dsimp only; rw [Pi.single_apply]
      by_cases h1 : u.1 = q.1
      · rw [if_t h1, if_t (Fin.ext h1)]; ring
      · rw [if_f h1, if_f (fun hc ↦ h1 (congrArg Fin.val hc))]; ring
    dsimp only [p1LabelBoundary, dot3, pb0, pb1]
    rw [p1AVal_add_path, p1AVal_add_path, p1AVal_sub_path,
      p1AVal_mul_zb R f _ _ (fun y ↦ p1AVal_mul_zb R f _ _ (hAne (.mn 1) rfl (by intro _ h; cases h) (by intro _ h; cases h))
        (hAne .g rfl (by intro _ h; cases h) (by intro _ h; cases h)) y)
        (hAne (.q 1 1) rfl (by intro _ h; cases h) (by intro _ h; cases h)),
      sub_zero, p1AVal_mul_lz R f (aiota1 R) _ (hAne .iota1 rfl (by intro _ h; cases h) (by intro _ h; cases h))]
    dsimp only [p0]; rw [act_pA, hip.1, p1AVal_add_path, p1AVal_add_path]
    simp only [Units.neg_smul, one_smul, Pi.neg_apply, Prod.fst_neg, Pi.add_apply, Prod.fst_add]
    have hd0 := hdot_t 0; have hd1 := hdot_t 1; have hd2 := hdot_t 2
    have hp00 := hpb_t 0 0; have hp12 := hpb_t 1 2
    dsimp only [u0] at hd0 hd1 hd2; dsimp only [p0] at hp00 hp12
    rw [show (1 : Fin 4) = ⟨1, by decide⟩ from rfl] at hd0 hd1 hd2
    rw [hd0, hd1, hd2, hp00, hp12]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.add_zero]
    by_cases hu0 : u.1 = j
    · rw [if_t hu0, if_f (by omega), if_f (by omega), dif_t (by omega)]
      simp only [show (⟨u.1 - j, by omega⟩ : Fin 3) = 0 from Fin.ext (by dsimp; omega)]; split_ifs <;> ring
    · by_cases hu1 : u.1 = j + 1
      · rw [if_f hu0, if_t hu1, if_f (by omega), dif_t (by omega)]
        simp only [show (⟨u.1 - j, by omega⟩ : Fin 3) = 1 from Fin.ext (by dsimp; omega)]; split_ifs <;> ring
      · by_cases hu2 : u.1 = j + 2
        · rw [if_f hu0, if_f hu1, if_t hu2, dif_t (by omega)]
          simp only [show (⟨u.1 - j, by omega⟩ : Fin 3) = 2 from Fin.ext (by dsimp; omega)]; split_ifs <;> ring
        · rw [if_f hu0, if_f hu1, if_f hu2, dif_f (by omega)]; split_ifs <;> ring
  -- Apply `fSDR_p_δ_le1_le2` / `fSDR_p_δ_le1_ge3` directly (using `hr6_0` on `p0`)
  have hf_eq : (fSDR R i j).p 2 ((splitRest R i j).δ 1 (gCorePRest R i j cp)) ⟨rfl⟩ d =
      if h : d.1 < j + 3 then (p1AVal (p1VarD f) (ar7_1 R) p0 6).1 ⟨d.1, h⟩ else 0 := by
    by_cases hj : j ≤ 2
    · rw [fSDR_p_δ_le1_le2 R hi hj]; simp only [restToP1Var_gCorePRest]
      have hz : (if h : 2 * j ≤ d.1 then (p1AVal (p1VarD f) (ar6 R ⟨d.1 - 2 * j, by omega⟩) p0 5).1 0 else 0) = 0 := by
        split_ifs with h6
        · rw [hr6_0]; rfl
        · rfl
      exact (congrArg _ hz).trans (add_zero _)
    · obtain ⟨n, rfl⟩ : ∃ n, j = n + 3 := ⟨j - 3, by omega⟩
      rw [fSDR_p_δ_le1_ge3 R hi]; simp only [restToP1Var_gCorePRest]
      by_cases h1 : d.1 < n + 6
      · rw [dif_t h1, dif_t h1]
      · rw [dif_f h1, dif_f h1]; by_cases h2 : d.1 < 2 * n + 6
        · rw [dif_t h2, hi1_0]; rfl
        · rw [dif_f h2, hr6_0]; rfl
  rw [gCorePTwist, hf_eq]
  by_cases hd : d.1 < j + 3
  · rw [dif_t hd, h71 ⟨d.1, hd⟩]
  · rw [dif_f hd]; dsimp only; rw [if_f (by omega), if_f (by omega), dif_f (by omega)]; ring

/-- Evaluation of `p1VVal` on `pSrcVec` and `pTgtVec` for `cp = ((0, pB), ((0, (0, rB)), 0))`
at `i = 0, 1`, `j = n + 3` (`pB` in degree `1 = 1 - 0`, `rB` in degree `1 = 1 - 0`). -/
private lemma vVal_pSrc_le1_ge3 {i n : ℕ} (hi : i = 0 ∨ i = 1)
    (pB : (kronRHomComplex R (.pKind i) (.pKind (n + 3))).X 1)
    (rB : (kronRHomComplex R (.pPrimeKind i) (.pPrimeKind (n + 3))).X 1)
    (u : Fin (KronKind.pKind i).dimSrc) :
    let f := gBlocksToP1Var R i (n + 3) 1 ((0, 0), (0, ((0, pB), ((0, (0, rB)), 0))))
    p1VVal f (pSrcVec R i u) =
      singleV R (graphRaw R (n + 3)) 1 (0, (pB.1 ⟨by rcases hi with rfl | rfl <;> rfl⟩).2 u) := by
  let b : GBlocksX R i (n + 3) 1 := ((0, 0), (0, ((0, pB), ((0, (0, rB)), 0))))
  funext w; by_cases hw : w = 1
  · subst hw; rw [singleV_apply_self]
    refine Prod.ext (funext fun t ↦ t.elim0) (funext fun v ↦ ?_)
    have hv := pSrcEval_vVal_pSrc R b u v
    rw [dif_t (by rcases hi with rfl | rfl <;> rfl)] at hv
    exact hv
  · rw [singleV_apply_ne R _ hw]
    unfold gBlocksToP1Var gNoTToP1Var
    rw [p1VVal_layerGToP1Var, pSrcVec, singleV_apply_ne R _ hw, map_zero]

private lemma vVal_ppSrc_le1_ge3 {i n : ℕ} (hi : i = 0 ∨ i = 1)
    (pB : (kronRHomComplex R (.pKind i) (.pKind (n + 3))).X 1)
    (rB : (kronRHomComplex R (.pPrimeKind i) (.pPrimeKind (n + 3))).X 1)
    (u : Fin (KronKind.pPrimeKind i).dimSrc) (v : Fin n) :
    let f := gBlocksToP1Var R i (n + 3) 1 ((0, 0), (0, ((0, pB), ((0, (0, rB)), 0))))
    (p1VVal f (ppSrcVec R i u) 3).2 v = (rB.1 ⟨by rcases hi with rfl | rfl <;> rfl⟩).2 u v := by
  have hv := ppSrcEval_vVal_ppSrc R (i := i) (j := n + 3) ((0, 0), (0, ((0, pB), ((0, (0, rB)), 0)))) u v
  rw [dif_t (by rcases hi with rfl | rfl <;> rfl)] at hv
  exact hv

private lemma vVal_oSrc_le1_ge3 {i n : ℕ} (pB : (kronRHomComplex R (.pKind i) (.pKind (n + 3))).X 1)
    (rB : (kronRHomComplex R (.pPrimeKind i) (.pPrimeKind (n + 3))).X 1)
    (u : Fin 4) (v : Fin n) :
    let f := gBlocksToP1Var R i (n + 3) 1 ((0, 0), (0, ((0, pB), ((0, (0, rB)), 0))))
    (p1VVal f (oSrcVec R i u) 3).2 v = 0 := by
  have hv := ppSrcEval_vVal_oSrc R (i := i) (j := n + 3) ((0, 0), (0, ((0, pB), ((0, (0, rB)), 0)))) u v
  split_ifs at hv <;> exact hv

private lemma vVal_pSrc1_eq_pSrc (i : ℕ) (hi : i = 0 ∨ i = 1) :
    pSrcVec1 R i ⟨0, by rcases hi with rfl | rfl <;> decide⟩ =
      pSrcVec R i ⟨0, by rcases hi with rfl | rfl <;> decide⟩ := by
  rcases hi with rfl | rfl <;> rfl

/-- Shared `(pB, rB)` cocycle and Layer-F twist lemma for `i = 0, 1`, `j = n + 3`. -/
private lemma twist_F_pBrB_le1_ge3 (i n s : ℕ) (hi : i = 0 ∨ i = 1) :
    let pB : (kronRHomComplex R (.pKind i) (.pKind (n + 3))).X 1 :=
      (fun _ ↦ (fun u w ↦ if u.1 + w.1 = s then -1 else 0,
                fun u v ↦ if u.1 + v.1 = s then -1 else 0),
       fun h ↦ by exfalso; rcases hi with rfl | rfl <;> (have := h.down; dsimp [KronKind.pKind, KronKind.deg] at *; omega))
    let rB : (kronRHomComplex R (.pPrimeKind i) (.pPrimeKind (n + 3))).X 1 :=
      (fun _ ↦ (fun u w ↦ if u.1 + w.1 = s then -1 else 0,
                fun u v ↦ if u.1 + v.1 = s then -1 else 0),
       fun h ↦ by exfalso; rcases hi with rfl | rfl <;> (have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega))
    (kronRHomComplex R (.pKind i) (.pKind (n + 3))).d 1 pB = 0 ∧
    (kronRHomComplex R (.pPrimeKind i) (.pPrimeKind (n + 3))).d 1 rB = 0 ∧
    ((gCorePComplex R i (n + 3)).d 1 ((0, pB), ((0, (0, rB)), 0))).1.1 = 0 ∧
    (∀ d : Fin (2 * (i + (n + 3)) + 1),
      gCorePTwist R i (n + 3) ((0, pB), ((0, (0, rB)), 0)) d =
        (if 4 ≤ d.1 ∧ d.1 + 2 * s = 2 * n + 4 then 1 else 0) -
        (if n + 6 ≤ d.1 ∧ d.1 + s = 2 * n + 5 then 1 else 0)) := by
  intro pB rB
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Prod.ext (funext fun h ↦ by exfalso; rcases hi with rfl | rfl <;> (have := h.down; dsimp [KronKind.pKind, KronKind.deg] at *; omega))
      (funext fun h ↦ Prod.ext (funext fun u ↦ funext fun v ↦ ?_) (funext fun u ↦ funext fun v ↦ ?_))
    · rcases hi with rfl | rfl
      · change (if u.1 + v.1 = s then (-1 : R) else 0) - (finLinEquiv R 2 (Fin (n + 1) → R)).symm _ (KronKind.xAct R (.poly 1) (Pi.single u 1)) v = 0
        rw [finLinEquiv_symm_poly_xAct]; exact sub_self _
      · exact u.elim0
    · rcases hi with rfl | rfl
      · change (if u.1 + (v.1 + 1) = s then (-1 : R) else 0) - (finLinEquiv R 2 (Fin (n + 1) → R)).symm _ (KronKind.yAct R (.poly 1) (Pi.single u 1)) v = 0
        rw [finLinEquiv_symm_poly_yAct]
        change (if u.1 + (v.1 + 1) = s then (-1 : R) else 0) - (if (u.1 + 1) + v.1 = s then (-1 : R) else 0) = 0
        rw [show u.1 + (v.1 + 1) = (u.1 + 1) + v.1 by omega, sub_self]
      · exact u.elim0
  · refine Prod.ext (funext fun h ↦ by exfalso; rcases hi with rfl | rfl <;> (have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega))
      (funext fun h ↦ Prod.ext (funext fun u ↦ funext fun v ↦ ?_) (funext fun u ↦ funext fun v ↦ ?_))
    · rcases hi with rfl | rfl
      · change (if u.1 + v.1 = s then (-1 : R) else 0) - (finLinEquiv R 3 (Fin n → R)).symm _ (KronKind.xAct R (.poly 2) (Pi.single u 1)) v = 0
        rw [finLinEquiv_symm_poly_xAct]; exact sub_self _
      · change (if u.1 + v.1 = s then (-1 : R) else 0) - (finLinEquiv R 2 (Fin n → R)).symm _ (KronKind.xAct R (.poly 1) (Pi.single u 1)) v = 0
        rw [finLinEquiv_symm_poly_xAct]; exact sub_self _
    · rcases hi with rfl | rfl
      · change (if u.1 + (v.1 + 1) = s then (-1 : R) else 0) - (finLinEquiv R 3 (Fin n → R)).symm _ (KronKind.yAct R (.poly 2) (Pi.single u 1)) v = 0
        rw [finLinEquiv_symm_poly_yAct]
        change (if u.1 + (v.1 + 1) = s then (-1 : R) else 0) - (if (u.1 + 1) + v.1 = s then (-1 : R) else 0) = 0
        rw [show u.1 + (v.1 + 1) = (u.1 + 1) + v.1 by omega, sub_self]
      · change (if u.1 + (v.1 + 1) = s then (-1 : R) else 0) - (finLinEquiv R 2 (Fin n → R)).symm _ (KronKind.yAct R (.poly 1) (Pi.single u 1)) v = 0
        rw [finLinEquiv_symm_poly_yAct]
        change (if u.1 + (v.1 + 1) = s then (-1 : R) else 0) - (if (u.1 + 1) + v.1 = s then (-1 : R) else 0) = 0
        rw [show u.1 + (v.1 + 1) = (u.1 + 1) + v.1 by omega, sub_self]
  · -- `h1` and `h0` differential vanish (`p_src = r_tgt`!)
    let b : GBlocksX R i (n + 3) 1 := ((0, 0), (0, ((0, pB), ((0, (0, rB)), 0))))
    refine Prod.ext (funext fun h ↦ funext fun u ↦ funext fun v ↦ ?_)
      (funext fun h ↦ by exfalso; rcases hi with rfl | rfl <;> (have := h.down; dsimp [KronKind.pKind, KronKind.pPrimeKind, KronKind.deg] at *; omega))
    rw [gCorePComplex_d_eq, gBlocks_d_hP1 R b h u v, p1AVal_d_pA R _ .h1 rfl (pSrcVec_mem R i u)]
    simp only [p1LabelBoundary, p1AVal_zero_path, smul_zero, add_zero, gradedSign_smul_eq,
      ppTgtEval_zsmul, ppTgtEval_sub, ppTgtEval_labelEnd_h1, labelEnd_h1_pSrc]
    rcases hi with rfl | rfl
    · rw [pSrcEval_vVal_pSrc, ppTgtEval_vVal_ppTgt]; dsimp [KronKind.pKind, KronKind.pPrimeKind, KronKind.deg]
      rw [sub_self, smul_zero]; rfl
    · rw [pSrcEval_vVal_pSrc, ppTgtEval_vVal_ppTgt]; dsimp [KronKind.pKind, KronKind.pPrimeKind, KronKind.deg]
      rw [sub_self, smul_zero]; rfl
  · -- Layer-F twist
    intro d
    let cp : GCorePX R i (n + 3) 1 := ((0, pB), ((0, (0, rB)), 0))
    let f : P1Var0 R i (n + 3) 1 := gBlocksToP1Var R i (n + 3) 1 ((0, 0), (0, cp))
    have hA0 : ∀ (l : P1Label) (hl0 : l.isPin = false) (x : (graphRaw R i).Carrier),
        p1AVal f (pA R (withPin := false) l hl0) x = 0 := fun l hl0 x ↦ by
      by_cases hk0 : ∃ isX, l = .kron 0 isX
      · rcases hk0 with ⟨isX, rfl⟩
        exact p1AVal_gBlocks_kron0_zero R cp isX (fun hd ↦ by exfalso; rcases hi with rfl | rfl <;> (have := hd.down; dsimp [KronKind.pKind, KronKind.deg] at *; omega)) x
      · by_cases hk1 : ∃ isX, l = .kron 1 isX
        · rcases hk1 with ⟨isX, rfl⟩
          exact p1AVal_gBlocks_kron1_zero R cp isX (fun hd ↦ by exfalso; rcases hi with rfl | rfl <;> (have := hd.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega)) x
        · exact p1AVal_gCoreP_zero_of_label R cp l hl0
            ⟨fun isX h ↦ absurd ⟨isX, h⟩ hk0, fun isX h ↦ absurd ⟨isX, h⟩ hk1,
             fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
             fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
             fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl⟩ x
    let p0 : (graphRaw R i).Carrier := pSrcVec1 R i ⟨0, by rcases hi with rfl | rfl <;> decide⟩
    have hp0_mem := pSrcVec1_mem_deg0 R i hi ⟨0, by rcases hi with rfl | rfl <;> decide⟩
    have hv_p0 : p1VVal f p0 = singleV R (graphRaw R (n + 3)) 1 (0, fun v ↦ if v.1 = s then -1 else 0) := by
      rw [show p0 = pSrcVec R i ⟨0, by rcases hi with rfl | rfl <;> decide⟩ from vVal_pSrc1_eq_pSrc R i hi,
        vVal_pSrc_le1_ge3 R hi pB rB]; simp [pB]
    have h71_i : (graphRaw R i).labelEnd .rel7_1 p0 = 0 := by
      rw [graphRaw_labelEnd_eq_zero R i .rel7_1 (fun h ↦ by dsimp [P1Label.deg] at h; omega) (fun _ ↦ by rcases hi with rfl | rfl <;> rfl), LinearMap.zero_apply]
    have hr6_z : ∀ (m : Fin 3), (p1AVal (p1VarD f) (ar6 R m) p0 5).1 0 = 0 := fun m ↦ by
      rw [p1AVal_d_pA R f (.rel6 m) rfl hp0_mem]
      have hbi : (graphRaw R i).labelEnd (.rel6 m) = 0 :=
        graphRaw_labelEnd_eq_zero R i (.rel6 m) (fun h ↦ by dsimp [P1Label.deg] at h; omega) (fun _ ↦ by rcases hi with rfl | rfl <;> rfl)
      have hbj : (graphRaw R (n + 3)).labelEnd (.rel6 m) = 0 :=
        graphRaw_labelEnd_eq_zero R (n + 3) (.rel6 m) (fun h ↦ by dsimp [P1Label.deg] at h; omega) (fun _ ↦ rfl)
      have hbd : ∀ x, p1AVal f (p1LabelBoundary (withPin := false) R (.rel6 m)) x = 0 := fun x ↦ by
        have hpa : ∀ r : Fin 3, p1AVal f (ah1 R * xR R * aa R r * ag R) x = 0 := fun r ↦
          p1AVal_mul_zb R f _ _ (fun y ↦ p1AVal_mul_zb R f _ _ (fun z ↦ p1AVal_mul_zb R f _ _ (hA0 _ rfl) (hA0 _ rfl) z) (hA0 _ rfl) y) (hA0 _ rfl) _
        have hiz : ∀ r : Fin 3, p1AVal f (aiota1 R * (aa R r - av R r) * at_ R) x = 0 := fun r ↦
          p1AVal_mul_zb R f _ _ (fun y ↦ p1AVal_mul_zb R f _ _ (hA0 _ rfl) (fun z ↦ by rw [p1AVal_sub_path, hA0 _ rfl, hA0 _ rfl, sub_self]) y) (hA0 _ rfl) _
        fin_cases m
        · dsimp only [p1LabelBoundary, pa0]; rw [p1AVal_sub_path, hiz 0, hpa 0, sub_self]
        · dsimp only [p1LabelBoundary]; rw [p1AVal_add_path, hiz 1, p1AVal_mul_zb R f _ _ (hA0 _ rfl) (hA0 _ rfl), add_zero]
        · dsimp only [p1LabelBoundary, pa1]; rw [p1AVal_sub_path, hiz 2, hpa 1, sub_self]
      rw [hbi, hbj, hbd]; simp
    have h71_val : ∀ (u : Fin (n + 6)), (p1AVal (p1VarD f) (ar7_1 R) p0 6).1 u =
        if 4 ≤ u.1 ∧ u.1 + 2 * s = 2 * n + 4 then 1 else 0 := fun u ↦ by
      have h7bd : p1AVal f (p1LabelBoundary (withPin := false) R .rel7_1) p0 = 0 := by
        have hpb : ∀ (m q : Fin 3), p1AVal f (ah1 R * xR R * ab R m * ag R * aq1 R q) p0 = 0 := fun m q ↦
          p1AVal_mul_zb R f _ _ (fun y ↦ p1AVal_mul_zb R f _ _ (fun z ↦ p1AVal_mul_zb R f _ _
            (fun w ↦ p1AVal_mul_zb R f _ _ (hA0 _ rfl) (hA0 _ rfl) w) (hA0 _ rfl) z) (hA0 _ rfl) y) (hA0 _ rfl) _
        dsimp only [p1LabelBoundary, pb0, pb1]
        rw [p1AVal_add_path, p1AVal_add_path, p1AVal_sub_path,
          p1AVal_mul_zb R f _ _ (hA0 _ rfl) (p1AVal_dot3_z R f _ _ _ (fun _ ↦ hA0 _ rfl) (hA0 _ rfl) (fun _ ↦ hA0 _ rfl)),
          hpb 0 0, hpb 1 2, p1AVal_mul_zb R f _ _ (fun y ↦ p1AVal_mul_zb R f _ _ (hA0 _ rfl) (hA0 _ rfl) y) (hA0 _ rfl)]; abel
      rw [p1AVal_d_pA R f .rel7_1 rfl hp0_mem, h71_i, map_zero, sub_zero,
        h7bd, smul_zero, add_zero, hv_p0,
        gradedSign_smul_eq, Int.negOnePow_one, Units.neg_smul, one_smul]
      change -(((graphRaw R (n + 3)).labelEnd .rel7_1
        (singleV R (graphRaw R (n + 3)) 1 (0, fun v ↦ if v.1 = s then -1 else 0)) 6).1 u) = _
      rw [(graphRaw R (n + 3)).labelEnd_apply_self]
      dsimp only [P1Label.deg, graphRaw, graphAct10, mkLM, LinearMap.coe_mk, AddHom.coe_mk]
      rw [dif_f (by decide : ¬ ((-1 : ℤ) = 0)), dif_t rfl, singleV_apply_self]
      dsimp only
      by_cases h4 : 4 ≤ u.1 ∧ u.1 ≤ n + 5 ∧ u.1 % 2 = 0
      · rw [dif_t h4]
        by_cases hs : (2 * (n + 3) - 2 - u.1) / 2 = s
        · rw [if_t hs, if_t (by omega), neg_neg]
        · rw [if_f hs, if_f (by omega), neg_zero]
      · rw [dif_f h4, if_f (by have := u.2; omega), neg_zero]
    have hi1_val : ∀ (w : Fin n), (p1AVal (p1VarD f) (aiota1 R) p0 3).2 w =
        (if w.1 = 2 * s + 1 then 1 else 0) - (if w.1 = s then 1 else 0) := fun w ↦ by
      rw [p1AVal_d_pA R f .iota1 rfl hp0_mem, p1LabelBoundary, p1AVal_zero_path, smul_zero, add_zero,
        hv_p0, (graphRaw_iota1_pa_le1 R i hi).1, map_add, gradedSign_smul_eq, Int.negOnePow_one,
        Units.neg_smul, one_smul]
      have ht1 : (((graphRaw R (n + 3)).labelEnd .iota1
          (singleV R (graphRaw R (n + 3)) 1 (0, fun v ↦ if v.1 = s then -1 else 0)) 3).2 w) =
          if w.1 = 2 * s + 1 then -1 else 0 := by
        rw [(graphRaw R (n + 3)).labelEnd_apply_self]
        dsimp only [P1Label.deg, graphRaw, graphAct11, mkLM, LinearMap.coe_mk, AddHom.coe_mk]
        rw [dif_t rfl, singleV_apply_self]; dsimp only
        by_cases hm : w.1 % 2 = 1
        · rw [if_t hm]; by_cases hs : w.1 / 2 = s
          · rw [if_t hs, if_t (by omega)]
          · rw [if_f hs, if_f (by omega)]
        · rw [if_f hm, if_f (by omega)]
      have ht2 : (p1VVal f (ppSrcVec R i ⟨0, by rcases hi with rfl | rfl <;> decide⟩) 3).2 w =
          if w.1 = s then -1 else 0 := by
        rw [vVal_ppSrc_le1_ge3 R hi pB rB]; simp [rB]
      have ht3 : (p1VVal f (oSrcVec R i ⟨1, by decide⟩) 3).2 w = 0 := vVal_oSrc_le1_ge3 R pB rB _ w
      simp only [Pi.neg_apply, Prod.snd_neg, Pi.sub_apply, Prod.snd_sub, Pi.add_apply, Prod.snd_add,
        ht1, ht2, ht3, add_zero]; split_ifs <;> ring
    rw [gCorePTwist, fSDR_p_δ_le1_ge3 R hi]; simp only [restToP1Var_gCorePRest]
    by_cases h1 : d.1 < n + 6
    · rw [dif_t h1, h71_val ⟨d.1, h1⟩, if_f (by omega : ¬ (n + 6 ≤ d.1 ∧ d.1 + s = 2 * n + 5)), sub_zero]
    · rw [dif_f h1]; by_cases h2 : d.1 < 2 * n + 6
      · rw [dif_t h2, hi1_val ⟨2 * n + 5 - d.1, by omega⟩]
        simp only [show (2 * n + 5 - d.1 = 2 * s + 1) ↔ (4 ≤ d.1 ∧ d.1 + 2 * s = 2 * n + 4) by omega,
          show (2 * n + 5 - d.1 = s) ↔ (n + 6 ≤ d.1 ∧ d.1 + s = 2 * n + 5) by omega]
      · rw [dif_f h2, hr6_z, if_f (by omega), if_f (by omega), sub_self]

/-! ## Section 3: Regime 4 (`i < k.1 ∧ k.1 < j`) -/

/-- **Regime 4a**: `i = 0, j = 2` (`k = 1`). -/
private theorem twist_F_cocycleC_regime4_0_2 (k : Fin (0 + 2 + 1)) (hik : 0 < k.1) (hkj : k.1 < 2) :
    (fSDR R 0 2).p 2 ((splitRest R 0 2).δ 1 ((restSDR R 0 2).i 1 (0, fun _ ↦ (Pi.single k 1, 0, 0)))) ⟨rfl⟩ =
      smallD1 R 0 2 (Pi.single k 1, 0, 0) := by
  have hk1 : k.1 = 1 := by omega
  let a0 : Fin 3 → Fin 3 → R := fun m u ↦ if (m.1 = 0 ∧ u.1 = 1) ∨ (m.1 = 1 ∧ u.1 = 2) then 1 else 0
  let b0 : Fin 3 → Fin 3 → R := fun m u ↦ if m.1 = 1 ∧ u.1 = 0 then -1 else 0
  let ab0 : GAPBPX R 0 1 := (((fun _ ↦ a0), (fun h ↦ by cases h.down)), ((fun _ ↦ b0), (fun h ↦ by cases h.down)))
  let rB : (kronRHomComplex R (.pPrimeKind 0) (.pPrimeKind 2)).X 1 :=
    ((fun h ↦ by cases h.down), (fun _ ↦ (0, fun u _ ↦ if u.1 = 0 then -1 else 0)))
  let pB : (kronRHomComplex R (.pKind 0) (.pKind 2)).X 1 :=
    ((fun _ ↦ (fun _ _ ↦ -1, fun _ v ↦ v.elim0)), (fun h ↦ by cases h.down))
  refine twist_F_C_of_sparse_rPP R 0 2 k (by omega) ab0 rB pB ?_ ?_ ?_ ?_ ?_ ?_
  · refine Prod.ext (funext fun h ↦ by cases h.down)
      (funext fun _ ↦ Prod.ext (funext fun _ ↦ funext fun v ↦ v.elim0) (funext fun _ ↦ funext fun v ↦ v.elim0))
  · refine Prod.ext (funext fun h ↦ by cases h.down) (funext fun h ↦ by cases h.down)
  · rw [splitGABlock_δ_eq]
    have hd : (gAPBPSubComplex R 0 2).d 1 ab0 =
        (((fun h ↦ by cases h.down), (fun _ m u ↦ -(leftSymPolyOp R R 3 2 a0 m u))),
         ((fun h ↦ by cases h.down), (fun _ m u ↦ -(leftSymPolyOp R R 3 2 b0 m u)))) := by
      have hc := (gAPBPSubIso R 0 2).comm 1 ab0
      refine Prod.ext (Prod.ext (funext fun h ↦ by cases h.down) (funext fun _ ↦ ?_))
        (Prod.ext (funext fun h ↦ by cases h.down) (funext fun _ ↦ ?_))
      · have h1 := congrFun (congrArg (fun p ↦ p.1.2) hc) ⟨rfl⟩
        dsimp [gAPBPSubIso] at h1; exact neg_eq_iff_eq_neg.mp h1.symm
      · have h1 := congrFun (congrArg (fun p ↦ p.2.2) hc) ⟨rfl⟩
        dsimp [gAPBPSubIso] at h1; exact neg_eq_iff_eq_neg.mp h1.symm
    rw [hd]
    refine Prod.ext (Prod.ext (funext fun h ↦ by cases h.down) (funext fun _ ↦ funext fun m ↦ funext fun u ↦ ?_))
      (Prod.ext (funext fun h ↦ by cases h.down) (funext fun _ ↦ funext fun m ↦ funext fun u ↦ ?_))
    · change -(leftSymPolyOp R R 3 2 a0 m u) + -(aRPFromRPP R 0 2 rB _ m u) = 0
      fin_cases m <;> fin_cases u <;> simp [leftSymPolyOp, aRPFromRPP, a0, rB]
    · change -(leftSymPolyOp R R 3 2 b0 m u) + -(bRPFromRPP R 0 2 rB _ m u) = 0
      fin_cases m <;> fin_cases u <;> simp [leftSymPolyOp, bRPFromRPP, b0, rB]
  · refine Prod.ext (funext fun h ↦ by cases h.down) (funext fun h ↦ funext fun u ↦ funext fun v ↦ ?_)
    have hu0 : u = 0 := Fin.ext (by have := u.2; dsimp [KronKind.pKind, KronKind.dimTgt] at *; omega); subst hu0
    have hv0 : v = 0 := Fin.ext (by have := v.2; dsimp [KronKind.pPrimeKind, KronKind.dimSrc] at *; omega); subst hv0
    let b : GBlocksX R 0 2 1 := ((0, 0), (0, ((0, pB), ((0, (0, rB)), 0))))
    let f := gBlocksToP1Var R 0 2 1 b
    change ((gBlocksComplex R 0 2).d 1 b).2.2.1.1.2 h 0 0 = 0
    rw [gBlocks_d_hP0 R b h 0 0, p1AVal_d_pA R f .h0 rfl (pTgtVec_mem R 0 0)]
    have hV_j : ppSrcEval R 2 ((graphRaw R 2).labelEnd .h0 (p1VVal f (pTgtVec R 0 0))) 0 = -1 := by
      rw [ppSrcEval_labelEnd_h0]; dsimp only; rw [pTgtEval_vVal_pTgt]; rfl
    have hV_i : ppSrcEval R 2 (p1VVal f ((graphRaw R 0).labelEnd .h0 (pTgtVec R 0 0))) 0 = 0 := by
      rw [labelEnd_h0_pTgt]; simp [ppSrcEval_zero]
    have hbd : ppSrcEval R 2 (p1AVal f (yP R * ah1 R * xR R - xP R * ah1 R * yR R) (pTgtVec R 0 0)) 0 = 1 := by
      have hx0 : ∀ (l : P1Label) (hl0 : l.isPin = false), l ≠ .kron 1 false →
          ∀ x, p1AVal f (pA R l hl0) x = 0 := fun l hl0 hl x ↦ by
        by_cases hk0 : ∃ isX, l = .kron 0 isX
        · rcases hk0 with ⟨isX, rfl⟩; exact p1AVal_gBlocks_kron0_zero R _ isX (fun hd ↦ by cases hd.down) x
        · by_cases hk1 : l = .kron 1 true
          · subst hk1; exact p1AVal_gBlocks_kron1_zero R _ true (fun _ ↦ by rfl) x
          · exact p1AVal_gCoreP_zero_of_label R _ l hl0
              ⟨fun isX h ↦ absurd ⟨isX, h⟩ hk0, fun isX h ↦ by cases isX <;> contradiction,
               fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
               fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
               fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl⟩ x
      rw [p1AVal_sub_path,
        p1AVal_mul_zb R f _ _ (fun z ↦ p1AVal_mul_zb R f _ _ (hx0 _ rfl (by decide)) (hx0 _ rfl (by decide)) z) (hx0 _ rfl (by decide)),
        p1AVal_mul_lz R f _ _ (fun z ↦ p1AVal_mul_zb R f _ _ (hx0 _ rfl (by decide)) (hx0 _ rfl (by decide)) z),
        ppSrcEval_sub, ppSrcEval_zero, zero_sub]
      have hxh : ((graphRaw R 0).action false (xP R * ah1 R)).unop (pTgtVec R 0 0) = ppTgtVec R 0 0 := by
        rw [act_mul, act_pA, act_pA]
        funext w; by_cases hw : w = 2
        · subst hw; rw [(graphRaw R 0).labelEnd_apply_self]
          dsimp only [ppTgtVec, P1Label.deg, P1Label.tgt, ↓reduceDIte, graphRaw, graphAct00, mkLM, LinearMap.coe_mk, AddHom.coe_mk]
          rw [singleV_apply_self, (graphRaw R 0).labelEnd_apply_self]
          dsimp only [pTgtVec, P1Label.deg, P1Label.tgt, ↓reduceDIte, graphRaw, graphAct00, mkLM, LinearMap.coe_mk, AddHom.coe_mk]
          rw [singleV_apply_self]; refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0)
          fin_cases r <;> simp [leftSumPair, finSplitEquiv, kronPairVec, r1Dim0_2, Pi.single_apply, polyMulX, KronKind.pKind, KronKind.pPrimeKind]
        · rw [(graphRaw R 0).labelEnd_apply_ne hw, ppTgtVec, singleV_apply_ne R _ hw]
      rw [hxh, show yR R = pA R (.kron 1 false) rfl from rfl, ppSrcEval_aVal_kron1_pp]
      simp [b, rB]
    dsimp only [p1LabelBoundary, KronKind.pKind, KronKind.pPrimeKind, KronKind.deg] at *
    simp only [gradedSign_smul_eq, Int.negOnePow_zero, one_smul, ppSrcEval_zsmul, ppSrcEval_add,
      ppSrcEval_sub, hV_j, hV_i, hbd, sub_zero, neg_add_cancel, smul_zero]
  · rw [splitGRel2A_δ_eq]; funext d
    change (if hv : 2 ≤ d.1 ∧ d.1 < 5 then a0 ⟨d.1 - 2, by omega⟩ 0 else 0) -
        (if hv : d.1 < 3 then b0 ⟨d.1, hv⟩ 0 else 0) - 0 = Pi.single (M := fun _ ↦ R) k 1 d
    fin_cases d <;> rw [show k = 1 from Fin.ext hk1] <;> simp [a0, b0, Pi.single_apply]
  · intro d
    have htw_ab := twist_F_ab0_le1 R (i := 0) (j := 2) (Or.inl rfl) ab0 (fun m ↦ by fin_cases m <;> rfl) d
    have htw_pr : gCorePTwist R 0 2 ((0, pB), ((0, (0, rB)), 0)) d = 0 := by
      let cp : GCorePX R 0 2 1 := ((0, pB), ((0, (0, rB)), 0))
      let f := gBlocksToP1Var R 0 2 1 ((0, 0), (0, cp))
      have hp0_mem := pSrcVec1_mem_deg0 R 0 (Or.inl rfl) 0
      have hv0 : p1VVal f (pSrcVec1 R 0 0) = 0 := by
        funext w; by_cases hw : w = 1
        · subst hw; refine Prod.ext (funext fun t ↦ t.elim0) (funext fun v ↦ v.elim0)
        · unfold f gBlocksToP1Var gNoTToP1Var; rw [p1VVal_layerGToP1Var, pSrcVec1, singleV_apply_ne R _ hw, map_zero]; rfl
      have hne_yR : ∀ (l : P1Label) (hl0 : l.isPin = false), l ≠ .kron 1 false →
          ∀ x, p1AVal f (pA R l hl0) x = 0 := fun l hl0 hl x ↦ by
        by_cases hk0 : ∃ isX, l = .kron 0 isX
        · rcases hk0 with ⟨isX, rfl⟩; exact p1AVal_gBlocks_kron0_zero R _ isX (fun hd ↦ by cases hd.down) x
        · by_cases hk1 : l = .kron 1 true
          · subst hk1; exact p1AVal_gBlocks_kron1_zero R cp true (fun _ ↦ by simp [cp, rB]) x
          · exact p1AVal_gCoreP_zero_of_label R _ l hl0
              ⟨fun isX h ↦ absurd ⟨isX, h⟩ hk0, fun isX h ↦ by cases isX <;> contradiction,
               fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
               fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
               fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl⟩ x
      have hbi7 : (graphRaw R 0).labelEnd .rel7_1 = 0 :=
        graphRaw_labelEnd_eq_zero R 0 .rel7_1 (fun h ↦ by dsimp [P1Label.deg] at h; omega) (fun _ ↦ rfl)
      have hbi6 : ∀ m, (graphRaw R 0).labelEnd (.rel6 m) = 0 := fun m ↦
        graphRaw_labelEnd_eq_zero R 0 (.rel6 m) (fun h ↦ by dsimp [P1Label.deg] at h; omega) (fun _ ↦ rfl)
      rw [gCorePTwist, fSDR_p_δ_le1_le2 R (Or.inl rfl) (by omega)]; simp only [restToP1Var_gCorePRest]
      have h7z : p1AVal (p1VarD f) (ar7_1 R) (pSrcVec1 R 0 0) = 0 := by
        rw [p1AVal_d_pA R f .rel7_1 rfl hp0_mem, hv0, hbi7, map_zero, LinearMap.zero_apply, map_zero, sub_self, zero_add]
        have hpb : ∀ (m q : Fin 3), p1AVal f (ah1 R * xR R * ab R m * ag R * aq1 R q) (pSrcVec1 R 0 0) = 0 := fun m q ↦
          p1AVal_mul_zb R f _ _ (fun y ↦ p1AVal_mul_zb R f _ _ (fun z ↦ p1AVal_mul_zb R f _ _
            (fun w ↦ p1AVal_mul_zb R f _ _ (hne_yR .h1 rfl (by decide)) (hne_yR (.kron 1 true) rfl (by decide)) w)
            (hne_yR (.abv 1 m) rfl (by intro h; cases h)) z) (hne_yR .g rfl (by decide)) y) (hne_yR (.q 1 q) rfl (by intro h; cases h)) _
        dsimp only [p1LabelBoundary, pb0, pb1]
        rw [p1AVal_add_path, p1AVal_add_path, p1AVal_sub_path,
          p1AVal_mul_zb R f _ _ (hne_yR .iota1 rfl (by decide)) (p1AVal_dot3_z R f _ _ _ (fun k ↦ hne_yR (.abv 1 k) rfl (by intro h; cases h)) (hne_yR .t rfl (by decide)) (fun k ↦ hne_yR (.q 0 k) rfl (by intro h; cases h))),
          hpb 0 0, hpb 1 2,
          p1AVal_mul_zb R f _ _ (fun y ↦ p1AVal_mul_zb R f _ _ (hne_yR (.mn 1) rfl (by decide)) (hne_yR .g rfl (by decide)) y) (hne_yR (.q 1 1) rfl (by decide))]
        simp
      have h6z : ∀ m : Fin 3, p1AVal (p1VarD f) (ar6 R m) (pSrcVec1 R 0 0) = 0 := fun m ↦ by
        rw [p1AVal_d_pA R f (.rel6 m) rfl hp0_mem, hv0, hbi6 m, map_zero, LinearMap.zero_apply, map_zero, sub_self, zero_add]
        have hpa : ∀ r : Fin 3, p1AVal f (ah1 R * xR R * aa R r * ag R) (pSrcVec1 R 0 0) = 0 := fun r ↦
          p1AVal_mul_zb R f _ _ (fun y ↦ p1AVal_mul_zb R f _ _
            (fun z ↦ p1AVal_mul_zb R f _ _ (hne_yR .h1 rfl (by decide)) (hne_yR (.kron 1 true) rfl (by decide)) z)
            (hne_yR (.abv 0 r) rfl (by intro h; cases h)) y) (hne_yR .g rfl (by decide)) _
        have hi_z : ∀ r : Fin 3, p1AVal f (aiota1 R * (aa R r - av R r) * at_ R) (pSrcVec1 R 0 0) = 0 := fun r ↦
          p1AVal_mul_zb R f _ _ (fun y ↦ p1AVal_mul_zb R f _ _ (hne_yR .iota1 rfl (by decide))
            (fun z ↦ by rw [p1AVal_sub_path, hne_yR (.abv 0 r) rfl (by intro h; cases h), hne_yR (.abv 2 r) rfl (by intro h; cases h), sub_self]) y)
            (hne_yR .t rfl (by decide)) _
        have hbd : p1AVal f (p1LabelBoundary (withPin := false) R (.rel6 m)) (pSrcVec1 R 0 0) = 0 := by
          fin_cases m
          · dsimp only [p1LabelBoundary, pa0]; rw [p1AVal_sub_path, hi_z 0, hpa 0, sub_self]
          · dsimp only [p1LabelBoundary]; rw [p1AVal_add_path, hi_z 1, p1AVal_mul_zb R f _ _ (hne_yR (.mn 0) rfl (by decide)) (hne_yR .g rfl (by decide)), add_zero]
          · dsimp only [p1LabelBoundary, pa1]; rw [p1AVal_sub_path, hi_z 2, hpa 1, sub_self]
        rw [hbd, smul_zero, smul_zero]
      have h7e : (p1AVal (p1VarD f) (ar7_1 R) (pSrcVec1 R 0 0) 6).1 ⟨d.1, d.2⟩ = 0 := by rw [h7z]; rfl
      have h6e : ∀ m : Fin 3, (p1AVal (p1VarD f) (ar6 R m) (pSrcVec1 R 0 0) 5).1 0 = 0 := fun m ↦ by rw [h6z m]; rfl
      have hgoal : (if h : d.1 < 2 + 3 then (p1AVal (p1VarD f) (ar7_1 R) (pSrcVec1 R 0 0) 6).1 ⟨d.1, h⟩ else 0) +
          (if h : 2 * 2 ≤ d.1 then (p1AVal (p1VarD f) (ar6 R ⟨d.1 - 2 * 2, by omega⟩) (pSrcVec1 R 0 0) 5).1 0 else 0) = 0 := by
        split_ifs <;> simp [h7e, h6e]
      exact hgoal
    rw [htw_pr, zero_add, htw_ab, hk1]; fin_cases d <;> simp [ab0, b0]

/-- **Regime 4b**: `i = 0, j = mj + 3` (`1 ≤ k ≤ mj + 2`). -/
private theorem twist_F_cocycleC_regime4_0_ge3 (mj : ℕ) (k : Fin (0 + (mj + 3) + 1))
    (hik : 0 < k.1) (hkj : k.1 < mj + 3) :
    (fSDR R 0 (mj + 3)).p 2 ((splitRest R 0 (mj + 3)).δ 1 ((restSDR R 0 (mj + 3)).i 1 (0, fun _ ↦ (Pi.single k 1, 0, 0)))) ⟨rfl⟩ =
      smallD1 R 0 (mj + 3) (Pi.single k 1, 0, 0) := by
  let s : ℕ := mj + 2 - k.1
  let a0 : Fin 3 → Fin 3 → R := fun m u ↦
    if s = 0 then (if (m.1 = 0 ∧ u.1 = 1) ∨ (m.1 = 1 ∧ u.1 = 2) then 1 else 0)
    else if s = 1 then (if m.1 = 0 ∧ u.1 = 2 then 1 else 0)
    else 0
  let b0 : Fin 3 → Fin 3 → R := fun m u ↦
    if s = mj then (if m.1 = 2 ∧ u.1 = 0 then -1 else 0)
    else if s = mj + 1 then (if (m.1 = 2 ∧ u.1 = 1) ∨ (m.1 = 1 ∧ u.1 = 0) then -1 else 0)
    else 0
  let ab0 : GAPBPX R 0 1 := (((fun _ ↦ a0), (fun h ↦ by cases h.down)), ((fun _ ↦ b0), (fun h ↦ by cases h.down)))
  let pB : (kronRHomComplex R (.pKind 0) (.pKind (mj + 3))).X 1 :=
    (fun _ ↦ (fun u w ↦ if u.1 + w.1 = s then -1 else 0, fun u v ↦ if u.1 + v.1 = s then -1 else 0),
     fun h ↦ by exfalso; have := h.down; dsimp [KronKind.pKind, KronKind.deg] at *; omega)
  let rB : (kronRHomComplex R (.pPrimeKind 0) (.pPrimeKind (mj + 3))).X 1 :=
    (fun _ ↦ (fun u w ↦ if u.1 + w.1 = s then -1 else 0, fun u v ↦ if u.1 + v.1 = s then -1 else 0),
     fun h ↦ by exfalso; have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega)
  have hpr := twist_F_pBrB_le1_ge3 R 0 mj s (Or.inl rfl)
  refine twist_F_C_of_sparse_rPP R 0 (mj + 3) k (by omega) ab0 rB pB hpr.1 hpr.2.1 ?_ hpr.2.2.1 ?_ ?_
  · rw [splitGABlock_δ_eq]
    have hd : (gAPBPSubComplex R 0 (mj + 3)).d 1 ab0 =
        (((fun h ↦ by cases h.down), (fun _ m u ↦ -(leftSymPolyOp R R 3 2 a0 m u))),
         ((fun h ↦ by cases h.down), (fun _ m u ↦ -(leftSymPolyOp R R 3 2 b0 m u)))) := by
      have hc := (gAPBPSubIso R 0 (mj + 3)).comm 1 ab0
      refine Prod.ext (Prod.ext (funext fun h ↦ by cases h.down) (funext fun _ ↦ ?_))
        (Prod.ext (funext fun h ↦ by cases h.down) (funext fun _ ↦ ?_))
      · have h1 := congrFun (congrArg (fun p ↦ p.1.2) hc) ⟨rfl⟩
        dsimp [gAPBPSubIso] at h1; exact neg_eq_iff_eq_neg.mp h1.symm
      · have h1 := congrFun (congrArg (fun p ↦ p.2.2) hc) ⟨rfl⟩
        dsimp [gAPBPSubIso] at h1; exact neg_eq_iff_eq_neg.mp h1.symm
    rw [hd]
    refine Prod.ext (Prod.ext (funext fun h ↦ by cases h.down) (funext fun _ ↦ funext fun m ↦ funext fun u ↦ ?_))
      (Prod.ext (funext fun h ↦ by cases h.down) (funext fun _ ↦ funext fun m ↦ funext fun u ↦ ?_))
    · change -(leftSymPolyOp R R 3 2 a0 m u) + -(aRPFromRPP R 0 (mj + 3) rB _ m u) = 0
      by_cases hs0 : s = 0
      · fin_cases m <;> fin_cases u <;> simp [leftSymPolyOp, aRPFromRPP, a0, rB, hs0]
      · by_cases hs1 : s = 1
        · fin_cases m <;> fin_cases u <;> simp [leftSymPolyOp, aRPFromRPP, a0, rB, hs1]
        · fin_cases m <;> fin_cases u <;> simp [leftSymPolyOp, aRPFromRPP, a0, rB, hs0, hs1, Ne.symm hs0, Ne.symm hs1]
    · change -(leftSymPolyOp R R 3 2 b0 m u) + -(bRPFromRPP R 0 (mj + 3) rB _ m u) = 0
      by_cases hsm : s = mj
      · fin_cases m <;> fin_cases u <;> simp [leftSymPolyOp, bRPFromRPP, b0, rB, hsm]
      · by_cases hsm1 : s = mj + 1
        · fin_cases m <;> fin_cases u <;> simp [leftSymPolyOp, bRPFromRPP, b0, rB, hsm1, show 1 + mj = mj + 1 by omega]
        · fin_cases m <;> fin_cases u <;> simp [leftSymPolyOp, bRPFromRPP, b0, rB, hsm, hsm1, Ne.symm hsm, show 1 + mj ≠ s by omega]
  · rw [splitGRel2A_δ_eq]; funext d
    change (if hv : mj + 3 ≤ d.1 ∧ d.1 < mj + 6 then a0 ⟨d.1 - (mj + 3), by omega⟩ 0 else 0) -
        (if hv : d.1 < 3 then b0 ⟨d.1, hv⟩ 0 else 0) -
        rel2PFromRPP R 0 (mj + 3) rB ⟨rfl⟩ 0 ⟨d.1, by have := d.2; omega⟩ = Pi.single (M := fun _ ↦ R) k 1 d
    have ha_z : ∀ m : Fin 3, a0 m 0 = 0 := fun m ↦ by fin_cases m <;> simp [a0]
    simp only [ha_z, dite_eq_ite, ite_self, zero_sub, rel2PFromRPP, Pi.single_apply, Fin.val_zero, zero_add]
    dsimp only [KronKind.pPrimeKind, KronKind.deg]; simp only [Int.negOnePow_zero, one_smul]
    by_cases hsm : s = mj
    · have hk2 : k.1 = 2 := by omega
      by_cases hd : d = k
      · subst hd; rw [dif_t (by omega : d.1 < 3), dif_f (by omega : ¬ (3 ≤ d.1 ∧ d.1 ≤ mj + 2)), if_t rfl, sub_zero]
        simp [b0, hsm, hk2]
      · have hd' : d.1 ≠ 2 := fun h ↦ hd (Fin.ext (by omega))
        rw [if_f hd]; dsimp only [rB, b0]
        by_cases h1 : d.1 < 3
        · rw [dif_t h1, dif_f (by omega)]; simp only [hsm, ↓reduceIte, if_f (by omega : ¬ (d.1 = 2 ∧ (0 : Fin 3).1 = 0)), neg_zero, sub_self]
        · rw [dif_f h1, neg_zero, zero_sub]
          by_cases h2 : 3 ≤ d.1 ∧ d.1 ≤ mj + 2
          · rw [dif_t h2]; dsimp only [Fin.val_zero]; rw [if_f (by simp only [Fin.val_zero] at *; dsimp [s] at hsm ⊢; omega), neg_zero]
          · rw [dif_f h2, neg_zero]
    · by_cases hsm1 : s = mj + 1
      · have hk1 : k.1 = 1 := by omega
        by_cases hd : d = k
        · subst hd; rw [dif_t (by omega : d.1 < 3), dif_f (by omega : ¬ (3 ≤ d.1 ∧ d.1 ≤ mj + 2)), if_t rfl, sub_zero]
          simp [b0, hsm, hsm1, hk1]
        · have hd' : d.1 ≠ 1 := fun h ↦ hd (Fin.ext (by omega))
          rw [if_f hd]; dsimp only [rB, b0]
          by_cases h1 : d.1 < 3
          · rw [dif_t h1, dif_f (by omega)]; rw [if_f hsm, if_t hsm1]; simp only [Fin.val_zero]
            rw [if_f (by omega : ¬ (d.1 = 2 ∧ (0 : ℕ) = 1 ∨ d.1 = 1 ∧ True))]; simp only [neg_zero, sub_self]
          · rw [dif_f h1, neg_zero, zero_sub]
            by_cases h2 : 3 ≤ d.1 ∧ d.1 ≤ mj + 2
            · rw [dif_t h2]; dsimp only [Fin.val_zero]; rw [if_f (by simp only [Fin.val_zero] at *; dsimp [s] at hsm1 ⊢; omega), neg_zero]
            · rw [dif_f h2, neg_zero]
      · have hb_z : ∀ m : Fin 3, b0 m 0 = 0 := fun m ↦ by simp [b0, hsm, hsm1]
        simp only [hb_z, dite_eq_ite, ite_self, neg_zero, zero_sub]
        by_cases hd : d = k
        · subst hd; rw [dif_t (by dsimp [s] at hsm hsm1 ⊢; omega : 3 ≤ d.1 ∧ d.1 ≤ mj + 2)]
          dsimp only [rB]; rw [if_t (by dsimp [s]; omega), if_t rfl, neg_neg]
        · rw [if_f hd]; split_ifs with h1
          · dsimp only [rB]; rw [if_f (fun h2 ↦ hd (Fin.ext (by dsimp [s] at h2; omega))), neg_zero]
          · exact neg_zero
  · intro d
    rw [hpr.2.2.2 d, twist_F_ab0_le1 R (i := 0) (j := mj + 3) (Or.inl rfl) ab0
      (fun m ↦ by fin_cases m <;> simp [ab0, a0]) d]
    dsimp only
    have hb_eq : ∀ m : Fin 3, ab0.2.1 ⟨rfl⟩ m ⟨0, by dsimp [KronKind.pPrimeKind, KronKind.dimSrc]; omega⟩ =
        (if s = mj ∧ m.1 = 2 then -1 else 0) + (if s = mj + 1 ∧ m.1 = 1 then -1 else 0) := fun m ↦ by
      dsimp [ab0, b0]; by_cases h1 : s = mj <;> by_cases h2 : s = mj + 1 <;> (try omega) <;>
        fin_cases m <;> simp [h1, h2]
    by_cases hsm : s = mj
    · have hk2 : k.1 = 2 := by omega
      simp only [hsm, true_and, show ¬ mj = mj + 1 by omega, false_and, ↓reduceIte, add_zero] at hb_eq
      rw [hb_eq 0, hb_eq 1]; simp only [Fin.val_zero, Fin.val_one, show (0 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte, neg_zero, ite_self, add_zero, zero_add]
      have hrg_eq : (if h : mj + 3 ≤ d.1 ∧ d.1 - (mj + 3) < 3 then ab0.2.1 ⟨rfl⟩ ⟨d.1 - (mj + 3), h.2⟩ ⟨0, by dsimp [KronKind.pPrimeKind, KronKind.dimSrc]; omega⟩ else 0) =
          if d.1 = mj + 5 then -1 else 0 := by
        split_ifs with h3 h4 h4
        · rw [hb_eq, if_t (by dsimp; omega)]
        · rw [hb_eq, if_f (by dsimp; omega)]
        · omega
        · rfl
      rw [hrg_eq]; split_ifs <;> first | omega | ring
    · by_cases hsm1 : s = mj + 1
      · have hk1 : k.1 = 1 := by omega
        simp only [hsm1, show ¬ mj + 1 = mj by omega, true_and, false_and, ↓reduceIte, zero_add] at hb_eq
        rw [hb_eq 0, hb_eq 1]; simp only [Fin.val_zero, Fin.val_one, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte, neg_zero, neg_neg, ite_self, zero_add]
        have hrg_eq : (if h : mj + 3 ≤ d.1 ∧ d.1 - (mj + 3) < 3 then ab0.2.1 ⟨rfl⟩ ⟨d.1 - (mj + 3), h.2⟩ ⟨0, by dsimp [KronKind.pPrimeKind, KronKind.dimSrc]; omega⟩ else 0) =
            if d.1 = mj + 4 then -1 else 0 := by
          split_ifs with h3 h4 h4
          · rw [hb_eq, if_t (by dsimp; omega)]
          · rw [hb_eq, if_f (by dsimp; omega)]
          · omega
          · rfl
        rw [hrg_eq]; split_ifs <;> first | omega | ring
      · have hb_z : ∀ m : Fin 3, ab0.2.1 ⟨rfl⟩ m ⟨0, by dsimp [KronKind.pPrimeKind, KronKind.dimSrc]; omega⟩ = 0 := fun m ↦ by
          rw [hb_eq m]; simp [hsm, hsm1]
        simp only [hb_z, neg_zero, dite_eq_ite, ite_self, add_zero]
        congr 1
        · exact if_congr (by dsimp [s]; omega) rfl rfl
        · exact if_congr (by dsimp [s]; omega) rfl rfl

/-- **Regime 4c**: `i = 1, j = mj + 3` (`2 ≤ k ≤ mj + 2`). -/
private theorem twist_F_cocycleC_regime4_1_ge3 (mj : ℕ) (k : Fin (1 + (mj + 3) + 1))
    (hik : 1 < k.1) (hkj : k.1 < mj + 3) :
    (fSDR R 1 (mj + 3)).p 2 ((splitRest R 1 (mj + 3)).δ 1 ((restSDR R 1 (mj + 3)).i 1 (0, fun _ ↦ (Pi.single k 1, 0, 0)))) ⟨rfl⟩ =
      smallD1 R 1 (mj + 3) (Pi.single k 1, 0, 0) := by
  let s : ℕ := mj + 2 - k.1
  let a0 : Fin 3 → Fin 2 → R := fun m u ↦ if s = 0 ∧ m.1 = 0 ∧ u.1 = 1 then 1 else 0
  let b0 : Fin 3 → Fin 2 → R := fun m u ↦ if s = mj ∧ m.1 = 2 ∧ u.1 = 0 then -1 else 0
  let ab0 : GAPBPX R 1 1 := (((fun _ ↦ a0), (fun h ↦ by cases h.down)), ((fun _ ↦ b0), (fun h ↦ by cases h.down)))
  let pB : (kronRHomComplex R (.pKind 1) (.pKind (mj + 3))).X 1 :=
    (fun _ ↦ (fun u w ↦ if u.1 + w.1 = s then -1 else 0, fun u v ↦ if u.1 + v.1 = s then -1 else 0),
     fun h ↦ by exfalso; have := h.down; dsimp [KronKind.pKind, KronKind.deg] at *; omega)
  let rB : (kronRHomComplex R (.pPrimeKind 1) (.pPrimeKind (mj + 3))).X 1 :=
    (fun _ ↦ (fun u w ↦ if u.1 + w.1 = s then -1 else 0, fun u v ↦ if u.1 + v.1 = s then -1 else 0),
     fun h ↦ by exfalso; have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega)
  have hpr := twist_F_pBrB_le1_ge3 R 1 mj s (Or.inr rfl)
  refine twist_F_C_of_sparse_rPP R 1 (mj + 3) k (by omega) ab0 rB pB hpr.1 hpr.2.1 ?_ hpr.2.2.1 ?_ ?_
  · rw [splitGABlock_δ_eq]
    have hd : (gAPBPSubComplex R 1 (mj + 3)).d 1 ab0 =
        (((fun h ↦ by cases h.down), (fun _ m u ↦ -(leftSymPolyOp R R 3 1 a0 m u))),
         ((fun h ↦ by cases h.down), (fun _ m u ↦ -(leftSymPolyOp R R 3 1 b0 m u)))) := by
      have hc := (gAPBPSubIso R 1 (mj + 3)).comm 1 ab0
      refine Prod.ext (Prod.ext (funext fun h ↦ by cases h.down) (funext fun _ ↦ ?_))
        (Prod.ext (funext fun h ↦ by cases h.down) (funext fun _ ↦ ?_))
      · have h1 := congrFun (congrArg (fun p ↦ p.1.2) hc) ⟨rfl⟩
        dsimp [gAPBPSubIso] at h1; exact neg_eq_iff_eq_neg.mp h1.symm
      · have h1 := congrFun (congrArg (fun p ↦ p.2.2) hc) ⟨rfl⟩
        dsimp [gAPBPSubIso] at h1; exact neg_eq_iff_eq_neg.mp h1.symm
    rw [hd]
    refine Prod.ext (Prod.ext (funext fun h ↦ by cases h.down) (funext fun _ ↦ funext fun m ↦ funext fun u ↦ ?_))
      (Prod.ext (funext fun h ↦ by cases h.down) (funext fun _ ↦ funext fun m ↦ funext fun u ↦ ?_))
    · change -(leftSymPolyOp R R 3 1 a0 m u) + -(aRPFromRPP R 1 (mj + 3) rB _ m u) = 0
      by_cases hs0 : s = 0
      · fin_cases m <;> fin_cases u <;> simp [leftSymPolyOp, aRPFromRPP, a0, rB, hs0]
      · fin_cases m <;> fin_cases u <;> simp [leftSymPolyOp, aRPFromRPP, a0, rB, hs0, Ne.symm hs0]
    · change -(leftSymPolyOp R R 3 1 b0 m u) + -(bRPFromRPP R 1 (mj + 3) rB _ m u) = 0
      by_cases hsm : s = mj
      · fin_cases m <;> fin_cases u <;> simp [leftSymPolyOp, bRPFromRPP, b0, rB, hsm]
      · fin_cases m <;> fin_cases u <;> simp [leftSymPolyOp, bRPFromRPP, b0, rB, hsm, Ne.symm hsm]
  · rw [splitGRel2A_δ_eq]; funext d
    change (if hv : mj + 3 ≤ d.1 ∧ d.1 < mj + 6 then a0 ⟨d.1 - (mj + 3), by omega⟩ 0 else 0) -
        (if hv : d.1 < 3 then b0 ⟨d.1, hv⟩ 0 else 0) -
        rel2PFromRPP R 1 (mj + 3) rB ⟨rfl⟩ 0 ⟨d.1, by have := d.2; omega⟩ = Pi.single (M := fun _ ↦ R) k 1 d
    have ha_z : ∀ m : Fin 3, a0 m 0 = 0 := fun m ↦ by simp [a0]
    simp only [ha_z, dite_eq_ite, ite_self, zero_sub, rel2PFromRPP, Pi.single_apply, Fin.val_zero, zero_add]
    dsimp only [KronKind.pPrimeKind, KronKind.deg]; simp only [Int.negOnePow_zero, one_smul]
    by_cases hsm : s = mj
    · have hk2 : k.1 = 2 := by omega
      by_cases hd : d = k
      · subst hd; rw [dif_t (by omega : d.1 < 3), dif_f (by omega : ¬ (3 ≤ d.1 ∧ d.1 ≤ mj + 2)), if_t rfl, sub_zero]; simp [b0, hsm, hk2]
      · have hd' : d.1 ≠ k.1 := fun h ↦ hd (Fin.ext h)
        rw [if_f hd]; dsimp only [rB, s] at *; split_ifs <;> simp [b0, hsm] at * <;> omega
    · have hb_z : ∀ m : Fin 3, b0 m 0 = 0 := fun m ↦ by simp [b0, hsm]
      simp only [hb_z, dite_eq_ite, ite_self, neg_zero, zero_sub]
      by_cases hd : d = k
      · subst hd; rw [dif_t (by dsimp [s] at hsm ⊢; omega : 3 ≤ d.1 ∧ d.1 ≤ mj + 2)]
        dsimp only [rB]; rw [if_t (by dsimp [s]; omega), if_t rfl, neg_neg]
      · rw [if_f hd]; split_ifs with h1
        · dsimp only [rB]; rw [if_f (fun h2 ↦ hd (Fin.ext (by dsimp [s] at h2; omega))), neg_zero]
        · exact neg_zero
  · intro d
    rw [hpr.2.2.2 d, twist_F_ab0_le1 R (i := 1) (j := mj + 3) (Or.inr rfl) ab0
      (fun m ↦ by fin_cases m <;> simp [ab0, a0]) d]
    dsimp only [ab0, b0]
    by_cases hsm : s = mj
    · have hk2 : k.1 = 2 := by omega
      simp only [hsm, true_and, Fin.val_zero, Fin.val_one, show (0 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 2 by decide,
        and_true, ↓reduceIte, neg_zero, add_zero, zero_add, hk2]
      split_ifs <;> simp only [Fin.val_mk] at * <;> first | omega | ring
    · simp only [hsm, false_and, ↓reduceIte, neg_zero, dite_eq_ite, ite_self, add_zero]
      congr 1
      · exact if_congr (by dsimp [s]; omega) rfl rfl
      · exact if_congr (by dsimp [s]; omega) rfl rfl

private abbrev succ2RB (m n s : ℕ) :
    (kronRHomComplex R (.pPrimeKind (m + 2)) (.pPrimeKind (n + 3))).X 1 :=
  match m with
  | 0 => (fun _ ↦ (fun u ↦ u.elim0, fun _ v ↦ if v.1 = s then -1 else 0),
          fun h ↦ by exfalso; have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega)
  | _ + 1 => (fun h ↦ by exfalso; have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega,
              fun _ ↦ (0, fun u w ↦ if u.1 = 0 ∧ w.1 = s then 1 else 0))

set_option maxHeartbeats 800000 in
/-- Shared evaluation of `p1AVal f (yP R * ar7_1 R * xQ R)` and `p1AVal f (yP R * iota1 R)`
and `rel6S` / `rel7S` / `iota*` for `i = m + 2`, `j = n + 3` when `f` lives ONLY on `yP` (and
optionally `rB.1` at `m = 0` or `yR` at `m = mi + 1`)! -/
private lemma twist_F_pBrB_succ2_ge3 (m n k : ℕ) (hk_lo : m + 2 < k) (hk_hi : k < n + 3) :
    let s : ℕ := n + 2 - k
    let pB : (kronRHomComplex R (.pKind (m + 2)) (.pKind (n + 3))).X 1 :=
      (fun h ↦ by exfalso; have := h.down; dsimp [KronKind.pKind, KronKind.deg] at *; omega,
       fun _ ↦ (0, fun u w ↦ if u.1 = 0 ∧ w.1 = s then 1 else 0))
    let rB := succ2RB R m n s
    (kronRHomComplex R (.pKind (m + 2)) (.pKind (n + 3))).d 1 pB = 0 ∧
    (kronRHomComplex R (.pPrimeKind (m + 2)) (.pPrimeKind (n + 3))).d 1 rB = 0 ∧
    (splitGABlock R (m + 2) (n + 3)).δ 1 rB = 0 ∧
    ((gCorePComplex R (m + 2) (n + 3)).d 1 ((0, pB), ((0, (0, rB)), 0))).1.1 = 0 ∧
    (∀ d : Fin (2 * (m + 2 + (n + 3)) + 1),
      gCorePTwist R (m + 2) (n + 3) ((0, pB), ((0, (0, rB)), 0)) d =
        (if d.1 = 2 * k then 1 else 0) - (if d.1 = n + 3 + k then 1 else 0)) := by
  intro s pB rB
  have hsn : s < n := by omega
  let cp : GCorePX R (m + 2) (n + 3) 1 := ((0, pB), ((0, (0, rB)), 0))
  let f : P1Var0 R (m + 2) (n + 3) 1 := gBlocksToP1Var R (m + 2) (n + 3) 1 ((0, 0), (0, cp))
  have hA_other : ∀ (l : P1Label) (hl0 : l.isPin = false), l ≠ .kron 0 false → l ≠ .kron 1 false →
      ∀ x, p1AVal f (pA R l hl0) x = 0 := fun l hl0 hk0 hk1 x ↦ by
    by_cases h0 : l = .kron 0 true
    · subst h0; exact p1AVal_gBlocks_kron0_zero R cp true (fun _ ↦ rfl) x
    · by_cases h1 : l = .kron 1 true
      · subst h1; exact p1AVal_gBlocks_kron1_zero R cp true (fun hd ↦ by rcases m with _ | _ <;> [cases hd.down; rfl]) x
      · exact p1AVal_gCoreP_zero_of_label R cp l hl0
          ⟨fun isX h ↦ by cases isX <;> contradiction, fun isX h ↦ by cases isX <;> contradiction,
           fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
           fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
           fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl⟩ x
  have hA_yP : ∀ (r : Fin (m + 1)), p1AVal f (yP R) (pTgtVec R (m + 2) r) =
      if r.1 = 0 then pSrcVec R (n + 3) ⟨s, by dsimp [KronKind.pKind, KronKind.dimSrc]; omega⟩ else 0 := fun r ↦ by
    funext w; by_cases hw : w = 1
    · subst hw
      have hv : ∀ v : Fin (n + 1), pSrcEval R (n + 3) (p1AVal f (yP R) (pTgtVec R (m + 2) r)) v =
          if r.1 = 0 ∧ v.1 = s then 1 else 0 := fun v ↦ by
        rw [show yP R = pA R (.kron 0 false) rfl from rfl, pSrcEval_aVal_kron0]
        dsimp [cp, pB]
      refine Prod.ext (funext fun t ↦ t.elim0) (funext fun v ↦ ?_)
      rw [show (p1AVal f (yP R) (pTgtVec R (m + 2) r) 1).2 v = pSrcEval R (n + 3) (p1AVal f (yP R) (pTgtVec R (m + 2) r)) v from rfl, hv v]
      by_cases hr0 : r.1 = 0
      · rw [if_t hr0, pSrcVec, singleV_apply_self]
        dsimp [kronPairVec, KronKind.pKind]; simp [Pi.single_apply, Fin.ext_iff, hr0]
      · rw [if_f hr0, if_f (fun h ↦ hr0 h.1)]; rfl
    · rw [show (if r.1 = 0 then pSrcVec R (n + 3) ⟨s, by dsimp [KronKind.pKind, KronKind.dimSrc]; omega⟩ else 0) w = 0 by split_ifs <;> [exact singleV_apply_ne R _ hw _; rfl]]
      exact p1AVal_gBlocksToP1Var_ne_src R _ (.kron 0 false) rfl rfl _ hw
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine Prod.ext (funext fun h ↦ by exfalso; have := h.down; dsimp [KronKind.pKind, KronKind.deg] at *; omega)
      (funext fun h ↦ by exfalso; have := h.down; dsimp [KronKind.pKind, KronKind.deg] at *; omega)
  · rcases m with _ | mi
    · refine Prod.ext (funext fun h ↦ by exfalso; have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega)
        (funext fun _ ↦ Prod.ext (funext fun u ↦ u.elim0) (funext fun u ↦ u.elim0))
    · refine Prod.ext (funext fun h ↦ by exfalso; have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega)
        (funext fun h ↦ by exfalso; have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega)
  · rw [splitGABlock_δ_eq]
    rcases m with _ | mi
    · refine Prod.ext (Prod.ext (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ rfl) (funext fun h ↦ funext fun _ ↦ funext fun u ↦ u.elim0))
        (Prod.ext (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ rfl) (funext fun h ↦ funext fun _ ↦ funext fun u ↦ u.elim0))
    · refine Prod.ext (Prod.ext (funext fun h ↦ by exfalso; have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega)
          (funext fun h ↦ by exfalso; have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega))
        (Prod.ext (funext fun h ↦ by exfalso; have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega)
          (funext fun h ↦ by exfalso; have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega))
  · -- `h1` is empty in deg 2; `h0` cancels `rB` against `yP`!
    refine Prod.ext (funext fun h ↦ by exfalso; have := h.down; dsimp [KronKind.pKind, KronKind.pPrimeKind, KronKind.deg] at *; omega)
      (funext fun h ↦ funext fun u ↦ funext fun v ↦ ?_)
    rw [gCorePComplex_d_eq, gBlocks_d_hP0 R _ h u v, p1AVal_d_pA R f .h0 rfl (pTgtVec_mem R (m + 2) u)]
    have hVj : ppSrcEval R (n + 3) ((graphRaw R (n + 3)).labelEnd .h0 (p1VVal f (pTgtVec R (m + 2) u))) v = 0 :=
      ppSrcEval_labelEnd_h0 R (n + 3) _ v
    have hyp_term : ppSrcEval R (n + 3) (p1AVal f (yP R * ah1 R * xR R) (pTgtVec R (m + 2) u)) v =
        if u.1 = 0 ∧ v.1 = s then 1 else 0 := by
      rw [p1AVal_mul_rz R f _ _ (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)),
        p1AVal_mul_rz R f _ _ (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)),
        hA_yP u]
      by_cases hu0 : u.1 = 0
      · rw [if_t hu0, act_pA, act_pA, (ppSrcEval_labelEnd_kron1 R (n + 3) _ v).1]
        have hh1 : ppTgtEval R (n + 3) ((graphRaw R (n + 3)).labelEnd .h1 (pSrcVec R (n + 3) ⟨s, by dsimp [KronKind.pKind, KronKind.dimSrc]; omega⟩)) =
            Pi.single ⟨s, by dsimp [KronKind.pPrimeKind, KronKind.dimTgt]; omega⟩ 1 := by
          funext w; rw [ppTgtEval_labelEnd_h1]; dsimp [pSrcEval, pSrcVec, kronPairVec, kronPairEval, KronKind.pKind]
          rw [singleV_apply_self]
        rw [hh1]; dsimp [KronKind.xAct, dualMulX]; simp [Pi.single_apply, Fin.ext_iff, hu0]
      · rw [if_f hu0, if_f (fun hc ↦ hu0 hc.1), map_zero, map_zero, ppSrcEval_zero]
    rcases m with _ | mi
    · fin_cases u
      have hVi : ppSrcEval R (n + 3) (p1VVal f ((graphRaw R 2).labelEnd .h0 (pTgtVec R 2 0))) v =
          if v.1 = s then -1 else 0 := by
        rw [labelEnd_h0_pTgt, ppSrcEval_vVal_ppSrc]; rfl
      have hyR0 : ∀ x, p1AVal f (yR R) x = 0 := fun x ↦
        p1AVal_gBlocks_kron1_zero R cp false (fun hd ↦ by cases hd.down) x
      have hxp_term : p1AVal f (xP R * ah1 R * yR R) (pTgtVec R 2 0) = 0 :=
        p1AVal_mul_zb R f _ _ (fun z ↦ p1AVal_mul_zb R f _ _ (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)) (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)) z) hyR0 _
      dsimp only [p1LabelBoundary]; rw [p1AVal_sub_path]
      rw [show p1AVal f (xP R * ah1 R * yR R) (pTgtVec R (0 + 2) ⟨0, by decide⟩) = 0 from hxp_term, sub_zero]
      change ppSrcEval R (n + 3) (p1VVal f ((graphRaw R (0 + 2)).labelEnd .h0 (pTgtVec R (0 + 2) ⟨0, by decide⟩))) v = _ at hVi
      change ppSrcEval R (n + 3) _ v = (0 : R)
      rw [gradedSign_smul_eq, Int.negOnePow_one, Units.neg_smul, one_smul, ppSrcEval_neg]
      simp only [Units.neg_smul, one_smul, ppSrcEval_add, ppSrcEval_sub, ppSrcEval_neg, hVj, hVi, hyp_term, true_and]
      split_ifs <;> first | tauto | ring
    · have hVi : p1VVal f ((graphRaw R (mi + 3)).labelEnd .h0 (pTgtVec R (mi + 3) u)) = 0 := by
        rw [labelEnd_h0_pTgt, map_zero]
      have hxp_term : ppSrcEval R (n + 3) (p1AVal f (xP R * ah1 R * yR R) (pTgtVec R (mi + 3) u)) v =
          if u.1 = 0 ∧ v.1 = s then 1 else 0 := by
        rw [p1AVal_mul_lz R f _ _ (fun z ↦ p1AVal_mul_zb R f _ _ (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)) (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)) z)]
        have hact : ((graphRaw R (mi + 3)).action false (xP R * ah1 R)).unop (pTgtVec R (mi + 3) u) =
            if hu : u.1 < mi + 1 then ppTgtVec R (mi + 3) ⟨u.1, hu⟩ else 0 := by
          rw [act_mul, act_pA, act_pA, (labelEnd_kron0_pTgt R (mi + 3) u).1]; dsimp only
          by_cases hu : u.1 < mi + 1
          · rw [dif_t hu, dif_t hu, labelEnd_h1_pSrc]
          · rw [dif_f hu, dif_f hu, map_zero]
        rw [hact]; by_cases hu : u.1 < mi + 1
        · rw [dif_t hu, show yR R = pA R (.kron 1 false) rfl from rfl, ppSrcEval_aVal_kron1_pp]
          dsimp [cp, rB, succ2RB]
        · rw [dif_f hu, map_zero, ppSrcEval_zero, if_f (by omega)]
      dsimp only [p1LabelBoundary]; rw [p1AVal_sub_path]
      change ppSrcEval R (n + 3) _ v = (0 : R)
      rw [gradedSign_smul_eq, Int.negOnePow_one, Units.neg_smul, one_smul, ppSrcEval_neg]
      simp only [show (KronKind.pKind (mi + 1 + 2)).deg = 1 from rfl, Int.negOnePow_one, Units.neg_smul, one_smul,
        ppSrcEval_add, ppSrcEval_sub, ppSrcEval_neg, hVj, hVi, ppSrcEval_zero, hyp_term, hxp_term]; ring
  · -- Layer-F twist via `fSDR_p_succ2` + `w0SDR_p_δ_succ2_ge3`!
    intro d
    have hw_eval : ∀ (t : Fin (2 * (n + 3) + 5)) (r : Fin (m + 1)),
        (w0SDR R (m + 2) (n + 3)).p 2
          ((layerFSplitEquiv R (m + 2) (n + 3) 2 ((splitRest R (m + 2) (n + 3)).δ 1 (gCorePRest R (m + 2) (n + 3) cp))).2.1)
          ⟨rfl⟩ t r =
          if r.1 = 0 then (if t.1 = 2 * k then 1 else 0) - (if t.1 = n + 3 + k then 1 else 0) else 0 := fun t r ↦ by
      rw [w0SDR_p_δ_succ2_ge3 R]; simp only [restToP1Var_gCorePRest]
      let p0 := pSrcVec0 R (m + 2) r
      have hp0_mem : p0 ∈ (graphRaw R (m + 2)).degSub 1 := pTgtVec_mem R (m + 2) r
      have hv_p0 : p1VVal f p0 = 0 := by
        funext w; by_cases hw : w = 0
        · subst hw; refine Prod.ext (funext fun x ↦ x.elim0) (funext fun v ↦ ?_)
          have hv := pTgtEval_vVal_pTgt R ((0, 0), (0, cp)) r v
          rw [dif_f (by dsimp [KronKind.pKind, KronKind.deg]; omega)] at hv; exact hv
        · unfold f gBlocksToP1Var gNoTToP1Var; dsimp only [p0]
          rw [p1VVal_layerGToP1Var, pSrcVec0_eq_pTgtVec, pTgtVec, singleV_apply_ne R _ hw, map_zero]; rfl
      have hs6_z : ∀ q : Fin 5, (p1AVal (p1VarD f) (pA R (.rel6S q) rfl) p0 5).1 0 = 0 := fun q ↦ by
        rw [p1AVal_d_pA R f (.rel6S q) rfl hp0_mem, hv_p0, map_zero,
          graphRaw_labelEnd_eq_zero R (m + 2) (.rel6S q) (fun h ↦ by dsimp [P1Label.deg] at h; omega) (fun h ↦ by dsimp [P1Label.deg] at h; omega),
          LinearMap.zero_apply, map_zero, sub_self, zero_add]
        have hyP_ar6 : ∀ c : Fin 3, p1AVal f (yP R * ar6 R c) p0 = 0 := fun c ↦ by
          rw [p1AVal_mul_rz R f _ _ (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)), act_pA,
            graphRaw_labelEnd_eq_zero R (n + 3) (.rel6 c) (fun h ↦ by dsimp [P1Label.deg] at h; omega) (fun _ ↦ rfl), LinearMap.zero_apply]
        have hi_z : ∀ (l : P1Label) (hl0 : l.isPin = false), (l = .iotaRY ∨ l = .iotaRX ∨ l = .iotaR0) →
            ∀ c : Fin 3, p1AVal f (pA R l hl0 * (aa R c - av R c) * at_ R) p0 = 0 := fun l hl0 hl c ↦
          p1AVal_mul_zb R f _ _ (fun y ↦ p1AVal_mul_zb R f _ _ (hA_other l hl0 (by rcases hl with rfl | rfl | rfl <;> decide) (by rcases hl with rfl | rfl | rfl <;> decide))
            (fun z ↦ by rw [p1AVal_sub_path, hA_other _ rfl (by intro h; cases h) (by intro h; cases h), hA_other _ rfl (by intro h; cases h) (by intro h; cases h), sub_self]) y)
            (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)) _
        have hi0_z : ∀ (l : P1Label) (hl0 : l.isPin = false), (l = .iota00 ∨ l = .iota01) →
            ∀ c : Fin 4, p1AVal f (pA R l hl0 * (aaR R c - avR R c) * at_ R) p0 = 0 := fun l hl0 hl c ↦
          p1AVal_mul_zb R f _ _ (fun y ↦ p1AVal_mul_zb R f _ _ (hA_other l hl0 (by rcases hl with rfl | rfl <;> decide) (by rcases hl with rfl | rfl <;> decide))
            (fun z ↦ by rw [p1AVal_sub_path, hA_other _ rfl (by intro h; cases h) (by intro h; cases h), hA_other _ rfl (by intro h; cases h) (by intro h; cases h), sub_self]) y)
            (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)) _
        have hspa_z : ∀ (p : pathAlgebra R (P1V false)), (p = spa0 R ∨ p = spa1 R) →
            p1AVal f (p * ag R) p0 = 0 := by
          rintro p (rfl | rfl)
          · exact p1AVal_mul_zb R f _ _ (fun z ↦ by
              dsimp only [spa0]; rw [p1AVal_add_path,
                p1AVal_mul_zb R f _ _ (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)) (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)),
                p1AVal_mul_zb R f _ _ (fun w ↦ p1AVal_mul_zb R f _ _ (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)) (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)) w) (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)),
                add_zero]) (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)) _
          · exact p1AVal_mul_zb R f _ _ (fun z ↦ by
              dsimp only [spa1]; rw [p1AVal_add_path, p1AVal_neg_path,
                p1AVal_mul_zb R f _ _ (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)) (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)),
                p1AVal_mul_zb R f _ _ (fun w ↦ p1AVal_mul_zb R f _ _ (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)) (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)) w) (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)),
                neg_zero, add_zero]) (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)) _
        have hspa2_z : p1AVal f (spa2 R * ag R) p0 = 0 := by
          rw [p1AVal_mul_rz R f _ _ (hA_other _ rfl (by intro h; cases h) (by intro h; cases h))]
          dsimp only [spa2]; rw [p1AVal_add_path, p1AVal_add_path, p1AVal_neg_path,
            p1AVal_mul_zb R f _ _ (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)) (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)),
            p1AVal_mul_zb R f _ _ (fun w ↦ p1AVal_mul_zb R f _ _ (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)) (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)) w) (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)),
            p1AVal_mul_rz R f _ _ (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)),
            p1AVal_mul_rz R f _ _ (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)),
            act_pA, act_pA, graphRaw_labelEnd_eq_zero R (n + 3) (.abvR 0 3) (fun h ↦ by dsimp [P1Label.deg] at h; omega) (fun _ ↦ rfl)]
          simp
        have hMR_z : ∀ b : Bool, p1AVal f (aMR R b * ag R) p0 = 0 := fun b ↦
          p1AVal_mul_zb R f _ _ (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)) (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)) _
        have hxP_ar6 : ∀ c : Fin 3, p1AVal f (xP R * ar6 R c) p0 = 0 := fun c ↦
          p1AVal_mul_zb R f _ _ (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)) (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)) _
        have hbd : p1AVal f (p1LabelBoundary (withPin := false) R (.rel6S q)) p0 = 0 := by
          fin_cases q
          · dsimp only [p1LabelBoundary]; simp only [p1AVal_sub_path, p1AVal_add_path, p1AVal_neg_path, hyP_ar6, hi_z .iotaRY rfl (Or.inl rfl), hi0_z .iota00 rfl (Or.inl rfl), hspa_z _ (Or.inl rfl)]; abel
          · dsimp only [p1LabelBoundary]; simp only [p1AVal_sub_path, p1AVal_add_path, p1AVal_neg_path, hyP_ar6, hi_z .iotaRY rfl (Or.inl rfl), hi_z .iotaR0 rfl (Or.inr (Or.inr rfl)), hi0_z .iota00 rfl (Or.inl rfl), hi0_z .iota01 rfl (Or.inr rfl), hMR_z]; abel
          · dsimp only [p1LabelBoundary]; simp only [p1AVal_sub_path, p1AVal_add_path, p1AVal_neg_path, hxP_ar6, hi_z .iotaRX rfl (Or.inr (Or.inl rfl)), hi_z .iotaR0 rfl (Or.inr (Or.inr rfl)), hi0_z .iota00 rfl (Or.inl rfl), hi0_z .iota01 rfl (Or.inr rfl), hMR_z]; abel
          · dsimp only [p1LabelBoundary]; simp only [p1AVal_sub_path, p1AVal_add_path, p1AVal_neg_path, hxP_ar6, hi_z .iotaRX rfl (Or.inr (Or.inl rfl)), hi0_z .iota01 rfl (Or.inr rfl), hspa2_z]; abel
          · dsimp only [p1LabelBoundary]; simp only [p1AVal_sub_path, p1AVal_add_path, p1AVal_neg_path, hxP_ar6, hyP_ar6, hi_z .iotaRX rfl (Or.inr (Or.inl rfl)), hi_z .iotaRY rfl (Or.inl rfl), hi_z .iotaR0 rfl (Or.inr (Or.inr rfl)), hi0_z .iota00 rfl (Or.inl rfl), hi0_z .iota01 rfl (Or.inr rfl), hspa_z _ (Or.inr rfl)]; abel
        rw [hbd, smul_zero, smul_zero]; rfl
      have hsT_z : ∀ u : Fin (n + 7), (p1AVal (p1VarD f) (pA R (.rel7S true) rfl) p0 7).1 u = 0 := fun u ↦ by
        rw [p1AVal_d_pA R f (.rel7S true) rfl hp0_mem, hv_p0, map_zero,
          graphRaw_labelEnd_eq_zero R (m + 2) (.rel7S true) (fun h ↦ by dsimp [P1Label.deg] at h; omega) (fun h ↦ by dsimp [P1Label.deg] at h; omega),
          LinearMap.zero_apply, map_zero, sub_self, zero_add]
        have hspb2_z : p1AVal f (spb2 R * ag R * aq1 R 2 * yQ R) p0 = 0 := by
          rw [p1AVal_mul_rz R f _ _ (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)),
            p1AVal_mul_rz R f _ _ (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)),
            p1AVal_mul_rz R f _ _ (hA_other _ rfl (by intro h; cases h) (by intro h; cases h))]
          dsimp only [spb2]; rw [p1AVal_add_path, p1AVal_add_path, p1AVal_neg_path,
            p1AVal_mul_zb R f _ _ (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)) (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)),
            p1AVal_mul_zb R f _ _ (fun w ↦ p1AVal_mul_zb R f _ _ (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)) (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)) w) (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)),
            p1AVal_mul_rz R f _ _ (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)),
            p1AVal_mul_rz R f _ _ (hA_other _ rfl (by intro h; cases h) (by intro h; cases h))]
          -- `ag * aq1 2 * yQ` vanishes? No, `bR 3` is `-(v m)`, wait: check `p1AVal f yP p0 = [r=0] pSrcVec s`
          -- `h1` sends `pSrcVec s` to `ppTgtVec s` (deg 1), `bR 3` sends `ppTgtVec s` to `-(if s = n then eVec else 0) = 0` since `s < n`!
          dsimp only [p0]; rw [pSrcVec0_eq_pTgtVec, hA_yP r]
          by_cases hr0 : r.1 = 0
          · rw [if_t hr0]; simp only [act_pA]
            have hbR : (graphRaw R (n + 3)).labelEnd (.abvR 1 3) ((graphRaw R (n + 3)).labelEnd .h1 (pSrcVec R (n + 3) ⟨s, by dsimp [KronKind.pKind, KronKind.dimSrc]; omega⟩)) = 0 := by
              rw [labelEnd_h1_pSrc]; funext w; by_cases hw : w = 4
              · subst hw; rw [(graphRaw R (n + 3)).labelEnd_apply_self]
                dsimp [ppTgtVec, graphRaw, graphAct10, mkLM, leftSumPair, kronPairVec, KronKind.pPrimeKind]
                rw [singleV_apply_self]; refine Prod.ext (funext fun x ↦ ?_) (funext fun x ↦ x.elim0)
                simp [Pi.single_apply, Fin.ext_iff, show n ≠ s by omega]
              · exact (graphRaw R (n + 3)).labelEnd_apply_ne hw _
            rw [hbR]; simp
          · rw [if_f hr0]; simp
        dsimp only [p1LabelBoundary, pb0]
        simp only [p1AVal_sub_path, p1AVal_add_path, p1AVal_neg_path]
        rw [p1AVal_mul_zb R f _ _ (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)) (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)),
          p1AVal_mul_zb R f _ _ (fun y ↦ p1AVal_mul_zb R f _ _ (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)) (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)) y) (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)),
          p1AVal_mul_zb R f _ _ (fun y ↦ p1AVal_mul_zb R f _ _ (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)) (p1AVal_dot3_z R f _ _ _ (fun _ ↦ hA_other _ rfl (by intro h; cases h) (by intro h; cases h)) (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)) (fun _ ↦ hA_other _ rfl (by intro h; cases h) (by intro h; cases h))) y) (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)),
          p1AVal_mul_zb R f _ _ (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)) (p1AVal_tele3_z R f _ _ _ _ _ (fun _ ↦ hA_other _ rfl (by intro h; cases h) (by intro h; cases h)) (fun _ ↦ hA_other _ rfl (by intro h; cases h) (by intro h; cases h)) (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)) (fun _ ↦ hA_other _ rfl (by intro h; cases h) (by intro h; cases h)) (fun _ ↦ hA_other _ rfl (by intro h; cases h) (by intro h; cases h)) (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)) (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)) (hA_other _ rfl (by intro h; cases h) (by intro h; cases h))),
          p1AVal_mul_zb R f _ _ (fun y ↦ p1AVal_mul_zb R f _ _ (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)) (p1AVal_dot3_z R f _ _ _ (fun _ ↦ hA_other _ rfl (by intro h; cases h) (by intro h; cases h)) (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)) (fun _ ↦ hA_other _ rfl (by intro h; cases h) (by intro h; cases h))) y) (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)),
          p1AVal_mul_zb R f _ _ (fun y ↦ p1AVal_mul_zb R f _ _ (fun z ↦ p1AVal_mul_zb R f _ _ (hA_other _ rfl (by intro h; cases h) (by intro h; cases h))
            (fun w ↦ p1AVal_mul_zb R f _ _ (fun v ↦ p1AVal_mul_zb R f _ _ (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)) (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)) v) (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)) w) z)
            (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)) y) (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)),
          p1AVal_mul_zb R f _ _ (fun y ↦ p1AVal_mul_zb R f _ _ (fun z ↦ p1AVal_mul_zb R f _ _ (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)) (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)) z) (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)) y) (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)),
          hspb2_z]
        simp
      have hsF_val : ∀ u : Fin (n + 7), (p1AVal (p1VarD f) (pA R (.rel7S false) rfl) p0 7).1 u =
          if r.1 = 0 ∧ u.1 ≤ n + 5 ∧ u.1 = 2 * k then -1 else 0 := fun u ↦ by
        rw [p1AVal_d_pA R f (.rel7S false) rfl hp0_mem, hv_p0, map_zero,
          graphRaw_labelEnd_eq_zero R (m + 2) (.rel7S false) (fun h ↦ by dsimp [P1Label.deg] at h; omega) (fun h ↦ by dsimp [P1Label.deg] at h; omega),
          LinearMap.zero_apply, map_zero, sub_self, zero_add]
        have hyP_pb1 : p1AVal f (yP R * pb1 R * ag R * aq1R R 1) p0 = 0 := by
          rw [p1AVal_mul_rz R f _ _ (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)),
            p1AVal_mul_rz R f _ _ (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)),
            p1AVal_mul_rz R f _ _ (fun y ↦ p1AVal_mul_zb R f _ _ (fun z ↦ p1AVal_mul_zb R f _ _ (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)) (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)) z) (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)) y),
            act_pA, graphRaw_labelEnd_eq_zero R (n + 3) (.qR 1 1) (fun h ↦ by dsimp [P1Label.deg] at h; omega) (fun _ ↦ rfl), LinearMap.zero_apply]
        have hyP_r71 : (p1AVal f (yP R * ar7_1 R * xQ R) p0 7).1 u =
            if r.1 = 0 ∧ u.1 ≤ n + 5 ∧ u.1 = 2 * k then 1 else 0 := by
          rw [p1AVal_mul_rz R f _ _ (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)),
            p1AVal_mul_rz R f _ _ (hA_other _ rfl (by intro h; cases h) (by intro h; cases h))]
          dsimp only [p0]; rw [pSrcVec0_eq_pTgtVec, hA_yP r]
          by_cases hr0 : r.1 = 0
          · rw [if_t hr0, act_pA, act_pA, (graphRaw R (n + 3)).labelEnd_apply_self]
            dsimp only [P1Label.deg, P1Label.tgt, graphRaw, graphAct00, polyMulX, LinearMap.coe_mk, AddHom.coe_mk]
            rw [dif_t rfl]; dsimp only
            by_cases hu : u.1 < n + 6
            · rw [dif_t hu, (graphRaw R (n + 3)).labelEnd_apply_self]
              dsimp only [P1Label.deg, show (-1 : ℤ) ≠ 0 by decide, ↓reduceDIte, graphRaw, graphAct10, mkLM, LinearMap.coe_mk, AddHom.coe_mk]
              rw [pSrcVec, singleV_apply_self, dif_f (by decide : ¬ ((-1 : ℤ) = 0)), dif_t rfl]; dsimp only
              by_cases h4 : 4 ≤ u.1 ∧ u.1 ≤ n + 5 ∧ u.1 % 2 = 0
              · rw [dif_t h4]; dsimp [kronPairVec, KronKind.pKind]
                simp [Pi.single_apply, Fin.ext_iff, hr0, show u.1 ≤ n + 5 by omega,
                  show ((2 * (n + 3) - 2 - u.1) / 2 = s) ↔ u.1 = 2 * k by omega]
              · rw [dif_f h4, if_f (by omega)]
            · rw [dif_f hu, if_f (by omega)]
          · rw [if_f hr0, if_f (fun hc ↦ hr0 hc.1), map_zero, map_zero]; rfl
        have hspb01_z : ∀ (p : pathAlgebra R (P1V false)), (p = spb0 R ∨ p = spb1 R) →
            ∀ x, p1AVal f p x = 0 := by
          rintro p (rfl | rfl) x
          · dsimp only [spb0]; rw [p1AVal_add_path,
              p1AVal_mul_zb R f _ _ (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)) (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)),
              p1AVal_mul_zb R f _ _ (fun w ↦ p1AVal_mul_zb R f _ _ (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)) (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)) w) (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)),
              add_zero]
          · dsimp only [spb1]; rw [p1AVal_add_path, p1AVal_neg_path,
              p1AVal_mul_zb R f _ _ (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)) (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)),
              p1AVal_mul_zb R f _ _ (fun w ↦ p1AVal_mul_zb R f _ _ (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)) (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)) w) (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)),
              neg_zero, add_zero]
        have ht1 : p1AVal f (ar7_0 R * yQ R) p0 = 0 :=
          p1AVal_mul_zb R f (ar7_0 R) (yQ R) (hA_other .rel7_0 rfl (by intro h; cases h) (by intro h; cases h)) (hA_other (.kron 2 false) rfl (by intro h; cases h) (by intro h; cases h)) p0
        have ht2 : p1AVal f (aiota00 R * tele3 R (ab R) (abR R) (at_ R) (aq0 R) (aq0R R)) p0 = 0 :=
          p1AVal_mul_zb R f _ _ (hA_other .iota00 rfl (by intro h; cases h) (by intro h; cases h))
            (p1AVal_tele3_z R f _ _ _ _ _ (fun _ ↦ hA_other _ rfl (by intro h; cases h) (by intro h; cases h)) (fun _ ↦ hA_other _ rfl (by intro h; cases h) (by intro h; cases h)) (hA_other .t rfl (by intro h; cases h) (by intro h; cases h)) (fun _ ↦ hA_other _ rfl (by intro h; cases h) (by intro h; cases h)) (fun _ ↦ hA_other _ rfl (by intro h; cases h) (by intro h; cases h)) (hA_other (.kron 1 true) rfl (by intro h; cases h) (by intro h; cases h)) (hA_other (.kron 2 true) rfl (by intro h; cases h) (by intro h; cases h)) (hA_other (.kron 2 false) rfl (by intro h; cases h) (by intro h; cases h))) p0
        have ht3 : p1AVal f (aiotaRY R * dot3 R (ab R) (at_ R) (aq0 R) * xQ R) p0 = 0 :=
          p1AVal_mul_zb R f _ _ (fun y ↦ p1AVal_mul_zb R f _ _ (hA_other .iotaRY rfl (by intro h; cases h) (by intro h; cases h))
            (p1AVal_dot3_z R f _ _ _ (fun _ ↦ hA_other _ rfl (by intro h; cases h) (by intro h; cases h)) (hA_other .t rfl (by intro h; cases h) (by intro h; cases h)) (fun _ ↦ hA_other _ rfl (by intro h; cases h) (by intro h; cases h))) y)
            (hA_other (.kron 2 true) rfl (by intro h; cases h) (by intro h; cases h)) p0
        have ht4 : p1AVal f (spb1 R * ag R * aq1 R 1 * yQ R) p0 = 0 :=
          p1AVal_mul_zb R f _ _ (fun y ↦ p1AVal_mul_zb R f _ _ (fun z ↦ p1AVal_mul_zb R f _ _ (hspb01_z _ (Or.inr rfl)) (hA_other .g rfl (by intro h; cases h) (by intro h; cases h)) z) (hA_other (.q 1 1) rfl (by intro h; cases h) (by intro h; cases h)) y) (hA_other (.kron 2 false) rfl (by intro h; cases h) (by intro h; cases h)) p0
        have ht5 : p1AVal f (spb0 R * ag R * aq1 R 0 * xQ R) p0 = 0 :=
          p1AVal_mul_zb R f _ _ (fun y ↦ p1AVal_mul_zb R f _ _ (fun z ↦ p1AVal_mul_zb R f _ _ (hspb01_z _ (Or.inl rfl)) (hA_other .g rfl (by intro h; cases h) (by intro h; cases h)) z) (hA_other (.q 1 0) rfl (by intro h; cases h) (by intro h; cases h)) y) (hA_other (.kron 2 true) rfl (by intro h; cases h) (by intro h; cases h)) p0
        have ht6 : p1AVal f (aNR R false * ag R * aq1 R 1 * xQ R) p0 = 0 :=
          p1AVal_mul_zb R f _ _ (fun y ↦ p1AVal_mul_zb R f _ _ (fun z ↦ p1AVal_mul_zb R f _ _ (hA_other (.mnR 1 false) rfl (by intro h; cases h) (by intro h; cases h)) (hA_other .g rfl (by intro h; cases h) (by intro h; cases h)) z) (hA_other (.q 1 1) rfl (by intro h; cases h) (by intro h; cases h)) y) (hA_other (.kron 2 true) rfl (by intro h; cases h) (by intro h; cases h)) p0
        dsimp only [p1LabelBoundary]
        simp only [p1AVal_sub_path, p1AVal_add_path, p1AVal_neg_path]
        rw [ht1, ht2, ht3, ht4, hyP_pb1, ht5, ht6]
        simp only [gradedSign_smul_eq, Int.negOnePow_one, Units.neg_smul, one_smul,
          neg_zero, zero_add, add_zero, sub_zero, zero_sub, neg_neg, Pi.neg_apply, Prod.fst_neg, hyP_r71]
        split_ifs <;> simp
      have hrX_z : ∀ w : Fin n, (p1AVal (p1VarD f) (aiotaRX R) p0 3).2 w = 0 := fun w ↦ by
        rw [p1AVal_d_pA R f .iotaRX rfl hp0_mem, hv_p0, map_zero,
          graphRaw_labelEnd_eq_zero R (m + 2) .iotaRX (fun h ↦ by dsimp [P1Label.deg] at h; omega) (fun _ ↦ rfl),
          LinearMap.zero_apply, map_zero, sub_self, zero_add]
        dsimp only [p1LabelBoundary]
        rw [p1AVal_sub_path,
          p1AVal_mul_zb R f _ _ (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)) (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)),
          p1AVal_mul_zb R f _ _ (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)) (hA_other _ rfl (by intro h; cases h) (by intro h; cases h))]
        simp
      have hr0_z : ∀ w : Fin n, (p1AVal (p1VarD f) (aiotaR0 R) p0 3).2 w = 0 := fun w ↦ by
        rw [p1AVal_d_pA R f .iotaR0 rfl hp0_mem, hv_p0, map_zero, zero_sub]
        rcases m with _ | mi
        · fin_cases r
          have hv : (p1VVal f ((graphRaw R 2).labelEnd .iotaR0 (pSrcVec0 R 2 0)) 3).2 w = 0 := by
            have hact : (graphRaw R 2).labelEnd .iotaR0 (pSrcVec0 R 2 0) = oSrcVec R 2 0 := by
              funext x; by_cases hx : x = 3
              · subst hx; rw [(graphRaw R 2).labelEnd_apply_self]
                dsimp [pSrcVec0, oSrcVec, graphRaw, graphAct10, mkLM]; rw [singleV_apply_self, singleV_apply_self]
                refine Prod.ext (funext fun q ↦ ?_) (funext fun q ↦ q.elim0)
                fin_cases q <;> simp [rightSumPair, finSplitEquiv, r1Dim0_3, Pi.single_apply]
              · rw [(graphRaw R 2).labelEnd_apply_ne hx, oSrcVec, singleV_apply_ne R _ hx]
            rw [hact]; have := ppSrcEval_vVal_oSrc R (i := 2) (j := n + 3) ((0, 0), (0, cp)) 0 w; split_ifs at this <;> exact this
          have hyR0 : ∀ x, p1AVal f (yR R) x = 0 := fun x ↦
            p1AVal_gBlocks_kron1_zero R cp false (fun hd ↦ by cases hd.down) x
          dsimp only [p1LabelBoundary]; rw [p1AVal_sub_path,
            p1AVal_mul_zb R f _ _ (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)) (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)),
            p1AVal_mul_zb R f _ _ (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)) hyR0, sub_self, smul_zero, add_zero,
            gradedSign_smul_eq, Int.negOnePow_one, Units.neg_smul, one_smul, neg_neg]
          exact hv
        · have hVi : (p1VVal f ((graphRaw R (mi + 3)).labelEnd .iotaR0 (pSrcVec0 R (mi + 3) r)) 3).2 w = 0 := by
            rw [labelEnd_iotaR0_ge3]; by_cases hr0 : r.1 = 0
            · rw [if_t hr0]; have := ppSrcEval_vVal_oSrc R (i := mi + 3) (j := n + 3) ((0, 0), (0, cp)) 0 w; split_ifs at this <;> exact this
            · rw [if_f hr0, map_zero]; rfl
          dsimp only [p1LabelBoundary]; rw [p1AVal_sub_path,
            p1AVal_mul_zb R f _ _ (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)) (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)),
            zero_sub, p1AVal_mul_lz R f _ _ (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)), act_pA]
          have hi01 : (graphRaw R (mi + 3)).labelEnd .iota01 (pSrcVec0 R (mi + 3) r) =
              if h : 2 * r.1 + 1 < mi + 1 then ppTgtVec R (mi + 3) ⟨2 * r.1 + 1, h⟩ else 0 := by
            funext x; by_cases hx : x = 2
            · subst hx; rw [(graphRaw R (mi + 3)).labelEnd_apply_self]
              dsimp [pSrcVec0, graphRaw, graphAct11, mkLM]; rw [singleV_apply_self]
              by_cases h : 2 * r.1 + 1 < mi + 1
              · rw [dif_t h, ppTgtVec, singleV_apply_self]
                refine Prod.ext (funext fun q ↦ by simp [leftSumPair, finSplitEquiv, r1Dim0_2]) (funext fun q ↦ ?_)
                dsimp [leftSumPair, kronPairVec, KronKind.pPrimeKind]; simp only [Pi.single_apply, Fin.ext_iff]
                by_cases hq : q.1 = 2 * r.1 + 1
                · rw [if_t (by omega), if_t (by omega), if_t hq]
                · rw [if_f hq]; split_ifs <;> first | omega | rfl
              · rw [dif_f h]; refine Prod.ext (funext fun q ↦ rfl) (funext fun q ↦ ?_)
                have : q.1 < mi + 1 := q.2; simp only [Pi.single_apply, Fin.ext_iff]; split_ifs <;> first | omega | rfl
            · rw [(graphRaw R (mi + 3)).labelEnd_apply_ne hx]; split_ifs <;> [exact (singleV_apply_ne R _ hx _).symm; rfl]
          have hy_z : (p1AVal f (yR R) ((graphRaw R (mi + 3)).labelEnd .iota01 (pSrcVec0 R (mi + 3) r)) 3).2 w = 0 := by
            rw [hi01]; by_cases h : 2 * r.1 + 1 < mi + 1
            · rw [dif_t h]
              have hy := ppSrcEval_aVal_kron1_pp R ((0, 0), (0, cp)) false ⟨2 * r.1 + 1, h⟩ w
              exact hy.trans (by simp [cp, rB])
            · rw [dif_f h, map_zero]; rfl
          dsimp only [p0]
          simp only [gradedSign_smul_eq, Int.negOnePow_one, Units.neg_smul, one_smul,
            Pi.neg_apply, Prod.snd_neg, Pi.add_apply, Prod.snd_add, hVi, hy_z]; ring
      have hrY_val : ∀ w : Fin n, (p1AVal (p1VarD f) (aiotaRY R) p0 3).2 w =
          if r.1 = 0 then (if w.1 = s then 1 else 0) - (if w.1 = 2 * s + 1 then 1 else 0) else 0 := fun w ↦ by
        rw [p1AVal_d_pA R f .iotaRY rfl hp0_mem, hv_p0, map_zero, zero_sub]
        have hyP_i1 : (p1AVal f (yP R * aiota1 R) p0 3).2 w =
            if r.1 = 0 ∧ w.1 = 2 * s + 1 then 1 else 0 := by
          rw [p1AVal_mul_rz R f _ _ (hA_other _ rfl (by intro h; cases h) (by intro h; cases h))]
          dsimp only [p0]; rw [pSrcVec0_eq_pTgtVec, hA_yP r]
          by_cases hr0 : r.1 = 0
          · rw [if_t hr0, act_pA, (graphRaw R (n + 3)).labelEnd_apply_self]
            dsimp only [P1Label.deg, ↓reduceDIte, graphRaw, graphAct11, mkLM, LinearMap.coe_mk, AddHom.coe_mk]
            rw [pSrcVec, singleV_apply_self]; dsimp [kronPairVec, KronKind.pKind]
            by_cases hm : w.1 % 2 = 1
            · rw [if_t hm]; simp [Pi.single_apply, Fin.ext_iff, hr0, show (w.1 / 2 = s) ↔ w.1 = 2 * s + 1 by omega]
            · rw [if_f hm, if_f (by omega)]
          · rw [if_f hr0, if_f (fun hc ↦ hr0 hc.1), map_zero]; rfl
        dsimp only [p1LabelBoundary]; rw [p1AVal_sub_path]
        rcases m with _ | mi
        · fin_cases r
          have hVi : (p1VVal f ((graphRaw R 2).labelEnd .iotaRY (pSrcVec0 R 2 0)) 3).2 w =
              if w.1 = s then 1 else 0 := by
            have hact : (graphRaw R 2).labelEnd .iotaRY (pSrcVec0 R 2 0) = -(ppSrcVec R 2 0) := by
              funext x; by_cases hx : x = 3
              · subst hx; rw [(graphRaw R 2).labelEnd_apply_self]
                dsimp [pSrcVec0, ppSrcVec, graphRaw, graphAct10, mkLM]; rw [singleV_apply_self]; dsimp only
                refine Prod.ext (funext fun q ↦ ?_) (funext fun q ↦ q.elim0)
                fin_cases q <;> simp [leftSumPair, finSplitEquiv, kronPairVec, r1Dim0_3, Pi.single_apply, singleV]
              · rw [(graphRaw R 2).labelEnd_apply_ne hx, Pi.neg_apply, ppSrcVec, singleV_apply_ne R _ hx, neg_zero]
            rw [hact, map_neg, Pi.neg_apply, Prod.snd_neg]
            have hv := ppSrcEval_vVal_ppSrc R (i := 2) (j := n + 3) ((0, 0), (0, cp)) 0 w
            rw [dif_t (by dsimp [KronKind.pPrimeKind, KronKind.deg])] at hv; change -(ppSrcEval R (n + 3) _ w) = _; rw [hv]; simp only [cp, rB, succ2RB]; split_ifs <;> ring
          have hyR0 : ∀ x, p1AVal f (yR R) x = 0 := fun x ↦
            p1AVal_gBlocks_kron1_zero R cp false (fun hd ↦ by cases hd.down) x
          rw [p1AVal_mul_zb R f _ _ (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)) hyR0, zero_sub]
          change ((p1VVal f ((graphRaw R (0 + 2)).labelEnd .iotaRY (pSrcVec0 R (0 + 2) ⟨0, by decide⟩)) 3).2 w) = _ at hVi
          simp only [gradedSign_smul_eq, Int.negOnePow_one, Units.neg_smul, one_smul,
            Pi.neg_apply, Prod.snd_neg, Pi.add_apply, Prod.snd_add, hyP_i1, Fin.val_zero, true_and, ↓reduceIte]
          dsimp only [p0]; rw [hVi]; ring
        · have hVi0 : (graphRaw R (mi + 3)).labelEnd .iotaRY = 0 :=
            graphRaw_labelEnd_eq_zero R (mi + 3) .iotaRY (fun h ↦ by dsimp [P1Label.deg] at h; omega) (fun _ ↦ rfl)
          rw [hVi0, LinearMap.zero_apply, map_zero, neg_zero, zero_add, p1AVal_mul_lz R f _ _ (hA_other _ rfl (by intro h; cases h) (by intro h; cases h)), act_pA]
          have hi00 : (p1AVal f (yR R) ((graphRaw R (mi + 3)).labelEnd .iota00 (pSrcVec0 R (mi + 3) r)) 3).2 w =
              if r.1 = 0 ∧ w.1 = s then 1 else 0 := by
            have hact : (graphRaw R (mi + 3)).labelEnd .iota00 (pSrcVec0 R (mi + 3) r) =
                if h : 2 * r.1 < mi + 1 then ppTgtVec R (mi + 3) ⟨2 * r.1, h⟩ else 0 := by
              funext x; by_cases hx : x = 2
              · subst hx; rw [(graphRaw R (mi + 3)).labelEnd_apply_self]
                dsimp [pSrcVec0, graphRaw, graphAct11, mkLM]; rw [singleV_apply_self]
                by_cases h : 2 * r.1 < mi + 1
                · rw [dif_t h, ppTgtVec, singleV_apply_self]
                  refine Prod.ext (funext fun q ↦ by simp [leftSumPair, finSplitEquiv, r1Dim0_2]) (funext fun q ↦ ?_)
                  dsimp [leftSumPair, kronPairVec, KronKind.pPrimeKind]; simp only [Pi.single_apply, Fin.ext_iff]
                  by_cases hq : q.1 = 2 * r.1
                  · rw [if_t (by omega), if_t (by omega), if_t hq]
                  · rw [if_f hq]; split_ifs <;> first | omega | rfl
                · rw [dif_f h]; refine Prod.ext (funext fun q ↦ rfl) (funext fun q ↦ ?_)
                  have : q.1 < mi + 1 := q.2; simp only [Pi.single_apply, Fin.ext_iff]; split_ifs <;> first | omega | rfl
              · rw [(graphRaw R (mi + 3)).labelEnd_apply_ne hx]; split_ifs <;> [exact (singleV_apply_ne R _ hx _).symm; rfl]
            rw [hact]; by_cases h : 2 * r.1 < mi + 1
            · rw [dif_t h]; have hy := ppSrcEval_aVal_kron1_pp R ((0, 0), (0, cp)) false ⟨2 * r.1, h⟩ w
              exact hy.trans (by simp [cp, rB])
            · rw [dif_f h, map_zero, if_f (by omega)]; rfl
          simp only [gradedSign_smul_eq, Int.negOnePow_one, Units.neg_smul, one_smul,
            Pi.neg_apply, Prod.snd_neg, Pi.sub_apply, Prod.snd_sub, hyP_i1]
          dsimp only [p0]; rw [hi00]; split_ifs <;> first | tauto | omega | ring
      dsimp only [f, p0] at hs6_z hsT_z hsF_val hrX_z hr0_z hrY_val
      by_cases hr0 : r.1 = 0
      · simp only [hr0, true_and, ↓reduceIte] at hsF_val hrY_val ⊢
        by_cases h1 : t.1 < n + 6
        · rw [dif_t h1, hsF_val ⟨t.1, by omega⟩]; simp only [hsT_z, dite_eq_ite, ite_self, add_zero, Fin.val_mk]
          split_ifs <;> first | omega | ring
        · rw [dif_f h1]; by_cases h2 : t.1 = n + 6
          · rw [dif_t h2, hsF_val ⟨n + 6, by omega⟩, hsT_z, dif_f (by omega : ¬ n = 0), hrY_val ⟨n - 1, by omega⟩]
            simp only [Fin.val_mk]; split_ifs <;> first | omega | ring
          · rw [dif_f h2]; by_cases h3 : t.1 < 2 * n + 7
            · rw [dif_t h3, hr0_z ⟨2 * n + 6 - t.1, by omega⟩, zero_sub]
              have hrt : (if hk1 : 2 * n + 6 - t.1 + 1 < n then (p1AVal (p1VarD (gBlocksToP1Var R (m + 2) (n + 3) 1 ((0, 0), (0, cp)))) (aiotaRX R) (pSrcVec0 R (m + 2) r) 3).2 ⟨2 * n + 6 - t.1 + 1, hk1⟩
                else (p1AVal (p1VarD (gBlocksToP1Var R (m + 2) (n + 3) 1 ((0, 0), (0, cp)))) (pA R (.rel7S true) rfl) (pSrcVec0 R (m + 2) r) 7).1 ⟨n + 6, by dsimp [graphRaw, graphDim0]; omega⟩) = 0 := by
                split_ifs <;> [exact hrX_z _; exact hsT_z _]
              rw [hrt, add_zero]
              by_cases hk0 : 2 * n + 6 - t.1 = 0
              · rw [dif_t hk0, hs6_z, neg_zero, neg_zero]; split_ifs <;> first | omega | ring
              · rw [dif_f hk0, hrY_val ⟨2 * n + 6 - t.1 - 1, by omega⟩]; simp only [Fin.val_mk]; split_ifs <;> first | omega | ring
            · rw [dif_f h3]; by_cases h4 : t.1 = 2 * n + 7
              · rw [dif_t h4, hs6_z, dif_f (by omega : ¬ n = 0), hrX_z, add_zero]; split_ifs <;> first | omega | ring
              · rw [dif_f h4]; by_cases h5 : t.1 = 2 * n + 8
                · rw [dif_t h5, hs6_z, neg_zero]; split_ifs <;> first | omega | ring
                · rw [dif_f h5]; by_cases h6 : t.1 = 2 * n + 9
                  · rw [dif_t h6, hs6_z, neg_zero]; split_ifs <;> first | omega | ring
                  · rw [dif_f h6, hs6_z, neg_zero]; split_ifs <;> first | omega | ring
      · simp only [hr0, false_and, ↓reduceIte] at hsF_val hrY_val ⊢
        by_cases h1 : t.1 < n + 6
        · rw [dif_t h1, hsF_val ⟨t.1, by omega⟩]; simp only [hsT_z, dite_eq_ite, ite_self, add_zero, sub_zero, neg_zero]
        · rw [dif_f h1]; by_cases h2 : t.1 = n + 6
          · rw [dif_t h2, hsF_val ⟨n + 6, by omega⟩, hsT_z, dif_f (by omega : ¬ n = 0), hrY_val ⟨n - 1, by omega⟩]; simp only [ite_self, add_zero, sub_zero, neg_zero, zero_sub]
          · rw [dif_f h2]; by_cases h3 : t.1 < 2 * n + 7
            · rw [dif_t h3, hr0_z]; split_ifs <;> simp only [hs6_z, hrY_val, hrX_z, hsT_z, ite_self, add_zero, sub_zero, neg_zero, zero_sub]
            · rw [dif_f h3]; by_cases h4 : t.1 = 2 * n + 7
              · rw [dif_t h4, hs6_z, dif_f (by omega : ¬ n = 0), hrX_z, add_zero]
              · rw [dif_f h4]; by_cases h5 : t.1 = 2 * n + 8
                · rw [dif_t h5, hs6_z, neg_zero]
                · rw [dif_f h5]; by_cases h6 : t.1 = 2 * n + 9
                  · rw [dif_t h6, hs6_z, neg_zero]
                  · rw [dif_f h6, hs6_z, neg_zero]
    rw [gCorePTwist, fSDR_p_succ2 R m (n + 3)]
    dsimp only [step2InjProj, LinearMap.coe_mk, AddHom.coe_mk, Fin.coe_cast]
    rw [Finset.sum_eq_single 0]
    · simp only [Fin.val_zero, mul_zero, Nat.zero_le, Nat.sub_zero, true_and]
      by_cases hd : d.1 < 2 * (n + 3) + 3 + 2
      · rw [dif_t hd, hw_eval ⟨d.1, hd⟩ 0]; simp only [Fin.val_zero, ↓reduceIte, Fin.val_mk]
      · rw [dif_f hd, if_f (by omega), if_f (by omega), sub_self]
    · intro r _ hr
      by_cases hrg : 2 * r.1 ≤ d.1 ∧ d.1 - 2 * r.1 < 2 * (n + 3) + 3 + 2
      · rw [dif_t hrg, hw_eval _ r, if_f (fun hc ↦ hr (Fin.ext (by simpa using hc)))]
      · rw [dif_f hrg]
    · intro ha; exact absurd (Finset.mem_univ 0) ha

set_option maxHeartbeats 800000 in
/-- **Regime 4d & 4e**: `i = m + 2, j = n + 3` (`m + 2 < k < n + 3`). -/
private theorem twist_F_cocycleC_regime4_succ2_ge3 (m n : ℕ) (k : Fin (m + 2 + (n + 3) + 1))
    (hik : m + 2 < k.1) (hkj : k.1 < n + 3) :
    (fSDR R (m + 2) (n + 3)).p 2 ((splitRest R (m + 2) (n + 3)).δ 1
      ((restSDR R (m + 2) (n + 3)).i 1 (0, fun _ ↦ (Pi.single k 1, 0, 0)))) ⟨rfl⟩ =
      smallD1 R (m + 2) (n + 3) (Pi.single k 1, 0, 0) := by
  let s : ℕ := n + 2 - k.1
  let pB : (kronRHomComplex R (.pKind (m + 2)) (.pKind (n + 3))).X 1 :=
    (fun h ↦ by exfalso; have := h.down; dsimp [KronKind.pKind, KronKind.deg] at *; omega,
     fun _ ↦ (0, fun u w ↦ if u.1 = 0 ∧ w.1 = s then 1 else 0))
  let rB := succ2RB R m n s
  have hpr := twist_F_pBrB_succ2_ge3 R m n k.1 hik hkj
  refine twist_F_C_of_sparse_rPP R (m + 2) (n + 3) k (by omega) 0 rB pB hpr.1 hpr.2.1
    (by rw [map_zero, zero_add]; exact hpr.2.2.1) hpr.2.2.2.1 ?_
    (fun d ↦ by
      have hz := congrFun (gCorePTwist_zero R (m + 2) (n + 3)) d
      change gCorePTwist R (m + 2) (n + 3) ((0, pB), ((0, (0, rB)), 0)) d +
          gCorePTwist R (m + 2) (n + 3) 0 d = _
      rw [hz, Pi.zero_apply, add_zero]; exact hpr.2.2.2.2 d)
  rw [splitGRel2A_δ_eq]; funext d
  rcases m with _ | mi
  · change (if hv : n + 3 ≤ d.1 ∧ d.1 < n + 6 then (0 : R) else 0) -
        (if hv : d.1 < 3 then (0 : R) else 0) -
        rel2PFromRPP R 2 (n + 3) rB ⟨rfl⟩ 0 ⟨d.1, by have := d.2; omega⟩ = Pi.single (M := fun _ ↦ R) k 1 d
    simp only [dite_eq_ite, ite_self, sub_zero, zero_sub, rel2PFromRPP, Pi.single_apply]
    dsimp only [KronKind.pPrimeKind, KronKind.deg]; simp only [Int.negOnePow_zero, one_smul]
    by_cases hd : d = k
    · subst hd; rw [dif_t (by omega)]; dsimp only [rB, succ2RB, s]
      rw [if_t (by omega), if_t rfl, neg_neg]
    · rw [if_f hd]; split_ifs with h1
      · dsimp only [rB, succ2RB, s]; rw [if_f (fun h2 ↦ hd (Fin.ext (by omega))), neg_zero]
      · exact neg_zero
  · change (∑ u : Fin (mi + 1), if h : u.1 ≤ d.1 ∧ d.1 - u.1 ≤ n + 3 + 3 then
        rel2SPFromRPP R (mi + 1 + 2) (n + 3) rB ⟨rfl⟩ u ⟨d.1 - u.1, by show d.1 - u.1 < n + 3 + 4; omega⟩ -
          ((((if d.1 - u.1 = n + 3 then -(0 : R) else 0) -
                (if d.1 - u.1 = n + 3 + 3 then -(0 : R) else 0)) -
              (if d.1 - u.1 = n + 3 + 1 then -(0 : R) else 0)) -
            (if d.1 - u.1 = n + 3 + 2 then -(0 : R) else 0)) -
          ((((if d.1 - u.1 = 0 then (0 : R) else 0) - (if d.1 - u.1 = 3 then (0 : R) else 0)) -
              (if d.1 - u.1 = 1 then (0 : R) else 0)) -
            (if d.1 - u.1 = 2 then (0 : R) else 0))
      else 0) = Pi.single (M := fun _ ↦ R) k 1 d
    simp only [neg_zero, ite_self, sub_zero]
    rw [Finset.sum_eq_single 0]
    · by_cases hd : d = k
      · subst hd
        rw [dif_t (by simp only [Fin.val_zero, Nat.sub_zero]; omega : (0 : Fin (mi + 1)).1 ≤ d.1 ∧ d.1 - (0 : Fin (mi + 1)).1 ≤ n + 3 + 3), Pi.single_eq_same]
        dsimp only [rel2SPFromRPP]; rw [dif_t (by simp only [Fin.val_zero, Nat.sub_zero]; omega : 3 ≤ d.1 - (0 : Fin (mi + 1)).1 ∧ d.1 - (0 : Fin (mi + 1)).1 ≤ n + 2)]
        dsimp only [rB, succ2RB, s]
        rw [if_t ⟨rfl, by simp only [Fin.val_zero, Nat.sub_zero]⟩]
        split_ifs with h4 <;> simp
      · rw [Pi.single_eq_of_ne hd]
        by_cases hrg : (0 : Fin (mi + 1)).1 ≤ d.1 ∧ d.1 - (0 : Fin (mi + 1)).1 ≤ n + 3 + 3
        · rw [dif_t hrg]; dsimp only [rel2SPFromRPP, rB, succ2RB, s]
          split_ifs <;> simp only [Fin.val_zero, Nat.sub_zero, Pi.zero_apply, sub_zero, sub_self, neg_zero] at *
          all_goals exact absurd (Fin.ext (by omega)) hd
        · rw [dif_f hrg]
    · intro u _ hu; by_cases hrg : u.1 ≤ d.1 ∧ d.1 - u.1 ≤ n + 3 + 3
      · rw [dif_t hrg]; dsimp only [rel2SPFromRPP]
        have hu0 : u.1 ≠ 0 := fun h ↦ hu (Fin.ext h)
        split_ifs <;> simp [rB, hu0]
      · rw [dif_f hrg]
    · intro ha; exact absurd (Finset.mem_univ 0) ha

private lemma nat_pair_lt_cases (P : ℕ → ℕ → Prop)
    (h02 : P 0 2) (h0g : ∀ mj, P 0 (mj + 3)) (h1g : ∀ mj, P 1 (mj + 3))
    (hmg : ∀ m mj, P (m + 2) (mj + 3)) (hbad : ∀ i j, j ≤ i + 1 → P i j) :
    ∀ i j, P i j
  | 0, 0 => hbad 0 0 (by omega)
  | 0, 1 => hbad 0 1 (by omega)
  | 0, 2 => h02
  | 0, mj + 3 => h0g mj
  | 1, 0 => hbad 1 0 (by omega)
  | 1, 1 => hbad 1 1 (by omega)
  | 1, 2 => hbad 1 2 (by omega)
  | 1, mj + 3 => h1g mj
  | m + 2, 0 => hbad (m + 2) 0 (by omega)
  | m + 2, 1 => hbad (m + 2) 1 (by omega)
  | m + 2, 2 => hbad (m + 2) 2 (by omega)
  | m + 2, mj + 3 => hmg m mj

/-- **Regime 4** (`i < k.1 ∧ k.1 < j`). -/
theorem twist_F_cocycleC_regime4 (i j : ℕ) (k : Fin (i + j + 1)) (hik : i < k.1) (hkj : k.1 < j) :
    (fSDR R i j).p 2 ((splitRest R i j).δ 1 ((restSDR R i j).i 1 (0, fun _ ↦ (Pi.single k 1, 0, 0)))) ⟨rfl⟩ =
      smallD1 R i j (Pi.single k 1, 0, 0) :=
  nat_pair_lt_cases
    (fun a b ↦ ∀ (c : Fin (a + b + 1)), a < c.1 → c.1 < b →
      (fSDR R a b).p 2 ((splitRest R a b).δ 1 ((restSDR R a b).i 1 (0, fun _ ↦ (Pi.single c 1, 0, 0)))) ⟨rfl⟩ =
        smallD1 R a b (Pi.single c 1, 0, 0))
    (twist_F_cocycleC_regime4_0_2 R)
    (twist_F_cocycleC_regime4_0_ge3 R)
    (twist_F_cocycleC_regime4_1_ge3 R)
    (twist_F_cocycleC_regime4_succ2_ge3 R)
    (fun _ _ hle _ hik' hkj' ↦ absurd hkj' (by omega))
    i j k hik hkj

/-! ## Section 4: Full Part C Assembly -/

/-- **Part C**: For ALL `i, j : ℕ` and every `C`-basis vector `k : Fin (i + j + 1)`,
`(fSDR R i j).p 2 ((splitRest R i j).δ 1 ((restSDR R i j).i 1 (0, fun _ ↦ (Pi.single k 1, 0, 0)))) ⟨rfl⟩ =
  smallD1 R i j (Pi.single k 1, 0, 0)`! -/
theorem twist_F_cocycleC (i j : ℕ) (k : Fin (i + j + 1)) :
    (fSDR R i j).p 2 ((splitRest R i j).δ 1 ((restSDR R i j).i 1 (0, fun _ ↦ (Pi.single k 1, 0, 0)))) ⟨rfl⟩ =
      smallD1 R i j (Pi.single k 1, 0, 0) := by
  by_cases hki : k.1 ≤ i <;> by_cases hkj : k.1 ≤ j
  · exact twist_F_cocycleC_regime1 R i j k hki hkj
  · by_cases he : k.1 = i
    · exact twist_F_cocycleC_regime2 R i j k (by omega) (by omega)
    · exact twist_F_cocycleC_regime3 R i j k (by omega) (by omega)
  · by_cases he : k.1 = j
    · exact twist_F_cocycleC_regime2 R i j k (by omega) (by omega)
    · exact twist_F_cocycleC_regime4 R i j k (by omega) (by omega)
  · exact twist_F_cocycleC_regime2 R i j k (by omega) (by omega)

end PartC

end IntegralARC.ProjectiveLine
