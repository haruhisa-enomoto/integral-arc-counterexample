/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.GraphHomGBlocks

/-!
# Layer 2 (`gCorePComplex`): Contraction of `PH` and `(rel2_P, A_block)`

This module contracts the two acyclic layers of the 10-block core complex `gCorePComplex R i j`:
1. `gPHComplex R i j` (`h_P, P`): acyclic subcomplex of `gCorePComplex R i j`, contracted by
   `gPHSDR` (cases `j ≤ i`, `j = i + 1`, `j ≥ i + 2`), yielding
   `gCorePToFinalSDR : SDR (gCorePComplex R i j) (gFinalComplex R i j)`.
2. `gRel2AComplex R i j` (`rel2_P, (a_P, b_P), R_{PP}`): acyclic subcomplex of `gFinalComplex R i j`,
   contracted by `gRel2ASDR` (via `gABlockSDR` + `gRel2PSDR` + `splitTwistMergeEquivZero`),
   yielding `gFinalToQUSDR : SDR (gFinalComplex R i j) (gQUComplex R i j)` and the combined
   retract `gCorePToQUSDR : SDR (gCorePComplex R i j) (gQUComplex R i j)`.
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open scoped BigOperators
open DifferentialGraded

section GCorePContract

variable (R : Type) [CommRing R]

/-! ## Section 1: Linear-evaluation helpers and `gCorePComplex` differential formulas -/

section GCorePFormulas

lemma ppTgtEval_zsmul (n : ℕ) (c : ℤˣ) (x : (graphRaw R n).Carrier) (v : Fin (KronKind.pPrimeKind n).dimTgt) :
    ppTgtEval R n (c • x) v = c • ppTgtEval R n x v := by
  rw [Units.smul_def, Units.smul_def, ← Int.cast_smul_eq_zsmul R, ← Int.cast_smul_eq_zsmul R]
  exact ppTgtEval_smul R n (c : R) x v

lemma pSrcEval_add (n : ℕ) (x y : (graphRaw R n).Carrier) (v : Fin (KronKind.pKind n).dimSrc) :
    pSrcEval R n (x + y) v = pSrcEval R n x v + pSrcEval R n y v := by
  dsimp only [pSrcEval]
  exact kronPairEval_add R (.pKind n) (graphDim_p1 n).1 (graphDim_p1 n).2 (x 1) (y 1) v

lemma pSrcEval_sub (n : ℕ) (x y : (graphRaw R n).Carrier) (v : Fin (KronKind.pKind n).dimSrc) :
    pSrcEval R n (x - y) v = pSrcEval R n x v - pSrcEval R n y v := by
  dsimp only [pSrcEval]
  exact kronPairEval_sub R (.pKind n) (graphDim_p1 n).1 (graphDim_p1 n).2 (x 1) (y 1) v

lemma pSrcEval_smul (n : ℕ) (c : R) (x : (graphRaw R n).Carrier) (v : Fin (KronKind.pKind n).dimSrc) :
    pSrcEval R n (c • x) v = c * pSrcEval R n x v := by
  dsimp only [pSrcEval]
  exact kronPairEval_smul R (.pKind n) (graphDim_p1 n).1 (graphDim_p1 n).2 c (x 1) v

lemma pSrcEval_zsmul (n : ℕ) (c : ℤˣ) (x : (graphRaw R n).Carrier) (v : Fin (KronKind.pKind n).dimSrc) :
    pSrcEval R n (c • x) v = c • pSrcEval R n x v := by
  rw [Units.smul_def, Units.smul_def, ← Int.cast_smul_eq_zsmul R, ← Int.cast_smul_eq_zsmul R]
  exact pSrcEval_smul R n (c : R) x v

lemma pSrcEval_zero (n : ℕ) (v : Fin (KronKind.pKind n).dimSrc) :
    pSrcEval R n 0 v = 0 :=
  kronPairEval_zero R (.pKind n) _ _ v

/-- `ppTgtEval` of `op(h1) x` reads `pSrcEval x` directly (`h1` is the identity `P_n → P'_n`). -/
lemma ppTgtEval_labelEnd_h1 (n : ℕ) (x : (graphRaw R n).Carrier) (v : Fin (KronKind.pPrimeKind n).dimTgt) :
    ppTgtEval R n ((graphRaw R n).labelEnd .h1 x) v =
      match n, v with
      | 0, v => pSrcEval R 0 x v
      | 1, v => pSrcEval R 1 x v
      | 2, v => v.elim0
      | m + 3, v => pSrcEval R (m + 3) x v := by
  dsimp only [ppTgtEval]
  rw [(graphRaw R n).labelEnd_apply_self]
  simp only [P1Label.deg, P1Label.tgt, ↓reduceDIte, graphRaw, graphAct00, graphAct11]
  rcases n with _ | _ | _ | m
  · dsimp only [pSrcEval, KronKind.pPrimeKind, KronKind.pKind, kronPairEval, finSplitEquiv,
      LinearEquiv.coe_mk, Equiv.coe_fn_mk, mkLM, LinearMap.coe_mk, AddHom.coe_mk, r1Dim0_2]
    fin_cases v <;> simp
  · dsimp only [pSrcEval, KronKind.pPrimeKind, KronKind.pKind, kronPairEval, finSplitEquiv,
      LinearEquiv.coe_mk, Equiv.coe_fn_mk, mkLM, LinearMap.coe_mk, AddHom.coe_mk, r1Dim0_2]
    fin_cases v; simp
  · exact v.elim0
  · rfl

/-- `ppSrcEval` of `op(h0) x` reads `pTgtEval x 0` at `n = 2` and `0` otherwise. -/
lemma ppSrcEval_labelEnd_h0 (n : ℕ) (x : (graphRaw R n).Carrier) (v : Fin (KronKind.pPrimeKind n).dimSrc) :
    ppSrcEval R n ((graphRaw R n).labelEnd .h0 x) v =
      match n, v with
      | 2, _ => pTgtEval R 2 x 0
      | 0, _ | 1, _ | _ + 3, _ => 0 := by
  dsimp only [ppSrcEval]
  rw [(graphRaw R n).labelEnd_apply_self]
  simp only [P1Label.deg, show (-1 : ℤ) ≠ 0 by decide, ↓reduceDIte, graphRaw, graphAct10]
  rcases n with _ | _ | _ | m
  · exact kronPairEval_zero R (.poly 2) _ _ v
  · exact kronPairEval_zero R (.poly 1) _ _ v
  · dsimp only [pTgtEval, KronKind.pPrimeKind, KronKind.pKind, kronPairEval, finSplitEquiv,
      LinearEquiv.coe_mk, Equiv.coe_fn_mk, mkLM, LinearMap.coe_mk, AddHom.coe_mk, r1Dim0_3]
    fin_cases v; rfl
  · exact kronPairEval_zero R (.dual m) _ _ v

/-- Action of `q 0 k` and `q 1 k` on `hVec R n`. -/
lemma labelEnd_q0_hVec (n : ℕ) (k : Fin 3) :
    (graphRaw R n).labelEnd (.q 0 k) (hVec R n) = -(qTgtVec R n ⟨n + k.1, by have := k.2; omega⟩) := by
  funext w; by_cases hw : w = 6
  · subst hw
    rw [(graphRaw R n).labelEnd_apply_self]
    dsimp only [hVec, qTgtVec]
    rw [Pi.neg_apply, singleV_apply_self, singleV_apply_self]
    refine Prod.ext (funext fun v ↦ ?_) (Subsingleton.elim _ _)
    dsimp only [P1Label.deg, P1Label.tgt, ↓reduceDIte, graphRaw, graphAct00, graphAct11,
      mkLM, LinearMap.coe_mk, AddHom.coe_mk, Pi.neg_apply]
    by_cases hv : v.1 = n + k.1
    · have hveq : v = ⟨n + k.1, by have := k.2; dsimp [P1Label.src, graphDim0]; omega⟩ := Fin.ext hv
      simp [hv, hveq]
    · have hvne : v ≠ ⟨n + k.1, by have := k.2; dsimp [P1Label.src, graphDim0]; omega⟩ := fun h ↦ hv (congrArg Fin.val h)
      simp [hv, hvne]
  · dsimp only [qTgtVec]
    rw [(graphRaw R n).labelEnd_apply_ne hw, Pi.neg_apply, singleV_apply_ne R (graphRaw R n) hw, neg_zero]

lemma labelEnd_q1_hVec (n : ℕ) (k : Fin 3) :
    (graphRaw R n).labelEnd (.q 1 k) (hVec R n) = qTgtVec R n ⟨k.1, by have := k.2; omega⟩ := by
  funext w; by_cases hw : w = 6
  · subst hw
    rw [(graphRaw R n).labelEnd_apply_self]
    dsimp only [hVec, qTgtVec]
    rw [singleV_apply_self, singleV_apply_self]
    refine Prod.ext (funext fun v ↦ ?_) (Subsingleton.elim _ _)
    dsimp only [P1Label.deg, P1Label.tgt, ↓reduceDIte, graphRaw, graphAct00, graphAct11,
      mkLM, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hv : v.1 = k.1
    · have hveq : v = ⟨k.1, by have := k.2; dsimp [P1Label.src, graphDim0]; omega⟩ := Fin.ext hv
      simp [hv, hveq]
    · have hvne : v ≠ ⟨k.1, by have := k.2; dsimp [P1Label.src, graphDim0]; omega⟩ := fun h ↦ hv (congrArg Fin.val h)
      simp [hv, hvne]
  · dsimp only [qTgtVec]
    rw [(graphRaw R n).labelEnd_apply_ne hw, singleV_apply_ne R (graphRaw R n) hw]

/-- `pBlock` differential on `gCorePComplex` is `ε_P • kronRHomOp (pKind i) (pKind j)`. -/
lemma gCoreP_d_pBlock_eq {i j : ℕ} {s : ℤ} (cp : GCorePX R i j s) :
    ((gCorePComplex R i j).d s cp).1.2 =
      (((KronKind.pKind j).deg - (KronKind.pKind i).deg).negOnePow •
        (kronRHomComplex R (.pKind i) (.pKind j)).d s cp.1.2) := by
  let b : GBlocksX R i j s := ((0, 0), (0, cp))
  refine Prod.ext
    (by rw [gCorePComplex_d_eq, (gBlocks_d_verts_zero R b).2.2.2.1]; funext h
        dsimp only [kronRHomComplex, SDR.twoTermComplex]; exact (smul_zero _).symm)
    (funext fun h ↦ Prod.ext (funext fun u ↦ funext fun v ↦ ?_) (funext fun u ↦ funext fun v ↦ ?_))
  · have hs : s = (KronKind.pKind j).deg - (KronKind.pKind i).deg := by have := h.down; omega
    rw [gCorePComplex_d_eq, (gBlocks_d_pBlock_kron R b h u v).1,
      p1AVal_d_pA R _ (.kron 0 true) rfl (pTgtVec_mem R i u)]
    simp only [p1LabelBoundary, p1AVal_zero_path, smul_zero, add_zero, gradedSign_smul_eq,
      pSrcEval_zsmul, pSrcEval_sub, (pSrcEval_labelEnd_kron0 R j _ v).1]
    have hvt : pTgtEval R j (p1VVal (gBlocksToP1Var R i j s b) (pTgtVec R i u)) =
        (cp.1.2.1 ⟨hs⟩).1 u := by
      funext w; rw [pTgtEval_vVal_pTgt, dif_tB hs]
    rw [hvt]
    have hsrc : pSrcEval R j (p1VVal (gBlocksToP1Var R i j s b) ((graphRaw R i).labelEnd (.kron 0 true) (pTgtVec R i u))) v =
        (finLinEquiv R (KronKind.pKind i).dimSrc (Fin (KronKind.pKind j).dimSrc → R)).symm (cp.1.2.1 ⟨hs⟩).2
          ((KronKind.pKind i).xAct R (Pi.single u 1)) v := by
      rw [(labelEnd_kron0_pTgt R i u).1]
      rcases i with _ | _ | m
      · rw [pSrcEval_vVal_pSrc, dif_tB hs]; exact (congrFun (finLinEquiv_symm_poly_xAct R _ u) v).symm
      · exact u.elim0
      · dsimp only
        rw [finLinEquiv_symm_dual_xAct]
        by_cases hu : u.1 < m
        · rw [dif_tB hu, dif_tB hu, pSrcEval_vVal_pSrc, dif_tB hs]
        · rw [dif_fB hu, dif_fB hu, map_zero, pSrcEval_zero]; rfl
    have hgs : s.negOnePow = ((KronKind.pKind j).deg - (KronKind.pKind i).deg).negOnePow :=
      congrArg Int.negOnePow hs
    rw [hsrc, hgs]; rfl
  · have hs : s = (KronKind.pKind j).deg - (KronKind.pKind i).deg := by have := h.down; omega
    rw [gCorePComplex_d_eq, (gBlocks_d_pBlock_kron R b h u v).2,
      p1AVal_d_pA R _ (.kron 0 false) rfl (pTgtVec_mem R i u)]
    simp only [p1LabelBoundary, p1AVal_zero_path, smul_zero, add_zero, gradedSign_smul_eq,
      pSrcEval_zsmul, pSrcEval_sub, (pSrcEval_labelEnd_kron0 R j _ v).2]
    have hvt : pTgtEval R j (p1VVal (gBlocksToP1Var R i j s b) (pTgtVec R i u)) =
        (cp.1.2.1 ⟨hs⟩).1 u := by
      funext w; rw [pTgtEval_vVal_pTgt, dif_tB hs]
    rw [hvt]
    have hsrc : pSrcEval R j (p1VVal (gBlocksToP1Var R i j s b) ((graphRaw R i).labelEnd (.kron 0 false) (pTgtVec R i u))) v =
        (finLinEquiv R (KronKind.pKind i).dimSrc (Fin (KronKind.pKind j).dimSrc → R)).symm (cp.1.2.1 ⟨hs⟩).2
          ((KronKind.pKind i).yAct R (Pi.single u 1)) v := by
      rw [(labelEnd_kron0_pTgt R i u).2]
      rcases i with _ | _ | m
      · rw [pSrcEval_vVal_pSrc, dif_tB hs]; exact (congrFun (finLinEquiv_symm_poly_yAct R _ u) v).symm
      · exact u.elim0
      · dsimp only
        rw [finLinEquiv_symm_dual_yAct]
        by_cases hu : 0 < u.1
        · rw [dif_tB hu, dif_tB hu, pSrcEval_vVal_pSrc, dif_tB hs]
        · rw [dif_fB hu, dif_fB hu, map_zero, pSrcEval_zero]; rfl
    have hgs : s.negOnePow = ((KronKind.pKind j).deg - (KronKind.pKind i).deg).negOnePow :=
      congrArg Int.negOnePow hs
    rw [hsrc, hgs]; rfl

/-- `rPP` differential on `gCorePComplex` is `ε_{PP} • kronRHomOp (pPrimeKind i) (pPrimeKind j)`. -/
lemma gCoreP_d_rPP_eq {i j : ℕ} {s : ℤ} (cp : GCorePX R i j s) :
    ((gCorePComplex R i j).d s cp).2.1.2.2 =
      (((KronKind.pPrimeKind j).deg - (KronKind.pPrimeKind i).deg).negOnePow •
        (kronRHomComplex R (.pPrimeKind i) (.pPrimeKind j)).d s cp.2.1.2.2) := by
  let b : GBlocksX R i j s := ((0, 0), (0, cp))
  refine Prod.ext
    (by rw [gCorePComplex_d_eq, (gBlocks_d_verts_zero R b).2.2.2.2.1]; funext h
        dsimp only [kronRHomComplex, SDR.twoTermComplex]; exact (smul_zero _).symm)
    (funext fun h ↦ Prod.ext (funext fun u ↦ funext fun v ↦ ?_) (funext fun u ↦ funext fun v ↦ ?_))
  · have hs : s = (KronKind.pPrimeKind j).deg - (KronKind.pPrimeKind i).deg := by have := h.down; omega
    rw [gCorePComplex_d_eq, (gBlocks_d_rPP_kron R b h u v).1,
      p1AVal_d_pA R _ (.kron 1 true) rfl (ppTgtVec_mem R i u)]
    simp only [p1LabelBoundary, p1AVal_zero_path, smul_zero, add_zero, gradedSign_smul_eq,
      ppSrcEval_zsmul, ppSrcEval_sub, (ppSrcEval_labelEnd_kron1 R j _ v).1]
    have hvt : ppTgtEval R j (p1VVal (gBlocksToP1Var R i j s b) (ppTgtVec R i u)) =
        (cp.2.1.2.2.1 ⟨hs⟩).1 u := by
      funext w; rw [ppTgtEval_vVal_ppTgt, dif_tB hs]
    rw [hvt]
    have hsrc : ppSrcEval R j (p1VVal (gBlocksToP1Var R i j s b) ((graphRaw R i).labelEnd (.kron 1 true) (ppTgtVec R i u))) v =
        (finLinEquiv R (KronKind.pPrimeKind i).dimSrc (Fin (KronKind.pPrimeKind j).dimSrc → R)).symm (cp.2.1.2.2.1 ⟨hs⟩).2
          ((KronKind.pPrimeKind i).xAct R (Pi.single u 1)) v := by
      rw [(labelEnd_kron1_ppTgt R i u).1]
      rcases i with _ | _ | _ | m
      · rw [ppSrcEval_vVal_ppSrc, dif_tB hs]; exact (congrFun (finLinEquiv_symm_poly_xAct R _ u) v).symm
      · rw [ppSrcEval_vVal_ppSrc, dif_tB hs]; exact (congrFun (finLinEquiv_symm_poly_xAct R _ u) v).symm
      · exact u.elim0
      · dsimp only
        rw [finLinEquiv_symm_dual_xAct]
        by_cases hu : u.1 < m
        · rw [dif_tB hu, dif_tB hu, ppSrcEval_vVal_ppSrc, dif_tB hs]
        · rw [dif_fB hu, dif_fB hu, map_zero, ppSrcEval_zero]; rfl
    have hgs : s.negOnePow = ((KronKind.pPrimeKind j).deg - (KronKind.pPrimeKind i).deg).negOnePow :=
      congrArg Int.negOnePow hs
    rw [hsrc, hgs]; rfl
  · have hs : s = (KronKind.pPrimeKind j).deg - (KronKind.pPrimeKind i).deg := by have := h.down; omega
    rw [gCorePComplex_d_eq, (gBlocks_d_rPP_kron R b h u v).2,
      p1AVal_d_pA R _ (.kron 1 false) rfl (ppTgtVec_mem R i u)]
    simp only [p1LabelBoundary, p1AVal_zero_path, smul_zero, add_zero, gradedSign_smul_eq,
      ppSrcEval_zsmul, ppSrcEval_sub, (ppSrcEval_labelEnd_kron1 R j _ v).2]
    have hvt : ppTgtEval R j (p1VVal (gBlocksToP1Var R i j s b) (ppTgtVec R i u)) =
        (cp.2.1.2.2.1 ⟨hs⟩).1 u := by
      funext w; rw [ppTgtEval_vVal_ppTgt, dif_tB hs]
    rw [hvt]
    have hsrc : ppSrcEval R j (p1VVal (gBlocksToP1Var R i j s b) ((graphRaw R i).labelEnd (.kron 1 false) (ppTgtVec R i u))) v =
        (finLinEquiv R (KronKind.pPrimeKind i).dimSrc (Fin (KronKind.pPrimeKind j).dimSrc → R)).symm (cp.2.1.2.2.1 ⟨hs⟩).2
          ((KronKind.pPrimeKind i).yAct R (Pi.single u 1)) v := by
      rw [(labelEnd_kron1_ppTgt R i u).2]
      rcases i with _ | _ | _ | m
      · rw [ppSrcEval_vVal_ppSrc, dif_tB hs]; exact (congrFun (finLinEquiv_symm_poly_yAct R _ u) v).symm
      · rw [ppSrcEval_vVal_ppSrc, dif_tB hs]; exact (congrFun (finLinEquiv_symm_poly_yAct R _ u) v).symm
      · exact u.elim0
      · dsimp only
        rw [finLinEquiv_symm_dual_yAct]
        by_cases hu : 0 < u.1
        · rw [dif_tB hu, dif_tB hu, ppSrcEval_vVal_ppSrc, dif_tB hs]
        · rw [dif_fB hu, dif_fB hu, map_zero, ppSrcEval_zero]; rfl
    have hgs : s.negOnePow = ((KronKind.pPrimeKind j).deg - (KronKind.pPrimeKind i).deg).negOnePow :=
      congrArg Int.negOnePow hs
    rw [hsrc, hgs]; rfl

/-- `qBlock` differential on `gCorePComplex` is `kronRHomOp (.poly (i + 3)) (.poly (j + 3))`. -/
lemma gCoreP_d_qBlock_eq {i j : ℕ} {s : ℤ} (cp : GCorePX R i j s) :
    ((gCorePComplex R i j).d s cp).2.2.1.2 =
      (kronRHomComplex R (.poly (i + 3)) (.poly (j + 3))).d s cp.2.2.1.2 := by
  let b : GBlocksX R i j s := ((0, 0), (0, cp))
  refine Prod.ext
    (by rw [gCorePComplex_d_eq, (gBlocks_d_verts_zero R b).2.2.2.2.2.1]; rfl)
    (funext fun h ↦ Prod.ext (funext fun u ↦ funext fun v ↦ ?_) (funext fun u ↦ funext fun v ↦ ?_))
  · have hs : s = 0 := by have := h.down; dsimp [KronKind.deg] at *; omega
    rw [gCorePComplex_d_eq, (gBlocks_d_qBlock_kron R b h u v).1,
      p1AVal_d_pA R _ (.kron 2 true) rfl (qTgtVec_mem R i u)]
    simp only [p1LabelBoundary, p1AVal_zero_path, smul_zero, add_zero, gradedSign_smul_eq,
      qSrcEval_zsmul, qSrcEval_sub, (qSrcEval_labelEnd_kron2 R j _ v).1]
    have hvt : qTgtEval R j (p1VVal (gBlocksToP1Var R i j s b) (qTgtVec R i u)) =
        (cp.2.2.1.2.1 ⟨by dsimp [KronKind.deg]; omega⟩).1 u := by
      funext w; rw [qTgtEval_vVal_qTgt, dif_tB hs]
    rw [hvt, (labelEnd_kron2_qTgt R i u).1, qSrcEval_vVal_qSrc, dif_tB hs]
    have hgs : s.negOnePow = 1 := by rw [hs]; rfl
    rw [hgs, one_smul]
    change polyMulX R (j + 3) ((cp.2.2.1.2.1 ⟨by dsimp [KronKind.deg]; omega⟩).1 u) v - (cp.2.2.1.2.1 ⟨by dsimp [KronKind.deg]; omega⟩).2 u.castSucc v =
      polyMulX R (j + 3) ((cp.2.2.1.2.1 ⟨by dsimp [KronKind.deg]; omega⟩).1 u) v -
        (finLinEquiv R (i + 3 + 1) (Fin (j + 3 + 1) → R)).symm (cp.2.2.1.2.1 ⟨by dsimp [KronKind.deg]; omega⟩).2
          ((KronKind.poly (i + 3)).xAct R (Pi.single u 1)) v
    rw [finLinEquiv_symm_poly_xAct]
  · have hs : s = 0 := by have := h.down; dsimp [KronKind.deg] at *; omega
    rw [gCorePComplex_d_eq, (gBlocks_d_qBlock_kron R b h u v).2,
      p1AVal_d_pA R _ (.kron 2 false) rfl (qTgtVec_mem R i u)]
    simp only [p1LabelBoundary, p1AVal_zero_path, smul_zero, add_zero, gradedSign_smul_eq,
      qSrcEval_zsmul, qSrcEval_sub, (qSrcEval_labelEnd_kron2 R j _ v).2]
    have hvt : qTgtEval R j (p1VVal (gBlocksToP1Var R i j s b) (qTgtVec R i u)) =
        (cp.2.2.1.2.1 ⟨by dsimp [KronKind.deg]; omega⟩).1 u := by
      funext w; rw [qTgtEval_vVal_qTgt, dif_tB hs]
    rw [hvt, (labelEnd_kron2_qTgt R i u).2, qSrcEval_vVal_qSrc, dif_tB hs]
    have hgs : s.negOnePow = 1 := by rw [hs]; rfl
    rw [hgs, one_smul]
    change polyMulY R (j + 3) ((cp.2.2.1.2.1 ⟨by dsimp [KronKind.deg]; omega⟩).1 u) v - (cp.2.2.1.2.1 ⟨by dsimp [KronKind.deg]; omega⟩).2 u.succ v =
      polyMulY R (j + 3) ((cp.2.2.1.2.1 ⟨by dsimp [KronKind.deg]; omega⟩).1 u) v -
        (finLinEquiv R (i + 3 + 1) (Fin (j + 3 + 1) → R)).symm (cp.2.2.1.2.1 ⟨by dsimp [KronKind.deg]; omega⟩).2
          ((KronKind.poly (i + 3)).yAct R (Pi.single u 1)) v
    rw [finLinEquiv_symm_poly_yAct]

/-- `u` (vertex 4) differential on `gCorePComplex` is `0`. -/
lemma gCoreP_d_u_eq {i j : ℕ} {s : ℤ} (cp : GCorePX R i j s) :
    ((gCorePComplex R i j).d s cp).2.2.2 = 0 :=
  (gBlocks_d_verts_zero R ((0, 0), (0, cp))).2.2.2.2.2.2

/-- Exact `(q0, q1)` differential on `gCorePComplex` (depends ONLY on `(q0, q1), qBlock, u`). -/
lemma gCoreP_d_q01_eq {i j : ℕ} {s : ℤ} (cp : GCorePX R i j s) :
    ((gCorePComplex R i j).d s cp).2.2.1.1 =
      ((fun h k v ↦ (if v.1 = j + k.1 then -(cp.2.2.2 ⟨by have := h.down; omega⟩) else 0) +
          (cp.2.2.1.2.1 ⟨by have := h.down; dsimp [KronKind.deg]; omega⟩).1 ⟨i + k.1, by have := k.2; dsimp [KronKind.dimTgt]; omega⟩ v,
        fun h k v ↦ -(rightSymPolyOp R R 2 (j + 3) (cp.2.2.1.1.1.1 ⟨by have := h.down; omega⟩) k v) +
          ((cp.2.2.1.2.2 ⟨by have := h.down; dsimp [KronKind.deg]; omega⟩).2 ⟨i + k.1, by have := k.2; dsimp [KronKind.dimTgt]; omega⟩ v -
           (cp.2.2.1.2.2 ⟨by have := h.down; dsimp [KronKind.deg]; omega⟩).1 ⟨i + k.1 + 1, by have := k.2; dsimp [KronKind.dimTgt]; omega⟩ v)),
       (fun h k v ↦ (if v.1 = k.1 then cp.2.2.2 ⟨by have := h.down; omega⟩ else 0) -
          (cp.2.2.1.2.1 ⟨by have := h.down; dsimp [KronKind.deg]; omega⟩).1 ⟨k.1, by have := k.2; dsimp [KronKind.dimTgt]; omega⟩ v,
        fun h k v ↦ -(rightSymPolyOp R R 2 (j + 3) (cp.2.2.1.1.2.1 ⟨by have := h.down; omega⟩) k v) -
          ((cp.2.2.1.2.2 ⟨by have := h.down; dsimp [KronKind.deg]; omega⟩).2 ⟨k.1, by have := k.2; dsimp [KronKind.dimTgt]; omega⟩ v -
           (cp.2.2.1.2.2 ⟨by have := h.down; dsimp [KronKind.deg]; omega⟩).1 ⟨k.1 + 1, by have := k.2; dsimp [KronKind.dimTgt]; omega⟩ v))) := by
  let b : GBlocksX R i j s := ((0, 0), (0, cp))
  refine Prod.ext
    (Prod.ext (funext fun h ↦ funext fun k ↦ funext fun v ↦ ?_) (funext fun h ↦ funext fun k ↦ funext fun v ↦ ?_))
    (Prod.ext (funext fun h ↦ funext fun k ↦ funext fun v ↦ ?_) (funext fun h ↦ funext fun k ↦ funext fun v ↦ ?_))
  · have hs : s = 0 := by have := h.down; omega
    rw [gCorePComplex_d_eq, (gBlocks_d_q R b h k v).1, p1AVal_d_pA R _ (.q 0 k) rfl (hVec_mem R i)]
    simp only [p1LabelBoundary, p1AVal_zero_path, smul_zero, add_zero, gradedSign_smul_eq,
      qTgtEval_zsmul, qTgtEval_sub, qTgtEval_add, qTgtEval_labelEnd_q0, hEval_vVal_gBlocks, labelEnd_q0_hVec,
      map_neg, qTgtEval_neg, qTgtEval_vVal_qTgt, dif_tB hs, sub_neg_eq_add]
    have hgs : s.negOnePow = 1 := by rw [hs]; rfl
    rw [hgs, one_smul]
  · have hs : s = 1 := by have := h.down; omega
    rw [gCorePComplex_d_eq, (gBlocks_d_qR R b h k v).1, p1AVal_d_pA R _ (.qR 0 k) rfl (hVec_mem R i)]
    simp only [labelEnd_qR_zero, LinearMap.zero_apply, map_zero, sub_self, zero_add,
      gradedSign_smul_eq, Int.negOnePow_zero, one_smul, qSrcEval_zsmul]
    have hgs : s.negOnePow = -1 := by rw [hs]; rfl
    have hbd : p1LabelBoundary (withPin := false) R (.qR 0 k) =
        pA R (.q 0 k.castSucc) rfl * yQ R - pA R (.q 0 k.succ) rfl * xQ R := by
      fin_cases k <;> rfl
    rw [hgs, hbd, p1AVal_sub_path, p1AVal_mul_path, p1AVal_mul_path, qSrcEval_sub, qSrcEval_add, qSrcEval_add]
    simp only [P1ZeroDiffRaw.action_pA, (qSrcEval_labelEnd_kron2 R j _ v).1, (qSrcEval_labelEnd_kron2 R j _ v).2,
      labelEnd_q0_hVec, map_neg, qSrcEval_neg, qSrcEval_aVal_kron2, dif_tB (by omega : s = 0 + 1),
      Bool.false_eq_true, ↓reduceIte]
    have hq0a : qTgtEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R (.q 0 k.castSucc) rfl) (hVec R i)) =
        cp.2.2.1.1.1.1 ⟨hs⟩ k.castSucc := funext fun w ↦ by rw [qTgtEval_aVal_q0, dif_tB hs]
    have hq0b : qTgtEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R (.q 0 k.succ) rfl) (hVec R i)) =
        cp.2.2.1.1.1.1 ⟨hs⟩ k.succ := funext fun w ↦ by rw [qTgtEval_aVal_q0, dif_tB hs]
    rw [hq0a, hq0b]
    change (-1 : ℤˣ) • ((-(cp.2.2.1.2.2 ⟨by dsimp [KronKind.deg]; omega⟩).2 ⟨i + k.castSucc.1, by have := k.2; dsimp [KronKind.dimTgt]; omega⟩ v +
          polyMulY R (j + 3) (cp.2.2.1.1.1.1 ⟨hs⟩ k.castSucc) v) -
      (-(cp.2.2.1.2.2 ⟨by dsimp [KronKind.deg]; omega⟩).1 ⟨i + k.succ.1, by have := k.2; dsimp [KronKind.dimTgt]; omega⟩ v +
          polyMulX R (j + 3) (cp.2.2.1.1.1.1 ⟨hs⟩ k.succ) v)) = _
    have hk1 : (⟨i + k.castSucc.1, by have := k.2; omega⟩ : Fin (i + 3)) = ⟨i + k.1, by have := k.2; omega⟩ := Fin.ext rfl
    have hk2 : (⟨i + k.succ.1, by have := k.2; omega⟩ : Fin (i + 3)) = ⟨i + k.1 + 1, by have := k.2; omega⟩ := Fin.ext (by simp; omega)
    rw [hk1, hk2]
    dsimp only [rightSymPolyOp, diagSurjOp, polyMulY, polyMulX, mkLM, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [Units.neg_smul, one_smul]; ring
  · have hs : s = 0 := by have := h.down; omega
    rw [gCorePComplex_d_eq, (gBlocks_d_q R b h k v).2, p1AVal_d_pA R _ (.q 1 k) rfl (hVec_mem R i)]
    simp only [p1LabelBoundary, p1AVal_zero_path, smul_zero, add_zero, gradedSign_smul_eq,
      qTgtEval_zsmul, qTgtEval_sub, qTgtEval_labelEnd_q1, hEval_vVal_gBlocks, labelEnd_q1_hVec,
      qTgtEval_vVal_qTgt, dif_tB hs]
    have hgs : s.negOnePow = 1 := by rw [hs]; rfl
    rw [hgs, one_smul]
  · have hs : s = 1 := by have := h.down; omega
    rw [gCorePComplex_d_eq, (gBlocks_d_qR R b h k v).2, p1AVal_d_pA R _ (.qR 1 k) rfl (hVec_mem R i)]
    simp only [labelEnd_qR_zero, LinearMap.zero_apply, map_zero, sub_self, zero_add,
      gradedSign_smul_eq, Int.negOnePow_zero, one_smul, qSrcEval_zsmul]
    have hgs : s.negOnePow = -1 := by rw [hs]; rfl
    have hbd : p1LabelBoundary (withPin := false) R (.qR 1 k) =
        pA R (.q 1 k.castSucc) rfl * yQ R - pA R (.q 1 k.succ) rfl * xQ R := by
      fin_cases k <;> rfl
    rw [hgs, hbd, p1AVal_sub_path, p1AVal_mul_path, p1AVal_mul_path, qSrcEval_sub, qSrcEval_add, qSrcEval_add]
    simp only [P1ZeroDiffRaw.action_pA, (qSrcEval_labelEnd_kron2 R j _ v).1, (qSrcEval_labelEnd_kron2 R j _ v).2,
      labelEnd_q1_hVec, qSrcEval_aVal_kron2, dif_tB (by omega : s = 0 + 1),
      Bool.false_eq_true, ↓reduceIte]
    have hq1a : qTgtEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R (.q 1 k.castSucc) rfl) (hVec R i)) =
        cp.2.2.1.1.2.1 ⟨hs⟩ k.castSucc := funext fun w ↦ by rw [qTgtEval_aVal_q1, dif_tB hs]
    have hq1b : qTgtEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R (.q 1 k.succ) rfl) (hVec R i)) =
        cp.2.2.1.1.2.1 ⟨hs⟩ k.succ := funext fun w ↦ by rw [qTgtEval_aVal_q1, dif_tB hs]
    rw [hq1a, hq1b]
    change (-1 : ℤˣ) • (((cp.2.2.1.2.2 ⟨by dsimp [KronKind.deg]; omega⟩).2 ⟨k.castSucc.1, by have := k.2; dsimp [KronKind.dimTgt]; omega⟩ v +
          polyMulY R (j + 3) (cp.2.2.1.1.2.1 ⟨hs⟩ k.castSucc) v) -
      ((cp.2.2.1.2.2 ⟨by dsimp [KronKind.deg]; omega⟩).1 ⟨k.succ.1, by have := k.2; dsimp [KronKind.dimTgt]; omega⟩ v +
          polyMulX R (j + 3) (cp.2.2.1.1.2.1 ⟨hs⟩ k.succ) v)) = _
    have hk1 : (⟨k.castSucc.1, by have := k.2; omega⟩ : Fin (i + 3)) = ⟨k.1, by have := k.2; omega⟩ := Fin.ext rfl
    have hk2 : (⟨k.succ.1, by have := k.2; omega⟩ : Fin (i + 3)) = ⟨k.1 + 1, by have := k.2; omega⟩ := Fin.ext (by simp)
    rw [hk1, hk2]
    dsimp only [rightSymPolyOp, diagSurjOp, polyMulY, polyMulX, mkLM, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [Units.neg_smul, one_smul]; ring

/-- If `cp.2.2 = 0` (`GQU` part is `0`), then `((gCorePComplex R i j).d s cp).2.2 = 0`. -/
lemma gCoreP_d_qu_of_zero {i j : ℕ} {s : ℤ} (cp : GCorePX R i j s) (hqu : cp.2.2 = 0) :
    ((gCorePComplex R i j).d s cp).2.2 = 0 := by
  have hq0 : cp.2.2.1.1.1 = 0 := congrArg (fun p ↦ p.1.1.1) hqu
  have hq1 : cp.2.2.1.1.2 = 0 := congrArg (fun p ↦ p.1.1.2) hqu
  have hqB : cp.2.2.1.2 = 0 := congrArg (fun p ↦ p.1.2) hqu
  have hu : cp.2.2.2 = 0 := congrArg (fun p ↦ p.2) hqu
  refine Prod.ext (Prod.ext ?_ ?_) (gCoreP_d_u_eq R cp)
  · rw [gCoreP_d_q01_eq, hq0, hq1, hqB, hu]
    refine Prod.ext
      (Prod.ext (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ by
          change (if _ then -(0 : R) else 0) + (0 : R) = 0; simp)
        (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ by
          change -(rightSymPolyOp R R 2 (j + 3) 0 _ _) + (0 - 0) = 0; rw [map_zero]; simp))
      (Prod.ext (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ by
          change (if _ then (0 : R) else 0) - (0 : R) = 0; simp)
        (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ by
          change -(rightSymPolyOp R R 2 (j + 3) 0 _ _) - (0 - 0) = 0; rw [map_zero]; simp))
  · rw [gCoreP_d_qBlock_eq, hqB, map_zero]; rfl

/-- If `cp.2 = 0` (`GFinal` part is `0`), then `((gCorePComplex R i j).d s cp).2 = 0`:
hence `GPHX` is a subcomplex of `gCorePComplex`! -/
lemma gCoreP_d_final_of_zero {i j : ℕ} {s : ℤ} (cp : GCorePX R i j s) (h2 : cp.2 = 0) :
    ((gCorePComplex R i j).d s cp).2 = 0 := by
  let b : GBlocksX R i j s := ((0, 0), (0, cp))
  have hr2 : cp.2.1.1 = 0 := congrArg (fun p ↦ p.1.1) h2
  have haP : cp.2.1.2.1.1 = 0 := congrArg (fun p ↦ p.1.2.1.1) h2
  have hbP : cp.2.1.2.1.2 = 0 := congrArg (fun p ↦ p.1.2.1.2) h2
  have hrPP : cp.2.1.2.2 = 0 := congrArg (fun p ↦ p.1.2.2) h2
  have hqu : cp.2.2 = 0 := congrArg (fun p ↦ p.2) h2
  have hq0 : cp.2.2.1.1.1 = 0 := congrArg (fun p ↦ p.1.1.1) hqu
  have hq1 : cp.2.2.1.1.2 = 0 := congrArg (fun p ↦ p.1.1.2) hqu
  have hqB : cp.2.2.1.2 = 0 := congrArg (fun p ↦ p.1.2) hqu
  have hu : cp.2.2.2 = 0 := congrArg (fun p ↦ p.2) hqu
  have hvVal_ne : ∀ (x : (graphRaw R i).Carrier) (w : Fin 8), x w = 0 →
      p1VVal (gBlocksToP1Var R i j s b) x w = 0 := fun x w hxw ↦ by
    have hp : (graphRaw R i).projV w x = 0 := by
      funext v; by_cases hv : v = w
      · subst hv; rw [(graphRaw R i).projV_apply_self, hxw]; rfl
      · exact (graphRaw R i).projV_apply_ne hv x
    have h0 := congrFun (p1VVal_projV (gBlocksToP1Var R i j s b) w x) w
    rw [hp, map_zero, (graphRaw R j).projV_apply_self] at h0
    exact h0.symm
  have hev0 : p1VVal (gBlocksToP1Var R i j s b) (eVec R i) = 0 := by
    funext w; by_cases hw : w = 4
    · subst hw
      have he : eEval R j (p1VVal (gBlocksToP1Var R i j s b) (eVec R i)) = 0 := by
        rw [eEval_vVal_gBlocks, hu]; split_ifs <;> rfl
      exact Prod.ext (funext fun r ↦ by fin_cases r; exact he) (funext fun r ↦ r.elim0)
    · exact hvVal_ne (eVec R i) w (singleV_apply_ne R (graphRaw R i) hw _)
  have hqTgt0 : ∀ u, p1VVal (gBlocksToP1Var R i j s b) (qTgtVec R i u) = 0 := fun u ↦ by
    funext w; by_cases hw : w = 6
    · subst hw
      refine Prod.ext (funext fun v ↦ ?_) (funext fun r ↦ r.elim0)
      change qTgtEval R j (p1VVal (gBlocksToP1Var R i j s b) (qTgtVec R i u)) v = 0
      rw [qTgtEval_vVal_qTgt, hqB]; split_ifs <;> rfl
    · exact hvVal_ne (qTgtVec R i u) w (singleV_apply_ne R (graphRaw R i) hw _)
  have hppTgt0 : ∀ u, p1VVal (gBlocksToP1Var R i j s b) (ppTgtVec R i u) = 0 := fun u ↦ by
    funext w; by_cases hw : w = 2
    · subst hw
      have hpp : ∀ v, ppTgtEval R j (p1VVal (gBlocksToP1Var R i j s b) (ppTgtVec R i u)) v = 0 := fun v ↦ by
        rw [ppTgtEval_vVal_ppTgt, hrPP]; split_ifs <;> rfl
      have ho : ∀ v, oTgtEval R j (p1VVal (gBlocksToP1Var R i j s b) (ppTgtVec R i u)) v = 0 := fun v ↦ by
        rw [oTgtEval_vVal_ppTgt]; split_ifs <;> rfl
      apply Prod.ext
      · apply (finSplitEquiv R (r1Dim0_2 j) 3).injective
        simp only [Pi.zero_apply, Prod.fst_zero, map_zero]
        refine Prod.ext (funext fun v ↦ ?_) (funext fun v ↦ ho v)
        rcases j with _ | _ | _ | m
        · exact hpp v
        · exact hpp v
        · exact v.elim0
        · exact v.elim0
      · funext v
        rcases j with _ | _ | _ | m
        · exact v.elim0
        · exact v.elim0
        · exact v.elim0
        · exact hpp v
    · exact hvVal_ne (ppTgtVec R i u) w (singleV_apply_ne R (graphRaw R i) hw _)
  have hppSrc0 : ∀ u, p1VVal (gBlocksToP1Var R i j s b) (ppSrcVec R i u) = 0 := fun u ↦ by
    funext w; by_cases hw : w = 3
    · subst hw
      have hpp : ∀ v, ppSrcEval R j (p1VVal (gBlocksToP1Var R i j s b) (ppSrcVec R i u)) v = 0 := fun v ↦ by
        rw [ppSrcEval_vVal_ppSrc, hrPP]; split_ifs <;> rfl
      have ho : ∀ v, oSrcEval R j (p1VVal (gBlocksToP1Var R i j s b) (ppSrcVec R i u)) v = 0 := fun v ↦ by
        rw [oSrcEval_vVal_ppSrc]; split_ifs <;> rfl
      apply Prod.ext
      · apply (finSplitEquiv R (r1Dim0_3 j) 4).injective
        simp only [Pi.zero_apply, Prod.fst_zero, map_zero]
        refine Prod.ext (funext fun v ↦ ?_) (funext fun v ↦ ho v)
        rcases j with _ | _ | _ | m
        · exact hpp v
        · exact hpp v
        · exact hpp v
        · exact v.elim0
      · funext v
        rcases j with _ | _ | _ | m
        · exact v.elim0
        · exact v.elim0
        · exact v.elim0
        · exact hpp v
    · exact hvVal_ne (ppSrcVec R i u) w (singleV_apply_ne R (graphRaw R i) hw _)
  have hvVal_e : ∀ x : (graphRaw R i).Carrier, (∀ w ≠ 4, x w = 0) →
      p1VVal (gBlocksToP1Var R i j s b) x = 0 := fun x hx ↦ by
    have heq : x = (eEval R i x) • eVec R i := by
      funext w; by_cases hw : w = 4
      · subst hw
        refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0)
        fin_cases r; dsimp only [eVec, eEval]
        rw [Pi.smul_apply, Prod.smul_fst, singleV_apply_self]; simp
      · rw [hx w hw, Pi.smul_apply, eVec, singleV_apply_ne R (graphRaw R i) hw, smul_zero]
    rw [heq, map_smul, hev0, smul_zero]
  have hvVal_qTgt : ∀ x : (graphRaw R i).Carrier, (∀ w ≠ 6, x w = 0) →
      p1VVal (gBlocksToP1Var R i j s b) x = 0 := fun x hx ↦ by
    have heq : x = ∑ u : Fin (i + 3), (qTgtEval R i x u) • qTgtVec R i u := by
      funext w; by_cases hw : w = 6
      · subst hw
        refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0)
        rw [Finset.sum_apply, Prod.fst_sum, Finset.sum_apply]
        simp only [Pi.smul_apply, Prod.smul_fst, qTgtVec, qTgtEval]
        rw [Finset.sum_congr rfl fun c _ ↦ by rw [singleV_apply_self R (graphRaw R i) 6]]
        simp [Pi.single_apply]
      · rw [hx w hw, Finset.sum_apply]
        exact (Finset.sum_eq_zero fun u _ ↦ by rw [Pi.smul_apply, qTgtVec, singleV_apply_ne R (graphRaw R i) hw, smul_zero]).symm
    rw [heq, map_sum]; exact Finset.sum_eq_zero fun u _ ↦ by rw [map_smul, hqTgt0, smul_zero]
  have haVal_src_zero : ∀ (l : P1Label) (hl0 : l.isPin = false) (hl2 : labelLayer l = 2)
      (x : (graphRaw R i).Carrier),
      (p1AVal (gBlocksToP1Var R i j s b) (pA R l hl0) x) l.src = 0 →
      p1AVal (gBlocksToP1Var R i j s b) (pA R l hl0) x = 0 := fun l hl0 hl2 x hx ↦ by
    funext w; by_cases hw : w = l.src
    · subst hw; exact hx
    · exact p1AVal_gBlocksToP1Var_ne_src R b l hl0 hl2 x hw
  have hk1_pp : ∀ isX u, p1AVal (gBlocksToP1Var R i j s b) (pA R (.kron 1 isX) rfl) (ppTgtVec R i u) = 0 := fun isX u ↦ by
    apply haVal_src_zero _ rfl rfl
    have hpp : ∀ k, ppSrcEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R (.kron 1 isX) rfl) (ppTgtVec R i u)) k = 0 := fun k ↦ by
      rw [ppSrcEval_aVal_kron1_pp, hrPP]; split_ifs <;> rfl
    apply Prod.ext
    · apply (finSplitEquiv R (r1Dim0_3 j) 4).injective
      simp only [Prod.fst_zero, map_zero]
      refine Prod.ext ?_ ?_
      · funext k
        rcases j with _ | _ | _ | m
        · exact hpp k
        · exact hpp k
        · exact hpp k
        · exact k.elim0
      · funext k
        have h1 := oSrcEval_aVal_kron1_pp R b isX u k
        change oSrcEval R j _ k = 0; rw [h1]; split_ifs <;> rfl
    · funext k
      rcases j with _ | _ | _ | m
      · exact k.elim0
      · exact k.elim0
      · exact k.elim0
      · exact hpp k
  have habv_pp : ∀ (w : Fin 2) (k : Fin 3) u,
      p1AVal (gBlocksToP1Var R i j s b) (pA R (.abv ⟨w.1, by omega⟩ k) rfl) (ppSrcVec R i u) = 0 := fun w k u ↦ by
    rcases w with ⟨w, hw⟩; interval_cases w
    · apply haVal_src_zero _ rfl rfl
      refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0)
      fin_cases r; change eEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R (.abv 0 k) rfl) (ppSrcVec R i u)) = 0
      rw [eEval_aVal_abv0_pp, haP]; split_ifs <;> rfl
    · apply haVal_src_zero _ rfl rfl
      refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0)
      fin_cases r; change eEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R (.abv 1 k) rfl) (ppSrcVec R i u)) = 0
      rw [eEval_aVal_abv1_pp, hbP]; split_ifs <;> rfl
  have habvR_pp : ∀ (w : Fin 2) (k : Fin 4) u,
      p1AVal (gBlocksToP1Var R i j s b) (pA R (.abvR ⟨w.1, by omega⟩ k) rfl) (ppTgtVec R i u) = 0 := fun w k u ↦ by
    rcases w with ⟨w, hw⟩; interval_cases w
    · apply haVal_src_zero _ rfl rfl
      refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0)
      fin_cases r; change eEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R (.abvR 0 k) rfl) (ppTgtVec R i u)) = 0
      rw [eEval_aVal_abvR0_pp, haP]; split_ifs <;> rfl
    · apply haVal_src_zero _ rfl rfl
      refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0)
      fin_cases r; change eEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R (.abvR 1 k) rfl) (ppTgtVec R i u)) = 0
      rw [eEval_aVal_abvR1_pp, hbP]; split_ifs <;> rfl
  have hrel2_pp : ∀ u, p1AVal (gBlocksToP1Var R i j s b) (pA R .rel2 rfl) (ppSrcVec R i u) = 0 := fun u ↦ by
    apply haVal_src_zero _ rfl rfl
    refine Prod.ext (funext fun v ↦ ?_) (funext fun r ↦ r.elim0)
    change qTgtEval R j _ v = 0; rw [qTgtEval_aVal_rel2_pp, hr2]; split_ifs <;> rfl
  have hq_h : ∀ (w : Fin 2) (k : Fin 3),
      p1AVal (gBlocksToP1Var R i j s b) (pA R (.q w k) rfl) (hVec R i) = 0 := fun w k ↦ by
    rcases w with ⟨w, hw⟩; interval_cases w
    · apply haVal_src_zero _ rfl rfl
      refine Prod.ext (funext fun v ↦ ?_) (funext fun r ↦ r.elim0)
      change qTgtEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R (.q 0 k) rfl) (hVec R i)) v = 0
      rw [qTgtEval_aVal_q0, hq0]; split_ifs <;> rfl
    · apply haVal_src_zero _ rfl rfl
      refine Prod.ext (funext fun v ↦ ?_) (funext fun r ↦ r.elim0)
      change qTgtEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R (.q 1 k) rfl) (hVec R i)) v = 0
      rw [qTgtEval_aVal_q1, hq1]; split_ifs <;> rfl
  have hqR_h : ∀ (w : Fin 2) (k : Fin 2),
      p1AVal (gBlocksToP1Var R i j s b) (pA R (.qR w k) rfl) (hVec R i) = 0 := fun w k ↦ by
    rcases w with ⟨w, hw⟩; interval_cases w
    · apply haVal_src_zero _ rfl rfl
      refine Prod.ext (funext fun v ↦ ?_) (funext fun r ↦ r.elim0)
      change qSrcEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R (.qR 0 k) rfl) (hVec R i)) v = 0
      rw [qSrcEval_aVal_qR0, hq0]; split_ifs <;> rfl
    · apply haVal_src_zero _ rfl rfl
      refine Prod.ext (funext fun v ↦ ?_) (funext fun r ↦ r.elim0)
      change qSrcEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R (.qR 1 k) rfl) (hVec R i)) v = 0
      rw [qSrcEval_aVal_qR1, hq1]; split_ifs <;> rfl
  have hk2_q : ∀ isX u, p1AVal (gBlocksToP1Var R i j s b) (pA R (.kron 2 isX) rfl) (qTgtVec R i u) = 0 := fun isX u ↦ by
    apply haVal_src_zero _ rfl rfl
    refine Prod.ext (funext fun v ↦ ?_) (funext fun r ↦ r.elim0)
    change qSrcEval R j _ v = 0; rw [qSrcEval_aVal_kron2, hqB]; split_ifs <;> rfl
  have haVal_q : ∀ (w : Fin 2) (k : Fin 3) (x : (graphRaw R i).Carrier), (∀ v ≠ 5, x v = 0) →
      p1AVal (gBlocksToP1Var R i j s b) (pA R (.q w k) rfl) x = 0 := fun w k x hx ↦ by
    have heq : x = (hEval R i x) • hVec R i := by
      funext v; by_cases hv : v = 5
      · subst hv
        refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0)
        fin_cases r; dsimp only [hVec, hEval]
        rw [Pi.smul_apply, Prod.smul_fst, singleV_apply_self]; simp
      · rw [hx v hv, Pi.smul_apply, hVec, singleV_apply_ne R (graphRaw R i) hv, smul_zero]
    rw [heq, map_smul, hq_h w k, smul_zero]
  have haVal_qR : ∀ (w : Fin 2) (k : Fin 2) (x : (graphRaw R i).Carrier), (∀ v ≠ 5, x v = 0) →
      p1AVal (gBlocksToP1Var R i j s b) (pA R (.qR w k) rfl) x = 0 := fun w k x hx ↦ by
    have heq : x = (hEval R i x) • hVec R i := by
      funext v; by_cases hv : v = 5
      · subst hv
        refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0)
        fin_cases r; dsimp only [hVec, hEval]
        rw [Pi.smul_apply, Prod.smul_fst, singleV_apply_self]; simp
      · rw [hx v hv, Pi.smul_apply, hVec, singleV_apply_ne R (graphRaw R i) hv, smul_zero]
    rw [heq, map_smul, hqR_h w k, smul_zero]
  have haVal_k2 : ∀ (isX : Bool) (x : (graphRaw R i).Carrier), (∀ v ≠ 6, x v = 0) →
      p1AVal (gBlocksToP1Var R i j s b) (pA R (.kron 2 isX) rfl) x = 0 := fun isX x hx ↦ by
    have heq : x = ∑ u : Fin (i + 3), (qTgtEval R i x u) • qTgtVec R i u := by
      funext v; by_cases hv : v = 6
      · subst hv
        refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0)
        rw [Finset.sum_apply, Prod.fst_sum, Finset.sum_apply]
        simp only [Pi.smul_apply, Prod.smul_fst, qTgtVec, qTgtEval]
        rw [Finset.sum_congr rfl fun c _ ↦ by rw [singleV_apply_self R (graphRaw R i) 6]]
        simp [Pi.single_apply]
      · rw [hx v hv, Finset.sum_apply]
        exact (Finset.sum_eq_zero fun u _ ↦ by rw [Pi.smul_apply, qTgtVec, singleV_apply_ne R (graphRaw R i) hv, smul_zero]).symm
    rw [heq, map_sum]; exact Finset.sum_eq_zero fun u _ ↦ by rw [map_smul, hk2_q isX u, smul_zero]
  have habv_kron1_pp : ∀ (b1 : Bool) (w : Fin 2) (k : Fin 3) u,
      p1AVal (gBlocksToP1Var R i j s b) (pA R (.abv ⟨w.1, by omega⟩ k) rfl)
        ((graphRaw R i).labelEnd (.kron 1 b1) (ppTgtVec R i u)) = 0 := fun b1 w k u ↦ by
    cases b1
    · rw [(labelEnd_kron1_ppTgt R i u).2]
      rcases i with _ | _ | _ | m
      · exact habv_pp w k _
      · exact habv_pp w k _
      · exact u.elim0
      · dsimp only; split_ifs
        · exact habv_pp w k _
        · exact map_zero _
    · rw [(labelEnd_kron1_ppTgt R i u).1]
      rcases i with _ | _ | _ | m
      · exact habv_pp w k _
      · exact habv_pp w k _
      · exact u.elim0
      · dsimp only; split_ifs
        · exact habv_pp w k _
        · exact map_zero _
  have hrel2_kron1_pp : ∀ (b1 : Bool) u,
      p1AVal (gBlocksToP1Var R i j s b) (pA R .rel2 rfl)
        ((graphRaw R i).labelEnd (.kron 1 b1) (ppTgtVec R i u)) = 0 := fun b1 u ↦ by
    cases b1
    · rw [(labelEnd_kron1_ppTgt R i u).2]
      rcases i with _ | _ | _ | m
      · exact hrel2_pp _
      · exact hrel2_pp _
      · exact u.elim0
      · dsimp only; split_ifs
        · exact hrel2_pp _
        · exact map_zero _
    · rw [(labelEnd_kron1_ppTgt R i u).1]
      rcases i with _ | _ | _ | m
      · exact hrel2_pp _
      · exact hrel2_pp _
      · exact u.elim0
      · dsimp only; split_ifs
        · exact hrel2_pp _
        · exact map_zero _
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (gCoreP_d_qu_of_zero R cp hqu)
  -- 1. `rel2P`
  · refine Prod.ext (funext fun h ↦ funext fun u ↦ funext fun v ↦ ?_)
      (funext fun h ↦ funext fun u ↦ funext fun v ↦ ?_)
    · rw [gCorePComplex_d_eq, gBlocks_d_rel2P R b h u v, p1AVal_d_pA R _ .rel2 rfl (ppSrcVec_mem R i u)]
      have hv6 : p1VVal (gBlocksToP1Var R i j s b) ((graphRaw R i).labelEnd .rel2 (ppSrcVec R i u)) = 0 :=
        hvVal_qTgt _ fun w hw ↦ (graphRaw R i).labelEnd_apply_ne hw _
      have hdot0 : ∀ (k : Fin 3),
          p1AVal (gBlocksToP1Var R i j s b) (pA R (.abv 0 k) rfl * at_ R * pA R (.q 0 k) rfl) (ppSrcVec R i u) = 0 :=
        fun k ↦ by
          have hab : p1AVal (gBlocksToP1Var R i j s b) (pA R (.abv 0 k) rfl) (ppSrcVec R i u) = 0 := habv_pp 0 k u
          rw [p1AVal_mul_path, p1AVal_mul_path, map_add]
          simp only [P1ZeroDiffRaw.action_pA, hab, p1AVal_gBlocks_t_zero, LinearMap.zero_apply,
            map_zero, add_zero, zero_add]
          rw [map_mul, MulOpposite.unop_mul, mul_apply_eq_comp, P1ZeroDiffRaw.action_pA, P1ZeroDiffRaw.action_pA]
          exact haVal_q 0 k _ fun v hv ↦ (graphRaw R i).labelEnd_apply_ne (l := .t) hv _
      have hdot1 : ∀ (k : Fin 3),
          p1AVal (gBlocksToP1Var R i j s b) (pA R (.abv 1 k) rfl * at_ R * pA R (.q 1 k) rfl) (ppSrcVec R i u) = 0 :=
        fun k ↦ by
          have hab : p1AVal (gBlocksToP1Var R i j s b) (pA R (.abv 1 k) rfl) (ppSrcVec R i u) = 0 := habv_pp 1 k u
          rw [p1AVal_mul_path, p1AVal_mul_path, map_add]
          simp only [P1ZeroDiffRaw.action_pA, hab, p1AVal_gBlocks_t_zero, LinearMap.zero_apply,
            map_zero, add_zero, zero_add]
          rw [map_mul, MulOpposite.unop_mul, mul_apply_eq_comp, P1ZeroDiffRaw.action_pA, P1ZeroDiffRaw.action_pA]
          exact haVal_q 1 k _ fun v hv ↦ (graphRaw R i).labelEnd_apply_ne (l := .t) hv _
      rw [hppSrc0, hv6, map_zero, sub_self, zero_add]
      dsimp only [p1LabelBoundary, dot3]
      rw [p1AVal_sub_path, p1AVal_gBlocks_dot4_cV_zero, sub_zero,
        p1AVal_add_path, p1AVal_add_path, p1AVal_add_path, p1AVal_add_path, p1AVal_add_path]
      dsimp only [aa, ab, aq0, aq1]
      rw [hdot0 0, hdot0 1, hdot0 2, hdot1 0, hdot1 1, hdot1 2]
      simp only [add_zero, smul_zero, qTgtEval_zero]; rfl
    · rw [gCorePComplex_d_eq, gBlocks_d_rel2SP R b h u v, p1AVal_d_pA R _ .rel2S rfl (ppTgtVec_mem R i u)]
      simp only [labelEnd_rel2S_zero, LinearMap.zero_apply, map_zero, sub_self, zero_add]
      have hr2_term : ∀ b1 b2 : Bool,
          p1AVal (gBlocksToP1Var R i j s b)
            (pA R (.kron 1 b1) rfl * ar2 R * pA R (.kron 2 b2) rfl) (ppTgtVec R i u) = 0 := fun b1 b2 ↦ by
        rw [p1AVal_mul_path, p1AVal_mul_path, map_add]
        simp only [P1ZeroDiffRaw.action_pA, hk1_pp b1 u, map_zero, hrel2_kron1_pp b1 u, add_zero, zero_add]
        rw [map_mul, MulOpposite.unop_mul, mul_apply_eq_comp, P1ZeroDiffRaw.action_pA, P1ZeroDiffRaw.action_pA]
        exact haVal_k2 b2 _ fun v hv ↦ (graphRaw R i).labelEnd_apply_ne (l := .rel2) hv _
      have htele_a0 : ∀ (kR : Fin 4) (kQ : Fin 3) (bQ : Bool),
          p1AVal (gBlocksToP1Var R i j s b)
            (pA R (.abvR 0 kR) rfl * at_ R * pA R (.q 0 kQ) rfl * pA R (.kron 2 bQ) rfl)
            (ppTgtVec R i u) = 0 := fun kR kQ bQ ↦ by
        have habR : p1AVal (gBlocksToP1Var R i j s b) (pA R (.abvR 0 kR) rfl) (ppTgtVec R i u) = 0 := habvR_pp 0 kR u
        rw [p1AVal_mul_path, p1AVal_mul_path, p1AVal_mul_path, map_add, map_add]
        simp only [P1ZeroDiffRaw.action_pA, habR, p1AVal_gBlocks_t_zero, LinearMap.zero_apply,
          map_zero, add_zero, zero_add]
        simp only [map_mul, MulOpposite.unop_mul, mul_apply_eq_comp, P1ZeroDiffRaw.action_pA]
        have hq0' : p1AVal (gBlocksToP1Var R i j s b) (pA R (.q 0 kQ) rfl)
            ((graphRaw R i).labelEnd .t ((graphRaw R i).labelEnd (.abvR 0 kR) (ppTgtVec R i u))) = 0 :=
          haVal_q 0 kQ _ fun v hv ↦ (graphRaw R i).labelEnd_apply_ne (l := .t) hv _
        rw [hq0']; simp only [zero_add, add_zero, map_zero]
        exact haVal_k2 bQ _ fun v hv ↦ (graphRaw R i).labelEnd_apply_ne (l := .q 0 kQ) hv _
      have htele_a1 : ∀ (kR : Fin 4) (kQ : Fin 3) (bQ : Bool),
          p1AVal (gBlocksToP1Var R i j s b)
            (pA R (.abvR 1 kR) rfl * at_ R * pA R (.q 1 kQ) rfl * pA R (.kron 2 bQ) rfl)
            (ppTgtVec R i u) = 0 := fun kR kQ bQ ↦ by
        have habR : p1AVal (gBlocksToP1Var R i j s b) (pA R (.abvR 1 kR) rfl) (ppTgtVec R i u) = 0 := habvR_pp 1 kR u
        rw [p1AVal_mul_path, p1AVal_mul_path, p1AVal_mul_path, map_add, map_add]
        simp only [P1ZeroDiffRaw.action_pA, habR, p1AVal_gBlocks_t_zero, LinearMap.zero_apply,
          map_zero, add_zero, zero_add]
        simp only [map_mul, MulOpposite.unop_mul, mul_apply_eq_comp, P1ZeroDiffRaw.action_pA]
        have hq0' : p1AVal (gBlocksToP1Var R i j s b) (pA R (.q 1 kQ) rfl)
            ((graphRaw R i).labelEnd .t ((graphRaw R i).labelEnd (.abvR 1 kR) (ppTgtVec R i u))) = 0 :=
          haVal_q 1 kQ _ fun v hv ↦ (graphRaw R i).labelEnd_apply_ne (l := .t) hv _
        rw [hq0']; simp only [zero_add, add_zero, map_zero]
        exact haVal_k2 bQ _ fun v hv ↦ (graphRaw R i).labelEnd_apply_ne (l := .q 1 kQ) hv _
      have htele_b0 : ∀ (kA : Fin 3) (kQR : Fin 2),
          p1AVal (gBlocksToP1Var R i j s b)
            (pA R (.kron 1 true) rfl * pA R (.abv 0 kA) rfl * at_ R * pA R (.qR 0 kQR) rfl)
            (ppTgtVec R i u) = 0 := fun kA kQR ↦ by
        have habk : p1AVal (gBlocksToP1Var R i j s b) (pA R (.abv 0 kA) rfl)
            ((graphRaw R i).labelEnd (.kron 1 true) (ppTgtVec R i u)) = 0 := habv_kron1_pp true 0 kA u
        rw [p1AVal_mul_path, p1AVal_mul_path, p1AVal_mul_path, map_add, map_add]
        simp only [P1ZeroDiffRaw.action_pA, hk1_pp true u, habk,
          p1AVal_gBlocks_t_zero, LinearMap.zero_apply, map_zero, add_zero, zero_add]
        simp only [map_mul, MulOpposite.unop_mul, mul_apply_eq_comp, P1ZeroDiffRaw.action_pA]
        exact haVal_qR 0 kQR _ fun v hv ↦ (graphRaw R i).labelEnd_apply_ne (l := .t) hv _
      have htele_b1 : ∀ (kA : Fin 3) (kQR : Fin 2),
          p1AVal (gBlocksToP1Var R i j s b)
            (pA R (.kron 1 true) rfl * pA R (.abv 1 kA) rfl * at_ R * pA R (.qR 1 kQR) rfl)
            (ppTgtVec R i u) = 0 := fun kA kQR ↦ by
        have habk : p1AVal (gBlocksToP1Var R i j s b) (pA R (.abv 1 kA) rfl)
            ((graphRaw R i).labelEnd (.kron 1 true) (ppTgtVec R i u)) = 0 := habv_kron1_pp true 1 kA u
        rw [p1AVal_mul_path, p1AVal_mul_path, p1AVal_mul_path, map_add, map_add]
        simp only [P1ZeroDiffRaw.action_pA, hk1_pp true u, habk,
          p1AVal_gBlocks_t_zero, LinearMap.zero_apply, map_zero, add_zero, zero_add]
        simp only [map_mul, MulOpposite.unop_mul, mul_apply_eq_comp, P1ZeroDiffRaw.action_pA]
        exact haVal_qR 1 kQR _ fun v hv ↦ (graphRaw R i).labelEnd_apply_ne (l := .t) hv _
      dsimp only [p1LabelBoundary]
      rw [p1AVal_sub_path, p1AVal_sub_path, p1AVal_sub_path, p1AVal_gBlocks_tele4_cV_zero, sub_zero,
        p1AVal_add_path]
      dsimp only [tele3, xR, yR, xQ, yQ, aa, ab, aaR, abR, aq0, aq1, aq0R, aq1R]
      simp only [p1AVal_sub_path, p1AVal_add_path, hr2_term false true, hr2_term true false,
        htele_a0, htele_a1, htele_b0, htele_b1]
      simp only [add_zero, sub_self, smul_zero, qSrcEval_zero]; rfl
  -- 2. `(aP, bP)`
  · refine Prod.ext
      (Prod.ext (funext fun h ↦ funext fun k ↦ funext fun u ↦ ?_) (funext fun h ↦ funext fun k ↦ funext fun u ↦ ?_))
      (Prod.ext (funext fun h ↦ funext fun k ↦ funext fun u ↦ ?_) (funext fun h ↦ funext fun k ↦ funext fun u ↦ ?_))
    · rw [gCorePComplex_d_eq, (gBlocks_d_aP R b h k u).1, p1AVal_d_pA R _ (.abv 0 k) rfl (ppSrcVec_mem R i u)]
      have he4 : p1VVal (gBlocksToP1Var R i j s b) ((graphRaw R i).labelEnd (.abv 0 k) (ppSrcVec R i u)) = 0 :=
        hvVal_e _ fun w hw ↦ (graphRaw R i).labelEnd_apply_ne hw _
      rw [hppSrc0, he4, map_zero, sub_self, p1LabelBoundary, p1AVal_zero_path]
      simp only [add_zero, smul_zero, eEval_zero]; rfl
    · rw [gCorePComplex_d_eq, (gBlocks_d_aRP R b h k u).1, p1AVal_d_pA R _ (.abvR 0 k) rfl (ppTgtVec_mem R i u)]
      have he4 : p1VVal (gBlocksToP1Var R i j s b) ((graphRaw R i).labelEnd (.abvR 0 k) (ppTgtVec R i u)) = 0 :=
        hvVal_e _ fun w hw ↦ (graphRaw R i).labelEnd_apply_ne hw _
      have hterm : ∀ (b1 : Bool) (k' : Fin 3),
          p1AVal (gBlocksToP1Var R i j s b) (pA R (.kron 1 b1) rfl * pA R (.abv 0 k') rfl) (ppTgtVec R i u) = 0 := fun b1 k' ↦ by
        rw [p1AVal_mul_path, P1ZeroDiffRaw.action_pA, hk1_pp b1 u, map_zero, add_zero]
        exact habv_kron1_pp b1 0 k' u
      rw [hppTgt0, he4, map_zero, sub_self, zero_add]
      fin_cases k <;> (simp only [p1LabelBoundary, xR, yR, aa, p1AVal_sub_path, hterm, sub_self, smul_zero, eEval_zero]; rfl)
    · rw [gCorePComplex_d_eq, (gBlocks_d_aP R b h k u).2, p1AVal_d_pA R _ (.abv 1 k) rfl (ppSrcVec_mem R i u)]
      have he4 : p1VVal (gBlocksToP1Var R i j s b) ((graphRaw R i).labelEnd (.abv 1 k) (ppSrcVec R i u)) = 0 :=
        hvVal_e _ fun w hw ↦ (graphRaw R i).labelEnd_apply_ne hw _
      rw [hppSrc0, he4, map_zero, sub_self, p1LabelBoundary, p1AVal_zero_path]
      simp only [add_zero, smul_zero, eEval_zero]; rfl
    · rw [gCorePComplex_d_eq, (gBlocks_d_aRP R b h k u).2, p1AVal_d_pA R _ (.abvR 1 k) rfl (ppTgtVec_mem R i u)]
      have he4 : p1VVal (gBlocksToP1Var R i j s b) ((graphRaw R i).labelEnd (.abvR 1 k) (ppTgtVec R i u)) = 0 :=
        hvVal_e _ fun w hw ↦ (graphRaw R i).labelEnd_apply_ne hw _
      have hterm : ∀ (b1 : Bool) (k' : Fin 3),
          p1AVal (gBlocksToP1Var R i j s b) (pA R (.kron 1 b1) rfl * pA R (.abv 1 k') rfl) (ppTgtVec R i u) = 0 := fun b1 k' ↦ by
        rw [p1AVal_mul_path, P1ZeroDiffRaw.action_pA, hk1_pp b1 u, map_zero, add_zero]
        exact habv_kron1_pp b1 1 k' u
      rw [hppTgt0, he4, map_zero, sub_self, zero_add]
      fin_cases k <;> (simp only [p1LabelBoundary, xR, yR, ab, p1AVal_sub_path, hterm, sub_self, smul_zero, eEval_zero]; rfl)
  -- 3. `rPP`
  · rw [gCoreP_d_rPP_eq, hrPP, map_zero, smul_zero]; rfl

/-- Twist of `pBlock` into `hP` (`h1` component) inside `gPHComplex` (`rPP = 0`). -/
def hP1FromP (i j : ℕ) {s : ℤ}
    (pB : (kronRHomComplex R (.pKind i) (.pKind j)).X s)
    (h : PLift (s + 1 = 1 + (KronKind.pPrimeKind j).deg - (KronKind.pKind i).deg))
    (u : Fin (KronKind.pKind i).dimSrc) (v : Fin (KronKind.pPrimeKind j).dimTgt) : R :=
  match j, pB, h, v with
  | 0, pB, h, v => (0 - (KronKind.pKind i).deg).negOnePow •
      (pB.1 ⟨by have := h.down; dsimp [KronKind.pPrimeKind, KronKind.pKind, KronKind.deg] at *; omega⟩).2 u v
  | 1, pB, h, v => (0 - (KronKind.pKind i).deg).negOnePow •
      (pB.1 ⟨by have := h.down; dsimp [KronKind.pPrimeKind, KronKind.pKind, KronKind.deg] at *; omega⟩).2 u v
  | 2, _, _, v => v.elim0
  | m + 3, pB, h, v => (1 - (KronKind.pKind i).deg).negOnePow •
      (pB.1 ⟨by have := h.down; dsimp [KronKind.pPrimeKind, KronKind.pKind, KronKind.deg] at *; omega⟩).2 u v

/-- Twist of `pBlock` into `hP` (`h0` component) inside `gPHComplex` (`rPP = 0`). -/
def hP0FromP (i j : ℕ) {s : ℤ}
    (pB : (kronRHomComplex R (.pKind i) (.pKind j)).X s)
    (h : PLift (s + 1 = 1 + (KronKind.pPrimeKind j).deg - (KronKind.pKind i).deg + 1))
    (u : Fin (KronKind.pKind i).dimTgt) (v : Fin (KronKind.pPrimeKind j).dimSrc) : R :=
  match j, pB, h, v with
  | 0, pB, h, v =>
      let hs2 : s = (KronKind.pKind 0).deg - (KronKind.pKind i).deg + 1 := by
        have := h.down; dsimp [KronKind.pPrimeKind, KronKind.pKind, KronKind.deg] at *; omega
      (1 + (KronKind.pPrimeKind 0).deg).negOnePow •
        (polyMulX R 2 ((pB.2 ⟨hs2⟩).2 u) v - polyMulY R 2 ((pB.2 ⟨hs2⟩).1 u) v)
  | 1, pB, h, v =>
      let hs2 : s = (KronKind.pKind 1).deg - (KronKind.pKind i).deg + 1 := by
        have := h.down; dsimp [KronKind.pPrimeKind, KronKind.pKind, KronKind.deg] at *; omega
      (1 + (KronKind.pPrimeKind 1).deg).negOnePow •
        (polyMulX R 1 ((pB.2 ⟨hs2⟩).2 u) v - polyMulY R 1 ((pB.2 ⟨hs2⟩).1 u) v)
  | 2, pB, h, _ =>
      let hs1 : s = (KronKind.pKind 2).deg - (KronKind.pKind i).deg := by
        have := h.down; dsimp [KronKind.pPrimeKind, KronKind.pKind, KronKind.deg] at *; omega
      (1 - (KronKind.pKind i).deg).negOnePow • (pB.1 ⟨hs1⟩).1 u 0
  | m + 3, pB, h, v =>
      let hs2 : s = (KronKind.pKind (m + 3)).deg - (KronKind.pKind i).deg + 1 := by
        have := h.down; dsimp [KronKind.pPrimeKind, KronKind.pKind, KronKind.deg] at *; omega
      (1 + (KronKind.pPrimeKind (m + 3)).deg).negOnePow •
        (dualMulX R m ((pB.2 ⟨hs2⟩).2 u) v - dualMulY R m ((pB.2 ⟨hs2⟩).1 u) v)

lemma hP1FromP_zero (i j : ℕ) {s : ℤ} (h) (u) (v) :
    hP1FromP R i j (0 : (kronRHomComplex R (.pKind i) (.pKind j)).X s) h u v = 0 := by
  rcases j with _ | _ | _ | m
  · change _ • (0 : R) = 0; exact smul_zero _
  · change _ • (0 : R) = 0; exact smul_zero _
  · exact v.elim0
  · change _ • (0 : R) = 0; exact smul_zero _

lemma hP0FromP_zero (i j : ℕ) {s : ℤ} (h) (u) (v) :
    hP0FromP R i j (0 : (kronRHomComplex R (.pKind i) (.pKind j)).X s) h u v = 0 := by
  rcases j with _ | _ | _ | m
  · change _ • (polyMulX R 2 0 v - polyMulY R 2 0 v) = 0; simp [map_zero]
  · change _ • (polyMulX R 1 0 v - polyMulY R 1 0 v) = 0; simp [map_zero]
  · change _ • (0 : R) = 0; exact smul_zero _
  · change _ • (dualMulX R m 0 v - dualMulY R m 0 v) = 0; simp [map_zero]

/-- Exact `hP` differential inside `gPHComplex` (i.e. on `cp = ((hP, pBlock), 0)`). -/
lemma gCoreP_d_hP_of_rPP_zero {i j : ℕ} {s : ℤ} (hP_pB : GPHX R i j s) :
    ((gCorePComplex R i j).d s (hP_pB, 0)).1.1 =
      (fun h u v ↦ hP1FromP R i j hP_pB.2 h u v,
       fun h u v ↦ (1 + (KronKind.pPrimeKind j).deg).negOnePow •
          kronBilinOp R (.pKind i) (.pPrimeKind j) (hP_pB.1.1 ⟨by have := h.down; omega⟩) u v +
          hP0FromP R i j hP_pB.2 h u v) := by
  let b : GBlocksX R i j s := ((0, 0), (0, (hP_pB, 0)))
  have hppTgt_v0 : ∀ u v, ppTgtEval R j (p1VVal (gBlocksToP1Var R i j s b) (ppTgtVec R i u)) v = 0 := fun u v ↦ by
    rw [ppTgtEval_vVal_ppTgt]; split_ifs <;> rfl
  have hppSrc_v0 : ∀ u v, ppSrcEval R j (p1VVal (gBlocksToP1Var R i j s b) (ppSrcVec R i u)) v = 0 := fun u v ↦ by
    rw [ppSrcEval_vVal_ppSrc]; split_ifs <;> rfl
  have hppSrc_k1_0 : ∀ isX u v, ppSrcEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R (.kron 1 isX) rfl) (ppTgtVec R i u)) v = 0 :=
    fun isX u v ↦ by rw [ppSrcEval_aVal_kron1_pp]; split_ifs <;> rfl
  refine Prod.ext (funext fun h ↦ funext fun u ↦ funext fun v ↦ ?_)
    (funext fun h ↦ funext fun u ↦ funext fun v ↦ ?_)
  · have hs : s = (KronKind.pPrimeKind j).deg - (KronKind.pKind i).deg := by have := h.down; omega
    rw [gCorePComplex_d_eq, gBlocks_d_hP1 R b h u v, p1AVal_d_pA R _ .h1 rfl (pSrcVec_mem R i u)]
    simp only [p1LabelBoundary, p1AVal_zero_path, smul_zero, add_zero, gradedSign_smul_eq,
      ppTgtEval_zsmul, ppTgtEval_sub]
    have hsub0 : ppTgtEval R j (p1VVal (gBlocksToP1Var R i j s b) ((graphRaw R i).labelEnd .h1 (pSrcVec R i u))) v = 0 := by
      rw [labelEnd_h1_pSrc]
      rcases i with _ | _ | _ | m
      · exact hppTgt_v0 u v
      · exact hppTgt_v0 u v
      · exact u.elim0
      · exact hppTgt_v0 u v
    rw [hsub0, sub_zero, ppTgtEval_labelEnd_h1]
    rcases j with _ | _ | _ | m
    · dsimp only [hP1FromP]
      have hgs : s.negOnePow = (0 - (KronKind.pKind i).deg).negOnePow := congrArg Int.negOnePow hs
      rw [pSrcEval_vVal_pSrc, dif_tB (by dsimp [KronKind.pPrimeKind, KronKind.pKind, KronKind.deg] at hs ⊢; omega), hgs]
    · dsimp only [hP1FromP]
      have hgs : s.negOnePow = (0 - (KronKind.pKind i).deg).negOnePow := congrArg Int.negOnePow hs
      rw [pSrcEval_vVal_pSrc, dif_tB (by dsimp [KronKind.pPrimeKind, KronKind.pKind, KronKind.deg] at hs ⊢; omega), hgs]
    · exact v.elim0
    · dsimp only [hP1FromP]
      have hgs : s.negOnePow = (1 - (KronKind.pKind i).deg).negOnePow := congrArg Int.negOnePow hs
      rw [pSrcEval_vVal_pSrc, dif_tB (by dsimp [KronKind.pPrimeKind, KronKind.pKind, KronKind.deg] at hs ⊢; omega), hgs]
  · have hs : s = 1 + (KronKind.pPrimeKind j).deg - (KronKind.pKind i).deg := by have := h.down; omega
    rw [gCorePComplex_d_eq, gBlocks_d_hP0 R b h u v, p1AVal_d_pA R _ .h0 rfl (pTgtVec_mem R i u)]
    simp only [gradedSign_smul_eq, ppSrcEval_zsmul, ppSrcEval_add, ppSrcEval_sub]
    have hsub0 : ppSrcEval R j (p1VVal (gBlocksToP1Var R i j s b) ((graphRaw R i).labelEnd .h0 (pTgtVec R i u))) v = 0 := by
      rw [labelEnd_h0_pTgt]
      rcases i with _ | _ | _ | m
      · rw [map_zero, ppSrcEval_zero]
      · exact u.elim0
      · exact hppSrc_v0 0 v
      · rw [map_zero, ppSrcEval_zero]
    rw [hsub0, sub_zero]
    have hsign : s.negOnePow * (KronKind.pKind i).deg.negOnePow = (1 + (KronKind.pPrimeKind j).deg).negOnePow := by
      rw [← Int.negOnePow_add, show s + (KronKind.pKind i).deg = 1 + (KronKind.pPrimeKind j).deg by omega]
    rw [smul_add, smul_smul, hsign]
    have hterm : ∀ (bP bR : Bool),
        ppSrcEval R j (p1AVal (gBlocksToP1Var R i j s b)
          (pA R (.kron 0 bP) rfl * ah1 R * pA R (.kron 1 bR) rfl) (pTgtVec R i u)) v =
        (if bR then (KronKind.pPrimeKind j).xAct R else (KronKind.pPrimeKind j).yAct R)
          (ppTgtEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R .h1 rfl)
            ((graphRaw R i).labelEnd (.kron 0 bP) (pTgtVec R i u)))) v +
        (if bR then (KronKind.pPrimeKind j).xAct R else (KronKind.pPrimeKind j).yAct R)
          (ppTgtEval R j ((graphRaw R j).labelEnd .h1
            (p1AVal (gBlocksToP1Var R i j s b) (pA R (.kron 0 bP) rfl) (pTgtVec R i u)))) v := fun bP bR ↦ by
      rw [p1AVal_mul_path, ppSrcEval_add, p1AVal_mul_path, map_add, ppSrcEval_add]
      simp only [P1ZeroDiffRaw.action_pA, map_mul, MulOpposite.unop_mul, mul_apply_eq_comp]
      have hk10 : ppSrcEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R (.kron 1 bR) rfl)
          ((graphRaw R i).labelEnd .h1 ((graphRaw R i).labelEnd (.kron 0 bP) (pTgtVec R i u)))) v = 0 := by
        cases bP
        · rw [(labelEnd_kron0_pTgt R i u).2]
          rcases i with _ | _ | _ | m
          · rw [labelEnd_h1_pSrc]; exact hppSrc_k1_0 bR _ v
          · exact u.elim0
          · simp only [Fin.val_eq_zero, lt_self_iff_false, ↓reduceDIte, map_zero, ppSrcEval_zero]
          · dsimp only; by_cases hu : 0 < u.1
            · rw [dif_tB hu, labelEnd_h1_pSrc]; exact hppSrc_k1_0 bR _ v
            · rw [dif_fB hu, map_zero, map_zero, ppSrcEval_zero]
        · rw [(labelEnd_kron0_pTgt R i u).1]
          rcases i with _ | _ | _ | m
          · rw [labelEnd_h1_pSrc]; exact hppSrc_k1_0 bR _ v
          · exact u.elim0
          · simp only [Fin.val_eq_zero, lt_self_iff_false, ↓reduceDIte, map_zero, ppSrcEval_zero]
          · dsimp only; by_cases hu : u.1 < m + 1
            · rw [dif_tB hu, labelEnd_h1_pSrc]; exact hppSrc_k1_0 bR _ v
            · rw [dif_fB hu, map_zero, map_zero, ppSrcEval_zero]
      rw [hk10, zero_add]
      cases bR
      · rw [(ppSrcEval_labelEnd_kron1 R j _ v).2, (ppSrcEval_labelEnd_kron1 R j _ v).2]; rfl
      · rw [(ppSrcEval_labelEnd_kron1 R j _ v).1, (ppSrcEval_labelEnd_kron1 R j _ v).1]; rfl
    have hbd0 : p1LabelBoundary (withPin := false) R .h0 =
        pA R (.kron 0 false) rfl * ah1 R * pA R (.kron 1 true) rfl -
        pA R (.kron 0 true) rfl * ah1 R * pA R (.kron 1 false) rfl := rfl
    have hbilin :
        ((KronKind.pPrimeKind j).xAct R
          (ppTgtEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R .h1 rfl)
            ((graphRaw R i).labelEnd (.kron 0 false) (pTgtVec R i u)))) v -
         (KronKind.pPrimeKind j).yAct R
          (ppTgtEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R .h1 rfl)
            ((graphRaw R i).labelEnd (.kron 0 true) (pTgtVec R i u)))) v) =
        kronBilinOp R (.pKind i) (.pPrimeKind j) (hP_pB.1.1 ⟨by omega⟩) u v := by
      rcases i with _ | _ | m
      · rw [(labelEnd_kron0_pTgt R 0 u).2, (labelEnd_kron0_pTgt R 0 u).1]
        have h1 : ppTgtEval R j (p1AVal (gBlocksToP1Var R 0 j s b) (pA R .h1 rfl) (pSrcVec R 0 u.succ)) =
            hP_pB.1.1 ⟨by omega⟩ u.succ := funext fun w ↦ by rw [ppTgtEval_aVal_h1, dif_tB (by omega)]
        have h2 : ppTgtEval R j (p1AVal (gBlocksToP1Var R 0 j s b) (pA R .h1 rfl) (pSrcVec R 0 u.castSucc)) =
            hP_pB.1.1 ⟨by omega⟩ u.castSucc := funext fun w ↦ by rw [ppTgtEval_aVal_h1, dif_tB (by omega)]
        rw [h1, h2]; dsimp only [kronBilinOp, LinearMap.coe_mk, AddHom.coe_mk, KronKind.pKind]
        rw [finLinEquiv_symm_poly_yAct, finLinEquiv_symm_poly_xAct]
      · exact u.elim0
      · rw [(labelEnd_kron0_pTgt R (m + 2) u).2, (labelEnd_kron0_pTgt R (m + 2) u).1]
        dsimp only [kronBilinOp, LinearMap.coe_mk, AddHom.coe_mk, KronKind.pKind]
        rw [finLinEquiv_symm_dual_yAct, finLinEquiv_symm_dual_xAct]
        have hzero : ppTgtEval R j 0 = 0 := funext (ppTgtEval_zero R j)
        congr 1
        · by_cases hu : 0 < u.1
          · rw [dif_tB hu, dif_tB hu]
            have h1 : ppTgtEval R j (p1AVal (gBlocksToP1Var R (m + 2) j s b) (pA R .h1 rfl)
                (pSrcVec R (m + 2) ⟨u.1 - 1, by have := u.2; dsimp [KronKind.pKind, KronKind.dimTgt, KronKind.dimSrc] at *; omega⟩)) =
                hP_pB.1.1 ⟨by omega⟩ ⟨u.1 - 1, by have := u.2; dsimp [KronKind.pKind, KronKind.dimTgt, KronKind.dimSrc] at *; omega⟩ :=
              funext fun w ↦ by rw [ppTgtEval_aVal_h1, dif_tB (by omega)]
            rw [h1]
          · rw [dif_fB hu, dif_fB hu, map_zero, hzero, map_zero]
        · by_cases hu : u.1 < m
          · rw [dif_tB hu, dif_tB hu]
            have h2 : ppTgtEval R j (p1AVal (gBlocksToP1Var R (m + 2) j s b) (pA R .h1 rfl)
                (pSrcVec R (m + 2) ⟨u.1, hu⟩)) = hP_pB.1.1 ⟨by omega⟩ ⟨u.1, hu⟩ :=
              funext fun w ↦ by rw [ppTgtEval_aVal_h1, dif_tB (by omega)]
            rw [h2]
          · rw [dif_fB hu, dif_fB hu, map_zero, hzero, map_zero]
    rw [hbd0, p1AVal_sub_path, ppSrcEval_sub, hterm false true, hterm true false]
    simp only [↓reduceIte, Bool.false_eq_true]
    have hrearr : ∀ a1 b1 a2 b2 : R, (a1 + b1) - (a2 + b2) = (a1 - a2) + (b1 - b2) := fun _ _ _ _ ↦ by ring
    rw [hrearr, hbilin, smul_add, ppSrcEval_labelEnd_h0]
    rcases j with _ | _ | _ | m
    · dsimp only [hP0FromP]
      rw [smul_zero, zero_add]
      congr 1; congr 1
      have hky : ppTgtEval R 0 ((graphRaw R 0).labelEnd .h1
          (p1AVal (gBlocksToP1Var R i 0 s b) (pA R (.kron 0 false) rfl) (pTgtVec R i u))) =
          (hP_pB.2.2 ⟨by dsimp [KronKind.pPrimeKind, KronKind.pKind, KronKind.deg] at hs ⊢; omega⟩).2 u :=
        funext fun w ↦ by
          rw [ppTgtEval_labelEnd_h1]; dsimp only
          rw [pSrcEval_aVal_kron0, dif_tB (by dsimp [KronKind.pPrimeKind, KronKind.pKind, KronKind.deg] at hs ⊢; omega)]; rfl
      have hkx : ppTgtEval R 0 ((graphRaw R 0).labelEnd .h1
          (p1AVal (gBlocksToP1Var R i 0 s b) (pA R (.kron 0 true) rfl) (pTgtVec R i u))) =
          (hP_pB.2.2 ⟨by dsimp [KronKind.pPrimeKind, KronKind.pKind, KronKind.deg] at hs ⊢; omega⟩).1 u :=
        funext fun w ↦ by
          rw [ppTgtEval_labelEnd_h1]; dsimp only
          rw [pSrcEval_aVal_kron0, dif_tB (by dsimp [KronKind.pPrimeKind, KronKind.pKind, KronKind.deg] at hs ⊢; omega)]; rfl
      rw [hky, hkx]; rfl
    · dsimp only [hP0FromP]
      rw [smul_zero, zero_add]
      congr 1; congr 1
      have hky : ppTgtEval R 1 ((graphRaw R 1).labelEnd .h1
          (p1AVal (gBlocksToP1Var R i 1 s b) (pA R (.kron 0 false) rfl) (pTgtVec R i u))) =
          (hP_pB.2.2 ⟨by dsimp [KronKind.pPrimeKind, KronKind.pKind, KronKind.deg] at hs ⊢; omega⟩).2 u :=
        funext fun w ↦ by
          rw [ppTgtEval_labelEnd_h1]; dsimp only
          rw [pSrcEval_aVal_kron0, dif_tB (by dsimp [KronKind.pPrimeKind, KronKind.pKind, KronKind.deg] at hs ⊢; omega)]; rfl
      have hkx : ppTgtEval R 1 ((graphRaw R 1).labelEnd .h1
          (p1AVal (gBlocksToP1Var R i 1 s b) (pA R (.kron 0 true) rfl) (pTgtVec R i u))) =
          (hP_pB.2.2 ⟨by dsimp [KronKind.pPrimeKind, KronKind.pKind, KronKind.deg] at hs ⊢; omega⟩).1 u :=
        funext fun w ↦ by
          rw [ppTgtEval_labelEnd_h1]; dsimp only
          rw [pSrcEval_aVal_kron0, dif_tB (by dsimp [KronKind.pPrimeKind, KronKind.pKind, KronKind.deg] at hs ⊢; omega)]; rfl
      rw [hky, hkx]; rfl
    · dsimp only [hP0FromP]
      have hz0 : ppTgtEval R 2 ((graphRaw R 2).labelEnd .h1
          (p1AVal (gBlocksToP1Var R i 2 s b) (pA R (.kron 0 false) rfl) (pTgtVec R i u))) = 0 :=
        funext fun w ↦ w.elim0
      have hz1 : ppTgtEval R 2 ((graphRaw R 2).labelEnd .h1
          (p1AVal (gBlocksToP1Var R i 2 s b) (pA R (.kron 0 true) rfl) (pTgtVec R i u))) = 0 :=
        funext fun w ↦ w.elim0
      rw [hz0, hz1, map_zero, map_zero, Pi.zero_apply, sub_self, smul_zero, add_zero,
        pTgtEval_vVal_pTgt, dif_tB (by dsimp [KronKind.pPrimeKind, KronKind.pKind, KronKind.deg] at hs ⊢; omega)]
      have hgs : s.negOnePow = (1 - (KronKind.pKind i).deg).negOnePow := by
        dsimp [KronKind.pPrimeKind, KronKind.deg] at hs; rw [hs]
      rw [hgs, add_comm]
    · dsimp only [hP0FromP]
      rw [smul_zero, zero_add]
      congr 1; congr 1
      have hky : ppTgtEval R (m + 3) ((graphRaw R (m + 3)).labelEnd .h1
          (p1AVal (gBlocksToP1Var R i (m + 3) s b) (pA R (.kron 0 false) rfl) (pTgtVec R i u))) =
          (hP_pB.2.2 ⟨by dsimp [KronKind.pPrimeKind, KronKind.pKind, KronKind.deg] at hs ⊢; omega⟩).2 u :=
        funext fun w ↦ by
          rw [ppTgtEval_labelEnd_h1]; dsimp only
          rw [pSrcEval_aVal_kron0, dif_tB (by dsimp [KronKind.pPrimeKind, KronKind.pKind, KronKind.deg] at hs ⊢; omega)]; rfl
      have hkx : ppTgtEval R (m + 3) ((graphRaw R (m + 3)).labelEnd .h1
          (p1AVal (gBlocksToP1Var R i (m + 3) s b) (pA R (.kron 0 true) rfl) (pTgtVec R i u))) =
          (hP_pB.2.2 ⟨by dsimp [KronKind.pPrimeKind, KronKind.pKind, KronKind.deg] at hs ⊢; omega⟩).1 u :=
        funext fun w ↦ by
          rw [ppTgtEval_labelEnd_h1]; dsimp only
          rw [pSrcEval_aVal_kron0, dif_tB (by dsimp [KronKind.pPrimeKind, KronKind.pKind, KronKind.deg] at hs ⊢; omega)]; rfl
      rw [hky, hkx]; rfl

end GCorePFormulas

/-! ## Section 2: Splitting `gCorePComplex` and contracting `gPHComplex` (`gPHSDR`) -/

section GPHContract

/-- Carrier of the final quotient `GFinal = ((rel2_P, A_block), (Q_block, u))`. -/
abbrev GFinalX (i j : ℕ) (s : ℤ) : Type :=
  ((SDR.twoTermComplex (R := R) (2 + 0 - (KronKind.pPrimeKind i).deg)
      (kronBilinOp R (KronKind.pPrimeKind i) (.poly (j + 3)))).X s ×
    GABlockX R i j s) ×
  (GQBlockX R i j s × (SDR.singleComplex (R := R) 0 R).X s)

/-- Split `gCorePComplex` into subcomplex `GPH` and quotient `GFinal`. -/
def splitGCoreP (i j : ℕ) :
    SDR.SplitTwist (gCorePComplex R i j) (GPHX R i j) (GFinalX R i j) :=
  SDR.splitTwist (gCorePComplex R i j) (GPHX R i j) (GFinalX R i j)
    (fun _ ↦ LinearEquiv.refl R _)
    (fun _ ph ↦ gCoreP_d_final_of_zero R (ph, 0) rfl)

abbrev gPHComplex (i j : ℕ) : GradedComplex R :=
  ⟨GPHX R i j, (splitGCoreP R i j).dA, (splitGCoreP R i j).hdA⟩

abbrev gFinalComplex (i j : ℕ) : GradedComplex R :=
  ⟨GFinalX R i j, (splitGCoreP R i j).dB, (splitGCoreP R i j).hdB⟩

lemma gPHComplex_d_apply {i j : ℕ} {s : ℤ} (ph : GPHX R i j s) :
    (gPHComplex R i j).d s ph = ((gCorePComplex R i j).d s (ph, 0)).1 := rfl

lemma gFinalComplex_d_apply {i j : ℕ} {s : ℤ} (fin : GFinalX R i j s) :
    (gFinalComplex R i j).d s fin = ((gCorePComplex R i j).d s (0, fin)).2 := rfl

/-- Split `gPHComplex` into subcomplex `h_P` and quotient `P`. -/
def splitGPH (i j : ℕ) :
    SDR.SplitTwist (gPHComplex R i j)
      (SDR.twoTermComplex (R := R) (1 + (KronKind.pPrimeKind j).deg - (KronKind.pKind i).deg)
        (kronBilinOp R (.pKind i) (.pPrimeKind j))).X
      (kronRHomComplex R (.pKind i) (.pKind j)).X :=
  SDR.splitTwist (gPHComplex R i j) _ _
    (fun _ ↦ LinearEquiv.refl R _)
    (fun _ _ ↦ by
      change ((gCorePComplex R i j).d _ ((_, 0), 0)).1.2 = 0
      rw [gCoreP_d_pBlock_eq, map_zero, smul_zero])

abbrev gPHSubComplex (i j : ℕ) : GradedComplex R :=
  ⟨_, (splitGPH R i j).dA, (splitGPH R i j).hdA⟩

abbrev gPHQuotComplex (i j : ℕ) : GradedComplex R :=
  ⟨_, (splitGPH R i j).dB, (splitGPH R i j).hdB⟩

/-- Iso identifying `gPHSubComplex` with `twoTermComplex (kronBilinOp (pKind i) (pPrimeKind j))`. -/
def gPHSubIso (i j : ℕ) :
    GradedIso (gPHSubComplex R i j)
      (SDR.twoTermComplex (R := R) (1 + (KronKind.pPrimeKind j).deg - (KronKind.pKind i).deg)
        (kronBilinOp R (.pKind i) (.pPrimeKind j))) :=
  let εH : ℤˣ := (1 + (KronKind.pPrimeKind j).deg).negOnePow
  { e := fun _ ↦
      { toFun := fun p ↦ (p.1, εH • p.2)
        invFun := fun p ↦ (p.1, εH • p.2)
        left_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (by rcases Int.units_eq_one_or εH with h | h <;> simp [h])
        right_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (by rcases Int.units_eq_one_or εH with h | h <;> simp [h])
        map_add' := fun _ _ ↦ Prod.ext rfl (smul_add _ _ _)
        map_smul' := fun c p ↦ Prod.ext rfl (smul_comm εH c p.2) }
    comm := fun s hP ↦ by
      change (0, fun h ↦ kronBilinOp R (.pKind i) (.pPrimeKind j) (hP.1 _)) =
        (((gCorePComplex R i j).d s ((hP, 0), 0)).1.1.1, εH • ((gCorePComplex R i j).d s ((hP, 0), 0)).1.1.2)
      rw [gCoreP_d_hP_of_rPP_zero]
      refine Prod.ext (funext fun h ↦ funext fun u ↦ funext fun v ↦ (hP1FromP_zero R i j h u v).symm)
        (funext fun h ↦ funext fun u ↦ funext fun v ↦ ?_)
      change kronBilinOp R (.pKind i) (.pPrimeKind j) (hP.1 _) u v =
        εH • (εH • kronBilinOp R (.pKind i) (.pPrimeKind j) (hP.1 _) u v + hP0FromP R i j 0 h u v)
      rw [hP0FromP_zero, add_zero]
      rcases Int.units_eq_one_or εH with hε | hε <;> simp [hε] }

/-- Iso identifying `gPHQuotComplex` with `kronRHomComplex (pKind i) (pKind j)`. -/
def gPHQuotIso (i j : ℕ) :
    GradedIso (gPHQuotComplex R i j) (kronRHomComplex R (.pKind i) (.pKind j)) :=
  let εP : ℤˣ := ((KronKind.pKind j).deg - (KronKind.pKind i).deg).negOnePow
  { e := fun _ ↦
      { toFun := fun p ↦ (p.1, εP • p.2)
        invFun := fun p ↦ (p.1, εP • p.2)
        left_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (by rcases Int.units_eq_one_or εP with h | h <;> simp [h])
        right_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (by rcases Int.units_eq_one_or εP with h | h <;> simp [h])
        map_add' := fun _ _ ↦ Prod.ext rfl (smul_add _ _ _)
        map_smul' := fun c p ↦ Prod.ext rfl (smul_comm εP c p.2) }
    comm := fun s pB ↦ by
      change (0, fun h ↦ kronRHomOp R (.pKind i) (.pKind j) (pB.1 _)) =
        (((gCorePComplex R i j).d s ((0, pB), 0)).1.2.1, εP • ((gCorePComplex R i j).d s ((0, pB), 0)).1.2.2)
      rw [gCoreP_d_pBlock_eq]
      refine Prod.ext (funext fun _ ↦ (smul_zero _).symm) (funext fun _ ↦ ?_)
      change kronRHomOp R (.pKind i) (.pKind j) (pB.1 _) =
        εP • (εP • kronRHomOp R (.pKind i) (.pKind j) (pB.1 _))
      rcases Int.units_eq_one_or εP with hε | hε <;> simp [hε] }

/-- Helper: `LinearEquiv` for scalar multiplication by a unit `ε : ℤˣ` on `Fin n → R`. -/
def unitSmulEquiv (n : ℕ) (ε : ℤˣ) : (Fin n → R) ≃ₗ[R] (Fin n → R) where
  toFun f := ε • f
  invFun f := ε • f
  left_inv f := by rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  right_inv f := by rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  map_add' _ _ := smul_add _ _ _
  map_smul' c f := smul_comm ε c f

/-- Helper: `gPHSDR` in Case 1 (`j ≤ i`). -/
def gPHSDR_le (i j : ℕ) (hle : j ≤ i) : SDR (gPHComplex R i j) (GradedComplex.zero R) := by
  have hle_H : (KronKind.pKind i).grade ≤ (KronKind.pPrimeKind j).grade := by
    rw [KronKind.grade_pKind, KronKind.grade_pPrimeKind]; omega
  have hle_P : (KronKind.pKind i).grade ≤ (KronKind.pKind j).grade := by
    rw [KronKind.grade_pKind, KronKind.grade_pKind]; omega
  let eH0 : (Fin ((KronKind.pPrimeKind j).grade - (KronKind.pKind i).grade).toNat → R) ≃ₗ[R] (Fin (i - j + 1) → R) :=
    finFunCongr R R (by rw [KronKind.grade_pKind, KronKind.grade_pPrimeKind]; omega)
  let eH : GradedIso (SDR.singleComplex (R := R) 1 (Fin ((KronKind.pPrimeKind j).grade - (KronKind.pKind i).grade).toNat → R))
      (SDR.singleComplex (R := R) (0 + 1) (Fin (i - j + 1) → R)) :=
    { e := fun _ ↦
        { toFun := fun f h ↦ eH0 (f ⟨by have := h.down; omega⟩)
          invFun := fun g h ↦ eH0.symm (g ⟨by have := h.down; omega⟩)
          left_inv := fun _ ↦ funext fun _ ↦ eH0.symm_apply_apply _
          right_inv := fun _ ↦ funext fun _ ↦ eH0.apply_symm_apply _
          map_add' := fun _ _ ↦ funext fun _ ↦ map_add eH0 _ _
          map_smul' := fun _ _ ↦ funext fun _ ↦ map_smul eH0 _ _ }
      comm := fun _ _ ↦ funext fun _ ↦ (map_zero eH0).symm }
  let sH : SDR (gPHSubComplex R i j) (SDR.singleComplex (R := R) (0 + 1) (Fin (i - j + 1) → R)) :=
    ((SDR.ofIso (gPHSubIso R i j)).trans (kronBilinSDR_le R 1 (.pKind i) (.pPrimeKind j) hle_H)).trans (SDR.ofIso eH)
  let sP : SDR (gPHQuotComplex R i j) (SDR.singleComplex (R := R) 0 (Fin (i - j + 1) → R)) :=
    ((SDR.ofIso (gPHQuotIso R i j)).trans (kronRHomSDR_le R (.pKind i) (.pKind j) hle_P)).trans
      (SDR.ofIso (singleComplexIso 0 (finFunCongr R R (by rw [KronKind.grade_pKind, KronKind.grade_pKind]; omega))))
  let ε : ℤˣ := if j = 2 then -1 else 1
  refine splitTwistMergeEquivZero R (splitGPH R i j) 0 sH sP (unitSmulEquiv R (i - j + 1) ε) ?_
  apply LinearMap.ext; intro γ; funext d
  have htw := congrFun (twistSingleMap_mergedTwist R 0 sH sP (splitGPH R i j).δ γ) d
  rw [htw]
  let pB := sP.i 0 (fun _ ↦ γ)
  have hδ : (splitGPH R i j).δ 0 pB =
      (fun h u v ↦ hP1FromP R i j pB h u v, fun h u v ↦ hP0FromP R i j pB h u v) := by
    change ((gCorePComplex R i j).d 0 ((0, pB), 0)).1.1 = _
    rw [gCoreP_d_hP_of_rPP_zero]
    refine Prod.ext rfl (funext fun h ↦ funext fun u ↦ funext fun v ↦ ?_)
    change _ • kronBilinOp R (.pKind i) (.pPrimeKind j) 0 u v + _ = _
    rw [map_zero]; simp
  change sH.p (0 + 1) ((splitGPH R i j).δ 0 pB) ⟨rfl⟩ d = ε • γ d
  rw [hδ]
  rcases j with _ | _ | _ | m
  · -- j = 0
    rcases i with _ | _ | k
    · -- i = 0, j = 0: pKind 0 = .poly 1, pPrimeKind 0 = .poly 2
      have hd0 : d = 0 := Fin.ext (by have := d.2; omega); subst hd0
      have hpB00 : (pB.1 ⟨rfl⟩).2 0 0 = γ 0 := by
        let u0 : (SDR.singleComplex (R := R) 0 (Fin (1 - 0) → R)).X 0 := fun _ r ↦ γ ⟨r.1, by omega⟩
        have hp : (SDR.mergeZeroRight (diagSurjSDR R R 0 0 1 (by omega))
            (twoTermEquivZeroSDR 0 (LinearEquiv.refl R (Fin 2 → Fin 2 → R)))
            (fun _ ↦ 0) (fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, add_zero])).i 0 u0 =
            ((diagSurjSDR R R 0 0 1 (by omega)).i 0 u0, 0) :=
          mergeZeroRight_i R _ _ _ _ 0 u0
        have hp1 : pB.1 ⟨rfl⟩ = (((kronRHomPolyPolyElim R 0 1).e 0).symm
            ((SDR.mergeZeroRight (diagSurjSDR R R 0 0 1 (by omega))
              (twoTermEquivZeroSDR 0 (LinearEquiv.refl R (Fin 2 → Fin 2 → R)))
              (fun _ ↦ 0) (fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, add_zero])).i 0 u0)).1 ⟨rfl⟩ := rfl
        rw [hp1, hp]
        change (if h : (0 : Fin 2).1 < 1 then polyMulX R 1 (diagSurjIncl R R 0 1 (fun r ↦ γ ⟨r.1, by omega⟩) ⟨0, h⟩) 0
          else polyMulY R 1 (diagSurjIncl R R 0 1 (fun r ↦ γ ⟨r.1, by omega⟩) 0) 0) - 0 = γ 0
        simp [polyMulX, mkLM, diagSurjIncl]
      change hP1FromP R 0 0 pB ⟨rfl⟩ 0 0 = (1 : ℤˣ) • γ 0
      simp [hP1FromP, hpB00]
    · -- i = 1, j = 0: pKind 1 = .poly 0, pPrimeKind 0 = .poly 2
      have hpB : (pB.1 ⟨rfl⟩).2 = fun _ v ↦ γ v := funext fun _ ↦ funext fun _ ↦ rfl
      change hP1FromP R 1 0 pB ⟨rfl⟩ 0 d = (1 : ℤˣ) • γ d
      simp [hP1FromP, hpB]
    · -- i = k + 2, j = 0: pKind (k+2) = .dual k, pKind 0 = .poly 1, pPrimeKind 0 = .poly 2
      have hkxky : ∀ u v, polyMulX R 2 ((pB.2 ⟨rfl⟩).2 u) v - polyMulY R 2 ((pB.2 ⟨rfl⟩).1 u) v =
          diagInjIncl R R k 2 (fun r ↦ γ ⟨r.1, by omega⟩) u v := fun u v ↦ by
        have hstep := kronRHomSDR_le_i_dual_poly R k 1 (by dsimp [KronKind.grade]; omega)
          (fun r ↦ γ ⟨r.1, by dsimp [KronKind.grade] at *; omega⟩)
        have hp2 : pB.2 ⟨rfl⟩ = (-1 : ℤˣ) • ((kronRHomSDR_le R (.dual k) (.poly 1) (by dsimp [KronKind.grade]; omega)).i 0
            (fun _ r ↦ γ ⟨r.1, by dsimp [KronKind.grade] at *; omega⟩)).2 ⟨rfl⟩ := rfl
        rw [hp2, hstep, Units.neg_smul, one_smul, Prod.neg_mk]
        dsimp only
        rw [Pi.neg_apply, Pi.neg_apply, map_neg, map_neg, Pi.neg_apply, Pi.neg_apply]
        have hinner : polyMulX R 2 (fun (w : Fin 2) ↦ -(diagInjIncl R R k 2 (fun r ↦ γ ⟨r.1, by omega⟩) u w.castSucc)) v -
            polyMulY R 2 (fun (w : Fin 2) ↦ if w.1 < 1 then (0 : R) else diagInjIncl R R k 2 (fun r ↦ γ ⟨r.1, by omega⟩) u (Fin.last 2)) v =
            -(diagInjIncl R R k 2 (fun r ↦ γ ⟨r.1, by omega⟩) u v) := by
          dsimp only [polyMulX, polyMulY, mkLM, LinearMap.coe_mk, AddHom.coe_mk]
          fin_cases v <;> simp
        calc -(polyMulX R 2 (fun (w : Fin 2) ↦ -(diagInjIncl R R k 2 (fun r ↦ γ ⟨r.1, by omega⟩) u w.castSucc)) v) -
              -(polyMulY R 2 (fun (w : Fin 2) ↦ if w.1 < 1 then (0 : R) else diagInjIncl R R k 2 (fun r ↦ γ ⟨r.1, by omega⟩) u (Fin.last 2)) v)
            = -(polyMulX R 2 (fun (w : Fin 2) ↦ -(diagInjIncl R R k 2 (fun r ↦ γ ⟨r.1, by omega⟩) u w.castSucc)) v -
                polyMulY R 2 (fun (w : Fin 2) ↦ if w.1 < 1 then (0 : R) else diagInjIncl R R k 2 (fun r ↦ γ ⟨r.1, by omega⟩) u (Fin.last 2)) v) := by ring
          _ = -(-(diagInjIncl R R k 2 (fun r ↦ γ ⟨r.1, by omega⟩) u v)) := by rw [hinner]
          _ = diagInjIncl R R k 2 (fun r ↦ γ ⟨r.1, by omega⟩) u v := neg_neg _
      change diagInjProj R R k 2 (fun u v ↦ (-1 : ℤˣ) • hP0FromP R (k + 2) 0 pB ⟨rfl⟩ u v) ⟨d.1, by omega⟩ = (1 : ℤˣ) • γ d
      have harg : (fun u v ↦ (-1 : ℤˣ) • hP0FromP R (k + 2) 0 pB ⟨rfl⟩ u v) =
          diagInjIncl R R k 2 (fun r ↦ γ ⟨r.1, by omega⟩) := by
        funext u v; dsimp only [hP0FromP]; rw [hkxky u v]; simp [Units.neg_smul]
      rw [harg, diagInjProj_incl]; simp
  · -- j = 1
    rcases i with _ | _ | k
    · omega
    · -- i = 1, j = 1: pKind 1 = .poly 0, pPrimeKind 1 = .poly 1
      have hd0 : d = 0 := Fin.ext (by have := d.2; omega); subst hd0
      have hpB : (pB.1 ⟨rfl⟩).2 = fun _ _ ↦ γ 0 := funext fun u ↦ funext fun v ↦ by fin_cases u; fin_cases v; rfl
      change hP1FromP R 1 1 pB ⟨rfl⟩ 0 0 = (1 : ℤˣ) • γ 0
      simp [hP1FromP, hpB]
    · -- i = k + 2, j = 1: pKind (k+2) = .dual k, pKind 1 = .poly 0, pPrimeKind 1 = .poly 1
      have hkxky : ∀ u v, polyMulX R 1 ((pB.2 ⟨rfl⟩).2 u) v - polyMulY R 1 ((pB.2 ⟨rfl⟩).1 u) v =
          diagInjIncl R R k 1 (fun r ↦ γ ⟨r.1, by omega⟩) u v := fun u v ↦ by
        have hstep := kronRHomSDR_le_i_dual_poly R k 0 (by dsimp [KronKind.grade]; omega)
          (fun r ↦ γ ⟨r.1, by dsimp [KronKind.grade] at *; omega⟩)
        have hp2 : pB.2 ⟨rfl⟩ = (-1 : ℤˣ) • ((kronRHomSDR_le R (.dual k) (.poly 0)
            (by dsimp [KronKind.grade]; omega)).i 0 (fun _ r ↦ γ ⟨r.1, by dsimp [KronKind.grade] at *; omega⟩)).2 ⟨rfl⟩ := rfl
        rw [hp2, hstep, Units.neg_smul, one_smul, Prod.neg_mk]
        dsimp only
        rw [Pi.neg_apply, Pi.neg_apply, map_neg, map_neg, Pi.neg_apply, Pi.neg_apply]
        have hinner : polyMulX R 1 (fun (w : Fin 1) ↦ -(diagInjIncl R R k 1 (fun r ↦ γ ⟨r.1, by omega⟩) u w.castSucc)) v -
            polyMulY R 1 (fun (w : Fin 1) ↦ if w.1 < 0 then (0 : R) else diagInjIncl R R k 1 (fun r ↦ γ ⟨r.1, by omega⟩) u (Fin.last 1)) v =
            -(diagInjIncl R R k 1 (fun r ↦ γ ⟨r.1, by omega⟩) u v) := by
          dsimp only [polyMulX, polyMulY, mkLM, LinearMap.coe_mk, AddHom.coe_mk]
          fin_cases v <;> simp
        calc -(polyMulX R 1 (fun (w : Fin 1) ↦ -(diagInjIncl R R k 1 (fun r ↦ γ ⟨r.1, by omega⟩) u w.castSucc)) v) -
              -(polyMulY R 1 (fun (w : Fin 1) ↦ if w.1 < 0 then (0 : R) else diagInjIncl R R k 1 (fun r ↦ γ ⟨r.1, by omega⟩) u (Fin.last 1)) v)
            = -(polyMulX R 1 (fun (w : Fin 1) ↦ -(diagInjIncl R R k 1 (fun r ↦ γ ⟨r.1, by omega⟩) u w.castSucc)) v -
                polyMulY R 1 (fun (w : Fin 1) ↦ if w.1 < 0 then (0 : R) else diagInjIncl R R k 1 (fun r ↦ γ ⟨r.1, by omega⟩) u (Fin.last 1)) v) := by ring
          _ = -(-(diagInjIncl R R k 1 (fun r ↦ γ ⟨r.1, by omega⟩) u v)) := by rw [hinner]
          _ = diagInjIncl R R k 1 (fun r ↦ γ ⟨r.1, by omega⟩) u v := neg_neg _
      change diagInjProj R R k 1 (fun u v ↦ (-1 : ℤˣ) • hP0FromP R (k + 2) 1 pB ⟨rfl⟩ u v) ⟨d.1, by omega⟩ = (1 : ℤˣ) • γ d
      have harg : (fun u v ↦ (-1 : ℤˣ) • hP0FromP R (k + 2) 1 pB ⟨rfl⟩ u v) =
          diagInjIncl R R k 1 (fun r ↦ γ ⟨r.1, by omega⟩) := by
        funext u v; dsimp only [hP0FromP]; rw [hkxky u v]; simp [Units.neg_smul]
      rw [harg, diagInjProj_incl]; simp
  · -- j = 2: i = k + 2 (`2 ≤ i`), pKind 2 = .dual 0, pPrimeKind 2 = .poly 0
    rcases i with _ | _ | k
    · omega
    · omega
    · have hpB1 : (pB.1 ⟨rfl⟩).1 = fun u _ ↦ γ ⟨u.1, by have := u.2; dsimp [KronKind.pKind, KronKind.dimTgt] at *; omega⟩ :=
        funext fun _ ↦ funext fun _ ↦ rfl
      change diagInjProj R R k 0 (fun u v ↦ (-1 : ℤˣ) • hP0FromP R (k + 2) 2 pB ⟨rfl⟩ u v) ⟨d.1, by omega⟩ = (-1 : ℤˣ) • γ d
      dsimp only [hP0FromP, diagInjProj, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single (⟨d.1, by omega⟩ : Fin (k + 1))]
      · have hcond : d.1 ≤ d.1 ∧ d.1 - d.1 ≤ 0 := ⟨le_rfl, by omega⟩
        rw [dif_tB hcond, hpB1]
        simp only [KronKind.deg, sub_self, Int.negOnePow_zero, one_smul, Units.neg_smul]
      · intro r _ hne
        have hnot : ¬ (r.1 ≤ d.1 ∧ d.1 - r.1 ≤ 0) := fun hc ↦ hne (Fin.ext (by have := d.2; dsimp only; omega))
        rw [dif_fB hnot]
      · intro h; exact absurd (Finset.mem_univ _) h
  · -- j = m + 3: i = k + 2 with m + 1 ≤ k (`pKind i = .dual k`, `pKind j = .dual (m + 1)`, `pPrimeKind j = .dual m`)
    rcases i with _ | _ | k
    · omega
    · omega
    · have hmk : m + 1 ≤ k := by omega
      have hmk' : m ≤ k := by omega
      let u0 : (SDR.singleComplex (R := R) 0 (Fin (k - m) → R)).X 0 := fun _ r ↦ γ ⟨r.1, by omega⟩
      have hp : (SDR.mergeZeroRight (diagSurjSDR R R 0 m k hmk')
          (twoTermEquivZeroSDR 0 (LinearEquiv.refl R (Fin (k + 1) → Fin (m + 2) → R)))
          (fun _ ↦ 0) (fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, add_zero])).i 0 u0 =
          ((diagSurjSDR R R 0 m k hmk').i 0 u0, 0) :=
        mergeZeroRight_i R _ _ _ _ 0 u0
      have hpB : (pB.1 ⟨rfl⟩).2 = fun u v ↦ diagSurjIncl R R m k (fun r ↦ γ ⟨r.1, by omega⟩) v u := by
        have h1 : pB.1 ⟨rfl⟩ = (((kronRHomDualDualElim R k m).e 0).symm
            ((SDR.mergeZeroRight (diagSurjSDR R R 0 m k hmk')
              (twoTermEquivZeroSDR 0 (LinearEquiv.refl R (Fin (k + 1) → Fin (m + 2) → R)))
              (fun _ ↦ 0) (fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, add_zero])).i 0 u0)).1 ⟨rfl⟩ := rfl
        rw [h1, hp]; rfl
      change diagSurjProj R R m k (transposeFin R R k (m + 1) (fun u v ↦ hP1FromP R (k + 2) (m + 3) pB ⟨rfl⟩ u v))
          ⟨d.1, by omega⟩ = (1 : ℤˣ) • γ d
      dsimp only [diagSurjProj, transposeFin, hP1FromP, KronKind.deg, diagSurjIncl,
        LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hpB, sub_self, Int.negOnePow_zero, one_smul, one_smul]
      dsimp only [diagSurjIncl, LinearMap.coe_mk, AddHom.coe_mk]
      rw [dite_eq_left (by have := d.2; simp; omega)]
      exact congrArg γ (Fin.ext (by simp))

/-- Helper: `gPHSDR` in Case 2 (`j = i + 1`). Both `h_P` and `P` contract to `0`! -/
def gPHSDR_succ (i : ℕ) : SDR (gPHComplex R i (i + 1)) (GradedComplex.zero R) := by
  have hle_H : (KronKind.pKind i).grade ≤ (KronKind.pPrimeKind (i + 1)).grade := by
    rw [KronKind.grade_pKind, KronKind.grade_pPrimeKind]; omega
  have hgt_P : (KronKind.pKind (i + 1)).grade < (KronKind.pKind i).grade := by
    rw [KronKind.grade_pKind, KronKind.grade_pKind]; omega
  let sH : SDR (gPHSubComplex R i (i + 1)) (GradedComplex.zero R) :=
    (((SDR.ofIso (gPHSubIso R i (i + 1))).trans (kronBilinSDR_le R 1 (.pKind i) (.pPrimeKind (i + 1)) hle_H)).trans
      (SDR.ofIso (singleComplexIso 1 (finFunCongr R R (by rw [KronKind.grade_pKind, KronKind.grade_pPrimeKind]; omega))))).trans
      (singleFin0ZeroSDR 1 R)
  let sP : SDR (gPHQuotComplex R i (i + 1)) (GradedComplex.zero R) :=
    (((SDR.ofIso (gPHQuotIso R i (i + 1))).trans (kronRHomSDR_gt R (.pKind i) (.pKind (i + 1)) hgt_P)).trans
      (SDR.ofIso (singleComplexIso 1 (finFunCongr R R (by rw [KronKind.grade_pKind, KronKind.grade_pKind]; omega))))).trans
      (singleFin0ZeroSDR 1 R)
  exact splitTwistMergeZeroLeft R (splitGPH R i (i + 1)) sH sP

/-- Helper: `gPHSDR` in Case 3 (`j ≥ i + 2`). -/
def gPHSDR_ge2 (i j : ℕ) (hge : i + 2 ≤ j) : SDR (gPHComplex R i j) (GradedComplex.zero R) := by
  have hge_H : (KronKind.pPrimeKind j).grade ≤ (KronKind.pKind i).grade := by
    rw [KronKind.grade_pKind, KronKind.grade_pPrimeKind]; omega
  have hgt_P : (KronKind.pKind j).grade < (KronKind.pKind i).grade := by
    rw [KronKind.grade_pKind, KronKind.grade_pKind]; omega
  let sH : SDR (gPHSubComplex R i j) (SDR.singleComplex (R := R) (1 + 1) (Fin (j - i - 1) → R)) :=
    ((SDR.ofIso (gPHSubIso R i j)).trans (kronBilinSDR_ge R 1 (.pKind i) (.pPrimeKind j) hge_H)).trans
      (SDR.ofIso (singleComplexIso (1 + 1) (finFunCongr R R (by rw [KronKind.grade_pKind, KronKind.grade_pPrimeKind]; omega))))
  let sP : SDR (gPHQuotComplex R i j) (SDR.singleComplex (R := R) 1 (Fin (j - i - 1) → R)) :=
    ((SDR.ofIso (gPHQuotIso R i j)).trans (kronRHomSDR_gt R (.pKind i) (.pKind j) hgt_P)).trans
      (SDR.ofIso (singleComplexIso 1 (finFunCongr R R (by rw [KronKind.grade_pKind, KronKind.grade_pKind]; omega))))
  refine splitTwistMergeEquivZero R (splitGPH R i j) 1 sH sP (unitSmulEquiv R (j - i - 1) (-1)) ?_
  apply LinearMap.ext; intro γ; funext d
  have htw := congrFun (twistSingleMap_mergedTwist R 1 sH sP (splitGPH R i j).δ γ) d
  rw [htw]
  let pB := sP.i 1 (fun _ ↦ γ)
  have hδ : (splitGPH R i j).δ 1 pB =
      (fun h u v ↦ hP1FromP R i j pB h u v, fun h u v ↦ hP0FromP R i j pB h u v) := by
    change ((gCorePComplex R i j).d 1 ((0, pB), 0)).1.1 = _
    rw [gCoreP_d_hP_of_rPP_zero]
    refine Prod.ext rfl (funext fun h ↦ funext fun u ↦ funext fun v ↦ ?_)
    change _ • kronBilinOp R (.pKind i) (.pPrimeKind j) 0 u v + _ = _
    rw [map_zero]; simp
  change sH.p (1 + 1) ((splitGPH R i j).δ 1 pB) ⟨rfl⟩ d = (-1 : ℤˣ) • γ d
  rw [hδ]
  rcases j with _ | _ | _ | m
  · omega
  · omega
  · -- j = 2, so i = 0
    rcases i with _ | _
    · have hd0 : d = 0 := Fin.ext (by have := d.2; omega); subst hd0
      have hpB : (pB.1 ⟨rfl⟩).1 = fun _ _ ↦ γ 0 := funext fun u ↦ funext fun v ↦ by fin_cases u; fin_cases v; rfl
      change diagSurjInjProj R R 1 0 (fun u v ↦ -((-1 : ℤˣ) • hP0FromP R 0 2 pB ⟨rfl⟩ u v)) 0 = (-1 : ℤˣ) • γ 0
      dsimp only [diagSurjInjProj, hP0FromP, LinearMap.coe_mk, AddHom.coe_mk]
      simp [hpB]
    · omega
  · -- j = m + 3
    rcases i with _ | _ | k
    · -- i = 0, j = m + 3: pKind 0 = .poly 1, pKind j = .dual (m + 1), pPrimeKind j = .dual m
      let u1 : (SDR.singleComplex (R := R) 1 (Fin (1 + m + 1) → R)).X 1 := fun _ r ↦ γ ⟨r.1, by omega⟩
      have hp : (SDR.mergeZeroRight (antiDiagSurjSDR R R 1 1 m)
          (twoTermEquivZeroSDR 1 (LinearEquiv.refl R (Fin 1 → Fin (m + 2) → R)))
          (fun _ ↦ 0) (fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, add_zero])).i 1 u1 =
          ((antiDiagSurjSDR R R 1 1 m).i 1 u1, 0) :=
        mergeZeroRight_i R _ _ _ _ 1 u1
      have hpB : (pB.1 ⟨rfl⟩).2 = antiDiagSurjIncl R R 1 m (fun r ↦ γ ⟨r.1, by omega⟩) := by
        have h1 : pB.1 ⟨rfl⟩ = (((kronRHomPolyDualElim R 1 m).e 1).symm
            ((SDR.mergeZeroRight (antiDiagSurjSDR R R 1 1 m)
              (twoTermEquivZeroSDR 1 (LinearEquiv.refl R (Fin 1 → Fin (m + 2) → R)))
              (fun _ ↦ 0) (fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, add_zero])).i 1 u1)).1 ⟨rfl⟩ := rfl
        rw [h1, hp]; rfl
      change antiDiagSurjProj R R 1 m (fun u v ↦ hP1FromP R 0 (m + 3) pB ⟨rfl⟩ u v) ⟨d.1, by omega⟩ = (-1 : ℤˣ) • γ d
      have harg : (fun u v ↦ hP1FromP R 0 (m + 3) pB ⟨rfl⟩ u v) =
          -(antiDiagSurjIncl R R 1 m (fun r ↦ γ ⟨r.1, by omega⟩)) := by
        funext u v; dsimp only [hP1FromP]; rw [hpB]; simp
      rw [harg, map_neg, antiDiagSurjProj_comp_incl]; simp
    · -- i = 1, j = m + 3: pKind 1 = .poly 0, pKind j = .dual (m + 1), pPrimeKind j = .dual m
      let u1 : (SDR.singleComplex (R := R) 1 (Fin (0 + m + 1) → R)).X 1 := fun _ r ↦ γ ⟨r.1, by omega⟩
      have hp : (SDR.mergeZeroRight (antiDiagSurjSDR R R 1 0 m)
          (twoTermEquivZeroSDR 1 (LinearEquiv.refl R (Fin 0 → Fin (m + 2) → R)))
          (fun _ ↦ 0) (fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, add_zero])).i 1 u1 =
          ((antiDiagSurjSDR R R 1 0 m).i 1 u1, 0) :=
        mergeZeroRight_i R _ _ _ _ 1 u1
      have hpB : (pB.1 ⟨rfl⟩).2 = antiDiagSurjIncl R R 0 m (fun r ↦ γ ⟨r.1, by omega⟩) := by
        have h1 : pB.1 ⟨rfl⟩ = (((kronRHomPolyDualElim R 0 m).e 1).symm
            ((SDR.mergeZeroRight (antiDiagSurjSDR R R 1 0 m)
              (twoTermEquivZeroSDR 1 (LinearEquiv.refl R (Fin 0 → Fin (m + 2) → R)))
              (fun _ ↦ 0) (fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, add_zero])).i 1 u1)).1 ⟨rfl⟩ := rfl
        rw [h1, hp]; rfl
      change antiDiagSurjProj R R 0 m (fun u v ↦ hP1FromP R 1 (m + 3) pB ⟨rfl⟩ u v) ⟨d.1, by omega⟩ = (-1 : ℤˣ) • γ d
      have harg : (fun u v ↦ hP1FromP R 1 (m + 3) pB ⟨rfl⟩ u v) =
          -(antiDiagSurjIncl R R 0 m (fun r ↦ γ ⟨r.1, by omega⟩)) := by
        funext u v; dsimp only [hP1FromP]; rw [hpB]; simp
      rw [harg, map_neg, antiDiagSurjProj_comp_incl]; simp
    · -- i = k + 2, j = m + 3 (`k ≤ m`): pKind i = .dual k, pKind j = .dual (m + 1), pPrimeKind j = .dual m
      have hkm : k ≤ m := by omega
      let u1 : (SDR.singleComplex (R := R) 1 (Fin (m - k) → R)).X 1 := fun _ r ↦ γ ⟨r.1, by omega⟩
      let pair1 : ((SDR.twoTermComplex (R := R) 0 (diagSurjOp R R m k)).twist
          (SDR.twoTermComplex (R := R) 0 (LinearEquiv.refl R (Fin (k + 1) → Fin (m + 2) → R)).toLinearMap)
          (fun _ ↦ 0) (fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, add_zero])).X 1 :=
        ((diagSurjOpInjSDR R R 0 m k hkm).i 1 u1, 0)
      have hp : (SDR.mergeZeroRight (diagSurjOpInjSDR R R 0 m k hkm)
          (twoTermEquivZeroSDR 0 (LinearEquiv.refl R (Fin (k + 1) → Fin (m + 2) → R)))
          (fun _ ↦ 0) (fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, add_zero])).i 1 u1 = pair1 :=
        mergeZeroRight_i R _ _ _ _ 1 u1
      have hpB2 : pB.2 ⟨rfl⟩ = (1 : ℤˣ) • (((kronRHomDualDualElim R k m).e 1).symm pair1).2 ⟨rfl⟩ := by
        have h1 : pB.2 ⟨rfl⟩ = (1 : ℤˣ) • (((kronRHomDualDualElim R k m).e 1).symm
            ((SDR.mergeZeroRight (diagSurjOpInjSDR R R 0 m k hkm)
              (twoTermEquivZeroSDR 0 (LinearEquiv.refl R (Fin (k + 1) → Fin (m + 2) → R)))
              (fun _ ↦ 0) (fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, add_zero])).i 1 u1)).2 ⟨rfl⟩ := rfl
        rw [h1, hp]
      rw [one_smul] at hpB2
      have harg : transposeFin R R (k + 1) m (fun u v ↦ (1 : ℤˣ) • hP0FromP R (k + 2) (m + 3) pB ⟨rfl⟩ u v) =
          -(diagSurjInjSec R R m k (fun r ↦ γ ⟨r.1, by omega⟩)) := by
        funext v u
        dsimp only [transposeFin, hP0FromP, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
        rw [hpB2, one_smul]
        have hsign1 : (1 + (KronKind.pPrimeKind (m + 3)).deg).negOnePow = 1 := by
          dsimp [KronKind.pPrimeKind, KronKind.deg]; decide
        rw [hsign1, one_smul]
        have hcomp : (((kronRHomDualDualElim R k m).e 1)
            (((kronRHomDualDualElim R k m).e 1).symm pair1)).1.2 ⟨rfl⟩ v u =
            diagSurjInjSec R R m k (fun r ↦ γ ⟨r.1, by omega⟩) v u := by
          rw [((kronRHomDualDualElim R k m).e 1).apply_symm_apply]; rfl
        change ((((kronRHomDualDualElim R k m).e 1).symm pair1).2 ⟨rfl⟩).2 u v.castSucc -
            ((((kronRHomDualDualElim R k m).e 1).symm pair1).2 ⟨rfl⟩).1 u v.succ = _
        have hcomp' : ((((kronRHomDualDualElim R k m).e 1).symm pair1).2 ⟨rfl⟩).1 u v.succ -
            ((((kronRHomDualDualElim R k m).e 1).symm pair1).2 ⟨rfl⟩).2 u v.castSucc =
            diagSurjInjSec R R m k (fun r ↦ γ ⟨r.1, by omega⟩) v u := hcomp
        rw [Pi.neg_apply, Pi.neg_apply, ← hcomp']; ring
      change diagSurjInjProj R R m k (transposeFin R R (k + 1) m (fun u v ↦ (1 : ℤˣ) • hP0FromP R (k + 2) (m + 3) pB ⟨rfl⟩ u v))
          ⟨d.1, by omega⟩ = (-1 : ℤˣ) • γ d
      rw [harg, map_neg, diagSurjInjProj_comp_sec]; simp

/-- Full contraction of `gPHComplex R i j` to `GradedComplex.zero R` for all `i, j : ℕ`. -/
def gPHSDR (i j : ℕ) : SDR (gPHComplex R i j) (GradedComplex.zero R) :=
  if hle : j ≤ i then gPHSDR_le R i j hle
  else if heq : j = i + 1 then heq ▸ gPHSDR_succ R i
  else gPHSDR_ge2 R i j (by omega)

/-- Retract `gCorePComplex` onto `gFinalComplex` by killing the acyclic subcomplex `gPHComplex`. -/
def gCorePToFinalSDR (i j : ℕ) : SDR (gCorePComplex R i j) (gFinalComplex R i j) :=
  splitTwistMergeZeroLeft R (splitGCoreP R i j) (gPHSDR R i j) (SDR.refl (gFinalComplex R i j))

end GPHContract

/-! ## Section 3: Splitting `gFinalComplex` and contracting `gRel2AComplex` (`gRel2ASDR`) -/

section GRel2AContract

private lemma fin3_mk2 : (⟨2, by omega⟩ : Fin 3) = 2 := rfl
private lemma fin4_mk2 : (⟨2, by omega⟩ : Fin 4) = 2 := rfl
private lemma fin4_mk3 : (⟨3, by omega⟩ : Fin 4) = 3 := rfl

private lemma negateIdx0_apply {a : ℕ} {β : Type} (f : Fin (a + 1) → β → R) (k : Fin (a + 1)) (u : β) :
    negateIdx0 R a (β → R) f k u = if k.1 = 0 then -(f k u) else f k u := by
  change (if k.1 = 0 then -(f k) else f k) u = _
  by_cases h : k.1 = 0 <;> simp [h]

/-- Carrier of `GRel2A = (rel2_P, ((a_P, b_P), R_{PP}))`. -/
abbrev GRel2AX (i j : ℕ) (s : ℤ) : Type :=
  (SDR.twoTermComplex (R := R) (2 + 0 - (KronKind.pPrimeKind i).deg)
      (kronBilinOp R (KronKind.pPrimeKind i) (.poly (j + 3)))).X s ×
    GABlockX R i j s

/-- Carrier of `GQU = (((q0, q1), Q), u)`. -/
abbrev GQUX (i j : ℕ) (s : ℤ) : Type :=
  GQBlockX R i j s × (SDR.singleComplex (R := R) 0 R).X s

/-- Split `gFinalComplex` into subcomplex `GRel2A` and quotient `GQU`. -/
def splitGFinal (i j : ℕ) :
    SDR.SplitTwist (gFinalComplex R i j) (GRel2AX R i j) (GQUX R i j) :=
  SDR.splitTwist (gFinalComplex R i j) (GRel2AX R i j) (GQUX R i j)
    (fun _ ↦ LinearEquiv.refl R _)
    (fun _ ra ↦ gCoreP_d_qu_of_zero R (0, (ra, 0)) rfl)

abbrev gRel2AComplex (i j : ℕ) : GradedComplex R :=
  ⟨GRel2AX R i j, (splitGFinal R i j).dA, (splitGFinal R i j).hdA⟩

abbrev gQUComplex (i j : ℕ) : GradedComplex R :=
  ⟨GQUX R i j, (splitGFinal R i j).dB, (splitGFinal R i j).hdB⟩

lemma gRel2AComplex_d_apply {i j : ℕ} {s : ℤ} (ra : GRel2AX R i j s) :
    (gRel2AComplex R i j).d s ra = ((gCorePComplex R i j).d s (0, (ra, 0))).2.1 := rfl

lemma gQUComplex_d_apply {i j : ℕ} {s : ℤ} (qu : GQUX R i j s) :
    (gQUComplex R i j).d s qu = ((gCorePComplex R i j).d s (0, (0, qu))).2.2 := rfl

/-! ### 3.1 Exact differential formulas inside `gRel2AComplex` (`u = 0, Q = 0, q0 = q1 = 0`) -/

def aPFromRPP (i : ℕ) : (j : ℕ) → {s : ℤ} →
    (kronRHomComplex R (.pPrimeKind i) (.pPrimeKind j)).X s →
    PLift (s + 1 = 1 - (KronKind.pPrimeKind i).deg) →
    Fin 3 → Fin (KronKind.pPrimeKind i).dimSrc → R
  | 0, _, r, h, k, u => (KronKind.pPrimeKind i).deg.negOnePow •
      (r.1 ⟨by have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega⟩).2 u k
  | 1, _, r, h, k, u => if hk : k.1 < 2 then (KronKind.pPrimeKind i).deg.negOnePow •
      (r.1 ⟨by have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega⟩).2 u ⟨k.1, hk⟩ else 0
  | 2, _, r, h, k, u => if k.1 = 0 then (KronKind.pPrimeKind i).deg.negOnePow •
      (r.1 ⟨by have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega⟩).2 u 0 else 0
  | _ + 3, _, _, _, _, _ => 0

def aRPFromRPP (i : ℕ) : (j : ℕ) → {s : ℤ} →
    (kronRHomComplex R (.pPrimeKind i) (.pPrimeKind j)).X s →
    PLift (s + 1 = 1 - (KronKind.pPrimeKind i).deg + 1) →
    Fin 4 → Fin (KronKind.pPrimeKind i).dimTgt → R
  | 0, _, r, h, k, u =>
    if k.1 = 0 then (r.2 ⟨by have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega⟩).2 u 0
    else (r.2 ⟨by have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega⟩).1 u
        ⟨k.1 - 1, by dsimp [KronKind.pPrimeKind, KronKind.dimSrc]; omega⟩ -
      (if hk3 : k.1 < 3 then (r.2 ⟨by have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega⟩).2 u ⟨k.1, hk3⟩ else 0)
  | 1, _, r, h, k, u =>
    if k.1 = 0 then (r.2 ⟨by have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega⟩).2 u 0
    else (if hk1 : k.1 - 1 < 2 then (r.2 ⟨by have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega⟩).1 u ⟨k.1 - 1, hk1⟩ else 0) -
      (if hk2 : k.1 < 2 then (r.2 ⟨by have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega⟩).2 u ⟨k.1, hk2⟩ else 0)
  | 2, _, r, h, k, u =>
    if k.1 = 0 then (r.2 ⟨by have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega⟩).2 u 0
    else if k.1 = 1 then (r.2 ⟨by have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega⟩).1 u 0
    else 0
  | _ + 3, _, r, h, k, u =>
    if k.1 = 0 then (KronKind.pPrimeKind i).deg.negOnePow •
      (r.1 ⟨by have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega⟩).1 u 0 else 0

def bPFromRPP (i : ℕ) : (j : ℕ) → {s : ℤ} →
    (kronRHomComplex R (.pPrimeKind i) (.pPrimeKind j)).X s →
    PLift (s + 1 = 1 - (KronKind.pPrimeKind i).deg) →
    Fin 3 → Fin (KronKind.pPrimeKind i).dimSrc → R
  | 0, _, r, h, k, u => (KronKind.pPrimeKind i).deg.negOnePow •
      (r.1 ⟨by have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega⟩).2 u k
  | 1, _, r, h, k, u => if hk : 1 ≤ k.1 then (KronKind.pPrimeKind i).deg.negOnePow •
      (r.1 ⟨by have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega⟩).2 u
        ⟨k.1 - 1, by dsimp [KronKind.pPrimeKind, KronKind.dimSrc]; omega⟩ else 0
  | 2, _, r, h, k, u => if k.1 = 2 then (KronKind.pPrimeKind i).deg.negOnePow •
      (r.1 ⟨by have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega⟩).2 u 0 else 0
  | _ + 3, _, _, _, _, _ => 0

def bRPFromRPP (i : ℕ) : (j : ℕ) → {s : ℤ} →
    (kronRHomComplex R (.pPrimeKind i) (.pPrimeKind j)).X s →
    PLift (s + 1 = 1 - (KronKind.pPrimeKind i).deg + 1) →
    Fin 4 → Fin (KronKind.pPrimeKind i).dimTgt → R
  | 0, _, r, h, k, u =>
    if k.1 = 0 then (r.2 ⟨by have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega⟩).2 u 0
    else (r.2 ⟨by have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega⟩).1 u
        ⟨k.1 - 1, by dsimp [KronKind.pPrimeKind, KronKind.dimSrc]; omega⟩ -
      (if hk3 : k.1 < 3 then (r.2 ⟨by have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega⟩).2 u ⟨k.1, hk3⟩ else 0)
  | 1, _, r, h, k, u =>
    if k.1 = 0 then 0
    else (if hk1 : 1 ≤ k.1 - 1 then (r.2 ⟨by have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega⟩).1 u
        ⟨k.1 - 2, by dsimp [KronKind.pPrimeKind, KronKind.dimSrc]; omega⟩ else 0) -
      (if hk2 : k.1 < 3 then (r.2 ⟨by have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega⟩).2 u
        ⟨k.1 - 1, by dsimp [KronKind.pPrimeKind, KronKind.dimSrc]; omega⟩ else 0)
  | 2, _, r, h, k, u =>
    if k.1 = 2 then -(r.2 ⟨by have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega⟩).2 u 0
    else if k.1 = 3 then (r.2 ⟨by have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega⟩).1 u 0
    else 0
  | m + 3, _, r, h, k, u =>
    if k.1 = 3 then -((KronKind.pPrimeKind i).deg.negOnePow •
      (r.1 ⟨by have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega⟩).1 u (Fin.last m)) else 0

def rel2PFromRPP (i : ℕ) : (j : ℕ) → {s : ℤ} →
    (kronRHomComplex R (.pPrimeKind i) (.pPrimeKind j)).X s →
    PLift (s + 1 = 2 + 0 - (KronKind.pPrimeKind i).deg) →
    Fin (KronKind.pPrimeKind i).dimSrc → Fin (j + 3) → R
  | 0, _, _, _, _, _ | 1, _, _, _, _, _ | 2, _, _, _, _, _ => 0
  | m + 3, _, r, h, u, v =>
    if hv : 3 ≤ v.1 ∧ v.1 ≤ m + 2 then
      (KronKind.pPrimeKind i).deg.negOnePow •
        (r.1 ⟨by have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega⟩).2 u
          ⟨m + 2 - v.1, by dsimp [KronKind.pPrimeKind, KronKind.dimSrc]; omega⟩
    else 0

def rel2SPFromRPP (i : ℕ) : (j : ℕ) → {s : ℤ} →
    (kronRHomComplex R (.pPrimeKind i) (.pPrimeKind j)).X s →
    PLift (s + 1 = 2 + 0 - (KronKind.pPrimeKind i).deg + 1) →
    Fin (KronKind.pPrimeKind i).dimTgt → Fin (j + 4) → R
  | 0, _, _, _, _, _ | 1, _, _, _, _, _ | 2, _, _, _, _, _ => 0
  | m + 3, _, r, h, u, v =>
    (if hv : 3 ≤ v.1 ∧ v.1 ≤ m + 2 then
      (r.2 ⟨by have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega⟩).2 u
        ⟨m + 2 - v.1, by dsimp [KronKind.pPrimeKind, KronKind.dimSrc]; omega⟩
     else 0) -
    (if hv : 4 ≤ v.1 ∧ v.1 ≤ m + 3 then
      (r.2 ⟨by have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega⟩).1 u
        ⟨m + 3 - v.1, by dsimp [KronKind.pPrimeKind, KronKind.dimSrc]; omega⟩
     else 0)

lemma aPFromRPP_zero (i j : ℕ) {s : ℤ} (h) (k) (u) :
    aPFromRPP R i j (0 : (kronRHomComplex R (.pPrimeKind i) (.pPrimeKind j)).X s) h k u = 0 := by
  rcases j with _ | _ | _ | m
  · change _ • (0 : R) = 0; exact smul_zero _
  · dsimp only [aPFromRPP]; split_ifs
    · change _ • (0 : R) = 0; exact smul_zero _
    · rfl
  · dsimp only [aPFromRPP]; split_ifs
    · change _ • (0 : R) = 0; exact smul_zero _
    · rfl
  · rfl

lemma aRPFromRPP_zero (i j : ℕ) {s : ℤ} (h) (k) (u) :
    aRPFromRPP R i j (0 : (kronRHomComplex R (.pPrimeKind i) (.pPrimeKind j)).X s) h k u = 0 := by
  rcases j with _ | _ | _ | m
  · dsimp only [aRPFromRPP]; split_ifs
    · change (0 : R) = 0; rfl
    · change (0 : R) - (0 : R) = 0; exact sub_self 0
    · change (0 : R) - 0 = 0; exact sub_self 0
  · dsimp only [aRPFromRPP]; split_ifs
    · change (0 : R) = 0; rfl
    · change (0 : R) - (0 : R) = 0; exact sub_self 0
    · change (0 : R) - 0 = 0; exact sub_self 0
    · change 0 - (0 : R) = 0; exact sub_self 0
    · exact sub_self 0
  · dsimp only [aRPFromRPP]; split_ifs
    · change (0 : R) = 0; rfl
    · change (0 : R) = 0; rfl
    · rfl
  · dsimp only [aRPFromRPP]; split_ifs
    · change _ • (0 : R) = 0; exact smul_zero _
    · rfl

lemma bPFromRPP_zero (i j : ℕ) {s : ℤ} (h) (k) (u) :
    bPFromRPP R i j (0 : (kronRHomComplex R (.pPrimeKind i) (.pPrimeKind j)).X s) h k u = 0 := by
  rcases j with _ | _ | _ | m
  · change _ • (0 : R) = 0; exact smul_zero _
  · dsimp only [bPFromRPP]; split_ifs
    · change _ • (0 : R) = 0; exact smul_zero _
    · rfl
  · dsimp only [bPFromRPP]; split_ifs
    · change _ • (0 : R) = 0; exact smul_zero _
    · rfl
  · rfl

lemma bRPFromRPP_zero (i j : ℕ) {s : ℤ} (h) (k) (u) :
    bRPFromRPP R i j (0 : (kronRHomComplex R (.pPrimeKind i) (.pPrimeKind j)).X s) h k u = 0 := by
  rcases j with _ | _ | _ | m
  · dsimp only [bRPFromRPP]; split_ifs
    · change (0 : R) = 0; rfl
    · change (0 : R) - (0 : R) = 0; exact sub_self 0
    · change (0 : R) - 0 = 0; exact sub_self 0
  · dsimp only [bRPFromRPP]; split_ifs
    · rfl
    · change (0 : R) - (0 : R) = 0; exact sub_self 0
    · change (0 : R) - 0 = 0; exact sub_self 0
    · change 0 - (0 : R) = 0; exact sub_self 0
    · exact sub_self 0
  · dsimp only [bRPFromRPP]; split_ifs
    · change -(0 : R) = 0; exact neg_zero
    · change (0 : R) = 0; rfl
    · rfl
  · dsimp only [bRPFromRPP]; split_ifs
    · change -(_ • (0 : R)) = 0; rw [smul_zero, neg_zero]
    · rfl

lemma rel2PFromRPP_zero (i j : ℕ) {s : ℤ} (h) (u) (v) :
    rel2PFromRPP R i j (0 : (kronRHomComplex R (.pPrimeKind i) (.pPrimeKind j)).X s) h u v = 0 := by
  rcases j with _ | _ | _ | m
  · rfl
  · rfl
  · rfl
  · dsimp only [rel2PFromRPP]; split_ifs
    · change _ • (0 : R) = 0; exact smul_zero _
    · rfl

lemma rel2SPFromRPP_zero (i j : ℕ) {s : ℤ} (h) (u) (v) :
    rel2SPFromRPP R i j (0 : (kronRHomComplex R (.pPrimeKind i) (.pPrimeKind j)).X s) h u v = 0 := by
  rcases j with _ | _ | _ | m
  · rfl
  · rfl
  · rfl
  · dsimp only [rel2SPFromRPP]; split_ifs
    · change (0 : R) - (0 : R) = 0; exact sub_self 0
    · change (0 : R) - 0 = 0; exact sub_self 0
    · change 0 - (0 : R) = 0; exact sub_self 0
    · exact sub_self 0

/-- Exact `(aP, bP)` differential inside `gRel2AComplex`: depends ONLY on `(aP, bP)` and `rPP`! -/
lemma gRel2A_d_aP_bP_eq {i j : ℕ} {s : ℤ} (ra : GRel2AX R i j s) :
    ((gRel2AComplex R i j).d s ra).2.1 =
      ((fun h k u ↦ aPFromRPP R i j ra.2.2 h k u,
        fun h k u ↦ -(leftSymKronOp R 3 (.pPrimeKind i) (ra.2.1.1.1 ⟨by have := h.down; omega⟩) k u) -
          aRPFromRPP R i j ra.2.2 h k u),
       (fun h k u ↦ bPFromRPP R i j ra.2.2 h k u,
        fun h k u ↦ -(leftSymKronOp R 3 (.pPrimeKind i) (ra.2.1.2.1 ⟨by have := h.down; omega⟩) k u) -
          bRPFromRPP R i j ra.2.2 h k u)) := by
  let b : GBlocksX R i j s := ((0, 0), (0, (0, (ra, 0))))
  have hvVal_ne : ∀ (x : (graphRaw R i).Carrier) (w : Fin 8), x w = 0 →
      p1VVal (gBlocksToP1Var R i j s b) x w = 0 := fun x w hxw ↦ by
    have hp : (graphRaw R i).projV w x = 0 := by
      funext v; by_cases hv : v = w
      · subst hv; rw [(graphRaw R i).projV_apply_self, hxw]; rfl
      · exact (graphRaw R i).projV_apply_ne hv x
    have h0 := congrFun (p1VVal_projV (gBlocksToP1Var R i j s b) w x) w
    rw [hp, map_zero, (graphRaw R j).projV_apply_self] at h0
    exact h0.symm
  have hev0 : p1VVal (gBlocksToP1Var R i j s b) (eVec R i) = 0 := by
    funext w; by_cases hw : w = 4
    · subst hw
      have he : eEval R j (p1VVal (gBlocksToP1Var R i j s b) (eVec R i)) = 0 := by
        rw [eEval_vVal_gBlocks]; split_ifs <;> rfl
      exact Prod.ext (funext fun r ↦ by fin_cases r; exact he) (funext fun r ↦ r.elim0)
    · exact hvVal_ne (eVec R i) w (singleV_apply_ne R (graphRaw R i) hw _)
  have hvVal_e : ∀ x : (graphRaw R i).Carrier, (∀ w ≠ 4, x w = 0) →
      p1VVal (gBlocksToP1Var R i j s b) x = 0 := fun x hx ↦ by
    have heq : x = (eEval R i x) • eVec R i := by
      funext w; by_cases hw : w = 4
      · subst hw
        refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0)
        fin_cases r; dsimp only [eVec, eEval]
        rw [Pi.smul_apply, Prod.smul_fst, singleV_apply_self]; simp
      · rw [hx w hw, Pi.smul_apply, eVec, singleV_apply_ne R (graphRaw R i) hw, smul_zero]
    rw [heq, map_smul, hev0, smul_zero]
  refine Prod.ext (Prod.ext (funext fun h ↦ funext fun k ↦ funext fun u ↦ ?_)
      (funext fun h ↦ funext fun k ↦ funext fun u ↦ ?_))
    (Prod.ext (funext fun h ↦ funext fun k ↦ funext fun u ↦ ?_)
      (funext fun h ↦ funext fun k ↦ funext fun u ↦ ?_))
  -- 1. `aP`
  · have hs : s = -(KronKind.pPrimeKind i).deg := by have := h.down; omega
    have hgs : s.negOnePow = (KronKind.pPrimeKind i).deg.negOnePow := by
      rw [hs, Int.negOnePow_neg]
    rw [gRel2AComplex_d_apply, gCorePComplex_d_eq, (gBlocks_d_aP R b h k u).1,
      p1AVal_d_pA R _ (.abv 0 k) rfl (ppSrcVec_mem R i u)]
    have he4 : p1VVal (gBlocksToP1Var R i j s b) ((graphRaw R i).labelEnd (.abv 0 k) (ppSrcVec R i u)) = 0 :=
      hvVal_e _ fun w hw ↦ (graphRaw R i).labelEnd_apply_ne hw _
    rw [he4, sub_zero, p1LabelBoundary, p1AVal_zero_path, smul_zero, add_zero,
      gradedSign_smul_eq, eEval_zsmul, eEval_labelEnd_abv0, hgs]
    rcases j with _ | _ | _ | m
    · dsimp only [aPFromRPP]; rw [ppSrcEval_vVal_ppSrc, dif_tB (by dsimp [KronKind.pPrimeKind, KronKind.deg] at hs ⊢; omega)]
    · dsimp only [aPFromRPP]
      by_cases hk : k.1 < 2
      · rw [dif_tB hk, dif_tB hk, ppSrcEval_vVal_ppSrc, dif_tB (by dsimp [KronKind.pPrimeKind, KronKind.deg] at hs ⊢; omega)]
      · rw [dif_fB hk, dif_fB hk, smul_zero]
    · dsimp only [aPFromRPP]
      by_cases hk : k.1 = 0
      · rw [if_tB hk, if_tB hk, ppSrcEval_vVal_ppSrc, dif_tB (by dsimp [KronKind.pPrimeKind, KronKind.deg] at hs ⊢; omega)]
      · rw [if_fB hk, if_fB hk, smul_zero]
    · exact smul_zero _
  -- 2. `aRP`
  · have hs : s = 1 - (KronKind.pPrimeKind i).deg := by have := h.down; omega
    have hgs : s.negOnePow = -(KronKind.pPrimeKind i).deg.negOnePow := by
      rw [hs, show (1 : ℤ) - (KronKind.pPrimeKind i).deg = 1 + -(KronKind.pPrimeKind i).deg by omega,
        Int.negOnePow_add, Int.negOnePow_one, Int.negOnePow_neg]; simp
    have hsign : s.negOnePow * (KronKind.pPrimeKind i).deg.negOnePow = (-1 : ℤˣ) := by
      rw [← Int.negOnePow_add, show s + (KronKind.pPrimeKind i).deg = 1 by omega]; decide
    rw [gRel2AComplex_d_apply, gCorePComplex_d_eq, (gBlocks_d_aRP R b h k u).1,
      p1AVal_d_pA R _ (.abvR 0 k) rfl (ppTgtVec_mem R i u)]
    have he4 : p1VVal (gBlocksToP1Var R i j s b) ((graphRaw R i).labelEnd (.abvR 0 k) (ppTgtVec R i u)) = 0 :=
      hvVal_e _ fun w hw ↦ (graphRaw R i).labelEnd_apply_ne hw _
    rw [he4, sub_zero, gradedSign_smul_eq, smul_add, smul_smul, hsign, eEval_add,
      eEval_zsmul, eEval_zsmul, hgs]
    let aTerm : Bool → Fin 3 → R := fun isX r ↦
      match i, u, ra, hs with
      | 0, u, ra, hs => if isX then ra.2.1.1.1 ⟨by omega⟩ r u.castSucc else ra.2.1.1.1 ⟨by omega⟩ r u.succ
      | 1, u, ra, hs => if isX then ra.2.1.1.1 ⟨by omega⟩ r u.castSucc else ra.2.1.1.1 ⟨by omega⟩ r u.succ
      | 2, u, _, _ => u.elim0
      | m + 3, u, ra, hs =>
        if isX then (if hu : u.1 < m then ra.2.1.1.1 ⟨by omega⟩ r ⟨u.1, hu⟩ else 0)
        else (if hu : 0 < u.1 then ra.2.1.1.1 ⟨by omega⟩ r
          ⟨u.1 - 1, by have := u.2; dsimp [KronKind.pPrimeKind, KronKind.dimTgt, KronKind.dimSrc] at *; omega⟩ else 0)
    let rTerm : Bool → Fin 3 → R := fun isX r ↦
      match j, ra, hs with
      | 0, ra, hs => if isX then (ra.2.2.2 ⟨by dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega⟩).1 u r
                     else (ra.2.2.2 ⟨by dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega⟩).2 u r
      | 1, ra, hs => if hr : r.1 < 2 then
                       (if isX then (ra.2.2.2 ⟨by dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega⟩).1 u ⟨r.1, hr⟩
                        else (ra.2.2.2 ⟨by dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega⟩).2 u ⟨r.1, hr⟩)
                     else 0
      | 2, ra, hs => if r.1 = 0 then
                       (if isX then (ra.2.2.2 ⟨by dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega⟩).1 u 0
                        else (ra.2.2.2 ⟨by dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega⟩).2 u 0)
                     else 0
      | _ + 3, _, _ => 0
    have hmul : ∀ (isX : Bool) (r : Fin 3),
        eEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R (.kron 1 isX) rfl * aa R r) (ppTgtVec R i u)) =
          aTerm isX r + rTerm isX r := fun isX r ↦ by
      rw [p1AVal_mul_path, eEval_add, P1ZeroDiffRaw.action_pA, P1ZeroDiffRaw.action_pA, eEval_labelEnd_abv0]
      congr 1
      · dsimp only [aTerm]
        cases isX
        · rw [(labelEnd_kron1_ppTgt R i u).2]
          rcases i with _ | _ | _ | m
          · rw [eEval_aVal_abv0_pp, dif_tB (by omega)]; rfl
          · rw [eEval_aVal_abv0_pp, dif_tB (by omega)]; rfl
          · exact u.elim0
          · dsimp only; by_cases hu : 0 < u.1
            · rw [dif_tB hu, dif_tB hu, eEval_aVal_abv0_pp, dif_tB (by omega)]; rfl
            · rw [dif_fB hu, dif_fB hu, map_zero, eEval_zero]; rfl
        · rw [(labelEnd_kron1_ppTgt R i u).1]
          rcases i with _ | _ | _ | m
          · rw [eEval_aVal_abv0_pp, dif_tB (by omega)]; rfl
          · rw [eEval_aVal_abv0_pp, dif_tB (by omega)]; rfl
          · exact u.elim0
          · dsimp only; by_cases hu : u.1 < m
            · rw [dif_tB hu, dif_tB hu, eEval_aVal_abv0_pp, dif_tB (by omega)]; rfl
            · rw [dif_fB hu, dif_fB hu, map_zero, eEval_zero]; rfl
      · dsimp only [rTerm]
        rcases j with _ | _ | _ | m
        · dsimp only; rw [ppSrcEval_aVal_kron1_pp, dif_tB (by change s = 0 - (KronKind.pPrimeKind i).deg + 1; omega)]
        · dsimp only; by_cases hr : r.1 < 2
          · rw [dif_tB hr, dif_tB hr, ppSrcEval_aVal_kron1_pp, dif_tB (by change s = 0 - (KronKind.pPrimeKind i).deg + 1; omega)]
          · rw [dif_fB hr, dif_fB hr]
        · dsimp only; by_cases hr : r.1 = 0
          · rw [if_tB hr, if_tB hr, ppSrcEval_aVal_kron1_pp, dif_tB (by change s = 0 - (KronKind.pPrimeKind i).deg + 1; omega)]
          · rw [if_fB hr, if_fB hr]
        · rfl
    have hsplit : eEval R j (p1AVal (gBlocksToP1Var R i j s b) (p1LabelBoundary R (.abvR 0 k)) (ppTgtVec R i u)) =
        leftSymKronOp R 3 (.pPrimeKind i) (ra.2.1.1.1 ⟨by omega⟩) k u +
        (if k.1 = 0 then rTerm false 0
         else if k.1 = 1 then rTerm true 0 - rTerm false 1
         else if k.1 = 2 then rTerm true 1 - rTerm false 2
         else rTerm true 2) := by
      have haEq : (if k.1 = 0 then aTerm false 0
          else if k.1 = 1 then aTerm true 0 - aTerm false 1
          else if k.1 = 2 then aTerm true 1 - aTerm false 2
          else aTerm true 2) =
          leftSymKronOp R 3 (.pPrimeKind i) (ra.2.1.1.1 ⟨by omega⟩) k u := by
        rcases i with _ | _ | _ | mi
        · fin_cases k <;>
          · dsimp only [aTerm, leftSymKronOp, leftSymPolyOp, KronKind.pPrimeKind,
              LinearMap.coe_mk, AddHom.coe_mk]
            simp only [Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte]
            (try norm_num); (try simp only [fin3_mk2]); (try ring)
        · fin_cases k <;>
          · dsimp only [aTerm, leftSymKronOp, leftSymPolyOp, KronKind.pPrimeKind,
              LinearMap.coe_mk, AddHom.coe_mk]
            simp only [Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte]
            (try norm_num); (try simp only [fin3_mk2]); (try ring)
        · exact u.elim0
        · fin_cases k <;>
          · dsimp only [aTerm, leftSymKronOp, leftSymDualOp, KronKind.pPrimeKind,
              LinearMap.coe_mk, AddHom.coe_mk]
            simp only [Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte]
            (try norm_num); (try simp only [fin3_mk2])
            try (first | ring | (by_cases h1 : u.1 < mi <;> by_cases h2 : 0 < u.1 <;>
              (simp [h1, h2, Fin.lt_def]; try ring)))
      rw [← haEq]
      fin_cases k <;>
      · dsimp only [p1LabelBoundary, xR, yR]
        simp only [p1AVal_sub_path, eEval_sub, hmul, Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte]
        (try norm_num); (try ring)
    rw [hsplit, Units.neg_smul, Units.neg_smul, one_smul]
    suffices hrEq : (KronKind.pPrimeKind i).deg.negOnePow •
        eEval R j ((graphRaw R j).labelEnd (.abvR 0 k) (p1VVal (gBlocksToP1Var R i j s b) (ppTgtVec R i u))) +
        (if k.1 = 0 then rTerm false 0
         else if k.1 = 1 then rTerm true 0 - rTerm false 1
         else if k.1 = 2 then rTerm true 1 - rTerm false 2
         else rTerm true 2) = aRPFromRPP R i j ra.2.2 h k u by
      dsimp only; rw [← hrEq]; ring
    rw [eEval_labelEnd_abvR0]
    rcases j with _ | _ | _ | mj <;> fin_cases k <;>
    · dsimp only [rTerm, aRPFromRPP]
      simp only [ppTgtEval_vVal_ppTgt, KronKind.pPrimeKind, KronKind.deg, hs,
        Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte, smul_zero, zero_add, add_zero]
      (try norm_num); (try simp only [fin3_mk2]); (try ring)
  -- 3. `bP`
  · have hs : s = -(KronKind.pPrimeKind i).deg := by have := h.down; omega
    have hgs : s.negOnePow = (KronKind.pPrimeKind i).deg.negOnePow := by
      rw [hs, Int.negOnePow_neg]
    rw [gRel2AComplex_d_apply, gCorePComplex_d_eq, (gBlocks_d_aP R b h k u).2,
      p1AVal_d_pA R _ (.abv 1 k) rfl (ppSrcVec_mem R i u)]
    have he4 : p1VVal (gBlocksToP1Var R i j s b) ((graphRaw R i).labelEnd (.abv 1 k) (ppSrcVec R i u)) = 0 :=
      hvVal_e _ fun w hw ↦ (graphRaw R i).labelEnd_apply_ne hw _
    rw [he4, sub_zero, p1LabelBoundary, p1AVal_zero_path, smul_zero, add_zero,
      gradedSign_smul_eq, eEval_zsmul, eEval_labelEnd_abv1, hgs]
    rcases j with _ | _ | _ | m
    · dsimp only [bPFromRPP]; rw [ppSrcEval_vVal_ppSrc, dif_tB (by dsimp [KronKind.pPrimeKind, KronKind.deg] at hs ⊢; omega)]
    · dsimp only [bPFromRPP]
      by_cases hk : 1 ≤ k.1
      · rw [dif_tB hk, dif_tB hk, ppSrcEval_vVal_ppSrc, dif_tB (by dsimp [KronKind.pPrimeKind, KronKind.deg] at hs ⊢; omega)]
      · rw [dif_fB hk, dif_fB hk, smul_zero]
    · dsimp only [bPFromRPP]
      by_cases hk : k.1 = 2
      · rw [if_tB hk, if_tB hk, ppSrcEval_vVal_ppSrc, dif_tB (by dsimp [KronKind.pPrimeKind, KronKind.deg] at hs ⊢; omega)]
      · rw [if_fB hk, if_fB hk, smul_zero]
    · exact smul_zero _
  -- 4. `bRP`
  · have hs : s = 1 - (KronKind.pPrimeKind i).deg := by have := h.down; omega
    have hgs : s.negOnePow = -(KronKind.pPrimeKind i).deg.negOnePow := by
      rw [hs, show (1 : ℤ) - (KronKind.pPrimeKind i).deg = 1 + -(KronKind.pPrimeKind i).deg by omega,
        Int.negOnePow_add, Int.negOnePow_one, Int.negOnePow_neg]; simp
    have hsign : s.negOnePow * (KronKind.pPrimeKind i).deg.negOnePow = (-1 : ℤˣ) := by
      rw [← Int.negOnePow_add, show s + (KronKind.pPrimeKind i).deg = 1 by omega]; decide
    rw [gRel2AComplex_d_apply, gCorePComplex_d_eq, (gBlocks_d_aRP R b h k u).2,
      p1AVal_d_pA R _ (.abvR 1 k) rfl (ppTgtVec_mem R i u)]
    have he4 : p1VVal (gBlocksToP1Var R i j s b) ((graphRaw R i).labelEnd (.abvR 1 k) (ppTgtVec R i u)) = 0 :=
      hvVal_e _ fun w hw ↦ (graphRaw R i).labelEnd_apply_ne hw _
    rw [he4, sub_zero, gradedSign_smul_eq, smul_add, smul_smul, hsign, eEval_add,
      eEval_zsmul, eEval_zsmul, hgs]
    let bTerm : Bool → Fin 3 → R := fun isX r ↦
      match i, u, ra, hs with
      | 0, u, ra, hs => if isX then ra.2.1.2.1 ⟨by omega⟩ r u.castSucc else ra.2.1.2.1 ⟨by omega⟩ r u.succ
      | 1, u, ra, hs => if isX then ra.2.1.2.1 ⟨by omega⟩ r u.castSucc else ra.2.1.2.1 ⟨by omega⟩ r u.succ
      | 2, u, _, _ => u.elim0
      | m + 3, u, ra, hs =>
        if isX then (if hu : u.1 < m then ra.2.1.2.1 ⟨by omega⟩ r ⟨u.1, hu⟩ else 0)
        else (if hu : 0 < u.1 then ra.2.1.2.1 ⟨by omega⟩ r
          ⟨u.1 - 1, by have := u.2; dsimp [KronKind.pPrimeKind, KronKind.dimTgt, KronKind.dimSrc] at *; omega⟩ else 0)
    let rTerm : Bool → Fin 3 → R := fun isX r ↦
      match j, ra, hs with
      | 0, ra, hs => if isX then (ra.2.2.2 ⟨by dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega⟩).1 u r
                     else (ra.2.2.2 ⟨by dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega⟩).2 u r
      | 1, ra, hs => if hr : 1 ≤ r.1 then
                       (if isX then (ra.2.2.2 ⟨by dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega⟩).1 u
                         ⟨r.1 - 1, by dsimp [KronKind.pPrimeKind, KronKind.dimSrc]; omega⟩
                        else (ra.2.2.2 ⟨by dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega⟩).2 u
                         ⟨r.1 - 1, by dsimp [KronKind.pPrimeKind, KronKind.dimSrc]; omega⟩)
                     else 0
      | 2, ra, hs => if r.1 = 2 then
                       (if isX then (ra.2.2.2 ⟨by dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega⟩).1 u 0
                        else (ra.2.2.2 ⟨by dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega⟩).2 u 0)
                     else 0
      | _ + 3, _, _ => 0
    have hmul : ∀ (isX : Bool) (r : Fin 3),
        eEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R (.kron 1 isX) rfl * ab R r) (ppTgtVec R i u)) =
          bTerm isX r + rTerm isX r := fun isX r ↦ by
      rw [p1AVal_mul_path, eEval_add, P1ZeroDiffRaw.action_pA, P1ZeroDiffRaw.action_pA, eEval_labelEnd_abv1]
      congr 1
      · dsimp only [bTerm]
        cases isX
        · rw [(labelEnd_kron1_ppTgt R i u).2]
          rcases i with _ | _ | _ | m
          · rw [eEval_aVal_abv1_pp, dif_tB (by omega)]; rfl
          · rw [eEval_aVal_abv1_pp, dif_tB (by omega)]; rfl
          · exact u.elim0
          · dsimp only; by_cases hu : 0 < u.1
            · rw [dif_tB hu, dif_tB hu, eEval_aVal_abv1_pp, dif_tB (by omega)]; rfl
            · rw [dif_fB hu, dif_fB hu, map_zero, eEval_zero]; rfl
        · rw [(labelEnd_kron1_ppTgt R i u).1]
          rcases i with _ | _ | _ | m
          · rw [eEval_aVal_abv1_pp, dif_tB (by omega)]; rfl
          · rw [eEval_aVal_abv1_pp, dif_tB (by omega)]; rfl
          · exact u.elim0
          · dsimp only; by_cases hu : u.1 < m
            · rw [dif_tB hu, dif_tB hu, eEval_aVal_abv1_pp, dif_tB (by omega)]; rfl
            · rw [dif_fB hu, dif_fB hu, map_zero, eEval_zero]; rfl
      · dsimp only [rTerm]
        rcases j with _ | _ | _ | m
        · dsimp only; rw [ppSrcEval_aVal_kron1_pp, dif_tB (by change s = 0 - (KronKind.pPrimeKind i).deg + 1; omega)]
        · dsimp only; by_cases hr : 1 ≤ r.1
          · rw [dif_tB hr, dif_tB hr, ppSrcEval_aVal_kron1_pp, dif_tB (by change s = 0 - (KronKind.pPrimeKind i).deg + 1; omega)]
          · rw [dif_fB hr, dif_fB hr]
        · dsimp only; by_cases hr : r.1 = 2
          · rw [if_tB hr, if_tB hr, ppSrcEval_aVal_kron1_pp, dif_tB (by change s = 0 - (KronKind.pPrimeKind i).deg + 1; omega)]
          · rw [if_fB hr, if_fB hr]
        · rfl
    have hsplit : eEval R j (p1AVal (gBlocksToP1Var R i j s b) (p1LabelBoundary R (.abvR 1 k)) (ppTgtVec R i u)) =
        leftSymKronOp R 3 (.pPrimeKind i) (ra.2.1.2.1 ⟨by omega⟩) k u +
        (if k.1 = 0 then rTerm false 0
         else if k.1 = 1 then rTerm true 0 - rTerm false 1
         else if k.1 = 2 then rTerm true 1 - rTerm false 2
         else rTerm true 2) := by
      have hbEq : (if k.1 = 0 then bTerm false 0
          else if k.1 = 1 then bTerm true 0 - bTerm false 1
          else if k.1 = 2 then bTerm true 1 - bTerm false 2
          else bTerm true 2) =
          leftSymKronOp R 3 (.pPrimeKind i) (ra.2.1.2.1 ⟨by omega⟩) k u := by
        rcases i with _ | _ | _ | mi
        · fin_cases k <;>
          · dsimp only [bTerm, leftSymKronOp, leftSymPolyOp, KronKind.pPrimeKind,
              LinearMap.coe_mk, AddHom.coe_mk]
            simp only [Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte]
            (try norm_num); (try simp only [fin3_mk2]); (try ring)
        · fin_cases k <;>
          · dsimp only [bTerm, leftSymKronOp, leftSymPolyOp, KronKind.pPrimeKind,
              LinearMap.coe_mk, AddHom.coe_mk]
            simp only [Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte]
            (try norm_num); (try simp only [fin3_mk2]); (try ring)
        · exact u.elim0
        · fin_cases k <;>
          · dsimp only [bTerm, leftSymKronOp, leftSymDualOp, KronKind.pPrimeKind,
              LinearMap.coe_mk, AddHom.coe_mk]
            simp only [Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte]
            (try norm_num); (try simp only [fin3_mk2])
            try (first | ring | (by_cases h1 : u.1 < mi <;> by_cases h2 : 0 < u.1 <;>
              (simp [h1, h2, Fin.lt_def]; try ring)))
      rw [← hbEq]
      fin_cases k <;>
      · dsimp only [p1LabelBoundary, xR, yR]
        simp only [p1AVal_sub_path, eEval_sub, hmul, Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte]
        (try norm_num); (try ring)
    rw [hsplit, Units.neg_smul, Units.neg_smul, one_smul]
    suffices hrEq : (KronKind.pPrimeKind i).deg.negOnePow •
        eEval R j ((graphRaw R j).labelEnd (.abvR 1 k) (p1VVal (gBlocksToP1Var R i j s b) (ppTgtVec R i u))) +
        (if k.1 = 0 then rTerm false 0
         else if k.1 = 1 then rTerm true 0 - rTerm false 1
         else if k.1 = 2 then rTerm true 1 - rTerm false 2
         else rTerm true 2) = bRPFromRPP R i j ra.2.2 h k u by
      dsimp only; rw [← hrEq]; ring
    rw [eEval_labelEnd_abvR1]
    rcases j with _ | _ | _ | mj <;> fin_cases k <;>
    · dsimp only [rTerm, bRPFromRPP]
      simp only [ppTgtEval_vVal_ppTgt, KronKind.pPrimeKind, KronKind.deg, hs,
        Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte, smul_zero, zero_add, add_zero, smul_neg]
      (try norm_num); (try simp only [fin3_mk2]); (try ring)

/-- Exact `rel2P` differential inside `gRel2AComplex`. -/
lemma gRel2A_d_rel2P_eq {i j : ℕ} {s : ℤ} (ra : GRel2AX R i j s) :
    ((gRel2AComplex R i j).d s ra).1 =
      (fun h u v ↦
          (if hv : j ≤ v.1 ∧ v.1 < j + 3 then ra.2.1.1.1 ⟨by have := h.down; omega⟩ ⟨v.1 - j, by omega⟩ u else 0) -
          (if hv : v.1 < 3 then ra.2.1.2.1 ⟨by have := h.down; omega⟩ ⟨v.1, hv⟩ u else 0) -
          rel2PFromRPP R i j ra.2.2 h u v,
       fun h u v ↦
          kronBilinOp R (.pPrimeKind i) (.poly (j + 3)) (ra.1.1 ⟨by have := h.down; omega⟩) u v +
          rel2SPFromRPP R i j ra.2.2 h u v -
          ((if v.1 = j then -(ra.2.1.1.2 ⟨by have := h.down; omega⟩ 0 u) else 0) -
           (if v.1 = j + 3 then -(ra.2.1.1.2 ⟨by have := h.down; omega⟩ 3 u) else 0) -
           (if v.1 = j + 1 then -(ra.2.1.1.2 ⟨by have := h.down; omega⟩ 1 u) else 0) -
           (if v.1 = j + 2 then -(ra.2.1.1.2 ⟨by have := h.down; omega⟩ 2 u) else 0)) -
          ((if v.1 = 0 then ra.2.1.2.2 ⟨by have := h.down; omega⟩ 0 u else 0) -
           (if v.1 = 3 then ra.2.1.2.2 ⟨by have := h.down; omega⟩ 3 u else 0) -
           (if v.1 = 1 then ra.2.1.2.2 ⟨by have := h.down; omega⟩ 1 u else 0) -
           (if v.1 = 2 then ra.2.1.2.2 ⟨by have := h.down; omega⟩ 2 u else 0))) := by
  let b : GBlocksX R i j s := ((0, 0), (0, (0, (ra, 0))))
  have hvVal_ne : ∀ (x : (graphRaw R i).Carrier) (w : Fin 8), x w = 0 →
      p1VVal (gBlocksToP1Var R i j s b) x w = 0 := fun x w hxw ↦ by
    have hp : (graphRaw R i).projV w x = 0 := by
      funext v; by_cases hv : v = w
      · subst hv; rw [(graphRaw R i).projV_apply_self, hxw]; rfl
      · exact (graphRaw R i).projV_apply_ne hv x
    have h0 := congrFun (p1VVal_projV (gBlocksToP1Var R i j s b) w x) w
    rw [hp, map_zero, (graphRaw R j).projV_apply_self] at h0
    exact h0.symm
  have hqTgt0 : ∀ u, p1VVal (gBlocksToP1Var R i j s b) (qTgtVec R i u) = 0 := fun u ↦ by
    funext w; by_cases hw : w = 6
    · subst hw
      refine Prod.ext (funext fun v ↦ ?_) (funext fun r ↦ r.elim0)
      change qTgtEval R j (p1VVal (gBlocksToP1Var R i j s b) (qTgtVec R i u)) v = 0
      rw [qTgtEval_vVal_qTgt]; split_ifs <;> rfl
    · exact hvVal_ne (qTgtVec R i u) w (singleV_apply_ne R (graphRaw R i) hw _)
  have hvVal_qTgt : ∀ x : (graphRaw R i).Carrier, (∀ w ≠ 6, x w = 0) →
      p1VVal (gBlocksToP1Var R i j s b) x = 0 := fun x hx ↦ by
    have heq : x = ∑ u : Fin (i + 3), (qTgtEval R i x u) • qTgtVec R i u := by
      funext w; by_cases hw : w = 6
      · subst hw
        refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0)
        rw [Finset.sum_apply, Prod.fst_sum, Finset.sum_apply]
        simp only [Pi.smul_apply, Prod.smul_fst, qTgtVec, qTgtEval]
        rw [Finset.sum_congr rfl fun c _ ↦ by rw [singleV_apply_self R (graphRaw R i) 6]]
        simp [Pi.single_apply]
      · rw [hx w hw, Finset.sum_apply]
        exact (Finset.sum_eq_zero fun u _ ↦ by rw [Pi.smul_apply, qTgtVec, singleV_apply_ne R (graphRaw R i) hw, smul_zero]).symm
    rw [heq, map_sum]; exact Finset.sum_eq_zero fun u _ ↦ by rw [map_smul, hqTgt0, smul_zero]
  have haVal_src_zero : ∀ (l : P1Label) (hl0 : l.isPin = false) (hl2 : labelLayer l = 2)
      (x : (graphRaw R i).Carrier),
      (p1AVal (gBlocksToP1Var R i j s b) (pA R l hl0) x) l.src = 0 →
      p1AVal (gBlocksToP1Var R i j s b) (pA R l hl0) x = 0 := fun l hl0 hl2 x hx ↦ by
    funext w; by_cases hw : w = l.src
    · subst hw; exact hx
    · exact p1AVal_gBlocksToP1Var_ne_src R b l hl0 hl2 x hw
  have hq_h : ∀ (w : Fin 2) (k : Fin 3),
      p1AVal (gBlocksToP1Var R i j s b) (pA R (.q w k) rfl) (hVec R i) = 0 := fun w k ↦ by
    rcases w with ⟨w, hw⟩; interval_cases w
    · apply haVal_src_zero _ rfl rfl
      refine Prod.ext (funext fun v ↦ ?_) (funext fun r ↦ r.elim0)
      change qTgtEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R (.q 0 k) rfl) (hVec R i)) v = 0
      rw [qTgtEval_aVal_q0]; split_ifs <;> rfl
    · apply haVal_src_zero _ rfl rfl
      refine Prod.ext (funext fun v ↦ ?_) (funext fun r ↦ r.elim0)
      change qTgtEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R (.q 1 k) rfl) (hVec R i)) v = 0
      rw [qTgtEval_aVal_q1]; split_ifs <;> rfl
  have hqR_h : ∀ (w : Fin 2) (k : Fin 2),
      p1AVal (gBlocksToP1Var R i j s b) (pA R (.qR w k) rfl) (hVec R i) = 0 := fun w k ↦ by
    rcases w with ⟨w, hw⟩; interval_cases w
    · apply haVal_src_zero _ rfl rfl
      refine Prod.ext (funext fun v ↦ ?_) (funext fun r ↦ r.elim0)
      change qSrcEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R (.qR 0 k) rfl) (hVec R i)) v = 0
      rw [qSrcEval_aVal_qR0]; split_ifs <;> rfl
    · apply haVal_src_zero _ rfl rfl
      refine Prod.ext (funext fun v ↦ ?_) (funext fun r ↦ r.elim0)
      change qSrcEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R (.qR 1 k) rfl) (hVec R i)) v = 0
      rw [qSrcEval_aVal_qR1]; split_ifs <;> rfl
  have hk2_q : ∀ isX u, p1AVal (gBlocksToP1Var R i j s b) (pA R (.kron 2 isX) rfl) (qTgtVec R i u) = 0 := fun isX u ↦ by
    apply haVal_src_zero _ rfl rfl
    refine Prod.ext (funext fun v ↦ ?_) (funext fun r ↦ r.elim0)
    change qSrcEval R j _ v = 0; rw [qSrcEval_aVal_kron2]; split_ifs <;> rfl
  have haVal_q : ∀ (w : Fin 2) (k : Fin 3) (x : (graphRaw R i).Carrier), (∀ v ≠ 5, x v = 0) →
      p1AVal (gBlocksToP1Var R i j s b) (pA R (.q w k) rfl) x = 0 := fun w k x hx ↦ by
    have heq : x = (hEval R i x) • hVec R i := by
      funext v; by_cases hv : v = 5
      · subst hv
        refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0)
        fin_cases r; dsimp only [hVec, hEval]
        rw [Pi.smul_apply, Prod.smul_fst, singleV_apply_self]; simp
      · rw [hx v hv, Pi.smul_apply, hVec, singleV_apply_ne R (graphRaw R i) hv, smul_zero]
    rw [heq, map_smul, hq_h w k, smul_zero]
  have haVal_qR : ∀ (w : Fin 2) (k : Fin 2) (x : (graphRaw R i).Carrier), (∀ v ≠ 5, x v = 0) →
      p1AVal (gBlocksToP1Var R i j s b) (pA R (.qR w k) rfl) x = 0 := fun w k x hx ↦ by
    have heq : x = (hEval R i x) • hVec R i := by
      funext v; by_cases hv : v = 5
      · subst hv
        refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0)
        fin_cases r; dsimp only [hVec, hEval]
        rw [Pi.smul_apply, Prod.smul_fst, singleV_apply_self]; simp
      · rw [hx v hv, Pi.smul_apply, hVec, singleV_apply_ne R (graphRaw R i) hv, smul_zero]
    rw [heq, map_smul, hqR_h w k, smul_zero]
  have haVal_k2 : ∀ (isX : Bool) (x : (graphRaw R i).Carrier), (∀ v ≠ 6, x v = 0) →
      p1AVal (gBlocksToP1Var R i j s b) (pA R (.kron 2 isX) rfl) x = 0 := fun isX x hx ↦ by
    have heq : x = ∑ u : Fin (i + 3), (qTgtEval R i x u) • qTgtVec R i u := by
      funext v; by_cases hv : v = 6
      · subst hv
        refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0)
        rw [Finset.sum_apply, Prod.fst_sum, Finset.sum_apply]
        simp only [Pi.smul_apply, Prod.smul_fst, qTgtVec, qTgtEval]
        rw [Finset.sum_congr rfl fun c _ ↦ by rw [singleV_apply_self R (graphRaw R i) 6]]
        simp [Pi.single_apply]
      · rw [hx v hv, Finset.sum_apply]
        exact (Finset.sum_eq_zero fun u _ ↦ by rw [Pi.smul_apply, qTgtVec, singleV_apply_ne R (graphRaw R i) hv, smul_zero]).symm
    rw [heq, map_sum]; exact Finset.sum_eq_zero fun u _ ↦ by rw [map_smul, hk2_q isX u, smul_zero]
  refine Prod.ext (funext fun h ↦ funext fun u ↦ funext fun v ↦ ?_)
    (funext fun h ↦ funext fun u ↦ funext fun v ↦ ?_)
  -- 1. `rel2` on `P'_i`
  · have hs : s = 1 - (KronKind.pPrimeKind i).deg := by have := h.down; omega
    have hgs : s.negOnePow = -(KronKind.pPrimeKind i).deg.negOnePow := by
      rw [hs, show (1 : ℤ) - (KronKind.pPrimeKind i).deg = 1 + -(KronKind.pPrimeKind i).deg by omega,
        Int.negOnePow_add, Int.negOnePow_one, Int.negOnePow_neg]; simp
    have hsign : s.negOnePow * (KronKind.pPrimeKind i).deg.negOnePow = (-1 : ℤˣ) := by
      rw [← Int.negOnePow_add, show s + (KronKind.pPrimeKind i).deg = 1 by omega]; decide
    rw [gRel2AComplex_d_apply, gCorePComplex_d_eq, gBlocks_d_rel2P R b h u v,
      p1AVal_d_pA R _ .rel2 rfl (ppSrcVec_mem R i u)]
    have hv6 : p1VVal (gBlocksToP1Var R i j s b) ((graphRaw R i).labelEnd .rel2 (ppSrcVec R i u)) = 0 :=
      hvVal_qTgt _ fun w hw ↦ (graphRaw R i).labelEnd_apply_ne hw _
    rw [hv6, sub_zero, gradedSign_smul_eq, smul_add, smul_smul, hsign, qTgtEval_add,
      qTgtEval_zsmul, qTgtEval_zsmul, hgs, Units.neg_smul, Units.neg_smul, one_smul]
    have hdot0 : ∀ (k : Fin 3),
        qTgtEval R j (p1AVal (gBlocksToP1Var R i j s b)
          (pA R (.abv 0 k) rfl * at_ R * pA R (.q 0 k) rfl) (ppSrcVec R i u)) v =
          if v.1 = j + k.1 then -(ra.2.1.1.1 ⟨by omega⟩ k u) else 0 := fun k ↦ by
      rw [p1AVal_mul_path, qTgtEval_add, p1AVal_mul_path, map_add, qTgtEval_add]
      simp only [P1ZeroDiffRaw.action_pA, map_mul, MulOpposite.unop_mul, mul_apply_eq_comp,
        p1AVal_gBlocks_t_zero, map_zero, qTgtEval_zero, zero_add, add_zero]
      rw [haVal_q 0 k _ (fun w hw ↦ (graphRaw R i).labelEnd_apply_ne (l := .t) hw _), qTgtEval_zero, zero_add]
      rw [qTgtEval_labelEnd_q0, hEval_labelEnd_t, eEval_aVal_abv0_pp, dif_tB (by omega)]
    have hdot1 : ∀ (k : Fin 3),
        qTgtEval R j (p1AVal (gBlocksToP1Var R i j s b)
          (pA R (.abv 1 k) rfl * at_ R * pA R (.q 1 k) rfl) (ppSrcVec R i u)) v =
          if v.1 = k.1 then ra.2.1.2.1 ⟨by omega⟩ k u else 0 := fun k ↦ by
      rw [p1AVal_mul_path, qTgtEval_add, p1AVal_mul_path, map_add, qTgtEval_add]
      simp only [P1ZeroDiffRaw.action_pA, map_mul, MulOpposite.unop_mul, mul_apply_eq_comp,
        p1AVal_gBlocks_t_zero, map_zero, qTgtEval_zero, zero_add, add_zero]
      rw [haVal_q 1 k _ (fun w hw ↦ (graphRaw R i).labelEnd_apply_ne (l := .t) hw _), qTgtEval_zero, zero_add]
      rw [qTgtEval_labelEnd_q1, hEval_labelEnd_t, eEval_aVal_abv1_pp, dif_tB (by omega)]
    dsimp only [p1LabelBoundary, dot3]
    rw [p1AVal_sub_path, p1AVal_gBlocks_dot4_cV_zero, sub_zero,
      p1AVal_add_path, p1AVal_add_path, p1AVal_add_path, p1AVal_add_path, p1AVal_add_path]
    dsimp only [aa, ab, aq0, aq1]
    simp only [qTgtEval_add, hdot0 0, hdot0 1, hdot0 2, hdot1 0, hdot1 1, hdot1 2,
      qTgtEval_labelEnd_rel2, Fin.val_zero, Fin.val_one, Fin.val_two]
    have ha : (if v.1 = j + 0 then -(ra.2.1.1.1 ⟨by omega⟩ 0 u) else 0) +
        (if v.1 = j + 1 then -(ra.2.1.1.1 ⟨by omega⟩ 1 u) else 0) +
        (if v.1 = j + 2 then -(ra.2.1.1.1 ⟨by omega⟩ 2 u) else 0) =
        -(if hv : j ≤ v.1 ∧ v.1 < j + 3 then ra.2.1.1.1 ⟨by omega⟩ ⟨v.1 - j, by omega⟩ u else 0) := by
      by_cases h0 : v.1 = j
      · have hv : j ≤ v.1 ∧ v.1 < j + 3 := by omega
        rw [dif_tB hv]; simp [h0]
      · by_cases h1 : v.1 = j + 1
        · have hv : j ≤ v.1 ∧ v.1 < j + 3 := by omega
          rw [dif_tB hv]; simp [h1]
        · by_cases h2 : v.1 = j + 2
          · have hv : j ≤ v.1 ∧ v.1 < j + 3 := by omega
            rw [dif_tB hv]; simp [h2, fin3_mk2]
          · have hv : ¬ (j ≤ v.1 ∧ v.1 < j + 3) := by omega
            rw [dif_fB hv]; simp [h0, h1, h2]
    have hb : (if v.1 = 0 then ra.2.1.2.1 ⟨by omega⟩ 0 u else 0) +
        (if v.1 = 1 then ra.2.1.2.1 ⟨by omega⟩ 1 u else 0) +
        (if v.1 = 2 then ra.2.1.2.1 ⟨by omega⟩ 2 u else 0) =
        (if hv : v.1 < 3 then ra.2.1.2.1 ⟨by omega⟩ ⟨v.1, hv⟩ u else 0) := by
      by_cases h0 : v.1 = 0
      · have hv : v.1 < 3 := by omega
        rw [dif_tB hv]; simp [h0]
      · by_cases h1 : v.1 = 1
        · have hv : v.1 < 3 := by omega
          rw [dif_tB hv]; simp [h1]
        · by_cases h2 : v.1 = 2
          · have hv : v.1 < 3 := by omega
            rw [dif_tB hv]; simp [h2, fin3_mk2]
          · have hv : ¬ (v.1 < 3) := by omega
            rw [dif_fB hv]; simp [h0, h1, h2]
    rw [ha, hb]
    rcases j with _ | _ | _ | m
    · dsimp only [rel2PFromRPP]; rw [smul_zero]; ring
    · dsimp only [rel2PFromRPP]; rw [smul_zero]; ring
    · dsimp only [rel2PFromRPP]; rw [smul_zero]; ring
    · dsimp only [rel2PFromRPP]
      by_cases hv : 3 ≤ v.1 ∧ v.1 ≤ m + 2
      · rw [dif_tB hv, dif_tB hv, ppSrcEval_vVal_ppSrc,
          dif_tB (by dsimp [KronKind.pPrimeKind, KronKind.deg] at hs ⊢; omega)]
        change -((KronKind.pPrimeKind i).deg.negOnePow • (ra.2.2.1 _).2 u _) + _ = _
        ring
      · rw [dif_fB hv, dif_fB hv, smul_zero]; ring
  -- 2. `rel2S` on `P'_i`
  · have hs : s = 2 - (KronKind.pPrimeKind i).deg := by have := h.down; omega
    have hsign : s.negOnePow * (KronKind.pPrimeKind i).deg.negOnePow = (1 : ℤˣ) := by
      rw [← Int.negOnePow_add, show s + (KronKind.pPrimeKind i).deg = 2 by omega]; decide
    rw [gRel2AComplex_d_apply, gCorePComplex_d_eq, gBlocks_d_rel2SP R b h u v,
      p1AVal_d_pA R _ .rel2S rfl (ppTgtVec_mem R i u)]
    simp only [labelEnd_rel2S_zero, LinearMap.zero_apply, map_zero, sub_self, zero_add,
      gradedSign_smul_eq, smul_smul, hsign, one_smul]
    have hqr0 : ∀ (k : Fin 3) (r : Fin 2),
        p1AVal (gBlocksToP1Var R i j s b)
          (pA R (.kron 1 true) rfl * pA R (.abv 0 k) rfl * at_ R * pA R (.qR 0 r) rfl) (ppTgtVec R i u) = 0 := fun k r ↦ by
      rw [p1AVal_mul_path, P1ZeroDiffRaw.action_pA, labelEnd_qR_zero, LinearMap.zero_apply, add_zero]
      simp only [map_mul, MulOpposite.unop_mul, mul_apply_eq_comp, P1ZeroDiffRaw.action_pA]
      exact haVal_qR 0 r _ fun w hw ↦ (graphRaw R i).labelEnd_apply_ne (l := .t) hw _
    have hqr1 : ∀ (k : Fin 3) (r : Fin 2),
        p1AVal (gBlocksToP1Var R i j s b)
          (pA R (.kron 1 true) rfl * pA R (.abv 1 k) rfl * at_ R * pA R (.qR 1 r) rfl) (ppTgtVec R i u) = 0 := fun k r ↦ by
      rw [p1AVal_mul_path, P1ZeroDiffRaw.action_pA, labelEnd_qR_zero, LinearMap.zero_apply, add_zero]
      simp only [map_mul, MulOpposite.unop_mul, mul_apply_eq_comp, P1ZeroDiffRaw.action_pA]
      exact haVal_qR 1 r _ fun w hw ↦ (graphRaw R i).labelEnd_apply_ne (l := .t) hw _
    have htele0 : ∀ (k : Fin 4) (m : Fin 3) (isX : Bool),
        qSrcEval R j (p1AVal (gBlocksToP1Var R i j s b)
          (pA R (.abvR 0 k) rfl * at_ R * pA R (.q 0 m) rfl * pA R (.kron 2 isX) rfl) (ppTgtVec R i u)) v =
          if (if isX then v.1 = j + m.1 else v.1 = j + m.1 + 1) then -(ra.2.1.1.2 ⟨by omega⟩ k u) else 0 := fun k m isX ↦ by
      rw [p1AVal_mul_path, qSrcEval_add, p1AVal_mul_path, map_add, qSrcEval_add, p1AVal_mul_path,
        map_add, map_add, qSrcEval_add]
      simp only [P1ZeroDiffRaw.action_pA, map_mul, MulOpposite.unop_mul, mul_apply_eq_comp,
        p1AVal_gBlocks_t_zero, map_zero, qSrcEval_zero, zero_add, add_zero]
      rw [haVal_k2 isX _ (fun w hw ↦ (graphRaw R i).labelEnd_apply_ne (l := .q 0 m) hw _),
        haVal_q 0 m _ (fun w hw ↦ (graphRaw R i).labelEnd_apply_ne (l := .t) hw _),
        map_zero, qSrcEval_zero, zero_add, zero_add]
      have hvlt := v.2; have hmlt := m.2
      cases isX
      · rw [(qSrcEval_labelEnd_kron2 R j _ v).2]
        dsimp only [polyMulY, mkLM, LinearMap.coe_mk, AddHom.coe_mk]
        by_cases hv0 : 0 < v.1
        · rw [dif_tB hv0, qTgtEval_labelEnd_q0, hEval_labelEnd_t, eEval_aVal_abvR0_pp, dif_tB (by omega)]
          by_cases hveq : v.1 = j + m.1 + 1
          · rw [if_tB (by dsimp only; omega), if_tB (by simp; omega)]
          · rw [if_fB (by dsimp only; omega), if_fB (by simp; omega)]
        · rw [dif_fB hv0, if_fB (by simp; omega)]
      · rw [(qSrcEval_labelEnd_kron2 R j _ v).1]
        dsimp only [polyMulX, mkLM, LinearMap.coe_mk, AddHom.coe_mk]
        by_cases hv : v.1 < j + 3
        · rw [dif_tB hv, qTgtEval_labelEnd_q0, hEval_labelEnd_t, eEval_aVal_abvR0_pp, dif_tB (by omega)]; simp; rfl
        · rw [dif_fB hv, if_fB (by simp; omega)]
    have htele1 : ∀ (k : Fin 4) (m : Fin 3) (isX : Bool),
        qSrcEval R j (p1AVal (gBlocksToP1Var R i j s b)
          (pA R (.abvR 1 k) rfl * at_ R * pA R (.q 1 m) rfl * pA R (.kron 2 isX) rfl) (ppTgtVec R i u)) v =
          if (if isX then v.1 = m.1 else v.1 = m.1 + 1) then ra.2.1.2.2 ⟨by omega⟩ k u else 0 := fun k m isX ↦ by
      rw [p1AVal_mul_path, qSrcEval_add, p1AVal_mul_path, map_add, qSrcEval_add, p1AVal_mul_path,
        map_add, map_add, qSrcEval_add]
      simp only [P1ZeroDiffRaw.action_pA, map_mul, MulOpposite.unop_mul, mul_apply_eq_comp,
        p1AVal_gBlocks_t_zero, map_zero, qSrcEval_zero, zero_add, add_zero]
      rw [haVal_k2 isX _ (fun w hw ↦ (graphRaw R i).labelEnd_apply_ne (l := .q 1 m) hw _),
        haVal_q 1 m _ (fun w hw ↦ (graphRaw R i).labelEnd_apply_ne (l := .t) hw _),
        map_zero, qSrcEval_zero, zero_add, zero_add]
      have hvlt := v.2; have hmlt := m.2
      cases isX
      · rw [(qSrcEval_labelEnd_kron2 R j _ v).2]
        dsimp only [polyMulY, mkLM, LinearMap.coe_mk, AddHom.coe_mk]
        by_cases hv0 : 0 < v.1
        · rw [dif_tB hv0, qTgtEval_labelEnd_q1, hEval_labelEnd_t, eEval_aVal_abvR1_pp, dif_tB (by omega)]
          by_cases hveq : v.1 = m.1 + 1
          · rw [if_tB (by dsimp only; omega), if_tB (by simp; omega)]
          · rw [if_fB (by dsimp only; omega), if_fB (by simp; omega)]
        · rw [dif_fB hv0, if_fB (by simp; omega)]
      · rw [(qSrcEval_labelEnd_kron2 R j _ v).1]
        dsimp only [polyMulX, mkLM, LinearMap.coe_mk, AddHom.coe_mk]
        by_cases hv : v.1 < j + 3
        · rw [dif_tB hv, qTgtEval_labelEnd_q1, hEval_labelEnd_t, eEval_aVal_abvR1_pp, dif_tB (by omega)]; simp; rfl
        · rw [dif_fB hv, if_fB (by simp; omega)]
    have hrel2_term : ∀ (bR bQ : Bool),
        qSrcEval R j (p1AVal (gBlocksToP1Var R i j s b)
          (pA R (.kron 1 bR) rfl * ar2 R * pA R (.kron 2 bQ) rfl) (ppTgtVec R i u)) v =
          (if bQ then polyMulX R (j + 3) else polyMulY R (j + 3))
            ((finLinEquiv R (KronKind.pPrimeKind i).dimSrc (Fin (j + 3) → R)).symm (ra.1.1 ⟨by omega⟩)
              ((if bR then (KronKind.pPrimeKind i).xAct R else (KronKind.pPrimeKind i).yAct R) (Pi.single u 1))) v +
          (match j, ra, hs with
           | 0, _, _ | 1, _, _ | 2, _, _ => 0
           | m + 3, ra, hs =>
             if bQ then
               (if hv : 3 ≤ v.1 ∧ v.1 ≤ m + 2 then
                 (if bR then (ra.2.2.2 ⟨by dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega⟩).1 u
                   ⟨m + 2 - v.1, by dsimp [KronKind.pPrimeKind, KronKind.dimSrc]; omega⟩
                  else (ra.2.2.2 ⟨by dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega⟩).2 u
                   ⟨m + 2 - v.1, by dsimp [KronKind.pPrimeKind, KronKind.dimSrc]; omega⟩)
                else 0)
             else
               (if hv : 4 ≤ v.1 ∧ v.1 ≤ m + 3 then
                 (if bR then (ra.2.2.2 ⟨by dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega⟩).1 u
                   ⟨m + 3 - v.1, by dsimp [KronKind.pPrimeKind, KronKind.dimSrc]; omega⟩
                  else (ra.2.2.2 ⟨by dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega⟩).2 u
                   ⟨m + 3 - v.1, by dsimp [KronKind.pPrimeKind, KronKind.dimSrc]; omega⟩)
                else 0)) := fun bR bQ ↦ by
      rw [p1AVal_mul_path, qSrcEval_add, p1AVal_mul_path, map_add, qSrcEval_add]
      simp only [P1ZeroDiffRaw.action_pA, map_mul, MulOpposite.unop_mul, mul_apply_eq_comp]
      rw [haVal_k2 bQ _ (fun w hw ↦ (graphRaw R i).labelEnd_apply_ne (l := .rel2) hw _), qSrcEval_zero, zero_add]
      have hqt : qTgtEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R .rel2 rfl)
            ((graphRaw R i).labelEnd (.kron 1 bR) (ppTgtVec R i u))) =
          (finLinEquiv R (KronKind.pPrimeKind i).dimSrc (Fin (j + 3) → R)).symm (ra.1.1 ⟨by omega⟩)
            ((if bR then (KronKind.pPrimeKind i).xAct R else (KronKind.pPrimeKind i).yAct R) (Pi.single u 1)) := by
        funext w
        cases bR
        · rw [(labelEnd_kron1_ppTgt R i u).2]
          rcases i with _ | _ | _ | mi
          · rw [qTgtEval_aVal_rel2_pp, dif_tB (by omega)]; exact (congrFun (finLinEquiv_symm_poly_yAct R _ u) w).symm
          · rw [qTgtEval_aVal_rel2_pp, dif_tB (by omega)]; exact (congrFun (finLinEquiv_symm_poly_yAct R _ u) w).symm
          · exact u.elim0
          · change qTgtEval R j _ w = ((finLinEquiv R (KronKind.dual mi).dimSrc (Fin (j + 3) → R)).symm (ra.1.1 _))
              (KronKind.yAct R (.dual mi) (Pi.single u 1)) w
            rw [finLinEquiv_symm_dual_yAct]
            dsimp only
            by_cases hu : 0 < u.1
            · rw [dif_tB hu, dif_tB hu, qTgtEval_aVal_rel2_pp, dif_tB (by omega)]
            · rw [dif_fB hu, dif_fB hu, map_zero, qTgtEval_zero]; rfl
        · rw [(labelEnd_kron1_ppTgt R i u).1]
          rcases i with _ | _ | _ | mi
          · rw [qTgtEval_aVal_rel2_pp, dif_tB (by omega)]; exact (congrFun (finLinEquiv_symm_poly_xAct R _ u) w).symm
          · rw [qTgtEval_aVal_rel2_pp, dif_tB (by omega)]; exact (congrFun (finLinEquiv_symm_poly_xAct R _ u) w).symm
          · exact u.elim0
          · change qTgtEval R j _ w = ((finLinEquiv R (KronKind.dual mi).dimSrc (Fin (j + 3) → R)).symm (ra.1.1 _))
              (KronKind.xAct R (.dual mi) (Pi.single u 1)) w
            rw [finLinEquiv_symm_dual_xAct]
            dsimp only
            by_cases hu : u.1 < mi
            · rw [dif_tB hu, dif_tB hu, qTgtEval_aVal_rel2_pp, dif_tB (by omega)]
            · rw [dif_fB hu, dif_fB hu, map_zero, qTgtEval_zero]; rfl
      cases bQ
      · rw [(qSrcEval_labelEnd_kron2 R j _ v).2, (qSrcEval_labelEnd_kron2 R j _ v).2, hqt]
        dsimp only [polyMulY, mkLM, LinearMap.coe_mk, AddHom.coe_mk, Bool.false_eq_true, ↓reduceIte]
        congr 1
        rcases j with _ | _ | _ | m
        · simp [qTgtEval_labelEnd_rel2]
        · simp [qTgtEval_labelEnd_rel2]
        · simp [qTgtEval_labelEnd_rel2]
        · dsimp only
          by_cases hv0 : 0 < v.1
          · rw [dif_tB hv0, qTgtEval_labelEnd_rel2]; dsimp only
            by_cases hv : 4 ≤ v.1 ∧ v.1 ≤ m + 3
            · have hv' : 3 ≤ v.1 - 1 ∧ v.1 - 1 ≤ m + 2 := by omega
              rw [dif_tB hv', dif_tB hv, ppSrcEval_aVal_kron1_pp,
                dif_tB (by dsimp [KronKind.pPrimeKind, KronKind.deg] at hs ⊢; omega)]
              have hidx : (⟨m + 2 - (v.1 - 1), by dsimp [KronKind.pPrimeKind, KronKind.dimSrc]; omega⟩ : Fin (KronKind.pPrimeKind (m + 3)).dimSrc) =
                  ⟨m + 3 - v.1, by dsimp [KronKind.pPrimeKind, KronKind.dimSrc]; omega⟩ := Fin.ext (by dsimp only; omega)
              rw [hidx]; rfl
            · have hv' : ¬ (3 ≤ v.1 - 1 ∧ v.1 - 1 ≤ m + 2) := by omega
              rw [dif_fB hv', dif_fB hv]; rfl
          · have hv : ¬ (4 ≤ v.1 ∧ v.1 ≤ m + 3) := by omega
            rw [dif_fB hv0, dif_fB hv]; rfl
      · rw [(qSrcEval_labelEnd_kron2 R j _ v).1, (qSrcEval_labelEnd_kron2 R j _ v).1, hqt]
        dsimp only [polyMulX, mkLM, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte]
        congr 1
        rcases j with _ | _ | _ | m
        · simp [qTgtEval_labelEnd_rel2]
        · simp [qTgtEval_labelEnd_rel2]
        · simp [qTgtEval_labelEnd_rel2]
        · dsimp only
          by_cases hv0 : v.1 < m + 1 + 1 + 1 + 3
          · rw [dif_tB hv0, qTgtEval_labelEnd_rel2]; dsimp only
            by_cases hv : 3 ≤ v.1 ∧ v.1 ≤ m + 2
            · rw [dif_tB hv, dif_tB hv, ppSrcEval_aVal_kron1_pp,
                dif_tB (by dsimp [KronKind.pPrimeKind, KronKind.deg] at hs ⊢; omega)]; rfl
            · rw [dif_fB hv, dif_fB hv]; rfl
          · have hv : ¬ (3 ≤ v.1 ∧ v.1 ≤ m + 2) := by omega
            rw [dif_fB hv0, dif_fB hv]; rfl
    dsimp only [p1LabelBoundary]
    rw [p1AVal_sub_path, p1AVal_sub_path, p1AVal_sub_path, p1AVal_gBlocks_tele4_cV_zero, sub_zero,
      p1AVal_add_path]
    dsimp only [tele3, xR, yR, xQ, yQ, aa, ab, aaR, abR, aq0, aq1, aq0R, aq1R]
    simp only [p1AVal_sub_path, p1AVal_add_path, hqr0, hqr1, qSrcEval_sub, qSrcEval_add,
      add_zero, hrel2_term false true, hrel2_term true false,
      htele0 0 0 true, htele0 3 2 false, htele0 1 1 true, htele0 2 2 true,
      htele1 0 0 true, htele1 3 2 false, htele1 1 1 true, htele1 2 2 true,
      Fin.val_zero, Fin.val_one, Fin.val_two]
    have hkbo : kronBilinOp R (.pPrimeKind i) (.poly (j + 3)) (ra.1.1 ⟨by omega⟩) u v =
        polyMulX R (j + 3)
          ((finLinEquiv R (KronKind.pPrimeKind i).dimSrc (Fin (j + 3) → R)).symm (ra.1.1 ⟨by omega⟩)
            ((KronKind.pPrimeKind i).yAct R (Pi.single u 1))) v -
        polyMulY R (j + 3)
          ((finLinEquiv R (KronKind.pPrimeKind i).dimSrc (Fin (j + 3) → R)).symm (ra.1.1 ⟨by omega⟩)
            ((KronKind.pPrimeKind i).xAct R (Pi.single u 1))) v := rfl
    rw [hkbo]
    rcases j with _ | _ | _ | m <;>
    · dsimp only [rel2SPFromRPP]
      simp only [add_zero, Nat.add_assoc, Bool.false_eq_true, ↓reduceIte]; ring

/-! ### 3.2 Splitting `gRel2AComplex` into `rel2P` and `((aP, bP), rPP)` -/

/-- Split `gRel2AComplex` into subcomplex `rel2P` and quotient `GABlock = ((aP, bP), rPP)`. -/
def splitGRel2A (i j : ℕ) :
    SDR.SplitTwist (gRel2AComplex R i j)
      (SDR.twoTermComplex (R := R) (2 + 0 - (KronKind.pPrimeKind i).deg)
        (kronBilinOp R (.pPrimeKind i) (.poly (j + 3)))).X
      (GABlockX R i j) :=
  SDR.splitTwist (gRel2AComplex R i j) _ _
    (fun _ ↦ LinearEquiv.refl R _)
    (fun s r2 ↦ Prod.ext
      (by dsimp only [LinearEquiv.refl_apply, LinearEquiv.refl_symm]
          rw [gRel2A_d_aP_bP_eq]
          refine Prod.ext
            (Prod.ext (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ aPFromRPP_zero R i j _ _ _)
              (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ by
                change -(leftSymKronOp R 3 (.pPrimeKind i) 0 _ _) - aRPFromRPP R i j 0 _ _ _ = 0
                rw [map_zero, aRPFromRPP_zero]; simp))
            (Prod.ext (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ bPFromRPP_zero R i j _ _ _)
              (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ by
                change -(leftSymKronOp R 3 (.pPrimeKind i) 0 _ _) - bRPFromRPP R i j 0 _ _ _ = 0
                rw [map_zero, bRPFromRPP_zero]; simp)))
      (by dsimp only [LinearEquiv.refl_apply, LinearEquiv.refl_symm]
          change ((gCorePComplex R i j).d s (0, ((r2, 0), 0))).2.1.2.2 = 0
          rw [gCoreP_d_rPP_eq]
          change _ • ((kronRHomComplex R (.pPrimeKind i) (.pPrimeKind j)).d s 0) = 0
          rw [map_zero, smul_zero]))

abbrev gRel2PSubComplex (i j : ℕ) : GradedComplex R :=
  ⟨_, (splitGRel2A R i j).dA, (splitGRel2A R i j).hdA⟩

abbrev gABlockComplex (i j : ℕ) : GradedComplex R :=
  ⟨GABlockX R i j, (splitGRel2A R i j).dB, (splitGRel2A R i j).hdB⟩

/-- Carrier of `(aP, bP)` inside `gABlockComplex`. -/
abbrev GAPBPX (i : ℕ) (s : ℤ) : Type :=
  (SDR.twoTermComplex (R := R) (1 - (KronKind.pPrimeKind i).deg)
      (leftSymKronOp R 3 (.pPrimeKind i))).X s ×
  (SDR.twoTermComplex (R := R) (1 - (KronKind.pPrimeKind i).deg)
      (leftSymKronOp R 3 (.pPrimeKind i))).X s

/-- Split `gABlockComplex` into subcomplex `(aP, bP)` and quotient `rPP`. -/
def splitGABlock (i j : ℕ) :
    SDR.SplitTwist (gABlockComplex R i j) (GAPBPX R i)
      (kronRHomComplex R (.pPrimeKind i) (.pPrimeKind j)).X :=
  SDR.splitTwist (gABlockComplex R i j) _ _
    (fun _ ↦ LinearEquiv.refl R _)
    (fun s ab ↦ by
      dsimp only [LinearEquiv.refl_apply, LinearEquiv.refl_symm]
      change ((gCorePComplex R i j).d s (0, ((0, (ab, 0)), 0))).2.1.2.2 = 0
      rw [gCoreP_d_rPP_eq]
      change _ • ((kronRHomComplex R (.pPrimeKind i) (.pPrimeKind j)).d s 0) = 0
      rw [map_zero, smul_zero])

abbrev gAPBPSubComplex (i j : ℕ) : GradedComplex R :=
  ⟨GAPBPX R i, (splitGABlock R i j).dA, (splitGABlock R i j).hdA⟩

abbrev gRPPQuotComplex (i j : ℕ) : GradedComplex R :=
  ⟨_, (splitGABlock R i j).dB, (splitGABlock R i j).hdB⟩

/-- Iso identifying `gRel2PSubComplex` with `twoTermComplex (kronBilinOp (pPrimeKind i) (.poly (j + 3)))`. -/
def gRel2PSubIso (i j : ℕ) :
    GradedIso (gRel2PSubComplex R i j)
      (SDR.twoTermComplex (R := R) (2 + 0 - (KronKind.pPrimeKind i).deg)
        (kronBilinOp R (.pPrimeKind i) (.poly (j + 3)))) where
  e _ := LinearEquiv.refl R _
  comm s r2 := by
    change (0, fun h ↦ kronBilinOp R (.pPrimeKind i) (.poly (j + 3)) (r2.1 _)) =
      ((gRel2AComplex R i j).d s (r2, 0)).1
    rw [gRel2A_d_rel2P_eq]
    refine Prod.ext
      (funext fun h ↦ funext fun u ↦ funext fun v ↦ by
        change (0 : R) = (if hv : j ≤ v.1 ∧ v.1 < j + 3 then (0 : R) else 0) -
          (if hv : v.1 < 3 then (0 : R) else 0) - rel2PFromRPP R i j 0 h u v
        rw [rel2PFromRPP_zero]; simp)
      (funext fun h ↦ funext fun u ↦ funext fun v ↦ by
        change kronBilinOp R (.pPrimeKind i) (.poly (j + 3)) (r2.1 _) u v =
          kronBilinOp R (.pPrimeKind i) (.poly (j + 3)) (r2.1 _) u v + rel2SPFromRPP R i j 0 h u v -
          ((if v.1 = j then -(0 : R) else 0) - (if v.1 = j + 3 then -(0 : R) else 0) -
           (if v.1 = j + 1 then -(0 : R) else 0) - (if v.1 = j + 2 then -(0 : R) else 0)) -
          ((if v.1 = 0 then (0 : R) else 0) - (if v.1 = 3 then (0 : R) else 0) -
           (if v.1 = 1 then (0 : R) else 0) - (if v.1 = 2 then (0 : R) else 0))
        rw [rel2SPFromRPP_zero]; simp)

/-- Uniform SDR retracting `gRel2PSubComplex` onto `singleComplex (1 + 1) (Fin (i + j + 1) → R)`. -/
def gRel2PSDR (i j : ℕ) :
    SDR (gRel2PSubComplex R i j) (SDR.singleComplex (R := R) (1 + 1) (Fin (i + j + 1) → R)) :=
  have hle : (KronKind.pPrimeKind i).grade ≤ (KronKind.poly (j + 3)).grade := by
    rw [KronKind.grade_pPrimeKind]; dsimp [KronKind.grade]; omega
  let e0 : (Fin ((KronKind.poly (j + 3)).grade - (KronKind.pPrimeKind i).grade).toNat → R) ≃ₗ[R]
      (Fin (i + j + 1) → R) :=
    finFunCongr R R (by rw [KronKind.grade_pPrimeKind]; dsimp [KronKind.grade]; omega)
  let eH : GradedIso
      (SDR.singleComplex (R := R) 2 (Fin ((KronKind.poly (j + 3)).grade - (KronKind.pPrimeKind i).grade).toNat → R))
      (SDR.singleComplex (R := R) (1 + 1) (Fin (i + j + 1) → R)) :=
    { e := fun _ ↦
        { toFun := fun f h ↦ e0 (f ⟨by have := h.down; omega⟩)
          invFun := fun g h ↦ e0.symm (g ⟨by have := h.down; omega⟩)
          left_inv := fun _ ↦ funext fun _ ↦ e0.symm_apply_apply _
          right_inv := fun _ ↦ funext fun _ ↦ e0.apply_symm_apply _
          map_add' := fun _ _ ↦ funext fun _ ↦ map_add e0 _ _
          map_smul' := fun _ _ ↦ funext fun _ ↦ map_smul e0 _ _ }
      comm := fun _ _ ↦ funext fun _ ↦ (map_zero e0).symm }
  ((SDR.ofIso (gRel2PSubIso R i j)).trans
    (kronBilinSDR_le R 2 (.pPrimeKind i) (.poly (j + 3)) hle)).trans (SDR.ofIso eH)

/-- Iso identifying `gAPBPSubComplex` with two copies of `twoTermComplex (leftSymKronOp 3 (pPrimeKind i))`.
Negates the top degree (`abvR`) to cancel the `-` sign in `gRel2A_d_aP_bP_eq`. -/
def gAPBPSubIso (i j : ℕ) :
    GradedIso (gAPBPSubComplex R i j)
      ((SDR.twoTermComplex (R := R) (1 - (KronKind.pPrimeKind i).deg)
          (leftSymKronOp R 3 (.pPrimeKind i))).prod
       (SDR.twoTermComplex (R := R) (1 - (KronKind.pPrimeKind i).deg)
          (leftSymKronOp R 3 (.pPrimeKind i)))) where
  e _ :=
    { toFun := fun ⟨a, b⟩ ↦ ((a.1, -a.2), (b.1, -b.2))
      invFun := fun ⟨a, b⟩ ↦ ((a.1, -a.2), (b.1, -b.2))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ Prod.ext (Prod.ext rfl (neg_neg _)) (Prod.ext rfl (neg_neg _))
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ Prod.ext (Prod.ext rfl (neg_neg _)) (Prod.ext rfl (neg_neg _))
      map_add' := fun _ _ ↦ Prod.ext (Prod.ext rfl (neg_add _ _)) (Prod.ext rfl (neg_add _ _))
      map_smul' := fun c _ ↦ Prod.ext (Prod.ext rfl (smul_neg c _).symm) (Prod.ext rfl (smul_neg c _).symm) }
  comm s ab := by
    dsimp only [LinearEquiv.coe_mk]
    change ((0, fun h ↦ leftSymKronOp R 3 (.pPrimeKind i) (ab.1.1 ⟨by have := h.down; omega⟩)),
        (0, fun h ↦ leftSymKronOp R 3 (.pPrimeKind i) (ab.2.1 ⟨by have := h.down; omega⟩))) =
      ((((gRel2AComplex R i j).d s (0, (ab, 0))).2.1.1.1, -((gRel2AComplex R i j).d s (0, (ab, 0))).2.1.1.2),
       (((gRel2AComplex R i j).d s (0, (ab, 0))).2.1.2.1, -((gRel2AComplex R i j).d s (0, (ab, 0))).2.1.2.2))
    rw [gRel2A_d_aP_bP_eq]
    refine Prod.ext
      (Prod.ext (funext fun h ↦ funext fun k ↦ funext fun u ↦ (aPFromRPP_zero R i j h k u).symm)
        (funext fun h ↦ funext fun k ↦ funext fun u ↦ by
          change leftSymKronOp R 3 (.pPrimeKind i) (ab.1.1 _) k u =
            -(-(leftSymKronOp R 3 (.pPrimeKind i) (ab.1.1 _) k u) - aRPFromRPP R i j 0 h k u)
          rw [aRPFromRPP_zero, sub_zero, neg_neg]))
      (Prod.ext (funext fun h ↦ funext fun k ↦ funext fun u ↦ (bPFromRPP_zero R i j h k u).symm)
        (funext fun h ↦ funext fun k ↦ funext fun u ↦ by
          change leftSymKronOp R 3 (.pPrimeKind i) (ab.2.1 _) k u =
            -(-(leftSymKronOp R 3 (.pPrimeKind i) (ab.2.1 _) k u) - bRPFromRPP R i j 0 h k u)
          rw [bRPFromRPP_zero, sub_zero, neg_neg]))

/-- Uniform SDR retracting `gAPBPSubComplex` onto
`singleComplex 1 ((Fin (i + 1) → R) × (Fin (i + 1) → R))`. -/
def gAPBPSDR (i j : ℕ) :
    SDR (gAPBPSubComplex R i j)
      (SDR.singleComplex (R := R) 1 ((Fin (i + 1) → R) × (Fin (i + 1) → R))) :=
  have hle : (KronKind.pPrimeKind i).grade ≤ (3 : ℤ) := by
    rw [KronKind.grade_pPrimeKind]; omega
  let s1 := (leftSymKronSDR R 1 3 (.pPrimeKind i) hle).trans
    (SDR.ofIso (singleComplexIso 1 (finFunCongr R R (by rw [KronKind.grade_pPrimeKind]; omega))))
  let eProd : GradedIso
      ((SDR.singleComplex (R := R) 1 (Fin (i + 1) → R)).prod (SDR.singleComplex (R := R) 1 (Fin (i + 1) → R)))
      (SDR.singleComplex (R := R) 1 ((Fin (i + 1) → R) × (Fin (i + 1) → R))) :=
    { e := fun _ ↦
        { toFun := fun ⟨f, g⟩ h ↦ (f h, g h)
          invFun := fun fg ↦ (fun h ↦ (fg h).1, fun h ↦ (fg h).2)
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      comm := fun _ _ ↦ rfl }
  ((SDR.ofIso (gAPBPSubIso R i j)).trans (s1.prod s1)).trans (SDR.ofIso eProd)

/-- Iso identifying `gRPPQuotComplex` with `kronRHomComplex (pPrimeKind i) (pPrimeKind j)`. -/
def gRPPQuotIso (i j : ℕ) :
    GradedIso (gRPPQuotComplex R i j) (kronRHomComplex R (.pPrimeKind i) (.pPrimeKind j)) :=
  let ε : ℤˣ := ((KronKind.pPrimeKind j).deg - (KronKind.pPrimeKind i).deg).negOnePow
  { e := fun _ ↦
      { toFun := fun p ↦ (p.1, ε • p.2)
        invFun := fun p ↦ (p.1, ε • p.2)
        left_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (by rcases Int.units_eq_one_or ε with h | h <;> simp [h])
        right_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (by rcases Int.units_eq_one_or ε with h | h <;> simp [h])
        map_add' := fun _ _ ↦ Prod.ext rfl (smul_add _ _ _)
        map_smul' := fun c p ↦ Prod.ext rfl (smul_comm ε c p.2) }
    comm := fun s rPP ↦ by
      dsimp only [LinearEquiv.coe_mk]
      change (0, fun h ↦ kronRHomOp R (.pPrimeKind i) (.pPrimeKind j) (rPP.1 ⟨by have := h.down; omega⟩)) =
        (((gCorePComplex R i j).d s (0, ((0, (0, rPP)), 0))).2.1.2.2.1,
         ε • ((gCorePComplex R i j).d s (0, ((0, (0, rPP)), 0))).2.1.2.2.2)
      rw [gCoreP_d_rPP_eq]
      refine Prod.ext (funext fun _ ↦ (smul_zero _).symm) (funext fun _ ↦ ?_)
      change kronRHomOp R (.pPrimeKind i) (.pPrimeKind j) (rPP.1 _) =
        ε • (ε • kronRHomOp R (.pPrimeKind i) (.pPrimeKind j) (rPP.1 _))
      rcases Int.units_eq_one_or ε with hε | hε <;> simp [hε] }

/-! ### 3.3 Shared `(A, B) ↦ rel2P` twist formula (uniform for all `i, j : ℕ`) -/

/-- The canonical linear map `(A, B) ↦ z^j A - B` from `(Fin (i + 1) → R)²` to `Fin (i + j + 1) → R`. -/
def abToRel2Map (i j : ℕ) :
    ((Fin (i + 1) → R) × (Fin (i + 1) → R)) →ₗ[R] (Fin (i + j + 1) → R) where
  toFun ab d :=
    (if h : j ≤ d.1 ∧ d.1 - j < i + 1 then ab.1 ⟨d.1 - j, h.2⟩ else 0) -
    (if h : d.1 < i + 1 then ab.2 ⟨d.1, h⟩ else 0)
  map_add' x y := funext fun d ↦ by
    dsimp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]
    split_ifs <;> ring
  map_smul' c x := funext fun d ↦ by
    dsimp only [RingHom.id_apply, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    split_ifs <;> ring

/-- Exact evaluation of `gRel2PSDR.p (1 + 1)` on `(splitGRel2A.δ 1 (gAPBPSDR.i 1 (A, B), 0))`:
equals `abToRel2Map R i j (A, B)` uniformly for all `i, j : ℕ`! -/
lemma gRel2P_twist_AB_eq (i j : ℕ) (ab : (Fin (i + 1) → R) × (Fin (i + 1) → R)) :
    (gRel2PSDR R i j).p (1 + 1) ((splitGRel2A R i j).δ 1 ((gAPBPSDR R i j).i 1 (fun _ ↦ ab), 0)) ⟨rfl⟩ =
      abToRel2Map R i j ab := by
  let abX := (gAPBPSDR R i j).i 1 (fun _ ↦ ab)
  have hδ : (splitGRel2A R i j).δ 1 (abX, 0) =
      (fun h u v ↦
          (if hv : j ≤ v.1 ∧ v.1 < j + 3 then abX.1.1 ⟨by have := h.down; omega⟩ ⟨v.1 - j, by omega⟩ u else 0) -
          (if hv : v.1 < 3 then abX.2.1 ⟨by have := h.down; omega⟩ ⟨v.1, hv⟩ u else 0),
       fun h u v ↦
          -((if v.1 = j then -(abX.1.2 ⟨by have := h.down; omega⟩ 0 u) else 0) -
            (if v.1 = j + 3 then -(abX.1.2 ⟨by have := h.down; omega⟩ 3 u) else 0) -
            (if v.1 = j + 1 then -(abX.1.2 ⟨by have := h.down; omega⟩ 1 u) else 0) -
            (if v.1 = j + 2 then -(abX.1.2 ⟨by have := h.down; omega⟩ 2 u) else 0)) -
          ((if v.1 = 0 then abX.2.2 ⟨by have := h.down; omega⟩ 0 u else 0) -
           (if v.1 = 3 then abX.2.2 ⟨by have := h.down; omega⟩ 3 u else 0) -
           (if v.1 = 1 then abX.2.2 ⟨by have := h.down; omega⟩ 1 u else 0) -
           (if v.1 = 2 then abX.2.2 ⟨by have := h.down; omega⟩ 2 u else 0))) := by
    change ((gRel2AComplex R i j).d 1 (0, (abX, 0))).1 = _
    rw [gRel2A_d_rel2P_eq]
    refine Prod.ext
      (funext fun h ↦ funext fun u ↦ funext fun v ↦ by
        change (if hv : j ≤ v.1 ∧ v.1 < j + 3 then abX.1.1 _ ⟨v.1 - j, _⟩ u else 0) -
          (if hv : v.1 < 3 then abX.2.1 _ ⟨v.1, hv⟩ u else 0) - rel2PFromRPP R i j 0 h u v = _
        rw [rel2PFromRPP_zero, sub_zero])
      (funext fun h ↦ funext fun u ↦ funext fun v ↦ by
        change kronBilinOp R (.pPrimeKind i) (.poly (j + 3)) 0 u v + rel2SPFromRPP R i j 0 h u v - _ - _ = _
        rw [map_zero, rel2SPFromRPP_zero]; simp only [Pi.zero_apply, add_zero, zero_sub])
  change (gRel2PSDR R i j).p (1 + 1) ((splitGRel2A R i j).δ 1 (abX, 0)) ⟨rfl⟩ = abToRel2Map R i j ab
  rw [hδ]
  funext d
  rcases i with _ | _ | _ | mi
  · -- i = 0 (`pPrimeKind 0 = .poly 2`)
    change (if hv : j ≤ d.1 ∧ d.1 < j + 3 then diagSurjIncl R R 2 3 (fun r ↦ ab.1 ⟨r.1, by omega⟩) 0 ⟨d.1 - j, by omega⟩ else 0) -
        (if hv : d.1 < 3 then diagSurjIncl R R 2 3 (fun r ↦ ab.2 ⟨r.1, by omega⟩) 0 ⟨d.1, hv⟩ else 0) =
      abToRel2Map R 0 j ab d
    dsimp only [diagSurjIncl, abToRel2Map, LinearMap.coe_mk, AddHom.coe_mk]
    congr 1
    · by_cases h1 : j ≤ d.1 ∧ d.1 - j < 1
      · have hv : j ≤ d.1 ∧ d.1 < j + 3 := by omega
        rw [dif_tB hv, dif_tB h1, dif_tB (by simp; omega)]; exact congrArg ab.1 (Fin.ext (by simp))
      · rw [dif_fB h1]
        by_cases hv : j ≤ d.1 ∧ d.1 < j + 3
        · rw [dif_tB hv, dif_fB (by simp; omega)]
        · rw [dif_fB hv]
    · by_cases h2 : d.1 < 1
      · have hv : d.1 < 3 := by omega
        rw [dif_tB hv, dif_tB h2, dif_tB (by simp only [Fin.val_zero]; omega)]; exact congrArg ab.2 (Fin.ext (by simp))
      · rw [dif_fB h2]
        by_cases hv : d.1 < 3
        · rw [dif_tB hv, dif_fB (by simp only [Fin.val_zero]; omega)]
        · rw [dif_fB hv]
  · -- i = 1 (`pPrimeKind 1 = .poly 1`)
    change (if hv : j ≤ d.1 ∧ d.1 < j + 3 then diagSurjIncl R R 1 3 (fun r ↦ ab.1 ⟨r.1, by omega⟩) 0 ⟨d.1 - j, by omega⟩ else 0) -
        (if hv : d.1 < 3 then diagSurjIncl R R 1 3 (fun r ↦ ab.2 ⟨r.1, by omega⟩) 0 ⟨d.1, hv⟩ else 0) =
      abToRel2Map R 1 j ab d
    dsimp only [diagSurjIncl, abToRel2Map, LinearMap.coe_mk, AddHom.coe_mk]
    congr 1
    · by_cases h1 : j ≤ d.1 ∧ d.1 - j < 2
      · have hv : j ≤ d.1 ∧ d.1 < j + 3 := by omega
        rw [dif_tB hv, dif_tB h1, dif_tB (by simp; omega)]; exact congrArg ab.1 (Fin.ext (by simp))
      · rw [dif_fB h1]
        by_cases hv : j ≤ d.1 ∧ d.1 < j + 3
        · rw [dif_tB hv, dif_fB (by simp; omega)]
        · rw [dif_fB hv]
    · by_cases h2 : d.1 < 2
      · have hv : d.1 < 3 := by omega
        rw [dif_tB hv, dif_tB h2, dif_tB (by simp only [Fin.val_zero]; omega)]; exact congrArg ab.2 (Fin.ext (by simp))
      · rw [dif_fB h2]
        by_cases hv : d.1 < 3
        · rw [dif_tB hv, dif_fB (by simp only [Fin.val_zero]; omega)]
        · rw [dif_fB hv]
  · -- i = 2 (`pPrimeKind 2 = .poly 0`)
    change (if hv : j ≤ d.1 ∧ d.1 < j + 3 then diagSurjIncl R R 0 3 (fun r ↦ ab.1 ⟨r.1, by omega⟩) 0 ⟨d.1 - j, by omega⟩ else 0) -
        (if hv : d.1 < 3 then diagSurjIncl R R 0 3 (fun r ↦ ab.2 ⟨r.1, by omega⟩) 0 ⟨d.1, hv⟩ else 0) =
      abToRel2Map R 2 j ab d
    dsimp only [diagSurjIncl, abToRel2Map, LinearMap.coe_mk, AddHom.coe_mk]
    congr 1
    · by_cases h1 : j ≤ d.1 ∧ d.1 - j < 3
      · have hv : j ≤ d.1 ∧ d.1 < j + 3 := by omega
        rw [dif_tB hv, dif_tB h1, dif_tB (by simp; omega)]; exact congrArg ab.1 (Fin.ext (by simp))
      · rw [dif_fB h1, dif_fB (by omega)]
    · by_cases h2 : d.1 < 3
      · rw [dif_tB h2, dif_tB h2, dif_tB (by simp only [Fin.val_zero]; omega)]; exact congrArg ab.2 (Fin.ext (by simp))
      · rw [dif_fB h2, dif_fB h2]
  · -- i = mi + 3 (`pPrimeKind (mi + 3) = .dual mi`)
    -- `abX.1.2` = `-(negateIdx0 (diagInjIncl 3 mi ab.1))`, so `k = 0 ↦ +M_A 0 u`, `k = 1,2,3 ↦ -M_A k u`!
    -- Plugging into `rel2S`: `M_A` appears with `+` at `v = j + k`, `M_B` with `-` at `v = k`!
    let mA : Fin 4 → Fin (mi + 1) → R := diagInjIncl R R 3 mi (fun r ↦ ab.1 ⟨r.1, by omega⟩)
    let mB : Fin 4 → Fin (mi + 1) → R := diagInjIncl R R 3 mi (fun r ↦ ab.2 ⟨r.1, by omega⟩)
    have hA : ∀ (k : Fin 4) (u : Fin (mi + 1)),
        abX.1.2 ⟨rfl⟩ k u = if k.1 = 0 then mA k u else -(mA k u) := fun k u ↦ by
      change (-(negateIdx0 R 3 (Fin (mi + 1) → R) mA)) k u = _
      dsimp only [negateIdx0, LinearEquiv.coe_mk, Pi.neg_apply]
      have hk0 : k = 0 ↔ k.1 = 0 := Fin.ext_iff
      by_cases hk : k.1 = 0 <;> simp [hk, hk0]
    have hB : ∀ (k : Fin 4) (u : Fin (mi + 1)),
        abX.2.2 ⟨rfl⟩ k u = if k.1 = 0 then mB k u else -(mB k u) := fun k u ↦ by
      change (-(negateIdx0 R 3 (Fin (mi + 1) → R) mB)) k u = _
      dsimp only [negateIdx0, LinearEquiv.coe_mk, Pi.neg_apply]
      have hk0 : k = 0 ↔ k.1 = 0 := Fin.ext_iff
      by_cases hk : k.1 = 0 <;> simp [hk, hk0]
    change diagInjProj R R mi (j + 3) (fun u v ↦
        -((if v.1 = j then -(abX.1.2 ⟨rfl⟩ 0 u) else 0) -
          (if v.1 = j + 3 then -(abX.1.2 ⟨rfl⟩ 3 u) else 0) -
          (if v.1 = j + 1 then -(abX.1.2 ⟨rfl⟩ 1 u) else 0) -
          (if v.1 = j + 2 then -(abX.1.2 ⟨rfl⟩ 2 u) else 0)) -
        ((if v.1 = 0 then abX.2.2 ⟨rfl⟩ 0 u else 0) -
         (if v.1 = 3 then abX.2.2 ⟨rfl⟩ 3 u else 0) -
         (if v.1 = 1 then abX.2.2 ⟨rfl⟩ 1 u else 0) -
         (if v.1 = 2 then abX.2.2 ⟨rfl⟩ 2 u else 0))) ⟨d.1, by omega⟩ =
      abToRel2Map R (mi + 3) j ab d
    have hpt : (fun (u : Fin (mi + 1)) (v : Fin (j + 4)) ↦
        -((if v.1 = j then -(abX.1.2 ⟨rfl⟩ 0 u) else 0) -
          (if v.1 = j + 3 then -(abX.1.2 ⟨rfl⟩ 3 u) else 0) -
          (if v.1 = j + 1 then -(abX.1.2 ⟨rfl⟩ 1 u) else 0) -
          (if v.1 = j + 2 then -(abX.1.2 ⟨rfl⟩ 2 u) else 0)) -
        ((if v.1 = 0 then abX.2.2 ⟨rfl⟩ 0 u else 0) -
         (if v.1 = 3 then abX.2.2 ⟨rfl⟩ 3 u else 0) -
         (if v.1 = 1 then abX.2.2 ⟨rfl⟩ 1 u else 0) -
         (if v.1 = 2 then abX.2.2 ⟨rfl⟩ 2 u else 0))) =
      (fun u v ↦ (if hv : j ≤ v.1 ∧ v.1 < j + 4 then mA ⟨v.1 - j, by omega⟩ u else 0) -
          (if hv : v.1 < 4 then mB ⟨v.1, hv⟩ u else 0)) := by
      funext u v
      simp only [hA, hB, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).1 = 3 by rfl,
        ↓reduceIte, show (1 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 0 by omega]
      congr 1
      · by_cases h0 : v.1 = j
        · rw [dif_tB (by omega)]; simp [h0]
        · by_cases h1 : v.1 = j + 1
          · rw [dif_tB (by omega)]; simp [h1]
          · by_cases h2 : v.1 = j + 2
            · rw [dif_tB (by omega)]; simp [h2, fin4_mk2]
            · by_cases h3 : v.1 = j + 3
              · rw [dif_tB (by omega)]; simp [h3, fin4_mk3]
              · rw [dif_fB (by omega)]; simp [h0, h1, h2, h3]
      · by_cases h0 : v.1 = 0
        · rw [dif_tB (by omega)]; simp [h0]
        · by_cases h1 : v.1 = 1
          · rw [dif_tB (by omega)]; simp [h1]
          · by_cases h2 : v.1 = 2
            · rw [dif_tB (by omega)]; simp [h2, fin4_mk2]
            · by_cases h3 : v.1 = 3
              · rw [dif_tB (by omega)]; simp [h3, fin4_mk3]
              · rw [dif_fB (by omega)]; simp [h0, h1, h2, h3]
    rw [hpt]
    dsimp only [diagInjProj, abToRel2Map, LinearMap.coe_mk, AddHom.coe_mk]
    have hsplit : (∑ u : Fin (mi + 1), if h : u.1 ≤ d.1 ∧ d.1 - u.1 ≤ j + 3 then
          (if hv : j ≤ d.1 - u.1 ∧ d.1 - u.1 < j + 4 then mA ⟨d.1 - u.1 - j, by omega⟩ u else 0) -
          (if hv : d.1 - u.1 < 4 then mB ⟨d.1 - u.1, hv⟩ u else 0) else 0) =
        (∑ u : Fin (mi + 1), if h : u.1 ≤ d.1 ∧ j ≤ d.1 - u.1 ∧ d.1 - u.1 < j + 4 then
          mA ⟨d.1 - u.1 - j, by omega⟩ u else 0) -
        (∑ u : Fin (mi + 1), if h : u.1 ≤ d.1 ∧ d.1 - u.1 < 4 then mB ⟨d.1 - u.1, h.2⟩ u else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases hu : u.1 ≤ d.1
      · by_cases hj1 : j ≤ d.1 - u.1 ∧ d.1 - u.1 < j + 4 <;> by_cases hj2 : d.1 - u.1 < 4
        · rw [dif_tB ⟨hu, by omega⟩, dif_tB hj1, dif_tB hj2, dif_tB ⟨hu, hj1⟩, dif_tB ⟨hu, hj2⟩]
        · rw [dif_tB ⟨hu, by omega⟩, dif_tB hj1, dif_fB hj2, dif_tB ⟨hu, hj1⟩, dif_fB (by omega)]
        · rw [dif_tB ⟨hu, by omega⟩, dif_fB hj1, dif_tB hj2, dif_fB (by omega), dif_tB ⟨hu, hj2⟩]
        · by_cases hle : d.1 - u.1 ≤ j + 3
          · rw [dif_tB ⟨hu, hle⟩, dif_fB hj1, dif_fB hj2, dif_fB (by omega), dif_fB (by omega)]
          · rw [dif_fB (by omega), dif_fB (by omega), dif_fB (by omega), sub_self]
      · rw [dif_fB (by omega), dif_fB (by omega), dif_fB (by omega), sub_self]
    rw [hsplit]
    congr 1
    · by_cases hd : j ≤ d.1 ∧ d.1 - j < mi + 4
      · rw [dif_tB hd]
        have heq := congrFun (diagInjProj_incl R R 3 mi (fun r ↦ ab.1 ⟨r.1, by omega⟩)) ⟨d.1 - j, by omega⟩
        rw [← heq]; dsimp only [diagInjProj, LinearMap.coe_mk, AddHom.coe_mk]
        change (∑ u : Fin (mi + 1), if h : u.1 ≤ d.1 ∧ j ≤ d.1 - u.1 ∧ d.1 - u.1 < j + 4 then mA ⟨d.1 - u.1 - j, by omega⟩ u else 0) =
          ∑ r : Fin 4, if h : r.1 ≤ d.1 - j ∧ d.1 - j - r.1 ≤ mi then mA r ⟨d.1 - j - r.1, by omega⟩ else 0
        have hsum := Finset.sum_comm (s := (Finset.univ : Finset (Fin (mi + 1)))) (t := (Finset.univ : Finset (Fin 4)))
          (f := fun u r ↦ if u.1 + r.1 = d.1 - j then mA r u else 0)
        have hL : (∑ u : Fin (mi + 1), if h : u.1 ≤ d.1 ∧ j ≤ d.1 - u.1 ∧ d.1 - u.1 < j + 4 then mA ⟨d.1 - u.1 - j, by omega⟩ u else 0) =
            ∑ u : Fin (mi + 1), ∑ r : Fin 4, if u.1 + r.1 = d.1 - j then mA r u else 0 :=
          Finset.sum_congr rfl fun u _ ↦ by
            by_cases h : u.1 ≤ d.1 ∧ j ≤ d.1 - u.1 ∧ d.1 - u.1 < j + 4
            · rw [dif_tB h, Finset.sum_eq_single (⟨d.1 - u.1 - j, by omega⟩ : Fin 4)]
              · rw [if_tB (by dsimp only; omega)]
              · intro r _ hne; rw [if_fB (fun heq ↦ hne (Fin.ext (by dsimp only; omega)))]
              · intro hn; exact absurd (Finset.mem_univ _) hn
            · rw [dif_fB h]; symm; exact Finset.sum_eq_zero fun r _ ↦ if_fB (by have := r.2; omega)
        have hR : (∑ r : Fin 4, if h : r.1 ≤ d.1 - j ∧ d.1 - j - r.1 ≤ mi then mA r ⟨d.1 - j - r.1, by omega⟩ else 0) =
            ∑ r : Fin 4, ∑ u : Fin (mi + 1), if u.1 + r.1 = d.1 - j then mA r u else 0 :=
          Finset.sum_congr rfl fun r _ ↦ by
            by_cases h : r.1 ≤ d.1 - j ∧ d.1 - j - r.1 ≤ mi
            · rw [dif_tB h, Finset.sum_eq_single (⟨d.1 - j - r.1, by omega⟩ : Fin (mi + 1))]
              · rw [if_tB (by dsimp only; omega)]
              · intro u _ hne; rw [if_fB (fun heq ↦ hne (Fin.ext (by dsimp only; omega)))]
              · intro hn; exact absurd (Finset.mem_univ _) hn
            · rw [dif_fB h]; symm; exact Finset.sum_eq_zero fun u _ ↦ if_fB (by have := u.2; omega)
        rw [hL, hsum, ← hR]
      · rw [dif_fB hd]
        exact Finset.sum_eq_zero fun u _ ↦ dif_fB (by have := u.2; omega)
    · by_cases hd : d.1 < mi + 4
      · rw [dif_tB hd]
        have heq := congrFun (diagInjProj_incl R R 3 mi (fun r ↦ ab.2 ⟨r.1, by omega⟩)) ⟨d.1, by omega⟩
        rw [← heq]; dsimp only [diagInjProj, LinearMap.coe_mk, AddHom.coe_mk]
        have hsum := Finset.sum_comm (s := (Finset.univ : Finset (Fin (mi + 1)))) (t := (Finset.univ : Finset (Fin 4)))
          (f := fun u r ↦ if u.1 + r.1 = d.1 then mB r u else 0)
        have hL : (∑ u : Fin (mi + 1), if h : u.1 ≤ d.1 ∧ d.1 - u.1 < 4 then mB ⟨d.1 - u.1, h.2⟩ u else 0) =
            ∑ u : Fin (mi + 1), ∑ r : Fin 4, if u.1 + r.1 = d.1 then mB r u else 0 :=
          Finset.sum_congr rfl fun u _ ↦ by
            by_cases h : u.1 ≤ d.1 ∧ d.1 - u.1 < 4
            · rw [dif_tB h, Finset.sum_eq_single (⟨d.1 - u.1, h.2⟩ : Fin 4)]
              · rw [if_tB (by dsimp only; omega)]
              · intro r _ hne; rw [if_fB (fun heq ↦ hne (Fin.ext (by dsimp only; omega)))]
              · intro hn; exact absurd (Finset.mem_univ _) hn
            · rw [dif_fB h]; symm; exact Finset.sum_eq_zero fun r _ ↦ if_fB (by have := r.2; omega)
        have hR : (∑ r : Fin 4, if h : r.1 ≤ d.1 ∧ d.1 - r.1 ≤ mi then mB r ⟨d.1 - r.1, by omega⟩ else 0) =
            ∑ r : Fin 4, ∑ u : Fin (mi + 1), if u.1 + r.1 = d.1 then mB r u else 0 :=
          Finset.sum_congr rfl fun r _ ↦ by
            by_cases h : r.1 ≤ d.1 ∧ d.1 - r.1 ≤ mi
            · rw [dif_tB h, Finset.sum_eq_single (⟨d.1 - r.1, by omega⟩ : Fin (mi + 1))]
              · rw [if_tB (by dsimp only; omega)]
              · intro u _ hne; rw [if_fB (fun heq ↦ hne (Fin.ext (by dsimp only; omega)))]
              · intro hn; exact absurd (Finset.mem_univ _) hn
            · rw [dif_fB h]; symm; exact Finset.sum_eq_zero fun u _ ↦ if_fB (by have := u.2; omega)
        rw [hL, hsum, ← hR]
      · rw [dif_fB hd]
        exact Finset.sum_eq_zero fun u _ ↦ dif_fB (by have := u.2; omega)

/-! ### 3.4 Case A (`j ≤ i`): `gABlockSDR_le` and `gRel2ASDR_le` -/

/-- Canonical split injection `γ ↦ (ε • padRight γ, ε • padLeft γ)` from `Fin (i - j + 1) → R`
to `(Fin (i + 1) → R) × (Fin (i + 1) → R)` when `j ≤ i`. -/
def rppToABMap (i j : ℕ) (hle : j ≤ i) (ε : ℤˣ) :
    (Fin (i - j + 1) → R) →ₗ[R] ((Fin (i + 1) → R) × (Fin (i + 1) → R)) where
  toFun γ :=
    (fun d ↦ if h : d.1 < i - j + 1 then ε • γ ⟨d.1, h⟩ else 0,
     fun d ↦ if h : j ≤ d.1 then ε • γ ⟨d.1 - j, by have := d.2; omega⟩ else 0)
  map_add' x y := Prod.ext
    (funext fun d ↦ by dsimp only [Prod.fst_add, Pi.add_apply]; by_cases h : d.1 < i - j + 1 <;> simp [h, smul_add])
    (funext fun d ↦ by dsimp only [Prod.snd_add, Pi.add_apply]; by_cases h : j ≤ d.1 <;> simp [h, smul_add])
  map_smul' c x := Prod.ext
    (funext fun d ↦ by
      dsimp only [RingHom.id_apply, Prod.smul_fst, Pi.smul_apply]
      split_ifs
      · exact smul_comm ε c _
      · exact (smul_zero c).symm)
    (funext fun d ↦ by
      dsimp only [RingHom.id_apply, Prod.smul_snd, Pi.smul_apply]
      split_ifs
      · exact smul_comm ε c _
      · exact (smul_zero c).symm)

/-- Split-injection SDR for `twoTermComplex 0 (rppToABMap R i j hle ε)`:
retracts onto `singleComplex 1 (Fin (i + j + 1) → R)` with projection `abToRel2Map R i j`! -/
def rppToABSDR (i j : ℕ) (hle : j ≤ i) (ε : ℤˣ) :
    SDR (SDR.twoTermComplex (R := R) 0 (rppToABMap R i j hle ε))
      (SDR.singleComplex (R := R) 1 (Fin (i + j + 1) → R)) :=
  let ret : ((Fin (i + 1) → R) × (Fin (i + 1) → R)) →ₗ[R] (Fin (i - j + 1) → R) :=
    { toFun := fun ab d ↦ ε • ab.1 ⟨d.1, by have := d.2; omega⟩
      map_add' := fun _ _ ↦ funext fun _ ↦ smul_add _ _ _
      map_smul' := fun c _ ↦ funext fun _ ↦ smul_comm ε c _ }
  let incl : (Fin (i + j + 1) → R) →ₗ[R] ((Fin (i + 1) → R) × (Fin (i + 1) → R)) :=
    { toFun := fun c ↦
        (fun r ↦ if h : i - j + 1 ≤ r.1 then c ⟨r.1 + j, by have := r.2; omega⟩ else 0,
         fun r ↦ -(c ⟨r.1, by have := r.2; omega⟩))
      map_add' := fun x y ↦ Prod.ext
        (funext fun r ↦ by dsimp only [Prod.fst_add, Pi.add_apply]; by_cases h : i - j + 1 ≤ r.1 <;> simp [h])
        (funext fun r ↦ by dsimp only [Prod.snd_add, Pi.add_apply]; ring)
      map_smul' := fun a x ↦ Prod.ext
        (funext fun r ↦ by dsimp only [RingHom.id_apply, Prod.smul_fst, Pi.smul_apply]; split_ifs <;> simp)
        (funext fun r ↦ by dsimp only [RingHom.id_apply, Prod.smul_snd, Pi.smul_apply]; exact (smul_neg a _).symm) }
  SDR.splitInjSDR 0 (rppToABMap R i j hle ε) ret incl (abToRel2Map R i j)
    (fun γ ↦ funext fun d ↦ by
      change ε • (if h : d.1 < i - j + 1 then ε • γ ⟨d.1, h⟩ else 0) = γ d
      rw [dif_tB d.2]; rcases Int.units_eq_one_or ε with hε | hε <;> simp [hε])
    (fun c ↦ funext fun d ↦ by
      dsimp only [abToRel2Map, incl, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases h2 : d.1 < i + 1
      · rw [dif_tB h2]
        by_cases h1 : j ≤ d.1 ∧ d.1 - j < i + 1
        · rw [dif_tB h1, dif_fB (by omega)]; simp
        · rw [dif_fB h1]; simp
      · have h1 : j ≤ d.1 ∧ d.1 - j < i + 1 := by have := d.2; omega
        rw [dif_tB h1, dif_fB h2, dif_tB (by omega), sub_zero]
        exact congrArg c (Fin.ext (by dsimp only; omega)))
    (fun γ ↦ funext fun d ↦ by
      dsimp only [abToRel2Map, rppToABMap, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases h1 : j ≤ d.1 ∧ d.1 - j < i + 1
      · by_cases h2 : d.1 < i + 1
        · rw [dif_tB h1, dif_tB h2, dif_tB (by omega), dif_tB h1.1, sub_self]; rfl
        · rw [dif_tB h1, dif_fB h2, dif_fB (by omega), sub_self]; rfl
      · rw [dif_fB h1]
        by_cases h2 : d.1 < i + 1
        · rw [dif_tB h2, dif_fB (by omega), sub_self]; rfl
        · rw [dif_fB h2, sub_self]; rfl)
    (fun ab ↦ Prod.ext
      (funext fun r ↦ by
        dsimp only [rppToABMap, ret, incl, abToRel2Map, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add, Pi.add_apply]
        by_cases hr : r.1 < i - j + 1
        · rw [dif_tB hr, dif_fB (by omega), zero_add]
          rcases Int.units_eq_one_or ε with hε | hε <;> simp [hε]
        · rw [dif_fB hr, dif_tB (by omega), add_zero, dif_tB (by have := r.2; omega),
            dif_fB (by omega), sub_zero]
          exact congrArg ab.1 (Fin.ext (by dsimp only; omega)))
      (funext fun r ↦ by
        dsimp only [rppToABMap, ret, incl, abToRel2Map, LinearMap.coe_mk, AddHom.coe_mk, Prod.snd_add, Pi.add_apply]
        rw [dif_tB r.2]
        by_cases hj : j ≤ r.1
        · rw [dif_tB hj, dif_tB ⟨hj, by have := r.2; omega⟩]
          rcases Int.units_eq_one_or ε with hε | hε <;> simp [hε]
        · rw [dif_fB hj, dif_fB (by omega)]; simp))

lemma splitGABlock_δ_eq (i j : ℕ) (s : ℤ) (rB : (gRPPQuotComplex R i j).X s) :
    (splitGABlock R i j).δ s rB =
      ((fun h k u ↦ aPFromRPP R i j rB h k u, fun h k u ↦ -(aRPFromRPP R i j rB h k u)),
       (fun h k u ↦ bPFromRPP R i j rB h k u, fun h k u ↦ -(bRPFromRPP R i j rB h k u))) := by
  change ((gRel2AComplex R i j).d s (0, (0, rB))).2.1 = _
  rw [gRel2A_d_aP_bP_eq]
  refine Prod.ext
    (Prod.ext rfl (funext fun h ↦ funext fun k ↦ funext fun u ↦ by
      change -(leftSymKronOp R 3 (.pPrimeKind i) 0 k u) - _ = _; rw [map_zero]; simp))
    (Prod.ext rfl (funext fun h ↦ funext fun k ↦ funext fun u ↦ by
      change -(leftSymKronOp R 3 (.pPrimeKind i) 0 k u) - _ = _; rw [map_zero]; simp))

lemma splitGRel2A_δ_eq (i j : ℕ) (s : ℤ) (ab : (gAPBPSubComplex R i j).X s)
    (rB : (gRPPQuotComplex R i j).X s) :
    (splitGRel2A R i j).δ s (ab, rB) =
      (fun h u v ↦
          (if hv : j ≤ v.1 ∧ v.1 < j + 3 then ab.1.1 ⟨by have := h.down; omega⟩ ⟨v.1 - j, by omega⟩ u else 0) -
          (if hv : v.1 < 3 then ab.2.1 ⟨by have := h.down; omega⟩ ⟨v.1, hv⟩ u else 0) -
          rel2PFromRPP R i j rB h u v,
       fun h u v ↦
          rel2SPFromRPP R i j rB h u v -
          ((if v.1 = j then -(ab.1.2 ⟨by have := h.down; omega⟩ 0 u) else 0) -
           (if v.1 = j + 3 then -(ab.1.2 ⟨by have := h.down; omega⟩ 3 u) else 0) -
           (if v.1 = j + 1 then -(ab.1.2 ⟨by have := h.down; omega⟩ 1 u) else 0) -
           (if v.1 = j + 2 then -(ab.1.2 ⟨by have := h.down; omega⟩ 2 u) else 0)) -
          ((if v.1 = 0 then ab.2.2 ⟨by have := h.down; omega⟩ 0 u else 0) -
           (if v.1 = 3 then ab.2.2 ⟨by have := h.down; omega⟩ 3 u else 0) -
           (if v.1 = 1 then ab.2.2 ⟨by have := h.down; omega⟩ 1 u else 0) -
           (if v.1 = 2 then ab.2.2 ⟨by have := h.down; omega⟩ 2 u else 0))) := by
  change ((gRel2AComplex R i j).d s (0, (ab, rB))).1 = _
  rw [gRel2A_d_rel2P_eq]
  refine Prod.ext rfl (funext fun h ↦ funext fun u ↦ funext fun v ↦ by
    change kronBilinOp R (.pPrimeKind i) (.poly (j + 3)) 0 u v + _ - _ - _ = _
    rw [map_zero]; simp only [Pi.zero_apply, zero_add])

def gRPPQuotSDR_le (i j : ℕ) (hle : j ≤ i) :
    SDR (gRPPQuotComplex R i j) (SDR.singleComplex (R := R) 0 (Fin (i - j + 1) → R)) :=
  have hle_R : (KronKind.pPrimeKind i).grade ≤ (KronKind.pPrimeKind j).grade := by
    rw [KronKind.grade_pPrimeKind, KronKind.grade_pPrimeKind]; omega
  ((SDR.ofIso (gRPPQuotIso R i j)).trans (kronRHomSDR_le R (.pPrimeKind i) (.pPrimeKind j) hle_R)).trans
    (SDR.ofIso (singleComplexIso 0 (finFunCongr R R (by rw [KronKind.grade_pPrimeKind, KronKind.grade_pPrimeKind]; omega))))

lemma gABlock_twist_fst (i j : ℕ) (hle : j ≤ i) (γ : Fin (i - j + 1) → R) (d : Fin (i + 1)) :
    let ε : ℤˣ := ((KronKind.pPrimeKind j).deg - (KronKind.pPrimeKind i).deg).negOnePow
    let rB := (gRPPQuotSDR_le R i j hle).i 0 (fun _ ↦ γ)
    ((gAPBPSDR R i j).p 1 ((splitGABlock R i j).δ 0 rB) ⟨rfl⟩).1 d =
      (rppToABMap R i j hle ε γ).1 d := by
  intro ε rB
  rw [splitGABlock_δ_eq]
  rcases j with _ | _ | _ | mj
  · -- j = 0
    rcases i with _ | _ | _ | mi
    · -- i = 0, j = 0: `pPrimeKind 0 = .poly 2`
      have hd0 : d = 0 := Fin.ext (by have := d.2; omega); subst hd0
      let u0 : (SDR.singleComplex (R := R) 0 (Fin (2 - 1) → R)).X 0 := fun _ r ↦ γ ⟨r.1, by omega⟩
      have hp : (SDR.mergeZeroRight (diagSurjSDR R R 0 1 2 (by omega))
          (twoTermEquivZeroSDR 0 (LinearEquiv.refl R (Fin 3 → Fin 3 → R)))
          (fun _ ↦ 0) (fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, add_zero])).i 0 u0 =
          ((diagSurjSDR R R 0 1 2 (by omega)).i 0 u0, 0) :=
        mergeZeroRight_i R _ _ _ _ 0 u0
      have hrB : (rB.1 ⟨rfl⟩).2 0 0 = γ 0 := by
        have h1 : rB.1 ⟨rfl⟩ = (((kronRHomPolyPolyElim R 1 2).e 0).symm
            ((SDR.mergeZeroRight (diagSurjSDR R R 0 1 2 (by omega))
              (twoTermEquivZeroSDR 0 (LinearEquiv.refl R (Fin 3 → Fin 3 → R)))
              (fun _ ↦ 0) (fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, add_zero])).i 0 u0)).1 ⟨rfl⟩ := rfl
        rw [h1, hp]
        change (if h : (0 : Fin 3).1 < 2 then polyMulX R 2 (diagSurjIncl R R 1 2 (fun r ↦ γ ⟨r.1, by omega⟩) ⟨0, h⟩) 0
          else polyMulY R 2 (diagSurjIncl R R 1 2 (fun r ↦ γ ⟨r.1, by omega⟩) 1) 0) - 0 = γ 0
        simp [polyMulX, diagSurjIncl]
      change aPFromRPP R 0 0 rB ⟨rfl⟩ 0 0 = (if h : (0 : ℕ) < 1 then (1 : ℤˣ) • γ ⟨0, h⟩ else 0)
      simp [aPFromRPP, hrB]
    · -- i = 1, j = 0: `pPrimeKind 1 = .poly 1`, `pPrimeKind 0 = .poly 2`
      let u0 : (SDR.singleComplex (R := R) 0 (Fin (2 - 0) → R)).X 0 := fun _ r ↦ γ ⟨r.1, by omega⟩
      have hp : (SDR.mergeZeroRight (diagSurjSDR R R 0 0 2 (by omega))
          (twoTermEquivZeroSDR 0 (LinearEquiv.refl R (Fin 2 → Fin 3 → R)))
          (fun _ ↦ 0) (fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, add_zero])).i 0 u0 =
          ((diagSurjSDR R R 0 0 2 (by omega)).i 0 u0, 0) :=
        mergeZeroRight_i R _ _ _ _ 0 u0
      have hrB : (rB.1 ⟨rfl⟩).2 0 ⟨d.1, by have := d.2; dsimp [KronKind.pPrimeKind, KronKind.dimSrc]; omega⟩ = γ d := by
        have h1 : rB.1 ⟨rfl⟩ = (((kronRHomPolyPolyElim R 0 2).e 0).symm
            ((SDR.mergeZeroRight (diagSurjSDR R R 0 0 2 (by omega))
              (twoTermEquivZeroSDR 0 (LinearEquiv.refl R (Fin 2 → Fin 3 → R)))
              (fun _ ↦ 0) (fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, add_zero])).i 0 u0)).1 ⟨rfl⟩ := rfl
        rw [h1, hp]
        change (if h : (0 : Fin 2).1 < 1 then polyMulX R 2 (diagSurjIncl R R 0 2 (fun r ↦ γ ⟨r.1, by omega⟩) ⟨0, h⟩) ⟨d.1, by have := d.2; omega⟩
          else polyMulY R 2 (diagSurjIncl R R 0 2 (fun r ↦ γ ⟨r.1, by omega⟩) 0) ⟨d.1, by have := d.2; omega⟩) - 0 = γ d
        fin_cases d <;> simp [polyMulX, diagSurjIncl]
      change aPFromRPP R 1 0 rB ⟨rfl⟩ ⟨d.1, by have := d.2; omega⟩ 0 =
        (if h : d.1 < 2 then (1 : ℤˣ) • γ ⟨d.1, h⟩ else 0)
      rw [dif_tB d.2]; simp [aPFromRPP, hrB]
    · -- i = 2, j = 0: `pPrimeKind 2 = .poly 0`, `pPrimeKind 0 = .poly 2`
      have hrB : (rB.1 ⟨rfl⟩).2 0 ⟨d.1, by have := d.2; omega⟩ = γ d := rfl
      change aPFromRPP R 2 0 rB ⟨rfl⟩ ⟨d.1, by have := d.2; omega⟩ 0 =
        (if h : d.1 < 3 then (1 : ℤˣ) • γ ⟨d.1, h⟩ else 0)
      rw [dif_tB d.2]; simp [aPFromRPP, hrB]
    · -- i = mi + 3, j = 0: `pPrimeKind i = .dual mi`, `pPrimeKind 0 = .poly 2`
      have hstep := kronRHomSDR_le_i_dual_poly R mi 2 (by dsimp [KronKind.grade]; omega)
        (fun r ↦ γ ⟨r.1, by dsimp [KronKind.grade] at *; omega⟩)
      have hr2 : rB.2 ⟨rfl⟩ = (-1 : ℤˣ) • ((kronRHomSDR_le R (.dual mi) (.poly 2)
          (by dsimp [KronKind.grade]; omega)).i 0 (fun _ r ↦ γ ⟨r.1, by dsimp [KronKind.grade] at *; omega⟩)).2 ⟨rfl⟩ := rfl
      let M : Fin (mi + 1) → Fin 4 → R := diagInjIncl R R mi 3 (fun r ↦ γ ⟨r.1, by omega⟩)
      have harg : negateIdx0 R 3 (Fin (mi + 1) → R) (fun k u ↦ -(-(aRPFromRPP R (mi + 3) 0 rB ⟨rfl⟩ k u))) =
          fun k u ↦ -(M u k) := by
        funext k u
        rw [negateIdx0_apply]; dsimp only [aRPFromRPP]
        rw [hr2, hstep, Units.neg_smul, one_smul, Prod.neg_mk]
        dsimp only
        fin_cases k <;> simp [M, fin4_mk2]
      change diagInjProj R R 3 mi
        (negateIdx0 R 3 (Fin (mi + 1) → R) (fun k u ↦ -(-(aRPFromRPP R (mi + 3) 0 rB ⟨rfl⟩ k u)))) ⟨d.1, by omega⟩ =
        (if h : d.1 < mi + 4 then (-1 : ℤˣ) • γ ⟨d.1, h⟩ else 0)
      rw [harg, dif_tB d.2]
      have heq := congrFun (diagInjProj_incl R R mi 3 (fun r ↦ γ ⟨r.1, by omega⟩)) ⟨d.1, by have := d.2; omega⟩
      dsimp only [diagInjProj, LinearMap.coe_mk, AddHom.coe_mk] at heq ⊢
      rw [Units.neg_smul, one_smul, ← heq, ← Finset.sum_neg_distrib]
      have hsum := Finset.sum_comm (s := (Finset.univ : Finset (Fin 4))) (t := (Finset.univ : Finset (Fin (mi + 1))))
        (f := fun r u ↦ if r.1 + u.1 = d.1 then -(M u r) else 0)
      have hL : (∑ r : Fin 4, if h : r.1 ≤ d.1 ∧ d.1 - r.1 ≤ mi then -(M ⟨d.1 - r.1, by omega⟩ r) else 0) =
          ∑ r : Fin 4, ∑ u : Fin (mi + 1), if r.1 + u.1 = d.1 then -(M u r) else 0 :=
        Finset.sum_congr rfl fun r _ ↦ by
          by_cases h : r.1 ≤ d.1 ∧ d.1 - r.1 ≤ mi
          · rw [dif_tB h, Finset.sum_eq_single (⟨d.1 - r.1, by omega⟩ : Fin (mi + 1))]
            · rw [if_tB (by dsimp only; omega)]
            · intro u _ hne; rw [if_fB (fun heq' ↦ hne (Fin.ext (by dsimp only; omega)))]
            · intro hn; exact absurd (Finset.mem_univ _) hn
          · rw [dif_fB h]; symm; exact Finset.sum_eq_zero fun u _ ↦ if_fB (by have := u.2; omega)
      have hR : (∑ u : Fin (mi + 1), -(if h : u.1 ≤ d.1 ∧ d.1 - u.1 ≤ 3 then M u ⟨d.1 - u.1, by omega⟩ else 0)) =
          ∑ u : Fin (mi + 1), ∑ r : Fin 4, if r.1 + u.1 = d.1 then -(M u r) else 0 :=
        Finset.sum_congr rfl fun u _ ↦ by
          by_cases h : u.1 ≤ d.1 ∧ d.1 - u.1 ≤ 3
          · rw [dif_tB h, Finset.sum_eq_single (⟨d.1 - u.1, by omega⟩ : Fin 4)]
            · rw [if_tB (by dsimp only; omega)]
            · intro r _ hne; rw [if_fB (fun heq' ↦ hne (Fin.ext (by dsimp only; omega)))]
            · intro hn; exact absurd (Finset.mem_univ _) hn
          · rw [dif_fB h, neg_zero]; symm; exact Finset.sum_eq_zero fun r _ ↦ if_fB (by have := r.2; omega)
      rw [hL, hsum, ← hR]
  · -- j = 1
    rcases i with _ | _ | _ | mi
    · omega
    · -- i = 1, j = 1: `pPrimeKind 1 = .poly 1`
      let u0 : (SDR.singleComplex (R := R) 0 (Fin (1 - 0) → R)).X 0 := fun _ r ↦ γ ⟨r.1, by omega⟩
      have hp : (SDR.mergeZeroRight (diagSurjSDR R R 0 0 1 (by omega))
          (twoTermEquivZeroSDR 0 (LinearEquiv.refl R (Fin 2 → Fin 2 → R)))
          (fun _ ↦ 0) (fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, add_zero])).i 0 u0 =
          ((diagSurjSDR R R 0 0 1 (by omega)).i 0 u0, 0) :=
        mergeZeroRight_i R _ _ _ _ 0 u0
      have hrB00 : (rB.1 ⟨rfl⟩).2 0 0 = γ 0 := by
        have h1 : rB.1 ⟨rfl⟩ = (((kronRHomPolyPolyElim R 0 1).e 0).symm
            ((SDR.mergeZeroRight (diagSurjSDR R R 0 0 1 (by omega))
              (twoTermEquivZeroSDR 0 (LinearEquiv.refl R (Fin 2 → Fin 2 → R)))
              (fun _ ↦ 0) (fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, add_zero])).i 0 u0)).1 ⟨rfl⟩ := rfl
        rw [h1, hp]
        change (if h : (0 : Fin 2).1 < 1 then polyMulX R 1 (diagSurjIncl R R 0 1 (fun r ↦ γ ⟨r.1, by omega⟩) ⟨0, h⟩) 0
          else polyMulY R 1 (diagSurjIncl R R 0 1 (fun r ↦ γ ⟨r.1, by omega⟩) 0) 0) - 0 = γ 0
        simp [polyMulX, diagSurjIncl]
      have hrB01 : (rB.1 ⟨rfl⟩).2 0 1 = 0 := by
        have h1 : rB.1 ⟨rfl⟩ = (((kronRHomPolyPolyElim R 0 1).e 0).symm
            ((SDR.mergeZeroRight (diagSurjSDR R R 0 0 1 (by omega))
              (twoTermEquivZeroSDR 0 (LinearEquiv.refl R (Fin 2 → Fin 2 → R)))
              (fun _ ↦ 0) (fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, add_zero])).i 0 u0)).1 ⟨rfl⟩ := rfl
        rw [h1, hp]
        change (if h : (0 : Fin 2).1 < 1 then polyMulX R 1 (diagSurjIncl R R 0 1 (fun r ↦ γ ⟨r.1, by omega⟩) ⟨0, h⟩) 1
          else polyMulY R 1 (diagSurjIncl R R 0 1 (fun r ↦ γ ⟨r.1, by omega⟩) 0) 1) - 0 = 0
        simp [polyMulX, diagSurjIncl]
      change aPFromRPP R 1 1 rB ⟨rfl⟩ ⟨d.1, by have := d.2; omega⟩ 0 =
        (if h : d.1 < 1 then (1 : ℤˣ) • γ ⟨d.1, h⟩ else 0)
      fin_cases d <;> simp [aPFromRPP, hrB00, hrB01]
    · -- i = 2, j = 1: `pPrimeKind 2 = .poly 0`, `pPrimeKind 1 = .poly 1`
      change aPFromRPP R 2 1 rB ⟨rfl⟩ ⟨d.1, by have := d.2; omega⟩ 0 =
        (if h : d.1 < 2 then (1 : ℤˣ) • γ ⟨d.1, h⟩ else 0)
      fin_cases d <;> simp [aPFromRPP] <;> rfl
    · -- i = mi + 3, j = 1: `pPrimeKind i = .dual mi`, `pPrimeKind 1 = .poly 1`
      have hstep := kronRHomSDR_le_i_dual_poly R mi 1 (by dsimp [KronKind.grade]; omega)
        (fun r ↦ γ ⟨r.1, by dsimp [KronKind.grade] at *; omega⟩)
      have hr2 : rB.2 ⟨rfl⟩ = (-1 : ℤˣ) • ((kronRHomSDR_le R (.dual mi) (.poly 1)
          (by dsimp [KronKind.grade]; omega)).i 0 (fun _ r ↦ γ ⟨r.1, by dsimp [KronKind.grade] at *; omega⟩)).2 ⟨rfl⟩ := rfl
      let M : Fin (mi + 1) → Fin 3 → R := diagInjIncl R R mi 2 (fun r ↦ γ ⟨r.1, by omega⟩)
      have harg : negateIdx0 R 3 (Fin (mi + 1) → R) (fun k u ↦ -(-(aRPFromRPP R (mi + 3) 1 rB ⟨rfl⟩ k u))) =
          fun k u ↦ if hk : k.1 < 3 then -(M u ⟨k.1, hk⟩) else 0 := by
        funext k u
        rw [negateIdx0_apply]; dsimp only [aRPFromRPP]
        rw [hr2, hstep, Units.neg_smul, one_smul, Prod.neg_mk]
        dsimp only
        fin_cases k <;> simp [M]
      change diagInjProj R R 3 mi
        (negateIdx0 R 3 (Fin (mi + 1) → R) (fun k u ↦ -(-(aRPFromRPP R (mi + 3) 1 rB ⟨rfl⟩ k u)))) ⟨d.1, by omega⟩ =
        (if h : d.1 < mi + 3 then (-1 : ℤˣ) • γ ⟨d.1, h⟩ else 0)
      rw [harg]
      by_cases hd : d.1 < mi + 3
      · rw [dif_tB hd, Units.neg_smul, one_smul]
        have heq := congrFun (diagInjProj_incl R R mi 2 (fun r ↦ γ ⟨r.1, by omega⟩)) ⟨d.1, hd⟩
        dsimp only [diagInjProj, LinearMap.coe_mk, AddHom.coe_mk] at heq ⊢
        rw [← heq, ← Finset.sum_neg_distrib]
        have hsum := Finset.sum_comm (s := (Finset.univ : Finset (Fin 4))) (t := (Finset.univ : Finset (Fin (mi + 1))))
          (f := fun r u ↦ if hr : r.1 < 3 ∧ r.1 + u.1 = d.1 then -(M u ⟨r.1, hr.1⟩) else 0)
        have hL : (∑ r : Fin 4, if h : r.1 ≤ d.1 ∧ d.1 - r.1 ≤ mi then
              if hk : r.1 < 3 then -(M ⟨d.1 - r.1, by omega⟩ ⟨r.1, hk⟩) else 0 else 0) =
            ∑ r : Fin 4, ∑ u : Fin (mi + 1), if hr : r.1 < 3 ∧ r.1 + u.1 = d.1 then -(M u ⟨r.1, hr.1⟩) else 0 :=
          Finset.sum_congr rfl fun r _ ↦ by
            by_cases h : r.1 ≤ d.1 ∧ d.1 - r.1 ≤ mi
            · rw [dif_tB h]
              by_cases hk : r.1 < 3
              · rw [dif_tB hk, Finset.sum_eq_single (⟨d.1 - r.1, by omega⟩ : Fin (mi + 1))]
                · rw [dif_tB ⟨hk, by dsimp only; omega⟩]
                · intro u _ hne; rw [dif_fB (fun hr ↦ hne (Fin.ext (by dsimp only; omega)))]
                · intro hn; exact absurd (Finset.mem_univ _) hn
              · rw [dif_fB hk]; symm; exact Finset.sum_eq_zero fun u _ ↦ dif_fB (fun hr ↦ hk hr.1)
            · rw [dif_fB h]; symm; exact Finset.sum_eq_zero fun u _ ↦ dif_fB (by have := u.2; omega)
        have hR : (∑ u : Fin (mi + 1), -(if h : u.1 ≤ d.1 ∧ d.1 - u.1 ≤ 2 then M u ⟨d.1 - u.1, by omega⟩ else 0)) =
            ∑ u : Fin (mi + 1), ∑ r : Fin 4, if hr : r.1 < 3 ∧ r.1 + u.1 = d.1 then -(M u ⟨r.1, hr.1⟩) else 0 :=
          Finset.sum_congr rfl fun u _ ↦ by
            by_cases h : u.1 ≤ d.1 ∧ d.1 - u.1 ≤ 2
            · rw [dif_tB h, Finset.sum_eq_single (⟨d.1 - u.1, by omega⟩ : Fin 4)]
              · rw [dif_tB ⟨by dsimp only; omega, by dsimp only; omega⟩]
              · intro r _ hne; rw [dif_fB (fun hr ↦ hne (Fin.ext (by dsimp only; omega)))]
              · intro hn; exact absurd (Finset.mem_univ _) hn
            · rw [dif_fB h, neg_zero]; symm; exact Finset.sum_eq_zero fun r _ ↦ dif_fB (by omega)
        rw [hL, hsum, ← hR]
      · rw [dif_fB hd]
        dsimp only [diagInjProj, LinearMap.coe_mk, AddHom.coe_mk]
        exact Finset.sum_eq_zero fun r _ ↦ by
          by_cases h : r.1 ≤ d.1 ∧ d.1 - r.1 ≤ mi
          · rw [dif_tB h, dif_fB (by omega)]
          · rw [dif_fB h]
  · -- j = 2
    rcases i with _ | _ | _ | mi
    · omega
    · omega
    · -- i = 2, j = 2: `pPrimeKind 2 = .poly 0`
      change aPFromRPP R 2 2 rB ⟨rfl⟩ ⟨d.1, by have := d.2; omega⟩ 0 =
        (if h : d.1 < 1 then (1 : ℤˣ) • γ ⟨d.1, h⟩ else 0)
      fin_cases d <;> simp [aPFromRPP] <;> rfl
    · -- i = mi + 3, j = 2: `pPrimeKind i = .dual mi`, `pPrimeKind 2 = .poly 0`
      have hstep := kronRHomSDR_le_i_dual_poly R mi 0 (by dsimp [KronKind.grade]; omega)
        (fun r ↦ γ ⟨r.1, by dsimp [KronKind.grade] at *; omega⟩)
      have hr2 : rB.2 ⟨rfl⟩ = (-1 : ℤˣ) • ((kronRHomSDR_le R (.dual mi) (.poly 0)
          (by dsimp [KronKind.grade]; omega)).i 0 (fun _ r ↦ γ ⟨r.1, by dsimp [KronKind.grade] at *; omega⟩)).2 ⟨rfl⟩ := rfl
      let M : Fin (mi + 1) → Fin 2 → R := diagInjIncl R R mi 1 (fun r ↦ γ ⟨r.1, by omega⟩)
      have harg : negateIdx0 R 3 (Fin (mi + 1) → R) (fun k u ↦ -(-(aRPFromRPP R (mi + 3) 2 rB ⟨rfl⟩ k u))) =
          fun k u ↦ if hk : k.1 < 2 then -(M u ⟨k.1, hk⟩) else 0 := by
        funext k u
        rw [negateIdx0_apply]; dsimp only [aRPFromRPP]
        rw [hr2, hstep, Units.neg_smul, one_smul, Prod.neg_mk]
        dsimp only
        fin_cases k <;> simp [M]
      change diagInjProj R R 3 mi
        (negateIdx0 R 3 (Fin (mi + 1) → R) (fun k u ↦ -(-(aRPFromRPP R (mi + 3) 2 rB ⟨rfl⟩ k u)))) ⟨d.1, by omega⟩ =
        (if h : d.1 < mi + 2 then (-1 : ℤˣ) • γ ⟨d.1, h⟩ else 0)
      rw [harg]
      by_cases hd : d.1 < mi + 2
      · rw [dif_tB hd, Units.neg_smul, one_smul]
        have heq := congrFun (diagInjProj_incl R R mi 1 (fun r ↦ γ ⟨r.1, by omega⟩)) ⟨d.1, hd⟩
        dsimp only [diagInjProj, LinearMap.coe_mk, AddHom.coe_mk] at heq ⊢
        rw [← heq, ← Finset.sum_neg_distrib]
        have hsum := Finset.sum_comm (s := (Finset.univ : Finset (Fin 4))) (t := (Finset.univ : Finset (Fin (mi + 1))))
          (f := fun r u ↦ if hr : r.1 < 2 ∧ r.1 + u.1 = d.1 then -(M u ⟨r.1, hr.1⟩) else 0)
        have hL : (∑ r : Fin 4, if h : r.1 ≤ d.1 ∧ d.1 - r.1 ≤ mi then
              if hk : r.1 < 2 then -(M ⟨d.1 - r.1, by omega⟩ ⟨r.1, hk⟩) else 0 else 0) =
            ∑ r : Fin 4, ∑ u : Fin (mi + 1), if hr : r.1 < 2 ∧ r.1 + u.1 = d.1 then -(M u ⟨r.1, hr.1⟩) else 0 :=
          Finset.sum_congr rfl fun r _ ↦ by
            by_cases h : r.1 ≤ d.1 ∧ d.1 - r.1 ≤ mi
            · rw [dif_tB h]
              by_cases hk : r.1 < 2
              · rw [dif_tB hk, Finset.sum_eq_single (⟨d.1 - r.1, by omega⟩ : Fin (mi + 1))]
                · rw [dif_tB ⟨hk, by dsimp only; omega⟩]
                · intro u _ hne; rw [dif_fB (fun hr ↦ hne (Fin.ext (by dsimp only; omega)))]
                · intro hn; exact absurd (Finset.mem_univ _) hn
              · rw [dif_fB hk]; symm; exact Finset.sum_eq_zero fun u _ ↦ dif_fB (fun hr ↦ hk hr.1)
            · rw [dif_fB h]; symm; exact Finset.sum_eq_zero fun u _ ↦ dif_fB (by have := u.2; omega)
        have hR : (∑ u : Fin (mi + 1), -(if h : u.1 ≤ d.1 ∧ d.1 - u.1 ≤ 1 then M u ⟨d.1 - u.1, by omega⟩ else 0)) =
            ∑ u : Fin (mi + 1), ∑ r : Fin 4, if hr : r.1 < 2 ∧ r.1 + u.1 = d.1 then -(M u ⟨r.1, hr.1⟩) else 0 :=
          Finset.sum_congr rfl fun u _ ↦ by
            by_cases h : u.1 ≤ d.1 ∧ d.1 - u.1 ≤ 1
            · rw [dif_tB h, Finset.sum_eq_single (⟨d.1 - u.1, by omega⟩ : Fin 4)]
              · rw [dif_tB ⟨by dsimp only; omega, by dsimp only; omega⟩]
              · intro r _ hne; rw [dif_fB (fun hr ↦ hne (Fin.ext (by dsimp only; omega)))]
              · intro hn; exact absurd (Finset.mem_univ _) hn
            · rw [dif_fB h, neg_zero]; symm; exact Finset.sum_eq_zero fun r _ ↦ dif_fB (by omega)
        rw [hL, hsum, ← hR]
      · rw [dif_fB hd]
        dsimp only [diagInjProj, LinearMap.coe_mk, AddHom.coe_mk]
        exact Finset.sum_eq_zero fun r _ ↦ by
          by_cases h : r.1 ≤ d.1 ∧ d.1 - r.1 ≤ mi
          · rw [dif_tB h, dif_fB (by omega)]
          · rw [dif_fB h]
  · -- j = mj + 3 (`i = mi + 3`, `mj ≤ mi`)
    rcases i with _ | _ | _ | mi
    · omega
    · omega
    · omega
    · have hrB10 : ∀ u : Fin (mi + 1), (rB.1 ⟨rfl⟩).1 u 0 =
          if hu : u.1 < mi - mj + 1 then γ ⟨u.1, by omega⟩ else 0 := fun u ↦ by
        rcases mj with _ | mj'
        · rw [dif_tB (by have := u.2; omega)]; rfl
        · have hmjmi : mj' ≤ mi := by omega
          let u0 : (SDR.singleComplex (R := R) 0 (Fin (mi - mj') → R)).X 0 := fun _ r ↦ γ ⟨r.1, by omega⟩
          have hp : (SDR.mergeZeroRight (diagSurjSDR R R 0 mj' mi hmjmi)
              (twoTermEquivZeroSDR 0 (LinearEquiv.refl R (Fin (mi + 1) → Fin (mj' + 2) → R)))
              (fun _ ↦ 0) (fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, add_zero])).i 0 u0 =
              ((diagSurjSDR R R 0 mj' mi hmjmi).i 0 u0, 0) :=
            mergeZeroRight_i R _ _ _ _ 0 u0
          have h1 : rB.1 ⟨rfl⟩ = (((kronRHomDualDualElim R mi mj').e 0).symm
              ((SDR.mergeZeroRight (diagSurjSDR R R 0 mj' mi hmjmi)
                (twoTermEquivZeroSDR 0 (LinearEquiv.refl R (Fin (mi + 1) → Fin (mj' + 2) → R)))
                (fun _ ↦ 0) (fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, add_zero])).i 0 u0)).1 ⟨rfl⟩ := rfl
          rw [h1, hp]
          change 0 + (if hu : u.1 < mi then diagSurjIncl R R mj' mi (fun r ↦ γ ⟨r.1, by omega⟩) 0 ⟨u.1, hu⟩ else 0) = _
          rw [zero_add]
          by_cases hu : u.1 < mi - (mj' + 1) + 1
          · rw [dif_tB hu, dif_tB (by omega)]
            dsimp only [diagSurjIncl, LinearMap.coe_mk, AddHom.coe_mk]
            rw [dif_tB (by simp; omega)]
            exact congrArg γ (Fin.ext (by simp))
          · rw [dif_fB hu]
            by_cases hu' : u.1 < mi
            · rw [dif_tB hu']; dsimp only [diagSurjIncl, LinearMap.coe_mk, AddHom.coe_mk]; rw [dif_fB (by simp; omega)]
            · rw [dif_fB hu']
      change diagInjProj R R 3 mi
        (negateIdx0 R 3 (Fin (mi + 1) → R) (fun k u ↦ -(-(aRPFromRPP R (mi + 3) (mj + 3) rB ⟨rfl⟩ k u)))) ⟨d.1, by omega⟩ =
        (if h : d.1 < mi + 3 - (mj + 3) + 1 then (1 : ℤˣ) • γ ⟨d.1, h⟩ else 0)
      dsimp only [diagInjProj, negateIdx0, aRPFromRPP, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single (0 : Fin 4)]
      · simp only [Fin.val_zero, Nat.zero_le, tsub_zero, ↓reduceIte, neg_neg, true_and, Pi.neg_apply]
        by_cases hd : d.1 ≤ mi
        · rw [dif_tB hd, hrB10]
          have hsign : (KronKind.pPrimeKind (mi + 3)).deg.negOnePow = -1 := by
            dsimp [KronKind.pPrimeKind, KronKind.deg]
          rw [hsign]
          by_cases hlt : d.1 < mi - mj + 1
          · rw [dif_tB hlt, dif_tB (by omega)]; simp [Units.neg_smul]
          · rw [dif_fB hlt, dif_fB (by omega), smul_zero, neg_zero]
        · rw [dif_fB hd, dif_fB (by omega)]
      · intro r _ hne
        have hr0 : r.1 ≠ 0 := fun h0 ↦ hne (Fin.ext h0)
        by_cases h : r.1 ≤ d.1 ∧ d.1 - r.1 ≤ mi
        · rw [dif_tB h, if_fB hr0, if_fB hr0, neg_zero, neg_zero]
        · rw [dif_fB h]
      · intro hn; exact absurd (Finset.mem_univ _) hn

lemma gABlock_twist_snd (i j : ℕ) (hle : j ≤ i) (γ : Fin (i - j + 1) → R) (d : Fin (i + 1)) :
    let ε : ℤˣ := ((KronKind.pPrimeKind j).deg - (KronKind.pPrimeKind i).deg).negOnePow
    let rB := (gRPPQuotSDR_le R i j hle).i 0 (fun _ ↦ γ)
    ((gAPBPSDR R i j).p 1 ((splitGABlock R i j).δ 0 rB) ⟨rfl⟩).2 d =
      (rppToABMap R i j hle ε γ).2 d := by
  intro ε rB
  rw [splitGABlock_δ_eq]
  rcases j with _ | _ | _ | mj
  · -- j = 0: `bPFromRPP` and `bRPFromRPP` are IDENTICAL to `aPFromRPP` and `aRPFromRPP`!
    rcases i with _ | _ | _ | mi
    · have hd0 : d = 0 := Fin.ext (by have := d.2; omega); subst hd0
      let u0 : (SDR.singleComplex (R := R) 0 (Fin (2 - 1) → R)).X 0 := fun _ r ↦ γ ⟨r.1, by omega⟩
      have hp : (SDR.mergeZeroRight (diagSurjSDR R R 0 1 2 (by omega))
          (twoTermEquivZeroSDR 0 (LinearEquiv.refl R (Fin 3 → Fin 3 → R)))
          (fun _ ↦ 0) (fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, add_zero])).i 0 u0 =
          ((diagSurjSDR R R 0 1 2 (by omega)).i 0 u0, 0) :=
        mergeZeroRight_i R _ _ _ _ 0 u0
      have hrB : (rB.1 ⟨rfl⟩).2 0 0 = γ 0 := by
        have h1 : rB.1 ⟨rfl⟩ = (((kronRHomPolyPolyElim R 1 2).e 0).symm
            ((SDR.mergeZeroRight (diagSurjSDR R R 0 1 2 (by omega))
              (twoTermEquivZeroSDR 0 (LinearEquiv.refl R (Fin 3 → Fin 3 → R)))
              (fun _ ↦ 0) (fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, add_zero])).i 0 u0)).1 ⟨rfl⟩ := rfl
        rw [h1, hp]
        change (if h : (0 : Fin 3).1 < 2 then polyMulX R 2 (diagSurjIncl R R 1 2 (fun r ↦ γ ⟨r.1, by omega⟩) ⟨0, h⟩) 0
          else polyMulY R 2 (diagSurjIncl R R 1 2 (fun r ↦ γ ⟨r.1, by omega⟩) 1) 0) - 0 = γ 0
        simp [polyMulX, diagSurjIncl]
      change bPFromRPP R 0 0 rB ⟨rfl⟩ 0 0 = (if h : 0 ≤ (0 : ℕ) then (1 : ℤˣ) • γ ⟨0, by omega⟩ else 0)
      simp [bPFromRPP, hrB]
    · let u0 : (SDR.singleComplex (R := R) 0 (Fin (2 - 0) → R)).X 0 := fun _ r ↦ γ ⟨r.1, by omega⟩
      have hp : (SDR.mergeZeroRight (diagSurjSDR R R 0 0 2 (by omega))
          (twoTermEquivZeroSDR 0 (LinearEquiv.refl R (Fin 2 → Fin 3 → R)))
          (fun _ ↦ 0) (fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, add_zero])).i 0 u0 =
          ((diagSurjSDR R R 0 0 2 (by omega)).i 0 u0, 0) :=
        mergeZeroRight_i R _ _ _ _ 0 u0
      have hrB : (rB.1 ⟨rfl⟩).2 0 ⟨d.1, by have := d.2; dsimp [KronKind.pPrimeKind, KronKind.dimSrc]; omega⟩ = γ d := by
        have h1 : rB.1 ⟨rfl⟩ = (((kronRHomPolyPolyElim R 0 2).e 0).symm
            ((SDR.mergeZeroRight (diagSurjSDR R R 0 0 2 (by omega))
              (twoTermEquivZeroSDR 0 (LinearEquiv.refl R (Fin 2 → Fin 3 → R)))
              (fun _ ↦ 0) (fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, add_zero])).i 0 u0)).1 ⟨rfl⟩ := rfl
        rw [h1, hp]
        change (if h : (0 : Fin 2).1 < 1 then polyMulX R 2 (diagSurjIncl R R 0 2 (fun r ↦ γ ⟨r.1, by omega⟩) ⟨0, h⟩) ⟨d.1, by have := d.2; omega⟩
          else polyMulY R 2 (diagSurjIncl R R 0 2 (fun r ↦ γ ⟨r.1, by omega⟩) 0) ⟨d.1, by have := d.2; omega⟩) - 0 = γ d
        fin_cases d <;> simp [polyMulX, diagSurjIncl]
      change bPFromRPP R 1 0 rB ⟨rfl⟩ ⟨d.1, by have := d.2; omega⟩ 0 =
        (if h : 0 ≤ d.1 then (1 : ℤˣ) • γ ⟨d.1 - 0, by have := d.2; omega⟩ else 0)
      rw [dif_tB (Nat.zero_le _)]; simp [bPFromRPP, hrB]
    · have hrB : (rB.1 ⟨rfl⟩).2 0 ⟨d.1, by have := d.2; omega⟩ = γ d := rfl
      change bPFromRPP R 2 0 rB ⟨rfl⟩ ⟨d.1, by have := d.2; omega⟩ 0 =
        (if h : 0 ≤ d.1 then (1 : ℤˣ) • γ ⟨d.1 - 0, by have := d.2; omega⟩ else 0)
      rw [dif_tB (Nat.zero_le _)]; simp [bPFromRPP, hrB]
    · have hstep := kronRHomSDR_le_i_dual_poly R mi 2 (by dsimp [KronKind.grade]; omega)
        (fun r ↦ γ ⟨r.1, by dsimp [KronKind.grade] at *; omega⟩)
      have hr2 : rB.2 ⟨rfl⟩ = (-1 : ℤˣ) • ((kronRHomSDR_le R (.dual mi) (.poly 2)
          (by dsimp [KronKind.grade]; omega)).i 0 (fun _ r ↦ γ ⟨r.1, by dsimp [KronKind.grade] at *; omega⟩)).2 ⟨rfl⟩ := rfl
      let M : Fin (mi + 1) → Fin 4 → R := diagInjIncl R R mi 3 (fun r ↦ γ ⟨r.1, by omega⟩)
      have harg : negateIdx0 R 3 (Fin (mi + 1) → R) (fun k u ↦ -(-(bRPFromRPP R (mi + 3) 0 rB ⟨rfl⟩ k u))) =
          fun k u ↦ -(M u k) := by
        funext k u
        rw [negateIdx0_apply]; dsimp only [bRPFromRPP]
        rw [hr2, hstep, Units.neg_smul, one_smul, Prod.neg_mk]
        dsimp only
        fin_cases k <;> simp [M, fin4_mk2]
      change diagInjProj R R 3 mi
        (negateIdx0 R 3 (Fin (mi + 1) → R) (fun k u ↦ -(-(bRPFromRPP R (mi + 3) 0 rB ⟨rfl⟩ k u)))) ⟨d.1, by omega⟩ =
        (if h : 0 ≤ d.1 then (-1 : ℤˣ) • γ ⟨d.1 - 0, by have := d.2; omega⟩ else 0)
      rw [harg, dif_tB (Nat.zero_le _)]
      have heq := congrFun (diagInjProj_incl R R mi 3 (fun r ↦ γ ⟨r.1, by omega⟩)) ⟨d.1, by have := d.2; omega⟩
      dsimp only [diagInjProj, LinearMap.coe_mk, AddHom.coe_mk] at heq ⊢
      simp only [Nat.sub_zero]
      rw [Units.neg_smul, one_smul, ← heq, ← Finset.sum_neg_distrib]
      have hsum := Finset.sum_comm (s := (Finset.univ : Finset (Fin 4))) (t := (Finset.univ : Finset (Fin (mi + 1))))
        (f := fun r u ↦ if r.1 + u.1 = d.1 then -(M u r) else 0)
      have hL : (∑ r : Fin 4, if h : r.1 ≤ d.1 ∧ d.1 - r.1 ≤ mi then -(M ⟨d.1 - r.1, by omega⟩ r) else 0) =
          ∑ r : Fin 4, ∑ u : Fin (mi + 1), if r.1 + u.1 = d.1 then -(M u r) else 0 :=
        Finset.sum_congr rfl fun r _ ↦ by
          by_cases h : r.1 ≤ d.1 ∧ d.1 - r.1 ≤ mi
          · rw [dif_tB h, Finset.sum_eq_single (⟨d.1 - r.1, by omega⟩ : Fin (mi + 1))]
            · rw [if_tB (by dsimp only; omega)]
            · intro u _ hne; rw [if_fB (fun heq' ↦ hne (Fin.ext (by dsimp only; omega)))]
            · intro hn; exact absurd (Finset.mem_univ _) hn
          · rw [dif_fB h]; symm; exact Finset.sum_eq_zero fun u _ ↦ if_fB (by have := u.2; omega)
      have hR : (∑ u : Fin (mi + 1), -(if h : u.1 ≤ d.1 ∧ d.1 - u.1 ≤ 3 then M u ⟨d.1 - u.1, by omega⟩ else 0)) =
          ∑ u : Fin (mi + 1), ∑ r : Fin 4, if r.1 + u.1 = d.1 then -(M u r) else 0 :=
        Finset.sum_congr rfl fun u _ ↦ by
          by_cases h : u.1 ≤ d.1 ∧ d.1 - u.1 ≤ 3
          · rw [dif_tB h, Finset.sum_eq_single (⟨d.1 - u.1, by omega⟩ : Fin 4)]
            · rw [if_tB (by dsimp only; omega)]
            · intro r _ hne; rw [if_fB (fun heq' ↦ hne (Fin.ext (by dsimp only; omega)))]
            · intro hn; exact absurd (Finset.mem_univ _) hn
          · rw [dif_fB h, neg_zero]; symm; exact Finset.sum_eq_zero fun r _ ↦ if_fB (by have := r.2; omega)
      rw [hL, hsum, ← hR]
  · -- j = 1
    rcases i with _ | _ | _ | mi
    · omega
    · let u0 : (SDR.singleComplex (R := R) 0 (Fin (1 - 0) → R)).X 0 := fun _ r ↦ γ ⟨r.1, by omega⟩
      have hp : (SDR.mergeZeroRight (diagSurjSDR R R 0 0 1 (by omega))
          (twoTermEquivZeroSDR 0 (LinearEquiv.refl R (Fin 2 → Fin 2 → R)))
          (fun _ ↦ 0) (fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, add_zero])).i 0 u0 =
          ((diagSurjSDR R R 0 0 1 (by omega)).i 0 u0, 0) :=
        mergeZeroRight_i R _ _ _ _ 0 u0
      have hrB00 : (rB.1 ⟨rfl⟩).2 0 0 = γ 0 := by
        have h1 : rB.1 ⟨rfl⟩ = (((kronRHomPolyPolyElim R 0 1).e 0).symm
            ((SDR.mergeZeroRight (diagSurjSDR R R 0 0 1 (by omega))
              (twoTermEquivZeroSDR 0 (LinearEquiv.refl R (Fin 2 → Fin 2 → R)))
              (fun _ ↦ 0) (fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, add_zero])).i 0 u0)).1 ⟨rfl⟩ := rfl
        rw [h1, hp]
        change (if h : (0 : Fin 2).1 < 1 then polyMulX R 1 (diagSurjIncl R R 0 1 (fun r ↦ γ ⟨r.1, by omega⟩) ⟨0, h⟩) 0
          else polyMulY R 1 (diagSurjIncl R R 0 1 (fun r ↦ γ ⟨r.1, by omega⟩) 0) 0) - 0 = γ 0
        simp [polyMulX, diagSurjIncl]
      change bPFromRPP R 1 1 rB ⟨rfl⟩ ⟨d.1, by have := d.2; omega⟩ 0 =
        (if h : 1 ≤ d.1 then (1 : ℤˣ) • γ ⟨d.1 - 1, by have := d.2; omega⟩ else 0)
      fin_cases d <;> simp [bPFromRPP, hrB00]
    · change bPFromRPP R 2 1 rB ⟨rfl⟩ ⟨d.1, by have := d.2; omega⟩ 0 =
        (if h : 1 ≤ d.1 then (1 : ℤˣ) • γ ⟨d.1 - 1, by have := d.2; omega⟩ else 0)
      fin_cases d <;> simp [bPFromRPP] <;> rfl
    · have hstep := kronRHomSDR_le_i_dual_poly R mi 1 (by dsimp [KronKind.grade]; omega)
        (fun r ↦ γ ⟨r.1, by dsimp [KronKind.grade] at *; omega⟩)
      have hr2 : rB.2 ⟨rfl⟩ = (-1 : ℤˣ) • ((kronRHomSDR_le R (.dual mi) (.poly 1)
          (by dsimp [KronKind.grade]; omega)).i 0 (fun _ r ↦ γ ⟨r.1, by dsimp [KronKind.grade] at *; omega⟩)).2 ⟨rfl⟩ := rfl
      let M : Fin (mi + 1) → Fin 3 → R := diagInjIncl R R mi 2 (fun r ↦ γ ⟨r.1, by omega⟩)
      have harg : negateIdx0 R 3 (Fin (mi + 1) → R) (fun k u ↦ -(-(bRPFromRPP R (mi + 3) 1 rB ⟨rfl⟩ k u))) =
          fun k u ↦ if hk : 1 ≤ k.1 then -(M u ⟨k.1 - 1, by omega⟩) else 0 := by
        funext k u
        rw [negateIdx0_apply]; dsimp only [bRPFromRPP]
        rw [hr2, hstep, Units.neg_smul, one_smul, Prod.neg_mk]
        dsimp only
        fin_cases k <;> simp [M]
      change diagInjProj R R 3 mi
        (negateIdx0 R 3 (Fin (mi + 1) → R) (fun k u ↦ -(-(bRPFromRPP R (mi + 3) 1 rB ⟨rfl⟩ k u)))) ⟨d.1, by omega⟩ =
        (if h : 1 ≤ d.1 then (-1 : ℤˣ) • γ ⟨d.1 - 1, by have := d.2; omega⟩ else 0)
      rw [harg]
      by_cases hd : 1 ≤ d.1
      · rw [dif_tB hd, Units.neg_smul, one_smul]
        have heq := congrFun (diagInjProj_incl R R mi 2 (fun r ↦ γ ⟨r.1, by omega⟩)) ⟨d.1 - 1, by have := d.2; omega⟩
        dsimp only [diagInjProj, LinearMap.coe_mk, AddHom.coe_mk] at heq ⊢
        rw [← heq, ← Finset.sum_neg_distrib]
        have hsum := Finset.sum_comm (s := (Finset.univ : Finset (Fin 4))) (t := (Finset.univ : Finset (Fin (mi + 1))))
          (f := fun r u ↦ if hr : 1 ≤ r.1 ∧ r.1 + u.1 = d.1 then -(M u ⟨r.1 - 1, by omega⟩) else 0)
        have hL : (∑ r : Fin 4, if h : r.1 ≤ d.1 ∧ d.1 - r.1 ≤ mi then
              if hk : 1 ≤ r.1 then -(M ⟨d.1 - r.1, by omega⟩ ⟨r.1 - 1, by omega⟩) else 0 else 0) =
            ∑ r : Fin 4, ∑ u : Fin (mi + 1), if hr : 1 ≤ r.1 ∧ r.1 + u.1 = d.1 then -(M u ⟨r.1 - 1, by omega⟩) else 0 :=
          Finset.sum_congr rfl fun r _ ↦ by
            by_cases h : r.1 ≤ d.1 ∧ d.1 - r.1 ≤ mi
            · rw [dif_tB h]
              by_cases hk : 1 ≤ r.1
              · rw [dif_tB hk, Finset.sum_eq_single (⟨d.1 - r.1, by omega⟩ : Fin (mi + 1))]
                · rw [dif_tB ⟨hk, by dsimp only; omega⟩]
                · intro u _ hne; rw [dif_fB (fun hr ↦ hne (Fin.ext (by dsimp only; omega)))]
                · intro hn; exact absurd (Finset.mem_univ _) hn
              · rw [dif_fB hk]; symm; exact Finset.sum_eq_zero fun u _ ↦ dif_fB (fun hr ↦ hk hr.1)
            · rw [dif_fB h]; symm; exact Finset.sum_eq_zero fun u _ ↦ dif_fB (by have := u.2; omega)
        have hR : (∑ u : Fin (mi + 1), -(if h : u.1 ≤ d.1 - 1 ∧ d.1 - 1 - u.1 ≤ 2 then M u ⟨d.1 - 1 - u.1, by omega⟩ else 0)) =
            ∑ u : Fin (mi + 1), ∑ r : Fin 4, if hr : 1 ≤ r.1 ∧ r.1 + u.1 = d.1 then -(M u ⟨r.1 - 1, by omega⟩) else 0 :=
          Finset.sum_congr rfl fun u _ ↦ by
            by_cases h : u.1 ≤ d.1 - 1 ∧ d.1 - 1 - u.1 ≤ 2
            · rw [dif_tB h, Finset.sum_eq_single (⟨d.1 - u.1, by omega⟩ : Fin 4)]
              · rw [dif_tB ⟨by dsimp only; omega, by dsimp only; omega⟩]
                exact congrArg (fun x ↦ -(M u x)) (Fin.ext (by dsimp only; omega))
              · intro r _ hne; rw [dif_fB (fun hr ↦ hne (Fin.ext (by dsimp only; omega)))]
              · intro hn; exact absurd (Finset.mem_univ _) hn
            · rw [dif_fB h, neg_zero]; symm; exact Finset.sum_eq_zero fun r _ ↦ dif_fB (by have := r.2; omega)
        rw [hL, hsum, ← hR]
      · rw [dif_fB hd]
        dsimp only [diagInjProj, LinearMap.coe_mk, AddHom.coe_mk]
        exact Finset.sum_eq_zero fun r _ ↦ by
          by_cases h : r.1 ≤ d.1 ∧ d.1 - r.1 ≤ mi
          · rw [dif_tB h, dif_fB (by omega)]
          · rw [dif_fB h]
  · -- j = 2
    rcases i with _ | _ | _ | mi
    · omega
    · omega
    · change bPFromRPP R 2 2 rB ⟨rfl⟩ ⟨d.1, by have := d.2; omega⟩ 0 =
        (if h : 2 ≤ d.1 then (1 : ℤˣ) • γ ⟨d.1 - 2, by have := d.2; omega⟩ else 0)
      fin_cases d <;> simp [bPFromRPP] <;> rfl
    · have hstep := kronRHomSDR_le_i_dual_poly R mi 0 (by dsimp [KronKind.grade]; omega)
        (fun r ↦ γ ⟨r.1, by dsimp [KronKind.grade] at *; omega⟩)
      have hr2 : rB.2 ⟨rfl⟩ = (-1 : ℤˣ) • ((kronRHomSDR_le R (.dual mi) (.poly 0)
          (by dsimp [KronKind.grade]; omega)).i 0 (fun _ r ↦ γ ⟨r.1, by dsimp [KronKind.grade] at *; omega⟩)).2 ⟨rfl⟩ := rfl
      let M : Fin (mi + 1) → Fin 2 → R := diagInjIncl R R mi 1 (fun r ↦ γ ⟨r.1, by omega⟩)
      have harg : negateIdx0 R 3 (Fin (mi + 1) → R) (fun k u ↦ -(-(bRPFromRPP R (mi + 3) 2 rB ⟨rfl⟩ k u))) =
          fun k u ↦ if hk : 2 ≤ k.1 then -(M u ⟨k.1 - 2, by omega⟩) else 0 := by
        funext k u
        rw [negateIdx0_apply]; dsimp only [bRPFromRPP]
        rw [hr2, hstep, Units.neg_smul, one_smul, Prod.neg_mk]
        dsimp only
        fin_cases k <;> simp [M]
      change diagInjProj R R 3 mi
        (negateIdx0 R 3 (Fin (mi + 1) → R) (fun k u ↦ -(-(bRPFromRPP R (mi + 3) 2 rB ⟨rfl⟩ k u)))) ⟨d.1, by omega⟩ =
        (if h : 2 ≤ d.1 then (-1 : ℤˣ) • γ ⟨d.1 - 2, by have := d.2; omega⟩ else 0)
      rw [harg]
      by_cases hd : 2 ≤ d.1
      · rw [dif_tB hd, Units.neg_smul, one_smul]
        have heq := congrFun (diagInjProj_incl R R mi 1 (fun r ↦ γ ⟨r.1, by omega⟩)) ⟨d.1 - 2, by have := d.2; omega⟩
        dsimp only [diagInjProj, LinearMap.coe_mk, AddHom.coe_mk] at heq ⊢
        rw [← heq, ← Finset.sum_neg_distrib]
        have hsum := Finset.sum_comm (s := (Finset.univ : Finset (Fin 4))) (t := (Finset.univ : Finset (Fin (mi + 1))))
          (f := fun r u ↦ if hr : 2 ≤ r.1 ∧ r.1 + u.1 = d.1 then -(M u ⟨r.1 - 2, by omega⟩) else 0)
        have hL : (∑ r : Fin 4, if h : r.1 ≤ d.1 ∧ d.1 - r.1 ≤ mi then
              if hk : 2 ≤ r.1 then -(M ⟨d.1 - r.1, by omega⟩ ⟨r.1 - 2, by omega⟩) else 0 else 0) =
            ∑ r : Fin 4, ∑ u : Fin (mi + 1), if hr : 2 ≤ r.1 ∧ r.1 + u.1 = d.1 then -(M u ⟨r.1 - 2, by omega⟩) else 0 :=
          Finset.sum_congr rfl fun r _ ↦ by
            by_cases h : r.1 ≤ d.1 ∧ d.1 - r.1 ≤ mi
            · rw [dif_tB h]
              by_cases hk : 2 ≤ r.1
              · rw [dif_tB hk, Finset.sum_eq_single (⟨d.1 - r.1, by omega⟩ : Fin (mi + 1))]
                · rw [dif_tB ⟨hk, by dsimp only; omega⟩]
                · intro u _ hne; rw [dif_fB (fun hr ↦ hne (Fin.ext (by dsimp only; omega)))]
                · intro hn; exact absurd (Finset.mem_univ _) hn
              · rw [dif_fB hk]; symm; exact Finset.sum_eq_zero fun u _ ↦ dif_fB (fun hr ↦ hk hr.1)
            · rw [dif_fB h]; symm; exact Finset.sum_eq_zero fun u _ ↦ dif_fB (by have := u.2; omega)
        have hR : (∑ u : Fin (mi + 1), -(if h : u.1 ≤ d.1 - 2 ∧ d.1 - 2 - u.1 ≤ 1 then M u ⟨d.1 - 2 - u.1, by omega⟩ else 0)) =
            ∑ u : Fin (mi + 1), ∑ r : Fin 4, if hr : 2 ≤ r.1 ∧ r.1 + u.1 = d.1 then -(M u ⟨r.1 - 2, by omega⟩) else 0 :=
          Finset.sum_congr rfl fun u _ ↦ by
            by_cases h : u.1 ≤ d.1 - 2 ∧ d.1 - 2 - u.1 ≤ 1
            · rw [dif_tB h, Finset.sum_eq_single (⟨d.1 - u.1, by omega⟩ : Fin 4)]
              · rw [dif_tB ⟨by dsimp only; omega, by dsimp only; omega⟩]
                exact congrArg (fun x ↦ -(M u x)) (Fin.ext (by dsimp only; omega))
              · intro r _ hne; rw [dif_fB (fun hr ↦ hne (Fin.ext (by dsimp only; omega)))]
              · intro hn; exact absurd (Finset.mem_univ _) hn
            · rw [dif_fB h, neg_zero]; symm; exact Finset.sum_eq_zero fun r _ ↦ dif_fB (by have := r.2; omega)
        rw [hL, hsum, ← hR]
      · rw [dif_fB hd]
        dsimp only [diagInjProj, LinearMap.coe_mk, AddHom.coe_mk]
        exact Finset.sum_eq_zero fun r _ ↦ by
          by_cases h : r.1 ≤ d.1 ∧ d.1 - r.1 ≤ mi
          · rw [dif_tB h, dif_fB (by omega)]
          · rw [dif_fB h]
  · -- j = mj + 3 (`i = mi + 3`, `mj ≤ mi`)
    rcases i with _ | _ | _ | mi
    · omega
    · omega
    · omega
    · have hrB1L : ∀ u : Fin (mi + 1), (rB.1 ⟨rfl⟩).1 u (Fin.last mj) =
          if hu : mj ≤ u.1 then γ ⟨u.1 - mj, by have := u.2; omega⟩ else 0 := fun u ↦ by
        rcases mj with _ | mj'
        · rw [dif_tB (Nat.zero_le _)]; exact congrArg γ (Fin.ext (by simp))
        · have hmjmi : mj' ≤ mi := by omega
          let u0 : (SDR.singleComplex (R := R) 0 (Fin (mi - mj') → R)).X 0 := fun _ r ↦ γ ⟨r.1, by omega⟩
          have hp : (SDR.mergeZeroRight (diagSurjSDR R R 0 mj' mi hmjmi)
              (twoTermEquivZeroSDR 0 (LinearEquiv.refl R (Fin (mi + 1) → Fin (mj' + 2) → R)))
              (fun _ ↦ 0) (fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, add_zero])).i 0 u0 =
              ((diagSurjSDR R R 0 mj' mi hmjmi).i 0 u0, 0) :=
            mergeZeroRight_i R _ _ _ _ 0 u0
          have h1 : rB.1 ⟨rfl⟩ = (((kronRHomDualDualElim R mi mj').e 0).symm
              ((SDR.mergeZeroRight (diagSurjSDR R R 0 mj' mi hmjmi)
                (twoTermEquivZeroSDR 0 (LinearEquiv.refl R (Fin (mi + 1) → Fin (mj' + 2) → R)))
                (fun _ ↦ 0) (fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, add_zero])).i 0 u0)).1 ⟨rfl⟩ := rfl
          rw [h1, hp]
          change (if hv : (Fin.last (mj' + 1)).1 < mj' + 1 then _ else
            0 + (if hu : 0 < u.1 then diagSurjIncl R R mj' mi (fun r ↦ γ ⟨r.1, by omega⟩) ⟨mj', by omega⟩ ⟨u.1 - 1, by have := u.2; omega⟩ else 0)) = _
          rw [dif_fB (by simp), zero_add]
          by_cases hu : mj' + 1 ≤ u.1
          · rw [dif_tB hu, dif_tB (by omega)]
            dsimp only [diagSurjIncl, LinearMap.coe_mk, AddHom.coe_mk]
            rw [dif_tB (by have := u.2; omega)]
            exact congrArg γ (Fin.ext (by dsimp only; omega))
          · rw [dif_fB hu]
            by_cases hu0 : 0 < u.1
            · rw [dif_tB hu0]; dsimp only [diagSurjIncl, LinearMap.coe_mk, AddHom.coe_mk]; rw [dif_fB (by omega)]
            · rw [dif_fB hu0]
      change diagInjProj R R 3 mi
        (negateIdx0 R 3 (Fin (mi + 1) → R) (fun k u ↦ -(-(bRPFromRPP R (mi + 3) (mj + 3) rB ⟨rfl⟩ k u)))) ⟨d.1, by omega⟩ =
        (if h : mj + 3 ≤ d.1 then (1 : ℤˣ) • γ ⟨d.1 - (mj + 3), by have := d.2; omega⟩ else 0)
      dsimp only [diagInjProj, negateIdx0, bRPFromRPP, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single (3 : Fin 4)]
      · simp only [show (3 : Fin 4).1 = 3 by rfl, show (3 : ℕ) ≠ 0 by omega, ↓reduceIte, neg_neg]
        by_cases hd : 3 ≤ d.1 ∧ d.1 - 3 ≤ mi
        · rw [dif_tB hd, hrB1L]
          have hsign : (KronKind.pPrimeKind (mi + 3)).deg.negOnePow = -1 := by
            dsimp [KronKind.pPrimeKind, KronKind.deg]
          rw [hsign]
          by_cases hmj : mj ≤ d.1 - 3
          · rw [dif_tB hmj, dif_tB (by omega)]; simp [Units.neg_smul]
            exact congrArg γ (Fin.ext (by dsimp only; omega))
          · rw [dif_fB hmj, dif_fB (by omega), smul_zero, neg_zero]
        · rw [dif_fB hd, dif_fB (by have := d.2; omega)]
      · intro r _ hne
        have hr3 : r.1 ≠ 3 := fun h3 ↦ hne (Fin.ext h3)
        by_cases h : r.1 ≤ d.1 ∧ d.1 - r.1 ≤ mi
        · rw [dif_tB h]; by_cases hr0 : r.1 = 0 <;> simp [hr0, hr3]
        · rw [dif_fB h]
      · intro hn; exact absurd (Finset.mem_univ _) hn

def splitTwistMergeToTwoTerm {C : GradedComplex R}
    {AX BX : ℤ → Type} [∀ s, AddCommGroup (AX s)] [∀ s, Module R (AX s)]
    [∀ s, AddCommGroup (BX s)] [∀ s, Module R (BX s)]
    (sp : SDR.SplitTwist C AX BX) (q : ℤ)
    {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (SA : SDR ⟨AX, sp.dA, sp.hdA⟩ (SDR.singleComplex (R := R) (q + 1) N))
    (SB : SDR ⟨BX, sp.dB, sp.hdB⟩ (SDR.singleComplex (R := R) q M))
    (f : M →ₗ[R] N) (hf : twistSingleMap q (SDR.mergedTwist SA SB sp.δ) = f) :
    SDR C (SDR.twoTermComplex (R := R) q f) :=
  ((splitTwistMerge R sp SA SB).trans
    (SDR.ofIso (twistSingleToTwoTermIso q (SDR.mergedTwist SA SB sp.δ)
      (SDR.mergedTwist_anti SA SB sp.δ sp.hδ)))).trans
    (SDR.ofIso (twoTermComplexIso q (LinearEquiv.refl R M) (LinearEquiv.refl R N)
      (fun x ↦ congrFun (congrArg DFunLike.coe hf) x)))

def gAPBPShiftIso (i : ℕ) :
    GradedIso (SDR.singleComplex (R := R) 1 ((Fin (i + 1) → R) × (Fin (i + 1) → R)))
      (SDR.singleComplex (R := R) (0 + 1) ((Fin (i + 1) → R) × (Fin (i + 1) → R))) where
  e _ :=
    { toFun := fun f h ↦ f ⟨by have := h.down; omega⟩
      invFun := fun g h ↦ g ⟨by have := h.down; omega⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  comm _ _ := rfl

lemma gABlock_htw_le (i j : ℕ) (hle : j ≤ i) :
    twistSingleMap 0 (SDR.mergedTwist ((gAPBPSDR R i j).trans (SDR.ofIso (gAPBPShiftIso R i)))
        (gRPPQuotSDR_le R i j hle) (splitGABlock R i j).δ) =
      rppToABMap R i j hle (((KronKind.pPrimeKind j).deg - (KronKind.pPrimeKind i).deg).negOnePow) := by
  apply LinearMap.ext; intro γ
  rw [twistSingleMap_mergedTwist R 0 ((gAPBPSDR R i j).trans (SDR.ofIso (gAPBPShiftIso R i)))
    (gRPPQuotSDR_le R i j hle) (splitGABlock R i j).δ γ]
  exact Prod.ext (funext fun d ↦ gABlock_twist_fst R i j hle γ d)
    (funext fun d ↦ gABlock_twist_snd R i j hle γ d)

/-- `gABlockSDR` in Case A (`j ≤ i`): retracts `gABlockComplex` onto
`singleComplex 1 (Fin (i + j + 1) → R)` with `.i 1` landing PURELY in `(aP, bP)` (`rPP = 0`)! -/
def gABlockSDR_le (i j : ℕ) (hle : j ≤ i) :
    SDR (gABlockComplex R i j) (SDR.singleComplex (R := R) 1 (Fin (i + j + 1) → R)) :=
  (splitTwistMergeToTwoTerm R (splitGABlock R i j) 0
      ((gAPBPSDR R i j).trans (SDR.ofIso (gAPBPShiftIso R i))) (gRPPQuotSDR_le R i j hle)
      (rppToABMap R i j hle (((KronKind.pPrimeKind j).deg - (KronKind.pPrimeKind i).deg).negOnePow))
      (gABlock_htw_le R i j hle)).trans
    (rppToABSDR R i j hle (((KronKind.pPrimeKind j).deg - (KronKind.pPrimeKind i).deg).negOnePow))

lemma merge_i_zero_right {A H_A B H_B : GradedComplex R} (SA : SDR A H_A) (SB : SDR B H_B)
    (δ : ∀ s, B.X s →ₗ[R] A.X (s + 1)) (hδ : ∀ s b, A.d (s + 1) (δ s b) + δ (s + 1) (B.d s b) = 0)
    (s : ℤ) (u : H_A.X s) :
    (SDR.merge SA SB δ hδ).i s (u, 0) = (SA.i s u, 0) := by
  change (SA.normalize.1.i s u - A.cast _ (SA.normalize.1.h (s + 1) (δ s (SB.normalize.1.i s 0))),
    SB.normalize.1.i s 0) = (SA.i s u, 0)
  rw [SA.normalize.2.1, SB.normalize.2.1, map_zero, map_zero, map_zero, map_zero, sub_zero]

lemma splitTwistMergeToTwoTerm_i_top {C : GradedComplex R}
    {AX BX : ℤ → Type} [∀ s, AddCommGroup (AX s)] [∀ s, Module R (AX s)]
    [∀ s, AddCommGroup (BX s)] [∀ s, Module R (BX s)]
    (sp : SDR.SplitTwist C AX BX) (q : ℤ)
    {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (SA : SDR ⟨AX, sp.dA, sp.hdA⟩ (SDR.singleComplex (R := R) (q + 1) N))
    (SB : SDR ⟨BX, sp.dB, sp.hdB⟩ (SDR.singleComplex (R := R) q M))
    (f : M →ₗ[R] N) (hf : twistSingleMap q (SDR.mergedTwist SA SB sp.δ) = f) (y : N) :
    (splitTwistMergeToTwoTerm R sp q SA SB f hf).i (q + 1) (0, fun _ ↦ y) =
      (sp.iso.e (q + 1)).symm (SA.i (q + 1) (fun _ ↦ y), 0) := by
  let u : (SDR.singleComplex (R := R) (q + 1) N).X (q + 1) := fun _ ↦ y
  have h1 : (splitTwistMergeToTwoTerm R sp q SA SB f hf).i (q + 1) (0, u) =
      (sp.iso.e (q + 1)).symm ((SDR.merge SA SB sp.δ sp.hδ).i (q + 1) (u, 0)) := by
    change (sp.iso.e (q + 1)).symm ((SDR.merge SA SB sp.δ sp.hδ).i (q + 1)
      ((twistSingleToTwoTermIso q (SDR.mergedTwist SA SB sp.δ)
          (SDR.mergedTwist_anti SA SB sp.δ sp.hδ)).e (q + 1) |>.symm
        ((twoTermComplexIso q (LinearEquiv.refl R M) (LinearEquiv.refl R N)
          (fun x ↦ congrFun (congrArg DFunLike.coe hf) x)).e (q + 1) |>.symm (0, u)))) = _
    congr 1
  exact h1.trans (congrArg (sp.iso.e (q + 1)).symm (merge_i_zero_right R SA SB sp.δ sp.hδ (q + 1) u))

lemma splitTwistMergeToTwoTerm_trans_i_one {C : GradedComplex R}
    {AX BX : ℤ → Type} [∀ s, AddCommGroup (AX s)] [∀ s, Module R (AX s)]
    [∀ s, AddCommGroup (BX s)] [∀ s, Module R (BX s)]
    (sp : SDR.SplitTwist C AX BX)
    {M N K : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup K] [Module R K]
    (SA : SDR ⟨AX, sp.dA, sp.hdA⟩ (SDR.singleComplex (R := R) (0 + 1) N))
    (SB : SDR ⟨BX, sp.dB, sp.hdB⟩ (SDR.singleComplex (R := R) 0 M))
    (f : M →ₗ[R] N) (hf : twistSingleMap 0 (SDR.mergedTwist SA SB sp.δ) = f)
    (S2 : SDR (SDR.twoTermComplex (R := R) 0 f) (SDR.singleComplex (R := R) 1 K))
    (k : K) (y : N) (hx : S2.i 1 (fun _ ↦ k) = (0, fun _ ↦ y)) :
    ((splitTwistMergeToTwoTerm R sp 0 SA SB f hf).trans S2).i 1 (fun _ ↦ k) =
      (sp.iso.e 1).symm (SA.i 1 (fun _ ↦ y), 0) := by
  exact (sdr_trans_i R (splitTwistMergeToTwoTerm R sp 0 SA SB f hf) S2 1 (fun _ ↦ k)).trans
    ((congrArg ((splitTwistMergeToTwoTerm R sp 0 SA SB f hf).i 1) hx).trans
      (splitTwistMergeToTwoTerm_i_top R sp 0 SA SB f hf y))

lemma splitGABlock_iso_symm (i j : ℕ) (s : ℤ)
    (x : ((⟨GAPBPX R i, (splitGABlock R i j).dA, (splitGABlock R i j).hdA⟩ : GradedComplex R).twist
      ⟨(kronRHomComplex R (.pPrimeKind i) (.pPrimeKind j)).X, (splitGABlock R i j).dB, (splitGABlock R i j).hdB⟩
      (splitGABlock R i j).δ (splitGABlock R i j).hδ).X s) :
    ((splitGABlock R i j).iso.e s).symm x = x := rfl

/-- Explicit formula for `gABlockSDR_le.i 1`: lands PURELY in `(aP, bP)` with `rPP = 0`! -/
lemma gABlockSDR_le_i_eq (i j : ℕ) (hle : j ≤ i) (c : Fin (i + j + 1) → R) :
    (gABlockSDR_le R i j hle).i 1 (fun _ ↦ c) =
      ((gAPBPSDR R i j).i 1 (fun _ ↦
        (fun r ↦ if h : i - j + 1 ≤ r.1 then c ⟨r.1 + j, by have := r.2; omega⟩ else 0,
         fun r ↦ -(c ⟨r.1, by have := r.2; omega⟩))), 0) := by
  rw [gABlockSDR_le]
  have h1 := (splitTwistMergeToTwoTerm_trans_i_one R (splitGABlock R i j)
      ((gAPBPSDR R i j).trans (SDR.ofIso (gAPBPShiftIso R i))) (gRPPQuotSDR_le R i j hle)
      (rppToABMap R i j hle _) (gABlock_htw_le R i j hle) (rppToABSDR R i j hle _) c
      (fun r ↦ if h : i - j + 1 ≤ r.1 then c ⟨r.1 + j, by have := r.2; omega⟩ else 0,
       fun r ↦ -(c ⟨r.1, by have := r.2; omega⟩)) rfl).trans
    (splitGABlock_iso_symm R i j 1 _)
  rw [h1]
  exact Prod.ext (sdr_trans_i R (gAPBPSDR R i j) (SDR.ofIso (gAPBPShiftIso R i)) 1 _) rfl

/-- `gRel2ASDR` in Case A (`j ≤ i`): merged twist is literally `LinearEquiv.refl R (Fin (i + j + 1) → R)`! -/
def gRel2ASDR_le (i j : ℕ) (hle : j ≤ i) :
    SDR (gRel2AComplex R i j) (GradedComplex.zero R) := by
  let sH := gRel2PSDR R i j
  let sB := gABlockSDR_le R i j hle
  refine splitTwistMergeEquivZero R (splitGRel2A R i j) 1 sH sB
    (LinearEquiv.refl R (Fin (i + j + 1) → R)) ?_
  apply LinearMap.ext; intro c
  have htw := twistSingleMap_mergedTwist R 1 sH sB (splitGRel2A R i j).δ c
  rw [htw]
  let incl : (Fin (i + j + 1) → R) → ((Fin (i + 1) → R) × (Fin (i + 1) → R)) := fun c ↦
    (fun r ↦ if h : i - j + 1 ≤ r.1 then c ⟨r.1 + j, by have := r.2; omega⟩ else 0,
     fun r ↦ -(c ⟨r.1, by have := r.2; omega⟩))
  have hi : sB.i 1 (fun _ ↦ c) = ((gAPBPSDR R i j).i 1 (fun _ ↦ incl c), 0) :=
    gABlockSDR_le_i_eq R i j hle c
  rw [hi, gRel2P_twist_AB_eq]
  funext d
  dsimp only [abToRel2Map, incl, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.refl_toLinearMap, LinearMap.id_apply]
  by_cases h2 : d.1 < i + 1
  · rw [dif_tB h2]
    by_cases h1 : j ≤ d.1 ∧ d.1 - j < i + 1
    · rw [dif_tB h1, dif_fB (by omega)]; simp
    · rw [dif_fB h1]; simp
  · have h1 : j ≤ d.1 ∧ d.1 - j < i + 1 := by have := d.2; omega
    rw [dif_tB h1, dif_fB h2, dif_tB (by omega), sub_zero]
    exact congrArg c (Fin.ext (by dsimp only; omega))

/-! ### 3.5 Case B (`i < j`): `gapBlockEquiv`, `gABlockSDR_gt`, and `gRel2ASDR_gt` -/

/-- Block-matrix linear equivalence for Case B (`i < j`):
any linear map `F : ((Fin (i+1) → R)² × (Fin (j-i-1) → R)) →ₗ[R] (Fin (i+j+1) → R)`
whose `(A, B)`-block is `abToRel2Map R i j` and whose gap block (`i+1 ≤ d < j`) on `(0, γ)`
is `-(γ ⟨j - 1 - d, _⟩)` is automatically a `LinearEquiv`! -/
def gapBlockEquiv (i j : ℕ) (hlt : i < j)
    (F : (((Fin (i + 1) → R) × (Fin (i + 1) → R)) × (Fin (j - i - 1) → R)) →ₗ[R]
      (Fin (i + j + 1) → R))
    (hAB : ∀ ab, F (ab, 0) = abToRel2Map R i j ab)
    (hGap : ∀ γ (d : Fin (i + j + 1)) (hlo : i + 1 ≤ d.1) (hhi : d.1 < j),
      F ((0, 0), γ) d = -(γ ⟨j - 1 - d.1, by omega⟩)) :
    (((Fin (i + 1) → R) × (Fin (i + 1) → R)) × (Fin (j - i - 1) → R)) ≃ₗ[R]
      (Fin (i + j + 1) → R) :=
  let gInv : (Fin (i + j + 1) → R) → (((Fin (i + 1) → R) × (Fin (i + 1) → R)) × (Fin (j - i - 1) → R)) :=
    fun y ↦
      let γ : Fin (j - i - 1) → R := fun r ↦ -(y ⟨j - 1 - r.1, by have := r.2; omega⟩)
      let fy := F ((0, 0), γ)
      ((fun r ↦ y ⟨j + r.1, by have := r.2; omega⟩ - fy ⟨j + r.1, by have := r.2; omega⟩,
        fun r ↦ fy ⟨r.1, by have := r.2; omega⟩ - y ⟨r.1, by have := r.2; omega⟩),
       γ)
  { toFun := F
    invFun := gInv
    map_add' := F.map_add
    map_smul' := F.map_smul
    left_inv := fun ⟨⟨A, B⟩, γ⟩ ↦ by
      have hdecomp : F ((A, B), γ) = abToRel2Map R i j (A, B) + F ((0, 0), γ) := by
        have hsum : ((A, B), γ) = (((A, B), 0) : ((Fin (i + 1) → R) × (Fin (i + 1) → R)) × (Fin (j - i - 1) → R)) +
            ((0, 0), γ) := Prod.ext (Prod.ext (by simp) (by simp)) (by simp)
        calc F ((A, B), γ) = F (((A, B), 0) + ((0, 0), γ)) := congrArg F hsum
          _ = abToRel2Map R i j (A, B) + F ((0, 0), γ) := by rw [map_add, hAB]
      have hγ : (gInv (F ((A, B), γ))).2 = γ := by
        funext r
        dsimp only [gInv]; rw [hdecomp, Pi.add_apply]
        have h0 : abToRel2Map R i j (A, B) ⟨j - 1 - r.1, by have := r.2; omega⟩ = 0 := by
          dsimp only [abToRel2Map, LinearMap.coe_mk, AddHom.coe_mk]
          rw [dif_fB (by have := r.2; omega), dif_fB (by have := r.2; omega), sub_self]
        rw [h0, zero_add, hGap γ _ (by have := r.2; dsimp only; omega) (by have := r.2; dsimp only; omega), neg_neg]
        exact congrArg γ (Fin.ext (by have := r.2; dsimp only; omega))
      refine Prod.ext (Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ ?_)) hγ
      · change F ((A, B), γ) ⟨j + r.1, by have := r.2; omega⟩ -
            F ((0, 0), (gInv (F ((A, B), γ))).2) ⟨j + r.1, by have := r.2; omega⟩ = A r
        rw [hγ, hdecomp, Pi.add_apply]
        dsimp only [abToRel2Map, LinearMap.coe_mk, AddHom.coe_mk]
        rw [dif_tB (by have := r.2; omega), dif_fB (by omega), sub_zero]
        have hr : (⟨j + r.1 - j, by have := r.2; omega⟩ : Fin (i + 1)) = r := Fin.ext (by dsimp only; omega)
        rw [hr]; ring
      · change F ((0, 0), (gInv (F ((A, B), γ))).2) ⟨r.1, by have := r.2; omega⟩ -
            F ((A, B), γ) ⟨r.1, by have := r.2; omega⟩ = B r
        rw [hγ, hdecomp, Pi.add_apply]
        dsimp only [abToRel2Map, LinearMap.coe_mk, AddHom.coe_mk]
        rw [dif_fB (by have := r.2; omega), dif_tB r.2, zero_sub]; ring
    right_inv := fun y ↦ by
      funext d
      have hdecomp : F (gInv y) = abToRel2Map R i j (gInv y).1 + F ((0, 0), (gInv y).2) := by
        have hsum : gInv y = (((gInv y).1, 0) : ((Fin (i + 1) → R) × (Fin (i + 1) → R)) × (Fin (j - i - 1) → R)) +
            ((0, 0), (gInv y).2) := Prod.ext (Prod.ext (by simp) (by simp)) (by simp)
        calc F (gInv y) = F (((gInv y).1, 0) + ((0, 0), (gInv y).2)) := congrArg F hsum
          _ = abToRel2Map R i j (gInv y).1 + F ((0, 0), (gInv y).2) := by rw [map_add, hAB]
      rw [hdecomp, Pi.add_apply]
      by_cases h1 : d.1 < i + 1
      · dsimp only [abToRel2Map, gInv, LinearMap.coe_mk, AddHom.coe_mk]
        rw [dif_fB (by omega), dif_tB h1, zero_sub]; ring
      · by_cases h2 : d.1 < j
        · have hab0 : abToRel2Map R i j (gInv y).1 d = 0 := by
            dsimp only [abToRel2Map, LinearMap.coe_mk, AddHom.coe_mk]
            rw [dif_fB (by omega), dif_fB h1, sub_self]
          rw [hab0, zero_add, hGap (gInv y).2 d (by omega) h2]
          dsimp only [gInv]; rw [neg_neg]
          exact congrArg y (Fin.ext (by dsimp only; omega))
        · dsimp only [abToRel2Map, gInv, LinearMap.coe_mk, AddHom.coe_mk]
          have h1' : j ≤ d.1 ∧ d.1 - j < i + 1 := by have := d.2; omega
          rw [dif_tB h1', dif_fB h1, sub_zero]
          have hd' : (⟨j + (d.1 - j), by have := d.2; omega⟩ : Fin (i + j + 1)) = d :=
            Fin.ext (by dsimp only; omega)
          rw [hd']; ring }

def gRPPQuotSDR_gt (i j : ℕ) (hlt : i < j) :
    SDR (gRPPQuotComplex R i j) (SDR.singleComplex (R := R) 1 (Fin (j - i - 1) → R)) :=
  have hgt_R : (KronKind.pPrimeKind j).grade < (KronKind.pPrimeKind i).grade := by
    rw [KronKind.grade_pPrimeKind, KronKind.grade_pPrimeKind]; omega
  ((SDR.ofIso (gRPPQuotIso R i j)).trans (kronRHomSDR_gt R (.pPrimeKind i) (.pPrimeKind j) hgt_R)).trans
    (SDR.ofIso (singleComplexIso 1 (finFunCongr R R (by rw [KronKind.grade_pPrimeKind, KronKind.grade_pPrimeKind]; omega))))

def splitTwistMergeSameDeg {C : GradedComplex R}
    {AX BX : ℤ → Type} [∀ s, AddCommGroup (AX s)] [∀ s, Module R (AX s)]
    [∀ s, AddCommGroup (BX s)] [∀ s, Module R (BX s)]
    (sp : SDR.SplitTwist C AX BX) (q : ℤ)
    {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (SA : SDR ⟨AX, sp.dA, sp.hdA⟩ (SDR.singleComplex (R := R) q M))
    (SB : SDR ⟨BX, sp.dB, sp.hdB⟩ (SDR.singleComplex (R := R) q N)) :
    SDR C (SDR.singleComplex (R := R) q (M × N)) :=
  let eProd : GradedIso
      ((SDR.singleComplex (R := R) q M).twist
        (SDR.singleComplex (R := R) q N)
        (SDR.mergedTwist SA SB sp.δ)
        (SDR.mergedTwist_anti SA SB sp.δ sp.hδ))
      (SDR.singleComplex (R := R) q (M × N)) :=
    { e := fun _ ↦
        { toFun := fun x h ↦ (x.1 h, x.2 h)
          invFun := fun fg ↦ (fun h ↦ (fg h).1, fun h ↦ (fg h).2)
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      comm := fun s ⟨f, g⟩ ↦ funext fun h ↦ by
        have hs1 : s + 1 = q := h.down
        have hg0 : g = 0 := funext fun h' ↦ by have := h'.down; omega
        change (0 : M × N) = ((0 + SDR.mergedTwist SA SB sp.δ s g) h, 0)
        rw [hg0, map_zero, add_zero]; rfl }
  (splitTwistMerge R sp SA SB).trans (SDR.ofIso eProd)

/-- `gABlockSDR` in Case B (`i < j`): both `(aP, bP)` and `rPP` live in degree `1`, so their
merged twist is identically `0`! -/
def gABlockSDR_gt (i j : ℕ) (hlt : i < j) :
    SDR (gABlockComplex R i j)
      (SDR.singleComplex (R := R) 1 (((Fin (i + 1) → R) × (Fin (i + 1) → R)) × (Fin (j - i - 1) → R))) :=
  splitTwistMergeSameDeg R (splitGABlock R i j) 1 (gAPBPSDR R i j) (gRPPQuotSDR_gt R i j hlt)

lemma gAPBPSDR_h_snd_zero (j : ℕ) (δr : (gAPBPSubComplex R 0 j).X (1 + 1)) (k : Fin 3) (u : Fin 3) :
    ((gAPBPSDR R 0 j).h (1 + 1) δr).2.1 ⟨rfl⟩ k u =
      diagSurjSec R R 2 3 (by omega)
        (transposeFin R R 4 2 (negateIdx0 R 3 (Fin 2 → R) (-(δr.2.2 ⟨rfl⟩)))) u k := by
  let x : (SDR.twoTermComplex (R := R) (1 - 0) (leftSymKronOp R 3 (.poly 2))).X (1 + 1) := (δr.2.1, -δr.2.2)
  have h1 : ((gAPBPSDR R 0 j).h (1 + 1) δr).2.1 =
      ((leftSymKronSDR R 1 3 (.poly 2) (by dsimp [KronKind.grade]; omega)).h (1 + 1) x).1 := by
    rw [gAPBPSDR, sdr_trans_ofIso_h, sdr_ofIso_trans_h]
    change (((leftSymKronSDR R 1 3 (.poly 2) (by dsimp [KronKind.grade]; omega)).trans
      (SDR.ofIso (singleComplexIso 1 (finFunCongr R R (by decide))))).h (1 + 1) x).1 = _
    rw [sdr_trans_ofIso_h]
  have h2 : ((leftSymKronSDR R 1 3 (.poly 2) (by dsimp [KronKind.grade]; omega)).h (1 + 1) x).1 ⟨rfl⟩ k u =
      diagSurjSec R R 2 3 (by omega)
        (transposeFin R R 4 2 (negateIdx0 R 3 (Fin 2 → R) (-(δr.2.2 ⟨rfl⟩)))) u k := by
    have hdef : leftSymKronSDR R 1 3 (.poly 2) (by dsimp [KronKind.grade]; omega) =
        ((SDR.ofIso
          ({ e := fun _ ↦
              { toFun := fun p ↦ (fun h ↦ p.1 ⟨by have := h.down; omega⟩, fun h ↦ p.2 ⟨by have := h.down; omega⟩)
                invFun := fun p ↦ (fun h ↦ p.1 ⟨by have := h.down; omega⟩, fun h ↦ p.2 ⟨by have := h.down; omega⟩)
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl
                map_add' := fun _ _ ↦ rfl
                map_smul' := fun _ _ ↦ rfl }
             comm := fun _ _ ↦ rfl } :
            GradedIso (SDR.twoTermComplex (R := R) (1 - 0) (leftSymKronOp R 3 (.poly 2)))
              (SDR.twoTermComplex (R := R) 1 (leftSymPolyOp R R 3 2)))).trans
          (leftSymPolySDR R R 1 3 2 (by omega))).trans
          (SDR.ofIso (singleComplexIso 1 (finFunCongr R R (by decide)))) := rfl
    rw [hdef, sdr_trans_ofIso_h, sdr_ofIso_trans_h, leftSymPolySDR, sdr_ofIso_trans_h]
    rfl
  exact (congrFun (congrFun (congrFun h1 ⟨rfl⟩) k) u).trans h2

lemma gAPBPSDR_h_snd_one (j : ℕ) (δr : (gAPBPSubComplex R 1 j).X (1 + 1)) (k : Fin 3) (u : Fin 2) :
    ((gAPBPSDR R 1 j).h (1 + 1) δr).2.1 ⟨rfl⟩ k u =
      diagSurjSec R R 1 3 (by omega)
        (transposeFin R R 4 1 (negateIdx0 R 3 (Fin 1 → R) (-(δr.2.2 ⟨rfl⟩)))) u k := by
  let x : (SDR.twoTermComplex (R := R) (1 - 0) (leftSymKronOp R 3 (.poly 1))).X (1 + 1) := (δr.2.1, -δr.2.2)
  have h1 : ((gAPBPSDR R 1 j).h (1 + 1) δr).2.1 =
      ((leftSymKronSDR R 1 3 (.poly 1) (by dsimp [KronKind.grade]; omega)).h (1 + 1) x).1 := by
    rw [gAPBPSDR, sdr_trans_ofIso_h, sdr_ofIso_trans_h]
    change (((leftSymKronSDR R 1 3 (.poly 1) (by dsimp [KronKind.grade]; omega)).trans
      (SDR.ofIso (singleComplexIso 1 (finFunCongr R R (by decide))))).h (1 + 1) x).1 = _
    rw [sdr_trans_ofIso_h]
  have h2 : ((leftSymKronSDR R 1 3 (.poly 1) (by dsimp [KronKind.grade]; omega)).h (1 + 1) x).1 ⟨rfl⟩ k u =
      diagSurjSec R R 1 3 (by omega)
        (transposeFin R R 4 1 (negateIdx0 R 3 (Fin 1 → R) (-(δr.2.2 ⟨rfl⟩)))) u k := by
    have hdef : leftSymKronSDR R 1 3 (.poly 1) (by dsimp [KronKind.grade]; omega) =
        ((SDR.ofIso
          ({ e := fun _ ↦
              { toFun := fun p ↦ (fun h ↦ p.1 ⟨by have := h.down; omega⟩, fun h ↦ p.2 ⟨by have := h.down; omega⟩)
                invFun := fun p ↦ (fun h ↦ p.1 ⟨by have := h.down; omega⟩, fun h ↦ p.2 ⟨by have := h.down; omega⟩)
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl
                map_add' := fun _ _ ↦ rfl
                map_smul' := fun _ _ ↦ rfl }
             comm := fun _ _ ↦ rfl } :
            GradedIso (SDR.twoTermComplex (R := R) (1 - 0) (leftSymKronOp R 3 (.poly 1)))
              (SDR.twoTermComplex (R := R) 1 (leftSymPolyOp R R 3 1)))).trans
          (leftSymPolySDR R R 1 3 1 (by omega))).trans
          (SDR.ofIso (singleComplexIso 1 (finFunCongr R R (by decide)))) := rfl
    rw [hdef, sdr_trans_ofIso_h, sdr_ofIso_trans_h, leftSymPolySDR, sdr_ofIso_trans_h]
    rfl
  exact (congrFun (congrFun (congrFun h1 ⟨rfl⟩) k) u).trans h2

lemma merge_i_zero_left_single1 {A B : GradedComplex R} {M N : Type}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (SA : SDR A (SDR.singleComplex (R := R) 1 M)) (SB : SDR B (SDR.singleComplex (R := R) 1 N))
    (δ : ∀ s, B.X s →ₗ[R] A.X (s + 1)) (hδ : ∀ s b, A.d (s + 1) (δ s b) + δ (s + 1) (B.d s b) = 0)
    (v : (SDR.singleComplex (R := R) 1 N).X 1) :
    ∃ u : M, (SDR.merge SA SB δ hδ).i 1 (0, v) =
      ((-(SA.h (1 + 1) (δ 1 (SB.i 1 v)) : A.X 1), SB.i 1 v) : (A.twist B δ hδ).X 1) +
        (SA.i 1 (fun _ ↦ u), 0) := by
  let x := δ 1 (SB.i 1 v)
  have hq2 : x - SA.i (1 + 1) (SA.p (1 + 1) x) = x := by
    have hp0 : SA.p (1 + 1) x = 0 := funext fun h ↦ by have := h.down; omega
    rw [hp0, map_zero, sub_zero]
  let y : A.X 1 := SA.h (1 + 1) x
  let u : M := SA.p 1 y ⟨rfl⟩
  refine ⟨u, ?_⟩
  have hcast : A.cast (s := (1 : ℤ) + 1 - 1) (t := 1) rfl (SA.normalize.1.h (1 + 1) x) =
      y - SA.i 1 (fun _ ↦ u) := by
    change A.cast (s := (1 : ℤ) + 1 - 1) (t := 1) rfl
        (SA.h (1 + 1) (x - SA.i (1 + 1) (SA.p (1 + 1) x)) -
          SA.i ((1 + 1) - 1) (SA.p ((1 + 1) - 1) (SA.h (1 + 1) (x - SA.i (1 + 1) (SA.p (1 + 1) x))))) = _
    rw [hq2, map_sub]
    have hy : A.cast (s := (1 : ℤ) + 1 - 1) (t := 1) rfl (SA.h (1 + 1) x) = y := rfl
    have hi1 : A.cast (s := (1 : ℤ) + 1 - 1) (t := 1) rfl (SA.i ((1 + 1) - 1) (SA.p ((1 + 1) - 1) (SA.h (1 + 1) x))) =
        SA.i 1 (fun _ ↦ u) := by
      change SA.i 1 (SA.p 1 y) = SA.i 1 (fun _ ↦ SA.p 1 y ⟨rfl⟩)
      exact congrArg (SA.i 1) (funext fun h ↦ rfl)
    rw [hy, hi1]
  change (SA.normalize.1.i 1 0 - A.cast (s := (1 : ℤ) + 1 - 1) (t := 1) rfl (SA.normalize.1.h (1 + 1) (δ 1 (SB.normalize.1.i 1 v))),
    SB.normalize.1.i 1 v) = (-y + SA.i 1 (fun _ ↦ u), SB.i 1 v + 0)
  rw [SA.normalize.2.1, SB.normalize.2.1, map_zero, zero_sub, add_zero]
  change (-(A.cast (s := (1 : ℤ) + 1 - 1) (t := 1) rfl (SA.normalize.1.h (1 + 1) x)), SB.i 1 v) = _
  rw [hcast, neg_sub, sub_eq_add_neg, add_comm]

lemma splitTwistMergeSameDeg_i_left {C : GradedComplex R}
    {AX BX : ℤ → Type} [∀ s, AddCommGroup (AX s)] [∀ s, Module R (AX s)]
    [∀ s, AddCommGroup (BX s)] [∀ s, Module R (BX s)]
    (sp : SDR.SplitTwist C AX BX) (q : ℤ)
    {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (SA : SDR ⟨AX, sp.dA, sp.hdA⟩ (SDR.singleComplex (R := R) q M))
    (SB : SDR ⟨BX, sp.dB, sp.hdB⟩ (SDR.singleComplex (R := R) q N)) (m : M) :
    (splitTwistMergeSameDeg R sp q SA SB).i q (fun _ ↦ (m, 0)) =
      (sp.iso.e q).symm (SA.i q (fun _ ↦ m), 0) := by
  let u : (SDR.singleComplex (R := R) q M).X q := fun _ ↦ m
  have h1 : (splitTwistMergeSameDeg R sp q SA SB).i q (fun _ ↦ (m, 0)) =
      (sp.iso.e q).symm ((SDR.merge SA SB sp.δ sp.hδ).i q (u, 0)) := rfl
  exact h1.trans (congrArg (sp.iso.e q).symm (merge_i_zero_right R SA SB sp.δ sp.hδ q u))

lemma splitTwistMergeSameDeg_i_right_single1 {C : GradedComplex R}
    {AX BX : ℤ → Type} [∀ s, AddCommGroup (AX s)] [∀ s, Module R (AX s)]
    [∀ s, AddCommGroup (BX s)] [∀ s, Module R (BX s)]
    (sp : SDR.SplitTwist C AX BX)
    {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (SA : SDR ⟨AX, sp.dA, sp.hdA⟩ (SDR.singleComplex (R := R) 1 M))
    (SB : SDR ⟨BX, sp.dB, sp.hdB⟩ (SDR.singleComplex (R := R) 1 N)) (n : N) :
    ∃ u : M, (splitTwistMergeSameDeg R sp 1 SA SB).i 1 (fun _ ↦ (0, n)) =
      (sp.iso.e 1).symm
        (((-(SA.h (1 + 1) (sp.δ 1 (SB.i 1 (fun _ ↦ n))) : AX 1), SB.i 1 (fun _ ↦ n)) : AX 1 × BX 1) +
         (SA.i 1 (fun _ ↦ u), 0)) := by
  obtain ⟨u, hu⟩ := merge_i_zero_left_single1 R SA SB sp.δ sp.hδ (fun _ ↦ n)
  refine ⟨u, ?_⟩
  have h1 : (splitTwistMergeSameDeg R sp 1 SA SB).i 1 (fun _ ↦ (0, n)) =
      (sp.iso.e 1).symm ((SDR.merge SA SB sp.δ sp.hδ).i 1 (0, fun _ ↦ n)) := rfl
  exact h1.trans (congrArg (sp.iso.e 1).symm hu)

lemma gABlockSDR_gt_i_left (i j : ℕ) (hlt : i < j)
    (ab : (Fin (i + 1) → R) × (Fin (i + 1) → R)) :
    (gABlockSDR_gt R i j hlt).i 1 (fun _ ↦ (ab, 0)) = ((gAPBPSDR R i j).i 1 (fun _ ↦ ab), 0) := by
  rw [gABlockSDR_gt]
  have h1 := (splitTwistMergeSameDeg_i_left R (splitGABlock R i j) 1 (gAPBPSDR R i j) (gRPPQuotSDR_gt R i j hlt) ab).trans
    (splitGABlock_iso_symm R i j 1 _)
  rw [h1]

lemma gABlockSDR_gt_i_right (i j : ℕ) (hlt : i < j) (γ : Fin (j - i - 1) → R) :
    let rB := (gRPPQuotSDR_gt R i j hlt).i 1 (fun _ ↦ γ)
    let abH : GAPBPX R i 1 := -(((gAPBPSDR R i j).h (1 + 1) ((splitGABlock R i j).δ 1 rB) : GAPBPX R i 1))
    ∃ uCorr : (Fin (i + 1) → R) × (Fin (i + 1) → R),
      (gABlockSDR_gt R i j hlt).i 1 (fun _ ↦ (0, γ)) =
        (abH, rB) + ((gAPBPSDR R i j).i 1 (fun _ ↦ uCorr), 0) := by
  intro rB abH
  obtain ⟨uCorr, huCorr⟩ :=
    splitTwistMergeSameDeg_i_right_single1 R (splitGABlock R i j) (gAPBPSDR R i j) (gRPPQuotSDR_gt R i j hlt) γ
  refine ⟨uCorr, ?_⟩
  rw [gABlockSDR_gt]
  have h1 := huCorr.trans (splitGABlock_iso_symm R i j 1 _)
  rw [h1]
  dsimp only [abH, rB]
  rfl

lemma gRel2A_gap_eq_2 (hlt : 0 < 2) (γ : Fin (2 - 0 - 1) → R) (d : Fin (0 + 2 + 1))
    (hlo : 0 + 1 ≤ d.1) (hhi : d.1 < 2) :
    let rB := (gRPPQuotSDR_gt R 0 2 hlt).i 1 (fun _ ↦ γ)
    let δr := (splitGABlock R 0 2).δ 1 rB
    let abH : GAPBPX R 0 1 := -(((gAPBPSDR R 0 2).h (1 + 1) δr : GAPBPX R 0 1))
    (gRel2PSDR R 0 2).p (1 + 1) ((splitGRel2A R 0 2).δ 1 (abH, rB)) ⟨rfl⟩ d =
      -(γ ⟨2 - 1 - d.1, by omega⟩) := by
  intro rB δr abH
  have hδr : δr =
      ((fun h k u ↦ aPFromRPP R 0 2 rB h k u, fun h k u ↦ -(aRPFromRPP R 0 2 rB h k u)),
       (fun h k u ↦ bPFromRPP R 0 2 rB h k u, fun h k u ↦ -(bRPFromRPP R 0 2 rB h k u))) :=
    splitGABlock_δ_eq R 0 2 1 rB
  rw [splitGRel2A_δ_eq]
  have hd1 : d.1 = 1 := by omega
  let u1 : (SDR.singleComplex (R := R) 1 (Fin (1 - 0) → R)).X 1 := fun _ r ↦ γ ⟨r.1, by omega⟩
  have hp : (SDR.mergeZeroRight (diagSurjOpInjSDR R R 0 1 0 (by omega))
      (twoTermEquivZeroSDR 0 (LinearEquiv.refl R (Fin 3 → Fin 1 → R)))
      (fun _ ↦ 0) (fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, add_zero])).i 1 u1 =
      ((diagSurjOpInjSDR R R 0 1 0 (by omega)).i 1 u1, 0) :=
    mergeZeroRight_i R _ _ _ _ 1 u1
  have hrB2 : rB.2 ⟨rfl⟩ = (fun _ _ ↦ 0, fun k _ ↦ if k.1 < 1 then γ 0 else 0) := by
    have h1 : rB.2 ⟨rfl⟩ = (1 : ℤˣ) • (((kronRHomPolyPolyElim R 1 0).e 1).symm
        ((SDR.mergeZeroRight (diagSurjOpInjSDR R R 0 1 0 (by omega))
          (twoTermEquivZeroSDR 0 (LinearEquiv.refl R (Fin 3 → Fin 1 → R)))
          (fun _ ↦ 0) (fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, add_zero])).i 1 u1)).2 ⟨rfl⟩ := rfl
    rw [h1, hp, one_smul]
    refine Prod.ext (funext fun _ ↦ funext fun _ ↦ rfl) (funext fun k ↦ funext fun v ↦ ?_)
    change (if hk : k.1 < 1 then diagSurjInjSec R R 1 0 (fun r ↦ γ ⟨r.1, by omega⟩) ⟨k.1, hk⟩ v + 0 else 0) = _
    fin_cases k <;> fin_cases v <;> simp [diagSurjInjSec]
  have hbR : ∀ (k : Fin 4) (u : Fin 2), -(δr.2.2 ⟨rfl⟩ k u) =
      if k.1 = 2 ∧ u.1 = 0 then -(γ 0) else 0 := fun k u ↦ by
    rw [hδr]; dsimp only [bRPFromRPP]; rw [neg_neg, hrB2]
    fin_cases k <;> fin_cases u <;> simp
  have habH21 : abH.2.1 ⟨rfl⟩ 1 0 = γ 0 := by
    have hh := gAPBPSDR_h_snd_zero R 2 δr 1 0
    change -(((gAPBPSDR R 0 2).h (1 + 1) δr).2.1 ⟨rfl⟩ 1 0) = γ 0
    rw [hh]
    dsimp only [diagSurjSec, transposeFin, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [dif_fB (by simp)]
    change -(∑ t : Fin 2, (negateIdx0 R 3 (Fin 2 → R) (-(δr.2.2 ⟨rfl⟩))) ⟨1 + 1 + t.1, by omega⟩ ⟨0 + t.1, by omega⟩) = γ 0
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, Nat.add_zero, show (1 : ℕ) + 1 = 2 by omega,
      show (2 : ℕ) + 1 = 3 by omega, negateIdx0_apply, show (2 : ℕ) ≠ 0 by omega,
      show (3 : ℕ) ≠ 0 by omega, ↓reduceIte]
    have h20 := hbR 2 0; have h31 := hbR 3 1
    change -((-(δr.2.2 ⟨rfl⟩ 2 0)) + (-(δr.2.2 ⟨rfl⟩ 3 1))) = γ 0
    rw [h20, h31]; simp
  change (if hv : 2 ≤ d.1 ∧ d.1 < 5 then abH.1.1 ⟨rfl⟩ ⟨d.1 - 2, by omega⟩ 0 else 0) -
      (if hv : d.1 < 3 then abH.2.1 ⟨rfl⟩ ⟨d.1, hv⟩ 0 else 0) - 0 = -(γ ⟨2 - 1 - d.1, by omega⟩)
  rw [dif_fB (by omega), dif_tB (by omega), sub_zero, zero_sub]
  have hdk : (⟨d.1, by omega⟩ : Fin 3) = 1 := Fin.ext hd1
  have hdg : (⟨2 - 1 - d.1, by omega⟩ : Fin (2 - 0 - 1)) = 0 := Fin.ext (by dsimp only; omega)
  rw [hdk, hdg, habH21]

lemma gRel2A_gap_eq_ge3 (i mj : ℕ) (hlt : i < mj + 3) (γ : Fin (mj + 3 - i - 1) → R)
    (d : Fin (i + (mj + 3) + 1)) (hlo : i + 1 ≤ d.1) (hhi : d.1 < mj + 3) :
    let rB := (gRPPQuotSDR_gt R i (mj + 3) hlt).i 1 (fun _ ↦ γ)
    let δr := (splitGABlock R i (mj + 3)).δ 1 rB
    let abH : GAPBPX R i 1 := -(((gAPBPSDR R i (mj + 3)).h (1 + 1) δr : GAPBPX R i 1))
    (gRel2PSDR R i (mj + 3)).p (1 + 1) ((splitGRel2A R i (mj + 3)).δ 1 (abH, rB)) ⟨rfl⟩ d =
      -(γ ⟨mj + 3 - 1 - d.1, by omega⟩) := by
  intro rB δr abH
  have hδr : δr =
      ((fun h k u ↦ aPFromRPP R i (mj + 3) rB h k u, fun h k u ↦ -(aRPFromRPP R i (mj + 3) rB h k u)),
       (fun h k u ↦ bPFromRPP R i (mj + 3) rB h k u, fun h k u ↦ -(bRPFromRPP R i (mj + 3) rB h k u))) :=
    splitGABlock_δ_eq R i (mj + 3) 1 rB
  rw [splitGRel2A_δ_eq]
  rcases i with _ | _ | _ | mi
  · -- i = 0, j = mj + 3 (`pPrimeKind 0 = .poly 2`, `pPrimeKind j = .dual mj`)
    have hrB_f1 : ∀ (v : Fin mj), (rB.1 ⟨rfl⟩).2 0 v = γ ⟨v.1, by have := v.2; omega⟩ := fun v ↦ by
      rcases mj with _ | mj'
      · exact v.elim0
      · let u1 : (SDR.singleComplex (R := R) 1 (Fin (2 + mj' + 1) → R)).X 1 := fun _ r ↦ γ ⟨r.1, by omega⟩
        have hp : (SDR.mergeZeroRight (antiDiagSurjSDR R R 1 2 mj')
            (twoTermEquivZeroSDR 1 (LinearEquiv.refl R (Fin 2 → Fin (mj' + 2) → R)))
            (fun _ ↦ 0) (fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, add_zero])).i 1 u1 =
            ((antiDiagSurjSDR R R 1 2 mj').i 1 u1, 0) :=
          mergeZeroRight_i R _ _ _ _ 1 u1
        have h1 : rB.1 ⟨rfl⟩ = (((kronRHomPolyDualElim R 2 mj').e 1).symm
            ((SDR.mergeZeroRight (antiDiagSurjSDR R R 1 2 mj')
              (twoTermEquivZeroSDR 1 (LinearEquiv.refl R (Fin 2 → Fin (mj' + 2) → R)))
              (fun _ ↦ 0) (fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, add_zero])).i 1 u1)).1 ⟨rfl⟩ := rfl
        rw [h1, hp]
        change antiDiagSurjIncl R R 2 mj' (fun r ↦ γ ⟨r.1, by omega⟩) 0 v = _
        dsimp only [antiDiagSurjIncl, LinearMap.coe_mk, AddHom.coe_mk]
        exact congrArg γ (Fin.ext (by simp))
    have hrB_f0L : ∀ (u : Fin 2), (rB.1 ⟨rfl⟩).1 u (Fin.last mj) = γ ⟨u.1 + mj, by have := u.2; omega⟩ := fun u ↦ by
      rcases mj with _ | mj'
      · exact congrArg γ (Fin.ext (by simp))
      · let u1 : (SDR.singleComplex (R := R) 1 (Fin (2 + mj' + 1) → R)).X 1 := fun _ r ↦ γ ⟨r.1, by omega⟩
        have hp : (SDR.mergeZeroRight (antiDiagSurjSDR R R 1 2 mj')
            (twoTermEquivZeroSDR 1 (LinearEquiv.refl R (Fin 2 → Fin (mj' + 2) → R)))
            (fun _ ↦ 0) (fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, add_zero])).i 1 u1 =
            ((antiDiagSurjSDR R R 1 2 mj').i 1 u1, 0) :=
          mergeZeroRight_i R _ _ _ _ 1 u1
        have h1 : rB.1 ⟨rfl⟩ = (((kronRHomPolyDualElim R 2 mj').e 1).symm
            ((SDR.mergeZeroRight (antiDiagSurjSDR R R 1 2 mj')
              (twoTermEquivZeroSDR 1 (LinearEquiv.refl R (Fin 2 → Fin (mj' + 2) → R)))
              (fun _ ↦ 0) (fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, add_zero])).i 1 u1)).1 ⟨rfl⟩ := rfl
        rw [h1, hp]
        change (if hv : (Fin.last (mj' + 1)).1 < mj' + 1 then
            0 + antiDiagSurjIncl R R 2 mj' (fun r ↦ γ ⟨r.1, by omega⟩) u.castSucc ⟨(Fin.last (mj' + 1)).1, hv⟩
          else 0 + antiDiagSurjIncl R R 2 mj' (fun r ↦ γ ⟨r.1, by omega⟩) u.succ ⟨mj', by omega⟩) = _
        rw [dif_fB (by simp), zero_add]
        dsimp only [antiDiagSurjIncl, LinearMap.coe_mk, AddHom.coe_mk]
        exact congrArg γ (Fin.ext (by simp; omega))
    change (if hv : mj + 3 ≤ d.1 ∧ d.1 < mj + 6 then abH.1.1 ⟨rfl⟩ ⟨d.1 - (mj + 3), by omega⟩ 0 else 0) -
        (if hv : d.1 < 3 then abH.2.1 ⟨rfl⟩ ⟨d.1, hv⟩ 0 else 0) -
        rel2PFromRPP R 0 (mj + 3) rB ⟨rfl⟩ 0 ⟨d.1, by have := d.2; omega⟩ = -(γ ⟨mj + 2 - d.1, by omega⟩)
    rw [dif_fB (by omega), zero_sub]
    by_cases hd3 : d.1 < 3
    · rw [dif_tB hd3]
      have hr0 : rel2PFromRPP R 0 (mj + 3) rB ⟨rfl⟩ 0 ⟨d.1, by have := d.2; omega⟩ = 0 := by
        dsimp only [rel2PFromRPP]; rw [dif_fB (by omega)]
      rw [hr0, sub_zero]
      have hbR : ∀ (k : Fin 4) (u : Fin 2), -(δr.2.2 ⟨rfl⟩ k u) =
          if k.1 = 3 then -(γ ⟨u.1 + mj, by have := u.2; omega⟩) else 0 := fun k u ↦ by
        rw [hδr]; dsimp only [bRPFromRPP]; rw [neg_neg]
        by_cases hk : k.1 = 3 <;> simp [hk, hrB_f0L]
      have habH : abH.2.1 ⟨rfl⟩ ⟨d.1, hd3⟩ 0 = γ ⟨mj + 2 - d.1, by omega⟩ := by
        have hd12 : d.1 = 1 ∨ d.1 = 2 := by omega
        rcases hd12 with hd1 | hd2
        · have hdk : (⟨d.1, hd3⟩ : Fin 3) = 1 := Fin.ext hd1
          rw [hdk]
          have hh := gAPBPSDR_h_snd_zero R (mj + 3) δr 1 0
          change -(((gAPBPSDR R 0 (mj + 3)).h (1 + 1) δr).2.1 ⟨rfl⟩ 1 0) = _
          rw [hh]
          dsimp only [diagSurjSec, transposeFin, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
          rw [dif_fB (by simp)]
          change -(∑ t : Fin 2, (negateIdx0 R 3 (Fin 2 → R) (-(δr.2.2 ⟨rfl⟩))) ⟨1 + 1 + t.1, by omega⟩ ⟨0 + t.1, by omega⟩) = _
          rw [Fin.sum_univ_two]
          simp only [Fin.val_zero, Fin.val_one, Nat.add_zero, show (1 : ℕ) + 1 = 2 by omega,
            show (2 : ℕ) + 1 = 3 by omega, negateIdx0_apply, show (2 : ℕ) ≠ 0 by omega,
            show (3 : ℕ) ≠ 0 by omega, ↓reduceIte]
          have h20 := hbR 2 0; have h31 := hbR 3 1
          change -((-(δr.2.2 ⟨rfl⟩ 2 0)) + (-(δr.2.2 ⟨rfl⟩ 3 1))) = _
          rw [h20, h31]; simp; exact congrArg γ (Fin.ext (by dsimp only; omega))
        · have hdk : (⟨d.1, hd3⟩ : Fin 3) = 2 := Fin.ext hd2
          rw [hdk]
          have hh := gAPBPSDR_h_snd_zero R (mj + 3) δr 2 0
          change -(((gAPBPSDR R 0 (mj + 3)).h (1 + 1) δr).2.1 ⟨rfl⟩ 2 0) = _
          rw [hh]
          dsimp only [diagSurjSec, transposeFin, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
          rw [dif_fB (by simp)]
          change -(∑ t : Fin 1, (negateIdx0 R 3 (Fin 2 → R) (-(δr.2.2 ⟨rfl⟩))) ⟨2 + 1 + t.1, by omega⟩ ⟨0 + t.1, by omega⟩) = _
          rw [Fin.sum_univ_one]
          simp only [Fin.val_zero, Nat.add_zero, show (2 : ℕ) + 1 = 3 by omega,
            negateIdx0_apply, show (3 : ℕ) ≠ 0 by omega, ↓reduceIte]
          have h30 := hbR 3 0
          change -(-(δr.2.2 ⟨rfl⟩ 3 0)) = _
          rw [h30]; simp; exact congrArg γ (Fin.ext (by dsimp only; omega))
      rw [habH]
    · rw [dif_fB hd3, neg_zero, zero_sub]
      dsimp only [rel2PFromRPP]
      rw [dif_tB (by omega), hrB_f1]; simp
  · -- i = 1, j = mj + 3 (`pPrimeKind 1 = .poly 1`, `pPrimeKind j = .dual mj`)
    have hrB_f1 : ∀ (v : Fin mj), (rB.1 ⟨rfl⟩).2 0 v = γ ⟨v.1, by have := v.2; omega⟩ := fun v ↦ by
      rcases mj with _ | mj'
      · exact v.elim0
      · let u1 : (SDR.singleComplex (R := R) 1 (Fin (1 + mj' + 1) → R)).X 1 := fun _ r ↦ γ ⟨r.1, by omega⟩
        have hp : (SDR.mergeZeroRight (antiDiagSurjSDR R R 1 1 mj')
            (twoTermEquivZeroSDR 1 (LinearEquiv.refl R (Fin 1 → Fin (mj' + 2) → R)))
            (fun _ ↦ 0) (fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, add_zero])).i 1 u1 =
            ((antiDiagSurjSDR R R 1 1 mj').i 1 u1, 0) :=
          mergeZeroRight_i R _ _ _ _ 1 u1
        have h1 : rB.1 ⟨rfl⟩ = (((kronRHomPolyDualElim R 1 mj').e 1).symm
            ((SDR.mergeZeroRight (antiDiagSurjSDR R R 1 1 mj')
              (twoTermEquivZeroSDR 1 (LinearEquiv.refl R (Fin 1 → Fin (mj' + 2) → R)))
              (fun _ ↦ 0) (fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, add_zero])).i 1 u1)).1 ⟨rfl⟩ := rfl
        rw [h1, hp]
        change antiDiagSurjIncl R R 1 mj' (fun r ↦ γ ⟨r.1, by omega⟩) 0 v = _
        dsimp only [antiDiagSurjIncl, LinearMap.coe_mk, AddHom.coe_mk]
        exact congrArg γ (Fin.ext (by simp))
    have hrB_f0L : (rB.1 ⟨rfl⟩).1 0 (Fin.last mj) = γ ⟨mj, by omega⟩ := by
      rcases mj with _ | mj'
      · exact congrArg γ (Fin.ext (by simp))
      · let u1 : (SDR.singleComplex (R := R) 1 (Fin (1 + mj' + 1) → R)).X 1 := fun _ r ↦ γ ⟨r.1, by omega⟩
        have hp : (SDR.mergeZeroRight (antiDiagSurjSDR R R 1 1 mj')
            (twoTermEquivZeroSDR 1 (LinearEquiv.refl R (Fin 1 → Fin (mj' + 2) → R)))
            (fun _ ↦ 0) (fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, add_zero])).i 1 u1 =
            ((antiDiagSurjSDR R R 1 1 mj').i 1 u1, 0) :=
          mergeZeroRight_i R _ _ _ _ 1 u1
        have h1 : rB.1 ⟨rfl⟩ = (((kronRHomPolyDualElim R 1 mj').e 1).symm
            ((SDR.mergeZeroRight (antiDiagSurjSDR R R 1 1 mj')
              (twoTermEquivZeroSDR 1 (LinearEquiv.refl R (Fin 1 → Fin (mj' + 2) → R)))
              (fun _ ↦ 0) (fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, add_zero])).i 1 u1)).1 ⟨rfl⟩ := rfl
        rw [h1, hp]
        change (if hv : (Fin.last (mj' + 1)).1 < mj' + 1 then
            0 + antiDiagSurjIncl R R 1 mj' (fun r ↦ γ ⟨r.1, by omega⟩) (0 : Fin 1).castSucc ⟨(Fin.last (mj' + 1)).1, hv⟩
          else 0 + antiDiagSurjIncl R R 1 mj' (fun r ↦ γ ⟨r.1, by omega⟩) (0 : Fin 1).succ ⟨mj', by omega⟩) = _
        rw [dif_fB (by simp), zero_add]
        dsimp only [antiDiagSurjIncl, LinearMap.coe_mk, AddHom.coe_mk]
        exact congrArg γ (Fin.ext (by simp; omega))
    change (if hv : mj + 3 ≤ d.1 ∧ d.1 < mj + 6 then abH.1.1 ⟨rfl⟩ ⟨d.1 - (mj + 3), by omega⟩ 0 else 0) -
        (if hv : d.1 < 3 then abH.2.1 ⟨rfl⟩ ⟨d.1, hv⟩ 0 else 0) -
        rel2PFromRPP R 1 (mj + 3) rB ⟨rfl⟩ 0 ⟨d.1, by have := d.2; omega⟩ = -(γ ⟨mj + 2 - d.1, by omega⟩)
    rw [dif_fB (by omega), zero_sub]
    by_cases hd3 : d.1 < 3
    · have hd2 : d.1 = 2 := by omega
      rw [dif_tB hd3]
      have hr0 : rel2PFromRPP R 1 (mj + 3) rB ⟨rfl⟩ 0 ⟨d.1, by have := d.2; omega⟩ = 0 := by
        dsimp only [rel2PFromRPP]; rw [dif_fB (by omega)]
      rw [hr0, sub_zero]
      have hbR30 : -(δr.2.2 ⟨rfl⟩ 3 0) = -(γ ⟨mj, by omega⟩) := by
        rw [hδr]; dsimp only [bRPFromRPP]; rw [neg_neg]
        simp only [show (3 : Fin 4).1 = 3 by rfl, ↓reduceIte, hrB_f0L]; simp
      have habH : abH.2.1 ⟨rfl⟩ ⟨d.1, hd3⟩ 0 = γ ⟨mj + 2 - d.1, by omega⟩ := by
        have hdk : (⟨d.1, hd3⟩ : Fin 3) = 2 := Fin.ext hd2
        rw [hdk]
        have hh := gAPBPSDR_h_snd_one R (mj + 3) δr 2 0
        change -(((gAPBPSDR R 1 (mj + 3)).h (1 + 1) δr).2.1 ⟨rfl⟩ 2 0) = _
        rw [hh]
        dsimp only [diagSurjSec, transposeFin, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
        rw [dif_fB (by simp)]
        change -(∑ t : Fin 1, (negateIdx0 R 3 (Fin 1 → R) (-(δr.2.2 ⟨rfl⟩))) ⟨2 + 1 + t.1, by omega⟩ ⟨0 + t.1, by omega⟩) = _
        rw [Fin.sum_univ_one]
        simp only [Fin.val_zero, Nat.add_zero, show (2 : ℕ) + 1 = 3 by omega,
          negateIdx0_apply, show (3 : ℕ) ≠ 0 by omega, ↓reduceIte]
        change -(-(δr.2.2 ⟨rfl⟩ 3 0)) = _
        rw [hbR30, neg_neg]; exact congrArg γ (Fin.ext (by dsimp only; omega))
      rw [habH]
    · rw [dif_fB hd3, neg_zero, zero_sub]
      dsimp only [rel2PFromRPP]
      rw [dif_tB (by omega), hrB_f1]; simp
  · -- i = 2, j = mj + 3 (`pPrimeKind 2 = .poly 0`, `pPrimeKind j = .dual mj`): gap is `3 ≤ d ≤ mj + 2`!
    have hrB_f1 : ∀ (v : Fin mj), (rB.1 ⟨rfl⟩).2 0 v = γ ⟨v.1, by have := v.2; omega⟩ := fun v ↦ by
      rcases mj with _ | mj'
      · exact v.elim0
      · let u1 : (SDR.singleComplex (R := R) 1 (Fin (0 + mj' + 1) → R)).X 1 := fun _ r ↦ γ ⟨r.1, by omega⟩
        have hp : (SDR.mergeZeroRight (antiDiagSurjSDR R R 1 0 mj')
            (twoTermEquivZeroSDR 1 (LinearEquiv.refl R (Fin 0 → Fin (mj' + 2) → R)))
            (fun _ ↦ 0) (fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, add_zero])).i 1 u1 =
            ((antiDiagSurjSDR R R 1 0 mj').i 1 u1, 0) :=
          mergeZeroRight_i R _ _ _ _ 1 u1
        have h1 : rB.1 ⟨rfl⟩ = (((kronRHomPolyDualElim R 0 mj').e 1).symm
            ((SDR.mergeZeroRight (antiDiagSurjSDR R R 1 0 mj')
              (twoTermEquivZeroSDR 1 (LinearEquiv.refl R (Fin 0 → Fin (mj' + 2) → R)))
              (fun _ ↦ 0) (fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, add_zero])).i 1 u1)).1 ⟨rfl⟩ := rfl
        rw [h1, hp]
        change antiDiagSurjIncl R R 0 mj' (fun r ↦ γ ⟨r.1, by omega⟩) 0 v = _
        dsimp only [antiDiagSurjIncl, LinearMap.coe_mk, AddHom.coe_mk]
        exact congrArg γ (Fin.ext (by simp))
    change (if hv : mj + 3 ≤ d.1 ∧ d.1 < mj + 6 then abH.1.1 ⟨rfl⟩ ⟨d.1 - (mj + 3), by omega⟩ 0 else 0) -
        (if hv : d.1 < 3 then abH.2.1 ⟨rfl⟩ ⟨d.1, hv⟩ 0 else 0) -
        rel2PFromRPP R 2 (mj + 3) rB ⟨rfl⟩ 0 ⟨d.1, by have := d.2; omega⟩ = -(γ ⟨mj + 2 - d.1, by omega⟩)
    rw [dif_fB (by omega), dif_fB (by omega), sub_zero, zero_sub]
    dsimp only [rel2PFromRPP]
    rw [dif_tB (by omega), hrB_f1]; simp
  · -- i = mi + 3, j = mj + 3 (`mi < mj`, so `mj = mj' + 1`, `mi ≤ mj'`)
    rcases mj with _ | mj'
    · omega
    · have hmimj : mi ≤ mj' := by omega
      have hδr0 : δr = 0 := by
        rw [hδr]
        have hr1 : ∀ h, rB.1 h = 0 := fun h ↦ by have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega
        refine Prod.ext
          (Prod.ext rfl (funext fun h ↦ funext fun k ↦ funext fun u ↦ by
            dsimp only [aRPFromRPP]; split_ifs
            · rw [hr1]; change -((KronKind.pPrimeKind (mi + 3)).deg.negOnePow • (0 : R)) = 0; rw [smul_zero, neg_zero]
            · exact neg_zero))
          (Prod.ext rfl (funext fun h ↦ funext fun k ↦ funext fun u ↦ by
            dsimp only [bRPFromRPP]; split_ifs
            · rw [hr1]; change -(-((KronKind.pPrimeKind (mi + 3)).deg.negOnePow • (0 : R))) = 0; rw [smul_zero, neg_zero, neg_zero]
            · exact neg_zero))
      have habH0 : abH = 0 := by dsimp only [abH]; rw [hδr0, map_zero, neg_zero]
      let u1 : (SDR.singleComplex (R := R) 1 (Fin (mj' - mi) → R)).X 1 := fun _ r ↦ γ ⟨r.1, by omega⟩
      let pair1 : ((SDR.twoTermComplex (R := R) 0 (diagSurjOp R R mj' mi)).twist
          (SDR.twoTermComplex (R := R) 0 (LinearEquiv.refl R (Fin (mi + 1) → Fin (mj' + 2) → R)).toLinearMap)
          (fun _ ↦ 0) (fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, add_zero])).X 1 :=
        ((diagSurjOpInjSDR R R 0 mj' mi hmimj).i 1 u1, 0)
      have hp : (SDR.mergeZeroRight (diagSurjOpInjSDR R R 0 mj' mi hmimj)
          (twoTermEquivZeroSDR 0 (LinearEquiv.refl R (Fin (mi + 1) → Fin (mj' + 2) → R)))
          (fun _ ↦ 0) (fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, add_zero])).i 1 u1 = pair1 :=
        mergeZeroRight_i R _ _ _ _ 1 u1
      have hrB2 : rB.2 ⟨rfl⟩ = (((kronRHomDualDualElim R mi mj').e 1).symm pair1).2 ⟨rfl⟩ := by
        have h1 : rB.2 ⟨rfl⟩ = (1 : ℤˣ) • (((kronRHomDualDualElim R mi mj').e 1).symm
            ((SDR.mergeZeroRight (diagSurjOpInjSDR R R 0 mj' mi hmimj)
              (twoTermEquivZeroSDR 0 (LinearEquiv.refl R (Fin (mi + 1) → Fin (mj' + 2) → R)))
              (fun _ ↦ 0) (fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, add_zero])).i 1 u1)).2 ⟨rfl⟩ := rfl
        rw [h1, hp, one_smul]
      have hdiff : ∀ (u : Fin (mi + 1)) (w : Fin mj'),
          (rB.2 ⟨rfl⟩).2 u w.castSucc - (rB.2 ⟨rfl⟩).1 u w.succ =
            -(diagSurjInjSec R R mj' mi (fun r ↦ γ ⟨r.1, by omega⟩) w u) := fun u w ↦ by
        rw [hrB2]
        have hcomp : (((kronRHomDualDualElim R mi mj').e 1)
            (((kronRHomDualDualElim R mi mj').e 1).symm pair1)).1.2 ⟨rfl⟩ w u =
            diagSurjInjSec R R mj' mi (fun r ↦ γ ⟨r.1, by omega⟩) w u := by
          rw [((kronRHomDualDualElim R mi mj').e 1).apply_symm_apply]; rfl
        have hcomp' : ((((kronRHomDualDualElim R mi mj').e 1).symm pair1).2 ⟨rfl⟩).1 u w.succ -
            ((((kronRHomDualDualElim R mi mj').e 1).symm pair1).2 ⟨rfl⟩).2 u w.castSucc =
            diagSurjInjSec R R mj' mi (fun r ↦ γ ⟨r.1, by omega⟩) w u := hcomp
        rw [← hcomp']; ring
      have hrel2 : ∀ (u : Fin (mi + 1)) (v : Fin (mj' + 4 + 4)),
          3 ≤ v.1 → v.1 ≤ mj' + 3 →
          rel2SPFromRPP R (mi + 3) (mj' + 4) rB ⟨rfl⟩ u v =
            (if hv : 4 ≤ v.1 then -(diagSurjInjSec R R mj' mi (fun r ↦ γ ⟨r.1, by omega⟩) ⟨mj' + 3 - v.1, by omega⟩ u)
             else (rB.2 ⟨rfl⟩).2 u ⟨mj', by dsimp [KronKind.pPrimeKind, KronKind.dimSrc]; omega⟩) := fun u v hv3 hvm ↦ by
        dsimp only [rel2SPFromRPP]
        rw [dif_tB ⟨hv3, hvm⟩]
        by_cases hv4 : 4 ≤ v.1
        · rw [dif_tB ⟨hv4, by omega⟩, dif_tB hv4]
          have h1 := hdiff u ⟨mj' + 3 - v.1, by omega⟩
          have hc1 : (⟨mj' + 3 - v.1, by omega⟩ : Fin mj').castSucc =
              ⟨mj' + 3 - v.1, by omega⟩ := Fin.ext rfl
          have hc2 : (⟨mj' + 3 - v.1, by omega⟩ : Fin mj').succ =
              ⟨mj' + 4 - v.1, by omega⟩ :=
            Fin.ext (by simp only [Fin.val_succ]; omega)
          rw [← hc1, ← hc2]; exact h1
        · rw [dif_fB (by omega), dif_fB hv4, sub_zero]
          have hv3' : v.1 = 3 := by omega
          exact congrArg ((rB.2 ⟨rfl⟩).2 u) (Fin.ext (by dsimp only; omega))
      have hab1 : ∀ k u, abH.1.2 ⟨rfl⟩ k u = 0 := fun _ _ ↦ by rw [habH0]; rfl
      have hab2 : ∀ k u, abH.2.2 ⟨rfl⟩ k u = 0 := fun _ _ ↦ by rw [habH0]; rfl
      change diagInjProj R R mi (mj' + 4 + 3) (fun u v ↦
          rel2SPFromRPP R (mi + 3) (mj' + 4) rB ⟨rfl⟩ u v -
          ((if v.1 = mj' + 4 then -(abH.1.2 ⟨rfl⟩ 0 u) else 0) -
           (if v.1 = mj' + 4 + 3 then -(abH.1.2 ⟨rfl⟩ 3 u) else 0) -
           (if v.1 = mj' + 4 + 1 then -(abH.1.2 ⟨rfl⟩ 1 u) else 0) -
           (if v.1 = mj' + 4 + 2 then -(abH.1.2 ⟨rfl⟩ 2 u) else 0)) -
          ((if v.1 = 0 then abH.2.2 ⟨rfl⟩ 0 u else 0) -
           (if v.1 = 3 then abH.2.2 ⟨rfl⟩ 3 u else 0) -
           (if v.1 = 1 then abH.2.2 ⟨rfl⟩ 1 u else 0) -
           (if v.1 = 2 then abH.2.2 ⟨rfl⟩ 2 u else 0))) ⟨d.1, by omega⟩ =
        -(γ ⟨mj' + 3 - d.1, by omega⟩)
      dsimp only [diagInjProj, LinearMap.coe_mk, AddHom.coe_mk]
      have hsum_eq : (∑ u : Fin (mi + 1), if h : u.1 ≤ d.1 ∧ d.1 - u.1 ≤ mj' + 4 + 3 then
            rel2SPFromRPP R (mi + 3) (mj' + 4) rB ⟨rfl⟩ u ⟨d.1 - u.1, by omega⟩ -
            ((if d.1 - u.1 = mj' + 4 then -(abH.1.2 ⟨rfl⟩ 0 u) else 0) -
             (if d.1 - u.1 = mj' + 4 + 3 then -(abH.1.2 ⟨rfl⟩ 3 u) else 0) -
             (if d.1 - u.1 = mj' + 4 + 1 then -(abH.1.2 ⟨rfl⟩ 1 u) else 0) -
             (if d.1 - u.1 = mj' + 4 + 2 then -(abH.1.2 ⟨rfl⟩ 2 u) else 0)) -
            ((if d.1 - u.1 = 0 then abH.2.2 ⟨rfl⟩ 0 u else 0) -
             (if d.1 - u.1 = 3 then abH.2.2 ⟨rfl⟩ 3 u else 0) -
             (if d.1 - u.1 = 1 then abH.2.2 ⟨rfl⟩ 1 u else 0) -
             (if d.1 - u.1 = 2 then abH.2.2 ⟨rfl⟩ 2 u else 0)) else 0) =
          -(diagSurjInjProj R R mj' mi (diagSurjInjSec R R mj' mi (fun r ↦ γ ⟨r.1, by omega⟩))
            ⟨mj' + 3 - d.1, by omega⟩) := by
        dsimp only [diagSurjInjProj, LinearMap.coe_mk, AddHom.coe_mk]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have hu : u.1 ≤ d.1 ∧ d.1 - u.1 ≤ mj' + 4 + 3 := by have := u.2; omega
        rw [dif_tB hu]
        simp only [hab1, hab2, neg_zero, ite_self, sub_zero]
        rw [hrel2 u ⟨d.1 - u.1, by omega⟩ (by dsimp only; have := u.2; omega) (by dsimp only; omega),
          dif_tB (by dsimp only; have := u.2; omega)]
        congr 1; exact congrArg (fun w ↦ diagSurjInjSec R R mj' mi (fun r ↦ γ ⟨r.1, by omega⟩) w u)
          (Fin.ext (by dsimp only; omega))
      rw [hsum_eq, diagSurjInjProj_comp_sec]

private lemma singleComplex_add_apply {q s : ℤ} {M : Type} [AddCommGroup M] [Module R M]
    (f g : (SDR.singleComplex (R := R) q M).X s) (h : PLift (s = q)) :
    (f + g) h = f h + g h := rfl

/-- `gRel2ASDR` in Case B (`i < j`): uses `gapBlockEquiv` with the uniform gap formula
`y d = -(γ ⟨j - 1 - d, _⟩)` for `i + 1 ≤ d < j`! -/
def gRel2ASDR_gt (i j : ℕ) (hlt : i < j) :
    SDR (gRel2AComplex R i j) (GradedComplex.zero R) := by
  let F := twistSingleMap 1 (SDR.mergedTwist (gRel2PSDR R i j) (gABlockSDR_gt R i j hlt) (splitGRel2A R i j).δ)
  have hAB : ∀ ab, F (ab, 0) = abToRel2Map R i j ab := fun ab ↦ by
    have htw := twistSingleMap_mergedTwist R 1 (gRel2PSDR R i j) (gABlockSDR_gt R i j hlt) (splitGRel2A R i j).δ (ab, 0)
    rw [htw, gABlockSDR_gt_i_left, gRel2P_twist_AB_eq]
  have hGap : ∀ γ (d : Fin (i + j + 1)) (hlo : i + 1 ≤ d.1) (hhi : d.1 < j),
      F ((0, 0), γ) d = -(γ ⟨j - 1 - d.1, by omega⟩) := fun γ d hlo hhi ↦ by
    have hz : ((0, 0) : (Fin (i + 1) → R) × (Fin (i + 1) → R)) = 0 := rfl
    rw [hz]
    have htw := congrFun (twistSingleMap_mergedTwist R 1 (gRel2PSDR R i j) (gABlockSDR_gt R i j hlt) (splitGRel2A R i j).δ (0, γ)) d
    rw [htw]
    obtain ⟨uCorr, huCorr⟩ := gABlockSDR_gt_i_right R i j hlt γ
    rw [huCorr, map_add, map_add, singleComplex_add_apply, Pi.add_apply]
    have hu0 : ((gRel2PSDR R i j).p (1 + 1) ((splitGRel2A R i j).δ 1 ((gAPBPSDR R i j).i 1 (fun _ ↦ uCorr), 0)) ⟨rfl⟩) d = 0 := by
      rw [gRel2P_twist_AB_eq]
      dsimp only [abToRel2Map, LinearMap.coe_mk, AddHom.coe_mk]
      rw [dif_fB (by omega), dif_fB (by omega), sub_self]
    rw [hu0, add_zero]
    by_cases hj2 : j = 2
    · subst hj2
      have hi0 : i = 0 := by omega
      subst hi0
      exact gRel2A_gap_eq_2 R hlt γ d hlo hhi
    · obtain ⟨mj, rfl⟩ : ∃ mj, j = mj + 3 := ⟨j - 3, by omega⟩
      exact gRel2A_gap_eq_ge3 R i mj hlt γ d hlo hhi
  refine splitTwistMergeEquivZero R (splitGRel2A R i j) 1 (gRel2PSDR R i j) (gABlockSDR_gt R i j hlt)
    (gapBlockEquiv R i j hlt F hAB hGap) rfl

/-- Full contraction of `gRel2AComplex R i j` to `GradedComplex.zero R` for all `i, j : ℕ`. -/
def gRel2ASDR (i j : ℕ) : SDR (gRel2AComplex R i j) (GradedComplex.zero R) :=
  if hle : j ≤ i then gRel2ASDR_le R i j hle
  else gRel2ASDR_gt R i j (by omega)

/-- Retract `gFinalComplex` onto `gQUComplex` by killing the acyclic subcomplex `gRel2AComplex`. -/
def gFinalToQUSDR (i j : ℕ) : SDR (gFinalComplex R i j) (gQUComplex R i j) :=
  splitTwistMergeZeroLeft R (splitGFinal R i j) (gRel2ASDR R i j) (SDR.refl (gQUComplex R i j))

/-- Composite SDR retracting `gCorePComplex` onto `gQUComplex = (((q0, q1), Q), u)`! -/
def gCorePToQUSDR (i j : ℕ) : SDR (gCorePComplex R i j) (gQUComplex R i j) :=
  (gCorePToFinalSDR R i j).trans (gFinalToQUSDR R i j)

/-- Projection of `gCorePToQUSDR` is direct projection onto `GQUX` (`.2.2`). -/
lemma gCorePToQUSDR_p_eq (i j : ℕ) (s : ℤ) (cp : GCorePX R i j s) :
    (gCorePToQUSDR R i j).p s cp = cp.2.2 := by
  have h1 : (gCorePToFinalSDR R i j).p s cp = cp.2 :=
    (congrArg (fun S : SDR (gCorePComplex R i j) (gFinalComplex R i j) ↦ S.p s cp)
      (rfl : gCorePToFinalSDR R i j = splitTwistMergeZeroLeft R (splitGCoreP R i j) (gPHSDR R i j) (SDR.refl _))).trans
      (splitTwistMergeZeroLeft_p R (splitGCoreP R i j) (gPHSDR R i j) (SDR.refl _) s cp)
  have h2 : (gFinalToQUSDR R i j).p s cp.2 = cp.2.2 :=
    (congrArg (fun S : SDR (gFinalComplex R i j) (gQUComplex R i j) ↦ S.p s cp.2)
      (rfl : gFinalToQUSDR R i j = splitTwistMergeZeroLeft R (splitGFinal R i j) (gRel2ASDR R i j) (SDR.refl _))).trans
      (splitTwistMergeZeroLeft_p R (splitGFinal R i j) (gRel2ASDR R i j) (SDR.refl _) s cp.2)
  change (gFinalToQUSDR R i j).p s ((gCorePToFinalSDR R i j).p s cp) = cp.2.2
  rw [h1, h2]

private lemma splitTwistMergeZeroLeft_i_snd {C : GradedComplex R}
    {AX BX : ℤ → Type} [∀ s, AddCommGroup (AX s)] [∀ s, Module R (AX s)]
    [∀ s, AddCommGroup (BX s)] [∀ s, Module R (BX s)]
    (sp : SDR.SplitTwist C AX BX) {H_B : GradedComplex R}
    (SA : SDR ⟨AX, sp.dA, sp.hdA⟩ (GradedComplex.zero R)) (SB : SDR ⟨BX, sp.dB, sp.hdB⟩ H_B)
    (s : ℤ) (u : H_B.X s) :
    (sp.iso.e s ((splitTwistMergeZeroLeft R sp SA SB).i s u)).2 = SB.i s u := by
  rw [splitTwistMergeZeroLeft, sdr_ofIso_trans_i, (sp.iso.e s).apply_symm_apply, mergeZeroLeft_i]

/-- Inclusion of `gCorePToQUSDR` preserves the `GQUX` coordinate (`.2.2`) identically! -/
lemma gCorePToQUSDR_i_snd (i j : ℕ) (s : ℤ) (qu : GQUX R i j s) :
    ((gCorePToQUSDR R i j).i s qu).2.2 = qu := by
  let y := (gFinalToQUSDR R i j).i s qu
  have h2 : y.2 = qu :=
    (congrArg (fun S : SDR (gFinalComplex R i j) (gQUComplex R i j) ↦ (S.i s qu).2)
      (rfl : gFinalToQUSDR R i j = splitTwistMergeZeroLeft R (splitGFinal R i j) (gRel2ASDR R i j) (SDR.refl _))).trans
      (splitTwistMergeZeroLeft_i_snd R (splitGFinal R i j) (gRel2ASDR R i j) (SDR.refl _) s qu)
  have h1 : ((gCorePToFinalSDR R i j).i s y).2 = y :=
    (congrArg (fun S : SDR (gCorePComplex R i j) (gFinalComplex R i j) ↦ (S.i s y).2)
      (rfl : gCorePToFinalSDR R i j = splitTwistMergeZeroLeft R (splitGCoreP R i j) (gPHSDR R i j) (SDR.refl _))).trans
      (splitTwistMergeZeroLeft_i_snd R (splitGCoreP R i j) (gPHSDR R i j) (SDR.refl _) s y)
  change (((gCorePToFinalSDR R i j).i s y).2).2 = qu
  rw [h1, h2]

end GRel2AContract

end GCorePContract

end IntegralARC.ProjectiveLine
