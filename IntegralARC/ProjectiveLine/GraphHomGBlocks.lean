module

public import IntegralARC.ProjectiveLine.GraphHomGParts

/-!
# Layer 2 (`gComplex`): Exact `𝒪(2)` Summand Splitting and Contractions

This module splits the 17-block complex `gBlocksComplex R i j` (`GraphHomGParts.lean`) into:
- `gOcodComplex R i` (exact direct summand, acyclic: `gOcodSDR`),
- `gOdomComplex R j` (exact direct summand, acyclic: `gOdomSDR`, with explicit `h 2` on `rel2_O`),
- `gOOComplex R` (acyclic subcomplex of `GOO × GCoreP`: `gOOSDR`),
- `gCorePComplex R i j` (the remaining 10-block core complex, handled in `GraphHomG.lean`),

and exports `gToCorePSDR : SDR (gComplex R i j) ((gCorePComplex R i j).prod (SDR.singleComplex 1 R))`
together with all coordinate evaluation formulas needed for `GraphHomG.lean` and `GraphHom.lean`.
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open scoped BigOperators
open DifferentialGraded

section GBlocksContract

variable (R : Type) [CommRing R]

lemma dif_tB {α : Sort*} {p : Prop} [Decidable p] (h : p) {a : p → α} {b : ¬ p → α} :
    (if hp : p then a hp else b hp) = a h := by split_ifs; rfl

lemma dif_fB {α : Sort*} {p : Prop} [Decidable p] (h : ¬ p) {a : p → α} {b : ¬ p → α} :
    (if hp : p then a hp else b hp) = b h := by split_ifs; rfl

lemma if_tB {α : Sort*} {p : Prop} [Decidable p] (h : p) {a b : α} :
    (if p then a else b) = a := ite_eq_left_iff.mpr fun hn ↦ absurd h hn

lemma if_fB {α : Sort*} {p : Prop} [Decidable p] (h : ¬ p) {a b : α} :
    (if p then a else b) = b := ite_eq_right_iff.mpr fun hp ↦ absurd hp h

/-! ## Section 1: Exact `gBlocksComplex.d` formulas for `GOO`, `GOcod`, `GOdom`, and `GCoreP` vanishing -/

section GBlocksFormulas

/-- Helper: `(finLinEquiv.symm f) (Pi.single u 1) = f u`. -/
lemma finLinEquiv_symm_singleB {a : ℕ} {V : Type} [AddCommGroup V] [Module R V]
    (f : Fin a → V) (u : Fin a) :
    (finLinEquiv R a V).symm f (Pi.single u (1 : R)) = f u := by
  rw [finLinEquiv_symm_apply]
  simp [Pi.single_apply]

/-- Helper: evaluate `(finLinEquiv.symm f) (K.xAct (Pi.single u 1))` for `K = .poly b` and `K = .dual m`. -/
lemma finLinEquiv_symm_poly_xAct {a : ℕ} {V : Type} [AddCommGroup V] [Module R V]
    (f : Fin (a + 1) → V) (u : Fin a) :
    (finLinEquiv R (a + 1) V).symm f ((KronKind.poly a).xAct R (Pi.single u 1)) = f u.castSucc := by
  dsimp only [KronKind.xAct]
  have h : polyMulX R a (Pi.single u (1 : R)) = Pi.single u.castSucc (1 : R) := by
    funext k
    change (if h : k.1 < a then (Pi.single u (1 : R) : Fin a → R) ⟨k.1, h⟩ else 0) =
      (Pi.single u.castSucc (1 : R) : Fin (a + 1) → R) k
    by_cases hk : k.1 < a
    · rw [dif_tB hk, Pi.single_apply, Pi.single_apply]
      have hiff : (⟨k.1, hk⟩ : Fin a) = u ↔ k = u.castSucc :=
        ⟨fun h ↦ Fin.ext (by simpa using congrArg Fin.val h),
         fun h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
      by_cases he : k = u.castSucc
      · rw [if_tB (hiff.mpr he), if_tB he]
      · rw [if_fB (mt hiff.mp he), if_fB he]
    · rw [dif_fB hk, Pi.single_apply]
      have hne : k ≠ u.castSucc := fun h ↦ hk (by rw [h]; exact u.2)
      rw [if_fB hne]
  rw [h, finLinEquiv_symm_singleB]

lemma finLinEquiv_symm_poly_yAct {a : ℕ} {V : Type} [AddCommGroup V] [Module R V]
    (f : Fin (a + 1) → V) (u : Fin a) :
    (finLinEquiv R (a + 1) V).symm f ((KronKind.poly a).yAct R (Pi.single u 1)) = f u.succ := by
  dsimp only [KronKind.yAct]
  have h : polyMulY R a (Pi.single u (1 : R)) = Pi.single u.succ (1 : R) := by
    funext k
    change (if h : 0 < k.1 then (Pi.single u (1 : R) : Fin a → R) ⟨k.1 - 1, by omega⟩ else 0) =
      (Pi.single u.succ (1 : R) : Fin (a + 1) → R) k
    by_cases hk : 0 < k.1
    · rw [dif_tB hk, Pi.single_apply, Pi.single_apply]
      have hiff : (⟨k.1 - 1, by omega⟩ : Fin a) = u ↔ k = u.succ :=
        ⟨fun h ↦ Fin.ext (by have := congrArg Fin.val h; simp at this ⊢; omega),
         fun h ↦ Fin.ext (by have := congrArg Fin.val h; simp at this ⊢; omega)⟩
      by_cases he : k = u.succ
      · rw [if_tB (hiff.mpr he), if_tB he]
      · rw [if_fB (mt hiff.mp he), if_fB he]
    · rw [dif_fB hk, Pi.single_apply]
      have hne : k ≠ u.succ := fun h ↦ hk (by rw [h]; simp)
      rw [if_fB hne]
  rw [h, finLinEquiv_symm_singleB]

lemma finLinEquiv_symm_dual_xAct {m : ℕ} {V : Type} [AddCommGroup V] [Module R V]
    (f : Fin m → V) (u : Fin (m + 1)) :
    (finLinEquiv R m V).symm f ((KronKind.dual m).xAct R (Pi.single u 1)) =
      if h : u.1 < m then f ⟨u.1, h⟩ else 0 := by
  dsimp only [KronKind.xAct]
  have h : dualMulX R m (Pi.single u (1 : R)) = if hu : u.1 < m then Pi.single ⟨u.1, hu⟩ (1 : R) else 0 := by
    funext k
    change (Pi.single u (1 : R) : Fin (m + 1) → R) k.castSucc = _
    by_cases hu : u.1 < m
    · rw [dif_tB hu, Pi.single_apply, Pi.single_apply]
      have hiff : k.castSucc = u ↔ k = ⟨u.1, hu⟩ :=
        ⟨fun h ↦ Fin.ext (by simpa using congrArg Fin.val h),
         fun h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
      by_cases he : k = ⟨u.1, hu⟩
      · rw [if_tB (hiff.mpr he), if_tB he]
      · rw [if_fB (mt hiff.mp he), if_fB he]
    · rw [dif_fB hu, Pi.single_apply]
      have hne : k.castSucc ≠ u := fun h ↦ hu (by rw [← h]; exact k.2)
      rw [if_fB hne]; rfl
  rw [h]
  by_cases hu : u.1 < m
  · rw [dif_tB hu, dif_tB hu, finLinEquiv_symm_singleB]
  · rw [dif_fB hu, dif_fB hu, map_zero]

lemma finLinEquiv_symm_dual_yAct {m : ℕ} {V : Type} [AddCommGroup V] [Module R V]
    (f : Fin m → V) (u : Fin (m + 1)) :
    (finLinEquiv R m V).symm f ((KronKind.dual m).yAct R (Pi.single u 1)) =
      if h : 0 < u.1 then f ⟨u.1 - 1, by omega⟩ else 0 := by
  dsimp only [KronKind.yAct]
  have h : dualMulY R m (Pi.single u (1 : R)) = if hu : 0 < u.1 then Pi.single ⟨u.1 - 1, by omega⟩ (1 : R) else 0 := by
    funext k
    change (Pi.single u (1 : R) : Fin (m + 1) → R) k.succ = _
    by_cases hu : 0 < u.1
    · rw [dif_tB hu, Pi.single_apply, Pi.single_apply]
      have hiff : k.succ = u ↔ k = ⟨u.1 - 1, by omega⟩ :=
        ⟨fun h ↦ Fin.ext (by have := congrArg Fin.val h; simp at this ⊢; omega),
         fun h ↦ Fin.ext (by have := congrArg Fin.val h; simp at this ⊢; omega)⟩
      by_cases he : k = ⟨u.1 - 1, by omega⟩
      · rw [if_tB (hiff.mpr he), if_tB he]
      · rw [if_fB (mt hiff.mp he), if_fB he]
    · rw [dif_fB hu, Pi.single_apply]
      have hne : k.succ ≠ u := fun h ↦ hu (by rw [← h]; simp)
      rw [if_fB hne]; rfl
  rw [h]
  by_cases hu : 0 < u.1
  · rw [dif_tB hu, dif_tB hu, finLinEquiv_symm_singleB]
  · rw [dif_fB hu, dif_fB hu, map_zero]

/-- Helper: `oSrcEval`, `ppSrcEval`, `eEval`, `qTgtEval`, `qSrcEval` are R-linear in `x`. -/
lemma oSrcEval_add (n : ℕ) (x y : (graphRaw R n).Carrier) (v : Fin 4) :
    oSrcEval R n (x + y) v = oSrcEval R n x v + oSrcEval R n y v := by
  dsimp only [oSrcEval]; rw [Pi.add_apply, Prod.fst_add, map_add]; rfl

lemma oSrcEval_sub (n : ℕ) (x y : (graphRaw R n).Carrier) (v : Fin 4) :
    oSrcEval R n (x - y) v = oSrcEval R n x v - oSrcEval R n y v := by
  dsimp only [oSrcEval]; rw [Pi.sub_apply, Prod.fst_sub, map_sub]; rfl

lemma oSrcEval_smul (n : ℕ) (c : R) (x : (graphRaw R n).Carrier) (v : Fin 4) :
    oSrcEval R n (c • x) v = c * oSrcEval R n x v := by
  dsimp only [oSrcEval]; rw [Pi.smul_apply, Prod.smul_fst, map_smul]; rfl

lemma oSrcEval_zsmul (n : ℕ) (c : ℤˣ) (x : (graphRaw R n).Carrier) (v : Fin 4) :
    oSrcEval R n (c • x) v = c • oSrcEval R n x v := by
  dsimp only [oSrcEval]; rw [Units.smul_def, Units.smul_def, Pi.smul_apply, Prod.smul_fst, map_zsmul]; rfl

lemma oTgtEval_add (n : ℕ) (x y : (graphRaw R n).Carrier) (v : Fin 3) :
    oTgtEval R n (x + y) v = oTgtEval R n x v + oTgtEval R n y v := by
  dsimp only [oTgtEval]; rw [Pi.add_apply, Prod.fst_add, map_add]; rfl

lemma oTgtEval_sub (n : ℕ) (x y : (graphRaw R n).Carrier) (v : Fin 3) :
    oTgtEval R n (x - y) v = oTgtEval R n x v - oTgtEval R n y v := by
  dsimp only [oTgtEval]; rw [Pi.sub_apply, Prod.fst_sub, map_sub]; rfl

lemma oTgtEval_smul (n : ℕ) (c : R) (x : (graphRaw R n).Carrier) (v : Fin 3) :
    oTgtEval R n (c • x) v = c * oTgtEval R n x v := by
  dsimp only [oTgtEval]; rw [Pi.smul_apply, Prod.smul_fst, map_smul]; rfl

lemma oTgtEval_zsmul (n : ℕ) (c : ℤˣ) (x : (graphRaw R n).Carrier) (v : Fin 3) :
    oTgtEval R n (c • x) v = c • oTgtEval R n x v := by
  dsimp only [oTgtEval]; rw [Units.smul_def, Units.smul_def, Pi.smul_apply, Prod.smul_fst, map_zsmul]; rfl

private lemma fin4_mk2 (h : 2 < 4) : (⟨2, h⟩ : Fin 4) = 2 := rfl
private lemma fin4_mk3 (h : 3 < 4) : (⟨3, h⟩ : Fin 4) = 3 := rfl
private lemma fin3_mk2 (h : 2 < 3) : (⟨2, h⟩ : Fin 3) = 2 := rfl

private lemma labelEnd_abv0_oSrc_zero (n : ℕ) (k : Fin 3) (u : Fin 4) :
    (graphRaw R n).labelEnd (.abv 0 k) (oSrcVec R n u) = 0 :=
  labelEnd_abv_oSrc_eq_zero R n 0 k u

private lemma labelEnd_abv1_oSrc_zero (n : ℕ) (k : Fin 3) (u : Fin 4) :
    (graphRaw R n).labelEnd (.abv 1 k) (oSrcVec R n u) = 0 :=
  labelEnd_abv_oSrc_eq_zero R n 1 k u

private lemma labelEnd_abvR0_oTgt_zero (n : ℕ) (k : Fin 4) (u : Fin 3) :
    (graphRaw R n).labelEnd (.abvR 0 k) (oTgtVec R n u) = 0 :=
  labelEnd_abvR_oTgt_eq_zero R n 0 k u

private lemma labelEnd_abvR1_oTgt_zero (n : ℕ) (k : Fin 4) (u : Fin 3) :
    (graphRaw R n).labelEnd (.abvR 1 k) (oTgtVec R n u) = 0 :=
  labelEnd_abvR_oTgt_eq_zero R n 1 k u

lemma ppSrcEval_add (n : ℕ) (x y : (graphRaw R n).Carrier) (v : Fin (KronKind.pPrimeKind n).dimSrc) :
    ppSrcEval R n (x + y) v = ppSrcEval R n x v + ppSrcEval R n y v := by
  dsimp only [ppSrcEval]; rw [Pi.add_apply, Prod.fst_add, Prod.snd_add, map_add, Prod.fst_add]
  exact kronPairEval_add R (.pPrimeKind n) (graphDim_r3 n).1 (graphDim_r3 n).2
    (((finSplitEquiv R (r1Dim0_3 n) 4) (x 3).1).1, (x 3).2)
    (((finSplitEquiv R (r1Dim0_3 n) 4) (y 3).1).1, (y 3).2) v

lemma ppSrcEval_sub (n : ℕ) (x y : (graphRaw R n).Carrier) (v : Fin (KronKind.pPrimeKind n).dimSrc) :
    ppSrcEval R n (x - y) v = ppSrcEval R n x v - ppSrcEval R n y v := by
  dsimp only [ppSrcEval]; rw [Pi.sub_apply, Prod.fst_sub, Prod.snd_sub, map_sub, Prod.fst_sub]
  exact kronPairEval_sub R (.pPrimeKind n) (graphDim_r3 n).1 (graphDim_r3 n).2
    (((finSplitEquiv R (r1Dim0_3 n) 4) (x 3).1).1, (x 3).2)
    (((finSplitEquiv R (r1Dim0_3 n) 4) (y 3).1).1, (y 3).2) v

lemma ppSrcEval_smul (n : ℕ) (c : R) (x : (graphRaw R n).Carrier) (v : Fin (KronKind.pPrimeKind n).dimSrc) :
    ppSrcEval R n (c • x) v = c * ppSrcEval R n x v := by
  dsimp only [ppSrcEval]; rw [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, map_smul, Prod.smul_fst]
  exact kronPairEval_smul R (.pPrimeKind n) (graphDim_r3 n).1 (graphDim_r3 n).2 c
    (((finSplitEquiv R (r1Dim0_3 n) 4) (x 3).1).1, (x 3).2) v

lemma eEval_add (n : ℕ) (x y : (graphRaw R n).Carrier) :
    eEval R n (x + y) = eEval R n x + eEval R n y := rfl

lemma eEval_sub (n : ℕ) (x y : (graphRaw R n).Carrier) :
    eEval R n (x - y) = eEval R n x - eEval R n y := rfl

lemma eEval_neg (n : ℕ) (x : (graphRaw R n).Carrier) :
    eEval R n (-x) = -eEval R n x := rfl

lemma eEval_smul (n : ℕ) (c : R) (x : (graphRaw R n).Carrier) :
    eEval R n (c • x) = c * eEval R n x := rfl

lemma eEval_zsmul (n : ℕ) (c : ℤˣ) (x : (graphRaw R n).Carrier) :
    eEval R n (c • x) = c • eEval R n x := rfl

lemma qTgtEval_add (n : ℕ) (x y : (graphRaw R n).Carrier) (v : Fin (n + 3)) :
    qTgtEval R n (x + y) v = qTgtEval R n x v + qTgtEval R n y v := rfl

lemma qTgtEval_sub (n : ℕ) (x y : (graphRaw R n).Carrier) (v : Fin (n + 3)) :
    qTgtEval R n (x - y) v = qTgtEval R n x v - qTgtEval R n y v := rfl

lemma qTgtEval_neg (n : ℕ) (x : (graphRaw R n).Carrier) (v : Fin (n + 3)) :
    qTgtEval R n (-x) v = -qTgtEval R n x v := rfl

lemma qTgtEval_smul (n : ℕ) (c : R) (x : (graphRaw R n).Carrier) (v : Fin (n + 3)) :
    qTgtEval R n (c • x) v = c * qTgtEval R n x v := rfl

lemma qTgtEval_zsmul (n : ℕ) (c : ℤˣ) (x : (graphRaw R n).Carrier) (v : Fin (n + 3)) :
    qTgtEval R n (c • x) v = c • qTgtEval R n x v := rfl

lemma qSrcEval_add (n : ℕ) (x y : (graphRaw R n).Carrier) (v : Fin (n + 4)) :
    qSrcEval R n (x + y) v = qSrcEval R n x v + qSrcEval R n y v := rfl

lemma qSrcEval_sub (n : ℕ) (x y : (graphRaw R n).Carrier) (v : Fin (n + 4)) :
    qSrcEval R n (x - y) v = qSrcEval R n x v - qSrcEval R n y v := rfl

lemma qSrcEval_neg (n : ℕ) (x : (graphRaw R n).Carrier) (v : Fin (n + 4)) :
    qSrcEval R n (-x) v = -qSrcEval R n x v := rfl

lemma qSrcEval_smul (n : ℕ) (c : R) (x : (graphRaw R n).Carrier) (v : Fin (n + 4)) :
    qSrcEval R n (c • x) v = c * qSrcEval R n x v := rfl

lemma qSrcEval_zsmul (n : ℕ) (c : ℤˣ) (x : (graphRaw R n).Carrier) (v : Fin (n + 4)) :
    qSrcEval R n (c • x) v = c • qSrcEval R n x v := rfl

/-- Helper: `eEval` / `oTgtEval` / `oSrcEval` / `qTgtEval` / `qSrcEval` of `0` is `0`. -/
lemma oSrcEval_zero (n : ℕ) (v : Fin 4) : oSrcEval R n 0 v = 0 := by
  dsimp only [oSrcEval]; rw [Pi.zero_apply, Prod.fst_zero, map_zero]; rfl

lemma oTgtEval_zero (n : ℕ) (v : Fin 3) : oTgtEval R n 0 v = 0 := by
  dsimp only [oTgtEval]; rw [Pi.zero_apply, Prod.fst_zero, map_zero]; rfl

lemma eEval_zero (n : ℕ) : eEval R n 0 = 0 := rfl

lemma qTgtEval_zero (n : ℕ) (v : Fin (n + 3)) : qTgtEval R n 0 v = 0 := rfl

lemma qSrcEval_zero (n : ℕ) (v : Fin (n + 4)) : qSrcEval R n 0 v = 0 := rfl

lemma ppTgtEval_add (n : ℕ) (x y : (graphRaw R n).Carrier) (v : Fin (KronKind.pPrimeKind n).dimTgt) :
    ppTgtEval R n (x + y) v = ppTgtEval R n x v + ppTgtEval R n y v := by
  dsimp only [ppTgtEval]; rw [Pi.add_apply, Prod.fst_add, Prod.snd_add, map_add, Prod.fst_add]
  exact kronPairEval_add R (.pPrimeKind n) (graphDim_r2 n).1 (graphDim_r2 n).2
    (((finSplitEquiv R (r1Dim0_2 n) 3) (x 2).1).1, (x 2).2)
    (((finSplitEquiv R (r1Dim0_2 n) 3) (y 2).1).1, (y 2).2) v

lemma ppTgtEval_sub (n : ℕ) (x y : (graphRaw R n).Carrier) (v : Fin (KronKind.pPrimeKind n).dimTgt) :
    ppTgtEval R n (x - y) v = ppTgtEval R n x v - ppTgtEval R n y v := by
  dsimp only [ppTgtEval]; rw [Pi.sub_apply, Prod.fst_sub, Prod.snd_sub, map_sub, Prod.fst_sub]
  exact kronPairEval_sub R (.pPrimeKind n) (graphDim_r2 n).1 (graphDim_r2 n).2
    (((finSplitEquiv R (r1Dim0_2 n) 3) (x 2).1).1, (x 2).2)
    (((finSplitEquiv R (r1Dim0_2 n) 3) (y 2).1).1, (y 2).2) v

lemma ppTgtEval_neg (n : ℕ) (x : (graphRaw R n).Carrier) (v : Fin (KronKind.pPrimeKind n).dimTgt) :
    ppTgtEval R n (-x) v = -(ppTgtEval R n x v) := by
  dsimp only [ppTgtEval]; rw [Pi.neg_apply, Prod.fst_neg, Prod.snd_neg, map_neg, Prod.fst_neg]
  exact kronPairEval_neg R (.pPrimeKind n) (graphDim_r2 n).1 (graphDim_r2 n).2
    (((finSplitEquiv R (r1Dim0_2 n) 3) (x 2).1).1, (x 2).2) v

lemma ppTgtEval_smul (n : ℕ) (c : R) (x : (graphRaw R n).Carrier) (v : Fin (KronKind.pPrimeKind n).dimTgt) :
    ppTgtEval R n (c • x) v = c * ppTgtEval R n x v := by
  dsimp only [ppTgtEval]; rw [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, map_smul, Prod.smul_fst]
  exact kronPairEval_smul R (.pPrimeKind n) (graphDim_r2 n).1 (graphDim_r2 n).2 c
    (((finSplitEquiv R (r1Dim0_2 n) 3) (x 2).1).1, (x 2).2) v

lemma ppTgtEval_zero (n : ℕ) (v : Fin (KronKind.pPrimeKind n).dimTgt) : ppTgtEval R n 0 v = 0 := by
  dsimp only [ppTgtEval]; rw [Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, map_zero]
  exact kronPairEval_zero R (.pPrimeKind n) (graphDim_r2 n).1 (graphDim_r2 n).2 v

lemma ppSrcEval_zero (n : ℕ) (v : Fin (KronKind.pPrimeKind n).dimSrc) : ppSrcEval R n 0 v = 0 := by
  dsimp only [ppSrcEval]; rw [Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, map_zero]
  exact kronPairEval_zero R (.pPrimeKind n) (graphDim_r3 n).1 (graphDim_r3 n).2 v

lemma ppSrcEval_neg (n : ℕ) (x : (graphRaw R n).Carrier) (v : Fin (KronKind.pPrimeKind n).dimSrc) :
    ppSrcEval R n (-x) v = -(ppSrcEval R n x v) := by
  dsimp only [ppSrcEval]; rw [Pi.neg_apply, Prod.fst_neg, Prod.snd_neg, map_neg, Prod.fst_neg]
  exact kronPairEval_neg R (.pPrimeKind n) (graphDim_r3 n).1 (graphDim_r3 n).2
    (((finSplitEquiv R (r1Dim0_3 n) 4) (x 3).1).1, (x 3).2) v

lemma ppSrcEval_zsmul (n : ℕ) (c : ℤˣ) (x : (graphRaw R n).Carrier) (v : Fin (KronKind.pPrimeKind n).dimSrc) :
    ppSrcEval R n (c • x) v = c • ppSrcEval R n x v := by
  rw [Units.smul_def, ← Int.cast_smul_eq_zsmul R, ppSrcEval_smul, ← smul_eq_mul,
    Int.cast_smul_eq_zsmul, ← Units.smul_def]

lemma p1AVal_gBlocksToP1Var_ne_src {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s)
    (l : P1Label) (hl0 : l.isPin = false) (hl2 : labelLayer l = 2)
    (x : (graphRaw R i).Carrier) {w : Fin 8} (hw : w ≠ l.src) :
    p1AVal (gBlocksToP1Var R i j s b) (pA R l hl0) x w = 0 := by
  unfold gBlocksToP1Var gNoTToP1Var
  rw [p1AVal_layerGToP1Var_of_layer2 R _ ⟨l, hl0⟩ hl2]
  exact singleV_apply_ne R (graphRaw R j) hw _

/-! ### 1.1 Exact `GOO` differential (`rOO` and `cO`) for arbitrary `b : GBlocksX R i j s` -/

lemma gBlocks_d_rOO_eq {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s) :
    ((gBlocksComplex R i j).d s b).2.1.2 = (kronRHomComplex R (.poly 3) (.poly 3)).d s b.2.1.2 := by
  refine Prod.ext (gBlocks_d_verts_zero R b).2.2.1 (funext fun h ↦ Prod.ext (funext fun u ↦ funext fun v ↦ ?_) (funext fun u ↦ funext fun v ↦ ?_))
  · have hs : s = 0 := by have := h.down; dsimp [KronKind.deg] at this; omega
    rw [(gBlocks_d_rOO_kron R b h u v).1, p1AVal_d_pA R _ (.kron 1 true) rfl (oTgtVec_mem R i u)]
    simp only [p1LabelBoundary, p1AVal_zero_path, smul_zero, add_zero, oSrcEval_smul, oSrcEval_sub,
      (oSrcEval_labelEnd_kron1 R j _ v).1, (labelEnd_kron1_oTgt R i u).1]
    have hvt : oTgtEval R j (p1VVal (gBlocksToP1Var R i j s b) (oTgtVec R i u)) =
        (b.2.1.2.1 ⟨by dsimp [KronKind.deg]; omega⟩).1 u := by
      funext w; rw [oTgtEval_vVal_oTgt, dif_tB (by dsimp [KronKind.deg]; omega)]
    have hgs : gradedSign R s = 1 := by rw [hs]; exact gradedSign_zero_val R
    rw [hvt, oSrcEval_vVal_oSrc, dif_tB (by dsimp [KronKind.deg]; omega), hgs, one_mul]
    change polyMulX R 3 _ v - _ = polyMulX R 3 _ v -
      (finLinEquiv R 4 (Fin 4 → R)).symm _ ((KronKind.poly 3).xAct R (Pi.single u 1)) v
    rw [finLinEquiv_symm_poly_xAct]
  · have hs : s = 0 := by have := h.down; dsimp [KronKind.deg] at this; omega
    rw [(gBlocks_d_rOO_kron R b h u v).2, p1AVal_d_pA R _ (.kron 1 false) rfl (oTgtVec_mem R i u)]
    simp only [p1LabelBoundary, p1AVal_zero_path, smul_zero, add_zero, oSrcEval_smul, oSrcEval_sub,
      (oSrcEval_labelEnd_kron1 R j _ v).2, (labelEnd_kron1_oTgt R i u).2]
    have hvt : oTgtEval R j (p1VVal (gBlocksToP1Var R i j s b) (oTgtVec R i u)) =
        (b.2.1.2.1 ⟨by dsimp [KronKind.deg]; omega⟩).1 u := by
      funext w; rw [oTgtEval_vVal_oTgt, dif_tB (by dsimp [KronKind.deg]; omega)]
    have hgs : gradedSign R s = 1 := by rw [hs]; exact gradedSign_zero_val R
    rw [hvt, oSrcEval_vVal_oSrc, dif_tB (by dsimp [KronKind.deg]; omega), hgs, one_mul]
    change polyMulY R 3 _ v - _ = polyMulY R 3 _ v -
      (finLinEquiv R 4 (Fin 4 → R)).symm _ ((KronKind.poly 3).yAct R (Pi.single u 1)) v
    rw [finLinEquiv_symm_poly_yAct]

lemma gBlocks_d_cO_eq {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s) :
    ((gBlocksComplex R i j).d s b).2.1.1 =
      (fun h k u ↦ (b.2.1.2.1 ⟨by have := h.down; dsimp [KronKind.deg] at *; omega⟩).2 u k -
          if u = k then b.2.2.2.2.2 ⟨by have := h.down; omega⟩ else 0,
       fun h k u ↦ -(leftSymKronOp R 4 (.poly 3) (b.2.1.1.1 ⟨by have := h.down; omega⟩) k u) -
          (if hk0 : k.1 = 0 then (b.2.1.2.2 ⟨by have := h.down; dsimp [KronKind.deg] at *; omega⟩).2 u 0
           else (b.2.1.2.2 ⟨by have := h.down; dsimp [KronKind.deg] at *; omega⟩).1 u ⟨k.1 - 1, by dsimp [KronKind.dimSrc]; omega⟩ -
             (if hk4 : k.1 < 4 then (b.2.1.2.2 ⟨by have := h.down; dsimp [KronKind.deg] at *; omega⟩).2 u ⟨k.1, hk4⟩ else 0))) := by
  refine Prod.ext (funext fun h ↦ funext fun k ↦ funext fun u ↦ ?_)
    (funext fun h ↦ funext fun k ↦ funext fun u ↦ ?_)
  · have hs : s = 0 := by have := h.down; omega
    have hgs : gradedSign R s = 1 := by rw [hs]; exact gradedSign_zero_val R
    rw [gBlocks_d_cO R b h k u, p1AVal_d_pA R _ (.c k) rfl (oSrcVec_mem R i u)]
    simp only [p1LabelBoundary, p1AVal_zero_path, smul_zero, add_zero, eEval_smul, eEval_sub,
      eEval_labelEnd_c, labelEnd_c_oSrc, hgs, one_mul]
    rw [oSrcEval_vVal_oSrc, dif_tB (by dsimp [KronKind.deg]; omega)]
    by_cases huk : u = k
    · rw [if_tB huk, if_tB huk, eEval_vVal_gBlocks, dif_tB hs]
    · rw [if_fB huk, if_fB huk, map_zero, eEval_zero]
  · have hs : s = 1 := by have := h.down; omega
    have hgs : gradedSign R s = -1 := by rw [hs]; exact gradedSign_one_val R
    rw [gBlocks_d_cRO R b h k u, p1AVal_d_pA R _ (.cR k) rfl (oTgtVec_mem R i u)]
    simp only [labelEnd_cR_zero, LinearMap.zero_apply, map_zero, sub_self, zero_add,
      Int.negOnePow_zero, one_smul, eEval_smul, hgs, neg_one_mul]
    have hmul : ∀ (isX : Bool) (r : Fin 4),
        eEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R (.kron 1 isX) rfl * ac R r) (oTgtVec R i u)) =
          (if isX then b.2.1.1.1 ⟨by omega⟩ r u.castSucc else b.2.1.1.1 ⟨by omega⟩ r u.succ) +
          (if isX then (b.2.1.2.2 ⟨by dsimp [KronKind.deg]; omega⟩).1 u r
           else (b.2.1.2.2 ⟨by dsimp [KronKind.deg]; omega⟩).2 u r) := fun isX r ↦ by
      rw [p1AVal_mul_path, eEval_add, P1ZeroDiffRaw.action_pA, P1ZeroDiffRaw.action_pA, eEval_labelEnd_c]
      cases isX
      · rw [(labelEnd_kron1_oTgt R i u).2, eEval_aVal_c_o, dif_tB (by omega),
          oSrcEval_aVal_kron1_o, dif_tB (by dsimp [KronKind.deg]; omega)]; rfl
      · rw [(labelEnd_kron1_oTgt R i u).1, eEval_aVal_c_o, dif_tB (by omega),
          oSrcEval_aVal_kron1_o, dif_tB (by dsimp [KronKind.deg]; omega)]; rfl
    fin_cases k <;>
    · dsimp only [p1LabelBoundary, xR, yR, leftSymKronOp, leftSymPolyOp, LinearMap.coe_mk, AddHom.coe_mk]
      simp only [p1AVal_sub_path, eEval_sub, hmul]
      all_goals (try norm_num)
      try simp only [fin4_mk2, fin4_mk3]
      ring

/-! ### 1.2 Exact `GOcod` differential (`rPO`, `cP`, `hO`, `rel1`) for arbitrary `b : GBlocksX R i j s` -/

lemma gBlocks_d_rPO_eq {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s) :
    ((gBlocksComplex R i j).d s b).1.1.2.2 =
      ((0 - (KronKind.pPrimeKind i).deg).negOnePow •
        (kronRHomComplex R (.pPrimeKind i) (.poly 3)).d s b.1.1.2.2) := by
  refine Prod.ext (by rw [(gBlocks_d_verts_zero R b).1]; funext h; dsimp only [kronRHomComplex, SDR.twoTermComplex]; exact (smul_zero _).symm)
    (funext fun h ↦ Prod.ext (funext fun u ↦ funext fun v ↦ ?_) (funext fun u ↦ funext fun v ↦ ?_))
  · have hs : s = (KronKind.poly 3).deg - (KronKind.pPrimeKind i).deg := by have := h.down; omega
    rw [(gBlocks_d_rPO_kron R b h u v).1, p1AVal_d_pA R _ (.kron 1 true) rfl (ppTgtVec_mem R i u)]
    simp only [p1LabelBoundary, p1AVal_zero_path, smul_zero, add_zero, gradedSign_smul_eq,
      oSrcEval_zsmul, oSrcEval_sub, (oSrcEval_labelEnd_kron1 R j _ v).1]
    have hvt : oTgtEval R j (p1VVal (gBlocksToP1Var R i j s b) (ppTgtVec R i u)) =
        (b.1.1.2.2.1 ⟨hs⟩).1 u := by
      funext w; rw [oTgtEval_vVal_ppTgt, dif_tB hs]
    rw [hvt]
    have hsrc : oSrcEval R j (p1VVal (gBlocksToP1Var R i j s b) ((graphRaw R i).labelEnd (.kron 1 true) (ppTgtVec R i u))) v =
        (finLinEquiv R (KronKind.pPrimeKind i).dimSrc (Fin 4 → R)).symm (b.1.1.2.2.1 ⟨hs⟩).2
          ((KronKind.pPrimeKind i).xAct R (Pi.single u 1)) v := by
      rw [(labelEnd_kron1_ppTgt R i u).1]
      rcases i with _ | _ | _ | m
      · rw [oSrcEval_vVal_ppSrc, dif_tB hs]; exact (congrFun (finLinEquiv_symm_poly_xAct R _ u) v).symm
      · rw [oSrcEval_vVal_ppSrc, dif_tB hs]; exact (congrFun (finLinEquiv_symm_poly_xAct R _ u) v).symm
      · exact u.elim0
      · dsimp only
        rw [finLinEquiv_symm_dual_xAct]
        by_cases hu : u.1 < m
        · rw [dif_tB hu, dif_tB hu, oSrcEval_vVal_ppSrc, dif_tB hs]
        · rw [dif_fB hu, dif_fB hu, map_zero, oSrcEval_zero]; rfl
    have hgs : s.negOnePow = (0 - (KronKind.pPrimeKind i).deg).negOnePow := congrArg Int.negOnePow hs
    rw [hsrc, hgs]; rfl
  · have hs : s = (KronKind.poly 3).deg - (KronKind.pPrimeKind i).deg := by have := h.down; omega
    rw [(gBlocks_d_rPO_kron R b h u v).2, p1AVal_d_pA R _ (.kron 1 false) rfl (ppTgtVec_mem R i u)]
    simp only [p1LabelBoundary, p1AVal_zero_path, smul_zero, add_zero, gradedSign_smul_eq,
      oSrcEval_zsmul, oSrcEval_sub, (oSrcEval_labelEnd_kron1 R j _ v).2]
    have hvt : oTgtEval R j (p1VVal (gBlocksToP1Var R i j s b) (ppTgtVec R i u)) =
        (b.1.1.2.2.1 ⟨hs⟩).1 u := by
      funext w; rw [oTgtEval_vVal_ppTgt, dif_tB hs]
    rw [hvt]
    have hsrc : oSrcEval R j (p1VVal (gBlocksToP1Var R i j s b) ((graphRaw R i).labelEnd (.kron 1 false) (ppTgtVec R i u))) v =
        (finLinEquiv R (KronKind.pPrimeKind i).dimSrc (Fin 4 → R)).symm (b.1.1.2.2.1 ⟨hs⟩).2
          ((KronKind.pPrimeKind i).yAct R (Pi.single u 1)) v := by
      rw [(labelEnd_kron1_ppTgt R i u).2]
      rcases i with _ | _ | _ | m
      · rw [oSrcEval_vVal_ppSrc, dif_tB hs]; exact (congrFun (finLinEquiv_symm_poly_yAct R _ u) v).symm
      · rw [oSrcEval_vVal_ppSrc, dif_tB hs]; exact (congrFun (finLinEquiv_symm_poly_yAct R _ u) v).symm
      · exact u.elim0
      · dsimp only
        rw [finLinEquiv_symm_dual_yAct]
        by_cases hu : 0 < u.1
        · rw [dif_tB hu, dif_tB hu, oSrcEval_vVal_ppSrc, dif_tB hs]
        · rw [dif_fB hu, dif_fB hu, map_zero, oSrcEval_zero]; rfl
    have hgs : s.negOnePow = (0 - (KronKind.pPrimeKind i).deg).negOnePow := congrArg Int.negOnePow hs
    rw [hsrc, hgs]; rfl

lemma gBlocks_d_cP_eq {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s) :
    ((gBlocksComplex R i j).d s b).1.1.2.1 =
      (fun h k u ↦ (0 - (KronKind.pPrimeKind i).deg).negOnePow •
          (b.1.1.2.2.1 ⟨by have := h.down; dsimp [KronKind.deg] at this ⊢; omega⟩).2 u k,
       fun h k u ↦ -(leftSymKronOp R 4 (.pPrimeKind i) (b.1.1.2.1.1 ⟨by have := h.down; omega⟩) k u) -
          (if hk0 : k.1 = 0 then (b.1.1.2.2.2 ⟨by have := h.down; dsimp [KronKind.deg] at this ⊢; omega⟩).2 u 0
           else (b.1.1.2.2.2 ⟨by have := h.down; dsimp [KronKind.deg] at this ⊢; omega⟩).1 u ⟨k.1 - 1, by dsimp [KronKind.dimSrc]; omega⟩ -
             (if hk4 : k.1 < 4 then (b.1.1.2.2.2 ⟨by have := h.down; dsimp [KronKind.deg] at this ⊢; omega⟩).2 u ⟨k.1, hk4⟩ else 0))) := by
  refine Prod.ext (funext fun h ↦ funext fun k ↦ funext fun u ↦ ?_)
    (funext fun h ↦ funext fun k ↦ funext fun u ↦ ?_)
  · have hs : s = 0 - (KronKind.pPrimeKind i).deg := by have := h.down; omega
    rw [gBlocks_d_cP R b h k u, p1AVal_d_pA R _ (.c k) rfl (ppSrcVec_mem R i u)]
    simp only [p1LabelBoundary, p1AVal_zero_path, smul_zero, add_zero, labelEnd_c_ppSrc, map_zero,
      sub_zero, gradedSign_smul_eq, eEval_zsmul, eEval_labelEnd_c]
    have hgs : s.negOnePow = (0 - (KronKind.pPrimeKind i).deg).negOnePow := congrArg Int.negOnePow hs
    rw [oSrcEval_vVal_ppSrc, dif_tB (by dsimp [KronKind.deg] at hs ⊢; omega), hgs]
  · have hs : s = 1 - (KronKind.pPrimeKind i).deg := by have := h.down; omega
    rw [gBlocks_d_cRP R b h k u, p1AVal_d_pA R _ (.cR k) rfl (ppTgtVec_mem R i u)]
    simp only [labelEnd_cR_zero, LinearMap.zero_apply, map_zero, sub_self, zero_add,
      gradedSign_smul_eq, smul_smul, eEval_zsmul]
    have hsign : s.negOnePow * (KronKind.pPrimeKind i).deg.negOnePow = (-1 : ℤˣ) := by
      rw [← Int.negOnePow_add, show s + (KronKind.pPrimeKind i).deg = 1 by omega]; decide
    rw [hsign, Units.neg_smul, one_smul]
    have hmul : ∀ (isX : Bool) (r : Fin 4),
        eEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R (.kron 1 isX) rfl * ac R r) (ppTgtVec R i u)) =
          (match i, u with
           | 0, u => if isX then b.1.1.2.1.1 ⟨hs⟩ r u.castSucc else b.1.1.2.1.1 ⟨hs⟩ r u.succ
           | 1, u => if isX then b.1.1.2.1.1 ⟨hs⟩ r u.castSucc else b.1.1.2.1.1 ⟨hs⟩ r u.succ
           | 2, u => u.elim0
           | m + 3, u =>
             if isX then (if hu : u.1 < m then b.1.1.2.1.1 ⟨hs⟩ r ⟨u.1, hu⟩ else 0)
             else (if hu : 0 < u.1 then b.1.1.2.1.1 ⟨hs⟩ r ⟨u.1 - 1, by have := u.2; dsimp [KronKind.pPrimeKind, KronKind.dimTgt, KronKind.dimSrc] at *; omega⟩ else 0)) +
          (if isX then (b.1.1.2.2.2 ⟨by dsimp [KronKind.deg] at hs ⊢; omega⟩).1 u r
           else (b.1.1.2.2.2 ⟨by dsimp [KronKind.deg] at hs ⊢; omega⟩).2 u r) := fun isX r ↦ by
      rw [p1AVal_mul_path, eEval_add, P1ZeroDiffRaw.action_pA, P1ZeroDiffRaw.action_pA, eEval_labelEnd_c]
      cases isX
      · rw [oSrcEval_aVal_kron1_pp, dif_tB (by dsimp [KronKind.deg] at hs ⊢; omega), (labelEnd_kron1_ppTgt R i u).2]
        rcases i with _ | _ | _ | m
        · rw [eEval_aVal_c_pp, dif_tB hs]; rfl
        · rw [eEval_aVal_c_pp, dif_tB hs]; rfl
        · exact u.elim0
        · dsimp only
          by_cases hu : 0 < u.1
          · rw [dif_tB hu, dif_tB hu, eEval_aVal_c_pp, dif_tB hs]; rfl
          · rw [dif_fB hu, dif_fB hu, map_zero, eEval_zero]; rfl
      · rw [oSrcEval_aVal_kron1_pp, dif_tB (by dsimp [KronKind.deg] at hs ⊢; omega), (labelEnd_kron1_ppTgt R i u).1]
        rcases i with _ | _ | _ | m
        · rw [eEval_aVal_c_pp, dif_tB hs]; rfl
        · rw [eEval_aVal_c_pp, dif_tB hs]; rfl
        · exact u.elim0
        · dsimp only
          by_cases hu : u.1 < m
          · rw [dif_tB hu, dif_tB hu, eEval_aVal_c_pp, dif_tB hs]; rfl
          · rw [dif_fB hu, dif_fB hu, map_zero, eEval_zero]; rfl
    rcases i with _ | _ | _ | m
    · fin_cases k <;>
      · dsimp only [p1LabelBoundary, xR, yR, KronKind.pPrimeKind, leftSymKronOp, leftSymPolyOp, LinearMap.coe_mk, AddHom.coe_mk]
        simp only [p1AVal_sub_path, eEval_sub, hmul]
        all_goals (try norm_num)
        try simp only [fin4_mk2, fin4_mk3]
        ring
    · fin_cases k <;>
      · dsimp only [p1LabelBoundary, xR, yR, KronKind.pPrimeKind, leftSymKronOp, leftSymPolyOp, LinearMap.coe_mk, AddHom.coe_mk]
        simp only [p1AVal_sub_path, eEval_sub, hmul]
        all_goals (try norm_num)
        try simp only [fin4_mk2, fin4_mk3]
        ring
    · exact u.elim0
    · fin_cases k <;>
      · dsimp only [p1LabelBoundary, xR, yR, KronKind.pPrimeKind, leftSymKronOp, leftSymDualOp, LinearMap.coe_mk, AddHom.coe_mk]
        simp only [p1AVal_sub_path, eEval_sub, hmul]
        all_goals (try norm_num)
        try simp only [fin4_mk2, fin4_mk3]
        by_cases h1 : u.1 < m <;> by_cases h2 : 0 < u.1 <;> simp [h1, h2] <;> ring

def hO1FromRPO : (i : ℕ) → {s : ℤ} →
    (kronRHomComplex R (.pPrimeKind i) (.poly 3)).X s →
    PLift (s + 1 = 1 + 0 - (KronKind.pKind i).deg) →
    Fin (KronKind.pKind i).dimSrc → Fin 3 → R
  | 0, _, r, h, u, v => (r.1 ⟨by have := h.down; dsimp [KronKind.pKind, KronKind.pPrimeKind, KronKind.deg] at *; omega⟩).1 u v
  | 1, _, r, h, u, v => (r.1 ⟨by have := h.down; dsimp [KronKind.pKind, KronKind.pPrimeKind, KronKind.deg] at *; omega⟩).1 u v
  | 2, _, _, _, u, _ => u.elim0
  | m + 3, _, r, h, u, v => (r.1 ⟨by have := h.down; dsimp [KronKind.pKind, KronKind.pPrimeKind, KronKind.deg] at *; omega⟩).1 u v

def hO0FromRPO : (i : ℕ) → {s : ℤ} →
    (kronRHomComplex R (.pPrimeKind i) (.poly 3)).X s →
    PLift (s + 1 = 1 + 0 - (KronKind.pKind i).deg + 1) →
    Fin (KronKind.pKind i).dimTgt → Fin 4 → R
  | 0, _, r, h, u, v =>
    (r.2 ⟨by have := h.down; dsimp [KronKind.pKind, KronKind.pPrimeKind, KronKind.deg] at *; omega⟩).1 u.succ v -
    (r.2 ⟨by have := h.down; dsimp [KronKind.pKind, KronKind.pPrimeKind, KronKind.deg] at *; omega⟩).2 u.castSucc v
  | 1, _, _, _, u, _ => u.elim0
  | 2, _, r, h, _, v =>
    (r.1 ⟨by have := h.down; dsimp [KronKind.pKind, KronKind.pPrimeKind, KronKind.deg] at *; omega⟩).2 0 v
  | m + 3, _, r, h, u, v =>
    (if hu : 0 < u.1 then (r.2 ⟨by have := h.down; dsimp [KronKind.pKind, KronKind.pPrimeKind, KronKind.deg] at *; omega⟩).1 ⟨u.1 - 1, by have := u.2; dsimp [KronKind.pKind, KronKind.pPrimeKind, KronKind.dimTgt] at *; omega⟩ v else 0) -
    (if hu : u.1 < m + 1 then (r.2 ⟨by have := h.down; dsimp [KronKind.pKind, KronKind.pPrimeKind, KronKind.deg] at *; omega⟩).2 ⟨u.1, hu⟩ v else 0)

/-- Exact `hO` differential: depends ONLY on `b.1.1.1.2` (`hO`) and `b.1.1.2.2` (`rPO`). -/
lemma gBlocks_d_hO_eq {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s) :
    ((gBlocksComplex R i j).d s b).1.1.1.2 =
      (fun h u v ↦ -(0 - (KronKind.pKind i).deg).negOnePow • hO1FromRPO R i b.1.1.2.2 h u v,
       fun h u v ↦ -(kronBilinOp R (.pKind i) (.poly 3) (b.1.1.1.2.1 ⟨by have := h.down; omega⟩) u v) -
          hO0FromRPO R i b.1.1.2.2 h u v) := by
  refine Prod.ext (funext fun h ↦ funext fun u ↦ funext fun v ↦ ?_)
    (funext fun h ↦ funext fun u ↦ funext fun v ↦ ?_)
  · have hs : s = 0 - (KronKind.pKind i).deg := by have := h.down; omega
    rw [gBlocks_d_hO1 R b h u v, p1AVal_d_pA R _ .h1 rfl (pSrcVec_mem R i u)]
    simp only [p1LabelBoundary, p1AVal_zero_path, smul_zero, add_zero, gradedSign_smul_eq,
      oTgtEval_zsmul, oTgtEval_sub, oTgtEval_labelEnd_h1, zero_sub]
    have hgs : s.negOnePow = (0 - (KronKind.pKind i).deg).negOnePow := congrArg Int.negOnePow hs
    rw [smul_neg, labelEnd_h1_pSrc, hgs]
    rcases i with _ | _ | _ | m
    · dsimp only [hO1FromRPO]
      have hneg1 : -((0 - (KronKind.pKind 0).deg).negOnePow) = -(-(KronKind.pKind 0).deg).negOnePow := by simp
      rw [oTgtEval_vVal_ppTgt, dif_tB (by dsimp [KronKind.pKind, KronKind.pPrimeKind, KronKind.deg] at *; omega),
        ← Units.neg_smul, hneg1]
    · dsimp only [hO1FromRPO]
      have hneg1 : -((0 - (KronKind.pKind 1).deg).negOnePow) = -(-(KronKind.pKind 1).deg).negOnePow := by simp
      rw [oTgtEval_vVal_ppTgt, dif_tB (by dsimp [KronKind.pKind, KronKind.pPrimeKind, KronKind.deg] at *; omega),
        ← Units.neg_smul, hneg1]
    · exact u.elim0
    · dsimp only [hO1FromRPO]
      have hneg1 : -((0 - (KronKind.pKind (m + 3)).deg).negOnePow) = -(-(KronKind.pKind (m + 3)).deg).negOnePow := by simp
      rw [oTgtEval_vVal_ppTgt, dif_tB (by dsimp [KronKind.pKind, KronKind.pPrimeKind, KronKind.deg] at *; omega),
        ← Units.neg_smul, hneg1]
  · have hs : s = 1 - (KronKind.pKind i).deg := by have := h.down; omega
    rw [gBlocks_d_hO0 R b h u v, p1AVal_d_pA R _ .h0 rfl (pTgtVec_mem R i u)]
    simp only [gradedSign_smul_eq, oSrcEval_zsmul, oSrcEval_add, oSrcEval_sub, oSrcEval_labelEnd_h0, zero_sub]
    have hsign : s.negOnePow * (KronKind.pKind i).deg.negOnePow = (-1 : ℤˣ) := by
      rw [← Int.negOnePow_add, show s + (KronKind.pKind i).deg = 1 by omega]; decide
    have hbdry : oSrcEval R j (p1AVal (gBlocksToP1Var R i j s b) (p1LabelBoundary R .h0) (pTgtVec R i u)) v =
        kronBilinOp R (.pKind i) (.poly 3) (b.1.1.1.2.1 ⟨by omega⟩) u v +
        (if i = 2 then 0 else hO0FromRPO R i b.1.1.2.2 h u v) := by
      have hterm : ∀ (bP bR : Bool),
          oSrcEval R j (p1AVal (gBlocksToP1Var R i j s b)
            (pA R (.kron 0 bP) rfl * ah1 R * pA R (.kron 1 bR) rfl) (pTgtVec R i u)) v =
          oSrcEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R (.kron 1 bR) rfl)
            ((graphRaw R i).labelEnd .h1 ((graphRaw R i).labelEnd (.kron 0 bP) (pTgtVec R i u)))) v +
          (if bR then polyMulX R 3 else polyMulY R 3)
            (oTgtEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R .h1 rfl)
              ((graphRaw R i).labelEnd (.kron 0 bP) (pTgtVec R i u)))) v := fun bP bR ↦ by
        rw [p1AVal_mul_path, oSrcEval_add, p1AVal_mul_path, map_add, oSrcEval_add]
        simp only [P1ZeroDiffRaw.action_pA, map_mul, MulOpposite.unop_mul, mul_apply_eq_comp]
        have hkill : oSrcEval R j ((graphRaw R j).labelEnd (.kron 1 bR)
            ((graphRaw R j).labelEnd .h1 (p1AVal (gBlocksToP1Var R i j s b) (pA R (.kron 0 bP) rfl) (pTgtVec R i u)))) v = 0 := by
          have hz : oTgtEval R j ((graphRaw R j).labelEnd .h1
              (p1AVal (gBlocksToP1Var R i j s b) (pA R (.kron 0 bP) rfl) (pTgtVec R i u))) = 0 :=
            funext fun w ↦ oTgtEval_labelEnd_h1 R j _ w
          cases bR
          · rw [(oSrcEval_labelEnd_kron1 R j _ v).2, hz, map_zero]; rfl
          · rw [(oSrcEval_labelEnd_kron1 R j _ v).1, hz, map_zero]; rfl
        rw [hkill, add_zero]
        cases bR
        · rw [(oSrcEval_labelEnd_kron1 R j _ v).2]; rfl
        · rw [(oSrcEval_labelEnd_kron1 R j _ v).1]; rfl
      have hbd0 : p1LabelBoundary (withPin := false) R .h0 =
          pA R (.kron 0 false) rfl * ah1 R * pA R (.kron 1 true) rfl -
          pA R (.kron 0 true) rfl * ah1 R * pA R (.kron 1 false) rfl := rfl
      rw [hbd0, p1AVal_sub_path, oSrcEval_sub, hterm false true, hterm true false]
      rcases i with _ | _ | _ | m
      · rw [(labelEnd_kron0_pTgt R 0 u).2, (labelEnd_kron0_pTgt R 0 u).1,
          labelEnd_h1_pSrc, labelEnd_h1_pSrc]
        dsimp only [hO0FromRPO]
        rw [oSrcEval_aVal_kron1_pp, dif_tB (by dsimp [KronKind.pKind, KronKind.pPrimeKind, KronKind.deg] at *; omega),
          oSrcEval_aVal_kron1_pp, dif_tB (by dsimp [KronKind.pKind, KronKind.pPrimeKind, KronKind.deg] at *; omega)]
        have h1 : oTgtEval R j (p1AVal (gBlocksToP1Var R 0 j s b) (pA R .h1 rfl) (pSrcVec R 0 u.succ)) =
            b.1.1.1.2.1 ⟨by dsimp [KronKind.pKind, KronKind.deg] at hs ⊢; omega⟩ u.succ :=
          funext fun w ↦ by rw [oTgtEval_aVal_h1, dif_tB (by dsimp [KronKind.pKind, KronKind.deg] at hs ⊢; omega)]
        have h2 : oTgtEval R j (p1AVal (gBlocksToP1Var R 0 j s b) (pA R .h1 rfl) (pSrcVec R 0 u.castSucc)) =
            b.1.1.1.2.1 ⟨by dsimp [KronKind.pKind, KronKind.deg] at hs ⊢; omega⟩ u.castSucc :=
          funext fun w ↦ by rw [oTgtEval_aVal_h1, dif_tB (by dsimp [KronKind.pKind, KronKind.deg] at hs ⊢; omega)]
        rw [h1, h2]
        dsimp only [kronBilinOp, LinearMap.coe_mk, AddHom.coe_mk, KronKind.pKind]
        rw [finLinEquiv_symm_poly_yAct, finLinEquiv_symm_poly_xAct]; dsimp only [KronKind.xAct, KronKind.yAct]; simp; ring
      · exact u.elim0
      · rw [(labelEnd_kron0_pTgt R 2 u).2, (labelEnd_kron0_pTgt R 2 u).1]
        rcases u with ⟨u, hu⟩; have : u = 0 := (by dsimp [KronKind.pKind, KronKind.dimTgt] at hu; omega); subst this
        simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, map_zero, oTgtEval_zero, oSrcEval_zero]
        dsimp only [kronBilinOp, LinearMap.coe_mk, AddHom.coe_mk, KronKind.pKind]
        rw [finLinEquiv_symm_dual_yAct, finLinEquiv_symm_dual_xAct]
        have hz : oTgtEval R j 0 = 0 := funext (oTgtEval_zero R j)
        simp [hz]
      · rw [(labelEnd_kron0_pTgt R (m + 3) u).2, (labelEnd_kron0_pTgt R (m + 3) u).1]
        dsimp only [kronBilinOp, LinearMap.coe_mk, AddHom.coe_mk, KronKind.pKind, hO0FromRPO]
        rw [finLinEquiv_symm_dual_yAct, finLinEquiv_symm_dual_xAct]
        dsimp only [KronKind.xAct, KronKind.yAct]
        have hne2 : ¬ (m + 1 + 1 + 1 = 2) := by omega
        rw [if_fB hne2]
        have hu_lt := u.2; dsimp [KronKind.pKind, KronKind.dimTgt] at hu_lt
        have hzero : oTgtEval R j 0 = 0 := funext (oTgtEval_zero R j)
        by_cases h1 : 0 < u.1 <;> by_cases h2 : u.1 < m + 1
        · rw [dif_tB h1, dif_tB h1, dif_tB h2, dif_tB h2, dif_tB h1, dif_tB h2,
            labelEnd_h1_pSrc, labelEnd_h1_pSrc]
          rw [oSrcEval_aVal_kron1_pp, dif_tB (by dsimp [KronKind.pKind, KronKind.pPrimeKind, KronKind.deg] at hs ⊢; omega),
            oSrcEval_aVal_kron1_pp, dif_tB (by dsimp [KronKind.pKind, KronKind.pPrimeKind, KronKind.deg] at hs ⊢; omega)]
          have hy : oTgtEval R j (p1AVal (gBlocksToP1Var R (m + 3) j s b) (pA R .h1 rfl)
              (pSrcVec R (m + 3) ⟨u.1 - 1, by dsimp [KronKind.pKind, KronKind.dimSrc]; omega⟩)) =
              b.1.1.1.2.1 ⟨by dsimp [KronKind.pKind, KronKind.deg] at hs ⊢; omega⟩ ⟨u.1 - 1, by dsimp [KronKind.pKind, KronKind.dimSrc]; omega⟩ :=
            funext fun w ↦ by rw [oTgtEval_aVal_h1, dif_tB (by dsimp [KronKind.pKind, KronKind.deg] at hs ⊢; omega)]
          have hx : oTgtEval R j (p1AVal (gBlocksToP1Var R (m + 3) j s b) (pA R .h1 rfl) (pSrcVec R (m + 3) ⟨u.1, h2⟩)) =
              b.1.1.1.2.1 ⟨by dsimp [KronKind.pKind, KronKind.deg] at hs ⊢; omega⟩ ⟨u.1, h2⟩ :=
            funext fun w ↦ by rw [oTgtEval_aVal_h1, dif_tB (by dsimp [KronKind.pKind, KronKind.deg] at hs ⊢; omega)]
          rw [hy, hx]; simp only [ite_true, Bool.false_eq_true, ↓reduceIte]; ring
        · rw [dif_tB h1, dif_tB h1, dif_fB h2, dif_fB h2, dif_tB h1, dif_fB h2,
            labelEnd_h1_pSrc, map_zero, map_zero, map_zero, hzero, oSrcEval_zero, map_zero]
          rw [oSrcEval_aVal_kron1_pp, dif_tB (by dsimp [KronKind.pKind, KronKind.pPrimeKind, KronKind.deg] at hs ⊢; omega)]
          have hy : oTgtEval R j (p1AVal (gBlocksToP1Var R (m + 3) j s b) (pA R .h1 rfl)
              (pSrcVec R (m + 3) ⟨u.1 - 1, by dsimp [KronKind.pKind, KronKind.dimSrc]; omega⟩)) =
              b.1.1.1.2.1 ⟨by dsimp [KronKind.pKind, KronKind.deg] at hs ⊢; omega⟩ ⟨u.1 - 1, by dsimp [KronKind.pKind, KronKind.dimSrc]; omega⟩ :=
            funext fun w ↦ by rw [oTgtEval_aVal_h1, dif_tB (by dsimp [KronKind.pKind, KronKind.deg] at hs ⊢; omega)]
          rw [hy]; simp only [Pi.zero_apply, map_zero, ite_true, Bool.false_eq_true, ↓reduceIte]; ring
        · rw [dif_fB h1, dif_fB h1, dif_tB h2, dif_tB h2, dif_fB h1, dif_tB h2,
            labelEnd_h1_pSrc, map_zero, map_zero, map_zero, hzero, oSrcEval_zero, map_zero]
          rw [oSrcEval_aVal_kron1_pp, dif_tB (by dsimp [KronKind.pKind, KronKind.pPrimeKind, KronKind.deg] at hs ⊢; omega)]
          have hx : oTgtEval R j (p1AVal (gBlocksToP1Var R (m + 3) j s b) (pA R .h1 rfl) (pSrcVec R (m + 3) ⟨u.1, h2⟩)) =
              b.1.1.1.2.1 ⟨by dsimp [KronKind.pKind, KronKind.deg] at hs ⊢; omega⟩ ⟨u.1, h2⟩ :=
            funext fun w ↦ by rw [oTgtEval_aVal_h1, dif_tB (by dsimp [KronKind.pKind, KronKind.deg] at hs ⊢; omega)]
          rw [hx]; simp only [Pi.zero_apply, map_zero, ite_true, Bool.false_eq_true, ↓reduceIte]; ring
        · rw [dif_fB h1, dif_fB h1, dif_fB h2, dif_fB h2, dif_fB h1, dif_fB h2,
            map_zero, map_zero, map_zero, hzero, oSrcEval_zero, map_zero]
          simp only [Pi.zero_apply, map_zero, oSrcEval_zero, ite_true, Bool.false_eq_true, ↓reduceIte]; ring
    rw [smul_add, smul_neg, smul_smul, hsign, Units.neg_smul, one_smul, hbdry, labelEnd_h0_pTgt]
    rcases i with _ | _ | _ | m
    · rw [map_zero, oSrcEval_zero, smul_zero, neg_zero, zero_add, if_fB (by omega)]; ring
    · exact u.elim0
    · have hs2 : s = 0 := by dsimp [KronKind.pKind, KronKind.deg] at hs; omega
      have hgs : s.negOnePow = 1 := by rw [hs2]; exact Int.negOnePow_zero
      dsimp only [hO0FromRPO]
      rw [oSrcEval_vVal_ppSrc, dif_tB (by dsimp [KronKind.pPrimeKind, KronKind.deg]; omega),
        hgs, one_smul, if_tB rfl]; ring
    · rw [map_zero, oSrcEval_zero, smul_zero, neg_zero, zero_add, if_fB (by omega)]; ring

def rel1FromTop : (i : ℕ) → {s : ℤ} →
    (SDR.twoTermComplex (1 - (KronKind.pPrimeKind i).deg) (leftSymKronOp R 4 (.pPrimeKind i))).X s →
    (kronRHomComplex R (.pPrimeKind i) (.poly 3)).X s →
    PLift (s + 1 = 2 - (KronKind.pKind i).deg) →
    Fin 3 → Fin (KronKind.pKind i).dimSrc → R
  | 0, _, cP, rPO, h, k, u =>
    cP.1 ⟨by have := h.down; dsimp [KronKind.pKind, KronKind.pPrimeKind, KronKind.deg] at *; omega⟩ ⟨k.1, by omega⟩ u.castSucc +
    (rPO.2 ⟨by have := h.down; dsimp [KronKind.pKind, KronKind.pPrimeKind, KronKind.deg] at *; omega⟩).1 u ⟨k.1, by dsimp [KronKind.dimSrc]; omega⟩
  | 1, _, cP, rPO, h, k, u =>
    cP.1 ⟨by have := h.down; dsimp [KronKind.pKind, KronKind.pPrimeKind, KronKind.deg] at *; omega⟩ ⟨k.1, by omega⟩ u.castSucc +
    (rPO.2 ⟨by have := h.down; dsimp [KronKind.pKind, KronKind.pPrimeKind, KronKind.deg] at *; omega⟩).1 u ⟨k.1, by dsimp [KronKind.dimSrc]; omega⟩
  | 2, _, _, _, _, _, u => u.elim0
  | m + 3, _, cP, rPO, h, k, u =>
    (if hu : u.1 < m then cP.1 ⟨by have := h.down; dsimp [KronKind.pKind, KronKind.pPrimeKind, KronKind.deg] at *; omega⟩ ⟨k.1, by omega⟩ ⟨u.1, hu⟩ else 0) +
    (rPO.2 ⟨by have := h.down; dsimp [KronKind.pKind, KronKind.pPrimeKind, KronKind.deg] at *; omega⟩).1 u ⟨k.1, by dsimp [KronKind.dimSrc]; omega⟩

def rel1SFromCP : (i : ℕ) → {s : ℤ} →
    (SDR.twoTermComplex (1 - (KronKind.pPrimeKind i).deg) (leftSymKronOp R 4 (.pPrimeKind i))).X s →
    PLift (s + 1 = 2 - (KronKind.pKind i).deg + 1) →
    Fin 4 → Fin (KronKind.pKind i).dimTgt → R
  | 0, _, cP, h, k, u =>
    if k.1 = 0 then cP.2 ⟨by have := h.down; dsimp [KronKind.pKind, KronKind.pPrimeKind, KronKind.deg] at *; omega⟩ 0 u.castSucc
    else cP.2 ⟨by have := h.down; dsimp [KronKind.pKind, KronKind.pPrimeKind, KronKind.deg] at *; omega⟩ k.castSucc u.castSucc +
         (if k.1 = 3 then cP.2 ⟨by have := h.down; dsimp [KronKind.pKind, KronKind.pPrimeKind, KronKind.deg] at *; omega⟩ 4 u.succ else 0)
  | 1, _, _, _, _, u => u.elim0
  | 2, _, cP, h, k, _ =>
    if k.1 = 0 then cP.1 ⟨by have := h.down; dsimp [KronKind.pKind, KronKind.pPrimeKind, KronKind.deg] at *; omega⟩ 0 0
    else -(cP.1 ⟨by have := h.down; dsimp [KronKind.pKind, KronKind.pPrimeKind, KronKind.deg] at *; omega⟩ k 0)
  | m + 3, _, cP, h, k, u =>
    if k.1 = 0 then
      if hu : u.1 < m + 1 then cP.2 ⟨by have := h.down; dsimp [KronKind.pKind, KronKind.pPrimeKind, KronKind.deg] at *; omega⟩ 0 ⟨u.1, hu⟩ else 0
    else
      (if hu : u.1 < m + 1 then cP.2 ⟨by have := h.down; dsimp [KronKind.pKind, KronKind.pPrimeKind, KronKind.deg] at *; omega⟩ k.castSucc ⟨u.1, hu⟩ else 0) +
      (if h3 : k.1 = 3 ∧ 0 < u.1 then cP.2 ⟨by have := h.down; dsimp [KronKind.pKind, KronKind.pPrimeKind, KronKind.deg] at *; omega⟩ 4 ⟨u.1 - 1, by have := u.2; dsimp [KronKind.pKind, KronKind.pPrimeKind, KronKind.dimTgt] at *; omega⟩ else 0)

/-- Exact `rel1` differential: depends ONLY on `b.1.1` (`rel1`, `hO`, `cP`, `rPO`). -/
lemma gBlocks_d_rel1_eq {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s) :
    ((gBlocksComplex R i j).d s b).1.1.1.1 =
      (fun h k u ↦ -(b.1.1.1.2.1 ⟨by have := h.down; omega⟩ u k) - rel1FromTop R i b.1.1.2.1 b.1.1.2.2 h k u,
       fun h k u ↦ leftSymKronOp R 3 (.pKind i) (b.1.1.1.1.1 ⟨by have := h.down; omega⟩) k u -
          ((if k.1 = 0 then b.1.1.1.2.2 ⟨by have := h.down; omega⟩ u 0
            else -(b.1.1.1.2.2 ⟨by have := h.down; omega⟩ u k)) +
           rel1SFromCP R i b.1.1.2.1 h k u)) := by
  refine Prod.ext (funext fun h ↦ funext fun k ↦ funext fun u ↦ ?_)
    (funext fun h ↦ funext fun k ↦ funext fun u ↦ ?_)
  · have hs : s = 1 - (KronKind.pKind i).deg := by have := h.down; omega
    rw [gBlocks_d_rel1 R b h k u, p1AVal_d_pA R _ (.rel1 k) rfl (pSrcVec_mem R i u)]
    simp only [labelEnd_rel1_zero, LinearMap.zero_apply, map_zero, sub_self, zero_add,
      gradedSign_smul_eq, smul_smul, eEval_zsmul]
    have hsign : s.negOnePow * (KronKind.pKind i).deg.negOnePow = (-1 : ℤˣ) := by
      rw [← Int.negOnePow_add, show s + (KronKind.pKind i).deg = 1 by omega]; decide
    rw [hsign, Units.neg_smul, one_smul]
    have hbd : p1LabelBoundary (withPin := false) R (.rel1 k) = ah1 R * xR R * ac R ⟨k.1, by omega⟩ := by
      fin_cases k <;> rfl
    rw [hbd, p1AVal_mul_path, eEval_add, p1AVal_mul_path, map_add, eEval_add]
    simp only [P1ZeroDiffRaw.action_pA, map_mul, MulOpposite.unop_mul, mul_apply_eq_comp,
      eEval_labelEnd_c, (oSrcEval_labelEnd_kron1 R j _ _).1]
    have hh1 : polyMulX R 3 (oTgtEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R .h1 rfl) (pSrcVec R i u))) ⟨k.1, by omega⟩ =
        b.1.1.1.2.1 ⟨by omega⟩ u k := by
      dsimp only [polyMulX, mkLM, LinearMap.coe_mk, AddHom.coe_mk]
      rw [dif_tB k.2, oTgtEval_aVal_h1, dif_tB (by omega)]
    rw [hh1, labelEnd_h1_pSrc]
    rcases i with _ | _ | _ | m
    · dsimp only [rel1FromTop]
      rw [(labelEnd_kron1_ppTgt R 0 u).1, eEval_aVal_c_pp, dif_tB (by dsimp [KronKind.pKind, KronKind.pPrimeKind, KronKind.deg] at hs ⊢; omega),
        oSrcEval_aVal_kron1_pp, dif_tB (by dsimp [KronKind.pKind, KronKind.pPrimeKind, KronKind.deg] at hs ⊢; omega)]
      simp only [ite_true]; ring
    · dsimp only [rel1FromTop]
      rw [(labelEnd_kron1_ppTgt R 1 u).1, eEval_aVal_c_pp, dif_tB (by dsimp [KronKind.pKind, KronKind.pPrimeKind, KronKind.deg] at hs ⊢; omega),
        oSrcEval_aVal_kron1_pp, dif_tB (by dsimp [KronKind.pKind, KronKind.pPrimeKind, KronKind.deg] at hs ⊢; omega)]
      simp only [ite_true]; ring
    · exact u.elim0
    · dsimp only [rel1FromTop]
      rw [(labelEnd_kron1_ppTgt R (m + 3) u).1, oSrcEval_aVal_kron1_pp,
        dif_tB (by dsimp [KronKind.pKind, KronKind.pPrimeKind, KronKind.deg] at hs ⊢; omega)]
      simp only [ite_true]
      by_cases hu : u.1 < m
      · rw [dif_tB hu, dif_tB hu, eEval_aVal_c_pp, dif_tB (by dsimp [KronKind.pKind, KronKind.pPrimeKind, KronKind.deg] at hs ⊢; omega)]; ring
      · rw [dif_fB hu, dif_fB hu, map_zero, eEval_zero]; ring
  · have hs : s = 2 - (KronKind.pKind i).deg := by have := h.down; omega
    rw [gBlocks_d_rel1S R b h k u, p1AVal_d_pA R _ (.rel1S k) rfl (pTgtVec_mem R i u)]
    simp only [labelEnd_rel1S_zero, LinearMap.zero_apply, map_zero, sub_self, zero_add,
      gradedSign_smul_eq, smul_smul, eEval_zsmul]
    have hsign : s.negOnePow * (KronKind.pKind i).deg.negOnePow = (1 : ℤˣ) := by
      rw [← Int.negOnePow_add, show s + (KronKind.pKind i).deg = 2 by omega]; decide
    rw [hsign, one_smul]
    have hmul_rel1 : ∀ (isX : Bool) (r : Fin 3),
        eEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R (.kron 0 isX) rfl * ar1 R r) (pTgtVec R i u)) =
          match i, u with
          | 0, u => if isX then b.1.1.1.1.1 ⟨hs⟩ r u.castSucc else b.1.1.1.1.1 ⟨hs⟩ r u.succ
          | 1, u => u.elim0
          | m + 2, u =>
            if isX then (if hu : u.1 < m then b.1.1.1.1.1 ⟨hs⟩ r ⟨u.1, hu⟩ else 0)
            else (if hu : 0 < u.1 then b.1.1.1.1.1 ⟨hs⟩ r ⟨u.1 - 1, by have := u.2; dsimp [KronKind.pKind, KronKind.dimTgt, KronKind.dimSrc] at *; omega⟩ else 0) := fun isX r ↦ by
      rw [p1AVal_mul_path, eEval_add, P1ZeroDiffRaw.action_pA, P1ZeroDiffRaw.action_pA,
        labelEnd_rel1_zero, LinearMap.zero_apply, eEval_zero, add_zero]
      cases isX
      · rw [(labelEnd_kron0_pTgt R i u).2]
        rcases i with _ | _ | m
        · rw [eEval_aVal_rel1, dif_tB hs]; rfl
        · exact u.elim0
        · dsimp only
          by_cases hu : 0 < u.1
          · rw [dif_tB hu, dif_tB hu, eEval_aVal_rel1, dif_tB hs]; rfl
          · rw [dif_fB hu, dif_fB hu, map_zero, eEval_zero]; rfl
      · rw [(labelEnd_kron0_pTgt R i u).1]
        rcases i with _ | _ | m
        · rw [eEval_aVal_rel1, dif_tB hs]; rfl
        · exact u.elim0
        · dsimp only
          by_cases hu : u.1 < m
          · rw [dif_tB hu, dif_tB hu, eEval_aVal_rel1, dif_tB hs]; rfl
          · rw [dif_fB hu, dif_fB hu, map_zero, eEval_zero]; rfl
    have hmul_h0c : ∀ (r : Fin 4),
        eEval R j (p1AVal (gBlocksToP1Var R i j s b) (ah0 R * ac R r) (pTgtVec R i u)) =
          b.1.1.1.2.2 ⟨by omega⟩ u r +
          (match i, b, hs with
           | 2, b, hs => b.1.1.2.1.1 ⟨by dsimp [KronKind.pKind, KronKind.pPrimeKind, KronKind.deg] at hs ⊢; omega⟩ r 0
           | 0, _, _ | 1, _, _ | _ + 3, _, _ => 0) := fun r ↦ by
      rw [p1AVal_mul_path, eEval_add, P1ZeroDiffRaw.action_pA, P1ZeroDiffRaw.action_pA,
        eEval_labelEnd_c, oSrcEval_aVal_h0, dif_tB (by omega)]
      rcases i with _ | _ | _ | m
      · rw [labelEnd_h0_pTgt, map_zero, eEval_zero]; exact (zero_add _).trans (add_zero _).symm
      · exact u.elim0
      · rw [labelEnd_h0_pTgt, eEval_aVal_c_pp, dif_tB (by dsimp [KronKind.pKind, KronKind.pPrimeKind, KronKind.deg] at hs ⊢; omega), add_comm]
      · rw [labelEnd_h0_pTgt, map_zero, eEval_zero]; exact (zero_add _).trans (add_zero _).symm
    have hmul_hcR : ∀ (isX : Bool) (r : Fin 5),
        eEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R (.kron 0 isX) rfl * ah1 R * acR R r) (pTgtVec R i u)) =
          match i, u, b, hs with
          | 0, u, b, hs => if isX then b.1.1.2.1.2 ⟨by dsimp [KronKind.pKind, KronKind.pPrimeKind, KronKind.deg] at hs ⊢; omega⟩ r u.castSucc
                           else b.1.1.2.1.2 ⟨by dsimp [KronKind.pKind, KronKind.pPrimeKind, KronKind.deg] at hs ⊢; omega⟩ r u.succ
          | 1, u, _, _ => u.elim0
          | 2, _, _, _ => 0
          | m + 3, u, b, hs =>
            if isX then (if hu : u.1 < m + 1 then b.1.1.2.1.2 ⟨by dsimp [KronKind.pKind, KronKind.pPrimeKind, KronKind.deg] at hs ⊢; omega⟩ r ⟨u.1, hu⟩ else 0)
            else (if hu : 0 < u.1 then b.1.1.2.1.2 ⟨by dsimp [KronKind.pKind, KronKind.pPrimeKind, KronKind.deg] at hs ⊢; omega⟩ r ⟨u.1 - 1, by have := u.2; dsimp [KronKind.pKind, KronKind.pPrimeKind, KronKind.dimTgt] at *; omega⟩ else 0) := fun isX r ↦ by
      rw [p1AVal_mul_path, eEval_add, P1ZeroDiffRaw.action_pA, labelEnd_cR_zero, LinearMap.zero_apply,
        eEval_zero, add_zero, map_mul, MulOpposite.unop_mul, mul_apply_eq_comp,
        P1ZeroDiffRaw.action_pA, P1ZeroDiffRaw.action_pA]
      cases isX
      · rw [(labelEnd_kron0_pTgt R i u).2]
        rcases i with _ | _ | _ | m
        · rw [labelEnd_h1_pSrc, eEval_aVal_cR_pp, dif_tB (by dsimp [KronKind.pKind, KronKind.pPrimeKind, KronKind.deg] at hs ⊢; omega)]; rfl
        · exact u.elim0
        · rcases u with ⟨u, hu⟩; have : u = 0 := (by dsimp [KronKind.pKind, KronKind.dimTgt] at hu; omega); subst this; simp [eEval_zero]
        · dsimp only
          by_cases hu : 0 < u.1
          · rw [dif_tB hu, dif_tB hu, labelEnd_h1_pSrc, eEval_aVal_cR_pp,
              dif_tB (by dsimp [KronKind.pKind, KronKind.pPrimeKind, KronKind.deg] at hs ⊢; omega)]; rfl
          · rw [dif_fB hu, dif_fB hu, map_zero, map_zero, eEval_zero]; rfl
      · rw [(labelEnd_kron0_pTgt R i u).1]
        rcases i with _ | _ | _ | m
        · rw [labelEnd_h1_pSrc, eEval_aVal_cR_pp, dif_tB (by dsimp [KronKind.pKind, KronKind.pPrimeKind, KronKind.deg] at hs ⊢; omega)]; rfl
        · exact u.elim0
        · rcases u with ⟨u, hu⟩; have : u = 0 := (by dsimp [KronKind.pKind, KronKind.dimTgt] at hu; omega); subst this; simp [eEval_zero]
        · dsimp only
          by_cases hu : u.1 < m + 1
          · rw [dif_tB hu, dif_tB hu, labelEnd_h1_pSrc, eEval_aVal_cR_pp,
              dif_tB (by dsimp [KronKind.pKind, KronKind.pPrimeKind, KronKind.deg] at hs ⊢; omega)]; rfl
          · rw [dif_fB hu, dif_fB hu, map_zero, map_zero, eEval_zero]; rfl
    rcases i with _ | _ | _ | m
    · fin_cases k <;>
      · dsimp only [p1LabelBoundary, xP, yP, KronKind.pKind, leftSymKronOp, leftSymPolyOp, LinearMap.coe_mk, AddHom.coe_mk, rel1SFromCP]
        simp only [p1AVal_sub_path, p1AVal_add_path, p1AVal_neg_path, eEval_sub, eEval_add, eEval_neg,
          hmul_rel1, hmul_h0c, hmul_hcR]
        (try norm_num); (try simp only [fin4_mk2, fin4_mk3]); (try ring)
    · exact u.elim0
    · rcases u with ⟨u, hu⟩; have : u = 0 := (by dsimp [KronKind.pKind, KronKind.dimTgt] at hu; omega); subst this
      fin_cases k <;>
      · dsimp only [p1LabelBoundary, xP, yP, KronKind.pKind, leftSymKronOp, leftSymDualOp, LinearMap.coe_mk, AddHom.coe_mk, rel1SFromCP]
        simp only [p1AVal_sub_path, p1AVal_add_path, p1AVal_neg_path, eEval_sub, eEval_add, eEval_neg,
          hmul_rel1, hmul_h0c, hmul_hcR]
        (try norm_num); (try simp only [fin4_mk2, fin4_mk3]); (try ring)
    · fin_cases k <;>
      · dsimp only [p1LabelBoundary, xP, yP, KronKind.pKind, leftSymKronOp, leftSymDualOp, LinearMap.coe_mk, AddHom.coe_mk, rel1SFromCP]
        simp only [p1AVal_sub_path, p1AVal_add_path, p1AVal_neg_path, eEval_sub, eEval_add, eEval_neg,
          hmul_rel1, hmul_h0c, hmul_hcR]
        (try norm_num); (try simp only [fin4_mk2, fin4_mk3])
        first | done | (by_cases h1 : u.1 < m + 1 <;> by_cases h2 : 0 < u.1 <;> simp [h1, h2] <;> (try ring))

/-! ### 1.3 Exact `GOdom` differential (`rOP`, `aO`, `bO`, `rel2O`) for arbitrary `b : GBlocksX R i j s` -/

lemma gBlocks_d_rOP_eq {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s) :
    ((gBlocksComplex R i j).d s b).1.2.2 =
      (((KronKind.pPrimeKind j).deg - 0).negOnePow •
        (kronRHomComplex R (.poly 3) (.pPrimeKind j)).d s b.1.2.2) := by
  refine Prod.ext (by rw [(gBlocks_d_verts_zero R b).2.1]; funext h; dsimp only [kronRHomComplex, SDR.twoTermComplex]; exact (smul_zero _).symm)
    (funext fun h ↦ Prod.ext (funext fun u ↦ funext fun v ↦ ?_) (funext fun u ↦ funext fun v ↦ ?_))
  · have hs : s = (KronKind.pPrimeKind j).deg - (KronKind.poly 3).deg := by have := h.down; omega
    rw [(gBlocks_d_rOP_kron R b h u v).1, p1AVal_d_pA R _ (.kron 1 true) rfl (oTgtVec_mem R i u)]
    simp only [p1LabelBoundary, p1AVal_zero_path, smul_zero, add_zero, gradedSign_smul_eq,
      ppSrcEval_zsmul, ppSrcEval_sub, (ppSrcEval_labelEnd_kron1 R j _ v).1, (labelEnd_kron1_oTgt R i u).1]
    have hvt : ppTgtEval R j (p1VVal (gBlocksToP1Var R i j s b) (oTgtVec R i u)) =
        (b.1.2.2.1 ⟨hs⟩).1 u := funext fun w ↦ by rw [ppTgtEval_vVal_oTgt, dif_tB hs]
    have hgs : s.negOnePow = ((KronKind.pPrimeKind j).deg - 0).negOnePow := congrArg Int.negOnePow hs
    rw [hvt, ppSrcEval_vVal_oSrc, dif_tB hs]
    change s.negOnePow • ((KronKind.pPrimeKind j).xAct R _ v - _) =
      ((KronKind.pPrimeKind j).deg - 0).negOnePow • ((KronKind.pPrimeKind j).xAct R _ v -
        (finLinEquiv R 4 (Fin (KronKind.pPrimeKind j).dimSrc → R)).symm _ ((KronKind.poly 3).xAct R (Pi.single u 1)) v)
    rw [finLinEquiv_symm_poly_xAct, hgs]
  · have hs : s = (KronKind.pPrimeKind j).deg - (KronKind.poly 3).deg := by have := h.down; omega
    rw [(gBlocks_d_rOP_kron R b h u v).2, p1AVal_d_pA R _ (.kron 1 false) rfl (oTgtVec_mem R i u)]
    simp only [p1LabelBoundary, p1AVal_zero_path, smul_zero, add_zero, gradedSign_smul_eq,
      ppSrcEval_zsmul, ppSrcEval_sub, (ppSrcEval_labelEnd_kron1 R j _ v).2, (labelEnd_kron1_oTgt R i u).2]
    have hvt : ppTgtEval R j (p1VVal (gBlocksToP1Var R i j s b) (oTgtVec R i u)) =
        (b.1.2.2.1 ⟨hs⟩).1 u := funext fun w ↦ by rw [ppTgtEval_vVal_oTgt, dif_tB hs]
    have hgs : s.negOnePow = ((KronKind.pPrimeKind j).deg - 0).negOnePow := congrArg Int.negOnePow hs
    rw [hvt, ppSrcEval_vVal_oSrc, dif_tB hs]
    change s.negOnePow • ((KronKind.pPrimeKind j).yAct R _ v - _) =
      ((KronKind.pPrimeKind j).deg - 0).negOnePow • ((KronKind.pPrimeKind j).yAct R _ v -
        (finLinEquiv R 4 (Fin (KronKind.pPrimeKind j).dimSrc → R)).symm _ ((KronKind.poly 3).yAct R (Pi.single u 1)) v)
    rw [finLinEquiv_symm_poly_yAct, hgs]

def aOFromROP : (j : ℕ) → {s : ℤ} →
    (kronRHomComplex R (.poly 3) (.pPrimeKind j)).X s →
    PLift (s + 1 = 1 - 0) → Fin 3 → Fin 4 → R
  | 0, _, r, h, k, u => (r.1 ⟨by have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega⟩).2 u k
  | 1, _, r, h, k, u => if hk : k.1 < 2 then (r.1 ⟨by have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega⟩).2 u ⟨k.1, hk⟩ else 0
  | 2, _, r, h, k, u => if k.1 = 0 then (r.1 ⟨by have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega⟩).2 u 0 else 0
  | _ + 3, _, _, _, _, _ => 0

def aROFromROP : (j : ℕ) → {s : ℤ} →
    (kronRHomComplex R (.poly 3) (.pPrimeKind j)).X s →
    PLift (s + 1 = 1 - 0 + 1) → Fin 4 → Fin 3 → R
  | 0, _, r, h, k, u =>
    if hk0 : k.1 = 0 then (r.2 ⟨by have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega⟩).2 u 0
    else (r.2 ⟨by have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega⟩).1 u ⟨k.1 - 1, by dsimp [KronKind.pPrimeKind, KronKind.dimSrc]; omega⟩ -
      (if hk3 : k.1 < 3 then (r.2 ⟨by have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega⟩).2 u ⟨k.1, hk3⟩ else 0)
  | 1, _, r, h, k, u =>
    if hk0 : k.1 = 0 then (r.2 ⟨by have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega⟩).2 u 0
    else (if hk1 : k.1 - 1 < 2 then (r.2 ⟨by have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega⟩).1 u ⟨k.1 - 1, hk1⟩ else 0) -
      (if hk2 : k.1 < 2 then (r.2 ⟨by have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega⟩).2 u ⟨k.1, hk2⟩ else 0)
  | 2, _, r, h, k, u =>
    if k.1 = 0 then (r.2 ⟨by have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega⟩).2 u 0
    else if k.1 = 1 then (r.2 ⟨by have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega⟩).1 u 0
    else 0
  | _ + 3, _, r, h, k, u =>
    if k.1 = 0 then (r.1 ⟨by have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega⟩).1 u 0 else 0

def bOFromROP : (j : ℕ) → {s : ℤ} →
    (kronRHomComplex R (.poly 3) (.pPrimeKind j)).X s →
    PLift (s + 1 = 1 - 0) → Fin 3 → Fin 4 → R
  | 0, _, r, h, k, u => (r.1 ⟨by have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega⟩).2 u k
  | 1, _, r, h, k, u => if hk : 1 ≤ k.1 then (r.1 ⟨by have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega⟩).2 u ⟨k.1 - 1, by dsimp [KronKind.pPrimeKind, KronKind.dimSrc]; omega⟩ else 0
  | 2, _, r, h, k, u => if k.1 = 2 then (r.1 ⟨by have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega⟩).2 u 0 else 0
  | _ + 3, _, _, _, _, _ => 0

def bROFromROP : (j : ℕ) → {s : ℤ} →
    (kronRHomComplex R (.poly 3) (.pPrimeKind j)).X s →
    PLift (s + 1 = 1 - 0 + 1) → Fin 4 → Fin 3 → R
  | 0, _, r, h, k, u =>
    if hk0 : k.1 = 0 then (r.2 ⟨by have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega⟩).2 u 0
    else (r.2 ⟨by have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega⟩).1 u ⟨k.1 - 1, by dsimp [KronKind.pPrimeKind, KronKind.dimSrc]; omega⟩ -
      (if hk3 : k.1 < 3 then (r.2 ⟨by have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega⟩).2 u ⟨k.1, hk3⟩ else 0)
  | 1, _, r, h, k, u =>
    if k.1 = 0 then 0
    else (if hk1 : 1 ≤ k.1 - 1 then (r.2 ⟨by have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega⟩).1 u ⟨k.1 - 2, by dsimp [KronKind.pPrimeKind, KronKind.dimSrc]; omega⟩ else 0) -
      (if hk2 : k.1 < 3 then (r.2 ⟨by have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega⟩).2 u ⟨k.1 - 1, by dsimp [KronKind.pPrimeKind, KronKind.dimSrc]; omega⟩ else 0)
  | 2, _, r, h, k, u =>
    if k.1 = 2 then -(r.2 ⟨by have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega⟩).2 u 0
    else if k.1 = 3 then (r.2 ⟨by have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega⟩).1 u 0
    else 0
  | m + 3, _, r, h, k, u =>
    if k.1 = 3 then -((r.1 ⟨by have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega⟩).1 u (Fin.last m)) else 0

/-- Exact `aO` and `bO` differential: depends ONLY on `b.1.2.1.2` (`aO, bO`) and `b.1.2.2` (`rOP`). -/
lemma gBlocks_d_aO_bO_eq {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s) :
    ((gBlocksComplex R i j).d s b).1.2.1.2 =
      ((fun h k u ↦ aOFromROP R j b.1.2.2 h k u,
        fun h k u ↦ -(leftSymKronOp R 3 (.poly 3) (b.1.2.1.2.1.1 ⟨by have := h.down; omega⟩) k u) - aROFromROP R j b.1.2.2 h k u),
       (fun h k u ↦ bOFromROP R j b.1.2.2 h k u,
        fun h k u ↦ -(leftSymKronOp R 3 (.poly 3) (b.1.2.1.2.2.1 ⟨by have := h.down; omega⟩) k u) - bROFromROP R j b.1.2.2 h k u)) := by
  refine Prod.ext (Prod.ext (funext fun h ↦ funext fun k ↦ funext fun u ↦ ?_)
      (funext fun h ↦ funext fun k ↦ funext fun u ↦ ?_))
    (Prod.ext (funext fun h ↦ funext fun k ↦ funext fun u ↦ ?_)
      (funext fun h ↦ funext fun k ↦ funext fun u ↦ ?_))
  · have hs : s = 0 := by have := h.down; omega
    have hgs : gradedSign R s = 1 := by rw [hs]; exact gradedSign_zero_val R
    rw [(gBlocks_d_aO R b h k u).1, p1AVal_d_pA R _ (.abv 0 k) rfl (oSrcVec_mem R i u)]
    simp only [p1LabelBoundary, p1AVal_zero_path, smul_zero, add_zero, labelEnd_abv0_oSrc_zero,
      map_zero, sub_zero, eEval_smul, hgs, one_mul, eEval_labelEnd_abv0]
    rcases j with _ | _ | _ | m
    · dsimp only [aOFromROP]; rw [ppSrcEval_vVal_oSrc, dif_tB (by dsimp [KronKind.pPrimeKind, KronKind.deg]; omega)]
    · dsimp only [aOFromROP]
      by_cases hk : k.1 < 2
      · rw [dif_tB hk, dif_tB hk, ppSrcEval_vVal_oSrc, dif_tB (by dsimp [KronKind.pPrimeKind, KronKind.deg]; omega)]
      · rw [dif_fB hk, dif_fB hk]
    · dsimp only [aOFromROP]
      by_cases hk : k.1 = 0
      · rw [if_tB hk, if_tB hk, ppSrcEval_vVal_oSrc, dif_tB (by dsimp [KronKind.pPrimeKind, KronKind.deg]; omega)]
      · rw [if_fB hk, if_fB hk]
    · rfl
  · have hs : s = 1 := by have := h.down; omega
    have hgs : gradedSign R s = -1 := by rw [hs]; exact gradedSign_one_val R
    rw [(gBlocks_d_aRO R b h k u).1, p1AVal_d_pA R _ (.abvR 0 k) rfl (oTgtVec_mem R i u)]
    simp only [labelEnd_abvR0_oTgt_zero, map_zero, sub_zero, Int.negOnePow_zero, one_smul,
      eEval_smul, eEval_add, hgs, neg_one_mul, eEval_labelEnd_abvR0]
    have hmul : ∀ (isX : Bool) (r : Fin 3),
        eEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R (.kron 1 isX) rfl * aa R r) (oTgtVec R i u)) =
          (if isX then b.1.2.1.2.1.1 ⟨by omega⟩ r u.castSucc else b.1.2.1.2.1.1 ⟨by omega⟩ r u.succ) +
          (match j, b, hs with
           | 0, b, hs => if isX then (b.1.2.2.2 ⟨by dsimp [KronKind.pPrimeKind, KronKind.deg]; omega⟩).1 u r
                         else (b.1.2.2.2 ⟨by dsimp [KronKind.pPrimeKind, KronKind.deg]; omega⟩).2 u r
           | 1, b, hs => if hr : r.1 < 2 then
                           (if isX then (b.1.2.2.2 ⟨by dsimp [KronKind.pPrimeKind, KronKind.deg]; omega⟩).1 u ⟨r.1, hr⟩
                            else (b.1.2.2.2 ⟨by dsimp [KronKind.pPrimeKind, KronKind.deg]; omega⟩).2 u ⟨r.1, hr⟩)
                         else 0
           | 2, b, hs => if r.1 = 0 then
                           (if isX then (b.1.2.2.2 ⟨by dsimp [KronKind.pPrimeKind, KronKind.deg]; omega⟩).1 u 0
                            else (b.1.2.2.2 ⟨by dsimp [KronKind.pPrimeKind, KronKind.deg]; omega⟩).2 u 0)
                         else 0
           | _ + 3, _, _ => 0) := fun isX r ↦ by
      rw [p1AVal_mul_path, eEval_add, P1ZeroDiffRaw.action_pA, P1ZeroDiffRaw.action_pA, eEval_labelEnd_abv0]
      cases isX
      · rw [(labelEnd_kron1_oTgt R i u).2, eEval_aVal_abv0_o, dif_tB (by omega)]
        rcases j with _ | _ | _ | m
        · dsimp only; rw [ppSrcEval_aVal_kron1_o, dif_tB (by dsimp [KronKind.pPrimeKind, KronKind.deg]; omega)]; rfl
        · dsimp only
          by_cases hr : r.1 < 2
          · rw [dif_tB hr, dif_tB hr, ppSrcEval_aVal_kron1_o, dif_tB (by dsimp [KronKind.pPrimeKind, KronKind.deg]; omega)]; rfl
          · rw [dif_fB hr, dif_fB hr]; rfl
        · dsimp only
          by_cases hr : r.1 = 0
          · rw [if_tB hr, if_tB hr, ppSrcEval_aVal_kron1_o, dif_tB (by dsimp [KronKind.pPrimeKind, KronKind.deg]; omega)]; rfl
          · rw [if_fB hr, if_fB hr]; rfl
        · rfl
      · rw [(labelEnd_kron1_oTgt R i u).1, eEval_aVal_abv0_o, dif_tB (by omega)]
        rcases j with _ | _ | _ | m
        · dsimp only; rw [ppSrcEval_aVal_kron1_o, dif_tB (by dsimp [KronKind.pPrimeKind, KronKind.deg]; omega)]; rfl
        · dsimp only
          by_cases hr : r.1 < 2
          · rw [dif_tB hr, dif_tB hr, ppSrcEval_aVal_kron1_o, dif_tB (by dsimp [KronKind.pPrimeKind, KronKind.deg]; omega)]; rfl
          · rw [dif_fB hr, dif_fB hr]; rfl
        · dsimp only
          by_cases hr : r.1 = 0
          · rw [if_tB hr, if_tB hr, ppSrcEval_aVal_kron1_o, dif_tB (by dsimp [KronKind.pPrimeKind, KronKind.deg]; omega)]; rfl
          · rw [if_fB hr, if_fB hr]; rfl
        · rfl
    rcases j with _ | _ | _ | m <;> fin_cases k <;>
    · dsimp only [p1LabelBoundary, xR, yR, leftSymKronOp, leftSymPolyOp, LinearMap.coe_mk, AddHom.coe_mk, aROFromROP]
      simp only [p1AVal_sub_path, eEval_sub, hmul, ppTgtEval_vVal_oTgt, KronKind.pPrimeKind, KronKind.deg, hs]
      (try norm_num); (try simp only [fin3_mk2]); (try ring)
  · have hs : s = 0 := by have := h.down; omega
    have hgs : gradedSign R s = 1 := by rw [hs]; exact gradedSign_zero_val R
    rw [(gBlocks_d_aO R b h k u).2, p1AVal_d_pA R _ (.abv 1 k) rfl (oSrcVec_mem R i u)]
    simp only [p1LabelBoundary, p1AVal_zero_path, smul_zero, add_zero, labelEnd_abv1_oSrc_zero,
      map_zero, sub_zero, eEval_smul, hgs, one_mul, eEval_labelEnd_abv1]
    rcases j with _ | _ | _ | m
    · dsimp only [bOFromROP]; rw [ppSrcEval_vVal_oSrc, dif_tB (by dsimp [KronKind.pPrimeKind, KronKind.deg]; omega)]
    · dsimp only [bOFromROP]
      by_cases hk : 1 ≤ k.1
      · rw [dif_tB hk, dif_tB hk, ppSrcEval_vVal_oSrc, dif_tB (by dsimp [KronKind.pPrimeKind, KronKind.deg]; omega)]
      · rw [dif_fB hk, dif_fB hk]
    · dsimp only [bOFromROP]
      by_cases hk : k.1 = 2
      · rw [if_tB hk, if_tB hk, ppSrcEval_vVal_oSrc, dif_tB (by dsimp [KronKind.pPrimeKind, KronKind.deg]; omega)]
      · rw [if_fB hk, if_fB hk]
    · rfl
  · have hs : s = 1 := by have := h.down; omega
    have hgs : gradedSign R s = -1 := by rw [hs]; exact gradedSign_one_val R
    rw [(gBlocks_d_aRO R b h k u).2, p1AVal_d_pA R _ (.abvR 1 k) rfl (oTgtVec_mem R i u)]
    simp only [labelEnd_abvR1_oTgt_zero, map_zero, sub_zero, Int.negOnePow_zero, one_smul,
      eEval_smul, eEval_add, hgs, neg_one_mul, eEval_labelEnd_abvR1]
    have hmul : ∀ (isX : Bool) (r : Fin 3),
        eEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R (.kron 1 isX) rfl * ab R r) (oTgtVec R i u)) =
          (if isX then b.1.2.1.2.2.1 ⟨by omega⟩ r u.castSucc else b.1.2.1.2.2.1 ⟨by omega⟩ r u.succ) +
          (match j, b, hs with
           | 0, b, hs => if isX then (b.1.2.2.2 ⟨by dsimp [KronKind.pPrimeKind, KronKind.deg]; omega⟩).1 u r
                         else (b.1.2.2.2 ⟨by dsimp [KronKind.pPrimeKind, KronKind.deg]; omega⟩).2 u r
           | 1, b, hs => if hr : 1 ≤ r.1 then
                           (if isX then (b.1.2.2.2 ⟨by dsimp [KronKind.pPrimeKind, KronKind.deg]; omega⟩).1 u ⟨r.1 - 1, by dsimp [KronKind.pPrimeKind, KronKind.dimSrc]; omega⟩
                            else (b.1.2.2.2 ⟨by dsimp [KronKind.pPrimeKind, KronKind.deg]; omega⟩).2 u ⟨r.1 - 1, by dsimp [KronKind.pPrimeKind, KronKind.dimSrc]; omega⟩)
                         else 0
           | 2, b, hs => if r.1 = 2 then
                           (if isX then (b.1.2.2.2 ⟨by dsimp [KronKind.pPrimeKind, KronKind.deg]; omega⟩).1 u 0
                            else (b.1.2.2.2 ⟨by dsimp [KronKind.pPrimeKind, KronKind.deg]; omega⟩).2 u 0)
                         else 0
           | _ + 3, _, _ => 0) := fun isX r ↦ by
      rw [p1AVal_mul_path, eEval_add, P1ZeroDiffRaw.action_pA, P1ZeroDiffRaw.action_pA, eEval_labelEnd_abv1]
      cases isX
      · rw [(labelEnd_kron1_oTgt R i u).2, eEval_aVal_abv1_o, dif_tB (by omega)]
        rcases j with _ | _ | _ | m
        · dsimp only; rw [ppSrcEval_aVal_kron1_o, dif_tB (by dsimp [KronKind.pPrimeKind, KronKind.deg]; omega)]; rfl
        · dsimp only
          by_cases hr : 1 ≤ r.1
          · rw [dif_tB hr, dif_tB hr, ppSrcEval_aVal_kron1_o, dif_tB (by dsimp [KronKind.pPrimeKind, KronKind.deg]; omega)]; rfl
          · rw [dif_fB hr, dif_fB hr]; rfl
        · dsimp only
          by_cases hr : r.1 = 2
          · rw [if_tB hr, if_tB hr, ppSrcEval_aVal_kron1_o, dif_tB (by dsimp [KronKind.pPrimeKind, KronKind.deg]; omega)]; rfl
          · rw [if_fB hr, if_fB hr]; rfl
        · rfl
      · rw [(labelEnd_kron1_oTgt R i u).1, eEval_aVal_abv1_o, dif_tB (by omega)]
        rcases j with _ | _ | _ | m
        · dsimp only; rw [ppSrcEval_aVal_kron1_o, dif_tB (by dsimp [KronKind.pPrimeKind, KronKind.deg]; omega)]; rfl
        · dsimp only
          by_cases hr : 1 ≤ r.1
          · rw [dif_tB hr, dif_tB hr, ppSrcEval_aVal_kron1_o, dif_tB (by dsimp [KronKind.pPrimeKind, KronKind.deg]; omega)]; rfl
          · rw [dif_fB hr, dif_fB hr]; rfl
        · dsimp only
          by_cases hr : r.1 = 2
          · rw [if_tB hr, if_tB hr, ppSrcEval_aVal_kron1_o, dif_tB (by dsimp [KronKind.pPrimeKind, KronKind.deg]; omega)]; rfl
          · rw [if_fB hr, if_fB hr]; rfl
        · rfl
    rcases j with _ | _ | _ | m <;> fin_cases k <;>
    · dsimp only [p1LabelBoundary, xR, yR, leftSymKronOp, leftSymPolyOp, LinearMap.coe_mk, AddHom.coe_mk, bROFromROP]
      simp only [p1AVal_sub_path, eEval_sub, hmul, ppTgtEval_vVal_oTgt, KronKind.pPrimeKind, KronKind.deg, hs]
      (try norm_num); (try simp only [fin3_mk2]); (try ring)

def rel2OFromROP : (j : ℕ) → {s : ℤ} →
    (kronRHomComplex R (.poly 3) (.pPrimeKind j)).X s →
    PLift (s + 1 = 2 + 0 - 0) → Fin 4 → Fin (j + 3) → R
  | 0, _, _, _, _, _ | 1, _, _, _, _, _ | 2, _, _, _, _, _ => 0
  | m + 3, _, r, h, u, v =>
    if hv : 3 ≤ v.1 ∧ v.1 ≤ m + 2 then
      (r.1 ⟨by have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega⟩).2 u
        ⟨m + 2 - v.1, by dsimp [KronKind.pPrimeKind, KronKind.dimSrc]; omega⟩
    else 0

def rel2SOFromROP : (j : ℕ) → {s : ℤ} →
    (kronRHomComplex R (.poly 3) (.pPrimeKind j)).X s →
    PLift (s + 1 = 2 + 0 - 0 + 1) → Fin 3 → Fin (j + 4) → R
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

/-- Exact `rel2O` differential: depends ONLY on `b.1.2` (`rel2O`, `aO`, `bO`, `rOP`). -/
lemma gBlocks_d_rel2O_eq {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s) :
    ((gBlocksComplex R i j).d s b).1.2.1.1 =
      (fun h u v ↦
          (if hv : j ≤ v.1 ∧ v.1 < j + 3 then b.1.2.1.2.1.1 ⟨by have := h.down; omega⟩ ⟨v.1 - j, by omega⟩ u else 0) -
          (if hv : v.1 < 3 then b.1.2.1.2.2.1 ⟨by have := h.down; omega⟩ ⟨v.1, hv⟩ u else 0) -
          rel2OFromROP R j b.1.2.2 h u v,
       fun h u v ↦
          kronBilinOp R (.poly 3) (.poly (j + 3)) (b.1.2.1.1.1 ⟨by have := h.down; omega⟩) u v +
          rel2SOFromROP R j b.1.2.2 h u v -
          ((if v.1 = j then -(b.1.2.1.2.1.2 ⟨by have := h.down; omega⟩ 0 u) else 0) -
           (if v.1 = j + 3 then -(b.1.2.1.2.1.2 ⟨by have := h.down; omega⟩ 3 u) else 0) -
           (if v.1 = j + 1 then -(b.1.2.1.2.1.2 ⟨by have := h.down; omega⟩ 1 u) else 0) -
           (if v.1 = j + 2 then -(b.1.2.1.2.1.2 ⟨by have := h.down; omega⟩ 2 u) else 0)) -
          ((if v.1 = 0 then b.1.2.1.2.2.2 ⟨by have := h.down; omega⟩ 0 u else 0) -
           (if v.1 = 3 then b.1.2.1.2.2.2 ⟨by have := h.down; omega⟩ 3 u else 0) -
           (if v.1 = 1 then b.1.2.1.2.2.2 ⟨by have := h.down; omega⟩ 1 u else 0) -
           (if v.1 = 2 then b.1.2.1.2.2.2 ⟨by have := h.down; omega⟩ 2 u else 0))) := by
  refine Prod.ext (funext fun h ↦ funext fun u ↦ funext fun v ↦ ?_)
    (funext fun h ↦ funext fun u ↦ funext fun v ↦ ?_)
  · have hs : s = 1 := by have := h.down; omega
    have hgs : gradedSign R s = -1 := by rw [hs]; exact gradedSign_one_val R
    rw [gBlocks_d_rel2O R b h u v, p1AVal_d_pA R _ .rel2 rfl (oSrcVec_mem R i u)]
    simp only [labelEnd_rel2_oSrc_eq_zero, map_zero, sub_zero, Int.negOnePow_zero, one_smul,
      qTgtEval_smul, qTgtEval_add, hgs, neg_one_mul]
    have hdot0 : ∀ (k : Fin 3),
        qTgtEval R j (p1AVal (gBlocksToP1Var R i j s b)
          (pA R (.abv 0 k) rfl * at_ R * pA R (.q 0 k) rfl) (oSrcVec R i u)) v =
          if v.1 = j + k.1 then -(b.1.2.1.2.1.1 ⟨by omega⟩ k u) else 0 := fun k ↦ by
      rw [p1AVal_mul_path, qTgtEval_add, p1AVal_mul_path, map_add, qTgtEval_add]
      simp only [P1ZeroDiffRaw.action_pA, map_mul, MulOpposite.unop_mul, mul_apply_eq_comp,
        labelEnd_abv0_oSrc_zero, map_zero, p1AVal_gBlocks_t_zero, qTgtEval_zero, zero_add]
      rw [qTgtEval_labelEnd_q0, hEval_labelEnd_t, eEval_aVal_abv0_o, dif_tB (by omega)]
    have hdot1 : ∀ (k : Fin 3),
        qTgtEval R j (p1AVal (gBlocksToP1Var R i j s b)
          (pA R (.abv 1 k) rfl * at_ R * pA R (.q 1 k) rfl) (oSrcVec R i u)) v =
          if v.1 = k.1 then b.1.2.1.2.2.1 ⟨by omega⟩ k u else 0 := fun k ↦ by
      rw [p1AVal_mul_path, qTgtEval_add, p1AVal_mul_path, map_add, qTgtEval_add]
      simp only [P1ZeroDiffRaw.action_pA, map_mul, MulOpposite.unop_mul, mul_apply_eq_comp,
        labelEnd_abv1_oSrc_zero, map_zero, p1AVal_gBlocks_t_zero, qTgtEval_zero, zero_add]
      rw [qTgtEval_labelEnd_q1, hEval_labelEnd_t, eEval_aVal_abv1_o, dif_tB (by omega)]
    dsimp only [p1LabelBoundary, dot3]
    rw [p1AVal_sub_path, p1AVal_gBlocks_dot4_cV_zero, sub_zero, p1AVal_add_path,
      p1AVal_add_path, p1AVal_add_path, p1AVal_add_path, p1AVal_add_path]
    dsimp only [aa, ab, aq0, aq1]
    simp only [qTgtEval_add, hdot0 0, hdot0 1, hdot0 2, hdot1 0, hdot1 1, hdot1 2,
      qTgtEval_labelEnd_rel2, Fin.val_zero, Fin.val_one, Fin.val_two]
    have ha : (if v.1 = j + 0 then -(b.1.2.1.2.1.1 ⟨by omega⟩ 0 u) else 0) +
        (if v.1 = j + 1 then -(b.1.2.1.2.1.1 ⟨by omega⟩ 1 u) else 0) +
        (if v.1 = j + 2 then -(b.1.2.1.2.1.1 ⟨by omega⟩ 2 u) else 0) =
        -(if hv : j ≤ v.1 ∧ v.1 < j + 3 then b.1.2.1.2.1.1 ⟨by omega⟩ ⟨v.1 - j, by omega⟩ u else 0) := by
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
    have hb : (if v.1 = 0 then b.1.2.1.2.2.1 ⟨by omega⟩ 0 u else 0) +
        (if v.1 = 1 then b.1.2.1.2.2.1 ⟨by omega⟩ 1 u else 0) +
        (if v.1 = 2 then b.1.2.1.2.2.1 ⟨by omega⟩ 2 u else 0) =
        (if hv : v.1 < 3 then b.1.2.1.2.2.1 ⟨by omega⟩ ⟨v.1, hv⟩ u else 0) := by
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
    · dsimp only [rel2OFromROP]; ring
    · dsimp only [rel2OFromROP]; ring
    · dsimp only [rel2OFromROP]; ring
    · dsimp only [rel2OFromROP]
      by_cases hv : 3 ≤ v.1 ∧ v.1 ≤ m + 2
      · rw [dif_tB hv, dif_tB hv, ppSrcEval_vVal_oSrc, dif_tB (by dsimp [KronKind.pPrimeKind, KronKind.deg]; omega)]; ring
      · rw [dif_fB hv, dif_fB hv]; ring
  · have hs : s = 2 := by have := h.down; omega
    have hgs : gradedSign R s = 1 := by rw [hs]; exact gradedSign_two_val R
    rw [gBlocks_d_rel2SO R b h u v, p1AVal_d_pA R _ .rel2S rfl (oTgtVec_mem R i u)]
    simp only [labelEnd_rel2S_zero, LinearMap.zero_apply, map_zero, sub_self, zero_add,
      Int.negOnePow_zero, one_smul, qSrcEval_smul, hgs, one_mul]
    have hqr0 : ∀ (k : Fin 3) (r : Fin 2),
        p1AVal (gBlocksToP1Var R i j s b)
          (pA R (.kron 1 true) rfl * pA R (.abv 0 k) rfl * at_ R * pA R (.qR 0 r) rfl) (oTgtVec R i u) = 0 := fun k r ↦ by
      rw [p1AVal_mul_path, P1ZeroDiffRaw.action_pA, labelEnd_qR_zero, LinearMap.zero_apply, add_zero]
      simp only [map_mul, MulOpposite.unop_mul, mul_apply_eq_comp, P1ZeroDiffRaw.action_pA]
      rw [(labelEnd_kron1_oTgt R i u).1, labelEnd_abv0_oSrc_zero, map_zero, map_zero]
    have hqr1 : ∀ (k : Fin 3) (r : Fin 2),
        p1AVal (gBlocksToP1Var R i j s b)
          (pA R (.kron 1 true) rfl * pA R (.abv 1 k) rfl * at_ R * pA R (.qR 1 r) rfl) (oTgtVec R i u) = 0 := fun k r ↦ by
      rw [p1AVal_mul_path, P1ZeroDiffRaw.action_pA, labelEnd_qR_zero, LinearMap.zero_apply, add_zero]
      simp only [map_mul, MulOpposite.unop_mul, mul_apply_eq_comp, P1ZeroDiffRaw.action_pA]
      rw [(labelEnd_kron1_oTgt R i u).1, labelEnd_abv1_oSrc_zero, map_zero, map_zero]
    have htele0 : ∀ (k : Fin 4) (m : Fin 3) (isX : Bool),
        qSrcEval R j (p1AVal (gBlocksToP1Var R i j s b)
          (pA R (.abvR 0 k) rfl * at_ R * pA R (.q 0 m) rfl * pA R (.kron 2 isX) rfl) (oTgtVec R i u)) v =
          if (if isX then v.1 = j + m.1 else v.1 = j + m.1 + 1) then -(b.1.2.1.2.1.2 ⟨by omega⟩ k u) else 0 := fun k m isX ↦ by
      rw [p1AVal_mul_path, qSrcEval_add, p1AVal_mul_path, map_add, qSrcEval_add, p1AVal_mul_path,
        map_add, map_add, qSrcEval_add]
      simp only [P1ZeroDiffRaw.action_pA, map_mul, MulOpposite.unop_mul, mul_apply_eq_comp,
        labelEnd_abvR0_oTgt_zero, map_zero, p1AVal_gBlocks_t_zero, qSrcEval_zero, zero_add]
      have hvlt := v.2; dsimp [KronKind.dimSrc] at hvlt; have hmlt := m.2
      cases isX
      · rw [(qSrcEval_labelEnd_kron2 R j _ v).2]
        dsimp only [polyMulY, mkLM, LinearMap.coe_mk, AddHom.coe_mk]
        by_cases hv0 : 0 < v.1
        · rw [dif_tB hv0, qTgtEval_labelEnd_q0, hEval_labelEnd_t, eEval_aVal_abvR0_o, dif_tB (by omega)]
          by_cases hveq : v.1 = j + m.1 + 1
          · rw [if_tB (by dsimp only; omega), if_tB (by simp; omega)]
          · rw [if_fB (by dsimp only; omega), if_fB (by simp; omega)]
        · rw [dif_fB hv0, if_fB (by simp; omega)]
      · rw [(qSrcEval_labelEnd_kron2 R j _ v).1]
        dsimp only [polyMulX, mkLM, LinearMap.coe_mk, AddHom.coe_mk]
        by_cases hv : v.1 < j + 3
        · rw [dif_tB hv, qTgtEval_labelEnd_q0, hEval_labelEnd_t, eEval_aVal_abvR0_o, dif_tB (by omega)]; simp
        · rw [dif_fB hv, if_fB (by simp; omega)]
    have htele1 : ∀ (k : Fin 4) (m : Fin 3) (isX : Bool),
        qSrcEval R j (p1AVal (gBlocksToP1Var R i j s b)
          (pA R (.abvR 1 k) rfl * at_ R * pA R (.q 1 m) rfl * pA R (.kron 2 isX) rfl) (oTgtVec R i u)) v =
          if (if isX then v.1 = m.1 else v.1 = m.1 + 1) then b.1.2.1.2.2.2 ⟨by omega⟩ k u else 0 := fun k m isX ↦ by
      rw [p1AVal_mul_path, qSrcEval_add, p1AVal_mul_path, map_add, qSrcEval_add, p1AVal_mul_path,
        map_add, map_add, qSrcEval_add]
      simp only [P1ZeroDiffRaw.action_pA, map_mul, MulOpposite.unop_mul, mul_apply_eq_comp,
        labelEnd_abvR1_oTgt_zero, map_zero, p1AVal_gBlocks_t_zero, qSrcEval_zero, zero_add]
      have hvlt := v.2; dsimp [KronKind.dimSrc] at hvlt; have hmlt := m.2
      cases isX
      · rw [(qSrcEval_labelEnd_kron2 R j _ v).2]
        dsimp only [polyMulY, mkLM, LinearMap.coe_mk, AddHom.coe_mk]
        by_cases hv0 : 0 < v.1
        · rw [dif_tB hv0, qTgtEval_labelEnd_q1, hEval_labelEnd_t, eEval_aVal_abvR1_o, dif_tB (by omega)]
          by_cases hveq : v.1 = m.1 + 1
          · rw [if_tB (by dsimp only; omega), if_tB (by simp; omega)]
          · rw [if_fB (by dsimp only; omega), if_fB (by simp; omega)]
        · rw [dif_fB hv0, if_fB (by simp; omega)]
      · rw [(qSrcEval_labelEnd_kron2 R j _ v).1]
        dsimp only [polyMulX, mkLM, LinearMap.coe_mk, AddHom.coe_mk]
        by_cases hv : v.1 < j + 3
        · rw [dif_tB hv, qTgtEval_labelEnd_q1, hEval_labelEnd_t, eEval_aVal_abvR1_o, dif_tB (by omega)]; simp
        · rw [dif_fB hv, if_fB (by simp; omega)]
    have hrel2_term : ∀ (bR bQ : Bool),
        qSrcEval R j (p1AVal (gBlocksToP1Var R i j s b)
          (pA R (.kron 1 bR) rfl * ar2 R * pA R (.kron 2 bQ) rfl) (oTgtVec R i u)) v =
          (if bQ then polyMulX R (j + 3) else polyMulY R (j + 3))
            (b.1.2.1.1.1 ⟨by omega⟩ (if bR then u.castSucc else u.succ)) v +
          (match j, b, hs with
           | 0, _, _ | 1, _, _ | 2, _, _ => 0
           | m + 3, b, hs =>
             if bQ then
               if hv : 3 ≤ v.1 ∧ v.1 ≤ m + 2 then
                 (if bR then (b.1.2.2.2 ⟨by dsimp [KronKind.pPrimeKind, KronKind.deg]; omega⟩).1 u ⟨m + 2 - v.1, by dsimp [KronKind.pPrimeKind, KronKind.dimSrc]; omega⟩
                  else (b.1.2.2.2 ⟨by dsimp [KronKind.pPrimeKind, KronKind.deg]; omega⟩).2 u ⟨m + 2 - v.1, by dsimp [KronKind.pPrimeKind, KronKind.dimSrc]; omega⟩)
               else 0
             else
               if hv : 4 ≤ v.1 ∧ v.1 ≤ m + 3 then
                 (if bR then (b.1.2.2.2 ⟨by dsimp [KronKind.pPrimeKind, KronKind.deg]; omega⟩).1 u ⟨m + 3 - v.1, by dsimp [KronKind.pPrimeKind, KronKind.dimSrc]; omega⟩
                  else (b.1.2.2.2 ⟨by dsimp [KronKind.pPrimeKind, KronKind.deg]; omega⟩).2 u ⟨m + 3 - v.1, by dsimp [KronKind.pPrimeKind, KronKind.dimSrc]; omega⟩)
               else 0) := fun bR bQ ↦ by
      rw [p1AVal_mul_path, qSrcEval_add, p1AVal_mul_path, map_add, qSrcEval_add]
      simp only [P1ZeroDiffRaw.action_pA, map_mul, MulOpposite.unop_mul, mul_apply_eq_comp]
      have hz1 : ((graphRaw R i).labelEnd .rel2 ((graphRaw R i).labelEnd (.kron 1 bR) (oTgtVec R i u))) = 0 := by
        cases bR
        · rw [(labelEnd_kron1_oTgt R i u).2, labelEnd_rel2_oSrc_eq_zero]
        · rw [(labelEnd_kron1_oTgt R i u).1, labelEnd_rel2_oSrc_eq_zero]
      rw [hz1, map_zero, qSrcEval_zero, zero_add]
      have hqt : qTgtEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R .rel2 rfl)
            ((graphRaw R i).labelEnd (.kron 1 bR) (oTgtVec R i u))) =
          b.1.2.1.1.1 ⟨by omega⟩ (if bR then u.castSucc else u.succ) := funext fun w ↦ by
        cases bR
        · rw [(labelEnd_kron1_oTgt R i u).2, qTgtEval_aVal_rel2_o, dif_tB (by omega)]; rfl
        · rw [(labelEnd_kron1_oTgt R i u).1, qTgtEval_aVal_rel2_o, dif_tB (by omega)]; rfl
      cases bQ
      · rw [(qSrcEval_labelEnd_kron2 R j _ v).2, (qSrcEval_labelEnd_kron2 R j _ v).2, hqt]
        dsimp only [polyMulY, mkLM, LinearMap.coe_mk, AddHom.coe_mk]
        rcases j with _ | _ | _ | m
        · simp [qTgtEval_labelEnd_rel2]
        · simp [qTgtEval_labelEnd_rel2]
        · simp [qTgtEval_labelEnd_rel2]
        · simp only [Bool.false_eq_true, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk]
          by_cases hv0 : 0 < v.1
          · rw [dif_tB hv0, dif_tB hv0, qTgtEval_labelEnd_rel2]
            dsimp only
            by_cases hv : 4 ≤ v.1 ∧ v.1 ≤ m + 3
            · have hv' : 3 ≤ v.1 - 1 ∧ v.1 - 1 ≤ m + 2 := by omega
              rw [dif_tB hv', dif_tB hv, ppSrcEval_aVal_kron1_o, dif_tB (by dsimp [KronKind.pPrimeKind, KronKind.deg]; omega)]
              have hidx : (⟨m + 2 - (v.1 - 1), by dsimp [KronKind.pPrimeKind, KronKind.dimSrc]; omega⟩ : Fin (KronKind.pPrimeKind (m + 3)).dimSrc) =
                  ⟨m + 3 - v.1, by dsimp [KronKind.pPrimeKind, KronKind.dimSrc]; omega⟩ := Fin.ext (by dsimp only; omega)
              rw [hidx]
            · have hv' : ¬ (3 ≤ v.1 - 1 ∧ v.1 - 1 ≤ m + 2) := by omega
              rw [dif_fB hv', dif_fB hv]
          · have hv : ¬ (4 ≤ v.1 ∧ v.1 ≤ m + 3) := by omega
            rw [dif_fB hv0, dif_fB hv0, dif_fB hv]
      · rw [(qSrcEval_labelEnd_kron2 R j _ v).1, (qSrcEval_labelEnd_kron2 R j _ v).1, hqt]
        dsimp only [polyMulX, mkLM, LinearMap.coe_mk, AddHom.coe_mk]
        rcases j with _ | _ | _ | m
        · simp [qTgtEval_labelEnd_rel2]
        · simp [qTgtEval_labelEnd_rel2]
        · simp [qTgtEval_labelEnd_rel2]
        · simp only [↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk]
          by_cases hv0 : v.1 < m + 1 + 1 + 1 + 3
          · rw [dif_tB hv0, dif_tB hv0, qTgtEval_labelEnd_rel2]
            dsimp only
            by_cases hv : 3 ≤ v.1 ∧ v.1 ≤ m + 2
            · rw [dif_tB hv, dif_tB hv, ppSrcEval_aVal_kron1_o, dif_tB (by dsimp [KronKind.pPrimeKind, KronKind.deg]; omega)]
            · rw [dif_fB hv, dif_fB hv]
          · have hv : ¬ (3 ≤ v.1 ∧ v.1 ≤ m + 2) := by omega
            rw [dif_fB hv0, dif_fB hv0, dif_fB hv]
    dsimp only [p1LabelBoundary]
    rw [p1AVal_sub_path, p1AVal_sub_path, p1AVal_sub_path, p1AVal_gBlocks_tele4_cV_zero, sub_zero,
      p1AVal_add_path]
    dsimp only [tele3, xR, yR, xQ, yQ, aa, ab, aaR, abR, aq0, aq1, aq0R, aq1R]
    simp only [p1AVal_sub_path, p1AVal_add_path, hqr0, hqr1, qSrcEval_sub, qSrcEval_add, qSrcEval_zero,
      add_zero, hrel2_term false true, hrel2_term true false,
      htele0 0 0 true, htele0 3 2 false, htele0 1 1 true, htele0 2 2 true,
      htele1 0 0 true, htele1 3 2 false, htele1 1 1 true, htele1 2 2 true,
      Fin.val_zero, Fin.val_one, Fin.val_two]
    dsimp only [kronBilinOp, LinearMap.coe_mk, AddHom.coe_mk]
    rw [finLinEquiv_symm_poly_yAct, finLinEquiv_symm_poly_xAct]
    dsimp only [KronKind.xAct, KronKind.yAct]
    rcases j with _ | _ | _ | m <;> (dsimp only [rel2SOFromROP]; simp only [add_zero, Nat.add_assoc, ite_true, Bool.false_eq_true, ↓reduceIte]; ring)

/-! ### 1.4 Vanishing of `GCoreP` output when `b.2.2 = 0` -/

lemma gBlocks_d_CoreP_of_zero {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s) (hb : b.2.2 = 0) :
    ((gBlocksComplex R i j).d s b).2.2 = 0 := by
  have hv := gBlocks_d_verts_zero R b
  have hu0 : eEval R j (p1VVal (gBlocksToP1Var R i j s b) (eVec R i)) = 0 := by
    rw [eEval_vVal_gBlocks, hb]; split_ifs <;> rfl
  have hvVal_ne : ∀ (x : (graphRaw R i).Carrier) (w : Fin 8), x w = 0 →
      p1VVal (gBlocksToP1Var R i j s b) x w = 0 := fun x w hxw ↦ by
    have hp : (graphRaw R i).projV w x = 0 := by
      funext v; by_cases hv : v = w
      · subst hv; rw [(graphRaw R i).projV_apply_self, hxw]; rfl
      · exact (graphRaw R i).projV_apply_ne hv x
    have h0 := congrFun (p1VVal_projV (gBlocksToP1Var R i j s b) w x) w
    rw [hp, map_zero, (graphRaw R j).projV_apply_self] at h0
    exact h0.symm
  have hhv0 : p1VVal (gBlocksToP1Var R i j s b) (hVec R i) = 0 := by
    funext w; by_cases hw : w = 5
    · subst hw
      have he : hEval R j (p1VVal (gBlocksToP1Var R i j s b) (hVec R i)) = 0 := by
        rw [hEval_vVal_gBlocks, hb]; split_ifs <;> rfl
      exact Prod.ext (funext fun r ↦ by fin_cases r; exact he) (funext fun r ↦ r.elim0)
    · exact hvVal_ne (hVec R i) w (singleV_apply_ne R (graphRaw R i) hw _)
  have hev0 : p1VVal (gBlocksToP1Var R i j s b) (eVec R i) = 0 := by
    funext w; by_cases hw : w = 4
    · subst hw
      exact Prod.ext (funext fun r ↦ by fin_cases r; exact hu0) (funext fun r ↦ r.elim0)
    · exact hvVal_ne (eVec R i) w (singleV_apply_ne R (graphRaw R i) hw _)
  have hpTgt0 : ∀ u, p1VVal (gBlocksToP1Var R i j s b) (pTgtVec R i u) = 0 := fun u ↦ by
    funext w; by_cases hw : w = 0
    · subst hw
      have he : ∀ v, pTgtEval R j (p1VVal (gBlocksToP1Var R i j s b) (pTgtVec R i u)) v = 0 := fun v ↦ by
        rw [pTgtEval_vVal_pTgt, hb]; split_ifs <;> rfl
      rcases j with _ | _ | m
      · exact Prod.ext (funext fun v ↦ he v) (funext fun r ↦ r.elim0)
      · exact Prod.ext (funext fun r ↦ r.elim0) (funext fun r ↦ r.elim0)
      · exact Prod.ext (funext fun r ↦ r.elim0) (funext fun v ↦ he v)
    · exact hvVal_ne (pTgtVec R i u) w (singleV_apply_ne R (graphRaw R i) hw _)
  have hpSrc0 : ∀ u, p1VVal (gBlocksToP1Var R i j s b) (pSrcVec R i u) = 0 := fun u ↦ by
    funext w; by_cases hw : w = 1
    · subst hw
      have he : ∀ v, pSrcEval R j (p1VVal (gBlocksToP1Var R i j s b) (pSrcVec R i u)) v = 0 := fun v ↦ by
        rw [pSrcEval_vVal_pSrc, hb]; split_ifs <;> rfl
      rcases j with _ | _ | m
      · exact Prod.ext (funext fun v ↦ he v) (funext fun r ↦ r.elim0)
      · exact Prod.ext (funext fun v ↦ he v) (funext fun r ↦ r.elim0)
      · exact Prod.ext (funext fun r ↦ r.elim0) (funext fun v ↦ he v)
    · exact hvVal_ne (pSrcVec R i u) w (singleV_apply_ne R (graphRaw R i) hw _)
  have hqTgt0 : ∀ u, p1VVal (gBlocksToP1Var R i j s b) (qTgtVec R i u) = 0 := fun u ↦ by
    funext w; by_cases hw : w = 6
    · subst hw
      refine Prod.ext (funext fun v ↦ ?_) (funext fun r ↦ r.elim0)
      change qTgtEval R j (p1VVal (gBlocksToP1Var R i j s b) (qTgtVec R i u)) v = 0
      rw [qTgtEval_vVal_qTgt, hb]; split_ifs <;> rfl
    · exact hvVal_ne (qTgtVec R i u) w (singleV_apply_ne R (graphRaw R i) hw _)
  have hqSrc0 : ∀ u, p1VVal (gBlocksToP1Var R i j s b) (qSrcVec R i u) = 0 := fun u ↦ by
    funext w; by_cases hw : w = 7
    · subst hw
      refine Prod.ext (funext fun v ↦ ?_) (funext fun r ↦ r.elim0)
      change qSrcEval R j (p1VVal (gBlocksToP1Var R i j s b) (qSrcVec R i u)) v = 0
      rw [qSrcEval_vVal_qSrc, hb]; split_ifs <;> rfl
    · exact hvVal_ne (qSrcVec R i u) w (singleV_apply_ne R (graphRaw R i) hw _)
  have hk0 : ∀ isX u, p1AVal (gBlocksToP1Var R i j s b) (pA R (.kron 0 isX) rfl) (pTgtVec R i u) = 0 := fun isX u ↦ by
    funext w; by_cases hw : w = 1
    · subst hw
      have he : ∀ v, pSrcEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R (.kron 0 isX) rfl) (pTgtVec R i u)) v = 0 := fun v ↦ by
        rw [pSrcEval_aVal_kron0, hb]; split_ifs <;> rfl
      rcases j with _ | _ | m
      · exact Prod.ext (funext fun v ↦ he v) (funext fun r ↦ r.elim0)
      · exact Prod.ext (funext fun v ↦ he v) (funext fun r ↦ r.elim0)
      · exact Prod.ext (funext fun r ↦ r.elim0) (funext fun v ↦ he v)
    · exact p1AVal_gBlocksToP1Var_ne_src R b (.kron 0 isX) rfl rfl (pTgtVec R i u) hw
  have hk2 : ∀ isX u, p1AVal (gBlocksToP1Var R i j s b) (pA R (.kron 2 isX) rfl) (qTgtVec R i u) = 0 := fun isX u ↦ by
    funext w; by_cases hw : w = 7
    · subst hw
      refine Prod.ext (funext fun v ↦ ?_) (funext fun r ↦ r.elim0)
      change qSrcEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R (.kron 2 isX) rfl) (qTgtVec R i u)) v = 0
      rw [qSrcEval_aVal_kron2, hb]; split_ifs <;> rfl
    · exact p1AVal_gBlocksToP1Var_ne_src R b (.kron 2 isX) rfl rfl (qTgtVec R i u) hw
  have hq0a : ∀ (w : Fin 2) (k : Fin 3),
      p1AVal (gBlocksToP1Var R i j s b) (pA R (.q w k) rfl) (hVec R i) = 0 := fun w k ↦ by
    funext v; by_cases hv : v = 6
    · subst hv
      refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0)
      fin_cases w
      · change qTgtEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R (.q 0 k) rfl) (hVec R i)) r = 0
        rw [qTgtEval_aVal_q0, hb]; split_ifs <;> rfl
      · change qTgtEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R (.q 1 k) rfl) (hVec R i)) r = 0
        rw [qTgtEval_aVal_q1, hb]; split_ifs <;> rfl
    · exact p1AVal_gBlocksToP1Var_ne_src R b (.q w k) rfl rfl (hVec R i) hv
  have hqRa : ∀ (w : Fin 2) (k : Fin 2),
      p1AVal (gBlocksToP1Var R i j s b) (pA R (.qR w k) rfl) (hVec R i) = 0 := fun w k ↦ by
    funext v; by_cases hv : v = 7
    · subst hv
      refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0)
      fin_cases w
      · change qSrcEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R (.qR 0 k) rfl) (hVec R i)) r = 0
        rw [qSrcEval_aVal_qR0, hb]; split_ifs <;> rfl
      · change qSrcEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R (.qR 1 k) rfl) (hVec R i)) r = 0
        rw [qSrcEval_aVal_qR1, hb]; split_ifs <;> rfl
    · exact p1AVal_gBlocksToP1Var_ne_src R b (.qR w k) rfl rfl (hVec R i) hv
  have habvP0 : ∀ (k : Fin 3) u,
      eEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R (.abv 0 k) rfl) (ppSrcVec R i u)) = 0 := fun k u ↦ by
    rw [eEval_aVal_abv0_pp, hb]; split_ifs <;> rfl
  have habvP1 : ∀ (k : Fin 3) u,
      eEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R (.abv 1 k) rfl) (ppSrcVec R i u)) = 0 := fun k u ↦ by
    rw [eEval_aVal_abv1_pp, hb]; split_ifs <;> rfl
  have habvRP0 : ∀ (k : Fin 4) u,
      eEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R (.abvR 0 k) rfl) (ppTgtVec R i u)) = 0 := fun k u ↦ by
    rw [eEval_aVal_abvR0_pp, hb]; split_ifs <;> rfl
  have habvRP1 : ∀ (k : Fin 4) u,
      eEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R (.abvR 1 k) rfl) (ppTgtVec R i u)) = 0 := fun k u ↦ by
    rw [eEval_aVal_abvR1_pp, hb]; split_ifs <;> rfl
  have hppTgt_v : ∀ u v, ppTgtEval R j (p1VVal (gBlocksToP1Var R i j s b) (ppTgtVec R i u)) v = 0 := fun u v ↦ by
    rw [ppTgtEval_vVal_ppTgt, hb]; split_ifs <;> rfl
  have hppSrc_v : ∀ u v, ppSrcEval R j (p1VVal (gBlocksToP1Var R i j s b) (ppSrcVec R i u)) v = 0 := fun u v ↦ by
    rw [ppSrcEval_vVal_ppSrc, hb]; split_ifs <;> rfl
  have hppSrc_k1 : ∀ isX u v, ppSrcEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R (.kron 1 isX) rfl) (ppTgtVec R i u)) v = 0 := fun isX u v ↦ by
    rw [ppSrcEval_aVal_kron1_pp, hb]; split_ifs <;> rfl
  have hppTgt_h1 : ∀ u v, ppTgtEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R .h1 rfl) (pSrcVec R i u)) v = 0 := fun u v ↦ by
    rw [ppTgtEval_aVal_h1, hb]; split_ifs <;> rfl
  have hrel2_pp : ∀ u v, qTgtEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R .rel2 rfl) (ppSrcVec R i u)) v = 0 := fun u v ↦ by
    rw [qTgtEval_aVal_rel2_pp, hb]; split_ifs <;> rfl
  have hvVal_e : ∀ x : (graphRaw R i).Carrier, (∀ w ≠ 4, x w = 0) → p1VVal (gBlocksToP1Var R i j s b) x = 0 := fun x hx ↦ by
    have heq : x = (eEval R i x) • eVec R i := by
      funext w; by_cases hw : w = 4
      · subst hw
        refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0)
        fin_cases r; dsimp only [eVec, eEval]
        rw [Pi.smul_apply, Prod.smul_fst, singleV_apply_self]; simp
      · rw [hx w hw, Pi.smul_apply, eVec, singleV_apply_ne R (graphRaw R i) hw, smul_zero]
    rw [heq, map_smul, hev0, smul_zero]
  have hvVal_qTgt : ∀ x : (graphRaw R i).Carrier, (∀ w ≠ 6, x w = 0) → p1VVal (gBlocksToP1Var R i j s b) x = 0 := fun x hx ↦ by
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
  have hvVal_qSrc : ∀ x : (graphRaw R i).Carrier, (∀ w ≠ 7, x w = 0) → p1VVal (gBlocksToP1Var R i j s b) x = 0 := fun x hx ↦ by
    have heq : x = ∑ u : Fin (i + 4), (qSrcEval R i x u) • qSrcVec R i u := by
      funext w; by_cases hw : w = 7
      · subst hw
        refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0)
        rw [Finset.sum_apply, Prod.fst_sum, Finset.sum_apply]
        simp only [Pi.smul_apply, Prod.smul_fst, qSrcVec, qSrcEval]
        rw [Finset.sum_congr rfl fun c _ ↦ by rw [singleV_apply_self R (graphRaw R i) 7]]
        simp [Pi.single_apply]
      · rw [hx w hw, Finset.sum_apply]
        exact (Finset.sum_eq_zero fun u _ ↦ by rw [Pi.smul_apply, qSrcVec, singleV_apply_ne R (graphRaw R i) hw, smul_zero]).symm
    rw [heq, map_sum]; exact Finset.sum_eq_zero fun u _ ↦ by rw [map_smul, hqSrc0, smul_zero]
  have haVal_q : ∀ (w : Fin 2) (k : Fin 3) (x : (graphRaw R i).Carrier), (∀ v ≠ 5, x v = 0) →
      p1AVal (gBlocksToP1Var R i j s b) (pA R (.q w k) rfl) x = 0 := fun w k x hx ↦ by
    have heq : x = (hEval R i x) • hVec R i := by
      funext v; by_cases hv : v = 5
      · subst hv
        refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0)
        fin_cases r; dsimp only [hVec, hEval]
        rw [Pi.smul_apply, Prod.smul_fst, singleV_apply_self]; simp
      · rw [hx v hv, Pi.smul_apply, hVec, singleV_apply_ne R (graphRaw R i) hv, smul_zero]
    rw [heq, map_smul, hq0a, smul_zero]
  have haVal_qR : ∀ (w : Fin 2) (k : Fin 2) (x : (graphRaw R i).Carrier), (∀ v ≠ 5, x v = 0) →
      p1AVal (gBlocksToP1Var R i j s b) (pA R (.qR w k) rfl) x = 0 := fun w k x hx ↦ by
    have heq : x = (hEval R i x) • hVec R i := by
      funext v; by_cases hv : v = 5
      · subst hv
        refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0)
        fin_cases r; dsimp only [hVec, hEval]
        rw [Pi.smul_apply, Prod.smul_fst, singleV_apply_self]; simp
      · rw [hx v hv, Pi.smul_apply, hVec, singleV_apply_ne R (graphRaw R i) hv, smul_zero]
    rw [heq, map_smul, hqRa, smul_zero]
  have haVal_k2 : ∀ isX (x : (graphRaw R i).Carrier), (∀ v ≠ 6, x v = 0) →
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
    rw [heq, map_sum]; exact Finset.sum_eq_zero fun u _ ↦ by rw [map_smul, hk2, smul_zero]
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_)) (Prod.ext (Prod.ext (Prod.ext ?_ ?_) ?_) hv.2.2.2.2.2.2))
  -- 1. `hP` (`h1`, `h0`)
  · refine Prod.ext (funext fun h ↦ funext fun u ↦ funext fun v ↦ ?_)
      (funext fun h ↦ funext fun u ↦ funext fun v ↦ ?_)
    · rw [gBlocks_d_hP1 R b h u v, p1AVal_d_pA R _ .h1 rfl (pSrcVec_mem R i u)]
      simp only [p1LabelBoundary, p1AVal_zero_path, smul_zero, add_zero, hpSrc0, map_zero, zero_sub,
        ppTgtEval_smul, ppTgtEval_neg]
      have h0 : ppTgtEval R j (p1VVal (gBlocksToP1Var R i j s b) ((graphRaw R i).labelEnd .h1 (pSrcVec R i u))) v = 0 := by
        rw [labelEnd_h1_pSrc]
        rcases i with _ | _ | _ | m
        · exact hppTgt_v u v
        · exact hppTgt_v u v
        · exact u.elim0
        · exact hppTgt_v u v
      rw [h0, neg_zero, mul_zero]; rfl
    · rw [gBlocks_d_hP0 R b h u v, p1AVal_d_pA R _ .h0 rfl (pTgtVec_mem R i u)]
      simp only [hpTgt0, map_zero, zero_sub, ppSrcEval_smul, ppSrcEval_add, ppSrcEval_neg,
        ppSrcEval_zsmul]
      have hsrc : ppSrcEval R j (p1VVal (gBlocksToP1Var R i j s b) ((graphRaw R i).labelEnd .h0 (pTgtVec R i u))) v = 0 := by
        rw [labelEnd_h0_pTgt]
        rcases i with _ | _ | _ | m
        · rw [map_zero, ppSrcEval_zero]
        · exact u.elim0
        · exact hppSrc_v 0 v
        · rw [map_zero, ppSrcEval_zero]
      have hterm : ∀ (bP bR : Bool),
          ppSrcEval R j (p1AVal (gBlocksToP1Var R i j s b)
            (pA R (.kron 0 bP) rfl * ah1 R * pA R (.kron 1 bR) rfl) (pTgtVec R i u)) v = 0 := fun bP bR ↦ by
        rw [p1AVal_mul_path, ppSrcEval_add, p1AVal_mul_path, map_add, ppSrcEval_add]
        simp only [P1ZeroDiffRaw.action_pA, map_mul, MulOpposite.unop_mul, mul_apply_eq_comp,
          hk0, map_zero, ppSrcEval_zero, add_zero]
        have ht1 : ppSrcEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R (.kron 1 bR) rfl)
            ((graphRaw R i).labelEnd .h1 ((graphRaw R i).labelEnd (.kron 0 bP) (pTgtVec R i u)))) v = 0 := by
          cases bP
          · rw [(labelEnd_kron0_pTgt R i u).2]
            rcases i with _ | _ | _ | m
            · rw [labelEnd_h1_pSrc]; exact hppSrc_k1 bR _ v
            · exact u.elim0
            · rcases u with ⟨u, hu⟩; have : u = 0 := (by dsimp [KronKind.pKind, KronKind.dimTgt] at hu; omega); subst this; simp [ppSrcEval_zero]
            · dsimp only; split_ifs
              · rw [labelEnd_h1_pSrc]; exact hppSrc_k1 bR _ v
              · rw [map_zero, map_zero, ppSrcEval_zero]
          · rw [(labelEnd_kron0_pTgt R i u).1]
            rcases i with _ | _ | _ | m
            · rw [labelEnd_h1_pSrc]; exact hppSrc_k1 bR _ v
            · exact u.elim0
            · rcases u with ⟨u, hu⟩; have : u = 0 := (by dsimp [KronKind.pKind, KronKind.dimTgt] at hu; omega); subst this; simp [ppSrcEval_zero]
            · dsimp only; split_ifs
              · rw [labelEnd_h1_pSrc]; exact hppSrc_k1 bR _ v
              · rw [map_zero, map_zero, ppSrcEval_zero]
        have ht2 : ppSrcEval R j ((graphRaw R j).labelEnd (.kron 1 bR)
            (p1AVal (gBlocksToP1Var R i j s b) (pA R .h1 rfl)
              ((graphRaw R i).labelEnd (.kron 0 bP) (pTgtVec R i u)))) v = 0 := by
          have hz : ppTgtEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R .h1 rfl)
              ((graphRaw R i).labelEnd (.kron 0 bP) (pTgtVec R i u))) = 0 := funext fun w ↦ by
            cases bP
            · rw [(labelEnd_kron0_pTgt R i u).2]
              rcases i with _ | _ | m
              · exact hppTgt_h1 _ w
              · exact u.elim0
              · dsimp only; split_ifs
                · exact hppTgt_h1 _ w
                · rw [map_zero, ppTgtEval_zero]; rfl
            · rw [(labelEnd_kron0_pTgt R i u).1]
              rcases i with _ | _ | m
              · exact hppTgt_h1 _ w
              · exact u.elim0
              · dsimp only; split_ifs
                · exact hppTgt_h1 _ w
                · rw [map_zero, ppTgtEval_zero]; rfl
          cases bR
          · rw [(ppSrcEval_labelEnd_kron1 R j _ v).2, hz, map_zero]; rfl
          · rw [(ppSrcEval_labelEnd_kron1 R j _ v).1, hz, map_zero]; rfl
        rw [ht1, ht2, add_zero]
      have hbd0 : p1LabelBoundary (withPin := false) R .h0 =
          pA R (.kron 0 false) rfl * ah1 R * pA R (.kron 1 true) rfl -
          pA R (.kron 0 true) rfl * ah1 R * pA R (.kron 1 false) rfl := rfl
      rw [hbd0, p1AVal_sub_path, ppSrcEval_sub, hterm false true, hterm true false, hsrc, sub_self,
        smul_zero, neg_zero, add_zero, mul_zero]; rfl
  -- 2. `pBlock`
  · refine Prod.ext hv.2.2.2.1 (funext fun h ↦ Prod.ext (funext fun u ↦ funext fun v ↦ ?_) (funext fun u ↦ funext fun v ↦ ?_))
    · rw [(gBlocks_d_pBlock_kron R b h u v).1, p1AVal_d_pA R _ (.kron 0 true) rfl (pTgtVec_mem R i u)]
      simp only [p1LabelBoundary, p1AVal_zero_path, smul_zero, add_zero, hpTgt0, map_zero, zero_sub]
      have h0 : p1VVal (gBlocksToP1Var R i j s b) ((graphRaw R i).labelEnd (.kron 0 true) (pTgtVec R i u)) = 0 := by
        rw [(labelEnd_kron0_pTgt R i u).1]
        rcases i with _ | _ | m
        · exact hpSrc0 _
        · exact u.elim0
        · dsimp only; split_ifs
          · exact hpSrc0 _
          · exact map_zero _
      rw [h0, neg_zero, smul_zero]; exact kronPairEval_zero R (.pKind j) (graphDim_p1 j).1 (graphDim_p1 j).2 v
    · rw [(gBlocks_d_pBlock_kron R b h u v).2, p1AVal_d_pA R _ (.kron 0 false) rfl (pTgtVec_mem R i u)]
      simp only [p1LabelBoundary, p1AVal_zero_path, smul_zero, add_zero, hpTgt0, map_zero, zero_sub]
      have h0 : p1VVal (gBlocksToP1Var R i j s b) ((graphRaw R i).labelEnd (.kron 0 false) (pTgtVec R i u)) = 0 := by
        rw [(labelEnd_kron0_pTgt R i u).2]
        rcases i with _ | _ | m
        · exact hpSrc0 _
        · exact u.elim0
        · dsimp only; split_ifs
          · exact hpSrc0 _
          · exact map_zero _
      rw [h0, neg_zero, smul_zero]; exact kronPairEval_zero R (.pKind j) (graphDim_p1 j).1 (graphDim_p1 j).2 v
  -- 3. `rel2P`
  · refine Prod.ext (funext fun h ↦ funext fun u ↦ funext fun v ↦ ?_)
      (funext fun h ↦ funext fun u ↦ funext fun v ↦ ?_)
    · rw [gBlocks_d_rel2P R b h u v, p1AVal_d_pA R _ .rel2 rfl (ppSrcVec_mem R i u)]
      simp only [qTgtEval_smul, qTgtEval_add, qTgtEval_sub, qTgtEval_zsmul]
      have hv1 : qTgtEval R j ((graphRaw R j).labelEnd .rel2 (p1VVal (gBlocksToP1Var R i j s b) (ppSrcVec R i u))) v = 0 := by
        rw [qTgtEval_labelEnd_rel2]
        rcases j with _ | _ | _ | m
        · rfl
        · rfl
        · rfl
        · dsimp only; split_ifs
          · exact hppSrc_v u _
          · rfl
      have hv2 : p1VVal (gBlocksToP1Var R i j s b) ((graphRaw R i).labelEnd .rel2 (ppSrcVec R i u)) = 0 :=
        hvVal_qTgt _ (fun w hw ↦ (graphRaw R i).labelEnd_apply_ne hw _)
      have hdot0 : ∀ (k : Fin 3),
          qTgtEval R j (p1AVal (gBlocksToP1Var R i j s b)
            (pA R (.abv 0 k) rfl * at_ R * pA R (.q 0 k) rfl) (ppSrcVec R i u)) v = 0 := fun k ↦ by
        rw [p1AVal_mul_path, qTgtEval_add, p1AVal_mul_path, map_add, qTgtEval_add]
        simp only [P1ZeroDiffRaw.action_pA, map_mul, MulOpposite.unop_mul, mul_apply_eq_comp,
          p1AVal_gBlocks_t_zero, map_zero, qTgtEval_zero, zero_add]
        rw [haVal_q 0 k _ (fun v' hv' ↦ (graphRaw R i).labelEnd_apply_ne hv' _), qTgtEval_zero, zero_add,
          qTgtEval_labelEnd_q0, hEval_labelEnd_t, habvP0 k u, neg_zero, ite_self]
      have hdot1 : ∀ (k : Fin 3),
          qTgtEval R j (p1AVal (gBlocksToP1Var R i j s b)
            (pA R (.abv 1 k) rfl * at_ R * pA R (.q 1 k) rfl) (ppSrcVec R i u)) v = 0 := fun k ↦ by
        rw [p1AVal_mul_path, qTgtEval_add, p1AVal_mul_path, map_add, qTgtEval_add]
        simp only [P1ZeroDiffRaw.action_pA, map_mul, MulOpposite.unop_mul, mul_apply_eq_comp,
          p1AVal_gBlocks_t_zero, map_zero, qTgtEval_zero, zero_add]
        rw [haVal_q 1 k _ (fun v' hv' ↦ (graphRaw R i).labelEnd_apply_ne hv' _), qTgtEval_zero, zero_add,
          qTgtEval_labelEnd_q1, hEval_labelEnd_t, habvP1 k u, ite_self]
      dsimp only [p1LabelBoundary, dot3]
      rw [p1AVal_sub_path, p1AVal_gBlocks_dot4_cV_zero, sub_zero, hv1, hv2, qTgtEval_zero, sub_self, zero_add]
      dsimp only [aa, ab, aq0, aq1]
      simp only [p1AVal_add_path, qTgtEval_add, hdot0, hdot1, add_zero, smul_zero, mul_zero]; rfl
    · rw [gBlocks_d_rel2SP R b h u v, p1AVal_d_pA R _ .rel2S rfl (ppTgtVec_mem R i u)]
      simp only [labelEnd_rel2S_zero, LinearMap.zero_apply, map_zero, sub_self, zero_add,
        qSrcEval_smul, qSrcEval_zsmul]
      have hrel : ∀ (bR bQ : Bool),
          qSrcEval R j (p1AVal (gBlocksToP1Var R i j s b)
            (pA R (.kron 1 bR) rfl * ar2 R * pA R (.kron 2 bQ) rfl) (ppTgtVec R i u)) v = 0 := fun bR bQ ↦ by
        rw [p1AVal_mul_path, qSrcEval_add, p1AVal_mul_path, map_add, qSrcEval_add]
        simp only [P1ZeroDiffRaw.action_pA, map_mul, MulOpposite.unop_mul, mul_apply_eq_comp]
        rw [haVal_k2 bQ _ (fun v' hv' ↦ (graphRaw R i).labelEnd_apply_ne hv' _), qSrcEval_zero, zero_add]
        have ht1 : qTgtEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R .rel2 rfl)
            ((graphRaw R i).labelEnd (.kron 1 bR) (ppTgtVec R i u))) = 0 := funext fun w ↦ by
          cases bR
          · rw [(labelEnd_kron1_ppTgt R i u).2]
            rcases i with _ | _ | _ | m
            · exact hrel2_pp _ w
            · exact hrel2_pp _ w
            · exact u.elim0
            · dsimp only; split_ifs
              · exact hrel2_pp _ w
              · rw [map_zero, qTgtEval_zero]; rfl
          · rw [(labelEnd_kron1_ppTgt R i u).1]
            rcases i with _ | _ | _ | m
            · exact hrel2_pp _ w
            · exact hrel2_pp _ w
            · exact u.elim0
            · dsimp only; split_ifs
              · exact hrel2_pp _ w
              · rw [map_zero, qTgtEval_zero]; rfl
        have ht2 : qTgtEval R j ((graphRaw R j).labelEnd .rel2
            (p1AVal (gBlocksToP1Var R i j s b) (pA R (.kron 1 bR) rfl) (ppTgtVec R i u))) = 0 := funext fun w ↦ by
          rw [qTgtEval_labelEnd_rel2]
          rcases j with _ | _ | _ | m
          · rfl
          · rfl
          · rfl
          · dsimp only; split_ifs
            · exact hppSrc_k1 bR u _
            · rfl
        cases bQ
        · rw [(qSrcEval_labelEnd_kron2 R j _ v).2, (qSrcEval_labelEnd_kron2 R j _ v).2, ht1, ht2, map_zero]; simp
        · rw [(qSrcEval_labelEnd_kron2 R j _ v).1, (qSrcEval_labelEnd_kron2 R j _ v).1, ht1, ht2, map_zero]; simp
      have htele1_0 : ∀ (k : Fin 4) (m : Fin 3) (bQ : Bool),
          qSrcEval R j (p1AVal (gBlocksToP1Var R i j s b)
            (pA R (.abvR 0 k) rfl * at_ R * pA R (.q 0 m) rfl * pA R (.kron 2 bQ) rfl) (ppTgtVec R i u)) v = 0 := fun k m bQ ↦ by
        rw [p1AVal_mul_path, qSrcEval_add, p1AVal_mul_path, map_add, qSrcEval_add, p1AVal_mul_path,
          map_add, map_add, qSrcEval_add]
        simp only [P1ZeroDiffRaw.action_pA, map_mul, MulOpposite.unop_mul, mul_apply_eq_comp,
          p1AVal_gBlocks_t_zero, map_zero, qSrcEval_zero, zero_add]
        rw [haVal_k2 bQ _ (fun v' hv' ↦ (graphRaw R i).labelEnd_apply_ne hv' _),
          haVal_q 0 m _ (fun v' hv' ↦ (graphRaw R i).labelEnd_apply_ne hv' _), map_zero, qSrcEval_zero, zero_add, zero_add]
        have hqt : qTgtEval R j ((graphRaw R j).labelEnd (.q 0 m) ((graphRaw R j).labelEnd .t
            (p1AVal (gBlocksToP1Var R i j s b) (pA R (.abvR 0 k) rfl) (ppTgtVec R i u)))) = 0 := funext fun r ↦ by
          rw [qTgtEval_labelEnd_q0, hEval_labelEnd_t, habvRP0 k u, neg_zero, ite_self]; rfl
        cases bQ
        · rw [(qSrcEval_labelEnd_kron2 R j _ v).2, hqt, map_zero]; rfl
        · rw [(qSrcEval_labelEnd_kron2 R j _ v).1, hqt, map_zero]; rfl
      have htele1_1 : ∀ (k : Fin 4) (m : Fin 3) (bQ : Bool),
          qSrcEval R j (p1AVal (gBlocksToP1Var R i j s b)
            (pA R (.abvR 1 k) rfl * at_ R * pA R (.q 1 m) rfl * pA R (.kron 2 bQ) rfl) (ppTgtVec R i u)) v = 0 := fun k m bQ ↦ by
        rw [p1AVal_mul_path, qSrcEval_add, p1AVal_mul_path, map_add, qSrcEval_add, p1AVal_mul_path,
          map_add, map_add, qSrcEval_add]
        simp only [P1ZeroDiffRaw.action_pA, map_mul, MulOpposite.unop_mul, mul_apply_eq_comp,
          p1AVal_gBlocks_t_zero, map_zero, qSrcEval_zero, zero_add]
        rw [haVal_k2 bQ _ (fun v' hv' ↦ (graphRaw R i).labelEnd_apply_ne hv' _),
          haVal_q 1 m _ (fun v' hv' ↦ (graphRaw R i).labelEnd_apply_ne hv' _), map_zero, qSrcEval_zero, zero_add, zero_add]
        have hqt : qTgtEval R j ((graphRaw R j).labelEnd (.q 1 m) ((graphRaw R j).labelEnd .t
            (p1AVal (gBlocksToP1Var R i j s b) (pA R (.abvR 1 k) rfl) (ppTgtVec R i u)))) = 0 := funext fun r ↦ by
          rw [qTgtEval_labelEnd_q1, hEval_labelEnd_t, habvRP1 k u, ite_self]; rfl
        cases bQ
        · rw [(qSrcEval_labelEnd_kron2 R j _ v).2, hqt, map_zero]; rfl
        · rw [(qSrcEval_labelEnd_kron2 R j _ v).1, hqt, map_zero]; rfl
      have htele2_0 : ∀ (k : Fin 3) (r : Fin 2),
          qSrcEval R j (p1AVal (gBlocksToP1Var R i j s b)
            (pA R (.kron 1 true) rfl * pA R (.abv 0 k) rfl * at_ R * pA R (.qR 0 r) rfl) (ppTgtVec R i u)) v = 0 := fun k r ↦ by
        rw [p1AVal_mul_path, qSrcEval_add, P1ZeroDiffRaw.action_pA, labelEnd_qR_zero, LinearMap.zero_apply,
          qSrcEval_zero, add_zero]
        simp only [map_mul, MulOpposite.unop_mul, mul_apply_eq_comp, P1ZeroDiffRaw.action_pA]
        rw [haVal_qR 0 r _ (fun v' hv' ↦ (graphRaw R i).labelEnd_apply_ne hv' _), qSrcEval_zero]
      have htele2_1 : ∀ (k : Fin 3) (r : Fin 2),
          qSrcEval R j (p1AVal (gBlocksToP1Var R i j s b)
            (pA R (.kron 1 true) rfl * pA R (.abv 1 k) rfl * at_ R * pA R (.qR 1 r) rfl) (ppTgtVec R i u)) v = 0 := fun k r ↦ by
        rw [p1AVal_mul_path, qSrcEval_add, P1ZeroDiffRaw.action_pA, labelEnd_qR_zero, LinearMap.zero_apply,
          qSrcEval_zero, add_zero]
        simp only [map_mul, MulOpposite.unop_mul, mul_apply_eq_comp, P1ZeroDiffRaw.action_pA]
        rw [haVal_qR 1 r _ (fun v' hv' ↦ (graphRaw R i).labelEnd_apply_ne hv' _), qSrcEval_zero]
      dsimp only [p1LabelBoundary]
      rw [p1AVal_sub_path, p1AVal_sub_path, p1AVal_sub_path, p1AVal_gBlocks_tele4_cV_zero, sub_zero]
      dsimp only [tele3, xR, yR, xQ, yQ, aa, ab, aaR, abR, aq0, aq1, aq0R, aq1R]
      simp only [p1AVal_sub_path, p1AVal_add_path, qSrcEval_sub, qSrcEval_add, hrel, htele1_0, htele1_1, htele2_0, htele2_1,
        sub_self, add_zero, smul_zero, mul_zero]; rfl
  -- 4. `aP`
  · refine Prod.ext (funext fun h ↦ funext fun k ↦ funext fun u ↦ ?_)
      (funext fun h ↦ funext fun k ↦ funext fun u ↦ ?_)
    · rw [(gBlocks_d_aP R b h k u).1, p1AVal_d_pA R _ (.abv 0 k) rfl (ppSrcVec_mem R i u)]
      simp only [p1LabelBoundary, p1AVal_zero_path, smul_zero, add_zero, eEval_smul, eEval_sub, eEval_labelEnd_abv0]
      rw [hvVal_e _ (fun w hw ↦ (graphRaw R i).labelEnd_apply_ne hw _), eEval_zero, sub_zero]
      rcases j with _ | _ | _ | m
      · dsimp only; rw [hppSrc_v u k, mul_zero]; rfl
      · dsimp only; split_ifs
        · rw [hppSrc_v u _, mul_zero]; rfl
        · rw [mul_zero]; rfl
      · dsimp only; split_ifs
        · rw [hppSrc_v u 0, mul_zero]; rfl
        · rw [mul_zero]; rfl
      · dsimp only; rw [mul_zero]; rfl
    · rw [(gBlocks_d_aRP R b h k u).1, p1AVal_d_pA R _ (.abvR 0 k) rfl (ppTgtVec_mem R i u)]
      simp only [eEval_smul, eEval_add, eEval_sub, eEval_zsmul, eEval_labelEnd_abvR0]
      rw [hvVal_e _ (fun w hw ↦ (graphRaw R i).labelEnd_apply_ne hw _), eEval_zero, sub_zero]
      have hmul : ∀ (isX : Bool) (r : Fin 3),
          eEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R (.kron 1 isX) rfl * aa R r) (ppTgtVec R i u)) = 0 := fun isX r ↦ by
        rw [p1AVal_mul_path, eEval_add, P1ZeroDiffRaw.action_pA, P1ZeroDiffRaw.action_pA, eEval_labelEnd_abv0]
        have h1 : eEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R (.abv 0 r) rfl)
            ((graphRaw R i).labelEnd (.kron 1 isX) (ppTgtVec R i u))) = 0 := by
          cases isX
          · rw [(labelEnd_kron1_ppTgt R i u).2]
            rcases i with _ | _ | _ | m
            · exact habvP0 r _
            · exact habvP0 r _
            · exact u.elim0
            · dsimp only; split_ifs
              · exact habvP0 r _
              · rw [map_zero, eEval_zero]
          · rw [(labelEnd_kron1_ppTgt R i u).1]
            rcases i with _ | _ | _ | m
            · exact habvP0 r _
            · exact habvP0 r _
            · exact u.elim0
            · dsimp only; split_ifs
              · exact habvP0 r _
              · rw [map_zero, eEval_zero]
        rw [h1, zero_add]
        rcases j with _ | _ | _ | m
        · exact hppSrc_k1 isX u r
        · dsimp only; split_ifs
          · exact hppSrc_k1 isX u _
          · rfl
        · dsimp only; split_ifs
          · exact hppSrc_k1 isX u 0
          · rfl
        · rfl
      have hbd0 : eEval R j (p1AVal (gBlocksToP1Var R i j s b) (p1LabelBoundary R (.abvR 0 k)) (ppTgtVec R i u)) = 0 := by
        fin_cases k <;>
        · dsimp only [p1LabelBoundary, xR, yR]
          simp only [p1AVal_sub_path, eEval_sub, hmul, sub_self]
      rw [hbd0, smul_zero, add_zero]
      rcases j with _ | _ | _ | m
      · dsimp only; rw [mul_zero]; rfl
      · dsimp only; rw [mul_zero]; rfl
      · dsimp only; rw [mul_zero]; rfl
      · dsimp only; split_ifs
        · rw [hppTgt_v u 0, mul_zero]; rfl
        · rw [mul_zero]; rfl
  -- 5. `bP`
  · refine Prod.ext (funext fun h ↦ funext fun k ↦ funext fun u ↦ ?_)
      (funext fun h ↦ funext fun k ↦ funext fun u ↦ ?_)
    · rw [(gBlocks_d_aP R b h k u).2, p1AVal_d_pA R _ (.abv 1 k) rfl (ppSrcVec_mem R i u)]
      simp only [p1LabelBoundary, p1AVal_zero_path, smul_zero, add_zero, eEval_smul, eEval_sub, eEval_labelEnd_abv1]
      rw [hvVal_e _ (fun w hw ↦ (graphRaw R i).labelEnd_apply_ne hw _), eEval_zero, sub_zero]
      rcases j with _ | _ | _ | m
      · dsimp only; rw [hppSrc_v u k, mul_zero]; rfl
      · dsimp only; split_ifs
        · rw [hppSrc_v u _, mul_zero]; rfl
        · rw [mul_zero]; rfl
      · dsimp only; split_ifs
        · rw [hppSrc_v u 0, mul_zero]; rfl
        · rw [mul_zero]; rfl
      · dsimp only; rw [mul_zero]; rfl
    · rw [(gBlocks_d_aRP R b h k u).2, p1AVal_d_pA R _ (.abvR 1 k) rfl (ppTgtVec_mem R i u)]
      simp only [eEval_smul, eEval_add, eEval_sub, eEval_zsmul, eEval_labelEnd_abvR1]
      rw [hvVal_e _ (fun w hw ↦ (graphRaw R i).labelEnd_apply_ne hw _), eEval_zero, sub_zero]
      have hmul : ∀ (isX : Bool) (r : Fin 3),
          eEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R (.kron 1 isX) rfl * ab R r) (ppTgtVec R i u)) = 0 := fun isX r ↦ by
        rw [p1AVal_mul_path, eEval_add, P1ZeroDiffRaw.action_pA, P1ZeroDiffRaw.action_pA, eEval_labelEnd_abv1]
        have h1 : eEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R (.abv 1 r) rfl)
            ((graphRaw R i).labelEnd (.kron 1 isX) (ppTgtVec R i u))) = 0 := by
          cases isX
          · rw [(labelEnd_kron1_ppTgt R i u).2]
            rcases i with _ | _ | _ | m
            · exact habvP1 r _
            · exact habvP1 r _
            · exact u.elim0
            · dsimp only; split_ifs
              · exact habvP1 r _
              · rw [map_zero, eEval_zero]
          · rw [(labelEnd_kron1_ppTgt R i u).1]
            rcases i with _ | _ | _ | m
            · exact habvP1 r _
            · exact habvP1 r _
            · exact u.elim0
            · dsimp only; split_ifs
              · exact habvP1 r _
              · rw [map_zero, eEval_zero]
        rw [h1, zero_add]
        rcases j with _ | _ | _ | m
        · exact hppSrc_k1 isX u r
        · dsimp only; split_ifs
          · exact hppSrc_k1 isX u _
          · rfl
        · dsimp only; split_ifs
          · exact hppSrc_k1 isX u 0
          · rfl
        · rfl
      have hbd1 : eEval R j (p1AVal (gBlocksToP1Var R i j s b) (p1LabelBoundary R (.abvR 1 k)) (ppTgtVec R i u)) = 0 := by
        fin_cases k <;>
        · dsimp only [p1LabelBoundary, xR, yR]
          simp only [p1AVal_sub_path, eEval_sub, hmul, sub_self]
      rw [hbd1, smul_zero, add_zero]
      rcases j with _ | _ | _ | m
      · dsimp only; rw [mul_zero]; rfl
      · dsimp only; rw [mul_zero]; rfl
      · dsimp only; rw [mul_zero]; rfl
      · dsimp only; split_ifs
        · rw [hppTgt_v u _, neg_zero, mul_zero]; rfl
        · rw [mul_zero]; rfl
  -- 6. `rPP`
  · refine Prod.ext hv.2.2.2.2.1 (funext fun h ↦ Prod.ext (funext fun u ↦ funext fun v ↦ ?_) (funext fun u ↦ funext fun v ↦ ?_))
    · rw [(gBlocks_d_rPP_kron R b h u v).1, p1AVal_d_pA R _ (.kron 1 true) rfl (ppTgtVec_mem R i u)]
      simp only [p1LabelBoundary, p1AVal_zero_path, smul_zero, add_zero, ppSrcEval_smul, ppSrcEval_sub,
        (ppSrcEval_labelEnd_kron1 R j _ v).1]
      have hvt : ppTgtEval R j (p1VVal (gBlocksToP1Var R i j s b) (ppTgtVec R i u)) = 0 := funext (hppTgt_v u)
      rw [hvt, map_zero, Pi.zero_apply, zero_sub]
      have hsrc : ppSrcEval R j (p1VVal (gBlocksToP1Var R i j s b) ((graphRaw R i).labelEnd (.kron 1 true) (ppTgtVec R i u))) v = 0 := by
        rw [(labelEnd_kron1_ppTgt R i u).1]
        rcases i with _ | _ | _ | m
        · exact hppSrc_v _ v
        · exact hppSrc_v _ v
        · exact u.elim0
        · dsimp only; split_ifs
          · exact hppSrc_v _ v
          · rw [map_zero, ppSrcEval_zero]
      rw [hsrc, neg_zero, mul_zero]; rfl
    · rw [(gBlocks_d_rPP_kron R b h u v).2, p1AVal_d_pA R _ (.kron 1 false) rfl (ppTgtVec_mem R i u)]
      simp only [p1LabelBoundary, p1AVal_zero_path, smul_zero, add_zero, ppSrcEval_smul, ppSrcEval_sub,
        (ppSrcEval_labelEnd_kron1 R j _ v).2]
      have hvt : ppTgtEval R j (p1VVal (gBlocksToP1Var R i j s b) (ppTgtVec R i u)) = 0 := funext (hppTgt_v u)
      rw [hvt, map_zero, Pi.zero_apply, zero_sub]
      have hsrc : ppSrcEval R j (p1VVal (gBlocksToP1Var R i j s b) ((graphRaw R i).labelEnd (.kron 1 false) (ppTgtVec R i u))) v = 0 := by
        rw [(labelEnd_kron1_ppTgt R i u).2]
        rcases i with _ | _ | _ | m
        · exact hppSrc_v _ v
        · exact hppSrc_v _ v
        · exact u.elim0
        · dsimp only; split_ifs
          · exact hppSrc_v _ v
          · rw [map_zero, ppSrcEval_zero]
      rw [hsrc, neg_zero, mul_zero]; rfl
  -- 7. `q0`
  · refine Prod.ext (funext fun h ↦ funext fun k ↦ funext fun v ↦ ?_)
      (funext fun h ↦ funext fun k ↦ funext fun v ↦ ?_)
    · rw [(gBlocks_d_q R b h k v).1, p1AVal_d_pA R _ (.q 0 k) rfl (hVec_mem R i)]
      simp only [p1LabelBoundary, p1AVal_zero_path, smul_zero, add_zero, hhv0, map_zero, zero_sub]
      rw [hvVal_qTgt _ (fun w hw ↦ (graphRaw R i).labelEnd_apply_ne hw _), neg_zero, smul_zero]; rfl
    · rw [(gBlocks_d_qR R b h k v).1, p1AVal_d_pA R _ (.qR 0 k) rfl (hVec_mem R i)]
      simp only [labelEnd_qR_zero, LinearMap.zero_apply, map_zero, sub_self, zero_add]
      fin_cases k <;>
      · dsimp only [p1LabelBoundary, xQ, yQ, aq0]
        rw [p1AVal_sub_path, p1AVal_mul_path, p1AVal_mul_path]
        simp only [P1ZeroDiffRaw.action_pA, hq0a, map_zero, add_zero]
        rw [haVal_k2 false _ (fun w hw ↦ (graphRaw R i).labelEnd_apply_ne hw _),
          haVal_k2 true _ (fun w hw ↦ (graphRaw R i).labelEnd_apply_ne hw _), sub_self, smul_zero, smul_zero]; rfl
  -- 8. `q1`
  · refine Prod.ext (funext fun h ↦ funext fun k ↦ funext fun v ↦ ?_)
      (funext fun h ↦ funext fun k ↦ funext fun v ↦ ?_)
    · rw [(gBlocks_d_q R b h k v).2, p1AVal_d_pA R _ (.q 1 k) rfl (hVec_mem R i)]
      simp only [p1LabelBoundary, p1AVal_zero_path, smul_zero, add_zero, hhv0, map_zero, zero_sub]
      rw [hvVal_qTgt _ (fun w hw ↦ (graphRaw R i).labelEnd_apply_ne hw _), neg_zero, smul_zero]; rfl
    · rw [(gBlocks_d_qR R b h k v).2, p1AVal_d_pA R _ (.qR 1 k) rfl (hVec_mem R i)]
      simp only [labelEnd_qR_zero, LinearMap.zero_apply, map_zero, sub_self, zero_add]
      fin_cases k <;>
      · dsimp only [p1LabelBoundary, xQ, yQ, aq1]
        rw [p1AVal_sub_path, p1AVal_mul_path, p1AVal_mul_path]
        simp only [P1ZeroDiffRaw.action_pA, hq0a, map_zero, add_zero]
        rw [haVal_k2 false _ (fun w hw ↦ (graphRaw R i).labelEnd_apply_ne hw _),
          haVal_k2 true _ (fun w hw ↦ (graphRaw R i).labelEnd_apply_ne hw _), sub_self, smul_zero, smul_zero]; rfl
  -- 9. `qBlock`
  · refine Prod.ext hv.2.2.2.2.2.1 (funext fun h ↦ Prod.ext (funext fun u ↦ funext fun v ↦ ?_) (funext fun u ↦ funext fun v ↦ ?_))
    · rw [(gBlocks_d_qBlock_kron R b h u v).1, p1AVal_d_pA R _ (.kron 2 true) rfl (qTgtVec_mem R i u)]
      simp only [p1LabelBoundary, p1AVal_zero_path, smul_zero, add_zero, hqTgt0, map_zero, zero_sub,
        (labelEnd_kron2_qTgt R i u).1, hqSrc0, neg_zero, smul_zero]; rfl
    · rw [(gBlocks_d_qBlock_kron R b h u v).2, p1AVal_d_pA R _ (.kron 2 false) rfl (qTgtVec_mem R i u)]
      simp only [p1LabelBoundary, p1AVal_zero_path, smul_zero, add_zero, hqTgt0, map_zero, zero_sub,
        (labelEnd_kron2_qTgt R i u).2, hqSrc0, neg_zero, smul_zero]; rfl

end GBlocksFormulas

/-! ## Section 2: Exact direct-sum splitting of `gBlocksComplex` into `GOcod`, `GOdom`, `GOO`, `GCoreP` -/

section GBlocksSplitting

lemma kronRHom_zero_fst (K1 K2 : KronKind) (s : ℤ) :
    (0 : (kronRHomComplex R K1 K2).X s).1 = 0 := rfl

lemma kronRHom_zero_snd (K1 K2 : KronKind) (s : ℤ) :
    (0 : (kronRHomComplex R K1 K2).X s).2 = 0 := rfl

lemma mergeZeroRight_i {A H_A B : GradedComplex R} (SA : SDR A H_A)
    (SB : SDR B (GradedComplex.zero R))
    (δ : ∀ s, B.X s →ₗ[R] A.X (s + 1))
    (hδ : ∀ s (b : B.X s), A.d (s + 1) (δ s b) + δ (s + 1) (B.d s b) = 0)
    (s : ℤ) (u : H_A.X s) :
    (SDR.mergeZeroRight SA SB δ hδ).i s u = (SA.i s u, 0) := by
  have hB0 : SB.normalize.1.i s (0 : (GradedComplex.zero R).X s) = 0 := map_zero _
  change (SA.normalize.1.i s u - A.cast _ (SA.normalize.1.h (s + 1) (δ s (SB.normalize.1.i s 0))),
          SB.normalize.1.i s 0) = (SA.i s u, 0)
  rw [hB0, map_zero, map_zero, map_zero, sub_zero, SA.normalize.2.1]

lemma sdr_trans_i {C H₁ H₂ : GradedComplex R} (S₁ : SDR C H₁) (S₂ : SDR H₁ H₂) (s : ℤ) (u : H₂.X s) :
    (S₁.trans S₂).i s u = S₁.i s (S₂.i s u) := rfl

lemma sdr_trans_p {C H₁ H₂ : GradedComplex R} (S₁ : SDR C H₁) (S₂ : SDR H₁ H₂) (s : ℤ) (x : C.X s) :
    (S₁.trans S₂).p s x = S₂.p s (S₁.p s x) := rfl

lemma sdr_trans_h {C H₁ H₂ : GradedComplex R} (S₁ : SDR C H₁) (S₂ : SDR H₁ H₂) (s : ℤ) (x : C.X s) :
    (S₁.trans S₂).h s x = S₁.h s x + S₁.i (s - 1) (S₂.h s (S₁.p s x)) := rfl

lemma sdr_prod_i {C₁ H₁ C₂ H₂ : GradedComplex R} (S₁ : SDR C₁ H₁) (S₂ : SDR C₂ H₂) (s : ℤ)
    (u₁ : H₁.X s) (u₂ : H₂.X s) :
    (S₁.prod S₂).i s (u₁, u₂) = (S₁.i s u₁, S₂.i s u₂) := rfl

lemma sdr_prod_p {C₁ H₁ C₂ H₂ : GradedComplex R} (S₁ : SDR C₁ H₁) (S₂ : SDR C₂ H₂) (s : ℤ)
    (x₁ : C₁.X s) (x₂ : C₂.X s) :
    (S₁.prod S₂).p s (x₁, x₂) = (S₁.p s x₁, S₂.p s x₂) := rfl

lemma sdr_prod_h {C₁ H₁ C₂ H₂ : GradedComplex R} (S₁ : SDR C₁ H₁) (S₂ : SDR C₂ H₂) (s : ℤ)
    (x₁ : C₁.X s) (x₂ : C₂.X s) :
    (S₁.prod S₂).h s (x₁, x₂) = (S₁.h s x₁, S₂.h s x₂) := rfl

lemma sdr_prod_h_zero_left {C₁ H₁ C₂ H₂ : GradedComplex R} (S₁ : SDR C₁ H₁) (S₂ : SDR C₂ H₂) (s : ℤ)
    (x₂ : C₂.X s) :
    (S₁.prod S₂).h s (0, x₂) = (0, S₂.h s x₂) :=
  Prod.ext (map_zero (S₁.h s)) rfl

lemma sdr_prod_h_zero_right {C₁ H₁ C₂ H₂ : GradedComplex R} (S₁ : SDR C₁ H₁) (S₂ : SDR C₂ H₂) (s : ℤ)
    (x₁ : C₁.X s) :
    (S₁.prod S₂).h s (x₁, 0) = (S₁.h s x₁, 0) :=
  Prod.ext rfl (map_zero (S₂.h s))

lemma sdr_normalize_h {C H : GradedComplex R} (S : SDR C H) (s : ℤ) (x : C.X s) :
    S.normalize.1.h s x = S.h s (x - S.i s (S.p s x)) - S.i (s - 1) (S.p (s - 1) (S.h s (x - S.i s (S.p s x)))) := rfl

def splitTwistMerge {C : GradedComplex R}
    {AX BX : ℤ → Type} [∀ s, AddCommGroup (AX s)] [∀ s, Module R (AX s)]
    [∀ s, AddCommGroup (BX s)] [∀ s, Module R (BX s)]
    (sp : SDR.SplitTwist C AX BX) {H_A H_B : GradedComplex R}
    (SA : SDR ⟨AX, sp.dA, sp.hdA⟩ H_A) (SB : SDR ⟨BX, sp.dB, sp.hdB⟩ H_B) :
    SDR C (H_A.twist H_B (SDR.mergedTwist SA SB sp.δ) (SDR.mergedTwist_anti SA SB sp.δ sp.hδ)) :=
  (SDR.ofIso sp.iso).trans (SDR.merge SA SB sp.δ sp.hδ)

def splitTwistMergeZeroLeft {C : GradedComplex R}
    {AX BX : ℤ → Type} [∀ s, AddCommGroup (AX s)] [∀ s, Module R (AX s)]
    [∀ s, AddCommGroup (BX s)] [∀ s, Module R (BX s)]
    (sp : SDR.SplitTwist C AX BX) {H_B : GradedComplex R}
    (SA : SDR ⟨AX, sp.dA, sp.hdA⟩ (GradedComplex.zero R)) (SB : SDR ⟨BX, sp.dB, sp.hdB⟩ H_B) :
    SDR C H_B :=
  (SDR.ofIso sp.iso).trans (SDR.mergeZeroLeft SA SB sp.δ sp.hδ)

def splitTwistMergeZeroRight {C : GradedComplex R}
    {AX BX : ℤ → Type} [∀ s, AddCommGroup (AX s)] [∀ s, Module R (AX s)]
    [∀ s, AddCommGroup (BX s)] [∀ s, Module R (BX s)]
    (sp : SDR.SplitTwist C AX BX) {H_A : GradedComplex R}
    (SA : SDR ⟨AX, sp.dA, sp.hdA⟩ H_A) (SB : SDR ⟨BX, sp.dB, sp.hdB⟩ (GradedComplex.zero R)) :
    SDR C H_A :=
  (SDR.ofIso sp.iso).trans (SDR.mergeZeroRight SA SB sp.δ sp.hδ)

def splitTwistMergeEquivZero {C : GradedComplex R}
    {AX BX : ℤ → Type} [∀ s, AddCommGroup (AX s)] [∀ s, Module R (AX s)]
    [∀ s, AddCommGroup (BX s)] [∀ s, Module R (BX s)]
    (sp : SDR.SplitTwist C AX BX) (q : ℤ) {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (SA : SDR ⟨AX, sp.dA, sp.hdA⟩ (SDR.singleComplex (R := R) (q + 1) M))
    (SB : SDR ⟨BX, sp.dB, sp.hdB⟩ (SDR.singleComplex (R := R) q N))
    (e : N ≃ₗ[R] M)
    (he : twistSingleMap q (SDR.mergedTwist SA SB sp.δ) = e.toLinearMap) :
    SDR C (GradedComplex.zero R) :=
  let eTw : N ≃ₗ[R] M :=
    LinearEquiv.ofLinearMap (twistSingleMap q (SDR.mergedTwist SA SB sp.δ)) e.symm.toLinearMap
      (by rw [he]; exact LinearMap.ext fun x ↦ e.apply_symm_apply x)
      (by rw [he]; exact LinearMap.ext fun x ↦ e.symm_apply_apply x)
  let sTwo := ((SDR.ofIso sp.iso).trans (SDR.merge SA SB sp.δ sp.hδ)).trans
    (SDR.ofIso (twistSingleToTwoTermIso q _ _))
  sTwo.trans (twoTermEquivZeroSDR q eTw)

lemma sdr_ofIso_trans_i {C₁ C₂ H : GradedComplex R} (e : GradedIso C₁ C₂) (S : SDR C₂ H) (s : ℤ) (u : H.X s) :
    ((SDR.ofIso e).trans S).i s u = (e.e s).symm (S.i s u) := rfl

lemma sdr_ofIso_trans_p {C₁ C₂ H : GradedComplex R} (e : GradedIso C₁ C₂) (S : SDR C₂ H) (s : ℤ) (x : C₁.X s) :
    ((SDR.ofIso e).trans S).p s x = S.p s (e.e s x) := rfl

lemma sdr_ofIso_trans_h {C₁ C₂ H : GradedComplex R} (e : GradedIso C₁ C₂) (S : SDR C₂ H) (s : ℤ) (x : C₁.X s) :
    ((SDR.ofIso e).trans S).h s x = (e.e (s - 1)).symm (S.h s (e.e s x)) := by
  change (0 : C₁.X (s - 1)) + (e.e (s - 1)).symm (S.h s (e.e s x)) = _
  exact zero_add _

lemma sdr_trans_ofIso_h {C H₁ H₂ : GradedComplex R} (S : SDR C H₁) (e : GradedIso H₁ H₂) (s : ℤ) (x : C.X s) :
    (S.trans (SDR.ofIso e)).h s x = S.h s x := by
  change S.h s x + S.i (s - 1) (0 : H₁.X (s - 1)) = S.h s x
  rw [map_zero, add_zero]

lemma mergeZeroRight_p {A H_A B : GradedComplex R} (SA : SDR A H_A)
    (SB : SDR B (GradedComplex.zero R))
    (δ : ∀ s, B.X s →ₗ[R] A.X (s + 1))
    (hδ : ∀ s (b : B.X s), A.d (s + 1) (δ s b) + δ (s + 1) (B.d s b) = 0)
    (s : ℤ) (a : A.X s) (b : B.X s) :
    (SDR.mergeZeroRight SA SB δ hδ).p s (a, b) =
      SA.p s a - H_A.cast (by omega : (s - 1) + 1 = s) (SA.p ((s - 1) + 1) (δ (s - 1) (SB.h s b))) := by
  have hBi : ∀ t (u : (GradedComplex.zero R).X t), SB.i t u = 0 := fun _ u ↦ by
    have : u = 0 := rfl; rw [this, map_zero]
  have hBh : SB.normalize.1.h s b = SB.h s b := by
    change SB.h s (b - SB.i s (SB.p s b)) - SB.i (s - 1) (SB.p (s - 1) _) = SB.h s b
    rw [hBi, sub_zero, hBi, sub_zero]
  change SA.normalize.1.p s a -
    H_A.cast (by omega : (s - 1) + 1 = s) (SA.normalize.1.p ((s - 1) + 1) (δ (s - 1) (SB.normalize.1.h s b))) = _
  rw [hBh, SA.normalize.2.2.1]

lemma mergeZeroRight_h_snd {A H_A B : GradedComplex R} (SA : SDR A H_A)
    (SB : SDR B (GradedComplex.zero R))
    (δ : ∀ s, B.X s →ₗ[R] A.X (s + 1))
    (hδ : ∀ s (b : B.X s), A.d (s + 1) (δ s b) + δ (s + 1) (B.d s b) = 0)
    (s : ℤ) (a : A.X s) (b : B.X s) :
    ((SDR.mergeZeroRight SA SB δ hδ).h s (a, b)).2 = SB.h s b := by
  have hBi : ∀ t (u : (GradedComplex.zero R).X t), SB.i t u = 0 := fun _ u ↦ by
    have : u = 0 := rfl; rw [this, map_zero]
  have htr := sdr_trans_ofIso_h R (SDR.merge SA SB δ hδ) (SDR.stripZeroRight H_A _ _) s (a, b)
  unfold SDR.mergeZeroRight
  rw [htr]
  change SB.normalize.1.h s b = SB.h s b
  change SB.h s (b - SB.i s (SB.p s b)) - SB.i (s - 1) (SB.p (s - 1) _) = SB.h s b
  rw [hBi, sub_zero, hBi, sub_zero]

lemma mergeZeroLeft_i {A B H_B : GradedComplex R} (SA : SDR A (GradedComplex.zero R))
    (SB : SDR B H_B)
    (δ : ∀ s, B.X s →ₗ[R] A.X (s + 1))
    (hδ : ∀ s (b : B.X s), A.d (s + 1) (δ s b) + δ (s + 1) (B.d s b) = 0)
    (s : ℤ) (u : H_B.X s) :
    (SDR.mergeZeroLeft SA SB δ hδ).i s u =
      (-(A.cast (by omega : (s + 1) - 1 = s) (SA.normalize.1.h (s + 1) (δ s (SB.i s u)))), SB.i s u) := by
  have hAi : SA.normalize.1.i s (0 : (GradedComplex.zero R).X s) = 0 := map_zero _
  change (SA.normalize.1.i s 0 -
      A.cast (by omega : (s + 1) - 1 = s) (SA.normalize.1.h (s + 1) (δ s (SB.normalize.1.i s u))),
      SB.normalize.1.i s u) = _
  rw [hAi, zero_sub, SB.normalize.2.1]

lemma mergeZeroLeft_p {A B H_B : GradedComplex R} (SA : SDR A (GradedComplex.zero R))
    (SB : SDR B H_B)
    (δ : ∀ s, B.X s →ₗ[R] A.X (s + 1))
    (hδ : ∀ s (b : B.X s), A.d (s + 1) (δ s b) + δ (s + 1) (B.d s b) = 0)
    (s : ℤ) (a : A.X s) (b : B.X s) :
    (SDR.mergeZeroLeft SA SB δ hδ).p s (a, b) = SB.p s b := by
  change SB.normalize.1.p s b = SB.p s b
  rw [SB.normalize.2.2.1]

lemma splitTwistMergeZeroRight_i {C : GradedComplex R}
    {AX BX : ℤ → Type} [∀ s, AddCommGroup (AX s)] [∀ s, Module R (AX s)]
    [∀ s, AddCommGroup (BX s)] [∀ s, Module R (BX s)]
    (sp : SDR.SplitTwist C AX BX) {H_A : GradedComplex R}
    (SA : SDR ⟨AX, sp.dA, sp.hdA⟩ H_A) (SB : SDR ⟨BX, sp.dB, sp.hdB⟩ (GradedComplex.zero R))
    (s : ℤ) (u : H_A.X s) :
    (splitTwistMergeZeroRight R sp SA SB).i s u = (sp.iso.e s).symm (SA.i s u, 0) :=
  (sdr_ofIso_trans_i R sp.iso _ s u).trans (congrArg (sp.iso.e s).symm (mergeZeroRight_i R SA SB sp.δ sp.hδ s u))

lemma splitTwistMergeZeroRight_p {C : GradedComplex R}
    {AX BX : ℤ → Type} [∀ s, AddCommGroup (AX s)] [∀ s, Module R (AX s)]
    [∀ s, AddCommGroup (BX s)] [∀ s, Module R (BX s)]
    (sp : SDR.SplitTwist C AX BX) {H_A : GradedComplex R}
    (SA : SDR ⟨AX, sp.dA, sp.hdA⟩ H_A) (SB : SDR ⟨BX, sp.dB, sp.hdB⟩ (GradedComplex.zero R))
    (s : ℤ) (x : C.X s) :
    (splitTwistMergeZeroRight R sp SA SB).p s x =
      SA.p s (sp.iso.e s x).1 -
        H_A.cast (by omega : (s - 1) + 1 = s)
          (SA.p ((s - 1) + 1) (sp.δ (s - 1) (SB.h s (sp.iso.e s x).2))) :=
  (sdr_ofIso_trans_p R sp.iso _ s x).trans (mergeZeroRight_p R SA SB sp.δ sp.hδ s (sp.iso.e s x).1 (sp.iso.e s x).2)

lemma splitTwistMergeZeroRight_h_snd {C : GradedComplex R}
    {AX BX : ℤ → Type} [∀ s, AddCommGroup (AX s)] [∀ s, Module R (AX s)]
    [∀ s, AddCommGroup (BX s)] [∀ s, Module R (BX s)]
    (sp : SDR.SplitTwist C AX BX) {H_A : GradedComplex R}
    (SA : SDR ⟨AX, sp.dA, sp.hdA⟩ H_A) (SB : SDR ⟨BX, sp.dB, sp.hdB⟩ (GradedComplex.zero R))
    (s : ℤ) (x : C.X s) :
    (sp.iso.e (s - 1) ((splitTwistMergeZeroRight R sp SA SB).h s x)).2 = SB.h s (sp.iso.e s x).2 := by
  rw [splitTwistMergeZeroRight, sdr_ofIso_trans_h, (sp.iso.e (s - 1)).apply_symm_apply]
  exact mergeZeroRight_h_snd R SA SB sp.δ sp.hδ s (sp.iso.e s x).1 (sp.iso.e s x).2

lemma splitTwistMergeEquivZero_h {C : GradedComplex R}
    {AX BX : ℤ → Type} [∀ s, AddCommGroup (AX s)] [∀ s, Module R (AX s)]
    [∀ s, AddCommGroup (BX s)] [∀ s, Module R (BX s)]
    (sp : SDR.SplitTwist C AX BX) (q : ℤ) {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (SA : SDR ⟨AX, sp.dA, sp.hdA⟩ (SDR.singleComplex (R := R) (q + 1) M))
    (SB : SDR ⟨BX, sp.dB, sp.hdB⟩ (SDR.singleComplex (R := R) q N))
    (e : N ≃ₗ[R] M)
    (he : twistSingleMap q (SDR.mergedTwist SA SB sp.δ) = e.toLinearMap)
    (x : C.X (q + 1)) (h0 : (sp.iso.e (q + 1) x).2 = 0) :
    sp.iso.e ((q + 1) - 1) ((splitTwistMergeEquivZero R sp q SA SB e he).h (q + 1) x) =
      (SA.normalize.1.h (q + 1) (sp.iso.e (q + 1) x).1, 0) +
      (SA.i ((q + 1) - 1) 0 -
        (⟨AX, sp.dA, sp.hdA⟩ : GradedComplex R).cast (by omega : (((q + 1) - 1) + 1) - 1 = (q + 1) - 1)
          (SA.normalize.1.h (((q + 1) - 1) + 1) (sp.δ ((q + 1) - 1)
            (SB.i ((q + 1) - 1) (fun h ↦ e.symm (SA.p (q + 1) (sp.iso.e (q + 1) x).1 ⟨rfl⟩))))),
       SB.i ((q + 1) - 1) (fun h ↦ e.symm (SA.p (q + 1) (sp.iso.e (q + 1) x).1 ⟨rfl⟩))) := by
  let δm := SA.mergedTwist SB sp.δ
  let hδm := SA.mergedTwist_anti SB sp.δ sp.hδ
  let sMerge := SDR.merge SA SB sp.δ sp.hδ
  let eTw : N ≃ₗ[R] M :=
    LinearEquiv.ofLinearMap (twistSingleMap q δm) e.symm.toLinearMap
      (by rw [he]; exact LinearMap.ext fun x ↦ e.apply_symm_apply x)
      (by rw [he]; exact LinearMap.ext fun x ↦ e.symm_apply_apply x)
  let sTwo := ((SDR.ofIso sp.iso).trans sMerge).trans (SDR.ofIso (twistSingleToTwoTermIso q δm hδm))
  have hstep : (splitTwistMergeEquivZero R sp q SA SB e he).h (q + 1) x =
      (sp.iso.e ((q + 1) - 1)).symm (sMerge.h (q + 1) (sp.iso.e (q + 1) x)) +
      (sp.iso.e ((q + 1) - 1)).symm (sMerge.i ((q + 1) - 1)
        (((twistSingleToTwoTermIso q δm hδm).e ((q + 1) - 1)).symm
          ((twoTermEquivZeroSDR q eTw).h (q + 1)
            ((twistSingleToTwoTermIso q δm hδm).e (q + 1) (sMerge.p (q + 1) (sp.iso.e (q + 1) x)))))) := by
    have h1 : (splitTwistMergeEquivZero R sp q SA SB e he).h (q + 1) x =
        sTwo.h (q + 1) x + sTwo.i ((q + 1) - 1) ((twoTermEquivZeroSDR q eTw).h (q + 1) (sTwo.p (q + 1) x)) :=
      rfl
    rw [h1]
    dsimp only [sTwo]
    rw [sdr_trans_ofIso_h, sdr_ofIso_trans_h]
    rfl
  rw [hstep, map_add, (sp.iso.e _).apply_symm_apply, (sp.iso.e _).apply_symm_apply]
  have hSBh : SB.normalize.1.h (q + 1) (sp.iso.e (q + 1) x).2 = 0 := by rw [h0, map_zero]
  have hp1 : (sMerge.p (q + 1) (sp.iso.e (q + 1) x)).1 = SA.p (q + 1) (sp.iso.e (q + 1) x).1 := by
    change SA.normalize.1.p (q + 1) (sp.iso.e (q + 1) x).1 -
      (SDR.singleComplex (R := R) (q + 1) M).cast _
        (SA.normalize.1.p _ (sp.δ _ (SB.normalize.1.h (q + 1) (sp.iso.e (q + 1) x).2))) = _
    rw [hSBh, map_zero, map_zero, map_zero, sub_zero, SA.normalize.2.2.1]
  have hm1 : sMerge.h (q + 1) (sp.iso.e (q + 1) x) =
      (SA.normalize.1.h (q + 1) (sp.iso.e (q + 1) x).1, 0) := by
    change (SA.normalize.1.h (q + 1) (sp.iso.e (q + 1) x).1 -
        (⟨AX, sp.dA, sp.hdA⟩ : GradedComplex R).cast _
          (SA.normalize.1.h _ (sp.δ _ (SB.normalize.1.h (q + 1) (sp.iso.e (q + 1) x).2))),
      SB.normalize.1.h (q + 1) (sp.iso.e (q + 1) x).2) = _
    rw [hSBh, map_zero, map_zero, map_zero, sub_zero]
  have htw : ((twistSingleToTwoTermIso q δm hδm).e ((q + 1) - 1)).symm
      ((twoTermEquivZeroSDR q eTw).h (q + 1)
        ((twistSingleToTwoTermIso q δm hδm).e (q + 1) (sMerge.p (q + 1) (sp.iso.e (q + 1) x)))) =
      (0, fun _ ↦ e.symm (SA.p (q + 1) (sp.iso.e (q + 1) x).1 ⟨rfl⟩)) := by
    refine Prod.ext (funext fun h ↦ by have := h.down; omega) (funext fun h ↦ ?_)
    have htwo : ∀ (y : (SDR.twoTermComplex q eTw.toLinearMap).X (q + 1)),
        (twoTermEquivZeroSDR q eTw).h (q + 1) y = (fun _ ↦ eTw.symm (y.2 ⟨rfl⟩), 0) := fun y ↦
      Prod.ext (funext fun _ ↦ add_zero _) (funext fun _ ↦ add_zero 0)
    refine (congrArg (fun z ↦ (((twistSingleToTwoTermIso q δm hδm).e ((q + 1) - 1)).symm z).2 h) (htwo _)).trans ?_
    change e.symm ((sMerge.p (q + 1) (sp.iso.e (q + 1) x)).1 ⟨rfl⟩) = _
    rw [hp1]
  rw [hm1, htw]
  congr 1

lemma twistSingleMap_mergedTwist {A B : GradedComplex R} (q : ℤ)
    {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (SA : SDR A (SDR.singleComplex (R := R) (q + 1) M))
    (SB : SDR B (SDR.singleComplex (R := R) q N))
    (δ : ∀ s, B.X s →ₗ[R] A.X (s + 1)) (γ : N) :
    twistSingleMap q (SDR.mergedTwist SA SB δ) γ =
      SA.p (q + 1) (δ q (SB.i q (fun _ ↦ γ))) ⟨rfl⟩ := by
  change SA.normalize.1.p (q + 1) (δ q (SB.normalize.1.i q (fun _ ↦ γ))) ⟨rfl⟩ = _
  rw [SA.normalize.2.2.1, SB.normalize.2.1]

lemma splitTwistMergeZeroLeft_p {C : GradedComplex R}
    {AX BX : ℤ → Type} [∀ s, AddCommGroup (AX s)] [∀ s, Module R (AX s)]
    [∀ s, AddCommGroup (BX s)] [∀ s, Module R (BX s)]
    (sp : SDR.SplitTwist C AX BX) {H_B : GradedComplex R}
    (SA : SDR ⟨AX, sp.dA, sp.hdA⟩ (GradedComplex.zero R)) (SB : SDR ⟨BX, sp.dB, sp.hdB⟩ H_B)
    (s : ℤ) (x : C.X s) :
    (splitTwistMergeZeroLeft R sp SA SB).p s x = SB.p s (sp.iso.e s x).2 :=
  (sdr_ofIso_trans_p R sp.iso _ s x).trans (mergeZeroLeft_p R SA SB sp.δ sp.hδ s (sp.iso.e s x).1 (sp.iso.e s x).2)

lemma hO1FromRPO_zero (i : ℕ) {s : ℤ} (h : PLift (s + 1 = 1 + 0 - (KronKind.pKind i).deg))
    (u : Fin (KronKind.pKind i).dimSrc) (v : Fin 3) :
    hO1FromRPO R i 0 h u v = 0 := by
  rcases i with _ | _ | _ | m
  · rfl
  · rfl
  · exact u.elim0
  · rfl

lemma hO0FromRPO_zero (i : ℕ) {s : ℤ} (h : PLift (s + 1 = 1 + 0 - (KronKind.pKind i).deg + 1))
    (u : Fin (KronKind.pKind i).dimTgt) (v : Fin 4) :
    hO0FromRPO R i 0 h u v = 0 := by
  rcases i with _ | _ | _ | m
  · change (0 : R) - 0 = 0; exact sub_self 0
  · exact u.elim0
  · rfl
  · simp [hO0FromRPO, kronRHom_zero_snd]

lemma rel1FromTop_zero (i : ℕ) {s : ℤ} (h : PLift (s + 1 = 2 - (KronKind.pKind i).deg))
    (k : Fin 3) (u : Fin (KronKind.pKind i).dimSrc) :
    rel1FromTop R i 0 0 h k u = 0 := by
  rcases i with _ | _ | _ | m
  · exact add_zero 0
  · exact add_zero 0
  · exact u.elim0
  · dsimp only [rel1FromTop]; split_ifs <;> exact add_zero 0

lemma rel1SFromCP_zero (i : ℕ) {s : ℤ} (h : PLift (s + 1 = 2 - (KronKind.pKind i).deg + 1))
    (k : Fin 4) (u : Fin (KronKind.pKind i).dimTgt) :
    rel1SFromCP R i 0 h k u = 0 := by
  rcases i with _ | _ | _ | m
  · dsimp only [rel1SFromCP]; split_ifs <;> first | rfl | exact add_zero 0
  · exact u.elim0
  · dsimp only [rel1SFromCP]; split_ifs <;> first | rfl | exact neg_zero
  · dsimp only [rel1SFromCP]; split_ifs <;> first | rfl | exact add_zero 0

lemma aOFromROP_zero (j : ℕ) {s : ℤ} (h : PLift (s + 1 = 1 - 0)) (k : Fin 3) (u : Fin 4) :
    aOFromROP R j 0 h k u = 0 := by
  rcases j with _ | _ | _ | m <;> simp [aOFromROP, kronRHom_zero_fst]

lemma aROFromROP_zero (j : ℕ) {s : ℤ} (h : PLift (s + 1 = 1 - 0 + 1)) (k : Fin 4) (u : Fin 3) :
    aROFromROP R j 0 h k u = 0 := by
  rcases j with _ | _ | _ | m <;> simp [aROFromROP, kronRHom_zero_fst, kronRHom_zero_snd]

lemma bOFromROP_zero (j : ℕ) {s : ℤ} (h : PLift (s + 1 = 1 - 0)) (k : Fin 3) (u : Fin 4) :
    bOFromROP R j 0 h k u = 0 := by
  rcases j with _ | _ | _ | m <;> simp [bOFromROP, kronRHom_zero_fst]

lemma bROFromROP_zero (j : ℕ) {s : ℤ} (h : PLift (s + 1 = 1 - 0 + 1)) (k : Fin 4) (u : Fin 3) :
    bROFromROP R j 0 h k u = 0 := by
  rcases j with _ | _ | _ | m <;> simp [bROFromROP, kronRHom_zero_fst, kronRHom_zero_snd]

lemma rel2OFromROP_zero (j : ℕ) {s : ℤ} (h : PLift (s + 1 = 2 + 0 - 0)) (u : Fin 4) (v : Fin (j + 3)) :
    rel2OFromROP R j 0 h u v = 0 := by
  rcases j with _ | _ | _ | m <;> simp [rel2OFromROP, kronRHom_zero_fst]

lemma rel2SOFromROP_zero (j : ℕ) {s : ℤ} (h : PLift (s + 1 = 2 + 0 - 0 + 1)) (u : Fin 3) (v : Fin (j + 4)) :
    rel2SOFromROP R j 0 h u v = 0 := by
  rcases j with _ | _ | _ | m <;> simp [rel2SOFromROP, kronRHom_zero_snd]

/-- Differential of `gBlocksComplex R i j` typed explicitly on the `abbrev` carrier `GBlocksX`. -/
def gBlocksD (i j : ℕ) (s : ℤ) : GBlocksX R i j s →ₗ[R] GBlocksX R i j (s + 1) :=
  (gBlocksComplex R i j).d s

lemma gBlocksD_apply {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s) :
    gBlocksD R i j s b = (gBlocksComplex R i j).d s b := rfl

/-- `(gBlocksComplex.d b).1.1` (`GOcod`) depends ONLY on `b.1.1`. -/
lemma gBlocks_d_Ocod_dep {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s) :
    ((gBlocksComplex R i j).d s b).1.1 =
      ((gBlocksComplex R i j).d s ((b.1.1, 0), (0, 0))).1.1 := by
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · rw [gBlocks_d_rel1_eq, gBlocks_d_rel1_eq]
  · rw [gBlocks_d_hO_eq, gBlocks_d_hO_eq]
  · rw [gBlocks_d_cP_eq, gBlocks_d_cP_eq]
  · rw [gBlocks_d_rPO_eq, gBlocks_d_rPO_eq]

/-- `(gBlocksComplex.d b).1.2` (`GOdom`) depends ONLY on `b.1.2`. -/
lemma gBlocks_d_Odom_dep {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s) :
    ((gBlocksComplex R i j).d s b).1.2 =
      ((gBlocksComplex R i j).d s ((0, b.1.2), (0, 0))).1.2 := by
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · rw [gBlocks_d_rel2O_eq, gBlocks_d_rel2O_eq]
  · rw [gBlocks_d_aO_bO_eq, gBlocks_d_aO_bO_eq]
  · rw [gBlocks_d_rOP_eq, gBlocks_d_rOP_eq]

/-- `(gBlocksComplex.d b).2` (`GOO × GCoreP`) depends ONLY on `b.2`. -/
lemma gBlocks_d_OOCoreP_dep {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s) :
    ((gBlocksComplex R i j).d s b).2 =
      ((gBlocksComplex R i j).d s ((0, 0), b.2)).2 := by
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · rw [gBlocks_d_cO_eq, gBlocks_d_cO_eq]
  · rw [gBlocks_d_rOO_eq, gBlocks_d_rOO_eq]
  · let b1 : (gBlocksComplex R i j).X s := ((b.1.1, b.1.2), (0, 0))
    let b2 : (gBlocksComplex R i j).X s := ((0, 0), b.2)
    have hsplit : (b : (gBlocksComplex R i j).X s) = b1 + b2 :=
      Prod.ext (Prod.ext (add_zero _).symm (add_zero _).symm) (zero_add _).symm
    conv_lhs => rw [hsplit]
    rw [map_add ((gBlocksComplex R i j).d s) b1 b2]
    change (((gBlocksComplex R i j).d s b1).2.2 + ((gBlocksComplex R i j).d s b2).2.2) = _
    rw [gBlocks_d_CoreP_of_zero R b1 rfl, zero_add]

/-- Direct-summand complex `GOcod`. -/
def gOcodComplex (i j : ℕ) : GradedComplex R where
  X := GOcodX R i
  add _ := inferInstance
  mod _ := inferInstance
  d s :=
    ((LinearMap.fst R (GOcodX R i (s + 1)) (GOdomX R j (s + 1))).comp
      (LinearMap.fst R (GOcodX R i (s + 1) × GOdomX R j (s + 1)) (GOOX R (s + 1) × GCorePX R i j (s + 1)))).comp
      ((gBlocksD R i j s).comp
        ((LinearMap.inl R (GOcodX R i s × GOdomX R j s) (GOOX R s × GCorePX R i j s)).comp
          (LinearMap.inl R (GOcodX R i s) (GOdomX R j s))))
  d_comp s x := by
    simp only [LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.inl_apply]
    rw [gBlocksD_apply, gBlocksD_apply]
    have h0 : (((((gBlocksComplex R i j).d s ((x, 0), 0)).1.1, 0), 0) : GBlocksX R i j (s + 1)) =
        ((((gBlocksComplex R i j).d s ((x, 0), 0)).1.1, 0), (0, 0)) := rfl
    rw [h0, ← gBlocks_d_Ocod_dep R ((gBlocksComplex R i j).d s ((x, 0), 0))]
    exact congrArg (fun p : GBlocksX R i j (s + 1 + 1) ↦ p.1.1) ((gBlocksComplex R i j).d_comp s ((x, 0), 0))

/-- Direct-summand complex `GOdom`. -/
def gOdomComplex (i j : ℕ) : GradedComplex R where
  X := GOdomX R j
  add _ := inferInstance
  mod _ := inferInstance
  d s :=
    ((LinearMap.snd R (GOcodX R i (s + 1)) (GOdomX R j (s + 1))).comp
      (LinearMap.fst R (GOcodX R i (s + 1) × GOdomX R j (s + 1)) (GOOX R (s + 1) × GCorePX R i j (s + 1)))).comp
      ((gBlocksD R i j s).comp
        ((LinearMap.inl R (GOcodX R i s × GOdomX R j s) (GOOX R s × GCorePX R i j s)).comp
          (LinearMap.inr R (GOcodX R i s) (GOdomX R j s))))
  d_comp s x := by
    simp only [LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.inl_apply,
      LinearMap.inr_apply]
    rw [gBlocksD_apply, gBlocksD_apply]
    have h0 : (((0, ((gBlocksComplex R i j).d s ((0, x), 0)).1.2), 0) : GBlocksX R i j (s + 1)) =
        ((0, ((gBlocksComplex R i j).d s ((0, x), 0)).1.2), (0, 0)) := rfl
    rw [h0, ← gBlocks_d_Odom_dep R ((gBlocksComplex R i j).d s ((0, x), 0))]
    exact congrArg (fun p : GBlocksX R i j (s + 1 + 1) ↦ p.1.2) ((gBlocksComplex R i j).d_comp s ((0, x), 0))

/-- Direct-summand complex `GOO × GCoreP`. -/
def gOOCorePComplex (i j : ℕ) : GradedComplex R where
  X s := GOOX R s × GCorePX R i j s
  add _ := inferInstance
  mod _ := inferInstance
  d s :=
    (LinearMap.snd R (GOcodX R i (s + 1) × GOdomX R j (s + 1)) (GOOX R (s + 1) × GCorePX R i j (s + 1))).comp
      ((gBlocksD R i j s).comp
        (LinearMap.inr R (GOcodX R i s × GOdomX R j s) (GOOX R s × GCorePX R i j s)))
  d_comp s x := by
    simp only [LinearMap.comp_apply, LinearMap.snd_apply, LinearMap.inr_apply]
    rw [gBlocksD_apply, gBlocksD_apply]
    have h0 : ((0, ((gBlocksComplex R i j).d s (0, x)).2) : GBlocksX R i j (s + 1)) =
        ((0, 0), ((gBlocksComplex R i j).d s (0, x)).2) := rfl
    rw [h0, ← gBlocks_d_OOCoreP_dep R ((gBlocksComplex R i j).d s (0, x))]
    exact congrArg (fun p : GBlocksX R i j (s + 1 + 1) ↦ p.2) ((gBlocksComplex R i j).d_comp s (0, x))

lemma gOcodComplex_d_apply {i j : ℕ} {s : ℤ} (x : GOcodX R i s) :
    (gOcodComplex R i j).d s x = ((gBlocksComplex R i j).d s ((x, 0), (0, 0))).1.1 := rfl

lemma gOdomComplex_d_apply {i j : ℕ} {s : ℤ} (x : GOdomX R j s) :
    (gOdomComplex R i j).d s x = ((gBlocksComplex R i j).d s ((0, x), (0, 0))).1.2 := rfl

lemma gOOCorePComplex_d_apply {i j : ℕ} {s : ℤ} (x : GOOX R s × GCorePX R i j s) :
    (gOOCorePComplex R i j).d s x = ((gBlocksComplex R i j).d s ((0, 0), x)).2 := rfl

/-- Exact direct-sum isomorphism `gBlocksComplex ≅ (gOcodComplex × gOdomComplex) × gOOCorePComplex`. -/
def gBlocksProdIso (i j : ℕ) :
    GradedIso (gBlocksComplex R i j)
      (((gOcodComplex R i j).prod (gOdomComplex R i j)).prod (gOOCorePComplex R i j)) where
  e _ :=
    { toFun := fun b ↦ b
      invFun := fun b ↦ b
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  comm s b := by
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · exact (gOcodComplex_d_apply R b.1.1).trans (gBlocks_d_Ocod_dep R b).symm
    · exact (gOdomComplex_d_apply R b.1.2).trans (gBlocks_d_Odom_dep R b).symm
    · exact (gOOCorePComplex_d_apply R b.2).trans (gBlocks_d_OOCoreP_dep R b).symm

/-- Subcomplex/quotient split of `gOOCorePComplex` into subcomplex `GOO` and quotient `GCoreP`. -/
def splitGOOCoreP (i j : ℕ) :
    SDR.SplitTwist (gOOCorePComplex R i j) (GOOX R) (GCorePX R i j) :=
  SDR.splitTwist (gOOCorePComplex R i j) (GOOX R) (GCorePX R i j)
    (fun s ↦ LinearEquiv.refl R (GOOX R s × GCorePX R i j s))
    (fun _ oo ↦ gBlocks_d_CoreP_of_zero R ((0, 0), (oo, 0)) rfl)

/-- Subcomplex `GOO` of `gOOCorePComplex`. -/
abbrev gOOComplex (i j : ℕ) : GradedComplex R :=
  ⟨GOOX R, (splitGOOCoreP R i j).dA, (splitGOOCoreP R i j).hdA⟩

/-- Quotient core complex `GCoreP` (10 blocks: `hP, P, rel2P, aP, bP, rPP, q0, q1, Q, u`). -/
abbrev gCorePComplex (i j : ℕ) : GradedComplex R :=
  ⟨GCorePX R i j, (splitGOOCoreP R i j).dB, (splitGOOCoreP R i j).hdB⟩

/-- Direct formula for `(gCorePComplex R i j).d s c` in terms of `(gBlocksComplex R i j).d`. -/
lemma gCorePComplex_d_eq {i j : ℕ} {s : ℤ} (c : GCorePX R i j s) :
    (gCorePComplex R i j).d s c = ((gBlocksComplex R i j).d s ((0, 0), (0, c))).2.2 := rfl

end GBlocksSplitting

/-! ## Section 3: Contraction of `gOOComplex` (`gOOSDR`) and `gOcodComplex` (`gOcodSDR`) -/

section GOOAndGOcodContract

/-- Symmetry of anti-diagonal projection: `diagInjProj k m (transpose (diagInjIncl m k γ)) = γ`. -/
lemma diagInjProj_transpose_diagInjIncl (k m : ℕ) (γ : Fin (m + k + 1) → R)
    (d : Fin (k + m + 1)) :
    diagInjProj R R k m (fun r j ↦ diagInjIncl R R m k γ j r) d = γ ⟨d.1, by omega⟩ := by
  dsimp only [diagInjProj, diagInjIncl, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hd : d.1 ≤ k
  · let r0 : Fin (k + 1) := ⟨d.1, by omega⟩
    rw [Finset.sum_eq_single r0]
    · have hcond : r0.1 ≤ d.1 ∧ d.1 - r0.1 ≤ m := by dsimp [r0]; omega
      rw [dif_tB hcond]
      have hor : (d.1 - r0.1 = 0 ∨ r0.1 = k) := Or.inl (by dsimp [r0]; omega)
      rw [if_tB hor]; congr 1; apply Fin.ext; dsimp [r0]; omega
    · intro r _ hne
      by_cases hcond : r.1 ≤ d.1 ∧ d.1 - r.1 ≤ m
      · rw [dif_tB hcond]
        have hnot : ¬ (d.1 - r.1 = 0 ∨ r.1 = k) := by
          intro hor; apply hne; apply Fin.ext; dsimp [r0]; rcases hor with h1 | h2 <;> omega
        rw [if_fB hnot]
      · rw [dif_fB hcond]
    · intro h; exact absurd (Finset.mem_univ r0) h
  · let r0 : Fin (k + 1) := Fin.last k
    rw [Finset.sum_eq_single r0]
    · have hcond : r0.1 ≤ d.1 ∧ d.1 - r0.1 ≤ m := by dsimp [r0]; simp; omega
      rw [dif_tB hcond]
      have hor : (d.1 - r0.1 = 0 ∨ r0.1 = k) := Or.inr (Fin.val_last k)
      rw [if_tB hor]; congr 1; apply Fin.ext; dsimp only [r0]; simp only [Fin.val_last]; omega
    · intro r _ hne
      by_cases hcond : r.1 ≤ d.1 ∧ d.1 - r.1 ≤ m
      · rw [dif_tB hcond]
        have hnot : ¬ (d.1 - r.1 = 0 ∨ r.1 = k) := by
          intro hor; rcases hor with h1 | h2
          · have := r.2; omega
          · exact hne (Fin.ext (by dsimp only [r0]; simp only [Fin.val_last]; exact h2))
        rw [if_fB hnot]
      · rw [dif_fB hcond]
    · intro h; exact absurd (Finset.mem_univ r0) h

/-- Fast coordinate evaluation of `(kronRHomSDR_le R (.poly (a' + 1)) (.poly b) hle).i 0 γ` at `u = 0`. -/
lemma kronRHomSDR_le_i_poly_poly_row0 (a' b : ℕ) (hle : (KronKind.poly (a' + 1)).grade ≤ (KronKind.poly b).grade)
    (γ : Fin (((KronKind.poly b).grade - (KronKind.poly (a' + 1)).grade).toNat + 1) → R)
    (v : Fin (b + 1)) (hv : v.1 < b - a') :
    (((kronRHomSDR_le R (.poly (a' + 1)) (.poly b) hle).i 0 (fun _ ↦ γ)).1 ⟨rfl⟩).2 0 v =
      γ ⟨v.1, by dsimp [KronKind.grade]; omega⟩ := by
  have hab : a' ≤ b := by dsimp [KronKind.grade] at hle; omega
  let u0 : (SDR.singleComplex (R := R) 0 (Fin (b - a') → R)).X 0 :=
    ((singleComplexIso 0 (finFunCongr R R (by dsimp [KronKind.grade]; omega))).e 0).symm (fun _ ↦ γ)
  have hm := mergeZeroRight_i R (diagSurjSDR R R 0 a' b hab)
    (twoTermEquivZeroSDR 0 (LinearEquiv.refl R (Fin (a' + 2) → Fin (b + 1) → R)))
    (fun _ ↦ 0) (fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, add_zero]) 0 u0
  change ((((kronRHomPolyPolyElim R a' b).e 0).symm
    ((SDR.mergeZeroRight (diagSurjSDR R R 0 a' b hab)
      (twoTermEquivZeroSDR 0 (LinearEquiv.refl R (Fin (a' + 2) → Fin (b + 1) → R)))
      (fun _ ↦ 0) (fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, add_zero])).i 0 u0)).1 ⟨rfl⟩).2 0 v = _
  rw [hm]
  have h0 : (0 : Fin (a' + 2)).1 < a' + 1 := Nat.zero_lt_succ a'
  have hvlt : v.1 < b := by omega
  change (if h1 : (0 : Fin (a' + 2)).1 < a' + 1 then
      (if h2 : v.1 < b then
        diagSurjIncl R R a' b (fun k : Fin (b - a') ↦ γ ⟨k.1, by dsimp [KronKind.grade]; omega⟩) ⟨0, h1⟩ ⟨v.1, h2⟩
      else 0) - 0
    else polyMulY R b (diagSurjIncl R R a' b (fun k : Fin (b - a') ↦ γ ⟨k.1, by dsimp [KronKind.grade]; omega⟩) ⟨a', Nat.lt_succ_self a'⟩) v - 0) = _
  rw [dif_tB h0, dif_tB hvlt, sub_zero]
  dsimp only [diagSurjIncl, LinearMap.coe_mk, AddHom.coe_mk]
  rw [dif_tB (by simp [hv])]
  congr 1

/-- Fast coordinate evaluation of `(kronRHomSDR_le R (.dual m) (.poly b) hle).i 0 γ`. -/
lemma kronRHomSDR_le_i_dual_poly (m b : ℕ) (hle : (KronKind.dual m).grade ≤ (KronKind.poly b).grade)
    (γ : Fin (((KronKind.poly b).grade - (KronKind.dual m).grade).toNat + 1) → R) :
    let M : Fin (m + 1) → Fin (b + 2) → R := diagInjIncl R R m (b + 1) (fun k ↦ γ ⟨k.1, by dsimp [KronKind.grade]; omega⟩)
    ((kronRHomSDR_le R (.dual m) (.poly b) hle).i 0 (fun _ ↦ γ)).2 ⟨rfl⟩ =
      (fun u v ↦ if v.1 < b then 0 else M u (Fin.last (b + 1)),
       fun u v ↦ -(M u v.castSucc)) := by
  intro M
  let u0 : (SDR.singleComplex (R := R) (-1 + 1) (Fin (m + (b + 1) + 1) → R)).X 0 :=
    fun _ k ↦ γ ⟨k.1, by dsimp [KronKind.grade]; omega⟩
  have hm := mergeZeroRight_i R (diagInjSDR R R (-1) m (b + 1))
    (twoTermEquivZeroSDR (-1) (LinearEquiv.refl R (Fin (m + 1) → Fin b → R)))
    (fun _ ↦ 0) (fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, add_zero]) 0 u0
  let p := (SDR.mergeZeroRight (diagInjSDR R R (-1) m (b + 1))
    (twoTermEquivZeroSDR (-1) (LinearEquiv.refl R (Fin (m + 1) → Fin b → R)))
    (fun _ ↦ 0) (fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, add_zero])).i 0 u0
  change (fun (u : Fin (m + 1)) (v : Fin (b + 1)) ↦
            if hv : v.1 < b then p.2.2 ⟨rfl⟩ u ⟨v.1, hv⟩ else p.1.2 ⟨rfl⟩ u (Fin.last (b + 1)),
          fun (u : Fin (m + 1)) (v : Fin (b + 1)) ↦
            (if h0 : 0 < v.1 then p.2.2 ⟨rfl⟩ u ⟨v.1 - 1, by omega⟩ else 0) - p.1.2 ⟨rfl⟩ u v.castSucc) = _
  have hp : p = ((diagInjSDR R R (-1) m (b + 1)).i 0 u0, 0) := hm
  rw [hp]
  refine Prod.ext (funext fun u ↦ funext fun v ↦ ?_) (funext fun u ↦ funext fun v ↦ ?_)
  · dsimp only
    by_cases hv : v.1 < b
    · rw [dif_tB hv, if_tB hv]; rfl
    · rw [dif_fB hv, if_fB hv]; rfl
  · dsimp only
    split_ifs <;> exact zero_sub _

/-- Exact split of `gOOComplex` into subcomplex `cO` and quotient `rOO`. -/
def splitGOO (i j : ℕ) :
    SDR.SplitTwist (gOOComplex R i j)
      (SDR.twoTermComplex (R := R) (1 - 0) (leftSymKronOp R 4 (.poly 3))).X
      (kronRHomComplex R (.poly 3) (.poly 3)).X :=
  SDR.splitTwist (gOOComplex R i j) _ _ (fun s ↦ LinearEquiv.refl R (GOOX R s)) (fun s cO ↦ by
    change ((gBlocksComplex R i j).d s ((0, 0), ((cO, 0), 0))).2.1.2 = 0
    rw [gBlocks_d_rOO_eq]; exact map_zero _)

def gOOSubSDR (i j : ℕ) :
    SDR ⟨_, (splitGOO R i j).dA, (splitGOO R i j).hdA⟩ (SDR.singleComplex (R := R) 1 (Fin 1 → R)) :=
  let isoA : GradedIso ⟨_, (splitGOO R i j).dA, (splitGOO R i j).hdA⟩
      (SDR.twoTermComplex (R := R) 1 ((-1 : ℤˣ) • leftSymPolyOp R R 4 3)) :=
    { e := fun s ↦ LinearEquiv.refl R _
      comm := fun s x ↦ by
        change (0, fun h ↦ (-1 : ℤˣ) • leftSymPolyOp R R 4 3 (x.1 _)) =
          ((gBlocksComplex R i j).d s ((0, 0), ((x, 0), 0))).2.1.1
        rw [gBlocks_d_cO_eq]
        refine Prod.ext (funext fun h ↦ funext fun k ↦ funext fun u ↦ ?_)
          (funext fun h ↦ funext fun k ↦ funext fun u ↦ ?_)
        · change (0 : R) = 0 - if u = k then (0 : R) else 0; simp
        · change ((-1 : ℤˣ) • leftSymPolyOp R R 4 3 (x.1 _)) k u = -(leftSymPolyOp R R 4 3 (x.1 _) k u) -
            (if hk0 : k.1 = 0 then (0 : R) else 0 - if hk4 : k.1 < 4 then (0 : R) else 0)
          simp only [Units.neg_smul, one_smul, Pi.neg_apply]; split_ifs <;> ring }
  ((SDR.ofIso isoA).trans (SDR.ofIso (twoTermSignIso 1 (leftSymPolyOp R R 4 3) (-1)))).trans
    (leftSymPolySDR R R 1 4 3 (by omega))

def gOOQuotSDR (i j : ℕ) :
    SDR ⟨_, (splitGOO R i j).dB, (splitGOO R i j).hdB⟩ (SDR.singleComplex (R := R) 0 (Fin 1 → R)) :=
  let isoB : GradedIso ⟨_, (splitGOO R i j).dB, (splitGOO R i j).hdB⟩ (kronRHomComplex R (.poly 3) (.poly 3)) :=
    { e := fun s ↦ LinearEquiv.refl R _
      comm := fun s r ↦ by
        change (kronRHomComplex R (.poly 3) (.poly 3)).d s r =
          ((gBlocksComplex R i j).d s ((0, 0), ((0, r), 0))).2.1.2
        rw [gBlocks_d_rOO_eq] }
  (SDR.ofIso isoB).trans (kronRHomSDR_le R (.poly 3) (.poly 3) le_rfl)

lemma gOO_mergedTwist_eq (i j : ℕ) :
    twistSingleMap 0 (SDR.mergedTwist (gOOSubSDR R i j) (gOOQuotSDR R i j) (splitGOO R i j).δ) = LinearMap.id := by
  apply LinearMap.ext; intro γ; funext d; fin_cases d
  change (gOOSubSDR R i j).p 1 ((splitGOO R i j).δ 0 ((gOOQuotSDR R i j).i 0 (fun _ ↦ γ))) ⟨rfl⟩ 0 = γ 0
  have hsp : ((splitGOO R i j).δ 0 ((gOOQuotSDR R i j).i 0 (fun _ ↦ γ))).1 ⟨rfl⟩ 0 0 =
      (((gOOQuotSDR R i j).i 0 (fun _ ↦ γ)).1 ⟨rfl⟩).2 0 0 := by
    change (((gBlocksComplex R i j).d 0 ((0, 0), ((0, (gOOQuotSDR R i j).i 0 (fun _ ↦ γ)), 0))).2.1.1).1 ⟨rfl⟩ 0 0 = _
    rw [gBlocks_d_cO_eq]
    change (((gOOQuotSDR R i j).i 0 (fun _ ↦ γ)).1 ⟨rfl⟩).2 0 0 - (if (0 : Fin 4) = 0 then (0 : R) else 0) = _
    simp
  have hp : (gOOSubSDR R i j).p 1 ((splitGOO R i j).δ 0 ((gOOQuotSDR R i j).i 0 (fun _ ↦ γ))) ⟨rfl⟩ 0 =
      ((splitGOO R i j).δ 0 ((gOOQuotSDR R i j).i 0 (fun _ ↦ γ))).1 ⟨rfl⟩ 0 0 := rfl
  rw [hp, hsp]
  exact kronRHomSDR_le_i_poly_poly_row0 R 2 3 le_rfl γ 0 (by decide)

/-- Merged twist of `gOOComplex` as a `LinearEquiv`. -/
def gOOTwistEquiv (i j : ℕ) : (Fin 1 → R) ≃ₗ[R] (Fin 1 → R) :=
  LinearEquiv.ofLinearMap
    (twistSingleMap 0 (SDR.mergedTwist (gOOSubSDR R i j) (gOOQuotSDR R i j) (splitGOO R i j).δ))
    LinearMap.id
    (by rw [gOO_mergedTwist_eq]; exact LinearMap.id_comp _)
    (by rw [gOO_mergedTwist_eq]; exact LinearMap.id_comp _)

/-- Contraction of `gOOComplex` to `GradedComplex.zero R`. -/
def gOOSDR (i j : ℕ) : SDR (gOOComplex R i j) (GradedComplex.zero R) :=
  let sMerge := SDR.merge (gOOSubSDR R i j) (gOOQuotSDR R i j) (splitGOO R i j).δ (splitGOO R i j).hδ
  let sTwo := ((SDR.ofIso (splitGOO R i j).iso).trans sMerge).trans
    (SDR.ofIso (twistSingleToTwoTermIso 0 _ _))
  sTwo.trans (twoTermEquivZeroSDR 0 (gOOTwistEquiv R i j))

/-- Split `gOcodComplex` into subcomplex `GOcodBot` (`rel1, hO`) and quotient `GOcodTop` (`cP, rPO`). -/
def splitGOcod (i j : ℕ) :
    SDR.SplitTwist (gOcodComplex R i j) (GOcodBotX R i) (GOcodTopX R i) :=
  SDR.splitTwist (gOcodComplex R i j) (GOcodBotX R i) (GOcodTopX R i)
    (fun s ↦ LinearEquiv.refl R (GOcodX R i s))
    (fun s bot ↦ by
      change (((gBlocksComplex R i j).d s (((bot, 0), 0), (0, 0))).1.1.2) = 0
      refine Prod.ext ?_ ?_
      · rw [gBlocks_d_cP_eq]
        refine Prod.ext (funext fun h ↦ funext fun k ↦ funext fun u ↦ ?_)
          (funext fun h ↦ funext fun k ↦ funext fun u ↦ ?_)
        · change _ • (0 : R) = 0; exact smul_zero _
        · change -(leftSymKronOp R 4 (.pPrimeKind i) 0 k u) -
            (if hk0 : k.1 = 0 then (0 : R) else 0 - if hk4 : k.1 < 4 then (0 : R) else 0) = 0
          rw [map_zero]; split_ifs <;> simp
      · rw [gBlocks_d_rPO_eq]
        change (0 - (KronKind.pPrimeKind i).deg).negOnePow • (kronRHomComplex R (.pPrimeKind i) (.poly 3)).d s 0 = 0
        rw [map_zero, smul_zero])

/-- Top quotient complex `GOcodTop = { cP, rPO }`. -/
def gOcodTopComplex (i j : ℕ) : GradedComplex R :=
  ⟨GOcodTopX R i, (splitGOcod R i j).dB, (splitGOcod R i j).hdB⟩

/-- Bottom subcomplex `GOcodBot = { rel1, hO }`. -/
def gOcodBotComplex (i j : ℕ) : GradedComplex R :=
  ⟨GOcodBotX R i, (splitGOcod R i j).dA, (splitGOcod R i j).hdA⟩

/-- Split `gOcodTopComplex` into subcomplex `cP` and quotient `rPO`. -/
def splitGOcodTop (i j : ℕ) :
    SDR.SplitTwist (gOcodTopComplex R i j)
      (SDR.twoTermComplex (R := R) (1 - (KronKind.pPrimeKind i).deg) (leftSymKronOp R 4 (.pPrimeKind i))).X
      (kronRHomComplex R (.pPrimeKind i) (.poly 3)).X :=
  SDR.splitTwist (gOcodTopComplex R i j) _ _ (fun s ↦ LinearEquiv.refl R (GOcodTopX R i s)) (fun s cP ↦ by
    change ((gBlocksComplex R i j).d s ((((0, (cP, 0)), 0), (0, 0)))).1.1.2.2 = 0
    rw [gBlocks_d_rPO_eq, map_zero, smul_zero])

def gOcodTopSubSDR (i j : ℕ) :
    SDR ⟨_, (splitGOcodTop R i j).dA, (splitGOcodTop R i j).hdA⟩
      (SDR.singleComplex (R := R) 1 (Fin (i + 2) → R)) :=
  let isoA : GradedIso ⟨_, (splitGOcodTop R i j).dA, (splitGOcodTop R i j).hdA⟩
      (SDR.twoTermComplex (R := R) (1 - (KronKind.pPrimeKind i).deg)
        ((-1 : ℤˣ) • leftSymKronOp R 4 (.pPrimeKind i))) :=
    { e := fun _ ↦ LinearEquiv.refl R _
      comm := fun s x ↦ by
        change (0, fun h ↦ (-1 : ℤˣ) • leftSymKronOp R 4 (.pPrimeKind i) (x.1 _)) =
          ((gBlocksComplex R i j).d s ((((0, (x, 0)), 0), (0, 0)))).1.1.2.1
        rw [gBlocks_d_cP_eq]
        refine Prod.ext (funext fun h ↦ funext fun k ↦ funext fun u ↦ ?_)
          (funext fun h ↦ funext fun k ↦ funext fun u ↦ ?_)
        · change (0 : R) = _ • (0 : R); exact (smul_zero _).symm
        · change ((-1 : ℤˣ) • leftSymKronOp R 4 (.pPrimeKind i) (x.1 _)) k u =
            -(leftSymKronOp R 4 (.pPrimeKind i) (x.1 _) k u) -
            (if hk0 : k.1 = 0 then (0 : R) else 0 - if hk4 : k.1 < 4 then (0 : R) else 0)
          simp only [Units.neg_smul, one_smul, Pi.neg_apply]; split_ifs <;> ring }
  let sA1 : SDR (SDR.twoTermComplex (R := R) (1 - (KronKind.pPrimeKind i).deg) (leftSymKronOp R 4 (.pPrimeKind i)))
      (SDR.singleComplex (R := R) 1 (Fin (i + 2) → R)) :=
    match i with
    | 0 => (leftSymPolySDR R R 1 4 2 (by omega)).trans (SDR.ofIso (singleComplexIso 1 (finFunCongr R R rfl)))
    | 1 => (leftSymPolySDR R R 1 4 1 (by omega)).trans (SDR.ofIso (singleComplexIso 1 (finFunCongr R R rfl)))
    | 2 => (leftSymPolySDR R R 1 4 0 (by omega)).trans (SDR.ofIso (singleComplexIso 1 (finFunCongr R R rfl)))
    | m + 3 =>
      let isoCast : GradedIso (SDR.singleComplex (R := R) (0 + 1) (Fin (4 + m + 1) → R))
          (SDR.singleComplex (R := R) 1 (Fin (m + 3 + 2) → R)) :=
        { e := fun _ ↦
            { toFun := fun f h ↦ finFunCongr R R (by omega) (f ⟨by have := h.down; omega⟩)
              invFun := fun g h ↦ (finFunCongr R R (by omega)).symm (g ⟨by have := h.down; omega⟩)
              left_inv := fun _ ↦ funext fun _ ↦ (finFunCongr R R (by omega)).symm_apply_apply _
              right_inv := fun _ ↦ funext fun _ ↦ (finFunCongr R R (by omega)).apply_symm_apply _
              map_add' := fun _ _ ↦ funext fun _ ↦ rfl
              map_smul' := fun _ _ ↦ funext fun _ ↦ rfl }
          comm := fun _ _ ↦ funext fun _ ↦ (map_zero (finFunCongr R R (by omega : 4 + m + 1 = m + 3 + 2))).symm }
      (leftSymDualSDR R R 0 4 m).trans (SDR.ofIso isoCast)
  ((SDR.ofIso isoA).trans
    (SDR.ofIso (twoTermSignIso _ (leftSymKronOp R 4 (.pPrimeKind i)) (-1)))).trans sA1

def gOcodTopQuotSDR (i j : ℕ) :
    SDR ⟨_, (splitGOcodTop R i j).dB, (splitGOcodTop R i j).hdB⟩
      (SDR.singleComplex (R := R) 0 (Fin (i + 2) → R)) :=
  let εB : ℤˣ := (0 - (KronKind.pPrimeKind i).deg).negOnePow
  let isoB : GradedIso ⟨_, (splitGOcodTop R i j).dB, (splitGOcodTop R i j).hdB⟩
      (SDR.twoTermComplex (R := R) ((KronKind.poly 3).deg - (KronKind.pPrimeKind i).deg)
        (εB • kronRHomOp R (.pPrimeKind i) (.poly 3))) :=
    { e := fun _ ↦ LinearEquiv.refl R _
      comm := fun s r ↦ by
        change (0, fun h ↦ εB • kronRHomOp R (.pPrimeKind i) (.poly 3) (r.1 _)) =
          ((gBlocksComplex R i j).d s ((((0, (0, r)), 0), (0, 0)))).1.1.2.2
        rw [gBlocks_d_rPO_eq]
        refine Prod.ext (funext fun _ ↦ (smul_zero _).symm) (funext fun _ ↦ rfl) }
  (((SDR.ofIso isoB).trans
    (SDR.ofIso (twoTermSignIso _ (kronRHomOp R (.pPrimeKind i) (.poly 3)) εB))).trans
    (kronRHomSDR_le R (.pPrimeKind i) (.poly 3) (by rw [KronKind.grade_pPrimeKind]; dsimp [KronKind.grade]; omega))).trans
    (SDR.ofIso (singleComplexIso 0 (finFunCongr R R (by rw [KronKind.grade_pPrimeKind]; dsimp [KronKind.grade]; omega))))

lemma gOcodTop_mergedTwist_eq (i j : ℕ) :
    twistSingleMap 0 (SDR.mergedTwist (gOcodTopSubSDR R i j) (gOcodTopQuotSDR R i j) (splitGOcodTop R i j).δ) =
      (if i < 3 then LinearEquiv.refl R (Fin (i + 2) → R) else LinearEquiv.neg R).toLinearMap := by
  apply LinearMap.ext; intro γ; funext d
  have hδ : ∀ (r : (kronRHomComplex R (.pPrimeKind i) (.poly 3)).X 0),
      (splitGOcodTop R i j).δ 0 r = ((gBlocksComplex R i j).d 0 ((((0, (0, r)), 0), (0, 0)))).1.1.2.1 :=
    fun _ ↦ rfl
  change (gOcodTopSubSDR R i j).p 1 ((splitGOcodTop R i j).δ 0 ((gOcodTopQuotSDR R i j).i 0 (fun _ ↦ γ))) ⟨rfl⟩ d = _
  rw [hδ]
  rcases i with _ | _ | _ | m
  · have hsp : (((gBlocksComplex R 0 j).d 0 ((((0, (0, (gOcodTopQuotSDR R 0 j).i 0 (fun _ ↦ γ))), 0), (0, 0)))).1.1.2.1).1 ⟨rfl⟩ ⟨d.1, by omega⟩ 0 =
        (((gOcodTopQuotSDR R 0 j).i 0 (fun _ ↦ γ)).1 ⟨rfl⟩).2 0 ⟨d.1, by dsimp [KronKind.dimSrc]; omega⟩ := by
      rw [gBlocks_d_cP_eq]; simp [KronKind.pPrimeKind, KronKind.deg]
    have hp : (gOcodTopSubSDR R 0 j).p 1 (((gBlocksComplex R 0 j).d 0 ((((0, (0, (gOcodTopQuotSDR R 0 j).i 0 (fun _ ↦ γ))), 0), (0, 0)))).1.1.2.1) ⟨rfl⟩ d =
        (((gBlocksComplex R 0 j).d 0 ((((0, (0, (gOcodTopQuotSDR R 0 j).i 0 (fun _ ↦ γ))), 0), (0, 0)))).1.1.2.1).1 ⟨rfl⟩ ⟨d.1, by omega⟩ 0 := rfl
    rw [hp, hsp]
    exact kronRHomSDR_le_i_poly_poly_row0 R 1 3 (by dsimp [KronKind.grade]; omega)
      (fun k ↦ γ ⟨k.1, by dsimp [KronKind.grade] at *; omega⟩) ⟨d.1, by dsimp [KronKind.dimSrc]; omega⟩ (by dsimp; omega)
  · have hsp : (((gBlocksComplex R 1 j).d 0 ((((0, (0, (gOcodTopQuotSDR R 1 j).i 0 (fun _ ↦ γ))), 0), (0, 0)))).1.1.2.1).1 ⟨rfl⟩ ⟨d.1, by omega⟩ 0 =
        (((gOcodTopQuotSDR R 1 j).i 0 (fun _ ↦ γ)).1 ⟨rfl⟩).2 0 ⟨d.1, by dsimp [KronKind.dimSrc]; omega⟩ := by
      rw [gBlocks_d_cP_eq]; simp [KronKind.pPrimeKind, KronKind.deg]
    have hp : (gOcodTopSubSDR R 1 j).p 1 (((gBlocksComplex R 1 j).d 0 ((((0, (0, (gOcodTopQuotSDR R 1 j).i 0 (fun _ ↦ γ))), 0), (0, 0)))).1.1.2.1) ⟨rfl⟩ d =
        (((gBlocksComplex R 1 j).d 0 ((((0, (0, (gOcodTopQuotSDR R 1 j).i 0 (fun _ ↦ γ))), 0), (0, 0)))).1.1.2.1).1 ⟨rfl⟩ ⟨d.1, by omega⟩ 0 := rfl
    rw [hp, hsp]
    exact kronRHomSDR_le_i_poly_poly_row0 R 0 3 (by dsimp [KronKind.grade]; omega)
      (fun k ↦ γ ⟨k.1, by dsimp [KronKind.grade] at *; omega⟩) ⟨d.1, by dsimp [KronKind.dimSrc]; omega⟩ (by dsimp; omega)
  · have hsp : (((gBlocksComplex R 2 j).d 0 ((((0, (0, (gOcodTopQuotSDR R 2 j).i 0 (fun _ ↦ γ))), 0), (0, 0)))).1.1.2.1).1 ⟨rfl⟩ ⟨d.1, by omega⟩ 0 =
        (((gOcodTopQuotSDR R 2 j).i 0 (fun _ ↦ γ)).1 ⟨rfl⟩).2 0 ⟨d.1, by dsimp [KronKind.dimSrc]; omega⟩ := by
      rw [gBlocks_d_cP_eq]; simp [KronKind.pPrimeKind, KronKind.deg]
    have hp : (gOcodTopSubSDR R 2 j).p 1 (((gBlocksComplex R 2 j).d 0 ((((0, (0, (gOcodTopQuotSDR R 2 j).i 0 (fun _ ↦ γ))), 0), (0, 0)))).1.1.2.1) ⟨rfl⟩ d =
        (((gBlocksComplex R 2 j).d 0 ((((0, (0, (gOcodTopQuotSDR R 2 j).i 0 (fun _ ↦ γ))), 0), (0, 0)))).1.1.2.1).1 ⟨rfl⟩ ⟨d.1, by omega⟩ 0 := rfl
    rw [hp, hsp]
    rfl
  · let M : Fin (m + 1) → Fin 5 → R := diagInjIncl R R m 4 (fun k ↦ γ ⟨k.1, by omega⟩)
    have hBval : ((gOcodTopQuotSDR R (m + 3) j).i 0 (fun _ ↦ γ)).2 ⟨rfl⟩ =
        (fun u v ↦ if v.1 < 3 then 0 else -(M u (Fin.last 4)),
         fun u v ↦ M u v.castSucc) := by
      have hraw := kronRHomSDR_le_i_dual_poly R m 3 (by dsimp [KronKind.grade]; omega)
        (fun k ↦ γ ⟨k.1, by dsimp [KronKind.grade] at *; omega⟩)
      change (-1 : ℤˣ) • ((kronRHomSDR_le R (.dual m) (.poly 3) (by dsimp [KronKind.grade]; omega)).i 0
        (fun _ k ↦ γ ⟨k.1, by dsimp [KronKind.grade] at *; omega⟩)).2 ⟨rfl⟩ = _
      rw [hraw]
      refine Prod.ext (funext fun u ↦ funext fun v ↦ ?_) (funext fun u ↦ funext fun v ↦ ?_)
      · change ((-1 : ℤˣ) • (if v.1 < 3 then (0 : R) else M u (Fin.last 4))) = _
        simp only [Units.neg_smul, one_smul]; split_ifs <;> simp
      · change ((-1 : ℤˣ) • (-(M u v.castSucc))) = _
        simp only [Units.neg_smul, one_smul, neg_neg]
    have hsp : (((gBlocksComplex R (m + 3) j).d 0 ((((0, (0, (gOcodTopQuotSDR R (m + 3) j).i 0 (fun _ ↦ γ))), 0), (0, 0)))).1.1.2.1).2 ⟨rfl⟩ =
        fun k u ↦ if k.1 = 0 then -(M u 0) else M u k := by
      funext k u
      rw [gBlocks_d_cP_eq]
      change -(leftSymKronOp R 4 (.pPrimeKind (m + 3)) 0 k u) - _ = _
      rw [map_zero, Pi.zero_apply, Pi.zero_apply, neg_zero, zero_sub, hBval]
      fin_cases k <;> simp [Fin.last] <;> rfl
    have hneg : negateIdx0 R 4 (Fin (m + 1) → R)
        ((-1 : ℤˣ) • (((gBlocksComplex R (m + 3) j).d 0 ((((0, (0, (gOcodTopQuotSDR R (m + 3) j).i 0 (fun _ ↦ γ))), 0), (0, 0)))).1.1.2.1).2 ⟨rfl⟩) =
        -(fun k u ↦ M u k) := by
      rw [hsp]
      funext k u
      dsimp only [negateIdx0, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        Pi.smul_apply, Units.neg_smul, one_smul, Pi.neg_apply]
      fin_cases k <;> simp
    have hp : (gOcodTopSubSDR R (m + 3) j).p 1 (((gBlocksComplex R (m + 3) j).d 0 ((((0, (0, (gOcodTopQuotSDR R (m + 3) j).i 0 (fun _ ↦ γ))), 0), (0, 0)))).1.1.2.1) ⟨rfl⟩ d =
        diagInjProj R R 4 m (negateIdx0 R 4 (Fin (m + 1) → R)
          ((-1 : ℤˣ) • (((gBlocksComplex R (m + 3) j).d 0 ((((0, (0, (gOcodTopQuotSDR R (m + 3) j).i 0 (fun _ ↦ γ))), 0), (0, 0)))).1.1.2.1).2 ⟨rfl⟩)) ⟨d.1, by omega⟩ := rfl
    rw [hp, hneg, map_neg, Pi.neg_apply, diagInjProj_transpose_diagInjIncl R 4 m]
    have hnlt : ¬ (m + 3 < 3) := by omega
    simp [hnlt]

/-- Merged twist of `gOcodTopComplex` as a `LinearEquiv`. -/
def gOcodTopTwistEquiv (i j : ℕ) : (Fin (i + 2) → R) ≃ₗ[R] (Fin (i + 2) → R) :=
  let eTw : (Fin (i + 2) → R) ≃ₗ[R] (Fin (i + 2) → R) :=
    if i < 3 then LinearEquiv.refl R _ else LinearEquiv.neg R
  LinearEquiv.ofLinearMap
    (twistSingleMap 0 (SDR.mergedTwist (gOcodTopSubSDR R i j) (gOcodTopQuotSDR R i j) (splitGOcodTop R i j).δ))
    eTw.symm.toLinearMap
    (by rw [gOcodTop_mergedTwist_eq]; exact LinearMap.ext fun x ↦ eTw.apply_symm_apply x)
    (by rw [gOcodTop_mergedTwist_eq]; exact LinearMap.ext fun x ↦ eTw.symm_apply_apply x)

/-- Contraction of `gOcodTopComplex` to `GradedComplex.zero R`. -/
def gOcodTopSDR (i j : ℕ) : SDR (gOcodTopComplex R i j) (GradedComplex.zero R) :=
  let sMerge := SDR.merge (gOcodTopSubSDR R i j) (gOcodTopQuotSDR R i j) (splitGOcodTop R i j).δ (splitGOcodTop R i j).hδ
  let sTwo := ((SDR.ofIso (splitGOcodTop R i j).iso).trans sMerge).trans
    (SDR.ofIso (twistSingleToTwoTermIso 0 _ _))
  sTwo.trans (twoTermEquivZeroSDR 0 (gOcodTopTwistEquiv R i j))

/-- Split `gOcodBotComplex` into subcomplex `rel1` and quotient `hO`. -/
def splitGOcodBot (i j : ℕ) :
    SDR.SplitTwist (gOcodBotComplex R i j)
      (SDR.twoTermComplex (R := R) (2 - (KronKind.pKind i).deg) (leftSymKronOp R 3 (.pKind i))).X
      (SDR.twoTermComplex (R := R) (1 + 0 - (KronKind.pKind i).deg) (kronBilinOp R (.pKind i) (.poly 3))).X :=
  SDR.splitTwist (gOcodBotComplex R i j) _ _ (fun s ↦ LinearEquiv.refl R (GOcodBotX R i s)) (fun s rel1 ↦ by
    change ((gBlocksComplex R i j).d s (((((rel1, 0), 0), 0), (0, 0)))).1.1.1.2 = 0
    rw [gBlocks_d_hO_eq]
    refine Prod.ext (funext fun h ↦ funext fun u ↦ funext fun v ↦ ?_)
      (funext fun h ↦ funext fun u ↦ funext fun v ↦ ?_)
    · change -(0 - (KronKind.pKind i).deg).negOnePow • hO1FromRPO R i 0 h u v = 0
      rw [hO1FromRPO_zero, smul_zero]
    · change -(kronBilinOp R (.pKind i) (.poly 3) 0 u v) - hO0FromRPO R i 0 h u v = 0
      rw [hO0FromRPO_zero, map_zero, Pi.zero_apply, Pi.zero_apply, neg_zero, sub_self])

def gOcodBotSubSDR (i j : ℕ) :
    SDR ⟨_, (splitGOcodBot R i j).dA, (splitGOcodBot R i j).hdA⟩
      (SDR.singleComplex (R := R) 2 (Fin (i + 2) → R)) :=
  let isoA : GradedIso ⟨_, (splitGOcodBot R i j).dA, (splitGOcodBot R i j).hdA⟩
      (SDR.twoTermComplex (R := R) (2 - (KronKind.pKind i).deg) (leftSymKronOp R 3 (.pKind i))) :=
    { e := fun _ ↦ LinearEquiv.refl R _
      comm := fun s x ↦ by
        change (0, fun h k u ↦ leftSymKronOp R 3 (.pKind i) (x.1 _) k u) =
          ((gBlocksComplex R i j).d s (((((x, 0), 0), 0), (0, 0)))).1.1.1.1
        rw [gBlocks_d_rel1_eq]
        refine Prod.ext (funext fun h ↦ funext fun k ↦ funext fun u ↦ ?_)
          (funext fun h ↦ funext fun k ↦ funext fun u ↦ ?_)
        · change (0 : R) = -(0 : R) - rel1FromTop R i 0 0 h k u
          rw [rel1FromTop_zero]; simp
        · change leftSymKronOp R 3 (.pKind i) (x.1 _) k u =
            leftSymKronOp R 3 (.pKind i) (x.1 _) k u - ((if k.1 = 0 then (0 : R) else -(0 : R)) + rel1SFromCP R i 0 h k u)
          rw [rel1SFromCP_zero]; split_ifs <;> ring }
  let sA1 : SDR (SDR.twoTermComplex (R := R) (2 - (KronKind.pKind i).deg) (leftSymKronOp R 3 (.pKind i)))
      (SDR.singleComplex (R := R) 2 (Fin (i + 2) → R)) :=
    match i with
    | 0 => (leftSymPolySDR R R 2 3 1 (by omega)).trans (SDR.ofIso (singleComplexIso 2 (finFunCongr R R rfl)))
    | 1 => (leftSymPolySDR R R 2 3 0 (by omega)).trans (SDR.ofIso (singleComplexIso 2 (finFunCongr R R rfl)))
    | m + 2 =>
      let isoCast : GradedIso (SDR.singleComplex (R := R) (1 + 1) (Fin (3 + m + 1) → R))
          (SDR.singleComplex (R := R) 2 (Fin (m + 2 + 2) → R)) :=
        { e := fun _ ↦
            { toFun := fun f h ↦ finFunCongr R R (by omega) (f ⟨by have := h.down; omega⟩)
              invFun := fun g h ↦ (finFunCongr R R (by omega)).symm (g ⟨by have := h.down; omega⟩)
              left_inv := fun _ ↦ funext fun _ ↦ (finFunCongr R R (by omega)).symm_apply_apply _
              right_inv := fun _ ↦ funext fun _ ↦ (finFunCongr R R (by omega)).apply_symm_apply _
              map_add' := fun _ _ ↦ funext fun _ ↦ rfl
              map_smul' := fun _ _ ↦ funext fun _ ↦ rfl }
          comm := fun _ _ ↦ funext fun _ ↦ (map_zero (finFunCongr R R (by omega : 3 + m + 1 = m + 2 + 2))).symm }
      (leftSymDualSDR R R 1 3 m).trans (SDR.ofIso isoCast)
  (SDR.ofIso isoA).trans sA1

def gOcodBotQuotSDR (i j : ℕ) :
    SDR ⟨_, (splitGOcodBot R i j).dB, (splitGOcodBot R i j).hdB⟩
      (SDR.singleComplex (R := R) 1 (Fin (i + 2) → R)) :=
  let isoB : GradedIso ⟨_, (splitGOcodBot R i j).dB, (splitGOcodBot R i j).hdB⟩
      (SDR.twoTermComplex (R := R) (1 + 0 - (KronKind.pKind i).deg)
        ((-1 : ℤˣ) • kronBilinOp R (.pKind i) (.poly 3))) :=
    { e := fun _ ↦ LinearEquiv.refl R _
      comm := fun s y ↦ by
        change (0, fun h ↦ (-1 : ℤˣ) • kronBilinOp R (.pKind i) (.poly 3) (y.1 _)) =
          ((gBlocksComplex R i j).d s (((((0, y), 0), 0), (0, 0)))).1.1.1.2
        rw [gBlocks_d_hO_eq]
        refine Prod.ext (funext fun h ↦ funext fun u ↦ funext fun v ↦ ?_)
          (funext fun h ↦ funext fun u ↦ funext fun v ↦ ?_)
        · change (0 : R) = -(0 - (KronKind.pKind i).deg).negOnePow • hO1FromRPO R i 0 h u v
          rw [hO1FromRPO_zero, smul_zero]
        · change ((-1 : ℤˣ) • kronBilinOp R (.pKind i) (.poly 3) (y.1 _)) u v =
            -(kronBilinOp R (.pKind i) (.poly 3) (y.1 _) u v) - hO0FromRPO R i 0 h u v
          rw [hO0FromRPO_zero, sub_zero]
          simp only [Units.neg_smul, one_smul, Pi.neg_apply] }
  (((SDR.ofIso isoB).trans
    (SDR.ofIso (twoTermSignIso _ (kronBilinOp R (.pKind i) (.poly 3)) (-1)))).trans
    (kronBilinSDR_le R 1 (.pKind i) (.poly 3) (by rw [KronKind.grade_pKind]; dsimp [KronKind.grade]; omega))).trans
    (SDR.ofIso (singleComplexIso 1 (finFunCongr R R (by rw [KronKind.grade_pKind]; dsimp [KronKind.grade]; omega))))

lemma gOcodBot_mergedTwist_eq (i j : ℕ) :
    twistSingleMap 1 (SDR.mergedTwist (gOcodBotSubSDR R i j) (gOcodBotQuotSDR R i j) (splitGOcodBot R i j).δ) =
      (LinearEquiv.neg R (M := Fin (i + 2) → R)).toLinearMap := by
  apply LinearMap.ext; intro γ; funext d
  let sA := gOcodBotSubSDR R i j
  let sB := gOcodBotQuotSDR R i j
  let sp := splitGOcodBot R i j
  change sA.p 2 (sp.δ 1 (sB.i 1 (fun _ ↦ γ))) ⟨rfl⟩ d = -(γ d)
  rcases i with _ | _ | m
  · have hsp : (sp.δ 1 (sB.i 1 (fun _ ↦ γ))).1 ⟨rfl⟩ ⟨d.1, by omega⟩ 0 =
        -((sB.i 1 (fun _ ↦ γ)).1 ⟨rfl⟩ 0 ⟨d.1, by dsimp [KronKind.dimTgt]; omega⟩) := by
      change (((gBlocksComplex R 0 j).d 1 (((((0, sB.i 1 (fun _ ↦ γ)), 0), 0), (0, 0)))).1.1.1.1).1 ⟨rfl⟩ ⟨d.1, by omega⟩ 0 = _
      rw [gBlocks_d_rel1_eq]; change -((sB.i 1 (fun _ ↦ γ)).1 ⟨rfl⟩ 0 _) - rel1FromTop R 0 0 0 _ _ _ = _
      rw [rel1FromTop_zero, sub_zero]
    have hp : sA.p 2 (sp.δ 1 (sB.i 1 (fun _ ↦ γ))) ⟨rfl⟩ d =
        (sp.δ 1 (sB.i 1 (fun _ ↦ γ))).1 ⟨rfl⟩ ⟨d.1, by omega⟩ 0 := rfl
    rw [hp, hsp]
    change -(diagSurjIncl R R 1 3 (fun k ↦ γ ⟨k.1, by omega⟩) 0 ⟨d.1, by omega⟩) = -(γ d)
    dsimp only [diagSurjIncl, LinearMap.coe_mk, AddHom.coe_mk]
    rw [dif_tB (by simp [d.2])]; congr 2
  · have hsp : (sp.δ 1 (sB.i 1 (fun _ ↦ γ))).1 ⟨rfl⟩ ⟨d.1, by omega⟩ 0 =
        -((sB.i 1 (fun _ ↦ γ)).1 ⟨rfl⟩ 0 ⟨d.1, by dsimp [KronKind.dimTgt]; omega⟩) := by
      change (((gBlocksComplex R 1 j).d 1 (((((0, sB.i 1 (fun _ ↦ γ)), 0), 0), (0, 0)))).1.1.1.1).1 ⟨rfl⟩ ⟨d.1, by omega⟩ 0 = _
      rw [gBlocks_d_rel1_eq]; change -((sB.i 1 (fun _ ↦ γ)).1 ⟨rfl⟩ 0 _) - rel1FromTop R 1 0 0 _ _ _ = _
      rw [rel1FromTop_zero, sub_zero]
    have hp : sA.p 2 (sp.δ 1 (sB.i 1 (fun _ ↦ γ))) ⟨rfl⟩ d =
        (sp.δ 1 (sB.i 1 (fun _ ↦ γ))).1 ⟨rfl⟩ ⟨d.1, by omega⟩ 0 := rfl
    rw [hp, hsp]
    change -(diagSurjIncl R R 0 3 (fun k ↦ γ ⟨k.1, by omega⟩) 0 ⟨d.1, by omega⟩) = -(γ d)
    dsimp only [diagSurjIncl, LinearMap.coe_mk, AddHom.coe_mk]
    rw [dif_tB (by simp [d.2])]; congr 2
  · let M : Fin (m + 1) → Fin 4 → R := diagInjIncl R R m 3 (fun k ↦ γ ⟨k.1, by omega⟩)
    have hBval : (sB.i 1 (fun _ ↦ γ)).2 ⟨rfl⟩ = fun u k ↦ -(M u k) := by
      funext u k; change ((-1 : ℤˣ) • M) u k = -(M u k); simp
    have hsp : (sp.δ 1 (sB.i 1 (fun _ ↦ γ))).2 ⟨rfl⟩ =
        fun k u ↦ if k.1 = 0 then M u 0 else -(M u k) := by
      funext k u
      change (((gBlocksComplex R (m + 2) j).d 1 (((((0, sB.i 1 (fun _ ↦ γ)), 0), 0), (0, 0)))).1.1.1.1).2 ⟨rfl⟩ k u = _
      rw [gBlocks_d_rel1_eq]
      change leftSymKronOp R 3 (.pKind (m + 2)) 0 k u -
        ((if k.1 = 0 then (sB.i 1 (fun _ ↦ γ)).2 ⟨rfl⟩ u 0 else -((sB.i 1 (fun _ ↦ γ)).2 ⟨rfl⟩ u k)) +
          rel1SFromCP R (m + 2) 0 ⟨rfl⟩ k u) = _
      rw [map_zero, Pi.zero_apply, Pi.zero_apply, zero_sub, rel1SFromCP_zero, add_zero, hBval]
      split_ifs <;> ring
    have hneg : negateIdx0 R 3 (Fin (m + 1) → R) ((sp.δ 1 (sB.i 1 (fun _ ↦ γ))).2 ⟨rfl⟩) =
        -(fun k u ↦ M u k) := by
      rw [hsp]; funext k u
      dsimp only [negateIdx0, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Pi.neg_apply]
      fin_cases k <;> simp
    have hp : sA.p 2 (sp.δ 1 (sB.i 1 (fun _ ↦ γ))) ⟨rfl⟩ d =
        diagInjProj R R 3 m (negateIdx0 R 3 (Fin (m + 1) → R)
          ((sp.δ 1 (sB.i 1 (fun _ ↦ γ))).2 ⟨rfl⟩)) ⟨d.1, by omega⟩ := rfl
    rw [hp, hneg, map_neg, Pi.neg_apply, diagInjProj_transpose_diagInjIncl R 3 m]

/-- Merged twist of `gOcodBotComplex` as a `LinearEquiv`. -/
def gOcodBotTwistEquiv (i j : ℕ) : (Fin (i + 2) → R) ≃ₗ[R] (Fin (i + 2) → R) :=
  LinearEquiv.ofLinearMap
    (twistSingleMap 1 (SDR.mergedTwist (gOcodBotSubSDR R i j) (gOcodBotQuotSDR R i j) (splitGOcodBot R i j).δ))
    (LinearEquiv.neg R (M := Fin (i + 2) → R)).toLinearMap
    (by rw [gOcodBot_mergedTwist_eq]; exact LinearMap.ext fun x ↦ neg_neg x)
    (by rw [gOcodBot_mergedTwist_eq]; exact LinearMap.ext fun x ↦ neg_neg x)

/-- Contraction of `gOcodBotComplex` to `GradedComplex.zero R`. -/
def gOcodBotSDR (i j : ℕ) : SDR (gOcodBotComplex R i j) (GradedComplex.zero R) :=
  let sMerge := SDR.merge (gOcodBotSubSDR R i j) (gOcodBotQuotSDR R i j) (splitGOcodBot R i j).δ (splitGOcodBot R i j).hδ
  let sTwo := ((SDR.ofIso (splitGOcodBot R i j).iso).trans sMerge).trans
    (SDR.ofIso (twistSingleToTwoTermIso 1 _ _))
  sTwo.trans (twoTermEquivZeroSDR 1 (gOcodBotTwistEquiv R i j))

/-- Full contraction of `gOcodComplex` to `GradedComplex.zero R`. -/
def gOcodSDR (i j : ℕ) : SDR (gOcodComplex R i j) (GradedComplex.zero R) :=
  (SDR.ofIso (splitGOcod R i j).iso).trans
    (SDR.mergeZeroLeft (gOcodBotSDR R i j) (gOcodTopSDR R i j) (splitGOcod R i j).δ (splitGOcod R i j).hδ)

end GOOAndGOcodContract

/-! ## Section 4: Contraction of `gOdomComplex` (`gOdomSDR`) and explicit `h 2` on `rel2_O` -/

section GOdomContract

/-- Involution `γ ↦ fun d ↦ -(γ d.rev)` on `Fin j → R`. -/
def negRevEquiv (j : ℕ) : (Fin j → R) ≃ₗ[R] (Fin j → R) where
  toFun γ d := -(γ d.rev)
  invFun γ d := -(γ d.rev)
  left_inv γ := funext fun d ↦ by simp [Fin.rev_rev]
  right_inv γ := funext fun d ↦ by simp [Fin.rev_rev]
  map_add' _ _ := funext fun _ ↦ neg_add _ _
  map_smul' c γ := funext fun d ↦ by
    change -(c • γ d.rev) = c • (-(γ d.rev))
    rw [smul_neg]

/-- Contraction of `twoTermComplex 1 (-leftSymPolyOp 3 3)` (`aO` or `bO`) to `GradedComplex.zero R`. -/
def gOdomAOZeroSDR :
    SDR (SDR.twoTermComplex (R := R) 1 ((-1 : ℤˣ) • leftSymPolyOp R R 3 3)) (GradedComplex.zero R) :=
  ((SDR.ofIso (twoTermSignIso 1 (leftSymPolyOp R R 3 3) (-1))).trans
    (leftSymPolySDR R R 1 3 3 le_rfl)).trans (singleFin0ZeroSDR 1 R)

/-- Explicit evaluation of `(gOdomAOZeroSDR R).h 2 (0, w)` at row `u = 0`. -/
lemma gOdomAOZeroSDR_h2_u0 (w : Fin 4 → Fin 3 → R) (k : Fin 3) :
    ((gOdomAOZeroSDR R).h 2 (0, fun _ ↦ w)).1 ⟨rfl⟩ k 0 =
      match k with
      | ⟨0, _⟩ => -(w 1 0 + w 2 1 + w 3 2)
      | ⟨1, _⟩ => -(w 2 0 + w 3 1)
      | ⟨2, _⟩ => -(w 3 0) := by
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
  have hstep3 : ((gOdomAOZeroSDR R).h 2 x).1 ⟨rfl⟩ k 0 =
      diagSurjSec R R 3 3 le_rfl (fun j (r : Fin 4) ↦ if r = 0 then w 0 j else -(w r j)) 0 k := by
    rw [h1, h2, h3, hstep1, hstep2]
    rfl
  change ((gOdomAOZeroSDR R).h 2 x).1 ⟨rfl⟩ k 0 = _
  rw [hstep3]
  dsimp only [diagSurjSec, LinearMap.coe_mk, AddHom.coe_mk]
  fin_cases k
  · simp [Fin.sum_univ_three]
  · simp [Fin.sum_univ_two]
  · simp

/-- Direct-sum contraction of `aO × bO` to `GradedComplex.zero R`. -/
def gOdomABZeroSDR :
    SDR ((SDR.twoTermComplex (R := R) 1 ((-1 : ℤˣ) • leftSymPolyOp R R 3 3)).prod
          (SDR.twoTermComplex (R := R) 1 ((-1 : ℤˣ) • leftSymPolyOp R R 3 3)))
      (GradedComplex.zero R) :=
  let isoZero : GradedIso ((GradedComplex.zero R).prod (GradedComplex.zero R)) (GradedComplex.zero R) :=
    { e := fun _ ↦
        { toFun := fun _ ↦ PUnit.unit
          invFun := fun _ ↦ (PUnit.unit, PUnit.unit)
          left_inv := fun ⟨PUnit.unit, PUnit.unit⟩ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      comm := fun _ _ ↦ rfl }
  ((gOdomAOZeroSDR R).prod (gOdomAOZeroSDR R)).trans (SDR.ofIso isoZero)

/-- Split `gOdomComplex` into subcomplex `GOdomSub = { rel2O, (aO, bO) }` and quotient `rOP`. -/
def splitGOdom (i j : ℕ) :
    SDR.SplitTwist (gOdomComplex R i j)
      (fun s ↦ (SDR.twoTermComplex (R := R) (2 + 0 - 0) (kronBilinOp R (.poly 3) (.poly (j + 3)))).X s ×
        ((SDR.twoTermComplex (R := R) (1 - 0) (leftSymKronOp R 3 (.poly 3))).X s ×
         (SDR.twoTermComplex (R := R) (1 - 0) (leftSymKronOp R 3 (.poly 3))).X s))
      (kronRHomComplex R (.poly 3) (.pPrimeKind j)).X :=
  SDR.splitTwist (gOdomComplex R i j) _ _ (fun s ↦ LinearEquiv.refl R (GOdomX R j s)) (fun s sub ↦ by
    change ((gBlocksComplex R i j).d s ((0, (sub, 0)), (0, 0))).1.2.2 = 0
    rw [gBlocks_d_rOP_eq, map_zero, smul_zero])

/-- Subcomplex `GOdomSub = { rel2O, (aO, bO) }`. -/
abbrev gOdomSubComplex (i j : ℕ) : GradedComplex R :=
  ⟨_, (splitGOdom R i j).dA, (splitGOdom R i j).hdA⟩

/-- Quotient `rOP` of `gOdomComplex`. -/
abbrev gOdomROPComplex (i j : ℕ) : GradedComplex R :=
  ⟨_, (splitGOdom R i j).dB, (splitGOdom R i j).hdB⟩

/-- Split `gOdomSubComplex` into subcomplex `rel2O` and quotient `aO × bO`. -/
def splitGOdomSub (i j : ℕ) :
    SDR.SplitTwist (gOdomSubComplex R i j)
      (SDR.twoTermComplex (R := R) (2 + 0 - 0) (kronBilinOp R (.poly 3) (.poly (j + 3)))).X
      (fun s ↦ (SDR.twoTermComplex (R := R) (1 - 0) (leftSymKronOp R 3 (.poly 3))).X s ×
        (SDR.twoTermComplex (R := R) (1 - 0) (leftSymKronOp R 3 (.poly 3))).X s) :=
  SDR.splitTwist (gOdomSubComplex R i j) _ _ (fun s ↦ LinearEquiv.refl R ((gOdomSubComplex R i j).X s)) (fun s r2 ↦ by
    change ((gBlocksComplex R i j).d s ((0, ((r2, 0), 0)), (0, 0))).1.2.1.2 = 0
    rw [gBlocks_d_aO_bO_eq]
    refine Prod.ext
      (Prod.ext (funext fun h ↦ funext fun k ↦ funext fun u ↦ aOFromROP_zero R j h k u)
                (funext fun h ↦ funext fun k ↦ funext fun u ↦ by
                  change -(leftSymKronOp R 3 (.poly 3) 0 k u) - aROFromROP R j 0 h k u = 0
                  rw [aROFromROP_zero, map_zero, Pi.zero_apply, Pi.zero_apply, neg_zero, sub_self]))
      (Prod.ext (funext fun h ↦ funext fun k ↦ funext fun u ↦ bOFromROP_zero R j h k u)
                (funext fun h ↦ funext fun k ↦ funext fun u ↦ by
                  change -(leftSymKronOp R 3 (.poly 3) 0 k u) - bROFromROP R j 0 h k u = 0
                  rw [bROFromROP_zero, map_zero, Pi.zero_apply, Pi.zero_apply, neg_zero, sub_self])))

lemma gOdomSub_dA_apply {i j : ℕ} {s : ℤ}
    (r2 : (SDR.twoTermComplex (R := R) (2 + 0 - 0) (kronBilinOp R (.poly 3) (.poly (j + 3)))).X s) :
    (splitGOdomSub R i j).dA s r2 = ((gBlocksComplex R i j).d s ((0, ((r2, 0), 0)), (0, 0))).1.2.1.1 := by
  change ((gOdomComplex R i j).d s ((r2, 0), 0)).1.1 = _
  rw [gOdomComplex_d_apply]

lemma gOdomSub_dB_apply {i j : ℕ} {s : ℤ}
    (ab : (SDR.twoTermComplex (R := R) (1 - 0) (leftSymKronOp R 3 (.poly 3))).X s ×
          (SDR.twoTermComplex (R := R) (1 - 0) (leftSymKronOp R 3 (.poly 3))).X s) :
    (splitGOdomSub R i j).dB s ab = ((gBlocksComplex R i j).d s ((0, ((0, ab), 0)), (0, 0))).1.2.1.2 := by
  change ((gOdomComplex R i j).d s ((0, ab), 0)).1.2 = _
  rw [gOdomComplex_d_apply]

def gOdomSubRel2SDR (i j : ℕ) :
    SDR ⟨_, (splitGOdomSub R i j).dA, (splitGOdomSub R i j).hdA⟩
      (SDR.singleComplex (R := R) (1 + 1) (Fin j → R)) :=
  let isoA : GradedIso ⟨_, (splitGOdomSub R i j).dA, (splitGOdomSub R i j).hdA⟩
      (SDR.twoTermComplex (R := R) (2 + 0 - 0) (kronBilinOp R (.poly 3) (.poly (j + 3)))) :=
    { e := fun _ ↦ LinearEquiv.refl R _
      comm := fun s r2 ↦ by
        change (0, fun h u v ↦ kronBilinOp R (.poly 3) (.poly (j + 3)) (r2.1 _) u v) =
          (splitGOdomSub R i j).dA s r2
        rw [gOdomSub_dA_apply, gBlocks_d_rel2O_eq]
        refine Prod.ext (funext fun h ↦ funext fun u ↦ funext fun v ↦ ?_)
          (funext fun h ↦ funext fun u ↦ funext fun v ↦ ?_)
        · change (0 : R) = (if _ then (0 : R) else 0) - (if _ then (0 : R) else 0) - rel2OFromROP R j 0 h u v
          rw [rel2OFromROP_zero]; split_ifs <;> ring
        · change kronBilinOp R (.poly 3) (.poly (j + 3)) (r2.1 _) u v =
            kronBilinOp R (.poly 3) (.poly (j + 3)) (r2.1 _) u v + rel2SOFromROP R j 0 h u v -
            ((if v.1 = j then -(0 : R) else 0) - (if v.1 = j + 3 then -(0 : R) else 0) -
             (if v.1 = j + 1 then -(0 : R) else 0) - (if v.1 = j + 2 then -(0 : R) else 0)) -
            ((if v.1 = 0 then (0 : R) else 0) - (if v.1 = 3 then (0 : R) else 0) -
             (if v.1 = 1 then (0 : R) else 0) - (if v.1 = 2 then (0 : R) else 0))
          rw [rel2SOFromROP_zero]; split_ifs <;> simp }
  let eH0 : (Fin ((KronKind.poly (j + 3)).grade - (KronKind.poly 3).grade).toNat → R) ≃ₗ[R] (Fin j → R) :=
    finFunCongr R R (by dsimp [KronKind.grade]; omega)
  let eH : GradedIso (SDR.singleComplex (R := R) 2 (Fin ((KronKind.poly (j + 3)).grade - (KronKind.poly 3).grade).toNat → R))
      (SDR.singleComplex (R := R) (1 + 1) (Fin j → R)) :=
    { e := fun _ ↦
        { toFun := fun f h ↦ eH0 (f ⟨by have := h.down; omega⟩)
          invFun := fun g h ↦ eH0.symm (g ⟨by have := h.down; omega⟩)
          left_inv := fun _ ↦ funext fun _ ↦ eH0.symm_apply_apply _
          right_inv := fun _ ↦ funext fun _ ↦ eH0.apply_symm_apply _
          map_add' := fun _ _ ↦ funext fun _ ↦ map_add eH0 _ _
          map_smul' := fun _ _ ↦ funext fun _ ↦ map_smul eH0 _ _ }
      comm := fun _ _ ↦ funext fun _ ↦ (map_zero eH0).symm }
  ((SDR.ofIso isoA).trans
    (kronBilinSDR_le R 2 (.poly 3) (.poly (j + 3)) (by dsimp [KronKind.grade]; omega))).trans
    (SDR.ofIso eH)

def gOdomSubABSDR (i j : ℕ) :
    SDR ⟨_, (splitGOdomSub R i j).dB, (splitGOdomSub R i j).hdB⟩ (GradedComplex.zero R) :=
  let isoB : GradedIso ⟨_, (splitGOdomSub R i j).dB, (splitGOdomSub R i j).hdB⟩
      ((SDR.twoTermComplex (R := R) 1 ((-1 : ℤˣ) • leftSymPolyOp R R 3 3)).prod
       (SDR.twoTermComplex (R := R) 1 ((-1 : ℤˣ) • leftSymPolyOp R R 3 3))) :=
    { e := fun _ ↦ LinearEquiv.refl R _
      comm := fun s ab ↦ by
        change ((0, fun h ↦ (-1 : ℤˣ) • leftSymPolyOp R R 3 3 (ab.1.1 _)),
                (0, fun h ↦ (-1 : ℤˣ) • leftSymPolyOp R R 3 3 (ab.2.1 _))) =
          (splitGOdomSub R i j).dB s ab
        rw [gOdomSub_dB_apply, gBlocks_d_aO_bO_eq]
        refine Prod.ext
          (Prod.ext (funext fun h ↦ funext fun k ↦ funext fun u ↦ (aOFromROP_zero R j h k u).symm)
                    (funext fun h ↦ funext fun k ↦ funext fun u ↦ by
                      change ((-1 : ℤˣ) • leftSymPolyOp R R 3 3 (ab.1.1 _)) k u =
                        -(leftSymPolyOp R R 3 3 (ab.1.1 _) k u) - aROFromROP R j 0 h k u
                      rw [aROFromROP_zero]
                      simp only [Units.neg_smul, one_smul, Pi.neg_apply]
                      exact (sub_zero _).symm))
          (Prod.ext (funext fun h ↦ funext fun k ↦ funext fun u ↦ (bOFromROP_zero R j h k u).symm)
                    (funext fun h ↦ funext fun k ↦ funext fun u ↦ by
                      change ((-1 : ℤˣ) • leftSymPolyOp R R 3 3 (ab.2.1 _)) k u =
                        -(leftSymPolyOp R R 3 3 (ab.2.1 _) k u) - bROFromROP R j 0 h k u
                      rw [bROFromROP_zero]
                      simp only [Units.neg_smul, one_smul, Pi.neg_apply]
                      exact (sub_zero _).symm)) }
  (SDR.ofIso isoB).trans (gOdomABZeroSDR R)

/-- SDR retracting `gOdomSubComplex` onto `singleComplex (1 + 1) (Fin j → R)`. -/
def gOdomSubSDR (i j : ℕ) :
    SDR (gOdomSubComplex R i j) (SDR.singleComplex (R := R) (1 + 1) (Fin j → R)) :=
  splitTwistMergeZeroRight R (splitGOdomSub R i j) (gOdomSubRel2SDR R i j) (gOdomSubABSDR R i j)

/-- SDR retracting `gOdomROPComplex` onto `singleComplex 1 (Fin j → R)`. -/
def gOdomROPSDR (i j : ℕ) :
    SDR (gOdomROPComplex R i j) (SDR.singleComplex (R := R) 1 (Fin j → R)) := by
  let εB : ℤˣ := ((KronKind.pPrimeKind j).deg - 0).negOnePow
  let isoB : GradedIso (gOdomROPComplex R i j)
      (SDR.twoTermComplex (R := R) ((KronKind.pPrimeKind j).deg - (KronKind.poly 3).deg)
        (εB • kronRHomOp R (.poly 3) (.pPrimeKind j))) :=
    { e := fun s ↦ LinearEquiv.refl R ((gOdomROPComplex R i j).X s)
      comm := fun s r ↦ by
        change (0, fun h ↦ εB • kronRHomOp R (.poly 3) (.pPrimeKind j) (r.1 _)) =
          ((gBlocksComplex R i j).d s ((0, (0, r)), (0, 0))).1.2.2
        rw [gBlocks_d_rOP_eq]
        refine Prod.ext (funext fun _ ↦ (smul_zero _).symm) (funext fun _ ↦ rfl) }
  exact (((SDR.ofIso isoB).trans
    (SDR.ofIso (twoTermSignIso _ (kronRHomOp R (.poly 3) (.pPrimeKind j)) εB))).trans
    (kronRHomSDR_gt R (.poly 3) (.pPrimeKind j) (by rw [KronKind.grade_pPrimeKind]; dsimp [KronKind.grade]; omega))).trans
    (SDR.ofIso (singleComplexIso 1 (finFunCongr R R (by rw [KronKind.grade_pPrimeKind]; dsimp [KronKind.grade]; omega))))

/-- Merged twist of `gOdomComplex` is `γ ↦ fun d ↦ -(γ d.rev)` for every `j : ℕ`. -/
lemma gOdom_mergedTwist_eq (i j : ℕ) :
    twistSingleMap 1 (SDR.mergedTwist (gOdomSubSDR R i j) (gOdomROPSDR R i j) (splitGOdom R i j).δ) =
      (negRevEquiv R j).toLinearMap := by
  apply LinearMap.ext; intro γ; funext d
  let r := (gOdomROPSDR R i j).i 1 (fun _ ↦ γ)
  let δr := (splitGOdom R i j).δ 1 r
  have hp2 : (gOdomSubSDR R i j).p (1 + 1) δr ⟨rfl⟩ d =
      -(rel2OFromROP R j r ⟨rfl⟩ 0 ⟨d.1, by omega⟩) +
      (if hd : d.1 < 3 then
        match (⟨d.1, hd⟩ : Fin 3) with
        | ⟨0, _⟩ => bROFromROP R j r ⟨rfl⟩ 1 0 + bROFromROP R j r ⟨rfl⟩ 2 1 + bROFromROP R j r ⟨rfl⟩ 3 2
        | ⟨1, _⟩ => bROFromROP R j r ⟨rfl⟩ 2 0 + bROFromROP R j r ⟨rfl⟩ 3 1
        | ⟨2, _⟩ => bROFromROP R j r ⟨rfl⟩ 3 0
       else 0) := by
    have hrel2 : δr.1.1 ⟨rfl⟩ 0 ⟨d.1, by dsimp [KronKind.dimTgt]; omega⟩ =
        -(rel2OFromROP R j r ⟨rfl⟩ 0 ⟨d.1, by omega⟩) := by
      change (((gBlocksComplex R i j).d 1 ((0, (0, r)), (0, 0))).1.2.1.1).1 ⟨rfl⟩ 0 ⟨d.1, by dsimp [KronKind.dimTgt]; omega⟩ = _
      rw [gBlocks_d_rel2O_eq]
      change ((if j ≤ d.1 ∧ d.1 < j + 3 then (0 : R) else 0) - if d.1 < 3 then (0 : R) else 0) -
        rel2OFromROP R j r ⟨rfl⟩ 0 ⟨d.1, by omega⟩ = _
      split_ifs <;> simp
    have hbO : (δr.2.2 : (SDR.twoTermComplex (R := R) 1 ((-1 : ℤˣ) • leftSymPolyOp R R 3 3)).X 2) =
        (0, fun _ k u ↦ -(bROFromROP R j r ⟨rfl⟩ k u)) := by
      change (((gBlocksComplex R i j).d 1 ((0, (0, r)), (0, 0))).1.2.1.2).2 = _
      rw [gBlocks_d_aO_bO_eq]
      refine Prod.ext (funext fun h ↦ by have := h.down; omega)
        (funext fun h ↦ funext fun k ↦ funext fun u ↦ by
          change -(leftSymKronOp R 3 (.poly 3) 0 k u) - bROFromROP R j r ⟨rfl⟩ k u = -(bROFromROP R j r ⟨rfl⟩ k u)
          rw [map_zero]; simp)
    have hsp_p : (gOdomSubSDR R i j).p (1 + 1) δr ⟨rfl⟩ d =
        δr.1.1 ⟨rfl⟩ 0 ⟨d.1, by dsimp [KronKind.dimTgt]; omega⟩ -
        (((gBlocksComplex R i j).d 1 ((0, ((0, ((gOdomAOZeroSDR R).h 2 δr.2.1, (gOdomAOZeroSDR R).h 2 δr.2.2)), 0)), (0, 0))).1.2.1.1).1 ⟨rfl⟩ 0 ⟨d.1, by dsimp [KronKind.dimTgt]; omega⟩ := by
      have hcomb : (gOdomSubSDR R i j).p (1 + 1) δr =
          (gOdomSubRel2SDR R i j).p (1 + 1) ((splitGOdomSub R i j).iso.e (1 + 1) δr).1 -
            (SDR.singleComplex (R := R) (1 + 1) (Fin j → R)).cast (by omega : ((1 + 1 : ℤ) - 1) + 1 = 1 + 1)
              ((gOdomSubRel2SDR R i j).p (((1 + 1 : ℤ) - 1) + 1)
                ((splitGOdomSub R i j).δ ((1 + 1 : ℤ) - 1)
                  ((gOdomSubABSDR R i j).h (1 + 1) ((splitGOdomSub R i j).iso.e (1 + 1) δr).2))) :=
        splitTwistMergeZeroRight_p R (splitGOdomSub R i j) (gOdomSubRel2SDR R i j) (gOdomSubABSDR R i j) (1 + 1) δr
      have heSub : (splitGOdomSub R i j).iso.e (1 + 1) δr = (δr.1, δr.2) := rfl
      have hABh : (gOdomSubABSDR R i j).h (1 + 1) δr.2 =
          ((gOdomAOZeroSDR R).h 2 δr.2.1, (gOdomAOZeroSDR R).h 2 δr.2.2) := by
        unfold gOdomSubABSDR
        rw [sdr_ofIso_trans_h]
        unfold gOdomABZeroSDR
        rw [sdr_trans_ofIso_h]
        rfl
      rw [hcomb, heSub, hABh]
      rfl
    rw [hsp_p, hrel2, gBlocks_d_rel2O_eq]
    dsimp only
    have hnj : ¬ (j ≤ d.1 ∧ d.1 < j + 3) := by have := d.2; omega
    rw [dif_fB hnj, rel2OFromROP_zero]
    simp only [zero_sub, sub_zero, sub_neg_eq_add]
    rw [hbO]
    congr 1
    by_cases hd : d.1 < 3
    · rw [dif_tB hd, dif_tB hd]
      have hh := gOdomAOZeroSDR_h2_u0 R (fun k u ↦ -(bROFromROP R j r ⟨rfl⟩ k u)) ⟨d.1, hd⟩
      refine hh.trans ?_
      rcases d with ⟨d, hd_lt⟩
      interval_cases d <;> simp <;> ring
    · rw [dif_fB hd, dif_fB hd]
  have htw_gen : ∀ (SA : SDR (gOdomSubComplex R i j) (SDR.singleComplex (R := R) (1 + 1) (Fin j → R)))
      (SB : SDR (gOdomROPComplex R i j) (SDR.singleComplex (R := R) 1 (Fin j → R))),
      twistSingleMap 1 (SDR.mergedTwist SA SB (splitGOdom R i j).δ) γ =
        SA.p (1 + 1) ((splitGOdom R i j).δ 1 (SB.i 1 (fun _ ↦ γ))) ⟨rfl⟩ := fun SA SB ↦ by
    change SA.normalize.1.p (1 + 1) ((splitGOdom R i j).δ 1 (SB.normalize.1.i 1 (fun _ ↦ γ))) ⟨rfl⟩ = _
    rw [SA.normalize.2.2.1, SB.normalize.2.1]
  have hδr_def : (splitGOdom R i j).δ 1 ((gOdomROPSDR R i j).i 1 (fun _ ↦ γ)) = δr := rfl
  have htw : twistSingleMap 1 (SDR.mergedTwist (gOdomSubSDR R i j) (gOdomROPSDR R i j) (splitGOdom R i j).δ) γ d =
      (gOdomSubSDR R i j).p (1 + 1) δr ⟨rfl⟩ d :=
    (congrFun (htw_gen (gOdomSubSDR R i j) (gOdomROPSDR R i j)) d).trans
      (congrArg (fun x ↦ (gOdomSubSDR R i j).p (1 + 1) x ⟨rfl⟩ d) hδr_def)
  rw [htw, hp2]
  rcases j with _ | _ | _ | _ | n'
  · exact d.elim0
  · fin_cases d
    have hr : (r.2 ⟨rfl⟩).1 = 0 ∧ (r.2 ⟨rfl⟩).2 = fun u v ↦ if u.1 = 1 ∧ v.1 = 1 then γ 0 else 0 := by
      let u1 : (SDR.singleComplex (R := R) 1 (Fin 1 → R)).X 1 := fun _ ↦ γ
      let p := (SDR.mergeZeroRight (diagSurjOpInjSDR R R 0 2 1 (by omega))
        (twoTermEquivZeroSDR 0 (LinearEquiv.refl R (Fin 4 → Fin 2 → R)))
        (fun _ ↦ 0) (fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, add_zero])).i 1 u1
      have hp : p = ((diagSurjOpInjSDR R R 0 2 1 (by omega)).i 1 u1, 0) :=
        mergeZeroRight_i R (diagSurjOpInjSDR R R 0 2 1 (by omega))
          (twoTermEquivZeroSDR 0 (LinearEquiv.refl R (Fin 4 → Fin 2 → R)))
          (fun _ ↦ 0) (fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, add_zero]) 1 u1
      have hr2 : r.2 ⟨rfl⟩ = (1 : ℤˣ) • (((kronRHomPolyPolyElim R 2 1).e 1).symm p).2 ⟨rfl⟩ := rfl
      rw [one_smul, hp] at hr2
      rw [hr2]
      constructor
      · funext u v; rfl
      · funext u v
        change (if h : u.1 < 2 then ((diagSurjOpInjSDR R R 0 2 1 (by omega)).i 1 u1).2 ⟨rfl⟩ ⟨u.1, h⟩ v + 0 else 0) = _
        fin_cases u <;> fin_cases v <;> simp [diagSurjOpInjSDR, SDR.splitInjSDR, diagSurjInjSec, u1] <;> rfl
    simp [rel2OFromROP, bROFromROP, hr.1, hr.2, negRevEquiv]
  · have hr : (r.2 ⟨rfl⟩).1 = 0 ∧ (r.2 ⟨rfl⟩).2 = fun u _ ↦ if hu : u.1 < 2 then γ ⟨u.1, hu⟩ else 0 := by
      let u1 : (SDR.singleComplex (R := R) 1 (Fin 2 → R)).X 1 := fun _ ↦ γ
      let p := (SDR.mergeZeroRight (diagSurjOpInjSDR R R 0 2 0 (by omega))
        (twoTermEquivZeroSDR 0 (LinearEquiv.refl R (Fin 4 → Fin 1 → R)))
        (fun _ ↦ 0) (fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, add_zero])).i 1 u1
      have hp : p = ((diagSurjOpInjSDR R R 0 2 0 (by omega)).i 1 u1, 0) :=
        mergeZeroRight_i R (diagSurjOpInjSDR R R 0 2 0 (by omega))
          (twoTermEquivZeroSDR 0 (LinearEquiv.refl R (Fin 4 → Fin 1 → R)))
          (fun _ ↦ 0) (fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, add_zero]) 1 u1
      have hr2 : r.2 ⟨rfl⟩ = (1 : ℤˣ) • (((kronRHomPolyPolyElim R 2 0).e 1).symm p).2 ⟨rfl⟩ := rfl
      rw [one_smul, hp] at hr2
      rw [hr2]
      constructor
      · funext u v; rfl
      · funext u v
        change (if h : u.1 < 2 then ((diagSurjOpInjSDR R R 0 2 0 (by omega)).i 1 u1).2 ⟨rfl⟩ ⟨u.1, h⟩ v + 0 else 0) = _
        fin_cases u <;> fin_cases v <;> simp [diagSurjOpInjSDR, SDR.splitInjSDR, diagSurjInjSec, u1] <;> rfl
    fin_cases d <;> simp [rel2OFromROP, bROFromROP, hr.1, hr.2, negRevEquiv, Fin.rev]
  · have hr : (r.1 ⟨rfl⟩).1 = fun u _ ↦ γ u := by
      dsimp only [r, gOdomROPSDR, SDR.trans, SDR.ofIso, twoTermSignIso, twoTermComplexIso,
        kronRHomSDR_gt, singleComplexIso, finFunCongr, LinearEquiv.refl, LinearMap.comp_apply,
        LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.coe_symm_mk, LinearEquiv.coe_mk,
        Equiv.coe_fn_mk, LinearEquiv.coe_toLinearMap]
      funext u v; fin_cases v; rfl
    fin_cases d <;> simp [rel2OFromROP, bROFromROP, hr, negRevEquiv, Fin.rev]
  · have hr : (r.1 ⟨rfl⟩).2 = (fun u v ↦ γ ⟨u.1 + v.1, by dsimp [KronKind.pPrimeKind, KronKind.dimSrc] at *; omega⟩) ∧
        (∀ u : Fin 3, (r.1 ⟨rfl⟩).1 u (Fin.last (n' + 1)) = γ ⟨u.1 + 1 + n', by omega⟩) := by
      let u1 : (SDR.singleComplex (R := R) 1 (Fin (3 + n' + 1) → R)).X 1 :=
        fun _ k ↦ γ ⟨k.1, by omega⟩
      let p := (SDR.mergeZeroRight (antiDiagSurjSDR R R 1 3 n')
        (twoTermEquivZeroSDR 1 (LinearEquiv.refl R (Fin 3 → Fin (n' + 2) → R)))
        (fun _ ↦ 0) (fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, add_zero])).i 1 u1
      have hp : p = ((antiDiagSurjSDR R R 1 3 n').i 1 u1, 0) :=
        mergeZeroRight_i R (antiDiagSurjSDR R R 1 3 n')
          (twoTermEquivZeroSDR 1 (LinearEquiv.refl R (Fin 3 → Fin (n' + 2) → R)))
          (fun _ ↦ 0) (fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, add_zero]) 1 u1
      have hr1 : r.1 ⟨rfl⟩ = (((kronRHomPolyDualElim R 3 n').e 1).symm p).1 ⟨rfl⟩ := rfl
      rw [hr1, hp]
      refine ⟨funext fun u ↦ funext fun v ↦ rfl, fun u ↦ ?_⟩
      change (if h : (Fin.last (n' + 1)).1 < n' + 1 then (0 : R) + antiDiagSurjIncl R R 3 n' (u1 ⟨rfl⟩) u.castSucc ⟨(Fin.last (n' + 1)).1, h⟩
        else (0 : R) + antiDiagSurjIncl R R 3 n' (u1 ⟨rfl⟩) u.succ ⟨n', by omega⟩) = _
      have hnl : ¬ ((Fin.last (n' + 1)).1 < n' + 1) := by simp
      rw [dif_fB hnl, zero_add]
      dsimp only [antiDiagSurjIncl, u1, LinearMap.coe_mk, AddHom.coe_mk]
      congr 1
    by_cases hd : d.1 < 3
    · have hnr : ¬ (3 ≤ d.1 ∧ d.1 ≤ n' + 1 + 2) := by omega
      rw [dif_tB hd]
      have hr0 : rel2OFromROP R (n' + 4) r ⟨rfl⟩ 0 ⟨d.1, by omega⟩ = 0 := by
        dsimp only [rel2OFromROP]; exact dif_fB hnr
      rw [hr0, neg_zero, zero_add]
      rcases d with ⟨d, hd_lt⟩
      interval_cases d
      · simp [bROFromROP, hr.2, negRevEquiv, Fin.rev]; congr 1; apply Fin.ext; simp; omega
      · simp [bROFromROP, hr.2, negRevEquiv, Fin.rev]; congr 1; apply Fin.ext; simp; omega
      · simp [bROFromROP, hr.2, negRevEquiv, Fin.rev]; congr 1; apply Fin.ext; simp; omega
    · have hhr : 3 ≤ d.1 ∧ d.1 ≤ n' + 1 + 2 := by have := d.2; omega
      rw [dif_fB hd, add_zero]
      dsimp only [rel2OFromROP]
      rw [dif_tB hhr, hr.1]
      simp only [negRevEquiv, LinearMap.coe_mk, AddHom.coe_mk]
      congr 2; apply Fin.ext; simp [Fin.rev]

/-- Full contraction of `gOdomComplex` to `GradedComplex.zero R`. -/
def gOdomSDR (i j : ℕ) : SDR (gOdomComplex R i j) (GradedComplex.zero R) :=
  splitTwistMergeEquivZero R (splitGOdom R i j) 1 (gOdomSubSDR R i j) (gOdomROPSDR R i j)
    (negRevEquiv R j) (gOdom_mergedTwist_eq R i j)

/-- Explicit homotopy `gOdomSDR.h 2` on a pure `rel2_O` element `((r2, 0), 0)` in degree `2`:
returns `rOP = gOdomROPSDR.i 1 (fun d ↦ -(r2.1 0 (j - 1 - d)))`, `rel2_O = 0`, and
`(aO, bO) = -(gOdomAOZeroSDR.h 2 (-aROFromROP rOP), gOdomAOZeroSDR.h 2 (-bROFromROP rOP))`. -/
lemma gOdomSDR_h2_rel2O (i j : ℕ)
    (r2 : (SDR.twoTermComplex (R := R) (2 + 0 - 0) (kronBilinOp R (.poly 3) (.poly (j + 3)))).X 2) :
    let η : Fin j → R := fun d ↦ -(r2.1 ⟨rfl⟩ 0 ⟨d.rev.1, by dsimp [KronKind.dimTgt]; omega⟩)
    let r : (kronRHomComplex R (.poly 3) (.pPrimeKind j)).X 1 := (gOdomROPSDR R i j).i 1 (fun _ ↦ η)
    let x0 : (gOdomComplex R i j).X 2 := ((r2, 0), 0)
    (gOdomSDR R i j).h 2 x0 =
      (((0,
        (-((gOdomAOZeroSDR R).h 2 (0, fun _ k u ↦ -(aROFromROP R j r ⟨rfl⟩ k u))),
         -((gOdomAOZeroSDR R).h 2 (0, fun _ k u ↦ -(bROFromROP R j r ⟨rfl⟩ k u))))),
       r) : (gOdomComplex R i j).X (2 - 1)) := by
  intro η r x0
  let r2' : (SDR.twoTermComplex (R := R) (2 + 0 - 0) (kronBilinOp R (.poly 3) (.poly (j + 3)))).X (1 + 1) := r2
  let x0' : (gOdomComplex R i j).X (1 + 1) := ((r2', 0), 0)
  have hSubDef : gOdomSubSDR R i j =
      splitTwistMergeZeroRight R (splitGOdomSub R i j) (gOdomSubRel2SDR R i j) (gOdomSubABSDR R i j) := rfl
  have hOdomDef : gOdomSDR R i j =
      splitTwistMergeEquivZero R (splitGOdom R i j) 1 (gOdomSubSDR R i j) (gOdomROPSDR R i j)
        (negRevEquiv R j) (gOdom_mergedTwist_eq R i j) := rfl
  have hABh : ∀ ab : (SDR.twoTermComplex (R := R) (1 - 0) (leftSymKronOp R 3 (.poly 3))).X (1 + 1) ×
      (SDR.twoTermComplex (R := R) (1 - 0) (leftSymKronOp R 3 (.poly 3))).X (1 + 1),
      (gOdomSubABSDR R i j).h (1 + 1) ab =
        ((gOdomAOZeroSDR R).h 2 ab.1, (gOdomAOZeroSDR R).h 2 ab.2) := fun ab ↦ by
    unfold gOdomSubABSDR
    rw [sdr_ofIso_trans_h]
    unfold gOdomABZeroSDR
    rw [sdr_trans_ofIso_h]
    rfl
  have hsSub_norm_h2 : ∀ sub : (gOdomSubComplex R i j).X (1 + 1),
      (gOdomSubSDR R i j).normalize.1.h (1 + 1) sub =
        (((0, ((gOdomAOZeroSDR R).h 2 sub.2.1, (gOdomAOZeroSDR R).h 2 sub.2.2))) :
          (gOdomSubComplex R i j).X ((1 + 1) - 1)) := fun sub ↦ by
    have hq1 : ∀ x : (gOdomSubComplex R i j).X ((1 + 1) - 1),
        x - (gOdomSubSDR R i j).i ((1 + 1) - 1) ((gOdomSubSDR R i j).p ((1 + 1) - 1) x) = x := fun x ↦ by
      have hp0 : (gOdomSubSDR R i j).p ((1 + 1) - 1) x = 0 := funext fun h ↦ absurd h.down (by omega)
      have hi0 : ∀ (S : SDR (gOdomSubComplex R i j) (SDR.singleComplex (R := R) (1 + 1) (Fin j → R))),
          S.i ((1 + 1) - 1) 0 = 0 := fun S ↦ map_zero (S.i ((1 + 1) - 1))
      rw [hp0, hi0 (gOdomSubSDR R i j), sub_zero]
    have hsub : (gOdomSubSDR R i j).h (1 + 1) (sub - (gOdomSubSDR R i j).i (1 + 1) ((gOdomSubSDR R i j).p (1 + 1) sub)) =
        (((0, ((gOdomAOZeroSDR R).h 2 sub.2.1, (gOdomAOZeroSDR R).h 2 sub.2.2))) :
          (gOdomSubComplex R i j).X ((1 + 1) - 1)) := by
      refine Prod.ext (Prod.ext (funext fun h ↦ by have := h.down; omega)
        (funext fun h ↦ by have := h.down; omega)) ?_
      let dsub : (gOdomSubComplex R i j).X (1 + 1) :=
        sub - (gOdomSubSDR R i j).i (1 + 1) ((gOdomSubSDR R i j).p (1 + 1) sub)
      have hi2 : ((gOdomSubSDR R i j).i (1 + 1) ((gOdomSubSDR R i j).p (1 + 1) sub)).2 = 0 := by
        have h1 := (congrArg (fun S : SDR (gOdomSubComplex R i j) (SDR.singleComplex (R := R) (1 + 1) (Fin j → R)) ↦
            S.i (1 + 1) ((gOdomSubSDR R i j).p (1 + 1) sub)) hSubDef).trans
          (splitTwistMergeZeroRight_i R (splitGOdomSub R i j) (gOdomSubRel2SDR R i j) (gOdomSubABSDR R i j)
            (1 + 1) ((gOdomSubSDR R i j).p (1 + 1) sub))
        exact congrArg Prod.snd h1
      have hsnd : dsub.2 = sub.2 := by
        change sub.2 - ((gOdomSubSDR R i j).i (1 + 1) ((gOdomSubSDR R i j).p (1 + 1) sub)).2 = sub.2
        rw [hi2]; exact sub_zero _
      have heSub : (splitGOdomSub R i j).iso.e (1 + 1) dsub = (dsub.1, dsub.2) := rfl
      have h1 : (((splitGOdomSub R i j).iso.e ((1 + 1) - 1) ((gOdomSubSDR R i j).h (1 + 1) dsub) : _ × _).2) =
          (gOdomSubABSDR R i j).h (1 + 1) ((splitGOdomSub R i j).iso.e (1 + 1) dsub).2 :=
        (congrArg (fun S : SDR (gOdomSubComplex R i j) (SDR.singleComplex (R := R) (1 + 1) (Fin j → R)) ↦
            (((splitGOdomSub R i j).iso.e ((1 + 1) - 1) (S.h (1 + 1) dsub) : _ × _).2)) hSubDef).trans
          (splitTwistMergeZeroRight_h_snd R (splitGOdomSub R i j) (gOdomSubRel2SDR R i j) (gOdomSubABSDR R i j) (1 + 1) dsub)
      rw [heSub, hsnd, hABh] at h1
      exact h1
    rw [sdr_normalize_h, hq1, hsub]
  have hp2_r2 : (gOdomSubSDR R i j).p (1 + 1) (r2', 0) ⟨rfl⟩ =
      fun d : Fin j ↦ r2.1 ⟨rfl⟩ 0 ⟨d.1, by dsimp [KronKind.dimTgt]; omega⟩ := by
    have heSub : (splitGOdomSub R i j).iso.e (1 + 1) (r2', 0) = (r2', 0) := rfl
    have hcomb : (gOdomSubSDR R i j).p (1 + 1) (r2', 0) =
        (gOdomSubRel2SDR R i j).p (1 + 1) ((splitGOdomSub R i j).iso.e (1 + 1) (r2', 0)).1 -
          (SDR.singleComplex (R := R) (1 + 1) (Fin j → R)).cast (by omega : (((1 : ℤ) + 1) - 1) + 1 = 1 + 1)
            ((gOdomSubRel2SDR R i j).p (((1 + 1) - 1) + 1)
              ((splitGOdomSub R i j).δ ((1 + 1) - 1)
                ((gOdomSubABSDR R i j).h (1 + 1) ((splitGOdomSub R i j).iso.e (1 + 1) (r2', 0)).2))) :=
      (congrArg (fun S : SDR (gOdomSubComplex R i j) (SDR.singleComplex (R := R) (1 + 1) (Fin j → R)) ↦
          S.p (1 + 1) (r2', 0)) hSubDef).trans
        (splitTwistMergeZeroRight_p R (splitGOdomSub R i j) (gOdomSubRel2SDR R i j) (gOdomSubABSDR R i j) (1 + 1) (r2', 0))
    have hfin : (gOdomSubSDR R i j).p (1 + 1) (r2', 0) = (gOdomSubRel2SDR R i j).p (1 + 1) r2' := by
      rw [hcomb, heSub]
      change (gOdomSubRel2SDR R i j).p (1 + 1) r2' -
        (SDR.singleComplex (R := R) (1 + 1) (Fin j → R)).cast _
          ((gOdomSubRel2SDR R i j).p _ ((splitGOdomSub R i j).δ _ ((gOdomSubABSDR R i j).h (1 + 1) 0))) = _
      rw [map_zero, map_zero, map_zero, map_zero, sub_zero]
    rw [hfin]
    funext d; rfl
  have hδr_ab : ((splitGOdom R i j).δ ((1 + 1) - 1) r).2 =
      ((0, fun _ k u ↦ -(aROFromROP R j r ⟨rfl⟩ k u)),
       (0, fun _ k u ↦ -(bROFromROP R j r ⟨rfl⟩ k u))) := by
    change (((gBlocksComplex R i j).d ((1 + 1) - 1) ((0, (0, r)), (0, 0))).1.2.1.2) = _
    rw [gBlocks_d_aO_bO_eq]
    refine Prod.ext
      (Prod.ext (funext fun h ↦ by have := h.down; omega)
        (funext fun h ↦ funext fun k ↦ funext fun u ↦ by
          change -(leftSymKronOp R 3 (.poly 3) 0 k u) - aROFromROP R j r ⟨rfl⟩ k u = -(aROFromROP R j r ⟨rfl⟩ k u)
          rw [map_zero]; simp))
      (Prod.ext (funext fun h ↦ by have := h.down; omega)
        (funext fun h ↦ funext fun k ↦ funext fun u ↦ by
          change -(leftSymKronOp R 3 (.poly 3) 0 k u) - bROFromROP R j r ⟨rfl⟩ k u = -(bROFromROP R j r ⟨rfl⟩ k u)
          rw [map_zero]; simp))
  have hstep := splitTwistMergeEquivZero_h R (splitGOdom R i j) 1 (gOdomSubSDR R i j) (gOdomROPSDR R i j)
    (negRevEquiv R j) (gOdom_mergedTwist_eq R i j) x0' rfl
  have heOdom : ∀ y : (gOdomComplex R i j).X ((1 + 1 : ℤ) - 1),
      (splitGOdom R i j).iso.e ((1 + 1 : ℤ) - 1) y = y := fun _ ↦ rfl
  have h2eq : ∀ (S : SDR (gOdomComplex R i j) (GradedComplex.zero R)),
      S.h 2 x0 = S.h (1 + 1) x0' := fun _ ↦ rfl
  have hstep' : (gOdomSDR R i j).h 2 x0 = _ :=
    (h2eq (gOdomSDR R i j)).trans
      ((congrArg (fun S : SDR (gOdomComplex R i j) (GradedComplex.zero R) ↦ S.h (1 + 1) x0') hOdomDef).trans
        ((heOdom _).symm.trans hstep))
  refine hstep'.trans ?_
  have he1 : ((splitGOdom R i j).iso.e (1 + 1) x0').1 = (r2', 0) := rfl
  have hη : (negRevEquiv R j).symm ((gOdomSubSDR R i j).p (1 + 1) ((splitGOdom R i j).iso.e (1 + 1) x0').1 ⟨rfl⟩) = η := by
    rw [he1, hp2_r2]; funext d; rfl
  rw [hη, he1]
  have hreq : ∀ (SB : SDR (gOdomROPComplex R i j) (SDR.singleComplex (R := R) 1 (Fin j → R))),
      SB.i ((1 + 1) - 1) (fun _ ↦ η) = SB.i 1 (fun _ ↦ η) := fun _ ↦ rfl
  have hzeroi : ∀ (SA : SDR (gOdomSubComplex R i j) (SDR.singleComplex (R := R) (1 + 1) (Fin j → R))),
      SA.i ((1 + 1) - 1) 0 = 0 := fun SA ↦ map_zero (SA.i ((1 + 1) - 1))
  have hcast1 : ∀ (x : (gOdomSubComplex R i j).X ((1 + 1 : ℤ) - 1)),
      (gOdomSubComplex R i j).cast (by omega : (((1 : ℤ) + 1) - 1 + 1) - 1 = (1 + 1) - 1) x = x := fun _ ↦ rfl
  have hnorm_eq : ∀ (SA : SDR (gOdomSubComplex R i j) (SDR.singleComplex (R := R) (1 + 1) (Fin j → R)))
      (y : (gOdomSubComplex R i j).X (((1 + 1 : ℤ) - 1) + 1)),
      SA.normalize.1.h (((1 + 1) - 1) + 1) y = SA.normalize.1.h (1 + 1) y := fun _ _ ↦ rfl
  rw [hreq (gOdomROPSDR R i j), hsSub_norm_h2 (r2', 0), hzeroi (gOdomSubSDR R i j), zero_sub,
    hcast1, hnorm_eq (gOdomSubSDR R i j), hsSub_norm_h2, hδr_ab]
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_
  · change (0 : (SDR.twoTermComplex (R := R) (2 + 0 - 0) (kronBilinOp R (.poly 3) (.poly (j + 3)))).X (2 - 1)) + -0 = 0
    simp
  · change (gOdomAOZeroSDR R).h 2 0 + -((gOdomAOZeroSDR R).h 2 _) = _
    rw [map_zero, zero_add]; rfl
  · change (gOdomAOZeroSDR R).h 2 0 + -((gOdomAOZeroSDR R).h 2 _) = _
    rw [map_zero, zero_add]; rfl
  · exact zero_add r

end GOdomContract

/-! ## Section 5: Combined SDR `gToCorePSDR` and exported coordinate formulas -/

section GToCoreP

/-- Contraction of `gOOCorePComplex` onto `gCorePComplex` via `gOOSDR`. -/
def gOOCorePToCorePSDR (i j : ℕ) : SDR (gOOCorePComplex R i j) (gCorePComplex R i j) :=
  splitTwistMergeZeroLeft R (splitGOOCoreP R i j) (gOOSDR R i j) (SDR.refl (gCorePComplex R i j))

/-- Strip the two contractible zero factors from `(zero × zero) × gCorePComplex`. -/
def gBlocksStripZeroIso (i j : ℕ) :
    GradedIso
      (((GradedComplex.zero R).prod (GradedComplex.zero R)).prod (gCorePComplex R i j))
      (gCorePComplex R i j) where
  e _ :=
    { toFun := fun p ↦ p.2
      invFun := fun c ↦ ((PUnit.unit, PUnit.unit), c)
      left_inv := fun ⟨⟨PUnit.unit, PUnit.unit⟩, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  comm _ _ := rfl

/-- Contraction of `gBlocksComplex` onto `gCorePComplex`. -/
def gBlocksToCorePSDR (i j : ℕ) : SDR (gBlocksComplex R i j) (gCorePComplex R i j) :=
  ((SDR.ofIso (gBlocksProdIso R i j)).trans
    (((gOcodSDR R i j).prod (gOdomSDR R i j)).prod (gOOCorePToCorePSDR R i j))).trans
    (SDR.ofIso (gBlocksStripZeroIso R i j))

/-- Zero-twist isomorphism `gCoreComplex.twist (singleComplex 1 R) 0 ≅ gCoreComplex.prod (singleComplex 1 R)`. -/
def gCoreZeroTwistIso (i j : ℕ) :
    GradedIso
      ((gCoreComplex R i j).twist (SDR.singleComplex (R := R) 1 R)
        (fun _ ↦ 0) (fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, add_zero]))
      ((gCoreComplex R i j).prod (SDR.singleComplex (R := R) 1 R)) where
  e _ :=
    { toFun := fun p ↦ (p.1, p.2)
      invFun := fun p ↦ (p.1, p.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  comm _ _ := Prod.ext (add_zero _).symm rfl

/-- Contraction of `gCoreComplex` onto `gCorePComplex`. -/
def gCoreToCorePSDR (i j : ℕ) : SDR (gCoreComplex R i j) (gCorePComplex R i j) :=
  ((gCoreToNoTSDR R i j).trans (SDR.ofIso (gNoTToBlocksIso R i j))).trans
    (gBlocksToCorePSDR R i j)

/-- Full SDR from `gComplex R i j` onto `gCorePComplex R i j × singleComplex 1 R`. -/
def gToCorePSDR (i j : ℕ) :
    SDR (gComplex R i j) ((gCorePComplex R i j).prod (SDR.singleComplex (R := R) 1 R)) :=
  ((SDR.ofIso (gSplitEIso R i j)).trans (SDR.ofIso (gCoreZeroTwistIso R i j))).trans
    ((gCoreToCorePSDR R i j).prod (SDR.refl (SDR.singleComplex (R := R) 1 R)))

/-- Second projection (`e = g - t`) of `gToCorePSDR` in degree `1`. -/
lemma gToCorePSDR_p_snd (i j : ℕ) (s : ℤ) (x : (gComplex R i j).X s) :
    ((gToCorePSDR R i j).p s x).2 = (layerGSplitEEquiv R i j s x).2 := rfl

/-- Inclusion of `e` in `(gToCorePSDR R i j).i s (0, e)` equals `(layerGSplitEEquiv).symm (0, e)`. -/
lemma gToCorePSDR_i_snd (i j : ℕ) (s : ℤ) (e : (SDR.singleComplex (R := R) 1 R).X s) :
    (gToCorePSDR R i j).i s (0, e) = (layerGSplitEEquiv R i j s).symm (0, e) := by
  have h1 := sdr_trans_i R ((SDR.ofIso (gSplitEIso R i j)).trans (SDR.ofIso (gCoreZeroTwistIso R i j)))
    ((gCoreToCorePSDR R i j).prod (SDR.refl (SDR.singleComplex (R := R) 1 R))) s
    (((0, e) : ((gCorePComplex R i j).prod (SDR.singleComplex (R := R) 1 R)).X s))
  have h2 := sdr_prod_i R (gCoreToCorePSDR R i j) (SDR.refl (SDR.singleComplex (R := R) 1 R)) s 0 e
  have h3 : (gCoreToCorePSDR R i j).i s 0 = 0 := map_zero _
  unfold gToCorePSDR
  rw [h1]
  change ((SDR.ofIso (gSplitEIso R i j)).trans (SDR.ofIso (gCoreZeroTwistIso R i j))).i s
    (((gCoreToCorePSDR R i j).prod (SDR.refl (SDR.singleComplex (R := R) 1 R))).i s (0, e)) = _
  rw [h2, h3]
  rfl

/-- In degree `s = 1`, `gBlocksToCorePSDR.i 1 c` is identically `((0, 0), (0, c))` (zero `GOO` correction!). -/
lemma gBlocksToCorePSDR_i_deg1 (i j : ℕ) (c : GCorePX R i j 1) :
    (gBlocksToCorePSDR R i j).i 1 c = ((0, 0), (0, c)) := by
  have hδ1 : (splitGOOCoreP R i j).δ 1 c = 0 := by
    change ((gBlocksComplex R i j).d 1 ((0, 0), (0, c))).2.1 = 0
    refine Prod.ext ?_ ?_
    · rw [gBlocks_d_cO_eq]
      refine Prod.ext (funext fun h ↦ by have := h.down; omega)
        (funext fun h ↦ funext fun k ↦ funext fun u ↦ by
          change -(leftSymKronOp R 4 (.poly 3) 0 k u) -
            (if hk0 : k.1 = 0 then (0 : R) else 0 - if hk4 : k.1 < 4 then (0 : R) else 0) = 0
          rw [map_zero]; split_ifs <;> simp)
    · rw [gBlocks_d_rOO_eq]; exact map_zero _
  have hiOO : (gOOCorePToCorePSDR R i j).i 1 c = (0, c) := by
    unfold gOOCorePToCorePSDR splitTwistMergeZeroLeft
    rw [sdr_ofIso_trans_i, mergeZeroLeft_i]
    dsimp only [SDR.refl, LinearMap.id_apply]
    rw [hδ1, map_zero, map_zero, neg_zero]
    rfl
  have hz1 : (gOcodSDR R i j).i 1 (0 : (GradedComplex.zero R).X 1) = 0 := map_zero _
  have hz2 : (gOdomSDR R i j).i 1 (0 : (GradedComplex.zero R).X 1) = 0 := map_zero _
  let s1 := ((gOcodSDR R i j).prod (gOdomSDR R i j)).prod (gOOCorePToCorePSDR R i j)
  have h1 := sdr_trans_i R ((SDR.ofIso (gBlocksProdIso R i j)).trans s1) (SDR.ofIso (gBlocksStripZeroIso R i j)) 1 c
  have h2 := sdr_ofIso_trans_i R (gBlocksProdIso R i j) s1 1 ((SDR.ofIso (gBlocksStripZeroIso R i j)).i 1 c)
  have h3 := sdr_prod_i R ((gOcodSDR R i j).prod (gOdomSDR R i j)) (gOOCorePToCorePSDR R i j) 1 (0, 0) c
  have h4 := sdr_prod_i R (gOcodSDR R i j) (gOdomSDR R i j) 1 0 0
  have hstep : (gBlocksToCorePSDR R i j).i 1 c =
      (((gOcodSDR R i j).i 1 0, (gOdomSDR R i j).i 1 0), (gOOCorePToCorePSDR R i j).i 1 c) := by
    refine h1.trans (h2.trans ?_)
    have hstrip : (SDR.ofIso (gBlocksStripZeroIso R i j)).i 1 c =
        (((0, 0), c) : (((GradedComplex.zero R).prod (GradedComplex.zero R)).prod (gCorePComplex R i j)).X 1) := rfl
    have hprod : s1.i 1 ((SDR.ofIso (gBlocksStripZeroIso R i j)).i 1 c) =
        (((gOcodSDR R i j).i 1 0, (gOdomSDR R i j).i 1 0), (gOOCorePToCorePSDR R i j).i 1 c) := by
      rw [hstrip]
      exact h3.trans (congrArg (fun a ↦ (a, (gOOCorePToCorePSDR R i j).i 1 c)) h4)
    exact congrArg ((gBlocksProdIso R i j).e 1).symm hprod
  rw [hstep, hz1, hz2, hiOO]
  rfl

/-- In degree `s = 1`, `gToCorePSDR.i 1 (c, e)` lifts directly to `gBlocksToP1Var ((0, 0), (0, c))` plus `e` on `.g`. -/
lemma gToCorePSDR_i_deg1 (i j : ℕ) (c : GCorePX R i j 1) (e : (SDR.singleComplex (R := R) 1 R).X 1) :
    (gToCorePSDR R i j).i 1 (c, e) =
      (layerGSplitEEquiv R i j 1).symm
        ((gCoreSplitTEquiv R i j 1).symm ((gNoTToBlocksEquiv R i j 1).symm ((0, 0), (0, c)), 0), e) := by
  have hi0 : ∀ a : (gNoTComplex R i j).X 1,
      (gCoreToNoTSDR R i j).i 1 a = (gCoreSplitTEquiv R i j 1).symm (a, 0) := fun a ↦ by
    unfold gCoreToNoTSDR
    dsimp only [SDR.trans, SDR.ofIso, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    erw [mergeZeroRight_i]; rfl
  have h1 := sdr_trans_i R ((SDR.ofIso (gSplitEIso R i j)).trans (SDR.ofIso (gCoreZeroTwistIso R i j)))
    ((gCoreToCorePSDR R i j).prod (SDR.refl (SDR.singleComplex (R := R) 1 R))) 1
    (((c, e) : ((gCorePComplex R i j).prod (SDR.singleComplex (R := R) 1 R)).X 1))
  have h2 := sdr_prod_i R (gCoreToCorePSDR R i j) (SDR.refl (SDR.singleComplex (R := R) 1 R)) 1 c e
  have h3 : (gCoreToCorePSDR R i j).i 1 c =
      ((gCoreToNoTSDR R i j).trans (SDR.ofIso (gNoTToBlocksIso R i j))).i 1 ((gBlocksToCorePSDR R i j).i 1 c) :=
    sdr_trans_i R ((gCoreToNoTSDR R i j).trans (SDR.ofIso (gNoTToBlocksIso R i j))) (gBlocksToCorePSDR R i j) 1 c
  have h4 := sdr_trans_i R (gCoreToNoTSDR R i j) (SDR.ofIso (gNoTToBlocksIso R i j)) 1 ((gBlocksToCorePSDR R i j).i 1 c)
  have hcore : (gCoreToCorePSDR R i j).i 1 c =
      (gCoreSplitTEquiv R i j 1).symm ((gNoTToBlocksEquiv R i j 1).symm ((0, 0), (0, c)), 0) := by
    rw [h3, h4, gBlocksToCorePSDR_i_deg1]
    exact hi0 _
  unfold gToCorePSDR
  rw [h1]
  change ((SDR.ofIso (gSplitEIso R i j)).trans (SDR.ofIso (gCoreZeroTwistIso R i j))).i 1
    (((gCoreToCorePSDR R i j).prod (SDR.refl (SDR.singleComplex (R := R) 1 R))).i 1 (c, e)) = _
  rw [h2, hcore]
  rfl

/-- In any degree `s`, `gBlocksToCorePSDR.p s b = b.2.2` (direct projection onto `GCoreP`!). -/
lemma gBlocksToCorePSDR_p_eq (i j : ℕ) (s : ℤ) (b : GBlocksX R i j s) :
    (gBlocksToCorePSDR R i j).p s b = b.2.2 := by
  let b' : (gBlocksComplex R i j).X s := b
  let s1 := ((gOcodSDR R i j).prod (gOdomSDR R i j)).prod (gOOCorePToCorePSDR R i j)
  have h1 := sdr_trans_p R ((SDR.ofIso (gBlocksProdIso R i j)).trans s1) (SDR.ofIso (gBlocksStripZeroIso R i j)) s b'
  have h2 := sdr_ofIso_trans_p R (gBlocksProdIso R i j) s1 s b'
  have h3 := sdr_prod_p R ((gOcodSDR R i j).prod (gOdomSDR R i j)) (gOOCorePToCorePSDR R i j) s b.1 b.2
  have hstep : (gBlocksToCorePSDR R i j).p s b' = (gOOCorePToCorePSDR R i j).p s b.2 := by
    refine h1.trans ?_
    rw [h2]
    exact congrArg Prod.snd h3
  have h4 : (gOOCorePToCorePSDR R i j).p s (b.2 : (gOOCorePComplex R i j).X s) = b.2.2 :=
    splitTwistMergeZeroLeft_p R (splitGOOCoreP R i j) (gOOSDR R i j) (SDR.refl (gCorePComplex R i j)) s b.2
  exact hstep.trans h4

/-- Exact `gBlocksToCorePSDR.h 2` on a pure `rel2_O` block `((0, ((r2, 0), 0)), (0, 0))`. -/
lemma gBlocksToCorePSDR_h2_rel2O (i j : ℕ)
    (r2 : (SDR.twoTermComplex (R := R) (2 + 0 - 0) (kronBilinOp R (.poly 3) (.poly (j + 3)))).X 2) :
    let xOdom : (gOdomComplex R i j).X 2 := ((r2, 0), 0)
    (gBlocksToCorePSDR R i j).h 2 (((0, xOdom), (0, 0)) : (gBlocksComplex R i j).X 2) =
      (((0, (gOdomSDR R i j).h 2 xOdom), (0, 0)) : (gBlocksComplex R i j).X (2 - 1)) := by
  intro xOdom
  let s1 := ((gOcodSDR R i j).prod (gOdomSDR R i j)).prod (gOOCorePToCorePSDR R i j)
  have hdef : gBlocksToCorePSDR R i j =
      ((SDR.ofIso (gBlocksProdIso R i j)).trans s1).trans (SDR.ofIso (gBlocksStripZeroIso R i j)) := rfl
  have ha : (gBlocksToCorePSDR R i j).h 2 (((0, xOdom), (0, 0)) : (gBlocksComplex R i j).X 2) =
      ((SDR.ofIso (gBlocksProdIso R i j)).trans s1).h 2 (((0, xOdom), (0, 0)) : (gBlocksComplex R i j).X 2) :=
    (congrArg (fun S : SDR (gBlocksComplex R i j) (gCorePComplex R i j) ↦
        S.h 2 (((0, xOdom), (0, 0)) : (gBlocksComplex R i j).X 2)) hdef).trans
      (sdr_trans_ofIso_h R ((SDR.ofIso (gBlocksProdIso R i j)).trans s1) (gBlocksStripZeroIso R i j) 2
        (((0, xOdom), (0, 0)) : (gBlocksComplex R i j).X 2))
  have hb := sdr_ofIso_trans_h R (gBlocksProdIso R i j) s1 2
    (((0, xOdom), (0, 0)) : (gBlocksComplex R i j).X 2)
  have hc := sdr_prod_h_zero_right R ((gOcodSDR R i j).prod (gOdomSDR R i j)) (gOOCorePToCorePSDR R i j) 2 (0, xOdom)
  have hd := sdr_prod_h_zero_left R (gOcodSDR R i j) (gOdomSDR R i j) 2 xOdom
  have hprod : s1.h 2 ((gBlocksProdIso R i j).e 2 (((0, xOdom), (0, 0)) : (gBlocksComplex R i j).X 2)) =
      ((0, (gOdomSDR R i j).h 2 xOdom), 0) :=
    hc.trans (congrArg (fun a ↦ (a, (0 : (gOOCorePComplex R i j).X (2 - 1)))) hd)
  exact ha.trans (hb.trans (congrArg ((gBlocksProdIso R i j).e (2 - 1)).symm hprod))

end GToCoreP

end GBlocksContract

end IntegralARC.ProjectiveLine
