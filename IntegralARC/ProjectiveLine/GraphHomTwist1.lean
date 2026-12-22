/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.GraphHomRest

/-! # Layer-F Twist Evaluation Bridge and Part E (`cocycleE`)

This module provides:
1. **Master Layer-F projection lemmas**: for any `z : RestX R i j 1` with lifted variation
   `f := restToP1Var R i j 1 z`, expresses `(fSDR R i j).p 2 ((splitRest R i j).δ 1 z) ⟨rfl⟩ d`
   directly in terms of `p1AVal (p1VarD f)` on the 8 `F^{(P)}` arrows
   (`rel6, rel6S, rel7_1, rel7S, iota1, iotaR0, iotaRX, iotaRY`) evaluated at `pSrcVec1` / `pSrcVec0`.
2. **Part E (`twist_F_cocycleE`)**: proves
   `(fSDR R i j).p 2 ((splitRest R i j).δ 1 (cocycleE R i j e)) ⟨rfl⟩ = -(smallD1 R i j (0, 0, e))`
   for all `i, j : ℕ` and `e : R`.
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra DifferentialGraded
open scoped BigOperators

section TwistBridgeAndE

variable (R : Type) [CommRing R]

/-! ## Section 1: Master Layer-F projection bridge for `(splitRest R i j).δ 1 z` -/

/-- Helper: `((splitRest R i j).δ 1 z) ⟨⟨l, hl0⟩, hlF⟩ = (p1VarToCoord R i j 2 (p1VarD (restToP1Var R i j 1 z))).2 ⟨l, hl0⟩`. -/
lemma splitRest_δ_coord (i j : ℕ) (z : RestX R i j 1)
    (l : P1Label) (hl0 : l.isPin = false) (hlF : labelLayer l = 0) :
    ((splitRest R i j).δ 1 z) ⟨⟨l, hl0⟩, hlF⟩ =
      (p1VarToCoord R i j 2 (p1VarD (restToP1Var R i j 1 z))).2 ⟨l, hl0⟩ := rfl

/-- Evaluate a `P1Var0` coordinate on `Hom2.toLM` via `p1AVal`. -/
lemma p1VarToCoord_aVal_toLM {i j : ℕ} {s : ℤ} (g : P1Var0 R i j s)
    (l : P1Label) (hl0 : l.isPin = false)
    (v : (Fin (graphDim0 i l.tgt) → R) × (Fin (graphDim1 i l.tgt) → R)) :
    ((p1VarToCoord R i j s g).2 ⟨l, hl0⟩).toLM v =
      p1AVal g (pA R (withPin := false) l hl0) (singleV R (graphRaw R i) l.tgt v) l.src := by
  have hg : coordToP1Var R i j s (p1VarToCoord R i j s g) = g :=
    (p1VarCoordEquiv R i j s).symm_apply_apply g
  conv_rhs => rw [← hg]
  rw [p1AVal_coordToP1Var, singleV_apply_self, singleV_apply_self]

private lemma hom2FromP1Equiv_δ_rel7_1 {i j : ℕ} (hi : i = 0 ∨ i = 1) (z : RestX R i j 1)
    (r : Fin (pSrcDim1 i)) (t : Fin (j + 3)) :
    hom2FromP1Equiv R i (j + 3) (-1) 2 (((splitRest R i j).δ 1 z) ⟨⟨.rel7_1, rfl⟩, rfl⟩)
      ⟨by rcases hi with rfl | rfl <;> rfl⟩ r t =
      (p1AVal (p1VarD (restToP1Var R i j 1 z)) (ar7_1 R) (pSrcVec1 R i r) 6).1 t := by
  rcases hi with rfl | rfl
  · have h := congrArg (fun p ↦ p.1 t)
      (p1VarToCoord_aVal_toLM R (p1VarD (restToP1Var R 0 j 1 z)) .rel7_1 rfl (Pi.single r 1, 0))
    change _ = (p1AVal (p1VarD (restToP1Var R 0 j 1 z)) (ar7_1 R) (pSrcVec1 R 0 r) 6).1 t at h
    rw [← h]; simp [splitRest_δ_coord, hom2FromP1Equiv, hom2Pure0Equiv, finLinEquiv, Hom2.toLM]
  · have h := congrArg (fun p ↦ p.1 t)
      (p1VarToCoord_aVal_toLM R (p1VarD (restToP1Var R 1 j 1 z)) .rel7_1 rfl (Pi.single r 1, 0))
    change _ = (p1AVal (p1VarD (restToP1Var R 1 j 1 z)) (ar7_1 R) (pSrcVec1 R 1 r) 6).1 t at h
    rw [← h]; simp [splitRest_δ_coord, hom2FromP1Equiv, hom2Pure0Equiv, finLinEquiv, Hom2.toLM]

private lemma hom2FromP1Equiv_δ_rel6 {i j : ℕ} (hi : i = 0 ∨ i = 1) (z : RestX R i j 1)
    (k : Fin 3) (r : Fin (pSrcDim1 i)) :
    hom2FromP1Equiv R i 1 (-1) 2 (((splitRest R i j).δ 1 z) ⟨⟨.rel6 k, rfl⟩, rfl⟩)
      ⟨by rcases hi with rfl | rfl <;> rfl⟩ r 0 =
      (p1AVal (p1VarD (restToP1Var R i j 1 z)) (ar6 R k) (pSrcVec1 R i r) 5).1 0 := by
  rcases hi with rfl | rfl
  · have h := congrArg (fun p ↦ p.1 0)
      (p1VarToCoord_aVal_toLM R (p1VarD (restToP1Var R 0 j 1 z)) (.rel6 k) rfl (Pi.single r 1, 0))
    change _ = (p1AVal (p1VarD (restToP1Var R 0 j 1 z)) (ar6 R k) (pSrcVec1 R 0 r) 5).1 0 at h
    rw [← h]; simp [splitRest_δ_coord, hom2FromP1Equiv, hom2Pure0Equiv, finLinEquiv, Hom2.toLM]
  · have h := congrArg (fun p ↦ p.1 0)
      (p1VarToCoord_aVal_toLM R (p1VarD (restToP1Var R 1 j 1 z)) (.rel6 k) rfl (Pi.single r 1, 0))
    change _ = (p1AVal (p1VarD (restToP1Var R 1 j 1 z)) (ar6 R k) (pSrcVec1 R 1 r) 5).1 0 at h
    rw [← h]; simp [splitRest_δ_coord, hom2FromP1Equiv, hom2Pure0Equiv, finLinEquiv, Hom2.toLM]

private lemma hom2FromP1Deg1Equiv_δ_iota1 {i n : ℕ} (hi : i = 0 ∨ i = 1) (z : RestX R i (n + 3) 1)
    (r : Fin (pSrcDim1 i)) (k : Fin n) :
    hom2FromP1Deg1Equiv R i n 0 2
      ((layerFSplitEquiv R i (n + 3) 2 ((splitRest R i (n + 3)).δ 1 z)).2.2.1)
      ⟨by rcases hi with rfl | rfl <;> rfl⟩ r k =
      (p1AVal (p1VarD (restToP1Var R i (n + 3) 1 z)) (aiota1 R) (pSrcVec1 R i r) 3).2 k := by
  rcases hi with rfl | rfl
  · have h := congrArg (fun p ↦ p.2 k)
      (p1VarToCoord_aVal_toLM R (p1VarD (restToP1Var R 0 (n + 3) 1 z)) .iota1 rfl (Pi.single r 1, 0))
    change _ = (p1AVal (p1VarD (restToP1Var R 0 (n + 3) 1 z)) (aiota1 R) (pSrcVec1 R 0 r) 3).2 k at h
    rw [← h]; dsimp [splitRest_δ_coord, layerFSplitEquiv, hom2FromP1Deg1Equiv, hom2Pure01Equiv, finLinEquiv,
      hom2SplitCod0Equiv, Hom2.toLM]; rfl
  · have h := congrArg (fun p ↦ p.2 k)
      (p1VarToCoord_aVal_toLM R (p1VarD (restToP1Var R 1 (n + 3) 1 z)) .iota1 rfl (Pi.single r 1, 0))
    change _ = (p1AVal (p1VarD (restToP1Var R 1 (n + 3) 1 z)) (aiota1 R) (pSrcVec1 R 1 r) 3).2 k at h
    rw [← h]; dsimp [splitRest_δ_coord, layerFSplitEquiv, hom2FromP1Deg1Equiv, hom2Pure01Equiv, finLinEquiv,
      hom2SplitCod0Equiv, Hom2.toLM]; rfl

private lemma hom2FromP0Equiv_δ_rel7S {m j : ℕ} (z : RestX R (m + 2) j 1)
    (isX : Bool) (r : Fin (m + 1)) (t : Fin (j + 4)) :
    hom2FromP0Equiv R (m + 2) (j + 4) (-2) 2 (((splitRest R (m + 2) j).δ 1 z) ⟨⟨.rel7S isX, rfl⟩, rfl⟩)
      ⟨rfl⟩ r t =
      (p1AVal (p1VarD (restToP1Var R (m + 2) j 1 z)) (pA R (.rel7S isX) rfl) (pSrcVec0 R (m + 2) r) 7).1 t := by
  have h := congrArg (fun p ↦ p.1 t)
    (p1VarToCoord_aVal_toLM R (p1VarD (restToP1Var R (m + 2) j 1 z)) (.rel7S isX) rfl (0, Pi.single r 1))
  change _ = (p1AVal (p1VarD (restToP1Var R (m + 2) j 1 z)) (pA R (.rel7S isX) rfl) (pSrcVec0 R (m + 2) r) 7).1 t at h
  rw [← h]; dsimp [splitRest_δ_coord, hom2FromP0Equiv, hom2Pure10Equiv, finLinEquiv, Hom2.toLM]; rfl

private lemma hom2FromP0Equiv_δ_rel6S {m j : ℕ} (z : RestX R (m + 2) j 1)
    (k : Fin 5) (r : Fin (m + 1)) :
    hom2FromP0Equiv R (m + 2) 1 (-2) 2 (((splitRest R (m + 2) j).δ 1 z) ⟨⟨.rel6S k, rfl⟩, rfl⟩)
      ⟨rfl⟩ r 0 =
      (p1AVal (p1VarD (restToP1Var R (m + 2) j 1 z)) (pA R (.rel6S k) rfl) (pSrcVec0 R (m + 2) r) 5).1 0 := by
  have h := congrArg (fun p ↦ p.1 0)
    (p1VarToCoord_aVal_toLM R (p1VarD (restToP1Var R (m + 2) j 1 z)) (.rel6S k) rfl (0, Pi.single r 1))
  change _ = (p1AVal (p1VarD (restToP1Var R (m + 2) j 1 z)) (pA R (.rel6S k) rfl) (pSrcVec0 R (m + 2) r) 5).1 0 at h
  rw [← h]; dsimp [splitRest_δ_coord, hom2FromP0Equiv, hom2Pure10Equiv, finLinEquiv, Hom2.toLM]; rfl

private lemma hom2FromP0Deg1Equiv_δ_iotaR0 {m n : ℕ} (z : RestX R (m + 2) (n + 3) 1)
    (r : Fin (m + 1)) (k : Fin n) :
    hom2FromP0Deg1Equiv R (m + 2) n (-1) 2
      ((layerFSplitEquiv R (m + 2) (n + 3) 2 ((splitRest R (m + 2) (n + 3)).δ 1 z)).2.1.2.1.1)
      ⟨rfl⟩ r k =
      (p1AVal (p1VarD (restToP1Var R (m + 2) (n + 3) 1 z)) (aiotaR0 R) (pSrcVec0 R (m + 2) r) 3).2 k := by
  have h := congrArg (fun p ↦ p.2 k)
    (p1VarToCoord_aVal_toLM R (p1VarD (restToP1Var R (m + 2) (n + 3) 1 z)) .iotaR0 rfl (0, Pi.single r 1))
  change _ = (p1AVal (p1VarD (restToP1Var R (m + 2) (n + 3) 1 z)) (aiotaR0 R) (pSrcVec0 R (m + 2) r) 3).2 k at h
  rw [← h]; dsimp [splitRest_δ_coord, layerFSplitEquiv, hom2FromP0Deg1Equiv, hom2Pure11Equiv, finLinEquiv,
    hom2SplitCod0Equiv, Hom2.toLM]; rfl

private lemma hom2FromP0Deg1Equiv_δ_iotaRX {m n : ℕ} (z : RestX R (m + 2) (n + 3) 1)
    (r : Fin (m + 1)) (k : Fin n) :
    hom2FromP0Deg1Equiv R (m + 2) n (-1) 2
      ((layerFSplitEquiv R (m + 2) (n + 3) 2 ((splitRest R (m + 2) (n + 3)).δ 1 z)).2.1.2.1.2.1)
      ⟨rfl⟩ r k =
      (p1AVal (p1VarD (restToP1Var R (m + 2) (n + 3) 1 z)) (aiotaRX R) (pSrcVec0 R (m + 2) r) 3).2 k := by
  have h := congrArg (fun p ↦ p.2 k)
    (p1VarToCoord_aVal_toLM R (p1VarD (restToP1Var R (m + 2) (n + 3) 1 z)) .iotaRX rfl (0, Pi.single r 1))
  change _ = (p1AVal (p1VarD (restToP1Var R (m + 2) (n + 3) 1 z)) (aiotaRX R) (pSrcVec0 R (m + 2) r) 3).2 k at h
  rw [← h]; dsimp [splitRest_δ_coord, layerFSplitEquiv, hom2FromP0Deg1Equiv, hom2Pure11Equiv, finLinEquiv,
    hom2SplitCod0Equiv, Hom2.toLM]; rfl

private lemma hom2FromP0Deg1Equiv_δ_iotaRY {m n : ℕ} (z : RestX R (m + 2) (n + 3) 1)
    (r : Fin (m + 1)) (k : Fin n) :
    hom2FromP0Deg1Equiv R (m + 2) n (-1) 2
      ((layerFSplitEquiv R (m + 2) (n + 3) 2 ((splitRest R (m + 2) (n + 3)).δ 1 z)).2.1.2.1.2.2)
      ⟨rfl⟩ r k =
      (p1AVal (p1VarD (restToP1Var R (m + 2) (n + 3) 1 z)) (aiotaRY R) (pSrcVec0 R (m + 2) r) 3).2 k := by
  have h := congrArg (fun p ↦ p.2 k)
    (p1VarToCoord_aVal_toLM R (p1VarD (restToP1Var R (m + 2) (n + 3) 1 z)) .iotaRY rfl (0, Pi.single r 1))
  change _ = (p1AVal (p1VarD (restToP1Var R (m + 2) (n + 3) 1 z)) (aiotaRY R) (pSrcVec0 R (m + 2) r) 3).2 k at h
  rw [← h]; dsimp [splitRest_δ_coord, layerFSplitEquiv, hom2FromP0Deg1Equiv, hom2Pure11Equiv, finLinEquiv,
    hom2SplitCod0Equiv, Hom2.toLM]; rfl

/-- Master Layer-F projection formula for `i = 0` or `i = 1`, `j ≤ 2`. -/
lemma fSDR_p_δ_le1_le2 {i j : ℕ} (hi : i = 0 ∨ i = 1) (hj : j ≤ 2) (z : RestX R i j 1)
    (d : Fin (2 * (i + j) + 1)) :
    (fSDR R i j).p 2 ((splitRest R i j).δ 1 z) ⟨rfl⟩ d =
      (if h : d.1 < j + 3 then (p1AVal (p1VarD (restToP1Var R i j 1 z)) (ar7_1 R) (pSrcVec1 R i ⟨0, by rcases hi with rfl | rfl <;> decide⟩) 6).1 ⟨d.1, h⟩ else 0) +
      (if h : 2 * j ≤ d.1 then (p1AVal (p1VarD (restToP1Var R i j 1 z)) (ar6 R ⟨d.1 - 2 * j, by omega⟩) (pSrcVec1 R i ⟨0, by rcases hi with rfl | rfl <;> decide⟩) 5).1 0 else 0) := by
  have hf : (fSDR R i j).p 2 ((splitRest R i j).δ 1 z) ⟨rfl⟩ d =
      (w1SDR_le2 R i j hj).p 2 ((layerFSplitEquiv R i j 2 ((splitRest R i j).δ 1 z)).2.2)
        ⟨by rcases hi with rfl | rfl <;> rfl⟩ ⟨d.1, by omega⟩ ⟨0, by rcases hi with rfl | rfl <;> decide⟩ := by
    rcases hi with rfl | rfl
    · rw [fSDR_p_zero]; rcases j with _ | _ | _ | _ <;> first | omega | rfl
    · rw [fSDR_p_one]; rcases j with _ | _ | _ | _ <;> first | omega | rfl
  rw [hf]
  have hpi : (w1SDR_le2 R i j hj).p 2 ((layerFSplitEquiv R i j 2 ((splitRest R i j).δ 1 z)).2.2)
        ⟨by rcases hi with rfl | rfl <;> rfl⟩ ⟨d.1, by omega⟩ ⟨0, by rcases hi with rfl | rfl <;> decide⟩ =
      (if h : d.1 < j + 3 then
        hom2FromP1Equiv R i (j + 3) (-1) 2 ((splitRest R i j).δ 1 z ⟨⟨.rel7_1, rfl⟩, rfl⟩)
          ⟨by rcases hi with rfl | rfl <;> rfl⟩ ⟨0, by rcases hi with rfl | rfl <;> decide⟩ ⟨d.1, h⟩
       else 0) +
      (if h : 2 * j ≤ d.1 then
        hom2FromP1Equiv R i 1 (-1) 2 ((splitRest R i j).δ 1 z ⟨⟨.rel6 ⟨d.1 - 2 * j, by omega⟩, rfl⟩, rfl⟩)
          ⟨by rcases hi with rfl | rfl <;> rfl⟩ ⟨0, by rcases hi with rfl | rfl <;> decide⟩ 0
       else 0) := rfl
  rw [hpi]
  congr 1
  · by_cases h : d.1 < j + 3
    · simp only [h, ↓reduceDIte]
      exact hom2FromP1Equiv_δ_rel7_1 R hi z ⟨0, by rcases hi with rfl | rfl <;> decide⟩ ⟨d.1, h⟩
    · simp only [h, ↓reduceDIte]
  · by_cases h : 2 * j ≤ d.1
    · simp only [h, ↓reduceDIte]
      exact hom2FromP1Equiv_δ_rel6 R hi z ⟨d.1 - 2 * j, by omega⟩ ⟨0, by rcases hi with rfl | rfl <;> decide⟩
    · simp only [h, ↓reduceDIte]

/-- Master Layer-F projection formula for `i = 0` or `i = 1`, `j = n + 3`. -/
lemma fSDR_p_δ_le1_ge3 {i n : ℕ} (hi : i = 0 ∨ i = 1) (z : RestX R i (n + 3) 1)
    (d : Fin (2 * (i + (n + 3)) + 1)) :
    (fSDR R i (n + 3)).p 2 ((splitRest R i (n + 3)).δ 1 z) ⟨rfl⟩ d =
      if h1 : d.1 < n + 6 then
        (p1AVal (p1VarD (restToP1Var R i (n + 3) 1 z)) (ar7_1 R) (pSrcVec1 R i ⟨0, by rcases hi with rfl | rfl <;> decide⟩) 6).1 ⟨d.1, h1⟩
      else if h2 : d.1 < 2 * n + 6 then
        (p1AVal (p1VarD (restToP1Var R i (n + 3) 1 z)) (aiota1 R) (pSrcVec1 R i ⟨0, by rcases hi with rfl | rfl <;> decide⟩) 3).2 ⟨2 * n + 5 - d.1, by change 2 * n + 5 - d.1 < n; omega⟩
      else
        (p1AVal (p1VarD (restToP1Var R i (n + 3) 1 z)) (ar6 R ⟨d.1 - (2 * n + 6), by omega⟩) (pSrcVec1 R i ⟨0, by rcases hi with rfl | rfl <;> decide⟩) 5).1 0 := by
  have hf : (fSDR R i (n + 3)).p 2 ((splitRest R i (n + 3)).δ 1 z) ⟨rfl⟩ d =
      (w1SDR_ge3 R i n).p 2 ((layerFSplitEquiv R i (n + 3) 2 ((splitRest R i (n + 3)).δ 1 z)).2.2)
        ⟨by rcases hi with rfl | rfl <;> rfl⟩ ⟨d.1, by omega⟩ ⟨0, by rcases hi with rfl | rfl <;> decide⟩ := by
    rcases hi with rfl | rfl
    · rw [fSDR_p_zero]; rfl
    · rw [fSDR_p_one]; rfl
  rw [hf]
  change (if h1 : d.1 < n + 6 then
      hom2FromP1Equiv R i (n + 6) (-1) 2 ((splitRest R i (n + 3)).δ 1 z ⟨⟨.rel7_1, rfl⟩, rfl⟩)
        ⟨by rcases hi with rfl | rfl <;> rfl⟩ ⟨0, by rcases hi with rfl | rfl <;> decide⟩ ⟨d.1, h1⟩
    else if h2 : d.1 < 2 * n + 6 then
      hom2FromP1Deg1Equiv R i n 0 2 ((layerFSplitEquiv R i (n + 3) 2 ((splitRest R i (n + 3)).δ 1 z)).2.2.1)
        ⟨by rcases hi with rfl | rfl <;> rfl⟩ ⟨0, by rcases hi with rfl | rfl <;> decide⟩ ⟨2 * n + 5 - d.1, by omega⟩
    else
      hom2FromP1Equiv R i 1 (-1) 2 ((splitRest R i (n + 3)).δ 1 z ⟨⟨.rel6 ⟨d.1 - (2 * n + 6), by omega⟩, rfl⟩, rfl⟩)
        ⟨by rcases hi with rfl | rfl <;> rfl⟩ ⟨0, by rcases hi with rfl | rfl <;> decide⟩ 0) = _
  by_cases h1 : d.1 < n + 6
  · simp only [h1, ↓reduceDIte]
    exact hom2FromP1Equiv_δ_rel7_1 R hi z ⟨0, by rcases hi with rfl | rfl <;> decide⟩ ⟨d.1, h1⟩
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : d.1 < 2 * n + 6
    · simp only [h2, ↓reduceDIte]
      exact hom2FromP1Deg1Equiv_δ_iota1 R hi z ⟨0, by rcases hi with rfl | rfl <;> decide⟩ ⟨2 * n + 5 - d.1, by omega⟩
    · simp only [h2, ↓reduceDIte]
      exact hom2FromP1Equiv_δ_rel6 R hi z ⟨d.1 - (2 * n + 6), by omega⟩ ⟨0, by rcases hi with rfl | rfl <;> decide⟩

/-- Master `w0SDR.p 2` evaluation formula for `i = m + 2`, `j ≤ 2`. -/
lemma w0SDR_p_δ_succ2_le2 {m j : ℕ} (hj : j ≤ 2) (z : RestX R (m + 2) j 1)
    (t : Fin (2 * j + 5)) (r : Fin (m + 1)) :
    (w0SDR R (m + 2) j).p 2 ((layerFSplitEquiv R (m + 2) j 2 ((splitRest R (m + 2) j).δ 1 z)).2.1) ⟨rfl⟩ t r =
      (if h : t.1 < j + 4 then -((p1AVal (p1VarD (restToP1Var R (m + 2) j 1 z)) (pA R (.rel7S false) rfl) (pSrcVec0 R (m + 2) r) 7).1 ⟨t.1, h⟩) else 0) +
      (if h : 0 < t.1 ∧ t.1 - 1 < j + 4 then (p1AVal (p1VarD (restToP1Var R (m + 2) j 1 z)) (pA R (.rel7S true) rfl) (pSrcVec0 R (m + 2) r) 7).1 ⟨t.1 - 1, h.2⟩ else 0) +
      (if 2 * j ≤ t.1 then
        match t.1 - 2 * j with
        | 0 => (p1AVal (p1VarD (restToP1Var R (m + 2) j 1 z)) (pA R (.rel6S 0) rfl) (pSrcVec0 R (m + 2) r) 5).1 0
        | 1 => (p1AVal (p1VarD (restToP1Var R (m + 2) j 1 z)) (pA R (.rel6S 1) rfl) (pSrcVec0 R (m + 2) r) 5).1 0
        | 2 => -((p1AVal (p1VarD (restToP1Var R (m + 2) j 1 z)) (pA R (.rel6S 4) rfl) (pSrcVec0 R (m + 2) r) 5).1 0)
        | 3 => -((p1AVal (p1VarD (restToP1Var R (m + 2) j 1 z)) (pA R (.rel6S 2) rfl) (pSrcVec0 R (m + 2) r) 5).1 0)
        | 4 => -((p1AVal (p1VarD (restToP1Var R (m + 2) j 1 z)) (pA R (.rel6S 3) rfl) (pSrcVec0 R (m + 2) r) 5).1 0)
        | _ => 0
       else 0) := by
  have hw0 : (w0SDR R (m + 2) j).p 2 ((layerFSplitEquiv R (m + 2) j 2 ((splitRest R (m + 2) j).δ 1 z)).2.1) ⟨rfl⟩ t r =
      (w0SDR_le2 R (m + 2) j hj).p 2 ((layerFSplitEquiv R (m + 2) j 2 ((splitRest R (m + 2) j).δ 1 z)).2.1) ⟨rfl⟩ t r := by
    rcases j with _ | _ | _ | _ <;> first | omega | rfl
  rw [hw0]
  have hpi : (w0SDR_le2 R (m + 2) j hj).p 2 ((layerFSplitEquiv R (m + 2) j 2 ((splitRest R (m + 2) j).δ 1 z)).2.1) ⟨rfl⟩ t r =
      (if h : t.1 < j + 4 then -(hom2FromP0Equiv R (m + 2) (j + 4) (-2) 2 ((splitRest R (m + 2) j).δ 1 z ⟨⟨.rel7S false, rfl⟩, rfl⟩) ⟨rfl⟩ r ⟨t.1, h⟩) else 0) +
      (if h : 0 < t.1 ∧ t.1 - 1 < j + 4 then hom2FromP0Equiv R (m + 2) (j + 4) (-2) 2 ((splitRest R (m + 2) j).δ 1 z ⟨⟨.rel7S true, rfl⟩, rfl⟩) ⟨rfl⟩ r ⟨t.1 - 1, h.2⟩ else 0) +
      (if 2 * j ≤ t.1 then
        match t.1 - 2 * j with
        | 0 => hom2FromP0Equiv R (m + 2) 1 (-2) 2 ((splitRest R (m + 2) j).δ 1 z ⟨⟨.rel6S 0, rfl⟩, rfl⟩) ⟨rfl⟩ r 0
        | 1 => hom2FromP0Equiv R (m + 2) 1 (-2) 2 ((splitRest R (m + 2) j).δ 1 z ⟨⟨.rel6S 1, rfl⟩, rfl⟩) ⟨rfl⟩ r 0
        | 2 => -(hom2FromP0Equiv R (m + 2) 1 (-2) 2 ((splitRest R (m + 2) j).δ 1 z ⟨⟨.rel6S 4, rfl⟩, rfl⟩) ⟨rfl⟩ r 0)
        | 3 => -(hom2FromP0Equiv R (m + 2) 1 (-2) 2 ((splitRest R (m + 2) j).δ 1 z ⟨⟨.rel6S 2, rfl⟩, rfl⟩) ⟨rfl⟩ r 0)
        | 4 => -(hom2FromP0Equiv R (m + 2) 1 (-2) 2 ((splitRest R (m + 2) j).δ 1 z ⟨⟨.rel6S 3, rfl⟩, rfl⟩) ⟨rfl⟩ r 0)
        | _ => 0
       else 0) := rfl
  rw [hpi]
  have hr6 : ∀ k : Fin 5, hom2FromP0Equiv R (m + 2) 1 (-2) 2 ((splitRest R (m + 2) j).δ 1 z ⟨⟨.rel6S k, rfl⟩, rfl⟩) ⟨rfl⟩ r 0 =
      (p1AVal (p1VarD (restToP1Var R (m + 2) j 1 z)) (pA R (.rel6S k) rfl) (pSrcVec0 R (m + 2) r) 5).1 0 := fun k ↦
    hom2FromP0Equiv_δ_rel6S R z k r
  have hr7 : ∀ (isX : Bool) (u : Fin (j + 4)),
      hom2FromP0Equiv R (m + 2) (j + 4) (-2) 2 ((splitRest R (m + 2) j).δ 1 z ⟨⟨.rel7S isX, rfl⟩, rfl⟩) ⟨rfl⟩ r u =
      (p1AVal (p1VarD (restToP1Var R (m + 2) j 1 z)) (pA R (.rel7S isX) rfl) (pSrcVec0 R (m + 2) r) 7).1 u := fun isX u ↦
    hom2FromP0Equiv_δ_rel7S R z isX r u
  simp only [hr6, hr7]

/-- Master `w0SDR.p 2` evaluation formula for `i = m + 2`, `j = n + 3`. -/
lemma w0SDR_p_δ_succ2_ge3 {m n : ℕ} (z : RestX R (m + 2) (n + 3) 1)
    (t : Fin (2 * (n + 3) + 5)) (r : Fin (m + 1)) :
    (w0SDR R (m + 2) (n + 3)).p 2 ((layerFSplitEquiv R (m + 2) (n + 3) 2 ((splitRest R (m + 2) (n + 3)).δ 1 z)).2.1) ⟨rfl⟩ t r =
      let f := restToP1Var R (m + 2) (n + 3) 1 z
      let s6 (k : Fin 5) := (p1AVal (p1VarD f) (pA R (.rel6S k) rfl) (pSrcVec0 R (m + 2) r) 5).1 0
      let sT (u : Fin (n + 7)) := (p1AVal (p1VarD f) (pA R (.rel7S true) rfl) (pSrcVec0 R (m + 2) r) 7).1 u
      let sF (u : Fin (n + 7)) := (p1AVal (p1VarD f) (pA R (.rel7S false) rfl) (pSrcVec0 R (m + 2) r) 7).1 u
      let r0 (k : Fin n) := (p1AVal (p1VarD f) (aiotaR0 R) (pSrcVec0 R (m + 2) r) 3).2 k
      let rX (k : Fin n) := (p1AVal (p1VarD f) (aiotaRX R) (pSrcVec0 R (m + 2) r) 3).2 k
      let rY (k : Fin n) := (p1AVal (p1VarD f) (aiotaRY R) (pSrcVec0 R (m + 2) r) 3).2 k
      if h1 : t.1 < n + 6 then
        -(sF ⟨t.1, by omega⟩) + (if h0 : 0 < t.1 then sT ⟨t.1 - 1, by omega⟩ else 0)
      else if h2 : t.1 = n + 6 then
        -(sF ⟨n + 6, by omega⟩) + sT ⟨n + 5, by omega⟩ -
          (if hn : n = 0 then -(s6 0) else rY ⟨n - 1, by omega⟩)
      else if h3 : t.1 < 2 * n + 7 then
        let k := 2 * n + 6 - t.1
        r0 ⟨k, by omega⟩ -
          (if hk : k = 0 then -(s6 0) else rY ⟨k - 1, by omega⟩) +
          (if hk1 : k + 1 < n then rX ⟨k + 1, hk1⟩ else sT ⟨n + 6, by omega⟩)
      else if _h4 : t.1 = 2 * n + 7 then
        s6 1 + (if hn : n = 0 then sT ⟨6, by omega⟩ else rX ⟨0, by omega⟩)
      else if _h5 : t.1 = 2 * n + 8 then -(s6 4)
      else if _h6 : t.1 = 2 * n + 9 then -(s6 2)
      else -(s6 3) := by
  dsimp only
  have hr6 : ∀ k : Fin 5, hom2FromP0Equiv R (m + 2) 1 (-2) 2
      ((splitRest R (m + 2) (n + 3)).δ 1 z ⟨⟨.rel6S k, rfl⟩, rfl⟩) ⟨rfl⟩ r 0 =
      (p1AVal (p1VarD (restToP1Var R (m + 2) (n + 3) 1 z)) (pA R (.rel6S k) rfl) (pSrcVec0 R (m + 2) r) 5).1 0 :=
    fun k ↦ hom2FromP0Equiv_δ_rel6S R z k r
  have hr7T : ∀ u : Fin (n + 7), hom2FromP0Equiv R (m + 2) (n + 7) (-2) 2
      ((splitRest R (m + 2) (n + 3)).δ 1 z ⟨⟨.rel7S true, rfl⟩, rfl⟩) ⟨rfl⟩ r u =
      (p1AVal (p1VarD (restToP1Var R (m + 2) (n + 3) 1 z)) (pA R (.rel7S true) rfl) (pSrcVec0 R (m + 2) r) 7).1 u :=
    fun u ↦ hom2FromP0Equiv_δ_rel7S R z true r u
  have hr7F : ∀ u : Fin (n + 7), hom2FromP0Equiv R (m + 2) (n + 7) (-2) 2
      ((splitRest R (m + 2) (n + 3)).δ 1 z ⟨⟨.rel7S false, rfl⟩, rfl⟩) ⟨rfl⟩ r u =
      (p1AVal (p1VarD (restToP1Var R (m + 2) (n + 3) 1 z)) (pA R (.rel7S false) rfl) (pSrcVec0 R (m + 2) r) 7).1 u :=
    fun u ↦ hom2FromP0Equiv_δ_rel7S R z false r u
  have hiR0 : ∀ k : Fin n, hom2FromP0Deg1Equiv R (m + 2) n (-1) 2
      ((layerFSplitEquiv R (m + 2) (n + 3) 2 ((splitRest R (m + 2) (n + 3)).δ 1 z)).2.1.2.1.1) ⟨rfl⟩ r k =
      (p1AVal (p1VarD (restToP1Var R (m + 2) (n + 3) 1 z)) (aiotaR0 R) (pSrcVec0 R (m + 2) r) 3).2 k :=
    fun k ↦ hom2FromP0Deg1Equiv_δ_iotaR0 R z r k
  have hiRX : ∀ k : Fin n, hom2FromP0Deg1Equiv R (m + 2) n (-1) 2
      ((layerFSplitEquiv R (m + 2) (n + 3) 2 ((splitRest R (m + 2) (n + 3)).δ 1 z)).2.1.2.1.2.1) ⟨rfl⟩ r k =
      (p1AVal (p1VarD (restToP1Var R (m + 2) (n + 3) 1 z)) (aiotaRX R) (pSrcVec0 R (m + 2) r) 3).2 k :=
    fun k ↦ hom2FromP0Deg1Equiv_δ_iotaRX R z r k
  have hiRY : ∀ k : Fin n, hom2FromP0Deg1Equiv R (m + 2) n (-1) 2
      ((layerFSplitEquiv R (m + 2) (n + 3) 2 ((splitRest R (m + 2) (n + 3)).δ 1 z)).2.1.2.1.2.2) ⟨rfl⟩ r k =
      (p1AVal (p1VarD (restToP1Var R (m + 2) (n + 3) 1 z)) (aiotaRY R) (pSrcVec0 R (m + 2) r) 3).2 k :=
    fun k ↦ hom2FromP0Deg1Equiv_δ_iotaRY R z r k
  change (if h1 : t.1 < n + 6 then
      -(hom2FromP0Equiv R (m + 2) (n + 7) (-2) 2 ((splitRest R (m + 2) (n + 3)).δ 1 z ⟨⟨.rel7S false, rfl⟩, rfl⟩) ⟨rfl⟩ r ⟨t.1, by omega⟩) +
      (if h0 : 0 < t.1 then hom2FromP0Equiv R (m + 2) (n + 7) (-2) 2 ((splitRest R (m + 2) (n + 3)).δ 1 z ⟨⟨.rel7S true, rfl⟩, rfl⟩) ⟨rfl⟩ r ⟨t.1 - 1, by omega⟩ else 0)
    else if h2 : t.1 = n + 6 then
      -(hom2FromP0Equiv R (m + 2) (n + 7) (-2) 2 ((splitRest R (m + 2) (n + 3)).δ 1 z ⟨⟨.rel7S false, rfl⟩, rfl⟩) ⟨rfl⟩ r ⟨n + 6, by omega⟩) +
      hom2FromP0Equiv R (m + 2) (n + 7) (-2) 2 ((splitRest R (m + 2) (n + 3)).δ 1 z ⟨⟨.rel7S true, rfl⟩, rfl⟩) ⟨rfl⟩ r ⟨n + 5, by omega⟩ -
        (if hn : n = 0 then -(hom2FromP0Equiv R (m + 2) 1 (-2) 2 ((splitRest R (m + 2) (n + 3)).δ 1 z ⟨⟨.rel6S 0, rfl⟩, rfl⟩) ⟨rfl⟩ r 0)
         else hom2FromP0Deg1Equiv R (m + 2) n (-1) 2 ((layerFSplitEquiv R (m + 2) (n + 3) 2 ((splitRest R (m + 2) (n + 3)).δ 1 z)).2.1.2.1.2.2) ⟨rfl⟩ r ⟨n - 1, by omega⟩)
    else if h3 : t.1 < 2 * n + 7 then
      let k := 2 * n + 6 - t.1
      hom2FromP0Deg1Equiv R (m + 2) n (-1) 2 ((layerFSplitEquiv R (m + 2) (n + 3) 2 ((splitRest R (m + 2) (n + 3)).δ 1 z)).2.1.2.1.1) ⟨rfl⟩ r ⟨k, by omega⟩ -
        (if hk : k = 0 then -(hom2FromP0Equiv R (m + 2) 1 (-2) 2 ((splitRest R (m + 2) (n + 3)).δ 1 z ⟨⟨.rel6S 0, rfl⟩, rfl⟩) ⟨rfl⟩ r 0)
         else hom2FromP0Deg1Equiv R (m + 2) n (-1) 2 ((layerFSplitEquiv R (m + 2) (n + 3) 2 ((splitRest R (m + 2) (n + 3)).δ 1 z)).2.1.2.1.2.2) ⟨rfl⟩ r ⟨k - 1, by omega⟩) +
        (if hk1 : k + 1 < n then hom2FromP0Deg1Equiv R (m + 2) n (-1) 2 ((layerFSplitEquiv R (m + 2) (n + 3) 2 ((splitRest R (m + 2) (n + 3)).δ 1 z)).2.1.2.1.2.1) ⟨rfl⟩ r ⟨k + 1, hk1⟩
         else hom2FromP0Equiv R (m + 2) (n + 7) (-2) 2 ((splitRest R (m + 2) (n + 3)).δ 1 z ⟨⟨.rel7S true, rfl⟩, rfl⟩) ⟨rfl⟩ r ⟨n + 6, by omega⟩)
    else if h4 : t.1 = 2 * n + 7 then
      hom2FromP0Equiv R (m + 2) 1 (-2) 2 ((splitRest R (m + 2) (n + 3)).δ 1 z ⟨⟨.rel6S 1, rfl⟩, rfl⟩) ⟨rfl⟩ r 0 +
        (if hn : n = 0 then hom2FromP0Equiv R (m + 2) (n + 7) (-2) 2 ((splitRest R (m + 2) (n + 3)).δ 1 z ⟨⟨.rel7S true, rfl⟩, rfl⟩) ⟨rfl⟩ r ⟨6, by omega⟩
         else hom2FromP0Deg1Equiv R (m + 2) n (-1) 2 ((layerFSplitEquiv R (m + 2) (n + 3) 2 ((splitRest R (m + 2) (n + 3)).δ 1 z)).2.1.2.1.2.1) ⟨rfl⟩ r ⟨0, by omega⟩)
    else if h5 : t.1 = 2 * n + 8 then
      -(hom2FromP0Equiv R (m + 2) 1 (-2) 2 ((splitRest R (m + 2) (n + 3)).δ 1 z ⟨⟨.rel6S 4, rfl⟩, rfl⟩) ⟨rfl⟩ r 0)
    else if h6 : t.1 = 2 * n + 9 then
      -(hom2FromP0Equiv R (m + 2) 1 (-2) 2 ((splitRest R (m + 2) (n + 3)).δ 1 z ⟨⟨.rel6S 2, rfl⟩, rfl⟩) ⟨rfl⟩ r 0)
    else
      -(hom2FromP0Equiv R (m + 2) 1 (-2) 2 ((splitRest R (m + 2) (n + 3)).δ 1 z ⟨⟨.rel6S 3, rfl⟩, rfl⟩) ⟨rfl⟩ r 0)) = _
  simp only [hr6, hr7T, hr7F, hiR0, hiRX, hiRY]

/-! ## Section 2: Part E — `(fSDR.p 2 ∘ δ_F 1) (cocycleE e) = - smallD1 (0, 0, e)` -/

private lemma p1VVal_cocycleE_zero (i j : ℕ) (e : R) :
    p1VVal (restToP1Var R i j 1 (cocycleE R i j e)) = 0 := by
  apply LinearMap.ext; intro v; funext w
  change p1VVal (coordToP1Var R i j 1
    ((fullCoordSplitEquiv R i j 1).symm (((0, 0), (layerGSplitEEquiv R i j 1).symm (0, fun _ ↦ e)), 0))) v w = 0
  rw [p1VVal_coordToP1Var]
  have hv : ((fullCoordSplitEquiv R i j 1).symm (((0, 0), (layerGSplitEEquiv R i j 1).symm (0, fun _ ↦ e)), 0)).1 w = 0 := rfl
  rw [hv, Hom2.toLM_zero, LinearMap.zero_apply]

private lemma p1AVal_cocycleE_ne_g (i j : ℕ) (e : R) (l : P1Label) (hl0 : l.isPin = false)
    (hng : l ≠ .g) :
    ∀ x, p1AVal (restToP1Var R i j 1 (cocycleE R i j e)) (pA R (withPin := false) l hl0) x = 0 := by
  intro x
  change p1AVal (coordToP1Var R i j 1
    ((fullCoordSplitEquiv R i j 1).symm (((0, 0), (layerGSplitEEquiv R i j 1).symm (0, fun _ ↦ e)), 0)))
    (pA R (withPin := false) l hl0) x = 0
  rw [p1AVal_coordToP1Var]
  have hzero : ((fullCoordSplitEquiv R i j 1).symm
      (((0, 0), (layerGSplitEEquiv R i j 1).symm (0, fun _ ↦ e)), 0)).2 ⟨l, hl0⟩ = 0 := by
    have hle : labelLayer l ≤ 3 := by cases l <;> simp only [labelLayer] <;> omega
    by_cases h0 : labelLayer l = 0
    · exact fullCoordSplitEquiv_symm_snd_0 R _ ⟨l, hl0⟩ h0
    · by_cases h1 : labelLayer l = 1
      · exact fullCoordSplitEquiv_symm_snd_1 R _ ⟨l, hl0⟩ h1
      · by_cases h2 : labelLayer l = 2
        · rw [fullCoordSplitEquiv_symm_snd_2 R _ ⟨l, hl0⟩ h2]
          change ((layerGSplitEEquiv R i j 1).symm (0, fun _ ↦ e)).2 ⟨⟨l, hl0⟩, h2⟩ = 0
          dsimp only [layerGSplitEEquiv, LinearEquiv.coe_symm_mk]
          simp [hng]
        · have h3 : labelLayer l = 3 := by omega
          exact fullCoordSplitEquiv_symm_snd_3 R _ ⟨l, hl0⟩ h3
  rw [hzero, Hom2.toLM_zero, LinearMap.zero_apply]
  funext w; by_cases hw : w = l.src
  · subst hw; simp [singleV]
  · simp [singleV, hw]

private lemma p1AVal_cocycleE_g (i j : ℕ) (e : R) (x : (graphRaw R i).Carrier) :
    p1AVal (restToP1Var R i j 1 (cocycleE R i j e)) (ag R) x =
      singleV R (graphRaw R j) 5 (e • (x 4).1, 0) := by
  change p1AVal (coordToP1Var R i j 1
    ((fullCoordSplitEquiv R i j 1).symm (((0, 0), (layerGSplitEEquiv R i j 1).symm (0, fun _ ↦ e)), 0)))
    (pA R (withPin := false) .g rfl) x = _
  rw [p1AVal_coordToP1Var]
  rw [fullCoordSplitEquiv_symm_snd_2 R _ ⟨.g, rfl⟩ rfl]
  congr 1
  change (((layerGSplitEEquiv R i j 1).symm (0, fun _ ↦ e)).2 ⟨⟨.g, rfl⟩, rfl⟩).toLM (x 4) = (e • (x 4).1, 0)
  dsimp only [layerGSplitEEquiv, LinearEquiv.coe_symm_mk, Hom2.toLM, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [↓reduceDIte, sub_self, Prod.snd_zero, Pi.zero_apply, zero_add]
  refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0)
  fin_cases r
  change (∑ k : Fin 1, (x 4).1 k • e) = e * (x 4).1 0
  simp [mul_comm]

/-- Action of `a * ag * b` under `p1AVal (cocycleE e)` when neither `a` nor `b` contains `.g`. -/
private lemma p1AVal_cocycleE_sandwich (i j : ℕ) (e : R)
    (a b : pathAlgebra R (P1V false))
    (ha : ∀ x, p1AVal (restToP1Var R i j 1 (cocycleE R i j e)) a x = 0)
    (hb : ∀ x, p1AVal (restToP1Var R i j 1 (cocycleE R i j e)) b x = 0)
    (x : (graphRaw R i).Carrier) :
    p1AVal (restToP1Var R i j 1 (cocycleE R i j e)) (a * ag R * b) x =
      ((graphRaw R j).action false b).unop
        (singleV R (graphRaw R j) 5 (e • ((((graphRaw R i).action false a).unop x) 4).1, 0)) := by
  rw [p1AVal_mul_path, hb, zero_add, p1AVal_mul_path, ha, map_zero, add_zero, p1AVal_cocycleE_g]

private lemma p1AVal_cocycleE_right_g (i j : ℕ) (e : R)
    (a : pathAlgebra R (P1V false))
    (ha : ∀ x, p1AVal (restToP1Var R i j 1 (cocycleE R i j e)) a x = 0)
    (x : (graphRaw R i).Carrier) :
    p1AVal (restToP1Var R i j 1 (cocycleE R i j e)) (a * ag R) x =
      singleV R (graphRaw R j) 5 (e • ((((graphRaw R i).action false a).unop x) 4).1, 0) := by
  rw [p1AVal_mul_path, ha, map_zero, add_zero, p1AVal_cocycleE_g]

/-- Action of `pa0 / pa1 / pb0 / pb1` on `pSrcVec1 R i 0` for `i = 0, 1`. -/
private lemma graphRaw_pab_on_pSrcVec1 (i : ℕ) (hi : i = 0 ∨ i = 1) :
    ((((graphRaw R i).action false (pa0 R)).unop (pSrcVec1 R i ⟨0, by rcases hi with rfl | rfl <;> decide⟩) 4).1 0 = 1) ∧
    ((((graphRaw R i).action false (pa1 R)).unop (pSrcVec1 R i ⟨0, by rcases hi with rfl | rfl <;> decide⟩) 4).1 0 = 0) ∧
    ((((graphRaw R i).action false (pb0 R)).unop (pSrcVec1 R i ⟨0, by rcases hi with rfl | rfl <;> decide⟩) 4).1 0 = if i = 0 then 1 else 0) ∧
    ((((graphRaw R i).action false (pb1 R)).unop (pSrcVec1 R i ⟨0, by rcases hi with rfl | rfl <;> decide⟩) 4).1 0 = if i = 1 then 1 else 0) ∧
    ((((graphRaw R i).action false (aM R)).unop (pSrcVec1 R i ⟨0, by rcases hi with rfl | rfl <;> decide⟩) 4).1 0 = 0) ∧
    ((((graphRaw R i).action false (aN R)).unop (pSrcVec1 R i ⟨0, by rcases hi with rfl | rfl <;> decide⟩) 4).1 0 = 0) := by
  have hact_mul : ∀ (a b : pathAlgebra R (P1V false)) (x : (graphRaw R i).Carrier),
      ((graphRaw R i).action false (a * b)).unop x =
        ((graphRaw R i).action false b).unop (((graphRaw R i).action false a).unop x) := fun a b x ↦ by
    rw [map_mul, MulOpposite.unop_mul]; rfl
  have hact_pA : ∀ (l : P1Label) (hl0 : l.isPin = false) (x : (graphRaw R i).Carrier),
      ((graphRaw R i).action false (pA R (withPin := false) l hl0)).unop x = (graphRaw R i).labelEnd l x :=
    fun l hl0 x ↦ congrArg (fun f : Module.End R _ ↦ f x) ((graphRaw R i).action_ofArrow false (mkA (withPin := false) l hl0))
  rcases hi with rfl | rfl
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [pa0]; rw [hact_mul, hact_mul, hact_pA, hact_pA, hact_pA]
      rw [(graphRaw R 0).labelEnd_apply_self]; dsimp [graphAct00, mkLM, pSrcVec1]
      rw [(graphRaw R 0).labelEnd_apply_self]; dsimp [graphAct00, mkLM]
      rw [(graphRaw R 0).labelEnd_apply_self]; dsimp [graphAct00, mkLM]
      rw [singleV_apply_self]; simp
    · dsimp only [pa1]; rw [hact_mul, hact_mul, hact_pA, hact_pA, hact_pA]
      rw [(graphRaw R 0).labelEnd_apply_self]; dsimp [graphAct00, mkLM, pSrcVec1]
      rw [(graphRaw R 0).labelEnd_apply_self]; dsimp [graphAct00, mkLM]
      rw [(graphRaw R 0).labelEnd_apply_self]; dsimp [graphAct00, mkLM]
      rw [singleV_apply_self]; simp
    · dsimp only [pb0]; rw [hact_mul, hact_mul, hact_pA, hact_pA, hact_pA]
      rw [(graphRaw R 0).labelEnd_apply_self]; dsimp [graphAct00, mkLM, pSrcVec1]
      rw [(graphRaw R 0).labelEnd_apply_self]; dsimp [graphAct00, mkLM]
      rw [(graphRaw R 0).labelEnd_apply_self]; dsimp [graphAct00, mkLM]
      rw [singleV_apply_self]; simp
    · dsimp only [pb1]; rw [hact_mul, hact_mul, hact_pA, hact_pA, hact_pA]
      rw [(graphRaw R 0).labelEnd_apply_self]; dsimp [graphAct00, mkLM, pSrcVec1]
      rw [(graphRaw R 0).labelEnd_apply_self]; dsimp [graphAct00, mkLM]
      rw [(graphRaw R 0).labelEnd_apply_self]; dsimp [graphAct00, mkLM]
      rw [singleV_apply_self]; simp
    · rw [hact_pA, (graphRaw R 0).labelEnd_apply_self]; rfl
    · rw [hact_pA, (graphRaw R 0).labelEnd_apply_self]; rfl
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [pa0]; rw [hact_mul, hact_mul, hact_pA, hact_pA, hact_pA]
      rw [(graphRaw R 1).labelEnd_apply_self]; dsimp [graphAct00, mkLM, pSrcVec1]
      rw [(graphRaw R 1).labelEnd_apply_self]; dsimp [graphAct00, mkLM]
      rw [(graphRaw R 1).labelEnd_apply_self]; dsimp [graphAct00, mkLM]
      rw [singleV_apply_self]; simp
    · dsimp only [pa1]; rw [hact_mul, hact_mul, hact_pA, hact_pA, hact_pA]
      rw [(graphRaw R 1).labelEnd_apply_self]; dsimp [graphAct00, mkLM, pSrcVec1]
      rw [(graphRaw R 1).labelEnd_apply_self]; rfl
    · dsimp only [pb0]; rw [hact_mul, hact_mul, hact_pA, hact_pA, hact_pA]
      rw [(graphRaw R 1).labelEnd_apply_self]; dsimp [graphAct00, mkLM, pSrcVec1]
    · dsimp only [pb1]; rw [hact_mul, hact_mul, hact_pA, hact_pA, hact_pA]
      rw [(graphRaw R 1).labelEnd_apply_self]; dsimp [graphAct00, mkLM, pSrcVec1]
      rw [(graphRaw R 1).labelEnd_apply_self]; dsimp [graphAct00, mkLM]
      rw [(graphRaw R 1).labelEnd_apply_self]; dsimp [graphAct00, mkLM]
      rw [singleV_apply_self]; simp
    · rw [hact_pA, (graphRaw R 1).labelEnd_apply_self]; rfl
    · rw [hact_pA, (graphRaw R 1).labelEnd_apply_self]; rfl

/-- Action of `spa0/1/2`, `spb0/1/2`, `xP * pb0`, `yP * pb1`, `aMR`, `aNR` on `pSrcVec0 R (m + 2) r`. -/
private lemma graphRaw_spab_on_pSrcVec0 (m : ℕ) (r : Fin (m + 1)) :
    ((((graphRaw R (m + 2)).action false (spa0 R)).unop (pSrcVec0 R (m + 2) r) 4).1 0 = if r.1 = 0 then 1 else 0) ∧
    ((((graphRaw R (m + 2)).action false (spa1 R)).unop (pSrcVec0 R (m + 2) r) 4).1 0 = 0) ∧
    ((((graphRaw R (m + 2)).action false (spa2 R)).unop (pSrcVec0 R (m + 2) r) 4).1 0 = 0) ∧
    ((((graphRaw R (m + 2)).action false (spb0 R)).unop (pSrcVec0 R (m + 2) r) 4).1 0 = 0) ∧
    ((((graphRaw R (m + 2)).action false (spb1 R)).unop (pSrcVec0 R (m + 2) r) 4).1 0 = 0) ∧
    ((((graphRaw R (m + 2)).action false (spb2 R)).unop (pSrcVec0 R (m + 2) r) 4).1 0 = if r.1 = m then -1 else 0) ∧
    ((((graphRaw R (m + 2)).action false (xP R * pb0 R)).unop (pSrcVec0 R (m + 2) r) 4).1 0 = 0) ∧
    ((((graphRaw R (m + 2)).action false (yP R * pb1 R)).unop (pSrcVec0 R (m + 2) r) 4).1 0 = 0) ∧
    (∀ isX, (((graphRaw R (m + 2)).action false (aMR R isX)).unop (pSrcVec0 R (m + 2) r) 4).1 0 = 0) ∧
    (∀ isX, (((graphRaw R (m + 2)).action false (aNR R isX)).unop (pSrcVec0 R (m + 2) r) 4).1 0 = 0) := by
  have hact_mul : ∀ (a b : pathAlgebra R (P1V false)) (x : (graphRaw R (m + 2)).Carrier),
      ((graphRaw R (m + 2)).action false (a * b)).unop x =
        ((graphRaw R (m + 2)).action false b).unop (((graphRaw R (m + 2)).action false a).unop x) := fun a b x ↦ by
    rw [map_mul, MulOpposite.unop_mul]; rfl
  have hact_add : ∀ (a b : pathAlgebra R (P1V false)) (x : (graphRaw R (m + 2)).Carrier),
      ((graphRaw R (m + 2)).action false (a + b)).unop x =
        ((graphRaw R (m + 2)).action false a).unop x + ((graphRaw R (m + 2)).action false b).unop x := fun a b x ↦ by
    rw [map_add, MulOpposite.unop_add]; rfl
  have hact_neg : ∀ (a : pathAlgebra R (P1V false)) (x : (graphRaw R (m + 2)).Carrier),
      ((graphRaw R (m + 2)).action false (-a)).unop x = -(((graphRaw R (m + 2)).action false a).unop x) := fun a x ↦ by
    rw [map_neg, MulOpposite.unop_neg]; rfl
  have hact_pA : ∀ (l : P1Label) (hl0 : l.isPin = false) (x : (graphRaw R (m + 2)).Carrier),
      ((graphRaw R (m + 2)).action false (pA R (withPin := false) l hl0)).unop x = (graphRaw R (m + 2)).labelEnd l x :=
    fun l hl0 x ↦ congrArg (fun f : Module.End R _ ↦ f x) ((graphRaw R (m + 2)).action_ofArrow false (mkA (withPin := false) l hl0))
  rcases m with _ | m'
  · -- i = 2 (`r = 0`)
    fin_cases r
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [spa0]; rw [hact_add, hact_mul, hact_mul, hact_mul, hact_pA, hact_pA, hact_pA, hact_pA, hact_pA]
      simp [P1ZeroDiffRaw.labelEnd, singleV, graphAct00, graphAct10, graphAct11, mkLM, pSrcVec0]
    · dsimp only [spa1]; rw [hact_add, hact_neg, hact_mul, hact_mul, hact_mul, hact_pA, hact_pA, hact_pA, hact_pA, hact_pA]
      simp [P1ZeroDiffRaw.labelEnd, singleV, graphAct00, graphAct10, graphAct11, mkLM, pSrcVec0]
    · dsimp only [spa2]; rw [hact_add, hact_add, hact_neg, hact_mul, hact_mul, hact_mul, hact_mul, hact_mul,
        hact_pA, hact_pA, hact_pA, hact_pA, hact_pA, hact_pA, hact_pA, hact_pA]
      simp [P1ZeroDiffRaw.labelEnd, singleV, graphAct00, graphAct10, graphAct11, mkLM, pSrcVec0]
    · dsimp only [spb0]; rw [hact_add, hact_mul, hact_mul, hact_mul, hact_pA, hact_pA, hact_pA, hact_pA, hact_pA]
      simp [P1ZeroDiffRaw.labelEnd, singleV, graphAct00, graphAct10, graphAct11, mkLM, pSrcVec0]
    · dsimp only [spb1]; rw [hact_add, hact_neg, hact_mul, hact_mul, hact_mul, hact_pA, hact_pA, hact_pA, hact_pA, hact_pA]
      simp [P1ZeroDiffRaw.labelEnd, singleV, graphAct00, graphAct10, graphAct11, mkLM, pSrcVec0]
    · dsimp only [spb2]; rw [hact_add, hact_add, hact_neg, hact_mul, hact_mul, hact_mul, hact_mul, hact_mul,
        hact_pA, hact_pA, hact_pA, hact_pA, hact_pA, hact_pA, hact_pA, hact_pA]
      simp [P1ZeroDiffRaw.labelEnd, singleV, graphAct00, graphAct10, graphAct11, mkLM, pSrcVec0]
    · dsimp only [pb0]; rw [hact_mul, hact_mul, hact_mul, hact_pA, hact_pA, hact_pA, hact_pA]
      simp [P1ZeroDiffRaw.labelEnd, singleV, graphAct00, graphAct11, pSrcVec0]
    · dsimp only [pb1]; rw [hact_mul, hact_mul, hact_mul, hact_pA, hact_pA, hact_pA, hact_pA]
      simp [P1ZeroDiffRaw.labelEnd, singleV, graphAct00, graphAct11, pSrcVec0]
    · intro isX; rw [hact_pA, (graphRaw R 2).labelEnd_apply_self]; rfl
    · intro isX; rw [hact_pA, (graphRaw R 2).labelEnd_apply_self]; rfl
  · -- i = m' + 3 (`h0 = 0`, `h1 = id` on deg 1, `aaR 0` picks `r = 0`, `abR 3` picks `r = m' + 1` with `-1`)
    have hh0_zero : ∀ x : (graphRaw R (m' + 3)).Carrier,
        ((graphRaw R (m' + 3)).action false (ah0 R)).unop x = 0 := fun x ↦ by
      rw [hact_pA]; funext w
      by_cases hw : w = 3
      · subst hw; rw [(graphRaw R (m' + 3)).labelEnd_apply_self]; rfl
      · rw [(graphRaw R (m' + 3)).labelEnd_apply_ne hw]; rfl
    have hxP_act : ((graphRaw R (m' + 3)).action false (xP R * ah1 R)).unop (pSrcVec0 R (m' + 3) r) =
        if h : r.1 < m' + 1 then singleV R (graphRaw R (m' + 3)) 2 (0, Pi.single (⟨r.1, h⟩ : Fin (m' + 1)) (1 : R)) else 0 := by
      rw [hact_mul, hact_pA, hact_pA]; funext w
      by_cases hw : w = 2
      · subst hw; rw [(graphRaw R (m' + 3)).labelEnd_apply_self, (graphRaw R (m' + 3)).labelEnd_apply_self]
        dsimp only [pSrcVec0, graphAct00, graphAct11, P1Label.deg, P1Label.src, P1Label.tgt, ↓reduceDIte]
        rw [singleV_apply_self]
        by_cases h : r.1 < m' + 1
        · simp only [h, ↓reduceDIte]; rw [singleV_apply_self]
          refine Prod.ext (funext fun _ ↦ rfl) (funext fun k ↦ ?_)
          change dualMulX R (m' + 1) (Pi.single r (1 : R)) k = Pi.single (M := fun _ : Fin (m' + 1) ↦ R) ⟨r.1, h⟩ 1 k
          simp only [dualMulX, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, Fin.ext_iff, Fin.val_castSucc]
        · simp only [h, ↓reduceDIte]
          refine Prod.ext (funext fun _ ↦ rfl) (funext fun k ↦ ?_)
          change dualMulX R (m' + 1) (Pi.single r (1 : R)) k = 0
          simp only [dualMulX, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, Fin.ext_iff]
          have hk : k.1 < m' + 1 := k.2
          exact ite_eq_right_iff.mpr (fun heq ↦ by simp only [Fin.val_castSucc] at heq; omega)
      · rw [(graphRaw R (m' + 3)).labelEnd_apply_ne hw]
        by_cases h : r.1 < m' + 1
        · simp only [h, ↓reduceDIte, singleV_apply_ne _ _ hw]
        · simp only [h, ↓reduceDIte]; rfl
    have hyP_act : ((graphRaw R (m' + 3)).action false (yP R * ah1 R)).unop (pSrcVec0 R (m' + 3) r) =
        if h : 0 < r.1 then singleV R (graphRaw R (m' + 3)) 2 (0, Pi.single (⟨r.1 - 1, by have := r.2; omega⟩ : Fin (m' + 1)) (1 : R)) else 0 := by
      rw [hact_mul, hact_pA, hact_pA]; funext w
      by_cases hw : w = 2
      · subst hw; rw [(graphRaw R (m' + 3)).labelEnd_apply_self, (graphRaw R (m' + 3)).labelEnd_apply_self]
        dsimp only [pSrcVec0, graphAct00, graphAct11, P1Label.deg, P1Label.src, P1Label.tgt, ↓reduceDIte]
        rw [singleV_apply_self]
        by_cases h : 0 < r.1
        · simp only [h, ↓reduceDIte]; rw [singleV_apply_self]
          refine Prod.ext (funext fun _ ↦ rfl) (funext fun k ↦ ?_)
          change dualMulY R (m' + 1) (Pi.single r (1 : R)) k = Pi.single (M := fun _ : Fin (m' + 1) ↦ R) ⟨r.1 - 1, by have := r.2; omega⟩ 1 k
          simp only [dualMulY, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, Fin.ext_iff, Fin.val_succ]
          split_ifs <;> first | rfl | omega
        · simp only [h, ↓reduceDIte]
          refine Prod.ext (funext fun _ ↦ rfl) (funext fun k ↦ ?_)
          change dualMulY R (m' + 1) (Pi.single r (1 : R)) k = 0
          simp only [dualMulY, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, Fin.ext_iff]
          exact ite_eq_right_iff.mpr (fun heq ↦ by simp only [Fin.val_succ] at heq; omega)
      · rw [(graphRaw R (m' + 3)).labelEnd_apply_ne hw]
        by_cases h : 0 < r.1
        · simp only [h, ↓reduceDIte, singleV_apply_ne _ _ hw]
        · simp only [h, ↓reduceDIte]; rfl
    have haR_zero : ∀ k : Fin 4, k.1 ≠ 0 →
        ∀ x : (graphRaw R (m' + 3)).Carrier, (((graphRaw R (m' + 3)).action false (aaR R k)).unop x 4).1 0 = 0 := by
      intro k hk x; rw [hact_pA, (graphRaw R (m' + 3)).labelEnd_apply_self]
      dsimp only [graphAct10, P1Label.deg, ↓reduceDIte]; simp [hk]
    have hbR_zero : ∀ k : Fin 4, k.1 ≠ 3 →
        ∀ x : (graphRaw R (m' + 3)).Carrier, (((graphRaw R (m' + 3)).action false (abR R k)).unop x 4).1 0 = 0 := by
      intro k hk x; rw [hact_pA, (graphRaw R (m' + 3)).labelEnd_apply_self]
      dsimp only [graphAct10, P1Label.deg, ↓reduceDIte]; simp [hk]
    have ha_zero : ∀ (w : Fin 3) (k : Fin 3) (x : (graphRaw R (m' + 3)).Carrier),
        (((graphRaw R (m' + 3)).action false (pA R (.abv w k) rfl)).unop x 4).1 0 = 0 := by
      intro w k x; rw [hact_pA, (graphRaw R (m' + 3)).labelEnd_apply_self]
      fin_cases w <;> rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [spa0]; rw [hact_add, hact_mul, hh0_zero, map_zero, zero_add, hact_mul, hxP_act]
      by_cases h : r.1 < m' + 1
      · simp only [h, ↓reduceDIte]; rw [hact_pA, (graphRaw R (m' + 3)).labelEnd_apply_self]
        dsimp only [graphAct10, mkLM, LinearMap.coe_mk, AddHom.coe_mk, P1Label.deg, ↓reduceDIte]
        rw [singleV_apply_self]
        change (Pi.single (M := fun _ : Fin (m' + 1) ↦ R) ⟨r.1, h⟩ 1) 0 = if r.1 = 0 then 1 else 0
        simp only [Pi.single_apply, Fin.ext_iff, Fin.val_zero]
        split_ifs <;> first | rfl | omega
      · simp only [h, ↓reduceDIte, map_zero, Pi.zero_apply, Prod.fst_zero]
        exact (ite_eq_right_iff.mpr (fun heq ↦ by omega)).symm
    · dsimp only [spa1]; rw [hact_add, hact_neg, hact_mul, hh0_zero, map_zero, neg_zero, zero_add, hact_mul]
      exact haR_zero 1 (by decide) _
    · dsimp only [spa2]; rw [hact_add, hact_add, hact_neg, hact_mul, hh0_zero, map_zero, neg_zero, zero_add]
      change (((graphRaw R (m' + 3)).action false (xP R * ah1 R * aaR R 2)).unop _ 4).1 0 +
        (((graphRaw R (m' + 3)).action false (yP R * ah1 R * aaR R 3)).unop _ 4).1 0 = 0
      rw [hact_mul, haR_zero 2 (by decide), hact_mul, haR_zero 3 (by decide), add_zero]
    · dsimp only [spb0]; rw [hact_add, hact_mul, hh0_zero, map_zero, zero_add, hact_mul]
      exact hbR_zero 0 (by decide) _
    · dsimp only [spb1]; rw [hact_add, hact_neg, hact_mul, hh0_zero, map_zero, neg_zero, zero_add, hact_mul]
      exact hbR_zero 1 (by decide) _
    · dsimp only [spb2]; rw [hact_add, hact_add, hact_neg, hact_mul, hh0_zero, map_zero, neg_zero, zero_add]
      change (((graphRaw R (m' + 3)).action false (xP R * ah1 R * abR R 2)).unop _ 4).1 0 +
        (((graphRaw R (m' + 3)).action false (yP R * ah1 R * abR R 3)).unop _ 4).1 0 = _
      rw [hact_mul, hbR_zero 2 (by decide), zero_add, hact_mul, hyP_act]
      by_cases h : 0 < r.1
      · simp only [h, ↓reduceDIte]; rw [hact_pA, (graphRaw R (m' + 3)).labelEnd_apply_self]
        dsimp only [graphAct10, mkLM, LinearMap.coe_mk, AddHom.coe_mk, P1Label.deg, ↓reduceDIte]
        rw [singleV_apply_self]
        change -(Pi.single (M := fun _ : Fin (m' + 1) ↦ R) ⟨r.1 - 1, by have := r.2; omega⟩ 1 ⟨m', Nat.lt_succ_self m'⟩) =
          if r.1 = m' + 1 then -1 else 0
        simp only [Pi.single_apply, Fin.ext_iff]
        split_ifs <;> first | omega | ring
      · simp only [h, ↓reduceDIte, map_zero, Pi.zero_apply, Prod.fst_zero]
        exact (ite_eq_right_iff.mpr (fun heq ↦ by omega)).symm
    · dsimp only [pb0]; rw [← mul_assoc, hact_mul]; exact ha_zero 1 0 _
    · dsimp only [pb1]; rw [← mul_assoc, hact_mul]; exact ha_zero 1 1 _
    · intro isX; rw [hact_pA, (graphRaw R (m' + 3)).labelEnd_apply_self]; rfl
    · intro isX; rw [hact_pA, (graphRaw R (m' + 3)).labelEnd_apply_self]; rfl

/-- Action of `aq1 k` on `singleV R (graphRaw R j) 5 (e • 1, 0)` evaluated at vertex `6`. -/
private lemma graphRaw_q1_on_5 (j : ℕ) (k : Fin 3) (c : R) (t : Fin (j + 3)) :
    (((graphRaw R j).action false (aq1 R k)).unop (singleV R (graphRaw R j) 5 (fun _ ↦ c, 0)) 6).1 t =
      if t.1 = k.1 then c else 0 := by
  change (((graphRaw R j).action false (ofArrow (k := R) (Q := P1V false)
    (mkA (withPin := false) (.q 1 k) rfl))).unop _ 6).1 t = _
  rw [(graphRaw R j).action_ofArrow]
  change ((graphRaw R j).labelEnd (.q 1 k) (singleV R (graphRaw R j) 5 (fun _ ↦ c, 0)) 6).1 t = _
  rw [(graphRaw R j).labelEnd_apply_self]
  dsimp only [graphAct00, mkLM, LinearMap.coe_mk, AddHom.coe_mk, P1Label.deg, P1Label.tgt]
  rw [singleV_apply_self]; rfl

/-- Action of `aq1 k * xQ` / `aq1 k * yQ` on `singleV R (graphRaw R j) 5 (fun _ ↦ c, 0)` at vertex `7`. -/
private lemma graphRaw_q1_kron2_on_5 (j : ℕ) (k : Fin 3) (isX : Bool) (c : R) (t : Fin (j + 4)) :
    (((graphRaw R j).action false (aq1 R k * pA R (.kron 2 isX) rfl)).unop
      (singleV R (graphRaw R j) 5 (fun _ ↦ c, 0)) 7).1 t =
      if t.1 = k.1 + (if isX then 0 else 1) then c else 0 := by
  rw [map_mul, MulOpposite.unop_mul]
  change (((graphRaw R j).action false (ofArrow (k := R) (Q := P1V false)
    (mkA (withPin := false) (.kron 2 isX) rfl))).unop _ 7).1 t = _
  rw [(graphRaw R j).action_ofArrow]
  change ((graphRaw R j).labelEnd (.kron 2 isX) _ 7).1 t = _
  rw [(graphRaw R j).labelEnd_apply_self]
  cases isX
  · dsimp only [graphAct00, polyMulY, LinearMap.coe_mk, AddHom.coe_mk, P1Label.deg, P1Label.tgt]
    simp only [Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
    by_cases h1 : 0 < t.1
    · simp only [h1, ↓reduceDIte]; rw [graphRaw_q1_on_5]; dsimp only [Fin.val_mk]; split_ifs <;> first | rfl | omega
    · simp only [h1, ↓reduceDIte]; exact (ite_eq_right_iff.mpr (fun h2 ↦ by omega)).symm
  · dsimp only [graphAct00, polyMulX, LinearMap.coe_mk, AddHom.coe_mk, P1Label.deg, P1Label.tgt]
    simp only [↓reduceIte, ↓reduceDIte, Nat.add_zero]
    by_cases h1 : t.1 < j + 3
    · simp only [h1, ↓reduceDIte]; rw [graphRaw_q1_on_5]
    · simp only [h1, ↓reduceDIte]; exact (ite_eq_right_iff.mpr (fun h2 ↦ by have := k.2; omega)).symm

/-- Evaluation of `p1AVal (p1VarD (restToP1Var (cocycleE e)))` on `.rel6S k` for `i = m + 2`. -/
private lemma p1AVal_d_cocycleE_rel6S (m j : ℕ) (e : R) (r : Fin (m + 1)) (k : Fin 5) :
    (p1AVal (p1VarD (restToP1Var R (m + 2) j 1 (cocycleE R (m + 2) j e)))
      (pA R (.rel6S k) rfl) (pSrcVec0 R (m + 2) r) 5).1 0 =
      if k.1 = 0 ∧ r.1 = 0 then e else 0 := by
  let f := restToP1Var R (m + 2) j 1 (cocycleE R (m + 2) j e)
  have hV : p1VVal f = 0 := p1VVal_cocycleE_zero R (m + 2) j e
  have hng : ∀ (l : P1Label) (hl0 : l.isPin = false), l ≠ .g → ∀ x, p1AVal f (pA R (withPin := false) l hl0) x = 0 :=
    fun l hl0 h ↦ p1AVal_cocycleE_ne_g R (m + 2) j e l hl0 h
  have hmul : ∀ {a b : pathAlgebra R (P1V false)},
      (∀ x, p1AVal f a x = 0) → (∀ x, p1AVal f b x = 0) → ∀ x, p1AVal f (a * b) x = 0 :=
    fun ha hb ↦ p1AVal_mul_zero_of_both R f ha hb
  have hspa0 : ∀ x, p1AVal f (spa0 R) x = 0 :=
    p1AVal_add_zero R f (hmul (hng _ rfl (by intro h; cases h)) (hng _ rfl (by intro h; cases h)))
      (hmul (hmul (hng _ rfl (by intro h; cases h)) (hng _ rfl (by intro h; cases h))) (hng _ rfl (by intro h; cases h)))
  have hspa1 : ∀ x, p1AVal f (spa1 R) x = 0 :=
    p1AVal_add_zero R f (p1AVal_neg_zero R f (hmul (hng _ rfl (by intro h; cases h)) (hng _ rfl (by intro h; cases h))))
      (hmul (hmul (hng _ rfl (by intro h; cases h)) (hng _ rfl (by intro h; cases h))) (hng _ rfl (by intro h; cases h)))
  have hspa2 : ∀ x, p1AVal f (spa2 R) x = 0 :=
    p1AVal_add_zero R f
      (p1AVal_add_zero R f (p1AVal_neg_zero R f (hmul (hng _ rfl (by intro h; cases h)) (hng _ rfl (by intro h; cases h))))
        (hmul (hmul (hng _ rfl (by intro h; cases h)) (hng _ rfl (by intro h; cases h))) (hng _ rfl (by intro h; cases h))))
      (hmul (hmul (hng _ rfl (by intro h; cases h)) (hng _ rfl (by intro h; cases h))) (hng _ rfl (by intro h; cases h)))
  have hmem : pSrcVec0 R (m + 2) r ∈ (graphRaw R (m + 2)).degSub 1 := by
    change ∀ w, (pSrcVec0 R (m + 2) r w).1 = 0
    intro w; by_cases hw : w = 0
    · subst hw; simp [pSrcVec0, singleV]
    · simp [pSrcVec0, singleV, hw]
  have hgs : DifferentialGraded.gradedSign R 1 = (-1 : R) := by simp [DifferentialGraded.gradedSign]
  obtain ⟨hspa0_v, hspa1_v, hspa2_v, _, _, _, _, _, haMR_v, _⟩ := graphRaw_spab_on_pSrcVec0 R m r
  have hsub_ng : ∀ k' : Fin 3, ∀ x, p1AVal f (aa R k' - av R k') x = 0 :=
    fun _ ↦ p1AVal_sub_zero R f (hng _ rfl (by intro h; cases h)) (hng _ rfl (by intro h; cases h))
  have hsubR_ng : ∀ k' : Fin 4, ∀ x, p1AVal f (aaR R k' - avR R k') x = 0 :=
    fun _ ↦ p1AVal_sub_zero R f (hng _ rfl (by intro h; cases h)) (hng _ rfl (by intro h; cases h))
  change (p1AVal (p1VarD f) (pA R (.rel6S k) rfl) (pSrcVec0 R (m + 2) r) 5).1 0 = _
  rw [p1AVal_d f (pA R (.rel6S k) rfl) hmem, hV]
  simp only [LinearMap.zero_apply, map_zero, sub_self, zero_add, hgs, Int.negOnePow_one, Units.neg_smul, one_smul,
    neg_one_smul, neg_neg]
  change (p1AVal f (liftDerivation R (p1DiagDeg (withPin := false)) (p1DiagBoundary R)
    (ofArrow (k := R) (Q := P1V false) (mkA (withPin := false) (.rel6S k) rfl))) (pSrcVec0 R (m + 2) r) 5).1 0 = _
  rw [liftDerivation_ofArrow R _ _ (p1DiagBoundary_right R)]
  fin_cases k
  · change (p1AVal f (yP R * ar6 R 0 - (-(aiotaRY R * (aa R 0 - av R 0) * at_ R) +
        aiota00 R * (aaR R 0 - avR R 0) * at_ R - spa0 R * ag R)) (pSrcVec0 R (m + 2) r) 5).1 0 = _
    rw [p1AVal_sub_path, hmul (hng _ rfl (by intro h; cases h)) (hng _ rfl (by intro h; cases h)), zero_sub,
      p1AVal_sub_path, p1AVal_add_path,
      p1AVal_neg_zero R f (hmul (hmul (hng _ rfl (by intro h; cases h)) (hsub_ng 0)) (hng _ rfl (by intro h; cases h))),
      hmul (hmul (hng _ rfl (by intro h; cases h)) (hsubR_ng 0)) (hng _ rfl (by intro h; cases h)),
      add_zero, zero_sub, p1AVal_cocycleE_right_g R (m + 2) j e _ hspa0]
    simp only [Pi.neg_apply, neg_neg]
    rw [singleV_apply_self]
    change e * (((graphRaw R (m + 2)).action false (spa0 R)).unop (pSrcVec0 R (m + 2) r) 4).1 0 =
      if True ∧ r.1 = 0 then e else 0
    rw [hspa0_v]; by_cases hr : r.1 = 0 <;> simp [hr]
  · change (p1AVal f (yP R * ar6 R 1 - (-(aiotaRY R * (aa R 1 - av R 1) * at_ R) -
        aiota00 R * (aaR R 1 - avR R 1) * at_ R + aiotaR0 R * (aa R 0 - av R 0) * at_ R +
        aiota01 R * (aaR R 0 - avR R 0) * at_ R + aMR R false * ag R)) (pSrcVec0 R (m + 2) r) 5).1 0 = _
    rw [p1AVal_sub_path, hmul (hng _ rfl (by intro h; cases h)) (hng _ rfl (by intro h; cases h)), zero_sub,
      p1AVal_add_path, p1AVal_add_path, p1AVal_add_path, p1AVal_sub_path,
      p1AVal_neg_zero R f (hmul (hmul (hng _ rfl (by intro h; cases h)) (hsub_ng 1)) (hng _ rfl (by intro h; cases h))),
      hmul (hmul (hng _ rfl (by intro h; cases h)) (hsubR_ng 1)) (hng _ rfl (by intro h; cases h)),
      hmul (hmul (hng _ rfl (by intro h; cases h)) (hsub_ng 0)) (hng _ rfl (by intro h; cases h)),
      hmul (hmul (hng _ rfl (by intro h; cases h)) (hsubR_ng 0)) (hng _ rfl (by intro h; cases h)),
      sub_zero, add_zero, add_zero, zero_add,
      p1AVal_cocycleE_right_g R (m + 2) j e _ (hng _ rfl (by intro h; cases h))]
    rw [Pi.neg_apply, Prod.fst_neg, singleV_apply_self]
    change -(e * (((graphRaw R (m + 2)).action false (aMR R false)).unop (pSrcVec0 R (m + 2) r) 4).1 0) =
      if 1 = 0 ∧ r.1 = 0 then e else 0
    rw [haMR_v, mul_zero, neg_zero]; simp
  · change (p1AVal f (xP R * ar6 R 1 - (-(aiotaRX R * (aa R 1 - av R 1) * at_ R) +
        aiota01 R * (aaR R 2 - avR R 2) * at_ R - aiotaR0 R * (aa R 2 - av R 2) * at_ R +
        aiota00 R * (aaR R 3 - avR R 3) * at_ R + aMR R true * ag R)) (pSrcVec0 R (m + 2) r) 5).1 0 = _
    rw [p1AVal_sub_path, hmul (hng _ rfl (by intro h; cases h)) (hng _ rfl (by intro h; cases h)), zero_sub,
      p1AVal_add_path, p1AVal_add_path, p1AVal_sub_path, p1AVal_add_path,
      p1AVal_neg_zero R f (hmul (hmul (hng _ rfl (by intro h; cases h)) (hsub_ng 1)) (hng _ rfl (by intro h; cases h))),
      hmul (hmul (hng _ rfl (by intro h; cases h)) (hsubR_ng 2)) (hng _ rfl (by intro h; cases h)),
      hmul (hmul (hng _ rfl (by intro h; cases h)) (hsub_ng 2)) (hng _ rfl (by intro h; cases h)),
      hmul (hmul (hng _ rfl (by intro h; cases h)) (hsubR_ng 3)) (hng _ rfl (by intro h; cases h)),
      add_zero, sub_zero, add_zero, zero_add,
      p1AVal_cocycleE_right_g R (m + 2) j e _ (hng _ rfl (by intro h; cases h))]
    rw [Pi.neg_apply, Prod.fst_neg, singleV_apply_self]
    change -(e * (((graphRaw R (m + 2)).action false (aMR R true)).unop (pSrcVec0 R (m + 2) r) 4).1 0) =
      if 2 = 0 ∧ r.1 = 0 then e else 0
    rw [haMR_v, mul_zero, neg_zero]; simp
  · change (p1AVal f (xP R * ar6 R 2 - (-(aiotaRX R * (aa R 2 - av R 2) * at_ R) +
        aiota01 R * (aaR R 3 - avR R 3) * at_ R - spa2 R * ag R)) (pSrcVec0 R (m + 2) r) 5).1 0 = _
    rw [p1AVal_sub_path, hmul (hng _ rfl (by intro h; cases h)) (hng _ rfl (by intro h; cases h)), zero_sub,
      p1AVal_sub_path, p1AVal_add_path,
      p1AVal_neg_zero R f (hmul (hmul (hng _ rfl (by intro h; cases h)) (hsub_ng 2)) (hng _ rfl (by intro h; cases h))),
      hmul (hmul (hng _ rfl (by intro h; cases h)) (hsubR_ng 3)) (hng _ rfl (by intro h; cases h)),
      add_zero, zero_sub, p1AVal_cocycleE_right_g R (m + 2) j e _ hspa2]
    simp only [Pi.neg_apply, neg_neg]
    rw [singleV_apply_self]
    change e * (((graphRaw R (m + 2)).action false (spa2 R)).unop (pSrcVec0 R (m + 2) r) 4).1 0 =
      if 3 = 0 ∧ r.1 = 0 then e else 0
    rw [hspa2_v, mul_zero]; simp
  · change (p1AVal f (xP R * ar6 R 0 - yP R * ar6 R 2 - (-(aiotaRX R * (aa R 0 - av R 0) * at_ R) +
        aiotaRY R * (aa R 2 - av R 2) * at_ R + aiota01 R * (aaR R 1 - avR R 1) * at_ R -
        aiotaR0 R * (aa R 1 - av R 1) * at_ R + aiota00 R * (aaR R 2 - avR R 2) * at_ R - spa1 R * ag R))
        (pSrcVec0 R (m + 2) r) 5).1 0 = _
    rw [p1AVal_sub_path, p1AVal_sub_zero R f (hmul (hng _ rfl (by intro h; cases h)) (hng _ rfl (by intro h; cases h)))
      (hmul (hng _ rfl (by intro h; cases h)) (hng _ rfl (by intro h; cases h))), zero_sub,
      p1AVal_sub_path, p1AVal_add_path, p1AVal_sub_path, p1AVal_add_path, p1AVal_add_path,
      p1AVal_neg_zero R f (hmul (hmul (hng _ rfl (by intro h; cases h)) (hsub_ng 0)) (hng _ rfl (by intro h; cases h))),
      hmul (hmul (hng _ rfl (by intro h; cases h)) (hsub_ng 2)) (hng _ rfl (by intro h; cases h)),
      hmul (hmul (hng _ rfl (by intro h; cases h)) (hsubR_ng 1)) (hng _ rfl (by intro h; cases h)),
      hmul (hmul (hng _ rfl (by intro h; cases h)) (hsub_ng 1)) (hng _ rfl (by intro h; cases h)),
      hmul (hmul (hng _ rfl (by intro h; cases h)) (hsubR_ng 2)) (hng _ rfl (by intro h; cases h)),
      add_zero, add_zero, sub_zero, add_zero, zero_sub, p1AVal_cocycleE_right_g R (m + 2) j e _ hspa1]
    simp only [Pi.neg_apply, neg_neg]
    rw [singleV_apply_self]
    change e * (((graphRaw R (m + 2)).action false (spa1 R)).unop (pSrcVec0 R (m + 2) r) 4).1 0 =
      if 4 = 0 ∧ r.1 = 0 then e else 0
    rw [hspa1_v, mul_zero]; simp

/-- Evaluation of `p1AVal (p1VarD (restToP1Var (cocycleE e)))` on `.rel7S true` for `i = m + 2`. -/
private lemma p1AVal_d_cocycleE_rel7ST (m j : ℕ) (e : R) (r : Fin (m + 1)) (u : Fin (j + 4)) :
    (p1AVal (p1VarD (restToP1Var R (m + 2) j 1 (cocycleE R (m + 2) j e)))
      (pA R (.rel7S true) rfl) (pSrcVec0 R (m + 2) r) 7).1 u =
      if r.1 = m ∧ u.1 = 3 then -e else 0 := by
  let f := restToP1Var R (m + 2) j 1 (cocycleE R (m + 2) j e)
  have hV : p1VVal f = 0 := p1VVal_cocycleE_zero R (m + 2) j e
  have hng : ∀ (l : P1Label) (hl0 : l.isPin = false), l ≠ .g → ∀ x, p1AVal f (pA R (withPin := false) l hl0) x = 0 :=
    fun l hl0 h ↦ p1AVal_cocycleE_ne_g R (m + 2) j e l hl0 h
  have hmul : ∀ {a b : pathAlgebra R (P1V false)},
      (∀ x, p1AVal f a x = 0) → (∀ x, p1AVal f b x = 0) → ∀ x, p1AVal f (a * b) x = 0 :=
    fun ha hb ↦ p1AVal_mul_zero_of_both R f ha hb
  have hdot3 : ∀ (φ ψ : Fin 3 → pathAlgebra R (P1V false)) (s_ : pathAlgebra R (P1V false)),
      (∀ k x, p1AVal f (φ k) x = 0) → (∀ x, p1AVal f s_ x = 0) → (∀ k x, p1AVal f (ψ k) x = 0) →
      ∀ x, p1AVal f (dot3 R φ s_ ψ) x = 0 :=
    fun φ ψ s_ hφ hs hψ ↦
      p1AVal_add_zero R f
        (p1AVal_add_zero R f (hmul (hmul (hφ 0) hs) (hψ 0)) (hmul (hmul (hφ 1) hs) (hψ 1)))
        (hmul (hmul (hφ 2) hs) (hψ 2))
  have htele3 : ∀ (φ : Fin 3 → pathAlgebra R (P1V false)) (φR : Fin 4 → pathAlgebra R (P1V false))
      (s_ : pathAlgebra R (P1V false))
      (ψ : Fin 3 → pathAlgebra R (P1V false)) (ψR : Fin 2 → pathAlgebra R (P1V false)),
      (∀ k x, p1AVal f (φ k) x = 0) → (∀ k x, p1AVal f (φR k) x = 0) → (∀ x, p1AVal f s_ x = 0) →
      (∀ k x, p1AVal f (ψ k) x = 0) → (∀ k x, p1AVal f (ψR k) x = 0) →
      ∀ x, p1AVal f (tele3 R φ φR s_ ψ ψR) x = 0 :=
    fun φ φR s_ ψ ψR hφ hφR hs hψ hψR ↦
      p1AVal_sub_zero R f
        (p1AVal_sub_zero R f
          (p1AVal_sub_zero R f
            (hmul (hmul (hmul (hφR 0) hs) (hψ 0)) (hng _ rfl (by intro h; cases h)))
            (hmul (hmul (hmul (hφR 3) hs) (hψ 2)) (hng _ rfl (by intro h; cases h))))
          (p1AVal_add_zero R f
            (hmul (hmul (hmul (hφR 1) hs) (hψ 1)) (hng _ rfl (by intro h; cases h)))
            (hmul (hmul (hmul (hng _ rfl (by intro h; cases h)) (hφ 0)) hs) (hψR 0))))
        (p1AVal_add_zero R f
          (hmul (hmul (hmul (hφR 2) hs) (hψ 2)) (hng _ rfl (by intro h; cases h)))
          (hmul (hmul (hmul (hng _ rfl (by intro h; cases h)) (hφ 1)) hs) (hψR 1)))
  have hpb0 : ∀ x, p1AVal f (pb0 R) x = 0 := hmul (hmul (hng _ rfl (by intro h; cases h)) (hng _ rfl (by intro h; cases h))) (hng _ rfl (by intro h; cases h))
  have hspb2 : ∀ x, p1AVal f (spb2 R) x = 0 :=
    p1AVal_add_zero R f
      (p1AVal_add_zero R f (p1AVal_neg_zero R f (hmul (hng _ rfl (by intro h; cases h)) (hng _ rfl (by intro h; cases h))))
        (hmul (hmul (hng _ rfl (by intro h; cases h)) (hng _ rfl (by intro h; cases h))) (hng _ rfl (by intro h; cases h))))
      (hmul (hmul (hng _ rfl (by intro h; cases h)) (hng _ rfl (by intro h; cases h))) (hng _ rfl (by intro h; cases h)))
  have hmem : pSrcVec0 R (m + 2) r ∈ (graphRaw R (m + 2)).degSub 1 := by
    change ∀ w, (pSrcVec0 R (m + 2) r w).1 = 0
    intro w; by_cases hw : w = 0
    · subst hw; simp [pSrcVec0, singleV]
    · simp [pSrcVec0, singleV, hw]
  have hgs : DifferentialGraded.gradedSign R 1 = (-1 : R) := by simp [DifferentialGraded.gradedSign]
  obtain ⟨_, _, _, _, _, hspb2_v, hxpb0_v, _, _, haNR_v⟩ := graphRaw_spab_on_pSrcVec0 R m r
  change (p1AVal (p1VarD f) (pA R (.rel7S true) rfl) (pSrcVec0 R (m + 2) r) 7).1 u = _
  rw [p1AVal_d f (pA R (.rel7S true) rfl) hmem, hV]
  simp only [LinearMap.zero_apply, map_zero, sub_self, zero_add, hgs, Int.negOnePow_one, Units.neg_smul, one_smul,
    neg_one_smul, neg_neg]
  change (p1AVal f (liftDerivation R (p1DiagDeg (withPin := false)) (p1DiagBoundary R)
    (ofArrow (k := R) (Q := P1V false) (mkA (withPin := false) (.rel7S true) rfl))) (pSrcVec0 R (m + 2) r) 7).1 u = _
  rw [liftDerivation_ofArrow R _ _ (p1DiagBoundary_right R)]
  change (p1AVal f (ar7_0 R * xQ R - xP R * ar7_1 R * yQ R -
    (aiotaR0 R * dot3 R (ab R) (at_ R) (aq0 R) * xQ R +
     aiota01 R * tele3 R (ab R) (abR R) (at_ R) (aq0 R) (aq0R R) +
     aiotaRX R * dot3 R (ab R) (at_ R) (aq0 R) * yQ R +
     (-(xP R * pb0 R * ag R * aq1R R 0) +
      aNR R true * ag R * aq1 R 1 * yQ R -
      spb2 R * ag R * aq1 R 2 * yQ R))) (pSrcVec0 R (m + 2) r) 7).1 u = _
  have h1 : ∀ x, p1AVal f (ar7_0 R * xQ R - xP R * ar7_1 R * yQ R) x = 0 :=
    p1AVal_sub_zero R f (hmul (hng _ rfl (by intro h; cases h)) (hng _ rfl (by intro h; cases h)))
      (hmul (hmul (hng _ rfl (by intro h; cases h)) (hng _ rfl (by intro h; cases h))) (hng _ rfl (by intro h; cases h)))
  have h2 : ∀ x, p1AVal f (aiotaR0 R * dot3 R (ab R) (at_ R) (aq0 R) * xQ R +
      aiota01 R * tele3 R (ab R) (abR R) (at_ R) (aq0 R) (aq0R R) +
      aiotaRX R * dot3 R (ab R) (at_ R) (aq0 R) * yQ R) x = 0 :=
    p1AVal_add_zero R f
      (p1AVal_add_zero R f
        (hmul (hmul (hng _ rfl (by intro h; cases h)) (hdot3 _ _ _ (fun _ ↦ hng _ rfl (by intro h; cases h)) (hng _ rfl (by intro h; cases h)) (fun _ ↦ hng _ rfl (by intro h; cases h)))) (hng _ rfl (by intro h; cases h)))
        (hmul (hng _ rfl (by intro h; cases h)) (htele3 _ _ _ _ _ (fun _ ↦ hng _ rfl (by intro h; cases h)) (fun _ ↦ hng _ rfl (by intro h; cases h)) (hng _ rfl (by intro h; cases h)) (fun _ ↦ hng _ rfl (by intro h; cases h)) (fun _ ↦ hng _ rfl (by intro h; cases h)))))
      (hmul (hmul (hng _ rfl (by intro h; cases h)) (hdot3 _ _ _ (fun _ ↦ hng _ rfl (by intro h; cases h)) (hng _ rfl (by intro h; cases h)) (fun _ ↦ hng _ rfl (by intro h; cases h)))) (hng _ rfl (by intro h; cases h)))
  rw [p1AVal_sub_path, h1, zero_sub, p1AVal_add_path, h2, zero_add,
    p1AVal_sub_path, p1AVal_add_path, p1AVal_neg_path]
  have ht1 : p1AVal f (xP R * pb0 R * ag R * aq1R R 0) (pSrcVec0 R (m + 2) r) = 0 := by
    rw [p1AVal_cocycleE_sandwich R (m + 2) j e _ _ (hmul (hng _ rfl (by intro h; cases h)) hpb0) (hng _ rfl (by intro h; cases h))]
    have hv : e • (((graphRaw R (m + 2)).action false (xP R * pb0 R)).unop (pSrcVec0 R (m + 2) r) 4).1 = 0 := by
      funext s; fin_cases s; change e * (((graphRaw R (m + 2)).action false (xP R * pb0 R)).unop (pSrcVec0 R (m + 2) r) 4).1 0 = 0
      rw [hxpb0_v, mul_zero]
    rw [hv]; change ((graphRaw R j).action false _).unop (singleV R (graphRaw R j) 5 0) = 0
    rw [map_zero, map_zero]
  have ht2 : p1AVal f (aNR R true * ag R * aq1 R 1 * yQ R) (pSrcVec0 R (m + 2) r) = 0 := by
    rw [mul_assoc (aNR R true * ag R),
      p1AVal_cocycleE_sandwich R (m + 2) j e _ _ (hng _ rfl (by intro h; cases h)) (hmul (hng _ rfl (by intro h; cases h)) (hng _ rfl (by intro h; cases h)))]
    have hv : e • (((graphRaw R (m + 2)).action false (aNR R true)).unop (pSrcVec0 R (m + 2) r) 4).1 = 0 := by
      funext s; fin_cases s; change e * (((graphRaw R (m + 2)).action false (aNR R true)).unop (pSrcVec0 R (m + 2) r) 4).1 0 = 0
      rw [haNR_v true, mul_zero]
    rw [hv]; change ((graphRaw R j).action false _).unop (singleV R (graphRaw R j) 5 0) = 0
    rw [map_zero, map_zero]
  have ht3 : (p1AVal f (spb2 R * ag R * aq1 R 2 * yQ R) (pSrcVec0 R (m + 2) r) 7).1 u =
      if r.1 = m ∧ u.1 = 3 then -e else 0 := by
    rw [mul_assoc (spb2 R * ag R),
      p1AVal_cocycleE_sandwich R (m + 2) j e _ _ hspb2 (hmul (hng _ rfl (by intro h; cases h)) (hng _ rfl (by intro h; cases h)))]
    have hv : e • (((graphRaw R (m + 2)).action false (spb2 R)).unop (pSrcVec0 R (m + 2) r) 4).1 =
        fun _ ↦ if r.1 = m then -e else 0 := by
      funext s; fin_cases s; change e * (((graphRaw R (m + 2)).action false (spb2 R)).unop (pSrcVec0 R (m + 2) r) 4).1 0 = _
      rw [hspb2_v]; split_ifs <;> ring
    rw [hv, graphRaw_q1_kron2_on_5 R j 2 false]
    by_cases hr : r.1 = m <;> by_cases hu : u.1 = 3 <;> simp [hr, hu]
  rw [ht1, ht2, neg_zero, add_zero, zero_sub, neg_neg]
  exact ht3

/-- Evaluation of `p1AVal (p1VarD (restToP1Var (cocycleE e)))` on `.rel7S false` for `i = m + 2`. -/
private lemma p1AVal_d_cocycleE_rel7SF (m j : ℕ) (e : R) (r : Fin (m + 1)) (u : Fin (j + 4)) :
    (p1AVal (p1VarD (restToP1Var R (m + 2) j 1 (cocycleE R (m + 2) j e)))
      (pA R (.rel7S false) rfl) (pSrcVec0 R (m + 2) r) 7).1 u = 0 := by
  let f := restToP1Var R (m + 2) j 1 (cocycleE R (m + 2) j e)
  have hV : p1VVal f = 0 := p1VVal_cocycleE_zero R (m + 2) j e
  have hng : ∀ (l : P1Label) (hl0 : l.isPin = false), l ≠ .g → ∀ x, p1AVal f (pA R (withPin := false) l hl0) x = 0 :=
    fun l hl0 h ↦ p1AVal_cocycleE_ne_g R (m + 2) j e l hl0 h
  have hmul : ∀ {a b : pathAlgebra R (P1V false)},
      (∀ x, p1AVal f a x = 0) → (∀ x, p1AVal f b x = 0) → ∀ x, p1AVal f (a * b) x = 0 :=
    fun ha hb ↦ p1AVal_mul_zero_of_both R f ha hb
  have hdot3 : ∀ (φ ψ : Fin 3 → pathAlgebra R (P1V false)) (s_ : pathAlgebra R (P1V false)),
      (∀ k x, p1AVal f (φ k) x = 0) → (∀ x, p1AVal f s_ x = 0) → (∀ k x, p1AVal f (ψ k) x = 0) →
      ∀ x, p1AVal f (dot3 R φ s_ ψ) x = 0 :=
    fun φ ψ s_ hφ hs hψ ↦
      p1AVal_add_zero R f
        (p1AVal_add_zero R f (hmul (hmul (hφ 0) hs) (hψ 0)) (hmul (hmul (hφ 1) hs) (hψ 1)))
        (hmul (hmul (hφ 2) hs) (hψ 2))
  have htele3 : ∀ (φ : Fin 3 → pathAlgebra R (P1V false)) (φR : Fin 4 → pathAlgebra R (P1V false))
      (s_ : pathAlgebra R (P1V false))
      (ψ : Fin 3 → pathAlgebra R (P1V false)) (ψR : Fin 2 → pathAlgebra R (P1V false)),
      (∀ k x, p1AVal f (φ k) x = 0) → (∀ k x, p1AVal f (φR k) x = 0) → (∀ x, p1AVal f s_ x = 0) →
      (∀ k x, p1AVal f (ψ k) x = 0) → (∀ k x, p1AVal f (ψR k) x = 0) →
      ∀ x, p1AVal f (tele3 R φ φR s_ ψ ψR) x = 0 :=
    fun φ φR s_ ψ ψR hφ hφR hs hψ hψR ↦
      p1AVal_sub_zero R f
        (p1AVal_sub_zero R f
          (p1AVal_sub_zero R f
            (hmul (hmul (hmul (hφR 0) hs) (hψ 0)) (hng _ rfl (by intro h; cases h)))
            (hmul (hmul (hmul (hφR 3) hs) (hψ 2)) (hng _ rfl (by intro h; cases h))))
          (p1AVal_add_zero R f
            (hmul (hmul (hmul (hφR 1) hs) (hψ 1)) (hng _ rfl (by intro h; cases h)))
            (hmul (hmul (hmul (hng _ rfl (by intro h; cases h)) (hφ 0)) hs) (hψR 0))))
        (p1AVal_add_zero R f
          (hmul (hmul (hmul (hφR 2) hs) (hψ 2)) (hng _ rfl (by intro h; cases h)))
          (hmul (hmul (hmul (hng _ rfl (by intro h; cases h)) (hφ 1)) hs) (hψR 1)))
  have hpb1 : ∀ x, p1AVal f (pb1 R) x = 0 := hmul (hmul (hng _ rfl (by intro h; cases h)) (hng _ rfl (by intro h; cases h))) (hng _ rfl (by intro h; cases h))
  have hspb0 : ∀ x, p1AVal f (spb0 R) x = 0 :=
    p1AVal_add_zero R f (hmul (hng _ rfl (by intro h; cases h)) (hng _ rfl (by intro h; cases h)))
      (hmul (hmul (hng _ rfl (by intro h; cases h)) (hng _ rfl (by intro h; cases h))) (hng _ rfl (by intro h; cases h)))
  have hspb1 : ∀ x, p1AVal f (spb1 R) x = 0 :=
    p1AVal_add_zero R f (p1AVal_neg_zero R f (hmul (hng _ rfl (by intro h; cases h)) (hng _ rfl (by intro h; cases h))))
      (hmul (hmul (hng _ rfl (by intro h; cases h)) (hng _ rfl (by intro h; cases h))) (hng _ rfl (by intro h; cases h)))
  have hmem : pSrcVec0 R (m + 2) r ∈ (graphRaw R (m + 2)).degSub 1 := by
    change ∀ w, (pSrcVec0 R (m + 2) r w).1 = 0
    intro w; by_cases hw : w = 0
    · subst hw; simp [pSrcVec0, singleV]
    · simp [pSrcVec0, singleV, hw]
  have hgs : DifferentialGraded.gradedSign R 1 = (-1 : R) := by simp [DifferentialGraded.gradedSign]
  obtain ⟨_, _, _, hspb0_v, hspb1_v, _, _, hypb1_v, _, haNR_v⟩ := graphRaw_spab_on_pSrcVec0 R m r
  change (p1AVal (p1VarD f) (pA R (.rel7S false) rfl) (pSrcVec0 R (m + 2) r) 7).1 u = 0
  rw [p1AVal_d f (pA R (.rel7S false) rfl) hmem, hV]
  simp only [LinearMap.zero_apply, map_zero, sub_self, zero_add, hgs, Int.negOnePow_one, Units.neg_smul, one_smul,
    neg_one_smul, neg_neg]
  change (p1AVal f (liftDerivation R (p1DiagDeg (withPin := false)) (p1DiagBoundary R)
    (ofArrow (k := R) (Q := P1V false) (mkA (withPin := false) (.rel7S false) rfl))) (pSrcVec0 R (m + 2) r) 7).1 u = 0
  rw [liftDerivation_ofArrow R _ _ (p1DiagBoundary_right R)]
  change (p1AVal f (ar7_0 R * yQ R - yP R * ar7_1 R * xQ R -
    (-(aiota00 R * tele3 R (ab R) (abR R) (at_ R) (aq0 R) (aq0R R)) +
     aiotaRY R * dot3 R (ab R) (at_ R) (aq0 R) * xQ R +
     (spb1 R * ag R * aq1 R 1 * yQ R +
      yP R * pb1 R * ag R * aq1R R 1 -
      spb0 R * ag R * aq1 R 0 * xQ R +
      aNR R false * ag R * aq1 R 1 * xQ R))) (pSrcVec0 R (m + 2) r) 7).1 u = 0
  have h1 : ∀ x, p1AVal f (ar7_0 R * yQ R - yP R * ar7_1 R * xQ R) x = 0 :=
    p1AVal_sub_zero R f (hmul (hng _ rfl (by intro h; cases h)) (hng _ rfl (by intro h; cases h)))
      (hmul (hmul (hng _ rfl (by intro h; cases h)) (hng _ rfl (by intro h; cases h))) (hng _ rfl (by intro h; cases h)))
  have h2 : ∀ x, p1AVal f (-(aiota00 R * tele3 R (ab R) (abR R) (at_ R) (aq0 R) (aq0R R)) +
      aiotaRY R * dot3 R (ab R) (at_ R) (aq0 R) * xQ R) x = 0 :=
    p1AVal_add_zero R f
      (p1AVal_neg_zero R f (hmul (hng _ rfl (by intro h; cases h)) (htele3 _ _ _ _ _ (fun _ ↦ hng _ rfl (by intro h; cases h)) (fun _ ↦ hng _ rfl (by intro h; cases h)) (hng _ rfl (by intro h; cases h)) (fun _ ↦ hng _ rfl (by intro h; cases h)) (fun _ ↦ hng _ rfl (by intro h; cases h)))))
      (hmul (hmul (hng _ rfl (by intro h; cases h)) (hdot3 _ _ _ (fun _ ↦ hng _ rfl (by intro h; cases h)) (hng _ rfl (by intro h; cases h)) (fun _ ↦ hng _ rfl (by intro h; cases h)))) (hng _ rfl (by intro h; cases h)))
  have hzero_sand : ∀ (a b : pathAlgebra R (P1V false)),
      (∀ x, p1AVal f a x = 0) → (∀ x, p1AVal f b x = 0) →
      (((graphRaw R (m + 2)).action false a).unop (pSrcVec0 R (m + 2) r) 4).1 0 = 0 →
      p1AVal f (a * ag R * b) (pSrcVec0 R (m + 2) r) = 0 := by
    intro a b ha hb hval
    rw [p1AVal_cocycleE_sandwich R (m + 2) j e a b ha hb]
    have hv : e • (((graphRaw R (m + 2)).action false a).unop (pSrcVec0 R (m + 2) r) 4).1 = 0 := by
      funext s; fin_cases s; change e * (((graphRaw R (m + 2)).action false a).unop (pSrcVec0 R (m + 2) r) 4).1 0 = 0
      rw [hval, mul_zero]
    rw [hv]; change ((graphRaw R j).action false b).unop (singleV R (graphRaw R j) 5 0) = 0
    rw [map_zero, map_zero]
  rw [p1AVal_sub_path, h1, zero_sub, p1AVal_add_path, h2, zero_add,
    p1AVal_add_path, p1AVal_sub_path, p1AVal_add_path,
    mul_assoc (spb1 R * ag R),
    hzero_sand _ _ hspb1 (hmul (hng _ rfl (by intro h; cases h)) (hng _ rfl (by intro h; cases h))) hspb1_v,
    hzero_sand _ _ (hmul (hng _ rfl (by intro h; cases h)) hpb1) (hng _ rfl (by intro h; cases h)) hypb1_v,
    mul_assoc (spb0 R * ag R),
    hzero_sand _ _ hspb0 (hmul (hng _ rfl (by intro h; cases h)) (hng _ rfl (by intro h; cases h))) hspb0_v,
    mul_assoc (aNR R false * ag R),
    hzero_sand _ _ (hng _ rfl (by intro h; cases h)) (hmul (hng _ rfl (by intro h; cases h)) (hng _ rfl (by intro h; cases h))) (haNR_v false)]
  simp

/-- Uniform evaluation of `w0SDR.p 2` on `cocycleE R (m + 2) j e`. -/
private lemma w0SDR_p_δ_cocycleE (m j : ℕ) (e : R) (t : Fin (2 * j + 5)) (r : Fin (m + 1)) :
    (w0SDR R (m + 2) j).p 2 ((layerFSplitEquiv R (m + 2) j 2 ((splitRest R (m + 2) j).δ 1 (cocycleE R (m + 2) j e))).2.1) ⟨rfl⟩ t r =
      (if t.1 = 2 * j ∧ r.1 = 0 then e else 0) + (if t.1 = 4 ∧ r.1 = m then -e else 0) := by
  rcases j with _ | _ | _ | n
  · rw [w0SDR_p_δ_succ2_le2 R (by omega)]
    simp only [p1AVal_d_cocycleE_rel6S, p1AVal_d_cocycleE_rel7ST, p1AVal_d_cocycleE_rel7SF]
    fin_cases t <;> by_cases hr0 : r.1 = 0 <;> by_cases hrm : r.1 = m <;> simp [hr0, hrm]
  · rw [w0SDR_p_δ_succ2_le2 R (by omega)]
    simp only [p1AVal_d_cocycleE_rel6S, p1AVal_d_cocycleE_rel7ST, p1AVal_d_cocycleE_rel7SF]
    fin_cases t <;> by_cases hr0 : r.1 = 0 <;> by_cases hrm : r.1 = m <;> simp [hr0, hrm]
  · rw [w0SDR_p_δ_succ2_le2 R (by omega)]
    simp only [p1AVal_d_cocycleE_rel6S, p1AVal_d_cocycleE_rel7ST, p1AVal_d_cocycleE_rel7SF]
    fin_cases t <;> by_cases hr0 : r.1 = 0 <;> by_cases hrm : r.1 = m <;> simp [hr0, hrm] <;> ring
  · rw [w0SDR_p_δ_succ2_ge3 R]
    dsimp only
    have hi0 : ∀ k : Fin n, (p1AVal (p1VarD (restToP1Var R (m + 2) (n + 3) 1 (cocycleE R (m + 2) (n + 3) e))) (aiotaR0 R) (pSrcVec0 R (m + 2) r) 3).2 k = 0 := fun k ↦ by
      let f := restToP1Var R (m + 2) (n + 3) 1 (cocycleE R (m + 2) (n + 3) e)
      have hV : p1VVal f = 0 := p1VVal_cocycleE_zero R (m + 2) (n + 3) e
      have hng : ∀ (l : P1Label) (hl0 : l.isPin = false), l ≠ .g → ∀ x, p1AVal f (pA R (withPin := false) l hl0) x = 0 :=
        fun l hl0 h ↦ p1AVal_cocycleE_ne_g R (m + 2) (n + 3) e l hl0 h
      have hmul : ∀ {a b : pathAlgebra R (P1V false)},
          (∀ x, p1AVal f a x = 0) → (∀ x, p1AVal f b x = 0) → ∀ x, p1AVal f (a * b) x = 0 :=
        fun ha hb ↦ p1AVal_mul_zero_of_both R f ha hb
      have hz : p1AVal (p1VarD f) (aiotaR0 R) = 0 :=
        p1AVal_d_eq_zero_of_v_and_bdry R f ⟨.iotaR0, rfl⟩ (fun x ↦ by rw [hV]; simp)
          (p1AVal_sub_zero R f (hmul (hng _ rfl (by intro h; cases h)) (hng _ rfl (by intro h; cases h)))
            (hmul (hng _ rfl (by intro h; cases h)) (hng _ rfl (by intro h; cases h))))
      change (p1AVal (p1VarD f) (aiotaR0 R) _ 3).2 k = 0; rw [hz]; rfl
    have hiX : ∀ k : Fin n, (p1AVal (p1VarD (restToP1Var R (m + 2) (n + 3) 1 (cocycleE R (m + 2) (n + 3) e))) (aiotaRX R) (pSrcVec0 R (m + 2) r) 3).2 k = 0 := fun k ↦ by
      let f := restToP1Var R (m + 2) (n + 3) 1 (cocycleE R (m + 2) (n + 3) e)
      have hV : p1VVal f = 0 := p1VVal_cocycleE_zero R (m + 2) (n + 3) e
      have hng : ∀ (l : P1Label) (hl0 : l.isPin = false), l ≠ .g → ∀ x, p1AVal f (pA R (withPin := false) l hl0) x = 0 :=
        fun l hl0 h ↦ p1AVal_cocycleE_ne_g R (m + 2) (n + 3) e l hl0 h
      have hmul : ∀ {a b : pathAlgebra R (P1V false)},
          (∀ x, p1AVal f a x = 0) → (∀ x, p1AVal f b x = 0) → ∀ x, p1AVal f (a * b) x = 0 :=
        fun ha hb ↦ p1AVal_mul_zero_of_both R f ha hb
      have hz : p1AVal (p1VarD f) (aiotaRX R) = 0 :=
        p1AVal_d_eq_zero_of_v_and_bdry R f ⟨.iotaRX, rfl⟩ (fun x ↦ by rw [hV]; simp)
          (p1AVal_sub_zero R f (hmul (hng _ rfl (by intro h; cases h)) (hng _ rfl (by intro h; cases h)))
            (hmul (hng _ rfl (by intro h; cases h)) (hng _ rfl (by intro h; cases h))))
      change (p1AVal (p1VarD f) (aiotaRX R) _ 3).2 k = 0; rw [hz]; rfl
    have hiY : ∀ k : Fin n, (p1AVal (p1VarD (restToP1Var R (m + 2) (n + 3) 1 (cocycleE R (m + 2) (n + 3) e))) (aiotaRY R) (pSrcVec0 R (m + 2) r) 3).2 k = 0 := fun k ↦ by
      let f := restToP1Var R (m + 2) (n + 3) 1 (cocycleE R (m + 2) (n + 3) e)
      have hV : p1VVal f = 0 := p1VVal_cocycleE_zero R (m + 2) (n + 3) e
      have hng : ∀ (l : P1Label) (hl0 : l.isPin = false), l ≠ .g → ∀ x, p1AVal f (pA R (withPin := false) l hl0) x = 0 :=
        fun l hl0 h ↦ p1AVal_cocycleE_ne_g R (m + 2) (n + 3) e l hl0 h
      have hmul : ∀ {a b : pathAlgebra R (P1V false)},
          (∀ x, p1AVal f a x = 0) → (∀ x, p1AVal f b x = 0) → ∀ x, p1AVal f (a * b) x = 0 :=
        fun ha hb ↦ p1AVal_mul_zero_of_both R f ha hb
      have hz : p1AVal (p1VarD f) (aiotaRY R) = 0 :=
        p1AVal_d_eq_zero_of_v_and_bdry R f ⟨.iotaRY, rfl⟩ (fun x ↦ by rw [hV]; simp)
          (p1AVal_sub_zero R f (hmul (hng _ rfl (by intro h; cases h)) (hng _ rfl (by intro h; cases h)))
            (hmul (hng _ rfl (by intro h; cases h)) (hng _ rfl (by intro h; cases h))))
      change (p1AVal (p1VarD f) (aiotaRY R) _ 3).2 k = 0; rw [hz]; rfl
    simp only [p1AVal_d_cocycleE_rel6S, p1AVal_d_cocycleE_rel7ST, p1AVal_d_cocycleE_rel7SF, hi0, hiX, hiY]
    by_cases h1 : t.1 < n + 6
    · simp only [h1, ↓reduceDIte]
      by_cases h4 : t.1 = 4 <;> by_cases h0 : 0 < t.1 <;> simp [h4, h0]
      all_goals intro h; omega
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : t.1 = n + 6
      · simp only [h2, ↓reduceDIte]
        by_cases hn : n = 0 <;> simp [hn]
        intro h; omega
      · simp only [h2, ↓reduceDIte]
        by_cases h3 : t.1 < 2 * n + 7
        · simp only [h3, ↓reduceDIte]
          by_cases hk : 2 * n + 6 - t.1 = 0 <;> by_cases hk1 : 2 * n + 6 - t.1 + 1 < n <;> simp [hk, hk1]
          all_goals split_ifs <;> first | omega | ring
        · simp only [h3, ↓reduceDIte]
          by_cases h4 : t.1 = 2 * n + 7
          · simp only [h4, ↓reduceDIte]
            by_cases hn : n = 0 <;> simp [hn]
            intro h; omega
          · simp only [h4, ↓reduceDIte]
            by_cases h5 : t.1 = 2 * n + 8
            · simp only [h5, ↓reduceDIte]; simp; intro h; omega
            · simp only [h5, ↓reduceDIte]
              by_cases h6 : t.1 = 2 * n + 9
              · simp only [h6, ↓reduceDIte]; simp; intro h; omega
              · simp only [h6, ↓reduceDIte]; simp; split_ifs <;> first | omega | ring

/-- Case `i = m + 2` of Part E (`twist_F_cocycleE`). -/
private lemma twist_F_cocycleE_succ2 (m j : ℕ) (e : R) :
    (fSDR R (m + 2) j).p 2 ((splitRest R (m + 2) j).δ 1 (cocycleE R (m + 2) j e)) ⟨rfl⟩ =
      -(smallD1 R (m + 2) j (0, 0, e)) := by
  funext d
  have hrhs : (-(smallD1 R (m + 2) j (0, 0, e))) d =
      (if d.1 = 2 * j then e else 0) - (if d.1 = 2 * (m + 2) then e else 0) := by
    change -(smallD1Fun R (m + 2) j (0, 0, e) d) = _
    dsimp only [smallD1Fun, Pi.zero_apply]
    split_ifs <;> ring
  rw [hrhs, fSDR_p_succ2]
  have hw : (w0SDR R (m + 2) j).p 2
      ((layerFSplitEquiv R (m + 2) j 2 ((splitRest R (m + 2) j).δ 1 (cocycleE R (m + 2) j e))).2.1) ⟨rfl⟩ =
      fun t r ↦ (if t.1 = 2 * j ∧ r.1 = 0 then e else 0) + (if t.1 = 4 ∧ r.1 = m then -e else 0) :=
    funext fun t ↦ funext fun r ↦ w0SDR_p_δ_cocycleE R m j e t r
  rw [hw]
  dsimp only [step2InjProj, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [Fin.val_cast]
  have hsum : (∑ r : Fin (m + 1),
        if _ : 2 * r.1 ≤ d.1 ∧ d.1 - 2 * r.1 < 2 * j + 3 + 2 then
          (if d.1 - 2 * r.1 = 2 * j ∧ r.1 = 0 then e else 0) +
          (if d.1 - 2 * r.1 = 4 ∧ r.1 = m then -e else 0)
        else 0) =
      (∑ r : Fin (m + 1), if r = 0 then (if d.1 = 2 * j then e else 0) else 0) +
      (∑ r : Fin (m + 1), if r = Fin.last m then (if d.1 = 2 * (m + 2) then -e else 0) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Fin.ext_iff, Fin.val_zero, Fin.val_last]
    split_ifs <;> first | omega | ring
  rw [hsum, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  split_ifs <;> ring

/-- Case `i = 0` of Part E (`twist_F_cocycleE`). -/
private lemma twist_F_cocycleE_zero (j : ℕ) (e : R) :
    (fSDR R 0 j).p 2 ((splitRest R 0 j).δ 1 (cocycleE R 0 j e)) ⟨rfl⟩ =
      -(smallD1 R 0 j (0, 0, e)) := by
  let f := restToP1Var R 0 j 1 (cocycleE R 0 j e)
  have hV : p1VVal f = 0 := p1VVal_cocycleE_zero R 0 j e
  have hng : ∀ (l : P1Label) (hl0 : l.isPin = false), l ≠ .g → ∀ x, p1AVal f (pA R (withPin := false) l hl0) x = 0 :=
    fun l hl0 h ↦ p1AVal_cocycleE_ne_g R 0 j e l hl0 h
  have hmul : ∀ {a b : pathAlgebra R (P1V false)},
      (∀ x, p1AVal f a x = 0) → (∀ x, p1AVal f b x = 0) → ∀ x, p1AVal f (a * b) x = 0 :=
    fun ha hb ↦ p1AVal_mul_zero_of_both R f ha hb
  have hdot3 : ∀ (φ ψ : Fin 3 → pathAlgebra R (P1V false)) (s_ : pathAlgebra R (P1V false)),
      (∀ k x, p1AVal f (φ k) x = 0) → (∀ x, p1AVal f s_ x = 0) → (∀ k x, p1AVal f (ψ k) x = 0) →
      ∀ x, p1AVal f (dot3 R φ s_ ψ) x = 0 :=
    fun φ ψ s_ hφ hs hψ ↦
      p1AVal_add_zero R f
        (p1AVal_add_zero R f (hmul (hmul (hφ 0) hs) (hψ 0)) (hmul (hmul (hφ 1) hs) (hψ 1)))
        (hmul (hmul (hφ 2) hs) (hψ 2))
  have hp0 : ∀ x, p1AVal f (pa0 R) x = 0 := hmul (hmul (hng _ rfl (by intro h; cases h)) (hng _ rfl (by intro h; cases h))) (hng _ rfl (by intro h; cases h))
  have hp1 : ∀ x, p1AVal f (pa1 R) x = 0 := hmul (hmul (hng _ rfl (by intro h; cases h)) (hng _ rfl (by intro h; cases h))) (hng _ rfl (by intro h; cases h))
  have hpb0 : ∀ x, p1AVal f (pb0 R) x = 0 := hmul (hmul (hng _ rfl (by intro h; cases h)) (hng _ rfl (by intro h; cases h))) (hng _ rfl (by intro h; cases h))
  have hpb1 : ∀ x, p1AVal f (pb1 R) x = 0 := hmul (hmul (hng _ rfl (by intro h; cases h)) (hng _ rfl (by intro h; cases h))) (hng _ rfl (by intro h; cases h))
  have hiota1_zero : p1AVal (p1VarD f) (aiota1 R) = 0 :=
    p1AVal_d_eq_zero_of_v_and_bdry R f ⟨.iota1, rfl⟩ (fun x ↦ by rw [hV]; simp) (fun x ↦ p1AVal_zero_path R f x)
  have hgs : DifferentialGraded.gradedSign R 1 = (-1 : R) := by simp [DifferentialGraded.gradedSign]
  funext d
  have hrhs : (-(smallD1 R 0 j (0, 0, e))) d = (if d.1 = 2 * j then e else 0) - (if d.1 = 0 then e else 0) := by
    change -(smallD1Fun R 0 j (0, 0, e) d) = _
    dsimp only [smallD1Fun, Pi.zero_apply]
    split_ifs <;> ring
  rw [hrhs]
  have hmem0 : pSrcVec1 R 0 0 ∈ (graphRaw R 0).degSub 0 := fun w ↦ by
    by_cases hw : w = 1
    · subst hw; simp [pSrcVec1, singleV]
    · simp [pSrcVec1, singleV, hw]
  obtain ⟨hpa0, hpa1, hpb0_v, hpb1_v, haM_v, haN_v⟩ := graphRaw_pab_on_pSrcVec1 R 0 (Or.inl rfl)
  have hrel6 : ∀ k : Fin 3, (p1AVal (p1VarD f) (ar6 R k) (pSrcVec1 R 0 0) 5).1 0 =
      if k.1 = 0 then e else 0 := by
    intro k
    rw [p1AVal_d f (ar6 R k) hmem0, hV]
    simp only [LinearMap.zero_apply, map_zero, sub_self, zero_add, hgs, Int.negOnePow_zero, one_smul,
      neg_one_smul, Pi.neg_apply, Prod.fst_neg]
    change -(p1AVal f (liftDerivation R (p1DiagDeg (withPin := false)) (p1DiagBoundary R)
      (ofArrow (k := R) (Q := P1V false) (mkA (withPin := false) (.rel6 k) rfl))) (pSrcVec1 R 0 0) 5).1 0 = _
    rw [liftDerivation_ofArrow R _ _ (p1DiagBoundary_right R)]
    fin_cases k
    · change -(p1AVal f (aiota1 R * (aa R 0 - av R 0) * at_ R - pa0 R * ag R) (pSrcVec1 R 0 0) 5).1 0 = _
      rw [p1AVal_sub_path, hmul (hmul (hng _ rfl (by intro h; cases h))
        (p1AVal_sub_zero R f (hng _ rfl (by intro h; cases h)) (hng _ rfl (by intro h; cases h))))
        (hng _ rfl (by intro h; cases h)), zero_sub, p1AVal_cocycleE_right_g R 0 j e _ hp0]
      rw [Pi.neg_apply, Prod.fst_neg, Pi.neg_apply, neg_neg, singleV_apply_self]
      change e * (((graphRaw R 0).action false (pa0 R)).unop (pSrcVec1 R 0 ⟨0, _⟩) 4).1 0 = e
      rw [hpa0, mul_one]
    · change -(p1AVal f (aiota1 R * (aa R 1 - av R 1) * at_ R + aM R * ag R) (pSrcVec1 R 0 0) 5).1 0 = _
      rw [p1AVal_add_path, hmul (hmul (hng _ rfl (by intro h; cases h))
        (p1AVal_sub_zero R f (hng _ rfl (by intro h; cases h)) (hng _ rfl (by intro h; cases h))))
        (hng _ rfl (by intro h; cases h)), zero_add,
        p1AVal_cocycleE_right_g R 0 j e _ (hng _ rfl (by intro h; cases h))]
      rw [singleV_apply_self]
      change -(e * (((graphRaw R 0).action false (aM R)).unop (pSrcVec1 R 0 ⟨0, _⟩) 4).1 0) = 0
      rw [haM_v, mul_zero, neg_zero]
    · change -(p1AVal f (aiota1 R * (aa R 2 - av R 2) * at_ R - pa1 R * ag R) (pSrcVec1 R 0 0) 5).1 0 = _
      rw [p1AVal_sub_path, hmul (hmul (hng _ rfl (by intro h; cases h))
        (p1AVal_sub_zero R f (hng _ rfl (by intro h; cases h)) (hng _ rfl (by intro h; cases h))))
        (hng _ rfl (by intro h; cases h)), zero_sub, p1AVal_cocycleE_right_g R 0 j e _ hp1]
      rw [Pi.neg_apply, Prod.fst_neg, Pi.neg_apply, neg_neg, singleV_apply_self]
      change e * (((graphRaw R 0).action false (pa1 R)).unop (pSrcVec1 R 0 ⟨0, _⟩) 4).1 0 = 0
      rw [hpa1, mul_zero]
  have hrel7 : ∀ t : Fin (j + 3), (p1AVal (p1VarD f) (ar7_1 R) (pSrcVec1 R 0 0) 6).1 t =
      if t.1 = 0 then -e else 0 := by
    intro t
    rw [p1AVal_d f (ar7_1 R) hmem0, hV]
    simp only [LinearMap.zero_apply, map_zero, sub_self, zero_add, hgs, Int.negOnePow_zero, one_smul,
      neg_one_smul, Pi.neg_apply, Prod.fst_neg]
    change -(p1AVal f (liftDerivation R (p1DiagDeg (withPin := false)) (p1DiagBoundary R)
      (ofArrow (k := R) (Q := P1V false) (mkA (withPin := false) .rel7_1 rfl))) (pSrcVec1 R 0 0) 6).1 t = _
    rw [liftDerivation_ofArrow R _ _ (p1DiagBoundary_right R)]
    change -(p1AVal f (aiota1 R * dot3 R (ab R) (at_ R) (aq0 R) +
      (pb0 R * ag R * aq1 R 0 - aN R * ag R * aq1 R 1 + pb1 R * ag R * aq1 R 2)) (pSrcVec1 R 0 0) 6).1 t = _
    rw [p1AVal_add_path, hmul (hng _ rfl (by intro h; cases h))
      (hdot3 _ _ _ (fun _ ↦ hng _ rfl (by intro h; cases h)) (hng _ rfl (by intro h; cases h)) (fun _ ↦ hng _ rfl (by intro h; cases h))),
      zero_add, p1AVal_add_path, p1AVal_sub_path,
      p1AVal_cocycleE_sandwich R 0 j e _ _ hpb0 (hng _ rfl (by intro h; cases h)),
      p1AVal_cocycleE_sandwich R 0 j e _ _ (hng _ rfl (by intro h; cases h)) (hng _ rfl (by intro h; cases h)),
      p1AVal_cocycleE_sandwich R 0 j e _ _ hpb1 (hng _ rfl (by intro h; cases h))]
    have h1 : ((((graphRaw R j).action false (aq1 R 0)).unop
        (singleV R (graphRaw R j) 5 (e • (((graphRaw R 0).action false (pb0 R)).unop (pSrcVec1 R 0 0) 4).1, 0))) 6).1 t =
        if t.1 = 0 then e else 0 := by
      have hv : e • (((graphRaw R 0).action false (pb0 R)).unop (pSrcVec1 R 0 0) 4).1 = fun _ ↦ e := by
        funext r; fin_cases r
        change e * (((graphRaw R 0).action false (pb0 R)).unop (pSrcVec1 R 0 ⟨0, _⟩) 4).1 0 = e
        rw [hpb0_v]; simp
      rw [hv]; exact graphRaw_q1_on_5 R j 0 e t
    have h2 : ((((graphRaw R j).action false (aq1 R 1)).unop
        (singleV R (graphRaw R j) 5 (e • (((graphRaw R 0).action false (aN R)).unop (pSrcVec1 R 0 0) 4).1, 0))) 6).1 t = 0 := by
      have hv : e • (((graphRaw R 0).action false (aN R)).unop (pSrcVec1 R 0 0) 4).1 = fun _ ↦ 0 := by
        funext r; fin_cases r
        change e * (((graphRaw R 0).action false (aN R)).unop (pSrcVec1 R 0 ⟨0, _⟩) 4).1 0 = 0
        rw [haN_v, mul_zero]
      rw [hv, graphRaw_q1_on_5]; split_ifs <;> rfl
    have h3 : ((((graphRaw R j).action false (aq1 R 2)).unop
        (singleV R (graphRaw R j) 5 (e • (((graphRaw R 0).action false (pb1 R)).unop (pSrcVec1 R 0 0) 4).1, 0))) 6).1 t = 0 := by
      have hv : e • (((graphRaw R 0).action false (pb1 R)).unop (pSrcVec1 R 0 0) 4).1 = fun _ ↦ 0 := by
        funext r; fin_cases r
        change e * (((graphRaw R 0).action false (pb1 R)).unop (pSrcVec1 R 0 ⟨0, _⟩) 4).1 0 = 0
        rw [hpb1_v]; simp
      rw [hv, graphRaw_q1_on_5]; split_ifs <;> rfl
    change -((((((graphRaw R j).action false (aq1 R 0)).unop _) 6).1 t -
      ((((graphRaw R j).action false (aq1 R 1)).unop _) 6).1 t) +
      ((((graphRaw R j).action false (aq1 R 2)).unop _) 6).1 t) = _
    rw [h1, h2, h3]; split_ifs <;> ring
  rcases j with _ | _ | _ | n
  · rw [fSDR_p_δ_le1_le2 R (Or.inl rfl) (by omega)]
    change (if h : d.1 < 0 + 3 then (p1AVal (p1VarD f) (ar7_1 R) (pSrcVec1 R 0 0) 6).1 ⟨d.1, h⟩ else 0) +
      (if h : 2 * 0 ≤ d.1 then (p1AVal (p1VarD f) (ar6 R ⟨d.1 - 2 * 0, by omega⟩) (pSrcVec1 R 0 0) 5).1 0 else 0) = _
    simp only [hrel6, hrel7]; split_ifs <;> first | omega | ring
  · rw [fSDR_p_δ_le1_le2 R (Or.inl rfl) (by omega)]
    change (if h : d.1 < 1 + 3 then (p1AVal (p1VarD f) (ar7_1 R) (pSrcVec1 R 0 0) 6).1 ⟨d.1, h⟩ else 0) +
      (if h : 2 * 1 ≤ d.1 then (p1AVal (p1VarD f) (ar6 R ⟨d.1 - 2 * 1, by omega⟩) (pSrcVec1 R 0 0) 5).1 0 else 0) = _
    simp only [hrel6, hrel7]; split_ifs <;> first | omega | ring
  · rw [fSDR_p_δ_le1_le2 R (Or.inl rfl) (by omega)]
    change (if h : d.1 < 2 + 3 then (p1AVal (p1VarD f) (ar7_1 R) (pSrcVec1 R 0 0) 6).1 ⟨d.1, h⟩ else 0) +
      (if h : 2 * 2 ≤ d.1 then (p1AVal (p1VarD f) (ar6 R ⟨d.1 - 2 * 2, by omega⟩) (pSrcVec1 R 0 0) 5).1 0 else 0) = _
    simp only [hrel6, hrel7]; split_ifs <;> first | omega | ring
  · rw [fSDR_p_δ_le1_ge3 R (Or.inl rfl)]
    change (if h1 : d.1 < n + 6 then (p1AVal (p1VarD f) (ar7_1 R) (pSrcVec1 R 0 0) 6).1 ⟨d.1, h1⟩
      else if h2 : d.1 < 2 * n + 6 then (p1AVal (p1VarD f) (aiota1 R) (pSrcVec1 R 0 0) 3).2 ⟨2 * n + 5 - d.1, by change 2 * n + 5 - d.1 < n; omega⟩
      else (p1AVal (p1VarD f) (ar6 R ⟨d.1 - (2 * n + 6), by omega⟩) (pSrcVec1 R 0 0) 5).1 0) = _
    simp only [hrel6, hrel7, hiota1_zero, LinearMap.zero_apply, Pi.zero_apply, Prod.snd_zero]
    split_ifs <;> first | omega | ring

/-- Case `i = 1` of Part E (`twist_F_cocycleE`). -/
private lemma twist_F_cocycleE_one (j : ℕ) (e : R) :
    (fSDR R 1 j).p 2 ((splitRest R 1 j).δ 1 (cocycleE R 1 j e)) ⟨rfl⟩ =
      -(smallD1 R 1 j (0, 0, e)) := by
  let f := restToP1Var R 1 j 1 (cocycleE R 1 j e)
  have hV : p1VVal f = 0 := p1VVal_cocycleE_zero R 1 j e
  have hng : ∀ (l : P1Label) (hl0 : l.isPin = false), l ≠ .g → ∀ x, p1AVal f (pA R (withPin := false) l hl0) x = 0 :=
    fun l hl0 h ↦ p1AVal_cocycleE_ne_g R 1 j e l hl0 h
  have hmul : ∀ {a b : pathAlgebra R (P1V false)},
      (∀ x, p1AVal f a x = 0) → (∀ x, p1AVal f b x = 0) → ∀ x, p1AVal f (a * b) x = 0 :=
    fun ha hb ↦ p1AVal_mul_zero_of_both R f ha hb
  have hdot3 : ∀ (φ ψ : Fin 3 → pathAlgebra R (P1V false)) (s_ : pathAlgebra R (P1V false)),
      (∀ k x, p1AVal f (φ k) x = 0) → (∀ x, p1AVal f s_ x = 0) → (∀ k x, p1AVal f (ψ k) x = 0) →
      ∀ x, p1AVal f (dot3 R φ s_ ψ) x = 0 :=
    fun φ ψ s_ hφ hs hψ ↦
      p1AVal_add_zero R f
        (p1AVal_add_zero R f (hmul (hmul (hφ 0) hs) (hψ 0)) (hmul (hmul (hφ 1) hs) (hψ 1)))
        (hmul (hmul (hφ 2) hs) (hψ 2))
  have hp0 : ∀ x, p1AVal f (pa0 R) x = 0 := hmul (hmul (hng _ rfl (by intro h; cases h)) (hng _ rfl (by intro h; cases h))) (hng _ rfl (by intro h; cases h))
  have hp1 : ∀ x, p1AVal f (pa1 R) x = 0 := hmul (hmul (hng _ rfl (by intro h; cases h)) (hng _ rfl (by intro h; cases h))) (hng _ rfl (by intro h; cases h))
  have hpb0 : ∀ x, p1AVal f (pb0 R) x = 0 := hmul (hmul (hng _ rfl (by intro h; cases h)) (hng _ rfl (by intro h; cases h))) (hng _ rfl (by intro h; cases h))
  have hpb1 : ∀ x, p1AVal f (pb1 R) x = 0 := hmul (hmul (hng _ rfl (by intro h; cases h)) (hng _ rfl (by intro h; cases h))) (hng _ rfl (by intro h; cases h))
  have hiota1_zero : p1AVal (p1VarD f) (aiota1 R) = 0 :=
    p1AVal_d_eq_zero_of_v_and_bdry R f ⟨.iota1, rfl⟩ (fun x ↦ by rw [hV]; simp) (fun x ↦ p1AVal_zero_path R f x)
  have hgs : DifferentialGraded.gradedSign R 1 = (-1 : R) := by simp [DifferentialGraded.gradedSign]
  funext d
  have hrhs : (-(smallD1 R 1 j (0, 0, e))) d = (if d.1 = 2 * j then e else 0) - (if d.1 = 2 then e else 0) := by
    change -(smallD1Fun R 1 j (0, 0, e) d) = _
    dsimp only [smallD1Fun, Pi.zero_apply]
    split_ifs <;> ring
  rw [hrhs]
  have hmem1 : pSrcVec1 R 1 0 ∈ (graphRaw R 1).degSub 0 := fun w ↦ by
    by_cases hw : w = 1
    · subst hw; simp [pSrcVec1, singleV]
    · simp [pSrcVec1, singleV, hw]
  obtain ⟨hpa0, hpa1, hpb0_v, hpb1_v, haM_v, haN_v⟩ := graphRaw_pab_on_pSrcVec1 R 1 (Or.inr rfl)
  have hrel6 : ∀ k : Fin 3, (p1AVal (p1VarD f) (ar6 R k) (pSrcVec1 R 1 0) 5).1 0 =
      if k.1 = 0 then e else 0 := by
    intro k
    rw [p1AVal_d f (ar6 R k) hmem1, hV]
    simp only [LinearMap.zero_apply, map_zero, sub_self, zero_add, hgs, Int.negOnePow_zero, one_smul,
      neg_one_smul, Pi.neg_apply, Prod.fst_neg]
    change -(p1AVal f (liftDerivation R (p1DiagDeg (withPin := false)) (p1DiagBoundary R)
      (ofArrow (k := R) (Q := P1V false) (mkA (withPin := false) (.rel6 k) rfl))) (pSrcVec1 R 1 0) 5).1 0 = _
    rw [liftDerivation_ofArrow R _ _ (p1DiagBoundary_right R)]
    fin_cases k
    · change -(p1AVal f (aiota1 R * (aa R 0 - av R 0) * at_ R - pa0 R * ag R) (pSrcVec1 R 1 0) 5).1 0 = _
      rw [p1AVal_sub_path, hmul (hmul (hng _ rfl (by intro h; cases h))
        (p1AVal_sub_zero R f (hng _ rfl (by intro h; cases h)) (hng _ rfl (by intro h; cases h))))
        (hng _ rfl (by intro h; cases h)), zero_sub, p1AVal_cocycleE_right_g R 1 j e _ hp0]
      rw [Pi.neg_apply, Prod.fst_neg, Pi.neg_apply, neg_neg, singleV_apply_self]
      change e * (((graphRaw R 1).action false (pa0 R)).unop (pSrcVec1 R 1 ⟨0, _⟩) 4).1 0 = e
      rw [hpa0, mul_one]
    · change -(p1AVal f (aiota1 R * (aa R 1 - av R 1) * at_ R + aM R * ag R) (pSrcVec1 R 1 0) 5).1 0 = _
      rw [p1AVal_add_path, hmul (hmul (hng _ rfl (by intro h; cases h))
        (p1AVal_sub_zero R f (hng _ rfl (by intro h; cases h)) (hng _ rfl (by intro h; cases h))))
        (hng _ rfl (by intro h; cases h)), zero_add,
        p1AVal_cocycleE_right_g R 1 j e _ (hng _ rfl (by intro h; cases h))]
      rw [singleV_apply_self]
      change -(e * (((graphRaw R 1).action false (aM R)).unop (pSrcVec1 R 1 ⟨0, _⟩) 4).1 0) = 0
      rw [haM_v, mul_zero, neg_zero]
    · change -(p1AVal f (aiota1 R * (aa R 2 - av R 2) * at_ R - pa1 R * ag R) (pSrcVec1 R 1 0) 5).1 0 = _
      rw [p1AVal_sub_path, hmul (hmul (hng _ rfl (by intro h; cases h))
        (p1AVal_sub_zero R f (hng _ rfl (by intro h; cases h)) (hng _ rfl (by intro h; cases h))))
        (hng _ rfl (by intro h; cases h)), zero_sub, p1AVal_cocycleE_right_g R 1 j e _ hp1]
      rw [Pi.neg_apply, Prod.fst_neg, Pi.neg_apply, neg_neg, singleV_apply_self]
      change e * (((graphRaw R 1).action false (pa1 R)).unop (pSrcVec1 R 1 ⟨0, _⟩) 4).1 0 = 0
      rw [hpa1, mul_zero]
  have hrel7 : ∀ t : Fin (j + 3), (p1AVal (p1VarD f) (ar7_1 R) (pSrcVec1 R 1 0) 6).1 t =
      if t.1 = 2 then -e else 0 := by
    intro t
    rw [p1AVal_d f (ar7_1 R) hmem1, hV]
    simp only [LinearMap.zero_apply, map_zero, sub_self, zero_add, hgs, Int.negOnePow_zero, one_smul,
      neg_one_smul, Pi.neg_apply, Prod.fst_neg]
    change -(p1AVal f (liftDerivation R (p1DiagDeg (withPin := false)) (p1DiagBoundary R)
      (ofArrow (k := R) (Q := P1V false) (mkA (withPin := false) .rel7_1 rfl))) (pSrcVec1 R 1 0) 6).1 t = _
    rw [liftDerivation_ofArrow R _ _ (p1DiagBoundary_right R)]
    change -(p1AVal f (aiota1 R * dot3 R (ab R) (at_ R) (aq0 R) +
      (pb0 R * ag R * aq1 R 0 - aN R * ag R * aq1 R 1 + pb1 R * ag R * aq1 R 2)) (pSrcVec1 R 1 0) 6).1 t = _
    rw [p1AVal_add_path, hmul (hng _ rfl (by intro h; cases h))
      (hdot3 _ _ _ (fun _ ↦ hng _ rfl (by intro h; cases h)) (hng _ rfl (by intro h; cases h)) (fun _ ↦ hng _ rfl (by intro h; cases h))),
      zero_add, p1AVal_add_path, p1AVal_sub_path,
      p1AVal_cocycleE_sandwich R 1 j e _ _ hpb0 (hng _ rfl (by intro h; cases h)),
      p1AVal_cocycleE_sandwich R 1 j e _ _ (hng _ rfl (by intro h; cases h)) (hng _ rfl (by intro h; cases h)),
      p1AVal_cocycleE_sandwich R 1 j e _ _ hpb1 (hng _ rfl (by intro h; cases h))]
    have h1 : ((((graphRaw R j).action false (aq1 R 0)).unop
        (singleV R (graphRaw R j) 5 (e • (((graphRaw R 1).action false (pb0 R)).unop (pSrcVec1 R 1 0) 4).1, 0))) 6).1 t = 0 := by
      have hv : e • (((graphRaw R 1).action false (pb0 R)).unop (pSrcVec1 R 1 0) 4).1 = fun _ ↦ 0 := by
        funext r; fin_cases r
        change e * (((graphRaw R 1).action false (pb0 R)).unop (pSrcVec1 R 1 ⟨0, _⟩) 4).1 0 = 0
        rw [hpb0_v]; simp
      rw [hv, graphRaw_q1_on_5]; split_ifs <;> rfl
    have h2 : ((((graphRaw R j).action false (aq1 R 1)).unop
        (singleV R (graphRaw R j) 5 (e • (((graphRaw R 1).action false (aN R)).unop (pSrcVec1 R 1 0) 4).1, 0))) 6).1 t = 0 := by
      have hv : e • (((graphRaw R 1).action false (aN R)).unop (pSrcVec1 R 1 0) 4).1 = fun _ ↦ 0 := by
        funext r; fin_cases r
        change e * (((graphRaw R 1).action false (aN R)).unop (pSrcVec1 R 1 ⟨0, _⟩) 4).1 0 = 0
        rw [haN_v, mul_zero]
      rw [hv, graphRaw_q1_on_5]; split_ifs <;> rfl
    have h3 : ((((graphRaw R j).action false (aq1 R 2)).unop
        (singleV R (graphRaw R j) 5 (e • (((graphRaw R 1).action false (pb1 R)).unop (pSrcVec1 R 1 0) 4).1, 0))) 6).1 t =
        if t.1 = 2 then e else 0 := by
      have hv : e • (((graphRaw R 1).action false (pb1 R)).unop (pSrcVec1 R 1 0) 4).1 = fun _ ↦ e := by
        funext r; fin_cases r
        change e * (((graphRaw R 1).action false (pb1 R)).unop (pSrcVec1 R 1 ⟨0, _⟩) 4).1 0 = e
        rw [hpb1_v]; simp
      rw [hv]; exact graphRaw_q1_on_5 R j 2 e t
    change -((((((graphRaw R j).action false (aq1 R 0)).unop _) 6).1 t -
      ((((graphRaw R j).action false (aq1 R 1)).unop _) 6).1 t) +
      ((((graphRaw R j).action false (aq1 R 2)).unop _) 6).1 t) = _
    rw [h1, h2, h3]; split_ifs <;> ring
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
    simp only [hrel6, hrel7, hiota1_zero, LinearMap.zero_apply, Pi.zero_apply, Prod.snd_zero]
    split_ifs <;> first | omega | ring

/-- **Part E**: `(fSDR R i j).p 2 ((splitRest R i j).δ 1 (cocycleE R i j e)) ⟨rfl⟩ = -(smallD1 R i j (0, 0, e))`
for ALL `i, j : ℕ` and `e : R`! -/
theorem twist_F_cocycleE (i j : ℕ) (e : R) :
    (fSDR R i j).p 2 ((splitRest R i j).δ 1 (cocycleE R i j e)) ⟨rfl⟩ =
      -(smallD1 R i j (0, 0, e)) :=
  match i with
  | 0 => twist_F_cocycleE_zero R j e
  | 1 => twist_F_cocycleE_one R j e
  | m + 2 => twist_F_cocycleE_succ2 R m j e

end TwistBridgeAndE

end IntegralARC.ProjectiveLine
