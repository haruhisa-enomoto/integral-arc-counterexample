/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.GraphHomTwist1

/-! # Part C (Bridge, Additive Layer-F Twists, and Regimes 1–3)

This module proves the universal `GCoreP` Layer-F twist bridge and Regimes 1, 2, and 3 of
Part C:
`(fSDR R i j).p 2 ((splitRest R i j).δ 1 ((restSDR R i j).i 1 (0, fun _ ↦ (Pi.single k 1, 0, 0)))) ⟨rfl⟩ = smallD1 R i j (Pi.single k 1, 0, 0)`.

Structure:
- **Section 1**: Universal `GCoreP` Layer-F bridge (`gCorePRest`, `gCorePTwist`, linearity,
  cocycle & projection transfer, vanishing of `rel2P` on all of Layer F, and universal
  `p1VVal` / `p1AVal` vanishing lemmas for pure `GCorePX` blocks).
- **Section 2**: Exact additive Layer-F twists for the four pure blocks `q0`, `q1`, `aP`, `bP`:
  - `twist_F_q0`: `-z^i c0(z)`
  - `twist_F_q1`: `-z^{2i} c1(z)`
  - `twist_F_aP`: `+z^{2j} A(z^2) - z^{2j} A(z)`
  - `twist_F_bP`: `-B(z^2) + z^j B(z)`
- **Section 3**: Exact `gRel2PSDR.p (1 + 1)` projection of `(splitGFinal R i j).δ 1 ((q01, 0), 0)`
  (`= -(q01ToPolyMap R i j (c0, c1))`), plus the universal zero-`rPP` cocycle builder.
- **Section 4**: **Regime 1** (`k.1 ≤ i ∧ k.1 ≤ j`) and **Regime 2** (`i ≤ k.1 ∧ j ≤ k.1`).
- **Section 5**: **Regime 3** (`j < k.1 ∧ k.1 < i`, so `i ≥ 2`).
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra DifferentialGraded
open scoped BigOperators

section PartC1

variable (R : Type) [CommRing R]

private lemma dif_tC {α : Sort*} {p : Prop} [Decidable p] (h : p) {a : p → α} {b : ¬ p → α} :
    (if hp : p then a hp else b hp) = a h := by split_ifs; rfl

private lemma dif_fC {α : Sort*} {p : Prop} [Decidable p] (h : ¬ p) {a : p → α} {b : ¬ p → α} :
    (if hp : p then a hp else b hp) = b h := by split_ifs; rfl

private lemma if_tC {α : Sort*} {p : Prop} [Decidable p] (h : p) {a b : α} :
    (if p then a else b) = a := ite_eq_left_iff.mpr fun hn ↦ absurd h hn

private lemma if_fC {α : Sort*} {p : Prop} [Decidable p] (h : ¬ p) {a b : α} :
    (if p then a else b) = b := ite_eq_right_iff.mpr fun hp ↦ absurd hp h

/-! ## Section 1: Universal `GCoreP` Layer-F Bridge -/

/-- Lift a degree-1 `GCorePX` element directly into `RestX R i j 1` (`N = 0, AB = 0, O = 0, t = g = 0`). -/
def gCorePRest (i j : ℕ) (cp : GCorePX R i j 1) : RestX R i j 1 :=
  ((0, gBlocksELift R i j 1 ((0, 0), (0, cp)) 0), 0)

/-- Layer-F twist projection of a degree-1 `GCorePX` element. -/
def gCorePTwist (i j : ℕ) (cp : GCorePX R i j 1) : Fin (2 * (i + j) + 1) → R :=
  (fSDR R i j).p 2 ((splitRest R i j).δ 1 (gCorePRest R i j cp)) ⟨rfl⟩

lemma restToP1Var_gCorePRest (i j : ℕ) (cp : GCorePX R i j 1) :
    restToP1Var R i j 1 (gCorePRest R i j cp) = gBlocksToP1Var R i j 1 ((0, 0), (0, cp)) := rfl

lemma gCorePRest_zero (i j : ℕ) : gCorePRest R i j 0 = 0 := by
  dsimp only [gCorePRest, gBlocksELift]
  have h0 : (((0, 0), (0, (0 : GCorePX R i j 1))) : GBlocksX R i j 1) = 0 := rfl
  rw [h0, map_zero]
  change ((0, (layerGSplitEEquiv R i j 1).symm ((gCoreSplitTEquiv R i j 1).symm (0 : GNoTX R i j 1 × _), 0)), 0) = 0
  rw [map_zero]
  change ((0, (layerGSplitEEquiv R i j 1).symm (0 : _ × _)), 0) = 0
  rw [map_zero]; rfl

lemma gCorePRest_add (i j : ℕ) (cp₁ cp₂ : GCorePX R i j 1) :
    gCorePRest R i j (cp₁ + cp₂) = gCorePRest R i j cp₁ + gCorePRest R i j cp₂ := by
  dsimp only [gCorePRest]
  apply Prod.ext (Prod.ext (add_zero 0).symm ?_) (add_zero 0).symm
  dsimp only [gBlocksELift]
  change (layerGSplitEEquiv R i j 1).symm _ =
    (layerGSplitEEquiv R i j 1).symm _ + (layerGSplitEEquiv R i j 1).symm _
  rw [← map_add (layerGSplitEEquiv R i j 1).symm]; congr 1
  refine Prod.ext ?_ (add_zero 0).symm
  change (gCoreSplitTEquiv R i j 1).symm _ =
    (gCoreSplitTEquiv R i j 1).symm _ + (gCoreSplitTEquiv R i j 1).symm _
  rw [← map_add (gCoreSplitTEquiv R i j 1).symm]; congr 1
  refine Prod.ext ?_ (add_zero 0).symm
  change (gNoTToBlocksEquiv R i j 1).symm _ =
    (gNoTToBlocksEquiv R i j 1).symm _ + (gNoTToBlocksEquiv R i j 1).symm _
  rw [← map_add (gNoTToBlocksEquiv R i j 1).symm]; congr 1
  exact Prod.ext (Prod.ext (add_zero 0).symm (add_zero 0).symm) (Prod.ext (add_zero 0).symm rfl)

lemma gCorePRest_neg (i j : ℕ) (cp : GCorePX R i j 1) :
    gCorePRest R i j (-cp) = -(gCorePRest R i j cp) := by
  have h := gCorePRest_add R i j (-cp) cp
  rw [neg_add_cancel, gCorePRest_zero] at h
  exact eq_neg_of_add_eq_zero_left h.symm

lemma gCorePTwist_zero (i j : ℕ) : gCorePTwist R i j 0 = 0 := by
  dsimp only [gCorePTwist]
  have h1 : ((splitRest R i j).δ 1) (gCorePRest R i j 0) = 0 := by
    rw [gCorePRest_zero]; exact map_zero _
  have h3 : ((fSDR R i j).p (1 + 1)) (((splitRest R i j).δ 1) (gCorePRest R i j 0)) = 0 :=
    (congrArg ((fSDR R i j).p (1 + 1)) h1).trans (map_zero ((fSDR R i j).p (1 + 1)))
  exact congrFun h3 ⟨rfl⟩

lemma gCorePTwist_add (i j : ℕ) (cp₁ cp₂ : GCorePX R i j 1) :
    gCorePTwist R i j (cp₁ + cp₂) = gCorePTwist R i j cp₁ + gCorePTwist R i j cp₂ := by
  dsimp only [gCorePTwist]
  have h1 : ((splitRest R i j).δ 1) (gCorePRest R i j (cp₁ + cp₂)) =
      ((splitRest R i j).δ 1) (gCorePRest R i j cp₁) + ((splitRest R i j).δ 1) (gCorePRest R i j cp₂) := by
    rw [gCorePRest_add, map_add]
  have h2 := map_add ((fSDR R i j).p (1 + 1))
    (((splitRest R i j).δ 1) (gCorePRest R i j cp₁))
    (((splitRest R i j).δ 1) (gCorePRest R i j cp₂))
  have h3 : ((fSDR R i j).p (1 + 1)) (((splitRest R i j).δ 1) (gCorePRest R i j (cp₁ + cp₂))) =
      ((fSDR R i j).p (1 + 1)) (((splitRest R i j).δ 1) (gCorePRest R i j cp₁)) +
      ((fSDR R i j).p (1 + 1)) (((splitRest R i j).δ 1) (gCorePRest R i j cp₂)) :=
    (congrArg ((fSDR R i j).p (1 + 1)) h1).trans h2
  exact congrFun h3 ⟨rfl⟩

lemma gCorePTwist_neg (i j : ℕ) (cp : GCorePX R i j 1) :
    gCorePTwist R i j (-cp) = -(gCorePTwist R i j cp) := by
  have h := gCorePTwist_add R i j (-cp) cp
  rw [neg_add_cancel, gCorePTwist_zero] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- Any degree-1 `gCorePComplex` cocycle lifts via `gCorePRest` to a degree-1 `restComplex` cocycle! -/
lemma restComplex_d_gCorePRest_zero (i j : ℕ) (cp : GCorePX R i j 1)
    (hcp : (gCorePComplex R i j).d 1 cp = 0) :
    (restComplex R i j).d 1 (gCorePRest R i j cp) = 0 := by
  have hi : gBlocksELift R i j 1 ((0, 0), (0, cp)) 0 = (gToCorePSDR R i j).i 1 (cp, 0) :=
    (gToCorePSDR_i_deg1 R i j cp 0).symm
  have hdG : (gComplex R i j).d 1 (gBlocksELift R i j 1 ((0, 0), (0, cp)) 0) = 0 := by
    rw [hi, (gToCorePSDR R i j).d_i 1 (cp, 0)]
    have h0 : ((gCorePComplex R i j).prod (SDR.singleComplex (R := R) 1 R)).d 1 (cp, 0) = 0 :=
      Prod.ext hcp (map_zero ((SDR.singleComplex (R := R) 1 R).d 1))
    rw [h0, map_zero]
  have hng_d : (ngComplex R i j).d 1 (0, gBlocksELift R i j 1 ((0, 0), (0, cp)) 0) = 0 := by
    apply ((ngProdIso R i j).e (1 + 1)).injective
    rw [← (ngProdIso R i j).comm 1 (0, gBlocksELift R i j 1 ((0, 0), (0, cp)) 0), map_zero]
    exact Prod.ext (map_zero ((nComplex R i j).d 1)) hdG
  exact Prod.ext hng_d (splitTwist_sub_zero R (splitRestAB R i j) 1 (0, gBlocksELift R i j 1 ((0, 0), (0, cp)) 0))

/-- Projection of `restSDR` on `gCorePRest` reads `(gQBlockSDR.p 1 cp.2.2.1, 0, 0)` directly. -/
lemma restSDR_p_gCorePRest (i j : ℕ) (cp : GCorePX R i j 1) :
    (restSDR R i j).p 1 (gCorePRest R i j cp) =
      (0, fun _ ↦ ((gQBlockSDR R i j).p 1 cp.2.2.1 ⟨rfl⟩, 0, 0)) := by
  refine Prod.ext (funext fun h ↦ by have := h.down; omega) (funext fun h ↦ ?_)
  rcases h with ⟨hh⟩
  have h1 := restSDR_p_deg1_ab_zero R i j 0 (gBlocksELift R i j 1 ((0, 0), (0, cp)) 0)
  have h2 := gSDR_p_deg1_blocksELift R i j ((0, 0), (0, cp)) 0
  have h22 : ((gSDR R i j).p 1 (gBlocksELift R i j 1 ((0, 0), (0, cp)) 0)).2 ⟨rfl⟩ = 0 := by
    rw [h2.2]; rfl
  have h3 : ((((gSDR R i j).p 1 (gBlocksELift R i j 1 ((0, 0), (0, cp)) 0)).1).2 ⟨rfl⟩, (0 : Fin (i + j) → R),
      ((gSDR R i j).p 1 (gBlocksELift R i j 1 ((0, 0), (0, cp)) 0)).2 ⟨rfl⟩) =
      ((gQBlockSDR R i j).p 1 cp.2.2.1 ⟨rfl⟩, 0, 0) :=
    Prod.ext h2.1 (Prod.ext rfl h22)
  change ((restSDR R i j).p 1 (gCorePRest R i j cp)).2 ⟨rfl⟩ = ((gQBlockSDR R i j).p 1 cp.2.2.1 ⟨rfl⟩, 0, 0)
  rw [gCorePRest, h1]; exact h3

/-- Universal bridge: any degree-1 `gCorePComplex` cocycle `cp` whose `gQBlockSDR.p 1` is `C`
computes `(fSDR.p 2 ∘ δ 1 ∘ restSDR.i 1)(0, (C, 0, 0))` directly via `gCorePTwist R i j cp`! -/
lemma twist_F_C_of_gCoreP_cocycle (i j : ℕ) (C : Fin (i + j + 1) → R)
    (cp : GCorePX R i j 1)
    (hd : (gCorePComplex R i j).d 1 cp = 0)
    (hp : (gQBlockSDR R i j).p 1 cp.2.2.1 ⟨rfl⟩ = C) :
    (fSDR R i j).p 2 ((splitRest R i j).δ 1 ((restSDR R i j).i 1 (0, fun _ ↦ (C, 0, 0)))) ⟨rfl⟩ =
      gCorePTwist R i j cp := by
  have hx : (redRestComplex R i j).d 1 (0, fun _ ↦ (C, 0, 0)) = 0 :=
    Prod.ext (funext fun h ↦ by have := h.down; omega) (funext fun h ↦ by have := h.down; omega)
  have hzp : (restSDR R i j).p 1 (gCorePRest R i j cp) = (0, fun _ ↦ (C, 0, 0)) := by
    rw [restSDR_p_gCorePRest, hp]
  exact congrFun (twist_eq_of_cocycle R (splitRest R i j) (fSDR R i j) (restSDR R i j)
    (0, fun _ ↦ (C, 0, 0)) hx (gCorePRest R i j cp) (restComplex_d_gCorePRest_zero R i j cp hd) hzp) ⟨rfl⟩

/-! ### 1.1 Universal block-vanishing helpers for `gBlocksToP1Var ((0, 0), (0, cp))` -/

private lemma trans_symm_apply_left {α β γ : Type*} [AddCommMonoid α] [Module R α]
    [AddCommMonoid β] [Module R β] [AddCommMonoid γ] [Module R γ]
    (e₁ : α ≃ₗ[R] β) (e₂ : β ≃ₗ[R] γ) (c : γ) : e₁ ((e₁.trans e₂).symm c) = e₂.symm c := by
  rw [LinearEquiv.trans_symm, LinearEquiv.trans_apply, e₁.apply_symm_apply]

set_option maxHeartbeats 800000 in
/-- Unpacked raw-split components of `gBlocksToP1Var R i j 1 ((0, 0), (0, cp))`:
all `Ocod`, `Odom`, `OO` blocks vanish, and every sub-block (including `.1`/`.2` splits of `aP, bP,
q0, q1, Q`) vanishes whenever the corresponding component of `cp` vanishes. -/
lemma gRawSplit_gCoreP {i j : ℕ} (cp : GCorePX R i j 1) :
    let y := gRawSplitEquiv R i j 1 ((gRawToBlocksEquiv R i j 1).symm ((0, 0), (0, cp)))
    y.1 = 0 ∧ y.2.1 = 0 ∧
    (cp.1.1 = 0 → y.2.2.1.1 = 0) ∧
    (cp.1.2 = 0 → y.2.2.1.2 = 0) ∧
    (cp.2.1.1 = 0 → y.2.2.2.1.1 = 0) ∧
    (cp.2.1.2.1.1.1 = 0 → y.2.2.2.1.2.1.1.1 = 0) ∧
    (cp.2.1.2.1.1.2 = 0 → y.2.2.2.1.2.1.1.2 = 0) ∧
    (cp.2.1.2.1.2.1 = 0 → y.2.2.2.1.2.1.2.1 = 0) ∧
    (cp.2.1.2.1.2.2 = 0 → y.2.2.2.1.2.1.2.2 = 0) ∧
    (cp.2.1.2.2 = 0 → y.2.2.2.1.2.2 = 0) ∧
    (cp.2.2.1.1.1.1 = 0 → y.2.2.2.2.1.1.1.1 = 0) ∧
    (cp.2.2.1.1.1.2 = 0 → y.2.2.2.2.1.1.1.2 = 0) ∧
    (cp.2.2.1.1.2.1 = 0 → y.2.2.2.2.1.1.2.1 = 0) ∧
    (cp.2.2.1.1.2.2 = 0 → y.2.2.2.2.1.1.2.2 = 0) ∧
    (cp.2.2.1.2.1 = 0 → y.2.2.2.2.1.2.1 = 0) ∧
    (cp.2.2.1.2.2 = 0 → y.2.2.2.2.1.2.2 = 0) ∧
    (cp.2.2.2 = 0 → y.2.2.2.2.2 = 0) := by
  rcases cp with ⟨⟨hP, pB⟩, ⟨⟨rel2P, ⟨⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩, rPP⟩⟩, ⟨⟨⟨⟨q01, q02⟩, ⟨q11, q12⟩⟩, ⟨Q1, Q2⟩⟩, u⟩⟩⟩
  dsimp only
  have hy := trans_symm_apply_left R (gRawSplitEquiv R i j 1)
    (LinearEquiv.prodCongr
      (LinearEquiv.prodCongr
        (LinearEquiv.prodCongr
          (LinearEquiv.prodCongr
            (packLeftSym R 3 (.pKind i) 2 (-1) (-2) 1 (graphDim_p0 i).1 (graphDim_p0 i).2 (graphDim_p1 i).1 (graphDim_p1 i).2 (by omega) (by omega))
            (packKronBilin R (.pKind i) (.poly 3) 1 0 (-1) 1 (graphDim_p0 i).1 (graphDim_p0 i).2 (graphDim_p1 i).1 (graphDim_p1 i).2 rfl rfl rfl rfl (by omega) (by omega)))
          (LinearEquiv.prodCongr
            (packLeftSym R 4 (.pPrimeKind i) 1 0 (-1) 1 (graphDim_r2 i).1 (graphDim_r2 i).2 (graphDim_r3 i).1 (graphDim_r3 i).2 (by omega) (by omega))
            (packKronRHom R (.pPrimeKind i) (.poly 3) 1 (graphDim_r2 i).1 (graphDim_r2 i).2 (graphDim_r3 i).1 (graphDim_r3 i).2 rfl rfl rfl rfl)))
        (LinearEquiv.prodCongr
          (LinearEquiv.prodCongr
            (packKronBilin R (.poly 3) (.poly (j + 3)) 2 (-1) (-2) 1 rfl rfl rfl rfl rfl rfl rfl rfl (by omega) (by omega))
            (LinearEquiv.prodCongr
              (packLeftSym R 3 (.poly 3) 1 0 (-1) 1 rfl rfl rfl rfl (by omega) (by omega))
              (packLeftSym R 3 (.poly 3) 1 0 (-1) 1 rfl rfl rfl rfl (by omega) (by omega))))
          (packKronRHom R (.poly 3) (.pPrimeKind j) 1 rfl rfl rfl rfl (graphDim_r2 j).1 (graphDim_r2 j).2 (graphDim_r3 j).1 (graphDim_r3 j).2)))
      (LinearEquiv.prodCongr
        (LinearEquiv.prodCongr
          (packLeftSym R 4 (.poly 3) 1 0 (-1) 1 rfl rfl rfl rfl (by omega) (by omega))
          (packKronRHom R (.poly 3) (.poly 3) 1 rfl rfl rfl rfl rfl rfl rfl rfl))
        (LinearEquiv.prodCongr
          (LinearEquiv.prodCongr
            (packKronBilin R (.pKind i) (.pPrimeKind j) 1 0 (-1) 1 (graphDim_p0 i).1 (graphDim_p0 i).2 (graphDim_p1 i).1 (graphDim_p1 i).2 (graphDim_r2 j).1 (graphDim_r2 j).2 (graphDim_r3 j).1 (graphDim_r3 j).2 (by omega) (by omega))
            (packKronRHom R (.pKind i) (.pKind j) 1 (graphDim_p0 i).1 (graphDim_p0 i).2 (graphDim_p1 i).1 (graphDim_p1 i).2 (graphDim_p0 j).1 (graphDim_p0 j).2 (graphDim_p1 j).1 (graphDim_p1 j).2))
          (LinearEquiv.prodCongr
            (LinearEquiv.prodCongr
              (packKronBilin R (.pPrimeKind i) (.poly (j + 3)) 2 (-1) (-2) 1 (graphDim_r2 i).1 (graphDim_r2 i).2 (graphDim_r3 i).1 (graphDim_r3 i).2 rfl rfl rfl rfl (by omega) (by omega))
              (LinearEquiv.prodCongr
                (LinearEquiv.prodCongr
                  (packLeftSym R 3 (.pPrimeKind i) 1 0 (-1) 1 (graphDim_r2 i).1 (graphDim_r2 i).2 (graphDim_r3 i).1 (graphDim_r3 i).2 (by omega) (by omega))
                  (packLeftSym R 3 (.pPrimeKind i) 1 0 (-1) 1 (graphDim_r2 i).1 (graphDim_r2 i).2 (graphDim_r3 i).1 (graphDim_r3 i).2 (by omega) (by omega)))
                (packKronRHom R (.pPrimeKind i) (.pPrimeKind j) 1 (graphDim_r2 i).1 (graphDim_r2 i).2 (graphDim_r3 i).1 (graphDim_r3 i).2 (graphDim_r2 j).1 (graphDim_r2 j).2 (graphDim_r3 j).1 (graphDim_r3 j).2)))
            (LinearEquiv.prodCongr
              (LinearEquiv.prodCongr
                (LinearEquiv.prodCongr (packRightSymQ R j 1) (packRightSymQ R j 1))
                (packKronRHom R (.poly (i + 3)) (.poly (j + 3)) 1 rfl rfl rfl rfl rfl rfl rfl rfl))
              (v45Equiv R i j 4 (Or.inl rfl) 1))))))
    ((0, 0), (0, ((hP, pB), ((rel2P, (((a1, a2), (b1, b2)), rPP)), ((((q01, q02), (q11, q12)), (Q1, Q2)), u)))))
  change gRawSplitEquiv R i j 1 ((gRawToBlocksEquiv R i j 1).symm _) = _ at hy
  have h1 : ∀ {A B : Type} [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B]
      {e : A ≃ₗ[R] B} {a : A} {b : B}, a = e.symm b → b = 0 → a = 0 := fun h hb ↦ by rw [h, hb, map_zero]
  have hs : ∀ {A B C D : Type} [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B]
      [AddCommMonoid C] [Module R C] [AddCommMonoid D] [Module R D]
      {e : A ≃ₗ[R] C} {f : B ≃ₗ[R] D} {z : A × B} {a : C} {b : D},
      z = (e.prodCongr f).symm (a, b) → z.1 = e.symm a ∧ z.2 = f.symm b :=
    fun h ↦ ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  obtain ⟨r1, r2⟩ := hs hy
  obtain ⟨r21, r22⟩ := hs r2
  obtain ⟨rPH, rFin⟩ := hs r22
  obtain ⟨rHP, rP⟩ := hs rPH
  obtain ⟨rRel2A, rQU⟩ := hs rFin
  obtain ⟨rRel2P, rAR⟩ := hs rRel2A
  obtain ⟨rAB, rRPP⟩ := hs rAR
  obtain ⟨rA, rB⟩ := hs rAB
  obtain ⟨rA1, rA2⟩ := hs rA
  obtain ⟨rB1, rB2⟩ := hs rB
  obtain ⟨rQB, rU⟩ := hs rQU
  obtain ⟨rQ01, rQ⟩ := hs rQB
  obtain ⟨rQ0, rQ1⟩ := hs rQ01
  obtain ⟨rQ0_1, rQ0_2⟩ := hs rQ0
  obtain ⟨rQ1_1, rQ1_2⟩ := hs rQ1
  refine ⟨h1 r1 rfl, h1 r21 rfl, h1 rHP, h1 rP, h1 rRel2P, h1 rA1, h1 rA2, h1 rB1, h1 rB2,
    h1 rRPP, h1 rQ0_1, h1 rQ0_2, h1 rQ1_1, h1 rQ1_2,
    fun h ↦ by
      have := (congrArg Prod.fst rQ).trans (by rw [h])
      exact this.trans (Prod.ext (map_zero _) (map_zero _)),
    fun h ↦ by
      have := (congrArg Prod.snd rQ).trans (by rw [h])
      exact this.trans (Prod.ext (map_zero _) (map_zero _)),
    h1 rU⟩

/-- Universal `p1VVal = 0` criterion for `cp : GCorePX R i j 1`: whenever `pB = 0`, `rPP = 0`,
`Q.1 = 0`, and `u = 0`, the entire vertex map `p1VVal (gBlocksToP1Var ((0, 0), (0, cp)))` is `0`! -/
lemma p1VVal_gCoreP_zero {i j : ℕ} (cp : GCorePX R i j 1)
    (hpB : cp.1.2 = 0) (hrPP : cp.2.1.2.2 = 0) (hQ1 : cp.2.2.1.2.1 = 0) (hu : cp.2.2.2 = 0) :
    p1VVal (gBlocksToP1Var R i j 1 ((0, 0), (0, cp))) = 0 := by
  let b : GBlocksX R i j 1 := ((0, 0), (0, cp))
  let p := gNoTUnpackEquiv R i j 1 ((gNoTToBlocksEquiv R i j 1).symm b)
  let y := gRawSplitEquiv R i j 1 p
  have hp_eq : p = (gRawSplitEquiv R i j 1).symm y := ((gRawSplitEquiv R i j 1).symm_apply_apply p).symm
  have hsub : p = (gRawToBlocksEquiv R i j 1).symm b := (gNoTUnpackEquiv R i j 1).apply_symm_apply _
  have hy_all := gRawSplit_gCoreP R cp
  have hy1 : y.1 = 0 := by change (gRawSplitEquiv R i j 1 p).1 = 0; rw [hsub]; exact hy_all.1
  have hy21 : y.2.1 = 0 := by change (gRawSplitEquiv R i j 1 p).2.1 = 0; rw [hsub]; exact hy_all.2.1
  have hypB : y.2.2.1.2 = 0 := by change (gRawSplitEquiv R i j 1 p).2.2.1.2 = 0; rw [hsub]; exact hy_all.2.2.2.1 hpB
  have hyrPP : y.2.2.2.1.2.2 = 0 := by change (gRawSplitEquiv R i j 1 p).2.2.2.1.2.2 = 0; rw [hsub]; exact hy_all.2.2.2.2.2.2.2.2.2.1 hrPP
  have hyQ1 : y.2.2.2.2.1.2.1 = 0 := by change (gRawSplitEquiv R i j 1 p).2.2.2.2.1.2.1 = 0; rw [hsub]; exact hy_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hQ1
  have hyu : y.2.2.2.2.2 = 0 := by change (gRawSplitEquiv R i j 1 p).2.2.2.2.2 = 0; rw [hsub]; exact hy_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hu
  apply LinearMap.ext; intro v; funext w
  have hv_split : v = ∑ u : Fin 8, singleV R (graphRaw R i) u (v u) := by
    funext t; rw [Finset.sum_apply, Finset.sum_eq_single t]
    · exact (singleV_apply_self R (graphRaw R i) t (v t)).symm
    · intro u _ hut; exact singleV_apply_ne R (graphRaw R i) (Ne.symm hut) (v u)
    · intro ha; exact absurd (Finset.mem_univ t) ha
  have hsingle : ∀ (u : Fin 8), p1VVal (gBlocksToP1Var R i j 1 b) (singleV R (graphRaw R i) u (v u)) w = 0 := fun u ↦ by
    by_cases hwu : w = u
    · subst hwu
      fin_cases w
      · change p1VVal (gBlocksToP1Var R i j 1 b) (singleV R (graphRaw R i) 0 (v 0)) 0 = 0
        rw [p1VVal_gBlocksToP1Var R b 0 (by decide) (v 0)]
        change p.1.1.1.1.toLM (v 0) = 0; rw [hp_eq]
        change y.2.2.1.2.1.1.toLM (v 0) = 0; rw [hypB]; exact LinearMap.zero_apply _
      · change p1VVal (gBlocksToP1Var R i j 1 b) (singleV R (graphRaw R i) 1 (v 1)) 1 = 0
        rw [p1VVal_gBlocksToP1Var R b 1 (by decide) (v 1)]
        change p.1.1.1.2.toLM (v 1) = 0; rw [hp_eq]
        change y.2.2.1.2.1.2.toLM (v 1) = 0; rw [hypB]; exact LinearMap.zero_apply _
      · change p1VVal (gBlocksToP1Var R i j 1 b) (singleV R (graphRaw R i) 2 (v 2)) 2 = 0
        rw [p1VVal_gBlocksToP1Var R b 2 (by decide) (v 2)]
        change p.1.2.1.1.1.toLM (v 2) = 0; rw [hp_eq]
        change ((hom2RSplit R (r1Dim0_2 i) (graphDim1 i 2) 3 (r1Dim0_2 j) (graphDim1 j 2) 3 1).symm
          ((y.2.2.2.1.2.2.1.1, y.1.1.2.2.1.1), (y.1.2.2.1.1, y.2.1.2.1.1))).toLM (v 2) = 0
        rw [hyrPP, hy1, hy21]
        have hz : ((hom2RSplit R (r1Dim0_2 i) (graphDim1 i 2) 3 (r1Dim0_2 j) (graphDim1 j 2) 3 1).symm 0).toLM (v 2) = 0 := by
          rw [map_zero]; exact LinearMap.zero_apply _
        exact hz
      · change p1VVal (gBlocksToP1Var R i j 1 b) (singleV R (graphRaw R i) 3 (v 3)) 3 = 0
        rw [p1VVal_gBlocksToP1Var R b 3 (by decide) (v 3)]
        change p.1.2.1.1.2.toLM (v 3) = 0; rw [hp_eq]
        change ((hom2RSplit R (r1Dim0_3 i) (graphDim1 i 3) 4 (r1Dim0_3 j) (graphDim1 j 3) 4 1).symm
          ((y.2.2.2.1.2.2.1.2, y.1.1.2.2.1.2), (y.1.2.2.1.2, y.2.1.2.1.2))).toLM (v 3) = 0
        rw [hyrPP, hy1, hy21]
        have hz : ((hom2RSplit R (r1Dim0_3 i) (graphDim1 i 3) 4 (r1Dim0_3 j) (graphDim1 j 3) 4 1).symm 0).toLM (v 3) = 0 := by
          rw [map_zero]; exact LinearMap.zero_apply _
        exact hz
      · change p1VVal (gBlocksToP1Var R i j 1 b) (singleV R (graphRaw R i) 4 (v 4)) 4 = 0
        rw [p1VVal_gBlocksToP1Var R b 4 (by decide) (v 4)]
        change p.1.2.2.2.toLM (v 4) = 0; rw [hp_eq]
        change y.2.2.2.2.2.toLM (v 4) = 0; rw [hyu]; exact LinearMap.zero_apply _
      · change p1VVal (gBlocksToP1Var R i j 1 b) (singleV R (graphRaw R i) 5 (v 5)) 5 = 0
        refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0)
        fin_cases r
        have hv5 := hEval_vVal_gBlocks R b
        have hv_eq : singleV R (graphRaw R i) 5 (v 5) = ((v 5).1 0) • hVec R i := by
          funext t; by_cases ht : t = 5
          · subst ht; rw [Pi.smul_apply, singleV_apply_self, hVec, singleV_apply_self]
            refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0)
            fin_cases r; simp
          · rw [Pi.smul_apply, singleV_apply_ne R _ ht, hVec, singleV_apply_ne R _ ht, smul_zero]
        rw [hv_eq, map_smul]
        change (v 5).1 0 * hEval R j (p1VVal (gBlocksToP1Var R i j 1 b) (hVec R i)) = 0
        rw [hv5]; simp
      · change p1VVal (gBlocksToP1Var R i j 1 b) (singleV R (graphRaw R i) 6 (v 6)) 6 = 0
        rw [p1VVal_gBlocksToP1Var R b 6 (by decide) (v 6)]
        change p.1.2.2.1.1.1.toLM (v 6) = 0; rw [hp_eq]
        change y.2.2.2.2.1.2.1.1.toLM (v 6) = 0; rw [hyQ1]; exact LinearMap.zero_apply _
      · change p1VVal (gBlocksToP1Var R i j 1 b) (singleV R (graphRaw R i) 7 (v 7)) 7 = 0
        rw [p1VVal_gBlocksToP1Var R b 7 (by decide) (v 7)]
        change p.1.2.2.1.1.2.toLM (v 7) = 0; rw [hp_eq]
        change y.2.2.2.2.1.2.1.2.toLM (v 7) = 0; rw [hyQ1]; exact LinearMap.zero_apply _
    · unfold gBlocksToP1Var gNoTToP1Var
      rw [p1VVal_layerGToP1Var, singleV_apply_ne R _ hwu, map_zero]
  rw [hv_split, map_sum, Finset.sum_apply]
  exact Finset.sum_eq_zero fun u _ ↦ hsingle u

/-- Universal `p1AVal = 0` criterion for `cp : GCorePX R i j 1` (fine-grained: separates `.abv`/`.abvR`,
`.q`/`.qR`, and `kron 2` via `cp.2.2.1.2.2`). -/
lemma p1AVal_gCoreP_zero_of_label {i j : ℕ} (cp : GCorePX R i j 1)
    (l : P1Label) (hl0 : l.isPin = false)
    (hl :
      (∀ isX, l = .kron 0 isX → cp.1.2 = 0) ∧
      (∀ isX, l = .kron 1 isX → cp.2.1.2.2 = 0) ∧
      (∀ isX, l = .kron 2 isX → cp.2.2.1.2.2 = 0) ∧
      (l = .h1 ∨ l = .h0 → cp.1.1 = 0) ∧
      (∀ k, l = .abv 0 k → cp.2.1.2.1.1.1 = 0) ∧
      (∀ k, l = .abvR 0 k → cp.2.1.2.1.1.2 = 0) ∧
      (∀ k, l = .abv 1 k → cp.2.1.2.1.2.1 = 0) ∧
      (∀ k, l = .abvR 1 k → cp.2.1.2.1.2.2 = 0) ∧
      (∀ k, l = .q 0 k → cp.2.2.1.1.1.1 = 0) ∧
      (∀ k, l = .qR 0 k → cp.2.2.1.1.1.2 = 0) ∧
      (∀ k, l = .q 1 k → cp.2.2.1.1.2.1 = 0) ∧
      (∀ k, l = .qR 1 k → cp.2.2.1.1.2.2 = 0) ∧
      (l = .rel2 ∨ l = .rel2S → cp.2.1.1 = 0))
    (x : (graphRaw R i).Carrier) :
    p1AVal (gBlocksToP1Var R i j 1 ((0, 0), (0, cp))) (pA R (withPin := false) l hl0) x = 0 := by
  let b : GBlocksX R i j 1 := ((0, 0), (0, cp))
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
          have hy_all := gRawSplit_gCoreP R cp
          have hy1 : y.1 = 0 := by change (gRawSplitEquiv R i j 1 p).1 = 0; rw [hsub]; exact hy_all.1
          have hy21 : y.2.1 = 0 := by change (gRawSplitEquiv R i j 1 p).2.1 = 0; rw [hsub]; exact hy_all.2.1
          cases l with
          | kron w isX =>
            fin_cases w
            · have hy : y.2.2.1.2 = 0 := by
                change (gRawSplitEquiv R i j 1 p).2.2.1.2 = 0; rw [hsub]
                exact hy_all.2.2.2.1 (hl.1 isX rfl)
              cases isX
              · change p.1.1.2.2 = 0; rw [hp_eq]; change y.2.2.1.2.2.2 = 0; rw [hy]; rfl
              · change p.1.1.2.1 = 0; rw [hp_eq]; change y.2.2.1.2.2.1 = 0; rw [hy]; rfl
            · have hy : y.2.2.2.1.2.2 = 0 := by
                change (gRawSplitEquiv R i j 1 p).2.2.2.1.2.2 = 0; rw [hsub]
                exact hy_all.2.2.2.2.2.2.2.2.2.1 (hl.2.1 isX rfl)
              cases isX
              · change p.1.2.1.2.2 = 0; rw [hp_eq]
                change (hom2RSplit R (r1Dim0_2 i) (graphDim1 i 2) 3 (r1Dim0_3 j) (graphDim1 j 3) 4 0).symm
                  ((y.2.2.2.1.2.2.2.2, y.1.1.2.2.2.2), (y.1.2.2.2.2, y.2.1.2.2.2)) = 0
                rw [hy, hy1, hy21]
                exact map_zero (hom2RSplit R (r1Dim0_2 i) (graphDim1 i 2) 3 (r1Dim0_3 j) (graphDim1 j 3) 4 0).symm
              · change p.1.2.1.2.1 = 0; rw [hp_eq]
                change (hom2RSplit R (r1Dim0_2 i) (graphDim1 i 2) 3 (r1Dim0_3 j) (graphDim1 j 3) 4 0).symm
                  ((y.2.2.2.1.2.2.2.1, y.1.1.2.2.2.1), (y.1.2.2.2.1, y.2.1.2.2.1)) = 0
                rw [hy, hy1, hy21]
                exact map_zero (hom2RSplit R (r1Dim0_2 i) (graphDim1 i 2) 3 (r1Dim0_3 j) (graphDim1 j 3) 4 0).symm
            · have hy : y.2.2.2.2.1.2.2 = 0 := by
                change (gRawSplitEquiv R i j 1 p).2.2.2.2.1.2.2 = 0; rw [hsub]
                exact hy_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (hl.2.2.1 isX rfl)
              cases isX
              · change p.1.2.2.1.2.2 = 0; rw [hp_eq]; change y.2.2.2.2.1.2.2.2 = 0; rw [hy]; rfl
              · change p.1.2.2.1.2.1 = 0; rw [hp_eq]; change y.2.2.2.2.1.2.2.1 = 0; rw [hy]; rfl
          | h1 =>
            have hy : y.2.2.1.1 = 0 := by
              change (gRawSplitEquiv R i j 1 p).2.2.1.1 = 0; rw [hsub]
              exact hy_all.2.2.1 (hl.2.2.2.1 (Or.inl rfl))
            change p.2.1.1 = 0; rw [hp_eq]
            change (hom2SplitCod0 R (graphDim0 i 1) (graphDim1 i 1) (r1Dim0_2 j) 3 (graphDim1 j 2) 0).symm
              (y.2.2.1.1.1, y.1.1.1.2.1) = 0
            rw [hy, hy1]; exact map_zero _
          | h0 =>
            have hy : y.2.2.1.1 = 0 := by
              change (gRawSplitEquiv R i j 1 p).2.2.1.1 = 0; rw [hsub]
              exact hy_all.2.2.1 (hl.2.2.2.1 (Or.inr rfl))
            change p.2.1.2 = 0; rw [hp_eq]
            change (hom2SplitCod0 R (graphDim0 i 0) (graphDim1 i 0) (r1Dim0_3 j) 4 (graphDim1 j 3) (-1)).symm
              (y.2.2.1.1.2, y.1.1.1.2.2) = 0
            rw [hy, hy1]; exact map_zero _
          | abv w k =>
            fin_cases w
            · have hy : y.2.2.2.1.2.1.1.1 = 0 := by
                change (gRawSplitEquiv R i j 1 p).2.2.2.1.2.1.1.1 = 0; rw [hsub]
                exact hy_all.2.2.2.2.2.1 (hl.2.2.2.2.1 k rfl)
              change p.2.2.1.1 k = 0; rw [hp_eq]
              change (hom2SplitDom0 R (r1Dim0_3 i) 4 (graphDim1 i 3) 1 0 0).symm
                (y.2.2.2.1.2.1.1.1 k, y.1.2.1.2.1.1 k) = 0
              rw [hy, hy1]; exact map_zero _
            · have hy : y.2.2.2.1.2.1.2.1 = 0 := by
                change (gRawSplitEquiv R i j 1 p).2.2.2.1.2.1.2.1 = 0; rw [hsub]
                exact hy_all.2.2.2.2.2.2.2.1 (hl.2.2.2.2.2.2.1 k rfl)
              change p.2.2.2.1.1 k = 0; rw [hp_eq]
              change (hom2SplitDom0 R (r1Dim0_3 i) 4 (graphDim1 i 3) 1 0 0).symm
                (y.2.2.2.1.2.1.2.1 k, y.1.2.1.2.2.1 k) = 0
              rw [hy, hy1]; exact map_zero _
            · simp [labelLayer] at hl2
          | abvR w k =>
            fin_cases w
            · have hy : y.2.2.2.1.2.1.1.2 = 0 := by
                change (gRawSplitEquiv R i j 1 p).2.2.2.1.2.1.1.2 = 0; rw [hsub]
                exact hy_all.2.2.2.2.2.2.1 (hl.2.2.2.2.2.1 k rfl)
              change p.2.2.1.2 k = 0; rw [hp_eq]
              change (hom2SplitDom0 R (r1Dim0_2 i) 3 (graphDim1 i 2) 1 0 (-1)).symm
                (y.2.2.2.1.2.1.1.2 k, y.1.2.1.2.1.2 k) = 0
              rw [hy, hy1]; exact map_zero _
            · have hy : y.2.2.2.1.2.1.2.2 = 0 := by
                change (gRawSplitEquiv R i j 1 p).2.2.2.1.2.1.2.2 = 0; rw [hsub]
                exact hy_all.2.2.2.2.2.2.2.2.1 (hl.2.2.2.2.2.2.2.1 k rfl)
              change p.2.2.2.1.2 k = 0; rw [hp_eq]
              change (hom2SplitDom0 R (r1Dim0_2 i) 3 (graphDim1 i 2) 1 0 (-1)).symm
                (y.2.2.2.1.2.1.2.2 k, y.1.2.1.2.2.2 k) = 0
              rw [hy, hy1]; exact map_zero _
            · simp [labelLayer] at hl2
          | c k =>
            change p.2.2.2.2.1.1 k = 0; rw [hp_eq]
            change (hom2SplitDom0 R (r1Dim0_3 i) 4 (graphDim1 i 3) 1 0 0).symm
              (y.1.1.2.1.1 k, y.2.1.1.1 k) = 0
            rw [hy1, hy21]; exact map_zero _
          | cR k =>
            change p.2.2.2.2.1.2 k = 0; rw [hp_eq]
            change (hom2SplitDom0 R (r1Dim0_2 i) 3 (graphDim1 i 2) 1 0 (-1)).symm
              (y.1.1.2.1.2 k, y.2.1.1.2 k) = 0
            rw [hy1, hy21]; exact map_zero _
          | q w k =>
            fin_cases w
            · have hy : y.2.2.2.2.1.1.1.1 = 0 := by
                change (gRawSplitEquiv R i j 1 p).2.2.2.2.1.1.1.1 = 0; rw [hsub]
                exact hy_all.2.2.2.2.2.2.2.2.2.2.1 (hl.2.2.2.2.2.2.2.2.1 k rfl)
              change p.2.2.2.2.2.1.1 k = 0; rw [hp_eq]; change y.2.2.2.2.1.1.1.1 k = 0; rw [hy]; rfl
            · have hy : y.2.2.2.2.1.1.2.1 = 0 := by
                change (gRawSplitEquiv R i j 1 p).2.2.2.2.1.1.2.1 = 0; rw [hsub]
                exact hy_all.2.2.2.2.2.2.2.2.2.2.2.2.1 (hl.2.2.2.2.2.2.2.2.2.2.1 k rfl)
              change p.2.2.2.2.2.2.1.1 k = 0; rw [hp_eq]; change y.2.2.2.2.1.1.2.1 k = 0; rw [hy]; rfl
          | qR w k =>
            fin_cases w
            · have hy : y.2.2.2.2.1.1.1.2 = 0 := by
                change (gRawSplitEquiv R i j 1 p).2.2.2.2.1.1.1.2 = 0; rw [hsub]
                exact hy_all.2.2.2.2.2.2.2.2.2.2.2.1 (hl.2.2.2.2.2.2.2.2.2.1 k rfl)
              change p.2.2.2.2.2.1.2 k = 0; rw [hp_eq]; change y.2.2.2.2.1.1.1.2 k = 0; rw [hy]; rfl
            · have hy : y.2.2.2.2.1.1.2.2 = 0 := by
                change (gRawSplitEquiv R i j 1 p).2.2.2.2.1.1.2.2 = 0; rw [hsub]
                exact hy_all.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (hl.2.2.2.2.2.2.2.2.2.2.2.1 k rfl)
              change p.2.2.2.2.2.2.1.2 k = 0; rw [hp_eq]; change y.2.2.2.2.1.1.2.2 k = 0; rw [hy]; rfl
          | rel1 k =>
            change p.2.2.2.2.2.2.2.1.1 k = 0; rw [hp_eq]
            change y.1.1.1.1.1 k = 0; rw [hy1]; rfl
          | rel1S k =>
            change p.2.2.2.2.2.2.2.1.2 k = 0; rw [hp_eq]
            change y.1.1.1.1.2 k = 0; rw [hy1]; rfl
          | rel2 =>
            have hy : y.2.2.2.1.1 = 0 := by
              change (gRawSplitEquiv R i j 1 p).2.2.2.1.1 = 0; rw [hsub]
              exact hy_all.2.2.2.2.1 (hl.2.2.2.2.2.2.2.2.2.2.2.2 (Or.inl rfl))
            change p.2.2.2.2.2.2.2.2.1 = 0; rw [hp_eq]
            change (hom2SplitDom0 R (r1Dim0_3 i) 4 (graphDim1 i 3) (j + 3) 0 (-1)).symm
              (y.2.2.2.1.1.1, y.1.2.1.1.1) = 0
            rw [hy, hy1]; exact map_zero _
          | rel2S =>
            have hy : y.2.2.2.1.1 = 0 := by
              change (gRawSplitEquiv R i j 1 p).2.2.2.1.1 = 0; rw [hsub]
              exact hy_all.2.2.2.2.1 (hl.2.2.2.2.2.2.2.2.2.2.2.2 (Or.inr rfl))
            change p.2.2.2.2.2.2.2.2.2 = 0; rw [hp_eq]
            change (hom2SplitDom0 R (r1Dim0_2 i) 3 (graphDim1 i 2) (j + 4) 0 (-2)).symm
              (y.2.2.2.1.1.2, y.1.2.1.1.2) = 0
            rw [hy, hy1]; exact map_zero _
          | g => exact absurd rfl hlg
          | t => exact absurd rfl hlt
          | eta => simp [P1Label.isPin] at hl0
          | iota1 | iota00 | iota01 | iotaR0 | iotaRX | iotaRY | mn _ | mnR _ _ | vz _ _ | vzR _ _
          | rel3 _ | rel3S _ | rel4 _ | rel4S _ | rel4U _ | rel4W | rel5 _ | rel5S _
          | rel6 _ | rel6S _ | rel7_1 | rel7_0 | rel7S _ => simp [labelLayer] at hl2
        unfold gBlocksToP1Var gNoTToP1Var
        rw [p1AVal_layerGToP1Var_of_layer2 R _ ⟨l, hl0⟩ hl2]
        have hval : (((layerGSplitEEquiv R i j 1).symm
            ((gCoreSplitTEquiv R i j 1).symm ((gNoTToBlocksEquiv R i j 1).symm b, 0), 0)).2 ⟨⟨l, hl0⟩, hl2⟩) = 0 := by
          dsimp only [layerGSplitEEquiv, LinearEquiv.coe_symm_mk]; rw [dif_fC hlg]
          dsimp only [gCoreSplitTEquiv, LinearEquiv.coe_symm_mk]; rw [dif_fC hlt]; exact hzero
        rw [hval]
        have hto : (0 : AHom R i j ⟨l, hl0⟩ 1).toLM (x l.tgt) = 0 := by
          dsimp only [Hom2.toLM, LinearMap.coe_mk, AddHom.coe_mk]; split_ifs <;> rfl
        rw [hto, map_zero]
  · exact p1AVal_gBlocks_nonlayer2_zero R b l hl0 hl2 x

private lemma p1AVal_mul_zero_both {i j : ℕ} {s : ℤ} (f : P1Var0 R i j s)
    (a b : pathAlgebra R (P1V false))
    (ha : ∀ x, p1AVal f a x = 0) (hb : ∀ x, p1AVal f b x = 0) (x : (graphRaw R i).Carrier) :
    p1AVal f (a * b) x = 0 := by
  rw [p1AVal_mul_path, ha, hb, map_zero, add_zero]

private lemma p1AVal_mul_left_zero {i j : ℕ} {s : ℤ} (f : P1Var0 R i j s)
    (a b : pathAlgebra R (P1V false))
    (ha : ∀ x, p1AVal f a x = 0) (x : (graphRaw R i).Carrier) :
    p1AVal f (a * b) x = p1AVal f b (((graphRaw R i).action false a).unop x) := by
  rw [p1AVal_mul_path, ha, map_zero, add_zero]

private lemma p1AVal_mul_right_zero {i j : ℕ} {s : ℤ} (f : P1Var0 R i j s)
    (a b : pathAlgebra R (P1V false))
    (hb : ∀ x, p1AVal f b x = 0) (x : (graphRaw R i).Carrier) :
    p1AVal f (a * b) x = ((graphRaw R j).action false b).unop (p1AVal f a x) := by
  rw [p1AVal_mul_path, hb, zero_add]

private lemma p1AVal_dot3_zeroC {i j : ℕ} {s : ℤ} (f : P1Var0 R i j s)
    (φ : Fin 3 → pathAlgebra R (P1V false)) (sm : pathAlgebra R (P1V false))
    (ψ : Fin 3 → pathAlgebra R (P1V false))
    (hφ : ∀ k x, p1AVal f (φ k) x = 0)
    (hsm : ∀ x, p1AVal f sm x = 0)
    (hψ : ∀ k x, p1AVal f (ψ k) x = 0) (x : (graphRaw R i).Carrier) :
    p1AVal f (dot3 R φ sm ψ) x = 0 := by
  dsimp only [dot3]
  have ht : ∀ k, p1AVal f (φ k * sm * ψ k) x = 0 := fun k ↦
    p1AVal_mul_zero_both R f (φ k * sm) (ψ k)
      (fun y ↦ p1AVal_mul_zero_both R f (φ k) sm (hφ k) hsm y) (hψ k) x
  rw [p1AVal_add_path, p1AVal_add_path, ht 0, ht 1, ht 2, add_zero, add_zero]

private lemma p1AVal_tele3_zeroC {i j : ℕ} {s : ℤ} (f : P1Var0 R i j s)
    (φ : Fin 3 → pathAlgebra R (P1V false)) (φR : Fin 4 → pathAlgebra R (P1V false))
    (sm : pathAlgebra R (P1V false))
    (ψ : Fin 3 → pathAlgebra R (P1V false)) (ψR : Fin 2 → pathAlgebra R (P1V false))
    (hxR : ∀ x, p1AVal f (xR R) x = 0)
    (hxQ : ∀ x, p1AVal f (xQ R) x = 0) (hyQ : ∀ x, p1AVal f (yQ R) x = 0)
    (hφ : ∀ k x, p1AVal f (φ k) x = 0) (hφR : ∀ k x, p1AVal f (φR k) x = 0)
    (hsm : ∀ x, p1AVal f sm x = 0)
    (hψ : ∀ k x, p1AVal f (ψ k) x = 0) (hψR : ∀ k x, p1AVal f (ψR k) x = 0)
    (x : (graphRaw R i).Carrier) :
    p1AVal f (tele3 R φ φR sm ψ ψR) x = 0 := by
  dsimp only [tele3]
  have h1 : ∀ (k : Fin 4) (m : Fin 3) (q : pathAlgebra R (P1V false)),
      (∀ y, p1AVal f q y = 0) → p1AVal f (φR k * sm * ψ m * q) x = 0 := fun k m q hq ↦
    p1AVal_mul_zero_both R f _ q
      (fun y ↦ p1AVal_mul_zero_both R f _ (ψ m)
        (fun z ↦ p1AVal_mul_zero_both R f (φR k) sm (hφR k) hsm z) (hψ m) y) hq x
  have h2 : ∀ (k : Fin 3) (m : Fin 2),
      p1AVal f (xR R * φ k * sm * ψR m) x = 0 := fun k m ↦
    p1AVal_mul_zero_both R f _ (ψR m)
      (fun y ↦ p1AVal_mul_zero_both R f _ sm
        (fun z ↦ p1AVal_mul_zero_both R f (xR R) (φ k) hxR (hφ k) z) hsm y) (hψR m) x
  simp only [p1AVal_sub_path, p1AVal_add_path, h1 _ _ _ hxQ, h1 _ _ _ hyQ, h2]
  abel

private lemma hom2_eq_zero_of_toLM {a0 a1 b0 b1 : ℕ} {d : ℤ} {x : Hom2 R a0 a1 b0 b1 d}
    (hx : ∀ v, x.toLM v = 0) : x = 0 := by
  apply Hom2.ext
  · funext h; apply LinearMap.ext; intro v; have := congrArg Prod.fst (hx (v, 0))
    dsimp only [Hom2.toLM, LinearMap.coe_mk, AddHom.coe_mk] at this
    rw [dif_tC h.down] at this; exact this
  · funext h; apply LinearMap.ext; intro v; have := congrArg Prod.snd (hx (0, v))
    dsimp only [Hom2.toLM, LinearMap.coe_mk, AddHom.coe_mk] at this
    rw [dif_tC h.down] at this; exact this
  · funext h; apply LinearMap.ext; intro v; have := congrArg Prod.snd (hx (v, 0))
    dsimp only [Hom2.toLM, LinearMap.coe_mk, AddHom.coe_mk] at this
    have hd : d = 1 := h.down
    rw [dif_fC (by omega : d ≠ 0), dif_tC hd] at this; exact this
  · funext h; apply LinearMap.ext; intro v; have := congrArg Prod.fst (hx (0, v))
    dsimp only [Hom2.toLM, LinearMap.coe_mk, AddHom.coe_mk] at this
    have hd : d = -1 := h.down
    rw [dif_fC (by omega : d ≠ 0), dif_fC (by omega : d ≠ 1), dif_tC hd] at this; exact this

set_option maxHeartbeats 800000 in
/-- **Invisibility of `rel2P` to Layer F**: every pure `rel2P` element has identically ZERO
Layer-F differential `(splitRest.δ 1) = 0`, hence `gCorePTwist = 0` for all `i, j`! -/
lemma gCorePTwist_rel2P_zero (i j : ℕ) (rel2P : (gRel2PSubComplex R i j).X 1) :
    gCorePTwist R i j (0, ((rel2P, 0), 0)) = 0 := by
  let cp : GCorePX R i j 1 := (0, ((rel2P, 0), 0))
  let f : P1Var0 R i j 1 := gBlocksToP1Var R i j 1 ((0, 0), (0, cp))
  have hV : p1VVal f = 0 := p1VVal_gCoreP_zero R cp rfl rfl rfl rfl
  have hA : ∀ (l : P1Label) (hl0 : l.isPin = false), l ≠ .rel2 → l ≠ .rel2S →
      ∀ x, p1AVal f (pA R (withPin := false) l hl0) x = 0 := fun l hl0 h1 h2 x ↦
    p1AVal_gCoreP_zero_of_label R cp l hl0
      ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl,
       fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
       fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
       fun h ↦ by rcases h with rfl | rfl <;> contradiction⟩ x
  have hpa : ∀ (p : pathAlgebra R (P1V false)),
      (p = pa0 R ∨ p = pa1 R ∨ p = pb0 R ∨ p = pb1 R ∨
       p = spa0 R ∨ p = spa1 R ∨ p = spa2 R ∨
       p = spb0 R ∨ p = spb1 R ∨ p = spb2 R) →
      ∀ x, p1AVal f p x = 0 := fun p hp x ↦ by
    have hZ := hA
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p1AVal_mul_zero_both R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _ (hZ .h1 rfl (by decide) (by decide)) (hZ (.kron 1 true) rfl (by decide) (by decide)) y) (hZ (.abv 0 0) rfl (by decide) (by decide)) x
    · exact p1AVal_mul_zero_both R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _ (hZ .h1 rfl (by decide) (by decide)) (hZ (.kron 1 true) rfl (by decide) (by decide)) y) (hZ (.abv 0 1) rfl (by decide) (by decide)) x
    · exact p1AVal_mul_zero_both R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _ (hZ .h1 rfl (by decide) (by decide)) (hZ (.kron 1 true) rfl (by decide) (by decide)) y) (hZ (.abv 1 0) rfl (by decide) (by decide)) x
    · exact p1AVal_mul_zero_both R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _ (hZ .h1 rfl (by decide) (by decide)) (hZ (.kron 1 true) rfl (by decide) (by decide)) y) (hZ (.abv 1 1) rfl (by decide) (by decide)) x
    · dsimp only [spa0]; rw [p1AVal_add_path,
        p1AVal_mul_zero_both R f _ _ (hZ .h0 rfl (by decide) (by decide)) (hZ (.abv 0 0) rfl (by decide) (by decide)),
        p1AVal_mul_zero_both R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _ (hZ (.kron 0 true) rfl (by decide) (by decide)) (hZ .h1 rfl (by decide) (by decide)) y) (hZ (.abvR 0 0) rfl (by decide) (by decide)),
        add_zero]
    · dsimp only [spa1]; rw [p1AVal_add_path, p1AVal_neg_path,
        p1AVal_mul_zero_both R f _ _ (hZ .h0 rfl (by decide) (by decide)) (hZ (.abv 0 1) rfl (by decide) (by decide)),
        p1AVal_mul_zero_both R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _ (hZ (.kron 0 true) rfl (by decide) (by decide)) (hZ .h1 rfl (by decide) (by decide)) y) (hZ (.abvR 0 1) rfl (by decide) (by decide)),
        neg_zero, add_zero]
    · dsimp only [spa2]; rw [p1AVal_add_path, p1AVal_add_path, p1AVal_neg_path,
        p1AVal_mul_zero_both R f _ _ (hZ .h0 rfl (by decide) (by decide)) (hZ (.abv 0 2) rfl (by decide) (by decide)),
        p1AVal_mul_zero_both R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _ (hZ (.kron 0 true) rfl (by decide) (by decide)) (hZ .h1 rfl (by decide) (by decide)) y) (hZ (.abvR 0 2) rfl (by decide) (by decide)),
        p1AVal_mul_zero_both R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _ (hZ (.kron 0 false) rfl (by decide) (by decide)) (hZ .h1 rfl (by decide) (by decide)) y) (hZ (.abvR 0 3) rfl (by decide) (by decide)),
        neg_zero, add_zero, add_zero]
    · dsimp only [spb0]; rw [p1AVal_add_path,
        p1AVal_mul_zero_both R f _ _ (hZ .h0 rfl (by decide) (by decide)) (hZ (.abv 1 0) rfl (by decide) (by decide)),
        p1AVal_mul_zero_both R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _ (hZ (.kron 0 true) rfl (by decide) (by decide)) (hZ .h1 rfl (by decide) (by decide)) y) (hZ (.abvR 1 0) rfl (by decide) (by decide)),
        add_zero]
    · dsimp only [spb1]; rw [p1AVal_add_path, p1AVal_neg_path,
        p1AVal_mul_zero_both R f _ _ (hZ .h0 rfl (by decide) (by decide)) (hZ (.abv 1 1) rfl (by decide) (by decide)),
        p1AVal_mul_zero_both R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _ (hZ (.kron 0 true) rfl (by decide) (by decide)) (hZ .h1 rfl (by decide) (by decide)) y) (hZ (.abvR 1 1) rfl (by decide) (by decide)),
        neg_zero, add_zero]
    · dsimp only [spb2]; rw [p1AVal_add_path, p1AVal_add_path, p1AVal_neg_path,
        p1AVal_mul_zero_both R f _ _ (hZ .h0 rfl (by decide) (by decide)) (hZ (.abv 1 2) rfl (by decide) (by decide)),
        p1AVal_mul_zero_both R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _ (hZ (.kron 0 true) rfl (by decide) (by decide)) (hZ .h1 rfl (by decide) (by decide)) y) (hZ (.abvR 1 2) rfl (by decide) (by decide)),
        p1AVal_mul_zero_both R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _ (hZ (.kron 0 false) rfl (by decide) (by decide)) (hZ .h1 rfl (by decide) (by decide)) y) (hZ (.abvR 1 3) rfl (by decide) (by decide)),
        neg_zero, add_zero, add_zero]
  have hδ0 : (splitRest R i j).δ 1 (gCorePRest R i j cp) = 0 := by
    funext ⟨⟨l, hl0⟩, hlF⟩
    have hd_zero : p1AVal (p1VarD f) (pA R (withPin := false) l hl0) = 0 := by
      apply p1AVal_d_eq_zero_of_v_and_bdry R f ⟨l, hl0⟩
      · intro x; rw [hV]; simp
      · intro x
        have hadd : ∀ a b, (∀ y, p1AVal f a y = 0) → (∀ y, p1AVal f b y = 0) → ∀ y, p1AVal f (a + b) y = 0 :=
          fun a b ha hb y ↦ by rw [p1AVal_add_path, ha, hb, add_zero]
        have hsub' : ∀ a b, (∀ y, p1AVal f a y = 0) → (∀ y, p1AVal f b y = 0) → ∀ y, p1AVal f (a - b) y = 0 :=
          fun a b ha hb y ↦ by rw [p1AVal_sub_path, ha, hb, sub_self]
        have hneg : ∀ a, (∀ y, p1AVal f a y = 0) → ∀ y, p1AVal f (-a) y = 0 :=
          fun a ha y ↦ by rw [p1AVal_neg_path, ha, neg_zero]
        have hmul : ∀ a b, (∀ y, p1AVal f a y = 0) → (∀ y, p1AVal f b y = 0) → ∀ y, p1AVal f (a * b) y = 0 :=
          p1AVal_mul_zero_both R f
        have hdot : ∀ y, p1AVal f (dot3 R (ab R) (at_ R) (aq0 R)) y = 0 := fun y ↦
          p1AVal_dot3_zeroC R f (ab R) (at_ R) (aq0 R)
            (fun k z ↦ hA (.abv 1 k) rfl (fun h ↦ by cases h) (fun h ↦ by cases h) z)
            (hA .t rfl (fun h ↦ by cases h) (fun h ↦ by cases h))
            (fun k z ↦ hA (.q 0 k) rfl (fun h ↦ by cases h) (fun h ↦ by cases h) z) y
        have htele : ∀ y, p1AVal f (tele3 R (ab R) (abR R) (at_ R) (aq0 R) (aq0R R)) y = 0 := fun y ↦
          p1AVal_tele3_zeroC R f (ab R) (abR R) (at_ R) (aq0 R) (aq0R R)
            (hA (.kron 1 true) rfl (fun h ↦ by cases h) (fun h ↦ by cases h))
            (hA (.kron 2 true) rfl (fun h ↦ by cases h) (fun h ↦ by cases h))
            (hA (.kron 2 false) rfl (fun h ↦ by cases h) (fun h ↦ by cases h))
            (fun k z ↦ hA (.abv 1 k) rfl (fun h ↦ by cases h) (fun h ↦ by cases h) z)
            (fun k z ↦ hA (.abvR 1 k) rfl (fun h ↦ by cases h) (fun h ↦ by cases h) z)
            (hA .t rfl (fun h ↦ by cases h) (fun h ↦ by cases h))
            (fun k z ↦ hA (.q 0 k) rfl (fun h ↦ by cases h) (fun h ↦ by cases h) z)
            (fun k z ↦ hA (.qR 0 k) rfl (fun h ↦ by cases h) (fun h ↦ by cases h) z) y
        have hsub : ∀ k y, p1AVal f (aa R k - av R k) y = 0 := fun k y ↦ by
          rw [p1AVal_sub_path, hA (.abv 0 k) rfl (fun h ↦ by cases h) (fun h ↦ by cases h),
            hA (.abv 2 k) rfl (fun h ↦ by cases h) (fun h ↦ by cases h), sub_self]
        have hsubR : ∀ k y, p1AVal f (aaR R k - avR R k) y = 0 := fun k y ↦ by
          rw [p1AVal_sub_path, hA (.abvR 0 k) rfl (fun h ↦ by cases h) (fun h ↦ by cases h),
            hA (.abvR 2 k) rfl (fun h ↦ by cases h) (fun h ↦ by cases h), sub_self]
        have h0_pa0 := hpa (pa0 R) (Or.inl rfl)
        have h0_pa1 := hpa (pa1 R) (Or.inr (Or.inl rfl))
        have h0_pb0 := hpa (pb0 R) (Or.inr (Or.inr (Or.inl rfl)))
        have h0_pb1 := hpa (pb1 R) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        have h0_spa0 := hpa (spa0 R) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        have h0_spa1 := hpa (spa1 R) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
        have h0_spa2 := hpa (spa2 R) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
        have h0_spb0 := hpa (spb0 R) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
        have h0_spb1 := hpa (spb1 R) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
        have h0_spb2 := hpa (spb2 R) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))))
        have hL_xP : ∀ y, p1AVal f (xP R) y = 0 := hA (.kron 0 true) rfl (by decide) (by decide)
        have hL_yP : ∀ y, p1AVal f (yP R) y = 0 := hA (.kron 0 false) rfl (by decide) (by decide)
        have hL_xR : ∀ y, p1AVal f (xR R) y = 0 := hA (.kron 1 true) rfl (by decide) (by decide)
        have hL_yR : ∀ y, p1AVal f (yR R) y = 0 := hA (.kron 1 false) rfl (by decide) (by decide)
        have hL_xQ : ∀ y, p1AVal f (xQ R) y = 0 := hA (.kron 2 true) rfl (by decide) (by decide)
        have hL_yQ : ∀ y, p1AVal f (yQ R) y = 0 := hA (.kron 2 false) rfl (by decide) (by decide)
        have hL_g : ∀ y, p1AVal f (ag R) y = 0 := hA .g rfl (by decide) (by decide)
        have hL_t : ∀ y, p1AVal f (at_ R) y = 0 := hA .t rfl (by decide) (by decide)
        have hL_i1 : ∀ y, p1AVal f (aiota1 R) y = 0 := hA .iota1 rfl (by decide) (by decide)
        have hL_i00 : ∀ y, p1AVal f (aiota00 R) y = 0 := hA .iota00 rfl (by decide) (by decide)
        have hL_i01 : ∀ y, p1AVal f (aiota01 R) y = 0 := hA .iota01 rfl (by decide) (by decide)
        have hL_iR0 : ∀ y, p1AVal f (aiotaR0 R) y = 0 := hA .iotaR0 rfl (by decide) (by decide)
        have hL_iRX : ∀ y, p1AVal f (aiotaRX R) y = 0 := hA .iotaRX rfl (by decide) (by decide)
        have hL_iRY : ∀ y, p1AVal f (aiotaRY R) y = 0 := hA .iotaRY rfl (by decide) (by decide)
        have hL_c : ∀ k y, p1AVal f (ac R k) y = 0 := fun k ↦ hA (.c k) rfl (fun h ↦ by cases h) (fun h ↦ by cases h)
        have hL_cR : ∀ k y, p1AVal f (acR R k) y = 0 := fun k ↦ hA (.cR k) rfl (fun h ↦ by cases h) (fun h ↦ by cases h)
        have hL_q1 : ∀ k y, p1AVal f (aq1 R k) y = 0 := fun k ↦ hA (.q 1 k) rfl (fun h ↦ by cases h) (fun h ↦ by cases h)
        have hL_q1R : ∀ k y, p1AVal f (aq1R R k) y = 0 := fun k ↦ hA (.qR 1 k) rfl (fun h ↦ by cases h) (fun h ↦ by cases h)
        have hL_M : ∀ y, p1AVal f (aM R) y = 0 := hA (.mn 0) rfl (by decide) (by decide)
        have hL_N : ∀ y, p1AVal f (aN R) y = 0 := hA (.mn 1) rfl (by decide) (by decide)
        have hL_MR : ∀ b y, p1AVal f (aMR R b) y = 0 := fun b ↦ hA (.mnR 0 b) rfl (fun h ↦ by cases h) (fun h ↦ by cases h)
        have hL_NR : ∀ b y, p1AVal f (aNR R b) y = 0 := fun b ↦ hA (.mnR 1 b) rfl (fun h ↦ by cases h) (fun h ↦ by cases h)
        have hL_r5 : ∀ k y, p1AVal f (ar5 R k) y = 0 := fun k ↦ hA (.rel5 k) rfl (fun h ↦ by cases h) (fun h ↦ by cases h)
        have hL_r6 : ∀ k y, p1AVal f (ar6 R k) y = 0 := fun k ↦ hA (.rel6 k) rfl (fun h ↦ by cases h) (fun h ↦ by cases h)
        have hL_r71 : ∀ y, p1AVal f (ar7_1 R) y = 0 := hA .rel7_1 rfl (by decide) (by decide)
        have hL_r70 : ∀ y, p1AVal f (ar7_0 R) y = 0 := hA .rel7_0 rfl (by decide) (by decide)
        cases l with
        | iota1 | iota00 | iota01 => exact p1AVal_zero_path R f x
        | iotaR0 | iotaRX | iotaRY | rel7_1 | rel7_0 =>
          simp only [p1LabelBoundary, p1AVal_add_path, p1AVal_sub_path, p1AVal_neg_path, p1AVal_mul_path,
            hL_xP, hL_yP, hL_xR, hL_yR, hL_i1, hL_i00, hL_i01, hL_g, hL_N, hL_q1,
            hdot, h0_pb0, h0_pb1, map_zero, add_zero, sub_self, neg_zero]
        | rel5 k | rel5S k | rel6 k | rel6S k | rel7S k =>
          first | fin_cases k | cases k
          all_goals
            simp only [p1LabelBoundary, p1AVal_add_path, p1AVal_sub_path, p1AVal_neg_path, p1AVal_mul_path,
              hL_xP, hL_yP, hL_xR, hL_yR, hL_xQ, hL_yQ, hL_g, hL_t,
              hL_i1, hL_i00, hL_i01, hL_iR0, hL_iRX, hL_iRY,
              hL_c, hL_cR, hL_q1, hL_q1R, hL_M, hL_N, hL_MR, hL_NR,
              hL_r5, hL_r6, hL_r71, hL_r70,
              hsub, hsubR, hdot, htele,
              h0_pa0, h0_pa1, h0_pb0, h0_pb1,
              h0_spa0, h0_spa1, h0_spa2, h0_spb0, h0_spb1, h0_spb2,
              map_zero, add_zero, sub_self, neg_zero]
        | abv w _ | abvR w _ => fin_cases w <;> simp [labelLayer] at hlF
        | kron _ _ | h1 | h0 | c _ | cR _ | mn _ | mnR _ _ | t | g | eta
        | q _ _ | qR _ _ | vz _ _ | vzR _ _ | rel1 _ | rel1S _ | rel2 | rel2S
        | rel3 _ | rel3S _ | rel4 _ | rel4S _ | rel4U _ | rel4W => simp [labelLayer] at hlF
    rw [splitRest_δ_coord]
    apply hom2_eq_zero_of_toLM R
    intro v; rw [p1VarToCoord_aVal_toLM, restToP1Var_gCorePRest, hd_zero]; rfl
  dsimp only [gCorePTwist]
  exact congrFun ((congrArg ((fSDR R i j).p (1 + 1)) hδ0).trans (map_zero ((fSDR R i j).p (1 + 1)))) ⟨rfl⟩

/-- Fast shared `rel6`, `rel6S`, and `iota*` vanishing lemma for any `f : P1Var0 R i j 1`
with `p1VVal f = 0` and vanishing `p1AVal` on `kron 0, h1, h0, abv 0/2, abvR 0/2, t, g, mn 0, mnR 0, iota*, rel6`. -/
lemma p1AVal_d_rel6_rel6S_iota_zero {i j : ℕ} (f : P1Var0 R i j 1)
    (hV : p1VVal f = 0)
    (hAne : ∀ (l : P1Label) (hl0 : l.isPin = false),
      ((∃ b, l = .kron 0 b) ∨ l = .h1 ∨ l = .h0 ∨ (∃ k, l = .abv 0 k) ∨ (∃ k, l = .abv 2 k) ∨
       (∃ k, l = .abvR 0 k) ∨ (∃ k, l = .abvR 2 k) ∨ l = .t ∨ l = .g ∨ (∃ b, l = .kron 1 b) ∨
       l = .mn 0 ∨ (∃ b, l = .mnR 0 b) ∨ l = .iota1 ∨ l = .iota00 ∨ l = .iota01 ∨
       l = .iotaR0 ∨ l = .iotaRX ∨ l = .iotaRY ∨ (∃ k, l = .rel6 k)) →
      ∀ x, p1AVal f (pA R (withPin := false) l hl0) x = 0) :
    (∀ k x, p1AVal (p1VarD f) (ar6 R k) x = 0) ∧
    (∀ (l : P1Label) (hl0 : l.isPin = false),
      (l = .iota1 ∨ l = .iotaR0 ∨ l = .iotaRX ∨ l = .iotaRY) →
      ∀ x, p1AVal (p1VarD f) (pA R (withPin := false) l hl0) x = 0) ∧
    (∀ k x, p1AVal (p1VarD f) (pA R (.rel6S k) rfl) x = 0) := by
  have hxP : ∀ y, p1AVal f (xP R) y = 0 := hAne (.kron 0 true) rfl (by simp)
  have hyP : ∀ y, p1AVal f (yP R) y = 0 := hAne (.kron 0 false) rfl (by simp)
  have hxR : ∀ y, p1AVal f (xR R) y = 0 := hAne (.kron 1 true) rfl (by simp)
  have hyR : ∀ y, p1AVal f (yR R) y = 0 := hAne (.kron 1 false) rfl (by simp)
  have hh1 : ∀ y, p1AVal f (ah1 R) y = 0 := hAne .h1 rfl (by simp)
  have hh0 : ∀ y, p1AVal f (ah0 R) y = 0 := hAne .h0 rfl (by simp)
  have ha : ∀ k y, p1AVal f (aa R k) y = 0 := fun k ↦ hAne (.abv 0 k) rfl (by simp)
  have hv : ∀ k y, p1AVal f (av R k) y = 0 := fun k ↦ hAne (.abv 2 k) rfl (by simp)
  have haR : ∀ k y, p1AVal f (aaR R k) y = 0 := fun k ↦ hAne (.abvR 0 k) rfl (by simp)
  have hvR : ∀ k y, p1AVal f (avR R k) y = 0 := fun k ↦ hAne (.abvR 2 k) rfl (by simp)
  have ht : ∀ y, p1AVal f (at_ R) y = 0 := hAne .t rfl (by simp)
  have hg : ∀ y, p1AVal f (ag R) y = 0 := hAne .g rfl (by simp)
  have hM : ∀ y, p1AVal f (aM R) y = 0 := hAne (.mn 0) rfl (by simp)
  have hMR : ∀ b y, p1AVal f (aMR R b) y = 0 := fun b ↦ hAne (.mnR 0 b) rfl (by simp)
  have hi1 : ∀ y, p1AVal f (aiota1 R) y = 0 := hAne .iota1 rfl (by simp)
  have hi00 : ∀ y, p1AVal f (aiota00 R) y = 0 := hAne .iota00 rfl (by simp)
  have hi01 : ∀ y, p1AVal f (aiota01 R) y = 0 := hAne .iota01 rfl (by simp)
  have hiR0 : ∀ y, p1AVal f (aiotaR0 R) y = 0 := hAne .iotaR0 rfl (by simp)
  have hiRX : ∀ y, p1AVal f (aiotaRX R) y = 0 := hAne .iotaRX rfl (by simp)
  have hiRY : ∀ y, p1AVal f (aiotaRY R) y = 0 := hAne .iotaRY rfl (by simp)
  have hr6 : ∀ k y, p1AVal f (ar6 R k) y = 0 := fun k ↦ hAne (.rel6 k) rfl (by simp)
  refine ⟨fun k x ↦ ?_, fun l hl0 hl x ↦ ?_, fun k x ↦ ?_⟩
  · have h0 : p1AVal (p1VarD f) (pA R (.rel6 k) rfl) = 0 := by
      apply p1AVal_d_eq_zero_of_v_and_bdry R f ⟨.rel6 k, rfl⟩
      · intro y; rw [hV]; simp
      · intro y; fin_cases k <;>
          simp only [p1LabelBoundary, pa0, pa1, p1AVal_add_path, p1AVal_sub_path, p1AVal_neg_path,
            p1AVal_mul_path, hh1, hxR, ha, hv, ht, hg, hM, hi1, map_zero, add_zero, sub_self, neg_zero]
    rw [h0]; rfl
  · have h0 : p1AVal (p1VarD f) (pA R (withPin := false) l hl0) = 0 := by
      apply p1AVal_d_eq_zero_of_v_and_bdry R f ⟨l, hl0⟩
      · intro y; rw [hV]; simp
      · intro y; rcases hl with rfl | rfl | rfl | rfl
        · exact p1AVal_zero_path R f y
        all_goals
          simp only [p1LabelBoundary, p1AVal_sub_path, p1AVal_mul_path, hi01, hxR, hyR, hxP, hi1, hi00, hyP, map_zero, add_zero, sub_self]
    rw [h0]; rfl
  · have h0 : p1AVal (p1VarD f) (pA R (.rel6S k) rfl) = 0 := by
      apply p1AVal_d_eq_zero_of_v_and_bdry R f ⟨.rel6S k, rfl⟩
      · intro y; rw [hV]; simp
      · intro y; fin_cases k <;>
          simp only [p1LabelBoundary, spa0, spa1, spa2, p1AVal_add_path, p1AVal_sub_path, p1AVal_neg_path,
            p1AVal_mul_path, hxP, hyP, hh1, hh0, ha, hv, haR, hvR, ht, hg, hMR, hi00, hi01,
            hiR0, hiRX, hiRY, hr6, map_zero, add_zero, sub_self, neg_zero]
    rw [h0]; rfl

/-- Unified `fSDR_p_δ_le1` when `rel6` and `iota1` vanish (covers all `j : ℕ`). -/
lemma fSDR_p_δ_le1_of_zero {i j : ℕ} (hi : i = 0 ∨ i = 1) (z : RestX R i j 1)
    (d : Fin (2 * (i + j) + 1))
    (hr6 : ∀ k x, p1AVal (p1VarD (restToP1Var R i j 1 z)) (ar6 R k) x = 0)
    (hi1 : ∀ x, p1AVal (p1VarD (restToP1Var R i j 1 z)) (aiota1 R) x = 0) :
    (fSDR R i j).p 2 ((splitRest R i j).δ 1 z) ⟨rfl⟩ d =
      if h : d.1 < j + 3 then
        (p1AVal (p1VarD (restToP1Var R i j 1 z)) (ar7_1 R)
          (pSrcVec1 R i ⟨0, by rcases hi with rfl | rfl <;> decide⟩) 6).1 ⟨d.1, h⟩
      else 0 := by
  by_cases hj : j ≤ 2
  · rw [fSDR_p_δ_le1_le2 R hi hj]
    have h6z : (if h : 2 * j ≤ d.1 then
        (p1AVal (p1VarD (restToP1Var R i j 1 z)) (ar6 R ⟨d.1 - 2 * j, by omega⟩)
          (pSrcVec1 R i ⟨0, by rcases hi with rfl | rfl <;> decide⟩) 5).1 0 else 0) = 0 := by
      by_cases h6 : 2 * j ≤ d.1
      · rw [dif_tC h6, hr6]; rfl
      · rw [dif_fC h6]
    rw [h6z, add_zero]
  · obtain ⟨n, rfl⟩ : ∃ n, j = n + 3 := ⟨j - 3, by omega⟩
    rw [fSDR_p_δ_le1_ge3 R hi]
    by_cases h1 : d.1 < n + 6
    · rw [dif_tC h1, dif_tC h1]
    · rw [dif_fC h1, dif_fC h1]
      by_cases h2 : d.1 < 2 * n + 6
      · rw [dif_tC h2, hi1]; rfl
      · rw [dif_fC h2, hr6]; rfl

/-- Unified `w0SDR_p_δ_succ2` when `rel6S` and `iotaR*` vanish (covers all `m, j : ℕ`). -/
lemma w0SDR_p_δ_succ2_of_zero {m j : ℕ} (z : RestX R (m + 2) j 1)
    (t : Fin (2 * j + 5)) (r : Fin (m + 1))
    (hr6S : ∀ k x, p1AVal (p1VarD (restToP1Var R (m + 2) j 1 z)) (pA R (.rel6S k) rfl) x = 0)
    (hiR : ∀ (l : P1Label) (hl0 : l.isPin = false), (l = .iotaR0 ∨ l = .iotaRX ∨ l = .iotaRY) →
      ∀ x, p1AVal (p1VarD (restToP1Var R (m + 2) j 1 z)) (pA R (withPin := false) l hl0) x = 0) :
    (w0SDR R (m + 2) j).p 2 ((layerFSplitEquiv R (m + 2) j 2 ((splitRest R (m + 2) j).δ 1 z)).2.1) ⟨rfl⟩ t r =
      (if h : t.1 < j + 4 then
        -((p1AVal (p1VarD (restToP1Var R (m + 2) j 1 z)) (pA R (.rel7S false) rfl) (pSrcVec0 R (m + 2) r) 7).1 ⟨t.1, h⟩)
       else 0) +
      (if h : 0 < t.1 ∧ t.1 - 1 < j + 4 then
        (p1AVal (p1VarD (restToP1Var R (m + 2) j 1 z)) (pA R (.rel7S true) rfl) (pSrcVec0 R (m + 2) r) 7).1 ⟨t.1 - 1, h.2⟩
       else 0) := by
  by_cases hj : j ≤ 2
  · rw [w0SDR_p_δ_succ2_le2 R hj]
    have h6z : ∀ k : Fin 5, (p1AVal (p1VarD (restToP1Var R (m + 2) j 1 z)) (pA R (.rel6S k) rfl) (pSrcVec0 R (m + 2) r) 5).1 0 = 0 :=
      fun k ↦ by rw [hr6S]; rfl
    by_cases h2j : 2 * j ≤ t.1
    · rw [if_tC h2j]
      generalize t.1 - 2 * j = k
      rcases k with _ | _ | _ | _ | _ | _ <;> simp [h6z]
    · rw [if_fC h2j, add_zero]
  · obtain ⟨n, rfl⟩ : ∃ n, j = n + 3 := ⟨j - 3, by omega⟩
    rw [w0SDR_p_δ_succ2_ge3 R]
    dsimp only
    have hs6 : ∀ k : Fin 5, (p1AVal (p1VarD (restToP1Var R (m + 2) (n + 3) 1 z)) (pA R (.rel6S k) rfl) (pSrcVec0 R (m + 2) r) 5).1 0 = 0 :=
      fun k ↦ by rw [hr6S]; rfl
    have hr0 : ∀ k : Fin n, (p1AVal (p1VarD (restToP1Var R (m + 2) (n + 3) 1 z)) (aiotaR0 R) (pSrcVec0 R (m + 2) r) 3).2 k = 0 :=
      fun k ↦ by rw [hiR .iotaR0 rfl (Or.inl rfl)]; rfl
    have hrX : ∀ k : Fin n, (p1AVal (p1VarD (restToP1Var R (m + 2) (n + 3) 1 z)) (aiotaRX R) (pSrcVec0 R (m + 2) r) 3).2 k = 0 :=
      fun k ↦ by rw [hiR .iotaRX rfl (Or.inr (Or.inl rfl))]; rfl
    have hrY : ∀ k : Fin n, (p1AVal (p1VarD (restToP1Var R (m + 2) (n + 3) 1 z)) (aiotaRY R) (pSrcVec0 R (m + 2) r) 3).2 k = 0 :=
      fun k ↦ by rw [hiR .iotaRY rfl (Or.inr (Or.inr rfl))]; rfl
    by_cases h1 : t.1 < n + 6
    · rw [dif_tC h1, dif_tC (by omega : t.1 < n + 3 + 4)]
      congr 1; by_cases h0 : 0 < t.1
      · rw [dif_tC h0, dif_tC ⟨h0, by omega⟩]
      · rw [dif_fC h0, dif_fC (fun h ↦ h0 h.1)]
    · rw [dif_fC h1]; by_cases h2 : t.1 = n + 6
      · rw [dif_tC h2, dif_tC (by omega : t.1 < n + 3 + 4), dif_tC (by omega : 0 < t.1 ∧ t.1 - 1 < n + 3 + 4)]
        have hz : (if hn : n = 0 then -(p1AVal (p1VarD (restToP1Var R (m + 2) (n + 3) 1 z)) (pA R (.rel6S 0) rfl) (pSrcVec0 R (m + 2) r) 5).1 0
          else (p1AVal (p1VarD (restToP1Var R (m + 2) (n + 3) 1 z)) (aiotaRY R) (pSrcVec0 R (m + 2) r) 3).2 ⟨n - 1, by change n - 1 < n; omega⟩) = 0 := by
          split_ifs <;> simp [hs6, hrY]
        rw [hz, sub_zero]
        congr 1
        · exact congrArg (fun u ↦ -(p1AVal (p1VarD (restToP1Var R (m + 2) (n + 3) 1 z)) (pA R (.rel7S false) rfl) (pSrcVec0 R (m + 2) r) 7).1 u) (Fin.ext (by dsimp only; omega))
        · exact congrArg (fun u ↦ (p1AVal (p1VarD (restToP1Var R (m + 2) (n + 3) 1 z)) (pA R (.rel7S true) rfl) (pSrcVec0 R (m + 2) r) 7).1 u) (Fin.ext (by dsimp only; omega))
      · rw [dif_fC h2, dif_fC (by omega : ¬ (t.1 < n + 3 + 4)), zero_add]
        by_cases h3 : t.1 < 2 * n + 7
        · rw [dif_tC h3, hr0]
          have hz : (if hk : 2 * n + 6 - t.1 = 0 then -(p1AVal (p1VarD (restToP1Var R (m + 2) (n + 3) 1 z)) (pA R (.rel6S 0) rfl) (pSrcVec0 R (m + 2) r) 5).1 0
            else (p1AVal (p1VarD (restToP1Var R (m + 2) (n + 3) 1 z)) (aiotaRY R) (pSrcVec0 R (m + 2) r) 3).2 ⟨2 * n + 6 - t.1 - 1, by change 2 * n + 6 - t.1 - 1 < n; omega⟩) = 0 := by
            split_ifs <;> simp [hs6, hrY]
          rw [hz, sub_zero, zero_add]
          by_cases hk1 : 2 * n + 6 - t.1 + 1 < n
          · rw [dif_tC hk1, hrX, dif_fC (by omega)]
          · rw [dif_fC hk1, dif_tC (by omega)]
            exact congrArg _ (Fin.ext (by dsimp only; omega))
        · rw [dif_fC h3]; by_cases h4 : t.1 = 2 * n + 7
          · rw [dif_tC h4, hs6, zero_add]
            by_cases hn : n = 0
            · rw [dif_tC hn, dif_tC (by omega)]
              exact congrArg _ (Fin.ext (by dsimp only; omega))
            · rw [dif_fC hn, hrX, dif_fC (by omega)]
          · have hnot : ¬ (0 < t.1 ∧ t.1 - 1 < n + 3 + 4) := by omega
            rw [dif_fC h4, dif_fC hnot]
            by_cases h5 : t.1 = 2 * n + 8
            · rw [dif_tC h5, hs6, neg_zero]
            · rw [dif_fC h5]; by_cases h6 : t.1 = 2 * n + 9
              · rw [dif_tC h6, hs6, neg_zero]
              · rw [dif_fC h6, hs6, neg_zero]

/-- Unified `fSDR_p_δ_le1` when `rel7_1` and `iota1` vanish (covers all `j : ℕ`). -/
lemma fSDR_p_δ_le1_of_rel6 {i j : ℕ} (hi : i = 0 ∨ i = 1) (z : RestX R i j 1)
    (d : Fin (2 * (i + j) + 1))
    (hr71 : ∀ x, p1AVal (p1VarD (restToP1Var R i j 1 z)) (ar7_1 R) x = 0)
    (hi1 : ∀ x, p1AVal (p1VarD (restToP1Var R i j 1 z)) (aiota1 R) x = 0) :
    (fSDR R i j).p 2 ((splitRest R i j).δ 1 z) ⟨rfl⟩ d =
      if h : 2 * j ≤ d.1 then
        (p1AVal (p1VarD (restToP1Var R i j 1 z))
          (ar6 R ⟨d.1 - 2 * j, by rcases hi with rfl | rfl <;> (have := d.2; omega)⟩)
          (pSrcVec1 R i ⟨0, by rcases hi with rfl | rfl <;> decide⟩) 5).1 0
      else 0 := by
  by_cases hj : j ≤ 2
  · rw [fSDR_p_δ_le1_le2 R hi hj]
    have h7z : (if h : d.1 < j + 3 then
        (p1AVal (p1VarD (restToP1Var R i j 1 z)) (ar7_1 R)
          (pSrcVec1 R i ⟨0, by rcases hi with rfl | rfl <;> decide⟩) 6).1 ⟨d.1, h⟩ else 0) = 0 := by
      by_cases h7 : d.1 < j + 3
      · rw [dif_tC h7, hr71]; rfl
      · rw [dif_fC h7]
    rw [h7z, zero_add]
  · obtain ⟨n, rfl⟩ : ∃ n, j = n + 3 := ⟨j - 3, by omega⟩
    rw [fSDR_p_δ_le1_ge3 R hi]
    by_cases h1 : d.1 < n + 6
    · rw [dif_tC h1, dif_fC (by omega), hr71]; rfl
    · rw [dif_fC h1]; by_cases h2 : d.1 < 2 * n + 6
      · rw [dif_tC h2, dif_fC (by omega), hi1]; rfl
      · rw [dif_fC h2, dif_tC (by omega)]
        congr 1

/-- Unified `w0SDR_p_δ_succ2` when `rel7S` and `iotaR*` vanish (covers all `m, j : ℕ`). -/
lemma w0SDR_p_δ_succ2_of_rel6S {m j : ℕ} (z : RestX R (m + 2) j 1)
    (t : Fin (2 * j + 5)) (r : Fin (m + 1))
    (hr7S : ∀ (isX : Bool) x, p1AVal (p1VarD (restToP1Var R (m + 2) j 1 z)) (pA R (.rel7S isX) rfl) x = 0)
    (hiR : ∀ (l : P1Label) (hl0 : l.isPin = false), (l = .iotaR0 ∨ l = .iotaRX ∨ l = .iotaRY) →
      ∀ x, p1AVal (p1VarD (restToP1Var R (m + 2) j 1 z)) (pA R (withPin := false) l hl0) x = 0) :
    (w0SDR R (m + 2) j).p 2 ((layerFSplitEquiv R (m + 2) j 2 ((splitRest R (m + 2) j).δ 1 z)).2.1) ⟨rfl⟩ t r =
      if 2 * j ≤ t.1 then
        match t.1 - 2 * j with
        | 0 => (p1AVal (p1VarD (restToP1Var R (m + 2) j 1 z)) (pA R (.rel6S 0) rfl) (pSrcVec0 R (m + 2) r) 5).1 0
        | 1 => (p1AVal (p1VarD (restToP1Var R (m + 2) j 1 z)) (pA R (.rel6S 1) rfl) (pSrcVec0 R (m + 2) r) 5).1 0
        | 2 => -((p1AVal (p1VarD (restToP1Var R (m + 2) j 1 z)) (pA R (.rel6S 4) rfl) (pSrcVec0 R (m + 2) r) 5).1 0)
        | 3 => -((p1AVal (p1VarD (restToP1Var R (m + 2) j 1 z)) (pA R (.rel6S 2) rfl) (pSrcVec0 R (m + 2) r) 5).1 0)
        | 4 => -((p1AVal (p1VarD (restToP1Var R (m + 2) j 1 z)) (pA R (.rel6S 3) rfl) (pSrcVec0 R (m + 2) r) 5).1 0)
        | _ => 0
      else 0 := by
  by_cases hj : j ≤ 2
  · rw [w0SDR_p_δ_succ2_le2 R hj]
    have hsF : (if h : t.1 < j + 4 then -((p1AVal (p1VarD (restToP1Var R (m + 2) j 1 z)) (pA R (.rel7S false) rfl) (pSrcVec0 R (m + 2) r) 7).1 ⟨t.1, h⟩) else 0) = 0 := by
      split_ifs <;> [rw [hr7S]; rfl]; simp
    have hsT : (if h : 0 < t.1 ∧ t.1 - 1 < j + 4 then (p1AVal (p1VarD (restToP1Var R (m + 2) j 1 z)) (pA R (.rel7S true) rfl) (pSrcVec0 R (m + 2) r) 7).1 ⟨t.1 - 1, h.2⟩ else 0) = 0 := by
      split_ifs <;> [rw [hr7S]; rfl]; rfl
    rw [hsF, hsT, zero_add, zero_add]; rfl
  · obtain ⟨n, rfl⟩ : ∃ n, j = n + 3 := ⟨j - 3, by omega⟩
    rw [w0SDR_p_δ_succ2_ge3 R]
    dsimp only
    have hsF : ∀ u : Fin (n + 7), (p1AVal (p1VarD (restToP1Var R (m + 2) (n + 3) 1 z)) (pA R (.rel7S false) rfl) (pSrcVec0 R (m + 2) r) 7).1 u = 0 :=
      fun u ↦ by rw [hr7S]; rfl
    have hsT : ∀ u : Fin (n + 7), (p1AVal (p1VarD (restToP1Var R (m + 2) (n + 3) 1 z)) (pA R (.rel7S true) rfl) (pSrcVec0 R (m + 2) r) 7).1 u = 0 :=
      fun u ↦ by rw [hr7S]; rfl
    have hr0 : ∀ k : Fin n, (p1AVal (p1VarD (restToP1Var R (m + 2) (n + 3) 1 z)) (aiotaR0 R) (pSrcVec0 R (m + 2) r) 3).2 k = 0 :=
      fun k ↦ by rw [hiR .iotaR0 rfl (Or.inl rfl)]; rfl
    have hrX : ∀ k : Fin n, (p1AVal (p1VarD (restToP1Var R (m + 2) (n + 3) 1 z)) (aiotaRX R) (pSrcVec0 R (m + 2) r) 3).2 k = 0 :=
      fun k ↦ by rw [hiR .iotaRX rfl (Or.inr (Or.inl rfl))]; rfl
    have hrY : ∀ k : Fin n, (p1AVal (p1VarD (restToP1Var R (m + 2) (n + 3) 1 z)) (aiotaRY R) (pSrcVec0 R (m + 2) r) 3).2 k = 0 :=
      fun k ↦ by rw [hiR .iotaRY rfl (Or.inr (Or.inr rfl))]; rfl
    by_cases h1 : t.1 < n + 6
    · rw [dif_tC h1, if_fC (by omega), hsF]; split_ifs <;> simp [hsT]
    · rw [dif_fC h1]; by_cases h2 : t.1 = n + 6
      · rw [dif_tC h2, hsF, hsT]
        by_cases hn : n = 0
        · rw [dif_tC hn, if_tC (by omega), show t.1 - 2 * (n + 3) = 0 by omega]; simp
        · rw [dif_fC hn, if_fC (by omega), hrY]; simp
      · rw [dif_fC h2]; by_cases h3 : t.1 < 2 * n + 7
        · rw [dif_tC h3, hr0]
          have htail : (if hk1 : 2 * n + 6 - t.1 + 1 < n then (p1AVal (p1VarD (restToP1Var R (m + 2) (n + 3) 1 z)) (aiotaRX R) (pSrcVec0 R (m + 2) r) 3).2 ⟨2 * n + 6 - t.1 + 1, hk1⟩ else (p1AVal (p1VarD (restToP1Var R (m + 2) (n + 3) 1 z)) (pA R (.rel7S true) rfl) (pSrcVec0 R (m + 2) r) 7).1 ⟨n + 6, by show n + 6 < n + 3 + 4; omega⟩) = 0 := by
            split_ifs <;> simp [hrX, hsT]
          rw [htail, add_zero]
          by_cases hk : 2 * n + 6 - t.1 = 0
          · rw [dif_tC hk, if_tC (by omega), show t.1 - 2 * (n + 3) = 0 by omega]; simp
          · rw [dif_fC hk, if_fC (by omega), hrY]; simp
        · rw [dif_fC h3, if_tC (by omega)]
          have hlt := t.2
          by_cases h4 : t.1 = 2 * n + 7
          · rw [dif_tC h4, show t.1 - 2 * (n + 3) = 1 by omega]
            split_ifs <;> simp [hsT, hrX]
          · rw [dif_fC h4]; by_cases h5 : t.1 = 2 * n + 8
            · rw [dif_tC h5, show t.1 - 2 * (n + 3) = 2 by omega]; rfl
            · rw [dif_fC h5]; by_cases h6 : t.1 = 2 * n + 9
              · rw [dif_tC h6, show t.1 - 2 * (n + 3) = 3 by omega]; rfl
              · rw [dif_fC h6, show t.1 - 2 * (n + 3) = 4 by omega]; rfl

/-- Fast shared `rel7_1`, `rel7_0`, `rel7S`, and `iota*` vanishing lemma for any `f : P1Var0 R i j 1`
with `p1VVal f = 0` and vanishing `p1AVal` on all arrows NOT in `{abv 0 _, abvR 0 _}` (used by `twist_F_aP`). -/
lemma p1AVal_d_rel7_iota_zero_of_no_bq {i j : ℕ} (f : P1Var0 R i j 1)
    (hV : p1VVal f = 0)
    (hAne : ∀ (l : P1Label) (hl0 : l.isPin = false),
      (∀ k, l ≠ .abv 0 k) → (∀ k, l ≠ .abvR 0 k) →
      ∀ x, p1AVal f (pA R (withPin := false) l hl0) x = 0) :
    (∀ (l : P1Label) (hl0 : l.isPin = false),
      (l = .iota1 ∨ l = .iotaR0 ∨ l = .iotaRX ∨ l = .iotaRY) →
      ∀ x, p1AVal (p1VarD f) (pA R (withPin := false) l hl0) x = 0) ∧
    (∀ x, p1AVal (p1VarD f) (ar7_1 R) x = 0) ∧
    (∀ (isX : Bool) x, p1AVal (p1VarD f) (pA R (.rel7S isX) rfl) x = 0) := by
  have hxP : ∀ y, p1AVal f (xP R) y = 0 := hAne (.kron 0 true) rfl (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
  have hyP : ∀ y, p1AVal f (yP R) y = 0 := hAne (.kron 0 false) rfl (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
  have hxR : ∀ y, p1AVal f (xR R) y = 0 := hAne (.kron 1 true) rfl (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
  have hyR : ∀ y, p1AVal f (yR R) y = 0 := hAne (.kron 1 false) rfl (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
  have hxQ : ∀ y, p1AVal f (xQ R) y = 0 := hAne (.kron 2 true) rfl (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
  have hyQ : ∀ y, p1AVal f (yQ R) y = 0 := hAne (.kron 2 false) rfl (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
  have hh1 : ∀ y, p1AVal f (ah1 R) y = 0 := hAne .h1 rfl (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
  have hh0 : ∀ y, p1AVal f (ah0 R) y = 0 := hAne .h0 rfl (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
  have hb : ∀ k y, p1AVal f (ab R k) y = 0 := fun k ↦ hAne (.abv 1 k) rfl (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
  have hbR : ∀ k y, p1AVal f (abR R k) y = 0 := fun k ↦ hAne (.abvR 1 k) rfl (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
  have hq0 : ∀ k y, p1AVal f (aq0 R k) y = 0 := fun k ↦ hAne (.q 0 k) rfl (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
  have hq0R : ∀ k y, p1AVal f (aq0R R k) y = 0 := fun k ↦ hAne (.qR 0 k) rfl (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
  have hq1 : ∀ k y, p1AVal f (aq1 R k) y = 0 := fun k ↦ hAne (.q 1 k) rfl (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
  have hq1R : ∀ k y, p1AVal f (aq1R R k) y = 0 := fun k ↦ hAne (.qR 1 k) rfl (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
  have ht : ∀ y, p1AVal f (at_ R) y = 0 := hAne .t rfl (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
  have hg : ∀ y, p1AVal f (ag R) y = 0 := hAne .g rfl (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
  have hN : ∀ y, p1AVal f (aN R) y = 0 := hAne (.mn 1) rfl (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
  have hNR : ∀ b y, p1AVal f (aNR R b) y = 0 := fun b ↦ hAne (.mnR 1 b) rfl (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
  have hi1 : ∀ y, p1AVal f (aiota1 R) y = 0 := hAne .iota1 rfl (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
  have hi00 : ∀ y, p1AVal f (aiota00 R) y = 0 := hAne .iota00 rfl (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
  have hi01 : ∀ y, p1AVal f (aiota01 R) y = 0 := hAne .iota01 rfl (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
  have hiR0 : ∀ y, p1AVal f (aiotaR0 R) y = 0 := hAne .iotaR0 rfl (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
  have hiRX : ∀ y, p1AVal f (aiotaRX R) y = 0 := hAne .iotaRX rfl (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
  have hiRY : ∀ y, p1AVal f (aiotaRY R) y = 0 := hAne .iotaRY rfl (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
  have hr71 : ∀ y, p1AVal f (ar7_1 R) y = 0 := hAne .rel7_1 rfl (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
  have hr70 : ∀ y, p1AVal f (ar7_0 R) y = 0 := hAne .rel7_0 rfl (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
  refine ⟨fun l hl0 hl x ↦ ?_, fun x ↦ ?_, fun isX x ↦ ?_⟩
  · have h0 : p1AVal (p1VarD f) (pA R (withPin := false) l hl0) = 0 := by
      apply p1AVal_d_eq_zero_of_v_and_bdry R f ⟨l, hl0⟩
      · intro y; rw [hV]; simp
      · intro y; rcases hl with rfl | rfl | rfl | rfl
        · exact p1AVal_zero_path R f y
        all_goals
          simp only [p1LabelBoundary, p1AVal_sub_path, p1AVal_mul_path, hi01, hxR, hyR, hxP, hi1, hi00, hyP, map_zero, add_zero, sub_self]
    rw [h0]; rfl
  · have h0 : p1AVal (p1VarD f) (pA R .rel7_1 rfl) = 0 := by
      apply p1AVal_d_eq_zero_of_v_and_bdry R f ⟨.rel7_1, rfl⟩
      · intro y; rw [hV]; simp
      · intro y
        simp only [p1LabelBoundary, dot3, pb0, pb1, p1AVal_add_path, p1AVal_sub_path, p1AVal_neg_path,
          p1AVal_mul_path, hi1, hb, ht, hq0, hh1, hxR, hg, hq1, hN, map_zero, add_zero, sub_self, neg_zero]
    rw [h0]; rfl
  · have h0 : p1AVal (p1VarD f) (pA R (.rel7S isX) rfl) = 0 := by
      apply p1AVal_d_eq_zero_of_v_and_bdry R f ⟨.rel7S isX, rfl⟩
      · intro y; rw [hV]; simp
      · intro y; cases isX <;>
          simp only [p1LabelBoundary, dot3, tele3, pb0, pb1, spb0, spb1, spb2,
            p1AVal_add_path, p1AVal_sub_path, p1AVal_neg_path, p1AVal_mul_path,
            hr70, hr71, hxP, hyP, hxR, hyR, hxQ, hyQ, hh1, hh0, hi00, hi01, hiR0, hiRX, hiRY,
            hb, hbR, ht, hg, hq0, hq0R, hq1, hq1R, hNR, map_zero, add_zero, sub_self, neg_zero]
    rw [h0]; rfl

/-! ## Section 2: Exact Additive Layer-F Twists for `q0`, `q1`, `aP`, `bP` -/

/-- Pure `q0` element of `GCorePX R i j 1` representing `c0 : Fin (j + 1) → R`. -/
def gCoreP_q0 (i j : ℕ) (c0 : Fin (j + 1) → R) : GCorePX R i j 1 :=
  (0, (0, ((((gQ01SDR R i j).i 1 (fun _ ↦ (c0, 0))), 0), 0)))

/-- Pure `q1` element of `GCorePX R i j 1` representing `c1 : Fin (j + 1) → R`. -/
def gCoreP_q1 (i j : ℕ) (c1 : Fin (j + 1) → R) : GCorePX R i j 1 :=
  (0, (0, ((((gQ01SDR R i j).i 1 (fun _ ↦ (0, c1))), 0), 0)))

/-- Pure `aP` element of `GCorePX R i j 1` representing `A : Fin (i + 1) → R`. -/
def gCoreP_aP (i j : ℕ) (A : Fin (i + 1) → R) : GCorePX R i j 1 :=
  (0, ((0, ((gAPBPSDR R i j).i 1 (fun _ ↦ (A, 0)), 0)), 0))

/-- Pure `bP` element of `GCorePX R i j 1` representing `B : Fin (i + 1) → R`. -/
def gCoreP_bP (i j : ℕ) (B : Fin (i + 1) → R) : GCorePX R i j 1 :=
  (0, ((0, ((gAPBPSDR R i j).i 1 (fun _ ↦ (0, B)), 0)), 0))

/-! ### 2.0 Shared `graphRaw` action helpers on `pSrcVec1` and `pSrcVec0` -/

private lemma pSrcVec1_mem_deg0C (i : ℕ) (hi : i ≤ 1) (r : Fin (pSrcDim1 i)) :
    pSrcVec1 R i r ∈ (graphRaw R i).degSub 0 := by
  rcases i with _ | _ | _
  · intro w; by_cases hw : w = 1
    · subst hw; dsimp only [pSrcVec1]; rw [singleV_apply_self]
    · dsimp only [pSrcVec1]; rw [singleV_apply_ne R _ hw]; rfl
  · intro w; by_cases hw : w = 1
    · subst hw; dsimp only [pSrcVec1]; rw [singleV_apply_self]
    · dsimp only [pSrcVec1]; rw [singleV_apply_ne R _ hw]; rfl
  · omega

private lemma pSrcVec0_mem_deg1C (m : ℕ) (r : Fin (m + 1)) :
    pSrcVec0 R (m + 2) r ∈ (graphRaw R (m + 2)).degSub 1 := by
  intro w; by_cases hw : w = 0
  · subst hw; dsimp only [pSrcVec0]; rw [singleV_apply_self]
  · dsimp only [pSrcVec0]; rw [singleV_apply_ne R (graphRaw R (m + 2)) hw]; rfl

private lemma act_mulC (n : ℕ) (a b : pathAlgebra R (P1V false)) (x : (graphRaw R n).Carrier) :
    ((graphRaw R n).action false (a * b)).unop x =
      ((graphRaw R n).action false b).unop (((graphRaw R n).action false a).unop x) := by
  rw [map_mul, MulOpposite.unop_mul]; rfl

private lemma act_pAC (n : ℕ) (l : P1Label) (hl0 : l.isPin = false) (x : (graphRaw R n).Carrier) :
    ((graphRaw R n).action false (pA R (withPin := false) l hl0)).unop x =
      (graphRaw R n).labelEnd l x :=
  congrArg (fun f : Module.End R _ ↦ f x) ((graphRaw R n).action_ofArrow false (mkA (withPin := false) l hl0))

private lemma graphRaw_g_on_4C (n : ℕ) (c : R) :
    (graphRaw R n).labelEnd .g (singleV R (graphRaw R n) 4 (fun _ ↦ c, 0)) =
      c • hVec R n := by
  funext w; by_cases hw : w = 5
  · subst hw; rw [(graphRaw R n).labelEnd_apply_self, Pi.smul_apply, hVec, singleV_apply_self]
    refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0)
    fin_cases r
    dsimp only [P1Label.deg, P1Label.tgt, ↓reduceDIte, graphRaw, graphAct00, LinearMap.id_apply]
    rw [singleV_apply_self]; simp
  · rw [(graphRaw R n).labelEnd_apply_ne hw, Pi.smul_apply, hVec, singleV_apply_ne R _ hw, smul_zero]

private lemma graphRaw_t_on_4C (n : ℕ) (c : R) :
    (graphRaw R n).labelEnd .t (singleV R (graphRaw R n) 4 (fun _ ↦ c, 0)) =
      c • hVec R n := by
  funext w; by_cases hw : w = 5
  · subst hw; rw [(graphRaw R n).labelEnd_apply_self, Pi.smul_apply, hVec, singleV_apply_self]
    refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0)
    fin_cases r
    dsimp only [P1Label.deg, P1Label.tgt, ↓reduceDIte, graphRaw, graphAct00, LinearMap.id_apply]
    rw [singleV_apply_self]; simp
  · rw [(graphRaw R n).labelEnd_apply_ne hw, Pi.smul_apply, hVec, singleV_apply_ne R _ hw, smul_zero]

private lemma graphRaw_g_eVec (n : ℕ) : (graphRaw R n).labelEnd .g (eVec R n) = hVec R n := by
  have he : eVec R n = singleV R (graphRaw R n) 4 (fun _ ↦ 1, 0) :=
    congrArg (singleV R (graphRaw R n) 4) (Prod.ext (funext fun r ↦ by fin_cases r; simp) rfl)
  rw [he, graphRaw_g_on_4C, one_smul]

private lemma graphRaw_t_eVec (n : ℕ) : (graphRaw R n).labelEnd .t (eVec R n) = hVec R n := by
  have he : eVec R n = singleV R (graphRaw R n) 4 (fun _ ↦ 1, 0) :=
    congrArg (singleV R (graphRaw R n) 4) (Prod.ext (funext fun r ↦ by fin_cases r; simp) rfl)
  rw [he, graphRaw_t_on_4C, one_smul]

private lemma graphRaw_kron2_on_6_evalC (n : ℕ) (isX : Bool) (v : Fin (n + 3) → R) (u : Fin (n + 4)) :
    ((graphRaw R n).labelEnd (.kron 2 isX) (singleV R (graphRaw R n) 6 (v, 0)) 7).1 u =
      if isX then (if h : u.1 < n + 3 then v ⟨u.1, h⟩ else 0)
      else (if h : 0 < u.1 then v ⟨u.1 - 1, by have := u.2; omega⟩ else 0) := by
  rw [(graphRaw R n).labelEnd_apply_self]
  cases isX <;>
  · dsimp only [P1Label.deg, P1Label.tgt, ↓reduceDIte, graphRaw, graphAct00,
      polyMulX, polyMulY, mkLM, LinearMap.coe_mk, AddHom.coe_mk]
    rw [singleV_apply_self]; rfl

private lemma graphRaw_iota1_pa_on_pSrcVec1 (i : ℕ) (hi : i = 0 ∨ i = 1) :
    ((graphRaw R i).labelEnd .iota1 (pSrcVec1 R i ⟨0, by rcases hi with rfl | rfl <;> decide⟩) =
      ppSrcVec R i ⟨0, by rcases hi with rfl | rfl <;> decide⟩ +
      oSrcVec R i ⟨1, by decide⟩) ∧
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
    · rw [act_mulC, act_pAC, act_pAC]
      funext w; by_cases hw : w = 3
      · subst hw; rw [(graphRaw R 0).labelEnd_apply_self]
        dsimp only [ppSrcVec, P1Label.deg, P1Label.tgt, ↓reduceDIte, graphRaw, graphAct00, mkLM,
          LinearMap.coe_mk, AddHom.coe_mk]
        rw [singleV_apply_self, (graphRaw R 0).labelEnd_apply_self]
        dsimp only [pSrcVec1, P1Label.deg, P1Label.tgt, ↓reduceDIte, graphRaw, graphAct00, mkLM,
          LinearMap.coe_mk, AddHom.coe_mk]
        rw [singleV_apply_self]
        refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0)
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
    · rw [act_mulC, act_pAC, act_pAC]
      funext w; by_cases hw : w = 3
      · subst hw; rw [(graphRaw R 1).labelEnd_apply_self]
        dsimp only [ppSrcVec, P1Label.deg, P1Label.tgt, ↓reduceDIte, graphRaw, graphAct00, mkLM,
          LinearMap.coe_mk, AddHom.coe_mk]
        rw [singleV_apply_self, (graphRaw R 1).labelEnd_apply_self]
        dsimp only [pSrcVec1, P1Label.deg, P1Label.tgt, ↓reduceDIte, graphRaw, graphAct00, mkLM,
          LinearMap.coe_mk, AddHom.coe_mk]
        rw [singleV_apply_self]
        refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0)
        fin_cases r <;> simp [leftSumPair, finSplitEquiv, kronPairVec, r1Dim0_3, Pi.single_apply]
      · rw [(graphRaw R 1).labelEnd_apply_ne hw, ppSrcVec, singleV_apply_ne R _ hw]

private lemma graphRaw_src0_ops (m : ℕ) (r : Fin (m + 1)) :
    ((graphRaw R (m + 2)).labelEnd .iotaR0 (pSrcVec0 R (m + 2) r) =
      match m, r with
      | 0, _ => oSrcVec R 2 0
      | m' + 1, r => if r.1 = 0 then oSrcVec R (m' + 3) 0 else 0) ∧
    ((graphRaw R (m + 2)).labelEnd .iotaRY (pSrcVec0 R (m + 2) r) =
      match m with
      | 0 => -(ppSrcVec R 2 0)
      | _ + 1 => 0) ∧
    ((graphRaw R (m + 2)).labelEnd .iotaRX (pSrcVec0 R (m + 2) r) = 0) ∧
    ((graphRaw R (m + 2)).labelEnd .iota00 (pSrcVec0 R (m + 2) r) =
      match m, r with
      | 0, _ => 0
      | m' + 1, r => if h : 2 * r.1 < m' + 1 then ppTgtVec R (m' + 3) ⟨2 * r.1, h⟩ else 0) ∧
    ((graphRaw R (m + 2)).labelEnd .iota01 (pSrcVec0 R (m + 2) r) =
      match m, r with
      | 0, _ => 0
      | m' + 1, r => if h : 2 * r.1 + 1 < m' + 1 then ppTgtVec R (m' + 3) ⟨2 * r.1 + 1, h⟩ else 0) ∧
    ((graphRaw R (m + 2)).labelEnd .h0 (pSrcVec0 R (m + 2) r) =
      match m with
      | 0 => ppSrcVec R 2 0
      | _ + 1 => 0) ∧
    (((graphRaw R (m + 2)).action false (xP R * ah1 R)).unop (pSrcVec0 R (m + 2) r) =
      match m, r with
      | 0, _ => 0
      | m' + 1, r => if h : r.1 < m' + 1 then ppTgtVec R (m' + 3) ⟨r.1, h⟩ else 0) ∧
    (((graphRaw R (m + 2)).action false (yP R * ah1 R)).unop (pSrcVec0 R (m + 2) r) =
      match m, r with
      | 0, _ => 0
      | m' + 1, r => if h : 0 < r.1 then ppTgtVec R (m' + 3) ⟨r.1 - 1, by have := r.2; dsimp [KronKind.pPrimeKind, KronKind.dimTgt]; omega⟩ else 0) := by
  have hzero_ne : ∀ (n : ℕ) (l : P1Label) (x : (graphRaw R n).Carrier) (w : Fin 8),
      w ≠ l.src → (graphRaw R n).labelEnd l x w = 0 :=
    fun n l x w hw ↦ (graphRaw R n).labelEnd_apply_ne hw x
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases m with _ | m'
    · fin_cases r; funext w; by_cases hw : w = 3
      · subst hw; rw [(graphRaw R 2).labelEnd_apply_self]
        dsimp only [pSrcVec0, oSrcVec, P1Label.deg, P1Label.tgt, show (-1 : ℤ) ≠ 0 by decide,
          ↓reduceDIte, graphRaw, graphAct10, mkLM, LinearMap.coe_mk, AddHom.coe_mk]
        rw [singleV_apply_self, singleV_apply_self]
        refine Prod.ext (funext fun t ↦ ?_) (funext fun t ↦ t.elim0)
        fin_cases t <;> simp [rightSumPair, finSplitEquiv, r1Dim0_3, Pi.single_apply]
      · rw [hzero_ne 2 .iotaR0 _ w hw, oSrcVec, (singleV_apply_ne R _ hw _).symm]
    · funext w; by_cases hw : w = 3
      · subst hw; rw [(graphRaw R (m' + 3)).labelEnd_apply_self]
        dsimp only [pSrcVec0, oSrcVec, P1Label.deg, P1Label.tgt, show (-1 : ℤ) ≠ 0 by decide,
          ↓reduceDIte, graphRaw, graphAct10, mkLM, LinearMap.coe_mk, AddHom.coe_mk]
        rw [singleV_apply_self]
        by_cases hr0 : r.1 = 0
        · rw [if_tC hr0, singleV_apply_self]
          have hr : r = 0 := Fin.ext hr0; subst hr
          refine Prod.ext (funext fun t ↦ ?_) (funext fun t ↦ rfl)
          fin_cases t <;> simp [rightSumPair, finSplitEquiv, r1Dim0_3, Pi.single_apply]
        · rw [if_fC hr0]
          have hr : (0 : Fin (m' + 2)) ≠ r := fun h ↦ hr0 (congrArg Fin.val h).symm
          refine Prod.ext (funext fun t ↦ ?_) (funext fun t ↦ rfl)
          simp [Pi.single_apply, hr]
      · rw [hzero_ne (m' + 3) .iotaR0 _ w hw]; dsimp only
        by_cases hr0 : r.1 = 0
        · rw [if_tC hr0]; exact (singleV_apply_ne R _ hw _).symm
        · rw [if_fC hr0]; rfl
  · rcases m with _ | m'
    · fin_cases r; funext w; by_cases hw : w = 3
      · subst hw; rw [(graphRaw R 2).labelEnd_apply_self]
        change _ = -(ppSrcVec R 2 0 3)
        dsimp only [pSrcVec0, ppSrcVec, P1Label.deg, P1Label.tgt, show (-1 : ℤ) ≠ 0 by decide,
          ↓reduceDIte, graphRaw, graphAct10, mkLM, LinearMap.coe_mk, AddHom.coe_mk]
        rw [singleV_apply_self, singleV_apply_self]
        refine Prod.ext (funext fun t ↦ ?_) (funext fun t ↦ t.elim0)
        fin_cases t <;> simp [leftSumPair, finSplitEquiv, kronPairVec, r1Dim0_3, Pi.single_apply]
      · rw [hzero_ne 2 .iotaRY _ w hw]; change 0 = -(ppSrcVec R 2 0 w)
        rw [ppSrcVec, singleV_apply_ne R _ hw, neg_zero]
    · funext w; by_cases hw : w = 3
      · subst hw; rw [(graphRaw R (m' + 3)).labelEnd_apply_self]; simp [P1Label.deg, graphRaw, graphAct10]
      · exact hzero_ne (m' + 3) .iotaRY _ w hw
  · funext w; by_cases hw : w = 3
    · subst hw; rw [(graphRaw R (m + 2)).labelEnd_apply_self]; simp [P1Label.deg, graphRaw, graphAct10]
    · exact hzero_ne (m + 2) .iotaRX _ w hw
  · rcases m with _ | m'
    · funext w; by_cases hw : w = 2
      · subst hw; rw [(graphRaw R 2).labelEnd_apply_self]; simp [P1Label.deg, graphRaw, graphAct00, graphAct11]
      · exact hzero_ne 2 .iota00 _ w hw
    · funext w; by_cases hw : w = 2
      · subst hw; rw [(graphRaw R (m' + 3)).labelEnd_apply_self]
        dsimp only [pSrcVec0, ppTgtVec, P1Label.deg, P1Label.tgt, ↓reduceDIte,
          graphRaw, graphAct00, graphAct11, mkLM, LinearMap.coe_mk, AddHom.coe_mk]
        rw [singleV_apply_self]
        by_cases h2r : 2 * r.1 < m' + 1
        · rw [dif_tC h2r, singleV_apply_self]
          refine Prod.ext (funext fun t ↦ ?_) (funext fun t ↦ ?_)
          · simp [leftSumPair, finSplitEquiv, r1Dim0_2]
          · simp only [kronPairVec, leftSumPair, KronKind.pPrimeKind, KronKind.deg,
              show (1 : ℤ) ≠ 0 by decide, ↓reduceDIte, Pi.single_apply]
            have h2r' : 2 * r.1 < (KronKind.pPrimeKind (m' + 3)).dimTgt := h2r
            by_cases ht : t.1 = 2 * r.1
            · rw [if_tC (by omega : t.1 % 2 = 0), if_tC (Fin.ext (by dsimp only; omega)),
                if_tC (Fin.ext (by dsimp only; omega))]
            · by_cases hmod : t.1 % 2 = 0
              · rw [if_tC hmod, if_fC (fun hc ↦ ht (by have := congrArg Fin.val hc; dsimp only at this; omega)),
                  if_fC (fun hc ↦ ht (by have := congrArg Fin.val hc; dsimp only at this; omega))]
              · rw [if_fC hmod, if_fC (fun hc ↦ hmod (by have := congrArg Fin.val hc; dsimp only at this; omega))]
        · rw [dif_fC h2r]
          refine Prod.ext (funext fun _ ↦ rfl) (funext fun t ↦ ?_)
          by_cases hmod : t.1 % 2 = 0
          · have hne : (⟨t.1 / 2, by have := t.2; dsimp [graphDim1] at this; omega⟩ : Fin (m' + 2)) ≠ r := by
              intro hdiv; have := congrArg Fin.val hdiv; dsimp only at this; have := t.2; dsimp [graphDim1] at this; omega
            simp [hmod, Pi.single_apply, hne]
          · simp [hmod]
      · rw [hzero_ne (m' + 3) .iota00 _ w hw]; dsimp only
        by_cases h2r : 2 * r.1 < m' + 1
        · rw [dif_tC h2r]; exact (singleV_apply_ne R _ hw _).symm
        · rw [dif_fC h2r]; rfl
  · rcases m with _ | m'
    · funext w; by_cases hw : w = 2
      · subst hw; rw [(graphRaw R 2).labelEnd_apply_self]; simp [P1Label.deg, graphRaw, graphAct00, graphAct11]
      · exact hzero_ne 2 .iota01 _ w hw
    · funext w; by_cases hw : w = 2
      · subst hw; rw [(graphRaw R (m' + 3)).labelEnd_apply_self]
        dsimp only [pSrcVec0, ppTgtVec, P1Label.deg, P1Label.tgt, ↓reduceDIte,
          graphRaw, graphAct00, graphAct11, mkLM, LinearMap.coe_mk, AddHom.coe_mk]
        rw [singleV_apply_self]
        by_cases h2r : 2 * r.1 + 1 < m' + 1
        · rw [dif_tC h2r, singleV_apply_self]
          refine Prod.ext (funext fun t ↦ ?_) (funext fun t ↦ ?_)
          · simp [leftSumPair, finSplitEquiv, r1Dim0_2]
          · simp only [kronPairVec, leftSumPair, KronKind.pPrimeKind, KronKind.deg,
              show (1 : ℤ) ≠ 0 by decide, ↓reduceDIte, Pi.single_apply]
            by_cases ht : t.1 = 2 * r.1 + 1
            · rw [if_tC (by omega : t.1 % 2 = 1), if_tC (Fin.ext (by dsimp only; omega)),
                if_tC (Fin.ext (by dsimp only; omega))]
            · by_cases hmod : t.1 % 2 = 1
              · rw [if_tC hmod, if_fC (fun hc ↦ ht (by have := congrArg Fin.val hc; dsimp only at this; omega)),
                  if_fC (fun hc ↦ ht (by have := congrArg Fin.val hc; dsimp only at this; omega))]
              · rw [if_fC hmod, if_fC (fun hc ↦ hmod (by have := congrArg Fin.val hc; dsimp only at this; omega))]
        · rw [dif_fC h2r]
          refine Prod.ext (funext fun _ ↦ rfl) (funext fun t ↦ ?_)
          by_cases hmod : t.1 % 2 = 1
          · have hne : (⟨t.1 / 2, by have := t.2; dsimp [graphDim1] at this; omega⟩ : Fin (m' + 2)) ≠ r := by
              intro hdiv; have := congrArg Fin.val hdiv; dsimp only at this; have := t.2; dsimp [graphDim1] at this; omega
            simp [hmod, Pi.single_apply, hne]
          · simp [hmod]
      · rw [hzero_ne (m' + 3) .iota01 _ w hw]; dsimp only
        by_cases h2r : 2 * r.1 + 1 < m' + 1
        · rw [dif_tC h2r]; exact (singleV_apply_ne R _ hw _).symm
        · rw [dif_fC h2r]; rfl
  · rcases m with _ | m'
    · fin_cases r; funext w; by_cases hw : w = 3
      · subst hw; rw [(graphRaw R 2).labelEnd_apply_self]
        dsimp only [pSrcVec0, ppSrcVec, P1Label.deg, P1Label.tgt, show (-1 : ℤ) ≠ 0 by decide,
          ↓reduceDIte, graphRaw, graphAct10, mkLM, LinearMap.coe_mk, AddHom.coe_mk]
        rw [singleV_apply_self, singleV_apply_self]
        refine Prod.ext (funext fun t ↦ ?_) (funext fun t ↦ t.elim0)
        fin_cases t <;> simp [leftSumPair, finSplitEquiv, kronPairVec, r1Dim0_3, Pi.single_apply]
      · rw [hzero_ne 2 .h0 _ w hw, ppSrcVec, (singleV_apply_ne R _ hw _).symm]
    · funext w; by_cases hw : w = 3
      · subst hw; rw [(graphRaw R (m' + 3)).labelEnd_apply_self]; simp [P1Label.deg, graphRaw, graphAct10]
      · exact hzero_ne (m' + 3) .h0 _ w hw
  · rw [act_mulC, act_pAC, act_pAC]
    rcases m with _ | m'
    · funext w; by_cases hw : w = 2
      · subst hw; rw [(graphRaw R 2).labelEnd_apply_self]; simp [P1Label.deg, graphRaw, graphAct00, graphAct11]
      · exact hzero_ne 2 .h1 _ w hw
    · funext w; by_cases hw : w = 2
      · subst hw; rw [(graphRaw R (m' + 3)).labelEnd_apply_self]
        dsimp only [P1Label.deg, P1Label.tgt, ↓reduceDIte, graphRaw, graphAct00, graphAct11, LinearMap.id_apply]
        rw [(graphRaw R (m' + 3)).labelEnd_apply_self]
        dsimp only [pSrcVec0, ppTgtVec, P1Label.deg, P1Label.tgt, ↓reduceDIte,
          graphRaw, graphAct00, graphAct11, dualMulX, mkLM, LinearMap.coe_mk, AddHom.coe_mk]
        rw [singleV_apply_self]
        by_cases hr : r.1 < m' + 1
        · rw [dif_tC hr, singleV_apply_self]
          refine Prod.ext (funext fun t ↦ ?_) (funext fun t ↦ ?_)
          · simp [leftSumPair, finSplitEquiv, r1Dim0_2]
          · simp only [kronPairVec, leftSumPair, KronKind.pPrimeKind, KronKind.deg,
              show (1 : ℤ) ≠ 0 by decide, ↓reduceDIte, Pi.single_apply]
            by_cases ht : t.1 = r.1
            · rw [if_tC (Fin.ext (by simp; omega)), if_tC (Fin.ext (by dsimp only; omega))]
            · rw [if_fC (fun hc ↦ ht (by have := congrArg Fin.val hc; simp at this; omega)),
                if_fC (fun hc ↦ ht (by have := congrArg Fin.val hc; dsimp only at this; omega))]
        · rw [dif_fC hr]
          refine Prod.ext (funext fun _ ↦ rfl) (funext fun t ↦ ?_)
          have hne : t.castSucc ≠ r := fun h ↦ hr (by have := congrArg Fin.val h; simp at this; have := t.2; dsimp [graphDim1] at this; omega)
          simp [Pi.single_apply, hne]
      · rw [hzero_ne (m' + 3) .h1 _ w hw]; dsimp only
        by_cases hr : r.1 < m' + 1
        · rw [dif_tC hr]; exact (singleV_apply_ne R _ hw _).symm
        · rw [dif_fC hr]; rfl
  · rw [act_mulC, act_pAC, act_pAC]
    rcases m with _ | m'
    · funext w; by_cases hw : w = 2
      · subst hw; rw [(graphRaw R 2).labelEnd_apply_self]; simp [P1Label.deg, graphRaw, graphAct00, graphAct11]
      · exact hzero_ne 2 .h1 _ w hw
    · funext w; by_cases hw : w = 2
      · subst hw; rw [(graphRaw R (m' + 3)).labelEnd_apply_self]
        dsimp only [P1Label.deg, P1Label.tgt, ↓reduceDIte, graphRaw, graphAct00, graphAct11, LinearMap.id_apply]
        rw [(graphRaw R (m' + 3)).labelEnd_apply_self]
        dsimp only [pSrcVec0, ppTgtVec, P1Label.deg, P1Label.tgt, ↓reduceDIte,
          graphRaw, graphAct00, graphAct11, dualMulY, mkLM, LinearMap.coe_mk, AddHom.coe_mk]
        rw [singleV_apply_self]
        by_cases hr : 0 < r.1
        · rw [dif_tC hr, singleV_apply_self]
          refine Prod.ext (funext fun t ↦ ?_) (funext fun t ↦ ?_)
          · simp [leftSumPair, finSplitEquiv, r1Dim0_2]
          · simp only [kronPairVec, leftSumPair, KronKind.pPrimeKind, KronKind.deg,
              show (1 : ℤ) ≠ 0 by decide, ↓reduceDIte, Pi.single_apply]
            by_cases ht : t.1 + 1 = r.1
            · rw [if_tC (Fin.ext (by simp; omega)), if_tC (Fin.ext (by dsimp only; omega))]
            · rw [if_fC (fun hc ↦ ht (by have := congrArg Fin.val hc; simp at this; omega)),
                if_fC (fun hc ↦ ht (by have := congrArg Fin.val hc; dsimp only at this; omega))]
        · rw [dif_fC hr]
          refine Prod.ext (funext fun _ ↦ rfl) (funext fun t ↦ ?_)
          have hne : t.succ ≠ r := fun h ↦ hr (by have := congrArg Fin.val h; simp at this; omega)
          simp [Pi.single_apply, hne]
      · rw [hzero_ne (m' + 3) .h1 _ w hw]; dsimp only
        by_cases hr : 0 < r.1
        · rw [dif_tC hr]; exact (singleV_apply_ne R _ hw _).symm
        · rw [dif_fC hr]; rfl

private lemma graphRaw_ab_on_vecs (i : ℕ) :
    (∀ (k : Fin 3), (graphRaw R i).labelEnd (.abv 1 k) (oSrcVec R i 1) = 0) ∧
    (∀ (k : Fin 3), (graphRaw R i).labelEnd (.abv 1 k) (oSrcVec R i 0) = 0) ∧
    (∀ (k : Fin 3), (graphRaw R 0).labelEnd (.abv 1 k) (ppSrcVec R 0 0) =
      if k.1 = 0 then eVec R 0 else 0) ∧
    (∀ (k : Fin 3), (graphRaw R 1).labelEnd (.abv 1 k) (ppSrcVec R 1 0) =
      if k.1 = 1 then eVec R 1 else 0) ∧
    (∀ (k : Fin 3), (graphRaw R 2).labelEnd (.abv 1 k) (ppSrcVec R 2 0) =
      if k.1 = 2 then eVec R 2 else 0) ∧
    (∀ (m' : ℕ) (k : Fin 4) (u : Fin (m' + 1)),
      (graphRaw R (m' + 3)).labelEnd (.abvR 1 k) (ppTgtVec R (m' + 3) u) =
        if k.1 = 3 ∧ u.1 = m' then -(eVec R (m' + 3)) else 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k; funext w; by_cases hw : w = 4
    · subst hw; rw [(graphRaw R i).labelEnd_apply_self]
      rcases i with _ | _ | _ | m'
      · fin_cases k <;> (dsimp [oSrcVec, P1Label.deg, graphRaw, graphAct00, mkLM, rightSumPair, finSplitEquiv, r1Dim0_3]; rw [singleV_apply_self]; refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0); fin_cases r; simp)
      · fin_cases k <;> (dsimp [oSrcVec, P1Label.deg, graphRaw, graphAct00, mkLM, rightSumPair, finSplitEquiv, r1Dim0_3]; rw [singleV_apply_self]; refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0); fin_cases r; simp)
      · fin_cases k <;> (dsimp [oSrcVec, P1Label.deg, graphRaw, graphAct00, mkLM, rightSumPair, finSplitEquiv, r1Dim0_3]; rw [singleV_apply_self]; refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0); fin_cases r; simp)
      · simp [P1Label.deg, graphRaw, graphAct00, graphAct11, oSrcVec]
    · exact (graphRaw R i).labelEnd_apply_ne hw _
  · intro k; funext w; by_cases hw : w = 4
    · subst hw; rw [(graphRaw R i).labelEnd_apply_self]
      rcases i with _ | _ | _ | m'
      · fin_cases k <;> (dsimp [oSrcVec, P1Label.deg, graphRaw, graphAct00, mkLM, rightSumPair, finSplitEquiv, r1Dim0_3]; rw [singleV_apply_self]; refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0); fin_cases r; simp)
      · fin_cases k <;> (dsimp [oSrcVec, P1Label.deg, graphRaw, graphAct00, mkLM, rightSumPair, finSplitEquiv, r1Dim0_3]; rw [singleV_apply_self]; refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0); fin_cases r; simp)
      · fin_cases k <;> (dsimp [oSrcVec, P1Label.deg, graphRaw, graphAct00, mkLM, rightSumPair, finSplitEquiv, r1Dim0_3]; rw [singleV_apply_self]; refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0); fin_cases r; simp)
      · simp [P1Label.deg, graphRaw, graphAct00, graphAct11, oSrcVec]
    · exact (graphRaw R i).labelEnd_apply_ne hw _
  · intro k; funext w; by_cases hw : w = 4
    · subst hw; rw [(graphRaw R 0).labelEnd_apply_self]
      fin_cases k <;> (dsimp [ppSrcVec, eVec, P1Label.deg, graphRaw, graphAct00, graphAct11, mkLM, leftSumPair, finSplitEquiv, kronPairVec, r1Dim0_3]; first | rfl | (rw [singleV_apply_self]; try rw [singleV_apply_self]; refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0); fin_cases r; simp [r1Dim0_3, Pi.single_apply]))
    · rw [(graphRaw R 0).labelEnd_apply_ne hw]; by_cases hk : k.1 = 0 <;> simp [hk, eVec, singleV_apply_ne R _ hw]
  · intro k; funext w; by_cases hw : w = 4
    · subst hw; rw [(graphRaw R 1).labelEnd_apply_self]
      fin_cases k <;> (dsimp [ppSrcVec, eVec, P1Label.deg, graphRaw, graphAct00, graphAct11, mkLM, leftSumPair, finSplitEquiv, kronPairVec, r1Dim0_3]; first | rfl | (rw [singleV_apply_self]; try rw [singleV_apply_self]; refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0); fin_cases r; simp [r1Dim0_3, Pi.single_apply]))
    · rw [(graphRaw R 1).labelEnd_apply_ne hw]; by_cases hk : k.1 = 1 <;> simp [hk, eVec, singleV_apply_ne R _ hw]
  · intro k; funext w; by_cases hw : w = 4
    · subst hw; rw [(graphRaw R 2).labelEnd_apply_self]
      fin_cases k <;> (dsimp [ppSrcVec, eVec, P1Label.deg, graphRaw, graphAct00, graphAct11, mkLM, leftSumPair, finSplitEquiv, kronPairVec, r1Dim0_3]; first | rfl | (rw [singleV_apply_self]; try rw [singleV_apply_self]; refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0); fin_cases r; simp [r1Dim0_3, Pi.single_apply]))
    · rw [(graphRaw R 2).labelEnd_apply_ne hw]; by_cases hk : k.1 = 2 <;> simp [hk, eVec, singleV_apply_ne R _ hw]
  · intro m' k u; funext w; by_cases hw : w = 4
    · subst hw; rw [(graphRaw R (m' + 3)).labelEnd_apply_self]
      dsimp only [ppTgtVec, eVec, P1Label.deg, P1Label.tgt, show (-1 : ℤ) ≠ 0 by decide,
        ↓reduceDIte, graphRaw, graphAct10]
      by_cases hk : k.1 = 3
      · rw [if_tC hk]
        dsimp only [mkLM, LinearMap.coe_mk, AddHom.coe_mk]
        rw [singleV_apply_self]
        by_cases hu : u.1 = m'
        · rw [if_tC ⟨hk, hu⟩, Pi.neg_apply, singleV_apply_self]
          have hue : u = ⟨m', by omega⟩ := Fin.ext hu; rw [hue]
          refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0)
          fin_cases r; simp [leftSumPair, kronPairVec, KronKind.pPrimeKind, KronKind.deg]
        · rw [if_fC (fun h ↦ hu h.2)]
          have hne : (⟨m', by omega⟩ : Fin (m' + 1)) ≠ u := fun h ↦ hu (congrArg Fin.val h).symm
          refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0)
          fin_cases r; simp [leftSumPair, kronPairVec, KronKind.pPrimeKind, KronKind.deg, Pi.single_apply, Fin.ext_iff, hu]
      · rw [if_fC hk, if_fC (fun h ↦ hk h.1)]; rfl
    · rw [(graphRaw R (m' + 3)).labelEnd_apply_ne hw]; split_ifs
      · rw [Pi.neg_apply, eVec, singleV_apply_ne R _ hw, neg_zero]
      · rfl

private lemma graphRaw_spb_on_pSrcVec0 (m : ℕ) (r : Fin (m + 1)) :
    (((graphRaw R (m + 2)).action false (spb0 R)).unop (pSrcVec0 R (m + 2) r) = 0) ∧
    (((graphRaw R (m + 2)).action false (spb1 R)).unop (pSrcVec0 R (m + 2) r) = 0) ∧
    (((graphRaw R (m + 2)).action false (spb2 R)).unop (pSrcVec0 R (m + 2) r) =
      match m, r with
      | 0, _ => -(eVec R 2)
      | m' + 1, r => if r.1 = m' + 1 then -(eVec R (m' + 3)) else 0) := by
  have hops := graphRaw_src0_ops R m r
  have hab := graphRaw_ab_on_vecs R (m + 2)
  have habR := hab.2.2.2.2.2
  rcases m with _ | m'
  · fin_cases r
    have hsp0 : ((graphRaw R 2).action false (spb0 R)).unop (pSrcVec0 R 2 0) = 0 := by
      have hops0 := graphRaw_src0_ops R 0 0
      dsimp only at hops0
      dsimp only [spb0]; rw [map_add, MulOpposite.unop_add, LinearMap.add_apply,
        act_mulC, act_pAC, act_pAC, hops0.2.2.2.2.2.1, hab.2.2.2.2.1 0,
        act_mulC, act_pAC, hops0.2.2.2.2.2.2.1, map_zero, if_fC (by decide), add_zero]
    have hsp1 : ((graphRaw R 2).action false (spb1 R)).unop (pSrcVec0 R 2 0) = 0 := by
      have hops0 := graphRaw_src0_ops R 0 0
      dsimp only at hops0
      dsimp only [spb1]; rw [map_add, MulOpposite.unop_add, LinearMap.add_apply,
        map_neg, MulOpposite.unop_neg, LinearMap.neg_apply,
        act_mulC, act_pAC, act_pAC, hops0.2.2.2.2.2.1, hab.2.2.2.2.1 1,
        act_mulC, act_pAC, hops0.2.2.2.2.2.2.1, map_zero, if_fC (by decide), neg_zero, add_zero]
    have hsp2 : ((graphRaw R 2).action false (spb2 R)).unop (pSrcVec0 R 2 0) = -(eVec R 2) := by
      have hops0 := graphRaw_src0_ops R 0 0
      dsimp only at hops0
      dsimp only [spb2]; rw [map_add, MulOpposite.unop_add, LinearMap.add_apply,
        map_add, MulOpposite.unop_add, LinearMap.add_apply,
        map_neg, MulOpposite.unop_neg, LinearMap.neg_apply,
        act_mulC, act_pAC, act_pAC, hops0.2.2.2.2.2.1, hab.2.2.2.2.1 2,
        act_mulC, act_pAC, hops0.2.2.2.2.2.2.1, map_zero,
        act_mulC, act_pAC, hops0.2.2.2.2.2.2.2, map_zero, if_tC (by decide), add_zero, add_zero]
    exact ⟨hsp0, hsp1, hsp2⟩
  · refine ⟨?_, ?_, ?_⟩
    · dsimp only [spb0]; rw [map_add, MulOpposite.unop_add, LinearMap.add_apply,
        act_mulC, act_pAC, act_pAC, hops.2.2.2.2.2.1, map_zero, zero_add,
        act_mulC, act_pAC, hops.2.2.2.2.2.2.1]; dsimp only
      by_cases hr : r.1 < m' + 1
      · rw [dif_tC hr, habR m' 0 ⟨r.1, hr⟩, if_fC (fun h ↦ by cases h.1)]
      · rw [dif_fC hr]; exact map_zero _
    · dsimp only [spb1]; rw [map_add, MulOpposite.unop_add, LinearMap.add_apply,
        map_neg, MulOpposite.unop_neg, LinearMap.neg_apply,
        act_mulC, act_pAC, act_pAC, hops.2.2.2.2.2.1, map_zero, neg_zero, zero_add,
        act_mulC, act_pAC, hops.2.2.2.2.2.2.1]; dsimp only
      by_cases hr : r.1 < m' + 1
      · rw [dif_tC hr, habR m' 1 ⟨r.1, hr⟩, if_fC (fun h ↦ by cases h.1)]
      · rw [dif_fC hr]; exact map_zero _
    · dsimp only [spb2]; rw [map_add, MulOpposite.unop_add, LinearMap.add_apply,
        map_add, MulOpposite.unop_add, LinearMap.add_apply,
        map_neg, MulOpposite.unop_neg, LinearMap.neg_apply,
        act_mulC, act_pAC, act_pAC, hops.2.2.2.2.2.1, map_zero, neg_zero, zero_add,
        act_mulC, act_pAC, hops.2.2.2.2.2.2.1, act_mulC, act_pAC, hops.2.2.2.2.2.2.2]; dsimp only
      have h1 : (graphRaw R (m' + 3)).labelEnd (.abvR 1 2)
          (if h : r.1 < m' + 1 then ppTgtVec R (m' + 3) ⟨r.1, h⟩ else 0) = 0 := by
        by_cases hr : r.1 < m' + 1
        · rw [dif_tC hr, habR m' 2 ⟨r.1, hr⟩, if_fC (fun h ↦ by have := h.1; omega)]
        · rw [dif_fC hr]; exact map_zero _
      rw [h1, zero_add]
      by_cases hr : 0 < r.1
      · rw [dif_tC hr, habR m' 3 ⟨r.1 - 1, by have := r.2; omega⟩]
        by_cases hrm : r.1 = m' + 1
        · rw [if_tC ⟨rfl, by dsimp only; omega⟩, if_tC hrm]
        · rw [if_fC (by intro h; exact hrm (by dsimp only at h; omega)), if_fC hrm]
      · rw [dif_fC hr, map_zero, if_fC (by omega)]

private lemma p1AVal_gCoreP_q0_eval {i j : ℕ} (q0 : (SDR.twoTermComplex (R := R) 1 (rightSymPolyOp R R 2 (j + 3))).X 1)
    (k : Fin 3) :
    p1AVal (gBlocksToP1Var R i j 1 ((0, 0), (0, (0, (0, (((q0, 0), 0), 0))))))
      (pA R (withPin := false) (.q 0 k) rfl) (hVec R i) =
      singleV R (graphRaw R j) 6 (q0.1 ⟨rfl⟩ k, 0) := by
  let b : GBlocksX R i j 1 := ((0, 0), (0, (0, (0, (((q0, 0), 0), 0)))))
  funext w; by_cases hw : w = 6
  · subst hw; rw [singleV_apply_self]
    refine Prod.ext (funext fun v ↦ ?_) (funext fun r ↦ r.elim0)
    change qTgtEval R j (p1AVal (gBlocksToP1Var R i j 1 b) (pA R (.q 0 k) rfl) (hVec R i)) v = q0.1 ⟨rfl⟩ k v
    rw [qTgtEval_aVal_q0, dif_tC rfl]
  · rw [p1AVal_gBlocksToP1Var_ne_src R b (.q 0 k) rfl rfl (hVec R i) hw, singleV_apply_ne R _ hw]

private lemma p1AVal_gCoreP_q1_eval {i j : ℕ} (q1 : (SDR.twoTermComplex (R := R) 1 (rightSymPolyOp R R 2 (j + 3))).X 1)
    (k : Fin 3) :
    p1AVal (gBlocksToP1Var R i j 1 ((0, 0), (0, (0, (0, (((0, q1), 0), 0))))))
      (pA R (withPin := false) (.q 1 k) rfl) (hVec R i) =
      singleV R (graphRaw R j) 6 (q1.1 ⟨rfl⟩ k, 0) := by
  let b : GBlocksX R i j 1 := ((0, 0), (0, (0, (0, (((0, q1), 0), 0)))))
  funext w; by_cases hw : w = 6
  · subst hw; rw [singleV_apply_self]
    refine Prod.ext (funext fun v ↦ ?_) (funext fun r ↦ r.elim0)
    change qTgtEval R j (p1AVal (gBlocksToP1Var R i j 1 b) (pA R (.q 1 k) rfl) (hVec R i)) v = q1.1 ⟨rfl⟩ k v
    rw [qTgtEval_aVal_q1, dif_tC rfl]
  · rw [p1AVal_gBlocksToP1Var_ne_src R b (.q 1 k) rfl rfl (hVec R i) hw, singleV_apply_ne R _ hw]

/-! ### 2.1 `twist_F_q0`: Layer-F twist of pure `q0` (`= -z^i c0(z)`) -/

/-- Generic Layer-F twist of ANY pure-`q0` element (with `q0.2 = 0` in deg 1):
reads `-q0 0` at `i = 0`, `-q0 1` at `i = 1`, `-q0 2` (shifted by `i - 2`) at `i ≥ 2`!
Specialized below to BOTH `gCoreP_q0` (`-z^i c0(z)`) AND Regime 3's `q0Reg3` (`= 0`)! -/
lemma gCorePTwist_pure_q0 (i j : ℕ)
    (q0 : (SDR.twoTermComplex (R := R) 1 (rightSymPolyOp R R 2 (j + 3))).X 1)
    (d : Fin (2 * (i + j) + 1)) :
    gCorePTwist R i j (0, (0, (((q0, 0), 0), 0))) d =
      match i, d with
      | 0, d => if h : d.1 < j + 3 then -(q0.1 ⟨rfl⟩ 0 ⟨d.1, h⟩) else 0
      | 1, d => if h : d.1 < j + 3 then -(q0.1 ⟨rfl⟩ 1 ⟨d.1, h⟩) else 0
      | 2, d => if h : d.1 < j + 3 then -(q0.1 ⟨rfl⟩ 2 ⟨d.1, h⟩) else 0
      | m' + 3, d =>
        if h : m' + 1 ≤ d.1 ∧ d.1 - (m' + 1) < j + 3 then
          -(q0.1 ⟨rfl⟩ 2 ⟨d.1 - (m' + 1), h.2⟩)
        else 0 := by
  let cp : GCorePX R i j 1 := (0, (0, (((q0, 0), 0), 0)))
  let f : P1Var0 R i j 1 := gBlocksToP1Var R i j 1 ((0, 0), (0, cp))
  have hV : p1VVal f = 0 := p1VVal_gCoreP_zero R cp rfl rfl rfl rfl
  have hq02 : cp.2.2.1.1.1.2 = 0 := funext fun h ↦ by have := h.down; omega
  have hAne : ∀ (l : P1Label) (hl0 : l.isPin = false), (∀ k, l ≠ .q 0 k) →
      ∀ x, p1AVal f (pA R (withPin := false) l hl0) x = 0 := fun l hl0 hq x ↦
    p1AVal_gCoreP_zero_of_label R cp l hl0
      ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl,
       fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
       fun k h ↦ absurd h (hq k), fun _ _ ↦ hq02, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl⟩ x
  have ⟨hrel6_0, hiota_0, hrel6S_0⟩ := p1AVal_d_rel6_rel6S_iota_zero R f hV fun l hl0 hl ↦
    hAne l hl0 fun k hk ↦ by subst hk; rcases hl with ⟨_, h⟩ | h | h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | h | h | ⟨_, h⟩ | h | ⟨_, h⟩ | h | h | h | h | h | h | ⟨_, h⟩ <;> cases h
  rcases i with _ | _ | _ | m'
  · -- i = 0
    have h71 : ∀ u : Fin (j + 3), (p1AVal (p1VarD f) (ar7_1 R) (pSrcVec1 R 0 0) 6).1 u = -(q0.1 ⟨rfl⟩ 0 u) := fun u ↦ by
      rw [p1AVal_d_pA R f .rel7_1 rfl (pSrcVec1_mem_deg0C R 0 (by decide) 0), hV]
      simp only [LinearMap.zero_apply, map_zero, sub_self, zero_add, gradedSign_smul_eq,
        Int.negOnePow_one, Int.negOnePow_zero, one_smul]
      change (((-1 : ℤˣ) • p1AVal f (p1LabelBoundary R .rel7_1) (pSrcVec1 R 0 0)) 6).1 u = _
      dsimp only [p1LabelBoundary, dot3]
      have hpb : ∀ (p : pathAlgebra R (P1V false)), (p = pb0 R ∨ p = pb1 R ∨ p = aN R) →
          ∀ k y, p1AVal f (p * ag R * aq1 R k) y = 0 := by
        rintro p (rfl | rfl | rfl) k y
        · exact p1AVal_mul_zero_both R f _ _ (fun z ↦ p1AVal_mul_zero_both R f _ _
            (fun w ↦ p1AVal_mul_zero_both R f _ _ (fun t ↦ p1AVal_mul_zero_both R f _ _
              (hAne .h1 rfl (by intro _ h; cases h)) (hAne (.kron 1 true) rfl (by intro _ h; cases h)) t)
              (hAne (.abv 1 0) rfl (by intro _ h; cases h)) w)
            (hAne .g rfl (by intro _ h; cases h)) z) (hAne (.q 1 k) rfl (by intro _ h; cases h)) y
        · exact p1AVal_mul_zero_both R f _ _ (fun z ↦ p1AVal_mul_zero_both R f _ _
            (fun w ↦ p1AVal_mul_zero_both R f _ _ (fun t ↦ p1AVal_mul_zero_both R f _ _
              (hAne .h1 rfl (by intro _ h; cases h)) (hAne (.kron 1 true) rfl (by intro _ h; cases h)) t)
              (hAne (.abv 1 1) rfl (by intro _ h; cases h)) w)
            (hAne .g rfl (by intro _ h; cases h)) z) (hAne (.q 1 k) rfl (by intro _ h; cases h)) y
        · exact p1AVal_mul_zero_both R f _ _ (fun z ↦ p1AVal_mul_zero_both R f _ _
            (hAne (.mn 1) rfl (by intro _ h; cases h)) (hAne .g rfl (by intro _ h; cases h)) z)
            (hAne (.q 1 k) rfl (by intro _ h; cases h)) y
      rw [p1AVal_add_path, p1AVal_add_path, p1AVal_sub_path, hpb _ (Or.inl rfl), hpb _ (Or.inr (Or.inl rfl)),
        hpb _ (Or.inr (Or.inr rfl)), sub_zero, add_zero, add_zero]
      rw [p1AVal_mul_left_zero R f (aiota1 R) _ (hAne .iota1 rfl (by intro _ h; cases h)), act_pAC]
      have hi1 := (graphRaw_iota1_pa_on_pSrcVec1 R 0 (Or.inl rfl)).1
      change (((-1 : ℤˣ) • p1AVal f _ ((graphRaw R 0).labelEnd .iota1 (pSrcVec1 R 0 ⟨0, by decide⟩))) 6).1 u = _
      rw [hi1]
      have hterm : ∀ k : Fin 3, p1AVal f (ab R k * at_ R * aq0 R k) (ppSrcVec R 0 0 + oSrcVec R 0 1) =
          if k.1 = 0 then singleV R (graphRaw R j) 6 (q0.1 ⟨rfl⟩ 0, 0) else 0 := fun k ↦ by
        rw [p1AVal_mul_left_zero R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _
          (hAne (.abv 1 k) rfl (by intro _ h; cases h)) (hAne .t rfl (by intro _ h; cases h)) y)]
        rw [act_mulC, act_pAC, act_pAC, map_add, (graphRaw_ab_on_vecs R 0).1 k, add_zero,
          (graphRaw_ab_on_vecs R 0).2.2.1 k]
        by_cases hk : k.1 = 0
        · have hk0 : k = 0 := Fin.ext hk; subst hk0
          rw [if_tC (by decide), if_tC (by decide)]
          have ht : (graphRaw R 0).labelEnd .t (eVec R 0) = hVec R 0 := graphRaw_t_eVec R 0
          rw [ht]; exact p1AVal_gCoreP_q0_eval R q0 0
        · rw [if_fC hk, if_fC hk, map_zero, map_zero]
      rw [show (ppSrcVec R 0 ⟨0, by decide⟩ : (graphRaw R 0).Carrier) = ppSrcVec R 0 0 from rfl,
          show (oSrcVec R 0 ⟨1, by decide⟩ : (graphRaw R 0).Carrier) = oSrcVec R 0 1 from rfl,
          p1AVal_add_path, p1AVal_add_path, hterm 0, hterm 1, hterm 2]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte,
        show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide, add_zero, Units.neg_smul, one_smul,
        Pi.neg_apply, Prod.fst_neg]
      rw [singleV_apply_self]
    by_cases hj : j ≤ 2
    · rw [gCorePTwist, fSDR_p_δ_le1_le2 R (Or.inl rfl) hj, restToP1Var_gCorePRest]; dsimp only
      have h6z : (if h : 2 * j ≤ d.1 then (p1AVal (p1VarD f) (ar6 R ⟨d.1 - 2 * j, by omega⟩) (pSrcVec1 R 0 ⟨0, by decide⟩) 5).1 0 else 0) = 0 := by
        by_cases h6 : 2 * j ≤ d.1
        · rw [dif_tC h6, hrel6_0]; rfl
        · rw [dif_fC h6]
      rw [h6z, add_zero]
      by_cases h : d.1 < j + 3
      · rw [dif_tC h, dif_tC h]; exact h71 ⟨d.1, h⟩
      · rw [dif_fC h, dif_fC h]
    · obtain ⟨n, rfl⟩ : ∃ n, j = n + 3 := ⟨j - 3, by omega⟩
      rw [gCorePTwist, fSDR_p_δ_le1_ge3 R (Or.inl rfl), restToP1Var_gCorePRest]; dsimp only
      by_cases h1 : d.1 < n + 6
      · rw [dif_tC h1, dif_tC h1]; exact h71 ⟨d.1, h1⟩
      · rw [dif_fC h1, dif_fC h1]
        by_cases h2 : d.1 < 2 * n + 6
        · rw [dif_tC h2, hiota_0 .iota1 rfl (Or.inl rfl)]; rfl
        · rw [dif_fC h2, hrel6_0]; rfl
  · -- i = 1
    have h71 : ∀ u : Fin (j + 3), (p1AVal (p1VarD f) (ar7_1 R) (pSrcVec1 R 1 0) 6).1 u = -(q0.1 ⟨rfl⟩ 1 u) := fun u ↦ by
      rw [p1AVal_d_pA R f .rel7_1 rfl (pSrcVec1_mem_deg0C R 1 (by decide) 0), hV]
      simp only [LinearMap.zero_apply, map_zero, sub_self, zero_add, gradedSign_smul_eq,
        Int.negOnePow_one, Int.negOnePow_zero, one_smul]
      change (((-1 : ℤˣ) • p1AVal f (p1LabelBoundary R .rel7_1) (pSrcVec1 R 1 0)) 6).1 u = _
      dsimp only [p1LabelBoundary, dot3]
      have hpb : ∀ (p : pathAlgebra R (P1V false)), (p = pb0 R ∨ p = pb1 R ∨ p = aN R) →
          ∀ k y, p1AVal f (p * ag R * aq1 R k) y = 0 := by
        rintro p (rfl | rfl | rfl) k y
        · exact p1AVal_mul_zero_both R f _ _ (fun z ↦ p1AVal_mul_zero_both R f _ _
            (fun w ↦ p1AVal_mul_zero_both R f _ _ (fun t ↦ p1AVal_mul_zero_both R f _ _
              (hAne .h1 rfl (by intro _ h; cases h)) (hAne (.kron 1 true) rfl (by intro _ h; cases h)) t)
              (hAne (.abv 1 0) rfl (by intro _ h; cases h)) w)
            (hAne .g rfl (by intro _ h; cases h)) z) (hAne (.q 1 k) rfl (by intro _ h; cases h)) y
        · exact p1AVal_mul_zero_both R f _ _ (fun z ↦ p1AVal_mul_zero_both R f _ _
            (fun w ↦ p1AVal_mul_zero_both R f _ _ (fun t ↦ p1AVal_mul_zero_both R f _ _
              (hAne .h1 rfl (by intro _ h; cases h)) (hAne (.kron 1 true) rfl (by intro _ h; cases h)) t)
              (hAne (.abv 1 1) rfl (by intro _ h; cases h)) w)
            (hAne .g rfl (by intro _ h; cases h)) z) (hAne (.q 1 k) rfl (by intro _ h; cases h)) y
        · exact p1AVal_mul_zero_both R f _ _ (fun z ↦ p1AVal_mul_zero_both R f _ _
            (hAne (.mn 1) rfl (by intro _ h; cases h)) (hAne .g rfl (by intro _ h; cases h)) z)
            (hAne (.q 1 k) rfl (by intro _ h; cases h)) y
      rw [p1AVal_add_path, p1AVal_add_path, p1AVal_sub_path, hpb _ (Or.inl rfl), hpb _ (Or.inr (Or.inl rfl)),
        hpb _ (Or.inr (Or.inr rfl)), sub_zero, add_zero, add_zero]
      rw [p1AVal_mul_left_zero R f (aiota1 R) _ (hAne .iota1 rfl (by intro _ h; cases h)), act_pAC]
      have hi1 := (graphRaw_iota1_pa_on_pSrcVec1 R 1 (Or.inr rfl)).1
      change (((-1 : ℤˣ) • p1AVal f _ ((graphRaw R 1).labelEnd .iota1 (pSrcVec1 R 1 ⟨0, by decide⟩))) 6).1 u = _
      rw [hi1]
      have hterm : ∀ k : Fin 3, p1AVal f (ab R k * at_ R * aq0 R k) (ppSrcVec R 1 0 + oSrcVec R 1 1) =
          if k.1 = 1 then singleV R (graphRaw R j) 6 (q0.1 ⟨rfl⟩ 1, 0) else 0 := fun k ↦ by
        rw [p1AVal_mul_left_zero R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _
          (hAne (.abv 1 k) rfl (by intro _ h; cases h)) (hAne .t rfl (by intro _ h; cases h)) y)]
        rw [act_mulC, act_pAC, act_pAC, map_add, (graphRaw_ab_on_vecs R 1).1 k, add_zero,
          (graphRaw_ab_on_vecs R 1).2.2.2.1 k]
        by_cases hk : k.1 = 1
        · have hk1 : k = 1 := Fin.ext hk; subst hk1
          rw [if_tC (by decide), if_tC (by decide)]
          have ht : (graphRaw R 1).labelEnd .t (eVec R 1) = hVec R 1 := graphRaw_t_eVec R 1
          rw [ht]; exact p1AVal_gCoreP_q0_eval R q0 1
        · rw [if_fC hk, if_fC hk, map_zero, map_zero]
      rw [show (ppSrcVec R 1 ⟨0, by decide⟩ : (graphRaw R 1).Carrier) = ppSrcVec R 1 0 from rfl,
          show (oSrcVec R 1 ⟨1, by decide⟩ : (graphRaw R 1).Carrier) = oSrcVec R 1 1 from rfl,
          p1AVal_add_path, p1AVal_add_path, hterm 0, hterm 1, hterm 2]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte,
        show (0 : ℕ) ≠ 1 by decide, show (2 : ℕ) ≠ 1 by decide, zero_add, add_zero, Units.neg_smul, one_smul,
        Pi.neg_apply, Prod.fst_neg]
      rw [singleV_apply_self]
    by_cases hj : j ≤ 2
    · rw [gCorePTwist, fSDR_p_δ_le1_le2 R (Or.inr rfl) hj, restToP1Var_gCorePRest]; dsimp only
      have h6z : (if h : 2 * j ≤ d.1 then (p1AVal (p1VarD f) (ar6 R ⟨d.1 - 2 * j, by omega⟩) (pSrcVec1 R 1 ⟨0, by decide⟩) 5).1 0 else 0) = 0 := by
        by_cases h6 : 2 * j ≤ d.1
        · rw [dif_tC h6, hrel6_0]; rfl
        · rw [dif_fC h6]
      rw [h6z, add_zero]
      by_cases h : d.1 < j + 3
      · rw [dif_tC h, dif_tC h]; exact h71 ⟨d.1, h⟩
      · rw [dif_fC h, dif_fC h]
    · obtain ⟨n, rfl⟩ : ∃ n, j = n + 3 := ⟨j - 3, by omega⟩
      rw [gCorePTwist, fSDR_p_δ_le1_ge3 R (Or.inr rfl), restToP1Var_gCorePRest]; dsimp only
      by_cases h1 : d.1 < n + 6
      · rw [dif_tC h1, dif_tC h1]; exact h71 ⟨d.1, h1⟩
      · rw [dif_fC h1, dif_fC h1]
        by_cases h2 : d.1 < 2 * n + 6
        · rw [dif_tC h2, hiota_0 .iota1 rfl (Or.inl rfl)]; rfl
        · rw [dif_fC h2, hrel6_0]; rfl
  · -- i = 2
    have h7S : ∀ (isX : Bool) (u : Fin (j + 4)),
        (p1AVal (p1VarD f) (pA R (.rel7S isX) rfl) (pSrcVec0 R 2 0) 7).1 u =
          if isX then 0 else if h : u.1 < j + 3 then q0.1 ⟨rfl⟩ 2 ⟨u.1, h⟩ else 0 := fun isX u ↦ by
      rw [p1AVal_d_pA R f (.rel7S isX) rfl (pSrcVec0_mem_deg1C R 0 0), hV]
      simp only [LinearMap.zero_apply, map_zero, sub_self, zero_add, gradedSign_smul_eq,
        Int.negOnePow_one, Units.neg_smul, one_smul, neg_neg]
      have hops := graphRaw_src0_ops R 0 0
      dsimp only at hops
      have hspb : ∀ (p : pathAlgebra R (P1V false)), (p = spb0 R ∨ p = spb1 R ∨ p = spb2 R ∨ p = pb0 R ∨ p = pb1 R) →
          ∀ y, p1AVal f p y = 0 := by
        rintro p (rfl | rfl | rfl | rfl | rfl) y
        · dsimp only [spb0]; rw [p1AVal_add_path,
            p1AVal_mul_zero_both R f _ _ (hAne .h0 rfl (by intro _ h; cases h)) (hAne (.abv 1 0) rfl (by intro _ h; cases h)),
            p1AVal_mul_zero_both R f _ _ (fun z ↦ p1AVal_mul_zero_both R f _ _ (hAne (.kron 0 true) rfl (by intro _ h; cases h)) (hAne .h1 rfl (by intro _ h; cases h)) z) (hAne (.abvR 1 0) rfl (by intro _ h; cases h)), add_zero]
        · dsimp only [spb1]; rw [p1AVal_add_path, p1AVal_neg_path,
            p1AVal_mul_zero_both R f _ _ (hAne .h0 rfl (by intro _ h; cases h)) (hAne (.abv 1 1) rfl (by intro _ h; cases h)),
            p1AVal_mul_zero_both R f _ _ (fun z ↦ p1AVal_mul_zero_both R f _ _ (hAne (.kron 0 true) rfl (by intro _ h; cases h)) (hAne .h1 rfl (by intro _ h; cases h)) z) (hAne (.abvR 1 1) rfl (by intro _ h; cases h)), neg_zero, add_zero]
        · dsimp only [spb2]; rw [p1AVal_add_path, p1AVal_add_path, p1AVal_neg_path,
            p1AVal_mul_zero_both R f _ _ (hAne .h0 rfl (by intro _ h; cases h)) (hAne (.abv 1 2) rfl (by intro _ h; cases h)),
            p1AVal_mul_zero_both R f _ _ (fun z ↦ p1AVal_mul_zero_both R f _ _ (hAne (.kron 0 true) rfl (by intro _ h; cases h)) (hAne .h1 rfl (by intro _ h; cases h)) z) (hAne (.abvR 1 2) rfl (by intro _ h; cases h)),
            p1AVal_mul_zero_both R f _ _ (fun z ↦ p1AVal_mul_zero_both R f _ _ (hAne (.kron 0 false) rfl (by intro _ h; cases h)) (hAne .h1 rfl (by intro _ h; cases h)) z) (hAne (.abvR 1 3) rfl (by intro _ h; cases h)), neg_zero, add_zero, add_zero]
        · exact p1AVal_mul_zero_both R f _ _ (fun z ↦ p1AVal_mul_zero_both R f _ _ (hAne .h1 rfl (by intro _ h; cases h)) (hAne (.kron 1 true) rfl (by intro _ h; cases h)) z) (hAne (.abv 1 0) rfl (by intro _ h; cases h)) y
        · exact p1AVal_mul_zero_both R f _ _ (fun z ↦ p1AVal_mul_zero_both R f _ _ (hAne .h1 rfl (by intro _ h; cases h)) (hAne (.kron 1 true) rfl (by intro _ h; cases h)) z) (hAne (.abv 1 1) rfl (by intro _ h; cases h)) y
      have hdot_on : ∀ (x : (graphRaw R 2).Carrier),
          p1AVal f (dot3 R (ab R) (at_ R) (aq0 R)) x =
            p1AVal f (aq0 R 0) (((graphRaw R 2).action false (ab R 0 * at_ R)).unop x) +
            p1AVal f (aq0 R 1) (((graphRaw R 2).action false (ab R 1 * at_ R)).unop x) +
            p1AVal f (aq0 R 2) (((graphRaw R 2).action false (ab R 2 * at_ R)).unop x) := fun x ↦ by
        dsimp only [dot3]; rw [p1AVal_add_path, p1AVal_add_path]
        congr 1; congr 1
        · exact p1AVal_mul_left_zero R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _ (hAne (.abv 1 0) rfl (by intro _ h; cases h)) (hAne .t rfl (by intro _ h; cases h)) y) x
        · exact p1AVal_mul_left_zero R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _ (hAne (.abv 1 1) rfl (by intro _ h; cases h)) (hAne .t rfl (by intro _ h; cases h)) y) x
        · exact p1AVal_mul_left_zero R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _ (hAne (.abv 1 2) rfl (by intro _ h; cases h)) (hAne .t rfl (by intro _ h; cases h)) y) x
      have hM4 : ∀ (a b c d : pathAlgebra R (P1V false)),
          (∀ y, p1AVal f a y = 0) → (∀ y, p1AVal f b y = 0) →
          (∀ y, p1AVal f c y = 0) → (∀ y, p1AVal f d y = 0) →
          p1AVal f (a * b * c * d) (pSrcVec0 R 2 0) = 0 := fun a b c d ha hb hc hd ↦
        p1AVal_mul_zero_both R f _ d (fun y ↦ p1AVal_mul_zero_both R f _ c (fun z ↦ p1AVal_mul_zero_both R f a b ha hb z) hc y) hd _
      cases isX
      · dsimp only [p1LabelBoundary]
        have h00 : p1AVal f (aiota00 R * tele3 R (ab R) (abR R) (at_ R) (aq0 R) (aq0R R)) (pSrcVec0 R 2 0) = 0 := by
          rw [p1AVal_mul_left_zero R f _ _ (hAne .iota00 rfl (by intro _ h; cases h)), act_pAC, hops.2.2.2.1, map_zero]
        have hRY : p1AVal f (aiotaRY R * dot3 R (ab R) (at_ R) (aq0 R) * xQ R) (pSrcVec0 R 2 0) =
            -((graphRaw R j).labelEnd (.kron 2 true) (singleV R (graphRaw R j) 6 (q0.1 ⟨rfl⟩ 2, 0))) := by
          rw [p1AVal_mul_right_zero R f _ _ (hAne (.kron 2 true) rfl (by intro _ h; cases h)),
            p1AVal_mul_left_zero R f _ _ (hAne .iotaRY rfl (by intro _ h; cases h)),
            act_pAC, act_pAC, hops.2.1, hdot_on]
          have htk : ∀ k : Fin 3, ((graphRaw R 2).action false (ab R k * at_ R)).unop (-(ppSrcVec R 2 0)) =
              if k.1 = 2 then -(hVec R 2) else 0 := fun k ↦ by
            rw [act_mulC, act_pAC, act_pAC, map_neg, (graphRaw_ab_on_vecs R 2).2.2.2.2.1 k]
            split_ifs
            · rw [map_neg, graphRaw_t_eVec]
            · rw [neg_zero, map_zero]
          rw [htk 0, htk 1, htk 2]
          simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (0 : ℕ) ≠ 2 by decide,
            show (1 : ℕ) ≠ 2 by decide, ↓reduceIte, map_zero, zero_add, map_neg]
          rw [show aq0 R 2 = pA R (.q 0 2) rfl from rfl, p1AVal_gCoreP_q0_eval R q0 2]
        simp only [p1AVal_sub_path, p1AVal_add_path, p1AVal_neg_path, h00, hRY,
          hM4 _ _ _ _ (hspb (spb1 R) (by simp)) (hAne .g rfl (by intro _ h; cases h)) (hAne (.q 1 1) rfl (by intro _ h; cases h)) (hAne (.kron 2 false) rfl (by intro _ h; cases h)),
          hM4 _ _ _ _ (hspb (spb0 R) (by simp)) (hAne .g rfl (by intro _ h; cases h)) (hAne (.q 1 0) rfl (by intro _ h; cases h)) (hAne (.kron 2 true) rfl (by intro _ h; cases h)),
          hM4 _ _ _ _ (hAne (.kron 0 false) rfl (by intro _ h; cases h)) (hspb (pb1 R) (by simp)) (hAne .g rfl (by intro _ h; cases h)) (hAne (.qR 1 1) rfl (by intro _ h; cases h)),
          hM4 _ _ _ _ (hAne (.mnR 1 false) rfl (by intro _ h; cases h)) (hAne .g rfl (by intro _ h; cases h)) (hAne (.q 1 1) rfl (by intro _ h; cases h)) (hAne (.kron 2 true) rfl (by intro _ h; cases h)),
          p1AVal_mul_zero_both R f _ _ (hAne .rel7_0 rfl (by intro _ h; cases h)) (hAne (.kron 2 false) rfl (by intro _ h; cases h)),
          p1AVal_mul_zero_both R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _ (hAne (.kron 0 false) rfl (by intro _ h; cases h)) (hAne .rel7_1 rfl (by intro _ h; cases h)) y) (hAne (.kron 2 true) rfl (by intro _ h; cases h)),
          neg_zero, zero_add, add_zero, sub_zero, zero_sub, neg_neg, Bool.false_eq_true, ↓reduceIte,
          Int.negOnePow_one, Units.neg_smul, one_smul, neg_neg]
        simpa using graphRaw_kron2_on_6_evalC R j true (q0.1 ⟨rfl⟩ 2) u
      · dsimp only [p1LabelBoundary]
        have hR0 : p1AVal f (aiotaR0 R * dot3 R (ab R) (at_ R) (aq0 R) * xQ R) (pSrcVec0 R 2 0) = 0 := by
          rw [p1AVal_mul_right_zero R f _ _ (hAne (.kron 2 true) rfl (by intro _ h; cases h)),
            p1AVal_mul_left_zero R f _ _ (hAne .iotaR0 rfl (by intro _ h; cases h)),
            act_pAC, act_pAC]
          have hi : (graphRaw R 2).labelEnd .iotaR0 (pSrcVec0 R 2 0) = oSrcVec R 2 0 := hops.1
          rw [hi, hdot_on]
          have htk : ∀ k : Fin 3, ((graphRaw R 2).action false (ab R k * at_ R)).unop (oSrcVec R 2 0) = 0 := fun k ↦ by
            rw [act_mulC, act_pAC, act_pAC, (graphRaw_ab_on_vecs R 2).2.1 k, map_zero]
          rw [htk 0, htk 1, htk 2, map_zero, map_zero, map_zero, add_zero, add_zero, map_zero]
        have h01 : p1AVal f (aiota01 R * tele3 R (ab R) (abR R) (at_ R) (aq0 R) (aq0R R)) (pSrcVec0 R 2 0) = 0 := by
          rw [p1AVal_mul_left_zero R f _ _ (hAne .iota01 rfl (by intro _ h; cases h)), act_pAC, hops.2.2.2.2.1, map_zero]
        have hRX : p1AVal f (aiotaRX R * dot3 R (ab R) (at_ R) (aq0 R) * yQ R) (pSrcVec0 R 2 0) = 0 := by
          rw [p1AVal_mul_right_zero R f _ _ (hAne (.kron 2 false) rfl (by intro _ h; cases h)),
            p1AVal_mul_left_zero R f _ _ (hAne .iotaRX rfl (by intro _ h; cases h)),
            act_pAC, act_pAC]
          have hi : (graphRaw R 2).labelEnd .iotaRX (pSrcVec0 R 2 0) = 0 := hops.2.2.1
          rw [hi, map_zero, map_zero]
        simp only [p1AVal_sub_path, p1AVal_add_path, p1AVal_neg_path, hR0, h01, hRX,
          p1AVal_mul_zero_both R f _ _ (hAne .rel7_0 rfl (by intro _ h; cases h)) (hAne (.kron 2 true) rfl (by intro _ h; cases h)),
          p1AVal_mul_zero_both R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _ (hAne (.kron 0 true) rfl (by intro _ h; cases h)) (hAne .rel7_1 rfl (by intro _ h; cases h)) y) (hAne (.kron 2 false) rfl (by intro _ h; cases h)),
          hM4 _ _ _ _ (hAne (.kron 0 true) rfl (by intro _ h; cases h)) (hspb (pb0 R) (by simp)) (hAne .g rfl (by intro _ h; cases h)) (hAne (.qR 1 0) rfl (by intro _ h; cases h)),
          hM4 _ _ _ _ (hAne (.mnR 1 true) rfl (by intro _ h; cases h)) (hAne .g rfl (by intro _ h; cases h)) (hAne (.q 1 1) rfl (by intro _ h; cases h)) (hAne (.kron 2 false) rfl (by intro _ h; cases h)),
          hM4 _ _ _ _ (hspb (spb2 R) (by simp)) (hAne .g rfl (by intro _ h; cases h)) (hAne (.q 1 2) rfl (by intro _ h; cases h)) (hAne (.kron 2 false) rfl (by intro _ h; cases h)),
          hM4 _ _ _ _ (hspb (spb1 R) (by simp)) (hAne .g rfl (by intro _ h; cases h)) (hAne (.q 1 1) rfl (by intro _ h; cases h)) (hAne (.kron 2 true) rfl (by intro _ h; cases h))]
        simp
    rw [gCorePTwist, fSDR_p_succ2 R 0 j]
    dsimp only [step2InjProj, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, mul_zero, Nat.zero_le, Nat.sub_zero, Fin.val_cast, true_and,
      show d.1 < 2 * j + 3 + 2 by have := d.2; omega, ↓reduceDIte]
    have hr6S' : ∀ k x, p1AVal (p1VarD (restToP1Var R (0 + 2) j 1 (gCorePRest R (0 + 2) j cp))) (pA R (.rel6S k) rfl) x = 0 :=
      fun k x ↦ by rw [restToP1Var_gCorePRest]; exact hrel6S_0 k x
    have hiR' : ∀ (l : P1Label) (hl0 : l.isPin = false), (l = .iotaR0 ∨ l = .iotaRX ∨ l = .iotaRY) →
        ∀ x, p1AVal (p1VarD (restToP1Var R (0 + 2) j 1 (gCorePRest R (0 + 2) j cp))) (pA R (withPin := false) l hl0) x = 0 :=
      fun l hl0 hl x ↦ by rw [restToP1Var_gCorePRest]; exact hiota_0 l hl0 (Or.inr hl) x
    rw [w0SDR_p_δ_succ2_of_zero R (gCorePRest R (0 + 2) j cp) ⟨d.1, by have := d.2; omega⟩ 0 hr6S' hiR']
    simp only [restToP1Var_gCorePRest]
    have hF : (if h : d.1 < j + 4 then -(p1AVal (p1VarD f) (pA R (.rel7S false) rfl) (pSrcVec0 R 2 0) 7).1 ⟨d.1, h⟩ else 0) =
        if h : d.1 < j + 3 then -(q0.1 ⟨rfl⟩ 2 ⟨d.1, h⟩) else 0 := by
      by_cases hd : d.1 < j + 3
      · rw [dif_tC (by omega : d.1 < j + 4), dif_tC hd, h7S false ⟨d.1, by omega⟩, if_fC Bool.false_ne_true, dif_tC hd]
      · rw [dif_fC hd]; by_cases h4 : d.1 < j + 4
        · rw [dif_tC h4, h7S false ⟨d.1, h4⟩, if_fC Bool.false_ne_true, dif_fC hd, neg_zero]
        · rw [dif_fC h4]
    have hT : (if h : 0 < d.1 ∧ d.1 - 1 < j + 4 then (p1AVal (p1VarD f) (pA R (.rel7S true) rfl) (pSrcVec0 R 2 0) 7).1 ⟨d.1 - 1, h.2⟩ else 0) = 0 := by
      by_cases ht : 0 < d.1 ∧ d.1 - 1 < j + 4
      · rw [dif_tC ht, h7S true ⟨d.1 - 1, ht.2⟩, if_tC rfl]
      · rw [dif_fC ht]
    change _ + _ = if h : d.1 < j + 3 then -(q0.1 ⟨rfl⟩ 2 ⟨d.1, h⟩) else 0
    exact (congrArg₂ (· + ·) hF hT).trans (add_zero _)
  · -- i = m' + 3
    have h7S : ∀ (isX : Bool) (r : Fin (m' + 2)) (u : Fin (j + 4)),
        (p1AVal (p1VarD f) (pA R (.rel7S isX) rfl) (pSrcVec0 R (m' + 3) r) 7).1 u =
          if (if isX then 2 * r.1 + 1 = m' else 2 * r.1 = m') then
            (if h : 0 < u.1 then
              (if isX then -(q0.1 ⟨rfl⟩ 2 ⟨u.1 - 1, by have := u.2; omega⟩)
               else q0.1 ⟨rfl⟩ 2 ⟨u.1 - 1, by have := u.2; omega⟩)
             else 0)
          else 0 := fun isX r u ↦ by
      rw [p1AVal_d_pA R f (.rel7S isX) rfl (pSrcVec0_mem_deg1C R (m' + 1) r), hV]
      simp only [LinearMap.zero_apply, map_zero, sub_self, zero_add, gradedSign_smul_eq,
        Int.negOnePow_one, Units.neg_smul, one_smul, neg_neg]
      have hops := graphRaw_src0_ops R (m' + 1) r
      have htele_on : ∀ (x : (graphRaw R (m' + 3)).Carrier),
          p1AVal f (tele3 R (ab R) (abR R) (at_ R) (aq0 R) (aq0R R)) x =
            -((graphRaw R j).labelEnd (.kron 2 false)
              (p1AVal f (aq0 R 2) (((graphRaw R (m' + 3)).action false (abR R 3 * at_ R)).unop x))) := fun x ↦ by
        dsimp only [tele3]
        have hM4qR : ∀ (k : Fin 3) (m : Fin 2),
            p1AVal f (xR R * ab R k * at_ R * aq0R R m) x = 0 := fun k m ↦
          p1AVal_mul_zero_both R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _
            (fun z ↦ p1AVal_mul_zero_both R f _ _ (hAne (.kron 1 true) rfl (by intro _ h; cases h))
              (hAne (.abv 1 k) rfl (by intro _ h; cases h)) z)
            (hAne .t rfl (by intro _ h; cases h)) y) (hAne (.qR 0 m) rfl (by intro _ h; cases h)) x
        have habR_ne3 : ∀ (k : Fin 4) (hk : k.1 ≠ 3) (m : Fin 3) (q : pathAlgebra R (P1V false)),
            (∀ y, p1AVal f q y = 0) →
            p1AVal f (abR R k * at_ R * aq0 R m * q) x = 0 := fun k hk m q hq ↦ by
          rw [p1AVal_mul_right_zero R f _ _ hq,
            p1AVal_mul_left_zero R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _
              (hAne (.abvR 1 k) rfl (by intro _ h; cases h)) (hAne .t rfl (by intro _ h; cases h)) y)]
          have h0 : ((graphRaw R (m' + 3)).action false (abR R k * at_ R)).unop x = 0 := by
            rw [act_mulC, act_pAC, act_pAC]
            have h1 : (graphRaw R (m' + 3)).labelEnd (.abvR 1 k) x = 0 := by
              funext w; by_cases hw : w = 4
              · subst hw; rw [(graphRaw R (m' + 3)).labelEnd_apply_self]
                simp [P1Label.deg, graphRaw, graphAct10, hk]; funext r; exact r.elim0
              · exact (graphRaw R (m' + 3)).labelEnd_apply_ne hw x
            rw [h1, map_zero]
          rw [h0, map_zero, map_zero]
        rw [p1AVal_sub_path, p1AVal_sub_path, p1AVal_sub_path, p1AVal_add_path, p1AVal_add_path,
          habR_ne3 0 (by decide) 0 (xQ R) (hAne (.kron 2 true) rfl (by intro _ h; cases h)),
          habR_ne3 1 (by decide) 1 (xQ R) (hAne (.kron 2 true) rfl (by intro _ h; cases h)),
          habR_ne3 2 (by decide) 2 (xQ R) (hAne (.kron 2 true) rfl (by intro _ h; cases h)),
          hM4qR 0 0, hM4qR 1 1]
        simp only [zero_sub, add_zero, sub_zero]
        rw [p1AVal_mul_right_zero R f _ _ (hAne (.kron 2 false) rfl (by intro _ h; cases h)),
          p1AVal_mul_left_zero R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _
            (hAne (.abvR 1 3) rfl (by intro _ h; cases h)) (hAne .t rfl (by intro _ h; cases h)) y), act_pAC]
      have hspb : ∀ (p : pathAlgebra R (P1V false)), (p = spb0 R ∨ p = spb1 R ∨ p = spb2 R ∨ p = pb0 R ∨ p = pb1 R) →
          ∀ y, p1AVal f p y = 0 := by
        rintro p (rfl | rfl | rfl | rfl | rfl) y
        · dsimp only [spb0]; rw [p1AVal_add_path,
            p1AVal_mul_zero_both R f _ _ (hAne .h0 rfl (by intro _ h; cases h)) (hAne (.abv 1 0) rfl (by intro _ h; cases h)),
            p1AVal_mul_zero_both R f _ _ (fun z ↦ p1AVal_mul_zero_both R f _ _ (hAne (.kron 0 true) rfl (by intro _ h; cases h)) (hAne .h1 rfl (by intro _ h; cases h)) z) (hAne (.abvR 1 0) rfl (by intro _ h; cases h)), add_zero]
        · dsimp only [spb1]; rw [p1AVal_add_path, p1AVal_neg_path,
            p1AVal_mul_zero_both R f _ _ (hAne .h0 rfl (by intro _ h; cases h)) (hAne (.abv 1 1) rfl (by intro _ h; cases h)),
            p1AVal_mul_zero_both R f _ _ (fun z ↦ p1AVal_mul_zero_both R f _ _ (hAne (.kron 0 true) rfl (by intro _ h; cases h)) (hAne .h1 rfl (by intro _ h; cases h)) z) (hAne (.abvR 1 1) rfl (by intro _ h; cases h)), neg_zero, add_zero]
        · dsimp only [spb2]; rw [p1AVal_add_path, p1AVal_add_path, p1AVal_neg_path,
            p1AVal_mul_zero_both R f _ _ (hAne .h0 rfl (by intro _ h; cases h)) (hAne (.abv 1 2) rfl (by intro _ h; cases h)),
            p1AVal_mul_zero_both R f _ _ (fun z ↦ p1AVal_mul_zero_both R f _ _ (hAne (.kron 0 true) rfl (by intro _ h; cases h)) (hAne .h1 rfl (by intro _ h; cases h)) z) (hAne (.abvR 1 2) rfl (by intro _ h; cases h)),
            p1AVal_mul_zero_both R f _ _ (fun z ↦ p1AVal_mul_zero_both R f _ _ (hAne (.kron 0 false) rfl (by intro _ h; cases h)) (hAne .h1 rfl (by intro _ h; cases h)) z) (hAne (.abvR 1 3) rfl (by intro _ h; cases h)), neg_zero, add_zero, add_zero]
        · exact p1AVal_mul_zero_both R f _ _ (fun z ↦ p1AVal_mul_zero_both R f _ _ (hAne .h1 rfl (by intro _ h; cases h)) (hAne (.kron 1 true) rfl (by intro _ h; cases h)) z) (hAne (.abv 1 0) rfl (by intro _ h; cases h)) y
        · exact p1AVal_mul_zero_both R f _ _ (fun z ↦ p1AVal_mul_zero_both R f _ _ (hAne .h1 rfl (by intro _ h; cases h)) (hAne (.kron 1 true) rfl (by intro _ h; cases h)) z) (hAne (.abv 1 1) rfl (by intro _ h; cases h)) y
      have hM4 : ∀ (a b c d : pathAlgebra R (P1V false)),
          (∀ y, p1AVal f a y = 0) → (∀ y, p1AVal f b y = 0) →
          (∀ y, p1AVal f c y = 0) → (∀ y, p1AVal f d y = 0) →
          p1AVal f (a * b * c * d) (pSrcVec0 R (m' + 3) r) = 0 := fun a b c d ha hb hc hd ↦
        p1AVal_mul_zero_both R f _ d (fun y ↦ p1AVal_mul_zero_both R f _ c (fun z ↦ p1AVal_mul_zero_both R f a b ha hb z) hc y) hd _
      have hdot_zero : ∀ (y : (graphRaw R (m' + 3)).Carrier),
          p1AVal f (dot3 R (ab R) (at_ R) (aq0 R)) y = 0 := fun y ↦ by
        dsimp only [dot3]; rw [p1AVal_add_path, p1AVal_add_path]
        have htk : ∀ k : Fin 3, p1AVal f (ab R k * at_ R * aq0 R k) y = 0 := fun k ↦ by
          rw [p1AVal_mul_left_zero R f _ _ (fun z ↦ p1AVal_mul_zero_both R f _ _
            (hAne (.abv 1 k) rfl (by intro _ h; cases h)) (hAne .t rfl (by intro _ h; cases h)) z)]
          rw [act_mulC, act_pAC, act_pAC]
          have h0 : (graphRaw R (m' + 3)).labelEnd (.abv 1 k) y = 0 := by
            funext w; by_cases hw : w = 4
            · subst hw; rw [(graphRaw R (m' + 3)).labelEnd_apply_self]
              simp [P1Label.deg, graphRaw, graphAct00, graphAct11]
            · exact (graphRaw R (m' + 3)).labelEnd_apply_ne hw y
          rw [h0, map_zero, map_zero]
        rw [htk 0, htk 1, htk 2, add_zero, add_zero]
      cases isX
      · dsimp only [p1LabelBoundary]
        have hRY : p1AVal f (aiotaRY R * dot3 R (ab R) (at_ R) (aq0 R) * xQ R) (pSrcVec0 R (m' + 3) r) = 0 :=
          p1AVal_mul_zero_both R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _ (hAne .iotaRY rfl (by intro _ h; cases h)) hdot_zero y)
            (hAne (.kron 2 true) rfl (by intro _ h; cases h)) _
        simp only [p1AVal_sub_path, p1AVal_add_path, p1AVal_neg_path, hRY,
          hM4 _ _ _ _ (hspb (spb1 R) (by simp)) (hAne .g rfl (by intro _ h; cases h)) (hAne (.q 1 1) rfl (by intro _ h; cases h)) (hAne (.kron 2 false) rfl (by intro _ h; cases h)),
          hM4 _ _ _ _ (hspb (spb0 R) (by simp)) (hAne .g rfl (by intro _ h; cases h)) (hAne (.q 1 0) rfl (by intro _ h; cases h)) (hAne (.kron 2 true) rfl (by intro _ h; cases h)),
          hM4 _ _ _ _ (hAne (.kron 0 false) rfl (by intro _ h; cases h)) (hspb (pb1 R) (by simp)) (hAne .g rfl (by intro _ h; cases h)) (hAne (.qR 1 1) rfl (by intro _ h; cases h)),
          hM4 _ _ _ _ (hAne (.mnR 1 false) rfl (by intro _ h; cases h)) (hAne .g rfl (by intro _ h; cases h)) (hAne (.q 1 1) rfl (by intro _ h; cases h)) (hAne (.kron 2 true) rfl (by intro _ h; cases h)),
          p1AVal_mul_zero_both R f _ _ (hAne .rel7_0 rfl (by intro _ h; cases h)) (hAne (.kron 2 false) rfl (by intro _ h; cases h)),
          p1AVal_mul_zero_both R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _ (hAne (.kron 0 false) rfl (by intro _ h; cases h)) (hAne .rel7_1 rfl (by intro _ h; cases h)) y) (hAne (.kron 2 true) rfl (by intro _ h; cases h))]
        simp only [zero_sub, sub_zero, add_zero, neg_neg, Bool.false_eq_true, ↓reduceIte,
          Int.negOnePow_one, Units.neg_smul, one_smul]
        rw [p1AVal_mul_left_zero R f _ _ (hAne .iota00 rfl (by intro _ h; cases h)),
          act_pAC, hops.2.2.2.1, htele_on]; dsimp only
        by_cases h2r : 2 * r.1 = m'
        · rw [dif_tC (by omega : 2 * r.1 < m' + 1), if_tC h2r, act_mulC, act_pAC, act_pAC,
            (graphRaw_ab_on_vecs R (m' + 3)).2.2.2.2.2 m' 3 ⟨2 * r.1, by omega⟩,
            if_tC ⟨rfl, h2r⟩, map_neg, graphRaw_t_eVec, map_neg, map_neg, neg_neg, p1AVal_gCoreP_q0_eval R q0 2]
          exact graphRaw_kron2_on_6_evalC R j false (q0.1 ⟨rfl⟩ 2) u
        · rw [if_fC h2r]
          have h0 : ((graphRaw R (m' + 3)).action false (abR R 3 * at_ R)).unop
              (if h : 2 * r.1 < m' + 1 then ppTgtVec R (m' + 3) ⟨2 * r.1, h⟩ else 0) = 0 := by
            split_ifs with hlt
            · rw [act_mulC, act_pAC, act_pAC,
                (graphRaw_ab_on_vecs R (m' + 3)).2.2.2.2.2 m' 3 ⟨2 * r.1, hlt⟩,
                if_fC (fun hc ↦ h2r hc.2), map_zero]
            · exact map_zero _
          rw [h0, map_zero, map_zero, neg_zero]; rfl
      · dsimp only [p1LabelBoundary]
        have hR0 : p1AVal f (aiotaR0 R * dot3 R (ab R) (at_ R) (aq0 R) * xQ R) (pSrcVec0 R (m' + 3) r) = 0 :=
          p1AVal_mul_zero_both R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _ (hAne .iotaR0 rfl (by intro _ h; cases h)) hdot_zero y)
            (hAne (.kron 2 true) rfl (by intro _ h; cases h)) _
        have hRX : p1AVal f (aiotaRX R * dot3 R (ab R) (at_ R) (aq0 R) * yQ R) (pSrcVec0 R (m' + 3) r) = 0 :=
          p1AVal_mul_zero_both R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _ (hAne .iotaRX rfl (by intro _ h; cases h)) hdot_zero y)
            (hAne (.kron 2 false) rfl (by intro _ h; cases h)) _
        simp only [p1AVal_sub_path, p1AVal_add_path, p1AVal_neg_path, hR0, hRX,
          p1AVal_mul_zero_both R f _ _ (hAne .rel7_0 rfl (by intro _ h; cases h)) (hAne (.kron 2 true) rfl (by intro _ h; cases h)),
          p1AVal_mul_zero_both R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _ (hAne (.kron 0 true) rfl (by intro _ h; cases h)) (hAne .rel7_1 rfl (by intro _ h; cases h)) y) (hAne (.kron 2 false) rfl (by intro _ h; cases h)),
          hM4 _ _ _ _ (hAne (.kron 0 true) rfl (by intro _ h; cases h)) (hspb (pb0 R) (by simp)) (hAne .g rfl (by intro _ h; cases h)) (hAne (.qR 1 0) rfl (by intro _ h; cases h)),
          hM4 _ _ _ _ (hAne (.mnR 1 true) rfl (by intro _ h; cases h)) (hAne .g rfl (by intro _ h; cases h)) (hAne (.q 1 1) rfl (by intro _ h; cases h)) (hAne (.kron 2 false) rfl (by intro _ h; cases h)),
          hM4 _ _ _ _ (hspb (spb2 R) (by simp)) (hAne .g rfl (by intro _ h; cases h)) (hAne (.q 1 2) rfl (by intro _ h; cases h)) (hAne (.kron 2 false) rfl (by intro _ h; cases h)),
          hM4 _ _ _ _ (hspb (spb1 R) (by simp)) (hAne .g rfl (by intro _ h; cases h)) (hAne (.q 1 1) rfl (by intro _ h; cases h)) (hAne (.kron 2 true) rfl (by intro _ h; cases h)),
          zero_sub, sub_zero, zero_add, add_zero, neg_zero, ↓reduceIte,
          Int.negOnePow_one, Units.neg_smul, one_smul, neg_neg]
        rw [p1AVal_mul_left_zero R f _ _ (hAne .iota01 rfl (by intro _ h; cases h)),
          act_pAC, hops.2.2.2.2.1, htele_on]; dsimp only
        by_cases h2r : 2 * r.1 + 1 = m'
        · rw [dif_tC (by omega : 2 * r.1 + 1 < m' + 1), if_tC h2r, act_mulC, act_pAC, act_pAC,
            (graphRaw_ab_on_vecs R (m' + 3)).2.2.2.2.2 m' 3 ⟨2 * r.1 + 1, by omega⟩,
            if_tC ⟨rfl, h2r⟩, map_neg, graphRaw_t_eVec, map_neg, map_neg, neg_neg, p1AVal_gCoreP_q0_eval R q0 2, Pi.neg_apply, Prod.fst_neg, Pi.neg_apply]
          rw [graphRaw_kron2_on_6_evalC R j false (q0.1 ⟨rfl⟩ 2) u]
          simp only [Bool.false_eq_true, ↓reduceIte]
          split_ifs <;> first | omega | simp | contradiction
        · rw [if_fC h2r]
          have h0 : ((graphRaw R (m' + 3)).action false (abR R 3 * at_ R)).unop
              (if h : 2 * r.1 + 1 < m' + 1 then ppTgtVec R (m' + 3) ⟨2 * r.1 + 1, h⟩ else 0) = 0 := by
            split_ifs with hlt
            · rw [act_mulC, act_pAC, act_pAC,
                (graphRaw_ab_on_vecs R (m' + 3)).2.2.2.2.2 m' 3 ⟨2 * r.1 + 1, hlt⟩,
                if_fC (fun hc ↦ h2r hc.2), map_zero]
            · exact map_zero _
          rw [h0, map_zero, map_zero, neg_zero, neg_zero]; rfl
    have hw0 : ∀ (t : Fin (2 * j + 5)) (r : Fin (m' + 2)),
        (w0SDR R (m' + 3) j).p 2 ((layerFSplitEquiv R (m' + 3) j 2 ((splitRest R (m' + 3) j).δ 1 (gCorePRest R (m' + 3) j cp))).2.1) ⟨rfl⟩ t r =
          (if 2 * r.1 = m' then
            if h : 0 < t.1 ∧ t.1 - 1 < j + 3 then -(q0.1 ⟨rfl⟩ 2 ⟨t.1 - 1, h.2⟩) else 0
           else 0) +
          (if 2 * r.1 + 1 = m' then
            if h : 1 < t.1 ∧ t.1 - 2 < j + 3 then -(q0.1 ⟨rfl⟩ 2 ⟨t.1 - 2, h.2⟩) else 0
           else 0) := fun t r ↦ by
      have hr6S' : ∀ k x, p1AVal (p1VarD (restToP1Var R (m' + 1 + 2) j 1 (gCorePRest R (m' + 1 + 2) j cp))) (pA R (.rel6S k) rfl) x = 0 :=
        fun k x ↦ by rw [restToP1Var_gCorePRest]; exact hrel6S_0 k x
      have hiR' : ∀ (l : P1Label) (hl0 : l.isPin = false), (l = .iotaR0 ∨ l = .iotaRX ∨ l = .iotaRY) →
          ∀ x, p1AVal (p1VarD (restToP1Var R (m' + 1 + 2) j 1 (gCorePRest R (m' + 1 + 2) j cp))) (pA R (withPin := false) l hl0) x = 0 :=
        fun l hl0 hl x ↦ by rw [restToP1Var_gCorePRest]; exact hiota_0 l hl0 (Or.inr hl) x
      rw [w0SDR_p_δ_succ2_of_zero R (gCorePRest R (m' + 1 + 2) j cp) t r hr6S' hiR']
      simp only [restToP1Var_gCorePRest]
      congr 1
      · by_cases h2r : 2 * r.1 = m'
        · rw [if_tC h2r]
          by_cases ht : 0 < t.1 ∧ t.1 - 1 < j + 3
          · rw [dif_tC (by omega : t.1 < j + 4), dif_tC ht]
            change -(p1AVal (p1VarD f) (pA R (.rel7S false) rfl) (pSrcVec0 R (m' + 3) r) 7).1 ⟨t.1, _⟩ = _
            rw [h7S false r ⟨t.1, by omega⟩]; simp only [Bool.false_eq_true, ↓reduceIte]
            rw [if_tC h2r, dif_tC ht.1]
          · rw [dif_fC ht]
            by_cases h4 : t.1 < j + 4
            · rw [dif_tC h4]
              change -(p1AVal (p1VarD f) (pA R (.rel7S false) rfl) (pSrcVec0 R (m' + 3) r) 7).1 ⟨t.1, _⟩ = 0
              rw [h7S false r ⟨t.1, h4⟩]; simp only [Bool.false_eq_true, ↓reduceIte]
              rw [if_tC h2r, dif_fC (by omega), neg_zero]
            · rw [dif_fC h4]
        · rw [if_fC h2r]
          by_cases h4 : t.1 < j + 4
          · rw [dif_tC h4]
            change -(p1AVal (p1VarD f) (pA R (.rel7S false) rfl) (pSrcVec0 R (m' + 3) r) 7).1 ⟨t.1, _⟩ = 0
            rw [h7S false r ⟨t.1, h4⟩]; simp only [Bool.false_eq_true, ↓reduceIte]
            rw [if_fC h2r, neg_zero]
          · rw [dif_fC h4]
      · by_cases h2r : 2 * r.1 + 1 = m'
        · rw [if_tC h2r]
          by_cases ht : 1 < t.1 ∧ t.1 - 2 < j + 3
          · rw [dif_tC (by omega : 0 < t.1 ∧ t.1 - 1 < j + 4), dif_tC ht]
            change (p1AVal (p1VarD f) (pA R (.rel7S true) rfl) (pSrcVec0 R (m' + 3) r) 7).1 ⟨t.1 - 1, _⟩ = _
            rw [h7S true r ⟨t.1 - 1, by omega⟩]; simp only [↓reduceIte]
            rw [if_tC h2r, dif_tC (by omega)]
            exact congrArg (fun x ↦ -(q0.1 ⟨rfl⟩ 2 x)) (Fin.ext (by dsimp only; omega))
          · rw [dif_fC ht]
            by_cases h4 : 0 < t.1 ∧ t.1 - 1 < j + 4
            · rw [dif_tC h4]
              change (p1AVal (p1VarD f) (pA R (.rel7S true) rfl) (pSrcVec0 R (m' + 3) r) 7).1 ⟨t.1 - 1, _⟩ = 0
              rw [h7S true r ⟨t.1 - 1, h4.2⟩]; simp only [↓reduceIte]
              rw [if_tC h2r, dif_fC (by omega)]
            · rw [dif_fC h4]
        · rw [if_fC h2r]
          by_cases h4 : 0 < t.1 ∧ t.1 - 1 < j + 4
          · rw [dif_tC h4]
            change (p1AVal (p1VarD f) (pA R (.rel7S true) rfl) (pSrcVec0 R (m' + 3) r) 7).1 ⟨t.1 - 1, _⟩ = 0
            rw [h7S true r ⟨t.1 - 1, h4.2⟩]; simp only [↓reduceIte]
            rw [if_fC h2r]
          · rw [dif_fC h4]
    rw [gCorePTwist, fSDR_p_succ2 R (m' + 1) j]
    dsimp only [step2InjProj, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [Fin.val_cast]
    let r0 : Fin (m' + 2) := ⟨m' / 2, by omega⟩
    rw [Finset.sum_eq_single r0]
    · by_cases hmod : m' % 2 = 0
      · have h2e : 2 * r0.1 = m' := by dsimp [r0]; omega
        have h2o : ¬ (2 * r0.1 + 1 = m') := by omega
        by_cases hd : m' + 1 ≤ d.1 ∧ d.1 - (m' + 1) < j + 3
        · rw [dif_tC hd, dif_tC (by omega : 2 * r0.1 ≤ d.1 ∧ d.1 - 2 * r0.1 < 2 * j + 3 + 2), hw0]
          rw [if_tC h2e, if_fC h2o, add_zero, dif_tC (by dsimp only; omega)]
          exact congrArg (fun x ↦ -(q0.1 ⟨rfl⟩ 2 x)) (Fin.ext (by dsimp only; omega))
        · rw [dif_fC hd]
          by_cases hrg : 2 * r0.1 ≤ d.1 ∧ d.1 - 2 * r0.1 < 2 * j + 3 + 2
          · rw [dif_tC hrg, hw0, if_tC h2e, if_fC h2o, add_zero, dif_fC (by dsimp only; omega)]
          · rw [dif_fC hrg]
      · have h2o : 2 * r0.1 + 1 = m' := by dsimp [r0]; omega
        have h2e : ¬ (2 * r0.1 = m') := by omega
        by_cases hd : m' + 1 ≤ d.1 ∧ d.1 - (m' + 1) < j + 3
        · rw [dif_tC hd, dif_tC (by omega : 2 * r0.1 ≤ d.1 ∧ d.1 - 2 * r0.1 < 2 * j + 3 + 2), hw0]
          rw [if_fC h2e, if_tC h2o, zero_add, dif_tC (by dsimp only; omega)]
          exact congrArg (fun x ↦ -(q0.1 ⟨rfl⟩ 2 x)) (Fin.ext (by dsimp only; omega))
        · rw [dif_fC hd]
          by_cases hrg : 2 * r0.1 ≤ d.1 ∧ d.1 - 2 * r0.1 < 2 * j + 3 + 2
          · rw [dif_tC hrg, hw0, if_fC h2e, if_tC h2o, zero_add, dif_fC (by dsimp only; omega)]
          · rw [dif_fC hrg]
    · intro r _ hr
      by_cases hrg : 2 * r.1 ≤ d.1 ∧ d.1 - 2 * r.1 < 2 * j + 3 + 2
      · rw [dif_tC hrg, hw0]
        have hne1 : ¬ (2 * r.1 = m') := fun h ↦ hr (Fin.ext (by dsimp [r0]; omega))
        have hne2 : ¬ (2 * r.1 + 1 = m') := fun h ↦ hr (Fin.ext (by dsimp [r0]; omega))
        rw [if_fC hne1, if_fC hne2, add_zero]
      · rw [dif_fC hrg]
    · intro ha; exact absurd (Finset.mem_univ r0) ha

/-- Exact Layer-F twist of `gCoreP_q0 R i j c0`: equals `-z^i c0(z)` for all `i, j`! -/
lemma twist_F_q0 (i j : ℕ) (c0 : Fin (j + 1) → R) (d : Fin (2 * (i + j) + 1)) :
    gCorePTwist R i j (gCoreP_q0 R i j c0) d =
      if h : i ≤ d.1 ∧ d.1 - i < j + 1 then -(c0 ⟨d.1 - i, h.2⟩) else 0 := by
  let q0 := ((gQ01SDR R i j).i 1 (fun _ ↦ (c0, 0))).1
  have hq1_zero : ((gQ01SDR R i j).i 1 (fun _ ↦ (c0, 0))).2 = 0 := by
    refine Prod.ext (funext fun h ↦ funext fun k ↦ funext fun v ↦ ?_) (funext fun h ↦ by have := h.down; omega)
    change diagSurjIncl R R 2 (j + 3) (fun _ ↦ (0 : R)) k v = 0
    exact congrFun (congrFun (map_zero (diagSurjIncl R R 2 (j + 3))) k) v
  have hcp : gCoreP_q0 R i j c0 = (0, (0, (((q0, 0), 0), 0))) := by
    dsimp only [gCoreP_q0, q0]; rw [← hq1_zero]
  have hq0_eval : ∀ (k : Fin 3) (v : Fin (j + 3)),
      q0.1 ⟨rfl⟩ k v = if h : k.1 ≤ v.1 ∧ v.1 < k.1 + (j + 1) then c0 ⟨v.1 - k.1, by omega⟩ else 0 := fun k v ↦ rfl
  rw [hcp, gCorePTwist_pure_q0]
  rcases i with _ | _ | _ | m'
  · dsimp only; by_cases h : 0 ≤ d.1 ∧ d.1 - 0 < j + 1
    · rw [dif_tC h, dif_tC (by omega : d.1 < j + 3), hq0_eval 0 ⟨d.1, by omega⟩, dif_tC (by simp; omega)]
      exact congrArg (fun x ↦ -(c0 x)) (Fin.ext (by simp))
    · rw [dif_fC h]; by_cases h3 : d.1 < j + 3
      · rw [dif_tC h3, hq0_eval 0 ⟨d.1, h3⟩, dif_fC (by simp; omega), neg_zero]
      · rw [dif_fC h3]
  · dsimp only; by_cases h : 1 ≤ d.1 ∧ d.1 - 1 < j + 1
    · rw [dif_tC h, dif_tC (by omega : d.1 < j + 3), hq0_eval 1 ⟨d.1, by omega⟩, dif_tC (by simp; omega)]
      exact congrArg (fun x ↦ -(c0 x)) (Fin.ext (by simp))
    · rw [dif_fC h]; by_cases h3 : d.1 < j + 3
      · rw [dif_tC h3, hq0_eval 1 ⟨d.1, h3⟩, dif_fC (by simp; omega), neg_zero]
      · rw [dif_fC h3]
  · dsimp only; by_cases h : 2 ≤ d.1 ∧ d.1 - 2 < j + 1
    · rw [dif_tC h, dif_tC (by omega : d.1 < j + 3), hq0_eval 2 ⟨d.1, by omega⟩, dif_tC (by simp; omega)]
      exact congrArg (fun x ↦ -(c0 x)) (Fin.ext (by simp))
    · rw [dif_fC h]; by_cases h3 : d.1 < j + 3
      · rw [dif_tC h3, hq0_eval 2 ⟨d.1, h3⟩, dif_fC (by simp; omega), neg_zero]
      · rw [dif_fC h3]
  · dsimp only; by_cases h : m' + 3 ≤ d.1 ∧ d.1 - (m' + 3) < j + 1
    · rw [dif_tC h, dif_tC (by omega : m' + 1 ≤ d.1 ∧ d.1 - (m' + 1) < j + 3),
        hq0_eval 2 ⟨d.1 - (m' + 1), by omega⟩, dif_tC (by dsimp only; omega)]
      exact congrArg (fun x ↦ -(c0 x)) (Fin.ext (by dsimp only; omega))
    · rw [dif_fC h]
      by_cases h3 : m' + 1 ≤ d.1 ∧ d.1 - (m' + 1) < j + 3
      · rw [dif_tC h3, hq0_eval 2 ⟨d.1 - (m' + 1), h3.2⟩, dif_fC (by dsimp only; omega), neg_zero]
      · rw [dif_fC h3]

/-! ### 2.2 `twist_F_q1`: Layer-F twist of pure `q1` (`= -z^{2i} c1(z)`) -/

/-- Exact Layer-F twist of `gCoreP_q1 R i j c1`: equals `-z^{2i} c1(z)` for all `i, j`! -/
lemma twist_F_q1 (i j : ℕ) (c1 : Fin (j + 1) → R) (d : Fin (2 * (i + j) + 1)) :
    gCorePTwist R i j (gCoreP_q1 R i j c1) d =
      if h : 2 * i ≤ d.1 ∧ d.1 - 2 * i < j + 1 then -(c1 ⟨d.1 - 2 * i, h.2⟩) else 0 := by
  let q1 := ((gQ01SDR R i j).i 1 (fun _ ↦ (0, c1))).2
  have hq0_zero : ((gQ01SDR R i j).i 1 (fun _ ↦ (0, c1))).1 = 0 := by
    refine Prod.ext (funext fun h ↦ funext fun k ↦ funext fun v ↦ ?_) (funext fun h ↦ by have := h.down; omega)
    change diagSurjIncl R R 2 (j + 3) (fun _ ↦ (0 : R)) k v = 0
    exact congrFun (congrFun (map_zero (diagSurjIncl R R 2 (j + 3))) k) v
  have hcp_eq : gCoreP_q1 R i j c1 = (0, (0, (((0, q1), 0), 0))) := by
    dsimp only [gCoreP_q1, q1]; rw [← hq0_zero]
  rw [hcp_eq]
  let cp : GCorePX R i j 1 := (0, (0, (((0, q1), 0), 0)))
  let f : P1Var0 R i j 1 := gBlocksToP1Var R i j 1 ((0, 0), (0, cp))
  have hq1_eval : ∀ (k : Fin 3) (v : Fin (j + 3)),
      q1.1 ⟨rfl⟩ k v = if h : k.1 ≤ v.1 ∧ v.1 < k.1 + (j + 1) then c1 ⟨v.1 - k.1, by omega⟩ else 0 := fun k v ↦ rfl
  have hV : p1VVal f = 0 := p1VVal_gCoreP_zero R cp rfl rfl rfl rfl
  have hq12 : cp.2.2.1.1.2.2 = 0 := funext fun h ↦ by have := h.down; omega
  have hAne : ∀ (l : P1Label) (hl0 : l.isPin = false), (∀ k, l ≠ .q 1 k) →
      ∀ x, p1AVal f (pA R (withPin := false) l hl0) x = 0 := fun l hl0 hq x ↦
    p1AVal_gCoreP_zero_of_label R cp l hl0
      ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl,
       fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
       fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun k h ↦ absurd h (hq k), fun _ _ ↦ hq12, fun _ ↦ rfl⟩ x
  have ⟨hrel6_0, hiota_0, hrel6S_0⟩ := p1AVal_d_rel6_rel6S_iota_zero R f hV fun l hl0 hl ↦
    hAne l hl0 fun k hk ↦ by subst hk; rcases hl with ⟨_, h⟩ | h | h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | h | h | ⟨_, h⟩ | h | ⟨_, h⟩ | h | h | h | h | h | h | ⟨_, h⟩ <;> cases h
  have hdot_0 : ∀ y, p1AVal f (dot3 R (ab R) (at_ R) (aq0 R)) y = 0 := fun y ↦
    p1AVal_dot3_zeroC R f (ab R) (at_ R) (aq0 R)
      (fun k z ↦ hAne (.abv 1 k) rfl (by intro _ h; cases h) z)
      (hAne .t rfl (by intro _ h; cases h))
      (fun k z ↦ hAne (.q 0 k) rfl (by intro _ h; cases h) z) y
  have htele_0 : ∀ y, p1AVal f (tele3 R (ab R) (abR R) (at_ R) (aq0 R) (aq0R R)) y = 0 := fun y ↦
    p1AVal_tele3_zeroC R f (ab R) (abR R) (at_ R) (aq0 R) (aq0R R)
      (hAne (.kron 1 true) rfl (by intro _ h; cases h))
      (hAne (.kron 2 true) rfl (by intro _ h; cases h))
      (hAne (.kron 2 false) rfl (by intro _ h; cases h))
      (fun k z ↦ hAne (.abv 1 k) rfl (by intro _ h; cases h) z)
      (fun k z ↦ hAne (.abvR 1 k) rfl (by intro _ h; cases h) z)
      (hAne .t rfl (by intro _ h; cases h))
      (fun k z ↦ hAne (.q 0 k) rfl (by intro _ h; cases h) z)
      (fun k z ↦ hAne (.qR 0 k) rfl (by intro _ h; cases h) z) y
  have hspb_0 : ∀ (p : pathAlgebra R (P1V false)), (p = spb0 R ∨ p = spb1 R ∨ p = spb2 R ∨ p = pb0 R ∨ p = pb1 R) →
      ∀ y, p1AVal f p y = 0 := by
    rintro p (rfl | rfl | rfl | rfl | rfl) y
    · dsimp only [spb0]; rw [p1AVal_add_path,
        p1AVal_mul_zero_both R f _ _ (hAne .h0 rfl (by intro _ h; cases h)) (hAne (.abv 1 0) rfl (by intro _ h; cases h)),
        p1AVal_mul_zero_both R f _ _ (fun z ↦ p1AVal_mul_zero_both R f _ _ (hAne (.kron 0 true) rfl (by intro _ h; cases h)) (hAne .h1 rfl (by intro _ h; cases h)) z) (hAne (.abvR 1 0) rfl (by intro _ h; cases h)), add_zero]
    · dsimp only [spb1]; rw [p1AVal_add_path, p1AVal_neg_path,
        p1AVal_mul_zero_both R f _ _ (hAne .h0 rfl (by intro _ h; cases h)) (hAne (.abv 1 1) rfl (by intro _ h; cases h)),
        p1AVal_mul_zero_both R f _ _ (fun z ↦ p1AVal_mul_zero_both R f _ _ (hAne (.kron 0 true) rfl (by intro _ h; cases h)) (hAne .h1 rfl (by intro _ h; cases h)) z) (hAne (.abvR 1 1) rfl (by intro _ h; cases h)), neg_zero, add_zero]
    · dsimp only [spb2]; rw [p1AVal_add_path, p1AVal_add_path, p1AVal_neg_path,
        p1AVal_mul_zero_both R f _ _ (hAne .h0 rfl (by intro _ h; cases h)) (hAne (.abv 1 2) rfl (by intro _ h; cases h)),
        p1AVal_mul_zero_both R f _ _ (fun z ↦ p1AVal_mul_zero_both R f _ _ (hAne (.kron 0 true) rfl (by intro _ h; cases h)) (hAne .h1 rfl (by intro _ h; cases h)) z) (hAne (.abvR 1 2) rfl (by intro _ h; cases h)),
        p1AVal_mul_zero_both R f _ _ (fun z ↦ p1AVal_mul_zero_both R f _ _ (hAne (.kron 0 false) rfl (by intro _ h; cases h)) (hAne .h1 rfl (by intro _ h; cases h)) z) (hAne (.abvR 1 3) rfl (by intro _ h; cases h)), neg_zero, add_zero, add_zero]
    · exact p1AVal_mul_zero_both R f _ _ (fun z ↦ p1AVal_mul_zero_both R f _ _ (hAne .h1 rfl (by intro _ h; cases h)) (hAne (.kron 1 true) rfl (by intro _ h; cases h)) z) (hAne (.abv 1 0) rfl (by intro _ h; cases h)) y
    · exact p1AVal_mul_zero_both R f _ _ (fun z ↦ p1AVal_mul_zero_both R f _ _ (hAne .h1 rfl (by intro _ h; cases h)) (hAne (.kron 1 true) rfl (by intro _ h; cases h)) z) (hAne (.abv 1 1) rfl (by intro _ h; cases h)) y
  rcases i with _ | _ | m
  · -- i = 0
    have h71 : ∀ u : Fin (j + 3), (p1AVal (p1VarD f) (ar7_1 R) (pSrcVec1 R 0 0) 6).1 u = -(q1.1 ⟨rfl⟩ 0 u) := fun u ↦ by
      rw [p1AVal_d_pA R f .rel7_1 rfl (pSrcVec1_mem_deg0C R 0 (by decide) 0), hV]
      simp only [LinearMap.zero_apply, map_zero, sub_self, zero_add, gradedSign_smul_eq,
        Int.negOnePow_one, Int.negOnePow_zero, one_smul]
      change (((-1 : ℤˣ) • p1AVal f (p1LabelBoundary R .rel7_1) (pSrcVec1 R 0 0)) 6).1 u = _
      dsimp only [p1LabelBoundary]
      rw [p1AVal_add_path, p1AVal_add_path, p1AVal_sub_path,
        p1AVal_mul_zero_both R f _ _ (hAne .iota1 rfl (by intro _ h; cases h)) hdot_0, zero_add]
      have hterm : ∀ (p : pathAlgebra R (P1V false)) (hp : ∀ y, p1AVal f p y = 0) (k : Fin 3),
          p1AVal f (p * ag R * aq1 R k) (pSrcVec1 R 0 0) =
            p1AVal f (aq1 R k) (((graphRaw R 0).action false (p * ag R)).unop (pSrcVec1 R 0 0)) := fun p hp k ↦
        p1AVal_mul_left_zero R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _ hp (hAne .g rfl (by intro _ h; cases h)) y) _
      rw [hterm (pb0 R) (hspb_0 _ (by simp)) 0, hterm (aN R) (hAne (.mn 1) rfl (by intro _ h; cases h)) 1,
        hterm (pb1 R) (hspb_0 _ (by simp)) 2]
      have hpa := (graphRaw_iota1_pa_on_pSrcVec1 R 0 (Or.inl rfl)).2
      have h0 : ((graphRaw R 0).action false (pb0 R * ag R)).unop (pSrcVec1 R 0 0) = hVec R 0 := by
        dsimp only [pb0]; rw [act_mulC, act_mulC]
        change ((graphRaw R 0).action false (ag R)).unop (((graphRaw R 0).action false (ab R 0)).unop
          (((graphRaw R 0).action false (ah1 R * xR R)).unop (pSrcVec1 R 0 ⟨0, by decide⟩))) = _
        rw [hpa, act_pAC, act_pAC,
          show (ppSrcVec R 0 ⟨0, by decide⟩ : (graphRaw R 0).Carrier) = ppSrcVec R 0 0 from rfl,
          (graphRaw_ab_on_vecs R 0).2.2.1 0, if_tC (by decide), graphRaw_g_eVec]
      have h1 : ((graphRaw R 0).action false (aN R * ag R)).unop (pSrcVec1 R 0 0) = 0 := by
        rw [act_mulC, act_pAC, act_pAC]
        have hN : (graphRaw R 0).labelEnd (.mn 1) (pSrcVec1 R 0 0) = 0 := by
          funext w; by_cases hw : w = 4
          · subst hw; rw [(graphRaw R 0).labelEnd_apply_self]; simp [P1Label.deg, graphRaw, graphAct00, graphAct11]
          · exact (graphRaw R 0).labelEnd_apply_ne hw _
        rw [hN, map_zero]
      have h2 : ((graphRaw R 0).action false (pb1 R * ag R)).unop (pSrcVec1 R 0 0) = 0 := by
        dsimp only [pb1]; rw [act_mulC, act_mulC]
        change ((graphRaw R 0).action false (ag R)).unop (((graphRaw R 0).action false (ab R 1)).unop
          (((graphRaw R 0).action false (ah1 R * xR R)).unop (pSrcVec1 R 0 ⟨0, by decide⟩))) = _
        rw [hpa, act_pAC, act_pAC,
          show (ppSrcVec R 0 ⟨0, by decide⟩ : (graphRaw R 0).Carrier) = ppSrcVec R 0 0 from rfl,
          (graphRaw_ab_on_vecs R 0).2.2.1 1, if_fC (by decide), map_zero]
      rw [h0, h1, h2, map_zero, map_zero, sub_zero, add_zero, p1AVal_gCoreP_q1_eval R q1 0]
      simp only [Units.neg_smul, one_smul, Pi.neg_apply, Prod.fst_neg]; rw [singleV_apply_self]
    have hf0 := fSDR_p_δ_le1_of_zero R (Or.inl rfl) (gCorePRest R 0 j cp) d
      (fun k x ↦ by rw [restToP1Var_gCorePRest]; exact hrel6_0 k x)
      (fun x ↦ by rw [restToP1Var_gCorePRest]; exact hiota_0 .iota1 rfl (Or.inl rfl) x)
    rw [gCorePTwist, hf0]
    simp only [restToP1Var_gCorePRest]
    by_cases h : 2 * 0 ≤ d.1 ∧ d.1 - 2 * 0 < j + 1
    · rw [dif_tC h, dif_tC (by omega : d.1 < j + 3)]
      exact (h71 ⟨d.1, by omega⟩).trans (by rw [hq1_eval, dif_tC (by simp; omega)]; exact congrArg (fun x ↦ -(c1 x)) (Fin.ext (by simp)))
    · rw [dif_fC h]; by_cases h3 : d.1 < j + 3
      · rw [dif_tC h3]; exact (h71 ⟨d.1, h3⟩).trans (by rw [hq1_eval, dif_fC (by simp; omega), neg_zero])
      · rw [dif_fC h3]
  · -- i = 1
    have h71 : ∀ u : Fin (j + 3), (p1AVal (p1VarD f) (ar7_1 R) (pSrcVec1 R 1 0) 6).1 u = -(q1.1 ⟨rfl⟩ 2 u) := fun u ↦ by
      rw [p1AVal_d_pA R f .rel7_1 rfl (pSrcVec1_mem_deg0C R 1 (by decide) 0), hV]
      simp only [LinearMap.zero_apply, map_zero, sub_self, zero_add, gradedSign_smul_eq,
        Int.negOnePow_one, Int.negOnePow_zero, one_smul]
      change (((-1 : ℤˣ) • p1AVal f (p1LabelBoundary R .rel7_1) (pSrcVec1 R 1 0)) 6).1 u = _
      dsimp only [p1LabelBoundary]
      rw [p1AVal_add_path, p1AVal_add_path, p1AVal_sub_path,
        p1AVal_mul_zero_both R f _ _ (hAne .iota1 rfl (by intro _ h; cases h)) hdot_0, zero_add]
      have hterm : ∀ (p : pathAlgebra R (P1V false)) (hp : ∀ y, p1AVal f p y = 0) (k : Fin 3),
          p1AVal f (p * ag R * aq1 R k) (pSrcVec1 R 1 0) =
            p1AVal f (aq1 R k) (((graphRaw R 1).action false (p * ag R)).unop (pSrcVec1 R 1 0)) := fun p hp k ↦
        p1AVal_mul_left_zero R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _ hp (hAne .g rfl (by intro _ h; cases h)) y) _
      rw [hterm (pb0 R) (hspb_0 _ (by simp)) 0, hterm (aN R) (hAne (.mn 1) rfl (by intro _ h; cases h)) 1,
        hterm (pb1 R) (hspb_0 _ (by simp)) 2]
      have hpa := (graphRaw_iota1_pa_on_pSrcVec1 R 1 (Or.inr rfl)).2
      have h0 : ((graphRaw R 1).action false (pb0 R * ag R)).unop (pSrcVec1 R 1 0) = 0 := by
        dsimp only [pb0]; rw [act_mulC, act_mulC]
        change ((graphRaw R 1).action false (ag R)).unop (((graphRaw R 1).action false (ab R 0)).unop
          (((graphRaw R 1).action false (ah1 R * xR R)).unop (pSrcVec1 R 1 ⟨0, by decide⟩))) = _
        rw [hpa, act_pAC, act_pAC,
          show (ppSrcVec R 1 ⟨0, by decide⟩ : (graphRaw R 1).Carrier) = ppSrcVec R 1 0 from rfl,
          (graphRaw_ab_on_vecs R 1).2.2.2.1 0, if_fC (by decide), map_zero]
      have h1 : ((graphRaw R 1).action false (aN R * ag R)).unop (pSrcVec1 R 1 0) = 0 := by
        rw [act_mulC, act_pAC, act_pAC]
        have hN : (graphRaw R 1).labelEnd (.mn 1) (pSrcVec1 R 1 0) = 0 := by
          funext w; by_cases hw : w = 4
          · subst hw; rw [(graphRaw R 1).labelEnd_apply_self]; simp [P1Label.deg, graphRaw, graphAct00, graphAct11]
          · exact (graphRaw R 1).labelEnd_apply_ne hw _
        rw [hN, map_zero]
      have h2 : ((graphRaw R 1).action false (pb1 R * ag R)).unop (pSrcVec1 R 1 0) = hVec R 1 := by
        dsimp only [pb1]; rw [act_mulC, act_mulC]
        change ((graphRaw R 1).action false (ag R)).unop (((graphRaw R 1).action false (ab R 1)).unop
          (((graphRaw R 1).action false (ah1 R * xR R)).unop (pSrcVec1 R 1 ⟨0, by decide⟩))) = _
        rw [hpa, act_pAC, act_pAC,
          show (ppSrcVec R 1 ⟨0, by decide⟩ : (graphRaw R 1).Carrier) = ppSrcVec R 1 0 from rfl,
          (graphRaw_ab_on_vecs R 1).2.2.2.1 1, if_tC (by decide), graphRaw_g_eVec]
      rw [h0, h1, h2, map_zero, map_zero, sub_zero, zero_add, p1AVal_gCoreP_q1_eval R q1 2]
      simp only [Units.neg_smul, one_smul, Pi.neg_apply, Prod.fst_neg]; rw [singleV_apply_self]
    have hf1 := fSDR_p_δ_le1_of_zero R (Or.inr rfl) (gCorePRest R 1 j cp) d
      (fun k x ↦ by rw [restToP1Var_gCorePRest]; exact hrel6_0 k x)
      (fun x ↦ by rw [restToP1Var_gCorePRest]; exact hiota_0 .iota1 rfl (Or.inl rfl) x)
    rw [gCorePTwist, hf1]
    simp only [restToP1Var_gCorePRest]
    by_cases h : 2 * 1 ≤ d.1 ∧ d.1 - 2 * 1 < j + 1
    · rw [dif_tC h, dif_tC (by omega : d.1 < j + 3)]
      exact (h71 ⟨d.1, by omega⟩).trans (by rw [hq1_eval, dif_tC (by simp; omega)]; exact congrArg (fun x ↦ -(c1 x)) (Fin.ext (by simp)))
    · rw [dif_fC h]; by_cases h3 : d.1 < j + 3
      · rw [dif_tC h3]; exact (h71 ⟨d.1, h3⟩).trans (by rw [hq1_eval, dif_fC (by simp; omega), neg_zero])
      · rw [dif_fC h3]
  · -- i = m + 2
    have h7S : ∀ (isX : Bool) (r : Fin (m + 1)) (u : Fin (j + 4)),
        (p1AVal (p1VarD f) (pA R (.rel7S isX) rfl) (pSrcVec0 R (m + 2) r) 7).1 u =
          if isX ∧ r.1 = m then
            if h : 3 ≤ u.1 ∧ u.1 - 3 < j + 1 then -(c1 ⟨u.1 - 3, h.2⟩) else 0
          else 0 := fun isX r u ↦ by
      rw [p1AVal_d_pA R f (.rel7S isX) rfl (pSrcVec0_mem_deg1C R m r), hV]
      simp only [LinearMap.zero_apply, map_zero, sub_self, zero_add, gradedSign_smul_eq,
        Int.negOnePow_one, Units.neg_smul, one_smul, neg_neg]
      have hspb := graphRaw_spb_on_pSrcVec0 R m r
      have haNR0 : ∀ (b : Bool), ((graphRaw R (m + 2)).labelEnd (.mnR 1 b) (pSrcVec0 R (m + 2) r)) = 0 := fun b ↦ by
        funext w; by_cases hw : w = 4
        · subst hw; rw [(graphRaw R (m + 2)).labelEnd_apply_self]; simp [P1Label.deg, graphRaw, graphAct10]; funext x; exact x.elim0
        · exact (graphRaw R (m + 2)).labelEnd_apply_ne hw _
      have hqR_term : ∀ (a b : pathAlgebra R (P1V false)) (ha : ∀ y, p1AVal f a y = 0) (hb : ∀ y, p1AVal f b y = 0)
          (k : Fin 2), p1AVal f (a * b * ag R * aq1R R k) (pSrcVec0 R (m + 2) r) = 0 := fun a b ha hb k ↦
        p1AVal_mul_zero_both R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _ (fun z ↦ p1AVal_mul_zero_both R f a b ha hb z)
          (hAne .g rfl (by intro _ h; cases h)) y) (hAne (.qR 1 k) rfl (by intro _ h; cases h)) _
      have haNR_term : ∀ (b : Bool) (q : pathAlgebra R (P1V false)) (hq : ∀ y, p1AVal f q y = 0),
          p1AVal f (aNR R b * ag R * aq1 R 1 * q) (pSrcVec0 R (m + 2) r) = 0 := fun b q hq ↦ by
        rw [p1AVal_mul_right_zero R f _ _ hq,
          p1AVal_mul_left_zero R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _
            (hAne (.mnR 1 b) rfl (by intro _ h; cases h)) (hAne .g rfl (by intro _ h; cases h)) y),
          act_mulC, act_pAC, act_pAC, haNR0 b, map_zero, map_zero, map_zero]
      have hspb_term : ∀ (p : pathAlgebra R (P1V false)) (hp : ∀ y, p1AVal f p y = 0)
          (k : Fin 3) (q : pathAlgebra R (P1V false)) (hq : ∀ y, p1AVal f q y = 0),
          p1AVal f (p * ag R * aq1 R k * q) (pSrcVec0 R (m + 2) r) =
            ((graphRaw R j).action false q).unop
              (p1AVal f (aq1 R k) (((graphRaw R (m + 2)).action false (p * ag R)).unop (pSrcVec0 R (m + 2) r))) :=
        fun p hp k q hq ↦ by
          rw [p1AVal_mul_right_zero R f _ _ hq,
            p1AVal_mul_left_zero R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _ hp (hAne .g rfl (by intro _ h; cases h)) y)]
      cases isX
      · dsimp only [p1LabelBoundary]
        simp only [p1AVal_sub_path, p1AVal_add_path, p1AVal_neg_path,
          p1AVal_mul_zero_both R f _ _ (hAne .rel7_0 rfl (by intro _ h; cases h)) (hAne (.kron 2 false) rfl (by intro _ h; cases h)),
          p1AVal_mul_zero_both R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _ (hAne (.kron 0 false) rfl (by intro _ h; cases h)) (hAne .rel7_1 rfl (by intro _ h; cases h)) y) (hAne (.kron 2 true) rfl (by intro _ h; cases h)),
          p1AVal_mul_zero_both R f _ _ (hAne .iota00 rfl (by intro _ h; cases h)) htele_0,
          p1AVal_mul_zero_both R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _ (hAne .iotaRY rfl (by intro _ h; cases h)) hdot_0 y) (hAne (.kron 2 true) rfl (by intro _ h; cases h)),
          hqR_term (yP R) (pb1 R) (hAne (.kron 0 false) rfl (by intro _ h; cases h)) (hspb_0 _ (by simp)) 1,
          haNR_term false (xQ R) (hAne (.kron 2 true) rfl (by intro _ h; cases h)),
          hspb_term (spb1 R) (hspb_0 _ (by simp)) 1 (yQ R) (hAne (.kron 2 false) rfl (by intro _ h; cases h)),
          hspb_term (spb0 R) (hspb_0 _ (by simp)) 0 (xQ R) (hAne (.kron 2 true) rfl (by intro _ h; cases h))]
        rw [act_mulC, hspb.2.1, act_mulC, hspb.1]; simp
      · dsimp only [p1LabelBoundary]
        simp only [p1AVal_sub_path, p1AVal_add_path, p1AVal_neg_path,
          p1AVal_mul_zero_both R f _ _ (hAne .rel7_0 rfl (by intro _ h; cases h)) (hAne (.kron 2 true) rfl (by intro _ h; cases h)),
          p1AVal_mul_zero_both R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _ (hAne (.kron 0 true) rfl (by intro _ h; cases h)) (hAne .rel7_1 rfl (by intro _ h; cases h)) y) (hAne (.kron 2 false) rfl (by intro _ h; cases h)),
          p1AVal_mul_zero_both R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _ (hAne .iotaR0 rfl (by intro _ h; cases h)) hdot_0 y) (hAne (.kron 2 true) rfl (by intro _ h; cases h)),
          p1AVal_mul_zero_both R f _ _ (hAne .iota01 rfl (by intro _ h; cases h)) htele_0,
          p1AVal_mul_zero_both R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _ (hAne .iotaRX rfl (by intro _ h; cases h)) hdot_0 y) (hAne (.kron 2 false) rfl (by intro _ h; cases h)),
          hqR_term (xP R) (pb0 R) (hAne (.kron 0 true) rfl (by intro _ h; cases h)) (hspb_0 _ (by simp)) 0,
          haNR_term true (yQ R) (hAne (.kron 2 false) rfl (by intro _ h; cases h)),
          hspb_term (spb2 R) (hspb_0 _ (by simp)) 2 (yQ R) (hAne (.kron 2 false) rfl (by intro _ h; cases h))]
        simp only [sub_zero, zero_sub, zero_add, add_zero, neg_zero, neg_neg, true_and]
        rw [act_mulC, act_pAC, act_pAC, hspb.2.2]
        have hspb2_eq : (match m, r with
            | 0, _ => -(eVec R 2)
            | m' + 1, r => if r.1 = m' + 1 then -(eVec R (m' + 3)) else 0) =
            if r.1 = m then -(eVec R (m + 2)) else 0 := by
          rcases m with _ | m'
          · fin_cases r; rfl
          · rfl
        rw [hspb2_eq]
        by_cases hrm : r.1 = m
        · rw [if_tC hrm, if_tC hrm, map_neg, graphRaw_g_eVec, map_neg, map_neg,
            p1AVal_gCoreP_q1_eval R q1 2, Pi.neg_apply, Prod.fst_neg, Pi.neg_apply,
            graphRaw_kron2_on_6_evalC R j false (q1.1 ⟨rfl⟩ 2) u]
          simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hu : 3 ≤ u.1 ∧ u.1 - 3 < j + 1
          · rw [dif_tC hu, dif_tC (by omega : 0 < u.1), hq1_eval, dif_tC (by dsimp only; omega)]
            exact congrArg (fun x ↦ -(c1 x)) (Fin.ext (by dsimp only; omega))
          · rw [dif_fC hu]
            by_cases hu0 : 0 < u.1
            · rw [dif_tC hu0, hq1_eval, dif_fC (by dsimp only; omega), neg_zero]
            · rw [dif_fC hu0, neg_zero]
        · rw [if_fC hrm, if_fC hrm, map_zero, map_zero, map_zero]; rfl
    have hw0 : ∀ (t : Fin (2 * j + 5)) (r : Fin (m + 1)),
        (w0SDR R (m + 2) j).p 2 ((layerFSplitEquiv R (m + 2) j 2 ((splitRest R (m + 2) j).δ 1 (gCorePRest R (m + 2) j cp))).2.1) ⟨rfl⟩ t r =
          if r.1 = m then
            if h : 4 ≤ t.1 ∧ t.1 - 4 < j + 1 then -(c1 ⟨t.1 - 4, h.2⟩) else 0
          else 0 := fun t r ↦ by
      rw [w0SDR_p_δ_succ2_of_zero R (gCorePRest R (m + 2) j cp) t r
        (fun k x ↦ by rw [restToP1Var_gCorePRest]; exact hrel6S_0 k x)
        (fun l hl0 hl x ↦ by rw [restToP1Var_gCorePRest]; exact hiota_0 l hl0 (Or.inr hl) x)]
      simp only [restToP1Var_gCorePRest]
      have hF : (if h : t.1 < j + 4 then -(p1AVal (p1VarD f) (pA R (.rel7S false) rfl) (pSrcVec0 R (m + 2) r) 7).1 ⟨t.1, h⟩ else 0) = 0 := by
        by_cases h4 : t.1 < j + 4
        · rw [dif_tC h4, h7S false r ⟨t.1, h4⟩, if_fC (by simp), neg_zero]
        · rw [dif_fC h4]
      rw [hF, zero_add]
      by_cases hrm : r.1 = m
      · rw [if_tC hrm]
        by_cases ht : 4 ≤ t.1 ∧ t.1 - 4 < j + 1
        · rw [dif_tC (by omega : 0 < t.1 ∧ t.1 - 1 < j + 4), dif_tC ht, h7S true r ⟨t.1 - 1, by omega⟩,
            if_tC ⟨rfl, hrm⟩, dif_tC (by dsimp only; omega)]
          exact congrArg (fun x ↦ -(c1 x)) (Fin.ext (by dsimp only; omega))
        · rw [dif_fC ht]
          by_cases h4 : 0 < t.1 ∧ t.1 - 1 < j + 4
          · rw [dif_tC h4, h7S true r ⟨t.1 - 1, h4.2⟩, if_tC ⟨rfl, hrm⟩, dif_fC (by dsimp only; omega)]
          · rw [dif_fC h4]
      · rw [if_fC hrm]
        by_cases h4 : 0 < t.1 ∧ t.1 - 1 < j + 4
        · rw [dif_tC h4, h7S true r ⟨t.1 - 1, h4.2⟩, if_fC (fun h ↦ hrm h.2)]
        · rw [dif_fC h4]
    rw [gCorePTwist, fSDR_p_succ2 R m j]
    dsimp only [step2InjProj, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [Fin.val_cast]
    rw [Finset.sum_eq_single (Fin.last m)]
    · by_cases hd : 2 * (m + 2) ≤ d.1 ∧ d.1 - 2 * (m + 2) < j + 1
      · rw [dif_tC hd, dif_tC (by simp; omega : 2 * (Fin.last m).1 ≤ d.1 ∧ d.1 - 2 * (Fin.last m).1 < 2 * j + 3 + 2),
          hw0, if_tC (by simp), dif_tC (by simp; omega)]
        exact congrArg (fun x ↦ -(c1 x)) (Fin.ext (by simp; omega))
      · rw [dif_fC hd]
        by_cases hrg : 2 * (Fin.last m).1 ≤ d.1 ∧ d.1 - 2 * (Fin.last m).1 < 2 * j + 3 + 2
        · rw [dif_tC hrg, hw0, if_tC (by simp), dif_fC (by simp; omega)]
        · rw [dif_fC hrg]
    · intro r _ hr
      by_cases hrg : 2 * r.1 ≤ d.1 ∧ d.1 - 2 * r.1 < 2 * j + 3 + 2
      · rw [dif_tC hrg, hw0, if_fC (fun h ↦ hr (Fin.ext (by simp [h])))]
      · rw [dif_fC hrg]
    · intro ha; exact absurd (Finset.mem_univ _) ha

/-! ### 2.3 Evaluation helpers for `gAPBPSDR.i 1 (A, B)` -/

lemma gAPBPSDR_i_eval (i j : ℕ) (A B : Fin (i + 1) → R) :
    let abX := (gAPBPSDR R i j).i 1 (fun _ ↦ (A, B))
    (∀ (hi : (KronKind.pPrimeKind i).deg = 0) (k : Fin 3) (u : Fin (KronKind.pPrimeKind i).dimSrc),
      abX.1.1 ⟨by omega⟩ k u =
        match i, u with
        | 0, u => if k.1 = u.1 then A 0 else 0
        | 1, u => if h : u.1 ≤ k.1 ∧ k.1 < u.1 + 2 then A ⟨k.1 - u.1, by omega⟩ else 0
        | 2, _ => A k
        | _ + 3, _ => (by dsimp [KronKind.pPrimeKind, KronKind.deg] at hi; omega)) ∧
    (∀ (hi : (KronKind.pPrimeKind i).deg = 0) (k : Fin 3) (u : Fin (KronKind.pPrimeKind i).dimSrc),
      abX.2.1 ⟨by omega⟩ k u =
        match i, u with
        | 0, u => if k.1 = u.1 then B 0 else 0
        | 1, u => if h : u.1 ≤ k.1 ∧ k.1 < u.1 + 2 then B ⟨k.1 - u.1, by omega⟩ else 0
        | 2, _ => B k
        | _ + 3, _ => (by dsimp [KronKind.pPrimeKind, KronKind.deg] at hi; omega)) := by
  refine ⟨?_, ?_⟩
  · intro hi k u
    rcases i with _ | _ | _ | m'
    · dsimp only; change (if h : u.1 ≤ k.1 ∧ k.1 < u.1 + (3 - 2) then A ⟨k.1 - u.1, by omega⟩ else 0) = _
      by_cases h : k.1 = u.1
      · rw [dif_tC (by omega : u.1 ≤ k.1 ∧ k.1 < u.1 + 1), if_tC h]; exact congrArg A (Fin.ext (by dsimp only; omega))
      · rw [dif_fC (by omega : ¬ (u.1 ≤ k.1 ∧ k.1 < u.1 + 1)), if_fC h]
    · rfl
    · dsimp only; change (if h : u.1 ≤ k.1 ∧ k.1 < u.1 + (3 - 0) then A ⟨k.1 - u.1, by omega⟩ else 0) = A k
      fin_cases u; rw [dif_tC (by simp)]; rfl
    · dsimp [KronKind.pPrimeKind, KronKind.deg] at hi; omega
  · intro hi k u
    rcases i with _ | _ | _ | m'
    · dsimp only; change (if h : u.1 ≤ k.1 ∧ k.1 < u.1 + (3 - 2) then B ⟨k.1 - u.1, by omega⟩ else 0) = _
      by_cases h : k.1 = u.1
      · rw [dif_tC (by omega : u.1 ≤ k.1 ∧ k.1 < u.1 + 1), if_tC h]; exact congrArg B (Fin.ext (by dsimp only; omega))
      · rw [dif_fC (by omega : ¬ (u.1 ≤ k.1 ∧ k.1 < u.1 + 1)), if_fC h]
    · rfl
    · dsimp only; change (if h : u.1 ≤ k.1 ∧ k.1 < u.1 + (3 - 0) then B ⟨k.1 - u.1, by omega⟩ else 0) = B k
      fin_cases u; rw [dif_tC (by simp)]; rfl
    · dsimp [KronKind.pPrimeKind, KronKind.deg] at hi; omega

lemma gAPBPSDR_i_eval_ge3 (m' j : ℕ) (A B : Fin (m' + 3 + 1) → R) :
    (∀ (k : Fin 4) (u : Fin (m' + 1)),
      ((gAPBPSDR R (m' + 3) j).i 1 (fun _ ↦ (A, B))).1.2 ⟨by dsimp [KronKind.pPrimeKind, KronKind.deg]⟩ k u =
        if k.1 = 0 then A ⟨u.1, by have := u.2; omega⟩
        else if u.1 = m' then -(A ⟨k.1 + m', by have := k.2; omega⟩) else 0) ∧
    (∀ (k : Fin 4) (u : Fin (m' + 1)),
      ((gAPBPSDR R (m' + 3) j).i 1 (fun _ ↦ (A, B))).2.2 ⟨by dsimp [KronKind.pPrimeKind, KronKind.deg]⟩ k u =
        if k.1 = 0 then B ⟨u.1, by have := u.2; omega⟩
        else if u.1 = m' then -(B ⟨k.1 + m', by have := k.2; omega⟩) else 0) := by
  refine ⟨?_, ?_⟩
  · intro k u
    change (-(negateIdx0 R 3 (Fin (m' + 1) → R) (diagInjIncl R R 3 m' (fun r ↦ A ⟨r.1, by omega⟩)))) k u = _
    dsimp only [negateIdx0, LinearEquiv.coe_mk, Pi.neg_apply, diagInjIncl, LinearMap.coe_mk, AddHom.coe_mk]
    have hk0 : k = 0 ↔ k.1 = 0 := Fin.ext_iff
    by_cases hk : k.1 = 0 <;> simp only [hk, hk0, ↓reduceIte, neg_neg, true_or, false_or]
    · simp only [Pi.neg_apply, neg_neg, zero_add]
    · by_cases hu : u.1 = m' <;> simp only [hu, ↓reduceIte, neg_zero]
  · intro k u
    change (-(negateIdx0 R 3 (Fin (m' + 1) → R) (diagInjIncl R R 3 m' (fun r ↦ B ⟨r.1, by omega⟩)))) k u = _
    dsimp only [negateIdx0, LinearEquiv.coe_mk, Pi.neg_apply, diagInjIncl, LinearMap.coe_mk, AddHom.coe_mk]
    have hk0 : k = 0 ↔ k.1 = 0 := Fin.ext_iff
    by_cases hk : k.1 = 0 <;> simp only [hk, hk0, ↓reduceIte, neg_neg, true_or, false_or]
    · simp only [Pi.neg_apply, neg_neg, zero_add]
    · by_cases hu : u.1 = m' <;> simp only [hu, ↓reduceIte, neg_zero]

private lemma p1AVal_gCoreP_ab_vecs {i j : ℕ}
    (aP bP : (SDR.twoTermComplex (R := R) (1 - (KronKind.pPrimeKind i).deg) (leftSymKronOp R 3 (.pPrimeKind i))).X 1) :
    let f := gBlocksToP1Var R i j 1 ((0, 0), (0, (0, ((0, ((aP, bP), 0)), 0))))
    (∀ k u, p1AVal f (pA R (.abv 0 k) rfl) (ppSrcVec R i u) =
      if h : (KronKind.pPrimeKind i).deg = 0 then (aP.1 ⟨by omega⟩ k u) • eVec R j else 0) ∧
    (∀ k u, p1AVal f (pA R (.abv 1 k) rfl) (ppSrcVec R i u) =
      if h : (KronKind.pPrimeKind i).deg = 0 then (bP.1 ⟨by omega⟩ k u) • eVec R j else 0) ∧
    (∀ k u, p1AVal f (pA R (.abv 0 k) rfl) (oSrcVec R i u) = 0) ∧
    (∀ k u, p1AVal f (pA R (.abv 1 k) rfl) (oSrcVec R i u) = 0) ∧
    (∀ k u, p1AVal f (pA R (.abvR 0 k) rfl) (ppTgtVec R i u) =
      if h : (KronKind.pPrimeKind i).deg = 1 then (aP.2 ⟨by omega⟩ k u) • eVec R j else 0) ∧
    (∀ k u, p1AVal f (pA R (.abvR 1 k) rfl) (ppTgtVec R i u) =
      if h : (KronKind.pPrimeKind i).deg = 1 then (bP.2 ⟨by omega⟩ k u) • eVec R j else 0) := by
  let b : GBlocksX R i j 1 := ((0, 0), (0, (0, ((0, ((aP, bP), 0)), 0))))
  have heVec : ∀ (x : (graphRaw R j).Carrier) (c : R),
      (∀ w ≠ 4, x w = 0) → eEval R j x = c → x = c • eVec R j := fun x c hne hc ↦ by
    funext w; by_cases hw : w = 4
    · subst hw; rw [Pi.smul_apply, eVec, singleV_apply_self]
      refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0)
      fin_cases r; change eEval R j x = c * 1; rw [hc, mul_one]
    · rw [hne w hw, Pi.smul_apply, eVec, singleV_apply_ne R _ hw, smul_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k u
    by_cases h : (KronKind.pPrimeKind i).deg = 0
    · rw [dif_tC h]; refine heVec _ _ (fun w hw ↦ p1AVal_gBlocksToP1Var_ne_src R b (.abv 0 k) rfl rfl _ hw) ?_
      rw [eEval_aVal_abv0_pp, dif_tC (by omega)]
    · rw [dif_fC h]; rw [← zero_smul R (eVec R j)]
      refine heVec _ _ (fun w hw ↦ p1AVal_gBlocksToP1Var_ne_src R b (.abv 0 k) rfl rfl _ hw) ?_
      rw [eEval_aVal_abv0_pp, dif_fC (by omega)]
  · intro k u
    by_cases h : (KronKind.pPrimeKind i).deg = 0
    · rw [dif_tC h]; refine heVec _ _ (fun w hw ↦ p1AVal_gBlocksToP1Var_ne_src R b (.abv 1 k) rfl rfl _ hw) ?_
      rw [eEval_aVal_abv1_pp, dif_tC (by omega)]
    · rw [dif_fC h]; rw [← zero_smul R (eVec R j)]
      refine heVec _ _ (fun w hw ↦ p1AVal_gBlocksToP1Var_ne_src R b (.abv 1 k) rfl rfl _ hw) ?_
      rw [eEval_aVal_abv1_pp, dif_fC (by omega)]
  · intro k u; rw [← zero_smul R (eVec R j)]
    refine heVec _ _ (fun w hw ↦ p1AVal_gBlocksToP1Var_ne_src R b (.abv 0 k) rfl rfl _ hw) ?_
    rw [eEval_aVal_abv0_o]; split_ifs <;> rfl
  · intro k u; rw [← zero_smul R (eVec R j)]
    refine heVec _ _ (fun w hw ↦ p1AVal_gBlocksToP1Var_ne_src R b (.abv 1 k) rfl rfl _ hw) ?_
    rw [eEval_aVal_abv1_o]; split_ifs <;> rfl
  · intro k u
    by_cases h : (KronKind.pPrimeKind i).deg = 1
    · rw [dif_tC h]; refine heVec _ _ (fun w hw ↦ p1AVal_gBlocksToP1Var_ne_src R b (.abvR 0 k) rfl rfl _ hw) ?_
      rw [eEval_aVal_abvR0_pp, dif_tC (by omega)]
    · rw [dif_fC h]; rw [← zero_smul R (eVec R j)]
      refine heVec _ _ (fun w hw ↦ p1AVal_gBlocksToP1Var_ne_src R b (.abvR 0 k) rfl rfl _ hw) ?_
      rw [eEval_aVal_abvR0_pp, dif_fC (by omega)]
  · intro k u
    by_cases h : (KronKind.pPrimeKind i).deg = 1
    · rw [dif_tC h]; refine heVec _ _ (fun w hw ↦ p1AVal_gBlocksToP1Var_ne_src R b (.abvR 1 k) rfl rfl _ hw) ?_
      rw [eEval_aVal_abvR1_pp, dif_tC (by omega)]
    · rw [dif_fC h]; rw [← zero_smul R (eVec R j)]
      refine heVec _ _ (fun w hw ↦ p1AVal_gBlocksToP1Var_ne_src R b (.abvR 1 k) rfl rfl _ hw) ?_
      rw [eEval_aVal_abvR1_pp, dif_fC (by omega)]

/-! ### 2.4 `twist_F_aP`: Layer-F twist of pure `aP` (`= z^{2j} A(z^2) - z^{2j} A(z)`) -/

set_option maxHeartbeats 800000 in
/-- Exact Layer-F twist of `aP` in the `i = m' + 3` case. -/
private lemma twist_F_aP_succ3 (m' j : ℕ) (A : Fin (m' + 3 + 1) → R)
    (d : Fin (2 * (m' + 3 + j) + 1)) :
    let aP := ((gAPBPSDR R (m' + 3) j).i 1 (fun _ ↦ (A, 0))).1
    gCorePTwist R (m' + 3) j (0, ((0, ((aP, 0), 0)), 0)) d =
      (if h : 2 * j ≤ d.1 ∧ d.1 - 2 * j < 2 * (m' + 3) + 1 ∧ (d.1 - 2 * j) % 2 = 0 then
        A ⟨(d.1 - 2 * j) / 2, by omega⟩ else 0) -
      (if h : 2 * j ≤ d.1 ∧ d.1 - 2 * j < m' + 3 + 1 then A ⟨d.1 - 2 * j, h.2⟩ else 0) := by
  dsimp only
  let aP := ((gAPBPSDR R (m' + 3) j).i 1 (fun _ ↦ (A, 0))).1
  let cp : GCorePX R (m' + 3) j 1 := (0, ((0, ((aP, 0), 0)), 0))
  let f : P1Var0 R (m' + 3) j 1 := gBlocksToP1Var R (m' + 3) j 1 ((0, 0), (0, cp))
  have hV : p1VVal f = 0 := p1VVal_gCoreP_zero R cp rfl rfl rfl rfl
  have ha1_0 : aP.1 = 0 := funext fun h ↦ by
    have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at this; omega
  have hAne : ∀ (l : P1Label) (hl0 : l.isPin = false), (∀ k, l ≠ .abvR 0 k) →
      ∀ x, p1AVal f (pA R (withPin := false) l hl0) x = 0 := fun l hl0 haR x ↦
    p1AVal_gCoreP_zero_of_label R cp l hl0
      ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl,
       fun _ _ ↦ ha1_0, fun k h ↦ absurd h (haR k), fun _ _ ↦ rfl, fun _ _ ↦ rfl,
       fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl⟩ x
  have hab := p1AVal_gCoreP_ab_vecs R (i := m' + 3) (j := j) aP 0
  have hev := (gAPBPSDR_i_eval_ge3 R m' j A 0).1
  have h_eVec_t : ∀ c : R, ((graphRaw R j).labelEnd .t (c • eVec R j) 5).1 0 = c := fun c ↦ by
    rw [map_smul, graphRaw_t_eVec, Pi.smul_apply, hVec, singleV_apply_self]; simp
  have h_eVec_g : ∀ c : R, ((graphRaw R j).labelEnd .g (c • eVec R j) 5).1 0 = c := fun c ↦ by
    rw [map_smul, graphRaw_g_eVec, Pi.smul_apply, hVec, singleV_apply_self]; simp
  have ⟨hiota_all, _, hrel7S_0⟩ := p1AVal_d_rel7_iota_zero_of_no_bq R f hV
    (fun l hl0 _ haR ↦ hAne l hl0 haR)
  have hiota_0 : ∀ (l : P1Label) (hl0 : l.isPin = false), (l = .iotaR0 ∨ l = .iotaRX ∨ l = .iotaRY) →
      ∀ x, p1AVal (p1VarD f) (pA R (withPin := false) l hl0) x = 0 :=
    fun l hl0 hl ↦ hiota_all l hl0 (Or.inr hl)
  have hr6S : ∀ (r : Fin (m' + 2)) (k : Fin 5),
      (p1AVal (p1VarD f) (pA R (.rel6S k) rfl) (pSrcVec0 R (m' + 3) r) 5).1 0 =
        match k with
        | 0 => -(if h : 2 * r.1 < m' + 1 then A ⟨2 * r.1, by omega⟩ else 0) +
               (if h : r.1 < m' + 1 then A ⟨r.1, by omega⟩ else 0)
        | 1 => (if 2 * r.1 = m' then -(A ⟨m' + 1, by omega⟩) else 0) -
               (if h : 2 * r.1 + 1 < m' + 1 then A ⟨2 * r.1 + 1, by omega⟩ else 0)
        | 2 => (if 2 * r.1 + 1 = m' then A ⟨m' + 2, by omega⟩ else 0) +
               (if 2 * r.1 = m' then A ⟨m' + 3, by omega⟩ else 0)
        | 3 => (if 2 * r.1 + 1 = m' then A ⟨m' + 3, by omega⟩ else 0) -
               (if r.1 = m' then A ⟨m' + 2, by omega⟩ else 0) -
               (if r.1 = m' + 1 then A ⟨m' + 3, by omega⟩ else 0)
        | 4 => (if 2 * r.1 + 1 = m' then A ⟨m' + 1, by omega⟩ else 0) +
               (if 2 * r.1 = m' then A ⟨m' + 2, by omega⟩ else 0) -
               (if r.1 = m' then A ⟨m' + 1, by omega⟩ else 0) := fun r k ↦ by
    rw [p1AVal_d_pA R f (.rel6S k) rfl (pSrcVec0_mem_deg1C R (m' + 1) r), hV]
    simp only [LinearMap.zero_apply, map_zero, sub_self, zero_add, gradedSign_smul_eq,
      Int.negOnePow_one, Units.neg_smul, one_smul, neg_neg]
    have hops := graphRaw_src0_ops R (m' + 1) r
    dsimp only at hops
    have hsub0 : ∀ m y, p1AVal f (aa R m - av R m) y = 0 := fun m y ↦ by
      rw [p1AVal_sub_path, hAne (.abv 0 m) rfl (by intro _ h; cases h), hAne (.abv 2 m) rfl (by intro _ h; cases h), sub_self]
    have hM3_sub : ∀ (a : pathAlgebra R (P1V false)) (ha : ∀ y, p1AVal f a y = 0) (m : Fin 3),
        p1AVal f (a * (aa R m - av R m) * at_ R) (pSrcVec0 R (m' + 3) r) = 0 := fun a ha m ↦
      p1AVal_mul_zero_both R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _ ha (hsub0 m) y)
        (hAne .t rfl (by intro _ h; cases h)) _
    have h00_eval : ∀ (m : Fin 4),
        (p1AVal f (aiota00 R * (aaR R m - avR R m) * at_ R) (pSrcVec0 R (m' + 3) r) 5).1 0 =
          if m.1 = 0 then (if h : 2 * r.1 < m' + 1 then A ⟨2 * r.1, by omega⟩ else 0)
          else if 2 * r.1 = m' then -(A ⟨m.1 + m', by have := m.2; omega⟩) else 0 := fun m ↦ by
      rw [p1AVal_mul_right_zero R f _ _ (hAne .t rfl (by intro _ h; cases h)),
        p1AVal_mul_left_zero R f _ _ (hAne .iota00 rfl (by intro _ h; cases h)),
        act_pAC, act_pAC, hops.2.2.2.1, p1AVal_sub_path, hAne (.abvR 2 m) rfl (by intro _ h; cases h), sub_zero]
      dsimp only
      by_cases h2r : 2 * r.1 < m' + 1
      · rw [dif_tC h2r, hab.2.2.2.2.1 m ⟨2 * r.1, h2r⟩, dif_tC rfl, hev m ⟨2 * r.1, h2r⟩, h_eVec_t]
        by_cases hm : m.1 = 0
        · rw [if_tC hm, if_tC hm, dif_tC h2r]
        · rw [if_fC hm, if_fC hm]
      · rw [dif_fC h2r, map_zero, map_zero]
        by_cases hm : m.1 = 0
        · rw [if_tC hm, dif_fC h2r]; rfl
        · rw [if_fC hm, if_fC (by omega)]; rfl
    have h01_eval : ∀ (m : Fin 4),
        (p1AVal f (aiota01 R * (aaR R m - avR R m) * at_ R) (pSrcVec0 R (m' + 3) r) 5).1 0 =
          if m.1 = 0 then (if h : 2 * r.1 + 1 < m' + 1 then A ⟨2 * r.1 + 1, by omega⟩ else 0)
          else if 2 * r.1 + 1 = m' then -(A ⟨m.1 + m', by have := m.2; omega⟩) else 0 := fun m ↦ by
      rw [p1AVal_mul_right_zero R f _ _ (hAne .t rfl (by intro _ h; cases h)),
        p1AVal_mul_left_zero R f _ _ (hAne .iota01 rfl (by intro _ h; cases h)),
        act_pAC, act_pAC, hops.2.2.2.2.1, p1AVal_sub_path, hAne (.abvR 2 m) rfl (by intro _ h; cases h), sub_zero]
      by_cases h2r : 2 * r.1 + 1 < m' + 1
      · rw [dif_tC h2r, hab.2.2.2.2.1 m ⟨2 * r.1 + 1, h2r⟩, dif_tC rfl, hev m ⟨2 * r.1 + 1, h2r⟩, h_eVec_t]
        by_cases hm : m.1 = 0
        · rw [if_tC hm, if_tC hm, dif_tC h2r]
        · rw [if_fC hm, if_fC hm]
      · rw [dif_fC h2r, map_zero, map_zero]
        by_cases hm : m.1 = 0
        · rw [if_tC hm, dif_fC h2r]; rfl
        · rw [if_fC hm, if_fC (by omega)]; rfl
    have hspa0 : (p1AVal f (spa0 R * ag R) (pSrcVec0 R (m' + 3) r) 5).1 0 =
        if h : r.1 < m' + 1 then A ⟨r.1, by omega⟩ else 0 := by
      dsimp only [spa0]; rw [p1AVal_mul_right_zero R f _ _ (hAne .g rfl (by intro _ h; cases h)),
        p1AVal_add_path,
        p1AVal_mul_zero_both R f _ _ (hAne .h0 rfl (by intro _ h; cases h)) (hAne (.abv 0 0) rfl (by intro _ h; cases h)),
        zero_add,
        p1AVal_mul_left_zero R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _ (hAne (.kron 0 true) rfl (by intro _ h; cases h)) (hAne .h1 rfl (by intro _ h; cases h)) y),
        act_pAC, hops.2.2.2.2.2.2.1]
      by_cases hr : r.1 < m' + 1
      · rw [dif_tC hr, dif_tC hr, hab.2.2.2.2.1 0 ⟨r.1, hr⟩, dif_tC rfl, hev 0 ⟨r.1, hr⟩, if_tC (by decide), h_eVec_g]
      · rw [dif_fC hr, dif_fC hr, map_zero, map_zero]; rfl
    have hspa1 : (p1AVal f (spa1 R * ag R) (pSrcVec0 R (m' + 3) r) 5).1 0 =
        if r.1 = m' then -(A ⟨m' + 1, by omega⟩) else 0 := by
      dsimp only [spa1]; rw [p1AVal_mul_right_zero R f _ _ (hAne .g rfl (by intro _ h; cases h)),
        p1AVal_add_path, p1AVal_neg_path,
        p1AVal_mul_zero_both R f _ _ (hAne .h0 rfl (by intro _ h; cases h)) (hAne (.abv 0 1) rfl (by intro _ h; cases h)),
        neg_zero, zero_add,
        p1AVal_mul_left_zero R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _ (hAne (.kron 0 true) rfl (by intro _ h; cases h)) (hAne .h1 rfl (by intro _ h; cases h)) y),
        act_pAC, hops.2.2.2.2.2.2.1]
      by_cases hr : r.1 < m' + 1
      · rw [dif_tC hr, hab.2.2.2.2.1 1 ⟨r.1, hr⟩, dif_tC rfl, hev 1 ⟨r.1, hr⟩, if_fC (by decide), h_eVec_g]
        by_cases hrm : r.1 = m'
        · rw [if_tC hrm, if_tC hrm]; exact congrArg (fun x ↦ -(A x)) (Fin.ext (by dsimp only; omega))
        · rw [if_fC hrm, if_fC hrm]
      · rw [dif_fC hr, map_zero, map_zero, if_fC (by omega)]; rfl
    have hspa2 : (p1AVal f (spa2 R * ag R) (pSrcVec0 R (m' + 3) r) 5).1 0 =
        (if r.1 = m' then -(A ⟨m' + 2, by omega⟩) else 0) +
        (if r.1 = m' + 1 then -(A ⟨m' + 3, by omega⟩) else 0) := by
      dsimp only [spa2]; rw [p1AVal_mul_right_zero R f _ _ (hAne .g rfl (by intro _ h; cases h)),
        p1AVal_add_path, p1AVal_add_path, p1AVal_neg_path,
        p1AVal_mul_zero_both R f _ _ (hAne .h0 rfl (by intro _ h; cases h)) (hAne (.abv 0 2) rfl (by intro _ h; cases h)),
        neg_zero, zero_add, map_add, Pi.add_apply, Prod.fst_add, Pi.add_apply]
      congr 1
      · rw [p1AVal_mul_left_zero R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _ (hAne (.kron 0 true) rfl (by intro _ h; cases h)) (hAne .h1 rfl (by intro _ h; cases h)) y),
          act_pAC, hops.2.2.2.2.2.2.1]
        by_cases hr : r.1 < m' + 1
        · rw [dif_tC hr, hab.2.2.2.2.1 2 ⟨r.1, hr⟩, dif_tC rfl, hev 2 ⟨r.1, hr⟩, if_fC (by decide), h_eVec_g]
          by_cases hrm : r.1 = m'
          · rw [if_tC hrm, if_tC hrm]; exact congrArg (fun x ↦ -(A x)) (Fin.ext (by dsimp only; omega))
          · rw [if_fC hrm, if_fC hrm]
        · rw [dif_fC hr, map_zero, map_zero, if_fC (by omega)]; rfl
      · rw [p1AVal_mul_left_zero R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _ (hAne (.kron 0 false) rfl (by intro _ h; cases h)) (hAne .h1 rfl (by intro _ h; cases h)) y),
          act_pAC, hops.2.2.2.2.2.2.2]
        by_cases hr : 0 < r.1
        · rw [dif_tC hr, hab.2.2.2.2.1 3 ⟨r.1 - 1, by change r.1 - 1 < m' + 1; have := r.2; omega⟩, dif_tC rfl, hev 3 ⟨r.1 - 1, by have := r.2; omega⟩, if_fC (by decide), h_eVec_g]
          by_cases hrm : r.1 = m' + 1
          · rw [if_tC (by dsimp only; omega), if_tC hrm]; exact congrArg (fun x ↦ -(A x)) (Fin.ext (by dsimp only; omega))
          · rw [if_fC (by dsimp only; omega), if_fC hrm]
        · rw [dif_fC hr, map_zero, map_zero, if_fC (by omega)]; rfl
    have hZ_xP : ∀ y, p1AVal f (xP R) y = 0 := hAne (.kron 0 true) rfl (fun _ h ↦ by cases h)
    have hZ_yP : ∀ y, p1AVal f (yP R) y = 0 := hAne (.kron 0 false) rfl (fun _ h ↦ by cases h)
    have hZ_iR0 : ∀ y, p1AVal f (aiotaR0 R) y = 0 := hAne .iotaR0 rfl (fun _ h ↦ by cases h)
    have hZ_iRX : ∀ y, p1AVal f (aiotaRX R) y = 0 := hAne .iotaRX rfl (fun _ h ↦ by cases h)
    have hZ_iRY : ∀ y, p1AVal f (aiotaRY R) y = 0 := hAne .iotaRY rfl (fun _ h ↦ by cases h)
    have hZ_r6 : ∀ m y, p1AVal f (ar6 R m) y = 0 := fun m ↦ hAne (.rel6 m) rfl (fun _ h ↦ by cases h)
    have hZ_MR : ∀ b y, p1AVal f (aMR R b) y = 0 := fun b ↦ hAne (.mnR 0 b) rfl (fun _ h ↦ by cases h)
    have hZ_g : ∀ y, p1AVal f (ag R) y = 0 := hAne .g rfl (fun _ h ↦ by cases h)
    have hZ_t : ∀ y, p1AVal f (at_ R) y = 0 := hAne .t rfl (fun _ h ↦ by cases h)
    have hZ_a : ∀ m y, p1AVal f (aa R m) y = 0 := fun m ↦ hAne (.abv 0 m) rfl (fun _ h ↦ by cases h)
    have hZ_v : ∀ m y, p1AVal f (av R m) y = 0 := fun m ↦ hAne (.abv 2 m) rfl (fun _ h ↦ by cases h)
    fin_cases k
    · dsimp only [p1LabelBoundary]
      simp only [p1AVal_sub_path, p1AVal_add_path, p1AVal_neg_path,
        hM3_sub (aiotaRY R) hZ_iRY, hM3_sub (aiotaR0 R) hZ_iR0, hM3_sub (aiotaRX R) hZ_iRX,
        p1AVal_mul_zero_both R f _ _ hZ_yP (hZ_r6 0), p1AVal_mul_zero_both R f _ _ hZ_xP (hZ_r6 0)]
      simp only [neg_zero, zero_add, zero_sub, sub_zero, add_zero, Pi.zero_apply, Prod.fst_zero,
        Pi.neg_apply, Prod.fst_neg, Pi.sub_apply, Prod.fst_sub, h00_eval 0, hspa0, Fin.val_zero, ↓reduceIte]; ring
    · dsimp only [p1LabelBoundary]
      simp only [p1AVal_sub_path, p1AVal_add_path, p1AVal_neg_path,
        hM3_sub (aiotaRY R) hZ_iRY, hM3_sub (aiotaR0 R) hZ_iR0, hM3_sub (aiotaRX R) hZ_iRX,
        p1AVal_mul_zero_both R f _ _ hZ_yP (hZ_r6 1), p1AVal_mul_zero_both R f _ _ hZ_xP (hZ_r6 1),
        p1AVal_mul_zero_both R f _ _ hZ_xP (hZ_r6 0), p1AVal_mul_zero_both R f _ _ hZ_yP (hZ_r6 0),
        p1AVal_mul_zero_both R f _ _ (hZ_MR false) hZ_g, p1AVal_mul_zero_both R f _ _ (hZ_MR true) hZ_g]
      simp only [neg_zero, zero_sub, sub_zero, zero_add, add_zero, Pi.zero_apply, Prod.fst_zero,
        Pi.neg_apply, Prod.fst_neg, Pi.add_apply, Prod.fst_add, Pi.sub_apply, Prod.fst_sub, h00_eval 1, h01_eval 0,
        Fin.val_zero, Fin.val_one, OfNat.one_ne_ofNat, ↓reduceIte]
      have h1 : (⟨1 + m', by omega⟩ : Fin (m' + 4)) = ⟨m' + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [h1]; simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]; ring
    · dsimp only [p1LabelBoundary]
      simp only [p1AVal_sub_path, p1AVal_add_path, p1AVal_neg_path,
        hM3_sub (aiotaRY R) hZ_iRY, hM3_sub (aiotaR0 R) hZ_iR0, hM3_sub (aiotaRX R) hZ_iRX,
        p1AVal_mul_zero_both R f _ _ hZ_xP (hZ_r6 1), p1AVal_mul_zero_both R f _ _ hZ_yP (hZ_r6 1),
        p1AVal_mul_zero_both R f _ _ hZ_xP (hZ_r6 2), p1AVal_mul_zero_both R f _ _ hZ_yP (hZ_r6 2),
        p1AVal_mul_zero_both R f _ _ (hZ_MR false) hZ_g, p1AVal_mul_zero_both R f _ _ (hZ_MR true) hZ_g]
      simp only [neg_zero, zero_add, sub_zero, add_zero, zero_sub, Pi.zero_apply, Prod.fst_zero,
        Pi.neg_apply, Prod.fst_neg, Pi.add_apply, Prod.fst_add, Pi.sub_apply, Prod.fst_sub, h01_eval 2, h00_eval 3,
        Fin.val_two, show (3 : Fin 4).1 = 3 from rfl,
        show (2 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 0 by decide, ↓reduceIte]
      have h2 : (⟨2 + m', by omega⟩ : Fin (m' + 4)) = ⟨m' + 2, by omega⟩ := Fin.ext (by dsimp only; omega)
      have h3 : (⟨3 + m', by omega⟩ : Fin (m' + 4)) = ⟨m' + 3, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [h2, h3]; split_ifs <;> ring
    · dsimp only [p1LabelBoundary]
      simp only [p1AVal_sub_path, p1AVal_add_path, p1AVal_neg_path,
        hM3_sub (aiotaRY R) hZ_iRY, hM3_sub (aiotaR0 R) hZ_iR0, hM3_sub (aiotaRX R) hZ_iRX,
        p1AVal_mul_zero_both R f _ _ hZ_xP (hZ_r6 2), p1AVal_mul_zero_both R f _ _ hZ_yP (hZ_r6 2),
        p1AVal_mul_zero_both R f _ _ (hZ_MR false) hZ_g, p1AVal_mul_zero_both R f _ _ (hZ_MR true) hZ_g]
      simp only [neg_zero, zero_add, sub_zero, add_zero, zero_sub, Pi.zero_apply, Prod.fst_zero,
        Pi.neg_apply, Prod.fst_neg, Pi.sub_apply, Prod.fst_sub, h01_eval 3, hspa2, show (3 : Fin 4).1 = 3 from rfl,
        show (3 : ℕ) ≠ 0 by decide, ↓reduceIte]
      have h3 : (⟨3 + m', by omega⟩ : Fin (m' + 4)) = ⟨m' + 3, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [h3]; split_ifs <;> ring
    · dsimp only [p1LabelBoundary]
      simp only [p1AVal_sub_path, p1AVal_add_path, p1AVal_neg_path,
        hM3_sub (aiotaRY R) hZ_iRY, hM3_sub (aiotaR0 R) hZ_iR0, hM3_sub (aiotaRX R) hZ_iRX,
        p1AVal_mul_zero_both R f _ _ hZ_xP (hZ_r6 0), p1AVal_mul_zero_both R f _ _ hZ_yP (hZ_r6 0),
        p1AVal_mul_zero_both R f _ _ hZ_xP (hZ_r6 1), p1AVal_mul_zero_both R f _ _ hZ_yP (hZ_r6 1),
        p1AVal_mul_zero_both R f _ _ hZ_xP (hZ_r6 2), p1AVal_mul_zero_both R f _ _ hZ_yP (hZ_r6 2),
        p1AVal_mul_zero_both R f _ _ (hZ_MR false) hZ_g, p1AVal_mul_zero_both R f _ _ (hZ_MR true) hZ_g]
      simp only [neg_zero, zero_add, sub_zero, zero_sub, add_zero, Pi.zero_apply, Prod.fst_zero,
        Pi.neg_apply, Prod.fst_neg, Pi.sub_apply, Prod.fst_sub, Pi.add_apply, Prod.fst_add, h01_eval 1, h00_eval 2, hspa1,
        Fin.val_one, Fin.val_two, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte]
      have h1 : (⟨1 + m', by omega⟩ : Fin (m' + 4)) = ⟨m' + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      have h2 : (⟨2 + m', by omega⟩ : Fin (m' + 4)) = ⟨m' + 2, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [h1, h2]; split_ifs <;> first | omega | ring
  have hw0 : ∀ (t : Fin (2 * j + 5)) (r : Fin (m' + 2)),
      (w0SDR R (m' + 3) j).p 2 ((layerFSplitEquiv R (m' + 3) j 2 ((splitRest R (m' + 3) j).δ 1 (gCorePRest R (m' + 3) j cp))).2.1) ⟨rfl⟩ t r =
        if 2 * j ≤ t.1 then
          match t.1 - 2 * j with
          | 0 => (if h : r.1 < m' + 1 then A ⟨r.1, by omega⟩ else 0) -
                 (if h : 2 * r.1 < m' + 1 then A ⟨2 * r.1, by omega⟩ else 0)
          | 1 => -(if 2 * r.1 = m' then A ⟨m' + 1, by omega⟩ else 0) -
                 (if h : 2 * r.1 + 1 < m' + 1 then A ⟨2 * r.1 + 1, by omega⟩ else 0)
          | 2 => (if r.1 = m' then A ⟨m' + 1, by omega⟩ else 0) -
                 (if 2 * r.1 + 1 = m' then A ⟨m' + 1, by omega⟩ else 0) -
                 (if 2 * r.1 = m' then A ⟨m' + 2, by omega⟩ else 0)
          | 3 => -(if 2 * r.1 + 1 = m' then A ⟨m' + 2, by omega⟩ else 0) -
                 (if 2 * r.1 = m' then A ⟨m' + 3, by omega⟩ else 0)
          | 4 => (if r.1 = m' then A ⟨m' + 2, by omega⟩ else 0) +
                 (if r.1 = m' + 1 then A ⟨m' + 3, by omega⟩ else 0) -
                 (if 2 * r.1 + 1 = m' then A ⟨m' + 3, by omega⟩ else 0)
          | _ => 0
        else 0 := fun t r ↦ by
    have hw_eq := w0SDR_p_δ_succ2_of_rel6S R (gCorePRest R (m' + 1 + 2) j cp) t r
      (fun isX x ↦ by rw [restToP1Var_gCorePRest]; exact hrel7S_0 isX x)
      (fun l hl0 hl x ↦ by rw [restToP1Var_gCorePRest]; exact hiota_0 l hl0 hl x)
    rw [hw_eq]; simp only [restToP1Var_gCorePRest]
    by_cases h2j : 2 * j ≤ t.1
    · rw [if_tC h2j, if_tC h2j]
      generalize t.1 - 2 * j = k
      rcases k with _ | _ | _ | _ | _ | _
      · rw [hr6S r 0]; change -_ + _ = _ - _; ring
      · rw [hr6S r 1]; by_cases h : 2 * r.1 = m' <;> simp only [h, ↓reduceIte, neg_zero]
      · rw [hr6S r 4]; change -(_ + _ - _) = _ - _ - _; ring
      · rw [hr6S r 2]; change -(_ + _) = -_ - _; ring
      · rw [hr6S r 3]; change -(_ - _ - _) = _ + _ - _; ring
      · rfl
    · rw [if_fC h2j, if_fC h2j]
  rw [gCorePTwist, fSDR_p_succ2 R (m' + 1) j]
  dsimp only [step2InjProj, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [Fin.val_cast]
  -- Split the `r`-sum into the `+z^{2j} A(z^2)` part and the `-z^{2j} A(z)` part!
  have hsplit : (∑ r : Fin (m' + 2),
      if h : 2 * r.1 ≤ d.1 ∧ d.1 - 2 * r.1 < 2 * j + 3 + 2 then
        (w0SDR R (m' + 3) j).p 2 ((layerFSplitEquiv R (m' + 3) j 2 ((splitRest R (m' + 3) j).δ 1 (gCorePRest R (m' + 3) j cp))).2.1) ⟨rfl⟩
          ⟨d.1 - 2 * r.1, by omega⟩ r
      else 0) =
      (∑ r : Fin (m' + 2),
        ((if h : d.1 = 2 * j + 2 * r.1 ∧ r.1 < m' + 1 then A ⟨r.1, by omega⟩ else 0) +
         (if d.1 = 2 * j + 2 + 2 * m' ∧ r.1 = m' then A ⟨m' + 1, by omega⟩ else 0) +
         (if d.1 = 2 * j + 4 + 2 * m' ∧ r.1 = m' then A ⟨m' + 2, by omega⟩ else 0) +
         (if d.1 = 2 * j + 4 + 2 * (m' + 1) ∧ r.1 = m' + 1 then A ⟨m' + 3, by omega⟩ else 0))) -
      (∑ r : Fin (m' + 2),
        ((if h : d.1 = 2 * j + 2 * r.1 ∧ 2 * r.1 < m' + 1 then A ⟨2 * r.1, by omega⟩ else 0) +
         (if h : d.1 = 2 * j + 1 + 2 * r.1 ∧ 2 * r.1 + 1 < m' + 1 then A ⟨2 * r.1 + 1, by omega⟩ else 0) +
         (if (d.1 = 2 * j + 1 + m' ∧ 2 * r.1 = m') ∨ (d.1 = 2 * j + 1 + m' ∧ 2 * r.1 + 1 = m') then A ⟨m' + 1, by omega⟩ else 0) +
         (if (d.1 = 2 * j + 2 + m' ∧ 2 * r.1 = m') ∨ (d.1 = 2 * j + 2 + m' ∧ 2 * r.1 + 1 = m') then A ⟨m' + 2, by omega⟩ else 0) +
         (if (d.1 = 2 * j + 3 + m' ∧ 2 * r.1 = m') ∨ (d.1 = 2 * j + 3 + m' ∧ 2 * r.1 + 1 = m') then A ⟨m' + 3, by omega⟩ else 0))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases hrg : 2 * r.1 ≤ d.1 ∧ d.1 - 2 * r.1 < 2 * j + 3 + 2
    · rw [dif_tC hrg, hw0]
      by_cases h2j : 2 * j ≤ d.1 - 2 * r.1
      · rw [if_tC h2j]
        have hcases : (d.1 - 2 * r.1) - 2 * j = 0 ∨ (d.1 - 2 * r.1) - 2 * j = 1 ∨
            (d.1 - 2 * r.1) - 2 * j = 2 ∨ (d.1 - 2 * r.1) - 2 * j = 3 ∨
            (d.1 - 2 * r.1) - 2 * j = 4 := by omega
        rcases hcases with h | h | h | h | h <;> (dsimp only; rw [h])
        · simp only [show d.1 = 2 * j + 2 * r.1 by omega, true_and,
            show ¬ (2 * j + 2 * r.1 = 2 * j + 2 + 2 * m' ∧ r.1 = m') by omega,
            show ¬ (2 * j + 2 * r.1 = 2 * j + 4 + 2 * m' ∧ r.1 = m') by omega,
            show ¬ (2 * j + 2 * r.1 = 2 * j + 4 + 2 * (m' + 1) ∧ r.1 = m' + 1) by omega,
            show ¬ (2 * j + 2 * r.1 = 2 * j + 1 + 2 * r.1 ∧ 2 * r.1 + 1 < m' + 1) by omega,
            show ¬ ((2 * j + 2 * r.1 = 2 * j + 1 + m' ∧ 2 * r.1 = m') ∨ (2 * j + 2 * r.1 = 2 * j + 1 + m' ∧ 2 * r.1 + 1 = m')) by omega,
            show ¬ ((2 * j + 2 * r.1 = 2 * j + 2 + m' ∧ 2 * r.1 = m') ∨ (2 * j + 2 * r.1 = 2 * j + 2 + m' ∧ 2 * r.1 + 1 = m')) by omega,
            show ¬ ((2 * j + 2 * r.1 = 2 * j + 3 + m' ∧ 2 * r.1 = m') ∨ (2 * j + 2 * r.1 = 2 * j + 3 + m' ∧ 2 * r.1 + 1 = m')) by omega,
            ↓reduceIte, ↓reduceDIte, add_zero]
        · simp only [show d.1 = 2 * j + 1 + 2 * r.1 by omega, true_and,
            show ¬ (2 * j + 1 + 2 * r.1 = 2 * j + 2 * r.1 ∧ r.1 < m' + 1) by omega,
            show ¬ (2 * j + 1 + 2 * r.1 = 2 * j + 2 + 2 * m' ∧ r.1 = m') by omega,
            show ¬ (2 * j + 1 + 2 * r.1 = 2 * j + 4 + 2 * m' ∧ r.1 = m') by omega,
            show ¬ (2 * j + 1 + 2 * r.1 = 2 * j + 4 + 2 * (m' + 1) ∧ r.1 = m' + 1) by omega,
            show ¬ (2 * j + 1 + 2 * r.1 = 2 * j + 2 * r.1 ∧ 2 * r.1 < m' + 1) by omega,
            show ((2 * j + 1 + 2 * r.1 = 2 * j + 1 + m' ∧ 2 * r.1 = m') ∨ (2 * j + 1 + 2 * r.1 = 2 * j + 1 + m' ∧ 2 * r.1 + 1 = m')) ↔ 2 * r.1 = m' by omega,
            show ¬ ((2 * j + 1 + 2 * r.1 = 2 * j + 2 + m' ∧ 2 * r.1 = m') ∨ (2 * j + 1 + 2 * r.1 = 2 * j + 2 + m' ∧ 2 * r.1 + 1 = m')) by omega,
            show ¬ ((2 * j + 1 + 2 * r.1 = 2 * j + 3 + m' ∧ 2 * r.1 = m') ∨ (2 * j + 1 + 2 * r.1 = 2 * j + 3 + m' ∧ 2 * r.1 + 1 = m')) by omega,
            ↓reduceIte, ↓reduceDIte, add_zero, zero_add]; try ring
        · simp only [show d.1 = 2 * j + 2 + 2 * r.1 by omega,
            show ¬ (2 * j + 2 + 2 * r.1 = 2 * j + 2 * r.1 ∧ r.1 < m' + 1) by omega,
            show (2 * j + 2 + 2 * r.1 = 2 * j + 2 + 2 * m' ∧ r.1 = m') ↔ r.1 = m' by omega,
            show ¬ (2 * j + 2 + 2 * r.1 = 2 * j + 4 + 2 * m' ∧ r.1 = m') by omega,
            show ¬ (2 * j + 2 + 2 * r.1 = 2 * j + 4 + 2 * (m' + 1) ∧ r.1 = m' + 1) by omega,
            show ¬ (2 * j + 2 + 2 * r.1 = 2 * j + 2 * r.1 ∧ 2 * r.1 < m' + 1) by omega,
            show ¬ (2 * j + 2 + 2 * r.1 = 2 * j + 1 + 2 * r.1 ∧ 2 * r.1 + 1 < m' + 1) by omega,
            show ((2 * j + 2 + 2 * r.1 = 2 * j + 1 + m' ∧ 2 * r.1 = m') ∨ (2 * j + 2 + 2 * r.1 = 2 * j + 1 + m' ∧ 2 * r.1 + 1 = m')) ↔ 2 * r.1 + 1 = m' by omega,
            show ((2 * j + 2 + 2 * r.1 = 2 * j + 2 + m' ∧ 2 * r.1 = m') ∨ (2 * j + 2 + 2 * r.1 = 2 * j + 2 + m' ∧ 2 * r.1 + 1 = m')) ↔ 2 * r.1 = m' by omega,
            show ¬ ((2 * j + 2 + 2 * r.1 = 2 * j + 3 + m' ∧ 2 * r.1 = m') ∨ (2 * j + 2 + 2 * r.1 = 2 * j + 3 + m' ∧ 2 * r.1 + 1 = m')) by omega,
            ↓reduceIte, ↓reduceDIte, add_zero, zero_add]; try ring
        · simp only [show d.1 = 2 * j + 3 + 2 * r.1 by omega,
            show ¬ (2 * j + 3 + 2 * r.1 = 2 * j + 2 * r.1 ∧ r.1 < m' + 1) by omega,
            show ¬ (2 * j + 3 + 2 * r.1 = 2 * j + 2 + 2 * m' ∧ r.1 = m') by omega,
            show ¬ (2 * j + 3 + 2 * r.1 = 2 * j + 4 + 2 * m' ∧ r.1 = m') by omega,
            show ¬ (2 * j + 3 + 2 * r.1 = 2 * j + 4 + 2 * (m' + 1) ∧ r.1 = m' + 1) by omega,
            show ¬ (2 * j + 3 + 2 * r.1 = 2 * j + 2 * r.1 ∧ 2 * r.1 < m' + 1) by omega,
            show ¬ (2 * j + 3 + 2 * r.1 = 2 * j + 1 + 2 * r.1 ∧ 2 * r.1 + 1 < m' + 1) by omega,
            show ¬ ((2 * j + 3 + 2 * r.1 = 2 * j + 1 + m' ∧ 2 * r.1 = m') ∨ (2 * j + 3 + 2 * r.1 = 2 * j + 1 + m' ∧ 2 * r.1 + 1 = m')) by omega,
            show ((2 * j + 3 + 2 * r.1 = 2 * j + 2 + m' ∧ 2 * r.1 = m') ∨ (2 * j + 3 + 2 * r.1 = 2 * j + 2 + m' ∧ 2 * r.1 + 1 = m')) ↔ 2 * r.1 + 1 = m' by omega,
            show ((2 * j + 3 + 2 * r.1 = 2 * j + 3 + m' ∧ 2 * r.1 = m') ∨ (2 * j + 3 + 2 * r.1 = 2 * j + 3 + m' ∧ 2 * r.1 + 1 = m')) ↔ 2 * r.1 = m' by omega,
            ↓reduceIte, ↓reduceDIte, add_zero, zero_add]; try ring
        · simp only [show d.1 = 2 * j + 4 + 2 * r.1 by omega,
            show ¬ (2 * j + 4 + 2 * r.1 = 2 * j + 2 * r.1 ∧ r.1 < m' + 1) by omega,
            show ¬ (2 * j + 4 + 2 * r.1 = 2 * j + 2 + 2 * m' ∧ r.1 = m') by omega,
            show (2 * j + 4 + 2 * r.1 = 2 * j + 4 + 2 * m' ∧ r.1 = m') ↔ r.1 = m' by omega,
            show (2 * j + 4 + 2 * r.1 = 2 * j + 4 + 2 * (m' + 1) ∧ r.1 = m' + 1) ↔ r.1 = m' + 1 by omega,
            show ¬ (2 * j + 4 + 2 * r.1 = 2 * j + 2 * r.1 ∧ 2 * r.1 < m' + 1) by omega,
            show ¬ (2 * j + 4 + 2 * r.1 = 2 * j + 1 + 2 * r.1 ∧ 2 * r.1 + 1 < m' + 1) by omega,
            show ¬ ((2 * j + 4 + 2 * r.1 = 2 * j + 1 + m' ∧ 2 * r.1 = m') ∨ (2 * j + 4 + 2 * r.1 = 2 * j + 1 + m' ∧ 2 * r.1 + 1 = m')) by omega,
            show ¬ ((2 * j + 4 + 2 * r.1 = 2 * j + 2 + m' ∧ 2 * r.1 = m') ∨ (2 * j + 4 + 2 * r.1 = 2 * j + 2 + m' ∧ 2 * r.1 + 1 = m')) by omega,
            show ((2 * j + 4 + 2 * r.1 = 2 * j + 3 + m' ∧ 2 * r.1 = m') ∨ (2 * j + 4 + 2 * r.1 = 2 * j + 3 + m' ∧ 2 * r.1 + 1 = m')) ↔ 2 * r.1 + 1 = m' by omega,
            ↓reduceIte, ↓reduceDIte, add_zero, zero_add]; try ring
      · rw [if_fC h2j]
        simp only [show ¬ (d.1 = 2 * j + 2 * r.1 ∧ r.1 < m' + 1) by omega,
          show ¬ (d.1 = 2 * j + 2 + 2 * m' ∧ r.1 = m') by omega,
          show ¬ (d.1 = 2 * j + 4 + 2 * m' ∧ r.1 = m') by omega,
          show ¬ (d.1 = 2 * j + 4 + 2 * (m' + 1) ∧ r.1 = m' + 1) by omega,
          show ¬ (d.1 = 2 * j + 2 * r.1 ∧ 2 * r.1 < m' + 1) by omega,
          show ¬ (d.1 = 2 * j + 1 + 2 * r.1 ∧ 2 * r.1 + 1 < m' + 1) by omega,
          show ¬ ((d.1 = 2 * j + 1 + m' ∧ 2 * r.1 = m') ∨ (d.1 = 2 * j + 1 + m' ∧ 2 * r.1 + 1 = m')) by omega,
          show ¬ ((d.1 = 2 * j + 2 + m' ∧ 2 * r.1 = m') ∨ (d.1 = 2 * j + 2 + m' ∧ 2 * r.1 + 1 = m')) by omega,
          show ¬ ((d.1 = 2 * j + 3 + m' ∧ 2 * r.1 = m') ∨ (d.1 = 2 * j + 3 + m' ∧ 2 * r.1 + 1 = m')) by omega,
          ↓reduceIte, ↓reduceDIte, add_zero, sub_self]
    · rw [dif_fC hrg]
      simp only [show ¬ (d.1 = 2 * j + 2 * r.1 ∧ r.1 < m' + 1) by omega,
        show ¬ (d.1 = 2 * j + 2 + 2 * m' ∧ r.1 = m') by omega,
        show ¬ (d.1 = 2 * j + 4 + 2 * m' ∧ r.1 = m') by omega,
        show ¬ (d.1 = 2 * j + 4 + 2 * (m' + 1) ∧ r.1 = m' + 1) by omega,
        show ¬ (d.1 = 2 * j + 2 * r.1 ∧ 2 * r.1 < m' + 1) by omega,
        show ¬ (d.1 = 2 * j + 1 + 2 * r.1 ∧ 2 * r.1 + 1 < m' + 1) by omega,
        show ¬ ((d.1 = 2 * j + 1 + m' ∧ 2 * r.1 = m') ∨ (d.1 = 2 * j + 1 + m' ∧ 2 * r.1 + 1 = m')) by omega,
        show ¬ ((d.1 = 2 * j + 2 + m' ∧ 2 * r.1 = m') ∨ (d.1 = 2 * j + 2 + m' ∧ 2 * r.1 + 1 = m')) by omega,
        show ¬ ((d.1 = 2 * j + 3 + m' ∧ 2 * r.1 = m') ∨ (d.1 = 2 * j + 3 + m' ∧ 2 * r.1 + 1 = m')) by omega,
        ↓reduceIte, ↓reduceDIte, add_zero, sub_self]
  rw [hsplit]
  congr 1
  · -- Positive sum = `z^{2j} A(z^2)`
    by_cases h : 2 * j ≤ d.1 ∧ d.1 - 2 * j < 2 * (m' + 3) + 1 ∧ (d.1 - 2 * j) % 2 = 0
    · rw [dif_tC h]
      by_cases h1 : (d.1 - 2 * j) / 2 < m' + 1
      · let r0 : Fin (m' + 2) := ⟨(d.1 - 2 * j) / 2, by omega⟩
        rw [Finset.sum_eq_single r0]
        · rw [dif_tC (by dsimp [r0]; omega), if_fC (by omega), if_fC (by omega), if_fC (by omega)]
          simp [r0]
        · intro r _ hr; rw [dif_fC (fun hc ↦ hr (Fin.ext (by dsimp [r0]; omega))),
            if_fC (by omega), if_fC (by omega), if_fC (by omega)]; simp
        · intro ha; exact absurd (Finset.mem_univ r0) ha
      · by_cases h2 : d.1 = 2 * j + 2 + 2 * m'
        · rw [Finset.sum_eq_single ⟨m', by omega⟩]
          · rw [dif_fC (by omega), if_tC ⟨h2, rfl⟩, if_fC (by omega), if_fC (by omega)]
            simp [show (⟨(d.1 - 2 * j) / 2, by omega⟩ : Fin (m' + 4)) = ⟨m' + 1, by omega⟩ from Fin.ext (by dsimp only; omega)]
          · intro r _ hr; rw [dif_fC (by omega), if_fC (fun hc ↦ hr (Fin.ext hc.2)),
              if_fC (by omega), if_fC (by omega)]; simp
          · intro ha; exact absurd (Finset.mem_univ _) ha
        · by_cases h3 : d.1 = 2 * j + 4 + 2 * m'
          · rw [Finset.sum_eq_single ⟨m', by omega⟩]
            · rw [dif_fC (by omega), if_fC (by omega), if_tC ⟨h3, rfl⟩, if_fC (by omega)]
              simp [show (⟨(d.1 - 2 * j) / 2, by omega⟩ : Fin (m' + 4)) = ⟨m' + 2, by omega⟩ from Fin.ext (by dsimp only; omega)]
            · intro r _ hr; rw [dif_fC (by omega), if_fC (by omega),
                if_fC (fun hc ↦ hr (Fin.ext hc.2)), if_fC (by omega)]; simp
            · intro ha; exact absurd (Finset.mem_univ _) ha
          · have h4 : d.1 = 2 * j + 4 + 2 * (m' + 1) := by omega
            rw [Finset.sum_eq_single (Fin.last (m' + 1))]
            · rw [dif_fC (by simp), if_fC (by omega), if_fC (by omega), if_tC ⟨h4, rfl⟩]
              simp [show (⟨(d.1 - 2 * j) / 2, by omega⟩ : Fin (m' + 4)) = ⟨m' + 3, by omega⟩ from Fin.ext (by dsimp only; omega)]
            · intro r _ hr; rw [dif_fC (by omega), if_fC (by omega), if_fC (by omega),
                if_fC (fun hc ↦ hr (Fin.ext (by simp [hc.2])))]; simp
            · intro ha; exact absurd (Finset.mem_univ _) ha
    · rw [dif_fC h]
      exact Finset.sum_eq_zero fun r _ ↦ by split_ifs <;> first | omega | simp
  · -- Negative sum = `z^{2j} A(z)`
    by_cases h : 2 * j ≤ d.1 ∧ d.1 - 2 * j < m' + 3 + 1
    · rw [dif_tC h]
      by_cases h1 : d.1 - 2 * j < m' + 1
      · let r0 : Fin (m' + 2) := ⟨(d.1 - 2 * j) / 2, by omega⟩
        rw [Finset.sum_eq_single r0]
        · by_cases hmod : (d.1 - 2 * j) % 2 = 0
          · rw [dif_tC (by dsimp [r0]; omega), dif_fC (by dsimp [r0]; omega),
              if_fC (by omega), if_fC (by omega), if_fC (by omega)]
            simp only [add_zero]; exact congrArg A (Fin.ext (by dsimp [r0]; omega))
          · rw [dif_fC (by dsimp [r0]; omega), dif_tC (by dsimp [r0]; omega),
              if_fC (by omega), if_fC (by omega), if_fC (by omega)]
            simp only [zero_add, add_zero]; exact congrArg A (Fin.ext (by dsimp [r0]; omega))
        · intro r _ hr
          rw [dif_fC (fun hc ↦ hr (Fin.ext (by dsimp [r0]; omega))),
            dif_fC (fun hc ↦ hr (Fin.ext (by dsimp [r0]; omega))),
            if_fC (by omega), if_fC (by omega), if_fC (by omega)]; simp
        · intro ha; exact absurd (Finset.mem_univ r0) ha
      · let r0 : Fin (m' + 2) := ⟨m' / 2, by omega⟩
        have hpar : 2 * r0.1 = m' ∨ 2 * r0.1 + 1 = m' := by dsimp [r0]; omega
        rw [Finset.sum_eq_single r0]
        · have hd123 : d.1 = 2 * j + 1 + m' ∨ d.1 = 2 * j + 2 + m' ∨ d.1 = 2 * j + 3 + m' := by omega
          rcases hd123 with hd1 | hd2 | hd3
          · rw [dif_fC (by omega), dif_fC (by omega),
              if_tC (by rcases hpar with hp | hp; exact Or.inl ⟨hd1, hp⟩; exact Or.inr ⟨hd1, hp⟩),
              if_fC (by omega), if_fC (by omega)]
            simp only [zero_add, add_zero]; exact congrArg A (Fin.ext (by dsimp only; omega))
          · rw [dif_fC (by omega), dif_fC (by omega), if_fC (by omega),
              if_tC (by rcases hpar with hp | hp; exact Or.inl ⟨hd2, hp⟩; exact Or.inr ⟨hd2, hp⟩),
              if_fC (by omega)]
            simp only [zero_add, add_zero]; exact congrArg A (Fin.ext (by dsimp only; omega))
          · rw [dif_fC (by omega), dif_fC (by omega), if_fC (by omega), if_fC (by omega),
              if_tC (by rcases hpar with hp | hp; exact Or.inl ⟨hd3, hp⟩; exact Or.inr ⟨hd3, hp⟩)]
            simp only [zero_add]; exact congrArg A (Fin.ext (by dsimp only; omega))
        · intro r _ hr
          have hne : ¬ (2 * r.1 = m') ∧ ¬ (2 * r.1 + 1 = m') :=
            ⟨fun hc ↦ hr (Fin.ext (by dsimp [r0]; omega)), fun hc ↦ hr (Fin.ext (by dsimp [r0]; omega))⟩
          rw [dif_fC (by omega), dif_fC (by omega),
            if_fC (by intro hc; rcases hc with hc | hc; exact hne.1 hc.2; exact hne.2 hc.2),
            if_fC (by intro hc; rcases hc with hc | hc; exact hne.1 hc.2; exact hne.2 hc.2),
            if_fC (by intro hc; rcases hc with hc | hc; exact hne.1 hc.2; exact hne.2 hc.2)]; simp
        · intro ha; exact absurd (Finset.mem_univ r0) ha
    · rw [dif_fC h]
      exact Finset.sum_eq_zero fun r _ ↦ by split_ifs <;> first | omega | simp

/-- Exact Layer-F twist of `gCoreP_aP R i j A`: equals `z^{2j} A(z^2) - z^{2j} A(z)` for all `i, j`! -/
lemma twist_F_aP (i j : ℕ) (A : Fin (i + 1) → R) (d : Fin (2 * (i + j) + 1)) :
    gCorePTwist R i j (gCoreP_aP R i j A) d =
      (if h : 2 * j ≤ d.1 ∧ d.1 - 2 * j < 2 * i + 1 ∧ (d.1 - 2 * j) % 2 = 0 then
        A ⟨(d.1 - 2 * j) / 2, by omega⟩ else 0) -
      (if h : 2 * j ≤ d.1 ∧ d.1 - 2 * j < i + 1 then A ⟨d.1 - 2 * j, h.2⟩ else 0) := by
  let aP := ((gAPBPSDR R i j).i 1 (fun _ ↦ (A, 0))).1
  have hbP_zero : ((gAPBPSDR R i j).i 1 (fun _ ↦ (A, 0))).2 = 0 := by
    refine Prod.ext (funext fun h ↦ funext fun k ↦ funext fun u ↦ ?_)
      (funext fun h ↦ funext fun k ↦ funext fun u ↦ ?_)
    · have hi : (KronKind.pPrimeKind i).deg = 0 := by
        have := h.down; rcases i with _ | _ | _ | _ <;> dsimp [KronKind.pPrimeKind, KronKind.deg] at * <;> omega
      rw [(gAPBPSDR_i_eval R i j A 0).2 hi k u]
      rcases i with _ | _ | _ | _
      · dsimp only; split_ifs <;> rfl
      · dsimp only; split_ifs <;> rfl
      · rfl
      · dsimp [KronKind.pPrimeKind, KronKind.deg] at hi; omega
    · rcases i with _ | _ | _ | m'
      · exfalso; have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega
      · exfalso; have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega
      · exfalso; have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega
      · rw [(gAPBPSDR_i_eval_ge3 R m' j A 0).2 k u]; split_ifs <;> simp <;> rfl
  have hcp_eq : gCoreP_aP R i j A = (0, ((0, ((aP, 0), 0)), 0)) := by
    dsimp only [gCoreP_aP, aP]; rw [← hbP_zero]
  rw [hcp_eq]
  rcases i with _ | _ | _ | m'
  · -- i = 0, 1, 2 share the same `abv 0` vanishing setup
    let cp : GCorePX R 0 j 1 := (0, ((0, ((aP, 0), 0)), 0))
    let f : P1Var0 R 0 j 1 := gBlocksToP1Var R 0 j 1 ((0, 0), (0, cp))
    have hV : p1VVal f = 0 := p1VVal_gCoreP_zero R cp rfl rfl rfl rfl
    have ha2_0 : aP.2 = 0 := funext fun h ↦ by have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at this; omega
    have hAne : ∀ (l : P1Label) (hl0 : l.isPin = false), (∀ k, l ≠ .abv 0 k) →
        ∀ x, p1AVal f (pA R (withPin := false) l hl0) x = 0 := fun l hl0 ha x ↦
      p1AVal_gCoreP_zero_of_label R cp l hl0
        ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl,
         fun k h ↦ absurd h (ha k), fun _ _ ↦ ha2_0, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
         fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl⟩ x
    have hab := p1AVal_gCoreP_ab_vecs R (i := 0) (j := j) aP 0
    have hev := gAPBPSDR_i_eval R 0 j A 0
    have h_eVec_t : ∀ c : R, ((graphRaw R j).labelEnd .t (c • eVec R j) 5).1 0 = c := fun c ↦ by
      rw [map_smul, graphRaw_t_eVec, Pi.smul_apply, hVec, singleV_apply_self]; simp
    have h_eVec_g : ∀ c : R, ((graphRaw R j).labelEnd .g (c • eVec R j) 5).1 0 = c := fun c ↦ by
      rw [map_smul, graphRaw_g_eVec, Pi.smul_apply, hVec, singleV_apply_self]; simp
    have h71_0 : ∀ x, p1AVal (p1VarD f) (ar7_1 R) x = 0 := fun x ↦ by
      have h0 : p1AVal (p1VarD f) (pA R .rel7_1 rfl) = 0 := by
        apply p1AVal_d_eq_zero_of_v_and_bdry R f ⟨.rel7_1, rfl⟩
        · intro y; rw [hV]; simp
        · intro y
          have hdot : ∀ z, p1AVal f (dot3 R (ab R) (at_ R) (aq0 R)) z = 0 := fun z ↦
            p1AVal_dot3_zeroC R f (ab R) (at_ R) (aq0 R)
              (fun k w ↦ hAne (.abv 1 k) rfl (by intro _ h; cases h) w) (hAne .t rfl (by intro _ h; cases h))
              (fun k w ↦ hAne (.q 0 k) rfl (by intro _ h; cases h) w) z
          have hpb : ∀ (p : pathAlgebra R (P1V false)), (p = pb0 R ∨ p = pb1 R ∨ p = aN R) →
              ∀ k, p1AVal f (p * ag R * aq1 R k) y = 0 := by
            rintro p (rfl | rfl | rfl) k
            · exact p1AVal_mul_zero_both R f _ _ (fun z ↦ p1AVal_mul_zero_both R f _ _ (fun w ↦ p1AVal_mul_zero_both R f _ _ (fun t ↦ p1AVal_mul_zero_both R f _ _ (hAne .h1 rfl (by intro _ h; cases h)) (hAne (.kron 1 true) rfl (by intro _ h; cases h)) t) (hAne (.abv 1 0) rfl (by intro _ h; cases h)) w) (hAne .g rfl (by intro _ h; cases h)) z) (hAne (.q 1 k) rfl (by intro _ h; cases h)) y
            · exact p1AVal_mul_zero_both R f _ _ (fun z ↦ p1AVal_mul_zero_both R f _ _ (fun w ↦ p1AVal_mul_zero_both R f _ _ (fun t ↦ p1AVal_mul_zero_both R f _ _ (hAne .h1 rfl (by intro _ h; cases h)) (hAne (.kron 1 true) rfl (by intro _ h; cases h)) t) (hAne (.abv 1 1) rfl (by intro _ h; cases h)) w) (hAne .g rfl (by intro _ h; cases h)) z) (hAne (.q 1 k) rfl (by intro _ h; cases h)) y
            · exact p1AVal_mul_zero_both R f _ _ (fun z ↦ p1AVal_mul_zero_both R f _ _ (hAne (.mn 1) rfl (by intro _ h; cases h)) (hAne .g rfl (by intro _ h; cases h)) z) (hAne (.q 1 k) rfl (by intro _ h; cases h)) y
          dsimp only [p1LabelBoundary]; rw [p1AVal_add_path, p1AVal_add_path, p1AVal_sub_path,
            p1AVal_mul_zero_both R f _ _ (hAne .iota1 rfl (by intro _ h; cases h)) hdot,
            hpb _ (Or.inl rfl), hpb _ (Or.inr (Or.inl rfl)), hpb _ (Or.inr (Or.inr rfl))]; abel
      rw [h0]; rfl
    have hiota1_0 : ∀ x, p1AVal (p1VarD f) (aiota1 R) x = 0 := fun x ↦ by
      have h0 : p1AVal (p1VarD f) (pA R .iota1 rfl) = 0 :=
        p1AVal_d_eq_zero_of_v_and_bdry R f ⟨.iota1, rfl⟩ (fun y ↦ by rw [hV]; simp) (fun y ↦ p1AVal_zero_path R f y)
      rw [h0]; rfl
    have hr6 : ∀ k : Fin 3, (p1AVal (p1VarD f) (ar6 R k) (pSrcVec1 R 0 0) 5).1 0 = 0 := fun k ↦ by
      rw [p1AVal_d_pA R f (.rel6 k) rfl (pSrcVec1_mem_deg0C R 0 (by decide) 0), hV]
      simp only [LinearMap.zero_apply, map_zero, sub_self, zero_add, gradedSign_smul_eq,
        Int.negOnePow_one, Int.negOnePow_zero, one_smul]
      have hi1 : (graphRaw R 0).labelEnd .iota1 (pSrcVec1 R 0 0) = ppSrcVec R 0 0 + oSrcVec R 0 1 :=
        (graphRaw_iota1_pa_on_pSrcVec1 R 0 (Or.inl rfl)).1
      have hpa : ((graphRaw R 0).action false (pA R .h1 rfl * pA R (.kron 1 true) rfl)).unop (pSrcVec1 R 0 0) = ppSrcVec R 0 0 :=
        (graphRaw_iota1_pa_on_pSrcVec1 R 0 (Or.inl rfl)).2
      have hiota_a : ∀ m : Fin 3, (p1AVal f (aiota1 R * (aa R m - av R m) * at_ R) (pSrcVec1 R 0 0) 5).1 0 =
          if m.1 = 0 then A 0 else 0 := fun m ↦ by
        rw [p1AVal_mul_right_zero R f _ _ (hAne .t rfl (by intro _ h; cases h)),
          p1AVal_mul_left_zero R f _ _ (hAne .iota1 rfl (by intro _ h; cases h)),
          act_pAC, act_pAC, hi1, p1AVal_sub_path, hAne (.abv 2 m) rfl (by intro _ h; cases h), sub_zero,
          map_add, hab.2.2.1, add_zero, hab.1, dif_tC rfl, hev.1 rfl m 0, h_eVec_t]; rfl
      have hpa_a : ∀ m : Fin 3, (p1AVal f (ah1 R * xR R * aa R m * ag R) (pSrcVec1 R 0 0) 5).1 0 =
          if m.1 = 0 then A 0 else 0 := fun m ↦ by
        rw [p1AVal_mul_right_zero R f _ _ (hAne .g rfl (by intro _ h; cases h)),
          p1AVal_mul_left_zero R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _ (hAne .h1 rfl (by intro _ h; cases h)) (hAne (.kron 1 true) rfl (by intro _ h; cases h)) y),
          act_pAC, hpa, hab.1, dif_tC rfl, hev.1 rfl m 0, h_eVec_g]; rfl
      fin_cases k
      · dsimp only [p1LabelBoundary, pa0]; rw [p1AVal_sub_path, Units.neg_smul, one_smul, Pi.neg_apply,
          Prod.fst_neg, Pi.neg_apply, Pi.sub_apply, Prod.fst_sub, Pi.sub_apply, hiota_a 0, hpa_a 0, sub_self, neg_zero]
      · dsimp only [p1LabelBoundary]; rw [p1AVal_add_path,
          p1AVal_mul_zero_both R f _ _ (hAne (.mn 0) rfl (by intro _ h; cases h)) (hAne .g rfl (by intro _ h; cases h)),
          add_zero, Units.neg_smul, one_smul, Pi.neg_apply, Prod.fst_neg, Pi.neg_apply, hiota_a 1]; simp
      · dsimp only [p1LabelBoundary, pa1]; rw [p1AVal_sub_path, Units.neg_smul, one_smul, Pi.neg_apply,
          Prod.fst_neg, Pi.neg_apply, Pi.sub_apply, Prod.fst_sub, Pi.sub_apply, hiota_a 2, hpa_a 1]; simp
    have hrhs : (if h : 2 * j ≤ d.1 ∧ d.1 - 2 * j < 2 * 0 + 1 ∧ (d.1 - 2 * j) % 2 = 0 then
        A ⟨(d.1 - 2 * j) / 2, by omega⟩ else 0) -
        (if h : 2 * j ≤ d.1 ∧ d.1 - 2 * j < 0 + 1 then A ⟨d.1 - 2 * j, h.2⟩ else 0) = 0 := by
      by_cases h : d.1 = 2 * j
      · rw [dif_tC (by omega), dif_tC (by omega)]
        rw [show (⟨(d.1 - 2 * j) / 2, by omega⟩ : Fin 1) = ⟨d.1 - 2 * j, by omega⟩ from Fin.ext (by dsimp only; omega), sub_self]
      · rw [dif_fC (by omega), dif_fC (by omega), sub_self]
    rw [hrhs]
    have hf0 := fSDR_p_δ_le1_of_rel6 R (Or.inl rfl) (gCorePRest R 0 j cp) d
      (fun x ↦ by rw [restToP1Var_gCorePRest]; exact h71_0 x)
      (fun x ↦ by rw [restToP1Var_gCorePRest]; exact hiota1_0 x)
    rw [gCorePTwist, hf0]; simp only [restToP1Var_gCorePRest]
    split_ifs <;> [exact hr6 _; rfl]
  · -- i = 1
    let cp : GCorePX R 1 j 1 := (0, ((0, ((aP, 0), 0)), 0))
    let f : P1Var0 R 1 j 1 := gBlocksToP1Var R 1 j 1 ((0, 0), (0, cp))
    have hV : p1VVal f = 0 := p1VVal_gCoreP_zero R cp rfl rfl rfl rfl
    have ha2_0 : aP.2 = 0 := funext fun h ↦ by have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at this; omega
    have hAne : ∀ (l : P1Label) (hl0 : l.isPin = false), (∀ k, l ≠ .abv 0 k) →
        ∀ x, p1AVal f (pA R (withPin := false) l hl0) x = 0 := fun l hl0 ha x ↦
      p1AVal_gCoreP_zero_of_label R cp l hl0
        ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl,
         fun k h ↦ absurd h (ha k), fun _ _ ↦ ha2_0, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
         fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl⟩ x
    have hab := p1AVal_gCoreP_ab_vecs R (i := 1) (j := j) aP 0
    have hev := gAPBPSDR_i_eval R 1 j A 0
    have h_eVec_t : ∀ c : R, ((graphRaw R j).labelEnd .t (c • eVec R j) 5).1 0 = c := fun c ↦ by
      rw [map_smul, graphRaw_t_eVec, Pi.smul_apply, hVec, singleV_apply_self]; simp
    have h_eVec_g : ∀ c : R, ((graphRaw R j).labelEnd .g (c • eVec R j) 5).1 0 = c := fun c ↦ by
      rw [map_smul, graphRaw_g_eVec, Pi.smul_apply, hVec, singleV_apply_self]; simp
    have h71_0 : ∀ x, p1AVal (p1VarD f) (ar7_1 R) x = 0 := fun x ↦ by
      have h0 : p1AVal (p1VarD f) (pA R .rel7_1 rfl) = 0 := by
        apply p1AVal_d_eq_zero_of_v_and_bdry R f ⟨.rel7_1, rfl⟩
        · intro y; rw [hV]; simp
        · intro y
          have hdot : ∀ z, p1AVal f (dot3 R (ab R) (at_ R) (aq0 R)) z = 0 := fun z ↦
            p1AVal_dot3_zeroC R f (ab R) (at_ R) (aq0 R)
              (fun k w ↦ hAne (.abv 1 k) rfl (by intro _ h; cases h) w) (hAne .t rfl (by intro _ h; cases h))
              (fun k w ↦ hAne (.q 0 k) rfl (by intro _ h; cases h) w) z
          have hpb : ∀ (p : pathAlgebra R (P1V false)), (p = pb0 R ∨ p = pb1 R ∨ p = aN R) →
              ∀ k, p1AVal f (p * ag R * aq1 R k) y = 0 := by
            rintro p (rfl | rfl | rfl) k
            · exact p1AVal_mul_zero_both R f _ _ (fun z ↦ p1AVal_mul_zero_both R f _ _ (fun w ↦ p1AVal_mul_zero_both R f _ _ (fun t ↦ p1AVal_mul_zero_both R f _ _ (hAne .h1 rfl (by intro _ h; cases h)) (hAne (.kron 1 true) rfl (by intro _ h; cases h)) t) (hAne (.abv 1 0) rfl (by intro _ h; cases h)) w) (hAne .g rfl (by intro _ h; cases h)) z) (hAne (.q 1 k) rfl (by intro _ h; cases h)) y
            · exact p1AVal_mul_zero_both R f _ _ (fun z ↦ p1AVal_mul_zero_both R f _ _ (fun w ↦ p1AVal_mul_zero_both R f _ _ (fun t ↦ p1AVal_mul_zero_both R f _ _ (hAne .h1 rfl (by intro _ h; cases h)) (hAne (.kron 1 true) rfl (by intro _ h; cases h)) t) (hAne (.abv 1 1) rfl (by intro _ h; cases h)) w) (hAne .g rfl (by intro _ h; cases h)) z) (hAne (.q 1 k) rfl (by intro _ h; cases h)) y
            · exact p1AVal_mul_zero_both R f _ _ (fun z ↦ p1AVal_mul_zero_both R f _ _ (hAne (.mn 1) rfl (by intro _ h; cases h)) (hAne .g rfl (by intro _ h; cases h)) z) (hAne (.q 1 k) rfl (by intro _ h; cases h)) y
          dsimp only [p1LabelBoundary]; rw [p1AVal_add_path, p1AVal_add_path, p1AVal_sub_path,
            p1AVal_mul_zero_both R f _ _ (hAne .iota1 rfl (by intro _ h; cases h)) hdot,
            hpb _ (Or.inl rfl), hpb _ (Or.inr (Or.inl rfl)), hpb _ (Or.inr (Or.inr rfl))]; abel
      rw [h0]; rfl
    have hiota1_0 : ∀ x, p1AVal (p1VarD f) (aiota1 R) x = 0 := fun x ↦ by
      have h0 : p1AVal (p1VarD f) (pA R .iota1 rfl) = 0 :=
        p1AVal_d_eq_zero_of_v_and_bdry R f ⟨.iota1, rfl⟩ (fun y ↦ by rw [hV]; simp) (fun y ↦ p1AVal_zero_path R f y)
      rw [h0]; rfl
    have hr6 : ∀ k : Fin 3, (p1AVal (p1VarD f) (ar6 R k) (pSrcVec1 R 1 0) 5).1 0 =
        match k with | 0 => 0 | 1 => -(A 1) | 2 => A 1 := fun k ↦ by
      rw [p1AVal_d_pA R f (.rel6 k) rfl (pSrcVec1_mem_deg0C R 1 (by decide) 0), hV]
      simp only [LinearMap.zero_apply, map_zero, sub_self, zero_add, gradedSign_smul_eq,
        Int.negOnePow_one, Int.negOnePow_zero, one_smul]
      have hi1 : (graphRaw R 1).labelEnd .iota1 (pSrcVec1 R 1 0) = ppSrcVec R 1 0 + oSrcVec R 1 1 :=
        (graphRaw_iota1_pa_on_pSrcVec1 R 1 (Or.inr rfl)).1
      have hpa : ((graphRaw R 1).action false (pA R .h1 rfl * pA R (.kron 1 true) rfl)).unop (pSrcVec1 R 1 0) = ppSrcVec R 1 0 :=
        (graphRaw_iota1_pa_on_pSrcVec1 R 1 (Or.inr rfl)).2
      have hiota_a : ∀ m : Fin 3, (p1AVal f (aiota1 R * (aa R m - av R m) * at_ R) (pSrcVec1 R 1 0) 5).1 0 =
          if h : m.1 < 2 then A ⟨m.1, h⟩ else 0 := fun m ↦ by
        rw [p1AVal_mul_right_zero R f _ _ (hAne .t rfl (by intro _ h; cases h)),
          p1AVal_mul_left_zero R f _ _ (hAne .iota1 rfl (by intro _ h; cases h)),
          act_pAC, act_pAC, hi1, p1AVal_sub_path, hAne (.abv 2 m) rfl (by intro _ h; cases h), sub_zero,
          map_add, hab.2.2.1, add_zero, hab.1, dif_tC rfl, hev.1 rfl m 0, h_eVec_t]
        dsimp only
        by_cases hm : m.1 < 2
        · rw [dif_tC (by simp; omega), dif_tC hm]; exact congrArg A (Fin.ext (by simp))
        · rw [dif_fC (by simp; omega), dif_fC hm]
      have hpa_a : ∀ m : Fin 3, (p1AVal f (ah1 R * xR R * aa R m * ag R) (pSrcVec1 R 1 0) 5).1 0 =
          if h : m.1 < 2 then A ⟨m.1, h⟩ else 0 := fun m ↦ by
        rw [p1AVal_mul_right_zero R f _ _ (hAne .g rfl (by intro _ h; cases h)),
          p1AVal_mul_left_zero R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _ (hAne .h1 rfl (by intro _ h; cases h)) (hAne (.kron 1 true) rfl (by intro _ h; cases h)) y),
          act_pAC, hpa, hab.1, dif_tC rfl, hev.1 rfl m 0, h_eVec_g]
        dsimp only
        by_cases hm : m.1 < 2
        · rw [dif_tC (by simp; omega), dif_tC hm]; exact congrArg A (Fin.ext (by simp))
        · rw [dif_fC (by simp; omega), dif_fC hm]
      fin_cases k
      · dsimp only [p1LabelBoundary, pa0]; rw [p1AVal_sub_path, Units.neg_smul, one_smul, Pi.neg_apply,
          Prod.fst_neg, Pi.neg_apply, Pi.sub_apply, Prod.fst_sub, Pi.sub_apply, hiota_a 0, hpa_a 0, sub_self, neg_zero]
      · dsimp only [p1LabelBoundary]; rw [p1AVal_add_path,
          p1AVal_mul_zero_both R f _ _ (hAne (.mn 0) rfl (by intro _ h; cases h)) (hAne .g rfl (by intro _ h; cases h)),
          add_zero, Units.neg_smul, one_smul, Pi.neg_apply, Prod.fst_neg, Pi.neg_apply, hiota_a 1]; simp
      · dsimp only [p1LabelBoundary, pa1]; rw [p1AVal_sub_path, Units.neg_smul, one_smul, Pi.neg_apply,
          Prod.fst_neg, Pi.neg_apply, Pi.sub_apply, Prod.fst_sub, Pi.sub_apply, hiota_a 2, hpa_a 1]; simp
    have hmatch : (if h : 2 * j ≤ d.1 then
        (match (⟨d.1 - 2 * j, by omega⟩ : Fin 3) with | 0 => (0 : R) | 1 => -(A 1) | 2 => A 1) else 0) =
        (if h : 2 * j ≤ d.1 ∧ d.1 - 2 * j < 2 * 1 + 1 ∧ (d.1 - 2 * j) % 2 = 0 then
          A ⟨(d.1 - 2 * j) / 2, by omega⟩ else 0) -
        (if h : 2 * j ≤ d.1 ∧ d.1 - 2 * j < 1 + 1 then A ⟨d.1 - 2 * j, h.2⟩ else 0) := by
      by_cases h0 : d.1 = 2 * j
      · rw [dif_tC (by omega), dif_tC (by omega), dif_tC (by omega)]
        rw [show (⟨d.1 - 2 * j, by omega⟩ : Fin 3) = 0 from Fin.ext (by dsimp only; omega)]
        simp [show (⟨(d.1 - 2 * j) / 2, by omega⟩ : Fin 2) = ⟨d.1 - 2 * j, by omega⟩ from Fin.ext (by dsimp only; omega)]
      · by_cases h1 : d.1 = 2 * j + 1
        · rw [dif_tC (by omega), dif_fC (by omega), dif_tC (by omega)]
          rw [show (⟨d.1 - 2 * j, by omega⟩ : Fin 3) = 1 from Fin.ext (by dsimp only; omega)]
          simp [show (⟨d.1 - 2 * j, by omega⟩ : Fin 2) = 1 from Fin.ext (by dsimp only; omega)]
        · by_cases h2 : d.1 = 2 * j + 2
          · rw [dif_tC (by omega), dif_tC (by omega), dif_fC (by omega)]
            rw [show (⟨d.1 - 2 * j, by omega⟩ : Fin 3) = 2 from Fin.ext (by dsimp only; omega)]
            simp [show (⟨(d.1 - 2 * j) / 2, by omega⟩ : Fin 2) = 1 from Fin.ext (by dsimp only; omega)]
          · rw [dif_fC (by have := d.2; omega), dif_fC (by omega), dif_fC (by omega), sub_self]
    have hf1 := fSDR_p_δ_le1_of_rel6 R (Or.inr rfl) (gCorePRest R 1 j cp) d
      (fun x ↦ by rw [restToP1Var_gCorePRest]; exact h71_0 x)
      (fun x ↦ by rw [restToP1Var_gCorePRest]; exact hiota1_0 x)
    rw [gCorePTwist, hf1]; simp only [restToP1Var_gCorePRest]
    rw [← hmatch]; by_cases h2j : 2 * j ≤ d.1
    · rw [dif_tC h2j, dif_tC h2j]; exact hr6 _
    · rw [dif_fC h2j, dif_fC h2j]
  · -- i = 2
    let cp : GCorePX R 2 j 1 := (0, ((0, ((aP, 0), 0)), 0))
    let f : P1Var0 R 2 j 1 := gBlocksToP1Var R 2 j 1 ((0, 0), (0, cp))
    have hV : p1VVal f = 0 := p1VVal_gCoreP_zero R cp rfl rfl rfl rfl
    have ha2_0 : aP.2 = 0 := funext fun h ↦ by have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at this; omega
    have hAne : ∀ (l : P1Label) (hl0 : l.isPin = false), (∀ k, l ≠ .abv 0 k) →
        ∀ x, p1AVal f (pA R (withPin := false) l hl0) x = 0 := fun l hl0 ha x ↦
      p1AVal_gCoreP_zero_of_label R cp l hl0
        ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl,
         fun k h ↦ absurd h (ha k), fun _ _ ↦ ha2_0, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
         fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl⟩ x
    have hab := p1AVal_gCoreP_ab_vecs R (i := 2) (j := j) aP 0
    have hev := gAPBPSDR_i_eval R 2 j A 0
    have h_eVec_t : ∀ c : R, ((graphRaw R j).labelEnd .t (c • eVec R j) 5).1 0 = c := fun c ↦ by
      rw [map_smul, graphRaw_t_eVec, Pi.smul_apply, hVec, singleV_apply_self]; simp
    have h_eVec_g : ∀ c : R, ((graphRaw R j).labelEnd .g (c • eVec R j) 5).1 0 = c := fun c ↦ by
      rw [map_smul, graphRaw_g_eVec, Pi.smul_apply, hVec, singleV_apply_self]; simp
    have ⟨hiota_all, _, hrel7S_0⟩ := p1AVal_d_rel7_iota_zero_of_no_bq R f hV
      (fun l hl0 ha _ ↦ hAne l hl0 ha)
    have hiota_0 : ∀ (l : P1Label) (hl0 : l.isPin = false),
        (l = .iotaR0 ∨ l = .iotaRX ∨ l = .iotaRY) →
        ∀ x, p1AVal (p1VarD f) (pA R (withPin := false) l hl0) x = 0 :=
      fun l hl0 hl ↦ hiota_all l hl0 (Or.inr hl)
    have hr6S : ∀ k : Fin 5, (p1AVal (p1VarD f) (pA R (.rel6S k) rfl) (pSrcVec0 R 2 0) 5).1 0 =
        match k with | 0 => 0 | 1 => -(A 1) | 2 => 0 | 3 => -(A 2) | 4 => A 2 - A 1 := fun k ↦ by
      rw [p1AVal_d_pA R f (.rel6S k) rfl (pSrcVec0_mem_deg1C R 0 0), hV]
      simp only [LinearMap.zero_apply, map_zero, sub_self, zero_add, gradedSign_smul_eq,
        Int.negOnePow_one, Units.neg_smul, one_smul, neg_neg]
      have hops := graphRaw_src0_ops R 0 0
      dsimp only at hops
      have hsub_eval : ∀ (m : Fin 3) (x : (graphRaw R 2).Carrier),
          p1AVal f (aa R m - av R m) x = p1AVal f (pA R (.abv 0 m) rfl) x := fun m x ↦ by
        rw [p1AVal_sub_path, hAne (.abv 2 m) rfl (by intro _ h; cases h), sub_zero]
      have hsubR0 : ∀ m y, p1AVal f (aaR R m - avR R m) y = 0 := fun m y ↦ by
        rw [p1AVal_sub_path, hAne (.abvR 0 m) rfl (by intro _ h; cases h), hAne (.abvR 2 m) rfl (by intro _ h; cases h), sub_self]
      have hR0 : ∀ m : Fin 3, p1AVal f (aiotaR0 R * (aa R m - av R m) * at_ R) (pSrcVec0 R 2 0) = 0 := fun m ↦ by
        rw [p1AVal_mul_right_zero R f _ _ (hAne .t rfl (by intro _ h; cases h)),
          p1AVal_mul_left_zero R f _ _ (hAne .iotaR0 rfl (by intro _ h; cases h)),
          act_pAC, act_pAC, hops.1, hsub_eval, hab.2.2.1, map_zero]
      have hRX : ∀ m : Fin 3, p1AVal f (aiotaRX R * (aa R m - av R m) * at_ R) (pSrcVec0 R 2 0) = 0 := fun m ↦ by
        rw [p1AVal_mul_right_zero R f _ _ (hAne .t rfl (by intro _ h; cases h)),
          p1AVal_mul_left_zero R f _ _ (hAne .iotaRX rfl (by intro _ h; cases h)),
          act_pAC, act_pAC, hops.2.2.1, map_zero, map_zero]
      have h00 : ∀ m : Fin 4, p1AVal f (aiota00 R * (aaR R m - avR R m) * at_ R) (pSrcVec0 R 2 0) = 0 := fun m ↦
        p1AVal_mul_zero_both R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _ (hAne .iota00 rfl (by intro _ h; cases h)) (hsubR0 m) y)
          (hAne .t rfl (by intro _ h; cases h)) _
      have h01 : ∀ m : Fin 4, p1AVal f (aiota01 R * (aaR R m - avR R m) * at_ R) (pSrcVec0 R 2 0) = 0 := fun m ↦
        p1AVal_mul_zero_both R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _ (hAne .iota01 rfl (by intro _ h; cases h)) (hsubR0 m) y)
          (hAne .t rfl (by intro _ h; cases h)) _
      have hRY : ∀ m : Fin 3, (p1AVal f (aiotaRY R * (aa R m - av R m) * at_ R) (pSrcVec0 R 2 0) 5).1 0 = -(A m) := fun m ↦ by
        rw [p1AVal_mul_right_zero R f _ _ (hAne .t rfl (by intro _ h; cases h)),
          p1AVal_mul_left_zero R f _ _ (hAne .iotaRY rfl (by intro _ h; cases h)),
          act_pAC, act_pAC, hops.2.1, hsub_eval, map_neg, hab.1, dif_tC rfl, hev.1 rfl m 0, map_neg,
          Pi.neg_apply, Prod.fst_neg, Pi.neg_apply, h_eVec_t]
      have hspa0 : (p1AVal f (spa0 R * ag R) (pSrcVec0 R 2 0) 5).1 0 = A 0 := by
        dsimp only [spa0]; rw [p1AVal_mul_right_zero R f _ _ (hAne .g rfl (by intro _ h; cases h)),
          p1AVal_add_path,
          p1AVal_mul_left_zero R f _ _ (hAne .h0 rfl (by intro _ h; cases h)),
          p1AVal_mul_zero_both R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _ (hAne (.kron 0 true) rfl (by intro _ h; cases h)) (hAne .h1 rfl (by intro _ h; cases h)) y) (hAne (.abvR 0 0) rfl (by intro _ h; cases h)),
          add_zero, act_pAC, act_pAC, hops.2.2.2.2.2.1, hab.1, dif_tC rfl, hev.1 rfl 0 0, h_eVec_g]
      have hspa1 : (p1AVal f (spa1 R * ag R) (pSrcVec0 R 2 0) 5).1 0 = -(A 1) := by
        dsimp only [spa1]; rw [p1AVal_mul_right_zero R f _ _ (hAne .g rfl (by intro _ h; cases h)),
          p1AVal_add_path, p1AVal_neg_path,
          p1AVal_mul_left_zero R f _ _ (hAne .h0 rfl (by intro _ h; cases h)),
          p1AVal_mul_zero_both R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _ (hAne (.kron 0 true) rfl (by intro _ h; cases h)) (hAne .h1 rfl (by intro _ h; cases h)) y) (hAne (.abvR 0 1) rfl (by intro _ h; cases h)),
          add_zero, act_pAC, act_pAC, hops.2.2.2.2.2.1, hab.1, dif_tC rfl, hev.1 rfl 1 0, map_neg,
          Pi.neg_apply, Prod.fst_neg, Pi.neg_apply, h_eVec_g]
      have hspa2 : (p1AVal f (spa2 R * ag R) (pSrcVec0 R 2 0) 5).1 0 = -(A 2) := by
        dsimp only [spa2]; rw [p1AVal_mul_right_zero R f _ _ (hAne .g rfl (by intro _ h; cases h)),
          p1AVal_add_path, p1AVal_add_path, p1AVal_neg_path,
          p1AVal_mul_left_zero R f _ _ (hAne .h0 rfl (by intro _ h; cases h)),
          p1AVal_mul_zero_both R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _ (hAne (.kron 0 true) rfl (by intro _ h; cases h)) (hAne .h1 rfl (by intro _ h; cases h)) y) (hAne (.abvR 0 2) rfl (by intro _ h; cases h)),
          p1AVal_mul_zero_both R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _ (hAne (.kron 0 false) rfl (by intro _ h; cases h)) (hAne .h1 rfl (by intro _ h; cases h)) y) (hAne (.abvR 0 3) rfl (by intro _ h; cases h)),
          add_zero, add_zero, act_pAC, act_pAC, hops.2.2.2.2.2.1, hab.1, dif_tC rfl, hev.1 rfl 2 0, map_neg,
          Pi.neg_apply, Prod.fst_neg, Pi.neg_apply, h_eVec_g]
      have hZ_xP : ∀ y, p1AVal f (xP R) y = 0 := hAne (.kron 0 true) rfl (fun _ h ↦ by cases h)
      have hZ_yP : ∀ y, p1AVal f (yP R) y = 0 := hAne (.kron 0 false) rfl (fun _ h ↦ by cases h)
      have hZ_r6 : ∀ m y, p1AVal f (ar6 R m) y = 0 := fun m ↦ hAne (.rel6 m) rfl (fun _ h ↦ by cases h)
      have hZ_MR : ∀ b y, p1AVal f (aMR R b) y = 0 := fun b ↦ hAne (.mnR 0 b) rfl (fun _ h ↦ by cases h)
      have hZ_g : ∀ y, p1AVal f (ag R) y = 0 := hAne .g rfl (fun _ h ↦ by cases h)
      fin_cases k
      · dsimp only [p1LabelBoundary]
        simp only [p1AVal_sub_path, p1AVal_add_path, p1AVal_neg_path, h00,
          p1AVal_mul_zero_both R f _ _ hZ_yP (hZ_r6 0), p1AVal_mul_zero_both R f _ _ hZ_xP (hZ_r6 0)]
        simp only [zero_sub, add_zero, zero_add, sub_zero, neg_zero, Pi.zero_apply, Prod.fst_zero,
          Pi.neg_apply, Prod.fst_neg, Pi.sub_apply, Prod.fst_sub, hRY 0, hspa0]; ring
      · dsimp only [p1LabelBoundary]
        simp only [p1AVal_sub_path, p1AVal_add_path, p1AVal_neg_path, h00, hR0, h01,
          p1AVal_mul_zero_both R f _ _ hZ_yP (hZ_r6 1), p1AVal_mul_zero_both R f _ _ hZ_xP (hZ_r6 0),
          p1AVal_mul_zero_both R f _ _ hZ_xP (hZ_r6 1), p1AVal_mul_zero_both R f _ _ hZ_yP (hZ_r6 0),
          p1AVal_mul_zero_both R f _ _ (hZ_MR false) hZ_g, p1AVal_mul_zero_both R f _ _ (hZ_MR true) hZ_g]
        simp only [zero_sub, sub_zero, add_zero, zero_add, neg_zero, neg_neg, hRY 1]
      · dsimp only [p1LabelBoundary]
        simp only [p1AVal_sub_path, p1AVal_add_path, p1AVal_neg_path, hRX, h01, hR0, h00,
          p1AVal_mul_zero_both R f _ _ hZ_xP (hZ_r6 1), p1AVal_mul_zero_both R f _ _ hZ_yP (hZ_r6 2),
          p1AVal_mul_zero_both R f _ _ hZ_yP (hZ_r6 1), p1AVal_mul_zero_both R f _ _ hZ_xP (hZ_r6 2),
          p1AVal_mul_zero_both R f _ _ (hZ_MR false) hZ_g, p1AVal_mul_zero_both R f _ _ (hZ_MR true) hZ_g]
        simp
      · dsimp only [p1LabelBoundary]
        simp only [p1AVal_sub_path, p1AVal_add_path, p1AVal_neg_path, hRX, h01,
          p1AVal_mul_zero_both R f _ _ hZ_xP (hZ_r6 2), p1AVal_mul_zero_both R f _ _ hZ_yP (hZ_r6 2),
          p1AVal_mul_zero_both R f _ _ (hZ_MR false) hZ_g, p1AVal_mul_zero_both R f _ _ (hZ_MR true) hZ_g]
        simp only [neg_zero, add_zero, zero_add, sub_zero, zero_sub, neg_neg, hspa2]
      · dsimp only [p1LabelBoundary]
        simp only [p1AVal_sub_path, p1AVal_add_path, p1AVal_neg_path, hRX, h01, hR0, h00,
          p1AVal_mul_zero_both R f _ _ hZ_xP (hZ_r6 0), p1AVal_mul_zero_both R f _ _ hZ_yP (hZ_r6 0),
          p1AVal_mul_zero_both R f _ _ hZ_xP (hZ_r6 1), p1AVal_mul_zero_both R f _ _ hZ_yP (hZ_r6 1),
          p1AVal_mul_zero_both R f _ _ hZ_xP (hZ_r6 2), p1AVal_mul_zero_both R f _ _ hZ_yP (hZ_r6 2),
          p1AVal_mul_zero_both R f _ _ (hZ_MR false) hZ_g, p1AVal_mul_zero_both R f _ _ (hZ_MR true) hZ_g]
        simp only [neg_zero, zero_add, add_zero, sub_zero, zero_sub, Pi.zero_apply, Prod.fst_zero,
          Pi.neg_apply, Prod.fst_neg, Pi.sub_apply, Prod.fst_sub, hRY 2, hspa1]; ring
    rw [gCorePTwist, fSDR_p_succ2 R 0 j]
    dsimp only [step2InjProj, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, mul_zero, Nat.zero_le, Nat.sub_zero, Fin.val_cast, true_and,
      show d.1 < 2 * j + 3 + 2 by have := d.2; omega, ↓reduceDIte]
    have hw_eq : (w0SDR R 2 j).p 2 ((layerFSplitEquiv R 2 j 2 ((splitRest R 2 j).δ 1 (gCorePRest R 2 j cp))).2.1) ⟨rfl⟩
        ⟨d.1, by have := d.2; omega⟩ 0 =
        if 2 * j ≤ d.1 then
          match d.1 - 2 * j with
          | 0 => 0 | 1 => -(A 1) | 2 => -(A 2 - A 1) | 3 => -0 | 4 => -(-(A 2)) | _ => 0
        else 0 := by
      have hw_r := w0SDR_p_δ_succ2_of_rel6S R (m := 0) (j := j) (gCorePRest R 2 j cp) ⟨d.1, by have := d.2; omega⟩ 0
        (fun isX x ↦ by rw [restToP1Var_gCorePRest]; exact hrel7S_0 isX x)
        (fun l hl0 hl x ↦ by rw [restToP1Var_gCorePRest]; exact hiota_0 l hl0 hl x)
      rw [hw_r]; simp only [restToP1Var_gCorePRest]
      by_cases h2j : 2 * j ≤ d.1
      · rw [if_tC h2j, if_tC h2j]
        generalize d.1 - 2 * j = k
        rcases k with _ | _ | _ | _ | _ | _
        · exact hr6S 0
        · exact hr6S 1
        · exact congrArg Neg.neg (hr6S 4)
        · exact congrArg Neg.neg (hr6S 2)
        · exact congrArg Neg.neg (hr6S 3)
        · rfl
      · rw [if_fC h2j, if_fC h2j]
    rw [hw_eq]
    by_cases h2j : 2 * j ≤ d.1
    · rw [if_tC h2j]
      have hcases : d.1 - 2 * j = 0 ∨ d.1 - 2 * j = 1 ∨ d.1 - 2 * j = 2 ∨ d.1 - 2 * j = 3 ∨ d.1 - 2 * j = 4 := by
        have := d.2; omega
      rcases hcases with h | h | h | h | h
      · have hm : (match d.1 - 2 * j with | 0 => (0 : R) | 1 => -(A 1) | 2 => -(A 2 - A 1) | 3 => -0 | 4 => -(-(A 2)) | _ => 0) = 0 := by rw [h]; rfl
        rw [hm, dif_tC (by omega : 2 * j ≤ d.1 ∧ d.1 - 2 * j < 2 * 2 + 1 ∧ (d.1 - 2 * j) % 2 = 0), dif_tC (by omega : 2 * j ≤ d.1 ∧ d.1 - 2 * j < 2 + 1)]
        simp [show (⟨(d.1 - 2 * j) / 2, by omega⟩ : Fin 3) = ⟨d.1 - 2 * j, by omega⟩ from Fin.ext (by dsimp only; omega)]
      · have hm : (match d.1 - 2 * j with | 0 => (0 : R) | 1 => -(A 1) | 2 => -(A 2 - A 1) | 3 => -0 | 4 => -(-(A 2)) | _ => 0) = -(A 1) := by rw [h]; rfl
        rw [hm, dif_fC (by omega : ¬ (2 * j ≤ d.1 ∧ d.1 - 2 * j < 2 * 2 + 1 ∧ (d.1 - 2 * j) % 2 = 0)), dif_tC (by omega : 2 * j ≤ d.1 ∧ d.1 - 2 * j < 2 + 1)]
        simp [show (⟨d.1 - 2 * j, by omega⟩ : Fin 3) = 1 from Fin.ext (by dsimp only; omega)]
      · have hm : (match d.1 - 2 * j with | 0 => (0 : R) | 1 => -(A 1) | 2 => -(A 2 - A 1) | 3 => -0 | 4 => -(-(A 2)) | _ => 0) = -(A 2 - A 1) := by rw [h]; rfl
        rw [hm, dif_tC (by omega : 2 * j ≤ d.1 ∧ d.1 - 2 * j < 2 * 2 + 1 ∧ (d.1 - 2 * j) % 2 = 0), dif_tC (by omega : 2 * j ≤ d.1 ∧ d.1 - 2 * j < 2 + 1)]
        rw [show (⟨(d.1 - 2 * j) / 2, by omega⟩ : Fin 3) = 1 from Fin.ext (by dsimp only; omega),
            show (⟨d.1 - 2 * j, by omega⟩ : Fin 3) = 2 from Fin.ext (by dsimp only; omega)]; ring
      · have hm : (match d.1 - 2 * j with | 0 => (0 : R) | 1 => -(A 1) | 2 => -(A 2 - A 1) | 3 => -0 | 4 => -(-(A 2)) | _ => 0) = -0 := by rw [h]; rfl
        rw [hm, dif_fC (by omega : ¬ (2 * j ≤ d.1 ∧ d.1 - 2 * j < 2 * 2 + 1 ∧ (d.1 - 2 * j) % 2 = 0)), dif_fC (by omega : ¬ (2 * j ≤ d.1 ∧ d.1 - 2 * j < 2 + 1))]; simp
      · have hm : (match d.1 - 2 * j with | 0 => (0 : R) | 1 => -(A 1) | 2 => -(A 2 - A 1) | 3 => -0 | 4 => -(-(A 2)) | _ => 0) = -(-(A 2)) := by rw [h]; rfl
        rw [hm, dif_tC (by omega : 2 * j ≤ d.1 ∧ d.1 - 2 * j < 2 * 2 + 1 ∧ (d.1 - 2 * j) % 2 = 0), dif_fC (by omega : ¬ (2 * j ≤ d.1 ∧ d.1 - 2 * j < 2 + 1))]
        rw [show (⟨(d.1 - 2 * j) / 2, by omega⟩ : Fin 3) = 2 from Fin.ext (by dsimp only; omega)]; ring
    · rw [if_fC h2j, dif_fC (by omega), dif_fC (by omega), sub_self]
  · -- i = m' + 3
    exact twist_F_aP_succ3 R m' j A d

/-! ### 2.5 `twist_F_bP`: Layer-F twist of pure `bP` (`= -B(z^2) + z^j B(z)`) -/

set_option maxHeartbeats 800000 in
/-- Exact Layer-F twist of `bP` in the `i = m' + 3` case. -/
private lemma twist_F_bP_succ3 (m' j : ℕ) (B : Fin (m' + 3 + 1) → R)
    (d : Fin (2 * (m' + 3 + j) + 1)) :
    let bP := ((gAPBPSDR R (m' + 3) j).i 1 (fun _ ↦ (0, B))).2
    gCorePTwist R (m' + 3) j (0, ((0, ((0, bP), 0)), 0)) d =
      -(if h : d.1 < 2 * (m' + 3) + 1 ∧ d.1 % 2 = 0 then B ⟨d.1 / 2, by omega⟩ else 0) +
      (if h : j ≤ d.1 ∧ d.1 - j < m' + 3 + 1 then B ⟨d.1 - j, h.2⟩ else 0) := by
  dsimp only
  let bP := ((gAPBPSDR R (m' + 3) j).i 1 (fun _ ↦ (0, B))).2
  let cp : GCorePX R (m' + 3) j 1 := (0, ((0, ((0, bP), 0)), 0))
  let f : P1Var0 R (m' + 3) j 1 := gBlocksToP1Var R (m' + 3) j 1 ((0, 0), (0, cp))
  have hV : p1VVal f = 0 := p1VVal_gCoreP_zero R cp rfl rfl rfl rfl
  have hb1_0 : bP.1 = 0 := funext fun h ↦ by
    have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at this; omega
  have hAne : ∀ (l : P1Label) (hl0 : l.isPin = false), (∀ k, l ≠ .abvR 1 k) →
      ∀ x, p1AVal f (pA R (withPin := false) l hl0) x = 0 := fun l hl0 hbR x ↦
    p1AVal_gCoreP_zero_of_label R cp l hl0
      ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl,
       fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ hb1_0, fun k h ↦ absurd h (hbR k),
       fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl⟩ x
  have hab := p1AVal_gCoreP_ab_vecs R (i := m' + 3) (j := j) 0 bP
  have hev := (gAPBPSDR_i_eval_ge3 R m' j 0 B).2
  have ⟨_, hiota_all, hrel6S_0⟩ := p1AVal_d_rel6_rel6S_iota_zero R f hV
    (fun l hl0 hl ↦ hAne l hl0 (by rintro k rfl; simp at hl))
  have h_eVec_tq0k : ∀ (k : Fin 3) (isX : Bool) (c : R) (u : Fin (j + 4)),
      (((graphRaw R j).action false (at_ R * aq0 R k * pA R (.kron 2 isX) rfl)).unop (c • eVec R j) 7).1 u =
        if (if isX then u.1 = j + k.1 else u.1 = j + k.1 + 1) then -c else 0 := fun k isX c u ↦ by
    rw [act_mulC, act_mulC, act_pAC, act_pAC, act_pAC, map_smul, map_smul, map_smul]
    have ht : (graphRaw R j).labelEnd .t (eVec R j) = hVec R j := graphRaw_t_eVec R j
    rw [ht, labelEnd_q0_hVec, map_neg, Pi.smul_apply, Prod.smul_fst, Pi.smul_apply,
      Pi.neg_apply, Prod.fst_neg, Pi.neg_apply, smul_eq_mul]
    change c * -((graphRaw R j).labelEnd (.kron 2 isX) (singleV R (graphRaw R j) 6 (Pi.single ⟨j + k.1, _⟩ 1, 0)) 7).1 u = _
    rw [graphRaw_kron2_on_6_evalC]
    have hk := k.2
    cases isX
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hu : u.1 = j + k.1 + 1
      · rw [if_tC hu, dif_tC (by omega : 0 < u.1), Pi.single_apply, if_tC (Fin.ext (by dsimp only; omega))]; ring
      · rw [if_fC hu]; by_cases hu0 : 0 < u.1
        · rw [dif_tC hu0, Pi.single_apply, if_fC (fun hc ↦ hu (by have := congrArg Fin.val hc; dsimp only at this; omega))]; ring
        · rw [dif_fC hu0]; ring
    · simp only [↓reduceIte]
      by_cases hu : u.1 = j + k.1
      · rw [if_tC hu, dif_tC (by omega : u.1 < j + 3), Pi.single_apply, if_tC (Fin.ext (by dsimp only; omega))]; ring
      · rw [if_fC hu]; by_cases hu3 : u.1 < j + 3
        · rw [dif_tC hu3, Pi.single_apply, if_fC (fun hc ↦ hu (by have := congrArg Fin.val hc; dsimp only at this; omega))]; ring
        · rw [dif_fC hu3]; ring
  have h_eVec_gq1k : ∀ (k : Fin 3) (isX : Bool) (c : R) (u : Fin (j + 4)),
      (((graphRaw R j).action false (ag R * aq1 R k * pA R (.kron 2 isX) rfl)).unop (c • eVec R j) 7).1 u =
        if (if isX then u.1 = k.1 else u.1 = k.1 + 1) then c else 0 := fun k isX c u ↦ by
    rw [act_mulC, act_mulC, act_pAC, act_pAC, act_pAC, map_smul, map_smul, map_smul]
    have hg : (graphRaw R j).labelEnd .g (eVec R j) = hVec R j := graphRaw_g_eVec R j
    rw [hg, labelEnd_q1_hVec, Pi.smul_apply, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
    change c * ((graphRaw R j).labelEnd (.kron 2 isX) (singleV R (graphRaw R j) 6 (Pi.single ⟨k.1, _⟩ 1, 0)) 7).1 u = _
    rw [graphRaw_kron2_on_6_evalC]
    have hk := k.2
    cases isX
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hu : u.1 = k.1 + 1
      · rw [if_tC hu, dif_tC (by omega : 0 < u.1), Pi.single_apply, if_tC (Fin.ext (by dsimp only; omega))]; ring
      · rw [if_fC hu]; by_cases hu0 : 0 < u.1
        · rw [dif_tC hu0, Pi.single_apply, if_fC (fun hc ↦ hu (by have := congrArg Fin.val hc; dsimp only at this; omega))]; ring
        · rw [dif_fC hu0]; ring
    · simp only [↓reduceIte]
      by_cases hu : u.1 = k.1
      · rw [if_tC hu, dif_tC (by omega : u.1 < j + 3), Pi.single_apply, if_tC (Fin.ext (by dsimp only; omega))]; ring
      · rw [if_fC hu]; by_cases hu3 : u.1 < j + 3
        · rw [dif_tC hu3, Pi.single_apply, if_fC (fun hc ↦ hu (by have := congrArg Fin.val hc; dsimp only at this; omega))]; ring
        · rw [dif_fC hu3]; ring
  have htele_pp : ∀ (v : Fin (m' + 1)) (u : Fin (j + 4)),
      (p1AVal f (tele3 R (ab R) (abR R) (at_ R) (aq0 R) (aq0R R)) (ppTgtVec R (m' + 3) v) 7).1 u =
        -(if u.1 = j then B ⟨v.1, by have := v.2; omega⟩ else 0) -
        (if v.1 = m' ∧ u.1 = j + 1 then B ⟨m' + 1, by omega⟩ else 0) -
        (if v.1 = m' ∧ u.1 = j + 2 then B ⟨m' + 2, by omega⟩ else 0) -
        (if v.1 = m' ∧ u.1 = j + 3 then B ⟨m' + 3, by omega⟩ else 0) := fun v u ↦ by
    dsimp only [tele3]
    have hM4qR : ∀ (k : Fin 3) (m : Fin 2),
        p1AVal f (xR R * ab R k * at_ R * aq0R R m) (ppTgtVec R (m' + 3) v) = 0 := fun k m ↦
      p1AVal_mul_zero_both R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _
        (fun z ↦ p1AVal_mul_zero_both R f _ _ (hAne (.kron 1 true) rfl (by intro _ h; cases h)) (hAne (.abv 1 k) rfl (by intro _ h; cases h)) z)
        (hAne .t rfl (by intro _ h; cases h)) y) (hAne (.qR 0 m) rfl (by intro _ h; cases h)) _
    have hterm : ∀ (k : Fin 4) (m : Fin 3) (isX : Bool),
        (p1AVal f (abR R k * at_ R * aq0 R m * pA R (.kron 2 isX) rfl) (ppTgtVec R (m' + 3) v) 7).1 u =
          if (if isX then u.1 = j + m.1 else u.1 = j + m.1 + 1) then
            -(if k.1 = 0 then B ⟨v.1, by have := v.2; omega⟩
              else if v.1 = m' then -(B ⟨k.1 + m', by have := k.2; omega⟩) else 0)
          else 0 := fun k m isX ↦ by
      rw [p1AVal_mul_right_zero R f _ _ (hAne (.kron 2 isX) rfl (by intro _ h; cases h)),
        p1AVal_mul_right_zero R f _ _ (hAne (.q 0 m) rfl (by intro _ h; cases h)),
        p1AVal_mul_right_zero R f _ _ (hAne .t rfl (by intro _ h; cases h)),
        hab.2.2.2.2.2 k v, dif_tC rfl, hev k v]
      have hact := h_eVec_tq0k m isX (if k.1 = 0 then B ⟨v.1, by have := v.2; omega⟩ else if v.1 = m' then -(B ⟨k.1 + m', by have := k.2; omega⟩) else 0) u
      rw [act_mulC, act_mulC] at hact
      exact hact
    simp only [p1AVal_sub_path, p1AVal_add_path, hM4qR, add_zero, Pi.sub_apply, Prod.fst_sub,
      xQ, yQ, hterm 0 0 true, hterm 3 2 false, hterm 1 1 true, hterm 2 2 true,
      Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).1 = 3 from rfl,
      Bool.false_eq_true, ↓reduceIte, OfNat.one_ne_ofNat, show (2 : ℕ) ≠ 0 by decide,
      show (3 : ℕ) ≠ 0 by decide, Nat.add_zero]
    have h1 : (⟨1 + m', by omega⟩ : Fin (m' + 4)) = ⟨m' + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
    have h2 : (⟨2 + m', by omega⟩ : Fin (m' + 4)) = ⟨m' + 2, by omega⟩ := Fin.ext (by dsimp only; omega)
    have h3 : (⟨3 + m', by omega⟩ : Fin (m' + 4)) = ⟨m' + 3, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [h1, h2, h3]; split_ifs <;> first | contradiction | omega | ring
  have h7S : ∀ (isX : Bool) (r : Fin (m' + 2)) (u : Fin (j + 4)),
      (p1AVal (p1VarD f) (pA R (.rel7S isX) rfl) (pSrcVec0 R (m' + 3) r) 7).1 u =
        if isX then
          (if h : 2 * r.1 + 1 < m' + 1 ∧ u.1 = j then B ⟨2 * r.1 + 1, by omega⟩ else 0) +
          (if 2 * r.1 + 1 = m' ∧ u.1 = j + 1 then B ⟨m' + 1, by omega⟩ else 0) +
          (if 2 * r.1 + 1 = m' ∧ u.1 = j + 2 then B ⟨m' + 2, by omega⟩ else 0) +
          (if 2 * r.1 + 1 = m' ∧ u.1 = j + 3 then B ⟨m' + 3, by omega⟩ else 0) -
          (if r.1 = m' ∧ u.1 = 3 then B ⟨m' + 2, by omega⟩ else 0) -
          (if r.1 = m' + 1 ∧ u.1 = 3 then B ⟨m' + 3, by omega⟩ else 0)
        else
          -(if h : 2 * r.1 < m' + 1 ∧ u.1 = j then B ⟨2 * r.1, by omega⟩ else 0) -
          (if 2 * r.1 = m' ∧ u.1 = j + 1 then B ⟨m' + 1, by omega⟩ else 0) -
          (if 2 * r.1 = m' ∧ u.1 = j + 2 then B ⟨m' + 2, by omega⟩ else 0) -
          (if 2 * r.1 = m' ∧ u.1 = j + 3 then B ⟨m' + 3, by omega⟩ else 0) +
          (if r.1 = m' ∧ u.1 = 2 then B ⟨m' + 1, by omega⟩ else 0) +
          (if h : r.1 < m' + 1 ∧ u.1 = 0 then B ⟨r.1, by omega⟩ else 0) := fun isX r u ↦ by
    rw [p1AVal_d_pA R f (.rel7S isX) rfl (pSrcVec0_mem_deg1C R (m' + 1) r), hV]
    simp only [LinearMap.zero_apply, map_zero, sub_self, zero_add, gradedSign_smul_eq,
      Int.negOnePow_one, Units.neg_smul, one_smul, neg_neg]
    have hops := graphRaw_src0_ops R (m' + 1) r
    dsimp only at hops
    have hdot_0 : ∀ y, p1AVal f (dot3 R (ab R) (at_ R) (aq0 R)) y = 0 := fun y ↦
      p1AVal_dot3_zeroC R f (ab R) (at_ R) (aq0 R)
        (fun k z ↦ hAne (.abv 1 k) rfl (by intro _ h; cases h) z) (hAne .t rfl (by intro _ h; cases h))
        (fun k z ↦ hAne (.q 0 k) rfl (by intro _ h; cases h) z) y
    have hpb_0 : ∀ (p : pathAlgebra R (P1V false)), (p = pb0 R ∨ p = pb1 R) → ∀ y, p1AVal f p y = 0 := by
      rintro p (rfl | rfl) y <;> exact p1AVal_mul_zero_both R f _ _
        (fun z ↦ p1AVal_mul_zero_both R f _ _ (hAne .h1 rfl (by intro _ h; cases h)) (hAne (.kron 1 true) rfl (by intro _ h; cases h)) z)
        (hAne _ rfl (by intro _ h; cases h)) y
    have hM4 : ∀ (a b c d : pathAlgebra R (P1V false)),
        (∀ y, p1AVal f a y = 0) → (∀ y, p1AVal f b y = 0) →
        (∀ y, p1AVal f c y = 0) → (∀ y, p1AVal f d y = 0) →
        p1AVal f (a * b * c * d) (pSrcVec0 R (m' + 3) r) = 0 := fun a b c d ha hb hc hd ↦
      p1AVal_mul_zero_both R f _ d (fun y ↦ p1AVal_mul_zero_both R f _ c (fun z ↦ p1AVal_mul_zero_both R f a b ha hb z) hc y) hd _
    have hspb0_eval : (p1AVal f (spb0 R * ag R * aq1 R 0 * xQ R) (pSrcVec0 R (m' + 3) r) 7).1 u =
        if h : r.1 < m' + 1 ∧ u.1 = 0 then B ⟨r.1, by omega⟩ else 0 := by
      dsimp only [spb0]; rw [p1AVal_mul_right_zero R f _ _ (hAne (.kron 2 true) rfl (by intro _ h; cases h)),
        p1AVal_mul_right_zero R f _ _ (hAne (.q 1 0) rfl (by intro _ h; cases h)),
        p1AVal_mul_right_zero R f _ _ (hAne .g rfl (by intro _ h; cases h)),
        p1AVal_add_path,
        p1AVal_mul_zero_both R f _ _ (hAne .h0 rfl (by intro _ h; cases h)) (hAne (.abv 1 0) rfl (by intro _ h; cases h)),
        zero_add,
        p1AVal_mul_left_zero R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _ (hAne (.kron 0 true) rfl (by intro _ h; cases h)) (hAne .h1 rfl (by intro _ h; cases h)) y),
        hops.2.2.2.2.2.2.1]
      by_cases hr : r.1 < m' + 1
      · rw [dif_tC hr, hab.2.2.2.2.2 0 ⟨r.1, hr⟩, dif_tC rfl, hev 0 ⟨r.1, hr⟩, if_tC (by decide)]
        have hact := h_eVec_gq1k 0 true (B ⟨r.1, by omega⟩) u
        rw [act_mulC, act_mulC] at hact; dsimp only [ag, aq1, xQ] at hact; rw [hact]
        simp only [↓reduceIte, Fin.val_zero]
        by_cases hu0 : u.1 = 0
        · rw [if_tC hu0, dif_tC ⟨hr, hu0⟩]
        · rw [if_fC hu0, dif_fC (fun hc ↦ hu0 hc.2)]
      · rw [dif_fC hr, map_zero, map_zero, map_zero, map_zero, dif_fC (fun hc ↦ hr hc.1)]; rfl
    have hspb1_eval : (p1AVal f (spb1 R * ag R * aq1 R 1 * yQ R) (pSrcVec0 R (m' + 3) r) 7).1 u =
        if r.1 = m' ∧ u.1 = 2 then -(B ⟨m' + 1, by omega⟩) else 0 := by
      dsimp only [spb1]; rw [p1AVal_mul_right_zero R f _ _ (hAne (.kron 2 false) rfl (by intro _ h; cases h)),
        p1AVal_mul_right_zero R f _ _ (hAne (.q 1 1) rfl (by intro _ h; cases h)),
        p1AVal_mul_right_zero R f _ _ (hAne .g rfl (by intro _ h; cases h)),
        p1AVal_add_path, p1AVal_neg_path,
        p1AVal_mul_zero_both R f _ _ (hAne .h0 rfl (by intro _ h; cases h)) (hAne (.abv 1 1) rfl (by intro _ h; cases h)),
        neg_zero, zero_add,
        p1AVal_mul_left_zero R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _ (hAne (.kron 0 true) rfl (by intro _ h; cases h)) (hAne .h1 rfl (by intro _ h; cases h)) y),
        hops.2.2.2.2.2.2.1]
      by_cases hr : r.1 < m' + 1
      · rw [dif_tC hr, hab.2.2.2.2.2 1 ⟨r.1, hr⟩, dif_tC rfl, hev 1 ⟨r.1, hr⟩, if_fC (by decide)]
        simp only [Fin.val_one, Fin.val_mk]
        have hact := h_eVec_gq1k 1 false (if r.1 = m' then -(B ⟨1 + m', by omega⟩) else 0) u
        rw [act_mulC, act_mulC] at hact; dsimp only [ag, aq1, yQ] at hact; rw [hact]
        have h1 : (⟨1 + m', by omega⟩ : Fin (m' + 4)) = ⟨m' + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [h1]; simp only [Bool.false_eq_true, ↓reduceIte, Fin.val_one]; split_ifs <;> first | omega | rfl
      · rw [dif_fC hr, map_zero, map_zero, map_zero, map_zero, if_fC (by omega)]; rfl
    have hspb2_eval : (p1AVal f (spb2 R * ag R * aq1 R 2 * yQ R) (pSrcVec0 R (m' + 3) r) 7).1 u =
        -(if r.1 = m' ∧ u.1 = 3 then B ⟨m' + 2, by omega⟩ else 0) -
        (if r.1 = m' + 1 ∧ u.1 = 3 then B ⟨m' + 3, by omega⟩ else 0) := by
      dsimp only [spb2]; rw [p1AVal_mul_right_zero R f _ _ (hAne (.kron 2 false) rfl (by intro _ h; cases h)),
        p1AVal_mul_right_zero R f _ _ (hAne (.q 1 2) rfl (by intro _ h; cases h)),
        p1AVal_mul_right_zero R f _ _ (hAne .g rfl (by intro _ h; cases h)),
        p1AVal_add_path, p1AVal_add_path, p1AVal_neg_path,
        p1AVal_mul_zero_both R f _ _ (hAne .h0 rfl (by intro _ h; cases h)) (hAne (.abv 1 2) rfl (by intro _ h; cases h)),
        neg_zero, zero_add, map_add, map_add, map_add, Pi.add_apply, Prod.fst_add, Pi.add_apply]
      have ht1 : ((((graphRaw R j).action false (yQ R)).unop
          (((graphRaw R j).action false (aq1 R 2)).unop
            (((graphRaw R j).action false (ag R)).unop
              (p1AVal f (xP R * ah1 R * abR R 2) (pSrcVec0 R (m' + 3) r))))) 7).1 u =
          -(if r.1 = m' ∧ u.1 = 3 then B ⟨m' + 2, by omega⟩ else 0) := by
        rw [p1AVal_mul_left_zero R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _ (hAne (.kron 0 true) rfl (by intro _ h; cases h)) (hAne .h1 rfl (by intro _ h; cases h)) y),
          hops.2.2.2.2.2.2.1]
        by_cases hr : r.1 < m' + 1
        · rw [dif_tC hr, hab.2.2.2.2.2 2 ⟨r.1, hr⟩, dif_tC rfl, hev 2 ⟨r.1, hr⟩, if_fC (by decide)]
          simp only [Fin.val_two, Fin.val_mk]
          have hact := h_eVec_gq1k 2 false (if r.1 = m' then -(B ⟨2 + m', by omega⟩) else 0) u
          rw [act_mulC, act_mulC] at hact; dsimp only [ag, aq1, yQ] at hact; rw [hact]
          have h2 : (⟨2 + m', by omega⟩ : Fin (m' + 4)) = ⟨m' + 2, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [h2]; simp only [Bool.false_eq_true, ↓reduceIte, Fin.val_two]; split_ifs <;> first | omega | simp
        · rw [dif_fC hr, map_zero, map_zero, map_zero, map_zero, if_fC (by omega), neg_zero]; rfl
      have ht2 : ((((graphRaw R j).action false (yQ R)).unop
          (((graphRaw R j).action false (aq1 R 2)).unop
            (((graphRaw R j).action false (ag R)).unop
              (p1AVal f (yP R * ah1 R * abR R 3) (pSrcVec0 R (m' + 3) r))))) 7).1 u =
          -(if r.1 = m' + 1 ∧ u.1 = 3 then B ⟨m' + 3, by omega⟩ else 0) := by
        rw [p1AVal_mul_left_zero R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _ (hAne (.kron 0 false) rfl (by intro _ h; cases h)) (hAne .h1 rfl (by intro _ h; cases h)) y),
          hops.2.2.2.2.2.2.2]
        by_cases hr : 0 < r.1
        · rw [dif_tC hr, hab.2.2.2.2.2 3 ⟨r.1 - 1, by change r.1 - 1 < m' + 1; have := r.2; omega⟩, dif_tC rfl, hev 3 ⟨r.1 - 1, by have := r.2; omega⟩, if_fC (by decide)]
          simp only [show (3 : Fin 4).1 = 3 from rfl, Fin.val_mk]
          have hact := h_eVec_gq1k 2 false (if r.1 - 1 = m' then -(B ⟨3 + m', by omega⟩) else 0) u
          rw [act_mulC, act_mulC] at hact; dsimp only [ag, aq1, yQ] at hact; rw [hact]
          have h3 : (⟨3 + m', by omega⟩ : Fin (m' + 4)) = ⟨m' + 3, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [h3]; simp only [Bool.false_eq_true, ↓reduceIte, Fin.val_two]; split_ifs <;> first | omega | simp
        · rw [dif_fC hr, map_zero, map_zero, map_zero, map_zero, if_fC (by omega), neg_zero]; rfl
      rw [ht1, ht2]; ring
    cases isX
    · dsimp only [p1LabelBoundary]
      simp only [p1AVal_sub_path, p1AVal_add_path, p1AVal_neg_path,
        p1AVal_mul_zero_both R f _ _ (hAne .rel7_0 rfl (by intro _ h; cases h)) (hAne (.kron 2 false) rfl (by intro _ h; cases h)),
        p1AVal_mul_zero_both R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _ (hAne (.kron 0 false) rfl (by intro _ h; cases h)) (hAne .rel7_1 rfl (by intro _ h; cases h)) y) (hAne (.kron 2 true) rfl (by intro _ h; cases h)),
        p1AVal_mul_zero_both R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _ (hAne .iotaRY rfl (by intro _ h; cases h)) hdot_0 y) (hAne (.kron 2 true) rfl (by intro _ h; cases h)),
        hM4 (yP R) (pb1 R) (ag R) (aq1R R 1) (hAne (.kron 0 false) rfl (by intro _ h; cases h)) (hpb_0 _ (Or.inr rfl)) (hAne .g rfl (by intro _ h; cases h)) (hAne (.qR 1 1) rfl (by intro _ h; cases h)),
        hM4 (aNR R false) (ag R) (aq1 R 1) (xQ R) (hAne (.mnR 1 false) rfl (by intro _ h; cases h)) (hAne .g rfl (by intro _ h; cases h)) (hAne (.q 1 1) rfl (by intro _ h; cases h)) (hAne (.kron 2 true) rfl (by intro _ h; cases h))]
      simp only [sub_zero, zero_sub, add_zero, Bool.false_eq_true, ↓reduceIte,
        Pi.neg_apply, Prod.fst_neg, Pi.add_apply, Prod.fst_add, Pi.sub_apply, Prod.fst_sub,
        hspb0_eval, hspb1_eval]
      rw [p1AVal_mul_left_zero R f _ _ (hAne .iota00 rfl (by intro _ h; cases h)), act_pAC, hops.2.2.2.1]
      have hneg_ite : ∀ (P : Prop) [Decidable P] (x : R), (if P then -x else 0) = -(if P then x else 0) :=
        fun P _ x ↦ by split_ifs <;> simp
      by_cases h2r : 2 * r.1 < m' + 1
      · rw [dif_tC h2r, htele_pp ⟨2 * r.1, h2r⟩ u]
        simp only [Pi.zero_apply, Prod.fst_zero, Fin.val_mk, h2r, true_and, hneg_ite, dite_eq_ite]
        by_cases hu : u.1 = j <;> simp only [hu, ↓reduceIte, ↓reduceDIte] <;> ring
      · rw [dif_fC h2r, map_zero, dif_fC (by intro hc; exact h2r hc.1 : ¬ (2 * r.1 < m' + 1 ∧ u.1 = j))]
        simp only [Pi.zero_apply, Prod.fst_zero, hneg_ite, show ¬ (2 * r.1 = m' ∧ u.1 = j + 1) by omega,
          show ¬ (2 * r.1 = m' ∧ u.1 = j + 2) by omega,
          show ¬ (2 * r.1 = m' ∧ u.1 = j + 3) by omega, ↓reduceIte]; ring
    · dsimp only [p1LabelBoundary]
      simp only [p1AVal_sub_path, p1AVal_add_path, p1AVal_neg_path,
        p1AVal_mul_zero_both R f _ _ (hAne .rel7_0 rfl (by intro _ h; cases h)) (hAne (.kron 2 true) rfl (by intro _ h; cases h)),
        p1AVal_mul_zero_both R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _ (hAne (.kron 0 true) rfl (by intro _ h; cases h)) (hAne .rel7_1 rfl (by intro _ h; cases h)) y) (hAne (.kron 2 false) rfl (by intro _ h; cases h)),
        p1AVal_mul_zero_both R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _ (hAne .iotaR0 rfl (by intro _ h; cases h)) hdot_0 y) (hAne (.kron 2 true) rfl (by intro _ h; cases h)),
        p1AVal_mul_zero_both R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _ (hAne .iotaRX rfl (by intro _ h; cases h)) hdot_0 y) (hAne (.kron 2 false) rfl (by intro _ h; cases h)),
        hM4 (xP R) (pb0 R) (ag R) (aq1R R 0) (hAne (.kron 0 true) rfl (by intro _ h; cases h)) (hpb_0 _ (Or.inl rfl)) (hAne .g rfl (by intro _ h; cases h)) (hAne (.qR 1 0) rfl (by intro _ h; cases h)),
        hM4 (aNR R true) (ag R) (aq1 R 1) (yQ R) (hAne (.mnR 1 true) rfl (by intro _ h; cases h)) (hAne .g rfl (by intro _ h; cases h)) (hAne (.q 1 1) rfl (by intro _ h; cases h)) (hAne (.kron 2 false) rfl (by intro _ h; cases h))]
      simp only [sub_zero, zero_sub, zero_add, add_zero, neg_zero, ↓reduceIte,
        Pi.neg_apply, Prod.fst_neg, Pi.add_apply, Prod.fst_add, Pi.sub_apply, Prod.fst_sub, hspb2_eval]
      rw [p1AVal_mul_left_zero R f _ _ (hAne .iota01 rfl (by intro _ h; cases h)), act_pAC, hops.2.2.2.2.1]
      by_cases h2r : 2 * r.1 + 1 < m' + 1
      · rw [dif_tC h2r, htele_pp ⟨2 * r.1 + 1, h2r⟩ u]
        simp only [Pi.zero_apply, Prod.fst_zero, Fin.val_mk, h2r, true_and, dite_eq_ite]
        by_cases hu : u.1 = j <;> simp only [hu, ↓reduceIte, ↓reduceDIte] <;> ring
      · rw [dif_fC h2r, map_zero, dif_fC (fun hc : 2 * r.1 + 1 < m' + 1 ∧ u.1 = j ↦ h2r hc.1)]
        simp only [Pi.zero_apply, Prod.fst_zero, show ¬ (2 * r.1 + 1 = m' ∧ u.1 = j + 1) by omega,
          show ¬ (2 * r.1 + 1 = m' ∧ u.1 = j + 2) by omega,
          show ¬ (2 * r.1 + 1 = m' ∧ u.1 = j + 3) by omega, ↓reduceIte]; ring
  have hw0 : ∀ (t : Fin (2 * j + 5)) (r : Fin (m' + 2)),
      (w0SDR R (m' + 3) j).p 2 ((layerFSplitEquiv R (m' + 3) j 2 ((splitRest R (m' + 3) j).δ 1 (gCorePRest R (m' + 3) j cp))).2.1) ⟨rfl⟩ t r =
        (if h : 2 * r.1 < m' + 1 ∧ t.1 = j then B ⟨2 * r.1, by omega⟩ else 0) +
        (if 2 * r.1 = m' ∧ t.1 = j + 1 then B ⟨m' + 1, by omega⟩ else 0) +
        (if 2 * r.1 = m' ∧ t.1 = j + 2 then B ⟨m' + 2, by omega⟩ else 0) +
        (if 2 * r.1 = m' ∧ t.1 = j + 3 then B ⟨m' + 3, by omega⟩ else 0) +
        (if h : 2 * r.1 + 1 < m' + 1 ∧ t.1 = j + 1 then B ⟨2 * r.1 + 1, by omega⟩ else 0) +
        (if 2 * r.1 + 1 = m' ∧ t.1 = j + 2 then B ⟨m' + 1, by omega⟩ else 0) +
        (if 2 * r.1 + 1 = m' ∧ t.1 = j + 3 then B ⟨m' + 2, by omega⟩ else 0) +
        (if 2 * r.1 + 1 = m' ∧ t.1 = j + 4 then B ⟨m' + 3, by omega⟩ else 0) -
        (if h : r.1 < m' + 1 ∧ t.1 = 0 then B ⟨r.1, by omega⟩ else 0) -
        (if r.1 = m' ∧ t.1 = 2 then B ⟨m' + 1, by omega⟩ else 0) -
        (if r.1 = m' ∧ t.1 = 4 then B ⟨m' + 2, by omega⟩ else 0) -
        (if r.1 = m' + 1 ∧ t.1 = 4 then B ⟨m' + 3, by omega⟩ else 0) := fun t r ↦ by
    have hw_eq := w0SDR_p_δ_succ2_of_zero R (gCorePRest R (m' + 1 + 2) j cp) t r
      (fun k x ↦ by rw [restToP1Var_gCorePRest]; exact hrel6S_0 k x)
      (fun l hl0 hl x ↦ by rw [restToP1Var_gCorePRest]; exact hiota_all l hl0 (Or.inr hl) x)
    rw [hw_eq]; simp only [restToP1Var_gCorePRest]
    have hF : (if h : t.1 < j + 4 then
        -((p1AVal (p1VarD f) (pA R (.rel7S false) rfl) (pSrcVec0 R (m' + 3) r) 7).1 ⟨t.1, h⟩) else 0) =
        (if h : 2 * r.1 < m' + 1 ∧ t.1 = j then B ⟨2 * r.1, by omega⟩ else 0) +
        (if 2 * r.1 = m' ∧ t.1 = j + 1 then B ⟨m' + 1, by omega⟩ else 0) +
        (if 2 * r.1 = m' ∧ t.1 = j + 2 then B ⟨m' + 2, by omega⟩ else 0) +
        (if 2 * r.1 = m' ∧ t.1 = j + 3 then B ⟨m' + 3, by omega⟩ else 0) -
        (if r.1 = m' ∧ t.1 = 2 then B ⟨m' + 1, by omega⟩ else 0) -
        (if h : r.1 < m' + 1 ∧ t.1 = 0 then B ⟨r.1, by omega⟩ else 0) := by
      by_cases h4 : t.1 < j + 4
      · rw [dif_tC h4, h7S false r ⟨t.1, h4⟩]; simp only [Bool.false_eq_true, ↓reduceIte]; ring
      · rw [dif_fC h4]
        simp only [show ¬ (2 * r.1 < m' + 1 ∧ t.1 = j) by omega,
          show ¬ (2 * r.1 = m' ∧ t.1 = j + 1) by omega,
          show ¬ (2 * r.1 = m' ∧ t.1 = j + 2) by omega,
          show ¬ (2 * r.1 = m' ∧ t.1 = j + 3) by omega,
          show ¬ (r.1 = m' ∧ t.1 = 2) by omega,
          show ¬ (r.1 < m' + 1 ∧ t.1 = 0) by omega, ↓reduceIte, ↓reduceDIte, add_zero, sub_zero]
    have hT : (if h : 0 < t.1 ∧ t.1 - 1 < j + 4 then
        (p1AVal (p1VarD f) (pA R (.rel7S true) rfl) (pSrcVec0 R (m' + 3) r) 7).1 ⟨t.1 - 1, h.2⟩ else 0) =
        (if h : 2 * r.1 + 1 < m' + 1 ∧ t.1 = j + 1 then B ⟨2 * r.1 + 1, by omega⟩ else 0) +
        (if 2 * r.1 + 1 = m' ∧ t.1 = j + 2 then B ⟨m' + 1, by omega⟩ else 0) +
        (if 2 * r.1 + 1 = m' ∧ t.1 = j + 3 then B ⟨m' + 2, by omega⟩ else 0) +
        (if 2 * r.1 + 1 = m' ∧ t.1 = j + 4 then B ⟨m' + 3, by omega⟩ else 0) -
        (if r.1 = m' ∧ t.1 = 4 then B ⟨m' + 2, by omega⟩ else 0) -
        (if r.1 = m' + 1 ∧ t.1 = 4 then B ⟨m' + 3, by omega⟩ else 0) := by
      by_cases h4 : 0 < t.1 ∧ t.1 - 1 < j + 4
      · rw [dif_tC h4, h7S true r ⟨t.1 - 1, h4.2⟩]; simp only [↓reduceIte]
        have e1 : t.1 - 1 = j ↔ t.1 = j + 1 := by omega
        have e2 : t.1 - 1 = j + 1 ↔ t.1 = j + 2 := by omega
        have e3 : t.1 - 1 = j + 2 ↔ t.1 = j + 3 := by omega
        have e4 : t.1 - 1 = j + 3 ↔ t.1 = j + 4 := by omega
        have e5 : t.1 - 1 = 3 ↔ t.1 = 4 := by omega
        simp only [e1, e2, e3, e4, e5]
      · rw [dif_fC h4]
        simp only [show ¬ (2 * r.1 + 1 < m' + 1 ∧ t.1 = j + 1) by omega,
          show ¬ (2 * r.1 + 1 = m' ∧ t.1 = j + 2) by omega,
          show ¬ (2 * r.1 + 1 = m' ∧ t.1 = j + 3) by omega,
          show ¬ (2 * r.1 + 1 = m' ∧ t.1 = j + 4) by omega,
          show ¬ (r.1 = m' ∧ t.1 = 4) by omega,
          show ¬ (r.1 = m' + 1 ∧ t.1 = 4) by omega, ↓reduceIte, ↓reduceDIte, add_zero, sub_zero]
    change (if h : t.1 < j + 4 then -((p1AVal (p1VarD f) (pA R (.rel7S false) rfl) (pSrcVec0 R (m' + 3) r) 7).1 ⟨t.1, h⟩) else 0) +
           (if h : 0 < t.1 ∧ t.1 - 1 < j + 4 then (p1AVal (p1VarD f) (pA R (.rel7S true) rfl) (pSrcVec0 R (m' + 3) r) 7).1 ⟨t.1 - 1, h.2⟩ else 0) = _
    rw [hF, hT]; ring
  rw [gCorePTwist, fSDR_p_succ2 R (m' + 1) j]
  dsimp only [step2InjProj, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [Fin.val_cast]
  have hsplit : (∑ r : Fin (m' + 2),
      if h : 2 * r.1 ≤ d.1 ∧ d.1 - 2 * r.1 < 2 * j + 3 + 2 then
        (w0SDR R (m' + 3) j).p 2 ((layerFSplitEquiv R (m' + 3) j 2 ((splitRest R (m' + 3) j).δ 1 (gCorePRest R (m' + 3) j cp))).2.1) ⟨rfl⟩
          ⟨d.1 - 2 * r.1, by omega⟩ r
      else 0) =
      -(∑ r : Fin (m' + 2),
        ((if h : d.1 = 2 * r.1 ∧ r.1 < m' + 1 then B ⟨r.1, by omega⟩ else 0) +
         (if d.1 = 2 + 2 * m' ∧ r.1 = m' then B ⟨m' + 1, by omega⟩ else 0) +
         (if d.1 = 4 + 2 * m' ∧ r.1 = m' then B ⟨m' + 2, by omega⟩ else 0) +
         (if d.1 = 4 + 2 * (m' + 1) ∧ r.1 = m' + 1 then B ⟨m' + 3, by omega⟩ else 0))) +
      (∑ r : Fin (m' + 2),
        ((if h : d.1 = j + 2 * r.1 ∧ 2 * r.1 < m' + 1 then B ⟨2 * r.1, by omega⟩ else 0) +
         (if h : d.1 = j + 1 + 2 * r.1 ∧ 2 * r.1 + 1 < m' + 1 then B ⟨2 * r.1 + 1, by omega⟩ else 0) +
         (if (d.1 = j + 1 + m' ∧ 2 * r.1 = m') ∨ (d.1 = j + 1 + m' ∧ 2 * r.1 + 1 = m') then B ⟨m' + 1, by omega⟩ else 0) +
         (if (d.1 = j + 2 + m' ∧ 2 * r.1 = m') ∨ (d.1 = j + 2 + m' ∧ 2 * r.1 + 1 = m') then B ⟨m' + 2, by omega⟩ else 0) +
         (if (d.1 = j + 3 + m' ∧ 2 * r.1 = m') ∨ (d.1 = j + 3 + m' ∧ 2 * r.1 + 1 = m') then B ⟨m' + 3, by omega⟩ else 0))) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hite : ∀ (P Q : Prop) [Decidable P] [Decidable Q] (x : R), (P ↔ Q) →
        (if P then x else 0) = if Q then x else 0 := fun _ _ _ _ _ h ↦ by simp only [h]
    have hor : ∀ (P Q : Prop) [Decidable P] [Decidable Q] (x : R), ¬ (P ∧ Q) →
        (if P then x else 0) + (if Q then x else 0) = if P ∨ Q then x else 0 :=
      fun P Q _ _ _ h ↦ by by_cases hp : P <;> by_cases hq : Q <;> simp [hp, hq] <;> exact absurd ⟨hp, hq⟩ h
    by_cases hrg : 2 * r.1 ≤ d.1 ∧ d.1 - 2 * r.1 < 2 * j + 3 + 2
    · rw [dif_tC hrg, hw0]; dsimp only
      have d1 : (2 * r.1 < m' + 1 ∧ d.1 - 2 * r.1 = j) ↔ (d.1 = j + 2 * r.1 ∧ 2 * r.1 < m' + 1) := by omega
      have d2 : (2 * r.1 + 1 < m' + 1 ∧ d.1 - 2 * r.1 = j + 1) ↔ (d.1 = j + 1 + 2 * r.1 ∧ 2 * r.1 + 1 < m' + 1) := by omega
      have d3 : (r.1 < m' + 1 ∧ d.1 - 2 * r.1 = 0) ↔ (d.1 = 2 * r.1 ∧ r.1 < m' + 1) := by omega
      have h1 := hor (2 * r.1 = m' ∧ d.1 - 2 * r.1 = j + 1) (2 * r.1 + 1 = m' ∧ d.1 - 2 * r.1 = j + 2) (B ⟨m' + 1, by omega⟩) (by omega)
      have h2 := hor (2 * r.1 = m' ∧ d.1 - 2 * r.1 = j + 2) (2 * r.1 + 1 = m' ∧ d.1 - 2 * r.1 = j + 3) (B ⟨m' + 2, by omega⟩) (by omega)
      have h3 := hor (2 * r.1 = m' ∧ d.1 - 2 * r.1 = j + 3) (2 * r.1 + 1 = m' ∧ d.1 - 2 * r.1 = j + 4) (B ⟨m' + 3, by omega⟩) (by omega)
      rw [hite _ _ _ (show ((2 * r.1 = m' ∧ d.1 - 2 * r.1 = j + 1) ∨ (2 * r.1 + 1 = m' ∧ d.1 - 2 * r.1 = j + 2)) ↔ _ by omega : _ ↔ (d.1 = j + 1 + m' ∧ 2 * r.1 = m') ∨ (d.1 = j + 1 + m' ∧ 2 * r.1 + 1 = m'))] at h1
      rw [hite _ _ _ (show ((2 * r.1 = m' ∧ d.1 - 2 * r.1 = j + 2) ∨ (2 * r.1 + 1 = m' ∧ d.1 - 2 * r.1 = j + 3)) ↔ _ by omega : _ ↔ (d.1 = j + 2 + m' ∧ 2 * r.1 = m') ∨ (d.1 = j + 2 + m' ∧ 2 * r.1 + 1 = m'))] at h2
      rw [hite _ _ _ (show ((2 * r.1 = m' ∧ d.1 - 2 * r.1 = j + 3) ∨ (2 * r.1 + 1 = m' ∧ d.1 - 2 * r.1 = j + 4)) ↔ _ by omega : _ ↔ (d.1 = j + 3 + m' ∧ 2 * r.1 = m') ∨ (d.1 = j + 3 + m' ∧ 2 * r.1 + 1 = m'))] at h3
      simp only [d1, d2, d3,
        show (r.1 = m' ∧ d.1 - 2 * r.1 = 2) ↔ (d.1 = 2 + 2 * m' ∧ r.1 = m') by omega,
        show (r.1 = m' ∧ d.1 - 2 * r.1 = 4) ↔ (d.1 = 4 + 2 * m' ∧ r.1 = m') by omega,
        show (r.1 = m' + 1 ∧ d.1 - 2 * r.1 = 4) ↔ (d.1 = 4 + 2 * (m' + 1) ∧ r.1 = m' + 1) by omega]
      rw [← h1, ← h2, ← h3]; ring
    · rw [dif_fC hrg]
      simp only [show ¬ (d.1 = 2 * r.1 ∧ r.1 < m' + 1) by omega,
        show ¬ (d.1 = 2 + 2 * m' ∧ r.1 = m') by omega,
        show ¬ (d.1 = 4 + 2 * m' ∧ r.1 = m') by omega,
        show ¬ (d.1 = 4 + 2 * (m' + 1) ∧ r.1 = m' + 1) by omega,
        show ¬ (d.1 = j + 2 * r.1 ∧ 2 * r.1 < m' + 1) by omega,
        show ¬ (d.1 = j + 1 + 2 * r.1 ∧ 2 * r.1 + 1 < m' + 1) by omega,
        show ¬ ((d.1 = j + 1 + m' ∧ 2 * r.1 = m') ∨ (d.1 = j + 1 + m' ∧ 2 * r.1 + 1 = m')) by omega,
        show ¬ ((d.1 = j + 2 + m' ∧ 2 * r.1 = m') ∨ (d.1 = j + 2 + m' ∧ 2 * r.1 + 1 = m')) by omega,
        show ¬ ((d.1 = j + 3 + m' ∧ 2 * r.1 = m') ∨ (d.1 = j + 3 + m' ∧ 2 * r.1 + 1 = m')) by omega,
        ↓reduceIte, ↓reduceDIte, add_zero, neg_zero]
  rw [hsplit]
  congr 1
  · congr 1
    by_cases h : d.1 < 2 * (m' + 3) + 1 ∧ d.1 % 2 = 0
    · rw [dif_tC h]
      by_cases h1 : d.1 / 2 < m' + 1
      · let r0 : Fin (m' + 2) := ⟨d.1 / 2, by omega⟩
        rw [Finset.sum_eq_single r0]
        · rw [dif_tC (by dsimp [r0]; omega), if_fC (by omega), if_fC (by omega), if_fC (by omega)]; simp [r0]
        · intro r _ hr; rw [dif_fC (fun hc ↦ hr (Fin.ext (by dsimp [r0]; omega))),
            if_fC (by omega), if_fC (by omega), if_fC (by omega)]; simp
        · intro ha; exact absurd (Finset.mem_univ r0) ha
      · by_cases h2 : d.1 = 2 + 2 * m'
        · rw [Finset.sum_eq_single ⟨m', by omega⟩]
          · rw [dif_fC (by omega), if_tC ⟨h2, rfl⟩, if_fC (by omega), if_fC (by omega)]
            simp [show (⟨d.1 / 2, by omega⟩ : Fin (m' + 4)) = ⟨m' + 1, by omega⟩ from Fin.ext (by dsimp only; omega)]
          · intro r _ hr; rw [dif_fC (by omega), if_fC (fun hc ↦ hr (Fin.ext hc.2)),
              if_fC (by omega), if_fC (by omega)]; simp
          · intro ha; exact absurd (Finset.mem_univ _) ha
        · by_cases h3 : d.1 = 4 + 2 * m'
          · rw [Finset.sum_eq_single ⟨m', by omega⟩]
            · rw [dif_fC (by omega), if_fC (by omega), if_tC ⟨h3, rfl⟩, if_fC (by omega)]
              simp [show (⟨d.1 / 2, by omega⟩ : Fin (m' + 4)) = ⟨m' + 2, by omega⟩ from Fin.ext (by dsimp only; omega)]
            · intro r _ hr; rw [dif_fC (by omega), if_fC (by omega),
                if_fC (fun hc ↦ hr (Fin.ext hc.2)), if_fC (by omega)]; simp
            · intro ha; exact absurd (Finset.mem_univ _) ha
          · have h4 : d.1 = 4 + 2 * (m' + 1) := by omega
            rw [Finset.sum_eq_single (Fin.last (m' + 1))]
            · rw [dif_fC (by simp), if_fC (by omega), if_fC (by omega), if_tC ⟨h4, rfl⟩]
              simp [show (⟨d.1 / 2, by omega⟩ : Fin (m' + 4)) = ⟨m' + 3, by omega⟩ from Fin.ext (by dsimp only; omega)]
            · intro r _ hr; rw [dif_fC (by omega), if_fC (by omega), if_fC (by omega),
                if_fC (fun hc ↦ hr (Fin.ext (by simp [hc.2])))]; simp
            · intro ha; exact absurd (Finset.mem_univ _) ha
    · rw [dif_fC h]; exact Finset.sum_eq_zero fun r _ ↦ by split_ifs <;> first | omega | simp
  · by_cases h : j ≤ d.1 ∧ d.1 - j < m' + 3 + 1
    · rw [dif_tC h]
      by_cases h1 : d.1 - j < m' + 1
      · let r0 : Fin (m' + 2) := ⟨(d.1 - j) / 2, by omega⟩
        rw [Finset.sum_eq_single r0]
        · by_cases hmod : (d.1 - j) % 2 = 0
          · rw [dif_tC (by dsimp [r0]; omega), dif_fC (by dsimp [r0]; omega),
              if_fC (by omega), if_fC (by omega), if_fC (by omega)]
            simp only [add_zero]; exact congrArg B (Fin.ext (by dsimp [r0]; omega))
          · rw [dif_fC (by dsimp [r0]; omega), dif_tC (by dsimp [r0]; omega),
              if_fC (by omega), if_fC (by omega), if_fC (by omega)]
            simp only [zero_add, add_zero]; exact congrArg B (Fin.ext (by dsimp [r0]; omega))
        · intro r _ hr
          rw [dif_fC (fun hc ↦ hr (Fin.ext (by dsimp [r0]; omega))),
            dif_fC (fun hc ↦ hr (Fin.ext (by dsimp [r0]; omega))),
            if_fC (by omega), if_fC (by omega), if_fC (by omega)]; simp
        · intro ha; exact absurd (Finset.mem_univ r0) ha
      · let r0 : Fin (m' + 2) := ⟨m' / 2, by omega⟩
        have hpar : 2 * r0.1 = m' ∨ 2 * r0.1 + 1 = m' := by dsimp [r0]; omega
        rw [Finset.sum_eq_single r0]
        · have hd123 : d.1 = j + 1 + m' ∨ d.1 = j + 2 + m' ∨ d.1 = j + 3 + m' := by omega
          rcases hd123 with hd1 | hd2 | hd3
          · rw [dif_fC (by omega), dif_fC (by omega),
              if_tC (by rcases hpar with hp | hp; exact Or.inl ⟨hd1, hp⟩; exact Or.inr ⟨hd1, hp⟩),
              if_fC (by omega), if_fC (by omega)]
            simp only [zero_add, add_zero]; exact congrArg B (Fin.ext (by dsimp only; omega))
          · rw [dif_fC (by omega), dif_fC (by omega), if_fC (by omega),
              if_tC (by rcases hpar with hp | hp; exact Or.inl ⟨hd2, hp⟩; exact Or.inr ⟨hd2, hp⟩),
              if_fC (by omega)]
            simp only [zero_add, add_zero]; exact congrArg B (Fin.ext (by dsimp only; omega))
          · rw [dif_fC (by omega), dif_fC (by omega), if_fC (by omega), if_fC (by omega),
              if_tC (by rcases hpar with hp | hp; exact Or.inl ⟨hd3, hp⟩; exact Or.inr ⟨hd3, hp⟩)]
            simp only [zero_add]; exact congrArg B (Fin.ext (by dsimp only; omega))
        · intro r _ hr
          have hne : ¬ (2 * r.1 = m') ∧ ¬ (2 * r.1 + 1 = m') :=
            ⟨fun hc ↦ hr (Fin.ext (by dsimp [r0]; omega)), fun hc ↦ hr (Fin.ext (by dsimp [r0]; omega))⟩
          rw [dif_fC (by omega), dif_fC (by omega),
            if_fC (by intro hc; rcases hc with hc | hc; exact hne.1 hc.2; exact hne.2 hc.2),
            if_fC (by intro hc; rcases hc with hc | hc; exact hne.1 hc.2; exact hne.2 hc.2),
            if_fC (by intro hc; rcases hc with hc | hc; exact hne.1 hc.2; exact hne.2 hc.2)]; simp
        · intro ha; exact absurd (Finset.mem_univ r0) ha
    · rw [dif_fC h]; exact Finset.sum_eq_zero fun r _ ↦ by split_ifs <;> first | omega | simp

set_option maxHeartbeats 800000 in
/-- Exact Layer-F twist of `gCoreP_bP R i j B`: equals `-B(z^2) + z^j B(z)` for all `i, j`! -/
lemma twist_F_bP (i j : ℕ) (B : Fin (i + 1) → R) (d : Fin (2 * (i + j) + 1)) :
    gCorePTwist R i j (gCoreP_bP R i j B) d =
      -(if h : d.1 < 2 * i + 1 ∧ d.1 % 2 = 0 then B ⟨d.1 / 2, by omega⟩ else 0) +
      (if h : j ≤ d.1 ∧ d.1 - j < i + 1 then B ⟨d.1 - j, h.2⟩ else 0) := by
  let bP := ((gAPBPSDR R i j).i 1 (fun _ ↦ (0, B))).2
  have haP_zero : ((gAPBPSDR R i j).i 1 (fun _ ↦ (0, B))).1 = 0 := by
    refine Prod.ext (funext fun h ↦ funext fun k ↦ funext fun u ↦ ?_)
      (funext fun h ↦ funext fun k ↦ funext fun u ↦ ?_)
    · have hi : (KronKind.pPrimeKind i).deg = 0 := by
        have := h.down; rcases i with _ | _ | _ | _ <;> dsimp [KronKind.pPrimeKind, KronKind.deg] at * <;> omega
      rw [(gAPBPSDR_i_eval R i j 0 B).1 hi k u]
      rcases i with _ | _ | _ | _
      · dsimp only; split_ifs <;> rfl
      · dsimp only; split_ifs <;> rfl
      · rfl
      · dsimp [KronKind.pPrimeKind, KronKind.deg] at hi; omega
    · rcases i with _ | _ | _ | m'
      · exfalso; have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega
      · exfalso; have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega
      · exfalso; have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at *; omega
      · rw [(gAPBPSDR_i_eval_ge3 R m' j 0 B).1 k u]; split_ifs <;> simp <;> rfl
  have hcp_eq : gCoreP_bP R i j B = (0, ((0, ((0, bP), 0)), 0)) := by
    dsimp only [gCoreP_bP, bP]; rw [← haP_zero]
  rw [hcp_eq]
  have h_eVec_tq0 : ∀ (k : Fin 3) (c : R) (u : Fin (j + 3)),
      (((graphRaw R j).action false (at_ R * aq0 R k)).unop (c • eVec R j) 6).1 u =
        if u.1 = j + k.1 then -c else 0 := fun k c u ↦ by
    rw [act_mulC, act_pAC, act_pAC, map_smul, map_smul]
    have ht : (graphRaw R j).labelEnd .t (eVec R j) = hVec R j := graphRaw_t_eVec R j
    rw [ht, labelEnd_q0_hVec, Pi.smul_apply, Prod.smul_fst, Pi.smul_apply,
      Pi.neg_apply, Prod.fst_neg, Pi.neg_apply, qTgtVec, singleV_apply_self, smul_eq_mul]; dsimp only; rw [Pi.single_apply]
    by_cases hu : u.1 = j + k.1
    · rw [if_tC hu, if_tC (Fin.ext hu)]; ring
    · rw [if_fC hu, if_fC (fun hc ↦ hu (congrArg Fin.val hc))]; ring
  have h_eVec_gq1 : ∀ (k : Fin 3) (c : R) (u : Fin (j + 3)),
      (((graphRaw R j).action false (ag R * aq1 R k)).unop (c • eVec R j) 6).1 u =
        if u.1 = k.1 then c else 0 := fun k c u ↦ by
    rw [act_mulC, act_pAC, act_pAC, map_smul, map_smul]
    have hg : (graphRaw R j).labelEnd .g (eVec R j) = hVec R j := graphRaw_g_eVec R j
    rw [hg, labelEnd_q1_hVec, Pi.smul_apply, Prod.smul_fst, Pi.smul_apply,
      qTgtVec, singleV_apply_self, smul_eq_mul]; dsimp only; rw [Pi.single_apply]
    by_cases hu : u.1 = k.1
    · rw [if_tC hu, if_tC (Fin.ext hu)]; ring
    · rw [if_fC hu, if_fC (fun hc ↦ hu (congrArg Fin.val hc))]; ring
  rcases i with _ | _ | _ | m'
  · -- i = 0
    let cp : GCorePX R 0 j 1 := (0, ((0, ((0, bP), 0)), 0))
    let f : P1Var0 R 0 j 1 := gBlocksToP1Var R 0 j 1 ((0, 0), (0, cp))
    have hV : p1VVal f = 0 := p1VVal_gCoreP_zero R cp rfl rfl rfl rfl
    have hb2_0 : bP.2 = 0 := funext fun h ↦ by have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at this; omega
    have hAne : ∀ (l : P1Label) (hl0 : l.isPin = false), (∀ k, l ≠ .abv 1 k) →
        ∀ x, p1AVal f (pA R (withPin := false) l hl0) x = 0 := fun l hl0 hb x ↦
      p1AVal_gCoreP_zero_of_label R cp l hl0
        ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl,
         fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun k h ↦ absurd h (hb k), fun _ _ ↦ hb2_0,
         fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl⟩ x
    have hab := p1AVal_gCoreP_ab_vecs R (i := 0) (j := j) 0 bP
    have hev := gAPBPSDR_i_eval R 0 j 0 B
    have hiota1_0 : ∀ x, p1AVal (p1VarD f) (aiota1 R) x = 0 := fun x ↦ by
      have h0 : p1AVal (p1VarD f) (pA R .iota1 rfl) = 0 :=
        p1AVal_d_eq_zero_of_v_and_bdry R f ⟨.iota1, rfl⟩ (fun y ↦ by rw [hV]; simp) (fun y ↦ p1AVal_zero_path R f y)
      rw [h0]; rfl
    have hr6_0 : ∀ k x, p1AVal (p1VarD f) (ar6 R k) x = 0 := fun k x ↦ by
      have h0 : p1AVal (p1VarD f) (pA R (.rel6 k) rfl) = 0 := by
        apply p1AVal_d_eq_zero_of_v_and_bdry R f ⟨.rel6 k, rfl⟩
        · intro y; rw [hV]; simp
        · intro y
          have hpa : ∀ (p : pathAlgebra R (P1V false)), (p = pa0 R ∨ p = pa1 R) → ∀ z, p1AVal f p z = 0 := by
            rintro p (rfl | rfl) z <;> exact p1AVal_mul_zero_both R f _ _
              (fun w ↦ p1AVal_mul_zero_both R f _ _ (hAne .h1 rfl (by intro _ h; cases h)) (hAne (.kron 1 true) rfl (by intro _ h; cases h)) w)
              (hAne _ rfl (by intro _ h; cases h)) z
          fin_cases k
          · dsimp only [p1LabelBoundary]; rw [p1AVal_sub_path,
              p1AVal_mul_zero_both R f _ _ (fun z ↦ p1AVal_mul_zero_both R f _ _ (hAne .iota1 rfl (by intro _ h; cases h)) (fun w ↦ by rw [p1AVal_sub_path, hAne (.abv 0 0) rfl (by intro _ h; cases h), hAne (.abv 2 0) rfl (by intro _ h; cases h), sub_self]) z) (hAne .t rfl (by intro _ h; cases h)),
              p1AVal_mul_zero_both R f _ _ (hpa _ (Or.inl rfl)) (hAne .g rfl (by intro _ h; cases h)), sub_self]
          · dsimp only [p1LabelBoundary]; rw [p1AVal_add_path,
              p1AVal_mul_zero_both R f _ _ (fun z ↦ p1AVal_mul_zero_both R f _ _ (hAne .iota1 rfl (by intro _ h; cases h)) (fun w ↦ by rw [p1AVal_sub_path, hAne (.abv 0 1) rfl (by intro _ h; cases h), hAne (.abv 2 1) rfl (by intro _ h; cases h), sub_self]) z) (hAne .t rfl (by intro _ h; cases h)),
              p1AVal_mul_zero_both R f _ _ (hAne (.mn 0) rfl (by intro _ h; cases h)) (hAne .g rfl (by intro _ h; cases h)), add_zero]
          · dsimp only [p1LabelBoundary]; rw [p1AVal_sub_path,
              p1AVal_mul_zero_both R f _ _ (fun z ↦ p1AVal_mul_zero_both R f _ _ (hAne .iota1 rfl (by intro _ h; cases h)) (fun w ↦ by rw [p1AVal_sub_path, hAne (.abv 0 2) rfl (by intro _ h; cases h), hAne (.abv 2 2) rfl (by intro _ h; cases h), sub_self]) z) (hAne .t rfl (by intro _ h; cases h)),
              p1AVal_mul_zero_both R f _ _ (hpa _ (Or.inr rfl)) (hAne .g rfl (by intro _ h; cases h)), sub_self]
      rw [h0]; rfl
    have h71 : ∀ u : Fin (j + 3), (p1AVal (p1VarD f) (ar7_1 R) (pSrcVec1 R 0 0) 6).1 u =
        -(if u.1 = 0 then B 0 else 0) + (if u.1 = j then B 0 else 0) := fun u ↦ by
      rw [p1AVal_d_pA R f .rel7_1 rfl (pSrcVec1_mem_deg0C R 0 (by decide) 0), hV]
      simp only [LinearMap.zero_apply, map_zero, sub_self, zero_add, gradedSign_smul_eq,
        Int.negOnePow_one, Int.negOnePow_zero, one_smul]
      change (((-1 : ℤˣ) • p1AVal f (p1LabelBoundary R .rel7_1) (pSrcVec1 R 0 0)) 6).1 u = _
      have hi1 : (graphRaw R 0).labelEnd .iota1 (pSrcVec1 R 0 0) = ppSrcVec R 0 0 + oSrcVec R 0 1 :=
        (graphRaw_iota1_pa_on_pSrcVec1 R 0 (Or.inl rfl)).1
      have hpa : ((graphRaw R 0).action false (pA R .h1 rfl * pA R (.kron 1 true) rfl)).unop (pSrcVec1 R 0 0) = ppSrcVec R 0 0 :=
        (graphRaw_iota1_pa_on_pSrcVec1 R 0 (Or.inl rfl)).2
      have hdot_term : ∀ m : Fin 3, (p1AVal f (ab R m * at_ R * aq0 R m) (ppSrcVec R 0 0 + oSrcVec R 0 1) 6).1 u =
          if m.1 = 0 ∧ u.1 = j then -(B 0) else 0 := fun m ↦ by
        rw [p1AVal_mul_right_zero R f _ _ (hAne (.q 0 m) rfl (by intro _ h; cases h)),
          p1AVal_mul_right_zero R f _ _ (hAne .t rfl (by intro _ h; cases h)),
          map_add, hab.2.2.2.1, add_zero, hab.2.1, dif_tC rfl, hev.2 rfl m 0]
        dsimp only; simp only [Fin.val_zero]
        have hact := h_eVec_tq0 m (if m.1 = 0 then B 0 else 0) u
        rw [act_mulC] at hact; dsimp only [at_, aq0] at hact; rw [hact]; split_ifs <;> first | omega | simp
      have hpb_term : ∀ (m k : Fin 3),
          (p1AVal f (ah1 R * xR R * ab R m * ag R * aq1 R k) (pSrcVec1 R 0 0) 6).1 u =
            if m.1 = 0 ∧ u.1 = k.1 then B 0 else 0 := fun m k ↦ by
        rw [p1AVal_mul_right_zero R f _ _ (hAne (.q 1 k) rfl (by intro _ h; cases h)),
          p1AVal_mul_right_zero R f _ _ (hAne .g rfl (by intro _ h; cases h)),
          p1AVal_mul_left_zero R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _ (hAne .h1 rfl (by intro _ h; cases h)) (hAne (.kron 1 true) rfl (by intro _ h; cases h)) y),
          hpa, hab.2.1, dif_tC rfl, hev.2 rfl m 0]
        dsimp only; simp only [Fin.val_zero]
        have hact := h_eVec_gq1 k (if m.1 = 0 then B 0 else 0) u
        rw [act_mulC] at hact; dsimp only [ag, aq1] at hact; rw [hact]; split_ifs <;> first | omega | rfl
      dsimp only [p1LabelBoundary, dot3, pb0, pb1]
      rw [p1AVal_add_path, p1AVal_add_path, p1AVal_sub_path,
        p1AVal_mul_zero_both R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _ (hAne (.mn 1) rfl (by intro _ h; cases h)) (hAne .g rfl (by intro _ h; cases h)) y) (hAne (.q 1 1) rfl (by intro _ h; cases h)),
        sub_zero, p1AVal_mul_left_zero R f (aiota1 R) _ (hAne .iota1 rfl (by intro _ h; cases h)),
        act_pAC, hi1, p1AVal_add_path, p1AVal_add_path]
      simp only [Units.neg_smul, one_smul, Pi.neg_apply, Prod.fst_neg, Pi.add_apply, Prod.fst_add,
        hdot_term 0, hdot_term 1, hdot_term 2, hpb_term 0 0, hpb_term 1 2,
        Fin.val_zero, Fin.val_one, Fin.val_two, true_and, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
        false_and, ↓reduceIte, add_zero, show (if u.1 = j then -(B 0) else 0) = -(if u.1 = j then B 0 else 0) by split_ifs <;> simp]; ring
    have hmatch : (if h : d.1 < j + 3 then -(if d.1 = 0 then B 0 else 0) + (if d.1 = j then B 0 else 0) else 0) =
        -(if h : d.1 < 2 * 0 + 1 ∧ d.1 % 2 = 0 then B ⟨d.1 / 2, by omega⟩ else 0) +
        (if h : j ≤ d.1 ∧ d.1 - j < 0 + 1 then B ⟨d.1 - j, h.2⟩ else 0) := by
      by_cases h0 : d.1 = 0 <;> by_cases hj0 : d.1 = j
      · rw [dif_tC (by omega), if_tC h0, if_tC hj0, dif_tC (by omega), dif_tC (by omega)]
        simp [show (⟨d.1 / 2, by omega⟩ : Fin 1) = 0 from Fin.ext (by dsimp only; omega),
              show (⟨d.1 - j, by omega⟩ : Fin 1) = 0 from Fin.ext (by dsimp only; omega)]
      · rw [dif_tC (by omega), if_tC h0, if_fC hj0, dif_tC (by omega), dif_fC (by omega)]
        simp [show (⟨d.1 / 2, by omega⟩ : Fin 1) = 0 from Fin.ext (by dsimp only; omega)]
      · rw [dif_tC (by omega), if_fC h0, if_tC hj0, dif_fC (by omega), dif_tC (by omega)]
        simp [show (⟨d.1 - j, by omega⟩ : Fin 1) = 0 from Fin.ext (by dsimp only; omega)]
      · rw [dif_fC (by omega : ¬ (d.1 < 2 * 0 + 1 ∧ d.1 % 2 = 0)), dif_fC (by omega : ¬ (j ≤ d.1 ∧ d.1 - j < 0 + 1))]; split_ifs <;> simp
    have hf0 := fSDR_p_δ_le1_of_zero R (Or.inl rfl) (gCorePRest R 0 j cp) d
      (fun k x ↦ by rw [restToP1Var_gCorePRest]; exact hr6_0 k x)
      (fun x ↦ by rw [restToP1Var_gCorePRest]; exact hiota1_0 x)
    rw [gCorePTwist, hf0]; simp only [restToP1Var_gCorePRest]
    rw [← hmatch]; by_cases h : d.1 < j + 3
    · rw [dif_tC h, dif_tC h]; exact h71 ⟨d.1, h⟩
    · rw [dif_fC h, dif_fC h]
  · -- i = 1
    let cp : GCorePX R 1 j 1 := (0, ((0, ((0, bP), 0)), 0))
    let f : P1Var0 R 1 j 1 := gBlocksToP1Var R 1 j 1 ((0, 0), (0, cp))
    have hV : p1VVal f = 0 := p1VVal_gCoreP_zero R cp rfl rfl rfl rfl
    have hb2_0 : bP.2 = 0 := funext fun h ↦ by have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at this; omega
    have hAne : ∀ (l : P1Label) (hl0 : l.isPin = false), (∀ k, l ≠ .abv 1 k) →
        ∀ x, p1AVal f (pA R (withPin := false) l hl0) x = 0 := fun l hl0 hb x ↦
      p1AVal_gCoreP_zero_of_label R cp l hl0
        ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl,
         fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun k h ↦ absurd h (hb k), fun _ _ ↦ hb2_0,
         fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl⟩ x
    have hab := p1AVal_gCoreP_ab_vecs R (i := 1) (j := j) 0 bP
    have hev := gAPBPSDR_i_eval R 1 j 0 B
    have hiota1_0 : ∀ x, p1AVal (p1VarD f) (aiota1 R) x = 0 := fun x ↦ by
      have h0 : p1AVal (p1VarD f) (pA R .iota1 rfl) = 0 :=
        p1AVal_d_eq_zero_of_v_and_bdry R f ⟨.iota1, rfl⟩ (fun y ↦ by rw [hV]; simp) (fun y ↦ p1AVal_zero_path R f y)
      rw [h0]; rfl
    have hr6_0 : ∀ k x, p1AVal (p1VarD f) (ar6 R k) x = 0 := fun k x ↦ by
      have h0 : p1AVal (p1VarD f) (pA R (.rel6 k) rfl) = 0 := by
        apply p1AVal_d_eq_zero_of_v_and_bdry R f ⟨.rel6 k, rfl⟩
        · intro y; rw [hV]; simp
        · intro y
          have hpa : ∀ (p : pathAlgebra R (P1V false)), (p = pa0 R ∨ p = pa1 R) → ∀ z, p1AVal f p z = 0 := by
            rintro p (rfl | rfl) z <;> exact p1AVal_mul_zero_both R f _ _
              (fun w ↦ p1AVal_mul_zero_both R f _ _ (hAne .h1 rfl (by intro _ h; cases h)) (hAne (.kron 1 true) rfl (by intro _ h; cases h)) w)
              (hAne _ rfl (by intro _ h; cases h)) z
          fin_cases k
          · dsimp only [p1LabelBoundary]; rw [p1AVal_sub_path,
              p1AVal_mul_zero_both R f _ _ (fun z ↦ p1AVal_mul_zero_both R f _ _ (hAne .iota1 rfl (by intro _ h; cases h)) (fun w ↦ by rw [p1AVal_sub_path, hAne (.abv 0 0) rfl (by intro _ h; cases h), hAne (.abv 2 0) rfl (by intro _ h; cases h), sub_self]) z) (hAne .t rfl (by intro _ h; cases h)),
              p1AVal_mul_zero_both R f _ _ (hpa _ (Or.inl rfl)) (hAne .g rfl (by intro _ h; cases h)), sub_self]
          · dsimp only [p1LabelBoundary]; rw [p1AVal_add_path,
              p1AVal_mul_zero_both R f _ _ (fun z ↦ p1AVal_mul_zero_both R f _ _ (hAne .iota1 rfl (by intro _ h; cases h)) (fun w ↦ by rw [p1AVal_sub_path, hAne (.abv 0 1) rfl (by intro _ h; cases h), hAne (.abv 2 1) rfl (by intro _ h; cases h), sub_self]) z) (hAne .t rfl (by intro _ h; cases h)),
              p1AVal_mul_zero_both R f _ _ (hAne (.mn 0) rfl (by intro _ h; cases h)) (hAne .g rfl (by intro _ h; cases h)), add_zero]
          · dsimp only [p1LabelBoundary]; rw [p1AVal_sub_path,
              p1AVal_mul_zero_both R f _ _ (fun z ↦ p1AVal_mul_zero_both R f _ _ (hAne .iota1 rfl (by intro _ h; cases h)) (fun w ↦ by rw [p1AVal_sub_path, hAne (.abv 0 2) rfl (by intro _ h; cases h), hAne (.abv 2 2) rfl (by intro _ h; cases h), sub_self]) z) (hAne .t rfl (by intro _ h; cases h)),
              p1AVal_mul_zero_both R f _ _ (hpa _ (Or.inr rfl)) (hAne .g rfl (by intro _ h; cases h)), sub_self]
      rw [h0]; rfl
    have h71 : ∀ u : Fin (j + 3), (p1AVal (p1VarD f) (ar7_1 R) (pSrcVec1 R 1 0) 6).1 u =
        -(if u.1 = 0 then B 0 else 0) - (if u.1 = 2 then B 1 else 0) +
        (if u.1 = j then B 0 else 0) + (if u.1 = j + 1 then B 1 else 0) := fun u ↦ by
      rw [p1AVal_d_pA R f .rel7_1 rfl (pSrcVec1_mem_deg0C R 1 (by decide) 0), hV]
      simp only [LinearMap.zero_apply, map_zero, sub_self, zero_add, gradedSign_smul_eq,
        Int.negOnePow_one, Int.negOnePow_zero, one_smul]
      change (((-1 : ℤˣ) • p1AVal f (p1LabelBoundary R .rel7_1) (pSrcVec1 R 1 0)) 6).1 u = _
      have hi1 : (graphRaw R 1).labelEnd .iota1 (pSrcVec1 R 1 0) = ppSrcVec R 1 0 + oSrcVec R 1 1 :=
        (graphRaw_iota1_pa_on_pSrcVec1 R 1 (Or.inr rfl)).1
      have hpa : ((graphRaw R 1).action false (pA R .h1 rfl * pA R (.kron 1 true) rfl)).unop (pSrcVec1 R 1 0) = ppSrcVec R 1 0 :=
        (graphRaw_iota1_pa_on_pSrcVec1 R 1 (Or.inr rfl)).2
      have hdot_term : ∀ m : Fin 3, (p1AVal f (ab R m * at_ R * aq0 R m) (ppSrcVec R 1 0 + oSrcVec R 1 1) 6).1 u =
          if h : m.1 < 2 ∧ u.1 = j + m.1 then -(B ⟨m.1, h.1⟩) else 0 := fun m ↦ by
        rw [p1AVal_mul_right_zero R f _ _ (hAne (.q 0 m) rfl (by intro _ h; cases h)),
          p1AVal_mul_right_zero R f _ _ (hAne .t rfl (by intro _ h; cases h)),
          map_add, hab.2.2.2.1, add_zero, hab.2.1, dif_tC rfl, hev.2 rfl m 0]
        have hact := h_eVec_tq0 m (if h : (0 : Fin 2).1 ≤ m.1 ∧ m.1 < (0 : Fin 2).1 + 2 then B ⟨m.1 - (0 : Fin 2).1, by omega⟩ else 0) u
        rw [act_mulC] at hact; rw [hact]
        by_cases h : m.1 < 2 ∧ u.1 = j + m.1
        · rw [if_tC h.2, dif_tC (by simp; omega), dif_tC h]; exact congrArg (fun x ↦ -(B x)) (Fin.ext (by simp))
        · rw [dif_fC h]; split_ifs <;> first | omega | simp
      have hpb_term : ∀ (m k : Fin 3),
          (p1AVal f (ah1 R * xR R * ab R m * ag R * aq1 R k) (pSrcVec1 R 1 0) 6).1 u =
            if h : m.1 < 2 ∧ u.1 = k.1 then B ⟨m.1, h.1⟩ else 0 := fun m k ↦ by
        rw [p1AVal_mul_right_zero R f _ _ (hAne (.q 1 k) rfl (by intro _ h; cases h)),
          p1AVal_mul_right_zero R f _ _ (hAne .g rfl (by intro _ h; cases h)),
          p1AVal_mul_left_zero R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _ (hAne .h1 rfl (by intro _ h; cases h)) (hAne (.kron 1 true) rfl (by intro _ h; cases h)) y),
          hpa, hab.2.1, dif_tC rfl, hev.2 rfl m 0]
        have hact := h_eVec_gq1 k (if h : (0 : Fin 2).1 ≤ m.1 ∧ m.1 < (0 : Fin 2).1 + 2 then B ⟨m.1 - (0 : Fin 2).1, by omega⟩ else 0) u
        rw [act_mulC] at hact; rw [hact]
        by_cases h : m.1 < 2 ∧ u.1 = k.1
        · rw [if_tC h.2, dif_tC (by simp; omega), dif_tC h]; exact congrArg B (Fin.ext (by simp))
        · rw [dif_fC h]; split_ifs <;> first | omega | rfl
      dsimp only [p1LabelBoundary, dot3, pb0, pb1]
      rw [p1AVal_add_path, p1AVal_add_path, p1AVal_sub_path,
        p1AVal_mul_zero_both R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _ (hAne (.mn 1) rfl (by intro _ h; cases h)) (hAne .g rfl (by intro _ h; cases h)) y) (hAne (.q 1 1) rfl (by intro _ h; cases h)),
        sub_zero, p1AVal_mul_left_zero R f (aiota1 R) _ (hAne .iota1 rfl (by intro _ h; cases h)),
        act_pAC, hi1, p1AVal_add_path, p1AVal_add_path]
      simp only [Units.neg_smul, one_smul, Pi.neg_apply, Prod.fst_neg, Pi.add_apply, Prod.fst_add,
        hdot_term 0, hdot_term 1, hdot_term 2, hpb_term 0 0, hpb_term 1 2,
        Fin.val_zero, Fin.val_one, Fin.val_two, Nat.add_zero]
      split_ifs <;> first | omega | ((try simp only [Fin.mk_zero, Fin.mk_one]); ring)
    have hmatch : (if h : d.1 < j + 3 then
        -(if d.1 = 0 then B 0 else 0) - (if d.1 = 2 then B 1 else 0) +
        (if d.1 = j then B 0 else 0) + (if d.1 = j + 1 then B 1 else 0) else 0) =
        -(if h : d.1 < 2 * 1 + 1 ∧ d.1 % 2 = 0 then B ⟨d.1 / 2, by omega⟩ else 0) +
        (if h : j ≤ d.1 ∧ d.1 - j < 1 + 1 then B ⟨d.1 - j, h.2⟩ else 0) := by
      by_cases hlt : d.1 < j + 3
      · rw [dif_tC hlt]
        have hL : -(if d.1 = 0 then B 0 else 0) - (if d.1 = 2 then B 1 else 0) =
            -(if h : d.1 < 2 * 1 + 1 ∧ d.1 % 2 = 0 then B ⟨d.1 / 2, by omega⟩ else 0) := by
          by_cases h0 : d.1 = 0
          · rw [if_tC h0, if_fC (by omega), dif_tC (by omega)]
            simp [show (⟨d.1 / 2, by omega⟩ : Fin 2) = 0 from Fin.ext (by dsimp only; omega)]
          · by_cases h2 : d.1 = 2
            · rw [if_fC h0, if_tC h2, dif_tC (by omega)]
              simp [show (⟨d.1 / 2, by omega⟩ : Fin 2) = 1 from Fin.ext (by dsimp only; omega)]
            · rw [if_fC h0, if_fC h2, dif_fC (by omega)]; simp
        have hR : (if d.1 = j then B 0 else 0) + (if d.1 = j + 1 then B 1 else 0) =
            (if h : j ≤ d.1 ∧ d.1 - j < 1 + 1 then B ⟨d.1 - j, h.2⟩ else 0) := by
          by_cases h0 : d.1 = j
          · rw [if_tC h0, if_fC (by omega), dif_tC (by omega)]
            simp [show (⟨d.1 - j, by omega⟩ : Fin 2) = 0 from Fin.ext (by dsimp only; omega)]
          · by_cases h1 : d.1 = j + 1
            · rw [if_fC h0, if_tC h1, dif_tC (by omega)]
              simp [show (⟨d.1 - j, by omega⟩ : Fin 2) = 1 from Fin.ext (by dsimp only; omega)]
            · rw [if_fC h0, if_fC h1, dif_fC (by omega)]; simp
        rw [add_assoc, hL, hR]
      · rw [dif_fC hlt, dif_fC (by omega), dif_fC (by omega)]; simp
    have hf1 := fSDR_p_δ_le1_of_zero R (Or.inr rfl) (gCorePRest R 1 j cp) d
      (fun k x ↦ by rw [restToP1Var_gCorePRest]; exact hr6_0 k x)
      (fun x ↦ by rw [restToP1Var_gCorePRest]; exact hiota1_0 x)
    rw [gCorePTwist, hf1]; simp only [restToP1Var_gCorePRest]
    rw [← hmatch]; by_cases h : d.1 < j + 3
    · rw [dif_tC h, dif_tC h]; exact h71 ⟨d.1, h⟩
    · rw [dif_fC h, dif_fC h]
  · -- i = 2
    let cp : GCorePX R 2 j 1 := (0, ((0, ((0, bP), 0)), 0))
    let f : P1Var0 R 2 j 1 := gBlocksToP1Var R 2 j 1 ((0, 0), (0, cp))
    have hV : p1VVal f = 0 := p1VVal_gCoreP_zero R cp rfl rfl rfl rfl
    have hb2_0 : bP.2 = 0 := funext fun h ↦ by have := h.down; dsimp [KronKind.pPrimeKind, KronKind.deg] at this; omega
    have hAne : ∀ (l : P1Label) (hl0 : l.isPin = false), (∀ k, l ≠ .abv 1 k) →
        ∀ x, p1AVal f (pA R (withPin := false) l hl0) x = 0 := fun l hl0 hb x ↦
      p1AVal_gCoreP_zero_of_label R cp l hl0
        ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl,
         fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun k h ↦ absurd h (hb k), fun _ _ ↦ hb2_0,
         fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl⟩ x
    have hab := p1AVal_gCoreP_ab_vecs R (i := 2) (j := j) 0 bP
    have hev := gAPBPSDR_i_eval R 2 j 0 B
    have ⟨_, hiota_all, hrel6S_0⟩ := p1AVal_d_rel6_rel6S_iota_zero R f hV
      (fun l hl0 hl ↦ hAne l hl0 (by rintro k rfl; simp at hl))
    have h_eVec_tq0k : ∀ (k : Fin 3) (isX : Bool) (c : R) (u : Fin (j + 4)),
        (((graphRaw R j).action false (at_ R * aq0 R k * pA R (.kron 2 isX) rfl)).unop (c • eVec R j) 7).1 u =
          if (if isX then u.1 = j + k.1 else u.1 = j + k.1 + 1) then -c else 0 := fun k isX c u ↦ by
      rw [act_mulC, act_mulC, act_pAC, act_pAC, act_pAC, map_smul, map_smul, map_smul]
      have ht : (graphRaw R j).labelEnd .t (eVec R j) = hVec R j := graphRaw_t_eVec R j
      rw [ht, labelEnd_q0_hVec, map_neg, Pi.smul_apply, Prod.smul_fst, Pi.smul_apply,
        Pi.neg_apply, Prod.fst_neg, Pi.neg_apply, smul_eq_mul]
      change c * -((graphRaw R j).labelEnd (.kron 2 isX) (singleV R (graphRaw R j) 6 (Pi.single ⟨j + k.1, _⟩ 1, 0)) 7).1 u = _
      rw [graphRaw_kron2_on_6_evalC]; have hk := k.2
      cases isX
      · simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hu : u.1 = j + k.1 + 1
        · rw [if_tC hu, dif_tC (by omega : 0 < u.1), Pi.single_apply, if_tC (Fin.ext (by dsimp only; omega))]; ring
        · rw [if_fC hu]; by_cases hu0 : 0 < u.1
          · rw [dif_tC hu0, Pi.single_apply, if_fC (fun hc ↦ hu (by have := congrArg Fin.val hc; dsimp only at this; omega))]; ring
          · rw [dif_fC hu0]; ring
      · simp only [↓reduceIte]
        by_cases hu : u.1 = j + k.1
        · rw [if_tC hu, dif_tC (by omega : u.1 < j + 3), Pi.single_apply, if_tC (Fin.ext (by dsimp only; omega))]; ring
        · rw [if_fC hu]; by_cases hu3 : u.1 < j + 3
          · rw [dif_tC hu3, Pi.single_apply, if_fC (fun hc ↦ hu (by have := congrArg Fin.val hc; dsimp only at this; omega))]; ring
          · rw [dif_fC hu3]; ring
    have h_eVec_gq1k : ∀ (k : Fin 3) (isX : Bool) (c : R) (u : Fin (j + 4)),
        (((graphRaw R j).action false (ag R * aq1 R k * pA R (.kron 2 isX) rfl)).unop (c • eVec R j) 7).1 u =
          if (if isX then u.1 = k.1 else u.1 = k.1 + 1) then c else 0 := fun k isX c u ↦ by
      rw [act_mulC, act_mulC, act_pAC, act_pAC, act_pAC, map_smul, map_smul, map_smul]
      have hg : (graphRaw R j).labelEnd .g (eVec R j) = hVec R j := graphRaw_g_eVec R j
      rw [hg, labelEnd_q1_hVec, Pi.smul_apply, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
      change c * ((graphRaw R j).labelEnd (.kron 2 isX) (singleV R (graphRaw R j) 6 (Pi.single ⟨k.1, _⟩ 1, 0)) 7).1 u = _
      rw [graphRaw_kron2_on_6_evalC]; have hk := k.2
      cases isX
      · simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hu : u.1 = k.1 + 1
        · rw [if_tC hu, dif_tC (by omega : 0 < u.1), Pi.single_apply, if_tC (Fin.ext (by dsimp only; omega))]; ring
        · rw [if_fC hu]; by_cases hu0 : 0 < u.1
          · rw [dif_tC hu0, Pi.single_apply, if_fC (fun hc ↦ hu (by have := congrArg Fin.val hc; dsimp only at this; omega))]; ring
          · rw [dif_fC hu0]; ring
      · simp only [↓reduceIte]
        by_cases hu : u.1 = k.1
        · rw [if_tC hu, dif_tC (by omega : u.1 < j + 3), Pi.single_apply, if_tC (Fin.ext (by dsimp only; omega))]; ring
        · rw [if_fC hu]; by_cases hu3 : u.1 < j + 3
          · rw [dif_tC hu3, Pi.single_apply, if_fC (fun hc ↦ hu (by have := congrArg Fin.val hc; dsimp only at this; omega))]; ring
          · rw [dif_fC hu3]; ring
    have h7S : ∀ (isX : Bool) (u : Fin (j + 4)),
        (p1AVal (p1VarD f) (pA R (.rel7S isX) rfl) (pSrcVec0 R 2 0) 7).1 u =
          if isX then -(if u.1 = 3 then B 2 else 0)
          else -(if h : j ≤ u.1 ∧ u.1 - j < 3 then B ⟨u.1 - j, h.2⟩ else 0) +
               (if u.1 = 2 then B 1 else 0) + (if u.1 = 0 then B 0 else 0) := fun isX u ↦ by
      rw [p1AVal_d_pA R f (.rel7S isX) rfl (pSrcVec0_mem_deg1C R 0 0), hV]
      simp only [LinearMap.zero_apply, map_zero, sub_self, zero_add, gradedSign_smul_eq,
        Int.negOnePow_one, Units.neg_smul, one_smul, neg_neg]
      have hops := graphRaw_src0_ops R 0 0
      dsimp only at hops
      have hqR_term : ∀ (a : pathAlgebra R (P1V false)) (ha : ∀ y, p1AVal f a y = 0)
          (p : pathAlgebra R (P1V false)) (k : Fin 2),
          p1AVal f (a * p * ag R * aq1R R k) (pSrcVec0 R 2 0) = 0 := fun a ha p k ↦ by
        rw [p1AVal_mul_right_zero R f _ _ (hAne (.qR 1 k) rfl (by intro _ h; cases h)),
          act_pAC]
        have h0 : ∀ y, (graphRaw R j).labelEnd (.qR 1 k) y = 0 := fun y ↦ by
          funext w; by_cases hw : w = 7
          · subst hw; rw [(graphRaw R j).labelEnd_apply_self]; simp [P1Label.deg, graphRaw, graphAct10]; funext x; exact x.elim0
          · exact (graphRaw R j).labelEnd_apply_ne hw y
        exact h0 _
      have hM4 : ∀ (a b c d : pathAlgebra R (P1V false)),
          (∀ y, p1AVal f a y = 0) → (∀ y, p1AVal f b y = 0) →
          (∀ y, p1AVal f c y = 0) → (∀ y, p1AVal f d y = 0) →
          p1AVal f (a * b * c * d) (pSrcVec0 R 2 0) = 0 := fun a b c d ha hb hc hd ↦
        p1AVal_mul_zero_both R f _ d (fun y ↦ p1AVal_mul_zero_both R f _ c (fun z ↦ p1AVal_mul_zero_both R f a b ha hb z) hc y) hd _
      have hdot_o : ∀ (q : pathAlgebra R (P1V false)) (hq : ∀ y, p1AVal f q y = 0),
          p1AVal f (dot3 R (ab R) (at_ R) (aq0 R) * q) (oSrcVec R 2 0) = 0 := fun q hq ↦ by
        rw [p1AVal_mul_right_zero R f _ _ hq]; dsimp only [dot3]
        have htk : ∀ m : Fin 3, p1AVal f (ab R m * at_ R * aq0 R m) (oSrcVec R 2 0) = 0 := fun m ↦ by
          rw [p1AVal_mul_right_zero R f _ _ (hAne (.q 0 m) rfl (by intro _ h; cases h)),
            p1AVal_mul_right_zero R f _ _ (hAne .t rfl (by intro _ h; cases h)), hab.2.2.2.1, map_zero, map_zero]
        rw [p1AVal_add_path, p1AVal_add_path, htk 0, htk 1, htk 2, add_zero, add_zero, map_zero]
      have hspb_eval : ∀ (m k : Fin 3) (isX' : Bool),
          (p1AVal f (ah0 R * ab R m * ag R * aq1 R k * pA R (.kron 2 isX') rfl) (pSrcVec0 R 2 0) 7).1 u =
            if (if isX' then u.1 = k.1 else u.1 = k.1 + 1) then B m else 0 := fun m k isX' ↦ by
        rw [p1AVal_mul_right_zero R f _ _ (hAne (.kron 2 isX') rfl (by intro _ h; cases h)),
          p1AVal_mul_right_zero R f _ _ (hAne (.q 1 k) rfl (by intro _ h; cases h)),
          p1AVal_mul_right_zero R f _ _ (hAne .g rfl (by intro _ h; cases h)),
          p1AVal_mul_left_zero R f _ _ (hAne .h0 rfl (by intro _ h; cases h)),
          act_pAC, act_pAC, act_pAC, act_pAC, hops.2.2.2.2.2.1, hab.2.1, dif_tC rfl, hev.2 rfl m 0]
        have hact := h_eVec_gq1k k isX' (B m) u
        rw [act_mulC, act_mulC, act_pAC, act_pAC, act_pAC] at hact; exact hact
      cases isX
      · dsimp only [p1LabelBoundary]
        have h00 : p1AVal f (aiota00 R * tele3 R (ab R) (abR R) (at_ R) (aq0 R) (aq0R R)) (pSrcVec0 R 2 0) = 0 := by
          rw [p1AVal_mul_left_zero R f _ _ (hAne .iota00 rfl (by intro _ h; cases h)), act_pAC, hops.2.2.2.1, map_zero]
        have hRY : (p1AVal f (aiotaRY R * dot3 R (ab R) (at_ R) (aq0 R) * xQ R) (pSrcVec0 R 2 0) 7).1 u =
            if h : j ≤ u.1 ∧ u.1 - j < 3 then B ⟨u.1 - j, h.2⟩ else 0 := by
          rw [p1AVal_mul_right_zero R f _ _ (hAne (.kron 2 true) rfl (by intro _ h; cases h)),
            p1AVal_mul_left_zero R f _ _ (hAne .iotaRY rfl (by intro _ h; cases h)),
            act_pAC, act_pAC, hops.2.1]
          dsimp only [dot3]
          rw [p1AVal_add_path, p1AVal_add_path, map_add, map_add, Pi.add_apply, Pi.add_apply,
            Prod.fst_add, Prod.fst_add, Pi.add_apply, Pi.add_apply]
          have htk : ∀ m : Fin 3, (((graphRaw R j).labelEnd (.kron 2 true)
              (p1AVal f (ab R m * at_ R * aq0 R m) (-(ppSrcVec R 2 0)))) 7).1 u =
              if u.1 = j + m.1 then B m else 0 := fun m ↦ by
            rw [p1AVal_mul_right_zero R f _ _ (hAne (.q 0 m) rfl (by intro _ h; cases h)),
              p1AVal_mul_right_zero R f _ _ (hAne .t rfl (by intro _ h; cases h)),
              map_neg, hab.2.1, dif_tC rfl, hev.2 rfl m 0, map_neg, map_neg, map_neg,
              Pi.neg_apply, Prod.fst_neg, Pi.neg_apply]
            have hact := h_eVec_tq0k m true (B m) u
            rw [act_mulC, act_mulC, act_pAC] at hact; dsimp only [at_, aq0] at hact; rw [hact]
            simp only [↓reduceIte]; split_ifs <;> simp
          rw [htk 0, htk 1, htk 2]
          by_cases h0 : u.1 = j
          · rw [dif_tC (by omega), if_tC (by simp; omega), if_fC (by omega), if_fC (by omega)]
            simp [show (⟨u.1 - j, by omega⟩ : Fin 3) = 0 from Fin.ext (by dsimp only; omega)]
          · by_cases h1 : u.1 = j + 1
            · rw [dif_tC (by omega), if_fC (by simp; omega), if_tC (by simp; omega), if_fC (by omega)]
              simp [show (⟨u.1 - j, by omega⟩ : Fin 3) = 1 from Fin.ext (by dsimp only; omega)]
            · by_cases h2 : u.1 = j + 2
              · rw [dif_tC (by omega), if_fC (by simp; omega), if_fC (by simp; omega), if_tC (by simp; omega)]
                simp [show (⟨u.1 - j, by omega⟩ : Fin 3) = 2 from Fin.ext (by dsimp only; omega)]
              · rw [dif_fC (by omega), if_fC (by simp; omega), if_fC (by simp; omega), if_fC (by simp; omega)]; simp
        have hspb0 : (p1AVal f (spb0 R * ag R * aq1 R 0 * xQ R) (pSrcVec0 R 2 0) 7).1 u =
            if u.1 = 0 then B 0 else 0 := by
          dsimp only [spb0]; rw [add_mul, add_mul, add_mul, p1AVal_add_path]
          have h2 : p1AVal f (xP R * ah1 R * abR R 0 * ag R * aq1 R 0 * xQ R) (pSrcVec0 R 2 0) = 0 := by
            rw [p1AVal_mul_right_zero R f _ _ (hAne (.kron 2 true) rfl (by intro _ h; cases h)),
              p1AVal_mul_right_zero R f _ _ (hAne (.q 1 0) rfl (by intro _ h; cases h)),
              p1AVal_mul_right_zero R f _ _ (hAne .g rfl (by intro _ h; cases h)),
              p1AVal_mul_zero_both R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _ (hAne (.kron 0 true) rfl (by intro _ h; cases h)) (hAne .h1 rfl (by intro _ h; cases h)) y) (hAne (.abvR 1 0) rfl (by intro _ h; cases h)),
              map_zero, map_zero, map_zero]
          rw [h2, add_zero, hspb_eval 0 0 true]; simp only [↓reduceIte, Fin.val_zero]
        have hspb1 : (p1AVal f (spb1 R * ag R * aq1 R 1 * yQ R) (pSrcVec0 R 2 0) 7).1 u =
            if u.1 = 2 then -(B 1) else 0 := by
          dsimp only [spb1]; rw [add_mul, add_mul, add_mul, p1AVal_add_path, neg_mul, neg_mul, neg_mul, p1AVal_neg_path]
          have h2 : p1AVal f (xP R * ah1 R * abR R 1 * ag R * aq1 R 1 * yQ R) (pSrcVec0 R 2 0) = 0 := by
            rw [p1AVal_mul_right_zero R f _ _ (hAne (.kron 2 false) rfl (by intro _ h; cases h)),
              p1AVal_mul_right_zero R f _ _ (hAne (.q 1 1) rfl (by intro _ h; cases h)),
              p1AVal_mul_right_zero R f _ _ (hAne .g rfl (by intro _ h; cases h)),
              p1AVal_mul_zero_both R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _ (hAne (.kron 0 true) rfl (by intro _ h; cases h)) (hAne .h1 rfl (by intro _ h; cases h)) y) (hAne (.abvR 1 1) rfl (by intro _ h; cases h)),
              map_zero, map_zero, map_zero]
          rw [h2, add_zero, Pi.neg_apply, Prod.fst_neg, Pi.neg_apply, hspb_eval 1 1 false]
          simp only [Bool.false_eq_true, ↓reduceIte, Fin.val_one]; split_ifs <;> simp
        simp only [p1AVal_sub_path, p1AVal_add_path, p1AVal_neg_path, h00,
          p1AVal_mul_zero_both R f _ _ (hAne .rel7_0 rfl (by intro _ h; cases h)) (hAne (.kron 2 false) rfl (by intro _ h; cases h)),
          p1AVal_mul_zero_both R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _ (hAne (.kron 0 false) rfl (by intro _ h; cases h)) (hAne .rel7_1 rfl (by intro _ h; cases h)) y) (hAne (.kron 2 true) rfl (by intro _ h; cases h)),
          hqR_term (yP R) (hAne (.kron 0 false) rfl (by intro _ h; cases h)) (pb1 R) 1,
          hM4 (aNR R false) (ag R) (aq1 R 1) (xQ R) (hAne (.mnR 1 false) rfl (by intro _ h; cases h)) (hAne .g rfl (by intro _ h; cases h)) (hAne (.q 1 1) rfl (by intro _ h; cases h)) (hAne (.kron 2 true) rfl (by intro _ h; cases h))]
        simp only [neg_zero, zero_add, add_zero, sub_zero, zero_sub, Bool.false_eq_true, ↓reduceIte,
          Pi.zero_apply, Prod.fst_zero, Pi.neg_apply, Prod.fst_neg, Pi.add_apply, Prod.fst_add,
          Pi.sub_apply, Prod.fst_sub, hRY, hspb0, hspb1]; split_ifs <;> ring
      · dsimp only [p1LabelBoundary]
        have hR0 : p1AVal f (aiotaR0 R * dot3 R (ab R) (at_ R) (aq0 R) * xQ R) (pSrcVec0 R 2 0) = 0 := by
          rw [mul_assoc, p1AVal_mul_left_zero R f _ _ (hAne .iotaR0 rfl (by intro _ h; cases h)),
            act_pAC, hops.1, hdot_o _ (hAne (.kron 2 true) rfl (by intro _ h; cases h))]
        have h01 : p1AVal f (aiota01 R * tele3 R (ab R) (abR R) (at_ R) (aq0 R) (aq0R R)) (pSrcVec0 R 2 0) = 0 := by
          rw [p1AVal_mul_left_zero R f _ _ (hAne .iota01 rfl (by intro _ h; cases h)), act_pAC, hops.2.2.2.2.1, map_zero]
        have hRX : p1AVal f (aiotaRX R * dot3 R (ab R) (at_ R) (aq0 R) * yQ R) (pSrcVec0 R 2 0) = 0 := by
          rw [mul_assoc, p1AVal_mul_left_zero R f _ _ (hAne .iotaRX rfl (by intro _ h; cases h)),
            act_pAC, hops.2.2.1, map_zero]
        have hspb2 : (p1AVal f (spb2 R * ag R * aq1 R 2 * yQ R) (pSrcVec0 R 2 0) 7).1 u =
            -(if u.1 = 3 then B 2 else 0) := by
          dsimp only [spb2]; rw [add_mul, add_mul, add_mul, add_mul, add_mul, add_mul,
            p1AVal_add_path, p1AVal_add_path, neg_mul, neg_mul, neg_mul, p1AVal_neg_path]
          have h2 : p1AVal f (xP R * ah1 R * abR R 2 * ag R * aq1 R 2 * yQ R) (pSrcVec0 R 2 0) = 0 := by
            rw [p1AVal_mul_right_zero R f _ _ (hAne (.kron 2 false) rfl (by intro _ h; cases h)),
              p1AVal_mul_right_zero R f _ _ (hAne (.q 1 2) rfl (by intro _ h; cases h)),
              p1AVal_mul_right_zero R f _ _ (hAne .g rfl (by intro _ h; cases h)),
              p1AVal_mul_zero_both R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _ (hAne (.kron 0 true) rfl (by intro _ h; cases h)) (hAne .h1 rfl (by intro _ h; cases h)) y) (hAne (.abvR 1 2) rfl (by intro _ h; cases h)),
              map_zero, map_zero, map_zero]
          have h3 : p1AVal f (yP R * ah1 R * abR R 3 * ag R * aq1 R 2 * yQ R) (pSrcVec0 R 2 0) = 0 := by
            rw [p1AVal_mul_right_zero R f _ _ (hAne (.kron 2 false) rfl (by intro _ h; cases h)),
              p1AVal_mul_right_zero R f _ _ (hAne (.q 1 2) rfl (by intro _ h; cases h)),
              p1AVal_mul_right_zero R f _ _ (hAne .g rfl (by intro _ h; cases h)),
              p1AVal_mul_zero_both R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _ (hAne (.kron 0 false) rfl (by intro _ h; cases h)) (hAne .h1 rfl (by intro _ h; cases h)) y) (hAne (.abvR 1 3) rfl (by intro _ h; cases h)),
              map_zero, map_zero, map_zero]
          rw [h2, h3, add_zero, add_zero, Pi.neg_apply, Prod.fst_neg, Pi.neg_apply, hspb_eval 2 2 false]
          simp only [Bool.false_eq_true, ↓reduceIte, Fin.val_two]
        simp only [p1AVal_sub_path, p1AVal_add_path, p1AVal_neg_path, hR0, h01, hRX,
          p1AVal_mul_zero_both R f _ _ (hAne .rel7_0 rfl (by intro _ h; cases h)) (hAne (.kron 2 true) rfl (by intro _ h; cases h)),
          p1AVal_mul_zero_both R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _ (hAne (.kron 0 true) rfl (by intro _ h; cases h)) (hAne .rel7_1 rfl (by intro _ h; cases h)) y) (hAne (.kron 2 false) rfl (by intro _ h; cases h)),
          hqR_term (xP R) (hAne (.kron 0 true) rfl (by intro _ h; cases h)) (pb0 R) 0,
          hM4 (aNR R true) (ag R) (aq1 R 1) (yQ R) (hAne (.mnR 1 true) rfl (by intro _ h; cases h)) (hAne .g rfl (by intro _ h; cases h)) (hAne (.q 1 1) rfl (by intro _ h; cases h)) (hAne (.kron 2 false) rfl (by intro _ h; cases h))]
        simp only [sub_zero, zero_sub, zero_add, add_zero, neg_zero, neg_neg, ↓reduceIte, hspb2]
    rw [gCorePTwist, fSDR_p_succ2 R 0 j]
    dsimp only [step2InjProj, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, mul_zero, Nat.zero_le, Nat.sub_zero, Fin.val_cast, true_and,
      show d.1 < 2 * j + 3 + 2 by have := d.2; omega, ↓reduceDIte]
    have hw_eq : (w0SDR R 2 j).p 2 ((layerFSplitEquiv R 2 j 2 ((splitRest R 2 j).δ 1 (gCorePRest R 2 j cp))).2.1) ⟨rfl⟩
        ⟨d.1, by have := d.2; omega⟩ 0 =
        -(if d.1 = 0 then B 0 else 0) - (if d.1 = 2 then B 1 else 0) - (if d.1 = 4 then B 2 else 0) +
        (if h : j ≤ d.1 ∧ d.1 - j < 3 then B ⟨d.1 - j, h.2⟩ else 0) := by
      have hw_r := w0SDR_p_δ_succ2_of_zero R (m := 0) (j := j) (gCorePRest R 2 j cp) ⟨d.1, by have := d.2; omega⟩ 0
        (fun k x ↦ by rw [restToP1Var_gCorePRest]; exact hrel6S_0 k x)
        (fun l hl0 hl x ↦ by rw [restToP1Var_gCorePRest]; exact hiota_all l hl0 (Or.inr hl) x)
      rw [hw_r]; simp only [restToP1Var_gCorePRest]
      have hF : (if h : d.1 < j + 4 then
          -((p1AVal (p1VarD f) (pA R (.rel7S false) rfl) (pSrcVec0 R 2 0) 7).1 ⟨d.1, h⟩) else 0) =
          -(if d.1 = 0 then B 0 else 0) - (if d.1 = 2 then B 1 else 0) +
          (if h : j ≤ d.1 ∧ d.1 - j < 3 then B ⟨d.1 - j, h.2⟩ else 0) := by
        by_cases h4 : d.1 < j + 4
        · rw [dif_tC h4, h7S false ⟨d.1, h4⟩]; simp only [Bool.false_eq_true, ↓reduceIte]; ring
        · rw [dif_fC h4]
          simp only [show ¬ (d.1 = 0) by omega, show ¬ (d.1 = 2) by omega,
            show ¬ (j ≤ d.1 ∧ d.1 - j < 3) by omega, ↓reduceIte, ↓reduceDIte, neg_zero, sub_zero, add_zero]
      have hT : (if h : 0 < d.1 ∧ d.1 - 1 < j + 4 then
          (p1AVal (p1VarD f) (pA R (.rel7S true) rfl) (pSrcVec0 R 2 0) 7).1 ⟨d.1 - 1, h.2⟩ else 0) =
          -(if d.1 = 4 then B 2 else 0) := by
        by_cases h4 : 0 < d.1 ∧ d.1 - 1 < j + 4
        · rw [dif_tC h4, h7S true ⟨d.1 - 1, h4.2⟩]; simp only [↓reduceIte, show d.1 - 1 = 3 ↔ d.1 = 4 by omega]
        · rw [dif_fC h4, if_fC (by omega : ¬ (d.1 = 4)), neg_zero]
      change (if h : d.1 < j + 4 then -((p1AVal (p1VarD f) (pA R (.rel7S false) rfl) (pSrcVec0 R 2 0) 7).1 ⟨d.1, h⟩) else 0) +
             (if h : 0 < d.1 ∧ d.1 - 1 < j + 4 then (p1AVal (p1VarD f) (pA R (.rel7S true) rfl) (pSrcVec0 R 2 0) 7).1 ⟨d.1 - 1, h.2⟩ else 0) = _
      rw [hF, hT]; ring
    rw [hw_eq]; congr 1
    by_cases h0 : d.1 = 0
    · rw [if_tC h0, if_fC (by omega), if_fC (by omega), dif_tC (by omega)]
      simp [show (⟨d.1 / 2, by omega⟩ : Fin 3) = 0 from Fin.ext (by dsimp only; omega)]
    · by_cases h2 : d.1 = 2
      · rw [if_fC h0, if_tC h2, if_fC (by omega), dif_tC (by omega)]
        simp [show (⟨d.1 / 2, by omega⟩ : Fin 3) = 1 from Fin.ext (by dsimp only; omega)]
      · by_cases h4 : d.1 = 4
        · rw [if_fC h0, if_fC h2, if_tC h4, dif_tC (by omega)]
          simp [show (⟨d.1 / 2, by omega⟩ : Fin 3) = 2 from Fin.ext (by dsimp only; omega)]
        · rw [if_fC h0, if_fC h2, if_fC h4, dif_fC (by omega)]; simp
  · -- i = m' + 3
    exact twist_F_bP_succ3 R m' j B d

/-! ## Section 3: Exact `gRel2PSDR.p (1 + 1)` on `(q01, 0)` and Universal Zero-`rPP` Cocycle Builder -/

set_option maxHeartbeats 800000 in
/-- Exact projection of `((splitGFinal R i j).δ 1 (((gQ01SDR R i j).i 1 (fun _ ↦ (c0, c1)), 0), 0)).1`
under `gRel2PSDR.p (1 + 1)`: equals `-(q01ToPolyMap R i j (c0, c1))` for all `i, j`! -/
lemma gRel2PSDR_p_δ_q01 (i j : ℕ) (c0 c1 : Fin (j + 1) → R) :
    (gRel2PSDR R i j).p (1 + 1)
      (((splitGFinal R i j).δ 1 (((gQ01SDR R i j).i 1 (fun _ ↦ (c0, c1)), 0), 0)).1) ⟨rfl⟩ =
      -(q01ToPolyMap R i j (c0, c1)) := by
  let q01 := (gQ01SDR R i j).i 1 (fun _ ↦ (c0, c1))
  let cp : GCorePX R i j 1 := (0, (0, ((q01, 0), 0)))
  let b : GBlocksX R i j 1 := ((0, 0), (0, cp))
  let f : P1Var0 R i j 1 := gBlocksToP1Var R i j 1 b
  have hV : p1VVal f = 0 := p1VVal_gCoreP_zero R cp rfl rfl rfl rfl
  have hq02 : cp.2.2.1.1.1.2 = 0 := funext fun h ↦ by have := h.down; omega
  have hq12 : cp.2.2.1.1.2.2 = 0 := funext fun h ↦ by have := h.down; omega
  have hAne : ∀ (l : P1Label) (hl0 : l.isPin = false), (∀ k, l ≠ .q 0 k) → (∀ k, l ≠ .q 1 k) →
      ∀ x, p1AVal f (pA R (withPin := false) l hl0) x = 0 := fun l hl0 hq0 hq1 x ↦
    p1AVal_gCoreP_zero_of_label R cp l hl0
      ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl,
       fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
       fun k h ↦ absurd h (hq0 k), fun _ _ ↦ hq02, fun k h ↦ absurd h (hq1 k), fun _ _ ↦ hq12, fun _ ↦ rfl⟩ x
  have hq0_eval : ∀ (k : Fin 3) (v : Fin (j + 3)),
      q01.1.1 ⟨rfl⟩ k v = if h : k.1 ≤ v.1 ∧ v.1 < k.1 + (j + 1) then c0 ⟨v.1 - k.1, by omega⟩ else 0 := fun k v ↦ rfl
  have hq1_eval : ∀ (k : Fin 3) (v : Fin (j + 3)),
      q01.2.1 ⟨rfl⟩ k v = if h : k.1 ≤ v.1 ∧ v.1 < k.1 + (j + 1) then c1 ⟨v.1 - k.1, by omega⟩ else 0 := fun k v ↦ rfl
  have hδ_eq : ((splitGFinal R i j).δ 1 ((q01, 0), 0)).1 = ((gCorePComplex R i j).d 1 cp).2.1.1 := rfl
  rw [hδ_eq]
  funext d
  rcases i with _ | _ | _ | mi
  · -- i = 0, 1, 2: `gRel2PSDR.p (1 + 1)` is `antiDiagSurjProj` on `rel2P.1`
    have hrel2_eval : ∀ (u : Fin 3) (v : Fin (j + 3)),
        ((gCorePComplex R 0 j).d 1 cp).2.1.1.1 ⟨rfl⟩ u v = -(q01.1.1 ⟨rfl⟩ u v + q01.2.1 ⟨rfl⟩ u v) := fun u v ↦ by
      rw [gCorePComplex_d_eq, gBlocks_d_rel2P R b ⟨rfl⟩ u v, p1AVal_d_pA R f .rel2 rfl (ppSrcVec_mem R 0 u), hV]
      simp only [LinearMap.zero_apply, map_zero, sub_self, zero_add, gradedSign_smul_eq,
        show (1 + (KronKind.pPrimeKind 0).deg : ℤ).negOnePow = -1 by decide,
        qTgtEval_zsmul, Units.neg_smul, one_smul]
      dsimp only [p1LabelBoundary, dot3]
      rw [p1AVal_sub_path, p1AVal_gBlocks_dot4_cV_zero, sub_zero,
        p1AVal_add_path, p1AVal_add_path, p1AVal_add_path, p1AVal_add_path, p1AVal_add_path]
      have hterm0 : ∀ k : Fin 3, qTgtEval R j (p1AVal f (aa R k * at_ R * aq0 R k) (ppSrcVec R 0 u)) v =
          if k = u then q01.1.1 ⟨rfl⟩ k v else 0 := fun k ↦ by
        rw [p1AVal_mul_left_zero R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _ (hAne (.abv 0 k) rfl (by intro _ h; cases h) (by intro _ h; cases h)) (hAne .t rfl (by intro _ h; cases h) (by intro _ h; cases h)) y),
          act_mulC, act_pAC, act_pAC]
        have hact : (graphRaw R 0).labelEnd (.abv 0 k) (ppSrcVec R 0 u) = if k = u then eVec R 0 else 0 := by
          funext w; by_cases hw : w = 4
          · subst hw; rw [(graphRaw R 0).labelEnd_apply_self]
            dsimp only [ppSrcVec, eVec, P1Label.deg, P1Label.tgt, ↓reduceDIte, graphRaw, graphAct00, mkLM,
              LinearMap.coe_mk, AddHom.coe_mk]
            rw [singleV_apply_self]
            by_cases hku : k = u
            · subst hku; rw [if_tC rfl, singleV_apply_self]
              refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0); fin_cases r
              fin_cases k <;> simp [kronPairVec, r1Dim0_3, leftSumPair, finSplitEquiv, singleV, Pi.single_apply]
            · rw [if_fC hku]
              refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0); fin_cases r
              fin_cases k <;> fin_cases u <;> first | exact absurd rfl hku | simp [kronPairVec, r1Dim0_3, leftSumPair, finSplitEquiv, singleV, Pi.single_apply]
          · rw [(graphRaw R 0).labelEnd_apply_ne hw]; split_ifs
            · exact (singleV_apply_ne R _ hw _).symm
            · rfl
        rw [hact]; split_ifs with hku
        · have ht : (graphRaw R 0).labelEnd .t (eVec R 0) = hVec R 0 := graphRaw_t_eVec R 0
          rw [ht, qTgtEval_aVal_q0, dif_tC rfl]
        · rw [map_zero, map_zero, qTgtEval_zero]
      have hterm1 : ∀ k : Fin 3, qTgtEval R j (p1AVal f (ab R k * at_ R * aq1 R k) (ppSrcVec R 0 u)) v =
          if k = u then q01.2.1 ⟨rfl⟩ k v else 0 := fun k ↦ by
        rw [p1AVal_mul_left_zero R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _ (hAne (.abv 1 k) rfl (by intro _ h; cases h) (by intro _ h; cases h)) (hAne .t rfl (by intro _ h; cases h) (by intro _ h; cases h)) y),
          act_mulC, act_pAC, act_pAC]
        have hact : (graphRaw R 0).labelEnd (.abv 1 k) (ppSrcVec R 0 u) = if k = u then eVec R 0 else 0 := by
          funext w; by_cases hw : w = 4
          · subst hw; rw [(graphRaw R 0).labelEnd_apply_self]
            dsimp only [ppSrcVec, eVec, P1Label.deg, P1Label.tgt, ↓reduceDIte, graphRaw, graphAct00, mkLM,
              LinearMap.coe_mk, AddHom.coe_mk]
            rw [singleV_apply_self]
            by_cases hku : k = u
            · subst hku; rw [if_tC rfl, singleV_apply_self]
              refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0); fin_cases r
              fin_cases k <;> simp [kronPairVec, r1Dim0_3, leftSumPair, finSplitEquiv, singleV, Pi.single_apply]
            · rw [if_fC hku]
              refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0); fin_cases r
              fin_cases k <;> fin_cases u <;> first | exact absurd rfl hku | simp [kronPairVec, r1Dim0_3, leftSumPair, finSplitEquiv, singleV, Pi.single_apply]
          · rw [(graphRaw R 0).labelEnd_apply_ne hw]; split_ifs
            · exact (singleV_apply_ne R _ hw _).symm
            · rfl
        rw [hact]; split_ifs with hku
        · have ht : (graphRaw R 0).labelEnd .t (eVec R 0) = hVec R 0 := graphRaw_t_eVec R 0
          rw [ht, qTgtEval_aVal_q1, dif_tC rfl]
        · rw [map_zero, map_zero, qTgtEval_zero]
      simp only [qTgtEval_add, hterm0 0, hterm0 1, hterm0 2, hterm1 0, hterm1 1, hterm1 2]
      fin_cases u <;> (simp; ring)
    change ((gCorePComplex R 0 j).d 1 cp).2.1.1.1 ⟨rfl⟩ 0 ⟨d.1, by show d.1 < j + 3; have := d.2; omega⟩ = -(q01ToPolyMap R 0 j (c0, c1) d)
    rw [hrel2_eval 0 ⟨d.1, by show d.1 < j + 3; have := d.2; omega⟩, hq0_eval, hq1_eval]
    dsimp only [q01ToPolyMap, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [Fin.val_zero, Nat.zero_le, Nat.sub_zero, Nat.zero_add, true_and, d.2, ↓reduceDIte]
  · -- i = 1
    have hrel2_eval : ∀ (u : Fin 2) (v : Fin (j + 3)),
        ((gCorePComplex R 1 j).d 1 cp).2.1.1.1 ⟨rfl⟩ u v =
          -(q01.1.1 ⟨rfl⟩ u.castSucc v + q01.2.1 ⟨rfl⟩ u.succ v) := fun u v ↦ by
      rw [gCorePComplex_d_eq, gBlocks_d_rel2P R b ⟨rfl⟩ u v, p1AVal_d_pA R f .rel2 rfl (ppSrcVec_mem R 1 u), hV]
      simp only [LinearMap.zero_apply, map_zero, sub_self, zero_add, gradedSign_smul_eq,
        show (1 + (KronKind.pPrimeKind 1).deg : ℤ).negOnePow = -1 by decide,
        qTgtEval_zsmul, Units.neg_smul, one_smul]
      dsimp only [p1LabelBoundary, dot3]
      rw [p1AVal_sub_path, p1AVal_gBlocks_dot4_cV_zero, sub_zero,
        p1AVal_add_path, p1AVal_add_path, p1AVal_add_path, p1AVal_add_path, p1AVal_add_path]
      have hterm0 : ∀ k : Fin 3, qTgtEval R j (p1AVal f (aa R k * at_ R * aq0 R k) (ppSrcVec R 1 u)) v =
          if k = u.castSucc then q01.1.1 ⟨rfl⟩ k v else 0 := fun k ↦ by
        rw [p1AVal_mul_left_zero R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _ (hAne (.abv 0 k) rfl (by intro _ h; cases h) (by intro _ h; cases h)) (hAne .t rfl (by intro _ h; cases h) (by intro _ h; cases h)) y),
          act_mulC, act_pAC, act_pAC]
        have hact : (graphRaw R 1).labelEnd (.abv 0 k) (ppSrcVec R 1 u) = if k = u.castSucc then eVec R 1 else 0 := by
          funext w; by_cases hw : w = 4
          · subst hw; rw [(graphRaw R 1).labelEnd_apply_self]
            dsimp only [ppSrcVec, eVec, P1Label.deg, P1Label.tgt, ↓reduceDIte, graphRaw, graphAct00, mkLM,
              LinearMap.coe_mk, AddHom.coe_mk]
            rw [singleV_apply_self]
            fin_cases k <;> fin_cases u <;> (try rw [singleV_apply_self]) <;>
              (refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0); fin_cases r; simp [kronPairVec, r1Dim0_3, leftSumPair, finSplitEquiv, singleV, Pi.single_apply])
          · rw [(graphRaw R 1).labelEnd_apply_ne hw]; split_ifs
            · exact (singleV_apply_ne R _ hw _).symm
            · rfl
        rw [hact]; split_ifs with hku
        · have ht : (graphRaw R 1).labelEnd .t (eVec R 1) = hVec R 1 := graphRaw_t_eVec R 1
          rw [ht, qTgtEval_aVal_q0, dif_tC rfl]
        · rw [map_zero, map_zero, qTgtEval_zero]
      have hterm1 : ∀ k : Fin 3, qTgtEval R j (p1AVal f (ab R k * at_ R * aq1 R k) (ppSrcVec R 1 u)) v =
          if k = u.succ then q01.2.1 ⟨rfl⟩ k v else 0 := fun k ↦ by
        rw [p1AVal_mul_left_zero R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _ (hAne (.abv 1 k) rfl (by intro _ h; cases h) (by intro _ h; cases h)) (hAne .t rfl (by intro _ h; cases h) (by intro _ h; cases h)) y),
          act_mulC, act_pAC, act_pAC]
        have hact : (graphRaw R 1).labelEnd (.abv 1 k) (ppSrcVec R 1 u) = if k = u.succ then eVec R 1 else 0 := by
          funext w; by_cases hw : w = 4
          · subst hw; rw [(graphRaw R 1).labelEnd_apply_self]
            dsimp only [ppSrcVec, eVec, P1Label.deg, P1Label.tgt, ↓reduceDIte, graphRaw, graphAct00, mkLM,
              LinearMap.coe_mk, AddHom.coe_mk]
            rw [singleV_apply_self]
            fin_cases k <;> fin_cases u <;> (try rw [singleV_apply_self]) <;>
              (refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0); fin_cases r; simp [kronPairVec, r1Dim0_3, leftSumPair, finSplitEquiv, singleV, Pi.single_apply])
          · rw [(graphRaw R 1).labelEnd_apply_ne hw]; split_ifs
            · exact (singleV_apply_ne R _ hw _).symm
            · rfl
        rw [hact]; split_ifs with hku
        · have ht : (graphRaw R 1).labelEnd .t (eVec R 1) = hVec R 1 := graphRaw_t_eVec R 1
          rw [ht, qTgtEval_aVal_q1, dif_tC rfl]
        · rw [map_zero, map_zero, qTgtEval_zero]
      simp only [qTgtEval_add, hterm0 0, hterm0 1, hterm0 2, hterm1 0, hterm1 1, hterm1 2]
      fin_cases u <;> (simp; ring)
    change ((gCorePComplex R 1 j).d 1 cp).2.1.1.1 ⟨rfl⟩ 0 ⟨d.1, by show d.1 < j + 3; have := d.2; omega⟩ = -(q01ToPolyMap R 1 j (c0, c1) d)
    rw [hrel2_eval 0 ⟨d.1, by show d.1 < j + 3; have := d.2; omega⟩, hq0_eval, hq1_eval]
    dsimp only [q01ToPolyMap, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.val_zero, Fin.val_one, Nat.zero_le,
      Nat.sub_zero, Nat.zero_add, true_and,
      show (1 ≤ d.1 ∧ d.1 < 1 + (j + 1)) ↔ (1 ≤ d.1 ∧ d.1 - 1 < j + 1) by omega]
  · -- i = 2
    have hrel2_eval : ∀ (v : Fin (j + 3)),
        ((gCorePComplex R 2 j).d 1 cp).2.1.1.1 ⟨rfl⟩ 0 v =
          -(q01.1.1 ⟨rfl⟩ 0 v + q01.2.1 ⟨rfl⟩ 2 v) := fun v ↦ by
      rw [gCorePComplex_d_eq, gBlocks_d_rel2P R b ⟨rfl⟩ 0 v, p1AVal_d_pA R f .rel2 rfl (ppSrcVec_mem R 2 0), hV]
      simp only [LinearMap.zero_apply, map_zero, sub_self, zero_add, gradedSign_smul_eq,
        show (KronKind.pPrimeKind 2).deg = 0 from rfl, Int.negOnePow_one, Int.negOnePow_zero,
        qTgtEval_zsmul, Units.neg_smul, one_smul, qTgtEval_neg]
      dsimp only [p1LabelBoundary, dot3]
      rw [p1AVal_sub_path, p1AVal_gBlocks_dot4_cV_zero, sub_zero,
        p1AVal_add_path, p1AVal_add_path, p1AVal_add_path, p1AVal_add_path, p1AVal_add_path]
      have hterm0 : ∀ k : Fin 3, qTgtEval R j (p1AVal f (aa R k * at_ R * aq0 R k) (ppSrcVec R 2 0)) v =
          if k = 0 then q01.1.1 ⟨rfl⟩ k v else 0 := fun k ↦ by
        rw [p1AVal_mul_left_zero R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _ (hAne (.abv 0 k) rfl (by intro _ h; cases h) (by intro _ h; cases h)) (hAne .t rfl (by intro _ h; cases h) (by intro _ h; cases h)) y),
          act_mulC, act_pAC, act_pAC]
        have hact : (graphRaw R 2).labelEnd (.abv 0 k) (ppSrcVec R 2 0) = if k = 0 then eVec R 2 else 0 := by
          funext w; by_cases hw : w = 4
          · subst hw; rw [(graphRaw R 2).labelEnd_apply_self]
            dsimp only [ppSrcVec, eVec, P1Label.deg, P1Label.tgt, ↓reduceDIte, graphRaw, graphAct00, mkLM,
              LinearMap.coe_mk, AddHom.coe_mk]
            rw [singleV_apply_self]
            fin_cases k <;> (try rw [singleV_apply_self]) <;>
              (refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0); fin_cases r; simp [kronPairVec, r1Dim0_3, leftSumPair, finSplitEquiv, singleV, Pi.single_apply])
          · rw [(graphRaw R 2).labelEnd_apply_ne hw]; split_ifs
            · exact (singleV_apply_ne R _ hw _).symm
            · rfl
        rw [hact]; split_ifs with hku
        · have ht : (graphRaw R 2).labelEnd .t (eVec R 2) = hVec R 2 := graphRaw_t_eVec R 2
          rw [ht, qTgtEval_aVal_q0, dif_tC rfl]
        · rw [map_zero, map_zero, qTgtEval_zero]
      have hterm1 : ∀ k : Fin 3, qTgtEval R j (p1AVal f (ab R k * at_ R * aq1 R k) (ppSrcVec R 2 0)) v =
          if k = 2 then q01.2.1 ⟨rfl⟩ k v else 0 := fun k ↦ by
        rw [p1AVal_mul_left_zero R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _ (hAne (.abv 1 k) rfl (by intro _ h; cases h) (by intro _ h; cases h)) (hAne .t rfl (by intro _ h; cases h) (by intro _ h; cases h)) y),
          act_mulC, act_pAC, act_pAC, (graphRaw_ab_on_vecs R 2).2.2.2.2.1 k]
        by_cases hk : k = 2
        · subst hk; rw [if_tC (by decide), if_tC rfl]
          have ht : (graphRaw R 2).labelEnd .t (eVec R 2) = hVec R 2 := graphRaw_t_eVec R 2
          rw [ht, qTgtEval_aVal_q1, dif_tC rfl]
        · have hne : k.1 ≠ 2 := fun h ↦ hk (Fin.ext h)
          rw [if_fC hne, if_fC hk, map_zero, map_zero, qTgtEval_zero]
      simp only [qTgtEval_add, hterm0 0, hterm0 1, hterm0 2, hterm1 0, hterm1 1, hterm1 2]; simp
    change ((gCorePComplex R 2 j).d 1 cp).2.1.1.1 ⟨rfl⟩ 0 ⟨d.1, by show d.1 < j + 3; have := d.2; omega⟩ = -(q01ToPolyMap R 2 j (c0, c1) d)
    rw [hrel2_eval ⟨d.1, by show d.1 < j + 3; have := d.2; omega⟩, hq0_eval, hq1_eval]
    dsimp only [q01ToPolyMap, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [Fin.val_zero, Fin.val_two, Nat.zero_le, Nat.sub_zero, Nat.zero_add, true_and,
      show (2 ≤ d.1 ∧ d.1 < 2 + (j + 1)) ↔ (2 ≤ d.1 ∧ d.1 - 2 < j + 1) by omega]
  · -- i = mi + 3: `gRel2PSDR.p (1 + 1)` is `diagInjProj` on `rel2P.2`
    have hrel2S_eval : ∀ (u : Fin (mi + 1)) (v : Fin (j + 4)),
        ((gCorePComplex R (mi + 3) j).d 1 cp).2.1.1.2 ⟨by dsimp [KronKind.pPrimeKind, KronKind.deg]⟩ u v =
          -(if h : u.1 = 0 ∧ v.1 < j + 3 then q01.1.1 ⟨rfl⟩ 0 ⟨v.1, h.2⟩ else 0) -
          (if h : u.1 = mi ∧ 0 < v.1 then q01.2.1 ⟨rfl⟩ 2 ⟨v.1 - 1, by have := v.2; omega⟩ else 0) := fun u v ↦ by
      rw [gCorePComplex_d_eq, gBlocks_d_rel2SP R b _ u v, p1AVal_d_pA R f .rel2S rfl (ppTgtVec_mem R (mi + 3) u), hV]
      simp only [LinearMap.zero_apply, map_zero, sub_self, zero_add, gradedSign_smul_eq,
        show (KronKind.pPrimeKind (mi + 3)).deg = 1 from rfl, Int.negOnePow_one,
        Units.neg_smul, one_smul, neg_neg]
      dsimp only [p1LabelBoundary]
      rw [p1AVal_sub_path, p1AVal_sub_path, p1AVal_sub_path, p1AVal_gBlocks_tele4_cV_zero, sub_zero,
        p1AVal_add_path,
        p1AVal_mul_zero_both R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _ (hAne (.kron 1 false) rfl (by intro _ h; cases h) (by intro _ h; cases h)) (hAne .rel2 rfl (by intro _ h; cases h) (by intro _ h; cases h)) y) (hAne (.kron 2 true) rfl (by intro _ h; cases h) (by intro _ h; cases h)),
        p1AVal_mul_zero_both R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _ (hAne (.kron 1 true) rfl (by intro _ h; cases h) (by intro _ h; cases h)) (hAne .rel2 rfl (by intro _ h; cases h) (by intro _ h; cases h)) y) (hAne (.kron 2 false) rfl (by intro _ h; cases h) (by intro _ h; cases h)),
        sub_self, zero_sub, qSrcEval_neg, qSrcEval_add]
      have haaR_eval : ∀ (k : Fin 4),
          (graphRaw R (mi + 3)).labelEnd (.abvR 0 k) (ppTgtVec R (mi + 3) u) =
            if k.1 = 0 ∧ u.1 = 0 then eVec R (mi + 3) else 0 := fun k ↦ by
        funext w; by_cases hw : w = 4
        · subst hw; rw [(graphRaw R (mi + 3)).labelEnd_apply_self]
          dsimp only [ppTgtVec, eVec, P1Label.deg, P1Label.tgt, show (-1 : ℤ) ≠ 0 by decide, ↓reduceDIte,
            graphRaw, graphAct10]
          by_cases hk : k.1 = 0
          · rw [if_tC hk]; dsimp only [mkLM, LinearMap.coe_mk, AddHom.coe_mk]; rw [singleV_apply_self]
            by_cases hu : u.1 = 0
            · have hu0 : u = 0 := Fin.ext hu; subst hu0
              rw [if_tC ⟨hk, rfl⟩, singleV_apply_self]
              refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0); fin_cases r; simp [leftSumPair, kronPairVec, KronKind.pPrimeKind, Pi.single_apply]
            · rw [if_fC (fun hc ↦ hu hc.2)]
              have hne : (0 : Fin (mi + 1)) ≠ u := fun h ↦ hu (congrArg Fin.val h).symm
              refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0); fin_cases r; simp [leftSumPair, kronPairVec, KronKind.pPrimeKind, Pi.single_apply, hne]
          · rw [if_fC hk, if_fC (fun hc ↦ hk hc.1)]; rfl
        · rw [(graphRaw R (mi + 3)).labelEnd_apply_ne hw]; split_ifs
          · exact (singleV_apply_ne R _ hw _).symm
          · rfl
      have htele0 : qSrcEval R j (p1AVal f (tele3 R (aa R) (aaR R) (at_ R) (aq0 R) (aq0R R)) (ppTgtVec R (mi + 3) u)) v =
          if h : u.1 = 0 ∧ v.1 < j + 3 then q01.1.1 ⟨rfl⟩ 0 ⟨v.1, h.2⟩ else 0 := by
        dsimp only [tele3]
        have hM4qR : ∀ (k : Fin 3) (m : Fin 2),
            p1AVal f (xR R * aa R k * at_ R * aq0R R m) (ppTgtVec R (mi + 3) u) = 0 := fun k m ↦
          p1AVal_mul_zero_both R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _
            (fun z ↦ p1AVal_mul_zero_both R f _ _ (hAne (.kron 1 true) rfl (by intro _ h; cases h) (by intro _ h; cases h)) (hAne (.abv 0 k) rfl (by intro _ h; cases h) (by intro _ h; cases h)) z)
            (hAne .t rfl (by intro _ h; cases h) (by intro _ h; cases h)) y) (hAne (.qR 0 m) rfl (by intro _ h; cases h) (by intro _ h; cases h)) _
        have htk : ∀ (k : Fin 4) (m : Fin 3) (isX : Bool),
            p1AVal f (aaR R k * at_ R * aq0 R m * pA R (.kron 2 isX) rfl) (ppTgtVec R (mi + 3) u) =
              if k.1 = 0 ∧ u.1 = 0 then
                (graphRaw R j).labelEnd (.kron 2 isX) (p1AVal f (aq0 R m) (hVec R (mi + 3)))
              else 0 := fun k m isX ↦ by
          rw [p1AVal_mul_right_zero R f _ _ (hAne (.kron 2 isX) rfl (by intro _ h; cases h) (by intro _ h; cases h)),
            p1AVal_mul_left_zero R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _ (hAne (.abvR 0 k) rfl (by intro _ h; cases h) (by intro _ h; cases h)) (hAne .t rfl (by intro _ h; cases h) (by intro _ h; cases h)) y),
            act_mulC, act_pAC, act_pAC, act_pAC, haaR_eval k]
          split_ifs
          · have ht : (graphRaw R (mi + 3)).labelEnd .t (eVec R (mi + 3)) = hVec R (mi + 3) := graphRaw_t_eVec R (mi + 3)
            rw [ht]
          · rw [map_zero, map_zero, map_zero]
        simp only [p1AVal_sub_path, p1AVal_add_path, xQ, yQ, hM4qR, htk, Fin.val_zero, Fin.val_one,
          Fin.val_two, show (3 : Fin 4).1 = 3 from rfl, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
          show (3 : ℕ) ≠ 0 by decide, false_and, ↓reduceIte, true_and, sub_zero, add_zero]
        by_cases hu : u.1 = 0
        · rw [if_tC hu, (qSrcEval_labelEnd_kron2 R j _ v).1]
          dsimp only [polyMulX, mkLM, LinearMap.coe_mk, AddHom.coe_mk]
          by_cases hv : v.1 < j + 3
          · rw [dif_tC hv, dif_tC ⟨hu, hv⟩, qTgtEval_aVal_q0, dif_tC rfl]
          · rw [dif_fC hv, dif_fC (fun hc ↦ hv hc.2)]
        · rw [if_fC hu, dif_fC (fun hc ↦ hu hc.1), qSrcEval_zero]
      have htele1 : qSrcEval R j (p1AVal f (tele3 R (ab R) (abR R) (at_ R) (aq1 R) (aq1R R)) (ppTgtVec R (mi + 3) u)) v =
          if h : u.1 = mi ∧ 0 < v.1 then q01.2.1 ⟨rfl⟩ 2 ⟨v.1 - 1, by have := v.2; omega⟩ else 0 := by
        dsimp only [tele3]
        have hM4qR : ∀ (k : Fin 3) (m : Fin 2),
            p1AVal f (xR R * ab R k * at_ R * aq1R R m) (ppTgtVec R (mi + 3) u) = 0 := fun k m ↦
          p1AVal_mul_zero_both R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _
            (fun z ↦ p1AVal_mul_zero_both R f _ _ (hAne (.kron 1 true) rfl (by intro _ h; cases h) (by intro _ h; cases h)) (hAne (.abv 1 k) rfl (by intro _ h; cases h) (by intro _ h; cases h)) z)
            (hAne .t rfl (by intro _ h; cases h) (by intro _ h; cases h)) y) (hAne (.qR 1 m) rfl (by intro _ h; cases h) (by intro _ h; cases h)) _
        have htk : ∀ (k : Fin 4) (m : Fin 3) (isX : Bool),
            p1AVal f (abR R k * at_ R * aq1 R m * pA R (.kron 2 isX) rfl) (ppTgtVec R (mi + 3) u) =
              if k.1 = 3 ∧ u.1 = mi then
                -((graphRaw R j).labelEnd (.kron 2 isX) (p1AVal f (aq1 R m) (hVec R (mi + 3))))
              else 0 := fun k m isX ↦ by
          rw [p1AVal_mul_right_zero R f _ _ (hAne (.kron 2 isX) rfl (by intro _ h; cases h) (by intro _ h; cases h)),
            p1AVal_mul_left_zero R f _ _ (fun y ↦ p1AVal_mul_zero_both R f _ _ (hAne (.abvR 1 k) rfl (by intro _ h; cases h) (by intro _ h; cases h)) (hAne .t rfl (by intro _ h; cases h) (by intro _ h; cases h)) y),
            act_mulC, act_pAC, act_pAC, act_pAC, (graphRaw_ab_on_vecs R (mi + 3)).2.2.2.2.2 mi k u]
          split_ifs
          · have ht : (graphRaw R (mi + 3)).labelEnd .t (eVec R (mi + 3)) = hVec R (mi + 3) := graphRaw_t_eVec R (mi + 3)
            rw [map_neg, ht, map_neg, map_neg]
          · rw [map_zero, map_zero, map_zero]
        simp only [p1AVal_sub_path, p1AVal_add_path, xQ, yQ, hM4qR, htk, Fin.val_zero, Fin.val_one,
          Fin.val_two, show (3 : Fin 4).1 = 3 from rfl, show (0 : ℕ) ≠ 3 by decide,
          show (1 : ℕ) ≠ 3 by decide, show (2 : ℕ) ≠ 3 by decide, false_and, ↓reduceIte, true_and,
          zero_sub, sub_zero, add_zero]
        by_cases hu : u.1 = mi
        · rw [if_tC hu, neg_neg, (qSrcEval_labelEnd_kron2 R j _ v).2]
          dsimp only [polyMulY, mkLM, LinearMap.coe_mk, AddHom.coe_mk]
          by_cases hv : 0 < v.1
          · rw [dif_tC hv, dif_tC ⟨hu, hv⟩, qTgtEval_aVal_q1, dif_tC rfl]
          · rw [dif_fC hv, dif_fC (fun hc ↦ hv hc.2)]
        · rw [if_fC hu, neg_zero, dif_fC (fun hc ↦ hu hc.1), qSrcEval_zero]
      rw [htele0, htele1]; ring
    change (∑ u : Fin (mi + 1), if h : u.1 ≤ d.1 ∧ d.1 - u.1 ≤ j + 3 then
        ((gCorePComplex R (mi + 3) j).d 1 cp).2.1.1.2 ⟨by dsimp [KronKind.pPrimeKind, KronKind.deg]⟩ u
          ⟨d.1 - u.1, by show d.1 - u.1 < j + 4; omega⟩
      else 0) = -(q01ToPolyMap R (mi + 3) j (c0, c1) d)
    simp_rw [hrel2S_eval, hq0_eval, hq1_eval]
    have hsplit : (∑ u : Fin (mi + 1), if h : u.1 ≤ d.1 ∧ d.1 - u.1 ≤ j + 3 then
        -(if h1 : u.1 = 0 ∧ d.1 - u.1 < j + 3 then
            if h2 : (0 : Fin 3).1 ≤ d.1 - u.1 ∧ d.1 - u.1 < (0 : Fin 3).1 + (j + 1) then c0 ⟨d.1 - u.1 - (0 : Fin 3).1, by omega⟩ else 0
          else 0) -
        (if h1 : u.1 = mi ∧ 0 < d.1 - u.1 then
            if h2 : (2 : Fin 3).1 ≤ d.1 - u.1 - 1 ∧ d.1 - u.1 - 1 < (2 : Fin 3).1 + (j + 1) then c1 ⟨d.1 - u.1 - 1 - (2 : Fin 3).1, by omega⟩ else 0
          else 0)
      else 0) =
      -(∑ u : Fin (mi + 1), if h : u.1 = 0 ∧ d.1 < j + 1 then c0 ⟨d.1, h.2⟩ else 0) -
      (∑ u : Fin (mi + 1), if h : u.1 = mi ∧ mi + 3 ≤ d.1 ∧ d.1 - (mi + 3) < j + 1 then c1 ⟨d.1 - (mi + 3), h.2.2⟩ else 0) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp only [Fin.val_zero, Fin.val_two, Nat.zero_le, Nat.zero_add, Nat.sub_zero, true_and]
      by_cases h1 : u.1 = 0 ∧ d.1 < j + 1 <;> by_cases h2 : u.1 = mi ∧ mi + 3 ≤ d.1 ∧ d.1 - (mi + 3) < j + 1
      · rw [dif_tC (by omega : u.1 ≤ d.1 ∧ d.1 - u.1 ≤ j + 3),
            dif_tC (by omega : u.1 = 0 ∧ d.1 - u.1 < j + 3),
            dif_tC (by omega : d.1 - u.1 < j + 1),
            dif_tC (by omega : u.1 = mi ∧ 0 < d.1 - u.1),
            dif_tC (by omega : 2 ≤ d.1 - u.1 - 1 ∧ d.1 - u.1 - 1 < 2 + (j + 1)),
            dif_tC h1, dif_tC h2]
        congr 1
        · exact congrArg (fun x ↦ -(c0 x)) (Fin.ext (by dsimp only; omega))
        · exact congrArg c1 (Fin.ext (by dsimp only; omega))
      · rw [dif_tC (by omega : u.1 ≤ d.1 ∧ d.1 - u.1 ≤ j + 3),
            dif_tC (by omega : u.1 = 0 ∧ d.1 - u.1 < j + 3),
            dif_tC (by omega : d.1 - u.1 < j + 1),
            dif_tC h1, dif_fC h2, sub_zero]
        have hm0 : (if h1' : u.1 = mi ∧ 0 < d.1 - u.1 then
            if h2' : 2 ≤ d.1 - u.1 - 1 ∧ d.1 - u.1 - 1 < 2 + (j + 1) then c1 ⟨d.1 - u.1 - 1 - 2, by omega⟩ else 0 else 0) = 0 := by
          split_ifs <;> first | omega | rfl
        rw [hm0, sub_zero]; exact congrArg (fun x ↦ -(c0 x)) (Fin.ext (by dsimp only; omega))
      · rw [dif_tC (by omega : u.1 ≤ d.1 ∧ d.1 - u.1 ≤ j + 3),
            dif_fC h1, dif_tC h2, neg_zero, zero_sub]
        have h00 : (if h1' : u.1 = 0 ∧ d.1 - u.1 < j + 3 then
            if h2' : d.1 - u.1 < j + 1 then c0 ⟨d.1 - u.1, by omega⟩ else 0 else 0) = 0 := by
          split_ifs <;> first | omega | rfl
        rw [h00, neg_zero, zero_sub,
            dif_tC (by omega : u.1 = mi ∧ 0 < d.1 - u.1),
            dif_tC (by omega : 2 ≤ d.1 - u.1 - 1 ∧ d.1 - u.1 - 1 < 2 + (j + 1))]
        exact congrArg (fun x ↦ -(c1 x)) (Fin.ext (by dsimp only; omega))
      · rw [dif_fC h1, dif_fC h2]; split_ifs <;> first | omega | simp
    rw [hsplit]
    have hs1 : (∑ u : Fin (mi + 1), if h : u.1 = 0 ∧ d.1 < j + 1 then c0 ⟨d.1, h.2⟩ else 0) =
        if h : d.1 < j + 1 then c0 ⟨d.1, h⟩ else 0 := by
      rw [Finset.sum_eq_single 0]
      · by_cases h : d.1 < j + 1
        · rw [dif_tC ⟨rfl, h⟩, dif_tC h]
        · rw [dif_fC (fun hc ↦ h hc.2), dif_fC h]
      · intro u _ hu; rw [dif_fC (fun hc ↦ hu (Fin.ext hc.1))]
      · intro ha; exact absurd (Finset.mem_univ 0) ha
    have hs2 : (∑ u : Fin (mi + 1), if h : u.1 = mi ∧ mi + 3 ≤ d.1 ∧ d.1 - (mi + 3) < j + 1 then c1 ⟨d.1 - (mi + 3), h.2.2⟩ else 0) =
        if h : mi + 3 ≤ d.1 ∧ d.1 - (mi + 3) < j + 1 then c1 ⟨d.1 - (mi + 3), h.2⟩ else 0 := by
      rw [Finset.sum_eq_single (Fin.last mi)]
      · by_cases h : mi + 3 ≤ d.1 ∧ d.1 - (mi + 3) < j + 1
        · rw [dif_tC ⟨by simp, h⟩, dif_tC h]
        · rw [dif_fC (fun hc ↦ h hc.2), dif_fC h]
      · intro u _ hu; rw [dif_fC (fun hc ↦ hu (Fin.ext (by simp [hc.1])))]
      · intro ha; exact absurd (Finset.mem_univ _) ha
    rw [hs1, hs2]; dsimp only [q01ToPolyMap, LinearMap.coe_mk, AddHom.coe_mk]; ring

/-- Fast zero-differential lemma for the left summand of a `SplitTwist`. -/
lemma splitTwist_d_zero_right {C : GradedComplex R} {AX BX : ℤ → Type}
    [∀ s, AddCommGroup (AX s)] [∀ s, Module R (AX s)]
    [∀ s, AddCommGroup (BX s)] [∀ s, Module R (BX s)]
    (sp : SDR.SplitTwist C AX BX) (s : ℤ) (a : AX s) (x : C.X s)
    (hx : sp.iso.e s x = (a, 0)) (ha : sp.dA s a = 0) : C.d s x = 0 := by
  apply (sp.iso.e (s + 1)).injective
  rw [map_zero, ← sp.iso.comm, hx]
  exact Prod.ext (by change sp.dA s a + sp.δ s 0 = 0; rw [ha, map_zero, add_zero])
    (by change sp.dB s 0 = 0; exact map_zero _)

/-- Fast zero-differential lemma for a `SplitTwist` given both components vanish. -/
lemma splitTwist_d_eq_zero {C : GradedComplex R} {AX BX : ℤ → Type}
    [∀ s, AddCommGroup (AX s)] [∀ s, Module R (AX s)]
    [∀ s, AddCommGroup (BX s)] [∀ s, Module R (BX s)]
    (sp : SDR.SplitTwist C AX BX) (s : ℤ) (a : AX s) (b : BX s) (x : C.X s)
    (hx : sp.iso.e s x = (a, b))
    (h1 : (sp.iso.e (s + 1) (C.d s x)).1 = 0)
    (h2 : sp.dB s b = 0) : C.d s x = 0 := by
  apply (sp.iso.e (s + 1)).injective
  rw [map_zero]
  refine Prod.ext h1 ?_
  rw [← sp.iso.comm, hx]; exact h2

/-- Extract a negated coboundary witness at degree `s` from `IsCoboundary` at `s + 1`. -/
lemma exists_d_eq_neg {C : GradedComplex R} {s : ℤ} {x : C.X (s + 1)}
    (h : C.IsCoboundary x) : ∃ y : C.X s, C.d s y = -x := by
  obtain ⟨z, hz⟩ := h
  refine ⟨-(C.cast (by omega : (s + 1) - 1 = s) z), ?_⟩
  rw [map_neg, C.d_cast, hz]

/-- `qSrcEval` commutes with finite sums. -/
lemma qSrcEval_sum {α : Type*} {n : ℕ} (s : Finset α) (g : α → (graphRaw R n).Carrier)
    (v : Fin (n + 4)) : qSrcEval R n (∑ a ∈ s, g a) v = ∑ a ∈ s, qSrcEval R n (g a) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [qSrcEval_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, qSrcEval_add, ih, Finset.sum_insert ha]

/-- Fast second-component projection of `(gCorePComplex R i j).d 1`. -/
lemma gCoreP_d_snd_eq (i j : ℕ) (x : GCorePX R i j 1) :
    ((gCorePComplex R i j).d 1 x).2 = (gFinalComplex R i j).d 1 x.2 :=
  (congrArg Prod.snd ((splitGCoreP R i j).iso.comm 1 x)).symm

set_option maxHeartbeats 1600000 in
/-- **Universal Zero-`rPP` Cocycle Builder**: given any degree-1 `(A, B)` (`abX := gAPBPSDR.i 1 (A, B)`)
and any degree-1 `gQBlockComplex` cocycle `qB` such that
`(gRel2PSDR.p (1 + 1)) (δ_{rel2P}(abX) + δ_{rel2P}(qB)) = 0`,
there exists a degree-1 `rel2P` making `cp := (0, ((rel2P, (abX, 0)), (qB, 0)))` a full
`gCorePComplex` cocycle whose Layer-F twist equals `gCorePTwist(abX) + gCorePTwist(qB)`! -/
lemma exists_gCoreP_cocycle_of_zero_rPP (i j : ℕ)
    (A B : Fin (i + 1) → R)
    (qB : GQBlockX R i j 1)
    (hqB_d : (gQBlockComplex R i j).d 1 qB = 0)
    (hrel2_p : (gRel2PSDR R i j).p (1 + 1)
      ((splitGRel2A R i j).δ 1 ((gAPBPSDR R i j).i 1 (fun _ ↦ (A, B)), 0) +
       ((splitGFinal R i j).δ 1 (qB, 0)).1) ⟨rfl⟩ = 0) :
    ∃ (rel2P : (gRel2PSubComplex R i j).X 1),
      let abX := (gAPBPSDR R i j).i 1 (fun _ ↦ (A, B))
      let cp : GCorePX R i j 1 := (0, ((rel2P, (abX, 0)), (qB, 0)))
      (gCorePComplex R i j).d 1 cp = 0 ∧
      gCorePTwist R i j cp =
        gCorePTwist R i j (0, ((0, (abX, 0)), 0)) + gCorePTwist R i j (0, (0, (qB, 0))) := by
  let abX := (gAPBPSDR R i j).i 1 (fun _ ↦ (A, B))
  let fin0 : GFinalX R i j 1 := ((0, (abX, 0)), (qB, 0))
  -- 1. First verify `d(fin0)` vanishes on `abX`, `rPP`, `qB`, `u`!
  have hab_d : (gAPBPSubComplex R i j).d 1 abX = 0 := by
    exact ((gAPBPSDR R i j).d_i 1 (fun _ ↦ (A, B))).trans (map_zero _)
  have hfin0_qu : ((gFinalComplex R i j).d 1 fin0).2 = 0 := by
    refine Prod.ext ?_ (gCoreP_d_u_eq R (0, fin0))
    have hsplit_qu := congrArg Prod.snd ((splitGFinal R i j).iso.comm 1 fin0)
    change ((gFinalComplex R i j).d 1 fin0).2.1 = 0
    have h1 : ((gFinalComplex R i j).d 1 fin0).2 = (gQUComplex R i j).d 1 (qB, 0) := by
      exact hsplit_qu.symm
    rw [h1]
    have h2 : (gQUComplex R i j).d 1 (qB, 0) = 0 :=
      splitTwist_d_zero_right R (splitGQU R i j) 1 qB (qB, 0) rfl hqB_d
    exact congrArg Prod.fst h2
  have hfin0_ab : ((gFinalComplex R i j).d 1 fin0).1.2 = 0 := by
    have hadd : fin0 = ((0, (abX, 0)), (0 : GQUX R i j 1)) + ((0 : GRel2AX R i j 1), (qB, 0)) :=
      Prod.ext (Prod.ext (add_zero 0).symm (Prod.ext (add_zero _).symm (add_zero 0).symm))
        (Prod.ext (zero_add _).symm (add_zero 0).symm)
    rw [hadd, map_add]
    have h1 : ((gFinalComplex R i j).d 1 ((0, (abX, 0)), 0)).1.2 = 0 := by
      have hrel : ((gFinalComplex R i j).d 1 ((0, (abX, 0)), 0)).1 = (gRel2AComplex R i j).d 1 (0, (abX, 0)) := by
        have h := congrArg Prod.fst ((splitGFinal R i j).iso.comm 1 ((0, (abX, 0)), 0))
        exact h.symm.trans (by change (gRel2AComplex R i j).d 1 (0, (abX, 0)) + (splitGFinal R i j).δ 1 0 = _; rw [map_zero, add_zero])
      have hgab : ((gRel2AComplex R i j).d 1 (0, (abX, 0))).2 = (gABlockComplex R i j).d 1 (abX, 0) :=
        (congrArg Prod.snd ((splitGRel2A R i j).iso.comm 1 (0, (abX, 0)))).symm
      rw [hrel, hgab]
      exact splitTwist_d_zero_right R (splitGABlock R i j) 1 abX (abX, 0) rfl hab_d
    have h2 : ((gFinalComplex R i j).d 1 (0, (qB, 0))).1.2 = 0 := by
      -- `(qB, 0)` has zero differential into `aP, bP, rPP` because `aP, bP, rPP` only depend on `aP, bP, rPP`!
      refine Prod.ext (Prod.ext ?_ ?_) ?_
      · refine Prod.ext (funext fun h ↦ funext fun k ↦ funext fun u ↦ ?_)
          (funext fun h ↦ funext fun k ↦ funext fun u ↦ ?_)
        · change ((gCorePComplex R i j).d 1 (0, (0, (qB, 0)))).2.1.2.1.1.1 h k u = 0
          rw [gCorePComplex_d_eq, (gBlocks_d_aP R _ h k u).1, p1AVal_d_pA R _ (.abv 0 k) rfl (ppSrcVec_mem R i u)]
          have hV0 : p1VVal (gBlocksToP1Var R i j 1 ((0, 0), (0, (0, (0, (qB, 0)))))) (ppSrcVec R i u) = 0 := by
            funext w; by_cases hw : w = 3
            · subst hw
              have hpp : ∀ v, ppSrcEval R j (p1VVal (gBlocksToP1Var R i j 1 ((0, 0), (0, (0, (0, (qB, 0)))))) (ppSrcVec R i u)) v = 0 := fun v ↦ by
                rw [ppSrcEval_vVal_ppSrc]; split_ifs <;> rfl
              have ho : ∀ v, oSrcEval R j (p1VVal (gBlocksToP1Var R i j 1 ((0, 0), (0, (0, (0, (qB, 0)))))) (ppSrcVec R i u)) v = 0 := fun v ↦ by
                rw [oSrcEval_vVal_ppSrc]; split_ifs <;> rfl
              apply Prod.ext
              · apply (finSplitEquiv R (r1Dim0_3 j) 4).injective; simp only [Prod.fst_zero, map_zero]
                refine Prod.ext (funext fun v ↦ ?_) (funext fun v ↦ ho v)
                rcases j with _ | _ | _ | _ <;> first | exact hpp v | exact v.elim0
              · funext v; rcases j with _ | _ | _ | _ <;> first | exact v.elim0 | exact hpp v
            · unfold gBlocksToP1Var gNoTToP1Var; rw [p1VVal_layerGToP1Var, ppSrcVec, singleV_apply_ne R _ hw, map_zero]; rfl
          have hVe : p1VVal (gBlocksToP1Var R i j 1 ((0, 0), (0, (0, (0, (qB, 0))))))
              ((graphRaw R i).labelEnd (.abv 0 k) (ppSrcVec R i u)) = 0 := by
            have h4 : (graphRaw R i).labelEnd (.abv 0 k) (ppSrcVec R i u) =
                (eEval R i ((graphRaw R i).labelEnd (.abv 0 k) (ppSrcVec R i u))) • eVec R i := by
              funext w; by_cases hw : w = 4
              · subst hw; rw [Pi.smul_apply, eVec, singleV_apply_self]
                refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0); fin_cases r; simp [eEval]
              · rw [(graphRaw R i).labelEnd_apply_ne hw, Pi.smul_apply, eVec, singleV_apply_ne R _ hw, smul_zero]
            rw [h4, map_smul]; suffices p1VVal (gBlocksToP1Var R i j 1 ((0, 0), (0, (0, (0, (qB, 0)))))) (eVec R i) = 0 by rw [this, smul_zero]
            funext w; by_cases hw : w = 4
            · subst hw; refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0); fin_cases r
              change eEval R j _ = 0; rw [eEval_vVal_gBlocks]; split_ifs <;> rfl
            · unfold gBlocksToP1Var gNoTToP1Var; rw [p1VVal_layerGToP1Var, eVec, singleV_apply_ne R _ hw, map_zero]; rfl
          rw [hV0, hVe, map_zero, sub_self, p1LabelBoundary, p1AVal_zero_path, smul_zero, add_zero, smul_zero, eEval_zero]
        · change ((gCorePComplex R i j).d 1 (0, (0, (qB, 0)))).2.1.2.1.1.2 h k u = 0
          rw [gCorePComplex_d_eq, (gBlocks_d_aRP R _ h k u).1, p1AVal_d_pA R _ (.abvR 0 k) rfl (ppTgtVec_mem R i u)]
          have hA0 : ∀ (l : P1Label) (hl0 : l.isPin = false), (l = .kron 1 true ∨ l = .kron 1 false ∨ l = .abv 0 0 ∨ l = .abv 0 1 ∨ l = .abv 0 2) →
              ∀ x, p1AVal (gBlocksToP1Var R i j 1 ((0, 0), (0, (0, (0, (qB, 0)))))) (pA R l hl0) x = 0 := fun l hl0 hl x ↦
            p1AVal_gCoreP_zero_of_label R (0, (0, (qB, 0))) l hl0
              ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl,
               (fun _ h ↦ by rcases hl with rfl | rfl | rfl | rfl | rfl <;> cases h),
               fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
               (fun _ h ↦ by rcases hl with rfl | rfl | rfl | rfl | rfl <;> cases h),
               (fun _ h ↦ by rcases hl with rfl | rfl | rfl | rfl | rfl <;> cases h),
               (fun _ h ↦ by rcases hl with rfl | rfl | rfl | rfl | rfl <;> cases h),
               (fun _ h ↦ by rcases hl with rfl | rfl | rfl | rfl | rfl <;> cases h),
               fun _ ↦ rfl⟩ x
          have hV0 : p1VVal (gBlocksToP1Var R i j 1 ((0, 0), (0, (0, (0, (qB, 0)))))) (ppTgtVec R i u) = 0 := by
            funext w; by_cases hw : w = 2
            · subst hw
              have hpp : ∀ v, ppTgtEval R j (p1VVal (gBlocksToP1Var R i j 1 ((0, 0), (0, (0, (0, (qB, 0)))))) (ppTgtVec R i u)) v = 0 := fun v ↦ by
                rw [ppTgtEval_vVal_ppTgt]; split_ifs <;> rfl
              have ho : ∀ v, oTgtEval R j (p1VVal (gBlocksToP1Var R i j 1 ((0, 0), (0, (0, (0, (qB, 0)))))) (ppTgtVec R i u)) v = 0 := fun v ↦ by
                rw [oTgtEval_vVal_ppTgt]; split_ifs <;> rfl
              apply Prod.ext
              · apply (finSplitEquiv R (r1Dim0_2 j) 3).injective; simp only [Prod.fst_zero, map_zero]
                refine Prod.ext (funext fun v ↦ ?_) (funext fun v ↦ ho v)
                rcases j with _ | _ | _ | _ <;> first | exact hpp v | exact v.elim0
              · funext v; rcases j with _ | _ | _ | _ <;> first | exact v.elim0 | exact hpp v
            · unfold gBlocksToP1Var gNoTToP1Var; rw [p1VVal_layerGToP1Var, ppTgtVec, singleV_apply_ne R _ hw, map_zero]; rfl
          have hVe : p1VVal (gBlocksToP1Var R i j 1 ((0, 0), (0, (0, (0, (qB, 0))))))
              ((graphRaw R i).labelEnd (.abvR 0 k) (ppTgtVec R i u)) = 0 := by
            have h4 : (graphRaw R i).labelEnd (.abvR 0 k) (ppTgtVec R i u) =
                (eEval R i ((graphRaw R i).labelEnd (.abvR 0 k) (ppTgtVec R i u))) • eVec R i := by
              funext w; by_cases hw : w = 4
              · subst hw; rw [Pi.smul_apply, eVec, singleV_apply_self]
                refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0); fin_cases r; simp [eEval]
              · rw [(graphRaw R i).labelEnd_apply_ne hw, Pi.smul_apply, eVec, singleV_apply_ne R _ hw, smul_zero]
            rw [h4, map_smul]; suffices p1VVal (gBlocksToP1Var R i j 1 ((0, 0), (0, (0, (0, (qB, 0)))))) (eVec R i) = 0 by rw [this, smul_zero]
            funext w; by_cases hw : w = 4
            · subst hw; refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0); fin_cases r
              change eEval R j _ = 0; rw [eEval_vVal_gBlocks]; split_ifs <;> rfl
            · unfold gBlocksToP1Var gNoTToP1Var; rw [p1VVal_layerGToP1Var, eVec, singleV_apply_ne R _ hw, map_zero]; rfl
          rw [hV0, hVe, map_zero, sub_self, zero_add]
          have hxR : ∀ y, p1AVal (gBlocksToP1Var R i j 1 ((0, 0), (0, (0, (0, (qB, 0)))))) (pA R (.kron 1 true) rfl) y = 0 := hA0 _ rfl (by simp)
          have hyR : ∀ y, p1AVal (gBlocksToP1Var R i j 1 ((0, 0), (0, (0, (0, (qB, 0)))))) (pA R (.kron 1 false) rfl) y = 0 := hA0 _ rfl (by simp)
          have ha0 : ∀ y, p1AVal (gBlocksToP1Var R i j 1 ((0, 0), (0, (0, (0, (qB, 0)))))) (pA R (.abv 0 0) rfl) y = 0 := hA0 _ rfl (by simp)
          have ha1 : ∀ y, p1AVal (gBlocksToP1Var R i j 1 ((0, 0), (0, (0, (0, (qB, 0)))))) (pA R (.abv 0 1) rfl) y = 0 := hA0 _ rfl (by simp)
          have ha2 : ∀ y, p1AVal (gBlocksToP1Var R i j 1 ((0, 0), (0, (0, (0, (qB, 0)))))) (pA R (.abv 0 2) rfl) y = 0 := hA0 _ rfl (by simp)
          fin_cases k <;>
          · dsimp only [p1LabelBoundary, xR, yR, aa]
            simp only [p1AVal_sub_path, p1AVal_mul_path, hxR, hyR, ha0, ha1, ha2,
              map_zero, add_zero, sub_self, smul_zero, eEval_zero]
      · refine Prod.ext (funext fun h ↦ funext fun k ↦ funext fun u ↦ ?_)
          (funext fun h ↦ funext fun k ↦ funext fun u ↦ ?_)
        · change ((gCorePComplex R i j).d 1 (0, (0, (qB, 0)))).2.1.2.1.2.1 h k u = 0
          rw [gCorePComplex_d_eq, (gBlocks_d_aP R _ h k u).2, p1AVal_d_pA R _ (.abv 1 k) rfl (ppSrcVec_mem R i u)]
          have hV0 : p1VVal (gBlocksToP1Var R i j 1 ((0, 0), (0, (0, (0, (qB, 0)))))) (ppSrcVec R i u) = 0 := by
            funext w; by_cases hw : w = 3
            · subst hw
              have hpp : ∀ v, ppSrcEval R j (p1VVal (gBlocksToP1Var R i j 1 ((0, 0), (0, (0, (0, (qB, 0)))))) (ppSrcVec R i u)) v = 0 := fun v ↦ by
                rw [ppSrcEval_vVal_ppSrc]; split_ifs <;> rfl
              have ho : ∀ v, oSrcEval R j (p1VVal (gBlocksToP1Var R i j 1 ((0, 0), (0, (0, (0, (qB, 0)))))) (ppSrcVec R i u)) v = 0 := fun v ↦ by
                rw [oSrcEval_vVal_ppSrc]; split_ifs <;> rfl
              apply Prod.ext
              · apply (finSplitEquiv R (r1Dim0_3 j) 4).injective; simp only [Prod.fst_zero, map_zero]
                refine Prod.ext (funext fun v ↦ ?_) (funext fun v ↦ ho v)
                rcases j with _ | _ | _ | _ <;> first | exact hpp v | exact v.elim0
              · funext v; rcases j with _ | _ | _ | _ <;> first | exact v.elim0 | exact hpp v
            · unfold gBlocksToP1Var gNoTToP1Var; rw [p1VVal_layerGToP1Var, ppSrcVec, singleV_apply_ne R _ hw, map_zero]; rfl
          have hVe : p1VVal (gBlocksToP1Var R i j 1 ((0, 0), (0, (0, (0, (qB, 0))))))
              ((graphRaw R i).labelEnd (.abv 1 k) (ppSrcVec R i u)) = 0 := by
            have h4 : (graphRaw R i).labelEnd (.abv 1 k) (ppSrcVec R i u) =
                (eEval R i ((graphRaw R i).labelEnd (.abv 1 k) (ppSrcVec R i u))) • eVec R i := by
              funext w; by_cases hw : w = 4
              · subst hw; rw [Pi.smul_apply, eVec, singleV_apply_self]
                refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0); fin_cases r; simp [eEval]
              · rw [(graphRaw R i).labelEnd_apply_ne hw, Pi.smul_apply, eVec, singleV_apply_ne R _ hw, smul_zero]
            rw [h4, map_smul]; suffices p1VVal (gBlocksToP1Var R i j 1 ((0, 0), (0, (0, (0, (qB, 0)))))) (eVec R i) = 0 by rw [this, smul_zero]
            funext w; by_cases hw : w = 4
            · subst hw; refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0); fin_cases r
              change eEval R j _ = 0; rw [eEval_vVal_gBlocks]; split_ifs <;> rfl
            · unfold gBlocksToP1Var gNoTToP1Var; rw [p1VVal_layerGToP1Var, eVec, singleV_apply_ne R _ hw, map_zero]; rfl
          rw [hV0, hVe, map_zero, sub_self, p1LabelBoundary, p1AVal_zero_path, smul_zero, add_zero, smul_zero, eEval_zero]
        · change ((gCorePComplex R i j).d 1 (0, (0, (qB, 0)))).2.1.2.1.2.2 h k u = 0
          rw [gCorePComplex_d_eq, (gBlocks_d_aRP R _ h k u).2, p1AVal_d_pA R _ (.abvR 1 k) rfl (ppTgtVec_mem R i u)]
          have hA0 : ∀ (l : P1Label) (hl0 : l.isPin = false), (l = .kron 1 true ∨ l = .kron 1 false ∨ l = .abv 1 0 ∨ l = .abv 1 1 ∨ l = .abv 1 2) →
              ∀ x, p1AVal (gBlocksToP1Var R i j 1 ((0, 0), (0, (0, (0, (qB, 0)))))) (pA R l hl0) x = 0 := fun l hl0 hl x ↦
            p1AVal_gCoreP_zero_of_label R (0, (0, (qB, 0))) l hl0
              ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl,
               (fun _ h ↦ by rcases hl with rfl | rfl | rfl | rfl | rfl <;> cases h),
               fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
               (fun _ h ↦ by rcases hl with rfl | rfl | rfl | rfl | rfl <;> cases h),
               (fun _ h ↦ by rcases hl with rfl | rfl | rfl | rfl | rfl <;> cases h),
               (fun _ h ↦ by rcases hl with rfl | rfl | rfl | rfl | rfl <;> cases h),
               (fun _ h ↦ by rcases hl with rfl | rfl | rfl | rfl | rfl <;> cases h),
               fun _ ↦ rfl⟩ x
          have hV0 : p1VVal (gBlocksToP1Var R i j 1 ((0, 0), (0, (0, (0, (qB, 0)))))) (ppTgtVec R i u) = 0 := by
            funext w; by_cases hw : w = 2
            · subst hw
              have hpp : ∀ v, ppTgtEval R j (p1VVal (gBlocksToP1Var R i j 1 ((0, 0), (0, (0, (0, (qB, 0)))))) (ppTgtVec R i u)) v = 0 := fun v ↦ by
                rw [ppTgtEval_vVal_ppTgt]; split_ifs <;> rfl
              have ho : ∀ v, oTgtEval R j (p1VVal (gBlocksToP1Var R i j 1 ((0, 0), (0, (0, (0, (qB, 0)))))) (ppTgtVec R i u)) v = 0 := fun v ↦ by
                rw [oTgtEval_vVal_ppTgt]; split_ifs <;> rfl
              apply Prod.ext
              · apply (finSplitEquiv R (r1Dim0_2 j) 3).injective; simp only [Prod.fst_zero, map_zero]
                refine Prod.ext (funext fun v ↦ ?_) (funext fun v ↦ ho v)
                rcases j with _ | _ | _ | _ <;> first | exact hpp v | exact v.elim0
              · funext v; rcases j with _ | _ | _ | _ <;> first | exact v.elim0 | exact hpp v
            · unfold gBlocksToP1Var gNoTToP1Var; rw [p1VVal_layerGToP1Var, ppTgtVec, singleV_apply_ne R _ hw, map_zero]; rfl
          have hVe : p1VVal (gBlocksToP1Var R i j 1 ((0, 0), (0, (0, (0, (qB, 0))))))
              ((graphRaw R i).labelEnd (.abvR 1 k) (ppTgtVec R i u)) = 0 := by
            have h4 : (graphRaw R i).labelEnd (.abvR 1 k) (ppTgtVec R i u) =
                (eEval R i ((graphRaw R i).labelEnd (.abvR 1 k) (ppTgtVec R i u))) • eVec R i := by
              funext w; by_cases hw : w = 4
              · subst hw; rw [Pi.smul_apply, eVec, singleV_apply_self]
                refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0); fin_cases r; simp [eEval]
              · rw [(graphRaw R i).labelEnd_apply_ne hw, Pi.smul_apply, eVec, singleV_apply_ne R _ hw, smul_zero]
            rw [h4, map_smul]; suffices p1VVal (gBlocksToP1Var R i j 1 ((0, 0), (0, (0, (0, (qB, 0)))))) (eVec R i) = 0 by rw [this, smul_zero]
            funext w; by_cases hw : w = 4
            · subst hw; refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0); fin_cases r
              change eEval R j _ = 0; rw [eEval_vVal_gBlocks]; split_ifs <;> rfl
            · unfold gBlocksToP1Var gNoTToP1Var; rw [p1VVal_layerGToP1Var, eVec, singleV_apply_ne R _ hw, map_zero]; rfl
          rw [hV0, hVe, map_zero, sub_self, zero_add]
          have hxR : ∀ y, p1AVal (gBlocksToP1Var R i j 1 ((0, 0), (0, (0, (0, (qB, 0)))))) (pA R (.kron 1 true) rfl) y = 0 := hA0 _ rfl (by simp)
          have hyR : ∀ y, p1AVal (gBlocksToP1Var R i j 1 ((0, 0), (0, (0, (0, (qB, 0)))))) (pA R (.kron 1 false) rfl) y = 0 := hA0 _ rfl (by simp)
          have hb0 : ∀ y, p1AVal (gBlocksToP1Var R i j 1 ((0, 0), (0, (0, (0, (qB, 0)))))) (pA R (.abv 1 0) rfl) y = 0 := hA0 _ rfl (by simp)
          have hb1 : ∀ y, p1AVal (gBlocksToP1Var R i j 1 ((0, 0), (0, (0, (0, (qB, 0)))))) (pA R (.abv 1 1) rfl) y = 0 := hA0 _ rfl (by simp)
          have hb2 : ∀ y, p1AVal (gBlocksToP1Var R i j 1 ((0, 0), (0, (0, (0, (qB, 0)))))) (pA R (.abv 1 2) rfl) y = 0 := hA0 _ rfl (by simp)
          fin_cases k <;>
          · dsimp only [p1LabelBoundary, xR, yR, ab]
            simp only [p1AVal_sub_path, p1AVal_mul_path, hxR, hyR, hb0, hb1, hb2,
              map_zero, add_zero, sub_self, smul_zero, eEval_zero]
      · change ((gCorePComplex R i j).d 1 (0, (0, (qB, 0)))).2.1.2.2 = 0
        rw [gCoreP_d_rPP_eq]; exact (congrArg _ (map_zero ((kronRHomComplex R (.pPrimeKind i) (.pPrimeKind j)).d 1))).trans (smul_zero _)
    rw [Prod.fst_add, Prod.snd_add, h1, h2, add_zero]
  -- 2. Let `rhs` be the `rel2P` component of `d 1 fin0`; it is a 2-cocycle in `gRel2PSubComplex`!
  let rhs : (gRel2PSubComplex R i j).X (1 + 1) :=
    (splitGRel2A R i j).δ 1 (abX, 0) + ((splitGFinal R i j).δ 1 (qB, 0)).1
  have hrhs_eq : ((gFinalComplex R i j).d 1 fin0).1.1 = rhs := by
    have hadd : fin0 = ((0, (abX, 0)), (0 : GQUX R i j 1)) + ((0 : GRel2AX R i j 1), (qB, 0)) :=
      Prod.ext (Prod.ext (add_zero 0).symm (Prod.ext (add_zero _).symm (add_zero 0).symm))
        (Prod.ext (zero_add _).symm (add_zero 0).symm)
    rw [hadd, map_add]; rfl
  have hrhs_cocycle : (gRel2PSubComplex R i j).d (1 + 1) rhs = 0 := by
    have hdd := (gFinalComplex R i j).d_comp 1 fin0
    have hdfin0 : (gFinalComplex R i j).d 1 fin0 = ((rhs, 0), 0) :=
      Prod.ext (Prod.ext hrhs_eq hfin0_ab) hfin0_qu
    rw [hdfin0] at hdd
    exact congrArg (fun p ↦ p.1.1) hdd
  have hp_zero : (gRel2PSDR R i j).p (1 + 1) rhs = 0 := funext fun _ ↦ hrel2_p
  have hcb : (gRel2PSubComplex R i j).IsCoboundary rhs :=
    SDR.isCoboundary_of_sdr (gRel2PSDR R i j) hrhs_cocycle ⟨0, by rw [hp_zero]; exact map_zero _⟩
  obtain ⟨rel2P, hrel2_d⟩ := exists_d_eq_neg R hcb
  -- 3. Verify `((gCorePComplex).d 1 (0, ((rel2P, (abX, 0)), (qB, 0)))).1 = 0` (zero twist into `PH` since `rPP = 0`)!
  let cp : GCorePX R i j 1 := (0, ((rel2P, (abX, 0)), (qB, 0)))
  have hd_ph : ((gCorePComplex R i j).d 1 cp).1 = 0 := by
    let b : GBlocksX R i j 1 := ((0, 0), (0, cp))
    have hppTgt_v0 : ∀ u v, ppTgtEval R j (p1VVal (gBlocksToP1Var R i j 1 b) (ppTgtVec R i u)) v = 0 := fun u v ↦ by
      rw [ppTgtEval_vVal_ppTgt]; split_ifs <;> rfl
    have hppSrc_v0 : ∀ u v, ppSrcEval R j (p1VVal (gBlocksToP1Var R i j 1 b) (ppSrcVec R i u)) v = 0 := fun u v ↦ by
      rw [ppSrcEval_vVal_ppSrc]; split_ifs <;> rfl
    have hpSrc_v0 : ∀ u v, pSrcEval R j (p1VVal (gBlocksToP1Var R i j 1 b) (pSrcVec R i u)) v = 0 := fun u v ↦ by
      rw [pSrcEval_vVal_pSrc]; split_ifs <;> rfl
    have hpTgt_v0 : ∀ u v, pTgtEval R j (p1VVal (gBlocksToP1Var R i j 1 b) (pTgtVec R i u)) v = 0 := fun u v ↦ by
      rw [pTgtEval_vVal_pTgt]; split_ifs <;> rfl
    have hA_ph : ∀ (l : P1Label) (hl0 : l.isPin = false),
        (l = .h1 ∨ (∃ isX, l = .kron 0 isX) ∨ (∃ isX, l = .kron 1 isX)) →
        ∀ x, p1AVal (gBlocksToP1Var R i j 1 b) (pA R (withPin := false) l hl0) x = 0 := fun l hl0 hl x ↦ by
      rcases hl with rfl | ⟨isX, rfl⟩ | ⟨isX, rfl⟩
      · exact p1AVal_gCoreP_zero_of_label R cp .h1 rfl
          ⟨(fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ ↦ rfl),
           (fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h),
           (fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h),
           (fun h ↦ by rcases h with h | h <;> cases h)⟩ x
      · exact p1AVal_gCoreP_zero_of_label R cp (.kron 0 isX) rfl
          ⟨(fun _ _ ↦ rfl), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun h ↦ by rcases h with h | h <;> cases h),
           (fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h),
           (fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h),
           (fun h ↦ by rcases h with h | h <;> cases h)⟩ x
      · exact p1AVal_gCoreP_zero_of_label R cp (.kron 1 isX) rfl
          ⟨(fun _ h ↦ by cases h), (fun _ _ ↦ rfl), (fun _ h ↦ by cases h), (fun h ↦ by rcases h with h | h <;> cases h),
           (fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h),
           (fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h),
           (fun h ↦ by rcases h with h | h <;> cases h)⟩ x
    refine Prod.ext (Prod.ext (funext fun h ↦ funext fun u ↦ funext fun v ↦ ?_)
        (funext fun h ↦ funext fun u ↦ funext fun v ↦ ?_)) ?_
    · rw [gCorePComplex_d_eq, gBlocks_d_hP1 R b h u v, p1AVal_d_pA R _ .h1 rfl (pSrcVec_mem R i u)]
      simp only [p1LabelBoundary, p1AVal_zero_path, smul_zero, add_zero, gradedSign_smul_eq,
        ppTgtEval_zsmul, ppTgtEval_sub]
      have h1 : ppTgtEval R j (p1VVal (gBlocksToP1Var R i j 1 b) ((graphRaw R i).labelEnd .h1 (pSrcVec R i u))) v = 0 := by
        rw [labelEnd_h1_pSrc]; rcases i with _ | _ | _ | _
        · exact hppTgt_v0 u v
        · exact hppTgt_v0 u v
        · exact u.elim0
        · exact hppTgt_v0 u v
      have h2 : ppTgtEval R j ((graphRaw R j).labelEnd .h1 (p1VVal (gBlocksToP1Var R i j 1 b) (pSrcVec R i u))) v = 0 := by
        rw [ppTgtEval_labelEnd_h1]; rcases j with _ | _ | _ | _
        · exact hpSrc_v0 u v
        · exact hpSrc_v0 u v
        · exact v.elim0
        · exact hpSrc_v0 u v
      rw [h1, h2, sub_self, smul_zero]; rfl
    · rw [gCorePComplex_d_eq, gBlocks_d_hP0 R b h u v, p1AVal_d_pA R _ .h0 rfl (pTgtVec_mem R i u)]
      simp only [gradedSign_smul_eq, ppSrcEval_zsmul, ppSrcEval_add, ppSrcEval_sub]
      have h1 : ppSrcEval R j (p1VVal (gBlocksToP1Var R i j 1 b) ((graphRaw R i).labelEnd .h0 (pTgtVec R i u))) v = 0 := by
        rw [labelEnd_h0_pTgt]; rcases i with _ | _ | _ | _
        · rw [map_zero, ppSrcEval_zero]
        · exact u.elim0
        · exact hppSrc_v0 0 v
        · rw [map_zero, ppSrcEval_zero]
      have h2 : ppSrcEval R j ((graphRaw R j).labelEnd .h0 (p1VVal (gBlocksToP1Var R i j 1 b) (pTgtVec R i u))) v = 0 := by
        rw [ppSrcEval_labelEnd_h0]; rcases j with _ | _ | _ | _
        · rfl
        · rfl
        · exact hpTgt_v0 u 0
        · rfl
      have h3 : p1AVal (gBlocksToP1Var R i j 1 b) (p1LabelBoundary (withPin := false) R .h0) (pTgtVec R i u) = 0 := by
        dsimp only [p1LabelBoundary, xP, yP, xR, yR, ah1]
        rw [p1AVal_sub_path,
          p1AVal_mul_zero_both R _ _ _ (fun z ↦ p1AVal_mul_zero_both R _ _ _
            (hA_ph (.kron 0 false) rfl (Or.inr (Or.inl ⟨false, rfl⟩)))
            (hA_ph .h1 rfl (Or.inl rfl)) z)
            (hA_ph (.kron 1 true) rfl (Or.inr (Or.inr ⟨true, rfl⟩))),
          p1AVal_mul_zero_both R _ _ _ (fun z ↦ p1AVal_mul_zero_both R _ _ _
            (hA_ph (.kron 0 true) rfl (Or.inr (Or.inl ⟨true, rfl⟩)))
            (hA_ph .h1 rfl (Or.inl rfl)) z)
            (hA_ph (.kron 1 false) rfl (Or.inr (Or.inr ⟨false, rfl⟩))),
          sub_self]
      rw [h1, h2, h3, ppSrcEval_zero, sub_self, smul_zero, add_zero, smul_zero]; rfl
    · rw [gCoreP_d_pBlock_eq]; exact (congrArg _ (map_zero ((kronRHomComplex R (.pKind i) (.pKind j)).d 1))).trans (smul_zero _)
  have hd_fin : ((gCorePComplex R i j).d 1 cp).2 = 0 := by
    have hsplit : (cp.2 : GFinalX R i j 1) = ((rel2P, 0), 0) + fin0 :=
      Prod.ext (Prod.ext (add_zero _).symm (Prod.ext (zero_add _).symm (add_zero 0).symm))
        (Prod.ext (zero_add _).symm (add_zero 0).symm)
    rw [gCoreP_d_snd_eq R i j cp, hsplit, map_add]
    have h1 : (gFinalComplex R i j).d 1 ((rel2P, 0), 0) = (((gRel2PSubComplex R i j).d 1 rel2P, 0), 0) := by
      have hsub1 := splitTwist_sub_zero R (splitGFinal R i j) 1 (rel2P, 0)
      have hsub2 := splitTwist_sub_zero R (splitGRel2A R i j) 1 rel2P
      exact Prod.ext (Prod.ext rfl hsub2) hsub1
    have h2 : (gFinalComplex R i j).d 1 fin0 = ((rhs, 0), 0) :=
      Prod.ext (Prod.ext hrhs_eq hfin0_ab) hfin0_qu
    rw [h1, h2, hrel2_d]
    exact Prod.ext (Prod.ext (neg_add_cancel rhs) (add_zero 0)) (add_zero 0)
  refine ⟨rel2P, Prod.ext hd_ph hd_fin, ?_⟩
  have hdecomp : cp = (0, ((rel2P, 0), 0)) + ((0, ((0, (abX, 0)), 0)) + (0, (0, (qB, 0)))) :=
    Prod.ext (by dsimp only [cp]; simp)
      (Prod.ext (Prod.ext (by dsimp only [cp]; simp)
        (Prod.ext (by dsimp only [cp]; simp) (by dsimp only [cp]; simp)))
        (by dsimp only [cp]; simp))
  change gCorePTwist R i j cp =
    gCorePTwist R i j (0, ((0, (abX, 0)), 0)) + gCorePTwist R i j (0, (0, (qB, 0)))
  rw [hdecomp, gCorePTwist_add, gCorePTwist_add, gCorePTwist_rel2P_zero, zero_add]

/-- Evaluation of `smallD1` on a single `C`-monomial `(Pi.single k 1, 0, 0)`. -/
lemma smallD1_single_C (i j : ℕ) (k : Fin (i + j + 1)) (d : Fin (2 * (i + j) + 1)) :
    smallD1 R i j (Pi.single k 1, 0, 0) d =
      (if d.1 = 2 * k.1 then 1 else 0) - (if d.1 = i + k.1 then 1 else 0) - (if d.1 = j + k.1 then 1 else 0) := by
  dsimp only [smallD1, smallD1Fun, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [Pi.zero_apply, dite_eq_ite, ite_self, add_zero, sub_zero, Pi.single_apply]
  congr 1; congr 1
  · by_cases h : d.1 = 2 * k.1
    · rw [if_tC (by omega : d.1 % 2 = 0), if_tC (Fin.ext (by dsimp only; omega)), if_tC h]
    · rw [if_fC h]; by_cases hm : d.1 % 2 = 0
      · rw [if_tC hm, if_fC (fun hc ↦ h (by have := congrArg Fin.val hc; dsimp only at this; omega))]
      · rw [if_fC hm]
  · by_cases h : d.1 = i + k.1
    · rw [dif_tC (by have := k.2; omega : i ≤ d.1 ∧ d.1 ≤ 2 * i + j), if_tC (Fin.ext (by dsimp only; omega)), if_tC h]
    · rw [if_fC h]; by_cases hr : i ≤ d.1 ∧ d.1 ≤ 2 * i + j
      · rw [dif_tC hr, if_fC (fun hc ↦ h (by have := congrArg Fin.val hc; dsimp only at this; omega))]
      · rw [dif_fC hr]
  · by_cases h : d.1 = j + k.1
    · rw [dif_tC (by have := k.2; omega : j ≤ d.1 ∧ d.1 ≤ i + 2 * j), if_tC (Fin.ext (by dsimp only; omega)), if_tC h]
    · rw [if_fC h]; by_cases hr : j ≤ d.1 ∧ d.1 ≤ i + 2 * j
      · rw [dif_tC hr, if_fC (fun hc ↦ h (by have := congrArg Fin.val hc; dsimp only at this; omega))]
      · rw [dif_fC hr]

/-! ## Section 4: Regimes 1 (`k.1 ≤ i ∧ k.1 ≤ j`) and 2 (`i ≤ k.1 ∧ j ≤ k.1`) -/

/-- **Regime 1** (`k.1 ≤ i ∧ k.1 ≤ j`): `c0 = z^k`, `c1 = 0`, `A = 0`, `B = -z^k`, `Q = 0`. -/
theorem twist_F_cocycleC_regime1 (i j : ℕ) (k : Fin (i + j + 1)) (hki : k.1 ≤ i) (hkj : k.1 ≤ j) :
    (fSDR R i j).p 2 ((splitRest R i j).δ 1 ((restSDR R i j).i 1 (0, fun _ ↦ (Pi.single k 1, 0, 0)))) ⟨rfl⟩ =
      smallD1 R i j (Pi.single k 1, 0, 0) := by
  let c0 : Fin (j + 1) → R := Pi.single ⟨k.1, by omega⟩ 1
  let B : Fin (i + 1) → R := -(Pi.single ⟨k.1, by omega⟩ 1)
  let qB : GQBlockX R i j 1 := ((gQ01SDR R i j).i 1 (fun _ ↦ (c0, 0)), 0)
  have hqB_d : (gQBlockComplex R i j).d 1 qB = 0 :=
    splitTwist_d_zero_right R (splitGQBlock R i j) 1 _ qB rfl
      (((gQ01SDR R i j).d_i 1 _).trans (map_zero _))
  have hq01_poly : q01ToPolyMap R i j (c0, 0) = Pi.single k 1 := by
    funext d; dsimp only [q01ToPolyMap, LinearMap.coe_mk, AddHom.coe_mk, c0]
    simp only [Pi.zero_apply, dite_eq_ite, ite_self, add_zero, Pi.single_apply]
    by_cases hd : d = k
    · subst hd; rw [dif_tC (by omega : d.1 < j + 1), if_tC rfl, if_tC rfl]
    · rw [if_fC hd]; by_cases hlt : d.1 < j + 1
      · rw [dif_tC hlt, if_fC (fun hc ↦ hd (Fin.ext (by have := congrArg Fin.val hc; exact this)))]
      · rw [dif_fC hlt]
  have hab_poly : abToRel2Map R i j (0, B) = Pi.single k 1 := by
    funext d; dsimp only [abToRel2Map, LinearMap.coe_mk, AddHom.coe_mk, B]
    simp only [Pi.zero_apply, dite_eq_ite, ite_self, zero_sub, Pi.neg_apply, Pi.single_apply, neg_zero]
    by_cases hd : d = k
    · subst hd; rw [dif_tC (by omega : d.1 < i + 1), if_tC rfl, if_tC rfl, neg_neg]
    · rw [if_fC hd]; by_cases hlt : d.1 < i + 1
      · rw [dif_tC hlt, if_fC (fun hc ↦ hd (Fin.ext (by have := congrArg Fin.val hc; exact this))), neg_zero, neg_zero]
      · rw [dif_fC hlt, neg_zero]
  have hrel2_p : (gRel2PSDR R i j).p (1 + 1)
      ((splitGRel2A R i j).δ 1 ((gAPBPSDR R i j).i 1 (fun _ ↦ (0, B)), 0) +
       ((splitGFinal R i j).δ 1 (qB, 0)).1) ⟨rfl⟩ = 0 := by
    exact (congrFun (map_add ((gRel2PSDR R i j).p (1 + 1)) _ _) ⟨rfl⟩).trans
      (by change (gRel2PSDR R i j).p (1 + 1) _ ⟨rfl⟩ + (gRel2PSDR R i j).p (1 + 1) _ ⟨rfl⟩ = 0
          rw [gRel2P_twist_AB_eq, gRel2PSDR_p_δ_q01, hab_poly, hq01_poly, add_neg_cancel])
  obtain ⟨rel2P, hd, htw⟩ := exists_gCoreP_cocycle_of_zero_rPP R i j 0 B qB hqB_d hrel2_p
  have hp : (gQBlockSDR R i j).p 1 qB ⟨rfl⟩ = Pi.single k 1 := by
    rw [gQBlockSDR_p_of_zero]
    exact (congrArg (fun f ↦ q01ToPolyMap R i j (f ⟨rfl⟩)) ((gQ01SDR R i j).p_i 1 (fun _ ↦ (c0, 0)))).trans hq01_poly
  rw [twist_F_C_of_gCoreP_cocycle R i j (Pi.single k 1) (0, ((rel2P, ((gAPBPSDR R i j).i 1 (fun _ ↦ (0, B)), 0)), (qB, 0))) hd hp, htw]
  funext d
  change gCorePTwist R i j (gCoreP_bP R i j B) d + gCorePTwist R i j (gCoreP_q0 R i j c0) d =
    smallD1 R i j (Pi.single k 1, 0, 0) d
  rw [twist_F_bP, twist_F_q0, smallD1_single_C]
  dsimp only [B, c0]
  simp only [Pi.neg_apply, Pi.single_apply]
  have h1 : -(if h : d.1 < 2 * i + 1 ∧ d.1 % 2 = 0 then -(if (⟨d.1 / 2, by omega⟩ : Fin (i + 1)) = ⟨k.1, by omega⟩ then (1 : R) else 0) else 0) =
      if d.1 = 2 * k.1 then 1 else 0 := by
    by_cases hdk : d.1 = 2 * k.1
    · rw [dif_tC (by omega), if_tC (Fin.ext (by dsimp only; omega)), if_tC hdk, neg_neg]
    · rw [if_fC hdk]; split_ifs with hA hB
      · exact absurd (by have := congrArg Fin.val hB; dsimp only at this; omega) hdk
      · simp
      · simp
  have h2 : (if h : j ≤ d.1 ∧ d.1 - j < i + 1 then -(if (⟨d.1 - j, h.2⟩ : Fin (i + 1)) = ⟨k.1, by omega⟩ then (1 : R) else 0) else 0) =
      -(if d.1 = j + k.1 then 1 else 0) := by
    by_cases hdk : d.1 = j + k.1
    · rw [dif_tC (by omega), if_tC (Fin.ext (by dsimp only; omega)), if_tC hdk]
    · rw [if_fC hdk, neg_zero]; split_ifs with hA hB
      · exact absurd (by have := congrArg Fin.val hB; dsimp only at this; omega) hdk
      · simp
      · rfl
  have h3 : (if h : i ≤ d.1 ∧ d.1 - i < j + 1 then -(if (⟨d.1 - i, h.2⟩ : Fin (j + 1)) = ⟨k.1, by omega⟩ then (1 : R) else 0) else 0) =
      -(if d.1 = i + k.1 then 1 else 0) := by
    by_cases hdk : d.1 = i + k.1
    · rw [dif_tC (by omega), if_tC (Fin.ext (by dsimp only; omega)), if_tC hdk]
    · rw [if_fC hdk, neg_zero]; split_ifs with hA hB
      · exact absurd (by have := congrArg Fin.val hB; dsimp only at this; omega) hdk
      · simp
      · rfl
  rw [h1, h2, h3]; ring

/-- **Regime 2** (`i ≤ k.1 ∧ j ≤ k.1`): `c0 = 0`, `c1 = z^{k - i}`, `A = z^{k - j}`, `B = 0`, `Q = 0`. -/
theorem twist_F_cocycleC_regime2 (i j : ℕ) (k : Fin (i + j + 1)) (hik : i ≤ k.1) (hjk : j ≤ k.1) :
    (fSDR R i j).p 2 ((splitRest R i j).δ 1 ((restSDR R i j).i 1 (0, fun _ ↦ (Pi.single k 1, 0, 0)))) ⟨rfl⟩ =
      smallD1 R i j (Pi.single k 1, 0, 0) := by
  let c1 : Fin (j + 1) → R := Pi.single ⟨k.1 - i, by have := k.2; omega⟩ 1
  let A : Fin (i + 1) → R := Pi.single ⟨k.1 - j, by have := k.2; omega⟩ 1
  let qB : GQBlockX R i j 1 := ((gQ01SDR R i j).i 1 (fun _ ↦ (0, c1)), 0)
  have hqB_d : (gQBlockComplex R i j).d 1 qB = 0 :=
    splitTwist_d_zero_right R (splitGQBlock R i j) 1 _ qB rfl
      (((gQ01SDR R i j).d_i 1 _).trans (map_zero _))
  have hq01_poly : q01ToPolyMap R i j (0, c1) = Pi.single k 1 := by
    funext d; dsimp only [q01ToPolyMap, LinearMap.coe_mk, AddHom.coe_mk, c1]
    simp only [Pi.zero_apply, dite_eq_ite, ite_self, zero_add, Pi.single_apply]
    by_cases hd : d = k
    · subst hd; rw [dif_tC (by have := d.2; omega : i ≤ d.1 ∧ d.1 - i < j + 1), if_tC rfl, if_tC rfl]
    · rw [if_fC hd]; by_cases hlt : i ≤ d.1 ∧ d.1 - i < j + 1
      · rw [dif_tC hlt, if_fC (fun hc ↦ hd (Fin.ext (by have := congrArg Fin.val hc; dsimp only at this; omega)))]
      · rw [dif_fC hlt]
  have hab_poly : abToRel2Map R i j (A, 0) = Pi.single k 1 := by
    funext d; dsimp only [abToRel2Map, LinearMap.coe_mk, AddHom.coe_mk, A]
    simp only [Pi.zero_apply, dite_eq_ite, ite_self, sub_zero, Pi.single_apply]
    by_cases hd : d = k
    · subst hd; rw [dif_tC (by have := d.2; omega : j ≤ d.1 ∧ d.1 - j < i + 1), if_tC rfl, if_tC rfl]
    · rw [if_fC hd]; by_cases hlt : j ≤ d.1 ∧ d.1 - j < i + 1
      · rw [dif_tC hlt, if_fC (fun hc ↦ hd (Fin.ext (by have := congrArg Fin.val hc; dsimp only at this; omega)))]
      · rw [dif_fC hlt]
  have hrel2_p : (gRel2PSDR R i j).p (1 + 1)
      ((splitGRel2A R i j).δ 1 ((gAPBPSDR R i j).i 1 (fun _ ↦ (A, 0)), 0) +
       ((splitGFinal R i j).δ 1 (qB, 0)).1) ⟨rfl⟩ = 0 := by
    exact (congrFun (map_add ((gRel2PSDR R i j).p (1 + 1)) _ _) ⟨rfl⟩).trans
      (by change (gRel2PSDR R i j).p (1 + 1) _ ⟨rfl⟩ + (gRel2PSDR R i j).p (1 + 1) _ ⟨rfl⟩ = 0
          rw [gRel2P_twist_AB_eq, gRel2PSDR_p_δ_q01, hab_poly, hq01_poly, add_neg_cancel])
  obtain ⟨rel2P, hd, htw⟩ := exists_gCoreP_cocycle_of_zero_rPP R i j A 0 qB hqB_d hrel2_p
  have hp : (gQBlockSDR R i j).p 1 qB ⟨rfl⟩ = Pi.single k 1 := by
    rw [gQBlockSDR_p_of_zero]
    exact (congrArg (fun f ↦ q01ToPolyMap R i j (f ⟨rfl⟩)) ((gQ01SDR R i j).p_i 1 (fun _ ↦ (0, c1)))).trans hq01_poly
  rw [twist_F_C_of_gCoreP_cocycle R i j (Pi.single k 1) (0, ((rel2P, ((gAPBPSDR R i j).i 1 (fun _ ↦ (A, 0)), 0)), (qB, 0))) hd hp, htw]
  funext d
  change gCorePTwist R i j (gCoreP_aP R i j A) d + gCorePTwist R i j (gCoreP_q1 R i j c1) d =
    smallD1 R i j (Pi.single k 1, 0, 0) d
  rw [twist_F_aP, twist_F_q1, smallD1_single_C]
  dsimp only [A, c1]
  simp only [Pi.single_apply]
  have h1 : (if h : 2 * j ≤ d.1 ∧ d.1 - 2 * j < 2 * i + 1 ∧ (d.1 - 2 * j) % 2 = 0 then
        if (⟨(d.1 - 2 * j) / 2, by omega⟩ : Fin (i + 1)) = ⟨k.1 - j, by have := k.2; omega⟩ then (1 : R) else 0 else 0) =
      if d.1 = 2 * k.1 then 1 else 0 := by
    by_cases hdk : d.1 = 2 * k.1
    · rw [dif_tC (by have := k.2; omega), if_tC (Fin.ext (by dsimp only; omega)), if_tC hdk]
    · rw [if_fC hdk]; split_ifs with hA hB
      · exact absurd (by have := congrArg Fin.val hB; dsimp only at this; omega) hdk
      · rfl
      · rfl
  have h2 : (if h : 2 * j ≤ d.1 ∧ d.1 - 2 * j < i + 1 then
        if (⟨d.1 - 2 * j, h.2⟩ : Fin (i + 1)) = ⟨k.1 - j, by have := k.2; omega⟩ then (1 : R) else 0 else 0) =
      if d.1 = j + k.1 then 1 else 0 := by
    by_cases hdk : d.1 = j + k.1
    · rw [dif_tC (by have := k.2; omega), if_tC (Fin.ext (by dsimp only; omega)), if_tC hdk]
    · rw [if_fC hdk]; split_ifs with hA hB
      · exact absurd (by have := congrArg Fin.val hB; dsimp only at this; omega) hdk
      · rfl
      · rfl
  have h3 : (if h : 2 * i ≤ d.1 ∧ d.1 - 2 * i < j + 1 then
        -(if (⟨d.1 - 2 * i, h.2⟩ : Fin (j + 1)) = ⟨k.1 - i, by have := k.2; omega⟩ then (1 : R) else 0) else 0) =
      -(if d.1 = i + k.1 then 1 else 0) := by
    by_cases hdk : d.1 = i + k.1
    · rw [dif_tC (by have := k.2; omega), if_tC (Fin.ext (by dsimp only; omega)), if_tC hdk]
    · rw [if_fC hdk, neg_zero]; split_ifs with hA hB
      · exact absurd (by have := congrArg Fin.val hB; dsimp only at this; omega) hdk
      · simp
      · rfl
  rw [h1, h2, h3]; ring

/-! ## Section 5: Regime 3 (`j < k.1 ∧ k.1 < i`, so `i ≥ 2`) -/

/-- Exact matrix entries of `Q := (gQQuotSDR_gt R i j hgt).i 1 (fun _ ↦ Pi.single ⟨i - 1 - k.1, _⟩ 1)`
in Regime 3 (`j < k.1 ∧ k.1 < i`): ONLY `(Q.2 ⟨rfl⟩).2` is nonzero, with a single `1` at
`(i + j + 2 - k.1, j + 3)`! -/
private lemma gQQuotSDR_gt_i_reg3 (i j : ℕ) (k : Fin (i + j + 1)) (hjk : j < k.1) (hki : k.1 < i) :
    let Q := (gQQuotSDR_gt R i j (by omega)).i 1 (fun _ ↦ Pi.single ⟨i - 1 - k.1, by omega⟩ 1)
    Q.1 = 0 ∧
    (Q.2 ⟨rfl⟩).1 = 0 ∧
    ∀ (u : Fin (i + 3)) (v : Fin (j + 4)),
      (Q.2 ⟨rfl⟩).2 u v = if u.1 = i + j + 2 - k.1 ∧ v.1 = j + 3 then 1 else 0 := by
  dsimp only
  let hgt : j < i := by omega
  let γ : Fin (i - j - 1) → R := Pi.single ⟨i - 1 - k.1, by omega⟩ 1
  let Q := (gQQuotSDR_gt R i j hgt).i 1 (fun _ ↦ γ)
  have hQ1 : Q.1 = 0 := funext fun h ↦ by have := h.down; dsimp [KronKind.deg] at this; omega
  have hQ_i : Q.2 ⟨rfl⟩ =
      (fun _ _ ↦ 0, fun u v ↦ if h : u.1 < i + 2 then
        diagSurjInjSec R R (i + 2) (j + 3) (fun r ↦ γ ⟨r.1, by omega⟩) ⟨u.1, h⟩ v else 0) := by
    let u0 : (SDR.singleComplex (R := R) 1 (Fin (i + 2 - (j + 3)) → R)).X 1 :=
      fun _ r ↦ γ ⟨r.1, by omega⟩
    have hm : (SDR.mergeZeroRight (diagSurjOpInjSDR R R 0 (i + 2) (j + 3) (by omega))
        (twoTermEquivZeroSDR 0 (LinearEquiv.refl R (Fin (i + 2 + 2) → Fin (j + 3 + 1) → R)))
        (fun _ ↦ 0) (fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, add_zero])).i 1 u0 =
        ((diagSurjOpInjSDR R R 0 (i + 2) (j + 3) (by omega)).i 1 u0, 0) :=
      mergeZeroRight_i R _ _ _ _ 1 u0
    have h1 : Q.2 ⟨rfl⟩ = (((kronRHomPolyPolyElim R (i + 2) (j + 3)).e 1).symm
        ((SDR.mergeZeroRight (diagSurjOpInjSDR R R 0 (i + 2) (j + 3) (by omega))
          (twoTermEquivZeroSDR 0 (LinearEquiv.refl R (Fin (i + 2 + 2) → Fin (j + 3 + 1) → R)))
          (fun _ ↦ 0) (fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, add_zero])).i 1 u0)).2 ⟨rfl⟩ := rfl
    rw [h1, hm]
    refine Prod.ext (funext fun _ ↦ funext fun _ ↦ rfl) (funext fun u ↦ funext fun v ↦ ?_)
    change (if h : u.1 < i + 2 then
      diagSurjInjSec R R (i + 2) (j + 3) (fun r ↦ γ ⟨r.1, by omega⟩) ⟨u.1, h⟩ v + 0 else 0) =
      if h : u.1 < i + 2 then
        diagSurjInjSec R R (i + 2) (j + 3) (fun r ↦ γ ⟨r.1, by omega⟩) ⟨u.1, h⟩ v else 0
    split_ifs <;> simp
  refine ⟨hQ1, congrArg Prod.fst hQ_i, fun u v ↦ ?_⟩
  rw [congrFun (congrFun (congrArg Prod.snd hQ_i) u) v]
  dsimp only [diagSurjInjSec, LinearMap.coe_mk, AddHom.coe_mk, γ]
  by_cases huv : u.1 = i + j + 2 - k.1 ∧ v.1 = j + 3
  · rw [if_tC huv, dif_tC (by omega : u.1 < i + 2), dif_tC (by omega : v.1 = j + 3 ∧ j + 3 ≤ u.1),
      Pi.single_apply, if_tC (Fin.ext (by dsimp only; omega))]
  · rw [if_fC huv]
    by_cases hu : u.1 < i + 2
    · rw [dif_tC hu]; by_cases hv : v.1 = j + 3 ∧ j + 3 ≤ u.1
      · rw [dif_tC hv, Pi.single_apply, if_fC (fun hc ↦ huv ⟨by have := congrArg Fin.val hc; dsimp only at this; omega, hv.1⟩)]
      · rw [dif_fC hv]
    · rw [dif_fC hu]

/-- Explicit `q0` correction in Regime 3 (`j < k.1 ∧ k.1 < i`). -/
private def q0Reg3 (j : ℕ) (k : ℕ) :
    (SDR.twoTermComplex (R := R) 1 (rightSymPolyOp R R 2 (j + 3))).X 1 :=
  (fun _ r v ↦
    if k = j + 1 then (if (r.1 = 0 ∧ v.1 = j + 1) ∨ (r.1 = 1 ∧ v.1 = j + 2) then 1 else 0)
    else if k = j + 2 then (if r.1 = 0 ∧ v.1 = j + 2 then 1 else 0)
    else 0,
   fun h ↦ by exfalso; have := h.down; omega)

set_option maxHeartbeats 800000 in
/-- **Regime 3** (`j < k.1 ∧ k.1 < i`, so `i ≥ 2`): `B = -z^k`, `A = 0`, `Q = gQQuotSDR_gt.i 1`,
`q0 = q0Reg3`, `q1 = 0`. -/
theorem twist_F_cocycleC_regime3 (i j : ℕ) (k : Fin (i + j + 1)) (hjk : j < k.1) (hki : k.1 < i) :
    (fSDR R i j).p 2 ((splitRest R i j).δ 1 ((restSDR R i j).i 1 (0, fun _ ↦ (Pi.single k 1, 0, 0)))) ⟨rfl⟩ =
      smallD1 R i j (Pi.single k 1, 0, 0) := by
  have hgt : j < i := by omega
  let γ : Fin (i - j - 1) → R := Pi.single ⟨i - 1 - k.1, by omega⟩ 1
  let Q := (gQQuotSDR_gt R i j hgt).i 1 (fun _ ↦ γ)
  let q0 := q0Reg3 R j k.1
  let qB : GQBlockX R i j 1 := ((q0, 0), Q)
  let B : Fin (i + 1) → R := -(Pi.single ⟨k.1, by omega⟩ 1)
  have hQ := gQQuotSDR_gt_i_reg3 R i j k hjk hki
  -- 1. `qB` is a degree-1 cocycle in `gQBlockComplex`
  have hqB_d : (gQBlockComplex R i j).d 1 qB = 0 := by
    have hdQ : (gQQuotComplex R i j).d 1 Q = 0 := ((gQQuotSDR_gt R i j hgt).d_i 1 (fun _ ↦ γ)).trans (map_zero _)
    refine splitTwist_d_eq_zero R (splitGQBlock R i j) 1 (q0, 0) Q qB rfl ?_ hdQ
    change ((gCorePComplex R i j).d 1 (0, (0, (qB, 0)))).2.2.1.1 = 0
    rw [gCoreP_d_q01_eq]
    refine Prod.ext
      (Prod.ext (funext fun h ↦ by exfalso; have := h.down; omega)
        (funext fun h ↦ funext fun m ↦ funext fun v ↦ ?_))
      (Prod.ext (funext fun h ↦ by exfalso; have := h.down; omega)
        (funext fun h ↦ funext fun m ↦ funext fun v ↦ ?_))
    · change -(rightSymPolyOp R R 2 (j + 3) (q0.1 ⟨rfl⟩) m v) +
        ((Q.2 ⟨rfl⟩).2 ⟨i + m.1, by have := m.2; dsimp [KronKind.dimTgt]; omega⟩ v -
         (Q.2 ⟨rfl⟩).1 ⟨i + m.1 + 1, by have := m.2; dsimp [KronKind.dimTgt]; omega⟩ v) = 0
      rw [hQ.2.1, hQ.2.2]
      change -(rightSymPolyOp R R 2 (j + 3) (q0.1 ⟨rfl⟩) m v) +
        ((if i + m.1 = i + j + 2 - k.1 ∧ v.1 = j + 3 then (1 : R) else 0) - 0) = 0
      dsimp only [rightSymPolyOp, diagSurjOp, LinearMap.coe_mk, AddHom.coe_mk, q0, q0Reg3]
      fin_cases m <;>
      · by_cases hk1 : k.1 = j + 1
        · simp only [hk1, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_castSucc, Fin.val_succ, Fin.val_mk,
            Fin.castSucc_zero, Fin.castSucc_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.val_two,
            true_and, false_and, or_false, false_or]; split_ifs <;> (try simp only [true_and, false_and, or_false, false_or] at *) <;> first | omega | ring
        · by_cases hk2 : k.1 = j + 2
          · simp only [hk1, hk2, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_castSucc, Fin.val_succ, Fin.val_mk,
              Fin.castSucc_zero, Fin.castSucc_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.val_two,
              true_and, false_and, or_false, false_or]; split_ifs <;> (try simp only [true_and, false_and, or_false, false_or] at *) <;> first | omega | ring
          · simp only [hk1, hk2, ↓reduceIte]; split_ifs <;> first | omega | ring
    · change -(rightSymPolyOp R R 2 (j + 3) 0 m v) -
        ((Q.2 ⟨rfl⟩).2 ⟨m.1, by have := m.2; dsimp [KronKind.dimTgt]; omega⟩ v -
         (Q.2 ⟨rfl⟩).1 ⟨m.1 + 1, by have := m.2; dsimp [KronKind.dimTgt]; omega⟩ v) = 0
      rw [map_zero, hQ.2.1, hQ.2.2]
      have hne : ¬ (m.1 = i + j + 2 - k.1 ∧ v.1 = j + 3) := by have := m.2; omega
      rw [if_fC hne]; simp
  -- 2. `(gQBlockSDR R i j).p 1 qB ⟨rfl⟩ = Pi.single k 1`
  have hp : (gQBlockSDR R i j).p 1 qB ⟨rfl⟩ = Pi.single k 1 := by
    rw [gQBlockSDR_gt_p_of_i R i j hgt (q0, 0) γ]
    have hq01p : (gQ01SDR R i j).p 1 (q0, 0) ⟨rfl⟩ = (0, 0) := by
      rw [gQ01SDR_p_eq]; refine Prod.ext (funext fun r ↦ ?_) rfl
      dsimp only [q0, q0Reg3]; have hr := r.2
      split_ifs <;> first | omega | rfl
    rw [hq01p]; funext d
    change (if h : d.1 < j + 1 then (0 : R) else if h2 : d.1 < i then γ ⟨i - 1 - d.1, by omega⟩ else 0) = Pi.single (M := fun _ ↦ R) k 1 d
    dsimp only [γ]
    by_cases hd : d = k
    · subst hd; rw [dif_fC (by omega), dif_tC hki, Pi.single_apply, if_tC rfl, Pi.single_apply, if_tC rfl]
    · rw [Pi.single_apply, if_fC hd]
      by_cases h1 : d.1 < j + 1
      · rw [dif_tC h1]
      · rw [dif_fC h1]; by_cases h2 : d.1 < i
        · rw [dif_tC h2, Pi.single_apply, if_fC (fun hc ↦ hd (Fin.ext (by have := congrArg Fin.val hc; dsimp only at this; omega)))]
        · rw [dif_fC h2]
  -- 3. `abToRel2Map R i j (0, B) = Pi.single k 1`
  have hab_poly : abToRel2Map R i j (0, B) = Pi.single k 1 := by
    funext d; dsimp only [abToRel2Map, LinearMap.coe_mk, AddHom.coe_mk, B]
    simp only [Pi.zero_apply, dite_eq_ite, ite_self, zero_sub, Pi.neg_apply, Pi.single_apply, neg_zero]
    by_cases hd : d = k
    · subst hd; rw [dif_tC (by omega : d.1 < i + 1), if_tC rfl, if_tC rfl, neg_neg]
    · rw [if_fC hd]; by_cases hlt : d.1 < i + 1
      · rw [dif_tC hlt, if_fC (fun hc ↦ hd (Fin.ext (by have := congrArg Fin.val hc; exact this))), neg_zero, neg_zero]
      · rw [dif_fC hlt, neg_zero]
  -- 4. Compute `(gRel2PSDR R i j).p (1 + 1) (((splitGFinal R i j).δ 1 (qB, 0)).1) ⟨rfl⟩ = -(Pi.single k 1)`
  have hrel2_qB : (gRel2PSDR R i j).p (1 + 1) (((splitGFinal R i j).δ 1 (qB, 0)).1) ⟨rfl⟩ = -(Pi.single k 1) := by
    let cpQ : GCorePX R i j 1 := (0, (0, (qB, 0)))
    let bQ : GBlocksX R i j 1 := ((0, 0), (0, cpQ))
    let fQ : P1Var0 R i j 1 := gBlocksToP1Var R i j 1 bQ
    have hVQ : p1VVal fQ = 0 := p1VVal_gCoreP_zero R cpQ rfl rfl hQ.1 rfl
    have hq02 : cpQ.2.2.1.1.1.2 = 0 := funext fun h ↦ by have := h.down; omega
    have hAneQ : ∀ (l : P1Label) (hl0 : l.isPin = false), (∀ m, l ≠ .q 0 m) → (∀ isX, l ≠ .kron 2 isX) →
        ∀ x, p1AVal fQ (pA R (withPin := false) l hl0) x = 0 := fun l hl0 hq0 hk2 x ↦
      p1AVal_gCoreP_zero_of_label R cpQ l hl0
        ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun isX h ↦ absurd h (hk2 isX), fun _ ↦ rfl,
         fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
         fun m h ↦ absurd h (hq0 m), fun _ _ ↦ hq02, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl⟩ x
    have hk2_eval : ∀ (isX : Bool) (u : Fin (i + 3)) (v : Fin (j + 4)),
        qSrcEval R j (p1AVal fQ (pA R (.kron 2 isX) rfl) (qTgtVec R i u)) v =
          if !isX ∧ u.1 = i + j + 2 - k.1 ∧ v.1 = j + 3 then 1 else 0 := fun isX u v ↦ by
      rw [qSrcEval_aVal_kron2, dif_tC (by dsimp [KronKind.deg])]
      cases isX
      · simp only [Bool.not_false, true_and, Bool.false_eq_true, ↓reduceIte]; exact hQ.2.2 u v
      · simp only [Bool.not_true, false_and, ↓reduceIte]; rw [hQ.2.1]; rfl
    change (gRel2PSDR R i j).p (1 + 1) ((gCorePComplex R i j).d 1 cpQ).2.1.1 ⟨rfl⟩ = -(Pi.single k 1)
    funext d
    rcases i with _ | _ | _ | mi
    · omega
    · omega
    · -- i = 2, hence j = 0, k = 1!
      have hj0 : j = 0 := by omega
      have hk1 : k.1 = 1 := by omega
      subst hj0
      change ((gCorePComplex R 2 0).d 1 cpQ).2.1.1.1 ⟨rfl⟩ 0 ⟨d.1, by show d.1 < 0 + 3; have := d.2; omega⟩ = -(Pi.single (M := fun _ ↦ R) k 1 d)
      rw [gCorePComplex_d_eq, gBlocks_d_rel2P R bQ ⟨rfl⟩ 0 ⟨d.1, by show d.1 < 0 + 3; have := d.2; omega⟩,
        p1AVal_d_pA R fQ .rel2 rfl (ppSrcVec_mem R 2 0), hVQ]
      simp only [LinearMap.zero_apply, map_zero, sub_self, zero_add, gradedSign_smul_eq,
        show (KronKind.pPrimeKind 2).deg = 0 from rfl, Int.negOnePow_one, Int.negOnePow_zero,
        qTgtEval_zsmul, Units.neg_smul, one_smul, qTgtEval_neg]
      dsimp only [p1LabelBoundary, dot3]
      rw [p1AVal_sub_path, p1AVal_gBlocks_dot4_cV_zero, sub_zero,
        p1AVal_add_path, p1AVal_add_path, p1AVal_add_path, p1AVal_add_path, p1AVal_add_path]
      have hterm1 : ∀ m : Fin 3, p1AVal fQ (ab R m * at_ R * aq1 R m) (ppSrcVec R 2 0) = 0 := fun m ↦
        p1AVal_mul_zero_both R fQ _ _ (fun y ↦ p1AVal_mul_zero_both R fQ _ _
          (hAneQ (.abv 1 m) rfl (by intro _ h; cases h) (by intro _ h; cases h))
          (hAneQ .t rfl (by intro _ h; cases h) (by intro _ h; cases h)) y)
          (hAneQ (.q 1 m) rfl (by intro _ h; cases h) (by intro _ h; cases h)) _
      have hterm0 : ∀ m : Fin 3, qTgtEval R 0 (p1AVal fQ (aa R m * at_ R * aq0 R m) (ppSrcVec R 2 0)) ⟨d.1, by have := d.2; omega⟩ =
          if m = 0 then q0.1 ⟨rfl⟩ 0 ⟨d.1, by have := d.2; omega⟩ else 0 := fun m ↦ by
        rw [p1AVal_mul_left_zero R fQ _ _ (fun y ↦ p1AVal_mul_zero_both R fQ _ _
          (hAneQ (.abv 0 m) rfl (by intro _ h; cases h) (by intro _ h; cases h))
          (hAneQ .t rfl (by intro _ h; cases h) (by intro _ h; cases h)) y), act_mulC, act_pAC, act_pAC]
        have hact : (graphRaw R 2).labelEnd (.abv 0 m) (ppSrcVec R 2 0) = if m = 0 then eVec R 2 else 0 := by
          funext w; by_cases hw : w = 4
          · subst hw; rw [(graphRaw R 2).labelEnd_apply_self]
            dsimp only [ppSrcVec, eVec, P1Label.deg, P1Label.tgt, ↓reduceDIte, graphRaw, graphAct00, mkLM,
              LinearMap.coe_mk, AddHom.coe_mk]
            rw [singleV_apply_self]
            fin_cases m <;> (try rw [singleV_apply_self]) <;>
              (refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0); fin_cases r; simp [kronPairVec, r1Dim0_3, leftSumPair, finSplitEquiv, singleV, Pi.single_apply])
          · rw [(graphRaw R 2).labelEnd_apply_ne hw]; split_ifs
            · exact (singleV_apply_ne R _ hw _).symm
            · rfl
        rw [hact]; split_ifs with hm
        · subst hm; have ht : (graphRaw R 2).labelEnd .t (eVec R 2) = hVec R 2 := graphRaw_t_eVec R 2
          rw [ht, qTgtEval_aVal_q0, dif_tC rfl]
        · rw [map_zero, map_zero, qTgtEval_zero]
      rw [hterm1 0, hterm1 1, hterm1 2]; simp only [add_zero, qTgtEval_add, hterm0 0, hterm0 1, hterm0 2]
      simp only [↓reduceIte, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide, add_zero]
      dsimp only [q0, q0Reg3]; rw [if_tC hk1, Pi.single_apply]
      simp only [Fin.val_zero, Fin.val_mk, true_and, show (0 : ℕ) ≠ 1 by decide, false_and, or_false]
      by_cases hd : d = k
      · subst hd; rw [if_tC hk1, if_tC rfl]
      · have hd1 : d.1 ≠ 1 := fun h ↦ hd (Fin.ext (by omega))
        rw [if_fC (by simp [hd1]), if_fC hd, neg_zero]
    · -- i = mi + 3: `diagInjProj` on `rel2SP`
      have hrel2S : ∀ (u : Fin (mi + 1)) (v : Fin (j + 4)),
          ((gCorePComplex R (mi + 3) j).d 1 cpQ).2.1.1.2 ⟨by dsimp [KronKind.pPrimeKind, KronKind.deg]⟩ u v =
            -(if h : u.1 = 0 ∧ v.1 < j + 3 then q0.1 ⟨rfl⟩ 0 ⟨v.1, h.2⟩ else 0) -
            (if u.1 < mi ∧ mi + 2 - u.1 = mi + 3 + j + 2 - k.1 ∧ v.1 = j + 3 then 1 else 0) := fun u v ↦ by
        rw [gCorePComplex_d_eq, gBlocks_d_rel2SP R bQ _ u v, p1AVal_d_pA R fQ .rel2S rfl (ppTgtVec_mem R (mi + 3) u), hVQ]
        simp only [LinearMap.zero_apply, map_zero, sub_self, zero_add, gradedSign_smul_eq,
          show (KronKind.pPrimeKind (mi + 3)).deg = 1 from rfl, Int.negOnePow_one,
          Units.neg_smul, one_smul, neg_neg]
        dsimp only [p1LabelBoundary]
        rw [p1AVal_sub_path, p1AVal_sub_path, p1AVal_sub_path, p1AVal_gBlocks_tele4_cV_zero, sub_zero,
          p1AVal_add_path]
        have hr2_xQ : p1AVal fQ (yR R * ar2 R * xQ R) (ppTgtVec R (mi + 3) u) = 0 := by
          rw [p1AVal_mul_left_zero R fQ _ _ (fun y ↦ p1AVal_mul_zero_both R fQ _ _ (hAneQ (.kron 1 false) rfl (by intro _ h; cases h) (by intro _ h; cases h)) (hAneQ .rel2 rfl (by intro _ h; cases h) (by intro _ h; cases h)) y)]
          have hxQ0 : ∀ y, p1AVal fQ (xQ R) y = 0 := fun y ↦ by
            funext w; by_cases hw : w = 7
            · subst hw; refine Prod.ext (funext fun t ↦ ?_) (funext fun r ↦ r.elim0)
              have hy6 : (graphRaw R (mi + 3)).projV 6 y = ∑ a : Fin (mi + 6), (qTgtEval R (mi + 3) y a) • qTgtVec R (mi + 3) a := by
                funext w'; by_cases hw' : w' = 6
                · subst hw'; rw [(graphRaw R (mi + 3)).projV_apply_self, Finset.sum_apply]
                  refine Prod.ext (funext fun t' ↦ ?_) (funext fun r ↦ r.elim0)
                  rw [Prod.fst_sum, Finset.sum_apply]; simp only [Pi.smul_apply, Prod.smul_fst, qTgtVec, qTgtEval]
                  rw [Finset.sum_congr rfl fun c _ ↦ by rw [singleV_apply_self R _ 6]]; simp [Pi.single_apply]
                · rw [(graphRaw R (mi + 3)).projV_apply_ne hw', Finset.sum_apply]
                  exact (Finset.sum_eq_zero fun a _ ↦ by rw [Pi.smul_apply, qTgtVec, singleV_apply_ne R _ hw', smul_zero]).symm
              have heq : pA R (withPin := false) (.kron 2 true) rfl =
                  vertexIdempotent R (P1V.of false 6) * pA R (withPin := false) (.kron 2 true) rfl :=
                (vertexIdempotent_mul_ofArrow_self (k := R) (mkA (withPin := false) (.kron 2 true) rfl)).symm
              change qSrcEval R j (p1AVal fQ (pA R (.kron 2 true) rfl) y) t = 0
              rw [heq, p1AVal_mul_path, p1AVal_vertex, map_zero, add_zero,
                (graphRaw R (mi + 3)).action_vertexIdempotent]; rw [show (P1V.of false 6).toFin = 6 from rfl, hy6, map_sum, qSrcEval_sum]
              exact Finset.sum_eq_zero fun a _ ↦ by rw [map_smul, qSrcEval_smul, hk2_eval true a t]; simp
            · exact p1AVal_gBlocksToP1Var_ne_src R bQ (.kron 2 true) rfl rfl y hw
          exact hxQ0 _
        have hr2_yQ : qSrcEval R j (p1AVal fQ (xR R * ar2 R * yQ R) (ppTgtVec R (mi + 3) u)) v =
            if u.1 < mi ∧ mi + 2 - u.1 = mi + 3 + j + 2 - k.1 ∧ v.1 = j + 3 then 1 else 0 := by
          rw [p1AVal_mul_left_zero R fQ _ _ (fun y ↦ p1AVal_mul_zero_both R fQ _ _ (hAneQ (.kron 1 true) rfl (by intro _ h; cases h) (by intro _ h; cases h)) (hAneQ .rel2 rfl (by intro _ h; cases h) (by intro _ h; cases h)) y),
            act_mulC, act_pAC, act_pAC, (labelEnd_kron1_ppTgt R (mi + 3) u).1]
          dsimp only
          by_cases hu : u.1 < mi
          · rw [dif_tC hu]
            have har2 : (graphRaw R (mi + 3)).labelEnd .rel2 (ppSrcVec R (mi + 3) ⟨u.1, hu⟩) =
                qTgtVec R (mi + 3) ⟨mi + 2 - u.1, by omega⟩ := by
              funext w; by_cases hw : w = 6
              · subst hw; rw [(graphRaw R (mi + 3)).labelEnd_apply_self]
                dsimp only [ppSrcVec, qTgtVec, P1Label.deg, P1Label.tgt, show (-1 : ℤ) ≠ 0 by decide, ↓reduceDIte,
                  graphRaw, graphAct10, mkLM, LinearMap.coe_mk, AddHom.coe_mk]
                rw [dif_fC (by decide : ¬ ((-1 : ℤ) = 0)), dif_tC rfl, singleV_apply_self, singleV_apply_self]
                refine Prod.ext (funext fun t ↦ ?_) (funext fun r ↦ r.elim0)
                dsimp only; simp only [Pi.single_apply]
                by_cases ht : t = ⟨mi + 2 - u.1, by show mi + 2 - u.1 < mi + 6; omega⟩
                · subst ht; rw [dif_tC (by simp; omega), if_tC rfl]
                  simp [leftSumPair, kronPairVec, KronKind.pPrimeKind, Pi.single_apply, Fin.ext_iff,
                    show mi + 2 - (mi + 2 - u.1) = u.1 by omega]
                · rw [if_fC ht]; by_cases hrg : 3 ≤ t.1 ∧ t.1 ≤ mi + 2
                  · rw [dif_tC hrg]
                    simp [leftSumPair, kronPairVec, KronKind.pPrimeKind, Pi.single_apply, Fin.ext_iff,
                      show mi + 2 - t.1 ≠ u.1 by intro hc; exact ht (Fin.ext (by dsimp; omega))]
                  · rw [dif_fC hrg]
              · rw [(graphRaw R (mi + 3)).labelEnd_apply_ne hw, qTgtVec, singleV_apply_ne R _ hw]
            rw [har2, hk2_eval false ⟨mi + 2 - u.1, by omega⟩ v]
            simp only [Bool.not_false, true_and, hu]
          · rw [dif_fC hu, map_zero, map_zero, qSrcEval_zero, if_fC (fun hc ↦ hu hc.1)]
        have haaR_eval : ∀ (m : Fin 4),
            (graphRaw R (mi + 3)).labelEnd (.abvR 0 m) (ppTgtVec R (mi + 3) u) =
              if m.1 = 0 ∧ u.1 = 0 then eVec R (mi + 3) else 0 := fun m ↦ by
          funext w; by_cases hw : w = 4
          · subst hw; rw [(graphRaw R (mi + 3)).labelEnd_apply_self]
            dsimp only [ppTgtVec, eVec, P1Label.deg, P1Label.tgt, show (-1 : ℤ) ≠ 0 by decide, ↓reduceDIte,
              graphRaw, graphAct10]
            by_cases hm : m.1 = 0
            · rw [if_tC hm]; dsimp only [mkLM, LinearMap.coe_mk, AddHom.coe_mk]; rw [singleV_apply_self]
              by_cases hu : u.1 = 0
              · have hu0 : u = 0 := Fin.ext hu; subst hu0; rw [if_tC ⟨hm, rfl⟩, singleV_apply_self]
                refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0); fin_cases r; simp [leftSumPair, kronPairVec, KronKind.pPrimeKind, Pi.single_apply]
              · rw [if_fC (fun hc ↦ hu hc.2)]
                have hne : (0 : Fin (mi + 1)) ≠ u := fun h ↦ hu (congrArg Fin.val h).symm
                refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0); fin_cases r; simp [leftSumPair, kronPairVec, KronKind.pPrimeKind, Pi.single_apply, hne]
            · rw [if_fC hm, if_fC (fun hc ↦ hm hc.1)]; rfl
          · rw [(graphRaw R (mi + 3)).labelEnd_apply_ne hw]; split_ifs
            · exact (singleV_apply_ne R _ hw _).symm
            · rfl
        have htele0 : qSrcEval R j (p1AVal fQ (tele3 R (aa R) (aaR R) (at_ R) (aq0 R) (aq0R R)) (ppTgtVec R (mi + 3) u)) v =
            if h : u.1 = 0 ∧ v.1 < j + 3 then q0.1 ⟨rfl⟩ 0 ⟨v.1, h.2⟩ else 0 := by
          dsimp only [tele3]
          have hM4qR : ∀ (m : Fin 3) (r' : Fin 2),
              p1AVal fQ (xR R * aa R m * at_ R * aq0R R r') (ppTgtVec R (mi + 3) u) = 0 := fun m r' ↦
            p1AVal_mul_zero_both R fQ _ _ (fun y ↦ p1AVal_mul_zero_both R fQ _ _
              (fun z ↦ p1AVal_mul_zero_both R fQ _ _ (hAneQ (.kron 1 true) rfl (by intro _ h; cases h) (by intro _ h; cases h)) (hAneQ (.abv 0 m) rfl (by intro _ h; cases h) (by intro _ h; cases h)) z)
              (hAneQ .t rfl (by intro _ h; cases h) (by intro _ h; cases h)) y) (hAneQ (.qR 0 r') rfl (by intro _ h; cases h) (by intro _ h; cases h)) _
          have htk : ∀ (m : Fin 4) (r' : Fin 3) (isX : Bool),
              qSrcEval R j (p1AVal fQ (aaR R m * at_ R * aq0 R r' * pA R (.kron 2 isX) rfl) (ppTgtVec R (mi + 3) u)) v =
                if m.1 = 0 ∧ u.1 = 0 then
                  qSrcEval R j ((graphRaw R j).labelEnd (.kron 2 isX) (p1AVal fQ (aq0 R r') (hVec R (mi + 3)))) v +
                  qSrcEval R j (p1AVal fQ (pA R (.kron 2 isX) rfl) ((graphRaw R (mi + 3)).labelEnd (.q 0 r') (hVec R (mi + 3)))) v
                else 0 := fun m r' isX ↦ by
            rw [p1AVal_mul_path, qSrcEval_add,
              p1AVal_mul_left_zero R fQ _ _ (fun y ↦ p1AVal_mul_zero_both R fQ _ _ (hAneQ (.abvR 0 m) rfl (by intro _ h; cases h) (by intro _ h; cases h)) (hAneQ .t rfl (by intro _ h; cases h) (by intro _ h; cases h)) y),
              act_mulC, act_mulC, act_pAC, act_pAC, act_pAC, act_pAC, haaR_eval m]
            split_ifs
            · have ht : (graphRaw R (mi + 3)).labelEnd .t (eVec R (mi + 3)) = hVec R (mi + 3) := graphRaw_t_eVec R (mi + 3)
              rw [ht, add_comm]
            · rw [map_zero, map_zero, map_zero, map_zero, map_zero, qSrcEval_zero, add_zero]
          simp only [p1AVal_sub_path, p1AVal_add_path, qSrcEval_sub, qSrcEval_add, xQ, yQ,
            hM4qR, qSrcEval_zero, htk, Fin.val_zero, Fin.val_one, Fin.val_two,
            show (3 : Fin 4).1 = 3 from rfl, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
            show (3 : ℕ) ≠ 0 by decide, false_and, ↓reduceIte, true_and, sub_zero, add_zero]
          by_cases hu : u.1 = 0
          · rw [if_tC hu, labelEnd_q0_hVec, map_neg, qSrcEval_neg, hk2_eval true]
            simp only [Bool.not_true, Bool.false_eq_true, false_and, ↓reduceIte, neg_zero, add_zero]
            rw [(qSrcEval_labelEnd_kron2 R j _ v).1]
            dsimp only [polyMulX, mkLM, LinearMap.coe_mk, AddHom.coe_mk]
            by_cases hv : v.1 < j + 3
            · rw [dif_tC hv, dif_tC ⟨hu, hv⟩, qTgtEval_aVal_q0, dif_tC rfl]
            · rw [dif_fC hv, dif_fC (fun hc ↦ hv hc.2)]
          · rw [if_fC hu, dif_fC (fun hc ↦ hu hc.1)]
        have htele1 : qSrcEval R j (p1AVal fQ (tele3 R (ab R) (abR R) (at_ R) (aq1 R) (aq1R R)) (ppTgtVec R (mi + 3) u)) v = 0 := by
          dsimp only [tele3]
          have hM4qR : ∀ (m : Fin 3) (r' : Fin 2),
              p1AVal fQ (xR R * ab R m * at_ R * aq1R R r') (ppTgtVec R (mi + 3) u) = 0 := fun m r' ↦
            p1AVal_mul_zero_both R fQ _ _ (fun y ↦ p1AVal_mul_zero_both R fQ _ _
              (fun z ↦ p1AVal_mul_zero_both R fQ _ _ (hAneQ (.kron 1 true) rfl (by intro _ h; cases h) (by intro _ h; cases h)) (hAneQ (.abv 1 m) rfl (by intro _ h; cases h) (by intro _ h; cases h)) z)
              (hAneQ .t rfl (by intro _ h; cases h) (by intro _ h; cases h)) y) (hAneQ (.qR 1 r') rfl (by intro _ h; cases h) (by intro _ h; cases h)) _
          have htk : ∀ (m : Fin 4) (r' : Fin 3) (isX : Bool),
              qSrcEval R j (p1AVal fQ (abR R m * at_ R * aq1 R r' * pA R (.kron 2 isX) rfl) (ppTgtVec R (mi + 3) u)) v = 0 := fun m r' isX ↦ by
            rw [p1AVal_mul_left_zero R fQ _ _ (fun y ↦ p1AVal_mul_zero_both R fQ _ _
              (fun z ↦ p1AVal_mul_zero_both R fQ _ _ (hAneQ (.abvR 1 m) rfl (by intro _ h; cases h) (by intro _ h; cases h)) (hAneQ .t rfl (by intro _ h; cases h) (by intro _ h; cases h)) z)
              (hAneQ (.q 1 r') rfl (by intro _ h; cases h) (by intro _ h; cases h)) y),
              act_mulC, act_mulC, act_pAC, act_pAC, act_pAC, (graphRaw_ab_on_vecs R (mi + 3)).2.2.2.2.2 mi m u]
            split_ifs
            · have ht : (graphRaw R (mi + 3)).labelEnd .t (eVec R (mi + 3)) = hVec R (mi + 3) := graphRaw_t_eVec R (mi + 3)
              rw [map_neg, ht, map_neg, labelEnd_q1_hVec, map_neg, qSrcEval_neg, hk2_eval isX]
              dsimp only; split_ifs with hc
              · exfalso; have := r'.2; omega
              · exact neg_zero
            · rw [map_zero, map_zero, map_zero, qSrcEval_zero]
          simp only [p1AVal_sub_path, p1AVal_add_path, qSrcEval_sub, qSrcEval_add, xQ, yQ, hM4qR, qSrcEval_zero, htk]; ring
        rw [hr2_xQ, qSrcEval_sub, qSrcEval_sub, qSrcEval_add, qSrcEval_zero, hr2_yQ, htele0, htele1]; ring
      change (∑ u : Fin (mi + 1), if h : u.1 ≤ d.1 ∧ d.1 - u.1 ≤ j + 3 then
          ((gCorePComplex R (mi + 3) j).d 1 cpQ).2.1.1.2 ⟨by dsimp [KronKind.pPrimeKind, KronKind.deg]⟩ u
            ⟨d.1 - u.1, by show d.1 - u.1 < j + 4; omega⟩
        else 0) = -(Pi.single (M := fun _ ↦ R) k 1 d)
      simp_rw [hrel2S]
      by_cases hk1 : k.1 = j + 1 ∨ k.1 = j + 2
      · have hq_zero : ∀ (u : Fin (mi + 1)),
            (if u.1 < mi ∧ mi + 2 - u.1 = mi + 3 + j + 2 - k.1 ∧ d.1 - u.1 = j + 3 then (1 : R) else 0) = 0 :=
          fun u ↦ if_fC (by omega)
        simp_rw [hq_zero, sub_zero]
        rw [Finset.sum_eq_single 0]
        · dsimp only [q0, q0Reg3]; rw [Pi.single_apply]
          simp only [Fin.val_zero, Nat.sub_zero, Nat.zero_le, true_and]
          by_cases hd : d = k
          · subst hd; rw [dif_tC (by omega), dif_tC (by omega), if_tC rfl]
            rcases hk1 with h1 | h2
            · rw [if_tC h1, if_tC (Or.inl (by omega))]
            · rw [if_fC (by omega), if_tC h2, if_tC (by omega)]
          · rw [if_fC hd, neg_zero]
            simp only [Fin.val_zero, Fin.val_mk, true_and, show (0 : ℕ) ≠ 1 by decide, false_and, or_false]
            split_ifs <;> first | exact absurd (Fin.ext (by omega)) hd | simp
        · intro u _ hu; split_ifs with h1 h2
          · exact absurd (Fin.ext h2.1) hu
          · exact neg_zero
          · rfl
        · intro ha; exact absurd (Finset.mem_univ 0) ha
      · have hq0_z : ∀ (u : Fin (mi + 1)),
            (if h1 : u.1 = 0 ∧ d.1 - u.1 < j + 3 then q0.1 ⟨rfl⟩ 0 ⟨d.1 - u.1, h1.2⟩ else 0) = 0 := fun u ↦ by
          split_ifs; · dsimp only [q0, q0Reg3]; rw [if_fC (by omega), if_fC (by omega)]
          · rfl
        simp_rw [hq0_z, neg_zero, zero_sub]
        let u0 : Fin (mi + 1) := ⟨k.1 - (j + 3), by omega⟩
        rw [Finset.sum_eq_single u0]
        · rw [Pi.single_apply]; by_cases hd : d = k
          · subst hd; rw [dif_tC (by dsimp [u0]; omega), if_tC (by dsimp [u0]; omega), if_tC rfl]
          · rw [if_fC hd, neg_zero]; split_ifs <;> first | exact absurd (Fin.ext (by dsimp [u0] at *; omega)) hd | simp
        · intro u _ hu; split_ifs with h1 h2
          · exact absurd (Fin.ext (by dsimp [u0]; omega)) hu
          · exact neg_zero
          · rfl
        · intro ha; exact absurd (Finset.mem_univ u0) ha
  -- 5. Build the full `gCorePComplex` cocycle via `exists_gCoreP_cocycle_of_zero_rPP`!
  have hrel2_p : (gRel2PSDR R i j).p (1 + 1)
      ((splitGRel2A R i j).δ 1 ((gAPBPSDR R i j).i 1 (fun _ ↦ (0, B)), 0) +
       ((splitGFinal R i j).δ 1 (qB, 0)).1) ⟨rfl⟩ = 0 := by
    exact (congrFun (map_add ((gRel2PSDR R i j).p (1 + 1)) _ _) ⟨rfl⟩).trans
      (by change (gRel2PSDR R i j).p (1 + 1) _ ⟨rfl⟩ + (gRel2PSDR R i j).p (1 + 1) _ ⟨rfl⟩ = 0
          rw [gRel2P_twist_AB_eq, hab_poly, hrel2_qB, add_neg_cancel])
  obtain ⟨rel2P, hd, htw⟩ := exists_gCoreP_cocycle_of_zero_rPP R i j 0 B qB hqB_d hrel2_p
  rw [twist_F_C_of_gCoreP_cocycle R i j (Pi.single k 1)
    (0, ((rel2P, ((gAPBPSDR R i j).i 1 (fun _ ↦ (0, B)), 0)), (qB, 0))) hd hp, htw]
  -- 6. Split `gCorePTwist (0, (0, (qB, 0)))` into `q0` (= 0!) + `Q` (= -z^{i + k}!)
  have hqB_split : ((0, (0, (qB, 0))) : GCorePX R i j 1) =
      (0, (0, (((q0, 0), 0), 0))) + (0, (0, ((0, Q), 0))) :=
    Prod.ext (by simp) (Prod.ext (by simp) (Prod.ext (Prod.ext (by simp [qB]) (by simp [qB])) (by simp)))
  have htw_q0_zero : gCorePTwist R i j (0, (0, (((q0, 0), 0), 0))) = 0 := by
    funext d; rw [gCorePTwist_pure_q0]
    rcases i with _ | _ | _ | mi
    · omega
    · omega
    · dsimp only [q0, q0Reg3]; simp only [Fin.val_two, Fin.val_mk, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, false_and, or_self, ↓reduceIte, dite_eq_ite, ite_self, neg_zero, Pi.zero_apply]
    · dsimp only [q0, q0Reg3]; simp only [Fin.val_two, Fin.val_mk, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, false_and, or_self, ↓reduceIte, dite_eq_ite, ite_self, neg_zero, add_zero, Pi.zero_apply]
  have htw_Q : ∀ d : Fin (2 * (i + j) + 1),
      gCorePTwist R i j (0, (0, ((0, Q), 0))) d = -(if d.1 = i + k.1 then 1 else 0) := fun d ↦ by
    let cpQ : GCorePX R i j 1 := (0, (0, ((0, Q), 0)))
    let bQ : GBlocksX R i j 1 := ((0, 0), (0, cpQ))
    let fQ : P1Var0 R i j 1 := gBlocksToP1Var R i j 1 bQ
    have hVQ : p1VVal fQ = 0 := p1VVal_gCoreP_zero R cpQ rfl rfl hQ.1 rfl
    have hAneQ : ∀ (l : P1Label) (hl0 : l.isPin = false), (∀ isX, l ≠ .kron 2 isX) →
        ∀ x, p1AVal fQ (pA R (withPin := false) l hl0) x = 0 := fun l hl0 hk2 x ↦
      p1AVal_gCoreP_zero_of_label R cpQ l hl0
        ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun isX h ↦ absurd h (hk2 isX), fun _ ↦ rfl,
         fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
         fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl⟩ x
    have hk2_eval : ∀ (isX : Bool) (u : Fin (i + 3)) (v : Fin (j + 4)),
        qSrcEval R j (p1AVal fQ (pA R (.kron 2 isX) rfl) (qTgtVec R i u)) v =
          if !isX ∧ u.1 = i + j + 2 - k.1 ∧ v.1 = j + 3 then 1 else 0 := fun isX u v ↦ by
      rw [qSrcEval_aVal_kron2, dif_tC (by dsimp [KronKind.deg])]
      cases isX
      · simp only [Bool.not_false, true_and, Bool.false_eq_true, ↓reduceIte]; exact hQ.2.2 u v
      · simp only [Bool.not_true, false_and, ↓reduceIte]; rw [hQ.2.1]; rfl
    have hxQ_0 : ∀ y, p1AVal fQ (xQ R) y = 0 := fun y ↦ by
      funext w; by_cases hw : w = 7
      · subst hw; refine Prod.ext (funext fun t ↦ ?_) (funext fun r ↦ r.elim0)
        have hy6 : (graphRaw R i).projV 6 y = ∑ a : Fin (i + 3), (qTgtEval R i y a) • qTgtVec R i a := by
          funext w'; by_cases hw' : w' = 6
          · subst hw'; rw [(graphRaw R i).projV_apply_self, Finset.sum_apply]
            refine Prod.ext (funext fun t' ↦ ?_) (funext fun r ↦ r.elim0)
            rw [Prod.fst_sum, Finset.sum_apply]; simp only [Pi.smul_apply, Prod.smul_fst, qTgtVec, qTgtEval]
            rw [Finset.sum_congr rfl fun c _ ↦ by rw [singleV_apply_self R _ 6]]; simp [Pi.single_apply]
          · rw [(graphRaw R i).projV_apply_ne hw', Finset.sum_apply]
            exact (Finset.sum_eq_zero fun a _ ↦ by rw [Pi.smul_apply, qTgtVec, singleV_apply_ne R _ hw', smul_zero]).symm
        have heq : pA R (withPin := false) (.kron 2 true) rfl =
            vertexIdempotent R (P1V.of false 6) * pA R (withPin := false) (.kron 2 true) rfl :=
          (vertexIdempotent_mul_ofArrow_self (k := R) (mkA (withPin := false) (.kron 2 true) rfl)).symm
        change qSrcEval R j (p1AVal fQ (pA R (.kron 2 true) rfl) y) t = 0
        rw [heq, p1AVal_mul_path, p1AVal_vertex, map_zero, add_zero,
          (graphRaw R i).action_vertexIdempotent]; rw [show (P1V.of false 6).toFin = 6 from rfl, hy6, map_sum, qSrcEval_sum]
        exact Finset.sum_eq_zero fun a _ ↦ by rw [map_smul, qSrcEval_smul, hk2_eval true a t]; simp
      · exact p1AVal_gBlocksToP1Var_ne_src R bQ (.kron 2 true) rfl rfl y hw
    have hyQ_eval : ∀ (y : (graphRaw R i).Carrier) (v : Fin (j + 4)),
        (p1AVal fQ (yQ R) y 7).1 v =
          if v.1 = j + 3 then qTgtEval R i y ⟨i + j + 2 - k.1, by omega⟩ else 0 := fun y v ↦ by
      have hy6 : (graphRaw R i).projV 6 y = ∑ a : Fin (i + 3), (qTgtEval R i y a) • qTgtVec R i a := by
        funext w'; by_cases hw' : w' = 6
        · subst hw'; rw [(graphRaw R i).projV_apply_self, Finset.sum_apply]
          refine Prod.ext (funext fun t' ↦ ?_) (funext fun r ↦ r.elim0)
          rw [Prod.fst_sum, Finset.sum_apply]; simp only [Pi.smul_apply, Prod.smul_fst, qTgtVec, qTgtEval]
          rw [Finset.sum_congr rfl fun c _ ↦ by rw [singleV_apply_self R _ 6]]; simp [Pi.single_apply]
        · rw [(graphRaw R i).projV_apply_ne hw', Finset.sum_apply]
          exact (Finset.sum_eq_zero fun a _ ↦ by rw [Pi.smul_apply, qTgtVec, singleV_apply_ne R _ hw', smul_zero]).symm
      have heq : pA R (withPin := false) (.kron 2 false) rfl =
          vertexIdempotent R (P1V.of false 6) * pA R (withPin := false) (.kron 2 false) rfl :=
        (vertexIdempotent_mul_ofArrow_self (k := R) (mkA (withPin := false) (.kron 2 false) rfl)).symm
      change qSrcEval R j (p1AVal fQ (pA R (.kron 2 false) rfl) y) v = _
      rw [heq, p1AVal_mul_path, p1AVal_vertex, map_zero, add_zero,
        (graphRaw R i).action_vertexIdempotent]; rw [show (P1V.of false 6).toFin = 6 from rfl, hy6, map_sum, qSrcEval_sum]
      rw [Finset.sum_eq_single ⟨i + j + 2 - k.1, by omega⟩]
      · rw [map_smul, qSrcEval_smul, hk2_eval false]; simp
      · intro a _ ha; rw [map_smul, qSrcEval_smul, hk2_eval false]
        have hne : a.1 ≠ i + j + 2 - k.1 := fun h ↦ ha (Fin.ext h)
        simp [hne]
      · intro ha; exact absurd (Finset.mem_univ _) ha
    have ⟨_, hiota_all, hrel6S_0⟩ := p1AVal_d_rel6_rel6S_iota_zero R fQ hVQ
      (fun l hl0 hl ↦ hAneQ l hl0 (by rintro k' rfl; simp at hl))
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩
    have h7S : ∀ (isX : Bool) (r : Fin (m + 1)) (v : Fin (j + 4)),
        (p1AVal (p1VarD fQ) (pA R (.rel7S isX) rfl) (pSrcVec0 R (m + 2) r) 7).1 v =
          if v.1 = j + 3 then
            if isX then -(qTgtEval R (m + 2) (((graphRaw R (m + 2)).action false (xP R * ar7_1 R)).unop (pSrcVec0 R (m + 2) r)) ⟨m + 2 + j + 2 - k.1, by omega⟩)
            else qTgtEval R (m + 2) ((graphRaw R (m + 2)).labelEnd .rel7_0 (pSrcVec0 R (m + 2) r)) ⟨m + 2 + j + 2 - k.1, by omega⟩
          else 0 := fun isX r v ↦ by
      rw [p1AVal_d_pA R fQ (.rel7S isX) rfl (pSrcVec0_mem_deg1C R m r), hVQ]
      simp only [LinearMap.zero_apply, map_zero, sub_self, zero_add, gradedSign_smul_eq,
        Int.negOnePow_one, Units.neg_smul, one_smul, neg_neg]
      have hdot_0 : ∀ y, p1AVal fQ (dot3 R (ab R) (at_ R) (aq0 R)) y = 0 := fun y ↦
        p1AVal_dot3_zeroC R fQ (ab R) (at_ R) (aq0 R)
          (fun m' z ↦ hAneQ (.abv 1 m') rfl (by intro _ h; cases h) z) (hAneQ .t rfl (by intro _ h; cases h))
          (fun m' z ↦ hAneQ (.q 0 m') rfl (by intro _ h; cases h) z) y
      have hspb_0 : ∀ (p : pathAlgebra R (P1V false)), (p = spb0 R ∨ p = spb1 R ∨ p = spb2 R ∨ p = pb0 R ∨ p = pb1 R) →
          ∀ y, p1AVal fQ p y = 0 := by
        rintro p (rfl | rfl | rfl | rfl | rfl) y
        · dsimp only [spb0]; rw [p1AVal_add_path, p1AVal_mul_zero_both R fQ _ _ (hAneQ .h0 rfl (by intro _ h; cases h)) (hAneQ (.abv 1 0) rfl (by intro _ h; cases h)),
            p1AVal_mul_zero_both R fQ _ _ (fun z ↦ p1AVal_mul_zero_both R fQ _ _ (hAneQ (.kron 0 true) rfl (by intro _ h; cases h)) (hAneQ .h1 rfl (by intro _ h; cases h)) z) (hAneQ (.abvR 1 0) rfl (by intro _ h; cases h)), add_zero]
        · dsimp only [spb1]; rw [p1AVal_add_path, p1AVal_neg_path, p1AVal_mul_zero_both R fQ _ _ (hAneQ .h0 rfl (by intro _ h; cases h)) (hAneQ (.abv 1 1) rfl (by intro _ h; cases h)),
            p1AVal_mul_zero_both R fQ _ _ (fun z ↦ p1AVal_mul_zero_both R fQ _ _ (hAneQ (.kron 0 true) rfl (by intro _ h; cases h)) (hAneQ .h1 rfl (by intro _ h; cases h)) z) (hAneQ (.abvR 1 1) rfl (by intro _ h; cases h)), neg_zero, add_zero]
        · dsimp only [spb2]; rw [p1AVal_add_path, p1AVal_add_path, p1AVal_neg_path, p1AVal_mul_zero_both R fQ _ _ (hAneQ .h0 rfl (by intro _ h; cases h)) (hAneQ (.abv 1 2) rfl (by intro _ h; cases h)),
            p1AVal_mul_zero_both R fQ _ _ (fun z ↦ p1AVal_mul_zero_both R fQ _ _ (hAneQ (.kron 0 true) rfl (by intro _ h; cases h)) (hAneQ .h1 rfl (by intro _ h; cases h)) z) (hAneQ (.abvR 1 2) rfl (by intro _ h; cases h)),
            p1AVal_mul_zero_both R fQ _ _ (fun z ↦ p1AVal_mul_zero_both R fQ _ _ (hAneQ (.kron 0 false) rfl (by intro _ h; cases h)) (hAneQ .h1 rfl (by intro _ h; cases h)) z) (hAneQ (.abvR 1 3) rfl (by intro _ h; cases h)), neg_zero, add_zero, add_zero]
        · exact p1AVal_mul_zero_both R fQ _ _ (fun z ↦ p1AVal_mul_zero_both R fQ _ _ (hAneQ .h1 rfl (by intro _ h; cases h)) (hAneQ (.kron 1 true) rfl (by intro _ h; cases h)) z) (hAneQ (.abv 1 0) rfl (by intro _ h; cases h)) y
        · exact p1AVal_mul_zero_both R fQ _ _ (fun z ↦ p1AVal_mul_zero_both R fQ _ _ (hAneQ .h1 rfl (by intro _ h; cases h)) (hAneQ (.kron 1 true) rfl (by intro _ h; cases h)) z) (hAneQ (.abv 1 1) rfl (by intro _ h; cases h)) y
      -- Note: every `yQ` term preceded by `q0 2` (hits `m + 4`) or `q1 m'` (hits `m' < 3`) vanishes at `u0 = m + 2 + j + 2 - k` because `3 ≤ u0 ≤ m + 3`!
      have htele_0 : ∀ (y : (graphRaw R (m + 2)).Carrier),
          (p1AVal fQ (tele3 R (ab R) (abR R) (at_ R) (aq0 R) (aq0R R)) y 7).1 v = 0 := fun y ↦ by
        dsimp only [tele3]
        have hM4x : ∀ (a : Fin 4) (b : Fin 3), p1AVal fQ (abR R a * at_ R * aq0 R b * xQ R) y = 0 := fun a b ↦
          p1AVal_mul_zero_both R fQ _ _ (fun z ↦ p1AVal_mul_zero_both R fQ _ _ (fun w ↦ p1AVal_mul_zero_both R fQ _ _
            (hAneQ (.abvR 1 a) rfl (by intro _ h; cases h)) (hAneQ .t rfl (by intro _ h; cases h)) w) (hAneQ (.q 0 b) rfl (by intro _ h; cases h)) z) hxQ_0 y
        have hM4qR : ∀ (a : Fin 3) (b : Fin 2), p1AVal fQ (xR R * ab R a * at_ R * aq0R R b) y = 0 := fun a b ↦
          p1AVal_mul_zero_both R fQ _ _ (fun z ↦ p1AVal_mul_zero_both R fQ _ _ (fun w ↦ p1AVal_mul_zero_both R fQ _ _
            (hAneQ (.kron 1 true) rfl (by intro _ h; cases h)) (hAneQ (.abv 1 a) rfl (by intro _ h; cases h)) w) (hAneQ .t rfl (by intro _ h; cases h)) z) (hAneQ (.qR 0 b) rfl (by intro _ h; cases h)) y
        have hyq02 : (p1AVal fQ (abR R 3 * at_ R * aq0 R 2 * yQ R) y 7).1 v = 0 := by
          rw [p1AVal_mul_left_zero R fQ _ _ (fun z ↦ p1AVal_mul_zero_both R fQ _ _ (fun w ↦ p1AVal_mul_zero_both R fQ _ _
            (hAneQ (.abvR 1 3) rfl (by intro _ h; cases h)) (hAneQ .t rfl (by intro _ h; cases h)) w) (hAneQ (.q 0 2) rfl (by intro _ h; cases h)) z),
            hyQ_eval, act_mulC, act_pAC, qTgtEval_labelEnd_q0]
          have hne : m + 2 + j + 2 - k.1 ≠ m + 2 + 2 := by omega
          simp [hne]
        simp only [p1AVal_sub_path, p1AVal_add_path, hM4x, hM4qR, add_zero, sub_zero, zero_sub,
          Pi.neg_apply, Prod.fst_neg, hyq02, neg_zero]
      have hq1_yQ_0 : ∀ (p : pathAlgebra R (P1V false)) (hp : ∀ z, p1AVal fQ p z = 0) (m' : Fin 3),
          (p1AVal fQ (p * ag R * aq1 R m' * yQ R) (pSrcVec0 R (m + 2) r) 7).1 v = 0 := fun p hp m' ↦ by
        rw [p1AVal_mul_left_zero R fQ _ _ (fun z ↦ p1AVal_mul_zero_both R fQ _ _ (fun w ↦ p1AVal_mul_zero_both R fQ _ _
          hp (hAneQ .g rfl (by intro _ h; cases h)) w) (hAneQ (.q 1 m') rfl (by intro _ h; cases h)) z),
          hyQ_eval, act_mulC, act_pAC, qTgtEval_labelEnd_q1]
        have hne : m + 2 + j + 2 - k.1 ≠ m'.1 := by have := m'.2; omega
        simp [hne]
      have hM4 : ∀ (a b c d : pathAlgebra R (P1V false)),
          (∀ y, p1AVal fQ a y = 0) → (∀ y, p1AVal fQ b y = 0) →
          (∀ y, p1AVal fQ c y = 0) → (∀ y, p1AVal fQ d y = 0) →
          p1AVal fQ (a * b * c * d) (pSrcVec0 R (m + 2) r) = 0 := fun a b c d ha hb hc hd ↦
        p1AVal_mul_zero_both R fQ _ d (fun y ↦ p1AVal_mul_zero_both R fQ _ c (fun z ↦ p1AVal_mul_zero_both R fQ a b ha hb z) hc y) hd _
      cases isX
      · dsimp only [p1LabelBoundary]
        have h00 : (p1AVal fQ (aiota00 R * tele3 R (ab R) (abR R) (at_ R) (aq0 R) (aq0R R)) (pSrcVec0 R (m + 2) r) 7).1 v = 0 := by
          rw [p1AVal_mul_left_zero R fQ _ _ (hAneQ .iota00 rfl (by intro _ h; cases h))]; exact htele_0 _
        simp only [p1AVal_sub_path, p1AVal_add_path, p1AVal_neg_path,
          p1AVal_mul_zero_both R fQ _ _ (fun y ↦ p1AVal_mul_zero_both R fQ _ _ (hAneQ (.kron 0 false) rfl (by intro _ h; cases h)) (hAneQ .rel7_1 rfl (by intro _ h; cases h)) y) hxQ_0,
          p1AVal_mul_zero_both R fQ _ _ (fun y ↦ p1AVal_mul_zero_both R fQ _ _ (hAneQ .iotaRY rfl (by intro _ h; cases h)) hdot_0 y) hxQ_0,
          hM4 (yP R) (pb1 R) (ag R) (aq1R R 1) (hAneQ (.kron 0 false) rfl (by intro _ h; cases h)) (hspb_0 _ (by simp)) (hAneQ .g rfl (by intro _ h; cases h)) (hAneQ (.qR 1 1) rfl (by intro _ h; cases h)),
          hM4 (spb0 R) (ag R) (aq1 R 0) (xQ R) (hspb_0 _ (by simp)) (hAneQ .g rfl (by intro _ h; cases h)) (hAneQ (.q 1 0) rfl (by intro _ h; cases h)) hxQ_0,
          hM4 (aNR R false) (ag R) (aq1 R 1) (xQ R) (hAneQ (.mnR 1 false) rfl (by intro _ h; cases h)) (hAneQ .g rfl (by intro _ h; cases h)) (hAneQ (.q 1 1) rfl (by intro _ h; cases h)) hxQ_0]
        simp only [Pi.sub_apply, Prod.fst_sub, Pi.add_apply, Prod.fst_add, Pi.neg_apply, Prod.fst_neg,
          Pi.zero_apply, Prod.fst_zero, h00, hq1_yQ_0 (spb1 R) (hspb_0 _ (by simp)) 1,
          sub_zero, add_zero, neg_zero, zero_add, Bool.false_eq_true, ↓reduceIte]
        rw [p1AVal_mul_left_zero R fQ _ _ (hAneQ .rel7_0 rfl (by intro _ h; cases h)), act_pAC, hyQ_eval]
      · dsimp only [p1LabelBoundary]
        have h01 : (p1AVal fQ (aiota01 R * tele3 R (ab R) (abR R) (at_ R) (aq0 R) (aq0R R)) (pSrcVec0 R (m + 2) r) 7).1 v = 0 := by
          rw [p1AVal_mul_left_zero R fQ _ _ (hAneQ .iota01 rfl (by intro _ h; cases h))]; exact htele_0 _
        have hRX : p1AVal fQ (aiotaRX R * dot3 R (ab R) (at_ R) (aq0 R) * yQ R) (pSrcVec0 R (m + 2) r) = 0 := by
          rw [p1AVal_mul_left_zero R fQ _ _ (fun y ↦ p1AVal_mul_zero_both R fQ _ _ (hAneQ .iotaRX rfl (by intro _ h; cases h)) hdot_0 y),
            act_mulC, act_pAC, (graphRaw_src0_ops R m r).2.2.1, map_zero, map_zero]
        simp only [p1AVal_sub_path, p1AVal_add_path, p1AVal_neg_path, hRX,
          p1AVal_mul_zero_both R fQ _ _ (hAneQ .rel7_0 rfl (by intro _ h; cases h)) hxQ_0,
          p1AVal_mul_zero_both R fQ _ _ (fun y ↦ p1AVal_mul_zero_both R fQ _ _ (hAneQ .iotaR0 rfl (by intro _ h; cases h)) hdot_0 y) hxQ_0,
          hM4 (xP R) (pb0 R) (ag R) (aq1R R 0) (hAneQ (.kron 0 true) rfl (by intro _ h; cases h)) (hspb_0 _ (by simp)) (hAneQ .g rfl (by intro _ h; cases h)) (hAneQ (.qR 1 0) rfl (by intro _ h; cases h))]
        simp only [Pi.sub_apply, Prod.fst_sub, Pi.add_apply, Prod.fst_add, Pi.neg_apply, Prod.fst_neg,
          Pi.zero_apply, Prod.fst_zero, h01,
          hq1_yQ_0 (aNR R true) (hAneQ (.mnR 1 true) rfl (by intro _ h; cases h)) 1,
          hq1_yQ_0 (spb2 R) (hspb_0 _ (by simp)) 2,
          sub_zero, zero_sub, add_zero, neg_zero, zero_add, ↓reduceIte]
        rw [p1AVal_mul_left_zero R fQ _ _ (fun y ↦ p1AVal_mul_zero_both R fQ _ _ (hAneQ (.kron 0 true) rfl (by intro _ h; cases h)) (hAneQ .rel7_1 rfl (by intro _ h; cases h)) y),
          hyQ_eval]; split_ifs <;> simp
    -- Evaluate `qTgtEval` on `rel7_0` and `xP * rel7_1`!
    have h70_eval : ∀ (r : Fin (m + 1)),
        qTgtEval R (m + 2) ((graphRaw R (m + 2)).labelEnd .rel7_0 (pSrcVec0 R (m + 2) r)) ⟨m + 2 + j + 2 - k.1, by omega⟩ =
          if (m + 2 + j + 2 - k.1) % 2 = 1 ∧ 2 * r.1 = m + 2 + k.1 - j - 3 then 1 else 0 := fun r ↦ by
      dsimp only [qTgtEval]; rw [(graphRaw R (m + 2)).labelEnd_apply_self]
      rcases m with _ | m'
      · fin_cases r
        dsimp only [pSrcVec0, P1Label.deg, P1Label.tgt, show (-1 : ℤ) ≠ 0 by decide, ↓reduceDIte,
          graphRaw, graphAct10, mkLM, LinearMap.coe_mk, AddHom.coe_mk]
        rw [singleV_apply_self]
        have hj0 : j = 0 := by omega
        have hk1 : k.1 = 1 := by omega
        subst hj0; simp [hk1]
      · dsimp only [pSrcVec0, P1Label.deg, P1Label.tgt, show (-1 : ℤ) ≠ 0 by decide, ↓reduceDIte,
          graphRaw, graphAct10, mkLM, LinearMap.coe_mk, AddHom.coe_mk]
        rw [dif_fC (by decide : ¬ ((-1 : ℤ) = 0)), dif_tC rfl, singleV_apply_self]; dsimp only
        by_cases hodd : (m' + 3 + j + 2 - k.1) % 2 = 1
        · rw [dif_tC (by omega : 3 ≤ m' + 3 + j + 2 - k.1 ∧ m' + 3 + j + 2 - k.1 ≤ m' + 5 ∧ (m' + 3 + j + 2 - k.1) % 2 = 1),
            Pi.single_apply]
          by_cases hr : 2 * r.1 = m' + 3 + k.1 - j - 3
          · rw [if_tC (Fin.ext (by dsimp only; omega)), if_tC ⟨hodd, hr⟩]
          · rw [if_fC (fun hc ↦ hr (by have := congrArg Fin.val hc; dsimp only at this; omega)), if_fC (fun hc ↦ hr hc.2)]
        · rw [dif_fC (by intro hc; exact hodd hc.2.2), if_fC (fun hc ↦ hodd hc.1)]
    have h71_eval : ∀ (r : Fin (m + 1)),
        qTgtEval R (m + 2) (((graphRaw R (m + 2)).action false (xP R * ar7_1 R)).unop (pSrcVec0 R (m + 2) r)) ⟨m + 2 + j + 2 - k.1, by omega⟩ =
          if (m + 2 + j + 2 - k.1) % 2 = 0 ∧ 2 * r.1 = m + 2 + k.1 - j - 4 then 1 else 0 := fun r ↦ by
      rw [act_mulC, act_pAC, act_pAC]; dsimp only [qTgtEval]
      rcases m with _ | m'
      · fin_cases r; rw [(graphRaw R 2).labelEnd_apply_self]
        have hj0 : j = 0 := by omega
        have hk1 : k.1 = 1 := by omega
        subst hj0; simp [P1Label.deg, graphRaw, graphAct10, hk1]
      · rw [(graphRaw R (m' + 3)).labelEnd_apply_self]
        dsimp only [P1Label.deg, P1Label.tgt, show (-1 : ℤ) ≠ 0 by decide, ↓reduceDIte,
          graphRaw, graphAct10, mkLM, LinearMap.coe_mk, AddHom.coe_mk]
        rw [(graphRaw R (m' + 3)).labelEnd_apply_self]
        dsimp only [pSrcVec0, P1Label.deg, P1Label.tgt, ↓reduceDIte, graphRaw, graphAct00, graphAct11,
          dualMulX, mkLM, LinearMap.coe_mk, AddHom.coe_mk]
        rw [dif_fC (by decide : ¬ ((-1 : ℤ) = 0)), dif_tC rfl, dif_tC rfl, singleV_apply_self]; dsimp only
        by_cases heven : (m' + 3 + j + 2 - k.1) % 2 = 0
        · rw [dif_tC (by omega : 4 ≤ m' + 3 + j + 2 - k.1 ∧ m' + 3 + j + 2 - k.1 ≤ m' + 5 ∧ (m' + 3 + j + 2 - k.1) % 2 = 0),
            Pi.single_apply]
          by_cases hr : 2 * r.1 = m' + 3 + k.1 - j - 4
          · rw [if_tC (Fin.ext (by simp; omega)), if_tC ⟨heven, hr⟩]
          · rw [if_fC (fun hc ↦ hr (by have := congrArg Fin.val hc; simp at this; omega)), if_fC (fun hc ↦ hr hc.2)]
        · rw [dif_fC (by intro hc; exact heven hc.2.2), if_fC (fun hc ↦ heven hc.1)]
    have hw0 : ∀ (t : Fin (2 * j + 5)) (r : Fin (m + 1)),
        (w0SDR R (m + 2) j).p 2 ((layerFSplitEquiv R (m + 2) j 2 ((splitRest R (m + 2) j).δ 1 (gCorePRest R (m + 2) j cpQ))).2.1) ⟨rfl⟩ t r =
          -(if t.1 = j + 3 ∧ (m + 2 + j + 2 - k.1) % 2 = 1 ∧ 2 * r.1 = m + 2 + k.1 - j - 3 then 1 else 0) -
          (if t.1 = j + 4 ∧ (m + 2 + j + 2 - k.1) % 2 = 0 ∧ 2 * r.1 = m + 2 + k.1 - j - 4 then 1 else 0) := fun t r ↦ by
      have hw_r := w0SDR_p_δ_succ2_of_zero R (gCorePRest R (m + 2) j cpQ) t r
        (fun k' x ↦ by rw [restToP1Var_gCorePRest]; exact hrel6S_0 k' x)
        (fun l hl0 hl x ↦ by rw [restToP1Var_gCorePRest]; exact hiota_all l hl0 (Or.inr hl) x)
      rw [hw_r]; simp only [restToP1Var_gCorePRest]
      have hF : (if h : t.1 < j + 4 then
          -((p1AVal (p1VarD fQ) (pA R (.rel7S false) rfl) (pSrcVec0 R (m + 2) r) 7).1 ⟨t.1, h⟩) else 0) =
          -(if t.1 = j + 3 ∧ (m + 2 + j + 2 - k.1) % 2 = 1 ∧ 2 * r.1 = m + 2 + k.1 - j - 3 then 1 else 0) := by
        by_cases h4 : t.1 < j + 4
        · rw [dif_tC h4, h7S false r ⟨t.1, h4⟩, h70_eval r]; simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases ht : t.1 = j + 3 <;> simp only [ht, ↓reduceIte, true_and, false_and]
        · rw [dif_fC h4, if_fC (by omega), neg_zero]
      have hT : (if h : 0 < t.1 ∧ t.1 - 1 < j + 4 then
          (p1AVal (p1VarD fQ) (pA R (.rel7S true) rfl) (pSrcVec0 R (m + 2) r) 7).1 ⟨t.1 - 1, h.2⟩ else 0) =
          -(if t.1 = j + 4 ∧ (m + 2 + j + 2 - k.1) % 2 = 0 ∧ 2 * r.1 = m + 2 + k.1 - j - 4 then 1 else 0) := by
        by_cases h4 : 0 < t.1 ∧ t.1 - 1 < j + 4
        · rw [dif_tC h4, h7S true r ⟨t.1 - 1, h4.2⟩, h71_eval r]; simp only [↓reduceIte, show t.1 - 1 = j + 3 ↔ t.1 = j + 4 by omega]
          by_cases ht : t.1 = j + 4 <;> simp only [ht, ↓reduceIte, true_and, false_and, neg_zero]
        · rw [dif_fC h4, if_fC (by omega), neg_zero]
      rw [hF, hT]; ring
    rw [gCorePTwist, fSDR_p_succ2 R m j]
    dsimp only [step2InjProj, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [Fin.val_cast]
    by_cases hodd : (m + 2 + j + 2 - k.1) % 2 = 1
    · let r0 : Fin (m + 1) := ⟨(m + 2 + k.1 - j - 3) / 2, by omega⟩
      rw [Finset.sum_eq_single r0]
      · by_cases hd : d.1 = m + 2 + k.1
        · rw [if_tC hd, dif_tC (by dsimp [r0]; omega), hw0]
          rw [if_tC (by dsimp [r0]; omega), if_fC (by omega)]; ring
        · rw [if_fC hd, neg_zero]
          by_cases hrg : 2 * r0.1 ≤ d.1 ∧ d.1 - 2 * r0.1 < 2 * j + 3 + 2
          · rw [dif_tC hrg, hw0, if_fC (by dsimp [r0]; omega), if_fC (by omega)]; ring
          · rw [dif_fC hrg]
      · intro r _ hr
        by_cases hrg : 2 * r.1 ≤ d.1 ∧ d.1 - 2 * r.1 < 2 * j + 3 + 2
        · rw [dif_tC hrg, hw0, if_fC (fun hc ↦ hr (Fin.ext (by dsimp [r0]; omega))), if_fC (by omega)]; ring
        · rw [dif_fC hrg]
      · intro ha; exact absurd (Finset.mem_univ r0) ha
    · have heven : (m + 2 + j + 2 - k.1) % 2 = 0 := by omega
      let r0 : Fin (m + 1) := ⟨(m + 2 + k.1 - j - 4) / 2, by omega⟩
      rw [Finset.sum_eq_single r0]
      · by_cases hd : d.1 = m + 2 + k.1
        · rw [if_tC hd, dif_tC (by dsimp [r0]; omega), hw0]
          rw [if_fC (by omega), if_tC (by dsimp [r0]; omega)]; ring
        · rw [if_fC hd, neg_zero]
          by_cases hrg : 2 * r0.1 ≤ d.1 ∧ d.1 - 2 * r0.1 < 2 * j + 3 + 2
          · rw [dif_tC hrg, hw0, if_fC (by omega), if_fC (by dsimp [r0]; omega)]; ring
          · rw [dif_fC hrg]
      · intro r _ hr
        by_cases hrg : 2 * r.1 ≤ d.1 ∧ d.1 - 2 * r.1 < 2 * j + 3 + 2
        · rw [dif_tC hrg, hw0, if_fC (by omega), if_fC (fun hc ↦ hr (Fin.ext (by dsimp [r0]; omega)))]; ring
        · rw [dif_fC hrg]
      · intro ha; exact absurd (Finset.mem_univ r0) ha
  rw [hqB_split, gCorePTwist_add, htw_q0_zero, zero_add]
  funext d
  change gCorePTwist R i j (gCoreP_bP R i j B) d + gCorePTwist R i j (0, (0, ((0, Q), 0))) d =
    smallD1 R i j (Pi.single k 1, 0, 0) d
  rw [twist_F_bP, htw_Q, smallD1_single_C]
  dsimp only [B]
  simp only [Pi.neg_apply, Pi.single_apply]
  have h1 : -(if h : d.1 < 2 * i + 1 ∧ d.1 % 2 = 0 then -(if (⟨d.1 / 2, by omega⟩ : Fin (i + 1)) = ⟨k.1, by omega⟩ then (1 : R) else 0) else 0) =
      if d.1 = 2 * k.1 then 1 else 0 := by
    by_cases hdk : d.1 = 2 * k.1
    · rw [dif_tC (by omega), if_tC (Fin.ext (by dsimp only; omega)), if_tC hdk, neg_neg]
    · rw [if_fC hdk]; split_ifs with hA hB
      · exact absurd (by have := congrArg Fin.val hB; dsimp only at this; omega) hdk
      · simp
      · simp
  have h2 : (if h : j ≤ d.1 ∧ d.1 - j < i + 1 then -(if (⟨d.1 - j, h.2⟩ : Fin (i + 1)) = ⟨k.1, by omega⟩ then (1 : R) else 0) else 0) =
      -(if d.1 = j + k.1 then 1 else 0) := by
    by_cases hdk : d.1 = j + k.1
    · rw [dif_tC (by omega), if_tC (Fin.ext (by dsimp only; omega)), if_tC hdk]
    · rw [if_fC hdk, neg_zero]; split_ifs with hA hB
      · exact absurd (by have := congrArg Fin.val hB; dsimp only at this; omega) hdk
      · simp
      · rfl
  rw [h1, h2]; ring

end PartC1

end IntegralARC.ProjectiveLine
