/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.SmallPolyComplex
public import IntegralARC.ProjectiveLine.GraphHomF
public import IntegralARC.ProjectiveLine.GraphHomN
public import IntegralARC.ProjectiveLine.GraphHomAB
public import IntegralARC.ProjectiveLine.GraphHomG

/-!
# Quotient SDR (`N ⊕ G ⊕ AB`), Cocycle Twist Theorem, and Sparse Cocycles (`GraphHomRest`)

Assembles Layers 1, 2, and 3 (`N`, `G`, `AB`) into the quotient complex `restComplex R i j`
of `p1VarComplex R i j` modulo Layer 0 (`fComplex R i j`), constructs the strong deformation
retract

  `restSDR R i j : SDR (restComplex R i j) (redRestComplex R i j)`

onto `redRestComplex R i j = twoTermComplex 0 (smallD0 R i j)`, proves the generic
**Cocycle Twist Theorem (`twist_eq_of_cocycle`)**, and constructs the three families of
explicit sparse degree-1 cocycles in `restComplex R i j` projecting onto `(0, 0, e)`,
`(0, λ, 0)`, and `(Pi.single k 1, 0, 0)`.
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra DifferentialGraded
open scoped BigOperators

section RestAssembly

variable (R : Type) [CommRing R]

private lemma dif_tR {α : Sort*} {p : Prop} [Decidable p] (h : p) {a : p → α} {b : ¬ p → α} :
    (if hp : p then a hp else b hp) = a h := by split_ifs; rfl

private lemma dif_fR {α : Sort*} {p : Prop} [Decidable p] (h : ¬ p) {a : p → α} {b : ¬ p → α} :
    (if hp : p then a hp else b hp) = b h := by split_ifs; rfl

/-! ## Section 1: Splitting `p1VarComplex = F ⊕ Rest` and building `restSDR` -/

/-- Carrier of Layers 1, 2, 3 (`N`, `G`, `AB`). -/
abbrev RestX (i j : ℕ) (s : ℤ) : Type :=
  (LayerNX R i j s × LayerGX R i j s) × LayerABX R i j s

/-- Reassociate `(((F × N) × G) × AB)` into `F × ((N × G) × AB)`. -/
def restReassocEquiv (i j : ℕ) (s : ℤ) :
    (((LayerFX R i j s × LayerNX R i j s) × LayerGX R i j s) × LayerABX R i j s) ≃ₗ[R]
      LayerFX R i j s × RestX R i j s where
  toFun x := (x.1.1.1, ((x.1.1.2, x.1.2), x.2))
  invFun y := (((y.1, y.2.1.1), y.2.1.2), y.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Degreewise linear equivalence `P1Var0 ≃ F × Rest`. -/
def restSplitEquiv (i j : ℕ) (s : ℤ) :
    P1Var0 R i j s ≃ₗ[R] LayerFX R i j s × RestX R i j s :=
  ((p1VarCoordEquiv R i j s).trans (fullCoordSplitEquiv R i j s)).trans (restReassocEquiv R i j s)

/-- Embed `RestX` into `P1Var0` (with `F = 0`). -/
def restToP1Var (i j : ℕ) (s : ℤ) (r : RestX R i j s) : P1Var0 R i j s :=
  (restSplitEquiv R i j s).symm (0, r)

lemma splitTwist_sub_zero {C : GradedComplex R}
    {AX BX : ℤ → Type} [∀ s, AddCommGroup (AX s)] [∀ s, Module R (AX s)]
    [∀ s, AddCommGroup (BX s)] [∀ s, Module R (BX s)]
    (sp : SDR.SplitTwist C AX BX) (s : ℤ) (a : AX s) :
    (sp.iso.e (s + 1) (C.d s ((sp.iso.e s).symm (a, 0)))).2 = 0 := by
  have hc := congrArg Prod.snd (sp.iso.comm s ((sp.iso.e s).symm (a, 0)))
  have h1 : (sp.iso.e s ((sp.iso.e s).symm (a, 0))).2 = 0 :=
    congrArg Prod.snd ((sp.iso.e s).apply_symm_apply (a, 0))
  exact hc.symm.trans (by change sp.dB s (sp.iso.e s ((sp.iso.e s).symm (a, 0))).2 = 0; rw [h1]; exact map_zero _)

/-- Split `p1VarComplex` into subcomplex `F` (`fComplex`) and quotient `Rest` (`restComplex`). -/
def splitRest (i j : ℕ) :
    SDR.SplitTwist (p1VarComplex R i j) (LayerFX R i j) (RestX R i j) :=
  SDR.splitTwist (p1VarComplex R i j) (LayerFX R i j) (RestX R i j)
    (restSplitEquiv R i j)
    (fun s a ↦ by
      have hAB := splitTwist_sub_zero R (splitAB R i j) s ((a, 0), 0)
      have hG := splitTwist_sub_zero R (splitG R i j) s (a, 0)
      have hN := splitTwist_sub_zero R (splitN R i j) s a
      exact Prod.ext (Prod.ext hN hG) hAB)

/-- Quotient complex `Rest = p1VarComplex / F` (`N ⊕ G ⊕ AB`). -/
abbrev restComplex (i j : ℕ) : GradedComplex R :=
  ⟨RestX R i j, (splitRest R i j).dB, (splitRest R i j).hdB⟩

/-- Subcomplex `F` of `splitRest` is literally `fComplex`. -/
def splitRestSubIso (i j : ℕ) :
    GradedIso ⟨LayerFX R i j, (splitRest R i j).dA, (splitRest R i j).hdA⟩ (fComplex R i j) where
  e _ := LinearEquiv.refl R _
  comm _ _ := rfl

/-- Split `restComplex` into subcomplex `N × G` and quotient `AB`. -/
def splitRestAB (i j : ℕ) :
    SDR.SplitTwist (restComplex R i j)
      (fun s ↦ LayerNX R i j s × LayerGX R i j s) (LayerABX R i j) :=
  SDR.splitTwist (restComplex R i j)
    (fun s ↦ LayerNX R i j s × LayerGX R i j s) (LayerABX R i j)
    (fun _ ↦ LinearEquiv.refl R _)
    (fun s ng ↦ splitTwist_sub_zero R (splitAB R i j) s ((0, ng.1), ng.2))

/-- Subcomplex `NG` (`N × G`) inside `restComplex`. -/
abbrev ngComplex (i j : ℕ) : GradedComplex R :=
  ⟨fun s ↦ LayerNX R i j s × LayerGX R i j s, (splitRestAB R i j).dA, (splitRestAB R i j).hdA⟩

/-- `ngComplex` splits with zero twist into `nComplex.prod gComplex` (by `twistG_snd_eq_zero`). -/
def ngProdIso (i j : ℕ) :
    GradedIso (ngComplex R i j) ((nComplex R i j).prod (gComplex R i j)) where
  e _ := LinearEquiv.refl R _
  comm s ng := by
    rcases ng with ⟨n, g⟩
    have hadd : (((0, n), g), (0 : LayerABX R i j s)) =
        (((0, n), (0 : LayerGX R i j s)), 0) + (((0, 0), g), 0) := by
      refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) ?_) ?_
      · exact (add_zero 0).symm
      · exact (add_zero _).symm
      · exact (zero_add _).symm
      · exact (add_zero 0).symm
    refine Prod.ext ?_ ?_
    · have hdn_eq : ((ngComplex R i j).d s (n, g)).1 = (nComplex R i j).d s n := by
        let F := (p1VarCoordEquiv R i j (s + 1)).trans (fullCoordSplitEquiv R i j (s + 1))
        let E := (p1VarCoordEquiv R i j s).trans (fullCoordSplitEquiv R i j s)
        have hsymm : E.symm (((0, n), g), 0) = E.symm (((0, n), 0), 0) + E.symm (((0, 0), g), 0) := by
          rw [← map_add]; congr 1
          exact Prod.ext (Prod.ext (Prod.ext (add_zero _).symm (add_zero _).symm) (zero_add _).symm) (add_zero _).symm
        have h1 : (F (p1VarD (E.symm (((0, n), g), 0)))).1.1.2 =
            (F (p1VarD (E.symm (((0, n), 0), 0)))).1.1.2 +
            (F (p1VarD (E.symm (((0, 0), g), 0)))).1.1.2 := by
          rw [hsymm, p1VarD_add, map_add]; rfl
        have h2 : (F (p1VarD (E.symm (((0, 0), g), 0)))).1.1.2 = 0 :=
          twistG_snd_eq_zero R i j s g
        exact h1.trans (by rw [h2, add_zero]; rfl)
      exact hdn_eq.symm
    · have hdg_eq : ((ngComplex R i j).d s (n, g)).2 = (gComplex R i j).d s g := by
        let F := (p1VarCoordEquiv R i j (s + 1)).trans (fullCoordSplitEquiv R i j (s + 1))
        let E := (p1VarCoordEquiv R i j s).trans (fullCoordSplitEquiv R i j s)
        have hsymm : E.symm (((0, n), g), 0) = E.symm (((0, n), 0), 0) + E.symm (((0, 0), g), 0) := by
          rw [← map_add]; congr 1
          exact Prod.ext (Prod.ext (Prod.ext (add_zero _).symm (add_zero _).symm) (zero_add _).symm) (add_zero _).symm
        have h1 : (F (p1VarD (E.symm (((0, n), g), 0)))).1.2 =
            (F (p1VarD (E.symm (((0, n), 0), 0)))).1.2 +
            (F (p1VarD (E.symm (((0, 0), g), 0)))).1.2 := by
          rw [hsymm, p1VarD_add, map_add]; rfl
        have h2 : (F (p1VarD (E.symm (((0, n), 0), 0)))).1.2 = 0 :=
          splitTwist_sub_zero R (splitG R i j) s (0, n)
        exact h1.trans (by rw [h2, zero_add]; rfl)
      exact hdg_eq.symm

/-- Quotient `AB` of `splitRestAB` is literally `abComplex`. -/
def restABQuotIso (i j : ℕ) :
    GradedIso ⟨LayerABX R i j, (splitRestAB R i j).dB, (splitRestAB R i j).hdB⟩ (abComplex R i j) where
  e _ := LinearEquiv.refl R _
  comm _ _ := rfl

/-- Strip the zero left factor from `(GradedComplex.zero R).prod C`. -/
def zeroLeftProdIso (C : GradedComplex R) :
    GradedIso ((GradedComplex.zero R).prod C) C where
  e _ :=
    { toFun := fun x ↦ x.2
      invFun := fun c ↦ (PUnit.unit, c)
      left_inv := fun ⟨⟨⟩, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  comm _ _ := rfl

/-- SDR retracting `ngComplex R i j` onto `gRedComplex R i j` with direct projection `gSDR.p`. -/
def ngSDR (i j : ℕ) : SDR (ngComplex R i j) (gRedComplex R i j) :=
  ((SDR.ofIso (ngProdIso R i j)).trans ((nSDR R i j).prod (gSDR R i j))).trans
    (SDR.ofIso (zeroLeftProdIso R (gRedComplex R i j)))

lemma ngSDR_p_eq (i j : ℕ) (s : ℤ) (ng : LayerNX R i j s × LayerGX R i j s) :
    (ngSDR R i j).p s ng = (gSDR R i j).p s ng.2 := rfl

private lemma ngSDR_i_helper {A B C D : GradedComplex R}
    (iso : GradedIso A (B.prod C))
    (SB : SDR B (GradedComplex.zero R)) (SC : SDR C D) (s : ℤ) (u : D.X s) :
    (((SDR.ofIso iso).trans (SB.prod SC)).trans (SDR.ofIso (zeroLeftProdIso R D))).i s u =
      (iso.e s).symm (0, SC.i s u) := by
  change (iso.e s).symm (SB.i s PUnit.unit, SC.i s u) = (iso.e s).symm (0, SC.i s u)
  have h0 : SB.i s PUnit.unit = 0 := map_zero (SB.i s)
  rw [h0]

lemma ngSDR_i_eq (i j : ℕ) (s : ℤ) (u : (gRedComplex R i j).X s) :
    (ngSDR R i j).i s u = (0, (gSDR R i j).i s u) :=
  ngSDR_i_helper R (ngProdIso R i j) (nSDR R i j) (gSDR R i j) s u

/-- Order-reversal linear equivalence on `Fin n → R` matching `GraphHomAB`'s `P` with
`SmallPolyComplex`'s `λ` (`P r = lam (n - 1 - r)`). -/
def finRevFunEquiv (n : ℕ) : (Fin n → R) ≃ₗ[R] (Fin n → R) where
  toFun f r := f ⟨n - 1 - r.1, by have := r.2; omega⟩
  invFun f r := f ⟨n - 1 - r.1, by have := r.2; omega⟩
  left_inv f := funext fun r ↦ congrArg f (Fin.ext (by dsimp only; have := r.2; omega))
  right_inv f := funext fun r ↦ congrArg f (Fin.ext (by dsimp only; have := r.2; omega))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Reduced `Rest` complex: `R --smallD0--> SmallDeg1 R i j` in degrees `0, 1`. -/
abbrev redRestComplex (i j : ℕ) : GradedComplex R :=
  SDR.twoTermComplex (R := R) 0 (smallD0 R i j)

/-- The merged twist from `singleComplex 1 (Fin (i+j) → R)` to `gRedComplex R i j` is zero
in every degree (target vanishes in degree `2`, source vanishes outside degree `1`). -/
private lemma restMergedTwist_eq_zero (i j : ℕ) (s : ℤ)
    (b : (SDR.singleComplex (R := R) 1 (Fin (i + j) → R)).X s) :
    SDR.mergedTwist (ngSDR R i j) ((SDR.ofIso (restABQuotIso R i j)).trans (abSDR R i j))
      (splitRestAB R i j).δ s b = 0 := by
  by_cases hs1 : s = 1
  · subst hs1
    refine Prod.ext (Prod.ext (funext fun h ↦ ?_) (funext fun h ↦ ?_)) (funext fun h ↦ ?_)
    · exfalso; have := h.down; omega
    · exfalso; have := h.down; omega
    · exfalso; have := h.down; omega
  · have hb0 : b = 0 := funext fun h ↦ absurd h.down hs1
    rw [hb0, map_zero]

/-- Isomorphism identifying the zero-twisted merge `(gRedComplex).twist (singleComplex 1 _)`
with `redRestComplex R i j = twoTermComplex 0 (smallD0 R i j)` (reversing `Fin (i + j)`). -/
def gRedABToRedRestIso (i j : ℕ) :
    let δm := SDR.mergedTwist (ngSDR R i j) ((SDR.ofIso (restABQuotIso R i j)).trans (abSDR R i j))
      (splitRestAB R i j).δ
    let hδm := SDR.mergedTwist_anti (ngSDR R i j) ((SDR.ofIso (restABQuotIso R i j)).trans (abSDR R i j))
      (splitRestAB R i j).δ (splitRestAB R i j).hδ
    GradedIso ((gRedComplex R i j).twist (SDR.singleComplex (R := R) 1 (Fin (i + j) → R)) δm hδm)
      (redRestComplex R i j) where
  e s :=
    { toFun := fun x ↦
        (fun h ↦ x.1.1.1 h,
         fun h ↦
           (x.1.1.2 h,
            finRevFunEquiv R (i + j) (x.2 ⟨by have := h.down; omega⟩),
            x.1.2 ⟨by have := h.down; omega⟩))
      invFun := fun y ↦
        (((fun h ↦ y.1 h, fun h ↦ (y.2 h).1),
          fun h ↦ (y.2 ⟨by have := h.down; omega⟩).2.2),
         fun h ↦ (finRevFunEquiv R (i + j)).symm (y.2 ⟨by have := h.down; omega⟩).2.1)
      left_inv := fun ⟨⟨⟨u, C⟩, e⟩, P⟩ ↦
        Prod.ext (Prod.ext (Prod.ext rfl rfl) rfl)
          (funext fun h ↦ (finRevFunEquiv R (i + j)).left_inv (P h))
      right_inv := fun ⟨u, x⟩ ↦
        Prod.ext rfl
          (funext fun h ↦ Prod.ext rfl (Prod.ext ((finRevFunEquiv R (i + j)).right_inv (x h).2.1) rfl))
      map_add' := fun _ _ ↦ Prod.ext rfl (funext fun h ↦ Prod.ext rfl (Prod.ext (map_add _ _ _) rfl))
      map_smul' := fun c _ ↦ Prod.ext rfl (funext fun h ↦ Prod.ext rfl (Prod.ext (map_smul _ c _) rfl)) }
  comm s x := by
    let δm := SDR.mergedTwist (ngSDR R i j) ((SDR.ofIso (restABQuotIso R i j)).trans (abSDR R i j))
      (splitRestAB R i j).δ
    have htw0 : δm s x.2 = 0 := restMergedTwist_eq_zero R i j s x.2
    refine Prod.ext (funext fun h ↦ ?_) (funext fun h ↦ ?_)
    · change (0 : R) = 0 + (δm s x.2).1.1 h
      rw [htw0]; exact (add_zero 0).symm
    · have hs0 : s = 0 := by have := h.down; omega
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change gRedD0 R i j (x.1.1.1 ⟨by omega⟩) =
          gRedD0 R i j (x.1.1.1 ⟨by omega⟩) + (δm s x.2).1.2 h
        rw [htw0]; exact (add_zero _).symm
      · change (0 : Fin (i + j) → R) = finRevFunEquiv R (i + j) 0
        exact (map_zero _).symm
      · change (0 : R) = 0 + (δm s x.2).2 ⟨by have := h.down; omega⟩
        rw [htw0]; exact (add_zero _).symm

/-- Full SDR retracting `restComplex R i j` (`N ⊕ G ⊕ AB`) onto
`redRestComplex R i j = twoTermComplex 0 (smallD0 R i j)`. -/
def restSDR (i j : ℕ) : SDR (restComplex R i j) (redRestComplex R i j) :=
  ((SDR.ofIso (splitRestAB R i j).iso).trans
    (SDR.merge (ngSDR R i j) ((SDR.ofIso (restABQuotIso R i j)).trans (abSDR R i j))
      (splitRestAB R i j).δ (splitRestAB R i j).hδ)).trans
    (SDR.ofIso (gRedABToRedRestIso R i j))

/-! ### Clean projection exports for `restSDR` -/

private lemma merge_p_zero_right_R {A H_A B H_B : GradedComplex R}
    (SA : SDR A H_A) (SB : SDR B H_B)
    (δ : ∀ s, B.X s →ₗ[R] A.X (s + 1)) (hδ : ∀ s b, A.d (s + 1) (δ s b) + δ (s + 1) (B.d s b) = 0)
    (s : ℤ) (a : A.X s) :
    (SDR.merge SA SB δ hδ).p s (a, 0) = (SA.p s a, 0) := by
  change (SA.normalize.1.p s a - H_A.cast _ (SA.normalize.1.p _ (δ (s - 1) (SB.normalize.1.h s 0))),
    SB.normalize.1.p s 0) = (SA.p s a, 0)
  rw [SA.normalize.2.2.1, SB.normalize.2.2.1, map_zero, map_zero, map_zero, map_zero, map_zero, sub_zero]

private lemma merge_p_of_i_right_R {A H_A B H_B : GradedComplex R}
    (SA : SDR A H_A) (SB : SDR B H_B)
    (δ : ∀ s, B.X s →ₗ[R] A.X (s + 1)) (hδ : ∀ s b, A.d (s + 1) (δ s b) + δ (s + 1) (B.d s b) = 0)
    (s : ℤ) (a : A.X s) (u : H_B.X s) :
    (SDR.merge SA SB δ hδ).p s (a, SB.i s u) = (SA.p s a, u) := by
  have hhi : SB.normalize.1.h s (SB.i s u) = 0 := by
    have h := SB.normalize.2.2.2.h_i s u
    rwa [SB.normalize.2.1] at h
  change (SA.normalize.1.p s a - H_A.cast _ (SA.normalize.1.p _ (δ (s - 1) (SB.normalize.1.h s (SB.i s u)))),
    SB.normalize.1.p s (SB.i s u)) = (SA.p s a, u)
  rw [hhi, map_zero, map_zero, map_zero, sub_zero, SA.normalize.2.2.1, SB.normalize.2.2.1, SB.p_i]

private lemma splitMergeIso_p_zero_right {C H : GradedComplex R}
    {AX BX : ℤ → Type} [∀ s, AddCommGroup (AX s)] [∀ s, Module R (AX s)]
    [∀ s, AddCommGroup (BX s)] [∀ s, Module R (BX s)]
    (sp : SDR.SplitTwist C AX BX) {H_A H_B : GradedComplex R}
    (SA : SDR ⟨AX, sp.dA, sp.hdA⟩ H_A) (SB : SDR ⟨BX, sp.dB, sp.hdB⟩ H_B)
    (iso : GradedIso (H_A.twist H_B (SDR.mergedTwist SA SB sp.δ) (SDR.mergedTwist_anti SA SB sp.δ sp.hδ)) H)
    (s : ℤ) (x : C.X s) (a : AX s) (hx : sp.iso.e s x = (a, 0)) :
    (((SDR.ofIso sp.iso).trans (SDR.merge SA SB sp.δ sp.hδ)).trans (SDR.ofIso iso)).p s x =
      iso.e s (SA.p s a, 0) := by
  change iso.e s ((SDR.merge SA SB sp.δ sp.hδ).p s (sp.iso.e s x)) = iso.e s (SA.p s a, 0)
  rw [hx, merge_p_zero_right_R]

private lemma splitMergeIso_p_of_i_right {C H : GradedComplex R}
    {AX BX : ℤ → Type} [∀ s, AddCommGroup (AX s)] [∀ s, Module R (AX s)]
    [∀ s, AddCommGroup (BX s)] [∀ s, Module R (BX s)]
    (sp : SDR.SplitTwist C AX BX) {H_A H_B : GradedComplex R}
    (SA : SDR ⟨AX, sp.dA, sp.hdA⟩ H_A) (SB : SDR ⟨BX, sp.dB, sp.hdB⟩ H_B)
    (iso : GradedIso (H_A.twist H_B (SDR.mergedTwist SA SB sp.δ) (SDR.mergedTwist_anti SA SB sp.δ sp.hδ)) H)
    (s : ℤ) (x : C.X s) (a : AX s) (u : H_B.X s) (hx : sp.iso.e s x = (a, SB.i s u)) :
    (((SDR.ofIso sp.iso).trans (SDR.merge SA SB sp.δ sp.hδ)).trans (SDR.ofIso iso)).p s x =
      iso.e s (SA.p s a, u) := by
  change iso.e s ((SDR.merge SA SB sp.δ sp.hδ).p s (sp.iso.e s x)) = iso.e s (SA.p s a, u)
  rw [hx, merge_p_of_i_right_R]

private lemma splitMergeIso_p_general {C H : GradedComplex R}
    {AX BX : ℤ → Type} [∀ s, AddCommGroup (AX s)] [∀ s, Module R (AX s)]
    [∀ s, AddCommGroup (BX s)] [∀ s, Module R (BX s)]
    (sp : SDR.SplitTwist C AX BX) {H_A H_B : GradedComplex R}
    (SA : SDR ⟨AX, sp.dA, sp.hdA⟩ H_A) (SB : SDR ⟨BX, sp.dB, sp.hdB⟩ H_B)
    (iso : GradedIso (H_A.twist H_B (SDR.mergedTwist SA SB sp.δ) (SDR.mergedTwist_anti SA SB sp.δ sp.hδ)) H)
    (s : ℤ) (x : C.X s) :
    (((SDR.ofIso sp.iso).trans (SDR.merge SA SB sp.δ sp.hδ)).trans (SDR.ofIso iso)).p s x =
      iso.e s
        (SA.p s (sp.iso.e s x).1 -
          H_A.cast (by omega : (s - 1) + 1 = s) (SA.p ((s - 1) + 1) (sp.δ (s - 1) (SB.normalize.1.h s (sp.iso.e s x).2))),
         SB.p s (sp.iso.e s x).2) := by
  change iso.e s
    (SA.normalize.1.p s (sp.iso.e s x).1 -
      H_A.cast (by omega : (s - 1) + 1 = s) (SA.normalize.1.p ((s - 1) + 1) (sp.δ (s - 1) (SB.normalize.1.h s (sp.iso.e s x).2))),
     SB.normalize.1.p s (sp.iso.e s x).2) = _
  rw [SA.normalize.2.2.1, SB.normalize.2.2.1]

/-- Degree-1 projection of `restSDR` when `ab = 0`: reads `(gSDR.p 1 g)` directly with `λ = 0`! -/
lemma restSDR_p_deg1_ab_zero (i j : ℕ) (n : LayerNX R i j 1) (g : LayerGX R i j 1) :
    ((restSDR R i j).p 1 ((n, g), 0)).2 ⟨rfl⟩ =
      ((((gSDR R i j).p 1 g).1).2 ⟨rfl⟩, 0, ((gSDR R i j).p 1 g).2 ⟨rfl⟩) := by
  have hp := splitMergeIso_p_zero_right R (splitRestAB R i j) (ngSDR R i j)
    ((SDR.ofIso (restABQuotIso R i j)).trans (abSDR R i j)) (gRedABToRedRestIso R i j)
    1 ((n, g), 0) (n, g) rfl
  rw [restSDR, hp]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  exact map_zero (finRevFunEquiv R (i + j))

/-- Degree-1 projection of `restSDR` when `ab = abSDR.i 1 (finRev lam)`:
reads `((gSDR.p 1 g).1.2, lam, (gSDR.p 1 g).2)` directly (zero homotopy correction by `h ∘ i = 0`)! -/
lemma restSDR_p_deg1_ab_i (i j : ℕ) (n : LayerNX R i j 1) (g : LayerGX R i j 1)
    (lam : Fin (i + j) → R) :
    ((restSDR R i j).p 1 ((n, g), (abSDR R i j).i 1 (fun _ ↦ finRevFunEquiv R (i + j) lam))).2 ⟨rfl⟩ =
      ((((gSDR R i j).p 1 g).1).2 ⟨rfl⟩, lam, ((gSDR R i j).p 1 g).2 ⟨rfl⟩) := by
  let u : (SDR.singleComplex (R := R) 1 (Fin (i + j) → R)).X 1 :=
    fun _ ↦ finRevFunEquiv R (i + j) lam
  have hp := splitMergeIso_p_of_i_right R (splitRestAB R i j) (ngSDR R i j)
    ((SDR.ofIso (restABQuotIso R i j)).trans (abSDR R i j)) (gRedABToRedRestIso R i j)
    1 ((n, g), (abSDR R i j).i 1 u) (n, g) u rfl
  rw [restSDR, hp]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  exact (finRevFunEquiv R (i + j)).right_inv lam

/-- Degree-0 projection of `restSDR` when `ab = 0`: reads the vertex-4 scalar `u` directly! -/
lemma restSDR_p_deg0_ab_zero (i j : ℕ) (n : LayerNX R i j 0) (g : LayerGX R i j 0) :
    ((restSDR R i j).p 0 ((n, g), 0)).1 ⟨rfl⟩ = (((gSDR R i j).p 0 g).1).1 ⟨rfl⟩ := by
  have hp := splitMergeIso_p_zero_right R (splitRestAB R i j) (ngSDR R i j)
    ((SDR.ofIso (restABQuotIso R i j)).trans (abSDR R i j)) (gRedABToRedRestIso R i j)
    0 ((n, g), 0) (n, g) rfl
  rw [restSDR, hp]; rfl

/-- The `e`-component of `((restSDR R i j).p 1 r).2 ⟨rfl⟩` is ALWAYS `(layerGSplitEEquiv R i j 1 r.1.2).2 ⟨rfl⟩`
(even when `ab ≠ 0`, because `δ_{AB → G}` has zero `.g` and `.t` components!). -/
lemma restSDR_p_deg1_e (i j : ℕ) (r : RestX R i j 1) :
    (((restSDR R i j).p 1 r).2 ⟨rfl⟩).2.2 = (layerGSplitEEquiv R i j 1 r.1.2).2 ⟨rfl⟩ := by
  let abH : LayerABX R i j ((1 : ℤ) - 1) :=
    (((SDR.ofIso (restABQuotIso R i j)).trans (abSDR R i j)).normalize.1.h 1)
      (((splitRestAB R i j).iso.e 1) r).2
  let hcorr : LayerNX R i j ((1 : ℤ) - 1 + 1) × LayerGX R i j ((1 : ℤ) - 1 + 1) :=
    (splitRestAB R i j).δ (1 - 1) abH
  have he_corr : (layerGSplitEEquiv R i j 1 hcorr.2).2 ⟨rfl⟩ = 0 := by
    let fAB : P1Var0 R i j 0 := layerABToP1Var R i j 0 abH
    have hV : p1VVal fAB = 0 := by
      apply LinearMap.ext; intro v; funext w
      change p1VVal (coordToP1Var R i j 0 ((fullCoordSplitEquiv R i j 0).symm (((0, 0), 0), _))) v w = 0
      rw [p1VVal_coordToP1Var]
      change (0 : VHom R i j w 0).toLM (v w) = 0
      rw [Hom2.toLM_zero, LinearMap.zero_apply]
    have hg0 : p1AVal (p1VarD fAB) (ag R) = 0 := by
      apply p1AVal_d_eq_zero_of_v_and_bdry R fAB ⟨.g, rfl⟩
      · intro x; rw [hV]; simp only [LinearMap.zero_apply, map_zero]
      · intro x; exact p1AVal_zero_path R fAB x
    have ht0 : p1AVal (p1VarD fAB) (at_ R) = 0 := by
      apply p1AVal_d_eq_zero_of_v_and_bdry R fAB ⟨.t, rfl⟩
      · intro x; rw [hV]; simp only [LinearMap.zero_apply, map_zero]
      · intro x; exact p1AVal_zero_path R fAB x
    change (hcorr.2.2 ⟨⟨.g, rfl⟩, rfl⟩).f00 ⟨rfl⟩ (Pi.single 0 1) 0 -
      (hcorr.2.2 ⟨⟨.t, rfl⟩, rfl⟩).f00 ⟨rfl⟩ (Pi.single 0 1) 0 = 0
    have h1 : (hcorr.2.2 ⟨⟨.g, rfl⟩, rfl⟩).f00 ⟨rfl⟩ (Pi.single 0 1) 0 = 0 := by
      change (p1AVal (p1VarD fAB) (ag R) (singleV R (graphRaw R i) 4 (Pi.single 0 1, 0)) 5).1 0 = 0
      rw [hg0]; rfl
    have h2 : (hcorr.2.2 ⟨⟨.t, rfl⟩, rfl⟩).f00 ⟨rfl⟩ (Pi.single 0 1) 0 = 0 := by
      change (p1AVal (p1VarD fAB) (at_ R) (singleV R (graphRaw R i) 4 (Pi.single 0 1, 0)) 5).1 0 = 0
      rw [ht0]; rfl
    rw [h1, h2, sub_self]
  have hp := splitMergeIso_p_general R (splitRestAB R i j) (ngSDR R i j)
    ((SDR.ofIso (restABQuotIso R i j)).trans (abSDR R i j)) (gRedABToRedRestIso R i j) 1 r
  rw [restSDR, hp]
  have hiso_e : ∀ (x : ((gRedComplex R i j).twist (SDR.singleComplex (R := R) 1 (Fin (i + j) → R))
      (SDR.mergedTwist (ngSDR R i j) ((SDR.ofIso (restABQuotIso R i j)).trans (abSDR R i j))
        (splitRestAB R i j).δ)
      (SDR.mergedTwist_anti (ngSDR R i j) ((SDR.ofIso (restABQuotIso R i j)).trans (abSDR R i j))
        (splitRestAB R i j).δ (splitRestAB R i j).hδ)).X 1),
      (((gRedABToRedRestIso R i j).e 1 x).2 ⟨rfl⟩).2.2 = x.1.2 ⟨rfl⟩ := fun _ ↦ rfl
  have hsub : ∀ (a b : (gRedComplex R i j).X 1), (a - b).2 ⟨rfl⟩ = a.2 ⟨rfl⟩ - b.2 ⟨rfl⟩ :=
    fun _ _ ↦ rfl
  have hcast : ∀ (x : (gRedComplex R i j).X ((1 : ℤ) - 1 + 1)),
      ((gRedComplex R i j).cast (by omega : (1 : ℤ) - 1 + 1 = 1) x).2 ⟨rfl⟩ = x.2 ⟨rfl⟩ :=
    fun _ ↦ rfl
  have hng1 : ((ngSDR R i j).p 1 (((splitRestAB R i j).iso.e 1) r).1).2 ⟨rfl⟩ =
      (layerGSplitEEquiv R i j 1 r.1.2).2 ⟨rfl⟩ :=
    congrFun (gSDR_p_snd R i j 1 r.1.2) ⟨rfl⟩
  have hng2 : ((ngSDR R i j).p ((1 : ℤ) - 1 + 1) hcorr).2 ⟨rfl⟩ =
      (layerGSplitEEquiv R i j 1 hcorr.2).2 ⟨rfl⟩ :=
    congrFun (gSDR_p_snd R i j 1 hcorr.2) ⟨rfl⟩
  exact (hiso_e _).trans ((hsub _ _).trans
    (by rw [hcast]; exact (congrArg₂ (· - ·) hng1 hng2).trans (by rw [he_corr, sub_zero])))

/-! ## Section 2: The Cocycle Twist Theorem -/

/-- **Cocycle Twist Theorem**: for a twisted extension `0 → F → C → Rest → 0` where `F` retracts
onto `singleComplex 2 K` (`SF`) and `Rest` retracts onto `H_R` (`SR`), the merged degree-1 twist
`SF.p 2 (δ 1 (SR.i 1 x))` on any degree-1 cocycle `x` of `H_R` can be evaluated on **ANY**
degree-1 cocycle `z` of `Rest` satisfying `SR.p 1 z = x`! -/
theorem twist_eq_of_cocycle {C : GradedComplex R}
    {FX RX : ℤ → Type} [∀ s, AddCommGroup (FX s)] [∀ s, Module R (FX s)]
    [∀ s, AddCommGroup (RX s)] [∀ s, Module R (RX s)]
    (sp : SDR.SplitTwist C FX RX)
    {K : Type} [AddCommGroup K] [Module R K]
    {H_R : GradedComplex R}
    (SF : SDR ⟨FX, sp.dA, sp.hdA⟩ (SDR.singleComplex (R := R) 2 K))
    (SR : SDR ⟨RX, sp.dB, sp.hdB⟩ H_R)
    (x : H_R.X 1) (hx : H_R.d 1 x = 0)
    (z : RX 1) (hz_d : sp.dB 1 z = 0) (hz_p : SR.p 1 z = x) :
    SF.p 2 (sp.δ 1 (SR.i 1 x)) = SF.p 2 (sp.δ 1 z) := by
  let Rest : GradedComplex R := ⟨RX, sp.dB, sp.hdB⟩
  let F : GradedComplex R := ⟨FX, sp.dA, sp.hdA⟩
  let w : RX 1 := z - SR.i 1 x
  have hw_p : SR.p 1 w = 0 := by
    change SR.p 1 (z - SR.i 1 x) = 0
    rw [map_sub, hz_p, SR.p_i, sub_self]
  have hw_d : sp.dB 1 w = 0 := by
    change Rest.d 1 (z - SR.i 1 x) = 0
    rw [map_sub, hz_d, SR.d_i, hx, map_zero, sub_self]
  have hhtpy := SR.htpy 1 w
  have hw_eq : sp.dB 0 (SR.h 1 w) = w := by
    have h1 : Rest.cast (by omega : ((1 : ℤ) - 1) + 1 = 1) (Rest.d (1 - 1) (SR.h 1 w)) = sp.dB 0 (SR.h 1 w) := rfl
    have h2 : Rest.cast (by omega : ((1 : ℤ) + 1) - 1 = 1) (SR.h (1 + 1) (Rest.d 1 w)) = 0 := by
      change Rest.cast _ (SR.h 2 (sp.dB 1 w)) = 0
      rw [hw_d, map_zero]
      have hcz : ∀ {s t : ℤ} (heq : s = t), Rest.cast heq 0 = 0 := fun heq ↦ by subst heq; rfl
      exact hcz _
    rw [h1, h2, add_zero, hw_p, map_zero, sub_zero] at hhtpy
    exact hhtpy
  have hδw : sp.δ 1 w = -(sp.dA 1 (sp.δ 0 (SR.h 1 w))) := by
    have hanti := sp.hδ 0 (SR.h 1 w)
    rw [hw_eq] at hanti
    exact eq_neg_of_add_eq_zero_right hanti
  have hpw : SF.p 2 (sp.δ 1 w) = 0 := by
    rw [hδw, map_neg]
    have hpd := SF.p_d 1 (sp.δ 0 (SR.h 1 w))
    change -(SF.p (1 + 1) (F.d 1 (sp.δ 0 (SR.h 1 w)))) = 0
    rw [hpd]
    have hd1 : (SDR.singleComplex (R := R) 2 K).d 1 (SF.p 1 (sp.δ 0 (SR.h 1 w))) = 0 := rfl
    rw [hd1, neg_zero]
  have hsub : SF.p 2 (sp.δ 1 z) - SF.p 2 (sp.δ 1 (SR.i 1 x)) = 0 := by
    rw [← map_sub, ← map_sub]; exact hpw
  exact (sub_eq_zero.mp hsub).symm

/-! ## Section 3: Sparse Cocycle Family 1 — Pure Pin `(0, 0, e)` -/

/-- Pure pin cocycle in `RestX R i j 1`: supported solely on arrow `.g` with value `e`. -/
def cocycleE (i j : ℕ) (e : R) : RestX R i j 1 :=
  ((0, (layerGSplitEEquiv R i j 1).symm (0, fun _ ↦ e)), 0)

lemma cocycleE_eq_gSDR_i (i j : ℕ) (e : R) :
    cocycleE R i j e = ((0, (gSDR R i j).i 1 (0, fun _ ↦ e)), 0) :=
  congrArg (fun g ↦ ((0, g), (0 : LayerABX R i j 1))) (gSDR_i_deg1_e R i j (fun _ ↦ e)).symm

lemma cocycleE_d_zero (i j : ℕ) (e : R) :
    (restComplex R i j).d 1 (cocycleE R i j e) = 0 := by
  let e1 : (SDR.singleComplex (R := R) 1 R).X 1 := fun _ ↦ e
  have hgi := gSDR_i_deg1_e R i j e1
  have hg_d : (gComplex R i j).d 1 ((layerGSplitEEquiv R i j 1).symm (0, e1)) = 0 := by
    rw [← hgi, (gSDR R i j).d_i 1 (0, e1)]
    have hd1 : (gRedComplex R i j).d 1 (0, e1) = 0 :=
      Prod.ext (Prod.ext (funext fun h ↦ by exfalso; have := h.down; omega)
        (funext fun h ↦ by exfalso; have := h.down; omega))
        (funext fun h ↦ by exfalso; have := h.down; omega)
    rw [hd1, map_zero]
  have hng_d : (ngComplex R i j).d 1 (0, (layerGSplitEEquiv R i j 1).symm (0, e1)) = 0 := by
    apply ((ngProdIso R i j).e (1 + 1)).injective
    rw [← (ngProdIso R i j).comm 1 (0, (layerGSplitEEquiv R i j 1).symm (0, e1)), map_zero]
    have hnd0 : (nComplex R i j).d 1 0 = 0 := map_zero _
    exact Prod.ext hnd0 hg_d
  have hab_d : ((restComplex R i j).d 1 (cocycleE R i j e)).2 = 0 :=
    splitTwist_sub_zero R (splitRestAB R i j) 1 (0, (layerGSplitEEquiv R i j 1).symm (0, e1))
  exact Prod.ext hng_d hab_d

lemma cocycleE_p_eq (i j : ℕ) (e : R) :
    (restSDR R i j).p 1 (cocycleE R i j e) = (0, fun _ ↦ (0, 0, e)) := by
  let e1 : (SDR.singleComplex (R := R) 1 R).X 1 := fun _ ↦ e
  have hgi := gSDR_i_deg1_e R i j e1
  refine Prod.ext (funext fun h ↦ by exfalso; have := h.down; omega) (funext fun h ↦ ?_)
  have hr := restSDR_p_deg1_ab_zero R i j 0 ((layerGSplitEEquiv R i j 1).symm (0, e1))
  have hpi : (gSDR R i j).p 1 ((layerGSplitEEquiv R i j 1).symm (0, e1)) = (0, e1) := by
    rw [← hgi]; exact (gSDR R i j).p_i 1 (0, e1)
  change ((restSDR R i j).p 1 (cocycleE R i j e)).2 ⟨rfl⟩ = (0, 0, e)
  rw [cocycleE, hr, hpi]
  rfl

/-! ## Section 4: Sparse Cocycle Family 2 — `ab`-parameter `(0, lam, 0)` -/

/-- Lifting a `GBlocksX` element with `t = 0, e = 0` via `gBlocksELift` commutes with `d`. -/
lemma gBlocksELift_d_eq (i j : ℕ) (s : ℤ) (b : GBlocksX R i j s) :
    (gComplex R i j).d s (gBlocksELift R i j s b 0) =
      gBlocksELift R i j (s + 1) ((gBlocksComplex R i j).d s b) 0 := by
  let b' : (gBlocksComplex R i j).X s := b
  let a : (gNoTComplex R i j).X s := (gNoTToBlocksEquiv R i j s).symm b'
  let xCore : (gCoreComplex R i j).X s := (gCoreSplitTEquiv R i j s).symm (a, 0)
  have h1 : (gNoTComplex R i j).d s a =
      (gNoTToBlocksEquiv R i j (s + 1)).symm ((gBlocksComplex R i j).d s b') := by
    apply (gNoTToBlocksEquiv R i j (s + 1)).injective
    have hc := (gNoTToBlocksIso R i j).comm s a
    have ha : (gNoTToBlocksIso R i j).e s a = b' := (gNoTToBlocksEquiv R i j s).apply_symm_apply b'
    rw [ha] at hc
    exact hc.symm.trans ((gNoTToBlocksEquiv R i j (s + 1)).apply_symm_apply _).symm
  have h2 : (gCoreComplex R i j).d s xCore =
      (gCoreSplitTEquiv R i j (s + 1)).symm ((gNoTComplex R i j).d s a, 0) := by
    apply (gCoreSplitTEquiv R i j (s + 1)).injective
    have hc := (splitGNoT R i j).iso.comm s xCore
    have he : (splitGNoT R i j).iso.e s xCore = (a, 0) :=
      (gCoreSplitTEquiv R i j s).apply_symm_apply (a, 0)
    rw [he] at hc
    refine hc.symm.trans (Prod.ext ?_ ?_ |>.trans ((gCoreSplitTEquiv R i j (s + 1)).apply_symm_apply _).symm)
    · let d0 : (gNoTComplex R i j).X (s + 1) := (splitGNoT R i j).δ s (0 : _)
      change (gNoTComplex R i j).d s a + d0 = (gNoTComplex R i j).d s a
      have hd0 : d0 = 0 := map_zero _
      rw [hd0, add_zero]
    · exact map_zero _
  apply (layerGSplitEEquiv R i j (s + 1)).injective
  have hc1 := (gSplitEIso R i j).comm s (gBlocksELift R i j s b 0)
  have hc2 := (gCoreZeroTwistIso R i j).comm s ((gSplitEIso R i j).e s (gBlocksELift R i j s b 0))
  have h0 : (gSplitEIso R i j).e s (gBlocksELift R i j s b 0) = (xCore, 0) :=
    (layerGSplitEEquiv R i j s).apply_symm_apply (xCore, 0)
  have hL : (layerGSplitEEquiv R i j (s + 1)) ((gComplex R i j).d s (gBlocksELift R i j s b 0)) =
      ((gCoreComplex R i j).d s xCore, 0) := by
    change (gCoreZeroTwistIso R i j).e (s + 1)
        ((gSplitEIso R i j).e (s + 1) ((gComplex R i j).d s (gBlocksELift R i j s b 0))) = _
    rw [← hc1, ← hc2, h0]
    have hzero : (SDR.singleComplex (R := R) 1 R).d s 0 = 0 := map_zero _
    exact Prod.ext rfl hzero
  have hR : (layerGSplitEEquiv R i j (s + 1)) (gBlocksELift R i j (s + 1) ((gBlocksComplex R i j).d s b') 0) =
      ((gCoreSplitTEquiv R i j (s + 1)).symm
        ((gNoTToBlocksEquiv R i j (s + 1)).symm ((gBlocksComplex R i j).d s b'), 0), 0) :=
    (layerGSplitEEquiv R i j (s + 1)).apply_symm_apply _
  rw [hL, hR, h2, h1]; rfl

/-- Lift a `gOdomComplex` element into `gComplex R i j` (with `t = 0, e = 0`). -/
def gOdomLift (i j : ℕ) (s : ℤ) (x : (gOdomComplex R i j).X s) : (gComplex R i j).X s :=
  gBlocksELift R i j s ((0, x), (0, 0)) 0

/-- Lifting a `gOdomComplex` element into `gComplex R i j` via `gOdomLift` commutes with `d`. -/
lemma gOdomLift_d_eq (i j : ℕ) (s : ℤ) (x : (gOdomComplex R i j).X s) :
    (gComplex R i j).d s (gOdomLift R i j s x) =
      gOdomLift R i j (s + 1) ((gOdomComplex R i j).d s x) := by
  dsimp only [gOdomLift]
  rw [gBlocksELift_d_eq]
  congr 1
  have hc := (gBlocksProdIso R i j).comm s ((0, x), (0, 0))
  have h1 : (gOcodComplex R i j).d s 0 = 0 := map_zero _
  have h2 : (gOOCorePComplex R i j).d s (0, 0) = (0, 0) := map_zero _
  exact hc.symm.trans (Prod.ext (Prod.ext h1 rfl) h2)

/-- `gOdomLift` commutes with negation. -/
lemma gOdomLift_neg (i j : ℕ) (s : ℤ) (x : (gOdomComplex R i j).X s) :
    gOdomLift R i j s (-x) = -(gOdomLift R i j s x) := by
  let y : GOdomX R j s := x
  have h1 : (((0, -y), (0, 0)) : GBlocksX R i j s) = -(((0, y), (0, 0)) : GBlocksX R i j s) :=
    Prod.ext (Prod.ext neg_zero.symm rfl) (Prod.ext neg_zero.symm neg_zero.symm)
  have h2 : (gNoTToBlocksEquiv R i j s).symm ((0, -y), (0, 0)) =
      -((gNoTToBlocksEquiv R i j s).symm ((0, y), (0, 0))) := by
    rw [h1, map_neg]
  have h3 : (gCoreSplitTEquiv R i j s).symm ((gNoTToBlocksEquiv R i j s).symm ((0, -y), (0, 0)), 0) =
      -((gCoreSplitTEquiv R i j s).symm ((gNoTToBlocksEquiv R i j s).symm ((0, y), (0, 0)), 0)) := by
    rw [h2]
    refine (congrArg (gCoreSplitTEquiv R i j s).symm ?_).trans (map_neg (gCoreSplitTEquiv R i j s).symm _)
    exact Prod.ext rfl neg_zero.symm
  change (layerGSplitEEquiv R i j s).symm
      ((gCoreSplitTEquiv R i j s).symm ((gNoTToBlocksEquiv R i j s).symm ((0, -y), (0, 0)), 0), 0) = _
  rw [h3]
  refine (congrArg (layerGSplitEEquiv R i j s).symm ?_).trans (map_neg (layerGSplitEEquiv R i j s).symm _)
  exact Prod.ext rfl neg_zero.symm

/-- The `ab` component of `cocycleLam`: `abSDR.i 1 (finRev lam)`. -/
def abLam (i j : ℕ) (lam : Fin (i + j) → R) : LayerABX R i j 1 :=
  (abSDR R i j).i 1 (fun _ ↦ finRevFunEquiv R (i + j) lam)

/-- The `N`-layer twist `((splitRestAB.δ 1 abLam)).1`. -/
def δNLam (i j : ℕ) (lam : Fin (i + j) → R) : (nComplex R i j).X (1 + 1) :=
  ((splitRestAB R i j).δ 1 (abLam R i j lam)).1

/-- The `G`-layer twist `((splitRestAB.δ 1 abLam)).2`. -/
def δGLam (i j : ℕ) (lam : Fin (i + j) → R) : (gComplex R i j).X (1 + 1) :=
  ((splitRestAB R i j).δ 1 (abLam R i j lam)).2

/-- The `rel2_O` block of `δGLam`. -/
def r2OLam (i j : ℕ) (lam : Fin (i + j) → R) :
    (SDR.twoTermComplex (R := R) (2 + 0 - 0) (kronBilinOp R (.poly 3) (.poly (j + 3)))).X (1 + 1) :=
  (gNoTToBlocksEquiv R i j (1 + 1)
    ((gCoreSplitTEquiv R i j (1 + 1) ((layerGSplitEEquiv R i j (1 + 1) (δGLam R i j lam)).1)).1)).1.2.1.1

private lemma singleV_zero_apply (n : ℕ) (v : Fin 8) :
    singleV R (graphRaw R n) v 0 = 0 := by
  funext w
  by_cases hw : w = v
  · subst hw; simp [singleV]
  · simp [singleV, hw]

private lemma hom2_eq_zero_of_toLM_eq_zero {a0 a1 b0 b1 : ℕ} {d : ℤ}
    (h : Hom2 R a0 a1 b0 b1 d) (hto : h.toLM = 0) : h = 0 := by
  apply Hom2.ext
  · funext hd; apply LinearMap.ext; intro v
    have hv := congrArg (fun p ↦ p.1) (LinearMap.congr_fun hto (v, 0))
    simpa [Hom2.toLM, hd.down] using hv
  · funext hd; apply LinearMap.ext; intro v
    have hv := congrArg (fun p ↦ p.2) (LinearMap.congr_fun hto (0, v))
    simpa [Hom2.toLM, hd.down] using hv
  · funext hd; apply LinearMap.ext; intro v
    have hv := congrArg (fun p ↦ p.2) (LinearMap.congr_fun hto (v, 0))
    simpa [Hom2.toLM, hd.down] using hv
  · funext hd; apply LinearMap.ext; intro v
    have hv := congrArg (fun p ↦ p.1) (LinearMap.congr_fun hto (0, v))
    simpa [Hom2.toLM, hd.down] using hv

private lemma p1VVal_layerAB_zero {i j : ℕ} {s : ℤ} (ab : LayerABX R i j s) :
    p1VVal (layerABToP1Var R i j s ab) = 0 := by
  apply LinearMap.ext; intro v; funext w
  change p1VVal (coordToP1Var R i j s ((fullCoordSplitEquiv R i j s).symm (((0, 0), 0), ab))) v w = 0
  rw [p1VVal_coordToP1Var]
  change (0 : VHom R i j w s).toLM (v w) = 0
  rw [Hom2.toLM_zero, LinearMap.zero_apply]

private lemma p1VarToCoord_snd_toLM {i j : ℕ} {s : ℤ} (g : P1Var0 R i j s)
    (l : P1Label) (hl0 : l.isPin = false)
    (v : (Fin (graphDim0 i l.tgt) → R) × (Fin (graphDim1 i l.tgt) → R)) :
    ((p1VarToCoord R i j s g).2 ⟨l, hl0⟩).toLM v =
      p1AVal g (pA R (withPin := false) l hl0) (singleV R (graphRaw R i) l.tgt v) l.src := by
  have hg : coordToP1Var R i j s (p1VarToCoord R i j s g) = g :=
    (p1VarCoordEquiv R i j s).symm_apply_apply g
  conv_rhs => rw [← hg]
  rw [p1AVal_coordToP1Var, singleV_apply_self, singleV_apply_self]

private lemma p1AVal_layerAB_ne3 {i j : ℕ} {s : ℤ} (ab : LayerABX R i j s)
    (l : P1Label) (hl0 : l.isPin = false) (hne3 : labelLayer l ≠ 3) :
    ∀ x, p1AVal (layerABToP1Var R i j s ab) (pA R (withPin := false) l hl0) x = 0 := by
  intro x
  change p1AVal (coordToP1Var R i j s ((fullCoordSplitEquiv R i j s).symm (((0, 0), 0), ab)))
    (pA R (withPin := false) l hl0) x = 0
  rw [p1AVal_coordToP1Var]
  have hzero : ((fullCoordSplitEquiv R i j s).symm (((0, 0), 0), ab)).2 ⟨l, hl0⟩ = 0 := by
    have hle : labelLayer l ≤ 3 := by
      cases l <;> simp only [labelLayer] <;> omega
    by_cases h0 : labelLayer l = 0
    · exact fullCoordSplitEquiv_symm_snd_0 R (((0, 0), 0), ab) ⟨l, hl0⟩ h0
    · by_cases h1 : labelLayer l = 1
      · exact fullCoordSplitEquiv_symm_snd_1 R (((0, 0), 0), ab) ⟨l, hl0⟩ h1
      · have h2 : labelLayer l = 2 := by omega
        exact fullCoordSplitEquiv_symm_snd_2 R (((0, 0), 0), ab) ⟨l, hl0⟩ h2
  rw [hzero, Hom2.toLM_zero, LinearMap.zero_apply, singleV_zero_apply]

private lemma graphRaw_action_cR_zero (i : ℕ) (k : Fin 5) :
    ((graphRaw R i).action false (acR R k)).unop = 0 := by
  have hle : (graphRaw R i).labelEnd (.cR k) = 0 := by
    apply LinearMap.ext; intro x; funext w
    by_cases hw : w = (P1Label.cR k).src
    · subst hw; rw [(graphRaw R i).labelEnd_apply_self]
      change ((graphAct10 R i (.cR k) rfl) _, 0) = 0; rfl
    · rw [(graphRaw R i).labelEnd_apply_ne hw]; rfl
  change ((graphRaw R i).action false (ofArrow (k := R) (Q := P1V false)
    (mkA (withPin := false) (.cR k) rfl))).unop = 0
  rw [(graphRaw R i).action_ofArrow]; exact hle

private lemma p1AVal_d_layerAB_layerG_zero (i j : ℕ) (lam : Fin (i + j) → R)
    (l : P1Label) (hl0 : l.isPin = false) (hl2 : labelLayer l = 2) (hne : l ≠ .rel2) :
    p1AVal (p1VarD (layerABToP1Var R i j 1 (abLam R i j lam))) (pA R (withPin := false) l hl0) = 0 := by
  let f := layerABToP1Var R i j 1 (abLam R i j lam)
  have hV : p1VVal f = 0 := p1VVal_layerAB_zero R (abLam R i j lam)
  have hL : ∀ (m : P1Label) (hm0 : m.isPin = false), labelLayer m = 2 →
      ∀ x, p1AVal f (pA R (withPin := false) m hm0) x = 0 :=
    fun m hm0 hm2 ↦ p1AVal_layerAB_ne3 R (abLam R i j lam) m hm0 (by omega)
  have hmul : ∀ {a b : pathAlgebra R (P1V false)},
      (∀ x, p1AVal f a x = 0) → (∀ x, p1AVal f b x = 0) → ∀ x, p1AVal f (a * b) x = 0 :=
    fun ha hb ↦ p1AVal_mul_zero_of_both R f ha hb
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
            (hmul (hmul (hmul (hφR 0) hs) (hψ 0)) (hL _ rfl rfl))
            (hmul (hmul (hmul (hφR 3) hs) (hψ 2)) (hL _ rfl rfl)))
          (p1AVal_add_zero R f
            (hmul (hmul (hmul (hφR 1) hs) (hψ 1)) (hL _ rfl rfl))
            (hmul (hmul (hmul (hL _ rfl rfl) (hφ 0)) hs) (hψR 0))))
        (p1AVal_add_zero R f
          (hmul (hmul (hmul (hφR 2) hs) (hψ 2)) (hL _ rfl rfl))
          (hmul (hmul (hmul (hL _ rfl rfl) (hφ 1)) hs) (hψR 1)))
  have hvzR : ∀ (k : Fin 3) (x : (graphRaw R i).Carrier), p1AVal f (aVR R k) x = 0 := by
    intro k x
    change p1AVal (coordToP1Var R i j 1 ((fullCoordSplitEquiv R i j 1).symm (((0, 0), 0), abLam R i j lam)))
      (pA R (withPin := false) (.vzR 0 k) rfl) x = 0
    rw [p1AVal_coordToP1Var]
    have hzero : ((fullCoordSplitEquiv R i j 1).symm (((0, 0), 0), abLam R i j lam)).2 ⟨.vzR 0 k, rfl⟩ = 0 :=
      (fullCoordSplitEquiv_symm_snd_3 R (((0, 0), 0), abLam R i j lam) ⟨.vzR 0 k, rfl⟩ rfl).trans
        (abSDR_i_vzR R i j (finRevFunEquiv R (i + j) lam) 0 k)
    rw [hzero, Hom2.toLM_zero, LinearMap.zero_apply, singleV_zero_apply]
  have hcR_term : ∀ (k : Fin 5) (a : pathAlgebra R (P1V false)),
      ∀ x, p1AVal f (acR R k * a) x = 0 := fun k a ↦
    p1AVal_mul_zero_of_left R f a (hL (.cR k) rfl rfl) (graphRaw_action_cR_zero R i k)
  have hcR_term4 : ∀ (k : Fin 5) (a b c : pathAlgebra R (P1V false)),
      ∀ x, p1AVal f (acR R k * a * b * c) x = 0 := fun k a b c ↦ by
    intro x; rw [mul_assoc, mul_assoc]; exact hcR_term k (a * (b * c)) x
  apply p1AVal_d_eq_zero_of_v_and_bdry R f ⟨l, hl0⟩
  · intro x; rw [hV]; simp only [LinearMap.zero_apply, map_zero]
  · cases l with
    | kron _ _ | h1 | t | g | c _ | q _ _ | abv _ _ => exact fun x ↦ p1AVal_zero_path R f x
    | h0 =>
      exact p1AVal_sub_zero R f
        (hmul (hmul (hL _ rfl rfl) (hL _ rfl rfl)) (hL _ rfl rfl))
        (hmul (hmul (hL _ rfl rfl) (hL _ rfl rfl)) (hL _ rfl rfl))
    | abvR w k =>
      fin_cases w
      · fin_cases k
        · exact hmul (hL _ rfl rfl) (hL _ rfl rfl)
        · exact p1AVal_sub_zero R f (hmul (hL _ rfl rfl) (hL _ rfl rfl)) (hmul (hL _ rfl rfl) (hL _ rfl rfl))
        · exact p1AVal_sub_zero R f (hmul (hL _ rfl rfl) (hL _ rfl rfl)) (hmul (hL _ rfl rfl) (hL _ rfl rfl))
        · exact hmul (hL _ rfl rfl) (hL _ rfl rfl)
      · fin_cases k
        · exact hmul (hL _ rfl rfl) (hL _ rfl rfl)
        · exact p1AVal_sub_zero R f (hmul (hL _ rfl rfl) (hL _ rfl rfl)) (hmul (hL _ rfl rfl) (hL _ rfl rfl))
        · exact p1AVal_sub_zero R f (hmul (hL _ rfl rfl) (hL _ rfl rfl)) (hmul (hL _ rfl rfl) (hL _ rfl rfl))
        · exact hmul (hL _ rfl rfl) (hL _ rfl rfl)
      · exfalso; simp [labelLayer] at hl2
    | cR k =>
      fin_cases k
      · exact hmul (hL _ rfl rfl) (hL _ rfl rfl)
      · exact p1AVal_sub_zero R f (hmul (hL _ rfl rfl) (hL _ rfl rfl)) (hmul (hL _ rfl rfl) (hL _ rfl rfl))
      · exact p1AVal_sub_zero R f (hmul (hL _ rfl rfl) (hL _ rfl rfl)) (hmul (hL _ rfl rfl) (hL _ rfl rfl))
      · exact p1AVal_sub_zero R f (hmul (hL _ rfl rfl) (hL _ rfl rfl)) (hmul (hL _ rfl rfl) (hL _ rfl rfl))
      · exact hmul (hL _ rfl rfl) (hL _ rfl rfl)
    | qR w k =>
      fin_cases w <;> fin_cases k <;>
        exact p1AVal_sub_zero R f (hmul (hL _ rfl rfl) (hL _ rfl rfl)) (hmul (hL _ rfl rfl) (hL _ rfl rfl))
    | rel1 k =>
      fin_cases k
      all_goals exact hmul (hmul (hL _ rfl rfl) (hL _ rfl rfl)) (hL _ rfl rfl)
    | rel1S k =>
      fin_cases k
      · exact p1AVal_sub_zero R f
          (hmul (hL _ rfl rfl) (hL _ rfl rfl))
          (p1AVal_add_zero R f
            (hmul (hL _ rfl rfl) (hL _ rfl rfl))
            (hmul (hmul (hL _ rfl rfl) (hL _ rfl rfl)) (hL _ rfl rfl)))
      · exact p1AVal_sub_zero R f
          (p1AVal_sub_zero R f
            (hmul (hL _ rfl rfl) (hL _ rfl rfl))
            (hmul (hL _ rfl rfl) (hL _ rfl rfl)))
          (p1AVal_add_zero R f
            (p1AVal_neg_zero R f (hmul (hL _ rfl rfl) (hL _ rfl rfl)))
            (hmul (hmul (hL _ rfl rfl) (hL _ rfl rfl)) (hL _ rfl rfl)))
      · exact p1AVal_sub_zero R f
          (p1AVal_sub_zero R f
            (hmul (hL _ rfl rfl) (hL _ rfl rfl))
            (hmul (hL _ rfl rfl) (hL _ rfl rfl)))
          (p1AVal_add_zero R f
            (p1AVal_neg_zero R f (hmul (hL _ rfl rfl) (hL _ rfl rfl)))
            (hmul (hmul (hL _ rfl rfl) (hL _ rfl rfl)) (hL _ rfl rfl)))
      · exact p1AVal_sub_zero R f
          (hmul (hL _ rfl rfl) (hL _ rfl rfl))
          (p1AVal_add_zero R f
            (p1AVal_add_zero R f
              (p1AVal_neg_zero R f (hmul (hL _ rfl rfl) (hL _ rfl rfl)))
              (hmul (hmul (hL _ rfl rfl) (hL _ rfl rfl)) (hL _ rfl rfl)))
            (hmul (hmul (hL _ rfl rfl) (hL _ rfl rfl)) (hL _ rfl rfl)))
    | rel2 => exact False.elim (hne rfl)
    | rel2S =>
      refine p1AVal_sub_zero R f
        (p1AVal_sub_zero R f (hmul (hmul (hL _ rfl rfl) (hL _ rfl rfl)) (hL _ rfl rfl))
          (hmul (hmul (hL _ rfl rfl) (hL _ rfl rfl)) (hL _ rfl rfl)))
        (p1AVal_sub_zero R f
          (p1AVal_add_zero R f
            (htele3 _ _ _ _ _ (fun _ ↦ hL _ rfl rfl) (fun _ ↦ hL _ rfl rfl) (hL _ rfl rfl)
              (fun _ ↦ hL _ rfl rfl) (fun _ ↦ hL _ rfl rfl))
            (htele3 _ _ _ _ _ (fun _ ↦ hL _ rfl rfl) (fun _ ↦ hL _ rfl rfl) (hL _ rfl rfl)
              (fun _ ↦ hL _ rfl rfl) (fun _ ↦ hL _ rfl rfl)))
          (p1AVal_sub_zero R f
            (p1AVal_sub_zero R f
              (p1AVal_sub_zero R f
                (p1AVal_sub_zero R f
                  (hcR_term4 0 _ _ _) (hcR_term4 4 _ _ _))
                (p1AVal_add_zero R f (hcR_term4 1 _ _ _)
                  (hmul (hmul (hmul (hL _ rfl rfl) (hL _ rfl rfl)) (hL _ rfl rfl)) (hvzR 0))))
              (p1AVal_add_zero R f (hcR_term4 2 _ _ _)
                (hmul (hmul (hmul (hL _ rfl rfl) (hL _ rfl rfl)) (hL _ rfl rfl)) (hvzR 1))))
            (p1AVal_add_zero R f (hcR_term4 3 _ _ _)
              (hmul (hmul (hmul (hL _ rfl rfl) (hL _ rfl rfl)) (hL _ rfl rfl)) (hvzR 2)))))
    | eta => exfalso; simp [P1Label.isPin] at hl0
    | _ => exfalso; simp [labelLayer] at hl2

/-- On `P_i(1)` (degree 0 `< r1Dim0_3 i` or degree 1), `δGLam` vanishes on `.rel2` because `c|_{P_i(1)} = 0`! -/
private lemma p1AVal_d_layerAB_rel2_P_zero (i j : ℕ) (lam : Fin (i + j) → R)
    (x : (graphRaw R i).Carrier)
    (hxO : ∀ k : Fin 4, (x 3).1 ⟨r1Dim0_3 i + k.1, by cases i with | zero => simp [graphDim0, r1Dim0_3]; omega | succ i => cases i with | zero => simp [graphDim0, r1Dim0_3]; omega | succ i => cases i with | zero => simp [graphDim0, r1Dim0_3]; omega | succ _ => simp [graphDim0, r1Dim0_3]⟩ = 0)
    (hxdeg : x ∈ (graphRaw R i).degSub 0 ∨ x ∈ (graphRaw R i).degSub 1) :
    p1AVal (p1VarD (layerABToP1Var R i j 1 (abLam R i j lam))) (ar2 R) x = 0 := by
  let f := layerABToP1Var R i j 1 (abLam R i j lam)
  have hV : p1VVal f = 0 := p1VVal_layerAB_zero R (abLam R i j lam)
  have hL : ∀ (m : P1Label) (hm0 : m.isPin = false), labelLayer m = 2 →
      ∀ y, p1AVal f (pA R (withPin := false) m hm0) y = 0 :=
    fun m hm0 hm2 ↦ p1AVal_layerAB_ne3 R (abLam R i j lam) m hm0 (by omega)
  have hmul : ∀ {a b : pathAlgebra R (P1V false)},
      (∀ y, p1AVal f a y = 0) → (∀ y, p1AVal f b y = 0) → ∀ y, p1AVal f (a * b) y = 0 :=
    fun ha hb ↦ p1AVal_mul_zero_of_both R f ha hb
  have hdot3 : ∀ (φ ψ : Fin 3 → pathAlgebra R (P1V false)) (s_ : pathAlgebra R (P1V false)),
      (∀ k y, p1AVal f (φ k) y = 0) → (∀ y, p1AVal f s_ y = 0) → (∀ k y, p1AVal f (ψ k) y = 0) →
      ∀ y, p1AVal f (dot3 R φ s_ ψ) y = 0 :=
    fun φ ψ s_ hφ hs hψ ↦
      p1AVal_add_zero R f
        (p1AVal_add_zero R f (hmul (hmul (hφ 0) hs) (hψ 0)) (hmul (hmul (hφ 1) hs) (hψ 1)))
        (hmul (hmul (hφ 2) hs) (hψ 2))
  have hc_act : ∀ k : Fin 4, ((graphRaw R i).action false (ac R k)).unop x = 0 := by
    intro k
    change ((graphRaw R i).action false (ofArrow (k := R) (Q := P1V false)
      (mkA (withPin := false) (.c k) rfl))).unop x = 0
    rw [(graphRaw R i).action_ofArrow]
    funext w
    change (graphRaw R i).labelEnd (.c k) x w = 0
    by_cases hw : w = 4
    · subst hw; rw [(graphRaw R i).labelEnd_apply_self]
      change ((fun _ ↦ (x 3).1 _), (0 : Fin 0 → R)) = 0
      refine Prod.ext (funext fun _ ↦ hxO k) (funext fun r ↦ r.elim0)
    · rw [(graphRaw R i).labelEnd_apply_ne hw]
  have hc_term : ∀ k : Fin 4, p1AVal f (ac R k * at_ R * aV R k) x = 0 := by
    intro k
    rw [mul_assoc, p1AVal_mul_path, hc_act k, map_zero, hL (.c k) rfl rfl x, map_zero, add_zero]
  have hbdry : p1AVal f (liftDerivation R (p1DiagDeg (withPin := false)) (p1DiagBoundary R) (ar2 R)) x = 0 := by
    change p1AVal f (liftDerivation R (p1DiagDeg (withPin := false)) (p1DiagBoundary R)
      (ofArrow (k := R) (Q := P1V false) (mkA (withPin := false) .rel2 rfl))) x = 0
    rw [liftDerivation_ofArrow R _ _ (p1DiagBoundary_right R)]
    change p1AVal f (dot3 R (aa R) (at_ R) (aq0 R) + dot3 R (ab R) (at_ R) (aq1 R) -
      dot4 R (ac R) (at_ R) (aV R)) x = 0
    rw [p1AVal_sub_path, p1AVal_add_path,
      hdot3 _ _ _ (fun _ ↦ hL _ rfl rfl) (hL _ rfl rfl) (fun _ ↦ hL _ rfl rfl),
      hdot3 _ _ _ (fun _ ↦ hL _ rfl rfl) (hL _ rfl rfl) (fun _ ↦ hL _ rfl rfl)]
    dsimp only [dot4]
    rw [p1AVal_add_path, p1AVal_add_path, p1AVal_add_path, hc_term 0, hc_term 1, hc_term 2, hc_term 3]
    simp
  rcases hxdeg with hx0 | hx1
  · rw [p1AVal_d f (ar2 R) hx0, hV, LinearMap.zero_apply, LinearMap.zero_apply, map_zero, sub_self,
      zero_add, hbdry, smul_zero, smul_zero]
  · rw [p1AVal_d f (ar2 R) hx1, hV, LinearMap.zero_apply, LinearMap.zero_apply, map_zero, sub_self,
      zero_add, hbdry, smul_zero, smul_zero]

/-- Abstract unpacking of `(gRawToBlocksEquiv R i j (1 + 1)).symm ((0, ((r, 0), 0)), (0, 0))` for an opaque `r`. -/
private lemma gRawToBlocksEquiv_symm_rel2O (i j : ℕ)
    (r : (SDR.twoTermComplex (R := R) (2 + 0 - 0) (kronBilinOp R (.poly 3) (.poly (j + 3)))).X (1 + 1)) :
    let eRel2O := packKronBilin R (.poly 3) (.poly (j + 3)) 2 (-1) (-2) (1 + 1) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) (by omega)
    (gRawToBlocksEquiv R i j (1 + 1)).symm ((0, ((r, 0), 0)), (0, 0)) =
      ((((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), 0),
       ((0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
        ((hom2SplitDom0 R (r1Dim0_3 i) 4 (graphDim1 i 3) (j + 3) 0 (-1 + ((1 + 1) - 1))).symm (0, (eRel2O.symm r).1),
         (hom2SplitDom0 R (r1Dim0_2 i) 3 (graphDim1 i 2) (j + 4) 0 (-2 + ((1 + 1) - 1))).symm (0, (eRel2O.symm r).2)))) := by
  intro eRel2O
  dsimp only [gRawToBlocksEquiv, LinearEquiv.symm_trans_apply, LinearEquiv.prodCongr_symm,
    LinearEquiv.prodCongr_apply, Prod.map_apply]
  dsimp only [gRawSplitEquiv, LinearEquiv.coe_symm_mk]
  simp only [map_zero, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply]
  refine Prod.ext (Prod.ext rfl (Prod.ext (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)) rfl))
    (Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_)
      (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl rfl))))))))
  · exact map_zero _
  · exact map_zero _
  · exact map_zero _
  · exact map_zero _
  · exact map_zero _
  · exact map_zero _
  · funext _; exact map_zero _
  · funext _; exact map_zero _
  · funext _; exact map_zero _
  · funext _; exact map_zero _
  · funext _; exact map_zero _
  · funext _; exact map_zero _

/-- `δGLam` lives purely in the `rel2_O` block of `gOdomComplex` (with `t = 0, e = 0`)! -/
lemma δGLam_eq_gBlocksELift (i j : ℕ) (lam : Fin (i + j) → R) :
    δGLam R i j lam = gBlocksELift R i j (1 + 1) ((0, ((r2OLam R i j lam, 0), 0)), (0, 0)) 0 := by
  let f := layerABToP1Var R i j 1 (abLam R i j lam)
  have hHom2_two : ∀ {a0 a1 b0 b1 : ℕ} (h : Hom2 R a0 a1 b0 b1 (1 + 1)), h = 0 := fun h ↦
    Hom2.ext (funext fun p ↦ by exfalso; have := p.down; omega)
      (funext fun p ↦ by exfalso; have := p.down; omega)
      (funext fun p ↦ by exfalso; have := p.down; omega)
      (funext fun p ↦ by exfalso; have := p.down; omega)
  have hAVal_zero : ∀ (l : P1Label) (hl0 : l.isPin = false) (hl2 : labelLayer l = 2),
      l ≠ .rel2 → (δGLam R i j lam).2 ⟨⟨l, hl0⟩, hl2⟩ = 0 := by
    intro l hl0 hl2 hne
    have hpa := p1AVal_d_layerAB_layerG_zero R i j lam l hl0 hl2 hne
    apply hom2_eq_zero_of_toLM_eq_zero
    apply LinearMap.ext; intro v
    have hcomp : ((δGLam R i j lam).2 ⟨⟨l, hl0⟩, hl2⟩).toLM v =
        p1AVal (p1VarD f) (pA R (withPin := false) l hl0) (singleV R (graphRaw R i) l.tgt v) l.src :=
      p1VarToCoord_snd_toLM R (p1VarD f) l hl0 v
    rw [hcomp, hpa]; rfl
  apply (layerGSplitEEquiv R i j (1 + 1)).injective
  rw [gBlocksELift, (layerGSplitEEquiv R i j (1 + 1)).apply_symm_apply]
  refine Prod.ext ?_ (funext fun h ↦ by exfalso; have := h.down; omega)
  apply (gCoreSplitTEquiv R i j (1 + 1)).injective
  rw [(gCoreSplitTEquiv R i j (1 + 1)).apply_symm_apply]
  refine Prod.ext ?_ ?_
  · let xNoT := (gCoreSplitTEquiv R i j (1 + 1) ((layerGSplitEEquiv R i j (1 + 1) (δGLam R i j lam)).1)).1
    have hV0 : ∀ w : { w : Fin 8 // w ≠ 5 }, xNoT.1 w = 0 := fun w ↦ hHom2_two _
    have hA0 : ∀ (l : P1Label) (hl0 : l.isPin = false) (hl2 : labelLayer l = 2)
        (hg : l ≠ .g) (ht : l ≠ .t), l ≠ .rel2 →
        xNoT.2 ⟨⟨⟨⟨l, hl0⟩, hl2⟩, hg⟩, ht⟩ = 0 := fun l hl0 hl2 _ _ hne ↦ hAVal_zero l hl0 hl2 hne
    have hrel2P : (hom2SplitDom0 R (r1Dim0_3 i) 4 (graphDim1 i 3) (j + 3) 0 (-1 + ((1 + 1) - 1))
        (xNoT.2 ⟨⟨⟨⟨.rel2, rfl⟩, rfl⟩, by intro h; cases h⟩, by intro h; cases h⟩)).1 = 0 := by
      apply hom2_eq_zero_of_toLM_eq_zero
      apply LinearMap.ext; intro v
      rw [(hom2SplitDom0_toLM R _).1]
      have hcomp : ∀ u, (xNoT.2 ⟨⟨⟨⟨.rel2, rfl⟩, rfl⟩, by intro h; cases h⟩, by intro h; cases h⟩).toLM u =
          p1AVal (p1VarD f) (ar2 R) (singleV R (graphRaw R i) 3 u) 6 := fun u ↦
        p1VarToCoord_snd_toLM R (p1VarD f) .rel2 rfl u
      rw [hcomp]
      let u0 : (Fin (r1Dim0_3 i + 4) → R) × (Fin (graphDim1 i 3) → R) :=
        (fun t ↦ if h : t.1 < r1Dim0_3 i then v.1 ⟨t.1, h⟩ else 0, 0)
      let u1 : (Fin (r1Dim0_3 i + 4) → R) × (Fin (graphDim1 i 3) → R) := (0, v.2)
      have hsplit : leftSumPair R v = u0 + u1 :=
        Prod.ext (funext fun _ ↦ (add_zero _).symm) (funext fun _ ↦ (zero_add _).symm)
      rw [hsplit, map_add, map_add, Pi.add_apply]
      have hu0_mem : singleV R (graphRaw R i) 3 u0 ∈ (graphRaw R i).degSub 0 := fun w ↦ by
        by_cases hw : w = 3
        · subst hw; rw [singleV_apply_self]
        · rw [singleV_apply_ne R _ hw]; rfl
      have hu1_mem : singleV R (graphRaw R i) 3 u1 ∈ (graphRaw R i).degSub 1 := by
        change ∀ w, (singleV R (graphRaw R i) 3 u1 w).1 = 0
        intro w
        by_cases hw : w = 3
        · subst hw; rw [singleV_apply_self]
        · rw [singleV_apply_ne R _ hw]; rfl
      have h0 : p1AVal (p1VarD f) (ar2 R) (singleV R (graphRaw R i) 3 u0) = 0 :=
        p1AVal_d_layerAB_rel2_P_zero R i j lam _ (fun k ↦ by
          rw [singleV_apply_self]
          exact dite_eq_right_iff.mpr (fun h ↦ by dsimp only at h; omega)) (Or.inl hu0_mem)
      have h1 : p1AVal (p1VarD f) (ar2 R) (singleV R (graphRaw R i) 3 u1) = 0 :=
        p1AVal_d_layerAB_rel2_P_zero R i j lam _ (fun k ↦ by
          rw [singleV_apply_self]; rfl) (Or.inr hu1_mem)
      rw [h0, h1]; simp
    apply (gNoTUnpackEquiv R i j (1 + 1)).injective
    have hsymm_unpack : gNoTUnpackEquiv R i j (1 + 1)
        ((gNoTToBlocksEquiv R i j (1 + 1)).symm ((0, ((r2OLam R i j lam, 0), 0)), (0, 0))) =
        (gRawToBlocksEquiv R i j (1 + 1)).symm ((0, ((r2OLam R i j lam, 0), 0)), (0, 0)) := by
      dsimp only [gNoTToBlocksEquiv, LinearEquiv.symm_trans_apply]
      exact (gNoTUnpackEquiv R i j (1 + 1)).apply_symm_apply _
    change gNoTUnpackEquiv R i j (1 + 1) xNoT = _
    rw [hsymm_unpack, gRawToBlocksEquiv_symm_rel2O]
    let eRel2O := packKronBilin R (.poly 3) (.poly (j + 3)) 2 (-1) (-2) (1 + 1) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) (by omega)
    let r2O_raw : Hom2 R 4 0 (j + 3) 0 (-1 + ((1 + 1) - 1)) × Hom2 R 3 0 (j + 4) 0 (-2 + ((1 + 1) - 1)) :=
      ((hom2SplitDom0 R (r1Dim0_3 i) 4 (graphDim1 i 3) (j + 3) 0 (-1 + ((1 + 1) - 1))
          (xNoT.2 ⟨⟨⟨⟨.rel2, rfl⟩, rfl⟩, by intro h; cases h⟩, by intro h; cases h⟩)).2,
       (hom2SplitDom0 R (r1Dim0_2 i) 3 (graphDim1 i 2) (j + 4) 0 (-2 + ((1 + 1) - 1))
          (xNoT.2 ⟨⟨⟨⟨.rel2S, rfl⟩, rfl⟩, by intro h; cases h⟩, by intro h; cases h⟩)).2)
    have hr2OLam_def : r2OLam R i j lam = eRel2O r2O_raw := rfl
    have hr2O_eq : eRel2O.symm (r2OLam R i j lam) = r2O_raw := by
      rw [hr2OLam_def, eRel2O.symm_apply_apply]
    have hr2O_snd : (eRel2O.symm (r2OLam R i j lam)).2 = 0 := by
      rw [hr2O_eq]
      dsimp only [r2O_raw]
      rw [hA0 .rel2S rfl rfl (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), map_zero]; rfl
    have hr2_reconstruct : (hom2SplitDom0 R (r1Dim0_3 i) 4 (graphDim1 i 3) (j + 3) 0 (-1 + ((1 + 1) - 1))).symm
        (0, (eRel2O.symm (r2OLam R i j lam)).1) =
        xNoT.2 ⟨⟨⟨⟨.rel2, rfl⟩, rfl⟩, by intro h; cases h⟩, by intro h; cases h⟩ := by
      rw [hr2O_eq]
      dsimp only [r2O_raw]
      rw [← hrel2P]
      exact (hom2SplitDom0 R (r1Dim0_3 i) 4 (graphDim1 i 3) (j + 3) 0 (-1 + ((1 + 1) - 1))).symm_apply_apply _
    have hr2S_reconstruct : (hom2SplitDom0 R (r1Dim0_2 i) 3 (graphDim1 i 2) (j + 4) 0 (-2 + ((1 + 1) - 1))).symm
        (0, (eRel2O.symm (r2OLam R i j lam)).2) = 0 := by
      rw [hr2O_snd]; exact map_zero _
    refine Prod.ext
      (Prod.ext (Prod.ext (Prod.ext (hV0 _) (hV0 _)) (Prod.ext (hA0 _ rfl rfl (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)) (hA0 _ rfl rfl (by intro h; cases h) (by intro h; cases h) (by intro h; cases h))))
        (Prod.ext (Prod.ext (Prod.ext (hV0 _) (hV0 _)) (Prod.ext (hA0 _ rfl rfl (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)) (hA0 _ rfl rfl (by intro h; cases h) (by intro h; cases h) (by intro h; cases h))))
          (Prod.ext (Prod.ext (Prod.ext (hV0 _) (hV0 _)) (Prod.ext (hA0 _ rfl rfl (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)) (hA0 _ rfl rfl (by intro h; cases h) (by intro h; cases h) (by intro h; cases h))))
            (hV0 _))))
      (Prod.ext (Prod.ext (hA0 _ rfl rfl (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)) (hA0 _ rfl rfl (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)))
        (Prod.ext (Prod.ext (funext fun k ↦ hA0 _ rfl rfl (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)) (funext fun k ↦ hA0 _ rfl rfl (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)))
          (Prod.ext (Prod.ext (funext fun k ↦ hA0 _ rfl rfl (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)) (funext fun k ↦ hA0 _ rfl rfl (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)))
            (Prod.ext (Prod.ext (funext fun k ↦ hA0 _ rfl rfl (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)) (funext fun k ↦ hA0 _ rfl rfl (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)))
              (Prod.ext (Prod.ext (funext fun k ↦ hA0 _ rfl rfl (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)) (funext fun k ↦ hA0 _ rfl rfl (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)))
                (Prod.ext (Prod.ext (funext fun k ↦ hA0 _ rfl rfl (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)) (funext fun k ↦ hA0 _ rfl rfl (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)))
                  (Prod.ext (Prod.ext (funext fun k ↦ hA0 _ rfl rfl (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)) (funext fun k ↦ hA0 _ rfl rfl (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)))
                    (Prod.ext hr2_reconstruct.symm ((hA0 _ rfl rfl (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)).trans hr2S_reconstruct.symm)))))))))
  · exact Prod.ext (funext fun h ↦ by exfalso; have := h.down; omega)
      (funext fun h ↦ by exfalso; have := h.down; omega)

/-- Explicit evaluation of `(r2OLam R i j lam).1 ⟨rfl⟩ u v`:
equals `+ V (v - u)` (where `V r = P r` for `r < j`, `P = finRevFunEquiv lam`)! -/
lemma r2OLam_eval (i j : ℕ) (lam : Fin (i + j) → R) (u : Fin 4) (v : Fin (j + 3)) :
    (r2OLam R i j lam).1 ⟨rfl⟩ u v =
      if h : u.1 ≤ v.1 ∧ v.1 < u.1 + j then
        finRevFunEquiv R (i + j) lam ⟨v.1 - u.1, by omega⟩
      else 0 := by
  let f := layerABToP1Var R i j 1 (abLam R i j lam)
  have hV : p1VVal f = 0 := p1VVal_layerAB_zero R (abLam R i j lam)
  have hL : ∀ (m : P1Label) (hm0 : m.isPin = false), labelLayer m = 2 →
      ∀ y, p1AVal f (pA R (withPin := false) m hm0) y = 0 :=
    fun m hm0 hm2 ↦ p1AVal_layerAB_ne3 R (abLam R i j lam) m hm0 (by omega)
  have hmul : ∀ {a b : pathAlgebra R (P1V false)},
      (∀ y, p1AVal f a y = 0) → (∀ y, p1AVal f b y = 0) → ∀ y, p1AVal f (a * b) y = 0 :=
    fun ha hb ↦ p1AVal_mul_zero_of_both R f ha hb
  have hdot3 : ∀ (φ ψ : Fin 3 → pathAlgebra R (P1V false)) (s_ : pathAlgebra R (P1V false)),
      (∀ k y, p1AVal f (φ k) y = 0) → (∀ y, p1AVal f s_ y = 0) → (∀ k y, p1AVal f (ψ k) y = 0) →
      ∀ y, p1AVal f (dot3 R φ s_ ψ) y = 0 :=
    fun φ ψ s_ hφ hs hψ ↦
      p1AVal_add_zero R f
        (p1AVal_add_zero R f (hmul (hmul (hφ 0) hs) (hψ 0)) (hmul (hmul (hφ 1) hs) (hψ 1)))
        (hmul (hmul (hφ 2) hs) (hψ 2))
  have hstep : (r2OLam R i j lam).1 ⟨rfl⟩ u v = (p1AVal (p1VarD f) (ar2 R) (oSrcVec R i u) 6).1 v := by
    change qTgtEval R j (p1AVal (p1VarD f) (ar2 R) (oSrcVec R i u)) v = _
    rfl
  have ho_mem : oSrcVec R i u ∈ (graphRaw R i).degSub 0 := fun w ↦ by
    by_cases hw : w = 3
    · subst hw; dsimp only [oSrcVec]; rw [singleV_apply_self]; rfl
    · dsimp only [oSrcVec]; rw [singleV_apply_ne R _ hw]; rfl
  rw [hstep, p1AVal_d f (ar2 R) ho_mem, hV]
  simp only [LinearMap.zero_apply, map_zero, sub_self, zero_add]
  change (DifferentialGraded.gradedSign R 1 •
    ((0 : ℤ).negOnePow • p1AVal f (liftDerivation R (p1DiagDeg (withPin := false)) (p1DiagBoundary R)
      (ofArrow (k := R) (Q := P1V false) (mkA (withPin := false) .rel2 rfl))) (oSrcVec R i u)) 6).1 v = _
  rw [liftDerivation_ofArrow R _ _ (p1DiagBoundary_right R)]
  change (DifferentialGraded.gradedSign R 1 •
    ((0 : ℤ).negOnePow • p1AVal f (dot3 R (aa R) (at_ R) (aq0 R) + dot3 R (ab R) (at_ R) (aq1 R) -
      dot4 R (ac R) (at_ R) (aV R)) (oSrcVec R i u)) 6).1 v = _
  rw [p1AVal_sub_path, p1AVal_add_path,
    hdot3 _ _ _ (fun _ ↦ hL _ rfl rfl) (hL _ rfl rfl) (fun _ ↦ hL _ rfl rfl),
    hdot3 _ _ _ (fun _ ↦ hL _ rfl rfl) (hL _ rfl rfl) (fun _ ↦ hL _ rfl rfl),
    add_zero, zero_sub]
  have hgs : DifferentialGraded.gradedSign R 1 = (-1 : R) := by
    simp [DifferentialGraded.gradedSign]
  have hneg0 : ((0 : ℤ).negOnePow : ℤˣ) = 1 := rfl
  rw [hneg0, one_smul, hgs]
  simp only [Pi.smul_apply, Prod.smul_fst, Pi.neg_apply, Prod.fst_neg, smul_eq_mul, neg_one_mul, neg_neg]
  have hterm : ∀ k : Fin 4,
      (p1AVal f (ac R k * at_ R * aV R k) (oSrcVec R i u) 6).1 v =
        if k = u then
          if h : u.1 ≤ v.1 ∧ v.1 < u.1 + j then
            finRevFunEquiv R (i + j) lam ⟨v.1 - u.1, by omega⟩
          else 0
        else 0 := by
    intro k
    rw [p1AVal_mul_path, hmul (hL (.c k) rfl rfl) (hL .t rfl rfl), map_zero, add_zero]
    have hact : ((graphRaw R i).action false (ac R k * at_ R)).unop (oSrcVec R i u) =
        if k = u then singleV R (graphRaw R i) 5 (Pi.single 0 1, 0) else 0 := by
      rw [map_mul, MulOpposite.unop_mul]
      have hc : ((graphRaw R i).action false (ac R k)).unop (oSrcVec R i u) =
          if k = u then singleV R (graphRaw R i) 4 (Pi.single 0 1, 0) else 0 := by
        change ((graphRaw R i).action false (ofArrow (k := R) (Q := P1V false)
          (mkA (withPin := false) (.c k) rfl))).unop (oSrcVec R i u) = _
        rw [(graphRaw R i).action_ofArrow]
        funext w
        change (graphRaw R i).labelEnd (.c k) (oSrcVec R i u) w = _
        by_cases hw : w = 4
        · subst hw; rw [(graphRaw R i).labelEnd_apply_self]
          by_cases hku : k = u
          · subst hku; simp only [↓reduceIte]
            refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0)
            fin_cases r
            dsimp only [oSrcVec, graphAct00, mkLM, LinearMap.coe_mk, AddHom.coe_mk]
            rw [singleV_apply_self, singleV_apply_self]
            dsimp only [rightSumPair]
            simp only [↓reduceDIte, finSplitEquiv, LinearEquiv.coe_symm_mk,
              show ¬ (r1Dim0_3 i + k.1 < r1Dim0_3 i) by omega, Nat.add_sub_cancel_left,
              Pi.single_apply, Fin.ext_iff, Fin.val_zero, ↓reduceIte]
          · simp only [hku, ↓reduceIte, Pi.zero_apply]
            refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0)
            fin_cases r
            dsimp only [oSrcVec, graphAct00, mkLM, LinearMap.coe_mk, AddHom.coe_mk]
            rw [singleV_apply_self]
            dsimp only [rightSumPair]
            simp only [↓reduceDIte, finSplitEquiv, LinearEquiv.coe_symm_mk,
              show ¬ (r1Dim0_3 i + k.1 < r1Dim0_3 i) by omega, Nat.add_sub_cancel_left,
              Pi.single_apply, Fin.ext_iff]
            exact ite_eq_right_iff.mpr (fun h ↦ False.elim (hku (Fin.ext h)))
        · rw [(graphRaw R i).labelEnd_apply_ne hw]
          by_cases hku : k = u
          · simp [hku, singleV, hw]
          · simp [hku]
      change ((graphRaw R i).action false (at_ R)).unop
        (((graphRaw R i).action false (ac R k)).unop (oSrcVec R i u)) = _
      rw [hc]
      by_cases hku : k = u
      · simp only [hku, ↓reduceIte]
        change ((graphRaw R i).action false (ofArrow (k := R) (Q := P1V false)
          (mkA (withPin := false) .t rfl))).unop _ = _
        rw [(graphRaw R i).action_ofArrow]
        funext w
        change (graphRaw R i).labelEnd .t (singleV R (graphRaw R i) 4 (Pi.single 0 1, 0)) w = _
        by_cases hw : w = 5
        · subst hw; rw [(graphRaw R i).labelEnd_apply_self, singleV_apply_self]; rfl
        · rw [(graphRaw R i).labelEnd_apply_ne hw, singleV_apply_ne R _ hw]
      · simp only [hku, ↓reduceIte]; exact map_zero _
    rw [hact]
    by_cases hku : k = u
    · subst hku; simp only [↓reduceIte]
      have hvz := abSDR_i_vz R i j (finRevFunEquiv R (i + j) lam) 0 k v
      simp only [Fin.val_zero, ↓reduceIte] at hvz
      have hcoord : (p1AVal f (aV R k) (singleV R (graphRaw R i) 5 (Pi.single 0 1, 0)) 6).1 v =
          ((abLam R i j lam ⟨⟨.vz 0 k, rfl⟩, rfl⟩).f00 ⟨by norm_num⟩ (Pi.single 0 1)) v := by
        have h1 := p1AVal_coordToP1Var R i j 1
          ((fullCoordSplitEquiv R i j 1).symm (((0, 0), 0), abLam R i j lam)) (.vz 0 k) rfl
          (singleV R (graphRaw R i) 5 (Pi.single 0 1, 0))
        change (p1AVal (coordToP1Var R i j 1 ((fullCoordSplitEquiv R i j 1).symm (((0, 0), 0), abLam R i j lam)))
          (pA R (withPin := false) (.vz 0 k) rfl) (singleV R (graphRaw R i) 5 (Pi.single 0 1, 0)) 6).1 v = _
        rw [h1, singleV_apply_self, singleV_apply_self,
          fullCoordSplitEquiv_symm_snd_3 R (((0, 0), 0), abLam R i j lam) ⟨.vz 0 k, rfl⟩ rfl]
        rfl
      exact hcoord.trans hvz
    · simp only [hku, ↓reduceIte, map_zero]; rfl
  dsimp only [dot4]
  rw [p1AVal_add_path, p1AVal_add_path, p1AVal_add_path]
  change (p1AVal f (ac R 0 * at_ R * aV R 0) (oSrcVec R i u) 6).1 v +
      (p1AVal f (ac R 1 * at_ R * aV R 1) (oSrcVec R i u) 6).1 v +
      (p1AVal f (ac R 2 * at_ R * aV R 2) (oSrcVec R i u) 6).1 v +
      (p1AVal f (ac R 3 * at_ R * aV R 3) (oSrcVec R i u) 6).1 v = _
  rw [hterm 0, hterm 1, hterm 2, hterm 3]
  fin_cases u <;> simp

/-- Generic homotopy cancellation for an SDR onto `GradedComplex.zero R`. -/
private lemma sdr_d_neg_h_add_eq_zero {C : GradedComplex R}
    (S : SDR C (GradedComplex.zero R)) (x : C.X (1 + 1)) (hx : C.d (1 + 1) x = 0) :
    C.d (1 : ℤ) (-(S.h (1 + 1) x)) + x = 0 := by
  have hht := S.htpy (1 + 1) x
  have hcz : ∀ {s t : ℤ} (heq : s = t), C.cast heq 0 = 0 := fun heq ↦ by subst heq; rfl
  have h1 : C.cast (by omega : ((1 + 1 : ℤ) - 1) + 1 = 1 + 1) (C.d ((1 + 1) - 1) (S.h (1 + 1) x)) =
      C.d 1 (S.h (1 + 1) x) := rfl
  have h2 : C.cast (by omega : ((1 + 1 : ℤ) + 1) - 1 = 1 + 1) (S.h ((1 + 1) + 1) (C.d (1 + 1) x)) = 0 := by
    rw [hx, map_zero]; exact hcz _
  have hp0 : S.i (1 + 1) (S.p (1 + 1) x) = 0 := by
    have hp : S.p (1 + 1) x = (0 : (GradedComplex.zero R).X (1 + 1)) := rfl
    rw [hp, map_zero]
  rw [h1, h2, add_zero, hp0, sub_zero] at hht
  rw [map_neg, hht, neg_add_cancel]

/-- Generic `d ∘ i = 0` when the target differential vanishes. -/
private lemma sdr_d_i_of_zero {C H : GradedComplex R} (S : SDR C H)
    (s : ℤ) (u : H.X s) (hu : H.d s u = 0) :
    C.d s (S.i s u) = 0 := by
  rw [S.d_i s u, hu, map_zero]

/-- The `N`-layer component of `cocycleLam`: `- nSDR.h (1 + 1) δNLam`. -/
def nLam (i j : ℕ) (lam : Fin (i + j) → R) : LayerNX R i j 1 :=
  -((nSDR R i j).h (1 + 1) (δNLam R i j lam))

/-- The `rel2_O` input `((r2OLam, 0), 0)` in `(gOdomComplex R i j).X (1 + 1)`. -/
def r2OLamOdom (i j : ℕ) (lam : Fin (i + j) → R) : (gOdomComplex R i j).X (1 + 1) :=
  ((r2OLam R i j lam, 0), 0)

/-- The `G`-layer component of `cocycleLam`: `- gOdomSDR.h (1 + 1) (r2OLamOdom)` lifted via `gOdomLift`. -/
def gLam (i j : ℕ) (lam : Fin (i + j) → R) : LayerGX R i j 1 :=
  gOdomLift R i j 1 (-((gOdomSDR R i j).h (1 + 1) (r2OLamOdom R i j lam)))

/-- Sparse cocycle in `RestX R i j 1` representing `(0, lam, 0)`. -/
def cocycleLam (i j : ℕ) (lam : Fin (i + j) → R) : RestX R i j 1 :=
  ((nLam R i j lam, gLam R i j lam), abLam R i j lam)

lemma cocycleLam_d_zero (i j : ℕ) (lam : Fin (i + j) → R) :
    (restComplex R i j).d 1 (cocycleLam R i j lam) = 0 := by
  let P1 : (SDR.singleComplex (R := R) 1 (Fin (i + j) → R)).X 1 :=
    fun _ ↦ finRevFunEquiv R (i + j) lam
  have hab_d : (abComplex R i j).d 1 (abLam R i j lam) = 0 :=
    sdr_d_i_of_zero R (abSDR R i j) 1 P1 (funext fun h ↦ by exfalso; have := h.down; omega)
  have hanti := (splitRestAB R i j).hδ 1 (abLam R i j lam)
  have hrestAB_d : (splitRestAB R i j).dB 1 (abLam R i j lam) = 0 := by
    have hc := (restABQuotIso R i j).comm 1 (abLam R i j lam)
    have h0 : (abComplex R i j).d 1 ((restABQuotIso R i j).e 1 (abLam R i j lam)) = 0 := hab_d
    exact ((restABQuotIso R i j).e (1 + 1)).injective (hc.symm.trans (h0.trans (map_zero _).symm))
  rw [hrestAB_d, map_zero, add_zero] at hanti
  have hng_d2 : ((nComplex R i j).d (1 + 1) (δNLam R i j lam),
      (gComplex R i j).d (1 + 1) (δGLam R i j lam)) = 0 := by
    have hc := (ngProdIso R i j).comm (1 + 1) (δNLam R i j lam, δGLam R i j lam)
    have h2 : (ngComplex R i j).d (1 + 1) (δNLam R i j lam, δGLam R i j lam) = 0 := hanti
    rw [h2, map_zero] at hc
    exact hc
  have hdN2 : (nComplex R i j).d (1 + 1) (δNLam R i j lam) = 0 := congrArg Prod.fst hng_d2
  have hdG2 : (gComplex R i j).d (1 + 1) (δGLam R i j lam) = 0 := congrArg Prod.snd hng_d2
  -- Step 1: `d_N nLam + δNLam = 0` by `sdr_d_neg_h_add_eq_zero` on `nSDR`
  have hn_cancel : (nComplex R i j).d 1 (nLam R i j lam) + δNLam R i j lam = 0 :=
    sdr_d_neg_h_add_eq_zero R (nSDR R i j) (δNLam R i j lam) hdN2
  -- Step 2: `d_G gLam + δGLam = 0` by `sdr_d_neg_h_add_eq_zero` on `gOdomSDR` + `gOdomLift_d_eq`
  have hg_cancel : (gComplex R i j).d 1 (gLam R i j lam) + δGLam R i j lam = 0 := by
    have hδG : δGLam R i j lam = gOdomLift R i j (1 + 1) (r2OLamOdom R i j lam) :=
      δGLam_eq_gBlocksELift R i j lam
    have hx0_d : (gOdomComplex R i j).d (1 + 1) (r2OLamOdom R i j lam) = 0 := by
      have hlift := gOdomLift_d_eq R i j (1 + 1) (r2OLamOdom R i j lam)
      rw [← hδG, hdG2] at hlift
      have hzero_lift : gBlocksELift R i j 3 0 0 = 0 := by
        dsimp only [gBlocksELift]; rw [map_zero]
        change (layerGSplitEEquiv R i j 3).symm ((gCoreSplitTEquiv R i j 3).symm 0, 0) = 0
        rw [map_zero]; exact map_zero _
      have hinj : gBlocksELift R i j 3 ((0, (gOdomComplex R i j).d (1 + 1) (r2OLamOdom R i j lam)), (0, 0)) 0 =
          gBlocksELift R i j 3 0 0 := hlift.symm.trans hzero_lift.symm
      have h1 := (layerGSplitEEquiv R i j 3).symm.injective hinj
      have h2 := (gCoreSplitTEquiv R i j 3).symm.injective (congrArg Prod.fst h1)
      have h3 := (gNoTToBlocksEquiv R i j 3).symm.injective (congrArg Prod.fst h2)
      exact congrArg (fun b : GBlocksX R i j 3 ↦ b.1.2) h3
    have hOdom_cancel : (gOdomComplex R i j).d 1 (-((gOdomSDR R i j).h (1 + 1) (r2OLamOdom R i j lam))) +
        r2OLamOdom R i j lam = 0 :=
      sdr_d_neg_h_add_eq_zero R (gOdomSDR R i j) (r2OLamOdom R i j lam) hx0_d
    have hOdom_eq : (gOdomComplex R i j).d 1 (-((gOdomSDR R i j).h (1 + 1) (r2OLamOdom R i j lam))) =
        -(r2OLamOdom R i j lam) :=
      eq_neg_of_add_eq_zero_left hOdom_cancel
    have hdg : (gComplex R i j).d 1 (gLam R i j lam) =
        gOdomLift R i j (1 + 1) (-(r2OLamOdom R i j lam)) :=
      (gOdomLift_d_eq R i j 1 (-((gOdomSDR R i j).h (1 + 1) (r2OLamOdom R i j lam)))).trans
        (congrArg (gOdomLift R i j (1 + 1)) hOdom_eq)
    rw [hdg, gOdomLift_neg, ← hδG]
    exact neg_add_cancel (δGLam R i j lam)
  -- Step 3: combine into `(restComplex R i j).d 1 (cocycleLam R i j lam) = 0`!
  apply ((splitRestAB R i j).iso.e (1 + 1)).injective
  have hc := (splitRestAB R i j).iso.comm 1 (cocycleLam R i j lam)
  rw [← hc, map_zero]
  refine Prod.ext ?_ hrestAB_d
  let dNG : (ngComplex R i j).X (1 + 1) := (δNLam R i j lam, δGLam R i j lam)
  change (ngComplex R i j).d 1 (nLam R i j lam, gLam R i j lam) + dNG = 0
  apply ((ngProdIso R i j).e (1 + 1)).injective
  rw [map_add, ← (ngProdIso R i j).comm 1 (nLam R i j lam, gLam R i j lam), map_zero]
  exact Prod.ext hn_cancel hg_cancel

lemma cocycleLam_p_eq (i j : ℕ) (lam : Fin (i + j) → R) :
    (restSDR R i j).p 1 (cocycleLam R i j lam) = (0, fun _ ↦ (0, lam, 0)) := by
  refine Prod.ext (funext fun h ↦ by exfalso; have := h.down; omega) (funext fun h ↦ ?_)
  change ((restSDR R i j).p 1 (cocycleLam R i j lam)).2 ⟨rfl⟩ = (0, lam, 0)
  rw [cocycleLam, abLam, restSDR_p_deg1_ab_i]
  obtain ⟨hC, he⟩ := gSDR_p_deg1_blocksELift R i j
    ((0, -((gOdomSDR R i j).h (1 + 1) (r2OLamOdom R i j lam))), (0, 0)) 0
  rw [gLam, gOdomLift, hC, he]
  refine Prod.ext ?_ (Prod.ext rfl rfl)
  change (gQBlockSDR R i j).p 1 0 ⟨rfl⟩ = 0
  rw [map_zero]; rfl

/-! ## Section 5: Sparse Cocycle Family 3 — Polynomial `C` `(Pi.single k 1, 0, 0)` -/

/-- Target element `((0, Pi.single k 1), 0)` in `(gRedComplex R i j).X 1`. -/
def cocycleCTarget (i j : ℕ) (k : Fin (i + j + 1)) : (gRedComplex R i j).X 1 :=
  ((0, fun _ ↦ Pi.single k 1), 0)

/-- Cocycle in `RestX R i j 1` representing `(Pi.single k 1, 0, 0)`. -/
def cocycleC (i j : ℕ) (k : Fin (i + j + 1)) : RestX R i j 1 :=
  ((0, (gSDR R i j).i 1 (cocycleCTarget R i j k)), 0)

lemma cocycleC_d_zero (i j : ℕ) (k : Fin (i + j + 1)) :
    (restComplex R i j).d 1 (cocycleC R i j k) = 0 := by
  have hd1 : (gRedComplex R i j).d 1 (cocycleCTarget R i j k) = 0 :=
    Prod.ext (Prod.ext (funext fun h ↦ by exfalso; have := h.down; omega)
      (funext fun h ↦ by exfalso; have := h.down; omega))
      (funext fun h ↦ by exfalso; have := h.down; omega)
  have hg_d : (gComplex R i j).d 1 ((gSDR R i j).i 1 (cocycleCTarget R i j k)) = 0 :=
    sdr_d_i_of_zero R (gSDR R i j) 1 (cocycleCTarget R i j k) hd1
  have hng_d : (ngComplex R i j).d 1 (0, (gSDR R i j).i 1 (cocycleCTarget R i j k)) = 0 := by
    apply ((ngProdIso R i j).e (1 + 1)).injective
    rw [← (ngProdIso R i j).comm 1 (0, (gSDR R i j).i 1 (cocycleCTarget R i j k)), map_zero]
    have hnd0 : (nComplex R i j).d 1 0 = 0 := map_zero _
    exact Prod.ext hnd0 hg_d
  have hab_d : ((restComplex R i j).d 1 (cocycleC R i j k)).2 = 0 :=
    splitTwist_sub_zero R (splitRestAB R i j) 1 (0, (gSDR R i j).i 1 (cocycleCTarget R i j k))
  exact Prod.ext hng_d hab_d

lemma cocycleC_p_eq (i j : ℕ) (k : Fin (i + j + 1)) :
    (restSDR R i j).p 1 (cocycleC R i j k) = (0, fun _ ↦ (Pi.single k 1, 0, 0)) := by
  refine Prod.ext (funext fun h ↦ by exfalso; have := h.down; omega) (funext fun h ↦ ?_)
  have hr := restSDR_p_deg1_ab_zero R i j 0 ((gSDR R i j).i 1 (cocycleCTarget R i j k))
  have hpi : (gSDR R i j).p 1 ((gSDR R i j).i 1 (cocycleCTarget R i j k)) = cocycleCTarget R i j k :=
    (gSDR R i j).p_i 1 (cocycleCTarget R i j k)
  change ((restSDR R i j).p 1 (cocycleC R i j k)).2 ⟨rfl⟩ = (Pi.single k 1, 0, 0)
  rw [cocycleC, hr, hpi]
  rfl

end RestAssembly

end IntegralARC.ProjectiveLine
