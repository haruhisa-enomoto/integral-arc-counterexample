/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.SymBlocks

/-!
# Contraction of Layer 1 (`nComplex`, arrows `ν` and `rel3`)

Proves that `nComplex R i j` (`abv 2`, `abvR 2`, `rel3`, `rel3S`) is contractible over every
commutative ring `R` and every `i, j : ℕ`:

```
nSDR R i j : SDR (nComplex R i j) (GradedComplex.zero R)
```

by splitting `nComplex` into subcomplex `NRel3` (`rel3, rel3S`) and quotient `NAbv`
(`abv 2, abvR 2`), splitting `NAbv = NAbv_O ⊕ NAbv_P` along `R_i = P_i(1) ⊕ 𝒪(2)`, contracting
`NAbv_O` (`leftSymPolySDR 3 3`), retracting `NAbv_P` onto `singleComplex 1 (Fin (i + 1) → R)` and
`NRel3` onto `singleComplex 2 (Fin (i + 1) → R)`, and verifying that the induced connecting map
`Fin (i + 1) → R →ₗ[R] Fin (i + 1) → R` is `±id`.
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra DifferentialGraded
open scoped BigOperators

section LayerN

variable (R : Type) [CommRing R]

private lemma dif_tN {α : Sort*} {p : Prop} [Decidable p] (h : p) {a : p → α} {b : ¬ p → α} :
    (if hp : p then a hp else b hp) = a h := by split_ifs; rfl

private lemma dif_fN {α : Sort*} {p : Prop} [Decidable p] (h : ¬ p) {a : p → α} {b : ¬ p → α} :
    (if hp : p then a hp else b hp) = b h := by split_ifs; rfl

/-- Carrier of the `rel3, rel3S` subcomplex inside `nComplex`. -/
abbrev NRel3X (i j : ℕ) (s : ℤ) : Type :=
  (Fin 2 → AHom R i j ⟨.rel3 0, rfl⟩ s) × (Fin 3 → AHom R i j ⟨.rel3S 0, rfl⟩ s)

/-- Carrier of the `abv 2, abvR 2` quotient inside `nComplex`. -/
abbrev NAbvX (i j : ℕ) (s : ℤ) : Type :=
  (Fin 3 → AHom R i j ⟨.abv 2 0, rfl⟩ s) × (Fin 4 → AHom R i j ⟨.abvR 2 0, rfl⟩ s)

/-- Linear equivalence splitting `LayerNX` into `NRel3X × NAbvX`. -/
def layerNSplitEquiv (i j : ℕ) (s : ℤ) :
    LayerNX R i j s ≃ₗ[R] NRel3X R i j s × NAbvX R i j s where
  toFun f :=
    ((fun k ↦ f ⟨⟨.rel3 k, rfl⟩, rfl⟩, fun k ↦ f ⟨⟨.rel3S k, rfl⟩, rfl⟩),
     (fun k ↦ f ⟨⟨.abv 2 k, rfl⟩, rfl⟩, fun k ↦ f ⟨⟨.abvR 2 k, rfl⟩, rfl⟩))
  invFun p l :=
    match l with
    | ⟨⟨.rel3 k, _⟩, _⟩ => p.1.1 k
    | ⟨⟨.rel3S k, _⟩, _⟩ => p.1.2 k
    | ⟨⟨.abv w k, _⟩, h⟩ =>
      match w with
      | ⟨2, _⟩ => p.2.1 k
      | ⟨0, _⟩ => False.elim (by simp [labelLayer] at h)
      | ⟨1, _⟩ => False.elim (by simp [labelLayer] at h)
    | ⟨⟨.abvR w k, _⟩, h⟩ =>
      match w with
      | ⟨2, _⟩ => p.2.2 k
      | ⟨0, _⟩ => False.elim (by simp [labelLayer] at h)
      | ⟨1, _⟩ => False.elim (by simp [labelLayer] at h)
    | ⟨⟨.kron _ _, _⟩, h⟩ | ⟨⟨.h1, _⟩, h⟩ | ⟨⟨.h0, _⟩, h⟩ | ⟨⟨.iota1, _⟩, h⟩
    | ⟨⟨.iota00, _⟩, h⟩ | ⟨⟨.iota01, _⟩, h⟩ | ⟨⟨.iotaR0, _⟩, h⟩ | ⟨⟨.iotaRX, _⟩, h⟩
    | ⟨⟨.iotaRY, _⟩, h⟩ | ⟨⟨.c _, _⟩, h⟩ | ⟨⟨.cR _, _⟩, h⟩ | ⟨⟨.mn _, _⟩, h⟩
    | ⟨⟨.mnR _ _, _⟩, h⟩ | ⟨⟨.t, _⟩, h⟩ | ⟨⟨.g, _⟩, h⟩ | ⟨⟨.eta, _⟩, h⟩
    | ⟨⟨.q _ _, _⟩, h⟩ | ⟨⟨.qR _ _, _⟩, h⟩ | ⟨⟨.vz _ _, _⟩, h⟩ | ⟨⟨.vzR _ _, _⟩, h⟩
    | ⟨⟨.rel1 _, _⟩, h⟩ | ⟨⟨.rel1S _, _⟩, h⟩ | ⟨⟨.rel2, _⟩, h⟩ | ⟨⟨.rel2S, _⟩, h⟩
    | ⟨⟨.rel4 _, _⟩, h⟩ | ⟨⟨.rel4S _, _⟩, h⟩ | ⟨⟨.rel4U _, _⟩, h⟩ | ⟨⟨.rel4W, _⟩, h⟩
    | ⟨⟨.rel5 _, _⟩, h⟩ | ⟨⟨.rel5S _, _⟩, h⟩ | ⟨⟨.rel6 _, _⟩, h⟩ | ⟨⟨.rel6S _, _⟩, h⟩
    | ⟨⟨.rel7_1, _⟩, h⟩ | ⟨⟨.rel7_0, _⟩, h⟩ | ⟨⟨.rel7S _, _⟩, h⟩ =>
      False.elim (by simp [labelLayer] at h)
  left_inv f := by
    funext ⟨⟨l, hl0⟩, hl1⟩
    cases l with
    | rel3 k | rel3S k => rfl
    | abv w k =>
      fin_cases w
      · exfalso; simp [labelLayer] at hl1
      · exfalso; simp [labelLayer] at hl1
      · rfl
    | abvR w k =>
      fin_cases w
      · exfalso; simp [labelLayer] at hl1
      · exfalso; simp [labelLayer] at hl1
      · rfl
    | _ => exfalso; simp [labelLayer] at hl1
  right_inv p := Prod.ext (Prod.ext rfl rfl) (Prod.ext rfl rfl)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Embed an element of `LayerNX` into `P1Var0` (zero on all other layers and vertices). -/
def layerNToP1Var (i j : ℕ) (s : ℤ) (x : LayerNX R i j s) : P1Var0 R i j s :=
  ((p1VarCoordEquiv R i j s).trans (fullCoordSplitEquiv R i j s)).symm (((0, x), 0), 0)

lemma p1VVal_layerNToP1Var {i j : ℕ} {s : ℤ} (x : LayerNX R i j s) :
    p1VVal (layerNToP1Var R i j s x) = 0 := by
  apply LinearMap.ext; intro v; funext w
  change p1VVal (coordToP1Var R i j s ((fullCoordSplitEquiv R i j s).symm (((0, x), 0), 0))) v w = 0
  rw [p1VVal_coordToP1Var]
  change (0 : VHom R i j w s).toLM (v w) = 0
  rw [Hom2.toLM_zero, LinearMap.zero_apply]

lemma p1AVal_layerNToP1Var_of_layer1 {i j : ℕ} {s : ℤ} (x : LayerNX R i j s)
    (l : P1Label0) (hl1 : labelLayer l.1 = 1) (v : (graphRaw R i).Carrier) :
    p1AVal (layerNToP1Var R i j s x) (pA R (withPin := false) l.1 l.2) v =
      singleV R (graphRaw R j) l.1.src ((x ⟨l, hl1⟩).toLM (v l.1.tgt)) := by
  change p1AVal (coordToP1Var R i j s ((fullCoordSplitEquiv R i j s).symm (((0, x), 0), 0)))
    (pA R (withPin := false) l.1 l.2) v = _
  rw [p1AVal_coordToP1Var, fullCoordSplitEquiv_symm_snd_1 R (((0, x), 0), 0) l hl1]

lemma p1AVal_layerNToP1Var_of_ne1 {i j : ℕ} {s : ℤ} (x : LayerNX R i j s)
    (l : P1Label0) (hl : labelLayer l.1 ≠ 1) (v : (graphRaw R i).Carrier) :
    p1AVal (layerNToP1Var R i j s x) (pA R (withPin := false) l.1 l.2) v = 0 := by
  change p1AVal (coordToP1Var R i j s ((fullCoordSplitEquiv R i j s).symm (((0, x), 0), 0)))
    (pA R (withPin := false) l.1 l.2) v = 0
  rw [p1AVal_coordToP1Var]
  have hcoord : ((fullCoordSplitEquiv R i j s).symm (((0, x), 0), 0)).2 l = 0 := by
    by_cases h0 : labelLayer l.1 = 0
    · rw [fullCoordSplitEquiv_symm_snd_0 R _ l h0]; rfl
    · by_cases h2 : labelLayer l.1 = 2
      · rw [fullCoordSplitEquiv_symm_snd_2 R _ l h2]; rfl
      · have h3 : labelLayer l.1 = 3 := by
          apply Fin.ext
          have hlt := (labelLayer l.1).2
          have h0' : (labelLayer l.1).1 ≠ 0 := fun hv ↦ h0 (Fin.ext hv)
          have h1' : (labelLayer l.1).1 ≠ 1 := fun hv ↦ hl (Fin.ext hv)
          have h2' : (labelLayer l.1).1 ≠ 2 := fun hv ↦ h2 (Fin.ext hv)
          omega
        rw [fullCoordSplitEquiv_symm_snd_3 R _ l h3]; rfl
  rw [hcoord, Hom2.toLM_zero, LinearMap.zero_apply, map_zero]

/-- Split `nComplex R i j` into subcomplex `NRel3` and quotient `NAbv`. -/
def splitNSub (i j : ℕ) :
    SDR.SplitTwist (nComplex R i j) (NRel3X R i j) (NAbvX R i j) :=
  SDR.splitTwist (nComplex R i j) (NRel3X R i j) (NAbvX R i j)
    (layerNSplitEquiv R i j)
    (fun s a ↦ by
      set x : LayerNX R i j s := (layerNSplitEquiv R i j s).symm (a, 0)
      set f : P1Var0 R i j s := layerNToP1Var R i j s x
      have hav0 : ∀ k : Fin 3, ∀ v, p1AVal f (pA R (withPin := false) (.abv 2 k) rfl) v = 0 := by
        intro k v
        rw [p1AVal_layerNToP1Var_of_layer1 R x ⟨.abv 2 k, rfl⟩ rfl v]
        have hx0 : x ⟨⟨.abv 2 k, rfl⟩, rfl⟩ = 0 := rfl
        rw [hx0, Hom2.toLM_zero, LinearMap.zero_apply, map_zero]
      have hV0 : ∀ l : P1Label, ∀ v, (graphRaw R j).labelEnd l (p1VVal f v) =
          p1VVal f ((graphRaw R i).labelEnd l v) := fun _ _ ↦ by
        rw [p1VVal_layerNToP1Var]; simp
      refine Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_)
      · have hd0 : p1AVal (p1VarD f) (pA R (withPin := false) (.abv 2 k) rfl) = 0 :=
          p1AVal_d_eq_zero_of_v_and_bdry R f ⟨.abv 2 k, rfl⟩ (hV0 _)
            (fun v ↦ p1AVal_zero_path R f v)
        change Hom2.ofLM _ ((evalV R (graphRaw R j) 4).comp
          ((p1AVal (p1VarD f) (pA R (withPin := false) (.abv 2 k) rfl)).comp
            (singleV R (graphRaw R i) 3))) = 0
        rw [hd0, LinearMap.zero_comp, LinearMap.comp_zero, Hom2.ofLM_zero]
      · have hbd : ∀ v, p1AVal f (p1LabelBoundary R (withPin := false) (.abvR 2 k)) v = 0 := by
          have hr : ∀ (u : pathAlgebra R (P1V false)) (m : Fin 3),
              ∀ v, p1AVal f (u * pA R (withPin := false) (.abv 2 m) rfl) v = 0 :=
            fun u m ↦ p1AVal_mul_zero_of_right R f u (hav0 m)
              (action_unop_pA_eq_zero R j (.abv 2 m) rfl rfl)
          fin_cases k
          · exact hr _ 0
          · exact p1AVal_sub_zero R f (hr _ 0) (hr _ 1)
          · exact p1AVal_sub_zero R f (hr _ 1) (hr _ 2)
          · exact hr _ 2
        have hd0 : p1AVal (p1VarD f) (pA R (withPin := false) (.abvR 2 k) rfl) = 0 :=
          p1AVal_d_eq_zero_of_v_and_bdry R f ⟨.abvR 2 k, rfl⟩ (hV0 _) hbd
        change Hom2.ofLM _ ((evalV R (graphRaw R j) 4).comp
          ((p1AVal (p1VarD f) (pA R (withPin := false) (.abvR 2 k) rfl)).comp
            (singleV R (graphRaw R i) 2))) = 0
        rw [hd0, LinearMap.zero_comp, LinearMap.comp_zero, Hom2.ofLM_zero])

/-- Subcomplex `NRel3` (`rel3, rel3S`) of `nComplex`. -/
def nRel3Complex (i j : ℕ) : GradedComplex R :=
  ⟨NRel3X R i j, (splitNSub R i j).dA, (splitNSub R i j).hdA⟩

/-- Quotient complex `NAbv` (`abv 2, abvR 2`) of `nComplex`. -/
def nAbvComplex (i j : ℕ) : GradedComplex R :=
  ⟨NAbvX R i j, (splitNSub R i j).dB, (splitNSub R i j).hdB⟩

/-! ### Part 1: SDR for `nRel3Complex R i j` onto `singleComplex 2 (Fin (i + 1) → R)` -/

/-- Evaluate `nRel3Complex.d` on `rel3S k` (`f00`, for `i = 0, 1`). -/
private lemma nRel3_d_f00 (i j : ℕ) (hi : i = 0 ∨ i = 1) (a : NRel3X R i j 2)
    (k : Fin 3) (m : Fin (graphDim0 i 0)) :
    finLinEquiv R (graphDim0 i 0) (Fin 1 → R)
      ((((nRel3Complex R i j).d 2 a).2 k).f00 ⟨by norm_num⟩) m 0 =
    leftSymPolyOp R R 2 (graphDim0 i 0)
      (fun r j_ ↦ finLinEquiv R (graphDim0 i 1) (Fin 1 → R) ((a.1 r).f00 ⟨by norm_num⟩)
        (j_.cast (by rcases hi with rfl | rfl <;> rfl)) 0) k m := by
  set x : LayerNX R i j 2 := (layerNSplitEquiv R i j 2).symm (a, 0)
  set f : P1Var0 R i j 2 := layerNToP1Var R i j 2 x
  have hV0 : ∀ l : P1Label, ∀ v, (graphRaw R j).labelEnd l (p1VVal f v) =
      p1VVal f ((graphRaw R i).labelEnd l v) := fun _ _ ↦ by rw [p1VVal_layerNToP1Var]; simp
  have h0 : ∀ l : P1Label, (hl0 : l.isPin = false) →
      (l = .abv 2 0 ∨ l = .abv 2 1 ∨ l = .abv 2 2 ∨ l = .abvR 2 0 ∨ l = .abvR 2 1 ∨
       l = .abvR 2 2 ∨ l = .abvR 2 3 ∨ l = .mnR 0 false ∨ l = .mnR 0 true) →
      ∀ v, p1AVal f (pA R (withPin := false) l hl0) v = 0 := by
    intro l hl0 hl v
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [p1AVal_layerNToP1Var_of_layer1 R x ⟨.abv 2 0, rfl⟩ rfl v]; have hx0 : x ⟨⟨.abv 2 0, rfl⟩, rfl⟩ = 0 := rfl; rw [hx0, Hom2.toLM_zero, LinearMap.zero_apply, map_zero]
    · rw [p1AVal_layerNToP1Var_of_layer1 R x ⟨.abv 2 1, rfl⟩ rfl v]; have hx0 : x ⟨⟨.abv 2 1, rfl⟩, rfl⟩ = 0 := rfl; rw [hx0, Hom2.toLM_zero, LinearMap.zero_apply, map_zero]
    · rw [p1AVal_layerNToP1Var_of_layer1 R x ⟨.abv 2 2, rfl⟩ rfl v]; have hx0 : x ⟨⟨.abv 2 2, rfl⟩, rfl⟩ = 0 := rfl; rw [hx0, Hom2.toLM_zero, LinearMap.zero_apply, map_zero]
    · rw [p1AVal_layerNToP1Var_of_layer1 R x ⟨.abvR 2 0, rfl⟩ rfl v]; have hx0 : x ⟨⟨.abvR 2 0, rfl⟩, rfl⟩ = 0 := rfl; rw [hx0, Hom2.toLM_zero, LinearMap.zero_apply, map_zero]
    · rw [p1AVal_layerNToP1Var_of_layer1 R x ⟨.abvR 2 1, rfl⟩ rfl v]; have hx0 : x ⟨⟨.abvR 2 1, rfl⟩, rfl⟩ = 0 := rfl; rw [hx0, Hom2.toLM_zero, LinearMap.zero_apply, map_zero]
    · rw [p1AVal_layerNToP1Var_of_layer1 R x ⟨.abvR 2 2, rfl⟩ rfl v]; have hx0 : x ⟨⟨.abvR 2 2, rfl⟩, rfl⟩ = 0 := rfl; rw [hx0, Hom2.toLM_zero, LinearMap.zero_apply, map_zero]
    · rw [p1AVal_layerNToP1Var_of_layer1 R x ⟨.abvR 2 3, rfl⟩ rfl v]; have hx0 : x ⟨⟨.abvR 2 3, rfl⟩, rfl⟩ = 0 := rfl; rw [hx0, Hom2.toLM_zero, LinearMap.zero_apply, map_zero]
    · exact p1AVal_layerNToP1Var_of_ne1 R x ⟨.mnR 0 false, rfl⟩ (by decide) v
    · exact p1AVal_layerNToP1Var_of_ne1 R x ⟨.mnR 0 true, rfl⟩ (by decide) v
  have hR0 : ∀ (u : pathAlgebra R (P1V false)) (l : P1Label) (hl0 : l.isPin = false)
      (hz : l.isZeroOnGraph = true)
      (hfl : ∀ v, p1AVal f (pA R (withPin := false) l hl0) v = 0),
      ∀ v, p1AVal f (u * pA R (withPin := false) l hl0) v = 0 :=
    fun u l hl0 hz hfl ↦ p1AVal_mul_zero_of_right R f u hfl (action_unop_pA_eq_zero R j l hl0 hz)
  have hstep : ∀ (isX : Bool) (r : Fin 2),
      (p1AVal f (pA R (withPin := false) (.kron 0 isX) rfl * ar3 R r)
        (singleV R (graphRaw R i) 0 (Pi.single m 1, 0)) 4).1 0 =
      ((a.1 r).f00 ⟨by norm_num⟩ (graphAct00 R i (.kron 0 isX) rfl (Pi.single m 1))) 0 := by
    intro isX r
    rw [p1AVal_mul_pA_of_right_act_zero R f _ ⟨.rel3 r, rfl⟩ rfl,
      P1ZeroDiffRaw.action_pA, p1AVal_layerNToP1Var_of_layer1 R x ⟨.rel3 r, rfl⟩ rfl,
      singleV_apply_self]
    have hact : ((graphRaw R i).labelEnd (.kron 0 isX) (singleV R (graphRaw R i) 0 (Pi.single m 1, 0))) 1 =
        (graphAct00 R i (.kron 0 isX) rfl (Pi.single m 1), 0) := by
      rw [(graphRaw R i).labelEnd_apply_self]
      change (if h0 : (0 : ℤ) = 0 then
          (graphAct00 R i (.kron 0 isX) rfl ((singleV R (graphRaw R i) 0 (Pi.single m 1, 0) 0).1),
           graphAct11 R i (.kron 0 isX) rfl ((singleV R (graphRaw R i) 0 (Pi.single m 1, 0) 0).2))
        else _) = _
      rw [dif_tN rfl, singleV_apply_self]
      exact Prod.ext rfl (map_zero _)
    rw [hact]
    change ((a.1 r).toLM (graphAct00 R i (.kron 0 isX) rfl (Pi.single m 1), 0)).1 0 = _
    dsimp only [Hom2.toLM, LinearMap.coe_mk, AddHom.coe_mk]
    rw [dif_tN (by norm_num : (-1 : ℤ) + (2 - 1) = 0)]
  change (((p1VarToCoord R i j (2 + 1) (p1VarD f)).2 ⟨.rel3S k, rfl⟩).f00 ⟨by norm_num⟩ (Pi.single m 1)) 0 = _
  rw [p1VarD_coord_f00_of_zeroV R f ⟨.rel3S k, rfl⟩ (hV0 _) (by norm_num), gradedSign_two_val, one_smul]
  rcases hi with rfl | rfl
  · fin_cases m
    fin_cases k
    · dsimp only [p1LabelBoundary, yP, ar3, ah0, av, xP, ah1, avR, aMR]
      rw [p1AVal_sub_path, p1AVal_sub_zero R f
        (p1AVal_add_zero R f (hR0 _ _ rfl rfl (h0 _ rfl (Or.inl rfl)))
          (hR0 _ _ rfl rfl (h0 _ rfl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
        (h0 _ rfl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))),
        sub_zero, hstep false 0]
      change finLinEquiv R 1 (Fin 1 → R) (((a.1 0).f00 ⟨by norm_num⟩).comp (polyMulY R 1)) 0 0 = _
      rw [finLinEquiv_comp_polyMulY]; rfl
    · dsimp only [p1LabelBoundary, xP, yP, ar3, ah0, av, ah1, avR, aMR]
      rw [p1AVal_sub_path, p1AVal_sub_path, p1AVal_sub_zero R f
        (p1AVal_add_zero R f (p1AVal_neg_zero R f (hR0 _ _ rfl rfl (h0 _ rfl (Or.inr (Or.inl rfl)))))
          (hR0 _ _ rfl rfl (h0 _ rfl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
        (h0 _ rfl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))),
        sub_zero]
      change (p1AVal f (pA R (withPin := false) (.kron 0 true) rfl * ar3 R 0) _ 4).1 0 -
        (p1AVal f (pA R (withPin := false) (.kron 0 false) rfl * ar3 R 1) _ 4).1 0 = _
      rw [hstep true 0, hstep false 1]
      change finLinEquiv R 1 (Fin 1 → R) (((a.1 0).f00 ⟨by norm_num⟩).comp (polyMulX R 1)) 0 0 -
        finLinEquiv R 1 (Fin 1 → R) (((a.1 1).f00 ⟨by norm_num⟩).comp (polyMulY R 1)) 0 0 = _
      rw [finLinEquiv_comp_polyMulX, finLinEquiv_comp_polyMulY]; rfl
    · dsimp only [p1LabelBoundary, xP, yP, ar3, ah0, av, ah1, avR]
      rw [p1AVal_sub_path, p1AVal_add_zero R f
        (p1AVal_add_zero R f (p1AVal_neg_zero R f (hR0 _ _ rfl rfl (h0 _ rfl (Or.inr (Or.inr (Or.inl rfl))))))
          (hR0 _ _ rfl rfl (h0 _ rfl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
        (hR0 _ _ rfl rfl (h0 _ rfl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))),
        sub_zero, hstep true 1]
      change finLinEquiv R 1 (Fin 1 → R) (((a.1 1).f00 ⟨by norm_num⟩).comp (polyMulX R 1)) 0 0 = _
      rw [finLinEquiv_comp_polyMulX]
      dsimp only [leftSymPolyOp, LinearMap.coe_mk, AddHom.coe_mk]; simp; rfl
  · exact m.elim0

/-- Evaluate `nRel3Complex.d` on `rel3S k` (`f10`, for `i = m + 2`). -/
private lemma nRel3_d_f10 (m j : ℕ) (a : NRel3X R (m + 2) j 1)
    (k : Fin 3) (t : Fin (m + 1)) :
    finLinEquiv R (m + 1) (Fin 1 → R)
      ((((nRel3Complex R (m + 2) j).d 1 a).2 k).f10 ⟨by norm_num⟩) t 0 =
    leftSymDualOp R R 2 m
      (fun r j_ ↦ finLinEquiv R m (Fin 1 → R) ((a.1 r).f10 ⟨by norm_num⟩) j_ 0) k t := by
  set x : LayerNX R (m + 2) j 1 := (layerNSplitEquiv R (m + 2) j 1).symm (a, 0)
  set f : P1Var0 R (m + 2) j 1 := layerNToP1Var R (m + 2) j 1 x
  have hV0 : ∀ l : P1Label, ∀ v, (graphRaw R j).labelEnd l (p1VVal f v) =
      p1VVal f ((graphRaw R (m + 2)).labelEnd l v) := fun _ _ ↦ by rw [p1VVal_layerNToP1Var]; simp
  have h0 : ∀ l : P1Label, (hl0 : l.isPin = false) →
      (l = .abv 2 0 ∨ l = .abv 2 1 ∨ l = .abv 2 2 ∨ l = .abvR 2 0 ∨ l = .abvR 2 1 ∨
       l = .abvR 2 2 ∨ l = .abvR 2 3 ∨ l = .mnR 0 false ∨ l = .mnR 0 true) →
      ∀ v, p1AVal f (pA R (withPin := false) l hl0) v = 0 := by
    intro l hl0 hl v
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [p1AVal_layerNToP1Var_of_layer1 R x ⟨.abv 2 0, rfl⟩ rfl v]; have hx0 : x ⟨⟨.abv 2 0, rfl⟩, rfl⟩ = 0 := rfl; rw [hx0, Hom2.toLM_zero, LinearMap.zero_apply, map_zero]
    · rw [p1AVal_layerNToP1Var_of_layer1 R x ⟨.abv 2 1, rfl⟩ rfl v]; have hx0 : x ⟨⟨.abv 2 1, rfl⟩, rfl⟩ = 0 := rfl; rw [hx0, Hom2.toLM_zero, LinearMap.zero_apply, map_zero]
    · rw [p1AVal_layerNToP1Var_of_layer1 R x ⟨.abv 2 2, rfl⟩ rfl v]; have hx0 : x ⟨⟨.abv 2 2, rfl⟩, rfl⟩ = 0 := rfl; rw [hx0, Hom2.toLM_zero, LinearMap.zero_apply, map_zero]
    · rw [p1AVal_layerNToP1Var_of_layer1 R x ⟨.abvR 2 0, rfl⟩ rfl v]; have hx0 : x ⟨⟨.abvR 2 0, rfl⟩, rfl⟩ = 0 := rfl; rw [hx0, Hom2.toLM_zero, LinearMap.zero_apply, map_zero]
    · rw [p1AVal_layerNToP1Var_of_layer1 R x ⟨.abvR 2 1, rfl⟩ rfl v]; have hx0 : x ⟨⟨.abvR 2 1, rfl⟩, rfl⟩ = 0 := rfl; rw [hx0, Hom2.toLM_zero, LinearMap.zero_apply, map_zero]
    · rw [p1AVal_layerNToP1Var_of_layer1 R x ⟨.abvR 2 2, rfl⟩ rfl v]; have hx0 : x ⟨⟨.abvR 2 2, rfl⟩, rfl⟩ = 0 := rfl; rw [hx0, Hom2.toLM_zero, LinearMap.zero_apply, map_zero]
    · rw [p1AVal_layerNToP1Var_of_layer1 R x ⟨.abvR 2 3, rfl⟩ rfl v]; have hx0 : x ⟨⟨.abvR 2 3, rfl⟩, rfl⟩ = 0 := rfl; rw [hx0, Hom2.toLM_zero, LinearMap.zero_apply, map_zero]
    · exact p1AVal_layerNToP1Var_of_ne1 R x ⟨.mnR 0 false, rfl⟩ (by decide) v
    · exact p1AVal_layerNToP1Var_of_ne1 R x ⟨.mnR 0 true, rfl⟩ (by decide) v
  have hR0 : ∀ (u : pathAlgebra R (P1V false)) (l : P1Label) (hl0 : l.isPin = false)
      (hz : l.isZeroOnGraph = true)
      (hfl : ∀ v, p1AVal f (pA R (withPin := false) l hl0) v = 0),
      ∀ v, p1AVal f (u * pA R (withPin := false) l hl0) v = 0 :=
    fun u l hl0 hz hfl ↦ p1AVal_mul_zero_of_right R f u hfl (action_unop_pA_eq_zero R j l hl0 hz)
  have hstep : ∀ (isX : Bool) (r : Fin 2),
      (p1AVal f (pA R (withPin := false) (.kron 0 isX) rfl * ar3 R r)
        (singleV R (graphRaw R (m + 2)) 0 (0, Pi.single t 1)) 4).1 0 =
      ((a.1 r).f10 ⟨by norm_num⟩ (graphAct11 R (m + 2) (.kron 0 isX) rfl (Pi.single t 1))) 0 := by
    intro isX r
    rw [p1AVal_mul_pA_of_right_act_zero R f _ ⟨.rel3 r, rfl⟩ rfl,
      P1ZeroDiffRaw.action_pA, p1AVal_layerNToP1Var_of_layer1 R x ⟨.rel3 r, rfl⟩ rfl,
      singleV_apply_self]
    have hact : ((graphRaw R (m + 2)).labelEnd (.kron 0 isX)
        (singleV R (graphRaw R (m + 2)) 0 (0, Pi.single t 1))) 1 =
        (0, graphAct11 R (m + 2) (.kron 0 isX) rfl (Pi.single t 1)) := by
      rw [(graphRaw R (m + 2)).labelEnd_apply_self]
      change (if h0 : (0 : ℤ) = 0 then
          (graphAct00 R (m + 2) (.kron 0 isX) rfl ((singleV R (graphRaw R (m + 2)) 0 (0, Pi.single t 1) 0).1),
           graphAct11 R (m + 2) (.kron 0 isX) rfl ((singleV R (graphRaw R (m + 2)) 0 (0, Pi.single t 1) 0).2))
        else _) = _
      rw [dif_tN rfl, singleV_apply_self]
      exact Prod.ext (map_zero _) rfl
    rw [hact]
    change ((a.1 r).toLM (0, graphAct11 R (m + 2) (.kron 0 isX) rfl (Pi.single t 1))).1 0 = _
    dsimp only [Hom2.toLM, LinearMap.coe_mk, AddHom.coe_mk]
    rw [dif_fN (by norm_num : ¬ ((-1 : ℤ) + (1 - 1) = 0)),
      dif_fN (by norm_num : ¬ ((-1 : ℤ) + (1 - 1) = 1)),
      dif_tN (by norm_num : (-1 : ℤ) + (1 - 1) = -1)]
  change (((p1VarToCoord R (m + 2) j (1 + 1) (p1VarD f)).2 ⟨.rel3S k, rfl⟩).f10 ⟨by norm_num⟩ (Pi.single t 1)) 0 = _
  rw [p1VarD_coord_f10_of_zeroV R f ⟨.rel3S k, rfl⟩ (hV0 _) (by norm_num), gradedSign_one_val,
    neg_smul, one_smul, neg_neg]
  fin_cases k
  · dsimp only [p1LabelBoundary, yP, ar3, ah0, av, xP, ah1, avR, aMR]
    rw [p1AVal_sub_path, p1AVal_sub_zero R f
      (p1AVal_add_zero R f (hR0 _ _ rfl rfl (h0 _ rfl (Or.inl rfl)))
        (hR0 _ _ rfl rfl (h0 _ rfl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      (h0 _ rfl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))),
      sub_zero, hstep false 0]
    change finLinEquiv R (m + 1) (Fin 1 → R) (((a.1 0).f10 ⟨by norm_num⟩).comp (dualMulY R m)) t 0 = _
    rw [finLinEquiv_comp_dualMulY]
    dsimp only [leftSymDualOp, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases ht : 0 < t.1 <;> simp [ht]
  · dsimp only [p1LabelBoundary, xP, yP, ar3, ah0, av, ah1, avR, aMR]
    rw [p1AVal_sub_path, p1AVal_sub_path, p1AVal_sub_zero R f
      (p1AVal_add_zero R f (p1AVal_neg_zero R f (hR0 _ _ rfl rfl (h0 _ rfl (Or.inr (Or.inl rfl)))))
        (hR0 _ _ rfl rfl (h0 _ rfl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      (h0 _ rfl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))),
      sub_zero]
    change (p1AVal f (pA R (withPin := false) (.kron 0 true) rfl * ar3 R 0) _ 4).1 0 -
      (p1AVal f (pA R (withPin := false) (.kron 0 false) rfl * ar3 R 1) _ 4).1 0 = _
    rw [hstep true 0, hstep false 1]
    change finLinEquiv R (m + 1) (Fin 1 → R) (((a.1 0).f10 ⟨by norm_num⟩).comp (dualMulX R m)) t 0 -
      finLinEquiv R (m + 1) (Fin 1 → R) (((a.1 1).f10 ⟨by norm_num⟩).comp (dualMulY R m)) t 0 = _
    rw [finLinEquiv_comp_dualMulX, finLinEquiv_comp_dualMulY]
    dsimp only [leftSymDualOp, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases h1 : t.1 < m <;> by_cases h2 : 0 < t.1 <;> simp [h1, h2]
  · dsimp only [p1LabelBoundary, xP, yP, ar3, ah0, av, ah1, avR]
    rw [p1AVal_sub_path, p1AVal_add_zero R f
      (p1AVal_add_zero R f (p1AVal_neg_zero R f (hR0 _ _ rfl rfl (h0 _ rfl (Or.inr (Or.inr (Or.inl rfl))))))
        (hR0 _ _ rfl rfl (h0 _ rfl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      (hR0 _ _ rfl rfl (h0 _ rfl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))),
      sub_zero, hstep true 1]
    change finLinEquiv R (m + 1) (Fin 1 → R) (((a.1 1).f10 ⟨by norm_num⟩).comp (dualMulX R m)) t 0 = _
    rw [finLinEquiv_comp_dualMulX]
    dsimp only [leftSymDualOp, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases h1 : t.1 < m <;> simp [h1]

/-- First coordinate of `nRel3Complex.d` is identically `0`. -/
private lemma nRel3_d_fst_eq_zero (i j : ℕ) (s : ℤ) (a : NRel3X R i j s) :
    ((nRel3Complex R i j).d s a).1 = 0 := by
  funext k
  set x : LayerNX R i j s := (layerNSplitEquiv R i j s).symm (a, 0)
  set f : P1Var0 R i j s := layerNToP1Var R i j s x
  have hV0 : ∀ v, (graphRaw R j).labelEnd (.rel3 k) (p1VVal f v) =
      p1VVal f ((graphRaw R i).labelEnd (.rel3 k) v) := fun _ ↦ by rw [p1VVal_layerNToP1Var]; simp
  have hav : ∀ m : Fin 3, ∀ v, p1AVal f (pA R (withPin := false) (.abv 2 m) rfl) v = 0 := by
    intro m v
    rw [p1AVal_layerNToP1Var_of_layer1 R x ⟨.abv 2 m, rfl⟩ rfl v]
    have hx0 : x ⟨⟨.abv 2 m, rfl⟩, rfl⟩ = 0 := rfl
    rw [hx0, Hom2.toLM_zero, LinearMap.zero_apply, map_zero]
  have hbd : ∀ v, p1AVal f (p1LabelBoundary R (withPin := false) (.rel3 k)) v = 0 := by
    fin_cases k
    · dsimp only [p1LabelBoundary, av, aM]
      exact p1AVal_sub_zero R f
        (p1AVal_mul_zero_of_right R f _ (hav 0) (action_unop_pA_eq_zero R j (.abv 2 0) rfl rfl))
        (p1AVal_layerNToP1Var_of_ne1 R x ⟨.mn 0, rfl⟩ (by decide))
    · dsimp only [p1LabelBoundary, av]
      exact p1AVal_mul_zero_of_right R f _ (hav 1) (action_unop_pA_eq_zero R j (.abv 2 1) rfl rfl)
  have hd0 := p1AVal_d_eq_zero_of_v_and_bdry R f ⟨.rel3 k, rfl⟩ hV0 hbd
  change Hom2.ofLM _ ((evalV R (graphRaw R j) 4).comp
    ((p1AVal (p1VarD f) (pA R (withPin := false) (.rel3 k) rfl)).comp
      (singleV R (graphRaw R i) 1))) = 0
  rw [hd0, LinearMap.zero_comp, LinearMap.comp_zero, Hom2.ofLM_zero]

/-- Linear equivalence identifying `NRel3X` with `twoTermComplex 2 (leftSymPolyOp 2 (graphDim0 i 0))`
for `i = 0, 1`. -/
def nRel3EquivPoly (i j : ℕ) (hi : i = 0 ∨ i = 1) (s : ℤ) :
    NRel3X R i j s ≃ₗ[R]
      (SDR.twoTermComplex (R := R) 2 (leftSymPolyOp R R 2 (graphDim0 i 0))).X s :=
  let h1 : graphDim1 i 1 = 0 := by rcases hi with rfl | rfl <;> rfl
  let h0 : graphDim1 i 0 = 0 := by rcases hi with rfl | rfl <;> rfl
  let hdim : graphDim0 i 1 = graphDim0 i 0 + 1 := by rcases hi with rfl | rfl <;> rfl
  { toFun := fun a ↦
      (fun hs k r ↦ finLinEquiv R (graphDim0 i 1) (Fin 1 → R)
        ((a.1 k).f00 ⟨by have := hs.down; dsimp [P1Label.deg]; omega⟩) (r.cast hdim.symm) 0,
       fun hs k r ↦ finLinEquiv R (graphDim0 i 0) (Fin 1 → R)
        ((a.2 k).f00 ⟨by have := hs.down; dsimp [P1Label.deg]; omega⟩) r 0)
    invFun := fun p ↦
      (fun k ↦
        { f00 := fun hd ↦ (finLinEquiv R (graphDim0 i 1) (Fin 1 → R)).symm
            (fun r _ ↦ p.1 ⟨by have := hd.down; dsimp [P1Label.deg] at this; omega⟩ k (r.cast hdim))
          f11 := fun _ ↦ 0
          f01 := fun _ ↦ 0
          f10 := fun _ ↦ 0 },
       fun k ↦
        { f00 := fun hd ↦ (finLinEquiv R (graphDim0 i 0) (Fin 1 → R)).symm
            (fun r _ ↦ p.2 ⟨by have := hd.down; dsimp [P1Label.deg] at this; omega⟩ k r)
          f11 := fun _ ↦ 0
          f01 := fun _ ↦ 0
          f10 := fun _ ↦ 0 })
    left_inv := fun a ↦ by
      refine Prod.ext (funext fun k ↦ Hom2.ext ?_ ?_ ?_ ?_) (funext fun k ↦ Hom2.ext ?_ ?_ ?_ ?_)
      · funext hd; apply (finLinEquiv R (graphDim0 i 1) (Fin 1 → R)).injective
        rw [(finLinEquiv R (graphDim0 i 1) (Fin 1 → R)).apply_symm_apply]
        funext r t; fin_cases t
        exact congrArg (fun u ↦ finLinEquiv R (graphDim0 i 1) (Fin 1 → R) ((a.1 k).f00 hd) u 0)
          (by ext; simp)
      · funext _; apply LinearMap.ext; intro _; funext t; exact t.elim0
      · funext _; apply LinearMap.ext; intro _; funext t; exact t.elim0
      · funext _; apply LinearMap.ext; intro v
        have hv : v = 0 := funext fun t ↦ (t.cast h1).elim0
        rw [hv, map_zero]; exact (map_zero _).symm
      · funext hd; apply (finLinEquiv R (graphDim0 i 0) (Fin 1 → R)).injective
        rw [(finLinEquiv R (graphDim0 i 0) (Fin 1 → R)).apply_symm_apply]
        funext r t; fin_cases t; rfl
      · funext _; apply LinearMap.ext; intro _; funext t; exact t.elim0
      · funext _; apply LinearMap.ext; intro _; funext t; exact t.elim0
      · funext _; apply LinearMap.ext; intro v
        have hv : v = 0 := funext fun t ↦ (t.cast h0).elim0
        rw [hv, map_zero]; exact (map_zero _).symm
    right_inv := fun p ↦ by
      refine Prod.ext (funext fun hs ↦ funext fun k ↦ funext fun r ↦ ?_)
        (funext fun hs ↦ funext fun k ↦ funext fun r ↦ ?_)
      · dsimp only
        rw [(finLinEquiv R (graphDim0 i 1) (Fin 1 → R)).apply_symm_apply]
        exact congrArg (p.1 hs k) (by ext; simp)
      · dsimp only
        rw [(finLinEquiv R (graphDim0 i 0) (Fin 1 → R)).apply_symm_apply]
    map_add' := fun _ _ ↦ Prod.ext (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ rfl)
      (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ rfl)
    map_smul' := fun _ _ ↦ Prod.ext (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ rfl)
      (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ rfl) }

/-- Linear equivalence identifying `NRel3X` with `twoTermComplex 1 (leftSymDualOp 2 m)`
for `i = m + 2`. -/
def nRel3EquivDual (m j : ℕ) (s : ℤ) :
    NRel3X R (m + 2) j s ≃ₗ[R]
      (SDR.twoTermComplex (R := R) 1 (leftSymDualOp R R 2 m)).X s where
  toFun a :=
    (fun hs k r ↦ finLinEquiv R m (Fin 1 → R)
      ((a.1 k).f10 ⟨by have := hs.down; dsimp [P1Label.deg]; omega⟩) r 0,
     fun hs k r ↦ finLinEquiv R (m + 1) (Fin 1 → R)
      ((a.2 k).f10 ⟨by have := hs.down; dsimp [P1Label.deg]; omega⟩) r 0)
  invFun p :=
    (fun k ↦
      { f00 := fun _ ↦ 0
        f11 := fun _ ↦ 0
        f01 := fun _ ↦ 0
        f10 := fun hd ↦ (finLinEquiv R m (Fin 1 → R)).symm
          (fun r _ ↦ p.1 ⟨by have := hd.down; dsimp [P1Label.deg] at this; omega⟩ k r) },
     fun k ↦
      { f00 := fun _ ↦ 0
        f11 := fun _ ↦ 0
        f01 := fun _ ↦ 0
        f10 := fun hd ↦ (finLinEquiv R (m + 1) (Fin 1 → R)).symm
          (fun r _ ↦ p.2 ⟨by have := hd.down; dsimp [P1Label.deg] at this; omega⟩ k r) })
  left_inv a := by
    refine Prod.ext (funext fun k ↦ Hom2.ext ?_ ?_ ?_ ?_) (funext fun k ↦ Hom2.ext ?_ ?_ ?_ ?_)
    · funext _; apply LinearMap.ext; intro v
      have hv : v = 0 := funext fun t ↦ t.elim0
      rw [hv, map_zero]; exact (map_zero _).symm
    · funext _; apply LinearMap.ext; intro _; funext t; exact t.elim0
    · funext _; apply LinearMap.ext; intro _; funext t; exact t.elim0
    · funext hd; apply (finLinEquiv R m (Fin 1 → R)).injective
      rw [(finLinEquiv R m (Fin 1 → R)).apply_symm_apply]
      funext r t; fin_cases t; rfl
    · funext _; apply LinearMap.ext; intro v
      have hv : v = 0 := funext fun t ↦ t.elim0
      rw [hv, map_zero]; exact (map_zero _).symm
    · funext _; apply LinearMap.ext; intro _; funext t; exact t.elim0
    · funext _; apply LinearMap.ext; intro _; funext t; exact t.elim0
    · funext hd; apply (finLinEquiv R (m + 1) (Fin 1 → R)).injective
      rw [(finLinEquiv R (m + 1) (Fin 1 → R)).apply_symm_apply]
      funext r t; fin_cases t; rfl
  right_inv p := by
    refine Prod.ext (funext fun hs ↦ funext fun k ↦ funext fun r ↦ ?_)
      (funext fun hs ↦ funext fun k ↦ funext fun r ↦ ?_)
    · dsimp only; rw [(finLinEquiv R m (Fin 1 → R)).apply_symm_apply]
    · dsimp only; rw [(finLinEquiv R (m + 1) (Fin 1 → R)).apply_symm_apply]
  map_add' _ _ := Prod.ext (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ rfl)
    (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ rfl)
  map_smul' _ _ := Prod.ext (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ rfl)
    (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ rfl)

/-- SDR of `nRel3Complex R i j` onto `singleComplex 2 (Fin (i + 1) → R)`. -/
def nRel3SDR (i j : ℕ) :
    SDR (nRel3Complex R i j) (SDR.singleComplex (R := R) 2 (Fin (i + 1) → R)) :=
  match i with
  | 0 =>
    let iso : GradedIso (nRel3Complex R 0 j) (SDR.twoTermComplex (R := R) 2 (leftSymPolyOp R R 2 1)) :=
      { e := nRel3EquivPoly R 0 j (Or.inl rfl)
        comm := fun s a ↦ by
          refine Prod.ext (funext fun hs ↦ funext fun k ↦ funext fun r ↦ ?_)
            (funext fun hs ↦ funext fun k ↦ funext fun r ↦ ?_)
          · have h0 := congrFun (nRel3_d_fst_eq_zero R 0 j s a) k
            change (0 : R) = finLinEquiv R 2 (Fin 1 → R) ((((nRel3Complex R 0 j).d s a).1 k).f00 _) r 0
            rw [h0]; rfl
          · have hs2 : s = 2 := by have := hs.down; omega
            subst hs2
            exact (nRel3_d_f00 R 0 j (Or.inl rfl) a k r).symm }
    ((SDR.ofIso iso).trans (leftSymPolySDR R R 2 2 1 (by omega))).trans
      (SDR.ofIso (singleComplexIso 2 (finFunCongr R R (by omega))))
  | 1 =>
    let iso : GradedIso (nRel3Complex R 1 j) (SDR.twoTermComplex (R := R) 2 (leftSymPolyOp R R 2 0)) :=
      { e := nRel3EquivPoly R 1 j (Or.inr rfl)
        comm := fun s a ↦ by
          refine Prod.ext (funext fun hs ↦ funext fun k ↦ funext fun r ↦ ?_)
            (funext fun hs ↦ funext fun k ↦ funext fun r ↦ r.elim0)
          have h0 := congrFun (nRel3_d_fst_eq_zero R 1 j s a) k
          change (0 : R) = finLinEquiv R 1 (Fin 1 → R) ((((nRel3Complex R 1 j).d s a).1 k).f00 _) r 0
          rw [h0]; rfl }
    ((SDR.ofIso iso).trans (leftSymPolySDR R R 2 2 0 (by omega))).trans
      (SDR.ofIso (singleComplexIso 2 (finFunCongr R R (by omega))))
  | m + 2 =>
    let iso : GradedIso (nRel3Complex R (m + 2) j) (SDR.twoTermComplex (R := R) 1 (leftSymDualOp R R 2 m)) :=
      { e := nRel3EquivDual R m j
        comm := fun s a ↦ by
          refine Prod.ext (funext fun hs ↦ funext fun k ↦ funext fun r ↦ ?_)
            (funext fun hs ↦ funext fun k ↦ funext fun r ↦ ?_)
          · have h0 := congrFun (nRel3_d_fst_eq_zero R (m + 2) j s a) k
            change (0 : R) = finLinEquiv R m (Fin 1 → R) ((((nRel3Complex R (m + 2) j).d s a).1 k).f10 _) r 0
            rw [h0]; rfl
          · have hs1 : s = 1 := by have := hs.down; omega
            subst hs1
            exact (nRel3_d_f10 R m j a k r).symm }
    ((SDR.ofIso iso).trans (leftSymDualSDR R R 1 2 m)).trans
      (SDR.ofIso (singleComplexIso 2 (finFunCongr R R (by omega))))

/-! ### Part 2: SDR for `nAbvComplex R i j` onto `singleComplex 1 (Fin (i + 1) → R)` -/

/-- First coordinate (`abv 2`) of `nAbvComplex.d` is identically `0`. -/
private lemma nAbv_d_fst_eq_zero (i j : ℕ) (s : ℤ) (b : NAbvX R i j s) :
    ((nAbvComplex R i j).d s b).1 = 0 := by
  funext k
  set x : LayerNX R i j s := (layerNSplitEquiv R i j s).symm (0, b)
  set f : P1Var0 R i j s := layerNToP1Var R i j s x
  have hV0 : ∀ v, (graphRaw R j).labelEnd (.abv 2 k) (p1VVal f v) =
      p1VVal f ((graphRaw R i).labelEnd (.abv 2 k) v) := fun _ ↦ by rw [p1VVal_layerNToP1Var]; simp
  have hd0 := p1AVal_d_eq_zero_of_v_and_bdry R f ⟨.abv 2 k, rfl⟩ hV0
    (fun v ↦ p1AVal_zero_path R f v)
  change Hom2.ofLM _ ((evalV R (graphRaw R j) 4).comp
    ((p1AVal (p1VarD f) (pA R (withPin := false) (.abv 2 k) rfl)).comp
      (singleV R (graphRaw R i) 3))) = 0
  rw [hd0, LinearMap.zero_comp, LinearMap.comp_zero, Hom2.ofLM_zero]

/-- Action of `kron 1` (`xR` and `yR`) on the `𝒪(2)` summand of `R_i` (indices `r1Dim0 + t`). -/
private lemma graphAct00_kron1_O2 (i : ℕ) (t : Fin 3) :
    graphAct00 R i (.kron 1 true) rfl (Pi.single ⟨r1Dim0_2 i + t.1, by simp [graphDim0]⟩ (1 : R)) =
      Pi.single ⟨r1Dim0_3 i + t.1, by simp [graphDim0]; omega⟩ (1 : R) ∧
    graphAct00 R i (.kron 1 false) rfl (Pi.single ⟨r1Dim0_2 i + t.1, by simp [graphDim0]⟩ (1 : R)) =
      Pi.single ⟨r1Dim0_3 i + t.1 + 1, by simp [graphDim0]⟩ (1 : R) := by
  constructor
  · funext u
    rcases i with _ | _ | _ | i
    all_goals
      fin_cases t <;> fin_cases u <;> simp [graphAct00, mkLM, r1Dim0_2, r1Dim0_3, Pi.single_apply]
  · funext u
    rcases i with _ | _ | _ | i
    all_goals
      fin_cases t <;> fin_cases u <;> simp [graphAct00, mkLM, r1Dim0_2, r1Dim0_3, Pi.single_apply]

/-- Action of `kron 1` (`xR` and `yR`) on the `P_i(1)` summand of `R_i` for `i = 0, 1` (`t < r1Dim0_2 i`). -/
private lemma graphAct00_kron1_P1 (i : ℕ) (hi : i = 0 ∨ i = 1) (t : Fin (r1Dim0_2 i)) :
    graphAct00 R i (.kron 1 true) rfl (Pi.single ⟨t.1, by have := t.2; simp [graphDim0]; omega⟩ (1 : R)) =
      Pi.single ⟨t.1, by
        rcases hi with rfl | rfl
        · have := t.2; simp [graphDim0, r1Dim0_2, r1Dim0_3] at *; omega
        · have := t.2; simp [graphDim0, r1Dim0_2, r1Dim0_3] at *⟩ (1 : R) ∧
    graphAct00 R i (.kron 1 false) rfl (Pi.single ⟨t.1, by have := t.2; simp [graphDim0]; omega⟩ (1 : R)) =
      Pi.single ⟨t.1 + 1, by
        rcases hi with rfl | rfl
        · have := t.2; simp [graphDim0, r1Dim0_2, r1Dim0_3] at *; omega
        · have := t.2; simp [graphDim0, r1Dim0_2, r1Dim0_3] at *⟩ (1 : R) := by
  rcases hi with rfl | rfl
  · constructor <;> (funext u; fin_cases t <;> fin_cases u <;> simp [graphAct00, mkLM, r1Dim0_2, Pi.single_apply])
  · constructor <;> (funext u; fin_cases t; fin_cases u <;> simp [graphAct00, mkLM, r1Dim0_2])

/-- Evaluate `nAbvComplex.d` on `abvR 2 k` (`f00`, on `𝒪(2)` summand `r1Dim0_2 i + t`). -/
private lemma nAbv_d_f00_O2 (i j : ℕ) (b : NAbvX R i j 1) (k : Fin 4) (t : Fin 3) :
    finLinEquiv R (r1Dim0_2 i + 3) (Fin 1 → R)
      ((((nAbvComplex R i j).d 1 b).2 k).f00 ⟨by norm_num⟩) ⟨r1Dim0_2 i + t.1, by omega⟩ 0 =
    -(leftSymPolyOp R R 3 3
      (fun r j_ ↦ finLinEquiv R (r1Dim0_3 i + 4) (Fin 1 → R) ((b.1 r).f00 ⟨by norm_num⟩)
        ⟨r1Dim0_3 i + j_.1, by omega⟩ 0) k t) := by
  set x : LayerNX R i j 1 := (layerNSplitEquiv R i j 1).symm (0, b)
  set f : P1Var0 R i j 1 := layerNToP1Var R i j 1 x
  have hV0 : ∀ l : P1Label, ∀ v, (graphRaw R j).labelEnd l (p1VVal f v) =
      p1VVal f ((graphRaw R i).labelEnd l v) := fun _ _ ↦ by rw [p1VVal_layerNToP1Var]; simp
  let idx2 : Fin (graphDim0 i 2) := ⟨r1Dim0_2 i + t.1, by simp [graphDim0]⟩
  have hstep : ∀ (isX : Bool) (r : Fin 3),
      (p1AVal f (pA R (withPin := false) (.kron 1 isX) rfl * pA R (withPin := false) (.abv 2 r) rfl)
        (singleV R (graphRaw R i) 2 (Pi.single idx2 1, 0)) 4).1 0 =
      ((b.1 r).f00 ⟨by norm_num⟩ (graphAct00 R i (.kron 1 isX) rfl (Pi.single idx2 1))) 0 := by
    intro isX r
    rw [p1AVal_mul_pA_of_right_act_zero R f _ ⟨.abv 2 r, rfl⟩ rfl,
      P1ZeroDiffRaw.action_pA, p1AVal_layerNToP1Var_of_layer1 R x ⟨.abv 2 r, rfl⟩ rfl,
      singleV_apply_self]
    have hact : ((graphRaw R i).labelEnd (.kron 1 isX) (singleV R (graphRaw R i) 2 (Pi.single idx2 1, 0))) 3 =
        (graphAct00 R i (.kron 1 isX) rfl (Pi.single idx2 1), 0) := by
      rw [(graphRaw R i).labelEnd_apply_self]
      change (if h0 : (0 : ℤ) = 0 then
          (graphAct00 R i (.kron 1 isX) rfl ((singleV R (graphRaw R i) 2 (Pi.single idx2 1, 0) 2).1),
           graphAct11 R i (.kron 1 isX) rfl ((singleV R (graphRaw R i) 2 (Pi.single idx2 1, 0) 2).2))
        else _) = _
      rw [dif_tN rfl, singleV_apply_self]
      exact Prod.ext rfl (map_zero _)
    rw [hact]
    change ((b.1 r).toLM (graphAct00 R i (.kron 1 isX) rfl (Pi.single idx2 1), 0)).1 0 = _
    dsimp only [Hom2.toLM, LinearMap.coe_mk, AddHom.coe_mk]
    rw [dif_tN (by norm_num : (0 : ℤ) + (1 - 1) = 0)]
  obtain ⟨hX, hY⟩ := graphAct00_kron1_O2 R i t
  change (((p1VarToCoord R i j (1 + 1) (p1VarD f)).2 ⟨.abvR 2 k, rfl⟩).f00 ⟨by norm_num⟩ (Pi.single idx2 1)) 0 = _
  rw [p1VarD_coord_f00_of_zeroV R f ⟨.abvR 2 k, rfl⟩ (hV0 _) (by norm_num), gradedSign_one_val,
    neg_smul, one_smul]
  congr 1
  fin_cases k
  · dsimp only [p1LabelBoundary, yR]
    rw [hstep false 0, hY]; rfl
  · dsimp only [p1LabelBoundary, xR, yR]
    rw [p1AVal_sub_path]
    change (p1AVal f (pA R (withPin := false) (.kron 1 true) rfl * pA R (withPin := false) (.abv 2 0) rfl) _ 4).1 0 -
      (p1AVal f (pA R (withPin := false) (.kron 1 false) rfl * pA R (withPin := false) (.abv 2 1) rfl) _ 4).1 0 = _
    rw [hstep true 0, hstep false 1, hX, hY]; rfl
  · dsimp only [p1LabelBoundary, xR, yR]
    rw [p1AVal_sub_path]
    change (p1AVal f (pA R (withPin := false) (.kron 1 true) rfl * pA R (withPin := false) (.abv 2 1) rfl) _ 4).1 0 -
      (p1AVal f (pA R (withPin := false) (.kron 1 false) rfl * pA R (withPin := false) (.abv 2 2) rfl) _ 4).1 0 = _
    rw [hstep true 1, hstep false 2, hX, hY]; rfl
  · dsimp only [p1LabelBoundary, xR]
    rw [hstep true 2, hX]
    dsimp only [leftSymPolyOp, LinearMap.coe_mk, AddHom.coe_mk]; simp; rfl

/-- Evaluate `nAbvComplex.d` on `abvR 2 k` (`f00`, on `P_i(1)` summand for `i = 0, 1, 2`). -/
private lemma nAbv_d_f00_P1 (i j : ℕ) (hi : i = 0 ∨ i = 1 ∨ i = 2) (b : NAbvX R i j 1)
    (k : Fin 4) (t : Fin (r1Dim0_2 i)) :
    finLinEquiv R (r1Dim0_2 i + 3) (Fin 1 → R)
      ((((nAbvComplex R i j).d 1 b).2 k).f00 ⟨by norm_num⟩) ⟨t.1, by omega⟩ 0 =
    -(leftSymPolyOp R R 3 (r1Dim0_2 i)
      (fun r j_ ↦ finLinEquiv R (r1Dim0_3 i + 4) (Fin 1 → R) ((b.1 r).f00 ⟨by norm_num⟩)
        ⟨j_.1, by
          rcases hi with rfl | rfl | rfl
          · have := j_.2; simp [r1Dim0_2, r1Dim0_3] at *; omega
          · have := j_.2; simp [r1Dim0_2, r1Dim0_3] at *; omega
          · have := j_.2; simp [r1Dim0_2, r1Dim0_3] at *⟩ 0) k t) := by
  rcases hi with rfl | rfl | rfl
  · -- i = 0
    set x : LayerNX R 0 j 1 := (layerNSplitEquiv R 0 j 1).symm (0, b)
    set f : P1Var0 R 0 j 1 := layerNToP1Var R 0 j 1 x
    have hV0 : ∀ l : P1Label, ∀ v, (graphRaw R j).labelEnd l (p1VVal f v) =
        p1VVal f ((graphRaw R 0).labelEnd l v) := fun _ _ ↦ by rw [p1VVal_layerNToP1Var]; simp
    let idx2 : Fin (graphDim0 0 2) := ⟨t.1, by have := t.2; simp [graphDim0, r1Dim0_2] at *; omega⟩
    have hstep : ∀ (isX : Bool) (r : Fin 3),
        (p1AVal f (pA R (withPin := false) (.kron 1 isX) rfl * pA R (withPin := false) (.abv 2 r) rfl)
          (singleV R (graphRaw R 0) 2 (Pi.single idx2 1, 0)) 4).1 0 =
        ((b.1 r).f00 ⟨by norm_num⟩ (graphAct00 R 0 (.kron 1 isX) rfl (Pi.single idx2 1))) 0 := by
      intro isX r
      rw [p1AVal_mul_pA_of_right_act_zero R f _ ⟨.abv 2 r, rfl⟩ rfl,
        P1ZeroDiffRaw.action_pA, p1AVal_layerNToP1Var_of_layer1 R x ⟨.abv 2 r, rfl⟩ rfl,
        singleV_apply_self]
      have hact : ((graphRaw R 0).labelEnd (.kron 1 isX) (singleV R (graphRaw R 0) 2 (Pi.single idx2 1, 0))) 3 =
          (graphAct00 R 0 (.kron 1 isX) rfl (Pi.single idx2 1), 0) := by
        rw [(graphRaw R 0).labelEnd_apply_self]
        change (if h0 : (0 : ℤ) = 0 then
            (graphAct00 R 0 (.kron 1 isX) rfl ((singleV R (graphRaw R 0) 2 (Pi.single idx2 1, 0) 2).1),
             graphAct11 R 0 (.kron 1 isX) rfl ((singleV R (graphRaw R 0) 2 (Pi.single idx2 1, 0) 2).2))
          else _) = _
        rw [dif_tN rfl, singleV_apply_self]
        exact Prod.ext rfl (map_zero _)
      rw [hact]
      change ((b.1 r).toLM (graphAct00 R 0 (.kron 1 isX) rfl (Pi.single idx2 1), 0)).1 0 = _
      dsimp only [Hom2.toLM, LinearMap.coe_mk, AddHom.coe_mk]
      rw [dif_tN (by norm_num : (0 : ℤ) + (1 - 1) = 0)]
    obtain ⟨hX, hY⟩ := graphAct00_kron1_P1 R 0 (Or.inl rfl) t
    change (((p1VarToCoord R 0 j (1 + 1) (p1VarD f)).2 ⟨.abvR 2 k, rfl⟩).f00 ⟨by norm_num⟩ (Pi.single idx2 1)) 0 = _
    rw [p1VarD_coord_f00_of_zeroV R f ⟨.abvR 2 k, rfl⟩ (hV0 _) (by norm_num), gradedSign_one_val,
      neg_smul, one_smul]
    congr 1
    fin_cases k
    · dsimp only [p1LabelBoundary, yR]; rw [hstep false 0, hY]; rfl
    · dsimp only [p1LabelBoundary, xR, yR]; rw [p1AVal_sub_path]
      change (p1AVal f (pA R (withPin := false) (.kron 1 true) rfl * pA R (withPin := false) (.abv 2 0) rfl) _ 4).1 0 -
        (p1AVal f (pA R (withPin := false) (.kron 1 false) rfl * pA R (withPin := false) (.abv 2 1) rfl) _ 4).1 0 = _
      rw [hstep true 0, hstep false 1, hX, hY]; rfl
    · dsimp only [p1LabelBoundary, xR, yR]; rw [p1AVal_sub_path]
      change (p1AVal f (pA R (withPin := false) (.kron 1 true) rfl * pA R (withPin := false) (.abv 2 1) rfl) _ 4).1 0 -
        (p1AVal f (pA R (withPin := false) (.kron 1 false) rfl * pA R (withPin := false) (.abv 2 2) rfl) _ 4).1 0 = _
      rw [hstep true 1, hstep false 2, hX, hY]; rfl
    · dsimp only [p1LabelBoundary, xR]; rw [hstep true 2, hX]
      dsimp only [leftSymPolyOp, LinearMap.coe_mk, AddHom.coe_mk]; simp; rfl
  · -- i = 1
    set x : LayerNX R 1 j 1 := (layerNSplitEquiv R 1 j 1).symm (0, b)
    set f : P1Var0 R 1 j 1 := layerNToP1Var R 1 j 1 x
    have hV0 : ∀ l : P1Label, ∀ v, (graphRaw R j).labelEnd l (p1VVal f v) =
        p1VVal f ((graphRaw R 1).labelEnd l v) := fun _ _ ↦ by rw [p1VVal_layerNToP1Var]; simp
    let idx2 : Fin (graphDim0 1 2) := ⟨t.1, by have := t.2; simp [graphDim0, r1Dim0_2] at *⟩
    have hstep : ∀ (isX : Bool) (r : Fin 3),
        (p1AVal f (pA R (withPin := false) (.kron 1 isX) rfl * pA R (withPin := false) (.abv 2 r) rfl)
          (singleV R (graphRaw R 1) 2 (Pi.single idx2 1, 0)) 4).1 0 =
        ((b.1 r).f00 ⟨by norm_num⟩ (graphAct00 R 1 (.kron 1 isX) rfl (Pi.single idx2 1))) 0 := by
      intro isX r
      rw [p1AVal_mul_pA_of_right_act_zero R f _ ⟨.abv 2 r, rfl⟩ rfl,
        P1ZeroDiffRaw.action_pA, p1AVal_layerNToP1Var_of_layer1 R x ⟨.abv 2 r, rfl⟩ rfl,
        singleV_apply_self]
      have hact : ((graphRaw R 1).labelEnd (.kron 1 isX) (singleV R (graphRaw R 1) 2 (Pi.single idx2 1, 0))) 3 =
          (graphAct00 R 1 (.kron 1 isX) rfl (Pi.single idx2 1), 0) := by
        rw [(graphRaw R 1).labelEnd_apply_self]
        change (if h0 : (0 : ℤ) = 0 then
            (graphAct00 R 1 (.kron 1 isX) rfl ((singleV R (graphRaw R 1) 2 (Pi.single idx2 1, 0) 2).1),
             graphAct11 R 1 (.kron 1 isX) rfl ((singleV R (graphRaw R 1) 2 (Pi.single idx2 1, 0) 2).2))
          else _) = _
        rw [dif_tN rfl, singleV_apply_self]
        exact Prod.ext rfl (map_zero _)
      rw [hact]
      change ((b.1 r).toLM (graphAct00 R 1 (.kron 1 isX) rfl (Pi.single idx2 1), 0)).1 0 = _
      dsimp only [Hom2.toLM, LinearMap.coe_mk, AddHom.coe_mk]
      rw [dif_tN (by norm_num : (0 : ℤ) + (1 - 1) = 0)]
    obtain ⟨hX, hY⟩ := graphAct00_kron1_P1 R 1 (Or.inr rfl) t
    change (((p1VarToCoord R 1 j (1 + 1) (p1VarD f)).2 ⟨.abvR 2 k, rfl⟩).f00 ⟨by norm_num⟩ (Pi.single idx2 1)) 0 = _
    rw [p1VarD_coord_f00_of_zeroV R f ⟨.abvR 2 k, rfl⟩ (hV0 _) (by norm_num), gradedSign_one_val,
      neg_smul, one_smul]
    congr 1
    fin_cases k
    · dsimp only [p1LabelBoundary, yR]; rw [hstep false 0, hY]; rfl
    · dsimp only [p1LabelBoundary, xR, yR]; rw [p1AVal_sub_path]
      change (p1AVal f (pA R (withPin := false) (.kron 1 true) rfl * pA R (withPin := false) (.abv 2 0) rfl) _ 4).1 0 -
        (p1AVal f (pA R (withPin := false) (.kron 1 false) rfl * pA R (withPin := false) (.abv 2 1) rfl) _ 4).1 0 = _
      rw [hstep true 0, hstep false 1, hX, hY]; rfl
    · dsimp only [p1LabelBoundary, xR, yR]; rw [p1AVal_sub_path]
      change (p1AVal f (pA R (withPin := false) (.kron 1 true) rfl * pA R (withPin := false) (.abv 2 1) rfl) _ 4).1 0 -
        (p1AVal f (pA R (withPin := false) (.kron 1 false) rfl * pA R (withPin := false) (.abv 2 2) rfl) _ 4).1 0 = _
      rw [hstep true 1, hstep false 2, hX, hY]; rfl
    · dsimp only [p1LabelBoundary, xR]; rw [hstep true 2, hX]
      dsimp only [leftSymPolyOp, LinearMap.coe_mk, AddHom.coe_mk]; simp; rfl
  · exact t.elim0

/-- Evaluate `nAbvComplex.d` on `abvR 2 k` (`f10`, for `i = m + 3`). -/
private lemma nAbv_d_f10 (m j : ℕ) (b : NAbvX R (m + 3) j 0)
    (k : Fin 4) (t : Fin (m + 1)) :
    finLinEquiv R (m + 1) (Fin 1 → R)
      ((((nAbvComplex R (m + 3) j).d 0 b).2 k).f10 ⟨by norm_num⟩) t 0 =
    -(leftSymDualOp R R 3 m
      (fun r j_ ↦ finLinEquiv R m (Fin 1 → R) ((b.1 r).f10 ⟨by norm_num⟩) j_ 0) k t) := by
  set x : LayerNX R (m + 3) j 0 := (layerNSplitEquiv R (m + 3) j 0).symm (0, b)
  set f : P1Var0 R (m + 3) j 0 := layerNToP1Var R (m + 3) j 0 x
  have hV0 : ∀ l : P1Label, ∀ v, (graphRaw R j).labelEnd l (p1VVal f v) =
      p1VVal f ((graphRaw R (m + 3)).labelEnd l v) := fun _ _ ↦ by rw [p1VVal_layerNToP1Var]; simp
  have hstep : ∀ (isX : Bool) (r : Fin 3),
      (p1AVal f (pA R (withPin := false) (.kron 1 isX) rfl * pA R (withPin := false) (.abv 2 r) rfl)
        (singleV R (graphRaw R (m + 3)) 2 (0, Pi.single t 1)) 4).1 0 =
      ((b.1 r).f10 ⟨by norm_num⟩ (graphAct11 R (m + 3) (.kron 1 isX) rfl (Pi.single t 1))) 0 := by
    intro isX r
    rw [p1AVal_mul_pA_of_right_act_zero R f _ ⟨.abv 2 r, rfl⟩ rfl,
      P1ZeroDiffRaw.action_pA, p1AVal_layerNToP1Var_of_layer1 R x ⟨.abv 2 r, rfl⟩ rfl,
      singleV_apply_self]
    have hact : ((graphRaw R (m + 3)).labelEnd (.kron 1 isX)
        (singleV R (graphRaw R (m + 3)) 2 (0, Pi.single t 1))) 3 =
        (0, graphAct11 R (m + 3) (.kron 1 isX) rfl (Pi.single t 1)) := by
      rw [(graphRaw R (m + 3)).labelEnd_apply_self]
      change (if h0 : (0 : ℤ) = 0 then
          (graphAct00 R (m + 3) (.kron 1 isX) rfl ((singleV R (graphRaw R (m + 3)) 2 (0, Pi.single t 1) 2).1),
           graphAct11 R (m + 3) (.kron 1 isX) rfl ((singleV R (graphRaw R (m + 3)) 2 (0, Pi.single t 1) 2).2))
        else _) = _
      rw [dif_tN rfl, singleV_apply_self]
      exact Prod.ext (map_zero _) rfl
    rw [hact]
    change ((b.1 r).toLM (0, graphAct11 R (m + 3) (.kron 1 isX) rfl (Pi.single t 1))).1 0 = _
    dsimp only [Hom2.toLM, LinearMap.coe_mk, AddHom.coe_mk]
    rw [dif_fN (by norm_num : ¬ ((0 : ℤ) + (0 - 1) = 0)),
      dif_fN (by norm_num : ¬ ((0 : ℤ) + (0 - 1) = 1)),
      dif_tN (by norm_num : (0 : ℤ) + (0 - 1) = -1)]
  change (((p1VarToCoord R (m + 3) j (0 + 1) (p1VarD f)).2 ⟨.abvR 2 k, rfl⟩).f10 ⟨by norm_num⟩ (Pi.single t 1)) 0 = _
  rw [p1VarD_coord_f10_of_zeroV R f ⟨.abvR 2 k, rfl⟩ (hV0 _) (by norm_num), gradedSign_zero_val,
    one_smul]
  congr 1
  fin_cases k
  · dsimp only [p1LabelBoundary, yR]; rw [hstep false 0]
    change finLinEquiv R (m + 1) (Fin 1 → R) (((b.1 0).f10 ⟨by norm_num⟩).comp (dualMulY R m)) t 0 = _
    rw [finLinEquiv_comp_dualMulY]
    dsimp only [leftSymDualOp, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases ht : 0 < t.1 <;> simp [ht]
  · dsimp only [p1LabelBoundary, xR, yR]; rw [p1AVal_sub_path]
    change (p1AVal f (pA R (withPin := false) (.kron 1 true) rfl * pA R (withPin := false) (.abv 2 0) rfl) _ 4).1 0 -
      (p1AVal f (pA R (withPin := false) (.kron 1 false) rfl * pA R (withPin := false) (.abv 2 1) rfl) _ 4).1 0 = _
    rw [hstep true 0, hstep false 1]
    change finLinEquiv R (m + 1) (Fin 1 → R) (((b.1 0).f10 ⟨by norm_num⟩).comp (dualMulX R m)) t 0 -
      finLinEquiv R (m + 1) (Fin 1 → R) (((b.1 1).f10 ⟨by norm_num⟩).comp (dualMulY R m)) t 0 = _
    rw [finLinEquiv_comp_dualMulX, finLinEquiv_comp_dualMulY]
    dsimp only [leftSymDualOp, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases h1 : t.1 < m <;> by_cases h2 : 0 < t.1 <;> simp [h1, h2]
  · dsimp only [p1LabelBoundary, xR, yR]; rw [p1AVal_sub_path]
    change (p1AVal f (pA R (withPin := false) (.kron 1 true) rfl * pA R (withPin := false) (.abv 2 1) rfl) _ 4).1 0 -
      (p1AVal f (pA R (withPin := false) (.kron 1 false) rfl * pA R (withPin := false) (.abv 2 2) rfl) _ 4).1 0 = _
    rw [hstep true 1, hstep false 2]
    change finLinEquiv R (m + 1) (Fin 1 → R) (((b.1 1).f10 ⟨by norm_num⟩).comp (dualMulX R m)) t 0 -
      finLinEquiv R (m + 1) (Fin 1 → R) (((b.1 2).f10 ⟨by norm_num⟩).comp (dualMulY R m)) t 0 = _
    rw [finLinEquiv_comp_dualMulX, finLinEquiv_comp_dualMulY]
    dsimp only [leftSymDualOp, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases h1 : t.1 < m <;> by_cases h2 : 0 < t.1 <;> simp [h1, h2]
  · dsimp only [p1LabelBoundary, xR]; rw [hstep true 2]
    change finLinEquiv R (m + 1) (Fin 1 → R) (((b.1 2).f10 ⟨by norm_num⟩).comp (dualMulX R m)) t 0 = _
    rw [finLinEquiv_comp_dualMulX]
    dsimp only [leftSymDualOp, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases h1 : t.1 < m <;> simp [h1]

/-- Split `NAbvX` into `𝒪(2)` part and `P_i(1)` part for `i = 0, 1, 2`. -/
def nAbvEquivPoly (i j : ℕ) (hi : i = 0 ∨ i = 1 ∨ i = 2) (s : ℤ) :
    NAbvX R i j s ≃ₗ[R]
      ((SDR.twoTermComplex (R := R) 1 ((-1 : ℤˣ) • leftSymPolyOp R R 3 3)).prod
       (SDR.twoTermComplex (R := R) 1 ((-1 : ℤˣ) • leftSymPolyOp R R 3 (r1Dim0_2 i)))).X s :=
  let h13 : graphDim1 i 3 = 0 := by rcases hi with rfl | rfl | rfl <;> rfl
  let h12 : graphDim1 i 2 = 0 := by rcases hi with rfl | rfl | rfl <;> rfl
  let hdim : r1Dim0_3 i = r1Dim0_2 i + 1 := by rcases hi with rfl | rfl | rfl <;> rfl
  { toFun := fun b ↦
      ((fun hs k t ↦ finLinEquiv R (r1Dim0_3 i + 4) (Fin 1 → R)
          ((b.1 k).f00 ⟨by have := hs.down; dsimp [P1Label.deg]; omega⟩) ⟨r1Dim0_3 i + t.1, by omega⟩ 0,
        fun hs k t ↦ finLinEquiv R (r1Dim0_2 i + 3) (Fin 1 → R)
          ((b.2 k).f00 ⟨by have := hs.down; dsimp [P1Label.deg]; omega⟩) ⟨r1Dim0_2 i + t.1, by omega⟩ 0),
       (fun hs k t ↦ finLinEquiv R (r1Dim0_3 i + 4) (Fin 1 → R)
          ((b.1 k).f00 ⟨by have := hs.down; dsimp [P1Label.deg]; omega⟩) ⟨t.1, by omega⟩ 0,
        fun hs k t ↦ finLinEquiv R (r1Dim0_2 i + 3) (Fin 1 → R)
          ((b.2 k).f00 ⟨by have := hs.down; dsimp [P1Label.deg]; omega⟩) ⟨t.1, by omega⟩ 0))
    invFun := fun p ↦
      (fun k ↦
        { f00 := fun hd ↦ (finLinEquiv R (r1Dim0_3 i + 4) (Fin 1 → R)).symm
            (fun r _ ↦
              if hr : r.1 < r1Dim0_3 i then
                p.2.1 ⟨by have := hd.down; dsimp [P1Label.deg] at this; omega⟩ k ⟨r.1, by omega⟩
              else
                p.1.1 ⟨by have := hd.down; dsimp [P1Label.deg] at this; omega⟩ k ⟨r.1 - r1Dim0_3 i, by omega⟩)
          f11 := fun _ ↦ 0
          f01 := fun _ ↦ 0
          f10 := fun _ ↦ 0 },
       fun k ↦
        { f00 := fun hd ↦ (finLinEquiv R (r1Dim0_2 i + 3) (Fin 1 → R)).symm
            (fun r _ ↦
              if hr : r.1 < r1Dim0_2 i then
                p.2.2 ⟨by have := hd.down; dsimp [P1Label.deg] at this; omega⟩ k ⟨r.1, hr⟩
              else
                p.1.2 ⟨by have := hd.down; dsimp [P1Label.deg] at this; omega⟩ k ⟨r.1 - r1Dim0_2 i, by omega⟩)
          f11 := fun _ ↦ 0
          f01 := fun _ ↦ 0
          f10 := fun _ ↦ 0 })
    left_inv := fun b ↦ by
      refine Prod.ext (funext fun k ↦ Hom2.ext ?_ ?_ ?_ ?_) (funext fun k ↦ Hom2.ext ?_ ?_ ?_ ?_)
      · funext hd; apply (finLinEquiv R (r1Dim0_3 i + 4) (Fin 1 → R)).injective
        rw [(finLinEquiv R (r1Dim0_3 i + 4) (Fin 1 → R)).apply_symm_apply]
        funext r t; fin_cases t
        by_cases hr : r.1 < r1Dim0_3 i
        · rw [dif_tN hr]; exact congrArg (fun u ↦ finLinEquiv R (r1Dim0_3 i + 4) (Fin 1 → R) ((b.1 k).f00 hd) u 0) (by ext; simp)
        · rw [dif_fN hr]; exact congrArg (fun u ↦ finLinEquiv R (r1Dim0_3 i + 4) (Fin 1 → R) ((b.1 k).f00 hd) u 0) (by ext; simp; omega)
      · funext _; apply LinearMap.ext; intro _; funext t; exact t.elim0
      · funext _; apply LinearMap.ext; intro _; funext t; exact t.elim0
      · funext _; apply LinearMap.ext; intro v
        have hv : v = 0 := funext fun t ↦ (t.cast h13).elim0
        rw [hv, map_zero]; exact (map_zero _).symm
      · funext hd; apply (finLinEquiv R (r1Dim0_2 i + 3) (Fin 1 → R)).injective
        rw [(finLinEquiv R (r1Dim0_2 i + 3) (Fin 1 → R)).apply_symm_apply]
        funext r t; fin_cases t
        by_cases hr : r.1 < r1Dim0_2 i
        · rw [dif_tN hr]; exact congrArg (fun u ↦ finLinEquiv R (r1Dim0_2 i + 3) (Fin 1 → R) ((b.2 k).f00 hd) u 0) (by ext; simp)
        · rw [dif_fN hr]; exact congrArg (fun u ↦ finLinEquiv R (r1Dim0_2 i + 3) (Fin 1 → R) ((b.2 k).f00 hd) u 0) (by ext; simp; omega)
      · funext _; apply LinearMap.ext; intro _; funext t; exact t.elim0
      · funext _; apply LinearMap.ext; intro _; funext t; exact t.elim0
      · funext _; apply LinearMap.ext; intro v
        have hv : v = 0 := funext fun t ↦ (t.cast h12).elim0
        rw [hv, map_zero]; exact (map_zero _).symm
    right_inv := fun p ↦ by
      refine Prod.ext (Prod.ext (funext fun hs ↦ funext fun k ↦ funext fun t ↦ ?_)
        (funext fun hs ↦ funext fun k ↦ funext fun t ↦ ?_))
        (Prod.ext (funext fun hs ↦ funext fun k ↦ funext fun t ↦ ?_)
        (funext fun hs ↦ funext fun k ↦ funext fun t ↦ ?_))
      · dsimp only; rw [(finLinEquiv R (r1Dim0_3 i + 4) (Fin 1 → R)).apply_symm_apply]
        rw [dif_fN (by omega : ¬ (r1Dim0_3 i + t.1 < r1Dim0_3 i))]
        exact congrArg (p.1.1 hs k) (by ext; simp)
      · dsimp only; rw [(finLinEquiv R (r1Dim0_2 i + 3) (Fin 1 → R)).apply_symm_apply]
        rw [dif_fN (by omega : ¬ (r1Dim0_2 i + t.1 < r1Dim0_2 i))]
        exact congrArg (p.1.2 hs k) (by ext; simp)
      · dsimp only; rw [(finLinEquiv R (r1Dim0_3 i + 4) (Fin 1 → R)).apply_symm_apply]
        rw [dif_tN (by omega : t.1 < r1Dim0_3 i)]
      · dsimp only; rw [(finLinEquiv R (r1Dim0_2 i + 3) (Fin 1 → R)).apply_symm_apply]
        rw [dif_tN t.2]
    map_add' := fun _ _ ↦ Prod.ext (Prod.ext (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ rfl)
      (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ rfl))
      (Prod.ext (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ rfl)
      (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ rfl))
    map_smul' := fun _ _ ↦ Prod.ext (Prod.ext (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ rfl)
      (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ rfl))
      (Prod.ext (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ rfl)
      (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ rfl)) }

/-- Split `NAbvX` into `𝒪(2)` part (`f00`) and `P_i(1)` part (`f10`) for `i = m + 3`. -/
def nAbvEquivDual (m j : ℕ) (s : ℤ) :
    NAbvX R (m + 3) j s ≃ₗ[R]
      ((SDR.twoTermComplex (R := R) 1 ((-1 : ℤˣ) • leftSymPolyOp R R 3 3)).prod
       (SDR.twoTermComplex (R := R) 0 ((-1 : ℤˣ) • leftSymDualOp R R 3 m))).X s where
  toFun b :=
    ((fun hs k t ↦ finLinEquiv R 4 (Fin 1 → R)
        ((b.1 k).f00 ⟨by have := hs.down; dsimp [P1Label.deg]; omega⟩) t 0,
      fun hs k t ↦ finLinEquiv R 3 (Fin 1 → R)
        ((b.2 k).f00 ⟨by have := hs.down; dsimp [P1Label.deg]; omega⟩) t 0),
     (fun hs k t ↦ finLinEquiv R m (Fin 1 → R)
        ((b.1 k).f10 ⟨by have := hs.down; dsimp [P1Label.deg]; omega⟩) t 0,
      fun hs k t ↦ finLinEquiv R (m + 1) (Fin 1 → R)
        ((b.2 k).f10 ⟨by have := hs.down; dsimp [P1Label.deg]; omega⟩) t 0))
  invFun p :=
    (fun k ↦
      { f00 := fun hd ↦ (finLinEquiv R 4 (Fin 1 → R)).symm
          (fun t _ ↦ p.1.1 ⟨by have := hd.down; dsimp [P1Label.deg] at this; omega⟩ k t)
        f11 := fun _ ↦ 0
        f01 := fun _ ↦ 0
        f10 := fun hd ↦ (finLinEquiv R m (Fin 1 → R)).symm
          (fun t _ ↦ p.2.1 ⟨by have := hd.down; dsimp [P1Label.deg] at this; omega⟩ k t) },
     fun k ↦
      { f00 := fun hd ↦ (finLinEquiv R 3 (Fin 1 → R)).symm
          (fun t _ ↦ p.1.2 ⟨by have := hd.down; dsimp [P1Label.deg] at this; omega⟩ k t)
        f11 := fun _ ↦ 0
        f01 := fun _ ↦ 0
        f10 := fun hd ↦ (finLinEquiv R (m + 1) (Fin 1 → R)).symm
          (fun t _ ↦ p.2.2 ⟨by have := hd.down; dsimp [P1Label.deg] at this; omega⟩ k t) })
  left_inv b := by
    refine Prod.ext (funext fun k ↦ Hom2.ext ?_ ?_ ?_ ?_) (funext fun k ↦ Hom2.ext ?_ ?_ ?_ ?_)
    · funext hd; apply (finLinEquiv R 4 (Fin 1 → R)).injective
      rw [(finLinEquiv R 4 (Fin 1 → R)).apply_symm_apply]; funext r t; fin_cases t; rfl
    · funext _; apply LinearMap.ext; intro _; funext t; exact t.elim0
    · funext _; apply LinearMap.ext; intro _; funext t; exact t.elim0
    · funext hd; apply (finLinEquiv R m (Fin 1 → R)).injective
      rw [(finLinEquiv R m (Fin 1 → R)).apply_symm_apply]; funext r t; fin_cases t; rfl
    · funext hd; apply (finLinEquiv R 3 (Fin 1 → R)).injective
      rw [(finLinEquiv R 3 (Fin 1 → R)).apply_symm_apply]; funext r t; fin_cases t; rfl
    · funext _; apply LinearMap.ext; intro _; funext t; exact t.elim0
    · funext _; apply LinearMap.ext; intro _; funext t; exact t.elim0
    · funext hd; apply (finLinEquiv R (m + 1) (Fin 1 → R)).injective
      rw [(finLinEquiv R (m + 1) (Fin 1 → R)).apply_symm_apply]; funext r t; fin_cases t; rfl
  right_inv p := by
    refine Prod.ext (Prod.ext (funext fun hs ↦ funext fun k ↦ funext fun t ↦ ?_)
      (funext fun hs ↦ funext fun k ↦ funext fun t ↦ ?_))
      (Prod.ext (funext fun hs ↦ funext fun k ↦ funext fun t ↦ ?_)
      (funext fun hs ↦ funext fun k ↦ funext fun t ↦ ?_))
    · dsimp only; rw [(finLinEquiv R 4 (Fin 1 → R)).apply_symm_apply]
    · dsimp only; rw [(finLinEquiv R 3 (Fin 1 → R)).apply_symm_apply]
    · dsimp only; rw [(finLinEquiv R m (Fin 1 → R)).apply_symm_apply]
    · dsimp only; rw [(finLinEquiv R (m + 1) (Fin 1 → R)).apply_symm_apply]
  map_add' _ _ := Prod.ext (Prod.ext (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ rfl)
    (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ rfl))
    (Prod.ext (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ rfl)
    (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ rfl))
  map_smul' _ _ := Prod.ext (Prod.ext (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ rfl)
    (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ rfl))
    (Prod.ext (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ rfl)
    (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ rfl))

/-- Contraction of the `𝒪(2)` summand `twoTermComplex 1 (-leftSymPolyOp 3 3)` to `zero`. -/
def nAbvOSDR :
    SDR (SDR.twoTermComplex (R := R) 1 ((-1 : ℤˣ) • leftSymPolyOp R R 3 3))
      (GradedComplex.zero R) :=
  ((SDR.ofIso (twoTermSignIso 1 (leftSymPolyOp R R 3 3) (-1))).trans
    (leftSymPolySDR R R 1 3 3 (le_refl 3))).trans
    (singleFin0ZeroSDR 1 R)

/-- Strip leading `zero` from `(zero R).prod H`. -/
def stripProdZeroLeft (H : GradedComplex R) :
    GradedIso ((GradedComplex.zero R).prod H) H where
  e _ :=
    { toFun := fun p ↦ p.2
      invFun := fun b ↦ (PUnit.unit, b)
      left_inv := fun ⟨PUnit.unit, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  comm _ _ := rfl

/-- SDR of `nAbvComplex R i j` onto `singleComplex 1 (Fin (i + 1) → R)`. -/
def nAbvSDR (i j : ℕ) :
    SDR (nAbvComplex R i j) (SDR.singleComplex (R := R) 1 (Fin (i + 1) → R)) :=
  match i with
  | 0 =>
    let iso : GradedIso (nAbvComplex R 0 j)
        ((SDR.twoTermComplex (R := R) 1 ((-1 : ℤˣ) • leftSymPolyOp R R 3 3)).prod
         (SDR.twoTermComplex (R := R) 1 ((-1 : ℤˣ) • leftSymPolyOp R R 3 2))) :=
      { e := nAbvEquivPoly R 0 j (Or.inl rfl)
        comm := fun s b ↦ by
          refine Prod.ext (Prod.ext (funext fun hs ↦ funext fun k ↦ funext fun t ↦ ?_)
            (funext fun hs ↦ funext fun k ↦ funext fun t ↦ ?_))
            (Prod.ext (funext fun hs ↦ funext fun k ↦ funext fun t ↦ ?_)
            (funext fun hs ↦ funext fun k ↦ funext fun t ↦ ?_))
          · have h0 := congrFun (nAbv_d_fst_eq_zero R 0 j s b) k
            change (0 : R) = finLinEquiv R 7 (Fin 1 → R) ((((nAbvComplex R 0 j).d s b).1 k).f00 _) _ 0
            rw [h0]; rfl
          · have hs1 : s = 1 := by have := hs.down; omega
            subst hs1
            change (((-1 : ℤˣ) • leftSymPolyOp R R 3 3) _) k t = _
            rw [LinearMap.smul_apply, Units.neg_smul, one_smul]
            exact (nAbv_d_f00_O2 R 0 j b k t).symm
          · have h0 := congrFun (nAbv_d_fst_eq_zero R 0 j s b) k
            change (0 : R) = finLinEquiv R 7 (Fin 1 → R) ((((nAbvComplex R 0 j).d s b).1 k).f00 _) _ 0
            rw [h0]; rfl
          · have hs1 : s = 1 := by have := hs.down; omega
            subst hs1
            change (((-1 : ℤˣ) • leftSymPolyOp R R 3 2) _) k t = _
            rw [LinearMap.smul_apply, Units.neg_smul, one_smul]
            exact (nAbv_d_f00_P1 R 0 j (Or.inl rfl) b k t).symm }
    let sP := ((SDR.ofIso (twoTermSignIso 1 (leftSymPolyOp R R 3 2) (-1))).trans
      (leftSymPolySDR R R 1 3 2 (by omega))).trans
      (SDR.ofIso (singleComplexIso 1 (finFunCongr R R (by omega))))
    ((SDR.ofIso iso).trans ((nAbvOSDR R).prod sP)).trans
      (SDR.ofIso (stripProdZeroLeft R _))
  | 1 =>
    let iso : GradedIso (nAbvComplex R 1 j)
        ((SDR.twoTermComplex (R := R) 1 ((-1 : ℤˣ) • leftSymPolyOp R R 3 3)).prod
         (SDR.twoTermComplex (R := R) 1 ((-1 : ℤˣ) • leftSymPolyOp R R 3 1))) :=
      { e := nAbvEquivPoly R 1 j (Or.inr (Or.inl rfl))
        comm := fun s b ↦ by
          refine Prod.ext (Prod.ext (funext fun hs ↦ funext fun k ↦ funext fun t ↦ ?_)
            (funext fun hs ↦ funext fun k ↦ funext fun t ↦ ?_))
            (Prod.ext (funext fun hs ↦ funext fun k ↦ funext fun t ↦ ?_)
            (funext fun hs ↦ funext fun k ↦ funext fun t ↦ ?_))
          · have h0 := congrFun (nAbv_d_fst_eq_zero R 1 j s b) k
            change (0 : R) = finLinEquiv R 6 (Fin 1 → R) ((((nAbvComplex R 1 j).d s b).1 k).f00 _) _ 0
            rw [h0]; rfl
          · have hs1 : s = 1 := by have := hs.down; omega
            subst hs1
            change (((-1 : ℤˣ) • leftSymPolyOp R R 3 3) _) k t = _
            rw [LinearMap.smul_apply, Units.neg_smul, one_smul]
            exact (nAbv_d_f00_O2 R 1 j b k t).symm
          · have h0 := congrFun (nAbv_d_fst_eq_zero R 1 j s b) k
            change (0 : R) = finLinEquiv R 6 (Fin 1 → R) ((((nAbvComplex R 1 j).d s b).1 k).f00 _) _ 0
            rw [h0]; rfl
          · have hs1 : s = 1 := by have := hs.down; omega
            subst hs1
            change (((-1 : ℤˣ) • leftSymPolyOp R R 3 1) _) k t = _
            rw [LinearMap.smul_apply, Units.neg_smul, one_smul]
            exact (nAbv_d_f00_P1 R 1 j (Or.inr (Or.inl rfl)) b k t).symm }
    let sP := ((SDR.ofIso (twoTermSignIso 1 (leftSymPolyOp R R 3 1) (-1))).trans
      (leftSymPolySDR R R 1 3 1 (by omega))).trans
      (SDR.ofIso (singleComplexIso 1 (finFunCongr R R (by omega))))
    ((SDR.ofIso iso).trans ((nAbvOSDR R).prod sP)).trans
      (SDR.ofIso (stripProdZeroLeft R _))
  | 2 =>
    let iso : GradedIso (nAbvComplex R 2 j)
        ((SDR.twoTermComplex (R := R) 1 ((-1 : ℤˣ) • leftSymPolyOp R R 3 3)).prod
         (SDR.twoTermComplex (R := R) 1 ((-1 : ℤˣ) • leftSymPolyOp R R 3 0))) :=
      { e := nAbvEquivPoly R 2 j (Or.inr (Or.inr rfl))
        comm := fun s b ↦ by
          refine Prod.ext (Prod.ext (funext fun hs ↦ funext fun k ↦ funext fun t ↦ ?_)
            (funext fun hs ↦ funext fun k ↦ funext fun t ↦ ?_))
            (Prod.ext (funext fun hs ↦ funext fun k ↦ funext fun t ↦ ?_)
            (funext fun hs ↦ funext fun k ↦ funext fun t ↦ t.elim0))
          · have h0 := congrFun (nAbv_d_fst_eq_zero R 2 j s b) k
            change (0 : R) = finLinEquiv R 5 (Fin 1 → R) ((((nAbvComplex R 2 j).d s b).1 k).f00 _) _ 0
            rw [h0]; rfl
          · have hs1 : s = 1 := by have := hs.down; omega
            subst hs1
            change (((-1 : ℤˣ) • leftSymPolyOp R R 3 3) _) k t = _
            rw [LinearMap.smul_apply, Units.neg_smul, one_smul]
            exact (nAbv_d_f00_O2 R 2 j b k t).symm
          · have h0 := congrFun (nAbv_d_fst_eq_zero R 2 j s b) k
            change (0 : R) = finLinEquiv R 5 (Fin 1 → R) ((((nAbvComplex R 2 j).d s b).1 k).f00 _) _ 0
            rw [h0]; rfl }
    let sP := ((SDR.ofIso (twoTermSignIso 1 (leftSymPolyOp R R 3 0) (-1))).trans
      (leftSymPolySDR R R 1 3 0 (by omega))).trans
      (SDR.ofIso (singleComplexIso 1 (finFunCongr R R (by omega))))
    ((SDR.ofIso iso).trans ((nAbvOSDR R).prod sP)).trans
      (SDR.ofIso (stripProdZeroLeft R _))
  | m + 3 =>
    let iso : GradedIso (nAbvComplex R (m + 3) j)
        ((SDR.twoTermComplex (R := R) 1 ((-1 : ℤˣ) • leftSymPolyOp R R 3 3)).prod
         (SDR.twoTermComplex (R := R) 0 ((-1 : ℤˣ) • leftSymDualOp R R 3 m))) :=
      { e := nAbvEquivDual R m j
        comm := fun s b ↦ by
          refine Prod.ext (Prod.ext (funext fun hs ↦ funext fun k ↦ funext fun t ↦ ?_)
            (funext fun hs ↦ funext fun k ↦ funext fun t ↦ ?_))
            (Prod.ext (funext fun hs ↦ funext fun k ↦ funext fun t ↦ ?_)
            (funext fun hs ↦ funext fun k ↦ funext fun t ↦ ?_))
          · have h0 := congrFun (nAbv_d_fst_eq_zero R (m + 3) j s b) k
            change (0 : R) = finLinEquiv R 4 (Fin 1 → R) ((((nAbvComplex R (m + 3) j).d s b).1 k).f00 _) _ 0
            rw [h0]; rfl
          · have hs1 : s = 1 := by have := hs.down; omega
            subst hs1
            change (((-1 : ℤˣ) • leftSymPolyOp R R 3 3) _) k t = _
            rw [LinearMap.smul_apply, Units.neg_smul, one_smul]
            have h := (nAbv_d_f00_O2 R (m + 3) j b k t).symm
            simp only [r1Dim0_2, r1Dim0_3, Nat.zero_add] at h
            exact h
          · have h0 := congrFun (nAbv_d_fst_eq_zero R (m + 3) j s b) k
            change (0 : R) = finLinEquiv R m (Fin 1 → R) ((((nAbvComplex R (m + 3) j).d s b).1 k).f10 _) _ 0
            rw [h0]; rfl
          · have hs0 : s = 0 := by have := hs.down; omega
            subst hs0
            change (((-1 : ℤˣ) • leftSymDualOp R R 3 m) _) k t = _
            rw [LinearMap.smul_apply, Units.neg_smul, one_smul]
            exact (nAbv_d_f10 R m j b k t).symm }
    let sP := ((SDR.ofIso (twoTermSignIso 0 (leftSymDualOp R R 3 m) (-1))).trans
      (leftSymDualSDR R R 0 3 m)).trans
      (SDR.ofIso (singleComplexIso 1 (finFunCongr R R (by omega))))
    ((SDR.ofIso iso).trans ((nAbvOSDR R).prod sP)).trans
      (SDR.ofIso (stripProdZeroLeft R _))

/-! ### Part 3: Merge `NRel3` and `NAbv` to contract `nComplex R i j` to `zero` -/

/-- The induced connecting map `Fin (i + 1) → R →ₗ[R] Fin (i + 1) → R` between `H¹(NAbv)` and
`H²(NRel3)` inside `nComplex`. -/
def nConnectMap (i j : ℕ) : (Fin (i + 1) → R) →ₗ[R] (Fin (i + 1) → R) :=
  twistSingleMap 1 ((nRel3SDR R i j).mergedTwist (nAbvSDR R i j) (splitNSub R i j).δ)

/-- Explicit evaluation of `nAbvSDR.i 1` for `i = 0`. -/
private lemma nAbvSDR_i_zero_f00 (j : ℕ) (c : Fin 1 → R) :
    (((((nAbvSDR R 0 j).i 1 (fun _ ↦ c)).1 0).f00 ⟨by norm_num⟩) (Pi.single 0 1)) 0 = c 0 := by
  change (finLinEquiv R 7 (Fin 1 → R) ((((nAbvSDR R 0 j).i 1 (fun _ ↦ c)).1 0).f00 ⟨by norm_num⟩)) 0 0 = c 0
  change (finLinEquiv R 7 (Fin 1 → R) ((finLinEquiv R 7 (Fin 1 → R)).symm _)) 0 0 = c 0
  rw [(finLinEquiv R 7 (Fin 1 → R)).apply_symm_apply]
  have hpos : (0 : Fin (r1Dim0_3 0 + 4)).1 < r1Dim0_3 0 := by decide
  simp only [hpos, ↓reduceDIte]
  change diagSurjIncl R R 2 3 (fun a ↦ c (a.cast (by omega))) 0 0 = c 0
  simp [diagSurjIncl]

/-- Explicit evaluation of `nAbvSDR.i 1` for `i = 1`. -/
private lemma nAbvSDR_i_one_f00 (j : ℕ) (c : Fin 2 → R) (r : Fin 2) :
    (((((nAbvSDR R 1 j).i 1 (fun _ ↦ c)).1 ⟨r.1, by omega⟩).f00 ⟨by norm_num⟩) (Pi.single 0 1)) 0 =
      c r := by
  change (finLinEquiv R 6 (Fin 1 → R)
    ((((nAbvSDR R 1 j).i 1 (fun _ ↦ c)).1 ⟨r.1, by omega⟩).f00 ⟨by norm_num⟩)) 0 0 = c r
  change (finLinEquiv R 6 (Fin 1 → R) ((finLinEquiv R 6 (Fin 1 → R)).symm _)) 0 0 = c r
  rw [(finLinEquiv R 6 (Fin 1 → R)).apply_symm_apply]
  have hpos : (0 : Fin (r1Dim0_3 1 + 4)).1 < r1Dim0_3 1 := by decide
  simp only [hpos, ↓reduceDIte]
  change diagSurjIncl R R 1 3 (fun a ↦ c (a.cast (by omega))) 0 ⟨r.1, by omega⟩ = c r
  fin_cases r <;> simp [diagSurjIncl]

/-- Explicit evaluation of `nAbvSDR.i 1` (first coordinate) for `i = 2`. -/
private lemma nAbvSDR_i_two_f00 (j : ℕ) (c : Fin 3 → R) (r : Fin 3) :
    (((((nAbvSDR R 2 j).i 1 (fun _ ↦ c)).1 r).f00 ⟨by norm_num⟩) (Pi.single 0 1)) 0 = c r := by
  change (finLinEquiv R 5 (Fin 1 → R)
    ((((nAbvSDR R 2 j).i 1 (fun _ ↦ c)).1 r).f00 ⟨by norm_num⟩)) 0 0 = c r
  change (finLinEquiv R 5 (Fin 1 → R) ((finLinEquiv R 5 (Fin 1 → R)).symm _)) 0 0 = c r
  rw [(finLinEquiv R 5 (Fin 1 → R)).apply_symm_apply]
  have hpos : (0 : Fin (r1Dim0_3 2 + 4)).1 < r1Dim0_3 2 := by decide
  simp only [hpos, ↓reduceDIte]
  change diagSurjIncl R R 0 3 (fun a ↦ c (a.cast (by omega))) 0 r = c r
  fin_cases r <;> simp [diagSurjIncl]

/-- Explicit vanishing of `nAbvSDR.i 1` (second coordinate) for `i = 2`. -/
private lemma nAbvSDR_i_two_snd (j : ℕ) (c : Fin 3 → R) (r : Fin 4) :
    ((nAbvSDR R 2 j).i 1 (fun _ ↦ c)).2 r = 0 := by
  apply Hom2.ext
  · funext hd; exfalso; have := hd.down; dsimp [P1Label.deg] at this; omega
  · funext _; apply LinearMap.ext; intro _; funext t; exact t.elim0
  · funext _; apply LinearMap.ext; intro _; funext t; exact t.elim0
  · funext _; apply LinearMap.ext; intro _; rfl

/-- Explicit vanishing of `nAbvSDR.i 1` (first coordinate) for `i = m + 3`. -/
private lemma nAbvSDR_i_succ3_fst (m j : ℕ) (c : Fin (m + 4) → R) (r : Fin 3) :
    ((nAbvSDR R (m + 3) j).i 1 (fun _ ↦ c)).1 r = 0 := by
  apply Hom2.ext
  · funext hd; apply (finLinEquiv R 4 (Fin 1 → R)).injective
    change (finLinEquiv R 4 (Fin 1 → R) ((finLinEquiv R 4 (Fin 1 → R)).symm _)) =
      (finLinEquiv R 4 (Fin 1 → R)) 0
    rw [(finLinEquiv R 4 (Fin 1 → R)).apply_symm_apply, map_zero]
    funext u t
    change (((nAbvOSDR R).i 1 0).1 ⟨by norm_num⟩ r u) = 0
    rw [map_zero]; rfl
  · funext _; apply LinearMap.ext; intro _; funext t; exact t.elim0
  · funext _; apply LinearMap.ext; intro _; funext t; exact t.elim0
  · funext hd; exfalso; have := hd.down; dsimp [P1Label.deg] at this; omega

/-- Explicit evaluation of `nAbvSDR.i 1` (second coordinate) for `i = m + 3`. -/
private lemma nAbvSDR_i_succ3_snd (m j : ℕ) (c : Fin (m + 4) → R) (r : Fin 4) (u : Fin (m + 1)) :
    finLinEquiv R (m + 1) (Fin 1 → R)
      ((((nAbvSDR R (m + 3) j).i 1 (fun _ ↦ c)).2 r).f10 ⟨by norm_num⟩) u 0 =
      -(if r.1 = 0 then -(diagInjIncl R R 3 m (fun a ↦ c (a.cast (by omega))) r u)
        else diagInjIncl R R 3 m (fun a ↦ c (a.cast (by omega))) r u) := by
  change (finLinEquiv R (m + 1) (Fin 1 → R) ((finLinEquiv R (m + 1) (Fin 1 → R)).symm _)) u 0 = _
  rw [(finLinEquiv R (m + 1) (Fin 1 → R)).apply_symm_apply]
  change (((-1 : ℤˣ) • (negateIdx0 R 3 (Fin (m + 1) → R)
    (diagInjIncl R R 3 m (finFunCongr R R (by omega) c)))) r u) = _
  simp only [Units.neg_smul, one_smul, Pi.neg_apply, negateIdx0, LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk, finFunCongr]
  by_cases hr0 : r.1 = 0 <;> simp [hr0]

/-- For `i = 0`, `nConnectMap` is `-id`. -/
private lemma nConnectMap_zero (j : ℕ) (c : Fin 1 → R) :
    nConnectMap R 0 j c = -c := by
  funext d; fin_cases d
  have hb0 := nAbvSDR_i_zero_f00 R j c
  change ((((splitNSub R 0 j).δ 1 ((nAbvSDR R 0 j).i 1 (fun _ ↦ c))).1 0).f00 ⟨by norm_num⟩
    (Pi.single 0 1)) 0 = -c 0
  generalize ((nAbvSDR R 0 j).i 1 (fun _ ↦ c)) = b at hb0 ⊢
  set x : LayerNX R 0 j 1 := (layerNSplitEquiv R 0 j 1).symm (0, b)
  set f : P1Var0 R 0 j 1 := layerNToP1Var R 0 j 1 x
  have hV0 : ∀ v, (graphRaw R j).labelEnd (.rel3 0) (p1VVal f v) =
      p1VVal f ((graphRaw R 0).labelEnd (.rel3 0) v) := fun _ ↦ by rw [p1VVal_layerNToP1Var]; simp
  change (((p1VarToCoord R 0 j (1 + 1) (p1VarD f)).2 ⟨.rel3 0, rfl⟩).f00 ⟨by norm_num⟩ (Pi.single 0 1)) 0 = -c 0
  rw [p1VarD_coord_f00_of_zeroV R f ⟨.rel3 0, rfl⟩ hV0 (by norm_num), gradedSign_one_val,
    neg_smul, one_smul]
  congr 1
  dsimp only [p1LabelBoundary, ah1, xR, av, aM]
  rw [p1AVal_sub_path, p1AVal_layerNToP1Var_of_ne1 R x ⟨.mn 0, rfl⟩ (by decide), sub_zero,
    p1AVal_mul_pA_of_right_act_zero R f _ ⟨.abv 2 0, rfl⟩ rfl,
    p1AVal_layerNToP1Var_of_layer1 R x ⟨.abv 2 0, rfl⟩ rfl, singleV_apply_self]
  have hact : (((graphRaw R 0).action false (pA R (withPin := false) .h1 rfl *
      pA R (withPin := false) (.kron 1 true) rfl)).unop
      (singleV R (graphRaw R 0) 1 (Pi.single 0 1, 0))) 3 = (Pi.single 0 1, 0) := by
    rw [P1ZeroDiffRaw.action_mul, LinearMap.comp_apply, P1ZeroDiffRaw.action_pA,
      P1ZeroDiffRaw.action_pA, (graphRaw R 0).labelEnd_apply_self]
    have h1 : ((graphRaw R 0).labelEnd .h1 (singleV R (graphRaw R 0) 1 (Pi.single 0 1, 0))) 2 =
        (Pi.single 0 1, 0) := by
      rw [(graphRaw R 0).labelEnd_apply_self]
      change (if h0 : (0 : ℤ) = 0 then
          (graphAct00 R 0 .h1 rfl ((singleV R (graphRaw R 0) 1 (Pi.single 0 1, 0) 1).1),
           graphAct11 R 0 .h1 rfl ((singleV R (graphRaw R 0) 1 (Pi.single 0 1, 0) 1).2))
        else _) = _
      rw [dif_tN rfl, singleV_apply_self]
      refine Prod.ext (funext fun u ↦ ?_) (funext fun u ↦ u.elim0)
      fin_cases u <;> simp [graphAct00, mkLM]
    change (if h0 : (0 : ℤ) = 0 then
        (graphAct00 R 0 (.kron 1 true) rfl (((graphRaw R 0).labelEnd .h1 _ 2).1),
         graphAct11 R 0 (.kron 1 true) rfl (((graphRaw R 0).labelEnd .h1 _ 2).2))
      else _) = _
    rw [dif_tN rfl, h1]
    refine Prod.ext (funext fun u ↦ ?_) (funext fun u ↦ u.elim0)
    fin_cases u <;> simp [graphAct00, mkLM]
  rw [hact]
  change ((b.1 0).toLM (Pi.single 0 1, 0)).1 0 = c 0
  dsimp only [Hom2.toLM, LinearMap.coe_mk, AddHom.coe_mk]
  rw [dif_tN (by norm_num : (0 : ℤ) + (1 - 1) = 0)]
  exact hb0

/-- For `i = 1`, `nConnectMap` is `-id`. -/
private lemma nConnectMap_one (j : ℕ) (c : Fin 2 → R) :
    nConnectMap R 1 j c = -c := by
  funext d
  have hb := nAbvSDR_i_one_f00 R j c
  change ((((splitNSub R 1 j).δ 1 ((nAbvSDR R 1 j).i 1 (fun _ ↦ c))).1 d).f00 ⟨by norm_num⟩
    (Pi.single 0 1)) 0 = -c d
  generalize ((nAbvSDR R 1 j).i 1 (fun _ ↦ c)) = b at hb ⊢
  set x : LayerNX R 1 j 1 := (layerNSplitEquiv R 1 j 1).symm (0, b)
  set f : P1Var0 R 1 j 1 := layerNToP1Var R 1 j 1 x
  have hV0 : ∀ v, (graphRaw R j).labelEnd (.rel3 d) (p1VVal f v) =
      p1VVal f ((graphRaw R 1).labelEnd (.rel3 d) v) := fun _ ↦ by rw [p1VVal_layerNToP1Var]; simp
  have hact : (((graphRaw R 1).action false (pA R (withPin := false) .h1 rfl *
      pA R (withPin := false) (.kron 1 true) rfl)).unop
      (singleV R (graphRaw R 1) 1 (Pi.single 0 1, 0))) 3 = (Pi.single 0 1, 0) := by
    rw [P1ZeroDiffRaw.action_mul, LinearMap.comp_apply, P1ZeroDiffRaw.action_pA,
      P1ZeroDiffRaw.action_pA, (graphRaw R 1).labelEnd_apply_self]
    have h1 : ((graphRaw R 1).labelEnd .h1 (singleV R (graphRaw R 1) 1 (Pi.single 0 1, 0))) 2 =
        (Pi.single 0 1, 0) := by
      rw [(graphRaw R 1).labelEnd_apply_self]
      change (if h0 : (0 : ℤ) = 0 then
          (graphAct00 R 1 .h1 rfl ((singleV R (graphRaw R 1) 1 (Pi.single 0 1, 0) 1).1),
           graphAct11 R 1 .h1 rfl ((singleV R (graphRaw R 1) 1 (Pi.single 0 1, 0) 1).2))
        else _) = _
      rw [dif_tN rfl, singleV_apply_self]
      refine Prod.ext (funext fun u ↦ ?_) (funext fun u ↦ u.elim0)
      fin_cases u <;> simp [graphAct00, mkLM]
    change (if h0 : (0 : ℤ) = 0 then
        (graphAct00 R 1 (.kron 1 true) rfl (((graphRaw R 1).labelEnd .h1 _ 2).1),
         graphAct11 R 1 (.kron 1 true) rfl (((graphRaw R 1).labelEnd .h1 _ 2).2))
      else _) = _
    rw [dif_tN rfl, h1]
    refine Prod.ext (funext fun u ↦ ?_) (funext fun u ↦ u.elim0)
    fin_cases u <;> simp [graphAct00, mkLM]
  change (((p1VarToCoord R 1 j (1 + 1) (p1VarD f)).2 ⟨.rel3 d, rfl⟩).f00 ⟨by norm_num⟩ (Pi.single 0 1)) 0 = -c d
  rw [p1VarD_coord_f00_of_zeroV R f ⟨.rel3 d, rfl⟩ hV0 (by norm_num), gradedSign_one_val,
    neg_smul, one_smul]
  congr 1
  fin_cases d
  · dsimp only [p1LabelBoundary, ah1, xR, av, aM]
    rw [p1AVal_sub_path, p1AVal_layerNToP1Var_of_ne1 R x ⟨.mn 0, rfl⟩ (by decide), sub_zero,
      p1AVal_mul_pA_of_right_act_zero R f _ ⟨.abv 2 0, rfl⟩ rfl,
      p1AVal_layerNToP1Var_of_layer1 R x ⟨.abv 2 0, rfl⟩ rfl, singleV_apply_self, hact]
    change ((b.1 0).toLM (Pi.single 0 1, 0)).1 0 = c 0
    dsimp only [Hom2.toLM, LinearMap.coe_mk, AddHom.coe_mk]
    rw [dif_tN (by norm_num : (0 : ℤ) + (1 - 1) = 0)]
    exact hb 0
  · dsimp only [p1LabelBoundary, ah1, xR, av]
    rw [p1AVal_mul_pA_of_right_act_zero R f _ ⟨.abv 2 1, rfl⟩ rfl,
      p1AVal_layerNToP1Var_of_layer1 R x ⟨.abv 2 1, rfl⟩ rfl, singleV_apply_self, hact]
    change ((b.1 1).toLM (Pi.single 0 1, 0)).1 0 = c 1
    dsimp only [Hom2.toLM, LinearMap.coe_mk, AddHom.coe_mk]
    rw [dif_tN (by norm_num : (0 : ℤ) + (1 - 1) = 0)]
    exact hb 1

/-- For `i = 2`, `nConnectMap` is `+id`. -/
private lemma nConnectMap_two (j : ℕ) (c : Fin 3 → R) :
    nConnectMap R 2 j c = c := by
  funext d
  have hb1 := nAbvSDR_i_two_f00 R j c
  have hb2 := nAbvSDR_i_two_snd R j c
  change (diagInjProj R R 2 0 (negateIdx0 R 2 (Fin 1 → R)
    (fun k r ↦ finLinEquiv R 1 (Fin 1 → R)
      ((((splitNSub R 2 j).δ 1 ((nAbvSDR R 2 j).i 1 (fun _ ↦ c))).2 k).f10 ⟨by norm_num⟩) r 0)))
    (d.cast (by omega)) = c d
  generalize ((nAbvSDR R 2 j).i 1 (fun _ ↦ c)) = b at hb1 hb2 ⊢
  set x : LayerNX R 2 j 1 := (layerNSplitEquiv R 2 j 1).symm (0, b)
  set f : P1Var0 R 2 j 1 := layerNToP1Var R 2 j 1 x
  have hV0 : ∀ k : Fin 3, ∀ v, (graphRaw R j).labelEnd (.rel3S k) (p1VVal f v) =
      p1VVal f ((graphRaw R 2).labelEnd (.rel3S k) v) := fun _ _ ↦ by rw [p1VVal_layerNToP1Var]; simp
  have h0_rel3 : ∀ (r : Fin 2) (v : (graphRaw R 2).Carrier),
      p1AVal f (pA R (withPin := false) (.rel3 r) rfl) v = 0 := fun r v ↦ by
    rw [p1AVal_layerNToP1Var_of_layer1 R x ⟨.rel3 r, rfl⟩ rfl v]
    have hx0 : x ⟨⟨.rel3 r, rfl⟩, rfl⟩ = 0 := rfl
    rw [hx0, Hom2.toLM_zero, LinearMap.zero_apply, map_zero]
  have h0_avR : ∀ (r : Fin 4) (v : (graphRaw R 2).Carrier),
      p1AVal f (pA R (withPin := false) (.abvR 2 r) rfl) v = 0 := fun r v ↦ by
    rw [p1AVal_layerNToP1Var_of_layer1 R x ⟨.abvR 2 r, rfl⟩ rfl v]
    have hxr : x ⟨⟨.abvR 2 r, rfl⟩, rfl⟩ = b.2 r := rfl
    rw [hxr, hb2 r, Hom2.toLM_zero, LinearMap.zero_apply, map_zero]
  have hact_h0 : ((graphRaw R 2).labelEnd .h0 (singleV R (graphRaw R 2) 0 (0, Pi.single 0 1))) 3 =
      (Pi.single 0 1, 0) := by
    rw [(graphRaw R 2).labelEnd_apply_self]
    change (if h0 : (-1 : ℤ) = 0 then _ else if h1 : (-1 : ℤ) = -1 then
        (graphAct10 R 2 .h0 rfl ((singleV R (graphRaw R 2) 0 (0, Pi.single 0 1) 0).2), 0) else 0) = _
    rw [dif_fN (by norm_num : ¬ ((-1 : ℤ) = 0)), dif_tN rfl, singleV_apply_self]
    refine Prod.ext (funext fun u ↦ ?_) rfl
    fin_cases u <;> simp [graphAct10, mkLM]
  have hstep : ∀ (r : Fin 3),
      (p1AVal f (ah0 R * av R r) (singleV R (graphRaw R 2) 0 (0, Pi.single 0 1)) 4).1 0 = c r := by
    intro r
    rw [p1AVal_mul_pA_of_right_act_zero R f _ ⟨.abv 2 r, rfl⟩ rfl,
      P1ZeroDiffRaw.action_pA, p1AVal_layerNToP1Var_of_layer1 R x ⟨.abv 2 r, rfl⟩ rfl,
      singleV_apply_self, hact_h0]
    change ((b.1 r).toLM (Pi.single 0 1, 0)).1 0 = c r
    dsimp only [Hom2.toLM, LinearMap.coe_mk, AddHom.coe_mk]
    rw [dif_tN (by norm_num : (0 : ℤ) + (1 - 1) = 0)]
    exact hb1 r
  have hrel3S : ∀ k : Fin 3,
      ((((splitNSub R 2 j).δ 1 b).2 k).f10 ⟨by norm_num⟩ (Pi.single 0 1)) 0 =
        if k.1 = 0 then -(c 0) else c k := by
    intro k
    change (((p1VarToCoord R 2 j (1 + 1) (p1VarD f)).2 ⟨.rel3S k, rfl⟩).f10 ⟨by norm_num⟩ (Pi.single 0 1)) 0 = _
    rw [p1VarD_coord_f10_of_zeroV R f ⟨.rel3S k, rfl⟩ (hV0 k) (by norm_num), gradedSign_one_val,
      neg_smul, one_smul, neg_neg]
    have hR0 : ∀ (u : pathAlgebra R (P1V false)) (l : P1Label) (hl0 : l.isPin = false)
        (hz : l.isZeroOnGraph = true)
        (hfl : ∀ v, p1AVal f (pA R (withPin := false) l hl0) v = 0),
        ∀ v, p1AVal f (u * pA R (withPin := false) l hl0) v = 0 :=
      fun u l hl0 hz hfl ↦ p1AVal_mul_zero_of_right R f u hfl (action_unop_pA_eq_zero R j l hl0 hz)
    fin_cases k
    · dsimp only [p1LabelBoundary, yP, ar3, ah0, av, xP, ah1, avR, aMR]
      rw [p1AVal_sub_path, hR0 _ (.rel3 0) rfl rfl (h0_rel3 0), zero_sub, p1AVal_sub_path,
        p1AVal_layerNToP1Var_of_ne1 R x ⟨.mnR 0 false, rfl⟩ (by decide), sub_zero,
        p1AVal_add_path, hR0 _ (.abvR 2 0) rfl rfl (h0_avR 0), add_zero]
      change -(p1AVal f (ah0 R * av R 0) _ 4).1 0 = -(c 0)
      rw [hstep 0]
    · dsimp only [p1LabelBoundary, xP, yP, ar3, ah0, av, ah1, avR, aMR]
      rw [p1AVal_sub_path, p1AVal_sub_zero R f (hR0 _ (.rel3 0) rfl rfl (h0_rel3 0))
          (hR0 _ (.rel3 1) rfl rfl (h0_rel3 1)), zero_sub, p1AVal_sub_path,
        p1AVal_layerNToP1Var_of_ne1 R x ⟨.mnR 0 true, rfl⟩ (by decide), sub_zero,
        p1AVal_add_path, hR0 _ (.abvR 2 1) rfl rfl (h0_avR 1), add_zero, p1AVal_neg_path]
      change -(-(p1AVal f (ah0 R * av R 1) _ 4).1 0) = c 1
      rw [neg_neg, hstep 1]
    · dsimp only [p1LabelBoundary, xP, yP, ar3, ah0, av, ah1, avR]
      rw [p1AVal_sub_path, hR0 _ (.rel3 1) rfl rfl (h0_rel3 1), zero_sub, p1AVal_add_path,
        hR0 _ (.abvR 2 3) rfl rfl (h0_avR 3), add_zero, p1AVal_add_path,
        hR0 _ (.abvR 2 2) rfl rfl (h0_avR 2), add_zero, p1AVal_neg_path]
      change -(-(p1AVal f (ah0 R * av R 2) _ 4).1 0) = c 2
      rw [neg_neg, hstep 2]
  fin_cases d
  all_goals
    simp only [diagInjProj, negateIdx0, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.coe_mk,
      Fin.isValue, Fin.cast_mk]
    rw [Fin.sum_univ_three]
    simp [finLinEquiv_apply, hrel3S]

/-- Explicit formula for `nRel3SDR.p 2` when `i = k + 2`. -/
private lemma nRel3SDR_p_succ2 (k j : ℕ) (y : NRel3X R (k + 2) j 2) (d : Fin (k + 3)) :
    (nRel3SDR R (k + 2) j).p 2 y ⟨rfl⟩ d =
      diagInjProj R R 2 k (negateIdx0 R 2 (Fin (k + 1) → R)
        (fun k' t' ↦ finLinEquiv R (k + 1) (Fin 1 → R) ((y.2 k').f10 ⟨by norm_num⟩) t' 0))
        (d.cast (by omega)) := rfl

/-- Explicit unfolding of `nConnectMap` into `nRel3SDR.p 2 ∘ δ 1 ∘ nAbvSDR.i 1`. -/
private lemma nConnectMap_apply (i j : ℕ) (c : Fin (i + 1) → R) (d : Fin (i + 1)) :
    nConnectMap R i j c d =
      (nRel3SDR R i j).p 2 ((splitNSub R i j).δ 1 ((nAbvSDR R i j).i 1 (fun _ ↦ c))) ⟨rfl⟩ d := rfl

/-- Compute the three `rel3S` components of `splitNSub.δ 1 b` for `i = m + 3`. -/
private lemma nConnectMap_succ3_rel3S (m j : ℕ) (c : Fin (m + 4) → R)
    (b : NAbvX R (m + 3) j 1)
    (hb1 : ∀ r : Fin 3, b.1 r = 0)
    (hb2 : ∀ (r : Fin 4) (u : Fin (m + 1)),
      finLinEquiv R (m + 1) (Fin 1 → R) ((b.2 r).f10 ⟨by norm_num⟩) u 0 =
        -(if r.1 = 0 then -(diagInjIncl R R 3 m (fun a ↦ c (a.cast (by omega))) r u)
          else diagInjIncl R R 3 m (fun a ↦ c (a.cast (by omega))) r u)) :
    (∀ t : Fin (m + 2),
      -((((splitNSub R (m + 3) j).δ 1 b).2 0).f10 ⟨by norm_num⟩ (Pi.single t 1)) 0 =
        if ht : t.1 < m + 1 then c ⟨t.1, by omega⟩ else 0) ∧
    (∀ t : Fin (m + 2),
      ((((splitNSub R (m + 3) j).δ 1 b).2 1).f10 ⟨by norm_num⟩ (Pi.single t 1)) 0 =
        if t.1 = m then c ⟨m + 1, by omega⟩ else 0) ∧
    (∀ t : Fin (m + 2),
      ((((splitNSub R (m + 3) j).δ 1 b).2 2).f10 ⟨by norm_num⟩ (Pi.single t 1)) 0 =
        (if t.1 = m then c ⟨m + 2, by omega⟩ else 0) +
        (if t.1 = m + 1 then c ⟨m + 3, by omega⟩ else 0)) := by
  set x : LayerNX R (m + 3) j 1 := (layerNSplitEquiv R (m + 3) j 1).symm (0, b)
  set f : P1Var0 R (m + 3) j 1 := layerNToP1Var R (m + 3) j 1 x
  have hV0 : ∀ k : Fin 3, ∀ v, (graphRaw R j).labelEnd (.rel3S k) (p1VVal f v) =
      p1VVal f ((graphRaw R (m + 3)).labelEnd (.rel3S k) v) := fun _ _ ↦ by rw [p1VVal_layerNToP1Var]; simp
  have h0_rel3 : ∀ (r : Fin 2) (v : (graphRaw R (m + 3)).Carrier),
      p1AVal f (pA R (withPin := false) (.rel3 r) rfl) v = 0 := fun r v ↦ by
    rw [p1AVal_layerNToP1Var_of_layer1 R x ⟨.rel3 r, rfl⟩ rfl v]
    have hx0 : x ⟨⟨.rel3 r, rfl⟩, rfl⟩ = 0 := rfl
    rw [hx0, Hom2.toLM_zero, LinearMap.zero_apply, map_zero]
  have h0_av : ∀ (r : Fin 3) (v : (graphRaw R (m + 3)).Carrier),
      p1AVal f (pA R (withPin := false) (.abv 2 r) rfl) v = 0 := fun r v ↦ by
    rw [p1AVal_layerNToP1Var_of_layer1 R x ⟨.abv 2 r, rfl⟩ rfl v]
    have hxr : x ⟨⟨.abv 2 r, rfl⟩, rfl⟩ = b.1 r := rfl
    rw [hxr, hb1 r, Hom2.toLM_zero, LinearMap.zero_apply, map_zero]
  have hR0 : ∀ (u : pathAlgebra R (P1V false)) (l : P1Label) (hl0 : l.isPin = false)
      (hz : l.isZeroOnGraph = true)
      (hfl : ∀ v, p1AVal f (pA R (withPin := false) l hl0) v = 0),
      ∀ v, p1AVal f (u * pA R (withPin := false) l hl0) v = 0 :=
    fun u l hl0 hz hfl ↦ p1AVal_mul_zero_of_right R f u hfl (action_unop_pA_eq_zero R j l hl0 hz)
  have hstep : ∀ (isX : Bool) (r : Fin 4) (t : Fin (m + 2)),
      (p1AVal f (pA R (withPin := false) (.kron 0 isX) rfl * ah1 R * avR R r)
        (singleV R (graphRaw R (m + 3)) 0 (0, Pi.single t 1)) 4).1 0 =
      ((b.2 r).f10 ⟨by norm_num⟩ (graphAct11 R (m + 3) (.kron 0 isX) rfl (Pi.single t 1))) 0 := by
    intro isX r t
    rw [p1AVal_mul_pA_of_right_act_zero R f _ ⟨.abvR 2 r, rfl⟩ rfl,
      p1AVal_layerNToP1Var_of_layer1 R x ⟨.abvR 2 r, rfl⟩ rfl, singleV_apply_self]
    have hact : (((graphRaw R (m + 3)).action false (pA R (withPin := false) (.kron 0 isX) rfl *
        ah1 R)).unop (singleV R (graphRaw R (m + 3)) 0 (0, Pi.single t 1))) 2 =
        (0, graphAct11 R (m + 3) (.kron 0 isX) rfl (Pi.single t 1)) := by
      rw [P1ZeroDiffRaw.action_mul, LinearMap.comp_apply, P1ZeroDiffRaw.action_pA,
        P1ZeroDiffRaw.action_pA, (graphRaw R (m + 3)).labelEnd_apply_self]
      have h1 : ((graphRaw R (m + 3)).labelEnd (.kron 0 isX)
          (singleV R (graphRaw R (m + 3)) 0 (0, Pi.single t 1))) 1 =
          (0, graphAct11 R (m + 3) (.kron 0 isX) rfl (Pi.single t 1)) := by
        rw [(graphRaw R (m + 3)).labelEnd_apply_self]
        change (if h0 : (0 : ℤ) = 0 then
            (graphAct00 R (m + 3) (.kron 0 isX) rfl ((singleV R (graphRaw R (m + 3)) 0 (0, Pi.single t 1) 0).1),
             graphAct11 R (m + 3) (.kron 0 isX) rfl ((singleV R (graphRaw R (m + 3)) 0 (0, Pi.single t 1) 0).2))
          else _) = _
        rw [dif_tN rfl, singleV_apply_self]
        exact Prod.ext (map_zero _) rfl
      change (if h0 : (0 : ℤ) = 0 then
          (graphAct00 R (m + 3) .h1 rfl (((graphRaw R (m + 3)).labelEnd (.kron 0 isX) _ 1).1),
           graphAct11 R (m + 3) .h1 rfl (((graphRaw R (m + 3)).labelEnd (.kron 0 isX) _ 1).2))
        else _) = _
      rw [dif_tN rfl, h1]
      exact Prod.ext (map_zero _) rfl
    rw [hact]
    change ((b.2 r).toLM (0, graphAct11 R (m + 3) (.kron 0 isX) rfl (Pi.single t 1))).1 0 = _
    dsimp only [Hom2.toLM, LinearMap.coe_mk, AddHom.coe_mk]
    rw [dif_fN (by norm_num : ¬ ((-1 : ℤ) + (1 - 1) = 0)),
      dif_fN (by norm_num : ¬ ((-1 : ℤ) + (1 - 1) = 1)),
      dif_tN (by norm_num : (-1 : ℤ) + (1 - 1) = -1)]
  have hval : ∀ (k : Fin 3) (t : Fin (m + 2)),
      ((((splitNSub R (m + 3) j).δ 1 b).2 k).f10 ⟨by norm_num⟩ (Pi.single t 1)) 0 =
        (p1AVal f (p1LabelBoundary R (withPin := false) (.rel3S k))
          (singleV R (graphRaw R (m + 3)) 0 (0, Pi.single t 1)) 4).1 0 := by
    intro k t
    change (((p1VarToCoord R (m + 3) j (1 + 1) (p1VarD f)).2 ⟨.rel3S k, rfl⟩).f10 ⟨by norm_num⟩ (Pi.single t 1)) 0 = _
    rw [p1VarD_coord_f10_of_zeroV R f ⟨.rel3S k, rfl⟩ (hV0 k) (by norm_num), gradedSign_one_val,
      neg_smul, one_smul, neg_neg]
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [hval 0 t]
    dsimp only [p1LabelBoundary, yP, ar3, ah0, av, xP, ah1, avR, aMR]
    rw [p1AVal_sub_path, hR0 _ (.rel3 0) rfl rfl (h0_rel3 0), zero_sub, p1AVal_sub_path,
      p1AVal_layerNToP1Var_of_ne1 R x ⟨.mnR 0 false, rfl⟩ (by decide), sub_zero,
      p1AVal_add_path, hR0 _ (.abv 2 0) rfl rfl (h0_av 0), zero_add]
    change -(-(p1AVal f (pA R (withPin := false) (.kron 0 true) rfl * ah1 R * avR R 0) _ 4).1 0) = _
    rw [neg_neg, hstep true 0 t]
    change finLinEquiv R (m + 2) (Fin 1 → R) (((b.2 0).f10 ⟨by norm_num⟩).comp (dualMulX R (m + 1))) t 0 = _
    rw [finLinEquiv_comp_dualMulX]
    by_cases ht : t.1 < m + 1
    · rw [dif_tN ht, dif_tN ht, hb2 0 ⟨t.1, ht⟩]
      simp [diagInjIncl]
    · rw [dif_fN ht, dif_fN ht]; rfl
  · rw [hval 1 t]
    dsimp only [p1LabelBoundary, xP, yP, ar3, ah0, av, ah1, avR, aMR]
    rw [p1AVal_sub_path, p1AVal_sub_zero R f (hR0 _ (.rel3 0) rfl rfl (h0_rel3 0))
        (hR0 _ (.rel3 1) rfl rfl (h0_rel3 1)), zero_sub, p1AVal_sub_path,
      p1AVal_layerNToP1Var_of_ne1 R x ⟨.mnR 0 true, rfl⟩ (by decide), sub_zero,
      p1AVal_add_path, p1AVal_neg_zero R f (hR0 _ (.abv 2 1) rfl rfl (h0_av 1)), zero_add]
    change -(p1AVal f (pA R (withPin := false) (.kron 0 true) rfl * ah1 R * avR R 1) _ 4).1 0 = _
    rw [hstep true 1 t]
    change -(finLinEquiv R (m + 2) (Fin 1 → R) (((b.2 1).f10 ⟨by norm_num⟩).comp (dualMulX R (m + 1))) t 0) = _
    rw [finLinEquiv_comp_dualMulX]
    by_cases ht : t.1 < m + 1
    · rw [dif_tN ht, hb2 1 ⟨t.1, ht⟩]
      simp only [Fin.val_one, neg_neg, diagInjIncl, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hm : t.1 = m
      · simp [hm]; congr 1; ext; simp; omega
      · simp [hm]
    · rw [dif_fN ht]
      have hne : t.1 ≠ m := by omega
      simp [hne]
  · rw [hval 2 t]
    dsimp only [p1LabelBoundary, xP, yP, ar3, ah0, av, ah1, avR]
    rw [p1AVal_sub_path, hR0 _ (.rel3 1) rfl rfl (h0_rel3 1), zero_sub, p1AVal_add_path,
      p1AVal_add_path, p1AVal_neg_zero R f (hR0 _ (.abv 2 2) rfl rfl (h0_av 2)), zero_add]
    change -((p1AVal f (pA R (withPin := false) (.kron 0 true) rfl * ah1 R * avR R 2) _ 4).1 0 +
      (p1AVal f (pA R (withPin := false) (.kron 0 false) rfl * ah1 R * avR R 3) _ 4).1 0) = _
    rw [hstep true 2 t, hstep false 3 t, neg_add]
    change -(finLinEquiv R (m + 2) (Fin 1 → R) (((b.2 2).f10 ⟨by norm_num⟩).comp (dualMulX R (m + 1))) t 0) +
      -(finLinEquiv R (m + 2) (Fin 1 → R) (((b.2 3).f10 ⟨by norm_num⟩).comp (dualMulY R (m + 1))) t 0) = _
    rw [finLinEquiv_comp_dualMulX, finLinEquiv_comp_dualMulY]
    congr 1
    · by_cases ht : t.1 < m + 1
      · rw [dif_tN ht, hb2 2 ⟨t.1, ht⟩]
        simp only [Fin.val_two, OfNat.ofNat_ne_zero, ↓reduceIte, neg_neg, diagInjIncl,
          LinearMap.coe_mk, AddHom.coe_mk, false_or]
        by_cases hm : t.1 = m
        · simp [hm]; congr 1; ext; simp; omega
        · simp [hm]
      · rw [dif_fN ht]
        have hne : t.1 ≠ m := by omega
        simp [hne]
    · by_cases ht : 0 < t.1
      · rw [dif_tN ht, hb2 3 ⟨t.1 - 1, by omega⟩]
        simp only [neg_neg, diagInjIncl, LinearMap.coe_mk, AddHom.coe_mk]
        by_cases hm : t.1 = m + 1
        · simp [hm]; congr 1; ext; simp; omega
        · simp [hm, show t.1 - 1 ≠ m by omega]
      · rw [dif_fN ht]
        have hne : t.1 ≠ m + 1 := by omega
        simp [hne]

/-- Pure Fin-arithmetic evaluation of `diagInjProj R R 2 (m + 1)`. -/
private lemma diagInjProj_eval_succ3 (m : ℕ) (c : Fin (m + 4) → R)
    (g : Fin 3 → Fin (m + 2) → R)
    (hrel3S0 : ∀ t : Fin (m + 2), g 0 t = if ht : t.1 < m + 1 then c ⟨t.1, by omega⟩ else 0)
    (hrel3S1 : ∀ t : Fin (m + 2), g 1 t = if t.1 = m then c ⟨m + 1, by omega⟩ else 0)
    (hrel3S2 : ∀ t : Fin (m + 2), g 2 t =
      (if t.1 = m then c ⟨m + 2, by omega⟩ else 0) +
      (if t.1 = m + 1 then c ⟨m + 3, by omega⟩ else 0))
    (d : Fin (m + 4)) :
    diagInjProj R R 2 (m + 1) g (d.cast (by omega)) = c d := by
  simp only [diagInjProj, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Fin.sum_univ_three]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_cast,
    Nat.zero_le, Nat.sub_zero, true_and]
  by_cases hd : d.1 < m + 1
  · rw [dif_tN (by omega : d.1 ≤ m + 1), hrel3S0 ⟨d.1, by omega⟩, dif_tN hd]
    have ht1 : (if h : 1 ≤ d.1 ∧ d.1 - 1 ≤ m + 1 then g 1 ⟨d.1 - 1, by omega⟩ else 0) = 0 := by
      split_ifs with h
      · rw [hrel3S1]; simp [show d.1 - 1 ≠ m by omega]
      · rfl
    have ht2 : (if h : 2 ≤ d.1 ∧ d.1 - 2 ≤ m + 1 then g 2 ⟨d.1 - 2, by omega⟩ else 0) = 0 := by
      split_ifs with h
      · rw [hrel3S2]; simp [show d.1 - 2 ≠ m by omega, show d.1 - 2 ≠ m + 1 by omega]
      · rfl
    rw [ht1, ht2, add_zero, add_zero]
  · have hcases : d.1 = m + 1 ∨ d.1 = m + 2 ∨ d.1 = m + 3 := by omega
    rcases hcases with hd1 | hd2 | hd3
    · rw [dif_tN (by omega : d.1 ≤ m + 1), hrel3S0, dif_fN hd, zero_add,
        dif_tN (by omega : 1 ≤ d.1 ∧ d.1 - 1 ≤ m + 1), hrel3S1]
      have ht2 : (if h : 2 ≤ d.1 ∧ d.1 - 2 ≤ m + 1 then g 2 ⟨d.1 - 2, by omega⟩ else 0) = 0 := by
        split_ifs with h
        · rw [hrel3S2]; simp [show d.1 - 2 ≠ m by omega, show d.1 - 2 ≠ m + 1 by omega]
        · rfl
      rw [ht2, add_zero]
      simp only [hd1, Nat.add_sub_cancel, ↓reduceIte]
      congr 1; apply Fin.ext; simp [hd1]
    · rw [dif_fN (by omega : ¬ (d.1 ≤ m + 1)), zero_add,
        dif_tN (by omega : 1 ≤ d.1 ∧ d.1 - 1 ≤ m + 1), hrel3S1,
        dif_tN (by omega : 2 ≤ d.1 ∧ d.1 - 2 ≤ m + 1), hrel3S2]
      have hne1 : ¬ (d.1 - 1 = m) := by omega
      have heq2 : d.1 - 2 = m := by omega
      simp [hne1, heq2]
      congr 1; apply Fin.ext; simp [hd2]
    · rw [dif_fN (by omega : ¬ (d.1 ≤ m + 1)), zero_add,
        dif_fN (by omega : ¬ (1 ≤ d.1 ∧ d.1 - 1 ≤ m + 1)), zero_add,
        dif_tN (by omega : 2 ≤ d.1 ∧ d.1 - 2 ≤ m + 1), hrel3S2]
      have heq2 : d.1 - 2 = m + 1 := by omega
      simp [heq2]
      congr 1; apply Fin.ext; simp [hd3]

/-- Helper for `nConnectMap_succ3` abstracted over `b : NAbvX R (m + 3) j 1`. -/
private lemma nConnectMap_succ3_aux (m j : ℕ) (c : Fin (m + 4) → R)
    (b : NAbvX R (m + 3) j 1)
    (hb1_init : ∀ r : Fin 3, b.1 r = 0)
    (hb2_init : ∀ (r : Fin 4) (u : Fin (m + 1)),
      finLinEquiv R (m + 1) (Fin 1 → R) ((b.2 r).f10 ⟨by norm_num⟩) u 0 =
        -(if r.1 = 0 then -(diagInjIncl R R 3 m (fun a ↦ c (a.cast (by omega))) r u)
          else diagInjIncl R R 3 m (fun a ↦ c (a.cast (by omega))) r u))
    (d : Fin (m + 4)) :
    (nRel3SDR R (m + 3) j).p 2 ((splitNSub R (m + 3) j).δ 1 b) ⟨rfl⟩ d = c d := by
  rw [nRel3SDR_p_succ2 R (m + 1) j]
  obtain ⟨hrel0, hrel1, hrel2⟩ := nConnectMap_succ3_rel3S R m j c b hb1_init hb2_init
  refine diagInjProj_eval_succ3 R m c _ (fun t ↦ ?_) (fun t ↦ ?_) (fun t ↦ ?_) d
  · simp only [negateIdx0, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Fin.isValue,
      Fin.val_zero, ↓reduceIte, Pi.neg_apply, finLinEquiv_apply]
    exact hrel0 t
  · simp only [negateIdx0, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Fin.isValue,
      Fin.val_one, finLinEquiv_apply]
    exact hrel1 t
  · simp only [negateIdx0, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Fin.isValue,
      Fin.val_two, OfNat.ofNat_ne_zero, ↓reduceIte, finLinEquiv_apply]
    exact hrel2 t

/-- For `i = m + 3`, `nConnectMap` is `+id`. -/
private lemma nConnectMap_succ3 (m j : ℕ) (c : Fin (m + 4) → R) :
    nConnectMap R (m + 3) j c = c :=
  funext fun d ↦ nConnectMap_succ3_aux R m j c _
    (nAbvSDR_i_succ3_fst R m j c) (nAbvSDR_i_succ3_snd R m j c) d

/-- Explicit inverse of `nConnectMap R i j` (`-id` for `i = 0, 1` and `+id` for `i ≥ 2`). -/
def nConnectInv (i : ℕ) : (Fin (i + 1) → R) →ₗ[R] (Fin (i + 1) → R) :=
  match i with
  | 0 | 1 => -LinearMap.id
  | _ + 2 => LinearMap.id

/-- `nConnectMap R i j` is a linear equivalence (`±id`) for every `i, j : ℕ`. -/
def nConnectEquiv (i j : ℕ) : (Fin (i + 1) → R) ≃ₗ[R] (Fin (i + 1) → R) :=
  LinearEquiv.ofLinearMap (nConnectMap R i j) (nConnectInv R i)
    (by
      cases i with
      | zero => exact LinearMap.ext fun c ↦ by simp [nConnectInv, nConnectMap_zero]
      | succ i =>
        cases i with
        | zero => exact LinearMap.ext fun c ↦ by simp [nConnectInv, nConnectMap_one]
        | succ i =>
          cases i with
          | zero => exact LinearMap.ext fun c ↦ by simp [nConnectInv, nConnectMap_two]
          | succ m => exact LinearMap.ext fun c ↦ by simp [nConnectInv, nConnectMap_succ3])
    (by
      cases i with
      | zero => exact LinearMap.ext fun c ↦ by simp [nConnectInv, nConnectMap_zero]
      | succ i =>
        cases i with
        | zero => exact LinearMap.ext fun c ↦ by simp [nConnectInv, nConnectMap_one]
        | succ i =>
          cases i with
          | zero => exact LinearMap.ext fun c ↦ by simp [nConnectInv, nConnectMap_two]
          | succ m => exact LinearMap.ext fun c ↦ by simp [nConnectInv, nConnectMap_succ3])

/-- Complete contraction of Layer 1 (`nComplex R i j`) to `GradedComplex.zero R`. -/
def nSDR (i j : ℕ) : SDR (nComplex R i j) (GradedComplex.zero R) :=
  let sMerge := SDR.merge (nRel3SDR R i j) (nAbvSDR R i j) (splitNSub R i j).δ (splitNSub R i j).hδ
  let sTwo := ((SDR.ofIso (splitNSub R i j).iso).trans sMerge).trans
    (SDR.ofIso (twistSingleToTwoTermIso 1 _ _))
  sTwo.trans (twoTermEquivZeroSDR 1 (nConnectEquiv R i j))

end LayerN

end IntegralARC.ProjectiveLine
