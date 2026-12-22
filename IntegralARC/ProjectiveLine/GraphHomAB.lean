/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.SymBlocks

/-!
# AB-layer strong deformation retract (`GraphHomAB`)

Constructs the explicit strong deformation retract
`abSDR R i j : SDR (abComplex R i j) (SDR.singleComplex 1 (Fin (i + j) → R))`
for all `i, j : ℕ` over any commutative ring `R`, together with clean coordinate
characterizations of `abSDR.i 1` on `mn, mnR, vz, vzR`.

The proof decomposes `abComplex R i j` into:
1. Subcomplex `ABRel4` (`rel4, rel4S, rel4U, rel4W`), itself split into subcomplex `Rel4UW`
   (`diagSurjSDR 1 (j + 3)`) and quotient `Rel4RS` (`diagSurjSDR 2 (j + 3)`), merging along
   `-diagSurjOp 1 (j + 1)` (`i = 0`), `0` (`i = 1`), or `-diagInjOp (j + 1) m` (`i = m + 2`)
   to retract onto `singleComplex 2 (Fin (i + j) → R)`.
2. Quotient `ABMNVZ = MN × VZ` (`mn, mnR` via `leftSymPoly/DualSDR` and `vz, vzR` via
   `diagSurjSDR 3 (j + 3)`), retracting onto
   `singleComplex 1 (((Fin i → R) × (Fin i → R)) × ((Fin j → R) × (Fin j → R)))`.
3. Merging `ABRel4` and `ABMNVZ` yields `±cutsOp R i j` (`(z^j M - N) + (V - z^i Z)`), which
   retracts via `cutsSDR` onto `singleComplex 1 (Fin (i + j) → R)`.
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra DifferentialGraded
open scoped BigOperators

section LayerAB

variable (R : Type) [CommRing R]

private lemma dif_tAB {α : Sort*} {p : Prop} [Decidable p] (h : p) {a : p → α} {b : ¬ p → α} :
    (if hp : p then a hp else b hp) = a h := by split_ifs; rfl

private lemma dif_fAB {α : Sort*} {p : Prop} [Decidable p] (h : ¬ p) {a : p → α} {b : ¬ p → α} :
    (if hp : p then a hp else b hp) = b h := by split_ifs; rfl

/-! ### Section 1: Coordinate splits for `LayerABX` -/

/-- `Rel4UW` coordinate tuple: `rel4U` (`Fin 2`) and `rel4W`. -/
abbrev Rel4UWX (i j : ℕ) (s : ℤ) : Type :=
  (Fin 2 → AHom R i j ⟨.rel4U 0, rfl⟩ s) × AHom R i j ⟨.rel4W, rfl⟩ s

/-- `Rel4RS` coordinate tuple: `rel4` (`Fin 3`) and `rel4S` (`Fin 2`). -/
abbrev Rel4RSX (i j : ℕ) (s : ℤ) : Type :=
  (Fin 3 → AHom R i j ⟨.rel4 0, rfl⟩ s) × (Fin 2 → AHom R i j ⟨.rel4S 0, rfl⟩ s)

/-- `ABRel4` coordinate tuple: `Rel4UW × Rel4RS`. -/
abbrev ABRel4X (i j : ℕ) (s : ℤ) : Type :=
  Rel4UWX R i j s × Rel4RSX R i j s

/-- `MN` coordinate tuple for one `w : Fin 2`: `mn w` and `mnR w` (`false ↦ 0, true ↦ 1`). -/
abbrev MNSingleX (i j : ℕ) (s : ℤ) : Type :=
  AHom R i j ⟨.mn 0, rfl⟩ s × (Fin 2 → AHom R i j ⟨.mnR 0 false, rfl⟩ s)

/-- `VZ` coordinate tuple for one `w : Fin 2`: `vz w` (`Fin 4`) and `vzR w` (`Fin 3`). -/
abbrev VZSingleX (i j : ℕ) (s : ℤ) : Type :=
  (Fin 4 → AHom R i j ⟨.vz 0 0, rfl⟩ s) × (Fin 3 → AHom R i j ⟨.vzR 0 0, rfl⟩ s)

/-- `ABMNVZ` coordinate tuple: `(M, N)` and `(V, Z)`. -/
abbrev ABMNVZX (i j : ℕ) (s : ℤ) : Type :=
  (MNSingleX R i j s × MNSingleX R i j s) × (VZSingleX R i j s × VZSingleX R i j s)

/-- Index `false ↦ 0, true ↦ 1` for `mnR`. -/
def abMNIdx (b : Bool) : Fin 2 := if b then 1 else 0

/-- Embed `LayerABX R i j s` into `P1Var0 R i j s` (zero on `F, N, G`). -/
def layerABToP1Var (i j : ℕ) (s : ℤ) (x : LayerABX R i j s) : P1Var0 R i j s :=
  ((p1VarCoordEquiv R i j s).trans (fullCoordSplitEquiv R i j s)).symm (((0, 0), 0), x)

private lemma p1VVal_layerABToP1Var {i j : ℕ} {s : ℤ} (x : LayerABX R i j s) :
    p1VVal (layerABToP1Var R i j s x) = 0 := by
  apply LinearMap.ext; intro v; funext w
  change p1VVal (coordToP1Var R i j s ((fullCoordSplitEquiv R i j s).symm (((0, 0), 0), x))) v w = 0
  rw [p1VVal_coordToP1Var]
  change (0 : VHom R i j w s).toLM (v w) = 0
  rw [Hom2.toLM_zero, LinearMap.zero_apply]

private lemma p1AVal_layerABToP1Var_of_layer3 {i j : ℕ} {s : ℤ} (x : LayerABX R i j s)
    (l : P1Label0) (hl : labelLayer l.1 = 3) (v : (graphRaw R i).Carrier) :
    p1AVal (layerABToP1Var R i j s x) (pA R (withPin := false) l.1 l.2) v =
      singleV R (graphRaw R j) l.1.src ((x ⟨l, hl⟩).toLM (v l.1.tgt)) := by
  change p1AVal (coordToP1Var R i j s ((fullCoordSplitEquiv R i j s).symm (((0, 0), 0), x)))
    (pA R (withPin := false) l.1 l.2) v = _
  rw [p1AVal_coordToP1Var, fullCoordSplitEquiv_symm_snd_3 R (((0, 0), 0), x) l hl]

private lemma p1AVal_layerABToP1Var_of_ne3 {i j : ℕ} {s : ℤ} (x : LayerABX R i j s)
    (l : P1Label0) (hl : labelLayer l.1 ≠ 3) (v : (graphRaw R i).Carrier) :
    p1AVal (layerABToP1Var R i j s x) (pA R (withPin := false) l.1 l.2) v = 0 := by
  change p1AVal (coordToP1Var R i j s ((fullCoordSplitEquiv R i j s).symm (((0, 0), 0), x)))
    (pA R (withPin := false) l.1 l.2) v = 0
  rw [p1AVal_coordToP1Var]
  have hzero : ((fullCoordSplitEquiv R i j s).symm (((0, 0), 0), x)).2 l = 0 := by
    have hcases : labelLayer l.1 = 0 ∨ labelLayer l.1 = 1 ∨ labelLayer l.1 = 2 := by
      have hlt := (labelLayer l.1).2; omega
    rcases hcases with h0 | h1 | h2
    · exact fullCoordSplitEquiv_symm_snd_0 R (((0, 0), 0), x) l h0
    · exact fullCoordSplitEquiv_symm_snd_1 R (((0, 0), 0), x) l h1
    · exact fullCoordSplitEquiv_symm_snd_2 R (((0, 0), 0), x) l h2
  rw [hzero, Hom2.toLM_zero, LinearMap.zero_apply, map_zero]

/-- Explicit linear equivalence splitting `LayerABX R i j s` into `ABRel4X × ABMNVZX`. -/
def layerABSplitEquiv (i j : ℕ) (s : ℤ) :
    LayerABX R i j s ≃ₗ[R] ABRel4X R i j s × ABMNVZX R i j s where
  toFun x :=
    (((fun k ↦ x ⟨⟨.rel4U k, rfl⟩, rfl⟩, x ⟨⟨.rel4W, rfl⟩, rfl⟩),
      (fun k ↦ x ⟨⟨.rel4 k, rfl⟩, rfl⟩, fun k ↦ x ⟨⟨.rel4S k, rfl⟩, rfl⟩)),
     (((x ⟨⟨.mn 0, rfl⟩, rfl⟩, fun k ↦ if k.1 = 0 then x ⟨⟨.mnR 0 false, rfl⟩, rfl⟩ else x ⟨⟨.mnR 0 true, rfl⟩, rfl⟩),
       (x ⟨⟨.mn 1, rfl⟩, rfl⟩, fun k ↦ if k.1 = 0 then x ⟨⟨.mnR 1 false, rfl⟩, rfl⟩ else x ⟨⟨.mnR 1 true, rfl⟩, rfl⟩)),
      ((fun k ↦ x ⟨⟨.vz 0 k, rfl⟩, rfl⟩, fun k ↦ x ⟨⟨.vzR 0 k, rfl⟩, rfl⟩),
       (fun k ↦ x ⟨⟨.vz 1 k, rfl⟩, rfl⟩, fun k ↦ x ⟨⟨.vzR 1 k, rfl⟩, rfl⟩))))
  invFun p l :=
    match l with
    | ⟨⟨.rel4U k, _⟩, _⟩ => p.1.1.1 k
    | ⟨⟨.rel4W, _⟩, _⟩ => p.1.1.2
    | ⟨⟨.rel4 k, _⟩, _⟩ => p.1.2.1 k
    | ⟨⟨.rel4S k, _⟩, _⟩ => p.1.2.2 k
    | ⟨⟨.mn w, _⟩, _⟩ => if w.1 = 0 then p.2.1.1.1 else p.2.1.2.1
    | ⟨⟨.mnR w isX, _⟩, _⟩ =>
      if w.1 = 0 then p.2.1.1.2 (abMNIdx isX) else p.2.1.2.2 (abMNIdx isX)
    | ⟨⟨.vz w k, _⟩, _⟩ => if w.1 = 0 then p.2.2.1.1 k else p.2.2.2.1 k
    | ⟨⟨.vzR w k, _⟩, _⟩ => if w.1 = 0 then p.2.2.1.2 k else p.2.2.2.2 k
    | ⟨⟨.abv w _, _⟩, h⟩ | ⟨⟨.abvR w _, _⟩, h⟩ =>
      absurd h (by fin_cases w <;> simp [labelLayer])
    | ⟨⟨.kron _ _, _⟩, h⟩ | ⟨⟨.h1, _⟩, h⟩ | ⟨⟨.h0, _⟩, h⟩ | ⟨⟨.iota1, _⟩, h⟩
    | ⟨⟨.iota00, _⟩, h⟩ | ⟨⟨.iota01, _⟩, h⟩ | ⟨⟨.iotaR0, _⟩, h⟩ | ⟨⟨.iotaRX, _⟩, h⟩
    | ⟨⟨.iotaRY, _⟩, h⟩ | ⟨⟨.c _, _⟩, h⟩
    | ⟨⟨.cR _, _⟩, h⟩ | ⟨⟨.t, _⟩, h⟩ | ⟨⟨.g, _⟩, h⟩ | ⟨⟨.eta, _⟩, h⟩
    | ⟨⟨.q _ _, _⟩, h⟩ | ⟨⟨.qR _ _, _⟩, h⟩ | ⟨⟨.rel1 _, _⟩, h⟩ | ⟨⟨.rel1S _, _⟩, h⟩
    | ⟨⟨.rel2, _⟩, h⟩ | ⟨⟨.rel2S, _⟩, h⟩ | ⟨⟨.rel3 _, _⟩, h⟩ | ⟨⟨.rel3S _, _⟩, h⟩
    | ⟨⟨.rel5 _, _⟩, h⟩ | ⟨⟨.rel5S _, _⟩, h⟩ | ⟨⟨.rel6 _, _⟩, h⟩ | ⟨⟨.rel6S _, _⟩, h⟩
    | ⟨⟨.rel7_1, _⟩, h⟩ | ⟨⟨.rel7_0, _⟩, h⟩ | ⟨⟨.rel7S _, _⟩, h⟩ =>
      absurd h (by simp [labelLayer])
  left_inv x := by
    funext ⟨⟨l, hl0⟩, hl3⟩
    cases l with
    | rel4U k | rel4W | rel4 k | rel4S k => rfl
    | mn w => fin_cases w <;> simp
    | mnR w isX => fin_cases w <;> cases isX <;> simp [abMNIdx]
    | vz w k | vzR w k => fin_cases w <;> simp
    | abv w _ | abvR w _ => exact absurd hl3 (by fin_cases w <;> simp [labelLayer])
    | _ => exact absurd hl3 (by simp [labelLayer])
  right_inv p := by
    refine Prod.ext (Prod.ext (Prod.ext (funext fun k ↦ rfl) rfl)
        (Prod.ext (funext fun k ↦ rfl) (funext fun k ↦ rfl)))
      (Prod.ext
        (Prod.ext (Prod.ext rfl (funext fun k ↦ by fin_cases k <;> simp [abMNIdx]))
          (Prod.ext rfl (funext fun k ↦ by fin_cases k <;> simp [abMNIdx])))
        (Prod.ext (Prod.ext (funext fun k ↦ rfl) (funext fun k ↦ rfl))
          (Prod.ext (funext fun k ↦ rfl) (funext fun k ↦ rfl))))
  map_add' x y := by
    refine Prod.ext (Prod.ext (Prod.ext (funext fun _ ↦ rfl) rfl)
        (Prod.ext (funext fun _ ↦ rfl) (funext fun _ ↦ rfl)))
      (Prod.ext
        (Prod.ext (Prod.ext rfl (funext fun k ↦ by fin_cases k <;> simp))
          (Prod.ext rfl (funext fun k ↦ by fin_cases k <;> simp)))
        (Prod.ext (Prod.ext (funext fun _ ↦ rfl) (funext fun _ ↦ rfl))
          (Prod.ext (funext fun _ ↦ rfl) (funext fun _ ↦ rfl))))
  map_smul' c x := by
    refine Prod.ext (Prod.ext (Prod.ext (funext fun _ ↦ rfl) rfl)
        (Prod.ext (funext fun _ ↦ rfl) (funext fun _ ↦ rfl)))
      (Prod.ext
        (Prod.ext (Prod.ext rfl (funext fun k ↦ by fin_cases k <;> simp))
          (Prod.ext rfl (funext fun k ↦ by fin_cases k <;> simp)))
        (Prod.ext (Prod.ext (funext fun _ ↦ rfl) (funext fun _ ↦ rfl))
          (Prod.ext (funext fun _ ↦ rfl) (funext fun _ ↦ rfl))))

/-- Split `abComplex R i j` into subcomplex `ABRel4` and quotient `ABMNVZ`. -/
def splitABSub (i j : ℕ) :
    SDR.SplitTwist (abComplex R i j) (ABRel4X R i j) (ABMNVZX R i j) :=
  SDR.splitTwist (abComplex R i j) (ABRel4X R i j) (ABMNVZX R i j)
    (layerABSplitEquiv R i j)
    (fun s a ↦ by
      set x : LayerABX R i j s := (layerABSplitEquiv R i j s).symm (a, 0)
      set f : P1Var0 R i j s := layerABToP1Var R i j s x
      have hV0 : ∀ (l : P1Label) (v : (graphRaw R i).Carrier),
          (graphRaw R j).labelEnd l (p1VVal f v) = p1VVal f ((graphRaw R i).labelEnd l v) :=
        fun _ _ ↦ by rw [p1VVal_layerABToP1Var]; simp
      have h0_mn : ∀ (w : Fin 2) (v : (graphRaw R i).Carrier),
          p1AVal f (pA R (withPin := false) (.mn w) rfl) v = 0 := fun w v ↦ by
        rw [p1AVal_layerABToP1Var_of_layer3 R x ⟨.mn w, rfl⟩ rfl v]
        have hx0 : x ⟨⟨.mn w, rfl⟩, rfl⟩ = 0 := by fin_cases w <;> (dsimp; rfl)
        rw [hx0, Hom2.toLM_zero, LinearMap.zero_apply, map_zero]
      have h0_vz : ∀ (w : Fin 2) (k : Fin 4) (v : (graphRaw R i).Carrier),
          p1AVal f (pA R (withPin := false) (.vz w k) rfl) v = 0 := fun w k v ↦ by
        rw [p1AVal_layerABToP1Var_of_layer3 R x ⟨.vz w k, rfl⟩ rfl v]
        have hx0 : x ⟨⟨.vz w k, rfl⟩, rfl⟩ = 0 := by fin_cases w <;> (dsimp; rfl)
        rw [hx0, Hom2.toLM_zero, LinearMap.zero_apply, map_zero]
      have hzero_arrow : ∀ (l : P1Label0)
          (hbd : ∀ v, p1AVal f (p1LabelBoundary R (withPin := false) l.1) v = 0),
          (p1VarToCoord R i j (s + 1) (p1VarD f)).2 l = 0 := fun l hbd ↦ by
        have hd0 := p1AVal_d_eq_zero_of_v_and_bdry R f l (hV0 l.1) hbd
        change Hom2.ofLM _ ((evalV R (graphRaw R j) l.1.src).comp
          ((p1AVal (p1VarD f) (pA R (withPin := false) l.1 l.2)).comp
            (singleV R (graphRaw R i) l.1.tgt))) = 0
        rw [hd0, LinearMap.zero_comp, LinearMap.comp_zero, Hom2.ofLM_zero]
      have hmn0 : ∀ w : Fin 2, (p1VarToCoord R i j (s + 1) (p1VarD f)).2 ⟨.mn w, rfl⟩ = 0 :=
        fun w ↦ hzero_arrow ⟨.mn w, rfl⟩ (fun v ↦ p1AVal_zero_path R f v)
      have hmnR0 : ∀ (w : Fin 2) (isX : Bool),
          (p1VarToCoord R i j (s + 1) (p1VarD f)).2 ⟨.mnR w isX, rfl⟩ = 0 := fun w isX ↦
        hzero_arrow ⟨.mnR w isX, rfl⟩ (by
          cases isX <;> exact p1AVal_mul_zero_of_right R f _ (h0_mn w)
            (action_unop_pA_eq_zero R j (.mn w) rfl rfl))
      have hvz0 : ∀ (w : Fin 2) (k : Fin 4),
          (p1VarToCoord R i j (s + 1) (p1VarD f)).2 ⟨.vz w k, rfl⟩ = 0 :=
        fun w k ↦ hzero_arrow ⟨.vz w k, rfl⟩ (fun v ↦ p1AVal_zero_path R f v)
      have hvzR0 : ∀ (w : Fin 2) (k : Fin 3),
          (p1VarToCoord R i j (s + 1) (p1VarD f)).2 ⟨.vzR w k, rfl⟩ = 0 := fun w k ↦
        hzero_arrow ⟨.vzR w k, rfl⟩ (by
          fin_cases k
          all_goals
            exact p1AVal_sub_zero R f
              (p1AVal_mul_zero_of_left R f _ (h0_vz w _) (action_unop_pA_eq_zero R i (.vz w _) rfl rfl))
              (p1AVal_mul_zero_of_left R f _ (h0_vz w _) (action_unop_pA_eq_zero R i (.vz w _) rfl rfl)))
      refine Prod.ext
        (Prod.ext
          (Prod.ext (hmn0 0) (funext fun k ↦ by fin_cases k; exact hmnR0 0 false; exact hmnR0 0 true))
          (Prod.ext (hmn0 1) (funext fun k ↦ by fin_cases k; exact hmnR0 1 false; exact hmnR0 1 true)))
        (Prod.ext
          (Prod.ext (funext fun k ↦ hvz0 0 k) (funext fun k ↦ hvzR0 0 k))
          (Prod.ext (funext fun k ↦ hvz0 1 k) (funext fun k ↦ hvzR0 1 k))))

/-- Subcomplex `ABRel4` of `abComplex`. -/
def abRel4Complex (i j : ℕ) : GradedComplex R :=
  ⟨ABRel4X R i j, (splitABSub R i j).dA, (splitABSub R i j).hdA⟩

/-- Quotient complex `ABMNVZ` of `abComplex`. -/
def abMNVZComplex (i j : ℕ) : GradedComplex R :=
  ⟨ABMNVZX R i j, (splitABSub R i j).dB, (splitABSub R i j).hdB⟩

/-! ### Section 2: `ABRel4` split (`Rel4UW` subcomplex, `Rel4RS` quotient) and `abRel4SDR` -/

/-- Split `abRel4Complex` into subcomplex `Rel4UW` and quotient `Rel4RS`. -/
def splitRel4Sub (i j : ℕ) :
    SDR.SplitTwist (abRel4Complex R i j) (Rel4UWX R i j) (Rel4RSX R i j) :=
  SDR.splitTwist (abRel4Complex R i j) (Rel4UWX R i j) (Rel4RSX R i j)
    (fun _ ↦ LinearEquiv.refl R _)
    (fun s u ↦ by
      set x : LayerABX R i j s := (layerABSplitEquiv R i j s).symm ((u, 0), 0)
      set f : P1Var0 R i j s := layerABToP1Var R i j s x
      have hV0 : ∀ (l : P1Label) (v : (graphRaw R i).Carrier),
          (graphRaw R j).labelEnd l (p1VVal f v) = p1VVal f ((graphRaw R i).labelEnd l v) :=
        fun _ _ ↦ by rw [p1VVal_layerABToP1Var]; simp
      have h0_ab : ∀ (l : P1Label) (hl0 : l.isPin = false),
          (l = .mn 0 ∨ l = .mn 1 ∨
            (∃ w k, l = .vz w k) ∨ (∃ w k, l = .vzR w k) ∨ (∃ k, l = .rel4 k)) →
          ∀ v, p1AVal f (pA R (withPin := false) l hl0) v = 0 := by
        intro l hl0 h v
        rcases h with rfl | rfl | ⟨w, k, rfl⟩ | ⟨w, k, rfl⟩ | ⟨k, rfl⟩
        · rw [p1AVal_layerABToP1Var_of_layer3 R x ⟨.mn 0, rfl⟩ rfl v]
          have hx0 : x ⟨⟨.mn 0, rfl⟩, rfl⟩ = 0 := rfl
          rw [hx0, Hom2.toLM_zero, LinearMap.zero_apply, map_zero]
        · rw [p1AVal_layerABToP1Var_of_layer3 R x ⟨.mn 1, rfl⟩ rfl v]
          have hx0 : x ⟨⟨.mn 1, rfl⟩, rfl⟩ = 0 := rfl
          rw [hx0, Hom2.toLM_zero, LinearMap.zero_apply, map_zero]
        · rw [p1AVal_layerABToP1Var_of_layer3 R x ⟨.vz w k, rfl⟩ rfl v]
          have hx0 : x ⟨⟨.vz w k, rfl⟩, rfl⟩ = 0 := by fin_cases w <;> (dsimp; rfl)
          rw [hx0, Hom2.toLM_zero, LinearMap.zero_apply, map_zero]
        · rw [p1AVal_layerABToP1Var_of_layer3 R x ⟨.vzR w k, rfl⟩ rfl v]
          have hx0 : x ⟨⟨.vzR w k, rfl⟩, rfl⟩ = 0 := by fin_cases w <;> (dsimp; rfl)
          rw [hx0, Hom2.toLM_zero, LinearMap.zero_apply, map_zero]
        · rw [p1AVal_layerABToP1Var_of_layer3 R x ⟨.rel4 k, rfl⟩ rfl v]
          have hx0 : x ⟨⟨.rel4 k, rfl⟩, rfl⟩ = 0 := rfl
          rw [hx0, Hom2.toLM_zero, LinearMap.zero_apply, map_zero]
      have hL0 : ∀ (l : P1Label) (hl0 : l.isPin = false) (hz : l.isZeroOnGraph = true)
          (hfl : ∀ v, p1AVal f (pA R (withPin := false) l hl0) v = 0)
          (b : pathAlgebra R (P1V false)),
          ∀ v, p1AVal f (pA R (withPin := false) l hl0 * b) v = 0 :=
        fun l hl0 hz hfl b ↦ p1AVal_mul_zero_of_left R f b hfl (action_unop_pA_eq_zero R i l hl0 hz)
      have hR0 : ∀ (a : pathAlgebra R (P1V false)) (l : P1Label) (hl0 : l.isPin = false)
          (hz : l.isZeroOnGraph = true)
          (hfl : ∀ v, p1AVal f (pA R (withPin := false) l hl0) v = 0),
          ∀ v, p1AVal f (a * pA R (withPin := false) l hl0) v = 0 :=
        fun a l hl0 hz hfl ↦ p1AVal_mul_zero_of_right R f a hfl (action_unop_pA_eq_zero R j l hl0 hz)
      have hmn_act : ∀ (w : Fin 2) (b c : pathAlgebra R (P1V false)),
          ∀ v, p1AVal f (pA R (withPin := false) (.mn w) rfl * b * c) v = 0 := fun w b c ↦ by
        rw [mul_assoc]
        exact hL0 (.mn w) rfl rfl (by fin_cases w; exact h0_ab _ rfl (Or.inl rfl); exact h0_ab _ rfl (Or.inr (Or.inl rfl))) _
      have hzero_arrow : ∀ (l : P1Label0)
          (hbd : ∀ v, p1AVal f (p1LabelBoundary R (withPin := false) l.1) v = 0),
          (p1VarToCoord R i j (s + 1) (p1VarD f)).2 l = 0 := fun l hbd ↦ by
        have hd0 := p1AVal_d_eq_zero_of_v_and_bdry R f l (hV0 l.1) hbd
        change Hom2.ofLM _ ((evalV R (graphRaw R j) l.1.src).comp
          ((p1AVal (p1VarD f) (pA R (withPin := false) l.1 l.2)).comp
            (singleV R (graphRaw R i) l.1.tgt))) = 0
        rw [hd0, LinearMap.zero_comp, LinearMap.comp_zero, Hom2.ofLM_zero]
      refine Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_)
      · exact hzero_arrow ⟨.rel4 k, rfl⟩ (by
          dsimp only [p1LabelBoundary, lhs4, aM, aN, aV, aZ]
          exact p1AVal_add_zero R f
            (p1AVal_sub_zero R f
              (p1AVal_add_zero R f (hmn_act 0 _ _) (hmn_act 1 _ _))
              (p1AVal_add_zero R f
                (hR0 _ (.vz 0 k.castSucc) rfl rfl (h0_ab _ rfl (Or.inr (Or.inr (Or.inl ⟨0, k.castSucc, rfl⟩)))))
                (hR0 _ (.vz 0 k.succ) rfl rfl (h0_ab _ rfl (Or.inr (Or.inr (Or.inl ⟨0, k.succ, rfl⟩)))))))
            (p1AVal_add_zero R f
              (hR0 _ (.vz 1 k.castSucc) rfl rfl (h0_ab _ rfl (Or.inr (Or.inr (Or.inl ⟨1, k.castSucc, rfl⟩)))))
              (hR0 _ (.vz 1 k.succ) rfl rfl (h0_ab _ rfl (Or.inr (Or.inr (Or.inl ⟨1, k.succ, rfl⟩)))))))
      · exact hzero_arrow ⟨.rel4S k, rfl⟩ (by
          dsimp only [p1LabelBoundary, corrS4, ar4, aM, aN, aVR, aZR]
          exact p1AVal_sub_zero R f
            (p1AVal_sub_zero R f
              (hL0 (.rel4 k.castSucc) rfl rfl (h0_ab _ rfl (Or.inr (Or.inr (Or.inr (Or.inr ⟨k.castSucc, rfl⟩))))) _)
              (hL0 (.rel4 k.succ) rfl rfl (h0_ab _ rfl (Or.inr (Or.inr (Or.inr (Or.inr ⟨k.succ, rfl⟩))))) _))
            (p1AVal_add_zero R f
              (p1AVal_sub_zero R f
                (p1AVal_add_zero R f (hmn_act 0 _ _) (hmn_act 1 _ _))
                (p1AVal_add_zero R f
                  (hR0 _ (.vzR 0 k.castSucc) rfl rfl (h0_ab _ rfl (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, k.castSucc, rfl⟩))))))
                  (hR0 _ (.vzR 0 k.succ) rfl rfl (h0_ab _ rfl (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, k.succ, rfl⟩))))))))
              (p1AVal_add_zero R f
                (hR0 _ (.vzR 1 k.castSucc) rfl rfl (h0_ab _ rfl (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, k.castSucc, rfl⟩))))))
                (hR0 _ (.vzR 1 k.succ) rfl rfl (h0_ab _ rfl (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, k.succ, rfl⟩))))))))))

/-- Subcomplex `Rel4UW` of `abRel4Complex`. -/
def rel4UWComplex (i j : ℕ) : GradedComplex R :=
  ⟨Rel4UWX R i j, (splitRel4Sub R i j).dA, (splitRel4Sub R i j).hdA⟩

/-- Quotient complex `Rel4RS` of `abRel4Complex`. -/
def rel4RSComplex (i j : ℕ) : GradedComplex R :=
  ⟨Rel4RSX R i j, (splitRel4Sub R i j).dB, (splitRel4Sub R i j).hdB⟩

/-! #### Part 2a: SDR for `Rel4UW` -/

/-- `rel4UWComplex.d` vanishes on the `rel4U` slot in every degree. -/
private lemma rel4UW_d_fst_eq_zero (i j : ℕ) (s : ℤ) (u : Rel4UWX R i j s) :
    ((rel4UWComplex R i j).d s u).1 = 0 := by
  funext k
  set x : LayerABX R i j s := (layerABSplitEquiv R i j s).symm ((u, 0), 0)
  set f : P1Var0 R i j s := layerABToP1Var R i j s x
  have hV0 : ∀ v, (graphRaw R j).labelEnd (.rel4U k) (p1VVal f v) =
      p1VVal f ((graphRaw R i).labelEnd (.rel4U k) v) := fun _ ↦ by rw [p1VVal_layerABToP1Var]; simp
  have h0_ab : ∀ (l : P1Label) (hl0 : l.isPin = false),
      ((∃ w isX, l = .mnR w isX) ∨ (∃ w r, l = .vz w r) ∨ (∃ r, l = .rel4 r)) →
      ∀ v, p1AVal f (pA R (withPin := false) l hl0) v = 0 := by
    intro l hl0 h v
    rcases h with ⟨w, isX, rfl⟩ | ⟨w, r, rfl⟩ | ⟨r, rfl⟩
    · rw [p1AVal_layerABToP1Var_of_layer3 R x ⟨.mnR w isX, rfl⟩ rfl v]
      have hx0 : x ⟨⟨.mnR w isX, rfl⟩, rfl⟩ = 0 := by fin_cases w <;> cases isX <;> (dsimp; rfl)
      rw [hx0, Hom2.toLM_zero, LinearMap.zero_apply, map_zero]
    · rw [p1AVal_layerABToP1Var_of_layer3 R x ⟨.vz w r, rfl⟩ rfl v]
      have hx0 : x ⟨⟨.vz w r, rfl⟩, rfl⟩ = 0 := by fin_cases w <;> (dsimp; rfl)
      rw [hx0, Hom2.toLM_zero, LinearMap.zero_apply, map_zero]
    · rw [p1AVal_layerABToP1Var_of_layer3 R x ⟨.rel4 r, rfl⟩ rfl v]
      have hx0 : x ⟨⟨.rel4 r, rfl⟩, rfl⟩ = 0 := rfl
      rw [hx0, Hom2.toLM_zero, LinearMap.zero_apply, map_zero]
  have hL0 : ∀ (l : P1Label) (hl0 : l.isPin = false) (hz : l.isZeroOnGraph = true)
      (hfl : ∀ v, p1AVal f (pA R (withPin := false) l hl0) v = 0)
      (b : pathAlgebra R (P1V false)),
      ∀ v, p1AVal f (pA R (withPin := false) l hl0 * b) v = 0 :=
    fun l hl0 hz hfl b ↦ p1AVal_mul_zero_of_left R f b hfl (action_unop_pA_eq_zero R i l hl0 hz)
  have hR0 : ∀ (a : pathAlgebra R (P1V false)) (l : P1Label) (hl0 : l.isPin = false)
      (hz : l.isZeroOnGraph = true)
      (hfl : ∀ v, p1AVal f (pA R (withPin := false) l hl0) v = 0),
      ∀ v, p1AVal f (a * pA R (withPin := false) l hl0) v = 0 :=
    fun a l hl0 hz hfl ↦ p1AVal_mul_zero_of_right R f a hfl (action_unop_pA_eq_zero R j l hl0 hz)
  have hmnR_act : ∀ (w : Fin 2) (isX : Bool) (b c : pathAlgebra R (P1V false)),
      ∀ v, p1AVal f (pA R (withPin := false) (.mnR w isX) rfl * b * c) v = 0 := fun w isX b c ↦ by
    rw [mul_assoc]
    exact hL0 (.mnR w isX) rfl rfl (h0_ab _ rfl (Or.inl ⟨w, isX, rfl⟩)) _
  have hd0 := p1AVal_d_eq_zero_of_v_and_bdry R f ⟨.rel4U k, rfl⟩ hV0 (by
    dsimp only [p1LabelBoundary, corrU4, ar4, aMR, aNR, aV, aZ]
    exact p1AVal_sub_zero R f
      (p1AVal_sub_zero R f
        (hR0 _ (.rel4 k.castSucc) rfl rfl (h0_ab _ rfl (Or.inr (Or.inr ⟨k.castSucc, rfl⟩))))
        (hR0 _ (.rel4 k.succ) rfl rfl (h0_ab _ rfl (Or.inr (Or.inr ⟨k.succ, rfl⟩)))))
      (p1AVal_add_zero R f
        (p1AVal_sub_zero R f
          (p1AVal_sub_zero R f
            (p1AVal_add_zero R f
              (p1AVal_sub_zero R f (hmnR_act 0 false _ _) (hmnR_act 0 true _ _))
              (hmnR_act 1 false _ _))
            (hmnR_act 1 true _ _))
          (p1AVal_sub_zero R f
            (p1AVal_sub_zero R f
              (hR0 _ (.vz 0 k.castSucc.castSucc) rfl rfl (h0_ab _ rfl (Or.inr (Or.inl ⟨0, k.castSucc.castSucc, rfl⟩))))
              (hR0 _ (.vz 0 k.castSucc.succ) rfl rfl (h0_ab _ rfl (Or.inr (Or.inl ⟨0, k.castSucc.succ, rfl⟩)))))
            (hR0 _ (.vz 0 k.succ.succ) rfl rfl (h0_ab _ rfl (Or.inr (Or.inl ⟨0, k.succ.succ, rfl⟩))))))
        (p1AVal_sub_zero R f
          (p1AVal_sub_zero R f
            (hR0 _ (.vz 1 k.castSucc.castSucc) rfl rfl (h0_ab _ rfl (Or.inr (Or.inl ⟨1, k.castSucc.castSucc, rfl⟩))))
            (hR0 _ (.vz 1 k.castSucc.succ) rfl rfl (h0_ab _ rfl (Or.inr (Or.inl ⟨1, k.castSucc.succ, rfl⟩)))))
          (hR0 _ (.vz 1 k.succ.succ) rfl rfl (h0_ab _ rfl (Or.inr (Or.inl ⟨1, k.succ.succ, rfl⟩)))))))
  change Hom2.ofLM _ ((evalV R (graphRaw R j) 6).comp
    ((p1AVal (p1VarD f) (pA R (withPin := false) (.rel4U k) rfl)).comp
      (singleV R (graphRaw R i) 0))) = 0
  rw [hd0, LinearMap.zero_comp, LinearMap.comp_zero, Hom2.ofLM_zero]

/-- Helper: vanishing of `corrW4` when only `rel4U, rel4W` are nonzero. -/
private lemma p1AVal_rel4W_bdry_of_uw {i j : ℕ} {s : ℤ} (u : Rel4UWX R i j s)
    (v : (graphRaw R i).Carrier) :
    p1AVal (layerABToP1Var R i j s ((layerABSplitEquiv R i j s).symm ((u, 0), 0)))
      (p1LabelBoundary R (withPin := false) .rel4W) v =
    (graphRaw R j).labelEnd (.kron 2 false)
      (singleV R (graphRaw R j) 6 ((u.1 0).toLM (v 0))) -
    (graphRaw R j).labelEnd (.kron 2 true)
      (singleV R (graphRaw R j) 6 ((u.1 1).toLM (v 0))) := by
  set x : LayerABX R i j s := (layerABSplitEquiv R i j s).symm ((u, 0), 0)
  set f : P1Var0 R i j s := layerABToP1Var R i j s x
  have h0_ab : ∀ (l : P1Label) (hl0 : l.isPin = false),
      ((∃ w isX, l = .mnR w isX) ∨ (∃ w r, l = .vzR w r) ∨ (∃ r, l = .rel4S r)) →
      ∀ v', p1AVal f (pA R (withPin := false) l hl0) v' = 0 := by
    intro l hl0 h v'
    rcases h with ⟨w, isX, rfl⟩ | ⟨w, r, rfl⟩ | ⟨r, rfl⟩
    · rw [p1AVal_layerABToP1Var_of_layer3 R x ⟨.mnR w isX, rfl⟩ rfl v']
      have hx0 : x ⟨⟨.mnR w isX, rfl⟩, rfl⟩ = 0 := by fin_cases w <;> cases isX <;> (dsimp; rfl)
      rw [hx0, Hom2.toLM_zero, LinearMap.zero_apply, map_zero]
    · rw [p1AVal_layerABToP1Var_of_layer3 R x ⟨.vzR w r, rfl⟩ rfl v']
      have hx0 : x ⟨⟨.vzR w r, rfl⟩, rfl⟩ = 0 := by fin_cases w <;> (dsimp; rfl)
      rw [hx0, Hom2.toLM_zero, LinearMap.zero_apply, map_zero]
    · rw [p1AVal_layerABToP1Var_of_layer3 R x ⟨.rel4S r, rfl⟩ rfl v']
      have hx0 : x ⟨⟨.rel4S r, rfl⟩, rfl⟩ = 0 := rfl
      rw [hx0, Hom2.toLM_zero, LinearMap.zero_apply, map_zero]
  have hL0 : ∀ (l : P1Label) (hl0 : l.isPin = false) (hz : l.isZeroOnGraph = true)
      (hfl : ∀ v', p1AVal f (pA R (withPin := false) l hl0) v' = 0)
      (b : pathAlgebra R (P1V false)),
      ∀ v', p1AVal f (pA R (withPin := false) l hl0 * b) v' = 0 :=
    fun l hl0 hz hfl b ↦ p1AVal_mul_zero_of_left R f b hfl (action_unop_pA_eq_zero R i l hl0 hz)
  have hR0 : ∀ (a : pathAlgebra R (P1V false)) (l : P1Label) (hl0 : l.isPin = false)
      (hz : l.isZeroOnGraph = true)
      (hfl : ∀ v', p1AVal f (pA R (withPin := false) l hl0) v' = 0),
      ∀ v', p1AVal f (a * pA R (withPin := false) l hl0) v' = 0 :=
    fun a l hl0 hz hfl ↦ p1AVal_mul_zero_of_right R f a hfl (action_unop_pA_eq_zero R j l hl0 hz)
  have hmnR_act : ∀ (w : Fin 2) (isX : Bool) (b c : pathAlgebra R (P1V false)),
      ∀ v', p1AVal f (pA R (withPin := false) (.mnR w isX) rfl * b * c) v' = 0 := fun w isX b c ↦ by
    rw [mul_assoc]
    exact hL0 (.mnR w isX) rfl rfl (h0_ab _ rfl (Or.inl ⟨w, isX, rfl⟩)) _
  have hcorr : p1AVal f (corrW4 R) v = 0 := by
    dsimp only [corrW4, aMR, aNR, aVR, aZR]
    exact p1AVal_add_zero R f
      (p1AVal_sub_zero R f
        (p1AVal_sub_zero R f
          (p1AVal_add_zero R f
            (p1AVal_sub_zero R f (hmnR_act 0 false _ _) (hmnR_act 0 true _ _))
            (hmnR_act 1 false _ _))
          (hmnR_act 1 true _ _))
        (p1AVal_sub_zero R f
          (p1AVal_sub_zero R f
            (hR0 _ (.vzR 0 0) rfl rfl (h0_ab _ rfl (Or.inr (Or.inl ⟨0, 0, rfl⟩))))
            (hR0 _ (.vzR 0 1) rfl rfl (h0_ab _ rfl (Or.inr (Or.inl ⟨0, 1, rfl⟩)))))
          (hR0 _ (.vzR 0 2) rfl rfl (h0_ab _ rfl (Or.inr (Or.inl ⟨0, 2, rfl⟩))))))
      (p1AVal_sub_zero R f
        (p1AVal_sub_zero R f
          (hR0 _ (.vzR 1 0) rfl rfl (h0_ab _ rfl (Or.inr (Or.inl ⟨1, 0, rfl⟩))))
          (hR0 _ (.vzR 1 1) rfl rfl (h0_ab _ rfl (Or.inr (Or.inl ⟨1, 1, rfl⟩)))))
        (hR0 _ (.vzR 1 2) rfl rfl (h0_ab _ rfl (Or.inr (Or.inl ⟨1, 2, rfl⟩))))) v
  dsimp only [p1LabelBoundary, ar4U, ar4S, yQ, xQ, yP, xP]
  rw [p1AVal_sub_path, hcorr, sub_zero, p1AVal_add_path,
    hR0 _ (.rel4S 1) rfl rfl (h0_ab _ rfl (Or.inr (Or.inr ⟨1, rfl⟩))), add_zero,
    p1AVal_sub_path, hR0 _ (.rel4S 0) rfl rfl (h0_ab _ rfl (Or.inr (Or.inr ⟨0, rfl⟩))), sub_zero,
    p1AVal_sub_path,
    p1AVal_mul_pA_of_left_act_zero R f ⟨.rel4U 0, rfl⟩ rfl _,
    p1AVal_mul_pA_of_left_act_zero R f ⟨.rel4U 1, rfl⟩ rfl _,
    P1ZeroDiffRaw.action_pA, P1ZeroDiffRaw.action_pA,
    p1AVal_layerABToP1Var_of_layer3 R x ⟨.rel4U 0, rfl⟩ rfl,
    p1AVal_layerABToP1Var_of_layer3 R x ⟨.rel4U 1, rfl⟩ rfl]
  rfl

/-- Right-action of `kron 2` (`yQ` / `xQ`) on `singleV 6 (w, 0)` at vertex `7`. -/
private lemma labelEnd_kron2_singleV6 (j : ℕ) (isX : Bool) (w : Fin (j + 3) → R) :
    ((graphRaw R j).labelEnd (.kron 2 isX) (singleV R (graphRaw R j) 6 (w, 0)) 7).1 =
      if isX then polyMulX R (j + 3) w else polyMulY R (j + 3) w := by
  rw [(graphRaw R j).labelEnd_apply_self]
  change (if h0 : (0 : ℤ) = 0 then
      (graphAct00 R j (.kron 2 isX) rfl ((singleV R (graphRaw R j) 6 (w, 0) 6).1),
       graphAct11 R j (.kron 2 isX) rfl ((singleV R (graphRaw R j) 6 (w, 0) 6).2))
    else _).1 = _
  rw [dif_tAB rfl, singleV_apply_self]
  cases isX <;> rfl

/-- Evaluate `rel4UWComplex.d` on `rel4W` for `i = 0` (`s = 3`). -/
private lemma rel4UW_d_zero (j : ℕ) (u : Rel4UWX R 0 j 3) (t : Fin (j + 4)) :
    (((rel4UWComplex R 0 j).d 3 u).2.f00 ⟨by norm_num⟩ (Pi.single 0 1)) t =
      -(diagSurjOp R R 1 (j + 3) (fun k r ↦ (u.1 k).f00 ⟨by norm_num⟩ (Pi.single 0 1) r) 0 t) := by
  set x : LayerABX R 0 j 3 := (layerABSplitEquiv R 0 j 3).symm ((u, 0), 0)
  set f : P1Var0 R 0 j 3 := layerABToP1Var R 0 j 3 x
  have hV0 : ∀ v, (graphRaw R j).labelEnd .rel4W (p1VVal f v) =
      p1VVal f ((graphRaw R 0).labelEnd .rel4W v) := fun _ ↦ by rw [p1VVal_layerABToP1Var]; simp
  change (((p1VarToCoord R 0 j (3 + 1) (p1VarD f)).2 ⟨.rel4W, rfl⟩).f00 ⟨by norm_num⟩ (Pi.single 0 1)) t = _
  rw [p1VarD_coord_f00_of_zeroV R f ⟨.rel4W, rfl⟩ hV0 (by norm_num), gradedSign_three_val,
    neg_smul, one_smul]
  change -((p1AVal f (p1LabelBoundary R (withPin := false) .rel4W)
    (singleV R (graphRaw R 0) 0 (Pi.single 0 1, 0)) 7).1 t) = _
  rw [p1AVal_rel4W_bdry_of_uw R u, singleV_apply_self]
  have hlm : ∀ k : Fin 2, (u.1 k).toLM (Pi.single 0 1, 0) = ((u.1 k).f00 ⟨by norm_num⟩ (Pi.single 0 1), 0) := by
    intro k; dsimp only [Hom2.toLM, LinearMap.coe_mk, AddHom.coe_mk]
    rw [dif_tAB (by norm_num : (-2 : ℤ) + (3 - 1) = 0)]
    exact Prod.ext rfl (funext fun r ↦ r.elim0)
  rw [hlm 0, hlm 1]
  change -((((graphRaw R j).labelEnd (.kron 2 false) _ 7).1 -
    ((graphRaw R j).labelEnd (.kron 2 true) _ 7).1) t) = _
  rw [Pi.sub_apply, labelEnd_kron2_singleV6 R j false, labelEnd_kron2_singleV6 R j true]
  rfl

/-- Evaluate `rel4UWComplex.d` on `rel4W` for `i = m + 2` (`s = 2`, `f10`). -/
private lemma rel4UW_d_succ2 (m j : ℕ) (u : Rel4UWX R (m + 2) j 2)
    (t : Fin (j + 4)) (r : Fin (m + 1)) :
    (((rel4UWComplex R (m + 2) j).d 2 u).2.f10 ⟨by norm_num⟩ (Pi.single r 1)) t =
      -(diagSurjOp R (Fin (m + 1) → R) 1 (j + 3)
        (fun k t' r' ↦ (u.1 k).f10 ⟨by norm_num⟩ (Pi.single r' 1) t') 0 t r) := by
  set x : LayerABX R (m + 2) j 2 := (layerABSplitEquiv R (m + 2) j 2).symm ((u, 0), 0)
  set f : P1Var0 R (m + 2) j 2 := layerABToP1Var R (m + 2) j 2 x
  have hV0 : ∀ v, (graphRaw R j).labelEnd .rel4W (p1VVal f v) =
      p1VVal f ((graphRaw R (m + 2)).labelEnd .rel4W v) := fun _ ↦ by rw [p1VVal_layerABToP1Var]; simp
  change (((p1VarToCoord R (m + 2) j (2 + 1) (p1VarD f)).2 ⟨.rel4W, rfl⟩).f10 ⟨by norm_num⟩ (Pi.single r 1)) t = _
  rw [p1VarD_coord_f10_of_zeroV R f ⟨.rel4W, rfl⟩ hV0 (by norm_num), gradedSign_two_val, one_smul]
  change -((p1AVal f (p1LabelBoundary R (withPin := false) .rel4W)
    (singleV R (graphRaw R (m + 2)) 0 (0, Pi.single r 1)) 7).1 t) = _
  rw [p1AVal_rel4W_bdry_of_uw R u, singleV_apply_self]
  have hlm : ∀ k : Fin 2, (u.1 k).toLM (0, Pi.single r 1) = ((u.1 k).f10 ⟨by norm_num⟩ (Pi.single r 1), 0) := by
    intro k; dsimp only [Hom2.toLM, LinearMap.coe_mk, AddHom.coe_mk]
    rw [dif_fAB (by norm_num : ¬ ((-2 : ℤ) + (2 - 1) = 0)),
      dif_fAB (by norm_num : ¬ ((-2 : ℤ) + (2 - 1) = 1)),
      dif_tAB (by norm_num : (-2 : ℤ) + (2 - 1) = -1)]
  rw [hlm 0, hlm 1]
  change -((((graphRaw R j).labelEnd (.kron 2 false) _ 7).1 -
    ((graphRaw R j).labelEnd (.kron 2 true) _ 7).1) t) = _
  rw [Pi.sub_apply, labelEnd_kron2_singleV6 R j false, labelEnd_kron2_singleV6 R j true]
  dsimp only [diagSurjOp, LinearMap.coe_mk, AddHom.coe_mk, polyMulY, polyMulX, Pi.sub_apply]
  congr 1; congr 1
  · by_cases h : 0 < t.1 <;> simp [h]
  · by_cases h : t.1 < j + 3 <;> simp [h]

/-- Target complex for `rel4UWSDR`: `singleComplex 3 (Fin (j + 2) → R)` (`i = 0`),
`zero` (`i = 1`), `singleComplex 2 (Fin (j + 2) → Fin (m + 1) → R)` (`i = m + 2`). -/
def rel4UWTarget (i j : ℕ) : GradedComplex R :=
  match i with
  | 0 => SDR.singleComplex (R := R) 3 (Fin (j + 2) → R)
  | 1 => GradedComplex.zero R
  | m + 2 => SDR.singleComplex (R := R) 2 (Fin (j + 2) → Fin (m + 1) → R)

/-- SDR for `rel4UWComplex R i j` onto `rel4UWTarget R i j`. -/
def rel4UWSDR (i j : ℕ) : SDR (rel4UWComplex R i j) (rel4UWTarget R i j) :=
  match i with
  | 0 =>
    let iso : GradedIso (rel4UWComplex R 0 j)
        (SDR.twoTermComplex (R := R) 3 ((-1 : ℤˣ) • diagSurjOp R R 1 (j + 3))) :=
      { e := fun s ↦
          { toFun := fun u ↦
              (fun hs k t ↦ (u.1 k).f00 ⟨by have := hs.down; dsimp [P1Label.deg]; omega⟩ (Pi.single 0 1) t,
               fun hs _ t ↦ u.2.f00 ⟨by have := hs.down; dsimp [P1Label.deg]; omega⟩ (Pi.single 0 1) t)
            invFun := fun p ↦
              (fun k ↦
                { f00 := fun hd ↦ (finLinEquiv R 1 (Fin (j + 3) → R)).symm
                    (fun _ t ↦ p.1 ⟨by have := hd.down; dsimp [P1Label.deg] at this; omega⟩ k t)
                  f11 := fun _ ↦ 0, f01 := fun _ ↦ 0, f10 := fun _ ↦ 0 },
               { f00 := fun hd ↦ (finLinEquiv R 1 (Fin (j + 4) → R)).symm
                    (fun _ t ↦ p.2 ⟨by have := hd.down; dsimp [P1Label.deg] at this; omega⟩ 0 t)
                 f11 := fun _ ↦ 0, f01 := fun _ ↦ 0, f10 := fun _ ↦ 0 })
            left_inv := fun u ↦ by
              refine Prod.ext (funext fun k ↦ Hom2.ext ?_ ?_ ?_ ?_) (Hom2.ext ?_ ?_ ?_ ?_)
              · funext hd; apply (finLinEquiv R 1 (Fin (j + 3) → R)).injective
                rw [(finLinEquiv R 1 (Fin (j + 3) → R)).apply_symm_apply]
                funext r t; fin_cases r; rfl
              · funext _; apply LinearMap.ext; intro v; funext t; exact t.elim0
              · funext _; apply LinearMap.ext; intro v; funext t; exact t.elim0
              · funext _; apply LinearMap.ext; intro v; have hv : v = 0 := funext fun r ↦ r.elim0; rw [hv]; simp
              · funext hd; apply (finLinEquiv R 1 (Fin (j + 4) → R)).injective
                rw [(finLinEquiv R 1 (Fin (j + 4) → R)).apply_symm_apply]
                funext r t; fin_cases r; rfl
              · funext _; apply LinearMap.ext; intro v; funext t; exact t.elim0
              · funext _; apply LinearMap.ext; intro v; funext t; exact t.elim0
              · funext _; apply LinearMap.ext; intro v; have hv : v = 0 := funext fun r ↦ r.elim0; rw [hv]; simp
            right_inv := fun p ↦ by
              refine Prod.ext (funext fun hs ↦ funext fun k ↦ funext fun t ↦ ?_)
                (funext fun hs ↦ funext fun k ↦ funext fun t ↦ ?_)
              · dsimp only
                rw [← finLinEquiv_apply, (finLinEquiv R 1 (Fin (j + 3) → R)).apply_symm_apply]
              · fin_cases k; dsimp only [Fin.isValue]
                rw [← finLinEquiv_apply, (finLinEquiv R 1 (Fin (j + 4) → R)).apply_symm_apply]; rfl
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        comm := fun s u ↦ by
          refine Prod.ext (funext fun hs ↦ funext fun k ↦ funext fun t ↦ ?_)
            (funext fun hs ↦ funext fun k ↦ funext fun t ↦ ?_)
          · have h0 := congrFun (rel4UW_d_fst_eq_zero R 0 j s u) k
            change (0 : R) = (((rel4UWComplex R 0 j).d s u).1 k).f00 _ (Pi.single 0 1) t
            rw [h0]; rfl
          · have hs3 : s = 3 := by have := hs.down; omega
            subst hs3; fin_cases k
            change (((-1 : ℤˣ) • diagSurjOp R R 1 (j + 3)) _) 0 t = _
            rw [LinearMap.smul_apply, Units.neg_smul, one_smul]
            exact (rel4UW_d_zero R j u t).symm }
    ((SDR.ofIso iso).trans (SDR.ofIso (twoTermSignIso 3 (diagSurjOp R R 1 (j + 3)) (-1)))).trans
      ((diagSurjSDR R R 3 1 (j + 3) (by omega)).trans
        (SDR.ofIso (singleComplexIso 3 (finFunCongr R R (by omega)))))
  | 1 =>
    let iso : GradedIso (rel4UWComplex R 1 j) (GradedComplex.zero R) :=
      { e := fun s ↦
          { toFun := fun _ ↦ PUnit.unit
            invFun := fun _ ↦ 0
            left_inv := fun u ↦ by
              refine Prod.ext (funext fun k ↦ Hom2.ext ?_ ?_ ?_ ?_) (Hom2.ext ?_ ?_ ?_ ?_)
              all_goals
                first
                | (funext _; apply LinearMap.ext; intro v; funext t; exact t.elim0)
                | (funext _; apply LinearMap.ext; intro v;
                   have hv : v = 0 := funext fun r ↦ r.elim0; rw [hv]; simp)
            right_inv := fun _ ↦ rfl
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        comm := fun _ _ ↦ rfl }
    SDR.ofIso iso
  | m + 2 =>
    let iso : GradedIso (rel4UWComplex R (m + 2) j)
        (SDR.twoTermComplex (R := R) 2 ((-1 : ℤˣ) • diagSurjOp R (Fin (m + 1) → R) 1 (j + 3))) :=
      { e := fun s ↦
          { toFun := fun u ↦
              (fun hs k t r ↦ (u.1 k).f10 ⟨by have := hs.down; dsimp [P1Label.deg]; omega⟩ (Pi.single r 1) t,
               fun hs _ t r ↦ u.2.f10 ⟨by have := hs.down; dsimp [P1Label.deg]; omega⟩ (Pi.single r 1) t)
            invFun := fun p ↦
              (fun k ↦
                { f00 := fun _ ↦ 0, f11 := fun _ ↦ 0, f01 := fun _ ↦ 0
                  f10 := fun hd ↦ (finLinEquiv R (m + 1) (Fin (j + 3) → R)).symm
                    (fun r t ↦ p.1 ⟨by have := hd.down; dsimp [P1Label.deg] at this; omega⟩ k t r) },
               { f00 := fun _ ↦ 0, f11 := fun _ ↦ 0, f01 := fun _ ↦ 0
                 f10 := fun hd ↦ (finLinEquiv R (m + 1) (Fin (j + 4) → R)).symm
                    (fun r t ↦ p.2 ⟨by have := hd.down; dsimp [P1Label.deg] at this; omega⟩ 0 t r) })
            left_inv := fun u ↦ by
              refine Prod.ext (funext fun k ↦ Hom2.ext ?_ ?_ ?_ ?_) (Hom2.ext ?_ ?_ ?_ ?_)
              · funext _; apply LinearMap.ext; intro v; have hv : v = 0 := funext fun r ↦ r.elim0; rw [hv]; simp
              · funext _; apply LinearMap.ext; intro v; funext t; exact t.elim0
              · funext _; apply LinearMap.ext; intro v; funext t; exact t.elim0
              · funext hd; apply (finLinEquiv R (m + 1) (Fin (j + 3) → R)).injective
                rw [(finLinEquiv R (m + 1) (Fin (j + 3) → R)).apply_symm_apply]; rfl
              · funext _; apply LinearMap.ext; intro v; have hv : v = 0 := funext fun r ↦ r.elim0; rw [hv]; simp
              · funext _; apply LinearMap.ext; intro v; funext t; exact t.elim0
              · funext _; apply LinearMap.ext; intro v; funext t; exact t.elim0
              · funext hd; apply (finLinEquiv R (m + 1) (Fin (j + 4) → R)).injective
                rw [(finLinEquiv R (m + 1) (Fin (j + 4) → R)).apply_symm_apply]; rfl
            right_inv := fun p ↦ by
              refine Prod.ext (funext fun hs ↦ funext fun k ↦ funext fun t ↦ funext fun r ↦ ?_)
                (funext fun hs ↦ funext fun k ↦ funext fun t ↦ funext fun r ↦ ?_)
              · change finLinEquiv R (m + 1) (Fin (j + 3) → R) ((finLinEquiv R (m + 1) (Fin (j + 3) → R)).symm _) r t = _
                rw [(finLinEquiv R (m + 1) (Fin (j + 3) → R)).apply_symm_apply]
              · fin_cases k; dsimp only [Fin.isValue]
                rw [← finLinEquiv_apply, (finLinEquiv R (m + 1) (Fin (j + 4) → R)).apply_symm_apply]; rfl
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        comm := fun s u ↦ by
          refine Prod.ext (funext fun hs ↦ funext fun k ↦ funext fun t ↦ funext fun r ↦ ?_)
            (funext fun hs ↦ funext fun k ↦ funext fun t ↦ funext fun r ↦ ?_)
          · have h0 := congrFun (rel4UW_d_fst_eq_zero R (m + 2) j s u) k
            change (0 : R) = (((rel4UWComplex R (m + 2) j).d s u).1 k).f10 _ (Pi.single r 1) t
            rw [h0]; rfl
          · have hs2 : s = 2 := by have := hs.down; omega
            subst hs2; fin_cases k
            change (((-1 : ℤˣ) • diagSurjOp R (Fin (m + 1) → R) 1 (j + 3)) _) 0 t r = _
            rw [LinearMap.smul_apply, Units.neg_smul, one_smul]
            exact (rel4UW_d_succ2 R m j u t r).symm }
    ((SDR.ofIso iso).trans (SDR.ofIso (twoTermSignIso 2 (diagSurjOp R (Fin (m + 1) → R) 1 (j + 3)) (-1)))).trans
      ((diagSurjSDR R (Fin (m + 1) → R) 2 1 (j + 3) (by omega)).trans
        (SDR.ofIso (singleComplexIso 2 (finFunCongr R (Fin (m + 1) → R) (by omega)))))

/-! #### Part 2b: SDR for `Rel4RS` -/

/-- `rel4RSComplex.d` vanishes on the `rel4` slot in every degree. -/
private lemma rel4RS_d_fst_eq_zero (i j : ℕ) (s : ℤ) (b : Rel4RSX R i j s) :
    ((rel4RSComplex R i j).d s b).1 = 0 := by
  funext k
  set x : LayerABX R i j s := (layerABSplitEquiv R i j s).symm ((0, b), 0)
  set f : P1Var0 R i j s := layerABToP1Var R i j s x
  have hV0 : ∀ v, (graphRaw R j).labelEnd (.rel4 k) (p1VVal f v) =
      p1VVal f ((graphRaw R i).labelEnd (.rel4 k) v) := fun _ ↦ by rw [p1VVal_layerABToP1Var]; simp
  have h0_mn : ∀ (w : Fin 2) (v : (graphRaw R i).Carrier),
      p1AVal f (pA R (withPin := false) (.mn w) rfl) v = 0 := fun w v ↦ by
    rw [p1AVal_layerABToP1Var_of_layer3 R x ⟨.mn w, rfl⟩ rfl v]
    have hx0 : x ⟨⟨.mn w, rfl⟩, rfl⟩ = 0 := by fin_cases w <;> (dsimp; rfl)
    rw [hx0, Hom2.toLM_zero, LinearMap.zero_apply, map_zero]
  have h0_vz : ∀ (w : Fin 2) (r : Fin 4) (v : (graphRaw R i).Carrier),
      p1AVal f (pA R (withPin := false) (.vz w r) rfl) v = 0 := fun w r v ↦ by
    rw [p1AVal_layerABToP1Var_of_layer3 R x ⟨.vz w r, rfl⟩ rfl v]
    have hx0 : x ⟨⟨.vz w r, rfl⟩, rfl⟩ = 0 := by fin_cases w <;> (dsimp; rfl)
    rw [hx0, Hom2.toLM_zero, LinearMap.zero_apply, map_zero]
  have hL0 : ∀ (w : Fin 2) (b1 b2 : pathAlgebra R (P1V false)),
      ∀ v, p1AVal f (pA R (withPin := false) (.mn w) rfl * b1 * b2) v = 0 := fun w b1 b2 ↦ by
    rw [mul_assoc]
    exact p1AVal_mul_zero_of_left R f _ (h0_mn w) (action_unop_pA_eq_zero R i (.mn w) rfl rfl)
  have hR0 : ∀ (a : pathAlgebra R (P1V false)) (w : Fin 2) (r : Fin 4),
      ∀ v, p1AVal f (a * pA R (withPin := false) (.vz w r) rfl) v = 0 := fun a w r ↦
    p1AVal_mul_zero_of_right R f a (h0_vz w r) (action_unop_pA_eq_zero R j (.vz w r) rfl rfl)
  have hd0 := p1AVal_d_eq_zero_of_v_and_bdry R f ⟨.rel4 k, rfl⟩ hV0 (by
    dsimp only [p1LabelBoundary, lhs4, aM, aN, aV, aZ]
    exact p1AVal_add_zero R f
      (p1AVal_sub_zero R f
        (p1AVal_add_zero R f (hL0 0 _ _) (hL0 1 _ _))
        (p1AVal_add_zero R f (hR0 _ 0 k.castSucc) (hR0 _ 0 k.succ)))
      (p1AVal_add_zero R f (hR0 _ 1 k.castSucc) (hR0 _ 1 k.succ)))
  change Hom2.ofLM _ ((evalV R (graphRaw R j) 6).comp
    ((p1AVal (p1VarD f) (pA R (withPin := false) (.rel4 k) rfl)).comp
      (singleV R (graphRaw R i) 1))) = 0
  rw [hd0, LinearMap.zero_comp, LinearMap.comp_zero, Hom2.ofLM_zero]

/-- Helper: boundary of `rel4S k` when only `rel4, rel4S` are nonzero. -/
private lemma p1AVal_rel4S_bdry_of_rs {i j : ℕ} {s : ℤ} (b : Rel4RSX R i j s)
    (k : Fin 2) (v : (graphRaw R i).Carrier) :
    p1AVal (layerABToP1Var R i j s ((layerABSplitEquiv R i j s).symm ((0, b), 0)))
      (p1LabelBoundary R (withPin := false) (.rel4S k)) v =
    (graphRaw R j).labelEnd (.kron 2 false)
      (singleV R (graphRaw R j) 6 ((b.1 k.castSucc).toLM (v 1))) -
    (graphRaw R j).labelEnd (.kron 2 true)
      (singleV R (graphRaw R j) 6 ((b.1 k.succ).toLM (v 1))) := by
  set x : LayerABX R i j s := (layerABSplitEquiv R i j s).symm ((0, b), 0)
  set f : P1Var0 R i j s := layerABToP1Var R i j s x
  have h0_mn : ∀ (w : Fin 2) (v' : (graphRaw R i).Carrier),
      p1AVal f (pA R (withPin := false) (.mn w) rfl) v' = 0 := fun w v' ↦ by
    rw [p1AVal_layerABToP1Var_of_layer3 R x ⟨.mn w, rfl⟩ rfl v']
    have hx0 : x ⟨⟨.mn w, rfl⟩, rfl⟩ = 0 := by fin_cases w <;> (dsimp; rfl)
    rw [hx0, Hom2.toLM_zero, LinearMap.zero_apply, map_zero]
  have h0_vzR : ∀ (w : Fin 2) (r : Fin 3) (v' : (graphRaw R i).Carrier),
      p1AVal f (pA R (withPin := false) (.vzR w r) rfl) v' = 0 := fun w r v' ↦ by
    rw [p1AVal_layerABToP1Var_of_layer3 R x ⟨.vzR w r, rfl⟩ rfl v']
    have hx0 : x ⟨⟨.vzR w r, rfl⟩, rfl⟩ = 0 := by fin_cases w <;> (dsimp; rfl)
    rw [hx0, Hom2.toLM_zero, LinearMap.zero_apply, map_zero]
  have hL0 : ∀ (w : Fin 2) (b1 b2 : pathAlgebra R (P1V false)),
      ∀ v', p1AVal f (pA R (withPin := false) (.mn w) rfl * b1 * b2) v' = 0 := fun w b1 b2 ↦ by
    rw [mul_assoc]
    exact p1AVal_mul_zero_of_left R f _ (h0_mn w) (action_unop_pA_eq_zero R i (.mn w) rfl rfl)
  have hR0 : ∀ (a : pathAlgebra R (P1V false)) (w : Fin 2) (r : Fin 3),
      ∀ v', p1AVal f (a * pA R (withPin := false) (.vzR w r) rfl) v' = 0 := fun a w r ↦
    p1AVal_mul_zero_of_right R f a (h0_vzR w r) (action_unop_pA_eq_zero R j (.vzR w r) rfl rfl)
  have hcorr : p1AVal f (corrS4 R k) v = 0 := by
    dsimp only [corrS4, aM, aN, aVR, aZR]
    exact p1AVal_add_zero R f
      (p1AVal_sub_zero R f
        (p1AVal_add_zero R f (hL0 0 _ _) (hL0 1 _ _))
        (p1AVal_add_zero R f (hR0 _ 0 k.castSucc) (hR0 _ 0 k.succ)))
      (p1AVal_add_zero R f (hR0 _ 1 k.castSucc) (hR0 _ 1 k.succ)) v
  dsimp only [p1LabelBoundary, ar4, yQ, xQ]
  rw [p1AVal_sub_path, hcorr, sub_zero, p1AVal_sub_path,
    p1AVal_mul_pA_of_left_act_zero R f ⟨.rel4 k.castSucc, rfl⟩ rfl _,
    p1AVal_mul_pA_of_left_act_zero R f ⟨.rel4 k.succ, rfl⟩ rfl _,
    P1ZeroDiffRaw.action_pA, P1ZeroDiffRaw.action_pA,
    p1AVal_layerABToP1Var_of_layer3 R x ⟨.rel4 k.castSucc, rfl⟩ rfl,
    p1AVal_layerABToP1Var_of_layer3 R x ⟨.rel4 k.succ, rfl⟩ rfl]
  rfl

/-- Evaluate `rel4RSComplex.d` on `rel4S k` for `i = 0` or `i = 1` (`s = 2`, `f00`). -/
private lemma rel4RS_d_f00 (i j : ℕ) (hi : i = 0 ∨ i = 1) (b : Rel4RSX R i j 2)
    (k : Fin 2) (t : Fin (j + 4)) (r : Fin (graphDim0 i 1)) :
    ((((rel4RSComplex R i j).d 2 b).2 k).f00 ⟨by norm_num⟩ (Pi.single r 1)) t =
      diagSurjOp R (Fin (graphDim0 i 1) → R) 2 (j + 3)
        (fun k' t' r' ↦ (b.1 k').f00 ⟨by norm_num⟩ (Pi.single r' 1) t') k t r := by
  set x : LayerABX R i j 2 := (layerABSplitEquiv R i j 2).symm ((0, b), 0)
  set f : P1Var0 R i j 2 := layerABToP1Var R i j 2 x
  have hV0 : ∀ v, (graphRaw R j).labelEnd (.rel4S k) (p1VVal f v) =
      p1VVal f ((graphRaw R i).labelEnd (.rel4S k) v) := fun _ ↦ by rw [p1VVal_layerABToP1Var]; simp
  change (((p1VarToCoord R i j (2 + 1) (p1VarD f)).2 ⟨.rel4S k, rfl⟩).f00 ⟨by norm_num⟩ (Pi.single r 1)) t = _
  rw [p1VarD_coord_f00_of_zeroV R f ⟨.rel4S k, rfl⟩ hV0 (by norm_num), gradedSign_two_val, one_smul]
  change (p1AVal f (p1LabelBoundary R (withPin := false) (.rel4S k))
    (singleV R (graphRaw R i) 1 (Pi.single r 1, 0)) 7).1 t = _
  rw [p1AVal_rel4S_bdry_of_rs R b k, singleV_apply_self]
  have hlm : ∀ k' : Fin 3, (b.1 k').toLM (Pi.single r 1, 0) =
      ((b.1 k').f00 ⟨by norm_num⟩ (Pi.single r 1), 0) := by
    intro k'; dsimp only [Hom2.toLM, LinearMap.coe_mk, AddHom.coe_mk]
    rw [dif_tAB (by norm_num : (-1 : ℤ) + (2 - 1) = 0)]
    exact Prod.ext rfl (funext fun u ↦ u.elim0)
  rw [hlm k.castSucc, hlm k.succ]
  change (((graphRaw R j).labelEnd (.kron 2 false) _ 7).1 -
    ((graphRaw R j).labelEnd (.kron 2 true) _ 7).1) t = _
  rw [Pi.sub_apply, labelEnd_kron2_singleV6 R j false, labelEnd_kron2_singleV6 R j true]
  dsimp only [diagSurjOp, LinearMap.coe_mk, AddHom.coe_mk, polyMulY, polyMulX, Pi.sub_apply]
  congr 1
  · by_cases h : 0 < t.1 <;> simp [h]
  · by_cases h : t.1 < j + 3 <;> simp [h]

/-- Evaluate `rel4RSComplex.d` on `rel4S k` for `i = m + 2` (`s = 1`, `f10`). -/
private lemma rel4RS_d_succ2 (m j : ℕ) (b : Rel4RSX R (m + 2) j 1)
    (k : Fin 2) (t : Fin (j + 4)) (r : Fin m) :
    ((((rel4RSComplex R (m + 2) j).d 1 b).2 k).f10 ⟨by norm_num⟩ (Pi.single r 1)) t =
      diagSurjOp R (Fin m → R) 2 (j + 3)
        (fun k' t' r' ↦ (b.1 k').f10 ⟨by norm_num⟩ (Pi.single r' 1) t') k t r := by
  set x : LayerABX R (m + 2) j 1 := (layerABSplitEquiv R (m + 2) j 1).symm ((0, b), 0)
  set f : P1Var0 R (m + 2) j 1 := layerABToP1Var R (m + 2) j 1 x
  have hV0 : ∀ v, (graphRaw R j).labelEnd (.rel4S k) (p1VVal f v) =
      p1VVal f ((graphRaw R (m + 2)).labelEnd (.rel4S k) v) := fun _ ↦ by rw [p1VVal_layerABToP1Var]; simp
  change (((p1VarToCoord R (m + 2) j (1 + 1) (p1VarD f)).2 ⟨.rel4S k, rfl⟩).f10 ⟨by norm_num⟩ (Pi.single r 1)) t = _
  rw [p1VarD_coord_f10_of_zeroV R f ⟨.rel4S k, rfl⟩ hV0 (by norm_num), gradedSign_one_val,
    neg_smul, one_smul, neg_neg]
  change (p1AVal f (p1LabelBoundary R (withPin := false) (.rel4S k))
    (singleV R (graphRaw R (m + 2)) 1 (0, Pi.single r 1)) 7).1 t = _
  rw [p1AVal_rel4S_bdry_of_rs R b k, singleV_apply_self]
  have hlm : ∀ k' : Fin 3, (b.1 k').toLM (0, Pi.single r 1) =
      ((b.1 k').f10 ⟨by norm_num⟩ (Pi.single r 1), 0) := by
    intro k'; dsimp only [Hom2.toLM, LinearMap.coe_mk, AddHom.coe_mk]
    rw [dif_fAB (by norm_num : ¬ ((-1 : ℤ) + (1 - 1) = 0)),
      dif_fAB (by norm_num : ¬ ((-1 : ℤ) + (1 - 1) = 1)),
      dif_tAB (by norm_num : (-1 : ℤ) + (1 - 1) = -1)]
  rw [hlm k.castSucc, hlm k.succ]
  change (((graphRaw R j).labelEnd (.kron 2 false) _ 7).1 -
    ((graphRaw R j).labelEnd (.kron 2 true) _ 7).1) t = _
  rw [Pi.sub_apply, labelEnd_kron2_singleV6 R j false, labelEnd_kron2_singleV6 R j true]
  dsimp only [diagSurjOp, LinearMap.coe_mk, AddHom.coe_mk, polyMulY, polyMulX, Pi.sub_apply]
  congr 1
  · by_cases h : 0 < t.1 <;> simp [h]
  · by_cases h : t.1 < j + 3 <;> simp [h]

/-- Target complex for `rel4RSSDR`. -/
def rel4RSTarget (i j : ℕ) : GradedComplex R :=
  match i with
  | 0 => SDR.singleComplex (R := R) 2 (Fin (j + 1) → Fin 2 → R)
  | 1 => SDR.singleComplex (R := R) 2 (Fin (j + 1) → R)
  | m + 2 => SDR.singleComplex (R := R) 1 (Fin (j + 1) → Fin m → R)

/-- SDR for `rel4RSComplex R i j` onto `rel4RSTarget R i j`. -/
def rel4RSSDR (i j : ℕ) : SDR (rel4RSComplex R i j) (rel4RSTarget R i j) :=
  match i with
  | 0 =>
    let iso : GradedIso (rel4RSComplex R 0 j)
        (SDR.twoTermComplex (R := R) 2 (diagSurjOp R (Fin 2 → R) 2 (j + 3))) :=
      { e := fun s ↦
          { toFun := fun b ↦
              (fun hs k t r ↦ (b.1 k).f00 ⟨by have := hs.down; dsimp [P1Label.deg]; omega⟩ (Pi.single r 1) t,
               fun hs k t r ↦ (b.2 k).f00 ⟨by have := hs.down; dsimp [P1Label.deg]; omega⟩ (Pi.single r 1) t)
            invFun := fun p ↦
              (fun k ↦
                { f00 := fun hd ↦ (finLinEquiv R 2 (Fin (j + 3) → R)).symm
                    (fun r t ↦ p.1 ⟨by have := hd.down; dsimp [P1Label.deg] at this; omega⟩ k t r)
                  f11 := fun _ ↦ 0, f01 := fun _ ↦ 0, f10 := fun _ ↦ 0 },
               fun k ↦
                { f00 := fun hd ↦ (finLinEquiv R 2 (Fin (j + 4) → R)).symm
                    (fun r t ↦ p.2 ⟨by have := hd.down; dsimp [P1Label.deg] at this; omega⟩ k t r)
                  f11 := fun _ ↦ 0, f01 := fun _ ↦ 0, f10 := fun _ ↦ 0 })
            left_inv := fun b ↦ by
              refine Prod.ext (funext fun k ↦ Hom2.ext ?_ ?_ ?_ ?_) (funext fun k ↦ Hom2.ext ?_ ?_ ?_ ?_)
              · funext hd; apply (finLinEquiv R 2 (Fin (j + 3) → R)).injective
                rw [(finLinEquiv R 2 (Fin (j + 3) → R)).apply_symm_apply]; rfl
              · funext _; apply LinearMap.ext; intro _; funext t; exact t.elim0
              · funext _; apply LinearMap.ext; intro _; funext t; exact t.elim0
              · funext _; apply LinearMap.ext; intro v; have hv : v = 0 := funext fun r ↦ r.elim0; rw [hv]; simp
              · funext hd; apply (finLinEquiv R 2 (Fin (j + 4) → R)).injective
                rw [(finLinEquiv R 2 (Fin (j + 4) → R)).apply_symm_apply]; rfl
              · funext _; apply LinearMap.ext; intro _; funext t; exact t.elim0
              · funext _; apply LinearMap.ext; intro _; funext t; exact t.elim0
              · funext _; apply LinearMap.ext; intro v; have hv : v = 0 := funext fun r ↦ r.elim0; rw [hv]; simp
            right_inv := fun p ↦ by
              refine Prod.ext (funext fun hs ↦ funext fun k ↦ funext fun t ↦ funext fun r ↦ ?_)
                (funext fun hs ↦ funext fun k ↦ funext fun t ↦ funext fun r ↦ ?_)
              · dsimp only
                rw [← finLinEquiv_apply, (finLinEquiv R 2 (Fin (j + 3) → R)).apply_symm_apply]
              · dsimp only
                rw [← finLinEquiv_apply, (finLinEquiv R 2 (Fin (j + 4) → R)).apply_symm_apply]
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        comm := fun s b ↦ by
          refine Prod.ext (funext fun hs ↦ funext fun k ↦ funext fun t ↦ funext fun r ↦ ?_)
            (funext fun hs ↦ funext fun k ↦ funext fun t ↦ funext fun r ↦ ?_)
          · have h0 := congrFun (rel4RS_d_fst_eq_zero R 0 j s b) k
            change (0 : R) = (((rel4RSComplex R 0 j).d s b).1 k).f00 _ (Pi.single r 1) t
            rw [h0]; rfl
          · have hs2 : s = 2 := by have := hs.down; omega
            subst hs2
            exact (rel4RS_d_f00 R 0 j (Or.inl rfl) b k t r).symm }
    (SDR.ofIso iso).trans
      ((diagSurjSDR R (Fin 2 → R) 2 2 (j + 3) (by omega)).trans
        (SDR.ofIso (singleComplexIso 2 (finFunCongr R (Fin 2 → R) (by omega)))))
  | 1 =>
    let iso : GradedIso (rel4RSComplex R 1 j)
        (SDR.twoTermComplex (R := R) 2 (diagSurjOp R R 2 (j + 3))) :=
      { e := fun s ↦
          { toFun := fun b ↦
              (fun hs k t ↦ (b.1 k).f00 ⟨by have := hs.down; dsimp [P1Label.deg]; omega⟩ (Pi.single 0 1) t,
               fun hs k t ↦ (b.2 k).f00 ⟨by have := hs.down; dsimp [P1Label.deg]; omega⟩ (Pi.single 0 1) t)
            invFun := fun p ↦
              (fun k ↦
                { f00 := fun hd ↦ (finLinEquiv R 1 (Fin (j + 3) → R)).symm
                    (fun _ t ↦ p.1 ⟨by have := hd.down; dsimp [P1Label.deg] at this; omega⟩ k t)
                  f11 := fun _ ↦ 0, f01 := fun _ ↦ 0, f10 := fun _ ↦ 0 },
               fun k ↦
                { f00 := fun hd ↦ (finLinEquiv R 1 (Fin (j + 4) → R)).symm
                    (fun _ t ↦ p.2 ⟨by have := hd.down; dsimp [P1Label.deg] at this; omega⟩ k t)
                  f11 := fun _ ↦ 0, f01 := fun _ ↦ 0, f10 := fun _ ↦ 0 })
            left_inv := fun b ↦ by
              refine Prod.ext (funext fun k ↦ Hom2.ext ?_ ?_ ?_ ?_) (funext fun k ↦ Hom2.ext ?_ ?_ ?_ ?_)
              · funext hd; apply (finLinEquiv R 1 (Fin (j + 3) → R)).injective
                rw [(finLinEquiv R 1 (Fin (j + 3) → R)).apply_symm_apply]
                funext r t; fin_cases r; rfl
              · funext _; apply LinearMap.ext; intro _; funext t; exact t.elim0
              · funext _; apply LinearMap.ext; intro _; funext t; exact t.elim0
              · funext _; apply LinearMap.ext; intro v; have hv : v = 0 := funext fun r ↦ r.elim0; rw [hv]; simp
              · funext hd; apply (finLinEquiv R 1 (Fin (j + 4) → R)).injective
                rw [(finLinEquiv R 1 (Fin (j + 4) → R)).apply_symm_apply]
                funext r t; fin_cases r; rfl
              · funext _; apply LinearMap.ext; intro _; funext t; exact t.elim0
              · funext _; apply LinearMap.ext; intro _; funext t; exact t.elim0
              · funext _; apply LinearMap.ext; intro v; have hv : v = 0 := funext fun r ↦ r.elim0; rw [hv]; simp
            right_inv := fun p ↦ by
              refine Prod.ext (funext fun hs ↦ funext fun k ↦ funext fun t ↦ ?_)
                (funext fun hs ↦ funext fun k ↦ funext fun t ↦ ?_)
              · dsimp only
                rw [← finLinEquiv_apply, (finLinEquiv R 1 (Fin (j + 3) → R)).apply_symm_apply]
              · dsimp only
                rw [← finLinEquiv_apply, (finLinEquiv R 1 (Fin (j + 4) → R)).apply_symm_apply]
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        comm := fun s b ↦ by
          refine Prod.ext (funext fun hs ↦ funext fun k ↦ funext fun t ↦ ?_)
            (funext fun hs ↦ funext fun k ↦ funext fun t ↦ ?_)
          · have h0 := congrFun (rel4RS_d_fst_eq_zero R 1 j s b) k
            change (0 : R) = (((rel4RSComplex R 1 j).d s b).1 k).f00 _ (Pi.single 0 1) t
            rw [h0]; rfl
          · have hs2 : s = 2 := by have := hs.down; omega
            subst hs2
            have h := (rel4RS_d_f00 R 1 j (Or.inr rfl) b k t 0).symm
            change diagSurjOp R R 2 (j + 3) _ k t = _
            dsimp only [diagSurjOp, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply] at h ⊢
            by_cases h1 : 0 < t.1 <;> by_cases h2 : t.1 < j + 3 <;> simp [h1, h2] at h ⊢ <;> exact h }
    (SDR.ofIso iso).trans
      ((diagSurjSDR R R 2 2 (j + 3) (by omega)).trans
        (SDR.ofIso (singleComplexIso 2 (finFunCongr R R (by omega)))))
  | m + 2 =>
    let iso : GradedIso (rel4RSComplex R (m + 2) j)
        (SDR.twoTermComplex (R := R) 1 (diagSurjOp R (Fin m → R) 2 (j + 3))) :=
      { e := fun s ↦
          { toFun := fun b ↦
              (fun hs k t r ↦ (b.1 k).f10 ⟨by have := hs.down; dsimp [P1Label.deg]; omega⟩ (Pi.single r 1) t,
               fun hs k t r ↦ (b.2 k).f10 ⟨by have := hs.down; dsimp [P1Label.deg]; omega⟩ (Pi.single r 1) t)
            invFun := fun p ↦
              (fun k ↦
                { f00 := fun _ ↦ 0, f11 := fun _ ↦ 0, f01 := fun _ ↦ 0
                  f10 := fun hd ↦ (finLinEquiv R m (Fin (j + 3) → R)).symm
                    (fun r t ↦ p.1 ⟨by have := hd.down; dsimp [P1Label.deg] at this; omega⟩ k t r) },
               fun k ↦
                { f00 := fun _ ↦ 0, f11 := fun _ ↦ 0, f01 := fun _ ↦ 0
                  f10 := fun hd ↦ (finLinEquiv R m (Fin (j + 4) → R)).symm
                    (fun r t ↦ p.2 ⟨by have := hd.down; dsimp [P1Label.deg] at this; omega⟩ k t r) })
            left_inv := fun b ↦ by
              refine Prod.ext (funext fun k ↦ Hom2.ext ?_ ?_ ?_ ?_) (funext fun k ↦ Hom2.ext ?_ ?_ ?_ ?_)
              · funext _; apply LinearMap.ext; intro v; have hv : v = 0 := funext fun r ↦ r.elim0; rw [hv]; simp
              · funext _; apply LinearMap.ext; intro _; funext t; exact t.elim0
              · funext _; apply LinearMap.ext; intro _; funext t; exact t.elim0
              · funext hd; apply (finLinEquiv R m (Fin (j + 3) → R)).injective
                rw [(finLinEquiv R m (Fin (j + 3) → R)).apply_symm_apply]; rfl
              · funext _; apply LinearMap.ext; intro v; have hv : v = 0 := funext fun r ↦ r.elim0; rw [hv]; simp
              · funext _; apply LinearMap.ext; intro _; funext t; exact t.elim0
              · funext _; apply LinearMap.ext; intro _; funext t; exact t.elim0
              · funext hd; apply (finLinEquiv R m (Fin (j + 4) → R)).injective
                rw [(finLinEquiv R m (Fin (j + 4) → R)).apply_symm_apply]; rfl
            right_inv := fun p ↦ by
              refine Prod.ext (funext fun hs ↦ funext fun k ↦ funext fun t ↦ funext fun r ↦ ?_)
                (funext fun hs ↦ funext fun k ↦ funext fun t ↦ funext fun r ↦ ?_)
              · change finLinEquiv R m (Fin (j + 3) → R) ((finLinEquiv R m (Fin (j + 3) → R)).symm _) r t = _
                rw [(finLinEquiv R m (Fin (j + 3) → R)).apply_symm_apply]
              · change finLinEquiv R m (Fin (j + 4) → R) ((finLinEquiv R m (Fin (j + 4) → R)).symm _) r t = _
                rw [(finLinEquiv R m (Fin (j + 4) → R)).apply_symm_apply]
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        comm := fun s b ↦ by
          refine Prod.ext (funext fun hs ↦ funext fun k ↦ funext fun t ↦ funext fun r ↦ ?_)
            (funext fun hs ↦ funext fun k ↦ funext fun t ↦ funext fun r ↦ ?_)
          · have h0 := congrFun (rel4RS_d_fst_eq_zero R (m + 2) j s b) k
            change (0 : R) = (((rel4RSComplex R (m + 2) j).d s b).1 k).f10 _ (Pi.single r 1) t
            rw [h0]; rfl
          · have hs1 : s = 1 := by have := hs.down; omega
            subst hs1
            exact (rel4RS_d_succ2 R m j b k t r).symm }
    (SDR.ofIso iso).trans
      ((diagSurjSDR R (Fin m → R) 1 2 (j + 3) (by omega)).trans
        (SDR.ofIso (singleComplexIso 1 (finFunCongr R (Fin m → R) (by omega)))))

/-! #### Part 2c: Merge `Rel4UW` and `Rel4RS` to build `abRel4SDR` -/

/-- Helper: boundary of `rel4U 0` when only `rel4, rel4S` are nonzero. -/
private lemma p1AVal_rel4U0_bdry_of_rs {i j : ℕ} {s : ℤ} (b : Rel4RSX R i j s)
    (v : (graphRaw R i).Carrier) :
    p1AVal (layerABToP1Var R i j s ((layerABSplitEquiv R i j s).symm ((0, b), 0)))
      (p1LabelBoundary R (withPin := false) (.rel4U 0)) v =
    singleV R (graphRaw R j) 6 ((b.1 0).toLM (((graphRaw R i).labelEnd (.kron 0 false) v) 1)) -
    singleV R (graphRaw R j) 6 ((b.1 1).toLM (((graphRaw R i).labelEnd (.kron 0 true) v) 1)) := by
  set x : LayerABX R i j s := (layerABSplitEquiv R i j s).symm ((0, b), 0)
  set f : P1Var0 R i j s := layerABToP1Var R i j s x
  have h0_mnR : ∀ (w : Fin 2) (isX : Bool) (v' : (graphRaw R i).Carrier),
      p1AVal f (pA R (withPin := false) (.mnR w isX) rfl) v' = 0 := fun w isX v' ↦ by
    rw [p1AVal_layerABToP1Var_of_layer3 R x ⟨.mnR w isX, rfl⟩ rfl v']
    have hx0 : x ⟨⟨.mnR w isX, rfl⟩, rfl⟩ = 0 := by fin_cases w <;> cases isX <;> (dsimp; rfl)
    rw [hx0, Hom2.toLM_zero, LinearMap.zero_apply, map_zero]
  have h0_vz : ∀ (w : Fin 2) (r : Fin 4) (v' : (graphRaw R i).Carrier),
      p1AVal f (pA R (withPin := false) (.vz w r) rfl) v' = 0 := fun w r v' ↦ by
    rw [p1AVal_layerABToP1Var_of_layer3 R x ⟨.vz w r, rfl⟩ rfl v']
    have hx0 : x ⟨⟨.vz w r, rfl⟩, rfl⟩ = 0 := by fin_cases w <;> (dsimp; rfl)
    rw [hx0, Hom2.toLM_zero, LinearMap.zero_apply, map_zero]
  have hL0 : ∀ (w : Fin 2) (isX : Bool) (b1 b2 : pathAlgebra R (P1V false)),
      ∀ v', p1AVal f (pA R (withPin := false) (.mnR w isX) rfl * b1 * b2) v' = 0 := fun w isX b1 b2 ↦ by
    rw [mul_assoc]
    exact p1AVal_mul_zero_of_left R f _ (h0_mnR w isX) (action_unop_pA_eq_zero R i (.mnR w isX) rfl rfl)
  have hR0 : ∀ (a : pathAlgebra R (P1V false)) (w : Fin 2) (r : Fin 4),
      ∀ v', p1AVal f (a * pA R (withPin := false) (.vz w r) rfl) v' = 0 := fun a w r ↦
    p1AVal_mul_zero_of_right R f a (h0_vz w r) (action_unop_pA_eq_zero R j (.vz w r) rfl rfl)
  have hcorr : p1AVal f (corrU4 R 0) v = 0 := by
    dsimp only [corrU4, aMR, aNR, aV, aZ]
    exact p1AVal_add_zero R f
      (p1AVal_sub_zero R f
        (p1AVal_sub_zero R f
          (p1AVal_add_zero R f
            (p1AVal_sub_zero R f (hL0 0 false _ _) (hL0 0 true _ _))
            (hL0 1 false _ _))
          (hL0 1 true _ _))
        (p1AVal_sub_zero R f
          (p1AVal_sub_zero R f (hR0 _ 0 0) (hR0 _ 0 1)) (hR0 _ 0 2)))
      (p1AVal_sub_zero R f
        (p1AVal_sub_zero R f (hR0 _ 1 0) (hR0 _ 1 1)) (hR0 _ 1 2)) v
  dsimp only [p1LabelBoundary, yP, xP, ar4]
  simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one]
  rw [p1AVal_sub_path, hcorr, sub_zero, p1AVal_sub_path,
    p1AVal_mul_pA_of_right_act_zero R f _ ⟨.rel4 0, rfl⟩ rfl,
    p1AVal_mul_pA_of_right_act_zero R f _ ⟨.rel4 1, rfl⟩ rfl,
    P1ZeroDiffRaw.action_pA, P1ZeroDiffRaw.action_pA,
    p1AVal_layerABToP1Var_of_layer3 R x ⟨.rel4 0, rfl⟩ rfl,
    p1AVal_layerABToP1Var_of_layer3 R x ⟨.rel4 1, rfl⟩ rfl]
  rfl

/-- Explicit `rel4RSSDR.i 2` evaluation for `i = 0`. -/
private lemma rel4RSSDR_i_zero (j : ℕ) (c : Fin (j + 1) → Fin 2 → R)
    (k : Fin 3) (r : Fin 2) (t : Fin (j + 3)) :
    ((((rel4RSSDR R 0 j).i 2 (fun _ ↦ c)).1 k).f00 ⟨by norm_num⟩ (Pi.single r 1)) t =
      if h : k.1 ≤ t.1 ∧ t.1 < k.1 + (j + 1) then c ⟨t.1 - k.1, by omega⟩ r else 0 := by
  rw [← finLinEquiv_apply]
  change finLinEquiv R 2 (Fin (j + 3) → R)
    ((finLinEquiv R 2 (Fin (j + 3) → R)).symm _) r t = _
  rw [(finLinEquiv R 2 (Fin (j + 3) → R)).apply_symm_apply]
  change diagSurjIncl R (Fin 2 → R) 2 (j + 3) (finFunCongr R (Fin 2 → R) (by omega) c) k t r = _
  dsimp only [diagSurjIncl, LinearMap.coe_mk, AddHom.coe_mk, finFunCongr]
  by_cases h : k.1 ≤ t.1 ∧ t.1 < k.1 + (j + 1)
  · rw [dif_tAB (show k.1 ≤ t.1 ∧ t.1 < k.1 + (j + 3 - 2) by omega), dif_tAB h]; rfl
  · rw [dif_fAB (show ¬ (k.1 ≤ t.1 ∧ t.1 < k.1 + (j + 3 - 2)) by omega), dif_fAB h]; rfl

/-- Explicit `rel4RSSDR.i 1` evaluation for `i = m + 2`. -/
private lemma rel4RSSDR_i_succ2 (m j : ℕ) (c : Fin (j + 1) → Fin m → R)
    (k : Fin 3) (r : Fin m) (t : Fin (j + 3)) :
    ((((rel4RSSDR R (m + 2) j).i 1 (fun _ ↦ c)).1 k).f10 ⟨by norm_num⟩ (Pi.single r 1)) t =
      if h : k.1 ≤ t.1 ∧ t.1 < k.1 + (j + 1) then c ⟨t.1 - k.1, by omega⟩ r else 0 := by
  rw [← finLinEquiv_apply]
  change finLinEquiv R m (Fin (j + 3) → R)
    ((finLinEquiv R m (Fin (j + 3) → R)).symm _) r t = _
  rw [(finLinEquiv R m (Fin (j + 3) → R)).apply_symm_apply]
  change diagSurjIncl R (Fin m → R) 2 (j + 3) (finFunCongr R (Fin m → R) (by omega) c) k t r = _
  dsimp only [diagSurjIncl, LinearMap.coe_mk, AddHom.coe_mk, finFunCongr]
  by_cases h : k.1 ≤ t.1 ∧ t.1 < k.1 + (j + 1)
  · rw [dif_tAB (show k.1 ≤ t.1 ∧ t.1 < k.1 + (j + 3 - 2) by omega), dif_tAB h]; rfl
  · rw [dif_fAB (show ¬ (k.1 ≤ t.1 ∧ t.1 < k.1 + (j + 3 - 2)) by omega), dif_fAB h]; rfl

/-- For `i = 0`, the connecting map `H²(Rel4RS) → H³(Rel4UW)` is `-diagSurjOp 1 (j + 1)`
under `transposeFin`. -/
lemma rel4_connect_zero (j : ℕ) (c : Fin (j + 1) → Fin 2 → R) :
    twistSingleMap 2 ((rel4UWSDR R 0 j).mergedTwist (rel4RSSDR R 0 j) (splitRel4Sub R 0 j).δ) c =
      fun t ↦ -(diagSurjOp R R 1 (j + 1) (transposeFin R R (j + 1) 2 c) 0 t) := by
  have hb := rel4RSSDR_i_zero R j c
  funext t
  have htlt : t.1 < j + 3 := by have := t.2; omega
  change ((((splitRel4Sub R 0 j).δ 2 ((rel4RSSDR R 0 j).i 2 (fun _ ↦ c) : Rel4RSX R 0 j 2)).1 0).f00
    ⟨by norm_num⟩ (Pi.single 0 1)) ⟨t.1, htlt⟩ = _
  generalize ((rel4RSSDR R 0 j).i 2 (fun _ ↦ c) : Rel4RSX R 0 j 2) = b at hb ⊢
  set x : LayerABX R 0 j 2 := (layerABSplitEquiv R 0 j 2).symm ((0, b), 0)
  set f : P1Var0 R 0 j 2 := layerABToP1Var R 0 j 2 x
  have hV0 : ∀ v, (graphRaw R j).labelEnd (.rel4U 0) (p1VVal f v) =
      p1VVal f ((graphRaw R 0).labelEnd (.rel4U 0) v) := fun _ ↦ by rw [p1VVal_layerABToP1Var]; simp
  change (((p1VarToCoord R 0 j (2 + 1) (p1VarD f)).2 ⟨.rel4U 0, rfl⟩).f00 ⟨by norm_num⟩ (Pi.single 0 1))
    ⟨t.1, htlt⟩ = _
  rw [p1VarD_coord_f00_of_zeroV R f ⟨.rel4U 0, rfl⟩ hV0 (by norm_num), gradedSign_two_val, one_smul]
  change (p1AVal f (p1LabelBoundary R (withPin := false) (.rel4U 0))
    (singleV R (graphRaw R 0) 0 (Pi.single 0 1, 0)) 6).1 ⟨t.1, htlt⟩ = _
  rw [p1AVal_rel4U0_bdry_of_rs R b]
  have hyP : ((graphRaw R 0).labelEnd (.kron 0 false) (singleV R (graphRaw R 0) 0 (Pi.single 0 1, 0))) 1 =
      (Pi.single 1 1, 0) := by
    rw [(graphRaw R 0).labelEnd_apply_self]
    change (if h0 : (0 : ℤ) = 0 then
        (graphAct00 R 0 (.kron 0 false) rfl ((singleV R (graphRaw R 0) 0 (Pi.single 0 1, 0) 0).1),
         graphAct11 R 0 (.kron 0 false) rfl ((singleV R (graphRaw R 0) 0 (Pi.single 0 1, 0) 0).2))
      else _) = _
    rw [dif_tAB rfl, singleV_apply_self]
    refine Prod.ext (funext fun u ↦ ?_) (funext fun u ↦ u.elim0)
    fin_cases u <;> simp [graphAct00, polyMulY, Pi.single_apply]
  have hxP : ((graphRaw R 0).labelEnd (.kron 0 true) (singleV R (graphRaw R 0) 0 (Pi.single 0 1, 0))) 1 =
      (Pi.single 0 1, 0) := by
    rw [(graphRaw R 0).labelEnd_apply_self]
    change (if h0 : (0 : ℤ) = 0 then
        (graphAct00 R 0 (.kron 0 true) rfl ((singleV R (graphRaw R 0) 0 (Pi.single 0 1, 0) 0).1),
         graphAct11 R 0 (.kron 0 true) rfl ((singleV R (graphRaw R 0) 0 (Pi.single 0 1, 0) 0).2))
      else _) = _
    rw [dif_tAB rfl, singleV_apply_self]
    refine Prod.ext (funext fun u ↦ ?_) (funext fun u ↦ u.elim0)
    fin_cases u <;> simp [graphAct00, polyMulX, Pi.single_apply]
  rw [hyP, hxP]
  change ((singleV R (graphRaw R j) 6 ((b.1 0).toLM (Pi.single 1 1, 0)) 6).1 -
    (singleV R (graphRaw R j) 6 ((b.1 1).toLM (Pi.single 0 1, 0)) 6).1) ⟨t.1, htlt⟩ = _
  rw [Pi.sub_apply, singleV_apply_self, singleV_apply_self]
  have hlm : ∀ (k : Fin 3) (r : Fin 2), ((b.1 k).toLM (Pi.single r 1, 0)).1 =
      (b.1 k).f00 ⟨by norm_num⟩ (Pi.single r 1) := by
    intro k r; dsimp only [Hom2.toLM, LinearMap.coe_mk, AddHom.coe_mk]
    rw [dif_tAB (by norm_num : (-1 : ℤ) + (2 - 1) = 0)]
  rw [hlm 0 1, hlm 1 0, hb 0 1 ⟨t.1, htlt⟩, hb 1 0 ⟨t.1, htlt⟩]
  simp only [diagSurjOp, transposeFin, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.coe_mk,
    Fin.val_zero, Fin.val_one, Nat.zero_le, zero_add, Nat.sub_zero, true_and,
    Fin.castSucc_zero, Fin.succ_zero_eq_one]
  have h1 : (0 < t.1) ↔ (1 ≤ t.1 ∧ t.1 < 1 + (j + 1)) := by have := t.2; omega
  by_cases ht1 : t.1 < j + 1 <;> by_cases ht2 : 0 < t.1
  · rw [dif_tAB ht1, dif_tAB (h1.mp ht2), dif_tAB ht2]; abel
  · rw [dif_tAB ht1, dif_fAB (fun h ↦ ht2 (h1.mpr h)), dif_fAB ht2]; abel
  · rw [dif_fAB ht1, dif_tAB (h1.mp ht2), dif_tAB ht2]; abel
  · rw [dif_fAB ht1, dif_fAB (fun h ↦ ht2 (h1.mpr h)), dif_fAB ht2]; abel

/-- For `i = m + 2`, the connecting map `H¹(Rel4RS) → H²(Rel4UW)` is `-diagInjOp (j + 1) m`. -/
lemma rel4_connect_succ2 (m j : ℕ) (c : Fin (j + 1) → Fin m → R) :
    twistSingleMap 1 ((rel4UWSDR R (m + 2) j).mergedTwist (rel4RSSDR R (m + 2) j)
      (splitRel4Sub R (m + 2) j).δ) c =
      -(diagInjOp R R (j + 1) m c) := by
  have hb := rel4RSSDR_i_succ2 R m j c
  funext t r
  have htlt : t.1 < j + 3 := by have := t.2; omega
  change ((((splitRel4Sub R (m + 2) j).δ 1 ((rel4RSSDR R (m + 2) j).i 1 (fun _ ↦ c) : Rel4RSX R (m + 2) j 1)).1 0).f10
    ⟨by norm_num⟩ (Pi.single r 1)) ⟨t.1, htlt⟩ = _
  generalize ((rel4RSSDR R (m + 2) j).i 1 (fun _ ↦ c) : Rel4RSX R (m + 2) j 1) = b at hb ⊢
  set x : LayerABX R (m + 2) j 1 := (layerABSplitEquiv R (m + 2) j 1).symm ((0, b), 0)
  set f : P1Var0 R (m + 2) j 1 := layerABToP1Var R (m + 2) j 1 x
  have hV0 : ∀ v, (graphRaw R j).labelEnd (.rel4U 0) (p1VVal f v) =
      p1VVal f ((graphRaw R (m + 2)).labelEnd (.rel4U 0) v) := fun _ ↦ by rw [p1VVal_layerABToP1Var]; simp
  change (((p1VarToCoord R (m + 2) j (1 + 1) (p1VarD f)).2 ⟨.rel4U 0, rfl⟩).f10 ⟨by norm_num⟩ (Pi.single r 1))
    ⟨t.1, htlt⟩ = _
  rw [p1VarD_coord_f10_of_zeroV R f ⟨.rel4U 0, rfl⟩ hV0 (by norm_num), gradedSign_one_val,
    neg_smul, one_smul, neg_neg]
  change (p1AVal f (p1LabelBoundary R (withPin := false) (.rel4U 0))
    (singleV R (graphRaw R (m + 2)) 0 (0, Pi.single r 1)) 6).1 ⟨t.1, htlt⟩ = _
  rw [p1AVal_rel4U0_bdry_of_rs R b]
  have hact : ∀ isX : Bool,
      ((graphRaw R (m + 2)).labelEnd (.kron 0 isX) (singleV R (graphRaw R (m + 2)) 0 (0, Pi.single r 1))) 1 =
      (0, if isX then dualMulX R m (Pi.single r 1) else dualMulY R m (Pi.single r 1)) := by
    intro isX
    rw [(graphRaw R (m + 2)).labelEnd_apply_self]
    change (if h0 : (0 : ℤ) = 0 then
        (graphAct00 R (m + 2) (.kron 0 isX) rfl ((singleV R (graphRaw R (m + 2)) 0 (0, Pi.single r 1) 0).1),
         graphAct11 R (m + 2) (.kron 0 isX) rfl ((singleV R (graphRaw R (m + 2)) 0 (0, Pi.single r 1) 0).2))
      else _) = _
    rw [dif_tAB rfl, singleV_apply_self]
    refine Prod.ext (map_zero _) ?_
    cases isX <;> rfl
  rw [hact false, hact true]
  change ((singleV R (graphRaw R j) 6 ((b.1 0).toLM (0, dualMulY R m (Pi.single r 1))) 6).1 -
    (singleV R (graphRaw R j) 6 ((b.1 1).toLM (0, dualMulX R m (Pi.single r 1))) 6).1) ⟨t.1, htlt⟩ = _
  rw [Pi.sub_apply, singleV_apply_self, singleV_apply_self]
  have hlm : ∀ (k : Fin 3) (v : Fin m → R), ((b.1 k).toLM (0, v)).1 = (b.1 k).f10 ⟨by norm_num⟩ v := by
    intro k v; dsimp only [Hom2.toLM, LinearMap.coe_mk, AddHom.coe_mk]
    rw [dif_fAB (by norm_num : ¬ ((-1 : ℤ) + (1 - 1) = 0)),
      dif_fAB (by norm_num : ¬ ((-1 : ℤ) + (1 - 1) = 1)),
      dif_tAB (by norm_num : (-1 : ℤ) + (1 - 1) = -1)]
  rw [hlm 0, hlm 1]
  have hY : (b.1 0).f10 ⟨by norm_num⟩ (dualMulY R m (Pi.single r 1)) ⟨t.1, htlt⟩ =
      if h : t.1 < j + 1 ∧ 0 < r.1 then c ⟨t.1, h.1⟩ ⟨r.1 - 1, by have := r.2; omega⟩ else 0 := by
    change finLinEquiv R (m + 1) (Fin (j + 3) → R)
      (((b.1 0).f10 ⟨by norm_num⟩).comp (dualMulY R m)) r ⟨t.1, htlt⟩ = _
    rw [finLinEquiv_comp_dualMulY]
    by_cases hr : 0 < r.1
    · rw [dif_tAB hr]
      have hr' : r.1 - 1 < m := by have := r.2; omega
      change (b.1 0).f10 ⟨by norm_num⟩ (Pi.single ⟨r.1 - 1, hr'⟩ 1) ⟨t.1, htlt⟩ = _
      rw [hb 0 ⟨r.1 - 1, hr'⟩ ⟨t.1, htlt⟩]
      by_cases ht : t.1 < j + 1
      · rw [dif_tAB (show (0 : Fin 3).1 ≤ t.1 ∧ t.1 < (0 : Fin 3).1 + (j + 1) by simp [ht]),
          dif_tAB ⟨ht, hr⟩]; rfl
      · rw [dif_fAB (show ¬ ((0 : Fin 3).1 ≤ t.1 ∧ t.1 < (0 : Fin 3).1 + (j + 1)) by simp [ht]),
          dif_fAB (fun h ↦ ht h.1)]
    · rw [dif_fAB hr, dif_fAB (fun h ↦ hr h.2)]; rfl
  have hX : (b.1 1).f10 ⟨by norm_num⟩ (dualMulX R m (Pi.single r 1)) ⟨t.1, htlt⟩ =
      if h : 0 < t.1 ∧ r.1 < m then c ⟨t.1 - 1, by have := t.2; omega⟩ ⟨r.1, h.2⟩ else 0 := by
    change finLinEquiv R (m + 1) (Fin (j + 3) → R)
      (((b.1 1).f10 ⟨by norm_num⟩).comp (dualMulX R m)) r ⟨t.1, htlt⟩ = _
    rw [finLinEquiv_comp_dualMulX]
    by_cases hr : r.1 < m
    · rw [dif_tAB hr]
      change (b.1 1).f10 ⟨by norm_num⟩ (Pi.single ⟨r.1, hr⟩ 1) ⟨t.1, htlt⟩ = _
      rw [hb 1 ⟨r.1, hr⟩ ⟨t.1, htlt⟩]
      by_cases ht : 0 < t.1
      · rw [dif_tAB (show (1 : Fin 3).1 ≤ t.1 ∧ t.1 < (1 : Fin 3).1 + (j + 1) by have := t.2; simp; omega),
          dif_tAB ⟨ht, hr⟩]; rfl
      · rw [dif_fAB (show ¬ ((1 : Fin 3).1 ≤ t.1 ∧ t.1 < (1 : Fin 3).1 + (j + 1)) by simp; omega),
          dif_fAB (fun h ↦ ht h.1)]
    · rw [dif_fAB hr, dif_fAB (fun h ↦ hr h.2)]; rfl
  rw [hY, hX]
  change _ = -((if h : 0 < t.1 ∧ r.1 < m then c ⟨t.1 - 1, by have := t.2; omega⟩ ⟨r.1, h.2⟩ else 0) -
    (if h : t.1 < j + 1 ∧ 0 < r.1 then c ⟨t.1, h.1⟩ ⟨r.1 - 1, by have := r.2; omega⟩ else 0))
  abel

/-- `δ` of `splitRel4Sub` typed directly on `rel4RSComplex` and `rel4UWComplex`. -/
abbrev splitRel4Delta (i j : ℕ) (s : ℤ) :
    (rel4RSComplex R i j).X s →ₗ[R] (rel4UWComplex R i j).X (s + 1) :=
  (splitRel4Sub R i j).δ s

/-- `hδ` of `splitRel4Sub` stated directly in terms of `rel4UWComplex` and `rel4RSComplex`. -/
lemma splitRel4Sub_hδ (i j : ℕ) (s : ℤ) (b : (rel4RSComplex R i j).X s) :
    (rel4UWComplex R i j).d (s + 1) (splitRel4Delta R i j s b) +
      splitRel4Delta R i j (s + 1) ((rel4RSComplex R i j).d s b) = 0 :=
  (splitRel4Sub R i j).hδ s b

/-- `δ` of `splitABSub` typed directly on `abMNVZComplex` and `abRel4Complex`. -/
abbrev splitABDelta (i j : ℕ) (s : ℤ) :
    (abMNVZComplex R i j).X s →ₗ[R] (abRel4Complex R i j).X (s + 1) :=
  (splitABSub R i j).δ s

/-- `hδ` of `splitABSub` stated directly in terms of `abRel4Complex` and `abMNVZComplex`. -/
lemma splitABSub_hδ (i j : ℕ) (s : ℤ) (b : (abMNVZComplex R i j).X s) :
    (abRel4Complex R i j).d (s + 1) (splitABDelta R i j s b) +
      splitABDelta R i j (s + 1) ((abMNVZComplex R i j).d s b) = 0 :=
  (splitABSub R i j).hδ s b

/-- `iso` of `splitRel4Sub` typed directly into `(rel4UWComplex).twist (rel4RSComplex)`. -/
def splitRel4Iso (i j : ℕ) :
    GradedIso (abRel4Complex R i j)
      ((rel4UWComplex R i j).twist (rel4RSComplex R i j) (splitRel4Delta R i j) (splitRel4Sub_hδ R i j)) :=
  (splitRel4Sub R i j).iso

/-- `iso` of `splitABSub` typed directly into `(abRel4Complex).twist (abMNVZComplex)`. -/
def splitABIso (i j : ℕ) :
    GradedIso (abComplex R i j)
      ((abRel4Complex R i j).twist (abMNVZComplex R i j) (splitABDelta R i j) (splitABSub_hδ R i j)) :=
  (splitABSub R i j).iso

/-- `abRel4SDR` for `i = 0`. -/
def abRel4SDR_zero (j : ℕ) :
    SDR (abRel4Complex R 0 j) (SDR.singleComplex (R := R) 2 (Fin (0 + j) → R)) :=
  let δm := (rel4UWSDR R 0 j).mergedTwist (rel4RSSDR R 0 j) (splitRel4Delta R 0 j)
  let hδm := (rel4UWSDR R 0 j).mergedTwist_anti (rel4RSSDR R 0 j) (splitRel4Delta R 0 j) (splitRel4Sub_hδ R 0 j)
  let sMerge := SDR.merge (rel4UWSDR R 0 j) (rel4RSSDR R 0 j)
    (splitRel4Delta R 0 j) (splitRel4Sub_hδ R 0 j)
  let sTwo := ((SDR.ofIso (splitRel4Iso R 0 j)).trans sMerge).trans
    (SDR.ofIso (twistSingleToTwoTermIso 2 δm hδm))
  let iso2 : GradedIso
      (SDR.twoTermComplex (R := R) 2 (twistSingleMap 2 δm))
      (SDR.twoTermComplex (R := R) 2 ((-1 : ℤˣ) • diagSurjOp R R 1 (j + 1))) :=
    twoTermComplexIso 2 (transposeFin R R (j + 1) 2)
      { toFun := fun g _ t ↦ g t
        invFun := fun g t ↦ g 0 t
        left_inv := fun _ ↦ rfl
        right_inv := fun g ↦ funext fun k ↦ by fin_cases k; rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      (fun c ↦ by
        funext k t; fin_cases k
        change twistSingleMap 2 ((rel4UWSDR R 0 j).mergedTwist (rel4RSSDR R 0 j) (splitRel4Sub R 0 j).δ) c t = _
        rw [rel4_connect_zero R j c]
        change -(diagSurjOp R R 1 (j + 1) _ 0 t) = ((-1 : ℤˣ) • diagSurjOp R R 1 (j + 1)) _ 0 t
        rw [LinearMap.smul_apply, Units.neg_smul, one_smul]; rfl)
  ((sTwo.trans (SDR.ofIso iso2)).trans
    (SDR.ofIso (twoTermSignIso 2 (diagSurjOp R R 1 (j + 1)) (-1)))).trans
    ((diagSurjSDR R R 2 1 (j + 1) (by omega)).trans
      (SDR.ofIso (singleComplexIso 2 (finFunCongr R R (by omega)))))

/-- `abRel4SDR` for `i = 1`. -/
def abRel4SDR_one (j : ℕ) :
    SDR (abRel4Complex R 1 j) (SDR.singleComplex (R := R) 2 (Fin (1 + j) → R)) :=
  let sMerge := SDR.mergeZeroLeft (rel4UWSDR R 1 j) (rel4RSSDR R 1 j)
    (splitRel4Delta R 1 j) (splitRel4Sub_hδ R 1 j)
  ((SDR.ofIso (splitRel4Iso R 1 j)).trans sMerge).trans
    (SDR.ofIso (singleComplexIso 2 (finFunCongr R R (by omega))))

/-- `abRel4SDR` for `i = m + 2`. -/
def abRel4SDR_succ2 (m j : ℕ) :
    SDR (abRel4Complex R (m + 2) j) (SDR.singleComplex (R := R) 2 (Fin (m + 2 + j) → R)) :=
  let δm := (rel4UWSDR R (m + 2) j).mergedTwist (rel4RSSDR R (m + 2) j) (splitRel4Delta R (m + 2) j)
  let hδm := (rel4UWSDR R (m + 2) j).mergedTwist_anti (rel4RSSDR R (m + 2) j) (splitRel4Delta R (m + 2) j) (splitRel4Sub_hδ R (m + 2) j)
  let sMerge := SDR.merge (rel4UWSDR R (m + 2) j) (rel4RSSDR R (m + 2) j)
    (splitRel4Delta R (m + 2) j) (splitRel4Sub_hδ R (m + 2) j)
  let sTwo := ((SDR.ofIso (splitRel4Iso R (m + 2) j)).trans sMerge).trans
    (SDR.ofIso (twistSingleToTwoTermIso 1 δm hδm))
  let iso2 : GradedIso
      (SDR.twoTermComplex (R := R) 1 (twistSingleMap 1 δm))
      (SDR.twoTermComplex (R := R) 1 ((-1 : ℤˣ) • diagInjOp R R (j + 1) m)) :=
    twoTermComplexIso 1 (LinearEquiv.refl R _) (LinearEquiv.refl R _) (fun c ↦ by
      change twistSingleMap 1 ((rel4UWSDR R (m + 2) j).mergedTwist (rel4RSSDR R (m + 2) j) (splitRel4Sub R (m + 2) j).δ) c =
        ((-1 : ℤˣ) • diagInjOp R R (j + 1) m) c
      rw [rel4_connect_succ2 R m j c, LinearMap.smul_apply, Units.neg_smul, one_smul])
  ((sTwo.trans (SDR.ofIso iso2)).trans
    (SDR.ofIso (twoTermSignIso 1 (diagInjOp R R (j + 1) m) (-1)))).trans
    ((diagInjSDR R R 1 (j + 1) m).trans
      (SDR.ofIso (singleComplexIso 2 (finFunCongr R R (by omega)))))

/-- SDR of `abRel4Complex R i j` onto `singleComplex 2 (Fin (i + j) → R)`. -/
def abRel4SDR (i j : ℕ) :
    SDR (abRel4Complex R i j) (SDR.singleComplex (R := R) 2 (Fin (i + j) → R)) :=
  match i with
  | 0 => abRel4SDR_zero R j
  | 1 => abRel4SDR_one R j
  | m + 2 => abRel4SDR_succ2 R m j

/-! ### Section 3: `ABMNVZ` SDR (`MN` and `VZ`) -/

/-- `abMNVZComplex.d` vanishes on `mn` and `vz` slots in every degree. -/
private lemma abMNVZ_d_zero_slots (i j : ℕ) (s : ℤ) (b : ABMNVZX R i j s) :
    (((abMNVZComplex R i j).d s b).1.1.1 = 0 ∧ ((abMNVZComplex R i j).d s b).1.2.1 = 0) ∧
    (((abMNVZComplex R i j).d s b).2.1.1 = 0 ∧ ((abMNVZComplex R i j).d s b).2.2.1 = 0) := by
  set x : LayerABX R i j s := (layerABSplitEquiv R i j s).symm (0, b)
  set f : P1Var0 R i j s := layerABToP1Var R i j s x
  have hV0 : ∀ (l : P1Label) (v : (graphRaw R i).Carrier),
      (graphRaw R j).labelEnd l (p1VVal f v) = p1VVal f ((graphRaw R i).labelEnd l v) :=
    fun _ _ ↦ by rw [p1VVal_layerABToP1Var]; simp
  have hzero : ∀ (l : P1Label0) (_ : p1LabelBoundary R (withPin := false) l.1 = 0),
      (p1VarToCoord R i j (s + 1) (p1VarD f)).2 l = 0 := fun l hl ↦ by
    have hd0 := p1AVal_d_eq_zero_of_v_and_bdry R f l (hV0 l.1) (fun v ↦ by rw [hl]; exact p1AVal_zero_path R f v)
    change Hom2.ofLM _ ((evalV R (graphRaw R j) l.1.src).comp
      ((p1AVal (p1VarD f) (pA R (withPin := false) l.1 l.2)).comp
        (singleV R (graphRaw R i) l.1.tgt))) = 0
    rw [hd0, LinearMap.zero_comp, LinearMap.comp_zero, Hom2.ofLM_zero]
  exact ⟨⟨hzero ⟨.mn 0, rfl⟩ rfl, hzero ⟨.mn 1, rfl⟩ rfl⟩,
    ⟨funext fun k ↦ hzero ⟨.vz 0 k, rfl⟩ rfl, funext fun k ↦ hzero ⟨.vz 1 k, rfl⟩ rfl⟩⟩

/-- Evaluate `abMNVZComplex.d` on `mnR w` for `i = 0` (`s = 1`, `f00`). -/
private lemma abMNVZ_d_mnR_zero (j : ℕ) (b : ABMNVZX R 0 j 1) (w : Fin 2) (k : Fin 2) :
    let comp := if w.1 = 0 then ((abMNVZComplex R 0 j).d 1 b).1.1.2 else ((abMNVZComplex R 0 j).d 1 b).1.2.2
    let src := if w.1 = 0 then b.1.1.1 else b.1.2.1
    ((comp k).f00 ⟨by norm_num⟩ (Pi.single 0 1)) 0 =
      -(leftSymPolyOp R R 1 1 (fun _ r ↦ (src.f00 ⟨by norm_num⟩ (Pi.single r 1)) 0) k 0) := by
  dsimp only
  set x : LayerABX R 0 j 1 := (layerABSplitEquiv R 0 j 1).symm (0, b)
  set f : P1Var0 R 0 j 1 := layerABToP1Var R 0 j 1 x
  have hV0 : ∀ (l : P1Label) (v : (graphRaw R 0).Carrier),
      (graphRaw R j).labelEnd l (p1VVal f v) = p1VVal f ((graphRaw R 0).labelEnd l v) :=
    fun _ _ ↦ by rw [p1VVal_layerABToP1Var]; simp
  have hact : ∀ isX : Bool,
      ((graphRaw R 0).labelEnd (.kron 0 isX) (singleV R (graphRaw R 0) 0 (Pi.single 0 1, 0))) 1 =
      (Pi.single (if isX then 0 else 1) 1, 0) := by
    intro isX
    rw [(graphRaw R 0).labelEnd_apply_self]
    change (if h0 : (0 : ℤ) = 0 then
        (graphAct00 R 0 (.kron 0 isX) rfl ((singleV R (graphRaw R 0) 0 (Pi.single 0 1, 0) 0).1),
         graphAct11 R 0 (.kron 0 isX) rfl ((singleV R (graphRaw R 0) 0 (Pi.single 0 1, 0) 0).2))
      else _) = _
    rw [dif_tAB rfl, singleV_apply_self]
    refine Prod.ext (funext fun u ↦ ?_) (funext fun u ↦ u.elim0)
    cases isX <;> fin_cases u <;> simp [graphAct00, polyMulX, polyMulY]
  have hstep : ∀ (isX : Bool),
      (((p1VarToCoord R 0 j (1 + 1) (p1VarD f)).2 ⟨.mnR w isX, rfl⟩).f00 ⟨by norm_num⟩ (Pi.single 0 1)) 0 =
      -((if w.1 = 0 then b.1.1.1 else b.1.2.1).f00 ⟨by norm_num⟩
        (Pi.single (if isX then 0 else 1) 1)) 0 := by
    intro isX
    rw [p1VarD_coord_f00_of_zeroV R f ⟨.mnR w isX, rfl⟩ (hV0 _) (by norm_num), gradedSign_one_val,
      neg_smul, one_smul]
    congr 1
    cases isX
    · dsimp only [p1LabelBoundary, yP]
      rw [p1AVal_mul_pA_of_right_act_zero R f _ ⟨.mn w, rfl⟩ rfl, P1ZeroDiffRaw.action_pA,
        p1AVal_layerABToP1Var_of_layer3 R x ⟨.mn w, rfl⟩ rfl, singleV_apply_self, hact false]
      have hxw : x ⟨⟨.mn w, rfl⟩, rfl⟩ = if w.1 = 0 then b.1.1.1 else b.1.2.1 := by fin_cases w <;> (dsimp; rfl)
      rw [hxw]
      dsimp only [Hom2.toLM, LinearMap.coe_mk, AddHom.coe_mk]
      rw [dif_tAB (by norm_num : (0 : ℤ) + (1 - 1) = 0)]
    · dsimp only [p1LabelBoundary, xP]
      rw [p1AVal_mul_pA_of_right_act_zero R f _ ⟨.mn w, rfl⟩ rfl, P1ZeroDiffRaw.action_pA,
        p1AVal_layerABToP1Var_of_layer3 R x ⟨.mn w, rfl⟩ rfl, singleV_apply_self, hact true]
      have hxw : x ⟨⟨.mn w, rfl⟩, rfl⟩ = if w.1 = 0 then b.1.1.1 else b.1.2.1 := by fin_cases w <;> (dsimp; rfl)
      rw [hxw]
      dsimp only [Hom2.toLM, LinearMap.coe_mk, AddHom.coe_mk]
      rw [dif_tAB (by norm_num : (0 : ℤ) + (1 - 1) = 0)]
  fin_cases w <;> fin_cases k
  · change (((p1VarToCoord R 0 j (1 + 1) (p1VarD f)).2 ⟨.mnR 0 false, rfl⟩).f00 ⟨by norm_num⟩ (Pi.single 0 1)) 0 = _
    simpa [Fin.val_mk, leftSymPolyOp] using hstep false
  · change (((p1VarToCoord R 0 j (1 + 1) (p1VarD f)).2 ⟨.mnR 0 true, rfl⟩).f00 ⟨by norm_num⟩ (Pi.single 0 1)) 0 = _
    simpa [Fin.val_mk, leftSymPolyOp] using hstep true
  · change (((p1VarToCoord R 0 j (1 + 1) (p1VarD f)).2 ⟨.mnR 1 false, rfl⟩).f00 ⟨by norm_num⟩ (Pi.single 0 1)) 0 = _
    simpa [Fin.val_mk, leftSymPolyOp] using hstep false
  · change (((p1VarToCoord R 0 j (1 + 1) (p1VarD f)).2 ⟨.mnR 1 true, rfl⟩).f00 ⟨by norm_num⟩ (Pi.single 0 1)) 0 = _
    simpa [Fin.val_mk, leftSymPolyOp] using hstep true

/-- Evaluate `abMNVZComplex.d` on `mnR w` for `i = m + 2` (`s = 0`, `f10`). -/
private lemma abMNVZ_d_mnR_succ2 (m j : ℕ) (b : ABMNVZX R (m + 2) j 0)
    (w : Fin 2) (k : Fin 2) (t : Fin (m + 1)) :
    let comp := if w.1 = 0 then ((abMNVZComplex R (m + 2) j).d 0 b).1.1.2 else ((abMNVZComplex R (m + 2) j).d 0 b).1.2.2
    let src := if w.1 = 0 then b.1.1.1 else b.1.2.1
    ((comp k).f10 ⟨by norm_num⟩ (Pi.single t 1)) 0 =
      -(leftSymDualOp R R 1 m (fun _ r ↦ (src.f10 ⟨by norm_num⟩ (Pi.single r 1)) 0) k t) := by
  dsimp only
  set x : LayerABX R (m + 2) j 0 := (layerABSplitEquiv R (m + 2) j 0).symm (0, b)
  set f : P1Var0 R (m + 2) j 0 := layerABToP1Var R (m + 2) j 0 x
  have hV0 : ∀ (l : P1Label) (v : (graphRaw R (m + 2)).Carrier),
      (graphRaw R j).labelEnd l (p1VVal f v) = p1VVal f ((graphRaw R (m + 2)).labelEnd l v) :=
    fun _ _ ↦ by rw [p1VVal_layerABToP1Var]; simp
  have hact : ∀ isX : Bool,
      ((graphRaw R (m + 2)).labelEnd (.kron 0 isX) (singleV R (graphRaw R (m + 2)) 0 (0, Pi.single t 1))) 1 =
      (0, if isX then dualMulX R m (Pi.single t 1) else dualMulY R m (Pi.single t 1)) := by
    intro isX
    rw [(graphRaw R (m + 2)).labelEnd_apply_self]
    change (if h0 : (0 : ℤ) = 0 then
        (graphAct00 R (m + 2) (.kron 0 isX) rfl ((singleV R (graphRaw R (m + 2)) 0 (0, Pi.single t 1) 0).1),
         graphAct11 R (m + 2) (.kron 0 isX) rfl ((singleV R (graphRaw R (m + 2)) 0 (0, Pi.single t 1) 0).2))
      else _) = _
    rw [dif_tAB rfl, singleV_apply_self]
    refine Prod.ext (map_zero _) ?_
    cases isX <;> rfl
  have hstep : ∀ isX : Bool,
      (((p1VarToCoord R (m + 2) j (0 + 1) (p1VarD f)).2 ⟨.mnR w isX, rfl⟩).f10 ⟨by norm_num⟩ (Pi.single t 1)) 0 =
      -((if w.1 = 0 then b.1.1.1 else b.1.2.1).f10 ⟨by norm_num⟩
        (if isX then dualMulX R m (Pi.single t 1) else dualMulY R m (Pi.single t 1))) 0 := by
    intro isX
    rw [p1VarD_coord_f10_of_zeroV R f ⟨.mnR w isX, rfl⟩ (hV0 _) (by norm_num), gradedSign_zero_val, one_smul]
    congr 1
    cases isX
    · dsimp only [p1LabelBoundary, yP]
      rw [p1AVal_mul_pA_of_right_act_zero R f _ ⟨.mn w, rfl⟩ rfl, P1ZeroDiffRaw.action_pA,
        p1AVal_layerABToP1Var_of_layer3 R x ⟨.mn w, rfl⟩ rfl, singleV_apply_self, hact false]
      have hxw : x ⟨⟨.mn w, rfl⟩, rfl⟩ = if w.1 = 0 then b.1.1.1 else b.1.2.1 := by fin_cases w <;> (dsimp; rfl)
      rw [hxw]
      dsimp only [Hom2.toLM, LinearMap.coe_mk, AddHom.coe_mk]
      rw [dif_fAB (by norm_num : ¬ ((0 : ℤ) + (0 - 1) = 0)),
        dif_fAB (by norm_num : ¬ ((0 : ℤ) + (0 - 1) = 1)),
        dif_tAB (by norm_num : (0 : ℤ) + (0 - 1) = -1)]
    · dsimp only [p1LabelBoundary, xP]
      rw [p1AVal_mul_pA_of_right_act_zero R f _ ⟨.mn w, rfl⟩ rfl, P1ZeroDiffRaw.action_pA,
        p1AVal_layerABToP1Var_of_layer3 R x ⟨.mn w, rfl⟩ rfl, singleV_apply_self, hact true]
      have hxw : x ⟨⟨.mn w, rfl⟩, rfl⟩ = if w.1 = 0 then b.1.1.1 else b.1.2.1 := by fin_cases w <;> (dsimp; rfl)
      rw [hxw]
      dsimp only [Hom2.toLM, LinearMap.coe_mk, AddHom.coe_mk]
      rw [dif_fAB (by norm_num : ¬ ((0 : ℤ) + (0 - 1) = 0)),
        dif_fAB (by norm_num : ¬ ((0 : ℤ) + (0 - 1) = 1)),
        dif_tAB (by norm_num : (0 : ℤ) + (0 - 1) = -1)]
  have hY : ∀ (g : (Fin m → R) →ₗ[R] (Fin 1 → R)),
      (g (dualMulY R m (Pi.single t 1))) 0 =
        leftSymDualOp R R 1 m (fun _ r ↦ (g (Pi.single r 1)) 0) 0 t := by
    intro g
    change finLinEquiv R (m + 1) (Fin 1 → R) (g.comp (dualMulY R m)) t 0 = _
    rw [finLinEquiv_comp_dualMulY]
    dsimp only [leftSymDualOp, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases ht : 0 < t.1 <;> simp [ht, finLinEquiv_apply]
  have hX : ∀ (g : (Fin m → R) →ₗ[R] (Fin 1 → R)),
      (g (dualMulX R m (Pi.single t 1))) 0 =
        leftSymDualOp R R 1 m (fun _ r ↦ (g (Pi.single r 1)) 0) 1 t := by
    intro g
    change finLinEquiv R (m + 1) (Fin 1 → R) (g.comp (dualMulX R m)) t 0 = _
    rw [finLinEquiv_comp_dualMulX]
    dsimp only [leftSymDualOp, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases ht : t.1 < m <;> simp [ht, finLinEquiv_apply]
  fin_cases w <;> fin_cases k
  · exact (hstep false).trans (congrArg Neg.neg (hY _))
  · exact (hstep true).trans (congrArg Neg.neg (hX _))
  · exact (hstep false).trans (congrArg Neg.neg (hY _))
  · exact (hstep true).trans (congrArg Neg.neg (hX _))

/-- Evaluate `abMNVZComplex.d` on `vzR w k` (`s = 1`, `f00`) for all `i, j`. -/
private lemma abMNVZ_d_vzR (i j : ℕ) (b : ABMNVZX R i j 1) (w : Fin 2) (k : Fin 3) (t : Fin (j + 4)) :
    let comp := if w.1 = 0 then ((abMNVZComplex R i j).d 1 b).2.1.2 else ((abMNVZComplex R i j).d 1 b).2.2.2
    let src := if w.1 = 0 then b.2.1.1 else b.2.2.1
    ((comp k).f00 ⟨by norm_num⟩ (Pi.single 0 1)) t =
      -(diagSurjOp R R 3 (j + 3) (fun k' t' ↦ (src k').f00 ⟨by norm_num⟩ (Pi.single 0 1) t') k t) := by
  dsimp only
  set x : LayerABX R i j 1 := (layerABSplitEquiv R i j 1).symm (0, b)
  set f : P1Var0 R i j 1 := layerABToP1Var R i j 1 x
  have hV0 : ∀ v, (graphRaw R j).labelEnd (.vzR w k) (p1VVal f v) =
      p1VVal f ((graphRaw R i).labelEnd (.vzR w k) v) := fun _ ↦ by rw [p1VVal_layerABToP1Var]; simp
  have hbody : (((p1VarToCoord R i j (1 + 1) (p1VarD f)).2 ⟨.vzR w k, rfl⟩).f00 ⟨by norm_num⟩ (Pi.single 0 1)) t =
      -(diagSurjOp R R 3 (j + 3)
        (fun k' t' ↦ ((if w.1 = 0 then b.2.1.1 else b.2.2.1) k').f00 ⟨by norm_num⟩ (Pi.single 0 1) t') k t) := by
    rw [p1VarD_coord_f00_of_zeroV R f ⟨.vzR w k, rfl⟩ hV0 (by norm_num), gradedSign_one_val,
      neg_smul, one_smul]
    congr 1
    have hbdry : p1LabelBoundary R (withPin := false) (.vzR w k) =
        pA R (withPin := false) (.vz w k.castSucc) rfl * yQ R -
        pA R (withPin := false) (.vz w k.succ) rfl * xQ R := by
      fin_cases k <;> rfl
    rw [hbdry, p1AVal_sub_path,
      p1AVal_mul_pA_of_left_act_zero R f ⟨.vz w k.castSucc, rfl⟩ rfl _,
      p1AVal_mul_pA_of_left_act_zero R f ⟨.vz w k.succ, rfl⟩ rfl _,
      P1ZeroDiffRaw.action_pA, P1ZeroDiffRaw.action_pA,
      p1AVal_layerABToP1Var_of_layer3 R x ⟨.vz w k.castSucc, rfl⟩ rfl,
      p1AVal_layerABToP1Var_of_layer3 R x ⟨.vz w k.succ, rfl⟩ rfl,
      singleV_apply_self]
    have hxw : ∀ k' : Fin 4, x ⟨⟨.vz w k', rfl⟩, rfl⟩ = (if w.1 = 0 then b.2.1.1 else b.2.2.1) k' := by
      intro k'; fin_cases w <;> (dsimp; rfl)
    rw [hxw k.castSucc, hxw k.succ]
    have hlm : ∀ k' : Fin 4, ((if w.1 = 0 then b.2.1.1 else b.2.2.1) k').toLM (Pi.single 0 1, 0) =
        (((if w.1 = 0 then b.2.1.1 else b.2.2.1) k').f00 ⟨by norm_num⟩ (Pi.single 0 1), 0) := by
      intro k'; dsimp only [Hom2.toLM, LinearMap.coe_mk, AddHom.coe_mk]
      rw [dif_tAB (by norm_num : (0 : ℤ) + (1 - 1) = 0)]
      exact Prod.ext rfl (funext fun u ↦ u.elim0)
    rw [hlm k.castSucc, hlm k.succ]
    change (((graphRaw R j).labelEnd (.kron 2 false) _ 7).1 -
      ((graphRaw R j).labelEnd (.kron 2 true) _ 7).1) t = _
    rw [Pi.sub_apply, labelEnd_kron2_singleV6 R j false, labelEnd_kron2_singleV6 R j true]
    rfl
  fin_cases w <;> exact hbody

/-- Single `VZ` coordinate equivalence with `twoTermComplex 1 ((-1) • diagSurjOp 3 (j + 3))`. -/
def vzSingleCoordEquiv (i j : ℕ) (s : ℤ) :
    VZSingleX R i j s ≃ₗ[R]
      (SDR.twoTermComplex (R := R) 1 ((-1 : ℤˣ) • diagSurjOp R R 3 (j + 3))).X s where
  toFun v :=
    (fun hs k t ↦ (v.1 k).f00 ⟨by have := hs.down; dsimp [P1Label.deg]; omega⟩ (Pi.single 0 1) t,
     fun hs k t ↦ (v.2 k).f00 ⟨by have := hs.down; dsimp [P1Label.deg]; omega⟩ (Pi.single 0 1) t)
  invFun p :=
    (fun k ↦
      { f00 := fun hd ↦ (finLinEquiv R 1 (Fin (j + 3) → R)).symm
          (fun _ t ↦ p.1 ⟨by have := hd.down; dsimp [P1Label.deg] at this; omega⟩ k t)
        f11 := fun _ ↦ 0, f01 := fun _ ↦ 0, f10 := fun _ ↦ 0 },
     fun k ↦
      { f00 := fun hd ↦ (finLinEquiv R 1 (Fin (j + 4) → R)).symm
          (fun _ t ↦ p.2 ⟨by have := hd.down; dsimp [P1Label.deg] at this; omega⟩ k t)
        f11 := fun _ ↦ 0, f01 := fun _ ↦ 0, f10 := fun _ ↦ 0 })
  left_inv v := by
    refine Prod.ext (funext fun k ↦ Hom2.ext ?_ ?_ ?_ ?_) (funext fun k ↦ Hom2.ext ?_ ?_ ?_ ?_)
    · funext hd; apply (finLinEquiv R 1 (Fin (j + 3) → R)).injective
      rw [(finLinEquiv R 1 (Fin (j + 3) → R)).apply_symm_apply]
      funext r t; fin_cases r; rfl
    · funext _; apply LinearMap.ext; intro _; funext t; exact t.elim0
    · funext _; apply LinearMap.ext; intro _; funext t; exact t.elim0
    · funext _; apply LinearMap.ext; intro u; have hu : u = 0 := funext fun r ↦ r.elim0; rw [hu]; simp
    · funext hd; apply (finLinEquiv R 1 (Fin (j + 4) → R)).injective
      rw [(finLinEquiv R 1 (Fin (j + 4) → R)).apply_symm_apply]
      funext r t; fin_cases r; rfl
    · funext _; apply LinearMap.ext; intro _; funext t; exact t.elim0
    · funext _; apply LinearMap.ext; intro _; funext t; exact t.elim0
    · funext _; apply LinearMap.ext; intro u; have hu : u = 0 := funext fun r ↦ r.elim0; rw [hu]; simp
  right_inv p := by
    refine Prod.ext (funext fun hs ↦ funext fun k ↦ funext fun t ↦ ?_)
      (funext fun hs ↦ funext fun k ↦ funext fun t ↦ ?_)
    · dsimp only
      rw [← finLinEquiv_apply, (finLinEquiv R 1 (Fin (j + 3) → R)).apply_symm_apply]
    · dsimp only
      rw [← finLinEquiv_apply, (finLinEquiv R 1 (Fin (j + 4) → R)).apply_symm_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Single `MN` coordinate equivalence with its `twoTermComplex`. -/
def mnTwoTerm (i : ℕ) : GradedComplex R :=
  match i with
  | 0 => SDR.twoTermComplex (R := R) 1 ((-1 : ℤˣ) • leftSymPolyOp R R 1 1)
  | 1 => SDR.twoTermComplex (R := R) 1 ((-1 : ℤˣ) • leftSymPolyOp R R 1 0)
  | m + 2 => SDR.twoTermComplex (R := R) 0 ((-1 : ℤˣ) • leftSymDualOp R R 1 m)

def mnSingleCoordEquiv (i j : ℕ) (s : ℤ) :
    MNSingleX R i j s ≃ₗ[R] (mnTwoTerm R i).X s :=
  match i with
  | 0 =>
    { toFun := fun a ↦
        (fun hs _ t ↦ a.1.f00 ⟨by have := hs.down; dsimp [P1Label.deg]; omega⟩ (Pi.single t 1) 0,
         fun hs k _ ↦ (a.2 k).f00 ⟨by have := hs.down; dsimp [P1Label.deg]; omega⟩ (Pi.single 0 1) 0)
      invFun := fun p ↦
        ({ f00 := fun hd ↦ (finLinEquiv R 2 (Fin 1 → R)).symm
             (fun t _ ↦ p.1 ⟨by have := hd.down; dsimp [P1Label.deg] at this; omega⟩ 0 t)
           f11 := fun _ ↦ 0, f01 := fun _ ↦ 0, f10 := fun _ ↦ 0 },
         fun k ↦
          { f00 := fun hd ↦ (finLinEquiv R 1 (Fin 1 → R)).symm
              (fun _ _ ↦ p.2 ⟨by have := hd.down; dsimp [P1Label.deg] at this; omega⟩ k 0)
            f11 := fun _ ↦ 0, f01 := fun _ ↦ 0, f10 := fun _ ↦ 0 })
      left_inv := fun a ↦ by
        refine Prod.ext (Hom2.ext ?_ ?_ ?_ ?_) (funext fun k ↦ Hom2.ext ?_ ?_ ?_ ?_)
        · funext hd; apply (finLinEquiv R 2 (Fin 1 → R)).injective
          rw [(finLinEquiv R 2 (Fin 1 → R)).apply_symm_apply]
          funext t r; fin_cases r; rfl
        · funext _; apply LinearMap.ext; intro _; funext r; exact r.elim0
        · funext _; apply LinearMap.ext; intro _; funext r; exact r.elim0
        · funext _; apply LinearMap.ext; intro u; have hu : u = 0 := funext fun r ↦ r.elim0; rw [hu]; simp
        · funext hd; apply (finLinEquiv R 1 (Fin 1 → R)).injective
          rw [(finLinEquiv R 1 (Fin 1 → R)).apply_symm_apply]
          funext t r; fin_cases t; fin_cases r; rfl
        · funext _; apply LinearMap.ext; intro _; funext r; exact r.elim0
        · funext _; apply LinearMap.ext; intro _; funext r; exact r.elim0
        · funext _; apply LinearMap.ext; intro u; have hu : u = 0 := funext fun r ↦ r.elim0; rw [hu]; simp
      right_inv := fun p ↦ by
        refine Prod.ext (funext fun hs ↦ funext fun r ↦ funext fun t ↦ ?_)
          (funext fun hs ↦ funext fun k ↦ funext fun t ↦ ?_)
        · fin_cases r; dsimp only [Fin.isValue]
          rw [← finLinEquiv_apply, (finLinEquiv R 2 (Fin 1 → R)).apply_symm_apply]; rfl
        · fin_cases t; dsimp only [Fin.isValue]
          rw [← finLinEquiv_apply, (finLinEquiv R 1 (Fin 1 → R)).apply_symm_apply]; rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  | 1 =>
    { toFun := fun a ↦
        (fun hs _ t ↦ a.1.f00 ⟨by have := hs.down; dsimp [P1Label.deg]; omega⟩ (Pi.single t 1) 0,
         fun _ _ t ↦ t.elim0)
      invFun := fun p ↦
        ({ f00 := fun hd ↦ (finLinEquiv R 1 (Fin 1 → R)).symm
             (fun t _ ↦ p.1 ⟨by have := hd.down; dsimp [P1Label.deg] at this; omega⟩ 0 t)
           f11 := fun _ ↦ 0, f01 := fun _ ↦ 0, f10 := fun _ ↦ 0 },
         fun _ ↦ 0)
      left_inv := fun a ↦ by
        refine Prod.ext (Hom2.ext ?_ ?_ ?_ ?_) (funext fun k ↦ Hom2.ext ?_ ?_ ?_ ?_)
        · funext hd; apply (finLinEquiv R 1 (Fin 1 → R)).injective
          rw [(finLinEquiv R 1 (Fin 1 → R)).apply_symm_apply]
          funext t r; fin_cases t; fin_cases r; rfl
        · funext _; apply LinearMap.ext; intro _; funext r; exact r.elim0
        · funext _; apply LinearMap.ext; intro _; funext r; exact r.elim0
        · funext _; apply LinearMap.ext; intro u; have hu : u = 0 := funext fun r ↦ r.elim0; rw [hu]; simp
        · funext _; apply LinearMap.ext; intro u; have hu : u = 0 := funext fun r ↦ r.elim0; rw [hu]; simp
        · funext _; apply LinearMap.ext; intro _; funext r; exact r.elim0
        · funext _; apply LinearMap.ext; intro _; funext r; exact r.elim0
        · funext _; apply LinearMap.ext; intro u; have hu : u = 0 := funext fun r ↦ r.elim0; rw [hu]; simp
      right_inv := fun p ↦ by
        refine Prod.ext (funext fun hs ↦ funext fun r ↦ funext fun t ↦ ?_)
          (funext fun _ ↦ funext fun _ ↦ funext fun t ↦ t.elim0)
        fin_cases r; fin_cases t; dsimp only [Fin.isValue]
        rw [← finLinEquiv_apply, (finLinEquiv R 1 (Fin 1 → R)).apply_symm_apply]; rfl
      map_add' := fun _ _ ↦ Prod.ext rfl (funext fun _ ↦ funext fun _ ↦ funext fun t ↦ t.elim0)
      map_smul' := fun _ _ ↦ Prod.ext rfl (funext fun _ ↦ funext fun _ ↦ funext fun t ↦ t.elim0) }
  | m + 2 =>
    { toFun := fun a ↦
        (fun hs _ t ↦ a.1.f10 ⟨by have := hs.down; dsimp [P1Label.deg]; omega⟩ (Pi.single t 1) 0,
         fun hs k t ↦ (a.2 k).f10 ⟨by have := hs.down; dsimp [P1Label.deg]; omega⟩ (Pi.single t 1) 0)
      invFun := fun p ↦
        ({ f00 := fun _ ↦ 0, f11 := fun _ ↦ 0, f01 := fun _ ↦ 0
           f10 := fun hd ↦ (finLinEquiv R m (Fin 1 → R)).symm
             (fun t _ ↦ p.1 ⟨by have := hd.down; dsimp [P1Label.deg] at this; omega⟩ 0 t) },
         fun k ↦
          { f00 := fun _ ↦ 0, f11 := fun _ ↦ 0, f01 := fun _ ↦ 0
            f10 := fun hd ↦ (finLinEquiv R (m + 1) (Fin 1 → R)).symm
              (fun t _ ↦ p.2 ⟨by have := hd.down; dsimp [P1Label.deg] at this; omega⟩ k t) })
      left_inv := fun a ↦ by
        refine Prod.ext (Hom2.ext ?_ ?_ ?_ ?_) (funext fun k ↦ Hom2.ext ?_ ?_ ?_ ?_)
        · funext _; apply LinearMap.ext; intro u; have hu : u = 0 := funext fun r ↦ r.elim0; rw [hu]; simp
        · funext _; apply LinearMap.ext; intro _; funext r; exact r.elim0
        · funext _; apply LinearMap.ext; intro _; funext r; exact r.elim0
        · funext hd; apply (finLinEquiv R m (Fin 1 → R)).injective
          rw [(finLinEquiv R m (Fin 1 → R)).apply_symm_apply]
          funext t r; fin_cases r; rfl
        · funext _; apply LinearMap.ext; intro u; have hu : u = 0 := funext fun r ↦ r.elim0; rw [hu]; simp
        · funext _; apply LinearMap.ext; intro _; funext r; exact r.elim0
        · funext _; apply LinearMap.ext; intro _; funext r; exact r.elim0
        · funext hd; apply (finLinEquiv R (m + 1) (Fin 1 → R)).injective
          rw [(finLinEquiv R (m + 1) (Fin 1 → R)).apply_symm_apply]
          funext t r; fin_cases r; rfl
      right_inv := fun p ↦ by
        refine Prod.ext (funext fun hs ↦ funext fun r ↦ funext fun t ↦ ?_)
          (funext fun hs ↦ funext fun k ↦ funext fun t ↦ ?_)
        · fin_cases r; dsimp only [Fin.isValue]
          rw [← finLinEquiv_apply, (finLinEquiv R m (Fin 1 → R)).apply_symm_apply]; rfl
        · dsimp only
          rw [← finLinEquiv_apply, (finLinEquiv R (m + 1) (Fin 1 → R)).apply_symm_apply]
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- SDR of `mnTwoTerm R i` onto `singleComplex 1 (Fin i → R)`. -/
def mnTwoTermSDR (i : ℕ) :
    SDR (mnTwoTerm R i) (SDR.singleComplex (R := R) 1 (Fin i → R)) :=
  match i with
  | 0 =>
    ((SDR.ofIso (twoTermSignIso 1 (leftSymPolyOp R R 1 1) (-1))).trans
      (leftSymPolySDR R R 1 1 1 (le_refl 1))).trans
      (SDR.ofIso (singleComplexIso 1 (finFunCongr R R (by omega))))
  | 1 =>
    ((SDR.ofIso (twoTermSignIso 1 (leftSymPolyOp R R 1 0) (-1))).trans
      (leftSymPolySDR R R 1 1 0 (by omega))).trans
      (SDR.ofIso (singleComplexIso 1 (finFunCongr R R (by omega))))
  | m + 2 =>
    ((SDR.ofIso (twoTermSignIso 0 (leftSymDualOp R R 1 m) (-1))).trans
      (leftSymDualSDR R R 0 1 m)).trans
      (SDR.ofIso (singleComplexIso 1 (finFunCongr R R (by omega))))

/-- SDR of `twoTermComplex 1 ((-1) • diagSurjOp 3 (j + 3))` onto `singleComplex 1 (Fin j → R)`. -/
def vzTwoTermSDR (j : ℕ) :
    SDR (SDR.twoTermComplex (R := R) 1 ((-1 : ℤˣ) • diagSurjOp R R 3 (j + 3)))
      (SDR.singleComplex (R := R) 1 (Fin j → R)) :=
  ((SDR.ofIso (twoTermSignIso 1 (diagSurjOp R R 3 (j + 3)) (-1))).trans
    (diagSurjSDR R R 1 3 (j + 3) (by omega))).trans
    (SDR.ofIso (singleComplexIso 1 (finFunCongr R R (by omega))))

/-- Graded isomorphism from `abMNVZComplex R i j` to its 4-fold `twoTermComplex` product. -/
def abMNVZIso (i j : ℕ) :
    GradedIso (abMNVZComplex R i j)
      (((mnTwoTerm R i).prod (mnTwoTerm R i)).prod
       ((SDR.twoTermComplex (R := R) 1 ((-1 : ℤˣ) • diagSurjOp R R 3 (j + 3))).prod
        (SDR.twoTermComplex (R := R) 1 ((-1 : ℤˣ) • diagSurjOp R R 3 (j + 3))))) where
  e s :=
    ((mnSingleCoordEquiv R i j s).prodCongr (mnSingleCoordEquiv R i j s)).prodCongr
    ((vzSingleCoordEquiv R i j s).prodCongr (vzSingleCoordEquiv R i j s))
  comm s b := by
    obtain ⟨⟨hmn0, hmn1⟩, ⟨hvz0, hvz1⟩⟩ := abMNVZ_d_zero_slots R i j s b
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · cases i with
      | zero =>
        refine Prod.ext
          (Prod.ext (funext fun hs ↦ funext fun r ↦ funext fun t ↦ ?_)
            (funext fun hs ↦ funext fun k ↦ funext fun t ↦ ?_))
          (Prod.ext (funext fun hs ↦ funext fun r ↦ funext fun t ↦ ?_)
            (funext fun hs ↦ funext fun k ↦ funext fun t ↦ ?_))
        · change (0 : R) = (((abMNVZComplex R 0 j).d s b).1.1.1.f00 _ (Pi.single t 1)) 0
          rw [hmn0]; rfl
        · have hs1 : s = 1 := by have := hs.down; omega
          subst hs1; fin_cases t
          change (((-1 : ℤˣ) • leftSymPolyOp R R 1 1) _) k 0 = _
          rw [LinearMap.smul_apply, Units.neg_smul, one_smul]
          exact (abMNVZ_d_mnR_zero R j b 0 k).symm
        · change (0 : R) = (((abMNVZComplex R 0 j).d s b).1.2.1.f00 _ (Pi.single t 1)) 0
          rw [hmn1]; rfl
        · have hs1 : s = 1 := by have := hs.down; omega
          subst hs1; fin_cases t
          change (((-1 : ℤˣ) • leftSymPolyOp R R 1 1) _) k 0 = _
          rw [LinearMap.smul_apply, Units.neg_smul, one_smul]
          exact (abMNVZ_d_mnR_zero R j b 1 k).symm
      | succ i' =>
        cases i' with
        | zero =>
          refine Prod.ext
            (Prod.ext (funext fun hs ↦ funext fun r ↦ funext fun t ↦ ?_)
              (funext fun _ ↦ funext fun _ ↦ funext fun t ↦ t.elim0))
            (Prod.ext (funext fun hs ↦ funext fun r ↦ funext fun t ↦ ?_)
              (funext fun _ ↦ funext fun _ ↦ funext fun t ↦ t.elim0))
          · change (0 : R) = (((abMNVZComplex R 1 j).d s b).1.1.1.f00 _ (Pi.single t 1)) 0
            rw [hmn0]; rfl
          · change (0 : R) = (((abMNVZComplex R 1 j).d s b).1.2.1.f00 _ (Pi.single t 1)) 0
            rw [hmn1]; rfl
        | succ m =>
          refine Prod.ext
            (Prod.ext (funext fun hs ↦ funext fun r ↦ funext fun t ↦ ?_)
              (funext fun hs ↦ funext fun k ↦ funext fun t ↦ ?_))
            (Prod.ext (funext fun hs ↦ funext fun r ↦ funext fun t ↦ ?_)
              (funext fun hs ↦ funext fun k ↦ funext fun t ↦ ?_))
          · change (0 : R) = (((abMNVZComplex R (m + 2) j).d s b).1.1.1.f10 _ (Pi.single t 1)) 0
            rw [hmn0]; rfl
          · have hs0 : s = 0 := by have := hs.down; omega
            subst hs0
            change (((-1 : ℤˣ) • leftSymDualOp R R 1 m) _) k t = _
            rw [LinearMap.smul_apply, Units.neg_smul, one_smul]
            exact (abMNVZ_d_mnR_succ2 R m j b 0 k t).symm
          · change (0 : R) = (((abMNVZComplex R (m + 2) j).d s b).1.2.1.f10 _ (Pi.single t 1)) 0
            rw [hmn1]; rfl
          · have hs0 : s = 0 := by have := hs.down; omega
            subst hs0
            change (((-1 : ℤˣ) • leftSymDualOp R R 1 m) _) k t = _
            rw [LinearMap.smul_apply, Units.neg_smul, one_smul]
            exact (abMNVZ_d_mnR_succ2 R m j b 1 k t).symm
    · refine Prod.ext (funext fun hs ↦ funext fun k ↦ funext fun t ↦ ?_)
        (funext fun hs ↦ funext fun k ↦ funext fun t ↦ ?_)
      · have h0 := congrFun hvz0 k
        change (0 : R) = ((((abMNVZComplex R i j).d s b).2.1.1 k).f00 _ (Pi.single 0 1)) t
        rw [h0]; rfl
      · have hs1 : s = 1 := by have := hs.down; omega
        subst hs1
        change (((-1 : ℤˣ) • diagSurjOp R R 3 (j + 3)) _) k t = _
        rw [LinearMap.smul_apply, Units.neg_smul, one_smul]
        exact (abMNVZ_d_vzR R i j b 0 k t).symm
    · refine Prod.ext (funext fun hs ↦ funext fun k ↦ funext fun t ↦ ?_)
        (funext fun hs ↦ funext fun k ↦ funext fun t ↦ ?_)
      · have h0 := congrFun hvz1 k
        change (0 : R) = ((((abMNVZComplex R i j).d s b).2.2.1 k).f00 _ (Pi.single 0 1)) t
        rw [h0]; rfl
      · have hs1 : s = 1 := by have := hs.down; omega
        subst hs1
        change (((-1 : ℤˣ) • diagSurjOp R R 3 (j + 3)) _) k t = _
        rw [LinearMap.smul_apply, Units.neg_smul, one_smul]
        exact (abMNVZ_d_vzR R i j b 1 k t).symm

/-- Reduced `MNVZ` tuple type `((M, N), (V, Z))`. -/
abbrev MNVZRed (i j : ℕ) : Type :=
  ((Fin i → R) × (Fin i → R)) × ((Fin j → R) × (Fin j → R))

/-- SDR of `abMNVZComplex R i j` onto `singleComplex 1 (MNVZRed R i j)`. -/
def abMNVZSDR (i j : ℕ) :
    SDR (abMNVZComplex R i j) (SDR.singleComplex (R := R) 1 (MNVZRed R i j)) :=
  let sMN := ((mnTwoTermSDR R i).prod (mnTwoTermSDR R i)).trans
    (SDR.ofIso (prodSingleIso 1))
  let sVZ := ((vzTwoTermSDR R j).prod (vzTwoTermSDR R j)).trans
    (SDR.ofIso (prodSingleIso 1))
  ((SDR.ofIso (abMNVZIso R i j)).trans (sMN.prod sVZ)).trans
    (SDR.ofIso (prodSingleIso 1))

/-! ### Section 4: `cutsOp`, `cutsSDR`, connecting map, and `abSDR` -/

/-- The cuts operator `(M, N, V, Z) ↦ (z^j M - N) + (V - z^i Z)` in degree `Fin (i + j)`. -/
def cutsOp (i j : ℕ) : MNVZRed R i j →ₗ[R] (Fin (i + j) → R) where
  toFun q d :=
    (if h : j ≤ d.1 then q.1.1 ⟨d.1 - j, by omega⟩ else 0) -
    (if h : d.1 < i then q.1.2 ⟨d.1, h⟩ else 0) +
    (if h : d.1 < j then q.2.1 ⟨d.1, h⟩ else 0) -
    (if h : i ≤ d.1 then q.2.2 ⟨d.1 - i, by omega⟩ else 0)
  map_add' u v := by
    funext d; dsimp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]
    split_ifs <;> abel
  map_smul' c u := by
    funext d; simp only [RingHom.id_apply, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    split_ifs <;> ring

/-- Kernel inclusion for `cutsOp`: `P ↦ ((P_{j+·}, P_{<i}), (P_{<j}, P_{i+·}))`. -/
def cutsIncl (i j : ℕ) : (Fin (i + j) → R) →ₗ[R] MNVZRed R i j where
  toFun P :=
    ((fun u ↦ P ⟨j + u.1, by omega⟩, fun u ↦ P ⟨u.1, by omega⟩),
     (fun v ↦ P ⟨v.1, by omega⟩, fun v ↦ P ⟨i + v.1, by omega⟩))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Kernel projection for `cutsOp`: `((M, N), (V, Z)) ↦ z^j M + V`. -/
def cutsProj (i j : ℕ) : MNVZRed R i j →ₗ[R] (Fin (i + j) → R) where
  toFun q d := if h : d.1 < j then q.2.1 ⟨d.1, h⟩ else q.1.1 ⟨d.1 - j, by omega⟩
  map_add' _ _ := by funext d; dsimp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]; split_ifs <;> rfl
  map_smul' _ _ := by funext d; dsimp only [RingHom.id_apply, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd]; split_ifs <;> rfl

/-- Right inverse for `cutsOp`: `D ↦ ((0, -D_{<i}), (0, -D_{i+·}))`. -/
def cutsSec (i j : ℕ) : (Fin (i + j) → R) →ₗ[R] MNVZRed R i j where
  toFun D :=
    ((0, fun u ↦ -(D ⟨u.1, by omega⟩)),
     (0, fun v ↦ -(D ⟨i + v.1, by omega⟩)))
  map_add' _ _ := by
    refine Prod.ext (Prod.ext (by simp) (funext fun u ↦ by simp [add_comm]))
      (Prod.ext (by simp) (funext fun v ↦ by simp [add_comm]))
  map_smul' _ _ := by
    refine Prod.ext (Prod.ext (by simp) (funext fun u ↦ by simp))
      (Prod.ext (by simp) (funext fun v ↦ by simp))

/-- Strong deformation retract of `twoTermComplex 1 (cutsOp R i j)` onto
`singleComplex 1 (Fin (i + j) → R)`. -/
def cutsSDR (i j : ℕ) :
    SDR (SDR.twoTermComplex (R := R) 1 (cutsOp R i j))
      (SDR.singleComplex (R := R) 1 (Fin (i + j) → R)) :=
  SDR.splitSurjSDR 1 (cutsOp R i j) (cutsSec R i j) (cutsIncl R i j) (cutsProj R i j)
    (fun y ↦ funext fun d ↦ by
      dsimp only [cutsOp, cutsSec, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
      by_cases hi : d.1 < i
      · have hi' : ¬ (i ≤ d.1) := by omega
        rw [dif_tAB hi, dif_fAB hi']; split_ifs <;> abel
      · have hi' : i ≤ d.1 := by omega
        rw [dif_fAB hi, dif_tAB hi']
        have heq : (⟨i + (d.1 - i), by omega⟩ : Fin (i + j)) = d := Fin.ext (by dsimp; omega)
        rw [heq]; split_ifs <;> abel)
    (fun k ↦ funext fun d ↦ by
      dsimp only [cutsProj, cutsIncl, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hj : d.1 < j
      · rw [dif_tAB hj]
      · rw [dif_fAB hj]; exact congrArg k (Fin.ext (by dsimp; omega)))
    (fun k ↦ funext fun d ↦ by
      dsimp only [cutsOp, cutsIncl, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
      by_cases hj : d.1 < j <;> by_cases hi : d.1 < i
      · have h1 : ¬ (j ≤ d.1) := by omega
        have h2 : ¬ (i ≤ d.1) := by omega
        rw [dif_fAB h1, dif_tAB hi, dif_tAB hj, dif_fAB h2]; abel
      · have h1 : ¬ (j ≤ d.1) := by omega
        have h2 : i ≤ d.1 := by omega
        rw [dif_fAB h1, dif_fAB hi, dif_tAB hj, dif_tAB h2]
        have heq : (⟨i + (d.1 - i), by omega⟩ : Fin (i + j)) = d := Fin.ext (by dsimp; omega)
        rw [heq]; abel
      · have h1 : j ≤ d.1 := by omega
        have h2 : ¬ (i ≤ d.1) := by omega
        rw [dif_tAB h1, dif_tAB hi, dif_fAB hj, dif_fAB h2]
        have heq : (⟨j + (d.1 - j), by omega⟩ : Fin (i + j)) = d := Fin.ext (by dsimp; omega)
        rw [heq]; abel
      · have h1 : j ≤ d.1 := by omega
        have h2 : i ≤ d.1 := by omega
        rw [dif_tAB h1, dif_fAB hi, dif_fAB hj, dif_tAB h2]
        have heq1 : (⟨j + (d.1 - j), by omega⟩ : Fin (i + j)) = d := Fin.ext (by dsimp; omega)
        have heq2 : (⟨i + (d.1 - i), by omega⟩ : Fin (i + j)) = d := Fin.ext (by dsimp; omega)
        rw [heq1, heq2]; abel)
    (fun x ↦ by
      refine Prod.ext (Prod.ext (funext fun u ↦ ?_) (funext fun u ↦ ?_))
        (Prod.ext (funext fun v ↦ ?_) (funext fun v ↦ ?_))
      · dsimp only [cutsIncl, cutsProj, cutsSec, LinearMap.coe_mk, AddHom.coe_mk,
          Pi.add_apply, Prod.fst_add, Prod.snd_add, Pi.zero_apply]
        rw [dif_fAB (show ¬ (j + u.1 < j) by omega), add_zero]
        exact congrArg x.1.1 (Fin.ext (by dsimp; omega))
      · dsimp only [cutsIncl, cutsProj, cutsSec, cutsOp, LinearMap.coe_mk, AddHom.coe_mk,
          Pi.add_apply, Prod.fst_add, Prod.snd_add]
        have hu1 : u.1 < i := u.2
        have hu2 : ¬ (i ≤ u.1) := by omega
        by_cases hj : u.1 < j
        · have hj' : ¬ (j ≤ u.1) := by omega
          rw [dif_tAB hj, dif_fAB hj', dif_tAB hu1, dif_tAB hj, dif_fAB hu2]; abel
        · have hj' : j ≤ u.1 := by omega
          rw [dif_fAB hj, dif_tAB hj', dif_tAB hu1, dif_fAB hj, dif_fAB hu2]; abel
      · dsimp only [cutsIncl, cutsProj, cutsSec, LinearMap.coe_mk, AddHom.coe_mk,
          Pi.add_apply, Prod.fst_add, Prod.snd_add, Pi.zero_apply]
        rw [dif_tAB v.2, add_zero]
      · dsimp only [cutsIncl, cutsProj, cutsSec, cutsOp, LinearMap.coe_mk, AddHom.coe_mk,
          Pi.add_apply, Prod.fst_add, Prod.snd_add]
        have hv1 : ¬ (i + v.1 < i) := by omega
        have hv2 : i ≤ i + v.1 := by omega
        have heq : (⟨i + v.1 - i, by omega⟩ : Fin j) = v := Fin.ext (by dsimp; omega)
        by_cases hj : i + v.1 < j
        · have hj' : ¬ (j ≤ i + v.1) := by omega
          rw [dif_tAB hj, dif_fAB hj', dif_fAB hv1, dif_tAB hj, dif_tAB hv2, heq]; abel
        · have hj' : j ≤ i + v.1 := by omega
          rw [dif_fAB hj, dif_tAB hj', dif_fAB hv1, dif_fAB hj, dif_tAB hv2, heq]; abel)

/-! #### Explicit characterization lemmas for `abMNVZSDR.i 1` -/

/-- `abMNVZSDR.i 1 q` evaluated on `vz` (`w : Fin 2`, `k : Fin 4`) for all `i, j`. -/
private lemma abMNVZSDR_i_vz (i j : ℕ) (q : MNVZRed R i j) (w : Fin 2) (k : Fin 4) (t : Fin (j + 3)) :
    let vzComp := if w.1 = 0 then ((abMNVZSDR R i j).i 1 (fun _ ↦ q)).2.1.1 else ((abMNVZSDR R i j).i 1 (fun _ ↦ q)).2.2.1
    let src := if w.1 = 0 then q.2.1 else q.2.2
    ((vzComp k).f00 ⟨by norm_num⟩ (Pi.single 0 1)) t =
      if h : k.1 ≤ t.1 ∧ t.1 < k.1 + j then src ⟨t.1 - k.1, by omega⟩ else 0 := by
  fin_cases w
  all_goals
    simp only [Fin.val_mk, ↓reduceIte, OfNat.one_ne_ofNat]
    rw [← finLinEquiv_apply]
    dsimp only [P1Label.tgt, P1Label.src, graphDim0]
    change finLinEquiv R 1 (Fin (j + 3) → R) ((finLinEquiv R 1 (Fin (j + 3) → R)).symm _) 0 t = _
    rw [(finLinEquiv R 1 (Fin (j + 3) → R)).apply_symm_apply]
    change diagSurjIncl R R 3 (j + 3) (finFunCongr R R (by omega) _) k t = _
    dsimp only [diagSurjIncl, finFunCongr, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases h : k.1 ≤ t.1 ∧ t.1 < k.1 + j
    · rw [dif_tAB (show k.1 ≤ t.1 ∧ t.1 < k.1 + (j + 3 - 3) by omega), dif_tAB h]; rfl
    · rw [dif_fAB (show ¬ (k.1 ≤ t.1 ∧ t.1 < k.1 + (j + 3 - 3)) by omega), dif_fAB h]

/-- `abMNVZSDR.i 1 q` vanishes on `vzR` (`w : Fin 2`, `k : Fin 3`) for all `i, j`. -/
private lemma abMNVZSDR_i_vzR (i j : ℕ) (q : MNVZRed R i j) (w : Fin 2) (k : Fin 3) :
    (if w.1 = 0 then ((abMNVZSDR R i j).i 1 (fun _ ↦ q)).2.1.2 else ((abMNVZSDR R i j).i 1 (fun _ ↦ q)).2.2.2) k = 0 := by
  fin_cases w
  all_goals
    apply Hom2.ext
    · funext hd; exfalso; have := hd.down; dsimp [P1Label.deg] at this; omega
    · funext _; apply LinearMap.ext; intro _; funext t; exact t.elim0
    · funext _; apply LinearMap.ext; intro _; funext t; exact t.elim0
    · funext _; apply LinearMap.ext; intro u; have hu : u = 0 := funext fun r ↦ r.elim0; rw [hu]; simp

/-- `abMNVZSDR.i 1 q` vanishes on `mn` for `i = 0`. -/
private lemma abMNVZSDR_i_mn_zero (j : ℕ) (q : MNVZRed R 0 j) (w : Fin 2) :
    (if w.1 = 0 then ((abMNVZSDR R 0 j).i 1 (fun _ ↦ q)).1.1.1 else ((abMNVZSDR R 0 j).i 1 (fun _ ↦ q)).1.2.1) = 0 := by
  fin_cases w
  all_goals
    simp only [Fin.val_mk, ↓reduceIte, OfNat.one_ne_ofNat]
    apply Hom2.ext
    · funext hd; apply (finLinEquiv R 2 (Fin 1 → R)).injective
      change finLinEquiv R 2 (Fin 1 → R) ((finLinEquiv R 2 (Fin 1 → R)).symm _) = finLinEquiv R 2 (Fin 1 → R) 0
      rw [(finLinEquiv R 2 (Fin 1 → R)).apply_symm_apply, map_zero]
      funext t r
      change diagSurjIncl R R 1 1 (finFunCongr R R (by omega) _) t 0 = 0
      dsimp only [diagSurjIncl, LinearMap.coe_mk, AddHom.coe_mk]
      rw [dif_fAB (by omega)]
    · funext _; apply LinearMap.ext; intro _; funext t; exact t.elim0
    · funext _; apply LinearMap.ext; intro _; funext t; exact t.elim0
    · funext _; apply LinearMap.ext; intro u; have hu : u = 0 := funext fun r ↦ r.elim0; rw [hu]; simp

/-- `abMNVZSDR.i 1 q` evaluated on `mn` for `i = 1`. -/
private lemma abMNVZSDR_i_mn_one (j : ℕ) (q : MNVZRed R 1 j) (w : Fin 2) :
    let comp := if w.1 = 0 then ((abMNVZSDR R 1 j).i 1 (fun _ ↦ q)).1.1.1 else ((abMNVZSDR R 1 j).i 1 (fun _ ↦ q)).1.2.1
    (comp.f00 ⟨by norm_num⟩ (Pi.single 0 1)) 0 = (if w.1 = 0 then q.1.1 0 else q.1.2 0) := by
  fin_cases w
  · simp only [↓reduceIte]
    rw [← finLinEquiv_apply]
    dsimp only [P1Label.tgt, P1Label.src, graphDim0]
    change finLinEquiv R 1 (Fin 1 → R) ((finLinEquiv R 1 (Fin 1 → R)).symm _) 0 0 = _
    rw [(finLinEquiv R 1 (Fin 1 → R)).apply_symm_apply]
    change diagSurjIncl R R 0 1 (fun k ↦ q.1.1 (k.cast (by omega))) 0 0 = q.1.1 0
    simp [diagSurjIncl]
  · simp only [Fin.val_mk, OfNat.one_ne_ofNat, ↓reduceIte]
    rw [← finLinEquiv_apply]
    dsimp only [P1Label.tgt, P1Label.src, graphDim0]
    change finLinEquiv R 1 (Fin 1 → R) ((finLinEquiv R 1 (Fin 1 → R)).symm _) 0 0 = _
    rw [(finLinEquiv R 1 (Fin 1 → R)).apply_symm_apply]
    change diagSurjIncl R R 0 1 (fun k ↦ q.1.2 (k.cast (by omega))) 0 0 = q.1.2 0
    simp [diagSurjIncl]

/-- `abMNVZSDR.i 1 q` vanishes on `mn` for `i = m + 2`. -/
private lemma abMNVZSDR_i_mn_succ2 (m j : ℕ) (q : MNVZRed R (m + 2) j) (w : Fin 2) :
    (if w.1 = 0 then ((abMNVZSDR R (m + 2) j).i 1 (fun _ ↦ q)).1.1.1 else ((abMNVZSDR R (m + 2) j).i 1 (fun _ ↦ q)).1.2.1) = 0 := by
  fin_cases w
  all_goals
    simp only [Fin.val_mk, ↓reduceIte, OfNat.one_ne_ofNat]
    apply Hom2.ext
    · funext _; apply LinearMap.ext; intro u; have hu : u = 0 := funext fun r ↦ r.elim0; rw [hu]; simp
    · funext _; apply LinearMap.ext; intro _; funext t; exact t.elim0
    · funext _; apply LinearMap.ext; intro _; funext t; exact t.elim0
    · funext hd; exfalso; have := hd.down; dsimp [P1Label.deg] at this; omega

/-- `abMNVZSDR.i 1 q` evaluated on `mnR` for `i = m + 2`. -/
private lemma abMNVZSDR_i_mnR_succ2 (m j : ℕ) (q : MNVZRed R (m + 2) j)
    (w : Fin 2) (k : Fin 2) (u : Fin (m + 1)) :
    let comp := if w.1 = 0 then ((abMNVZSDR R (m + 2) j).i 1 (fun _ ↦ q)).1.1.2 else ((abMNVZSDR R (m + 2) j).i 1 (fun _ ↦ q)).1.2.2
    let src := if w.1 = 0 then q.1.1 else q.1.2
    ((comp k).f10 ⟨by norm_num⟩ (Pi.single u 1)) 0 =
      if k.1 = 0 then src ⟨u.1, by omega⟩
      else if u.1 = m then -(src ⟨m + 1, by omega⟩) else 0 := by
  fin_cases w <;> fin_cases k
  · simp only [↓reduceIte]
    rw [← finLinEquiv_apply]
    dsimp only [P1Label.tgt, P1Label.src, graphDim1, graphDim0]
    change finLinEquiv R (m + 1) (Fin 1 → R) ((finLinEquiv R (m + 1) (Fin 1 → R)).symm _) u 0 = _
    rw [(finLinEquiv R (m + 1) (Fin 1 → R)).apply_symm_apply]
    change (((-1 : ℤˣ) • negateIdx0 R 1 (Fin (m + 1) → R)
      (diagInjIncl R R 1 m (fun k ↦ q.1.1 (k.cast (by omega))))) 0 u) = _
    simp only [Units.neg_smul, one_smul, Pi.neg_apply, negateIdx0, diagInjIncl,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Fin.val_zero, ↓reduceIte, neg_neg, true_or]
    exact congrArg q.1.1 (Fin.ext (by simp))
  · simp only [Fin.val_mk, OfNat.one_ne_ofNat, ↓reduceIte]
    rw [← finLinEquiv_apply]
    dsimp only [P1Label.tgt, P1Label.src, graphDim1, graphDim0]
    change finLinEquiv R (m + 1) (Fin 1 → R) ((finLinEquiv R (m + 1) (Fin 1 → R)).symm _) u 0 = _
    rw [(finLinEquiv R (m + 1) (Fin 1 → R)).apply_symm_apply]
    change (((-1 : ℤˣ) • negateIdx0 R 1 (Fin (m + 1) → R)
      (diagInjIncl R R 1 m (fun k ↦ q.1.1 (k.cast (by omega))))) 1 u) = _
    simp only [Units.neg_smul, one_smul, Pi.neg_apply, negateIdx0, diagInjIncl,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Fin.val_one, show (1 : ℕ) ≠ 0 by decide,
      ↓reduceIte, false_or]
    by_cases hu : u.1 = m
    · simp only [hu, ↓reduceIte]; congr 1; exact congrArg q.1.1 (Fin.ext (by simp; omega))
    · simp [hu]
  · simp only [Fin.val_mk, OfNat.one_ne_ofNat, ↓reduceIte]
    rw [← finLinEquiv_apply]
    dsimp only [P1Label.tgt, P1Label.src, graphDim1, graphDim0]
    change finLinEquiv R (m + 1) (Fin 1 → R) ((finLinEquiv R (m + 1) (Fin 1 → R)).symm _) u 0 = _
    rw [(finLinEquiv R (m + 1) (Fin 1 → R)).apply_symm_apply]
    change (((-1 : ℤˣ) • negateIdx0 R 1 (Fin (m + 1) → R)
      (diagInjIncl R R 1 m (fun k ↦ q.1.2 (k.cast (by omega))))) 0 u) = _
    simp only [Units.neg_smul, one_smul, Pi.neg_apply, negateIdx0, diagInjIncl,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Fin.val_zero, ↓reduceIte, neg_neg, true_or]
    exact congrArg q.1.2 (Fin.ext (by simp))
  · simp only [Fin.val_mk, OfNat.one_ne_ofNat, ↓reduceIte]
    rw [← finLinEquiv_apply]
    dsimp only [P1Label.tgt, P1Label.src, graphDim1, graphDim0]
    change finLinEquiv R (m + 1) (Fin 1 → R) ((finLinEquiv R (m + 1) (Fin 1 → R)).symm _) u 0 = _
    rw [(finLinEquiv R (m + 1) (Fin 1 → R)).apply_symm_apply]
    change (((-1 : ℤˣ) • negateIdx0 R 1 (Fin (m + 1) → R)
      (diagInjIncl R R 1 m (fun k ↦ q.1.2 (k.cast (by omega))))) 1 u) = _
    simp only [Units.neg_smul, one_smul, Pi.neg_apply, negateIdx0, diagInjIncl,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Fin.val_one, show (1 : ℕ) ≠ 0 by decide,
      ↓reduceIte, false_or]
    by_cases hu : u.1 = m
    · simp only [hu, ↓reduceIte]; congr 1; exact congrArg q.1.2 (Fin.ext (by simp; omega))
    · simp [hu]

/-! #### Connecting map `abConnectMap` between `H¹(ABMNVZ)` and `H²(ABRel4)` -/

/-- The connecting map `MNVZRed R i j →ₗ[R] (Fin (i + j) → R)` induced by `splitABSub`. -/
def abConnectMap (i j : ℕ) : MNVZRed R i j →ₗ[R] (Fin (i + j) → R) :=
  twistSingleMap 1 ((abRel4SDR R i j).mergedTwist (abMNVZSDR R i j) (splitABSub R i j).δ)

/-- Action of `pa0, pa1, pb0, pb1` on `singleV 1 (Pi.single 0 1, 0)` for `i = 0, 1`. -/
private lemma graphRaw_pa_pb_zero_one (i : ℕ) (hi : i = 0 ∨ i = 1) :
    let e0 : Fin (graphDim0 i 1) := ⟨0, by rcases hi with rfl | rfl <;> decide⟩
    (((graphRaw R i).action false (pa0 R * at_ R)).unop (singleV R (graphRaw R i) 1 (Pi.single e0 1, 0))) 5 = (Pi.single 0 1, 0) ∧
    (((graphRaw R i).action false (pa1 R * at_ R)).unop (singleV R (graphRaw R i) 1 (Pi.single e0 1, 0))) 5 = 0 ∧
    (((graphRaw R i).action false (pb0 R * at_ R)).unop (singleV R (graphRaw R i) 1 (Pi.single e0 1, 0))) 5 =
      (if i = 0 then (Pi.single 0 1, 0) else 0) ∧
    (((graphRaw R i).action false (pb1 R * at_ R)).unop (singleV R (graphRaw R i) 1 (Pi.single e0 1, 0))) 5 =
      (if i = 0 then 0 else (Pi.single 0 1, 0)) := by
  intro e0
  have hstep : ∀ (w : Fin 3) (k : Fin 3),
      (((graphRaw R i).action false (ah1 R * xR R * pA R (withPin := false) (.abv w k) rfl * at_ R)).unop
        (singleV R (graphRaw R i) 1 (Pi.single e0 1, 0))) 5 =
      (graphAct00 R i (.abv w k) rfl (graphAct00 R i (.kron 1 true) rfl
        (graphAct00 R i .h1 rfl (Pi.single e0 1))), 0) := by
    intro w k
    rw [P1ZeroDiffRaw.action_mul, P1ZeroDiffRaw.action_mul, P1ZeroDiffRaw.action_mul,
      LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      P1ZeroDiffRaw.action_pA, P1ZeroDiffRaw.action_pA, P1ZeroDiffRaw.action_pA, P1ZeroDiffRaw.action_pA]
    have h1 : ((graphRaw R i).labelEnd .h1 (singleV R (graphRaw R i) 1 (Pi.single e0 1, 0))) 2 =
        (graphAct00 R i .h1 rfl (Pi.single e0 1), 0) := by
      rw [(graphRaw R i).labelEnd_apply_self]
      change (if h0 : (0 : ℤ) = 0 then
          (graphAct00 R i .h1 rfl ((singleV R (graphRaw R i) 1 (Pi.single e0 1, 0) 1).1),
           graphAct11 R i .h1 rfl ((singleV R (graphRaw R i) 1 (Pi.single e0 1, 0) 1).2))
        else _) = _
      rw [dif_tAB rfl, singleV_apply_self]; exact Prod.ext rfl (map_zero _)
    have h2 : ((graphRaw R i).labelEnd (.kron 1 true)
        ((graphRaw R i).labelEnd .h1 (singleV R (graphRaw R i) 1 (Pi.single e0 1, 0)))) 3 =
        (graphAct00 R i (.kron 1 true) rfl (graphAct00 R i .h1 rfl (Pi.single e0 1)), 0) := by
      rw [(graphRaw R i).labelEnd_apply_self]
      change (if h0 : (0 : ℤ) = 0 then
          (graphAct00 R i (.kron 1 true) rfl (((graphRaw R i).labelEnd .h1 _ 2).1),
           graphAct11 R i (.kron 1 true) rfl (((graphRaw R i).labelEnd .h1 _ 2).2))
        else _) = _
      rw [dif_tAB rfl, h1]; exact Prod.ext rfl (map_zero _)
    have h3 : ((graphRaw R i).labelEnd (.abv w k)
        ((graphRaw R i).labelEnd (.kron 1 true)
          ((graphRaw R i).labelEnd .h1 (singleV R (graphRaw R i) 1 (Pi.single e0 1, 0))))) 4 =
        (graphAct00 R i (.abv w k) rfl (graphAct00 R i (.kron 1 true) rfl
          (graphAct00 R i .h1 rfl (Pi.single e0 1))), 0) := by
      rw [(graphRaw R i).labelEnd_apply_self]
      change (if h0 : (0 : ℤ) = 0 then
          (graphAct00 R i (.abv w k) rfl (((graphRaw R i).labelEnd (.kron 1 true) _ 3).1),
           graphAct11 R i (.abv w k) rfl (((graphRaw R i).labelEnd (.kron 1 true) _ 3).2))
        else _) = _
      rw [dif_tAB rfl, h2]; exact Prod.ext rfl (map_zero _)
    rw [(graphRaw R i).labelEnd_apply_self]
    change (if h0 : (0 : ℤ) = 0 then
        (graphAct00 R i .t rfl (((graphRaw R i).labelEnd (.abv w k) _ 4).1),
         graphAct11 R i .t rfl (((graphRaw R i).labelEnd (.abv w k) _ 4).2))
      else _) = _
    rw [dif_tAB rfl, h3]
    exact Prod.ext rfl (map_zero _)
  rcases hi with rfl | rfl
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [pa0, hstep 0 0]; refine Prod.ext (funext fun u ↦ ?_) rfl; fin_cases u; simp [graphAct00, mkLM, e0]
    · rw [pa1, hstep 0 1]; refine Prod.ext (funext fun u ↦ ?_) (funext fun u ↦ u.elim0); fin_cases u; simp [graphAct00, mkLM, e0, Pi.single_apply]
    · rw [pb0, hstep 1 0]; simp only [↓reduceIte]; refine Prod.ext (funext fun u ↦ ?_) rfl; fin_cases u; simp [graphAct00, mkLM, e0]
    · rw [pb1, hstep 1 1]; simp only [↓reduceIte]; refine Prod.ext (funext fun u ↦ ?_) (funext fun u ↦ u.elim0); fin_cases u; simp [graphAct00, mkLM, e0, Pi.single_apply]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [pa0, hstep 0 0]; refine Prod.ext (funext fun u ↦ ?_) rfl; fin_cases u; simp [graphAct00, mkLM, e0]
    · rw [pa1, hstep 0 1]; refine Prod.ext (funext fun u ↦ ?_) (funext fun u ↦ u.elim0); fin_cases u; simp [graphAct00, mkLM, e0]
    · rw [pb0, hstep 1 0]; simp only [Nat.one_ne_zero, ↓reduceIte]; refine Prod.ext (funext fun u ↦ ?_) (funext fun u ↦ u.elim0); fin_cases u; simp [graphAct00, mkLM, e0]
    · rw [pb1, hstep 1 1]; simp only [Nat.one_ne_zero, ↓reduceIte]; refine Prod.ext (funext fun u ↦ ?_) rfl; fin_cases u; simp [graphAct00, mkLM, e0]

/-- Action of `at_ * aq0 k` and `at_ * aq1 k` on `singleV 4 (v, 0)` in `L_j`. -/
private lemma graphRaw_at_aq_j (j : ℕ) (w : Fin 2) (k : Fin 3) (v : Fin 1 → R) (t : Fin (j + 3)) :
    (((graphRaw R j).action false (at_ R * pA R (withPin := false) (.q w k) rfl)).unop
      (singleV R (graphRaw R j) 4 (v, 0)) 6).1 t =
      if w.1 = 0 then (if t.1 = j + k.1 then -(v 0) else 0)
      else (if t.1 = k.1 then v 0 else 0) := by
  rw [P1ZeroDiffRaw.action_mul, LinearMap.comp_apply, P1ZeroDiffRaw.action_pA, P1ZeroDiffRaw.action_pA,
    (graphRaw R j).labelEnd_apply_self]
  have ht : ((graphRaw R j).labelEnd .t (singleV R (graphRaw R j) 4 (v, 0))) 5 = (v, 0) := by
    rw [(graphRaw R j).labelEnd_apply_self]
    change (if h0 : (0 : ℤ) = 0 then
        (graphAct00 R j .t rfl ((singleV R (graphRaw R j) 4 (v, 0) 4).1),
         graphAct11 R j .t rfl ((singleV R (graphRaw R j) 4 (v, 0) 4).2))
      else _) = _
    rw [dif_tAB rfl, singleV_apply_self]; exact Prod.ext rfl (map_zero _)
  change (if h0 : (0 : ℤ) = 0 then
      (graphAct00 R j (.q w k) rfl (((graphRaw R j).labelEnd .t _ 5).1),
       graphAct11 R j (.q w k) rfl (((graphRaw R j).labelEnd .t _ 5).2))
    else _).1 t = _
  rw [dif_tAB rfl, ht]
  fin_cases w <;> simp [graphAct00, mkLM]

/-- Evaluate `splitABSub.δ 1 b` on `rel4 0` for `i = 0` or `i = 1`, abstracted over `b`. -/
private lemma abConnect_zero_one_aux (i j : ℕ) (hi : i = 0 ∨ i = 1) (q : MNVZRed R i j)
    (b : ABMNVZX R i j 1)
    (hmn : ∀ w : Fin 2,
      ((if w.1 = 0 then b.1.1.1 else b.1.2.1).f00 ⟨by norm_num⟩
        (Pi.single (⟨0, by rcases hi with rfl | rfl <;> decide⟩ : Fin (graphDim0 i 1)) 1)) 0 =
        if h : 0 < i then (if w.1 = 0 then q.1.1 ⟨0, h⟩ else q.1.2 ⟨0, h⟩) else 0)
    (hvz : ∀ (w : Fin 2) (k : Fin 4) (t : Fin (j + 3)),
      (((if w.1 = 0 then b.2.1.1 else b.2.2.1) k).f00 ⟨by norm_num⟩ (Pi.single 0 1)) t =
        if h : k.1 ≤ t.1 ∧ t.1 < k.1 + j then (if w.1 = 0 then q.2.1 else q.2.2) ⟨t.1 - k.1, by omega⟩ else 0)
    (d : Fin (i + j)) :
    ((((splitABSub R i j).δ 1 b).2.1 0).f00 ⟨by norm_num⟩
      (Pi.single (⟨0, by rcases hi with rfl | rfl <;> decide⟩ : Fin (graphDim0 i 1)) 1))
      ⟨d.1, by simp only [graphDim0, P1Label.src]; have := d.2; rcases hi with rfl | rfl <;> omega⟩ =
      cutsOp R i j q d := by
  let e0 : Fin (graphDim0 i 1) := ⟨0, by rcases hi with rfl | rfl <;> decide⟩
  have hdlt : d.1 < j + 3 := by have := d.2; rcases hi with rfl | rfl <;> omega
  set x : LayerABX R i j 1 := (layerABSplitEquiv R i j 1).symm (0, b)
  set f : P1Var0 R i j 1 := layerABToP1Var R i j 1 x
  have hV0 : ∀ v, (graphRaw R j).labelEnd (.rel4 0) (p1VVal f v) =
      p1VVal f ((graphRaw R i).labelEnd (.rel4 0) v) := fun _ ↦ by rw [p1VVal_layerABToP1Var]; simp
  change (((p1VarToCoord R i j (1 + 1) (p1VarD f)).2 ⟨.rel4 0, rfl⟩).f00 ⟨by norm_num⟩ (Pi.single e0 1))
    ⟨d.1, hdlt⟩ = _
  rw [p1VarD_coord_f00_of_zeroV R f ⟨.rel4 0, rfl⟩ hV0 (by norm_num), gradedSign_one_val,
    neg_smul, one_smul]
  dsimp only [p1LabelBoundary, lhs4, aM, aN, aV, aZ]
  rw [p1AVal_add_path, p1AVal_sub_path, p1AVal_add_path, p1AVal_add_path, p1AVal_add_path]
  have hMN : ∀ (w : Fin 2),
      (p1AVal f (pA R (withPin := false) (.mn w) rfl * at_ R * pA R (withPin := false) (.q w 0) rfl)
        (singleV R (graphRaw R i) 1 (Pi.single e0 1, 0)) 6).1 ⟨d.1, hdlt⟩ =
      if w.1 = 0 then -(if h : j ≤ d.1 then q.1.1 ⟨d.1 - j, by omega⟩ else 0)
      else (if h : d.1 < i then q.1.2 ⟨d.1, h⟩ else 0) := by
    intro w
    rw [mul_assoc, p1AVal_mul_pA_of_left_act_zero R f ⟨.mn w, rfl⟩ rfl _,
      p1AVal_layerABToP1Var_of_layer3 R x ⟨.mn w, rfl⟩ rfl, singleV_apply_self]
    have hxw : x ⟨⟨.mn w, rfl⟩, rfl⟩ = if w.1 = 0 then b.1.1.1 else b.1.2.1 := by fin_cases w <;> (dsimp; rfl)
    rw [hxw]
    have hlm : (if w.1 = 0 then b.1.1.1 else b.1.2.1).toLM (Pi.single e0 1, 0) =
        ((if w.1 = 0 then b.1.1.1 else b.1.2.1).f00 ⟨by norm_num⟩ (Pi.single e0 1), 0) := by
      dsimp only [Hom2.toLM, LinearMap.coe_mk, AddHom.coe_mk]
      rw [dif_tAB (by norm_num : (0 : ℤ) + (1 - 1) = 0)]
      exact Prod.ext rfl (funext fun u ↦ u.elim0)
    rw [hlm, graphRaw_at_aq_j R j w 0 _ ⟨d.1, hdlt⟩, hmn w]
    rcases hi with rfl | rfl <;> fin_cases w
    · simp only [Fin.val_mk, ↓reduceIte, lt_self_iff_false, neg_zero]
      have hd : ¬ (j ≤ d.1) := by omega
      simp [hd]
    · simp only [Fin.val_mk, OfNat.one_ne_ofNat, ↓reduceIte, lt_self_iff_false]
      have hd : ¬ (d.1 < 0) := by omega
      simp [hd]
    · simp only [↓reduceIte, zero_lt_one, Fin.val_zero, add_zero]
      by_cases hj : j ≤ d.1
      · have hdj : d.1 = j := by omega
        simp only [hdj, ↓reduceIte, le_refl]
        congr 1; exact congrArg q.1.1 (Fin.ext (by simp))
      · have hdj : d.1 ≠ j := by omega
        simp [hdj, hj]
    · simp only [Fin.val_mk, OfNat.one_ne_ofNat, ↓reduceIte, zero_lt_one, Fin.val_zero]
      by_cases hd0 : d.1 < 1
      · have hd' : d.1 = 0 := by omega
        simp only [hd', ↓reduceIte, zero_lt_one]
        exact congrArg q.1.2 (Fin.ext (by simp))
      · have hd' : d.1 ≠ 0 := by omega
        simp [hd', hd0]
  obtain ⟨hpa0, hpa1, hpb0, hpb1⟩ := graphRaw_pa_pb_zero_one R i hi
  have hVZ : ∀ (u : pathAlgebra R (P1V false)) (w : Fin 2) (k : Fin 4),
      (p1AVal f (u * pA R (withPin := false) (.vz w k) rfl)
        (singleV R (graphRaw R i) 1 (Pi.single e0 1, 0)) 6).1 ⟨d.1, hdlt⟩ =
      (((if w.1 = 0 then b.2.1.1 else b.2.2.1) k).toLM
        (((graphRaw R i).action false u).unop (singleV R (graphRaw R i) 1 (Pi.single e0 1, 0)) 5)).1 ⟨d.1, hdlt⟩ := by
    intro u w k
    rw [p1AVal_mul_pA_of_right_act_zero R f u ⟨.vz w k, rfl⟩ rfl,
      p1AVal_layerABToP1Var_of_layer3 R x ⟨.vz w k, rfl⟩ rfl, singleV_apply_self]
    have hxw : x ⟨⟨.vz w k, rfl⟩, rfl⟩ = (if w.1 = 0 then b.2.1.1 else b.2.2.1) k := by fin_cases w <;> (dsimp; rfl)
    rw [hxw]
  have hlm_vz : ∀ (w : Fin 2) (k : Fin 4),
      (((if w.1 = 0 then b.2.1.1 else b.2.2.1) k).toLM (Pi.single 0 1, 0)).1 ⟨d.1, hdlt⟩ =
      if h : k.1 ≤ d.1 ∧ d.1 < k.1 + j then (if w.1 = 0 then q.2.1 else q.2.2) ⟨d.1 - k.1, by omega⟩ else 0 := by
    intro w k
    dsimp only [Hom2.toLM, LinearMap.coe_mk, AddHom.coe_mk]
    rw [dif_tAB (by norm_num : (0 : ℤ) + (1 - 1) = 0)]
    exact hvz w k ⟨d.1, hdlt⟩
  change -((((p1AVal f _ (singleV R (graphRaw R i) 1 (Pi.single e0 1, 0)) 6).1 ⟨d.1, hdlt⟩ +
      (p1AVal f _ (singleV R (graphRaw R i) 1 (Pi.single e0 1, 0)) 6).1 ⟨d.1, hdlt⟩) -
      ((p1AVal f _ (singleV R (graphRaw R i) 1 (Pi.single e0 1, 0)) 6).1 ⟨d.1, hdlt⟩ +
      (p1AVal f _ (singleV R (graphRaw R i) 1 (Pi.single e0 1, 0)) 6).1 ⟨d.1, hdlt⟩)) +
      ((p1AVal f _ (singleV R (graphRaw R i) 1 (Pi.single e0 1, 0)) 6).1 ⟨d.1, hdlt⟩ +
      (p1AVal f _ (singleV R (graphRaw R i) 1 (Pi.single e0 1, 0)) 6).1 ⟨d.1, hdlt⟩)) = _
  simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one]
  rw [hMN 0, hMN 1, hVZ _ 0 0, hVZ _ 0 1, hVZ _ 1 0, hVZ _ 1 1, hpa0, hpa1, hpb0, hpb1, hlm_vz 0 0]
  simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, OfNat.one_ne_ofNat, map_zero,
    Prod.fst_zero, Pi.zero_apply, add_zero]
  rcases hi with rfl | rfl
  · simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, map_zero, Prod.fst_zero, Pi.zero_apply,
      add_zero, zero_add]
    have h10 := hlm_vz 1 0
    simp only [Fin.val_zero, Fin.val_one, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at h10
    rw [h10]
    dsimp only [cutsOp, LinearMap.coe_mk, AddHom.coe_mk]
    have hj : d.1 < j := by omega
    have hnj : ¬ (j ≤ d.1) := by omega
    have h0 : ¬ (d.1 < 0) := by omega
    have h0' : 0 ≤ d.1 := Nat.zero_le _
    simp only [Fin.val_zero, Nat.zero_le, zero_add, true_and, hj, hnj, h0, ↓reduceIte,
      Nat.sub_zero, neg_zero, zero_add, add_zero, sub_zero]
    abel
  · simp only [Nat.one_ne_zero, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, map_zero, Prod.fst_zero,
      Pi.zero_apply, zero_add]
    have h11 := hlm_vz 1 1
    simp only [Fin.val_one, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at h11
    rw [h11]
    dsimp only [cutsOp, LinearMap.coe_mk, AddHom.coe_mk]
    have h1 : (1 ≤ d.1 ∧ d.1 < 1 + j) ↔ (1 ≤ d.1) := by omega
    simp only [Fin.val_zero, Fin.val_one, Nat.zero_le, zero_add, Nat.sub_zero, true_and, h1]
    by_cases h : 1 ≤ d.1
    · rw [dif_tAB h]; abel
    · rw [dif_fAB h]; abel

/-- For `i = 0`, `abConnectMap R 0 j = cutsOp R 0 j`. -/
private lemma abConnectMap_zero (j : ℕ) (q : MNVZRed R 0 j) :
    abConnectMap R 0 j q = cutsOp R 0 j q := by
  funext d
  have hmn : ∀ w : Fin 2,
      ((if w.1 = 0 then ((abMNVZSDR R 0 j).i 1 (fun _ ↦ q) : ABMNVZX R 0 j 1).1.1.1
        else ((abMNVZSDR R 0 j).i 1 (fun _ ↦ q) : ABMNVZX R 0 j 1).1.2.1).f00 ⟨by norm_num⟩ (Pi.single 0 1)) 0 =
      if h : 0 < 0 then (if w.1 = 0 then q.1.1 ⟨0, h⟩ else q.1.2 ⟨0, h⟩) else 0 := by
    intro w; rw [abMNVZSDR_i_mn_zero R j q w]; simp
  have hvz := abMNVZSDR_i_vz R 0 j q
  have hdlt : d.1 < graphDim0 j (P1Label.rel4 0).src := by simp only [graphDim0, P1Label.src]; omega
  change ((((splitABSub R 0 j).δ 1 ((abMNVZSDR R 0 j).i 1 (fun _ ↦ q) : ABMNVZX R 0 j 1)).2.1 0).f00
    ⟨by norm_num⟩ (Pi.single 0 1)) ⟨d.1, hdlt⟩ = cutsOp R 0 j q d
  exact abConnect_zero_one_aux R 0 j (Or.inl rfl) q _ hmn hvz d

/-- For `i = 1`, `abConnectMap R 1 j = cutsOp R 1 j`. -/
private lemma abConnectMap_one (j : ℕ) (q : MNVZRed R 1 j) :
    abConnectMap R 1 j q = cutsOp R 1 j q := by
  funext d
  have hmn : ∀ w : Fin 2,
      ((if w.1 = 0 then ((abMNVZSDR R 1 j).i 1 (fun _ ↦ q) : ABMNVZX R 1 j 1).1.1.1
        else ((abMNVZSDR R 1 j).i 1 (fun _ ↦ q) : ABMNVZX R 1 j 1).1.2.1).f00 ⟨by norm_num⟩ (Pi.single 0 1)) 0 =
      if h : 0 < 1 then (if w.1 = 0 then q.1.1 ⟨0, h⟩ else q.1.2 ⟨0, h⟩) else 0 := by
    intro w; rw [abMNVZSDR_i_mn_one R j q w]; simp
  have hvz := abMNVZSDR_i_vz R 1 j q
  have hdlt : d.1 < graphDim0 j (P1Label.rel4 0).src := by simp only [graphDim0, P1Label.src]; omega
  change ((((splitABSub R 1 j).δ 1 ((abMNVZSDR R 1 j).i 1 (fun _ ↦ q) : ABMNVZX R 1 j 1)).2.1 0).f00
    ⟨by norm_num⟩ (Pi.single 0 1)) ⟨d.1, hdlt⟩ = cutsOp R 1 j q d
  exact abConnect_zero_one_aux R 1 j (Or.inr rfl) q _ hmn hvz d

/-- Action of `spa0, spa1, spa2, spb0, spb1, spb2` on `singleV 0 (0, Pi.single u 1)` for `i = m + 2`. -/
private lemma graphRaw_spa_spb_succ2 (m : ℕ) (u : Fin (m + 1)) :
    (((graphRaw R (m + 2)).action false (spa0 R * at_ R)).unop (singleV R (graphRaw R (m + 2)) 0 (0, Pi.single u 1))) 5 =
      (if u.1 = 0 then (Pi.single 0 1, 0) else 0) ∧
    (((graphRaw R (m + 2)).action false (spa1 R * at_ R)).unop (singleV R (graphRaw R (m + 2)) 0 (0, Pi.single u 1))) 5 = 0 ∧
    (((graphRaw R (m + 2)).action false (spa2 R * at_ R)).unop (singleV R (graphRaw R (m + 2)) 0 (0, Pi.single u 1))) 5 = 0 ∧
    (((graphRaw R (m + 2)).action false (spb0 R * at_ R)).unop (singleV R (graphRaw R (m + 2)) 0 (0, Pi.single u 1))) 5 = 0 ∧
    (((graphRaw R (m + 2)).action false (spb1 R * at_ R)).unop (singleV R (graphRaw R (m + 2)) 0 (0, Pi.single u 1))) 5 = 0 ∧
    (((graphRaw R (m + 2)).action false (spb2 R * at_ R)).unop (singleV R (graphRaw R (m + 2)) 0 (0, Pi.single u 1))) 5 =
      (if u.1 = m then (-(Pi.single 0 1), 0) else 0) := by
  have hat : ∀ (z : (graphRaw R (m + 2)).Carrier),
      ((graphRaw R (m + 2)).labelEnd .t z) 5 = ((z 4).1, 0) := by
    intro z
    rw [(graphRaw R (m + 2)).labelEnd_apply_self]
    change (if h0 : (0 : ℤ) = 0 then (graphAct00 R (m + 2) .t rfl (z 4).1, graphAct11 R (m + 2) .t rfl (z 4).2) else _) = _
    rw [dif_tAB rfl]; exact Prod.ext rfl (funext fun r ↦ r.elim0)
  have h1 : ∀ (w : Fin 3) (k : Fin 3),
      (((graphRaw R (m + 2)).action false (ah0 R * pA R (withPin := false) (.abv w k) rfl)).unop
        (singleV R (graphRaw R (m + 2)) 0 (0, Pi.single u 1))) 4 =
      (graphAct00 R (m + 2) (.abv w k) rfl (graphAct10 R (m + 2) .h0 rfl (Pi.single u 1)), 0) := by
    intro w k
    rw [P1ZeroDiffRaw.action_mul, LinearMap.comp_apply, P1ZeroDiffRaw.action_pA, P1ZeroDiffRaw.action_pA]
    have hh0 : ((graphRaw R (m + 2)).labelEnd .h0 (singleV R (graphRaw R (m + 2)) 0 (0, Pi.single u 1))) 3 =
        (graphAct10 R (m + 2) .h0 rfl (Pi.single u 1), 0) := by
      rw [(graphRaw R (m + 2)).labelEnd_apply_self]
      change (if h0 : (-1 : ℤ) = 0 then _ else if h1 : (-1 : ℤ) = -1 then
          (graphAct10 R (m + 2) .h0 rfl ((singleV R (graphRaw R (m + 2)) 0 (0, Pi.single u 1) 0).2), 0) else 0) = _
      rw [dif_fAB (by norm_num), dif_tAB rfl, singleV_apply_self]
    rw [(graphRaw R (m + 2)).labelEnd_apply_self]
    change (if h0 : (0 : ℤ) = 0 then
        (graphAct00 R (m + 2) (.abv w k) rfl (((graphRaw R (m + 2)).labelEnd .h0 _ 3).1),
         graphAct11 R (m + 2) (.abv w k) rfl (((graphRaw R (m + 2)).labelEnd .h0 _ 3).2))
      else _) = _
    rw [dif_tAB rfl, hh0]; exact Prod.ext rfl (map_zero _)
  have h2 : ∀ (isX : Bool) (w : Fin 3) (k : Fin 4),
      (((graphRaw R (m + 2)).action false (pA R (withPin := false) (.kron 0 isX) rfl * ah1 R *
          pA R (withPin := false) (.abvR w k) rfl)).unop
        (singleV R (graphRaw R (m + 2)) 0 (0, Pi.single u 1))) 4 =
      (graphAct10 R (m + 2) (.abvR w k) rfl
        (graphAct11 R (m + 2) .h1 rfl
          (graphAct11 R (m + 2) (.kron 0 isX) rfl (Pi.single u 1))), 0) := by
    intro isX w k
    rw [P1ZeroDiffRaw.action_mul, P1ZeroDiffRaw.action_mul, LinearMap.comp_apply, LinearMap.comp_apply,
      P1ZeroDiffRaw.action_pA, P1ZeroDiffRaw.action_pA, P1ZeroDiffRaw.action_pA]
    have hk0 : ((graphRaw R (m + 2)).labelEnd (.kron 0 isX)
        (singleV R (graphRaw R (m + 2)) 0 (0, Pi.single u 1))) 1 =
        (0, graphAct11 R (m + 2) (.kron 0 isX) rfl (Pi.single u 1)) := by
      rw [(graphRaw R (m + 2)).labelEnd_apply_self]
      change (if h0 : (0 : ℤ) = 0 then
          (graphAct00 R (m + 2) (.kron 0 isX) rfl ((singleV R (graphRaw R (m + 2)) 0 (0, Pi.single u 1) 0).1),
           graphAct11 R (m + 2) (.kron 0 isX) rfl ((singleV R (graphRaw R (m + 2)) 0 (0, Pi.single u 1) 0).2))
        else _) = _
      rw [dif_tAB rfl, singleV_apply_self]; exact Prod.ext (map_zero _) rfl
    have hh1 : ((graphRaw R (m + 2)).labelEnd .h1
        ((graphRaw R (m + 2)).labelEnd (.kron 0 isX)
          (singleV R (graphRaw R (m + 2)) 0 (0, Pi.single u 1)))) 2 =
        (0, graphAct11 R (m + 2) .h1 rfl (graphAct11 R (m + 2) (.kron 0 isX) rfl (Pi.single u 1))) := by
      rw [(graphRaw R (m + 2)).labelEnd_apply_self]
      change (if h0 : (0 : ℤ) = 0 then
          (graphAct00 R (m + 2) .h1 rfl (((graphRaw R (m + 2)).labelEnd (.kron 0 isX) _ 1).1),
           graphAct11 R (m + 2) .h1 rfl (((graphRaw R (m + 2)).labelEnd (.kron 0 isX) _ 1).2))
        else _) = _
      rw [dif_tAB rfl, hk0]; exact Prod.ext (map_zero _) rfl
    rw [(graphRaw R (m + 2)).labelEnd_apply_self]
    change (if h0 : (-1 : ℤ) = 0 then _ else if h1 : (-1 : ℤ) = -1 then
        (graphAct10 R (m + 2) (.abvR w k) rfl (((graphRaw R (m + 2)).labelEnd .h1 _ 2).2), 0) else 0) = _
    rw [dif_fAB (by norm_num), dif_tAB rfl, hh1]
  have hmul_at : ∀ a : pathAlgebra R (P1V false),
      (((graphRaw R (m + 2)).action false (a * at_ R)).unop
        (singleV R (graphRaw R (m + 2)) 0 (0, Pi.single u 1))) 5 =
      (((((graphRaw R (m + 2)).action false a).unop
        (singleV R (graphRaw R (m + 2)) 0 (0, Pi.single u 1))) 4).1, 0) := by
    intro a; rw [P1ZeroDiffRaw.action_mul, LinearMap.comp_apply, P1ZeroDiffRaw.action_pA, hat]
  simp only [hmul_at, spa0, spa1, spa2, spb0, spb1, spb2, map_add, map_neg,
    MulOpposite.unop_add, MulOpposite.unop_neg, LinearMap.add_apply, LinearMap.neg_apply,
    Pi.add_apply, Pi.neg_apply, Prod.fst_add, Prod.fst_neg]
  rw [h1 0 0, h1 0 1, h1 0 2, h1 1 0, h1 1 1, h1 1 2,
    h2 true 0 0, h2 true 0 1, h2 true 0 2, h2 false 0 3,
    h2 true 1 0, h2 true 1 1, h2 true 1 2, h2 false 1 3]
  cases m with
  | zero =>
    fin_cases u
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      simp only [Fin.val_zero, ↓reduceIte]
      refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0)
      fin_cases r; simp [graphAct00, graphAct10, graphAct11, mkLM]
  | succ k =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · by_cases hu : u.1 = 0
      · have hu0 : (0 : Fin (k + 2)) = u := Fin.ext hu.symm
        simp only [hu, ↓reduceIte]
        refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0)
        fin_cases r; simp [graphAct00, graphAct10, graphAct11, dualMulX, mkLM, Pi.single_apply, hu0]
      · have hne0 : (0 : Fin (k + 2)) ≠ u := fun h ↦ hu (congrArg Fin.val h).symm
        simp only [hu, ↓reduceIte]
        refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0)
        fin_cases r; simp [graphAct00, graphAct10, graphAct11, dualMulX, mkLM, Pi.single_apply, hne0]
    · refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0)
      fin_cases r; simp [graphAct00, graphAct10, graphAct11, mkLM]
    · refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0)
      fin_cases r; simp [graphAct00, graphAct10, graphAct11, mkLM]
    · refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0)
      fin_cases r; simp [graphAct00, graphAct10, graphAct11, mkLM]
    · refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0)
      fin_cases r; simp [graphAct00, graphAct10, graphAct11, mkLM]
    · by_cases hu : u.1 = k + 1
      · have heq : (⟨k + 1, by omega⟩ : Fin (k + 2)) = u := Fin.ext hu.symm
        simp only [hu, ↓reduceIte]
        refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0)
        fin_cases r; simp [graphAct00, graphAct10, graphAct11, dualMulY, mkLM, Pi.single_apply, heq]
      · have hne : (⟨k + 1, by omega⟩ : Fin (k + 2)) ≠ u := fun h ↦ hu (congrArg Fin.val h).symm
        simp only [hu, ↓reduceIte]
        refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0)
        fin_cases r; simp [graphAct00, graphAct10, graphAct11, dualMulY, mkLM, Pi.single_apply, hne]

/-- Helper: `rel4UWSDR.p (1 + 1)` for `i = m + 2`. -/
private lemma rel4UWSDR_p_succ2 (m j : ℕ) (u : (rel4UWComplex R (m + 2) j).X (1 + 1))
    (t : Fin (j + 2)) (r : Fin (m + 1)) :
    (rel4UWSDR R (m + 2) j).p (1 + 1) u ⟨rfl⟩ t r =
      (u.1 0).f10 ⟨by norm_num⟩ (Pi.single r 1) ⟨t.1, by simp only [graphDim0]; omega⟩ := by
  rfl

/-- Helper: `(splitRel4Iso R i j).e s (a, 0) = (a, 0)` typed in the twist complex. -/
private lemma splitRel4Iso_e_zero (i j : ℕ) (s : ℤ) (a : (rel4UWComplex R i j).X s) :
    (splitRel4Iso R i j).e s (a, (0 : (rel4RSComplex R i j).X s)) =
      ((a, (0 : (rel4RSComplex R i j).X s)) : ((rel4UWComplex R i j).twist (rel4RSComplex R i j)
        (splitRel4Delta R i j) (splitRel4Sub_hδ R i j)).X s) := rfl

/-- Generic helper: `(SA0.merge SB0 δ hδ).p s (a, 0)` has first component `SA0.p s a` without unfolding `normalize`. -/
private lemma sdr_merge_p_fst_of_zero {A H_A B H_B : GradedComplex R}
    (SA0 : SDR A H_A) (SB0 : SDR B H_B)
    (δ : ∀ s, B.X s →ₗ[R] A.X (s + 1))
    (hδ : ∀ s b, A.d (s + 1) (δ s b) + δ (s + 1) (B.d s b) = 0)
    (s : ℤ) (a : A.X s) :
    ((SA0.merge SB0 δ hδ).p s (a, 0)).1 = SA0.p s a := by
  change SA0.normalize.1.p s a -
    H_A.cast _ (SA0.normalize.1.p _ (δ (s - 1) (SB0.normalize.1.h s 0))) = SA0.p s a
  rw [map_zero, map_zero, map_zero, map_zero, sub_zero, SA0.normalize.2.2.1]

/-- Explicit evaluation of `abRel4SDR.p (1 + 1)` when `rel4S = 0`, for `i = m + 2`. -/
private lemma abRel4SDR_p_succ2_of_rs_zero (m j : ℕ) (u : Rel4UWX R (m + 2) j (1 + 1)) (d : Fin (m + 2 + j)) :
    (abRel4SDR R (m + 2) j).p (1 + 1) (u, (0 : Rel4RSX R (m + 2) j (1 + 1))) ⟨rfl⟩ d =
      -(diagInjProj R R (j + 1) m
        (fun t r ↦ (u.1 0).f10 ⟨by norm_num⟩ (Pi.single r 1) ⟨t.1, by simp only [graphDim0]; omega⟩)
        (d.cast (by omega))) := by
  let a : (rel4UWComplex R (m + 2) j).X (1 + 1) := u
  have hmerge := sdr_merge_p_fst_of_zero R (rel4UWSDR R (m + 2) j) (rel4RSSDR R (m + 2) j)
    (splitRel4Delta R (m + 2) j) (splitRel4Sub_hδ R (m + 2) j) (1 + 1) a
  have hp : (abRel4SDR R (m + 2) j).p (1 + 1) (u, (0 : Rel4RSX R (m + 2) j (1 + 1))) ⟨rfl⟩ d =
      diagInjProj R R (j + 1) m
        ((-1 : ℤˣ) • ((((rel4UWSDR R (m + 2) j).merge (rel4RSSDR R (m + 2) j)
          (splitRel4Delta R (m + 2) j) (splitRel4Sub_hδ R (m + 2) j)).p (1 + 1)
            ((splitRel4Iso R (m + 2) j).e (1 + 1) (a, (0 : (rel4RSComplex R (m + 2) j).X (1 + 1))))).1 ⟨rfl⟩))
        (d.cast (by omega)) := rfl
  rw [hp, splitRel4Iso_e_zero, hmerge, Units.neg_smul, one_smul, map_neg, Pi.neg_apply]
  congr 1

/-- For `i = m + 2`, `splitABSub.δ 1 b` has zero `rel4S` component whenever `mn = 0` and `vzR = 0`. -/
private lemma splitABSub_delta_rel4S_zero_succ2 (m j : ℕ) (b : ABMNVZX R (m + 2) j 1)
    (hmn0 : b.1.1.1 = 0) (hmn1 : b.1.2.1 = 0)
    (hvzR0 : ∀ k, b.2.1.2 k = 0) (hvzR1 : ∀ k, b.2.2.2 k = 0) :
    ((splitABSub R (m + 2) j).δ 1 b).2 = 0 := by
  set x : LayerABX R (m + 2) j 1 := (layerABSplitEquiv R (m + 2) j 1).symm (0, b)
  set f : P1Var0 R (m + 2) j 1 := layerABToP1Var R (m + 2) j 1 x
  have hV0 : ∀ (l : P1Label) (v : (graphRaw R (m + 2)).Carrier),
      (graphRaw R j).labelEnd l (p1VVal f v) = p1VVal f ((graphRaw R (m + 2)).labelEnd l v) :=
    fun _ _ ↦ by rw [p1VVal_layerABToP1Var]; simp
  have h0_mn : ∀ (w : Fin 2) (v : (graphRaw R (m + 2)).Carrier),
      p1AVal f (pA R (withPin := false) (.mn w) rfl) v = 0 := fun w v ↦ by
    rw [p1AVal_layerABToP1Var_of_layer3 R x ⟨.mn w, rfl⟩ rfl v]
    have hx0 : x ⟨⟨.mn w, rfl⟩, rfl⟩ = 0 := by fin_cases w; exact hmn0; exact hmn1
    rw [hx0, Hom2.toLM_zero, LinearMap.zero_apply, map_zero]
  have h0_vzR : ∀ (w : Fin 2) (k : Fin 3) (v : (graphRaw R (m + 2)).Carrier),
      p1AVal f (pA R (withPin := false) (.vzR w k) rfl) v = 0 := fun w k v ↦ by
    rw [p1AVal_layerABToP1Var_of_layer3 R x ⟨.vzR w k, rfl⟩ rfl v]
    have hx0 : x ⟨⟨.vzR w k, rfl⟩, rfl⟩ = 0 := by fin_cases w; exact hvzR0 k; exact hvzR1 k
    rw [hx0, Hom2.toLM_zero, LinearMap.zero_apply, map_zero]
  have h0_rel4 : ∀ (k : Fin 3) (v : (graphRaw R (m + 2)).Carrier),
      p1AVal f (pA R (withPin := false) (.rel4 k) rfl) v = 0 := fun k v ↦ by
    rw [p1AVal_layerABToP1Var_of_layer3 R x ⟨.rel4 k, rfl⟩ rfl v]
    have hx0 : x ⟨⟨.rel4 k, rfl⟩, rfl⟩ = 0 := rfl
    rw [hx0, Hom2.toLM_zero, LinearMap.zero_apply, map_zero]
  have hL0 : ∀ (l : P1Label) (hl0 : l.isPin = false) (hz : l.isZeroOnGraph = true)
      (hfl : ∀ v, p1AVal f (pA R (withPin := false) l hl0) v = 0) (c : pathAlgebra R (P1V false)),
      ∀ v, p1AVal f (pA R (withPin := false) l hl0 * c) v = 0 :=
    fun l hl0 hz hfl c ↦ p1AVal_mul_zero_of_left R f c hfl (action_unop_pA_eq_zero R (m + 2) l hl0 hz)
  have hR0 : ∀ (a : pathAlgebra R (P1V false)) (w : Fin 2) (k : Fin 3),
      ∀ v, p1AVal f (a * pA R (withPin := false) (.vzR w k) rfl) v = 0 := fun a w k ↦
    p1AVal_mul_zero_of_right R f a (h0_vzR w k) (action_unop_pA_eq_zero R j (.vzR w k) rfl rfl)
  refine Prod.ext (funext fun k ↦ Hom2.ext ?_ ?_ ?_ ?_) (funext fun k ↦ ?_)
  · funext _; apply LinearMap.ext; intro u; have hu : u = 0 := funext fun r ↦ r.elim0; rw [hu]; simp
  · funext _; apply LinearMap.ext; intro _; funext t; exact t.elim0
  · funext _; apply LinearMap.ext; intro _; funext t; exact t.elim0
  · funext hd; exfalso; have := hd.down; dsimp [P1Label.deg] at this; omega
  · have hd0 := p1AVal_d_eq_zero_of_v_and_bdry R f ⟨.rel4S k, rfl⟩ (hV0 _) (by
      dsimp only [p1LabelBoundary, corrS4, ar4, aM, aN, aVR, aZR]
      have hmn_act : ∀ (w : Fin 2) (b1 b2 : pathAlgebra R (P1V false)),
          ∀ v, p1AVal f (pA R (withPin := false) (.mn w) rfl * b1 * b2) v = 0 := fun w b1 b2 ↦ by
        rw [mul_assoc]; exact hL0 (.mn w) rfl rfl (h0_mn w) _
      exact p1AVal_sub_zero R f
        (p1AVal_sub_zero R f (hL0 (.rel4 k.castSucc) rfl rfl (h0_rel4 k.castSucc) _)
          (hL0 (.rel4 k.succ) rfl rfl (h0_rel4 k.succ) _))
        (p1AVal_add_zero R f
          (p1AVal_sub_zero R f
            (p1AVal_add_zero R f (hmn_act 0 _ _) (hmn_act 1 _ _))
            (p1AVal_add_zero R f (hR0 _ 0 k.castSucc) (hR0 _ 0 k.succ)))
          (p1AVal_add_zero R f (hR0 _ 1 k.castSucc) (hR0 _ 1 k.succ))))
    change Hom2.ofLM _ ((evalV R (graphRaw R j) 7).comp
      ((p1AVal (p1VarD f) (pA R (withPin := false) (.rel4S k) rfl)).comp
        (singleV R (graphRaw R (m + 2)) 1))) = 0
    rw [hd0, LinearMap.zero_comp, LinearMap.comp_zero, Hom2.ofLM_zero]

/-- Evaluate `(((splitABSub R (m + 2) j).δ 1 b).1.1 0).f10` on `(t, u)` for `i = m + 2`. -/
private lemma splitABSub_delta_rel4U0_succ2 (m j : ℕ) (q : MNVZRed R (m + 2) j)
    (b : ABMNVZX R (m + 2) j 1)
    (hmnR : ∀ (w : Fin 2) (k : Fin 2) (u : Fin (m + 1)),
      (((if w.1 = 0 then b.1.1.2 else b.1.2.2) k).f10 ⟨by norm_num⟩ (Pi.single u 1)) 0 =
        if k.1 = 0 then (if w.1 = 0 then q.1.1 else q.1.2) ⟨u.1, by omega⟩
        else if u.1 = m then -((if w.1 = 0 then q.1.1 else q.1.2) ⟨m + 1, by omega⟩) else 0)
    (hvz : ∀ (w : Fin 2) (k : Fin 4) (t : Fin (j + 3)),
      (((if w.1 = 0 then b.2.1.1 else b.2.2.1) k).f00 ⟨by norm_num⟩ (Pi.single 0 1)) t =
        if h : k.1 ≤ t.1 ∧ t.1 < k.1 + j then (if w.1 = 0 then q.2.1 else q.2.2) ⟨t.1 - k.1, by omega⟩ else 0)
    (t : Fin (j + 2)) (u : Fin (m + 1)) :
    ((((splitABSub R (m + 2) j).δ 1 b).1.1 0).f10 ⟨by norm_num⟩ (Pi.single u 1))
      ⟨t.1, by simp only [graphDim0, P1Label.src]; omega⟩ =
      ((if t.1 = j then q.1.1 ⟨u.1, by omega⟩ else 0) +
       (if t.1 = j + 1 ∧ u.1 = m then q.1.1 ⟨m + 1, by omega⟩ else 0)) -
      ((if t.1 = 0 then q.1.2 ⟨u.1, by omega⟩ else 0) +
       (if t.1 = 1 ∧ u.1 = m then q.1.2 ⟨m + 1, by omega⟩ else 0)) +
      (if h : u.1 = 0 ∧ t.1 < j then q.2.1 ⟨t.1, h.2⟩ else 0) -
      (if h : u.1 = m ∧ 2 ≤ t.1 then q.2.2 ⟨t.1 - 2, by omega⟩ else 0) := by
  set x : LayerABX R (m + 2) j 1 := (layerABSplitEquiv R (m + 2) j 1).symm (0, b)
  set f : P1Var0 R (m + 2) j 1 := layerABToP1Var R (m + 2) j 1 x
  have hV0 : ∀ v, (graphRaw R j).labelEnd (.rel4U 0) (p1VVal f v) =
      p1VVal f ((graphRaw R (m + 2)).labelEnd (.rel4U 0) v) := fun _ ↦ by rw [p1VVal_layerABToP1Var]; simp
  have h0_rel4 : ∀ (k : Fin 3) (v : (graphRaw R (m + 2)).Carrier),
      p1AVal f (pA R (withPin := false) (.rel4 k) rfl) v = 0 := fun k v ↦ by
    rw [p1AVal_layerABToP1Var_of_layer3 R x ⟨.rel4 k, rfl⟩ rfl v]
    have hx0 : x ⟨⟨.rel4 k, rfl⟩, rfl⟩ = 0 := rfl
    rw [hx0, Hom2.toLM_zero, LinearMap.zero_apply, map_zero]
  have hR_rel4 : ∀ (a : pathAlgebra R (P1V false)) (k : Fin 3),
      ∀ v, p1AVal f (a * pA R (withPin := false) (.rel4 k) rfl) v = 0 := fun a k ↦
    p1AVal_mul_zero_of_right R f a (h0_rel4 k) (action_unop_pA_eq_zero R j (.rel4 k) rfl rfl)
  have htlt : t.1 < j + 3 := by have := t.2; omega
  change (((p1VarToCoord R (m + 2) j (1 + 1) (p1VarD f)).2 ⟨.rel4U 0, rfl⟩).f10 ⟨by norm_num⟩ (Pi.single u 1))
    ⟨t.1, htlt⟩ = _
  rw [p1VarD_coord_f10_of_zeroV R f ⟨.rel4U 0, rfl⟩ hV0 (by norm_num), gradedSign_one_val,
    neg_smul, one_smul, neg_neg]
  dsimp only [p1LabelBoundary, yP, xP, ar4, corrU4, aMR, aNR, aV, aZ]
  simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one,
    show (Fin.succ (1 : Fin 3) : Fin 4) = 2 from rfl,
    show (Fin.castSucc (1 : Fin 3) : Fin 4) = 1 from rfl]
  rw [p1AVal_sub_path, p1AVal_sub_zero R f (hR_rel4 _ 0) (hR_rel4 _ 1), zero_sub]
  change -((p1AVal f _ (singleV R (graphRaw R (m + 2)) 0 (0, Pi.single u 1)) 6).1 ⟨t.1, htlt⟩) = _
  rw [p1AVal_add_path, p1AVal_sub_path, p1AVal_sub_path, p1AVal_add_path, p1AVal_sub_path,
    p1AVal_sub_path, p1AVal_sub_path, p1AVal_sub_path, p1AVal_sub_path]
  have hMNR : ∀ (w : Fin 2) (isX : Bool) (k : Fin 3),
      (p1AVal f (pA R (withPin := false) (.mnR w isX) rfl * at_ R * pA R (withPin := false) (.q w k) rfl)
        (singleV R (graphRaw R (m + 2)) 0 (0, Pi.single u 1)) 6).1 ⟨t.1, htlt⟩ =
      let val := ((if w.1 = 0 then b.1.1.2 else b.1.2.2) (abMNIdx isX)).f10 ⟨by norm_num⟩ (Pi.single u 1) 0
      if w.1 = 0 then (if t.1 = j + k.1 then -val else 0) else (if t.1 = k.1 then val else 0) := by
    intro w isX k
    rw [mul_assoc, p1AVal_mul_pA_of_left_act_zero R f ⟨.mnR w isX, rfl⟩ rfl _,
      p1AVal_layerABToP1Var_of_layer3 R x ⟨.mnR w isX, rfl⟩ rfl, singleV_apply_self]
    have hxw : x ⟨⟨.mnR w isX, rfl⟩, rfl⟩ = (if w.1 = 0 then b.1.1.2 else b.1.2.2) (abMNIdx isX) := by
      fin_cases w <;> cases isX <;> (dsimp; rfl)
    rw [hxw]
    have hlm : ((if w.1 = 0 then b.1.1.2 else b.1.2.2) (abMNIdx isX)).toLM (0, Pi.single u 1) =
        (((if w.1 = 0 then b.1.1.2 else b.1.2.2) (abMNIdx isX)).f10 ⟨by norm_num⟩ (Pi.single u 1), 0) := by
      dsimp only [Hom2.toLM, LinearMap.coe_mk, AddHom.coe_mk]
      rw [dif_fAB (by norm_num : ¬ ((-1 : ℤ) + (1 - 1) = 0)),
        dif_fAB (by norm_num : ¬ ((-1 : ℤ) + (1 - 1) = 1)),
        dif_tAB (by norm_num : (-1 : ℤ) + (1 - 1) = -1)]
    rw [hlm, graphRaw_at_aq_j R j w k _ ⟨t.1, htlt⟩]
  obtain ⟨hspa0, hspa1, hspa2, hspb0, hspb1, hspb2⟩ := graphRaw_spa_spb_succ2 R m u
  have hVZ : ∀ (a : pathAlgebra R (P1V false)) (w : Fin 2) (k : Fin 4),
      (p1AVal f (a * pA R (withPin := false) (.vz w k) rfl)
        (singleV R (graphRaw R (m + 2)) 0 (0, Pi.single u 1)) 6).1 ⟨t.1, htlt⟩ =
      (((if w.1 = 0 then b.2.1.1 else b.2.2.1) k).toLM
        (((graphRaw R (m + 2)).action false a).unop (singleV R (graphRaw R (m + 2)) 0 (0, Pi.single u 1)) 5)).1 ⟨t.1, htlt⟩ := by
    intro a w k
    rw [p1AVal_mul_pA_of_right_act_zero R f a ⟨.vz w k, rfl⟩ rfl,
      p1AVal_layerABToP1Var_of_layer3 R x ⟨.vz w k, rfl⟩ rfl, singleV_apply_self]
    have hxw : x ⟨⟨.vz w k, rfl⟩, rfl⟩ = (if w.1 = 0 then b.2.1.1 else b.2.2.1) k := by fin_cases w <;> (dsimp; rfl)
    rw [hxw]
  have hlm_vz : ∀ (w : Fin 2) (k : Fin 4),
      (((if w.1 = 0 then b.2.1.1 else b.2.2.1) k).toLM (Pi.single 0 1, 0)).1 ⟨t.1, htlt⟩ =
      if h : k.1 ≤ t.1 ∧ t.1 < k.1 + j then (if w.1 = 0 then q.2.1 else q.2.2) ⟨t.1 - k.1, by omega⟩ else 0 := by
    intro w k
    dsimp only [Hom2.toLM, LinearMap.coe_mk, AddHom.coe_mk]
    rw [dif_tAB (by norm_num : (0 : ℤ) + (1 - 1) = 0)]
    exact hvz w k ⟨t.1, htlt⟩
  change -((((((p1AVal f _ (singleV R (graphRaw R (m + 2)) 0 (0, Pi.single u 1)) 6).1 ⟨t.1, htlt⟩ -
      (p1AVal f _ (singleV R (graphRaw R (m + 2)) 0 (0, Pi.single u 1)) 6).1 ⟨t.1, htlt⟩) +
      (p1AVal f _ (singleV R (graphRaw R (m + 2)) 0 (0, Pi.single u 1)) 6).1 ⟨t.1, htlt⟩) -
      (p1AVal f _ (singleV R (graphRaw R (m + 2)) 0 (0, Pi.single u 1)) 6).1 ⟨t.1, htlt⟩) -
      (((p1AVal f _ (singleV R (graphRaw R (m + 2)) 0 (0, Pi.single u 1)) 6).1 ⟨t.1, htlt⟩ -
      (p1AVal f _ (singleV R (graphRaw R (m + 2)) 0 (0, Pi.single u 1)) 6).1 ⟨t.1, htlt⟩) -
      (p1AVal f _ (singleV R (graphRaw R (m + 2)) 0 (0, Pi.single u 1)) 6).1 ⟨t.1, htlt⟩)) +
      (((p1AVal f _ (singleV R (graphRaw R (m + 2)) 0 (0, Pi.single u 1)) 6).1 ⟨t.1, htlt⟩ -
      (p1AVal f _ (singleV R (graphRaw R (m + 2)) 0 (0, Pi.single u 1)) 6).1 ⟨t.1, htlt⟩) -
      (p1AVal f _ (singleV R (graphRaw R (m + 2)) 0 (0, Pi.single u 1)) 6).1 ⟨t.1, htlt⟩)) = _
  rw [hMNR 0 false 0, hMNR 0 true 1, hMNR 1 false 0, hMNR 1 true 1,
    hVZ _ 0 0, hVZ _ 0 1, hVZ _ 0 2, hVZ _ 1 0, hVZ _ 1 1, hVZ _ 1 2,
    hspa0, hspa1, hspa2, hspb0, hspb1, hspb2]
  simp only [abMNIdx, Bool.false_eq_true, ↓reduceIte]
  rw [hmnR 0 0 u, hmnR 0 1 u, hmnR 1 0 u, hmnR 1 1 u]
  simp only [Fin.val_zero, Fin.val_one, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte,
    add_zero, map_zero, Prod.fst_zero, Pi.zero_apply, sub_zero, zero_sub]
  have hV_term : (if u.1 = 0 then (b.2.1.1 0).toLM (Pi.single 0 1, 0) else (b.2.1.1 0).toLM 0).1 ⟨t.1, htlt⟩ =
      if h : u.1 = 0 ∧ t.1 < j then q.2.1 ⟨t.1, h.2⟩ else 0 := by
    by_cases hu : u.1 = 0
    · simp only [hu, ↓reduceIte, true_and]
      have h := hlm_vz 0 0
      simp only [Fin.val_zero, ↓reduceIte, Nat.zero_le, zero_add, Nat.sub_zero, true_and] at h
      rw [h]
    · simp [hu]
  have hZ_term : (if u.1 = m then (b.2.2.1 2).toLM (-(Pi.single 0 1), 0) else (b.2.2.1 2).toLM 0).1 ⟨t.1, htlt⟩ =
      -(if h : u.1 = m ∧ 2 ≤ t.1 then q.2.2 ⟨t.1 - 2, by omega⟩ else 0) := by
    by_cases hu : u.1 = m
    · simp only [hu, ↓reduceIte, true_and]
      have hneg : (-(Pi.single 0 1 : Fin 1 → R), (0 : Fin 0 → R)) = -(Pi.single 0 1, 0) :=
        Prod.ext rfl (funext fun r ↦ r.elim0)
      rw [hneg, map_neg, Prod.fst_neg, Pi.neg_apply]
      have h := hlm_vz 1 2
      simp only [Fin.val_one, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, Fin.val_two] at h
      rw [h]
      have h2 : (2 ≤ t.1 ∧ t.1 < 2 + j) ↔ (2 ≤ t.1) := by omega
      by_cases ht : 2 ≤ t.1
      · rw [dif_tAB (h2.mpr ht), dif_tAB ht]
      · rw [dif_fAB (fun hc ↦ ht (h2.mp hc)), dif_fAB ht]
    · simp [hu]
  have hV_eq : (b.2.1.1 0).toLM (if u.1 = 0 then (Pi.single 0 1, 0) else 0) =
      if u.1 = 0 then (b.2.1.1 0).toLM (Pi.single 0 1, 0) else (b.2.1.1 0).toLM 0 := by
    split_ifs <;> rfl
  have hZ_eq : (b.2.2.1 2).toLM (if u.1 = m then (-(Pi.single 0 1), 0) else 0) =
      if u.1 = m then (b.2.2.1 2).toLM (-(Pi.single 0 1), 0) else (b.2.2.1 2).toLM 0 := by
    split_ifs <;> rfl
  rw [hV_eq, hZ_eq, hV_term, hZ_term]
  have hM0 : -(if t.1 = j then -(q.1.1 ⟨u.1, by omega⟩) else 0) =
      if t.1 = j then q.1.1 ⟨u.1, by omega⟩ else 0 := by
    by_cases h : t.1 = j <;> simp [h]
  have hM1 : (if t.1 = j + 1 then -(if u.1 = m then -(q.1.1 ⟨m + 1, by omega⟩) else 0) else 0) =
      if t.1 = j + 1 ∧ u.1 = m then q.1.1 ⟨m + 1, by omega⟩ else 0 := by
    by_cases h1 : t.1 = j + 1 <;> by_cases h2 : u.1 = m <;> simp [h1, h2]
  have hN1 : (if t.1 = 1 then (if u.1 = m then -(q.1.2 ⟨m + 1, by omega⟩) else 0) else 0) =
      -(if t.1 = 1 ∧ u.1 = m then q.1.2 ⟨m + 1, by omega⟩ else 0) := by
    by_cases h1 : t.1 = 1 <;> by_cases h2 : u.1 = m <;> simp [h1, h2]
  have hlin : ∀ a b c d e f : R, -(((a - b + c) - d) - e + -f) = (-a + b) - (c - d) + e + f :=
    fun _ _ _ _ _ _ ↦ by abel
  rw [hlin, hM0, hM1, hN1]; abel

/-- Pure Fin-arithmetic evaluation of `diagInjProj R R (j + 1) m` on the `corrU4` formula. -/
private lemma diagInjProj_cuts_succ2 (m j : ℕ) (q : MNVZRed R (m + 2) j)
    (g : Fin (j + 2) → Fin (m + 1) → R)
    (hg : ∀ (t : Fin (j + 2)) (u : Fin (m + 1)),
      g t u =
        ((if t.1 = j then q.1.1 ⟨u.1, by omega⟩ else 0) +
         (if t.1 = j + 1 ∧ u.1 = m then q.1.1 ⟨m + 1, by omega⟩ else 0)) -
        ((if t.1 = 0 then q.1.2 ⟨u.1, by omega⟩ else 0) +
         (if t.1 = 1 ∧ u.1 = m then q.1.2 ⟨m + 1, by omega⟩ else 0)) +
        (if h : u.1 = 0 ∧ t.1 < j then q.2.1 ⟨t.1, h.2⟩ else 0) -
        (if h : u.1 = m ∧ 2 ≤ t.1 then q.2.2 ⟨t.1 - 2, by omega⟩ else 0))
    (d : Fin (m + 2 + j)) :
    diagInjProj R R (j + 1) m g (d.cast (by omega)) = cutsOp R (m + 2) j q d := by
  dsimp only [diagInjProj, cutsOp, LinearMap.coe_mk, AddHom.coe_mk]
  have hsum : ∀ (f1 f2 f3 f4 : Fin (j + 2) → R),
      (∑ t : Fin (j + 2), (f1 t - f2 t + f3 t - f4 t)) =
      (∑ t : Fin (j + 2), f1 t) - (∑ t : Fin (j + 2), f2 t) +
      (∑ t : Fin (j + 2), f3 t) - (∑ t : Fin (j + 2), f4 t) := by
    intro f1 f2 f3 f4
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hterm : ∀ t : Fin (j + 2),
      (if h : t.1 ≤ d.1 ∧ d.1 - t.1 ≤ m then g t ⟨d.1 - t.1, by omega⟩ else 0) =
      (if h : t.1 ≤ d.1 ∧ d.1 - t.1 ≤ m then
        (if t.1 = j then q.1.1 ⟨d.1 - t.1, by omega⟩ else 0) +
        (if t.1 = j + 1 ∧ d.1 - t.1 = m then q.1.1 ⟨m + 1, by omega⟩ else 0) else 0) -
      (if h : t.1 ≤ d.1 ∧ d.1 - t.1 ≤ m then
        (if t.1 = 0 then q.1.2 ⟨d.1 - t.1, by omega⟩ else 0) +
        (if t.1 = 1 ∧ d.1 - t.1 = m then q.1.2 ⟨m + 1, by omega⟩ else 0) else 0) +
      (if h : t.1 ≤ d.1 ∧ d.1 - t.1 ≤ m then
        (if h' : d.1 - t.1 = 0 ∧ t.1 < j then q.2.1 ⟨t.1, h'.2⟩ else 0) else 0) -
      (if h : t.1 ≤ d.1 ∧ d.1 - t.1 ≤ m then
        (if h' : d.1 - t.1 = m ∧ 2 ≤ t.1 then q.2.2 ⟨t.1 - 2, by omega⟩ else 0) else 0) := by
    intro t
    by_cases h : t.1 ≤ d.1 ∧ d.1 - t.1 ≤ m
    · rw [dif_tAB h, dif_tAB h, dif_tAB h, dif_tAB h, dif_tAB h, hg t ⟨d.1 - t.1, by omega⟩]
    · rw [dif_fAB h, dif_fAB h, dif_fAB h, dif_fAB h, dif_fAB h]; abel
  simp only [Fin.val_cast]
  rw [Finset.sum_congr rfl (fun t _ ↦ hterm t), hsum]
  congr 1; congr 1; congr 1
  · -- M term: `t = j` (if `j ≤ d ∧ d - j ≤ m`) or `t = j + 1` (if `d = m + 1 + j`)
    have hM1 : (∑ t : Fin (j + 2),
        if h : t.1 ≤ d.1 ∧ d.1 - t.1 ≤ m then
          (if t.1 = j then q.1.1 ⟨d.1 - t.1, by omega⟩ else 0) +
          (if t.1 = j + 1 ∧ d.1 - t.1 = m then q.1.1 ⟨m + 1, by omega⟩ else 0)
        else 0) =
      (if h : j ≤ d.1 ∧ d.1 - j ≤ m then q.1.1 ⟨d.1 - j, by omega⟩ else 0) +
      (if d.1 = j + m + 1 then q.1.1 ⟨m + 1, by omega⟩ else 0) := by
      have hsplit : ∀ t : Fin (j + 2),
          (if h : t.1 ≤ d.1 ∧ d.1 - t.1 ≤ m then
            (if t.1 = j then q.1.1 ⟨d.1 - t.1, by omega⟩ else 0) +
            (if t.1 = j + 1 ∧ d.1 - t.1 = m then q.1.1 ⟨m + 1, by omega⟩ else 0) else 0) =
          (if t = ⟨j, by omega⟩ then (if h : j ≤ d.1 ∧ d.1 - j ≤ m then q.1.1 ⟨d.1 - j, by omega⟩ else 0) else 0) +
          (if t = ⟨j + 1, by omega⟩ then (if d.1 = j + m + 1 then q.1.1 ⟨m + 1, by omega⟩ else 0) else 0) := by
        intro t
        by_cases ht1 : t = ⟨j, by omega⟩
        · subst ht1
          have hne : (⟨j, by omega⟩ : Fin (j + 2)) ≠ ⟨j + 1, by omega⟩ := fun h ↦ by cases h
          simp only [↓reduceIte, hne, add_zero]
          by_cases h : j ≤ d.1 ∧ d.1 - j ≤ m
          · rw [dif_tAB h, dif_tAB h]; simp
          · rw [dif_fAB h, dif_fAB h]
        · by_cases ht2 : t = ⟨j + 1, by omega⟩
          · subst ht2
            simp only [ht1, ↓reduceIte, zero_add, Fin.val_mk]
            by_cases h : j + 1 ≤ d.1 ∧ d.1 - (j + 1) ≤ m
            · rw [dif_tAB h]
              have hne : ¬ (j + 1 = j) := by omega
              simp only [hne, ↓reduceIte, true_and, zero_add]
              by_cases hd : d.1 = j + m + 1
              · simp [hd, show d.1 - (j + 1) = m by omega]
              · simp [hd, show d.1 - (j + 1) ≠ m by omega]
            · rw [dif_fAB h]
              have hne : d.1 ≠ j + m + 1 := by omega
              simp [hne]
          · simp only [ht1, ht2, ↓reduceIte, add_zero]
            have hne1 : t.1 ≠ j := fun h ↦ ht1 (Fin.ext h)
            have hne2 : t.1 ≠ j + 1 := fun h ↦ ht2 (Fin.ext h)
            by_cases h : t.1 ≤ d.1 ∧ d.1 - t.1 ≤ m
            · rw [dif_tAB h]; simp [hne1, hne2]
            · rw [dif_fAB h]
      rw [Finset.sum_congr rfl (fun t _ ↦ hsplit t), Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
    rw [hM1]
    by_cases hj : j ≤ d.1
    · rw [dif_tAB hj]
      by_cases hdm : d.1 - j ≤ m
      · rw [dif_tAB ⟨hj, hdm⟩]
        have hne : d.1 ≠ j + m + 1 := by omega
        simp [hne]
      · rw [dif_fAB (fun h ↦ hdm h.2), zero_add]
        have heq : d.1 = j + m + 1 := by omega
        simp only [heq, ↓reduceIte]
        exact congrArg q.1.1 (Fin.ext (by simp; omega))
    · rw [dif_fAB hj, dif_fAB (fun h ↦ hj h.1)]
      have hne : d.1 ≠ j + m + 1 := by omega
      simp [hne]
  · -- N term: `t = 0` (if `d ≤ m`) or `t = 1` (if `d = m + 1`)
    have hN1 : (∑ t : Fin (j + 2),
        if h : t.1 ≤ d.1 ∧ d.1 - t.1 ≤ m then
          (if t.1 = 0 then q.1.2 ⟨d.1 - t.1, by omega⟩ else 0) +
          (if t.1 = 1 ∧ d.1 - t.1 = m then q.1.2 ⟨m + 1, by omega⟩ else 0)
        else 0) =
      (if h : d.1 ≤ m then q.1.2 ⟨d.1, by omega⟩ else 0) +
      (if d.1 = m + 1 then q.1.2 ⟨m + 1, by omega⟩ else 0) := by
      have hsplit : ∀ t : Fin (j + 2),
          (if h : t.1 ≤ d.1 ∧ d.1 - t.1 ≤ m then
            (if t.1 = 0 then q.1.2 ⟨d.1 - t.1, by omega⟩ else 0) +
            (if t.1 = 1 ∧ d.1 - t.1 = m then q.1.2 ⟨m + 1, by omega⟩ else 0) else 0) =
          (if t = ⟨0, by omega⟩ then (if h : d.1 ≤ m then q.1.2 ⟨d.1, by omega⟩ else 0) else 0) +
          (if t = ⟨1, by omega⟩ then (if d.1 = m + 1 then q.1.2 ⟨m + 1, by omega⟩ else 0) else 0) := by
        intro t
        by_cases ht1 : t = ⟨0, by omega⟩
        · subst ht1
          have hne : (⟨0, by omega⟩ : Fin (j + 2)) ≠ ⟨1, by omega⟩ := fun h ↦ by cases h
          simp only [↓reduceIte, hne, add_zero, Fin.val_mk, Nat.zero_le, Nat.sub_zero, true_and]
          by_cases h : d.1 ≤ m
          · rw [dif_tAB h, dif_tAB h]; simp
          · rw [dif_fAB h, dif_fAB h]
        · by_cases ht2 : t = ⟨1, by omega⟩
          · subst ht2
            simp only [ht1, ↓reduceIte, zero_add, Fin.val_mk]
            by_cases h : 1 ≤ d.1 ∧ d.1 - 1 ≤ m
            · rw [dif_tAB h]
              simp only [OfNat.one_ne_ofNat, ↓reduceIte, true_and, zero_add]
              by_cases hd : d.1 = m + 1
              · simp [hd]
              · simp [hd, show d.1 - 1 ≠ m by omega]
            · rw [dif_fAB h]
              have hne : d.1 ≠ m + 1 := by omega
              simp [hne]
          · simp only [ht1, ht2, ↓reduceIte, add_zero]
            have hne1 : t.1 ≠ 0 := fun h ↦ ht1 (Fin.ext h)
            have hne2 : t.1 ≠ 1 := fun h ↦ ht2 (Fin.ext h)
            by_cases h : t.1 ≤ d.1 ∧ d.1 - t.1 ≤ m
            · rw [dif_tAB h]; simp [hne1, hne2]
            · rw [dif_fAB h]
      rw [Finset.sum_congr rfl (fun t _ ↦ hsplit t), Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
    rw [hN1]
    by_cases hi : d.1 < m + 2
    · rw [dif_tAB hi]
      by_cases hdm : d.1 ≤ m
      · rw [dif_tAB hdm]
        have hne : d.1 ≠ m + 1 := by omega
        simp [hne]
      · rw [dif_fAB hdm, zero_add]
        have heq : d.1 = m + 1 := by omega
        simp only [heq, ↓reduceIte]
    · rw [dif_fAB hi, dif_fAB (by omega)]
      simp [show d.1 ≠ m + 1 by omega]
  · -- V term: `t = d` (if `d < j`)
    by_cases hj : d.1 < j
    · rw [dif_tAB hj]
      have honly : ∀ t : Fin (j + 2),
          (if h : t.1 ≤ d.1 ∧ d.1 - t.1 ≤ m then
            (if h' : d.1 - t.1 = 0 ∧ t.1 < j then q.2.1 ⟨t.1, h'.2⟩ else 0) else 0) =
          if t = ⟨d.1, by omega⟩ then q.2.1 ⟨d.1, hj⟩ else 0 := by
        intro t
        by_cases ht : t = ⟨d.1, by omega⟩
        · subst ht; simp [hj]
        · simp only [ht, ↓reduceIte]
          have hne : t.1 ≠ d.1 := fun h ↦ ht (Fin.ext h)
          split_ifs with h1 h2
          · omega
          · rfl
          · rfl
      rw [Finset.sum_congr rfl (fun t _ ↦ honly t), Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
    · rw [dif_fAB hj]
      apply Finset.sum_eq_zero; intro t _
      split_ifs with h1 h2
      · omega
      · rfl
      · rfl
  · -- Z term: `t = d - m` (if `m + 2 ≤ d`)
    by_cases hi : m + 2 ≤ d.1
    · rw [dif_tAB hi]
      have honly : ∀ t : Fin (j + 2),
          (if h : t.1 ≤ d.1 ∧ d.1 - t.1 ≤ m then
            (if h' : d.1 - t.1 = m ∧ 2 ≤ t.1 then q.2.2 ⟨t.1 - 2, by omega⟩ else 0) else 0) =
          if t = ⟨d.1 - m, by omega⟩ then q.2.2 ⟨d.1 - (m + 2), by omega⟩ else 0 := by
        intro t
        by_cases ht : t = ⟨d.1 - m, by omega⟩
        · subst ht
          simp only [↓reduceIte, Fin.val_mk]
          rw [dif_tAB (by omega), dif_tAB (by omega)]
          exact congrArg q.2.2 (Fin.ext (by simp; omega))
        · simp only [ht, ↓reduceIte]
          have hne : t.1 ≠ d.1 - m := fun h ↦ ht (Fin.ext h)
          split_ifs with h1 h2
          · omega
          · rfl
          · rfl
      rw [Finset.sum_congr rfl (fun t _ ↦ honly t), Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
    · rw [dif_fAB hi]
      apply Finset.sum_eq_zero; intro t _
      split_ifs with h1 h2
      · omega
      · rfl
      · rfl

/-- Helper for `abConnectMap_succ2` abstracted over `b : ABMNVZX R (m + 2) j 1`. -/
private lemma abConnectMap_succ2_aux (m j : ℕ) (q : MNVZRed R (m + 2) j)
    (b : ABMNVZX R (m + 2) j 1)
    (hmn0 : b.1.1.1 = 0) (hmn1 : b.1.2.1 = 0)
    (hvzR0 : ∀ k, b.2.1.2 k = 0) (hvzR1 : ∀ k, b.2.2.2 k = 0)
    (hmnR : ∀ (w : Fin 2) (k : Fin 2) (u : Fin (m + 1)),
      (((if w.1 = 0 then b.1.1.2 else b.1.2.2) k).f10 ⟨by norm_num⟩ (Pi.single u 1)) 0 =
        if k.1 = 0 then (if w.1 = 0 then q.1.1 else q.1.2) ⟨u.1, by omega⟩
        else if u.1 = m then -((if w.1 = 0 then q.1.1 else q.1.2) ⟨m + 1, by omega⟩) else 0)
    (hvz : ∀ (w : Fin 2) (k : Fin 4) (t : Fin (j + 3)),
      (((if w.1 = 0 then b.2.1.1 else b.2.2.1) k).f00 ⟨by norm_num⟩ (Pi.single 0 1)) t =
        if h : k.1 ≤ t.1 ∧ t.1 < k.1 + j then (if w.1 = 0 then q.2.1 else q.2.2) ⟨t.1 - k.1, by omega⟩ else 0)
    (d : Fin (m + 2 + j)) :
    (abRel4SDR R (m + 2) j).p (1 + 1) (splitABDelta R (m + 2) j 1 b) ⟨rfl⟩ d =
      -(cutsOp R (m + 2) j q d) := by
  have hrs : (splitABDelta R (m + 2) j 1 b).2 = 0 :=
    splitABSub_delta_rel4S_zero_succ2 R m j b hmn0 hmn1 hvzR0 hvzR1
  have hpair : splitABDelta R (m + 2) j 1 b =
      ((splitABDelta R (m + 2) j 1 b).1, (0 : Rel4RSX R (m + 2) j (1 + 1))) :=
    Prod.ext rfl hrs
  rw [hpair, abRel4SDR_p_succ2_of_rs_zero R m j _ d]
  congr 1
  exact diagInjProj_cuts_succ2 R m j q _ (splitABSub_delta_rel4U0_succ2 R m j q b hmnR hvz) d

/-- For `i = m + 2`, `abConnectMap R (m + 2) j = -cutsOp R (m + 2) j`. -/
private lemma abConnectMap_succ2 (m j : ℕ) (q : MNVZRed R (m + 2) j) :
    abConnectMap R (m + 2) j q = -(cutsOp R (m + 2) j q) :=
  funext fun d ↦ abConnectMap_succ2_aux R m j q _
    (abMNVZSDR_i_mn_succ2 R m j q 0) (abMNVZSDR_i_mn_succ2 R m j q 1)
    (abMNVZSDR_i_vzR R (m + 2) j q 0) (abMNVZSDR_i_vzR R (m + 2) j q 1)
    (abMNVZSDR_i_mnR_succ2 R m j q) (abMNVZSDR_i_vz R (m + 2) j q) d

/-- Sign unit for `abConnectMap`: `+1` for `i = 0, 1` and `-1` for `i ≥ 2`. -/
def abConnectSign (i : ℕ) : ℤˣ :=
  match i with
  | 0 | 1 => 1
  | _ + 2 => -1

lemma abConnectMap_eq (i j : ℕ) (q : MNVZRed R i j) :
    abConnectMap R i j q = (abConnectSign i • cutsOp R i j) q := by
  cases i with
  | zero =>
    rw [abConnectMap_zero]; simp [abConnectSign]
  | succ i' =>
    cases i' with
    | zero =>
      rw [abConnectMap_one]; simp [abConnectSign]
    | succ m =>
      rw [abConnectMap_succ2]; simp [abConnectSign]

/-- Main theorem of `GraphHomAB`: strong deformation retract of `abComplex R i j` onto
`singleComplex 1 (Fin (i + j) → R)`. -/
def abSDR (i j : ℕ) :
    SDR (abComplex R i j) (SDR.singleComplex (R := R) 1 (Fin (i + j) → R)) :=
  let δm := (abRel4SDR R i j).mergedTwist (abMNVZSDR R i j) (splitABDelta R i j)
  let hδm := (abRel4SDR R i j).mergedTwist_anti (abMNVZSDR R i j) (splitABDelta R i j) (splitABSub_hδ R i j)
  let sMerge := SDR.merge (abRel4SDR R i j) (abMNVZSDR R i j)
    (splitABDelta R i j) (splitABSub_hδ R i j)
  let sTwo := ((SDR.ofIso (splitABIso R i j)).trans sMerge).trans
    (SDR.ofIso (twistSingleToTwoTermIso 1 δm hδm))
  let iso2 : GradedIso
      (SDR.twoTermComplex (R := R) 1 (twistSingleMap 1 δm))
      (SDR.twoTermComplex (R := R) 1 (abConnectSign i • cutsOp R i j)) :=
    twoTermComplexIso 1 (LinearEquiv.refl R _) (LinearEquiv.refl R _) (fun q ↦ abConnectMap_eq R i j q)
  ((sTwo.trans (SDR.ofIso iso2)).trans
    (SDR.ofIso (twoTermSignIso 1 (cutsOp R i j) (abConnectSign i)))).trans
    (cutsSDR R i j)

/-! ### Section 5: Clean export lemmas for `abSDR.i 1` on `mn, mnR, vz, vzR` -/

private lemma fin2_cases (w : Fin 2) : w = 0 ∨ w = 1 := by fin_cases w <;> simp

/-- `abSDR.i 1` projected onto the `ABMNVZ` quotient is `abMNVZSDR.i 1 (cutsIncl P)`. -/
lemma abSDR_i_mnvz (i j : ℕ) (P : Fin (i + j) → R) :
    (layerABSplitEquiv R i j 1 ((abSDR R i j).i 1 (fun _ ↦ P))).2 =
      (abMNVZSDR R i j).i 1 (fun _ ↦ cutsIncl R i j P) := by
  change ((layerABSplitEquiv R i j 1)
    ((layerABSplitEquiv R i j 1).symm (_, (abMNVZSDR R i j).i 1 (fun _ ↦ cutsIncl R i j P)))).2 = _
  rw [(layerABSplitEquiv R i j 1).apply_symm_apply]

/-- Value of `abSDR.i 1 P` on `vz w k` (`w = 0` gives `V = P_{<j}`, `w = 1` gives `Z = P_{i+·}`). -/
lemma abSDR_i_vz (i j : ℕ) (P : Fin (i + j) → R) (w : Fin 2) (k : Fin 4) (t : Fin (j + 3)) :
    ((((abSDR R i j).i 1 (fun _ ↦ P)) ⟨⟨.vz w k, rfl⟩, rfl⟩).f00 ⟨by norm_num⟩ (Pi.single 0 1)) t =
      if h : k.1 ≤ t.1 ∧ t.1 < k.1 + j then
        if w.1 = 0 then P ⟨t.1 - k.1, by omega⟩ else P ⟨i + (t.1 - k.1), by omega⟩
      else 0 := by
  have h := abMNVZSDR_i_vz R i j (cutsIncl R i j P) w k t
  have hq := abSDR_i_mnvz R i j P
  rcases fin2_cases w with rfl | rfl
  · have heq : ((abSDR R i j).i 1 (fun _ ↦ P)) ⟨⟨.vz 0 k, rfl⟩, rfl⟩ =
        ((abMNVZSDR R i j).i 1 (fun _ ↦ cutsIncl R i j P)).2.1.1 k :=
      congrFun (congrArg (fun z : ABMNVZX R i j 1 ↦ z.2.1.1) hq) k
    rw [heq]; simpa [cutsIncl] using h
  · have heq : ((abSDR R i j).i 1 (fun _ ↦ P)) ⟨⟨.vz 1 k, rfl⟩, rfl⟩ =
        ((abMNVZSDR R i j).i 1 (fun _ ↦ cutsIncl R i j P)).2.2.1 k :=
      congrFun (congrArg (fun z : ABMNVZX R i j 1 ↦ z.2.2.1) hq) k
    rw [heq]; simpa [cutsIncl] using h

/-- `abSDR.i 1 P` vanishes on `vzR w k`. -/
lemma abSDR_i_vzR (i j : ℕ) (P : Fin (i + j) → R) (w : Fin 2) (k : Fin 3) :
    ((abSDR R i j).i 1 (fun _ ↦ P)) ⟨⟨.vzR w k, rfl⟩, rfl⟩ = 0 := by
  have h := abMNVZSDR_i_vzR R i j (cutsIncl R i j P) w k
  have hq := abSDR_i_mnvz R i j P
  rcases fin2_cases w with rfl | rfl
  · have heq : ((abSDR R i j).i 1 (fun _ ↦ P)) ⟨⟨.vzR 0 k, rfl⟩, rfl⟩ =
        ((abMNVZSDR R i j).i 1 (fun _ ↦ cutsIncl R i j P)).2.1.2 k :=
      congrFun (congrArg (fun z : ABMNVZX R i j 1 ↦ z.2.1.2) hq) k
    rw [heq]; simpa using h
  · have heq : ((abSDR R i j).i 1 (fun _ ↦ P)) ⟨⟨.vzR 1 k, rfl⟩, rfl⟩ =
        ((abMNVZSDR R i j).i 1 (fun _ ↦ cutsIncl R i j P)).2.2.2 k :=
      congrFun (congrArg (fun z : ABMNVZX R i j 1 ↦ z.2.2.2) hq) k
    rw [heq]; simpa using h

/-- `abSDR.i 1 P` vanishes on `mn w` when `i = 0`. -/
lemma abSDR_i_mn_zero (j : ℕ) (P : Fin (0 + j) → R) (w : Fin 2) :
    ((abSDR R 0 j).i 1 (fun _ ↦ P)) ⟨⟨.mn w, rfl⟩, rfl⟩ = 0 := by
  have h := abMNVZSDR_i_mn_zero R j (cutsIncl R 0 j P) w
  have hq := abSDR_i_mnvz R 0 j P
  rcases fin2_cases w with rfl | rfl
  · have heq : ((abSDR R 0 j).i 1 (fun _ ↦ P)) ⟨⟨.mn 0, rfl⟩, rfl⟩ =
        ((abMNVZSDR R 0 j).i 1 (fun _ ↦ cutsIncl R 0 j P)).1.1.1 := by
      change ((layerABSplitEquiv R 0 j 1 ((abSDR R 0 j).i 1 (fun _ ↦ P))).2).1.1.1 = _
      exact congrArg (fun z : ABMNVZX R 0 j 1 ↦ z.1.1.1) hq
    rw [heq]; simpa using h
  · have heq : ((abSDR R 0 j).i 1 (fun _ ↦ P)) ⟨⟨.mn 1, rfl⟩, rfl⟩ =
        ((abMNVZSDR R 0 j).i 1 (fun _ ↦ cutsIncl R 0 j P)).1.2.1 := by
      change ((layerABSplitEquiv R 0 j 1 ((abSDR R 0 j).i 1 (fun _ ↦ P))).2).1.2.1 = _
      exact congrArg (fun z : ABMNVZX R 0 j 1 ↦ z.1.2.1) hq
    rw [heq]; simpa using h

/-- Value of `abSDR.i 1 P` on `mn w` when `i = 1` (`w = 0 ↦ P j`, `w = 1 ↦ P 0`). -/
lemma abSDR_i_mn_one (j : ℕ) (P : Fin (1 + j) → R) (w : Fin 2) :
    ((((abSDR R 1 j).i 1 (fun _ ↦ P)) ⟨⟨.mn w, rfl⟩, rfl⟩).f00 ⟨by norm_num⟩ (Pi.single 0 1)) 0 =
      if w.1 = 0 then P ⟨j, by omega⟩ else P ⟨0, by omega⟩ := by
  have h := abMNVZSDR_i_mn_one R j (cutsIncl R 1 j P) w
  have hq := abSDR_i_mnvz R 1 j P
  rcases fin2_cases w with rfl | rfl
  · have heq : ((abSDR R 1 j).i 1 (fun _ ↦ P)) ⟨⟨.mn 0, rfl⟩, rfl⟩ =
        ((abMNVZSDR R 1 j).i 1 (fun _ ↦ cutsIncl R 1 j P)).1.1.1 := by
      change ((layerABSplitEquiv R 1 j 1 ((abSDR R 1 j).i 1 (fun _ ↦ P))).2).1.1.1 = _
      exact congrArg (fun z : ABMNVZX R 1 j 1 ↦ z.1.1.1) hq
    rw [heq]; simpa [cutsIncl] using h
  · have heq : ((abSDR R 1 j).i 1 (fun _ ↦ P)) ⟨⟨.mn 1, rfl⟩, rfl⟩ =
        ((abMNVZSDR R 1 j).i 1 (fun _ ↦ cutsIncl R 1 j P)).1.2.1 := by
      change ((layerABSplitEquiv R 1 j 1 ((abSDR R 1 j).i 1 (fun _ ↦ P))).2).1.2.1 = _
      exact congrArg (fun z : ABMNVZX R 1 j 1 ↦ z.1.2.1) hq
    rw [heq]; simpa [cutsIncl] using h

/-- `abSDR.i 1 P` vanishes on `mn w` when `i = m + 2`. -/
lemma abSDR_i_mn_succ2 (m j : ℕ) (P : Fin (m + 2 + j) → R) (w : Fin 2) :
    ((abSDR R (m + 2) j).i 1 (fun _ ↦ P)) ⟨⟨.mn w, rfl⟩, rfl⟩ = 0 := by
  have h := abMNVZSDR_i_mn_succ2 R m j (cutsIncl R (m + 2) j P) w
  have hq := abSDR_i_mnvz R (m + 2) j P
  rcases fin2_cases w with rfl | rfl
  · have heq : ((abSDR R (m + 2) j).i 1 (fun _ ↦ P)) ⟨⟨.mn 0, rfl⟩, rfl⟩ =
        ((abMNVZSDR R (m + 2) j).i 1 (fun _ ↦ cutsIncl R (m + 2) j P)).1.1.1 := by
      change ((layerABSplitEquiv R (m + 2) j 1 ((abSDR R (m + 2) j).i 1 (fun _ ↦ P))).2).1.1.1 = _
      exact congrArg (fun z : ABMNVZX R (m + 2) j 1 ↦ z.1.1.1) hq
    rw [heq]; simpa using h
  · have heq : ((abSDR R (m + 2) j).i 1 (fun _ ↦ P)) ⟨⟨.mn 1, rfl⟩, rfl⟩ =
        ((abMNVZSDR R (m + 2) j).i 1 (fun _ ↦ cutsIncl R (m + 2) j P)).1.2.1 := by
      change ((layerABSplitEquiv R (m + 2) j 1 ((abSDR R (m + 2) j).i 1 (fun _ ↦ P))).2).1.2.1 = _
      exact congrArg (fun z : ABMNVZX R (m + 2) j 1 ↦ z.1.2.1) hq
    rw [heq]; simpa using h

/-- Value of `abSDR.i 1 P` on `mnR w isX` when `i = m + 2`. -/
lemma abSDR_i_mnR_succ2 (m j : ℕ) (P : Fin (m + 2 + j) → R)
    (w : Fin 2) (isX : Bool) (u : Fin (m + 1)) :
    ((((abSDR R (m + 2) j).i 1 (fun _ ↦ P)) ⟨⟨.mnR w isX, rfl⟩, rfl⟩).f10 ⟨by norm_num⟩ (Pi.single u 1)) 0 =
      if !isX then
        (if w.1 = 0 then P ⟨j + u.1, by omega⟩ else P ⟨u.1, by omega⟩)
      else if u.1 = m then
        -(if w.1 = 0 then P ⟨j + (m + 1), by omega⟩ else P ⟨m + 1, by omega⟩)
      else 0 := by
  have h := abMNVZSDR_i_mnR_succ2 R m j (cutsIncl R (m + 2) j P) w (abMNIdx isX) u
  have hq := abSDR_i_mnvz R (m + 2) j P
  rcases fin2_cases w with rfl | rfl <;> cases isX
  · have heq : ((abSDR R (m + 2) j).i 1 (fun _ ↦ P)) ⟨⟨.mnR 0 false, rfl⟩, rfl⟩ =
        ((abMNVZSDR R (m + 2) j).i 1 (fun _ ↦ cutsIncl R (m + 2) j P)).1.1.2 0 :=
      congrFun (congrArg (fun z : ABMNVZX R (m + 2) j 1 ↦ z.1.1.2) hq) 0
    rw [heq]; simpa [abMNIdx, cutsIncl] using h
  · have heq : ((abSDR R (m + 2) j).i 1 (fun _ ↦ P)) ⟨⟨.mnR 0 true, rfl⟩, rfl⟩ =
        ((abMNVZSDR R (m + 2) j).i 1 (fun _ ↦ cutsIncl R (m + 2) j P)).1.1.2 1 :=
      congrFun (congrArg (fun z : ABMNVZX R (m + 2) j 1 ↦ z.1.1.2) hq) 1
    rw [heq]; simpa [abMNIdx, cutsIncl] using h
  · have heq : ((abSDR R (m + 2) j).i 1 (fun _ ↦ P)) ⟨⟨.mnR 1 false, rfl⟩, rfl⟩ =
        ((abMNVZSDR R (m + 2) j).i 1 (fun _ ↦ cutsIncl R (m + 2) j P)).1.2.2 0 :=
      congrFun (congrArg (fun z : ABMNVZX R (m + 2) j 1 ↦ z.1.2.2) hq) 0
    rw [heq]; simpa [abMNIdx, cutsIncl] using h
  · have heq : ((abSDR R (m + 2) j).i 1 (fun _ ↦ P)) ⟨⟨.mnR 1 true, rfl⟩, rfl⟩ =
        ((abMNVZSDR R (m + 2) j).i 1 (fun _ ↦ cutsIncl R (m + 2) j P)).1.2.2 1 :=
      congrFun (congrArg (fun z : ABMNVZX R (m + 2) j 1 ↦ z.1.2.2) hq) 1
    rw [heq]; simpa [abMNIdx, cutsIncl] using h

end LayerAB

end IntegralARC.ProjectiveLine
