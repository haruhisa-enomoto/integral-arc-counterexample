/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Lift.OrderedQuiver

/-!
# The 8-vertex projective-line DG algebras `A₀` and `A` (Construction 3.1)

This module constructs the finite directed DG algebras `A₀ = p1DiagFD R` and `A = p1PinFD R`
on `Fin 8` over any commutative ring `R : Type 0`, following Construction 3.1 of
`paper/integral-arc-counterexample/main.tex`.

## Block structure and tilting twists

The 8 vertices split into 5 ordered blocks `P < R < E < H < Q`:
- Block `P = {0, 1}` with tilting bundle `T_P = (𝒪, 𝒪(-1))`, arrows `X_P, Y_P : 1 ⟶ 0`.
- Block `R = {2, 3}` with tilting bundle `T_R = (𝒪(-1), 𝒪(-2))`, arrows `X_R, Y_R : 3 ⟶ 2`.
- Block `E = {4}` (scalar vertex `x`).
- Block `H = {5}` (scalar vertex `y`).
- Block `Q = {6, 7}` with tilting bundle `T_Q = (𝒪(-2), 𝒪(-3))`, arrows `X_Q, Y_Q : 7 ⟶ 6`.

In the right-module path-algebra convention (`e_j * α * e_i = α` for `α : i ⟶ j`, `j < i`),
right multiplication by `α : i ⟶ j` maps `M_j → M_i`, so diagram arrows `P → R → E → H → Q`
decrease the vertex index (`OrderedQuiverDGData`). With the tilting twists above, every one of
the 11 arrow bimodules and 7 relation bimodules has zero `Ext¹`, making both `A₀` and `A`
strictly nonpositive finite directed DG algebras supported in `[-3, 0]`.

We parameterize the quiver by `withPin : Bool` (`false` for `A₀`, `true` for `A = A₀⟨η⟩` with
`|η| = -1`, `dη = g - t`) so all definitions and differential proofs are shared.
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift

/-! ## Section 1: Labels and quiver for `A₀` and `A` -/

/-- Arrow labels for the 8-vertex projective-line diagram (`A₀` without `eta`, `A` with `eta`). -/
inductive P1Label : Type
  -- Block Kronecker arrows (deg 0): P (0), R (1), Q (2); `true = X`, `false = Y`
  | kron (block : Fin 3) (isX : Bool)
  -- `h : P → R` (`Id`, 2 arrows)
  | h1        -- 2 ⟶ 1, deg 0
  | h0        -- 3 ⟶ 0, deg -1
  -- `ι : f^* P → R` (6 arrows)
  | iota1     -- 3 ⟶ 1, deg 0
  | iota00    -- 2 ⟶ 0, deg 0
  | iota01    -- 2 ⟶ 0, deg 0
  | iotaR0    -- 3 ⟶ 0, deg -1
  | iotaRX    -- 3 ⟶ 0, deg -1
  | iotaRY    -- 3 ⟶ 0, deg -1
  -- `a (0), b (1), ν (2) : R → E` (3 deg-0 gens + 4 deg--1 rels each)
  | abv (which : Fin 3) (k : Fin 3)      -- 4 ⟶ 3, deg 0
  | abvR (which : Fin 3) (k : Fin 4)     -- 4 ⟶ 2, deg -1
  -- `c : R → E(1)` (4 deg-0 gens + 5 deg--1 rels)
  | c (k : Fin 4)                         -- 4 ⟶ 3, deg 0
  | cR (k : Fin 5)                        -- 4 ⟶ 2, deg -1
  -- `α = (M, N) : P → E²(-1)` (`0 = M, 1 = N`; 1 deg-0 gen + 2 deg--1 rels each)
  | mn (which : Fin 2)                    -- 4 ⟶ 1, deg 0
  | mnR (which : Fin 2) (isX : Bool)      -- 4 ⟶ 0, deg -1 (`false = Y`, `true = X`)
  -- `t, g, η : E → H`
  | t                                     -- 5 ⟶ 4, deg 0
  | g                                     -- 5 ⟶ 4, deg 0
  | eta                                   -- 5 ⟶ 4, deg -1 (pin; only in `A`)
  -- `q = (q₀, q₁) : H² → Q` (3 deg-0 gens + 2 deg--1 rels each)
  | q (which : Fin 2) (k : Fin 3)         -- 6 ⟶ 5, deg 0
  | qR (which : Fin 2) (k : Fin 2)        -- 7 ⟶ 5, deg -1
  -- `β = (V, -Z) : H² → Q(-1)` (`0 = V, 1 = Z`; 4 deg-0 gens + 3 deg--1 rels each)
  | vz (which : Fin 2) (k : Fin 4)        -- 6 ⟶ 5, deg 0
  | vzR (which : Fin 2) (k : Fin 3)       -- 7 ⟶ 5, deg -1
  -- Relation 1: `ch = 0` (`P → E(1)`: 3 deg--1 gens + 4 deg--2 syzygies)
  | rel1 (k : Fin 3)                      -- 4 ⟶ 1, deg -1
  | rel1S (k : Fin 4)                     -- 4 ⟶ 0, deg -2
  -- Relation 2: `q₀ta + q₁tb = Vtc` (`R → Q`: 1 deg--1 gen + 1 deg--2 syzygy)
  | rel2                                  -- 6 ⟶ 3, deg -1
  | rel2S                                 -- 7 ⟶ 2, deg -2
  -- Relation 3: `νh = XM` (`P → E`: 2 deg--1 gens + 3 deg--2 syzygies)
  | rel3 (k : Fin 2)                      -- 4 ⟶ 1, deg -1
  | rel3S (k : Fin 3)                     -- 4 ⟶ 0, deg -2
  -- Relation 4: `qtα = βtp` (`P(1) → Q`: 3 deg--1, 2+2 deg--2, 1 deg--3)
  | rel4 (k : Fin 3)                      -- 6 ⟶ 1, deg -1
  | rel4S (k : Fin 2)                     -- 7 ⟶ 1, deg -2
  | rel4U (k : Fin 2)                     -- 6 ⟶ 0, deg -2
  | rel4W                                 -- 7 ⟶ 0, deg -3
  -- Relation 5: `tcι = Ygf^*p₀` (`f^* P → H(1)`: 4 deg--1 gens + 6 deg--2 syzygies)
  | rel5 (k : Fin 4)                      -- 5 ⟶ 1, deg -1
  | rel5S (k : Fin 6)                     -- 5 ⟶ 0, deg -2
  -- Relation 6: `t(a - ν)ι = gρ₀` (`f^* P → H`: 3 deg--1 gens + 5 deg--2 syzygies)
  | rel6 (k : Fin 3)                      -- 5 ⟶ 1, deg -1
  | rel6S (k : Fin 5)                     -- 5 ⟶ 0, deg -2
  -- Relation 7: `q₀tbι + q₁gρ₁ = 0` (`f^* P → Q`: 1+1 deg--1 gens + 2 deg--2 syzygies)
  | rel7_1                                -- 6 ⟶ 1, deg -1
  | rel7_0                                -- 6 ⟶ 0, deg -1
  | rel7S (isX : Bool)                    -- 7 ⟶ 0, deg -2 (`true = s7_X`, `false = s7_Y`)
  deriving DecidableEq

namespace P1Label

/-- Whether a label is the pin `η` (present only in `A`, absent in `A₀`). -/
@[reducible] def isPin : P1Label → Bool
  | .eta => true
  | _ => false

/-- Source vertex `i` of an arrow `i ⟶ j` in `pathAlgebra` (`e_j * α * e_i = α`). -/
@[reducible] def src : P1Label → Fin 8
  | .kron 0 _ => 1
  | .kron 1 _ => 3
  | .kron 2 _ => 7
  | .h1 => 2
  | .h0 => 3
  | .iota1 => 3
  | .iota00 => 2
  | .iota01 => 2
  | .iotaR0 => 3
  | .iotaRX => 3
  | .iotaRY => 3
  | .abv _ _ => 4
  | .abvR _ _ => 4
  | .c _ => 4
  | .cR _ => 4
  | .mn _ => 4
  | .mnR _ _ => 4
  | .t => 5
  | .g => 5
  | .eta => 5
  | .q _ _ => 6
  | .qR _ _ => 7
  | .vz _ _ => 6
  | .vzR _ _ => 7
  | .rel1 _ => 4
  | .rel1S _ => 4
  | .rel2 => 6
  | .rel2S => 7
  | .rel3 _ => 4
  | .rel3S _ => 4
  | .rel4 _ => 6
  | .rel4S _ => 7
  | .rel4U _ => 6
  | .rel4W => 7
  | .rel5 _ => 5
  | .rel5S _ => 5
  | .rel6 _ => 5
  | .rel6S _ => 5
  | .rel7_1 => 6
  | .rel7_0 => 6
  | .rel7S _ => 7

/-- Target vertex `j` of an arrow `i ⟶ j` in `pathAlgebra` (`e_j * α * e_i = α`). -/
@[reducible] def tgt : P1Label → Fin 8
  | .kron 0 _ => 0
  | .kron 1 _ => 2
  | .kron 2 _ => 6
  | .h1 => 1
  | .h0 => 0
  | .iota1 => 1
  | .iota00 => 0
  | .iota01 => 0
  | .iotaR0 => 0
  | .iotaRX => 0
  | .iotaRY => 0
  | .abv _ _ => 3
  | .abvR _ _ => 2
  | .c _ => 3
  | .cR _ => 2
  | .mn _ => 1
  | .mnR _ _ => 0
  | .t => 4
  | .g => 4
  | .eta => 4
  | .q _ _ => 5
  | .qR _ _ => 5
  | .vz _ _ => 5
  | .vzR _ _ => 5
  | .rel1 _ => 1
  | .rel1S _ => 0
  | .rel2 => 3
  | .rel2S => 2
  | .rel3 _ => 1
  | .rel3S _ => 0
  | .rel4 _ => 1
  | .rel4S _ => 1
  | .rel4U _ => 0
  | .rel4W => 0
  | .rel5 _ => 1
  | .rel5S _ => 0
  | .rel6 _ => 1
  | .rel6S _ => 0
  | .rel7_1 => 1
  | .rel7_0 => 0
  | .rel7S _ => 0

/-- Cohomological degree of each arrow label (all in `{-3, -2, -1, 0}`). -/
@[reducible] def deg : P1Label → ℤ
  | .kron _ _ => 0
  | .h1 => 0
  | .h0 => -1
  | .iota1 => 0
  | .iota00 => 0
  | .iota01 => 0
  | .iotaR0 => -1
  | .iotaRX => -1
  | .iotaRY => -1
  | .abv _ _ => 0
  | .abvR _ _ => -1
  | .c _ => 0
  | .cR _ => -1
  | .mn _ => 0
  | .mnR _ _ => -1
  | .t => 0
  | .g => 0
  | .eta => -1
  | .q _ _ => 0
  | .qR _ _ => -1
  | .vz _ _ => 0
  | .vzR _ _ => -1
  | .rel1 _ => -1
  | .rel1S _ => -2
  | .rel2 => -1
  | .rel2S => -2
  | .rel3 _ => -1
  | .rel3S _ => -2
  | .rel4 _ => -1
  | .rel4S _ => -2
  | .rel4U _ => -2
  | .rel4W => -3
  | .rel5 _ => -1
  | .rel5S _ => -2
  | .rel6 _ => -1
  | .rel6S _ => -2
  | .rel7_1 => -1
  | .rel7_0 => -1
  | .rel7S _ => -2

theorem tgt_lt_src (l : P1Label) : l.tgt < l.src := by
  cases l with
  | kron b _ => fin_cases b <;> dsimp [tgt, src] <;> decide
  | _ => dsimp [tgt, src]; decide

theorem deg_nonpos (l : P1Label) : l.deg ≤ 0 := by
  cases l <;> dsimp [deg] <;> decide

theorem deg_ge_neg3 (l : P1Label) : -3 ≤ l.deg := by
  cases l <;> dsimp [deg] <;> decide

/-- Explicit finite enumeration of `P1Label`. -/
def allLabels : List P1Label :=
  (List.finRange 3).flatMap (fun b ↦ [.kron b true, .kron b false]) ++
  [.h1, .h0, .iota1, .iota00, .iota01, .iotaR0, .iotaRX, .iotaRY] ++
  (List.finRange 3).flatMap (fun w ↦ (List.finRange 3).map (fun k ↦ .abv w k)) ++
  (List.finRange 3).flatMap (fun w ↦ (List.finRange 4).map (fun k ↦ .abvR w k)) ++
  (List.finRange 4).map .c ++ (List.finRange 5).map .cR ++
  (List.finRange 2).map .mn ++
  (List.finRange 2).flatMap (fun w ↦ [.mnR w true, .mnR w false]) ++
  [.t, .g, .eta] ++
  (List.finRange 2).flatMap (fun w ↦ (List.finRange 3).map (fun k ↦ .q w k)) ++
  (List.finRange 2).flatMap (fun w ↦ (List.finRange 2).map (fun k ↦ .qR w k)) ++
  (List.finRange 2).flatMap (fun w ↦ (List.finRange 4).map (fun k ↦ .vz w k)) ++
  (List.finRange 2).flatMap (fun w ↦ (List.finRange 3).map (fun k ↦ .vzR w k)) ++
  (List.finRange 3).map .rel1 ++ (List.finRange 4).map .rel1S ++
  [.rel2, .rel2S] ++
  (List.finRange 2).map .rel3 ++ (List.finRange 3).map .rel3S ++
  (List.finRange 3).map .rel4 ++ (List.finRange 2).map .rel4S ++
  (List.finRange 2).map .rel4U ++ [.rel4W] ++
  (List.finRange 4).map .rel5 ++ (List.finRange 6).map .rel5S ++
  (List.finRange 3).map .rel6 ++ (List.finRange 5).map .rel6S ++
  [.rel7_1, .rel7_0, .rel7S true, .rel7S false]

theorem mem_allLabels (l : P1Label) : l ∈ allLabels := by
  cases l with
  | kron b isX =>
    fin_cases b <;> cases isX <;> decide
  | abv w k =>
    fin_cases w <;> fin_cases k <;> decide
  | abvR w k =>
    fin_cases w <;> fin_cases k <;> decide
  | c k => fin_cases k <;> decide
  | cR k => fin_cases k <;> decide
  | mn w => fin_cases w <;> decide
  | mnR w isX => fin_cases w <;> cases isX <;> decide
  | q w k => fin_cases w <;> fin_cases k <;> decide
  | qR w k => fin_cases w <;> fin_cases k <;> decide
  | vz w k => fin_cases w <;> fin_cases k <;> decide
  | vzR w k => fin_cases w <;> fin_cases k <;> decide
  | rel1 k => fin_cases k <;> decide
  | rel1S k => fin_cases k <;> decide
  | rel3 k => fin_cases k <;> decide
  | rel3S k => fin_cases k <;> decide
  | rel4 k => fin_cases k <;> decide
  | rel4S k => fin_cases k <;> decide
  | rel4U k => fin_cases k <;> decide
  | rel5 k => fin_cases k <;> decide
  | rel5S k => fin_cases k <;> decide
  | rel6 k => fin_cases k <;> decide
  | rel6S k => fin_cases k <;> decide
  | rel7S isX => cases isX <;> decide
  | _ => decide

instance : Finite P1Label :=
  Finite.of_surjective (fun i : Fin allLabels.length ↦ allLabels.get i) fun l ↦ by
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp (mem_allLabels l)
    exact ⟨i, hi⟩

end P1Label

/-- Arrows from `i` to `j` in `A₀` (`withPin = false`) or `A` (`withPin = true`). -/
abbrev P1DiagHom (withPin : Bool) (i j : Fin 8) : Type :=
  { l : P1Label // (withPin = true ∨ l.isPin = false) ∧ l.src = i ∧ l.tgt = j }

/-- Quiver structure on `Fin 8` for `A₀` (`withPin = false`) or `A` (`withPin = true`). -/
@[instance_reducible]
def p1DiagQuiver (withPin : Bool) : Quiver.{0} (Fin 8) where
  Hom := P1DiagHom withPin

instance (withPin : Bool) (i j : Fin 8) : Finite (P1DiagHom withPin i j) :=
  Subtype.finite

/-- Semireducible vertex type synonym indexed by `withPin : Bool` so typeclass search
synthesizes `p1DiagQuiver withPin` cleanly without clashing with `Preorder.toQuiver` on `Fin 8`. -/
def P1V (_withPin : Bool) : Type := Fin 8

/-- Embed `Fin 8` into `P1V withPin`. -/
def P1V.of (withPin : Bool) (i : Fin 8) : P1V withPin := i

instance instP1VQuiver (withPin : Bool) : Quiver.{0} (P1V withPin) :=
  p1DiagQuiver withPin

instance instP1VDecEqVert (withPin : Bool) : DecidableEq (P1V withPin) :=
  inferInstanceAs (DecidableEq (Fin 8))

instance instP1VFintype (withPin : Bool) : Fintype (P1V withPin) :=
  inferInstanceAs (Fintype (Fin 8))

instance instP1VOfNat (withPin : Bool) (n : ℕ) : OfNat (P1V withPin) n :=
  inferInstanceAs (OfNat (Fin 8) n)

instance instP1VDecidableEq (withPin : Bool) (i j : P1V withPin) : DecidableEq (i ⟶ j) :=
  inferInstanceAs (DecidableEq (P1DiagHom withPin i j))

/-! ## Section 2: Path-algebra builders and exact differential formulas -/

section Differential

variable (R : Type) [CommRing R] {withPin : Bool}

/-- Construct an arrow in `p1DiagQuiver withPin` from a non-pin label. -/
def mkA (l : P1Label) (hl : l.isPin = false) :
    P1V.of withPin l.src ⟶ P1V.of withPin l.tgt :=
  ⟨l, Or.inr hl, rfl, rfl⟩

/-- Path algebra element `ofArrow` for any non-pin label `l`. -/
def pA (l : P1Label) (hl : l.isPin = false) : pathAlgebra R (P1V withPin) :=
  ofArrow (k := R) (Q := P1V withPin) (mkA (withPin := withPin) l hl)

/-- Degree function on arrows of `p1DiagQuiver withPin`. -/
def p1DiagDeg {i j : P1V withPin} (a : i ⟶ j) : ℤ := a.1.deg

-- Convenient shorthand elements in `pathAlgebra R (P1V withPin)`
abbrev xP : pathAlgebra R (P1V withPin) := pA R (.kron 0 true) rfl
abbrev yP : pathAlgebra R (P1V withPin) := pA R (.kron 0 false) rfl
abbrev xR : pathAlgebra R (P1V withPin) := pA R (.kron 1 true) rfl
abbrev yR : pathAlgebra R (P1V withPin) := pA R (.kron 1 false) rfl
abbrev xQ : pathAlgebra R (P1V withPin) := pA R (.kron 2 true) rfl
abbrev yQ : pathAlgebra R (P1V withPin) := pA R (.kron 2 false) rfl

abbrev ah1 : pathAlgebra R (P1V withPin) := pA R .h1 rfl
abbrev ah0 : pathAlgebra R (P1V withPin) := pA R .h0 rfl
abbrev aiota1 : pathAlgebra R (P1V withPin) := pA R .iota1 rfl
abbrev aiota00 : pathAlgebra R (P1V withPin) := pA R .iota00 rfl
abbrev aiota01 : pathAlgebra R (P1V withPin) := pA R .iota01 rfl
abbrev aiotaR0 : pathAlgebra R (P1V withPin) := pA R .iotaR0 rfl
abbrev aiotaRX : pathAlgebra R (P1V withPin) := pA R .iotaRX rfl
abbrev aiotaRY : pathAlgebra R (P1V withPin) := pA R .iotaRY rfl

abbrev aa (k : Fin 3) : pathAlgebra R (P1V withPin) := pA R (.abv 0 k) rfl
abbrev aaR (k : Fin 4) : pathAlgebra R (P1V withPin) := pA R (.abvR 0 k) rfl
abbrev ab (k : Fin 3) : pathAlgebra R (P1V withPin) := pA R (.abv 1 k) rfl
abbrev abR (k : Fin 4) : pathAlgebra R (P1V withPin) := pA R (.abvR 1 k) rfl
abbrev av (k : Fin 3) : pathAlgebra R (P1V withPin) := pA R (.abv 2 k) rfl
abbrev avR (k : Fin 4) : pathAlgebra R (P1V withPin) := pA R (.abvR 2 k) rfl

abbrev ac (k : Fin 4) : pathAlgebra R (P1V withPin) := pA R (.c k) rfl
abbrev acR (k : Fin 5) : pathAlgebra R (P1V withPin) := pA R (.cR k) rfl

abbrev aM : pathAlgebra R (P1V withPin) := pA R (.mn 0) rfl
abbrev aMR (isX : Bool) : pathAlgebra R (P1V withPin) := pA R (.mnR 0 isX) rfl
abbrev aN : pathAlgebra R (P1V withPin) := pA R (.mn 1) rfl
abbrev aNR (isX : Bool) : pathAlgebra R (P1V withPin) := pA R (.mnR 1 isX) rfl

abbrev at_ : pathAlgebra R (P1V withPin) := pA R .t rfl
abbrev ag : pathAlgebra R (P1V withPin) := pA R .g rfl

abbrev aq0 (k : Fin 3) : pathAlgebra R (P1V withPin) := pA R (.q 0 k) rfl
abbrev aq0R (k : Fin 2) : pathAlgebra R (P1V withPin) := pA R (.qR 0 k) rfl
abbrev aq1 (k : Fin 3) : pathAlgebra R (P1V withPin) := pA R (.q 1 k) rfl
abbrev aq1R (k : Fin 2) : pathAlgebra R (P1V withPin) := pA R (.qR 1 k) rfl

abbrev aV (k : Fin 4) : pathAlgebra R (P1V withPin) := pA R (.vz 0 k) rfl
abbrev aVR (k : Fin 3) : pathAlgebra R (P1V withPin) := pA R (.vzR 0 k) rfl
abbrev aZ (k : Fin 4) : pathAlgebra R (P1V withPin) := pA R (.vz 1 k) rfl
abbrev aZR (k : Fin 3) : pathAlgebra R (P1V withPin) := pA R (.vzR 1 k) rfl

abbrev ar1 (k : Fin 3) : pathAlgebra R (P1V withPin) := pA R (.rel1 k) rfl
abbrev ar2 : pathAlgebra R (P1V withPin) := pA R .rel2 rfl
abbrev ar3 (k : Fin 2) : pathAlgebra R (P1V withPin) := pA R (.rel3 k) rfl
abbrev ar4 (k : Fin 3) : pathAlgebra R (P1V withPin) := pA R (.rel4 k) rfl
abbrev ar4S (k : Fin 2) : pathAlgebra R (P1V withPin) := pA R (.rel4S k) rfl
abbrev ar4U (k : Fin 2) : pathAlgebra R (P1V withPin) := pA R (.rel4U k) rfl
abbrev ar5 (k : Fin 4) : pathAlgebra R (P1V withPin) := pA R (.rel5 k) rfl
abbrev ar6 (k : Fin 3) : pathAlgebra R (P1V withPin) := pA R (.rel6 k) rfl
abbrev ar7_1 : pathAlgebra R (P1V withPin) := pA R .rel7_1 rfl
abbrev ar7_0 : pathAlgebra R (P1V withPin) := pA R .rel7_0 rfl

/-! ### Reusable composite path blocks -/

/-- `p₀ = ah` (`k = 0, 1`) and `p₁ = bh` (`k = 0, 1`) at `4 ⟶ 1` (`P₁ → E`, deg `0`). -/
def pa0 : pathAlgebra R (P1V withPin) := ah1 R * xR R * aa R 0
def pa1 : pathAlgebra R (P1V withPin) := ah1 R * xR R * aa R 1
def pb0 : pathAlgebra R (P1V withPin) := ah1 R * xR R * ab R 0
def pb1 : pathAlgebra R (P1V withPin) := ah1 R * xR R * ab R 1

/-- Syzygies of `p₀ = ah` at `4 ⟶ 0` (deg `-1`):
`d(spa0) = yP * pa0`, `d(spa1) = xP * pa0 - yP * pa1`, `d(spa2) = xP * pa1`. -/
def spa0 : pathAlgebra R (P1V withPin) := ah0 R * aa R 0 + xP R * ah1 R * aaR R 0
def spa1 : pathAlgebra R (P1V withPin) := -(ah0 R * aa R 1) + xP R * ah1 R * aaR R 1
def spa2 : pathAlgebra R (P1V withPin) := -(ah0 R * aa R 2) + xP R * ah1 R * aaR R 2 + yP R * ah1 R * aaR R 3

/-- Syzygies of `p₁ = bh` at `4 ⟶ 0` (deg `-1`). -/
def spb0 : pathAlgebra R (P1V withPin) := ah0 R * ab R 0 + xP R * ah1 R * abR R 0
def spb1 : pathAlgebra R (P1V withPin) := -(ah0 R * ab R 1) + xP R * ah1 R * abR R 1
def spb2 : pathAlgebra R (P1V withPin) := -(ah0 R * ab R 2) + xP R * ah1 R * abR R 2 + yP R * ah1 R * abR R 3

/-- Dot product `φ · s · ψ` for `φ : R → E` (`3` comps) and `ψ : H → Q` (`3` comps), at `6 ⟶ 3`. -/
def dot3 (φ : Fin 3 → pathAlgebra R (P1V withPin)) (s : pathAlgebra R (P1V withPin))
    (ψ : Fin 3 → pathAlgebra R (P1V withPin)) : pathAlgebra R (P1V withPin) :=
  φ 0 * s * ψ 0 + φ 1 * s * ψ 1 + φ 2 * s * ψ 2

/-- Universal telescoping homotopy for `yR * dot3 φ s ψ * xQ - xR * dot3 φ s ψ * yQ` at `7 ⟶ 2`. -/
def tele3 (φ : Fin 3 → pathAlgebra R (P1V withPin)) (φR : Fin 4 → pathAlgebra R (P1V withPin))
    (s : pathAlgebra R (P1V withPin))
    (ψ : Fin 3 → pathAlgebra R (P1V withPin)) (ψR : Fin 2 → pathAlgebra R (P1V withPin)) :
    pathAlgebra R (P1V withPin) :=
  φR 0 * s * ψ 0 * xQ R - φR 3 * s * ψ 2 * yQ R -
    (φR 1 * s * ψ 1 * xQ R + xR R * φ 0 * s * ψR 0) -
    (φR 2 * s * ψ 2 * xQ R + xR R * φ 1 * s * ψR 1)

/-- Dot product `c · s · V` (`4` comps) at `6 ⟶ 3`. -/
def dot4 (φ : Fin 4 → pathAlgebra R (P1V withPin)) (s : pathAlgebra R (P1V withPin))
    (ψ : Fin 4 → pathAlgebra R (P1V withPin)) : pathAlgebra R (P1V withPin) :=
  φ 0 * s * ψ 0 + φ 1 * s * ψ 1 + φ 2 * s * ψ 2 + φ 3 * s * ψ 3

/-- Universal telescoping homotopy for `yR * dot4 φ s ψ * xQ - xR * dot4 φ s ψ * yQ` at `7 ⟶ 2`. -/
def tele4 (φ : Fin 4 → pathAlgebra R (P1V withPin)) (φR : Fin 5 → pathAlgebra R (P1V withPin))
    (s : pathAlgebra R (P1V withPin))
    (ψ : Fin 4 → pathAlgebra R (P1V withPin)) (ψR : Fin 3 → pathAlgebra R (P1V withPin)) :
    pathAlgebra R (P1V withPin) :=
  φR 0 * s * ψ 0 * xQ R - φR 4 * s * ψ 3 * yQ R -
    (φR 1 * s * ψ 1 * xQ R + xR R * φ 0 * s * ψR 0) -
    (φR 2 * s * ψ 2 * xQ R + xR R * φ 1 * s * ψR 1) -
    (φR 3 * s * ψ 3 * xQ R + xR R * φ 2 * s * ψR 2)

/-- Boundary of `rel4 k` (`k : Fin 3`) at `6 ⟶ 1` (deg `0`). -/
def lhs4 (k : Fin 3) : pathAlgebra R (P1V withPin) :=
  (aM R * at_ R * aq0 R k + aN R * at_ R * aq1 R k) -
  (pa0 R * at_ R * aV R k.castSucc + pa1 R * at_ R * aV R k.succ) +
  (pb0 R * at_ R * aZ R k.castSucc + pb1 R * at_ R * aZ R k.succ)

/-- Correction term in `d(rel4S k)` (`k : Fin 2`) at `7 ⟶ 1` (deg `-1`). -/
def corrS4 (k : Fin 2) : pathAlgebra R (P1V withPin) :=
  (aM R * at_ R * aq0R R k + aN R * at_ R * aq1R R k) -
  (pa0 R * at_ R * aVR R k.castSucc + pa1 R * at_ R * aVR R k.succ) +
  (pb0 R * at_ R * aZR R k.castSucc + pb1 R * at_ R * aZR R k.succ)

/-- Correction term in `d(rel4U k)` (`k : Fin 2`) at `6 ⟶ 0` (deg `-1`). -/
def corrU4 (k : Fin 2) : pathAlgebra R (P1V withPin) :=
  (aMR R false * at_ R * aq0 R k.castSucc - aMR R true * at_ R * aq0 R k.succ +
    aNR R false * at_ R * aq1 R k.castSucc - aNR R true * at_ R * aq1 R k.succ) -
  (spa0 R * at_ R * aV R k.castSucc.castSucc - spa1 R * at_ R * aV R k.castSucc.succ -
    spa2 R * at_ R * aV R k.succ.succ) +
  (spb0 R * at_ R * aZ R k.castSucc.castSucc - spb1 R * at_ R * aZ R k.castSucc.succ -
    spb2 R * at_ R * aZ R k.succ.succ)

/-- Correction term in `d(rel4W)` at `7 ⟶ 0` (deg `-2`). -/
def corrW4 : pathAlgebra R (P1V withPin) :=
  (aMR R false * at_ R * aq0R R 0 - aMR R true * at_ R * aq0R R 1 +
    aNR R false * at_ R * aq1R R 0 - aNR R true * at_ R * aq1R R 1) -
  (spa0 R * at_ R * aVR R 0 - spa1 R * at_ R * aVR R 1 - spa2 R * at_ R * aVR R 2) +
  (spb0 R * at_ R * aZR R 0 - spb1 R * at_ R * aZR R 1 - spb2 R * at_ R * aZR R 2)

/-- Boundary of every arrow label in `p1DiagQuiver m.withPin`. -/
def p1LabelBoundary : P1Label → pathAlgebra R (P1V withPin)
  | .kron _ _ => 0
  | .h1 => 0
  | .h0 => yP R * ah1 R * xR R - xP R * ah1 R * yR R
  | .iota1 => 0
  | .iota00 => 0
  | .iota01 => 0
  | .iotaR0 => aiota00 R * xR R - aiota01 R * yR R
  | .iotaRX => aiota01 R * xR R - xP R * aiota1 R
  | .iotaRY => aiota00 R * yR R - yP R * aiota1 R
  | .abv _ _ => 0
  | .abvR w 0 => yR R * pA R (.abv w 0) rfl
  | .abvR w 1 => xR R * pA R (.abv w 0) rfl - yR R * pA R (.abv w 1) rfl
  | .abvR w 2 => xR R * pA R (.abv w 1) rfl - yR R * pA R (.abv w 2) rfl
  | .abvR w 3 => xR R * pA R (.abv w 2) rfl
  | .c _ => 0
  | .cR 0 => yR R * ac R 0
  | .cR 1 => xR R * ac R 0 - yR R * ac R 1
  | .cR 2 => xR R * ac R 1 - yR R * ac R 2
  | .cR 3 => xR R * ac R 2 - yR R * ac R 3
  | .cR 4 => xR R * ac R 3
  | .mn _ => 0
  | .mnR w false => yP R * pA R (.mn w) rfl
  | .mnR w true => xP R * pA R (.mn w) rfl
  | .t => 0
  | .g => 0
  | .eta => ag R - at_ R
  | .q _ _ => 0
  | .qR w 0 => pA R (.q w 0) rfl * yQ R - pA R (.q w 1) rfl * xQ R
  | .qR w 1 => pA R (.q w 1) rfl * yQ R - pA R (.q w 2) rfl * xQ R
  | .vz _ _ => 0
  | .vzR w 0 => pA R (.vz w 0) rfl * yQ R - pA R (.vz w 1) rfl * xQ R
  | .vzR w 1 => pA R (.vz w 1) rfl * yQ R - pA R (.vz w 2) rfl * xQ R
  | .vzR w 2 => pA R (.vz w 2) rfl * yQ R - pA R (.vz w 3) rfl * xQ R
  -- Relation 1: `ch = 0`
  | .rel1 0 => ah1 R * xR R * ac R 0
  | .rel1 1 => ah1 R * xR R * ac R 1
  | .rel1 2 => ah1 R * xR R * ac R 2
  | .rel1S 0 => yP R * ar1 R 0 - (ah0 R * ac R 0 + xP R * ah1 R * acR R 0)
  | .rel1S 1 => xP R * ar1 R 0 - yP R * ar1 R 1 - (-(ah0 R * ac R 1) + xP R * ah1 R * acR R 1)
  | .rel1S 2 => xP R * ar1 R 1 - yP R * ar1 R 2 - (-(ah0 R * ac R 2) + xP R * ah1 R * acR R 2)
  | .rel1S 3 => xP R * ar1 R 2 -
                (-(ah0 R * ac R 3) + xP R * ah1 R * acR R 3 + yP R * ah1 R * acR R 4)
  -- Relation 2: `q₀ta + q₁tb = Vtc`
  | .rel2 => dot3 R (aa R) (at_ R) (aq0 R) + dot3 R (ab R) (at_ R) (aq1 R) -
             dot4 R (ac R) (at_ R) (aV R)
  | .rel2S => yR R * ar2 R * xQ R - xR R * ar2 R * yQ R -
              (tele3 R (aa R) (aaR R) (at_ R) (aq0 R) (aq0R R) +
               tele3 R (ab R) (abR R) (at_ R) (aq1 R) (aq1R R) -
               tele4 R (ac R) (acR R) (at_ R) (aV R) (aVR R))
  -- Relation 3: `νh = XM`
  | .rel3 0 => ah1 R * xR R * av R 0 - aM R
  | .rel3 1 => ah1 R * xR R * av R 1
  | .rel3S 0 => yP R * ar3 R 0 - (ah0 R * av R 0 + xP R * ah1 R * avR R 0 - aMR R false)
  | .rel3S 1 => xP R * ar3 R 0 - yP R * ar3 R 1 -
                (-(ah0 R * av R 1) + xP R * ah1 R * avR R 1 - aMR R true)
  | .rel3S 2 => xP R * ar3 R 1 -
                (-(ah0 R * av R 2) + xP R * ah1 R * avR R 2 + yP R * ah1 R * avR R 3)
  -- Relation 4: `qtα = βtp`
  | .rel4 k => lhs4 R k
  | .rel4S k => ar4 R k.castSucc * yQ R - ar4 R k.succ * xQ R - corrS4 R k
  | .rel4U k => yP R * ar4 R k.castSucc - xP R * ar4 R k.succ - corrU4 R k
  | .rel4W => ar4U R 0 * yQ R - ar4U R 1 * xQ R - yP R * ar4S R 0 + xP R * ar4S R 1 - corrW4 R
  -- Relation 5: `tcι = Ygf^*p₀`
  | .rel5 0 => aiota1 R * ac R 0 * at_ R
  | .rel5 1 => aiota1 R * ac R 1 * at_ R - pa0 R * ag R
  | .rel5 2 => aiota1 R * ac R 2 * at_ R
  | .rel5 3 => aiota1 R * ac R 3 * at_ R - pa1 R * ag R
  | .rel5S 0 => yP R * ar5 R 0 - (-(aiotaRY R * ac R 0 * at_ R) + aiota00 R * acR R 0 * at_ R)
  | .rel5S 1 => yP R * ar5 R 1 -
                (-(aiotaRY R * ac R 1 * at_ R) - aiota00 R * acR R 1 * at_ R +
                 aiotaR0 R * ac R 0 * at_ R + aiota01 R * acR R 0 * at_ R - spa0 R * ag R)
  | .rel5S 2 => xP R * ar5 R 2 -
                (-(aiotaRX R * ac R 2 * at_ R) + aiota01 R * acR R 3 * at_ R -
                 aiotaR0 R * ac R 3 * at_ R + aiota00 R * acR R 4 * at_ R)
  | .rel5S 3 => xP R * ar5 R 3 -
                (-(aiotaRX R * ac R 3 * at_ R) + aiota01 R * acR R 4 * at_ R - spa2 R * ag R)
  | .rel5S 4 => xP R * ar5 R 0 - yP R * ar5 R 2 -
                (-(aiotaRX R * ac R 0 * at_ R) + aiotaRY R * ac R 2 * at_ R +
                 aiota01 R * acR R 1 * at_ R - aiotaR0 R * ac R 1 * at_ R +
                 aiota00 R * acR R 2 * at_ R)
  | .rel5S 5 => xP R * ar5 R 1 - yP R * ar5 R 3 -
                (-(aiotaRX R * ac R 1 * at_ R) + aiotaRY R * ac R 3 * at_ R +
                 aiota01 R * acR R 2 * at_ R - aiotaR0 R * ac R 2 * at_ R +
                 aiota00 R * acR R 3 * at_ R - spa1 R * ag R)
  -- Relation 6: `t(a - ν)ι = gρ₀` where `ρ₀ = f^*p₀ - XY f^*M`
  | .rel6 0 => aiota1 R * (aa R 0 - av R 0) * at_ R - pa0 R * ag R
  | .rel6 1 => aiota1 R * (aa R 1 - av R 1) * at_ R + aM R * ag R
  | .rel6 2 => aiota1 R * (aa R 2 - av R 2) * at_ R - pa1 R * ag R
  | .rel6S 0 => yP R * ar6 R 0 -
                (-(aiotaRY R * (aa R 0 - av R 0) * at_ R) +
                 aiota00 R * (aaR R 0 - avR R 0) * at_ R - spa0 R * ag R)
  | .rel6S 1 => yP R * ar6 R 1 -
                (-(aiotaRY R * (aa R 1 - av R 1) * at_ R) -
                 aiota00 R * (aaR R 1 - avR R 1) * at_ R +
                 aiotaR0 R * (aa R 0 - av R 0) * at_ R +
                 aiota01 R * (aaR R 0 - avR R 0) * at_ R + aMR R false * ag R)
  | .rel6S 2 => xP R * ar6 R 1 -
                (-(aiotaRX R * (aa R 1 - av R 1) * at_ R) +
                 aiota01 R * (aaR R 2 - avR R 2) * at_ R -
                 aiotaR0 R * (aa R 2 - av R 2) * at_ R +
                 aiota00 R * (aaR R 3 - avR R 3) * at_ R + aMR R true * ag R)
  | .rel6S 3 => xP R * ar6 R 2 -
                (-(aiotaRX R * (aa R 2 - av R 2) * at_ R) +
                 aiota01 R * (aaR R 3 - avR R 3) * at_ R - spa2 R * ag R)
  | .rel6S 4 => xP R * ar6 R 0 - yP R * ar6 R 2 -
                (-(aiotaRX R * (aa R 0 - av R 0) * at_ R) +
                 aiotaRY R * (aa R 2 - av R 2) * at_ R +
                 aiota01 R * (aaR R 1 - avR R 1) * at_ R -
                 aiotaR0 R * (aa R 1 - av R 1) * at_ R +
                 aiota00 R * (aaR R 2 - avR R 2) * at_ R - spa1 R * ag R)
  -- Relation 7: `q₀tbι + q₁gρ₁ = 0` where `ρ₁ = f^*p₁ - XY f^*N`
  | .rel7_1 => aiota1 R * dot3 R (ab R) (at_ R) (aq0 R) +
               (pb0 R * ag R * aq1 R 0 - aN R * ag R * aq1 R 1 + pb1 R * ag R * aq1 R 2)
  | .rel7_0 => aiota00 R * xR R * dot3 R (ab R) (at_ R) (aq0 R) +
               xP R * pb0 R * ag R * aq1 R 1
  | .rel7S true => ar7_0 R * xQ R - xP R * ar7_1 R * yQ R -
                   (aiotaR0 R * dot3 R (ab R) (at_ R) (aq0 R) * xQ R +
                    aiota01 R * tele3 R (ab R) (abR R) (at_ R) (aq0 R) (aq0R R) +
                    aiotaRX R * dot3 R (ab R) (at_ R) (aq0 R) * yQ R +
                    (-(xP R * pb0 R * ag R * aq1R R 0) +
                     aNR R true * ag R * aq1 R 1 * yQ R -
                     spb2 R * ag R * aq1 R 2 * yQ R))
  | .rel7S false => ar7_0 R * yQ R - yP R * ar7_1 R * xQ R -
                    (-(aiota00 R * tele3 R (ab R) (abR R) (at_ R) (aq0 R) (aq0R R)) +
                     aiotaRY R * dot3 R (ab R) (at_ R) (aq0 R) * xQ R +
                     (spb1 R * ag R * aq1 R 1 * yQ R +
                      yP R * pb1 R * ag R * aq1R R 1 -
                      spb0 R * ag R * aq1 R 0 * xQ R +
                      aNR R false * ag R * aq1 R 1 * xQ R))

/-- Arrow boundary map for `QuiverDGData`. -/
def p1DiagBoundary {i j : P1V withPin} (a : i ⟶ j) : pathAlgebra R (P1V withPin) :=
  p1LabelBoundary R a.1

/-! ## Section 3: Endpoint, degree, and `d² = 0` verification -/

/-- Combined endpoint and grading specification for elements of `pathAlgebra R (P1V withPin)`. -/
structure HasSpec (j i : P1V withPin) (d : ℤ) (x : pathAlgebra R (P1V withPin)) : Prop where
  left : vertexIdempotent R j * x = x
  right : x * vertexIdempotent R i = x
  deg : x ∈ gradeBy R (p1DiagDeg (withPin := withPin)) d

namespace HasSpec

lemma zero {j i : P1V withPin} {d : ℤ} : HasSpec R j i d (0 : pathAlgebra R (P1V withPin)) :=
  ⟨mul_zero _, zero_mul _, zero_mem _⟩

lemma ofLabel (l : P1Label) (hl : l.isPin = false) :
    HasSpec (withPin := withPin) R (P1V.of withPin l.tgt) (P1V.of withPin l.src) l.deg (pA R l hl) :=
  ⟨vertexIdempotent_mul_ofArrow_self (k := R) (mkA (withPin := withPin) l hl),
   ofArrow_mul_vertexIdempotent_self (k := R) (mkA (withPin := withPin) l hl),
   ofArrow_mem_gradeBy (k := R) (p1DiagDeg (withPin := withPin)) (mkA (withPin := withPin) l hl)⟩

section Ops
variable {R : Type} [CommRing R]

lemma add {j i : P1V withPin} {d : ℤ} {x y : pathAlgebra R (P1V withPin)}
    (hx : HasSpec R j i d x) (hy : HasSpec R j i d y) : HasSpec R j i d (x + y) :=
  ⟨by rw [mul_add, hx.left, hy.left],
   by rw [add_mul, hx.right, hy.right],
   add_mem hx.deg hy.deg⟩

lemma neg {j i : P1V withPin} {d : ℤ} {x : pathAlgebra R (P1V withPin)}
    (hx : HasSpec R j i d x) : HasSpec R j i d (-x) :=
  ⟨by rw [mul_neg, hx.left],
   by rw [neg_mul, hx.right],
   neg_mem hx.deg⟩

lemma sub {j i : P1V withPin} {d : ℤ} {x y : pathAlgebra R (P1V withPin)}
    (hx : HasSpec R j i d x) (hy : HasSpec R j i d y) : HasSpec R j i d (x - y) :=
  ⟨by rw [mul_sub, hx.left, hy.left],
   by rw [sub_mul, hx.right, hy.right],
   sub_mem hx.deg hy.deg⟩

lemma mul {j k i : P1V withPin} {d₁ d₂ : ℤ} {x y : pathAlgebra R (P1V withPin)}
    (hx : HasSpec R j k d₁ x) (hy : HasSpec R k i d₂ y) :
    HasSpec R j i (d₁ + d₂) (x * y) :=
  ⟨by rw [← mul_assoc, hx.left],
   by rw [mul_assoc, hy.right],
   SetLike.mul_mem_graded hx.deg hy.deg⟩

end Ops

end HasSpec

-- Block `HasSpec` lemmas
private lemma spec_pa0 : HasSpec (withPin := withPin) R 1 4 0 (pa0 R) :=
  ((HasSpec.ofLabel R .h1 rfl).mul (HasSpec.ofLabel R (.kron 1 true) rfl)).mul (HasSpec.ofLabel R (.abv 0 0) rfl)

private lemma spec_pa1 : HasSpec (withPin := withPin) R 1 4 0 (pa1 R) :=
  ((HasSpec.ofLabel R .h1 rfl).mul (HasSpec.ofLabel R (.kron 1 true) rfl)).mul (HasSpec.ofLabel R (.abv 0 1) rfl)

private lemma spec_pb0 : HasSpec (withPin := withPin) R 1 4 0 (pb0 R) :=
  ((HasSpec.ofLabel R .h1 rfl).mul (HasSpec.ofLabel R (.kron 1 true) rfl)).mul (HasSpec.ofLabel R (.abv 1 0) rfl)

private lemma spec_pb1 : HasSpec (withPin := withPin) R 1 4 0 (pb1 R) :=
  ((HasSpec.ofLabel R .h1 rfl).mul (HasSpec.ofLabel R (.kron 1 true) rfl)).mul (HasSpec.ofLabel R (.abv 1 1) rfl)

private lemma spec_spa0 : HasSpec (withPin := withPin) R 0 4 (-1) (spa0 R) :=
  ((HasSpec.ofLabel R .h0 rfl).mul (HasSpec.ofLabel R (.abv 0 0) rfl)).add
    (((HasSpec.ofLabel R (.kron 0 true) rfl).mul (HasSpec.ofLabel R .h1 rfl)).mul (HasSpec.ofLabel R (.abvR 0 0) rfl))

private lemma spec_spa1 : HasSpec (withPin := withPin) R 0 4 (-1) (spa1 R) :=
  (((HasSpec.ofLabel R .h0 rfl).mul (HasSpec.ofLabel R (.abv 0 1) rfl)).neg).add
    (((HasSpec.ofLabel R (.kron 0 true) rfl).mul (HasSpec.ofLabel R .h1 rfl)).mul (HasSpec.ofLabel R (.abvR 0 1) rfl))

private lemma spec_spa2 : HasSpec (withPin := withPin) R 0 4 (-1) (spa2 R) :=
  ((((HasSpec.ofLabel R .h0 rfl).mul (HasSpec.ofLabel R (.abv 0 2) rfl)).neg).add
    (((HasSpec.ofLabel R (.kron 0 true) rfl).mul (HasSpec.ofLabel R .h1 rfl)).mul (HasSpec.ofLabel R (.abvR 0 2) rfl))).add
    (((HasSpec.ofLabel R (.kron 0 false) rfl).mul (HasSpec.ofLabel R .h1 rfl)).mul (HasSpec.ofLabel R (.abvR 0 3) rfl))

private lemma spec_spb0 : HasSpec (withPin := withPin) R 0 4 (-1) (spb0 R) :=
  ((HasSpec.ofLabel R .h0 rfl).mul (HasSpec.ofLabel R (.abv 1 0) rfl)).add
    (((HasSpec.ofLabel R (.kron 0 true) rfl).mul (HasSpec.ofLabel R .h1 rfl)).mul (HasSpec.ofLabel R (.abvR 1 0) rfl))

private lemma spec_spb1 : HasSpec (withPin := withPin) R 0 4 (-1) (spb1 R) :=
  (((HasSpec.ofLabel R .h0 rfl).mul (HasSpec.ofLabel R (.abv 1 1) rfl)).neg).add
    (((HasSpec.ofLabel R (.kron 0 true) rfl).mul (HasSpec.ofLabel R .h1 rfl)).mul (HasSpec.ofLabel R (.abvR 1 1) rfl))

private lemma spec_spb2 : HasSpec (withPin := withPin) R 0 4 (-1) (spb2 R) :=
  ((((HasSpec.ofLabel R .h0 rfl).mul (HasSpec.ofLabel R (.abv 1 2) rfl)).neg).add
    (((HasSpec.ofLabel R (.kron 0 true) rfl).mul (HasSpec.ofLabel R .h1 rfl)).mul (HasSpec.ofLabel R (.abvR 1 2) rfl))).add
    (((HasSpec.ofLabel R (.kron 0 false) rfl).mul (HasSpec.ofLabel R .h1 rfl)).mul (HasSpec.ofLabel R (.abvR 1 3) rfl))

private lemma spec_dot3 {φ ψ : Fin 3 → pathAlgebra R (P1V withPin)} {s : pathAlgebra R (P1V withPin)}
    (hφ : ∀ k, HasSpec R 3 4 0 (φ k)) (hs : HasSpec R 4 5 0 s)
    (hψ : ∀ k, HasSpec R 5 6 0 (ψ k)) : HasSpec R 3 6 0 (dot3 R φ s ψ) :=
  (((hφ 0).mul hs).mul (hψ 0)).add (((hφ 1).mul hs).mul (hψ 1)) |>.add (((hφ 2).mul hs).mul (hψ 2))

private lemma spec_tele3 {φ : Fin 3 → pathAlgebra R (P1V withPin)} {φR : Fin 4 → pathAlgebra R (P1V withPin)}
    {s : pathAlgebra R (P1V withPin)} {ψ : Fin 3 → pathAlgebra R (P1V withPin)} {ψR : Fin 2 → pathAlgebra R (P1V withPin)}
    (hφ : ∀ k, HasSpec R 3 4 0 (φ k)) (hφR : ∀ k, HasSpec R 2 4 (-1) (φR k))
    (hs : HasSpec R 4 5 0 s)
    (hψ : ∀ k, HasSpec R 5 6 0 (ψ k)) (hψR : ∀ k, HasSpec R 5 7 (-1) (ψR k)) :
    HasSpec R 2 7 (-1) (tele3 R φ φR s ψ ψR) := by
  have hxR := HasSpec.ofLabel (withPin := withPin) R (.kron 1 true) rfl
  have hxQ := HasSpec.ofLabel (withPin := withPin) R (.kron 2 true) rfl
  have hyQ := HasSpec.ofLabel (withPin := withPin) R (.kron 2 false) rfl
  refine ((((((hφR 0).mul hs).mul (hψ 0)).mul hxQ).sub
      ((((hφR 3).mul hs).mul (hψ 2)).mul hyQ)).sub
      (((((hφR 1).mul hs).mul (hψ 1)).mul hxQ).add (((hxR.mul (hφ 0)).mul hs).mul (hψR 0)))).sub
      (((((hφR 2).mul hs).mul (hψ 2)).mul hxQ).add (((hxR.mul (hφ 1)).mul hs).mul (hψR 1)))

private lemma spec_dot4 {φ ψ : Fin 4 → pathAlgebra R (P1V withPin)} {s : pathAlgebra R (P1V withPin)}
    (hφ : ∀ k, HasSpec R 3 4 0 (φ k)) (hs : HasSpec R 4 5 0 s)
    (hψ : ∀ k, HasSpec R 5 6 0 (ψ k)) : HasSpec R 3 6 0 (dot4 R φ s ψ) :=
  ((((hφ 0).mul hs).mul (hψ 0)).add (((hφ 1).mul hs).mul (hψ 1))
    |>.add (((hφ 2).mul hs).mul (hψ 2))).add (((hφ 3).mul hs).mul (hψ 3))

private lemma spec_tele4 {φ : Fin 4 → pathAlgebra R (P1V withPin)} {φR : Fin 5 → pathAlgebra R (P1V withPin)}
    {s : pathAlgebra R (P1V withPin)} {ψ : Fin 4 → pathAlgebra R (P1V withPin)} {ψR : Fin 3 → pathAlgebra R (P1V withPin)}
    (hφ : ∀ k, HasSpec R 3 4 0 (φ k)) (hφR : ∀ k, HasSpec R 2 4 (-1) (φR k))
    (hs : HasSpec R 4 5 0 s)
    (hψ : ∀ k, HasSpec R 5 6 0 (ψ k)) (hψR : ∀ k, HasSpec R 5 7 (-1) (ψR k)) :
    HasSpec R 2 7 (-1) (tele4 R φ φR s ψ ψR) := by
  have hxR := HasSpec.ofLabel (withPin := withPin) R (.kron 1 true) rfl
  have hxQ := HasSpec.ofLabel (withPin := withPin) R (.kron 2 true) rfl
  have hyQ := HasSpec.ofLabel (withPin := withPin) R (.kron 2 false) rfl
  refine (((((((hφR 0).mul hs).mul (hψ 0)).mul hxQ).sub
      ((((hφR 4).mul hs).mul (hψ 3)).mul hyQ)).sub
      (((((hφR 1).mul hs).mul (hψ 1)).mul hxQ).add (((hxR.mul (hφ 0)).mul hs).mul (hψR 0)))).sub
      (((((hφR 2).mul hs).mul (hψ 2)).mul hxQ).add (((hxR.mul (hφ 1)).mul hs).mul (hψR 1)))).sub
      (((((hφR 3).mul hs).mul (hψ 3)).mul hxQ).add (((hxR.mul (hφ 2)).mul hs).mul (hψR 2)))

private lemma spec_lhs4 (k : Fin 3) : HasSpec (withPin := withPin) R 1 6 0 (lhs4 R k) := by
  have ht := HasSpec.ofLabel (withPin := withPin) R .t rfl
  refine ((((HasSpec.ofLabel R (.mn 0) rfl).mul ht).mul (HasSpec.ofLabel R (.q 0 k) rfl)).add
      (((HasSpec.ofLabel R (.mn 1) rfl).mul ht).mul (HasSpec.ofLabel R (.q 1 k) rfl))).sub
      ((((spec_pa0 R).mul ht).mul (HasSpec.ofLabel R (.vz 0 k.castSucc) rfl)).add
       (((spec_pa1 R).mul ht).mul (HasSpec.ofLabel R (.vz 0 k.succ) rfl))) |>.add
      ((((spec_pb0 R).mul ht).mul (HasSpec.ofLabel R (.vz 1 k.castSucc) rfl)).add
       (((spec_pb1 R).mul ht).mul (HasSpec.ofLabel R (.vz 1 k.succ) rfl)))

private lemma spec_corrS4 (k : Fin 2) : HasSpec (withPin := withPin) R 1 7 (-1) (corrS4 R k) := by
  have ht := HasSpec.ofLabel (withPin := withPin) R .t rfl
  refine ((((HasSpec.ofLabel R (.mn 0) rfl).mul ht).mul (HasSpec.ofLabel R (.qR 0 k) rfl)).add
      (((HasSpec.ofLabel R (.mn 1) rfl).mul ht).mul (HasSpec.ofLabel R (.qR 1 k) rfl))).sub
      ((((spec_pa0 R).mul ht).mul (HasSpec.ofLabel R (.vzR 0 k.castSucc) rfl)).add
       (((spec_pa1 R).mul ht).mul (HasSpec.ofLabel R (.vzR 0 k.succ) rfl))) |>.add
      ((((spec_pb0 R).mul ht).mul (HasSpec.ofLabel R (.vzR 1 k.castSucc) rfl)).add
       (((spec_pb1 R).mul ht).mul (HasSpec.ofLabel R (.vzR 1 k.succ) rfl)))

private lemma spec_corrU4 (k : Fin 2) : HasSpec (withPin := withPin) R 0 6 (-1) (corrU4 R k) := by
  have ht := HasSpec.ofLabel (withPin := withPin) R .t rfl
  refine ((((((HasSpec.ofLabel R (.mnR 0 false) rfl).mul ht).mul
        (HasSpec.ofLabel R (.q 0 k.castSucc) rfl)).sub
      (((HasSpec.ofLabel R (.mnR 0 true) rfl).mul ht).mul
        (HasSpec.ofLabel R (.q 0 k.succ) rfl))).add
      (((HasSpec.ofLabel R (.mnR 1 false) rfl).mul ht).mul
        (HasSpec.ofLabel R (.q 1 k.castSucc) rfl))).sub
      (((HasSpec.ofLabel R (.mnR 1 true) rfl).mul ht).mul
        (HasSpec.ofLabel R (.q 1 k.succ) rfl))).sub
      (((((spec_spa0 R).mul ht).mul (HasSpec.ofLabel R (.vz 0 k.castSucc.castSucc) rfl)).sub
        (((spec_spa1 R).mul ht).mul (HasSpec.ofLabel R (.vz 0 k.castSucc.succ) rfl))).sub
        (((spec_spa2 R).mul ht).mul (HasSpec.ofLabel R (.vz 0 k.succ.succ) rfl))) |>.add
      (((((spec_spb0 R).mul ht).mul (HasSpec.ofLabel R (.vz 1 k.castSucc.castSucc) rfl)).sub
        (((spec_spb1 R).mul ht).mul (HasSpec.ofLabel R (.vz 1 k.castSucc.succ) rfl))).sub
        (((spec_spb2 R).mul ht).mul (HasSpec.ofLabel R (.vz 1 k.succ.succ) rfl)))

private lemma spec_corrW4 : HasSpec (withPin := withPin) R 0 7 (-2) (corrW4 R) := by
  have ht := HasSpec.ofLabel (withPin := withPin) R .t rfl
  refine ((((((HasSpec.ofLabel R (.mnR 0 false) rfl).mul ht).mul (HasSpec.ofLabel R (.qR 0 0) rfl)).sub
      (((HasSpec.ofLabel R (.mnR 0 true) rfl).mul ht).mul (HasSpec.ofLabel R (.qR 0 1) rfl))).add
      (((HasSpec.ofLabel R (.mnR 1 false) rfl).mul ht).mul (HasSpec.ofLabel R (.qR 1 0) rfl))).sub
      (((HasSpec.ofLabel R (.mnR 1 true) rfl).mul ht).mul (HasSpec.ofLabel R (.qR 1 1) rfl))).sub
      (((((spec_spa0 R).mul ht).mul (HasSpec.ofLabel R (.vzR 0 0) rfl)).sub
        (((spec_spa1 R).mul ht).mul (HasSpec.ofLabel R (.vzR 0 1) rfl))).sub
        (((spec_spa2 R).mul ht).mul (HasSpec.ofLabel R (.vzR 0 2) rfl))) |>.add
      (((((spec_spb0 R).mul ht).mul (HasSpec.ofLabel R (.vzR 1 0) rfl)).sub
        (((spec_spb1 R).mul ht).mul (HasSpec.ofLabel R (.vzR 1 1) rfl))).sub
        (((spec_spb2 R).mul ht).mul (HasSpec.ofLabel R (.vzR 1 2) rfl)))

/-- Every arrow boundary satisfies its endpoint and degree specification. -/
theorem p1LabelBoundary_spec (l : P1Label) :
    HasSpec (withPin := withPin) R (P1V.of withPin l.tgt) (P1V.of withPin l.src) (l.deg + 1)
      (p1LabelBoundary R l) := by
  have hxP := HasSpec.ofLabel (withPin := withPin) R (.kron 0 true) rfl
  have hyP := HasSpec.ofLabel (withPin := withPin) R (.kron 0 false) rfl
  have hxR := HasSpec.ofLabel (withPin := withPin) R (.kron 1 true) rfl
  have hyR := HasSpec.ofLabel (withPin := withPin) R (.kron 1 false) rfl
  have hxQ := HasSpec.ofLabel (withPin := withPin) R (.kron 2 true) rfl
  have hyQ := HasSpec.ofLabel (withPin := withPin) R (.kron 2 false) rfl
  have hh1 := HasSpec.ofLabel (withPin := withPin) R .h1 rfl
  have hh0 := HasSpec.ofLabel (withPin := withPin) R .h0 rfl
  have hi1 := HasSpec.ofLabel (withPin := withPin) R .iota1 rfl
  have hi00 := HasSpec.ofLabel (withPin := withPin) R .iota00 rfl
  have hi01 := HasSpec.ofLabel (withPin := withPin) R .iota01 rfl
  have hiR0 := HasSpec.ofLabel (withPin := withPin) R .iotaR0 rfl
  have hiRX := HasSpec.ofLabel (withPin := withPin) R .iotaRX rfl
  have hiRY := HasSpec.ofLabel (withPin := withPin) R .iotaRY rfl
  have ht := HasSpec.ofLabel (withPin := withPin) R .t rfl
  have hg := HasSpec.ofLabel (withPin := withPin) R .g rfl
  have hM := HasSpec.ofLabel (withPin := withPin) R (.mn 0) rfl
  have hN := HasSpec.ofLabel (withPin := withPin) R (.mn 1) rfl
  have ha : ∀ k, HasSpec (withPin := withPin) R 3 4 0 (aa R k) := fun k ↦ HasSpec.ofLabel R (.abv 0 k) rfl
  have haR : ∀ k, HasSpec (withPin := withPin) R 2 4 (-1) (aaR R k) := fun k ↦ HasSpec.ofLabel R (.abvR 0 k) rfl
  have hb : ∀ k, HasSpec (withPin := withPin) R 3 4 0 (ab R k) := fun k ↦ HasSpec.ofLabel R (.abv 1 k) rfl
  have hbR : ∀ k, HasSpec (withPin := withPin) R 2 4 (-1) (abR R k) := fun k ↦ HasSpec.ofLabel R (.abvR 1 k) rfl
  have hv : ∀ k, HasSpec (withPin := withPin) R 3 4 0 (av R k) := fun k ↦ HasSpec.ofLabel R (.abv 2 k) rfl
  have hvR : ∀ k, HasSpec (withPin := withPin) R 2 4 (-1) (avR R k) := fun k ↦ HasSpec.ofLabel R (.abvR 2 k) rfl
  have hc : ∀ k, HasSpec (withPin := withPin) R 3 4 0 (ac R k) := fun k ↦ HasSpec.ofLabel R (.c k) rfl
  have hcR : ∀ k, HasSpec (withPin := withPin) R 2 4 (-1) (acR R k) := fun k ↦ HasSpec.ofLabel R (.cR k) rfl
  have hq0 : ∀ k, HasSpec (withPin := withPin) R 5 6 0 (aq0 R k) := fun k ↦ HasSpec.ofLabel R (.q 0 k) rfl
  have hq0R : ∀ k, HasSpec (withPin := withPin) R 5 7 (-1) (aq0R R k) := fun k ↦ HasSpec.ofLabel R (.qR 0 k) rfl
  have hq1 : ∀ k, HasSpec (withPin := withPin) R 5 6 0 (aq1 R k) := fun k ↦ HasSpec.ofLabel R (.q 1 k) rfl
  have hq1R : ∀ k, HasSpec (withPin := withPin) R 5 7 (-1) (aq1R R k) := fun k ↦ HasSpec.ofLabel R (.qR 1 k) rfl
  have hV : ∀ k, HasSpec (withPin := withPin) R 5 6 0 (aV R k) := fun k ↦ HasSpec.ofLabel R (.vz 0 k) rfl
  have hVR : ∀ k, HasSpec (withPin := withPin) R 5 7 (-1) (aVR R k) := fun k ↦ HasSpec.ofLabel R (.vzR 0 k) rfl
  cases l with
  | kron b isX => exact HasSpec.zero R
  | h1 => exact HasSpec.zero R
  | h0 => exact ((hyP.mul hh1).mul hxR).sub ((hxP.mul hh1).mul hyR)
  | iota1 => exact HasSpec.zero R
  | iota00 => exact HasSpec.zero R
  | iota01 => exact HasSpec.zero R
  | iotaR0 => exact (hi00.mul hxR).sub (hi01.mul hyR)
  | iotaRX => exact (hi01.mul hxR).sub (hxP.mul hi1)
  | iotaRY => exact (hi00.mul hyR).sub (hyP.mul hi1)
  | abv _ _ => exact HasSpec.zero R
  | abvR w k =>
    fin_cases k
    · exact hyR.mul (HasSpec.ofLabel R (.abv w 0) rfl)
    · exact (hxR.mul (HasSpec.ofLabel R (.abv w 0) rfl)).sub (hyR.mul (HasSpec.ofLabel R (.abv w 1) rfl))
    · exact (hxR.mul (HasSpec.ofLabel R (.abv w 1) rfl)).sub (hyR.mul (HasSpec.ofLabel R (.abv w 2) rfl))
    · exact hxR.mul (HasSpec.ofLabel R (.abv w 2) rfl)
  | c _ => exact HasSpec.zero R
  | cR k =>
    fin_cases k
    · exact hyR.mul (hc 0)
    · exact (hxR.mul (hc 0)).sub (hyR.mul (hc 1))
    · exact (hxR.mul (hc 1)).sub (hyR.mul (hc 2))
    · exact (hxR.mul (hc 2)).sub (hyR.mul (hc 3))
    · exact hxR.mul (hc 3)
  | mn _ => exact HasSpec.zero R
  | mnR w isX =>
    cases isX
    · exact hyP.mul (HasSpec.ofLabel R (.mn w) rfl)
    · exact hxP.mul (HasSpec.ofLabel R (.mn w) rfl)
  | t => exact HasSpec.zero R
  | g => exact HasSpec.zero R
  | eta => exact hg.sub ht
  | q _ _ => exact HasSpec.zero R
  | qR w k =>
    fin_cases k
    · exact ((HasSpec.ofLabel R (.q w 0) rfl).mul hyQ).sub ((HasSpec.ofLabel R (.q w 1) rfl).mul hxQ)
    · exact ((HasSpec.ofLabel R (.q w 1) rfl).mul hyQ).sub ((HasSpec.ofLabel R (.q w 2) rfl).mul hxQ)
  | vz _ _ => exact HasSpec.zero R
  | vzR w k =>
    fin_cases k
    · exact ((HasSpec.ofLabel R (.vz w 0) rfl).mul hyQ).sub ((HasSpec.ofLabel R (.vz w 1) rfl).mul hxQ)
    · exact ((HasSpec.ofLabel R (.vz w 1) rfl).mul hyQ).sub ((HasSpec.ofLabel R (.vz w 2) rfl).mul hxQ)
    · exact ((HasSpec.ofLabel R (.vz w 2) rfl).mul hyQ).sub ((HasSpec.ofLabel R (.vz w 3) rfl).mul hxQ)
  | rel1 k =>
    fin_cases k
    · exact (hh1.mul hxR).mul (hc 0)
    · exact (hh1.mul hxR).mul (hc 1)
    · exact (hh1.mul hxR).mul (hc 2)
  | rel1S k =>
    fin_cases k
    · exact (hyP.mul (HasSpec.ofLabel R (.rel1 0) rfl)).sub
        ((hh0.mul (hc 0)).add ((hxP.mul hh1).mul (hcR 0)))
    · exact ((hxP.mul (HasSpec.ofLabel R (.rel1 0) rfl)).sub
        (hyP.mul (HasSpec.ofLabel R (.rel1 1) rfl))).sub
        (((hh0.mul (hc 1)).neg).add ((hxP.mul hh1).mul (hcR 1)))
    · exact ((hxP.mul (HasSpec.ofLabel R (.rel1 1) rfl)).sub
        (hyP.mul (HasSpec.ofLabel R (.rel1 2) rfl))).sub
        (((hh0.mul (hc 2)).neg).add ((hxP.mul hh1).mul (hcR 2)))
    · exact (hxP.mul (HasSpec.ofLabel R (.rel1 2) rfl)).sub
        ((((hh0.mul (hc 3)).neg).add ((hxP.mul hh1).mul (hcR 3))).add ((hyP.mul hh1).mul (hcR 4)))
  | rel2 =>
    exact ((spec_dot3 R ha ht hq0).add (spec_dot3 R hb ht hq1)).sub (spec_dot4 R hc ht hV)
  | rel2S =>
    have hr2 := HasSpec.ofLabel (withPin := withPin) R .rel2 rfl
    exact (((hyR.mul hr2).mul hxQ).sub ((hxR.mul hr2).mul hyQ)).sub
      (((spec_tele3 R ha haR ht hq0 hq0R).add (spec_tele3 R hb hbR ht hq1 hq1R)).sub
        (spec_tele4 R hc hcR ht hV hVR))
  | rel3 k =>
    fin_cases k
    · exact ((hh1.mul hxR).mul (hv 0)).sub hM
    · exact (hh1.mul hxR).mul (hv 1)
  | rel3S k =>
    fin_cases k
    · exact (hyP.mul (HasSpec.ofLabel R (.rel3 0) rfl)).sub
        (((hh0.mul (hv 0)).add ((hxP.mul hh1).mul (hvR 0))).sub (HasSpec.ofLabel R (.mnR 0 false) rfl))
    · exact ((hxP.mul (HasSpec.ofLabel R (.rel3 0) rfl)).sub
        (hyP.mul (HasSpec.ofLabel R (.rel3 1) rfl))).sub
        ((((hh0.mul (hv 1)).neg).add ((hxP.mul hh1).mul (hvR 1))).sub (HasSpec.ofLabel R (.mnR 0 true) rfl))
    · exact (hxP.mul (HasSpec.ofLabel R (.rel3 1) rfl)).sub
        ((((hh0.mul (hv 2)).neg).add ((hxP.mul hh1).mul (hvR 2))).add ((hyP.mul hh1).mul (hvR 3)))
  | rel4 k => exact spec_lhs4 R k
  | rel4S k =>
    exact (((HasSpec.ofLabel R (.rel4 k.castSucc) rfl).mul hyQ).sub
      ((HasSpec.ofLabel R (.rel4 k.succ) rfl).mul hxQ)).sub (spec_corrS4 R k)
  | rel4U k =>
    exact ((hyP.mul (HasSpec.ofLabel R (.rel4 k.castSucc) rfl)).sub
      (hxP.mul (HasSpec.ofLabel R (.rel4 k.succ) rfl))).sub (spec_corrU4 R k)
  | rel4W =>
    exact (((((HasSpec.ofLabel R (.rel4U 0) rfl).mul hyQ).sub
        ((HasSpec.ofLabel R (.rel4U 1) rfl).mul hxQ)).sub
        (hyP.mul (HasSpec.ofLabel R (.rel4S 0) rfl))).add
        (hxP.mul (HasSpec.ofLabel R (.rel4S 1) rfl))).sub (spec_corrW4 R)
  | rel5 k =>
    fin_cases k
    · exact (hi1.mul (hc 0)).mul ht
    · exact ((hi1.mul (hc 1)).mul ht).sub ((spec_pa0 R).mul hg)
    · exact (hi1.mul (hc 2)).mul ht
    · exact ((hi1.mul (hc 3)).mul ht).sub ((spec_pa1 R).mul hg)
  | rel5S k =>
    fin_cases k
    · exact (hyP.mul (HasSpec.ofLabel R (.rel5 0) rfl)).sub
        ((((hiRY.mul (hc 0)).mul ht).neg).add ((hi00.mul (hcR 0)).mul ht))
    · exact (hyP.mul (HasSpec.ofLabel R (.rel5 1) rfl)).sub
        (((((((hiRY.mul (hc 1)).mul ht).neg).sub ((hi00.mul (hcR 1)).mul ht)).add
          ((hiR0.mul (hc 0)).mul ht)).add ((hi01.mul (hcR 0)).mul ht)).sub ((spec_spa0 R).mul hg))
    · exact (hxP.mul (HasSpec.ofLabel R (.rel5 2) rfl)).sub
        ((((((hiRX.mul (hc 2)).mul ht).neg).add ((hi01.mul (hcR 3)).mul ht)).sub
          ((hiR0.mul (hc 3)).mul ht)).add ((hi00.mul (hcR 4)).mul ht))
    · exact (hxP.mul (HasSpec.ofLabel R (.rel5 3) rfl)).sub
        (((((hiRX.mul (hc 3)).mul ht).neg).add ((hi01.mul (hcR 4)).mul ht)).sub ((spec_spa2 R).mul hg))
    · exact ((hxP.mul (HasSpec.ofLabel R (.rel5 0) rfl)).sub
        (hyP.mul (HasSpec.ofLabel R (.rel5 2) rfl))).sub
        (((((((hiRX.mul (hc 0)).mul ht).neg).add ((hiRY.mul (hc 2)).mul ht)).add
          ((hi01.mul (hcR 1)).mul ht)).sub ((hiR0.mul (hc 1)).mul ht)).add ((hi00.mul (hcR 2)).mul ht))
    · exact ((hxP.mul (HasSpec.ofLabel R (.rel5 1) rfl)).sub
        (hyP.mul (HasSpec.ofLabel R (.rel5 3) rfl))).sub
        ((((((((hiRX.mul (hc 1)).mul ht).neg).add ((hiRY.mul (hc 3)).mul ht)).add
          ((hi01.mul (hcR 2)).mul ht)).sub ((hiR0.mul (hc 2)).mul ht)).add
          ((hi00.mul (hcR 3)).mul ht)).sub ((spec_spa1 R).mul hg))
  | rel6 k =>
    fin_cases k
    · exact ((hi1.mul ((ha 0).sub (hv 0))).mul ht).sub ((spec_pa0 R).mul hg)
    · exact ((hi1.mul ((ha 1).sub (hv 1))).mul ht).add (hM.mul hg)
    · exact ((hi1.mul ((ha 2).sub (hv 2))).mul ht).sub ((spec_pa1 R).mul hg)
  | rel6S k =>
    fin_cases k
    · exact (hyP.mul (HasSpec.ofLabel R (.rel6 0) rfl)).sub
        (((((hiRY.mul ((ha 0).sub (hv 0))).mul ht).neg).add
          ((hi00.mul ((haR 0).sub (hvR 0))).mul ht)).sub ((spec_spa0 R).mul hg))
    · exact (hyP.mul (HasSpec.ofLabel R (.rel6 1) rfl)).sub
        (((((((hiRY.mul ((ha 1).sub (hv 1))).mul ht).neg).sub
          ((hi00.mul ((haR 1).sub (hvR 1))).mul ht)).add
          ((hiR0.mul ((ha 0).sub (hv 0))).mul ht)).add
          ((hi01.mul ((haR 0).sub (hvR 0))).mul ht)).add
          ((HasSpec.ofLabel R (.mnR 0 false) rfl).mul hg))
    · exact (hxP.mul (HasSpec.ofLabel R (.rel6 1) rfl)).sub
        (((((((hiRX.mul ((ha 1).sub (hv 1))).mul ht).neg).add
          ((hi01.mul ((haR 2).sub (hvR 2))).mul ht)).sub
          ((hiR0.mul ((ha 2).sub (hv 2))).mul ht)).add
          ((hi00.mul ((haR 3).sub (hvR 3))).mul ht)).add
          ((HasSpec.ofLabel R (.mnR 0 true) rfl).mul hg))
    · exact (hxP.mul (HasSpec.ofLabel R (.rel6 2) rfl)).sub
        (((((hiRX.mul ((ha 2).sub (hv 2))).mul ht).neg).add
          ((hi01.mul ((haR 3).sub (hvR 3))).mul ht)).sub ((spec_spa2 R).mul hg))
    · exact ((hxP.mul (HasSpec.ofLabel R (.rel6 0) rfl)).sub
        (hyP.mul (HasSpec.ofLabel R (.rel6 2) rfl))).sub
        ((((((((hiRX.mul ((ha 0).sub (hv 0))).mul ht).neg).add
          ((hiRY.mul ((ha 2).sub (hv 2))).mul ht)).add
          ((hi01.mul ((haR 1).sub (hvR 1))).mul ht)).sub
          ((hiR0.mul ((ha 1).sub (hv 1))).mul ht)).add
          ((hi00.mul ((haR 2).sub (hvR 2))).mul ht)).sub ((spec_spa1 R).mul hg))
  | rel7_1 =>
    exact (hi1.mul (spec_dot3 R hb ht hq0)).add
      (((((spec_pb0 R).mul hg).mul (hq1 0)).sub ((hN.mul hg).mul (hq1 1))).add
        (((spec_pb1 R).mul hg).mul (hq1 2)))
  | rel7_0 =>
    exact ((hi00.mul hxR).mul (spec_dot3 R hb ht hq0)).add
      (((hxP.mul (spec_pb0 R)).mul hg).mul (hq1 1))
  | rel7S isX =>
    have hr7_1 := HasSpec.ofLabel (withPin := withPin) R .rel7_1 rfl
    have hr7_0 := HasSpec.ofLabel (withPin := withPin) R .rel7_0 rfl
    have hd := spec_dot3 R hb ht hq0
    have ht3 := spec_tele3 R hb hbR ht hq0 hq0R
    cases isX
    · exact ((hr7_0.mul hyQ).sub ((hyP.mul hr7_1).mul hxQ)).sub
        ((((hi00.mul ht3).neg).add ((hiRY.mul hd).mul hxQ)).add
          ((((((spec_spb1 R).mul hg).mul (hq1 1)).mul hyQ).add
            (((hyP.mul (spec_pb1 R)).mul hg).mul (hq1R 1))).sub
            ((((spec_spb0 R).mul hg).mul (hq1 0)).mul hxQ) |>.add
            ((((HasSpec.ofLabel R (.mnR 1 false) rfl).mul hg).mul (hq1 1)).mul hxQ)))
    · exact ((hr7_0.mul hxQ).sub ((hxP.mul hr7_1).mul hyQ)).sub
        (((((hiR0.mul hd).mul hxQ).add (hi01.mul ht3)).add ((hiRX.mul hd).mul hyQ)).add
          ((((((hxP.mul (spec_pb0 R)).mul hg).mul (hq1R 0)).neg).add
            ((((HasSpec.ofLabel R (.mnR 1 true) rfl).mul hg).mul (hq1 1)).mul hyQ)).sub
            ((((spec_spb2 R).mul hg).mul (hq1 2)).mul hyQ)))

theorem p1DiagBoundary_left {i j : P1V withPin} (a : i ⟶ j) :
    vertexIdempotent R j * p1DiagBoundary R a = p1DiagBoundary R a := by
  have h := (p1LabelBoundary_spec (withPin := withPin) R a.1).left
  rwa [a.2.2.2] at h

theorem p1DiagBoundary_right {i j : P1V withPin} (a : i ⟶ j) :
    p1DiagBoundary R a * vertexIdempotent R i = p1DiagBoundary R a := by
  have h := (p1LabelBoundary_spec (withPin := withPin) R a.1).right
  rwa [a.2.2.1] at h

theorem p1DiagBoundary_degree {i j : P1V withPin} (a : i ⟶ j) :
    p1DiagBoundary R a ∈ gradeBy R ((p1DiagDeg (withPin := withPin))) ((p1DiagDeg (withPin := withPin)) a + 1) :=
  (p1LabelBoundary_spec (withPin := withPin) R a.1).deg

/-! ### Differential `d² = 0` verification -/

private abbrev dMap := liftDerivation R ((p1DiagDeg (withPin := withPin))) (p1DiagBoundary R)

private lemma dMap_pA (l : P1Label) (hl : l.isPin = false) :
    dMap (withPin := withPin) R (pA R l hl) = p1LabelBoundary R l :=
  liftDerivation_ofArrow R ((p1DiagDeg (withPin := withPin))) (p1DiagBoundary R) (p1DiagBoundary_right R) (mkA (withPin := withPin) l hl)

private lemma dMap_pA_rw {l : P1Label} {hl : l.isPin = false} :
    dMap (withPin := withPin) R (pA R l hl) = p1LabelBoundary R l :=
  dMap_pA R l hl

private lemma dMap_mul {k : ℤ} {x : pathAlgebra R (P1V withPin)} (hx : x ∈ gradeBy R ((p1DiagDeg (withPin := withPin))) k)
    (y : pathAlgebra R (P1V withPin)) :
    dMap R (x * y) = dMap R x * y + k.negOnePow • (x * dMap R y) :=
  liftDerivation_mul R ((p1DiagDeg (withPin := withPin))) (p1DiagBoundary R) (p1DiagBoundary_left R)
    (p1DiagBoundary_right R) hx y

private lemma dMap_mul_deg0 {x : pathAlgebra R (P1V withPin)} (hx : x ∈ gradeBy R ((p1DiagDeg (withPin := withPin))) 0)
    (y : pathAlgebra R (P1V withPin)) :
    dMap R (x * y) = dMap R x * y + x * dMap R y := by
  rw [dMap_mul R hx y, Int.negOnePow_zero, one_smul]

private lemma dMap_mul_deg0_closed {x : pathAlgebra R (P1V withPin)} (hx : x ∈ gradeBy R ((p1DiagDeg (withPin := withPin))) 0)
    (hdx : dMap R x = 0) (y : pathAlgebra R (P1V withPin)) :
    dMap R (x * y) = x * dMap R y := by
  rw [dMap_mul_deg0 R hx y, hdx, zero_mul, zero_add]

private lemma dMap_mul_closed_right {k : ℤ} {x : pathAlgebra R (P1V withPin)}
    (hx : x ∈ gradeBy R ((p1DiagDeg (withPin := withPin))) k) {y : pathAlgebra R (P1V withPin)} (hdy : dMap R y = 0) :
    dMap R (x * y) = dMap R x * y := by
  rw [dMap_mul R hx y, hdy, mul_zero, smul_zero, add_zero]

private lemma dMap_mul_neg1 {x : pathAlgebra R (P1V withPin)} (hx : x ∈ gradeBy R ((p1DiagDeg (withPin := withPin))) (-1))
    (y : pathAlgebra R (P1V withPin)) :
    dMap R (x * y) = dMap R x * y - x * dMap R y := by
  rw [dMap_mul R hx y]
  simp [sub_eq_add_neg]

private lemma dMap_mul_neg2 {x : pathAlgebra R (P1V withPin)} (hx : x ∈ gradeBy R ((p1DiagDeg (withPin := withPin))) (-2))
    (y : pathAlgebra R (P1V withPin)) :
    dMap R (x * y) = dMap R x * y + x * dMap R y := by
  rw [dMap_mul R hx y]
  have h : (-2 : ℤ).negOnePow = 1 := by decide
  rw [h, one_smul]

private lemma dMap_pa0 : dMap (withPin := withPin) R (pa0 R) = 0 := by
  unfold pa0
  rw [dMap_mul_deg0_closed R ((HasSpec.ofLabel R .h1 rfl).mul (HasSpec.ofLabel R (.kron 1 true) rfl)).deg,
    dMap_pA_rw R]; · exact mul_zero _
  rw [dMap_mul_deg0_closed R (HasSpec.ofLabel R .h1 rfl).deg (dMap_pA R .h1 rfl), dMap_pA_rw R]; exact mul_zero _

private lemma dMap_pa1 : dMap (withPin := withPin) R (pa1 R) = 0 := by
  unfold pa1
  rw [dMap_mul_deg0_closed R ((HasSpec.ofLabel R .h1 rfl).mul (HasSpec.ofLabel R (.kron 1 true) rfl)).deg,
    dMap_pA_rw R]; · exact mul_zero _
  rw [dMap_mul_deg0_closed R (HasSpec.ofLabel R .h1 rfl).deg (dMap_pA R .h1 rfl), dMap_pA_rw R]; exact mul_zero _

private lemma dMap_pb0 : dMap (withPin := withPin) R (pb0 R) = 0 := by
  unfold pb0
  rw [dMap_mul_deg0_closed R ((HasSpec.ofLabel R .h1 rfl).mul (HasSpec.ofLabel R (.kron 1 true) rfl)).deg,
    dMap_pA_rw R]; · exact mul_zero _
  rw [dMap_mul_deg0_closed R (HasSpec.ofLabel R .h1 rfl).deg (dMap_pA R .h1 rfl), dMap_pA_rw R]; exact mul_zero _

private lemma dMap_pb1 : dMap (withPin := withPin) R (pb1 R) = 0 := by
  unfold pb1
  rw [dMap_mul_deg0_closed R ((HasSpec.ofLabel R .h1 rfl).mul (HasSpec.ofLabel R (.kron 1 true) rfl)).deg,
    dMap_pA_rw R]; · exact mul_zero _
  rw [dMap_mul_deg0_closed R (HasSpec.ofLabel R .h1 rfl).deg (dMap_pA R .h1 rfl), dMap_pA_rw R]; exact mul_zero _

private lemma dMap_spa0 : dMap (withPin := withPin) R (spa0 R) = yP R * pa0 R := by
  unfold spa0 pa0
  rw [map_add,
    dMap_mul_closed_right R (HasSpec.ofLabel R .h0 rfl).deg (dMap_pA R (.abv 0 0) rfl),
    dMap_mul_deg0_closed R ((HasSpec.ofLabel R (.kron 0 true) rfl).mul (HasSpec.ofLabel R .h1 rfl)).deg
      (by rw [dMap_mul_deg0_closed R (HasSpec.ofLabel R (.kron 0 true) rfl).deg (dMap_pA_rw R), dMap_pA_rw R]; exact mul_zero _),
    dMap_pA_rw R, dMap_pA_rw R]
  simp only [p1LabelBoundary, sub_mul, mul_assoc]
  abel

private lemma dMap_spa1 : dMap (withPin := withPin) R (spa1 R) = xP R * pa0 R - yP R * pa1 R := by
  unfold spa1 pa0 pa1
  rw [map_add, map_neg,
    dMap_mul_closed_right R (HasSpec.ofLabel R .h0 rfl).deg (dMap_pA R (.abv 0 1) rfl),
    dMap_mul_deg0_closed R ((HasSpec.ofLabel R (.kron 0 true) rfl).mul (HasSpec.ofLabel R .h1 rfl)).deg
      (by rw [dMap_mul_deg0_closed R (HasSpec.ofLabel R (.kron 0 true) rfl).deg (dMap_pA_rw R), dMap_pA_rw R]; exact mul_zero _),
    dMap_pA_rw R, dMap_pA_rw R]
  simp only [p1LabelBoundary, sub_mul, mul_sub, mul_assoc]
  abel

private lemma dMap_spa2 : dMap (withPin := withPin) R (spa2 R) = xP R * pa1 R := by
  unfold spa2 pa1
  have hxPh1 : dMap (withPin := withPin) R (xP R * ah1 R) = 0 := by
    rw [dMap_mul_deg0_closed R (HasSpec.ofLabel R (.kron 0 true) rfl).deg (dMap_pA_rw R), dMap_pA_rw R]; exact mul_zero _
  have hyPh1 : dMap (withPin := withPin) R (yP R * ah1 R) = 0 := by
    rw [dMap_mul_deg0_closed R (HasSpec.ofLabel R (.kron 0 false) rfl).deg (dMap_pA_rw R), dMap_pA_rw R]; exact mul_zero _
  rw [map_add, map_add, map_neg,
    dMap_mul_closed_right R (HasSpec.ofLabel R .h0 rfl).deg (dMap_pA R (.abv 0 2) rfl),
    dMap_mul_deg0_closed R ((HasSpec.ofLabel R (.kron 0 true) rfl).mul (HasSpec.ofLabel R .h1 rfl)).deg hxPh1,
    dMap_mul_deg0_closed R ((HasSpec.ofLabel R (.kron 0 false) rfl).mul (HasSpec.ofLabel R .h1 rfl)).deg hyPh1,
    dMap_pA_rw R, dMap_pA_rw R, dMap_pA_rw R]
  simp only [p1LabelBoundary, sub_mul, mul_sub, mul_assoc]
  abel

private lemma dMap_spb0 : dMap (withPin := withPin) R (spb0 R) = yP R * pb0 R := by
  unfold spb0 pb0
  rw [map_add,
    dMap_mul_closed_right R (HasSpec.ofLabel R .h0 rfl).deg (dMap_pA R (.abv 1 0) rfl),
    dMap_mul_deg0_closed R ((HasSpec.ofLabel R (.kron 0 true) rfl).mul (HasSpec.ofLabel R .h1 rfl)).deg
      (by rw [dMap_mul_deg0_closed R (HasSpec.ofLabel R (.kron 0 true) rfl).deg (dMap_pA_rw R), dMap_pA_rw R]; exact mul_zero _),
    dMap_pA_rw R, dMap_pA_rw R]
  simp only [p1LabelBoundary, sub_mul, mul_assoc]
  abel

private lemma dMap_spb1 : dMap (withPin := withPin) R (spb1 R) = xP R * pb0 R - yP R * pb1 R := by
  unfold spb1 pb0 pb1
  rw [map_add, map_neg,
    dMap_mul_closed_right R (HasSpec.ofLabel R .h0 rfl).deg (dMap_pA R (.abv 1 1) rfl),
    dMap_mul_deg0_closed R ((HasSpec.ofLabel R (.kron 0 true) rfl).mul (HasSpec.ofLabel R .h1 rfl)).deg
      (by rw [dMap_mul_deg0_closed R (HasSpec.ofLabel R (.kron 0 true) rfl).deg (dMap_pA_rw R), dMap_pA_rw R]; exact mul_zero _),
    dMap_pA_rw R, dMap_pA_rw R]
  simp only [p1LabelBoundary, sub_mul, mul_sub, mul_assoc]
  abel

private lemma dMap_spb2 : dMap (withPin := withPin) R (spb2 R) = xP R * pb1 R := by
  unfold spb2 pb1
  have hxPh1 : dMap (withPin := withPin) R (xP R * ah1 R) = 0 := by
    rw [dMap_mul_deg0_closed R (HasSpec.ofLabel R (.kron 0 true) rfl).deg (dMap_pA_rw R), dMap_pA_rw R]; exact mul_zero _
  have hyPh1 : dMap (withPin := withPin) R (yP R * ah1 R) = 0 := by
    rw [dMap_mul_deg0_closed R (HasSpec.ofLabel R (.kron 0 false) rfl).deg (dMap_pA_rw R), dMap_pA_rw R]; exact mul_zero _
  rw [map_add, map_add, map_neg,
    dMap_mul_closed_right R (HasSpec.ofLabel R .h0 rfl).deg (dMap_pA R (.abv 1 2) rfl),
    dMap_mul_deg0_closed R ((HasSpec.ofLabel R (.kron 0 true) rfl).mul (HasSpec.ofLabel R .h1 rfl)).deg hxPh1,
    dMap_mul_deg0_closed R ((HasSpec.ofLabel R (.kron 0 false) rfl).mul (HasSpec.ofLabel R .h1 rfl)).deg hyPh1,
    dMap_pA_rw R, dMap_pA_rw R, dMap_pA_rw R]
  simp only [p1LabelBoundary, sub_mul, mul_sub, mul_assoc]
  abel

private lemma dMap_dot3 {φ ψ : Fin 3 → pathAlgebra R (P1V withPin)} {s : pathAlgebra R (P1V withPin)}
    (hφ0 : ∀ k, φ k ∈ gradeBy R ((p1DiagDeg (withPin := withPin))) 0) (hdφ : ∀ k, dMap R (φ k) = 0)
    (hs0 : s ∈ gradeBy R ((p1DiagDeg (withPin := withPin))) 0) (hds : dMap R s = 0)
    (hdψ : ∀ k, dMap R (ψ k) = 0) : dMap R (dot3 R φ s ψ) = 0 := by
  unfold dot3
  have hterm : ∀ k, dMap R (φ k * s * ψ k) = 0 := fun k ↦ by
    have h1 : dMap R (φ k * s) = 0 := by
      rw [dMap_mul_deg0_closed R (hφ0 k) (hdφ k), hds, mul_zero]
    have h2 : φ k * s ∈ gradeBy R ((p1DiagDeg (withPin := withPin))) 0 := by
      simpa [P1Label.deg] using SetLike.mul_mem_graded (hφ0 k) hs0
    rw [dMap_mul_deg0_closed R h2 h1, hdψ k, mul_zero]
  rw [map_add, map_add, hterm 0, hterm 1, hterm 2, add_zero, add_zero]

private lemma dMap_tele3 {φ : Fin 3 → pathAlgebra R (P1V withPin)} {φR : Fin 4 → pathAlgebra R (P1V withPin)}
    {s : pathAlgebra R (P1V withPin)} {ψ : Fin 3 → pathAlgebra R (P1V withPin)} {ψR : Fin 2 → pathAlgebra R (P1V withPin)}
    (hφ0 : ∀ k, φ k ∈ gradeBy R ((p1DiagDeg (withPin := withPin))) 0) (hdφ : ∀ k, dMap R (φ k) = 0)
    (hφR : ∀ k, φR k ∈ gradeBy R ((p1DiagDeg (withPin := withPin))) (-1))
    (hdφR0 : dMap R (φR 0) = yR R * φ 0)
    (hdφR1 : dMap R (φR 1) = xR R * φ 0 - yR R * φ 1)
    (hdφR2 : dMap R (φR 2) = xR R * φ 1 - yR R * φ 2)
    (hdφR3 : dMap R (φR 3) = xR R * φ 2)
    (hs0 : s ∈ gradeBy R ((p1DiagDeg (withPin := withPin))) 0) (hds : dMap R s = 0)
    (hψ0 : ∀ k, ψ k ∈ gradeBy R ((p1DiagDeg (withPin := withPin))) 0) (hdψ : ∀ k, dMap R (ψ k) = 0)
    (hdψR0 : dMap R (ψR 0) = ψ 0 * yQ R - ψ 1 * xQ R)
    (hdψR1 : dMap R (ψR 1) = ψ 1 * yQ R - ψ 2 * xQ R) :
    dMap R (tele3 R φ φR s ψ ψR) = yR R * dot3 R φ s ψ * xQ R - xR R * dot3 R φ s ψ * yQ R := by
  have hxR0 := (HasSpec.ofLabel (withPin := withPin) R (.kron 1 true) rfl).deg
  have hdxR : dMap (withPin := withPin) R (xR R) = 0 := dMap_pA R (.kron 1 true) rfl
  have hdxQ : dMap (withPin := withPin) R (xQ R) = 0 := dMap_pA R (.kron 2 true) rfl
  have hdyQ : dMap (withPin := withPin) R (yQ R) = 0 := dMap_pA R (.kron 2 false) rfl
  have hL : ∀ (k : Fin 4) (j : Fin 3) (q : pathAlgebra R (P1V withPin)), dMap R q = 0 →
      dMap R (φR k * s * ψ j * q) = dMap R (φR k) * s * ψ j * q := fun k j q hdq ↦ by
    have h1 : φR k * s ∈ gradeBy R ((p1DiagDeg (withPin := withPin))) (-1) := by
      simpa [P1Label.deg] using SetLike.mul_mem_graded (hφR k) hs0
    have h2 : φR k * s * ψ j ∈ gradeBy R ((p1DiagDeg (withPin := withPin))) (-1) := by
      simpa [P1Label.deg] using SetLike.mul_mem_graded h1 (hψ0 j)
    rw [dMap_mul_closed_right R h2 hdq, dMap_mul_closed_right R h1 (hdψ j),
      dMap_mul_closed_right R (hφR k) hds]
  have hR : ∀ (k : Fin 3) (j : Fin 2),
      dMap R (xR R * φ k * s * ψR j) = xR R * φ k * s * dMap R (ψR j) := fun k j ↦ by
    have h1 : xR R * φ k ∈ gradeBy R ((p1DiagDeg (withPin := withPin))) 0 := by
      simpa [P1Label.deg] using SetLike.mul_mem_graded hxR0 (hφ0 k)
    have hd1 : dMap R (xR R * φ k) = 0 := by
      rw [dMap_mul_deg0_closed R hxR0 hdxR, hdφ k, mul_zero]
    have h2 : xR R * φ k * s ∈ gradeBy R ((p1DiagDeg (withPin := withPin))) 0 := by
      simpa [P1Label.deg] using SetLike.mul_mem_graded h1 hs0
    have hd2 : dMap R (xR R * φ k * s) = 0 := by
      rw [dMap_mul_deg0_closed R h1 hd1, hds, mul_zero]
    exact dMap_mul_deg0_closed R h2 hd2 _
  unfold tele3 dot3
  rw [map_sub, map_sub, map_sub, map_add, map_add,
    hL 0 0 _ hdxQ, hL 3 2 _ hdyQ, hL 1 1 _ hdxQ, hL 2 2 _ hdxQ, hR 0 0, hR 1 1,
    hdφR0, hdφR1, hdφR2, hdφR3, hdψR0, hdψR1]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc]
  abel

private lemma dMap_dot4 {φ ψ : Fin 4 → pathAlgebra R (P1V withPin)} {s : pathAlgebra R (P1V withPin)}
    (hφ0 : ∀ k, φ k ∈ gradeBy R ((p1DiagDeg (withPin := withPin))) 0) (hdφ : ∀ k, dMap R (φ k) = 0)
    (hs0 : s ∈ gradeBy R ((p1DiagDeg (withPin := withPin))) 0) (hds : dMap R s = 0)
    (hdψ : ∀ k, dMap R (ψ k) = 0) : dMap R (dot4 R φ s ψ) = 0 := by
  unfold dot4
  have hterm : ∀ k, dMap R (φ k * s * ψ k) = 0 := fun k ↦ by
    have h1 : dMap R (φ k * s) = 0 := by
      rw [dMap_mul_deg0_closed R (hφ0 k) (hdφ k), hds, mul_zero]
    have h2 : φ k * s ∈ gradeBy R ((p1DiagDeg (withPin := withPin))) 0 := by
      simpa [P1Label.deg] using SetLike.mul_mem_graded (hφ0 k) hs0
    rw [dMap_mul_deg0_closed R h2 h1, hdψ k, mul_zero]
  rw [map_add, map_add, map_add, hterm 0, hterm 1, hterm 2, hterm 3, add_zero, add_zero, add_zero]

private lemma dMap_tele4 {φ : Fin 4 → pathAlgebra R (P1V withPin)} {φR : Fin 5 → pathAlgebra R (P1V withPin)}
    {s : pathAlgebra R (P1V withPin)} {ψ : Fin 4 → pathAlgebra R (P1V withPin)} {ψR : Fin 3 → pathAlgebra R (P1V withPin)}
    (hφ0 : ∀ k, φ k ∈ gradeBy R ((p1DiagDeg (withPin := withPin))) 0) (hdφ : ∀ k, dMap R (φ k) = 0)
    (hφR : ∀ k, φR k ∈ gradeBy R ((p1DiagDeg (withPin := withPin))) (-1))
    (hdφR0 : dMap R (φR 0) = yR R * φ 0)
    (hdφR1 : dMap R (φR 1) = xR R * φ 0 - yR R * φ 1)
    (hdφR2 : dMap R (φR 2) = xR R * φ 1 - yR R * φ 2)
    (hdφR3 : dMap R (φR 3) = xR R * φ 2 - yR R * φ 3)
    (hdφR4 : dMap R (φR 4) = xR R * φ 3)
    (hs0 : s ∈ gradeBy R ((p1DiagDeg (withPin := withPin))) 0) (hds : dMap R s = 0)
    (hψ0 : ∀ k, ψ k ∈ gradeBy R ((p1DiagDeg (withPin := withPin))) 0) (hdψ : ∀ k, dMap R (ψ k) = 0)
    (hdψR0 : dMap R (ψR 0) = ψ 0 * yQ R - ψ 1 * xQ R)
    (hdψR1 : dMap R (ψR 1) = ψ 1 * yQ R - ψ 2 * xQ R)
    (hdψR2 : dMap R (ψR 2) = ψ 2 * yQ R - ψ 3 * xQ R) :
    dMap R (tele4 R φ φR s ψ ψR) = yR R * dot4 R φ s ψ * xQ R - xR R * dot4 R φ s ψ * yQ R := by
  have hxR0 := (HasSpec.ofLabel (withPin := withPin) R (.kron 1 true) rfl).deg
  have hdxR : dMap (withPin := withPin) R (xR R) = 0 := dMap_pA R (.kron 1 true) rfl
  have hdxQ : dMap (withPin := withPin) R (xQ R) = 0 := dMap_pA R (.kron 2 true) rfl
  have hdyQ : dMap (withPin := withPin) R (yQ R) = 0 := dMap_pA R (.kron 2 false) rfl
  have hL : ∀ (k : Fin 5) (j : Fin 4) (q : pathAlgebra R (P1V withPin)), dMap R q = 0 →
      dMap R (φR k * s * ψ j * q) = dMap R (φR k) * s * ψ j * q := fun k j q hdq ↦ by
    have h1 : φR k * s ∈ gradeBy R ((p1DiagDeg (withPin := withPin))) (-1) := by
      simpa [P1Label.deg] using SetLike.mul_mem_graded (hφR k) hs0
    have h2 : φR k * s * ψ j ∈ gradeBy R ((p1DiagDeg (withPin := withPin))) (-1) := by
      simpa [P1Label.deg] using SetLike.mul_mem_graded h1 (hψ0 j)
    rw [dMap_mul_closed_right R h2 hdq, dMap_mul_closed_right R h1 (hdψ j),
      dMap_mul_closed_right R (hφR k) hds]
  have hR : ∀ (k : Fin 4) (j : Fin 3),
      dMap R (xR R * φ k * s * ψR j) = xR R * φ k * s * dMap R (ψR j) := fun k j ↦ by
    have h1 : xR R * φ k ∈ gradeBy R ((p1DiagDeg (withPin := withPin))) 0 := by
      simpa [P1Label.deg] using SetLike.mul_mem_graded hxR0 (hφ0 k)
    have hd1 : dMap R (xR R * φ k) = 0 := by
      rw [dMap_mul_deg0_closed R hxR0 hdxR, hdφ k, mul_zero]
    have h2 : xR R * φ k * s ∈ gradeBy R ((p1DiagDeg (withPin := withPin))) 0 := by
      simpa [P1Label.deg] using SetLike.mul_mem_graded h1 hs0
    have hd2 : dMap R (xR R * φ k * s) = 0 := by
      rw [dMap_mul_deg0_closed R h1 hd1, hds, mul_zero]
    exact dMap_mul_deg0_closed R h2 hd2 _
  unfold tele4 dot4
  rw [map_sub, map_sub, map_sub, map_sub, map_add, map_add, map_add,
    hL 0 0 _ hdxQ, hL 4 3 _ hdyQ, hL 1 1 _ hdxQ, hL 2 2 _ hdxQ, hL 3 3 _ hdxQ,
    hR 0 0, hR 1 1, hR 2 2,
    hdφR0, hdφR1, hdφR2, hdφR3, hdφR4, hdψR0, hdψR1, hdψR2]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc]
  abel

private lemma dMap_mul_t_closed {x y : pathAlgebra R (P1V withPin)}
    (hx : x ∈ gradeBy R ((p1DiagDeg (withPin := withPin))) 0) (hdx : dMap R x = 0)
    (hdy : dMap R y = 0) : dMap R (x * at_ R * y) = 0 := by
  have h1 : dMap R (x * at_ R) = 0 := by
    rw [dMap_mul_deg0_closed R hx hdx, dMap_pA R .t rfl]; exact mul_zero _
  have hx1 : x * at_ R ∈ gradeBy R ((p1DiagDeg (withPin := withPin))) 0 := by
    simpa [P1Label.deg] using SetLike.mul_mem_graded hx (HasSpec.ofLabel R .t rfl).deg
  rw [dMap_mul_deg0_closed R hx1 h1, hdy, mul_zero]

private lemma dMap_mul_t_right {x y : pathAlgebra R (P1V withPin)}
    (hx : x ∈ gradeBy R ((p1DiagDeg (withPin := withPin))) 0) (hdx : dMap R x = 0) :
    dMap R (x * at_ R * y) = x * at_ R * dMap R y := by
  have h1 : dMap R (x * at_ R) = 0 := by
    rw [dMap_mul_deg0_closed R hx hdx, dMap_pA R .t rfl]; exact mul_zero _
  have hx1 : x * at_ R ∈ gradeBy R ((p1DiagDeg (withPin := withPin))) 0 := by
    simpa [P1Label.deg] using SetLike.mul_mem_graded hx (HasSpec.ofLabel R .t rfl).deg
  exact dMap_mul_deg0_closed R hx1 h1 y

private lemma dMap_mul_t_left {x y : pathAlgebra R (P1V withPin)}
    (hx : x ∈ gradeBy R ((p1DiagDeg (withPin := withPin))) (-1)) (hdy : dMap R y = 0) :
    dMap R (x * at_ R * y) = dMap R x * at_ R * y := by
  have hx1 : x * at_ R ∈ gradeBy R ((p1DiagDeg (withPin := withPin))) (-1) := by
    simpa [P1Label.deg] using SetLike.mul_mem_graded hx (HasSpec.ofLabel R .t rfl).deg
  rw [dMap_mul_closed_right R hx1 hdy, dMap_mul_closed_right R hx (dMap_pA R .t rfl)]

private lemma dMap_mul_t_both {x y : pathAlgebra R (P1V withPin)}
    (hx : x ∈ gradeBy R ((p1DiagDeg (withPin := withPin))) (-1)) :
    dMap R (x * at_ R * y) = dMap R x * at_ R * y - x * at_ R * dMap R y := by
  have hx1 : x * at_ R ∈ gradeBy R ((p1DiagDeg (withPin := withPin))) (-1) := by
    simpa [P1Label.deg] using SetLike.mul_mem_graded hx (HasSpec.ofLabel R .t rfl).deg
  rw [dMap_mul_neg1 R hx1 y, dMap_mul_closed_right R hx (dMap_pA R .t rfl)]

private lemma dMap_lhs4 (k : Fin 3) : dMap (withPin := withPin) R (lhs4 R k) = 0 := by
  unfold lhs4
  rw [map_add, map_sub, map_add, map_add, map_add,
    dMap_mul_t_closed R (HasSpec.ofLabel R (.mn 0) rfl).deg (dMap_pA_rw R) (dMap_pA_rw R),
    dMap_mul_t_closed R (HasSpec.ofLabel R (.mn 1) rfl).deg (dMap_pA_rw R) (dMap_pA_rw R),
    dMap_mul_t_closed R (spec_pa0 R).deg (dMap_pa0 R) (dMap_pA_rw R),
    dMap_mul_t_closed R (spec_pa1 R).deg (dMap_pa1 R) (dMap_pA_rw R),
    dMap_mul_t_closed R (spec_pb0 R).deg (dMap_pb0 R) (dMap_pA_rw R),
    dMap_mul_t_closed R (spec_pb1 R).deg (dMap_pb1 R) (dMap_pA_rw R)]
  simp

private lemma dMap_corrS4 (k : Fin 2) :
    dMap (withPin := withPin) R (corrS4 R k) = lhs4 R k.castSucc * yQ R - lhs4 R k.succ * xQ R := by
  unfold corrS4 lhs4
  rw [map_add, map_sub, map_add, map_add, map_add,
    dMap_mul_t_right R (HasSpec.ofLabel R (.mn 0) rfl).deg (dMap_pA R (.mn 0) rfl),
    dMap_mul_t_right R (HasSpec.ofLabel R (.mn 1) rfl).deg (dMap_pA R (.mn 1) rfl),
    dMap_mul_t_right R (spec_pa0 R).deg (dMap_pa0 R),
    dMap_mul_t_right R (spec_pa1 R).deg (dMap_pa1 R),
    dMap_mul_t_right R (spec_pb0 R).deg (dMap_pb0 R),
    dMap_mul_t_right R (spec_pb1 R).deg (dMap_pb1 R)]
  have hk : k = 0 ∨ k = 1 := by fin_cases k <;> simp
  rcases hk with rfl | rfl <;>
    (simp only [Fin.reduceCastSucc, Fin.reduceSucc];
     repeat rw [dMap_pA_rw R];
     simp only [p1LabelBoundary, mul_sub, sub_mul, add_mul, mul_assoc];
     abel)

private lemma dMap_corrU4 (k : Fin 2) :
    dMap (withPin := withPin) R (corrU4 R k) = yP R * lhs4 R k.castSucc - xP R * lhs4 R k.succ := by
  unfold corrU4 lhs4
  rw [map_add, map_sub, map_sub, map_add, map_sub, map_sub, map_sub, map_sub, map_sub,
    dMap_mul_t_left R (HasSpec.ofLabel R (.mnR 0 false) rfl).deg (dMap_pA_rw R),
    dMap_mul_t_left R (HasSpec.ofLabel R (.mnR 0 true) rfl).deg (dMap_pA_rw R),
    dMap_mul_t_left R (HasSpec.ofLabel R (.mnR 1 false) rfl).deg (dMap_pA_rw R),
    dMap_mul_t_left R (HasSpec.ofLabel R (.mnR 1 true) rfl).deg (dMap_pA_rw R),
    dMap_mul_t_left R (spec_spa0 R).deg (dMap_pA_rw R),
    dMap_mul_t_left R (spec_spa1 R).deg (dMap_pA_rw R),
    dMap_mul_t_left R (spec_spa2 R).deg (dMap_pA_rw R),
    dMap_mul_t_left R (spec_spb0 R).deg (dMap_pA_rw R),
    dMap_mul_t_left R (spec_spb1 R).deg (dMap_pA_rw R),
    dMap_mul_t_left R (spec_spb2 R).deg (dMap_pA_rw R),
    dMap_pA_rw R, dMap_pA_rw R, dMap_pA_rw R, dMap_pA_rw R,
    dMap_spa0 R, dMap_spa1 R, dMap_spa2 R, dMap_spb0 R, dMap_spb1 R, dMap_spb2 R]
  have hk : k = 0 ∨ k = 1 := by fin_cases k <;> simp
  rcases hk with rfl | rfl <;>
    (simp only [Fin.reduceCastSucc, Fin.reduceSucc,
       p1LabelBoundary, mul_sub, sub_mul, mul_add, mul_assoc];
     abel)

private lemma dMap_corrW4 :
    dMap (withPin := withPin) R (corrW4 R) =
      yP R * corrS4 R 0 - xP R * corrS4 R 1 - corrU4 R 0 * yQ R + corrU4 R 1 * xQ R := by
  unfold corrW4 corrS4 corrU4
  rw [map_add, map_sub, map_sub, map_add, map_sub, map_sub, map_sub, map_sub, map_sub,
    dMap_mul_t_both R (HasSpec.ofLabel R (.mnR 0 false) rfl).deg,
    dMap_mul_t_both R (HasSpec.ofLabel R (.mnR 0 true) rfl).deg,
    dMap_mul_t_both R (HasSpec.ofLabel R (.mnR 1 false) rfl).deg,
    dMap_mul_t_both R (HasSpec.ofLabel R (.mnR 1 true) rfl).deg,
    dMap_mul_t_both R (spec_spa0 R).deg,
    dMap_mul_t_both R (spec_spa1 R).deg,
    dMap_mul_t_both R (spec_spa2 R).deg,
    dMap_mul_t_both R (spec_spb0 R).deg,
    dMap_mul_t_both R (spec_spb1 R).deg,
    dMap_mul_t_both R (spec_spb2 R).deg,
    dMap_spa0 R, dMap_spa1 R, dMap_spa2 R, dMap_spb0 R, dMap_spb1 R, dMap_spb2 R]
  repeat rw [dMap_pA_rw R]
  simp only [p1LabelBoundary, Fin.reduceCastSucc, Fin.reduceSucc,
    mul_sub, sub_mul, add_mul, mul_add, mul_assoc]
  abel

/-- Every arrow boundary is closed under `liftDerivation` (`d² = 0` on all generators). -/
theorem p1DiagBoundary_closed {i j : P1V withPin} (a : i ⟶ j) :
    liftDerivation R ((p1DiagDeg (withPin := withPin))) (p1DiagBoundary R) (p1DiagBoundary R a) = 0 := by
  change dMap R (p1LabelBoundary R a.1) = 0
  have hdxP : dMap (withPin := withPin) R (xP R) = 0 := dMap_pA R (.kron 0 true) rfl
  have hdyP : dMap (withPin := withPin) R (yP R) = 0 := dMap_pA R (.kron 0 false) rfl
  have hdxR : dMap (withPin := withPin) R (xR R) = 0 := dMap_pA R (.kron 1 true) rfl
  have hdyR : dMap (withPin := withPin) R (yR R) = 0 := dMap_pA R (.kron 1 false) rfl
  have hdxQ : dMap (withPin := withPin) R (xQ R) = 0 := dMap_pA R (.kron 2 true) rfl
  have hdyQ : dMap (withPin := withPin) R (yQ R) = 0 := dMap_pA R (.kron 2 false) rfl
  have hxP0 := (HasSpec.ofLabel (withPin := withPin) R (.kron 0 true) rfl).deg
  have hyP0 := (HasSpec.ofLabel (withPin := withPin) R (.kron 0 false) rfl).deg
  have hxR0 := (HasSpec.ofLabel (withPin := withPin) R (.kron 1 true) rfl).deg
  have hyR0 := (HasSpec.ofLabel (withPin := withPin) R (.kron 1 false) rfl).deg
  have hh10 := (HasSpec.ofLabel (withPin := withPin) R .h1 rfl).deg
  have hh0d := (HasSpec.ofLabel (withPin := withPin) R .h0 rfl).deg
  have hi10 := (HasSpec.ofLabel (withPin := withPin) R .iota1 rfl).deg
  have hi00d := (HasSpec.ofLabel (withPin := withPin) R .iota00 rfl).deg
  have hi01d := (HasSpec.ofLabel (withPin := withPin) R .iota01 rfl).deg
  have hiR0d := (HasSpec.ofLabel (withPin := withPin) R .iotaR0 rfl).deg
  have hiRXd := (HasSpec.ofLabel (withPin := withPin) R .iotaRX rfl).deg
  have hiRYd := (HasSpec.ofLabel (withPin := withPin) R .iotaRY rfl).deg
  have ht0 := (HasSpec.ofLabel (withPin := withPin) R .t rfl).deg
  have hg0 := (HasSpec.ofLabel (withPin := withPin) R .g rfl).deg
  have hdt : dMap (withPin := withPin) R (at_ R) = 0 := dMap_pA R .t rfl
  have hdg : dMap (withPin := withPin) R (ag R) = 0 := dMap_pA R .g rfl
  have hdh1 : dMap (withPin := withPin) R (ah1 R) = 0 := dMap_pA R .h1 rfl
  have hdi1 : dMap (withPin := withPin) R (aiota1 R) = 0 := dMap_pA R .iota1 rfl
  have hdi00 : dMap (withPin := withPin) R (aiota00 R) = 0 := dMap_pA R .iota00 rfl
  have hdi01 : dMap (withPin := withPin) R (aiota01 R) = 0 := dMap_pA R .iota01 rfl
  have hxPh1 : dMap (withPin := withPin) R (xP R * ah1 R) = 0 := by
    rw [dMap_mul_deg0_closed R hxP0 hdxP, hdh1, mul_zero]
  have hyPh1 : dMap (withPin := withPin) R (yP R * ah1 R) = 0 := by
    rw [dMap_mul_deg0_closed R hyP0 hdyP, hdh1, mul_zero]
  have hxPh1d : xP R * ah1 R ∈ gradeBy R ((p1DiagDeg (withPin := withPin))) 0 := by
    simpa [P1Label.deg] using SetLike.mul_mem_graded hxP0 hh10
  have hyPh1d : yP R * ah1 R ∈ gradeBy R ((p1DiagDeg (withPin := withPin))) 0 := by
    simpa [P1Label.deg] using SetLike.mul_mem_graded hyP0 hh10
  have hh1xR : dMap (withPin := withPin) R (ah1 R * xR R) = 0 := by
    rw [dMap_mul_deg0_closed R hh10 hdh1, hdxR, mul_zero]
  have hh1xRd : ah1 R * xR R ∈ gradeBy R ((p1DiagDeg (withPin := withPin))) 0 := by
    simpa [P1Label.deg] using SetLike.mul_mem_graded hh10 hxR0
  cases h : a.1 with
  | kron _ _ | h1 | iota1 | iota00 | iota01 | abv _ _ | c _ | mn _ | t | g | q _ _ | vz _ _ =>
    exact map_zero _
  | h0 =>
    simp only [p1LabelBoundary, map_sub]
    rw [dMap_mul_deg0_closed R hyPh1d hyPh1, dMap_mul_deg0_closed R hxPh1d hxPh1, hdxR, hdyR]
    simp
  | iotaR0 =>
    simp only [p1LabelBoundary, map_sub]
    rw [dMap_mul_deg0_closed R hi00d hdi00, dMap_mul_deg0_closed R hi01d hdi01, hdxR, hdyR]
    simp
  | iotaRX =>
    simp only [p1LabelBoundary, map_sub]
    rw [dMap_mul_deg0_closed R hi01d hdi01, dMap_mul_deg0_closed R hxP0 hdxP, hdxR, hdi1]
    simp
  | iotaRY =>
    simp only [p1LabelBoundary, map_sub]
    rw [dMap_mul_deg0_closed R hi00d hdi00, dMap_mul_deg0_closed R hyP0 hdyP, hdyR, hdi1]
    simp
  | abvR w k =>
    fin_cases k <;> simp only [p1LabelBoundary, map_sub] <;>
      (try rw [dMap_mul_deg0_closed R hyR0 hdyR]) <;>
      (try rw [dMap_mul_deg0_closed R hxR0 hdxR]) <;>
      (repeat rw [dMap_pA_rw R]) <;> simp [p1LabelBoundary]
  | cR k =>
    fin_cases k <;> simp only [p1LabelBoundary, map_sub] <;>
      (try rw [dMap_mul_deg0_closed R hyR0 hdyR]) <;>
      (try rw [dMap_mul_deg0_closed R hxR0 hdxR]) <;>
      (repeat rw [dMap_pA_rw R]) <;> simp [p1LabelBoundary]
  | mnR w isX =>
    cases isX
    · simp only [p1LabelBoundary]
      rw [dMap_mul_deg0_closed R hyP0 hdyP, dMap_pA_rw R]; exact mul_zero _
    · simp only [p1LabelBoundary]
      rw [dMap_mul_deg0_closed R hxP0 hdxP, dMap_pA_rw R]; exact mul_zero _
  | eta =>
    simp only [p1LabelBoundary, map_sub, hdg, hdt, sub_self]
  | qR w k =>
    fin_cases k <;> simp only [p1LabelBoundary, map_sub] <;>
      rw [dMap_mul_deg0_closed R (HasSpec.ofLabel R (.q w _) rfl).deg (dMap_pA_rw R),
        dMap_mul_deg0_closed R (HasSpec.ofLabel R (.q w _) rfl).deg (dMap_pA_rw R),
        hdyQ, hdxQ] <;> simp
  | vzR w k =>
    fin_cases k <;> simp only [p1LabelBoundary, map_sub] <;>
      rw [dMap_mul_deg0_closed R (HasSpec.ofLabel R (.vz w _) rfl).deg (dMap_pA_rw R),
        dMap_mul_deg0_closed R (HasSpec.ofLabel R (.vz w _) rfl).deg (dMap_pA_rw R),
        hdyQ, hdxQ] <;> simp
  | rel1 k =>
    fin_cases k <;> simp only [p1LabelBoundary] <;>
      rw [dMap_mul_deg0_closed R hh1xRd hh1xR, dMap_pA_rw R] <;> exact mul_zero _
  | rel1S k =>
    fin_cases k
    · simp only [p1LabelBoundary, map_sub, map_add]
      rw [dMap_mul_deg0_closed R hyP0 hdyP, dMap_mul_closed_right R hh0d (dMap_pA R (.c 0) rfl),
        dMap_mul_deg0_closed R hxPh1d hxPh1, dMap_pA_rw R, dMap_pA_rw R, dMap_pA_rw R]
      simp only [p1LabelBoundary, sub_mul, mul_assoc]; abel
    · simp only [p1LabelBoundary, map_sub, map_add, map_neg]
      rw [dMap_mul_deg0_closed R hxP0 hdxP, dMap_mul_deg0_closed R hyP0 hdyP,
        dMap_mul_closed_right R hh0d (dMap_pA R (.c 1) rfl),
        dMap_mul_deg0_closed R hxPh1d hxPh1, dMap_pA_rw R, dMap_pA_rw R, dMap_pA_rw R, dMap_pA_rw R]
      simp only [p1LabelBoundary, sub_mul, mul_sub, mul_assoc]; abel
    · simp only [p1LabelBoundary, map_sub, map_add, map_neg]
      rw [dMap_mul_deg0_closed R hxP0 hdxP, dMap_mul_deg0_closed R hyP0 hdyP,
        dMap_mul_closed_right R hh0d (dMap_pA R (.c 2) rfl),
        dMap_mul_deg0_closed R hxPh1d hxPh1, dMap_pA_rw R, dMap_pA_rw R, dMap_pA_rw R, dMap_pA_rw R]
      simp only [p1LabelBoundary, sub_mul, mul_sub, mul_assoc]; abel
    · simp only [p1LabelBoundary, map_sub, map_add, map_neg]
      rw [dMap_mul_deg0_closed R hxP0 hdxP, dMap_mul_closed_right R hh0d (dMap_pA R (.c 3) rfl),
        dMap_mul_deg0_closed R hxPh1d hxPh1, dMap_mul_deg0_closed R hyPh1d hyPh1,
        dMap_pA_rw R, dMap_pA_rw R, dMap_pA_rw R, dMap_pA_rw R]
      simp only [p1LabelBoundary, sub_mul, mul_sub, mul_assoc]; abel
  | rel2 =>
    simp only [p1LabelBoundary, map_sub, map_add]
    rw [dMap_dot3 R (fun k ↦ (HasSpec.ofLabel R (.abv 0 k) rfl).deg) (fun k ↦ dMap_pA_rw R)
          ht0 hdt (fun k ↦ dMap_pA_rw R),
      dMap_dot3 R (fun k ↦ (HasSpec.ofLabel R (.abv 1 k) rfl).deg) (fun k ↦ dMap_pA_rw R)
          ht0 hdt (fun k ↦ dMap_pA_rw R),
      dMap_dot4 R (fun k ↦ (HasSpec.ofLabel R (.c k) rfl).deg) (fun k ↦ dMap_pA_rw R)
          ht0 hdt (fun k ↦ dMap_pA_rw R)]
    simp
  | rel2S =>
    simp only [p1LabelBoundary, map_sub, map_add]
    have h1 : dMap (withPin := withPin) R (yR R * ar2 R * xQ R) = yR R * dMap R (ar2 R) * xQ R := by
      have hm : yR R * ar2 R ∈ gradeBy R ((p1DiagDeg (withPin := withPin))) (-1) := by
        simpa [P1Label.deg] using SetLike.mul_mem_graded hyR0 (HasSpec.ofLabel R .rel2 rfl).deg
      rw [dMap_mul_closed_right R hm hdxQ, dMap_mul_deg0_closed R hyR0 hdyR]
    have h2 : dMap (withPin := withPin) R (xR R * ar2 R * yQ R) = xR R * dMap R (ar2 R) * yQ R := by
      have hm : xR R * ar2 R ∈ gradeBy R ((p1DiagDeg (withPin := withPin))) (-1) := by
        simpa [P1Label.deg] using SetLike.mul_mem_graded hxR0 (HasSpec.ofLabel R .rel2 rfl).deg
      rw [dMap_mul_closed_right R hm hdyQ, dMap_mul_deg0_closed R hxR0 hdxR]
    rw [h1, h2, dMap_pA_rw R,
      dMap_tele3 R (fun k ↦ (HasSpec.ofLabel R (.abv 0 k) rfl).deg) (fun k ↦ dMap_pA_rw R)
        (fun k ↦ (HasSpec.ofLabel R (.abvR 0 k) rfl).deg)
        (dMap_pA R (.abvR 0 0) rfl) (dMap_pA R (.abvR 0 1) rfl)
        (dMap_pA R (.abvR 0 2) rfl) (dMap_pA R (.abvR 0 3) rfl)
        ht0 hdt (fun k ↦ (HasSpec.ofLabel R (.q 0 k) rfl).deg) (fun k ↦ dMap_pA_rw R)
        (dMap_pA R (.qR 0 0) rfl) (dMap_pA R (.qR 0 1) rfl),
      dMap_tele3 R (fun k ↦ (HasSpec.ofLabel R (.abv 1 k) rfl).deg) (fun k ↦ dMap_pA_rw R)
        (fun k ↦ (HasSpec.ofLabel R (.abvR 1 k) rfl).deg)
        (dMap_pA R (.abvR 1 0) rfl) (dMap_pA R (.abvR 1 1) rfl)
        (dMap_pA R (.abvR 1 2) rfl) (dMap_pA R (.abvR 1 3) rfl)
        ht0 hdt (fun k ↦ (HasSpec.ofLabel R (.q 1 k) rfl).deg) (fun k ↦ dMap_pA_rw R)
        (dMap_pA R (.qR 1 0) rfl) (dMap_pA R (.qR 1 1) rfl),
      dMap_tele4 R (fun k ↦ (HasSpec.ofLabel R (.c k) rfl).deg) (fun k ↦ dMap_pA_rw R)
        (fun k ↦ (HasSpec.ofLabel R (.cR k) rfl).deg)
        (dMap_pA R (.cR 0) rfl) (dMap_pA R (.cR 1) rfl) (dMap_pA R (.cR 2) rfl)
        (dMap_pA R (.cR 3) rfl) (dMap_pA R (.cR 4) rfl)
        ht0 hdt (fun k ↦ (HasSpec.ofLabel R (.vz 0 k) rfl).deg) (fun k ↦ dMap_pA_rw R)
        (dMap_pA R (.vzR 0 0) rfl) (dMap_pA R (.vzR 0 1) rfl) (dMap_pA R (.vzR 0 2) rfl)]
    simp only [p1LabelBoundary, mul_add, add_mul, mul_sub, sub_mul]
    abel
  | rel3 k =>
    fin_cases k
    · simp only [p1LabelBoundary, map_sub]
      rw [dMap_mul_deg0_closed R hh1xRd hh1xR, dMap_pA_rw R, dMap_pA_rw R]; simp [p1LabelBoundary]
    · simp only [p1LabelBoundary]
      rw [dMap_mul_deg0_closed R hh1xRd hh1xR, dMap_pA_rw R]; exact mul_zero _
  | rel3S k =>
    fin_cases k
    · simp only [p1LabelBoundary, map_sub, map_add]
      rw [dMap_mul_deg0_closed R hyP0 hdyP, dMap_mul_closed_right R hh0d (dMap_pA R (.abv 2 0) rfl),
        dMap_mul_deg0_closed R hxPh1d hxPh1, dMap_pA_rw R, dMap_pA_rw R, dMap_pA_rw R, dMap_pA_rw R]
      simp only [p1LabelBoundary, mul_sub, sub_mul, mul_assoc]; abel
    · simp only [p1LabelBoundary, map_sub, map_add, map_neg]
      rw [dMap_mul_deg0_closed R hxP0 hdxP, dMap_mul_deg0_closed R hyP0 hdyP,
        dMap_mul_closed_right R hh0d (dMap_pA R (.abv 2 1) rfl),
        dMap_mul_deg0_closed R hxPh1d hxPh1, dMap_pA_rw R, dMap_pA_rw R, dMap_pA_rw R, dMap_pA_rw R, dMap_pA_rw R]
      simp only [p1LabelBoundary, mul_sub, sub_mul, mul_assoc]; abel
    · simp only [p1LabelBoundary, map_sub, map_add, map_neg]
      rw [dMap_mul_deg0_closed R hxP0 hdxP, dMap_mul_closed_right R hh0d (dMap_pA R (.abv 2 2) rfl),
        dMap_mul_deg0_closed R hxPh1d hxPh1, dMap_mul_deg0_closed R hyPh1d hyPh1,
        dMap_pA_rw R, dMap_pA_rw R, dMap_pA_rw R, dMap_pA_rw R]
      simp only [p1LabelBoundary, sub_mul, mul_sub, mul_assoc]; abel
  | rel4 k => exact dMap_lhs4 R k
  | rel4S k =>
    simp only [p1LabelBoundary, map_sub]
    rw [dMap_mul_closed_right R (HasSpec.ofLabel R (.rel4 k.castSucc) rfl).deg hdyQ,
      dMap_mul_closed_right R (HasSpec.ofLabel R (.rel4 k.succ) rfl).deg hdxQ,
      dMap_pA_rw R, dMap_pA_rw R, dMap_corrS4]
    simp only [p1LabelBoundary]; abel
  | rel4U k =>
    simp only [p1LabelBoundary, map_sub]
    rw [dMap_mul_deg0_closed R hyP0 hdyP, dMap_mul_deg0_closed R hxP0 hdxP,
      dMap_pA_rw R, dMap_pA_rw R, dMap_corrU4]
    simp only [p1LabelBoundary]; abel
  | rel4W =>
    simp only [p1LabelBoundary, map_sub, map_add]
    rw [dMap_mul_closed_right R (HasSpec.ofLabel R (.rel4U 0) rfl).deg hdyQ,
      dMap_mul_closed_right R (HasSpec.ofLabel R (.rel4U 1) rfl).deg hdxQ,
      dMap_mul_deg0_closed R hyP0 hdyP, dMap_mul_deg0_closed R hxP0 hdxP,
      dMap_pA_rw R, dMap_pA_rw R, dMap_pA_rw R, dMap_pA_rw R, dMap_corrW4]
    simp only [p1LabelBoundary, Fin.castSucc_zero, Fin.castSucc_one,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, mul_sub, sub_mul, mul_assoc]
    abel
  | rel5 k =>
    fin_cases k
    · simp only [p1LabelBoundary]
      rw [dMap_mul_closed_right R ((HasSpec.ofLabel R .iota1 rfl).mul (HasSpec.ofLabel R (.c 0) rfl)).deg hdt,
        dMap_mul_deg0_closed R hi10 hdi1, dMap_pA_rw R]; simp [p1LabelBoundary]
    · simp only [p1LabelBoundary, map_sub]
      rw [dMap_mul_closed_right R ((HasSpec.ofLabel R .iota1 rfl).mul (HasSpec.ofLabel R (.c 1) rfl)).deg hdt,
        dMap_mul_deg0_closed R hi10 hdi1, dMap_pA_rw R,
        dMap_mul_closed_right R (spec_pa0 R).deg hdg, dMap_pa0]; simp [p1LabelBoundary]
    · simp only [p1LabelBoundary]
      rw [dMap_mul_closed_right R ((HasSpec.ofLabel R .iota1 rfl).mul (HasSpec.ofLabel R (.c 2) rfl)).deg hdt,
        dMap_mul_deg0_closed R hi10 hdi1, dMap_pA_rw R]; simp [p1LabelBoundary]
    · simp only [p1LabelBoundary, map_sub]
      rw [dMap_mul_closed_right R ((HasSpec.ofLabel R .iota1 rfl).mul (HasSpec.ofLabel R (.c 3) rfl)).deg hdt,
        dMap_mul_deg0_closed R hi10 hdi1, dMap_pA_rw R,
        dMap_mul_closed_right R (spec_pa1 R).deg hdg, dMap_pa1]; simp [p1LabelBoundary]
  | rel5S k =>
    have hL : ∀ (x y : pathAlgebra R (P1V withPin)), x ∈ gradeBy R ((p1DiagDeg (withPin := withPin))) (-1) →
        y ∈ gradeBy R ((p1DiagDeg (withPin := withPin))) 0 → dMap R y = 0 →
        dMap R (x * y * at_ R) = dMap R x * y * at_ R := fun x y hx hy hdy ↦ by
      have hxy : x * y ∈ gradeBy R ((p1DiagDeg (withPin := withPin))) (-1) := by simpa [P1Label.deg] using SetLike.mul_mem_graded hx hy
      rw [dMap_mul_closed_right R hxy hdt, dMap_mul_closed_right R hx hdy]
    have hR : ∀ (x y : pathAlgebra R (P1V withPin)), x ∈ gradeBy R ((p1DiagDeg (withPin := withPin))) 0 → dMap R x = 0 →
        y ∈ gradeBy R ((p1DiagDeg (withPin := withPin))) (-1) →
        dMap R (x * y * at_ R) = x * dMap R y * at_ R := fun x y hx hdx hy ↦ by
      have hxy : x * y ∈ gradeBy R ((p1DiagDeg (withPin := withPin))) (-1) := by simpa [P1Label.deg] using SetLike.mul_mem_graded hx hy
      rw [dMap_mul_closed_right R hxy hdt, dMap_mul_deg0_closed R hx hdx]
    fin_cases k
    · simp only [p1LabelBoundary, map_sub, map_add, map_neg]
      rw [dMap_mul_deg0_closed R hyP0 hdyP,
        hL _ _ hiRYd (HasSpec.ofLabel R (.c 0) rfl).deg (dMap_pA_rw R),
        hR _ _ hi00d hdi00 (HasSpec.ofLabel R (.cR 0) rfl).deg,
        dMap_pA_rw R, dMap_pA_rw R, dMap_pA_rw R]
      simp only [p1LabelBoundary, sub_mul, mul_assoc]; abel
    · simp only [p1LabelBoundary, map_sub, map_add, map_neg]
      rw [dMap_mul_deg0_closed R hyP0 hdyP,
        hL _ _ hiRYd (HasSpec.ofLabel R (.c 1) rfl).deg (dMap_pA_rw R),
        hR _ _ hi00d hdi00 (HasSpec.ofLabel R (.cR 1) rfl).deg,
        hL _ _ hiR0d (HasSpec.ofLabel R (.c 0) rfl).deg (dMap_pA_rw R),
        hR _ _ hi01d hdi01 (HasSpec.ofLabel R (.cR 0) rfl).deg,
        dMap_mul_closed_right R (spec_spa0 R).deg hdg, dMap_spa0 R,
        dMap_pA_rw R, dMap_pA_rw R, dMap_pA_rw R, dMap_pA_rw R, dMap_pA_rw R]
      simp only [p1LabelBoundary, sub_mul, mul_sub, mul_assoc]; abel
    · simp only [p1LabelBoundary, map_sub, map_add, map_neg]
      rw [dMap_mul_deg0_closed R hxP0 hdxP,
        hL _ _ hiRXd (HasSpec.ofLabel R (.c 2) rfl).deg (dMap_pA_rw R),
        hR _ _ hi01d hdi01 (HasSpec.ofLabel R (.cR 3) rfl).deg,
        hL _ _ hiR0d (HasSpec.ofLabel R (.c 3) rfl).deg (dMap_pA_rw R),
        hR _ _ hi00d hdi00 (HasSpec.ofLabel R (.cR 4) rfl).deg,
        dMap_pA_rw R, dMap_pA_rw R, dMap_pA_rw R, dMap_pA_rw R, dMap_pA_rw R]
      simp only [p1LabelBoundary, sub_mul, mul_sub, mul_assoc]; abel
    · simp only [p1LabelBoundary, map_sub, map_add, map_neg]
      rw [dMap_mul_deg0_closed R hxP0 hdxP,
        hL _ _ hiRXd (HasSpec.ofLabel R (.c 3) rfl).deg (dMap_pA_rw R),
        hR _ _ hi01d hdi01 (HasSpec.ofLabel R (.cR 4) rfl).deg,
        dMap_mul_closed_right R (spec_spa2 R).deg hdg, dMap_spa2 R,
        dMap_pA_rw R, dMap_pA_rw R, dMap_pA_rw R]
      simp only [p1LabelBoundary, sub_mul, mul_sub, mul_assoc]; abel
    · simp only [p1LabelBoundary, map_sub, map_add, map_neg]
      rw [dMap_mul_deg0_closed R hxP0 hdxP, dMap_mul_deg0_closed R hyP0 hdyP,
        hL _ _ hiRXd (HasSpec.ofLabel R (.c 0) rfl).deg (dMap_pA_rw R),
        hL _ _ hiRYd (HasSpec.ofLabel R (.c 2) rfl).deg (dMap_pA_rw R),
        hR _ _ hi01d hdi01 (HasSpec.ofLabel R (.cR 1) rfl).deg,
        hL _ _ hiR0d (HasSpec.ofLabel R (.c 1) rfl).deg (dMap_pA_rw R),
        hR _ _ hi00d hdi00 (HasSpec.ofLabel R (.cR 2) rfl).deg,
        dMap_pA_rw R, dMap_pA_rw R, dMap_pA_rw R, dMap_pA_rw R, dMap_pA_rw R, dMap_pA_rw R, dMap_pA_rw R]
      simp only [p1LabelBoundary, sub_mul, mul_sub, mul_assoc]; abel
    · simp only [p1LabelBoundary, map_sub, map_add, map_neg]
      rw [dMap_mul_deg0_closed R hxP0 hdxP, dMap_mul_deg0_closed R hyP0 hdyP,
        hL _ _ hiRXd (HasSpec.ofLabel R (.c 1) rfl).deg (dMap_pA_rw R),
        hL _ _ hiRYd (HasSpec.ofLabel R (.c 3) rfl).deg (dMap_pA_rw R),
        hR _ _ hi01d hdi01 (HasSpec.ofLabel R (.cR 2) rfl).deg,
        hL _ _ hiR0d (HasSpec.ofLabel R (.c 2) rfl).deg (dMap_pA_rw R),
        hR _ _ hi00d hdi00 (HasSpec.ofLabel R (.cR 3) rfl).deg,
        dMap_mul_closed_right R (spec_spa1 R).deg hdg, dMap_spa1 R,
        dMap_pA_rw R, dMap_pA_rw R, dMap_pA_rw R, dMap_pA_rw R, dMap_pA_rw R, dMap_pA_rw R, dMap_pA_rw R]
      simp only [p1LabelBoundary, sub_mul, mul_sub, mul_assoc]; abel
  | rel6 k =>
    have hdiff0 : ∀ j : Fin 3, aa R j - av R j ∈ gradeBy R ((p1DiagDeg (withPin := withPin))) 0 := fun j ↦
      sub_mem (HasSpec.ofLabel R (.abv 0 j) rfl).deg (HasSpec.ofLabel R (.abv 2 j) rfl).deg
    have hdiffd : ∀ j : Fin 3, dMap (withPin := withPin) R (aa R j - av R j) = 0 := fun j ↦ by
      rw [map_sub, dMap_pA_rw R, dMap_pA_rw R]; simp [p1LabelBoundary]
    fin_cases k
    · simp only [p1LabelBoundary, map_sub]
      rw [dMap_mul_closed_right R (by simpa [P1Label.deg] using SetLike.mul_mem_graded hi10 (hdiff0 0)) hdt,
        dMap_mul_deg0_closed R hi10 hdi1, hdiffd 0, mul_zero, zero_mul,
        dMap_mul_closed_right R (spec_pa0 R).deg hdg, dMap_pa0, zero_mul, sub_self]
    · simp only [p1LabelBoundary, map_add]
      rw [dMap_mul_closed_right R (by simpa [P1Label.deg] using SetLike.mul_mem_graded hi10 (hdiff0 1)) hdt,
        dMap_mul_deg0_closed R hi10 hdi1, hdiffd 1, mul_zero, zero_mul,
        dMap_mul_closed_right R (HasSpec.ofLabel R (.mn 0) rfl).deg hdg, dMap_pA_rw R]; simp [p1LabelBoundary]
    · simp only [p1LabelBoundary, map_sub]
      rw [dMap_mul_closed_right R (by simpa [P1Label.deg] using SetLike.mul_mem_graded hi10 (hdiff0 2)) hdt,
        dMap_mul_deg0_closed R hi10 hdi1, hdiffd 2, mul_zero, zero_mul,
        dMap_mul_closed_right R (spec_pa1 R).deg hdg, dMap_pa1, zero_mul, sub_self]
  | rel6S k =>
    have hdiff0 : ∀ j : Fin 3, aa R j - av R j ∈ gradeBy R ((p1DiagDeg (withPin := withPin))) 0 := fun j ↦
      sub_mem (HasSpec.ofLabel R (.abv 0 j) rfl).deg (HasSpec.ofLabel R (.abv 2 j) rfl).deg
    have hdiffd : ∀ j : Fin 3, dMap (withPin := withPin) R (aa R j - av R j) = 0 := fun j ↦ by
      rw [map_sub, dMap_pA_rw R, dMap_pA_rw R]; simp [p1LabelBoundary]
    have hdiffR : ∀ j : Fin 4, aaR R j - avR R j ∈ gradeBy R ((p1DiagDeg (withPin := withPin))) (-1) := fun j ↦
      sub_mem (HasSpec.ofLabel R (.abvR 0 j) rfl).deg (HasSpec.ofLabel R (.abvR 2 j) rfl).deg
    have hL : ∀ (x : pathAlgebra R (P1V withPin)) (j : Fin 3), x ∈ gradeBy R ((p1DiagDeg (withPin := withPin))) (-1) →
        dMap R (x * (aa R j - av R j) * at_ R) = dMap R x * (aa R j - av R j) * at_ R := fun x j hx ↦ by
      have hxy : x * (aa R j - av R j) ∈ gradeBy R ((p1DiagDeg (withPin := withPin))) (-1) := by
        simpa [P1Label.deg] using SetLike.mul_mem_graded hx (hdiff0 j)
      rw [dMap_mul_closed_right R hxy hdt, dMap_mul_closed_right R hx (hdiffd j)]
    have hR : ∀ (x : pathAlgebra R (P1V withPin)) (j : Fin 4), x ∈ gradeBy R ((p1DiagDeg (withPin := withPin))) 0 → dMap R x = 0 →
        dMap R (x * (aaR R j - avR R j) * at_ R) = x * dMap R (aaR R j - avR R j) * at_ R := fun x j hx hdx ↦ by
      have hxy : x * (aaR R j - avR R j) ∈ gradeBy R ((p1DiagDeg (withPin := withPin))) (-1) := by
        simpa [P1Label.deg] using SetLike.mul_mem_graded hx (hdiffR j)
      rw [dMap_mul_closed_right R hxy hdt, dMap_mul_deg0_closed R hx hdx]
    fin_cases k
    · simp only [p1LabelBoundary, map_sub, map_add, map_neg]
      rw [dMap_mul_deg0_closed R hyP0 hdyP, hL _ 0 hiRYd, hR _ 0 hi00d hdi00,
        dMap_mul_closed_right R (spec_spa0 R).deg hdg, dMap_spa0 R,
        map_sub, dMap_pA_rw R, dMap_pA_rw R, dMap_pA_rw R, dMap_pA_rw R]
      simp only [p1LabelBoundary, sub_mul, mul_sub, mul_assoc]; abel
    · simp only [p1LabelBoundary, map_sub, map_add, map_neg]
      rw [dMap_mul_deg0_closed R hyP0 hdyP, hL _ 1 hiRYd, hR _ 1 hi00d hdi00,
        hL _ 0 hiR0d, hR _ 0 hi01d hdi01,
        dMap_mul_closed_right R (HasSpec.ofLabel R (.mnR 0 false) rfl).deg hdg,
        map_sub, map_sub, dMap_pA_rw R, dMap_pA_rw R, dMap_pA_rw R, dMap_pA_rw R, dMap_pA_rw R, dMap_pA_rw R, dMap_pA_rw R, dMap_pA_rw R]
      simp only [p1LabelBoundary, sub_mul, mul_sub, mul_add, mul_assoc]; abel
    · simp only [p1LabelBoundary, map_sub, map_add, map_neg]
      rw [dMap_mul_deg0_closed R hxP0 hdxP, hL _ 1 hiRXd, hR _ 2 hi01d hdi01,
        hL _ 2 hiR0d, hR _ 3 hi00d hdi00,
        dMap_mul_closed_right R (HasSpec.ofLabel R (.mnR 0 true) rfl).deg hdg,
        map_sub, map_sub, dMap_pA_rw R, dMap_pA_rw R, dMap_pA_rw R, dMap_pA_rw R, dMap_pA_rw R, dMap_pA_rw R, dMap_pA_rw R, dMap_pA_rw R]
      simp only [p1LabelBoundary, sub_mul, mul_sub, mul_add, mul_assoc]; abel
    · simp only [p1LabelBoundary, map_sub, map_add, map_neg]
      rw [dMap_mul_deg0_closed R hxP0 hdxP, hL _ 2 hiRXd, hR _ 3 hi01d hdi01,
        dMap_mul_closed_right R (spec_spa2 R).deg hdg, dMap_spa2 R,
        map_sub, dMap_pA_rw R, dMap_pA_rw R, dMap_pA_rw R, dMap_pA_rw R]
      simp only [p1LabelBoundary, sub_mul, mul_sub, mul_assoc]; abel
    · simp only [p1LabelBoundary, map_sub, map_add, map_neg]
      rw [dMap_mul_deg0_closed R hxP0 hdxP, dMap_mul_deg0_closed R hyP0 hdyP,
        hL _ 0 hiRXd, hL _ 2 hiRYd, hR _ 1 hi01d hdi01, hL _ 1 hiR0d, hR _ 2 hi00d hdi00,
        dMap_mul_closed_right R (spec_spa1 R).deg hdg, dMap_spa1 R,
        map_sub, map_sub, dMap_pA_rw R, dMap_pA_rw R, dMap_pA_rw R, dMap_pA_rw R, dMap_pA_rw R, dMap_pA_rw R, dMap_pA_rw R, dMap_pA_rw R, dMap_pA_rw R]
      simp only [p1LabelBoundary, sub_mul, mul_sub, mul_assoc]; abel
  | rel7_1 =>
    have hdot := dMap_dot3 R (fun k ↦ (HasSpec.ofLabel R (.abv 1 k) rfl).deg) (fun k ↦ dMap_pA R (.abv 1 k) rfl)
      ht0 hdt (fun k ↦ dMap_pA R (.q 0 k) rfl)
    have hmg : ∀ (x : pathAlgebra R (P1V withPin)) (k : Fin 3),
        x ∈ gradeBy R ((p1DiagDeg (withPin := withPin))) 0 → dMap R x = 0 →
        dMap R (x * ag R * aq1 R k) = 0 := fun x k hx hdx ↦ by
      have h1 : dMap R (x * ag R) = 0 := by rw [dMap_mul_deg0_closed R hx hdx, hdg, mul_zero]
      have hx1 : x * ag R ∈ gradeBy R ((p1DiagDeg (withPin := withPin))) 0 := by simpa [P1Label.deg] using SetLike.mul_mem_graded hx hg0
      rw [dMap_mul_deg0_closed R hx1 h1, dMap_pA_rw R]; exact mul_zero _
    simp only [p1LabelBoundary, map_add, map_sub]
    rw [dMap_mul_deg0_closed R hi10 hdi1, hdot, mul_zero,
      hmg _ 0 (spec_pb0 R).deg (dMap_pb0 R),
      hmg _ 1 (HasSpec.ofLabel R (.mn 1) rfl).deg (dMap_pA_rw R),
      hmg _ 2 (spec_pb1 R).deg (dMap_pb1 R)]
    simp
  | rel7_0 =>
    have hdot := dMap_dot3 R (fun k ↦ (HasSpec.ofLabel R (.abv 1 k) rfl).deg) (fun k ↦ dMap_pA R (.abv 1 k) rfl)
      ht0 hdt (fun k ↦ dMap_pA R (.q 0 k) rfl)
    have hi00xR : dMap (withPin := withPin) R (aiota00 R * xR R) = 0 := by
      rw [dMap_mul_deg0_closed R hi00d hdi00, hdxR, mul_zero]
    have hi00xRd : aiota00 R * xR R ∈ gradeBy R ((p1DiagDeg (withPin := withPin))) 0 := by
      simpa [P1Label.deg] using SetLike.mul_mem_graded hi00d hxR0
    have h1 : dMap (withPin := withPin) R (xP R * pb0 R) = 0 := by
      rw [dMap_mul_deg0_closed R hxP0 hdxP, dMap_pb0, mul_zero]
    have h1d : xP R * pb0 R ∈ gradeBy R ((p1DiagDeg (withPin := withPin))) 0 := by
      simpa [P1Label.deg] using SetLike.mul_mem_graded hxP0 (spec_pb0 R).deg
    have h2 : dMap (withPin := withPin) R (xP R * pb0 R * ag R) = 0 := by
      rw [dMap_mul_deg0_closed R h1d h1, hdg, mul_zero]
    have h2d : xP R * pb0 R * ag R ∈ gradeBy R ((p1DiagDeg (withPin := withPin))) 0 := by
      simpa [P1Label.deg] using SetLike.mul_mem_graded h1d hg0
    simp only [p1LabelBoundary, map_add]
    rw [dMap_mul_deg0_closed R hi00xRd hi00xR, hdot, mul_zero,
      dMap_mul_deg0_closed R h2d h2, dMap_pA_rw R]; simp [p1LabelBoundary]
  | rel7S isX =>
    have hdot_deg : dot3 R (ab R) (at_ R) (aq0 R) ∈ gradeBy R ((p1DiagDeg (withPin := withPin))) 0 :=
      (spec_dot3 R (fun k ↦ HasSpec.ofLabel R (.abv 1 k) rfl) (HasSpec.ofLabel R .t rfl)
        (fun k ↦ HasSpec.ofLabel R (.q 0 k) rfl)).deg
    have hdot_d : dMap (withPin := withPin) R (dot3 R (ab R) (at_ R) (aq0 R)) = 0 :=
      dMap_dot3 R (fun k ↦ (HasSpec.ofLabel R (.abv 1 k) rfl).deg) (fun k ↦ dMap_pA R (.abv 1 k) rfl)
        ht0 hdt (fun k ↦ dMap_pA R (.q 0 k) rfl)
    have htele := dMap_tele3 R (ψ := aq0 R) (ψR := aq0R R)
      (fun k ↦ (HasSpec.ofLabel R (.abv 1 k) rfl).deg) (fun k ↦ dMap_pA R (.abv 1 k) rfl)
      (fun k ↦ (HasSpec.ofLabel R (.abvR 1 k) rfl).deg)
      (dMap_pA R (.abvR 1 0) rfl) (dMap_pA R (.abvR 1 1) rfl)
      (dMap_pA R (.abvR 1 2) rfl) (dMap_pA R (.abvR 1 3) rfl)
      ht0 hdt (fun k ↦ (HasSpec.ofLabel R (.q 0 k) rfl).deg) (fun k ↦ dMap_pA R (.q 0 k) rfl)
      (dMap_pA R (.qR 0 0) rfl) (dMap_pA R (.qR 0 1) rfl)
    have hLq : ∀ (x q : pathAlgebra R (P1V withPin)), x ∈ gradeBy R ((p1DiagDeg (withPin := withPin))) (-1) → dMap R q = 0 →
        dMap R (x * dot3 R (ab R) (at_ R) (aq0 R) * q) =
          dMap R x * dot3 R (ab R) (at_ R) (aq0 R) * q := fun x q hx hdq ↦ by
      have h1 : x * dot3 R (ab R) (at_ R) (aq0 R) ∈ gradeBy R ((p1DiagDeg (withPin := withPin))) (-1) := by
        simpa [P1Label.deg] using SetLike.mul_mem_graded hx hdot_deg
      rw [dMap_mul_closed_right R h1 hdq, dMap_mul_closed_right R hx hdot_d]
    have hG : ∀ (x : pathAlgebra R (P1V withPin)) (k : Fin 3) (q : pathAlgebra R (P1V withPin)),
        x ∈ gradeBy R ((p1DiagDeg (withPin := withPin))) (-1) → dMap R q = 0 →
        dMap R (x * ag R * aq1 R k * q) = dMap R x * ag R * aq1 R k * q := fun x k q hx hdq ↦ by
      have h1 : x * ag R ∈ gradeBy R ((p1DiagDeg (withPin := withPin))) (-1) := by simpa [P1Label.deg] using SetLike.mul_mem_graded hx hg0
      have h2 : x * ag R * aq1 R k ∈ gradeBy R ((p1DiagDeg (withPin := withPin))) (-1) := by
        simpa [P1Label.deg] using SetLike.mul_mem_graded h1 (HasSpec.ofLabel R (.q 1 k) rfl).deg
      rw [dMap_mul_closed_right R h2 hdq, dMap_mul_closed_right R h1 (dMap_pA_rw R),
        dMap_mul_closed_right R hx hdg]
    cases isX
    · have h1 : dMap (withPin := withPin) R (yP R * pb1 R * ag R * aq1R R 1) =
          yP R * pb1 R * ag R * dMap R (aq1R R 1) := by
        have ha : dMap (withPin := withPin) R (yP R * pb1 R) = 0 := by rw [dMap_mul_deg0_closed R hyP0 hdyP, dMap_pb1, mul_zero]
        have had : yP R * pb1 R ∈ gradeBy R ((p1DiagDeg (withPin := withPin))) 0 := by
          simpa [P1Label.deg] using SetLike.mul_mem_graded hyP0 (spec_pb1 R).deg
        have hb : dMap (withPin := withPin) R (yP R * pb1 R * ag R) = 0 := by rw [dMap_mul_deg0_closed R had ha, hdg, mul_zero]
        have hbd : yP R * pb1 R * ag R ∈ gradeBy R ((p1DiagDeg (withPin := withPin))) 0 := by
          simpa [P1Label.deg] using SetLike.mul_mem_graded had hg0
        exact dMap_mul_deg0_closed R hbd hb _
      have hyPr : dMap (withPin := withPin) R (yP R * ar7_1 R * xQ R) = yP R * dMap R (ar7_1 R) * xQ R := by
        have hm : yP R * ar7_1 R ∈ gradeBy R ((p1DiagDeg (withPin := withPin))) (-1) := by
          simpa [P1Label.deg] using SetLike.mul_mem_graded hyP0 (HasSpec.ofLabel R .rel7_1 rfl).deg
        rw [dMap_mul_closed_right R hm hdxQ, dMap_mul_deg0_closed R hyP0 hdyP]
      simp only [p1LabelBoundary, map_sub, map_add, map_neg]
      rw [dMap_mul_closed_right R (HasSpec.ofLabel R .rel7_0 rfl).deg hdyQ, hyPr,
        dMap_mul_deg0_closed R hi00d hdi00, htele, hLq _ _ hiRYd hdxQ,
        hG _ 1 _ (spec_spb1 R).deg hdyQ, h1,
        hG _ 0 _ (spec_spb0 R).deg hdxQ,
        hG _ 1 _ (HasSpec.ofLabel R (.mnR 1 false) rfl).deg hdxQ,
        dMap_spb1 R, dMap_spb0 R, dMap_pA_rw R, dMap_pA_rw R, dMap_pA_rw R, dMap_pA_rw R, dMap_pA_rw R]
      simp only [p1LabelBoundary, mul_add, add_mul, mul_sub, sub_mul, mul_assoc]
      abel
    · have h1 : dMap (withPin := withPin) R (xP R * pb0 R * ag R * aq1R R 0) =
          xP R * pb0 R * ag R * dMap R (aq1R R 0) := by
        have ha : dMap (withPin := withPin) R (xP R * pb0 R) = 0 := by rw [dMap_mul_deg0_closed R hxP0 hdxP, dMap_pb0, mul_zero]
        have had : xP R * pb0 R ∈ gradeBy R ((p1DiagDeg (withPin := withPin))) 0 := by
          simpa [P1Label.deg] using SetLike.mul_mem_graded hxP0 (spec_pb0 R).deg
        have hb : dMap (withPin := withPin) R (xP R * pb0 R * ag R) = 0 := by rw [dMap_mul_deg0_closed R had ha, hdg, mul_zero]
        have hbd : xP R * pb0 R * ag R ∈ gradeBy R ((p1DiagDeg (withPin := withPin))) 0 := by
          simpa [P1Label.deg] using SetLike.mul_mem_graded had hg0
        exact dMap_mul_deg0_closed R hbd hb _
      have hxPr : dMap (withPin := withPin) R (xP R * ar7_1 R * yQ R) = xP R * dMap R (ar7_1 R) * yQ R := by
        have hm : xP R * ar7_1 R ∈ gradeBy R ((p1DiagDeg (withPin := withPin))) (-1) := by
          simpa [P1Label.deg] using SetLike.mul_mem_graded hxP0 (HasSpec.ofLabel R .rel7_1 rfl).deg
        rw [dMap_mul_closed_right R hm hdyQ, dMap_mul_deg0_closed R hxP0 hdxP]
      simp only [p1LabelBoundary, map_sub, map_add, map_neg]
      rw [dMap_mul_closed_right R (HasSpec.ofLabel R .rel7_0 rfl).deg hdxQ, hxPr,
        hLq _ _ hiR0d hdxQ, dMap_mul_deg0_closed R hi01d hdi01, htele, hLq _ _ hiRXd hdyQ,
        h1, hG _ 1 _ (HasSpec.ofLabel R (.mnR 1 true) rfl).deg hdyQ,
        hG _ 2 _ (spec_spb2 R).deg hdyQ,
        dMap_spb2 R, dMap_pA_rw R, dMap_pA_rw R, dMap_pA_rw R, dMap_pA_rw R, dMap_pA_rw R, dMap_pA_rw R]
      simp only [p1LabelBoundary, mul_add, add_mul, mul_sub, sub_mul, mul_assoc]
      abel

end Differential

/-! ## Section 4: Exported `FiniteDirectedDGA`s `A₀` (`p1DiagFD`) and `A` (`p1PinFD`) -/

/-- The ordered quiver DG data for `A₀` (`withPin = false`) or `A` (`withPin = true`). -/
def p1Data (R : Type) [CommRing R] (withPin : Bool) :
    @OrderedQuiverDGData R _ 8 (p1DiagQuiver withPin) :=
  letI : Quiver.{0} (Fin 8) := p1DiagQuiver withPin
  { degree := @p1DiagDeg withPin
    boundary := @p1DiagBoundary R _ withPin
    boundary_left := @p1DiagBoundary_left R _ withPin
    boundary_right := @p1DiagBoundary_right R _ withPin
    boundary_degree := @p1DiagBoundary_degree R _ withPin
    boundary_closed := @p1DiagBoundary_closed R _ withPin
    decreases := fun a ↦ by
      have h := a.1.tgt_lt_src
      rwa [a.2.2.1, a.2.2.2] at h }

/-- The 8-vertex projective-line DG algebra `A₀` (without the pin `η`). -/
def p1DiagFD (R : Type) [CommRing R] : FiniteDirectedDGA R :=
  letI : Quiver.{0} (Fin 8) := p1DiagQuiver false
  letI : ∀ i j : Fin 8, DecidableEq (i ⟶ j) :=
    fun i j ↦ inferInstanceAs (DecidableEq (P1DiagHom false i j))
  letI : ∀ i j : Fin 8, Finite (i ⟶ j) :=
    fun i j ↦ inferInstanceAs (Finite (P1DiagHom false i j))
  (p1Data R false).finiteDirectedDGA

/-- The 8-vertex projective-line DG algebra `A = A₀⟨η | dη = g - t⟩` (with the pin `η`). -/
def p1PinFD (R : Type) [CommRing R] : FiniteDirectedDGA R :=
  letI : Quiver.{0} (Fin 8) := p1DiagQuiver true
  letI : ∀ i j : Fin 8, DecidableEq (i ⟶ j) :=
    fun i j ↦ inferInstanceAs (DecidableEq (P1DiagHom true i j))
  letI : ∀ i j : Fin 8, Finite (i ⟶ j) :=
    fun i j ↦ inferInstanceAs (Finite (P1DiagHom true i j))
  (p1Data R true).finiteDirectedDGA

end IntegralARC.ProjectiveLine
