/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.Localization

/-! # Locality of the graph modules `L_n` for `𝒰` and `𝒱`

Verifies that over every commutative ring `R`, for both `withPin = true` (`A`) and
`withPin = false` (`A₀`):
- `L_n` (`graphModPin R n` / `graphModDiag R n`) has acyclic `twistHomCx` against all 10 tests of
  `p1TestsU R withPin` for every `n : ℕ` (so `L_n ∈ 𝒰, 𝒰₀`).
- `L_{n+1}` has acyclic `twistHomCx` against all 12 tests of `p1TestsV R withPin` for every `n : ℕ`
  (so `L_{n+1} ∈ 𝒱, 𝒱₀`).

Combined with `drinHom_compactLocalization`, this shows `L_n` lies in the essential image of
derived restriction along `p1LocUHom` and `L_{n+1}` lies in the essential image of derived
restriction along `p1LocVHom`.
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra DifferentialGraded DifferentialGradedModule
  MulOpposite IntegralARC.Lift IntegralARC.Kernel
open scoped BigOperators

/-! ## Section 1: Zero-differential reduction for `twistHomCx` -/

section ZeroDiffAcyclic

variable {R : Type} [CommRing R] {withPin : Bool}

/-- Place a pair `(x0, x1)` at vertex `v` in `D.Carrier`, `0` elsewhere. -/
def putV (D : P1ZeroDiffRaw R) (v : Fin 8)
    (x0 : Fin (D.dim0 v) → R) (x1 : Fin (D.dim1 v) → R) : D.Carrier :=
  fun w ↦ if h : w = v then h ▸ (x0, x1) else 0

lemma putV_self (D : P1ZeroDiffRaw R) (v : Fin 8)
    (x0 : Fin (D.dim0 v) → R) (x1 : Fin (D.dim1 v) → R) :
    putV D v x0 x1 v = (x0, x1) := by
  simp [putV]

lemma putV_ne (D : P1ZeroDiffRaw R) {v w : Fin 8} (h : w ≠ v)
    (x0 : Fin (D.dim0 v) → R) (x1 : Fin (D.dim1 v) → R) :
    putV D v x0 x1 w = 0 := by
  simp [putV, h]

lemma projV_putV (D : P1ZeroDiffRaw R) (v : Fin 8)
    (x0 : Fin (D.dim0 v) → R) (x1 : Fin (D.dim1 v) → R) :
    D.projV v (putV D v x0 x1) = putV D v x0 x1 := by
  funext w
  by_cases h : w = v
  · subst h; simp [P1ZeroDiffRaw.projV, putV]
  · simp [P1ZeroDiffRaw.projV, putV, h]

lemma putV_mem_degSub_zero (D : P1ZeroDiffRaw R) (v : Fin 8) (x0 : Fin (D.dim0 v) → R) :
    putV D v x0 0 ∈ D.degSub 0 := by
  simp only [P1ZeroDiffRaw.degSub, ↓reduceIte, Submodule.mem_mk, AddSubmonoid.mem_mk,
    AddSubsemigroup.mem_mk, Set.mem_setOf_eq]
  intro w
  by_cases h : w = v
  · subst h; simp [putV]
  · simp [putV, h]

lemma putV_mem_degSub_one (D : P1ZeroDiffRaw R) (v : Fin 8) (x1 : Fin (D.dim1 v) → R) :
    putV D v 0 x1 ∈ D.degSub 1 := by
  simp only [P1ZeroDiffRaw.degSub, one_ne_zero, ↓reduceIte, Submodule.mem_mk, AddSubmonoid.mem_mk,
    AddSubsemigroup.mem_mk, Set.mem_setOf_eq]
  intro w
  by_cases h : w = v
  · subst h; simp [putV]
  · simp [putV, h]

lemma eq_zero_of_mem_degSub_of_ne {D : P1ZeroDiffRaw R} {q : ℤ} {x : D.Carrier}
    (hx : x ∈ D.degSub q) (h0 : q ≠ 0) (h1 : q ≠ 1) : x = 0 := by
  rw [D.degSub_eq_bot h0 h1] at hx; exact hx

lemma snd_eq_zero_of_mem_degSub_zero {D : P1ZeroDiffRaw R} {x : D.Carrier}
    (hx : x ∈ D.degSub 0) (v : Fin 8) : (x v).2 = 0 := by
  simp only [P1ZeroDiffRaw.degSub, ↓reduceIte, Submodule.mem_mk, AddSubmonoid.mem_mk,
    AddSubsemigroup.mem_mk, Set.mem_setOf_eq] at hx
  exact hx v

lemma fst_eq_zero_of_mem_degSub_one {D : P1ZeroDiffRaw R} {x : D.Carrier}
    (hx : x ∈ D.degSub 1) (v : Fin 8) : (x v).1 = 0 := by
  simp only [P1ZeroDiffRaw.degSub, one_ne_zero, ↓reduceIte, Submodule.mem_mk, AddSubmonoid.mem_mk,
    AddSubsemigroup.mem_mk, Set.mem_setOf_eq] at hx
  exact hx v

lemma apply_ne_of_projV_eq {D : P1ZeroDiffRaw R} {v w : Fin 8} {x : D.Carrier}
    (hx : D.projV v x = x) (h : w ≠ v) : x w = 0 := by
  rw [← hx]; exact D.projV_apply_ne h x

/-- For a zero-differential module `Y = D.toDGMod withPin hclosed`, `twistHomCx Y t` is acyclic
whenever for every degree `p` every `δ`-cocycle is a `δ`-coboundary (ignoring the sign `-(-1)^p`). -/
lemma zeroDiff_twistHomCx_acyclic (D : P1ZeroDiffRaw R)
    (hclosed : ∀ l : P1Label, (withPin = true ∨ l.isPin = false) →
      D.action withPin (p1LabelBoundary R l) = 0)
    (t : P1Test R withPin)
    (hex : ∀ (p : ℤ) (z : Fin (dtSz t) → D.Carrier),
      (∀ a, z a ∈ D.degSub (dtDeg t a + (p + 1)) ∧ D.projV (dtV t a) (z a) = z a) →
      (∀ b, ∑ c, (D.action withPin (dtDel t c b)).unop (z c) = 0) →
      ∃ w : Fin (dtSz t) → D.Carrier,
        (∀ a, w a ∈ D.degSub (dtDeg t a + p) ∧ D.projV (dtV t a) (w a) = w a) ∧
        ∀ b, ∑ c, (D.action withPin (dtDel t c b)).unop (w c) = z b) :
    letI : Quiver.{0} (Fin 8) := p1DiagQuiver withPin
    (twistHomCx (D.toDGMod withPin hclosed) t).Acyclic := by
  letI : Quiver.{0} (Fin 8) := p1DiagQuiver withPin
  let Y := D.toDGMod withPin hclosed
  intro p z hz hdz
  have hz' : ∀ a, z a ∈ D.degSub (t.deg a + (p + 1)) ∧ D.projV (t.v a) (z a) = z a := fun a ↦ by
    obtain ⟨h1, h2⟩ := hz a
    refine ⟨h1, ?_⟩
    change (D.action withPin (vertexIdempotent R (P1V.of withPin (t.v a)))).unop (z a) = z a at h2
    rwa [D.action_vertexIdempotent] at h2
  have hdz' : ∀ b, ∑ c, (D.action withPin (t.δ c b)).unop (z c) = 0 := fun b ↦ by
    have hb := congrFun hdz b
    rw [twistHomD_apply_of_mem Y t hz b] at hb
    change (0 : D.Carrier) - ((p + 1).negOnePow : ℤ) • ∑ c, (D.action withPin (t.δ c b)).unop (z c) = 0 at hb
    rw [zero_sub, neg_eq_zero] at hb
    have := congrArg (((p + 1).negOnePow : ℤ) • ·) hb
    rwa [smul_smul, dSign_sq, one_zsmul, smul_zero] at this
  obtain ⟨w, hw, hdw⟩ := hex p z hz' hdz'
  let s : ℤ := -(p.negOnePow : ℤ)
  have hwm : (fun a ↦ s • w a) ∈ twistHomGr Y t p := fun a ↦
    ⟨zsmul_mem (hw a).1 s, by
      change (D.action withPin (vertexIdempotent R (P1V.of withPin (t.v a)))).unop (s • w a) = s • w a
      rw [map_zsmul, D.action_vertexIdempotent]; exact congrArg (s • ·) (hw a).2⟩
  refine ⟨fun a ↦ s • w a, hwm, ?_⟩
  · funext b
    rw [twistHomD_apply_of_mem Y t hwm b]
    change (0 : D.Carrier) - (p.negOnePow : ℤ) • ∑ c, (D.action withPin (t.δ c b)).unop (s • w c) = z b
    have h1 : ∑ c, (D.action withPin (t.δ c b)).unop (s • w c) =
        s • ∑ c, (D.action withPin (t.δ c b)).unop (w c) := by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun c _ ↦ map_zsmul _ s (w c)
    rw [h1, smul_smul, show (p.negOnePow : ℤ) * s = -1 from by
      dsimp [s]; rw [mul_neg, dSign_sq], neg_one_zsmul, zero_sub, neg_neg]
    exact hdw b

/-- Action of `a : pathAlgebra R (P1V withPin)` in `D`, extracting `(fst, snd)` at vertex `v`. -/
abbrev actV (D : P1ZeroDiffRaw R) (withPin : Bool) (a : pathAlgebra R (P1V withPin))
    (x : D.Carrier) : D.Carrier :=
  (D.action withPin a).unop x

/-- Specialization of `zeroDiff_twistHomCx_acyclic` to `mkP1Test`, exposing `s, v, deg, δ` directly. -/
lemma zeroDiff_mkP1Test_acyclic (D : P1ZeroDiffRaw R)
    (hclosed : ∀ l : P1Label, (withPin = true ∨ l.isPin = false) →
      D.action withPin (p1LabelBoundary R l) = 0)
    (s : ℕ) (v : Fin s → P1V withPin) (deg : Fin s → ℤ)
    (δ : Fin s → Fin s → pathAlgebra R (P1V withPin))
    (hspec : ∀ j i, HasSpec R (v j) (v i) (deg i - deg j + 1) (δ j i))
    (htri : ∀ j i, i.1 ≤ j.1 → δ j i = 0)
    (hmc : ∀ j l, j.1 < l.1 → ∑ i, δ j i * δ i l + ((deg j).negOnePow : ℤ) • dP1 R (δ j l) = 0)
    (hex : ∀ (p : ℤ) (z : Fin s → D.Carrier),
      (∀ a, z a ∈ D.degSub (deg a + (p + 1)) ∧ D.projV (v a).toFin (z a) = z a) →
      (∀ b, ∑ c, actV D withPin (δ c b) (z c) = 0) →
      ∃ w : Fin s → D.Carrier,
        (∀ a, w a ∈ D.degSub (deg a + p) ∧ D.projV (v a).toFin (w a) = w a) ∧
        ∀ b, ∑ c, actV D withPin (δ c b) (w c) = z b) :
    letI : Quiver.{0} (Fin 8) := p1DiagQuiver withPin
    (twistHomCx (D.toDGMod withPin hclosed) (mkP1Test R s v deg δ hspec htri hmc)).Acyclic :=
  zeroDiff_twistHomCx_acyclic D hclosed (mkP1Test R s v deg δ hspec htri hmc) hex

lemma actV_zero (D : P1ZeroDiffRaw R) (x : D.Carrier) : actV D withPin 0 x = 0 := by
  simp [actV]

lemma actV_add (D : P1ZeroDiffRaw R) (a b : pathAlgebra R (P1V withPin)) (x : D.Carrier) :
    actV D withPin (a + b) x = actV D withPin a x + actV D withPin b x := by
  simp [actV]

lemma actV_sub (D : P1ZeroDiffRaw R) (a b : pathAlgebra R (P1V withPin)) (x : D.Carrier) :
    actV D withPin (a - b) x = actV D withPin a x - actV D withPin b x := by
  simp [actV]

lemma actV_neg (D : P1ZeroDiffRaw R) (a : pathAlgebra R (P1V withPin)) (x : D.Carrier) :
    actV D withPin (-a) x = -actV D withPin a x := by
  simp [actV]

lemma actV_mul (D : P1ZeroDiffRaw R) (a b : pathAlgebra R (P1V withPin)) (x : D.Carrier) :
    actV D withPin (a * b) x = actV D withPin b (actV D withPin a x) := by
  simp [actV]

lemma actV_pA (D : P1ZeroDiffRaw R) (l : P1Label) (hl : l.isPin = false) (x : D.Carrier) :
    actV D withPin (pA R l hl) x = D.labelEnd l x := by
  simp [actV, D.action_pA]

/-- Clean equality helper for two `D.Carrier` elements supported at vertex `v`. -/
lemma carrier_eq_of_projV {D : P1ZeroDiffRaw R} {v : Fin 8} {x y : D.Carrier}
    (hx : D.projV v x = x) (hy : D.projV v y = y) (hv : x v = y v) : x = y := by
  funext w
  by_cases h : w = v
  · subst h; exact hv
  · rw [apply_ne_of_projV_eq hx h, apply_ne_of_projV_eq hy h]

lemma actV_projV_of_hasSpec (D : P1ZeroDiffRaw R) {j i : P1V withPin} {d : ℤ}
    {a : pathAlgebra R (P1V withPin)} (ha : HasSpec R j i d a) (x : D.Carrier) :
    D.projV i.toFin (actV D withPin a x) = actV D withPin a x := by
  rw [← ha.right, actV_mul]
  unfold actV
  rw [D.action_vertexIdempotent]
  exact congrFun (congrArg DFunLike.coe (D.projV_comp_projV i.toFin i.toFin)) _
    |>.trans (by simp)

lemma actV_projV (D : P1ZeroDiffRaw R) {j : P1V withPin} {v : Fin 8} {d : ℤ}
    {a : pathAlgebra R (P1V withPin)} (ha : HasSpec R j (P1V.of withPin v) d a) (x : D.Carrier) :
    D.projV v (actV D withPin a x) = actV D withPin a x :=
  actV_projV_of_hasSpec D ha x

lemma graphAct_pA_00 {n : ℕ} (l : P1Label) (hl : l.isPin = false) (hd : l.deg = 0)
    (x : (graphRaw R n).Carrier) :
    (actV (graphRaw R n) withPin (pA R l hl) x l.src) =
      (graphAct00 R n l hd (x l.tgt).1, graphAct11 R n l hd (x l.tgt).2) := by
  rw [actV_pA, P1ZeroDiffRaw.labelEnd_apply_self, dite_eq_left hd]

lemma graphAct_pA_10 {n : ℕ} (l : P1Label) (hl : l.isPin = false) (hd : l.deg = -1)
    (x : (graphRaw R n).Carrier) :
    (actV (graphRaw R n) withPin (pA R l hl) x l.src) =
      (graphAct10 R n l hd (x l.tgt).2, 0) := by
  rw [actV_pA, P1ZeroDiffRaw.labelEnd_apply_self, dite_eq_right (by omega : l.deg ≠ 0),
    dite_eq_left hd]

lemma graphRaw_cone3_acyclic (n : ℕ) (v₀ v₁ v₂ : Fin 8)
    (f g h : pathAlgebra R (P1V withPin))
    (hf : Closed0 R (P1V.of withPin v₀) (P1V.of withPin v₁) f)
    (hg : Closed0 R (P1V.of withPin v₁) (P1V.of withPin v₂) g)
    (hh : HasSpec R (P1V.of withPin v₀) (P1V.of withPin v₂) (-1) h)
    (hdh : dP1 R h = f * g)
    (hv2 : graphDim1 n v₂ = 0)
    (f0 : (Fin (graphDim0 n v₀) → R) → (Fin (graphDim0 n v₁) → R))
    (f1 : (Fin (graphDim1 n v₀) → R) → (Fin (graphDim1 n v₁) → R))
    (g0 : (Fin (graphDim0 n v₁) → R) → (Fin (graphDim0 n v₂) → R))
    (h10 : (Fin (graphDim1 n v₀) → R) → (Fin (graphDim0 n v₂) → R))
    (hf0 : ∀ x : (graphRaw R n).Carrier, (x v₀).2 = 0 → actV (graphRaw R n) withPin f x v₁ = (f0 (x v₀).1, 0))
    (hf1 : ∀ x : (graphRaw R n).Carrier, (x v₀).1 = 0 → actV (graphRaw R n) withPin f x v₁ = (0, f1 (x v₀).2))
    (hg0 : ∀ x : (graphRaw R n).Carrier, (x v₁).2 = 0 → actV (graphRaw R n) withPin g x v₂ = (g0 (x v₁).1, 0))
    (hh10 : ∀ x : (graphRaw R n).Carrier, (x v₀).1 = 0 → actV (graphRaw R n) withPin h x v₂ = (h10 (x v₀).2, 0))
    (h_inj0 : ∀ x, f0 x = 0 → x = 0)
    (h_mid : ∀ y0 x1, g0 y0 + h10 x1 = 0 → f1 x1 = 0 → ∃ x0, f0 x0 = y0 ∧ x1 = 0)
    (h_surj : ∀ u v, ∃ w0 w1, f1 w0 = v ∧ g0 w1 + h10 w0 = u) :
    letI : Quiver.{0} (Fin 8) := p1DiagQuiver withPin
    (twistHomCx ((graphRaw R n).toDGMod withPin (graphRaw_closed R withPin n))
      (mkCone3 R (P1V.of withPin v₀) (P1V.of withPin v₁) (P1V.of withPin v₂) f g h hf hg hh hdh)).Acyclic := by
  set D := graphRaw R n
  unfold mkCone3
  refine zeroDiff_mkP1Test_acyclic D (graphRaw_closed R withPin n) _ _ _ _ _ _ _ fun p z hz hdz ↦ ?_
  have hdeg0 : (![1, 0, -1] : Fin 3 → ℤ) 0 = 1 := rfl
  have hdeg1 : (![1, 0, -1] : Fin 3 → ℤ) 1 = 0 := rfl
  have hdeg2 : (![1, 0, -1] : Fin 3 → ℤ) 2 = -1 := rfl
  have hstep : ∀ (u : Fin 3 → D.Carrier) (b : Fin 3),
      (∑ c : Fin 3, actV D withPin (match c.1, b.1 with | 0, 1 => f | 1, 2 => g | 0, 2 => h | _, _ => 0) (u c)) =
        if b.1 = 0 then 0 else if b.1 = 1 then actV D withPin f (u 0) else actV D withPin h (u 0) + actV D withPin g (u 1) := fun u b ↦ by
    fin_cases b <;> simp [Fin.sum_univ_three, actV_zero]
  have hz_eq1 : actV D withPin f (z 0) = 0 := (hstep z 1).symm.trans (hdz 1)
  have hz_eq2 : actV D withPin h (z 0) + actV D withPin g (z 1) = 0 := (hstep z 2).symm.trans (hdz 2)
  have hv2_snd : ∀ x : Fin (D.dim1 v₂) → R, x = 0 := fun x ↦ funext fun i ↦ (Nat.not_lt_zero i.1 (by dsimp [D]; omega)).elim
  by_cases hp0 : p = -2
  · subst hp0
    have hz1 : z 1 = 0 := eq_zero_of_mem_degSub_of_ne (hz 1).1 (by omega) (by omega)
    have hz2 : z 2 = 0 := eq_zero_of_mem_degSub_of_ne (hz 2).1 (by omega) (by omega)
    have h02 : (z 0 v₀).2 = 0 := snd_eq_zero_of_mem_degSub_zero (by simpa [hdeg0] using (hz 0).1) v₀
    have hf0z : f0 (z 0 v₀).1 = 0 := by
      have := congrArg (fun c : D.Carrier ↦ (c v₁).1) hz_eq1
      dsimp at this; rw [hf0 (z 0) h02] at this; exact this
    have hz0 : z 0 = 0 := carrier_eq_of_projV (hz 0).2 (map_zero _) (Prod.ext (h_inj0 _ hf0z) h02)
    refine ⟨0, fun a ↦ ⟨zero_mem _, map_zero _⟩, fun b ↦ (hstep 0 b).trans ?_⟩
    fin_cases b <;> simp [hz0, hz1, hz2, actV]
  by_cases hp1 : p = -1
  · subst hp1
    have hz2 : z 2 = 0 := eq_zero_of_mem_degSub_of_ne (hz 2).1 (by omega) (by omega)
    have h01 : (z 0 v₀).1 = 0 := fst_eq_zero_of_mem_degSub_one (by simpa [hdeg0] using (hz 0).1) v₀
    have h12 : (z 1 v₁).2 = 0 := snd_eq_zero_of_mem_degSub_zero (by simpa [hdeg1] using (hz 1).1) v₁
    have hf1z : f1 (z 0 v₀).2 = 0 := by
      have := congrArg (fun c : D.Carrier ↦ (c v₁).2) hz_eq1
      dsimp at this; rw [hf1 (z 0) h01] at this; exact this
    have hgh : g0 (z 1 v₁).1 + h10 (z 0 v₀).2 = 0 := by
      have := congrArg (fun c : D.Carrier ↦ (c v₂).1) hz_eq2
      dsimp at this; rw [hh10 (z 0) h01, hg0 (z 1) h12] at this; dsimp at this; rwa [add_comm]
    obtain ⟨w0, hw0, hz0s⟩ := h_mid (z 1 v₁).1 (z 0 v₀).2 hgh hf1z
    have hz0 : z 0 = 0 := carrier_eq_of_projV (hz 0).2 (map_zero _) (Prod.ext h01 hz0s)
    let w : Fin 3 → D.Carrier := ![putV D v₀ w0 0, 0, 0]
    refine ⟨w, fun a ↦ ?_, fun b ↦ (hstep w b).trans ?_⟩
    · fin_cases a
      · exact ⟨putV_mem_degSub_zero D v₀ w0, projV_putV D v₀ w0 0⟩
      · exact ⟨zero_mem _, map_zero _⟩
      · exact ⟨zero_mem _, map_zero _⟩
    · fin_cases b
      · exact hz0.symm
      · simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_ofNat, ↓reduceIte,
          Nat.one_ne_zero, Nat.reduceEqDiff, w]
        dsimp
        refine carrier_eq_of_projV (actV_projV D hf.spec _) (hz 1).2 ?_
        rw [hf0 _ (by simp [putV_self]), putV_self]; exact Prod.ext hw0 h12.symm
      · dsimp [w, actV]; simp only [map_zero, add_zero]
        have hm := D.action_maps_deg withPin 0 (-1) (putV D v₀ w0 0) h (putV_mem_degSub_zero D v₀ w0) hh.deg
        exact (eq_zero_of_mem_degSub_of_ne hm (by omega) (by omega)).trans hz2.symm
  by_cases hp2 : p = 0
  · subst hp2
    have hz0 : z 0 = 0 := eq_zero_of_mem_degSub_of_ne (hz 0).1 (by omega) (by omega)
    have h11 : (z 1 v₁).1 = 0 := fst_eq_zero_of_mem_degSub_one (by simpa [hdeg1] using (hz 1).1) v₁
    have h22 : (z 2 v₂).2 = 0 := hv2_snd _
    obtain ⟨w0, w1, hw0, hw1⟩ := h_surj (z 2 v₂).1 (z 1 v₁).2
    let w : Fin 3 → D.Carrier := ![putV D v₀ 0 w0, putV D v₁ w1 0, 0]
    refine ⟨w, fun a ↦ ?_, fun b ↦ (hstep w b).trans ?_⟩
    · fin_cases a
      · exact ⟨putV_mem_degSub_one D v₀ w0, projV_putV D v₀ 0 w0⟩
      · exact ⟨putV_mem_degSub_zero D v₁ w1, projV_putV D v₁ w1 0⟩
      · exact ⟨zero_mem _, map_zero _⟩
    · fin_cases b
      · exact hz0.symm
      · simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_ofNat, ↓reduceIte,
          Nat.one_ne_zero, Nat.reduceEqDiff, w]
        dsimp
        refine carrier_eq_of_projV (actV_projV D hf.spec _) (hz 1).2 ?_
        rw [hf1 _ (by simp [putV_self]), putV_self]; exact Prod.ext h11.symm hw0
      · simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_ofNat, ↓reduceIte,
          Nat.one_ne_zero, Nat.reduceEqDiff, w]
        dsimp
        refine carrier_eq_of_projV (v := v₂) (by rw [map_add, actV_projV D hh, actV_projV D hg.spec]) (hz 2).2 ?_
        simp only [Pi.add_apply]
        rw [hh10 (putV D v₀ 0 w0) (by rw [putV_self]), hg0 (putV D v₁ w1 0) (by rw [putV_self]),
          putV_self, putV_self]
        simp only [Prod.mk_add_mk, add_zero]
        exact Prod.ext (by rw [add_comm, hw1]) h22.symm
  · have hz_all : ∀ a : Fin 3, z a = 0 := fun a ↦ by
      fin_cases a
      · exact eq_zero_of_mem_degSub_of_ne (hz 0).1 (by dsimp [mkCone3, mkP1Test, dtDeg]; omega) (by dsimp [mkCone3, mkP1Test, dtDeg]; omega)
      · exact eq_zero_of_mem_degSub_of_ne (hz 1).1 (by dsimp [mkCone3, mkP1Test, dtDeg]; omega) (by dsimp [mkCone3, mkP1Test, dtDeg]; omega)
      · by_cases hp3 : p = 1
        · subst hp3
          refine carrier_eq_of_projV (hz 2).2 (map_zero _)
            (Prod.ext (fst_eq_zero_of_mem_degSub_one (by simpa [hdeg2] using (hz 2).1) v₂) (hv2_snd _))
        · exact eq_zero_of_mem_degSub_of_ne (hz 2).1 (by dsimp [mkCone3, mkP1Test, dtDeg]; omega) (by dsimp [mkCone3, mkP1Test, dtDeg]; omega)
    refine ⟨0, fun a ↦ ⟨zero_mem _, map_zero _⟩, fun b ↦ (hstep 0 b).trans ?_⟩
    fin_cases b <;> simp [hz_all, actV]

/-- Helper for `mkFork3` exactness when all three vertices live purely in degree `0`. -/
lemma graphRaw_fork3_acyclic (n : ℕ) (v₀ v₁ v₂ : Fin 8)
    (f g : pathAlgebra R (P1V withPin))
    (hf : Closed0 R (P1V.of withPin v₀) (P1V.of withPin v₂) f)
    (hg : Closed0 R (P1V.of withPin v₁) (P1V.of withPin v₂) g)
    (hv0 : graphDim1 n v₀ = 0) (hv1 : graphDim1 n v₁ = 0) (hv2 : graphDim1 n v₂ = 0)
    (f0 : (Fin (graphDim0 n v₀) → R) → (Fin (graphDim0 n v₂) → R))
    (g0 : (Fin (graphDim0 n v₁) → R) → (Fin (graphDim0 n v₂) → R))
    (hf0 : ∀ x : (graphRaw R n).Carrier, actV (graphRaw R n) withPin f x v₂ = (f0 (x v₀).1, 0))
    (hg0 : ∀ x : (graphRaw R n).Carrier, actV (graphRaw R n) withPin g x v₂ = (g0 (x v₁).1, 0))
    (hinj : ∀ x y, f0 x + g0 y = 0 → x = 0 ∧ y = 0)
    (hsurj : ∀ u, ∃ x y, f0 x + g0 y = u) :
    letI : Quiver.{0} (Fin 8) := p1DiagQuiver withPin
    (twistHomCx ((graphRaw R n).toDGMod withPin (graphRaw_closed R withPin n))
      (mkFork3 R (P1V.of withPin v₀) (P1V.of withPin v₁) (P1V.of withPin v₂) f g hf hg)).Acyclic := by
  set D := graphRaw R n
  unfold mkFork3
  refine zeroDiff_mkP1Test_acyclic D (graphRaw_closed R withPin n) _ _ _ _ _ _ _ fun p z hz hdz ↦ ?_
  have hsnd0 : ∀ x : Fin (D.dim1 v₀) → R, x = 0 := fun x ↦ funext fun i ↦ (Nat.not_lt_zero i.1 (by dsimp [D]; omega)).elim
  have hsnd1 : ∀ x : Fin (D.dim1 v₁) → R, x = 0 := fun x ↦ funext fun i ↦ (Nat.not_lt_zero i.1 (by dsimp [D]; omega)).elim
  have hsnd2 : ∀ x : Fin (D.dim1 v₂) → R, x = 0 := fun x ↦ funext fun i ↦ (Nat.not_lt_zero i.1 (by dsimp [D]; omega)).elim
  have hz_deg0 (v : Fin 8) (hv : ∀ x : Fin (D.dim1 v) → R, x = 0) (q : ℤ) (hq : q ≠ 0)
      (x : D.Carrier) (hx : x ∈ D.degSub q) (hp : D.projV v x = x) : x = 0 := by
    by_cases hq1 : q = 1
    · subst hq1; exact carrier_eq_of_projV hp (map_zero _) (Prod.ext (fst_eq_zero_of_mem_degSub_one hx v) (hv _))
    · exact eq_zero_of_mem_degSub_of_ne hx hq hq1
  have hstep : ∀ (u : Fin 3 → D.Carrier) (b : Fin 3),
      (∑ c : Fin 3, actV D withPin (match c.1, b.1 with | 0, 2 => f | 1, 2 => g | _, _ => 0) (u c)) =
        if b.1 = 2 then actV D withPin f (u 0) + actV D withPin g (u 1) else 0 := fun u b ↦ by
    fin_cases b <;> simp [Fin.sum_univ_three, actV_zero]
  by_cases hp1 : p = -1
  · subst hp1
    have hz2 : z 2 = 0 := hz_deg0 v₂ hsnd2 _ (by dsimp [mkFork3, mkP1Test, dtDeg]; omega) _ (hz 2).1 (hz 2).2
    have hfg : f0 (z 0 v₀).1 + g0 (z 1 v₁).1 = 0 := by
      have := congrArg (fun c : D.Carrier ↦ (c v₂).1) ((by simpa using (hstep z 2).symm.trans (hdz 2)) : actV D withPin f (z 0) + actV D withPin g (z 1) = 0)
      dsimp at this; rwa [hf0, hg0] at this
    obtain ⟨h0, h1⟩ := hinj _ _ hfg
    have hz0 : z 0 = 0 := carrier_eq_of_projV (hz 0).2 (map_zero _) (Prod.ext h0 (hsnd0 _))
    have hz1 : z 1 = 0 := carrier_eq_of_projV (hz 1).2 (map_zero _) (Prod.ext h1 (hsnd1 _))
    refine ⟨0, fun a ↦ ⟨zero_mem _, map_zero _⟩, fun b ↦ (hstep 0 b).trans ?_⟩
    fin_cases b <;> simp [hz0, hz1, hz2, actV]
  by_cases hp2 : p = 0
  · subst hp2
    have hz0 : z 0 = 0 := hz_deg0 v₀ hsnd0 1 (by omega) _ (hz 0).1 (hz 0).2
    have hz1 : z 1 = 0 := hz_deg0 v₁ hsnd1 1 (by omega) _ (hz 1).1 (hz 1).2
    obtain ⟨w0, w1, hw⟩ := hsurj (z 2 v₂).1
    let w : Fin 3 → D.Carrier := ![putV D v₀ w0 0, putV D v₁ w1 0, 0]
    refine ⟨w, fun a ↦ ?_, fun b ↦ (hstep w b).trans ?_⟩
    · fin_cases a
      · exact ⟨putV_mem_degSub_zero D v₀ w0, projV_putV D v₀ w0 0⟩
      · exact ⟨putV_mem_degSub_zero D v₁ w1, projV_putV D v₁ w1 0⟩
      · exact ⟨zero_mem _, map_zero _⟩
    · fin_cases b
      · exact hz0.symm
      · exact hz1.symm
      · simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_ofNat, ↓reduceIte,
          Nat.one_ne_zero, Nat.reduceEqDiff, w]
        dsimp
        refine carrier_eq_of_projV (v := v₂) (by rw [map_add, actV_projV D hf.spec, actV_projV D hg.spec]) (hz 2).2 ?_
        simp only [Pi.add_apply]
        rw [hf0 (putV D v₀ w0 0), hg0 (putV D v₁ w1 0), putV_self, putV_self]
        simp only [Prod.mk_add_mk, add_zero]
        exact Prod.ext hw (hsnd2 _).symm
  · have hz0 : z 0 = 0 := hz_deg0 v₀ hsnd0 _ (by dsimp [mkFork3, mkP1Test, dtDeg]; omega) _ (hz 0).1 (hz 0).2
    have hz1 : z 1 = 0 := hz_deg0 v₁ hsnd1 _ (by dsimp [mkFork3, mkP1Test, dtDeg]; omega) _ (hz 1).1 (hz 1).2
    have hz2 : z 2 = 0 := hz_deg0 v₂ hsnd2 _ (by dsimp [mkFork3, mkP1Test, dtDeg]; omega) _ (hz 2).1 (hz 2).2
    refine ⟨0, fun a ↦ ⟨zero_mem _, map_zero _⟩, fun b ↦ (hstep 0 b).trans ?_⟩
    fin_cases b <;> simp [hz0, hz1, hz2, actV]

/-- Helper for `mkInfTest` exactness (`v = ![2, 3, 5, 6, 7]`, `deg = ![1, 0, -1, 0, -1]`,
with `5, 6, 7` purely in degree `0`). -/
lemma graphRaw_inf_acyclic (n : ℕ) (f h : pathAlgebra R (P1V withPin))
    (hf : Closed0 R 3 7 f) (hh : HasSpec R 2 7 (-1) h) (hdh : dP1 R h = xR R * f)
    (f0 : (Fin (graphDim0 n 3) → R) → (Fin (graphDim0 n 7) → R))
    (h10 : (Fin (graphDim1 n 2) → R) → (Fin (graphDim0 n 7) → R))
    (hf0 : ∀ x : (graphRaw R n).Carrier, (x 3).2 = 0 → actV (graphRaw R n) withPin f x 7 = (f0 (x 3).1, 0))
    (hh10 : ∀ x : (graphRaw R n).Carrier, (x 2).1 = 0 → actV (graphRaw R n) withPin h x 7 = (h10 (x 2).2, 0))
    (hinj0 : ∀ u : Fin (graphDim0 n 2) → R, graphAct00 R n (.kron 1 true) rfl u = 0 → u = 0)
    (hmid : ∀ (z0 : Fin (graphDim1 n 2) → R) (z1 : Fin (graphDim0 n 3) → R) (z3 : Fin (graphDim0 n 6) → R),
      graphAct11 R n (.kron 1 true) rfl z0 = 0 →
      graphAct10 R n (.abvR 1 3) rfl z0 + graphAct00 R n (.abv 1 2) rfl z1 = 0 →
      h10 z0 + f0 z1 + polyMulX R (n + 3) z3 = 0 →
      ∃ w0, graphAct00 R n (.kron 1 true) rfl w0 = z1 ∧ z0 = 0 ∧ z3 = 0)
    (hsurj : ∀ (z1 : Fin (graphDim1 n 3) → R) (z2 : Fin 1 → R) (z4 : Fin (graphDim0 n 7) → R),
      ∃ (w0 : Fin (graphDim1 n 2) → R) (w1 : Fin (graphDim0 n 3) → R) (w3 : Fin (graphDim0 n 6) → R),
        graphAct11 R n (.kron 1 true) rfl w0 = z1 ∧
        graphAct10 R n (.abvR 1 3) rfl w0 + graphAct00 R n (.abv 1 2) rfl w1 = z2 ∧
        h10 w0 + f0 w1 + polyMulX R (n + 3) w3 = z4) :
    letI : Quiver.{0} (Fin 8) := p1DiagQuiver withPin
    (twistHomCx ((graphRaw R n).toDGMod withPin (graphRaw_closed R withPin n))
      (mkInfTest R f h hf hh hdh)).Acyclic := by
  set D := graphRaw R n
  unfold mkInfTest
  refine zeroDiff_mkP1Test_acyclic D (graphRaw_closed R withPin n) _ _ _ _ _ _ _ fun p z hz hdz ↦ ?_
  have hsnd (v : Fin 8) (hv : D.dim1 v = 0) (x : Fin (D.dim1 v) → R) : x = 0 :=
    funext fun i ↦ (Nat.not_lt_zero i.1 (by omega)).elim
  have hz_deg0 (v : Fin 8) (hv : D.dim1 v = 0) (q : ℤ) (hq : q ≠ 0)
      (x : D.Carrier) (hx : x ∈ D.degSub q) (hp : D.projV v x = x) : x = 0 := by
    by_cases hq1 : q = 1
    · subst hq1; exact carrier_eq_of_projV hp (map_zero _) (Prod.ext (fst_eq_zero_of_mem_degSub_one hx v) (hsnd v hv _))
    · exact eq_zero_of_mem_degSub_of_ne hx hq hq1
  have hstep : ∀ (u : Fin 5 → D.Carrier) (b : Fin 5),
      (∑ c : Fin 5, actV D withPin (match c.1, b.1 with
        | 0, 1 => xR R | 1, 2 => ab R 2 * at_ R | 0, 2 => abR R 3 * at_ R
        | 1, 4 => f | 0, 4 => h | 3, 4 => xQ R | _, _ => 0) (u c)) =
        if b.1 = 1 then actV D withPin (xR R) (u 0)
        else if b.1 = 2 then actV D withPin (abR R 3 * at_ R) (u 0) + actV D withPin (ab R 2 * at_ R) (u 1)
        else if b.1 = 4 then actV D withPin h (u 0) + actV D withPin f (u 1) + actV D withPin (xQ R) (u 3)
        else 0 := fun u b ↦ by
    fin_cases b <;> simp [Fin.sum_univ_five, actV_zero, add_assoc]
  have hbt : ∀ x : D.Carrier, (x 3).2 = 0 → actV D withPin (ab R 2 * at_ R) x 5 = (graphAct00 R n (.abv 1 2) rfl (x 3).1, 0) := by
    intro x hx; rw [actV_mul, graphAct_pA_00 (l := .t) rfl rfl, graphAct_pA_00 (l := .abv 1 2) rfl rfl, hx, map_zero]; rfl
  have hbRt : ∀ x : D.Carrier, (x 2).1 = 0 → actV D withPin (abR R 3 * at_ R) x 5 = (graphAct10 R n (.abvR 1 3) rfl (x 2).2, 0) := by
    intro x _; rw [actV_mul, graphAct_pA_00 (l := .t) rfl rfl, graphAct_pA_10 (l := .abvR 1 3) rfl rfl]; rfl
  by_cases hp0 : p = -2
  · subst hp0
    have hz1 : z 1 = 0 := eq_zero_of_mem_degSub_of_ne (hz 1).1 (by dsimp [mkInfTest, mkP1Test, dtDeg]; omega) (by dsimp [mkInfTest, mkP1Test, dtDeg]; omega)
    have hz2 : z 2 = 0 := eq_zero_of_mem_degSub_of_ne (hz 2).1 (by dsimp [mkInfTest, mkP1Test, dtDeg]; omega) (by dsimp [mkInfTest, mkP1Test, dtDeg]; omega)
    have hz3 : z 3 = 0 := eq_zero_of_mem_degSub_of_ne (hz 3).1 (by dsimp [mkInfTest, mkP1Test, dtDeg]; omega) (by dsimp [mkInfTest, mkP1Test, dtDeg]; omega)
    have hz4 : z 4 = 0 := eq_zero_of_mem_degSub_of_ne (hz 4).1 (by dsimp [mkInfTest, mkP1Test, dtDeg]; omega) (by dsimp [mkInfTest, mkP1Test, dtDeg]; omega)
    have h02 : (z 0 2).2 = 0 := snd_eq_zero_of_mem_degSub_zero (by simpa [mkInfTest, mkP1Test, dtDeg] using (hz 0).1) 2
    have hx := congrArg (fun c : D.Carrier ↦ (c 3).1) ((by simpa using (hstep z 1).symm.trans (hdz 1)) : actV D withPin (xR R) (z 0) = 0)
    dsimp only [D] at hx; rw [graphAct_pA_00 (l := .kron 1 true) rfl rfl] at hx
    have hz0 : z 0 = 0 := carrier_eq_of_projV (hz 0).2 (map_zero _) (Prod.ext (hinj0 _ hx) h02)
    refine ⟨0, fun _ ↦ ⟨zero_mem _, map_zero _⟩, fun b ↦ (hstep 0 b).trans ?_⟩
    fin_cases b <;> simp [hz0, hz1, hz2, hz3, hz4, actV]
  by_cases hp1 : p = -1
  · subst hp1
    have hz2 : z 2 = 0 := eq_zero_of_mem_degSub_of_ne (hz 2).1 (by dsimp [mkInfTest, mkP1Test, dtDeg]; omega) (by dsimp [mkInfTest, mkP1Test, dtDeg]; omega)
    have hz4 : z 4 = 0 := eq_zero_of_mem_degSub_of_ne (hz 4).1 (by dsimp [mkInfTest, mkP1Test, dtDeg]; omega) (by dsimp [mkInfTest, mkP1Test, dtDeg]; omega)
    have h01 : (z 0 2).1 = 0 := fst_eq_zero_of_mem_degSub_one (by simpa [mkInfTest, mkP1Test, dtDeg] using (hz 0).1) 2
    have h12 : (z 1 3).2 = 0 := snd_eq_zero_of_mem_degSub_zero (by simpa [mkInfTest, mkP1Test, dtDeg] using (hz 1).1) 3
    have e1 := congrArg (fun c : D.Carrier ↦ (c 3).2) ((by simpa using (hstep z 1).symm.trans (hdz 1)) : actV D withPin (xR R) (z 0) = 0)
    dsimp only [D] at e1; rw [graphAct_pA_00 (l := .kron 1 true) rfl rfl] at e1
    have e2 := congrArg (fun c : D.Carrier ↦ (c 5).1) ((by simpa using (hstep z 2).symm.trans (hdz 2)) : actV D withPin (abR R 3 * at_ R) (z 0) + actV D withPin (ab R 2 * at_ R) (z 1) = 0)
    dsimp at e2; rw [hbRt _ h01, hbt _ h12] at e2
    have e4 : (actV D withPin h (z 0) 7).1 + (actV D withPin f (z 1) 7).1 + (actV D withPin (xQ R) (z 3) 7).1 = 0 :=
      congrArg (fun c : D.Carrier ↦ (c 7).1) ((by simpa using (hstep z 4).symm.trans (hdz 4)) : actV D withPin h (z 0) + actV D withPin f (z 1) + actV D withPin (xQ R) (z 3) = 0)
    rw [hh10 _ h01, hf0 _ h12] at e4; dsimp only [D] at e4; rw [graphAct_pA_00 (l := .kron 2 true) rfl rfl] at e4
    obtain ⟨w0, hw0, hz0s, hz3s⟩ := hmid (z 0 2).2 (z 1 3).1 (z 3 6).1 e1 e2 e4
    have hz0 : z 0 = 0 := carrier_eq_of_projV (hz 0).2 (map_zero _) (Prod.ext h01 hz0s)
    have hz3 : z 3 = 0 := carrier_eq_of_projV (hz 3).2 (map_zero _) (Prod.ext hz3s (hsnd 6 rfl _))
    let w : Fin 5 → D.Carrier := ![putV D 2 w0 0, 0, 0, 0, 0]
    refine ⟨w, fun a ↦ ?_, fun b ↦ (hstep w b).trans ?_⟩
    · fin_cases a
      · exact ⟨putV_mem_degSub_zero D 2 w0, projV_putV D 2 w0 0⟩
      all_goals exact ⟨zero_mem _, map_zero _⟩
    · fin_cases b
      · exact hz0.symm
      · simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_ofNat, ↓reduceIte,
          Nat.one_ne_zero, Nat.reduceEqDiff, w]
        dsimp
        refine carrier_eq_of_projV (v := 3) (actV_projV_of_hasSpec D (c0_xR R).spec _) (hz 1).2 ?_
        dsimp only [D]
        rw [graphAct_pA_00 (l := .kron 1 true) rfl rfl, putV_self]; dsimp; rw [hw0, map_zero]; exact Prod.ext rfl h12.symm
      · simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_ofNat, ↓reduceIte,
          Nat.one_ne_zero, Nat.reduceEqDiff, w]
        dsimp; simp only [actV, map_zero, add_zero]
        have hm := D.action_maps_deg withPin 0 (-1) (putV D 2 w0 0) (abR R 3 * at_ R)
          (putV_mem_degSub_zero D 2 w0) ((HasSpec.ofLabel R (.abvR 1 3) rfl).mul (c0_t R).spec).deg
        exact (eq_zero_of_mem_degSub_of_ne hm (by omega) (by omega)).trans hz2.symm
      · exact hz3.symm
      · simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_ofNat, ↓reduceIte,
          Nat.one_ne_zero, Nat.reduceEqDiff, w]
        dsimp; simp only [actV, map_zero, add_zero]
        have hm := D.action_maps_deg withPin 0 (-1) (putV D 2 w0 0) h (putV_mem_degSub_zero D 2 w0) hh.deg
        exact (eq_zero_of_mem_degSub_of_ne hm (by omega) (by omega)).trans hz4.symm
  by_cases hp2 : p = 0
  · subst hp2
    have hz0 : z 0 = 0 := eq_zero_of_mem_degSub_of_ne (hz 0).1 (by dsimp [mkInfTest, mkP1Test, dtDeg]; omega) (by dsimp [mkInfTest, mkP1Test, dtDeg]; omega)
    have hz3 : z 3 = 0 := hz_deg0 6 rfl 1 (by omega) _ (hz 3).1 (hz 3).2
    have h11 : (z 1 3).1 = 0 := fst_eq_zero_of_mem_degSub_one (by simpa [mkInfTest, mkP1Test, dtDeg] using (hz 1).1) 3
    obtain ⟨w0, w1, w3, hw1, hw2, hw4⟩ := hsurj (z 1 3).2 (z 2 5).1 (z 4 7).1
    let w : Fin 5 → D.Carrier := ![putV D 2 0 w0, putV D 3 w1 0, 0, putV D 6 w3 0, 0]
    refine ⟨w, fun a ↦ ?_, fun b ↦ (hstep w b).trans ?_⟩
    · fin_cases a
      · exact ⟨putV_mem_degSub_one D 2 w0, projV_putV D 2 0 w0⟩
      · exact ⟨putV_mem_degSub_zero D 3 w1, projV_putV D 3 w1 0⟩
      · exact ⟨zero_mem _, map_zero _⟩
      · exact ⟨putV_mem_degSub_zero D 6 w3, projV_putV D 6 w3 0⟩
      · exact ⟨zero_mem _, map_zero _⟩
    · fin_cases b
      · exact hz0.symm
      · simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_ofNat, ↓reduceIte,
          Nat.one_ne_zero, Nat.reduceEqDiff, w]
        dsimp
        refine carrier_eq_of_projV (v := 3) (actV_projV_of_hasSpec D (c0_xR R).spec _) (hz 1).2 ?_
        dsimp only [D]
        rw [graphAct_pA_00 (l := .kron 1 true) rfl rfl, putV_self]; dsimp; rw [map_zero, hw1]; exact Prod.ext h11.symm rfl
      · simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_ofNat, ↓reduceIte,
          Nat.one_ne_zero, Nat.reduceEqDiff, w]
        dsimp
        refine carrier_eq_of_projV (v := 5) (by
          rw [map_add]
          exact congrArg₂ (· + ·)
            (actV_projV_of_hasSpec D ((HasSpec.ofLabel R (.abvR 1 3) rfl).mul (c0_t R).spec) _)
            (actV_projV_of_hasSpec D ((c0_ab R 2).mul (c0_t R)).spec _)) (hz 2).2 ?_
        simp only [Pi.add_apply]
        rw [hbRt (putV D 2 0 w0) (by rw [putV_self]), hbt (putV D 3 w1 0) (by rw [putV_self]), putV_self, putV_self]
        simp only [Prod.mk_add_mk, add_zero]
        exact Prod.ext hw2 (hsnd 5 rfl _).symm
      · exact hz3.symm
      · simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_ofNat, ↓reduceIte,
          Nat.one_ne_zero, Nat.reduceEqDiff, w]
        dsimp
        refine carrier_eq_of_projV (v := 7) (by
          rw [map_add, map_add]
          exact congrArg₂ (· + ·) (congrArg₂ (· + ·)
            (actV_projV_of_hasSpec D hh _) (actV_projV_of_hasSpec D hf.spec _))
            (actV_projV_of_hasSpec D (c0_xQ R).spec _)) (hz 4).2 ?_
        simp only [Pi.add_apply]
        rw [hh10 (putV D 2 0 w0) (by rw [putV_self]), hf0 (putV D 3 w1 0) (by rw [putV_self])]
        dsimp only [D]; rw [graphAct_pA_00 (l := .kron 2 true) rfl rfl, putV_self, putV_self, putV_self]
        simp only [map_zero, Prod.mk_add_mk, add_zero]
        exact Prod.ext hw4 (hsnd 7 rfl _).symm
  · have hz_all : ∀ a : Fin 5, z a = 0 := fun a ↦ by
      fin_cases a
      · exact eq_zero_of_mem_degSub_of_ne (hz 0).1 (by dsimp [mkInfTest, mkP1Test, dtDeg]; omega) (by dsimp [mkInfTest, mkP1Test, dtDeg]; omega)
      · exact eq_zero_of_mem_degSub_of_ne (hz 1).1 (by dsimp [mkInfTest, mkP1Test, dtDeg]; omega) (by dsimp [mkInfTest, mkP1Test, dtDeg]; omega)
      · exact hz_deg0 5 rfl _ (by dsimp [mkInfTest, mkP1Test, dtDeg]; omega) _ (hz 2).1 (hz 2).2
      · exact hz_deg0 6 rfl _ (by dsimp [mkInfTest, mkP1Test, dtDeg]; omega) _ (hz 3).1 (hz 3).2
      · exact hz_deg0 7 rfl _ (by dsimp [mkInfTest, mkP1Test, dtDeg]; omega) _ (hz 4).1 (hz 4).2
    refine ⟨0, fun _ ↦ ⟨zero_mem _, map_zero _⟩, fun b ↦ (hstep 0 b).trans ?_⟩
    fin_cases b <;> simp [hz_all, actV]

end ZeroDiffAcyclic

/-! ## Section 2: Acyclicity of `L_n` on tests 0–4, 9 (`𝒰`) and 10–11 (`𝒱`) -/

section SimpleTests

variable (R : Type) [CommRing R] (withPin : Bool)

lemma graphRaw_tInv_acyclic (n : ℕ) :
    letI : Quiver.{0} (Fin 8) := p1DiagQuiver withPin
    (twistHomCx ((graphRaw R n).toDGMod withPin (graphRaw_closed R withPin n))
      (p1TestTInv R withPin)).Acyclic := by
  set D := graphRaw R n
  unfold p1TestTInv
  refine zeroDiff_mkP1Test_acyclic D (graphRaw_closed R withPin n) _ _ _ _ _ _ _ fun p z hz hdz ↦ ?_
  have hsnd (v : Fin 8) (hv : D.dim1 v = 0) (x : Fin (D.dim1 v) → R) : x = 0 :=
    funext fun i ↦ (Nat.not_lt_zero i.1 (by omega)).elim
  have hstep : ∀ (u : Fin 2 → D.Carrier) (b : Fin 2),
      (∑ c : Fin 2, actV D withPin (match c.1, b.1 with | 0, 1 => at_ R | _, _ => 0) (u c)) =
        if b.1 = 0 then 0 else actV D withPin (at_ R) (u 0) := fun u b ↦ by
    fin_cases b <;> simp [Fin.sum_univ_two, actV_zero]
  by_cases hp1 : p = -1
  · subst hp1
    have hz1 : z 1 = 0 := eq_zero_of_mem_degSub_of_ne (hz 1).1 (by dsimp [p1TestTInv, mkP1Test, dtDeg]; omega) (by dsimp [p1TestTInv, mkP1Test, dtDeg]; omega)
    have ht := congrArg (fun c : D.Carrier ↦ (c 5).1) ((by simpa using (hstep z 1).symm.trans (hdz 1)) : actV D withPin (at_ R) (z 0) = 0)
    dsimp only [D] at ht; rw [graphAct_pA_00 (l := .t) rfl rfl] at ht
    have hz0 : z 0 = 0 := carrier_eq_of_projV (hz 0).2 (map_zero _) (Prod.ext ht (hsnd 4 rfl _))
    refine ⟨0, fun _ ↦ ⟨zero_mem _, map_zero _⟩, fun b ↦ (hstep 0 b).trans ?_⟩
    fin_cases b <;> simp [hz0, hz1, actV]
  by_cases hp2 : p = 0
  · subst hp2
    have hz0 : z 0 = 0 := carrier_eq_of_projV (hz 0).2 (map_zero _)
      (Prod.ext (fst_eq_zero_of_mem_degSub_one (by simpa [p1TestTInv, mkP1Test, dtDeg] using (hz 0).1) 4) (hsnd 4 rfl _))
    let w : Fin 2 → D.Carrier := ![putV D 4 (z 1 5).1 0, 0]
    refine ⟨w, fun a ↦ ?_, fun b ↦ (hstep w b).trans ?_⟩
    · fin_cases a
      · exact ⟨putV_mem_degSub_zero D 4 (z 1 5).1, projV_putV D 4 _ 0⟩
      · exact ⟨zero_mem _, map_zero _⟩
    · fin_cases b
      · exact hz0.symm
      · simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_ofNat, ↓reduceIte,
          Nat.one_ne_zero, Nat.reduceEqDiff, w]
        dsimp
        refine carrier_eq_of_projV (v := 5) (actV_projV_of_hasSpec D (c0_t R).spec _) (hz 1).2 ?_
        dsimp only [D]
        rw [graphAct_pA_00 (l := .t) rfl rfl, putV_self]; exact Prod.ext rfl (hsnd 5 rfl _).symm
  · have hz0 : z 0 = 0 := eq_zero_of_mem_degSub_of_ne (hz 0).1 (by dsimp [p1TestTInv, mkP1Test, dtDeg]; omega) (by dsimp [p1TestTInv, mkP1Test, dtDeg]; omega)
    have hz1 : z 1 = 0 := by
      by_cases hp3 : p = 1
      · subst hp3; exact carrier_eq_of_projV (hz 1).2 (map_zero _)
          (Prod.ext (fst_eq_zero_of_mem_degSub_one (by simpa [p1TestTInv, mkP1Test, dtDeg] using (hz 1).1) 5) (hsnd 5 rfl _))
      · exact eq_zero_of_mem_degSub_of_ne (hz 1).1 (by dsimp [p1TestTInv, mkP1Test, dtDeg]; omega) (by dsimp [p1TestTInv, mkP1Test, dtDeg]; omega)
    refine ⟨0, fun _ ↦ ⟨zero_mem _, map_zero _⟩, fun b ↦ (hstep 0 b).trans ?_⟩
    fin_cases b <;> simp [hz0, hz1, actV]

lemma graphRaw_q1Zero_acyclic (n : ℕ) :
    letI : Quiver.{0} (Fin 8) := p1DiagQuiver withPin
    (twistHomCx ((graphRaw R n).toDGMod withPin (graphRaw_closed R withPin n))
      (p1TestQ1Zero R withPin)).Acyclic := by
  refine graphRaw_fork3_acyclic n 5 6 7 _ _ _ _ rfl rfl rfl
    (fun x j ↦ if j.1 = 0 then x 0 else 0) (fun y ↦ polyMulY R (n + 3) y)
    (fun x ↦ by
      rw [actV_mul, graphAct_pA_00 (l := .kron 2 true) rfl rfl, graphAct_pA_00 (l := .q 1 0) rfl rfl]
      refine Prod.ext (funext fun j ↦ ?_) (funext fun i ↦ (Nat.not_lt_zero _ i.2).elim)
      dsimp [polyMulX, graphAct00, mkLM]; split_ifs <;> first | rfl | omega)
    (fun x ↦ by
      rw [graphAct_pA_00 (l := .kron 2 false) rfl rfl]
      exact Prod.ext rfl (funext fun i ↦ (Nat.not_lt_zero _ i.2).elim))
    (fun x y h ↦ by
      have h0 := congrFun h 0; simp [polyMulY] at h0
      refine ⟨funext fun i ↦ by fin_cases i; exact h0, funext fun i ↦ ?_⟩
      have hi := congrFun h i.succ; simp [polyMulY] at hi; exact hi)
    (fun u ↦ ⟨fun _ ↦ u 0, fun i ↦ u i.succ, funext fun j ↦ by
      dsimp [polyMulY]; rcases j with ⟨_ | k, hk⟩ <;> simp⟩)

lemma graphRaw_q0Inf_acyclic (n : ℕ) :
    letI : Quiver.{0} (Fin 8) := p1DiagQuiver withPin
    (twistHomCx ((graphRaw R n).toDGMod withPin (graphRaw_closed R withPin n))
      (p1TestQ0Inf R withPin)).Acyclic := by
  refine graphRaw_fork3_acyclic n 5 6 7 _ _ _ _ rfl rfl rfl
    (fun x j ↦ if j.1 = n + 3 then -(x 0) else 0) (fun y ↦ polyMulX R (n + 3) y)
    (fun x ↦ by
      rw [actV_mul, graphAct_pA_00 (l := .kron 2 false) rfl rfl, graphAct_pA_00 (l := .q 0 2) rfl rfl]
      refine Prod.ext (funext fun j ↦ ?_) (funext fun i ↦ (Nat.not_lt_zero _ i.2).elim)
      dsimp [polyMulY, graphAct00, mkLM]; split_ifs <;> first | rfl | omega)
    (fun x ↦ by
      rw [graphAct_pA_00 (l := .kron 2 true) rfl rfl]
      exact Prod.ext rfl (funext fun i ↦ (Nat.not_lt_zero _ i.2).elim))
    (fun x y h ↦ by
      have hl := congrFun h ⟨n + 3, by simp [graphDim0]⟩; simp [polyMulX] at hl
      refine ⟨funext fun i ↦ by fin_cases i; exact hl, funext fun i ↦ ?_⟩
      have hi := congrFun h i.castSucc; simp [polyMulX, Nat.ne_of_lt i.2] at hi; exact hi)
    (fun u ↦ ⟨fun _ ↦ -(u ⟨n + 3, by simp [graphDim0]⟩), fun i ↦ u i.castSucc, funext fun j ↦ by
      dsimp [polyMulX]; by_cases hj : j.1 < n + 3
      · simp [hj, Nat.ne_of_lt hj]
      · have hj1 : j.1 = n + 3 := by have := j.2; dsimp [graphDim0] at this; omega
        have hjf : j = ⟨n + 3, by simp [graphDim0]⟩ := Fin.ext hj1
        rw [hjf]; simp⟩)

lemma graphRaw_p0Zero_acyclic (n : ℕ) :
    letI : Quiver.{0} (Fin 8) := p1DiagQuiver withPin
    (twistHomCx ((graphRaw R n).toDGMod withPin (graphRaw_closed R withPin n))
      (p1TestP0Zero R withPin)).Acyclic := by
  let g0 (v : Fin (graphDim0 n 1) → R) : Fin 1 → R :=
    graphAct00 R n (.abv 0 0) rfl (graphAct00 R n (.kron 1 true) rfl (graphAct00 R n .h1 rfl v))
  let h10 (v : Fin (graphDim1 n 0) → R) : Fin 1 → R :=
    graphAct00 R n (.abv 0 0) rfl (graphAct10 R n .h0 rfl v) +
    graphAct10 R n (.abvR 0 0) rfl (graphAct11 R n .h1 rfl (graphAct11 R n (.kron 0 true) rfl v))
  refine graphRaw_cone3_acyclic n 0 1 4 _ _ _ _ _ _ _ rfl
    (graphAct00 R n (.kron 0 false) rfl) (graphAct11 R n (.kron 0 false) rfl) g0 h10
    (fun x hx ↦ by rw [graphAct_pA_00 (l := .kron 0 false) rfl rfl, hx, map_zero])
    (fun x hx ↦ by rw [graphAct_pA_00 (l := .kron 0 false) rfl rfl, hx, map_zero])
    (fun x hx ↦ by
      unfold pa0; rw [actV_mul, actV_mul, graphAct_pA_00 (l := .abv 0 0) rfl rfl,
        graphAct_pA_00 (l := .kron 1 true) rfl rfl, graphAct_pA_00 (l := .h1) rfl rfl]
      exact Prod.ext rfl (by simp only [hx, map_zero]))
    (fun x hx ↦ by
      unfold spa0; rw [actV_add, actV_mul, actV_mul, actV_mul]
      simp only [Pi.add_apply, Prod.mk_add_mk, graphAct_pA_00 (l := .abv 0 0) rfl rfl,
        graphAct_pA_10 (l := .h0) rfl rfl, graphAct_pA_10 (l := .abvR 0 0) rfl rfl,
        graphAct_pA_00 (l := .h1) rfl rfl, graphAct_pA_00 (l := .kron 0 true) rfl rfl, map_zero, add_zero]; rfl)
    ?_ ?_ ?_
  · rcases n with _ | _
    · intro x h; funext i; fin_cases i; have := congrFun h 1; simp [graphAct00, polyMulY] at this; exact this
    · intro x _; funext i; exact (Nat.not_lt_zero _ i.2).elim
  · rcases n with _ | _ | _ | m
    · intro y0 x1 hg _; refine ⟨fun _ ↦ y0 1, funext fun j ↦ ?_, funext fun i ↦ (Nat.not_lt_zero _ i.2).elim⟩
      have h0 := congrFun hg 0; simp [g0, h10, graphAct00, graphAct10, mkLM] at h0
      fin_cases j <;> simp [graphAct00, polyMulY, h0]
    · intro y0 x1 hg _; refine ⟨fun i ↦ (Nat.not_lt_zero i.1 i.2).elim, funext fun j ↦ ?_, funext fun i ↦ (Nat.not_lt_zero i.1 (by dsimp [graphDim1] at i ⊢; exact i.2)).elim⟩
      fin_cases j; have h0 := congrFun hg 0; simp [g0, h10, graphAct00, graphAct10, mkLM] at h0; simpa [graphAct00] using h0.symm
    · intro y0 x1 hg _; refine ⟨fun i ↦ (Nat.not_lt_zero _ i.2).elim, funext fun i ↦ (Nat.not_lt_zero _ i.2).elim, funext fun j ↦ ?_⟩
      fin_cases j; have h0 := congrFun hg 0; simp [g0, h10, graphAct00, graphAct10, graphAct11, mkLM] at h0; exact h0
    · intro y0 x1 hg hf; refine ⟨fun i ↦ (Nat.not_lt_zero _ i.2).elim, funext fun i ↦ (Nat.not_lt_zero _ i.2).elim, funext fun j ↦ ?_⟩
      rcases j with ⟨_ | k, hk⟩
      · have h0 := congrFun hg 0; simp [g0, h10, graphAct00, graphAct10, graphAct11, dualMulX, mkLM] at h0; exact h0
      · have := congrFun hf ⟨k, by dsimp [graphDim1] at hk ⊢; omega⟩; simp [graphAct11, dualMulY] at this; exact this
  · rcases n with _ | _ | _ | m
    · intro u v; refine ⟨0, ![u 0, 0], funext fun i ↦ (Nat.not_lt_zero _ i.2).elim, funext fun i ↦ ?_⟩
      fin_cases i; simp [g0, h10, graphAct00, graphAct10, mkLM]
    · intro u v; refine ⟨0, fun _ ↦ u 0, funext fun i ↦ (Nat.not_lt_zero _ i.2).elim, funext fun i ↦ ?_⟩
      fin_cases i; simp [g0, h10, graphAct00, graphAct10, mkLM]
    · intro u v; refine ⟨fun _ ↦ u 0, 0, funext fun i ↦ (Nat.not_lt_zero _ i.2).elim, funext fun i ↦ ?_⟩
      fin_cases i; simp [g0, h10, graphAct00, graphAct10, graphAct11, mkLM]
    · intro u v; refine ⟨fun ⟨jv, hj⟩ ↦ match jv, hj with | 0, _ => u 0 | k + 1, hj => v ⟨k, by dsimp [graphDim1] at hj ⊢; omega⟩, 0, funext fun i ↦ ?_, funext fun i ↦ ?_⟩
      · simp [graphAct11, dualMulY]
      · fin_cases i; simp [g0, h10, graphAct00, graphAct10, graphAct11, dualMulX, mkLM]

lemma graphRaw_p1Inf_acyclic (n : ℕ) :
    letI : Quiver.{0} (Fin 8) := p1DiagQuiver withPin
    (twistHomCx ((graphRaw R n).toDGMod withPin (graphRaw_closed R withPin n))
      (p1TestP1Inf R withPin)).Acyclic := by
  let g0 (v : Fin (graphDim0 n 1) → R) : Fin 1 → R :=
    graphAct00 R n (.abv 1 1) rfl (graphAct00 R n (.kron 1 true) rfl (graphAct00 R n .h1 rfl v))
  let h10 (v : Fin (graphDim1 n 0) → R) : Fin 1 → R :=
    -(graphAct00 R n (.abv 1 2) rfl (graphAct10 R n .h0 rfl v)) +
    graphAct10 R n (.abvR 1 2) rfl (graphAct11 R n .h1 rfl (graphAct11 R n (.kron 0 true) rfl v)) +
    graphAct10 R n (.abvR 1 3) rfl (graphAct11 R n .h1 rfl (graphAct11 R n (.kron 0 false) rfl v))
  refine graphRaw_cone3_acyclic n 0 1 4 _ _ _ _ _ _ _ rfl
    (graphAct00 R n (.kron 0 true) rfl) (graphAct11 R n (.kron 0 true) rfl) g0 h10
    (fun x hx ↦ by rw [graphAct_pA_00 (l := .kron 0 true) rfl rfl, hx, map_zero])
    (fun x hx ↦ by rw [graphAct_pA_00 (l := .kron 0 true) rfl rfl, hx, map_zero])
    (fun x hx ↦ by
      unfold pb1; rw [actV_mul, actV_mul, graphAct_pA_00 (l := .abv 1 1) rfl rfl,
        graphAct_pA_00 (l := .kron 1 true) rfl rfl, graphAct_pA_00 (l := .h1) rfl rfl]
      exact Prod.ext rfl (by simp only [hx, map_zero]))
    (fun x _ ↦ by
      unfold spb2; rw [actV_add, actV_add, actV_neg, actV_mul, actV_mul, actV_mul, actV_mul, actV_mul]
      simp only [Pi.add_apply, Pi.neg_apply, Prod.mk_add_mk, Prod.neg_mk,
        graphAct_pA_00 (l := .abv 1 2) rfl rfl, graphAct_pA_10 (l := .h0) rfl rfl,
        graphAct_pA_10 (l := .abvR 1 2) rfl rfl, graphAct_pA_10 (l := .abvR 1 3) rfl rfl,
        graphAct_pA_00 (l := .h1) rfl rfl, graphAct_pA_00 (l := .kron 0 true) rfl rfl,
        graphAct_pA_00 (l := .kron 0 false) rfl rfl, map_zero, add_zero, neg_zero]; rfl)
    ?_ ?_ ?_
  · rcases n with _ | _
    · intro x h; funext i; fin_cases i; have := congrFun h 0; simp [graphAct00, polyMulX] at this; exact this
    · intro x _; funext i; exact (Nat.not_lt_zero _ i.2).elim
  · rcases n with _ | _ | _ | m
    · intro y0 x1 hg _; refine ⟨fun _ ↦ y0 0, funext fun j ↦ ?_, funext fun i ↦ (Nat.not_lt_zero _ i.2).elim⟩
      have h0 := congrFun hg 0; simp [g0, h10, graphAct00, graphAct10, mkLM] at h0
      fin_cases j <;> simp [graphAct00, polyMulX, h0]
    · intro y0 x1 hg _; refine ⟨fun i ↦ (Nat.not_lt_zero i.1 i.2).elim, funext fun j ↦ ?_, funext fun i ↦ (Nat.not_lt_zero i.1 (by dsimp [graphDim1] at i ⊢; exact i.2)).elim⟩
      fin_cases j; have h0 := congrFun hg 0; simp [g0, h10, graphAct00, graphAct10, mkLM] at h0; simpa [graphAct00] using h0.symm
    · intro y0 x1 hg _; refine ⟨fun i ↦ (Nat.not_lt_zero _ i.2).elim, funext fun i ↦ (Nat.not_lt_zero _ i.2).elim, funext fun j ↦ ?_⟩
      fin_cases j; have h0 := congrFun hg 0; simp [g0, h10, graphAct00, graphAct10, graphAct11, mkLM] at h0; exact h0
    · intro y0 x1 hg hf; refine ⟨fun i ↦ (Nat.not_lt_zero _ i.2).elim, funext fun i ↦ (Nat.not_lt_zero _ i.2).elim, funext fun j ↦ ?_⟩
      by_cases hj : j.1 < m + 1
      · have := congrFun hf ⟨j.1, hj⟩; simp [graphAct11, dualMulX] at this; exact this
      · have hje : j.1 = m + 1 := by have := j.2; dsimp [graphDim1] at this; omega
        have hjf : j = ⟨m + 1, by simp [graphDim1]⟩ := Fin.ext hje
        rw [hjf]; have h0 := congrFun hg 0; simp [g0, h10, graphAct00, graphAct10, graphAct11, dualMulY, mkLM] at h0; exact h0
  · rcases n with _ | _ | _ | m
    · intro u _; refine ⟨0, ![0, u 0], funext fun i ↦ (Nat.not_lt_zero _ i.2).elim, funext fun i ↦ ?_⟩
      fin_cases i; simp [g0, h10, graphAct00, graphAct10, mkLM]
    · intro u _; refine ⟨0, fun _ ↦ u 0, funext fun i ↦ (Nat.not_lt_zero _ i.2).elim, funext fun i ↦ ?_⟩
      fin_cases i; simp [g0, h10, graphAct00, graphAct10, mkLM]
    · intro u _; refine ⟨fun _ ↦ -(u 0), 0, funext fun i ↦ (Nat.not_lt_zero _ i.2).elim, funext fun i ↦ ?_⟩
      fin_cases i; simp [g0, h10, graphAct00, graphAct10, graphAct11, mkLM]
    · intro u v; refine ⟨fun j ↦ if h : j.1 < m + 1 then v ⟨j.1, h⟩ else -(u 0), 0, funext fun i ↦ ?_, funext fun i ↦ ?_⟩
      · have hi : i.1 < m + 1 := by have := i.2; dsimp [graphDim1] at this; omega
        dsimp [graphAct11, dualMulX]; rw [ite_eq_left hi]
      · fin_cases i; simp [g0, h10, graphAct00, graphAct10, graphAct11, dualMulY, mkLM]

lemma graphRaw_vZero_succ_acyclic (n : ℕ) :
    letI : Quiver.{0} (Fin 8) := p1DiagQuiver withPin
    (twistHomCx ((graphRaw R (n + 1)).toDGMod withPin (graphRaw_closed R withPin (n + 1)))
      (p1TestVZero R withPin)).Acyclic := by
  let g0 (v : Fin (graphDim0 (n + 1) 1) → R) : Fin 1 → R :=
    graphAct00 R (n + 1) (.abv 0 0) rfl (graphAct00 R (n + 1) (.kron 1 true) rfl (graphAct00 R (n + 1) .h1 rfl v)) -
    graphAct00 R (n + 1) (.abv 1 0) rfl (graphAct00 R (n + 1) .iota1 rfl v)
  let h10 (v : Fin (graphDim1 (n + 1) 0) → R) : Fin 1 → R :=
    (graphAct00 R (n + 1) (.abv 0 0) rfl (graphAct10 R (n + 1) .h0 rfl v) +
     graphAct10 R (n + 1) (.abvR 0 0) rfl (graphAct11 R (n + 1) .h1 rfl (graphAct11 R (n + 1) (.kron 0 true) rfl v))) -
    (graphAct10 R (n + 1) (.abvR 1 0) rfl (graphAct11 R (n + 1) .iota00 rfl v) -
     graphAct00 R (n + 1) (.abv 1 0) rfl (graphAct10 R (n + 1) .iotaRY rfl v))
  -- For `n + 1`, `ab 0 = 0` and `abR 0 = 0`, so `g0` and `h10` equal the `p0Zero` maps!
  dsimp only [p1TestVZero]
  refine graphRaw_cone3_acyclic (n + 1) 0 1 4 _ _ _ _ _ _ _ rfl
    (graphAct00 R (n + 1) (.kron 0 false) rfl) (graphAct11 R (n + 1) (.kron 0 false) rfl) g0 h10
    (fun x hx ↦ by rw [graphAct_pA_00 (l := .kron 0 false) rfl rfl, hx, map_zero])
    (fun x hx ↦ by rw [graphAct_pA_00 (l := .kron 0 false) rfl rfl, hx, map_zero])
    (fun x hx ↦ by
      unfold pa0; rw [actV_sub, actV_mul, actV_mul, actV_mul]
      simp only [Pi.sub_apply, Prod.mk_sub_mk, graphAct_pA_00 (l := .abv 0 0) rfl rfl,
        graphAct_pA_00 (l := .kron 1 true) rfl rfl, graphAct_pA_00 (l := .h1) rfl rfl,
        graphAct_pA_00 (l := .abv 1 0) rfl rfl, graphAct_pA_00 (l := .iota1) rfl rfl, hx, map_zero, sub_zero]; rfl)
    (fun x _ ↦ by
      unfold spa0; rw [actV_sub, actV_add, actV_sub, actV_mul, actV_mul, actV_mul, actV_mul, actV_mul]
      simp only [Pi.sub_apply, Pi.add_apply, Prod.mk_sub_mk, Prod.mk_add_mk,
        graphAct_pA_00 (l := .abv 0 0) rfl rfl, graphAct_pA_10 (l := .h0) rfl rfl,
        graphAct_pA_10 (l := .abvR 0 0) rfl rfl, graphAct_pA_00 (l := .h1) rfl rfl,
        graphAct_pA_00 (l := .kron 0 true) rfl rfl, graphAct_pA_10 (l := .abvR 1 0) rfl rfl,
        graphAct_pA_00 (l := .iota00) rfl rfl, graphAct_pA_00 (l := .abv 1 0) rfl rfl,
        graphAct_pA_10 (l := .iotaRY) rfl rfl, map_zero, add_zero, sub_zero]
      refine Prod.ext (funext fun i ↦ ?_) rfl
      fin_cases i; rfl)
    (fun x _ ↦ funext fun i ↦ (Nat.not_lt_zero i.1 i.2).elim)
    ?_ ?_
  · rcases n with _ | _ | m
    · intro y0 x1 hg _; refine ⟨fun i ↦ (Nat.not_lt_zero i.1 i.2).elim, funext fun j ↦ ?_, funext fun i ↦ (Nat.not_lt_zero i.1 (by dsimp [graphDim1] at i ⊢; exact i.2)).elim⟩
      fin_cases j; have h0 := congrFun hg 0; simp [g0, h10, graphAct00, graphAct10, mkLM] at h0; simpa [graphAct00] using h0.symm
    · intro y0 x1 hg _; refine ⟨fun i ↦ (Nat.not_lt_zero _ i.2).elim, funext fun i ↦ (Nat.not_lt_zero _ i.2).elim, funext fun j ↦ ?_⟩
      fin_cases j; have h0 := congrFun hg 0; simp [g0, h10, graphAct00, graphAct10, graphAct11, mkLM] at h0; exact h0
    · intro y0 x1 hg hf; refine ⟨fun i ↦ (Nat.not_lt_zero _ i.2).elim, funext fun i ↦ (Nat.not_lt_zero _ i.2).elim, funext fun j ↦ ?_⟩
      rcases j with ⟨_ | k, hk⟩
      · have h0 := congrFun hg 0; simp [g0, h10, graphAct00, graphAct10, graphAct11, dualMulX, mkLM] at h0; exact h0
      · have := congrFun hf ⟨k, by dsimp [graphDim1] at hk ⊢; omega⟩; simp [graphAct11, dualMulY] at this; exact this
  · rcases n with _ | _ | m
    · intro u _; refine ⟨0, fun _ ↦ u 0, funext fun i ↦ (Nat.not_lt_zero _ i.2).elim, funext fun i ↦ ?_⟩
      fin_cases i; simp [g0, h10, graphAct00, graphAct10, mkLM]
    · intro u _; refine ⟨fun _ ↦ u 0, 0, funext fun i ↦ (Nat.not_lt_zero _ i.2).elim, funext fun i ↦ ?_⟩
      fin_cases i; simp [g0, h10, graphAct00, graphAct10, graphAct11, mkLM]
    · intro u v; refine ⟨fun ⟨jv, hj⟩ ↦ match jv, hj with | 0, _ => u 0 | k + 1, hj => v ⟨k, by dsimp [graphDim1] at hj ⊢; omega⟩, 0, funext fun i ↦ ?_, funext fun i ↦ ?_⟩
      · simp [graphAct11, dualMulY]
      · fin_cases i; simp [g0, h10, graphAct00, graphAct10, graphAct11, dualMulX, mkLM]

/-- Shared helper for `uInf` (`addQ1 = false`) and `vInf` (`addQ1 = true`). -/
lemma graphRaw_inf_common (n : ℕ) (f h : pathAlgebra R (P1V withPin))
    (hf : Closed0 R 3 7 f) (hh : HasSpec R 2 7 (-1) h) (hdh : dP1 R h = xR R * f)
    (extra : Fin (graphDim0 n 7) → R) (hextra : extra ⟨n + 3, by simp [graphDim0]⟩ = 0)
    (hf0 : ∀ x : (graphRaw R n).Carrier, (x 3).2 = 0 →
      actV (graphRaw R n) withPin f x 7 =
        (fun j ↦ (if j.1 = n + 3 then -((x 3).1 ⟨r1Dim0_3 n + 3, by
          cases n with | zero => simp | succ n => cases n with | zero => simp | succ n => cases n <;> simp⟩) else 0) +
          (x 3).1 ⟨r1Dim0_3 n + 3, by
            cases n with | zero => simp | succ n => cases n with | zero => simp | succ n => cases n <;> simp⟩ * extra j, 0))
    (hh10 : ∀ x : (graphRaw R n).Carrier, (x 2).1 = 0 → actV (graphRaw R n) withPin h x 7 = 0) :
    letI : Quiver.{0} (Fin 8) := p1DiagQuiver withPin
    (twistHomCx ((graphRaw R n).toDGMod withPin (graphRaw_closed R withPin n))
      (mkInfTest R f h hf hh hdh)).Acyclic := by
  have hlast : r1Dim0_3 n + 3 < graphDim0 n 3 := by
    cases n with | zero => simp | succ n => cases n with | zero => simp | succ n => cases n <;> simp
  refine graphRaw_inf_acyclic n f h hf hh hdh
    (fun v j ↦ (if j.1 = n + 3 then -(v ⟨r1Dim0_3 n + 3, hlast⟩) else 0) + v ⟨r1Dim0_3 n + 3, hlast⟩ * extra j)
    (fun _ ↦ 0) hf0 hh10 ?_ ?_ ?_
  · rcases n with _ | _ | _ | m <;> intro u hu <;> funext i
    · have hi : i.1 < 5 := by simpa [graphDim0, r1Dim0_2] using i.2
      by_cases h0 : i.1 < 2
      · have := congrFun hu ⟨i.1, by simp [graphDim0, r1Dim0_3]; omega⟩
        dsimp [graphAct00, mkLM] at this; rwa [ite_eq_left h0] at this
      · have := congrFun hu ⟨i.1 + 1, by simp [graphDim0, r1Dim0_3]; omega⟩
        dsimp [graphAct00, mkLM] at this
        rwa [dite_eq_right (by omega : ¬(i.1 + 1 < 2)), ite_eq_left (by omega : 3 ≤ i.1 + 1 ∧ i.1 + 1 < 6)] at this
    · have hi : i.1 < 4 := by simpa [graphDim0, r1Dim0_2] using i.2
      by_cases h0 : i.1 = 0
      · have := congrFun hu 0
        have hi0 : i = 0 := Fin.ext h0
        subst hi0; simpa [graphAct00, mkLM] using this
      · have := congrFun hu ⟨i.1 + 1, by simp [graphDim0, r1Dim0_3]; omega⟩
        dsimp [graphAct00, mkLM] at this
        rwa [ite_eq_left (by omega : 2 ≤ i.1 + 1 ∧ i.1 + 1 < 5)] at this
    · have hi : i.1 < 3 := by simpa [graphDim0, r1Dim0_2] using i.2
      have := congrFun hu ⟨i.1 + 1, by simp [graphDim0, r1Dim0_3]; omega⟩
      simpa [graphAct00, mkLM, show 1 ≤ i.1 + 1 ∧ i.1 + 1 < 4 by omega] using this
    · have hi : i.1 < 3 := by simpa [graphDim0, r1Dim0_2] using i.2
      have := congrFun hu ⟨i.1, by simp [graphDim0, r1Dim0_3]; omega⟩
      simpa [graphAct00, mkLM, hi] using this
  · intro z0 z1 z3 e1 e2 e4
    have hc0 : z1 ⟨r1Dim0_3 n + 3, hlast⟩ = 0 := by
      have := congrFun e4 ⟨n + 3, by simp [graphDim0]⟩
      simp [polyMulX, hextra] at this; exact this
    have hz3 : z3 = 0 := funext fun i ↦ by
      have := congrFun e4 i.castSucc
      simp [polyMulX, hc0] at this; exact this
    rcases n with _ | _ | _ | m
    · have hb : z1 2 = 0 := by have := congrFun e2 0; simp [graphAct00, graphAct10, mkLM] at this; exact this
      refine ⟨fun i ↦ if h : i.1 < 2 then z1 ⟨i.1, by simp [graphDim0, r1Dim0_3]; omega⟩ else z1 ⟨i.1 + 1, by have := i.2; simp [graphDim0, r1Dim0_2] at this; simp [graphDim0, r1Dim0_3]; omega⟩,
        funext fun j ↦ ?_, funext fun i ↦ (Nat.not_lt_zero _ i.2).elim, hz3⟩
      fin_cases j <;> simp [graphAct00, mkLM]
      · exact hb.symm
      · exact hc0.symm
    · have hb : z1 1 = 0 := by have := congrFun e2 0; simp [graphAct00, graphAct10, mkLM] at this; exact this
      refine ⟨fun i ↦ if h : i.1 < 1 then z1 0 else z1 ⟨i.1 + 1, by have := i.2; simp [graphDim0, r1Dim0_2] at this; simp [graphDim0, r1Dim0_3]; omega⟩,
        funext fun j ↦ ?_, funext fun i ↦ (Nat.not_lt_zero _ i.2).elim, hz3⟩
      fin_cases j <;> simp [graphAct00, mkLM]
      · exact hb.symm
      · exact hc0.symm
    · have hb : z1 0 = 0 := by have := congrFun e2 0; simp [graphAct00, graphAct10, mkLM] at this; exact this
      refine ⟨fun i ↦ z1 ⟨i.1 + 1, by have := i.2; simp [graphDim0, r1Dim0_2] at this; simp [graphDim0, r1Dim0_3]; omega⟩,
        funext fun j ↦ ?_, funext fun i ↦ (Nat.not_lt_zero _ i.2).elim, hz3⟩
      fin_cases j <;> simp [graphAct00, mkLM]
      · exact hb.symm
      · exact hc0.symm
    · have hz0 : z0 = 0 := funext fun i ↦ by
        by_cases hi : i.1 < m
        · exact congrFun e1 ⟨i.1, hi⟩
        · have hi2 : i.1 = m := by have := i.2; dsimp [graphDim1] at this; omega
          have hie : i = ⟨m, by simp [graphDim1]⟩ := Fin.ext hi2
          rw [hie]; have := congrFun e2 0; simp [graphAct00, graphAct10, mkLM] at this; exact this
      refine ⟨fun i ↦ z1 ⟨i.1, by
          have hi : i.1 < 3 := by simpa [graphDim0, r1Dim0_2] using i.2
          simp [graphDim0, r1Dim0_3]; omega⟩, funext fun j ↦ ?_, hz0, hz3⟩
      fin_cases j <;> simp [graphAct00, mkLM, r1Dim0_3]
      exact hc0.symm
  · intro z1 z2 z4
    let c := -(z4 ⟨n + 3, by simp [graphDim0]⟩)
    let w3 : Fin (n + 3) → R := fun i ↦ z4 i.castSucc - c * extra i.castSucc
    have hw4_of (w1 : Fin (graphDim0 n 3) → R) (hwc : w1 ⟨r1Dim0_3 n + 3, hlast⟩ = c) :
        (0 : Fin (graphDim0 n 7) → R) +
          (fun j ↦ (if j.1 = n + 3 then -(w1 ⟨r1Dim0_3 n + 3, hlast⟩) else 0) + w1 ⟨r1Dim0_3 n + 3, hlast⟩ * extra j) +
          polyMulX R (n + 3) w3 = z4 := funext fun j ↦ by
      by_cases hj : j.1 < n + 3
      · simp [hwc, w3, polyMulX, hj, Nat.ne_of_lt hj]
      · have hje : j.1 = n + 3 := by have := j.2; dsimp [graphDim0] at this; omega
        have hjf : j = ⟨n + 3, by simp [graphDim0]⟩ := Fin.ext hje
        rw [hjf]; simp [hwc, c, polyMulX, hextra]
    rcases n with _ | _ | _ | m
    · let w1 : Fin 7 → R := fun j ↦ if j.1 = 2 then z2 0 else if j.1 = 6 then c else 0
      refine ⟨0, w1, w3, funext fun i ↦ (Nat.not_lt_zero _ i.2).elim,
        funext fun i ↦ by fin_cases i; simp [w1, graphAct00, graphAct10, mkLM],
        hw4_of w1 (by simp [w1, r1Dim0_3])⟩
    · let w1 : Fin 6 → R := fun j ↦ if j.1 = 1 then z2 0 else if j.1 = 5 then c else 0
      refine ⟨0, w1, w3, funext fun i ↦ (Nat.not_lt_zero _ i.2).elim,
        funext fun i ↦ by fin_cases i; simp [w1, graphAct00, graphAct10, mkLM],
        hw4_of w1 (by simp [w1, r1Dim0_3])⟩
    · let w1 : Fin 5 → R := fun j ↦ if j.1 = 0 then z2 0 else if j.1 = 4 then c else 0
      refine ⟨0, w1, w3, funext fun i ↦ (Nat.not_lt_zero _ i.2).elim,
        funext fun i ↦ by fin_cases i; simp [w1, graphAct00, graphAct10, mkLM],
        hw4_of w1 (by simp [w1, r1Dim0_3])⟩
    · let w0 : Fin (m + 1) → R := fun i ↦ if h : i.1 < m then z1 ⟨i.1, h⟩ else -(z2 0)
      let w1 : Fin 4 → R := fun j ↦ if j.1 = 3 then c else 0
      refine ⟨w0, w1, w3,
        funext fun i ↦ by simp [w0, graphAct11, dualMulX, i.2],
        funext fun i ↦ by fin_cases i; dsimp [w0, graphAct00, graphAct10, mkLM]; simp only [lt_self_iff_false, ↓reduceDIte, neg_neg]; exact add_zero _,
        hw4_of w1 (by simp [w1, r1Dim0_3])⟩

lemma graphRaw_uInfF_act (n : ℕ) (x : (graphRaw R n).Carrier) (hx : (x 3).2 = 0) :
    actV (graphRaw R n) withPin (uInfF R) x 7 =
      (fun j ↦ (if j.1 = n + 3 then -((x 3).1 ⟨r1Dim0_3 n + 3, by
        cases n with | zero => simp | succ n => cases n with | zero => simp | succ n => cases n <;> simp⟩) else 0) +
        (x 3).1 ⟨r1Dim0_3 n + 3, by
          cases n with | zero => simp | succ n => cases n with | zero => simp | succ n => cases n <;> simp⟩ * 0, 0) := by
  unfold uInfF
  simp only [actV_sub, actV_mul, actV_add, Pi.sub_apply, Pi.add_apply,
    graphAct_pA_00 (l := .kron 2 false) rfl rfl, graphAct_pA_00 (l := .q 0 2) rfl rfl,
    graphAct_pA_00 (l := .vz 0 3) rfl rfl, graphAct_pA_00 (l := .t) rfl rfl,
    graphAct_pA_00 (l := .c 3) rfl rfl, graphAct_pA_00 (l := .abv 2 2) rfl rfl, hx, map_zero]
  refine Prod.ext (funext fun j ↦ ?_) (funext fun i ↦ (Nat.not_lt_zero _ i.2).elim)
  dsimp [polyMulY, graphAct00, mkLM]; split_ifs <;> simp <;> omega

lemma graphRaw_uInfH_act (n : ℕ) (x : (graphRaw R n).Carrier) :
    actV (graphRaw R n) withPin (uInfH R) x 7 = 0 := by
  unfold uInfH
  simp only [actV_sub, actV_mul, actV_add, Pi.sub_apply, Pi.add_apply,
    graphAct_pA_00 (l := .kron 2 false) rfl rfl, graphAct_pA_00 (l := .q 0 2) rfl rfl,
    graphAct_pA_00 (l := .vz 0 3) rfl rfl, graphAct_pA_00 (l := .t) rfl rfl,
    graphAct_pA_10 (l := .cR 4) rfl rfl, graphAct_pA_10 (l := .abvR 2 3) rfl rfl]
  simp [graphAct10]

lemma graphRaw_uInf_acyclic (n : ℕ) :
    letI : Quiver.{0} (Fin 8) := p1DiagQuiver withPin
    (twistHomCx ((graphRaw R n).toDGMod withPin (graphRaw_closed R withPin n))
      (p1TestUInf R withPin)).Acyclic :=
  graphRaw_inf_common R withPin n _ _ _ _ _ 0 rfl (graphRaw_uInfF_act R withPin n)
    (fun x _ ↦ graphRaw_uInfH_act R withPin n x)

lemma graphRaw_vInf_succ_acyclic (n : ℕ) :
    letI : Quiver.{0} (Fin 8) := p1DiagQuiver withPin
    (twistHomCx ((graphRaw R (n + 1)).toDGMod withPin (graphRaw_closed R withPin (n + 1)))
      (p1TestVInf R withPin)).Acyclic := by
  let extra : Fin (n + 1 + 4) → R := fun j ↦ if j.1 = 3 then 1 else 0
  dsimp only [p1TestVInf]
  refine graphRaw_inf_common R withPin (n + 1) _ _ _ _ _ extra (by simp [extra]) ?_ ?_
  · intro x hx
    rw [actV_add, Pi.add_apply, graphRaw_uInfF_act R withPin (n + 1) x hx]
    simp only [actV_mul, graphAct_pA_00 (l := .kron 2 false) rfl rfl,
      graphAct_pA_00 (l := .q 1 2) rfl rfl, graphAct_pA_00 (l := .t) rfl rfl,
      graphAct_pA_00 (l := .c 3) rfl rfl, hx, map_zero, Prod.mk_add_mk, add_zero]
    refine Prod.ext (funext fun j ↦ ?_) (funext fun i ↦ (Nat.not_lt_zero _ i.2).elim)
    dsimp [extra, polyMulY, graphAct00, mkLM]; split_ifs <;> simp <;> omega
  · intro x _
    rw [actV_add, Pi.add_apply, graphRaw_uInfH_act R withPin (n + 1) x, zero_add]
    simp only [actV_mul, graphAct_pA_00 (l := .kron 2 false) rfl rfl,
      graphAct_pA_00 (l := .q 1 2) rfl rfl, graphAct_pA_00 (l := .t) rfl rfl,
      graphAct_pA_10 (l := .cR 4) rfl rfl]
    simp [graphAct10, graphAct11]

end SimpleTests

end IntegralARC.ProjectiveLine
