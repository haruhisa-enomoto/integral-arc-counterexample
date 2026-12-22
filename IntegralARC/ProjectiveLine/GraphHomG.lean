/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.GraphHomGCore
public import IntegralARC.ProjectiveLine.SmallPolyComplex

/-! # Layer 2 (`G`) final contraction (`gQUComplex` ⇝ `gRedBaseComplex`, full `gSDR`)

This module finishes the contraction of Layer 2 (`gComplex R i j`) onto
`gRedComplex R i j := (twoTermComplex 0 (gRedD0 R i j)).prod (singleComplex 1 R)`, where:
- degree `0` is `R` (the vertex-4 scalar `u`),
- degree `1` is `(Fin (i + j + 1) → R) × R` (the polynomial `C` together with the pin coordinate
  `e = g - t`),
- the degree `0 → 1` differential is `u ↦ (u • (z^i - z^j), 0)`, matching `smallD0 R i j`.

The contraction proceeds in two clean steps on `gQUComplex R i j` (`(((q0, q1), Q), u)`):
1. Contract `gQBlockComplex` (`((q0, q1), Q)`) onto `singleComplex 1 (Fin (i + j + 1) → R)`:
   - For `i ≤ j`, `Q` retracts onto degree `0` (`Fin (j - i + 1) → R`), and the merged twist
     `γ ↦ (z^i γ, -γ)` into `(Fin (j + 1) → R)²` is a split injection with cokernel
     `c0 + z^i c1 ∈ Fin (i + j + 1) → R`.
   - For `j < i`, `Q` retracts onto degree `1` (`Fin (i - j - 1) → R`), so the merged twist into
     `(Fin (j + 1) → R)²` is identically `0`, and `((c0, c1), γ)` assembles into
     `Fin (i + j + 1) → R` via `c0` on `[0..j]`, `γ(i - 1 - d)` on `[j + 1..i - 1]`, and
     `c1(d - i)` on `[i..i + j]`.
2. Merge `gQBlockSDR` with `u : singleComplex 0 R` to obtain `gQUSDR : SDR gQUComplex gRedBaseComplex`,
   and compose with `gToCorePSDR` and `gCorePToQUSDR` to get `gSDR : SDR gComplex gRedComplex`.
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

section LayerGFinal

variable (R : Type) [CommRing R]

private lemma if_tG {p : Prop} [Decidable p] {α : Type*} {a b : α} (h : p) :
    (if p then a else b) = a := by split_ifs; rfl

private lemma if_fG {p : Prop} [Decidable p] {α : Type*} {a b : α} (h : ¬p) :
    (if p then a else b) = b := by split_ifs; rfl

private lemma dif_tG {p : Prop} [Decidable p] {α : Type*} {a : p → α} {b : ¬p → α} (h : p) :
    (if hp : p then a hp else b hp) = a h := by split_ifs; rfl

private lemma dif_fG {p : Prop} [Decidable p] {α : Type*} {a : p → α} {b : ¬p → α} (h : ¬p) :
    (if hp : p then a hp else b hp) = b h := by split_ifs; rfl

/-! ## Section 1: Splitting `gQUComplex` into `(q0, q1)`, `Q`, and `u` -/

/-- Split `gQUComplex` into subcomplex `GQBlock = ((q0, q1), Q)` and quotient `u : singleComplex 0 R`. -/
def splitGQU (i j : ℕ) :
    SDR.SplitTwist (gQUComplex R i j) (GQBlockX R i j) (SDR.singleComplex (R := R) 0 R).X :=
  SDR.splitTwist (gQUComplex R i j) (GQBlockX R i j) (SDR.singleComplex (R := R) 0 R).X
    (fun _ ↦ LinearEquiv.refl R _)
    (fun _ qb ↦ gCoreP_d_u_eq R (0, (0, (qb, 0))))

abbrev gQBlockComplex (i j : ℕ) : GradedComplex R :=
  ⟨GQBlockX R i j, (splitGQU R i j).dA, (splitGQU R i j).hdA⟩

abbrev gUQuotComplex (i j : ℕ) : GradedComplex R :=
  ⟨(SDR.singleComplex (R := R) 0 R).X, (splitGQU R i j).dB, (splitGQU R i j).hdB⟩

/-- `gUQuotComplex` is literally `singleComplex 0 R`. -/
def gUQuotIso (i j : ℕ) :
    GradedIso (gUQuotComplex R i j) (SDR.singleComplex (R := R) 0 R) where
  e _ := LinearEquiv.refl R _
  comm s u := by
    change (0 : (SDR.singleComplex (R := R) 0 R).X (s + 1)) = ((gCorePComplex R i j).d s (0, (0, (0, u)))).2.2.2
    exact (gCoreP_d_u_eq R (0, (0, (0, u)))).symm

/-- Carrier of `(q0, q1)` inside `GQBlockX`. -/
abbrev GQ01X (j : ℕ) (s : ℤ) : Type :=
  (SDR.twoTermComplex (R := R) 1 (rightSymPolyOp R R 2 (j + 3))).X s ×
  (SDR.twoTermComplex (R := R) 1 (rightSymPolyOp R R 2 (j + 3))).X s

/-- Split `gQBlockComplex` into subcomplex `GQ01 = (q0, q1)` and quotient `Q = kronRHomComplex`. -/
def splitGQBlock (i j : ℕ) :
    SDR.SplitTwist (gQBlockComplex R i j) (GQ01X R j)
      (kronRHomComplex R (.poly (i + 3)) (.poly (j + 3))).X :=
  SDR.splitTwist (gQBlockComplex R i j) (GQ01X R j)
    (kronRHomComplex R (.poly (i + 3)) (.poly (j + 3))).X
    (fun _ ↦ LinearEquiv.refl R _)
    (fun s q01 ↦ by
      dsimp only [LinearEquiv.refl_apply, LinearEquiv.refl_symm]
      change ((gCorePComplex R i j).d s (0, (0, ((q01, 0), 0)))).2.2.1.2 = 0
      rw [gCoreP_d_qBlock_eq]
      exact map_zero _)

abbrev gQ01SubComplex (i j : ℕ) : GradedComplex R :=
  ⟨GQ01X R j, (splitGQBlock R i j).dA, (splitGQBlock R i j).hdA⟩

abbrev gQQuotComplex (i j : ℕ) : GradedComplex R :=
  ⟨(kronRHomComplex R (.poly (i + 3)) (.poly (j + 3))).X, (splitGQBlock R i j).dB, (splitGQBlock R i j).hdB⟩

/-- `gQQuotComplex` is literally `kronRHomComplex R (.poly (i + 3)) (.poly (j + 3))`. -/
def gQQuotIso (i j : ℕ) :
    GradedIso (gQQuotComplex R i j) (kronRHomComplex R (.poly (i + 3)) (.poly (j + 3))) where
  e _ := LinearEquiv.refl R _
  comm s qB := by
    change (kronRHomComplex R (.poly (i + 3)) (.poly (j + 3))).d s qB =
      ((gCorePComplex R i j).d s (0, (0, ((0, qB), 0)))).2.2.1.2
    exact (gCoreP_d_qBlock_eq R (0, (0, ((0, qB), 0)))).symm

/-- Iso identifying `gQ01SubComplex` with two copies of `twoTermComplex 1 (rightSymPolyOp 2 (j + 3))`.
Negates top degree `(q0R, q1R)` to cancel the `-` sign in `gCoreP_d_q01_eq`. -/
def gQ01SubIso (i j : ℕ) :
    GradedIso (gQ01SubComplex R i j)
      ((SDR.twoTermComplex (R := R) 1 (rightSymPolyOp R R 2 (j + 3))).prod
       (SDR.twoTermComplex (R := R) 1 (rightSymPolyOp R R 2 (j + 3)))) where
  e _ :=
    { toFun := fun ⟨q0, q1⟩ ↦ ((q0.1, -q0.2), (q1.1, -q1.2))
      invFun := fun ⟨q0, q1⟩ ↦ ((q0.1, -q0.2), (q1.1, -q1.2))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ Prod.ext (Prod.ext rfl (neg_neg _)) (Prod.ext rfl (neg_neg _))
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ Prod.ext (Prod.ext rfl (neg_neg _)) (Prod.ext rfl (neg_neg _))
      map_add' := fun _ _ ↦ Prod.ext (Prod.ext rfl (neg_add _ _)) (Prod.ext rfl (neg_add _ _))
      map_smul' := fun c _ ↦ Prod.ext (Prod.ext rfl (smul_neg c _).symm) (Prod.ext rfl (smul_neg c _).symm) }
  comm s q01 := by
    dsimp only [LinearEquiv.coe_mk]
    change ((0, fun h ↦ rightSymPolyOp R R 2 (j + 3) (q01.1.1 ⟨by have := h.down; omega⟩)),
        (0, fun h ↦ rightSymPolyOp R R 2 (j + 3) (q01.2.1 ⟨by have := h.down; omega⟩))) =
      ((((gCorePComplex R i j).d s (0, (0, ((q01, 0), 0)))).2.2.1.1.1.1,
        -(((gCorePComplex R i j).d s (0, (0, ((q01, 0), 0)))).2.2.1.1.1.2)),
       (((gCorePComplex R i j).d s (0, (0, ((q01, 0), 0)))).2.2.1.1.2.1,
        -(((gCorePComplex R i j).d s (0, (0, ((q01, 0), 0)))).2.2.1.1.2.2)))
    rw [gCoreP_d_q01_eq]
    refine Prod.ext
      (Prod.ext (funext fun h ↦ funext fun k ↦ funext fun v ↦ by
          change (0 : R) = (if v.1 = j + k.1 then -(0 : R) else 0) + (0 : R)
          simp)
        (funext fun h ↦ funext fun k ↦ funext fun v ↦ by
          change rightSymPolyOp R R 2 (j + 3) (q01.1.1 _) k v =
            -(-(rightSymPolyOp R R 2 (j + 3) (q01.1.1 _) k v) + ((0 : R) - (0 : R)))
          simp))
      (Prod.ext (funext fun h ↦ funext fun k ↦ funext fun v ↦ by
          change (0 : R) = (if v.1 = k.1 then (0 : R) else 0) - (0 : R)
          simp)
        (funext fun h ↦ funext fun k ↦ funext fun v ↦ by
          change rightSymPolyOp R R 2 (j + 3) (q01.2.1 _) k v =
            -(-(rightSymPolyOp R R 2 (j + 3) (q01.2.1 _) k v) - ((0 : R) - (0 : R)))
          simp))

/-- SDR retracting `gQ01SubComplex` onto `singleComplex 1 ((Fin (j + 1) → R) × (Fin (j + 1) → R))`. -/
def gQ01SDR (i j : ℕ) :
    SDR (gQ01SubComplex R i j)
      (SDR.singleComplex (R := R) 1 ((Fin (j + 1) → R) × (Fin (j + 1) → R))) :=
  let s1 := (rightSymPolySDR R R 1 2 (j + 3) (by omega)).trans
    (SDR.ofIso (singleComplexIso 1 (finFunCongr R R (by omega : j + 3 - 2 = j + 1))))
  let eProd : GradedIso
      ((SDR.singleComplex (R := R) 1 (Fin (j + 1) → R)).prod
       (SDR.singleComplex (R := R) 1 (Fin (j + 1) → R)))
      (SDR.singleComplex (R := R) 1 ((Fin (j + 1) → R) × (Fin (j + 1) → R))) :=
    { e := fun _ ↦
        { toFun := fun ⟨f, g⟩ h ↦ (f h, g h)
          invFun := fun fg ↦ (fun h ↦ (fg h).1, fun h ↦ (fg h).2)
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      comm := fun _ _ ↦ rfl }
  ((SDR.ofIso (gQ01SubIso R i j)).trans (s1.prod s1)).trans (SDR.ofIso eProd)

lemma gQ01SDR_p_eq (i j : ℕ) (q01 : GQ01X R j 1) :
    (gQ01SDR R i j).p 1 q01 ⟨rfl⟩ =
      (fun r ↦ q01.1.1 ⟨rfl⟩ 0 ⟨r.1, by have := r.2; omega⟩,
       fun r ↦ q01.2.1 ⟨rfl⟩ 0 ⟨r.1, by have := r.2; omega⟩) := rfl

/-- Exact formula for `(splitGQBlock R i j).δ`. -/
lemma splitGQBlock_δ_eq (i j : ℕ) (s : ℤ) (qB : (gQQuotComplex R i j).X s) :
    (splitGQBlock R i j).δ s qB =
      ((fun h k v ↦ (qB.1 ⟨by have := h.down; dsimp [KronKind.deg]; omega⟩).1
          ⟨i + k.1, by have := k.2; dsimp [KronKind.dimTgt]; omega⟩ v,
        fun h k v ↦ (qB.2 ⟨by have := h.down; dsimp [KronKind.deg]; omega⟩).2
            ⟨i + k.1, by have := k.2; dsimp [KronKind.dimTgt]; omega⟩ v -
          (qB.2 ⟨by have := h.down; dsimp [KronKind.deg]; omega⟩).1
            ⟨i + k.1 + 1, by have := k.2; dsimp [KronKind.dimTgt]; omega⟩ v),
       (fun h k v ↦ -((qB.1 ⟨by have := h.down; dsimp [KronKind.deg]; omega⟩).1
          ⟨k.1, by have := k.2; dsimp [KronKind.dimTgt]; omega⟩ v),
        fun h k v ↦ -((qB.2 ⟨by have := h.down; dsimp [KronKind.deg]; omega⟩).2
            ⟨k.1, by have := k.2; dsimp [KronKind.dimTgt]; omega⟩ v -
          (qB.2 ⟨by have := h.down; dsimp [KronKind.deg]; omega⟩).1
            ⟨k.1 + 1, by have := k.2; dsimp [KronKind.dimTgt]; omega⟩ v))) := by
  change ((gCorePComplex R i j).d s (0, (0, ((0, qB), 0)))).2.2.1.1 = _
  rw [gCoreP_d_q01_eq]
  refine Prod.ext
    (Prod.ext (funext fun h ↦ funext fun k ↦ funext fun v ↦ by
        change (if v.1 = j + k.1 then -(0 : R) else 0) + _ = _; simp)
      (funext fun h ↦ funext fun k ↦ funext fun v ↦ by
        change -(rightSymPolyOp R R 2 (j + 3) 0 k v) + _ = _; rw [map_zero]; simp))
    (Prod.ext (funext fun h ↦ funext fun k ↦ funext fun v ↦ by
        change (if v.1 = k.1 then (0 : R) else 0) - _ = _; simp)
      (funext fun h ↦ funext fun k ↦ funext fun v ↦ by
        change -(rightSymPolyOp R R 2 (j + 3) 0 k v) - _ = _; rw [map_zero]; simp))

/-- Exact formula for `(splitGQU R i j).δ`: lands PURELY in `q0, q1` (`Q = 0`)! -/
lemma splitGQU_δ_eq (i j : ℕ) (s : ℤ) (u : (gUQuotComplex R i j).X s) :
    (splitGQU R i j).δ s u =
      (((fun h k v ↦ if v.1 = j + k.1 then -(u ⟨by have := h.down; omega⟩) else 0,
         fun _ _ _ ↦ 0),
        (fun h k v ↦ if v.1 = k.1 then u ⟨by have := h.down; omega⟩ else 0,
         fun _ _ _ ↦ 0)),
       0) := by
  change ((gCorePComplex R i j).d s (0, (0, (0, u)))).2.2.1 = _
  refine Prod.ext ?_ ?_
  · rw [gCoreP_d_q01_eq]
    refine Prod.ext
      (Prod.ext (funext fun h ↦ funext fun k ↦ funext fun v ↦ by
          change (if v.1 = j + k.1 then -(u _) else 0) + (0 : R) = _; exact add_zero _)
        (funext fun h ↦ funext fun k ↦ funext fun v ↦ by
          change -(rightSymPolyOp R R 2 (j + 3) 0 k v) + ((0 : R) - (0 : R)) = 0
          rw [map_zero]; simp))
      (Prod.ext (funext fun h ↦ funext fun k ↦ funext fun v ↦ by
          change (if v.1 = k.1 then u _ else 0) - (0 : R) = _; exact sub_zero _)
        (funext fun h ↦ funext fun k ↦ funext fun v ↦ by
          change -(rightSymPolyOp R R 2 (j + 3) 0 k v) - ((0 : R) - (0 : R)) = 0
          rw [map_zero]; simp))
  · rw [gCoreP_d_qBlock_eq]; exact map_zero _

/-! ## Section 2: Contracting `gQBlockComplex` to `singleComplex 1 (Fin (i + j + 1) → R)` -/

/-- Canonical polynomial gluing map `(c0, c1) ↦ c0 + z^i c1` from `(Fin (j + 1) → R)²`
to `Fin (i + j + 1) → R`. -/
def q01ToPolyMap (i j : ℕ) :
    ((Fin (j + 1) → R) × (Fin (j + 1) → R)) →ₗ[R] (Fin (i + j + 1) → R) where
  toFun c d :=
    (if h : d.1 < j + 1 then c.1 ⟨d.1, h⟩ else 0) +
    (if h : i ≤ d.1 ∧ d.1 - i < j + 1 then c.2 ⟨d.1 - i, h.2⟩ else 0)
  map_add' x y := funext fun d ↦ by
    dsimp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]; split_ifs <;> ring
  map_smul' r x := funext fun d ↦ by
    dsimp only [RingHom.id_apply, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    split_ifs <;> ring

/-! ### 2.1 Case A (`i ≤ j`): split injection `γ ↦ (z^i γ, -γ)` -/

/-- Split injection `γ ↦ (z^i γ, -γ)` from `Fin (j - i + 1) → R` to `(Fin (j + 1) → R)²`
when `i ≤ j`. -/
def qToQ01Map (i j : ℕ) (hle : i ≤ j) :
    (Fin (j - i + 1) → R) →ₗ[R] ((Fin (j + 1) → R) × (Fin (j + 1) → R)) where
  toFun γ :=
    (fun r ↦ if h : i ≤ r.1 then γ ⟨r.1 - i, by have := r.2; omega⟩ else 0,
     fun r ↦ if h : r.1 < j - i + 1 then -(γ ⟨r.1, h⟩) else 0)
  map_add' x y := Prod.ext
    (funext fun r ↦ by dsimp only [Prod.fst_add, Pi.add_apply]; split_ifs <;> simp)
    (funext fun r ↦ by dsimp only [Prod.snd_add, Pi.add_apply]; split_ifs <;> ring)
  map_smul' c x := Prod.ext
    (funext fun r ↦ by dsimp only [RingHom.id_apply, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring)
    (funext fun r ↦ by dsimp only [RingHom.id_apply, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring)

/-- Split-injection SDR for `twoTermComplex 0 (qToQ01Map R i j hle)`:
retracts onto `singleComplex 1 (Fin (i + j + 1) → R)` with projection `q01ToPolyMap R i j`! -/
def qToQ01SDR (i j : ℕ) (hle : i ≤ j) :
    SDR (SDR.twoTermComplex (R := R) 0 (qToQ01Map R i j hle))
      (SDR.singleComplex (R := R) 1 (Fin (i + j + 1) → R)) :=
  let ret : ((Fin (j + 1) → R) × (Fin (j + 1) → R)) →ₗ[R] (Fin (j - i + 1) → R) :=
    { toFun := fun c r ↦ -(c.2 ⟨r.1, by have := r.2; omega⟩)
      map_add' := fun _ _ ↦ funext fun _ ↦ by dsimp only [Prod.snd_add, Pi.add_apply]; ring
      map_smul' := fun a _ ↦ funext fun _ ↦ by dsimp only [RingHom.id_apply, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; ring }
  let incl : (Fin (i + j + 1) → R) →ₗ[R] ((Fin (j + 1) → R) × (Fin (j + 1) → R)) :=
    { toFun := fun C ↦
        (fun r ↦ C ⟨r.1, by have := r.2; omega⟩,
         fun r ↦ if h : j - i + 1 ≤ r.1 then C ⟨r.1 + i, by have := r.2; omega⟩ else 0)
      map_add' := fun _ _ ↦ Prod.ext rfl
        (funext fun r ↦ by dsimp only [Prod.snd_add, Pi.add_apply]; split_ifs <;> simp)
      map_smul' := fun a _ ↦ Prod.ext rfl
        (funext fun r ↦ by dsimp only [RingHom.id_apply, Prod.smul_snd, Pi.smul_apply]; split_ifs <;> simp) }
  SDR.splitInjSDR 0 (qToQ01Map R i j hle) ret incl (q01ToPolyMap R i j)
    (fun γ ↦ funext fun r ↦ by
      change -(if h : r.1 < j - i + 1 then -(γ ⟨r.1, h⟩) else 0) = γ r
      rw [dif_tG r.2, neg_neg])
    (fun C ↦ funext fun d ↦ by
      dsimp only [q01ToPolyMap, incl, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases h1 : d.1 < j + 1
      · rw [dif_tG h1]
        by_cases h2 : i ≤ d.1 ∧ d.1 - i < j + 1
        · rw [dif_tG h2, dif_fG (by omega), add_zero]
        · rw [dif_fG h2, add_zero]
      · have h2 : i ≤ d.1 ∧ d.1 - i < j + 1 := by have := d.2; omega
        rw [dif_fG h1, dif_tG h2, dif_tG (by omega), zero_add]
        exact congrArg C (Fin.ext (by dsimp only; omega)))
    (fun γ ↦ funext fun d ↦ by
      dsimp only [q01ToPolyMap, qToQ01Map, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases h1 : d.1 < j + 1
      · by_cases h2 : i ≤ d.1 ∧ d.1 - i < j + 1
        · rw [dif_tG h1, dif_tG h2, dif_tG h2.1, dif_tG (by omega)]; exact add_neg_cancel _
        · rw [dif_tG h1, dif_fG h2, dif_fG (by omega)]; simp
      · rw [dif_fG h1]
        by_cases h2 : i ≤ d.1 ∧ d.1 - i < j + 1
        · rw [dif_tG h2, dif_fG (by omega)]; simp
        · rw [dif_fG h2]; simp)
    (fun c ↦ Prod.ext
      (funext fun r ↦ by
        dsimp only [qToQ01Map, ret, incl, q01ToPolyMap, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add, Pi.add_apply]
        rw [dif_tG r.2]
        by_cases hi : i ≤ r.1
        · rw [dif_tG hi, dif_tG ⟨hi, by have := r.2; omega⟩]; ring
        · rw [dif_fG hi, dif_fG (by omega)]; ring)
      (funext fun r ↦ by
        dsimp only [qToQ01Map, ret, incl, q01ToPolyMap, LinearMap.coe_mk, AddHom.coe_mk, Prod.snd_add, Pi.add_apply]
        by_cases hr : r.1 < j - i + 1
        · rw [dif_tG hr, dif_fG (by omega)]; ring
        · rw [dif_fG hr, dif_tG (by omega), dif_fG (by omega), dif_tG (by have := r.2; omega),
            zero_add, add_zero]
          exact congrArg c.2 (Fin.ext (by dsimp only; omega))))

def gQQuotSDR_le (i j : ℕ) (hle : i ≤ j) :
    SDR (gQQuotComplex R i j) (SDR.singleComplex (R := R) 0 (Fin (j - i + 1) → R)) :=
  have hle_Q : (KronKind.poly (i + 3)).grade ≤ (KronKind.poly (j + 3)).grade := by
    dsimp [KronKind.grade]; omega
  ((SDR.ofIso (gQQuotIso R i j)).trans (kronRHomSDR_le R (.poly (i + 3)) (.poly (j + 3)) hle_Q)).trans
    (SDR.ofIso (singleComplexIso 0 (finFunCongr R R (by dsimp [KronKind.grade]; omega))))

def gQ01ShiftIso (j : ℕ) :
    GradedIso (SDR.singleComplex (R := R) 1 ((Fin (j + 1) → R) × (Fin (j + 1) → R)))
      (SDR.singleComplex (R := R) (0 + 1) ((Fin (j + 1) → R) × (Fin (j + 1) → R))) where
  e _ :=
    { toFun := fun f h ↦ f ⟨by have := h.down; omega⟩
      invFun := fun g h ↦ g ⟨by have := h.down; omega⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  comm _ _ := rfl

lemma gQBlock_htw_le (i j : ℕ) (hle : i ≤ j) :
    twistSingleMap 0 (SDR.mergedTwist ((gQ01SDR R i j).trans (SDR.ofIso (gQ01ShiftIso R j)))
        (gQQuotSDR_le R i j hle) (splitGQBlock R i j).δ) =
      qToQ01Map R i j hle := by
  apply LinearMap.ext; intro γ
  rw [twistSingleMap_mergedTwist R 0 ((gQ01SDR R i j).trans (SDR.ofIso (gQ01ShiftIso R j)))
    (gQQuotSDR_le R i j hle) (splitGQBlock R i j).δ γ]
  let qB := (gQQuotSDR_le R i j hle).i 0 (fun _ ↦ γ)
  let u0 : (SDR.singleComplex (R := R) 0 (Fin (j + 3 - (i + 2)) → R)).X 0 :=
    fun _ r ↦ γ ⟨r.1, by omega⟩
  have hp : (SDR.mergeZeroRight (diagSurjSDR R R 0 (i + 2) (j + 3) (by omega))
      (twoTermEquivZeroSDR 0 (LinearEquiv.refl R (Fin (i + 2 + 2) → Fin (j + 3 + 1) → R)))
      (fun _ ↦ 0) (fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, add_zero])).i 0 u0 =
      ((diagSurjSDR R R 0 (i + 2) (j + 3) (by omega)).i 0 u0, 0) :=
    mergeZeroRight_i R _ _ _ _ 0 u0
  have hqB1 : ∀ (u : Fin (i + 3)) (v : Fin (j + 3)),
      (qB.1 ⟨rfl⟩).1 u v = diagSurjIncl R R (i + 2) (j + 3) (fun r ↦ γ ⟨r.1, by omega⟩) u v := fun u v ↦ by
    have h1 : qB.1 ⟨rfl⟩ = (((kronRHomPolyPolyElim R (i + 2) (j + 3)).e 0).symm
        ((SDR.mergeZeroRight (diagSurjSDR R R 0 (i + 2) (j + 3) (by omega))
          (twoTermEquivZeroSDR 0 (LinearEquiv.refl R (Fin (i + 2 + 2) → Fin (j + 3 + 1) → R)))
          (fun _ ↦ 0) (fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, add_zero])).i 0 u0)).1 ⟨rfl⟩ := rfl
    rw [h1, hp]; rfl
  change ((gQ01SDR R i j).p 1 ((splitGQBlock R i j).δ 0 qB) ⟨rfl⟩) = qToQ01Map R i j hle γ
  have hδ := splitGQBlock_δ_eq R i j 0 qB
  rw [hδ]
  refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ ?_)
  · change (qB.1 ⟨rfl⟩).1 ⟨i + (0 : Fin 3).1, by dsimp [KronKind.dimTgt]; omega⟩
        ⟨r.1, by have := r.2; dsimp [KronKind.dimTgt]; omega⟩ = _
    dsimp only [qToQ01Map, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hqB1]
    dsimp only [diagSurjIncl, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hi : i ≤ r.1
    · rw [dif_tG hi, dif_tG (by have := r.2; simp only [Fin.val_zero, Nat.add_zero]; omega)]
      exact congrArg γ (Fin.ext (by dsimp only; omega))
    · rw [dif_fG hi, dif_fG (by simp only [Fin.val_zero, Nat.add_zero]; omega)]
  · change -((qB.1 ⟨rfl⟩).1 ⟨(0 : Fin 3).1, by dsimp [KronKind.dimTgt]; omega⟩
        ⟨r.1, by have := r.2; dsimp [KronKind.dimTgt]; omega⟩) = _
    dsimp only [qToQ01Map, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hqB1]
    dsimp only [diagSurjIncl, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hr : r.1 < j - i + 1
    · rw [dif_tG hr, dif_tG (by simp only [Fin.val_zero]; omega)]
      exact congrArg (fun x ↦ -(γ x)) (Fin.ext (by dsimp only; omega))
    · rw [dif_fG hr, dif_fG (by simp only [Fin.val_zero]; omega), neg_zero]

/-- `gQBlockSDR` in Case A (`i ≤ j`). -/
def gQBlockSDR_le (i j : ℕ) (hle : i ≤ j) :
    SDR (gQBlockComplex R i j) (SDR.singleComplex (R := R) 1 (Fin (i + j + 1) → R)) :=
  (splitTwistMergeToTwoTerm R (splitGQBlock R i j) 0
      ((gQ01SDR R i j).trans (SDR.ofIso (gQ01ShiftIso R j))) (gQQuotSDR_le R i j hle)
      (qToQ01Map R i j hle) (gQBlock_htw_le R i j hle)).trans
    (qToQ01SDR R i j hle)

/-! ### 2.2 Case B (`j < i`): same-degree merge and polynomial assembly -/

def gQQuotSDR_gt (i j : ℕ) (hgt : j < i) :
    SDR (gQQuotComplex R i j) (SDR.singleComplex (R := R) 1 (Fin (i - j - 1) → R)) :=
  have hgt_Q : (KronKind.poly (j + 3)).grade < (KronKind.poly (i + 3)).grade := by
    dsimp [KronKind.grade]; omega
  ((SDR.ofIso (gQQuotIso R i j)).trans (kronRHomSDR_gt R (.poly (i + 3)) (.poly (j + 3)) hgt_Q)).trans
    (SDR.ofIso (singleComplexIso 1 (finFunCongr R R (by dsimp [KronKind.grade]; omega))))

/-- Linear equivalence assembling `((c0, c1), γ)` into `C : Fin (i + j + 1) → R` when `j < i`:
- `0 ≤ d ≤ j`: `c0 d`,
- `j + 1 ≤ d < i`: `γ (i - 1 - d)`,
- `i ≤ d ≤ i + j`: `c1 (d - i)`. -/
def gQBlockEquiv_gt (i j : ℕ) (hgt : j < i) :
    (((Fin (j + 1) → R) × (Fin (j + 1) → R)) × (Fin (i - j - 1) → R)) ≃ₗ[R]
      (Fin (i + j + 1) → R) where
  toFun p d :=
    if h1 : d.1 < j + 1 then p.1.1 ⟨d.1, h1⟩
    else if h2 : d.1 < i then p.2 ⟨i - 1 - d.1, by omega⟩
    else p.1.2 ⟨d.1 - i, by have := d.2; omega⟩
  invFun C :=
    ((fun r ↦ C ⟨r.1, by have := r.2; omega⟩,
      fun r ↦ C ⟨i + r.1, by have := r.2; omega⟩),
     fun r ↦ C ⟨i - 1 - r.1, by have := r.2; omega⟩)
  left_inv := fun ⟨⟨c0, c1⟩, γ⟩ ↦ Prod.ext
    (Prod.ext
      (funext fun r ↦ by dsimp only; rw [dif_tG r.2])
      (funext fun r ↦ by
        dsimp only; rw [dif_fG (by omega), dif_fG (by omega)]
        exact congrArg c1 (Fin.ext (by dsimp only; omega))))
    (funext fun r ↦ by
      dsimp only; rw [dif_fG (by have := r.2; omega), dif_tG (by have := r.2; omega)]
      exact congrArg γ (Fin.ext (by have := r.2; dsimp only; omega)))
  right_inv := fun C ↦ funext fun d ↦ by
    dsimp only
    by_cases h1 : d.1 < j + 1
    · rw [dif_tG h1]
    · rw [dif_fG h1]
      by_cases h2 : d.1 < i
      · rw [dif_tG h2]; exact congrArg C (Fin.ext (by dsimp only; omega))
      · rw [dif_fG h2]; exact congrArg C (Fin.ext (by dsimp only; omega))
  map_add' _ _ := funext fun d ↦ by
    dsimp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]; split_ifs <;> rfl
  map_smul' c _ := funext fun d ↦ by
    dsimp only [RingHom.id_apply, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd]; split_ifs <;> rfl

/-- `gQBlockSDR` in Case B (`j < i`): both `(q0, q1)` and `Q` live in degree `1`, so the merged
twist is identically `0`! -/
def gQBlockSDR_gt (i j : ℕ) (hgt : j < i) :
    SDR (gQBlockComplex R i j) (SDR.singleComplex (R := R) 1 (Fin (i + j + 1) → R)) :=
  (splitTwistMergeSameDeg R (splitGQBlock R i j) 1 (gQ01SDR R i j) (gQQuotSDR_gt R i j hgt)).trans
    (SDR.ofIso (singleComplexIso 1 (gQBlockEquiv_gt R i j hgt)))

/-- Combined SDR retracting `gQBlockComplex` onto `singleComplex 1 (Fin (i + j + 1) → R)`
for all `i, j : ℕ`. -/
def gQBlockSDR (i j : ℕ) :
    SDR (gQBlockComplex R i j) (SDR.singleComplex (R := R) 1 (Fin (i + j + 1) → R)) :=
  if hle : i ≤ j then gQBlockSDR_le R i j hle
  else gQBlockSDR_gt R i j (by omega)

/-! ### 2.3 Uniform projection formula on `(q01, 0)` -/

private lemma merge_p_zero_right {A H_A B H_B : GradedComplex R}
    (SA : SDR A H_A) (SB : SDR B H_B)
    (δ : ∀ s, B.X s →ₗ[R] A.X (s + 1)) (hδ : ∀ s b, A.d (s + 1) (δ s b) + δ (s + 1) (B.d s b) = 0)
    (s : ℤ) (a : A.X s) :
    (SDR.merge SA SB δ hδ).p s (a, 0) = (SA.p s a, 0) := by
  change (SA.normalize.1.p s a - H_A.cast _ (SA.normalize.1.p _ (δ (s - 1) (SB.normalize.1.h s 0))),
    SB.normalize.1.p s 0) = (SA.p s a, 0)
  rw [SA.normalize.2.2.1, SB.normalize.2.2.1, map_zero, map_zero, map_zero, map_zero, map_zero, sub_zero]

private lemma splitTwistMergeToTwoTerm_p_one_zero_right {C : GradedComplex R}
    {AX BX : ℤ → Type} [∀ s, AddCommGroup (AX s)] [∀ s, Module R (AX s)]
    [∀ s, AddCommGroup (BX s)] [∀ s, Module R (BX s)]
    (sp : SDR.SplitTwist C AX BX)
    {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (SA : SDR ⟨AX, sp.dA, sp.hdA⟩ (SDR.singleComplex (R := R) (0 + 1) N))
    (SB : SDR ⟨BX, sp.dB, sp.hdB⟩ (SDR.singleComplex (R := R) 0 M))
    (f : M →ₗ[R] N) (hf : twistSingleMap 0 (SDR.mergedTwist SA SB sp.δ) = f)
    (x : C.X 1) (a : AX 1) (hx : sp.iso.e 1 x = (a, 0)) :
    (splitTwistMergeToTwoTerm R sp 0 SA SB f hf).p 1 x = (0, SA.p 1 a) := by
  change (twoTermComplexIso 0 (LinearEquiv.refl R M) (LinearEquiv.refl R N)
      (fun x ↦ congrFun (congrArg DFunLike.coe hf) x)).e 1
    ((twistSingleToTwoTermIso 0 (SDR.mergedTwist SA SB sp.δ) (SDR.mergedTwist_anti SA SB sp.δ sp.hδ)).e 1
      ((SDR.merge SA SB sp.δ sp.hδ).p 1 (sp.iso.e 1 x))) = (0, SA.p 1 a)
  rw [hx, merge_p_zero_right]; rfl

private lemma splitTwistMergeSameDeg_p_zero_right {C : GradedComplex R}
    {AX BX : ℤ → Type} [∀ s, AddCommGroup (AX s)] [∀ s, Module R (AX s)]
    [∀ s, AddCommGroup (BX s)] [∀ s, Module R (BX s)]
    (sp : SDR.SplitTwist C AX BX) (q : ℤ)
    {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (SA : SDR ⟨AX, sp.dA, sp.hdA⟩ (SDR.singleComplex (R := R) q M))
    (SB : SDR ⟨BX, sp.dB, sp.hdB⟩ (SDR.singleComplex (R := R) q N))
    (x : C.X q) (a : AX q) (hx : sp.iso.e q x = (a, 0)) :
    (splitTwistMergeSameDeg R sp q SA SB).p q x ⟨rfl⟩ = (SA.p q a ⟨rfl⟩, 0) := by
  change (((SDR.merge SA SB sp.δ sp.hδ).p q (sp.iso.e q x)).1 ⟨rfl⟩,
    ((SDR.merge SA SB sp.δ sp.hδ).p q (sp.iso.e q x)).2 ⟨rfl⟩) = (SA.p q a ⟨rfl⟩, 0)
  rw [hx, merge_p_zero_right]; rfl

/-- Uniform projection formula for `gQBlockSDR.p 1` when `Q = 0`:
equals `q01ToPolyMap R i j (gQ01SDR.p 1 q01)` for ALL `i, j : ℕ`! -/
lemma gQBlockSDR_p_of_zero (i j : ℕ) (q01 : GQ01X R j 1) :
    (gQBlockSDR R i j).p 1 (q01, 0) ⟨rfl⟩ = q01ToPolyMap R i j ((gQ01SDR R i j).p 1 q01 ⟨rfl⟩) := by
  by_cases hle : i ≤ j
  · have hdef : gQBlockSDR R i j = gQBlockSDR_le R i j hle := by dsimp [gQBlockSDR]; rw [dif_tG hle]
    rw [hdef, gQBlockSDR_le]
    rw [sdr_trans_p, splitTwistMergeToTwoTerm_p_one_zero_right R (splitGQBlock R i j)
      ((gQ01SDR R i j).trans (SDR.ofIso (gQ01ShiftIso R j))) (gQQuotSDR_le R i j hle)
      (qToQ01Map R i j hle) (gQBlock_htw_le R i j hle) (q01, 0) q01 rfl]
    rfl
  · have hgt : j < i := by omega
    have hdef : gQBlockSDR R i j = gQBlockSDR_gt R i j hgt := by dsimp [gQBlockSDR]; rw [dif_fG hle]
    rw [hdef, gQBlockSDR_gt, sdr_trans_p]
    change gQBlockEquiv_gt R i j hgt
      ((splitTwistMergeSameDeg R (splitGQBlock R i j) 1 (gQ01SDR R i j) (gQQuotSDR_gt R i j hgt)).p 1
        (q01, 0) ⟨rfl⟩) = _
    rw [splitTwistMergeSameDeg_p_zero_right R (splitGQBlock R i j) 1 (gQ01SDR R i j) (gQQuotSDR_gt R i j hgt)
      (q01, 0) q01 rfl]
    funext d
    dsimp only [gQBlockEquiv_gt, q01ToPolyMap, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases h1 : d.1 < j + 1
    · rw [dif_tG h1, dif_tG h1, dif_fG (by omega), add_zero]
    · rw [dif_fG h1, dif_fG h1, zero_add]
      by_cases h2 : d.1 < i
      · rw [dif_tG h2, dif_fG (by omega)]; rfl
      · rw [dif_fG h2, dif_tG (by have := d.2; omega)]

private lemma splitTwistMergeSameDeg_p_of_i {C : GradedComplex R}
    {AX BX : ℤ → Type} [∀ s, AddCommGroup (AX s)] [∀ s, Module R (AX s)]
    [∀ s, AddCommGroup (BX s)] [∀ s, Module R (BX s)]
    (sp : SDR.SplitTwist C AX BX) (q : ℤ)
    {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (SA : SDR ⟨AX, sp.dA, sp.hdA⟩ (SDR.singleComplex (R := R) q M))
    (SB : SDR ⟨BX, sp.dB, sp.hdB⟩ (SDR.singleComplex (R := R) q N))
    (x : C.X q) (a : AX q) (n : (SDR.singleComplex (R := R) q N).X q)
    (hx : sp.iso.e q x = (a, SB.i q n)) :
    (splitTwistMergeSameDeg R sp q SA SB).p q x ⟨rfl⟩ = (SA.p q a ⟨rfl⟩, n ⟨rfl⟩) := by
  have hhi : SB.normalize.1.h q (SB.i q n) = 0 := by
    have h := SB.normalize.2.2.2.h_i q n
    rwa [SB.normalize.2.1] at h
  have hmerge : (SDR.merge SA SB sp.δ sp.hδ).p q (a, SB.i q n) = (SA.p q a, n) := by
    change (SA.normalize.1.p q a - (SDR.singleComplex (R := R) q M).cast _
        (SA.normalize.1.p _ (sp.δ (q - 1) (SB.normalize.1.h q (SB.i q n)))),
      SB.normalize.1.p q (SB.i q n)) = _
    rw [hhi, map_zero, map_zero, map_zero, sub_zero, SA.normalize.2.2.1, SB.normalize.2.2.1, SB.p_i]
  change (((SDR.merge SA SB sp.δ sp.hδ).p q (sp.iso.e q x)).1 ⟨rfl⟩,
    ((SDR.merge SA SB sp.δ sp.hδ).p q (sp.iso.e q x)).2 ⟨rfl⟩) = (SA.p q a ⟨rfl⟩, n ⟨rfl⟩)
  rw [hx, hmerge]

private lemma splitTwistMergeSameDeg_trans_iso_p_of_i {C : GradedComplex R}
    {AX BX : ℤ → Type} [∀ s, AddCommGroup (AX s)] [∀ s, Module R (AX s)]
    [∀ s, AddCommGroup (BX s)] [∀ s, Module R (BX s)]
    (sp : SDR.SplitTwist C AX BX) (q : ℤ)
    {M N K : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup K] [Module R K]
    (SA : SDR ⟨AX, sp.dA, sp.hdA⟩ (SDR.singleComplex (R := R) q M))
    (SB : SDR ⟨BX, sp.dB, sp.hdB⟩ (SDR.singleComplex (R := R) q N))
    (e : (M × N) ≃ₗ[R] K)
    (x : C.X q) (a : AX q) (n : (SDR.singleComplex (R := R) q N).X q)
    (hx : sp.iso.e q x = (a, SB.i q n)) :
    ((splitTwistMergeSameDeg R sp q SA SB).trans (SDR.ofIso (singleComplexIso q e))).p q x ⟨rfl⟩ =
      e (SA.p q a ⟨rfl⟩, n ⟨rfl⟩) :=
  congrArg e (splitTwistMergeSameDeg_p_of_i R sp q SA SB x a n hx)

/-- In Case B (`j < i`), projection of `gQBlockSDR` on `(q01, gQQuotSDR_gt.i 1 γ)` reads
`gQBlockEquiv_gt (gQ01SDR.p 1 q01, γ)` directly (by the `h ∘ i = 0` normalization side condition). -/
lemma gQBlockSDR_gt_p_of_i (i j : ℕ) (hgt : j < i) (q01 : GQ01X R j 1) (γ : Fin (i - j - 1) → R) :
    (gQBlockSDR R i j).p 1 (q01, (gQQuotSDR_gt R i j hgt).i 1 (fun _ ↦ γ)) ⟨rfl⟩ =
      gQBlockEquiv_gt R i j hgt ((gQ01SDR R i j).p 1 q01 ⟨rfl⟩, γ) := by
  have hdef : gQBlockSDR R i j = gQBlockSDR_gt R i j hgt := by
    dsimp [gQBlockSDR]; rw [dif_fG (by omega)]
  rw [hdef, gQBlockSDR_gt]
  exact splitTwistMergeSameDeg_trans_iso_p_of_i R (splitGQBlock R i j) 1
    (gQ01SDR R i j) (gQQuotSDR_gt R i j hgt) (gQBlockEquiv_gt R i j hgt) _ q01 (fun _ ↦ γ) rfl

/-! ## Section 3: Merging with `u` (`gQUSDR`) and full Layer 2 SDR (`gSDR`) -/

/-- Degree-0 differential `u ↦ u • (z^i - z^j)` of the reduced Layer 2 base complex. -/
def gRedD0 (i j : ℕ) : R →ₗ[R] (Fin (i + j + 1) → R) where
  toFun r k := (if k.1 = i then r else 0) - (if k.1 = j then r else 0)
  map_add' x y := funext fun k ↦ by dsimp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' c x := funext fun k ↦ by
    dsimp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

lemma gRedD0_eq_smallD0_fst (i j : ℕ) (r : R) :
    gRedD0 R i j r = (smallD0 R i j r).1 := rfl

/-- Reduced Layer 2 base complex: `R --(gRedD0)--> Fin (i + j + 1) → R` in degrees `0, 1`. -/
abbrev gRedBaseComplex (i j : ℕ) : GradedComplex R :=
  SDR.twoTermComplex (R := R) 0 (gRedD0 R i j)

/-- Full reduced Layer 2 complex: `gRedBaseComplex R i j × singleComplex 1 R`
(carrying `u` in degree `0` and `(C, e)` in degree `1`). -/
abbrev gRedComplex (i j : ℕ) : GradedComplex R :=
  (gRedBaseComplex R i j).prod (SDR.singleComplex (R := R) 1 R)

def gQBlockShiftIso (i j : ℕ) :
    GradedIso (SDR.singleComplex (R := R) 1 (Fin (i + j + 1) → R))
      (SDR.singleComplex (R := R) (0 + 1) (Fin (i + j + 1) → R)) where
  e _ :=
    { toFun := fun f h ↦ f ⟨by have := h.down; omega⟩
      invFun := fun g h ↦ g ⟨by have := h.down; omega⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  comm _ _ := rfl

lemma gQU_htw (i j : ℕ) :
    twistSingleMap 0 (SDR.mergedTwist ((gQBlockSDR R i j).trans (SDR.ofIso (gQBlockShiftIso R i j)))
        (SDR.ofIso (gUQuotIso R i j)) (splitGQU R i j).δ) =
      gRedD0 R i j := by
  apply LinearMap.ext; intro r
  rw [twistSingleMap_mergedTwist R 0 ((gQBlockSDR R i j).trans (SDR.ofIso (gQBlockShiftIso R i j)))
    (SDR.ofIso (gUQuotIso R i j)) (splitGQU R i j).δ r]
  let u0 : (SDR.singleComplex (R := R) 0 R).X 0 := fun _ ↦ r
  let q01 : GQ01X R j 1 :=
    ((fun _ k v ↦ if v.1 = j + k.1 then -r else 0, fun _ _ _ ↦ 0),
     (fun _ k v ↦ if v.1 = k.1 then r else 0, fun _ _ _ ↦ 0))
  have hδ : (splitGQU R i j).δ 0 u0 = (q01, 0) := splitGQU_δ_eq R i j 0 u0
  change (gQBlockSDR R i j).p 1 ((splitGQU R i j).δ 0 u0) ⟨rfl⟩ = gRedD0 R i j r
  rw [hδ, gQBlockSDR_p_of_zero, gQ01SDR_p_eq]
  funext d
  change (if h : d.1 < j + 1 then (if d.1 = j + 0 then -r else 0) else 0) +
    (if h : i ≤ d.1 ∧ d.1 - i < j + 1 then (if d.1 - i = 0 then r else 0) else 0) =
    (if d.1 = i then r else 0) - (if d.1 = j then r else 0)
  simp only [Nat.add_zero]
  split_ifs <;> first | omega | ring

/-- SDR retracting `gQUComplex` onto `gRedBaseComplex = twoTermComplex 0 (gRedD0 R i j)`. -/
def gQUSDR (i j : ℕ) : SDR (gQUComplex R i j) (gRedBaseComplex R i j) :=
  splitTwistMergeToTwoTerm R (splitGQU R i j) 0
    ((gQBlockSDR R i j).trans (SDR.ofIso (gQBlockShiftIso R i j)))
    (SDR.ofIso (gUQuotIso R i j)) (gRedD0 R i j) (gQU_htw R i j)

/-- Full SDR retracting Layer 2 (`gComplex R i j`) onto `gRedComplex R i j`. -/
def gSDR (i j : ℕ) : SDR (gComplex R i j) (gRedComplex R i j) :=
  (gToCorePSDR R i j).trans
    ((((gCorePToQUSDR R i j).trans (gQUSDR R i j)).prod
      (SDR.refl (SDR.singleComplex (R := R) 1 R))))

/-! ## Section 4: Clean projection and inclusion exports for `GraphHom.lean` -/

/-- Lift a `(GBlocksX, e)` pair (with `t = 0`) into `(gComplex R i j).X s`. -/
def gBlocksELift (i j : ℕ) (s : ℤ) (b : GBlocksX R i j s)
    (e : (SDR.singleComplex (R := R) 1 R).X s) : (gComplex R i j).X s :=
  (layerGSplitEEquiv R i j s).symm
    ((gCoreSplitTEquiv R i j s).symm ((gNoTToBlocksEquiv R i j s).symm b, 0), e)

private lemma splitTwistMergeToTwoTerm_p_zero {C : GradedComplex R}
    {AX BX : ℤ → Type} [∀ s, AddCommGroup (AX s)] [∀ s, Module R (AX s)]
    [∀ s, AddCommGroup (BX s)] [∀ s, Module R (BX s)]
    (sp : SDR.SplitTwist C AX BX)
    {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (SA : SDR ⟨AX, sp.dA, sp.hdA⟩ (SDR.singleComplex (R := R) (0 + 1) N))
    (SB : SDR ⟨BX, sp.dB, sp.hdB⟩ (SDR.singleComplex (R := R) 0 M))
    (f : M →ₗ[R] N) (hf : twistSingleMap 0 (SDR.mergedTwist SA SB sp.δ) = f)
    (x : C.X 0) :
    ((splitTwistMergeToTwoTerm R sp 0 SA SB f hf).p 0 x).1 ⟨rfl⟩ =
      SB.p 0 (sp.iso.e 0 x).2 ⟨rfl⟩ := by
  change (SB.normalize.1.p 0 (sp.iso.e 0 x).2) ⟨rfl⟩ = SB.p 0 (sp.iso.e 0 x).2 ⟨rfl⟩
  rw [SB.normalize.2.2.1]

lemma gQUSDR_p_deg0 (i j : ℕ) (qu : GQUX R i j 0) :
    ((gQUSDR R i j).p 0 qu).1 ⟨rfl⟩ = qu.2 ⟨rfl⟩ := by
  rw [gQUSDR]
  exact splitTwistMergeToTwoTerm_p_zero R (splitGQU R i j)
    ((gQBlockSDR R i j).trans (SDR.ofIso (gQBlockShiftIso R i j)))
    (SDR.ofIso (gUQuotIso R i j)) (gRedD0 R i j) (gQU_htw R i j) qu

lemma gQUSDR_p_deg1 (i j : ℕ) (qu : GQUX R i j 1) :
    ((gQUSDR R i j).p 1 qu).2 ⟨rfl⟩ = (gQBlockSDR R i j).p 1 qu.1 ⟨rfl⟩ := by
  have hqu2 : qu.2 = 0 := funext fun h ↦ by have := h.down; omega
  have hpair : (splitGQU R i j).iso.e 1 qu = (qu.1, 0) := Prod.ext rfl hqu2
  have hp := splitTwistMergeToTwoTerm_p_one_zero_right R (splitGQU R i j)
    ((gQBlockSDR R i j).trans (SDR.ofIso (gQBlockShiftIso R i j))) (SDR.ofIso (gUQuotIso R i j))
    (gRedD0 R i j) (gQU_htw R i j) qu qu.1 hpair
  rw [gQUSDR]
  have h2 : ((splitTwistMergeToTwoTerm R (splitGQU R i j) 0
      ((gQBlockSDR R i j).trans (SDR.ofIso (gQBlockShiftIso R i j))) (SDR.ofIso (gUQuotIso R i j))
      (gRedD0 R i j) (gQU_htw R i j)).p 1 qu).2 ⟨rfl⟩ =
      (((gQBlockSDR R i j).trans (SDR.ofIso (gQBlockShiftIso R i j))).p 1 qu.1) ⟨rfl⟩ :=
    congrFun (congrArg Prod.snd hp) ⟨rfl⟩
  exact h2.trans (congrFun (sdr_trans_p R (gQBlockSDR R i j) (SDR.ofIso (gQBlockShiftIso R i j)) 1 qu.1) ⟨rfl⟩)

private lemma mergeZeroRight_p_zero_right {A H_A B : GradedComplex R}
    (SA : SDR A H_A) (SB : SDR B (GradedComplex.zero R))
    (δ : ∀ s, B.X s →ₗ[R] A.X (s + 1)) (hδ : ∀ s b, A.d (s + 1) (δ s b) + δ (s + 1) (B.d s b) = 0)
    (s : ℤ) (a : A.X s) :
    (SDR.mergeZeroRight SA SB δ hδ).p s (a, 0) = SA.p s a := by
  change SA.normalize.1.p s a - H_A.cast _ (SA.normalize.1.p _ (δ (s - 1) (SB.normalize.1.h s 0))) = SA.p s a
  rw [map_zero, map_zero, map_zero, map_zero, sub_zero, SA.normalize.2.2.1]

private lemma splitTwistMergeZeroRight_p_zero_right {C : GradedComplex R}
    {AX BX : ℤ → Type} [∀ s, AddCommGroup (AX s)] [∀ s, Module R (AX s)]
    [∀ s, AddCommGroup (BX s)] [∀ s, Module R (BX s)]
    (sp : SDR.SplitTwist C AX BX) {H_A : GradedComplex R}
    (SA : SDR ⟨AX, sp.dA, sp.hdA⟩ H_A) (SB : SDR ⟨BX, sp.dB, sp.hdB⟩ (GradedComplex.zero R))
    (s : ℤ) (x : C.X s) (a : AX s) (hx : sp.iso.e s x = (a, 0)) :
    ((SDR.ofIso sp.iso).trans (SDR.mergeZeroRight SA SB sp.δ sp.hδ)).p s x = SA.p s a := by
  change (SDR.mergeZeroRight SA SB sp.δ sp.hδ).p s (sp.iso.e s x) = SA.p s a
  rw [hx, mergeZeroRight_p_zero_right]

/-- Projection of `gToCorePSDR` on `gBlocksELift R i j s b e` is `(b.2.2, e)`. -/
lemma gToCorePSDR_p_blocksELift (i j : ℕ) (s : ℤ) (b : GBlocksX R i j s)
    (e : (SDR.singleComplex (R := R) 1 R).X s) :
    (gToCorePSDR R i j).p s (gBlocksELift R i j s b e) = (b.2.2, e) := by
  let xCore : (gCoreComplex R i j).X s := (gCoreSplitTEquiv R i j s).symm ((gNoTToBlocksEquiv R i j s).symm b, 0)
  have hcore : (gCoreToCorePSDR R i j).p s xCore = b.2.2 := by
    have h1 := sdr_trans_p R ((gCoreToNoTSDR R i j).trans (SDR.ofIso (gNoTToBlocksIso R i j)))
      (gBlocksToCorePSDR R i j) s xCore
    have h2 := sdr_trans_p R (gCoreToNoTSDR R i j) (SDR.ofIso (gNoTToBlocksIso R i j)) s xCore
    have hnot : (gCoreToNoTSDR R i j).p s xCore = (gNoTToBlocksEquiv R i j s).symm b := by
      have hiso : (splitGNoT R i j).iso.e s xCore = ((gNoTToBlocksEquiv R i j s).symm b, 0) :=
        (gCoreSplitTEquiv R i j s).apply_symm_apply _
      rw [gCoreToNoTSDR]
      exact splitTwistMergeZeroRight_p_zero_right R (splitGNoT R i j) _ _ s xCore
        ((gNoTToBlocksEquiv R i j s).symm b) hiso
    rw [gCoreToCorePSDR, h1, h2, hnot]
    change (gBlocksToCorePSDR R i j).p s ((gNoTToBlocksEquiv R i j s) ((gNoTToBlocksEquiv R i j s).symm b)) = b.2.2
    rw [(gNoTToBlocksEquiv R i j s).apply_symm_apply, gBlocksToCorePSDR_p_eq]
  rw [gToCorePSDR, sdr_trans_p]
  have hiso : ((SDR.ofIso (gSplitEIso R i j)).trans (SDR.ofIso (gCoreZeroTwistIso R i j))).p s
      (gBlocksELift R i j s b e) = (xCore, e) := by
    change (gCoreZeroTwistIso R i j).e s ((gSplitEIso R i j).e s (gBlocksELift R i j s b e)) = _
    dsimp only [gBlocksELift, gSplitEIso, gCoreZeroTwistIso, xCore]
    change (layerGSplitEEquiv R i j s ((layerGSplitEEquiv R i j s).symm _)) = _
    rw [(layerGSplitEEquiv R i j s).apply_symm_apply]; rfl
  rw [hiso]
  exact (sdr_prod_p R (gCoreToCorePSDR R i j) (SDR.refl _) s xCore e).trans (Prod.ext hcore rfl)

/-- Second projection of `gSDR` is the pin coordinate `e = g - t` in every degree. -/
lemma gSDR_p_snd (i j : ℕ) (s : ℤ) (x : (gComplex R i j).X s) :
    ((gSDR R i j).p s x).2 = (layerGSplitEEquiv R i j s x).2 := by
  rw [gSDR, sdr_trans_p]
  exact (congrArg Prod.snd (sdr_prod_p R ((gCorePToQUSDR R i j).trans (gQUSDR R i j)) (SDR.refl _) s _ _)).trans
    (gToCorePSDR_p_snd R i j s x)

/-- Degree-0 projection of `gSDR` on `gBlocksELift` reads the vertex-4 scalar `u`. -/
lemma gSDR_p_deg0_blocksELift (i j : ℕ) (b : GBlocksX R i j 0) :
    (((gSDR R i j).p 0 (gBlocksELift R i j 0 b 0)).1).1 ⟨rfl⟩ = b.2.2.2.2.2 ⟨rfl⟩ := by
  rw [gSDR, sdr_trans_p, gToCorePSDR_p_blocksELift]
  have hp := sdr_prod_p R ((gCorePToQUSDR R i j).trans (gQUSDR R i j))
    (SDR.refl (SDR.singleComplex (R := R) 1 R)) 0 b.2.2 (0 : (SDR.singleComplex (R := R) 1 R).X 0)
  rw [hp, sdr_trans_p, gCorePToQUSDR_p_eq, gQUSDR_p_deg0]

/-- Degree-1 projection of `gSDR` on `gBlocksELift` reads `(gQBlockSDR.p 1 (q01, Q), e)`. -/
lemma gSDR_p_deg1_blocksELift (i j : ℕ) (b : GBlocksX R i j 1)
    (e : (SDR.singleComplex (R := R) 1 R).X 1) :
    (((gSDR R i j).p 1 (gBlocksELift R i j 1 b e)).1).2 ⟨rfl⟩ =
      (gQBlockSDR R i j).p 1 b.2.2.2.2.1 ⟨rfl⟩ ∧
    ((gSDR R i j).p 1 (gBlocksELift R i j 1 b e)).2 = e := by
  rw [gSDR, sdr_trans_p, gToCorePSDR_p_blocksELift]
  have hp := sdr_prod_p R ((gCorePToQUSDR R i j).trans (gQUSDR R i j))
    (SDR.refl (SDR.singleComplex (R := R) 1 R)) 1 b.2.2 e
  rw [hp]
  refine ⟨?_, rfl⟩
  rw [sdr_trans_p, gCorePToQUSDR_p_eq, gQUSDR_p_deg1]

/-- Pure pin inclusion `(gSDR R i j).i 1 (0, e)` puts `e` ONLY on the pin arrow `.g`
and vanishes on every other arrow and vertex! -/
lemma gSDR_i_deg1_e (i j : ℕ) (e : (SDR.singleComplex (R := R) 1 R).X 1) :
    (gSDR R i j).i 1 (0, e) = (layerGSplitEEquiv R i j 1).symm (0, e) := by
  have h1 := sdr_trans_i R (gToCorePSDR R i j)
    (((gCorePToQUSDR R i j).trans (gQUSDR R i j)).prod (SDR.refl (SDR.singleComplex (R := R) 1 R))) 1 (0, e)
  have h2 := sdr_prod_i R ((gCorePToQUSDR R i j).trans (gQUSDR R i j))
    (SDR.refl (SDR.singleComplex (R := R) 1 R)) 1 0 e
  have h3 : ((gCorePToQUSDR R i j).trans (gQUSDR R i j)).i 1 0 = 0 := map_zero _
  have hrfl : (SDR.refl (SDR.singleComplex (R := R) 1 R)).i 1 e = e := rfl
  rw [gSDR, h1, h2, h3, hrfl]
  exact gToCorePSDR_i_snd R i j 1 e

end LayerGFinal

end IntegralARC.ProjectiveLine
