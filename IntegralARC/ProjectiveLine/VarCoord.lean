/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.GradedVariations
public import IntegralARC.ProjectiveLine.SDR

/-!
# Coordinate representation and 4-layer triangular decomposition of `Var_{A₀}(L_i, L_j)`

This module packages `P1Var false (graphRaw R i) (graphRaw R j)` as a `GradedComplex R`
(`p1VarComplex R i j`), identifies it via a degreewise linear equivalence with explicit
`PLift`-guarded homogeneous linear maps (`Hom2`) on vertices `Fin 8` and non-pin labels
`P1Label0`, and defines the 4-layer partition:

- **Layer 0 (`F`)**: `iota1, iota00, iota01, iotaR0, iotaRX, iotaRY, rel5, rel5S, rel6, rel6S, rel7_1, rel7_0, rel7S`
- **Layer 1 (`N`)**: `abv 2, abvR 2, rel3, rel3S`
- **Layer 2 (`G`)**: vertices `Fin 8` + `kron, h1, h0, abv 0,1, abvR 0,1, c, cR, t, g, q, qR, rel1, rel1S, rel2, rel2S`
- **Layer 3 (`AB`)**: `mn, mnR, vz, vzR, rel4, rel4S, rel4U, rel4W`
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra DifferentialGraded

private lemma dif_t' {α : Sort*} {p : Prop} [Decidable p] (h : p) {a : p → α} {b : ¬ p → α} :
    (if hp : p then a hp else b hp) = a h := by split_ifs; rfl

private lemma dif_f' {α : Sort*} {p : Prop} [Decidable p] (h : ¬ p) {a : p → α} {b : ¬ p → α} :
    (if hp : p then a hp else b hp) = b h := by split_ifs; rfl

/-! ## Section 1: Two-degree homogeneous linear maps (`Hom2`) -/

section Hom2Def

variable (R : Type) [CommRing R]

/-- A homogeneous degree-`d` `R`-linear map from a 2-degree space `(Fin a0 → R) × (Fin a1 → R)`
(in degrees `0, 1`) to `(Fin b0 → R) × (Fin b1 → R)` (in degrees `0, 1`), stored as a
`PLift`-guarded structure for O(1) typeclass synthesis. -/
structure Hom2 (a0 a1 b0 b1 : ℕ) (d : ℤ) : Type where
  f00 : PLift (d = 0) → (Fin a0 → R) →ₗ[R] (Fin b0 → R)
  f11 : PLift (d = 0) → (Fin a1 → R) →ₗ[R] (Fin b1 → R)
  f01 : PLift (d = 1) → (Fin a0 → R) →ₗ[R] (Fin b1 → R)
  f10 : PLift (d = -1) → (Fin a1 → R) →ₗ[R] (Fin b0 → R)

variable {R}

@[ext] lemma Hom2.ext {a0 a1 b0 b1 : ℕ} {d : ℤ} {x y : Hom2 R a0 a1 b0 b1 d}
    (h00 : x.f00 = y.f00) (h11 : x.f11 = y.f11) (h01 : x.f01 = y.f01) (h10 : x.f10 = y.f10) :
    x = y := by
  cases x; cases y; congr

instance {a0 a1 b0 b1 : ℕ} {d : ℤ} : AddCommGroup (Hom2 R a0 a1 b0 b1 d) where
  zero := ⟨0, 0, 0, 0⟩
  add x y := ⟨x.f00 + y.f00, x.f11 + y.f11, x.f01 + y.f01, x.f10 + y.f10⟩
  neg x := ⟨-x.f00, -x.f11, -x.f01, -x.f10⟩
  sub x y := ⟨x.f00 - y.f00, x.f11 - y.f11, x.f01 - y.f01, x.f10 - y.f10⟩
  nsmul n x := ⟨n • x.f00, n • x.f11, n • x.f01, n • x.f10⟩
  zsmul n x := ⟨n • x.f00, n • x.f11, n • x.f01, n • x.f10⟩
  add_assoc _ _ _ := Hom2.ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := Hom2.ext (zero_add _) (zero_add _) (zero_add _) (zero_add _)
  add_zero _ := Hom2.ext (add_zero _) (add_zero _) (add_zero _) (add_zero _)
  add_comm _ _ := Hom2.ext (add_comm _ _) (add_comm _ _) (add_comm _ _) (add_comm _ _)
  nsmul_zero _ := Hom2.ext (zero_nsmul _) (zero_nsmul _) (zero_nsmul _) (zero_nsmul _)
  nsmul_succ _ _ := Hom2.ext (succ_nsmul _ _) (succ_nsmul _ _) (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' _ := Hom2.ext (zero_zsmul _) (zero_zsmul _) (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n a := Hom2.ext (SubNegMonoid.zsmul_succ' n a.f00) (SubNegMonoid.zsmul_succ' n a.f11)
    (SubNegMonoid.zsmul_succ' n a.f01) (SubNegMonoid.zsmul_succ' n a.f10)
  zsmul_neg' n a := Hom2.ext (SubNegMonoid.zsmul_neg' n a.f00) (SubNegMonoid.zsmul_neg' n a.f11)
    (SubNegMonoid.zsmul_neg' n a.f01) (SubNegMonoid.zsmul_neg' n a.f10)
  sub_eq_add_neg _ _ := Hom2.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  neg_add_cancel _ := Hom2.ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)

instance {a0 a1 b0 b1 : ℕ} {d : ℤ} : Module R (Hom2 R a0 a1 b0 b1 d) where
  smul c x := ⟨c • x.f00, c • x.f11, c • x.f01, c • x.f10⟩
  one_smul _ := Hom2.ext (one_smul R _) (one_smul R _) (one_smul R _) (one_smul R _)
  mul_smul c₁ c₂ _ := Hom2.ext (mul_smul c₁ c₂ _) (mul_smul c₁ c₂ _) (mul_smul c₁ c₂ _) (mul_smul c₁ c₂ _)
  smul_zero c := Hom2.ext (smul_zero c) (smul_zero c) (smul_zero c) (smul_zero c)
  smul_add c _ _ := Hom2.ext (smul_add c _ _) (smul_add c _ _) (smul_add c _ _) (smul_add c _ _)
  add_smul c₁ c₂ _ := Hom2.ext (add_smul c₁ c₂ _) (add_smul c₁ c₂ _) (add_smul c₁ c₂ _) (add_smul c₁ c₂ _)
  zero_smul x := Hom2.ext (zero_smul R x.f00) (zero_smul R x.f11) (zero_smul R x.f01) (zero_smul R x.f10)

@[simp] lemma Hom2.zero_f00 {a0 a1 b0 b1 : ℕ} {d : ℤ} : (0 : Hom2 R a0 a1 b0 b1 d).f00 = 0 := rfl
@[simp] lemma Hom2.zero_f11 {a0 a1 b0 b1 : ℕ} {d : ℤ} : (0 : Hom2 R a0 a1 b0 b1 d).f11 = 0 := rfl
@[simp] lemma Hom2.zero_f01 {a0 a1 b0 b1 : ℕ} {d : ℤ} : (0 : Hom2 R a0 a1 b0 b1 d).f01 = 0 := rfl
@[simp] lemma Hom2.zero_f10 {a0 a1 b0 b1 : ℕ} {d : ℤ} : (0 : Hom2 R a0 a1 b0 b1 d).f10 = 0 := rfl

@[simp] lemma Hom2.add_f00 {a0 a1 b0 b1 : ℕ} {d : ℤ} (x y : Hom2 R a0 a1 b0 b1 d) :
    (x + y).f00 = x.f00 + y.f00 := rfl
@[simp] lemma Hom2.add_f11 {a0 a1 b0 b1 : ℕ} {d : ℤ} (x y : Hom2 R a0 a1 b0 b1 d) :
    (x + y).f11 = x.f11 + y.f11 := rfl
@[simp] lemma Hom2.add_f01 {a0 a1 b0 b1 : ℕ} {d : ℤ} (x y : Hom2 R a0 a1 b0 b1 d) :
    (x + y).f01 = x.f01 + y.f01 := rfl
@[simp] lemma Hom2.add_f10 {a0 a1 b0 b1 : ℕ} {d : ℤ} (x y : Hom2 R a0 a1 b0 b1 d) :
    (x + y).f10 = x.f10 + y.f10 := rfl
@[simp] lemma Hom2.smul_f00 {a0 a1 b0 b1 : ℕ} {d : ℤ} (c : R) (x : Hom2 R a0 a1 b0 b1 d) :
    (c • x).f00 = c • x.f00 := rfl
@[simp] lemma Hom2.smul_f11 {a0 a1 b0 b1 : ℕ} {d : ℤ} (c : R) (x : Hom2 R a0 a1 b0 b1 d) :
    (c • x).f11 = c • x.f11 := rfl
@[simp] lemma Hom2.smul_f01 {a0 a1 b0 b1 : ℕ} {d : ℤ} (c : R) (x : Hom2 R a0 a1 b0 b1 d) :
    (c • x).f01 = c • x.f01 := rfl
@[simp] lemma Hom2.smul_f10 {a0 a1 b0 b1 : ℕ} {d : ℤ} (c : R) (x : Hom2 R a0 a1 b0 b1 d) :
    (c • x).f10 = c • x.f10 := rfl

/-- Convert a `Hom2` tuple into an `R`-linear map on `(Fin a0 → R) × (Fin a1 → R)`. -/
def Hom2.toLM {a0 a1 b0 b1 : ℕ} {d : ℤ} (f : Hom2 R a0 a1 b0 b1 d) :
    ((Fin a0 → R) × (Fin a1 → R)) →ₗ[R] ((Fin b0 → R) × (Fin b1 → R)) where
  toFun x :=
    if hd0 : d = 0 then (f.f00 ⟨hd0⟩ x.1, f.f11 ⟨hd0⟩ x.2)
    else if hd1 : d = 1 then (0, f.f01 ⟨hd1⟩ x.1)
    else if hdm1 : d = -1 then (f.f10 ⟨hdm1⟩ x.2, 0)
    else 0
  map_add' x y := by
    by_cases hd0 : d = 0
    · rw [dif_t' hd0, dif_t' hd0, dif_t' hd0]
      exact Prod.ext (map_add _ x.1 y.1) (map_add _ x.2 y.2)
    · by_cases hd1 : d = 1
      · rw [dif_f' hd0, dif_t' hd1, dif_f' hd0, dif_t' hd1, dif_f' hd0, dif_t' hd1]
        exact Prod.ext (add_zero 0).symm (map_add _ x.1 y.1)
      · by_cases hdm1 : d = -1
        · rw [dif_f' hd0, dif_f' hd1, dif_t' hdm1, dif_f' hd0, dif_f' hd1, dif_t' hdm1,
            dif_f' hd0, dif_f' hd1, dif_t' hdm1]
          exact Prod.ext (map_add _ x.2 y.2) (add_zero 0).symm
        · rw [dif_f' hd0, dif_f' hd1, dif_f' hdm1, dif_f' hd0, dif_f' hd1, dif_f' hdm1,
            dif_f' hd0, dif_f' hd1, dif_f' hdm1, add_zero]
  map_smul' c x := by
    by_cases hd0 : d = 0
    · rw [dif_t' hd0, dif_t' hd0]
      exact Prod.ext (map_smul _ c x.1) (map_smul _ c x.2)
    · by_cases hd1 : d = 1
      · rw [dif_f' hd0, dif_t' hd1, dif_f' hd0, dif_t' hd1]
        exact Prod.ext (smul_zero c).symm (map_smul _ c x.1)
      · by_cases hdm1 : d = -1
        · rw [dif_f' hd0, dif_f' hd1, dif_t' hdm1, dif_f' hd0, dif_f' hd1, dif_t' hdm1]
          exact Prod.ext (map_smul _ c x.2) (smul_zero c).symm
        · rw [dif_f' hd0, dif_f' hd1, dif_f' hdm1, dif_f' hd0, dif_f' hd1, dif_f' hdm1,
            RingHom.id_apply, smul_zero]

lemma Hom2.toLM_add {a0 a1 b0 b1 : ℕ} {d : ℤ} (f g : Hom2 R a0 a1 b0 b1 d) :
    Hom2.toLM (f + g) = Hom2.toLM f + Hom2.toLM g := by
  apply LinearMap.ext; intro x
  dsimp only [Hom2.toLM, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
  by_cases hd0 : d = 0
  · rw [dif_t' hd0, dif_t' hd0, dif_t' hd0, Hom2.add_f00, Hom2.add_f11]; rfl
  · by_cases hd1 : d = 1
    · rw [dif_f' hd0, dif_t' hd1, dif_f' hd0, dif_t' hd1, dif_f' hd0, dif_t' hd1, Hom2.add_f01]
      exact Prod.ext (add_zero 0).symm rfl
    · by_cases hdm1 : d = -1
      · rw [dif_f' hd0, dif_f' hd1, dif_t' hdm1, dif_f' hd0, dif_f' hd1, dif_t' hdm1,
          dif_f' hd0, dif_f' hd1, dif_t' hdm1, Hom2.add_f10]
        exact Prod.ext rfl (add_zero 0).symm
      · rw [dif_f' hd0, dif_f' hd1, dif_f' hdm1, dif_f' hd0, dif_f' hd1, dif_f' hdm1,
          dif_f' hd0, dif_f' hd1, dif_f' hdm1, add_zero]

lemma Hom2.toLM_zero {a0 a1 b0 b1 : ℕ} {d : ℤ} :
    Hom2.toLM (0 : Hom2 R a0 a1 b0 b1 d) = 0 := by
  apply LinearMap.ext; intro x
  dsimp only [Hom2.toLM, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply]
  by_cases hd0 : d = 0
  · rw [dif_t' hd0, Hom2.zero_f00, Hom2.zero_f11]; rfl
  · by_cases hd1 : d = 1
    · rw [dif_f' hd0, dif_t' hd1, Hom2.zero_f01]; rfl
    · by_cases hdm1 : d = -1
      · rw [dif_f' hd0, dif_f' hd1, dif_t' hdm1, Hom2.zero_f10]; rfl
      · rw [dif_f' hd0, dif_f' hd1, dif_f' hdm1]

lemma Hom2.toLM_smul {a0 a1 b0 b1 : ℕ} {d : ℤ} (c : R) (f : Hom2 R a0 a1 b0 b1 d) :
    Hom2.toLM (c • f) = c • Hom2.toLM f := by
  apply LinearMap.ext; intro x
  dsimp only [Hom2.toLM, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply]
  by_cases hd0 : d = 0
  · rw [dif_t' hd0, dif_t' hd0, Hom2.smul_f00, Hom2.smul_f11]; rfl
  · by_cases hd1 : d = 1
    · rw [dif_f' hd0, dif_t' hd1, dif_f' hd0, dif_t' hd1, Hom2.smul_f01]
      exact Prod.ext (smul_zero c).symm rfl
    · by_cases hdm1 : d = -1
      · rw [dif_f' hd0, dif_f' hd1, dif_t' hdm1, dif_f' hd0, dif_f' hd1, dif_t' hdm1, Hom2.smul_f10]
        exact Prod.ext rfl (smul_zero c).symm
      · rw [dif_f' hd0, dif_f' hd1, dif_f' hdm1, dif_f' hd0, dif_f' hd1, dif_f' hdm1, smul_zero]

/-- Extract a `Hom2` tuple from an arbitrary linear map on `(Fin a0 → R) × (Fin a1 → R)`. -/
def Hom2.ofLM {a0 a1 b0 b1 : ℕ} (d : ℤ)
    (φ : ((Fin a0 → R) × (Fin a1 → R)) →ₗ[R] ((Fin b0 → R) × (Fin b1 → R))) :
    Hom2 R a0 a1 b0 b1 d where
  f00 _ :=
    { toFun := fun v ↦ (φ (v, 0)).1
      map_add' := fun u v ↦ by
        have : (u + v, (0 : Fin a1 → R)) = (u, 0) + (v, 0) := Prod.ext rfl (add_zero 0).symm
        rw [this, map_add]; rfl
      map_smul' := fun r v ↦ by
        have : (r • v, (0 : Fin a1 → R)) = r • (v, 0) := Prod.ext rfl (smul_zero r).symm
        rw [this, map_smul]; rfl }
  f11 _ :=
    { toFun := fun v ↦ (φ (0, v)).2
      map_add' := fun u v ↦ by
        have : ((0 : Fin a0 → R), u + v) = (0, u) + (0, v) := Prod.ext (add_zero 0).symm rfl
        rw [this, map_add]; rfl
      map_smul' := fun r v ↦ by
        have : ((0 : Fin a0 → R), r • v) = r • (0, v) := Prod.ext (smul_zero r).symm rfl
        rw [this, map_smul]; rfl }
  f01 _ :=
    { toFun := fun v ↦ (φ (v, 0)).2
      map_add' := fun u v ↦ by
        have : (u + v, (0 : Fin a1 → R)) = (u, 0) + (v, 0) := Prod.ext rfl (add_zero 0).symm
        rw [this, map_add]; rfl
      map_smul' := fun r v ↦ by
        have : (r • v, (0 : Fin a1 → R)) = r • (v, 0) := Prod.ext rfl (smul_zero r).symm
        rw [this, map_smul]; rfl }
  f10 _ :=
    { toFun := fun v ↦ (φ (0, v)).1
      map_add' := fun u v ↦ by
        have : ((0 : Fin a0 → R), u + v) = (0, u) + (0, v) := Prod.ext (add_zero 0).symm rfl
        rw [this, map_add]; rfl
      map_smul' := fun r v ↦ by
        have : ((0 : Fin a0 → R), r • v) = r • (0, v) := Prod.ext (smul_zero r).symm rfl
        rw [this, map_smul]; rfl }

lemma Hom2.ofLM_zero {a0 a1 b0 b1 : ℕ} (d : ℤ) :
    Hom2.ofLM (R := R) (a0 := a0) (a1 := a1) (b0 := b0) (b1 := b1) d 0 = 0 := by
  apply Hom2.ext
  · rw [Hom2.zero_f00]; funext _; apply LinearMap.ext; intro _; rfl
  · rw [Hom2.zero_f11]; funext _; apply LinearMap.ext; intro _; rfl
  · rw [Hom2.zero_f01]; funext _; apply LinearMap.ext; intro _; rfl
  · rw [Hom2.zero_f10]; funext _; apply LinearMap.ext; intro _; rfl

lemma Hom2.ofLM_toLM {a0 a1 b0 b1 : ℕ} {d : ℤ} (f : Hom2 R a0 a1 b0 b1 d) :
    Hom2.ofLM d f.toLM = f := by
  apply Hom2.ext
  · funext h; apply LinearMap.ext; intro v
    change (f.toLM (v, 0)).1 = f.f00 h v
    dsimp only [Hom2.toLM, LinearMap.coe_mk, AddHom.coe_mk]; rw [dif_t' h.down]
  · funext h; apply LinearMap.ext; intro v
    change (f.toLM (0, v)).2 = f.f11 h v
    dsimp only [Hom2.toLM, LinearMap.coe_mk, AddHom.coe_mk]; rw [dif_t' h.down]
  · funext h; apply LinearMap.ext; intro v
    change (f.toLM (v, 0)).2 = f.f01 h v
    dsimp only [Hom2.toLM, LinearMap.coe_mk, AddHom.coe_mk]
    rw [dif_f' (by have := h.down; omega), dif_t' h.down]
  · funext h; apply LinearMap.ext; intro v
    change (f.toLM (0, v)).1 = f.f10 h v
    dsimp only [Hom2.toLM, LinearMap.coe_mk, AddHom.coe_mk]
    rw [dif_f' (by have := h.down; omega), dif_f' (by have := h.down; omega), dif_t' h.down]

lemma Hom2.toLM_ofLM {a0 a1 b0 b1 : ℕ} (d : ℤ)
    (φ : ((Fin a0 → R) × (Fin a1 → R)) →ₗ[R] ((Fin b0 → R) × (Fin b1 → R)))
    (hdeg0 : ∀ v, (d ≠ 0 → (φ (v, 0)).1 = 0) ∧ (d ≠ 1 → (φ (v, 0)).2 = 0))
    (hdeg1 : ∀ v, (d ≠ -1 → (φ (0, v)).1 = 0) ∧ (d ≠ 0 → (φ (0, v)).2 = 0)) :
    (Hom2.ofLM d φ).toLM = φ := by
  apply LinearMap.ext; rintro ⟨x0, x1⟩
  have hsplit : φ (x0, x1) = φ (x0, 0) + φ (0, x1) := by
    rw [← map_add]; congr 1; exact Prod.ext (add_zero _).symm (zero_add _).symm
  rw [hsplit]
  dsimp only [Hom2.toLM, Hom2.ofLM, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hd0 : d = 0
  · rw [dif_t' hd0]
    exact Prod.ext
      (by change (φ (x0, 0)).1 = (φ (x0, 0)).1 + (φ (0, x1)).1; rw [(hdeg1 x1).1 (by omega), add_zero])
      (by change (φ (0, x1)).2 = (φ (x0, 0)).2 + (φ (0, x1)).2; rw [(hdeg0 x0).2 (by omega), zero_add])
  · rw [dif_f' hd0]
    by_cases hd1 : d = 1
    · rw [dif_t' hd1]
      exact Prod.ext
        (by change 0 = (φ (x0, 0)).1 + (φ (0, x1)).1
            rw [(hdeg0 x0).1 hd0, (hdeg1 x1).1 (by omega), add_zero])
        (by change (φ (x0, 0)).2 = (φ (x0, 0)).2 + (φ (0, x1)).2
            rw [(hdeg1 x1).2 hd0, add_zero])
    · rw [dif_f' hd1]
      by_cases hdm1 : d = -1
      · rw [dif_t' hdm1]
        exact Prod.ext
          (by change (φ (0, x1)).1 = (φ (x0, 0)).1 + (φ (0, x1)).1
              rw [(hdeg0 x0).1 hd0, zero_add])
          (by change 0 = (φ (x0, 0)).2 + (φ (0, x1)).2
              rw [(hdeg0 x0).2 hd1, (hdeg1 x1).2 hd0, add_zero])
      · rw [dif_f' hdm1]
        exact Prod.ext
          (by change 0 = (φ (x0, 0)).1 + (φ (0, x1)).1
              rw [(hdeg0 x0).1 hd0, (hdeg1 x1).1 hdm1, add_zero])
          (by change 0 = (φ (x0, 0)).2 + (φ (0, x1)).2
              rw [(hdeg0 x0).2 hd1, (hdeg1 x1).2 hd0, add_zero])

end Hom2Def

/-! ## Section 2: `p1VarComplex` and coordinate isomorphism -/

section VarComplex

variable (R : Type) [CommRing R]

/-- The 98 non-pin arrow labels of `A₀`. -/
abbrev P1Label0 : Type := { l : P1Label // l.isPin = false }

/-- Shorthand for `P1Var false (graphRaw R i) (graphRaw R j) s`. -/
abbrev P1Var0 (i j : ℕ) (s : ℤ) : Type :=
  P1Var false (graphRaw R i) (graphRaw R j) (graphRaw_closed R false i)
    (graphRaw_closed R false j) s

/-- Embed a single vertex vector `v` at vertex `w` into `D.Carrier`. -/
def singleV (D : P1ZeroDiffRaw R) (w : Fin 8) :
    ((Fin (D.dim0 w) → R) × (Fin (D.dim1 w) → R)) →ₗ[R] D.Carrier where
  toFun v u := if h : u = w then h ▸ v else 0
  map_add' x y := by
    funext u; by_cases h : u = w
    · subst h; simp
    · simp [h]
  map_smul' c x := by
    funext u; by_cases h : u = w
    · subst h; simp
    · simp [h]

lemma singleV_apply_self (D : P1ZeroDiffRaw R) (w : Fin 8) (v) :
    singleV R D w v w = v := by simp [singleV]

lemma singleV_apply_ne (D : P1ZeroDiffRaw R) {w u : Fin 8} (h : u ≠ w) (v) :
    singleV R D w v u = 0 := by simp [singleV, h]

lemma projV_singleV_self (D : P1ZeroDiffRaw R) (w : Fin 8) (v) :
    D.projV w (singleV R D w v) = singleV R D w v := by
  funext u
  by_cases h : u = w
  · subst h; rw [D.projV_apply_self]
  · rw [D.projV_apply_ne h, singleV_apply_ne R D h]

lemma projV_eq_singleV (D : P1ZeroDiffRaw R) (w : Fin 8) (x : D.Carrier) :
    D.projV w x = singleV R D w (x w) := by
  funext u
  by_cases h : u = w
  · subst h; rw [D.projV_apply_self, singleV_apply_self]
  · rw [D.projV_apply_ne h, singleV_apply_ne R D h]

lemma singleV_deg0_mem (D : P1ZeroDiffRaw R) (w : Fin 8) (v : Fin (D.dim0 w) → R) :
    singleV R D w (v, 0) ∈ D.degSub 0 := by
  intro u
  by_cases h : u = w
  · subst h; rw [singleV_apply_self]
  · rw [singleV_apply_ne R D h]; rfl

lemma singleV_deg1_mem (D : P1ZeroDiffRaw R) (w : Fin 8) (v : Fin (D.dim1 w) → R) :
    singleV R D w (0, v) ∈ D.degSub 1 := by
  intro u
  by_cases h : u = w
  · subst h; rw [singleV_apply_self]
  · rw [singleV_apply_ne R D h]; rfl

/-- Evaluate a `P1ZeroDiffRaw` carrier at vertex `w`. -/
def evalV (D : P1ZeroDiffRaw R) (w : Fin 8) :
    D.Carrier →ₗ[R] ((Fin (D.dim0 w) → R) × (Fin (D.dim1 w) → R)) where
  toFun x := x w
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Package `P1Var false (graphRaw R i) (graphRaw R j)` as a `GradedComplex R`. -/
def p1VarComplex (i j : ℕ) : GradedComplex R where
  X s := P1Var0 R i j s
  add _ := inferInstance
  mod _ := inferInstance
  d s :=
    { toFun := p1VarD
      map_add' := p1VarD_add
      map_smul' := fun c f ↦ by
        apply Subtype.ext; apply LinearMap.ext; intro z
        let : Quiver.{0} (Fin 8) := p1DiagQuiver false
        let : ∀ u v : Fin 8, DecidableEq (u ⟶ v) :=
          fun u v ↦ inferInstanceAs (DecidableEq (P1DiagHom false u v))
        change (DifferentialGradedModule.homogeneousMapDifferential (p1Data R false).algebra
            (c • f)).val z =
          c • (DifferentialGradedModule.homogeneousMapDifferential (p1Data R false).algebra f).val z
        rw [DifferentialGradedModule.homogeneousMapDifferential_val,
          DifferentialGradedModule.homogeneousMapDifferential_val]
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply]
        have hsm : ∀ w, (c • f).val w = c • f.val w := fun _ ↦ rfl
        rw [hsm, hsm, map_smul, smul_comm, ← smul_sub] }
  d_comp _ f := p1VarD_comp_p1VarD f

/-- Vertex-`w` coordinate space at degree `s`. -/
abbrev VHom (i j : ℕ) (w : Fin 8) (s : ℤ) : Type :=
  Hom2 R (graphDim0 i w) (graphDim1 i w) (graphDim0 j w) (graphDim1 j w) s

/-- Arrow-`l` coordinate space at degree `s`. -/
abbrev AHom (i j : ℕ) (l : P1Label0) (s : ℤ) : Type :=
  Hom2 R (graphDim0 i l.1.tgt) (graphDim1 i l.1.tgt)
    (graphDim0 j l.1.src) (graphDim1 j l.1.src) (l.1.deg + (s - 1))

/-- Full coordinate tuple at degree `s`: all 8 vertices and all 98 non-pin arrows. -/
abbrev FullCoord (i j : ℕ) (s : ℤ) : Type :=
  (∀ w : Fin 8, VHom R i j w s) × (∀ l : P1Label0, AHom R i j l s)

/-- Extract the coordinate tuple of a `P1Var0` element. -/
def p1VarToCoord (i j : ℕ) (s : ℤ) :
    P1Var0 R i j s →ₗ[R] FullCoord R i j s where
  toFun f :=
    (fun w ↦ Hom2.ofLM s ((evalV R (graphRaw R j) w).comp ((p1VVal f).comp (singleV R (graphRaw R i) w))),
     fun l ↦ Hom2.ofLM (l.1.deg + (s - 1))
       ((evalV R (graphRaw R j) l.1.src).comp
         ((p1AVal f (pA R (withPin := false) l.1 l.2)).comp (singleV R (graphRaw R i) l.1.tgt))))
  map_add' f g := by
    refine Prod.ext (funext fun w ↦ Hom2.ext ?_ ?_ ?_ ?_) (funext fun l ↦ Hom2.ext ?_ ?_ ?_ ?_)
    · funext _; apply LinearMap.ext; intro v
      simp only [Prod.fst_add, Pi.add_apply, Hom2.add_f00, LinearMap.add_apply]
      change (p1VVal (f + g) (singleV R (graphRaw R i) w (v, 0)) w).1 =
        (p1VVal f (singleV R (graphRaw R i) w (v, 0)) w).1 + (p1VVal g (singleV R (graphRaw R i) w (v, 0)) w).1
      rw [p1VVal_add]; rfl
    · funext _; apply LinearMap.ext; intro v
      simp only [Prod.fst_add, Pi.add_apply, Hom2.add_f11, LinearMap.add_apply]
      change (p1VVal (f + g) (singleV R (graphRaw R i) w (0, v)) w).2 =
        (p1VVal f (singleV R (graphRaw R i) w (0, v)) w).2 + (p1VVal g (singleV R (graphRaw R i) w (0, v)) w).2
      rw [p1VVal_add]; rfl
    · funext _; apply LinearMap.ext; intro v
      simp only [Prod.fst_add, Pi.add_apply, Hom2.add_f01, LinearMap.add_apply]
      change (p1VVal (f + g) (singleV R (graphRaw R i) w (v, 0)) w).2 =
        (p1VVal f (singleV R (graphRaw R i) w (v, 0)) w).2 + (p1VVal g (singleV R (graphRaw R i) w (v, 0)) w).2
      rw [p1VVal_add]; rfl
    · funext _; apply LinearMap.ext; intro v
      simp only [Prod.fst_add, Pi.add_apply, Hom2.add_f10, LinearMap.add_apply]
      change (p1VVal (f + g) (singleV R (graphRaw R i) w (0, v)) w).1 =
        (p1VVal f (singleV R (graphRaw R i) w (0, v)) w).1 + (p1VVal g (singleV R (graphRaw R i) w (0, v)) w).1
      rw [p1VVal_add]; rfl
    · funext _; apply LinearMap.ext; intro v
      simp only [Prod.snd_add, Pi.add_apply, Hom2.add_f00, LinearMap.add_apply]
      change (p1AVal (f + g) (pA R (withPin := false) l.1 l.2) (singleV R (graphRaw R i) l.1.tgt (v, 0)) l.1.src).1 =
        (p1AVal f (pA R (withPin := false) l.1 l.2) (singleV R (graphRaw R i) l.1.tgt (v, 0)) l.1.src).1 +
        (p1AVal g (pA R (withPin := false) l.1 l.2) (singleV R (graphRaw R i) l.1.tgt (v, 0)) l.1.src).1
      rw [p1AVal_add_map]; rfl
    · funext _; apply LinearMap.ext; intro v
      simp only [Prod.snd_add, Pi.add_apply, Hom2.add_f11, LinearMap.add_apply]
      change (p1AVal (f + g) (pA R (withPin := false) l.1 l.2) (singleV R (graphRaw R i) l.1.tgt (0, v)) l.1.src).2 =
        (p1AVal f (pA R (withPin := false) l.1 l.2) (singleV R (graphRaw R i) l.1.tgt (0, v)) l.1.src).2 +
        (p1AVal g (pA R (withPin := false) l.1 l.2) (singleV R (graphRaw R i) l.1.tgt (0, v)) l.1.src).2
      rw [p1AVal_add_map]; rfl
    · funext _; apply LinearMap.ext; intro v
      simp only [Prod.snd_add, Pi.add_apply, Hom2.add_f01, LinearMap.add_apply]
      change (p1AVal (f + g) (pA R (withPin := false) l.1 l.2) (singleV R (graphRaw R i) l.1.tgt (v, 0)) l.1.src).2 =
        (p1AVal f (pA R (withPin := false) l.1 l.2) (singleV R (graphRaw R i) l.1.tgt (v, 0)) l.1.src).2 +
        (p1AVal g (pA R (withPin := false) l.1 l.2) (singleV R (graphRaw R i) l.1.tgt (v, 0)) l.1.src).2
      rw [p1AVal_add_map]; rfl
    · funext _; apply LinearMap.ext; intro v
      simp only [Prod.snd_add, Pi.add_apply, Hom2.add_f10, LinearMap.add_apply]
      change (p1AVal (f + g) (pA R (withPin := false) l.1 l.2) (singleV R (graphRaw R i) l.1.tgt (0, v)) l.1.src).1 =
        (p1AVal f (pA R (withPin := false) l.1 l.2) (singleV R (graphRaw R i) l.1.tgt (0, v)) l.1.src).1 +
        (p1AVal g (pA R (withPin := false) l.1 l.2) (singleV R (graphRaw R i) l.1.tgt (0, v)) l.1.src).1
      rw [p1AVal_add_map]; rfl
  map_smul' c f := by
    refine Prod.ext (funext fun w ↦ Hom2.ext ?_ ?_ ?_ ?_) (funext fun l ↦ Hom2.ext ?_ ?_ ?_ ?_)
    · funext _; apply LinearMap.ext; intro v
      simp only [RingHom.id_apply, Prod.smul_fst, Pi.smul_apply]
      rw [Hom2.smul_f00]
      exact congrArg (fun z : (graphRaw R j).Carrier ↦ (z w).1)
        (p1VVal_smul c f (singleV R (graphRaw R i) w (v, 0)))
    · funext _; apply LinearMap.ext; intro v
      simp only [RingHom.id_apply, Prod.smul_fst, Pi.smul_apply]
      rw [Hom2.smul_f11]
      exact congrArg (fun z : (graphRaw R j).Carrier ↦ (z w).2)
        (p1VVal_smul c f (singleV R (graphRaw R i) w (0, v)))
    · funext _; apply LinearMap.ext; intro v
      simp only [RingHom.id_apply, Prod.smul_fst, Pi.smul_apply]
      rw [Hom2.smul_f01]
      exact congrArg (fun z : (graphRaw R j).Carrier ↦ (z w).2)
        (p1VVal_smul c f (singleV R (graphRaw R i) w (v, 0)))
    · funext _; apply LinearMap.ext; intro v
      simp only [RingHom.id_apply, Prod.smul_fst, Pi.smul_apply]
      rw [Hom2.smul_f10]
      exact congrArg (fun z : (graphRaw R j).Carrier ↦ (z w).1)
        (p1VVal_smul c f (singleV R (graphRaw R i) w (0, v)))
    · funext _; apply LinearMap.ext; intro v
      simp only [RingHom.id_apply, Prod.smul_snd, Pi.smul_apply]
      rw [Hom2.smul_f00]
      exact congrArg (fun z : (graphRaw R j).Carrier ↦ (z l.1.src).1)
        (p1AVal_smul_map c f (pA R (withPin := false) l.1 l.2)
          (singleV R (graphRaw R i) l.1.tgt (v, 0)))
    · funext _; apply LinearMap.ext; intro v
      simp only [RingHom.id_apply, Prod.smul_snd, Pi.smul_apply]
      rw [Hom2.smul_f11]
      exact congrArg (fun z : (graphRaw R j).Carrier ↦ (z l.1.src).2)
        (p1AVal_smul_map c f (pA R (withPin := false) l.1 l.2)
          (singleV R (graphRaw R i) l.1.tgt (0, v)))
    · funext _; apply LinearMap.ext; intro v
      simp only [RingHom.id_apply, Prod.smul_snd, Pi.smul_apply]
      rw [Hom2.smul_f01]
      exact congrArg (fun z : (graphRaw R j).Carrier ↦ (z l.1.src).2)
        (p1AVal_smul_map c f (pA R (withPin := false) l.1 l.2)
          (singleV R (graphRaw R i) l.1.tgt (v, 0)))
    · funext _; apply LinearMap.ext; intro v
      simp only [RingHom.id_apply, Prod.smul_snd, Pi.smul_apply]
      rw [Hom2.smul_f10]
      exact congrArg (fun z : (graphRaw R j).Carrier ↦ (z l.1.src).1)
        (p1AVal_smul_map c f (pA R (withPin := false) l.1 l.2)
          (singleV R (graphRaw R i) l.1.tgt (0, v)))

/-- Build a `P1Var0` element from its coordinate tuple. -/
def coordToP1Var (i j : ℕ) (s : ℤ) (c : FullCoord R i j s) : P1Var0 R i j s :=
  let fV : (graphRaw R i).Carrier →ₗ[R] (graphRaw R j).Carrier :=
    { toFun := fun x w ↦ (c.1 w).toLM (x w)
      map_add' := fun x y ↦ funext fun w ↦ map_add (c.1 w).toLM (x w) (y w)
      map_smul' := fun r x ↦ funext fun w ↦ map_smul (c.1 w).toLM r (x w) }
  let fA : (Σ u v : Fin 8, P1DiagHom false u v) →
      (graphRaw R i).Carrier →ₗ[R] (graphRaw R j).Carrier :=
    fun b ↦
      let hl0 : b.2.2.1.isPin = false := Or.resolve_left b.2.2.2.1 (by decide)
      (singleV R (graphRaw R j) b.2.2.1.src).comp
        ((c.2 ⟨b.2.2.1, hl0⟩).toLM.comp (evalV R (graphRaw R i) b.2.2.1.tgt))
  mkP1Var (graphRaw R i) (graphRaw R j) (graphRaw_closed R false i) (graphRaw_closed R false j) s
    fV fA
    (fun m x hx ↦ by
      by_cases hm0 : m = 0
      · subst hm0
        have hx1 : ∀ w, (x w).2 = 0 := hx
        by_cases hs0 : s = 0
        · subst hs0
          intro w
          change ((c.1 w).toLM (x w)).2 = 0
          dsimp only [Hom2.toLM, LinearMap.coe_mk, AddHom.coe_mk]
          rw [dif_t' rfl, hx1 w, map_zero]
        · by_cases hs1 : s = 1
          · subst hs1
            intro w
            change ((c.1 w).toLM (x w)).1 = 0
            dsimp only [Hom2.toLM, LinearMap.coe_mk, AddHom.coe_mk]
            rw [dif_f' (by omega), dif_t' rfl]
          · rw [(graphRaw R j).degSub_eq_bot (by omega) (by omega)]
            funext w
            change (c.1 w).toLM (x w) = 0
            dsimp only [Hom2.toLM, LinearMap.coe_mk, AddHom.coe_mk]
            by_cases hsm1 : s = -1
            · rw [dif_f' hs0, dif_f' hs1, dif_t' hsm1, hx1 w, map_zero]; rfl
            · rw [dif_f' hs0, dif_f' hs1, dif_f' hsm1]
      · by_cases hm1 : m = 1
        · subst hm1
          have hx0 : ∀ w, (x w).1 = 0 := by
            have hx' : x ∈ (graphRaw R i).degSub 1 := hx
            simp only [P1ZeroDiffRaw.degSub, one_ne_zero, ↓reduceIte, Submodule.mem_mk,
              AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq] at hx'
            exact hx'
          by_cases hsm1 : s = -1
          · subst hsm1
            rw [show (1 : ℤ) + (-1) = 0 by omega]
            intro w
            change ((c.1 w).toLM (x w)).2 = 0
            dsimp only [Hom2.toLM, LinearMap.coe_mk, AddHom.coe_mk]
            rw [dif_f' (by omega), dif_f' (by omega), dif_t' rfl]
          · by_cases hs0 : s = 0
            · subst hs0
              rw [show (1 : ℤ) + 0 = 1 by omega]
              intro w
              change ((c.1 w).toLM (x w)).1 = 0
              dsimp only [Hom2.toLM, LinearMap.coe_mk, AddHom.coe_mk]
              rw [dif_t' rfl, hx0 w, map_zero]
            · rw [(graphRaw R j).degSub_eq_bot (by omega) (by omega)]
              funext w
              change (c.1 w).toLM (x w) = 0
              dsimp only [Hom2.toLM, LinearMap.coe_mk, AddHom.coe_mk]
              by_cases hs1 : s = 1
              · rw [dif_f' hs0, dif_t' hs1, hx0 w, map_zero]; rfl
              · rw [dif_f' hs0, dif_f' hs1, dif_f' hsm1]
        · have hxbot : x = 0 := by rw [(graphRaw R i).degSub_eq_bot hm0 hm1] at hx; exact hx
          subst hxbot; rw [map_zero]; exact zero_mem _)
    (fun b m x hx ↦ by
      rcases b with ⟨u, v, l, hpin, hsrc, htgt⟩
      have hl0 : l.isPin = false := Or.resolve_left hpin (by decide)
      subst hsrc; subst htgt
      dsimp only [fA, LinearMap.comp_apply, evalV, LinearMap.coe_mk, AddHom.coe_mk]
      set d : ℤ := l.deg + (s - 1) with hd_def
      by_cases hm0 : m = 0
      · subst hm0
        have hx1 : (x l.tgt).2 = 0 := hx l.tgt
        by_cases hd0 : d = 0
        · rw [show (0 : ℤ) + (l.deg + (s - 1)) = 0 by omega]
          intro w
          by_cases hw : w = l.src
          · subst hw
            rw [singleV_apply_self]
            dsimp only [Hom2.toLM, LinearMap.coe_mk, AddHom.coe_mk]
            rw [dif_t' hd0, hx1, map_zero]
          · rw [singleV_apply_ne R _ hw]; rfl
        · by_cases hd1 : d = 1
          · rw [show (0 : ℤ) + (l.deg + (s - 1)) = 1 by omega]
            intro w
            by_cases hw : w = l.src
            · subst hw
              rw [singleV_apply_self]
              dsimp only [Hom2.toLM, LinearMap.coe_mk, AddHom.coe_mk]
              rw [dif_f' hd0, dif_t' hd1]
            · rw [singleV_apply_ne R _ hw]; rfl
          · rw [(graphRaw R j).degSub_eq_bot (by omega) (by omega)]
            have hz : (c.2 ⟨l, hl0⟩).toLM (x l.tgt) = 0 := by
              dsimp only [Hom2.toLM, LinearMap.coe_mk, AddHom.coe_mk]
              by_cases hdm1 : d = -1
              · rw [dif_f' hd0, dif_f' hd1, dif_t' hdm1, hx1, map_zero]; rfl
              · rw [dif_f' hd0, dif_f' hd1, dif_f' hdm1]
            rw [hz, map_zero]; rfl
      · by_cases hm1 : m = 1
        · subst hm1
          have hx0 : (x l.tgt).1 = 0 := by
            have hx' : x ∈ (graphRaw R i).degSub 1 := hx
            simp only [P1ZeroDiffRaw.degSub, one_ne_zero, ↓reduceIte, Submodule.mem_mk,
              AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq] at hx'
            exact hx' l.tgt
          by_cases hdm1 : d = -1
          · rw [show (1 : ℤ) + (l.deg + (s - 1)) = 0 by omega]
            intro w
            by_cases hw : w = l.src
            · subst hw
              rw [singleV_apply_self]
              dsimp only [Hom2.toLM, LinearMap.coe_mk, AddHom.coe_mk]
              rw [dif_f' (by omega), dif_f' (by omega), dif_t' hdm1]
            · rw [singleV_apply_ne R _ hw]; rfl
          · by_cases hd0 : d = 0
            · rw [show (1 : ℤ) + (l.deg + (s - 1)) = 1 by omega]
              intro w
              by_cases hw : w = l.src
              · subst hw
                rw [singleV_apply_self]
                dsimp only [Hom2.toLM, LinearMap.coe_mk, AddHom.coe_mk]
                rw [dif_t' hd0, hx0, map_zero]
              · rw [singleV_apply_ne R _ hw]; rfl
            · rw [(graphRaw R j).degSub_eq_bot (by omega) (by omega)]
              have hz : (c.2 ⟨l, hl0⟩).toLM (x l.tgt) = 0 := by
                dsimp only [Hom2.toLM, LinearMap.coe_mk, AddHom.coe_mk]
                by_cases hd1 : d = 1
                · rw [dif_f' hd0, dif_t' hd1, hx0, map_zero]; rfl
                · rw [dif_f' hd0, dif_f' hd1, dif_f' hdm1]
              rw [hz, map_zero]; rfl
        · have hxbot : x = 0 := by rw [(graphRaw R i).degSub_eq_bot hm0 hm1] at hx; exact hx
          subst hxbot
          change singleV R (graphRaw R j) l.src ((c.2 ⟨l, hl0⟩).toLM 0) ∈ _
          rw [map_zero, map_zero]; exact zero_mem _)

lemma p1VVal_coordToP1Var (i j : ℕ) (s : ℤ) (c : FullCoord R i j s) (x : (graphRaw R i).Carrier)
    (w : Fin 8) :
    p1VVal (coordToP1Var R i j s c) x w = (c.1 w).toLM (x w) := by
  have hcomm : ∀ (u : Fin 8) (y : (graphRaw R i).Carrier),
      (fun v ↦ (c.1 v).toLM ((graphRaw R i).projV u y v)) =
      (graphRaw R j).projV u (fun v ↦ (c.1 v).toLM (y v)) := fun u y ↦ by
    funext v
    by_cases hv : v = u
    · subst hv; rw [(graphRaw R i).projV_apply_self, (graphRaw R j).projV_apply_self]
    · rw [(graphRaw R i).projV_apply_ne hv, (graphRaw R j).projV_apply_ne hv, map_zero]
  exact congrFun (p1VVal_mkP1Var (graphRaw R i) (graphRaw R j) (graphRaw_closed R false i)
    (graphRaw_closed R false j) s _ _ _ _ hcomm x) w

lemma p1AVal_coordToP1Var (i j : ℕ) (s : ℤ) (c : FullCoord R i j s) (l : P1Label)
    (hl0 : l.isPin = false) (x : (graphRaw R i).Carrier) :
    p1AVal (coordToP1Var R i j s c) (pA R (withPin := false) l hl0) x =
      singleV R (graphRaw R j) l.src ((c.2 ⟨l, hl0⟩).toLM (x l.tgt)) := by
  dsimp only [coordToP1Var, pA]
  rw [p1AVal_mkP1Var (graphRaw R i) (graphRaw R j) (graphRaw_closed R false i)
    (graphRaw_closed R false j) s _ _ _ _ (mkA (withPin := false) l hl0) x]
  change (graphRaw R j).projV l.src
    (singleV R (graphRaw R j) l.src ((c.2 ⟨l, hl0⟩).toLM ((graphRaw R i).projV l.tgt x l.tgt))) = _
  rw [(graphRaw R i).projV_apply_self, projV_singleV_self]

/-- Degreewise linear equivalence between `P1Var0 R i j s` and explicit `Hom2` coordinates
on all 8 vertices and 98 non-pin labels. -/
def p1VarCoordEquiv (i j : ℕ) (s : ℤ) :
    P1Var0 R i j s ≃ₗ[R] FullCoord R i j s :=
  LinearEquiv.ofLinearMap (p1VarToCoord R i j s)
    { toFun := coordToP1Var R i j s
      map_add' := fun c₁ c₂ ↦ by
        apply p1Var_ext
        · apply LinearMap.ext; intro x; funext w
          rw [p1VVal_add, p1VVal_coordToP1Var]
          change ((c₁.1 w + c₂.1 w).toLM (x w)) =
            p1VVal (coordToP1Var R i j s c₁) x w + p1VVal (coordToP1Var R i j s c₂) x w
          rw [p1VVal_coordToP1Var, p1VVal_coordToP1Var, Hom2.toLM_add]; rfl
        · intro u v e
          rcases e with ⟨l, hpin, hsrc, htgt⟩
          have hl0 : l.isPin = false := Or.resolve_left hpin (by decide)
          have hu : u = P1V.of false l.src := hsrc.symm
          have hv : v = P1V.of false l.tgt := htgt.symm
          subst hu; subst hv
          have he : (⟨l, hpin, hsrc, htgt⟩ : P1V.of false l.src ⟶ P1V.of false l.tgt) =
              mkA (withPin := false) l hl0 := Subtype.ext rfl
          rw [he]
          apply LinearMap.ext; intro x
          rw [p1AVal_add_map]
          change p1AVal (coordToP1Var R i j s (c₁ + c₂)) (pA R (withPin := false) l hl0) x =
            p1AVal (coordToP1Var R i j s c₁) (pA R (withPin := false) l hl0) x +
            p1AVal (coordToP1Var R i j s c₂) (pA R (withPin := false) l hl0) x
          rw [p1AVal_coordToP1Var, p1AVal_coordToP1Var, p1AVal_coordToP1Var]
          change singleV R (graphRaw R j) l.src ((c₁.2 ⟨l, hl0⟩ + c₂.2 ⟨l, hl0⟩).toLM (x l.tgt)) = _
          rw [Hom2.toLM_add, LinearMap.add_apply, map_add]
      map_smul' := fun r c ↦ by
        simp only [RingHom.id_apply]
        apply p1Var_ext
        · apply LinearMap.ext; intro x; funext w
          rw [p1VVal_smul, Pi.smul_apply, p1VVal_coordToP1Var, p1VVal_coordToP1Var]
          simp only [Prod.smul_fst, Pi.smul_apply]
          exact LinearMap.congr_fun (Hom2.toLM_smul r (c.1 w)) (x w)
        · intro u v e
          rcases e with ⟨l, hpin, hsrc, htgt⟩
          have hl0 : l.isPin = false := Or.resolve_left hpin (by decide)
          have hu : u = P1V.of false l.src := hsrc.symm
          have hv : v = P1V.of false l.tgt := htgt.symm
          subst hu; subst hv
          have he : (⟨l, hpin, hsrc, htgt⟩ : P1V.of false l.src ⟶ P1V.of false l.tgt) =
              mkA (withPin := false) l hl0 := Subtype.ext rfl
          rw [he]
          apply LinearMap.ext; intro x
          rw [p1AVal_smul_map,
            show ofArrow (mkA (withPin := false) l hl0) = pA R (withPin := false) l hl0 from rfl,
            p1AVal_coordToP1Var, p1AVal_coordToP1Var]
          simp only [Prod.smul_snd, Pi.smul_apply]
          exact (congrArg (singleV R (graphRaw R j) l.src)
            (LinearMap.congr_fun (Hom2.toLM_smul r (c.2 ⟨l, hl0⟩)) (x l.tgt))).trans
            (map_smul (singleV R (graphRaw R j) l.src) r _) }
    (by
      apply LinearMap.ext; intro c
      refine Prod.ext (funext fun w ↦ ?_) (funext fun l ↦ ?_)
      · change Hom2.ofLM s ((evalV R (graphRaw R j) w).comp
            ((p1VVal (coordToP1Var R i j s c)).comp (singleV R (graphRaw R i) w))) = c.1 w
        have heq : (evalV R (graphRaw R j) w).comp
            ((p1VVal (coordToP1Var R i j s c)).comp (singleV R (graphRaw R i) w)) = (c.1 w).toLM := by
          apply LinearMap.ext; intro v
          change p1VVal (coordToP1Var R i j s c) (singleV R (graphRaw R i) w v) w = _
          rw [p1VVal_coordToP1Var, singleV_apply_self]
        rw [heq, Hom2.ofLM_toLM]
      · change Hom2.ofLM (l.1.deg + (s - 1)) ((evalV R (graphRaw R j) l.1.src).comp
            ((p1AVal (coordToP1Var R i j s c) (pA R (withPin := false) l.1 l.2)).comp
              (singleV R (graphRaw R i) l.1.tgt))) = c.2 l
        have heq : (evalV R (graphRaw R j) l.1.src).comp
            ((p1AVal (coordToP1Var R i j s c) (pA R (withPin := false) l.1 l.2)).comp
              (singleV R (graphRaw R i) l.1.tgt)) = (c.2 l).toLM := by
          apply LinearMap.ext; intro v
          change p1AVal (coordToP1Var R i j s c) (pA R (withPin := false) l.1 l.2)
            (singleV R (graphRaw R i) l.1.tgt v) l.1.src = _
          rw [p1AVal_coordToP1Var, singleV_apply_self, singleV_apply_self]
        rw [heq, Hom2.ofLM_toLM])
    (by
      apply LinearMap.ext; intro f
      apply p1Var_ext
      · apply LinearMap.ext; intro x; funext w
        change p1VVal (coordToP1Var R i j s (p1VarToCoord R i j s f)) x w = p1VVal f x w
        rw [p1VVal_coordToP1Var]
        have hlm : ((p1VarToCoord R i j s f).1 w).toLM =
            (evalV R (graphRaw R j) w).comp ((p1VVal f).comp (singleV R (graphRaw R i) w)) := by
          refine Hom2.toLM_ofLM s _ (fun v ↦ ?_) (fun v ↦ ?_)
          · have hmem : p1VVal f (singleV R (graphRaw R i) w (v, 0)) ∈ (graphRaw R j).degSub (0 + s) := by
              let : Quiver.{0} (Fin 8) := p1DiagQuiver false
              let : ∀ u v : Fin 8, DecidableEq (u ⟶ v) :=
                fun u v ↦ inferInstanceAs (DecidableEq (P1DiagHom false u v))
              exact vVal_hasDeg (p1Data R false).toQuiverDGData
                ((graphRaw R i).toDGMod false (graphRaw_closed R false i))
                ((graphRaw R j).toDGMod false (graphRaw_closed R false j)) f 0 _
                (singleV_deg0_mem R (graphRaw R i) w v)
            rw [zero_add] at hmem
            constructor
            · intro hs0
              by_cases hs1 : s = 1
              · subst hs1
                have h1 : p1VVal f (singleV R (graphRaw R i) w (v, 0)) ∈ (graphRaw R j).degSub 1 := hmem
                simp only [P1ZeroDiffRaw.degSub, one_ne_zero, ↓reduceIte, Submodule.mem_mk,
                  AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq] at h1
                exact h1 w
              · rw [(graphRaw R j).degSub_eq_bot hs0 hs1, Submodule.mem_bot] at hmem
                change (p1VVal f (singleV R (graphRaw R i) w (v, 0)) w).1 = 0
                rw [hmem]; rfl
            · intro hs1
              by_cases hs0 : s = 0
              · subst hs0; exact hmem w
              · rw [(graphRaw R j).degSub_eq_bot hs0 hs1, Submodule.mem_bot] at hmem
                change (p1VVal f (singleV R (graphRaw R i) w (v, 0)) w).2 = 0
                rw [hmem]; rfl
          · have hmem : p1VVal f (singleV R (graphRaw R i) w (0, v)) ∈ (graphRaw R j).degSub (1 + s) := by
              let : Quiver.{0} (Fin 8) := p1DiagQuiver false
              let : ∀ u v : Fin 8, DecidableEq (u ⟶ v) :=
                fun u v ↦ inferInstanceAs (DecidableEq (P1DiagHom false u v))
              exact vVal_hasDeg (p1Data R false).toQuiverDGData
                ((graphRaw R i).toDGMod false (graphRaw_closed R false i))
                ((graphRaw R j).toDGMod false (graphRaw_closed R false j)) f 1 _
                (singleV_deg1_mem R (graphRaw R i) w v)
            constructor
            · intro hsm1
              by_cases hs0 : s = 0
              · subst hs0
                have h1 : p1VVal f (singleV R (graphRaw R i) w (0, v)) ∈ (graphRaw R j).degSub 1 := hmem
                simp only [P1ZeroDiffRaw.degSub, one_ne_zero, ↓reduceIte, Submodule.mem_mk,
                  AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq] at h1
                exact h1 w
              · rw [(graphRaw R j).degSub_eq_bot (by omega) (by omega), Submodule.mem_bot] at hmem
                change (p1VVal f (singleV R (graphRaw R i) w (0, v)) w).1 = 0
                rw [hmem]; rfl
            · intro hs0
              by_cases hsm1 : s = -1
              · subst hsm1
                have h0 : p1VVal f (singleV R (graphRaw R i) w (0, v)) ∈ (graphRaw R j).degSub 0 := hmem
                exact h0 w
              · rw [(graphRaw R j).degSub_eq_bot (by omega) (by omega), Submodule.mem_bot] at hmem
                change (p1VVal f (singleV R (graphRaw R i) w (0, v)) w).2 = 0
                rw [hmem]; rfl
        rw [hlm]
        change p1VVal f (singleV R (graphRaw R i) w (x w)) w = p1VVal f x w
        rw [← projV_eq_singleV, p1VVal_projV, (graphRaw R j).projV_apply_self]
      · intro u v e
        rcases e with ⟨l, hpin, hsrc, htgt⟩
        have hl0 : l.isPin = false := Or.resolve_left hpin (by decide)
        have hu : u = P1V.of false l.src := hsrc.symm
        have hv : v = P1V.of false l.tgt := htgt.symm
        subst hu; subst hv
        have he : (⟨l, hpin, hsrc, htgt⟩ : P1V.of false l.src ⟶ P1V.of false l.tgt) =
            mkA (withPin := false) l hl0 := Subtype.ext rfl
        rw [he]
        apply LinearMap.ext; intro x
        change p1AVal (coordToP1Var R i j s (p1VarToCoord R i j s f))
          (pA R (withPin := false) l hl0) x = p1AVal f (pA R (withPin := false) l hl0) x
        rw [p1AVal_coordToP1Var]
        set d : ℤ := l.deg + (s - 1)
        have hlm : ((p1VarToCoord R i j s f).2 ⟨l, hl0⟩).toLM =
            (evalV R (graphRaw R j) l.src).comp
              ((p1AVal f (pA R (withPin := false) l hl0)).comp (singleV R (graphRaw R i) l.tgt)) := by
          refine Hom2.toLM_ofLM d _ (fun v ↦ ?_) (fun v ↦ ?_)
          · have hmem : p1AVal f (pA R (withPin := false) l hl0)
                (singleV R (graphRaw R i) l.tgt (v, 0)) ∈ (graphRaw R j).degSub (0 + d) := by
              let : Quiver.{0} (Fin 8) := p1DiagQuiver false
              let : ∀ u v : Fin 8, DecidableEq (u ⟶ v) :=
                fun u v ↦ inferInstanceAs (DecidableEq (P1DiagHom false u v))
              exact aVal_ofArrow_hasDeg (p1Data R false).toQuiverDGData
                ((graphRaw R i).toDGMod false (graphRaw_closed R false i))
                ((graphRaw R j).toDGMod false (graphRaw_closed R false j)) f
                (mkA (withPin := false) l hl0) 0 _ (singleV_deg0_mem R (graphRaw R i) l.tgt v)
            rw [zero_add] at hmem
            constructor
            · intro hd0
              by_cases hd1 : d = 1
              · rw [hd1] at hmem
                have h1 : p1AVal f (pA R (withPin := false) l hl0) _ ∈ (graphRaw R j).degSub 1 := hmem
                simp only [P1ZeroDiffRaw.degSub, one_ne_zero, ↓reduceIte, Submodule.mem_mk,
                  AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq] at h1
                exact h1 l.src
              · rw [(graphRaw R j).degSub_eq_bot hd0 hd1, Submodule.mem_bot] at hmem
                change (p1AVal f _ _ l.src).1 = 0
                rw [hmem]; rfl
            · intro hd1
              by_cases hd0 : d = 0
              · rw [hd0] at hmem; exact hmem l.src
              · rw [(graphRaw R j).degSub_eq_bot hd0 hd1, Submodule.mem_bot] at hmem
                change (p1AVal f _ _ l.src).2 = 0
                rw [hmem]; rfl
          · have hmem : p1AVal f (pA R (withPin := false) l hl0)
                (singleV R (graphRaw R i) l.tgt (0, v)) ∈ (graphRaw R j).degSub (1 + d) := by
              let : Quiver.{0} (Fin 8) := p1DiagQuiver false
              let : ∀ u v : Fin 8, DecidableEq (u ⟶ v) :=
                fun u v ↦ inferInstanceAs (DecidableEq (P1DiagHom false u v))
              exact aVal_ofArrow_hasDeg (p1Data R false).toQuiverDGData
                ((graphRaw R i).toDGMod false (graphRaw_closed R false i))
                ((graphRaw R j).toDGMod false (graphRaw_closed R false j)) f
                (mkA (withPin := false) l hl0) 1 _ (singleV_deg1_mem R (graphRaw R i) l.tgt v)
            constructor
            · intro hdm1
              by_cases hd0 : d = 0
              · rw [hd0, add_zero] at hmem
                have h1 : p1AVal f (pA R (withPin := false) l hl0) _ ∈ (graphRaw R j).degSub 1 := hmem
                simp only [P1ZeroDiffRaw.degSub, one_ne_zero, ↓reduceIte, Submodule.mem_mk,
                  AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq] at h1
                exact h1 l.src
              · rw [(graphRaw R j).degSub_eq_bot (by omega) (by omega), Submodule.mem_bot] at hmem
                change (p1AVal f _ _ l.src).1 = 0
                rw [hmem]; rfl
            · intro hd0
              by_cases hdm1 : d = -1
              · rw [show (1 : ℤ) + d = 0 by omega] at hmem
                exact hmem l.src
              · rw [(graphRaw R j).degSub_eq_bot (by omega) (by omega), Submodule.mem_bot] at hmem
                change (p1AVal f _ _ l.src).2 = 0
                rw [hmem]; rfl
        rw [hlm]
        change singleV R (graphRaw R j) l.src
          (p1AVal f (pA R (withPin := false) l hl0) (singleV R (graphRaw R i) l.tgt (x l.tgt)) l.src) = _
        rw [← projV_eq_singleV, ← projV_eq_singleV]
        dsimp only [pA]
        change (graphRaw R j).projV (P1V.of false l.src).toFin
            (p1AVal f (ofArrow (mkA (withPin := false) l hl0))
              ((graphRaw R i).projV (P1V.of false l.tgt).toFin x)) = _
        rw [p1AVal_target f (mkA (withPin := false) l hl0) x,
          p1AVal_source f (mkA (withPin := false) l hl0) x])

/-! ## Section 3: The 4-layer partition (`F`, `N`, `G`, `AB`) -/

/-- Classification of every non-pin label into the 4 filtration layers:
`0 = F` (`ι, rel5, rel6, rel7`), `1 = N` (`ν, rel3`), `2 = G` (graph), `3 = AB` (`M, N, V, Z, rel4`). -/
@[reducible] def labelLayer : P1Label → Fin 4
  | .iota1 | .iota00 | .iota01 | .iotaR0 | .iotaRX | .iotaRY
  | .rel5 _ | .rel5S _ | .rel6 _ | .rel6S _ | .rel7_1 | .rel7_0 | .rel7S _ => 0
  | .abv 2 _ | .abvR 2 _ | .rel3 _ | .rel3S _ => 1
  | .mn _ | .mnR _ _ | .vz _ _ | .vzR _ _ | .rel4 _ | .rel4S _ | .rel4U _ | .rel4W => 3
  | _ => 2

/-- Subtypes for each of the 4 arrow layers. -/
abbrev LabelF : Type := { l : P1Label0 // labelLayer l.1 = 0 }
abbrev LabelN : Type := { l : P1Label0 // labelLayer l.1 = 1 }
abbrev LabelG : Type := { l : P1Label0 // labelLayer l.1 = 2 }
abbrev LabelAB : Type := { l : P1Label0 // labelLayer l.1 = 3 }

/-- Degree-`s` carriers of the 4 layers (`G` carries all 8 vertex maps). -/
abbrev LayerFX (i j : ℕ) (s : ℤ) : Type := ∀ l : LabelF, AHom R i j l.1 s
abbrev LayerNX (i j : ℕ) (s : ℤ) : Type := ∀ l : LabelN, AHom R i j l.1 s
abbrev LayerGX (i j : ℕ) (s : ℤ) : Type :=
  (∀ w : Fin 8, VHom R i j w s) × (∀ l : LabelG, AHom R i j l.1 s)
abbrev LayerABX (i j : ℕ) (s : ℤ) : Type := ∀ l : LabelAB, AHom R i j l.1 s

/-- Linear equivalence splitting `FullCoord` into `(((F × N) × G) × AB)`. -/
def fullCoordSplitEquiv (i j : ℕ) (s : ℤ) :
    FullCoord R i j s ≃ₗ[R] (((LayerFX R i j s × LayerNX R i j s) × LayerGX R i j s) × LayerABX R i j s) where
  toFun c :=
    (((fun l ↦ c.2 l.1, fun l ↦ c.2 l.1), (c.1, fun l ↦ c.2 l.1)), fun l ↦ c.2 l.1)
  invFun z :=
    (z.1.2.1, fun l ↦
      if h0 : labelLayer l.1 = 0 then z.1.1.1 ⟨l, h0⟩
      else if h1 : labelLayer l.1 = 1 then z.1.1.2 ⟨l, h1⟩
      else if h2 : labelLayer l.1 = 2 then z.1.2.2 ⟨l, h2⟩
      else z.2 ⟨l, by have := (labelLayer l.1).2; omega⟩)
  left_inv c := by
    refine Prod.ext rfl (funext fun l ↦ ?_)
    dsimp only
    by_cases h0 : labelLayer l.1 = 0
    · rw [dif_t' h0]
    · by_cases h1 : labelLayer l.1 = 1
      · rw [dif_f' h0, dif_t' h1]
      · by_cases h2 : labelLayer l.1 = 2
        · rw [dif_f' h0, dif_f' h1, dif_t' h2]
        · rw [dif_f' h0, dif_f' h1, dif_f' h2]
  right_inv z := by
    refine Prod.ext (Prod.ext (Prod.ext (funext fun l ↦ ?_) (funext fun l ↦ ?_))
      (Prod.ext rfl (funext fun l ↦ ?_))) (funext fun l ↦ ?_)
    · dsimp only; rw [dif_t' l.2]
    · dsimp only
      have h0 : labelLayer l.1.1 ≠ 0 := by rw [l.2]; decide
      rw [dif_f' h0, dif_t' l.2]
    · dsimp only
      have h0 : labelLayer l.1.1 ≠ 0 := by rw [l.2]; decide
      have h1 : labelLayer l.1.1 ≠ 1 := by rw [l.2]; decide
      rw [dif_f' h0, dif_f' h1, dif_t' l.2]
    · dsimp only
      have h0 : labelLayer l.1.1 ≠ 0 := by rw [l.2]; decide
      have h1 : labelLayer l.1.1 ≠ 1 := by rw [l.2]; decide
      have h2 : labelLayer l.1.1 ≠ 2 := by rw [l.2]; decide
      rw [dif_f' h0, dif_f' h1, dif_f' h2]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma fullCoordSplitEquiv_symm_snd_0 {i j : ℕ} {s : ℤ}
    (z : ((LayerFX R i j s × LayerNX R i j s) × LayerGX R i j s) × LayerABX R i j s)
    (m : P1Label0) (hm : labelLayer m.1 = 0) :
    ((fullCoordSplitEquiv R i j s).symm z).2 m = z.1.1.1 ⟨m, hm⟩ := by
  dsimp only [fullCoordSplitEquiv, LinearEquiv.coe_symm_mk]
  rw [dif_t' hm]

lemma fullCoordSplitEquiv_symm_snd_1 {i j : ℕ} {s : ℤ}
    (z : ((LayerFX R i j s × LayerNX R i j s) × LayerGX R i j s) × LayerABX R i j s)
    (m : P1Label0) (hm : labelLayer m.1 = 1) :
    ((fullCoordSplitEquiv R i j s).symm z).2 m = z.1.1.2 ⟨m, hm⟩ := by
  dsimp only [fullCoordSplitEquiv, LinearEquiv.coe_symm_mk]
  rw [dif_f' (by rw [hm]; decide), dif_t' hm]

lemma fullCoordSplitEquiv_symm_snd_2 {i j : ℕ} {s : ℤ}
    (z : ((LayerFX R i j s × LayerNX R i j s) × LayerGX R i j s) × LayerABX R i j s)
    (m : P1Label0) (hm : labelLayer m.1 = 2) :
    ((fullCoordSplitEquiv R i j s).symm z).2 m = z.1.2.2 ⟨m, hm⟩ := by
  dsimp only [fullCoordSplitEquiv, LinearEquiv.coe_symm_mk]
  rw [dif_f' (by rw [hm]; decide), dif_f' (by rw [hm]; decide), dif_t' hm]

lemma fullCoordSplitEquiv_symm_snd_3 {i j : ℕ} {s : ℤ}
    (z : ((LayerFX R i j s × LayerNX R i j s) × LayerGX R i j s) × LayerABX R i j s)
    (m : P1Label0) (hm : labelLayer m.1 = 3) :
    ((fullCoordSplitEquiv R i j s).symm z).2 m = z.2 ⟨m, hm⟩ := by
  dsimp only [fullCoordSplitEquiv, LinearEquiv.coe_symm_mk]
  rw [dif_f' (by rw [hm]; decide), dif_f' (by rw [hm]; decide), dif_f' (by rw [hm]; decide)]

/-- Boolean predicate for arrows that act by `0` on every `graphRaw R n` (layers `1` and `3`). -/
@[reducible] def P1Label.isZeroOnGraph : P1Label → Bool
  | .mn _ | .mnR _ _ | .vz _ _ | .vzR _ _ | .abv 2 _ | .abvR 2 _
  | .rel3 _ | .rel3S _ | .rel4 _ | .rel4S _ | .rel4U _ | .rel4W => true
  | _ => false

lemma P1Label.isZeroOnGraph_of_layer1 (l : P1Label) (h : labelLayer l = 1) :
    l.isZeroOnGraph = true := by
  cases l with
  | abv w _ => fin_cases w <;> simp_all [labelLayer, P1Label.isZeroOnGraph]
  | abvR w _ => fin_cases w <;> simp_all [labelLayer, P1Label.isZeroOnGraph]
  | rel3 _ | rel3S _ => rfl
  | _ => simp_all [labelLayer]

lemma P1Label.isZeroOnGraph_of_layer3 (l : P1Label) (h : labelLayer l = 3) :
    l.isZeroOnGraph = true := by
  cases l with
  | abv w _ => fin_cases w <;> simp_all [labelLayer]
  | abvR w _ => fin_cases w <;> simp_all [labelLayer]
  | mn _ | mnR _ _ | vz _ _ | vzR _ _ | rel4 _ | rel4S _ | rel4U _ | rel4W => rfl
  | _ => simp_all [labelLayer]

/-- Helper: `labelEnd` vanishes on `mn, mnR, vz, vzR, abv 2, abvR 2, rel3, rel3S, rel4*` for all `L_n`. -/
lemma graphRaw_act_zero_of_zeroLabel (n : ℕ) (l : P1Label) (hl : l.isZeroOnGraph = true) :
    (graphRaw R n).labelEnd l = 0 := by
  apply LinearMap.ext; intro x; funext w
  by_cases hw : w = l.src
  · subst hw
    rw [(graphRaw R n).labelEnd_apply_self]
    cases l with
    | mn _ | mnR _ _ | vz _ _ | vzR _ _ | rel3 _ | rel3S _ | rel4 _ | rel4S _ | rel4U _ | rel4W => rfl
    | abv k _ =>
      fin_cases k
      · simp [P1Label.isZeroOnGraph] at hl
      · simp [P1Label.isZeroOnGraph] at hl
      · rfl
    | abvR k _ =>
      fin_cases k
      · simp [P1Label.isZeroOnGraph] at hl
      · simp [P1Label.isZeroOnGraph] at hl
      · rfl
    | _ => simp [P1Label.isZeroOnGraph] at hl
  · rw [(graphRaw R n).labelEnd_apply_ne hw]; rfl

/-- Evaluate `p1VarD` on an arrow `l` when vertex commutator and boundary evaluation both vanish. -/
lemma p1AVal_d_eq_zero_of_v_and_bdry {i j : ℕ} {s : ℤ}
    (f : P1Var0 R i j s) (l : P1Label0)
    (hv : ∀ x, (graphRaw R j).labelEnd l.1 (p1VVal f x) = p1VVal f ((graphRaw R i).labelEnd l.1 x))
    (hb : ∀ x, p1AVal f (p1LabelBoundary R (withPin := false) l.1) x = 0) :
    p1AVal (p1VarD f) (pA R (withPin := false) l.1 l.2) = 0 := by
  apply LinearMap.ext; intro x
  let x0 : (graphRaw R i).Carrier := fun w ↦ ((x w).1, 0)
  let x1 : (graphRaw R i).Carrier := fun w ↦ (0, (x w).2)
  have hx0 : x0 ∈ (graphRaw R i).degSub 0 := fun _ ↦ rfl
  have hx1 : x1 ∈ (graphRaw R i).degSub 1 := fun _ ↦ rfl
  have hsplit : x = x0 + x1 := by
    funext w; exact Prod.ext (add_zero _).symm (zero_add _).symm
  have hact_j : ((graphRaw R j).action false (pA R (withPin := false) l.1 l.2)).unop =
      (graphRaw R j).labelEnd l.1 := P1ZeroDiffRaw.action_pA _ _ _ _
  have hact_i : ((graphRaw R i).action false (pA R (withPin := false) l.1 l.2)).unop =
      (graphRaw R i).labelEnd l.1 := P1ZeroDiffRaw.action_pA _ _ _ _
  have hbd : liftDerivation R (p1DiagDeg (withPin := false)) (p1DiagBoundary R)
      (pA R (withPin := false) l.1 l.2) = p1LabelBoundary R (withPin := false) l.1 := by
    dsimp only [pA]
    rw [liftDerivation_ofArrow R _ _ (fun a ↦ p1DiagBoundary_right R a)]
    rfl
  have h0 : p1AVal (p1VarD f) (pA R (withPin := false) l.1 l.2) x0 = 0 := by
    rw [p1AVal_d f (pA R (withPin := false) l.1 l.2) hx0, hact_j, hact_i, hbd,
      hv, sub_self, hb, smul_zero, add_zero, smul_zero]
  have h1 : p1AVal (p1VarD f) (pA R (withPin := false) l.1 l.2) x1 = 0 := by
    rw [p1AVal_d f (pA R (withPin := false) l.1 l.2) hx1, hact_j, hact_i, hbd,
      hv, sub_self, hb, smul_zero, add_zero, smul_zero]
  rw [hsplit, map_add, h0, h1, add_zero]; rfl

/-! ## Section 4: Path-algebra vanishing helpers and 4-layer triangular decomposition -/

lemma p1AVal_zero_path {i j : ℕ} {s : ℤ} (f : P1Var0 R i j s) (x : (graphRaw R i).Carrier) :
    p1AVal f (0 : pathAlgebra R (P1V false)) x = 0 := by
  let : Quiver.{0} (Fin 8) := p1DiagQuiver false
  let : ∀ u v : Fin 8, DecidableEq (u ⟶ v) :=
    fun u v ↦ inferInstanceAs (DecidableEq (P1DiagHom false u v))
  exact aVal_zero (p1Data R false).toQuiverDGData
    ((graphRaw R i).toDGMod false (graphRaw_closed R false i))
    ((graphRaw R j).toDGMod false (graphRaw_closed R false j)) f x

lemma p1AVal_add_path {i j : ℕ} {s : ℤ} (f : P1Var0 R i j s)
    (a b : pathAlgebra R (P1V false)) (x : (graphRaw R i).Carrier) :
    p1AVal f (a + b) x = p1AVal f a x + p1AVal f b x := by
  let : Quiver.{0} (Fin 8) := p1DiagQuiver false
  let : ∀ u v : Fin 8, DecidableEq (u ⟶ v) :=
    fun u v ↦ inferInstanceAs (DecidableEq (P1DiagHom false u v))
  exact aVal_add (p1Data R false).toQuiverDGData
    ((graphRaw R i).toDGMod false (graphRaw_closed R false i))
    ((graphRaw R j).toDGMod false (graphRaw_closed R false j)) f a b x

lemma p1AVal_sub_path {i j : ℕ} {s : ℤ} (f : P1Var0 R i j s)
    (a b : pathAlgebra R (P1V false)) (x : (graphRaw R i).Carrier) :
    p1AVal f (a - b) x = p1AVal f a x - p1AVal f b x := by
  let : Quiver.{0} (Fin 8) := p1DiagQuiver false
  let : ∀ u v : Fin 8, DecidableEq (u ⟶ v) :=
    fun u v ↦ inferInstanceAs (DecidableEq (P1DiagHom false u v))
  exact aVal_sub (p1Data R false).toQuiverDGData
    ((graphRaw R i).toDGMod false (graphRaw_closed R false i))
    ((graphRaw R j).toDGMod false (graphRaw_closed R false j)) f a b x

lemma p1AVal_neg_path {i j : ℕ} {s : ℤ} (f : P1Var0 R i j s)
    (a : pathAlgebra R (P1V false)) (x : (graphRaw R i).Carrier) :
    p1AVal f (-a) x = -p1AVal f a x := by
  let : Quiver.{0} (Fin 8) := p1DiagQuiver false
  let : ∀ u v : Fin 8, DecidableEq (u ⟶ v) :=
    fun u v ↦ inferInstanceAs (DecidableEq (P1DiagHom false u v))
  exact aVal_neg (p1Data R false).toQuiverDGData
    ((graphRaw R i).toDGMod false (graphRaw_closed R false i))
    ((graphRaw R j).toDGMod false (graphRaw_closed R false j)) f a x

lemma p1AVal_mul_path {i j : ℕ} {s : ℤ} (f : P1Var0 R i j s)
    (a b : pathAlgebra R (P1V false)) (x : (graphRaw R i).Carrier) :
    p1AVal f (a * b) x =
      p1AVal f b (((graphRaw R i).action false a).unop x) +
      ((graphRaw R j).action false b).unop (p1AVal f a x) := by
  let : Quiver.{0} (Fin 8) := p1DiagQuiver false
  let : ∀ u v : Fin 8, DecidableEq (u ⟶ v) :=
    fun u v ↦ inferInstanceAs (DecidableEq (P1DiagHom false u v))
  exact aVal_mul (p1Data R false).toQuiverDGData
    ((graphRaw R i).toDGMod false (graphRaw_closed R false i))
    ((graphRaw R j).toDGMod false (graphRaw_closed R false j)) f a b x

lemma p1AVal_mul_zero_of_both {i j : ℕ} {s : ℤ} (f : P1Var0 R i j s)
    {a b : pathAlgebra R (P1V false)}
    (ha : ∀ x, p1AVal f a x = 0) (hb : ∀ x, p1AVal f b x = 0) :
    ∀ x, p1AVal f (a * b) x = 0 := fun x ↦ by
  rw [p1AVal_mul_path, hb, ha, map_zero, add_zero]

lemma p1AVal_mul_zero_of_left {i j : ℕ} {s : ℤ} (f : P1Var0 R i j s)
    {a : pathAlgebra R (P1V false)} (b : pathAlgebra R (P1V false))
    (ha : ∀ x, p1AVal f a x = 0)
    (hact : ((graphRaw R i).action false a).unop = 0) :
    ∀ x, p1AVal f (a * b) x = 0 := fun x ↦ by
  rw [p1AVal_mul_path, hact, LinearMap.zero_apply, map_zero, ha, map_zero, add_zero]

lemma p1AVal_mul_zero_of_right {i j : ℕ} {s : ℤ} (f : P1Var0 R i j s)
    (a : pathAlgebra R (P1V false)) {b : pathAlgebra R (P1V false)}
    (hb : ∀ x, p1AVal f b x = 0)
    (hact : ((graphRaw R j).action false b).unop = 0) :
    ∀ x, p1AVal f (a * b) x = 0 := fun x ↦ by
  rw [p1AVal_mul_path, hb, hact, LinearMap.zero_apply, add_zero]

lemma p1AVal_add_zero {i j : ℕ} {s : ℤ} (f : P1Var0 R i j s)
    {a b : pathAlgebra R (P1V false)}
    (ha : ∀ x, p1AVal f a x = 0) (hb : ∀ x, p1AVal f b x = 0) :
    ∀ x, p1AVal f (a + b) x = 0 := fun x ↦ by
  rw [p1AVal_add_path, ha, hb, add_zero]

lemma p1AVal_sub_zero {i j : ℕ} {s : ℤ} (f : P1Var0 R i j s)
    {a b : pathAlgebra R (P1V false)}
    (ha : ∀ x, p1AVal f a x = 0) (hb : ∀ x, p1AVal f b x = 0) :
    ∀ x, p1AVal f (a - b) x = 0 := fun x ↦ by
  rw [p1AVal_sub_path, ha, hb, sub_zero]

lemma p1AVal_neg_zero {i j : ℕ} {s : ℤ} (f : P1Var0 R i j s)
    {a : pathAlgebra R (P1V false)}
    (ha : ∀ x, p1AVal f a x = 0) :
    ∀ x, p1AVal f (-a) x = 0 := fun x ↦ by
  rw [p1AVal_neg_path, ha, neg_zero]

lemma action_unop_mul_zero_left (n : ℕ) {a : pathAlgebra R (P1V false)} (b : pathAlgebra R (P1V false))
    (ha : ((graphRaw R n).action false a).unop = 0) :
    ((graphRaw R n).action false (a * b)).unop = 0 := by
  rw [map_mul, MulOpposite.unop_mul, ha, mul_zero]

lemma action_unop_mul_zero_right (n : ℕ) (a : pathAlgebra R (P1V false)) {b : pathAlgebra R (P1V false)}
    (hb : ((graphRaw R n).action false b).unop = 0) :
    ((graphRaw R n).action false (a * b)).unop = 0 := by
  rw [map_mul, MulOpposite.unop_mul, hb, zero_mul]

lemma action_unop_pA_eq_zero (n : ℕ) (l : P1Label) (hl0 : l.isPin = false)
    (hl : l.isZeroOnGraph = true) :
    ((graphRaw R n).action false (pA R (withPin := false) l hl0)).unop = 0 := by
  rw [P1ZeroDiffRaw.action_pA]
  exact graphRaw_act_zero_of_zeroLabel R n l hl

/-- Closure of `FNG` (i.e. vanishing on `AB` is preserved by `p1VarD`). -/
lemma p1AVal_d_ab_eq_zero {i j : ℕ} {s : ℤ} (f : P1Var0 R i j s)
    (hAB : ∀ l : LabelAB, ∀ x, p1AVal f (pA R (withPin := false) l.1.1 l.1.2) x = 0) :
    ∀ l : LabelAB, p1AVal (p1VarD f) (pA R (withPin := false) l.1.1 l.1.2) = 0 := by
  have hL : ∀ (l : P1Label) (hl0 : l.isPin = false) (hl3 : labelLayer l = 3),
      ∀ x, p1AVal f (pA R (withPin := false) l hl0) x = 0 :=
    fun l hl0 hl3 ↦ hAB ⟨⟨l, hl0⟩, hl3⟩
  have hleft : ∀ (l : P1Label) (hl0 : l.isPin = false) (hl3 : labelLayer l = 3)
      (hzero : l.isZeroOnGraph = true) (b : pathAlgebra R (P1V false)),
      ∀ x, p1AVal f (pA R (withPin := false) l hl0 * b) x = 0 :=
    fun l hl0 hl3 hzero b ↦ p1AVal_mul_zero_of_left R f b (hL l hl0 hl3)
      (action_unop_pA_eq_zero R i l hl0 hzero)
  have hleft2 : ∀ (l : P1Label) (hl0 : l.isPin = false) (hl3 : labelLayer l = 3)
      (hzero : l.isZeroOnGraph = true) (b c : pathAlgebra R (P1V false)),
      ∀ x, p1AVal f (pA R (withPin := false) l hl0 * b * c) x = 0 :=
    fun l hl0 hl3 hzero b c ↦ p1AVal_mul_zero_of_left R f c (hleft l hl0 hl3 hzero b)
      (action_unop_mul_zero_left R i b (action_unop_pA_eq_zero R i l hl0 hzero))
  have hright : ∀ (a : pathAlgebra R (P1V false)) (l : P1Label) (hl0 : l.isPin = false)
      (hl3 : labelLayer l = 3) (hzero : l.isZeroOnGraph = true),
      ∀ x, p1AVal f (a * pA R (withPin := false) l hl0) x = 0 :=
    fun a l hl0 hl3 hzero ↦ p1AVal_mul_zero_of_right R f a (hL l hl0 hl3)
      (action_unop_pA_eq_zero R j l hl0 hzero)
  intro ⟨⟨l, hl0⟩, hl3⟩
  apply p1AVal_d_eq_zero_of_v_and_bdry R f ⟨l, hl0⟩
  · intro x
    have hz := P1Label.isZeroOnGraph_of_layer3 l hl3
    rw [graphRaw_act_zero_of_zeroLabel R j l hz, graphRaw_act_zero_of_zeroLabel R i l hz]
    simp only [LinearMap.zero_apply, map_zero]
  · cases l with
    | mn w => exact fun x ↦ p1AVal_zero_path R f x
    | mnR w b =>
      cases b <;> exact hright _ (.mn w) rfl rfl rfl
    | vz w k => exact fun x ↦ p1AVal_zero_path R f x
    | vzR w k =>
      fin_cases k
      all_goals exact p1AVal_sub_zero R f (hleft _ rfl rfl rfl _) (hleft _ rfl rfl rfl _)
    | rel4 k =>
      dsimp only [p1LabelBoundary, lhs4, aM, aN, aV, aZ]
      exact p1AVal_add_zero R f
        (p1AVal_sub_zero R f
          (p1AVal_add_zero R f (hleft2 _ rfl rfl rfl _ _) (hleft2 _ rfl rfl rfl _ _))
          (p1AVal_add_zero R f (hright _ _ rfl rfl rfl) (hright _ _ rfl rfl rfl)))
        (p1AVal_add_zero R f (hright _ _ rfl rfl rfl) (hright _ _ rfl rfl rfl))
    | rel4S k =>
      dsimp only [p1LabelBoundary, corrS4, ar4, aM, aN, aVR, aZR]
      exact p1AVal_sub_zero R f
        (p1AVal_sub_zero R f (hleft _ rfl rfl rfl _) (hleft _ rfl rfl rfl _))
        (p1AVal_add_zero R f
          (p1AVal_sub_zero R f
            (p1AVal_add_zero R f (hleft2 _ rfl rfl rfl _ _) (hleft2 _ rfl rfl rfl _ _))
            (p1AVal_add_zero R f (hright _ _ rfl rfl rfl) (hright _ _ rfl rfl rfl)))
          (p1AVal_add_zero R f (hright _ _ rfl rfl rfl) (hright _ _ rfl rfl rfl)))
    | rel4U k =>
      dsimp only [p1LabelBoundary, corrU4, ar4, aMR, aNR, aV, aZ]
      exact p1AVal_sub_zero R f
        (p1AVal_sub_zero R f (hright _ _ rfl rfl rfl) (hright _ _ rfl rfl rfl))
        (p1AVal_add_zero R f
          (p1AVal_sub_zero R f
            (p1AVal_sub_zero R f
              (p1AVal_add_zero R f
                (p1AVal_sub_zero R f (hleft2 _ rfl rfl rfl _ _) (hleft2 _ rfl rfl rfl _ _))
                (hleft2 _ rfl rfl rfl _ _))
              (hleft2 _ rfl rfl rfl _ _))
            (p1AVal_sub_zero R f
              (p1AVal_sub_zero R f (hright _ _ rfl rfl rfl) (hright _ _ rfl rfl rfl))
              (hright _ _ rfl rfl rfl)))
          (p1AVal_sub_zero R f
            (p1AVal_sub_zero R f (hright _ _ rfl rfl rfl) (hright _ _ rfl rfl rfl))
            (hright _ _ rfl rfl rfl)))
    | rel4W =>
      dsimp only [p1LabelBoundary, corrW4, ar4U, ar4S, aMR, aNR, aVR, aZR]
      exact p1AVal_sub_zero R f
        (p1AVal_add_zero R f
          (p1AVal_sub_zero R f
            (p1AVal_sub_zero R f (hleft _ rfl rfl rfl _) (hleft _ rfl rfl rfl _))
            (hright _ _ rfl rfl rfl))
          (hright _ _ rfl rfl rfl))
        (p1AVal_add_zero R f
          (p1AVal_sub_zero R f
            (p1AVal_sub_zero R f
              (p1AVal_add_zero R f
                (p1AVal_sub_zero R f (hleft2 _ rfl rfl rfl _ _) (hleft2 _ rfl rfl rfl _ _))
                (hleft2 _ rfl rfl rfl _ _))
              (hleft2 _ rfl rfl rfl _ _))
            (p1AVal_sub_zero R f
              (p1AVal_sub_zero R f (hright _ _ rfl rfl rfl) (hright _ _ rfl rfl rfl))
              (hright _ _ rfl rfl rfl)))
          (p1AVal_sub_zero R f
            (p1AVal_sub_zero R f (hright _ _ rfl rfl rfl) (hright _ _ rfl rfl rfl))
            (hright _ _ rfl rfl rfl)))
    | abv w _ => exfalso; fin_cases w <;> simp [labelLayer] at hl3
    | abvR w _ => exfalso; fin_cases w <;> simp [labelLayer] at hl3
    | _ => exfalso; simp [labelLayer] at hl3

/-- Closure of `FN` inside `FNG` (i.e. vanishing on `G ∪ AB` and all vertices is preserved by `p1VarD`). -/
lemma p1AVal_d_g_eq_zero {i j : ℕ} {s : ℤ} (f : P1Var0 R i j s)
    (hV : p1VVal f = 0)
    (hG : ∀ l : P1Label0, labelLayer l.1 = 2 ∨ labelLayer l.1 = 3 →
      ∀ x, p1AVal f (pA R (withPin := false) l.1 l.2) x = 0) :
    ∀ l : LabelG, p1AVal (p1VarD f) (pA R (withPin := false) l.1.1 l.1.2) = 0 := by
  have h2 : ∀ (l : P1Label) (hl0 : l.isPin = false) (h : labelLayer l = 2 ∨ labelLayer l = 3),
      ∀ x, p1AVal f (pA R (withPin := false) l hl0) x = 0 :=
    fun l hl0 h ↦ hG ⟨l, hl0⟩ h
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
            (hmul (hmul (hmul (hφR 0) hs) (hψ 0)) (h2 _ rfl (Or.inl rfl)))
            (hmul (hmul (hmul (hφR 3) hs) (hψ 2)) (h2 _ rfl (Or.inl rfl))))
          (p1AVal_add_zero R f
            (hmul (hmul (hmul (hφR 1) hs) (hψ 1)) (h2 _ rfl (Or.inl rfl)))
            (hmul (hmul (hmul (h2 _ rfl (Or.inl rfl)) (hφ 0)) hs) (hψR 0))))
        (p1AVal_add_zero R f
          (hmul (hmul (hmul (hφR 2) hs) (hψ 2)) (h2 _ rfl (Or.inl rfl)))
          (hmul (hmul (hmul (h2 _ rfl (Or.inl rfl)) (hφ 1)) hs) (hψR 1)))
  have hdot4 : ∀ (φ ψ : Fin 4 → pathAlgebra R (P1V false)) (s_ : pathAlgebra R (P1V false)),
      (∀ k x, p1AVal f (φ k) x = 0) → (∀ x, p1AVal f s_ x = 0) → (∀ k x, p1AVal f (ψ k) x = 0) →
      ∀ x, p1AVal f (dot4 R φ s_ ψ) x = 0 :=
    fun φ ψ s_ hφ hs hψ ↦
      p1AVal_add_zero R f
        (p1AVal_add_zero R f
          (p1AVal_add_zero R f (hmul (hmul (hφ 0) hs) (hψ 0)) (hmul (hmul (hφ 1) hs) (hψ 1)))
          (hmul (hmul (hφ 2) hs) (hψ 2)))
        (hmul (hmul (hφ 3) hs) (hψ 3))
  have htele4 : ∀ (φ : Fin 4 → pathAlgebra R (P1V false)) (φR : Fin 5 → pathAlgebra R (P1V false))
      (s_ : pathAlgebra R (P1V false))
      (ψ : Fin 4 → pathAlgebra R (P1V false)) (ψR : Fin 3 → pathAlgebra R (P1V false)),
      (∀ k x, p1AVal f (φ k) x = 0) → (∀ k x, p1AVal f (φR k) x = 0) → (∀ x, p1AVal f s_ x = 0) →
      (∀ k x, p1AVal f (ψ k) x = 0) → (∀ k x, p1AVal f (ψR k) x = 0) →
      ∀ x, p1AVal f (tele4 R φ φR s_ ψ ψR) x = 0 :=
    fun φ φR s_ ψ ψR hφ hφR hs hψ hψR ↦
      p1AVal_sub_zero R f
        (p1AVal_sub_zero R f
          (p1AVal_sub_zero R f
            (p1AVal_sub_zero R f
              (hmul (hmul (hmul (hφR 0) hs) (hψ 0)) (h2 _ rfl (Or.inl rfl)))
              (hmul (hmul (hmul (hφR 4) hs) (hψ 3)) (h2 _ rfl (Or.inl rfl))))
            (p1AVal_add_zero R f
              (hmul (hmul (hmul (hφR 1) hs) (hψ 1)) (h2 _ rfl (Or.inl rfl)))
              (hmul (hmul (hmul (h2 _ rfl (Or.inl rfl)) (hφ 0)) hs) (hψR 0))))
          (p1AVal_add_zero R f
            (hmul (hmul (hmul (hφR 2) hs) (hψ 2)) (h2 _ rfl (Or.inl rfl)))
            (hmul (hmul (hmul (h2 _ rfl (Or.inl rfl)) (hφ 1)) hs) (hψR 1))))
        (p1AVal_add_zero R f
          (hmul (hmul (hmul (hφR 3) hs) (hψ 3)) (h2 _ rfl (Or.inl rfl)))
          (hmul (hmul (hmul (h2 _ rfl (Or.inl rfl)) (hφ 2)) hs) (hψR 2)))
  intro ⟨⟨l, hl0⟩, hl2⟩
  apply p1AVal_d_eq_zero_of_v_and_bdry R f ⟨l, hl0⟩
  · intro x; rw [hV]; simp only [LinearMap.zero_apply, map_zero]
  · cases l with
    | kron _ _ | h1 | t | g | c _ | q _ _ => exact fun x ↦ p1AVal_zero_path R f x
    | h0 =>
      exact p1AVal_sub_zero R f
        (hmul (hmul (h2 _ rfl (Or.inl rfl)) (h2 _ rfl (Or.inl rfl))) (h2 _ rfl (Or.inl rfl)))
        (hmul (hmul (h2 _ rfl (Or.inl rfl)) (h2 _ rfl (Or.inl rfl))) (h2 _ rfl (Or.inl rfl)))
    | abv w k => exact fun x ↦ p1AVal_zero_path R f x
    | abvR w k =>
      fin_cases w
      · fin_cases k
        · exact hmul (h2 _ rfl (Or.inl rfl)) (h2 _ rfl (Or.inl rfl))
        · exact p1AVal_sub_zero R f (hmul (h2 _ rfl (Or.inl rfl)) (h2 _ rfl (Or.inl rfl)))
            (hmul (h2 _ rfl (Or.inl rfl)) (h2 _ rfl (Or.inl rfl)))
        · exact p1AVal_sub_zero R f (hmul (h2 _ rfl (Or.inl rfl)) (h2 _ rfl (Or.inl rfl)))
            (hmul (h2 _ rfl (Or.inl rfl)) (h2 _ rfl (Or.inl rfl)))
        · exact hmul (h2 _ rfl (Or.inl rfl)) (h2 _ rfl (Or.inl rfl))
      · fin_cases k
        · exact hmul (h2 _ rfl (Or.inl rfl)) (h2 _ rfl (Or.inl rfl))
        · exact p1AVal_sub_zero R f (hmul (h2 _ rfl (Or.inl rfl)) (h2 _ rfl (Or.inl rfl)))
            (hmul (h2 _ rfl (Or.inl rfl)) (h2 _ rfl (Or.inl rfl)))
        · exact p1AVal_sub_zero R f (hmul (h2 _ rfl (Or.inl rfl)) (h2 _ rfl (Or.inl rfl)))
            (hmul (h2 _ rfl (Or.inl rfl)) (h2 _ rfl (Or.inl rfl)))
        · exact hmul (h2 _ rfl (Or.inl rfl)) (h2 _ rfl (Or.inl rfl))
      · exfalso; simp [labelLayer] at hl2
    | cR k =>
      fin_cases k
      · exact hmul (h2 _ rfl (Or.inl rfl)) (h2 _ rfl (Or.inl rfl))
      · exact p1AVal_sub_zero R f (hmul (h2 _ rfl (Or.inl rfl)) (h2 _ rfl (Or.inl rfl)))
          (hmul (h2 _ rfl (Or.inl rfl)) (h2 _ rfl (Or.inl rfl)))
      · exact p1AVal_sub_zero R f (hmul (h2 _ rfl (Or.inl rfl)) (h2 _ rfl (Or.inl rfl)))
          (hmul (h2 _ rfl (Or.inl rfl)) (h2 _ rfl (Or.inl rfl)))
      · exact p1AVal_sub_zero R f (hmul (h2 _ rfl (Or.inl rfl)) (h2 _ rfl (Or.inl rfl)))
          (hmul (h2 _ rfl (Or.inl rfl)) (h2 _ rfl (Or.inl rfl)))
      · exact hmul (h2 _ rfl (Or.inl rfl)) (h2 _ rfl (Or.inl rfl))
    | qR w k =>
      fin_cases k
      · exact p1AVal_sub_zero R f
          (hmul (h2 _ rfl (Or.inl rfl)) (h2 _ rfl (Or.inl rfl)))
          (hmul (h2 _ rfl (Or.inl rfl)) (h2 _ rfl (Or.inl rfl)))
      · exact p1AVal_sub_zero R f
          (hmul (h2 _ rfl (Or.inl rfl)) (h2 _ rfl (Or.inl rfl)))
          (hmul (h2 _ rfl (Or.inl rfl)) (h2 _ rfl (Or.inl rfl)))
    | rel1 k =>
      fin_cases k
      all_goals exact hmul (hmul (h2 _ rfl (Or.inl rfl)) (h2 _ rfl (Or.inl rfl))) (h2 _ rfl (Or.inl rfl))
    | rel1S k =>
      fin_cases k
      · exact p1AVal_sub_zero R f
          (hmul (h2 _ rfl (Or.inl rfl)) (h2 _ rfl (Or.inl rfl)))
          (p1AVal_add_zero R f
            (hmul (h2 _ rfl (Or.inl rfl)) (h2 _ rfl (Or.inl rfl)))
            (hmul (hmul (h2 _ rfl (Or.inl rfl)) (h2 _ rfl (Or.inl rfl))) (h2 _ rfl (Or.inl rfl))))
      · exact p1AVal_sub_zero R f
          (p1AVal_sub_zero R f
            (hmul (h2 _ rfl (Or.inl rfl)) (h2 _ rfl (Or.inl rfl)))
            (hmul (h2 _ rfl (Or.inl rfl)) (h2 _ rfl (Or.inl rfl))))
          (p1AVal_add_zero R f
            (p1AVal_neg_zero R f (hmul (h2 _ rfl (Or.inl rfl)) (h2 _ rfl (Or.inl rfl))))
            (hmul (hmul (h2 _ rfl (Or.inl rfl)) (h2 _ rfl (Or.inl rfl))) (h2 _ rfl (Or.inl rfl))))
      · exact p1AVal_sub_zero R f
          (p1AVal_sub_zero R f
            (hmul (h2 _ rfl (Or.inl rfl)) (h2 _ rfl (Or.inl rfl)))
            (hmul (h2 _ rfl (Or.inl rfl)) (h2 _ rfl (Or.inl rfl))))
          (p1AVal_add_zero R f
            (p1AVal_neg_zero R f (hmul (h2 _ rfl (Or.inl rfl)) (h2 _ rfl (Or.inl rfl))))
            (hmul (hmul (h2 _ rfl (Or.inl rfl)) (h2 _ rfl (Or.inl rfl))) (h2 _ rfl (Or.inl rfl))))
      · exact p1AVal_sub_zero R f
          (hmul (h2 _ rfl (Or.inl rfl)) (h2 _ rfl (Or.inl rfl)))
          (p1AVal_add_zero R f
            (p1AVal_add_zero R f
              (p1AVal_neg_zero R f (hmul (h2 _ rfl (Or.inl rfl)) (h2 _ rfl (Or.inl rfl))))
              (hmul (hmul (h2 _ rfl (Or.inl rfl)) (h2 _ rfl (Or.inl rfl))) (h2 _ rfl (Or.inl rfl))))
            (hmul (hmul (h2 _ rfl (Or.inl rfl)) (h2 _ rfl (Or.inl rfl))) (h2 _ rfl (Or.inl rfl))))
    | rel2 =>
      exact p1AVal_sub_zero R f
        (p1AVal_add_zero R f
          (hdot3 _ _ _ (fun _ ↦ h2 _ rfl (Or.inl rfl)) (h2 _ rfl (Or.inl rfl)) (fun _ ↦ h2 _ rfl (Or.inl rfl)))
          (hdot3 _ _ _ (fun _ ↦ h2 _ rfl (Or.inl rfl)) (h2 _ rfl (Or.inl rfl)) (fun _ ↦ h2 _ rfl (Or.inl rfl))))
        (hdot4 _ _ _ (fun _ ↦ h2 _ rfl (Or.inl rfl)) (h2 _ rfl (Or.inl rfl)) (fun _ ↦ h2 _ rfl (Or.inr rfl)))
    | rel2S =>
      exact p1AVal_sub_zero R f
        (p1AVal_sub_zero R f
          (hmul (hmul (h2 _ rfl (Or.inl rfl)) (h2 _ rfl (Or.inl rfl))) (h2 _ rfl (Or.inl rfl)))
          (hmul (hmul (h2 _ rfl (Or.inl rfl)) (h2 _ rfl (Or.inl rfl))) (h2 _ rfl (Or.inl rfl))))
        (p1AVal_sub_zero R f
          (p1AVal_add_zero R f
            (htele3 _ _ _ _ _ (fun _ ↦ h2 _ rfl (Or.inl rfl)) (fun _ ↦ h2 _ rfl (Or.inl rfl))
              (h2 _ rfl (Or.inl rfl)) (fun _ ↦ h2 _ rfl (Or.inl rfl)) (fun _ ↦ h2 _ rfl (Or.inl rfl)))
            (htele3 _ _ _ _ _ (fun _ ↦ h2 _ rfl (Or.inl rfl)) (fun _ ↦ h2 _ rfl (Or.inl rfl))
              (h2 _ rfl (Or.inl rfl)) (fun _ ↦ h2 _ rfl (Or.inl rfl)) (fun _ ↦ h2 _ rfl (Or.inl rfl))))
          (htele4 _ _ _ _ _ (fun _ ↦ h2 _ rfl (Or.inl rfl)) (fun _ ↦ h2 _ rfl (Or.inl rfl))
            (h2 _ rfl (Or.inl rfl)) (fun _ ↦ h2 _ rfl (Or.inr rfl)) (fun _ ↦ h2 _ rfl (Or.inr rfl))))
    | eta => exact absurd hl0 (by decide)
    | _ => exfalso; simp [labelLayer] at hl2

/-- Closure of `F` inside `FN`, AND vanishing of the `G → N` twist:
whenever `f` vanishes on `N ∪ AB`, `p1VarD f` vanishes on `N` (even if `f` is nonzero on `F` and `G`!). -/
lemma p1AVal_d_n_eq_zero {i j : ℕ} {s : ℤ} (f : P1Var0 R i j s)
    (hNAB : ∀ l : P1Label0, labelLayer l.1 = 1 ∨ labelLayer l.1 = 3 →
      ∀ x, p1AVal f (pA R (withPin := false) l.1 l.2) x = 0) :
    ∀ l : LabelN, p1AVal (p1VarD f) (pA R (withPin := false) l.1.1 l.1.2) = 0 := by
  have h13 : ∀ (l : P1Label) (hl0 : l.isPin = false) (h : labelLayer l = 1 ∨ labelLayer l = 3),
      ∀ x, p1AVal f (pA R (withPin := false) l hl0) x = 0 :=
    fun l hl0 h ↦ hNAB ⟨l, hl0⟩ h
  have hright : ∀ (a : pathAlgebra R (P1V false)) (l : P1Label) (hl0 : l.isPin = false)
      (h : labelLayer l = 1 ∨ labelLayer l = 3) (hzero : l.isZeroOnGraph = true),
      ∀ x, p1AVal f (a * pA R (withPin := false) l hl0) x = 0 :=
    fun a l hl0 h hzero ↦ p1AVal_mul_zero_of_right R f a (h13 l hl0 h)
      (action_unop_pA_eq_zero R j l hl0 hzero)
  intro ⟨⟨l, hl0⟩, hl1⟩
  apply p1AVal_d_eq_zero_of_v_and_bdry R f ⟨l, hl0⟩
  · intro x
    have hz := P1Label.isZeroOnGraph_of_layer1 l hl1
    rw [graphRaw_act_zero_of_zeroLabel R j l hz, graphRaw_act_zero_of_zeroLabel R i l hz]
    simp only [LinearMap.zero_apply, map_zero]
  · cases l with
    | abv w k => exact fun x ↦ p1AVal_zero_path R f x
    | abvR w k =>
      fin_cases w
      · exfalso; simp [labelLayer] at hl1
      · exfalso; simp [labelLayer] at hl1
      · fin_cases k
        · exact hright _ (.abv 2 0) rfl (Or.inl rfl) rfl
        · exact p1AVal_sub_zero R f (hright _ (.abv 2 0) rfl (Or.inl rfl) rfl)
            (hright _ (.abv 2 1) rfl (Or.inl rfl) rfl)
        · exact p1AVal_sub_zero R f (hright _ (.abv 2 1) rfl (Or.inl rfl) rfl)
            (hright _ (.abv 2 2) rfl (Or.inl rfl) rfl)
        · exact hright _ (.abv 2 2) rfl (Or.inl rfl) rfl
    | rel3 k =>
      fin_cases k
      · dsimp only [p1LabelBoundary, av, aM]
        exact p1AVal_sub_zero R f
          (hright _ (.abv 2 0) rfl (Or.inl rfl) rfl) (h13 _ rfl (Or.inr rfl))
      · dsimp only [p1LabelBoundary, av]
        exact hright _ (.abv 2 1) rfl (Or.inl rfl) rfl
    | rel3S k =>
      fin_cases k
      · dsimp only [p1LabelBoundary, ar3, av, avR, aMR]
        exact p1AVal_sub_zero R f
          (hright _ (.rel3 0) rfl (Or.inl rfl) rfl)
          (p1AVal_sub_zero R f
            (p1AVal_add_zero R f
              (hright _ (.abv 2 0) rfl (Or.inl rfl) rfl)
              (hright _ (.abvR 2 0) rfl (Or.inl rfl) rfl))
            (h13 _ rfl (Or.inr rfl)))
      · dsimp only [p1LabelBoundary, ar3, av, avR, aMR]
        exact p1AVal_sub_zero R f
          (p1AVal_sub_zero R f
            (hright _ (.rel3 0) rfl (Or.inl rfl) rfl)
            (hright _ (.rel3 1) rfl (Or.inl rfl) rfl))
          (p1AVal_sub_zero R f
            (p1AVal_add_zero R f
              (p1AVal_neg_zero R f (hright _ (.abv 2 1) rfl (Or.inl rfl) rfl))
              (hright _ (.abvR 2 1) rfl (Or.inl rfl) rfl))
            (h13 _ rfl (Or.inr rfl)))
      · dsimp only [p1LabelBoundary, ar3, av, avR]
        exact p1AVal_sub_zero R f
          (hright _ (.rel3 1) rfl (Or.inl rfl) rfl)
          (p1AVal_add_zero R f
            (p1AVal_add_zero R f
              (p1AVal_neg_zero R f (hright _ (.abv 2 2) rfl (Or.inl rfl) rfl))
              (hright _ (.abvR 2 2) rfl (Or.inl rfl) rfl))
            (hright _ (.abvR 2 3) rfl (Or.inl rfl) rfl))
    | _ => exfalso; simp [labelLayer] at hl1

/-- Step 1 of the 4-layer decomposition: split `p1VarComplex` into subcomplex `FNG` and quotient `AB`. -/
def splitAB (i j : ℕ) :
    SDR.SplitTwist (p1VarComplex R i j)
      (fun s ↦ (LayerFX R i j s × LayerNX R i j s) × LayerGX R i j s)
      (LayerABX R i j) :=
  SDR.splitTwist (p1VarComplex R i j)
    (fun s ↦ (LayerFX R i j s × LayerNX R i j s) × LayerGX R i j s)
    (LayerABX R i j)
    (fun s ↦ (p1VarCoordEquiv R i j s).trans (fullCoordSplitEquiv R i j s))
    (fun s a ↦ by
      funext l
      set f : P1Var0 R i j s :=
        ((p1VarCoordEquiv R i j s).trans (fullCoordSplitEquiv R i j s)).symm (a, 0)
      have hAB : ∀ m : LabelAB, ∀ x, p1AVal f (pA R (withPin := false) m.1.1 m.1.2) x = 0 := by
        intro m x
        change p1AVal (coordToP1Var R i j s ((fullCoordSplitEquiv R i j s).symm (a, 0)))
          (pA R (withPin := false) m.1.1 m.1.2) x = 0
        rw [p1AVal_coordToP1Var, fullCoordSplitEquiv_symm_snd_3 R (a, 0) m.1 m.2]
        change singleV R (graphRaw R j) m.1.1.src ((0 : AHom R i j m.1 s).toLM (x m.1.1.tgt)) = 0
        rw [Hom2.toLM_zero, LinearMap.zero_apply, map_zero]
      have hd0 := p1AVal_d_ab_eq_zero R f hAB l
      change Hom2.ofLM _ ((evalV R (graphRaw R j) l.1.1.src).comp
        ((p1AVal (p1VarD f) (pA R (withPin := false) l.1.1 l.1.2)).comp
          (singleV R (graphRaw R i) l.1.1.tgt))) = 0
      rw [hd0, LinearMap.zero_comp, LinearMap.comp_zero, Hom2.ofLM_zero])

/-- Subcomplex `FNG` (`F × N × G`). -/
def fngComplex (i j : ℕ) : GradedComplex R :=
  ⟨fun s ↦ (LayerFX R i j s × LayerNX R i j s) × LayerGX R i j s,
    (splitAB R i j).dA, (splitAB R i j).hdA⟩

/-- Quotient complex `AB` (`M, N, V, Z, rel4*`). -/
def abComplex (i j : ℕ) : GradedComplex R :=
  ⟨LayerABX R i j, (splitAB R i j).dB, (splitAB R i j).hdB⟩

/-- Step 2 of the 4-layer decomposition: split `fngComplex` into subcomplex `FN` and quotient `G`. -/
def splitG (i j : ℕ) :
    SDR.SplitTwist (fngComplex R i j)
      (fun s ↦ LayerFX R i j s × LayerNX R i j s)
      (LayerGX R i j) :=
  SDR.splitTwist (fngComplex R i j)
    (fun s ↦ LayerFX R i j s × LayerNX R i j s)
    (LayerGX R i j)
    (fun s ↦ LinearEquiv.refl R _)
    (fun s a ↦ by
      set f : P1Var0 R i j s :=
        ((p1VarCoordEquiv R i j s).trans (fullCoordSplitEquiv R i j s)).symm ((a, 0), 0)
      have hV : p1VVal f = 0 := by
        apply LinearMap.ext; intro x; funext w
        change p1VVal (coordToP1Var R i j s ((fullCoordSplitEquiv R i j s).symm ((a, 0), 0))) x w = 0
        rw [p1VVal_coordToP1Var]
        change (0 : VHom R i j w s).toLM (x w) = 0
        rw [Hom2.toLM_zero, LinearMap.zero_apply]
      have hG : ∀ m : P1Label0, labelLayer m.1 = 2 ∨ labelLayer m.1 = 3 →
          ∀ x, p1AVal f (pA R (withPin := false) m.1 m.2) x = 0 := by
        intro m hm x
        change p1AVal (coordToP1Var R i j s ((fullCoordSplitEquiv R i j s).symm ((a, 0), 0)))
          (pA R (withPin := false) m.1 m.2) x = 0
        rw [p1AVal_coordToP1Var]
        rcases hm with hm2 | hm3
        · rw [fullCoordSplitEquiv_symm_snd_2 R ((a, 0), 0) m hm2]
          change singleV R (graphRaw R j) m.1.src ((0 : AHom R i j m s).toLM (x m.1.tgt)) = 0
          rw [Hom2.toLM_zero, LinearMap.zero_apply, map_zero]
        · rw [fullCoordSplitEquiv_symm_snd_3 R ((a, 0), 0) m hm3]
          change singleV R (graphRaw R j) m.1.src ((0 : AHom R i j m s).toLM (x m.1.tgt)) = 0
          rw [Hom2.toLM_zero, LinearMap.zero_apply, map_zero]
      refine Prod.ext (funext fun w ↦ ?_) (funext fun l ↦ ?_)
      · change Hom2.ofLM _ ((evalV R (graphRaw R j) w).comp
          ((p1VVal (p1VarD f)).comp (singleV R (graphRaw R i) w))) = 0
        rw [p1VVal_d, LinearMap.zero_comp, LinearMap.comp_zero, Hom2.ofLM_zero]
      · have hd0 := p1AVal_d_g_eq_zero R f hV hG l
        change Hom2.ofLM _ ((evalV R (graphRaw R j) l.1.1.src).comp
          ((p1AVal (p1VarD f) (pA R (withPin := false) l.1.1 l.1.2)).comp
            (singleV R (graphRaw R i) l.1.1.tgt))) = 0
        rw [hd0, LinearMap.zero_comp, LinearMap.comp_zero, Hom2.ofLM_zero])

/-- Subcomplex `FN` (`F × N`). -/
def fnComplex (i j : ℕ) : GradedComplex R :=
  ⟨fun s ↦ LayerFX R i j s × LayerNX R i j s, (splitG R i j).dA, (splitG R i j).hdA⟩

/-- Quotient complex `G` (the graph subcomplex). -/
def gComplex (i j : ℕ) : GradedComplex R :=
  ⟨LayerGX R i j, (splitG R i j).dB, (splitG R i j).hdB⟩

/-- Step 3 of the 4-layer decomposition: split `fnComplex` into subcomplex `F` and quotient `N`. -/
def splitN (i j : ℕ) :
    SDR.SplitTwist (fnComplex R i j) (LayerFX R i j) (LayerNX R i j) :=
  SDR.splitTwist (fnComplex R i j) (LayerFX R i j) (LayerNX R i j)
    (fun s ↦ LinearEquiv.refl R _)
    (fun s a ↦ by
      funext l
      set f : P1Var0 R i j s :=
        ((p1VarCoordEquiv R i j s).trans (fullCoordSplitEquiv R i j s)).symm (((a, 0), 0), 0)
      have hNAB : ∀ m : P1Label0, labelLayer m.1 = 1 ∨ labelLayer m.1 = 3 →
          ∀ x, p1AVal f (pA R (withPin := false) m.1 m.2) x = 0 := by
        intro m hm x
        change p1AVal (coordToP1Var R i j s ((fullCoordSplitEquiv R i j s).symm (((a, 0), 0), 0)))
          (pA R (withPin := false) m.1 m.2) x = 0
        rw [p1AVal_coordToP1Var]
        rcases hm with hm1 | hm3
        · rw [fullCoordSplitEquiv_symm_snd_1 R (((a, 0), 0), 0) m hm1]
          change singleV R (graphRaw R j) m.1.src ((0 : AHom R i j m s).toLM (x m.1.tgt)) = 0
          rw [Hom2.toLM_zero, LinearMap.zero_apply, map_zero]
        · rw [fullCoordSplitEquiv_symm_snd_3 R (((a, 0), 0), 0) m hm3]
          change singleV R (graphRaw R j) m.1.src ((0 : AHom R i j m s).toLM (x m.1.tgt)) = 0
          rw [Hom2.toLM_zero, LinearMap.zero_apply, map_zero]
      have hd0 := p1AVal_d_n_eq_zero R f hNAB l
      change Hom2.ofLM _ ((evalV R (graphRaw R j) l.1.1.src).comp
        ((p1AVal (p1VarD f) (pA R (withPin := false) l.1.1 l.1.2)).comp
          (singleV R (graphRaw R i) l.1.1.tgt))) = 0
      rw [hd0, LinearMap.zero_comp, LinearMap.comp_zero, Hom2.ofLM_zero])

/-- Subcomplex `F` (`ι, rel5, rel6, rel7`). -/
def fComplex (i j : ℕ) : GradedComplex R :=
  ⟨LayerFX R i j, (splitN R i j).dA, (splitN R i j).hdA⟩

/-- Quotient complex `N` (`ν, rel3`). -/
def nComplex (i j : ℕ) : GradedComplex R :=
  ⟨LayerNX R i j, (splitN R i j).dB, (splitN R i j).hdB⟩

/-- The twist `G → FN` has zero `N`-component (because `ν` acts by `0` on `L_i, L_j`). -/
lemma twistG_snd_eq_zero (i j : ℕ) (s : ℤ) (g : LayerGX R i j s) :
    ((splitG R i j).δ s g).2 = 0 := by
  funext l
  set f : P1Var0 R i j s :=
    ((p1VarCoordEquiv R i j s).trans (fullCoordSplitEquiv R i j s)).symm (((0, 0), g), 0)
  have hNAB : ∀ m : P1Label0, labelLayer m.1 = 1 ∨ labelLayer m.1 = 3 →
      ∀ x, p1AVal f (pA R (withPin := false) m.1 m.2) x = 0 := by
    intro m hm x
    change p1AVal (coordToP1Var R i j s ((fullCoordSplitEquiv R i j s).symm (((0, 0), g), 0)))
      (pA R (withPin := false) m.1 m.2) x = 0
    rw [p1AVal_coordToP1Var]
    rcases hm with hm1 | hm3
    · rw [fullCoordSplitEquiv_symm_snd_1 R (((0, 0), g), 0) m hm1]
      change singleV R (graphRaw R j) m.1.src ((0 : AHom R i j m s).toLM (x m.1.tgt)) = 0
      rw [Hom2.toLM_zero, LinearMap.zero_apply, map_zero]
    · rw [fullCoordSplitEquiv_symm_snd_3 R (((0, 0), g), 0) m hm3]
      change singleV R (graphRaw R j) m.1.src ((0 : AHom R i j m s).toLM (x m.1.tgt)) = 0
      rw [Hom2.toLM_zero, LinearMap.zero_apply, map_zero]
  have hd0 := p1AVal_d_n_eq_zero R f hNAB l
  change Hom2.ofLM _ ((evalV R (graphRaw R j) l.1.1.src).comp
    ((p1AVal (p1VarD f) (pA R (withPin := false) l.1.1 l.1.2)).comp
      (singleV R (graphRaw R i) l.1.1.tgt))) = 0
  rw [hd0, LinearMap.zero_comp, LinearMap.comp_zero, Hom2.ofLM_zero]

end VarComplex

end IntegralARC.ProjectiveLine
