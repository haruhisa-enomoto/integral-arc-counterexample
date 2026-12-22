/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.KronRHom

/-!
# Layer 2 (`gComplex`) structural decomposition and `𝒪(2)` contractions (`GraphHomGParts`)

This module performs the first half of the Layer 2 (`gComplex R i j`) contraction over an
arbitrary commutative ring `R`:

1. **Uniform `KronKind` coordinate API (`hom2KronEquiv`, `leftSymKronSDR`, `hom2SplitDom/Cod`)**:
   identifies all `Hom2` spaces between `P_n`, `P_n'`, `𝒪(2)`, `R`, `Q_n` uniformly with
   `KronKind`-indexed matrix spaces, avoiding `4 × 4` case splits on `i, j`.
2. **Splitting `e := g - t` and contracting `(Δ := v_5 - v_4, t)`**:
   `gComplex R i j ≃ gCoreComplex R i j ⊕ singleComplex 1 R` (zero twist) and
   `gCoreComplex R i j` strongly deformation retracts onto `gNoTComplex R i j` (`v_4 = v_5 = u, t = 0`).
3. **Exact `𝒪(2)` direct-sum decomposition of `gNoTComplex R i j`**:
   along `R_n = P_n' ⊕ 𝒪(2)` at vertices `2, 3`, `gNoTComplex` decomposes as an exact direct sum
   `gOcodComplex ⊕ gOdomComplex ⊕ gRestComplex`, where `gRestComplex` splits into subcomplex
   `gOOComplex` and quotient `gCorePComplex`.
4. **Contractions of `gOcodComplex`, `gOdomComplex`, and `gOOComplex` to `0`**:
   yielding `gToCorePSDR` from `gComplex R i j` to `gCorePComplex R i j ⊕ singleComplex 1 R`,
   together with explicit homotopy formulas on `rel2_O` for the `AB → G → F` perturbation term.
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra DifferentialGraded
open scoped BigOperators

section LayerGParts

variable (R : Type) [CommRing R]

private lemma dif_tG {α : Sort*} {p : Prop} [Decidable p] (h : p) {a : p → α} {b : ¬ p → α} :
    (if hp : p then a hp else b hp) = a h := by split_ifs; rfl

private lemma dif_fG {α : Sort*} {p : Prop} [Decidable p] (h : ¬ p) {a : p → α} {b : ¬ p → α} :
    (if hp : p then a hp else b hp) = b h := by split_ifs; rfl

/-! ## Section 1: Uniform `KronKind` <-> `Hom2` API and `leftSymKronSDR` -/

section KronHom2API

namespace KronKind

/-- Degree-0 dimension at target vertex (`0` for `P`, `2` for `R`, `6` for `Q`). -/
@[reducible] def tgtDim0 : KronKind → ℕ
  | .poly a => a
  | .dual _ => 0

/-- Degree-1 dimension at target vertex. -/
@[reducible] def tgtDim1 : KronKind → ℕ
  | .poly _ => 0
  | .dual m => m + 1

/-- Degree-0 dimension at source vertex (`1` for `P`, `3` for `R`, `7` for `Q`). -/
@[reducible] def srcDim0 : KronKind → ℕ
  | .poly a => a + 1
  | .dual _ => 0

/-- Degree-1 dimension at source vertex. -/
@[reducible] def srcDim1 : KronKind → ℕ
  | .poly _ => 0
  | .dual m => m

/-- Degree-0 dimension for a uniform `(K, a)` pair (`a` if `poly`, `0` if `dual`). -/
@[reducible] def deg0Dim (K : KronKind) (a : ℕ) : ℕ :=
  match K with | .poly _ => a | .dual _ => 0

/-- Degree-1 dimension for a uniform `(K, a)` pair (`0` if `poly`, `a` if `dual`). -/
@[reducible] def deg1Dim (K : KronKind) (a : ℕ) : ℕ :=
  match K with | .poly _ => 0 | .dual _ => a

end KronKind

/-- Uniform linear equivalence identifying `Hom2` between any two single-degree `KronKind` spaces
with `PLift (d = K2.deg - K1.deg) → Fin a → Fin b → R`. -/
def hom2KronEquiv (K1 K2 : KronKind) (a b : ℕ) (d : ℤ) :
    Hom2 R (K1.deg0Dim a) (K1.deg1Dim a) (K2.deg0Dim b) (K2.deg1Dim b) d ≃ₗ[R]
      (PLift (d = K2.deg - K1.deg) → Fin a → Fin b → R) :=
  match K1, K2 with
  | .poly _, .poly _ =>
    { toFun := fun f h ↦ finLinEquiv R a (Fin b → R) (f.f00 ⟨by have := h.down; dsimp [KronKind.deg] at this; omega⟩)
      invFun := fun g ↦
        { f00 := fun h ↦ (finLinEquiv R a (Fin b → R)).symm (g ⟨by have := h.down; dsimp [KronKind.deg]; omega⟩)
          f11 := fun _ ↦ 0
          f01 := fun _ ↦ 0
          f10 := fun _ ↦ 0 }
      left_inv := fun f ↦ Hom2.ext
        (funext fun h ↦ (finLinEquiv R a (Fin b → R)).symm_apply_apply _)
        (funext fun _ ↦ LinearMap.ext fun _ ↦ funext fun k ↦ k.elim0)
        (funext fun _ ↦ LinearMap.ext fun _ ↦ funext fun k ↦ k.elim0)
        (funext fun _ ↦ LinearMap.ext fun v ↦ by
          have hv : v = 0 := funext fun k ↦ k.elim0; rw [hv, map_zero]; exact (map_zero _).symm)
      right_inv := fun g ↦ funext fun h ↦ (finLinEquiv R a (Fin b → R)).apply_symm_apply _
      map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _
      map_smul' := fun c f ↦ funext fun h ↦ by
        simp only [RingHom.id_apply, Pi.smul_apply, Hom2.smul_f00]
        exact map_smul (finLinEquiv R a (Fin b → R)) c _ }
  | .dual _, .poly _ =>
    { toFun := fun f h ↦ finLinEquiv R a (Fin b → R) (f.f10 ⟨by have := h.down; dsimp [KronKind.deg] at this; omega⟩)
      invFun := fun g ↦
        { f00 := fun _ ↦ 0
          f11 := fun _ ↦ 0
          f01 := fun _ ↦ 0
          f10 := fun h ↦ (finLinEquiv R a (Fin b → R)).symm (g ⟨by have := h.down; dsimp [KronKind.deg]; omega⟩) }
      left_inv := fun f ↦ Hom2.ext
        (funext fun _ ↦ LinearMap.ext fun v ↦ by
          have hv : v = 0 := funext fun k ↦ k.elim0; rw [hv, map_zero]; exact (map_zero _).symm)
        (funext fun _ ↦ LinearMap.ext fun _ ↦ funext fun k ↦ k.elim0)
        (funext fun _ ↦ LinearMap.ext fun _ ↦ funext fun k ↦ k.elim0)
        (funext fun h ↦ (finLinEquiv R a (Fin b → R)).symm_apply_apply _)
      right_inv := fun g ↦ funext fun h ↦ (finLinEquiv R a (Fin b → R)).apply_symm_apply _
      map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _
      map_smul' := fun c f ↦ funext fun h ↦ by
        simp only [RingHom.id_apply, Pi.smul_apply, Hom2.smul_f10]
        exact map_smul (finLinEquiv R a (Fin b → R)) c _ }
  | .poly _, .dual _ =>
    { toFun := fun f h ↦ finLinEquiv R a (Fin b → R) (f.f01 ⟨by have := h.down; dsimp [KronKind.deg] at this; omega⟩)
      invFun := fun g ↦
        { f00 := fun _ ↦ 0
          f11 := fun _ ↦ 0
          f01 := fun h ↦ (finLinEquiv R a (Fin b → R)).symm (g ⟨by have := h.down; dsimp [KronKind.deg]; omega⟩)
          f10 := fun _ ↦ 0 }
      left_inv := fun f ↦ Hom2.ext
        (funext fun _ ↦ LinearMap.ext fun _ ↦ funext fun k ↦ k.elim0)
        (funext fun _ ↦ LinearMap.ext fun v ↦ by
          have hv : v = 0 := funext fun k ↦ k.elim0; rw [hv, map_zero]; exact (map_zero _).symm)
        (funext fun h ↦ (finLinEquiv R a (Fin b → R)).symm_apply_apply _)
        (funext fun _ ↦ LinearMap.ext fun _ ↦ funext fun k ↦ k.elim0)
      right_inv := fun g ↦ funext fun h ↦ (finLinEquiv R a (Fin b → R)).apply_symm_apply _
      map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _
      map_smul' := fun c f ↦ funext fun h ↦ by
        simp only [RingHom.id_apply, Pi.smul_apply, Hom2.smul_f01]
        exact map_smul (finLinEquiv R a (Fin b → R)) c _ }
  | .dual _, .dual _ =>
    { toFun := fun f h ↦ finLinEquiv R a (Fin b → R) (f.f11 ⟨by have := h.down; dsimp [KronKind.deg] at this; omega⟩)
      invFun := fun g ↦
        { f00 := fun _ ↦ 0
          f11 := fun h ↦ (finLinEquiv R a (Fin b → R)).symm (g ⟨by have := h.down; dsimp [KronKind.deg]; omega⟩)
          f01 := fun _ ↦ 0
          f10 := fun _ ↦ 0 }
      left_inv := fun f ↦ Hom2.ext
        (funext fun _ ↦ LinearMap.ext fun _ ↦ funext fun k ↦ k.elim0)
        (funext fun h ↦ (finLinEquiv R a (Fin b → R)).symm_apply_apply _)
        (funext fun _ ↦ LinearMap.ext fun v ↦ by
          have hv : v = 0 := funext fun k ↦ k.elim0; rw [hv, map_zero]; exact (map_zero _).symm)
        (funext fun _ ↦ LinearMap.ext fun _ ↦ funext fun k ↦ k.elim0)
      right_inv := fun g ↦ funext fun h ↦ (finLinEquiv R a (Fin b → R)).apply_symm_apply _
      map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _
      map_smul' := fun c f ↦ funext fun h ↦ by
        simp only [RingHom.id_apply, Pi.smul_apply, Hom2.smul_f11]
        exact map_smul (finLinEquiv R a (Fin b → R)) c _ }

/-- Uniform splitting of `Fin (m + k) → R` into `(Fin m → R) × (Fin k → R)`. -/
def finSplitEquiv (m k : ℕ) : (Fin (m + k) → R) ≃ₗ[R] (Fin m → R) × (Fin k → R) where
  toFun v := (fun i ↦ v ⟨i.1, by omega⟩, fun j ↦ v ⟨m + j.1, by omega⟩)
  invFun p t := if h : t.1 < m then p.1 ⟨t.1, h⟩ else p.2 ⟨t.1 - m, by omega⟩
  left_inv v := funext fun t ↦ by
    dsimp only; by_cases h : t.1 < m
    · rw [dif_tG h]
    · rw [dif_fG h]; exact congrArg v (Fin.ext (by dsimp; omega))
  right_inv p := Prod.ext
    (funext fun i ↦ by dsimp only; rw [dif_tG i.2])
    (funext fun j ↦ by
      dsimp only; have h : ¬ (m + j.1 < m) := by omega
      rw [dif_fG h]; exact congrArg p.2 (Fin.ext (by simp)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Split the degree-0 domain `Fin (a0 + c) → R` of `Hom2` into `(a0, a1)` and `(c, 0)`. -/
def hom2SplitDom0 (a0 c a1 b0 b1 : ℕ) (d : ℤ) :
    Hom2 R (a0 + c) a1 b0 b1 d ≃ₗ[R] Hom2 R a0 a1 b0 b1 d × Hom2 R c 0 b0 b1 d where
  toFun f :=
    ({ f00 := fun h ↦ (f.f00 h).comp ((finSplitEquiv R a0 c).symm.toLinearMap.comp (LinearMap.inl R _ _))
       f11 := f.f11
       f01 := fun h ↦ (f.f01 h).comp ((finSplitEquiv R a0 c).symm.toLinearMap.comp (LinearMap.inl R _ _))
       f10 := f.f10 },
     { f00 := fun h ↦ (f.f00 h).comp ((finSplitEquiv R a0 c).symm.toLinearMap.comp (LinearMap.inr R _ _))
       f11 := fun _ ↦ 0
       f01 := fun h ↦ (f.f01 h).comp ((finSplitEquiv R a0 c).symm.toLinearMap.comp (LinearMap.inr R _ _))
       f10 := fun _ ↦ 0 })
  invFun p :=
    { f00 := fun h ↦ (p.1.f00 h).comp ((LinearMap.fst R _ _).comp (finSplitEquiv R a0 c).toLinearMap) +
        (p.2.f00 h).comp ((LinearMap.snd R _ _).comp (finSplitEquiv R a0 c).toLinearMap)
      f11 := p.1.f11
      f01 := fun h ↦ (p.1.f01 h).comp ((LinearMap.fst R _ _).comp (finSplitEquiv R a0 c).toLinearMap) +
        (p.2.f01 h).comp ((LinearMap.snd R _ _).comp (finSplitEquiv R a0 c).toLinearMap)
      f10 := p.1.f10 }
  left_inv f := Hom2.ext
    (funext fun h ↦ LinearMap.ext fun v ↦ by
      change f.f00 h ((finSplitEquiv R a0 c).symm ((finSplitEquiv R a0 c v).1, 0)) +
        f.f00 h ((finSplitEquiv R a0 c).symm (0, (finSplitEquiv R a0 c v).2)) = f.f00 h v
      rw [← map_add, ← map_add]
      have hp : ((finSplitEquiv R a0 c v).1, (0 : Fin c → R)) + (0, (finSplitEquiv R a0 c v).2) =
          finSplitEquiv R a0 c v := Prod.ext (add_zero _) (zero_add _)
      rw [hp, (finSplitEquiv R a0 c).symm_apply_apply])
    rfl
    (funext fun h ↦ LinearMap.ext fun v ↦ by
      change f.f01 h ((finSplitEquiv R a0 c).symm ((finSplitEquiv R a0 c v).1, 0)) +
        f.f01 h ((finSplitEquiv R a0 c).symm (0, (finSplitEquiv R a0 c v).2)) = f.f01 h v
      rw [← map_add, ← map_add]
      have hp : ((finSplitEquiv R a0 c v).1, (0 : Fin c → R)) + (0, (finSplitEquiv R a0 c v).2) =
          finSplitEquiv R a0 c v := Prod.ext (add_zero _) (zero_add _)
      rw [hp, (finSplitEquiv R a0 c).symm_apply_apply])
    rfl
  right_inv p := Prod.ext
    (Hom2.ext
      (funext fun h ↦ LinearMap.ext fun v ↦ by
        change p.1.f00 h (finSplitEquiv R a0 c ((finSplitEquiv R a0 c).symm (v, 0))).1 +
          p.2.f00 h (finSplitEquiv R a0 c ((finSplitEquiv R a0 c).symm (v, 0))).2 = p.1.f00 h v
        rw [(finSplitEquiv R a0 c).apply_symm_apply, map_zero, add_zero])
      rfl
      (funext fun h ↦ LinearMap.ext fun v ↦ by
        change p.1.f01 h (finSplitEquiv R a0 c ((finSplitEquiv R a0 c).symm (v, 0))).1 +
          p.2.f01 h (finSplitEquiv R a0 c ((finSplitEquiv R a0 c).symm (v, 0))).2 = p.1.f01 h v
        rw [(finSplitEquiv R a0 c).apply_symm_apply, map_zero, add_zero])
      rfl)
    (Hom2.ext
      (funext fun h ↦ LinearMap.ext fun v ↦ by
        change p.1.f00 h (finSplitEquiv R a0 c ((finSplitEquiv R a0 c).symm (0, v))).1 +
          p.2.f00 h (finSplitEquiv R a0 c ((finSplitEquiv R a0 c).symm (0, v))).2 = p.2.f00 h v
        rw [(finSplitEquiv R a0 c).apply_symm_apply, map_zero, zero_add])
      (funext fun _ ↦ LinearMap.ext fun v ↦ by
        have hv : v = 0 := funext fun k ↦ k.elim0; rw [hv, map_zero]; exact (map_zero _).symm)
      (funext fun h ↦ LinearMap.ext fun v ↦ by
        change p.1.f01 h (finSplitEquiv R a0 c ((finSplitEquiv R a0 c).symm (0, v))).1 +
          p.2.f01 h (finSplitEquiv R a0 c ((finSplitEquiv R a0 c).symm (0, v))).2 = p.2.f01 h v
        rw [(finSplitEquiv R a0 c).apply_symm_apply, map_zero, zero_add])
      (funext fun _ ↦ LinearMap.ext fun v ↦ by
        have hv : v = 0 := funext fun k ↦ k.elim0; rw [hv, map_zero]; exact (map_zero _).symm))
  map_add' _ _ := Prod.ext (Hom2.ext rfl rfl rfl rfl) (Hom2.ext rfl (funext fun _ ↦ (add_zero 0).symm) rfl (funext fun _ ↦ (add_zero 0).symm))
  map_smul' c _ := Prod.ext (Hom2.ext rfl rfl rfl rfl) (Hom2.ext rfl (funext fun _ ↦ (smul_zero c).symm) rfl (funext fun _ ↦ (smul_zero c).symm))

/-- Split the degree-0 codomain `Fin (b0 + c) → R` of `Hom2` into `(b0, b1)` and `(c, 0)`. -/
def hom2SplitCod0 (a0 a1 b0 c b1 : ℕ) (d : ℤ) :
    Hom2 R a0 a1 (b0 + c) b1 d ≃ₗ[R] Hom2 R a0 a1 b0 b1 d × Hom2 R a0 a1 c 0 d where
  toFun f :=
    ({ f00 := fun h ↦ ((LinearMap.fst R _ _).comp (finSplitEquiv R b0 c).toLinearMap).comp (f.f00 h)
       f11 := f.f11
       f01 := f.f01
       f10 := fun h ↦ ((LinearMap.fst R _ _).comp (finSplitEquiv R b0 c).toLinearMap).comp (f.f10 h) },
     { f00 := fun h ↦ ((LinearMap.snd R _ _).comp (finSplitEquiv R b0 c).toLinearMap).comp (f.f00 h)
       f11 := fun _ ↦ 0
       f01 := fun _ ↦ 0
       f10 := fun h ↦ ((LinearMap.snd R _ _).comp (finSplitEquiv R b0 c).toLinearMap).comp (f.f10 h) })
  invFun p :=
    { f00 := fun h ↦ (finSplitEquiv R b0 c).symm.toLinearMap.comp ((p.1.f00 h).prod (p.2.f00 h))
      f11 := p.1.f11
      f01 := p.1.f01
      f10 := fun h ↦ (finSplitEquiv R b0 c).symm.toLinearMap.comp ((p.1.f10 h).prod (p.2.f10 h)) }
  left_inv f := Hom2.ext
    (funext fun h ↦ LinearMap.ext fun v ↦ (finSplitEquiv R b0 c).symm_apply_apply (f.f00 h v))
    rfl rfl
    (funext fun h ↦ LinearMap.ext fun v ↦ (finSplitEquiv R b0 c).symm_apply_apply (f.f10 h v))
  right_inv p := Prod.ext
    (Hom2.ext
      (funext fun h ↦ LinearMap.ext fun v ↦
        congrArg Prod.fst ((finSplitEquiv R b0 c).apply_symm_apply (p.1.f00 h v, p.2.f00 h v)))
      rfl rfl
      (funext fun h ↦ LinearMap.ext fun v ↦
        congrArg Prod.fst ((finSplitEquiv R b0 c).apply_symm_apply (p.1.f10 h v, p.2.f10 h v))))
    (Hom2.ext
      (funext fun h ↦ LinearMap.ext fun v ↦
        congrArg Prod.snd ((finSplitEquiv R b0 c).apply_symm_apply (p.1.f00 h v, p.2.f00 h v)))
      (funext fun _ ↦ LinearMap.ext fun _ ↦ funext fun k ↦ k.elim0)
      (funext fun _ ↦ LinearMap.ext fun _ ↦ funext fun k ↦ k.elim0)
      (funext fun h ↦ LinearMap.ext fun v ↦
        congrArg Prod.snd ((finSplitEquiv R b0 c).apply_symm_apply (p.1.f10 h v, p.2.f10 h v))))
  map_add' _ _ := Prod.ext (Hom2.ext rfl rfl rfl rfl) (Hom2.ext rfl (funext fun _ ↦ (add_zero 0).symm) (funext fun _ ↦ (add_zero 0).symm) rfl)
  map_smul' c _ := Prod.ext (Hom2.ext rfl rfl rfl rfl) (Hom2.ext rfl (funext fun _ ↦ (smul_zero c).symm) (funext fun _ ↦ (smul_zero c).symm) rfl)

/-- Uniform left-symmetric Kronecker operator on any `KronKind`:
- For `K = .poly b`: `leftSymPolyOp R R a b` (`Fin a → Fin (b + 1) → R →ₗ Fin (a + 1) → Fin b → R`).
- For `K = .dual m`: `leftSymDualOp R R a m` (`Fin a → Fin m → R →ₗ Fin (a + 1) → Fin (m + 1) → R`). -/
def leftSymKronOp (a : ℕ) : (K : KronKind) →
    (Fin a → Fin K.dimSrc → R) →ₗ[R] (Fin (a + 1) → Fin K.dimTgt → R)
  | .poly b => leftSymPolyOp R R a b
  | .dual m => leftSymDualOp R R a m

/-- Uniform SDR for `twoTermComplex (q - K.deg) (leftSymKronOp R a K)` when `K.grade ≤ a`,
retracting onto `singleComplex q (Fin ((a : ℤ) - K.grade).toNat → R)`. -/
def leftSymKronSDR (q : ℤ) (a : ℕ) (K : KronKind) (hle : K.grade ≤ a) :
    SDR (SDR.twoTermComplex (R := R) (q - K.deg) (leftSymKronOp R a K))
      (SDR.singleComplex (R := R) q (Fin ((a : ℤ) - K.grade).toNat → R)) :=
  match K, hle with
  | .poly b, hle =>
    have hba : b ≤ a := by dsimp [KronKind.grade] at hle; omega
    let iso : GradedIso (SDR.twoTermComplex (R := R) (q - 0) (leftSymKronOp R a (.poly b)))
        (SDR.twoTermComplex (R := R) q (leftSymPolyOp R R a b)) :=
      { e := fun _ ↦
          { toFun := fun p ↦ (fun h ↦ p.1 ⟨by have := h.down; omega⟩, fun h ↦ p.2 ⟨by have := h.down; omega⟩)
            invFun := fun p ↦ (fun h ↦ p.1 ⟨by have := h.down; omega⟩, fun h ↦ p.2 ⟨by have := h.down; omega⟩)
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        comm := fun _ _ ↦ rfl }
    ((SDR.ofIso iso).trans (leftSymPolySDR R R q a b hba)).trans
      (SDR.ofIso (singleComplexIso q (finFunCongr R R (by dsimp [KronKind.grade]; omega))))
  | .dual m, _ =>
    let e0 : (Fin (a + m + 1) → R) ≃ₗ[R] (Fin ((a : ℤ) - (KronKind.dual m).grade).toNat → R) :=
      finFunCongr R R (by dsimp [KronKind.grade]; omega)
    let eCast : GradedIso (SDR.singleComplex (R := R) (q - 1 + 1) (Fin (a + m + 1) → R))
        (SDR.singleComplex (R := R) q (Fin ((a : ℤ) - (KronKind.dual m).grade).toNat → R)) :=
      { e := fun _ ↦
          { toFun := fun f h ↦ e0 (f ⟨by have := h.down; omega⟩)
            invFun := fun g h ↦ e0.symm (g ⟨by have := h.down; omega⟩)
            left_inv := fun _ ↦ funext fun _ ↦ e0.symm_apply_apply _
            right_inv := fun _ ↦ funext fun _ ↦ e0.apply_symm_apply _
            map_add' := fun _ _ ↦ funext fun _ ↦ map_add e0 _ _
            map_smul' := fun _ _ ↦ funext fun _ ↦ map_smul e0 _ _ }
        comm := fun _ _ ↦ funext fun _ ↦ (map_zero e0).symm }
    (leftSymDualSDR R R (q - 1) a m).trans (SDR.ofIso eCast)

/-- Embed an element of `LayerGX` into `P1Var0` (zero on layers `0, 1, 3`). -/
def layerGToP1Var (i j : ℕ) (s : ℤ) (x : LayerGX R i j s) : P1Var0 R i j s :=
  ((p1VarCoordEquiv R i j s).trans (fullCoordSplitEquiv R i j s)).symm (((0, 0), x), 0)

lemma p1VVal_layerGToP1Var {i j : ℕ} {s : ℤ} (x : LayerGX R i j s)
    (v : (graphRaw R i).Carrier) (w : Fin 8) :
    p1VVal (layerGToP1Var R i j s x) v w = (x.1 w).toLM (v w) := by
  change p1VVal (coordToP1Var R i j s ((fullCoordSplitEquiv R i j s).symm (((0, 0), x), 0))) v w = _
  rw [p1VVal_coordToP1Var]; rfl

lemma p1AVal_layerGToP1Var_of_layer2 {i j : ℕ} {s : ℤ} (x : LayerGX R i j s)
    (l : P1Label0) (hl2 : labelLayer l.1 = 2) (v : (graphRaw R i).Carrier) :
    p1AVal (layerGToP1Var R i j s x) (pA R (withPin := false) l.1 l.2) v =
      singleV R (graphRaw R j) l.1.src ((x.2 ⟨l, hl2⟩).toLM (v l.1.tgt)) := by
  change p1AVal (coordToP1Var R i j s ((fullCoordSplitEquiv R i j s).symm (((0, 0), x), 0)))
    (pA R (withPin := false) l.1 l.2) v = _
  rw [p1AVal_coordToP1Var, fullCoordSplitEquiv_symm_snd_2 R (((0, 0), x), 0) l hl2]

lemma p1AVal_layerGToP1Var_of_ne2 {i j : ℕ} {s : ℤ} (x : LayerGX R i j s)
    (l : P1Label0) (hl2 : labelLayer l.1 ≠ 2) (v : (graphRaw R i).Carrier) :
    p1AVal (layerGToP1Var R i j s x) (pA R (withPin := false) l.1 l.2) v = 0 := by
  change p1AVal (coordToP1Var R i j s ((fullCoordSplitEquiv R i j s).symm (((0, 0), x), 0)))
    (pA R (withPin := false) l.1 l.2) v = 0
  rw [p1AVal_coordToP1Var]
  by_cases h0 : labelLayer l.1 = 0
  · rw [fullCoordSplitEquiv_symm_snd_0 R (((0, 0), x), 0) l h0]
    change singleV R (graphRaw R j) l.1.src ((0 : AHom R i j l s).toLM (v l.1.tgt)) = 0
    rw [Hom2.toLM_zero, LinearMap.zero_apply, map_zero]
  · by_cases h1 : labelLayer l.1 = 1
    · rw [fullCoordSplitEquiv_symm_snd_1 R (((0, 0), x), 0) l h1]
      change singleV R (graphRaw R j) l.1.src ((0 : AHom R i j l s).toLM (v l.1.tgt)) = 0
      rw [Hom2.toLM_zero, LinearMap.zero_apply, map_zero]
    · have h3 : labelLayer l.1 = 3 := by have := (labelLayer l.1).2; omega
      rw [fullCoordSplitEquiv_symm_snd_3 R (((0, 0), x), 0) l h3]
      change singleV R (graphRaw R j) l.1.src ((0 : AHom R i j l s).toLM (v l.1.tgt)) = 0
      rw [Hom2.toLM_zero, LinearMap.zero_apply, map_zero]

lemma p1VarD_coord_layerG_vertex {i j : ℕ} {s : ℤ} (x : LayerGX R i j s) (w : Fin 8) :
    ((gComplex R i j).d s x).1 w = 0 := by
  change Hom2.ofLM (s + 1) ((evalV R (graphRaw R j) w).comp
    ((p1VVal (p1VarD (layerGToP1Var R i j s x))).comp (singleV R (graphRaw R i) w))) = 0
  rw [p1VVal_d, LinearMap.zero_comp, LinearMap.comp_zero, Hom2.ofLM_zero]

end KronHom2API

/-! ## Section 2: Splitting `e := g - t` and contracting `(Δ := v_5 - v_4, t)` -/

section SplitEAndContractT

/-- Non-`g` Layer 2 labels (`LabelG` minus `.g`). -/
abbrev LabelGCore : Type := { l : LabelG // l.1.1 ≠ .g }

/-- Carrier of `gCoreComplex`: all 8 vertices + all Layer 2 arrows except `g`. -/
abbrev GCoreX (i j : ℕ) (s : ℤ) : Type :=
  (∀ w : Fin 8, VHom R i j w s) × (∀ l : LabelGCore, AHom R i j l.1.1 s)

/-- Equivalence identifying `AHom R i j ⟨.g, rfl⟩ s` with `(SDR.singleComplex 1 R).X s`
(`PLift (s = 1) → R`). -/
def gArrowEquiv (i j : ℕ) (s : ℤ) :
    AHom R i j ⟨.g, rfl⟩ s ≃ₗ[R] (SDR.singleComplex (R := R) 1 R).X s :=
  (hom2Pure0Equiv R 1 1 ((P1Label.g).deg + (s - 1))).trans
    { toFun := fun g h ↦ g ⟨by have := h.down; dsimp [P1Label.deg]; omega⟩ 0 0
      invFun := fun r h _ _ ↦ r ⟨by have := h.down; dsimp [P1Label.deg] at this; omega⟩
      left_inv := fun g ↦ funext fun h ↦ funext fun a ↦ funext fun b ↦ by
        fin_cases a; fin_cases b; rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- Change of coordinates on `LayerGX`: `(v, a) ↦ ((v, a|_{≠ g}), e := g - t)`. -/
def layerGSplitEEquiv (i j : ℕ) (s : ℤ) :
    LayerGX R i j s ≃ₗ[R] GCoreX R i j s × (SDR.singleComplex (R := R) 1 R).X s where
  toFun x :=
    ((x.1, fun l ↦ x.2 l.1),
     gArrowEquiv R i j s (x.2 ⟨⟨.g, rfl⟩, rfl⟩ - x.2 ⟨⟨.t, rfl⟩, rfl⟩))
  invFun p :=
    (p.1.1, fun l ↦
      if hg : l.1.1 = .g then
        have hl : l = ⟨⟨.g, rfl⟩, rfl⟩ := Subtype.ext (Subtype.ext hg)
        hl ▸ (p.1.2 ⟨⟨⟨.t, rfl⟩, rfl⟩, by decide⟩ + (gArrowEquiv R i j s).symm p.2)
      else p.1.2 ⟨l, hg⟩)
  left_inv x := Prod.ext rfl (funext fun l ↦ by
    dsimp only
    by_cases hg : l.1.1 = .g
    · rw [dif_tG hg]
      have hl : l = ⟨⟨.g, rfl⟩, rfl⟩ := Subtype.ext (Subtype.ext hg)
      subst hl
      change x.2 ⟨⟨.t, rfl⟩, rfl⟩ + (gArrowEquiv R i j s).symm
        (gArrowEquiv R i j s (x.2 ⟨⟨.g, rfl⟩, rfl⟩ - x.2 ⟨⟨.t, rfl⟩, rfl⟩)) = x.2 ⟨⟨.g, rfl⟩, rfl⟩
      rw [(gArrowEquiv R i j s).symm_apply_apply]; abel
    · rw [dif_fG hg])
  right_inv p := Prod.ext
    (Prod.ext rfl (funext fun l ↦ by dsimp only; rw [dif_fG l.2]))
    (by
      dsimp only
      have hgt : (⟨⟨.g, rfl⟩, rfl⟩ : LabelG).1.1 = .g := rfl
      have hnt : (⟨⟨.t, rfl⟩, rfl⟩ : LabelG).1.1 ≠ .g := by decide
      rw [dif_tG hgt, dif_fG hnt]
      change gArrowEquiv R i j s ((p.1.2 ⟨⟨⟨.t, rfl⟩, rfl⟩, hnt⟩ + (gArrowEquiv R i j s).symm p.2) -
        p.1.2 ⟨⟨⟨.t, rfl⟩, rfl⟩, hnt⟩) = p.2
      rw [add_sub_cancel_left, (gArrowEquiv R i j s).apply_symm_apply])
  map_add' x y := Prod.ext rfl (by
    dsimp only [Prod.snd_add, Pi.add_apply]
    rw [← map_add]; congr 1; abel)
  map_smul' c x := Prod.ext rfl (by
    dsimp only [RingHom.id_apply, Prod.smul_snd, Pi.smul_apply]
    rw [← map_smul]; congr 1; exact (smul_sub c _ _).symm)

/-- Key fact 1: for ANY `x : LayerGX R i j s`, `(gComplex.d s x)` has IDENTICAL values on `g` and `t`! -/
lemma gComplex_d_g_eq_t (i j : ℕ) (s : ℤ) (x : LayerGX R i j s) :
    ((gComplex R i j).d s x).2 ⟨⟨.g, rfl⟩, rfl⟩ = ((gComplex R i j).d s x).2 ⟨⟨.t, rfl⟩, rfl⟩ := by
  set f := layerGToP1Var R i j s x
  have hval : p1AVal (p1VarD f) (pA R (withPin := false) .g rfl) =
      p1AVal (p1VarD f) (pA R (withPin := false) .t rfl) := by
    apply LinearMap.ext; intro v
    let v0 : (graphRaw R i).Carrier := fun w ↦ ((v w).1, 0)
    let v1 : (graphRaw R i).Carrier := fun w ↦ (0, (v w).2)
    have hv0 : v0 ∈ (graphRaw R i).degSub 0 := fun _ ↦ rfl
    have hv1 : v1 ∈ (graphRaw R i).degSub 1 := fun _ ↦ rfl
    have hsplit : v = v0 + v1 := funext fun _ ↦ Prod.ext (add_zero _).symm (zero_add _).symm
    have hact_eq : ∀ (n : ℕ), (graphRaw R n).labelEnd .g = (graphRaw R n).labelEnd .t := fun _ ↦ rfl
    have hbd_g : liftDerivation R (p1DiagDeg (withPin := false)) (p1DiagBoundary R)
        (pA R (withPin := false) .g rfl) = 0 := by
      dsimp only [pA]; rw [liftDerivation_ofArrow R _ _ (fun a ↦ p1DiagBoundary_right R a)]; rfl
    have hbd_t : liftDerivation R (p1DiagDeg (withPin := false)) (p1DiagBoundary R)
        (pA R (withPin := false) .t rfl) = 0 := by
      dsimp only [pA]; rw [liftDerivation_ofArrow R _ _ (fun a ↦ p1DiagBoundary_right R a)]; rfl
    rw [hsplit, map_add, map_add]
    congr 1
    · rw [p1AVal_d f _ hv0, p1AVal_d f _ hv0, P1ZeroDiffRaw.action_pA, P1ZeroDiffRaw.action_pA,
        P1ZeroDiffRaw.action_pA, P1ZeroDiffRaw.action_pA, hact_eq j, hact_eq i, hbd_g, hbd_t]
    · rw [p1AVal_d f _ hv1, p1AVal_d f _ hv1, P1ZeroDiffRaw.action_pA, P1ZeroDiffRaw.action_pA,
        P1ZeroDiffRaw.action_pA, P1ZeroDiffRaw.action_pA, hact_eq j, hact_eq i, hbd_g, hbd_t]
  change Hom2.ofLM _ ((evalV R (graphRaw R j) 5).comp
      ((p1AVal (p1VarD f) (pA R (withPin := false) .g rfl)).comp (singleV R (graphRaw R i) 4))) =
    Hom2.ofLM _ ((evalV R (graphRaw R j) 5).comp
      ((p1AVal (p1VarD f) (pA R (withPin := false) .t rfl)).comp (singleV R (graphRaw R i) 4)))
  rw [hval]

/-- Key fact 2: `g` appears in NO Layer 2 boundary, so `(0, e)` has zero differential in `gComplex`! -/
lemma gComplex_d_of_only_g (i j : ℕ) (s : ℤ) (e : (SDR.singleComplex (R := R) 1 R).X s) :
    (gComplex R i j).d s ((layerGSplitEEquiv R i j s).symm (0, e)) = 0 := by
  set x : LayerGX R i j s := (layerGSplitEEquiv R i j s).symm (0, e)
  set f : P1Var0 R i j s := layerGToP1Var R i j s x
  have hV : p1VVal f = 0 := by
    apply LinearMap.ext; intro v; funext w
    rw [p1VVal_layerGToP1Var]
    change (0 : VHom R i j w s).toLM (v w) = 0
    rw [Hom2.toLM_zero, LinearMap.zero_apply]
  have hA0 : ∀ (l : P1Label) (hl0 : l.isPin = false), l ≠ .g →
      ∀ v, p1AVal f (pA R (withPin := false) l hl0) v = 0 := by
    intro l hl0 hng v
    by_cases hl2 : labelLayer l = 2
    · rw [p1AVal_layerGToP1Var_of_layer2 R x ⟨l, hl0⟩ hl2]
      have hx0 : x.2 ⟨⟨l, hl0⟩, hl2⟩ = 0 := by
        dsimp only [x, layerGSplitEEquiv, LinearEquiv.coe_symm_mk]
        rw [dif_fG hng]; rfl
      rw [hx0, Hom2.toLM_zero, LinearMap.zero_apply, map_zero]
    · exact p1AVal_layerGToP1Var_of_ne2 R x ⟨l, hl0⟩ hl2 v
  have hmul : ∀ {a b : pathAlgebra R (P1V false)},
      (∀ v, p1AVal f a v = 0) → (∀ v, p1AVal f b v = 0) → ∀ v, p1AVal f (a * b) v = 0 :=
    fun ha hb ↦ p1AVal_mul_zero_of_both R f ha hb
  have hdot3 : ∀ (φ ψ : Fin 3 → pathAlgebra R (P1V false)) (s_ : pathAlgebra R (P1V false)),
      (∀ k v, p1AVal f (φ k) v = 0) → (∀ v, p1AVal f s_ v = 0) → (∀ k v, p1AVal f (ψ k) v = 0) →
      ∀ v, p1AVal f (dot3 R φ s_ ψ) v = 0 :=
    fun φ ψ s_ hφ hs hψ ↦
      p1AVal_add_zero R f
        (p1AVal_add_zero R f (hmul (hmul (hφ 0) hs) (hψ 0)) (hmul (hmul (hφ 1) hs) (hψ 1)))
        (hmul (hmul (hφ 2) hs) (hψ 2))
  have htele3 : ∀ (φ : Fin 3 → pathAlgebra R (P1V false)) (φR : Fin 4 → pathAlgebra R (P1V false))
      (s_ : pathAlgebra R (P1V false))
      (ψ : Fin 3 → pathAlgebra R (P1V false)) (ψR : Fin 2 → pathAlgebra R (P1V false)),
      (∀ k v, p1AVal f (φ k) v = 0) → (∀ k v, p1AVal f (φR k) v = 0) → (∀ v, p1AVal f s_ v = 0) →
      (∀ k v, p1AVal f (ψ k) v = 0) → (∀ k v, p1AVal f (ψR k) v = 0) →
      ∀ v, p1AVal f (tele3 R φ φR s_ ψ ψR) v = 0 :=
    fun φ φR s_ ψ ψR hφ hφR hs hψ hψR ↦
      p1AVal_sub_zero R f
        (p1AVal_sub_zero R f
          (p1AVal_sub_zero R f
            (hmul (hmul (hmul (hφR 0) hs) (hψ 0)) (hA0 _ rfl (by decide)))
            (hmul (hmul (hmul (hφR 3) hs) (hψ 2)) (hA0 _ rfl (by decide))))
          (p1AVal_add_zero R f
            (hmul (hmul (hmul (hφR 1) hs) (hψ 1)) (hA0 _ rfl (by decide)))
            (hmul (hmul (hmul (hA0 _ rfl (by decide)) (hφ 0)) hs) (hψR 0))))
        (p1AVal_add_zero R f
          (hmul (hmul (hmul (hφR 2) hs) (hψ 2)) (hA0 _ rfl (by decide)))
          (hmul (hmul (hmul (hA0 _ rfl (by decide)) (hφ 1)) hs) (hψR 1)))
  have hdot4 : ∀ (φ ψ : Fin 4 → pathAlgebra R (P1V false)) (s_ : pathAlgebra R (P1V false)),
      (∀ k v, p1AVal f (φ k) v = 0) → (∀ v, p1AVal f s_ v = 0) → (∀ k v, p1AVal f (ψ k) v = 0) →
      ∀ v, p1AVal f (dot4 R φ s_ ψ) v = 0 :=
    fun φ ψ s_ hφ hs hψ ↦
      p1AVal_add_zero R f
        (p1AVal_add_zero R f
          (p1AVal_add_zero R f (hmul (hmul (hφ 0) hs) (hψ 0)) (hmul (hmul (hφ 1) hs) (hψ 1)))
          (hmul (hmul (hφ 2) hs) (hψ 2)))
        (hmul (hmul (hφ 3) hs) (hψ 3))
  have htele4 : ∀ (φ : Fin 4 → pathAlgebra R (P1V false)) (φR : Fin 5 → pathAlgebra R (P1V false))
      (s_ : pathAlgebra R (P1V false))
      (ψ : Fin 4 → pathAlgebra R (P1V false)) (ψR : Fin 3 → pathAlgebra R (P1V false)),
      (∀ k v, p1AVal f (φ k) v = 0) → (∀ k v, p1AVal f (φR k) v = 0) → (∀ v, p1AVal f s_ v = 0) →
      (∀ k v, p1AVal f (ψ k) v = 0) → (∀ k v, p1AVal f (ψR k) v = 0) →
      ∀ v, p1AVal f (tele4 R φ φR s_ ψ ψR) v = 0 :=
    fun φ φR s_ ψ ψR hφ hφR hs hψ hψR ↦
      p1AVal_sub_zero R f
        (p1AVal_sub_zero R f
          (p1AVal_sub_zero R f
            (p1AVal_sub_zero R f
              (hmul (hmul (hmul (hφR 0) hs) (hψ 0)) (hA0 _ rfl (by decide)))
              (hmul (hmul (hmul (hφR 4) hs) (hψ 3)) (hA0 _ rfl (by decide))))
            (p1AVal_add_zero R f
              (hmul (hmul (hmul (hφR 1) hs) (hψ 1)) (hA0 _ rfl (by decide)))
              (hmul (hmul (hmul (hA0 _ rfl (by decide)) (hφ 0)) hs) (hψR 0))))
          (p1AVal_add_zero R f
            (hmul (hmul (hmul (hφR 2) hs) (hψ 2)) (hA0 _ rfl (by decide)))
            (hmul (hmul (hmul (hA0 _ rfl (by decide)) (hφ 1)) hs) (hψR 1))))
        (p1AVal_add_zero R f
          (hmul (hmul (hmul (hφR 3) hs) (hψ 3)) (hA0 _ rfl (by decide)))
          (hmul (hmul (hmul (hA0 _ rfl (by decide)) (hφ 2)) hs) (hψR 2)))
  refine Prod.ext (funext fun w ↦ p1VarD_coord_layerG_vertex R x w) (funext fun ⟨⟨l, hl0⟩, hl2⟩ ↦ ?_)
  have hd0 : p1AVal (p1VarD f) (pA R (withPin := false) l hl0) = 0 := by
    apply p1AVal_d_eq_zero_of_v_and_bdry R f ⟨l, hl0⟩
    · intro v; rw [hV]; simp only [LinearMap.zero_apply, map_zero]
    · cases l with
      | kron _ _ | h1 | abv _ _ | c _ | t | g | q _ _ => exact fun v ↦ p1AVal_zero_path R f v
      | h0 =>
        exact p1AVal_sub_zero R f
          (hmul (hmul (hA0 _ rfl (by decide)) (hA0 _ rfl (by decide))) (hA0 _ rfl (by decide)))
          (hmul (hmul (hA0 _ rfl (by decide)) (hA0 _ rfl (by decide))) (hA0 _ rfl (by decide)))
      | abvR w k =>
        fin_cases w
        · fin_cases k
          · exact hmul (hA0 _ rfl (by decide)) (hA0 _ rfl (by decide))
          · exact p1AVal_sub_zero R f (hmul (hA0 _ rfl (by decide)) (hA0 _ rfl (by decide)))
              (hmul (hA0 _ rfl (by decide)) (hA0 _ rfl (by decide)))
          · exact p1AVal_sub_zero R f (hmul (hA0 _ rfl (by decide)) (hA0 _ rfl (by decide)))
              (hmul (hA0 _ rfl (by decide)) (hA0 _ rfl (by decide)))
          · exact hmul (hA0 _ rfl (by decide)) (hA0 _ rfl (by decide))
        · fin_cases k
          · exact hmul (hA0 _ rfl (by decide)) (hA0 _ rfl (by decide))
          · exact p1AVal_sub_zero R f (hmul (hA0 _ rfl (by decide)) (hA0 _ rfl (by decide)))
              (hmul (hA0 _ rfl (by decide)) (hA0 _ rfl (by decide)))
          · exact p1AVal_sub_zero R f (hmul (hA0 _ rfl (by decide)) (hA0 _ rfl (by decide)))
              (hmul (hA0 _ rfl (by decide)) (hA0 _ rfl (by decide)))
          · exact hmul (hA0 _ rfl (by decide)) (hA0 _ rfl (by decide))
        · exfalso; simp [labelLayer] at hl2
      | cR k =>
        fin_cases k
        · exact hmul (hA0 _ rfl (by decide)) (hA0 _ rfl (by decide))
        · exact p1AVal_sub_zero R f (hmul (hA0 _ rfl (by decide)) (hA0 _ rfl (by decide)))
            (hmul (hA0 _ rfl (by decide)) (hA0 _ rfl (by decide)))
        · exact p1AVal_sub_zero R f (hmul (hA0 _ rfl (by decide)) (hA0 _ rfl (by decide)))
            (hmul (hA0 _ rfl (by decide)) (hA0 _ rfl (by decide)))
        · exact p1AVal_sub_zero R f (hmul (hA0 _ rfl (by decide)) (hA0 _ rfl (by decide)))
            (hmul (hA0 _ rfl (by decide)) (hA0 _ rfl (by decide)))
        · exact hmul (hA0 _ rfl (by decide)) (hA0 _ rfl (by decide))
      | qR w k =>
        fin_cases k <;> exact p1AVal_sub_zero R f
          (hmul (hA0 _ rfl (by intro h; cases h)) (hA0 _ rfl (by intro h; cases h)))
          (hmul (hA0 _ rfl (by intro h; cases h)) (hA0 _ rfl (by intro h; cases h)))
      | rel1 k =>
        fin_cases k
        all_goals exact hmul (hmul (hA0 _ rfl (by intro h; cases h)) (hA0 _ rfl (by intro h; cases h))) (hA0 _ rfl (by intro h; cases h))
      | rel1S k =>
        fin_cases k
        · exact p1AVal_sub_zero R f (hmul (hA0 _ rfl (by intro h; cases h)) (hA0 _ rfl (by intro h; cases h)))
            (p1AVal_add_zero R f (hmul (hA0 _ rfl (by intro h; cases h)) (hA0 _ rfl (by intro h; cases h)))
              (hmul (hmul (hA0 _ rfl (by intro h; cases h)) (hA0 _ rfl (by intro h; cases h))) (hA0 _ rfl (by intro h; cases h))))
        · exact p1AVal_sub_zero R f
            (p1AVal_sub_zero R f (hmul (hA0 _ rfl (by intro h; cases h)) (hA0 _ rfl (by intro h; cases h)))
              (hmul (hA0 _ rfl (by intro h; cases h)) (hA0 _ rfl (by intro h; cases h))))
            (p1AVal_add_zero R f (p1AVal_neg_zero R f (hmul (hA0 _ rfl (by intro h; cases h)) (hA0 _ rfl (by intro h; cases h))))
              (hmul (hmul (hA0 _ rfl (by intro h; cases h)) (hA0 _ rfl (by intro h; cases h))) (hA0 _ rfl (by intro h; cases h))))
        · exact p1AVal_sub_zero R f
            (p1AVal_sub_zero R f (hmul (hA0 _ rfl (by intro h; cases h)) (hA0 _ rfl (by intro h; cases h)))
              (hmul (hA0 _ rfl (by intro h; cases h)) (hA0 _ rfl (by intro h; cases h))))
            (p1AVal_add_zero R f (p1AVal_neg_zero R f (hmul (hA0 _ rfl (by intro h; cases h)) (hA0 _ rfl (by intro h; cases h))))
              (hmul (hmul (hA0 _ rfl (by intro h; cases h)) (hA0 _ rfl (by intro h; cases h))) (hA0 _ rfl (by intro h; cases h))))
        · exact p1AVal_sub_zero R f (hmul (hA0 _ rfl (by intro h; cases h)) (hA0 _ rfl (by intro h; cases h)))
            (p1AVal_add_zero R f
              (p1AVal_add_zero R f (p1AVal_neg_zero R f (hmul (hA0 _ rfl (by intro h; cases h)) (hA0 _ rfl (by intro h; cases h))))
                (hmul (hmul (hA0 _ rfl (by intro h; cases h)) (hA0 _ rfl (by intro h; cases h))) (hA0 _ rfl (by intro h; cases h))))
              (hmul (hmul (hA0 _ rfl (by intro h; cases h)) (hA0 _ rfl (by intro h; cases h))) (hA0 _ rfl (by intro h; cases h))))
      | rel2 =>
        exact p1AVal_sub_zero R f
          (p1AVal_add_zero R f
            (hdot3 _ _ _ (fun _ ↦ hA0 _ rfl (by intro h; cases h)) (hA0 _ rfl (by intro h; cases h)) (fun _ ↦ hA0 _ rfl (by intro h; cases h)))
            (hdot3 _ _ _ (fun _ ↦ hA0 _ rfl (by intro h; cases h)) (hA0 _ rfl (by intro h; cases h)) (fun _ ↦ hA0 _ rfl (by intro h; cases h))))
          (hdot4 _ _ _ (fun _ ↦ hA0 _ rfl (by intro h; cases h)) (hA0 _ rfl (by intro h; cases h)) (fun _ ↦ hA0 _ rfl (by intro h; cases h)))
      | rel2S =>
        exact p1AVal_sub_zero R f
          (p1AVal_sub_zero R f
            (hmul (hmul (hA0 _ rfl (by intro h; cases h)) (hA0 _ rfl (by intro h; cases h))) (hA0 _ rfl (by intro h; cases h)))
            (hmul (hmul (hA0 _ rfl (by intro h; cases h)) (hA0 _ rfl (by intro h; cases h))) (hA0 _ rfl (by intro h; cases h))))
          (p1AVal_sub_zero R f
            (p1AVal_add_zero R f
              (htele3 _ _ _ _ _ (fun _ ↦ hA0 _ rfl (by intro h; cases h)) (fun _ ↦ hA0 _ rfl (by intro h; cases h))
                (hA0 _ rfl (by intro h; cases h)) (fun _ ↦ hA0 _ rfl (by intro h; cases h)) (fun _ ↦ hA0 _ rfl (by intro h; cases h)))
              (htele3 _ _ _ _ _ (fun _ ↦ hA0 _ rfl (by intro h; cases h)) (fun _ ↦ hA0 _ rfl (by intro h; cases h))
                (hA0 _ rfl (by intro h; cases h)) (fun _ ↦ hA0 _ rfl (by intro h; cases h)) (fun _ ↦ hA0 _ rfl (by intro h; cases h))))
            (htele4 _ _ _ _ _ (fun _ ↦ hA0 _ rfl (by intro h; cases h)) (fun _ ↦ hA0 _ rfl (by intro h; cases h))
              (hA0 _ rfl (by intro h; cases h)) (fun _ ↦ hA0 _ rfl (by intro h; cases h)) (fun _ ↦ hA0 _ rfl (by intro h; cases h))))
      | eta => exact absurd hl0 (by decide)
      | _ => exfalso; simp [labelLayer] at hl2
  change Hom2.ofLM _ ((evalV R (graphRaw R j) l.src).comp
    ((p1AVal (p1VarD f) (pA R (withPin := false) l hl0)).comp (singleV R (graphRaw R i) l.tgt))) = 0
  rw [hd0, LinearMap.zero_comp, LinearMap.comp_zero, Hom2.ofLM_zero]

/-- Exact split of `gComplex` into `gCoreComplex` and the direct summand `e := g - t` (`singleComplex 1 R`). -/
def splitGCoreE (i j : ℕ) :
    SDR.SplitTwist (gComplex R i j) (GCoreX R i j) (SDR.singleComplex (R := R) 1 R).X :=
  SDR.splitTwist (gComplex R i j) (GCoreX R i j) (SDR.singleComplex (R := R) 1 R).X
    (layerGSplitEEquiv R i j)
    (fun s a ↦ by
      change gArrowEquiv R i j (s + 1)
        (((gComplex R i j).d s ((layerGSplitEEquiv R i j s).symm (a, 0))).2 ⟨⟨.g, rfl⟩, rfl⟩ -
         ((gComplex R i j).d s ((layerGSplitEEquiv R i j s).symm (a, 0))).2 ⟨⟨.t, rfl⟩, rfl⟩) = 0
      rw [gComplex_d_g_eq_t, sub_self, map_zero])

/-- The `g`-free core complex of Layer 2. -/
def gCoreComplex (i j : ℕ) : GradedComplex R :=
  ⟨GCoreX R i j, (splitGCoreE R i j).dA, (splitGCoreE R i j).hdA⟩

/-- Direct-sum `GradedIso`: `gComplex R i j ≃ gCoreComplex R i j ⊕ singleComplex 1 R` (zero twist!). -/
def gSplitEIso (i j : ℕ) :
    GradedIso (gComplex R i j)
      ((gCoreComplex R i j).twist (SDR.singleComplex (R := R) 1 R)
        (fun _ ↦ 0) (fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, add_zero])) where
  e := layerGSplitEEquiv R i j
  comm s x := by
    let x' : LayerGX R i j s := x
    have hdecomp : x' = (layerGSplitEEquiv R i j s).symm ((layerGSplitEEquiv R i j s x').1, 0) +
        (layerGSplitEEquiv R i j s).symm (0, (layerGSplitEEquiv R i j s x').2) := by
      rw [← map_add]
      have hp : ((layerGSplitEEquiv R i j s x').1, (0 : (SDR.singleComplex (R := R) 1 R).X s)) +
          (0, (layerGSplitEEquiv R i j s x').2) = layerGSplitEEquiv R i j s x' :=
        Prod.ext (add_zero _) (zero_add _)
      rw [hp, (layerGSplitEEquiv R i j s).symm_apply_apply]
    refine Prod.ext ?_ ?_
    · change (splitGCoreE R i j).dA s (layerGSplitEEquiv R i j s x').1 + 0 =
        (layerGSplitEEquiv R i j (s + 1) ((gComplex R i j).d s x')).1
      rw [add_zero]
      have hd : (splitG R i j).dB s x' =
          (splitG R i j).dB s ((layerGSplitEEquiv R i j s).symm ((layerGSplitEEquiv R i j s x').1, 0)) := by
        conv_lhs => rw [hdecomp]
        rw [map_add]
        have hg0 : (splitG R i j).dB s ((layerGSplitEEquiv R i j s).symm (0, (layerGSplitEEquiv R i j s x').2)) = 0 :=
          gComplex_d_of_only_g R i j s _
        rw [hg0, add_zero]
      change (splitGCoreE R i j).dA s (layerGSplitEEquiv R i j s x').1 =
        (layerGSplitEEquiv R i j (s + 1) ((splitG R i j).dB s x')).1
      rw [hd]; rfl
    · change (0 : (SDR.singleComplex (R := R) 1 R).X (s + 1)) =
        gArrowEquiv R i j (s + 1)
          (((gComplex R i j).d s x').2 ⟨⟨.g, rfl⟩, rfl⟩ - ((gComplex R i j).d s x').2 ⟨⟨.t, rfl⟩, rfl⟩)
      rw [gComplex_d_g_eq_t, sub_self, map_zero]

/-! ### Contracting `(Δ := v_5 - v_4, t)` out of `gCoreComplex` to get `gNoTComplex` -/

/-- Non-`g`, non-`t` Layer 2 labels (`42` arrows). -/
abbrev LabelGNoT : Type := { l : LabelGCore // l.1.1.1 ≠ .t }

/-- Vertex set excluding vertex `5` (`v_5` is replaced by `Δ := v_5 - v_4`). -/
abbrev VertNo5 : Type := { w : Fin 8 // w ≠ 5 }

/-- Carrier of `gNoTComplex`: vertices `0..4, 6, 7` (with `v_5 = v_4`) and all Layer 2 arrows except `g, t`. -/
abbrev GNoTX (i j : ℕ) (s : ℤ) : Type :=
  (∀ w : VertNo5, VHom R i j w.1 s) × (∀ l : LabelGNoT, AHom R i j l.1.1.1 s)

/-- Equivalence identifying `VHom R i j 4 s` or `VHom R i j 5 s` with `PLift (s = 0) → R`. -/
def v45Equiv (i j : ℕ) (w : Fin 8) (hw : w = 4 ∨ w = 5) (s : ℤ) :
    VHom R i j w s ≃ₗ[R] (PLift (s = 0) → R) :=
  have hd0 : graphDim0 i w = 1 ∧ graphDim0 j w = 1 := by rcases hw with rfl | rfl <;> exact ⟨rfl, rfl⟩
  have hd1 : graphDim1 i w = 0 ∧ graphDim1 j w = 0 := by rcases hw with rfl | rfl <;> exact ⟨rfl, rfl⟩
  { toFun := fun f h ↦ (f.f00 h (Pi.single ⟨0, by omega⟩ 1)) ⟨0, by omega⟩
    invFun := fun r ↦
      { f00 := fun h ↦
          { toFun := fun v _ ↦ r h * v ⟨0, by omega⟩
            map_add' := fun _ _ ↦ funext fun _ ↦ by simp only [Pi.add_apply]; ring
            map_smul' := fun c _ ↦ funext fun _ ↦ by simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]; ring }
        f11 := fun _ ↦ 0
        f01 := fun _ ↦ 0
        f10 := fun _ ↦ 0 }
    left_inv := fun f ↦ Hom2.ext
      (funext fun h ↦ LinearMap.ext fun v ↦ funext fun k ↦ by
        have hk : k = ⟨0, by omega⟩ := Fin.ext (by have := k.2; omega)
        subst hk
        have hv : v = v ⟨0, by omega⟩ • Pi.single ⟨0, by omega⟩ 1 :=
          funext fun t ↦ by
            have ht : t = ⟨0, by omega⟩ := Fin.ext (by have := t.2; omega)
            subst ht; simp
        conv_rhs => rw [hv, map_smul]
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, mul_comm])
      (funext fun _ ↦ LinearMap.ext fun _ ↦ funext fun k ↦ absurd k.2 (by omega))
      (funext fun _ ↦ LinearMap.ext fun _ ↦ funext fun k ↦ absurd k.2 (by omega))
      (funext fun _ ↦ LinearMap.ext fun v ↦ by
        have hv : v = 0 := funext fun k ↦ absurd k.2 (by omega)
        rw [hv, map_zero]; exact (map_zero _).symm)
    right_inv := fun r ↦ funext fun h ↦ by simp
    map_add' := fun _ _ ↦ funext fun _ ↦ rfl
    map_smul' := fun _ _ ↦ funext fun _ ↦ rfl }

/-- Carrier of the contractible `(Δ := v_5 - v_4, t)` quotient complex (`twoTermComplex 0 id`). -/
abbrev DeltaTX (s : ℤ) : Type :=
  (SDR.twoTermComplex (R := R) 0 (LinearEquiv.refl R R).toLinearMap).X s

/-- Linear equivalence splitting `GCoreX` into `GNoTX × DeltaTX` with `Δ := v_4 - v_5` (`v_5 = v_4 - Δ`). -/
def gCoreSplitTEquiv (i j : ℕ) (s : ℤ) :
    GCoreX R i j s ≃ₗ[R] GNoTX R i j s × DeltaTX R s where
  toFun x :=
    ((fun w ↦ x.1 w.1, fun l ↦ x.2 l.1),
     (fun h ↦ v45Equiv R i j 4 (Or.inl rfl) s (x.1 4) h - v45Equiv R i j 5 (Or.inr rfl) s (x.1 5) h,
      fun h ↦ gArrowEquiv R i j s (x.2 ⟨⟨⟨.t, rfl⟩, rfl⟩, by decide⟩) ⟨by have := h.down; omega⟩))
  invFun p :=
    (fun w ↦
      if h5 : w = 5 then
        h5 ▸ (v45Equiv R i j 5 (Or.inr rfl) s).symm
          (fun h ↦ v45Equiv R i j 4 (Or.inl rfl) s (p.1.1 ⟨4, by decide⟩) h - p.2.1 h)
      else p.1.1 ⟨w, h5⟩,
     fun l ↦
      if ht : l.1.1.1 = .t then
        have hl : l = ⟨⟨⟨.t, rfl⟩, rfl⟩, by decide⟩ := Subtype.ext (Subtype.ext (Subtype.ext ht))
        hl ▸ (gArrowEquiv R i j s).symm (fun h ↦ p.2.2 ⟨by have := h.down; omega⟩)
      else p.1.2 ⟨l, ht⟩)
  left_inv x := Prod.ext
    (funext fun w ↦ by
      dsimp only
      by_cases h5 : w = 5
      · subst h5; rw [dif_tG rfl]
        have hfun : (fun h ↦ v45Equiv R i j 4 (Or.inl rfl) s (x.1 4) h -
            (v45Equiv R i j 4 (Or.inl rfl) s (x.1 4) h - v45Equiv R i j 5 (Or.inr rfl) s (x.1 5) h)) =
            v45Equiv R i j 5 (Or.inr rfl) s (x.1 5) := funext fun h ↦ by abel
        rw [hfun, (v45Equiv R i j 5 (Or.inr rfl) s).symm_apply_apply]
      · rw [dif_fG h5])
    (funext fun l ↦ by
      dsimp only
      by_cases ht : l.1.1.1 = .t
      · rw [dif_tG ht]
        have hl : l = ⟨⟨⟨.t, rfl⟩, rfl⟩, by decide⟩ := Subtype.ext (Subtype.ext (Subtype.ext ht))
        subst hl
        exact (gArrowEquiv R i j s).symm_apply_apply _
      · rw [dif_fG ht])
  right_inv p := Prod.ext
    (Prod.ext
      (funext fun w ↦ by dsimp only; rw [dif_fG w.2])
      (funext fun l ↦ by dsimp only; rw [dif_fG l.2]))
    (Prod.ext
      (funext fun h ↦ by
        dsimp only
        rw [dif_tG (rfl : (5 : Fin 8) = 5), dif_fG (by decide : (4 : Fin 8) ≠ 5),
          (v45Equiv R i j 5 (Or.inr rfl) s).apply_symm_apply]
        abel)
      (funext fun h ↦ by
        dsimp only
        have ht : (⟨⟨⟨.t, rfl⟩, rfl⟩, by decide⟩ : LabelGCore).1.1.1 = .t := rfl
        rw [dif_tG ht]
        exact congrFun ((gArrowEquiv R i j s).apply_symm_apply _) _))
  map_add' x y := Prod.ext rfl (Prod.ext (funext fun h ↦ by
    change v45Equiv R i j 4 (Or.inl rfl) s (x.1 4 + y.1 4) h - v45Equiv R i j 5 (Or.inr rfl) s (x.1 5 + y.1 5) h =
      (v45Equiv R i j 4 (Or.inl rfl) s (x.1 4) h - v45Equiv R i j 5 (Or.inr rfl) s (x.1 5) h) +
      (v45Equiv R i j 4 (Or.inl rfl) s (y.1 4) h - v45Equiv R i j 5 (Or.inr rfl) s (y.1 5) h)
    rw [map_add, map_add]; simp only [Pi.add_apply]; abel)
    (funext fun h ↦ by
      let lt : LabelGCore := ⟨⟨⟨.t, rfl⟩, rfl⟩, by intro h; cases h⟩
      change gArrowEquiv R i j s (x.2 lt + y.2 lt) ⟨by have := h.down; omega⟩ =
        gArrowEquiv R i j s (x.2 lt) ⟨by have := h.down; omega⟩ +
        gArrowEquiv R i j s (y.2 lt) ⟨by have := h.down; omega⟩
      rw [map_add]; rfl))
  map_smul' c x := Prod.ext rfl (Prod.ext (funext fun h ↦ by
    change v45Equiv R i j 4 (Or.inl rfl) s (c • x.1 4) h - v45Equiv R i j 5 (Or.inr rfl) s (c • x.1 5) h =
      c * (v45Equiv R i j 4 (Or.inl rfl) s (x.1 4) h - v45Equiv R i j 5 (Or.inr rfl) s (x.1 5) h)
    rw [map_smul, map_smul]; simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (funext fun h ↦ by
      let lt : LabelGCore := ⟨⟨⟨.t, rfl⟩, rfl⟩, by intro h; cases h⟩
      change gArrowEquiv R i j s (c • x.2 lt) ⟨by have := h.down; omega⟩ =
        c • gArrowEquiv R i j s (x.2 lt) ⟨by have := h.down; omega⟩
      rw [map_smul]; rfl))

/-- Compute `((gCoreComplex.d s x).2 t)` = `Δ = v_4 - v_5` (at `s = 0`). -/
lemma gCoreComplex_d_t (i j : ℕ) (s : ℤ) (x : GCoreX R i j s) (h : PLift (s + 1 = 0 + 1)) :
    gArrowEquiv R i j (s + 1) (((gCoreComplex R i j).d s x).2 ⟨⟨⟨.t, rfl⟩, rfl⟩, by decide⟩)
      ⟨by have := h.down; omega⟩ =
      v45Equiv R i j 4 (Or.inl rfl) s (x.1 4) ⟨by have := h.down; omega⟩ -
      v45Equiv R i j 5 (Or.inr rfl) s (x.1 5) ⟨by have := h.down; omega⟩ := by
  have hs0 : s = 0 := by have := h.down; omega
  subst hs0
  set y : LayerGX R i j 0 := (layerGSplitEEquiv R i j 0).symm (x, 0)
  set f : P1Var0 R i j 0 := layerGToP1Var R i j 0 y
  change (p1AVal (p1VarD f) (pA R (withPin := false) .t rfl)
    (singleV R (graphRaw R i) 4 (Pi.single 0 1, 0)) 5).1 0 =
    ((x.1 4).f00 ⟨rfl⟩ (Pi.single 0 1)) 0 - ((x.1 5).f00 ⟨rfl⟩ (Pi.single 0 1)) 0
  have hmem : singleV R (graphRaw R i) 4 (Pi.single 0 1, 0) ∈ (graphRaw R i).degSub 0 :=
    singleV_deg0_mem R (graphRaw R i) 4 _
  have hbd : liftDerivation R (p1DiagDeg (withPin := false)) (p1DiagBoundary R)
      (pA R (withPin := false) .t rfl) = 0 := by
    dsimp only [pA]; rw [liftDerivation_ofArrow R _ _ (fun a ↦ p1DiagBoundary_right R a)]; rfl
  rw [p1AVal_d f _ hmem, P1ZeroDiffRaw.action_pA, P1ZeroDiffRaw.action_pA, hbd,
    p1AVal_zero_path, smul_zero, add_zero, gradedSign_zero_val, one_smul]
  change (((graphRaw R j).labelEnd .t (p1VVal f (singleV R (graphRaw R i) 4 (Pi.single 0 1, 0))) 5).1 0 -
    (p1VVal f ((graphRaw R i).labelEnd .t (singleV R (graphRaw R i) 4 (Pi.single 0 1, 0))) 5).1 0) = _
  have ht_j : ((graphRaw R j).labelEnd .t (p1VVal f (singleV R (graphRaw R i) 4 (Pi.single 0 1, 0))) 5).1 0 =
      ((x.1 4).f00 ⟨rfl⟩ (Pi.single 0 1)) 0 := by
    rw [(graphRaw R j).labelEnd_apply_self]
    change (if h0 : (0 : ℤ) = 0 then (graphAct00 R j .t rfl (p1VVal f _ 4).1, _) else _).1 0 = _
    rw [dif_tG rfl, p1VVal_layerGToP1Var, singleV_apply_self]
    change ((y.1 4).toLM (Pi.single 0 1, 0)).1 0 = _
    dsimp only [Hom2.toLM, LinearMap.coe_mk, AddHom.coe_mk]
    rw [dif_tG rfl]; rfl
  have ht_i : ((graphRaw R i).labelEnd .t (singleV R (graphRaw R i) 4 (Pi.single 0 1, 0))) 5 =
      (Pi.single 0 1, 0) := by
    rw [(graphRaw R i).labelEnd_apply_self]
    change (if h0 : (0 : ℤ) = 0 then (graphAct00 R i .t rfl (singleV R (graphRaw R i) 4 (Pi.single 0 1, 0) 4).1,
        graphAct11 R i .t rfl (singleV R (graphRaw R i) 4 (Pi.single 0 1, 0) 4).2) else _) = _
    rw [dif_tG rfl, singleV_apply_self]
    exact Prod.ext rfl (funext fun r ↦ r.elim0)
  rw [ht_j, p1VVal_layerGToP1Var, ht_i]
  change ((x.1 4).f00 ⟨rfl⟩ (Pi.single 0 1)) 0 - ((y.1 5).toLM (Pi.single 0 1, 0)).1 0 =
    ((x.1 4).f00 ⟨rfl⟩ (Pi.single 0 1)) 0 - ((x.1 5).f00 ⟨rfl⟩ (Pi.single 0 1)) 0
  dsimp only [Hom2.toLM, LinearMap.coe_mk, AddHom.coe_mk]
  rw [dif_tG rfl]; rfl

/-- Split `gCoreComplex` into subcomplex `gNoTComplex` and contractible quotient `(Δ, t)`. -/
def splitGNoT (i j : ℕ) :
    SDR.SplitTwist (gCoreComplex R i j) (GNoTX R i j) (DeltaTX R) :=
  SDR.splitTwist (gCoreComplex R i j) (GNoTX R i j) (DeltaTX R)
    (gCoreSplitTEquiv R i j)
    (fun s a ↦ by
      refine Prod.ext (funext fun h ↦ ?_) (funext fun h ↦ ?_)
      · change v45Equiv R i j 4 (Or.inl rfl) (s + 1) (((gCoreComplex R i j).d s ((gCoreSplitTEquiv R i j s).symm (a, 0))).1 4) h -
          v45Equiv R i j 5 (Or.inr rfl) (s + 1) (((gCoreComplex R i j).d s ((gCoreSplitTEquiv R i j s).symm (a, 0))).1 5) h = 0
        have h4 : (((gCoreComplex R i j).d s ((gCoreSplitTEquiv R i j s).symm (a, 0))).1 4) = 0 :=
          p1VarD_coord_layerG_vertex R _ 4
        have h5 : (((gCoreComplex R i j).d s ((gCoreSplitTEquiv R i j s).symm (a, 0))).1 5) = 0 :=
          p1VarD_coord_layerG_vertex R _ 5
        dsimp only [gCoreComplex] at h4 h5 ⊢
        rw [h4, h5, map_zero, map_zero, sub_self]
      · change gArrowEquiv R i j (s + 1) (((gCoreComplex R i j).d s ((gCoreSplitTEquiv R i j s).symm (a, 0))).2
            ⟨⟨⟨.t, rfl⟩, rfl⟩, by decide⟩) ⟨by have := h.down; omega⟩ = 0
        rw [gCoreComplex_d_t R i j s _ h]
        change v45Equiv R i j 4 (Or.inl rfl) s (a.1 ⟨4, by decide⟩) ⟨by have := h.down; omega⟩ -
          v45Equiv R i j 5 (Or.inr rfl) s ((v45Equiv R i j 5 (Or.inr rfl) s).symm
            (fun h' ↦ v45Equiv R i j 4 (Or.inl rfl) s (a.1 ⟨4, by decide⟩) h' - 0))
              ⟨by have := h.down; omega⟩ = 0
        rw [(v45Equiv R i j 5 (Or.inr rfl) s).apply_symm_apply]; simp)

/-- The `t`-free, `g`-free Layer 2 subcomplex (`v_5 = v_4, t = g = 0`). -/
def gNoTComplex (i j : ℕ) : GradedComplex R :=
  ⟨GNoTX R i j, (splitGNoT R i j).dA, (splitGNoT R i j).hdA⟩

/-- Quotient complex `(Δ, t)` is identically `twoTermComplex 0 id`. -/
def deltaTComplexIso (i j : ℕ) :
    GradedIso ⟨DeltaTX R, (splitGNoT R i j).dB, (splitGNoT R i j).hdB⟩
      (SDR.twoTermComplex (R := R) 0 (LinearEquiv.refl R R).toLinearMap) where
  e _ := LinearEquiv.refl R _
  comm s b := by
    refine Prod.ext (funext fun h ↦ ?_) (funext fun h ↦ ?_)
    · change 0 = v45Equiv R i j 4 (Or.inl rfl) (s + 1) (((gCoreComplex R i j).d s ((gCoreSplitTEquiv R i j s).symm (0, b))).1 4) h -
        v45Equiv R i j 5 (Or.inr rfl) (s + 1) (((gCoreComplex R i j).d s ((gCoreSplitTEquiv R i j s).symm (0, b))).1 5) h
      have h4 : (((gCoreComplex R i j).d s ((gCoreSplitTEquiv R i j s).symm (0, b))).1 4) = 0 :=
        p1VarD_coord_layerG_vertex R _ 4
      have h5 : (((gCoreComplex R i j).d s ((gCoreSplitTEquiv R i j s).symm (0, b))).1 5) = 0 :=
        p1VarD_coord_layerG_vertex R _ 5
      dsimp only [gCoreComplex] at h4 h5 ⊢
      rw [h4, h5, map_zero, map_zero, sub_self]
    · change b.1 ⟨by have := h.down; omega⟩ =
        gArrowEquiv R i j (s + 1) (((gCoreComplex R i j).d s ((gCoreSplitTEquiv R i j s).symm (0, b))).2
          ⟨⟨⟨.t, rfl⟩, rfl⟩, by decide⟩) ⟨by have := h.down; omega⟩
      rw [gCoreComplex_d_t R i j s _ h]
      change b.1 ⟨by have := h.down; omega⟩ =
        v45Equiv R i j 4 (Or.inl rfl) s 0 ⟨by have := h.down; omega⟩ -
        v45Equiv R i j 5 (Or.inr rfl) s ((v45Equiv R i j 5 (Or.inr rfl) s).symm
          (fun h' ↦ v45Equiv R i j 4 (Or.inl rfl) s 0 h' - b.1 h')) ⟨by have := h.down; omega⟩
      rw [(v45Equiv R i j 5 (Or.inr rfl) s).apply_symm_apply, map_zero]
      change b.1 _ = 0 - (0 - b.1 _); abel

/-- SDR contracting `(Δ, t)` out of `gCoreComplex` onto `gNoTComplex`. -/
def gCoreToNoTSDR (i j : ℕ) : SDR (gCoreComplex R i j) (gNoTComplex R i j) :=
  let sA : SDR (gNoTComplex R i j) (gNoTComplex R i j) :=
    SDR.ofIso ⟨fun _ ↦ LinearEquiv.refl R _, fun _ _ ↦ rfl⟩
  let sB : SDR ⟨DeltaTX R, (splitGNoT R i j).dB, (splitGNoT R i j).hdB⟩ (GradedComplex.zero R) :=
    (SDR.ofIso (deltaTComplexIso R i j)).trans (twoTermEquivZeroSDR 0 (LinearEquiv.refl R R))
  (SDR.ofIso (splitGNoT R i j).iso).trans
    (SDR.mergeZeroRight sA sB (splitGNoT R i j).δ (splitGNoT R i j).hδ)

/-- Embed an element of `GNoTX` directly into `P1Var0` (`v_5 = v_4`, `t = g = 0`, layers `0, 1, 3 = 0`). -/
def gNoTToP1Var (i j : ℕ) (s : ℤ) (a : GNoTX R i j s) : P1Var0 R i j s :=
  layerGToP1Var R i j s ((layerGSplitEEquiv R i j s).symm ((gCoreSplitTEquiv R i j s).symm (a, 0), 0))

lemma p1AVal_gNoTToP1Var_t_g {i j : ℕ} {s : ℤ} (a : GNoTX R i j s) (v : (graphRaw R i).Carrier) :
    p1AVal (gNoTToP1Var R i j s a) (pA R (withPin := false) .t rfl) v = 0 ∧
    p1AVal (gNoTToP1Var R i j s a) (pA R (withPin := false) .g rfl) v = 0 := by
  have hnt : (⟨⟨.t, rfl⟩, rfl⟩ : LabelG).1.1 ≠ .g := by intro h; cases h
  have ht : ((layerGSplitEEquiv R i j s).symm ((gCoreSplitTEquiv R i j s).symm (a, 0), 0)).2 ⟨⟨.t, rfl⟩, rfl⟩ = 0 := by
    change ((gCoreSplitTEquiv R i j s).symm (a, 0)).2 ⟨⟨⟨.t, rfl⟩, rfl⟩, hnt⟩ = 0
    dsimp only [gCoreSplitTEquiv, LinearEquiv.coe_symm_mk]
    have ht' : (⟨⟨⟨.t, rfl⟩, rfl⟩, hnt⟩ : LabelGCore).1.1.1 = .t := rfl
    rw [dif_tG ht']; exact map_zero (gArrowEquiv R i j s).symm
  have hg : ((layerGSplitEEquiv R i j s).symm ((gCoreSplitTEquiv R i j s).symm (a, 0), 0)).2 ⟨⟨.g, rfl⟩, rfl⟩ = 0 := by
    dsimp only [layerGSplitEEquiv, LinearEquiv.coe_symm_mk]
    have hg' : (⟨⟨.g, rfl⟩, rfl⟩ : LabelG).1.1 = .g := rfl
    rw [dif_tG hg']
    change ((gCoreSplitTEquiv R i j s).symm (a, 0)).2 ⟨⟨⟨.t, rfl⟩, rfl⟩, hnt⟩ +
      (gArrowEquiv R i j s).symm 0 = 0
    have ht0 : ((gCoreSplitTEquiv R i j s).symm (a, 0)).2 ⟨⟨⟨.t, rfl⟩, rfl⟩, hnt⟩ = 0 := ht
    rw [ht0, map_zero, add_zero]
  constructor
  · rw [gNoTToP1Var, p1AVal_layerGToP1Var_of_layer2 _ _ ⟨.t, rfl⟩ rfl, ht, Hom2.toLM_zero,
      LinearMap.zero_apply, map_zero]
  · rw [gNoTToP1Var, p1AVal_layerGToP1Var_of_layer2 _ _ ⟨.g, rfl⟩ rfl, hg, Hom2.toLM_zero,
      LinearMap.zero_apply, map_zero]

end SplitEAndContractT

/-! ## Section 3: Uniform `graphRaw` Kronecker bridge and 17-block decomposition of `gNoTComplex` -/

section BlocksDecomp

/-- Cast `Hom2` along equalities of dimensions and degree. -/
def hom2Congr {a0 a1 b0 b1 a0' a1' b0' b1' : ℕ} {d d' : ℤ}
    (ha0 : a0 = a0') (ha1 : a1 = a1') (hb0 : b0 = b0') (hb1 : b1 = b1') (hd : d = d') :
    Hom2 R a0 a1 b0 b1 d ≃ₗ[R] Hom2 R a0' a1' b0' b1' d' := by
  subst ha0; subst ha1; subst hb0; subst hb1; subst hd
  exact LinearEquiv.refl R _

lemma graphDim_p0 (n : ℕ) :
    graphDim0 n 0 = (KronKind.pKind n).deg0Dim (KronKind.pKind n).dimTgt ∧
    graphDim1 n 0 = (KronKind.pKind n).deg1Dim (KronKind.pKind n).dimTgt := by
  cases n with | zero => exact ⟨rfl, rfl⟩ | succ n => cases n <;> exact ⟨rfl, rfl⟩

lemma graphDim_p1 (n : ℕ) :
    graphDim0 n 1 = (KronKind.pKind n).deg0Dim (KronKind.pKind n).dimSrc ∧
    graphDim1 n 1 = (KronKind.pKind n).deg1Dim (KronKind.pKind n).dimSrc := by
  cases n with | zero => exact ⟨rfl, rfl⟩ | succ n => cases n <;> exact ⟨rfl, rfl⟩

lemma graphDim_r2 (n : ℕ) :
    r1Dim0_2 n = (KronKind.pPrimeKind n).deg0Dim (KronKind.pPrimeKind n).dimTgt ∧
    graphDim1 n 2 = (KronKind.pPrimeKind n).deg1Dim (KronKind.pPrimeKind n).dimTgt := by
  cases n with | zero => exact ⟨rfl, rfl⟩ | succ n => cases n with
    | zero => exact ⟨rfl, rfl⟩ | succ n => cases n <;> exact ⟨rfl, rfl⟩

lemma graphDim_r3 (n : ℕ) :
    r1Dim0_3 n = (KronKind.pPrimeKind n).deg0Dim (KronKind.pPrimeKind n).dimSrc ∧
    graphDim1 n 3 = (KronKind.pPrimeKind n).deg1Dim (KronKind.pPrimeKind n).dimSrc := by
  cases n with | zero => exact ⟨rfl, rfl⟩ | succ n => cases n with
    | zero => exact ⟨rfl, rfl⟩ | succ n => cases n <;> exact ⟨rfl, rfl⟩

/-- Map a single `Hom2` between `P_i` / `P_j` / `P'_i` / `P'_j` / `𝒪(2)` / `Q_i` / `Q_j` / `R`
directly into `PLift (s = q) → Fin a → Fin b → R`. -/
def hom2ToMat {a0 a1 b0 b1 a b : ℕ} (K1 K2 : KronKind) {d : ℤ} (s q : ℤ)
    (ha0 : a0 = K1.deg0Dim a) (ha1 : a1 = K1.deg1Dim a)
    (hb0 : b0 = K2.deg0Dim b) (hb1 : b1 = K2.deg1Dim b)
    (hd : d = K2.deg - K1.deg ↔ s = q) :
    Hom2 R a0 a1 b0 b1 d ≃ₗ[R] (PLift (s = q) → Fin a → Fin b → R) :=
  (hom2Congr R ha0 ha1 hb0 hb1 rfl).trans
    ((hom2KronEquiv R K1 K2 a b d).trans
      { toFun := fun f h ↦ f ⟨hd.mpr h.down⟩
        invFun := fun g h ↦ g ⟨hd.mp h.down⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl })

/-- Left-arrow family `(Fin m → Hom2 ... → Fin 1)` into `(PLift (s = q) → Fin m → Fin a → R)`. -/
def hom2LeftFam {m a0 a1 a : ℕ} (K : KronKind) {d : ℤ} (s q : ℤ)
    (ha0 : a0 = K.deg0Dim a) (ha1 : a1 = K.deg1Dim a)
    (hd : d = 0 - K.deg ↔ s = q) :
    (Fin m → Hom2 R a0 a1 1 0 d) ≃ₗ[R] (PLift (s = q) → Fin m → Fin a → R) where
  toFun f h r u := hom2ToMat R K (.poly 1) s q ha0 ha1 rfl rfl hd (f r) h u 0
  invFun g r := (hom2ToMat R K (.poly 1) s q ha0 ha1 rfl rfl hd).symm (fun h u _ ↦ g h r u)
  left_inv f := funext fun r ↦ by
    dsimp only
    have heq : (fun h u (_ : Fin 1) ↦ hom2ToMat R K (.poly 1) s q ha0 ha1 rfl rfl hd (f r) h u 0) =
        hom2ToMat R K (.poly 1) s q ha0 ha1 rfl rfl hd (f r) :=
      funext fun h ↦ funext fun u ↦ funext fun z ↦ by fin_cases z; rfl
    rw [heq, (hom2ToMat R K (.poly 1) s q ha0 ha1 rfl rfl hd).symm_apply_apply]
  right_inv g := funext fun h ↦ funext fun r ↦ funext fun u ↦ by
    dsimp only; rw [(hom2ToMat R K (.poly 1) s q ha0 ha1 rfl rfl hd).apply_symm_apply]
  map_add' _ _ := funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ by simp [map_add]
  map_smul' c _ := funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ by simp [map_smul]

/-- Right-arrow family `(Fin m → Hom2 (1, 0) → (b, 0))` into `(PLift (s = q) → Fin m → Fin b → R)`. -/
def hom2RightFam {m b : ℕ} {d : ℤ} (s q : ℤ) (hd : d = 0 ↔ s = q) :
    (Fin m → Hom2 R 1 0 b 0 d) ≃ₗ[R] (PLift (s = q) → Fin m → Fin b → R) where
  toFun f h r v := hom2ToMat R (.poly 1) (.poly b) s q rfl rfl rfl rfl hd (f r) h 0 v
  invFun g r := (hom2ToMat R (.poly 1) (.poly b) s q rfl rfl rfl rfl hd).symm (fun h _ v ↦ g h r v)
  left_inv f := funext fun r ↦ by
    dsimp only
    have heq : (fun h (_ : Fin 1) v ↦ hom2ToMat R (.poly 1) (.poly b) s q rfl rfl rfl rfl hd (f r) h 0 v) =
        hom2ToMat R (.poly 1) (.poly b) s q rfl rfl rfl rfl hd (f r) :=
      funext fun h ↦ funext fun z ↦ funext fun v ↦ by fin_cases z; rfl
    rw [heq, (hom2ToMat R (.poly 1) (.poly b) s q rfl rfl rfl rfl hd).symm_apply_apply]
  right_inv g := funext fun h ↦ funext fun r ↦ funext fun v ↦ by
    dsimp only; rw [(hom2ToMat R (.poly 1) (.poly b) s q rfl rfl rfl rfl hd).apply_symm_apply]
  map_add' _ _ := funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ by simp [map_add]
  map_smul' c _ := funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ by simp [map_smul]

/-! ### Carrier types of the 4 exact summands (`GOcod`, `GOdom`, `GOO`, `GCoreP`) -/

/-- Bottom subcomplex `{ rel1, h_O }` of `GOcod`. -/
abbrev GOcodBotX (i : ℕ) (s : ℤ) : Type :=
  (SDR.twoTermComplex (R := R) (2 - (KronKind.pKind i).deg) (leftSymKronOp R 3 (KronKind.pKind i))).X s ×
  (SDR.twoTermComplex (R := R) (1 + 0 - (KronKind.pKind i).deg) (kronBilinOp R (KronKind.pKind i) (.poly 3))).X s

/-- Top quotient `{ c_P, R_{PO} }` of `GOcod`. -/
abbrev GOcodTopX (i : ℕ) (s : ℤ) : Type :=
  (SDR.twoTermComplex (R := R) (1 - (KronKind.pPrimeKind i).deg) (leftSymKronOp R 4 (KronKind.pPrimeKind i))).X s ×
  (kronRHomComplex R (KronKind.pPrimeKind i) (.poly 3)).X s

/-- Direct summand `G_Ocod = { rel1, h_O, c_P, R_{PO} }`. -/
abbrev GOcodX (i : ℕ) (s : ℤ) : Type := GOcodBotX R i s × GOcodTopX R i s

/-- Direct summand `G_Odom = { (rel2_O, (a_O, b_O)), R_{OP} }`. -/
abbrev GOdomX (j : ℕ) (s : ℤ) : Type :=
  ((SDR.twoTermComplex (R := R) (2 + 0 - 0) (kronBilinOp R (.poly 3) (.poly (j + 3)))).X s ×
   ((SDR.twoTermComplex (R := R) (1 - 0) (leftSymKronOp R 3 (.poly 3))).X s ×
    (SDR.twoTermComplex (R := R) (1 - 0) (leftSymKronOp R 3 (.poly 3))).X s)) ×
  (kronRHomComplex R (.poly 3) (KronKind.pPrimeKind j)).X s

/-- Subcomplex `G_OO = { c_O, R_{OO} }` of `GRest`. -/
abbrev GOOX (s : ℤ) : Type :=
  (SDR.twoTermComplex (R := R) (1 - 0) (leftSymKronOp R 4 (.poly 3))).X s ×
  (kronRHomComplex R (.poly 3) (.poly 3)).X s

/-- Subcomplex `PH = { h_P, P }` of `GCoreP`. -/
abbrev GPHX (i j : ℕ) (s : ℤ) : Type :=
  (SDR.twoTermComplex (R := R) (1 + (KronKind.pPrimeKind j).deg - (KronKind.pKind i).deg)
    (kronBilinOp R (KronKind.pKind i) (KronKind.pPrimeKind j))).X s ×
  (kronRHomComplex R (KronKind.pKind i) (KronKind.pKind j)).X s

/-- Block `A_block = { (a_P, b_P), R_{PP} }` of `GFinal`. -/
abbrev GABlockX (i j : ℕ) (s : ℤ) : Type :=
  ((SDR.twoTermComplex (R := R) (1 - (KronKind.pPrimeKind i).deg) (leftSymKronOp R 3 (KronKind.pPrimeKind i))).X s ×
   (SDR.twoTermComplex (R := R) (1 - (KronKind.pPrimeKind i).deg) (leftSymKronOp R 3 (KronKind.pPrimeKind i))).X s) ×
  (kronRHomComplex R (KronKind.pPrimeKind i) (KronKind.pPrimeKind j)).X s

/-- Block `Q_block = { (q0, q1), Q }` of `GFinal`. -/
abbrev GQBlockX (i j : ℕ) (s : ℤ) : Type :=
  ((SDR.twoTermComplex (R := R) 1 (rightSymPolyOp R R 2 (j + 3))).X s ×
   (SDR.twoTermComplex (R := R) 1 (rightSymPolyOp R R 2 (j + 3))).X s) ×
  (kronRHomComplex R (.poly (i + 3)) (.poly (j + 3))).X s

/-- Quotient `GCoreP = { PH, ((rel2_P, A_block), (Q_block, u)) }`. -/
abbrev GCorePX (i j : ℕ) (s : ℤ) : Type :=
  GPHX R i j s ×
  (((SDR.twoTermComplex (R := R) (2 + 0 - (KronKind.pPrimeKind i).deg)
      (kronBilinOp R (KronKind.pPrimeKind i) (.poly (j + 3)))).X s ×
    GABlockX R i j s) ×
   (GQBlockX R i j s × (SDR.singleComplex (R := R) 0 R).X s))

/-- Full 17-block carrier `((GOcod × GOdom) × (GOO × GCoreP))`. -/
abbrev GBlocksX (i j : ℕ) (s : ℤ) : Type :=
  (GOcodX R i s × GOdomX R j s) × (GOOX R s × GCorePX R i j s)

/-! ### Explicit `LinearEquiv` between `GNoTX R i j s` and `GBlocksX R i j s` -/

/-- Helper splitting `Hom2` on `R_i → R_j` (vertices `2, 3` and `kron 1`) into `(PP, PO, OP, OO)`. -/
def hom2RSplit (a0 a1 c b0 b1 d0 : ℕ) (deg : ℤ) :
    Hom2 R (a0 + c) a1 (b0 + d0) b1 deg ≃ₗ[R]
      (Hom2 R a0 a1 b0 b1 deg × Hom2 R a0 a1 d0 0 deg) ×
      (Hom2 R c 0 b0 b1 deg × Hom2 R c 0 d0 0 deg) :=
  (hom2SplitDom0 R a0 c a1 (b0 + d0) b1 deg).trans
    (LinearEquiv.prodCongr (hom2SplitCod0 R a0 a1 b0 d0 b1 deg) (hom2SplitCod0 R c 0 b0 d0 b1 deg))

/-- Package a `kronRHom` block `(v_tgt, v_src, kron_x, kron_y)` into `(kronRHomComplex R K1 K2).X s`. -/
def packKronRHom (K1 K2 : KronKind) {t0 t1 s0 s1 ct0 ct1 cs0 cs1 : ℕ} (s : ℤ)
    (ht0 : t0 = K1.deg0Dim K1.dimTgt) (ht1 : t1 = K1.deg1Dim K1.dimTgt)
    (hs0 : s0 = K1.deg0Dim K1.dimSrc) (hs1 : s1 = K1.deg1Dim K1.dimSrc)
    (hct0 : ct0 = K2.deg0Dim K2.dimTgt) (hct1 : ct1 = K2.deg1Dim K2.dimTgt)
    (hcs0 : cs0 = K2.deg0Dim K2.dimSrc) (hcs1 : cs1 = K2.deg1Dim K2.dimSrc) :
    ((Hom2 R t0 t1 ct0 ct1 s × Hom2 R s0 s1 cs0 cs1 s) ×
     (Hom2 R t0 t1 cs0 cs1 (0 + (s - 1)) × Hom2 R t0 t1 cs0 cs1 (0 + (s - 1)))) ≃ₗ[R]
      (kronRHomComplex R K1 K2).X s :=
  let eT := hom2ToMat R K1 K2 s (K2.deg - K1.deg) ht0 ht1 hct0 hct1 Iff.rfl
  let eS := hom2ToMat R K1 K2 s (K2.deg - K1.deg) hs0 hs1 hcs0 hcs1 Iff.rfl
  let eK := hom2ToMat R K1 K2 s (K2.deg - K1.deg + 1) ht0 ht1 hcs0 hcs1 (by omega)
  { toFun := fun ⟨⟨vt, vs⟩, ⟨kx, ky⟩⟩ ↦
      (fun h ↦ (eT vt h, eS vs h), fun h ↦ (eK kx h, eK ky h))
    invFun := fun ⟨f0, f1⟩ ↦
      ((eT.symm (fun h ↦ (f0 h).1), eS.symm (fun h ↦ (f0 h).2)),
       (eK.symm (fun h ↦ (f1 h).1), eK.symm (fun h ↦ (f1 h).2)))
    left_inv := fun ⟨⟨vt, vs⟩, ⟨kx, ky⟩⟩ ↦ Prod.ext
      (Prod.ext (eT.symm_apply_apply vt) (eS.symm_apply_apply vs))
      (Prod.ext (eK.symm_apply_apply kx) (eK.symm_apply_apply ky))
    right_inv := fun ⟨f0, f1⟩ ↦ Prod.ext
      (funext fun h ↦ Prod.ext (congrFun (eT.apply_symm_apply _) h) (congrFun (eS.apply_symm_apply _) h))
      (funext fun h ↦ Prod.ext (congrFun (eK.apply_symm_apply _) h) (congrFun (eK.apply_symm_apply _) h))
    map_add' := fun x y ↦ Prod.ext
      (funext fun h ↦ Prod.ext
        (by change eT (x.1.1 + y.1.1) h = eT x.1.1 h + eT y.1.1 h; rw [map_add]; rfl)
        (by change eS (x.1.2 + y.1.2) h = eS x.1.2 h + eS y.1.2 h; rw [map_add]; rfl))
      (funext fun h ↦ Prod.ext
        (by change eK (x.2.1 + y.2.1) h = eK x.2.1 h + eK y.2.1 h; rw [map_add]; rfl)
        (by change eK (x.2.2 + y.2.2) h = eK x.2.2 h + eK y.2.2 h; rw [map_add]; rfl))
    map_smul' := fun c x ↦ Prod.ext
      (funext fun h ↦ Prod.ext
        (by change eT (c • x.1.1) h = c • eT x.1.1 h; rw [map_smul]; rfl)
        (by change eS (c • x.1.2) h = c • eS x.1.2 h; rw [map_smul]; rfl))
      (funext fun h ↦ Prod.ext
        (by change eK (c • x.2.1) h = c • eK x.2.1 h; rw [map_smul]; rfl)
        (by change eK (c • x.2.2) h = c • eK x.2.2 h; rw [map_smul]; rfl)) }

/-- Package a `kronBilin` block `(arrow1, arrow0)` into `(twoTermComplex (q + K2.deg - K1.deg) (kronBilinOp R K1 K2)).X s`. -/
def packKronBilin (K1 K2 : KronKind) {t0 t1 s0 s1 ct0 ct1 cs0 cs1 : ℕ} (q : ℤ) (d1 d0 : ℤ) (s : ℤ)
    (ht0 : t0 = K1.deg0Dim K1.dimTgt) (ht1 : t1 = K1.deg1Dim K1.dimTgt)
    (hs0 : s0 = K1.deg0Dim K1.dimSrc) (hs1 : s1 = K1.deg1Dim K1.dimSrc)
    (hct0 : ct0 = K2.deg0Dim K2.dimTgt) (hct1 : ct1 = K2.deg1Dim K2.dimTgt)
    (hcs0 : cs0 = K2.deg0Dim K2.dimSrc) (hcs1 : cs1 = K2.deg1Dim K2.dimSrc)
    (hd1 : d1 + (s - 1) = K2.deg - K1.deg ↔ s = q + K2.deg - K1.deg)
    (hd0 : d0 + (s - 1) = K2.deg - K1.deg ↔ s = q + K2.deg - K1.deg + 1) :
    (Hom2 R s0 s1 ct0 ct1 (d1 + (s - 1)) × Hom2 R t0 t1 cs0 cs1 (d0 + (s - 1))) ≃ₗ[R]
      (SDR.twoTermComplex (R := R) (q + K2.deg - K1.deg) (kronBilinOp R K1 K2)).X s :=
  LinearEquiv.prodCongr
    (hom2ToMat R K1 K2 s (q + K2.deg - K1.deg) hs0 hs1 hct0 hct1 hd1)
    (hom2ToMat R K1 K2 s (q + K2.deg - K1.deg + 1) ht0 ht1 hcs0 hcs1 hd0)

/-- Package a `leftSymKron` block `(Fin a → arr, Fin (a + 1) → arrR)` into
`(twoTermComplex (q - K.deg) (leftSymKronOp R a K)).X s`. -/
def packLeftSym (a : ℕ) (K : KronKind) {t0 t1 s0 s1 : ℕ} (q d1 d0 s : ℤ)
    (ht0 : t0 = K.deg0Dim K.dimTgt) (ht1 : t1 = K.deg1Dim K.dimTgt)
    (hs0 : s0 = K.deg0Dim K.dimSrc) (hs1 : s1 = K.deg1Dim K.dimSrc)
    (hd1 : d1 + (s - 1) = 0 - K.deg ↔ s = q - K.deg)
    (hd0 : d0 + (s - 1) = 0 - K.deg ↔ s = q - K.deg + 1) :
    ((Fin a → Hom2 R s0 s1 1 0 (d1 + (s - 1))) × (Fin (a + 1) → Hom2 R t0 t1 1 0 (d0 + (s - 1)))) ≃ₗ[R]
      (SDR.twoTermComplex (R := R) (q - K.deg) (leftSymKronOp R a K)).X s :=
  LinearEquiv.prodCongr
    (hom2LeftFam R K s (q - K.deg) hs0 hs1 hd1)
    (hom2LeftFam R K s (q - K.deg + 1) ht0 ht1 hd0)

/-- Package a `rightSymPoly` block `(Fin 3 → q, Fin 2 → qR)` into
`(twoTermComplex 1 (rightSymPolyOp R R 2 (j + 3))).X s`. -/
def packRightSymQ (j : ℕ) (s : ℤ) :
    ((Fin 3 → Hom2 R 1 0 (j + 3) 0 (0 + (s - 1))) × (Fin 2 → Hom2 R 1 0 (j + 4) 0 (-1 + (s - 1)))) ≃ₗ[R]
      (SDR.twoTermComplex (R := R) 1 (rightSymPolyOp R R 2 (j + 3))).X s :=
  LinearEquiv.prodCongr
    (hom2RightFam R s 1 (by omega))
    (hom2RightFam R s (1 + 1) (by omega))

/-- Unpack `GNoTX R i j s` into raw vertex/arrow tuples before `R`-splitting. -/
abbrev GNoTRawX (i j : ℕ) (s : ℤ) : Type :=
  (((VHom R i j 0 s × VHom R i j 1 s) ×
    (AHom R i j ⟨.kron 0 true, rfl⟩ s × AHom R i j ⟨.kron 0 false, rfl⟩ s)) ×
   ((VHom R i j 2 s × VHom R i j 3 s) ×
    (AHom R i j ⟨.kron 1 true, rfl⟩ s × AHom R i j ⟨.kron 1 false, rfl⟩ s)) ×
   ((VHom R i j 6 s × VHom R i j 7 s) ×
    (AHom R i j ⟨.kron 2 true, rfl⟩ s × AHom R i j ⟨.kron 2 false, rfl⟩ s)) ×
   VHom R i j 4 s) ×
  ((AHom R i j ⟨.h1, rfl⟩ s × AHom R i j ⟨.h0, rfl⟩ s) ×
   ((Fin 3 → AHom R i j ⟨.abv 0 0, rfl⟩ s) × (Fin 4 → AHom R i j ⟨.abvR 0 0, rfl⟩ s)) ×
   ((Fin 3 → AHom R i j ⟨.abv 1 0, rfl⟩ s) × (Fin 4 → AHom R i j ⟨.abvR 1 0, rfl⟩ s)) ×
   ((Fin 4 → AHom R i j ⟨.c 0, rfl⟩ s) × (Fin 5 → AHom R i j ⟨.cR 0, rfl⟩ s)) ×
   ((Fin 3 → AHom R i j ⟨.q 0 0, rfl⟩ s) × (Fin 2 → AHom R i j ⟨.qR 0 0, rfl⟩ s)) ×
   ((Fin 3 → AHom R i j ⟨.q 1 0, rfl⟩ s) × (Fin 2 → AHom R i j ⟨.qR 1 0, rfl⟩ s)) ×
   ((Fin 3 → AHom R i j ⟨.rel1 0, rfl⟩ s) × (Fin 4 → AHom R i j ⟨.rel1S 0, rfl⟩ s)) ×
   (AHom R i j ⟨.rel2, rfl⟩ s × AHom R i j ⟨.rel2S, rfl⟩ s))

/-- Linear equivalence unpacking `GNoTX R i j s` into `GNoTRawX R i j s`. -/
def gNoTUnpackEquiv (i j : ℕ) (s : ℤ) : GNoTX R i j s ≃ₗ[R] GNoTRawX R i j s where
  toFun x :=
    let v := x.1
    let a := x.2
    let lG : ∀ (l : P1Label) (h0 : l.isPin = false), labelLayer l = 2 → l ≠ .g → l ≠ .t → AHom R i j ⟨l, h0⟩ s :=
      fun l h0 h2 hg ht ↦ a ⟨⟨⟨⟨l, h0⟩, h2⟩, hg⟩, ht⟩
    ((((v ⟨0, by decide⟩, v ⟨1, by decide⟩),
       (lG (.kron 0 true) rfl rfl (by intro h; cases h) (by intro h; cases h),
        lG (.kron 0 false) rfl rfl (by intro h; cases h) (by intro h; cases h))),
      ((v ⟨2, by decide⟩, v ⟨3, by decide⟩),
       (lG (.kron 1 true) rfl rfl (by intro h; cases h) (by intro h; cases h),
        lG (.kron 1 false) rfl rfl (by intro h; cases h) (by intro h; cases h))),
      ((v ⟨6, by decide⟩, v ⟨7, by decide⟩),
       (lG (.kron 2 true) rfl rfl (by intro h; cases h) (by intro h; cases h),
        lG (.kron 2 false) rfl rfl (by intro h; cases h) (by intro h; cases h))),
      v ⟨4, by decide⟩),
     ((lG .h1 rfl rfl (by intro h; cases h) (by intro h; cases h),
       lG .h0 rfl rfl (by intro h; cases h) (by intro h; cases h)),
      (fun k ↦ lG (.abv 0 k) rfl rfl (by intro h; cases h) (by intro h; cases h),
       fun k ↦ lG (.abvR 0 k) rfl rfl (by intro h; cases h) (by intro h; cases h)),
      (fun k ↦ lG (.abv 1 k) rfl rfl (by intro h; cases h) (by intro h; cases h),
       fun k ↦ lG (.abvR 1 k) rfl rfl (by intro h; cases h) (by intro h; cases h)),
      (fun k ↦ lG (.c k) rfl rfl (by intro h; cases h) (by intro h; cases h),
       fun k ↦ lG (.cR k) rfl rfl (by intro h; cases h) (by intro h; cases h)),
      (fun k ↦ lG (.q 0 k) rfl rfl (by intro h; cases h) (by intro h; cases h),
       fun k ↦ lG (.qR 0 k) rfl rfl (by intro h; cases h) (by intro h; cases h)),
      (fun k ↦ lG (.q 1 k) rfl rfl (by intro h; cases h) (by intro h; cases h),
       fun k ↦ lG (.qR 1 k) rfl rfl (by intro h; cases h) (by intro h; cases h)),
      (fun k ↦ lG (.rel1 k) rfl rfl (by intro h; cases h) (by intro h; cases h),
       fun k ↦ lG (.rel1S k) rfl rfl (by intro h; cases h) (by intro h; cases h)),
      (lG .rel2 rfl rfl (by intro h; cases h) (by intro h; cases h),
       lG .rel2S rfl rfl (by intro h; cases h) (by intro h; cases h))))
  invFun p :=
    (fun ⟨w, hw5⟩ ↦
      match w with
      | ⟨0, _⟩ => p.1.1.1.1
      | ⟨1, _⟩ => p.1.1.1.2
      | ⟨2, _⟩ => p.1.2.1.1.1
      | ⟨3, _⟩ => p.1.2.1.1.2
      | ⟨4, _⟩ => p.1.2.2.2
      | ⟨5, _⟩ => False.elim (hw5 rfl)
      | ⟨6, _⟩ => p.1.2.2.1.1.1
      | ⟨7, _⟩ => p.1.2.2.1.1.2,
     fun ⟨⟨⟨⟨l, hl0⟩, hl2⟩, hng⟩, hnt⟩ ↦
      match l with
      | .kron b isX =>
        match b, isX with
        | ⟨0, _⟩, true => p.1.1.2.1
        | ⟨0, _⟩, false => p.1.1.2.2
        | ⟨1, _⟩, true => p.1.2.1.2.1
        | ⟨1, _⟩, false => p.1.2.1.2.2
        | ⟨2, _⟩, true => p.1.2.2.1.2.1
        | ⟨2, _⟩, false => p.1.2.2.1.2.2
      | .h1 => p.2.1.1
      | .h0 => p.2.1.2
      | .abv w k =>
        match w with
        | ⟨0, _⟩ => p.2.2.1.1 k
        | ⟨1, _⟩ => p.2.2.2.1.1 k
        | ⟨2, _⟩ => False.elim (by simp [labelLayer] at hl2)
      | .abvR w k =>
        match w with
        | ⟨0, _⟩ => p.2.2.1.2 k
        | ⟨1, _⟩ => p.2.2.2.1.2 k
        | ⟨2, _⟩ => False.elim (by simp [labelLayer] at hl2)
      | .c k => p.2.2.2.2.1.1 k
      | .cR k => p.2.2.2.2.1.2 k
      | .q w k =>
        match w with
        | ⟨0, _⟩ => p.2.2.2.2.2.1.1 k
        | ⟨1, _⟩ => p.2.2.2.2.2.2.1.1 k
      | .qR w k =>
        match w with
        | ⟨0, _⟩ => p.2.2.2.2.2.1.2 k
        | ⟨1, _⟩ => p.2.2.2.2.2.2.1.2 k
      | .rel1 k => p.2.2.2.2.2.2.2.1.1 k
      | .rel1S k => p.2.2.2.2.2.2.2.1.2 k
      | .rel2 => p.2.2.2.2.2.2.2.2.1
      | .rel2S => p.2.2.2.2.2.2.2.2.2
      | .g => False.elim (hng rfl)
      | .t => False.elim (hnt rfl)
      | .eta => False.elim (by simp [P1Label.isPin] at hl0)
      | .iota1 | .iota00 | .iota01 | .iotaR0 | .iotaRX | .iotaRY
      | .mn _ | .mnR _ _ | .vz _ _ | .vzR _ _
      | .rel3 _ | .rel3S _ | .rel4 _ | .rel4S _ | .rel4U _ | .rel4W
      | .rel5 _ | .rel5S _ | .rel6 _ | .rel6S _ | .rel7_1 | .rel7_0 | .rel7S _ =>
        False.elim (by simp [labelLayer] at hl2))
  left_inv x := Prod.ext
    (funext fun ⟨w, hw5⟩ ↦ by
      fin_cases w
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact False.elim (hw5 rfl)
      · rfl
      · rfl)
    (funext fun ⟨⟨⟨⟨l, hl0⟩, hl2⟩, hng⟩, hnt⟩ ↦ by
      cases l with
      | kron b isX => fin_cases b <;> cases isX <;> rfl
      | h1 | h0 | c _ | cR _ | rel1 _ | rel1S _ | rel2 | rel2S => rfl
      | abv w _ => fin_cases w; rfl; rfl; exact False.elim (by simp [labelLayer] at hl2)
      | abvR w _ => fin_cases w; rfl; rfl; exact False.elim (by simp [labelLayer] at hl2)
      | q w _ => fin_cases w <;> rfl
      | qR w _ => fin_cases w <;> rfl
      | g => exact False.elim (hng rfl)
      | t => exact False.elim (hnt rfl)
      | eta => exact False.elim (by simp [P1Label.isPin] at hl0)
      | _ => exact False.elim (by simp [labelLayer] at hl2))
  right_inv p := by
    rcases p with ⟨⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩, _⟩,
      ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩⟩
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Step 1 of `gRawToBlocksEquiv`: apply `R`-splittings and regroup into the 17 pre-block tuples. -/
def gRawSplitEquiv (i j : ℕ) (s : ℤ) :
    GNoTRawX R i j s ≃ₗ[R]
      (((((Fin 3 → Hom2 R (graphDim0 i 1) (graphDim1 i 1) 1 0 (-1 + (s - 1))) ×
          (Fin 4 → Hom2 R (graphDim0 i 0) (graphDim1 i 0) 1 0 (-2 + (s - 1)))) ×
         (Hom2 R (graphDim0 i 1) (graphDim1 i 1) 3 0 (0 + (s - 1)) ×
          Hom2 R (graphDim0 i 0) (graphDim1 i 0) 4 0 (-1 + (s - 1)))) ×
        (((Fin 4 → Hom2 R (r1Dim0_3 i) (graphDim1 i 3) 1 0 (0 + (s - 1))) ×
          (Fin 5 → Hom2 R (r1Dim0_2 i) (graphDim1 i 2) 1 0 (-1 + (s - 1)))) ×
         ((Hom2 R (r1Dim0_2 i) (graphDim1 i 2) 3 0 s × Hom2 R (r1Dim0_3 i) (graphDim1 i 3) 4 0 s) ×
          (Hom2 R (r1Dim0_2 i) (graphDim1 i 2) 4 0 (0 + (s - 1)) × Hom2 R (r1Dim0_2 i) (graphDim1 i 2) 4 0 (0 + (s - 1)))))) ×
       (((Hom2 R 4 0 (j + 3) 0 (-1 + (s - 1)) × Hom2 R 3 0 (j + 4) 0 (-2 + (s - 1))) ×
         (((Fin 3 → Hom2 R 4 0 1 0 (0 + (s - 1))) × (Fin 4 → Hom2 R 3 0 1 0 (-1 + (s - 1)))) ×
          ((Fin 3 → Hom2 R 4 0 1 0 (0 + (s - 1))) × (Fin 4 → Hom2 R 3 0 1 0 (-1 + (s - 1)))))) ×
        ((Hom2 R 3 0 (r1Dim0_2 j) (graphDim1 j 2) s × Hom2 R 4 0 (r1Dim0_3 j) (graphDim1 j 3) s) ×
         (Hom2 R 3 0 (r1Dim0_3 j) (graphDim1 j 3) (0 + (s - 1)) × Hom2 R 3 0 (r1Dim0_3 j) (graphDim1 j 3) (0 + (s - 1)))))) ×
      ((((Fin 4 → Hom2 R 4 0 1 0 (0 + (s - 1))) × (Fin 5 → Hom2 R 3 0 1 0 (-1 + (s - 1)))) ×
        ((Hom2 R 3 0 3 0 s × Hom2 R 4 0 4 0 s) ×
         (Hom2 R 3 0 4 0 (0 + (s - 1)) × Hom2 R 3 0 4 0 (0 + (s - 1))))) ×
       (((Hom2 R (graphDim0 i 1) (graphDim1 i 1) (r1Dim0_2 j) (graphDim1 j 2) (0 + (s - 1)) ×
          Hom2 R (graphDim0 i 0) (graphDim1 i 0) (r1Dim0_3 j) (graphDim1 j 3) (-1 + (s - 1))) ×
         ((VHom R i j 0 s × VHom R i j 1 s) ×
          (AHom R i j ⟨.kron 0 true, rfl⟩ s × AHom R i j ⟨.kron 0 false, rfl⟩ s))) ×
        (((Hom2 R (r1Dim0_3 i) (graphDim1 i 3) (j + 3) 0 (-1 + (s - 1)) ×
           Hom2 R (r1Dim0_2 i) (graphDim1 i 2) (j + 4) 0 (-2 + (s - 1))) ×
          ((((Fin 3 → Hom2 R (r1Dim0_3 i) (graphDim1 i 3) 1 0 (0 + (s - 1))) ×
             (Fin 4 → Hom2 R (r1Dim0_2 i) (graphDim1 i 2) 1 0 (-1 + (s - 1)))) ×
            ((Fin 3 → Hom2 R (r1Dim0_3 i) (graphDim1 i 3) 1 0 (0 + (s - 1))) ×
             (Fin 4 → Hom2 R (r1Dim0_2 i) (graphDim1 i 2) 1 0 (-1 + (s - 1))))) ×
           ((Hom2 R (r1Dim0_2 i) (graphDim1 i 2) (r1Dim0_2 j) (graphDim1 j 2) s ×
             Hom2 R (r1Dim0_3 i) (graphDim1 i 3) (r1Dim0_3 j) (graphDim1 j 3) s) ×
            (Hom2 R (r1Dim0_2 i) (graphDim1 i 2) (r1Dim0_3 j) (graphDim1 j 3) (0 + (s - 1)) ×
             Hom2 R (r1Dim0_2 i) (graphDim1 i 2) (r1Dim0_3 j) (graphDim1 j 3) (0 + (s - 1)))))) ×
         (((((Fin 3 → AHom R i j ⟨.q 0 0, rfl⟩ s) × (Fin 2 → AHom R i j ⟨.qR 0 0, rfl⟩ s)) ×
            ((Fin 3 → AHom R i j ⟨.q 1 0, rfl⟩ s) × (Fin 2 → AHom R i j ⟨.qR 1 0, rfl⟩ s))) ×
           ((VHom R i j 6 s × VHom R i j 7 s) ×
            (AHom R i j ⟨.kron 2 true, rfl⟩ s × AHom R i j ⟨.kron 2 false, rfl⟩ s))) ×
          VHom R i j 4 s)))) :=
  let sV2 := hom2RSplit R (r1Dim0_2 i) (graphDim1 i 2) 3 (r1Dim0_2 j) (graphDim1 j 2) 3 s
  let sV3 := hom2RSplit R (r1Dim0_3 i) (graphDim1 i 3) 4 (r1Dim0_3 j) (graphDim1 j 3) 4 s
  let sK1 := hom2RSplit R (r1Dim0_2 i) (graphDim1 i 2) 3 (r1Dim0_3 j) (graphDim1 j 3) 4 (0 + (s - 1))
  let sH1 := hom2SplitCod0 R (graphDim0 i 1) (graphDim1 i 1) (r1Dim0_2 j) 3 (graphDim1 j 2) (0 + (s - 1))
  let sH0 := hom2SplitCod0 R (graphDim0 i 0) (graphDim1 i 0) (r1Dim0_3 j) 4 (graphDim1 j 3) (-1 + (s - 1))
  let sAbv := hom2SplitDom0 R (r1Dim0_3 i) 4 (graphDim1 i 3) 1 0 (0 + (s - 1))
  let sAbvR := hom2SplitDom0 R (r1Dim0_2 i) 3 (graphDim1 i 2) 1 0 (-1 + (s - 1))
  let sRel2 := hom2SplitDom0 R (r1Dim0_3 i) 4 (graphDim1 i 3) (j + 3) 0 (-1 + (s - 1))
  let sRel2S := hom2SplitDom0 R (r1Dim0_2 i) 3 (graphDim1 i 2) (j + 4) 0 (-2 + (s - 1))
  { toFun := fun x ↦
      let v2 := sV2 x.1.2.1.1.1; let v3 := sV3 x.1.2.1.1.2
      let k1x := sK1 x.1.2.1.2.1; let k1y := sK1 x.1.2.1.2.2
      let h1 := sH1 x.2.1.1; let h0 := sH0 x.2.1.2
      let r2 := sRel2 x.2.2.2.2.2.2.2.2.1; let r2S := sRel2S x.2.2.2.2.2.2.2.2.2
      ((((x.2.2.2.2.2.2.2.1, (h1.2, h0.2)),
         ((fun k ↦ (sAbv (x.2.2.2.2.1.1 k)).1, fun k ↦ (sAbvR (x.2.2.2.2.1.2 k)).1),
          ((v2.1.2, v3.1.2), (k1x.1.2, k1y.1.2)))),
        (((r2.2, r2S.2),
          ((fun k ↦ (sAbv (x.2.2.1.1 k)).2, fun k ↦ (sAbvR (x.2.2.1.2 k)).2),
           (fun k ↦ (sAbv (x.2.2.2.1.1 k)).2, fun k ↦ (sAbvR (x.2.2.2.1.2 k)).2))),
         ((v2.2.1, v3.2.1), (k1x.2.1, k1y.2.1)))),
       ((((fun k ↦ (sAbv (x.2.2.2.2.1.1 k)).2, fun k ↦ (sAbvR (x.2.2.2.2.1.2 k)).2),
          ((v2.2.2, v3.2.2), (k1x.2.2, k1y.2.2))),
         (((h1.1, h0.1), x.1.1),
          (((r2.1, r2S.1),
            (((fun k ↦ (sAbv (x.2.2.1.1 k)).1, fun k ↦ (sAbvR (x.2.2.1.2 k)).1),
              (fun k ↦ (sAbv (x.2.2.2.1.1 k)).1, fun k ↦ (sAbvR (x.2.2.2.1.2 k)).1)),
             ((v2.1.1, v3.1.1), (k1x.1.1, k1y.1.1)))),
           (((x.2.2.2.2.2.1, x.2.2.2.2.2.2.1), x.1.2.2.1),
            x.1.2.2.2))))))
    invFun := fun y ↦
      let rPO := y.1.1.2.2
      let rOP := y.1.2.2
      let rOO := y.2.1.2
      let rPP := y.2.2.2.1.2.2
      let hP := y.2.2.1.1
      let hO := y.1.1.1.2
      let aP := y.2.2.2.1.2.1.1
      let bP := y.2.2.2.1.2.1.2
      let aO := y.1.2.1.2.1
      let bO := y.1.2.1.2.2
      let cP := y.1.1.2.1
      let cO := y.2.1.1
      let rel2P := y.2.2.2.1.1
      let rel2O := y.1.2.1.1
      ((y.2.2.1.2,
        ((sV2.symm ((rPP.1.1, rPO.1.1), (rOP.1.1, rOO.1.1)),
          sV3.symm ((rPP.1.2, rPO.1.2), (rOP.1.2, rOO.1.2))),
         (sK1.symm ((rPP.2.1, rPO.2.1), (rOP.2.1, rOO.2.1)),
          sK1.symm ((rPP.2.2, rPO.2.2), (rOP.2.2, rOO.2.2)))),
        y.2.2.2.2.1.2,
        y.2.2.2.2.2),
       ((sH1.symm (hP.1, hO.1), sH0.symm (hP.2, hO.2)),
        (fun k ↦ sAbv.symm (aP.1 k, aO.1 k), fun k ↦ sAbvR.symm (aP.2 k, aO.2 k)),
        (fun k ↦ sAbv.symm (bP.1 k, bO.1 k), fun k ↦ sAbvR.symm (bP.2 k, bO.2 k)),
        (fun k ↦ sAbv.symm (cP.1 k, cO.1 k), fun k ↦ sAbvR.symm (cP.2 k, cO.2 k)),
        y.2.2.2.2.1.1.1,
        y.2.2.2.2.1.1.2,
        y.1.1.1.1,
        (sRel2.symm (rel2P.1, rel2O.1), sRel2S.symm (rel2P.2, rel2O.2))))
    left_inv := fun x ↦ by
      dsimp only
      refine Prod.ext (Prod.ext rfl (Prod.ext (Prod.ext (Prod.ext (sV2.symm_apply_apply _) (sV3.symm_apply_apply _))
        (Prod.ext (sK1.symm_apply_apply _) (sK1.symm_apply_apply _))) (Prod.ext rfl rfl)))
        (Prod.ext (Prod.ext (sH1.symm_apply_apply _) (sH0.symm_apply_apply _))
          (Prod.ext (Prod.ext (funext fun k ↦ sAbv.symm_apply_apply _) (funext fun k ↦ sAbvR.symm_apply_apply _))
            (Prod.ext (Prod.ext (funext fun k ↦ sAbv.symm_apply_apply _) (funext fun k ↦ sAbvR.symm_apply_apply _))
              (Prod.ext (Prod.ext (funext fun k ↦ sAbv.symm_apply_apply _) (funext fun k ↦ sAbvR.symm_apply_apply _))
                (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl
                  (Prod.ext (sRel2.symm_apply_apply _) (sRel2S.symm_apply_apply _)))))))))
    right_inv := fun y ↦ by
      dsimp only
      simp only [LinearEquiv.apply_symm_apply]
    map_add' := fun x y ↦ by
      dsimp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
      simp only [map_add]; rfl
    map_smul' := fun c x ↦ by
      dsimp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply]
      simp only [map_smul]; rfl }

/-- Complete `LinearEquiv` from `GNoTRawX R i j s` to the 17-block canonical carrier `GBlocksX R i j s`. -/
def gRawToBlocksEquiv (i j : ℕ) (s : ℤ) : GNoTRawX R i j s ≃ₗ[R] GBlocksX R i j s :=
  let hp0i := graphDim_p0 i; let hp1i := graphDim_p1 i
  let hp0j := graphDim_p0 j; let hp1j := graphDim_p1 j
  let hr2i := graphDim_r2 i; let hr3i := graphDim_r3 i
  let hr2j := graphDim_r2 j; let hr3j := graphDim_r3 j
  let eP := packKronRHom R (.pKind i) (.pKind j) s hp0i.1 hp0i.2 hp1i.1 hp1i.2 hp0j.1 hp0j.2 hp1j.1 hp1j.2
  let eRPP := packKronRHom R (.pPrimeKind i) (.pPrimeKind j) s hr2i.1 hr2i.2 hr3i.1 hr3i.2 hr2j.1 hr2j.2 hr3j.1 hr3j.2
  let eRPO := packKronRHom R (.pPrimeKind i) (.poly 3) s hr2i.1 hr2i.2 hr3i.1 hr3i.2 rfl rfl rfl rfl
  let eROP := packKronRHom R (.poly 3) (.pPrimeKind j) s rfl rfl rfl rfl hr2j.1 hr2j.2 hr3j.1 hr3j.2
  let eROO := packKronRHom R (.poly 3) (.poly 3) s rfl rfl rfl rfl rfl rfl rfl rfl
  let eQ := packKronRHom R (.poly (i + 3)) (.poly (j + 3)) s rfl rfl rfl rfl rfl rfl rfl rfl
  let eHP := packKronBilin R (.pKind i) (.pPrimeKind j) 1 0 (-1) s hp0i.1 hp0i.2 hp1i.1 hp1i.2 hr2j.1 hr2j.2 hr3j.1 hr3j.2 (by omega) (by omega)
  let eHO := packKronBilin R (.pKind i) (.poly 3) 1 0 (-1) s hp0i.1 hp0i.2 hp1i.1 hp1i.2 rfl rfl rfl rfl (by omega) (by omega)
  let eAP := packLeftSym R 3 (.pPrimeKind i) 1 0 (-1) s hr2i.1 hr2i.2 hr3i.1 hr3i.2 (by omega) (by omega)
  let eAO := packLeftSym R 3 (.poly 3) 1 0 (-1) s rfl rfl rfl rfl (by omega) (by omega)
  let eCP := packLeftSym R 4 (.pPrimeKind i) 1 0 (-1) s hr2i.1 hr2i.2 hr3i.1 hr3i.2 (by omega) (by omega)
  let eCO := packLeftSym R 4 (.poly 3) 1 0 (-1) s rfl rfl rfl rfl (by omega) (by omega)
  let eRel1 := packLeftSym R 3 (.pKind i) 2 (-1) (-2) s hp0i.1 hp0i.2 hp1i.1 hp1i.2 (by omega) (by omega)
  let eRel2P := packKronBilin R (.pPrimeKind i) (.poly (j + 3)) 2 (-1) (-2) s hr2i.1 hr2i.2 hr3i.1 hr3i.2 rfl rfl rfl rfl (by omega) (by omega)
  let eRel2O := packKronBilin R (.poly 3) (.poly (j + 3)) 2 (-1) (-2) s rfl rfl rfl rfl rfl rfl rfl rfl (by omega) (by omega)
  let eQ0 := packRightSymQ R j s
  let eU : VHom R i j 4 s ≃ₗ[R] (SDR.singleComplex (R := R) 0 R).X s := v45Equiv R i j 4 (Or.inl rfl) s
  (gRawSplitEquiv R i j s).trans
    (LinearEquiv.prodCongr
      (LinearEquiv.prodCongr
        (LinearEquiv.prodCongr (LinearEquiv.prodCongr eRel1 eHO) (LinearEquiv.prodCongr eCP eRPO))
        (LinearEquiv.prodCongr (LinearEquiv.prodCongr eRel2O (LinearEquiv.prodCongr eAO eAO)) eROP))
      (LinearEquiv.prodCongr
        (LinearEquiv.prodCongr eCO eROO)
        (LinearEquiv.prodCongr
          (LinearEquiv.prodCongr eHP eP)
          (LinearEquiv.prodCongr
            (LinearEquiv.prodCongr eRel2P (LinearEquiv.prodCongr (LinearEquiv.prodCongr eAP eAP) eRPP))
            (LinearEquiv.prodCongr (LinearEquiv.prodCongr (LinearEquiv.prodCongr eQ0 eQ0) eQ) eU)))))

/-- Complete linear equivalence `(gNoTComplex R i j).X s ≃ₗ[R] GBlocksX R i j s`. -/
def gNoTToBlocksEquiv (i j : ℕ) (s : ℤ) : (gNoTComplex R i j).X s ≃ₗ[R] GBlocksX R i j s :=
  (gNoTUnpackEquiv R i j s).trans (gRawToBlocksEquiv R i j s)

/-- Transport `gNoTComplex R i j` to the 17-block complex `gBlocksComplex R i j`. -/
def gBlocksComplex (i j : ℕ) : GradedComplex R where
  X := GBlocksX R i j
  add _ := inferInstance
  mod _ := inferInstance
  d s := (gNoTToBlocksEquiv R i j (s + 1)).toLinearMap.comp
    (((gNoTComplex R i j).d s).comp (gNoTToBlocksEquiv R i j s).symm.toLinearMap)
  d_comp s x := by
    change gNoTToBlocksEquiv R i j (s + 1 + 1)
      ((gNoTComplex R i j).d (s + 1) ((gNoTToBlocksEquiv R i j (s + 1)).symm
        (gNoTToBlocksEquiv R i j (s + 1) ((gNoTComplex R i j).d s ((gNoTToBlocksEquiv R i j s).symm x))))) = 0
    rw [(gNoTToBlocksEquiv R i j (s + 1)).symm_apply_apply, (gNoTComplex R i j).d_comp, map_zero]

/-- Canonical `GradedIso` between `gNoTComplex R i j` and `gBlocksComplex R i j`. -/
def gNoTToBlocksIso (i j : ℕ) : GradedIso (gNoTComplex R i j) (gBlocksComplex R i j) where
  e := gNoTToBlocksEquiv R i j
  comm s x := by
    change gNoTToBlocksEquiv R i j (s + 1)
      ((gNoTComplex R i j).d s ((gNoTToBlocksEquiv R i j s).symm (gNoTToBlocksEquiv R i j s x))) =
      gNoTToBlocksEquiv R i j (s + 1) ((gNoTComplex R i j).d s x)
    rw [(gNoTToBlocksEquiv R i j s).symm_apply_apply]

/-- Embed a 17-block element directly into `P1Var0`. -/
def gBlocksToP1Var (i j : ℕ) (s : ℤ) (b : GBlocksX R i j s) : P1Var0 R i j s :=
  gNoTToP1Var R i j s ((gNoTToBlocksEquiv R i j s).symm b)

end BlocksDecomp

/-! ## Section 4: Exact block differentials and contractions of `GOcod`, `GOdom`, `GOO` -/

section GraphBasis

/-! ### 4.1 Universal `KronKind` basis vectors and `hom2ToMat` coordinate bridge -/

private lemma polyMulX_singleG (b : ℕ) (u : Fin b) :
    polyMulX R b (Pi.single u 1) = Pi.single u.castSucc 1 := by
  funext j
  change (if h : j.1 < b then (Pi.single u (1 : R) : Fin b → R) ⟨j.1, h⟩ else 0) =
    (Pi.single u.castSucc (1 : R) : Fin (b + 1) → R) j
  by_cases hj : j.1 < b
  · rw [dif_tG hj, Pi.single_apply, Pi.single_apply]
    have hiff : (⟨j.1, hj⟩ : Fin b) = u ↔ j = u.castSucc := by simp [Fin.ext_iff]
    by_cases he : j = u.castSucc
    · simp [he, hiff.mpr he]
    · simp [he, mt hiff.mp he]
  · rw [dif_fG hj, Pi.single_apply]
    have hne : j ≠ u.castSucc := fun heq ↦ hj (by have := congrArg Fin.val heq; simp at this; omega)
    simp [hne]

private lemma polyMulY_singleG (b : ℕ) (u : Fin b) :
    polyMulY R b (Pi.single u 1) = Pi.single u.succ 1 := by
  funext j
  change (if h : 0 < j.1 then (Pi.single u (1 : R) : Fin b → R) ⟨j.1 - 1, by omega⟩ else 0) =
    (Pi.single u.succ (1 : R) : Fin (b + 1) → R) j
  by_cases hj : 0 < j.1
  · rw [dif_tG hj, Pi.single_apply, Pi.single_apply]
    have hiff : (⟨j.1 - 1, by omega⟩ : Fin b) = u ↔ j = u.succ := by simp [Fin.ext_iff]; omega
    by_cases he : j = u.succ
    · simp [he, hiff.mpr he]
    · simp [he, mt hiff.mp he]
  · rw [dif_fG hj, Pi.single_apply]
    have hne : j ≠ u.succ := fun heq ↦ hj (by have := congrArg Fin.val heq; simp at this; omega)
    simp [hne]

private lemma dualMulX_singleG (m : ℕ) (u : Fin (m + 1)) :
    dualMulX R m (Pi.single u 1) = if h : u.1 < m then Pi.single ⟨u.1, h⟩ 1 else 0 := by
  funext k
  change (Pi.single u (1 : R) : Fin (m + 1) → R) k.castSucc = _
  by_cases hu : u.1 < m
  · rw [dif_tG hu, Pi.single_apply, Pi.single_apply]
    have hiff : k.castSucc = u ↔ k = ⟨u.1, hu⟩ := by simp [Fin.ext_iff]
    by_cases he : k = ⟨u.1, hu⟩
    · simp [he, hiff.mpr he]
    · simp [he, mt hiff.mp he]
  · rw [dif_fG hu, Pi.single_apply]
    have hne : k.castSucc ≠ u := fun heq ↦ hu (by have := congrArg Fin.val heq; simp at this; omega)
    simp [hne]

private lemma dualMulY_singleG (m : ℕ) (u : Fin (m + 1)) :
    dualMulY R m (Pi.single u 1) = if h : 0 < u.1 then Pi.single ⟨u.1 - 1, by omega⟩ 1 else 0 := by
  funext k
  change (Pi.single u (1 : R) : Fin (m + 1) → R) k.succ = _
  by_cases hu : 0 < u.1
  · rw [dif_tG hu, Pi.single_apply, Pi.single_apply]
    have hiff : k.succ = u ↔ k = ⟨u.1 - 1, by omega⟩ := by simp [Fin.ext_iff]; omega
    by_cases he : k = ⟨u.1 - 1, by omega⟩
    · rw [if_pos (hiff.mpr he), if_pos he]
    · rw [if_neg (mt hiff.mp he), if_neg he]
  · rw [dif_fG hu, Pi.single_apply]
    have hne : k.succ ≠ u := fun heq ↦ hu (by have := congrArg Fin.val heq; simp at this; omega)
    simp [hne]

/-- Basis vector of a `KronKind` inside `(Fin a0 → R) × (Fin a1 → R)` (purely deg `0` for `.poly`,
purely deg `1` for `.dual`). -/
def kronPairVec (K : KronKind) {a0 a1 a : ℕ}
    (ha0 : a0 = K.deg0Dim a) (ha1 : a1 = K.deg1Dim a) (u : Fin a) :
    (Fin a0 → R) × (Fin a1 → R) :=
  match K with
  | .poly _ => (Pi.single ⟨u.1, by rw [ha0]; exact u.2⟩ 1, 0)
  | .dual _ => (0, Pi.single ⟨u.1, by rw [ha1]; exact u.2⟩ 1)

/-- Coordinate projection of `(Fin b0 → R) × (Fin b1 → R)` onto a `KronKind` coordinate `v`. -/
def kronPairEval (K : KronKind) {b0 b1 b : ℕ}
    (hb0 : b0 = K.deg0Dim b) (hb1 : b1 = K.deg1Dim b)
    (x : (Fin b0 → R) × (Fin b1 → R)) (v : Fin b) : R :=
  match K with
  | .poly _ => x.1 ⟨v.1, by rw [hb0]; exact v.2⟩
  | .dual _ => x.2 ⟨v.1, by rw [hb1]; exact v.2⟩

lemma kronPairEval_add (K : KronKind) {b0 b1 b : ℕ}
    (hb0 : b0 = K.deg0Dim b) (hb1 : b1 = K.deg1Dim b)
    (x y : (Fin b0 → R) × (Fin b1 → R)) (v : Fin b) :
    kronPairEval R K hb0 hb1 (x + y) v =
      kronPairEval R K hb0 hb1 x v + kronPairEval R K hb0 hb1 y v := by
  cases K <;> rfl

lemma kronPairEval_sub (K : KronKind) {b0 b1 b : ℕ}
    (hb0 : b0 = K.deg0Dim b) (hb1 : b1 = K.deg1Dim b)
    (x y : (Fin b0 → R) × (Fin b1 → R)) (v : Fin b) :
    kronPairEval R K hb0 hb1 (x - y) v =
      kronPairEval R K hb0 hb1 x v - kronPairEval R K hb0 hb1 y v := by
  cases K <;> rfl

lemma kronPairEval_neg (K : KronKind) {b0 b1 b : ℕ}
    (hb0 : b0 = K.deg0Dim b) (hb1 : b1 = K.deg1Dim b)
    (x : (Fin b0 → R) × (Fin b1 → R)) (v : Fin b) :
    kronPairEval R K hb0 hb1 (-x) v = -kronPairEval R K hb0 hb1 x v := by
  cases K <;> rfl

lemma kronPairEval_smul (K : KronKind) {b0 b1 b : ℕ}
    (hb0 : b0 = K.deg0Dim b) (hb1 : b1 = K.deg1Dim b)
    (c : R) (x : (Fin b0 → R) × (Fin b1 → R)) (v : Fin b) :
    kronPairEval R K hb0 hb1 (c • x) v = c * kronPairEval R K hb0 hb1 x v := by
  cases K <;> rfl

lemma kronPairEval_zero (K : KronKind) {b0 b1 b : ℕ}
    (hb0 : b0 = K.deg0Dim b) (hb1 : b1 = K.deg1Dim b) (v : Fin b) :
    kronPairEval R K hb0 hb1 0 v = 0 := by
  cases K <;> rfl

/-- Universal evaluation: `hom2ToMat f h u v` equals `kronPairEval (f.toLM (kronPairVec u)) v`. -/
lemma hom2ToMat_apply_eq (K1 K2 : KronKind) {a0 a1 a b0 b1 b : ℕ} {d s q : ℤ}
    (ha0 : a0 = K1.deg0Dim a) (ha1 : a1 = K1.deg1Dim a)
    (hb0 : b0 = K2.deg0Dim b) (hb1 : b1 = K2.deg1Dim b)
    (hd : d = K2.deg - K1.deg ↔ s = q)
    (f : Hom2 R a0 a1 b0 b1 d) (h : PLift (s = q)) (u : Fin a) (v : Fin b) :
    hom2ToMat R K1 K2 s q ha0 ha1 hb0 hb1 hd f h u v =
      kronPairEval R K2 hb0 hb1 (f.toLM (kronPairVec R K1 ha0 ha1 u)) v := by
  cases K1 <;> cases K2 <;>
  · dsimp only [KronKind.deg0Dim, KronKind.deg1Dim, KronKind.deg] at ha0 ha1 hb0 hb1 hd
    subst a0; subst a1; subst b0; subst b1
    have hd' : d = _ := hd.mpr h.down
    dsimp only [hom2ToMat, LinearEquiv.trans_apply, hom2Congr, hom2KronEquiv,
      kronPairVec, kronPairEval, Hom2.toLM, LinearMap.coe_mk, AddHom.coe_mk,
      LinearEquiv.coe_mk, Equiv.coe_fn_mk, finLinEquiv]
    simp [hd']; rfl

/-- Universal inverse evaluation: `kronPairEval ((hom2ToMat.symm M).toLM (kronPairVec u)) v`. -/
lemma kronPairEval_hom2ToMat_symm (K1 K2 : KronKind) {a0 a1 a b0 b1 b : ℕ} {d s q : ℤ}
    (ha0 : a0 = K1.deg0Dim a) (ha1 : a1 = K1.deg1Dim a)
    (hb0 : b0 = K2.deg0Dim b) (hb1 : b1 = K2.deg1Dim b)
    (hd : d = K2.deg - K1.deg ↔ s = q)
    (M : PLift (s = q) → Fin a → Fin b → R) (u : Fin a) (v : Fin b) :
    kronPairEval R K2 hb0 hb1 (((hom2ToMat R K1 K2 s q ha0 ha1 hb0 hb1 hd).symm M).toLM
      (kronPairVec R K1 ha0 ha1 u)) v =
    if h : s = q then M ⟨h⟩ u v else 0 := by
  by_cases h : s = q
  · rw [dif_tG h, ← hom2ToMat_apply_eq R K1 K2 ha0 ha1 hb0 hb1 hd _ ⟨h⟩ u v,
      (hom2ToMat R K1 K2 s q ha0 ha1 hb0 hb1 hd).apply_symm_apply]
  · rw [dif_fG h]
    cases K1 <;> cases K2 <;>
    · dsimp only [KronKind.deg0Dim, KronKind.deg1Dim, KronKind.deg] at ha0 ha1 hb0 hb1 hd
      subst a0; subst a1; subst b0; subst b1
      have hd' : ¬ (d = _) := fun h1 ↦ h (hd.mp h1)
      dsimp only [hom2ToMat, LinearEquiv.trans_symm, LinearEquiv.trans_apply, hom2Congr,
        hom2KronEquiv, kronPairVec, kronPairEval, Hom2.toLM, LinearMap.coe_mk, AddHom.coe_mk,
        LinearEquiv.coe_symm_mk]
      split_ifs <;> first | (exfalso; apply hd'; omega) | rfl | (simp; try rfl)

/-- Universal `singleV` membership: `singleV w (kronPairVec K u) ∈ (graphRaw R n).degSub K.deg`. -/
lemma singleV_kronPairVec_mem (n : ℕ) (w : Fin 8) (K : KronKind) {a : ℕ}
    (ha0 : graphDim0 n w = K.deg0Dim a) (ha1 : graphDim1 n w = K.deg1Dim a) (u : Fin a) :
    singleV R (graphRaw R n) w (kronPairVec R K ha0 ha1 u) ∈ (graphRaw R n).degSub K.deg := by
  cases K with
  | poly _ => exact singleV_deg0_mem R (graphRaw R n) w _
  | dual _ => exact singleV_deg1_mem R (graphRaw R n) w _

/-! ### 4.2 Concrete basis vectors & projections on `graphRaw R n` for `P, P', O, E, H, Q` -/

/-- Basis vector of `P_n` at vertex `0` (`dimTgt`). -/
def pTgtVec (n : ℕ) (u : Fin (KronKind.pKind n).dimTgt) : (graphRaw R n).Carrier :=
  singleV R (graphRaw R n) 0 (kronPairVec R (.pKind n) (graphDim_p0 n).1 (graphDim_p0 n).2 u)

/-- Basis vector of `P_n` at vertex `1` (`dimSrc`). -/
def pSrcVec (n : ℕ) (u : Fin (KronKind.pKind n).dimSrc) : (graphRaw R n).Carrier :=
  singleV R (graphRaw R n) 1 (kronPairVec R (.pKind n) (graphDim_p1 n).1 (graphDim_p1 n).2 u)

/-- Projection onto `P_n` at vertex `0` (`dimTgt`). -/
def pTgtEval (n : ℕ) (x : (graphRaw R n).Carrier) (v : Fin (KronKind.pKind n).dimTgt) : R :=
  kronPairEval R (.pKind n) (graphDim_p0 n).1 (graphDim_p0 n).2 (x 0) v

/-- Projection onto `P_n` at vertex `1` (`dimSrc`). -/
def pSrcEval (n : ℕ) (x : (graphRaw R n).Carrier) (v : Fin (KronKind.pKind n).dimSrc) : R :=
  kronPairEval R (.pKind n) (graphDim_p1 n).1 (graphDim_p1 n).2 (x 1) v

/-- Embed `(Fin a0 → R) × (Fin a1 → R)` into the left (`P'_n`) summand of `(Fin (a0 + c) → R) × (Fin a1 → R)`. -/
def leftSumPair {a0 c a1 : ℕ} (p : (Fin a0 → R) × (Fin a1 → R)) : (Fin (a0 + c) → R) × (Fin a1 → R) :=
  ((finSplitEquiv R a0 c).symm (p.1, 0), p.2)

/-- Embed `(Fin c → R) × (Fin 0 → R)` into the right (`O_n`) summand of `(Fin (a0 + c) → R) × (Fin a1 → R)`. -/
def rightSumPair {a0 c a1 : ℕ} (p : (Fin c → R) × (Fin 0 → R)) : (Fin (a0 + c) → R) × (Fin a1 → R) :=
  ((finSplitEquiv R a0 c).symm (0, p.1), 0)

/-- Basis vector of `P'_n` at vertex `2` (`dimTgt`). -/
def ppTgtVec (n : ℕ) (u : Fin (KronKind.pPrimeKind n).dimTgt) : (graphRaw R n).Carrier :=
  singleV R (graphRaw R n) 2
    (leftSumPair R (c := 3) (kronPairVec R (.pPrimeKind n) (graphDim_r2 n).1 (graphDim_r2 n).2 u))

/-- Basis vector of `P'_n` at vertex `3` (`dimSrc`). -/
def ppSrcVec (n : ℕ) (u : Fin (KronKind.pPrimeKind n).dimSrc) : (graphRaw R n).Carrier :=
  singleV R (graphRaw R n) 3
    (leftSumPair R (c := 4) (kronPairVec R (.pPrimeKind n) (graphDim_r3 n).1 (graphDim_r3 n).2 u))

/-- Basis vector of `O_n = 𝒪(2)` at vertex `2` (`Fin 3`). -/
def oTgtVec (n : ℕ) (u : Fin 3) : (graphRaw R n).Carrier :=
  singleV R (graphRaw R n) 2
    (rightSumPair R (a0 := r1Dim0_2 n) (a1 := graphDim1 n 2) (Pi.single u 1, 0))

/-- Basis vector of `O_n = 𝒪(2)` at vertex `3` (`Fin 4`). -/
def oSrcVec (n : ℕ) (u : Fin 4) : (graphRaw R n).Carrier :=
  singleV R (graphRaw R n) 3
    (rightSumPair R (a0 := r1Dim0_3 n) (a1 := graphDim1 n 3) (Pi.single u 1, 0))

/-- Projection onto `P'_n` at vertex `2` (`dimTgt`). -/
def ppTgtEval (n : ℕ) (x : (graphRaw R n).Carrier) (v : Fin (KronKind.pPrimeKind n).dimTgt) : R :=
  kronPairEval R (.pPrimeKind n) (graphDim_r2 n).1 (graphDim_r2 n).2
    ((finSplitEquiv R (r1Dim0_2 n) 3 (x 2).1).1, (x 2).2) v

/-- Projection onto `P'_n` at vertex `3` (`dimSrc`). -/
def ppSrcEval (n : ℕ) (x : (graphRaw R n).Carrier) (v : Fin (KronKind.pPrimeKind n).dimSrc) : R :=
  kronPairEval R (.pPrimeKind n) (graphDim_r3 n).1 (graphDim_r3 n).2
    ((finSplitEquiv R (r1Dim0_3 n) 4 (x 3).1).1, (x 3).2) v

/-- Projection onto `O_n` at vertex `2` (`Fin 3`). -/
def oTgtEval (n : ℕ) (x : (graphRaw R n).Carrier) (v : Fin 3) : R :=
  (finSplitEquiv R (r1Dim0_2 n) 3 (x 2).1).2 v

/-- Projection onto `O_n` at vertex `3` (`Fin 4`). -/
def oSrcEval (n : ℕ) (x : (graphRaw R n).Carrier) (v : Fin 4) : R :=
  (finSplitEquiv R (r1Dim0_3 n) 4 (x 3).1).2 v

/-- Basis vector of `E_n` (vertex `4`) and `H_n` (vertex `5`). -/
def eVec (n : ℕ) : (graphRaw R n).Carrier := singleV R (graphRaw R n) 4 (Pi.single 0 1, 0)
def hVec (n : ℕ) : (graphRaw R n).Carrier := singleV R (graphRaw R n) 5 (Pi.single 0 1, 0)
def eEval (n : ℕ) (x : (graphRaw R n).Carrier) : R := (x 4).1 0
def hEval (n : ℕ) (x : (graphRaw R n).Carrier) : R := (x 5).1 0

/-- Basis vectors and projections of `Q_n` at vertices `6` (`Fin (n + 3)`) and `7` (`Fin (n + 4)`). -/
def qTgtVec (n : ℕ) (u : Fin (n + 3)) : (graphRaw R n).Carrier :=
  singleV R (graphRaw R n) 6 (Pi.single u 1, 0)
def qSrcVec (n : ℕ) (u : Fin (n + 4)) : (graphRaw R n).Carrier :=
  singleV R (graphRaw R n) 7 (Pi.single u 1, 0)
def qTgtEval (n : ℕ) (x : (graphRaw R n).Carrier) (v : Fin (n + 3)) : R := (x 6).1 v
def qSrcEval (n : ℕ) (x : (graphRaw R n).Carrier) (v : Fin (n + 4)) : R := (x 7).1 v

lemma pTgtVec_mem (n : ℕ) (u : Fin (KronKind.pKind n).dimTgt) :
    pTgtVec R n u ∈ (graphRaw R n).degSub (KronKind.pKind n).deg :=
  singleV_kronPairVec_mem R n 0 (.pKind n) (graphDim_p0 n).1 (graphDim_p0 n).2 u

lemma pSrcVec_mem (n : ℕ) (u : Fin (KronKind.pKind n).dimSrc) :
    pSrcVec R n u ∈ (graphRaw R n).degSub (KronKind.pKind n).deg :=
  singleV_kronPairVec_mem R n 1 (.pKind n) (graphDim_p1 n).1 (graphDim_p1 n).2 u

lemma ppTgtVec_mem (n : ℕ) (u : Fin (KronKind.pPrimeKind n).dimTgt) :
    ppTgtVec R n u ∈ (graphRaw R n).degSub (KronKind.pPrimeKind n).deg := by
  rcases n with _ | _ | _ | m
  · exact singleV_deg0_mem R (graphRaw R 0) 2 _
  · exact singleV_deg0_mem R (graphRaw R 1) 2 _
  · exact singleV_deg0_mem R (graphRaw R 2) 2 _
  · unfold ppTgtVec leftSumPair kronPairVec
    have h0 : (finSplitEquiv R (r1Dim0_2 (m + 3)) 3).symm (0, 0) = 0 := map_zero _
    rw [h0]; exact singleV_deg1_mem R (graphRaw R (m + 3)) 2 _

lemma ppSrcVec_mem (n : ℕ) (u : Fin (KronKind.pPrimeKind n).dimSrc) :
    ppSrcVec R n u ∈ (graphRaw R n).degSub (KronKind.pPrimeKind n).deg := by
  rcases n with _ | _ | _ | m
  · exact singleV_deg0_mem R (graphRaw R 0) 3 _
  · exact singleV_deg0_mem R (graphRaw R 1) 3 _
  · exact singleV_deg0_mem R (graphRaw R 2) 3 _
  · unfold ppSrcVec leftSumPair kronPairVec
    have h0 : (finSplitEquiv R (r1Dim0_3 (m + 3)) 4).symm (0, 0) = 0 := map_zero _
    rw [h0]; exact singleV_deg1_mem R (graphRaw R (m + 3)) 3 _

lemma oTgtVec_mem (n : ℕ) (u : Fin 3) : oTgtVec R n u ∈ (graphRaw R n).degSub 0 :=
  singleV_deg0_mem R (graphRaw R n) 2 _

lemma oSrcVec_mem (n : ℕ) (u : Fin 4) : oSrcVec R n u ∈ (graphRaw R n).degSub 0 :=
  singleV_deg0_mem R (graphRaw R n) 3 _

lemma eVec_mem (n : ℕ) : eVec R n ∈ (graphRaw R n).degSub 0 :=
  singleV_deg0_mem R (graphRaw R n) 4 _

lemma hVec_mem (n : ℕ) : hVec R n ∈ (graphRaw R n).degSub 0 :=
  singleV_deg0_mem R (graphRaw R n) 5 _

lemma qTgtVec_mem (n : ℕ) (u : Fin (n + 3)) : qTgtVec R n u ∈ (graphRaw R n).degSub 0 :=
  singleV_deg0_mem R (graphRaw R n) 6 _

lemma qSrcVec_mem (n : ℕ) (u : Fin (n + 4)) : qSrcVec R n u ∈ (graphRaw R n).degSub 0 :=
  singleV_deg0_mem R (graphRaw R n) 7 _

/-! ### 4.3 Exact `labelEnd` actions on `P, P', O, E, H, Q` basis vectors -/

/-- Uniform Kronecker action helper for a `KronKind` (`x` and `y` send basis `u` to at most one basis vector). -/
lemma labelEnd_kron0_pTgt (n : ℕ) (u : Fin (KronKind.pKind n).dimTgt) :
    ((graphRaw R n).labelEnd (.kron 0 true) (pTgtVec R n u) =
      match n, u with
      | 0, u => pSrcVec R 0 u.castSucc
      | 1, u => u.elim0
      | m + 2, u => if h : u.1 < m then pSrcVec R (m + 2) ⟨u.1, h⟩ else 0) ∧
    ((graphRaw R n).labelEnd (.kron 0 false) (pTgtVec R n u) =
      match n, u with
      | 0, u => pSrcVec R 0 u.succ
      | 1, u => u.elim0
      | m + 2, u => if h : 0 < u.1 then pSrcVec R (m + 2) ⟨u.1 - 1, by have := u.2; dsimp [KronKind.pKind, KronKind.dimTgt, KronKind.dimSrc] at *; omega⟩ else 0) := by
  constructor
  · rcases n with _ | _ | m
    · funext w; by_cases hw : w = 1
      · subst hw
        rw [(graphRaw R 0).labelEnd_apply_self]
        simp only [P1Label.deg, P1Label.tgt, ↓reduceDIte, pTgtVec, pSrcVec, kronPairVec,
          singleV, LinearMap.coe_mk, AddHom.coe_mk, graphRaw, graphAct00, graphAct11, polyMulX_singleG]
        exact Prod.ext rfl (Subsingleton.elim _ _)
      · rw [(graphRaw R 0).labelEnd_apply_ne hw]; exact (singleV_apply_ne R (graphRaw R 0) hw _).symm
    · exact u.elim0
    · funext w; by_cases hw : w = 1
      · subst hw
        rw [(graphRaw R (m + 2)).labelEnd_apply_self]
        simp only [P1Label.deg, P1Label.tgt, ↓reduceDIte, pTgtVec, pSrcVec, kronPairVec,
          singleV, LinearMap.coe_mk, AddHom.coe_mk, graphRaw, graphAct00, graphAct11, dualMulX_singleG]
        by_cases hu : u.1 < m
        · rw [dif_tG hu, dif_tG hu]; simp
        · rw [dif_fG hu, dif_fG hu]; rfl
      · by_cases hu : u.1 < m
        · dsimp only; rw [dif_tG hu, (graphRaw R (m + 2)).labelEnd_apply_ne hw]
          exact (singleV_apply_ne R (graphRaw R (m + 2)) hw _).symm
        · dsimp only; rw [dif_fG hu, (graphRaw R (m + 2)).labelEnd_apply_ne hw]; rfl
  · rcases n with _ | _ | m
    · funext w; by_cases hw : w = 1
      · subst hw
        rw [(graphRaw R 0).labelEnd_apply_self]
        simp only [P1Label.deg, P1Label.tgt, ↓reduceDIte, pTgtVec, pSrcVec, kronPairVec,
          singleV, LinearMap.coe_mk, AddHom.coe_mk, graphRaw, graphAct00, graphAct11, polyMulY_singleG]
        exact Prod.ext rfl (Subsingleton.elim _ _)
      · rw [(graphRaw R 0).labelEnd_apply_ne hw]; exact (singleV_apply_ne R (graphRaw R 0) hw _).symm
    · exact u.elim0
    · funext w; by_cases hw : w = 1
      · subst hw
        rw [(graphRaw R (m + 2)).labelEnd_apply_self]
        simp only [P1Label.deg, P1Label.tgt, ↓reduceDIte, pTgtVec, pSrcVec, kronPairVec,
          singleV, LinearMap.coe_mk, AddHom.coe_mk, graphRaw, graphAct00, graphAct11, dualMulY_singleG]
        by_cases hu : 0 < u.1
        · rw [dif_tG hu, dif_tG hu]; simp
        · rw [dif_fG hu, dif_fG hu]; rfl
      · by_cases hu : 0 < u.1
        · dsimp only; rw [dif_tG hu, (graphRaw R (m + 2)).labelEnd_apply_ne hw]
          exact (singleV_apply_ne R (graphRaw R (m + 2)) hw _).symm
        · dsimp only; rw [dif_fG hu, (graphRaw R (m + 2)).labelEnd_apply_ne hw]; rfl

/-- `kron 1` preserves `O_n = 𝒪(2)` identically as `polyMulX/Y 3`. -/
lemma labelEnd_kron1_oTgt (n : ℕ) (u : Fin 3) :
    (graphRaw R n).labelEnd (.kron 1 true) (oTgtVec R n u) = oSrcVec R n u.castSucc ∧
    (graphRaw R n).labelEnd (.kron 1 false) (oTgtVec R n u) = oSrcVec R n u.succ := by
  constructor
  · funext w; by_cases hw : w = 3
    · subst hw
      rcases n with _ | _ | _ | m <;>
      · rw [(graphRaw R _).labelEnd_apply_self]
        simp only [P1Label.deg, P1Label.tgt, ↓reduceDIte, oTgtVec, oSrcVec, rightSumPair,
          singleV, LinearMap.coe_mk, AddHom.coe_mk, graphRaw, graphAct00, graphAct11]
        refine Prod.ext (funext fun k ↦ ?_) (by simp)
        dsimp only [mkLM, LinearMap.coe_mk, AddHom.coe_mk, finSplitEquiv, LinearEquiv.coe_symm_mk]
        fin_cases u <;> fin_cases k <;> simp [r1Dim0_2, r1Dim0_3]
    · rw [(graphRaw R n).labelEnd_apply_ne hw]; exact (singleV_apply_ne R (graphRaw R n) hw _).symm
  · funext w; by_cases hw : w = 3
    · subst hw
      rcases n with _ | _ | _ | m <;>
      · rw [(graphRaw R _).labelEnd_apply_self]
        simp only [P1Label.deg, P1Label.tgt, ↓reduceDIte, oTgtVec, oSrcVec, rightSumPair,
          singleV, LinearMap.coe_mk, AddHom.coe_mk, graphRaw, graphAct00, graphAct11]
        refine Prod.ext (funext fun k ↦ ?_) (by simp)
        dsimp only [mkLM, LinearMap.coe_mk, AddHom.coe_mk, finSplitEquiv, LinearEquiv.coe_symm_mk]
        fin_cases u <;> fin_cases k <;> simp [r1Dim0_2, r1Dim0_3]
    · rw [(graphRaw R n).labelEnd_apply_ne hw]; exact (singleV_apply_ne R (graphRaw R n) hw _).symm

/-- `kron 1` preserves `P'_n` identically as `(pPrimeKind n).xAct / yAct`. -/
lemma labelEnd_kron1_ppTgt (n : ℕ) (u : Fin (KronKind.pPrimeKind n).dimTgt) :
    ((graphRaw R n).labelEnd (.kron 1 true) (ppTgtVec R n u) =
      match n, u with
      | 0, u => ppSrcVec R 0 u.castSucc
      | 1, u => ppSrcVec R 1 u.castSucc
      | 2, u => u.elim0
      | m + 3, u => if h : u.1 < m then ppSrcVec R (m + 3) ⟨u.1, h⟩ else 0) ∧
    ((graphRaw R n).labelEnd (.kron 1 false) (ppTgtVec R n u) =
      match n, u with
      | 0, u => ppSrcVec R 0 u.succ
      | 1, u => ppSrcVec R 1 u.succ
      | 2, u => u.elim0
      | m + 3, u => if h : 0 < u.1 then ppSrcVec R (m + 3) ⟨u.1 - 1, by have := u.2; dsimp [KronKind.pPrimeKind, KronKind.dimTgt, KronKind.dimSrc] at *; omega⟩ else 0) := by
  constructor
  · rcases n with _ | _ | _ | m
    · funext w; by_cases hw : w = 3
      · subst hw
        rw [(graphRaw R 0).labelEnd_apply_self]
        simp only [P1Label.deg, P1Label.tgt, ↓reduceDIte, ppTgtVec, ppSrcVec, leftSumPair,
          kronPairVec, singleV, LinearMap.coe_mk, AddHom.coe_mk, graphRaw, graphAct00, graphAct11]
        refine Prod.ext (funext fun k ↦ ?_) (Subsingleton.elim _ _)
        dsimp only [mkLM, LinearMap.coe_mk, AddHom.coe_mk, finSplitEquiv, LinearEquiv.coe_symm_mk]
        fin_cases u <;> fin_cases k <;> simp [r1Dim0_2, r1Dim0_3]
      · rw [(graphRaw R 0).labelEnd_apply_ne hw]; exact (singleV_apply_ne R (graphRaw R 0) hw _).symm
    · funext w; by_cases hw : w = 3
      · subst hw
        rw [(graphRaw R 1).labelEnd_apply_self]
        simp only [P1Label.deg, P1Label.tgt, ↓reduceDIte, ppTgtVec, ppSrcVec, leftSumPair,
          kronPairVec, singleV, LinearMap.coe_mk, AddHom.coe_mk, graphRaw, graphAct00, graphAct11]
        refine Prod.ext (funext fun k ↦ ?_) (Subsingleton.elim _ _)
        dsimp only [mkLM, LinearMap.coe_mk, AddHom.coe_mk, finSplitEquiv, LinearEquiv.coe_symm_mk]
        fin_cases u <;> fin_cases k <;> simp [r1Dim0_2, r1Dim0_3]
      · rw [(graphRaw R 1).labelEnd_apply_ne hw]; exact (singleV_apply_ne R (graphRaw R 1) hw _).symm
    · exact u.elim0
    · funext w; by_cases hw : w = 3
      · subst hw
        rw [(graphRaw R (m + 3)).labelEnd_apply_self]
        simp only [P1Label.deg, P1Label.tgt, ↓reduceDIte, ppTgtVec, ppSrcVec, leftSumPair,
          kronPairVec, singleV, LinearMap.coe_mk, AddHom.coe_mk, graphRaw, graphAct00, graphAct11,
          dualMulX_singleG]
        by_cases hu : u.1 < m
        · rw [dif_tG hu, dif_tG hu]
          refine Prod.ext (funext fun _ ↦ by dsimp [mkLM]; split_ifs <;> rfl) (by simp)
        · rw [dif_fG hu, dif_fG hu]
          refine Prod.ext (funext fun _ ↦ by dsimp [mkLM]; split_ifs <;> rfl) rfl
      · by_cases hu : u.1 < m
        · dsimp only; rw [dif_tG hu, (graphRaw R (m + 3)).labelEnd_apply_ne hw]
          exact (singleV_apply_ne R (graphRaw R (m + 3)) hw _).symm
        · dsimp only; rw [dif_fG hu, (graphRaw R (m + 3)).labelEnd_apply_ne hw]; rfl
  · rcases n with _ | _ | _ | m
    · funext w; by_cases hw : w = 3
      · subst hw
        rw [(graphRaw R 0).labelEnd_apply_self]
        simp only [P1Label.deg, P1Label.tgt, ↓reduceDIte, ppTgtVec, ppSrcVec, leftSumPair,
          kronPairVec, singleV, LinearMap.coe_mk, AddHom.coe_mk, graphRaw, graphAct00, graphAct11]
        refine Prod.ext (funext fun k ↦ ?_) (Subsingleton.elim _ _)
        dsimp only [mkLM, LinearMap.coe_mk, AddHom.coe_mk, finSplitEquiv, LinearEquiv.coe_symm_mk]
        fin_cases u <;> fin_cases k <;> simp [r1Dim0_2, r1Dim0_3]
      · rw [(graphRaw R 0).labelEnd_apply_ne hw]; exact (singleV_apply_ne R (graphRaw R 0) hw _).symm
    · funext w; by_cases hw : w = 3
      · subst hw
        rw [(graphRaw R 1).labelEnd_apply_self]
        simp only [P1Label.deg, P1Label.tgt, ↓reduceDIte, ppTgtVec, ppSrcVec, leftSumPair,
          kronPairVec, singleV, LinearMap.coe_mk, AddHom.coe_mk, graphRaw, graphAct00, graphAct11]
        refine Prod.ext (funext fun k ↦ ?_) (Subsingleton.elim _ _)
        dsimp only [mkLM, LinearMap.coe_mk, AddHom.coe_mk, finSplitEquiv, LinearEquiv.coe_symm_mk]
        fin_cases u <;> fin_cases k <;> simp [r1Dim0_2, r1Dim0_3]
      · rw [(graphRaw R 1).labelEnd_apply_ne hw]; exact (singleV_apply_ne R (graphRaw R 1) hw _).symm
    · exact u.elim0
    · funext w; by_cases hw : w = 3
      · subst hw
        rw [(graphRaw R (m + 3)).labelEnd_apply_self]
        simp only [P1Label.deg, P1Label.tgt, ↓reduceDIte, ppTgtVec, ppSrcVec, leftSumPair,
          kronPairVec, singleV, LinearMap.coe_mk, AddHom.coe_mk, graphRaw, graphAct00, graphAct11,
          dualMulY_singleG]
        by_cases hu : 0 < u.1
        · rw [dif_tG hu, dif_tG hu]
          refine Prod.ext (funext fun _ ↦ by dsimp [mkLM]; split_ifs <;> rfl) (by simp)
        · rw [dif_fG hu, dif_fG hu]
          refine Prod.ext (funext fun _ ↦ by dsimp [mkLM]; split_ifs <;> rfl) rfl
      · by_cases hu : 0 < u.1
        · dsimp only; rw [dif_tG hu, (graphRaw R (m + 3)).labelEnd_apply_ne hw]
          exact (singleV_apply_ne R (graphRaw R (m + 3)) hw _).symm
        · dsimp only; rw [dif_fG hu, (graphRaw R (m + 3)).labelEnd_apply_ne hw]; rfl

/-- `kron 2` acts on `qTgtVec` as `castSucc` / `succ`. -/
lemma labelEnd_kron2_qTgt (n : ℕ) (u : Fin (n + 3)) :
    (graphRaw R n).labelEnd (.kron 2 true) (qTgtVec R n u) = qSrcVec R n u.castSucc ∧
    (graphRaw R n).labelEnd (.kron 2 false) (qTgtVec R n u) = qSrcVec R n u.succ := by
  constructor
  · funext w; by_cases hw : w = 7
    · subst hw
      rw [(graphRaw R n).labelEnd_apply_self]
      simp only [P1Label.deg, P1Label.tgt, ↓reduceDIte, qTgtVec, qSrcVec, singleV, LinearMap.coe_mk,
        AddHom.coe_mk, graphRaw, graphAct00, graphAct11, polyMulX_singleG]
      exact Prod.ext rfl (Subsingleton.elim _ _)
    · rw [(graphRaw R n).labelEnd_apply_ne hw]; exact (singleV_apply_ne R (graphRaw R n) hw _).symm
  · funext w; by_cases hw : w = 7
    · subst hw
      rw [(graphRaw R n).labelEnd_apply_self]
      simp only [P1Label.deg, P1Label.tgt, ↓reduceDIte, qTgtVec, qSrcVec, singleV, LinearMap.coe_mk,
        AddHom.coe_mk, graphRaw, graphAct00, graphAct11, polyMulY_singleG]
      exact Prod.ext rfl (Subsingleton.elim _ _)
    · rw [(graphRaw R n).labelEnd_apply_ne hw]; exact (singleV_apply_ne R (graphRaw R n) hw _).symm

/-- `c k` vanishes on `P'_n` and acts as `δ_{u, k}` on `O_n`; `cR k` vanishes everywhere. -/
lemma labelEnd_c_ppSrc (n : ℕ) (k : Fin 4) (u : Fin (KronKind.pPrimeKind n).dimSrc) :
    (graphRaw R n).labelEnd (.c k) (ppSrcVec R n u) = 0 := by
  funext w; by_cases hw : w = 4
  · subst hw
    rcases n with _ | _ | _ | m <;>
    · rw [(graphRaw R _).labelEnd_apply_self]
      simp only [P1Label.deg, P1Label.tgt, ↓reduceDIte, ppSrcVec, leftSumPair, kronPairVec,
        singleV, LinearMap.coe_mk, AddHom.coe_mk, graphRaw, graphAct00, graphAct11]
      refine Prod.ext (funext fun z ↦ ?_) (Subsingleton.elim _ _)
      dsimp only [mkLM, LinearMap.coe_mk, AddHom.coe_mk, finSplitEquiv, LinearEquiv.coe_symm_mk]
      simp [r1Dim0_3]; try omega
  · rw [(graphRaw R n).labelEnd_apply_ne hw]; rfl

lemma labelEnd_c_oSrc (n : ℕ) (k : Fin 4) (u : Fin 4) :
    (graphRaw R n).labelEnd (.c k) (oSrcVec R n u) = if u = k then eVec R n else 0 := by
  funext w; by_cases hw : w = 4
  · subst hw
    rw [(graphRaw R n).labelEnd_apply_self]
    simp only [P1Label.deg, P1Label.tgt, ↓reduceDIte, oSrcVec, rightSumPair, singleV,
      LinearMap.coe_mk, AddHom.coe_mk, graphRaw, graphAct00, graphAct11]
    have h1 : (finSplitEquiv R (r1Dim0_3 n) 4).symm (0, Pi.single u (1 : R)) ⟨r1Dim0_3 n + k.1, by
        rcases n with _ | _ | _ | _ <;> simp [r1Dim0_3] <;> omega⟩ =
        if u = k then 1 else 0 := by
      dsimp only [finSplitEquiv, LinearEquiv.coe_symm_mk]
      have hnl : ¬ (r1Dim0_3 n + k.1 < r1Dim0_3 n) := by omega
      rw [dif_fG hnl]
      have heq : (⟨r1Dim0_3 n + k.1 - r1Dim0_3 n, by omega⟩ : Fin 4) = k := Fin.ext (by simp)
      rw [heq, Pi.single_apply]
      by_cases huk : u = k
      · simp [huk]
      · simp [huk, Ne.symm huk]
    by_cases huk : u = k
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd huk hn)]
      refine Prod.ext (funext fun z ↦ ?_) (Subsingleton.elim _ _)
      fin_cases z
      change (finSplitEquiv R (r1Dim0_3 n) 4).symm (0, Pi.single u (1 : R)) _ = (eVec R n 4).1 0
      rw [h1, ite_eq_left_iff.mpr (fun hn ↦ absurd huk hn)]; simp [eVec, singleV]
    · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp huk)]
      refine Prod.ext (funext fun z ↦ ?_) (Subsingleton.elim _ _)
      fin_cases z
      change (finSplitEquiv R (r1Dim0_3 n) 4).symm (0, Pi.single u (1 : R)) _ = 0
      rw [h1, ite_eq_right_iff.mpr (fun hp ↦ absurd hp huk)]
  · rw [(graphRaw R n).labelEnd_apply_ne hw]
    by_cases huk : u = k
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd huk hn)]
      exact (singleV_apply_ne R (graphRaw R n) hw _).symm
    · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp huk)]; rfl

lemma labelEnd_cR_zero (n : ℕ) (k : Fin 5) : (graphRaw R n).labelEnd (.cR k) = 0 := by
  apply LinearMap.ext; intro x; funext w
  by_cases hw : w = 4
  · subst hw; rw [(graphRaw R n).labelEnd_apply_self]
    simp only [P1Label.deg, show (-1 : ℤ) ≠ 0 by decide, ↓reduceDIte, graphRaw, graphAct10]
    exact Prod.ext rfl (Subsingleton.elim _ _)
  · rw [(graphRaw R n).labelEnd_apply_ne hw]; rfl

/-- `eEval` of `op(c k) x` reads `oSrcEval x k` directly! -/
lemma eEval_labelEnd_c (n : ℕ) (k : Fin 4) (x : (graphRaw R n).Carrier) :
    eEval R n ((graphRaw R n).labelEnd (.c k) x) = oSrcEval R n x k := by
  dsimp only [eEval, oSrcEval]
  rw [(graphRaw R n).labelEnd_apply_self]
  simp only [P1Label.deg, ↓reduceDIte, graphRaw, graphAct00, mkLM, LinearMap.coe_mk, AddHom.coe_mk,
    finSplitEquiv, LinearEquiv.coe_mk, Equiv.coe_fn_mk]

/-- `oTgtEval` and `oSrcEval` of `op(h1)` and `op(h0)` are identically `0`! -/
lemma oTgtEval_labelEnd_h1 (n : ℕ) (x : (graphRaw R n).Carrier) (v : Fin 3) :
    oTgtEval R n ((graphRaw R n).labelEnd .h1 x) v = 0 := by
  dsimp only [oTgtEval]
  rw [(graphRaw R n).labelEnd_apply_self]
  simp only [P1Label.deg, ↓reduceDIte, graphRaw, graphAct00]
  rcases n with _ | _ | _ | m <;>
  · dsimp only [finSplitEquiv, LinearEquiv.coe_mk, Equiv.coe_fn_mk, mkLM, LinearMap.coe_mk, AddHom.coe_mk]
    simp [r1Dim0_2]; try omega

lemma oSrcEval_labelEnd_h0 (n : ℕ) (x : (graphRaw R n).Carrier) (v : Fin 4) :
    oSrcEval R n ((graphRaw R n).labelEnd .h0 x) v = 0 := by
  dsimp only [oSrcEval]
  rw [(graphRaw R n).labelEnd_apply_self]
  simp only [P1Label.deg, show (-1 : ℤ) ≠ 0 by decide, ↓reduceDIte, graphRaw, graphAct10]
  rcases n with _ | _ | _ | m <;>
  · dsimp only [finSplitEquiv, LinearEquiv.coe_mk, Equiv.coe_fn_mk, mkLM, LinearMap.coe_mk, AddHom.coe_mk]
    simp [r1Dim0_3]

/-- `oSrcEval` of `op(kron 1 true/false) x` depends ONLY on `oTgtEval x` (`polyMulX/Y 3`). -/
lemma oSrcEval_labelEnd_kron1 (n : ℕ) (x : (graphRaw R n).Carrier) (v : Fin 4) :
    oSrcEval R n ((graphRaw R n).labelEnd (.kron 1 true) x) v = polyMulX R 3 (oTgtEval R n x) v ∧
    oSrcEval R n ((graphRaw R n).labelEnd (.kron 1 false) x) v = polyMulY R 3 (oTgtEval R n x) v := by
  constructor
  · dsimp only [oSrcEval]
    rw [(graphRaw R n).labelEnd_apply_self]
    simp only [P1Label.deg, ↓reduceDIte, graphRaw, graphAct00, polyMulX]
    rcases n with _ | _ | _ | m <;>
    · dsimp only [oTgtEval, finSplitEquiv, LinearEquiv.coe_mk, Equiv.coe_fn_mk, mkLM,
        LinearMap.coe_mk, AddHom.coe_mk, r1Dim0_2, r1Dim0_3]
      fin_cases v <;> simp
  · dsimp only [oSrcEval]
    rw [(graphRaw R n).labelEnd_apply_self]
    simp only [P1Label.deg, ↓reduceDIte, graphRaw, graphAct00, polyMulY]
    rcases n with _ | _ | _ | m <;>
    · dsimp only [oTgtEval, finSplitEquiv, LinearEquiv.coe_mk, Equiv.coe_fn_mk, mkLM,
        LinearMap.coe_mk, AddHom.coe_mk, r1Dim0_2, r1Dim0_3]
      fin_cases v <;> simp

/-- `ppSrcEval` of `op(kron 1 true/false) x` depends ONLY on `ppTgtEval x` (`(pPrimeKind n).xAct/yAct`). -/
lemma ppSrcEval_labelEnd_kron1 (n : ℕ) (x : (graphRaw R n).Carrier) (v : Fin (KronKind.pPrimeKind n).dimSrc) :
    ppSrcEval R n ((graphRaw R n).labelEnd (.kron 1 true) x) v =
      (KronKind.pPrimeKind n).xAct R (ppTgtEval R n x) v ∧
    ppSrcEval R n ((graphRaw R n).labelEnd (.kron 1 false) x) v =
      (KronKind.pPrimeKind n).yAct R (ppTgtEval R n x) v := by
  constructor
  · dsimp only [ppSrcEval]
    rw [(graphRaw R n).labelEnd_apply_self]
    simp only [P1Label.deg, ↓reduceDIte, graphRaw, graphAct00, graphAct11]
    rcases n with _ | _ | _ | m
    · dsimp only [ppTgtEval, KronKind.pPrimeKind, KronKind.xAct, kronPairEval, polyMulX, finSplitEquiv,
        LinearEquiv.coe_mk, Equiv.coe_fn_mk, mkLM, LinearMap.coe_mk, AddHom.coe_mk, r1Dim0_2, r1Dim0_3]
      fin_cases v <;> simp
    · dsimp only [ppTgtEval, KronKind.pPrimeKind, KronKind.xAct, kronPairEval, polyMulX, finSplitEquiv,
        LinearEquiv.coe_mk, Equiv.coe_fn_mk, mkLM, LinearMap.coe_mk, AddHom.coe_mk, r1Dim0_2, r1Dim0_3]
      fin_cases v <;> simp
    · dsimp only [ppTgtEval, KronKind.pPrimeKind, KronKind.xAct, kronPairEval, polyMulX, finSplitEquiv,
        LinearEquiv.coe_mk, Equiv.coe_fn_mk, mkLM, LinearMap.coe_mk, AddHom.coe_mk, r1Dim0_2, r1Dim0_3]
      fin_cases v; simp
    · rfl
  · dsimp only [ppSrcEval]
    rw [(graphRaw R n).labelEnd_apply_self]
    simp only [P1Label.deg, ↓reduceDIte, graphRaw, graphAct00, graphAct11]
    rcases n with _ | _ | _ | m
    · dsimp only [ppTgtEval, KronKind.pPrimeKind, KronKind.yAct, kronPairEval, polyMulY, finSplitEquiv,
        LinearEquiv.coe_mk, Equiv.coe_fn_mk, mkLM, LinearMap.coe_mk, AddHom.coe_mk, r1Dim0_2, r1Dim0_3]
      fin_cases v <;> simp
    · dsimp only [ppTgtEval, KronKind.pPrimeKind, KronKind.yAct, kronPairEval, polyMulY, finSplitEquiv,
        LinearEquiv.coe_mk, Equiv.coe_fn_mk, mkLM, LinearMap.coe_mk, AddHom.coe_mk, r1Dim0_2, r1Dim0_3]
      fin_cases v <;> simp
    · dsimp only [ppTgtEval, KronKind.pPrimeKind, KronKind.yAct, kronPairEval, polyMulY, finSplitEquiv,
        LinearEquiv.coe_mk, Equiv.coe_fn_mk, mkLM, LinearMap.coe_mk, AddHom.coe_mk, r1Dim0_2, r1Dim0_3]
      fin_cases v; simp
    · rfl

/-- `abv 0, abv 1, abvR 0, abvR 1, rel2` vanish on `O_n` (`oSrcVec` / `oTgtVec`)! -/
lemma labelEnd_abv_oSrc (n : ℕ) (w : Fin 2) (k : Fin 3) (u : Fin 4) :
    (graphRaw R n).labelEnd (.abv ⟨w.1, by omega⟩ k) (oSrcVec R n u) = 0 := by
  funext v; by_cases hv : v = 4
  · subst hv
    fin_cases w <;> rcases n with _ | _ | _ | m <;>
    · rw [(graphRaw R _).labelEnd_apply_self]
      simp only [P1Label.deg, P1Label.tgt, ↓reduceDIte, oSrcVec, rightSumPair, singleV,
        LinearMap.coe_mk, AddHom.coe_mk, graphRaw, graphAct00, graphAct11]
      refine Prod.ext (funext fun z ↦ ?_) (Subsingleton.elim _ _)
      dsimp only [mkLM, LinearMap.coe_mk, AddHom.coe_mk, finSplitEquiv, LinearEquiv.coe_symm_mk]
      fin_cases k <;> simp [r1Dim0_3]
  · rw [(graphRaw R n).labelEnd_apply_ne hv]; rfl

lemma labelEnd_abvR_oTgt (n : ℕ) (w : Fin 2) (k : Fin 4) (u : Fin 3) :
    (graphRaw R n).labelEnd (.abvR ⟨w.1, by omega⟩ k) (oTgtVec R n u) = 0 := by
  funext v; by_cases hv : v = 4
  · subst hv
    rw [(graphRaw R n).labelEnd_apply_self]
    simp only [P1Label.deg, P1Label.tgt, show (-1 : ℤ) ≠ 0 by decide, ↓reduceDIte, oTgtVec,
      rightSumPair, singleV, LinearMap.coe_mk, AddHom.coe_mk, graphRaw, map_zero]
    exact Prod.ext rfl (Subsingleton.elim _ _)
  · rw [(graphRaw R n).labelEnd_apply_ne hv]; rfl

lemma labelEnd_rel2_oSrc (n : ℕ) (u : Fin 4) :
    (graphRaw R n).labelEnd .rel2 (oSrcVec R n u) = 0 := by
  funext v; by_cases hv : v = 6
  · subst hv
    rw [(graphRaw R n).labelEnd_apply_self]
    simp only [P1Label.deg, P1Label.tgt, show (-1 : ℤ) ≠ 0 by decide, ↓reduceDIte, oSrcVec,
      rightSumPair, singleV, LinearMap.coe_mk, AddHom.coe_mk, graphRaw, map_zero]
    exact Prod.ext rfl (Subsingleton.elim _ _)
  · rw [(graphRaw R n).labelEnd_apply_ne hv]; rfl

lemma labelEnd_rel1_zero (n : ℕ) (k : Fin 3) : (graphRaw R n).labelEnd (.rel1 k) = 0 := by
  apply LinearMap.ext; intro x; funext w
  by_cases hw : w = 4
  · subst hw; rw [(graphRaw R n).labelEnd_apply_self]
    simp only [P1Label.deg, show (-1 : ℤ) ≠ 0 by decide, ↓reduceDIte, graphRaw, graphAct10]
    exact Prod.ext rfl (Subsingleton.elim _ _)
  · rw [(graphRaw R n).labelEnd_apply_ne hw]; rfl

lemma labelEnd_rel1S_zero (n : ℕ) (k : Fin 4) : (graphRaw R n).labelEnd (.rel1S k) = 0 := by
  apply LinearMap.ext; intro x; funext w
  by_cases hw : w = 4
  · subst hw; rw [(graphRaw R n).labelEnd_apply_self]; simp [P1Label.deg]
  · rw [(graphRaw R n).labelEnd_apply_ne hw]; rfl

lemma labelEnd_rel2S_zero (n : ℕ) : (graphRaw R n).labelEnd .rel2S = 0 := by
  apply LinearMap.ext; intro x; funext w
  by_cases hw : w = 7
  · subst hw; rw [(graphRaw R n).labelEnd_apply_self]; simp [P1Label.deg]
  · rw [(graphRaw R n).labelEnd_apply_ne hw]; rfl

lemma labelEnd_qR_zero (n : ℕ) (w : Fin 2) (k : Fin 2) : (graphRaw R n).labelEnd (.qR w k) = 0 := by
  apply LinearMap.ext; intro x; funext v
  by_cases hv : v = 7
  · subst hv; rw [(graphRaw R n).labelEnd_apply_self]
    simp only [P1Label.deg, show (-1 : ℤ) ≠ 0 by decide, ↓reduceDIte, graphRaw, graphAct10]
    exact Prod.ext rfl (Subsingleton.elim _ _)
  · rw [(graphRaw R n).labelEnd_apply_ne hv]; rfl

lemma labelEnd_t_eVec (n : ℕ) : (graphRaw R n).labelEnd .t (eVec R n) = hVec R n := by
  funext w; by_cases hw : w = 5
  · subst hw
    rw [(graphRaw R n).labelEnd_apply_self]
    simp only [P1Label.deg, P1Label.tgt, ↓reduceDIte, eVec, hVec, singleV_apply_self,
      graphRaw, graphAct00, graphAct11, LinearMap.id_apply]
    exact Prod.ext rfl (Subsingleton.elim _ _)
  · rw [(graphRaw R n).labelEnd_apply_ne hw]; exact (singleV_apply_ne R (graphRaw R n) hw _).symm

lemma hEval_labelEnd_t (n : ℕ) (x : (graphRaw R n).Carrier) :
    hEval R n ((graphRaw R n).labelEnd .t x) = eEval R n x := by
  dsimp only [hEval, eEval]
  rw [(graphRaw R n).labelEnd_apply_self]
  simp [P1Label.deg, graphRaw, graphAct00]

/-- `q 0 k` and `q 1 k` on any `x : Carrier`: read `hEval x` into `qTgtEval` (`vertex 6`). -/
lemma qTgtEval_labelEnd_q0 (n : ℕ) (k : Fin 3) (x : (graphRaw R n).Carrier) (v : Fin (n + 3)) :
    qTgtEval R n ((graphRaw R n).labelEnd (.q 0 k) x) v =
      if v.1 = n + k.1 then -(hEval R n x) else 0 := by
  dsimp only [qTgtEval, hEval]
  rw [(graphRaw R n).labelEnd_apply_self]
  simp [P1Label.deg, graphRaw, graphAct00, mkLM]

lemma qTgtEval_labelEnd_q1 (n : ℕ) (k : Fin 3) (x : (graphRaw R n).Carrier) (v : Fin (n + 3)) :
    qTgtEval R n ((graphRaw R n).labelEnd (.q 1 k) x) v =
      if v.1 = k.1 then hEval R n x else 0 := by
  dsimp only [qTgtEval, hEval]
  rw [(graphRaw R n).labelEnd_apply_self]
  simp [P1Label.deg, graphRaw, graphAct00, mkLM]

lemma qSrcEval_labelEnd_kron2 (n : ℕ) (x : (graphRaw R n).Carrier) (v : Fin (n + 4)) :
    qSrcEval R n ((graphRaw R n).labelEnd (.kron 2 true) x) v = polyMulX R (n + 3) (qTgtEval R n x) v ∧
    qSrcEval R n ((graphRaw R n).labelEnd (.kron 2 false) x) v = polyMulY R (n + 3) (qTgtEval R n x) v := by
  constructor <;>
  · dsimp only [qSrcEval, qTgtEval]
    rw [(graphRaw R n).labelEnd_apply_self]
    simp only [P1Label.deg, P1Label.tgt, ↓reduceDIte, graphRaw, graphAct00]; rfl

lemma pSrcEval_labelEnd_kron0 (n : ℕ) (x : (graphRaw R n).Carrier) (v : Fin (KronKind.pKind n).dimSrc) :
    pSrcEval R n ((graphRaw R n).labelEnd (.kron 0 true) x) v =
      (KronKind.pKind n).xAct R (pTgtEval R n x) v ∧
    pSrcEval R n ((graphRaw R n).labelEnd (.kron 0 false) x) v =
      (KronKind.pKind n).yAct R (pTgtEval R n x) v := by
  constructor
  · dsimp only [pSrcEval, pTgtEval]
    rw [(graphRaw R n).labelEnd_apply_self]
    simp only [P1Label.deg, P1Label.tgt, ↓reduceDIte, graphRaw, graphAct00, graphAct11]
    rcases n with _ | _ | m
    · rfl
    · dsimp [kronPairEval, KronKind.pKind, KronKind.xAct, polyMulX, mkLM]; rfl
    · rfl
  · dsimp only [pSrcEval, pTgtEval]
    rw [(graphRaw R n).labelEnd_apply_self]
    simp only [P1Label.deg, P1Label.tgt, ↓reduceDIte, graphRaw, graphAct00, graphAct11]
    rcases n with _ | _ | m
    · rfl
    · dsimp [kronPairEval, KronKind.pKind, KronKind.yAct, polyMulY, mkLM]; fin_cases v; rfl
    · rfl

/-- `eEval` of `op(abv 0/1 k) x` and `op(abvR 0/1 k) x` depends ONLY on `ppSrcEval x` / `ppTgtEval x`! -/
lemma eEval_labelEnd_abv0 (n : ℕ) (k : Fin 3) (x : (graphRaw R n).Carrier) :
    eEval R n ((graphRaw R n).labelEnd (.abv 0 k) x) =
      match n with
      | 0 => ppSrcEval R 0 x k
      | 1 => if h : k.1 < 2 then ppSrcEval R 1 x ⟨k.1, h⟩ else 0
      | 2 => if k.1 = 0 then ppSrcEval R 2 x 0 else 0
      | _ + 3 => 0 := by
  dsimp only [eEval, ppSrcEval]
  rw [(graphRaw R n).labelEnd_apply_self]
  simp only [P1Label.deg, P1Label.tgt, ↓reduceDIte, graphRaw, graphAct00]
  rcases n with _ | _ | _ | m
  · rfl
  · dsimp only [KronKind.pPrimeKind, kronPairEval, mkLM, LinearMap.coe_mk, AddHom.coe_mk,
      finSplitEquiv, LinearEquiv.coe_mk, Equiv.coe_fn_mk, r1Dim0_3]
  · rfl
  · rfl

lemma eEval_labelEnd_abv1 (n : ℕ) (k : Fin 3) (x : (graphRaw R n).Carrier) :
    eEval R n ((graphRaw R n).labelEnd (.abv 1 k) x) =
      match n with
      | 0 => ppSrcEval R 0 x k
      | 1 => if h : 1 ≤ k.1 then ppSrcEval R 1 x ⟨k.1 - 1, by dsimp [KronKind.pPrimeKind, KronKind.dimSrc]; omega⟩ else 0
      | 2 => if k.1 = 2 then ppSrcEval R 2 x 0 else 0
      | _ + 3 => 0 := by
  dsimp only [eEval, ppSrcEval]
  rw [(graphRaw R n).labelEnd_apply_self]
  simp only [P1Label.deg, P1Label.tgt, ↓reduceDIte, graphRaw, graphAct00]
  rcases n with _ | _ | _ | m
  · rfl
  · dsimp only [KronKind.pPrimeKind, kronPairEval, mkLM, LinearMap.coe_mk, AddHom.coe_mk,
      finSplitEquiv, LinearEquiv.coe_mk, Equiv.coe_fn_mk, r1Dim0_3]
  · rfl
  · rfl

lemma eEval_labelEnd_abvR0 (n : ℕ) (k : Fin 4) (x : (graphRaw R n).Carrier) :
    eEval R n ((graphRaw R n).labelEnd (.abvR 0 k) x) =
      match n with
      | 0 | 1 | 2 => 0
      | m + 3 => if k.1 = 0 then ppTgtEval R (m + 3) x 0 else 0 := by
  dsimp only [eEval, ppTgtEval]
  rw [(graphRaw R n).labelEnd_apply_self]
  simp only [P1Label.deg, show (-1 : ℤ) ≠ 0 by decide, ↓reduceDIte, graphRaw, graphAct10]
  rcases n with _ | _ | _ | m
  · rfl
  · rfl
  · rfl
  · fin_cases k <;> rfl

lemma eEval_labelEnd_abvR1 (n : ℕ) (k : Fin 4) (x : (graphRaw R n).Carrier) :
    eEval R n ((graphRaw R n).labelEnd (.abvR 1 k) x) =
      match n with
      | 0 | 1 | 2 => 0
      | m + 3 => if k.1 = 3 then -(ppTgtEval R (m + 3) x (Fin.last m)) else 0 := by
  dsimp only [eEval, ppTgtEval]
  rw [(graphRaw R n).labelEnd_apply_self]
  simp only [P1Label.deg, show (-1 : ℤ) ≠ 0 by decide, ↓reduceDIte, graphRaw, graphAct10]
  rcases n with _ | _ | _ | m
  · rfl
  · rfl
  · rfl
  · fin_cases k <;> rfl

lemma qTgtEval_labelEnd_rel2 (n : ℕ) (x : (graphRaw R n).Carrier) (v : Fin (n + 3)) :
    qTgtEval R n ((graphRaw R n).labelEnd .rel2 x) v =
      match n, v with
      | 0, _ | 1, _ | 2, _ => 0
      | m + 3, v => if h : 3 ≤ v.1 ∧ v.1 ≤ m + 2 then ppSrcEval R (m + 3) x ⟨m + 2 - v.1, by dsimp [KronKind.pPrimeKind, KronKind.dimSrc]; omega⟩ else 0 := by
  dsimp only [qTgtEval, ppSrcEval]
  rw [(graphRaw R n).labelEnd_apply_self]
  simp only [P1Label.deg, show (-1 : ℤ) ≠ 0 by decide, ↓reduceDIte, graphRaw, graphAct10]
  rcases n with _ | _ | _ | m <;> rfl

lemma labelEnd_h1_pSrc (n : ℕ) (u : Fin (KronKind.pKind n).dimSrc) :
    (graphRaw R n).labelEnd .h1 (pSrcVec R n u) =
      match n, u with
      | 0, u => ppTgtVec R 0 u
      | 1, u => ppTgtVec R 1 u
      | 2, u => u.elim0
      | m + 3, u => ppTgtVec R (m + 3) u := by
  rcases n with _ | _ | _ | m
  · funext w; by_cases hw : w = 2
    · subst hw
      rw [(graphRaw R 0).labelEnd_apply_self]
      simp only [P1Label.deg, P1Label.tgt, ↓reduceDIte, pSrcVec, ppTgtVec, leftSumPair,
        kronPairVec, singleV, LinearMap.coe_mk, AddHom.coe_mk, graphRaw, graphAct00, graphAct11]
      refine Prod.ext (funext fun k ↦ ?_) (Subsingleton.elim _ _)
      dsimp only [mkLM, LinearMap.coe_mk, AddHom.coe_mk, finSplitEquiv, LinearEquiv.coe_symm_mk]
      fin_cases u <;> fin_cases k <;> simp [r1Dim0_2]
    · rw [(graphRaw R 0).labelEnd_apply_ne hw]; exact (singleV_apply_ne R (graphRaw R 0) hw _).symm
  · funext w; by_cases hw : w = 2
    · subst hw
      rw [(graphRaw R 1).labelEnd_apply_self]
      simp only [P1Label.deg, P1Label.tgt, ↓reduceDIte, pSrcVec, ppTgtVec, leftSumPair,
        kronPairVec, singleV, LinearMap.coe_mk, AddHom.coe_mk, graphRaw, graphAct00, graphAct11]
      refine Prod.ext (funext fun k ↦ ?_) (Subsingleton.elim _ _)
      dsimp only [mkLM, LinearMap.coe_mk, AddHom.coe_mk, finSplitEquiv, LinearEquiv.coe_symm_mk]
      fin_cases u <;> fin_cases k <;> simp [r1Dim0_2]
    · rw [(graphRaw R 1).labelEnd_apply_ne hw]; exact (singleV_apply_ne R (graphRaw R 1) hw _).symm
  · exact u.elim0
  · funext w; by_cases hw : w = 2
    · subst hw
      rw [(graphRaw R (m + 3)).labelEnd_apply_self]
      simp only [P1Label.deg, P1Label.tgt, ↓reduceDIte, pSrcVec, ppTgtVec, leftSumPair,
        kronPairVec, singleV, LinearMap.coe_mk, AddHom.coe_mk, graphRaw, graphAct00, graphAct11,
        map_zero, LinearMap.id_apply]
      exact Prod.ext (funext fun _ ↦ rfl) rfl
    · rw [(graphRaw R (m + 3)).labelEnd_apply_ne hw]; exact (singleV_apply_ne R (graphRaw R (m + 3)) hw _).symm

lemma labelEnd_h0_pTgt (n : ℕ) (u : Fin (KronKind.pKind n).dimTgt) :
    (graphRaw R n).labelEnd .h0 (pTgtVec R n u) =
      match n, u with
      | 2, _ => ppSrcVec R 2 0
      | 0, _ | 1, _ | _ + 3, _ => 0 := by
  rcases n with _ | _ | _ | m
  · funext w; by_cases hw : w = 3
    · subst hw; rw [(graphRaw R 0).labelEnd_apply_self]
      simp only [P1Label.deg, show (-1 : ℤ) ≠ 0 by decide, ↓reduceDIte, graphRaw, graphAct10]
      exact Prod.ext rfl (Subsingleton.elim _ _)
    · rw [(graphRaw R 0).labelEnd_apply_ne hw]; rfl
  · exact u.elim0
  · funext w; by_cases hw : w = 3
    · subst hw
      rw [(graphRaw R 2).labelEnd_apply_self]
      simp only [P1Label.deg, P1Label.tgt, show (-1 : ℤ) ≠ 0 by decide, ↓reduceDIte, pTgtVec,
        ppSrcVec, leftSumPair, kronPairVec, singleV, LinearMap.coe_mk, AddHom.coe_mk, graphRaw, graphAct10]
      refine Prod.ext (funext fun k ↦ ?_) (Subsingleton.elim _ _)
      dsimp only [mkLM, LinearMap.coe_mk, AddHom.coe_mk, finSplitEquiv, LinearEquiv.coe_symm_mk]
      fin_cases u; fin_cases k <;> simp [r1Dim0_3]
    · rw [(graphRaw R 2).labelEnd_apply_ne hw]; exact (singleV_apply_ne R (graphRaw R 2) hw _).symm
  · funext w; by_cases hw : w = 3
    · subst hw; rw [(graphRaw R (m + 3)).labelEnd_apply_self]; simp [P1Label.deg, graphRaw, graphAct10]
    · rw [(graphRaw R (m + 3)).labelEnd_apply_ne hw]; rfl

end GraphBasis

/-! ### 4.4 Coordinate evaluation bridge for `gBlocksToP1Var` and `gBlocksComplex.d` -/

section BlocksEval

/-- Helper: `hom2SplitDom0.symm` on `leftSumPair` / `rightSumPair`. -/
lemma hom2SplitDom0_symm_leftSumPair {a0 c a1 b0 b1 : ℕ} {d : ℤ}
    (f1 : Hom2 R a0 a1 b0 b1 d) (f2 : Hom2 R c 0 b0 b1 d) (p : (Fin a0 → R) × (Fin a1 → R)) :
    ((hom2SplitDom0 R a0 c a1 b0 b1 d).symm (f1, f2)).toLM (leftSumPair R (c := c) p) = f1.toLM p := by
  dsimp only [hom2SplitDom0, leftSumPair, LinearEquiv.coe_symm_mk, Hom2.toLM,
    LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.fst_apply, LinearMap.snd_apply, LinearEquiv.coe_toLinearMap]
  split_ifs <;> simp [(finSplitEquiv R a0 c).apply_symm_apply]

lemma hom2SplitDom0_symm_rightSumPair {a0 c a1 b0 b1 : ℕ} {d : ℤ}
    (f1 : Hom2 R a0 a1 b0 b1 d) (f2 : Hom2 R c 0 b0 b1 d) (p : Fin c → R) :
    ((hom2SplitDom0 R a0 c a1 b0 b1 d).symm (f1, f2)).toLM
      (rightSumPair R (a0 := a0) (a1 := a1) (p, 0)) = f2.toLM (p, 0) := by
  dsimp only [hom2SplitDom0, rightSumPair, LinearEquiv.coe_symm_mk, Hom2.toLM,
    LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.fst_apply, LinearMap.snd_apply, LinearEquiv.coe_toLinearMap]
  have h0 : (![] : Fin 0 → R) = 0 := Subsingleton.elim _ _
  split_ifs <;> simp [(finSplitEquiv R a0 c).apply_symm_apply] <;> rw [h0, map_zero]

/-- Helper: `finSplitEquiv` projections of `hom2SplitCod0.symm`. -/
lemma hom2SplitCod0_symm_eval {a0 a1 b0 c b1 : ℕ} {d : ℤ}
    (f1 : Hom2 R a0 a1 b0 b1 d) (f2 : Hom2 R a0 a1 c 0 d) (p : (Fin a0 → R) × (Fin a1 → R)) :
    ((finSplitEquiv R b0 c (((hom2SplitCod0 R a0 a1 b0 c b1 d).symm (f1, f2)).toLM p).1).1,
     (((hom2SplitCod0 R a0 a1 b0 c b1 d).symm (f1, f2)).toLM p).2) = f1.toLM p ∧
    (finSplitEquiv R b0 c (((hom2SplitCod0 R a0 a1 b0 c b1 d).symm (f1, f2)).toLM p).1).2 = (f2.toLM p).1 := by
  dsimp only [hom2SplitCod0, LinearEquiv.coe_symm_mk, Hom2.toLM, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.comp_apply, LinearMap.prod_apply, LinearEquiv.coe_toLinearMap]
  split_ifs <;> simp [(finSplitEquiv R b0 c).apply_symm_apply]

/-- Helper: `hom2SplitDom0` / `hom2SplitCod0` forward evaluation on `toLM`. -/
lemma hom2SplitDom0_toLM {a0 c a1 b0 b1 : ℕ} {d : ℤ} (f : Hom2 R (a0 + c) a1 b0 b1 d) :
    (∀ p : (Fin a0 → R) × (Fin a1 → R),
      ((hom2SplitDom0 R a0 c a1 b0 b1 d f).1).toLM p = f.toLM (leftSumPair R (c := c) p)) ∧
    (∀ p : Fin c → R,
      ((hom2SplitDom0 R a0 c a1 b0 b1 d f).2).toLM (p, 0) = f.toLM (rightSumPair R (a0 := a0) (a1 := a1) (p, 0))) := by
  constructor <;> intro p <;>
  · dsimp only [hom2SplitDom0, leftSumPair, rightSumPair, LinearEquiv.coe_mk, Equiv.coe_fn_mk,
      Hom2.toLM, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, LinearMap.inl_apply,
      LinearMap.inr_apply, LinearEquiv.coe_toLinearMap]
    split_ifs <;> simp

lemma hom2SplitCod0_toLM {a0 a1 b0 c b1 : ℕ} {d : ℤ} (f : Hom2 R a0 a1 (b0 + c) b1 d)
    (p : (Fin a0 → R) × (Fin a1 → R)) :
    ((hom2SplitCod0 R a0 a1 b0 c b1 d f).1).toLM p =
      ((finSplitEquiv R b0 c (f.toLM p).1).1, (f.toLM p).2) ∧
    (((hom2SplitCod0 R a0 a1 b0 c b1 d f).2).toLM p).1 =
      (finSplitEquiv R b0 c (f.toLM p).1).2 := by
  constructor <;>
  · dsimp only [hom2SplitCod0, LinearEquiv.coe_mk, Equiv.coe_fn_mk, Hom2.toLM, LinearMap.coe_mk,
      AddHom.coe_mk, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply,
      LinearEquiv.coe_toLinearMap]
    split_ifs <;> simp; try rfl

/-- Direct `p1VVal` evaluation of `gBlocksToP1Var` at any vertex `w ≠ 5`. -/
lemma p1VVal_gBlocksToP1Var {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s)
    (w : Fin 8) (hw5 : w ≠ 5) (v : (Fin (graphDim0 i w) → R) × (Fin (graphDim1 i w) → R)) :
    p1VVal (gBlocksToP1Var R i j s b) (singleV R (graphRaw R i) w v) w =
      (((gNoTToBlocksEquiv R i j s).symm b).1 ⟨w, hw5⟩).toLM v := by
  unfold gBlocksToP1Var gNoTToP1Var
  rw [p1VVal_layerGToP1Var, singleV_apply_self]
  change (((gCoreSplitTEquiv R i j s).symm ((gNoTToBlocksEquiv R i j s).symm b, 0)).1 w).toLM v = _
  dsimp only [gCoreSplitTEquiv, LinearEquiv.coe_symm_mk]
  rw [dif_fG hw5]

/-- Direct `p1VVal` evaluation of `gBlocksToP1Var` at vertex `4` (`eVec`) and vertex `5` (`hVec`). -/
lemma eEval_vVal_gBlocks {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s) :
    eEval R j (p1VVal (gBlocksToP1Var R i j s b) (eVec R i)) =
      if h : s = 0 then b.2.2.2.2.2 ⟨h⟩ else 0 := by
  dsimp only [eEval, eVec]
  rw [p1VVal_gBlocksToP1Var R b 4 (by decide)]
  change (((v45Equiv R i j 4 (Or.inl rfl) s).symm b.2.2.2.2.2).toLM (Pi.single 0 1, 0)).1 0 = _
  dsimp only [v45Equiv, LinearEquiv.coe_symm_mk, Hom2.toLM, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases h : s = 0
  · rw [dif_tG h, dif_tG h]; simp
  · rw [dif_fG h, dif_fG h]; split_ifs <;> rfl

lemma hEval_vVal_gBlocks {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s) :
    hEval R j (p1VVal (gBlocksToP1Var R i j s b) (hVec R i)) =
      if h : s = 0 then b.2.2.2.2.2 ⟨h⟩ else 0 := by
  dsimp only [hEval, hVec]
  unfold gBlocksToP1Var gNoTToP1Var
  rw [p1VVal_layerGToP1Var, singleV_apply_self]
  change ((((gCoreSplitTEquiv R i j s).symm ((gNoTToBlocksEquiv R i j s).symm b, 0)).1 5).toLM (Pi.single 0 1, 0)).1 0 = _
  dsimp only [gCoreSplitTEquiv, LinearEquiv.coe_symm_mk]
  rw [dif_tG (rfl : (5 : Fin 8) = 5)]
  have h4 : v45Equiv R i j 4 (Or.inl rfl) s (((gNoTToBlocksEquiv R i j s).symm b).1 ⟨4, by decide⟩) = b.2.2.2.2.2 := by
    change v45Equiv R i j 4 (Or.inl rfl) s ((v45Equiv R i j 4 (Or.inl rfl) s).symm b.2.2.2.2.2) = _
    exact (v45Equiv R i j 4 (Or.inl rfl) s).apply_symm_apply _
  rw [h4]
  dsimp only [v45Equiv, LinearEquiv.coe_symm_mk, Hom2.toLM, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases h : s = 0
  · rw [dif_tG h, dif_tG h]; simp; rfl
  · rw [dif_fG h, dif_fG h]; split_ifs <;> rfl

/-- Direct `p1AVal` evaluation of `gBlocksToP1Var` at any Layer-2 arrow `l ≠ g, t`. -/
lemma p1AVal_gBlocksToP1Var {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s)
    (l : P1Label) (hl0 : l.isPin = false) (hl2 : labelLayer l = 2) (hng : l ≠ .g) (hnt : l ≠ .t)
    (v : (Fin (graphDim0 i l.tgt) → R) × (Fin (graphDim1 i l.tgt) → R)) :
    p1AVal (gBlocksToP1Var R i j s b) (pA R (withPin := false) l hl0)
      (singleV R (graphRaw R i) l.tgt v) l.src =
      (((gNoTToBlocksEquiv R i j s).symm b).2 ⟨⟨⟨⟨l, hl0⟩, hl2⟩, hng⟩, hnt⟩).toLM v := by
  unfold gBlocksToP1Var gNoTToP1Var
  rw [p1AVal_layerGToP1Var_of_layer2 R _ ⟨l, hl0⟩ hl2, singleV_apply_self, singleV_apply_self]
  change ((((layerGSplitEEquiv R i j s).symm ((gCoreSplitTEquiv R i j s).symm ((gNoTToBlocksEquiv R i j s).symm b, 0), 0)).2
    ⟨⟨l, hl0⟩, hl2⟩).toLM v) = _
  dsimp only [layerGSplitEEquiv, LinearEquiv.coe_symm_mk]
  rw [dif_fG hng]
  dsimp only [gCoreSplitTEquiv, LinearEquiv.coe_symm_mk]
  rw [dif_fG hnt]

/-- `p1AVal` of `gBlocksToP1Var` vanishes on `.t`, `.g`, and all non-Layer-2 arrows (e.g. `.vz`, `.vzR`). -/
lemma p1AVal_gBlocks_t_zero {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s) (v : (graphRaw R i).Carrier) :
    p1AVal (gBlocksToP1Var R i j s b) (pA R (withPin := false) .t rfl) v = 0 :=
  (p1AVal_gNoTToP1Var_t_g R ((gNoTToBlocksEquiv R i j s).symm b) v).1

lemma p1AVal_gBlocks_g_zero {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s) (v : (graphRaw R i).Carrier) :
    p1AVal (gBlocksToP1Var R i j s b) (pA R (withPin := false) .g rfl) v = 0 :=
  (p1AVal_gNoTToP1Var_t_g R ((gNoTToBlocksEquiv R i j s).symm b) v).2

lemma p1AVal_gBlocks_nonlayer2_zero {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s)
    (l : P1Label) (hl0 : l.isPin = false) (hl2 : labelLayer l ≠ 2) (v : (graphRaw R i).Carrier) :
    p1AVal (gBlocksToP1Var R i j s b) (pA R (withPin := false) l hl0) v = 0 := by
  unfold gBlocksToP1Var gNoTToP1Var
  exact p1AVal_layerGToP1Var_of_ne2 R _ ⟨l, hl0⟩ hl2 v

/-- Helper: `((gNoTComplex R i j).d s a).2 l` evaluated via `toLM` equals `p1AVal (p1VarD (gNoTToP1Var a))`. -/
lemma gNoTComplex_d_aVal {i j : ℕ} {s : ℤ} (a : (gNoTComplex R i j).X s)
    (l : LabelGNoT) (v : (Fin (graphDim0 i l.1.1.1.1.tgt) → R) × (Fin (graphDim1 i l.1.1.1.1.tgt) → R)) :
    (((gNoTComplex R i j).d s a).2 l).toLM v =
      p1AVal (p1VarD (gNoTToP1Var R i j s a)) (pA R (withPin := false) l.1.1.1.1 l.1.1.1.2)
        (singleV R (graphRaw R i) l.1.1.1.1.tgt v) l.1.1.1.1.src := by
  let g := p1VarD (gNoTToP1Var R i j s a)
  let e : P1V.of false l.1.1.1.1.src ⟶ P1V.of false l.1.1.1.1.tgt := mkA l.1.1.1.1 l.1.1.1.2
  have hlm : (Hom2.ofLM (l.1.1.1.1.deg + (s + 1 - 1)) ((evalV R (graphRaw R j) l.1.1.1.1.src).comp
      ((p1AVal g (pA R (withPin := false) l.1.1.1.1 l.1.1.1.2)).comp
        (singleV R (graphRaw R i) l.1.1.1.1.tgt)))).toLM =
      (evalV R (graphRaw R j) l.1.1.1.1.src).comp
        ((p1AVal g (pA R (withPin := false) l.1.1.1.1 l.1.1.1.2)).comp
          (singleV R (graphRaw R i) l.1.1.1.1.tgt)) := by
    apply Hom2.toLM_ofLM
    · intro x0
      have hmem : p1AVal g (pA R (withPin := false) l.1.1.1.1 l.1.1.1.2)
          (singleV R (graphRaw R i) l.1.1.1.1.tgt (x0, 0)) ∈
            (graphRaw R j).degSub (0 + (l.1.1.1.1.deg + (s + 1 - 1))) := by
        let : Quiver.{0} (Fin 8) := p1DiagQuiver false
        let : ∀ u v : Fin 8, DecidableEq (u ⟶ v) :=
          fun u v ↦ inferInstanceAs (DecidableEq (P1DiagHom false u v))
        exact aVal_ofArrow_hasDeg (p1Data R false).toQuiverDGData
          ((graphRaw R i).toDGMod false (graphRaw_closed R false i))
          ((graphRaw R j).toDGMod false (graphRaw_closed R false j)) g
          (mkA (withPin := false) l.1.1.1.1 l.1.1.1.2) 0 _
          (singleV_deg0_mem R (graphRaw R i) l.1.1.1.1.tgt x0)
      rw [zero_add] at hmem
      constructor
      · intro hd0
        by_cases hd1 : l.1.1.1.1.deg + (s + 1 - 1) = 1
        · rw [hd1] at hmem; exact hmem l.1.1.1.1.src
        · have hbot := (graphRaw R j).degSub_eq_bot hd0 hd1
          rw [hbot, Submodule.mem_bot] at hmem
          exact congrArg (fun f : (graphRaw R j).Carrier ↦ (f l.1.1.1.1.src).1) hmem
      · intro hd1
        by_cases hd0 : l.1.1.1.1.deg + (s + 1 - 1) = 0
        · rw [hd0] at hmem; exact hmem l.1.1.1.1.src
        · have hbot := (graphRaw R j).degSub_eq_bot hd0 hd1
          rw [hbot, Submodule.mem_bot] at hmem
          exact congrArg (fun f : (graphRaw R j).Carrier ↦ (f l.1.1.1.1.src).2) hmem
    · intro x1
      have hmem : p1AVal g (pA R (withPin := false) l.1.1.1.1 l.1.1.1.2)
          (singleV R (graphRaw R i) l.1.1.1.1.tgt (0, x1)) ∈
            (graphRaw R j).degSub (1 + (l.1.1.1.1.deg + (s + 1 - 1))) := by
        let : Quiver.{0} (Fin 8) := p1DiagQuiver false
        let : ∀ u v : Fin 8, DecidableEq (u ⟶ v) :=
          fun u v ↦ inferInstanceAs (DecidableEq (P1DiagHom false u v))
        exact aVal_ofArrow_hasDeg (p1Data R false).toQuiverDGData
          ((graphRaw R i).toDGMod false (graphRaw_closed R false i))
          ((graphRaw R j).toDGMod false (graphRaw_closed R false j)) g
          (mkA (withPin := false) l.1.1.1.1 l.1.1.1.2) 1 _
          (singleV_deg1_mem R (graphRaw R i) l.1.1.1.1.tgt x1)
      constructor
      · intro hdm1
        have hne0 : 1 + (l.1.1.1.1.deg + (s + 1 - 1)) ≠ 0 := by omega
        by_cases h1 : 1 + (l.1.1.1.1.deg + (s + 1 - 1)) = 1
        · rw [h1] at hmem; exact hmem l.1.1.1.1.src
        · have hbot := (graphRaw R j).degSub_eq_bot hne0 h1
          rw [hbot, Submodule.mem_bot] at hmem
          exact congrArg (fun f : (graphRaw R j).Carrier ↦ (f l.1.1.1.1.src).1) hmem
      · intro hd0
        have hne1 : 1 + (l.1.1.1.1.deg + (s + 1 - 1)) ≠ 1 := by omega
        by_cases h0 : 1 + (l.1.1.1.1.deg + (s + 1 - 1)) = 0
        · rw [h0] at hmem; exact hmem l.1.1.1.1.src
        · have hbot := (graphRaw R j).degSub_eq_bot h0 hne1
          rw [hbot, Submodule.mem_bot] at hmem
          exact congrArg (fun f : (graphRaw R j).Carrier ↦ (f l.1.1.1.1.src).2) hmem
  exact LinearMap.congr_fun hlm v

/-- ALL 7 vertex components of `(gBlocksComplex R i j).d s b` are identically `0`! -/
lemma gBlocks_d_verts_zero {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s) :
    ((gBlocksComplex R i j).d s b).1.1.2.2.1 = 0 ∧
    ((gBlocksComplex R i j).d s b).1.2.2.1 = 0 ∧
    ((gBlocksComplex R i j).d s b).2.1.2.1 = 0 ∧
    ((gBlocksComplex R i j).d s b).2.2.1.2.1 = 0 ∧
    ((gBlocksComplex R i j).d s b).2.2.2.1.2.2.1 = 0 ∧
    ((gBlocksComplex R i j).d s b).2.2.2.2.1.2.1 = 0 ∧
    ((gBlocksComplex R i j).d s b).2.2.2.2.2 = 0 := by
  let a : (gNoTComplex R i j).X s := (gNoTToBlocksEquiv R i j s).symm b
  let d : GNoTX R i j (s + 1) := (gNoTComplex R i j).d s a
  have hv : ∀ w : VertNo5, d.1 w = 0 := fun w ↦ p1VarD_coord_layerG_vertex R _ w.1
  have hv0 : d.1 = 0 := funext hv
  have hunpack : ∀ w : VertNo5, (gNoTUnpackEquiv R i j (s + 1) d).1 =
      (((0, 0), (gNoTUnpackEquiv R i j (s + 1) d).1.1.2),
       ((0, 0), (gNoTUnpackEquiv R i j (s + 1) d).1.2.1.2),
       ((0, 0), (gNoTUnpackEquiv R i j (s + 1) d).1.2.2.1.2), 0) := fun _ ↦ by
    change (((d.1 ⟨0, _⟩, d.1 ⟨1, _⟩), _), ((d.1 ⟨2, _⟩, d.1 ⟨3, _⟩), _),
      ((d.1 ⟨6, _⟩, d.1 ⟨7, _⟩), _), d.1 ⟨4, _⟩) = _
    simp only [hv]; rfl
  have hu := hunpack ⟨0, by decide⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext h
    change (hom2ToMat _ _ _ _ _ _ _ _ _ _ (hom2RSplit _ _ _ _ _ _ _ _ (gNoTUnpackEquiv R i j (s + 1) d).1.2.1.1.1).1.2 h,
            hom2ToMat _ _ _ _ _ _ _ _ _ _ (hom2RSplit _ _ _ _ _ _ _ _ (gNoTUnpackEquiv R i j (s + 1) d).1.2.1.1.2).1.2 h) = 0
    rw [hu]; simp
  · funext h
    change (hom2ToMat _ _ _ _ _ _ _ _ _ _ (hom2RSplit _ _ _ _ _ _ _ _ (gNoTUnpackEquiv R i j (s + 1) d).1.2.1.1.1).2.1 h,
            hom2ToMat _ _ _ _ _ _ _ _ _ _ (hom2RSplit _ _ _ _ _ _ _ _ (gNoTUnpackEquiv R i j (s + 1) d).1.2.1.1.2).2.1 h) = 0
    rw [hu]; simp
  · funext h
    change (hom2ToMat _ _ _ _ _ _ _ _ _ _ (hom2RSplit _ _ _ _ _ _ _ _ (gNoTUnpackEquiv R i j (s + 1) d).1.2.1.1.1).2.2 h,
            hom2ToMat _ _ _ _ _ _ _ _ _ _ (hom2RSplit _ _ _ _ _ _ _ _ (gNoTUnpackEquiv R i j (s + 1) d).1.2.1.1.2).2.2 h) = 0
    rw [hu]; simp
  · funext h
    change (hom2ToMat _ _ _ _ _ _ _ _ _ _ (gNoTUnpackEquiv R i j (s + 1) d).1.1.1.1 h,
            hom2ToMat _ _ _ _ _ _ _ _ _ _ (gNoTUnpackEquiv R i j (s + 1) d).1.1.1.2 h) = 0
    rw [hu]; simp
  · funext h
    change (hom2ToMat _ _ _ _ _ _ _ _ _ _ (hom2RSplit _ _ _ _ _ _ _ _ (gNoTUnpackEquiv R i j (s + 1) d).1.2.1.1.1).1.1 h,
            hom2ToMat _ _ _ _ _ _ _ _ _ _ (hom2RSplit _ _ _ _ _ _ _ _ (gNoTUnpackEquiv R i j (s + 1) d).1.2.1.1.2).1.1 h) = 0
    rw [hu]; simp
  · funext h
    change (hom2ToMat _ _ _ _ _ _ _ _ _ _ (gNoTUnpackEquiv R i j (s + 1) d).1.2.2.1.1.1 h,
            hom2ToMat _ _ _ _ _ _ _ _ _ _ (gNoTUnpackEquiv R i j (s + 1) d).1.2.2.1.1.2 h) = 0
    rw [hu]; simp
  · change v45Equiv R i j 4 (Or.inl rfl) (s + 1) (gNoTUnpackEquiv R i j (s + 1) d).1.2.2.2 = 0
    rw [hu]; simp

end BlocksEval

/-! ### 4.5 Coordinate formulas and exact summand splitting of `gBlocksComplex` -/

section BlocksDiff

/-- One-step formula for `p1AVal (p1VarD f) (pA l hl0) x` on a homogeneous vector `x ∈ degSub m`. -/
lemma p1AVal_d_pA {i j : ℕ} {s m : ℤ} (f : P1Var0 R i j s) (l : P1Label) (hl0 : l.isPin = false)
    {x : (graphRaw R i).Carrier} (hx : x ∈ (graphRaw R i).degSub m) :
    p1AVal (p1VarD f) (pA R (withPin := false) l hl0) x =
      DifferentialGraded.gradedSign R s •
        ((graphRaw R j).labelEnd l (p1VVal f x) -
          p1VVal f ((graphRaw R i).labelEnd l x) +
          m.negOnePow • p1AVal f (p1LabelBoundary R l) x) := by
  rw [p1AVal_d f (pA R (withPin := false) l hl0) hx]
  have hactX : ((graphRaw R i).action false (pA R (withPin := false) l hl0)).unop =
      (graphRaw R i).labelEnd l :=
    (graphRaw R i).action_pA false l hl0
  have hactY : ((graphRaw R j).action false (pA R (withPin := false) l hl0)).unop =
      (graphRaw R j).labelEnd l :=
    (graphRaw R j).action_pA false l hl0
  have hbd : liftDerivation R (p1DiagDeg (withPin := false)) (p1DiagBoundary R)
      (pA R (withPin := false) l hl0) = p1LabelBoundary R l := by
    let : Quiver.{0} (Fin 8) := p1DiagQuiver false
    rw [pA, liftDerivation_ofArrow R _ _ (fun a ↦ p1DiagBoundary_right R a)]; rfl
  rw [hactX, hactY, hbd]

/-- Helper: `gradedSign R k • x = k.negOnePow • x`. -/
lemma gradedSign_smul_eq {M : Type} [AddCommGroup M] [Module R M] (k : ℤ) (x : M) :
    DifferentialGraded.gradedSign R k • x = k.negOnePow • x := by
  dsimp only [DifferentialGraded.gradedSign]
  rw [Units.smul_def, ← Int.cast_smul_eq_zsmul R]
  congr 1
  cases k with
  | ofNat n => simp [Int.negOnePow_def]
  | negSucc n => simp [Int.negOnePow_def, Int.natAbs_negSucc, zpow_negSucc]

/-! #### 4.5.1 Complete `p1VVal` evaluation lemmas for `gBlocksToP1Var` -/

lemma ppTgtEval_vVal_ppTgt {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s)
    (u : Fin (KronKind.pPrimeKind i).dimTgt) (v : Fin (KronKind.pPrimeKind j).dimTgt) :
    ppTgtEval R j (p1VVal (gBlocksToP1Var R i j s b) (ppTgtVec R i u)) v =
      if h : s = (KronKind.pPrimeKind j).deg - (KronKind.pPrimeKind i).deg then
        (b.2.2.2.1.2.2.1 ⟨h⟩).1 u v
      else 0 := by
  dsimp only [ppTgtEval, ppTgtVec]
  rw [p1VVal_gBlocksToP1Var R b 2 (by decide)]
  change kronPairEval R (.pPrimeKind j) (graphDim_r2 j).1 (graphDim_r2 j).2
    ((finSplitEquiv R (r1Dim0_2 j) 3 (((hom2RSplit R _ _ _ _ _ _ _).symm _).toLM
      (leftSumPair R _)).1).1, (((hom2RSplit R _ _ _ _ _ _ _).symm _).toLM (leftSumPair R _)).2) v = _
  dsimp only [hom2RSplit, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    LinearEquiv.prodCongr_symm, LinearEquiv.prodCongr_apply, Prod.map_apply]
  rw [hom2SplitDom0_symm_leftSumPair, (hom2SplitCod0_symm_eval _ _ _ _).1]
  exact kronPairEval_hom2ToMat_symm R (.pPrimeKind i) (.pPrimeKind j)
    (graphDim_r2 i).1 (graphDim_r2 i).2 (graphDim_r2 j).1 (graphDim_r2 j).2 Iff.rfl _ u v

lemma oTgtEval_vVal_ppTgt {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s)
    (u : Fin (KronKind.pPrimeKind i).dimTgt) (v : Fin 3) :
    oTgtEval R j (p1VVal (gBlocksToP1Var R i j s b) (ppTgtVec R i u)) v =
      if h : s = (KronKind.poly 3).deg - (KronKind.pPrimeKind i).deg then
        (b.1.1.2.2.1 ⟨h⟩).1 u v
      else 0 := by
  dsimp only [oTgtEval, ppTgtVec]
  rw [p1VVal_gBlocksToP1Var R b 2 (by decide)]
  change (finSplitEquiv R (r1Dim0_2 j) 3 (((hom2RSplit R _ _ _ _ _ _ _).symm _).toLM
    (leftSumPair R _)).1).2 v = _
  dsimp only [hom2RSplit, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    LinearEquiv.prodCongr_symm, LinearEquiv.prodCongr_apply, Prod.map_apply]
  rw [hom2SplitDom0_symm_leftSumPair, (hom2SplitCod0_symm_eval _ _ _ _).2]
  exact kronPairEval_hom2ToMat_symm R (.pPrimeKind i) (.poly 3)
    (graphDim_r2 i).1 (graphDim_r2 i).2 rfl rfl Iff.rfl _ u v

lemma ppTgtEval_vVal_oTgt {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s)
    (u : Fin 3) (v : Fin (KronKind.pPrimeKind j).dimTgt) :
    ppTgtEval R j (p1VVal (gBlocksToP1Var R i j s b) (oTgtVec R i u)) v =
      if h : s = (KronKind.pPrimeKind j).deg - (KronKind.poly 3).deg then
        (b.1.2.2.1 ⟨h⟩).1 u v
      else 0 := by
  dsimp only [ppTgtEval, oTgtVec]
  rw [p1VVal_gBlocksToP1Var R b 2 (by decide)]
  change kronPairEval R (.pPrimeKind j) (graphDim_r2 j).1 (graphDim_r2 j).2
    ((finSplitEquiv R (r1Dim0_2 j) 3 (((hom2RSplit R _ _ _ _ _ _ _).symm _).toLM
      (rightSumPair R (Pi.single u 1, 0))).1).1,
     (((hom2RSplit R _ _ _ _ _ _ _).symm _).toLM (rightSumPair R (Pi.single u 1, 0))).2) v = _
  dsimp only [hom2RSplit, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    LinearEquiv.prodCongr_symm, LinearEquiv.prodCongr_apply, Prod.map_apply]
  rw [hom2SplitDom0_symm_rightSumPair, (hom2SplitCod0_symm_eval _ _ _ _).1]
  exact kronPairEval_hom2ToMat_symm R (.poly 3) (.pPrimeKind j)
    rfl rfl (graphDim_r2 j).1 (graphDim_r2 j).2 Iff.rfl _ u v

lemma oTgtEval_vVal_oTgt {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s) (u v : Fin 3) :
    oTgtEval R j (p1VVal (gBlocksToP1Var R i j s b) (oTgtVec R i u)) v =
      if h : s = (KronKind.poly 3).deg - (KronKind.poly 3).deg then
        (b.2.1.2.1 ⟨h⟩).1 u v
      else 0 := by
  dsimp only [oTgtEval, oTgtVec]
  rw [p1VVal_gBlocksToP1Var R b 2 (by decide)]
  change (finSplitEquiv R (r1Dim0_2 j) 3 (((hom2RSplit R _ _ _ _ _ _ _).symm _).toLM
    (rightSumPair R (Pi.single u 1, 0))).1).2 v = _
  dsimp only [hom2RSplit, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    LinearEquiv.prodCongr_symm, LinearEquiv.prodCongr_apply, Prod.map_apply]
  rw [hom2SplitDom0_symm_rightSumPair, (hom2SplitCod0_symm_eval _ _ _ _).2]
  exact kronPairEval_hom2ToMat_symm R (.poly 3) (.poly 3) rfl rfl rfl rfl Iff.rfl _ u v

lemma ppSrcEval_vVal_ppSrc {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s)
    (u : Fin (KronKind.pPrimeKind i).dimSrc) (v : Fin (KronKind.pPrimeKind j).dimSrc) :
    ppSrcEval R j (p1VVal (gBlocksToP1Var R i j s b) (ppSrcVec R i u)) v =
      if h : s = (KronKind.pPrimeKind j).deg - (KronKind.pPrimeKind i).deg then
        (b.2.2.2.1.2.2.1 ⟨h⟩).2 u v
      else 0 := by
  dsimp only [ppSrcEval, ppSrcVec]
  rw [p1VVal_gBlocksToP1Var R b 3 (by decide)]
  change kronPairEval R (.pPrimeKind j) (graphDim_r3 j).1 (graphDim_r3 j).2
    ((finSplitEquiv R (r1Dim0_3 j) 4 (((hom2RSplit R _ _ _ _ _ _ _).symm _).toLM
      (leftSumPair R _)).1).1, (((hom2RSplit R _ _ _ _ _ _ _).symm _).toLM (leftSumPair R _)).2) v = _
  dsimp only [hom2RSplit, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    LinearEquiv.prodCongr_symm, LinearEquiv.prodCongr_apply, Prod.map_apply]
  rw [hom2SplitDom0_symm_leftSumPair, (hom2SplitCod0_symm_eval _ _ _ _).1]
  exact kronPairEval_hom2ToMat_symm R (.pPrimeKind i) (.pPrimeKind j)
    (graphDim_r3 i).1 (graphDim_r3 i).2 (graphDim_r3 j).1 (graphDim_r3 j).2 Iff.rfl _ u v

lemma oSrcEval_vVal_ppSrc {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s)
    (u : Fin (KronKind.pPrimeKind i).dimSrc) (v : Fin 4) :
    oSrcEval R j (p1VVal (gBlocksToP1Var R i j s b) (ppSrcVec R i u)) v =
      if h : s = (KronKind.poly 3).deg - (KronKind.pPrimeKind i).deg then
        (b.1.1.2.2.1 ⟨h⟩).2 u v
      else 0 := by
  dsimp only [oSrcEval, ppSrcVec]
  rw [p1VVal_gBlocksToP1Var R b 3 (by decide)]
  change (finSplitEquiv R (r1Dim0_3 j) 4 (((hom2RSplit R _ _ _ _ _ _ _).symm _).toLM
    (leftSumPair R _)).1).2 v = _
  dsimp only [hom2RSplit, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    LinearEquiv.prodCongr_symm, LinearEquiv.prodCongr_apply, Prod.map_apply]
  rw [hom2SplitDom0_symm_leftSumPair, (hom2SplitCod0_symm_eval _ _ _ _).2]
  exact kronPairEval_hom2ToMat_symm R (.pPrimeKind i) (.poly 3)
    (graphDim_r3 i).1 (graphDim_r3 i).2 rfl rfl Iff.rfl _ u v

lemma ppSrcEval_vVal_oSrc {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s)
    (u : Fin 4) (v : Fin (KronKind.pPrimeKind j).dimSrc) :
    ppSrcEval R j (p1VVal (gBlocksToP1Var R i j s b) (oSrcVec R i u)) v =
      if h : s = (KronKind.pPrimeKind j).deg - (KronKind.poly 3).deg then
        (b.1.2.2.1 ⟨h⟩).2 u v
      else 0 := by
  dsimp only [ppSrcEval, oSrcVec]
  rw [p1VVal_gBlocksToP1Var R b 3 (by decide)]
  change kronPairEval R (.pPrimeKind j) (graphDim_r3 j).1 (graphDim_r3 j).2
    ((finSplitEquiv R (r1Dim0_3 j) 4 (((hom2RSplit R _ _ _ _ _ _ _).symm _).toLM
      (rightSumPair R (Pi.single u 1, 0))).1).1,
     (((hom2RSplit R _ _ _ _ _ _ _).symm _).toLM (rightSumPair R (Pi.single u 1, 0))).2) v = _
  dsimp only [hom2RSplit, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    LinearEquiv.prodCongr_symm, LinearEquiv.prodCongr_apply, Prod.map_apply]
  rw [hom2SplitDom0_symm_rightSumPair, (hom2SplitCod0_symm_eval _ _ _ _).1]
  exact kronPairEval_hom2ToMat_symm R (.poly 3) (.pPrimeKind j)
    rfl rfl (graphDim_r3 j).1 (graphDim_r3 j).2 Iff.rfl _ u v

lemma oSrcEval_vVal_oSrc {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s) (u v : Fin 4) :
    oSrcEval R j (p1VVal (gBlocksToP1Var R i j s b) (oSrcVec R i u)) v =
      if h : s = (KronKind.poly 3).deg - (KronKind.poly 3).deg then
        (b.2.1.2.1 ⟨h⟩).2 u v
      else 0 := by
  dsimp only [oSrcEval, oSrcVec]
  rw [p1VVal_gBlocksToP1Var R b 3 (by decide)]
  change (finSplitEquiv R (r1Dim0_3 j) 4 (((hom2RSplit R _ _ _ _ _ _ _).symm _).toLM
    (rightSumPair R (Pi.single u 1, 0))).1).2 v = _
  dsimp only [hom2RSplit, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    LinearEquiv.prodCongr_symm, LinearEquiv.prodCongr_apply, Prod.map_apply]
  rw [hom2SplitDom0_symm_rightSumPair, (hom2SplitCod0_symm_eval _ _ _ _).2]
  exact kronPairEval_hom2ToMat_symm R (.poly 3) (.poly 3) rfl rfl rfl rfl Iff.rfl _ u v

lemma pTgtEval_vVal_pTgt {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s)
    (u : Fin (KronKind.pKind i).dimTgt) (v : Fin (KronKind.pKind j).dimTgt) :
    pTgtEval R j (p1VVal (gBlocksToP1Var R i j s b) (pTgtVec R i u)) v =
      if h : s = (KronKind.pKind j).deg - (KronKind.pKind i).deg then
        (b.2.2.1.2.1 ⟨h⟩).1 u v
      else 0 := by
  dsimp only [pTgtEval, pTgtVec]
  rw [p1VVal_gBlocksToP1Var R b 0 (by decide)]
  exact kronPairEval_hom2ToMat_symm R (.pKind i) (.pKind j)
    (graphDim_p0 i).1 (graphDim_p0 i).2 (graphDim_p0 j).1 (graphDim_p0 j).2 Iff.rfl _ u v

lemma pSrcEval_vVal_pSrc {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s)
    (u : Fin (KronKind.pKind i).dimSrc) (v : Fin (KronKind.pKind j).dimSrc) :
    pSrcEval R j (p1VVal (gBlocksToP1Var R i j s b) (pSrcVec R i u)) v =
      if h : s = (KronKind.pKind j).deg - (KronKind.pKind i).deg then
        (b.2.2.1.2.1 ⟨h⟩).2 u v
      else 0 := by
  dsimp only [pSrcEval, pSrcVec]
  rw [p1VVal_gBlocksToP1Var R b 1 (by decide)]
  exact kronPairEval_hom2ToMat_symm R (.pKind i) (.pKind j)
    (graphDim_p1 i).1 (graphDim_p1 i).2 (graphDim_p1 j).1 (graphDim_p1 j).2 Iff.rfl _ u v

lemma qTgtEval_vVal_qTgt {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s)
    (u : Fin (i + 3)) (v : Fin (j + 3)) :
    qTgtEval R j (p1VVal (gBlocksToP1Var R i j s b) (qTgtVec R i u)) v =
      if h : s = 0 then (b.2.2.2.2.1.2.1 ⟨h⟩).1 u v else 0 := by
  dsimp only [qTgtEval, qTgtVec]
  rw [p1VVal_gBlocksToP1Var R b 6 (by decide)]
  exact kronPairEval_hom2ToMat_symm R (.poly (i + 3)) (.poly (j + 3)) rfl rfl rfl rfl Iff.rfl _ u v

lemma qSrcEval_vVal_qSrc {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s)
    (u : Fin (i + 4)) (v : Fin (j + 4)) :
    qSrcEval R j (p1VVal (gBlocksToP1Var R i j s b) (qSrcVec R i u)) v =
      if h : s = 0 then (b.2.2.2.2.1.2.1 ⟨h⟩).2 u v else 0 := by
  dsimp only [qSrcEval, qSrcVec]
  rw [p1VVal_gBlocksToP1Var R b 7 (by decide)]
  exact kronPairEval_hom2ToMat_symm R (.poly (i + 3)) (.poly (j + 3)) rfl rfl rfl rfl Iff.rfl _ u v

/-- Direct coordinate evaluation of `hom2LeftFam` and `hom2RightFam`. -/
lemma hom2LeftFam_apply_eq {m a0 a1 a : ℕ} (K : KronKind) {d : ℤ} (s q : ℤ)
    (ha0 : a0 = K.deg0Dim a) (ha1 : a1 = K.deg1Dim a)
    (hd : d = 0 - K.deg ↔ s = q)
    (f : Fin m → Hom2 R a0 a1 1 0 d) (h : PLift (s = q)) (r : Fin m) (u : Fin a) :
    hom2LeftFam R K s q ha0 ha1 hd f h r u =
      ((f r).toLM (kronPairVec R K ha0 ha1 u)).1 0 := by
  change hom2ToMat R K (.poly 1) s q ha0 ha1 rfl rfl hd (f r) h u 0 = _
  rw [hom2ToMat_apply_eq]; rfl

lemma hom2RightFam_apply_eq {m b : ℕ} {d : ℤ} (s q : ℤ)
    (hd : d = 0 ↔ s = q)
    (f : Fin m → Hom2 R 1 0 b 0 d) (h : PLift (s = q)) (r : Fin m) (v : Fin b) :
    hom2RightFam R s q hd f h r v =
      ((f r).toLM (Pi.single 0 1, 0)).1 v := by
  change hom2ToMat R (.poly 1) (.poly b) s q rfl rfl rfl rfl hd (f r) h 0 v = _
  rw [hom2ToMat_apply_eq]; rfl

/-! #### 4.5.2 Complete `p1AVal` evaluation lemmas for `gBlocksToP1Var` -/

lemma ppSrcEval_aVal_kron1_pp {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s) (isX : Bool)
    (u : Fin (KronKind.pPrimeKind i).dimTgt) (v : Fin (KronKind.pPrimeKind j).dimSrc) :
    ppSrcEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R (.kron 1 isX) rfl) (ppTgtVec R i u)) v =
      if h : s = (KronKind.pPrimeKind j).deg - (KronKind.pPrimeKind i).deg + 1 then
        if isX then (b.2.2.2.1.2.2.2 ⟨h⟩).1 u v else (b.2.2.2.1.2.2.2 ⟨h⟩).2 u v
      else 0 := by
  dsimp only [ppSrcEval, ppTgtVec]
  rw [p1AVal_gBlocksToP1Var R b (.kron 1 isX) rfl rfl (by intro h; cases h) (by intro h; cases h)]
  cases isX <;>
  · change kronPairEval R (.pPrimeKind j) (graphDim_r3 j).1 (graphDim_r3 j).2
      ((finSplitEquiv R (r1Dim0_3 j) 4 (((hom2RSplit R _ _ _ _ _ _ _).symm _).toLM
        (leftSumPair R _)).1).1, (((hom2RSplit R _ _ _ _ _ _ _).symm _).toLM (leftSumPair R _)).2) v = _
    dsimp only [hom2RSplit, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
      LinearEquiv.prodCongr_symm, LinearEquiv.prodCongr_apply, Prod.map_apply]
    rw [hom2SplitDom0_symm_leftSumPair, (hom2SplitCod0_symm_eval _ _ _ _).1]
    exact kronPairEval_hom2ToMat_symm R (.pPrimeKind i) (.pPrimeKind j) (d := 0 + (s - 1))
      (graphDim_r2 i).1 (graphDim_r2 i).2 (graphDim_r3 j).1 (graphDim_r3 j).2
      (by dsimp [KronKind.deg]; omega) _ u v

lemma oSrcEval_aVal_kron1_pp {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s) (isX : Bool)
    (u : Fin (KronKind.pPrimeKind i).dimTgt) (v : Fin 4) :
    oSrcEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R (.kron 1 isX) rfl) (ppTgtVec R i u)) v =
      if h : s = (KronKind.poly 3).deg - (KronKind.pPrimeKind i).deg + 1 then
        if isX then (b.1.1.2.2.2 ⟨h⟩).1 u v else (b.1.1.2.2.2 ⟨h⟩).2 u v
      else 0 := by
  dsimp only [oSrcEval, ppTgtVec]
  rw [p1AVal_gBlocksToP1Var R b (.kron 1 isX) rfl rfl (by intro h; cases h) (by intro h; cases h)]
  cases isX <;>
  · change (finSplitEquiv R (r1Dim0_3 j) 4 (((hom2RSplit R _ _ _ _ _ _ _).symm _).toLM
      (leftSumPair R _)).1).2 v = _
    dsimp only [hom2RSplit, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
      LinearEquiv.prodCongr_symm, LinearEquiv.prodCongr_apply, Prod.map_apply]
    rw [hom2SplitDom0_symm_leftSumPair, (hom2SplitCod0_symm_eval _ _ _ _).2]
    exact kronPairEval_hom2ToMat_symm R (.pPrimeKind i) (.poly 3) (d := 0 + (s - 1))
      (graphDim_r2 i).1 (graphDim_r2 i).2 rfl rfl (by dsimp [KronKind.deg]; omega) _ u v

lemma ppSrcEval_aVal_kron1_o {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s) (isX : Bool)
    (u : Fin 3) (v : Fin (KronKind.pPrimeKind j).dimSrc) :
    ppSrcEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R (.kron 1 isX) rfl) (oTgtVec R i u)) v =
      if h : s = (KronKind.pPrimeKind j).deg - (KronKind.poly 3).deg + 1 then
        if isX then (b.1.2.2.2 ⟨h⟩).1 u v else (b.1.2.2.2 ⟨h⟩).2 u v
      else 0 := by
  dsimp only [ppSrcEval, oTgtVec]
  rw [p1AVal_gBlocksToP1Var R b (.kron 1 isX) rfl rfl (by intro h; cases h) (by intro h; cases h)]
  cases isX <;>
  · change kronPairEval R (.pPrimeKind j) (graphDim_r3 j).1 (graphDim_r3 j).2
      ((finSplitEquiv R (r1Dim0_3 j) 4 (((hom2RSplit R _ _ _ _ _ _ _).symm _).toLM
        (rightSumPair R (Pi.single u 1, 0))).1).1,
       (((hom2RSplit R _ _ _ _ _ _ _).symm _).toLM (rightSumPair R (Pi.single u 1, 0))).2) v = _
    dsimp only [hom2RSplit, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
      LinearEquiv.prodCongr_symm, LinearEquiv.prodCongr_apply, Prod.map_apply]
    rw [hom2SplitDom0_symm_rightSumPair, (hom2SplitCod0_symm_eval _ _ _ _).1]
    exact kronPairEval_hom2ToMat_symm R (.poly 3) (.pPrimeKind j) (d := 0 + (s - 1))
      rfl rfl (graphDim_r3 j).1 (graphDim_r3 j).2 (by dsimp [KronKind.deg]; omega) _ u v

lemma oSrcEval_aVal_kron1_o {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s) (isX : Bool)
    (u : Fin 3) (v : Fin 4) :
    oSrcEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R (.kron 1 isX) rfl) (oTgtVec R i u)) v =
      if h : s = (KronKind.poly 3).deg - (KronKind.poly 3).deg + 1 then
        if isX then (b.2.1.2.2 ⟨h⟩).1 u v else (b.2.1.2.2 ⟨h⟩).2 u v
      else 0 := by
  dsimp only [oSrcEval, oTgtVec]
  rw [p1AVal_gBlocksToP1Var R b (.kron 1 isX) rfl rfl (by intro h; cases h) (by intro h; cases h)]
  cases isX <;>
  · change (finSplitEquiv R (r1Dim0_3 j) 4 (((hom2RSplit R _ _ _ _ _ _ _).symm _).toLM
      (rightSumPair R (Pi.single u 1, 0))).1).2 v = _
    dsimp only [hom2RSplit, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
      LinearEquiv.prodCongr_symm, LinearEquiv.prodCongr_apply, Prod.map_apply]
    rw [hom2SplitDom0_symm_rightSumPair, (hom2SplitCod0_symm_eval _ _ _ _).2]
    exact kronPairEval_hom2ToMat_symm R (.poly 3) (.poly 3) (d := 0 + (s - 1))
      rfl rfl rfl rfl (by dsimp [KronKind.deg]; omega) _ u v

lemma ppTgtEval_aVal_h1 {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s)
    (u : Fin (KronKind.pKind i).dimSrc) (v : Fin (KronKind.pPrimeKind j).dimTgt) :
    ppTgtEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R .h1 rfl) (pSrcVec R i u)) v =
      if h : s = 1 + (KronKind.pPrimeKind j).deg - (KronKind.pKind i).deg then
        b.2.2.1.1.1 ⟨h⟩ u v
      else 0 := by
  dsimp only [ppTgtEval, pSrcVec]
  rw [p1AVal_gBlocksToP1Var R b .h1 rfl rfl (by intro h; cases h) (by intro h; cases h)]
  change kronPairEval R (.pPrimeKind j) (graphDim_r2 j).1 (graphDim_r2 j).2
    ((finSplitEquiv R (r1Dim0_2 j) 3 (((hom2SplitCod0 R _ _ _ _ _ _).symm _).toLM _).1).1,
     (((hom2SplitCod0 R _ _ _ _ _ _).symm _).toLM _).2) v = _
  rw [(hom2SplitCod0_symm_eval _ _ _ _).1]
  exact kronPairEval_hom2ToMat_symm R (.pKind i) (.pPrimeKind j) (d := 0 + (s - 1))
    (graphDim_p1 i).1 (graphDim_p1 i).2 (graphDim_r2 j).1 (graphDim_r2 j).2
    (by dsimp [KronKind.deg]; omega) _ u v

lemma oTgtEval_aVal_h1 {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s)
    (u : Fin (KronKind.pKind i).dimSrc) (v : Fin 3) :
    oTgtEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R .h1 rfl) (pSrcVec R i u)) v =
      if h : s = 1 + 0 - (KronKind.pKind i).deg then b.1.1.1.2.1 ⟨h⟩ u v else 0 := by
  dsimp only [oTgtEval, pSrcVec]
  rw [p1AVal_gBlocksToP1Var R b .h1 rfl rfl (by intro h; cases h) (by intro h; cases h)]
  change (finSplitEquiv R (r1Dim0_2 j) 3 (((hom2SplitCod0 R _ _ _ _ _ _).symm _).toLM _).1).2 v = _
  rw [(hom2SplitCod0_symm_eval _ _ _ _).2]
  exact kronPairEval_hom2ToMat_symm R (.pKind i) (.poly 3) (d := 0 + (s - 1))
    (graphDim_p1 i).1 (graphDim_p1 i).2 rfl rfl (by dsimp [KronKind.deg]; omega) _ u v

lemma ppSrcEval_aVal_h0 {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s)
    (u : Fin (KronKind.pKind i).dimTgt) (v : Fin (KronKind.pPrimeKind j).dimSrc) :
    ppSrcEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R .h0 rfl) (pTgtVec R i u)) v =
      if h : s = 1 + (KronKind.pPrimeKind j).deg - (KronKind.pKind i).deg + 1 then
        b.2.2.1.1.2 ⟨h⟩ u v
      else 0 := by
  dsimp only [ppSrcEval, pTgtVec]
  rw [p1AVal_gBlocksToP1Var R b .h0 rfl rfl (by intro h; cases h) (by intro h; cases h)]
  change kronPairEval R (.pPrimeKind j) (graphDim_r3 j).1 (graphDim_r3 j).2
    ((finSplitEquiv R (r1Dim0_3 j) 4 (((hom2SplitCod0 R _ _ _ _ _ _).symm _).toLM _).1).1,
     (((hom2SplitCod0 R _ _ _ _ _ _).symm _).toLM _).2) v = _
  rw [(hom2SplitCod0_symm_eval _ _ _ _).1]
  exact kronPairEval_hom2ToMat_symm R (.pKind i) (.pPrimeKind j) (d := -1 + (s - 1))
    (graphDim_p0 i).1 (graphDim_p0 i).2 (graphDim_r3 j).1 (graphDim_r3 j).2
    (by dsimp [KronKind.deg]; omega) _ u v

lemma oSrcEval_aVal_h0 {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s)
    (u : Fin (KronKind.pKind i).dimTgt) (v : Fin 4) :
    oSrcEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R .h0 rfl) (pTgtVec R i u)) v =
      if h : s = 1 + 0 - (KronKind.pKind i).deg + 1 then b.1.1.1.2.2 ⟨h⟩ u v else 0 := by
  dsimp only [oSrcEval, pTgtVec]
  rw [p1AVal_gBlocksToP1Var R b .h0 rfl rfl (by intro h; cases h) (by intro h; cases h)]
  change (finSplitEquiv R (r1Dim0_3 j) 4 (((hom2SplitCod0 R _ _ _ _ _ _).symm _).toLM _).1).2 v = _
  rw [(hom2SplitCod0_symm_eval _ _ _ _).2]
  exact kronPairEval_hom2ToMat_symm R (.pKind i) (.poly 3) (d := -1 + (s - 1))
    (graphDim_p0 i).1 (graphDim_p0 i).2 rfl rfl (by dsimp [KronKind.deg]; omega) _ u v

lemma eEval_aVal_c_pp {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s) (k : Fin 4)
    (u : Fin (KronKind.pPrimeKind i).dimSrc) :
    eEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R (.c k) rfl) (ppSrcVec R i u)) =
      if h : s = 1 - (KronKind.pPrimeKind i).deg then b.1.1.2.1.1 ⟨h⟩ k u else 0 := by
  dsimp only [eEval, ppSrcVec]
  rw [p1AVal_gBlocksToP1Var R b (.c k) rfl rfl (by intro h; cases h) (by intro h; cases h)]
  change (((hom2SplitDom0 R _ _ _ _ _ _).symm _).toLM (leftSumPair R _)).1 0 = _
  rw [hom2SplitDom0_symm_leftSumPair]
  exact kronPairEval_hom2ToMat_symm R (.pPrimeKind i) (.poly 1) (d := 0 + (s - 1))
    (graphDim_r3 i).1 (graphDim_r3 i).2 rfl rfl (by dsimp [KronKind.deg]; omega) _ u 0

lemma eEval_aVal_c_o {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s) (k u : Fin 4) :
    eEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R (.c k) rfl) (oSrcVec R i u)) =
      if h : s = 1 - 0 then b.2.1.1.1 ⟨h⟩ k u else 0 := by
  dsimp only [eEval, oSrcVec]
  rw [p1AVal_gBlocksToP1Var R b (.c k) rfl rfl (by intro h; cases h) (by intro h; cases h)]
  change (((hom2SplitDom0 R _ _ _ _ _ _).symm _).toLM (rightSumPair R (Pi.single u 1, 0))).1 0 = _
  rw [hom2SplitDom0_symm_rightSumPair]
  exact kronPairEval_hom2ToMat_symm R (.poly 3) (.poly 1) (d := 0 + (s - 1))
    rfl rfl rfl rfl (by dsimp [KronKind.deg]; omega) _ u 0

lemma eEval_aVal_cR_pp {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s) (k : Fin 5)
    (u : Fin (KronKind.pPrimeKind i).dimTgt) :
    eEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R (.cR k) rfl) (ppTgtVec R i u)) =
      if h : s = 1 - (KronKind.pPrimeKind i).deg + 1 then b.1.1.2.1.2 ⟨h⟩ k u else 0 := by
  dsimp only [eEval, ppTgtVec]
  rw [p1AVal_gBlocksToP1Var R b (.cR k) rfl rfl (by intro h; cases h) (by intro h; cases h)]
  change (((hom2SplitDom0 R _ _ _ _ _ _).symm _).toLM (leftSumPair R _)).1 0 = _
  rw [hom2SplitDom0_symm_leftSumPair]
  exact kronPairEval_hom2ToMat_symm R (.pPrimeKind i) (.poly 1) (d := -1 + (s - 1))
    (graphDim_r2 i).1 (graphDim_r2 i).2 rfl rfl (by dsimp [KronKind.deg]; omega) _ u 0

lemma eEval_aVal_cR_o {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s) (k : Fin 5) (u : Fin 3) :
    eEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R (.cR k) rfl) (oTgtVec R i u)) =
      if h : s = 1 - 0 + 1 then b.2.1.1.2 ⟨h⟩ k u else 0 := by
  dsimp only [eEval, oTgtVec]
  rw [p1AVal_gBlocksToP1Var R b (.cR k) rfl rfl (by intro h; cases h) (by intro h; cases h)]
  change (((hom2SplitDom0 R _ _ _ _ _ _).symm _).toLM (rightSumPair R (Pi.single u 1, 0))).1 0 = _
  rw [hom2SplitDom0_symm_rightSumPair]
  exact kronPairEval_hom2ToMat_symm R (.poly 3) (.poly 1) (d := -1 + (s - 1))
    rfl rfl rfl rfl (by dsimp [KronKind.deg]; omega) _ u 0

lemma eEval_aVal_abv0_pp {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s) (k : Fin 3)
    (u : Fin (KronKind.pPrimeKind i).dimSrc) :
    eEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R (.abv 0 k) rfl) (ppSrcVec R i u)) =
      if h : s = 1 - (KronKind.pPrimeKind i).deg then b.2.2.2.1.2.1.1.1 ⟨h⟩ k u else 0 := by
  dsimp only [eEval, ppSrcVec]
  rw [p1AVal_gBlocksToP1Var R b (.abv 0 k) rfl rfl (by intro h; cases h) (by intro h; cases h)]
  change (((hom2SplitDom0 R _ _ _ _ _ _).symm _).toLM (leftSumPair R _)).1 0 = _
  rw [hom2SplitDom0_symm_leftSumPair]
  exact kronPairEval_hom2ToMat_symm R (.pPrimeKind i) (.poly 1) (d := 0 + (s - 1))
    (graphDim_r3 i).1 (graphDim_r3 i).2 rfl rfl (by dsimp [KronKind.deg]; omega) _ u 0

lemma eEval_aVal_abv1_pp {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s) (k : Fin 3)
    (u : Fin (KronKind.pPrimeKind i).dimSrc) :
    eEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R (.abv 1 k) rfl) (ppSrcVec R i u)) =
      if h : s = 1 - (KronKind.pPrimeKind i).deg then b.2.2.2.1.2.1.2.1 ⟨h⟩ k u else 0 := by
  dsimp only [eEval, ppSrcVec]
  rw [p1AVal_gBlocksToP1Var R b (.abv 1 k) rfl rfl (by intro h; cases h) (by intro h; cases h)]
  change (((hom2SplitDom0 R _ _ _ _ _ _).symm _).toLM (leftSumPair R _)).1 0 = _
  rw [hom2SplitDom0_symm_leftSumPair]
  exact kronPairEval_hom2ToMat_symm R (.pPrimeKind i) (.poly 1) (d := 0 + (s - 1))
    (graphDim_r3 i).1 (graphDim_r3 i).2 rfl rfl (by dsimp [KronKind.deg]; omega) _ u 0

lemma eEval_aVal_abv0_o {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s) (k : Fin 3) (u : Fin 4) :
    eEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R (.abv 0 k) rfl) (oSrcVec R i u)) =
      if h : s = 1 - 0 then b.1.2.1.2.1.1 ⟨h⟩ k u else 0 := by
  dsimp only [eEval, oSrcVec]
  rw [p1AVal_gBlocksToP1Var R b (.abv 0 k) rfl rfl (by intro h; cases h) (by intro h; cases h)]
  change (((hom2SplitDom0 R _ _ _ _ _ _).symm _).toLM (rightSumPair R (Pi.single u 1, 0))).1 0 = _
  rw [hom2SplitDom0_symm_rightSumPair]
  exact kronPairEval_hom2ToMat_symm R (.poly 3) (.poly 1) (d := 0 + (s - 1))
    rfl rfl rfl rfl (by dsimp [KronKind.deg]; omega) _ u 0

lemma eEval_aVal_abv1_o {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s) (k : Fin 3) (u : Fin 4) :
    eEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R (.abv 1 k) rfl) (oSrcVec R i u)) =
      if h : s = 1 - 0 then b.1.2.1.2.2.1 ⟨h⟩ k u else 0 := by
  dsimp only [eEval, oSrcVec]
  rw [p1AVal_gBlocksToP1Var R b (.abv 1 k) rfl rfl (by intro h; cases h) (by intro h; cases h)]
  change (((hom2SplitDom0 R _ _ _ _ _ _).symm _).toLM (rightSumPair R (Pi.single u 1, 0))).1 0 = _
  rw [hom2SplitDom0_symm_rightSumPair]
  exact kronPairEval_hom2ToMat_symm R (.poly 3) (.poly 1) (d := 0 + (s - 1))
    rfl rfl rfl rfl (by dsimp [KronKind.deg]; omega) _ u 0

lemma eEval_aVal_abvR0_o {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s) (k : Fin 4) (u : Fin 3) :
    eEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R (.abvR 0 k) rfl) (oTgtVec R i u)) =
      if h : s = 1 - 0 + 1 then b.1.2.1.2.1.2 ⟨h⟩ k u else 0 := by
  dsimp only [eEval, oTgtVec]
  rw [p1AVal_gBlocksToP1Var R b (.abvR 0 k) rfl rfl (by intro h; cases h) (by intro h; cases h)]
  change (((hom2SplitDom0 R _ _ _ _ _ _).symm _).toLM (rightSumPair R (Pi.single u 1, 0))).1 0 = _
  rw [hom2SplitDom0_symm_rightSumPair]
  exact kronPairEval_hom2ToMat_symm R (.poly 3) (.poly 1) (d := -1 + (s - 1))
    rfl rfl rfl rfl (by dsimp [KronKind.deg]; omega) _ u 0

lemma eEval_aVal_abvR1_o {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s) (k : Fin 4) (u : Fin 3) :
    eEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R (.abvR 1 k) rfl) (oTgtVec R i u)) =
      if h : s = 1 - 0 + 1 then b.1.2.1.2.2.2 ⟨h⟩ k u else 0 := by
  dsimp only [eEval, oTgtVec]
  rw [p1AVal_gBlocksToP1Var R b (.abvR 1 k) rfl rfl (by intro h; cases h) (by intro h; cases h)]
  change (((hom2SplitDom0 R _ _ _ _ _ _).symm _).toLM (rightSumPair R (Pi.single u 1, 0))).1 0 = _
  rw [hom2SplitDom0_symm_rightSumPair]
  exact kronPairEval_hom2ToMat_symm R (.poly 3) (.poly 1) (d := -1 + (s - 1))
    rfl rfl rfl rfl (by dsimp [KronKind.deg]; omega) _ u 0

lemma eEval_aVal_rel1 {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s) (k : Fin 3)
    (u : Fin (KronKind.pKind i).dimSrc) :
    eEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R (.rel1 k) rfl) (pSrcVec R i u)) =
      if h : s = 2 - (KronKind.pKind i).deg then b.1.1.1.1.1 ⟨h⟩ k u else 0 := by
  dsimp only [eEval, pSrcVec]
  rw [p1AVal_gBlocksToP1Var R b (.rel1 k) rfl rfl (by intro h; cases h) (by intro h; cases h)]
  exact kronPairEval_hom2ToMat_symm R (.pKind i) (.poly 1) (d := -1 + (s - 1))
    (graphDim_p1 i).1 (graphDim_p1 i).2 rfl rfl (by dsimp [KronKind.deg]; omega) _ u 0

lemma qTgtEval_aVal_rel2_o {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s) (u : Fin 4) (v : Fin (j + 3)) :
    qTgtEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R .rel2 rfl) (oSrcVec R i u)) v =
      if h : s = 2 + 0 - 0 then b.1.2.1.1.1 ⟨h⟩ u v else 0 := by
  dsimp only [qTgtEval, oSrcVec]
  rw [p1AVal_gBlocksToP1Var R b .rel2 rfl rfl (by intro h; cases h) (by intro h; cases h)]
  change (((hom2SplitDom0 R _ _ _ _ _ _).symm _).toLM (rightSumPair R (Pi.single u 1, 0))).1 v = _
  rw [hom2SplitDom0_symm_rightSumPair]
  exact kronPairEval_hom2ToMat_symm R (.poly 3) (.poly (j + 3)) (d := -1 + (s - 1))
    rfl rfl rfl rfl (by dsimp [KronKind.deg]; omega) _ u v

lemma qTgtEval_aVal_rel2_pp {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s)
    (u : Fin (KronKind.pPrimeKind i).dimSrc) (v : Fin (j + 3)) :
    qTgtEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R .rel2 rfl) (ppSrcVec R i u)) v =
      if h : s = 2 + 0 - (KronKind.pPrimeKind i).deg then b.2.2.2.1.1.1 ⟨h⟩ u v else 0 := by
  dsimp only [qTgtEval, ppSrcVec]
  rw [p1AVal_gBlocksToP1Var R b .rel2 rfl rfl (by intro h; cases h) (by intro h; cases h)]
  change (((hom2SplitDom0 R _ _ _ _ _ _).symm _).toLM (leftSumPair R _)).1 v = _
  rw [hom2SplitDom0_symm_leftSumPair]
  exact kronPairEval_hom2ToMat_symm R (.pPrimeKind i) (.poly (j + 3)) (d := -1 + (s - 1))
    (graphDim_r3 i).1 (graphDim_r3 i).2 rfl rfl (by dsimp [KronKind.deg]; omega) _ u v

lemma pSrcEval_aVal_kron0 {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s) (isX : Bool)
    (u : Fin (KronKind.pKind i).dimTgt) (v : Fin (KronKind.pKind j).dimSrc) :
    pSrcEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R (.kron 0 isX) rfl) (pTgtVec R i u)) v =
      if h : s = (KronKind.pKind j).deg - (KronKind.pKind i).deg + 1 then
        if isX then (b.2.2.1.2.2 ⟨h⟩).1 u v else (b.2.2.1.2.2 ⟨h⟩).2 u v
      else 0 := by
  dsimp only [pSrcEval, pTgtVec]
  rw [p1AVal_gBlocksToP1Var R b (.kron 0 isX) rfl rfl (by intro h; cases h) (by intro h; cases h)]
  cases isX <;>
    exact kronPairEval_hom2ToMat_symm R (.pKind i) (.pKind j) (d := 0 + (s - 1))
      (graphDim_p0 i).1 (graphDim_p0 i).2 (graphDim_p1 j).1 (graphDim_p1 j).2
      (by dsimp [KronKind.deg]; omega) _ u v

lemma qSrcEval_aVal_kron2 {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s) (isX : Bool)
    (u : Fin (i + 3)) (v : Fin (j + 4)) :
    qSrcEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R (.kron 2 isX) rfl) (qTgtVec R i u)) v =
      if h : s = 0 + 1 then
        if isX then (b.2.2.2.2.1.2.2 ⟨h⟩).1 u v else (b.2.2.2.2.1.2.2 ⟨h⟩).2 u v
      else 0 := by
  dsimp only [qSrcEval, qTgtVec]
  rw [p1AVal_gBlocksToP1Var R b (.kron 2 isX) rfl rfl (by intro h; cases h) (by intro h; cases h)]
  cases isX <;>
    exact kronPairEval_hom2ToMat_symm R (.poly (i + 3)) (.poly (j + 3)) (d := 0 + (s - 1))
      rfl rfl rfl rfl (by dsimp [KronKind.deg]; omega) _ u v

lemma qTgtEval_aVal_q0 {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s) (k : Fin 3) (v : Fin (j + 3)) :
    qTgtEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R (.q 0 k) rfl) (hVec R i)) v =
      if h : s = 1 then b.2.2.2.2.1.1.1.1 ⟨h⟩ k v else 0 := by
  dsimp only [qTgtEval, hVec]
  rw [p1AVal_gBlocksToP1Var R b (.q 0 k) rfl rfl (by intro h; cases h) (by intro h; cases h)]
  exact kronPairEval_hom2ToMat_symm R (.poly 1) (.poly (j + 3)) (d := 0 + (s - 1))
    rfl rfl rfl rfl (by dsimp [KronKind.deg]; omega) _ 0 v

lemma qTgtEval_aVal_q1 {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s) (k : Fin 3) (v : Fin (j + 3)) :
    qTgtEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R (.q 1 k) rfl) (hVec R i)) v =
      if h : s = 1 then b.2.2.2.2.1.1.2.1 ⟨h⟩ k v else 0 := by
  dsimp only [qTgtEval, hVec]
  rw [p1AVal_gBlocksToP1Var R b (.q 1 k) rfl rfl (by intro h; cases h) (by intro h; cases h)]
  exact kronPairEval_hom2ToMat_symm R (.poly 1) (.poly (j + 3)) (d := 0 + (s - 1))
    rfl rfl rfl rfl (by dsimp [KronKind.deg]; omega) _ 0 v

lemma qSrcEval_aVal_qR0 {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s) (k : Fin 2) (v : Fin (j + 4)) :
    qSrcEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R (.qR 0 k) rfl) (hVec R i)) v =
      if h : s = 1 + 1 then b.2.2.2.2.1.1.1.2 ⟨h⟩ k v else 0 := by
  dsimp only [qSrcEval, hVec]
  rw [p1AVal_gBlocksToP1Var R b (.qR 0 k) rfl rfl (by intro h; cases h) (by intro h; cases h)]
  exact kronPairEval_hom2ToMat_symm R (.poly 1) (.poly (j + 4)) (d := -1 + (s - 1))
    rfl rfl rfl rfl (by dsimp [KronKind.deg]; omega) _ 0 v

lemma qSrcEval_aVal_qR1 {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s) (k : Fin 2) (v : Fin (j + 4)) :
    qSrcEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R (.qR 1 k) rfl) (hVec R i)) v =
      if h : s = 1 + 1 then b.2.2.2.2.1.1.2.2 ⟨h⟩ k v else 0 := by
  dsimp only [qSrcEval, hVec]
  rw [p1AVal_gBlocksToP1Var R b (.qR 1 k) rfl rfl (by intro h; cases h) (by intro h; cases h)]
  exact kronPairEval_hom2ToMat_symm R (.poly 1) (.poly (j + 4)) (d := -1 + (s - 1))
    rfl rfl rfl rfl (by dsimp [KronKind.deg]; omega) _ 0 v

lemma eEval_aVal_abvR0_pp {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s) (k : Fin 4)
    (u : Fin (KronKind.pPrimeKind i).dimTgt) :
    eEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R (.abvR 0 k) rfl) (ppTgtVec R i u)) =
      if h : s = 1 - (KronKind.pPrimeKind i).deg + 1 then b.2.2.2.1.2.1.1.2 ⟨h⟩ k u else 0 := by
  dsimp only [eEval, ppTgtVec]
  rw [p1AVal_gBlocksToP1Var R b (.abvR 0 k) rfl rfl (by intro h; cases h) (by intro h; cases h)]
  change (((hom2SplitDom0 R _ _ _ _ _ _).symm _).toLM (leftSumPair R _)).1 0 = _
  rw [hom2SplitDom0_symm_leftSumPair]
  exact kronPairEval_hom2ToMat_symm R (.pPrimeKind i) (.poly 1) (d := -1 + (s - 1))
    (graphDim_r2 i).1 (graphDim_r2 i).2 rfl rfl (by dsimp [KronKind.deg]; omega) _ u 0

lemma eEval_aVal_abvR1_pp {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s) (k : Fin 4)
    (u : Fin (KronKind.pPrimeKind i).dimTgt) :
    eEval R j (p1AVal (gBlocksToP1Var R i j s b) (pA R (.abvR 1 k) rfl) (ppTgtVec R i u)) =
      if h : s = 1 - (KronKind.pPrimeKind i).deg + 1 then b.2.2.2.1.2.1.2.2 ⟨h⟩ k u else 0 := by
  dsimp only [eEval, ppTgtVec]
  rw [p1AVal_gBlocksToP1Var R b (.abvR 1 k) rfl rfl (by intro h; cases h) (by intro h; cases h)]
  change (((hom2SplitDom0 R _ _ _ _ _ _).symm _).toLM (leftSumPair R _)).1 0 = _
  rw [hom2SplitDom0_symm_leftSumPair]
  exact kronPairEval_hom2ToMat_symm R (.pPrimeKind i) (.poly 1) (d := -1 + (s - 1))
    (graphDim_r2 i).1 (graphDim_r2 i).2 rfl rfl (by dsimp [KronKind.deg]; omega) _ u 0

/-! #### 4.5.3 Output coordinate extraction for `(gBlocksComplex R i j).d s b` -/

lemma gBlocks_d_rPO_kron {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s)
    (h : PLift (s + 1 = (KronKind.poly 3).deg - (KronKind.pPrimeKind i).deg + 1))
    (u : Fin (KronKind.pPrimeKind i).dimTgt) (v : Fin 4) :
    (((gBlocksComplex R i j).d s b).1.1.2.2.2 h).1 u v =
      oSrcEval R j (p1AVal (p1VarD (gBlocksToP1Var R i j s b)) (pA R (.kron 1 true) rfl) (ppTgtVec R i u)) v ∧
    (((gBlocksComplex R i j).d s b).1.1.2.2.2 h).2 u v =
      oSrcEval R j (p1AVal (p1VarD (gBlocksToP1Var R i j s b)) (pA R (.kron 1 false) rfl) (ppTgtVec R i u)) v := by
  constructor
  · dsimp only [oSrcEval, ppTgtVec]
    change hom2ToMat R (.pPrimeKind i) (.poly 3) (d := 0 + (s + 1 - 1)) (s + 1) _ _ _ rfl rfl (by dsimp [KronKind.deg]; omega) _ h u v = _
    rw [hom2ToMat_apply_eq]
    dsimp only [kronPairEval, hom2RSplit, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply, Prod.map_apply]
    rw [(hom2SplitCod0_toLM _ _ _).2, (hom2SplitDom0_toLM _ _).1]; simp only [Fin.eta]
    exact congrArg (fun p ↦ (finSplitEquiv R (r1Dim0_3 j) 4 p.1).2 v)
      (gNoTComplex_d_aVal R _ ⟨⟨⟨⟨.kron 1 true, rfl⟩, rfl⟩, by intro h; cases h⟩, by intro h; cases h⟩ _)
  · dsimp only [oSrcEval, ppTgtVec]
    change hom2ToMat R (.pPrimeKind i) (.poly 3) (d := 0 + (s + 1 - 1)) (s + 1) _ _ _ rfl rfl (by dsimp [KronKind.deg]; omega) _ h u v = _
    rw [hom2ToMat_apply_eq]
    dsimp only [kronPairEval, hom2RSplit, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply, Prod.map_apply]
    rw [(hom2SplitCod0_toLM _ _ _).2, (hom2SplitDom0_toLM _ _).1]; simp only [Fin.eta]
    exact congrArg (fun p ↦ (finSplitEquiv R (r1Dim0_3 j) 4 p.1).2 v)
      (gNoTComplex_d_aVal R _ ⟨⟨⟨⟨.kron 1 false, rfl⟩, rfl⟩, by intro h; cases h⟩, by intro h; cases h⟩ _)

lemma gBlocks_d_rOP_kron {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s)
    (h : PLift (s + 1 = (KronKind.pPrimeKind j).deg - (KronKind.poly 3).deg + 1))
    (u : Fin 3) (v : Fin (KronKind.pPrimeKind j).dimSrc) :
    (((gBlocksComplex R i j).d s b).1.2.2.2 h).1 u v =
      ppSrcEval R j (p1AVal (p1VarD (gBlocksToP1Var R i j s b)) (pA R (.kron 1 true) rfl) (oTgtVec R i u)) v ∧
    (((gBlocksComplex R i j).d s b).1.2.2.2 h).2 u v =
      ppSrcEval R j (p1AVal (p1VarD (gBlocksToP1Var R i j s b)) (pA R (.kron 1 false) rfl) (oTgtVec R i u)) v := by
  constructor
  · dsimp only [ppSrcEval, oTgtVec]
    change hom2ToMat R (.poly 3) (.pPrimeKind j) (d := 0 + (s + 1 - 1)) (s + 1) _ rfl rfl _ _ (by dsimp [KronKind.deg]; omega) _ h u v = _
    rw [hom2ToMat_apply_eq]
    dsimp only [kronPairVec, hom2RSplit, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply, Prod.map_apply]
    rw [(hom2SplitCod0_toLM _ _ _).1, (hom2SplitDom0_toLM _ _).2]; simp only [Fin.eta]
    exact congrArg (fun p ↦ kronPairEval R (.pPrimeKind j) (graphDim_r3 j).1 (graphDim_r3 j).2
        ((finSplitEquiv R (r1Dim0_3 j) 4 p.1).1, p.2) v)
      (gNoTComplex_d_aVal R _ ⟨⟨⟨⟨.kron 1 true, rfl⟩, rfl⟩, by intro h; cases h⟩, by intro h; cases h⟩ _)
  · dsimp only [ppSrcEval, oTgtVec]
    change hom2ToMat R (.poly 3) (.pPrimeKind j) (d := 0 + (s + 1 - 1)) (s + 1) _ rfl rfl _ _ (by dsimp [KronKind.deg]; omega) _ h u v = _
    rw [hom2ToMat_apply_eq]
    dsimp only [kronPairVec, hom2RSplit, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply, Prod.map_apply]
    rw [(hom2SplitCod0_toLM _ _ _).1, (hom2SplitDom0_toLM _ _).2]; simp only [Fin.eta]
    exact congrArg (fun p ↦ kronPairEval R (.pPrimeKind j) (graphDim_r3 j).1 (graphDim_r3 j).2
        ((finSplitEquiv R (r1Dim0_3 j) 4 p.1).1, p.2) v)
      (gNoTComplex_d_aVal R _ ⟨⟨⟨⟨.kron 1 false, rfl⟩, rfl⟩, by intro h; cases h⟩, by intro h; cases h⟩ _)

lemma gBlocks_d_rOO_kron {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s)
    (h : PLift (s + 1 = (KronKind.poly 3).deg - (KronKind.poly 3).deg + 1))
    (u : Fin 3) (v : Fin 4) :
    (((gBlocksComplex R i j).d s b).2.1.2.2 h).1 u v =
      oSrcEval R j (p1AVal (p1VarD (gBlocksToP1Var R i j s b)) (pA R (.kron 1 true) rfl) (oTgtVec R i u)) v ∧
    (((gBlocksComplex R i j).d s b).2.1.2.2 h).2 u v =
      oSrcEval R j (p1AVal (p1VarD (gBlocksToP1Var R i j s b)) (pA R (.kron 1 false) rfl) (oTgtVec R i u)) v := by
  constructor
  · dsimp only [oSrcEval, oTgtVec]
    change hom2ToMat R (.poly 3) (.poly 3) (d := 0 + (s + 1 - 1)) (s + 1) _ rfl rfl rfl rfl (by dsimp [KronKind.deg]; omega) _ h u v = _
    rw [hom2ToMat_apply_eq]
    dsimp only [kronPairEval, kronPairVec, hom2RSplit, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply, Prod.map_apply]
    rw [(hom2SplitCod0_toLM _ _ _).2, (hom2SplitDom0_toLM _ _).2]; simp only [Fin.eta]
    exact congrArg (fun p ↦ (finSplitEquiv R (r1Dim0_3 j) 4 p.1).2 v)
      (gNoTComplex_d_aVal R _ ⟨⟨⟨⟨.kron 1 true, rfl⟩, rfl⟩, by intro h; cases h⟩, by intro h; cases h⟩ _)
  · dsimp only [oSrcEval, oTgtVec]
    change hom2ToMat R (.poly 3) (.poly 3) (d := 0 + (s + 1 - 1)) (s + 1) _ rfl rfl rfl rfl (by dsimp [KronKind.deg]; omega) _ h u v = _
    rw [hom2ToMat_apply_eq]
    dsimp only [kronPairEval, kronPairVec, hom2RSplit, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply, Prod.map_apply]
    rw [(hom2SplitCod0_toLM _ _ _).2, (hom2SplitDom0_toLM _ _).2]; simp only [Fin.eta]
    exact congrArg (fun p ↦ (finSplitEquiv R (r1Dim0_3 j) 4 p.1).2 v)
      (gNoTComplex_d_aVal R _ ⟨⟨⟨⟨.kron 1 false, rfl⟩, rfl⟩, by intro h; cases h⟩, by intro h; cases h⟩ _)

lemma gBlocks_d_rPP_kron {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s)
    (h : PLift (s + 1 = (KronKind.pPrimeKind j).deg - (KronKind.pPrimeKind i).deg + 1))
    (u : Fin (KronKind.pPrimeKind i).dimTgt) (v : Fin (KronKind.pPrimeKind j).dimSrc) :
    (((gBlocksComplex R i j).d s b).2.2.2.1.2.2.2 h).1 u v =
      ppSrcEval R j (p1AVal (p1VarD (gBlocksToP1Var R i j s b)) (pA R (.kron 1 true) rfl) (ppTgtVec R i u)) v ∧
    (((gBlocksComplex R i j).d s b).2.2.2.1.2.2.2 h).2 u v =
      ppSrcEval R j (p1AVal (p1VarD (gBlocksToP1Var R i j s b)) (pA R (.kron 1 false) rfl) (ppTgtVec R i u)) v := by
  constructor
  · dsimp only [ppSrcEval, ppTgtVec]
    change hom2ToMat R (.pPrimeKind i) (.pPrimeKind j) (d := 0 + (s + 1 - 1)) (s + 1) _ _ _ _ _ (by dsimp [KronKind.deg]; omega) _ h u v = _
    rw [hom2ToMat_apply_eq]
    dsimp only [hom2RSplit, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply, Prod.map_apply]
    rw [(hom2SplitCod0_toLM _ _ _).1, (hom2SplitDom0_toLM _ _).1]
    exact congrArg (fun p ↦ kronPairEval R (.pPrimeKind j) (graphDim_r3 j).1 (graphDim_r3 j).2
        ((finSplitEquiv R (r1Dim0_3 j) 4 p.1).1, p.2) v)
      (gNoTComplex_d_aVal R _ ⟨⟨⟨⟨.kron 1 true, rfl⟩, rfl⟩, by intro h; cases h⟩, by intro h; cases h⟩ _)
  · dsimp only [ppSrcEval, ppTgtVec]
    change hom2ToMat R (.pPrimeKind i) (.pPrimeKind j) (d := 0 + (s + 1 - 1)) (s + 1) _ _ _ _ _ (by dsimp [KronKind.deg]; omega) _ h u v = _
    rw [hom2ToMat_apply_eq]
    dsimp only [hom2RSplit, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply, Prod.map_apply]
    rw [(hom2SplitCod0_toLM _ _ _).1, (hom2SplitDom0_toLM _ _).1]
    exact congrArg (fun p ↦ kronPairEval R (.pPrimeKind j) (graphDim_r3 j).1 (graphDim_r3 j).2
        ((finSplitEquiv R (r1Dim0_3 j) 4 p.1).1, p.2) v)
      (gNoTComplex_d_aVal R _ ⟨⟨⟨⟨.kron 1 false, rfl⟩, rfl⟩, by intro h; cases h⟩, by intro h; cases h⟩ _)

lemma gBlocks_d_cP {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s)
    (h : PLift (s + 1 = 1 - (KronKind.pPrimeKind i).deg))
    (k : Fin 4) (u : Fin (KronKind.pPrimeKind i).dimSrc) :
    ((gBlocksComplex R i j).d s b).1.1.2.1.1 h k u =
      eEval R j (p1AVal (p1VarD (gBlocksToP1Var R i j s b)) (pA R (.c k) rfl) (ppSrcVec R i u)) := by
  dsimp only [eEval, ppSrcVec]
  rw [show ((gBlocksComplex R i j).d s b).1.1.2.1.1 h k u =
      hom2LeftFam R (.pPrimeKind i) (s + 1) (1 - (KronKind.pPrimeKind i).deg)
        (graphDim_r3 i).1 (graphDim_r3 i).2 (by dsimp [KronKind.deg]; omega)
        (fun r ↦ (hom2SplitDom0 R (r1Dim0_3 i) 4 (graphDim1 i 3) 1 0 (0 + (s + 1 - 1))
          ((gNoTUnpackEquiv R i j (s + 1) ((gNoTComplex R i j).d s ((gNoTToBlocksEquiv R i j s).symm b))).2.2.2.2.1.1 r)).1) h k u from rfl]
  rw [hom2LeftFam_apply_eq, (hom2SplitDom0_toLM R _).1]
  exact congrArg (fun p : (Fin 1 → R) × (Fin 0 → R) ↦ p.1 0)
    (gNoTComplex_d_aVal R _ ⟨⟨⟨⟨.c k, rfl⟩, rfl⟩, by intro h; cases h⟩, by intro h; cases h⟩ _)

lemma gBlocks_d_cRP {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s)
    (h : PLift (s + 1 = 1 - (KronKind.pPrimeKind i).deg + 1))
    (k : Fin 5) (u : Fin (KronKind.pPrimeKind i).dimTgt) :
    ((gBlocksComplex R i j).d s b).1.1.2.1.2 h k u =
      eEval R j (p1AVal (p1VarD (gBlocksToP1Var R i j s b)) (pA R (.cR k) rfl) (ppTgtVec R i u)) := by
  dsimp only [eEval, ppTgtVec]
  rw [show ((gBlocksComplex R i j).d s b).1.1.2.1.2 h k u =
      hom2LeftFam R (.pPrimeKind i) (s + 1) (1 - (KronKind.pPrimeKind i).deg + 1)
        (graphDim_r2 i).1 (graphDim_r2 i).2 (by dsimp [KronKind.deg]; omega)
        (fun r ↦ (hom2SplitDom0 R (r1Dim0_2 i) 3 (graphDim1 i 2) 1 0 (-1 + (s + 1 - 1))
          ((gNoTUnpackEquiv R i j (s + 1) ((gNoTComplex R i j).d s ((gNoTToBlocksEquiv R i j s).symm b))).2.2.2.2.1.2 r)).1) h k u from rfl]
  rw [hom2LeftFam_apply_eq, (hom2SplitDom0_toLM R _).1]
  exact congrArg (fun p : (Fin 1 → R) × (Fin 0 → R) ↦ p.1 0)
    (gNoTComplex_d_aVal R _ ⟨⟨⟨⟨.cR k, rfl⟩, rfl⟩, by intro h; cases h⟩, by intro h; cases h⟩ _)

lemma gBlocks_d_cO {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s)
    (h : PLift (s + 1 = 1 - 0)) (k u : Fin 4) :
    ((gBlocksComplex R i j).d s b).2.1.1.1 h k u =
      eEval R j (p1AVal (p1VarD (gBlocksToP1Var R i j s b)) (pA R (.c k) rfl) (oSrcVec R i u)) := by
  dsimp only [eEval, oSrcVec]
  rw [show ((gBlocksComplex R i j).d s b).2.1.1.1 h k u =
      hom2LeftFam R (.poly 3) (s + 1) (1 - 0) rfl rfl (by dsimp [KronKind.deg]; omega)
        (fun r ↦ (hom2SplitDom0 R (r1Dim0_3 i) 4 (graphDim1 i 3) 1 0 (0 + (s + 1 - 1))
          ((gNoTUnpackEquiv R i j (s + 1) ((gNoTComplex R i j).d s ((gNoTToBlocksEquiv R i j s).symm b))).2.2.2.2.1.1 r)).2) h k u from rfl]
  rw [hom2LeftFam_apply_eq]; dsimp only [kronPairVec]; rw [(hom2SplitDom0_toLM R _).2]
  exact congrArg (fun p : (Fin 1 → R) × (Fin 0 → R) ↦ p.1 0)
    (gNoTComplex_d_aVal R _ ⟨⟨⟨⟨.c k, rfl⟩, rfl⟩, by intro h; cases h⟩, by intro h; cases h⟩ _)

lemma gBlocks_d_cRO {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s)
    (h : PLift (s + 1 = 1 - 0 + 1)) (k : Fin 5) (u : Fin 3) :
    ((gBlocksComplex R i j).d s b).2.1.1.2 h k u =
      eEval R j (p1AVal (p1VarD (gBlocksToP1Var R i j s b)) (pA R (.cR k) rfl) (oTgtVec R i u)) := by
  dsimp only [eEval, oTgtVec]
  rw [show ((gBlocksComplex R i j).d s b).2.1.1.2 h k u =
      hom2LeftFam R (.poly 3) (s + 1) (1 - 0 + 1) rfl rfl (by dsimp [KronKind.deg]; omega)
        (fun r ↦ (hom2SplitDom0 R (r1Dim0_2 i) 3 (graphDim1 i 2) 1 0 (-1 + (s + 1 - 1))
          ((gNoTUnpackEquiv R i j (s + 1) ((gNoTComplex R i j).d s ((gNoTToBlocksEquiv R i j s).symm b))).2.2.2.2.1.2 r)).2) h k u from rfl]
  rw [hom2LeftFam_apply_eq]; dsimp only [kronPairVec]; rw [(hom2SplitDom0_toLM R _).2]
  exact congrArg (fun p : (Fin 1 → R) × (Fin 0 → R) ↦ p.1 0)
    (gNoTComplex_d_aVal R _ ⟨⟨⟨⟨.cR k, rfl⟩, rfl⟩, by intro h; cases h⟩, by intro h; cases h⟩ _)

lemma gBlocks_d_hO1 {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s)
    (h : PLift (s + 1 = 1 + 0 - (KronKind.pKind i).deg))
    (u : Fin (KronKind.pKind i).dimSrc) (v : Fin 3) :
    ((gBlocksComplex R i j).d s b).1.1.1.2.1 h u v =
      oTgtEval R j (p1AVal (p1VarD (gBlocksToP1Var R i j s b)) (pA R .h1 rfl) (pSrcVec R i u)) v := by
  dsimp only [oTgtEval, pSrcVec]
  change hom2ToMat R (.pKind i) (.poly 3) (d := 0 + (s + 1 - 1)) (s + 1) _ _ _ rfl rfl (by dsimp [KronKind.deg]; omega) _ h u v = _
  rw [hom2ToMat_apply_eq]; dsimp only [kronPairEval]; rw [(hom2SplitCod0_toLM _ _ _).2]; simp only [Fin.eta]
  exact congrArg (fun p ↦ (finSplitEquiv R (r1Dim0_2 j) 3 p.1).2 v)
    (gNoTComplex_d_aVal R _ ⟨⟨⟨⟨.h1, rfl⟩, rfl⟩, by intro h; cases h⟩, by intro h; cases h⟩ _)

lemma gBlocks_d_hO0 {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s)
    (h : PLift (s + 1 = 1 + 0 - (KronKind.pKind i).deg + 1))
    (u : Fin (KronKind.pKind i).dimTgt) (v : Fin 4) :
    ((gBlocksComplex R i j).d s b).1.1.1.2.2 h u v =
      oSrcEval R j (p1AVal (p1VarD (gBlocksToP1Var R i j s b)) (pA R .h0 rfl) (pTgtVec R i u)) v := by
  dsimp only [oSrcEval, pTgtVec]
  change hom2ToMat R (.pKind i) (.poly 3) (d := -1 + (s + 1 - 1)) (s + 1) _ _ _ rfl rfl (by dsimp [KronKind.deg]; omega) _ h u v = _
  rw [hom2ToMat_apply_eq]; dsimp only [kronPairEval]; rw [(hom2SplitCod0_toLM _ _ _).2]; simp only [Fin.eta]
  exact congrArg (fun p ↦ (finSplitEquiv R (r1Dim0_3 j) 4 p.1).2 v)
    (gNoTComplex_d_aVal R _ ⟨⟨⟨⟨.h0, rfl⟩, rfl⟩, by intro h; cases h⟩, by intro h; cases h⟩ _)

lemma gBlocks_d_rel1 {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s)
    (h : PLift (s + 1 = 2 - (KronKind.pKind i).deg))
    (k : Fin 3) (u : Fin (KronKind.pKind i).dimSrc) :
    ((gBlocksComplex R i j).d s b).1.1.1.1.1 h k u =
      eEval R j (p1AVal (p1VarD (gBlocksToP1Var R i j s b)) (pA R (.rel1 k) rfl) (pSrcVec R i u)) := by
  dsimp only [eEval, pSrcVec]
  rw [show ((gBlocksComplex R i j).d s b).1.1.1.1.1 h k u =
      hom2LeftFam R (.pKind i) (d := -1 + (s + 1 - 1)) (s + 1) (2 - (KronKind.pKind i).deg)
        (graphDim_p1 i).1 (graphDim_p1 i).2 (by dsimp [KronKind.deg]; omega)
        (gNoTUnpackEquiv R i j (s + 1) ((gNoTComplex R i j).d s ((gNoTToBlocksEquiv R i j s).symm b))).2.2.2.2.2.2.2.1.1 h k u from rfl]
  rw [hom2LeftFam_apply_eq]
  exact congrArg (fun p : (Fin 1 → R) × (Fin 0 → R) ↦ p.1 0)
    (gNoTComplex_d_aVal R _ ⟨⟨⟨⟨.rel1 k, rfl⟩, rfl⟩, by intro h; cases h⟩, by intro h; cases h⟩ _)

lemma gBlocks_d_rel1S {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s)
    (h : PLift (s + 1 = 2 - (KronKind.pKind i).deg + 1))
    (k : Fin 4) (u : Fin (KronKind.pKind i).dimTgt) :
    ((gBlocksComplex R i j).d s b).1.1.1.1.2 h k u =
      eEval R j (p1AVal (p1VarD (gBlocksToP1Var R i j s b)) (pA R (.rel1S k) rfl) (pTgtVec R i u)) := by
  dsimp only [eEval, pTgtVec]
  rw [show ((gBlocksComplex R i j).d s b).1.1.1.1.2 h k u =
      hom2LeftFam R (.pKind i) (d := -2 + (s + 1 - 1)) (s + 1) (2 - (KronKind.pKind i).deg + 1)
        (graphDim_p0 i).1 (graphDim_p0 i).2 (by dsimp [KronKind.deg]; omega)
        (gNoTUnpackEquiv R i j (s + 1) ((gNoTComplex R i j).d s ((gNoTToBlocksEquiv R i j s).symm b))).2.2.2.2.2.2.2.1.2 h k u from rfl]
  rw [hom2LeftFam_apply_eq]
  exact congrArg (fun p : (Fin 1 → R) × (Fin 0 → R) ↦ p.1 0)
    (gNoTComplex_d_aVal R _ ⟨⟨⟨⟨.rel1S k, rfl⟩, rfl⟩, by intro h; cases h⟩, by intro h; cases h⟩ _)

lemma gBlocks_d_aO {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s)
    (h : PLift (s + 1 = 1 - 0)) (k : Fin 3) (u : Fin 4) :
    ((gBlocksComplex R i j).d s b).1.2.1.2.1.1 h k u =
      eEval R j (p1AVal (p1VarD (gBlocksToP1Var R i j s b)) (pA R (.abv 0 k) rfl) (oSrcVec R i u)) ∧
    ((gBlocksComplex R i j).d s b).1.2.1.2.2.1 h k u =
      eEval R j (p1AVal (p1VarD (gBlocksToP1Var R i j s b)) (pA R (.abv 1 k) rfl) (oSrcVec R i u)) := by
  constructor
  · dsimp only [eEval, oSrcVec]
    rw [show ((gBlocksComplex R i j).d s b).1.2.1.2.1.1 h k u =
        hom2LeftFam R (.poly 3) (s + 1) (1 - 0) rfl rfl (by dsimp [KronKind.deg]; omega)
          (fun r ↦ (hom2SplitDom0 R (r1Dim0_3 i) 4 (graphDim1 i 3) 1 0 (0 + (s + 1 - 1))
            ((gNoTUnpackEquiv R i j (s + 1) ((gNoTComplex R i j).d s ((gNoTToBlocksEquiv R i j s).symm b))).2.2.1.1 r)).2) h k u from rfl]
    rw [hom2LeftFam_apply_eq]; dsimp only [kronPairVec]; rw [(hom2SplitDom0_toLM R _).2]
    exact congrArg (fun p : (Fin 1 → R) × (Fin 0 → R) ↦ p.1 0)
      (gNoTComplex_d_aVal R _ ⟨⟨⟨⟨.abv 0 k, rfl⟩, rfl⟩, by intro h; cases h⟩, by intro h; cases h⟩ _)
  · dsimp only [eEval, oSrcVec]
    rw [show ((gBlocksComplex R i j).d s b).1.2.1.2.2.1 h k u =
        hom2LeftFam R (.poly 3) (s + 1) (1 - 0) rfl rfl (by dsimp [KronKind.deg]; omega)
          (fun r ↦ (hom2SplitDom0 R (r1Dim0_3 i) 4 (graphDim1 i 3) 1 0 (0 + (s + 1 - 1))
            ((gNoTUnpackEquiv R i j (s + 1) ((gNoTComplex R i j).d s ((gNoTToBlocksEquiv R i j s).symm b))).2.2.2.1.1 r)).2) h k u from rfl]
    rw [hom2LeftFam_apply_eq]; dsimp only [kronPairVec]; rw [(hom2SplitDom0_toLM R _).2]
    exact congrArg (fun p : (Fin 1 → R) × (Fin 0 → R) ↦ p.1 0)
      (gNoTComplex_d_aVal R _ ⟨⟨⟨⟨.abv 1 k, rfl⟩, rfl⟩, by intro h; cases h⟩, by intro h; cases h⟩ _)

lemma gBlocks_d_aRO {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s)
    (h : PLift (s + 1 = 1 - 0 + 1)) (k : Fin 4) (u : Fin 3) :
    ((gBlocksComplex R i j).d s b).1.2.1.2.1.2 h k u =
      eEval R j (p1AVal (p1VarD (gBlocksToP1Var R i j s b)) (pA R (.abvR 0 k) rfl) (oTgtVec R i u)) ∧
    ((gBlocksComplex R i j).d s b).1.2.1.2.2.2 h k u =
      eEval R j (p1AVal (p1VarD (gBlocksToP1Var R i j s b)) (pA R (.abvR 1 k) rfl) (oTgtVec R i u)) := by
  constructor
  · dsimp only [eEval, oTgtVec]
    rw [show ((gBlocksComplex R i j).d s b).1.2.1.2.1.2 h k u =
        hom2LeftFam R (.poly 3) (s + 1) (1 - 0 + 1) rfl rfl (by dsimp [KronKind.deg]; omega)
          (fun r ↦ (hom2SplitDom0 R (r1Dim0_2 i) 3 (graphDim1 i 2) 1 0 (-1 + (s + 1 - 1))
            ((gNoTUnpackEquiv R i j (s + 1) ((gNoTComplex R i j).d s ((gNoTToBlocksEquiv R i j s).symm b))).2.2.1.2 r)).2) h k u from rfl]
    rw [hom2LeftFam_apply_eq]; dsimp only [kronPairVec]; rw [(hom2SplitDom0_toLM R _).2]
    exact congrArg (fun p : (Fin 1 → R) × (Fin 0 → R) ↦ p.1 0)
      (gNoTComplex_d_aVal R _ ⟨⟨⟨⟨.abvR 0 k, rfl⟩, rfl⟩, by intro h; cases h⟩, by intro h; cases h⟩ _)
  · dsimp only [eEval, oTgtVec]
    rw [show ((gBlocksComplex R i j).d s b).1.2.1.2.2.2 h k u =
        hom2LeftFam R (.poly 3) (s + 1) (1 - 0 + 1) rfl rfl (by dsimp [KronKind.deg]; omega)
          (fun r ↦ (hom2SplitDom0 R (r1Dim0_2 i) 3 (graphDim1 i 2) 1 0 (-1 + (s + 1 - 1))
            ((gNoTUnpackEquiv R i j (s + 1) ((gNoTComplex R i j).d s ((gNoTToBlocksEquiv R i j s).symm b))).2.2.2.1.2 r)).2) h k u from rfl]
    rw [hom2LeftFam_apply_eq]; dsimp only [kronPairVec]; rw [(hom2SplitDom0_toLM R _).2]
    exact congrArg (fun p : (Fin 1 → R) × (Fin 0 → R) ↦ p.1 0)
      (gNoTComplex_d_aVal R _ ⟨⟨⟨⟨.abvR 1 k, rfl⟩, rfl⟩, by intro h; cases h⟩, by intro h; cases h⟩ _)

lemma gBlocks_d_rel2O {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s)
    (h : PLift (s + 1 = 2 + 0 - 0)) (u : Fin 4) (v : Fin (j + 3)) :
    ((gBlocksComplex R i j).d s b).1.2.1.1.1 h u v =
      qTgtEval R j (p1AVal (p1VarD (gBlocksToP1Var R i j s b)) (pA R .rel2 rfl) (oSrcVec R i u)) v := by
  dsimp only [qTgtEval, oSrcVec]
  rw [show ((gBlocksComplex R i j).d s b).1.2.1.1.1 h u v =
      hom2ToMat R (.poly 3) (.poly (j + 3)) (d := -1 + (s + 1 - 1)) (s + 1) (2 + 0 - 0) rfl rfl rfl rfl
        (by dsimp [KronKind.deg]; omega)
        (hom2SplitDom0 R (r1Dim0_3 i) 4 (graphDim1 i 3) (j + 3) 0 (-1 + (s + 1 - 1))
          ((gNoTUnpackEquiv R i j (s + 1) ((gNoTComplex R i j).d s ((gNoTToBlocksEquiv R i j s).symm b))).2.2.2.2.2.2.2.2.1)).2 h u v from rfl]
  rw [hom2ToMat_apply_eq]; dsimp only [kronPairEval, kronPairVec]; rw [(hom2SplitDom0_toLM R _).2]; simp only [Fin.eta]
  exact congrArg (fun p ↦ p.1 v)
    (gNoTComplex_d_aVal R _ ⟨⟨⟨⟨.rel2, rfl⟩, rfl⟩, by intro h; cases h⟩, by intro h; cases h⟩ _)

lemma gBlocks_d_rel2SO {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s)
    (h : PLift (s + 1 = 2 + 0 - 0 + 1)) (u : Fin 3) (v : Fin (j + 4)) :
    ((gBlocksComplex R i j).d s b).1.2.1.1.2 h u v =
      qSrcEval R j (p1AVal (p1VarD (gBlocksToP1Var R i j s b)) (pA R .rel2S rfl) (oTgtVec R i u)) v := by
  dsimp only [qSrcEval, oTgtVec]
  rw [show ((gBlocksComplex R i j).d s b).1.2.1.1.2 h u v =
      hom2ToMat R (.poly 3) (.poly (j + 3)) (d := -2 + (s + 1 - 1)) (s + 1) (2 + 0 - 0 + 1) rfl rfl rfl rfl
        (by dsimp [KronKind.deg]; omega)
        (hom2SplitDom0 R (r1Dim0_2 i) 3 (graphDim1 i 2) (j + 4) 0 (-2 + (s + 1 - 1))
          ((gNoTUnpackEquiv R i j (s + 1) ((gNoTComplex R i j).d s ((gNoTToBlocksEquiv R i j s).symm b))).2.2.2.2.2.2.2.2.2)).2 h u v from rfl]
  rw [hom2ToMat_apply_eq]; dsimp only [kronPairEval, kronPairVec]; rw [(hom2SplitDom0_toLM R _).2]; simp only [Fin.eta]
  exact congrArg (fun p ↦ p.1 v)
    (gNoTComplex_d_aVal R _ ⟨⟨⟨⟨.rel2S, rfl⟩, rfl⟩, by intro h; cases h⟩, by intro h; cases h⟩ _)

lemma gBlocks_d_hP1 {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s)
    (h : PLift (s + 1 = 1 + (KronKind.pPrimeKind j).deg - (KronKind.pKind i).deg))
    (u : Fin (KronKind.pKind i).dimSrc) (v : Fin (KronKind.pPrimeKind j).dimTgt) :
    ((gBlocksComplex R i j).d s b).2.2.1.1.1 h u v =
      ppTgtEval R j (p1AVal (p1VarD (gBlocksToP1Var R i j s b)) (pA R .h1 rfl) (pSrcVec R i u)) v := by
  dsimp only [ppTgtEval, pSrcVec]
  change hom2ToMat R (.pKind i) (.pPrimeKind j) (d := 0 + (s + 1 - 1)) (s + 1) _ _ _ _ _ (by dsimp [KronKind.deg]; omega) _ h u v = _
  rw [hom2ToMat_apply_eq, (hom2SplitCod0_toLM _ _ _).1]
  exact congrArg (fun p ↦ kronPairEval R (.pPrimeKind j) (graphDim_r2 j).1 (graphDim_r2 j).2
      ((finSplitEquiv R (r1Dim0_2 j) 3 p.1).1, p.2) v)
    (gNoTComplex_d_aVal R _ ⟨⟨⟨⟨.h1, rfl⟩, rfl⟩, by intro h; cases h⟩, by intro h; cases h⟩ _)

lemma gBlocks_d_hP0 {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s)
    (h : PLift (s + 1 = 1 + (KronKind.pPrimeKind j).deg - (KronKind.pKind i).deg + 1))
    (u : Fin (KronKind.pKind i).dimTgt) (v : Fin (KronKind.pPrimeKind j).dimSrc) :
    ((gBlocksComplex R i j).d s b).2.2.1.1.2 h u v =
      ppSrcEval R j (p1AVal (p1VarD (gBlocksToP1Var R i j s b)) (pA R .h0 rfl) (pTgtVec R i u)) v := by
  dsimp only [ppSrcEval, pTgtVec]
  change hom2ToMat R (.pKind i) (.pPrimeKind j) (d := -1 + (s + 1 - 1)) (s + 1) _ _ _ _ _ (by dsimp [KronKind.deg]; omega) _ h u v = _
  rw [hom2ToMat_apply_eq, (hom2SplitCod0_toLM _ _ _).1]
  exact congrArg (fun p ↦ kronPairEval R (.pPrimeKind j) (graphDim_r3 j).1 (graphDim_r3 j).2
      ((finSplitEquiv R (r1Dim0_3 j) 4 p.1).1, p.2) v)
    (gNoTComplex_d_aVal R _ ⟨⟨⟨⟨.h0, rfl⟩, rfl⟩, by intro h; cases h⟩, by intro h; cases h⟩ _)

lemma gBlocks_d_pBlock_kron {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s)
    (h : PLift (s + 1 = (KronKind.pKind j).deg - (KronKind.pKind i).deg + 1))
    (u : Fin (KronKind.pKind i).dimTgt) (v : Fin (KronKind.pKind j).dimSrc) :
    (((gBlocksComplex R i j).d s b).2.2.1.2.2 h).1 u v =
      pSrcEval R j (p1AVal (p1VarD (gBlocksToP1Var R i j s b)) (pA R (.kron 0 true) rfl) (pTgtVec R i u)) v ∧
    (((gBlocksComplex R i j).d s b).2.2.1.2.2 h).2 u v =
      pSrcEval R j (p1AVal (p1VarD (gBlocksToP1Var R i j s b)) (pA R (.kron 0 false) rfl) (pTgtVec R i u)) v := by
  constructor
  · dsimp only [pSrcEval, pTgtVec]
    change hom2ToMat R (.pKind i) (.pKind j) (d := 0 + (s + 1 - 1)) (s + 1) _ _ _ _ _ (by dsimp [KronKind.deg]; omega) _ h u v = _
    rw [hom2ToMat_apply_eq]
    exact congrArg (fun p ↦ kronPairEval R (.pKind j) (graphDim_p1 j).1 (graphDim_p1 j).2 p v)
      (gNoTComplex_d_aVal R _ ⟨⟨⟨⟨.kron 0 true, rfl⟩, rfl⟩, by intro h; cases h⟩, by intro h; cases h⟩ _)
  · dsimp only [pSrcEval, pTgtVec]
    change hom2ToMat R (.pKind i) (.pKind j) (d := 0 + (s + 1 - 1)) (s + 1) _ _ _ _ _ (by dsimp [KronKind.deg]; omega) _ h u v = _
    rw [hom2ToMat_apply_eq]
    exact congrArg (fun p ↦ kronPairEval R (.pKind j) (graphDim_p1 j).1 (graphDim_p1 j).2 p v)
      (gNoTComplex_d_aVal R _ ⟨⟨⟨⟨.kron 0 false, rfl⟩, rfl⟩, by intro h; cases h⟩, by intro h; cases h⟩ _)

lemma gBlocks_d_aP {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s)
    (h : PLift (s + 1 = 1 - (KronKind.pPrimeKind i).deg))
    (k : Fin 3) (u : Fin (KronKind.pPrimeKind i).dimSrc) :
    ((gBlocksComplex R i j).d s b).2.2.2.1.2.1.1.1 h k u =
      eEval R j (p1AVal (p1VarD (gBlocksToP1Var R i j s b)) (pA R (.abv 0 k) rfl) (ppSrcVec R i u)) ∧
    ((gBlocksComplex R i j).d s b).2.2.2.1.2.1.2.1 h k u =
      eEval R j (p1AVal (p1VarD (gBlocksToP1Var R i j s b)) (pA R (.abv 1 k) rfl) (ppSrcVec R i u)) := by
  constructor
  · dsimp only [eEval, ppSrcVec]
    rw [show ((gBlocksComplex R i j).d s b).2.2.2.1.2.1.1.1 h k u =
        hom2LeftFam R (.pPrimeKind i) (s + 1) (1 - (KronKind.pPrimeKind i).deg)
          (graphDim_r3 i).1 (graphDim_r3 i).2 (by dsimp [KronKind.deg]; omega)
          (fun r ↦ (hom2SplitDom0 R (r1Dim0_3 i) 4 (graphDim1 i 3) 1 0 (0 + (s + 1 - 1))
            ((gNoTUnpackEquiv R i j (s + 1) ((gNoTComplex R i j).d s ((gNoTToBlocksEquiv R i j s).symm b))).2.2.1.1 r)).1) h k u from rfl]
    rw [hom2LeftFam_apply_eq, (hom2SplitDom0_toLM R _).1]
    exact congrArg (fun p : (Fin 1 → R) × (Fin 0 → R) ↦ p.1 0)
      (gNoTComplex_d_aVal R _ ⟨⟨⟨⟨.abv 0 k, rfl⟩, rfl⟩, by intro h; cases h⟩, by intro h; cases h⟩ _)
  · dsimp only [eEval, ppSrcVec]
    rw [show ((gBlocksComplex R i j).d s b).2.2.2.1.2.1.2.1 h k u =
        hom2LeftFam R (.pPrimeKind i) (s + 1) (1 - (KronKind.pPrimeKind i).deg)
          (graphDim_r3 i).1 (graphDim_r3 i).2 (by dsimp [KronKind.deg]; omega)
          (fun r ↦ (hom2SplitDom0 R (r1Dim0_3 i) 4 (graphDim1 i 3) 1 0 (0 + (s + 1 - 1))
            ((gNoTUnpackEquiv R i j (s + 1) ((gNoTComplex R i j).d s ((gNoTToBlocksEquiv R i j s).symm b))).2.2.2.1.1 r)).1) h k u from rfl]
    rw [hom2LeftFam_apply_eq, (hom2SplitDom0_toLM R _).1]
    exact congrArg (fun p : (Fin 1 → R) × (Fin 0 → R) ↦ p.1 0)
      (gNoTComplex_d_aVal R _ ⟨⟨⟨⟨.abv 1 k, rfl⟩, rfl⟩, by intro h; cases h⟩, by intro h; cases h⟩ _)

lemma gBlocks_d_aRP {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s)
    (h : PLift (s + 1 = 1 - (KronKind.pPrimeKind i).deg + 1))
    (k : Fin 4) (u : Fin (KronKind.pPrimeKind i).dimTgt) :
    ((gBlocksComplex R i j).d s b).2.2.2.1.2.1.1.2 h k u =
      eEval R j (p1AVal (p1VarD (gBlocksToP1Var R i j s b)) (pA R (.abvR 0 k) rfl) (ppTgtVec R i u)) ∧
    ((gBlocksComplex R i j).d s b).2.2.2.1.2.1.2.2 h k u =
      eEval R j (p1AVal (p1VarD (gBlocksToP1Var R i j s b)) (pA R (.abvR 1 k) rfl) (ppTgtVec R i u)) := by
  constructor
  · dsimp only [eEval, ppTgtVec]
    rw [show ((gBlocksComplex R i j).d s b).2.2.2.1.2.1.1.2 h k u =
        hom2LeftFam R (.pPrimeKind i) (s + 1) (1 - (KronKind.pPrimeKind i).deg + 1)
          (graphDim_r2 i).1 (graphDim_r2 i).2 (by dsimp [KronKind.deg]; omega)
          (fun r ↦ (hom2SplitDom0 R (r1Dim0_2 i) 3 (graphDim1 i 2) 1 0 (-1 + (s + 1 - 1))
            ((gNoTUnpackEquiv R i j (s + 1) ((gNoTComplex R i j).d s ((gNoTToBlocksEquiv R i j s).symm b))).2.2.1.2 r)).1) h k u from rfl]
    rw [hom2LeftFam_apply_eq, (hom2SplitDom0_toLM R _).1]
    exact congrArg (fun p : (Fin 1 → R) × (Fin 0 → R) ↦ p.1 0)
      (gNoTComplex_d_aVal R _ ⟨⟨⟨⟨.abvR 0 k, rfl⟩, rfl⟩, by intro h; cases h⟩, by intro h; cases h⟩ _)
  · dsimp only [eEval, ppTgtVec]
    rw [show ((gBlocksComplex R i j).d s b).2.2.2.1.2.1.2.2 h k u =
        hom2LeftFam R (.pPrimeKind i) (s + 1) (1 - (KronKind.pPrimeKind i).deg + 1)
          (graphDim_r2 i).1 (graphDim_r2 i).2 (by dsimp [KronKind.deg]; omega)
          (fun r ↦ (hom2SplitDom0 R (r1Dim0_2 i) 3 (graphDim1 i 2) 1 0 (-1 + (s + 1 - 1))
            ((gNoTUnpackEquiv R i j (s + 1) ((gNoTComplex R i j).d s ((gNoTToBlocksEquiv R i j s).symm b))).2.2.2.1.2 r)).1) h k u from rfl]
    rw [hom2LeftFam_apply_eq, (hom2SplitDom0_toLM R _).1]
    exact congrArg (fun p : (Fin 1 → R) × (Fin 0 → R) ↦ p.1 0)
      (gNoTComplex_d_aVal R _ ⟨⟨⟨⟨.abvR 1 k, rfl⟩, rfl⟩, by intro h; cases h⟩, by intro h; cases h⟩ _)

lemma gBlocks_d_rel2P {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s)
    (h : PLift (s + 1 = 2 + 0 - (KronKind.pPrimeKind i).deg))
    (u : Fin (KronKind.pPrimeKind i).dimSrc) (v : Fin (j + 3)) :
    ((gBlocksComplex R i j).d s b).2.2.2.1.1.1 h u v =
      qTgtEval R j (p1AVal (p1VarD (gBlocksToP1Var R i j s b)) (pA R .rel2 rfl) (ppSrcVec R i u)) v := by
  dsimp only [qTgtEval, ppSrcVec]
  change hom2ToMat R (.pPrimeKind i) (.poly (j + 3)) (d := -1 + (s + 1 - 1)) (s + 1) _ _ _ rfl rfl (by dsimp [KronKind.deg]; omega) _ h u v = _
  rw [hom2ToMat_apply_eq]; dsimp only [kronPairEval]; rw [(hom2SplitDom0_toLM _ _).1]; simp only [Fin.eta]
  exact congrArg (fun p ↦ p.1 v)
    (gNoTComplex_d_aVal R _ ⟨⟨⟨⟨.rel2, rfl⟩, rfl⟩, by intro h; cases h⟩, by intro h; cases h⟩ _)

lemma gBlocks_d_rel2SP {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s)
    (h : PLift (s + 1 = 2 + 0 - (KronKind.pPrimeKind i).deg + 1))
    (u : Fin (KronKind.pPrimeKind i).dimTgt) (v : Fin (j + 4)) :
    ((gBlocksComplex R i j).d s b).2.2.2.1.1.2 h u v =
      qSrcEval R j (p1AVal (p1VarD (gBlocksToP1Var R i j s b)) (pA R .rel2S rfl) (ppTgtVec R i u)) v := by
  dsimp only [qSrcEval, ppTgtVec]
  change hom2ToMat R (.pPrimeKind i) (.poly (j + 3)) (d := -2 + (s + 1 - 1)) (s + 1) _ _ _ rfl rfl (by dsimp [KronKind.deg]; omega) _ h u v = _
  rw [hom2ToMat_apply_eq]; dsimp only [kronPairEval]; rw [(hom2SplitDom0_toLM _ _).1]; simp only [Fin.eta]
  exact congrArg (fun p ↦ p.1 v)
    (gNoTComplex_d_aVal R _ ⟨⟨⟨⟨.rel2S, rfl⟩, rfl⟩, by intro h; cases h⟩, by intro h; cases h⟩ _)

lemma gBlocks_d_q {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s)
    (h : PLift (s + 1 = 1)) (k : Fin 3) (v : Fin (j + 3)) :
    ((gBlocksComplex R i j).d s b).2.2.2.2.1.1.1.1 h k v =
      qTgtEval R j (p1AVal (p1VarD (gBlocksToP1Var R i j s b)) (pA R (.q 0 k) rfl) (hVec R i)) v ∧
    ((gBlocksComplex R i j).d s b).2.2.2.2.1.1.2.1 h k v =
      qTgtEval R j (p1AVal (p1VarD (gBlocksToP1Var R i j s b)) (pA R (.q 1 k) rfl) (hVec R i)) v := by
  constructor
  · dsimp only [qTgtEval, hVec]
    rw [show ((gBlocksComplex R i j).d s b).2.2.2.2.1.1.1.1 h k v =
        hom2RightFam R (d := 0 + (s + 1 - 1)) (s + 1) 1 (by omega)
          (gNoTUnpackEquiv R i j (s + 1) ((gNoTComplex R i j).d s ((gNoTToBlocksEquiv R i j s).symm b))).2.2.2.2.2.1.1 h k v from rfl]
    rw [hom2RightFam_apply_eq]
    exact congrArg (fun p ↦ p.1 v)
      (gNoTComplex_d_aVal R _ ⟨⟨⟨⟨.q 0 k, rfl⟩, rfl⟩, by intro h; cases h⟩, by intro h; cases h⟩ _)
  · dsimp only [qTgtEval, hVec]
    rw [show ((gBlocksComplex R i j).d s b).2.2.2.2.1.1.2.1 h k v =
        hom2RightFam R (d := 0 + (s + 1 - 1)) (s + 1) 1 (by omega)
          (gNoTUnpackEquiv R i j (s + 1) ((gNoTComplex R i j).d s ((gNoTToBlocksEquiv R i j s).symm b))).2.2.2.2.2.2.1.1 h k v from rfl]
    rw [hom2RightFam_apply_eq]
    exact congrArg (fun p ↦ p.1 v)
      (gNoTComplex_d_aVal R _ ⟨⟨⟨⟨.q 1 k, rfl⟩, rfl⟩, by intro h; cases h⟩, by intro h; cases h⟩ _)

lemma gBlocks_d_qR {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s)
    (h : PLift (s + 1 = 1 + 1)) (k : Fin 2) (v : Fin (j + 4)) :
    ((gBlocksComplex R i j).d s b).2.2.2.2.1.1.1.2 h k v =
      qSrcEval R j (p1AVal (p1VarD (gBlocksToP1Var R i j s b)) (pA R (.qR 0 k) rfl) (hVec R i)) v ∧
    ((gBlocksComplex R i j).d s b).2.2.2.2.1.1.2.2 h k v =
      qSrcEval R j (p1AVal (p1VarD (gBlocksToP1Var R i j s b)) (pA R (.qR 1 k) rfl) (hVec R i)) v := by
  constructor
  · dsimp only [qSrcEval, hVec]
    rw [show ((gBlocksComplex R i j).d s b).2.2.2.2.1.1.1.2 h k v =
        hom2RightFam R (d := -1 + (s + 1 - 1)) (s + 1) (1 + 1) (by omega)
          (gNoTUnpackEquiv R i j (s + 1) ((gNoTComplex R i j).d s ((gNoTToBlocksEquiv R i j s).symm b))).2.2.2.2.2.1.2 h k v from rfl]
    rw [hom2RightFam_apply_eq]
    exact congrArg (fun p ↦ p.1 v)
      (gNoTComplex_d_aVal R _ ⟨⟨⟨⟨.qR 0 k, rfl⟩, rfl⟩, by intro h; cases h⟩, by intro h; cases h⟩ _)
  · dsimp only [qSrcEval, hVec]
    rw [show ((gBlocksComplex R i j).d s b).2.2.2.2.1.1.2.2 h k v =
        hom2RightFam R (d := -1 + (s + 1 - 1)) (s + 1) (1 + 1) (by omega)
          (gNoTUnpackEquiv R i j (s + 1) ((gNoTComplex R i j).d s ((gNoTToBlocksEquiv R i j s).symm b))).2.2.2.2.2.2.1.2 h k v from rfl]
    rw [hom2RightFam_apply_eq]
    exact congrArg (fun p ↦ p.1 v)
      (gNoTComplex_d_aVal R _ ⟨⟨⟨⟨.qR 1 k, rfl⟩, rfl⟩, by intro h; cases h⟩, by intro h; cases h⟩ _)

lemma gBlocks_d_qBlock_kron {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s)
    (h : PLift (s + 1 = 0 + 1)) (u : Fin (i + 3)) (v : Fin (j + 4)) :
    (((gBlocksComplex R i j).d s b).2.2.2.2.1.2.2 h).1 u v =
      qSrcEval R j (p1AVal (p1VarD (gBlocksToP1Var R i j s b)) (pA R (.kron 2 true) rfl) (qTgtVec R i u)) v ∧
    (((gBlocksComplex R i j).d s b).2.2.2.2.1.2.2 h).2 u v =
      qSrcEval R j (p1AVal (p1VarD (gBlocksToP1Var R i j s b)) (pA R (.kron 2 false) rfl) (qTgtVec R i u)) v := by
  constructor
  · dsimp only [qSrcEval, qTgtVec]
    change hom2ToMat R (.poly (i + 3)) (.poly (j + 3)) (d := 0 + (s + 1 - 1)) (s + 1) (0 + 1) rfl rfl rfl rfl (by dsimp [KronKind.deg]; omega) _ h u v = _
    rw [hom2ToMat_apply_eq]; dsimp only [kronPairEval, kronPairVec]; simp only [Fin.eta]
    exact congrArg (fun p ↦ p.1 v)
      (gNoTComplex_d_aVal R _ ⟨⟨⟨⟨.kron 2 true, rfl⟩, rfl⟩, by intro h; cases h⟩, by intro h; cases h⟩ _)
  · dsimp only [qSrcEval, qTgtVec]
    change hom2ToMat R (.poly (i + 3)) (.poly (j + 3)) (d := 0 + (s + 1 - 1)) (s + 1) (0 + 1) rfl rfl rfl rfl (by dsimp [KronKind.deg]; omega) _ h u v = _
    rw [hom2ToMat_apply_eq]; dsimp only [kronPairEval, kronPairVec]; simp only [Fin.eta]
    exact congrArg (fun p ↦ p.1 v)
      (gNoTComplex_d_aVal R _ ⟨⟨⟨⟨.kron 2 false, rfl⟩, rfl⟩, by intro h; cases h⟩, by intro h; cases h⟩ _)

/-! #### 4.5.4 Key vanishing helpers for `dot4 c t V`, `tele4 c t V`, and `labelEnd` on `GBlocksX` -/

lemma p1AVal_gBlocks_vz_zero {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s)
    (w : Fin 2) (k : Fin 4) (x : (graphRaw R i).Carrier) :
    p1AVal (gBlocksToP1Var R i j s b) (pA R (.vz w k) rfl) x = 0 :=
  p1AVal_gBlocks_nonlayer2_zero R b (.vz w k) rfl (by simp [labelLayer]) x

lemma p1AVal_gBlocks_vzR_zero {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s)
    (w : Fin 2) (k : Fin 3) (x : (graphRaw R i).Carrier) :
    p1AVal (gBlocksToP1Var R i j s b) (pA R (.vzR w k) rfl) x = 0 :=
  p1AVal_gBlocks_nonlayer2_zero R b (.vzR w k) rfl (by simp [labelLayer]) x

lemma labelEnd_vz_eq_zero (n : ℕ) (w : Fin 2) (k : Fin 4) (x : (graphRaw R n).Carrier) :
    (graphRaw R n).labelEnd (.vz w k) x = 0 := by
  funext v; by_cases hv : v = (P1Label.vz w k).src
  · subst hv; rw [(graphRaw R n).labelEnd_apply_self]; simp [P1Label.deg, graphRaw, graphAct00, graphAct11]
  · rw [(graphRaw R n).labelEnd_apply_ne hv]; rfl

lemma labelEnd_vzR_eq_zero (n : ℕ) (w : Fin 2) (k : Fin 3) (x : (graphRaw R n).Carrier) :
    (graphRaw R n).labelEnd (.vzR w k) x = 0 := by
  funext v; by_cases hv : v = (P1Label.vzR w k).src
  · subst hv; rw [(graphRaw R n).labelEnd_apply_self]
    simp only [P1Label.deg, show (-1 : ℤ) ≠ 0 by decide, ↓reduceDIte, graphRaw, graphAct10]
    exact Prod.ext rfl (Subsingleton.elim _ _)
  · rw [(graphRaw R n).labelEnd_apply_ne hv]; rfl

lemma p1AVal_gBlocks_dot4_cV_zero {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s) (x : (graphRaw R i).Carrier) :
    p1AVal (gBlocksToP1Var R i j s b) (dot4 R (ac R) (at_ R) (aV R)) x = 0 := by
  have hterm : ∀ k : Fin 4,
      p1AVal (gBlocksToP1Var R i j s b) (ac R k * at_ R * aV R k) x = 0 := fun k ↦ by
    rw [p1AVal_mul_path, P1ZeroDiffRaw.action_pA]
    change p1AVal (gBlocksToP1Var R i j s b) (pA R (.vz 0 k) rfl) _ +
      (graphRaw R j).labelEnd (.vz 0 k) _ = 0
    rw [p1AVal_gBlocks_vz_zero, labelEnd_vz_eq_zero, add_zero]
  dsimp only [dot4]
  simp only [p1AVal_add_path, hterm, add_zero]

lemma p1AVal_gBlocks_tele4_cV_zero {i j : ℕ} {s : ℤ} (b : GBlocksX R i j s) (x : (graphRaw R i).Carrier) :
    p1AVal (gBlocksToP1Var R i j s b) (tele4 R (ac R) (acR R) (at_ R) (aV R) (aVR R)) x = 0 := by
  have hV : ∀ (p q : pathAlgebra R (P1V false)) (k : Fin 4),
      p1AVal (gBlocksToP1Var R i j s b) (p * aV R k * q) x = 0 := fun p q k ↦ by
    have hp : p1AVal (gBlocksToP1Var R i j s b) (p * aV R k) x = 0 := by
      rw [p1AVal_mul_path, P1ZeroDiffRaw.action_pA]
      change p1AVal (gBlocksToP1Var R i j s b) (pA R (.vz 0 k) rfl) _ +
        (graphRaw R j).labelEnd (.vz 0 k) _ = 0
      rw [p1AVal_gBlocks_vz_zero, labelEnd_vz_eq_zero, add_zero]
    have hact : ((graphRaw R i).action false (p * aV R k)).unop x = 0 := by
      rw [map_mul, MulOpposite.unop_mul, Module.End.mul_apply, P1ZeroDiffRaw.action_pA]
      exact labelEnd_vz_eq_zero R i 0 k _
    rw [p1AVal_mul_path, hact, map_zero, hp, map_zero, add_zero]
  have hVR : ∀ (p : pathAlgebra R (P1V false)) (k : Fin 3),
      p1AVal (gBlocksToP1Var R i j s b) (p * aVR R k) x = 0 := fun p k ↦ by
    rw [p1AVal_mul_path, P1ZeroDiffRaw.action_pA]
    change p1AVal (gBlocksToP1Var R i j s b) (pA R (.vzR 0 k) rfl) _ +
      (graphRaw R j).labelEnd (.vzR 0 k) _ = 0
    rw [p1AVal_gBlocks_vzR_zero, labelEnd_vzR_eq_zero, add_zero]
  dsimp only [tele4]
  simp only [p1AVal_sub_path, p1AVal_add_path, hV, hVR, sub_self, add_zero]

/-- Orthogonality of `P'_n` and `𝒪(2)` basis vectors under evaluation. -/
lemma ppTgtEval_oTgtVec (n : ℕ) (u : Fin 3) (v : Fin (KronKind.pPrimeKind n).dimTgt) :
    ppTgtEval R n (oTgtVec R n u) v = 0 := by
  dsimp only [ppTgtEval, oTgtVec, rightSumPair]
  rw [singleV_apply_self, (finSplitEquiv R (r1Dim0_2 n) 3).apply_symm_apply]
  exact kronPairEval_zero R (.pPrimeKind n) (graphDim_r2 n).1 (graphDim_r2 n).2 v

lemma ppSrcEval_oSrcVec (n : ℕ) (u : Fin 4) (v : Fin (KronKind.pPrimeKind n).dimSrc) :
    ppSrcEval R n (oSrcVec R n u) v = 0 := by
  dsimp only [ppSrcEval, oSrcVec, rightSumPair]
  rw [singleV_apply_self, (finSplitEquiv R (r1Dim0_3 n) 4).apply_symm_apply]
  exact kronPairEval_zero R (.pPrimeKind n) (graphDim_r3 n).1 (graphDim_r3 n).2 v

lemma oSrcEval_ppSrcVec (n : ℕ) (u : Fin (KronKind.pPrimeKind n).dimSrc) (v : Fin 4) :
    oSrcEval R n (ppSrcVec R n u) v = 0 := by
  dsimp only [oSrcEval, ppSrcVec, leftSumPair]
  rw [singleV_apply_self, (finSplitEquiv R (r1Dim0_3 n) 4).apply_symm_apply]; rfl

/-- Helper: `labelEnd (abv 0/1 k)`, `labelEnd (abvR 0/1 k)`, `labelEnd .rel2` vanish on `oSrcVec`/`oTgtVec`. -/
lemma labelEnd_abv_oSrc_eq_zero (n : ℕ) (w : Fin 2) (k : Fin 3) (u : Fin 4) :
    (graphRaw R n).labelEnd (.abv w.castSucc k) (oSrcVec R n u) = 0 := by
  funext v; by_cases hv : v = 4
  · subst hv
    have he : eEval R n ((graphRaw R n).labelEnd (.abv w.castSucc k) (oSrcVec R n u)) = 0 := by
      fin_cases w
      · change eEval R n ((graphRaw R n).labelEnd (.abv 0 k) (oSrcVec R n u)) = 0
        rw [eEval_labelEnd_abv0]
        rcases n with _ | _ | _ | m <;> simp [ppSrcEval_oSrcVec]
      · change eEval R n ((graphRaw R n).labelEnd (.abv 1 k) (oSrcVec R n u)) = 0
        rw [eEval_labelEnd_abv1]
        rcases n with _ | _ | _ | m <;> simp [ppSrcEval_oSrcVec]
    refine Prod.ext (funext fun r ↦ by fin_cases r; exact he) (funext fun r ↦ r.elim0)
  · rw [(graphRaw R n).labelEnd_apply_ne hv]; rfl

lemma labelEnd_abvR_oTgt_eq_zero (n : ℕ) (w : Fin 2) (k : Fin 4) (u : Fin 3) :
    (graphRaw R n).labelEnd (.abvR w.castSucc k) (oTgtVec R n u) = 0 := by
  funext v; by_cases hv : v = 4
  · subst hv
    have he : eEval R n ((graphRaw R n).labelEnd (.abvR w.castSucc k) (oTgtVec R n u)) = 0 := by
      fin_cases w
      · change eEval R n ((graphRaw R n).labelEnd (.abvR 0 k) (oTgtVec R n u)) = 0
        rw [eEval_labelEnd_abvR0]
        rcases n with _ | _ | _ | m <;> simp [ppTgtEval_oTgtVec]
      · change eEval R n ((graphRaw R n).labelEnd (.abvR 1 k) (oTgtVec R n u)) = 0
        rw [eEval_labelEnd_abvR1]
        rcases n with _ | _ | _ | m <;> simp [ppTgtEval_oTgtVec]
    refine Prod.ext (funext fun r ↦ by fin_cases r; exact he) (funext fun r ↦ r.elim0)
  · rw [(graphRaw R n).labelEnd_apply_ne hv]; rfl

lemma labelEnd_rel2_oSrc_eq_zero (n : ℕ) (u : Fin 4) :
    (graphRaw R n).labelEnd .rel2 (oSrcVec R n u) = 0 := by
  funext v; by_cases hv : v = 6
  · subst hv
    refine Prod.ext (funext fun q ↦ ?_) (funext fun r ↦ r.elim0)
    change qTgtEval R n ((graphRaw R n).labelEnd .rel2 (oSrcVec R n u)) q = 0
    rw [qTgtEval_labelEnd_rel2]
    rcases n with _ | _ | _ | m <;> simp [ppSrcEval_oSrcVec]
  · rw [(graphRaw R n).labelEnd_apply_ne hv]; rfl

lemma labelEnd_c_ppSrc_eq_zero (n : ℕ) (k : Fin 4) (u : Fin (KronKind.pPrimeKind n).dimSrc) :
    (graphRaw R n).labelEnd (.c k) (ppSrcVec R n u) = 0 := by
  funext v; by_cases hv : v = 4
  · subst hv
    refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0)
    fin_cases r
    change eEval R n ((graphRaw R n).labelEnd (.c k) (ppSrcVec R n u)) = 0
    rw [eEval_labelEnd_c, oSrcEval_ppSrcVec]
  · rw [(graphRaw R n).labelEnd_apply_ne hv]; rfl

end BlocksDiff

end LayerGParts

end IntegralARC.ProjectiveLine
