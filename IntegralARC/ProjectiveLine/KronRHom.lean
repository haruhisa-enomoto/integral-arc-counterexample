/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.SymBlocks

/-!
# Universal Kronecker `RHom`, bilinear, and symmetric-power SDRs (`KronRHom`)

Provides the complete library of Kronecker-module strong deformation retracts needed for
Layer 2 (`GraphHomG.lean`):

1. `diagSurjOpInjSDR`: split-injective SDR for `diagSurjOp R V a b` when `b ≤ a`
   (dual to `diagSurjSDR` in `KronBlocks.lean`), retracting onto `Fin (a - b) → V` in degree `q + 1`.
2. `antiDiagSurjSDR`: split-surjective SDR for `antiDiagSurjOp R V a n`
   (`(A f) r j = f r.succ j.castSucc - f r.castSucc j.succ`), retracting onto
   `Fin (a + n + 1) → V` in degree `q`.
3. `KronKind`: uniform parameterization of Kronecker summands `poly a` (`Fin a → Fin (a + 1)` in deg 0)
   and `dual m` (`Fin (m + 1) → Fin m` in deg 1), covering `P_n`, `P_n'`, `𝒪(2)`, and `Q_n`.
4. `kronBilinSDR`: universal SDR for `f ↦ x₂ ∘ f ∘ y₁ - y₂ ∘ f ∘ x₁` (`h_O, h_P, rel2_O, rel2_P`).
5. `kronRHomSDR`: universal SDR for `RHom_{K₂}(K₁, K₂)` (`P, R_{PP}, R_{OO}, R_{PO}, R_{OP}, Q`).
6. `rightSymPolySDR`: right-symmetric Kronecker SDR for `(q0, q0R)` and `(q1, q1R)`.
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open scoped BigOperators

private lemma dif_tK {α : Sort*} {p : Prop} [Decidable p] (h : p) {a : p → α} {b : ¬ p → α} :
    (if hp : p then a hp else b hp) = a h := by split_ifs; rfl

private lemma dif_fK {α : Sort*} {p : Prop} [Decidable p] (h : ¬ p) {a : p → α} {b : ¬ p → α} :
    (if hp : p then a hp else b hp) = b h := by split_ifs; rfl

private lemma sum_fin_telescopeK {M : Type} [AddCommGroup M] :
    ∀ (n : ℕ) (f : Fin (n + 1) → M),
      ∑ t : Fin n, (f t.succ - f t.castSucc) = f (Fin.last n) - f 0
  | 0, f => by simp
  | n + 1, f => by
    rw [Fin.sum_univ_succ]
    have htail : (∑ i : Fin n, (f i.succ.succ - f i.succ.castSucc)) =
        ∑ i : Fin n, (f i.succ.succ - f i.castSucc.succ) :=
      Finset.sum_congr rfl fun _ _ ↦ rfl
    rw [htail, sum_fin_telescopeK n (fun k ↦ f k.succ)]
    simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero, Fin.succ_last]
    abel

/-! ## Section 1: `diagSurjOpInjSDR` (`diagSurjOp` when `b ≤ a`) -/

section DiagSurjInj

variable (R : Type) [CommRing R] (V : Type) [AddCommGroup V] [Module R V]

/-- Cokernel projection `π : (Fin a → Fin (b + 1) → V) →ₗ[R] (Fin (a - b) → V)` for `diagSurjOp`
when `b ≤ a`, summing along each full diagonal `r - j = c`. -/
def diagSurjInjProj (a b : ℕ) :
    (Fin a → Fin (b + 1) → V) →ₗ[R] (Fin (a - b) → V) where
  toFun w c := ∑ t : Fin (b + 1), w ⟨c.1 + t.1, by omega⟩ t
  map_add' u v := funext fun c ↦ by simp [Finset.sum_add_distrib]
  map_smul' s w := funext fun c ↦ by simp [Finset.smul_sum]

/-- Cokernel section `ι : (Fin (a - b) → V) →ₗ[R] (Fin a → Fin (b + 1) → V)` placing `p (r - b)`
in the last column `j = b` for `r ≥ b`. -/
def diagSurjInjSec (a b : ℕ) :
    (Fin (a - b) → V) →ₗ[R] (Fin a → Fin (b + 1) → V) where
  toFun p r j := if h : j.1 = b ∧ b ≤ r.1 then p ⟨r.1 - b, by omega⟩ else 0
  map_add' u v := funext fun r ↦ funext fun j ↦ by
    simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' s p := funext fun r ↦ funext fun j ↦ by
    simp only [RingHom.id_apply, Pi.smul_apply]; split_ifs <;> simp

/-- Explicit left inverse `ret` to `diagSurjOp R V a b` when `b ≤ a`. -/
def diagSurjInjRet (a b : ℕ) (hba : b ≤ a) :
    (Fin a → Fin (b + 1) → V) →ₗ[R] (Fin (a + 1) → Fin b → V) where
  toFun w r j :=
    if h : r.1 ≤ j.1 then
      ∑ t : Fin (b - j.1), w ⟨r.1 + t.1, by omega⟩ ⟨j.1 + 1 + t.1, by omega⟩
    else
      -(∑ t : Fin (j.1 + 1), w ⟨r.1 - 1 - t.1, by omega⟩ ⟨j.1 - t.1, by omega⟩)
  map_add' u v := funext fun r ↦ funext fun j ↦ by
    by_cases h : r.1 ≤ j.1
    · simp only [h, ↓reduceDIte, Pi.add_apply, Finset.sum_add_distrib]
    · simp only [h, ↓reduceDIte, Pi.add_apply, Finset.sum_add_distrib]; abel
  map_smul' s w := funext fun r ↦ funext fun j ↦ by
    simp only [RingHom.id_apply, Pi.smul_apply]
    by_cases h : r.1 ≤ j.1
    · simp only [h, ↓reduceDIte, Finset.smul_sum]
    · simp only [h, ↓reduceDIte, Finset.smul_sum, smul_neg]

lemma diagSurjInjProj_comp_op (a b : ℕ) (v : Fin (a + 1) → Fin b → V) :
    diagSurjInjProj R V a b (diagSurjOp R V a b v) = 0 := by
  funext c
  change (∑ t : Fin (b + 1),
    ((if h : 0 < t.1 then v ⟨c.1 + t.1, by omega⟩ ⟨t.1 - 1, by omega⟩ else 0) -
     (if h : t.1 < b then v ⟨c.1 + t.1 + 1, by omega⟩ ⟨t.1, h⟩ else 0))) = 0
  let g : Fin (b + 2) → V := fun k ↦
    if h : 0 < k.1 ∧ k.1 ≤ b then v ⟨c.1 + k.1, by omega⟩ ⟨k.1 - 1, by omega⟩ else 0
  have hterm : ∀ t : Fin (b + 1),
      ((if h : 0 < t.1 then v ⟨c.1 + t.1, by omega⟩ ⟨t.1 - 1, by omega⟩ else 0) -
       (if h : t.1 < b then v ⟨c.1 + t.1 + 1, by omega⟩ ⟨t.1, h⟩ else 0)) =
      -(g t.succ - g t.castSucc) := fun t ↦ by
    dsimp only [g]
    have h1 : (0 < t.1) ↔ (0 < t.castSucc.1 ∧ t.castSucc.1 ≤ b) := by
      simp only [Fin.val_castSucc]; constructor <;> intro h <;> omega
    have h2 : (t.1 < b) ↔ (0 < t.succ.1 ∧ t.succ.1 ≤ b) := by
      simp only [Fin.val_succ]; constructor <;> intro h <;> omega
    by_cases ht1 : 0 < t.1 <;> by_cases ht2 : t.1 < b
    · have h1' := h1.mp ht1; have h2' := h2.mp ht2
      rw [dif_tK ht1, dif_tK ht2, dif_tK h1', dif_tK h2']
      have hidx1 : (⟨c.1 + t.castSucc.1, by omega⟩ : Fin (a + 1)) = ⟨c.1 + t.1, by omega⟩ := rfl
      have hidx2 : (⟨t.castSucc.1 - 1, by omega⟩ : Fin b) = ⟨t.1 - 1, by omega⟩ := rfl
      have hidx3 : (⟨c.1 + t.succ.1, by omega⟩ : Fin (a + 1)) = ⟨c.1 + t.1 + 1, by omega⟩ :=
        Fin.ext (by simp; omega)
      have hidx4 : (⟨t.succ.1 - 1, by omega⟩ : Fin b) = ⟨t.1, ht2⟩ := Fin.ext (by simp)
      rw [hidx1, hidx2, hidx3, hidx4]; abel
    · have h1' := h1.mp ht1; have h2' : ¬ (0 < t.succ.1 ∧ t.succ.1 ≤ b) := mt h2.mpr ht2
      rw [dif_tK ht1, dif_fK ht2, dif_tK h1', dif_fK h2']; abel
    · have h1' : ¬ (0 < t.castSucc.1 ∧ t.castSucc.1 ≤ b) := mt h1.mpr ht1; have h2' := h2.mp ht2
      rw [dif_fK ht1, dif_tK ht2, dif_fK h1', dif_tK h2']
      have hidx3 : (⟨c.1 + t.succ.1, by omega⟩ : Fin (a + 1)) = ⟨c.1 + t.1 + 1, by omega⟩ :=
        Fin.ext (by simp; omega)
      have hidx4 : (⟨t.succ.1 - 1, by omega⟩ : Fin b) = ⟨t.1, ht2⟩ := Fin.ext (by simp)
      rw [hidx3, hidx4]; abel
    · have h1' : ¬ (0 < t.castSucc.1 ∧ t.castSucc.1 ≤ b) := mt h1.mpr ht1
      have h2' : ¬ (0 < t.succ.1 ∧ t.succ.1 ≤ b) := mt h2.mpr ht2
      rw [dif_fK ht1, dif_fK ht2, dif_fK h1', dif_fK h2']; abel
  simp_rw [hterm, Finset.sum_neg_distrib, sum_fin_telescopeK]
  have hlast : g (Fin.last (b + 1)) = 0 := by dsimp [g]; simp
  have hzero : g 0 = 0 := by dsimp [g]
  rw [hlast, hzero, sub_self, neg_zero]

lemma diagSurjInjProj_comp_sec (a b : ℕ) (p : Fin (a - b) → V) :
    diagSurjInjProj R V a b (diagSurjInjSec R V a b p) = p := by
  funext c
  change (∑ t : Fin (b + 1), if h : t.1 = b ∧ b ≤ c.1 + t.1 then p ⟨c.1 + t.1 - b, by omega⟩ else 0) = p c
  rw [Finset.sum_eq_single (Fin.last b)]
  · have h : (Fin.last b).1 = b ∧ b ≤ c.1 + (Fin.last b).1 := ⟨rfl, by simp⟩
    rw [dif_tK h]
    exact congrArg p (Fin.ext (by simp))
  · intro t _ hne
    have h : ¬ (t.1 = b ∧ b ≤ c.1 + t.1) := fun hc ↦ hne (Fin.ext hc.1)
    simp only [h, ↓reduceDIte]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma diagSurjInjRet_comp_op (a b : ℕ) (hba : b ≤ a) (v : Fin (a + 1) → Fin b → V) :
    diagSurjInjRet R V a b hba (diagSurjOp R V a b v) = v := by
  funext r j
  change (if h : r.1 ≤ j.1 then
      ∑ t : Fin (b - j.1), diagSurjOp R V a b v ⟨r.1 + t.1, by omega⟩ ⟨j.1 + 1 + t.1, by omega⟩
    else
      -(∑ t : Fin (j.1 + 1), diagSurjOp R V a b v ⟨r.1 - 1 - t.1, by omega⟩ ⟨j.1 - t.1, by omega⟩)) = v r j
  by_cases h : r.1 ≤ j.1
  · rw [dif_tK h]
    let g : Fin (b - j.1 + 1) → V := fun k ↦
      if hk : j.1 + k.1 < b then v ⟨r.1 + k.1, by omega⟩ ⟨j.1 + k.1, hk⟩ else 0
    have hterm : ∀ t : Fin (b - j.1),
        diagSurjOp R V a b v ⟨r.1 + t.1, by omega⟩ ⟨j.1 + 1 + t.1, by omega⟩ =
        -(g t.succ - g t.castSucc) := fun t ↦ by
      dsimp only [diagSurjOp, LinearMap.coe_mk, AddHom.coe_mk, g]
      have hpos : 0 < j.1 + 1 + t.1 := by omega
      have h1 : j.1 + t.castSucc.1 < b := by simp only [Fin.val_castSucc]; omega
      have h2iff : j.1 + 1 + t.1 < b ↔ j.1 + t.succ.1 < b := by simp only [Fin.val_succ]; omega
      rw [dif_tK hpos, dif_tK h1]
      have hr1 : (⟨r.1 + t.1, by omega⟩ : Fin a).castSucc = ⟨r.1 + t.castSucc.1, by omega⟩ := rfl
      have hj1 : (⟨j.1 + 1 + t.1 - 1, by omega⟩ : Fin b) = ⟨j.1 + t.castSucc.1, h1⟩ :=
        Fin.ext (by simp)
      by_cases h2 : j.1 + 1 + t.1 < b
      · have h2' := h2iff.mp h2
        rw [dif_tK h2, dif_tK h2']
        have hr2 : (⟨r.1 + t.1, by omega⟩ : Fin a).succ = ⟨r.1 + t.succ.1, by omega⟩ := Fin.ext (by simp; omega)
        have hj2 : (⟨j.1 + 1 + t.1, h2⟩ : Fin b) = ⟨j.1 + t.succ.1, h2'⟩ := Fin.ext (by simp; omega)
        rw [hr1, hj1, hr2, hj2]; abel
      · have h2' : ¬ (j.1 + t.succ.1 < b) := mt h2iff.mpr h2
        rw [dif_fK h2, dif_fK h2', hr1, hj1]; abel
    simp_rw [hterm, Finset.sum_neg_distrib, sum_fin_telescopeK]
    have hlast : g (Fin.last (b - j.1)) = 0 := by
      dsimp [g]; simp
    have hzero : g 0 = v r j := by
      dsimp [g]; simp [j.2]
    rw [hlast, hzero]; abel
  · rw [dif_fK h]
    let g : Fin (j.1 + 2) → V := fun k ↦
      if hk : k.1 ≤ j.1 then v ⟨r.1 - k.1, by omega⟩ ⟨j.1 - k.1, by omega⟩ else 0
    have hterm : ∀ t : Fin (j.1 + 1),
        diagSurjOp R V a b v ⟨r.1 - 1 - t.1, by omega⟩ ⟨j.1 - t.1, by omega⟩ =
        g t.succ - g t.castSucc := fun t ↦ by
      dsimp only [diagSurjOp, LinearMap.coe_mk, AddHom.coe_mk, g]
      have hlt : j.1 - t.1 < b := by omega
      have h1 : t.castSucc.1 ≤ j.1 := by simp only [Fin.val_castSucc]; omega
      have h2iff : 0 < j.1 - t.1 ↔ t.succ.1 ≤ j.1 := by simp only [Fin.val_succ]; omega
      rw [dif_tK hlt, dif_tK h1]
      have hr1 : (⟨r.1 - 1 - t.1, by omega⟩ : Fin a).succ = ⟨r.1 - t.castSucc.1, by omega⟩ :=
        Fin.ext (by simp; omega)
      have hj1 : (⟨j.1 - t.1, hlt⟩ : Fin b) = ⟨j.1 - t.castSucc.1, by omega⟩ := rfl
      by_cases h2 : 0 < j.1 - t.1
      · have h2' := h2iff.mp h2
        rw [dif_tK h2, dif_tK h2']
        have hr2 : (⟨r.1 - 1 - t.1, by omega⟩ : Fin a).castSucc = ⟨r.1 - t.succ.1, by omega⟩ := Fin.ext (by simp; omega)
        have hj2 : (⟨j.1 - t.1 - 1, by omega⟩ : Fin b) = ⟨j.1 - t.succ.1, by omega⟩ := Fin.ext (by simp; omega)
        rw [hr1, hj1, hr2, hj2]
      · have h2' : ¬ (t.succ.1 ≤ j.1) := mt h2iff.mpr h2
        rw [dif_fK h2, dif_fK h2', hr1, hj1]
    simp_rw [hterm, sum_fin_telescopeK]
    have hlast : g (Fin.last (j.1 + 1)) = 0 := by dsimp [g]; simp
    have hzero : g 0 = v r j := by dsimp [g]
    rw [hlast, hzero]; abel

lemma diagSurjInj_decomp (a b : ℕ) (hba : b ≤ a) (w : Fin a → Fin (b + 1) → V) :
    diagSurjInjSec R V a b (diagSurjInjProj R V a b w) +
      diagSurjOp R V a b (diagSurjInjRet R V a b hba w) = w := by
  funext r j
  change (if h : j.1 = b ∧ b ≤ r.1 then ∑ t : Fin (b + 1), w ⟨r.1 - b + t.1, by omega⟩ t else 0) +
    ((if h1 : 0 < j.1 then diagSurjInjRet R V a b hba w r.castSucc ⟨j.1 - 1, by omega⟩ else 0) -
     (if h2 : j.1 < b then diagSurjInjRet R V a b hba w r.succ ⟨j.1, h2⟩ else 0)) = w r j
  by_cases hjb : j.1 < b
  · have hne : ¬ (j.1 = b ∧ b ≤ r.1) := by omega
    rw [dif_fK hne, zero_add, dif_tK hjb]
    by_cases hj0 : 0 < j.1
    · rw [dif_tK hj0]
      dsimp only [diagSurjInjRet, LinearMap.coe_mk, AddHom.coe_mk, Fin.val_castSucc, Fin.val_succ]
      by_cases hrj : r.1 + 1 ≤ j.1
      · have hr1 : r.1 ≤ j.1 - 1 := by omega
        rw [dif_tK hr1, dif_tK hrj]
        have hlen : b - (j.1 - 1) = (b - j.1) + 1 := by omega
        let f : Fin ((b - j.1) + 1) → V := fun t ↦ w ⟨r.1 + t.1, by omega⟩ ⟨j.1 + t.1, by omega⟩
        have hs1 : (∑ t : Fin (b - (j.1 - 1)), w ⟨r.1 + t.1, by omega⟩ ⟨j.1 - 1 + 1 + t.1, by omega⟩) =
            ∑ t : Fin ((b - j.1) + 1), f t :=
          Fintype.sum_equiv (finCongr hlen) _ _ fun t ↦ by
            dsimp [f]; congr 1 <;> exact Fin.ext (by simp; omega)
        have hs2 : (∑ t : Fin (b - j.1), w ⟨r.1 + 1 + t.1, by omega⟩ ⟨j.1 + 1 + t.1, by omega⟩) =
            ∑ t : Fin (b - j.1), f t.succ :=
          Finset.sum_congr rfl fun t _ ↦ by
            dsimp [f]; congr 1 <;> exact Fin.ext (by simp; omega)
        rw [hs1, hs2, Fin.sum_univ_succ]
        have hf0 : f 0 = w r j := by dsimp [f]
        rw [hf0]; abel
      · have hr1 : ¬ (r.1 ≤ j.1 - 1) := by omega
        rw [dif_fK hr1, dif_fK hrj]
        have hlen : j.1 - 1 + 1 = j.1 := by omega
        let f : Fin (j.1 + 1) → V := fun t ↦ w ⟨r.1 - t.1, by omega⟩ ⟨j.1 - t.1, by omega⟩
        have hs1 : (∑ t : Fin (j.1 - 1 + 1), w ⟨r.1 - 1 - t.1, by omega⟩ ⟨j.1 - 1 - t.1, by omega⟩) =
            ∑ t : Fin j.1, f t.succ :=
          Fintype.sum_equiv (finCongr hlen) _ _ fun t ↦ by
            dsimp [f]; congr 1 <;> exact Fin.ext (by simp; omega)
        have hs2 : (∑ t : Fin (j.1 + 1), w ⟨r.1 + 1 - 1 - t.1, by omega⟩ ⟨j.1 - t.1, by omega⟩) =
            ∑ t : Fin (j.1 + 1), f t :=
          Finset.sum_congr rfl fun t _ ↦ by
            dsimp [f]
        rw [hs1, hs2, Fin.sum_univ_succ]
        have hf0 : f 0 = w r j := by dsimp [f]
        rw [hf0]; abel
    · rw [dif_fK hj0, zero_sub]
      dsimp only [diagSurjInjRet, LinearMap.coe_mk, AddHom.coe_mk, Fin.val_succ]
      have hnr : ¬ (r.1 + 1 ≤ j.1) := by omega
      rw [dif_fK hnr, neg_neg]
      have hjz : j.1 = 0 := by omega
      have hs : (∑ t : Fin (j.1 + 1), w ⟨r.1 + 1 - 1 - t.1, by omega⟩ ⟨j.1 - t.1, by omega⟩) = w r j := by
        rw [Fintype.sum_equiv (finCongr (by omega : j.1 + 1 = 1)) _ (fun _ ↦ w r j)]
        · simp
        · intro t; congr 1 <;> exact Fin.ext (by have := t.2; dsimp; omega)
      exact hs
  · have hjeq : j.1 = b := by have := j.2; omega
    rw [dif_fK hjb, sub_zero]
    by_cases hb0 : b = 0
    · subst hb0
      have h : j.1 = 0 ∧ 0 ≤ r.1 := ⟨hjeq, Nat.zero_le _⟩
      have h0 : ¬ (0 < j.1) := by omega
      rw [dif_tK h, dif_fK h0, add_zero]
      rw [Fin.sum_univ_one]
      congr 1 <;> exact Fin.ext (by dsimp; omega)
    · have hjpos : 0 < j.1 := by omega
      rw [dif_tK hjpos]
      dsimp only [diagSurjInjRet, LinearMap.coe_mk, AddHom.coe_mk, Fin.val_castSucc]
      by_cases hrb : b ≤ r.1
      · have hcond : j.1 = b ∧ b ≤ r.1 := ⟨hjeq, hrb⟩
        have hnr : ¬ (r.1 ≤ j.1 - 1) := by omega
        rw [dif_tK hcond, dif_fK hnr]
        have hlen : j.1 - 1 + 1 = b := by omega
        have hs : (∑ t : Fin (j.1 - 1 + 1), w ⟨r.1 - 1 - t.1, by omega⟩ ⟨j.1 - 1 - t.1, by omega⟩) =
            ∑ t : Fin b, w ⟨r.1 - b + t.castSucc.1, by omega⟩ t.castSucc := by
          let e : Fin (j.1 - 1 + 1) ≃ Fin b :=
            (finCongr hlen).trans (Fin.revPerm)
          refine Fintype.sum_equiv e _ _ fun t ↦ ?_
          have hval : (e t).1 = b - 1 - t.1 := by simp [e, Fin.val_rev]; omega
          congr 1 <;> exact Fin.ext (by simp [hval]; omega)
        rw [hs, Fin.sum_univ_castSucc]
        have hlast : w ⟨r.1 - b + (Fin.last b).1, by omega⟩ (Fin.last b) = w r j := by
          congr 1 <;> exact Fin.ext (by simp; omega)
        rw [hlast]; abel
      · have hcond : ¬ (j.1 = b ∧ b ≤ r.1) := fun hc ↦ hrb hc.2
        have hr1 : r.1 ≤ j.1 - 1 := by omega
        rw [dif_fK hcond, zero_add, dif_tK hr1]
        rw [Fintype.sum_equiv (finCongr (by omega : b - (j.1 - 1) = 1)) _ (fun _ ↦ w r j)]
        · simp
        · intro t; congr 1 <;> exact Fin.ext (by have := t.2; dsimp; omega)

/-- Split-injective SDR for `diagSurjOp R V a b` when `b ≤ a`, retracting onto
`singleComplex (q + 1) (Fin (a - b) → V)`. -/
def diagSurjOpInjSDR (q : ℤ) (a b : ℕ) (hba : b ≤ a) :
    SDR (SDR.twoTermComplex (R := R) q (diagSurjOp R V a b))
      (SDR.singleComplex (R := R) (q + 1) (Fin (a - b) → V)) :=
  SDR.splitInjSDR q (diagSurjOp R V a b) (diagSurjInjRet R V a b hba)
    (diagSurjInjSec R V a b) (diagSurjInjProj R V a b)
    (diagSurjInjRet_comp_op R V a b hba)
    (diagSurjInjProj_comp_sec R V a b)
    (diagSurjInjProj_comp_op R V a b)
    (diagSurjInj_decomp R V a b hba)

end DiagSurjInj

/-! ## Section 2: `antiDiagSurjSDR` (dual of `diagInjOp`) -/

section AntiDiagSurj

variable (R : Type) [CommRing R] (V : Type) [AddCommGroup V] [Module R V]

/-- Anti-diagonal difference operator `(A f) r j = f r.succ j.castSucc - f r.castSucc j.succ`,
split surjective with kernel `Fin (a + n + 1) → V`. -/
def antiDiagSurjOp (a n : ℕ) :
    (Fin (a + 1) → Fin (n + 1) → V) →ₗ[R] (Fin a → Fin n → V) where
  toFun f r j := f r.succ j.castSucc - f r.castSucc j.succ
  map_add' _ _ := funext fun _ ↦ funext fun _ ↦ by simp only [Pi.add_apply]; abel
  map_smul' _ _ := funext fun _ ↦ funext fun _ ↦ by simp only [RingHom.id_apply, Pi.smul_apply, smul_sub]

/-- Kernel inclusion `ι c r j = c (r + j)`. -/
def antiDiagSurjIncl (a n : ℕ) :
    (Fin (a + n + 1) → V) →ₗ[R] (Fin (a + 1) → Fin (n + 1) → V) where
  toFun c r j := c ⟨r.1 + j.1, by omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Kernel projection `π` reading top row `r = 0` (`d ≤ n`) and right column `j = n` (`d > n`). -/
def antiDiagSurjProj (a n : ℕ) :
    (Fin (a + 1) → Fin (n + 1) → V) →ₗ[R] (Fin (a + n + 1) → V) where
  toFun f d := if h : d.1 ≤ n then f 0 ⟨d.1, by omega⟩ else f ⟨d.1 - n, by omega⟩ (Fin.last n)
  map_add' _ _ := funext fun d ↦ by simp only [Pi.add_apply]; split_ifs <;> rfl
  map_smul' _ _ := funext fun d ↦ by simp only [RingHom.id_apply, Pi.smul_apply]; split_ifs <;> rfl

/-- Explicit right inverse `sec` to `antiDiagSurjOp R V a n`. -/
def antiDiagSurjSec (a n : ℕ) :
    (Fin a → Fin n → V) →ₗ[R] (Fin (a + 1) → Fin (n + 1) → V) where
  toFun w r j := ∑ t : Fin (min r.1 (n - j.1)), w ⟨r.1 - 1 - t.1, by omega⟩ ⟨j.1 + t.1, by omega⟩
  map_add' _ _ := funext fun _ ↦ funext fun _ ↦ by simp [Finset.sum_add_distrib]
  map_smul' _ _ := funext fun _ ↦ funext fun _ ↦ by simp [Finset.smul_sum]

lemma antiDiagSurjOp_comp_incl (a n : ℕ) (c : Fin (a + n + 1) → V) :
    antiDiagSurjOp R V a n (antiDiagSurjIncl R V a n c) = 0 := by
  funext r j
  change c ⟨r.1 + 1 + j.1, by omega⟩ - c ⟨r.1 + (j.1 + 1), by omega⟩ = 0
  have heq : (⟨r.1 + 1 + j.1, by omega⟩ : Fin (a + n + 1)) = ⟨r.1 + (j.1 + 1), by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [heq, sub_self]

lemma antiDiagSurjProj_comp_incl (a n : ℕ) (c : Fin (a + n + 1) → V) :
    antiDiagSurjProj R V a n (antiDiagSurjIncl R V a n c) = c := by
  funext d
  dsimp only [antiDiagSurjProj, antiDiagSurjIncl, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases h : d.1 ≤ n
  · rw [dif_tK h]; exact congrArg c (Fin.ext (by simp))
  · rw [dif_fK h]; exact congrArg c (Fin.ext (by simp; omega))

lemma antiDiagSurjOp_comp_sec (a n : ℕ) (w : Fin a → Fin n → V) :
    antiDiagSurjOp R V a n (antiDiagSurjSec R V a n w) = w := by
  funext r j
  change (∑ t : Fin (min (r.1 + 1) (n - j.1)), w ⟨r.1 + 1 - 1 - t.1, by omega⟩ ⟨j.1 + t.1, by omega⟩) -
    (∑ t : Fin (min r.1 (n - (j.1 + 1))), w ⟨r.1 - 1 - t.1, by omega⟩ ⟨j.1 + 1 + t.1, by omega⟩) = w r j
  have hmin : min (r.1 + 1) (n - j.1) = min r.1 (n - (j.1 + 1)) + 1 := by omega
  let f : Fin (min r.1 (n - (j.1 + 1)) + 1) → V :=
    fun t ↦ w ⟨r.1 - t.1, by omega⟩ ⟨j.1 + t.1, by omega⟩
  have hs1 : (∑ t : Fin (min (r.1 + 1) (n - j.1)), w ⟨r.1 + 1 - 1 - t.1, by omega⟩ ⟨j.1 + t.1, by omega⟩) =
      ∑ t : Fin (min r.1 (n - (j.1 + 1)) + 1), f t :=
    Fintype.sum_equiv (finCongr hmin) _ _ fun t ↦ by
      dsimp [f]
  have hs2 : (∑ t : Fin (min r.1 (n - (j.1 + 1))), w ⟨r.1 - 1 - t.1, by omega⟩ ⟨j.1 + 1 + t.1, by omega⟩) =
      ∑ t : Fin (min r.1 (n - (j.1 + 1))), f t.succ :=
    Finset.sum_congr rfl fun t _ ↦ by
      dsimp [f]; congr 1 <;> exact Fin.ext (by simp; omega)
  rw [hs1, hs2, Fin.sum_univ_succ]
  have hf0 : f 0 = w r j := by dsimp [f]
  rw [hf0]; abel

lemma antiDiagSurj_decomp (a n : ℕ) (f : Fin (a + 1) → Fin (n + 1) → V) :
    antiDiagSurjIncl R V a n (antiDiagSurjProj R V a n f) +
      antiDiagSurjSec R V a n (antiDiagSurjOp R V a n f) = f := by
  funext r j
  let k := min r.1 (n - j.1)
  change (if h : r.1 + j.1 ≤ n then f 0 ⟨r.1 + j.1, by omega⟩ else f ⟨r.1 + j.1 - n, by omega⟩ (Fin.last n)) +
    (∑ t : Fin k, (f ⟨r.1 - 1 - t.1 + 1, by omega⟩ ⟨j.1 + t.1, by omega⟩ -
      f ⟨r.1 - 1 - t.1, by omega⟩ ⟨j.1 + t.1 + 1, by omega⟩)) = f r j
  let g : Fin (k + 1) → V := fun t ↦ f ⟨r.1 - t.1, by omega⟩ ⟨j.1 + t.1, by omega⟩
  have hterm : ∀ t : Fin k,
      f ⟨r.1 - 1 - t.1 + 1, by omega⟩ ⟨j.1 + t.1, by omega⟩ -
        f ⟨r.1 - 1 - t.1, by omega⟩ ⟨j.1 + t.1 + 1, by omega⟩ =
      -(g t.succ - g t.castSucc) := fun t ↦ by
    dsimp only [g]
    have h1 : (⟨r.1 - 1 - t.1 + 1, by omega⟩ : Fin (a + 1)) = ⟨r.1 - t.castSucc.1, by omega⟩ :=
      Fin.ext (by simp; omega)
    have h2 : (⟨j.1 + t.1, by omega⟩ : Fin (n + 1)) = ⟨j.1 + t.castSucc.1, by omega⟩ := rfl
    have h3 : (⟨r.1 - 1 - t.1, by omega⟩ : Fin (a + 1)) = ⟨r.1 - t.succ.1, by omega⟩ :=
      Fin.ext (by simp; omega)
    have h4 : (⟨j.1 + t.1 + 1, by omega⟩ : Fin (n + 1)) = ⟨j.1 + t.succ.1, by omega⟩ :=
      Fin.ext (by simp; omega)
    rw [h1, h2, h3, h4]; abel
  simp_rw [hterm, Finset.sum_neg_distrib, sum_fin_telescopeK]
  have hzero : g 0 = f r j := by dsimp [g]
  have hlast : g (Fin.last k) =
      if h : r.1 + j.1 ≤ n then f 0 ⟨r.1 + j.1, by omega⟩ else f ⟨r.1 + j.1 - n, by omega⟩ (Fin.last n) := by
    dsimp only [g]
    by_cases h : r.1 + j.1 ≤ n
    · rw [dif_tK h]
      have hk : k = r.1 := by dsimp [k]; omega
      congr 1
      · exact Fin.ext (by simp [hk])
      · exact Fin.ext (by simp [hk]; omega)
    · rw [dif_fK h]
      have hk : k = n - j.1 := by dsimp [k]; omega
      congr 1 <;> exact Fin.ext (by simp [hk]; omega)
  rw [hzero, hlast]; abel

/-- Split-surjective SDR for `antiDiagSurjOp R V a n` in degrees `q, q + 1`, retracting onto
`singleComplex q (Fin (a + n + 1) → V)`. -/
def antiDiagSurjSDR (q : ℤ) (a n : ℕ) :
    SDR (SDR.twoTermComplex (R := R) q (antiDiagSurjOp R V a n))
      (SDR.singleComplex (R := R) q (Fin (a + n + 1) → V)) :=
  SDR.splitSurjSDR q (antiDiagSurjOp R V a n) (antiDiagSurjSec R V a n)
    (antiDiagSurjIncl R V a n) (antiDiagSurjProj R V a n)
    (antiDiagSurjOp_comp_sec R V a n)
    (antiDiagSurjProj_comp_incl R V a n)
    (antiDiagSurjOp_comp_incl R V a n)
    (antiDiagSurj_decomp R V a n)

end AntiDiagSurj

/-! ## Section 3: Right-symmetric Kronecker operator (`q0, q0R` and `q1, q1R`) -/

section RightSymPoly

variable (R : Type) [CommRing R] (V : Type) [AddCommGroup V] [Module R V]

/-- Right-symmetric Kronecker operator on `polyRep b`:
`(D g) r j = (if 0 < j then g r.castSucc (j - 1) else 0) - (if j < b then g r.succ j else 0)`,
matching `d(qR w r) = q w r * yQ - q w (r + 1) * xQ` verbatim!
Note this is identically `diagSurjOp R V a b`! -/
abbrev rightSymPolyOp (a b : ℕ) :
    (Fin (a + 1) → Fin b → V) →ₗ[R] (Fin a → Fin (b + 1) → V) :=
  diagSurjOp R V a b

/-- SDR for `rightSymPolyOp R V a b` (`a ≤ b`) in degrees `q, q + 1`, retracting onto
`Fin (b - a) → V` in degree `q`. -/
abbrev rightSymPolySDR (q : ℤ) (a b : ℕ) (hab : a ≤ b) :
    SDR (SDR.twoTermComplex (R := R) q (rightSymPolyOp R V a b))
      (SDR.singleComplex (R := R) q (Fin (b - a) → V)) :=
  diagSurjSDR R V q a b hab

end RightSymPoly

/-! ## Section 4: `KronKind`, `kronBilinSDR`, and `kronRHomSDR` -/

section KronUniform

variable (R : Type) [CommRing R]

/-- Uniform parameterization of Kronecker summands appearing in `L_n`:
- `poly a`: `Fin a → Fin (a + 1)` in degree `0` (`𝒪(a - 1)`), with `polyMulX/Y a`.
- `dual m`: `Fin (m + 1) → Fin m` in degree `1` (`𝒪(-m - 2)[-1]`), with `dualMulX/Y m`. -/
inductive KronKind : Type
  | poly (a : ℕ) : KronKind
  | dual (m : ℕ) : KronKind
  deriving DecidableEq

namespace KronKind

/-- Dimension at the target vertex (`0` for `P`, `2` for `R`, `6` for `Q`). -/
@[reducible] def dimTgt : KronKind → ℕ
  | .poly a => a
  | .dual m => m + 1

/-- Dimension at the source vertex (`1` for `P`, `3` for `R`, `7` for `Q`). -/
@[reducible] def dimSrc : KronKind → ℕ
  | .poly a => a + 1
  | .dual m => m

/-- Cohomological degree (`0` for `poly`, `1` for `dual`). -/
@[reducible] def deg : KronKind → ℤ
  | .poly _ => 0
  | .dual _ => 1

/-- Degree invariant `a` for `poly a` (`𝒪(a - 1)`) and `-(m + 1)` for `dual m` (`𝒪(-m - 2)[-1]`). -/
@[reducible] def grade : KronKind → ℤ
  | .poly a => (a : ℤ)
  | .dual m => -((m : ℤ) + 1)

/-- Action of `x` (`kron _ true`) from `tgt` to `src`. -/
def xAct : (K : KronKind) → (Fin K.dimTgt → R) →ₗ[R] (Fin K.dimSrc → R)
  | .poly a => polyMulX R a
  | .dual m => dualMulX R m

/-- Action of `y` (`kron _ false`) from `tgt` to `src`. -/
def yAct : (K : KronKind) → (Fin K.dimTgt → R) →ₗ[R] (Fin K.dimSrc → R)
  | .poly a => polyMulY R a
  | .dual m => dualMulY R m

/-- `P_n` summand at vertices `0, 1` (`grade = 1 - n`). -/
@[reducible] def pKind : ℕ → KronKind
  | 0 => .poly 1
  | 1 => .poly 0
  | m + 2 => .dual m

/-- `P_n'` summand at vertices `2, 3` (`grade = 2 - n`). -/
@[reducible] def pPrimeKind : ℕ → KronKind
  | 0 => .poly 2
  | 1 => .poly 1
  | 2 => .poly 0
  | n + 3 => .dual n

lemma grade_pKind (n : ℕ) : (pKind n).grade = 1 - (n : ℤ) := by
  cases n with
  | zero => rfl
  | succ n' => cases n' with
    | zero => rfl
    | succ m => dsimp [pKind, grade]; omega

lemma grade_pPrimeKind (n : ℕ) : (pPrimeKind n).grade = 2 - (n : ℤ) := by
  cases n with
  | zero => rfl
  | succ n1 => cases n1 with
    | zero => rfl
    | succ n2 => cases n2 with
      | zero => rfl
      | succ m => dsimp [pPrimeKind, grade]; omega

end KronKind

/-! ### 4A. Universal bilinear Kronecker operator `x₂ ∘ f ∘ y₁ - y₂ ∘ f ∘ x₁` -/

private lemma finLinEquiv_symm_single {n : ℕ} {V : Type} [AddCommGroup V] [Module R V]
    (f : Fin n → V) (i : Fin n) :
    (finLinEquiv R n V).symm f (Pi.single i 1) = f i := by
  have h := congrFun ((finLinEquiv R n V).apply_symm_apply f) i
  exact h

private lemma polyMulX_single (a : ℕ) (u : Fin a) :
    polyMulX R a (Pi.single u 1) = Pi.single u.castSucc 1 := by
  funext k; dsimp only [polyMulX, mkLM, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hk : k.1 < a
  · rw [dif_tK hk, Pi.single_apply, Pi.single_apply]
    have hiff : (⟨k.1, hk⟩ : Fin a) = u ↔ k = u.castSucc := by
      constructor <;> intro h <;> ext <;> (have := congrArg Fin.val h; dsimp at this ⊢; omega)
    by_cases he : k = u.castSucc <;> simp [hiff, he]
  · rw [dif_fK hk, Pi.single_apply]
    have hne : k ≠ u.castSucc := fun h ↦ hk (by rw [h]; exact u.2)
    simp [hne]

private lemma polyMulY_single (a : ℕ) (u : Fin a) :
    polyMulY R a (Pi.single u 1) = Pi.single u.succ 1 := by
  funext k; dsimp only [polyMulY, mkLM, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hk : 0 < k.1
  · rw [dif_tK hk, Pi.single_apply, Pi.single_apply]
    have hiff : (⟨k.1 - 1, by omega⟩ : Fin a) = u ↔ k = u.succ := by
      constructor <;> intro h <;> ext <;> (have := congrArg Fin.val h; dsimp at this ⊢; omega)
    by_cases he : k = u.succ <;> simp [hiff, he]
  · rw [dif_fK hk, Pi.single_apply]
    have hne : k ≠ u.succ := fun h ↦ hk (by rw [h]; simp)
    simp [hne]

private lemma dualMulX_single (m : ℕ) (u : Fin (m + 1)) :
    dualMulX R m (Pi.single u 1) = if hu : u.1 < m then Pi.single ⟨u.1, hu⟩ 1 else 0 := by
  funext k; dsimp only [dualMulX, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hu : u.1 < m
  · rw [dif_tK hu, Pi.single_apply, Pi.single_apply]
    have hiff : k.castSucc = u ↔ k = ⟨u.1, hu⟩ := by
      constructor <;> intro h <;> ext <;> (have := congrArg Fin.val h; dsimp at this ⊢; omega)
    by_cases he : k = ⟨u.1, hu⟩ <;> simp [hiff, he]
  · rw [dif_fK hu, Pi.single_apply]
    have hne : k.castSucc ≠ u := fun h ↦ hu (by rw [← h]; exact k.2)
    simp [hne]

private lemma dualMulY_single (m : ℕ) (u : Fin (m + 1)) :
    dualMulY R m (Pi.single u 1) = if hu : 0 < u.1 then Pi.single ⟨u.1 - 1, by omega⟩ 1 else 0 := by
  funext k; dsimp only [dualMulY, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hu : 0 < u.1
  · rw [dif_tK hu, Pi.single_apply, Pi.single_apply]
    have hiff : k.succ = u ↔ k = ⟨u.1 - 1, by omega⟩ := by
      constructor <;> intro h <;> ext <;> (have := congrArg Fin.val h; dsimp at this ⊢; omega)
    by_cases he : k = ⟨u.1 - 1, by omega⟩
    · rw [if_pos (hiff.mpr he), if_pos he]
    · rw [if_neg (mt hiff.mp he), if_neg he]
  · rw [dif_fK hu, Pi.single_apply]
    have hne : k.succ ≠ u := fun h ↦ hu (by rw [← h]; simp)
    simp [hne]

/-- Matrix-coordinate bilinear Kronecker operator
`(kronBilinOp K1 K2 f) u v = (K2.xAct (f ·) on y₁(e_u)) v - (K2.yAct (f ·) on x₁(e_u)) v`,
matching `y₁ * f * x₂ - x₁ * f * y₂` (`h0` and `rel2S`) in right-module convention. -/
def kronBilinOp (K1 K2 : KronKind) :
    (Fin K1.dimSrc → Fin K2.dimTgt → R) →ₗ[R] (Fin K1.dimTgt → Fin K2.dimSrc → R) where
  toFun f u v :=
    K2.xAct R ((finLinEquiv R K1.dimSrc (Fin K2.dimTgt → R)).symm f (K1.yAct R (Pi.single u 1))) v -
    K2.yAct R ((finLinEquiv R K1.dimSrc (Fin K2.dimTgt → R)).symm f (K1.xAct R (Pi.single u 1))) v
  map_add' f g := funext fun u ↦ funext fun v ↦ by
    simp only [map_add, LinearMap.add_apply, Pi.add_apply]; abel
  map_smul' c f := funext fun u ↦ funext fun v ↦ by
    simp only [RingHom.id_apply, map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Closed-form coordinate evaluation of `kronBilinOp` for all 4 `(K1, K2)` pairs. -/
lemma kronBilinOp_poly_poly (a b : ℕ) (f : Fin (a + 1) → Fin b → R) :
    kronBilinOp R (.poly a) (.poly b) f = -(diagSurjOp R R a b f) := by
  funext u v
  have hv2 : v.1 < b + 1 := v.2
  change (polyMulX R b ((finLinEquiv R (a + 1) (Fin b → R)).symm f (polyMulY R a (Pi.single u 1))) v -
    polyMulY R b ((finLinEquiv R (a + 1) (Fin b → R)).symm f (polyMulX R a (Pi.single u 1))) v) =
    -((if h : 0 < v.1 then f u.castSucc ⟨v.1 - 1, by omega⟩ else 0) -
      (if h : v.1 < b then f u.succ ⟨v.1, h⟩ else 0))
  rw [polyMulX_single, polyMulY_single, finLinEquiv_symm_single, finLinEquiv_symm_single]
  dsimp only [polyMulX, polyMulY, mkLM, LinearMap.coe_mk, AddHom.coe_mk]
  abel

lemma kronBilinOp_dual_poly (m b : ℕ) (f : Fin m → Fin b → R) :
    kronBilinOp R (.dual m) (.poly b) f = diagInjOp R R m b f := by
  funext u v
  have hu2 : u.1 < m + 1 := u.2
  have hv2 : v.1 < b + 1 := v.2
  change (polyMulX R b ((finLinEquiv R m (Fin b → R)).symm f (dualMulY R m (Pi.single u 1))) v -
    polyMulY R b ((finLinEquiv R m (Fin b → R)).symm f (dualMulX R m (Pi.single u 1))) v) =
    (if h : 0 < u.1 ∧ v.1 < b then f ⟨u.1 - 1, by omega⟩ ⟨v.1, h.2⟩ else 0) -
    (if h : u.1 < m ∧ 0 < v.1 then f ⟨u.1, h.1⟩ ⟨v.1 - 1, by omega⟩ else 0)
  rw [dualMulX_single, dualMulY_single]
  congr 1
  · by_cases hu : 0 < u.1
    · rw [dif_tK hu, finLinEquiv_symm_single]
      dsimp only [polyMulX, mkLM, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hv : v.1 < b
      · have h : 0 < u.1 ∧ v.1 < b := ⟨hu, hv⟩; rw [dif_tK hv, dif_tK h]
      · have h : ¬ (0 < u.1 ∧ v.1 < b) := fun hc ↦ hv hc.2; rw [dif_fK hv, dif_fK h]
    · have h : ¬ (0 < u.1 ∧ v.1 < b) := fun hc ↦ hu hc.1
      rw [dif_fK hu, dif_fK h, map_zero, map_zero]; rfl
  · by_cases hu : u.1 < m
    · rw [dif_tK hu, finLinEquiv_symm_single]
      dsimp only [polyMulY, mkLM, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hv : 0 < v.1
      · have h : u.1 < m ∧ 0 < v.1 := ⟨hu, hv⟩; rw [dif_tK hv, dif_tK h]
      · have h : ¬ (u.1 < m ∧ 0 < v.1) := fun hc ↦ hv hc.2; rw [dif_fK hv, dif_fK h]
    · have h : ¬ (u.1 < m ∧ 0 < v.1) := fun hc ↦ hu hc.1
      rw [dif_fK hu, dif_fK h, map_zero, map_zero]; rfl

lemma kronBilinOp_poly_dual (a n : ℕ) (f : Fin (a + 1) → Fin (n + 1) → R) :
    kronBilinOp R (.poly a) (.dual n) f = antiDiagSurjOp R R a n f := by
  funext u v
  change (dualMulX R n ((finLinEquiv R (a + 1) (Fin (n + 1) → R)).symm f (polyMulY R a (Pi.single u 1))) v -
    dualMulY R n ((finLinEquiv R (a + 1) (Fin (n + 1) → R)).symm f (polyMulX R a (Pi.single u 1))) v) =
    f u.succ v.castSucc - f u.castSucc v.succ
  rw [polyMulX_single, polyMulY_single, finLinEquiv_symm_single, finLinEquiv_symm_single]; rfl

lemma kronBilinOp_dual_dual (m n : ℕ) (f : Fin m → Fin (n + 1) → R) :
    transposeFin R R (m + 1) n (kronBilinOp R (.dual m) (.dual n) f) =
      diagSurjOp R R n m (transposeFin R R m (n + 1) f) := by
  funext v u
  have hu2 : u.1 < m + 1 := u.2
  change (dualMulX R n ((finLinEquiv R m (Fin (n + 1) → R)).symm f (dualMulY R m (Pi.single u 1))) v -
    dualMulY R n ((finLinEquiv R m (Fin (n + 1) → R)).symm f (dualMulX R m (Pi.single u 1))) v) =
    (if h : 0 < u.1 then f ⟨u.1 - 1, by omega⟩ v.castSucc else 0) -
    (if h : u.1 < m then f ⟨u.1, h⟩ v.succ else 0)
  rw [dualMulX_single, dualMulY_single]
  congr 1
  · by_cases hu : 0 < u.1
    · rw [dif_tK hu, dif_tK hu, finLinEquiv_symm_single]; rfl
    · rw [dif_fK hu, dif_fK hu, map_zero, map_zero]; rfl
  · by_cases hu : u.1 < m
    · rw [dif_tK hu, dif_tK hu, finLinEquiv_symm_single]; rfl
    · rw [dif_fK hu, dif_fK hu, map_zero, map_zero]; rfl

/-- Canonical `GradedIso` identifying `twoTermComplex (q + 0 - 0) (kronBilinOp (.poly a) (.poly b))`
with `twoTermComplex q (diagSurjOp a b)` by negating the top degree. -/
def kronBilinPolyPolyIso (q : ℤ) (a b : ℕ) :
    GradedIso (SDR.twoTermComplex (R := R) (q + 0 - 0) (kronBilinOp R (.poly a) (.poly b)))
      (SDR.twoTermComplex (R := R) q (diagSurjOp R R a b)) where
  e s :=
    { toFun := fun p ↦ (fun h ↦ p.1 ⟨by have := h.down; omega⟩,
        fun h ↦ -(p.2 ⟨by have := h.down; omega⟩))
      invFun := fun p ↦ (fun h ↦ p.1 ⟨by have := h.down; omega⟩,
        fun h ↦ -(p.2 ⟨by have := h.down; omega⟩))
      left_inv := fun p ↦ Prod.ext rfl (funext fun h ↦ neg_neg (p.2 h))
      right_inv := fun p ↦ Prod.ext rfl (funext fun h ↦ neg_neg (p.2 h))
      map_add' := fun x y ↦ Prod.ext rfl (funext fun h ↦ neg_add (x.2 _) (y.2 _))
      map_smul' := fun r x ↦ Prod.ext rfl (funext fun h ↦ (smul_neg r (x.2 _)).symm) }
  comm s x := Prod.ext rfl (funext fun h ↦ by
    have hs : s = q + 0 - 0 := by have := h.down; omega
    change diagSurjOp R R a b (x.1 ⟨hs⟩) = -(kronBilinOp R (.poly a) (.poly b) (x.1 ⟨hs⟩))
    rw [kronBilinOp_poly_poly, neg_neg])

/-- Universal SDR for `twoTermComplex (q + K2.deg - K1.deg) (kronBilinOp R K1 K2)`:
- When `K1.grade ≤ K2.grade`: retracts onto `singleComplex q (Fin (K2.grade - K1.grade).toNat → R)`.
- When `K2.grade ≤ K1.grade`: retracts onto `singleComplex (q + 1) (Fin (K1.grade - K2.grade).toNat → R)`. -/
def kronBilinSDR_le (q : ℤ) (K1 K2 : KronKind) (hle : K1.grade ≤ K2.grade) :
    SDR (SDR.twoTermComplex (R := R) (q + K2.deg - K1.deg) (kronBilinOp R K1 K2))
      (SDR.singleComplex (R := R) q (Fin (K2.grade - K1.grade).toNat → R)) :=
  match K1, K2, hle with
  | .poly a, .poly b, hle =>
    have hab : a ≤ b := by dsimp [KronKind.grade] at hle; omega
    ((SDR.ofIso (kronBilinPolyPolyIso R q a b)).trans (diagSurjSDR R R q a b hab)).trans
      (SDR.ofIso (singleComplexIso q (finFunCongr R R (by dsimp [KronKind.grade]; omega))))
  | .dual m, .poly b, _ =>
    let iso : GradedIso (SDR.twoTermComplex (R := R) (q + 0 - 1) (kronBilinOp R (.dual m) (.poly b)))
        (SDR.twoTermComplex (R := R) (q - 1) (diagInjOp R R m b)) :=
      { e := fun s ↦
          { toFun := fun p ↦ (fun h ↦ p.1 ⟨by have := h.down; omega⟩, fun h ↦ p.2 ⟨by have := h.down; omega⟩)
            invFun := fun p ↦ (fun h ↦ p.1 ⟨by have := h.down; omega⟩, fun h ↦ p.2 ⟨by have := h.down; omega⟩)
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        comm := fun _ x ↦ Prod.ext rfl (funext fun h ↦ by
          change diagInjOp R R m b (x.1 ⟨by have := h.down; omega⟩) =
            kronBilinOp R (.dual m) (.poly b) (x.1 ⟨by have := h.down; omega⟩)
          rw [kronBilinOp_dual_poly]) }
    let e0 : (Fin (m + b + 1) → R) ≃ₗ[R]
        (Fin ((KronKind.poly b).grade - (KronKind.dual m).grade).toNat → R) :=
      finFunCongr R R (by dsimp [KronKind.grade]; omega)
    let eCast : GradedIso (SDR.singleComplex (R := R) (q - 1 + 1) (Fin (m + b + 1) → R))
        (SDR.singleComplex (R := R) q (Fin ((KronKind.poly b).grade - (KronKind.dual m).grade).toNat → R)) :=
      { e := fun _ ↦
          { toFun := fun f h ↦ e0 (f ⟨by have := h.down; omega⟩)
            invFun := fun g h ↦ e0.symm (g ⟨by have := h.down; omega⟩)
            left_inv := fun f ↦ funext fun h ↦ e0.symm_apply_apply _
            right_inv := fun g ↦ funext fun h ↦ e0.apply_symm_apply _
            map_add' := fun _ _ ↦ funext fun _ ↦ map_add e0 _ _
            map_smul' := fun _ _ ↦ funext fun _ ↦ map_smul e0 _ _ }
        comm := fun _ _ ↦ funext fun _ ↦ (map_zero e0).symm }
    ((SDR.ofIso iso).trans (diagInjSDR R R (q - 1) m b)).trans (SDR.ofIso eCast)
  | .poly a, .dual n, hle => (by dsimp [KronKind.grade] at hle; omega)
  | .dual m, .dual n, hle =>
    have hnm : n ≤ m := by dsimp [KronKind.grade] at hle; omega
    let iso : GradedIso (SDR.twoTermComplex (R := R) (q + 1 - 1) (kronBilinOp R (.dual m) (.dual n)))
        (SDR.twoTermComplex (R := R) q (diagSurjOp R R n m)) :=
      { e := fun s ↦
          { toFun := fun p ↦ (fun h ↦ transposeFin R R m (n + 1) (p.1 ⟨by have := h.down; omega⟩),
              fun h ↦ transposeFin R R (m + 1) n (p.2 ⟨by have := h.down; omega⟩))
            invFun := fun p ↦ (fun h ↦ (transposeFin R R m (n + 1)).symm (p.1 ⟨by have := h.down; omega⟩),
              fun h ↦ (transposeFin R R (m + 1) n).symm (p.2 ⟨by have := h.down; omega⟩))
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        comm := fun _ x ↦ Prod.ext rfl (funext fun h ↦ by
          change diagSurjOp R R n m (transposeFin R R m (n + 1) (x.1 ⟨by have := h.down; omega⟩)) =
            transposeFin R R (m + 1) n (kronBilinOp R (.dual m) (.dual n) (x.1 ⟨by have := h.down; omega⟩))
          exact (kronBilinOp_dual_dual R m n _).symm) }
    ((SDR.ofIso iso).trans (diagSurjSDR R R q n m hnm)).trans
      (SDR.ofIso (singleComplexIso q (finFunCongr R R (by dsimp [KronKind.grade]; omega))))

def kronBilinSDR_ge (q : ℤ) (K1 K2 : KronKind) (hge : K2.grade ≤ K1.grade) :
    SDR (SDR.twoTermComplex (R := R) (q + K2.deg - K1.deg) (kronBilinOp R K1 K2))
      (SDR.singleComplex (R := R) (q + 1) (Fin (K1.grade - K2.grade).toNat → R)) :=
  match K1, K2, hge with
  | .poly a, .poly b, hge =>
    have hba : b ≤ a := by dsimp [KronKind.grade] at hge; omega
    ((SDR.ofIso (kronBilinPolyPolyIso R q a b)).trans (diagSurjOpInjSDR R R q a b hba)).trans
      (SDR.ofIso (singleComplexIso (q + 1) (finFunCongr R R (by dsimp [KronKind.grade]; omega))))
  | .poly a, .dual n, _ =>
    let iso : GradedIso (SDR.twoTermComplex (R := R) (q + 1 - 0) (kronBilinOp R (.poly a) (.dual n)))
        (SDR.twoTermComplex (R := R) (q + 1) (antiDiagSurjOp R R a n)) :=
      { e := fun _ ↦
          { toFun := fun p ↦ (fun h ↦ p.1 ⟨by have := h.down; omega⟩, fun h ↦ p.2 ⟨by have := h.down; omega⟩)
            invFun := fun p ↦ (fun h ↦ p.1 ⟨by have := h.down; omega⟩, fun h ↦ p.2 ⟨by have := h.down; omega⟩)
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        comm := fun _ x ↦ Prod.ext rfl (funext fun h ↦ by
          change antiDiagSurjOp R R a n (x.1 ⟨by have := h.down; omega⟩) =
            kronBilinOp R (.poly a) (.dual n) (x.1 ⟨by have := h.down; omega⟩)
          rw [kronBilinOp_poly_dual]) }
    ((SDR.ofIso iso).trans (antiDiagSurjSDR R R (q + 1) a n)).trans
      (SDR.ofIso (singleComplexIso (q + 1) (finFunCongr R R (by dsimp [KronKind.grade]; omega))))
  | .dual m, .poly b, hge => (by dsimp [KronKind.grade] at hge; omega)
  | .dual m, .dual n, hge =>
    have hmn : m ≤ n := by dsimp [KronKind.grade] at hge; omega
    let iso : GradedIso (SDR.twoTermComplex (R := R) (q + 1 - 1) (kronBilinOp R (.dual m) (.dual n)))
        (SDR.twoTermComplex (R := R) q (diagSurjOp R R n m)) :=
      { e := fun _ ↦
          { toFun := fun p ↦ (fun h ↦ transposeFin R R m (n + 1) (p.1 ⟨by have := h.down; omega⟩),
              fun h ↦ transposeFin R R (m + 1) n (p.2 ⟨by have := h.down; omega⟩))
            invFun := fun p ↦ (fun h ↦ (transposeFin R R m (n + 1)).symm (p.1 ⟨by have := h.down; omega⟩),
              fun h ↦ (transposeFin R R (m + 1) n).symm (p.2 ⟨by have := h.down; omega⟩))
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        comm := fun _ x ↦ Prod.ext rfl (funext fun h ↦ by
          change diagSurjOp R R n m (transposeFin R R m (n + 1) (x.1 ⟨by have := h.down; omega⟩)) =
            transposeFin R R (m + 1) n (kronBilinOp R (.dual m) (.dual n) (x.1 ⟨by have := h.down; omega⟩))
          exact (kronBilinOp_dual_dual R m n _).symm) }
    ((SDR.ofIso iso).trans (diagSurjOpInjSDR R R q n m hmn)).trans
      (SDR.ofIso (singleComplexIso (q + 1) (finFunCongr R R (by dsimp [KronKind.grade]; omega))))

/-! ### 4B. Universal Kronecker `RHom` complex and SDR (`P, R_{**}, Q`) -/

/-- The Kronecker `RHom` differential
`d(fTgt, fSrc) = (x₂ ∘ fTgt - fSrc ∘ x₁, y₂ ∘ fTgt - fSrc ∘ y₁)` in matrix coordinates. -/
def kronRHomOp (K1 K2 : KronKind) :
    ((Fin K1.dimTgt → Fin K2.dimTgt → R) × (Fin K1.dimSrc → Fin K2.dimSrc → R)) →ₗ[R]
      ((Fin K1.dimTgt → Fin K2.dimSrc → R) × (Fin K1.dimTgt → Fin K2.dimSrc → R)) where
  toFun p :=
    (fun u v ↦ K2.xAct R (p.1 u) v - (finLinEquiv R K1.dimSrc (Fin K2.dimSrc → R)).symm p.2 (K1.xAct R (Pi.single u 1)) v,
     fun u v ↦ K2.yAct R (p.1 u) v - (finLinEquiv R K1.dimSrc (Fin K2.dimSrc → R)).symm p.2 (K1.yAct R (Pi.single u 1)) v)
  map_add' p q := Prod.ext
    (funext fun u ↦ funext fun v ↦ by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, LinearMap.add_apply]; abel)
    (funext fun u ↦ funext fun v ↦ by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, LinearMap.add_apply]; abel)
  map_smul' c p := Prod.ext
    (funext fun u ↦ funext fun v ↦ by simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)
    (funext fun u ↦ funext fun v ↦ by simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)

/-- Universal Kronecker `RHom` 2-term complex in degrees `K2.deg - K1.deg` and `K2.deg - K1.deg + 1`. -/
abbrev kronRHomComplex (K1 K2 : KronKind) : GradedComplex R :=
  SDR.twoTermComplex (R := R) (K2.deg - K1.deg) (kronRHomOp R K1 K2)

/-- Split `kronRHomOp (.poly a) (.poly b)` for `a ≥ 1`: eliminating `fSrc` against `(α, β(a - 1))`
leaves `fTgt : Fin a → Fin b → R --(diagSurjOp (a - 1) b)--> Fin (a - 1) → Fin (b + 1) → R`! -/
def kronRHomPolyPolyElim (a' b : ℕ) :
    GradedIso (kronRHomComplex R (.poly (a' + 1)) (.poly b))
      ((SDR.twoTermComplex (R := R) 0 (diagSurjOp R R a' b)).twist
        (SDR.twoTermComplex (R := R) 0 (LinearEquiv.refl R (Fin (a' + 2) → Fin (b + 1) → R)).toLinearMap)
        (fun _ ↦ 0) (fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, add_zero])) := by
  let a := a' + 1
  let e0 : ((Fin a → Fin b → R) × (Fin (a + 1) → Fin (b + 1) → R)) ≃ₗ[R]
      ((Fin a → Fin b → R) × (Fin (a + 1) → Fin (b + 1) → R)) :=
    { toFun := fun ⟨f0, f1⟩ ↦
        (f0, fun k v ↦ if hk : k.1 < a then polyMulX R b (f0 ⟨k.1, hk⟩) v - f1 k v
          else polyMulY R b (f0 ⟨a', by omega⟩) v - f1 k v)
      invFun := fun ⟨f0, g1⟩ ↦
        (f0, fun k v ↦ if hk : k.1 < a then polyMulX R b (f0 ⟨k.1, hk⟩) v - g1 k v
          else polyMulY R b (f0 ⟨a', by omega⟩) v - g1 k v)
      left_inv := fun ⟨f0, f1⟩ ↦ Prod.ext rfl (funext fun k ↦ funext fun v ↦ by dsimp only; split_ifs <;> abel)
      right_inv := fun ⟨f0, g1⟩ ↦ Prod.ext rfl (funext fun k ↦ funext fun v ↦ by dsimp only; split_ifs <;> abel)
      map_add' := fun _ _ ↦ Prod.ext rfl (funext fun k ↦ funext fun v ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; split_ifs <;> (simp only [map_add, Pi.add_apply]; abel))
      map_smul' := fun _ _ ↦ Prod.ext rfl (funext fun k ↦ funext fun v ↦ by
        simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
        split_ifs <;> (simp only [map_smul, Pi.smul_apply, smul_eq_mul]; ring)) }
  let e1 : ((Fin a → Fin (b + 1) → R) × (Fin a → Fin (b + 1) → R)) ≃ₗ[R]
      ((Fin a' → Fin (b + 1) → R) × (Fin (a + 1) → Fin (b + 1) → R)) :=
    { toFun := fun ⟨α, β⟩ ↦
        (fun r v ↦ β r.castSucc v - α r.succ v,
         fun k v ↦ if hk : k.1 < a then α ⟨k.1, hk⟩ v else β ⟨a', by omega⟩ v)
      invFun := fun ⟨γ, g1⟩ ↦
        (fun k v ↦ g1 k.castSucc v,
         fun k v ↦ if hk : k.1 < a' then γ ⟨k.1, hk⟩ v + g1 k.succ v else g1 (Fin.last a) v)
      left_inv := fun ⟨α, β⟩ ↦ Prod.ext
        (funext fun k ↦ funext fun v ↦ by dsimp only; simp [k.2])
        (funext fun k ↦ funext fun v ↦ by
          dsimp only
          by_cases hk : k.1 < a'
          · have h1 : k.succ.1 < a := by simp only [Fin.val_succ]; omega
            rw [dif_tK hk, dif_tK h1]
            have h2 : (⟨k.1, hk⟩ : Fin a').castSucc = k := Fin.ext rfl
            have h3 : (⟨k.1, hk⟩ : Fin a').succ = ⟨k.succ.1, h1⟩ := Fin.ext (by simp)
            rw [h2, h3]; abel
          · have h1 : ¬ ((Fin.last a).1 < a) := by simp
            have hk' : k = ⟨a', by omega⟩ := Fin.ext (by have := k.2; dsimp; omega)
            rw [dif_fK hk, dif_fK h1, hk'])
      right_inv := fun ⟨γ, g1⟩ ↦ Prod.ext
        (funext fun r ↦ funext fun v ↦ by dsimp only; simp [r.2])
        (funext fun k ↦ funext fun v ↦ by
          dsimp only
          by_cases hk : k.1 < a
          · rw [dif_tK hk]; rfl
          · have hna : ¬ (a' < a') := by omega
            have hk' : k = Fin.last a := Fin.ext (by have := k.2; simp; omega)
            rw [dif_fK hk, dif_fK hna, hk'])
      map_add' := fun _ _ ↦ Prod.ext
        (funext fun _ ↦ funext fun _ ↦ by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; abel)
        (funext fun _ ↦ funext fun _ ↦ by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; split_ifs <;> abel)
      map_smul' := fun _ _ ↦ Prod.ext
        (funext fun _ ↦ funext fun _ ↦ by simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; ring)
        (funext fun _ ↦ funext fun _ ↦ by simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring) }
  have hcomm : ∀ p, e1 (kronRHomOp R (.poly a) (.poly b) p) =
      (diagSurjOp R R a' b (e0 p).1, (e0 p).2) := fun ⟨f0, f1⟩ ↦ by
    refine Prod.ext (funext fun r ↦ funext fun v ↦ ?_) (funext fun k ↦ funext fun v ↦ ?_)
    · change (polyMulY R b (f0 r.castSucc) v -
          (finLinEquiv R (a + 1) (Fin (b + 1) → R)).symm f1 (polyMulY R a (Pi.single r.castSucc 1)) v) -
        (polyMulX R b (f0 r.succ) v -
          (finLinEquiv R (a + 1) (Fin (b + 1) → R)).symm f1 (polyMulX R a (Pi.single r.succ 1)) v) =
        diagSurjOp R R a' b f0 r v
      rw [polyMulX_single, polyMulY_single, finLinEquiv_symm_single, finLinEquiv_symm_single]
      have heq : r.castSucc.succ = r.succ.castSucc := Fin.ext rfl
      rw [heq]
      dsimp only [polyMulX, polyMulY, diagSurjOp, mkLM, LinearMap.coe_mk, AddHom.coe_mk]; abel
    · have ha' : a' < a := by dsimp [a]; omega
      change (if hk : k.1 < a then
          polyMulX R b (f0 ⟨k.1, hk⟩) v -
            (finLinEquiv R (a + 1) (Fin (b + 1) → R)).symm f1 (polyMulX R a (Pi.single ⟨k.1, hk⟩ 1)) v
        else
          polyMulY R b (f0 ⟨a', ha'⟩) v -
            (finLinEquiv R (a + 1) (Fin (b + 1) → R)).symm f1 (polyMulY R a (Pi.single ⟨a', ha'⟩ 1)) v) =
        if hk : k.1 < a then polyMulX R b (f0 ⟨k.1, hk⟩) v - f1 k v
        else polyMulY R b (f0 ⟨a', ha'⟩) v - f1 k v
      by_cases hk : k.1 < a
      · rw [dif_tK hk, dif_tK hk, polyMulX_single, finLinEquiv_symm_single]; rfl
      · rw [dif_fK hk, dif_fK hk, polyMulY_single, finLinEquiv_symm_single]
        have heq : (⟨a', ha'⟩ : Fin a).succ = k := Fin.ext (by have := k.2; simp [a]; omega)
        rw [heq]
  exact
    { e := fun s ↦
        { toFun := fun ⟨u, v⟩ ↦
            ((fun h ↦ (e0 (u h)).1, fun h ↦ (e1 (v h)).1),
             (fun h ↦ (e0 (u h)).2, fun h ↦ (e1 (v h)).2))
          invFun := fun ⟨⟨u1, v1⟩, ⟨u2, v2⟩⟩ ↦
            (fun h ↦ e0.symm (u1 h, u2 h), fun h ↦ e1.symm (v1 h, v2 h))
          left_inv := fun ⟨u, v⟩ ↦ Prod.ext (funext fun h ↦ e0.symm_apply_apply (u h))
            (funext fun h ↦ e1.symm_apply_apply (v h))
          right_inv := fun ⟨⟨u1, v1⟩, ⟨u2, v2⟩⟩ ↦ Prod.ext
            (Prod.ext (funext fun h ↦ congrArg Prod.fst (e0.apply_symm_apply (u1 h, u2 h)))
              (funext fun h ↦ congrArg Prod.fst (e1.apply_symm_apply (v1 h, v2 h))))
            (Prod.ext (funext fun h ↦ congrArg Prod.snd (e0.apply_symm_apply (u1 h, u2 h)))
              (funext fun h ↦ congrArg Prod.snd (e1.apply_symm_apply (v1 h, v2 h))))
          map_add' := fun _ _ ↦ Prod.ext
            (Prod.ext (funext fun _ ↦ congrArg Prod.fst (map_add e0 _ _)) (funext fun _ ↦ congrArg Prod.fst (map_add e1 _ _)))
            (Prod.ext (funext fun _ ↦ congrArg Prod.snd (map_add e0 _ _)) (funext fun _ ↦ congrArg Prod.snd (map_add e1 _ _)))
          map_smul' := fun c _ ↦ Prod.ext
            (Prod.ext (funext fun _ ↦ congrArg Prod.fst (map_smul e0 c _)) (funext fun _ ↦ congrArg Prod.fst (map_smul e1 c _)))
            (Prod.ext (funext fun _ ↦ congrArg Prod.snd (map_smul e0 c _)) (funext fun _ ↦ congrArg Prod.snd (map_smul e1 c _))) }
      comm := fun s ⟨u, v⟩ ↦ by
        refine Prod.ext (Prod.ext (funext fun _ ↦ by change 0 + 0 = (e0 0).1; rw [add_zero, map_zero]; rfl) (funext fun h ↦ ?_))
          (Prod.ext (funext fun _ ↦ by change 0 = (e0 0).2; rw [map_zero]; rfl) (funext fun h ↦ ?_))
        · have hs : s = (KronKind.poly b).deg - (KronKind.poly a).deg := by
            have := h.down; dsimp [KronKind.deg]; omega
          change diagSurjOp R R a' b (e0 (u ⟨hs⟩)).1 + 0 =
            (e1 (kronRHomOp R (.poly a) (.poly b) (u ⟨hs⟩))).1
          rw [hcomm, add_zero]
        · have hs : s = (KronKind.poly b).deg - (KronKind.poly a).deg := by
            have := h.down; dsimp [KronKind.deg]; omega
          change (e0 (u ⟨hs⟩)).2 =
            (e1 (kronRHomOp R (.poly a) (.poly b) (u ⟨hs⟩))).2
          rw [hcomm] }

/-- Split `kronRHomOp (.dual m) (.dual (n' + 1))`: eliminating `fTgt` against `(α, β(·, n'))`
leaves `fSrc : Fin m → Fin (n' + 1) → R --(transpose ∘ diagSurjOp n' m ∘ transpose)--> Fin (m + 1) → Fin n' → R`! -/
def kronRHomDualDualElim (m n' : ℕ) :
    GradedIso (kronRHomComplex R (.dual m) (.dual (n' + 1)))
      ((SDR.twoTermComplex (R := R) 0 (diagSurjOp R R n' m)).twist
        (SDR.twoTermComplex (R := R) 0 (LinearEquiv.refl R (Fin (m + 1) → Fin (n' + 2) → R)).toLinearMap)
        (fun _ ↦ 0) (fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, add_zero])) := by
  let n := n' + 1
  let e0 : ((Fin (m + 1) → Fin (n + 1) → R) × (Fin m → Fin n → R)) ≃ₗ[R]
      ((Fin (n' + 1) → Fin m → R) × (Fin (m + 1) → Fin (n + 1) → R)) :=
    { toFun := fun ⟨f0, f1⟩ ↦
        (fun v u ↦ f1 u v,
         fun u v ↦ if hv : v.1 < n then f0 u v - (if hu : u.1 < m then f1 ⟨u.1, hu⟩ ⟨v.1, hv⟩ else 0)
           else f0 u v - (if hu : 0 < u.1 then f1 ⟨u.1 - 1, by omega⟩ ⟨n', by omega⟩ else 0))
      invFun := fun ⟨f1T, g0⟩ ↦
        (fun u v ↦ if hv : v.1 < n then g0 u v + (if hu : u.1 < m then f1T ⟨v.1, hv⟩ ⟨u.1, hu⟩ else 0)
           else g0 u v + (if hu : 0 < u.1 then f1T ⟨n', by omega⟩ ⟨u.1 - 1, by omega⟩ else 0),
         fun u v ↦ f1T v u)
      left_inv := fun ⟨f0, f1⟩ ↦ Prod.ext (funext fun u ↦ funext fun v ↦ by dsimp only; split_ifs <;> abel) rfl
      right_inv := fun ⟨f1T, g0⟩ ↦ Prod.ext rfl (funext fun u ↦ funext fun v ↦ by dsimp only; split_ifs <;> abel)
      map_add' := fun _ _ ↦ Prod.ext rfl (funext fun u ↦ funext fun v ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; split_ifs <;> abel)
      map_smul' := fun _ _ ↦ Prod.ext rfl (funext fun u ↦ funext fun v ↦ by
        simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
        split_ifs <;> ring) }
  let e1 : ((Fin (m + 1) → Fin n → R) × (Fin (m + 1) → Fin n → R)) ≃ₗ[R]
      ((Fin n' → Fin (m + 1) → R) × (Fin (m + 1) → Fin (n + 1) → R)) :=
    { toFun := fun ⟨α, β⟩ ↦
        (fun v u ↦ α u v.succ - β u v.castSucc,
         fun u v ↦ if hv : v.1 < n then α u ⟨v.1, hv⟩ else β u ⟨n', by omega⟩)
      invFun := fun ⟨γ, g0⟩ ↦
        (fun u v ↦ g0 u v.castSucc,
         fun u v ↦ if hv : v.1 < n' then g0 u v.succ - γ ⟨v.1, hv⟩ u else g0 u (Fin.last n))
      left_inv := fun ⟨α, β⟩ ↦ Prod.ext
        (funext fun u ↦ funext fun v ↦ by dsimp only; simp [v.2])
        (funext fun u ↦ funext fun v ↦ by
          dsimp only
          by_cases hv : v.1 < n'
          · have h1 : v.succ.1 < n := by simp only [Fin.val_succ]; omega
            rw [dif_tK hv, dif_tK h1]
            have h2 : (⟨v.1, hv⟩ : Fin n').castSucc = v := Fin.ext rfl
            have h3 : (⟨v.1, hv⟩ : Fin n').succ = ⟨v.succ.1, h1⟩ := Fin.ext (by simp)
            rw [h2, h3]; abel
          · have h1 : ¬ ((Fin.last n).1 < n) := by simp
            have hv' : v = ⟨n', by omega⟩ := Fin.ext (by have := v.2; dsimp; omega)
            rw [dif_fK hv, dif_fK h1, hv'])
      right_inv := fun ⟨γ, g0⟩ ↦ Prod.ext
        (funext fun v ↦ funext fun u ↦ by dsimp only; simp [v.2])
        (funext fun u ↦ funext fun v ↦ by
          dsimp only
          by_cases hv : v.1 < n
          · rw [dif_tK hv]; rfl
          · have hnn : ¬ (n' < n') := by omega
            have hv' : v = Fin.last n := Fin.ext (by have := v.2; simp; omega)
            rw [dif_fK hv, dif_fK hnn, hv'])
      map_add' := fun _ _ ↦ Prod.ext
        (funext fun _ ↦ funext fun _ ↦ by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; abel)
        (funext fun _ ↦ funext fun _ ↦ by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; split_ifs <;> abel)
      map_smul' := fun _ _ ↦ Prod.ext
        (funext fun _ ↦ funext fun _ ↦ by simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; ring)
        (funext fun _ ↦ funext fun _ ↦ by simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring) }
  have hcomm : ∀ p, e1 (kronRHomOp R (.dual m) (.dual n) p) =
      (diagSurjOp R R n' m (e0 p).1, (e0 p).2) := fun ⟨f0, f1⟩ ↦ by
    refine Prod.ext (funext fun v ↦ funext fun u ↦ ?_) (funext fun u ↦ funext fun v ↦ ?_)
    · have hu2 : u.1 < m + 1 := u.2
      have hdm : (KronKind.dual m).dimSrc = m := rfl
      change (dualMulX R n (f0 u) v.succ -
          (finLinEquiv R m (Fin n → R)).symm f1 (dualMulX R m (Pi.single u 1)) v.succ) -
        (dualMulY R n (f0 u) v.castSucc -
          (finLinEquiv R m (Fin n → R)).symm f1 (dualMulY R m (Pi.single u 1)) v.castSucc) =
        diagSurjOp R R n' m (fun w r ↦ f1 r w) v u
      rw [dualMulX_single, dualMulY_single]
      have h1 : (finLinEquiv R m (Fin n → R)).symm f1 (if hu : u.1 < m then Pi.single ⟨u.1, hu⟩ 1 else 0) v.succ =
          if hu : u.1 < m then f1 ⟨u.1, hu⟩ v.succ else 0 := by
        by_cases hu : u.1 < m
        · rw [dif_tK hu, dif_tK hu, finLinEquiv_symm_single]
        · rw [dif_fK hu, dif_fK hu, map_zero]; rfl
      have h2 : (finLinEquiv R m (Fin n → R)).symm f1 (if hu : 0 < u.1 then Pi.single ⟨u.1 - 1, by omega⟩ 1 else 0) v.castSucc =
          if hu : 0 < u.1 then f1 ⟨u.1 - 1, by omega⟩ v.castSucc else 0 := by
        by_cases hu : 0 < u.1
        · rw [dif_tK hu, dif_tK hu, finLinEquiv_symm_single]
        · rw [dif_fK hu, dif_fK hu, map_zero]; rfl
      rw [h1, h2]
      dsimp only [dualMulX, dualMulY, diagSurjOp, LinearMap.coe_mk, AddHom.coe_mk]
      have heq : v.succ.castSucc = v.castSucc.succ := Fin.ext rfl
      rw [heq]; abel
    · have hu2 : u.1 < m + 1 := u.2
      have hdm : (KronKind.dual m).dimSrc = m := rfl
      have hn' : n' < n := by dsimp [n]; omega
      change (if hv : v.1 < n then
          dualMulX R n (f0 u) ⟨v.1, hv⟩ -
            (finLinEquiv R m (Fin n → R)).symm f1 (dualMulX R m (Pi.single u 1)) ⟨v.1, hv⟩
        else
          dualMulY R n (f0 u) ⟨n', hn'⟩ -
            (finLinEquiv R m (Fin n → R)).symm f1 (dualMulY R m (Pi.single u 1)) ⟨n', hn'⟩) =
        if hv : v.1 < n then f0 u v - (if hu : u.1 < m then f1 ⟨u.1, hu⟩ ⟨v.1, hv⟩ else 0)
        else f0 u v - (if hu : 0 < u.1 then f1 ⟨u.1 - 1, by omega⟩ ⟨n', hn'⟩ else 0)
      by_cases hv : v.1 < n
      · rw [dif_tK hv, dif_tK hv, dualMulX_single]
        dsimp only [dualMulX, LinearMap.coe_mk, AddHom.coe_mk]
        by_cases hu : u.1 < m
        · rw [dif_tK hu, dif_tK hu, finLinEquiv_symm_single]; rfl
        · rw [dif_fK hu, dif_fK hu, map_zero]; rfl
      · rw [dif_fK hv, dif_fK hv, dualMulY_single]
        dsimp only [dualMulY, LinearMap.coe_mk, AddHom.coe_mk]
        have hv' : (⟨n', hn'⟩ : Fin n).succ = v := Fin.ext (by have := v.2; simp [n]; omega)
        rw [hv']
        by_cases hu : 0 < u.1
        · rw [dif_tK hu, dif_tK hu, finLinEquiv_symm_single]
        · rw [dif_fK hu, dif_fK hu, map_zero]; rfl
  exact
    { e := fun s ↦
        { toFun := fun ⟨u, v⟩ ↦
            ((fun h ↦ (e0 (u h)).1, fun h ↦ (e1 (v h)).1),
             (fun h ↦ (e0 (u h)).2, fun h ↦ (e1 (v h)).2))
          invFun := fun ⟨⟨u1, v1⟩, ⟨u2, v2⟩⟩ ↦
            (fun h ↦ e0.symm (u1 h, u2 h), fun h ↦ e1.symm (v1 h, v2 h))
          left_inv := fun ⟨u, v⟩ ↦ Prod.ext (funext fun h ↦ e0.symm_apply_apply (u h))
            (funext fun h ↦ e1.symm_apply_apply (v h))
          right_inv := fun ⟨⟨u1, v1⟩, ⟨u2, v2⟩⟩ ↦ Prod.ext
            (Prod.ext (funext fun h ↦ congrArg Prod.fst (e0.apply_symm_apply (u1 h, u2 h)))
              (funext fun h ↦ congrArg Prod.fst (e1.apply_symm_apply (v1 h, v2 h))))
            (Prod.ext (funext fun h ↦ congrArg Prod.snd (e0.apply_symm_apply (u1 h, u2 h)))
              (funext fun h ↦ congrArg Prod.snd (e1.apply_symm_apply (v1 h, v2 h))))
          map_add' := fun _ _ ↦ Prod.ext
            (Prod.ext (funext fun _ ↦ congrArg Prod.fst (map_add e0 _ _)) (funext fun _ ↦ congrArg Prod.fst (map_add e1 _ _)))
            (Prod.ext (funext fun _ ↦ congrArg Prod.snd (map_add e0 _ _)) (funext fun _ ↦ congrArg Prod.snd (map_add e1 _ _)))
          map_smul' := fun c _ ↦ Prod.ext
            (Prod.ext (funext fun _ ↦ congrArg Prod.fst (map_smul e0 c _)) (funext fun _ ↦ congrArg Prod.fst (map_smul e1 c _)))
            (Prod.ext (funext fun _ ↦ congrArg Prod.snd (map_smul e0 c _)) (funext fun _ ↦ congrArg Prod.snd (map_smul e1 c _))) }
      comm := fun s ⟨u, v⟩ ↦ by
        refine Prod.ext (Prod.ext (funext fun _ ↦ by change 0 + 0 = (e0 0).1; rw [add_zero, map_zero]; rfl) (funext fun h ↦ ?_))
          (Prod.ext (funext fun _ ↦ by change 0 = (e0 0).2; rw [map_zero]; rfl) (funext fun h ↦ ?_))
        · have hs : s = (KronKind.dual n).deg - (KronKind.dual m).deg := by
            have := h.down; dsimp [KronKind.deg]; omega
          change diagSurjOp R R n' m (e0 (u ⟨hs⟩)).1 + 0 =
            (e1 (kronRHomOp R (.dual m) (.dual n) (u ⟨hs⟩))).1
          rw [hcomm, add_zero]
        · have hs : s = (KronKind.dual n).deg - (KronKind.dual m).deg := by
            have := h.down; dsimp [KronKind.deg]; omega
          change (e0 (u ⟨hs⟩)).2 =
            (e1 (kronRHomOp R (.dual m) (.dual n) (u ⟨hs⟩))).2
          rw [hcomm] }

/-- Split `kronRHomOp (.poly a) (.dual (n' + 1))` (in degrees `1, 2`): eliminating `fTgt` against
`(α, β(·, n'))` leaves `fSrc : Fin (a + 1) → Fin (n' + 1) → R --(antiDiagSurjOp a n')--> Fin a → Fin n' → R`! -/
def kronRHomPolyDualElim (a n' : ℕ) :
    GradedIso (kronRHomComplex R (.poly a) (.dual (n' + 1)))
      ((SDR.twoTermComplex (R := R) 1 (antiDiagSurjOp R R a n')).twist
        (SDR.twoTermComplex (R := R) 1 (LinearEquiv.refl R (Fin a → Fin (n' + 2) → R)).toLinearMap)
        (fun _ ↦ 0) (fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, add_zero])) := by
  let n := n' + 1
  let e0 : ((Fin a → Fin (n + 1) → R) × (Fin (a + 1) → Fin n → R)) ≃ₗ[R]
      ((Fin (a + 1) → Fin n → R) × (Fin a → Fin (n + 1) → R)) :=
    { toFun := fun ⟨f0, f1⟩ ↦
        (f1, fun u v ↦ if hv : v.1 < n then f0 u v - f1 u.castSucc ⟨v.1, hv⟩
          else f0 u v - f1 u.succ ⟨n', by omega⟩)
      invFun := fun ⟨f1, g0⟩ ↦
        (fun u v ↦ if hv : v.1 < n then g0 u v + f1 u.castSucc ⟨v.1, hv⟩
          else g0 u v + f1 u.succ ⟨n', by omega⟩, f1)
      left_inv := fun ⟨f0, f1⟩ ↦ Prod.ext (funext fun u ↦ funext fun v ↦ by dsimp only; split_ifs <;> abel) rfl
      right_inv := fun ⟨f1, g0⟩ ↦ Prod.ext rfl (funext fun u ↦ funext fun v ↦ by dsimp only; split_ifs <;> abel)
      map_add' := fun _ _ ↦ Prod.ext rfl (funext fun u ↦ funext fun v ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; split_ifs <;> abel)
      map_smul' := fun _ _ ↦ Prod.ext rfl (funext fun u ↦ funext fun v ↦ by
        simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
        split_ifs <;> ring) }
  let e1 : ((Fin a → Fin n → R) × (Fin a → Fin n → R)) ≃ₗ[R]
      ((Fin a → Fin n' → R) × (Fin a → Fin (n + 1) → R)) :=
    { toFun := fun ⟨α, β⟩ ↦
        (fun u v ↦ α u v.succ - β u v.castSucc,
         fun u v ↦ if hv : v.1 < n then α u ⟨v.1, hv⟩ else β u ⟨n', by omega⟩)
      invFun := fun ⟨γ, g0⟩ ↦
        (fun u v ↦ g0 u v.castSucc,
         fun u v ↦ if hv : v.1 < n' then g0 u v.succ - γ u ⟨v.1, hv⟩ else g0 u (Fin.last n))
      left_inv := fun ⟨α, β⟩ ↦ Prod.ext
        (funext fun u ↦ funext fun v ↦ by dsimp only; simp [v.2])
        (funext fun u ↦ funext fun v ↦ by
          dsimp only
          by_cases hv : v.1 < n'
          · have h1 : v.succ.1 < n := by simp only [Fin.val_succ]; omega
            rw [dif_tK hv, dif_tK h1]
            have h2 : (⟨v.1, hv⟩ : Fin n').castSucc = v := Fin.ext rfl
            have h3 : (⟨v.1, hv⟩ : Fin n').succ = ⟨v.succ.1, h1⟩ := Fin.ext (by simp)
            rw [h2, h3]; abel
          · have h1 : ¬ ((Fin.last n).1 < n) := by simp
            have hv' : v = ⟨n', by omega⟩ := Fin.ext (by have := v.2; dsimp; omega)
            rw [dif_fK hv, dif_fK h1, hv'])
      right_inv := fun ⟨γ, g0⟩ ↦ Prod.ext
        (funext fun u ↦ funext fun v ↦ by dsimp only; simp [v.2])
        (funext fun u ↦ funext fun v ↦ by
          dsimp only
          by_cases hv : v.1 < n
          · rw [dif_tK hv]; rfl
          · have hnn : ¬ (n' < n') := by omega
            have hv' : v = Fin.last n := Fin.ext (by have := v.2; simp; omega)
            rw [dif_fK hv, dif_fK hnn, hv'])
      map_add' := fun _ _ ↦ Prod.ext
        (funext fun _ ↦ funext fun _ ↦ by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; abel)
        (funext fun _ ↦ funext fun _ ↦ by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; split_ifs <;> abel)
      map_smul' := fun _ _ ↦ Prod.ext
        (funext fun _ ↦ funext fun _ ↦ by simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; ring)
        (funext fun _ ↦ funext fun _ ↦ by simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring) }
  have hcomm : ∀ p, e1 (kronRHomOp R (.poly a) (.dual n) p) =
      (antiDiagSurjOp R R a n' (e0 p).1, (e0 p).2) := fun ⟨f0, f1⟩ ↦ by
    refine Prod.ext (funext fun u ↦ funext fun v ↦ ?_) (funext fun u ↦ funext fun v ↦ ?_)
    · change (dualMulX R n (f0 u) v.succ -
          (finLinEquiv R (a + 1) (Fin n → R)).symm f1 (polyMulX R a (Pi.single u 1)) v.succ) -
        (dualMulY R n (f0 u) v.castSucc -
          (finLinEquiv R (a + 1) (Fin n → R)).symm f1 (polyMulY R a (Pi.single u 1)) v.castSucc) =
        antiDiagSurjOp R R a n' f1 u v
      rw [polyMulX_single, polyMulY_single, finLinEquiv_symm_single, finLinEquiv_symm_single]
      dsimp only [dualMulX, dualMulY, antiDiagSurjOp, LinearMap.coe_mk, AddHom.coe_mk]
      have heq : v.castSucc.succ = v.succ.castSucc := Fin.ext rfl
      rw [heq]; abel
    · have hn' : n' < n := by dsimp [n]; omega
      change (if hv : v.1 < n then
          dualMulX R n (f0 u) ⟨v.1, hv⟩ -
            (finLinEquiv R (a + 1) (Fin n → R)).symm f1 (polyMulX R a (Pi.single u 1)) ⟨v.1, hv⟩
        else
          dualMulY R n (f0 u) ⟨n', hn'⟩ -
            (finLinEquiv R (a + 1) (Fin n → R)).symm f1 (polyMulY R a (Pi.single u 1)) ⟨n', hn'⟩) =
        if hv : v.1 < n then f0 u v - f1 u.castSucc ⟨v.1, hv⟩ else f0 u v - f1 u.succ ⟨n', hn'⟩
      by_cases hv : v.1 < n
      · rw [dif_tK hv, dif_tK hv, polyMulX_single, finLinEquiv_symm_single]; rfl
      · rw [dif_fK hv, dif_fK hv, polyMulY_single, finLinEquiv_symm_single]
        dsimp only [dualMulY, LinearMap.coe_mk, AddHom.coe_mk]
        have hv' : (⟨n', hn'⟩ : Fin n).succ = v := Fin.ext (by have := v.2; simp [n]; omega)
        rw [hv']
  exact
    { e := fun s ↦
        { toFun := fun ⟨u, v⟩ ↦
            ((fun h ↦ (e0 (u h)).1, fun h ↦ (e1 (v h)).1),
             (fun h ↦ (e0 (u h)).2, fun h ↦ (e1 (v h)).2))
          invFun := fun ⟨⟨u1, v1⟩, ⟨u2, v2⟩⟩ ↦
            (fun h ↦ e0.symm (u1 h, u2 h), fun h ↦ e1.symm (v1 h, v2 h))
          left_inv := fun ⟨u, v⟩ ↦ Prod.ext (funext fun h ↦ e0.symm_apply_apply (u h))
            (funext fun h ↦ e1.symm_apply_apply (v h))
          right_inv := fun ⟨⟨u1, v1⟩, ⟨u2, v2⟩⟩ ↦ Prod.ext
            (Prod.ext (funext fun h ↦ congrArg Prod.fst (e0.apply_symm_apply (u1 h, u2 h)))
              (funext fun h ↦ congrArg Prod.fst (e1.apply_symm_apply (v1 h, v2 h))))
            (Prod.ext (funext fun h ↦ congrArg Prod.snd (e0.apply_symm_apply (u1 h, u2 h)))
              (funext fun h ↦ congrArg Prod.snd (e1.apply_symm_apply (v1 h, v2 h))))
          map_add' := fun _ _ ↦ Prod.ext
            (Prod.ext (funext fun _ ↦ congrArg Prod.fst (map_add e0 _ _)) (funext fun _ ↦ congrArg Prod.fst (map_add e1 _ _)))
            (Prod.ext (funext fun _ ↦ congrArg Prod.snd (map_add e0 _ _)) (funext fun _ ↦ congrArg Prod.snd (map_add e1 _ _)))
          map_smul' := fun c _ ↦ Prod.ext
            (Prod.ext (funext fun _ ↦ congrArg Prod.fst (map_smul e0 c _)) (funext fun _ ↦ congrArg Prod.fst (map_smul e1 c _)))
            (Prod.ext (funext fun _ ↦ congrArg Prod.snd (map_smul e0 c _)) (funext fun _ ↦ congrArg Prod.snd (map_smul e1 c _))) }
      comm := fun s ⟨u, v⟩ ↦ by
        refine Prod.ext (Prod.ext (funext fun _ ↦ by change 0 + 0 = (e0 0).1; rw [add_zero, map_zero]; rfl) (funext fun h ↦ ?_))
          (Prod.ext (funext fun _ ↦ by change 0 = (e0 0).2; rw [map_zero]; rfl) (funext fun h ↦ ?_))
        · have hs : s = (KronKind.dual n).deg - (KronKind.poly a).deg := by
            have := h.down; dsimp [KronKind.deg]; omega
          change antiDiagSurjOp R R a n' (e0 (u ⟨hs⟩)).1 + 0 =
            (e1 (kronRHomOp R (.poly a) (.dual n) (u ⟨hs⟩))).1
          rw [hcomm, add_zero]
        · have hs : s = (KronKind.dual n).deg - (KronKind.poly a).deg := by
            have := h.down; dsimp [KronKind.deg]; omega
          change (e0 (u ⟨hs⟩)).2 =
            (e1 (kronRHomOp R (.poly a) (.dual n) (u ⟨hs⟩))).2
          rw [hcomm] }

/-- Split `kronRHomOp (.dual m) (.poly b)` (in degrees `-1, 0`) directly onto
`singleComplex 0 (Fin (m + b + 2) → R)` via `diagInjSDR`. -/
def kronRHomDualPolySDR (m b : ℕ) :
    SDR (kronRHomComplex R (.dual m) (.poly b))
      (SDR.singleComplex (R := R) 0 (Fin (m + b + 2) → R)) := by
  let H := Fin (m + b + 2) → R
  let e0 : ((Fin (m + 1) → Fin b → R) × (Fin m → Fin (b + 1) → R)) ≃ₗ[R]
      ((Fin m → Fin (b + 1) → R) × (Fin (m + 1) → Fin b → R)) :=
    { toFun := fun p ↦ (p.2, fun u v ↦ p.1 u v - (if hu : u.1 < m then p.2 ⟨u.1, hu⟩ v.castSucc else 0))
      invFun := fun p ↦ (fun u v ↦ p.2 u v + (if hu : u.1 < m then p.1 ⟨u.1, hu⟩ v.castSucc else 0), p.1)
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun _ ↦ funext fun _ ↦ by dsimp only; split_ifs <;> abel) rfl
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (funext fun _ ↦ funext fun _ ↦ by dsimp only; split_ifs <;> abel)
      map_add' := fun _ _ ↦ Prod.ext rfl (funext fun _ ↦ funext fun _ ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; split_ifs <;> abel)
      map_smul' := fun _ _ ↦ Prod.ext rfl (funext fun _ ↦ funext fun _ ↦ by
        simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
        split_ifs <;> ring) }
  let e1 : ((Fin (m + 1) → Fin (b + 1) → R) × (Fin (m + 1) → Fin (b + 1) → R)) ≃ₗ[R]
      ((Fin (m + 1) → Fin (b + 2) → R) × (Fin (m + 1) → Fin b → R)) :=
    { toFun := fun p ↦
        (fun u v ↦ if hv : v.1 < b + 1 then
            (if h0 : 0 < v.1 then p.1 u ⟨v.1 - 1, by omega⟩ else 0) - p.2 u ⟨v.1, hv⟩
          else p.1 u (Fin.last b),
         fun u v ↦ p.1 u v.castSucc)
      invFun := fun p ↦
        (fun u v ↦ if hv : v.1 < b then p.2 u ⟨v.1, hv⟩ else p.1 u (Fin.last (b + 1)),
         fun u v ↦ (if h0 : 0 < v.1 then p.2 u ⟨v.1 - 1, by omega⟩ else 0) - p.1 u v.castSucc)
      left_inv := fun ⟨α, β⟩ ↦ Prod.ext
        (funext fun u ↦ funext fun v ↦ by
          dsimp only
          by_cases hv : v.1 < b
          · rw [dif_tK hv]; rfl
          · have hnb : ¬ ((Fin.last (b + 1)).1 < b + 1) := by simp
            have hv' : v = Fin.last b := Fin.ext (by have := v.2; simp; omega)
            rw [dif_fK hv, dif_fK hnb, hv'])
        (funext fun u ↦ funext fun v ↦ by
          dsimp only
          have hv : v.castSucc.1 < b + 1 := v.2
          rw [dif_tK hv]
          simp only [Fin.val_castSucc]
          have hv0 : (⟨v.1, hv⟩ : Fin (b + 1)) = v := Fin.ext rfl
          rw [hv0]
          by_cases h0 : 0 < v.1
          · rw [dif_tK h0, dif_tK h0]
            have h1 : (⟨v.1 - 1, by omega⟩ : Fin b).castSucc = ⟨v.1 - 1, by omega⟩ := Fin.ext rfl
            rw [h1]; abel
          · rw [dif_fK h0, dif_fK h0]; abel)
      right_inv := fun ⟨M, g0⟩ ↦ Prod.ext
        (funext fun u ↦ funext fun v ↦ by
          dsimp only
          by_cases hv : v.1 < b + 1
          · rw [dif_tK hv]
            by_cases h0 : 0 < v.1
            · have hlt : v.1 - 1 < b := by omega
              rw [dif_tK h0, dif_tK hlt, dif_tK h0]
              have heq : (⟨v.1, hv⟩ : Fin (b + 1)).castSucc = v := Fin.ext rfl
              rw [heq]; abel
            · rw [dif_fK h0, dif_fK h0]
              have heq : (⟨v.1, hv⟩ : Fin (b + 1)).castSucc = v := Fin.ext rfl
              rw [heq]; abel
          · have hnb : ¬ ((Fin.last b).1 < b) := by simp
            have hv' : v = Fin.last (b + 1) := Fin.ext (by have := v.2; simp; omega)
            rw [dif_fK hv, dif_fK hnb, hv'])
        (funext fun u ↦ funext fun v ↦ by dsimp only; simp [v.2])
      map_add' := fun _ _ ↦ Prod.ext
        (funext fun _ ↦ funext fun _ ↦ by
          simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; split_ifs <;> abel)
        (funext fun _ ↦ funext fun _ ↦ rfl)
      map_smul' := fun _ _ ↦ Prod.ext
        (funext fun _ ↦ funext fun _ ↦ by
          simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
          split_ifs <;> ring)
        (funext fun _ ↦ funext fun _ ↦ rfl) }
  have hcomm : ∀ p, e1 (kronRHomOp R (.dual m) (.poly b) p) =
      (diagInjOp R R m (b + 1) (e0 p).1, (e0 p).2) := fun ⟨f0, f1⟩ ↦ by
    refine Prod.ext (funext fun u ↦ funext fun v ↦ ?_) (funext fun u ↦ funext fun v ↦ ?_)
    · have hu2 : u.1 < m + 1 := u.2
      have hv2 : v.1 < b + 2 := v.2
      have hdm : (KronKind.dual m).dimSrc = m := rfl
      have hdb : (KronKind.poly b).dimSrc = b + 1 := rfl
      have hxval : ∀ w : Fin (b + 1),
          (finLinEquiv R m (Fin (b + 1) → R)).symm f1 (dualMulX R m (Pi.single u 1)) w =
          if hu : u.1 < m then f1 ⟨u.1, hu⟩ w else 0 := fun w ↦ by
        rw [dualMulX_single]; by_cases hu : u.1 < m
        · rw [dif_tK hu, dif_tK hu, finLinEquiv_symm_single]
        · rw [dif_fK hu, dif_fK hu, map_zero]; rfl
      have hyval : ∀ w : Fin (b + 1),
          (finLinEquiv R m (Fin (b + 1) → R)).symm f1 (dualMulY R m (Pi.single u 1)) w =
          if hu : 0 < u.1 then f1 ⟨u.1 - 1, by omega⟩ w else 0 := fun w ↦ by
        rw [dualMulY_single]; by_cases hu : 0 < u.1
        · rw [dif_tK hu, dif_tK hu, finLinEquiv_symm_single]
        · rw [dif_fK hu, dif_fK hu, map_zero]; rfl
      change (if hv : v.1 < b + 1 then
            (if h0 : 0 < v.1 then
              polyMulX R b (f0 u) ⟨v.1 - 1, by omega⟩ -
                (finLinEquiv R m (Fin (b + 1) → R)).symm f1 (dualMulX R m (Pi.single u 1)) ⟨v.1 - 1, by omega⟩
            else 0) -
            (polyMulY R b (f0 u) ⟨v.1, hv⟩ -
              (finLinEquiv R m (Fin (b + 1) → R)).symm f1 (dualMulY R m (Pi.single u 1)) ⟨v.1, hv⟩)
          else
            polyMulX R b (f0 u) (Fin.last b) -
              (finLinEquiv R m (Fin (b + 1) → R)).symm f1 (dualMulX R m (Pi.single u 1)) (Fin.last b)) =
        (if h : 0 < u.1 ∧ v.1 < b + 1 then f1 ⟨u.1 - 1, by omega⟩ ⟨v.1, h.2⟩ else 0) -
        (if h : u.1 < m ∧ 0 < v.1 then f1 ⟨u.1, h.1⟩ ⟨v.1 - 1, by omega⟩ else 0)
      by_cases hv : v.1 < b + 1
      · rw [dif_tK hv, hyval]
        dsimp only [polyMulX, polyMulY, mkLM, LinearMap.coe_mk, AddHom.coe_mk]
        by_cases h0 : 0 < v.1
        · have hlt : v.1 - 1 < b := by omega
          rw [dif_tK h0, hxval, dif_tK hlt, dif_tK h0]
          by_cases hu0 : 0 < u.1 <;> by_cases hum : u.1 < m
          · have hA : 0 < u.1 ∧ v.1 < b + 1 := ⟨hu0, hv⟩
            have hB : u.1 < m ∧ 0 < v.1 := ⟨hum, h0⟩
            rw [dif_tK hu0, dif_tK hum, dif_tK hA, dif_tK hB]; abel
          · have hA : 0 < u.1 ∧ v.1 < b + 1 := ⟨hu0, hv⟩
            have hB : ¬ (u.1 < m ∧ 0 < v.1) := fun hc ↦ hum hc.1
            rw [dif_tK hu0, dif_fK hum, dif_tK hA, dif_fK hB]; abel
          · have hA : ¬ (0 < u.1 ∧ v.1 < b + 1) := fun hc ↦ hu0 hc.1
            have hB : u.1 < m ∧ 0 < v.1 := ⟨hum, h0⟩
            rw [dif_fK hu0, dif_tK hum, dif_fK hA, dif_tK hB]; abel
          · have hA : ¬ (0 < u.1 ∧ v.1 < b + 1) := fun hc ↦ hu0 hc.1
            have hB : ¬ (u.1 < m ∧ 0 < v.1) := fun hc ↦ hum hc.1
            rw [dif_fK hu0, dif_fK hum, dif_fK hA, dif_fK hB]; abel
        · rw [dif_fK h0, dif_fK h0]
          have hB : ¬ (u.1 < m ∧ 0 < v.1) := fun hc ↦ h0 hc.2
          rw [dif_fK hB]
          by_cases hu0 : 0 < u.1
          · have hA : 0 < u.1 ∧ v.1 < b + 1 := ⟨hu0, hv⟩
            rw [dif_tK hu0, dif_tK hA]; abel
          · have hA : ¬ (0 < u.1 ∧ v.1 < b + 1) := fun hc ↦ hu0 hc.1
            rw [dif_fK hu0, dif_fK hA]; abel
      · rw [dif_fK hv, hxval]
        dsimp only [polyMulX, mkLM, LinearMap.coe_mk, AddHom.coe_mk]
        have hnb : ¬ ((Fin.last b).1 < b) := by simp
        have hA : ¬ (0 < u.1 ∧ v.1 < b + 1) := fun hc ↦ hv hc.2
        have hv0 : 0 < v.1 := by omega
        rw [dif_fK hnb, dif_fK hA]
        by_cases hum : u.1 < m
        · have hB : u.1 < m ∧ 0 < v.1 := ⟨hum, hv0⟩
          rw [dif_tK hum, dif_tK hB]
          have heq : (Fin.last b) = (⟨v.1 - 1, by omega⟩ : Fin (b + 1)) :=
            Fin.ext (by simp; omega)
          rw [heq]
        · have hB : ¬ (u.1 < m ∧ 0 < v.1) := fun hc ↦ hum hc.1
          rw [dif_fK hum, dif_fK hB]
    · change polyMulX R b (f0 u) v.castSucc -
          (finLinEquiv R m (Fin (b + 1) → R)).symm f1 (dualMulX R m (Pi.single u 1)) v.castSucc =
        f0 u v - (if hu : u.1 < m then f1 ⟨u.1, hu⟩ v.castSucc else 0)
      rw [dualMulX_single]
      dsimp only [polyMulX, mkLM, LinearMap.coe_mk, AddHom.coe_mk]
      simp only [Fin.val_castSucc, v.2, ↓reduceDIte]
      by_cases hu : u.1 < m
      · rw [dif_tK hu, dif_tK hu, finLinEquiv_symm_single]
      · rw [dif_fK hu, dif_fK hu, map_zero]; rfl
  let iso : GradedIso (kronRHomComplex R (.dual m) (.poly b))
      ((SDR.twoTermComplex (R := R) (-1) (diagInjOp R R m (b + 1))).twist
        (SDR.twoTermComplex (R := R) (-1) (LinearEquiv.refl R (Fin (m + 1) → Fin b → R)).toLinearMap)
        (fun _ ↦ 0) (fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, add_zero])) :=
    { e := fun s ↦
        { toFun := fun ⟨u, v⟩ ↦
            ((fun h ↦ (e0 (u h)).1, fun h ↦ (e1 (v h)).1),
             (fun h ↦ (e0 (u h)).2, fun h ↦ (e1 (v h)).2))
          invFun := fun ⟨⟨u1, v1⟩, ⟨u2, v2⟩⟩ ↦
            (fun h ↦ e0.symm (u1 h, u2 h), fun h ↦ e1.symm (v1 h, v2 h))
          left_inv := fun ⟨u, v⟩ ↦ Prod.ext (funext fun h ↦ e0.symm_apply_apply (u h))
            (funext fun h ↦ e1.symm_apply_apply (v h))
          right_inv := fun ⟨⟨u1, v1⟩, ⟨u2, v2⟩⟩ ↦ Prod.ext
            (Prod.ext (funext fun h ↦ congrArg Prod.fst (e0.apply_symm_apply (u1 h, u2 h)))
              (funext fun h ↦ congrArg Prod.fst (e1.apply_symm_apply (v1 h, v2 h))))
            (Prod.ext (funext fun h ↦ congrArg Prod.snd (e0.apply_symm_apply (u1 h, u2 h)))
              (funext fun h ↦ congrArg Prod.snd (e1.apply_symm_apply (v1 h, v2 h))))
          map_add' := fun _ _ ↦ Prod.ext
            (Prod.ext (funext fun _ ↦ congrArg Prod.fst (map_add e0 _ _)) (funext fun _ ↦ congrArg Prod.fst (map_add e1 _ _)))
            (Prod.ext (funext fun _ ↦ congrArg Prod.snd (map_add e0 _ _)) (funext fun _ ↦ congrArg Prod.snd (map_add e1 _ _)))
          map_smul' := fun c _ ↦ Prod.ext
            (Prod.ext (funext fun _ ↦ congrArg Prod.fst (map_smul e0 c _)) (funext fun _ ↦ congrArg Prod.fst (map_smul e1 c _)))
            (Prod.ext (funext fun _ ↦ congrArg Prod.snd (map_smul e0 c _)) (funext fun _ ↦ congrArg Prod.snd (map_smul e1 c _))) }
      comm := fun s ⟨u, v⟩ ↦ by
        refine Prod.ext (Prod.ext (funext fun _ ↦ by change 0 + 0 = (e0 0).1; rw [add_zero, map_zero]; rfl) (funext fun h ↦ ?_))
          (Prod.ext (funext fun _ ↦ by change 0 = (e0 0).2; rw [map_zero]; rfl) (funext fun h ↦ ?_))
        · have hs : s = (KronKind.poly b).deg - (KronKind.dual m).deg := by
            have := h.down; dsimp [KronKind.deg]; omega
          change diagInjOp R R m (b + 1) (e0 (u ⟨hs⟩)).1 + 0 =
            (e1 (kronRHomOp R (.dual m) (.poly b) (u ⟨hs⟩))).1
          rw [hcomm, add_zero]
        · have hs : s = (KronKind.poly b).deg - (KronKind.dual m).deg := by
            have := h.down; dsimp [KronKind.deg]; omega
          change (e0 (u ⟨hs⟩)).2 =
            (e1 (kronRHomOp R (.dual m) (.poly b) (u ⟨hs⟩))).2
          rw [hcomm] }
  let sA := diagInjSDR R R (-1) m (b + 1)
  let sB := twoTermEquivZeroSDR (-1) (LinearEquiv.refl R (Fin (m + 1) → Fin b → R))
  let sMerge := SDR.mergeZeroRight sA sB (fun _ ↦ 0) (fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, add_zero])
  let eH0 : (Fin (m + (b + 1) + 1) → R) ≃ₗ[R] H := finFunCongr R R (by omega)
  let eH : GradedIso (SDR.singleComplex (R := R) (-1 + 1) (Fin (m + (b + 1) + 1) → R))
      (SDR.singleComplex (R := R) 0 H) :=
    { e := fun _ ↦
        { toFun := fun f h ↦ eH0 (f ⟨by have := h.down; omega⟩)
          invFun := fun g h ↦ eH0.symm (g ⟨by have := h.down; omega⟩)
          left_inv := fun _ ↦ funext fun _ ↦ eH0.symm_apply_apply _
          right_inv := fun _ ↦ funext fun _ ↦ eH0.apply_symm_apply _
          map_add' := fun _ _ ↦ funext fun _ ↦ map_add eH0 _ _
          map_smul' := fun _ _ ↦ funext fun _ ↦ map_smul eH0 _ _ }
      comm := fun _ _ ↦ funext fun _ ↦ (map_zero eH0).symm }
  exact ((SDR.ofIso iso).trans sMerge).trans (SDR.ofIso eH)

/-- Universal SDR for `kronRHomComplex R K1 K2` when `K1.grade ≤ K2.grade`:
retracts onto `singleComplex 0 (Fin ((K2.grade - K1.grade).toNat + 1) → R)`. -/
def kronRHomSDR_le (K1 K2 : KronKind) (hle : K1.grade ≤ K2.grade) :
    SDR (kronRHomComplex R K1 K2)
      (SDR.singleComplex (R := R) 0 (Fin ((K2.grade - K1.grade).toNat + 1) → R)) :=
  match K1, K2, hle with
  | .poly 0, .poly b, _ =>
    let iso : GradedIso (kronRHomComplex R (.poly 0) (.poly b))
        (SDR.singleComplex (R := R) 0 (Fin (b + 1) → R)) :=
      { e := fun _ ↦
          { toFun := fun p h v ↦ (p.1 h).2 0 v
            invFun := fun g ↦ (fun h ↦ (fun u ↦ u.elim0, fun _ v ↦ g h v),
              fun _ ↦ (fun u ↦ u.elim0, fun u ↦ u.elim0))
            left_inv := fun ⟨u, v⟩ ↦ Prod.ext
              (funext fun h ↦ Prod.ext (funext fun r ↦ r.elim0) (funext fun r ↦ by fin_cases r; rfl))
              (funext fun h ↦ Prod.ext (funext fun r ↦ r.elim0) (funext fun r ↦ r.elim0))
            right_inv := fun _ ↦ rfl
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        comm := fun _ _ ↦ rfl }
    (SDR.ofIso iso).trans (SDR.ofIso (singleComplexIso 0 (finFunCongr R R (by dsimp [KronKind.grade]; omega))))
  | .poly (a' + 1), .poly b, hle =>
    have hle' : a' + 1 ≤ b := by dsimp [KronKind.grade] at hle; omega
    have hab : a' ≤ b := by omega
    let sA := diagSurjSDR R R 0 a' b hab
    let sB := twoTermEquivZeroSDR 0 (LinearEquiv.refl R (Fin (a' + 2) → Fin (b + 1) → R))
    ((SDR.ofIso (kronRHomPolyPolyElim R a' b)).trans
      (SDR.mergeZeroRight sA sB (fun _ ↦ 0) (fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, add_zero]))).trans
      (SDR.ofIso (singleComplexIso 0 (finFunCongr R R (by dsimp [KronKind.grade]; omega))))
  | .dual m, .poly b, _ =>
    (kronRHomDualPolySDR R m b).trans
      (SDR.ofIso (singleComplexIso 0 (finFunCongr R R (by dsimp [KronKind.grade]; omega))))
  | .poly a, .dual n, hle => (by dsimp [KronKind.grade] at hle; omega)
  | .dual m, .dual 0, _ =>
    let iso : GradedIso (kronRHomComplex R (.dual m) (.dual 0))
        (SDR.singleComplex (R := R) 0 (Fin (m + 1) → R)) :=
      { e := fun _ ↦
          { toFun := fun p h u ↦ (p.1 h).1 u 0
            invFun := fun g ↦ (fun h ↦ (fun u _ ↦ g h u, fun _ v ↦ v.elim0),
              fun _ ↦ (fun _ v ↦ v.elim0, fun _ v ↦ v.elim0))
            left_inv := fun ⟨u, v⟩ ↦ Prod.ext
              (funext fun h ↦ Prod.ext (funext fun k ↦ funext fun r ↦ by fin_cases r; rfl) (funext fun _ ↦ funext fun r ↦ r.elim0))
              (funext fun h ↦ Prod.ext (funext fun _ ↦ funext fun r ↦ r.elim0) (funext fun _ ↦ funext fun r ↦ r.elim0))
            right_inv := fun _ ↦ rfl
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        comm := fun _ _ ↦ rfl }
    (SDR.ofIso iso).trans (SDR.ofIso (singleComplexIso 0 (finFunCongr R R (by dsimp [KronKind.grade]; omega))))
  | .dual m, .dual (n' + 1), hle =>
    have hle' : n' + 1 ≤ m := by dsimp [KronKind.grade] at hle; omega
    have hnm : n' ≤ m := by omega
    let sA := diagSurjSDR R R 0 n' m hnm
    let sB := twoTermEquivZeroSDR 0 (LinearEquiv.refl R (Fin (m + 1) → Fin (n' + 2) → R))
    ((SDR.ofIso (kronRHomDualDualElim R m n')).trans
      (SDR.mergeZeroRight sA sB (fun _ ↦ 0) (fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, add_zero]))).trans
      (SDR.ofIso (singleComplexIso 0 (finFunCongr R R (by dsimp [KronKind.grade]; omega))))

/-- Universal SDR for `kronRHomComplex R K1 K2` when `K2.grade < K1.grade`:
retracts onto `singleComplex 1 (Fin ((K1.grade - K2.grade - 1).toNat) → R)`. -/
def kronRHomSDR_gt (K1 K2 : KronKind) (hgt : K2.grade < K1.grade) :
    SDR (kronRHomComplex R K1 K2)
      (SDR.singleComplex (R := R) 1 (Fin ((K1.grade - K2.grade - 1).toNat) → R)) :=
  match K1, K2, hgt with
  | .poly 0, .poly _, hgt => (by dsimp [KronKind.grade] at hgt; omega)
  | .poly (a' + 1), .poly b, hgt =>
    have hba : b ≤ a' := by dsimp [KronKind.grade] at hgt; omega
    let sA := diagSurjOpInjSDR R R 0 a' b hba
    let sB := twoTermEquivZeroSDR 0 (LinearEquiv.refl R (Fin (a' + 2) → Fin (b + 1) → R))
    ((SDR.ofIso (kronRHomPolyPolyElim R a' b)).trans
      (SDR.mergeZeroRight sA sB (fun _ ↦ 0) (fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, add_zero]))).trans
      (SDR.ofIso (singleComplexIso 1 (finFunCongr R R (by dsimp [KronKind.grade]; omega))))
  | .poly a, .dual 0, _ =>
    let iso : GradedIso (kronRHomComplex R (.poly a) (.dual 0))
        (SDR.singleComplex (R := R) 1 (Fin a → R)) :=
      { e := fun _ ↦
          { toFun := fun p h u ↦ (p.1 h).1 u 0
            invFun := fun g ↦ (fun h ↦ (fun u _ ↦ g h u, fun _ v ↦ v.elim0),
              fun _ ↦ (fun _ v ↦ v.elim0, fun _ v ↦ v.elim0))
            left_inv := fun ⟨u, v⟩ ↦ Prod.ext
              (funext fun h ↦ Prod.ext (funext fun _ ↦ funext fun r ↦ by fin_cases r; rfl) (funext fun _ ↦ funext fun r ↦ r.elim0))
              (funext fun h ↦ Prod.ext (funext fun _ ↦ funext fun r ↦ r.elim0) (funext fun _ ↦ funext fun r ↦ r.elim0))
            right_inv := fun _ ↦ rfl
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        comm := fun _ _ ↦ rfl }
    (SDR.ofIso iso).trans (SDR.ofIso (singleComplexIso 1 (finFunCongr R R (by dsimp [KronKind.grade]; omega))))
  | .poly a, .dual (n' + 1), _ =>
    let sA := antiDiagSurjSDR R R 1 a n'
    let sB := twoTermEquivZeroSDR 1 (LinearEquiv.refl R (Fin a → Fin (n' + 2) → R))
    ((SDR.ofIso (kronRHomPolyDualElim R a n')).trans
      (SDR.mergeZeroRight sA sB (fun _ ↦ 0) (fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, add_zero]))).trans
      (SDR.ofIso (singleComplexIso 1 (finFunCongr R R (by dsimp [KronKind.grade]; omega))))
  | .dual _, .poly _, hgt => (by dsimp [KronKind.grade] at hgt; omega)
  | .dual _, .dual 0, hgt => (by dsimp [KronKind.grade] at hgt; omega)
  | .dual m, .dual (n' + 1), hgt =>
    have hmn : m ≤ n' := by dsimp [KronKind.grade] at hgt; omega
    let sA := diagSurjOpInjSDR R R 0 n' m hmn
    let sB := twoTermEquivZeroSDR 0 (LinearEquiv.refl R (Fin (m + 1) → Fin (n' + 2) → R))
    ((SDR.ofIso (kronRHomDualDualElim R m n')).trans
      (SDR.mergeZeroRight sA sB (fun _ ↦ 0) (fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, add_zero]))).trans
      (SDR.ofIso (singleComplexIso 1 (finFunCongr R R (by dsimp [KronKind.grade]; omega))))

end KronUniform

end IntegralARC.ProjectiveLine
