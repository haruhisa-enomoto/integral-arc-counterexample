/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.KronBlocks
public import IntegralARC.ProjectiveLine.VarCoord

/-!
# Symmetric-power Kronecker SDRs and coordinate differential helpers (`SymBlocks`)

Specializes the universal diagonal-difference SDRs from `KronBlocks.lean` (`diagSurjSDR`,
`diagInjSDR`) to the exact arrow/relation shapes appearing in `Var_{A₀}(L_i, L_j)`:

- Section 1: Elementary `GradedIso` and `SDR` helpers for `twoTermComplex` and `singleComplex`
  (change of basis, sign scaling `ε : ℤˣ`, isomorphism contraction, direct sum of `twoTermComplex`).
- Section 2: `Hom2` matrix-coordinate equivalence `hom2ToMatEquiv` (converting linear maps
  `(Fin a → R) →ₗ[R] (Fin b → R)` to coordinate arrays `Fin a → Fin b → R` via `Pi.single`),
  and `hom2Cod0Equiv` when `b1 = 0` (`src ∈ {4, 5, 6, 7}`).
- Section 3: Universal `LeftSym` and `RightSym` SDRs (`leftSymPolySDR`, `leftSymDualSDR`,
  `rightSymPolySDR`) matching the exact signs of `Diagram.lean` (`+y * f 0` at index `0`,
  `x * f (r - 1) - y * f r` in the interior, `x * f (a - 1)` at index `a`).
- Section 4: Evaluation lemmas for `p1VarD` in `Hom2` coordinates.
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra DifferentialGraded
open scoped BigOperators

private lemma dif_t'' {α : Sort*} {p : Prop} [Decidable p] (h : p) {a : p → α} {b : ¬ p → α} :
    (if hp : p then a hp else b hp) = a h := by split_ifs; rfl

private lemma dif_f'' {α : Sort*} {p : Prop} [Decidable p] (h : ¬ p) {a : p → α} {b : ¬ p → α} :
    (if hp : p then a hp else b hp) = b h := by split_ifs; rfl

section ElementarySDR

variable {R : Type} [CommRing R]

/-- Transport `singleComplex q M` along a linear equivalence `e : M ≃ₗ[R] M'`. -/
def singleComplexIso (q : ℤ) {M M' : Type} [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R M'] (e : M ≃ₗ[R] M') :
    GradedIso (SDR.singleComplex (R := R) q M) (SDR.singleComplex (R := R) q M') where
  e _ :=
    { toFun := fun u h ↦ e (u h)
      invFun := fun v h ↦ e.symm (v h)
      left_inv := fun u ↦ funext fun h ↦ e.symm_apply_apply (u h)
      right_inv := fun v ↦ funext fun h ↦ e.apply_symm_apply (v h)
      map_add' := fun _ _ ↦ funext fun _ ↦ map_add e _ _
      map_smul' := fun _ _ ↦ funext fun _ ↦ map_smul e _ _ }
  comm _ _ := funext fun _ ↦ (map_zero e).symm

/-- Transport `twoTermComplex q f` along linear equivalences `e₀, e₁` intertwining `f` and `f'`. -/
def twoTermComplexIso (q : ℤ) {M N M' N' : Type}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']
    {f : M →ₗ[R] N} {f' : M' →ₗ[R] N'}
    (e₀ : M ≃ₗ[R] M') (e₁ : N ≃ₗ[R] N')
    (hcomm : ∀ x, e₁ (f x) = f' (e₀ x)) :
    GradedIso (SDR.twoTermComplex q f) (SDR.twoTermComplex q f') where
  e _ :=
    { toFun := fun x ↦ (fun h ↦ e₀ (x.1 h), fun h ↦ e₁ (x.2 h))
      invFun := fun y ↦ (fun h ↦ e₀.symm (y.1 h), fun h ↦ e₁.symm (y.2 h))
      left_inv := fun x ↦ Prod.ext (funext fun h ↦ e₀.symm_apply_apply (x.1 h))
        (funext fun h ↦ e₁.symm_apply_apply (x.2 h))
      right_inv := fun y ↦ Prod.ext (funext fun h ↦ e₀.apply_symm_apply (y.1 h))
        (funext fun h ↦ e₁.apply_symm_apply (y.2 h))
      map_add' := fun _ _ ↦ Prod.ext (funext fun _ ↦ map_add e₀ _ _) (funext fun _ ↦ map_add e₁ _ _)
      map_smul' := fun _ _ ↦ Prod.ext (funext fun _ ↦ map_smul e₀ _ _) (funext fun _ ↦ map_smul e₁ _ _) }
  comm _ x := Prod.ext (funext fun _ ↦ (map_zero e₀).symm)
    (funext fun h ↦ (hcomm (x.1 ⟨by have := h.down; omega⟩)).symm)

/-- Scaling the differential of `twoTermComplex` by a unit `ε : ℤˣ` (`±1`) yields an isomorphic complex. -/
def twoTermSignIso (q : ℤ) {M N : Type} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (ε : ℤˣ) :
    GradedIso (SDR.twoTermComplex q (ε • f)) (SDR.twoTermComplex q f) :=
  let e₁ : N ≃ₗ[R] N :=
    { toFun := fun y ↦ ε • y
      invFun := fun y ↦ ε • y
      left_inv := fun y ↦ by dsimp only; rw [smul_smul, Int.units_mul_self, one_smul]
      right_inv := fun y ↦ by dsimp only; rw [smul_smul, Int.units_mul_self, one_smul]
      map_add' := fun _ _ ↦ smul_add _ _ _
      map_smul' := fun r y ↦ by
        simp only [RingHom.id_apply]
        rw [smul_comm] }
  twoTermComplexIso q (LinearEquiv.refl R M) e₁ (fun x ↦ by
    change ε • (ε • f x) = f x
    rw [smul_smul, Int.units_mul_self, one_smul])

/-- A 2-term complex whose differential is a linear equivalence is contractible. -/
def twoTermEquivZeroSDR (q : ℤ) {M N : Type} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) :
    SDR (SDR.twoTermComplex q e.toLinearMap) (GradedComplex.zero R) :=
  let s1 : SDR (SDR.twoTermComplex q e.toLinearMap) (SDR.singleComplex q PUnit) :=
    SDR.splitSurjSDR q e.toLinearMap e.symm.toLinearMap 0 0
      (fun y ↦ e.apply_symm_apply y)
      (fun _ ↦ rfl)
      (fun _ ↦ map_zero e)
      (fun x ↦ by simp [e.symm_apply_apply])
  s1.trans (SDR.ofIso
    { e := fun _ ↦
        { toFun := fun _ ↦ PUnit.unit
          invFun := fun _ _ ↦ PUnit.unit
          left_inv := fun _ ↦ funext fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      comm := fun _ _ ↦ rfl })

/-- A `singleComplex` over a subsingleton module retracts to `GradedComplex.zero R`. -/
def singleSubsingletonZeroSDR (q : ℤ) {M : Type} [AddCommGroup M] [Module R M] [Subsingleton M] :
    SDR (SDR.singleComplex (R := R) q M) (GradedComplex.zero R) :=
  SDR.subsingletonZeroSDR _ (fun _ ↦ inferInstanceAs (Subsingleton (PLift _ → M)))

/-- `singleComplex q (Fin 0 → V)` retracts to `GradedComplex.zero R`. -/
def singleFin0ZeroSDR (q : ℤ) (V : Type) [AddCommGroup V] [Module R V] :
    SDR (SDR.singleComplex (R := R) q (Fin 0 → V)) (GradedComplex.zero R) :=
  singleSubsingletonZeroSDR q

/-- `Fin m → V` reindexed along an equality `h : m = n`. -/
def finFunCongr (R : Type) [CommRing R] (V : Type) [AddCommGroup V] [Module R V]
    {m n : ℕ} (h : m = n) : (Fin m → V) ≃ₗ[R] (Fin n → V) where
  toFun f k := f (k.cast h.symm)
  invFun g k := g (k.cast h)
  left_inv f := funext fun k ↦ congrArg f (by ext; simp)
  right_inv g := funext fun k ↦ congrArg g (by ext; simp)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Extract the degree `q → q + 1` linear map from a twist `singleComplex (q + 1) M` by
`singleComplex q N`. -/
def twistSingleMap (q : ℤ) {M N : Type} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]
    (δ : ∀ s, (SDR.singleComplex (R := R) q N).X s →ₗ[R] (SDR.singleComplex (R := R) (q + 1) M).X (s + 1)) :
    N →ₗ[R] M where
  toFun x := δ q (fun _ ↦ x) ⟨rfl⟩
  map_add' x y := by
    let ux : (SDR.singleComplex (R := R) q N).X q := fun _ ↦ x
    let uy : (SDR.singleComplex (R := R) q N).X q := fun _ ↦ y
    change δ q (ux + uy) ⟨rfl⟩ = δ q ux ⟨rfl⟩ + δ q uy ⟨rfl⟩
    rw [map_add]; rfl
  map_smul' r x := by
    let ux : (SDR.singleComplex (R := R) q N).X q := fun _ ↦ x
    change δ q (r • ux) ⟨rfl⟩ = r • δ q ux ⟨rfl⟩
    rw [map_smul]; rfl

/-- Canonical isomorphism between `(singleComplex (q + 1) M).twist (singleComplex q N) δ`
and `twoTermComplex q (twistSingleMap q δ)`. -/
def twistSingleToTwoTermIso (q : ℤ) {M N : Type} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]
    (δ : ∀ s, (SDR.singleComplex (R := R) q N).X s →ₗ[R] (SDR.singleComplex (R := R) (q + 1) M).X (s + 1))
    (hδ : ∀ s b, (SDR.singleComplex (R := R) (q + 1) M).d (s + 1) (δ s b) +
      δ (s + 1) ((SDR.singleComplex (R := R) q N).d s b) = 0) :
    GradedIso ((SDR.singleComplex (R := R) (q + 1) M).twist (SDR.singleComplex (R := R) q N) δ hδ)
      (SDR.twoTermComplex q (twistSingleMap q δ)) where
  e _ := LinearEquiv.prodComm R _ _
  comm s x := by
    refine Prod.ext (funext fun _ ↦ rfl) (funext fun h ↦ ?_)
    have hsq : s = q := by have := h.down; omega
    subst hsq
    change δ s (fun _ ↦ x.2 ⟨rfl⟩) ⟨rfl⟩ = (0 + δ s x.2) h
    rw [zero_add]

/-- Direct sum of two `singleComplex`es in the same degree `q`. -/
def prodSingleIso (q : ℤ) {M N : Type} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] :
    GradedIso ((SDR.singleComplex (R := R) q M).prod (SDR.singleComplex (R := R) q N))
      (SDR.singleComplex (R := R) q (M × N)) where
  e _ :=
    { toFun := fun p h ↦ (p.1 h, p.2 h)
      invFun := fun f ↦ (fun h ↦ (f h).1, fun h ↦ (f h).2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  comm _ _ := rfl

lemma gradedSign_zero_val (R : Type) [CommRing R] : gradedSign R 0 = 1 := by
  unfold gradedSign; norm_num

lemma gradedSign_one_val (R : Type) [CommRing R] : gradedSign R 1 = -1 := by
  unfold gradedSign; norm_num

lemma gradedSign_two_val (R : Type) [CommRing R] : gradedSign R 2 = 1 := by
  unfold gradedSign; norm_num

lemma gradedSign_three_val (R : Type) [CommRing R] : gradedSign R 3 = -1 := by
  unfold gradedSign; norm_num

lemma gradedSign_neg_one_val (R : Type) [CommRing R] : gradedSign R (-1) = -1 := by
  unfold gradedSign; norm_num

end ElementarySDR

/-! ## Section 2: Matrix-coordinate equivalences for `Hom2` -/

section Hom2Mat

variable (R : Type) [CommRing R]

/-- Canonical linear equivalence `((Fin a → R) →ₗ[R] V) ≃ₗ[R] (Fin a → V)` via evaluation on
standard basis vectors `Pi.single`. -/
def finLinEquiv (a : ℕ) (V : Type) [AddCommGroup V] [Module R V] :
    ((Fin a → R) →ₗ[R] V) ≃ₗ[R] (Fin a → V) where
  toFun φ k := φ (Pi.single k 1)
  invFun v :=
    { toFun := fun x ↦ ∑ k : Fin a, x k • v k
      map_add' := fun x y ↦ by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r x ↦ by
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum] }
  left_inv φ := by
    apply LinearMap.ext; intro x
    have hx : x = ∑ k : Fin a, x k • Pi.single k (1 : R) := by
      funext j
      rw [Finset.sum_apply]
      simp [Pi.single_apply]
    change (∑ k : Fin a, x k • φ (Pi.single k 1)) = φ x
    conv_rhs => rw [hx]
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ (map_smul φ (x k) (Pi.single k (1 : R))).symm
  right_inv v := by
    funext k
    simp [Pi.single_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma finLinEquiv_apply {a : ℕ} {V : Type} [AddCommGroup V] [Module R V]
    (φ : (Fin a → R) →ₗ[R] V) (k : Fin a) :
    finLinEquiv R a V φ k = φ (Pi.single k 1) := rfl

lemma finLinEquiv_symm_apply {a : ℕ} {V : Type} [AddCommGroup V] [Module R V]
    (v : Fin a → V) (x : Fin a → R) :
    (finLinEquiv R a V).symm v x = ∑ k : Fin a, x k • v k := rfl

/-- Evaluation of `finLinEquiv` after precomposing with `polyMulX R b`:
`(φ ∘ polyMulX) k = φ k.castSucc`. -/
lemma finLinEquiv_comp_polyMulX {b : ℕ} {V : Type} [AddCommGroup V] [Module R V]
    (φ : (Fin (b + 1) → R) →ₗ[R] V) (k : Fin b) :
    finLinEquiv R b V (φ.comp (polyMulX R b)) k = finLinEquiv R (b + 1) V φ k.castSucc := by
  change φ (polyMulX R b (Pi.single k 1)) = φ (Pi.single k.castSucc 1)
  congr 1
  funext j
  change (if h : j.1 < b then (Pi.single k (1 : R) : Fin b → R) ⟨j.1, h⟩ else 0) =
    (Pi.single k.castSucc (1 : R) : Fin (b + 1) → R) j
  by_cases hj : j.1 < b
  · rw [dif_t'' hj, Pi.single_apply, Pi.single_apply]
    have hiff : (⟨j.1, hj⟩ : Fin b) = k ↔ j = k.castSucc := by simp [Fin.ext_iff]
    by_cases he : j = k.castSucc
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (hiff.mpr he) hn),
          ite_eq_left_iff.mpr (fun hn ↦ absurd he hn)]
    · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd (hiff.mp hp) he),
          ite_eq_right_iff.mpr (fun hp ↦ absurd hp he)]
  · rw [dif_f'' hj, Pi.single_apply]
    have hne : j ≠ k.castSucc := fun heq ↦ by
      have : j.1 = k.1 := by simpa [Fin.ext_iff] using heq
      omega
    simp [hne]

/-- Evaluation of `finLinEquiv` after precomposing with `polyMulY R b`:
`(φ ∘ polyMulY) k = φ k.succ`. -/
lemma finLinEquiv_comp_polyMulY {b : ℕ} {V : Type} [AddCommGroup V] [Module R V]
    (φ : (Fin (b + 1) → R) →ₗ[R] V) (k : Fin b) :
    finLinEquiv R b V (φ.comp (polyMulY R b)) k = finLinEquiv R (b + 1) V φ k.succ := by
  change φ (polyMulY R b (Pi.single k 1)) = φ (Pi.single k.succ 1)
  congr 1
  funext j
  change (if h : 0 < j.1 then (Pi.single k (1 : R) : Fin b → R) ⟨j.1 - 1, by omega⟩ else 0) =
    (Pi.single k.succ (1 : R) : Fin (b + 1) → R) j
  by_cases hj : 0 < j.1
  · rw [dif_t'' hj, Pi.single_apply, Pi.single_apply]
    have hiff : (⟨j.1 - 1, by omega⟩ : Fin b) = k ↔ j = k.succ := by
      simp only [Fin.ext_iff, Fin.val_succ]; omega
    by_cases he : j = k.succ
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (hiff.mpr he) hn),
          ite_eq_left_iff.mpr (fun hn ↦ absurd he hn)]
    · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd (hiff.mp hp) he),
          ite_eq_right_iff.mpr (fun hp ↦ absurd hp he)]
  · rw [dif_f'' hj, Pi.single_apply]
    have hne : j ≠ k.succ := fun heq ↦ by
      have : j.1 = k.1 + 1 := by simpa [Fin.ext_iff] using heq
      omega
    simp [hne]

/-- Evaluation of `finLinEquiv` after precomposing with `dualMulX R m`:
`(φ ∘ dualMulX) j = if j < m then φ j else 0`. -/
lemma finLinEquiv_comp_dualMulX {m : ℕ} {V : Type} [AddCommGroup V] [Module R V]
    (φ : (Fin m → R) →ₗ[R] V) (j : Fin (m + 1)) :
    finLinEquiv R (m + 1) V (φ.comp (dualMulX R m)) j =
      if h : j.1 < m then finLinEquiv R m V φ ⟨j.1, h⟩ else 0 := by
  change φ (dualMulX R m (Pi.single j 1)) = _
  by_cases hj : j.1 < m
  · rw [dif_t'' hj]
    change φ (dualMulX R m (Pi.single j 1)) = φ (Pi.single ⟨j.1, hj⟩ 1)
    congr 1
    funext k
    change (Pi.single j (1 : R) : Fin (m + 1) → R) k.castSucc =
      (Pi.single (⟨j.1, hj⟩ : Fin m) (1 : R) : Fin m → R) k
    rw [Pi.single_apply, Pi.single_apply]
    have hiff : k.castSucc = j ↔ k = ⟨j.1, hj⟩ := by simp [Fin.ext_iff]
    by_cases he : k = ⟨j.1, hj⟩
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (hiff.mpr he) hn),
          ite_eq_left_iff.mpr (fun hn ↦ absurd he hn)]
    · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd (hiff.mp hp) he),
          ite_eq_right_iff.mpr (fun hp ↦ absurd hp he)]
  · rw [dif_f'' hj]
    have h0 : dualMulX R m (Pi.single j 1) = 0 := by
      funext k
      change (Pi.single j (1 : R) : Fin (m + 1) → R) k.castSucc = 0
      rw [Pi.single_apply]
      have hne : k.castSucc ≠ j := fun heq ↦ by
        have : k.1 = j.1 := by simpa [Fin.ext_iff] using heq
        omega
      simp [hne]
    rw [h0, map_zero]

/-- Evaluation of `finLinEquiv` after precomposing with `dualMulY R m`:
`(φ ∘ dualMulY) j = if 0 < j then φ (j - 1) else 0`. -/
lemma finLinEquiv_comp_dualMulY {m : ℕ} {V : Type} [AddCommGroup V] [Module R V]
    (φ : (Fin m → R) →ₗ[R] V) (j : Fin (m + 1)) :
    finLinEquiv R (m + 1) V (φ.comp (dualMulY R m)) j =
      if h : 0 < j.1 then finLinEquiv R m V φ ⟨j.1 - 1, by omega⟩ else 0 := by
  change φ (dualMulY R m (Pi.single j 1)) = _
  by_cases hj : 0 < j.1
  · rw [dif_t'' hj]
    change φ (dualMulY R m (Pi.single j 1)) = φ (Pi.single ⟨j.1 - 1, by omega⟩ 1)
    congr 1
    funext k
    change (Pi.single j (1 : R) : Fin (m + 1) → R) k.succ =
      (Pi.single (⟨j.1 - 1, by omega⟩ : Fin m) (1 : R) : Fin m → R) k
    rw [Pi.single_apply, Pi.single_apply]
    have hiff : k.succ = j ↔ k = ⟨j.1 - 1, by omega⟩ := by
      simp only [Fin.ext_iff, Fin.val_succ]; omega
    by_cases he : k = ⟨j.1 - 1, by omega⟩
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (hiff.mpr he) hn),
          ite_eq_left_iff.mpr (fun hn ↦ absurd he hn)]
    · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd (hiff.mp hp) he),
          ite_eq_right_iff.mpr (fun hp ↦ absurd hp he)]
  · rw [dif_f'' hj]
    have h0 : dualMulY R m (Pi.single j 1) = 0 := by
      funext k
      change (Pi.single j (1 : R) : Fin (m + 1) → R) k.succ = 0
      rw [Pi.single_apply]
      have hne : k.succ ≠ j := fun heq ↦ by
        have : k.1 + 1 = j.1 := by simpa [Fin.ext_iff] using heq
        omega
      simp [hne]
    rw [h0, map_zero]

/-- When the target has `b1 = 0` (as at vertices `4, 5, 6, 7`), `Hom2 R a0 a1 b0 0 d` reduces
purely to `(f00, f10)` in matrix coordinates. -/
def hom2Cod0Equiv (a0 a1 b0 : ℕ) (d : ℤ) :
    Hom2 R a0 a1 b0 0 d ≃ₗ[R]
      (PLift (d = 0) → Fin a0 → Fin b0 → R) × (PLift (d = -1) → Fin a1 → Fin b0 → R) where
  toFun f :=
    (fun h ↦ finLinEquiv R a0 (Fin b0 → R) (f.f00 h),
     fun h ↦ finLinEquiv R a1 (Fin b0 → R) (f.f10 h))
  invFun p :=
    { f00 := fun h ↦ (finLinEquiv R a0 (Fin b0 → R)).symm (p.1 h)
      f11 := fun _ ↦ 0
      f01 := fun _ ↦ 0
      f10 := fun h ↦ (finLinEquiv R a1 (Fin b0 → R)).symm (p.2 h) }
  left_inv f := by
    apply Hom2.ext
    · funext h; exact (finLinEquiv R a0 (Fin b0 → R)).symm_apply_apply (f.f00 h)
    · funext h; apply LinearMap.ext; intro _; funext k; exact k.elim0
    · funext h; apply LinearMap.ext; intro _; funext k; exact k.elim0
    · funext h; exact (finLinEquiv R a1 (Fin b0 → R)).symm_apply_apply (f.f10 h)
  right_inv p := Prod.ext
    (funext fun h ↦ (finLinEquiv R a0 (Fin b0 → R)).apply_symm_apply (p.1 h))
    (funext fun h ↦ (finLinEquiv R a1 (Fin b0 → R)).apply_symm_apply (p.2 h))
  map_add' _ _ := Prod.ext (funext fun _ ↦ map_add _ _ _) (funext fun _ ↦ map_add _ _ _)
  map_smul' c f := by
    simp only [RingHom.id_apply]
    refine Prod.ext (funext fun h ↦ ?_) (funext fun h ↦ ?_)
    · simp only [Prod.smul_fst, Pi.smul_apply, Hom2.smul_f00]
      exact map_smul (finLinEquiv R a0 (Fin b0 → R)) c (f.f00 h)
    · simp only [Prod.smul_snd, Pi.smul_apply, Hom2.smul_f10]
      exact map_smul (finLinEquiv R a1 (Fin b0 → R)) c (f.f10 h)

/-- When both source and target have degree-1 part `0` (`a1 = 0, b1 = 0`), `Hom2 R a0 0 b0 0 d`
is concentrated in `d = 0`. -/
def hom2Pure0Equiv (a0 b0 : ℕ) (d : ℤ) :
    Hom2 R a0 0 b0 0 d ≃ₗ[R] (PLift (d = 0) → Fin a0 → Fin b0 → R) where
  toFun f h := finLinEquiv R a0 (Fin b0 → R) (f.f00 h)
  invFun p :=
    { f00 := fun h ↦ (finLinEquiv R a0 (Fin b0 → R)).symm (p h)
      f11 := fun _ ↦ 0
      f01 := fun _ ↦ 0
      f10 := fun _ ↦ 0 }
  left_inv f := by
    apply Hom2.ext
    · funext h; exact (finLinEquiv R a0 (Fin b0 → R)).symm_apply_apply (f.f00 h)
    · funext h; apply LinearMap.ext; intro _; funext k; exact k.elim0
    · funext h; apply LinearMap.ext; intro _; funext k; exact k.elim0
    · funext h; apply LinearMap.ext; intro v
      have hv : v = 0 := funext fun k ↦ k.elim0
      rw [hv, map_zero]; exact (map_zero _).symm
  right_inv p := funext fun h ↦ (finLinEquiv R a0 (Fin b0 → R)).apply_symm_apply (p h)
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_smul' c f := by
    funext h
    simp only [RingHom.id_apply, Pi.smul_apply, Hom2.smul_f00]
    exact map_smul (finLinEquiv R a0 (Fin b0 → R)) c (f.f00 h)

/-- When the source has degree-0 part `0` (`a0 = 0`) and target has degree-1 part `0` (`b1 = 0`),
`Hom2 R 0 a1 b0 0 d` is concentrated in `d = -1`. -/
def hom2Pure10Equiv (a1 b0 : ℕ) (d : ℤ) :
    Hom2 R 0 a1 b0 0 d ≃ₗ[R] (PLift (d = -1) → Fin a1 → Fin b0 → R) where
  toFun f h := finLinEquiv R a1 (Fin b0 → R) (f.f10 h)
  invFun p :=
    { f00 := fun _ ↦ 0
      f11 := fun _ ↦ 0
      f01 := fun _ ↦ 0
      f10 := fun h ↦ (finLinEquiv R a1 (Fin b0 → R)).symm (p h) }
  left_inv f := by
    apply Hom2.ext
    · funext h; apply LinearMap.ext; intro v
      have hv : v = 0 := funext fun k ↦ k.elim0
      rw [hv, map_zero]; exact (map_zero _).symm
    · funext h; apply LinearMap.ext; intro _; funext k; exact k.elim0
    · funext h; apply LinearMap.ext; intro _; funext k; exact k.elim0
    · funext h; exact (finLinEquiv R a1 (Fin b0 → R)).symm_apply_apply (f.f10 h)
  right_inv p := funext fun h ↦ (finLinEquiv R a1 (Fin b0 → R)).apply_symm_apply (p h)
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_smul' c f := by
    funext h
    simp only [RingHom.id_apply, Pi.smul_apply, Hom2.smul_f10]
    exact map_smul (finLinEquiv R a1 (Fin b0 → R)) c (f.f10 h)

end Hom2Mat

/-! ## Section 3: Universal `LeftSym` and `RightSym` SDRs -/

section SymOperators

variable (R : Type) [CommRing R]

/-- Negate index `0` of a vector `Fin (a + 1) → W` (self-inverse linear equivalence). -/
def negateIdx0 (a : ℕ) (W : Type) [AddCommGroup W] [Module R W] :
    (Fin (a + 1) → W) ≃ₗ[R] (Fin (a + 1) → W) where
  toFun w r := if r.1 = 0 then -(w r) else w r
  invFun w r := if r.1 = 0 then -(w r) else w r
  left_inv w := funext fun r ↦ by by_cases h : r.1 = 0 <;> simp [h]
  right_inv w := funext fun r ↦ by by_cases h : r.1 = 0 <;> simp [h]
  map_add' u v := funext fun r ↦ by
    by_cases h : r.1 = 0
    · simp only [Pi.add_apply, h, ↓reduceIte]; abel
    · simp only [Pi.add_apply, h, ↓reduceIte]
  map_smul' c w := funext fun r ↦ by
    by_cases h : r.1 = 0
    · simp only [RingHom.id_apply, Pi.smul_apply, h, ↓reduceIte, smul_neg]
    · simp only [RingHom.id_apply, Pi.smul_apply, h, ↓reduceIte]

variable (V : Type) [AddCommGroup V] [Module R V]

/-- Transpose `(Fin a → Fin b → V) ≃ₗ[R] (Fin b → Fin a → V)`. -/
def transposeFin (a b : ℕ) : (Fin a → Fin b → V) ≃ₗ[R] (Fin b → Fin a → V) where
  toFun f j i := f i j
  invFun g i j := g j i
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Left-symmetric Kronecker operator on `polyRep b`:
`g 0 j = f 0 j.succ`, `g r j = f (r - 1) j.castSucc - f r j.succ` (`0 < r < a`),
`g a j = f (a - 1) j.castSucc`. Matches `Diagram.lean` (`abvR, cR, mnR, rel1S, rel3S`) verbatim. -/
def leftSymPolyOp (a b : ℕ) :
    (Fin a → Fin (b + 1) → V) →ₗ[R] (Fin (a + 1) → Fin b → V) where
  toFun f r j :=
    if hr0 : r.1 = 0 then
      if ha : 0 < a then f ⟨0, ha⟩ j.succ else 0
    else
      (f ⟨r.1 - 1, by omega⟩ j.castSucc) -
        (if hra : r.1 < a then f ⟨r.1, hra⟩ j.succ else 0)
  map_add' u v := by
    funext r j
    change (if hr0 : r.1 = 0 then if ha : 0 < a then u ⟨0, ha⟩ j.succ + v ⟨0, ha⟩ j.succ else 0
      else (u ⟨r.1 - 1, by omega⟩ j.castSucc + v ⟨r.1 - 1, by omega⟩ j.castSucc) -
        (if hra : r.1 < a then u ⟨r.1, hra⟩ j.succ + v ⟨r.1, hra⟩ j.succ else 0)) =
      (if hr0 : r.1 = 0 then if ha : 0 < a then u ⟨0, ha⟩ j.succ else 0
      else u ⟨r.1 - 1, by omega⟩ j.castSucc -
        (if hra : r.1 < a then u ⟨r.1, hra⟩ j.succ else 0)) +
      (if hr0 : r.1 = 0 then if ha : 0 < a then v ⟨0, ha⟩ j.succ else 0
      else v ⟨r.1 - 1, by omega⟩ j.castSucc -
        (if hra : r.1 < a then v ⟨r.1, hra⟩ j.succ else 0))
    by_cases hr0 : r.1 = 0
    · rw [dif_t'' hr0, dif_t'' hr0, dif_t'' hr0]
      by_cases ha : 0 < a
      · rw [dif_t'' ha, dif_t'' ha, dif_t'' ha]
      · rw [dif_f'' ha, dif_f'' ha, dif_f'' ha, add_zero]
    · rw [dif_f'' hr0, dif_f'' hr0, dif_f'' hr0]
      by_cases hra : r.1 < a
      · rw [dif_t'' hra, dif_t'' hra, dif_t'' hra]; abel
      · rw [dif_f'' hra, dif_f'' hra, dif_f'' hra]; abel
  map_smul' c f := by
    funext r j
    simp only [RingHom.id_apply]
    change (if hr0 : r.1 = 0 then if ha : 0 < a then c • f ⟨0, ha⟩ j.succ else 0
      else c • f ⟨r.1 - 1, by omega⟩ j.castSucc -
        (if hra : r.1 < a then c • f ⟨r.1, hra⟩ j.succ else 0)) =
      c • (if hr0 : r.1 = 0 then if ha : 0 < a then f ⟨0, ha⟩ j.succ else 0
        else f ⟨r.1 - 1, by omega⟩ j.castSucc -
          (if hra : r.1 < a then f ⟨r.1, hra⟩ j.succ else 0))
    by_cases hr0 : r.1 = 0
    · rw [dif_t'' hr0, dif_t'' hr0]
      by_cases ha : 0 < a
      · rw [dif_t'' ha, dif_t'' ha]
      · rw [dif_f'' ha, dif_f'' ha, smul_zero]
    · rw [dif_f'' hr0, dif_f'' hr0]
      by_cases hra : r.1 < a
      · rw [dif_t'' hra, dif_t'' hra, smul_sub]
      · rw [dif_f'' hra, dif_f'' hra, sub_zero, sub_zero]

/-- `leftSymPolyOp` conjugated by `negateIdx0` and `transposeFin` is identically `diagSurjOp R V b a`. -/
lemma leftSymPolyOp_eq_diagSurjOp (a b : ℕ) (f : Fin a → Fin (b + 1) → V) :
    transposeFin R V (a + 1) b (negateIdx0 R a (Fin b → V) (leftSymPolyOp R V a b f)) =
      diagSurjOp R V b a (transposeFin R V a (b + 1) f) := by
  funext j r
  change (if r.1 = 0 then -(leftSymPolyOp R V a b f r) else leftSymPolyOp R V a b f r) j =
    (if h : 0 < r.1 then f ⟨r.1 - 1, by omega⟩ j.castSucc else 0) -
    (if h : r.1 < a then f ⟨r.1, h⟩ j.succ else 0)
  by_cases hr0 : r.1 = 0
  · have hpos : ¬ (0 < r.1) := by omega
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hr0 hn), Pi.neg_apply, dif_f'' hpos, zero_sub]
    change -(if hr0' : r.1 = 0 then if ha : 0 < a then f ⟨0, ha⟩ j.succ else 0 else _) = _
    rw [dif_t'' hr0]
    by_cases ha : 0 < a
    · have hra : r.1 < a := by omega
      rw [dif_t'' ha, dif_t'' hra]
      congr 2; exact Fin.ext hr0.symm
    · have hra : ¬ (r.1 < a) := by omega
      rw [dif_f'' ha, dif_f'' hra, neg_zero]
  · have hpos : 0 < r.1 := by omega
    rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hr0), dif_t'' hpos]
    change (if hr0' : r.1 = 0 then _ else f ⟨r.1 - 1, by omega⟩ j.castSucc -
      (if hra : r.1 < a then f ⟨r.1, hra⟩ j.succ else 0)) = _
    rw [dif_f'' hr0]

/-- Universal SDR for `leftSymPolyOp R V a b` (`b ≤ a`) in degrees `q, q + 1`, retracting onto
`Fin (a - b) → V` in degree `q`. -/
def leftSymPolySDR (q : ℤ) (a b : ℕ) (hba : b ≤ a) :
    SDR (SDR.twoTermComplex q (leftSymPolyOp R V a b))
      (SDR.singleComplex q (Fin (a - b) → V)) :=
  (SDR.ofIso (twoTermComplexIso q (transposeFin R V a (b + 1))
    ((negateIdx0 R a (Fin b → V)).trans (transposeFin R V (a + 1) b))
    (leftSymPolyOp_eq_diagSurjOp R V a b))).trans
    (diagSurjSDR R V q b a hba)

/-- Left-symmetric Kronecker operator on `dualRep m`:
`g 0 j = f 0 (j - 1)`, `g r j = f (r - 1) j - f r (j - 1)` (`0 < r < a`), `g a j = f (a - 1) j`.
Matches `Diagram.lean` (`abvR, cR, mnR, rel1S, rel3S`) verbatim. -/
def leftSymDualOp (a m : ℕ) :
    (Fin a → Fin m → V) →ₗ[R] (Fin (a + 1) → Fin (m + 1) → V) where
  toFun f r j :=
    if hr0 : r.1 = 0 then
      if h : 0 < a ∧ 0 < j.1 then f ⟨0, h.1⟩ ⟨j.1 - 1, by omega⟩ else 0
    else
      (if hj : j.1 < m then f ⟨r.1 - 1, by omega⟩ ⟨j.1, hj⟩ else 0) -
      (if h : r.1 < a ∧ 0 < j.1 then f ⟨r.1, h.1⟩ ⟨j.1 - 1, by omega⟩ else 0)
  map_add' u v := by
    funext r j
    change (if hr0 : r.1 = 0 then
        if h : 0 < a ∧ 0 < j.1 then u ⟨0, h.1⟩ ⟨j.1 - 1, by omega⟩ + v ⟨0, h.1⟩ ⟨j.1 - 1, by omega⟩ else 0
      else
        (if hj : j.1 < m then u ⟨r.1 - 1, by omega⟩ ⟨j.1, hj⟩ + v ⟨r.1 - 1, by omega⟩ ⟨j.1, hj⟩ else 0) -
        (if h : r.1 < a ∧ 0 < j.1 then u ⟨r.1, h.1⟩ ⟨j.1 - 1, by omega⟩ + v ⟨r.1, h.1⟩ ⟨j.1 - 1, by omega⟩ else 0)) =
      (if hr0 : r.1 = 0 then
        if h : 0 < a ∧ 0 < j.1 then u ⟨0, h.1⟩ ⟨j.1 - 1, by omega⟩ else 0
      else
        (if hj : j.1 < m then u ⟨r.1 - 1, by omega⟩ ⟨j.1, hj⟩ else 0) -
        (if h : r.1 < a ∧ 0 < j.1 then u ⟨r.1, h.1⟩ ⟨j.1 - 1, by omega⟩ else 0)) +
      (if hr0 : r.1 = 0 then
        if h : 0 < a ∧ 0 < j.1 then v ⟨0, h.1⟩ ⟨j.1 - 1, by omega⟩ else 0
      else
        (if hj : j.1 < m then v ⟨r.1 - 1, by omega⟩ ⟨j.1, hj⟩ else 0) -
        (if h : r.1 < a ∧ 0 < j.1 then v ⟨r.1, h.1⟩ ⟨j.1 - 1, by omega⟩ else 0))
    by_cases hr0 : r.1 = 0
    · rw [dif_t'' hr0, dif_t'' hr0, dif_t'' hr0]
      by_cases h : 0 < a ∧ 0 < j.1
      · rw [dif_t'' h, dif_t'' h, dif_t'' h]
      · rw [dif_f'' h, dif_f'' h, dif_f'' h, add_zero]
    · rw [dif_f'' hr0, dif_f'' hr0, dif_f'' hr0]
      by_cases hj : j.1 < m <;> by_cases h : r.1 < a ∧ 0 < j.1
      · rw [dif_t'' hj, dif_t'' hj, dif_t'' hj, dif_t'' h, dif_t'' h, dif_t'' h]; abel
      · rw [dif_t'' hj, dif_t'' hj, dif_t'' hj, dif_f'' h, dif_f'' h, dif_f'' h]; abel
      · rw [dif_f'' hj, dif_f'' hj, dif_f'' hj, dif_t'' h, dif_t'' h, dif_t'' h]; abel
      · rw [dif_f'' hj, dif_f'' hj, dif_f'' hj, dif_f'' h, dif_f'' h, dif_f'' h]; abel
  map_smul' c f := by
    funext r j
    simp only [RingHom.id_apply]
    change (if hr0 : r.1 = 0 then
        if h : 0 < a ∧ 0 < j.1 then c • f ⟨0, h.1⟩ ⟨j.1 - 1, by omega⟩ else 0
      else
        (if hj : j.1 < m then c • f ⟨r.1 - 1, by omega⟩ ⟨j.1, hj⟩ else 0) -
        (if h : r.1 < a ∧ 0 < j.1 then c • f ⟨r.1, h.1⟩ ⟨j.1 - 1, by omega⟩ else 0)) =
      c • (if hr0 : r.1 = 0 then
        if h : 0 < a ∧ 0 < j.1 then f ⟨0, h.1⟩ ⟨j.1 - 1, by omega⟩ else 0
      else
        (if hj : j.1 < m then f ⟨r.1 - 1, by omega⟩ ⟨j.1, hj⟩ else 0) -
        (if h : r.1 < a ∧ 0 < j.1 then f ⟨r.1, h.1⟩ ⟨j.1 - 1, by omega⟩ else 0))
    by_cases hr0 : r.1 = 0
    · rw [dif_t'' hr0, dif_t'' hr0]
      by_cases h : 0 < a ∧ 0 < j.1
      · rw [dif_t'' h, dif_t'' h]
      · rw [dif_f'' h, dif_f'' h, smul_zero]
    · rw [dif_f'' hr0, dif_f'' hr0]
      by_cases hj : j.1 < m <;> by_cases h : r.1 < a ∧ 0 < j.1
      · rw [dif_t'' hj, dif_t'' hj, dif_t'' h, dif_t'' h, smul_sub]
      · rw [dif_t'' hj, dif_t'' hj, dif_f'' h, dif_f'' h, sub_zero, sub_zero]
      · rw [dif_f'' hj, dif_f'' hj, dif_t'' h, dif_t'' h, zero_sub, zero_sub, smul_neg]
      · rw [dif_f'' hj, dif_f'' hj, dif_f'' h, dif_f'' h, sub_self, smul_zero]

/-- `leftSymDualOp` conjugated by `negateIdx0` is identically `diagInjOp R V a m`. -/
lemma leftSymDualOp_eq_diagInjOp (a m : ℕ) (f : Fin a → Fin m → V) :
    negateIdx0 R a (Fin (m + 1) → V) (leftSymDualOp R V a m f) = diagInjOp R V a m f := by
  funext r j
  change (if r.1 = 0 then -(leftSymDualOp R V a m f r) else leftSymDualOp R V a m f r) j =
    (if h : 0 < r.1 ∧ j.1 < m then f ⟨r.1 - 1, by omega⟩ ⟨j.1, h.2⟩ else 0) -
    (if h : r.1 < a ∧ 0 < j.1 then f ⟨r.1, h.1⟩ ⟨j.1 - 1, by omega⟩ else 0)
  by_cases hr0 : r.1 = 0
  · have hpos : ¬ (0 < r.1 ∧ j.1 < m) := by omega
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hr0 hn), Pi.neg_apply, dif_f'' hpos, zero_sub]
    change -(if hr0' : r.1 = 0 then if h : 0 < a ∧ 0 < j.1 then f ⟨0, h.1⟩ ⟨j.1 - 1, by omega⟩ else 0 else _) = _
    rw [dif_t'' hr0]
    by_cases h : 0 < a ∧ 0 < j.1
    · have h' : r.1 < a ∧ 0 < j.1 := ⟨by omega, h.2⟩
      rw [dif_t'' h, dif_t'' h']
      congr 2; exact Fin.ext hr0.symm
    · have h' : ¬ (r.1 < a ∧ 0 < j.1) := fun hc ↦ h ⟨by omega, hc.2⟩
      rw [dif_f'' h, dif_f'' h', neg_zero]
  · have hpos : 0 < r.1 := by omega
    rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hr0)]
    change (if hr0' : r.1 = 0 then _ else
      (if hj : j.1 < m then f ⟨r.1 - 1, by omega⟩ ⟨j.1, hj⟩ else 0) -
      (if h : r.1 < a ∧ 0 < j.1 then f ⟨r.1, h.1⟩ ⟨j.1 - 1, by omega⟩ else 0)) = _
    rw [dif_f'' hr0]
    by_cases hj : j.1 < m
    · have h1 : 0 < r.1 ∧ j.1 < m := ⟨hpos, hj⟩
      rw [dif_t'' hj, dif_t'' h1]
    · have h1 : ¬ (0 < r.1 ∧ j.1 < m) := fun h ↦ hj h.2
      rw [dif_f'' hj, dif_f'' h1]

/-- Universal SDR for `leftSymDualOp R V a m` in degrees `q, q + 1`, retracting onto
`Fin (a + m + 1) → V` in degree `q + 1`. -/
def leftSymDualSDR (q : ℤ) (a m : ℕ) :
    SDR (SDR.twoTermComplex q (leftSymDualOp R V a m))
      (SDR.singleComplex (q + 1) (Fin (a + m + 1) → V)) :=
  (SDR.ofIso (twoTermComplexIso q (LinearEquiv.refl R _)
    (negateIdx0 R a (Fin (m + 1) → V)) (leftSymDualOp_eq_diagInjOp R V a m))).trans
    (diagInjSDR R V q a m)

end SymOperators

/-! ## Section 4: Coordinate-level differential evaluation for `p1VarD` -/

section CoordDiff

variable (R : Type) [CommRing R]

/-- Evaluate the `(f00, f10)` components of `p1VarD f` at an arrow `l` whose source vertex has
`graphDim1 j l.src = 0` and whose vertex actions vanish (or when `vVal f = 0`). -/
lemma p1VarD_coord_f00_of_zeroV {i j : ℕ} {s : ℤ} (f : P1Var0 R i j s) (l : P1Label0)
    (hv : ∀ x, (graphRaw R j).labelEnd l.1 (p1VVal f x) = p1VVal f ((graphRaw R i).labelEnd l.1 x))
    (hd : l.1.deg + (s + 1 - 1) = 0) (v : Fin (graphDim0 i l.1.tgt) → R) :
    ((p1VarToCoord R i j (s + 1) (p1VarD f)).2 l).f00 ⟨hd⟩ v =
      gradedSign R s • (p1AVal f (p1LabelBoundary R (withPin := false) l.1)
        (singleV R (graphRaw R i) l.1.tgt (v, 0)) l.1.src).1 := by
  change (p1AVal (p1VarD f) (pA R (withPin := false) l.1 l.2)
    (singleV R (graphRaw R i) l.1.tgt (v, 0)) l.1.src).1 = _
  have hmem : singleV R (graphRaw R i) l.1.tgt (v, 0) ∈ (graphRaw R i).degSub 0 := by
    intro w; by_cases hw : w = l.1.tgt
    · subst hw; rw [singleV_apply_self]
    · rw [singleV_apply_ne R (graphRaw R i) hw]; rfl
  have hact_j : ((graphRaw R j).action false (pA R (withPin := false) l.1 l.2)).unop =
      (graphRaw R j).labelEnd l.1 := P1ZeroDiffRaw.action_pA _ _ _ _
  have hact_i : ((graphRaw R i).action false (pA R (withPin := false) l.1 l.2)).unop =
      (graphRaw R i).labelEnd l.1 := P1ZeroDiffRaw.action_pA _ _ _ _
  have hbd : liftDerivation R (p1DiagDeg (withPin := false)) (p1DiagBoundary R)
      (pA R (withPin := false) l.1 l.2) = p1LabelBoundary R (withPin := false) l.1 := by
    dsimp only [pA]
    rw [liftDerivation_ofArrow R _ _ (fun a ↦ p1DiagBoundary_right R a)]; rfl
  rw [p1AVal_d f (pA R (withPin := false) l.1 l.2) hmem, hact_j, hact_i, hbd,
    hv, sub_self, zero_add, Int.negOnePow_zero, one_smul]
  rfl

/-- Degree-1 input (`f10`) version of `p1VarD_coord_f00_of_zeroV`: note the `-1` sign from
`(1 : ℤ).negOnePow = -1`. -/
lemma p1VarD_coord_f10_of_zeroV {i j : ℕ} {s : ℤ} (f : P1Var0 R i j s) (l : P1Label0)
    (hv : ∀ x, (graphRaw R j).labelEnd l.1 (p1VVal f x) = p1VVal f ((graphRaw R i).labelEnd l.1 x))
    (hd : l.1.deg + (s + 1 - 1) = -1) (v : Fin (graphDim1 i l.1.tgt) → R) :
    ((p1VarToCoord R i j (s + 1) (p1VarD f)).2 l).f10 ⟨hd⟩ v =
      -(gradedSign R s • (p1AVal f (p1LabelBoundary R (withPin := false) l.1)
        (singleV R (graphRaw R i) l.1.tgt (0, v)) l.1.src).1) := by
  change (p1AVal (p1VarD f) (pA R (withPin := false) l.1 l.2)
    (singleV R (graphRaw R i) l.1.tgt (0, v)) l.1.src).1 = _
  have hmem : singleV R (graphRaw R i) l.1.tgt (0, v) ∈ (graphRaw R i).degSub 1 := by
    intro w; by_cases hw : w = l.1.tgt
    · subst hw; rw [singleV_apply_self]
    · rw [singleV_apply_ne R (graphRaw R i) hw]; rfl
  have hact_j : ((graphRaw R j).action false (pA R (withPin := false) l.1 l.2)).unop =
      (graphRaw R j).labelEnd l.1 := P1ZeroDiffRaw.action_pA _ _ _ _
  have hact_i : ((graphRaw R i).action false (pA R (withPin := false) l.1 l.2)).unop =
      (graphRaw R i).labelEnd l.1 := P1ZeroDiffRaw.action_pA _ _ _ _
  have hbd : liftDerivation R (p1DiagDeg (withPin := false)) (p1DiagBoundary R)
      (pA R (withPin := false) l.1 l.2) = p1LabelBoundary R (withPin := false) l.1 := by
    dsimp only [pA]
    rw [liftDerivation_ofArrow R _ _ (fun a ↦ p1DiagBoundary_right R a)]; rfl
  rw [p1AVal_d f (pA R (withPin := false) l.1 l.2) hmem, hact_j, hact_i, hbd,
    hv, sub_self, zero_add, Int.negOnePow_one, Units.neg_smul, one_smul, smul_neg]
  rfl

/-- Evaluate `p1AVal f (pA R l1 * pA R l2)` when `f` vanishes on `l1` (so only `f(l2)` contributes). -/
lemma p1AVal_mul_pA_of_left_zero {i j : ℕ} {s : ℤ} (f : P1Var0 R i j s)
    (l1 l2 : P1Label0) (h1 : p1AVal f (pA R (withPin := false) l1.1 l1.2) = 0)
    (x : (graphRaw R i).Carrier) :
    p1AVal f (pA R (withPin := false) l1.1 l1.2 * pA R (withPin := false) l2.1 l2.2) x =
      p1AVal f (pA R (withPin := false) l2.1 l2.2) ((graphRaw R i).labelEnd l1.1 x) := by
  rw [p1AVal_mul_path, P1ZeroDiffRaw.action_pA, h1, LinearMap.zero_apply, map_zero, add_zero]

/-- Evaluate `p1AVal f (pA R l1 * pA R l2)` when `f` vanishes on `l2` (so only `f(l1)` contributes). -/
lemma p1AVal_mul_pA_of_right_zero {i j : ℕ} {s : ℤ} (f : P1Var0 R i j s)
    (l1 l2 : P1Label0) (h2 : p1AVal f (pA R (withPin := false) l2.1 l2.2) = 0)
    (x : (graphRaw R i).Carrier) :
    p1AVal f (pA R (withPin := false) l1.1 l1.2 * pA R (withPin := false) l2.1 l2.2) x =
      (graphRaw R j).labelEnd l2.1 (p1AVal f (pA R (withPin := false) l1.1 l1.2) x) := by
  rw [p1AVal_mul_path, h2, LinearMap.zero_apply, zero_add, P1ZeroDiffRaw.action_pA]

/-- Evaluate `p1AVal f (a * pA R l)` when `l` acts by `0` on `L_j` (so only `f(l)` contributes). -/
lemma p1AVal_mul_pA_of_right_act_zero {i j : ℕ} {s : ℤ} (f : P1Var0 R i j s)
    (a : pathAlgebra R (P1V false)) (l : P1Label0) (hl : l.1.isZeroOnGraph = true)
    (x : (graphRaw R i).Carrier) :
    p1AVal f (a * pA R (withPin := false) l.1 l.2) x =
      p1AVal f (pA R (withPin := false) l.1 l.2) (((graphRaw R i).action false a).unop x) := by
  rw [p1AVal_mul_path, action_unop_pA_eq_zero R j l.1 l.2 hl, LinearMap.zero_apply, add_zero]

/-- Evaluate `p1AVal f (pA R l * b)` when `l` acts by `0` on `L_i` (so only `f(l)` contributes). -/
lemma p1AVal_mul_pA_of_left_act_zero {i j : ℕ} {s : ℤ} (f : P1Var0 R i j s)
    (l : P1Label0) (hl : l.1.isZeroOnGraph = true) (b : pathAlgebra R (P1V false))
    (x : (graphRaw R i).Carrier) :
    p1AVal f (pA R (withPin := false) l.1 l.2 * b) x =
      ((graphRaw R j).action false b).unop (p1AVal f (pA R (withPin := false) l.1 l.2) x) := by
  rw [p1AVal_mul_path, action_unop_pA_eq_zero R i l.1 l.2 hl, LinearMap.zero_apply, map_zero, zero_add]

end CoordDiff

end IntegralARC.ProjectiveLine
