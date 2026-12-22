/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.SymBlocks

/-!
# Layer 0 (`F`-layer: `ι, rel5, rel6, rel7`) SDR for `Var_{A₀}(L_i, L_j)` (`GraphHomF`)

Constructs an explicit strong deformation retract over any commutative ring `R`:

  `fSDR (i j : ℕ) : SDR (fComplex R i j) (SDR.singleComplex (R := R) 2 (Fin (2 * (i + j) + 1) → R))`

together with clean closed-form projection formulas for `(fSDR R i j).p 2`.

## Structure

1. **Universal 3-term cokernel SDR (`threeTermCokerSDR`)** and step-2 Kronecker SDRs
   (`step2SurjSDR` for `i = 0`, `step2InjSDR` for `i = m + 2`).
2. **Splitting `fComplex R i j` into subcomplex `F^{(O)}` and quotient `F^{(P)}`**:
   along `R_j = P_j(1) ⊕ 𝒪(2)` (`r1Dim0_2 j + 3` at vertex `2`, `r1Dim0_3 j + 4` at vertex `3`),
   `F^{(O)}` (`iota*|_{𝒪(2)}, rel5, rel5S`) is a subcomplex and `F^{(P)}`
   (`iota*|_{P_j(1)}, rel6, rel6S, rel7_1, rel7_0, rel7S`) is the quotient.
3. **Contraction of `F^{(O)}` to `0` (`fOSDR`)**: splits into `FO_0` (`tgt = 0`, a uniform
   `6 → 12 → 6` split-exact 3-term complex) and `FO_1` (`tgt = 1`, `iota1_O ≃ rel5`).
4. **Reduction of `F^{(P)}` via `V_0` (`tgt = 0`) and `V_1` (`tgt = 1`)**:
   - `V_1` retracts via `w1SDR` onto `Hom(P_{i,1}, R^{2j + 3})`,
   - `V_0` retracts via `w0SDR` onto `Hom(P_{i,0}, R^{2j + 5})`,
   - The induced connecting map is `±step2SurjOp` (`i = 0`), `0` (`i = 1`), `±step2InjOp` (`i = m + 2`),
     retracting `F^{(P)}` onto `singleComplex 2 (Fin (2 * (i + j) + 1) → R)`.
5. **Merge & export**: `SDR.mergeZeroLeft` combines `fOSDR` and `fPSDR` into `fSDR`, with
   `(fSDR R i j).p 2` depending solely on the `F^{(P)}` coordinates.
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra DifferentialGraded
open scoped BigOperators

section LayerF

variable (R : Type) [CommRing R]

private lemma dif_tF {α : Sort*} {p : Prop} [Decidable p] (h : p) {a : p → α} {b : ¬ p → α} :
    (if hp : p then a hp else b hp) = a h := by split_ifs; rfl

private lemma dif_fF {α : Sort*} {p : Prop} [Decidable p] (h : ¬ p) {a : p → α} {b : ¬ p → α} :
    (if hp : p then a hp else b hp) = b h := by split_ifs; rfl

/-! ### Section 1: Universal 3-term cokernel SDR and step-2 Kronecker SDRs -/

section ThreeTermAndStep2

variable {R}

/-- A 3-term complex `A --d0--> B --d1--> C` concentrated in degrees `q, q + 1, q + 2`. -/
def threeTermComplex (q : ℤ) {A B C : Type}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    (d0 : A →ₗ[R] B) (d1 : B →ₗ[R] C) (hcomp : ∀ a, d1 (d0 a) = 0) : GradedComplex R where
  X s := (PLift (s = q) → A) × (PLift (s = q + 1) → B) × (PLift (s = q + 2) → C)
  add _ := inferInstance
  mod _ := inferInstance
  d s :=
    { toFun := fun x ↦
        (fun _ ↦ 0,
         fun h ↦ d0 (x.1 ⟨by have := h.down; omega⟩),
         fun h ↦ d1 (x.2.1 ⟨by have := h.down; omega⟩))
      map_add' := fun x y ↦ Prod.ext (funext fun _ ↦ (add_zero 0).symm)
        (Prod.ext (funext fun _ ↦ map_add d0 _ _) (funext fun _ ↦ map_add d1 _ _))
      map_smul' := fun r x ↦ Prod.ext (funext fun _ ↦ (smul_zero r).symm)
        (Prod.ext (funext fun _ ↦ map_smul d0 r _) (funext fun _ ↦ map_smul d1 r _)) }
  d_comp s x := Prod.ext (funext fun _ ↦ rfl)
    (Prod.ext (funext fun _ ↦ map_zero d0) (funext fun _ ↦ hcomp _))

private lemma threeTerm_cast {q : ℤ} {A B C : Type}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    (d0 : A →ₗ[R] B) (d1 : B →ₗ[R] C) (hcomp : ∀ a, d1 (d0 a) = 0)
    {s t : ℤ} (heq : s = t) (x : (threeTermComplex (R := R) q d0 d1 hcomp).X s) :
    (threeTermComplex (R := R) q d0 d1 hcomp).cast heq x =
      (fun h ↦ x.1 ⟨heq.trans h.down⟩,
       fun h ↦ x.2.1 ⟨heq.trans h.down⟩,
       fun h ↦ x.2.2 ⟨heq.trans h.down⟩) := by
  subst heq; rfl

/-- Retract a split-exact-except-top 3-term complex `A --d0--> B --d1--> C` onto `K` in degree
`q + 2`, given splittings `h1 : B → A`, `h2 : C → B`, `ι : K → C`, `π : C → K`. -/
def threeTermCokerSDR (q : ℤ) {A B C K : Type}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [AddCommGroup K] [Module R K]
    (d0 : A →ₗ[R] B) (d1 : B →ₗ[R] C) (hcomp : ∀ a, d1 (d0 a) = 0)
    (h1 : B →ₗ[R] A) (h2 : C →ₗ[R] B) (ι : K →ₗ[R] C) (π : C →ₗ[R] K)
    (hh1_d0 : ∀ a, h1 (d0 a) = a)
    (hmid : ∀ b, d0 (h1 b) + h2 (d1 b) = b)
    (hπ_d1 : ∀ b, π (d1 b) = 0)
    (hπ_ι : ∀ k, π (ι k) = k)
    (htop : ∀ c, ι (π c) + d1 (h2 c) = c) :
    SDR (threeTermComplex (R := R) q d0 d1 hcomp) (SDR.singleComplex (R := R) (q + 2) K) :=
  let iM : ∀ s, (SDR.singleComplex (R := R) (q + 2) K).X s →ₗ[R]
      (threeTermComplex (R := R) q d0 d1 hcomp).X s := fun s ↦
    { toFun := fun u ↦ (fun _ ↦ 0, fun _ ↦ 0, fun h ↦ ι (u h))
      map_add' := fun _ _ ↦ Prod.ext (funext fun _ ↦ (add_zero 0).symm)
        (Prod.ext (funext fun _ ↦ (add_zero 0).symm) (funext fun _ ↦ map_add ι _ _))
      map_smul' := fun r _ ↦ Prod.ext (funext fun _ ↦ (smul_zero r).symm)
        (Prod.ext (funext fun _ ↦ (smul_zero r).symm) (funext fun _ ↦ map_smul ι r _)) }
  let pM : ∀ s, (threeTermComplex (R := R) q d0 d1 hcomp).X s →ₗ[R]
      (SDR.singleComplex (R := R) (q + 2) K).X s := fun s ↦
    { toFun := fun x h ↦ π (x.2.2 h)
      map_add' := fun _ _ ↦ funext fun _ ↦ map_add π _ _
      map_smul' := fun r _ ↦ funext fun _ ↦ map_smul π r _ }
  let hM : ∀ s, (threeTermComplex (R := R) q d0 d1 hcomp).X s →ₗ[R]
      (threeTermComplex (R := R) q d0 d1 hcomp).X (s - 1) := fun s ↦
    { toFun := fun x ↦
        (fun h ↦ h1 (x.2.1 ⟨by have := h.down; omega⟩),
         fun h ↦ h2 (x.2.2 ⟨by have := h.down; omega⟩),
         fun _ ↦ 0)
      map_add' := fun _ _ ↦ Prod.ext (funext fun _ ↦ map_add h1 _ _)
        (Prod.ext (funext fun _ ↦ map_add h2 _ _) (funext fun _ ↦ (add_zero 0).symm))
      map_smul' := fun r _ ↦ Prod.ext (funext fun _ ↦ map_smul h1 r _)
        (Prod.ext (funext fun _ ↦ map_smul h2 r _) (funext fun _ ↦ (smul_zero r).symm)) }
  { i := iM
    p := pM
    h := hM
    p_i := fun _ u ↦ funext fun h ↦ hπ_ι (u h)
    d_i := fun _ u ↦ Prod.ext (funext fun _ ↦ rfl)
      (Prod.ext (funext fun _ ↦ map_zero d0) (funext fun _ ↦ (map_zero d1).trans (map_zero ι).symm))
    p_d := fun _ x ↦ funext fun h ↦ hπ_d1 (x.2.1 ⟨by have := h.down; omega⟩)
    htpy := fun s x ↦ by
      rw [threeTerm_cast d0 d1 hcomp, threeTerm_cast d0 d1 hcomp]
      refine Prod.ext (funext fun h ↦ ?_) (Prod.ext (funext fun h ↦ ?_) (funext fun h ↦ ?_))
      · change 0 + h1 (d0 (x.1 h)) = x.1 h - 0
        rw [zero_add, sub_zero]; exact hh1_d0 (x.1 h)
      · change d0 (h1 (x.2.1 h)) + h2 (d1 (x.2.1 h)) = x.2.1 h - 0
        rw [sub_zero]; exact hmid (x.2.1 h)
      · change d1 (h2 (x.2.2 h)) + 0 = x.2.2 h - ι (π (x.2.2 h))
        rw [add_zero]; exact eq_sub_of_add_eq' (htop (x.2.2 h)) }

/-- Contract a split-exact 3-term complex `A --d0--> B --d1--> C` directly to `GradedComplex.zero R`. -/
def threeTermZeroSDR (q : ℤ) {A B C : Type}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    (d0 : A →ₗ[R] B) (d1 : B →ₗ[R] C) (hcomp : ∀ a, d1 (d0 a) = 0)
    (h1 : B →ₗ[R] A) (h2 : C →ₗ[R] B)
    (hh1_d0 : ∀ a, h1 (d0 a) = a)
    (hmid : ∀ b, d0 (h1 b) + h2 (d1 b) = b)
    (hd1_h2 : ∀ c, d1 (h2 c) = c) :
    SDR (threeTermComplex (R := R) q d0 d1 hcomp) (GradedComplex.zero R) :=
  (threeTermCokerSDR q d0 d1 hcomp h1 h2 (0 : PUnit →ₗ[R] C) (0 : C →ₗ[R] PUnit)
    hh1_d0 hmid (fun _ ↦ rfl) (fun _ ↦ rfl) (fun c ↦ by simp [hd1_h2 c])).trans
    (SDR.subsingletonZeroSDR (SDR.singleComplex (R := R) (q + 2) PUnit)
      (fun _ ↦ ⟨fun _ _ ↦ funext fun _ ↦ rfl⟩))

/-- Sign-scaled 3-term complex iso: `A --(ε₀ • d0)--> B --(ε₁ • d1)--> C ≅ A --d0--> B --d1--> C`. -/
def threeTermSignIso (q : ℤ) {A B C : Type}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    (d0 : A →ₗ[R] B) (d1 : B →ₗ[R] C) (hcomp : ∀ a, d1 (d0 a) = 0) (ε0 ε1 : ℤˣ) :
    GradedIso
      (threeTermComplex (R := R) q (ε0 • d0) (ε1 • d1) (fun a ↦ by
        simp [LinearMap.smul_apply, hcomp]))
      (threeTermComplex (R := R) q d0 d1 hcomp) where
  e _ :=
    { toFun := fun x ↦ (x.1, fun h ↦ ε0 • x.2.1 h, fun h ↦ (ε0 * ε1) • x.2.2 h)
      invFun := fun y ↦ (y.1, fun h ↦ ε0 • y.2.1 h, fun h ↦ (ε0 * ε1) • y.2.2 h)
      left_inv := fun x ↦ Prod.ext rfl (Prod.ext
        (funext fun h ↦ by dsimp only; rw [smul_smul, Int.units_mul_self, one_smul])
        (funext fun h ↦ by dsimp only; rw [smul_smul, Int.units_mul_self, one_smul]))
      right_inv := fun y ↦ Prod.ext rfl (Prod.ext
        (funext fun h ↦ by dsimp only; rw [smul_smul, Int.units_mul_self, one_smul])
        (funext fun h ↦ by dsimp only; rw [smul_smul, Int.units_mul_self, one_smul]))
      map_add' := fun _ _ ↦ Prod.ext rfl (Prod.ext
        (funext fun _ ↦ smul_add _ _ _) (funext fun _ ↦ smul_add _ _ _))
      map_smul' := fun r x ↦ Prod.ext rfl (Prod.ext
        (funext fun h ↦ smul_comm ε0 r (x.2.1 h))
        (funext fun h ↦ smul_comm (ε0 * ε1) r (x.2.2 h))) }
  comm s x := Prod.ext rfl (Prod.ext
    (funext fun h ↦ by
      have h' : s = q := by have := h.down; omega
      change d0 (x.1 ⟨h'⟩) = ε0 • (ε0 • d0 (x.1 ⟨h'⟩))
      rw [smul_smul, Int.units_mul_self, one_smul])
    (funext fun h ↦ by
      have h' : s = q + 1 := by have := h.down; omega
      change d1 (ε0 • x.2.1 ⟨h'⟩) = (ε0 * ε1) • (ε1 • d1 (x.2.1 ⟨h'⟩))
      rw [Units.smul_def, map_zsmul, ← Units.smul_def, smul_smul, mul_assoc, Int.units_mul_self, mul_one]))

variable (R)

/-- Step-2 surjective Kronecker operator `(Fin (n + 2) → Fin 2 → R) → (Fin (n + 4) → R)`:
`u ↦ (d ↦ (if d < n + 2 then u d 1 else 0) - (if 2 ≤ d then u (d - 2) 0 else 0))`. -/
def step2SurjOp (n : ℕ) : (Fin (n + 2) → Fin 2 → R) →ₗ[R] (Fin (n + 4) → R) where
  toFun u d :=
    (if h : d.1 < n + 2 then u ⟨d.1, h⟩ 1 else 0) -
    (if h : 2 ≤ d.1 then u ⟨d.1 - 2, by have := d.2; omega⟩ 0 else 0)
  map_add' _ _ := funext fun d ↦ by
    dsimp only [Pi.add_apply]; split_ifs <;> abel
  map_smul' c _ := funext fun d ↦ by
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

/-- Kernel inclusion for `step2SurjOp R n`. -/
def step2SurjIncl (n : ℕ) : (Fin n → R) →ₗ[R] (Fin (n + 2) → Fin 2 → R) where
  toFun p t r :=
    if r.1 = 0 then (if h : t.1 < n then p ⟨t.1, h⟩ else 0)
    else (if h : 2 ≤ t.1 then p ⟨t.1 - 2, by have := t.2; omega⟩ else 0)
  map_add' _ _ := funext fun t ↦ funext fun r ↦ by
    dsimp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c _ := funext fun t ↦ funext fun r ↦ by
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

/-- Projection `u ↦ (d ↦ u d 0)` onto the kernel of `step2SurjOp R n`. -/
def step2SurjProj (n : ℕ) : (Fin (n + 2) → Fin 2 → R) →ₗ[R] (Fin n → R) where
  toFun u d := u ⟨d.1, by have := d.2; omega⟩ 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Right inverse for `step2SurjOp R n`. -/
def step2SurjSec (n : ℕ) : (Fin (n + 4) → R) →ₗ[R] (Fin (n + 2) → Fin 2 → R) where
  toFun y t r :=
    if r.1 = 0 then (if n ≤ t.1 then -(y ⟨t.1 + 2, by have := t.2; omega⟩) else 0)
    else y ⟨t.1, by have := t.2; omega⟩
  map_add' _ _ := funext fun t ↦ funext fun r ↦ by
    dsimp only [Pi.add_apply]; split_ifs <;> abel
  map_smul' c _ := funext fun t ↦ funext fun r ↦ by
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

/-- SDR of `twoTermComplex q (step2SurjOp R n)` onto `singleComplex q (Fin n → R)`. -/
def step2SurjSDR (q : ℤ) (n : ℕ) :
    SDR (SDR.twoTermComplex (R := R) q (step2SurjOp R n))
      (SDR.singleComplex (R := R) q (Fin n → R)) :=
  SDR.splitSurjSDR q (step2SurjOp R n) (step2SurjSec R n) (step2SurjIncl R n) (step2SurjProj R n)
    (fun y ↦ funext fun d ↦ by
      dsimp only [step2SurjOp, step2SurjSec, LinearMap.coe_mk, AddHom.coe_mk, Fin.val_zero,
        Fin.val_one, OfNat.one_ne_ofNat, ↓reduceIte]
      by_cases h1 : d.1 < n + 2
      · rw [dif_tF h1]
        by_cases h2 : 2 ≤ d.1
        · rw [dif_tF h2]; simp [show ¬ (n ≤ d.1 - 2) by omega]
        · rw [dif_fF h2]; simp
      · rw [dif_fF h1, dif_tF (by omega : 2 ≤ d.1)]
        simp only [show n ≤ d.1 - 2 by omega, ↓reduceIte, zero_sub, neg_neg]
        exact congrArg y (Fin.ext (by dsimp; omega)))
    (fun p ↦ funext fun d ↦ by
      simp [step2SurjProj, step2SurjIncl, d.2])
    (fun p ↦ funext fun d ↦ by
      dsimp only [step2SurjOp, step2SurjIncl, LinearMap.coe_mk, AddHom.coe_mk, Fin.val_zero,
        Fin.val_one, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, Pi.zero_apply]
      by_cases h1 : d.1 < n + 2 <;> by_cases h2 : 2 ≤ d.1
      · have h3 : d.1 - 2 < n := by omega
        simp [h1, h2, h3]
      · simp [h1, h2]
      · have h3 : ¬ (d.1 - 2 < n) := by omega
        simp [h1, h2, h3]
      · omega)
    (fun u ↦ funext fun t ↦ funext fun r ↦ by
      dsimp only [step2SurjIncl, step2SurjProj, step2SurjSec, step2SurjOp,
        LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply]
      rcases (show r = 0 ∨ r = 1 by fin_cases r <;> simp) with rfl | rfl
      · simp only [Fin.val_zero, ↓reduceIte]
        by_cases ht : t.1 < n
        · rw [dif_tF ht, if_neg (by omega : ¬ (n ≤ t.1)), add_zero]
        · rw [dif_fF ht, if_pos (by omega : n ≤ t.1), zero_add,
            dif_fF (by omega : ¬ (t.1 + 2 < n + 2)), dif_tF (by omega : 2 ≤ t.1 + 2),
            zero_sub, neg_neg]
          exact congrArg (fun a ↦ u a 0) (Fin.ext (by dsimp; omega))
      · simp only [Fin.val_one, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
        rw [dif_tF t.2]
        by_cases h2 : 2 ≤ t.1 <;> simp [h2])

/-- Step-2 injective Kronecker operator `(Fin b → Fin m → R) → (Fin (b + 2) → Fin (m + 1) → R)`:
`u ↦ (t ↦ r ↦ (if 0 < r ∧ t < b then u t (r - 1) else 0) - (if r < m ∧ 2 ≤ t then u (t - 2) r else 0))`. -/
def step2InjOp (b m : ℕ) :
    (Fin b → Fin m → R) →ₗ[R] (Fin (b + 2) → Fin (m + 1) → R) where
  toFun u t r :=
    (if h : 0 < r.1 ∧ t.1 < b then u ⟨t.1, h.2⟩ ⟨r.1 - 1, by have := r.2; omega⟩ else 0) -
    (if h : r.1 < m ∧ 2 ≤ t.1 then u ⟨t.1 - 2, by have := t.2; omega⟩ ⟨r.1, h.1⟩ else 0)
  map_add' _ _ := funext fun t ↦ funext fun r ↦ by
    dsimp only [Pi.add_apply]; split_ifs <;> abel
  map_smul' c _ := funext fun t ↦ funext fun r ↦ by
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

/-- Cokernel projection for `step2InjOp R b m`: sums `w (d - 2r) r` over `r : Fin (m + 1)`. -/
def step2InjProj (b m : ℕ) :
    (Fin (b + 2) → Fin (m + 1) → R) →ₗ[R] (Fin (2 * m + b + 2) → R) where
  toFun w d := ∑ r : Fin (m + 1),
    if h : 2 * r.1 ≤ d.1 ∧ d.1 - 2 * r.1 < b + 2 then w ⟨d.1 - 2 * r.1, h.2⟩ r else 0
  map_add' w1 w2 := funext fun d ↦ by
    dsimp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    split_ifs <;> simp
  map_smul' c w := funext fun d ↦ by
    dsimp only [RingHom.id_apply, Pi.smul_apply]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    split_ifs <;> simp

/-- Section `Fin (2 * m + b + 2) → Fin (b + 2) → Fin (m + 1) → R` for `step2InjProj R b m`. -/
def step2InjIncl (b m : ℕ) :
    (Fin (2 * m + b + 2) → R) →ₗ[R] (Fin (b + 2) → Fin (m + 1) → R) where
  toFun p t r :=
    if hr : r.1 = 0 then p ⟨t.1, by have := t.2; omega⟩
    else if hb : b ≤ t.1 then p ⟨2 * r.1 + t.1, by have := r.2; have := t.2; omega⟩ else 0
  map_add' _ _ := funext fun t ↦ funext fun r ↦ by
    dsimp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c _ := funext fun t ↦ funext fun r ↦ by
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

/-- Left inverse `Fin (b + 2) → Fin (m + 1) → R → Fin b → Fin m → R` for `step2InjOp R b m`. -/
def step2InjRet (b m : ℕ) :
    (Fin (b + 2) → Fin (m + 1) → R) →ₗ[R] (Fin b → Fin m → R) where
  toFun w t r := ∑ k : Fin (min (m - r.1) (t.1 / 2 + 1)),
    w ⟨t.1 - 2 * k.1, by have := t.2; omega⟩ ⟨r.1 + 1 + k.1, by have := r.2; have := k.2; omega⟩
  map_add' w1 w2 := funext fun t ↦ funext fun r ↦ by
    simp only [Pi.add_apply, Finset.sum_add_distrib]
  map_smul' c w := funext fun t ↦ funext fun r ↦ by
    simp only [RingHom.id_apply, Pi.smul_apply, Finset.smul_sum]

/-- SDR of `twoTermComplex q (step2InjOp R b m)` onto `singleComplex (q + 1) (Fin (2 * m + b + 2) → R)`. -/
def step2InjSDR (q : ℤ) (b m : ℕ) :
    SDR (SDR.twoTermComplex (R := R) q (step2InjOp R b m))
      (SDR.singleComplex (R := R) (q + 1) (Fin (2 * m + b + 2) → R)) :=
  SDR.splitInjSDR q (step2InjOp R b m) (step2InjRet R b m) (step2InjIncl R b m) (step2InjProj R b m)
    (fun u ↦ funext fun t ↦ funext fun r ↦ by
      dsimp only [step2InjRet, step2InjOp, LinearMap.coe_mk, AddHom.coe_mk]
      set L := min (m - r.1) (t.1 / 2 + 1)
      have hLpos : 0 < L := by have := r.2; omega
      let g : Fin (L + 1) → R := fun k ↦
        if h : k.1 < L then u ⟨t.1 - 2 * k.1, by have := t.2; omega⟩ ⟨r.1 + k.1, by omega⟩ else 0
      have hterm : ∀ k : Fin L,
          ((if h : 0 < r.1 + 1 + k.1 ∧ t.1 - 2 * k.1 < b then
              u ⟨t.1 - 2 * k.1, h.2⟩ ⟨r.1 + 1 + k.1 - 1, by have := k.2; omega⟩ else 0) -
           (if h : r.1 + 1 + k.1 < m ∧ 2 ≤ t.1 - 2 * k.1 then
              u ⟨t.1 - 2 * k.1 - 2, by have := t.2; omega⟩ ⟨r.1 + 1 + k.1, h.1⟩ else 0)) =
          g k.castSucc - g k.succ := by
        intro k
        have h1 : 0 < r.1 + 1 + k.1 ∧ t.1 - 2 * k.1 < b := by have := t.2; omega
        rw [dif_tF h1]
        have hgc : g k.castSucc = u ⟨t.1 - 2 * k.1, h1.2⟩ ⟨r.1 + 1 + k.1 - 1, by have := k.2; omega⟩ := by
          dsimp only [g]; rw [dif_tF (by simpa using k.2)]
          exact congrArg (u _) (Fin.ext (by dsimp; omega))
        have hgs : g k.succ =
            (if h : r.1 + 1 + k.1 < m ∧ 2 ≤ t.1 - 2 * k.1 then
              u ⟨t.1 - 2 * k.1 - 2, by have := t.2; omega⟩ ⟨r.1 + 1 + k.1, h.1⟩ else 0) := by
          dsimp only [g]
          have hiff : (k.1 + 1 < L) ↔ (r.1 + 1 + k.1 < m ∧ 2 ≤ t.1 - 2 * k.1) := by omega
          by_cases hk : k.1 + 1 < L
          · rw [dif_tF (by simpa using hk), dif_tF (hiff.mp hk)]
            congr 1 <;> exact Fin.ext (by dsimp; omega)
          · rw [dif_fF (by simpa using hk), dif_fF (fun h ↦ hk (hiff.mpr h))]
        rw [hgc, hgs]
      rw [Finset.sum_congr rfl (fun k _ ↦ hterm k)]
      have htele : ∀ (N : ℕ) (f : Fin (N + 1) → R),
          (∑ k : Fin N, (f k.castSucc - f k.succ)) = f 0 - f (Fin.last N) := by
        intro N
        induction N with
        | zero => intro f; simp
        | succ N ih =>
          intro f
          have h1 := ih (fun k ↦ f k.castSucc)
          rw [Fin.sum_univ_castSucc]
          have h2 : (∑ k : Fin N, (f k.castSucc.castSucc - f k.castSucc.succ)) =
              ∑ k : Fin N, (f k.castSucc.castSucc - f k.succ.castSucc) :=
            Finset.sum_congr rfl fun k _ ↦ by rw [Fin.castSucc_succ]
          rw [h2, h1, Fin.castSucc_zero, Fin.succ_last]; abel
      rw [htele L g]
      dsimp only [g]
      simp only [Fin.val_zero, hLpos, ↓reduceDIte, Fin.val_last, lt_irrefl, sub_zero]
      congr 1 <;> exact Fin.ext (by simp))
    (fun p ↦ funext fun d ↦ by
      dsimp only [step2InjProj, step2InjIncl, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hd : d.1 < b + 2
      · rw [Finset.sum_eq_single (0 : Fin (m + 1))]
        · simp only [Fin.val_zero, mul_zero, Nat.zero_le, Nat.sub_zero, hd, and_self, ↓reduceDIte, ↓reduceIte]
        · intro r _ hr0
          have hrpos : r.1 ≠ 0 := fun h ↦ hr0 (Fin.ext h)
          by_cases h : 2 * r.1 ≤ d.1 ∧ d.1 - 2 * r.1 < b + 2
          · rw [dif_tF h, dif_fF hrpos, dif_fF (by omega : ¬ (b ≤ d.1 - 2 * r.1))]
          · rw [dif_fF h]
        · intro h; exact absurd (Finset.mem_univ _) h
      · let r0 : Fin (m + 1) := ⟨(d.1 - b) / 2, by have := d.2; omega⟩
        have hr0_pos : r0.1 ≠ 0 := by dsimp [r0]; omega
        rw [Finset.sum_eq_single r0]
        · have h1 : 2 * r0.1 ≤ d.1 ∧ d.1 - 2 * r0.1 < b + 2 := by dsimp [r0]; omega
          have h2 : b ≤ d.1 - 2 * r0.1 := by dsimp [r0]; omega
          rw [dif_tF h1, dif_fF hr0_pos, dif_tF h2]
          exact congrArg p (Fin.ext (by dsimp [r0]; omega))
        · intro r _ hne
          by_cases h : 2 * r.1 ≤ d.1 ∧ d.1 - 2 * r.1 < b + 2
          · rw [dif_tF h]
            by_cases hr0 : r.1 = 0
            · omega
            · rw [dif_fF hr0, dif_fF (by
                intro hb
                apply hne; apply Fin.ext; dsimp [r0]; omega)]
          · rw [dif_fF h]
        · intro h; exact absurd (Finset.mem_univ _) h)
    (fun u ↦ funext fun d ↦ by
      dsimp only [step2InjProj, step2InjOp, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
      have hsplit : ∀ r : Fin (m + 1),
          (if h : 2 * r.1 ≤ d.1 ∧ d.1 - 2 * r.1 < b + 2 then
            (if h1 : 0 < r.1 ∧ d.1 - 2 * r.1 < b then u ⟨d.1 - 2 * r.1, h1.2⟩ ⟨r.1 - 1, by have := r.2; omega⟩ else 0) -
            (if h2 : r.1 < m ∧ 2 ≤ d.1 - 2 * r.1 then u ⟨d.1 - 2 * r.1 - 2, by omega⟩ ⟨r.1, h2.1⟩ else 0)
          else 0) =
          (if h : 0 < r.1 ∧ 2 * r.1 ≤ d.1 ∧ d.1 - 2 * r.1 < b then
            u ⟨d.1 - 2 * r.1, h.2.2⟩ ⟨r.1 - 1, by have := r.2; omega⟩ else 0) -
          (if h : r.1 < m ∧ 2 * (r.1 + 1) ≤ d.1 ∧ d.1 - 2 * (r.1 + 1) < b then
            u ⟨d.1 - 2 * (r.1 + 1), h.2.2⟩ ⟨r.1, h.1⟩ else 0) := by
        intro r
        by_cases h : 2 * r.1 ≤ d.1 ∧ d.1 - 2 * r.1 < b + 2
        · rw [dif_tF h]
          congr 1
          · by_cases h1 : 0 < r.1 ∧ d.1 - 2 * r.1 < b
            · rw [dif_tF h1, dif_tF ⟨h1.1, h.1, h1.2⟩]
            · rw [dif_fF h1, dif_fF (fun ha ↦ h1 ⟨ha.1, ha.2.2⟩)]
          · by_cases h2 : r.1 < m ∧ 2 ≤ d.1 - 2 * r.1
            · rw [dif_tF h2, dif_tF (show r.1 < m ∧ 2 * (r.1 + 1) ≤ d.1 ∧ d.1 - 2 * (r.1 + 1) < b by omega)]
              exact congrArg (fun a ↦ u a ⟨r.1, h2.1⟩) (Fin.ext (by dsimp; omega))
            · rw [dif_fF h2, dif_fF (by omega)]
        · rw [dif_fF h, dif_fF (by omega), dif_fF (by omega), sub_zero]
      rw [Finset.sum_congr rfl (fun r _ ↦ hsplit r), Finset.sum_sub_distrib]
      rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
      simp only [Fin.val_zero, lt_self_iff_false, false_and, ↓reduceDIte, Fin.val_last,
        zero_add, add_zero, sub_eq_zero]
      exact Finset.sum_congr rfl fun r _ ↦ by
        simp only [Fin.val_succ, Fin.val_castSucc, Nat.succ_pos, true_and, r.2, Nat.add_sub_cancel])
    (fun w ↦ funext fun t ↦ funext fun r ↦ by
      dsimp only [step2InjIncl, step2InjProj, step2InjOp, step2InjRet,
        LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply]
      by_cases hr0 : r.1 = 0
      · rw [dif_tF hr0, dif_fF (by omega : ¬ (0 < r.1 ∧ t.1 < b)), zero_sub]
        have hsum0 : (∑ s : Fin (m + 1), if h : 2 * s.1 ≤ t.1 ∧ t.1 - 2 * s.1 < b + 2 then
              w ⟨t.1 - 2 * s.1, h.2⟩ s else 0) =
            w t r + (if h2 : r.1 < m ∧ 2 ≤ t.1 then
              ∑ k : Fin (min (m - r.1) ((t.1 - 2) / 2 + 1)),
                w ⟨t.1 - 2 - 2 * k.1, by have := t.2; omega⟩ ⟨r.1 + 1 + k.1, by have := k.2; omega⟩
            else 0) := by
          rw [Fin.sum_univ_succ]
          have hhead : (if h : 2 * (0 : Fin (m + 1)).1 ≤ t.1 ∧ t.1 - 2 * (0 : Fin (m + 1)).1 < b + 2 then
              w ⟨t.1 - 2 * (0 : Fin (m + 1)).1, h.2⟩ 0 else 0) = w t r := by
            simp only [Fin.val_zero, mul_zero, Nat.zero_le, Nat.sub_zero, t.2, and_self, ↓reduceDIte]
            congr 1; exact Fin.ext hr0.symm
          rw [hhead]; congr 1
          by_cases h2 : r.1 < m ∧ 2 ≤ t.1
          · rw [dif_tF h2]
            set L := min (m - r.1) ((t.1 - 2) / 2 + 1)
            have hLm : L ≤ m := by omega
            have htail : (∑ s : Fin m, if h : 2 * s.succ.1 ≤ t.1 ∧ t.1 - 2 * s.succ.1 < b + 2 then
                w ⟨t.1 - 2 * s.succ.1, h.2⟩ s.succ else 0) =
              ∑ k : Fin L, w ⟨t.1 - 2 - 2 * k.1, by have := t.2; omega⟩ ⟨r.1 + 1 + k.1, by have := k.2; omega⟩ := by
              have hsplitL : ∀ s : Fin m,
                  (if h : 2 * s.succ.1 ≤ t.1 ∧ t.1 - 2 * s.succ.1 < b + 2 then
                    w ⟨t.1 - 2 * s.succ.1, h.2⟩ s.succ else 0) =
                  (if h : s.1 < L then
                    w ⟨t.1 - 2 - 2 * s.1, by have := t.2; omega⟩ ⟨r.1 + 1 + s.1, by have := s.2; omega⟩ else 0) := by
                intro s
                have hiff : (2 * s.succ.1 ≤ t.1 ∧ t.1 - 2 * s.succ.1 < b + 2) ↔ s.1 < L := by
                  simp only [Fin.val_succ]; have := s.2; have := t.2; omega
                by_cases hs : s.1 < L
                · rw [dif_tF (hiff.mpr hs), dif_tF hs]
                  congr 1 <;> exact Fin.ext (by simp; omega)
                · rw [dif_fF (fun h ↦ hs (hiff.mp h)), dif_fF hs]
              rw [Finset.sum_congr rfl (fun s _ ↦ hsplitL s)]
              rw [← Finset.sum_filter_of_ne (p := fun s : Fin m ↦ s.1 < L) (fun s _ hne ↦ by
                by_contra hns; exact hne (dif_fF hns))]
              symm
              refine Finset.sum_nbij (fun k : Fin L ↦ (⟨k.1, by have := k.2; omega⟩ : Fin m))
                (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩)
                (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
                (fun s hs ↦ ⟨⟨s.1, (Finset.mem_filter.mp hs).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
                (fun k _ ↦ by simp only [Fin.val_mk]; rw [dif_tF k.2])
            exact htail
          · rw [dif_fF h2]
            apply Finset.sum_eq_zero; intro s _
            rw [dif_fF (by simp only [Fin.val_succ]; have := s.2; omega)]
        rw [hsum0]; abel
      · rw [dif_fF hr0]
        by_cases htb : t.1 < b
        · rw [dif_fF (by omega : ¬ (b ≤ t.1)), zero_add, dif_tF ⟨by omega, htb⟩]
          set L1 := min (m - (r.1 - 1)) (t.1 / 2 + 1)
          have hL1pos : 0 < L1 := by have := r.2; omega
          have hdecomp :
              (∑ k : Fin L1, w ⟨t.1 - 2 * k.1, by have := t.2; omega⟩ ⟨r.1 - 1 + 1 + k.1, by have := k.2; omega⟩) =
              w t r + (if h2 : r.1 < m ∧ 2 ≤ t.1 then
                ∑ k : Fin (min (m - r.1) ((t.1 - 2) / 2 + 1)),
                  w ⟨t.1 - 2 - 2 * k.1, by have := t.2; omega⟩ ⟨r.1 + 1 + k.1, by have := k.2; omega⟩
              else 0) := by
            have hcast : L1 = (if r.1 < m ∧ 2 ≤ t.1 then min (m - r.1) ((t.1 - 2) / 2 + 1) else 0) + 1 := by
              split_ifs <;> omega
            have h1 : (∑ k : Fin L1, w ⟨t.1 - 2 * k.1, by have := t.2; omega⟩ ⟨r.1 - 1 + 1 + k.1, by have := k.2; omega⟩) =
                ∑ k : Fin ((if r.1 < m ∧ 2 ≤ t.1 then min (m - r.1) ((t.1 - 2) / 2 + 1) else 0) + 1),
                  w ⟨t.1 - 2 * k.1, by have := t.2; omega⟩ ⟨r.1 - 1 + 1 + k.1, by have := k.2; omega⟩ :=
              Finset.sum_equiv (finCongr hcast)
                (fun _ ↦ ⟨fun _ ↦ Finset.mem_univ _, fun _ ↦ Finset.mem_univ _⟩)
                (fun _ _ ↦ rfl)
            rw [h1, Fin.sum_univ_succ]
            simp only [Fin.val_zero]
            have hhead : w ⟨t.1 - 2 * 0, by have := t.2; omega⟩
                ⟨r.1 - 1 + 1 + 0, by have := r.2; omega⟩ = w t r := by
              congr 1 <;> exact Fin.ext (by simp; omega)
            rw [hhead]; congr 1
            by_cases h2 : r.1 < m ∧ 2 ≤ t.1
            · rw [dif_tF h2]
              refine Finset.sum_equiv (finCongr (by simp [h2]))
                (fun _ ↦ ⟨fun _ ↦ Finset.mem_univ _, fun _ ↦ Finset.mem_univ _⟩) (fun k _ ↦ ?_)
              congr 1 <;> exact Fin.ext (by simp [finCongr]; omega)
            · rw [dif_fF h2]
              have hlen0 : (if r.1 < m ∧ 2 ≤ t.1 then min (m - r.1) ((t.1 - 2) / 2 + 1) else 0) = 0 := by simp [h2]
              exact Finset.sum_eq_zero fun k _ ↦ by exfalso; have := k.2; omega
          rw [hdecomp]; abel
        · rw [dif_tF (by omega : b ≤ t.1), dif_fF (by omega : ¬ (0 < r.1 ∧ t.1 < b)), zero_sub]
          have hsumr : (∑ s : Fin (m + 1), if h : 2 * s.1 ≤ 2 * r.1 + t.1 ∧ 2 * r.1 + t.1 - 2 * s.1 < b + 2 then
                w ⟨2 * r.1 + t.1 - 2 * s.1, h.2⟩ s else 0) =
              w t r + (if h2 : r.1 < m ∧ 2 ≤ t.1 then
                ∑ k : Fin (min (m - r.1) ((t.1 - 2) / 2 + 1)),
                  w ⟨t.1 - 2 - 2 * k.1, by have := t.2; omega⟩ ⟨r.1 + 1 + k.1, by have := k.2; omega⟩
              else 0) := by
            have h2iff : ∀ s : Fin (m + 1),
                (2 * s.1 ≤ 2 * r.1 + t.1 ∧ 2 * r.1 + t.1 - 2 * s.1 < b + 2) ↔
                (r.1 ≤ s.1 ∧ 2 * (s.1 - r.1) ≤ t.1) := by
              intro s; have := t.2; omega
            have hzero_lt : ∀ s : Fin (m + 1), s.1 < r.1 →
                (if h : 2 * s.1 ≤ 2 * r.1 + t.1 ∧ 2 * r.1 + t.1 - 2 * s.1 < b + 2 then
                  w ⟨2 * r.1 + t.1 - 2 * s.1, h.2⟩ s else 0) = 0 := fun s hs ↦
              dif_fF (fun h ↦ by have := (h2iff s).mp h; omega)
            -- Rewrite the sum by separating `s = r` and `s > r`
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
            have hhead : (if h : 2 * r.1 ≤ 2 * r.1 + t.1 ∧ 2 * r.1 + t.1 - 2 * r.1 < b + 2 then
                w ⟨2 * r.1 + t.1 - 2 * r.1, h.2⟩ r else 0) = w t r := by
              rw [dif_tF (by have := t.2; omega)]
              congr 1; exact Fin.ext (by dsimp; omega)
            rw [hhead]; congr 1
            by_cases h2 : r.1 < m ∧ 2 ≤ t.1
            · rw [dif_tF h2]
              set L := min (m - r.1) ((t.1 - 2) / 2 + 1)
              have hsplitL : ∀ s ∈ (Finset.univ : Finset (Fin (m + 1))).erase r,
                  (if h : 2 * s.1 ≤ 2 * r.1 + t.1 ∧ 2 * r.1 + t.1 - 2 * s.1 < b + 2 then
                    w ⟨2 * r.1 + t.1 - 2 * s.1, h.2⟩ s else 0) =
                  (if h : r.1 + 1 ≤ s.1 ∧ s.1 - (r.1 + 1) < L then
                    w ⟨2 * r.1 + t.1 - 2 * s.1, by have := t.2; omega⟩ s else 0) := by
                intro s hs
                have hne : s.1 ≠ r.1 := fun h ↦ (Finset.mem_erase.mp hs).1 (Fin.ext h)
                have hiff : (2 * s.1 ≤ 2 * r.1 + t.1 ∧ 2 * r.1 + t.1 - 2 * s.1 < b + 2) ↔
                    (r.1 + 1 ≤ s.1 ∧ s.1 - (r.1 + 1) < L) := by
                  have := s.2; have := t.2; omega
                by_cases h : r.1 + 1 ≤ s.1 ∧ s.1 - (r.1 + 1) < L
                · rw [dif_tF (hiff.mpr h), dif_tF h]
                · rw [dif_fF (fun ha ↦ h (hiff.mp ha)), dif_fF h]
              rw [Finset.sum_congr rfl hsplitL,
                ← Finset.sum_filter_of_ne (p := fun s : Fin (m + 1) ↦ r.1 + 1 ≤ s.1 ∧ s.1 - (r.1 + 1) < L)
                  (fun s _ hne ↦ by by_contra hns; exact hne (dif_fF hns))]
              symm
              refine Finset.sum_nbij (fun k : Fin L ↦ (⟨r.1 + 1 + k.1, by have := k.2; omega⟩ : Fin (m + 1)))
                (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
                  ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩,
                  by simp only [Fin.val_mk]; omega⟩)
                (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
                (fun s hs ↦ by
                  have hf := (Finset.mem_filter.mp hs).2
                  exact ⟨⟨s.1 - (r.1 + 1), hf.2⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
                (fun k _ ↦ by
                  simp only [Fin.val_mk]
                  rw [dif_tF (by have := k.2; omega)]
                  congr 1; exact Fin.ext (by dsimp; omega))
            · rw [dif_fF h2]
              apply Finset.sum_eq_zero; intro s hs
              have hne : s ≠ r := (Finset.mem_erase.mp hs).1
              have hne' : s.1 ≠ r.1 := fun h ↦ hne (Fin.ext h)
              rw [dif_fF (fun h ↦ by have := (h2iff s).mp h; have := s.2; omega)]
          rw [hsumr]; abel)

end ThreeTermAndStep2

/-! ### Section 2: `Hom2` target-splitting and `F = F^{(O)} ⋉ F^{(P)}` decomposition -/

section SplitFOFP

/-- Split `Fin (a + b) → R` into `(Fin a → R) × (Fin b → R)`. -/
def finAddSplitEquiv (a b : ℕ) : (Fin (a + b) → R) ≃ₗ[R] (Fin a → R) × (Fin b → R) where
  toFun v := (fun k ↦ v ⟨k.1, by omega⟩, fun k ↦ v ⟨a + k.1, by omega⟩)
  invFun p k := if h : k.1 < a then p.1 ⟨k.1, h⟩ else p.2 ⟨k.1 - a, by have := k.2; omega⟩
  left_inv v := funext fun k ↦ by
    dsimp only
    by_cases h : k.1 < a
    · rw [dif_tF h]
    · rw [dif_fF h]; exact congrArg v (Fin.ext (by dsimp; omega))
  right_inv p := Prod.ext
    (funext fun k ↦ by dsimp only; rw [dif_tF k.2])
    (funext fun k ↦ by
      dsimp only
      rw [dif_fF (by omega : ¬ (a + k.1 < a))]
      exact congrArg p.2 (Fin.ext (by dsimp; omega)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Split the degree-0 codomain of `Hom2 R a0 a1 (b0P + b0O) b1 d` into the `𝒪(2)` part
`Hom2 R a0 a1 b0O 0 d` (first) and the `P_j(1)` part `Hom2 R a0 a1 b0P b1 d` (second). -/
def hom2SplitCod0Equiv (a0 a1 b0P b0O b1 : ℕ) (d : ℤ) :
    Hom2 R a0 a1 (b0P + b0O) b1 d ≃ₗ[R]
      Hom2 R a0 a1 b0O 0 d × Hom2 R a0 a1 b0P b1 d where
  toFun f :=
    ({ f00 := fun h ↦ ((LinearMap.snd R _ _).comp (finAddSplitEquiv R b0P b0O).toLinearMap).comp (f.f00 h)
       f11 := fun _ ↦ 0
       f01 := fun _ ↦ 0
       f10 := fun h ↦ ((LinearMap.snd R _ _).comp (finAddSplitEquiv R b0P b0O).toLinearMap).comp (f.f10 h) },
     { f00 := fun h ↦ ((LinearMap.fst R _ _).comp (finAddSplitEquiv R b0P b0O).toLinearMap).comp (f.f00 h)
       f11 := f.f11
       f01 := f.f01
       f10 := fun h ↦ ((LinearMap.fst R _ _).comp (finAddSplitEquiv R b0P b0O).toLinearMap).comp (f.f10 h) })
  invFun p :=
    { f00 := fun h ↦ (finAddSplitEquiv R b0P b0O).symm.toLinearMap.comp ((p.2.f00 h).prod (p.1.f00 h))
      f11 := p.2.f11
      f01 := p.2.f01
      f10 := fun h ↦ (finAddSplitEquiv R b0P b0O).symm.toLinearMap.comp ((p.2.f10 h).prod (p.1.f10 h)) }
  left_inv f := by
    apply Hom2.ext
    · funext h; apply LinearMap.ext; intro v
      exact (finAddSplitEquiv R b0P b0O).symm_apply_apply (f.f00 h v)
    · rfl
    · rfl
    · funext h; apply LinearMap.ext; intro v
      exact (finAddSplitEquiv R b0P b0O).symm_apply_apply (f.f10 h v)
  right_inv p := by
    refine Prod.ext (Hom2.ext ?_ ?_ ?_ ?_) (Hom2.ext ?_ rfl rfl ?_)
    · funext h; apply LinearMap.ext; intro v
      change ((finAddSplitEquiv R b0P b0O) ((finAddSplitEquiv R b0P b0O).symm (p.2.f00 h v, p.1.f00 h v))).2 = _
      rw [(finAddSplitEquiv R b0P b0O).apply_symm_apply]
    · funext _; apply LinearMap.ext; intro _; funext t; exact t.elim0
    · funext _; apply LinearMap.ext; intro _; funext t; exact t.elim0
    · funext h; apply LinearMap.ext; intro v
      change ((finAddSplitEquiv R b0P b0O) ((finAddSplitEquiv R b0P b0O).symm (p.2.f10 h v, p.1.f10 h v))).2 = _
      rw [(finAddSplitEquiv R b0P b0O).apply_symm_apply]
    · funext h; apply LinearMap.ext; intro v
      change ((finAddSplitEquiv R b0P b0O) ((finAddSplitEquiv R b0P b0O).symm (p.2.f00 h v, p.1.f00 h v))).1 = _
      rw [(finAddSplitEquiv R b0P b0O).apply_symm_apply]
    · funext h; apply LinearMap.ext; intro v
      change ((finAddSplitEquiv R b0P b0O) ((finAddSplitEquiv R b0P b0O).symm (p.2.f10 h v, p.1.f10 h v))).1 = _
      rw [(finAddSplitEquiv R b0P b0O).apply_symm_apply]
  map_add' f g := Prod.ext
    (Hom2.ext (funext fun _ ↦ LinearMap.ext fun _ ↦ funext fun _ ↦ rfl)
      (funext fun _ ↦ LinearMap.ext fun _ ↦ funext fun t ↦ t.elim0)
      (funext fun _ ↦ LinearMap.ext fun _ ↦ funext fun t ↦ t.elim0)
      (funext fun _ ↦ LinearMap.ext fun _ ↦ funext fun _ ↦ rfl))
    (Hom2.ext (funext fun _ ↦ LinearMap.ext fun _ ↦ funext fun _ ↦ rfl)
      rfl rfl
      (funext fun _ ↦ LinearMap.ext fun _ ↦ funext fun _ ↦ rfl))
  map_smul' c f := Prod.ext
    (Hom2.ext (funext fun _ ↦ LinearMap.ext fun _ ↦ funext fun _ ↦ rfl)
      (funext fun _ ↦ LinearMap.ext fun _ ↦ funext fun t ↦ t.elim0)
      (funext fun _ ↦ LinearMap.ext fun _ ↦ funext fun t ↦ t.elim0)
      (funext fun _ ↦ LinearMap.ext fun _ ↦ funext fun _ ↦ rfl))
    (Hom2.ext (funext fun _ ↦ LinearMap.ext fun _ ↦ funext fun _ ↦ rfl)
      rfl rfl
      (funext fun _ ↦ LinearMap.ext fun _ ↦ funext fun _ ↦ rfl))

private lemma hom2SplitCod0Equiv_symm_fst_toLM {a0 a1 b0P b0O b1 : ℕ} {d : ℤ}
    (f : Hom2 R a0 a1 b0O 0 d) (v : (Fin a0 → R) × (Fin a1 → R)) :
    ((hom2SplitCod0Equiv R a0 a1 b0P b0O b1 d).symm (f, 0)).toLM v =
      ((finAddSplitEquiv R b0P b0O).symm (0, (f.toLM v).1), 0) := by
  dsimp only [hom2SplitCod0Equiv, LinearEquiv.coe_symm_mk, Hom2.toLM, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with h0 h1 hm1
  · exact Prod.ext (funext fun k ↦ by dsimp [finAddSplitEquiv]; split_ifs <;> rfl) rfl
  · exact Prod.ext (funext fun k ↦ by dsimp [finAddSplitEquiv]; split_ifs <;> rfl) rfl
  · exact Prod.ext (funext fun k ↦ by dsimp [finAddSplitEquiv]; split_ifs <;> rfl) rfl
  · exact Prod.ext (funext fun k ↦ by dsimp [finAddSplitEquiv]; split_ifs <;> rfl) rfl

/-- Embed `LayerFX R i j s` into `P1Var0 R i j s` with all other coordinates `0`. -/
def layerFToP1Var (i j : ℕ) (s : ℤ) (x : LayerFX R i j s) : P1Var0 R i j s :=
  coordToP1Var R i j s ((fullCoordSplitEquiv R i j s).symm (((x, 0), 0), 0))

lemma p1VVal_layerFToP1Var {i j : ℕ} {s : ℤ} (x : LayerFX R i j s) :
    p1VVal (layerFToP1Var R i j s x) = 0 := by
  apply LinearMap.ext; intro v; funext w
  dsimp only [layerFToP1Var]
  rw [p1VVal_coordToP1Var]
  change (0 : VHom R i j w s).toLM (v w) = 0
  rw [Hom2.toLM_zero, LinearMap.zero_apply]

lemma p1AVal_layerFToP1Var_of_layer0 {i j : ℕ} {s : ℤ} (x : LayerFX R i j s)
    (l : P1Label0) (hl : labelLayer l.1 = 0) (v : (graphRaw R i).Carrier) :
    p1AVal (layerFToP1Var R i j s x) (pA R (withPin := false) l.1 l.2) v =
      singleV R (graphRaw R j) l.1.src ((x ⟨l, hl⟩).toLM (v l.1.tgt)) := by
  dsimp only [layerFToP1Var]
  rw [p1AVal_coordToP1Var, fullCoordSplitEquiv_symm_snd_0 R (((x, 0), 0), 0) l hl]

lemma p1AVal_layerFToP1Var_of_ne0 {i j : ℕ} {s : ℤ} (x : LayerFX R i j s)
    (l : P1Label0) (hl : labelLayer l.1 ≠ 0) (v : (graphRaw R i).Carrier) :
    p1AVal (layerFToP1Var R i j s x) (pA R (withPin := false) l.1 l.2) v = 0 := by
  dsimp only [layerFToP1Var]
  rw [p1AVal_coordToP1Var]
  have h4 : (labelLayer l.1).1 < 4 := (labelLayer l.1).2
  have h0 : (labelLayer l.1).1 ≠ 0 := fun h ↦ hl (Fin.ext h)
  have hcases : labelLayer l.1 = 1 ∨ labelLayer l.1 = 2 ∨ labelLayer l.1 = 3 := by
    have : (labelLayer l.1).1 = 1 ∨ (labelLayer l.1).1 = 2 ∨ (labelLayer l.1).1 = 3 := by omega
    rcases this with h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Fin.ext h))
  rcases hcases with h1 | h2 | h3
  · rw [fullCoordSplitEquiv_symm_snd_1 R (((x, 0), 0), 0) l h1]
    change singleV R (graphRaw R j) l.1.src ((0 : AHom R i j l s).toLM (v l.1.tgt)) = 0
    rw [Hom2.toLM_zero, LinearMap.zero_apply, map_zero]
  · rw [fullCoordSplitEquiv_symm_snd_2 R (((x, 0), 0), 0) l h2]
    change singleV R (graphRaw R j) l.1.src ((0 : AHom R i j l s).toLM (v l.1.tgt)) = 0
    rw [Hom2.toLM_zero, LinearMap.zero_apply, map_zero]
  · rw [fullCoordSplitEquiv_symm_snd_3 R (((x, 0), 0), 0) l h3]
    change singleV R (graphRaw R j) l.1.src ((0 : AHom R i j l s).toLM (v l.1.tgt)) = 0
    rw [Hom2.toLM_zero, LinearMap.zero_apply, map_zero]

/-- Degree-0 input to degree-1 output (`f01`) version of `p1VarD_coord_f00_of_zeroV`. -/
lemma p1VarD_coord_f01_of_zeroV {i j : ℕ} {s : ℤ} (f : P1Var0 R i j s) (l : P1Label0)
    (hv : ∀ x, (graphRaw R j).labelEnd l.1 (p1VVal f x) = p1VVal f ((graphRaw R i).labelEnd l.1 x))
    (hd : l.1.deg + (s + 1 - 1) = 1) (v : Fin (graphDim0 i l.1.tgt) → R) :
    ((p1VarToCoord R i j (s + 1) (p1VarD f)).2 l).f01 ⟨hd⟩ v =
      gradedSign R s • (p1AVal f (p1LabelBoundary R (withPin := false) l.1)
        (singleV R (graphRaw R i) l.1.tgt (v, 0)) l.1.src).2 := by
  change (p1AVal (p1VarD f) (pA R (withPin := false) l.1 l.2)
    (singleV R (graphRaw R i) l.1.tgt (v, 0)) l.1.src).2 = _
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

/-- Degree-1 input to degree-1 output (`f11`) version of `p1VarD_coord_f10_of_zeroV`. -/
lemma p1VarD_coord_f11_of_zeroV {i j : ℕ} {s : ℤ} (f : P1Var0 R i j s) (l : P1Label0)
    (hv : ∀ x, (graphRaw R j).labelEnd l.1 (p1VVal f x) = p1VVal f ((graphRaw R i).labelEnd l.1 x))
    (hd : l.1.deg + (s + 1 - 1) = 0) (v : Fin (graphDim1 i l.1.tgt) → R) :
    ((p1VarToCoord R i j (s + 1) (p1VarD f)).2 l).f11 ⟨hd⟩ v =
      -(gradedSign R s • (p1AVal f (p1LabelBoundary R (withPin := false) l.1)
        (singleV R (graphRaw R i) l.1.tgt (0, v)) l.1.src).2) := by
  change (p1AVal (p1VarD f) (pA R (withPin := false) l.1 l.2)
    (singleV R (graphRaw R i) l.1.tgt (0, v)) l.1.src).2 = _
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

/-- `FO_0` (`tgt = 0` inside `F^{(O)}`): `(iota00_O, iota01_O)`, `(iotaR0_O, iotaRX_O, iotaRY_O)`, `rel5S`. -/
abbrev FO0X (i j : ℕ) (s : ℤ) : Type :=
  (Hom2 R (graphDim0 i 0) (graphDim1 i 0) 3 0 (0 + (s - 1)) ×
   Hom2 R (graphDim0 i 0) (graphDim1 i 0) 3 0 (0 + (s - 1))) ×
  (Hom2 R (graphDim0 i 0) (graphDim1 i 0) 4 0 (-1 + (s - 1)) ×
   Hom2 R (graphDim0 i 0) (graphDim1 i 0) 4 0 (-1 + (s - 1)) ×
   Hom2 R (graphDim0 i 0) (graphDim1 i 0) 4 0 (-1 + (s - 1))) ×
  (Fin 6 → AHom R i j ⟨.rel5S 0, rfl⟩ s)

/-- `FO_1` (`tgt = 1` inside `F^{(O)}`): `iota1_O` and `rel5`. -/
abbrev FO1X (i j : ℕ) (s : ℤ) : Type :=
  Hom2 R (graphDim0 i 1) (graphDim1 i 1) 4 0 (0 + (s - 1)) ×
  (Fin 4 → AHom R i j ⟨.rel5 0, rfl⟩ s)

/-- Subcomplex carrier `F^{(O)} = FO_0 × FO_1`. -/
abbrev FOX (i j : ℕ) (s : ℤ) : Type :=
  FO0X R i j s × FO1X R i j s

/-- `FP_0` (`tgt = 0` inside `F^{(P)}`): `iota00_P, iota01_P`, `iotaR0_P, iotaRX_P, iotaRY_P`,
`rel6S`, `rel7_0`, `rel7S true, rel7S false`. -/
abbrev FP0X (i j : ℕ) (s : ℤ) : Type :=
  (Hom2 R (graphDim0 i 0) (graphDim1 i 0) (r1Dim0_2 j) (graphDim1 j 2) (0 + (s - 1)) ×
   Hom2 R (graphDim0 i 0) (graphDim1 i 0) (r1Dim0_2 j) (graphDim1 j 2) (0 + (s - 1))) ×
  (Hom2 R (graphDim0 i 0) (graphDim1 i 0) (r1Dim0_3 j) (graphDim1 j 3) (-1 + (s - 1)) ×
   Hom2 R (graphDim0 i 0) (graphDim1 i 0) (r1Dim0_3 j) (graphDim1 j 3) (-1 + (s - 1)) ×
   Hom2 R (graphDim0 i 0) (graphDim1 i 0) (r1Dim0_3 j) (graphDim1 j 3) (-1 + (s - 1))) ×
  (Fin 5 → AHom R i j ⟨.rel6S 0, rfl⟩ s) ×
  AHom R i j ⟨.rel7_0, rfl⟩ s ×
  (AHom R i j ⟨.rel7S true, rfl⟩ s × AHom R i j ⟨.rel7S false, rfl⟩ s)

/-- `FP_1` (`tgt = 1` inside `F^{(P)}`): `iota1_P`, `rel6`, `rel7_1`. -/
abbrev FP1X (i j : ℕ) (s : ℤ) : Type :=
  Hom2 R (graphDim0 i 1) (graphDim1 i 1) (r1Dim0_3 j) (graphDim1 j 3) (0 + (s - 1)) ×
  (Fin 3 → AHom R i j ⟨.rel6 0, rfl⟩ s) ×
  AHom R i j ⟨.rel7_1, rfl⟩ s

/-- Quotient carrier `F^{(P)} = FP_0 × FP_1`. -/
abbrev FPX (i j : ℕ) (s : ℤ) : Type :=
  FP0X R i j s × FP1X R i j s

lemma labelLayer_abv_ne_zero (w : Fin 3) (k : Fin 3) : labelLayer (.abv w k) ≠ 0 := by
  fin_cases w <;> simp [labelLayer]

lemma labelLayer_abvR_ne_zero (w : Fin 3) (k : Fin 4) : labelLayer (.abvR w k) ≠ 0 := by
  fin_cases w <;> simp [labelLayer]

/-- Linear equivalence splitting `LayerFX R i j s ≃ₗ[R] FOX R i j s × FPX R i j s`. -/
def layerFSplitEquiv (i j : ℕ) (s : ℤ) :
    LayerFX R i j s ≃ₗ[R] FOX R i j s × FPX R i j s where
  toFun x :=
    let e2 := hom2SplitCod0Equiv R (graphDim0 i 0) (graphDim1 i 0) (r1Dim0_2 j) 3 (graphDim1 j 2) (0 + (s - 1))
    let e3_0 := hom2SplitCod0Equiv R (graphDim0 i 0) (graphDim1 i 0) (r1Dim0_3 j) 4 (graphDim1 j 3) (-1 + (s - 1))
    let e3_1 := hom2SplitCod0Equiv R (graphDim0 i 1) (graphDim1 i 1) (r1Dim0_3 j) 4 (graphDim1 j 3) (0 + (s - 1))
    let i00 := e2 (x ⟨⟨.iota00, rfl⟩, rfl⟩)
    let i01 := e2 (x ⟨⟨.iota01, rfl⟩, rfl⟩)
    let iR0 := e3_0 (x ⟨⟨.iotaR0, rfl⟩, rfl⟩)
    let iRX := e3_0 (x ⟨⟨.iotaRX, rfl⟩, rfl⟩)
    let iRY := e3_0 (x ⟨⟨.iotaRY, rfl⟩, rfl⟩)
    let i1 := e3_1 (x ⟨⟨.iota1, rfl⟩, rfl⟩)
    ((((i00.1, i01.1), (iR0.1, iRX.1, iRY.1), fun k ↦ x ⟨⟨.rel5S k, rfl⟩, rfl⟩),
      (i1.1, fun k ↦ x ⟨⟨.rel5 k, rfl⟩, rfl⟩)),
     (((i00.2, i01.2), (iR0.2, iRX.2, iRY.2), fun k ↦ x ⟨⟨.rel6S k, rfl⟩, rfl⟩,
       x ⟨⟨.rel7_0, rfl⟩, rfl⟩, (x ⟨⟨.rel7S true, rfl⟩, rfl⟩, x ⟨⟨.rel7S false, rfl⟩, rfl⟩)),
      (i1.2, fun k ↦ x ⟨⟨.rel6 k, rfl⟩, rfl⟩, x ⟨⟨.rel7_1, rfl⟩, rfl⟩)))
  invFun p l :=
    let e2 := hom2SplitCod0Equiv R (graphDim0 i 0) (graphDim1 i 0) (r1Dim0_2 j) 3 (graphDim1 j 2) (0 + (s - 1))
    let e3_0 := hom2SplitCod0Equiv R (graphDim0 i 0) (graphDim1 i 0) (r1Dim0_3 j) 4 (graphDim1 j 3) (-1 + (s - 1))
    let e3_1 := hom2SplitCod0Equiv R (graphDim0 i 1) (graphDim1 i 1) (r1Dim0_3 j) 4 (graphDim1 j 3) (0 + (s - 1))
    match l with
    | ⟨⟨.iota1, _⟩, _⟩ => e3_1.symm (p.1.2.1, p.2.2.1)
    | ⟨⟨.iota00, _⟩, _⟩ => e2.symm (p.1.1.1.1, p.2.1.1.1)
    | ⟨⟨.iota01, _⟩, _⟩ => e2.symm (p.1.1.1.2, p.2.1.1.2)
    | ⟨⟨.iotaR0, _⟩, _⟩ => e3_0.symm (p.1.1.2.1.1, p.2.1.2.1.1)
    | ⟨⟨.iotaRX, _⟩, _⟩ => e3_0.symm (p.1.1.2.1.2.1, p.2.1.2.1.2.1)
    | ⟨⟨.iotaRY, _⟩, _⟩ => e3_0.symm (p.1.1.2.1.2.2, p.2.1.2.1.2.2)
    | ⟨⟨.rel5 k, _⟩, _⟩ => p.1.2.2 k
    | ⟨⟨.rel5S k, _⟩, _⟩ => p.1.1.2.2 k
    | ⟨⟨.rel6 k, _⟩, _⟩ => p.2.2.2.1 k
    | ⟨⟨.rel6S k, _⟩, _⟩ => p.2.1.2.2.1 k
    | ⟨⟨.rel7_1, _⟩, _⟩ => p.2.2.2.2
    | ⟨⟨.rel7_0, _⟩, _⟩ => p.2.1.2.2.2.1
    | ⟨⟨.rel7S true, _⟩, _⟩ => p.2.1.2.2.2.2.1
    | ⟨⟨.rel7S false, _⟩, _⟩ => p.2.1.2.2.2.2.2
    | ⟨⟨.abv w k, _⟩, h⟩ => absurd h (labelLayer_abv_ne_zero w k)
    | ⟨⟨.abvR w k, _⟩, h⟩ => absurd h (labelLayer_abvR_ne_zero w k)
    | ⟨⟨.kron _ _, _⟩, h⟩ | ⟨⟨.h1, _⟩, h⟩ | ⟨⟨.h0, _⟩, h⟩
    | ⟨⟨.c _, _⟩, h⟩ | ⟨⟨.cR _, _⟩, h⟩ | ⟨⟨.mn _, _⟩, h⟩
    | ⟨⟨.mnR _ _, _⟩, h⟩ | ⟨⟨.t, _⟩, h⟩ | ⟨⟨.g, _⟩, h⟩ | ⟨⟨.eta, _⟩, h⟩
    | ⟨⟨.q _ _, _⟩, h⟩ | ⟨⟨.qR _ _, _⟩, h⟩ | ⟨⟨.vz _ _, _⟩, h⟩ | ⟨⟨.vzR _ _, _⟩, h⟩
    | ⟨⟨.rel1 _, _⟩, h⟩ | ⟨⟨.rel1S _, _⟩, h⟩ | ⟨⟨.rel2, _⟩, h⟩ | ⟨⟨.rel2S, _⟩, h⟩
    | ⟨⟨.rel3 _, _⟩, h⟩ | ⟨⟨.rel3S _, _⟩, h⟩ | ⟨⟨.rel4 _, _⟩, h⟩ | ⟨⟨.rel4S _, _⟩, h⟩
    | ⟨⟨.rel4U _, _⟩, h⟩ | ⟨⟨.rel4W, _⟩, h⟩ => (by simp [labelLayer] at h)
  left_inv x := funext fun ⟨⟨l, hl0⟩, hl⟩ ↦ by
    cases l with
    | iota1 => exact (hom2SplitCod0Equiv R _ _ _ _ _ _).symm_apply_apply _
    | iota00 => exact (hom2SplitCod0Equiv R _ _ _ _ _ _).symm_apply_apply _
    | iota01 => exact (hom2SplitCod0Equiv R _ _ _ _ _ _).symm_apply_apply _
    | iotaR0 => exact (hom2SplitCod0Equiv R _ _ _ _ _ _).symm_apply_apply _
    | iotaRX => exact (hom2SplitCod0Equiv R _ _ _ _ _ _).symm_apply_apply _
    | iotaRY => exact (hom2SplitCod0Equiv R _ _ _ _ _ _).symm_apply_apply _
    | rel5 _ | rel5S _ | rel6 _ | rel6S _ | rel7_1 | rel7_0 => rfl
    | rel7S isX => cases isX <;> rfl
    | abv w _ | abvR w _ => fin_cases w <;> simp [labelLayer] at hl
    | _ => simp [labelLayer] at hl
  right_inv p := by
    dsimp only
    simp only [LinearEquiv.apply_symm_apply]
  map_add' x y := by
    dsimp only
    simp only [Pi.add_apply, map_add, Prod.fst_add, Prod.snd_add]
    rfl
  map_smul' c x := by
    dsimp only
    simp only [Pi.smul_apply, map_smul, Prod.smul_fst, Prod.smul_snd]
    rfl

/-- Helper: when `graphAct00/11/10` vanish on `l`, `(graphRaw R n).labelEnd l = 0`. -/
private lemma graphRaw_labelEnd_eq_zero (n : ℕ) (l : P1Label)
    (h0 : ∀ hd : l.deg = 0, graphAct00 R n l hd = 0 ∧ graphAct11 R n l hd = 0)
    (h1 : ∀ hd : l.deg = -1, graphAct10 R n l hd = 0) :
    (graphRaw R n).labelEnd l = 0 := by
  apply LinearMap.ext; intro x; funext w
  by_cases hw : w = l.src
  · subst hw; rw [(graphRaw R n).labelEnd_apply_self]
    change (if hd0 : l.deg = 0 then (graphAct00 R n l hd0 (x l.tgt).1, graphAct11 R n l hd0 (x l.tgt).2)
      else if hd1 : l.deg = -1 then (graphAct10 R n l hd1 (x l.tgt).2, 0) else 0) = 0
    split_ifs with hd0 hd1
    · rw [(h0 hd0).1, (h0 hd0).2]; rfl
    · rw [h1 hd1]; rfl
    · rfl
  · rw [(graphRaw R n).labelEnd_apply_ne hw]; rfl

/-- `kron 1 true/false` on `L_j` preserves the `𝒪(2)` summand (`r1Dim0_2 j ≤ k` → `r1Dim0_3 j ≤ k`),
acting as `polyMulX R 3` / `polyMulY R 3` on the `𝒪(2)` coordinates. -/
private lemma graphRaw_kron1_on_O (j : ℕ) (isX : Bool) (v : Fin 3 → R) :
    ((graphRaw R j).labelEnd (.kron 1 isX)
      (singleV R (graphRaw R j) 2 ((finAddSplitEquiv R (r1Dim0_2 j) 3).symm (0, v), 0))) 3 =
    ((finAddSplitEquiv R (r1Dim0_3 j) 4).symm (0, if isX then polyMulX R 3 v else polyMulY R 3 v), 0) := by
  rw [(graphRaw R j).labelEnd_apply_self]
  change (if h0 : (0 : ℤ) = 0 then
      (graphAct00 R j (.kron 1 isX) rfl ((singleV R (graphRaw R j) 2 _ 2).1),
       graphAct11 R j (.kron 1 isX) rfl ((singleV R (graphRaw R j) 2 _ 2).2))
    else _) = _
  rw [dif_tF rfl, singleV_apply_self]
  refine Prod.ext (funext fun k ↦ ?_) (map_zero _)
  rcases j with _ | _ | _ | n <;> cases isX <;>
    · dsimp only [graphDim0, r1Dim0_2, r1Dim0_3] at k ⊢
      fin_cases k <;> simp [graphAct00, r1Dim0_2, r1Dim0_3, finAddSplitEquiv, mkLM, polyMulX, polyMulY] <;> rfl

/-- `abv 0 k` and `abv 1 k` vanish on the `𝒪(2)` summand of vertex `3`. -/
private lemma graphRaw_abv_on_O (j : ℕ) (w : Fin 2) (k : Fin 3) (v : Fin 4 → R) :
    (graphRaw R j).labelEnd (.abv w.castSucc k)
      (singleV R (graphRaw R j) 3 ((finAddSplitEquiv R (r1Dim0_3 j) 4).symm (0, v), 0)) = 0 := by
  funext u
  by_cases hu : u = 4
  · subst hu
    rw [(graphRaw R j).labelEnd_apply_self]
    change (if h0 : (0 : ℤ) = 0 then
        (graphAct00 R j (.abv w.castSucc k) rfl ((singleV R (graphRaw R j) 3 _ 3).1),
         graphAct11 R j (.abv w.castSucc k) rfl ((singleV R (graphRaw R j) 3 _ 3).2))
      else _) = 0
    rw [dif_tF rfl, singleV_apply_self]
    refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0)
    rcases j with _ | _ | _ | n <;> fin_cases w <;> fin_cases k <;>
      simp [graphAct00, r1Dim0_3, finAddSplitEquiv, mkLM]
  · exact (graphRaw R j).labelEnd_apply_ne hu _

/-- `abvR w k` vanishes on degree-0 vectors at vertex `2`. -/
private lemma graphRaw_abvR_on_deg0 (j : ℕ) (w : Fin 3) (k : Fin 4) (v : Fin (graphDim0 j 2) → R) :
    (graphRaw R j).labelEnd (.abvR w k) (singleV R (graphRaw R j) 2 (v, 0)) = 0 := by
  funext u
  by_cases hu : u = 4
  · subst hu
    rw [(graphRaw R j).labelEnd_apply_self]
    change (if h0 : (-1 : ℤ) = 0 then _ else if h1 : (-1 : ℤ) = -1 then
        (graphAct10 R j (.abvR w k) rfl ((singleV R (graphRaw R j) 2 (v, 0) 2).2), 0) else 0) = 0
    rw [dif_fF (by norm_num), dif_tF rfl, singleV_apply_self, map_zero]; rfl
  · exact (graphRaw R j).labelEnd_apply_ne hu _

/-- `c k * t` reads the `k`-th coordinate of the `𝒪(2)` summand of vertex `3`. -/
private lemma graphRaw_c_t_on_O (j : ℕ) (k : Fin 4) (v : Fin 4 → R) :
    (((graphRaw R j).action false (ac R k * at_ R)).unop
      (singleV R (graphRaw R j) 3 ((finAddSplitEquiv R (r1Dim0_3 j) 4).symm (0, v), 0))) 5 =
    (fun _ ↦ v k, 0) := by
  rw [P1ZeroDiffRaw.action_mul, LinearMap.comp_apply, P1ZeroDiffRaw.action_pA, P1ZeroDiffRaw.action_pA]
  have hc : ((graphRaw R j).labelEnd (.c k)
      (singleV R (graphRaw R j) 3 ((finAddSplitEquiv R (r1Dim0_3 j) 4).symm (0, v), 0))) 4 =
      (fun _ ↦ v k, 0) := by
    rw [(graphRaw R j).labelEnd_apply_self]
    change (if h0 : (0 : ℤ) = 0 then
        (graphAct00 R j (.c k) rfl ((singleV R (graphRaw R j) 3 _ 3).1),
         graphAct11 R j (.c k) rfl ((singleV R (graphRaw R j) 3 _ 3).2))
      else _) = _
    rw [dif_tF rfl, singleV_apply_self]
    refine Prod.ext (funext fun _ ↦ ?_) (funext fun r ↦ r.elim0)
    simp only [graphAct00, mkLM, finAddSplitEquiv, LinearEquiv.coe_symm_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [dif_fF (by omega : ¬ (r1Dim0_3 j + k.1 < r1Dim0_3 j))]
    exact congrArg v (Fin.ext (by dsimp; omega))
  rw [(graphRaw R j).labelEnd_apply_self]
  change (if h0 : (0 : ℤ) = 0 then
      (graphAct00 R j .t rfl (((graphRaw R j).labelEnd (.c k) _ 4).1),
       graphAct11 R j .t rfl (((graphRaw R j).labelEnd (.c k) _ 4).2))
    else _) = _
  rw [dif_tF rfl, hc]; exact Prod.ext rfl (funext fun r ↦ r.elim0)

private lemma hom2SplitCod0Equiv_snd_f00 {a0 a1 b00 b01 b1 : ℕ} {d : ℤ}
    (f : Hom2 R a0 a1 (b00 + b01) b1 d) (hd : PLift (d = 0)) (v : Fin a0 → R) (k : Fin b00) :
    ((hom2SplitCod0Equiv R a0 a1 b00 b01 b1 d f).2.f00 hd v) k = f.f00 hd v ⟨k.1, by omega⟩ := rfl

private lemma hom2SplitCod0Equiv_snd_f11 {a0 a1 b00 b01 b1 : ℕ} {d : ℤ}
    (f : Hom2 R a0 a1 (b00 + b01) b1 d) (hd : PLift (d = 0)) (v : Fin a1 → R) :
    (hom2SplitCod0Equiv R a0 a1 b00 b01 b1 d f).2.f11 hd v = f.f11 hd v := rfl

private lemma hom2SplitCod0Equiv_snd_f01 {a0 a1 b00 b01 b1 : ℕ} {d : ℤ}
    (f : Hom2 R a0 a1 (b00 + b01) b1 d) (hd : PLift (d = 1)) (v : Fin a0 → R) :
    (hom2SplitCod0Equiv R a0 a1 b00 b01 b1 d f).2.f01 hd v = f.f01 hd v := rfl

private lemma hom2SplitCod0Equiv_snd_f10 {a0 a1 b00 b01 b1 : ℕ} {d : ℤ}
    (f : Hom2 R a0 a1 (b00 + b01) b1 d) (hd : PLift (d = -1)) (v : Fin a1 → R) (k : Fin b00) :
    ((hom2SplitCod0Equiv R a0 a1 b00 b01 b1 d f).2.f10 hd v) k = f.f10 hd v ⟨k.1, by omega⟩ := rfl

private lemma graphRaw_c_t_on_O_end (j : ℕ) (k : Fin 4) (v : Fin 4 → R) :
    (((graphRaw R j).labelEnd .t ((graphRaw R j).labelEnd (.c k)
      (singleV R (graphRaw R j) 3 ((finAddSplitEquiv R (r1Dim0_3 j) 4).symm (0, v), 0)))) 5).1 0 = v k := by
  have h := congrFun (congrArg Prod.fst (graphRaw_c_t_on_O R j k v)) 0
  rw [map_mul, MulOpposite.unop_mul, mul_apply_eq_comp,
    P1ZeroDiffRaw.action_pA, P1ZeroDiffRaw.action_pA] at h
  exact h

/-- Split `fComplex R i j` into subcomplex `F^{(O)}` and quotient `F^{(P)}`. -/
def splitFO (i j : ℕ) :
    SDR.SplitTwist (fComplex R i j) (FOX R i j) (FPX R i j) :=
  SDR.splitTwist (fComplex R i j) (FOX R i j) (FPX R i j)
    (layerFSplitEquiv R i j)
    (fun s a ↦ by
      set x : LayerFX R i j s := (layerFSplitEquiv R i j s).symm (a, 0)
      set f : P1Var0 R i j s := layerFToP1Var R i j s x
      have hV0 : ∀ (l : P1Label) (v : (graphRaw R i).Carrier),
          (graphRaw R j).labelEnd l (p1VVal f v) = p1VVal f ((graphRaw R i).labelEnd l v) :=
        fun _ _ ↦ by rw [p1VVal_layerFToP1Var]; simp
      have h0_ne0 : ∀ (l : P1Label) (hl0 : l.isPin = false) (hl : labelLayer l ≠ 0)
          (v : (graphRaw R i).Carrier), p1AVal f (pA R (withPin := false) l hl0) v = 0 :=
        fun l hl0 hl ↦ p1AVal_layerFToP1Var_of_ne0 R x ⟨l, hl0⟩ hl
      have h0_rel67 : ∀ (l : P1Label) (hl0 : l.isPin = false) (hl : labelLayer l = 0),
          ((∃ k, l = .rel6 k) ∨ (∃ k, l = .rel6S k) ∨ l = .rel7_1 ∨ l = .rel7_0 ∨ (∃ b, l = .rel7S b)) →
          ∀ v, p1AVal f (pA R (withPin := false) l hl0) v = 0 := by
        intro l hl0 hl h v
        rw [p1AVal_layerFToP1Var_of_layer0 R x ⟨l, hl0⟩ hl v]
        have hx0 : x ⟨⟨l, hl0⟩, hl⟩ = 0 := by
          rcases h with ⟨k, rfl⟩ | ⟨k, rfl⟩ | rfl | rfl | ⟨b, rfl⟩
          · rfl
          · rfl
          · rfl
          · rfl
          · cases b <;> rfl
        rw [hx0, Hom2.toLM_zero, LinearMap.zero_apply, map_zero]
      -- Each `iota*` in `f` lands purely in the `𝒪(2)` summand of vertex `2` or `3`.
      have hiota_O2 : ∀ (l : P1Label) (hl0 : l.isPin = false) (hl : labelLayer l = 0),
          (l = .iota00 ∨ l = .iota01) →
          ∀ v, ∃ w : Fin 3 → R, p1AVal f (pA R (withPin := false) l hl0) v =
            singleV R (graphRaw R j) 2 ((finAddSplitEquiv R (r1Dim0_2 j) 3).symm (0, w), 0) := by
        intro l hl0 hl h v
        rw [p1AVal_layerFToP1Var_of_layer0 R x ⟨l, hl0⟩ hl v]
        rcases h with rfl | rfl
        · exact ⟨(a.1.1.1.toLM (v 0)).1, congrArg _ (hom2SplitCod0Equiv_symm_fst_toLM R a.1.1.1 (v 0))⟩
        · exact ⟨(a.1.1.2.toLM (v 0)).1, congrArg _ (hom2SplitCod0Equiv_symm_fst_toLM R a.1.1.2 (v 0))⟩
      have hiota_O3 : ∀ (l : P1Label) (hl0 : l.isPin = false) (hl : labelLayer l = 0),
          (l = .iota1 ∨ l = .iotaR0 ∨ l = .iotaRX ∨ l = .iotaRY) →
          ∀ v, ∃ w : Fin 4 → R, p1AVal f (pA R (withPin := false) l hl0) v =
            singleV R (graphRaw R j) 3 ((finAddSplitEquiv R (r1Dim0_3 j) 4).symm (0, w), 0) := by
        intro l hl0 hl h v
        rw [p1AVal_layerFToP1Var_of_layer0 R x ⟨l, hl0⟩ hl v]
        rcases h with rfl | rfl | rfl | rfl
        · exact ⟨(a.2.1.toLM (v 1)).1, congrArg _ (hom2SplitCod0Equiv_symm_fst_toLM R a.2.1 (v 1))⟩
        · exact ⟨(a.1.2.1.1.toLM (v 0)).1, congrArg _ (hom2SplitCod0Equiv_symm_fst_toLM R a.1.2.1.1 (v 0))⟩
        · exact ⟨(a.1.2.1.2.1.toLM (v 0)).1, congrArg _ (hom2SplitCod0Equiv_symm_fst_toLM R a.1.2.1.2.1 (v 0))⟩
        · exact ⟨(a.1.2.1.2.2.toLM (v 0)).1, congrArg _ (hom2SplitCod0Equiv_symm_fst_toLM R a.1.2.1.2.2 (v 0))⟩
      -- Helper: `p1AVal f (pA l * b) = 0` when `l ∈ {iota1, iotaR*}` and `b` starts with `abv 0/1` or `abv 2` (acts by 0 on `𝒪(2)`).
      have h_iota3_abv : ∀ (l : P1Label) (hl0 : l.isPin = false) (hl : labelLayer l = 0)
          (_ : l = .iota1 ∨ l = .iotaR0 ∨ l = .iotaRX ∨ l = .iotaRY) (w : Fin 3) (k : Fin 3),
          ∀ v, p1AVal f (pA R (withPin := false) l hl0 * pA R (withPin := false) (.abv w k) rfl) v = 0 := by
        intro l hl0 hl h w k v
        rw [p1AVal_mul_path, h0_ne0 (.abv w k) rfl (labelLayer_abv_ne_zero w k), zero_add, P1ZeroDiffRaw.action_pA]
        obtain ⟨u, hu⟩ := hiota_O3 l hl0 hl h v
        rw [hu]
        fin_cases w
        · exact graphRaw_abv_on_O R j 0 k u
        · exact graphRaw_abv_on_O R j 1 k u
        · have hz : (graphRaw R j).labelEnd (.abv 2 k) = 0 :=
            graphRaw_labelEnd_eq_zero R j (.abv 2 k) (fun _ ↦ ⟨rfl, rfl⟩) (fun h ↦ by dsimp [P1Label.deg] at h; omega)
          change (graphRaw R j).labelEnd (.abv 2 k) _ = 0
          rw [hz]; rfl
      have h_iota2_abvR : ∀ (l : P1Label) (hl0 : l.isPin = false) (hl : labelLayer l = 0)
          (_ : l = .iota00 ∨ l = .iota01) (w : Fin 3) (k : Fin 4),
          ∀ v, p1AVal f (pA R (withPin := false) l hl0 * pA R (withPin := false) (.abvR w k) rfl) v = 0 := by
        intro l hl0 hl h w k v
        rw [p1AVal_mul_path, h0_ne0 (.abvR w k) rfl (labelLayer_abvR_ne_zero w k), zero_add, P1ZeroDiffRaw.action_pA]
        obtain ⟨u, hu⟩ := hiota_O2 l hl0 hl h v
        rw [hu]; exact graphRaw_abvR_on_deg0 R j w k _
      have h_mul_right0 : ∀ {p : pathAlgebra R (P1V false)} (hp : ∀ v, p1AVal f p v = 0)
          (l : P1Label) (hl0 : l.isPin = false) (hl : labelLayer l ≠ 0),
          ∀ v, p1AVal f (p * pA R (withPin := false) l hl0) v = 0 := fun hp l hl0 hl ↦
        p1AVal_mul_zero_of_both R f hp (h0_ne0 l hl0 hl)
      have h_mul_left0 : ∀ (a' : pathAlgebra R (P1V false)) (ha' : ∀ v, p1AVal f a' v = 0)
          {b' : pathAlgebra R (P1V false)} (hb' : ∀ v, p1AVal f b' v = 0),
          ∀ v, p1AVal f (a' * b') v = 0 := fun _ ha' _ hb' ↦ p1AVal_mul_zero_of_both R f ha' hb'
      -- Zero on every non-layer-0 composite (pa*, pb*, spa*, spb*, ag, aM, aN, etc.)
      have hpa : ∀ v, p1AVal f (pa0 R) v = 0 ∧ p1AVal f (pa1 R) v = 0 := fun v ↦
        ⟨p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_ne0 .h1 rfl (by decide))
          (h0_ne0 (.kron 1 true) rfl (by decide))) (h0_ne0 (.abv 0 0) rfl (by decide)) v,
         p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_ne0 .h1 rfl (by decide))
          (h0_ne0 (.kron 1 true) rfl (by decide))) (h0_ne0 (.abv 0 1) rfl (by decide)) v⟩
      have hpb : ∀ v, p1AVal f (pb0 R) v = 0 ∧ p1AVal f (pb1 R) v = 0 := fun v ↦
        ⟨p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_ne0 .h1 rfl (by decide))
          (h0_ne0 (.kron 1 true) rfl (by decide))) (h0_ne0 (.abv 1 0) rfl (by decide)) v,
         p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_ne0 .h1 rfl (by decide))
          (h0_ne0 (.kron 1 true) rfl (by decide))) (h0_ne0 (.abv 1 1) rfl (by decide)) v⟩
      have hspa : ∀ v, p1AVal f (spa0 R) v = 0 ∧ p1AVal f (spa1 R) v = 0 ∧ p1AVal f (spa2 R) v = 0 := fun v ↦
        ⟨p1AVal_add_zero R f (p1AVal_mul_zero_of_both R f (h0_ne0 .h0 rfl (by decide)) (h0_ne0 (.abv 0 0) rfl (by decide)))
          (p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_ne0 (.kron 0 true) rfl (by decide))
            (h0_ne0 .h1 rfl (by decide))) (h0_ne0 (.abvR 0 0) rfl (by decide))) v,
         p1AVal_add_zero R f (p1AVal_neg_zero R f (p1AVal_mul_zero_of_both R f (h0_ne0 .h0 rfl (by decide)) (h0_ne0 (.abv 0 1) rfl (by decide))))
          (p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_ne0 (.kron 0 true) rfl (by decide))
            (h0_ne0 .h1 rfl (by decide))) (h0_ne0 (.abvR 0 1) rfl (by decide))) v,
         p1AVal_add_zero R f
          (p1AVal_add_zero R f (p1AVal_neg_zero R f (p1AVal_mul_zero_of_both R f (h0_ne0 .h0 rfl (by decide)) (h0_ne0 (.abv 0 2) rfl (by decide))))
            (p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_ne0 (.kron 0 true) rfl (by decide))
              (h0_ne0 .h1 rfl (by decide))) (h0_ne0 (.abvR 0 2) rfl (by decide))))
          (p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_ne0 (.kron 0 false) rfl (by decide))
            (h0_ne0 .h1 rfl (by decide))) (h0_ne0 (.abvR 0 3) rfl (by decide))) v⟩
      have hspb : ∀ v, p1AVal f (spb0 R) v = 0 ∧ p1AVal f (spb1 R) v = 0 ∧ p1AVal f (spb2 R) v = 0 := fun v ↦
        ⟨p1AVal_add_zero R f (p1AVal_mul_zero_of_both R f (h0_ne0 .h0 rfl (by decide)) (h0_ne0 (.abv 1 0) rfl (by decide)))
          (p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_ne0 (.kron 0 true) rfl (by decide))
            (h0_ne0 .h1 rfl (by decide))) (h0_ne0 (.abvR 1 0) rfl (by decide))) v,
         p1AVal_add_zero R f (p1AVal_neg_zero R f (p1AVal_mul_zero_of_both R f (h0_ne0 .h0 rfl (by decide)) (h0_ne0 (.abv 1 1) rfl (by decide))))
          (p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_ne0 (.kron 0 true) rfl (by decide))
            (h0_ne0 .h1 rfl (by decide))) (h0_ne0 (.abvR 1 1) rfl (by decide))) v,
         p1AVal_add_zero R f
          (p1AVal_add_zero R f (p1AVal_neg_zero R f (p1AVal_mul_zero_of_both R f (h0_ne0 .h0 rfl (by decide)) (h0_ne0 (.abv 1 2) rfl (by decide))))
            (p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_ne0 (.kron 0 true) rfl (by decide))
              (h0_ne0 .h1 rfl (by decide))) (h0_ne0 (.abvR 1 2) rfl (by decide))))
          (p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_ne0 (.kron 0 false) rfl (by decide))
            (h0_ne0 .h1 rfl (by decide))) (h0_ne0 (.abvR 1 3) rfl (by decide))) v⟩
      have hzero_arrow : ∀ (l : P1Label0)
          (hbd : ∀ v, p1AVal f (p1LabelBoundary R (withPin := false) l.1) v = 0),
          (p1VarToCoord R i j (s + 1) (p1VarD f)).2 l = 0 := fun l hbd ↦ by
        have hd0 := p1AVal_d_eq_zero_of_v_and_bdry R f l (hV0 l.1) hbd
        change Hom2.ofLM _ ((evalV R (graphRaw R j) l.1.src).comp
          ((p1AVal (p1VarD f) (pA R (withPin := false) l.1 l.2)).comp
            (singleV R (graphRaw R i) l.1.tgt))) = 0
        rw [hd0, LinearMap.zero_comp, LinearMap.comp_zero, Hom2.ofLM_zero]
      -- Helper: `iotaR*` of `p1VarD f` has zero `P_j(1)` component (both `deg 0 < r1Dim0_3 j` and `deg 1`).
      have hiotaR_P_zero : ∀ (l : P1Label) (hl0 : l.isPin = false)
          (hl : l = .iotaR0 ∨ l = .iotaRX ∨ l = .iotaRY)
          (hbd : ∀ v, ∃ w : Fin 4 → R,
            (p1AVal f (p1LabelBoundary R (withPin := false) l) v) 3 =
              ((finAddSplitEquiv R (r1Dim0_3 j) 4).symm (0, w), 0)),
          (hom2SplitCod0Equiv R (graphDim0 i 0) (graphDim1 i 0) (r1Dim0_3 j) 4 (graphDim1 j 3) (-1 + (s + 1 - 1))
            ((by dsimp only [AHom]; rcases hl with rfl | rfl | rfl <;> rfl :
              AHom R i j ⟨l, hl0⟩ (s + 1) =
                Hom2 R (graphDim0 i 0) (graphDim1 i 0) (r1Dim0_3 j + 4) (graphDim1 j 3) (-1 + (s + 1 - 1))) ▸
              ((p1VarToCoord R i j (s + 1) (p1VarD f)).2 ⟨l, hl0⟩))).2 = 0 := by
        intro l hl0 hl hbd
        rcases hl with rfl | rfl | rfl
        all_goals
          apply Hom2.ext
          · funext hd; apply LinearMap.ext; intro v; funext k
            rw [hom2SplitCod0Equiv_snd_f00,
              p1VarD_coord_f00_of_zeroV R f _ (hV0 _) (by have := hd.down; dsimp [P1Label.deg]; omega), Pi.smul_apply]
            obtain ⟨w, hw⟩ := hbd (singleV R (graphRaw R i) 0 (v, 0))
            rw [hw]; simp [finAddSplitEquiv, k.2]
          · funext hd; apply LinearMap.ext; intro v
            rw [hom2SplitCod0Equiv_snd_f11,
              p1VarD_coord_f11_of_zeroV R f _ (hV0 _) (by have := hd.down; dsimp [P1Label.deg]; omega)]
            obtain ⟨w, hw⟩ := hbd (singleV R (graphRaw R i) 0 (0, v))
            rw [hw]; simp
          · funext hd; apply LinearMap.ext; intro v
            rw [hom2SplitCod0Equiv_snd_f01,
              p1VarD_coord_f01_of_zeroV R f _ (hV0 _) (by have := hd.down; dsimp [P1Label.deg]; omega)]
            obtain ⟨w, hw⟩ := hbd (singleV R (graphRaw R i) 0 (v, 0))
            rw [hw]; simp
          · funext hd; apply LinearMap.ext; intro v; funext k
            rw [hom2SplitCod0Equiv_snd_f10,
              p1VarD_coord_f10_of_zeroV R f _ (hV0 _) (by have := hd.down; dsimp [P1Label.deg]; omega),
              Pi.neg_apply, Pi.smul_apply]
            obtain ⟨w, hw⟩ := hbd (singleV R (graphRaw R i) 0 (0, v))
            rw [hw]; simp [finAddSplitEquiv, k.2]
      have h_iota_O_xR : ∀ (l : P1Label) (hl0 : l.isPin = false) (hl : labelLayer l = 0)
          (_ : l = .iota00 ∨ l = .iota01) (isX : Bool) (v : (graphRaw R i).Carrier),
          ∃ w : Fin 4 → R, (p1AVal f (pA R (withPin := false) l hl0 * pA R (withPin := false) (.kron 1 isX) rfl) v) 3 =
            ((finAddSplitEquiv R (r1Dim0_3 j) 4).symm (0, w), 0) := by
        intro l hl0 hl h isX v
        have hne : labelLayer (.kron 1 isX) ≠ 0 := by simp [labelLayer]
        rw [p1AVal_mul_path, h0_ne0 (.kron 1 isX) rfl hne, zero_add, P1ZeroDiffRaw.action_pA]
        obtain ⟨u, hu⟩ := hiota_O2 l hl0 hl h v
        rw [hu, graphRaw_kron1_on_O]
        exact ⟨_, rfl⟩
      have h_xP_iota1 : ∀ (isX : Bool) (v : (graphRaw R i).Carrier),
          ∃ w : Fin 4 → R, (p1AVal f (pA R (withPin := false) (.kron 0 isX) rfl * aiota1 R) v) 3 =
            ((finAddSplitEquiv R (r1Dim0_3 j) 4).symm (0, w), 0) := by
        intro isX v
        have hne : labelLayer (.kron 0 isX) ≠ 0 := by simp [labelLayer]
        rw [p1AVal_mul_path, h0_ne0 (.kron 0 isX) rfl hne, map_zero, add_zero]
        obtain ⟨u, hu⟩ := hiota_O3 .iota1 rfl rfl (Or.inl rfl) (((graphRaw R i).action false _).unop v)
        rw [hu, singleV_apply_self]
        exact ⟨u, rfl⟩
      have h_iota3_sub : ∀ (l : P1Label) (hl0 : l.isPin = false) (hl : labelLayer l = 0)
          (h : l = .iota1 ∨ l = .iotaR0 ∨ l = .iotaRX ∨ l = .iotaRY) (k : Fin 3),
          ∀ v, p1AVal f (pA R (withPin := false) l hl0 * (aa R k - av R k) * at_ R) v = 0 := by
        intro l hl0 hl h k
        rw [mul_sub, sub_mul]
        exact p1AVal_sub_zero R f
          (h_mul_right0 (h_iota3_abv l hl0 hl h 0 k) .t rfl (by decide))
          (h_mul_right0 (h_iota3_abv l hl0 hl h 2 k) .t rfl (by decide))
      have h_iota2_subR : ∀ (l : P1Label) (hl0 : l.isPin = false) (hl : labelLayer l = 0)
          (h : l = .iota00 ∨ l = .iota01) (k : Fin 4),
          ∀ v, p1AVal f (pA R (withPin := false) l hl0 * (aaR R k - avR R k) * at_ R) v = 0 := by
        intro l hl0 hl h k
        rw [mul_sub, sub_mul]
        exact p1AVal_sub_zero R f
          (h_mul_right0 (h_iota2_abvR l hl0 hl h 0 k) .t rfl (by decide))
          (h_mul_right0 (h_iota2_abvR l hl0 hl h 2 k) .t rfl (by decide))
      have h_iota3_dot3 : ∀ (l : P1Label) (hl0 : l.isPin = false) (hl : labelLayer l = 0)
          (h : l = .iota1 ∨ l = .iotaR0 ∨ l = .iotaRX ∨ l = .iotaRY),
          ∀ v, p1AVal f (pA R (withPin := false) l hl0 * dot3 R (ab R) (at_ R) (aq0 R)) v = 0 := by
        intro l hl0 hl h
        dsimp only [dot3]
        rw [mul_add, mul_add]
        refine p1AVal_add_zero R f (p1AVal_add_zero R f ?_ ?_) ?_
        all_goals
          rw [← mul_assoc, ← mul_assoc]
          exact h_mul_right0 (h_mul_right0 (h_iota3_abv l hl0 hl h 1 _) .t rfl (by decide)) (.q 0 _) rfl (by simp [labelLayer])
      have h_iota2_tele3 : ∀ (l : P1Label) (hl0 : l.isPin = false) (hl : labelLayer l = 0)
          (h : l = .iota00 ∨ l = .iota01),
          ∀ v, p1AVal f (pA R (withPin := false) l hl0 * tele3 R (ab R) (abR R) (at_ R) (aq0 R) (aq0R R)) v = 0 := by
        intro l hl0 hl h
        have h_termR : ∀ (k : Fin 4) (r : Fin 3) (isX : Bool),
            ∀ v, p1AVal f (pA R (withPin := false) l hl0 * (abR R k * at_ R * aq0 R r * pA R (withPin := false) (.kron 2 isX) rfl)) v = 0 := by
          intro k r isX
          rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
          exact h_mul_right0 (h_mul_right0 (h_mul_right0 (h_iota2_abvR l hl0 hl h 1 k) .t rfl (by decide))
            (.q 0 r) rfl (by simp [labelLayer])) (.kron 2 isX) rfl (by simp [labelLayer])
        have h_termX : ∀ (r : Fin 3) (s' : Fin 2),
            ∀ v, p1AVal f (pA R (withPin := false) l hl0 * (xR R * ab R r * at_ R * aq0R R s')) v = 0 := by
          intro r s'
          rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
          have hxR_ab : ∀ v, p1AVal f (pA R (withPin := false) l hl0 * xR R * ab R r) v = 0 := fun v ↦ by
            have hne_ab : labelLayer (.abv 1 r) ≠ 0 := by simp [labelLayer]
            rw [p1AVal_mul_path, h0_ne0 (.abv 1 r) rfl hne_ab, zero_add, P1ZeroDiffRaw.action_pA]
            obtain ⟨u, hu⟩ := hiota_O2 l hl0 hl h v
            have h1 : p1AVal f (pA R (withPin := false) l hl0 * xR R) v =
                singleV R (graphRaw R j) 3 ((finAddSplitEquiv R (r1Dim0_3 j) 4).symm (0, polyMulX R 3 u), 0) := by
              rw [p1AVal_mul_path, h0_ne0 (.kron 1 true) rfl (by decide), zero_add, P1ZeroDiffRaw.action_pA, hu]
              funext w
              by_cases hw : w = 3
              · subst hw; rw [singleV_apply_self]; exact graphRaw_kron1_on_O R j true u
              · rw [(graphRaw R j).labelEnd_apply_ne hw, singleV_apply_ne R (graphRaw R j) hw]
            rw [h1]; exact graphRaw_abv_on_O R j 1 r (polyMulX R 3 u)
          exact h_mul_right0 (h_mul_right0 hxR_ab .t rfl (by decide)) (.qR 0 s') rfl (by simp [labelLayer])
        dsimp only [tele3]
        rw [mul_sub, mul_sub, mul_sub, mul_add, mul_add]
        exact p1AVal_sub_zero R f
          (p1AVal_sub_zero R f
            (p1AVal_sub_zero R f (h_termR 0 0 true) (h_termR 3 2 false))
            (p1AVal_add_zero R f (h_termR 1 1 true) (h_termX 0 0)))
          (p1AVal_add_zero R f (h_termR 2 2 true) (h_termX 1 1))
      -- Assemble all components of `FPX` = 0!
      refine Prod.ext ?_ ?_
      · exact Prod.ext
          (Prod.ext
            (by
              change (hom2SplitCod0Equiv R _ _ _ _ _ _ ((p1VarToCoord R i j (s + 1) (p1VarD f)).2 ⟨.iota00, rfl⟩)).2 = 0
              rw [hzero_arrow ⟨.iota00, rfl⟩ (fun v ↦ p1AVal_zero_path R f v), map_zero]; rfl)
            (by
              change (hom2SplitCod0Equiv R _ _ _ _ _ _ ((p1VarToCoord R i j (s + 1) (p1VarD f)).2 ⟨.iota01, rfl⟩)).2 = 0
              rw [hzero_arrow ⟨.iota01, rfl⟩ (fun v ↦ p1AVal_zero_path R f v), map_zero]; rfl))
          (Prod.ext
            (Prod.ext
              (hiotaR_P_zero .iotaR0 rfl (Or.inl rfl) (fun v ↦ by
                dsimp only [p1LabelBoundary]
                rw [p1AVal_sub_path, Pi.sub_apply]
                obtain ⟨w1, hw1⟩ := h_iota_O_xR .iota00 rfl rfl (Or.inl rfl) true v
                obtain ⟨w2, hw2⟩ := h_iota_O_xR .iota01 rfl rfl (Or.inr rfl) false v
                refine ⟨w1 - w2, ?_⟩
                rw [hw1, hw2]; exact Prod.ext (by dsimp only [Prod.fst_sub]; rw [← map_sub]; simp) (sub_self _)))
              (Prod.ext
                (hiotaR_P_zero .iotaRX rfl (Or.inr (Or.inl rfl)) (fun v ↦ by
                  dsimp only [p1LabelBoundary]
                  rw [p1AVal_sub_path, Pi.sub_apply]
                  obtain ⟨w1, hw1⟩ := h_iota_O_xR .iota01 rfl rfl (Or.inr rfl) true v
                  obtain ⟨w2, hw2⟩ := h_xP_iota1 true v
                  refine ⟨w1 - w2, ?_⟩
                  rw [hw1, hw2]; exact Prod.ext (by dsimp only [Prod.fst_sub]; rw [← map_sub]; simp) (sub_self _)))
                (hiotaR_P_zero .iotaRY rfl (Or.inr (Or.inr rfl)) (fun v ↦ by
                  dsimp only [p1LabelBoundary]
                  rw [p1AVal_sub_path, Pi.sub_apply]
                  obtain ⟨w1, hw1⟩ := h_iota_O_xR .iota00 rfl rfl (Or.inl rfl) false v
                  obtain ⟨w2, hw2⟩ := h_xP_iota1 false v
                  refine ⟨w1 - w2, ?_⟩
                  rw [hw1, hw2]; exact Prod.ext (by dsimp only [Prod.fst_sub]; rw [← map_sub]; simp) (sub_self _)))))
            (Prod.ext
              (funext fun k ↦ hzero_arrow ⟨.rel6S k, rfl⟩ (by
                fin_cases k
                · dsimp only [p1LabelBoundary, ar6]
                  exact p1AVal_sub_zero R f
                    (h_mul_left0 _ (h0_ne0 (.kron 0 false) rfl (by decide)) (h0_rel67 (.rel6 0) rfl rfl (Or.inl ⟨0, rfl⟩)))
                    (p1AVal_sub_zero R f
                      (p1AVal_add_zero R f (p1AVal_neg_zero R f (h_iota3_sub .iotaRY rfl rfl (Or.inr (Or.inr (Or.inr rfl))) 0))
                        (h_iota2_subR .iota00 rfl rfl (Or.inl rfl) 0))
                      (h_mul_right0 (fun v ↦ (hspa v).1) .g rfl (by decide)))
                · dsimp only [p1LabelBoundary, ar6, aMR]
                  exact p1AVal_sub_zero R f
                    (h_mul_left0 _ (h0_ne0 (.kron 0 false) rfl (by decide)) (h0_rel67 (.rel6 1) rfl rfl (Or.inl ⟨1, rfl⟩)))
                    (p1AVal_add_zero R f
                      (p1AVal_add_zero R f
                        (p1AVal_add_zero R f
                          (p1AVal_sub_zero R f (p1AVal_neg_zero R f (h_iota3_sub .iotaRY rfl rfl (Or.inr (Or.inr (Or.inr rfl))) 1))
                            (h_iota2_subR .iota00 rfl rfl (Or.inl rfl) 1))
                          (h_iota3_sub .iotaR0 rfl rfl (Or.inr (Or.inl rfl)) 0))
                        (h_iota2_subR .iota01 rfl rfl (Or.inr rfl) 0))
                      (h_mul_right0 (h0_ne0 (.mnR 0 false) rfl (by decide)) .g rfl (by decide)))
                · dsimp only [p1LabelBoundary, ar6, aMR]
                  exact p1AVal_sub_zero R f
                    (h_mul_left0 _ (h0_ne0 (.kron 0 true) rfl (by decide)) (h0_rel67 (.rel6 1) rfl rfl (Or.inl ⟨1, rfl⟩)))
                    (p1AVal_add_zero R f
                      (p1AVal_add_zero R f
                        (p1AVal_sub_zero R f
                          (p1AVal_add_zero R f (p1AVal_neg_zero R f (h_iota3_sub .iotaRX rfl rfl (Or.inr (Or.inr (Or.inl rfl))) 1))
                            (h_iota2_subR .iota01 rfl rfl (Or.inr rfl) 2))
                          (h_iota3_sub .iotaR0 rfl rfl (Or.inr (Or.inl rfl)) 2))
                        (h_iota2_subR .iota00 rfl rfl (Or.inl rfl) 3))
                      (h_mul_right0 (h0_ne0 (.mnR 0 true) rfl (by decide)) .g rfl (by decide)))
                · dsimp only [p1LabelBoundary, ar6]
                  exact p1AVal_sub_zero R f
                    (h_mul_left0 _ (h0_ne0 (.kron 0 true) rfl (by decide)) (h0_rel67 (.rel6 2) rfl rfl (Or.inl ⟨2, rfl⟩)))
                    (p1AVal_sub_zero R f
                      (p1AVal_add_zero R f (p1AVal_neg_zero R f (h_iota3_sub .iotaRX rfl rfl (Or.inr (Or.inr (Or.inl rfl))) 2))
                        (h_iota2_subR .iota01 rfl rfl (Or.inr rfl) 3))
                      (h_mul_right0 (fun v ↦ (hspa v).2.2) .g rfl (by decide)))
                · dsimp only [p1LabelBoundary, ar6]
                  exact p1AVal_sub_zero R f
                    (p1AVal_sub_zero R f
                      (h_mul_left0 _ (h0_ne0 (.kron 0 true) rfl (by decide)) (h0_rel67 (.rel6 0) rfl rfl (Or.inl ⟨0, rfl⟩)))
                      (h_mul_left0 _ (h0_ne0 (.kron 0 false) rfl (by decide)) (h0_rel67 (.rel6 2) rfl rfl (Or.inl ⟨2, rfl⟩))))
                    (p1AVal_sub_zero R f
                      (p1AVal_add_zero R f
                        (p1AVal_sub_zero R f
                          (p1AVal_add_zero R f
                            (p1AVal_add_zero R f (p1AVal_neg_zero R f (h_iota3_sub .iotaRX rfl rfl (Or.inr (Or.inr (Or.inl rfl))) 0))
                              (h_iota3_sub .iotaRY rfl rfl (Or.inr (Or.inr (Or.inr rfl))) 2))
                            (h_iota2_subR .iota01 rfl rfl (Or.inr rfl) 1))
                          (h_iota3_sub .iotaR0 rfl rfl (Or.inr (Or.inl rfl)) 1))
                        (h_iota2_subR .iota00 rfl rfl (Or.inl rfl) 2))
                      (h_mul_right0 (fun v ↦ (hspa v).2.1) .g rfl (by decide)))))
              (Prod.ext
                (hzero_arrow ⟨.rel7_0, rfl⟩ (by
                  dsimp only [p1LabelBoundary]
                  have h1 : ∀ v, p1AVal f (aiota00 R * xR R * dot3 R (ab R) (at_ R) (aq0 R)) v = 0 := by
                    dsimp only [dot3]; rw [mul_add, mul_add]
                    refine p1AVal_add_zero R f (p1AVal_add_zero R f ?_ ?_) ?_
                    all_goals
                      rw [← mul_assoc, ← mul_assoc]
                      refine h_mul_right0 (h_mul_right0 (fun v ↦ ?_) .t rfl (by decide)) (.q 0 _) rfl (by decide)
                      rw [p1AVal_mul_path, h0_ne0 (.abv 1 _) rfl (by decide), zero_add, P1ZeroDiffRaw.action_pA]
                      obtain ⟨u, hu⟩ := hiota_O2 .iota00 rfl rfl (Or.inl rfl) v
                      have h' : p1AVal f (aiota00 R * xR R) v =
                          singleV R (graphRaw R j) 3 ((finAddSplitEquiv R (r1Dim0_3 j) 4).symm (0, polyMulX R 3 u), 0) := by
                        rw [p1AVal_mul_path, h0_ne0 (.kron 1 true) rfl (by decide), zero_add, P1ZeroDiffRaw.action_pA, hu]
                        funext w
                        by_cases hw : w = 3
                        · subst hw; rw [singleV_apply_self]; exact graphRaw_kron1_on_O R j true u
                        · rw [(graphRaw R j).labelEnd_apply_ne hw, singleV_apply_ne R (graphRaw R j) hw]
                      rw [h']; exact graphRaw_abv_on_O R j 1 _ (polyMulX R 3 u)
                  exact p1AVal_add_zero R f h1
                    (h_mul_right0 (h_mul_right0 (h_mul_left0 _ (h0_ne0 (.kron 0 true) rfl (by decide)) (fun v ↦ (hpb v).1))
                      .g rfl (by decide)) (.q 1 1) rfl (by decide))))
                (Prod.ext
                  (hzero_arrow ⟨.rel7S true, rfl⟩ (by
                    dsimp only [p1LabelBoundary, ar7_0, ar7_1, aNR]
                    exact p1AVal_sub_zero R f
                      (p1AVal_sub_zero R f
                        (h_mul_right0 (h0_rel67 .rel7_0 rfl rfl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (.kron 2 true) rfl (by decide))
                        (h_mul_right0 (h_mul_left0 _ (h0_ne0 (.kron 0 true) rfl (by decide))
                          (h0_rel67 .rel7_1 rfl rfl (Or.inr (Or.inr (Or.inl rfl))))) (.kron 2 false) rfl (by decide)))
                      (p1AVal_add_zero R f
                        (p1AVal_add_zero R f
                          (p1AVal_add_zero R f
                            (h_mul_right0 (h_iota3_dot3 .iotaR0 rfl rfl (Or.inr (Or.inl rfl))) (.kron 2 true) rfl (by decide))
                            (h_iota2_tele3 .iota01 rfl rfl (Or.inr rfl)))
                          (h_mul_right0 (h_iota3_dot3 .iotaRX rfl rfl (Or.inr (Or.inr (Or.inl rfl)))) (.kron 2 false) rfl (by decide)))
                        (p1AVal_sub_zero R f
                          (p1AVal_add_zero R f
                            (p1AVal_neg_zero R f (h_mul_right0 (h_mul_right0
                              (h_mul_left0 _ (h0_ne0 (.kron 0 true) rfl (by decide)) (fun v ↦ (hpb v).1))
                              .g rfl (by decide)) (.qR 1 0) rfl (by decide)))
                            (h_mul_right0 (h_mul_right0 (h_mul_right0 (h0_ne0 (.mnR 1 true) rfl (by decide))
                              .g rfl (by decide)) (.q 1 1) rfl (by decide)) (.kron 2 false) rfl (by decide)))
                          (h_mul_right0 (h_mul_right0 (h_mul_right0 (fun v ↦ (hspb v).2.2)
                            .g rfl (by decide)) (.q 1 2) rfl (by decide)) (.kron 2 false) rfl (by decide))))))
                  (hzero_arrow ⟨.rel7S false, rfl⟩ (by
                    dsimp only [p1LabelBoundary, ar7_0, ar7_1, aNR]
                    exact p1AVal_sub_zero R f
                      (p1AVal_sub_zero R f
                        (h_mul_right0 (h0_rel67 .rel7_0 rfl rfl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (.kron 2 false) rfl (by decide))
                        (h_mul_right0 (h_mul_left0 _ (h0_ne0 (.kron 0 false) rfl (by decide))
                          (h0_rel67 .rel7_1 rfl rfl (Or.inr (Or.inr (Or.inl rfl))))) (.kron 2 true) rfl (by decide)))
                      (p1AVal_add_zero R f
                        (p1AVal_add_zero R f
                          (p1AVal_neg_zero R f (h_iota2_tele3 .iota00 rfl rfl (Or.inl rfl)))
                          (h_mul_right0 (h_iota3_dot3 .iotaRY rfl rfl (Or.inr (Or.inr (Or.inr rfl)))) (.kron 2 true) rfl (by decide)))
                        (p1AVal_add_zero R f
                          (p1AVal_sub_zero R f
                            (p1AVal_add_zero R f
                              (h_mul_right0 (h_mul_right0 (h_mul_right0 (fun v ↦ (hspb v).2.1)
                                .g rfl (by decide)) (.q 1 1) rfl (by decide)) (.kron 2 false) rfl (by decide))
                              (h_mul_right0 (h_mul_right0 (h_mul_left0 _ (h0_ne0 (.kron 0 false) rfl (by decide))
                                (fun v ↦ (hpb v).2)) .g rfl (by decide)) (.qR 1 1) rfl (by decide)))
                            (h_mul_right0 (h_mul_right0 (h_mul_right0 (fun v ↦ (hspb v).1)
                              .g rfl (by decide)) (.q 1 0) rfl (by decide)) (.kron 2 true) rfl (by decide)))
                          (h_mul_right0 (h_mul_right0 (h_mul_right0 (h0_ne0 (.mnR 1 false) rfl (by decide))
                            .g rfl (by decide)) (.q 1 1) rfl (by decide)) (.kron 2 true) rfl (by decide))))))))))
      · exact Prod.ext
          (by
            change (hom2SplitCod0Equiv R _ _ _ _ _ _ ((p1VarToCoord R i j (s + 1) (p1VarD f)).2 ⟨.iota1, rfl⟩)).2 = 0
            rw [hzero_arrow ⟨.iota1, rfl⟩ (fun v ↦ p1AVal_zero_path R f v), map_zero]; rfl)
          (Prod.ext
            (funext fun k ↦ hzero_arrow ⟨.rel6 k, rfl⟩ (by
              fin_cases k
              · dsimp only [p1LabelBoundary]
                exact p1AVal_sub_zero R f (h_iota3_sub .iota1 rfl rfl (Or.inl rfl) 0)
                  (h_mul_right0 (fun v ↦ (hpa v).1) .g rfl (by decide))
              · dsimp only [p1LabelBoundary, aM]
                exact p1AVal_add_zero R f (h_iota3_sub .iota1 rfl rfl (Or.inl rfl) 1)
                  (h_mul_right0 (h0_ne0 (.mn 0) rfl (by decide)) .g rfl (by decide))
              · dsimp only [p1LabelBoundary]
                exact p1AVal_sub_zero R f (h_iota3_sub .iota1 rfl rfl (Or.inl rfl) 2)
                  (h_mul_right0 (fun v ↦ (hpa v).2) .g rfl (by decide))))
            (hzero_arrow ⟨.rel7_1, rfl⟩ (by
              dsimp only [p1LabelBoundary, aN]
              exact p1AVal_add_zero R f (h_iota3_dot3 .iota1 rfl rfl (Or.inl rfl))
                (p1AVal_add_zero R f
                  (p1AVal_sub_zero R f
                    (h_mul_right0 (h_mul_right0 (fun v ↦ (hpb v).1) .g rfl (by decide)) (.q 1 0) rfl (by decide))
                    (h_mul_right0 (h_mul_right0 (h0_ne0 (.mn 1) rfl (by decide)) .g rfl (by decide)) (.q 1 1) rfl (by decide)))
                  (h_mul_right0 (h_mul_right0 (fun v ↦ (hpb v).2) .g rfl (by decide)) (.q 1 2) rfl (by decide)))))))

/-- Subcomplex `F^{(O)}` of `fComplex`. -/
def fOComplex (i j : ℕ) : GradedComplex R :=
  ⟨FOX R i j, (splitFO R i j).dA, (splitFO R i j).hdA⟩

/-- Quotient complex `F^{(P)}` of `fComplex`. -/
def fPComplex (i j : ℕ) : GradedComplex R :=
  ⟨FPX R i j, (splitFO R i j).dB, (splitFO R i j).hdB⟩

/-- `δ` of `splitFO` typed directly on `fPComplex` and `fOComplex`. -/
abbrev splitFODelta (i j : ℕ) (s : ℤ) :
    (fPComplex R i j).X s →ₗ[R] (fOComplex R i j).X (s + 1) :=
  (splitFO R i j).δ s

/-- `hδ` of `splitFO` typed directly on `fOComplex` and `fPComplex`. -/
lemma splitFO_hδ (i j : ℕ) (s : ℤ) (b : (fPComplex R i j).X s) :
    (fOComplex R i j).d (s + 1) (splitFODelta R i j s b) +
      splitFODelta R i j (s + 1) ((fPComplex R i j).d s b) = 0 :=
  (splitFO R i j).hδ s b

/-- `iso` of `splitFO` typed directly into `(fOComplex).twist (fPComplex)`. -/
def splitFOIso (i j : ℕ) :
    GradedIso (fComplex R i j)
      ((fOComplex R i j).twist (fPComplex R i j) (splitFODelta R i j) (splitFO_hδ R i j)) :=
  (splitFO R i j).iso

end SplitFOFP

/-! ### Section 3: Uniform `P_i`-source coordinate equivalences and `F^{(O)}` contraction (`fOSDR`) -/

section UniformSrcAndFO

/-- Base degree `q(i)` of `Hom(P_i, deg-0 target)`: `1` for `i ≤ 1`, `0` for `i ≥ 2`. -/
@[reducible] def pSrcQ : ℕ → ℤ
  | 0 | 1 => 1
  | _ + 2 => 0

/-- Dimension of `P_{i,0}` in its active degree (`1, 0, m + 1`). -/
@[reducible] def pSrcDim0 : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | m + 2 => m + 1

/-- Dimension of `P_{i,1}` in its active degree (`2, 1, m`). -/
@[reducible] def pSrcDim1 : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | m + 2 => m

/-- Uniform coordinate equivalence for `Hom2 R (graphDim0 i 0) (graphDim1 i 0) b0 0 (lDeg + (s - 1))`. -/
def hom2FromP0Equiv (i b0 : ℕ) (lDeg s : ℤ) :
    Hom2 R (graphDim0 i 0) (graphDim1 i 0) b0 0 (lDeg + (s - 1)) ≃ₗ[R]
      (PLift (s = pSrcQ i - lDeg) → Fin (pSrcDim0 i) → Fin b0 → R) :=
  match i with
  | 0 =>
    (hom2Pure0Equiv R 1 b0 (lDeg + (s - 1))).trans
      { toFun := fun f h ↦ f ⟨by have := h.down; dsimp [pSrcQ] at this ⊢; omega⟩
        invFun := fun g h ↦ g ⟨by have := h.down; dsimp [pSrcQ] at this ⊢; omega⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  | 1 =>
    (hom2Pure0Equiv R 0 b0 (lDeg + (s - 1))).trans
      { toFun := fun f h ↦ f ⟨by have := h.down; dsimp [pSrcQ] at this ⊢; omega⟩
        invFun := fun g h ↦ g ⟨by have := h.down; dsimp [pSrcQ] at this ⊢; omega⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  | m + 2 =>
    (hom2Pure10Equiv R (m + 1) b0 (lDeg + (s - 1))).trans
      { toFun := fun f h ↦ f ⟨by have := h.down; dsimp [pSrcQ] at this ⊢; omega⟩
        invFun := fun g h ↦ g ⟨by have := h.down; dsimp [pSrcQ] at this ⊢; omega⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }

/-- Uniform coordinate equivalence for `Hom2 R (graphDim0 i 1) (graphDim1 i 1) b0 0 (lDeg + (s - 1))`. -/
def hom2FromP1Equiv (i b0 : ℕ) (lDeg s : ℤ) :
    Hom2 R (graphDim0 i 1) (graphDim1 i 1) b0 0 (lDeg + (s - 1)) ≃ₗ[R]
      (PLift (s = pSrcQ i - lDeg) → Fin (pSrcDim1 i) → Fin b0 → R) :=
  match i with
  | 0 =>
    (hom2Pure0Equiv R 2 b0 (lDeg + (s - 1))).trans
      { toFun := fun f h ↦ f ⟨by have := h.down; dsimp [pSrcQ] at this ⊢; omega⟩
        invFun := fun g h ↦ g ⟨by have := h.down; dsimp [pSrcQ] at this ⊢; omega⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  | 1 =>
    (hom2Pure0Equiv R 1 b0 (lDeg + (s - 1))).trans
      { toFun := fun f h ↦ f ⟨by have := h.down; dsimp [pSrcQ] at this ⊢; omega⟩
        invFun := fun g h ↦ g ⟨by have := h.down; dsimp [pSrcQ] at this ⊢; omega⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  | m + 2 =>
    (hom2Pure10Equiv R m b0 (lDeg + (s - 1))).trans
      { toFun := fun f h ↦ f ⟨by have := h.down; dsimp [pSrcQ] at this ⊢; omega⟩
        invFun := fun g h ↦ g ⟨by have := h.down; dsimp [pSrcQ] at this ⊢; omega⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }

/-- Degree-1 target version (`b0 = 0`, target in deg `1`): `Hom2 R (graphDim0 i v) (graphDim1 i v) 0 b1 d`. -/
def hom2Pure01Equiv (a0 b1 : ℕ) (d : ℤ) :
    Hom2 R a0 0 0 b1 d ≃ₗ[R] (PLift (d = 1) → Fin a0 → Fin b1 → R) where
  toFun f h := finLinEquiv R a0 (Fin b1 → R) (f.f01 h)
  invFun p :=
    { f00 := fun _ ↦ 0, f11 := fun _ ↦ 0, f10 := fun _ ↦ 0
      f01 := fun h ↦ (finLinEquiv R a0 (Fin b1 → R)).symm (p h) }
  left_inv f := by
    apply Hom2.ext
    · funext _; apply LinearMap.ext; intro _; funext k; exact k.elim0
    · funext _; apply LinearMap.ext; intro v; have hv : v = 0 := funext fun k ↦ k.elim0; rw [hv, map_zero]; exact (map_zero _).symm
    · funext h; exact (finLinEquiv R a0 (Fin b1 → R)).symm_apply_apply (f.f01 h)
    · funext _; apply LinearMap.ext; intro _; funext k; exact k.elim0
  right_inv p := funext fun h ↦ (finLinEquiv R a0 (Fin b1 → R)).apply_symm_apply (p h)
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_smul' c f := funext fun h ↦ by
    simp only [RingHom.id_apply, Pi.smul_apply, Hom2.smul_f01]
    exact map_smul (finLinEquiv R a0 (Fin b1 → R)) c (f.f01 h)

def hom2Pure11Equiv (a1 b1 : ℕ) (d : ℤ) :
    Hom2 R 0 a1 0 b1 d ≃ₗ[R] (PLift (d = 0) → Fin a1 → Fin b1 → R) where
  toFun f h := finLinEquiv R a1 (Fin b1 → R) (f.f11 h)
  invFun p :=
    { f00 := fun _ ↦ 0, f01 := fun _ ↦ 0, f10 := fun _ ↦ 0
      f11 := fun h ↦ (finLinEquiv R a1 (Fin b1 → R)).symm (p h) }
  left_inv f := by
    apply Hom2.ext
    · funext _; apply LinearMap.ext; intro _; funext k; exact k.elim0
    · funext h; exact (finLinEquiv R a1 (Fin b1 → R)).symm_apply_apply (f.f11 h)
    · funext _; apply LinearMap.ext; intro v; have hv : v = 0 := funext fun k ↦ k.elim0; rw [hv, map_zero]; exact (map_zero _).symm
    · funext _; apply LinearMap.ext; intro _; funext k; exact k.elim0
  right_inv p := funext fun h ↦ (finLinEquiv R a1 (Fin b1 → R)).apply_symm_apply (p h)
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_smul' c f := funext fun h ↦ by
    simp only [RingHom.id_apply, Pi.smul_apply, Hom2.smul_f11]
    exact map_smul (finLinEquiv R a1 (Fin b1 → R)) c (f.f11 h)

/-- Uniform coordinate equivalence for `Hom2 R (graphDim0 i 0) (graphDim1 i 0) 0 b1 (lDeg + (s - 1))`. -/
def hom2FromP0Deg1Equiv (i b1 : ℕ) (lDeg s : ℤ) :
    Hom2 R (graphDim0 i 0) (graphDim1 i 0) 0 b1 (lDeg + (s - 1)) ≃ₗ[R]
      (PLift (s = pSrcQ i + 1 - lDeg) → Fin (pSrcDim0 i) → Fin b1 → R) :=
  match i with
  | 0 =>
    (hom2Pure01Equiv R 1 b1 (lDeg + (s - 1))).trans
      { toFun := fun f h ↦ f ⟨by have := h.down; dsimp [pSrcQ] at this ⊢; omega⟩
        invFun := fun g h ↦ g ⟨by have := h.down; dsimp [pSrcQ] at this ⊢; omega⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  | 1 =>
    (hom2Pure01Equiv R 0 b1 (lDeg + (s - 1))).trans
      { toFun := fun f h ↦ f ⟨by have := h.down; dsimp [pSrcQ] at this ⊢; omega⟩
        invFun := fun g h ↦ g ⟨by have := h.down; dsimp [pSrcQ] at this ⊢; omega⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  | m + 2 =>
    (hom2Pure11Equiv R (m + 1) b1 (lDeg + (s - 1))).trans
      { toFun := fun f h ↦ f ⟨by have := h.down; dsimp [pSrcQ] at this ⊢; omega⟩
        invFun := fun g h ↦ g ⟨by have := h.down; dsimp [pSrcQ] at this ⊢; omega⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }

/-- Uniform coordinate equivalence for `Hom2 R (graphDim0 i 1) (graphDim1 i 1) 0 b1 (lDeg + (s - 1))`. -/
def hom2FromP1Deg1Equiv (i b1 : ℕ) (lDeg s : ℤ) :
    Hom2 R (graphDim0 i 1) (graphDim1 i 1) 0 b1 (lDeg + (s - 1)) ≃ₗ[R]
      (PLift (s = pSrcQ i + 1 - lDeg) → Fin (pSrcDim1 i) → Fin b1 → R) :=
  match i with
  | 0 =>
    (hom2Pure01Equiv R 2 b1 (lDeg + (s - 1))).trans
      { toFun := fun f h ↦ f ⟨by have := h.down; dsimp [pSrcQ] at this ⊢; omega⟩
        invFun := fun g h ↦ g ⟨by have := h.down; dsimp [pSrcQ] at this ⊢; omega⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  | 1 =>
    (hom2Pure01Equiv R 1 b1 (lDeg + (s - 1))).trans
      { toFun := fun f h ↦ f ⟨by have := h.down; dsimp [pSrcQ] at this ⊢; omega⟩
        invFun := fun g h ↦ g ⟨by have := h.down; dsimp [pSrcQ] at this ⊢; omega⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  | m + 2 =>
    (hom2Pure11Equiv R m b1 (lDeg + (s - 1))).trans
      { toFun := fun f h ↦ f ⟨by have := h.down; dsimp [pSrcQ] at this ⊢; omega⟩
        invFun := fun g h ↦ g ⟨by have := h.down; dsimp [pSrcQ] at this ⊢; omega⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }

private lemma hom2_cast_f00 {v v' : Fin 8} {i b0 b1 b1' : ℕ} {d : ℤ}
    (ht : v = v') (hb : b1 = b1') (M : Hom2 R (graphDim0 i v) (graphDim1 i v) b0 b1 d)
    (hd : d = 0) (x : Fin (graphDim0 i v') → R) :
    (ht ▸ hb ▸ M : Hom2 R (graphDim0 i v') (graphDim1 i v') b0 b1' d).f00 ⟨hd⟩ x =
      M.f00 ⟨hd⟩ (ht.symm ▸ x) := by subst ht; subst hb; rfl

private lemma hom2_cast_f10 {v v' : Fin 8} {i b0 b1 b1' : ℕ} {d : ℤ}
    (ht : v = v') (hb : b1 = b1') (M : Hom2 R (graphDim0 i v) (graphDim1 i v) b0 b1 d)
    (hd : d = -1) (x : Fin (graphDim1 i v') → R) :
    (ht ▸ hb ▸ M : Hom2 R (graphDim0 i v') (graphDim1 i v') b0 b1' d).f10 ⟨hd⟩ x =
      M.f10 ⟨hd⟩ (ht.symm ▸ x) := by subst ht; subst hb; rfl

private lemma singleV_cast0 {v v' : Fin 8} {i : ℕ} (ht : v = v') (x : Fin (graphDim0 i v') → R) :
    singleV R (graphRaw R i) v (ht.symm ▸ x, 0) = singleV R (graphRaw R i) v' (x, 0) := by
  subst ht; rfl

private lemma singleV_cast1 {v v' : Fin 8} {i : ℕ} (ht : v = v') (x : Fin (graphDim1 i v') → R) :
    singleV R (graphRaw R i) v (0, ht.symm ▸ x) = singleV R (graphRaw R i) v' (0, x) := by
  subst ht; rfl

def hom2CastB1 {a0 a1 b0 b1 b1' : ℕ} {d : ℤ} (h : b1 = b1') :
    Hom2 R a0 a1 b0 b1 d ≃ₗ[R] Hom2 R a0 a1 b0 b1' d :=
  h ▸ LinearEquiv.refl R _

private lemma hom2SplitCod0Equiv_symm_snd_toLM_of_b1_zero {a0 a1 b00 b01 b1 : ℕ} {d : ℤ}
    (h : b1 = 0) (f : Hom2 R a0 a1 b00 b1 d) (x : (Fin a0 → R) × (Fin a1 → R)) :
    ((hom2SplitCod0Equiv R a0 a1 b00 b01 b1 d).symm (0, f)).toLM x =
      ((finAddSplitEquiv R b00 b01).symm (((hom2CastB1 R h f).toLM x).1, 0), 0) := by
  subst h
  dsimp only [hom2CastB1, LinearEquiv.refl_apply, hom2SplitCod0Equiv, LinearEquiv.coe_symm_mk,
    Hom2.toLM, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with h0 h1 hm1
  · exact Prod.ext rfl (funext fun k ↦ k.elim0)
  · exact Prod.ext (funext fun k ↦ by simp [finAddSplitEquiv]) (funext fun k ↦ k.elim0)
  · exact Prod.ext rfl (funext fun k ↦ k.elim0)
  · exact Prod.ext (funext fun k ↦ by simp [finAddSplitEquiv]) (funext fun k ↦ k.elim0)

private lemma hom2SplitCod0Equiv_symm_snd_toLM_of_b00_zero {a0 a1 b01 b1 : ℕ} {d : ℤ}
    (f : Hom2 R a0 a1 0 b1 d) (x : (Fin a0 → R) × (Fin a1 → R)) :
    ((hom2SplitCod0Equiv R a0 a1 0 b01 b1 d).symm (0, f)).toLM x = (0, (f.toLM x).2) := by
  dsimp only [hom2SplitCod0Equiv, LinearEquiv.coe_symm_mk, Hom2.toLM, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with h0 h1 hm1
  · exact Prod.ext (funext fun k ↦ by simp [finAddSplitEquiv]) rfl
  · rfl
  · exact Prod.ext (funext fun k ↦ by simp [finAddSplitEquiv]) rfl
  · rfl

private lemma hom2FromP0Equiv_zero {b0 : ℕ} {lDeg s : ℤ}
    (f : Hom2 R (graphDim0 0 0) (graphDim1 0 0) b0 0 (lDeg + (s - 1)))
    (hs : PLift (s = pSrcQ 0 - lDeg)) (r : Fin (pSrcDim0 0)) :
    hom2FromP0Equiv R 0 b0 lDeg s f hs r =
      f.f00 ⟨by have := hs.down; dsimp [pSrcQ] at this; omega⟩ (Pi.single r 1) := rfl

private lemma hom2FromP0Equiv_succ2 {m b0 : ℕ} {lDeg s : ℤ}
    (f : Hom2 R (graphDim0 (m + 2) 0) (graphDim1 (m + 2) 0) b0 0 (lDeg + (s - 1)))
    (hs : PLift (s = pSrcQ (m + 2) - lDeg)) (r : Fin (pSrcDim0 (m + 2))) :
    hom2FromP0Equiv R (m + 2) b0 lDeg s f hs r =
      f.f10 ⟨by have := hs.down; dsimp [pSrcQ] at this; omega⟩ (Pi.single r 1) := rfl

private lemma hom2FromP1Equiv_zero {b0 : ℕ} {lDeg s : ℤ}
    (f : Hom2 R (graphDim0 0 1) (graphDim1 0 1) b0 0 (lDeg + (s - 1)))
    (hs : PLift (s = pSrcQ 0 - lDeg)) (r : Fin (pSrcDim1 0)) :
    hom2FromP1Equiv R 0 b0 lDeg s f hs r =
      f.f00 ⟨by have := hs.down; dsimp [pSrcQ] at this; omega⟩ (Pi.single r 1) := rfl

private lemma hom2FromP1Equiv_one {b0 : ℕ} {lDeg s : ℤ}
    (f : Hom2 R (graphDim0 1 1) (graphDim1 1 1) b0 0 (lDeg + (s - 1)))
    (hs : PLift (s = pSrcQ 1 - lDeg)) (r : Fin (pSrcDim1 1)) :
    hom2FromP1Equiv R 1 b0 lDeg s f hs r =
      f.f00 ⟨by have := hs.down; dsimp [pSrcQ] at this; omega⟩ (Pi.single r 1) := rfl

private lemma hom2FromP1Equiv_succ2 {m b0 : ℕ} {lDeg s : ℤ}
    (f : Hom2 R (graphDim0 (m + 2) 1) (graphDim1 (m + 2) 1) b0 0 (lDeg + (s - 1)))
    (hs : PLift (s = pSrcQ (m + 2) - lDeg)) (r : Fin (pSrcDim1 (m + 2))) :
    hom2FromP1Equiv R (m + 2) b0 lDeg s f hs r =
      f.f10 ⟨by have := hs.down; dsimp [pSrcQ] at this; omega⟩ (Pi.single r 1) := rfl

private lemma hom2FromP0Deg1Equiv_zero {b1 : ℕ} {lDeg s : ℤ}
    (f : Hom2 R (graphDim0 0 0) (graphDim1 0 0) 0 b1 (lDeg + (s - 1)))
    (hs : PLift (s = pSrcQ 0 + 1 - lDeg)) (r : Fin (pSrcDim0 0)) :
    hom2FromP0Deg1Equiv R 0 b1 lDeg s f hs r =
      f.f01 ⟨by have := hs.down; dsimp [pSrcQ] at this; omega⟩ (Pi.single r 1) := rfl

private lemma hom2FromP0Deg1Equiv_succ2 {m b1 : ℕ} {lDeg s : ℤ}
    (f : Hom2 R (graphDim0 (m + 2) 0) (graphDim1 (m + 2) 0) 0 b1 (lDeg + (s - 1)))
    (hs : PLift (s = pSrcQ (m + 2) + 1 - lDeg)) (r : Fin (pSrcDim0 (m + 2))) :
    hom2FromP0Deg1Equiv R (m + 2) b1 lDeg s f hs r =
      f.f11 ⟨by have := hs.down; dsimp [pSrcQ] at this; omega⟩ (Pi.single r 1) := rfl

private lemma hom2FromP0Equiv_split_O {i b00 b01 b1 : ℕ} {lDeg s : ℤ}
    (f : Hom2 R (graphDim0 i 0) (graphDim1 i 0) (b00 + b01) b1 (lDeg + (s - 1)))
    (hs : PLift (s = pSrcQ i - lDeg)) (r : Fin (pSrcDim0 i)) (t : Fin b01) :
    hom2FromP0Equiv R i b01 lDeg s ((hom2SplitCod0Equiv R (graphDim0 i 0) (graphDim1 i 0) b00 b01 b1 (lDeg + (s - 1)) f).1) hs r t =
      hom2FromP0Equiv R i (b00 + b01) lDeg s
        { f00 := fun h' ↦ f.f00 h' ∘ₗ (LinearEquiv.funCongrLeft R R (finCongr rfl)).toLinearMap
          f01 := fun _ ↦ 0
          f10 := fun h' ↦ f.f10 h' ∘ₗ (LinearEquiv.funCongrLeft R R (finCongr rfl)).toLinearMap
          f11 := fun _ ↦ 0 } hs r ⟨b00 + t.1, by omega⟩ := by
  match i, f, r with
  | 0, _, _ => rfl
  | 1, _, r => exact r.elim0
  | _ + 2, _, _ => rfl

private lemma hom2FromP0Equiv_split_P {i b00 b01 b1 : ℕ} {lDeg s : ℤ} (hb1 : b1 = 0)
    (f : Hom2 R (graphDim0 i 0) (graphDim1 i 0) (b00 + b01) b1 (lDeg + (s - 1)))
    (hs : PLift (s = pSrcQ i - lDeg)) (r : Fin (pSrcDim0 i)) (k : Fin b00) :
    hom2FromP0Equiv R i b00 lDeg s
        (hom2CastB1 R hb1 (hom2SplitCod0Equiv R (graphDim0 i 0) (graphDim1 i 0) b00 b01 b1 (lDeg + (s - 1)) f).2) hs r k =
      hom2FromP0Equiv R i (b00 + b01) lDeg s
        { f00 := fun h' ↦ f.f00 h' ∘ₗ (LinearEquiv.funCongrLeft R R (finCongr rfl)).toLinearMap
          f01 := fun _ ↦ 0
          f10 := fun h' ↦ f.f10 h' ∘ₗ (LinearEquiv.funCongrLeft R R (finCongr rfl)).toLinearMap
          f11 := fun _ ↦ 0 } hs r ⟨k.1, by omega⟩ := by
  subst hb1
  match i, f, r with
  | 0, _, _ => rfl
  | 1, _, r => exact r.elim0
  | _ + 2, _, _ => rfl

private lemma hom2FromP0Deg1Equiv_split_P {i b01 b1 : ℕ} {lDeg s : ℤ}
    (f : Hom2 R (graphDim0 i 0) (graphDim1 i 0) (0 + b01) b1 (lDeg + (s - 1)))
    (hs : PLift (s = pSrcQ i + 1 - lDeg)) (r : Fin (pSrcDim0 i)) (k : Fin b1) :
    hom2FromP0Deg1Equiv R i b1 lDeg s
        ((hom2SplitCod0Equiv R (graphDim0 i 0) (graphDim1 i 0) 0 b01 b1 (lDeg + (s - 1)) f).2) hs r k =
      hom2FromP0Deg1Equiv R i b1 lDeg s
        { f00 := fun _ ↦ 0
          f01 := fun h' ↦ f.f01 h' ∘ₗ (LinearEquiv.funCongrLeft R R (finCongr rfl)).toLinearMap
          f10 := fun _ ↦ 0
          f11 := fun h' ↦ f.f11 h' ∘ₗ (LinearEquiv.funCongrLeft R R (finCongr rfl)).toLinearMap } hs r k := by
  match i, f, r with
  | 0, _, _ => rfl
  | 1, _, r => exact r.elim0
  | _ + 2, _, _ => rfl

/-- Basis vector at vertex `0` of `graphRaw R i` indexed by `Fin (pSrcDim0 i)`. -/
def pSrcVec0 (i : ℕ) (r : Fin (pSrcDim0 i)) : (graphRaw R i).Carrier :=
  match i, r with
  | 0, r => singleV R (graphRaw R 0) 0 (Pi.single r 1, 0)
  | 1, r => r.elim0
  | _ + 2, r => singleV R (graphRaw R _) 0 (0, Pi.single r 1)

/-- Basis vector at vertex `1` of `graphRaw R i` indexed by `Fin (pSrcDim1 i)`. -/
def pSrcVec1 (i : ℕ) (r : Fin (pSrcDim1 i)) : (graphRaw R i).Carrier :=
  match i, r with
  | 0, r => singleV R (graphRaw R 0) 1 (Pi.single r 1, 0)
  | 1, r => singleV R (graphRaw R 1) 1 (Pi.single r 1, 0)
  | _ + 2, r => singleV R (graphRaw R _) 1 (0, Pi.single r 1)

/-- Evaluate `hom2FromP0Equiv` on `p1VarD` at a degree-0 target arrow `l` (`l.tgt = 0`) with `p1VVal f = 0`.
Notice the sign is ALWAYS `gradedSign (pSrcQ i) • ... = (-1) • ...` when `s = pSrcQ i` and `+1` when `s = pSrcQ i + 1`! -/
private lemma hom2FromP0Equiv_p1VarD {i j : ℕ} {s : ℤ} (f : P1Var0 R i j s) (l : P1Label0)
    (htgt : l.1.tgt = 0) (h0 : graphDim1 j l.1.src = 0)
    (hv : ∀ x, (graphRaw R j).labelEnd l.1 (p1VVal f x) = p1VVal f ((graphRaw R i).labelEnd l.1 x))
    (hs : s + 1 = pSrcQ i - l.1.deg) (r : Fin (pSrcDim0 i)) (t : Fin (graphDim0 j l.1.src)) :
    hom2FromP0Equiv R i (graphDim0 j l.1.src) l.1.deg (s + 1)
      (htgt ▸ h0 ▸ (p1VarToCoord R i j (s + 1) (p1VarD f)).2 l) ⟨hs⟩ r t =
      (if s = pSrcQ i then (-1 : R) else if s = pSrcQ i + 1 then 1 else
        if i ≤ 1 then gradedSign R s else -gradedSign R s) *
      (p1AVal f (p1LabelBoundary R (withPin := false) l.1) (pSrcVec0 R i r) l.1.src).1 t := by
  match i, f, hv, r with
  | 0, f, hv, r =>
    rw [hom2FromP0Equiv_zero, hom2_cast_f00 R htgt h0,
      p1VarD_coord_f00_of_zeroV R f l hv (by dsimp [pSrcQ] at hs; omega), singleV_cast0 R htgt, Pi.smul_apply]
    by_cases h1 : s = 1
    · subst h1; simp [pSrcQ, gradedSign_one_val, pSrcVec0]
    · by_cases h2 : s = 2
      · subst h2; simp [pSrcQ, gradedSign_two_val, pSrcVec0]
      · simp [pSrcQ, h1, h2, smul_eq_mul, pSrcVec0]
  | 1, _, _, r => exact r.elim0
  | m + 2, f, hv, r =>
    rw [hom2FromP0Equiv_succ2, hom2_cast_f10 R htgt h0,
      p1VarD_coord_f10_of_zeroV R f l hv (by dsimp [pSrcQ] at hs; omega), singleV_cast1 R htgt,
      Pi.neg_apply, Pi.smul_apply]
    by_cases h0s : s = 0
    · subst h0s; simp [pSrcQ, pSrcVec0]
    · by_cases h1s : s = 1
      · subst h1s; simp [pSrcQ, gradedSign_one_val, pSrcVec0]
      · simp [pSrcQ, h0s, h1s, smul_eq_mul, pSrcVec0]

/-- Split `fOComplex R i j` into subcomplex `FO_0` (`tgt = 0`) and quotient `FO_1` (`tgt = 1`). -/
def splitFO01 (i j : ℕ) :
    SDR.SplitTwist (fOComplex R i j) (FO0X R i j) (FO1X R i j) :=
  SDR.splitTwist (fOComplex R i j) (FO0X R i j) (FO1X R i j)
    (fun _ ↦ LinearEquiv.refl R _)
    (fun s a ↦ by
      set x : LayerFX R i j s := (layerFSplitEquiv R i j s).symm ((a, 0), 0)
      set f : P1Var0 R i j s := layerFToP1Var R i j s x
      have hV0 : ∀ (l : P1Label) (v : (graphRaw R i).Carrier),
          (graphRaw R j).labelEnd l (p1VVal f v) = p1VVal f ((graphRaw R i).labelEnd l v) :=
        fun _ _ ↦ by rw [p1VVal_layerFToP1Var]; simp
      have h0_ne0 : ∀ (l : P1Label) (hl0 : l.isPin = false) (hl : labelLayer l ≠ 0)
          (v : (graphRaw R i).Carrier), p1AVal f (pA R (withPin := false) l hl0) v = 0 :=
        fun l hl0 hl ↦ p1AVal_layerFToP1Var_of_ne0 R x ⟨l, hl0⟩ hl
      have h0_iota1 : ∀ v, p1AVal f (aiota1 R) v = 0 := fun v ↦ by
        rw [p1AVal_layerFToP1Var_of_layer0 R x ⟨.iota1, rfl⟩ rfl v]
        have hx0 : x ⟨⟨.iota1, rfl⟩, rfl⟩ = 0 := by
          change (hom2SplitCod0Equiv R _ _ _ _ _ _).symm (0, 0) = 0
          exact map_zero _
        rw [hx0, Hom2.toLM_zero, LinearMap.zero_apply, map_zero]
      have hzero_arrow : ∀ (l : P1Label0)
          (hbd : ∀ v, p1AVal f (p1LabelBoundary R (withPin := false) l.1) v = 0),
          (p1VarToCoord R i j (s + 1) (p1VarD f)).2 l = 0 := fun l hbd ↦ by
        have hd0 := p1AVal_d_eq_zero_of_v_and_bdry R f l (hV0 l.1) hbd
        change Hom2.ofLM _ ((evalV R (graphRaw R j) l.1.src).comp
          ((p1AVal (p1VarD f) (pA R (withPin := false) l.1 l.2)).comp
            (singleV R (graphRaw R i) l.1.tgt))) = 0
        rw [hd0, LinearMap.zero_comp, LinearMap.comp_zero, Hom2.ofLM_zero]
      have hpa : ∀ v, p1AVal f (pa0 R) v = 0 ∧ p1AVal f (pa1 R) v = 0 := fun v ↦
        ⟨p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_ne0 .h1 rfl (by decide))
          (h0_ne0 (.kron 1 true) rfl (by decide))) (h0_ne0 (.abv 0 0) rfl (by decide)) v,
         p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_ne0 .h1 rfl (by decide))
          (h0_ne0 (.kron 1 true) rfl (by decide))) (h0_ne0 (.abv 0 1) rfl (by decide)) v⟩
      refine Prod.ext
        (by
          change (hom2SplitCod0Equiv R _ _ _ _ _ _ ((p1VarToCoord R i j (s + 1) (p1VarD f)).2 ⟨.iota1, rfl⟩)).1 = 0
          rw [hzero_arrow ⟨.iota1, rfl⟩ (fun v ↦ p1AVal_zero_path R f v), map_zero]; rfl)
        (funext fun k ↦ hzero_arrow ⟨.rel5 k, rfl⟩ (by
          have h1 : ∀ r : Fin 4, ∀ v, p1AVal f (aiota1 R * ac R r * at_ R) v = 0 := fun r ↦
            p1AVal_mul_zero_of_both R f
              (p1AVal_mul_zero_of_both R f h0_iota1 (h0_ne0 (.c r) rfl (by simp [labelLayer])))
              (h0_ne0 .t rfl (by decide))
          fin_cases k
          · exact h1 0
          · exact p1AVal_sub_zero R f (h1 1)
              (p1AVal_mul_zero_of_both R f (fun v ↦ (hpa v).1) (h0_ne0 .g rfl (by decide)))
          · exact h1 2
          · exact p1AVal_sub_zero R f (h1 3)
              (p1AVal_mul_zero_of_both R f (fun v ↦ (hpa v).2) (h0_ne0 .g rfl (by decide))))))

/-- Subcomplex `FO_0` of `fOComplex`. -/
def fo0Complex (i j : ℕ) : GradedComplex R :=
  ⟨FO0X R i j, (splitFO01 R i j).dA, (splitFO01 R i j).hdA⟩

/-- Quotient complex `FO_1` of `fOComplex`. -/
def fo1Complex (i j : ℕ) : GradedComplex R :=
  ⟨FO1X R i j, (splitFO01 R i j).dB, (splitFO01 R i j).hdB⟩

abbrev splitFO01Delta (i j : ℕ) (s : ℤ) :
    (fo1Complex R i j).X s →ₗ[R] (fo0Complex R i j).X (s + 1) :=
  (splitFO01 R i j).δ s

lemma splitFO01_hδ (i j : ℕ) (s : ℤ) (b : (fo1Complex R i j).X s) :
    (fo0Complex R i j).d (s + 1) (splitFO01Delta R i j s b) +
      splitFO01Delta R i j (s + 1) ((fo1Complex R i j).d s b) = 0 :=
  (splitFO01 R i j).hδ s b

def splitFO01Iso (i j : ℕ) :
    GradedIso (fOComplex R i j)
      ((fo0Complex R i j).twist (fo1Complex R i j) (splitFO01Delta R i j) (splitFO01_hδ R i j)) :=
  (splitFO01 R i j).iso

/-- Evaluation of `f.toLM (pSrcVec0 R i r 0)` for a degree-0 target `Hom2`. -/
private lemma hom2FromP0Equiv_toLM {i b0 : ℕ} {lDeg s : ℤ}
    (f : Hom2 R (graphDim0 i 0) (graphDim1 i 0) b0 0 (lDeg + (s - 1)))
    (hs : s = pSrcQ i - lDeg) (r : Fin (pSrcDim0 i)) :
    f.toLM (pSrcVec0 R i r 0) = (hom2FromP0Equiv R i b0 lDeg s f ⟨hs⟩ r, 0) := by
  cases i with
  | zero =>
    dsimp only [pSrcVec0, singleV_apply_self, Hom2.toLM, LinearMap.coe_mk, AddHom.coe_mk]
    have h0 : lDeg + (s - 1) = 0 := by dsimp [pSrcQ] at hs; omega
    simp only [h0, ↓reduceDIte]
    exact Prod.ext rfl (funext fun k ↦ k.elim0)
  | succ i' =>
    cases i' with
    | zero => exact r.elim0
    | succ m =>
      dsimp only [pSrcVec0, singleV_apply_self, Hom2.toLM, LinearMap.coe_mk, AddHom.coe_mk]
      have h1 : lDeg + (s - 1) = -1 := by dsimp [pSrcQ] at hs; omega
      have hne0 : ¬ (lDeg + (s - 1) = 0) := by omega
      have hne1 : ¬ (lDeg + (s - 1) = 1) := by omega
      simp only [hne0, hne1, h1, ↓reduceDIte]
      exact Prod.ext rfl (funext fun k ↦ k.elim0)

/-- Evaluation of `f.toLM (pSrcVec1 R i r 1)` for a degree-0 target `Hom2`. -/
private lemma hom2FromP1Equiv_toLM {i b0 : ℕ} {lDeg s : ℤ}
    (f : Hom2 R (graphDim0 i 1) (graphDim1 i 1) b0 0 (lDeg + (s - 1)))
    (hs : s = pSrcQ i - lDeg) (r : Fin (pSrcDim1 i)) :
    f.toLM (pSrcVec1 R i r 1) = (hom2FromP1Equiv R i b0 lDeg s f ⟨hs⟩ r, 0) := by
  cases i with
  | zero =>
    dsimp only [pSrcVec1, singleV_apply_self, Hom2.toLM, LinearMap.coe_mk, AddHom.coe_mk]
    have h0 : lDeg + (s - 1) = 0 := by dsimp [pSrcQ] at hs; omega
    simp only [h0, ↓reduceDIte]
    exact Prod.ext rfl (funext fun k ↦ k.elim0)
  | succ i' =>
    cases i' with
    | zero =>
      dsimp only [pSrcVec1, singleV_apply_self, Hom2.toLM, LinearMap.coe_mk, AddHom.coe_mk]
      have h0 : lDeg + (s - 1) = 0 := by dsimp [pSrcQ] at hs; omega
      simp only [h0, ↓reduceDIte]
      exact Prod.ext rfl (funext fun k ↦ k.elim0)
    | succ m =>
      dsimp only [pSrcVec1, singleV_apply_self, Hom2.toLM, LinearMap.coe_mk, AddHom.coe_mk]
      have h1 : lDeg + (s - 1) = -1 := by dsimp [pSrcQ] at hs; omega
      have hne0 : ¬ (lDeg + (s - 1) = 0) := by omega
      have hne1 : ¬ (lDeg + (s - 1) = 1) := by omega
      simp only [hne0, hne1, h1, ↓reduceDIte]
      exact Prod.ext rfl (funext fun k ↦ k.elim0)

/-- Evaluation of `f.toLM (pSrcVec0 R i r 0)` for a degree-1 target `Hom2`. -/
private lemma hom2FromP0Deg1Equiv_toLM {i b1 : ℕ} {lDeg s : ℤ}
    (f : Hom2 R (graphDim0 i 0) (graphDim1 i 0) 0 b1 (lDeg + (s - 1)))
    (hs : s = pSrcQ i + 1 - lDeg) (r : Fin (pSrcDim0 i)) :
    f.toLM (pSrcVec0 R i r 0) = (0, hom2FromP0Deg1Equiv R i b1 lDeg s f ⟨hs⟩ r) := by
  cases i with
  | zero =>
    dsimp only [pSrcVec0, singleV_apply_self, Hom2.toLM, LinearMap.coe_mk, AddHom.coe_mk]
    have h1 : lDeg + (s - 1) = 1 := by dsimp [pSrcQ] at hs; omega
    have hne0 : ¬ (lDeg + (s - 1) = 0) := by omega
    simp only [hne0, h1, ↓reduceDIte]
    exact Prod.ext (funext fun k ↦ k.elim0) rfl
  | succ i' =>
    cases i' with
    | zero => exact r.elim0
    | succ m =>
      dsimp only [pSrcVec0, singleV_apply_self, Hom2.toLM, LinearMap.coe_mk, AddHom.coe_mk]
      have h0 : lDeg + (s - 1) = 0 := by dsimp [pSrcQ] at hs; omega
      simp only [h0, ↓reduceDIte]
      exact Prod.ext (funext fun k ↦ k.elim0) rfl

/-- Evaluation of `f.toLM (pSrcVec1 R i r 1)` for a degree-1 target `Hom2`. -/
private lemma hom2FromP1Deg1Equiv_toLM {i b1 : ℕ} {lDeg s : ℤ}
    (f : Hom2 R (graphDim0 i 1) (graphDim1 i 1) 0 b1 (lDeg + (s - 1)))
    (hs : s = pSrcQ i + 1 - lDeg) (r : Fin (pSrcDim1 i)) :
    f.toLM (pSrcVec1 R i r 1) = (0, hom2FromP1Deg1Equiv R i b1 lDeg s f ⟨hs⟩ r) := by
  cases i with
  | zero =>
    dsimp only [pSrcVec1, singleV_apply_self, Hom2.toLM, LinearMap.coe_mk, AddHom.coe_mk]
    have h1 : lDeg + (s - 1) = 1 := by dsimp [pSrcQ] at hs; omega
    have hne0 : ¬ (lDeg + (s - 1) = 0) := by omega
    simp only [hne0, h1, ↓reduceDIte]
    exact Prod.ext (funext fun k ↦ k.elim0) rfl
  | succ i' =>
    cases i' with
    | zero =>
      dsimp only [pSrcVec1, singleV_apply_self, Hom2.toLM, LinearMap.coe_mk, AddHom.coe_mk]
      have h1 : lDeg + (s - 1) = 1 := by dsimp [pSrcQ] at hs; omega
      have hne0 : ¬ (lDeg + (s - 1) = 0) := by omega
      simp only [hne0, h1, ↓reduceDIte]
      exact Prod.ext (funext fun k ↦ k.elim0) rfl
    | succ m =>
      dsimp only [pSrcVec1, singleV_apply_self, Hom2.toLM, LinearMap.coe_mk, AddHom.coe_mk]
      have h0 : lDeg + (s - 1) = 0 := by dsimp [pSrcQ] at hs; omega
      simp only [h0, ↓reduceDIte]
      exact Prod.ext (funext fun k ↦ k.elim0) rfl

/-- Uniform sign factor of `p1VarD` at degree `s`: `-1` at `s = pSrcQ i`, `+1` at `s = pSrcQ i + 1`. -/
private lemma p1VarD_sign_neg1 (i : ℕ) :
    (if i ≤ 1 then gradedSign R (pSrcQ i) else -gradedSign R (pSrcQ i)) = (-1 : R) := by
  cases i with
  | zero => simp [pSrcQ, gradedSign_one_val]
  | succ i' => cases i' <;> simp [pSrcQ, gradedSign_zero_val, gradedSign_one_val]

private lemma p1VarD_sign_pos1 (i : ℕ) :
    (if i ≤ 1 then gradedSign R (pSrcQ i + 1) else -gradedSign R (pSrcQ i + 1)) = (1 : R) := by
  cases i with
  | zero => simp [pSrcQ, gradedSign_two_val]
  | succ i' => cases i' <;> simp [pSrcQ, gradedSign_one_val, gradedSign_two_val]

/-- Evaluate `hom2FromP0Equiv` on the degree-0 part of `p1VarD f` at `s = pSrcQ i` (sign `-1`)
or `s = pSrcQ i + 1` (sign `+1`), without requiring `graphDim1 j l.1.src = 0`! -/
private lemma p1VarD_coord_p0_deg0 {i j : ℕ} {s : ℤ} (f : P1Var0 R i j s) (l : P1Label0)
    (htgt : l.1.tgt = 0)
    (hv : ∀ x, (graphRaw R j).labelEnd l.1 (p1VVal f x) = p1VVal f ((graphRaw R i).labelEnd l.1 x))
    (hs : s + 1 = pSrcQ i - l.1.deg) (r : Fin (pSrcDim0 i)) (t : Fin (graphDim0 j l.1.src)) :
    (hom2FromP0Equiv R i (graphDim0 j l.1.src) l.1.deg (s + 1)
      { f00 := fun h ↦ ((p1VarToCoord R i j (s + 1) (p1VarD f)).2 l).f00 h ∘ₗ
          (LinearEquiv.funCongrLeft R R (finCongr (congrArg (graphDim0 i) htgt))).toLinearMap
        f01 := fun _ ↦ 0
        f10 := fun h ↦ ((p1VarToCoord R i j (s + 1) (p1VarD f)).2 l).f10 h ∘ₗ
          (LinearEquiv.funCongrLeft R R (finCongr (congrArg (graphDim1 i) htgt))).toLinearMap
        f11 := fun _ ↦ 0 } ⟨hs⟩ r t) =
      (if s = pSrcQ i then (-1 : R) else if s = pSrcQ i + 1 then 1 else
        if i ≤ 1 then gradedSign R s else -gradedSign R s) *
      (p1AVal f (p1LabelBoundary R (withPin := false) l.1) (pSrcVec0 R i r) l.1.src).1 t := by
  have hcast0 : ∀ (v : Fin (graphDim0 i 0) → R),
      singleV R (graphRaw R i) l.1.tgt
        (LinearEquiv.funCongrLeft R R (finCongr (congrArg (graphDim0 i) htgt)) v, 0) =
      singleV R (graphRaw R i) 0 (v, 0) := fun v ↦ by
    generalize hw : l.1.tgt = w at htgt ⊢; subst htgt; rfl
  have hcast1 : ∀ (v : Fin (graphDim1 i 0) → R),
      singleV R (graphRaw R i) l.1.tgt
        (0, LinearEquiv.funCongrLeft R R (finCongr (congrArg (graphDim1 i) htgt)) v) =
      singleV R (graphRaw R i) 0 (0, v) := fun v ↦ by
    generalize hw : l.1.tgt = w at htgt ⊢; subst htgt; rfl
  match i, f, hv, r, hcast0, hcast1 with
  | 0, f, hv, r, hcast0, _ =>
    rw [hom2FromP0Equiv_zero]
    dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [p1VarD_coord_f00_of_zeroV R f l hv (by dsimp [pSrcQ] at hs; omega), hcast0, Pi.smul_apply]
    by_cases h1 : s = 1
    · subst h1; simp [pSrcQ, gradedSign_one_val, pSrcVec0]
    · by_cases h2 : s = 2
      · subst h2; simp [pSrcQ, gradedSign_two_val, pSrcVec0]
      · simp [pSrcQ, h1, h2, smul_eq_mul, pSrcVec0]
  | 1, _, _, r, _, _ => exact r.elim0
  | m + 2, f, hv, r, _, hcast1 =>
    rw [hom2FromP0Equiv_succ2]
    dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [p1VarD_coord_f10_of_zeroV R f l hv (by dsimp [pSrcQ] at hs; omega), hcast1, Pi.neg_apply, Pi.smul_apply]
    by_cases h0s : s = 0
    · subst h0s; simp [pSrcQ, gradedSign_zero_val, pSrcVec0]
    · by_cases h1s : s = 1
      · subst h1s; simp [pSrcQ, gradedSign_one_val, pSrcVec0]
      · simp [pSrcQ, h0s, h1s, smul_eq_mul, pSrcVec0]

/-- Evaluate `hom2FromP1Equiv` on the degree-0 part of `p1VarD f` at `l.1.tgt = 1`. -/
private lemma p1VarD_coord_p1_deg0 {i j : ℕ} {s : ℤ} (f : P1Var0 R i j s) (l : P1Label0)
    (htgt : l.1.tgt = 1) (h0 : graphDim1 j l.1.src = 0)
    (hv : ∀ x, (graphRaw R j).labelEnd l.1 (p1VVal f x) = p1VVal f ((graphRaw R i).labelEnd l.1 x))
    (hs : s + 1 = pSrcQ i - l.1.deg) (r : Fin (pSrcDim1 i)) (t : Fin (graphDim0 j l.1.src)) :
    hom2FromP1Equiv R i (graphDim0 j l.1.src) l.1.deg (s + 1)
      (htgt ▸ h0 ▸ (p1VarToCoord R i j (s + 1) (p1VarD f)).2 l) ⟨hs⟩ r t =
      (if s = pSrcQ i then (-1 : R) else if s = pSrcQ i + 1 then 1 else
        if i ≤ 1 then gradedSign R s else -gradedSign R s) *
      (p1AVal f (p1LabelBoundary R (withPin := false) l.1) (pSrcVec1 R i r) l.1.src).1 t := by
  match i, f, hv, r with
  | 0, f, hv, r =>
    rw [hom2FromP1Equiv_zero, hom2_cast_f00 R htgt h0,
      p1VarD_coord_f00_of_zeroV R f l hv (by dsimp [pSrcQ] at hs; omega), singleV_cast0 R htgt, Pi.smul_apply]
    by_cases h1 : s = 1
    · subst h1; simp [pSrcQ, gradedSign_one_val, pSrcVec1]
    · by_cases h2 : s = 2
      · subst h2; simp [pSrcQ, gradedSign_two_val, pSrcVec1]
      · simp [pSrcQ, h1, h2, smul_eq_mul, pSrcVec1]
  | 1, f, hv, r =>
    rw [hom2FromP1Equiv_one, hom2_cast_f00 R htgt h0,
      p1VarD_coord_f00_of_zeroV R f l hv (by dsimp [pSrcQ] at hs; omega), singleV_cast0 R htgt, Pi.smul_apply]
    by_cases h1 : s = 1
    · subst h1; simp [pSrcQ, gradedSign_one_val, pSrcVec1]
    · by_cases h2 : s = 2
      · subst h2; simp [pSrcQ, gradedSign_two_val, pSrcVec1]
      · simp [pSrcQ, h1, h2, smul_eq_mul, pSrcVec1]
  | m + 2, f, hv, r =>
    rw [hom2FromP1Equiv_succ2, hom2_cast_f10 R htgt h0,
      p1VarD_coord_f10_of_zeroV R f l hv (by dsimp [pSrcQ] at hs; omega), singleV_cast1 R htgt,
      Pi.neg_apply, Pi.smul_apply]
    by_cases h0s : s = 0
    · subst h0s; simp [pSrcQ, gradedSign_zero_val, pSrcVec1]
    · by_cases h1s : s = 1
      · subst h1s; simp [pSrcQ, gradedSign_one_val, pSrcVec1]
      · simp [pSrcQ, h0s, h1s, smul_eq_mul, pSrcVec1]

/-- Evaluate `hom2FromP0Deg1Equiv` on the degree-1 part of `p1VarD f` (`l.1.tgt = 0`, `graphDim0 j l.1.src = 0` after splitting). -/
private lemma p1VarD_coord_p0_deg1 {i j : ℕ} {s : ℤ} (f : P1Var0 R i j s) (l : P1Label0)
    (htgt : l.1.tgt = 0)
    (hv : ∀ x, (graphRaw R j).labelEnd l.1 (p1VVal f x) = p1VVal f ((graphRaw R i).labelEnd l.1 x))
    (hs : s + 1 = pSrcQ i + 1 - l.1.deg) (r : Fin (pSrcDim0 i)) (t : Fin (graphDim1 j l.1.src)) :
    (hom2FromP0Deg1Equiv R i (graphDim1 j l.1.src) l.1.deg (s + 1)
      { f00 := fun _ ↦ 0
        f01 := fun h ↦ ((p1VarToCoord R i j (s + 1) (p1VarD f)).2 l).f01 h ∘ₗ
          (LinearEquiv.funCongrLeft R R (finCongr (congrArg (graphDim0 i) htgt))).toLinearMap
        f10 := fun _ ↦ 0
        f11 := fun h ↦ ((p1VarToCoord R i j (s + 1) (p1VarD f)).2 l).f11 h ∘ₗ
          (LinearEquiv.funCongrLeft R R (finCongr (congrArg (graphDim1 i) htgt))).toLinearMap } ⟨hs⟩ r t) =
      (if s = pSrcQ i then (-1 : R) else if s = pSrcQ i + 1 then 1 else
        if i ≤ 1 then gradedSign R s else -gradedSign R s) *
      (p1AVal f (p1LabelBoundary R (withPin := false) l.1) (pSrcVec0 R i r) l.1.src).2 t := by
  have hcast0 : ∀ (v : Fin (graphDim0 i 0) → R),
      singleV R (graphRaw R i) l.1.tgt
        (LinearEquiv.funCongrLeft R R (finCongr (congrArg (graphDim0 i) htgt)) v, 0) =
      singleV R (graphRaw R i) 0 (v, 0) := fun v ↦ by
    generalize hw : l.1.tgt = w at htgt ⊢; subst htgt; rfl
  have hcast1 : ∀ (v : Fin (graphDim1 i 0) → R),
      singleV R (graphRaw R i) l.1.tgt
        (0, LinearEquiv.funCongrLeft R R (finCongr (congrArg (graphDim1 i) htgt)) v) =
      singleV R (graphRaw R i) 0 (0, v) := fun v ↦ by
    generalize hw : l.1.tgt = w at htgt ⊢; subst htgt; rfl
  match i, f, hv, r, hcast0, hcast1 with
  | 0, f, hv, r, hcast0, _ =>
    rw [hom2FromP0Deg1Equiv_zero]
    dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [p1VarD_coord_f01_of_zeroV R f l hv (by dsimp [pSrcQ] at hs; omega), hcast0, Pi.smul_apply]
    by_cases h1 : s = 1
    · subst h1; simp [pSrcQ, gradedSign_one_val, pSrcVec0]
    · by_cases h2 : s = 2
      · subst h2; simp [pSrcQ, gradedSign_two_val, pSrcVec0]
      · simp [pSrcQ, h1, h2, smul_eq_mul, pSrcVec0]
  | 1, _, _, r, _, _ => exact r.elim0
  | m + 2, f, hv, r, _, hcast1 =>
    rw [hom2FromP0Deg1Equiv_succ2]
    dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [p1VarD_coord_f11_of_zeroV R f l hv (by dsimp [pSrcQ] at hs; omega), hcast1, Pi.neg_apply, Pi.smul_apply]
    by_cases h0s : s = 0
    · subst h0s; simp [pSrcQ, gradedSign_zero_val, pSrcVec0]
    · by_cases h1s : s = 1
      · subst h1s; simp [pSrcQ, gradedSign_one_val, pSrcVec0]
      · simp [pSrcQ, h0s, h1s, smul_eq_mul, pSrcVec0]

/-- Polymorphic linear map constructor (reducible so `dsimp` unfolds it automatically). -/
@[reducible] def mkLM' {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M → N) (ha : ∀ x y, f (x + y) = f x + f y) (hs : ∀ (c : R) x, f (c • x) = c • f x) :
    M →ₗ[R] N :=
  ⟨⟨f, ha⟩, hs⟩

/-- `FO_1` is isomorphic to the 2-term complex `(Fin 4 → Fin (pSrcDim1 i) → R) --(-id)--> (Fin 4 → Fin (pSrcDim1 i) → R)`
in degrees `pSrcQ i, pSrcQ i + 1`, hence contractible. -/
def fo1SDR (i j : ℕ) : SDR (fo1Complex R i j) (GradedComplex.zero R) := by
  let q := pSrcQ i
  let M := Fin 4 → Fin (pSrcDim1 i) → R
  let eDeg : ∀ s, FO1X R i j s ≃ₗ[R] (SDR.twoTermComplex (R := R) q (-LinearMap.id : M →ₗ[R] M)).X s := fun s ↦
    { toFun := fun ⟨i1, r5⟩ ↦
        (fun h ↦ fun k r ↦ hom2FromP1Equiv R i 4 0 s i1 ⟨by have := h.down; omega⟩ r k,
         fun h ↦ fun k r ↦ hom2FromP1Equiv R i 1 (-1) s (r5 k) ⟨by have := h.down; omega⟩ r 0)
      invFun := fun ⟨u, v⟩ ↦
        ((hom2FromP1Equiv R i 4 0 s).symm (fun h r k ↦ u ⟨by have := h.down; omega⟩ k r),
         fun k ↦ (hom2FromP1Equiv R i 1 (-1) s).symm (fun h r _ ↦ v ⟨by have := h.down; omega⟩ k r))
      left_inv := fun ⟨i1, r5⟩ ↦ Prod.ext
        (by
          apply (hom2FromP1Equiv R i 4 0 s).injective
          rw [(hom2FromP1Equiv R i 4 0 s).apply_symm_apply])
        (funext fun k ↦ by
          apply (hom2FromP1Equiv R i 1 (-1) s).injective
          rw [(hom2FromP1Equiv R i 1 (-1) s).apply_symm_apply]
          funext h r t; fin_cases t; rfl)
      right_inv := fun ⟨u, v⟩ ↦ Prod.ext
        (funext fun h ↦ funext fun k ↦ funext fun r ↦ by
          dsimp only; rw [(hom2FromP1Equiv R i 4 0 s).apply_symm_apply])
        (funext fun h ↦ funext fun k ↦ funext fun r ↦ by
          dsimp only; rw [(hom2FromP1Equiv R i 1 (-1) s).apply_symm_apply])
      map_add' := fun _ _ ↦ Prod.ext
        (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ by simp only [Prod.fst_add, Pi.add_apply, map_add]; rfl)
        (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ by simp only [Prod.snd_add, Pi.add_apply, map_add]; rfl)
      map_smul' := fun _ _ ↦ Prod.ext
        (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ by simp only [Prod.smul_fst, Pi.smul_apply, map_smul]; rfl)
        (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ by simp only [Prod.smul_snd, Pi.smul_apply, map_smul]; rfl) }
  have hIso : GradedIso (fo1Complex R i j) (SDR.twoTermComplex (R := R) q (-LinearMap.id : M →ₗ[R] M)) :=
    { e := eDeg
      comm := fun s (b : FO1X R i j s) ↦ by
        symm
        refine Prod.ext (funext fun h ↦ funext fun k ↦ funext fun r ↦ ?_) (funext fun h ↦ funext fun k ↦ funext fun r ↦ ?_)
        · -- `iota1_O` component of `d b`: boundary of `iota1` is `0`.
          set x : LayerFX R i j s := (layerFSplitEquiv R i j s).symm (((0, b), 0))
          set f : P1Var0 R i j s := layerFToP1Var R i j s x
          have hV0 : ∀ v, (graphRaw R j).labelEnd .iota1 (p1VVal f v) =
              p1VVal f ((graphRaw R i).labelEnd .iota1 v) := fun _ ↦ by rw [p1VVal_layerFToP1Var]; simp
          have hd0 := p1AVal_d_eq_zero_of_v_and_bdry R f ⟨.iota1, rfl⟩ hV0 (fun v ↦ p1AVal_zero_path R f v)
          have hcoord0 : (p1VarToCoord R i j (s + 1) (p1VarD f)).2 ⟨.iota1, rfl⟩ = 0 := by
            change Hom2.ofLM _ ((evalV R (graphRaw R j) 3).comp
              ((p1AVal (p1VarD f) (aiota1 R)).comp (singleV R (graphRaw R i) 1))) = 0
            rw [hd0, LinearMap.zero_comp, LinearMap.comp_zero, Hom2.ofLM_zero]
          change hom2FromP1Equiv R i 4 0 (s + 1)
            ((hom2SplitCod0Equiv R _ _ _ _ _ _ ((p1VarToCoord R i j (s + 1) (p1VarD f)).2 ⟨.iota1, rfl⟩)).1) _ r k = 0
          rw [hcoord0, map_zero, Prod.fst_zero, map_zero]; rfl
        · -- `rel5 k` component of `d b` at `s + 1 = q + 1`, i.e., `s = q`.
          have hs : s = q := by have := h.down; omega
          subst hs
          set x : LayerFX R i j q := (layerFSplitEquiv R i j q).symm (((0, b), 0))
          set f : P1Var0 R i j q := layerFToP1Var R i j q x
          have hV0 : ∀ v, (graphRaw R j).labelEnd (.rel5 k) (p1VVal f v) =
              p1VVal f ((graphRaw R i).labelEnd (.rel5 k) v) := fun _ ↦ by rw [p1VVal_layerFToP1Var]; simp
          have hstep := p1VarD_coord_p1_deg0 R f ⟨.rel5 k, rfl⟩ rfl rfl hV0 (by dsimp [P1Label.deg]; omega) r 0
          change hom2FromP1Equiv R i 1 (-1) (q + 1) ((p1VarToCoord R i j (q + 1) (p1VarD f)).2 ⟨.rel5 k, rfl⟩) _ r 0 =
            -(hom2FromP1Equiv R i 4 0 q b.1 ⟨by omega⟩ r k)
          rw [hstep]
          simp only [q, ↓reduceIte, neg_one_mul]
          congr 1
          have h0_ne0 : ∀ (l : P1Label) (hl0 : l.isPin = false) (hl : labelLayer l ≠ 0) v,
              p1AVal f (pA R (withPin := false) l hl0) v = 0 := fun l hl0 hl ↦
            p1AVal_layerFToP1Var_of_ne0 R x ⟨l, hl0⟩ hl
          have hpa : ∀ v, p1AVal f (pa0 R) v = 0 ∧ p1AVal f (pa1 R) v = 0 := fun v ↦
            ⟨p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_ne0 .h1 rfl (by decide))
              (h0_ne0 (.kron 1 true) rfl (by decide))) (h0_ne0 (.abv 0 0) rfl (by decide)) v,
             p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_ne0 .h1 rfl (by decide))
              (h0_ne0 (.kron 1 true) rfl (by decide))) (h0_ne0 (.abv 0 1) rfl (by decide)) v⟩
          have hct : (p1AVal f (aiota1 R * ac R k * at_ R) (pSrcVec1 R i r) 5).1 0 =
              hom2FromP1Equiv R i 4 0 q b.1 ⟨by omega⟩ r k := by
            rw [p1AVal_mul_path, h0_ne0 .t rfl (by decide), zero_add, P1ZeroDiffRaw.action_pA,
              p1AVal_mul_path, h0_ne0 (.c k) rfl (by simp [labelLayer]), zero_add, P1ZeroDiffRaw.action_pA,
              p1AVal_layerFToP1Var_of_layer0 R x ⟨.iota1, rfl⟩ rfl]
            have hi1 : x ⟨⟨.iota1, rfl⟩, rfl⟩ = (hom2SplitCod0Equiv R _ _ _ _ _ _).symm (b.1, 0) := rfl
            rw [hi1, hom2SplitCod0Equiv_symm_fst_toLM, hom2FromP1Equiv_toLM R b.1 (by omega : q = pSrcQ i - 0) r]
            exact graphRaw_c_t_on_O_end R j k (hom2FromP1Equiv R i 4 0 q b.1 ⟨by omega⟩ r)
          fin_cases k
          · exact hct
          · dsimp only [p1LabelBoundary]
            rw [p1AVal_sub_path, p1AVal_mul_zero_of_both R f (fun v ↦ (hpa v).1) (h0_ne0 .g rfl (by decide)),
              sub_zero]
            exact hct
          · exact hct
          · dsimp only [p1LabelBoundary]
            rw [p1AVal_sub_path, p1AVal_mul_zero_of_both R f (fun v ↦ (hpa v).2) (h0_ne0 .g rfl (by decide)),
              sub_zero]
            exact hct }
  exact (SDR.ofIso hIso).trans (twoTermEquivZeroSDR q (LinearEquiv.neg R))

/-- Model 3-term complex for `FO_0`:
`((Fin (pSrcDim0 i) → Fin 3 → R)^2) --(-d₀)--> ((Fin (pSrcDim0 i) → Fin 4 → R)^3) --(+d₁)--> (Fin 6 → Fin (pSrcDim0 i) → R)`. -/
def fo0D0 (i : ℕ) :
    ((Fin (pSrcDim0 i) → Fin 3 → R) × (Fin (pSrcDim0 i) → Fin 3 → R)) →ₗ[R]
      ((Fin (pSrcDim0 i) → Fin 4 → R) × (Fin (pSrcDim0 i) → Fin 4 → R) × (Fin (pSrcDim0 i) → Fin 4 → R)) :=
  mkLM' R
    (fun ⟨u0, u1⟩ ↦
      (fun r ↦ polyMulX R 3 (u0 r) - polyMulY R 3 (u1 r),
       fun r ↦ polyMulX R 3 (u1 r),
       fun r ↦ polyMulY R 3 (u0 r)))
    (fun ⟨_, _⟩ ⟨_, _⟩ ↦ Prod.ext (funext fun _ ↦ by simp only [Prod.fst_add, Pi.add_apply, map_add]; abel)
      (Prod.ext (funext fun _ ↦ by simp only [Prod.snd_add, Pi.add_apply, map_add]; rfl)
        (funext fun _ ↦ by simp only [Pi.add_apply, map_add]; rfl)))
    (fun c ⟨_, _⟩ ↦ Prod.ext (funext fun _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul, smul_sub])
      (Prod.ext (funext fun _ ↦ by simp only [Prod.smul_snd, Pi.smul_apply, map_smul]; rfl)
        (funext fun _ ↦ by simp only [Prod.smul_fst, Pi.smul_apply, map_smul]; rfl)))

def fo0D1 (i : ℕ) :
    ((Fin (pSrcDim0 i) → Fin 4 → R) × (Fin (pSrcDim0 i) → Fin 4 → R) × (Fin (pSrcDim0 i) → Fin 4 → R)) →ₗ[R]
      (Fin 6 → Fin (pSrcDim0 i) → R) :=
  mkLM' R
    (fun ⟨r0, rX, rY⟩ k r ↦
      match k with
      | ⟨0, _⟩ => rY r 0
      | ⟨1, _⟩ => rY r 1 - r0 r 0
      | ⟨2, _⟩ => rX r 2 + r0 r 3
      | ⟨3, _⟩ => rX r 3
      | ⟨4, _⟩ => rX r 0 - rY r 2 + r0 r 1
      | ⟨5, _⟩ => rX r 1 - rY r 3 + r0 r 2)
    (fun ⟨_, _, _⟩ ⟨_, _, _⟩ ↦ funext fun k ↦ funext fun r ↦ by fin_cases k <;> (dsimp; try abel))
    (fun c ⟨_, _, _⟩ ↦ funext fun k ↦ funext fun r ↦ by fin_cases k <;> (dsimp; try ring))

lemma fo0D1_comp_fo0D0 (i : ℕ) : (fo0D1 R i).comp (fo0D0 R i) = 0 := by
  apply LinearMap.ext; intro ⟨u0, u1⟩; funext k r
  fin_cases k <;> (simp [fo0D0, fo0D1, polyMulX, polyMulY, mkLM, mkLM']; try abel)

def fo0H1 (i : ℕ) :
    ((Fin (pSrcDim0 i) → Fin 4 → R) × (Fin (pSrcDim0 i) → Fin 4 → R) × (Fin (pSrcDim0 i) → Fin 4 → R)) →ₗ[R]
      ((Fin (pSrcDim0 i) → Fin 3 → R) × (Fin (pSrcDim0 i) → Fin 3 → R)) :=
  mkLM' R
    (fun ⟨_, rX, rY⟩ ↦
      (fun r k ↦ rY r ⟨k.1 + 1, by omega⟩,
       fun r k ↦ rX r ⟨k.1, by omega⟩))
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

def fo0H2 (i : ℕ) :
    (Fin 6 → Fin (pSrcDim0 i) → R) →ₗ[R]
      ((Fin (pSrcDim0 i) → Fin 4 → R) × (Fin (pSrcDim0 i) → Fin 4 → R) × (Fin (pSrcDim0 i) → Fin 4 → R)) :=
  mkLM' R
    (fun s ↦
      (fun r t ↦ match t with | ⟨0, _⟩ => -s 1 r | ⟨1, _⟩ => s 4 r | ⟨2, _⟩ => s 5 r | ⟨3, _⟩ => s 2 r,
       fun r t ↦ if t.1 = 3 then s 3 r else 0,
       fun r t ↦ if t.1 = 0 then s 0 r else 0))
    (fun _ _ ↦ Prod.ext
      (funext fun r ↦ funext fun t ↦ by fin_cases t <;> (simp only [Prod.fst_add, Pi.add_apply]; try abel))
      (Prod.ext (funext fun r ↦ funext fun t ↦ by fin_cases t <;> simp)
        (funext fun r ↦ funext fun t ↦ by fin_cases t <;> simp)))
    (fun c _ ↦ Prod.ext
      (funext fun r ↦ funext fun t ↦ by fin_cases t <;> (simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul]; try ring))
      (Prod.ext (funext fun r ↦ funext fun t ↦ by fin_cases t <;> simp)
        (funext fun r ↦ funext fun t ↦ by fin_cases t <;> simp)))

/-- `FO_0` is contractible (`SDR` onto `GradedComplex.zero R`). -/
def fo0SDR (i j : ℕ) : SDR (fo0Complex R i j) (GradedComplex.zero R) := by
  let q := pSrcQ i
  let d0 := (-1 : ℤˣ) • fo0D0 R i
  let d1 := (1 : ℤˣ) • fo0D1 R i
  have hd : ∀ x, d1 (d0 x) = 0 := fun x ↦ by
    change ((1 : ℤˣ) • fo0D1 R i) (((-1 : ℤˣ) • fo0D0 R i) x) = 0
    rw [one_smul, LinearMap.smul_apply, Units.smul_def, Units.val_neg, Units.val_one, neg_one_smul, map_neg,
      show fo0D1 R i (fo0D0 R i x) = ((fo0D1 R i).comp (fo0D0 R i)) x from rfl,
      fo0D1_comp_fo0D0, LinearMap.zero_apply, neg_zero]
  let eDeg : ∀ s, FO0X R i j s ≃ₗ[R] (threeTermComplex q d0 d1 hd).X s := fun s ↦
    { toFun := fun ⟨⟨i00, i01⟩, ⟨iR0, iRX, iRY⟩, s5⟩ ↦
        (fun h ↦
            (hom2FromP0Equiv R i 3 0 s i00 ⟨by have := h.down; omega⟩,
             hom2FromP0Equiv R i 3 0 s i01 ⟨by have := h.down; omega⟩),
         fun h ↦
            (hom2FromP0Equiv R i 4 (-1) s iR0 ⟨by have := h.down; omega⟩,
             hom2FromP0Equiv R i 4 (-1) s iRX ⟨by have := h.down; omega⟩,
             hom2FromP0Equiv R i 4 (-1) s iRY ⟨by have := h.down; omega⟩),
         fun h ↦ fun k r ↦
            hom2FromP0Equiv R i 1 (-2) s (s5 k) ⟨by have := h.down; omega⟩ r 0)
      invFun := fun ⟨u, v, w⟩ ↦
        (((hom2FromP0Equiv R i 3 0 s).symm (fun h ↦ (u ⟨by have := h.down; omega⟩).1),
          (hom2FromP0Equiv R i 3 0 s).symm (fun h ↦ (u ⟨by have := h.down; omega⟩).2)),
         ((hom2FromP0Equiv R i 4 (-1) s).symm (fun h ↦ (v ⟨by have := h.down; omega⟩).1),
          (hom2FromP0Equiv R i 4 (-1) s).symm (fun h ↦ (v ⟨by have := h.down; omega⟩).2.1),
          (hom2FromP0Equiv R i 4 (-1) s).symm (fun h ↦ (v ⟨by have := h.down; omega⟩).2.2)),
         fun k ↦ (hom2FromP0Equiv R i 1 (-2) s).symm (fun h r _ ↦ w ⟨by have := h.down; omega⟩ k r))
      left_inv := fun ⟨⟨i00, i01⟩, ⟨iR0, iRX, iRY⟩, s5⟩ ↦
        Prod.ext
          (Prod.ext
            (by apply (hom2FromP0Equiv R i 3 0 s).injective; rw [(hom2FromP0Equiv R i 3 0 s).apply_symm_apply])
            (by apply (hom2FromP0Equiv R i 3 0 s).injective; rw [(hom2FromP0Equiv R i 3 0 s).apply_symm_apply]))
          (Prod.ext
            (Prod.ext
              (by apply (hom2FromP0Equiv R i 4 (-1) s).injective; rw [(hom2FromP0Equiv R i 4 (-1) s).apply_symm_apply])
              (Prod.ext
                (by apply (hom2FromP0Equiv R i 4 (-1) s).injective; rw [(hom2FromP0Equiv R i 4 (-1) s).apply_symm_apply])
                (by apply (hom2FromP0Equiv R i 4 (-1) s).injective; rw [(hom2FromP0Equiv R i 4 (-1) s).apply_symm_apply])))
            (funext fun k ↦ by
              apply (hom2FromP0Equiv R i 1 (-2) s).injective
              rw [(hom2FromP0Equiv R i 1 (-2) s).apply_symm_apply]
              funext h r t; fin_cases t; rfl))
      right_inv := fun ⟨u, v, w⟩ ↦
        Prod.ext
          (funext fun h ↦ Prod.ext
            (by dsimp only; rw [(hom2FromP0Equiv R i 3 0 s).apply_symm_apply])
            (by dsimp only; rw [(hom2FromP0Equiv R i 3 0 s).apply_symm_apply]))
          (Prod.ext
            (funext fun h ↦ Prod.ext
              (by dsimp only; rw [(hom2FromP0Equiv R i 4 (-1) s).apply_symm_apply])
              (Prod.ext
                (by dsimp only; rw [(hom2FromP0Equiv R i 4 (-1) s).apply_symm_apply])
                (by dsimp only; rw [(hom2FromP0Equiv R i 4 (-1) s).apply_symm_apply])))
            (funext fun h ↦ funext fun k ↦ funext fun r ↦ by
              dsimp only; rw [(hom2FromP0Equiv R i 1 (-2) s).apply_symm_apply]))
      map_add' := fun _ _ ↦ Prod.ext (funext fun _ ↦ Prod.ext (by simp only [map_add, Prod.fst_add, Prod.snd_add, Pi.add_apply]; rfl) (by simp only [map_add, Prod.fst_add, Prod.snd_add, Pi.add_apply]; rfl))
        (Prod.ext (funext fun _ ↦ Prod.ext (by simp only [map_add, Prod.fst_add, Prod.snd_add, Pi.add_apply]; rfl)
          (Prod.ext (by simp only [map_add, Prod.fst_add, Prod.snd_add, Pi.add_apply]; rfl) (by simp only [map_add, Prod.fst_add, Prod.snd_add, Pi.add_apply]; rfl)))
          (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ by simp only [map_add, Prod.fst_add, Prod.snd_add, Pi.add_apply]; rfl))
      map_smul' := fun _ _ ↦ Prod.ext (funext fun _ ↦ Prod.ext (by simp only [map_smul, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply]; rfl) (by simp only [map_smul, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply]; rfl))
        (Prod.ext (funext fun _ ↦ Prod.ext (by simp only [map_smul, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply]; rfl)
          (Prod.ext (by simp only [map_smul, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply]; rfl) (by simp only [map_smul, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply]; rfl)))
          (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ by simp only [map_smul, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply]; rfl)) }
  have hIso : GradedIso (fo0Complex R i j) (threeTermComplex q d0 d1 hd) :=
    { e := eDeg
      comm := fun s a ↦ by
        symm
        set x : LayerFX R i j s := (layerFSplitEquiv R i j s).symm (((a, 0), 0))
        set f : P1Var0 R i j s := layerFToP1Var R i j s x
        have hV0 : ∀ (l : P1Label) (v : (graphRaw R i).Carrier),
            (graphRaw R j).labelEnd l (p1VVal f v) = p1VVal f ((graphRaw R i).labelEnd l v) :=
          fun _ _ ↦ by rw [p1VVal_layerFToP1Var]; simp
        have h0_ne0 : ∀ (l : P1Label) (hl0 : l.isPin = false) (hl : labelLayer l ≠ 0) v,
            p1AVal f (pA R (withPin := false) l hl0) v = 0 := fun l hl0 hl ↦
          p1AVal_layerFToP1Var_of_ne0 R x ⟨l, hl0⟩ hl
        have hzero_arrow : ∀ (l : P1Label0)
            (hbd : ∀ v, p1AVal f (p1LabelBoundary R (withPin := false) l.1) v = 0),
            (p1VarToCoord R i j (s + 1) (p1VarD f)).2 l = 0 := fun l hbd ↦ by
          have hd0 := p1AVal_d_eq_zero_of_v_and_bdry R f l (hV0 l.1) hbd
          change Hom2.ofLM _ ((evalV R (graphRaw R j) l.1.src).comp
            ((p1AVal (p1VarD f) (pA R (withPin := false) l.1 l.2)).comp
              (singleV R (graphRaw R i) l.1.tgt))) = 0
          rw [hd0, LinearMap.zero_comp, LinearMap.comp_zero, Hom2.ofLM_zero]
        have h0_iota1 : ∀ v, p1AVal f (aiota1 R) v = 0 := fun v ↦ by
          rw [p1AVal_layerFToP1Var_of_layer0 R x ⟨.iota1, rfl⟩ rfl v]
          have hx0 : x ⟨⟨.iota1, rfl⟩, rfl⟩ = 0 := by
            change (hom2SplitCod0Equiv R _ _ _ _ _ _).symm (0, 0) = 0; exact map_zero _
          rw [hx0, Hom2.toLM_zero, LinearMap.zero_apply, map_zero]
        have h0_rel5 : ∀ (k : Fin 4) v, p1AVal f (ar5 R k) v = 0 := fun k v ↦ by
          rw [p1AVal_layerFToP1Var_of_layer0 R x ⟨.rel5 k, rfl⟩ rfl v]
          have hx0 : x ⟨⟨.rel5 k, rfl⟩, rfl⟩ = 0 := rfl
          rw [hx0, Hom2.toLM_zero, LinearMap.zero_apply, map_zero]
        refine Prod.ext (funext fun h ↦ Prod.ext ?_ ?_)
          (Prod.ext (funext fun h ↦ Prod.ext ?_ (Prod.ext ?_ ?_)) (funext fun h ↦ funext fun k ↦ funext fun r ↦ ?_))
        · -- `iota00_O`
          change hom2FromP0Equiv R i 3 0 (s + 1)
            ((hom2SplitCod0Equiv R _ _ _ _ _ _ ((p1VarToCoord R i j (s + 1) (p1VarD f)).2 ⟨.iota00, rfl⟩)).1) _ = 0
          rw [hzero_arrow ⟨.iota00, rfl⟩ (fun v ↦ p1AVal_zero_path R f v), map_zero, Prod.fst_zero, map_zero]; rfl
        · -- `iota01_O`
          change hom2FromP0Equiv R i 3 0 (s + 1)
            ((hom2SplitCod0Equiv R _ _ _ _ _ _ ((p1VarToCoord R i j (s + 1) (p1VarD f)).2 ⟨.iota01, rfl⟩)).1) _ = 0
          rw [hzero_arrow ⟨.iota01, rfl⟩ (fun v ↦ p1AVal_zero_path R f v), map_zero, Prod.fst_zero, map_zero]; rfl
        · -- `iotaR0_O` at `s = q`
          have hs : s = q := by have := h.down; omega
          subst hs; funext r t
          have hstep := p1VarD_coord_p0_deg0 R f ⟨.iotaR0, rfl⟩ rfl (hV0 .iotaR0) (by dsimp [P1Label.deg]; omega) r
            ⟨r1Dim0_3 j + t.1, by dsimp [graphDim0]; omega⟩
          change hom2FromP0Equiv R i 4 (-1) (q + 1)
            ((hom2SplitCod0Equiv R (graphDim0 i 0) (graphDim1 i 0) (r1Dim0_3 j) 4 (graphDim1 j 3) (-1 + (q + 1 - 1))
              ((p1VarToCoord R i j (q + 1) (p1VarD f)).2 ⟨.iotaR0, rfl⟩)).1) ⟨by omega⟩ r t =
            (((-1 : ℤˣ) • fo0D0 R i) (hom2FromP0Equiv R i 3 0 q a.1.1 ⟨by omega⟩,
              hom2FromP0Equiv R i 3 0 q a.1.2 ⟨by omega⟩)).1 r t
          rw [LinearMap.smul_apply, Units.smul_def, Units.val_neg, Units.val_one, neg_one_smul]
          change hom2FromP0Equiv R i 4 (-1) (q + 1) _ ⟨by omega⟩ r t =
            -(polyMulX R 3 (hom2FromP0Equiv R i 3 0 q a.1.1 ⟨by omega⟩ r) t -
              polyMulY R 3 (hom2FromP0Equiv R i 3 0 q a.1.2 ⟨by omega⟩ r) t)
          rw [hom2FromP0Equiv_split_O, hstep]; simp only [q, ↓reduceIte, neg_one_mul]; congr 1
          dsimp only [p1LabelBoundary]
          rw [p1AVal_sub_path, Pi.sub_apply, Prod.fst_sub, Pi.sub_apply]
          have hmul : ∀ (is00 : Bool) (isX : Bool),
              (p1AVal f (pA R (withPin := false) (if is00 then .iota00 else .iota01) (by cases is00 <;> rfl) *
                  pA R (withPin := false) (.kron 1 isX) rfl) (pSrcVec0 R i r) 3).1
                ⟨r1Dim0_3 j + t.1, by dsimp [graphDim0]; omega⟩ =
              (if isX then polyMulX R 3 else polyMulY R 3)
                (hom2FromP0Equiv R i 3 0 q (if is00 then a.1.1 else a.1.2) ⟨by omega⟩ r) t := by
            intro is00 isX
            cases is00
            · simp only [Bool.false_eq_true, ↓reduceIte]
              rw [p1AVal_mul_path, h0_ne0 (.kron 1 isX) rfl (by simp [labelLayer]), zero_add, P1ZeroDiffRaw.action_pA,
                p1AVal_layerFToP1Var_of_layer0 R x ⟨.iota01, rfl⟩ rfl]
              have hcomp : x ⟨⟨.iota01, rfl⟩, rfl⟩ = (hom2SplitCod0Equiv R _ _ _ _ _ _).symm (a.1.2, 0) := rfl
              rw [hcomp, hom2SplitCod0Equiv_symm_fst_toLM,
                hom2FromP0Equiv_toLM R a.1.2 (by omega : q = pSrcQ i - 0) r, graphRaw_kron1_on_O]
              cases isX <;> simp [finAddSplitEquiv]
            · simp only [↓reduceIte]
              rw [p1AVal_mul_path, h0_ne0 (.kron 1 isX) rfl (by simp [labelLayer]), zero_add, P1ZeroDiffRaw.action_pA,
                p1AVal_layerFToP1Var_of_layer0 R x ⟨.iota00, rfl⟩ rfl]
              have hcomp : x ⟨⟨.iota00, rfl⟩, rfl⟩ = (hom2SplitCod0Equiv R _ _ _ _ _ _).symm (a.1.1, 0) := rfl
              rw [hcomp, hom2SplitCod0Equiv_symm_fst_toLM,
                hom2FromP0Equiv_toLM R a.1.1 (by omega : q = pSrcQ i - 0) r, graphRaw_kron1_on_O]
              cases isX <;> simp [finAddSplitEquiv]
          have h1 := hmul true true
          have h2 := hmul false false
          simp only [↓reduceIte, Bool.false_eq_true] at h1 h2
          change ((p1AVal f (aiota00 R * xR R)) (pSrcVec0 R i r) 3).1 ⟨r1Dim0_3 j + t.1, by dsimp [graphDim0]; omega⟩ -
            ((p1AVal f (aiota01 R * yR R)) (pSrcVec0 R i r) 3).1 ⟨r1Dim0_3 j + t.1, by dsimp [graphDim0]; omega⟩ = _
          rw [h1, h2]
        · -- `iotaRX_O` at `s = q`
          have hs : s = q := by have := h.down; omega
          subst hs; funext r t
          have hstep := p1VarD_coord_p0_deg0 R f ⟨.iotaRX, rfl⟩ rfl (hV0 .iotaRX) (by dsimp [P1Label.deg]; omega) r
            ⟨r1Dim0_3 j + t.1, by dsimp [graphDim0]; omega⟩
          change hom2FromP0Equiv R i 4 (-1) (q + 1)
            ((hom2SplitCod0Equiv R (graphDim0 i 0) (graphDim1 i 0) (r1Dim0_3 j) 4 (graphDim1 j 3) (-1 + (q + 1 - 1))
              ((p1VarToCoord R i j (q + 1) (p1VarD f)).2 ⟨.iotaRX, rfl⟩)).1) ⟨by omega⟩ r t =
            (((-1 : ℤˣ) • fo0D0 R i) (hom2FromP0Equiv R i 3 0 q a.1.1 ⟨by omega⟩,
              hom2FromP0Equiv R i 3 0 q a.1.2 ⟨by omega⟩)).2.1 r t
          rw [LinearMap.smul_apply, Units.smul_def, Units.val_neg, Units.val_one, neg_one_smul]
          change hom2FromP0Equiv R i 4 (-1) (q + 1) _ ⟨by omega⟩ r t =
            -(polyMulX R 3 (hom2FromP0Equiv R i 3 0 q a.1.2 ⟨by omega⟩ r) t)
          rw [hom2FromP0Equiv_split_O, hstep]; simp only [q, ↓reduceIte, neg_one_mul]; congr 1
          dsimp only [p1LabelBoundary]
          rw [p1AVal_sub_path, p1AVal_mul_zero_of_both R f (h0_ne0 (.kron 0 true) rfl (by decide)) h0_iota1,
            sub_zero, p1AVal_mul_path, h0_ne0 (.kron 1 true) rfl (by decide), zero_add, P1ZeroDiffRaw.action_pA,
            p1AVal_layerFToP1Var_of_layer0 R x ⟨.iota01, rfl⟩ rfl]
          have hcomp : x ⟨⟨.iota01, rfl⟩, rfl⟩ = (hom2SplitCod0Equiv R _ _ _ _ _ _).symm (a.1.2, 0) := rfl
          rw [hcomp, hom2SplitCod0Equiv_symm_fst_toLM,
            hom2FromP0Equiv_toLM R a.1.2 (by omega : q = pSrcQ i - 0) r, graphRaw_kron1_on_O]
          simp [finAddSplitEquiv]; rfl
        · -- `iotaRY_O` at `s = q`
          have hs : s = q := by have := h.down; omega
          subst hs; funext r t
          have hstep := p1VarD_coord_p0_deg0 R f ⟨.iotaRY, rfl⟩ rfl (hV0 .iotaRY) (by dsimp [P1Label.deg]; omega) r
            ⟨r1Dim0_3 j + t.1, by dsimp [graphDim0]; omega⟩
          change hom2FromP0Equiv R i 4 (-1) (q + 1)
            ((hom2SplitCod0Equiv R (graphDim0 i 0) (graphDim1 i 0) (r1Dim0_3 j) 4 (graphDim1 j 3) (-1 + (q + 1 - 1))
              ((p1VarToCoord R i j (q + 1) (p1VarD f)).2 ⟨.iotaRY, rfl⟩)).1) ⟨by omega⟩ r t =
            (((-1 : ℤˣ) • fo0D0 R i) (hom2FromP0Equiv R i 3 0 q a.1.1 ⟨by omega⟩,
              hom2FromP0Equiv R i 3 0 q a.1.2 ⟨by omega⟩)).2.2 r t
          rw [LinearMap.smul_apply, Units.smul_def, Units.val_neg, Units.val_one, neg_one_smul]
          change hom2FromP0Equiv R i 4 (-1) (q + 1) _ ⟨by omega⟩ r t =
            -(polyMulY R 3 (hom2FromP0Equiv R i 3 0 q a.1.1 ⟨by omega⟩ r) t)
          rw [hom2FromP0Equiv_split_O, hstep]; simp only [q, ↓reduceIte, neg_one_mul]; congr 1
          dsimp only [p1LabelBoundary]
          rw [p1AVal_sub_path, p1AVal_mul_zero_of_both R f (h0_ne0 (.kron 0 false) rfl (by decide)) h0_iota1,
            sub_zero, p1AVal_mul_path, h0_ne0 (.kron 1 false) rfl (by decide), zero_add, P1ZeroDiffRaw.action_pA,
            p1AVal_layerFToP1Var_of_layer0 R x ⟨.iota00, rfl⟩ rfl]
          have hcomp : x ⟨⟨.iota00, rfl⟩, rfl⟩ = (hom2SplitCod0Equiv R _ _ _ _ _ _).symm (a.1.1, 0) := rfl
          rw [hcomp, hom2SplitCod0Equiv_symm_fst_toLM,
            hom2FromP0Equiv_toLM R a.1.1 (by omega : q = pSrcQ i - 0) r, graphRaw_kron1_on_O]
          simp [finAddSplitEquiv]; rfl
        · -- `rel5S k` at `s = q + 1`
          have hs : s = q + 1 := by have := h.down; omega
          subst hs
          have hstep := hom2FromP0Equiv_p1VarD R f ⟨.rel5S k, rfl⟩ rfl rfl (hV0 (.rel5S k))
            (by dsimp [P1Label.deg]; omega) r 0
          change hom2FromP0Equiv R i 1 (-2) (q + 1 + 1) ((p1VarToCoord R i j (q + 1 + 1) (p1VarD f)).2 ⟨.rel5S k, rfl⟩)
            _ r 0 = _
          rw [hstep]
          have hne : ¬ (q + 1 = pSrcQ i) := by omega
          simp only [q, hne, ↓reduceIte, one_mul]
          -- Helper: `iota00/iota01 * cR * t = 0` (since `cR = 0` on `graphRaw R j`)
          have hcR0 : ∀ (l : P1Label) (hl0 : l.isPin = false) (m' : Fin 5) v,
              p1AVal f (pA R (withPin := false) l hl0 * acR R m' * at_ R) v = 0 := fun l hl0 m' ↦
            p1AVal_mul_zero_of_both R f
              (fun v ↦ by
                rw [p1AVal_mul_path, h0_ne0 (.cR m') rfl (by simp [labelLayer]), zero_add, P1ZeroDiffRaw.action_pA]
                have hz : (graphRaw R j).labelEnd (.cR m') = 0 :=
                  graphRaw_labelEnd_eq_zero R j (.cR m') (fun h ↦ by dsimp [P1Label.deg] at h; omega) (fun _ ↦ rfl)
                rw [hz]; rfl)
              (h0_ne0 .t rfl (by decide))
          have hspa0 : ∀ v, p1AVal f (spa0 R * ag R) v = 0 ∧ p1AVal f (spa1 R * ag R) v = 0 ∧
              p1AVal f (spa2 R * ag R) v = 0 := fun v ↦
            ⟨p1AVal_mul_zero_of_both R f
              (p1AVal_add_zero R f (p1AVal_mul_zero_of_both R f (h0_ne0 .h0 rfl (by decide)) (h0_ne0 (.abv 0 0) rfl (by decide)))
                (p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_ne0 (.kron 0 true) rfl (by decide))
                  (h0_ne0 .h1 rfl (by decide))) (h0_ne0 (.abvR 0 0) rfl (by decide))))
              (h0_ne0 .g rfl (by decide)) v,
             p1AVal_mul_zero_of_both R f
              (p1AVal_add_zero R f (p1AVal_neg_zero R f (p1AVal_mul_zero_of_both R f (h0_ne0 .h0 rfl (by decide)) (h0_ne0 (.abv 0 1) rfl (by decide))))
                (p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_ne0 (.kron 0 true) rfl (by decide))
                  (h0_ne0 .h1 rfl (by decide))) (h0_ne0 (.abvR 0 1) rfl (by decide))))
              (h0_ne0 .g rfl (by decide)) v,
             p1AVal_mul_zero_of_both R f
              (p1AVal_add_zero R f
                (p1AVal_add_zero R f (p1AVal_neg_zero R f (p1AVal_mul_zero_of_both R f (h0_ne0 .h0 rfl (by decide)) (h0_ne0 (.abv 0 2) rfl (by decide))))
                  (p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_ne0 (.kron 0 true) rfl (by decide))
                    (h0_ne0 .h1 rfl (by decide))) (h0_ne0 (.abvR 0 2) rfl (by decide))))
                (p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_ne0 (.kron 0 false) rfl (by decide))
                  (h0_ne0 .h1 rfl (by decide))) (h0_ne0 (.abvR 0 3) rfl (by decide))))
              (h0_ne0 .g rfl (by decide)) v⟩
          have hr5_0 : ∀ (isX : Bool) (c : Fin 4) v,
              p1AVal f (pA R (withPin := false) (.kron 0 isX) rfl * ar5 R c) v = 0 := fun isX c ↦
            p1AVal_mul_zero_of_both R f (h0_ne0 (.kron 0 isX) rfl (by simp [labelLayer])) (h0_rel5 c)
          have hctR : ∀ (w : Fin 3) (c : Fin 4),
              (p1AVal f (pA R (withPin := false) (match w with | 0 => .iotaR0 | 1 => .iotaRX | 2 => .iotaRY)
                  (by fin_cases w <;> rfl) * ac R c * at_ R) (pSrcVec0 R i r) 5).1 0 =
              hom2FromP0Equiv R i 4 (-1) (q + 1)
                (match w with | 0 => a.2.1.1 | 1 => a.2.1.2.1 | 2 => a.2.1.2.2) ⟨by omega⟩ r c := by
            intro w c
            fin_cases w
            · rw [p1AVal_mul_path, h0_ne0 .t rfl (by decide), zero_add, P1ZeroDiffRaw.action_pA,
                p1AVal_mul_path, h0_ne0 (.c c) rfl (by simp [labelLayer]), zero_add, P1ZeroDiffRaw.action_pA,
                p1AVal_layerFToP1Var_of_layer0 R x ⟨.iotaR0, rfl⟩ rfl]
              have hcomp : x ⟨⟨.iotaR0, rfl⟩, rfl⟩ = (hom2SplitCod0Equiv R _ _ _ _ _ _).symm (a.2.1.1, 0) := rfl
              rw [hcomp, hom2SplitCod0Equiv_symm_fst_toLM,
                hom2FromP0Equiv_toLM R a.2.1.1 (by omega : q + 1 = pSrcQ i - (-1)) r]
              exact graphRaw_c_t_on_O_end R j c _
            · rw [p1AVal_mul_path, h0_ne0 .t rfl (by decide), zero_add, P1ZeroDiffRaw.action_pA,
                p1AVal_mul_path, h0_ne0 (.c c) rfl (by simp [labelLayer]), zero_add, P1ZeroDiffRaw.action_pA,
                p1AVal_layerFToP1Var_of_layer0 R x ⟨.iotaRX, rfl⟩ rfl]
              have hcomp : x ⟨⟨.iotaRX, rfl⟩, rfl⟩ = (hom2SplitCod0Equiv R _ _ _ _ _ _).symm (a.2.1.2.1, 0) := rfl
              rw [hcomp, hom2SplitCod0Equiv_symm_fst_toLM,
                hom2FromP0Equiv_toLM R a.2.1.2.1 (by omega : q + 1 = pSrcQ i - (-1)) r]
              exact graphRaw_c_t_on_O_end R j c _
            · rw [p1AVal_mul_path, h0_ne0 .t rfl (by decide), zero_add, P1ZeroDiffRaw.action_pA,
                p1AVal_mul_path, h0_ne0 (.c c) rfl (by simp [labelLayer]), zero_add, P1ZeroDiffRaw.action_pA,
                p1AVal_layerFToP1Var_of_layer0 R x ⟨.iotaRY, rfl⟩ rfl]
              have hcomp : x ⟨⟨.iotaRY, rfl⟩, rfl⟩ = (hom2SplitCod0Equiv R _ _ _ _ _ _).symm (a.2.1.2.2, 0) := rfl
              rw [hcomp, hom2SplitCod0Equiv_symm_fst_toLM,
                hom2FromP0Equiv_toLM R a.2.1.2.2 (by omega : q + 1 = pSrcQ i - (-1)) r]
              exact graphRaw_c_t_on_O_end R j c _
          change (p1AVal f (p1LabelBoundary R (withPin := false) (.rel5S k)) (pSrcVec0 R i r) 5).1 0 =
            (((1 : ℤˣ) • fo0D1 R i)
              (hom2FromP0Equiv R i 4 (-1) (q + 1) a.2.1.1 ⟨by omega⟩,
               hom2FromP0Equiv R i 4 (-1) (q + 1) a.2.1.2.1 ⟨by omega⟩,
               hom2FromP0Equiv R i 4 (-1) (q + 1) a.2.1.2.2 ⟨by omega⟩)) k r
          rw [LinearMap.smul_apply, Units.smul_def, Units.val_one, one_smul]
          fin_cases k
          · dsimp only [p1LabelBoundary, fo0D1, mkLM', LinearMap.coe_mk, AddHom.coe_mk]
            rw [p1AVal_sub_path, hr5_0 false 0, zero_sub, p1AVal_add_path, p1AVal_neg_path,
              hcR0 .iota00 rfl 0, add_zero, neg_neg]
            exact hctR 2 0
          · dsimp only [p1LabelBoundary, fo0D1, mkLM', LinearMap.coe_mk, AddHom.coe_mk]
            rw [p1AVal_sub_path, hr5_0 false 1, zero_sub, p1AVal_sub_path, (hspa0 _).1, sub_zero,
              p1AVal_add_path, hcR0 .iota01 rfl 0, add_zero, p1AVal_add_path,
              p1AVal_sub_path, hcR0 .iota00 rfl 1, sub_zero, p1AVal_neg_path]
            change -(-(p1AVal f (aiotaRY R * ac R 1 * at_ R) (pSrcVec0 R i r) 5).1 0 +
              (p1AVal f (aiotaR0 R * ac R 0 * at_ R) (pSrcVec0 R i r) 5).1 0) = _
            rw [hctR 2 1, hctR 0 0]; abel
          · dsimp only [p1LabelBoundary, fo0D1, mkLM', LinearMap.coe_mk, AddHom.coe_mk]
            rw [p1AVal_sub_path, hr5_0 true 2, zero_sub, p1AVal_add_path, hcR0 .iota00 rfl 4, add_zero,
              p1AVal_sub_path, p1AVal_add_path, hcR0 .iota01 rfl 3, add_zero, p1AVal_neg_path]
            change -(-(p1AVal f (aiotaRX R * ac R 2 * at_ R) (pSrcVec0 R i r) 5).1 0 -
              (p1AVal f (aiotaR0 R * ac R 3 * at_ R) (pSrcVec0 R i r) 5).1 0) = _
            rw [hctR 1 2, hctR 0 3]; abel
          · dsimp only [p1LabelBoundary, fo0D1, mkLM', LinearMap.coe_mk, AddHom.coe_mk]
            rw [p1AVal_sub_path, hr5_0 true 3, zero_sub, p1AVal_sub_path, (hspa0 _).2.2, sub_zero,
              p1AVal_add_path, hcR0 .iota01 rfl 4, add_zero, p1AVal_neg_path, neg_neg]
            exact hctR 1 3
          · dsimp only [p1LabelBoundary, fo0D1, mkLM', LinearMap.coe_mk, AddHom.coe_mk]
            rw [p1AVal_sub_path, p1AVal_sub_zero R f (hr5_0 true 0) (hr5_0 false 2), zero_sub,
              p1AVal_add_path, hcR0 .iota00 rfl 2, add_zero, p1AVal_sub_path, p1AVal_add_path,
              hcR0 .iota01 rfl 1, add_zero, p1AVal_add_path, p1AVal_neg_path]
            change -((-(p1AVal f (aiotaRX R * ac R 0 * at_ R) (pSrcVec0 R i r) 5).1 0 +
              (p1AVal f (aiotaRY R * ac R 2 * at_ R) (pSrcVec0 R i r) 5).1 0) -
              (p1AVal f (aiotaR0 R * ac R 1 * at_ R) (pSrcVec0 R i r) 5).1 0) = _
            rw [hctR 1 0, hctR 2 2, hctR 0 1]; abel
          · dsimp only [p1LabelBoundary, fo0D1, mkLM', LinearMap.coe_mk, AddHom.coe_mk]
            rw [p1AVal_sub_path, p1AVal_sub_zero R f (hr5_0 true 1) (hr5_0 false 3), zero_sub,
              p1AVal_sub_path, (hspa0 _).2.1, sub_zero, p1AVal_add_path, hcR0 .iota00 rfl 3, add_zero,
              p1AVal_sub_path, p1AVal_add_path, hcR0 .iota01 rfl 2, add_zero, p1AVal_add_path, p1AVal_neg_path]
            change -((-(p1AVal f (aiotaRX R * ac R 1 * at_ R) (pSrcVec0 R i r) 5).1 0 +
              (p1AVal f (aiotaRY R * ac R 3 * at_ R) (pSrcVec0 R i r) 5).1 0) -
              (p1AVal f (aiotaR0 R * ac R 2 * at_ R) (pSrcVec0 R i r) 5).1 0) = _
            rw [hctR 1 1, hctR 2 3, hctR 0 2]; abel }
  have h10 : ∀ x, fo0D1 R i (fo0D0 R i x) = 0 := fun x ↦ by
    simpa using LinearMap.congr_fun (fo0D1_comp_fo0D0 R i) x
  let sSign := threeTermSignIso q (fo0D0 R i) (fo0D1 R i) h10 (-1) 1
  let sZero := threeTermZeroSDR q (fo0D0 R i) (fo0D1 R i) h10
    (fo0H1 R i) (fo0H2 R i)
    (fun ⟨u0, u1⟩ ↦ by
      refine Prod.ext (funext fun r ↦ funext fun k ↦ ?_) (funext fun r ↦ funext fun k ↦ ?_)
      · fin_cases k <;> simp [fo0H1, fo0D0, polyMulY, mkLM']
      · fin_cases k <;> simp [fo0H1, fo0D0, polyMulX, mkLM'])
    (fun ⟨r0, rX, rY⟩ ↦ by
      refine Prod.ext (funext fun r ↦ funext fun t ↦ ?_)
        (Prod.ext (funext fun r ↦ funext fun t ↦ ?_) (funext fun r ↦ funext fun t ↦ ?_))
      · fin_cases t <;> (simp [fo0H1, fo0H2, fo0D0, fo0D1, polyMulX, polyMulY, mkLM, mkLM']; try abel)
      · fin_cases t <;> (simp [fo0H1, fo0H2, fo0D0, fo0D1, polyMulX, polyMulY, mkLM, mkLM']; try abel)
      · fin_cases t <;> (simp [fo0H1, fo0H2, fo0D0, fo0D1, polyMulX, polyMulY, mkLM, mkLM']; try abel))
    (fun s ↦ by
      funext k r
      fin_cases k <;> (dsimp [fo0H2, fo0D1, mkLM']; try abel))
  exact ((SDR.ofIso hIso).trans (SDR.ofIso sSign)).trans sZero

/-- The entire `𝒪(2)` subcomplex `fOComplex R i j` is contractible (`SDR` onto `GradedComplex.zero R`). -/
def fOSDR (i j : ℕ) : SDR (fOComplex R i j) (GradedComplex.zero R) :=
  (SDR.ofIso (splitFO01Iso R i j)).trans
    (SDR.mergeZeroLeft (fo0SDR R i j) (fo1SDR R i j) (splitFO01Delta R i j) (splitFO01_hδ R i j))

end UniformSrcAndFO

/-! ## Section 4: `F^{(P)}` split into `FP_0` and `FP_1`, contractions `w1SDR`, `w0SDR`, `fPSDR`, `fSDR` -/

section ContractionFP

/-- Split `fPComplex R i j` into subcomplex `FP_0` (`tgt = 0`) and quotient `FP_1` (`tgt = 1`). -/
def splitFP01 (i j : ℕ) :
    SDR.SplitTwist (fPComplex R i j) (FP0X R i j) (FP1X R i j) :=
  SDR.splitTwist (fPComplex R i j) (FP0X R i j) (FP1X R i j)
    (fun _ ↦ LinearEquiv.refl R _)
    (fun s a ↦ by
      set x : LayerFX R i j s := (layerFSplitEquiv R i j s).symm (0, (a, 0))
      set f : P1Var0 R i j s := layerFToP1Var R i j s x
      have hV0 : ∀ (l : P1Label) (v : (graphRaw R i).Carrier),
          (graphRaw R j).labelEnd l (p1VVal f v) = p1VVal f ((graphRaw R i).labelEnd l v) :=
        fun _ _ ↦ by rw [p1VVal_layerFToP1Var]; simp
      have h0_ne0 : ∀ (l : P1Label) (hl0 : l.isPin = false) (hl : labelLayer l ≠ 0) v,
          p1AVal f (pA R (withPin := false) l hl0) v = 0 := fun l hl0 hl ↦
        p1AVal_layerFToP1Var_of_ne0 R x ⟨l, hl0⟩ hl
      have h0_iota1 : ∀ v, p1AVal f (aiota1 R) v = 0 := fun v ↦ by
        rw [p1AVal_layerFToP1Var_of_layer0 R x ⟨.iota1, rfl⟩ rfl v]
        have hx0 : x ⟨⟨.iota1, rfl⟩, rfl⟩ = 0 := by
          change (hom2SplitCod0Equiv R _ _ _ _ _ _).symm (0, 0) = 0; exact map_zero _
        rw [hx0, Hom2.toLM_zero, LinearMap.zero_apply, map_zero]
      have hzero_arrow : ∀ (l : P1Label0)
          (hbd : ∀ v, p1AVal f (p1LabelBoundary R (withPin := false) l.1) v = 0),
          (p1VarToCoord R i j (s + 1) (p1VarD f)).2 l = 0 := fun l hbd ↦ by
        have hd0 := p1AVal_d_eq_zero_of_v_and_bdry R f l (hV0 l.1) hbd
        change Hom2.ofLM _ ((evalV R (graphRaw R j) l.1.src).comp
          ((p1AVal (p1VarD f) (pA R (withPin := false) l.1 l.2)).comp
            (singleV R (graphRaw R i) l.1.tgt))) = 0
        rw [hd0, LinearMap.zero_comp, LinearMap.comp_zero, Hom2.ofLM_zero]
      have hpa : ∀ v, p1AVal f (pa0 R) v = 0 ∧ p1AVal f (pa1 R) v = 0 := fun v ↦
        ⟨p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_ne0 .h1 rfl (by decide))
          (h0_ne0 (.kron 1 true) rfl (by simp [labelLayer]))) (h0_ne0 (.abv 0 0) rfl (by decide)) v,
         p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_ne0 .h1 rfl (by decide))
          (h0_ne0 (.kron 1 true) rfl (by simp [labelLayer]))) (h0_ne0 (.abv 0 1) rfl (by decide)) v⟩
      have hpb : ∀ v, p1AVal f (pb0 R) v = 0 ∧ p1AVal f (pb1 R) v = 0 := fun v ↦
        ⟨p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_ne0 .h1 rfl (by decide))
          (h0_ne0 (.kron 1 true) rfl (by simp [labelLayer]))) (h0_ne0 (.abv 1 0) rfl (by decide)) v,
         p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_ne0 .h1 rfl (by decide))
          (h0_ne0 (.kron 1 true) rfl (by simp [labelLayer]))) (h0_ne0 (.abv 1 1) rfl (by decide)) v⟩
      refine Prod.ext
        (by
          change (hom2SplitCod0Equiv R _ _ _ _ _ _ ((p1VarToCoord R i j (s + 1) (p1VarD f)).2 ⟨.iota1, rfl⟩)).2 = 0
          rw [hzero_arrow ⟨.iota1, rfl⟩ (fun v ↦ p1AVal_zero_path R f v), map_zero]; rfl)
        (Prod.ext
          (funext fun k ↦ hzero_arrow ⟨.rel6 k, rfl⟩ (by
            have h1 : ∀ c : Fin 3, ∀ v, p1AVal f (aiota1 R * (aa R c - av R c) * at_ R) v = 0 := fun c ↦
              p1AVal_mul_zero_of_both R f
                (p1AVal_mul_zero_of_both R f h0_iota1
                  (p1AVal_sub_zero R f (h0_ne0 (.abv 0 c) rfl (labelLayer_abv_ne_zero 0 c)) (h0_ne0 (.abv 2 c) rfl (labelLayer_abv_ne_zero 2 c))))
                (h0_ne0 .t rfl (by decide))
            fin_cases k
            · exact p1AVal_sub_zero R f (h1 0)
                (p1AVal_mul_zero_of_both R f (fun v ↦ (hpa v).1) (h0_ne0 .g rfl (by decide)))
            · exact p1AVal_add_zero R f (h1 1)
                (p1AVal_mul_zero_of_both R f (h0_ne0 (.mn 0) rfl (by decide)) (h0_ne0 .g rfl (by decide)))
            · exact p1AVal_sub_zero R f (h1 2)
                (p1AVal_mul_zero_of_both R f (fun v ↦ (hpa v).2) (h0_ne0 .g rfl (by decide)))))
          (hzero_arrow ⟨.rel7_1, rfl⟩ (by
            have hdot : ∀ v, p1AVal f (aiota1 R * dot3 R (ab R) (at_ R) (aq0 R)) v = 0 := by
              dsimp only [dot3]
              rw [mul_add, mul_add]
              refine p1AVal_add_zero R f (p1AVal_add_zero R f ?_ ?_) ?_
              all_goals
                rw [← mul_assoc, ← mul_assoc]
                exact p1AVal_mul_zero_of_both R f
                  (p1AVal_mul_zero_of_both R f
                    (p1AVal_mul_zero_of_both R f h0_iota1 (h0_ne0 (.abv 1 _) rfl (by decide)))
                    (h0_ne0 .t rfl (by decide)))
                  (h0_ne0 (.q 0 _) rfl (by decide))
            exact p1AVal_add_zero R f hdot
              (p1AVal_add_zero R f
                (p1AVal_sub_zero R f
                  (p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (fun v ↦ (hpb v).1) (h0_ne0 .g rfl (by decide)))
                    (h0_ne0 (.q 1 0) rfl (by decide)))
                  (p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_ne0 (.mn 1) rfl (by decide)) (h0_ne0 .g rfl (by decide)))
                    (h0_ne0 (.q 1 1) rfl (by decide))))
                (p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (fun v ↦ (hpb v).2) (h0_ne0 .g rfl (by decide)))
                  (h0_ne0 (.q 1 2) rfl (by decide))))))))

/-- Subcomplex `FP_0` of `fPComplex`. -/
def fp0Complex (i j : ℕ) : GradedComplex R :=
  ⟨FP0X R i j, (splitFP01 R i j).dA, (splitFP01 R i j).hdA⟩

/-- Quotient complex `FP_1` of `fPComplex`. -/
def fp1Complex (i j : ℕ) : GradedComplex R :=
  ⟨FP1X R i j, (splitFP01 R i j).dB, (splitFP01 R i j).hdB⟩

abbrev splitFP01Delta (i j : ℕ) (s : ℤ) :
    (fp1Complex R i j).X s →ₗ[R] (fp0Complex R i j).X (s + 1) :=
  (splitFP01 R i j).δ s

lemma splitFP01_hδ (i j : ℕ) (s : ℤ) (b : (fp1Complex R i j).X s) :
    (fp0Complex R i j).d (s + 1) (splitFP01Delta R i j s b) +
      splitFP01Delta R i j (s + 1) ((fp1Complex R i j).d s b) = 0 :=
  (splitFP01 R i j).hδ s b

def splitFP01Iso (i j : ℕ) :
    GradedIso (fPComplex R i j)
      ((fp0Complex R i j).twist (fp1Complex R i j) (splitFP01Delta R i j) (splitFP01_hδ R i j)) :=
  (splitFP01 R i j).iso

/-- Action of `(aa k - av k) * t` on the `P_j(1)` summand of vertex `3` for `j ≤ 2`. -/
private lemma graphRaw_a_t_on_P_le2 (j : ℕ) (hj : j ≤ 2) (k : Fin 3) (v : Fin (r1Dim0_3 j) → R) :
    (((graphRaw R j).labelEnd .t ((graphRaw R j).labelEnd (.abv 0 k)
      (singleV R (graphRaw R j) 3 ((finAddSplitEquiv R (r1Dim0_3 j) 4).symm (v, 0), 0)))) 5).1 0 =
    if h : k.1 < r1Dim0_3 j then v ⟨k.1, h⟩ else 0 := by
  have ht : ∀ w : Fin 1 → R,
      (((graphRaw R j).labelEnd .t (singleV R (graphRaw R j) 4 (w, 0))) 5).1 0 = w 0 := by
    intro w; rw [(graphRaw R j).labelEnd_apply_self]
    change (if h : (0 : ℤ) = 0 then (graphAct00 R j .t rfl w, _) else _).1 0 = w 0
    simp [graphAct00]
  have ha : (graphRaw R j).labelEnd (.abv 0 k)
      (singleV R (graphRaw R j) 3 ((finAddSplitEquiv R (r1Dim0_3 j) 4).symm (v, 0), 0)) =
      singleV R (graphRaw R j) 4 (fun _ ↦ if h : k.1 < r1Dim0_3 j then v ⟨k.1, h⟩ else 0, 0) := by
    funext w; by_cases hw : w = 4
    · subst hw; rw [(graphRaw R j).labelEnd_apply_self, singleV_apply_self, singleV_apply_self]
      change (if h : (0 : ℤ) = 0 then (graphAct00 R j (.abv 0 k) rfl _, _) else _) = _
      simp only [↓reduceDIte]
      refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0)
      fin_cases r
      match j, hj with
      | 0, _ => simp [graphAct00, r1Dim0_3, finAddSplitEquiv, mkLM, mkLM', k.2]
      | 1, _ =>
        dsimp only [graphAct00, r1Dim0_3, mkLM, mkLM', LinearMap.coe_mk, AddHom.coe_mk]
        by_cases hk : k.1 < 2
        · have hle : k.1 ≤ 1 := by omega
          simp [hk, hle, finAddSplitEquiv]
        · simp [hk]
      | 2, _ =>
        dsimp only [graphAct00, r1Dim0_3, mkLM, mkLM', LinearMap.coe_mk, AddHom.coe_mk]
        by_cases hk : k.1 = 0
        · simp [hk, finAddSplitEquiv]
        · have hk' : ¬ k.1 < 1 := by omega
          simp [hk, hk']
    · rw [(graphRaw R j).labelEnd_apply_ne hw, singleV_apply_ne R (graphRaw R j) hw]
  rw [ha, ht]

/-- Action of `dot3 b t q0` on the `P_j(1)` summand of vertex `3` for `j ≤ 2`. -/
private lemma graphRaw_dot3_on_P_le2 (j : ℕ) (hj : j ≤ 2) (v : Fin (r1Dim0_3 j) → R) (t : Fin (j + 3)) :
    ((((graphRaw R j).action false (dot3 R (ab R) (at_ R) (aq0 R))).unop
      (singleV R (graphRaw R j) 3 ((finAddSplitEquiv R (r1Dim0_3 j) 4).symm (v, 0), 0))) 6).1 t =
    if h : 2 * j ≤ t.1 then -(v ⟨t.1 - 2 * j, by match j, hj with | 0, _ | 1, _ | 2, _ => simp [r1Dim0_3]; try omega⟩) else 0 := by
  have hterm : ∀ k : Fin 3,
      ((((graphRaw R j).action false (ab R k * at_ R * aq0 R k)).unop
        (singleV R (graphRaw R j) 3 ((finAddSplitEquiv R (r1Dim0_3 j) 4).symm (v, 0), 0))) 6).1 t =
      if t.1 = j + k.1 then
        -(match j, hj with
          | 0, _ => v ⟨k.1, k.2⟩
          | 1, _ => if h : 1 ≤ k.1 then v ⟨k.1 - 1, by simp [r1Dim0_3]; omega⟩ else 0
          | 2, _ => if k.1 = 2 then v ⟨0, by simp [r1Dim0_3]⟩ else 0)
      else 0 := by
    intro k
    rw [map_mul, map_mul, MulOpposite.unop_mul, MulOpposite.unop_mul,
      mul_apply_eq_comp, mul_apply_eq_comp,
      P1ZeroDiffRaw.action_pA, P1ZeroDiffRaw.action_pA, P1ZeroDiffRaw.action_pA]
    have ht' : ∀ c : R, (graphRaw R j).labelEnd .t (singleV R (graphRaw R j) 4 (fun _ ↦ c, 0)) =
        singleV R (graphRaw R j) 5 (fun _ ↦ c, 0) := by
      intro c; funext w; by_cases hw : w = 5
      · subst hw; rw [(graphRaw R j).labelEnd_apply_self, singleV_apply_self, singleV_apply_self]
        change (if h : (0 : ℤ) = 0 then (graphAct00 R j .t rfl _, _) else _) = _
        simp [graphAct00]
      · rw [(graphRaw R j).labelEnd_apply_ne hw, singleV_apply_ne R (graphRaw R j) hw]
    have hq' : ∀ c : R, (((graphRaw R j).labelEnd (.q 0 k) (singleV R (graphRaw R j) 5 (fun _ ↦ c, 0))) 6).1 t =
        if t.1 = j + k.1 then -c else 0 := by
      intro c; rw [(graphRaw R j).labelEnd_apply_self, singleV_apply_self]
      change (if h : (0 : ℤ) = 0 then (graphAct00 R j (.q 0 k) rfl _, _) else _).1 t = _
      simp [graphAct00, mkLM]
    match j, hj, v, t, ht', hq' with
    | 0, _, v, t, ht', hq' =>
      have hb : (graphRaw R 0).labelEnd (.abv 1 k)
          (singleV R (graphRaw R 0) 3 ((finAddSplitEquiv R (r1Dim0_3 0) 4).symm (v, 0), 0)) =
          singleV R (graphRaw R 0) 4 (fun _ ↦ v ⟨k.1, k.2⟩, 0) := by
        funext w; by_cases hw : w = 4
        · subst hw; rw [(graphRaw R 0).labelEnd_apply_self, singleV_apply_self, singleV_apply_self]
          change (if h : (0 : ℤ) = 0 then (graphAct00 R 0 (.abv 1 k) rfl _, _) else _) = _
          simp only [↓reduceDIte]
          refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0)
          fin_cases r; simp [graphAct00, r1Dim0_3, finAddSplitEquiv, mkLM, k.2]
        · rw [(graphRaw R 0).labelEnd_apply_ne hw, singleV_apply_ne R (graphRaw R 0) hw]
      rw [hb, ht', hq']
    | 1, _, v, t, ht', hq' =>
      have hb : (graphRaw R 1).labelEnd (.abv 1 k)
          (singleV R (graphRaw R 1) 3 ((finAddSplitEquiv R (r1Dim0_3 1) 4).symm (v, 0), 0)) =
          singleV R (graphRaw R 1) 4 (fun _ ↦ if h : 1 ≤ k.1 then v ⟨k.1 - 1, by simp [r1Dim0_3]; omega⟩ else 0, 0) := by
        funext w; by_cases hw : w = 4
        · subst hw; rw [(graphRaw R 1).labelEnd_apply_self, singleV_apply_self, singleV_apply_self]
          change (if h : (0 : ℤ) = 0 then (graphAct00 R 1 (.abv 1 k) rfl _, _) else _) = _
          simp only [↓reduceDIte]
          refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0)
          fin_cases r
          dsimp only [graphAct00, r1Dim0_3, mkLM, LinearMap.coe_mk, AddHom.coe_mk]
          by_cases hk : 1 ≤ k.1
          · have hk2 : k.1 ≤ 2 := by omega
            simp [hk, hk2, finAddSplitEquiv]
          · simp [hk]
        · rw [(graphRaw R 1).labelEnd_apply_ne hw, singleV_apply_ne R (graphRaw R 1) hw]
      rw [hb, ht', hq']
    | 2, _, v, t, ht', hq' =>
      have hb : (graphRaw R 2).labelEnd (.abv 1 k)
          (singleV R (graphRaw R 2) 3 ((finAddSplitEquiv R (r1Dim0_3 2) 4).symm (v, 0), 0)) =
          singleV R (graphRaw R 2) 4 (fun _ ↦ if k.1 = 2 then v ⟨0, by simp [r1Dim0_3]⟩ else 0, 0) := by
        funext w; by_cases hw : w = 4
        · subst hw; rw [(graphRaw R 2).labelEnd_apply_self, singleV_apply_self, singleV_apply_self]
          change (if h : (0 : ℤ) = 0 then (graphAct00 R 2 (.abv 1 k) rfl _, _) else _) = _
          simp only [↓reduceDIte]
          refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0)
          fin_cases r
          dsimp only [graphAct00, r1Dim0_3, mkLM, LinearMap.coe_mk, AddHom.coe_mk]
          by_cases hk : k.1 = 2 <;> simp [hk, finAddSplitEquiv]
        · rw [(graphRaw R 2).labelEnd_apply_ne hw, singleV_apply_ne R (graphRaw R 2) hw]
      rw [hb, ht', hq']
  dsimp only [dot3]
  rw [map_add, map_add, MulOpposite.unop_add, MulOpposite.unop_add,
    LinearMap.add_apply, LinearMap.add_apply, Pi.add_apply, Pi.add_apply,
    Prod.fst_add, Prod.fst_add, Pi.add_apply, Pi.add_apply,
    hterm 0, hterm 1, hterm 2]
  match j, hj with
  | 0, _ => fin_cases t <;> simp
  | 1, _ => fin_cases t <;> simp
  | 2, _ => fin_cases t <;> simp

/-- Contraction of `FP_1` for `j ≤ 2` onto `singleComplex (pSrcQ i + 1) (Fin (2 * j + 3) → Fin (pSrcDim1 i) → R)`. -/
def w1SDR_le2 (i j : ℕ) (hj : j ≤ 2) :
    SDR (fp1Complex R i j) (SDR.singleComplex (R := R) (pSrcQ i + 1) (Fin (2 * j + 3) → Fin (pSrcDim1 i) → R)) := by
  let q := pSrcQ i
  have hr1 : r1Dim0_3 j = 3 - j := by match j, hj with | 0, _ | 1, _ | 2, _ => rfl
  have hg1 : graphDim1 j 3 = 0 := by match j, hj with | 0, _ | 1, _ | 2, _ => rfl
  let A := Fin (r1Dim0_3 j) → Fin (pSrcDim1 i) → R
  let B := (Fin 3 → Fin (pSrcDim1 i) → R) × (Fin (j + 3) → Fin (pSrcDim1 i) → R)
  let H := Fin (2 * j + 3) → Fin (pSrcDim1 i) → R
  let d0 : (Fin (r1Dim0_3 j) → Fin (pSrcDim1 i) → R) →ₗ[R]
      ((Fin 3 → Fin (pSrcDim1 i) → R) × (Fin (j + 3) → Fin (pSrcDim1 i) → R)) := mkLM' R
    (fun v ↦
      (fun k r ↦ if h : k.1 < r1Dim0_3 j then -(v ⟨k.1, h⟩ r) else 0,
       fun t r ↦ if h : 2 * j ≤ t.1 then v ⟨t.1 - 2 * j, by omega⟩ r else 0))
    (fun _ _ ↦ Prod.ext (funext fun k ↦ funext fun r ↦ by simp only [Prod.fst_add, Pi.add_apply]; split_ifs <;> abel)
      (funext fun t ↦ funext fun r ↦ by simp only [Prod.snd_add, Pi.add_apply]; split_ifs <;> simp))
    (fun c _ ↦ Prod.ext (funext fun k ↦ funext fun r ↦ by simp only [Prod.smul_fst, Pi.smul_apply]; split_ifs <;> simp)
      (funext fun t ↦ funext fun r ↦ by simp only [Prod.smul_snd, Pi.smul_apply]; split_ifs <;> simp))
  let pi : ((Fin 3 → Fin (pSrcDim1 i) → R) × (Fin (j + 3) → Fin (pSrcDim1 i) → R)) →ₗ[R]
      (Fin (2 * j + 3) → Fin (pSrcDim1 i) → R) := mkLM' R
    (fun x d r ↦
      (if h : d.1 < j + 3 then x.2 ⟨d.1, h⟩ r else 0) +
      (if h : 2 * j ≤ d.1 then x.1 ⟨d.1 - 2 * j, by omega⟩ r else 0))
    (fun _ _ ↦ funext fun d ↦ funext fun r ↦ by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; split_ifs <;> abel)
    (fun c _ ↦ funext fun d ↦ funext fun r ↦ by simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring)
  let sec : (Fin (2 * j + 3) → Fin (pSrcDim1 i) → R) →ₗ[R]
      ((Fin 3 → Fin (pSrcDim1 i) → R) × (Fin (j + 3) → Fin (pSrcDim1 i) → R)) := mkLM' R
    (fun p ↦
      (fun k r ↦ if h : r1Dim0_3 j ≤ k.1 then p ⟨2 * j + k.1, by omega⟩ r else 0,
       fun t r ↦ p ⟨t.1, by omega⟩ r))
    (fun _ _ ↦ Prod.ext (funext fun k ↦ funext fun r ↦ by simp only [Prod.fst_add, Pi.add_apply]; split_ifs <;> simp) rfl)
    (fun c _ ↦ Prod.ext (funext fun k ↦ funext fun r ↦ by simp only [Prod.smul_fst, Pi.smul_apply]; split_ifs <;> simp) rfl)
  let ret : ((Fin 3 → Fin (pSrcDim1 i) → R) × (Fin (j + 3) → Fin (pSrcDim1 i) → R)) →ₗ[R]
      (Fin (r1Dim0_3 j) → Fin (pSrcDim1 i) → R) := mkLM' R
    (fun x k r ↦ -(x.1 ⟨k.1, by omega⟩ r))
    (fun _ _ ↦ funext fun k ↦ funext fun r ↦ by simp only [Prod.fst_add, Pi.add_apply]; abel)
    (fun c _ ↦ funext fun k ↦ funext fun r ↦ by simp only [Prod.smul_fst, Pi.smul_apply]; simp)
  have hpi_d0 : ∀ v, pi (d0 v) = 0 := fun v ↦ by
    funext d r
    dsimp only [pi, d0, mkLM, mkLM', LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
    by_cases h1 : d.1 < j + 3 <;> by_cases h2 : 2 * j ≤ d.1
    · have h3 : d.1 - 2 * j < r1Dim0_3 j := by omega
      simp [h1, h2, h3]
    · simp [h1, h2]
    · have h3 : ¬ (d.1 - 2 * j < r1Dim0_3 j) := by omega
      simp [h1, h2, h3]
    · simp [h1, h2]
  have hpi_sec : ∀ p, pi (sec p) = p := fun p ↦ by
    funext d r
    dsimp only [pi, sec, mkLM, mkLM', LinearMap.coe_mk, AddHom.coe_mk]
    by_cases h1 : d.1 < j + 3
    · by_cases h2 : 2 * j ≤ d.1
      · have h3 : ¬ (r1Dim0_3 j ≤ d.1 - 2 * j) := by omega
        simp [h1, h2, h3]
      · simp [h1, h2]
    · have h2 : 2 * j ≤ d.1 := by omega
      have h3 : r1Dim0_3 j ≤ d.1 - 2 * j := by omega
      have h4 : 2 * j + (d.1 - 2 * j) = d.1 := by omega
      simp [h1, h2, h3, h4]
  have hret_d0 : ∀ v, ret (d0 v) = v := fun v ↦ by
    funext k r
    dsimp only [ret, d0, mkLM, mkLM', LinearMap.coe_mk, AddHom.coe_mk]
    simp [k.2]
  have hdecomp : ∀ x, sec (pi x) + d0 (ret x) = x := fun ⟨r6, r7⟩ ↦ by
    refine Prod.ext (funext fun k ↦ funext fun r ↦ ?_) (funext fun t ↦ funext fun r ↦ ?_)
    · simp only [Prod.fst_add, Pi.add_apply]
      dsimp only [d0, ret, sec, pi, mkLM, mkLM', LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hk : k.1 < r1Dim0_3 j
      · have hk' : ¬ (r1Dim0_3 j ≤ k.1) := by omega
        simp [hk, hk']
      · have hk' : r1Dim0_3 j ≤ k.1 := by omega
        have hlt : ¬ (2 * j + k.1 < j + 3) := by omega
        have hge : 2 * j ≤ 2 * j + k.1 := by omega
        have hsub : 2 * j + k.1 - 2 * j = k.1 := by omega
        simp [hk, hk', hlt, hge, hsub]
    · simp only [Prod.snd_add, Pi.add_apply]
      dsimp only [d0, ret, sec, pi, mkLM, mkLM', LinearMap.coe_mk, AddHom.coe_mk]
      have htlt : t.1 < j + 3 := t.2
      by_cases ht : 2 * j ≤ t.1
      · simp [ht, htlt]
      · simp [ht, htlt]
  let eDeg : ∀ s, FP1X R i j s ≃ₗ[R] (SDR.twoTermComplex (R := R) q d0).X s := fun s ↦
    { toFun := fun ⟨i1, r6, r7⟩ ↦
        (fun h ↦ fun k r ↦
            hom2FromP1Equiv R i (r1Dim0_3 j) 0 s (hom2CastB1 R hg1 i1) ⟨by have := h.down; omega⟩ r k,
         fun h ↦
            (fun k r ↦ hom2FromP1Equiv R i 1 (-1) s (r6 k) ⟨by have := h.down; omega⟩ r 0,
             fun t r ↦ hom2FromP1Equiv R i (j + 3) (-1) s r7 ⟨by have := h.down; omega⟩ r t))
      invFun := fun ⟨u, v⟩ ↦
        ((hom2CastB1 R hg1).symm ((hom2FromP1Equiv R i (r1Dim0_3 j) 0 s).symm (fun h r k ↦ u ⟨by have := h.down; omega⟩ k r)),
         fun k ↦ (hom2FromP1Equiv R i 1 (-1) s).symm (fun h r _ ↦ (v ⟨by have := h.down; omega⟩).1 k r),
         (hom2FromP1Equiv R i (j + 3) (-1) s).symm (fun h r t ↦ (v ⟨by have := h.down; omega⟩).2 t r))
      left_inv := fun ⟨i1, r6, r7⟩ ↦ by
        refine Prod.ext ?_ (Prod.ext (funext fun k ↦ ?_) ?_)
        · apply (hom2CastB1 R hg1).injective
          rw [(hom2CastB1 R hg1).apply_symm_apply]
          apply (hom2FromP1Equiv R i (r1Dim0_3 j) 0 s).injective
          rw [(hom2FromP1Equiv R i (r1Dim0_3 j) 0 s).apply_symm_apply]
        · apply (hom2FromP1Equiv R i 1 (-1) s).injective
          rw [(hom2FromP1Equiv R i 1 (-1) s).apply_symm_apply]
          funext h r t; fin_cases t; rfl
        · apply (hom2FromP1Equiv R i (j + 3) (-1) s).injective
          rw [(hom2FromP1Equiv R i (j + 3) (-1) s).apply_symm_apply]
      right_inv := fun ⟨u, v⟩ ↦ by
        refine Prod.ext (funext fun h ↦ funext fun k ↦ funext fun r ↦ ?_) (funext fun h ↦ Prod.ext (funext fun k ↦ funext fun r ↦ ?_) (funext fun t ↦ funext fun r ↦ ?_))
        · dsimp only; rw [(hom2CastB1 R hg1).apply_symm_apply, (hom2FromP1Equiv R i (r1Dim0_3 j) 0 s).apply_symm_apply]
        · dsimp only; rw [(hom2FromP1Equiv R i 1 (-1) s).apply_symm_apply]
        · dsimp only; rw [(hom2FromP1Equiv R i (j + 3) (-1) s).apply_symm_apply]
      map_add' := fun _ _ ↦
        Prod.ext (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ by simp only [Prod.fst_add, Pi.add_apply, map_add]; rfl)
          (funext fun _ ↦ Prod.ext
            (funext fun _ ↦ funext fun _ ↦ by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add]; rfl)
            (funext fun _ ↦ funext fun _ ↦ by simp only [Prod.snd_add, Pi.add_apply, map_add]; rfl))
      map_smul' := fun _ _ ↦
        Prod.ext (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ by simp only [Prod.smul_fst, Pi.smul_apply, map_smul]; rfl)
          (funext fun _ ↦ Prod.ext
            (funext fun _ ↦ funext fun _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul]; rfl)
            (funext fun _ ↦ funext fun _ ↦ by simp only [Prod.smul_snd, Pi.smul_apply, map_smul]; rfl)) }
  have hIso : GradedIso (fp1Complex R i j) (SDR.twoTermComplex (R := R) q d0) :=
    { e := eDeg
      comm := fun s (b : FP1X R i j s) ↦ by
        symm
        set x : LayerFX R i j s := (layerFSplitEquiv R i j s).symm (0, (0, b))
        set f : P1Var0 R i j s := layerFToP1Var R i j s x
        have hV0 : ∀ (l : P1Label) (v : (graphRaw R i).Carrier),
            (graphRaw R j).labelEnd l (p1VVal f v) = p1VVal f ((graphRaw R i).labelEnd l v) :=
          fun _ _ ↦ by rw [p1VVal_layerFToP1Var]; simp
        have h0_ne0 : ∀ (l : P1Label) (hl0 : l.isPin = false) (hl : labelLayer l ≠ 0) v,
            p1AVal f (pA R (withPin := false) l hl0) v = 0 := fun l hl0 hl ↦
          p1AVal_layerFToP1Var_of_ne0 R x ⟨l, hl0⟩ hl
        refine Prod.ext (funext fun h ↦ funext fun k ↦ funext fun r ↦ ?_)
          (funext fun h ↦ Prod.ext (funext fun k ↦ funext fun r ↦ ?_) (funext fun t ↦ funext fun r ↦ ?_))
        · have hd0 := p1AVal_d_eq_zero_of_v_and_bdry R f ⟨.iota1, rfl⟩ (hV0 .iota1) (fun v ↦ p1AVal_zero_path R f v)
          have hcoord0 : (p1VarToCoord R i j (s + 1) (p1VarD f)).2 ⟨.iota1, rfl⟩ = 0 := by
            change Hom2.ofLM _ ((evalV R (graphRaw R j) 3).comp
              ((p1AVal (p1VarD f) (aiota1 R)).comp (singleV R (graphRaw R i) 1))) = 0
            rw [hd0, LinearMap.zero_comp, LinearMap.comp_zero, Hom2.ofLM_zero]
          change hom2FromP1Equiv R i (r1Dim0_3 j) 0 (s + 1)
            (hom2CastB1 R hg1 ((hom2SplitCod0Equiv R _ _ _ _ _ _ ((p1VarToCoord R i j (s + 1) (p1VarD f)).2 ⟨.iota1, rfl⟩)).2)) _ r k = 0
          rw [hcoord0, map_zero, Prod.snd_zero, map_zero, map_zero]; rfl
        · -- `rel6 k` at `s = q`
          have hs : s = q := by have := h.down; omega
          subst hs
          have hstep := p1VarD_coord_p1_deg0 R f ⟨.rel6 k, rfl⟩ rfl rfl (hV0 (.rel6 k))
            (by dsimp [P1Label.deg]; omega) r 0
          change hom2FromP1Equiv R i 1 (-1) (q + 1) ((p1VarToCoord R i j (q + 1) (p1VarD f)).2 ⟨.rel6 k, rfl⟩) _ r 0 = _
          rw [hstep]; simp only [q, ↓reduceIte, neg_one_mul]
          have hpa : ∀ v, p1AVal f (pa0 R) v = 0 ∧ p1AVal f (pa1 R) v = 0 := fun v ↦
            ⟨p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_ne0 .h1 rfl (by decide))
              (h0_ne0 (.kron 1 true) rfl (by simp [labelLayer]))) (h0_ne0 (.abv 0 0) rfl (by decide)) v,
             p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_ne0 .h1 rfl (by decide))
              (h0_ne0 (.kron 1 true) rfl (by simp [labelLayer]))) (h0_ne0 (.abv 0 1) rfl (by decide)) v⟩
          have hat : (p1AVal f (aiota1 R * (aa R k - av R k) * at_ R) (pSrcVec1 R i r) 5).1 0 =
              if hk : k.1 < r1Dim0_3 j then
                hom2FromP1Equiv R i (r1Dim0_3 j) 0 q (hom2CastB1 R hg1 b.1) ⟨by omega⟩ r ⟨k.1, hk⟩
              else 0 := by
            rw [p1AVal_mul_path, h0_ne0 .t rfl (by decide), zero_add, P1ZeroDiffRaw.action_pA,
              mul_sub, p1AVal_sub_path,
              p1AVal_mul_path, h0_ne0 (.abv 0 k) rfl (by simp [labelLayer]), zero_add, P1ZeroDiffRaw.action_pA,
              p1AVal_mul_path, h0_ne0 (.abv 2 k) rfl (by simp [labelLayer]), zero_add, P1ZeroDiffRaw.action_pA,
              graphRaw_act_zero_of_zeroLabel R j (.abv 2 k) (by fin_cases k <;> decide),
              LinearMap.zero_apply, sub_zero,
              p1AVal_layerFToP1Var_of_layer0 R x ⟨.iota1, rfl⟩ rfl]
            have hi1 : x ⟨⟨.iota1, rfl⟩, rfl⟩ = (hom2SplitCod0Equiv R _ _ _ _ _ _).symm (0, b.1) := rfl
            rw [hi1, hom2SplitCod0Equiv_symm_snd_toLM_of_b1_zero R hg1 b.1,
              hom2FromP1Equiv_toLM R (hom2CastB1 R hg1 b.1) (by omega : q = pSrcQ i - 0) r]
            exact graphRaw_a_t_on_P_le2 R j hj k _
          have hval : (p1AVal f (p1LabelBoundary R (withPin := false) (.rel6 k)) (pSrcVec1 R i r) 5).1 0 =
              if hk : k.1 < r1Dim0_3 j then
                hom2FromP1Equiv R i (r1Dim0_3 j) 0 q (hom2CastB1 R hg1 b.1) ⟨by omega⟩ r ⟨k.1, hk⟩
              else 0 := by
            fin_cases k
            · dsimp only [p1LabelBoundary]
              rw [p1AVal_sub_path, p1AVal_mul_zero_of_both R f (fun v ↦ (hpa v).1) (h0_ne0 .g rfl (by decide)), sub_zero]
              exact hat
            · dsimp only [p1LabelBoundary]
              rw [p1AVal_add_path, p1AVal_mul_zero_of_both R f (h0_ne0 (.mn 0) rfl (by decide)) (h0_ne0 .g rfl (by decide)), add_zero]
              exact hat
            · dsimp only [p1LabelBoundary]
              rw [p1AVal_sub_path, p1AVal_mul_zero_of_both R f (fun v ↦ (hpa v).2) (h0_ne0 .g rfl (by decide)), sub_zero]
              exact hat
          rw [hval]
          change -(if hk : k.1 < r1Dim0_3 j then
              hom2FromP1Equiv R i (r1Dim0_3 j) 0 q (hom2CastB1 R hg1 b.1) ⟨by omega⟩ r ⟨k.1, hk⟩ else 0) =
            (if hk : k.1 < r1Dim0_3 j then
              -(hom2FromP1Equiv R i (r1Dim0_3 j) 0 q (hom2CastB1 R hg1 b.1) ⟨by omega⟩ r ⟨k.1, hk⟩) else 0)
          split_ifs <;> simp
        · -- `rel7_1 t` at `s = q`
          have hs : s = q := by have := h.down; omega
          subst hs
          have hstep := p1VarD_coord_p1_deg0 R f ⟨.rel7_1, rfl⟩ rfl rfl (hV0 .rel7_1)
            (by dsimp [P1Label.deg]; omega) r t
          change hom2FromP1Equiv R i (j + 3) (-1) (q + 1) ((p1VarToCoord R i j (q + 1) (p1VarD f)).2 ⟨.rel7_1, rfl⟩) _ r t = _
          rw [hstep]; simp only [q, ↓reduceIte, neg_one_mul]
          have hpb : ∀ v, p1AVal f (pb0 R) v = 0 ∧ p1AVal f (pb1 R) v = 0 := fun v ↦
            ⟨p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_ne0 .h1 rfl (by decide))
              (h0_ne0 (.kron 1 true) rfl (by simp [labelLayer]))) (h0_ne0 (.abv 1 0) rfl (by decide)) v,
             p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_ne0 .h1 rfl (by decide))
              (h0_ne0 (.kron 1 true) rfl (by simp [labelLayer]))) (h0_ne0 (.abv 1 1) rfl (by decide)) v⟩
          dsimp only [p1LabelBoundary]
          rw [p1AVal_add_path,
            p1AVal_add_zero R f
              (p1AVal_sub_zero R f
                (p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (fun v ↦ (hpb v).1) (h0_ne0 .g rfl (by decide)))
                  (h0_ne0 (.q 1 0) rfl (by decide)))
                (p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_ne0 (.mn 1) rfl (by decide)) (h0_ne0 .g rfl (by decide)))
                  (h0_ne0 (.q 1 1) rfl (by decide))))
              (p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (fun v ↦ (hpb v).2) (h0_ne0 .g rfl (by decide)))
                (h0_ne0 (.q 1 2) rfl (by decide))),
            add_zero]
          have hdot0 : ∀ v, p1AVal f (dot3 R (ab R) (at_ R) (aq0 R)) v = 0 := by
            dsimp only [dot3]
            refine p1AVal_add_zero R f (p1AVal_add_zero R f ?_ ?_) ?_
            all_goals
              exact p1AVal_mul_zero_of_both R f
                (p1AVal_mul_zero_of_both R f (h0_ne0 (.abv 1 _) rfl (by decide)) (h0_ne0 .t rfl (by decide)))
                (h0_ne0 (.q 0 _) rfl (by decide))
          rw [p1AVal_mul_path, hdot0, zero_add,
            p1AVal_layerFToP1Var_of_layer0 R x ⟨.iota1, rfl⟩ rfl]
          have hi1 : x ⟨⟨.iota1, rfl⟩, rfl⟩ = (hom2SplitCod0Equiv R _ _ _ _ _ _).symm (0, b.1) := rfl
          rw [hi1, hom2SplitCod0Equiv_symm_snd_toLM_of_b1_zero R hg1 b.1,
            hom2FromP1Equiv_toLM R (hom2CastB1 R hg1 b.1) (by omega : q = pSrcQ i - 0) r,
            graphRaw_dot3_on_P_le2 R j hj _ t]
          change -(if h : 2 * j ≤ t.1 then
              -(hom2FromP1Equiv R i (r1Dim0_3 j) 0 q (hom2CastB1 R hg1 b.1) ⟨by omega⟩ r ⟨t.1 - 2 * j, by omega⟩) else 0) =
            (if h : 2 * j ≤ t.1 then
              hom2FromP1Equiv R i (r1Dim0_3 j) 0 q (hom2CastB1 R hg1 b.1) ⟨by omega⟩ r ⟨t.1 - 2 * j, by omega⟩ else 0)
          split_ifs <;> simp }
  exact (SDR.ofIso hIso).trans (SDR.splitInjSDR q d0 ret sec pi hret_d0 hpi_sec hpi_d0 hdecomp)

/-- Contraction (actually isomorphism!) of `FP_1` for `j = n + 3` onto
`singleComplex (pSrcQ i + 1) (Fin (2 * (n + 3) + 3) → Fin (pSrcDim1 i) → R)`. -/
def w1SDR_ge3 (i n : ℕ) :
    SDR (fp1Complex R i (n + 3))
      (SDR.singleComplex (R := R) (pSrcQ i + 1) (Fin (2 * (n + 3) + 3) → Fin (pSrcDim1 i) → R)) := by
  let q := pSrcQ i
  let eDeg : ∀ s, FP1X R i (n + 3) s ≃ₗ[R]
      (SDR.singleComplex (R := R) (q + 1) (Fin (2 * (n + 3) + 3) → Fin (pSrcDim1 i) → R)).X s := fun s ↦
    { toFun := fun ⟨i1, r6, r7⟩ h d r ↦
        if h1 : d.1 < n + 6 then
          hom2FromP1Equiv R i (n + 6) (-1) s r7 ⟨by have := h.down; omega⟩ r ⟨d.1, h1⟩
        else if h2 : d.1 < 2 * n + 6 then
          hom2FromP1Deg1Equiv R i n 0 s i1 ⟨by have := h.down; omega⟩ r ⟨2 * n + 5 - d.1, by omega⟩
        else
          hom2FromP1Equiv R i 1 (-1) s (r6 ⟨d.1 - (2 * n + 6), by omega⟩) ⟨by have := h.down; omega⟩ r 0
      invFun := fun p ↦
        ((hom2FromP1Deg1Equiv R i n 0 s).symm (fun h r k ↦ p ⟨by have := h.down; omega⟩ ⟨2 * n + 5 - k.1, by omega⟩ r),
         fun k ↦ (hom2FromP1Equiv R i 1 (-1) s).symm (fun h r _ ↦ p ⟨by have := h.down; omega⟩ ⟨2 * n + 6 + k.1, by omega⟩ r),
         (hom2FromP1Equiv R i (n + 6) (-1) s).symm (fun h r t ↦ p ⟨by have := h.down; omega⟩ ⟨t.1, by omega⟩ r))
      left_inv := fun ⟨i1, r6, r7⟩ ↦ by
        refine Prod.ext ?_ (Prod.ext (funext fun k ↦ ?_) ?_)
        · apply (hom2FromP1Deg1Equiv R i n 0 s).injective
          rw [(hom2FromP1Deg1Equiv R i n 0 s).apply_symm_apply]
          funext h r k
          have h1 : ¬ (2 * n + 5 - k.1 < n + 6) := by omega
          have h2 : 2 * n + 5 - k.1 < 2 * n + 6 := by omega
          have h3 : 2 * n + 5 - (2 * n + 5 - k.1) = k.1 := by omega
          simp [h1, h2, h3]
        · apply (hom2FromP1Equiv R i 1 (-1) s).injective
          rw [(hom2FromP1Equiv R i 1 (-1) s).apply_symm_apply]
          funext h r t; fin_cases t
          have h1 : ¬ (2 * n + 6 + k.1 < n + 6) := by omega
          have h2 : ¬ (2 * n + 6 + k.1 < 2 * n + 6) := by omega
          have h3 : 2 * n + 6 + k.1 - (2 * n + 6) = k.1 := by omega
          simp [h1, h2, h3]
        · apply (hom2FromP1Equiv R i (n + 6) (-1) s).injective
          rw [(hom2FromP1Equiv R i (n + 6) (-1) s).apply_symm_apply]
          funext h r t
          simp [t.2]
      right_inv := fun p ↦ funext fun h ↦ funext fun d ↦ funext fun r ↦ by
        by_cases h1 : d.1 < n + 6
        · simp only [h1, ↓reduceDIte]
          rw [(hom2FromP1Equiv R i (n + 6) (-1) s).apply_symm_apply]
        · by_cases h2 : d.1 < 2 * n + 6
          · simp only [h1, h2, ↓reduceDIte]
            rw [(hom2FromP1Deg1Equiv R i n 0 s).apply_symm_apply]
            have h3 : 2 * n + 5 - (2 * n + 5 - d.1) = d.1 := by omega
            simp [h3]
          · simp only [h1, h2, ↓reduceDIte]
            rw [(hom2FromP1Equiv R i 1 (-1) s).apply_symm_apply]
            have h3 : 2 * n + 6 + (d.1 - (2 * n + 6)) = d.1 := by omega
            simp [h3]
      map_add' := fun x y ↦ funext fun h ↦ funext fun d ↦ funext fun r ↦ by
        change (if h1 : d.1 < n + 6 then hom2FromP1Equiv R i (n + 6) (-1) s (x.2.2 + y.2.2) ⟨by have := h.down; omega⟩ r ⟨d.1, h1⟩
          else if h2 : d.1 < 2 * n + 6 then hom2FromP1Deg1Equiv R i n 0 s (x.1 + y.1) ⟨by have := h.down; omega⟩ r ⟨2 * n + 5 - d.1, by omega⟩
          else hom2FromP1Equiv R i 1 (-1) s (x.2.1 ⟨d.1 - (2 * n + 6), by omega⟩ + y.2.1 ⟨d.1 - (2 * n + 6), by omega⟩) ⟨by have := h.down; omega⟩ r 0) =
          (if h1 : d.1 < n + 6 then hom2FromP1Equiv R i (n + 6) (-1) s x.2.2 ⟨by have := h.down; omega⟩ r ⟨d.1, h1⟩
          else if h2 : d.1 < 2 * n + 6 then hom2FromP1Deg1Equiv R i n 0 s x.1 ⟨by have := h.down; omega⟩ r ⟨2 * n + 5 - d.1, by omega⟩
          else hom2FromP1Equiv R i 1 (-1) s (x.2.1 ⟨d.1 - (2 * n + 6), by omega⟩) ⟨by have := h.down; omega⟩ r 0) +
          (if h1 : d.1 < n + 6 then hom2FromP1Equiv R i (n + 6) (-1) s y.2.2 ⟨by have := h.down; omega⟩ r ⟨d.1, h1⟩
          else if h2 : d.1 < 2 * n + 6 then hom2FromP1Deg1Equiv R i n 0 s y.1 ⟨by have := h.down; omega⟩ r ⟨2 * n + 5 - d.1, by omega⟩
          else hom2FromP1Equiv R i 1 (-1) s (y.2.1 ⟨d.1 - (2 * n + 6), by omega⟩) ⟨by have := h.down; omega⟩ r 0)
        split_ifs
        · exact congrFun (congrFun (congrFun (map_add (hom2FromP1Equiv R i (n + 6) (-1) s) x.2.2 y.2.2) _) _) _
        · exact congrFun (congrFun (congrFun (map_add (hom2FromP1Deg1Equiv R i n 0 s) x.1 y.1) _) _) _
        · exact congrFun (congrFun (congrFun (map_add (hom2FromP1Equiv R i 1 (-1) s) _ _) _) _) _
      map_smul' := fun c x ↦ funext fun h ↦ funext fun d ↦ funext fun r ↦ by
        change (if h1 : d.1 < n + 6 then hom2FromP1Equiv R i (n + 6) (-1) s (c • x.2.2) ⟨by have := h.down; omega⟩ r ⟨d.1, h1⟩
          else if h2 : d.1 < 2 * n + 6 then hom2FromP1Deg1Equiv R i n 0 s (c • x.1) ⟨by have := h.down; omega⟩ r ⟨2 * n + 5 - d.1, by omega⟩
          else hom2FromP1Equiv R i 1 (-1) s (c • x.2.1 ⟨d.1 - (2 * n + 6), by omega⟩) ⟨by have := h.down; omega⟩ r 0) =
          c * (if h1 : d.1 < n + 6 then hom2FromP1Equiv R i (n + 6) (-1) s x.2.2 ⟨by have := h.down; omega⟩ r ⟨d.1, h1⟩
          else if h2 : d.1 < 2 * n + 6 then hom2FromP1Deg1Equiv R i n 0 s x.1 ⟨by have := h.down; omega⟩ r ⟨2 * n + 5 - d.1, by omega⟩
          else hom2FromP1Equiv R i 1 (-1) s (x.2.1 ⟨d.1 - (2 * n + 6), by omega⟩) ⟨by have := h.down; omega⟩ r 0)
        split_ifs
        · exact congrFun (congrFun (congrFun (map_smul (hom2FromP1Equiv R i (n + 6) (-1) s) c x.2.2) _) _) _
        · exact congrFun (congrFun (congrFun (map_smul (hom2FromP1Deg1Equiv R i n 0 s) c x.1) _) _) _
        · exact congrFun (congrFun (congrFun (map_smul (hom2FromP1Equiv R i 1 (-1) s) c _) _) _) _ }
  have hIso : GradedIso (fp1Complex R i (n + 3))
      (SDR.singleComplex (R := R) (q + 1) (Fin (2 * (n + 3) + 3) → Fin (pSrcDim1 i) → R)) :=
    { e := eDeg
      comm := fun s (b : FP1X R i (n + 3) s) ↦ by
        symm
        funext h
        -- If `s + 1 = q + 1`, then `s = q`, so `b = 0` because every component of `FP1X R i (n + 3) q` is zero!
        have hs : s = q := by have := h.down; omega
        subst hs
        have hb0 : b = 0 := by
          apply (eDeg q).injective
          funext hq; exfalso; have := hq.down; omega
        have h0 : ((fp1Complex R i (n + 3)).d q) b = 0 := by rw [hb0]; exact map_zero _
        change (eDeg (q + 1)) (((fp1Complex R i (n + 3)).d q) b) h = 0
        rw [h0]; exact congrFun (map_zero (eDeg (q + 1))) h }
  exact SDR.ofIso hIso

/-- Unified contraction of `fp1Complex R i j` onto
`singleComplex (pSrcQ i + 1) (Fin (2 * j + 3) → Fin (pSrcDim1 i) → R)` for ALL `i, j : ℕ`. -/
def w1SDR (i j : ℕ) :
    SDR (fp1Complex R i j) (SDR.singleComplex (R := R) (pSrcQ i + 1) (Fin (2 * j + 3) → Fin (pSrcDim1 i) → R)) :=
  match j with
  | 0 => w1SDR_le2 R i 0 (by omega)
  | 1 => w1SDR_le2 R i 1 (by omega)
  | 2 => w1SDR_le2 R i 2 (by omega)
  | n + 3 => w1SDR_ge3 R i n

/-- Action of `kron 1 isX` on the `P_j(1)` summand of vertex `2` for `j ≤ 2`. -/
private lemma graphRaw_kron1_on_P_le2 (j : ℕ) (hj : j ≤ 2) (isX : Bool) (v : Fin (r1Dim0_2 j) → R) :
    ((graphRaw R j).labelEnd (.kron 1 isX)
      (singleV R (graphRaw R j) 2 ((finAddSplitEquiv R (r1Dim0_2 j) 3).symm (v, 0), 0))) 3 =
    ((finAddSplitEquiv R (r1Dim0_3 j) 4).symm
      (if isX then polyMulX R (r1Dim0_2 j) v ∘ Fin.cast (by match j, hj with | 0, _ | 1, _ | 2, _ => rfl)
       else polyMulY R (r1Dim0_2 j) v ∘ Fin.cast (by match j, hj with | 0, _ | 1, _ | 2, _ => rfl), 0), 0) := by
  rw [(graphRaw R j).labelEnd_apply_self]
  change (if h : (0 : ℤ) = 0 then (graphAct00 R j (.kron 1 isX) rfl ((singleV R (graphRaw R j) 2 _ 2).1), _) else _) = _
  rw [singleV_apply_self]
  simp only [↓reduceDIte]
  refine Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ by match j, hj with | 0, _ | 1, _ | 2, _ => exact k.elim0)
  match j, hj, isX with
  | 0, _, true => fin_cases k <;> simp [graphAct00, r1Dim0_2, r1Dim0_3, finAddSplitEquiv, polyMulX, mkLM]
  | 0, _, false => fin_cases k <;> simp [graphAct00, r1Dim0_2, r1Dim0_3, finAddSplitEquiv, polyMulY, mkLM]
  | 1, _, true => fin_cases k <;> simp [graphAct00, r1Dim0_2, r1Dim0_3, finAddSplitEquiv, polyMulX, mkLM]
  | 1, _, false => fin_cases k <;> simp [graphAct00, r1Dim0_2, r1Dim0_3, finAddSplitEquiv, polyMulY, mkLM]
  | 2, _, true => fin_cases k <;> simp [graphAct00, r1Dim0_2, r1Dim0_3, finAddSplitEquiv, polyMulX, mkLM]
  | 2, _, false => fin_cases k <;> simp [graphAct00, r1Dim0_2, r1Dim0_3, finAddSplitEquiv, polyMulY, mkLM]

/-- Action of `kron 2 isX` (`xQ / yQ`) on vertex `6` (`Q_0 → Q_1`). -/
private lemma graphRaw_kron2_on_6 (j : ℕ) (isX : Bool) (v : Fin (j + 3) → R) :
    ((graphRaw R j).labelEnd (.kron 2 isX) (singleV R (graphRaw R j) 6 (v, 0))) 7 =
    (if isX then polyMulX R (j + 3) v else polyMulY R (j + 3) v, 0) := by
  rw [(graphRaw R j).labelEnd_apply_self]
  change (if h : (0 : ℤ) = 0 then (graphAct00 R j (.kron 2 isX) rfl _, _) else _) = _
  simp only [↓reduceDIte, singleV_apply_self]
  cases isX <;> exact Prod.ext rfl (funext fun k ↦ k.elim0)

abbrev W0Le2V (i : ℕ) := Fin (pSrcDim0 i) → R
abbrev W0Le2A (i j : ℕ) := (Fin (r1Dim0_2 j) → W0Le2V R i) × (Fin (r1Dim0_2 j) → W0Le2V R i)
abbrev W0Le2B (i j : ℕ) := (Fin (r1Dim0_3 j) → W0Le2V R i) × (Fin (r1Dim0_3 j) → W0Le2V R i) ×
  (Fin (r1Dim0_3 j) → W0Le2V R i) × (Fin (j + 3) → W0Le2V R i)
abbrev W0Le2C (i j : ℕ) := (Fin 5 → W0Le2V R i) × (Fin (j + 4) → W0Le2V R i) × (Fin (j + 4) → W0Le2V R i)
abbrev W0Le2H (i j : ℕ) := Fin (2 * j + 5) → W0Le2V R i

set_option maxHeartbeats 800000 in
/-- Contraction of `FP_0` for `j ≤ 2` onto `singleComplex (pSrcQ i + 2) (Fin (2 * j + 5) → Fin (pSrcDim0 i) → R)`. -/
def w0SDR_le2 (i j : ℕ) (hj : j ≤ 2) :
    SDR (fp0Complex R i j) (SDR.singleComplex (R := R) (pSrcQ i + 2) (Fin (2 * j + 5) → Fin (pSrcDim0 i) → R)) := by
  let q := pSrcQ i
  have hr2 : r1Dim0_2 j = 2 - j := by match j, hj with | 0, _ | 1, _ | 2, _ => rfl
  have hr3 : r1Dim0_3 j = 3 - j := by match j, hj with | 0, _ | 1, _ | 2, _ => rfl
  have hcast : r1Dim0_3 j = r1Dim0_2 j + 1 := by omega
  have hg1_2 : graphDim1 j 2 = 0 := by match j, hj with | 0, _ | 1, _ | 2, _ => rfl
  have hg1_3 : graphDim1 j 3 = 0 := by match j, hj with | 0, _ | 1, _ | 2, _ => rfl
  let d0 : W0Le2A R i j →ₗ[R] W0Le2B R i j := mkLM' R
    (fun ⟨u0, u1⟩ ↦
      (fun k r ↦ -((if h : k.1 < r1Dim0_2 j then u0 ⟨k.1, h⟩ r else 0) -
                   (if h : 0 < k.1 then u1 ⟨k.1 - 1, by omega⟩ r else 0)),
       fun k r ↦ -(if h : k.1 < r1Dim0_2 j then u1 ⟨k.1, h⟩ r else 0),
       fun k r ↦ -(if h : 0 < k.1 then u0 ⟨k.1 - 1, by omega⟩ r else 0),
       fun t r ↦ if h : 2 * j ≤ t.1 ∧ t.1 < j + 2 then u0 ⟨t.1 - 2 * j, by omega⟩ r else 0))
    (fun ⟨_, _⟩ ⟨_, _⟩ ↦ Prod.ext
      (funext fun k ↦ funext fun r ↦ by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; split_ifs <;> abel)
      (Prod.ext (funext fun k ↦ funext fun r ↦ by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; split_ifs <;> abel)
        (Prod.ext (funext fun k ↦ funext fun r ↦ by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; split_ifs <;> abel)
          (funext fun t ↦ funext fun r ↦ by simp only [Prod.snd_add, Pi.add_apply]; split_ifs <;> simp))))
    (fun c ⟨_, _⟩ ↦ Prod.ext
      (funext fun k ↦ funext fun r ↦ by simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring)
      (Prod.ext (funext fun k ↦ funext fun r ↦ by simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring)
        (Prod.ext (funext fun k ↦ funext fun r ↦ by simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring)
          (funext fun t ↦ funext fun r ↦ by simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp))))
  let d1 : W0Le2B R i j →ₗ[R] W0Le2C R i j := mkLM' R
    (fun ⟨r0, rX, rY, r7⟩ ↦
      (fun k r ↦
         if k.1 = 0 then rY ⟨0, by omega⟩ r
         else if k.1 = 1 then (if h : 1 < r1Dim0_3 j then rY ⟨1, h⟩ r else 0) - r0 ⟨0, by omega⟩ r
         else if k.1 = 2 then (if h : 1 < r1Dim0_3 j then rX ⟨1, h⟩ r else 0) +
                     (if h : 2 < r1Dim0_3 j then r0 ⟨2, h⟩ r else 0)
         else if k.1 = 3 then (if h : 2 < r1Dim0_3 j then rX ⟨2, h⟩ r else 0)
         else rX ⟨0, by omega⟩ r - (if h : 2 < r1Dim0_3 j then rY ⟨2, h⟩ r else 0) +
                     (if h : 1 < r1Dim0_3 j then r0 ⟨1, h⟩ r else 0),
       fun t r ↦ (if h : t.1 < j + 3 then r7 ⟨t.1, h⟩ r else 0) +
                 (if h : 2 * j ≤ t.1 ∧ t.1 < j + 3 then r0 ⟨t.1 - 2 * j, by omega⟩ r else 0) +
                 (if h : 2 * j + 1 ≤ t.1 ∧ t.1 < j + 4 then rX ⟨t.1 - (2 * j + 1), by omega⟩ r else 0),
       fun t r ↦ (if h : 0 < t.1 then r7 ⟨t.1 - 1, by omega⟩ r else 0) +
                 (if h : 2 * j ≤ t.1 ∧ t.1 < j + 3 then rY ⟨t.1 - 2 * j, by omega⟩ r else 0)))
    (fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ ↦ Prod.ext
      (funext fun k ↦ funext fun r ↦ by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; split_ifs <;> abel)
      (Prod.ext (funext fun t ↦ funext fun r ↦ by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; split_ifs <;> abel)
        (funext fun t ↦ funext fun r ↦ by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; split_ifs <;> abel)))
    (fun c ⟨_, _, _, _⟩ ↦ Prod.ext
      (funext fun k ↦ funext fun r ↦ by simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring)
      (Prod.ext (funext fun t ↦ funext fun r ↦ by simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring)
        (funext fun t ↦ funext fun r ↦ by simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring)))
  have hd : ∀ x, d1 (d0 x) = 0 := fun ⟨u0, u1⟩ ↦ by
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    all_goals
      refine Prod.ext (funext fun k ↦ funext fun r ↦ ?_) (Prod.ext (funext fun t ↦ funext fun r ↦ ?_) (funext fun t ↦ funext fun r ↦ ?_))
      · fin_cases k <;> (dsimp only [d0, d1, mkLM', LinearMap.coe_mk, AddHom.coe_mk, r1Dim0_2, r1Dim0_3, Pi.zero_apply]; norm_num; try abel)
      · fin_cases t <;> (dsimp only [d0, d1, mkLM', LinearMap.coe_mk, AddHom.coe_mk, r1Dim0_2, r1Dim0_3, Pi.zero_apply]; norm_num; try abel)
      · fin_cases t <;> (dsimp only [d0, d1, mkLM', LinearMap.coe_mk, AddHom.coe_mk, r1Dim0_2, r1Dim0_3, Pi.zero_apply]; norm_num; try abel)
  let pi : W0Le2C R i j →ₗ[R] W0Le2H R i j := mkLM' R
    (fun ⟨s6, sT, sF⟩ d r ↦
      (if h : d.1 < j + 4 then -(sF ⟨d.1, h⟩ r) else 0) +
      (if h : 0 < d.1 ∧ d.1 - 1 < j + 4 then sT ⟨d.1 - 1, h.2⟩ r else 0) +
      (if 2 * j ≤ d.1 then
        match d.1 - 2 * j with
        | 0 => s6 0 r
        | 1 => s6 1 r
        | 2 => -(s6 4 r)
        | 3 => -(s6 2 r)
        | 4 => -(s6 3 r)
        | _ => 0
       else 0))
    (fun ⟨_, _, _⟩ ⟨_, _, _⟩ ↦ funext fun d ↦ funext fun r ↦ by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
      obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      all_goals (fin_cases d <;> (dsimp; abel)))
    (fun c ⟨_, _, _⟩ ↦ funext fun d ↦ funext fun r ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
      obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      all_goals (fin_cases d <;> (dsimp; ring)))
  let iota : W0Le2H R i j →ₗ[R] W0Le2C R i j := mkLM' R
    (fun p ↦
      (fun k r ↦
         if k.1 = 2 then (if h : j = 2 then -(p ⟨7, by omega⟩ r) else 0)
         else if k.1 = 3 then (if h : 1 ≤ j then -(p ⟨2 * j + 4, by omega⟩ r) else 0)
         else 0,
       fun t r ↦ if t.1 = j + 3 then p ⟨j + 4, by omega⟩ r else 0,
       fun t r ↦ -(p ⟨t.1, by omega⟩ r)))
    (fun _ _ ↦ Prod.ext
      (funext fun k ↦ funext fun r ↦ by dsimp only; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; split_ifs <;> abel)
      (Prod.ext (funext fun t ↦ funext fun r ↦ by dsimp only; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; split_ifs <;> simp)
        (funext fun t ↦ funext fun r ↦ by dsimp only; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; abel)))
    (fun c _ ↦ Prod.ext
      (funext fun k ↦ funext fun r ↦ by dsimp only; simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring)
      (Prod.ext (funext fun t ↦ funext fun r ↦ by dsimp only; simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp)
        (funext fun t ↦ funext fun r ↦ by dsimp only; simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; ring)))
  let h1 : W0Le2B R i j →ₗ[R] W0Le2A R i j := mkLM' R
    (fun ⟨_, rX, rY, _⟩ ↦
      (fun k r ↦ -(rY ⟨k.1 + 1, by omega⟩ r),
       fun k r ↦ -(rX ⟨k.1, by omega⟩ r)))
    (fun _ _ ↦ Prod.ext (funext fun k ↦ funext fun r ↦ by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; abel)
      (funext fun k ↦ funext fun r ↦ by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; abel))
    (fun c _ ↦ Prod.ext (funext fun k ↦ funext fun r ↦ by simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; ring)
      (funext fun k ↦ funext fun r ↦ by simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; ring))
  let h2 : W0Le2C R i j →ₗ[R] W0Le2B R i j := mkLM' R
    (fun ⟨s6, sT, _⟩ ↦
      let r0 : Fin (r1Dim0_3 j) → W0Le2V R i := fun k r ↦
        if k.1 = 0 then -(s6 1 r) else if k.1 = 1 then s6 4 r else s6 2 r
      (r0,
       fun k r ↦ if k.1 = r1Dim0_3 j - 1 then
         (if j = 0 then s6 3 r else if j = 1 then s6 2 r else s6 4 r) else 0,
       fun k r ↦ if k.1 = 0 then s6 0 r else 0,
       fun t r ↦ sT ⟨t.1, by omega⟩ r - (if h : 2 * j ≤ t.1 then r0 ⟨t.1 - 2 * j, by omega⟩ r else 0)))
    (fun ⟨_, _, _⟩ ⟨_, _, _⟩ ↦ Prod.ext
      (funext fun k ↦ funext fun r ↦ by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; split_ifs <;> abel)
      (Prod.ext
        (funext fun k ↦ funext fun r ↦ by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; split_ifs <;> abel)
        (Prod.ext
          (funext fun k ↦ funext fun r ↦ by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; split_ifs <;> abel)
          (funext fun t ↦ funext fun r ↦ by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; split_ifs <;> abel))))
    (fun c ⟨_, _, _⟩ ↦ Prod.ext
      (funext fun k ↦ funext fun r ↦ by simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring)
      (Prod.ext
        (funext fun k ↦ funext fun r ↦ by simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring)
        (Prod.ext
          (funext fun k ↦ funext fun r ↦ by simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring)
          (funext fun t ↦ funext fun r ↦ by simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring))))
  have hpi_d1 : ∀ y, pi (d1 y) = 0 := fun ⟨r0, rX, rY, r7⟩ ↦ by
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    all_goals (funext d r; fin_cases d <;> (dsimp only [pi, d1, mkLM', LinearMap.coe_mk, AddHom.coe_mk, r1Dim0_3, Pi.zero_apply]; norm_num; try abel))
  have hpi_iota : ∀ p, pi (iota p) = p := fun p ↦ by
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    all_goals (funext d r; fin_cases d <;> (dsimp only [pi, iota, mkLM', LinearMap.coe_mk, AddHom.coe_mk]; norm_num; try abel))
  have hh1_d0 : ∀ a, h1 (d0 a) = a := fun ⟨u0, u1⟩ ↦ by
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    all_goals
      refine Prod.ext (funext fun k ↦ funext fun r ↦ ?_) (funext fun k ↦ funext fun r ↦ ?_)
      · fin_cases k <;> (dsimp only [h1, d0, mkLM', LinearMap.coe_mk, AddHom.coe_mk, r1Dim0_2, r1Dim0_3]; norm_num; try abel)
      · fin_cases k <;> (dsimp only [h1, d0, mkLM', LinearMap.coe_mk, AddHom.coe_mk, r1Dim0_2, r1Dim0_3]; norm_num; try abel)
  have hh_mid : ∀ b, d0 (h1 b) + h2 (d1 b) = b := fun ⟨r0, rX, rY, r7⟩ ↦ by
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    all_goals
      refine Prod.ext (funext fun k ↦ funext fun r ↦ ?_)
        (Prod.ext (funext fun k ↦ funext fun r ↦ ?_) (Prod.ext (funext fun k ↦ funext fun r ↦ ?_) (funext fun t ↦ funext fun r ↦ ?_)))
      · fin_cases k <;> (dsimp only [d0, h1, h2, d1, mkLM', LinearMap.coe_mk, AddHom.coe_mk, r1Dim0_2, r1Dim0_3, Prod.fst_add, Prod.snd_add, Pi.add_apply]; norm_num; try abel)
      · fin_cases k <;> (dsimp only [d0, h1, h2, d1, mkLM', LinearMap.coe_mk, AddHom.coe_mk, r1Dim0_2, r1Dim0_3, Prod.fst_add, Prod.snd_add, Pi.add_apply]; norm_num; try abel)
      · fin_cases k <;> (dsimp only [d0, h1, h2, d1, mkLM', LinearMap.coe_mk, AddHom.coe_mk, r1Dim0_2, r1Dim0_3, Prod.fst_add, Prod.snd_add, Pi.add_apply]; norm_num; try abel)
      · fin_cases t <;> (dsimp only [d0, h1, h2, d1, mkLM', LinearMap.coe_mk, AddHom.coe_mk, r1Dim0_2, r1Dim0_3, Prod.fst_add, Prod.snd_add, Pi.add_apply]; norm_num; try abel)
  have hh_top : ∀ c, d1 (h2 c) + iota (pi c) = c := fun ⟨s6, sT, sF⟩ ↦ by
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    all_goals
      refine Prod.ext (funext fun k ↦ funext fun r ↦ ?_) (Prod.ext (funext fun t ↦ funext fun r ↦ ?_) (funext fun t ↦ funext fun r ↦ ?_))
      · fin_cases k <;> (dsimp only [d1, h2, iota, pi, mkLM', LinearMap.coe_mk, AddHom.coe_mk, r1Dim0_3, Prod.fst_add, Prod.snd_add, Pi.add_apply]; norm_num; try abel)
      · fin_cases t <;> (dsimp only [d1, h2, iota, pi, mkLM', LinearMap.coe_mk, AddHom.coe_mk, r1Dim0_3, Prod.fst_add, Prod.snd_add, Pi.add_apply]; norm_num; try abel)
      · fin_cases t <;> (dsimp only [d1, h2, iota, pi, mkLM', LinearMap.coe_mk, AddHom.coe_mk, r1Dim0_3, Prod.fst_add, Prod.snd_add, Pi.add_apply]; norm_num; try abel)
  have hh1_h2 : ∀ c, h1 (h2 c) = 0 := fun ⟨s6, sT, sF⟩ ↦ by
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    all_goals
      refine Prod.ext (funext fun k ↦ funext fun r ↦ ?_) (funext fun k ↦ funext fun r ↦ ?_)
      · fin_cases k <;> (dsimp only [h1, h2, mkLM', LinearMap.coe_mk, AddHom.coe_mk, r1Dim0_2, r1Dim0_3, Pi.zero_apply]; norm_num; try abel)
      · fin_cases k <;> (dsimp only [h1, h2, mkLM', LinearMap.coe_mk, AddHom.coe_mk, r1Dim0_2, r1Dim0_3, Pi.zero_apply]; norm_num; try abel)
  have hh2_iota : ∀ p, h2 (iota p) = 0 := fun p ↦ by
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    all_goals
      refine Prod.ext (funext fun k ↦ funext fun r ↦ ?_)
        (Prod.ext (funext fun k ↦ funext fun r ↦ ?_) (Prod.ext (funext fun k ↦ funext fun r ↦ ?_) (funext fun t ↦ funext fun r ↦ ?_)))
      · fin_cases k <;> (dsimp only [h2, iota, mkLM', LinearMap.coe_mk, AddHom.coe_mk, r1Dim0_3, Pi.zero_apply]; norm_num; try abel)
      · fin_cases k <;> (dsimp only [h2, iota, mkLM', LinearMap.coe_mk, AddHom.coe_mk, r1Dim0_3, Pi.zero_apply]; norm_num; try abel)
      · fin_cases k <;> (dsimp only [h2, iota, mkLM', LinearMap.coe_mk, AddHom.coe_mk, r1Dim0_3, Pi.zero_apply]; norm_num; try abel)
      · fin_cases t <;> (dsimp only [h2, iota, mkLM', LinearMap.coe_mk, AddHom.coe_mk, r1Dim0_3, Pi.zero_apply]; norm_num; try abel)
  let eDeg : ∀ s, FP0X R i j s ≃ₗ[R] (threeTermComplex q d0 d1 hd).X s := fun s ↦
    { toFun := fun ⟨⟨i00, i01⟩, ⟨iR0, iRX, iRY⟩, s6, r7, ⟨sT, sF⟩⟩ ↦
        (fun h ↦
            (fun k r ↦ hom2FromP0Equiv R i (r1Dim0_2 j) 0 s (hom2CastB1 R hg1_2 i00) ⟨by have := h.down; omega⟩ r k,
             fun k r ↦ hom2FromP0Equiv R i (r1Dim0_2 j) 0 s (hom2CastB1 R hg1_2 i01) ⟨by have := h.down; omega⟩ r k),
         fun h ↦
            (fun k r ↦ hom2FromP0Equiv R i (r1Dim0_3 j) (-1) s (hom2CastB1 R hg1_3 iR0) ⟨by have := h.down; omega⟩ r k,
             fun k r ↦ hom2FromP0Equiv R i (r1Dim0_3 j) (-1) s (hom2CastB1 R hg1_3 iRX) ⟨by have := h.down; omega⟩ r k,
             fun k r ↦ hom2FromP0Equiv R i (r1Dim0_3 j) (-1) s (hom2CastB1 R hg1_3 iRY) ⟨by have := h.down; omega⟩ r k,
             fun t r ↦ hom2FromP0Equiv R i (j + 3) (-1) s r7 ⟨by have := h.down; omega⟩ r t),
         fun h ↦
            (fun k r ↦ hom2FromP0Equiv R i 1 (-2) s (s6 k) ⟨by have := h.down; omega⟩ r 0,
             fun t r ↦ hom2FromP0Equiv R i (j + 4) (-2) s sT ⟨by have := h.down; omega⟩ r t,
             fun t r ↦ hom2FromP0Equiv R i (j + 4) (-2) s sF ⟨by have := h.down; omega⟩ r t))
      invFun := fun ⟨u, v, w⟩ ↦
        (((hom2CastB1 R hg1_2).symm ((hom2FromP0Equiv R i (r1Dim0_2 j) 0 s).symm (fun h r k ↦ (u ⟨by have := h.down; omega⟩).1 k r)),
          (hom2CastB1 R hg1_2).symm ((hom2FromP0Equiv R i (r1Dim0_2 j) 0 s).symm (fun h r k ↦ (u ⟨by have := h.down; omega⟩).2 k r))),
         ((hom2CastB1 R hg1_3).symm ((hom2FromP0Equiv R i (r1Dim0_3 j) (-1) s).symm (fun h r k ↦ (v ⟨by have := h.down; omega⟩).1 k r)),
          (hom2CastB1 R hg1_3).symm ((hom2FromP0Equiv R i (r1Dim0_3 j) (-1) s).symm (fun h r k ↦ (v ⟨by have := h.down; omega⟩).2.1 k r)),
          (hom2CastB1 R hg1_3).symm ((hom2FromP0Equiv R i (r1Dim0_3 j) (-1) s).symm (fun h r k ↦ (v ⟨by have := h.down; omega⟩).2.2.1 k r))),
         fun k ↦ (hom2FromP0Equiv R i 1 (-2) s).symm (fun h r _ ↦ (w ⟨by have := h.down; omega⟩).1 k r),
         (hom2FromP0Equiv R i (j + 3) (-1) s).symm (fun h r t ↦ (v ⟨by have := h.down; omega⟩).2.2.2 t r),
         ((hom2FromP0Equiv R i (j + 4) (-2) s).symm (fun h r t ↦ (w ⟨by have := h.down; omega⟩).2.1 t r),
          (hom2FromP0Equiv R i (j + 4) (-2) s).symm (fun h r t ↦ (w ⟨by have := h.down; omega⟩).2.2 t r)))
      left_inv := fun ⟨⟨i00, i01⟩, ⟨iR0, iRX, iRY⟩, s6, r7, ⟨sT, sF⟩⟩ ↦ by
        refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_))
          (Prod.ext (funext fun k ↦ ?_) (Prod.ext ?_ (Prod.ext ?_ ?_))))
        · apply (hom2CastB1 R hg1_2).injective; rw [(hom2CastB1 R hg1_2).apply_symm_apply]; apply (hom2FromP0Equiv R i (r1Dim0_2 j) 0 s).injective; rw [(hom2FromP0Equiv R i (r1Dim0_2 j) 0 s).apply_symm_apply]
        · apply (hom2CastB1 R hg1_2).injective; rw [(hom2CastB1 R hg1_2).apply_symm_apply]; apply (hom2FromP0Equiv R i (r1Dim0_2 j) 0 s).injective; rw [(hom2FromP0Equiv R i (r1Dim0_2 j) 0 s).apply_symm_apply]
        · apply (hom2CastB1 R hg1_3).injective; rw [(hom2CastB1 R hg1_3).apply_symm_apply]; apply (hom2FromP0Equiv R i (r1Dim0_3 j) (-1) s).injective; rw [(hom2FromP0Equiv R i (r1Dim0_3 j) (-1) s).apply_symm_apply]
        · apply (hom2CastB1 R hg1_3).injective; rw [(hom2CastB1 R hg1_3).apply_symm_apply]; apply (hom2FromP0Equiv R i (r1Dim0_3 j) (-1) s).injective; rw [(hom2FromP0Equiv R i (r1Dim0_3 j) (-1) s).apply_symm_apply]
        · apply (hom2CastB1 R hg1_3).injective; rw [(hom2CastB1 R hg1_3).apply_symm_apply]; apply (hom2FromP0Equiv R i (r1Dim0_3 j) (-1) s).injective; rw [(hom2FromP0Equiv R i (r1Dim0_3 j) (-1) s).apply_symm_apply]
        · apply (hom2FromP0Equiv R i 1 (-2) s).injective; rw [(hom2FromP0Equiv R i 1 (-2) s).apply_symm_apply]; funext h r t; fin_cases t; rfl
        · apply (hom2FromP0Equiv R i (j + 3) (-1) s).injective; rw [(hom2FromP0Equiv R i (j + 3) (-1) s).apply_symm_apply]
        · apply (hom2FromP0Equiv R i (j + 4) (-2) s).injective; rw [(hom2FromP0Equiv R i (j + 4) (-2) s).apply_symm_apply]
        · apply (hom2FromP0Equiv R i (j + 4) (-2) s).injective; rw [(hom2FromP0Equiv R i (j + 4) (-2) s).apply_symm_apply]
      right_inv := fun ⟨u, v, w⟩ ↦ by
        refine Prod.ext (funext fun h ↦ Prod.ext (funext fun k ↦ funext fun r ↦ ?_) (funext fun k ↦ funext fun r ↦ ?_))
          (Prod.ext
            (funext fun h ↦ Prod.ext (funext fun k ↦ funext fun r ↦ ?_) (Prod.ext (funext fun k ↦ funext fun r ↦ ?_)
              (Prod.ext (funext fun k ↦ funext fun r ↦ ?_) (funext fun t ↦ funext fun r ↦ ?_))))
            (funext fun h ↦ Prod.ext (funext fun k ↦ funext fun r ↦ ?_) (Prod.ext (funext fun t ↦ funext fun r ↦ ?_) (funext fun t ↦ funext fun r ↦ ?_))))
        · dsimp only; rw [(hom2CastB1 R hg1_2).apply_symm_apply, (hom2FromP0Equiv R i (r1Dim0_2 j) 0 s).apply_symm_apply]
        · dsimp only; rw [(hom2CastB1 R hg1_2).apply_symm_apply, (hom2FromP0Equiv R i (r1Dim0_2 j) 0 s).apply_symm_apply]
        · dsimp only; rw [(hom2CastB1 R hg1_3).apply_symm_apply, (hom2FromP0Equiv R i (r1Dim0_3 j) (-1) s).apply_symm_apply]
        · dsimp only; rw [(hom2CastB1 R hg1_3).apply_symm_apply, (hom2FromP0Equiv R i (r1Dim0_3 j) (-1) s).apply_symm_apply]
        · dsimp only; rw [(hom2CastB1 R hg1_3).apply_symm_apply, (hom2FromP0Equiv R i (r1Dim0_3 j) (-1) s).apply_symm_apply]
        · dsimp only; rw [(hom2FromP0Equiv R i (j + 3) (-1) s).apply_symm_apply]
        · dsimp only; rw [(hom2FromP0Equiv R i 1 (-2) s).apply_symm_apply]
        · dsimp only; rw [(hom2FromP0Equiv R i (j + 4) (-2) s).apply_symm_apply]
        · dsimp only; rw [(hom2FromP0Equiv R i (j + 4) (-2) s).apply_symm_apply]
      map_add' := fun _ _ ↦ by
        refine Prod.ext (funext fun _ ↦ Prod.ext (funext fun _ ↦ funext fun _ ↦ ?_) (funext fun _ ↦ funext fun _ ↦ ?_))
          (Prod.ext (funext fun _ ↦ Prod.ext (funext fun _ ↦ funext fun _ ↦ ?_) (Prod.ext (funext fun _ ↦ funext fun _ ↦ ?_)
              (Prod.ext (funext fun _ ↦ funext fun _ ↦ ?_) (funext fun _ ↦ funext fun _ ↦ ?_))))
            (funext fun _ ↦ Prod.ext (funext fun _ ↦ funext fun _ ↦ ?_) (Prod.ext (funext fun _ ↦ funext fun _ ↦ ?_) (funext fun _ ↦ funext fun _ ↦ ?_))))
        all_goals (simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add]; rfl)
      map_smul' := fun _ _ ↦ by
        refine Prod.ext (funext fun _ ↦ Prod.ext (funext fun _ ↦ funext fun _ ↦ ?_) (funext fun _ ↦ funext fun _ ↦ ?_))
          (Prod.ext (funext fun _ ↦ Prod.ext (funext fun _ ↦ funext fun _ ↦ ?_) (Prod.ext (funext fun _ ↦ funext fun _ ↦ ?_)
              (Prod.ext (funext fun _ ↦ funext fun _ ↦ ?_) (funext fun _ ↦ funext fun _ ↦ ?_))))
            (funext fun _ ↦ Prod.ext (funext fun _ ↦ funext fun _ ↦ ?_) (Prod.ext (funext fun _ ↦ funext fun _ ↦ ?_) (funext fun _ ↦ funext fun _ ↦ ?_))))
        all_goals (simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul]; rfl) }
  have hIso : GradedIso (fp0Complex R i j) (threeTermComplex q d0 d1 hd) :=
    { e := eDeg
      comm := fun s (a : FP0X R i j s) ↦ by
        symm
        set x : LayerFX R i j s := (layerFSplitEquiv R i j s).symm (0, (a, 0))
        set f : P1Var0 R i j s := layerFToP1Var R i j s x
        have hV0 : ∀ (l : P1Label) (v : (graphRaw R i).Carrier),
            (graphRaw R j).labelEnd l (p1VVal f v) = p1VVal f ((graphRaw R i).labelEnd l v) :=
          fun _ _ ↦ by rw [p1VVal_layerFToP1Var]; simp
        have h0_ne0 : ∀ (l : P1Label) (hl0 : l.isPin = false) (hl : labelLayer l ≠ 0) v,
            p1AVal f (pA R (withPin := false) l hl0) v = 0 := fun l hl0 hl ↦
          p1AVal_layerFToP1Var_of_ne0 R x ⟨l, hl0⟩ hl
        have hzero_arrow : ∀ (l : P1Label0)
            (hbd : ∀ v, p1AVal f (p1LabelBoundary R (withPin := false) l.1) v = 0),
            (p1VarToCoord R i j (s + 1) (p1VarD f)).2 l = 0 := fun l hbd ↦ by
          have hd0 := p1AVal_d_eq_zero_of_v_and_bdry R f l (hV0 l.1) hbd
          change Hom2.ofLM _ ((evalV R (graphRaw R j) l.1.src).comp
            ((p1AVal (p1VarD f) (pA R (withPin := false) l.1 l.2)).comp
              (singleV R (graphRaw R i) l.1.tgt))) = 0
          rw [hd0, LinearMap.zero_comp, LinearMap.comp_zero, Hom2.ofLM_zero]
        have h0_iota1 : ∀ v, p1AVal f (aiota1 R) v = 0 := fun v ↦ by
          rw [p1AVal_layerFToP1Var_of_layer0 R x ⟨.iota1, rfl⟩ rfl v]
          have hx0 : x ⟨⟨.iota1, rfl⟩, rfl⟩ = 0 := by
            change (hom2SplitCod0Equiv R _ _ _ _ _ _).symm (0, 0) = 0; exact map_zero _
          rw [hx0, Hom2.toLM_zero, LinearMap.zero_apply, map_zero]
        have h0_rel6 : ∀ (k : Fin 3) v, p1AVal f (ar6 R k) v = 0 := fun k v ↦ by
          rw [p1AVal_layerFToP1Var_of_layer0 R x ⟨.rel6 k, rfl⟩ rfl v]
          have hx0 : x ⟨⟨.rel6 k, rfl⟩, rfl⟩ = 0 := rfl
          rw [hx0, Hom2.toLM_zero, LinearMap.zero_apply, map_zero]
        have h0_rel7_1 : ∀ v, p1AVal f (ar7_1 R) v = 0 := fun v ↦ by
          rw [p1AVal_layerFToP1Var_of_layer0 R x ⟨.rel7_1, rfl⟩ rfl v]
          have hx0 : x ⟨⟨.rel7_1, rfl⟩, rfl⟩ = 0 := rfl
          rw [hx0, Hom2.toLM_zero, LinearMap.zero_apply, map_zero]
        have h_abvR0 : ∀ (w : Fin 3) (k : Fin 4), (graphRaw R j).labelEnd (.abvR w k) = 0 := fun w k ↦
          graphRaw_labelEnd_eq_zero R j (.abvR w k) (fun h ↦ by dsimp [P1Label.deg] at h; omega)
            (fun _ ↦ by match j, hj with | 0, _ | 1, _ | 2, _ => fin_cases w <;> rfl)
        have h_qR0 : ∀ (w : Fin 2) (k : Fin 2), (graphRaw R j).labelEnd (.qR w k) = 0 := fun w k ↦
          graphRaw_labelEnd_eq_zero R j (.qR w k) (fun h ↦ by dsimp [P1Label.deg] at h; omega) (fun _ ↦ rfl)
        -- Helper: any path ending in `abvR` or `qR` acts as `0` on `f` (for `j ≤ 2`, since `abvR` and `qR` are `0` on `graphRaw R j`)
        have h0_mul_abvR : ∀ (p : pathAlgebra R (P1V false)) (w : Fin 3) (k : Fin 4) v,
            p1AVal f (p * pA R (withPin := false) (.abvR w k) rfl) v = 0 := fun p w k v ↦ by
          rw [p1AVal_mul_path, h0_ne0 (.abvR w k) rfl (labelLayer_abvR_ne_zero w k), zero_add,
            P1ZeroDiffRaw.action_pA, h_abvR0, LinearMap.zero_apply]
        have h0_mul_qR : ∀ (p : pathAlgebra R (P1V false)) (w : Fin 2) (k : Fin 2) v,
            p1AVal f (p * pA R (withPin := false) (.qR w k) rfl) v = 0 := fun p w k v ↦ by
          rw [p1AVal_mul_path, h0_ne0 (.qR w k) rfl (by simp [labelLayer]), zero_add,
            P1ZeroDiffRaw.action_pA, h_qR0, LinearMap.zero_apply]
        have h0_tele3 : ∀ (p : pathAlgebra R (P1V false)) v,
            p1AVal f (p * tele3 R (ab R) (abR R) (at_ R) (aq0 R) (aq0R R)) v = 0 := fun p ↦ by
          dsimp only [tele3]
          rw [mul_sub, mul_sub, mul_sub, mul_add, mul_add]
          have h1 : ∀ (k : Fin 4) (r' : Fin 3) (isX : Bool) v,
              p1AVal f (p * (abR R k * at_ R * aq0 R r' * pA R (withPin := false) (.kron 2 isX) rfl)) v = 0 := fun k r' isX ↦ by
            rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
            exact p1AVal_mul_zero_of_both R f
              (p1AVal_mul_zero_of_both R f
                (p1AVal_mul_zero_of_both R f (h0_mul_abvR p 1 k) (h0_ne0 .t rfl (by decide)))
                (h0_ne0 (.q 0 r') rfl (by simp [labelLayer])))
              (h0_ne0 (.kron 2 isX) rfl (by simp [labelLayer]))
          have h2 : ∀ (r' : Fin 3) (s' : Fin 2) v,
              p1AVal f (p * (xR R * ab R r' * at_ R * aq0R R s')) v = 0 := fun r' s' ↦ by
            rw [← mul_assoc]; exact h0_mul_qR _ 0 s'
          exact p1AVal_sub_zero R f
            (p1AVal_sub_zero R f
              (p1AVal_sub_zero R f (h1 0 0 true) (h1 3 2 false))
              (p1AVal_add_zero R f (h1 1 1 true) (h2 0 0)))
            (p1AVal_add_zero R f (h1 2 2 true) (h2 1 1))
        -- Zero on all non-layer-0 `g`-terms (`spa* * g`, `spb* * g`, `pb* * g`, `aMR * g`, `aNR * g`)
        have h0_g_right : ∀ (p : pathAlgebra R (P1V false)) (hp : ∀ v, p1AVal f p v = 0) v,
            p1AVal f (p * ag R) v = 0 := fun p hp ↦ p1AVal_mul_zero_of_both R f hp (h0_ne0 .g rfl (by decide))
        have h0_spa : ∀ v, p1AVal f (spa0 R) v = 0 ∧ p1AVal f (spa1 R) v = 0 ∧ p1AVal f (spa2 R) v = 0 := fun v ↦
          ⟨p1AVal_add_zero R f (p1AVal_mul_zero_of_both R f (h0_ne0 .h0 rfl (by decide)) (h0_ne0 (.abv 0 0) rfl (by decide)))
            (p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_ne0 (.kron 0 true) rfl (by simp [labelLayer]))
              (h0_ne0 .h1 rfl (by decide))) (h0_ne0 (.abvR 0 0) rfl (by decide))) v,
           p1AVal_add_zero R f (p1AVal_neg_zero R f (p1AVal_mul_zero_of_both R f (h0_ne0 .h0 rfl (by decide)) (h0_ne0 (.abv 0 1) rfl (by decide))))
            (p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_ne0 (.kron 0 true) rfl (by simp [labelLayer]))
              (h0_ne0 .h1 rfl (by decide))) (h0_ne0 (.abvR 0 1) rfl (by decide))) v,
           p1AVal_add_zero R f
            (p1AVal_add_zero R f (p1AVal_neg_zero R f (p1AVal_mul_zero_of_both R f (h0_ne0 .h0 rfl (by decide)) (h0_ne0 (.abv 0 2) rfl (by decide))))
              (p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_ne0 (.kron 0 true) rfl (by simp [labelLayer]))
                (h0_ne0 .h1 rfl (by decide))) (h0_ne0 (.abvR 0 2) rfl (by decide))))
            (p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_ne0 (.kron 0 false) rfl (by simp [labelLayer]))
              (h0_ne0 .h1 rfl (by decide))) (h0_ne0 (.abvR 0 3) rfl (by decide))) v⟩
        have h0_spb : ∀ v, p1AVal f (spb0 R) v = 0 ∧ p1AVal f (spb1 R) v = 0 ∧ p1AVal f (spb2 R) v = 0 := fun v ↦
          ⟨p1AVal_add_zero R f (p1AVal_mul_zero_of_both R f (h0_ne0 .h0 rfl (by decide)) (h0_ne0 (.abv 1 0) rfl (by decide)))
            (p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_ne0 (.kron 0 true) rfl (by simp [labelLayer]))
              (h0_ne0 .h1 rfl (by decide))) (h0_ne0 (.abvR 1 0) rfl (by decide))) v,
           p1AVal_add_zero R f (p1AVal_neg_zero R f (p1AVal_mul_zero_of_both R f (h0_ne0 .h0 rfl (by decide)) (h0_ne0 (.abv 1 1) rfl (by decide))))
            (p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_ne0 (.kron 0 true) rfl (by simp [labelLayer]))
              (h0_ne0 .h1 rfl (by decide))) (h0_ne0 (.abvR 1 1) rfl (by decide))) v,
           p1AVal_add_zero R f
            (p1AVal_add_zero R f (p1AVal_neg_zero R f (p1AVal_mul_zero_of_both R f (h0_ne0 .h0 rfl (by decide)) (h0_ne0 (.abv 1 2) rfl (by decide))))
              (p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_ne0 (.kron 0 true) rfl (by simp [labelLayer]))
                (h0_ne0 .h1 rfl (by decide))) (h0_ne0 (.abvR 1 2) rfl (by decide))))
            (p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_ne0 (.kron 0 false) rfl (by simp [labelLayer]))
              (h0_ne0 .h1 rfl (by decide))) (h0_ne0 (.abvR 1 3) rfl (by decide))) v⟩
        have h0_pb : ∀ v, p1AVal f (pb0 R) v = 0 ∧ p1AVal f (pb1 R) v = 0 := fun v ↦
          ⟨p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_ne0 .h1 rfl (by decide))
            (h0_ne0 (.kron 1 true) rfl (by simp [labelLayer]))) (h0_ne0 (.abv 1 0) rfl (by decide)) v,
           p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_ne0 .h1 rfl (by decide))
            (h0_ne0 (.kron 1 true) rfl (by simp [labelLayer]))) (h0_ne0 (.abv 1 1) rfl (by decide)) v⟩
        refine Prod.ext (funext fun h ↦ Prod.ext (funext fun k ↦ funext fun r ↦ ?_) (funext fun k ↦ funext fun r ↦ ?_))
          (Prod.ext
            (funext fun h ↦ Prod.ext (funext fun k ↦ funext fun r ↦ ?_) (Prod.ext (funext fun k ↦ funext fun r ↦ ?_)
              (Prod.ext (funext fun k ↦ funext fun r ↦ ?_) (funext fun t ↦ funext fun r ↦ ?_))))
            (funext fun h ↦ Prod.ext (funext fun k ↦ funext fun r ↦ ?_) (Prod.ext (funext fun t ↦ funext fun r ↦ ?_) (funext fun t ↦ funext fun r ↦ ?_))))
        · -- `iota00_P`
          change hom2FromP0Equiv R i (r1Dim0_2 j) 0 (s + 1)
            (hom2CastB1 R hg1_2 (hom2SplitCod0Equiv R _ _ _ _ _ _ ((p1VarToCoord R i j (s + 1) (p1VarD f)).2 ⟨.iota00, rfl⟩)).2) _ r k = 0
          rw [hzero_arrow ⟨.iota00, rfl⟩ (fun v ↦ p1AVal_zero_path R f v), map_zero, Prod.snd_zero, map_zero, map_zero]; rfl
        · -- `iota01_P`
          change hom2FromP0Equiv R i (r1Dim0_2 j) 0 (s + 1)
            (hom2CastB1 R hg1_2 (hom2SplitCod0Equiv R _ _ _ _ _ _ ((p1VarToCoord R i j (s + 1) (p1VarD f)).2 ⟨.iota01, rfl⟩)).2) _ r k = 0
          rw [hzero_arrow ⟨.iota01, rfl⟩ (fun v ↦ p1AVal_zero_path R f v), map_zero, Prod.snd_zero, map_zero, map_zero]; rfl
        · -- `iotaR0_P` at `s = q`
          have hs : s = q := by have := h.down; omega
          subst hs
          have hstep := p1VarD_coord_p0_deg0 R f ⟨.iotaR0, rfl⟩ rfl (hV0 .iotaR0) (by dsimp [P1Label.deg]; omega) r
            ⟨k.1, by simp [graphDim0]; omega⟩
          change hom2FromP0Equiv R i (r1Dim0_3 j) (-1) (q + 1)
            (hom2CastB1 R hg1_3 (hom2SplitCod0Equiv R (graphDim0 i 0) (graphDim1 i 0) (r1Dim0_3 j) 4 (graphDim1 j 3) (-1 + (q + 1 - 1))
              ((p1VarToCoord R i j (q + 1) (p1VarD f)).2 ⟨.iotaR0, rfl⟩)).2) ⟨by omega⟩ r k =
            (d0 (fun k r ↦ hom2FromP0Equiv R i (r1Dim0_2 j) 0 q (hom2CastB1 R hg1_2 a.1.1) ⟨by omega⟩ r k,
                 fun k r ↦ hom2FromP0Equiv R i (r1Dim0_2 j) 0 q (hom2CastB1 R hg1_2 a.1.2) ⟨by omega⟩ r k)).1 k r
          rw [hom2FromP0Equiv_split_P R hg1_3, hstep]; simp only [q, ↓reduceIte, neg_one_mul]
          dsimp only [p1LabelBoundary, d0, mkLM, mkLM', LinearMap.coe_mk, AddHom.coe_mk]
          congr 1
          rw [p1AVal_sub_path, Pi.sub_apply, Prod.fst_sub, Pi.sub_apply]
          have hmul : ∀ (is00 isX : Bool),
              (p1AVal f (pA R (withPin := false) (if is00 then .iota00 else .iota01) (by cases is00 <;> rfl) *
                  pA R (withPin := false) (.kron 1 isX) rfl) (pSrcVec0 R i r) 3).1
                ⟨k.1, by simp [graphDim0]; omega⟩ =
              (if isX then (if hk : k.1 < r1Dim0_2 j then hom2FromP0Equiv R i (r1Dim0_2 j) 0 q
                  (hom2CastB1 R hg1_2 (if is00 then a.1.1 else a.1.2)) ⟨by omega⟩ r ⟨k.1, hk⟩ else 0)
               else (if hk : 0 < k.1 then hom2FromP0Equiv R i (r1Dim0_2 j) 0 q
                  (hom2CastB1 R hg1_2 (if is00 then a.1.1 else a.1.2)) ⟨by omega⟩ r ⟨k.1 - 1, by omega⟩ else 0)) := by
            intro is00 isX
            cases is00
            · simp only [Bool.false_eq_true, ↓reduceIte]
              rw [p1AVal_mul_path, h0_ne0 (.kron 1 isX) rfl (by simp [labelLayer]), zero_add, P1ZeroDiffRaw.action_pA,
                p1AVal_layerFToP1Var_of_layer0 R x ⟨.iota01, rfl⟩ rfl]
              have hcomp : x ⟨⟨.iota01, rfl⟩, rfl⟩ = (hom2SplitCod0Equiv R _ _ _ _ _ _).symm (0, a.1.2) := rfl
              rw [hcomp, hom2SplitCod0Equiv_symm_snd_toLM_of_b1_zero R hg1_2,
                hom2FromP0Equiv_toLM R (hom2CastB1 R hg1_2 a.1.2) (by omega : q = pSrcQ i - 0) r,
                graphRaw_kron1_on_P_le2 R j hj isX]
              cases isX <;>
                simp only [finAddSplitEquiv, k.2, polyMulX, polyMulY, mkLM, mkLM', LinearEquiv.coe_mk,
                  LinearEquiv.coe_symm_mk, Equiv.coe_fn_mk, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceDIte, ↓reduceIte,
                  Bool.false_eq_true, Fin.val_cast, Fin.lt_def, Fin.val_zero, Function.comp_apply]
            · simp only [↓reduceIte]
              rw [p1AVal_mul_path, h0_ne0 (.kron 1 isX) rfl (by simp [labelLayer]), zero_add, P1ZeroDiffRaw.action_pA,
                p1AVal_layerFToP1Var_of_layer0 R x ⟨.iota00, rfl⟩ rfl]
              have hcomp : x ⟨⟨.iota00, rfl⟩, rfl⟩ = (hom2SplitCod0Equiv R _ _ _ _ _ _).symm (0, a.1.1) := rfl
              rw [hcomp, hom2SplitCod0Equiv_symm_snd_toLM_of_b1_zero R hg1_2,
                hom2FromP0Equiv_toLM R (hom2CastB1 R hg1_2 a.1.1) (by omega : q = pSrcQ i - 0) r,
                graphRaw_kron1_on_P_le2 R j hj isX]
              cases isX <;>
                simp only [finAddSplitEquiv, k.2, polyMulX, polyMulY, mkLM, mkLM', LinearEquiv.coe_mk,
                  LinearEquiv.coe_symm_mk, Equiv.coe_fn_mk, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceDIte, ↓reduceIte,
                  Bool.false_eq_true, Fin.val_cast, Fin.lt_def, Fin.val_zero, Function.comp_apply]
          have h1 := hmul true true
          have h2 := hmul false false
          simp only [↓reduceIte, Bool.false_eq_true] at h1 h2
          change ((p1AVal f (aiota00 R * xR R)) (pSrcVec0 R i r) 3).1 ⟨k.1, by simp [graphDim0]; omega⟩ -
            ((p1AVal f (aiota01 R * yR R)) (pSrcVec0 R i r) 3).1 ⟨k.1, by simp [graphDim0]; omega⟩ = _
          rw [h1, h2]
        · -- `iotaRX_P` at `s = q`
          have hs : s = q := by have := h.down; omega
          subst hs
          have hstep := p1VarD_coord_p0_deg0 R f ⟨.iotaRX, rfl⟩ rfl (hV0 .iotaRX) (by dsimp [P1Label.deg]; omega) r
            ⟨k.1, by simp [graphDim0]; omega⟩
          change hom2FromP0Equiv R i (r1Dim0_3 j) (-1) (q + 1)
            (hom2CastB1 R hg1_3 (hom2SplitCod0Equiv R (graphDim0 i 0) (graphDim1 i 0) (r1Dim0_3 j) 4 (graphDim1 j 3) (-1 + (q + 1 - 1))
              ((p1VarToCoord R i j (q + 1) (p1VarD f)).2 ⟨.iotaRX, rfl⟩)).2) ⟨by omega⟩ r k =
            (d0 (fun k r ↦ hom2FromP0Equiv R i (r1Dim0_2 j) 0 q (hom2CastB1 R hg1_2 a.1.1) ⟨by omega⟩ r k,
                 fun k r ↦ hom2FromP0Equiv R i (r1Dim0_2 j) 0 q (hom2CastB1 R hg1_2 a.1.2) ⟨by omega⟩ r k)).2.1 k r
          rw [hom2FromP0Equiv_split_P R hg1_3, hstep]; simp only [q, ↓reduceIte, neg_one_mul]
          dsimp only [p1LabelBoundary, d0, mkLM, mkLM', LinearMap.coe_mk, AddHom.coe_mk]; congr 1
          rw [p1AVal_sub_path, p1AVal_mul_zero_of_both R f (h0_ne0 (.kron 0 true) rfl (by simp [labelLayer])) h0_iota1, sub_zero,
            p1AVal_mul_path, h0_ne0 (.kron 1 true) rfl (by simp [labelLayer]), zero_add, P1ZeroDiffRaw.action_pA,
            p1AVal_layerFToP1Var_of_layer0 R x ⟨.iota01, rfl⟩ rfl]
          have hcomp : x ⟨⟨.iota01, rfl⟩, rfl⟩ = (hom2SplitCod0Equiv R _ _ _ _ _ _).symm (0, a.1.2) := rfl
          rw [hcomp, hom2SplitCod0Equiv_symm_snd_toLM_of_b1_zero R hg1_2,
            hom2FromP0Equiv_toLM R (hom2CastB1 R hg1_2 a.1.2) (by omega : q = pSrcQ i - 0) r,
            graphRaw_kron1_on_P_le2 R j hj true]
          simp only [finAddSplitEquiv, k.2, polyMulX, mkLM, mkLM', LinearEquiv.coe_mk, LinearEquiv.coe_symm_mk,
            Equiv.coe_fn_mk, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceDIte, Fin.val_cast, Function.comp_apply]
          rfl
        · -- `iotaRY_P` at `s = q`
          have hs : s = q := by have := h.down; omega
          subst hs
          have hstep := p1VarD_coord_p0_deg0 R f ⟨.iotaRY, rfl⟩ rfl (hV0 .iotaRY) (by dsimp [P1Label.deg]; omega) r
            ⟨k.1, by simp [graphDim0]; omega⟩
          change hom2FromP0Equiv R i (r1Dim0_3 j) (-1) (q + 1)
            (hom2CastB1 R hg1_3 (hom2SplitCod0Equiv R (graphDim0 i 0) (graphDim1 i 0) (r1Dim0_3 j) 4 (graphDim1 j 3) (-1 + (q + 1 - 1))
              ((p1VarToCoord R i j (q + 1) (p1VarD f)).2 ⟨.iotaRY, rfl⟩)).2) ⟨by omega⟩ r k =
            (d0 (fun k r ↦ hom2FromP0Equiv R i (r1Dim0_2 j) 0 q (hom2CastB1 R hg1_2 a.1.1) ⟨by omega⟩ r k,
                 fun k r ↦ hom2FromP0Equiv R i (r1Dim0_2 j) 0 q (hom2CastB1 R hg1_2 a.1.2) ⟨by omega⟩ r k)).2.2.1 k r
          rw [hom2FromP0Equiv_split_P R hg1_3, hstep]; simp only [q, ↓reduceIte, neg_one_mul]
          dsimp only [p1LabelBoundary, d0, mkLM, mkLM', LinearMap.coe_mk, AddHom.coe_mk]; congr 1
          rw [p1AVal_sub_path, p1AVal_mul_zero_of_both R f (h0_ne0 (.kron 0 false) rfl (by simp [labelLayer])) h0_iota1, sub_zero,
            p1AVal_mul_path, h0_ne0 (.kron 1 false) rfl (by simp [labelLayer]), zero_add, P1ZeroDiffRaw.action_pA,
            p1AVal_layerFToP1Var_of_layer0 R x ⟨.iota00, rfl⟩ rfl]
          have hcomp : x ⟨⟨.iota00, rfl⟩, rfl⟩ = (hom2SplitCod0Equiv R _ _ _ _ _ _).symm (0, a.1.1) := rfl
          rw [hcomp, hom2SplitCod0Equiv_symm_snd_toLM_of_b1_zero R hg1_2,
            hom2FromP0Equiv_toLM R (hom2CastB1 R hg1_2 a.1.1) (by omega : q = pSrcQ i - 0) r,
            graphRaw_kron1_on_P_le2 R j hj false]
          simp only [finAddSplitEquiv, k.2, polyMulY, mkLM, mkLM', LinearEquiv.coe_mk, LinearEquiv.coe_symm_mk,
            Equiv.coe_fn_mk, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceDIte, Fin.val_cast, Fin.lt_def, Fin.val_zero,
            Function.comp_apply]
          rfl
        · -- `rel7_0 t` at `s = q`
          have hs : s = q := by have := h.down; omega
          subst hs
          have hstep := hom2FromP0Equiv_p1VarD R f ⟨.rel7_0, rfl⟩ rfl rfl (hV0 .rel7_0)
            (by dsimp [P1Label.deg]; omega) r t
          change hom2FromP0Equiv R i (j + 3) (-1) (q + 1) ((p1VarToCoord R i j (q + 1) (p1VarD f)).2 ⟨.rel7_0, rfl⟩) _ r t =
            (d0 (fun k r ↦ hom2FromP0Equiv R i (r1Dim0_2 j) 0 q (hom2CastB1 R hg1_2 a.1.1) ⟨by omega⟩ r k,
                 fun k r ↦ hom2FromP0Equiv R i (r1Dim0_2 j) 0 q (hom2CastB1 R hg1_2 a.1.2) ⟨by omega⟩ r k)).2.2.2 t r
          rw [hstep]; simp only [q, ↓reduceIte, neg_one_mul]
          dsimp only [p1LabelBoundary, d0, mkLM, mkLM', LinearMap.coe_mk, AddHom.coe_mk]
          rw [p1AVal_add_path,
            p1AVal_mul_zero_of_both R f
              (h0_g_right _ (p1AVal_mul_zero_of_both R f (h0_ne0 (.kron 0 true) rfl (by simp [labelLayer])) (fun v ↦ (h0_pb v).1)))
              (h0_ne0 (.q 1 1) rfl (by decide)),
            add_zero]
          have hdot0 : ∀ v, p1AVal f (dot3 R (ab R) (at_ R) (aq0 R)) v = 0 := by
            dsimp only [dot3]
            refine p1AVal_add_zero R f (p1AVal_add_zero R f ?_ ?_) ?_
            all_goals
              exact p1AVal_mul_zero_of_both R f
                (p1AVal_mul_zero_of_both R f (h0_ne0 (.abv 1 _) rfl (by decide)) (h0_ne0 .t rfl (by decide)))
                (h0_ne0 (.q 0 _) rfl (by decide))
          rw [p1AVal_mul_path, hdot0, zero_add, p1AVal_mul_path, h0_ne0 (.kron 1 true) rfl (by simp [labelLayer]),
            zero_add, P1ZeroDiffRaw.action_pA, p1AVal_layerFToP1Var_of_layer0 R x ⟨.iota00, rfl⟩ rfl]
          have hcomp : x ⟨⟨.iota00, rfl⟩, rfl⟩ = (hom2SplitCod0Equiv R _ _ _ _ _ _).symm (0, a.1.1) := rfl
          rw [hcomp, hom2SplitCod0Equiv_symm_snd_toLM_of_b1_zero R hg1_2,
            hom2FromP0Equiv_toLM R (hom2CastB1 R hg1_2 a.1.1) (by omega : q = pSrcQ i - 0) r]
          have hstepX : (graphRaw R j).labelEnd (.kron 1 true)
              (singleV R (graphRaw R j) 2
                ((finAddSplitEquiv R (r1Dim0_2 j) 3).symm (hom2FromP0Equiv R i (r1Dim0_2 j) 0 q (hom2CastB1 R hg1_2 a.1.1) ⟨by omega⟩ r, 0), 0)) =
              singleV R (graphRaw R j) 3
                ((finAddSplitEquiv R (r1Dim0_3 j) 4).symm
                  (polyMulX R (r1Dim0_2 j) (hom2FromP0Equiv R i (r1Dim0_2 j) 0 q (hom2CastB1 R hg1_2 a.1.1) ⟨by omega⟩ r) ∘
                    Fin.cast (by omega), 0), 0) := by
            funext w; by_cases hw : w = 3
            · subst hw; rw [singleV_apply_self]; exact graphRaw_kron1_on_P_le2 R j hj true _
            · rw [(graphRaw R j).labelEnd_apply_ne hw, singleV_apply_ne R (graphRaw R j) hw]
          rw [hstepX, graphRaw_dot3_on_P_le2 R j hj _ t]
          obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
          all_goals (fin_cases t <;> (simp [r1Dim0_2, polyMulX, mkLM, mkLM']; try rfl))
        · -- `rel6S k` at `s = q + 1`
          have hs : s = q + 1 := by have := h.down; omega
          subst hs
          have hstep := hom2FromP0Equiv_p1VarD R f ⟨.rel6S k, rfl⟩ rfl rfl (hV0 (.rel6S k))
            (by dsimp [P1Label.deg]; omega) r 0
          change hom2FromP0Equiv R i 1 (-2) (q + 1 + 1) ((p1VarToCoord R i j (q + 1 + 1) (p1VarD f)).2 ⟨.rel6S k, rfl⟩) _ r 0 =
            (d1 (fun k r ↦ hom2FromP0Equiv R i (r1Dim0_3 j) (-1) (q + 1) (hom2CastB1 R hg1_3 a.2.1.1) ⟨by omega⟩ r k,
                 fun k r ↦ hom2FromP0Equiv R i (r1Dim0_3 j) (-1) (q + 1) (hom2CastB1 R hg1_3 a.2.1.2.1) ⟨by omega⟩ r k,
                 fun k r ↦ hom2FromP0Equiv R i (r1Dim0_3 j) (-1) (q + 1) (hom2CastB1 R hg1_3 a.2.1.2.2) ⟨by omega⟩ r k,
                 fun t r ↦ hom2FromP0Equiv R i (j + 3) (-1) (q + 1) a.2.2.2.1 ⟨by omega⟩ r t)).1 k r
          rw [hstep]
          have hne : ¬ (q + 1 = pSrcQ i) := by omega
          simp only [hne, q, ↓reduceIte, one_mul]
          have hr6_0 : ∀ (isX : Bool) (c : Fin 3) v,
              p1AVal f (pA R (withPin := false) (.kron 0 isX) rfl * ar6 R c) v = 0 := fun isX c ↦
            p1AVal_mul_zero_of_both R f (h0_ne0 (.kron 0 isX) rfl (by simp [labelLayer])) (h0_rel6 c)
          have haR_0 : ∀ (l : P1Label) (hl0 : l.isPin = false) (c : Fin 4) v,
              p1AVal f (pA R (withPin := false) l hl0 * (aaR R c - avR R c) * at_ R) v = 0 := fun l hl0 c ↦ by
            rw [mul_sub, sub_mul]
            exact p1AVal_sub_zero R f
              (p1AVal_mul_zero_of_both R f (h0_mul_abvR _ 0 c) (h0_ne0 .t rfl (by decide)))
              (p1AVal_mul_zero_of_both R f (h0_mul_abvR _ 2 c) (h0_ne0 .t rfl (by decide)))
          have hatR : ∀ (w : Fin 3) (c : Fin 3),
              (p1AVal f (pA R (withPin := false) (match w with | 0 => .iotaR0 | 1 => .iotaRX | 2 => .iotaRY) (by fin_cases w <;> rfl) *
                  (aa R c - av R c) * at_ R) (pSrcVec0 R i r) 5).1 0 =
              if hc : c.1 < r1Dim0_3 j then
                hom2FromP0Equiv R i (r1Dim0_3 j) (-1) (q + 1)
                  (hom2CastB1 R hg1_3 (match w with | 0 => a.2.1.1 | 1 => a.2.1.2.1 | 2 => a.2.1.2.2)) ⟨by omega⟩ r ⟨c.1, hc⟩
              else 0 := by
            intro w c
            fin_cases w
            · rw [p1AVal_mul_path, h0_ne0 .t rfl (by decide), zero_add, P1ZeroDiffRaw.action_pA,
                mul_sub, p1AVal_sub_path,
                p1AVal_mul_path, h0_ne0 (.abv 0 c) rfl (by simp [labelLayer]), zero_add, P1ZeroDiffRaw.action_pA,
                p1AVal_mul_path, h0_ne0 (.abv 2 c) rfl (by simp [labelLayer]), zero_add,
                P1ZeroDiffRaw.action_pA, graphRaw_act_zero_of_zeroLabel R j (.abv 2 c) rfl, LinearMap.zero_apply,
                sub_zero, p1AVal_layerFToP1Var_of_layer0 R x ⟨.iotaR0, rfl⟩ rfl]
              have hcomp : x ⟨⟨.iotaR0, rfl⟩, rfl⟩ = (hom2SplitCod0Equiv R _ _ _ _ _ _).symm (0, a.2.1.1) := rfl
              rw [hcomp, hom2SplitCod0Equiv_symm_snd_toLM_of_b1_zero R hg1_3,
                hom2FromP0Equiv_toLM R (hom2CastB1 R hg1_3 a.2.1.1) (by omega : q + 1 = pSrcQ i - (-1)) r]
              exact graphRaw_a_t_on_P_le2 R j hj c _
            · rw [p1AVal_mul_path, h0_ne0 .t rfl (by decide), zero_add, P1ZeroDiffRaw.action_pA,
                mul_sub, p1AVal_sub_path,
                p1AVal_mul_path, h0_ne0 (.abv 0 c) rfl (by simp [labelLayer]), zero_add, P1ZeroDiffRaw.action_pA,
                p1AVal_mul_path, h0_ne0 (.abv 2 c) rfl (by simp [labelLayer]), zero_add,
                P1ZeroDiffRaw.action_pA, graphRaw_act_zero_of_zeroLabel R j (.abv 2 c) rfl, LinearMap.zero_apply,
                sub_zero, p1AVal_layerFToP1Var_of_layer0 R x ⟨.iotaRX, rfl⟩ rfl]
              have hcomp : x ⟨⟨.iotaRX, rfl⟩, rfl⟩ = (hom2SplitCod0Equiv R _ _ _ _ _ _).symm (0, a.2.1.2.1) := rfl
              rw [hcomp, hom2SplitCod0Equiv_symm_snd_toLM_of_b1_zero R hg1_3,
                hom2FromP0Equiv_toLM R (hom2CastB1 R hg1_3 a.2.1.2.1) (by omega : q + 1 = pSrcQ i - (-1)) r]
              exact graphRaw_a_t_on_P_le2 R j hj c _
            · rw [p1AVal_mul_path, h0_ne0 .t rfl (by decide), zero_add, P1ZeroDiffRaw.action_pA,
                mul_sub, p1AVal_sub_path,
                p1AVal_mul_path, h0_ne0 (.abv 0 c) rfl (by simp [labelLayer]), zero_add, P1ZeroDiffRaw.action_pA,
                p1AVal_mul_path, h0_ne0 (.abv 2 c) rfl (by simp [labelLayer]), zero_add,
                P1ZeroDiffRaw.action_pA, graphRaw_act_zero_of_zeroLabel R j (.abv 2 c) rfl, LinearMap.zero_apply,
                sub_zero, p1AVal_layerFToP1Var_of_layer0 R x ⟨.iotaRY, rfl⟩ rfl]
              have hcomp : x ⟨⟨.iotaRY, rfl⟩, rfl⟩ = (hom2SplitCod0Equiv R _ _ _ _ _ _).symm (0, a.2.1.2.2) := rfl
              rw [hcomp, hom2SplitCod0Equiv_symm_snd_toLM_of_b1_zero R hg1_3,
                hom2FromP0Equiv_toLM R (hom2CastB1 R hg1_3 a.2.1.2.2) (by omega : q + 1 = pSrcQ i - (-1)) r]
              exact graphRaw_a_t_on_P_le2 R j hj c _
          have h0lt : 0 < r1Dim0_3 j := by omega
          fin_cases k
          · dsimp only [p1LabelBoundary, d1, mkLM, mkLM', LinearMap.coe_mk, AddHom.coe_mk]
            rw [p1AVal_sub_path, hr6_0 false 0, zero_sub, p1AVal_sub_path, h0_g_right _ (fun v ↦ (h0_spa v).1),
              sub_zero, p1AVal_add_path, haR_0 .iota00 rfl 0, add_zero, p1AVal_neg_path, neg_neg]
            have h := hatR 2 0; simp only [Fin.val_zero, h0lt, ↓reduceDIte] at h; exact h
          · dsimp only [p1LabelBoundary, d1, mkLM, mkLM', LinearMap.coe_mk, AddHom.coe_mk]
            rw [p1AVal_sub_path, hr6_0 false 1, zero_sub, p1AVal_add_path,
              h0_g_right _ (h0_ne0 (.mnR 0 false) rfl (by decide)), add_zero, p1AVal_add_path,
              haR_0 .iota01 rfl 0, add_zero, p1AVal_add_path, p1AVal_sub_path, haR_0 .iota00 rfl 1, sub_zero,
              p1AVal_neg_path]
            change -(-(p1AVal f (aiotaRY R * (aa R 1 - av R 1) * at_ R) (pSrcVec0 R i r) 5).1 0 +
              (p1AVal f (aiotaR0 R * (aa R 0 - av R 0) * at_ R) (pSrcVec0 R i r) 5).1 0) = _
            rw [hatR 2 1, hatR 0 0]; simp only [Fin.val_zero, Fin.val_one, h0lt, ↓reduceDIte]; norm_num; abel
          · dsimp only [p1LabelBoundary, d1, mkLM, mkLM', LinearMap.coe_mk, AddHom.coe_mk]
            rw [p1AVal_sub_path, hr6_0 true 1, zero_sub, p1AVal_add_path,
              h0_g_right _ (h0_ne0 (.mnR 0 true) rfl (by decide)), add_zero, p1AVal_add_path,
              haR_0 .iota00 rfl 3, add_zero, p1AVal_sub_path, p1AVal_add_path, haR_0 .iota01 rfl 2, add_zero,
              p1AVal_neg_path]
            change -(-(p1AVal f (aiotaRX R * (aa R 1 - av R 1) * at_ R) (pSrcVec0 R i r) 5).1 0 -
              (p1AVal f (aiotaR0 R * (aa R 2 - av R 2) * at_ R) (pSrcVec0 R i r) 5).1 0) = _
            rw [hatR 1 1, hatR 0 2]; simp only [Fin.val_one, Fin.val_two]; norm_num; abel
          · dsimp only [p1LabelBoundary, d1, mkLM, mkLM', LinearMap.coe_mk, AddHom.coe_mk]
            rw [p1AVal_sub_path, hr6_0 true 2, zero_sub, p1AVal_sub_path,
              h0_g_right _ (fun v ↦ (h0_spa v).2.2), sub_zero, p1AVal_add_path, haR_0 .iota01 rfl 3, add_zero,
              p1AVal_neg_path, neg_neg]
            exact hatR 1 2
          · dsimp only [p1LabelBoundary, d1, mkLM, mkLM', LinearMap.coe_mk, AddHom.coe_mk]
            rw [p1AVal_sub_path, p1AVal_sub_zero R f (hr6_0 true 0) (hr6_0 false 2), zero_sub,
              p1AVal_sub_path, h0_g_right _ (fun v ↦ (h0_spa v).2.1), sub_zero, p1AVal_add_path,
              haR_0 .iota00 rfl 2, add_zero, p1AVal_sub_path, p1AVal_add_path, haR_0 .iota01 rfl 1, add_zero,
              p1AVal_add_path, p1AVal_neg_path]
            change -((-(p1AVal f (aiotaRX R * (aa R 0 - av R 0) * at_ R) (pSrcVec0 R i r) 5).1 0 +
              (p1AVal f (aiotaRY R * (aa R 2 - av R 2) * at_ R) (pSrcVec0 R i r) 5).1 0) -
              (p1AVal f (aiotaR0 R * (aa R 1 - av R 1) * at_ R) (pSrcVec0 R i r) 5).1 0) = _
            rw [hatR 1 0, hatR 2 2, hatR 0 1]; simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h0lt, ↓reduceDIte]; norm_num; abel
        · -- `rel7S true t` at `s = q + 1`
          have hs : s = q + 1 := by have := h.down; omega
          subst hs
          have hstep := hom2FromP0Equiv_p1VarD R f ⟨.rel7S true, rfl⟩ rfl rfl (hV0 (.rel7S true))
            (by dsimp [P1Label.deg]; omega) r t
          change hom2FromP0Equiv R i (j + 4) (-2) (q + 1 + 1) ((p1VarToCoord R i j (q + 1 + 1) (p1VarD f)).2 ⟨.rel7S true, rfl⟩) _ r t =
            (d1 (fun k r ↦ hom2FromP0Equiv R i (r1Dim0_3 j) (-1) (q + 1) (hom2CastB1 R hg1_3 a.2.1.1) ⟨by omega⟩ r k,
                 fun k r ↦ hom2FromP0Equiv R i (r1Dim0_3 j) (-1) (q + 1) (hom2CastB1 R hg1_3 a.2.1.2.1) ⟨by omega⟩ r k,
                 fun k r ↦ hom2FromP0Equiv R i (r1Dim0_3 j) (-1) (q + 1) (hom2CastB1 R hg1_3 a.2.1.2.2) ⟨by omega⟩ r k,
                 fun t r ↦ hom2FromP0Equiv R i (j + 3) (-1) (q + 1) a.2.2.2.1 ⟨by omega⟩ r t)).2.1 t r
          rw [hstep]
          have hne : ¬ (q + 1 = pSrcQ i) := by omega
          simp only [hne, q, ↓reduceIte, one_mul]
          dsimp only [p1LabelBoundary, d1, mkLM, mkLM', LinearMap.coe_mk, AddHom.coe_mk]
          have htail0 : ∀ v, p1AVal f (-(xP R * pb0 R * ag R * aq1R R 0) +
              aNR R true * ag R * aq1 R 1 * yQ R - spb2 R * ag R * aq1 R 2 * yQ R) v = 0 :=
            p1AVal_sub_zero R f
              (p1AVal_add_zero R f
                (p1AVal_neg_zero R f (p1AVal_mul_zero_of_both R f
                  (h0_g_right _ (p1AVal_mul_zero_of_both R f (h0_ne0 (.kron 0 true) rfl (by simp [labelLayer])) (fun v ↦ (h0_pb v).1)))
                  (h0_ne0 (.qR 1 0) rfl (by decide))))
                (p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_g_right _ (h0_ne0 (.mnR 1 true) rfl (by decide)))
                  (h0_ne0 (.q 1 1) rfl (by decide))) (h0_ne0 (.kron 2 false) rfl (by simp [labelLayer]))))
              (p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_g_right _ (fun v ↦ (h0_spb v).2.2))
                (h0_ne0 (.q 1 2) rfl (by decide))) (h0_ne0 (.kron 2 false) rfl (by simp [labelLayer])))
          rw [p1AVal_sub_path, p1AVal_sub_path,
            p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_ne0 (.kron 0 true) rfl (by simp [labelLayer])) h0_rel7_1)
              (h0_ne0 (.kron 2 false) rfl (by simp [labelLayer])),
            sub_zero, p1AVal_add_path, htail0, add_zero, p1AVal_add_path, p1AVal_add_path,
            h0_tele3 (aiota01 R), add_zero]
          have hr7_x : (p1AVal f (ar7_0 R * xQ R) (pSrcVec0 R i r) 7).1 t =
              if h : t.1 < j + 3 then hom2FromP0Equiv R i (j + 3) (-1) (q + 1) a.2.2.2.1 ⟨by omega⟩ r ⟨t.1, h⟩ else 0 := by
            rw [p1AVal_mul_path, h0_ne0 (.kron 2 true) rfl (by simp [labelLayer]), zero_add, P1ZeroDiffRaw.action_pA,
              p1AVal_layerFToP1Var_of_layer0 R x ⟨.rel7_0, rfl⟩ rfl]
            have hcomp : x ⟨⟨.rel7_0, rfl⟩, rfl⟩ = a.2.2.2.1 := rfl
            rw [hcomp, hom2FromP0Equiv_toLM R a.2.2.2.1 (by omega : q + 1 = pSrcQ i - (-1)) r, graphRaw_kron2_on_6]
            simp [polyMulX, mkLM, mkLM']
          have hdotQ : ∀ (w : Fin 3) (isX : Bool),
              (p1AVal f (pA R (withPin := false) (match w with | 0 => .iotaR0 | 1 => .iotaRX | 2 => .iotaRY) (by fin_cases w <;> rfl) *
                  dot3 R (ab R) (at_ R) (aq0 R) * pA R (withPin := false) (.kron 2 isX) rfl) (pSrcVec0 R i r) 7).1 t =
              if isX then
                (if h : 2 * j ≤ t.1 ∧ t.1 < j + 3 then
                  -(hom2FromP0Equiv R i (r1Dim0_3 j) (-1) (q + 1)
                    (hom2CastB1 R hg1_3 (match w with | 0 => a.2.1.1 | 1 => a.2.1.2.1 | 2 => a.2.1.2.2)) ⟨by omega⟩ r ⟨t.1 - 2 * j, by omega⟩)
                 else 0)
              else
                (if h : 2 * j + 1 ≤ t.1 ∧ t.1 < j + 4 then
                  -(hom2FromP0Equiv R i (r1Dim0_3 j) (-1) (q + 1)
                    (hom2CastB1 R hg1_3 (match w with | 0 => a.2.1.1 | 1 => a.2.1.2.1 | 2 => a.2.1.2.2)) ⟨by omega⟩ r ⟨t.1 - (2 * j + 1), by omega⟩)
                 else 0) := by
            intro w isX
            have hdot0 : ∀ v, p1AVal f (dot3 R (ab R) (at_ R) (aq0 R)) v = 0 := by
              dsimp only [dot3]
              refine p1AVal_add_zero R f (p1AVal_add_zero R f ?_ ?_) ?_
              all_goals
                exact p1AVal_mul_zero_of_both R f
                  (p1AVal_mul_zero_of_both R f (h0_ne0 (.abv 1 _) rfl (by decide)) (h0_ne0 .t rfl (by decide)))
                  (h0_ne0 (.q 0 _) rfl (by decide))
            have hcomp_val : p1AVal f (pA R (withPin := false) (match w with | 0 => .iotaR0 | 1 => .iotaRX | 2 => .iotaRY)
                  (by fin_cases w <;> rfl)) (pSrcVec0 R i r) =
                singleV R (graphRaw R j) 3 ((finAddSplitEquiv R (r1Dim0_3 j) 4).symm
                  (hom2FromP0Equiv R i (r1Dim0_3 j) (-1) (q + 1)
                    (hom2CastB1 R hg1_3 (match w with | 0 => a.2.1.1 | 1 => a.2.1.2.1 | 2 => a.2.1.2.2)) ⟨by omega⟩ r, 0), 0) := by
              fin_cases w
              · rw [p1AVal_layerFToP1Var_of_layer0 R x ⟨.iotaR0, rfl⟩ rfl]
                have hcomp : x ⟨⟨.iotaR0, rfl⟩, rfl⟩ = (hom2SplitCod0Equiv R _ _ _ _ _ _).symm (0, a.2.1.1) := rfl
                rw [hcomp, hom2SplitCod0Equiv_symm_snd_toLM_of_b1_zero R hg1_3,
                  hom2FromP0Equiv_toLM R (hom2CastB1 R hg1_3 a.2.1.1) (by omega : q + 1 = pSrcQ i - (-1)) r]
              · rw [p1AVal_layerFToP1Var_of_layer0 R x ⟨.iotaRX, rfl⟩ rfl]
                have hcomp : x ⟨⟨.iotaRX, rfl⟩, rfl⟩ = (hom2SplitCod0Equiv R _ _ _ _ _ _).symm (0, a.2.1.2.1) := rfl
                rw [hcomp, hom2SplitCod0Equiv_symm_snd_toLM_of_b1_zero R hg1_3,
                  hom2FromP0Equiv_toLM R (hom2CastB1 R hg1_3 a.2.1.2.1) (by omega : q + 1 = pSrcQ i - (-1)) r]
              · rw [p1AVal_layerFToP1Var_of_layer0 R x ⟨.iotaRY, rfl⟩ rfl]
                have hcomp : x ⟨⟨.iotaRY, rfl⟩, rfl⟩ = (hom2SplitCod0Equiv R _ _ _ _ _ _).symm (0, a.2.1.2.2) := rfl
                rw [hcomp, hom2SplitCod0Equiv_symm_snd_toLM_of_b1_zero R hg1_3,
                  hom2FromP0Equiv_toLM R (hom2CastB1 R hg1_3 a.2.1.2.2) (by omega : q + 1 = pSrcQ i - (-1)) r]
            rw [p1AVal_mul_path, h0_ne0 (.kron 2 isX) rfl (by simp [labelLayer]), zero_add, P1ZeroDiffRaw.action_pA,
              p1AVal_mul_path, hdot0, zero_add, hcomp_val]
            have h6 : (((graphRaw R j).action false (dot3 R (ab R) (at_ R) (aq0 R))).unop
                (singleV R (graphRaw R j) 3 ((finAddSplitEquiv R (r1Dim0_3 j) 4).symm
                  (hom2FromP0Equiv R i (r1Dim0_3 j) (-1) (q + 1)
                    (hom2CastB1 R hg1_3 (match w with | 0 => a.2.1.1 | 1 => a.2.1.2.1 | 2 => a.2.1.2.2)) ⟨by omega⟩ r, 0), 0))) =
                singleV R (graphRaw R j) 6 (fun u : Fin (j + 3) ↦ if h : 2 * j ≤ u.1 then
                  -(hom2FromP0Equiv R i (r1Dim0_3 j) (-1) (q + 1)
                    (hom2CastB1 R hg1_3 (match w with | 0 => a.2.1.1 | 1 => a.2.1.2.1 | 2 => a.2.1.2.2)) ⟨by omega⟩ r ⟨u.1 - 2 * j, by omega⟩)
                  else 0, 0) := by
              funext v; by_cases hv : v = 6
              · subst hv; rw [singleV_apply_self]
                refine Prod.ext (funext fun u ↦ graphRaw_dot3_on_P_le2 R j hj _ u) (funext fun u ↦ u.elim0)
              · rw [singleV_apply_ne R (graphRaw R j) hv]
                dsimp only [dot3]
                simp only [map_add, map_mul, MulOpposite.unop_add, MulOpposite.unop_mul,
                  LinearMap.add_apply, Module.End.mul_eq_comp, LinearMap.comp_apply, P1ZeroDiffRaw.action_pA, Pi.add_apply,
                  (graphRaw R j).labelEnd_apply_ne (l := .q 0 0) hv,
                  (graphRaw R j).labelEnd_apply_ne (l := .q 0 1) hv,
                  (graphRaw R j).labelEnd_apply_ne (l := .q 0 2) hv, add_zero]
            rw [h6, graphRaw_kron2_on_6]
            cases isX
            · simp only [Bool.false_eq_true, ↓reduceIte, polyMulY, mkLM, mkLM', LinearMap.coe_mk, AddHom.coe_mk]
              by_cases h1 : 0 < t.1
              · by_cases h2 : 2 * j ≤ t.1 - 1
                · have h3 : 2 * j + 1 ≤ t.1 ∧ t.1 < j + 4 := ⟨by omega, t.2⟩
                  simp only [h1, h2, h3, ↓reduceDIte]
                  congr 1; exact congrArg _ (Fin.ext (by dsimp; omega))
                · have h3 : ¬ (2 * j + 1 ≤ t.1 ∧ t.1 < j + 4) := by omega
                  simp only [h1, h2, h3, ↓reduceDIte]
              · have h3 : ¬ (2 * j + 1 ≤ t.1 ∧ t.1 < j + 4) := by omega
                simp only [h1, h3, ↓reduceDIte]
            · simp only [↓reduceIte, polyMulX, mkLM, mkLM', LinearMap.coe_mk, AddHom.coe_mk]
              by_cases h1 : t.1 < j + 3
              · by_cases h2 : 2 * j ≤ t.1
                · simp [h1, h2]
                · simp [h1, h2]
              · simp [h1]
          change (p1AVal f (ar7_0 R * xQ R) (pSrcVec0 R i r) 7).1 t -
            ((p1AVal f (aiotaR0 R * dot3 R (ab R) (at_ R) (aq0 R) * xQ R) (pSrcVec0 R i r) 7).1 t +
             (p1AVal f (aiotaRX R * dot3 R (ab R) (at_ R) (aq0 R) * yQ R) (pSrcVec0 R i r) 7).1 t) = _
          rw [hr7_x, hdotQ 0 true, hdotQ 1 false]
          simp only [↓reduceIte, Bool.false_eq_true]
          have hneg1 : -(if h : 2 * j ≤ t.1 ∧ t.1 < j + 3 then
              -(hom2FromP0Equiv R i (r1Dim0_3 j) (-1) (q + 1) (hom2CastB1 R hg1_3 a.2.1.1) ⟨by omega⟩ r ⟨t.1 - 2 * j, by omega⟩) else 0) =
              if h : 2 * j ≤ t.1 ∧ t.1 < j + 3 then
                hom2FromP0Equiv R i (r1Dim0_3 j) (-1) (q + 1) (hom2CastB1 R hg1_3 a.2.1.1) ⟨by omega⟩ r ⟨t.1 - 2 * j, by omega⟩ else 0 := by
            split_ifs <;> simp
          have hneg2 : -(if h : 2 * j + 1 ≤ t.1 ∧ t.1 < j + 4 then
              -(hom2FromP0Equiv R i (r1Dim0_3 j) (-1) (q + 1) (hom2CastB1 R hg1_3 a.2.1.2.1) ⟨by omega⟩ r ⟨t.1 - (2 * j + 1), by omega⟩) else 0) =
              if h : 2 * j + 1 ≤ t.1 ∧ t.1 < j + 4 then
                hom2FromP0Equiv R i (r1Dim0_3 j) (-1) (q + 1) (hom2CastB1 R hg1_3 a.2.1.2.1) ⟨by omega⟩ r ⟨t.1 - (2 * j + 1), by omega⟩ else 0 := by
            split_ifs <;> simp
          have hlin : ∀ u v w : R, u - (v + w) = u + -v + -w := fun _ _ _ ↦ by abel
          rw [hlin, hneg1, hneg2]
        · -- `rel7S false t` at `s = q + 1`
          have hs : s = q + 1 := by have := h.down; omega
          subst hs
          have hstep := hom2FromP0Equiv_p1VarD R f ⟨.rel7S false, rfl⟩ rfl rfl (hV0 (.rel7S false))
            (by dsimp [P1Label.deg]; omega) r t
          change hom2FromP0Equiv R i (j + 4) (-2) (q + 1 + 1) ((p1VarToCoord R i j (q + 1 + 1) (p1VarD f)).2 ⟨.rel7S false, rfl⟩) _ r t =
            (d1 (fun k r ↦ hom2FromP0Equiv R i (r1Dim0_3 j) (-1) (q + 1) (hom2CastB1 R hg1_3 a.2.1.1) ⟨by omega⟩ r k,
                 fun k r ↦ hom2FromP0Equiv R i (r1Dim0_3 j) (-1) (q + 1) (hom2CastB1 R hg1_3 a.2.1.2.1) ⟨by omega⟩ r k,
                 fun k r ↦ hom2FromP0Equiv R i (r1Dim0_3 j) (-1) (q + 1) (hom2CastB1 R hg1_3 a.2.1.2.2) ⟨by omega⟩ r k,
                 fun t r ↦ hom2FromP0Equiv R i (j + 3) (-1) (q + 1) a.2.2.2.1 ⟨by omega⟩ r t)).2.2 t r
          rw [hstep]
          have hne : ¬ (q + 1 = pSrcQ i) := by omega
          simp only [hne, q, ↓reduceIte, one_mul]
          dsimp only [p1LabelBoundary, d1, mkLM, mkLM', LinearMap.coe_mk, AddHom.coe_mk]
          have htail0 : ∀ v, p1AVal f (spb1 R * ag R * aq1 R 1 * yQ R +
              yP R * pb1 R * ag R * aq1R R 1 - spb0 R * ag R * aq1 R 0 * xQ R +
              aNR R false * ag R * aq1 R 1 * xQ R) v = 0 :=
            p1AVal_add_zero R f
              (p1AVal_sub_zero R f
                (p1AVal_add_zero R f
                  (p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_g_right _ (fun v ↦ (h0_spb v).2.1))
                    (h0_ne0 (.q 1 1) rfl (by decide))) (h0_ne0 (.kron 2 false) rfl (by simp [labelLayer])))
                  (p1AVal_mul_zero_of_both R f
                    (h0_g_right _ (p1AVal_mul_zero_of_both R f (h0_ne0 (.kron 0 false) rfl (by simp [labelLayer])) (fun v ↦ (h0_pb v).2)))
                    (h0_ne0 (.qR 1 1) rfl (by decide))))
                (p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_g_right _ (fun v ↦ (h0_spb v).1))
                  (h0_ne0 (.q 1 0) rfl (by decide))) (h0_ne0 (.kron 2 true) rfl (by simp [labelLayer]))))
              (p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_g_right _ (h0_ne0 (.mnR 1 false) rfl (by decide)))
                (h0_ne0 (.q 1 1) rfl (by decide))) (h0_ne0 (.kron 2 true) rfl (by simp [labelLayer])))
          rw [p1AVal_sub_path, p1AVal_sub_path,
            p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_ne0 (.kron 0 false) rfl (by simp [labelLayer])) h0_rel7_1)
              (h0_ne0 (.kron 2 true) rfl (by simp [labelLayer])),
            sub_zero, p1AVal_add_path, htail0, add_zero, p1AVal_add_path, p1AVal_neg_zero R f (h0_tele3 (aiota00 R)),
            zero_add]
          have hr7_y : (p1AVal f (ar7_0 R * yQ R) (pSrcVec0 R i r) 7).1 t =
              if h : 0 < t.1 then hom2FromP0Equiv R i (j + 3) (-1) (q + 1) a.2.2.2.1 ⟨by omega⟩ r ⟨t.1 - 1, by omega⟩ else 0 := by
            rw [p1AVal_mul_path, h0_ne0 (.kron 2 false) rfl (by simp [labelLayer]), zero_add, P1ZeroDiffRaw.action_pA,
              p1AVal_layerFToP1Var_of_layer0 R x ⟨.rel7_0, rfl⟩ rfl]
            have hcomp : x ⟨⟨.rel7_0, rfl⟩, rfl⟩ = a.2.2.2.1 := rfl
            rw [hcomp, hom2FromP0Equiv_toLM R a.2.2.2.1 (by omega : q + 1 = pSrcQ i - (-1)) r, graphRaw_kron2_on_6]
            simp [polyMulY, mkLM, mkLM']
          have hdotY : (p1AVal f (aiotaRY R * dot3 R (ab R) (at_ R) (aq0 R) * xQ R) (pSrcVec0 R i r) 7).1 t =
              if h : 2 * j ≤ t.1 ∧ t.1 < j + 3 then
                -(hom2FromP0Equiv R i (r1Dim0_3 j) (-1) (q + 1) (hom2CastB1 R hg1_3 a.2.1.2.2) ⟨by omega⟩ r ⟨t.1 - 2 * j, by omega⟩)
              else 0 := by
            have hdot0 : ∀ v, p1AVal f (dot3 R (ab R) (at_ R) (aq0 R)) v = 0 := by
              dsimp only [dot3]
              refine p1AVal_add_zero R f (p1AVal_add_zero R f ?_ ?_) ?_
              all_goals
                exact p1AVal_mul_zero_of_both R f
                  (p1AVal_mul_zero_of_both R f (h0_ne0 (.abv 1 _) rfl (by decide)) (h0_ne0 .t rfl (by decide)))
                  (h0_ne0 (.q 0 _) rfl (by decide))
            rw [p1AVal_mul_path, h0_ne0 (.kron 2 true) rfl (by simp [labelLayer]), zero_add, P1ZeroDiffRaw.action_pA,
              p1AVal_mul_path, hdot0, zero_add, p1AVal_layerFToP1Var_of_layer0 R x ⟨.iotaRY, rfl⟩ rfl]
            have hcomp : x ⟨⟨.iotaRY, rfl⟩, rfl⟩ = (hom2SplitCod0Equiv R _ _ _ _ _ _).symm (0, a.2.1.2.2) := rfl
            rw [hcomp, hom2SplitCod0Equiv_symm_snd_toLM_of_b1_zero R hg1_3,
              hom2FromP0Equiv_toLM R (hom2CastB1 R hg1_3 a.2.1.2.2) (by omega : q + 1 = pSrcQ i - (-1)) r]
            have h6 : (((graphRaw R j).action false (dot3 R (ab R) (at_ R) (aq0 R))).unop
                (singleV R (graphRaw R j) 3 ((finAddSplitEquiv R (r1Dim0_3 j) 4).symm
                  (hom2FromP0Equiv R i (r1Dim0_3 j) (-1) (q + 1) (hom2CastB1 R hg1_3 a.2.1.2.2) ⟨by omega⟩ r, 0), 0))) =
                singleV R (graphRaw R j) 6 (fun u : Fin (j + 3) ↦ if h : 2 * j ≤ u.1 then
                  -(hom2FromP0Equiv R i (r1Dim0_3 j) (-1) (q + 1) (hom2CastB1 R hg1_3 a.2.1.2.2) ⟨by omega⟩ r ⟨u.1 - 2 * j, by omega⟩)
                  else 0, 0) := by
              funext v; by_cases hv : v = 6
              · subst hv; rw [singleV_apply_self]
                refine Prod.ext (funext fun u ↦ graphRaw_dot3_on_P_le2 R j hj _ u) (funext fun u ↦ u.elim0)
              · rw [singleV_apply_ne R (graphRaw R j) hv]
                dsimp only [dot3]
                simp only [map_add, map_mul, MulOpposite.unop_add, MulOpposite.unop_mul,
                  LinearMap.add_apply, Module.End.mul_eq_comp, LinearMap.comp_apply, P1ZeroDiffRaw.action_pA, Pi.add_apply,
                  (graphRaw R j).labelEnd_apply_ne (l := .q 0 0) hv,
                  (graphRaw R j).labelEnd_apply_ne (l := .q 0 1) hv,
                  (graphRaw R j).labelEnd_apply_ne (l := .q 0 2) hv, add_zero]
            rw [h6, graphRaw_kron2_on_6]
            simp only [↓reduceIte, polyMulX, mkLM, mkLM', LinearMap.coe_mk, AddHom.coe_mk]
            by_cases h1 : t.1 < j + 3 <;> by_cases h2 : 2 * j ≤ t.1 <;> simp [h1, h2]
          change (p1AVal f (ar7_0 R * yQ R) (pSrcVec0 R i r) 7).1 t -
            (p1AVal f (aiotaRY R * dot3 R (ab R) (at_ R) (aq0 R) * xQ R) (pSrcVec0 R i r) 7).1 t = _
          rw [hr7_y, hdotY]
          by_cases h : 2 * j ≤ t.1 ∧ t.1 < j + 3 <;> (simp [h]; rfl) }
  exact (SDR.ofIso hIso).trans
    (threeTermCokerSDR q d0 d1 hd h1 h2 iota pi hh1_d0 hh_mid hpi_d1 hpi_iota
      (fun c ↦ by rw [add_comm]; exact hh_top c))

/-- Action of `kron 1 isX` on degree-1 vertex `2` (`Fin (n + 1) → R`) for `j = n + 3`. -/
private lemma graphRaw_kron1_on_deg1_ge3 (n : ℕ) (isX : Bool) (v : Fin (n + 1) → R) :
    ((graphRaw R (n + 3)).labelEnd (.kron 1 isX) (singleV R (graphRaw R (n + 3)) 2 (0, v))) 3 =
    (0, if isX then dualMulX R n v else dualMulY R n v) := by
  rw [(graphRaw R (n + 3)).labelEnd_apply_self]
  change (if h : (0 : ℤ) = 0 then (graphAct00 R (n + 3) (.kron 1 isX) rfl ((singleV R (graphRaw R (n + 3)) 2 (0, v) 2).1),
    graphAct11 R (n + 3) (.kron 1 isX) rfl ((singleV R (graphRaw R (n + 3)) 2 (0, v) 2).2)) else _) = _
  rw [singleV_apply_self]
  simp only [↓reduceDIte, map_zero]
  cases isX <;> rfl

/-- Action of `(aaR k - avR k) * t` on degree-1 vertex `2` (`Fin (n + 1) → R`) for `j = n + 3`. -/
private lemma graphRaw_aR_t_on_deg1_ge3 (n : ℕ) (k : Fin 4) (v : Fin (n + 1) → R) :
    (((graphRaw R (n + 3)).labelEnd .t ((graphRaw R (n + 3)).labelEnd (.abvR 0 k)
      (singleV R (graphRaw R (n + 3)) 2 (0, v)))) 5).1 0 =
    if k.1 = 0 then v 0 else 0 := by
  have ht : ∀ w : Fin 1 → R,
      (((graphRaw R (n + 3)).labelEnd .t (singleV R (graphRaw R (n + 3)) 4 (w, 0))) 5).1 0 = w 0 := by
    intro w; rw [(graphRaw R (n + 3)).labelEnd_apply_self]
    change (if h : (0 : ℤ) = 0 then (graphAct00 R (n + 3) .t rfl w, _) else _).1 0 = w 0
    simp [graphAct00]
  have ha : (graphRaw R (n + 3)).labelEnd (.abvR 0 k) (singleV R (graphRaw R (n + 3)) 2 (0, v)) =
      singleV R (graphRaw R (n + 3)) 4 (fun _ ↦ if k.1 = 0 then v 0 else 0, 0) := by
    funext w; by_cases hw : w = 4
    · subst hw; rw [(graphRaw R (n + 3)).labelEnd_apply_self, singleV_apply_self, singleV_apply_self]
      change (if h : (-1 : ℤ) = 0 then _ else if h1 : (-1 : ℤ) = -1 then (graphAct10 R (n + 3) (.abvR 0 k) rfl _, 0) else _) = _
      have hne : ¬ ((-1 : ℤ) = 0) := by norm_num
      simp only [hne, ↓reduceDIte]
      refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0)
      fin_cases r
      dsimp only [graphAct10]
      by_cases hk : k.1 = 0 <;> simp [hk, mkLM]
    · rw [(graphRaw R (n + 3)).labelEnd_apply_ne hw, singleV_apply_ne R (graphRaw R (n + 3)) hw]
  rw [ha, ht]

/-- Action of `tele3 b bR t q0 q0R` on degree-1 vertex `2` (`Fin (n + 1) → R`) for `j = n + 3`. -/
private lemma graphRaw_tele3_on_deg1_ge3 (n : ℕ) (v : Fin (n + 1) → R) (t : Fin (n + 7)) :
    ((((graphRaw R (n + 3)).action false (tele3 R (ab R) (abR R) (at_ R) (aq0 R) (aq0R R))).unop
      (singleV R (graphRaw R (n + 3)) 2 (0, v))) 7).1 t =
    if t.1 = n + 6 then -(v ⟨n, by omega⟩) else 0 := by
  have hzero_ab : ∀ k : Fin 3, (graphRaw R (n + 3)).labelEnd (.abv 1 k) = 0 := fun k ↦
    graphRaw_labelEnd_eq_zero R (n + 3) (.abv 1 k) (fun _ ↦ ⟨rfl, rfl⟩) (fun h ↦ by dsimp [P1Label.deg] at h; omega)
  have hzero_qR : ∀ k : Fin 2, (graphRaw R (n + 3)).labelEnd (.qR 0 k) = 0 := fun k ↦
    graphRaw_labelEnd_eq_zero R (n + 3) (.qR 0 k) (fun h ↦ by dsimp [P1Label.deg] at h; omega) (fun _ ↦ rfl)
  have hzero_bR : ∀ k : Fin 4, k.1 ≠ 3 → (graphRaw R (n + 3)).labelEnd (.abvR 1 k) = 0 := fun k hk ↦
    graphRaw_labelEnd_eq_zero R (n + 3) (.abvR 1 k) (fun h ↦ by dsimp [P1Label.deg] at h; omega)
      (fun _ ↦ by dsimp [graphAct10]; simp [hk])
  have hterm_zero : ∀ (k : Fin 4) (hk : k.1 ≠ 3) (r' : Fin 3) (isX : Bool),
      ((graphRaw R (n + 3)).action false
        (abR R k * at_ R * aq0 R r' * pA R (withPin := false) (.kron 2 isX) rfl)).unop
        (singleV R (graphRaw R (n + 3)) 2 (0, v)) = 0 := by
    intro k hk r' isX
    simp only [map_mul, MulOpposite.unop_mul, Module.End.mul_apply, P1ZeroDiffRaw.action_pA,
      hzero_bR k hk, LinearMap.zero_apply, map_zero]
  have hterm_qR_zero : ∀ (r' : Fin 3) (s' : Fin 2),
      ((graphRaw R (n + 3)).action false (xR R * ab R r' * at_ R * aq0R R s')).unop
        (singleV R (graphRaw R (n + 3)) 2 (0, v)) = 0 := by
    intro r' s'
    simp only [map_mul, MulOpposite.unop_mul, Module.End.mul_apply, P1ZeroDiffRaw.action_pA,
      hzero_qR s', LinearMap.zero_apply]
  dsimp only [tele3]
  simp only [map_sub, map_add, MulOpposite.unop_sub, MulOpposite.unop_add,
    LinearMap.sub_apply, LinearMap.add_apply,
    hterm_zero 0 (by decide), hterm_zero 1 (by decide), hterm_zero 2 (by decide),
    hterm_qR_zero, zero_sub, sub_zero, add_zero]
  rw [Pi.neg_apply, Prod.fst_neg, Pi.neg_apply]
  simp only [map_mul, MulOpposite.unop_mul, Module.End.mul_apply, P1ZeroDiffRaw.action_pA]
  have hb3 : (graphRaw R (n + 3)).labelEnd (.abvR 1 3) (singleV R (graphRaw R (n + 3)) 2 (0, v)) =
      singleV R (graphRaw R (n + 3)) 4 (fun _ ↦ -(v ⟨n, by omega⟩), 0) := by
    funext w; by_cases hw : w = 4
    · subst hw; rw [(graphRaw R (n + 3)).labelEnd_apply_self, singleV_apply_self, singleV_apply_self]
      change (if h : (-1 : ℤ) = 0 then _ else if h1 : (-1 : ℤ) = -1 then (graphAct10 R (n + 3) (.abvR 1 3) rfl _, 0) else _) = _
      have hne : ¬ ((-1 : ℤ) = 0) := by norm_num
      simp only [hne, ↓reduceDIte]
      refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ r.elim0)
      fin_cases r; simp [graphAct10, mkLM]
    · rw [(graphRaw R (n + 3)).labelEnd_apply_ne hw, singleV_apply_ne R (graphRaw R (n + 3)) hw]
  have ht' : ∀ c : R, (graphRaw R (n + 3)).labelEnd .t (singleV R (graphRaw R (n + 3)) 4 (fun _ ↦ c, 0)) =
      singleV R (graphRaw R (n + 3)) 5 (fun _ ↦ c, 0) := by
    intro c; funext w; by_cases hw : w = 5
    · subst hw; rw [(graphRaw R (n + 3)).labelEnd_apply_self, singleV_apply_self, singleV_apply_self]
      change (if h : (0 : ℤ) = 0 then (graphAct00 R (n + 3) .t rfl _, _) else _) = _
      simp [graphAct00]
    · rw [(graphRaw R (n + 3)).labelEnd_apply_ne hw, singleV_apply_ne R (graphRaw R (n + 3)) hw]
  have hq' : ∀ c : R, (graphRaw R (n + 3)).labelEnd (.q 0 2) (singleV R (graphRaw R (n + 3)) 5 (fun _ ↦ c, 0)) =
      singleV R (graphRaw R (n + 3)) 6 (fun u ↦ if u.1 = n + 5 then -c else 0, 0) := by
    intro c; funext w; by_cases hw : w = 6
    · subst hw; rw [(graphRaw R (n + 3)).labelEnd_apply_self, singleV_apply_self]
      change (if h : (0 : ℤ) = 0 then (graphAct00 R (n + 3) (.q 0 2) rfl _, _) else _) = _
      simp only [↓reduceDIte, singleV_apply_self]
      refine Prod.ext (funext fun u ↦ ?_) (funext fun u ↦ u.elim0)
      simp [graphAct00, mkLM, mkLM']; rfl
    · rw [(graphRaw R (n + 3)).labelEnd_apply_ne hw, singleV_apply_ne R (graphRaw R (n + 3)) hw]
  rw [hb3, ht', hq', graphRaw_kron2_on_6]
  simp only [Bool.false_eq_true, ↓reduceIte, polyMulY, mkLM, mkLM', LinearMap.coe_mk, AddHom.coe_mk, neg_neg]
  by_cases ht6 : t.1 = n + 6
  · have hpos : 0 < t.1 := by omega
    have hsub : t.1 - 1 = n + 5 := by omega
    simp [ht6, hpos, hsub]
  · by_cases hpos : 0 < t.1
    · have hsub : t.1 - 1 ≠ n + 5 := by omega
      simp [ht6, hpos, hsub]
    · simp [ht6, hpos]

/-- Degree-cast isomorphism between `singleComplex q₁ M` and `singleComplex q₂ M` when `q₁ = q₂`. -/
def singleComplexCastIso {q₁ q₂ : ℤ} (h : q₁ = q₂) (M : Type) [AddCommGroup M] [Module R M] :
    GradedIso (SDR.singleComplex (R := R) q₁ M) (SDR.singleComplex (R := R) q₂ M) where
  e s :=
    { toFun := fun f h2 ↦ f ⟨h2.down.trans h.symm⟩
      invFun := fun f h1 ↦ f ⟨h1.down.trans h⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  comm _ _ := rfl

abbrev W0Ge3V (i : ℕ) := Fin (pSrcDim0 i) → R
abbrev W0Ge3A (i n : ℕ) := (Fin (n + 1) → W0Ge3V R i) × (Fin (n + 1) → W0Ge3V R i) × (Fin (n + 6) → W0Ge3V R i)
abbrev W0Ge3B (i n : ℕ) := (Fin n → W0Ge3V R i) × (Fin n → W0Ge3V R i) × (Fin n → W0Ge3V R i) ×
  (Fin 5 → W0Ge3V R i) × (Fin (n + 7) → W0Ge3V R i) × (Fin (n + 7) → W0Ge3V R i)
abbrev W0Ge3H (i n : ℕ) := Fin (2 * (n + 3) + 5) → W0Ge3V R i

set_option maxHeartbeats 800000 in
/-- Contraction of `FP_0` for `j = n + 3` onto
`singleComplex (pSrcQ i + 2) (Fin (2 * (n + 3) + 5) → Fin (pSrcDim0 i) → R)`. -/
def w0SDR_ge3 (i n : ℕ) :
    SDR (fp0Complex R i (n + 3))
      (SDR.singleComplex (R := R) (pSrcQ i + 2) (Fin (2 * (n + 3) + 5) → Fin (pSrcDim0 i) → R)) := by
  let q := pSrcQ i
  let d1 : W0Ge3A R i n →ₗ[R] W0Ge3B R i n := mkLM' R
    (fun ⟨u0, u1, r7⟩ ↦
      (fun k r ↦ u0 ⟨k.1, by omega⟩ r - u1 ⟨k.1 + 1, by omega⟩ r,
       fun k r ↦ u1 ⟨k.1, by omega⟩ r,
       fun k r ↦ u0 ⟨k.1 + 1, by omega⟩ r,
       fun k r ↦ if k.1 = 0 then -(u0 ⟨0, by omega⟩ r) else if k.1 = 1 then -(u1 ⟨0, by omega⟩ r) else 0,
       fun t r ↦ (if h : t.1 < n + 6 then r7 ⟨t.1, h⟩ r else 0) +
                 (if t.1 = n + 6 then u1 ⟨n, by omega⟩ r else 0),
       fun t r ↦ (if h : 0 < t.1 then r7 ⟨t.1 - 1, by omega⟩ r else 0) -
                 (if t.1 = n + 6 then u0 ⟨n, by omega⟩ r else 0)))
    (fun ⟨_, _, _⟩ ⟨_, _, _⟩ ↦ Prod.ext (funext fun k ↦ funext fun r ↦ by dsimp; abel)
      (Prod.ext rfl (Prod.ext rfl
        (Prod.ext (funext fun k ↦ funext fun r ↦ by dsimp; split_ifs <;> abel)
          (Prod.ext (funext fun t ↦ funext fun r ↦ by dsimp; split_ifs <;> abel)
            (funext fun t ↦ funext fun r ↦ by dsimp; split_ifs <;> abel))))))
    (fun c ⟨_, _, _⟩ ↦ Prod.ext (funext fun k ↦ funext fun r ↦ by dsimp; ring)
      (Prod.ext rfl (Prod.ext rfl
        (Prod.ext (funext fun k ↦ funext fun r ↦ by dsimp; split_ifs <;> ring)
          (Prod.ext (funext fun t ↦ funext fun r ↦ by dsimp; split_ifs <;> ring)
            (funext fun t ↦ funext fun r ↦ by dsimp; split_ifs <;> ring))))))
  let pi : W0Ge3B R i n →ₗ[R] W0Ge3H R i n := mkLM' R
    (fun ⟨r0, rX, rY, s6, sT, sF⟩ d r ↦
      if h1 : d.1 < n + 6 then
        -(sF ⟨d.1, by omega⟩ r) + (if h0 : 0 < d.1 then sT ⟨d.1 - 1, by omega⟩ r else 0)
      else if h2 : d.1 = n + 6 then
        -(sF ⟨n + 6, by omega⟩ r) + sT ⟨n + 5, by omega⟩ r -
          (if hn : n = 0 then -(s6 0 r) else rY ⟨n - 1, by omega⟩ r)
      else if h3 : d.1 < 2 * n + 7 then
        let k := 2 * n + 6 - d.1
        r0 ⟨k, by omega⟩ r -
          (if hk : k = 0 then -(s6 0 r) else rY ⟨k - 1, by omega⟩ r) +
          (if hk1 : k + 1 < n then rX ⟨k + 1, hk1⟩ r else sT ⟨n + 6, by omega⟩ r)
      else if h4 : d.1 = 2 * n + 7 then
        s6 1 r + (if hn : n = 0 then sT ⟨6, by omega⟩ r else rX ⟨0, by omega⟩ r)
      else if h5 : d.1 = 2 * n + 8 then -(s6 4 r)
      else if h6 : d.1 = 2 * n + 9 then -(s6 2 r)
      else -(s6 3 r))
    (fun ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ ↦ funext fun d ↦ funext fun r ↦ by
      dsimp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
      split_ifs <;> abel)
    (fun c ⟨_, _, _, _, _, _⟩ ↦ funext fun d ↦ funext fun r ↦ by
      dsimp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> ring)
  let sec : W0Ge3H R i n →ₗ[R] W0Ge3B R i n := mkLM' R
    (fun p ↦
      (fun k r ↦ p ⟨2 * n + 6 - k.1, by omega⟩ r,
       0, 0,
       fun k r ↦
         if k.1 = 1 then p ⟨2 * n + 7, by omega⟩ r
         else if k.1 = 2 then -(p ⟨2 * n + 9, by omega⟩ r)
         else if k.1 = 3 then -(p ⟨2 * n + 10, by omega⟩ r)
         else if k.1 = 4 then -(p ⟨2 * n + 8, by omega⟩ r)
         else 0,
       0,
       fun t r ↦ -(p ⟨t.1, by omega⟩ r)))
    (fun _ _ ↦ Prod.ext rfl (Prod.ext (by simp) (Prod.ext (by simp)
      (Prod.ext (funext fun k ↦ funext fun r ↦ by dsimp; split_ifs <;> abel)
        (Prod.ext (by simp) (funext fun t ↦ funext fun r ↦ by dsimp; abel))))))
    (fun c _ ↦ Prod.ext rfl (Prod.ext (by simp) (Prod.ext (by simp)
      (Prod.ext (funext fun k ↦ funext fun r ↦ by dsimp; split_ifs <;> ring)
        (Prod.ext (by simp) (funext fun t ↦ funext fun r ↦ by dsimp; ring))))))
  let ret : W0Ge3B R i n →ₗ[R] W0Ge3A R i n := mkLM' R
    (fun ⟨_, rX, rY, s6, sT, _⟩ ↦
      (fun k r ↦ if hk : k.1 = 0 then -(s6 0 r) else rY ⟨k.1 - 1, by omega⟩ r,
       fun k r ↦ if hk : k.1 < n then rX ⟨k.1, hk⟩ r else sT ⟨n + 6, by omega⟩ r,
       fun t r ↦ sT ⟨t.1, by omega⟩ r))
    (fun ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ ↦ Prod.ext
      (funext fun k ↦ funext fun r ↦ by dsimp; split_ifs <;> abel)
      (Prod.ext (funext fun k ↦ funext fun r ↦ by dsimp; split_ifs <;> abel) rfl))
    (fun c ⟨_, _, _, _, _, _⟩ ↦ Prod.ext
      (funext fun k ↦ funext fun r ↦ by dsimp; split_ifs <;> ring)
      (Prod.ext (funext fun k ↦ funext fun r ↦ by dsimp; split_ifs <;> ring) rfl))
  have hpi_d1 : ∀ x, pi (d1 x) = 0 := by
    intro ⟨u0, u1, r7⟩; funext d r
    dsimp only [pi, d1, mkLM, mkLM', LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
    by_cases h1 : d.1 < n + 6
    · simp only [h1, ↓reduceDIte]
      have hne : d.1 ≠ n + 6 := by omega
      by_cases h0 : 0 < d.1
      · have hlt : d.1 - 1 < n + 6 := by omega
        have hne1 : d.1 - 1 ≠ n + 6 := by omega
        simp [h0, hne, hlt, hne1]
      · simp [h0, hne]
    · by_cases h2 : d.1 = n + 6
      · simp only [h1, ↓reduceDIte]; simp only [h2, ↓reduceDIte]
        have hpos : 0 < n + 6 := by omega
        have hlt5 : n + 5 < n + 6 := by omega
        have hne5 : n + 5 ≠ n + 6 := by omega
        by_cases hn : n = 0
        · subst hn; simp [hpos, hlt5, hne5]
        · have hsub : n - 1 + 1 = n := by omega
          simp [hn, hpos, hlt5, hne5, hsub]
      · by_cases h3 : d.1 < 2 * n + 7
        · simp only [h1, h2, h3, ↓reduceDIte]
          by_cases hk : 2 * n + 6 - d.1 = 0
          · by_cases hk1 : 2 * n + 6 - d.1 + 1 < n
            · have h1n : 1 < n := by omega
              simp [hk, hk1, h1n]
            · have hn1 : n = 1 := by omega
              have hlt6 : ¬ (n + 6 < n + 6) := by omega
              have h1n : ¬ (1 < n) := by omega
              have h01 : (⟨1, by omega⟩ : Fin (n + 1)) = ⟨n, by omega⟩ := Fin.ext (by dsimp; omega)
              simp [hk, hk1, hlt6, h1n, h01]
          · by_cases hk1 : 2 * n + 6 - d.1 + 1 < n
            · have hsub : 2 * n + 6 - d.1 - 1 + 1 = 2 * n + 6 - d.1 := by omega
              simp [hk, hk1, hsub]
            · have hsub : 2 * n + 6 - d.1 - 1 + 1 = 2 * n + 6 - d.1 := by omega
              have hlt6 : ¬ (n + 6 < n + 6) := by omega
              have heq : (⟨2 * n + 6 - d.1 + 1, by omega⟩ : Fin (n + 1)) = ⟨n, by omega⟩ := Fin.ext (by dsimp; omega)
              simp [hk, hk1, hsub, hlt6, heq]
        · by_cases h4 : d.1 = 2 * n + 7
          · simp only [h1, h2, h3, ↓reduceDIte]; simp only [h4, ↓reduceDIte]
            by_cases hn : n = 0
            · subst hn; simp
            · simp [hn]
          · by_cases h5 : d.1 = 2 * n + 8
            · simp only [h1, h2, h3, h4, ↓reduceDIte]; simp [h5]
            · by_cases h6 : d.1 = 2 * n + 9
              · simp only [h1, h2, h3, h4, h5, ↓reduceDIte]; simp [h6]
              · simp [h1, h2, h3, h4, h5, h6]
  have hpi_sec : ∀ p, pi (sec p) = p := by
    intro p; funext d r
    dsimp only [pi, sec, mkLM, mkLM', LinearMap.coe_mk, AddHom.coe_mk]
    by_cases h1 : d.1 < n + 6
    · simp [h1]
    · by_cases h2 : d.1 = n + 6
      · simp only [h1, ↓reduceDIte]; simp only [h2, ↓reduceDIte]
        have heq : (⟨n + 6, by omega⟩ : Fin (2 * (n + 3) + 5)) = d := Fin.ext h2.symm
        by_cases hn : n = 0
        · simp only [hn, ↓reduceDIte]; rw [← heq]; simp [hn]
        · simp [hn, heq]
      · by_cases h3 : d.1 < 2 * n + 7
        · simp only [h1, h2, h3, ↓reduceDIte]
          by_cases hk : 2 * n + 6 - d.1 = 0
          · have hd : (⟨2 * n + 6, by omega⟩ : Fin (2 * (n + 3) + 5)) = d := Fin.ext (by dsimp; omega)
            by_cases hk1 : 2 * n + 6 - d.1 + 1 < n <;> simp [hk, hk1, hd]
          · have heq : (⟨2 * n + 6 - (2 * n + 6 - d.1), by omega⟩ : Fin (2 * (n + 3) + 5)) = d := Fin.ext (by dsimp; omega)
            by_cases hk1 : 2 * n + 6 - d.1 + 1 < n <;> simp [hk, hk1, heq]
        · by_cases h4 : d.1 = 2 * n + 7
          · simp only [h1, h2, h3, ↓reduceDIte]; simp only [h4, ↓reduceDIte]
            have heq : (⟨2 * n + 7, by omega⟩ : Fin (2 * (n + 3) + 5)) = d := Fin.ext h4.symm
            by_cases hn : n = 0
            · simp only [hn, ↓reduceDIte]; rw [← heq]; simp [hn]
            · simp [hn, heq]
          · by_cases h5 : d.1 = 2 * n + 8
            · simp only [h1, h2, h3, h4, ↓reduceDIte]; simp only [h5, ↓reduceDIte]
              have heq : (⟨2 * n + 8, by omega⟩ : Fin (2 * (n + 3) + 5)) = d := Fin.ext h5.symm
              simp [heq]
            · by_cases h6 : d.1 = 2 * n + 9
              · simp only [h1, h2, h3, h4, h5, ↓reduceDIte]; simp only [h6, ↓reduceDIte]
                have heq : (⟨2 * n + 9, by omega⟩ : Fin (2 * (n + 3) + 5)) = d := Fin.ext h6.symm
                simp [heq]
              · simp only [h1, h2, h3, h4, h5, h6, ↓reduceDIte]
                have h7 : d.1 = 2 * n + 10 := by have := d.2; omega
                have heq : (⟨2 * n + 10, by omega⟩ : Fin (2 * (n + 3) + 5)) = d := Fin.ext h7.symm
                simp [heq]
  have hret_d1 : ∀ x, ret (d1 x) = x := by
    intro ⟨u0, u1, r7⟩
    refine Prod.ext (funext fun k ↦ funext fun r ↦ ?_) (Prod.ext (funext fun k ↦ funext fun r ↦ ?_) (funext fun t ↦ funext fun r ↦ ?_))
    · dsimp only [ret, d1, mkLM, mkLM', LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hk : k.1 = 0
      · have heq : (⟨0, by omega⟩ : Fin (n + 1)) = k := Fin.ext hk.symm
        simp [hk, heq]
      · have heq : (⟨k.1 - 1 + 1, by omega⟩ : Fin (n + 1)) = k := Fin.ext (by dsimp; omega)
        simp [hk, heq]
    · dsimp only [ret, d1, mkLM, mkLM', LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hk : k.1 < n
      · simp [hk]
      · have heq : (⟨n, by omega⟩ : Fin (n + 1)) = k := Fin.ext (by dsimp; have := k.2; omega)
        simp [hk, heq]
    · dsimp only [ret, d1, mkLM, mkLM', LinearMap.coe_mk, AddHom.coe_mk]
      have hne : t.1 ≠ n + 6 := by have := t.2; omega
      simp [t.2, hne]
  have hdecomp : ∀ y, sec (pi y) + d1 (ret y) = y := by
    intro ⟨r0, rX, rY, s6, sT, sF⟩
    refine Prod.ext (funext fun k ↦ funext fun r ↦ ?_)
      (Prod.ext (funext fun k ↦ funext fun r ↦ ?_)
        (Prod.ext (funext fun k ↦ funext fun r ↦ ?_)
          (Prod.ext (funext fun k ↦ funext fun r ↦ ?_)
            (Prod.ext (funext fun t ↦ funext fun r ↦ ?_) (funext fun t ↦ funext fun r ↦ ?_)))))
    · dsimp only [d1, ret, sec, pi, mkLM, mkLM', LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add, Pi.add_apply]
      have h1 : ¬ (2 * n + 6 - k.1 < n + 6) := by omega
      have h2 : ¬ (2 * n + 6 - k.1 = n + 6) := by omega
      have h3 : 2 * n + 6 - k.1 < 2 * n + 7 := by omega
      have hsub : 2 * n + 6 - (2 * n + 6 - k.1) = k.1 := by omega
      simp only [h1, h2, h3, ↓reduceDIte, hsub]
      by_cases hk : k.1 = 0
      · have hk0 : (⟨0, by omega⟩ : Fin n) = k := Fin.ext hk.symm
        by_cases hk1 : k.1 + 1 < n
        · have h1n : 1 < n := by omega
          simp [hk, hk0, hk1, h1n]
        · have h1n : ¬ (1 < n) := by omega
          simp [hk, hk0, hk1, h1n]
      · by_cases hk1 : k.1 + 1 < n <;> simp [hk, hk1]
    · dsimp only [d1, ret, sec, pi, mkLM, mkLM', LinearMap.coe_mk, AddHom.coe_mk, Prod.snd_add, Prod.fst_add, Pi.add_apply]
      simp [k.2]
    · dsimp only [d1, ret, sec, pi, mkLM, mkLM', LinearMap.coe_mk, AddHom.coe_mk, Prod.snd_add, Prod.fst_add, Pi.add_apply]
      have hne : k.1 + 1 ≠ 0 := by omega
      simp [hne]
    · dsimp only [d1, ret, sec, pi, mkLM, mkLM', LinearMap.coe_mk, AddHom.coe_mk, Prod.snd_add, Prod.fst_add, Pi.add_apply]
      fin_cases k
      · simp
      · have h1 : ¬ (2 * n + 7 < n + 6) := by omega
        have h2 : ¬ (2 * n + 7 = n + 6) := by omega
        have h3 : ¬ (2 * n + 7 < 2 * n + 7) := by omega
        simp only [h1, h2, h3, ↓reduceDIte]
        by_cases hn : n = 0
        · subst hn; simp
        · have hpos : 0 < n := by omega
          simp [hn, hpos]
      · have h1 : ¬ (2 * n + 9 < n + 6) := by omega
        have h2 : ¬ (2 * n + 9 = n + 6) := by omega
        have h3 : ¬ (2 * n + 9 < 2 * n + 7) := by omega
        have h4 : ¬ (2 * n + 9 = 2 * n + 7) := by omega
        have h5 : ¬ (2 * n + 9 = 2 * n + 8) := by omega
        simp [h1, h2, h3, h4, h5]
      · have h1 : ¬ (2 * n + 10 < n + 6) := by omega
        have h2 : ¬ (2 * n + 10 = n + 6) := by omega
        have h3 : ¬ (2 * n + 10 < 2 * n + 7) := by omega
        have h4 : ¬ (2 * n + 10 = 2 * n + 7) := by omega
        have h5 : ¬ (2 * n + 10 = 2 * n + 8) := by omega
        have h6 : ¬ (2 * n + 10 = 2 * n + 9) := by omega
        simp [h1, h2, h3, h4, h5, h6]
      · have h1 : ¬ (2 * n + 8 < n + 6) := by omega
        have h2 : ¬ (2 * n + 8 = n + 6) := by omega
        have h3 : ¬ (2 * n + 8 < 2 * n + 7) := by omega
        have h4 : ¬ (2 * n + 8 = 2 * n + 7) := by omega
        simp [h1, h2, h3, h4]
    · dsimp only [d1, ret, sec, pi, mkLM, mkLM', LinearMap.coe_mk, AddHom.coe_mk, Prod.snd_add, Prod.fst_add, Pi.add_apply]
      by_cases ht : t.1 < n + 6
      · have hne : t.1 ≠ n + 6 := by omega
        simp [ht, hne]
      · have heq : t.1 = n + 6 := by have := t.2; omega
        have hft : (⟨n + 6, by omega⟩ : Fin (n + 7)) = t := Fin.ext heq.symm
        simp [ht, heq, hft]
    · dsimp only [d1, ret, sec, pi, mkLM, mkLM', LinearMap.coe_mk, AddHom.coe_mk, Prod.snd_add, Pi.add_apply]
      by_cases ht : t.1 < n + 6
      · have hne : t.1 ≠ n + 6 := by omega
        by_cases h0 : 0 < t.1 <;> simp [ht, hne, h0]
      · have heq : t.1 = n + 6 := by have := t.2; omega
        have hpos : 0 < t.1 := by omega
        have hsub : t.1 - 1 = n + 5 := by omega
        have hft : (⟨n + 6, by omega⟩ : Fin (n + 7)) = t := Fin.ext heq.symm
        by_cases hn : n = 0
        · subst hn; simp [ht, heq, hpos, hsub, hft]; abel
        · simp [ht, heq, hpos, hsub, hft, hn]
  let eDeg : ∀ s, FP0X R i (n + 3) s ≃ₗ[R] (SDR.twoTermComplex (R := R) (q + 1) d1).X s := fun s ↦
    { toFun := fun ⟨⟨i00, i01⟩, ⟨iR0, iRX, iRY⟩, s6, r7, ⟨sT, sF⟩⟩ ↦
        (fun h ↦
            (fun k r ↦ hom2FromP0Deg1Equiv R i (n + 1) 0 s i00 ⟨by have := h.down; omega⟩ r k,
             fun k r ↦ hom2FromP0Deg1Equiv R i (n + 1) 0 s i01 ⟨by have := h.down; omega⟩ r k,
             fun t r ↦ hom2FromP0Equiv R i (n + 6) (-1) s r7 ⟨by have := h.down; omega⟩ r t),
         fun h ↦
            (fun k r ↦ hom2FromP0Deg1Equiv R i n (-1) s iR0 ⟨by have := h.down; omega⟩ r k,
             fun k r ↦ hom2FromP0Deg1Equiv R i n (-1) s iRX ⟨by have := h.down; omega⟩ r k,
             fun k r ↦ hom2FromP0Deg1Equiv R i n (-1) s iRY ⟨by have := h.down; omega⟩ r k,
             fun k r ↦ hom2FromP0Equiv R i 1 (-2) s (s6 k) ⟨by have := h.down; omega⟩ r 0,
             fun t r ↦ hom2FromP0Equiv R i (n + 7) (-2) s sT ⟨by have := h.down; omega⟩ r t,
             fun t r ↦ hom2FromP0Equiv R i (n + 7) (-2) s sF ⟨by have := h.down; omega⟩ r t))
      invFun := fun ⟨u, v⟩ ↦
        (((hom2FromP0Deg1Equiv R i (n + 1) 0 s).symm (fun h r k ↦ (u ⟨by have := h.down; omega⟩).1 k r),
          (hom2FromP0Deg1Equiv R i (n + 1) 0 s).symm (fun h r k ↦ (u ⟨by have := h.down; omega⟩).2.1 k r)),
         ((hom2FromP0Deg1Equiv R i n (-1) s).symm (fun h r k ↦ (v ⟨by have := h.down; omega⟩).1 k r),
          (hom2FromP0Deg1Equiv R i n (-1) s).symm (fun h r k ↦ (v ⟨by have := h.down; omega⟩).2.1 k r),
          (hom2FromP0Deg1Equiv R i n (-1) s).symm (fun h r k ↦ (v ⟨by have := h.down; omega⟩).2.2.1 k r)),
         fun k ↦ (hom2FromP0Equiv R i 1 (-2) s).symm (fun h r _ ↦ (v ⟨by have := h.down; omega⟩).2.2.2.1 k r),
         (hom2FromP0Equiv R i (n + 6) (-1) s).symm (fun h r t ↦ (u ⟨by have := h.down; omega⟩).2.2 t r),
         ((hom2FromP0Equiv R i (n + 7) (-2) s).symm (fun h r t ↦ (v ⟨by have := h.down; omega⟩).2.2.2.2.1 t r),
          (hom2FromP0Equiv R i (n + 7) (-2) s).symm (fun h r t ↦ (v ⟨by have := h.down; omega⟩).2.2.2.2.2 t r)))
      left_inv := fun ⟨⟨i00, i01⟩, ⟨iR0, iRX, iRY⟩, s6, r7, ⟨sT, sF⟩⟩ ↦ by
        refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_))
          (Prod.ext (funext fun k ↦ ?_) (Prod.ext ?_ (Prod.ext ?_ ?_))))
        · apply (hom2FromP0Deg1Equiv R i (n + 1) 0 s).injective; rw [(hom2FromP0Deg1Equiv R i (n + 1) 0 s).apply_symm_apply]
        · apply (hom2FromP0Deg1Equiv R i (n + 1) 0 s).injective; rw [(hom2FromP0Deg1Equiv R i (n + 1) 0 s).apply_symm_apply]
        · apply (hom2FromP0Deg1Equiv R i n (-1) s).injective; rw [(hom2FromP0Deg1Equiv R i n (-1) s).apply_symm_apply]
        · apply (hom2FromP0Deg1Equiv R i n (-1) s).injective; rw [(hom2FromP0Deg1Equiv R i n (-1) s).apply_symm_apply]
        · apply (hom2FromP0Deg1Equiv R i n (-1) s).injective; rw [(hom2FromP0Deg1Equiv R i n (-1) s).apply_symm_apply]
        · apply (hom2FromP0Equiv R i 1 (-2) s).injective; rw [(hom2FromP0Equiv R i 1 (-2) s).apply_symm_apply]; funext h r t; fin_cases t; rfl
        · apply (hom2FromP0Equiv R i (n + 6) (-1) s).injective; rw [(hom2FromP0Equiv R i (n + 6) (-1) s).apply_symm_apply]
        · apply (hom2FromP0Equiv R i (n + 7) (-2) s).injective; rw [(hom2FromP0Equiv R i (n + 7) (-2) s).apply_symm_apply]
        · apply (hom2FromP0Equiv R i (n + 7) (-2) s).injective; rw [(hom2FromP0Equiv R i (n + 7) (-2) s).apply_symm_apply]
      right_inv := fun ⟨u, v⟩ ↦ by
        refine Prod.ext (funext fun h ↦ Prod.ext (funext fun k ↦ funext fun r ↦ ?_) (Prod.ext (funext fun k ↦ funext fun r ↦ ?_) (funext fun t ↦ funext fun r ↦ ?_)))
          (funext fun h ↦ Prod.ext (funext fun k ↦ funext fun r ↦ ?_) (Prod.ext (funext fun k ↦ funext fun r ↦ ?_)
            (Prod.ext (funext fun k ↦ funext fun r ↦ ?_) (Prod.ext (funext fun k ↦ funext fun r ↦ ?_)
              (Prod.ext (funext fun t ↦ funext fun r ↦ ?_) (funext fun t ↦ funext fun r ↦ ?_))))))
        · dsimp only; rw [(hom2FromP0Deg1Equiv R i (n + 1) 0 s).apply_symm_apply]
        · dsimp only; rw [(hom2FromP0Deg1Equiv R i (n + 1) 0 s).apply_symm_apply]
        · dsimp only; rw [(hom2FromP0Equiv R i (n + 6) (-1) s).apply_symm_apply]
        · dsimp only; rw [(hom2FromP0Deg1Equiv R i n (-1) s).apply_symm_apply]
        · dsimp only; rw [(hom2FromP0Deg1Equiv R i n (-1) s).apply_symm_apply]
        · dsimp only; rw [(hom2FromP0Deg1Equiv R i n (-1) s).apply_symm_apply]
        · dsimp only; rw [(hom2FromP0Equiv R i 1 (-2) s).apply_symm_apply]
        · dsimp only; rw [(hom2FromP0Equiv R i (n + 7) (-2) s).apply_symm_apply]
        · dsimp only; rw [(hom2FromP0Equiv R i (n + 7) (-2) s).apply_symm_apply]
      map_add' := fun x y ↦ by
        refine Prod.ext (funext fun h ↦ Prod.ext (funext fun k ↦ funext fun r ↦ ?_) (Prod.ext (funext fun k ↦ funext fun r ↦ ?_) (funext fun t ↦ funext fun r ↦ ?_)))
          (funext fun h ↦ Prod.ext (funext fun k ↦ funext fun r ↦ ?_) (Prod.ext (funext fun k ↦ funext fun r ↦ ?_)
            (Prod.ext (funext fun k ↦ funext fun r ↦ ?_) (Prod.ext (funext fun k ↦ funext fun r ↦ ?_)
              (Prod.ext (funext fun t ↦ funext fun r ↦ ?_) (funext fun t ↦ funext fun r ↦ ?_))))))
        · exact congrFun (congrFun (congrFun (map_add (hom2FromP0Deg1Equiv R i (n + 1) 0 s) x.1.1 y.1.1) _) r) k
        · exact congrFun (congrFun (congrFun (map_add (hom2FromP0Deg1Equiv R i (n + 1) 0 s) x.1.2 y.1.2) _) r) k
        · exact congrFun (congrFun (congrFun (map_add (hom2FromP0Equiv R i (n + 6) (-1) s) x.2.2.2.1 y.2.2.2.1) _) r) t
        · exact congrFun (congrFun (congrFun (map_add (hom2FromP0Deg1Equiv R i n (-1) s) x.2.1.1 y.2.1.1) _) r) k
        · exact congrFun (congrFun (congrFun (map_add (hom2FromP0Deg1Equiv R i n (-1) s) x.2.1.2.1 y.2.1.2.1) _) r) k
        · exact congrFun (congrFun (congrFun (map_add (hom2FromP0Deg1Equiv R i n (-1) s) x.2.1.2.2 y.2.1.2.2) _) r) k
        · exact congrFun (congrFun (congrFun (map_add (hom2FromP0Equiv R i 1 (-2) s) (x.2.2.1 k) (y.2.2.1 k)) _) r) 0
        · exact congrFun (congrFun (congrFun (map_add (hom2FromP0Equiv R i (n + 7) (-2) s) x.2.2.2.2.1 y.2.2.2.2.1) _) r) t
        · exact congrFun (congrFun (congrFun (map_add (hom2FromP0Equiv R i (n + 7) (-2) s) x.2.2.2.2.2 y.2.2.2.2.2) _) r) t
      map_smul' := fun c x ↦ by
        refine Prod.ext (funext fun h ↦ Prod.ext (funext fun k ↦ funext fun r ↦ ?_) (Prod.ext (funext fun k ↦ funext fun r ↦ ?_) (funext fun t ↦ funext fun r ↦ ?_)))
          (funext fun h ↦ Prod.ext (funext fun k ↦ funext fun r ↦ ?_) (Prod.ext (funext fun k ↦ funext fun r ↦ ?_)
            (Prod.ext (funext fun k ↦ funext fun r ↦ ?_) (Prod.ext (funext fun k ↦ funext fun r ↦ ?_)
              (Prod.ext (funext fun t ↦ funext fun r ↦ ?_) (funext fun t ↦ funext fun r ↦ ?_))))))
        · exact congrFun (congrFun (congrFun (map_smul (hom2FromP0Deg1Equiv R i (n + 1) 0 s) c x.1.1) _) r) k
        · exact congrFun (congrFun (congrFun (map_smul (hom2FromP0Deg1Equiv R i (n + 1) 0 s) c x.1.2) _) r) k
        · exact congrFun (congrFun (congrFun (map_smul (hom2FromP0Equiv R i (n + 6) (-1) s) c x.2.2.2.1) _) r) t
        · exact congrFun (congrFun (congrFun (map_smul (hom2FromP0Deg1Equiv R i n (-1) s) c x.2.1.1) _) r) k
        · exact congrFun (congrFun (congrFun (map_smul (hom2FromP0Deg1Equiv R i n (-1) s) c x.2.1.2.1) _) r) k
        · exact congrFun (congrFun (congrFun (map_smul (hom2FromP0Deg1Equiv R i n (-1) s) c x.2.1.2.2) _) r) k
        · exact congrFun (congrFun (congrFun (map_smul (hom2FromP0Equiv R i 1 (-2) s) c (x.2.2.1 k)) _) r) 0
        · exact congrFun (congrFun (congrFun (map_smul (hom2FromP0Equiv R i (n + 7) (-2) s) c x.2.2.2.2.1) _) r) t
        · exact congrFun (congrFun (congrFun (map_smul (hom2FromP0Equiv R i (n + 7) (-2) s) c x.2.2.2.2.2) _) r) t }
  have hIso : GradedIso (fp0Complex R i (n + 3)) (SDR.twoTermComplex (R := R) (q + 1) d1) :=
    { e := eDeg
      comm := fun s (a : FP0X R i (n + 3) s) ↦ by
        symm
        refine Prod.ext (funext fun h ↦ ?_) (funext fun h ↦ ?_)
        · -- `s + 1 = q + 1`, so `s = q`, whence `a = 0` because `FP0X R i (n + 3) q = 0`!
          have hs : s = q := by have := h.down; omega
          subst hs
          have ha0 : a = 0 := by
            apply (eDeg q).injective
            rw [map_zero]
            refine Prod.ext (funext fun hq ↦ ?_) (funext fun hq ↦ ?_) <;> (exfalso; have := hq.down; omega)
          have h0 : ((fp0Complex R i (n + 3)).d q) a = 0 := by rw [ha0]; exact map_zero _
          change ((eDeg (q + 1)) (((fp0Complex R i (n + 3)).d q) a)).1 h = 0
          rw [h0]; exact congrFun (congrArg Prod.fst (map_zero (eDeg (q + 1)))) h
        · -- `s + 1 = q + 2`, so `s = q + 1`.
          have hs : s = q + 1 := by have := h.down; omega
          subst hs
          set x : LayerFX R i (n + 3) (q + 1) := (layerFSplitEquiv R i (n + 3) (q + 1)).symm (0, (a, 0))
          set f : P1Var0 R i (n + 3) (q + 1) := layerFToP1Var R i (n + 3) (q + 1) x
          have hV0 : ∀ (l : P1Label) (v : (graphRaw R i).Carrier),
              (graphRaw R (n + 3)).labelEnd l (p1VVal f v) = p1VVal f ((graphRaw R i).labelEnd l v) :=
            fun _ _ ↦ by rw [p1VVal_layerFToP1Var]; simp
          have h0_ne0 : ∀ (l : P1Label) (hl0 : l.isPin = false) (hl : labelLayer l ≠ 0) v,
              p1AVal f (pA R (withPin := false) l hl0) v = 0 := fun l hl0 hl ↦
            p1AVal_layerFToP1Var_of_ne0 R x ⟨l, hl0⟩ hl
          have h0_iota1 : ∀ v, p1AVal f (aiota1 R) v = 0 := fun v ↦ by
            rw [p1AVal_layerFToP1Var_of_layer0 R x ⟨.iota1, rfl⟩ rfl v]
            have hx0 : x ⟨⟨.iota1, rfl⟩, rfl⟩ = 0 := by
              change (hom2SplitCod0Equiv R _ _ _ _ _ _).symm (0, 0) = 0; exact map_zero _
            rw [hx0, Hom2.toLM_zero, LinearMap.zero_apply, map_zero]
          have h0_rel6 : ∀ (k : Fin 3) v, p1AVal f (ar6 R k) v = 0 := fun k v ↦ by
            rw [p1AVal_layerFToP1Var_of_layer0 R x ⟨.rel6 k, rfl⟩ rfl v]
            have hx0 : x ⟨⟨.rel6 k, rfl⟩, rfl⟩ = 0 := rfl
            rw [hx0, Hom2.toLM_zero, LinearMap.zero_apply, map_zero]
          have h0_rel7_1 : ∀ v, p1AVal f (ar7_1 R) v = 0 := fun v ↦ by
            rw [p1AVal_layerFToP1Var_of_layer0 R x ⟨.rel7_1, rfl⟩ rfl v]
            have hx0 : x ⟨⟨.rel7_1, rfl⟩, rfl⟩ = 0 := rfl
            rw [hx0, Hom2.toLM_zero, LinearMap.zero_apply, map_zero]
          -- Note: `iotaR*` in `a` at degree `q + 1` is zero!
          have h0_iotaR : ∀ (w : Fin 3) v,
              p1AVal f (pA R (withPin := false) (match w with | 0 => .iotaR0 | 1 => .iotaRX | 2 => .iotaRY) (by fin_cases w <;> rfl)) v = 0 := by
            intro w v
            fin_cases w
            · have haR0 : a.2.1.1 = 0 := by
                apply (hom2FromP0Deg1Equiv R i n (-1) (q + 1)).injective
                change hom2FromP0Deg1Equiv R i n (-1) (q + 1) a.2.1.1 = hom2FromP0Deg1Equiv R i n (-1) (q + 1) 0
                rw [map_zero]; funext hq; exfalso; have := hq.down; omega
              rw [p1AVal_layerFToP1Var_of_layer0 R x ⟨.iotaR0, rfl⟩ rfl v]
              have hcomp : x ⟨⟨.iotaR0, rfl⟩, rfl⟩ = 0 := by
                change (hom2SplitCod0Equiv R _ _ _ _ _ _).symm (0, a.2.1.1) = 0
                rw [haR0]; exact map_zero _
              rw [hcomp, Hom2.toLM_zero, LinearMap.zero_apply, map_zero]
            · have haR0 : a.2.1.2.1 = 0 := by
                apply (hom2FromP0Deg1Equiv R i n (-1) (q + 1)).injective
                change hom2FromP0Deg1Equiv R i n (-1) (q + 1) a.2.1.2.1 = hom2FromP0Deg1Equiv R i n (-1) (q + 1) 0
                rw [map_zero]; funext hq; exfalso; have := hq.down; omega
              rw [p1AVal_layerFToP1Var_of_layer0 R x ⟨.iotaRX, rfl⟩ rfl v]
              have hcomp : x ⟨⟨.iotaRX, rfl⟩, rfl⟩ = 0 := by
                change (hom2SplitCod0Equiv R _ _ _ _ _ _).symm (0, a.2.1.2.1) = 0
                rw [haR0]; exact map_zero _
              rw [hcomp, Hom2.toLM_zero, LinearMap.zero_apply, map_zero]
            · have haR0 : a.2.1.2.2 = 0 := by
                apply (hom2FromP0Deg1Equiv R i n (-1) (q + 1)).injective
                change hom2FromP0Deg1Equiv R i n (-1) (q + 1) a.2.1.2.2 = hom2FromP0Deg1Equiv R i n (-1) (q + 1) 0
                rw [map_zero]; funext hq; exfalso; have := hq.down; omega
              rw [p1AVal_layerFToP1Var_of_layer0 R x ⟨.iotaRY, rfl⟩ rfl v]
              have hcomp : x ⟨⟨.iotaRY, rfl⟩, rfl⟩ = 0 := by
                change (hom2SplitCod0Equiv R _ _ _ _ _ _).symm (0, a.2.1.2.2) = 0
                rw [haR0]; exact map_zero _
              rw [hcomp, Hom2.toLM_zero, LinearMap.zero_apply, map_zero]
          have hne_q : ¬ (q + 1 = pSrcQ i) := by omega
          have h0_g_right : ∀ (p : pathAlgebra R (P1V false)) (hp : ∀ v, p1AVal f p v = 0) v,
              p1AVal f (p * ag R) v = 0 := fun p hp ↦ p1AVal_mul_zero_of_both R f hp (h0_ne0 .g rfl (by decide))
          have h0_spa : ∀ v, p1AVal f (spa0 R) v = 0 ∧ p1AVal f (spa1 R) v = 0 ∧ p1AVal f (spa2 R) v = 0 := fun v ↦
            ⟨p1AVal_add_zero R f (p1AVal_mul_zero_of_both R f (h0_ne0 .h0 rfl (by decide)) (h0_ne0 (.abv 0 0) rfl (by decide)))
              (p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_ne0 (.kron 0 true) rfl (by simp [labelLayer]))
                (h0_ne0 .h1 rfl (by decide))) (h0_ne0 (.abvR 0 0) rfl (by decide))) v,
             p1AVal_add_zero R f (p1AVal_neg_zero R f (p1AVal_mul_zero_of_both R f (h0_ne0 .h0 rfl (by decide)) (h0_ne0 (.abv 0 1) rfl (by decide))))
              (p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_ne0 (.kron 0 true) rfl (by simp [labelLayer]))
                (h0_ne0 .h1 rfl (by decide))) (h0_ne0 (.abvR 0 1) rfl (by decide))) v,
             p1AVal_add_zero R f
              (p1AVal_add_zero R f (p1AVal_neg_zero R f (p1AVal_mul_zero_of_both R f (h0_ne0 .h0 rfl (by decide)) (h0_ne0 (.abv 0 2) rfl (by decide))))
                (p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_ne0 (.kron 0 true) rfl (by simp [labelLayer]))
                  (h0_ne0 .h1 rfl (by decide))) (h0_ne0 (.abvR 0 2) rfl (by decide))))
              (p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_ne0 (.kron 0 false) rfl (by simp [labelLayer]))
                (h0_ne0 .h1 rfl (by decide))) (h0_ne0 (.abvR 0 3) rfl (by decide))) v⟩
          have h0_spb : ∀ v, p1AVal f (spb0 R) v = 0 ∧ p1AVal f (spb1 R) v = 0 ∧ p1AVal f (spb2 R) v = 0 := fun v ↦
            ⟨p1AVal_add_zero R f (p1AVal_mul_zero_of_both R f (h0_ne0 .h0 rfl (by decide)) (h0_ne0 (.abv 1 0) rfl (by decide)))
              (p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_ne0 (.kron 0 true) rfl (by simp [labelLayer]))
                (h0_ne0 .h1 rfl (by decide))) (h0_ne0 (.abvR 1 0) rfl (by decide))) v,
             p1AVal_add_zero R f (p1AVal_neg_zero R f (p1AVal_mul_zero_of_both R f (h0_ne0 .h0 rfl (by decide)) (h0_ne0 (.abv 1 1) rfl (by decide))))
              (p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_ne0 (.kron 0 true) rfl (by simp [labelLayer]))
                (h0_ne0 .h1 rfl (by decide))) (h0_ne0 (.abvR 1 1) rfl (by decide))) v,
             p1AVal_add_zero R f
              (p1AVal_add_zero R f (p1AVal_neg_zero R f (p1AVal_mul_zero_of_both R f (h0_ne0 .h0 rfl (by decide)) (h0_ne0 (.abv 1 2) rfl (by decide))))
                (p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_ne0 (.kron 0 true) rfl (by simp [labelLayer]))
                  (h0_ne0 .h1 rfl (by decide))) (h0_ne0 (.abvR 1 2) rfl (by decide))))
              (p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_ne0 (.kron 0 false) rfl (by simp [labelLayer]))
                (h0_ne0 .h1 rfl (by decide))) (h0_ne0 (.abvR 1 3) rfl (by decide))) v⟩
          have h0_pb : ∀ v, p1AVal f (pb0 R) v = 0 ∧ p1AVal f (pb1 R) v = 0 := fun v ↦
            ⟨p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_ne0 .h1 rfl (by decide))
              (h0_ne0 (.kron 1 true) rfl (by simp [labelLayer]))) (h0_ne0 (.abv 1 0) rfl (by decide)) v,
             p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_ne0 .h1 rfl (by decide))
              (h0_ne0 (.kron 1 true) rfl (by simp [labelLayer]))) (h0_ne0 (.abv 1 1) rfl (by decide)) v⟩
          have hiota00_toLM : ∀ r : Fin (pSrcDim0 i),
              ((hom2SplitCod0Equiv R (graphDim0 i 0) (graphDim1 i 0) (r1Dim0_2 (n + 3)) 3 (graphDim1 (n + 3) 2) (0 + (q + 1 - 1))).symm
                (0, a.1.1)).toLM (pSrcVec0 R i r 0) =
              (0, hom2FromP0Deg1Equiv R i (n + 1) 0 (q + 1) a.1.1 ⟨by omega⟩ r) := fun r ↦
            (hom2SplitCod0Equiv_symm_snd_toLM_of_b00_zero R a.1.1 (pSrcVec0 R i r 0)).trans
              (congrArg (Prod.mk 0) (congrArg Prod.snd (hom2FromP0Deg1Equiv_toLM R a.1.1 (by omega : q + 1 = pSrcQ i + 1 - 0) r)))
          have hiota01_toLM : ∀ r : Fin (pSrcDim0 i),
              ((hom2SplitCod0Equiv R (graphDim0 i 0) (graphDim1 i 0) (r1Dim0_2 (n + 3)) 3 (graphDim1 (n + 3) 2) (0 + (q + 1 - 1))).symm
                (0, a.1.2)).toLM (pSrcVec0 R i r 0) =
              (0, hom2FromP0Deg1Equiv R i (n + 1) 0 (q + 1) a.1.2 ⟨by omega⟩ r) := fun r ↦
            (hom2SplitCod0Equiv_symm_snd_toLM_of_b00_zero R a.1.2 (pSrcVec0 R i r 0)).trans
              (congrArg (Prod.mk 0) (congrArg Prod.snd (hom2FromP0Deg1Equiv_toLM R a.1.2 (by omega : q + 1 = pSrcQ i + 1 - 0) r)))
          have hmul_kron1_00 : ∀ (isX : Bool) (r : Fin (pSrcDim0 i)) (k : Fin n),
              (p1AVal f (aiota00 R * pA R (withPin := false) (.kron 1 isX) rfl) (pSrcVec0 R i r) 3).2 k =
              (if isX then dualMulX R n else dualMulY R n)
                (hom2FromP0Deg1Equiv R i (n + 1) 0 (q + 1) a.1.1 ⟨by omega⟩ r) k := fun isX r k ↦ by
            rw [p1AVal_mul_path, h0_ne0 (.kron 1 isX) rfl (by simp [labelLayer]), zero_add, P1ZeroDiffRaw.action_pA,
              p1AVal_layerFToP1Var_of_layer0 R x ⟨.iota00, rfl⟩ rfl]
            have hcomp : x ⟨⟨.iota00, rfl⟩, rfl⟩ = (hom2SplitCod0Equiv R _ _ _ _ _ _).symm (0, a.1.1) := rfl
            rw [hcomp]
            dsimp only [P1Label.src, P1Label.tgt]
            rw [hiota00_toLM r, graphRaw_kron1_on_deg1_ge3]
            cases isX <;> rfl
          have hmul_kron1_01 : ∀ (isX : Bool) (r : Fin (pSrcDim0 i)) (k : Fin n),
              (p1AVal f (aiota01 R * pA R (withPin := false) (.kron 1 isX) rfl) (pSrcVec0 R i r) 3).2 k =
              (if isX then dualMulX R n else dualMulY R n)
                (hom2FromP0Deg1Equiv R i (n + 1) 0 (q + 1) a.1.2 ⟨by omega⟩ r) k := fun isX r k ↦ by
            rw [p1AVal_mul_path, h0_ne0 (.kron 1 isX) rfl (by simp [labelLayer]), zero_add, P1ZeroDiffRaw.action_pA,
              p1AVal_layerFToP1Var_of_layer0 R x ⟨.iota01, rfl⟩ rfl]
            have hcomp : x ⟨⟨.iota01, rfl⟩, rfl⟩ = (hom2SplitCod0Equiv R _ _ _ _ _ _).symm (0, a.1.2) := rfl
            rw [hcomp]
            dsimp only [P1Label.src, P1Label.tgt]
            rw [hiota01_toLM r, graphRaw_kron1_on_deg1_ge3]
            cases isX <;> rfl
          refine Prod.ext (funext fun k ↦ funext fun r ↦ ?_)
            (Prod.ext (funext fun k ↦ funext fun r ↦ ?_)
              (Prod.ext (funext fun k ↦ funext fun r ↦ ?_)
                (Prod.ext (funext fun k ↦ funext fun r ↦ ?_)
                  (Prod.ext (funext fun t ↦ funext fun r ↦ ?_) (funext fun t ↦ funext fun r ↦ ?_)))))
          · -- `iotaR0_P`
            change hom2FromP0Deg1Equiv R i n (-1) (q + 1 + 1)
              ((hom2SplitCod0Equiv R (graphDim0 i 0) (graphDim1 i 0) 0 4 n (-1 + (q + 1 + 1 - 1))
                ((p1VarToCoord R i (n + 3) (q + 1 + 1) (p1VarD f)).2 ⟨.iotaR0, rfl⟩)).2) ⟨by omega⟩ r k =
              (d1 (fun k r ↦ hom2FromP0Deg1Equiv R i (n + 1) 0 (q + 1) a.1.1 ⟨by omega⟩ r k,
                   fun k r ↦ hom2FromP0Deg1Equiv R i (n + 1) 0 (q + 1) a.1.2 ⟨by omega⟩ r k,
                   fun t r ↦ hom2FromP0Equiv R i (n + 6) (-1) (q + 1) a.2.2.2.1 ⟨by omega⟩ r t)).1 k r
            have hstep := p1VarD_coord_p0_deg1 R f ⟨.iotaR0, rfl⟩ rfl (hV0 .iotaR0) (by dsimp [P1Label.deg]; omega) r k
            refine (hom2FromP0Deg1Equiv_split_P R _ ⟨by omega⟩ r k).trans (hstep.trans ?_)
            simp only [hne_q, q, ↓reduceIte, one_mul]
            dsimp only [p1LabelBoundary, d1, mkLM, mkLM', LinearMap.coe_mk, AddHom.coe_mk]
            rw [p1AVal_sub_path, Pi.sub_apply, Prod.snd_sub, Pi.sub_apply]
            change (p1AVal f (aiota00 R * xR R) (pSrcVec0 R i r) 3).2 k - (p1AVal f (aiota01 R * yR R) (pSrcVec0 R i r) 3).2 k = _
            rw [hmul_kron1_00 true r k, hmul_kron1_01 false r k]
            simp [dualMulX, dualMulY, mkLM, mkLM']; rfl
          · -- `iotaRX_P`
            change hom2FromP0Deg1Equiv R i n (-1) (q + 1 + 1)
              ((hom2SplitCod0Equiv R (graphDim0 i 0) (graphDim1 i 0) 0 4 n (-1 + (q + 1 + 1 - 1))
                ((p1VarToCoord R i (n + 3) (q + 1 + 1) (p1VarD f)).2 ⟨.iotaRX, rfl⟩)).2) ⟨by omega⟩ r k =
              (d1 (fun k r ↦ hom2FromP0Deg1Equiv R i (n + 1) 0 (q + 1) a.1.1 ⟨by omega⟩ r k,
                   fun k r ↦ hom2FromP0Deg1Equiv R i (n + 1) 0 (q + 1) a.1.2 ⟨by omega⟩ r k,
                   fun t r ↦ hom2FromP0Equiv R i (n + 6) (-1) (q + 1) a.2.2.2.1 ⟨by omega⟩ r t)).2.1 k r
            have hstep := p1VarD_coord_p0_deg1 R f ⟨.iotaRX, rfl⟩ rfl (hV0 .iotaRX) (by dsimp [P1Label.deg]; omega) r k
            refine (hom2FromP0Deg1Equiv_split_P R _ ⟨by omega⟩ r k).trans (hstep.trans ?_)
            simp only [hne_q, q, ↓reduceIte, one_mul]
            dsimp only [p1LabelBoundary, d1, mkLM, mkLM', LinearMap.coe_mk, AddHom.coe_mk]
            rw [p1AVal_sub_path, p1AVal_mul_zero_of_both R f (h0_ne0 (.kron 0 true) rfl (by simp [labelLayer])) h0_iota1, sub_zero]
            change (p1AVal f (aiota01 R * xR R) (pSrcVec0 R i r) 3).2 k = _
            rw [hmul_kron1_01 true r k]
            simp [dualMulX, mkLM, mkLM']; rfl
          · -- `iotaRY_P`
            change hom2FromP0Deg1Equiv R i n (-1) (q + 1 + 1)
              ((hom2SplitCod0Equiv R (graphDim0 i 0) (graphDim1 i 0) 0 4 n (-1 + (q + 1 + 1 - 1))
                ((p1VarToCoord R i (n + 3) (q + 1 + 1) (p1VarD f)).2 ⟨.iotaRY, rfl⟩)).2) ⟨by omega⟩ r k =
              (d1 (fun k r ↦ hom2FromP0Deg1Equiv R i (n + 1) 0 (q + 1) a.1.1 ⟨by omega⟩ r k,
                   fun k r ↦ hom2FromP0Deg1Equiv R i (n + 1) 0 (q + 1) a.1.2 ⟨by omega⟩ r k,
                   fun t r ↦ hom2FromP0Equiv R i (n + 6) (-1) (q + 1) a.2.2.2.1 ⟨by omega⟩ r t)).2.2.1 k r
            have hstep := p1VarD_coord_p0_deg1 R f ⟨.iotaRY, rfl⟩ rfl (hV0 .iotaRY) (by dsimp [P1Label.deg]; omega) r k
            refine (hom2FromP0Deg1Equiv_split_P R _ ⟨by omega⟩ r k).trans (hstep.trans ?_)
            simp only [hne_q, q, ↓reduceIte, one_mul]
            dsimp only [p1LabelBoundary, d1, mkLM, mkLM', LinearMap.coe_mk, AddHom.coe_mk]
            rw [p1AVal_sub_path, p1AVal_mul_zero_of_both R f (h0_ne0 (.kron 0 false) rfl (by simp [labelLayer])) h0_iota1, sub_zero]
            change (p1AVal f (aiota00 R * yR R) (pSrcVec0 R i r) 3).2 k = _
            rw [hmul_kron1_00 false r k]
            simp [dualMulY, mkLM, mkLM']; rfl
          · -- `rel6S k`
            have hstep := hom2FromP0Equiv_p1VarD R f ⟨.rel6S k, rfl⟩ rfl rfl (hV0 (.rel6S k))
              (by dsimp [P1Label.deg]; omega) r 0
            change hom2FromP0Equiv R i 1 (-2) (q + 1 + 1) ((p1VarToCoord R i (n + 3) (q + 1 + 1) (p1VarD f)).2 ⟨.rel6S k, rfl⟩) _ r 0 =
              (d1 (fun k r ↦ hom2FromP0Deg1Equiv R i (n + 1) 0 (q + 1) a.1.1 ⟨by omega⟩ r k,
                   fun k r ↦ hom2FromP0Deg1Equiv R i (n + 1) 0 (q + 1) a.1.2 ⟨by omega⟩ r k,
                   fun t r ↦ hom2FromP0Equiv R i (n + 6) (-1) (q + 1) a.2.2.2.1 ⟨by omega⟩ r t)).2.2.2.1 k r
            rw [hstep]; simp only [hne_q, q, ↓reduceIte, one_mul]
            have hr6_0 : ∀ (isX : Bool) (c : Fin 3) v,
                p1AVal f (pA R (withPin := false) (.kron 0 isX) rfl * ar6 R c) v = 0 := fun isX c ↦
              p1AVal_mul_zero_of_both R f (h0_ne0 (.kron 0 isX) rfl (by simp [labelLayer])) (h0_rel6 c)
            have hiR_a_0 : ∀ (w : Fin 3) (c : Fin 3) v,
                p1AVal f (pA R (withPin := false) (match w with | 0 => .iotaR0 | 1 => .iotaRX | 2 => .iotaRY) (by fin_cases w <;> rfl) *
                  (aa R c - av R c) * at_ R) v = 0 := fun w c ↦
              p1AVal_mul_zero_of_both R f
                (p1AVal_mul_zero_of_both R f (h0_iotaR w)
                  (p1AVal_sub_zero R f (h0_ne0 (.abv 0 c) rfl (by simp [labelLayer])) (h0_ne0 (.abv 2 c) rfl (by simp [labelLayer]))))
                (h0_ne0 .t rfl (by decide))
            have haR_val00 : ∀ c : Fin 4,
                (p1AVal f (aiota00 R * (aaR R c - avR R c) * at_ R) (pSrcVec0 R i r) 5).1 0 =
                if c.1 = 0 then hom2FromP0Deg1Equiv R i (n + 1) 0 (q + 1) a.1.1 ⟨by omega⟩ r 0 else 0 := fun c ↦ by
              rw [p1AVal_mul_path, h0_ne0 .t rfl (by decide), zero_add, P1ZeroDiffRaw.action_pA,
                mul_sub, p1AVal_sub_path,
                p1AVal_mul_path, h0_ne0 (.abvR 0 c) rfl (labelLayer_abvR_ne_zero 0 c), zero_add, P1ZeroDiffRaw.action_pA,
                p1AVal_mul_path, h0_ne0 (.abvR 2 c) rfl (labelLayer_abvR_ne_zero 2 c), zero_add,
                P1ZeroDiffRaw.action_pA, graphRaw_act_zero_of_zeroLabel R (n + 3) (.abvR 2 c) rfl, LinearMap.zero_apply,
                sub_zero, p1AVal_layerFToP1Var_of_layer0 R x ⟨.iota00, rfl⟩ rfl]
              have hcomp : x ⟨⟨.iota00, rfl⟩, rfl⟩ = (hom2SplitCod0Equiv R _ _ _ _ _ _).symm (0, a.1.1) := rfl
              rw [hcomp]; dsimp only [P1Label.src, P1Label.tgt]; rw [hiota00_toLM r]
              exact graphRaw_aR_t_on_deg1_ge3 R n c _
            have haR_val01 : ∀ c : Fin 4,
                (p1AVal f (aiota01 R * (aaR R c - avR R c) * at_ R) (pSrcVec0 R i r) 5).1 0 =
                if c.1 = 0 then hom2FromP0Deg1Equiv R i (n + 1) 0 (q + 1) a.1.2 ⟨by omega⟩ r 0 else 0 := fun c ↦ by
              rw [p1AVal_mul_path, h0_ne0 .t rfl (by decide), zero_add, P1ZeroDiffRaw.action_pA,
                mul_sub, p1AVal_sub_path,
                p1AVal_mul_path, h0_ne0 (.abvR 0 c) rfl (labelLayer_abvR_ne_zero 0 c), zero_add, P1ZeroDiffRaw.action_pA,
                p1AVal_mul_path, h0_ne0 (.abvR 2 c) rfl (labelLayer_abvR_ne_zero 2 c), zero_add,
                P1ZeroDiffRaw.action_pA, graphRaw_act_zero_of_zeroLabel R (n + 3) (.abvR 2 c) rfl, LinearMap.zero_apply,
                sub_zero, p1AVal_layerFToP1Var_of_layer0 R x ⟨.iota01, rfl⟩ rfl]
              have hcomp : x ⟨⟨.iota01, rfl⟩, rfl⟩ = (hom2SplitCod0Equiv R _ _ _ _ _ _).symm (0, a.1.2) := rfl
              rw [hcomp]; dsimp only [P1Label.src, P1Label.tgt]; rw [hiota01_toLM r]
              exact graphRaw_aR_t_on_deg1_ge3 R n c _
            fin_cases k
            · dsimp only [p1LabelBoundary, d1, mkLM, mkLM', LinearMap.coe_mk, AddHom.coe_mk]
              rw [p1AVal_sub_path, hr6_0 false 0, zero_sub, p1AVal_sub_path, h0_g_right _ (fun v ↦ (h0_spa v).1),
                sub_zero, p1AVal_add_path, p1AVal_neg_zero R f (hiR_a_0 2 0), zero_add]
              change -((p1AVal f (aiota00 R * (aaR R 0 - avR R 0) * at_ R) (pSrcVec0 R i r) 5).1 0) = _
              rw [haR_val00 0]; simp; rfl
            · dsimp only [p1LabelBoundary, d1, mkLM, mkLM', LinearMap.coe_mk, AddHom.coe_mk]
              rw [p1AVal_sub_path, hr6_0 false 1, zero_sub, p1AVal_add_path,
                h0_g_right _ (h0_ne0 (.mnR 0 false) rfl (by decide)), add_zero, p1AVal_add_path,
                p1AVal_add_path, hiR_a_0 0 0, add_zero, p1AVal_sub_path, p1AVal_neg_zero R f (hiR_a_0 2 1), zero_sub]
              change -(-((p1AVal f (aiota00 R * (aaR R 1 - avR R 1) * at_ R) (pSrcVec0 R i r) 5).1 0) +
                (p1AVal f (aiota01 R * (aaR R 0 - avR R 0) * at_ R) (pSrcVec0 R i r) 5).1 0) = _
              rw [haR_val00 1, haR_val01 0]; simp; rfl
            · dsimp only [p1LabelBoundary, d1, mkLM, mkLM', LinearMap.coe_mk, AddHom.coe_mk]
              rw [p1AVal_sub_path, hr6_0 true 1, zero_sub, p1AVal_add_path,
                h0_g_right _ (h0_ne0 (.mnR 0 true) rfl (by decide)), add_zero, p1AVal_add_path,
                p1AVal_sub_path, hiR_a_0 0 2, sub_zero, p1AVal_add_path, p1AVal_neg_zero R f (hiR_a_0 1 1), zero_add]
              change -((p1AVal f (aiota01 R * (aaR R 2 - avR R 2) * at_ R) (pSrcVec0 R i r) 5).1 0 +
                (p1AVal f (aiota00 R * (aaR R 3 - avR R 3) * at_ R) (pSrcVec0 R i r) 5).1 0) = _
              rw [haR_val01 2, haR_val00 3]; simp
            · dsimp only [p1LabelBoundary, d1, mkLM, mkLM', LinearMap.coe_mk, AddHom.coe_mk]
              rw [p1AVal_sub_path, hr6_0 true 2, zero_sub, p1AVal_sub_path,
                h0_g_right _ (fun v ↦ (h0_spa v).2.2), sub_zero, p1AVal_add_path,
                p1AVal_neg_zero R f (hiR_a_0 1 2), zero_add]
              change -((p1AVal f (aiota01 R * (aaR R 3 - avR R 3) * at_ R) (pSrcVec0 R i r) 5).1 0) = _
              rw [haR_val01 3]; simp
            · dsimp only [p1LabelBoundary, d1, mkLM, mkLM', LinearMap.coe_mk, AddHom.coe_mk]
              rw [p1AVal_sub_path, p1AVal_sub_zero R f (hr6_0 true 0) (hr6_0 false 2), zero_sub,
                p1AVal_sub_path, h0_g_right _ (fun v ↦ (h0_spa v).2.1), sub_zero, p1AVal_add_path,
                p1AVal_sub_path, hiR_a_0 0 1, sub_zero, p1AVal_add_path, p1AVal_add_path,
                p1AVal_neg_zero R f (hiR_a_0 1 0), zero_add, hiR_a_0 2 2, zero_add]
              change -((p1AVal f (aiota01 R * (aaR R 1 - avR R 1) * at_ R) (pSrcVec0 R i r) 5).1 0 +
                (p1AVal f (aiota00 R * (aaR R 2 - avR R 2) * at_ R) (pSrcVec0 R i r) 5).1 0) = _
              rw [haR_val01 1, haR_val00 2]; simp
          · -- `rel7S true t`
            have hstep := hom2FromP0Equiv_p1VarD R f ⟨.rel7S true, rfl⟩ rfl rfl (hV0 (.rel7S true))
              (by dsimp [P1Label.deg]; omega) r t
            change hom2FromP0Equiv R i (n + 7) (-2) (q + 1 + 1) ((p1VarToCoord R i (n + 3) (q + 1 + 1) (p1VarD f)).2 ⟨.rel7S true, rfl⟩) _ r t =
              (d1 (fun k r ↦ hom2FromP0Deg1Equiv R i (n + 1) 0 (q + 1) a.1.1 ⟨by omega⟩ r k,
                   fun k r ↦ hom2FromP0Deg1Equiv R i (n + 1) 0 (q + 1) a.1.2 ⟨by omega⟩ r k,
                   fun t r ↦ hom2FromP0Equiv R i (n + 6) (-1) (q + 1) a.2.2.2.1 ⟨by omega⟩ r t)).2.2.2.2.1 t r
            rw [hstep]; simp only [hne_q, q, ↓reduceIte, one_mul]
            dsimp only [p1LabelBoundary, d1, mkLM, mkLM', LinearMap.coe_mk, AddHom.coe_mk]
            have hdot0 : ∀ v, p1AVal f (dot3 R (ab R) (at_ R) (aq0 R)) v = 0 := by
              dsimp only [dot3]
              refine p1AVal_add_zero R f (p1AVal_add_zero R f ?_ ?_) ?_
              all_goals
                exact p1AVal_mul_zero_of_both R f
                  (p1AVal_mul_zero_of_both R f (h0_ne0 (.abv 1 _) rfl (by decide)) (h0_ne0 .t rfl (by decide)))
                  (h0_ne0 (.q 0 _) rfl (by decide))
            have htele0 : ∀ v, p1AVal f (tele3 R (ab R) (abR R) (at_ R) (aq0 R) (aq0R R)) v = 0 := by
              dsimp only [tele3]
              have h1 : ∀ (k : Fin 4) (r' : Fin 3) (isX : Bool) v,
                  p1AVal f (abR R k * at_ R * aq0 R r' * pA R (withPin := false) (.kron 2 isX) rfl) v = 0 := fun k r' isX ↦
                p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f
                  (h0_ne0 (.abvR 1 k) rfl (by simp [labelLayer])) (h0_ne0 .t rfl (by decide))) (h0_ne0 (.q 0 r') rfl (by simp [labelLayer])))
                  (h0_ne0 (.kron 2 isX) rfl (by simp [labelLayer]))
              have h2 : ∀ (r' : Fin 3) (s' : Fin 2) v,
                  p1AVal f (xR R * ab R r' * at_ R * aq0R R s') v = 0 := fun r' s' ↦
                p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f
                  (h0_ne0 (.kron 1 true) rfl (by simp [labelLayer])) (h0_ne0 (.abv 1 r') rfl (by simp [labelLayer])))
                  (h0_ne0 .t rfl (by decide))) (h0_ne0 (.qR 0 s') rfl (by simp [labelLayer]))
              exact p1AVal_sub_zero R f (p1AVal_sub_zero R f (p1AVal_sub_zero R f (h1 0 0 true) (h1 3 2 false))
                (p1AVal_add_zero R f (h1 1 1 true) (h2 0 0))) (p1AVal_add_zero R f (h1 2 2 true) (h2 1 1))
            have htail0 : ∀ v, p1AVal f (-(xP R * pb0 R * ag R * aq1R R 0) +
                aNR R true * ag R * aq1 R 1 * yQ R - spb2 R * ag R * aq1 R 2 * yQ R) v = 0 :=
              p1AVal_sub_zero R f
                (p1AVal_add_zero R f
                  (p1AVal_neg_zero R f (p1AVal_mul_zero_of_both R f
                    (h0_g_right _ (p1AVal_mul_zero_of_both R f (h0_ne0 (.kron 0 true) rfl (by simp [labelLayer])) (fun v ↦ (h0_pb v).1)))
                    (h0_ne0 (.qR 1 0) rfl (by decide))))
                  (p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_g_right _ (h0_ne0 (.mnR 1 true) rfl (by decide)))
                    (h0_ne0 (.q 1 1) rfl (by decide))) (h0_ne0 (.kron 2 false) rfl (by simp [labelLayer]))))
                (p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_g_right _ (fun v ↦ (h0_spb v).2.2))
                  (h0_ne0 (.q 1 2) rfl (by decide))) (h0_ne0 (.kron 2 false) rfl (by simp [labelLayer])))
            rw [p1AVal_sub_path, p1AVal_sub_path,
              p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_ne0 (.kron 0 true) rfl (by simp [labelLayer])) h0_rel7_1)
                (h0_ne0 (.kron 2 false) rfl (by simp [labelLayer])),
              sub_zero, p1AVal_add_path, htail0, add_zero, p1AVal_add_path,
              p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_iotaR 1) hdot0) (h0_ne0 (.kron 2 false) rfl (by simp [labelLayer])),
              add_zero, p1AVal_add_path,
              p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_iotaR 0) hdot0) (h0_ne0 (.kron 2 true) rfl (by simp [labelLayer])),
              zero_add]
            have hr7_x : (p1AVal f (ar7_0 R * xQ R) (pSrcVec0 R i r) 7).1 t =
                if h : t.1 < n + 6 then hom2FromP0Equiv R i (n + 6) (-1) (q + 1) a.2.2.2.1 ⟨by omega⟩ r ⟨t.1, h⟩ else 0 := by
              rw [p1AVal_mul_path, h0_ne0 (.kron 2 true) rfl (by simp [labelLayer]), zero_add, P1ZeroDiffRaw.action_pA,
                p1AVal_layerFToP1Var_of_layer0 R x ⟨.rel7_0, rfl⟩ rfl]
              have hcomp : x ⟨⟨.rel7_0, rfl⟩, rfl⟩ = a.2.2.2.1 := rfl
              rw [hcomp, hom2FromP0Equiv_toLM R a.2.2.2.1 (by omega : q + 1 = pSrcQ i - (-1)) r, graphRaw_kron2_on_6]
              simp [polyMulX, mkLM, mkLM']
            have htele1 : (p1AVal f (aiota01 R * tele3 R (ab R) (abR R) (at_ R) (aq0 R) (aq0R R)) (pSrcVec0 R i r) 7).1 t =
                if t.1 = n + 6 then -(hom2FromP0Deg1Equiv R i (n + 1) 0 (q + 1) a.1.2 ⟨by omega⟩ r ⟨n, by omega⟩) else 0 := by
              rw [p1AVal_mul_path, htele0, zero_add, p1AVal_layerFToP1Var_of_layer0 R x ⟨.iota01, rfl⟩ rfl]
              have hcomp : x ⟨⟨.iota01, rfl⟩, rfl⟩ = (hom2SplitCod0Equiv R _ _ _ _ _ _).symm (0, a.1.2) := rfl
              rw [hcomp]; dsimp only [P1Label.src, P1Label.tgt]; rw [hiota01_toLM r]
              exact graphRaw_tele3_on_deg1_ge3 R n _ t
            change (p1AVal f (ar7_0 R * xQ R) (pSrcVec0 R i r) 7).1 t -
              (p1AVal f (aiota01 R * tele3 R (ab R) (abR R) (at_ R) (aq0 R) (aq0R R)) (pSrcVec0 R i r) 7).1 t = _
            rw [hr7_x, htele1]
            by_cases ht6 : t.1 = n + 6 <;> (simp [ht6]; rfl)
          · -- `rel7S false t`
            have hstep := hom2FromP0Equiv_p1VarD R f ⟨.rel7S false, rfl⟩ rfl rfl (hV0 (.rel7S false))
              (by dsimp [P1Label.deg]; omega) r t
            change hom2FromP0Equiv R i (n + 7) (-2) (q + 1 + 1) ((p1VarToCoord R i (n + 3) (q + 1 + 1) (p1VarD f)).2 ⟨.rel7S false, rfl⟩) _ r t =
              (d1 (fun k r ↦ hom2FromP0Deg1Equiv R i (n + 1) 0 (q + 1) a.1.1 ⟨by omega⟩ r k,
                   fun k r ↦ hom2FromP0Deg1Equiv R i (n + 1) 0 (q + 1) a.1.2 ⟨by omega⟩ r k,
                   fun t r ↦ hom2FromP0Equiv R i (n + 6) (-1) (q + 1) a.2.2.2.1 ⟨by omega⟩ r t)).2.2.2.2.2 t r
            rw [hstep]; simp only [hne_q, q, ↓reduceIte, one_mul]
            dsimp only [p1LabelBoundary, d1, mkLM, mkLM', LinearMap.coe_mk, AddHom.coe_mk]
            have hdot0 : ∀ v, p1AVal f (dot3 R (ab R) (at_ R) (aq0 R)) v = 0 := by
              dsimp only [dot3]
              refine p1AVal_add_zero R f (p1AVal_add_zero R f ?_ ?_) ?_
              all_goals
                exact p1AVal_mul_zero_of_both R f
                  (p1AVal_mul_zero_of_both R f (h0_ne0 (.abv 1 _) rfl (by decide)) (h0_ne0 .t rfl (by decide)))
                  (h0_ne0 (.q 0 _) rfl (by decide))
            have htele0 : ∀ v, p1AVal f (tele3 R (ab R) (abR R) (at_ R) (aq0 R) (aq0R R)) v = 0 := by
              dsimp only [tele3]
              have h1 : ∀ (k : Fin 4) (r' : Fin 3) (isX : Bool) v,
                  p1AVal f (abR R k * at_ R * aq0 R r' * pA R (withPin := false) (.kron 2 isX) rfl) v = 0 := fun k r' isX ↦
                p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f
                  (h0_ne0 (.abvR 1 k) rfl (by simp [labelLayer])) (h0_ne0 .t rfl (by decide))) (h0_ne0 (.q 0 r') rfl (by simp [labelLayer])))
                  (h0_ne0 (.kron 2 isX) rfl (by simp [labelLayer]))
              have h2 : ∀ (r' : Fin 3) (s' : Fin 2) v,
                  p1AVal f (xR R * ab R r' * at_ R * aq0R R s') v = 0 := fun r' s' ↦
                p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f
                  (h0_ne0 (.kron 1 true) rfl (by simp [labelLayer])) (h0_ne0 (.abv 1 r') rfl (by simp [labelLayer])))
                  (h0_ne0 .t rfl (by decide))) (h0_ne0 (.qR 0 s') rfl (by simp [labelLayer]))
              exact p1AVal_sub_zero R f (p1AVal_sub_zero R f (p1AVal_sub_zero R f (h1 0 0 true) (h1 3 2 false))
                (p1AVal_add_zero R f (h1 1 1 true) (h2 0 0))) (p1AVal_add_zero R f (h1 2 2 true) (h2 1 1))
            have htail0 : ∀ v, p1AVal f (spb1 R * ag R * aq1 R 1 * yQ R +
                yP R * pb1 R * ag R * aq1R R 1 - spb0 R * ag R * aq1 R 0 * xQ R +
                aNR R false * ag R * aq1 R 1 * xQ R) v = 0 :=
              p1AVal_add_zero R f
                (p1AVal_sub_zero R f
                  (p1AVal_add_zero R f
                    (p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_g_right _ (fun v ↦ (h0_spb v).2.1))
                      (h0_ne0 (.q 1 1) rfl (by decide))) (h0_ne0 (.kron 2 false) rfl (by simp [labelLayer])))
                    (p1AVal_mul_zero_of_both R f
                      (h0_g_right _ (p1AVal_mul_zero_of_both R f (h0_ne0 (.kron 0 false) rfl (by simp [labelLayer])) (fun v ↦ (h0_pb v).2)))
                      (h0_ne0 (.qR 1 1) rfl (by decide))))
                  (p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_g_right _ (fun v ↦ (h0_spb v).1))
                    (h0_ne0 (.q 1 0) rfl (by decide))) (h0_ne0 (.kron 2 true) rfl (by simp [labelLayer]))))
                (p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_g_right _ (h0_ne0 (.mnR 1 false) rfl (by decide)))
                  (h0_ne0 (.q 1 1) rfl (by decide))) (h0_ne0 (.kron 2 true) rfl (by simp [labelLayer])))
            rw [p1AVal_sub_path, p1AVal_sub_path,
              p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_ne0 (.kron 0 false) rfl (by simp [labelLayer])) h0_rel7_1)
                (h0_ne0 (.kron 2 true) rfl (by simp [labelLayer])),
              sub_zero, p1AVal_add_path, htail0, add_zero, p1AVal_add_path,
              p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_iotaR 2) hdot0) (h0_ne0 (.kron 2 true) rfl (by simp [labelLayer])),
              add_zero, p1AVal_neg_path]
            have hr7_y : (p1AVal f (ar7_0 R * yQ R) (pSrcVec0 R i r) 7).1 t =
                if h : 0 < t.1 then hom2FromP0Equiv R i (n + 6) (-1) (q + 1) a.2.2.2.1 ⟨by omega⟩ r ⟨t.1 - 1, by omega⟩ else 0 := by
              rw [p1AVal_mul_path, h0_ne0 (.kron 2 false) rfl (by simp [labelLayer]), zero_add, P1ZeroDiffRaw.action_pA,
                p1AVal_layerFToP1Var_of_layer0 R x ⟨.rel7_0, rfl⟩ rfl]
              have hcomp : x ⟨⟨.rel7_0, rfl⟩, rfl⟩ = a.2.2.2.1 := rfl
              rw [hcomp, hom2FromP0Equiv_toLM R a.2.2.2.1 (by omega : q + 1 = pSrcQ i - (-1)) r, graphRaw_kron2_on_6]
              simp [polyMulY, mkLM, mkLM']
            have htele00 : (p1AVal f (aiota00 R * tele3 R (ab R) (abR R) (at_ R) (aq0 R) (aq0R R)) (pSrcVec0 R i r) 7).1 t =
                if t.1 = n + 6 then -(hom2FromP0Deg1Equiv R i (n + 1) 0 (q + 1) a.1.1 ⟨by omega⟩ r ⟨n, by omega⟩) else 0 := by
              rw [p1AVal_mul_path, htele0, zero_add, p1AVal_layerFToP1Var_of_layer0 R x ⟨.iota00, rfl⟩ rfl]
              have hcomp : x ⟨⟨.iota00, rfl⟩, rfl⟩ = (hom2SplitCod0Equiv R _ _ _ _ _ _).symm (0, a.1.1) := rfl
              rw [hcomp]; dsimp only [P1Label.src, P1Label.tgt]; rw [hiota00_toLM r]
              exact graphRaw_tele3_on_deg1_ge3 R n _ t
            change (p1AVal f (ar7_0 R * yQ R) (pSrcVec0 R i r) 7).1 t -
              -((p1AVal f (aiota00 R * tele3 R (ab R) (abR R) (at_ R) (aq0 R) (aq0R R)) (pSrcVec0 R i r) 7).1 t) = _
            rw [hr7_y, htele00]
            by_cases ht6 : t.1 = n + 6 <;> (simp [ht6, sub_eq_add_neg]; rfl) }
  exact ((SDR.ofIso hIso).trans
    (SDR.splitInjSDR (q + 1) d1 ret sec pi hret_d1 hpi_sec hpi_d1 hdecomp)).trans
    (SDR.ofIso (singleComplexCastIso R (by omega : q + 1 + 1 = pSrcQ i + 2) _))

/-- Unified contraction of `fp0Complex R i j` onto
`singleComplex (pSrcQ i + 2) (Fin (2 * j + 5) → Fin (pSrcDim0 i) → R)` for ALL `i, j : ℕ`. -/
def w0SDR (i j : ℕ) :
    SDR (fp0Complex R i j) (SDR.singleComplex (R := R) (pSrcQ i + 2) (Fin (2 * j + 5) → Fin (pSrcDim0 i) → R)) :=
  match j with
  | 0 => w0SDR_le2 R i 0 (by omega)
  | 1 => w0SDR_le2 R i 1 (by omega)
  | 2 => w0SDR_le2 R i 2 (by omega)
  | n + 3 => w0SDR_ge3 R i n

/-- Action of `xP` (`kron 0 true`) / `yP` (`kron 0 false`) on `pSrcVec0 R i r`, expressed as a
linear functional on `v : Fin (pSrcDim1 i) → R`. -/
def xPAct (i : ℕ) (v : Fin (pSrcDim1 i) → R) (r : Fin (pSrcDim0 i)) : R :=
  match i, r with
  | 0, _ => v 0
  | 1, r => r.elim0
  | m + 2, r => if h : r.1 < m then v ⟨r.1, h⟩ else 0

def yPAct (i : ℕ) (v : Fin (pSrcDim1 i) → R) (r : Fin (pSrcDim0 i)) : R :=
  match i, r with
  | 0, _ => v 1
  | 1, r => r.elim0
  | m + 2, r => if h : 0 < r.1 then v ⟨r.1 - 1, by have := r.2; dsimp [pSrcDim0, pSrcDim1] at this ⊢; omega⟩ else 0

/-- Action of `kron 0 isX` on `pSrcVec0 R i r`. -/
private lemma graphRaw_kron0_on_pSrcVec0 (i : ℕ) (isX : Bool) (r : Fin (pSrcDim0 i)) :
    ((graphRaw R i).action false (pA R (withPin := false) (.kron 0 isX) rfl)).unop (pSrcVec0 R i r) =
    match i, r with
    | 0, _ => pSrcVec1 R 0 (if isX then 0 else 1)
    | 1, r => r.elim0
    | m + 2, r =>
      if isX then (if h : r.1 < m then pSrcVec1 R (m + 2) ⟨r.1, h⟩ else 0)
      else (if h : 0 < r.1 then pSrcVec1 R (m + 2) ⟨r.1 - 1, by have := r.2; dsimp [pSrcDim0, pSrcDim1] at this ⊢; omega⟩ else 0) := by
  rw [P1ZeroDiffRaw.action_pA]
  cases i with
  | zero =>
    fin_cases r
    funext w; by_cases hw : w = 1
    · subst hw; rw [(graphRaw R 0).labelEnd_apply_self]
      change (if h : (0 : ℤ) = 0 then (graphAct00 R 0 (.kron 0 isX) rfl _, graphAct11 R 0 (.kron 0 isX) rfl _) else _) = _
      simp only [↓reduceDIte, pSrcVec0, pSrcVec1]
      dsimp only [P1Label.tgt]
      rw [singleV_apply_self, singleV_apply_self]
      cases isX
      · refine Prod.ext (funext fun t ↦ ?_) (funext fun t ↦ t.elim0)
        fin_cases t <;> simp [graphAct00, polyMulY, mkLM, Pi.single_apply]
      · refine Prod.ext (funext fun t ↦ ?_) (funext fun t ↦ t.elim0)
        fin_cases t <;> simp [graphAct00, polyMulX, mkLM, Pi.single_apply]
    · rw [(graphRaw R 0).labelEnd_apply_ne hw]; cases isX <;> exact (singleV_apply_ne R (graphRaw R 0) hw _).symm
  | succ i' =>
    cases i' with
    | zero => exact r.elim0
    | succ m =>
      have hr2 : r.1 < m + 1 := r.2
      funext w; by_cases hw : w = 1
      · subst hw; rw [(graphRaw R (m + 2)).labelEnd_apply_self]
        change (if h : (0 : ℤ) = 0 then (graphAct00 R (m + 2) (.kron 0 isX) rfl _, graphAct11 R (m + 2) (.kron 0 isX) rfl _) else _) = _
        simp only [↓reduceDIte, pSrcVec0]
        dsimp only [P1Label.tgt]
        rw [singleV_apply_self]
        cases isX
        · simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hr : 0 < r.1
          · simp only [hr, ↓reduceDIte, pSrcVec1]
            rw [singleV_apply_self]
            refine Prod.ext (funext fun t ↦ t.elim0) (funext fun t ↦ ?_)
            have ht2 : t.1 < m := t.2
            simp only [graphAct11, dualMulY, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply]
            have hr1 : r.1 - 1 < m := by omega
            have hiff : t.succ = r ↔ t = ⟨r.1 - 1, hr1⟩ := by
              constructor <;> intro h <;> ext <;> (have := congrArg Fin.val h; dsimp at this ⊢; omega)
            by_cases ht : t = ⟨r.1 - 1, hr1⟩
            · have h1 : t.succ = r := hiff.mpr ht
              rw [h1, ht]; simp
            · have h1 : t.succ ≠ r := fun h ↦ ht (hiff.mp h)
              simp [h1, ht]
          · simp only [hr, ↓reduceDIte, Pi.zero_apply]
            refine Prod.ext (funext fun t ↦ t.elim0) (funext fun t ↦ ?_)
            have ht2 : t.1 < m := t.2
            have hne : t.succ ≠ r := fun h ↦ by
              have := congrArg Fin.val h; dsimp at this; omega
            simp [graphAct11, dualMulY, Pi.single_apply, hne]
        · simp only [↓reduceIte]
          by_cases hr : r.1 < m
          · simp only [hr, ↓reduceDIte, pSrcVec1]
            rw [singleV_apply_self]
            refine Prod.ext (funext fun t ↦ t.elim0) (funext fun t ↦ ?_)
            have ht2 : t.1 < m := t.2
            simp only [graphAct11, dualMulX, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply]
            have hiff : t.castSucc = r ↔ t = ⟨r.1, hr⟩ := by
              constructor <;> intro h <;> ext <;> (have := congrArg Fin.val h; dsimp at this ⊢; omega)
            by_cases ht : t = ⟨r.1, hr⟩
            · have h1 : t.castSucc = r := hiff.mpr ht
              simp [ht, h1]
            · have h1 : t.castSucc ≠ r := fun h ↦ ht (hiff.mp h)
              simp [ht, h1]
          · simp only [hr, ↓reduceDIte, Pi.zero_apply]
            refine Prod.ext (funext fun t ↦ t.elim0) (funext fun t ↦ ?_)
            have ht2 : t.1 < m := t.2
            have hne : t.castSucc ≠ r := fun h ↦ by
              have := congrArg Fin.val h; dsimp at this; omega
            simp [graphAct11, dualMulX, Pi.single_apply, hne]
      · rw [(graphRaw R (m + 2)).labelEnd_apply_ne hw]
        cases isX
        · dsimp only [Bool.false_eq_true, ↓reduceIte]
          split_ifs <;> simp [pSrcVec1, singleV_apply_ne R (graphRaw R (m + 2)) hw]
        · dsimp only [↓reduceIte]
          split_ifs <;> simp [pSrcVec1, singleV_apply_ne R (graphRaw R (m + 2)) hw]

/-- Helper: applying a linear map `L` on `(graphRaw R i).Carrier` to `kron 0 isX (pSrcVec0 R i r)`
gives `xPAct` / `yPAct` of `fun r1 ↦ L (pSrcVec1 R i r1)`. -/
private lemma apply_kron0_pSrcVec0 {i : ℕ} (L : (graphRaw R i).Carrier →ₗ[R] R) (isX : Bool)
    (r : Fin (pSrcDim0 i)) :
    L (((graphRaw R i).action false (pA R (withPin := false) (.kron 0 isX) rfl)).unop (pSrcVec0 R i r)) =
    if isX then xPAct R i (fun r1 ↦ L (pSrcVec1 R i r1)) r
    else yPAct R i (fun r1 ↦ L (pSrcVec1 R i r1)) r := by
  rw [graphRaw_kron0_on_pSrcVec0]
  cases i with
  | zero => cases isX <;> rfl
  | succ i' =>
    cases i' with
    | zero => exact r.elim0
    | succ m =>
      cases isX
      · simp only [Bool.false_eq_true, ↓reduceIte, yPAct]
        split_ifs <;> simp
      · simp only [↓reduceIte, xPAct]
        split_ifs <;> simp

/-- Connecting map induced by `splitFP01` between `w1SDR` and `w0SDR`. -/
def fpConnectMap (i j : ℕ) :
    (Fin (2 * j + 3) → Fin (pSrcDim1 i) → R) →ₗ[R] (Fin (2 * j + 5) → Fin (pSrcDim0 i) → R) :=
  { toFun := fun p ↦ ((w0SDR R i j).mergedTwist (w1SDR R i j) (splitFP01Delta R i j) (pSrcQ i + 1) (fun _ ↦ p)) ⟨by omega⟩
    map_add' := fun x y ↦ congrFun (map_add ((w0SDR R i j).mergedTwist (w1SDR R i j) (splitFP01Delta R i j) (pSrcQ i + 1)) (fun _ ↦ x) (fun _ ↦ y)) ⟨by omega⟩
    map_smul' := fun c x ↦ congrFun (map_smul ((w0SDR R i j).mergedTwist (w1SDR R i j) (splitFP01Delta R i j) (pSrcQ i + 1)) c (fun _ ↦ x)) ⟨by omega⟩ }

private lemma w1SDR_i_le2_r6 (i j : ℕ) (hj : j ≤ 2) (p : Fin (2 * j + 3) → Fin (pSrcDim1 i) → R)
    (c : Fin 3) (r1 : Fin (pSrcDim1 i)) :
    hom2FromP1Equiv R i 1 (-1) (pSrcQ i + 1) (((w1SDR R i j).i (pSrcQ i + 1) (fun _ ↦ p)).2.1 c) ⟨by omega⟩ r1 0 =
      if hc : r1Dim0_3 j ≤ c.1 then p ⟨2 * j + c.1, by omega⟩ r1 else 0 := by
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  all_goals
    change hom2FromP1Equiv R i 1 (-1) (pSrcQ i + 1) ((hom2FromP1Equiv R i 1 (-1) (pSrcQ i + 1)).symm _) _ r1 0 = _
    rw [(hom2FromP1Equiv R i 1 (-1) (pSrcQ i + 1)).apply_symm_apply]; rfl

private lemma w1SDR_i_le2_r7 (i j : ℕ) (hj : j ≤ 2) (p : Fin (2 * j + 3) → Fin (pSrcDim1 i) → R)
    (t : Fin (j + 3)) (r1 : Fin (pSrcDim1 i)) :
    hom2FromP1Equiv R i (j + 3) (-1) (pSrcQ i + 1) (((w1SDR R i j).i (pSrcQ i + 1) (fun _ ↦ p)).2.2) ⟨by omega⟩ r1 t =
      p ⟨t.1, by omega⟩ r1 := by
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  all_goals
    change hom2FromP1Equiv R i (_ + 3) (-1) (pSrcQ i + 1) ((hom2FromP1Equiv R i (_ + 3) (-1) (pSrcQ i + 1)).symm _) _ r1 t = _
    rw [(hom2FromP1Equiv R i (_ + 3) (-1) (pSrcQ i + 1)).apply_symm_apply]; rfl

private lemma w0SDR_le2_p_eval (i j : ℕ) (hj : j ≤ 2) (y : (fp0Complex R i j).X (pSrcQ i + 1 + 1))
    (d : Fin (2 * j + 5)) (r : Fin (pSrcDim0 i)) :
    (w0SDR R i j).p (pSrcQ i + 1 + 1) y ⟨by omega⟩ d r =
      (if h : d.1 < j + 4 then -(hom2FromP0Equiv R i (j + 4) (-2) (pSrcQ i + 1 + 1) y.2.2.2.2.2 ⟨by omega⟩ r ⟨d.1, h⟩) else 0) +
      (if h : 0 < d.1 ∧ d.1 - 1 < j + 4 then hom2FromP0Equiv R i (j + 4) (-2) (pSrcQ i + 1 + 1) y.2.2.2.2.1 ⟨by omega⟩ r ⟨d.1 - 1, h.2⟩ else 0) +
      (if 2 * j ≤ d.1 then
        match d.1 - 2 * j with
        | 0 => hom2FromP0Equiv R i 1 (-2) (pSrcQ i + 1 + 1) (y.2.2.1 0) ⟨by omega⟩ r 0
        | 1 => hom2FromP0Equiv R i 1 (-2) (pSrcQ i + 1 + 1) (y.2.2.1 1) ⟨by omega⟩ r 0
        | 2 => -(hom2FromP0Equiv R i 1 (-2) (pSrcQ i + 1 + 1) (y.2.2.1 4) ⟨by omega⟩ r 0)
        | 3 => -(hom2FromP0Equiv R i 1 (-2) (pSrcQ i + 1 + 1) (y.2.2.1 2) ⟨by omega⟩ r 0)
        | 4 => -(hom2FromP0Equiv R i 1 (-2) (pSrcQ i + 1 + 1) (y.2.2.1 3) ⟨by omega⟩ r 0)
        | _ => 0
       else 0) := by
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  all_goals rfl

private lemma fpConnectMap_le2_arith (i j : ℕ) (hj : j ≤ 2) (p : Fin (2 * j + 3) → Fin (pSrcDim1 i) → R)
    (d : Fin (2 * j + 5)) (r : Fin (pSrcDim0 i)) :
    (if h : d.1 < j + 4 then -(-(yPAct R i (fun r1 ↦ if h1 : d.1 < j + 3 then p ⟨d.1, by omega⟩ r1 else 0) r)) else 0) +
    (if h : 0 < d.1 ∧ d.1 - 1 < j + 4 then -(xPAct R i (fun r1 ↦ if h1 : 0 < d.1 - 1 then p ⟨d.1 - 1 - 1, by omega⟩ r1 else 0) r) else 0) +
    (if 2 * j ≤ d.1 then
      match d.1 - 2 * j with
      | 0 => yPAct R i (fun r1 ↦ if hc : r1Dim0_3 j ≤ 0 then p ⟨2 * j + 0, by omega⟩ r1 else 0) r
      | 1 => yPAct R i (fun r1 ↦ if hc : r1Dim0_3 j ≤ 1 then p ⟨2 * j + 1, by omega⟩ r1 else 0) r
      | 2 => -(xPAct R i (fun r1 ↦ if hc : r1Dim0_3 j ≤ 0 then p ⟨2 * j + 0, by omega⟩ r1 else 0) r -
               yPAct R i (fun r1 ↦ if hc : r1Dim0_3 j ≤ 2 then p ⟨2 * j + 2, by omega⟩ r1 else 0) r)
      | 3 => -(xPAct R i (fun r1 ↦ if hc : r1Dim0_3 j ≤ 1 then p ⟨2 * j + 1, by omega⟩ r1 else 0) r)
      | 4 => -(xPAct R i (fun r1 ↦ if hc : r1Dim0_3 j ≤ 2 then p ⟨2 * j + 2, by omega⟩ r1 else 0) r)
      | _ => 0
     else 0) =
      (if h : d.1 < 2 * j + 3 then yPAct R i (p ⟨d.1, h⟩) r else 0) -
      (if h : 2 ≤ d.1 then xPAct R i (p ⟨d.1 - 2, by omega⟩) r else 0) := by
  have hxP_zero : xPAct R i (fun _ ↦ 0) r = 0 := by
    cases i with | zero => rfl | succ i' => cases i' with | zero => exact r.elim0 | succ m => simp [xPAct]
  have hyP_zero : yPAct R i (fun _ ↦ 0) r = 0 := by
    cases i with | zero => rfl | succ i' => cases i' with | zero => exact r.elim0 | succ m => simp [yPAct]
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  all_goals (fin_cases d <;> (dsimp [r1Dim0_3]; (try simp only [hxP_zero, hyP_zero]); abel))

private lemma w0SDR_ge3_p_eval (i n : ℕ) (y : (fp0Complex R i (n + 3)).X (pSrcQ i + 1 + 1))
    (d : Fin (2 * (n + 3) + 5)) (r : Fin (pSrcDim0 i)) :
    (w0SDR R i (n + 3)).p (pSrcQ i + 1 + 1) y ⟨by omega⟩ d r =
      (if h1 : d.1 < n + 6 then
        -(hom2FromP0Equiv R i (n + 7) (-2) (pSrcQ i + 1 + 1) y.2.2.2.2.2 ⟨by omega⟩ r ⟨d.1, by omega⟩) +
        (if h0 : 0 < d.1 then hom2FromP0Equiv R i (n + 7) (-2) (pSrcQ i + 1 + 1) y.2.2.2.2.1 ⟨by omega⟩ r ⟨d.1 - 1, by omega⟩ else 0)
      else if h2 : d.1 = n + 6 then
        -(hom2FromP0Equiv R i (n + 7) (-2) (pSrcQ i + 1 + 1) y.2.2.2.2.2 ⟨by omega⟩ r ⟨n + 6, by omega⟩) +
        hom2FromP0Equiv R i (n + 7) (-2) (pSrcQ i + 1 + 1) y.2.2.2.2.1 ⟨by omega⟩ r ⟨n + 5, by omega⟩ -
        (if hn : n = 0 then -(hom2FromP0Equiv R i 1 (-2) (pSrcQ i + 1 + 1) (y.2.2.1 0) ⟨by omega⟩ r 0)
         else hom2FromP0Deg1Equiv R i n (-1) (pSrcQ i + 1 + 1) y.2.1.2.2 ⟨by omega⟩ r ⟨n - 1, by omega⟩)
      else if h3 : d.1 < 2 * n + 7 then
        let k := 2 * n + 6 - d.1
        hom2FromP0Deg1Equiv R i n (-1) (pSrcQ i + 1 + 1) y.2.1.1 ⟨by omega⟩ r ⟨k, by omega⟩ -
        (if hk : k = 0 then -(hom2FromP0Equiv R i 1 (-2) (pSrcQ i + 1 + 1) (y.2.2.1 0) ⟨by omega⟩ r 0)
         else hom2FromP0Deg1Equiv R i n (-1) (pSrcQ i + 1 + 1) y.2.1.2.2 ⟨by omega⟩ r ⟨k - 1, by omega⟩) +
        (if hk1 : k + 1 < n then hom2FromP0Deg1Equiv R i n (-1) (pSrcQ i + 1 + 1) y.2.1.2.1 ⟨by omega⟩ r ⟨k + 1, hk1⟩
         else hom2FromP0Equiv R i (n + 7) (-2) (pSrcQ i + 1 + 1) y.2.2.2.2.1 ⟨by omega⟩ r ⟨n + 6, by omega⟩)
      else if h4 : d.1 = 2 * n + 7 then
        hom2FromP0Equiv R i 1 (-2) (pSrcQ i + 1 + 1) (y.2.2.1 1) ⟨by omega⟩ r 0 +
        (if hn : n = 0 then hom2FromP0Equiv R i (n + 7) (-2) (pSrcQ i + 1 + 1) y.2.2.2.2.1 ⟨by omega⟩ r ⟨6, by omega⟩
         else hom2FromP0Deg1Equiv R i n (-1) (pSrcQ i + 1 + 1) y.2.1.2.1 ⟨by omega⟩ r ⟨0, by omega⟩)
      else if h5 : d.1 = 2 * n + 8 then
        -(hom2FromP0Equiv R i 1 (-2) (pSrcQ i + 1 + 1) (y.2.2.1 4) ⟨by omega⟩ r 0)
      else if h6 : d.1 = 2 * n + 9 then
        -(hom2FromP0Equiv R i 1 (-2) (pSrcQ i + 1 + 1) (y.2.2.1 2) ⟨by omega⟩ r 0)
      else
        -(hom2FromP0Equiv R i 1 (-2) (pSrcQ i + 1 + 1) (y.2.2.1 3) ⟨by omega⟩ r 0)) := rfl

private lemma fpConnectMap_def (i j : ℕ) (p : Fin (2 * j + 3) → Fin (pSrcDim1 i) → R) :
    fpConnectMap R i j p =
      (w0SDR R i j).p (pSrcQ i + 1 + 1)
        (splitFP01Delta R i j (pSrcQ i + 1) ((w1SDR R i j).i (pSrcQ i + 1) (fun _ ↦ p))) ⟨by omega⟩ := by
  change ((w0SDR R i j).normalize.1.p ((pSrcQ i + 1) + 1)
    (splitFP01Delta R i j (pSrcQ i + 1) ((w1SDR R i j).normalize.1.i (pSrcQ i + 1) (fun _ ↦ p)))) ⟨by omega⟩ = _
  rw [(w0SDR R i j).normalize.2.2.1, (w1SDR R i j).normalize.2.1]

set_option maxHeartbeats 800000 in
/-- Evaluate the `rel6S`, `rel7S true`, `rel7S false` coordinates of `p1VarD f` for `b = (w1SDR R i j).i _ (fun _ ↦ p)`. -/
private lemma fpConnectMap_eval_67 (i j : ℕ) (p : Fin (2 * j + 3) → Fin (pSrcDim1 i) → R)
    (r : Fin (pSrcDim0 i)) :
    let q := pSrcQ i
    let b : FP1X R i j (q + 1) := (w1SDR R i j).i (q + 1) (fun _ ↦ p)
    let f : P1Var0 R i j (q + 1) := layerFToP1Var R i j (q + 1) ((layerFSplitEquiv R i j (q + 1)).symm (0, (0, b)))
    (∀ k : Fin 5,
      hom2FromP0Equiv R i 1 (-2) (q + 1 + 1) ((p1VarToCoord R i j (q + 1 + 1) (p1VarD f)).2 ⟨.rel6S k, rfl⟩) ⟨by omega⟩ r 0 =
        match k with
        | 0 => yPAct R i (fun r1 ↦ hom2FromP1Equiv R i 1 (-1) (q + 1) (b.2.1 0) ⟨by omega⟩ r1 0) r
        | 1 => yPAct R i (fun r1 ↦ hom2FromP1Equiv R i 1 (-1) (q + 1) (b.2.1 1) ⟨by omega⟩ r1 0) r
        | 2 => xPAct R i (fun r1 ↦ hom2FromP1Equiv R i 1 (-1) (q + 1) (b.2.1 1) ⟨by omega⟩ r1 0) r
        | 3 => xPAct R i (fun r1 ↦ hom2FromP1Equiv R i 1 (-1) (q + 1) (b.2.1 2) ⟨by omega⟩ r1 0) r
        | 4 => xPAct R i (fun r1 ↦ hom2FromP1Equiv R i 1 (-1) (q + 1) (b.2.1 0) ⟨by omega⟩ r1 0) r -
               yPAct R i (fun r1 ↦ hom2FromP1Equiv R i 1 (-1) (q + 1) (b.2.1 2) ⟨by omega⟩ r1 0) r) ∧
    (∀ t : Fin (j + 4),
      hom2FromP0Equiv R i (j + 4) (-2) (q + 1 + 1) ((p1VarToCoord R i j (q + 1 + 1) (p1VarD f)).2 ⟨.rel7S true, rfl⟩) ⟨by omega⟩ r t =
        -(xPAct R i (fun r1 ↦ if ht : 0 < t.1 then hom2FromP1Equiv R i (j + 3) (-1) (q + 1) b.2.2 ⟨by omega⟩ r1 ⟨t.1 - 1, by omega⟩ else 0) r)) ∧
    (∀ t : Fin (j + 4),
      hom2FromP0Equiv R i (j + 4) (-2) (q + 1 + 1) ((p1VarToCoord R i j (q + 1 + 1) (p1VarD f)).2 ⟨.rel7S false, rfl⟩) ⟨by omega⟩ r t =
        -(yPAct R i (fun r1 ↦ if ht : t.1 < j + 3 then hom2FromP1Equiv R i (j + 3) (-1) (q + 1) b.2.2 ⟨by omega⟩ r1 ⟨t.1, ht⟩ else 0) r)) := by
  intro q b f
  set x : LayerFX R i j (q + 1) := (layerFSplitEquiv R i j (q + 1)).symm (0, (0, b))
  have hV0 : ∀ (l : P1Label) (v : (graphRaw R i).Carrier),
      (graphRaw R j).labelEnd l (p1VVal f v) = p1VVal f ((graphRaw R i).labelEnd l v) :=
    fun _ _ ↦ by rw [p1VVal_layerFToP1Var]; simp
  have h0_ne0 : ∀ (l : P1Label) (hl0 : l.isPin = false) (hl : labelLayer l ≠ 0) v,
      p1AVal f (pA R (withPin := false) l hl0) v = 0 := fun l hl0 hl ↦
    p1AVal_layerFToP1Var_of_ne0 R x ⟨l, hl0⟩ hl
  have h0_fp0_arrow : ∀ (l : P1Label) (hl0 : l.isPin = false) (hl : labelLayer l = 0),
      (l = .iota00 ∨ l = .iota01 ∨ l = .iotaR0 ∨ l = .iotaRX ∨ l = .iotaRY ∨ l = .rel7_0) →
      ∀ v, p1AVal f (pA R (withPin := false) l hl0) v = 0 := by
    intro l hl0 hl h v
    rw [p1AVal_layerFToP1Var_of_layer0 R x ⟨l, hl0⟩ hl v]
    have hx0 : x ⟨⟨l, hl0⟩, hl⟩ = 0 := by
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl
      · change (hom2SplitCod0Equiv R _ _ _ _ _ _).symm (0, 0) = 0; exact map_zero _
      · change (hom2SplitCod0Equiv R _ _ _ _ _ _).symm (0, 0) = 0; exact map_zero _
      · change (hom2SplitCod0Equiv R _ _ _ _ _ _).symm (0, 0) = 0; exact map_zero _
      · change (hom2SplitCod0Equiv R _ _ _ _ _ _).symm (0, 0) = 0; exact map_zero _
      · change (hom2SplitCod0Equiv R _ _ _ _ _ _).symm (0, 0) = 0; exact map_zero _
      · rfl
    rw [hx0, Hom2.toLM_zero, LinearMap.zero_apply, map_zero]
  have h0_g_right : ∀ (a' : pathAlgebra R (P1V false)) (ha' : ∀ v, p1AVal f a' v = 0) v,
      p1AVal f (a' * ag R) v = 0 := fun a' ha' ↦ p1AVal_mul_zero_of_both R f ha' (h0_ne0 .g rfl (by decide))
  have h0_spa : ∀ v, p1AVal f (spa0 R) v = 0 ∧ p1AVal f (spa1 R) v = 0 ∧ p1AVal f (spa2 R) v = 0 := fun v ↦
    ⟨p1AVal_add_zero R f (p1AVal_mul_zero_of_both R f (h0_ne0 .h0 rfl (by decide)) (h0_ne0 (.abv 0 0) rfl (by decide)))
      (p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_ne0 (.kron 0 true) rfl (by simp [labelLayer]))
        (h0_ne0 .h1 rfl (by decide))) (h0_ne0 (.abvR 0 0) rfl (by decide))) v,
     p1AVal_add_zero R f (p1AVal_neg_zero R f (p1AVal_mul_zero_of_both R f (h0_ne0 .h0 rfl (by decide)) (h0_ne0 (.abv 0 1) rfl (by decide))))
      (p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_ne0 (.kron 0 true) rfl (by simp [labelLayer]))
        (h0_ne0 .h1 rfl (by decide))) (h0_ne0 (.abvR 0 1) rfl (by decide))) v,
     p1AVal_add_zero R f
      (p1AVal_add_zero R f (p1AVal_neg_zero R f (p1AVal_mul_zero_of_both R f (h0_ne0 .h0 rfl (by decide)) (h0_ne0 (.abv 0 2) rfl (by decide))))
        (p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_ne0 (.kron 0 true) rfl (by simp [labelLayer]))
          (h0_ne0 .h1 rfl (by decide))) (h0_ne0 (.abvR 0 2) rfl (by decide))))
      (p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_ne0 (.kron 0 false) rfl (by simp [labelLayer]))
        (h0_ne0 .h1 rfl (by decide))) (h0_ne0 (.abvR 0 3) rfl (by decide))) v⟩
  have h0_spb : ∀ v, p1AVal f (spb0 R) v = 0 ∧ p1AVal f (spb1 R) v = 0 ∧ p1AVal f (spb2 R) v = 0 := fun v ↦
    ⟨p1AVal_add_zero R f (p1AVal_mul_zero_of_both R f (h0_ne0 .h0 rfl (by decide)) (h0_ne0 (.abv 1 0) rfl (by decide)))
      (p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_ne0 (.kron 0 true) rfl (by simp [labelLayer]))
        (h0_ne0 .h1 rfl (by decide))) (h0_ne0 (.abvR 1 0) rfl (by decide))) v,
     p1AVal_add_zero R f (p1AVal_neg_zero R f (p1AVal_mul_zero_of_both R f (h0_ne0 .h0 rfl (by decide)) (h0_ne0 (.abv 1 1) rfl (by decide))))
      (p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_ne0 (.kron 0 true) rfl (by simp [labelLayer]))
        (h0_ne0 .h1 rfl (by decide))) (h0_ne0 (.abvR 1 1) rfl (by decide))) v,
     p1AVal_add_zero R f
      (p1AVal_add_zero R f (p1AVal_neg_zero R f (p1AVal_mul_zero_of_both R f (h0_ne0 .h0 rfl (by decide)) (h0_ne0 (.abv 1 2) rfl (by decide))))
        (p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_ne0 (.kron 0 true) rfl (by simp [labelLayer]))
          (h0_ne0 .h1 rfl (by decide))) (h0_ne0 (.abvR 1 2) rfl (by decide))))
      (p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_ne0 (.kron 0 false) rfl (by simp [labelLayer]))
        (h0_ne0 .h1 rfl (by decide))) (h0_ne0 (.abvR 1 3) rfl (by decide))) v⟩
  have h0_pb : ∀ v, p1AVal f (pb0 R) v = 0 ∧ p1AVal f (pb1 R) v = 0 := fun v ↦
    ⟨p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_ne0 .h1 rfl (by decide))
      (h0_ne0 (.kron 1 true) rfl (by simp [labelLayer]))) (h0_ne0 (.abv 1 0) rfl (by decide)) v,
     p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_ne0 .h1 rfl (by decide))
      (h0_ne0 (.kron 1 true) rfl (by simp [labelLayer]))) (h0_ne0 (.abv 1 1) rfl (by decide)) v⟩
  have h0_dot : ∀ v, p1AVal f (dot3 R (ab R) (at_ R) (aq0 R)) v = 0 := by
    dsimp only [dot3]
    refine p1AVal_add_zero R f (p1AVal_add_zero R f ?_ ?_) ?_
    all_goals
      exact p1AVal_mul_zero_of_both R f
        (p1AVal_mul_zero_of_both R f (h0_ne0 (.abv 1 _) rfl (by decide)) (h0_ne0 .t rfl (by decide)))
        (h0_ne0 (.q 0 _) rfl (by decide))
  have h0_tele : ∀ v, p1AVal f (tele3 R (ab R) (abR R) (at_ R) (aq0 R) (aq0R R)) v = 0 := by
    dsimp only [tele3]
    have h1 : ∀ (k : Fin 4) (r' : Fin 3) (isX : Bool) v,
        p1AVal f (abR R k * at_ R * aq0 R r' * pA R (withPin := false) (.kron 2 isX) rfl) v = 0 := fun k r' isX ↦
      p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f
        (h0_ne0 (.abvR 1 k) rfl (by simp [labelLayer])) (h0_ne0 .t rfl (by decide))) (h0_ne0 (.q 0 r') rfl (by simp [labelLayer])))
        (h0_ne0 (.kron 2 isX) rfl (by simp [labelLayer]))
    have h2 : ∀ (r' : Fin 3) (s' : Fin 2) v,
        p1AVal f (xR R * ab R r' * at_ R * aq0R R s') v = 0 := fun r' s' ↦
      p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f
        (h0_ne0 (.kron 1 true) rfl (by simp [labelLayer])) (h0_ne0 (.abv 1 r') rfl (by simp [labelLayer])))
        (h0_ne0 .t rfl (by decide))) (h0_ne0 (.qR 0 s') rfl (by simp [labelLayer]))
    exact p1AVal_sub_zero R f (p1AVal_sub_zero R f (p1AVal_sub_zero R f (h1 0 0 true) (h1 3 2 false))
      (p1AVal_add_zero R f (h1 1 1 true) (h2 0 0))) (p1AVal_add_zero R f (h1 2 2 true) (h2 1 1))
  have hne_q : ¬ (q + 1 = pSrcQ i) := by omega
  have hvec0 : (match i, r with
      | 0, r => singleV R (graphRaw R 0) 0 (Pi.single r 1, 0)
      | 1, r => r.elim0
      | _ + 2, r => singleV R (graphRaw R _) 0 (0, Pi.single r 1)) = pSrcVec0 R i r := by
    cases i with | zero => rfl | succ i' => cases i' with | zero => exact r.elim0 | succ m => rfl
  -- Evaluate `kron 0 isX * ar6 c` on `pSrcVec0 R i r`
  have h_k0_r6 : ∀ (isX : Bool) (c : Fin 3),
      (p1AVal f (pA R (withPin := false) (.kron 0 isX) rfl * ar6 R c) (pSrcVec0 R i r) 5).1 0 =
      if isX then xPAct R i (fun r1 ↦ hom2FromP1Equiv R i 1 (-1) (q + 1) (b.2.1 c) ⟨by omega⟩ r1 0) r
      else yPAct R i (fun r1 ↦ hom2FromP1Equiv R i 1 (-1) (q + 1) (b.2.1 c) ⟨by omega⟩ r1 0) r := by
    intro isX c
    rw [p1AVal_mul_path, h0_ne0 (.kron 0 isX) rfl (by simp [labelLayer]), map_zero, add_zero]
    let L : (graphRaw R i).Carrier →ₗ[R] R :=
      { toFun := fun v ↦ (p1AVal f (ar6 R c) v 5).1 0
        map_add' := fun u v ↦ by simp
        map_smul' := fun c' v ↦ by simp }
    change L (((graphRaw R i).action false (pA R (withPin := false) (.kron 0 isX) rfl)).unop (pSrcVec0 R i r)) = _
    rw [apply_kron0_pSrcVec0 R L isX r]
    have hL : ∀ r1, L (pSrcVec1 R i r1) = hom2FromP1Equiv R i 1 (-1) (q + 1) (b.2.1 c) ⟨by omega⟩ r1 0 := fun r1 ↦ by
      dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
      rw [p1AVal_layerFToP1Var_of_layer0 R x ⟨.rel6 c, rfl⟩ rfl, singleV_apply_self]
      have hcomp : x ⟨⟨.rel6 c, rfl⟩, rfl⟩ = b.2.1 c := rfl
      rw [hcomp, hom2FromP1Equiv_toLM R (b.2.1 c) (by omega : q + 1 = pSrcQ i - (-1)) r1]
    simp only [hL]
  -- Evaluate `kron 0 isX * ar7_1 * kron 2 isXQ` on `pSrcVec0 R i r`
  have h_k0_r7 : ∀ (isX isXQ : Bool) (t : Fin (j + 4)),
      (p1AVal f (pA R (withPin := false) (.kron 0 isX) rfl * ar7_1 R * pA R (withPin := false) (.kron 2 isXQ) rfl)
        (pSrcVec0 R i r) 7).1 t =
      let v7 : Fin (pSrcDim1 i) → R := fun r1 ↦
        if isXQ then (if ht : t.1 < j + 3 then hom2FromP1Equiv R i (j + 3) (-1) (q + 1) b.2.2 ⟨by omega⟩ r1 ⟨t.1, ht⟩ else 0)
        else (if ht : 0 < t.1 then hom2FromP1Equiv R i (j + 3) (-1) (q + 1) b.2.2 ⟨by omega⟩ r1 ⟨t.1 - 1, by omega⟩ else 0)
      if isX then xPAct R i v7 r else yPAct R i v7 r := by
    intro isX isXQ t
    rw [p1AVal_mul_path, h0_ne0 (.kron 2 isXQ) rfl (by simp [labelLayer]), zero_add, P1ZeroDiffRaw.action_pA,
      p1AVal_mul_path, h0_ne0 (.kron 0 isX) rfl (by simp [labelLayer]), map_zero, add_zero]
    let L : (graphRaw R i).Carrier →ₗ[R] R :=
      { toFun := fun v ↦ ((graphRaw R j).labelEnd (.kron 2 isXQ) (p1AVal f (ar7_1 R) v) 7).1 t
        map_add' := fun u v ↦ by simp
        map_smul' := fun c' v ↦ by simp }
    change L (((graphRaw R i).action false (pA R (withPin := false) (.kron 0 isX) rfl)).unop (pSrcVec0 R i r)) = _
    rw [apply_kron0_pSrcVec0 R L isX r]
    have hL : ∀ r1, L (pSrcVec1 R i r1) =
        if isXQ then (if ht : t.1 < j + 3 then hom2FromP1Equiv R i (j + 3) (-1) (q + 1) b.2.2 ⟨by omega⟩ r1 ⟨t.1, ht⟩ else 0)
        else (if ht : 0 < t.1 then hom2FromP1Equiv R i (j + 3) (-1) (q + 1) b.2.2 ⟨by omega⟩ r1 ⟨t.1 - 1, by omega⟩ else 0) := by
      intro r1
      dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
      rw [p1AVal_layerFToP1Var_of_layer0 R x ⟨.rel7_1, rfl⟩ rfl]
      have hcomp : x ⟨⟨.rel7_1, rfl⟩, rfl⟩ = b.2.2 := rfl
      rw [hcomp, hom2FromP1Equiv_toLM R b.2.2 (by omega : q + 1 = pSrcQ i - (-1)) r1, graphRaw_kron2_on_6]
      cases isXQ <;> simp [polyMulX, polyMulY, mkLM, mkLM']
    simp only [hL]
  -- Evaluate `rel6S k` of `p1VarD f` on `r`
  have hrel6S : ∀ k : Fin 5,
      hom2FromP0Equiv R i 1 (-2) (q + 1 + 1) ((p1VarToCoord R i j (q + 1 + 1) (p1VarD f)).2 ⟨.rel6S k, rfl⟩) ⟨by omega⟩ r 0 =
      match k with
      | ⟨0, _⟩ => yPAct R i (fun r1 ↦ hom2FromP1Equiv R i 1 (-1) (q + 1) (b.2.1 0) ⟨by omega⟩ r1 0) r
      | ⟨1, _⟩ => yPAct R i (fun r1 ↦ hom2FromP1Equiv R i 1 (-1) (q + 1) (b.2.1 1) ⟨by omega⟩ r1 0) r
      | ⟨2, _⟩ => xPAct R i (fun r1 ↦ hom2FromP1Equiv R i 1 (-1) (q + 1) (b.2.1 1) ⟨by omega⟩ r1 0) r
      | ⟨3, _⟩ => xPAct R i (fun r1 ↦ hom2FromP1Equiv R i 1 (-1) (q + 1) (b.2.1 2) ⟨by omega⟩ r1 0) r
      | ⟨4, _⟩ => xPAct R i (fun r1 ↦ hom2FromP1Equiv R i 1 (-1) (q + 1) (b.2.1 0) ⟨by omega⟩ r1 0) r -
                  yPAct R i (fun r1 ↦ hom2FromP1Equiv R i 1 (-1) (q + 1) (b.2.1 2) ⟨by omega⟩ r1 0) r := by
    intro k
    have hstep := hom2FromP0Equiv_p1VarD R f ⟨.rel6S k, rfl⟩ rfl rfl (hV0 (.rel6S k)) (by dsimp [P1Label.deg]; omega) r 0
    rw [hstep]; simp only [q, hne_q, ↓reduceIte, one_mul]
    have hiR_a : ∀ (l : P1Label) (hl0 : l.isPin = false) (hl : labelLayer l = 0)
        (_ : l = .iotaR0 ∨ l = .iotaRX ∨ l = .iotaRY) (c : Fin 3) v,
        p1AVal f (pA R (withPin := false) l hl0 * (aa R c - av R c) * at_ R) v = 0 := fun l hl0 hl h c ↦
      p1AVal_mul_zero_of_both R f
        (p1AVal_mul_zero_of_both R f (h0_fp0_arrow l hl0 hl (by rcases h with rfl | rfl | rfl <;> tauto))
          (p1AVal_sub_zero R f (h0_ne0 (.abv 0 c) rfl (by simp [labelLayer])) (h0_ne0 (.abv 2 c) rfl (by simp [labelLayer]))))
        (h0_ne0 .t rfl (by decide))
    have hi0_aR : ∀ (l : P1Label) (hl0 : l.isPin = false) (hl : labelLayer l = 0)
        (_ : l = .iota00 ∨ l = .iota01) (c : Fin 4) v,
        p1AVal f (pA R (withPin := false) l hl0 * (aaR R c - avR R c) * at_ R) v = 0 := fun l hl0 hl h c ↦
      p1AVal_mul_zero_of_both R f
        (p1AVal_mul_zero_of_both R f (h0_fp0_arrow l hl0 hl (by rcases h with rfl | rfl <;> tauto))
          (p1AVal_sub_zero R f (h0_ne0 (.abvR 0 c) rfl (by simp [labelLayer])) (h0_ne0 (.abvR 2 c) rfl (by simp [labelLayer]))))
        (h0_ne0 .t rfl (by decide))
    fin_cases k
    · dsimp only [p1LabelBoundary]
      rw [p1AVal_sub_path, p1AVal_sub_zero R f
        (p1AVal_add_zero R f (p1AVal_neg_zero R f (hiR_a .iotaRY rfl rfl (Or.inr (Or.inr rfl)) 0))
          (hi0_aR .iota00 rfl rfl (Or.inl rfl) 0))
        (h0_g_right _ (fun v ↦ (h0_spa v).1)), sub_zero]
      exact h_k0_r6 false 0
    · dsimp only [p1LabelBoundary]
      rw [p1AVal_sub_path, p1AVal_add_zero R f
        (p1AVal_add_zero R f
          (p1AVal_add_zero R f
            (p1AVal_sub_zero R f (p1AVal_neg_zero R f (hiR_a .iotaRY rfl rfl (Or.inr (Or.inr rfl)) 1))
              (hi0_aR .iota00 rfl rfl (Or.inl rfl) 1))
            (hiR_a .iotaR0 rfl rfl (Or.inl rfl) 0))
          (hi0_aR .iota01 rfl rfl (Or.inr rfl) 0))
        (h0_g_right _ (h0_ne0 (.mnR 0 false) rfl (by decide))), sub_zero]
      exact h_k0_r6 false 1
    · dsimp only [p1LabelBoundary]
      rw [p1AVal_sub_path, p1AVal_add_zero R f
        (p1AVal_add_zero R f
          (p1AVal_sub_zero R f
            (p1AVal_add_zero R f (p1AVal_neg_zero R f (hiR_a .iotaRX rfl rfl (Or.inr (Or.inl rfl)) 1))
              (hi0_aR .iota01 rfl rfl (Or.inr rfl) 2))
            (hiR_a .iotaR0 rfl rfl (Or.inl rfl) 2))
          (hi0_aR .iota00 rfl rfl (Or.inl rfl) 3))
        (h0_g_right _ (h0_ne0 (.mnR 0 true) rfl (by decide))), sub_zero]
      exact h_k0_r6 true 1
    · dsimp only [p1LabelBoundary]
      rw [p1AVal_sub_path, p1AVal_sub_zero R f
        (p1AVal_add_zero R f (p1AVal_neg_zero R f (hiR_a .iotaRX rfl rfl (Or.inr (Or.inl rfl)) 2))
          (hi0_aR .iota01 rfl rfl (Or.inr rfl) 3))
        (h0_g_right _ (fun v ↦ (h0_spa v).2.2)), sub_zero]
      exact h_k0_r6 true 2
    · dsimp only [p1LabelBoundary]
      rw [p1AVal_sub_path, p1AVal_sub_zero R f
        (p1AVal_add_zero R f
          (p1AVal_sub_zero R f
            (p1AVal_add_zero R f
              (p1AVal_add_zero R f (p1AVal_neg_zero R f (hiR_a .iotaRX rfl rfl (Or.inr (Or.inl rfl)) 0))
                (hiR_a .iotaRY rfl rfl (Or.inr (Or.inr rfl)) 2))
              (hi0_aR .iota01 rfl rfl (Or.inr rfl) 1))
            (hiR_a .iotaR0 rfl rfl (Or.inl rfl) 1))
          (hi0_aR .iota00 rfl rfl (Or.inl rfl) 2))
        (h0_g_right _ (fun v ↦ (h0_spa v).2.1)), sub_zero, p1AVal_sub_path]
      change (p1AVal f (xP R * ar6 R 0) (pSrcVec0 R i r) 5).1 0 -
        (p1AVal f (yP R * ar6 R 2) (pSrcVec0 R i r) 5).1 0 = _
      rw [h_k0_r6 true 0, h_k0_r6 false 2]; rfl
  -- Evaluate `rel7S true / false` of `p1VarD f` on `r, t`
  have hrel7ST : ∀ t : Fin (j + 4),
      hom2FromP0Equiv R i (j + 4) (-2) (q + 1 + 1) ((p1VarToCoord R i j (q + 1 + 1) (p1VarD f)).2 ⟨.rel7S true, rfl⟩) ⟨by omega⟩ r t =
      -(xPAct R i (fun r1 ↦ if ht : 0 < t.1 then hom2FromP1Equiv R i (j + 3) (-1) (q + 1) b.2.2 ⟨by omega⟩ r1 ⟨t.1 - 1, by omega⟩ else 0) r) := by
    intro t
    have hstep := hom2FromP0Equiv_p1VarD R f ⟨.rel7S true, rfl⟩ rfl rfl (hV0 (.rel7S true)) (by dsimp [P1Label.deg]; omega) r t
    rw [hstep]; simp only [q, hne_q, ↓reduceIte, one_mul]
    dsimp only [p1LabelBoundary]
    have htail0 : ∀ v, p1AVal f (-(xP R * pb0 R * ag R * aq1R R 0) +
        aNR R true * ag R * aq1 R 1 * yQ R - spb2 R * ag R * aq1 R 2 * yQ R) v = 0 :=
      p1AVal_sub_zero R f
        (p1AVal_add_zero R f
          (p1AVal_neg_zero R f (p1AVal_mul_zero_of_both R f
            (h0_g_right _ (p1AVal_mul_zero_of_both R f (h0_ne0 (.kron 0 true) rfl (by simp [labelLayer])) (fun v ↦ (h0_pb v).1)))
            (h0_ne0 (.qR 1 0) rfl (by decide))))
          (p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_g_right _ (h0_ne0 (.mnR 1 true) rfl (by decide)))
            (h0_ne0 (.q 1 1) rfl (by decide))) (h0_ne0 (.kron 2 false) rfl (by simp [labelLayer]))))
        (p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_g_right _ (fun v ↦ (h0_spb v).2.2))
          (h0_ne0 (.q 1 2) rfl (by decide))) (h0_ne0 (.kron 2 false) rfl (by simp [labelLayer])))
    have hr0 : ∀ v, p1AVal f (aiotaR0 R * dot3 R (ab R) (at_ R) (aq0 R) * xQ R +
        aiota01 R * tele3 R (ab R) (abR R) (at_ R) (aq0 R) (aq0R R) +
        aiotaRX R * dot3 R (ab R) (at_ R) (aq0 R) * yQ R +
        (-(xP R * pb0 R * ag R * aq1R R 0) + aNR R true * ag R * aq1 R 1 * yQ R - spb2 R * ag R * aq1 R 2 * yQ R)) v = 0 :=
      p1AVal_add_zero R f
        (p1AVal_add_zero R f
          (p1AVal_add_zero R f
            (p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_fp0_arrow .iotaR0 rfl rfl (by tauto)) h0_dot)
              (h0_ne0 (.kron 2 true) rfl (by simp [labelLayer])))
            (p1AVal_mul_zero_of_both R f (h0_fp0_arrow .iota01 rfl rfl (by tauto)) h0_tele))
          (p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_fp0_arrow .iotaRX rfl rfl (by tauto)) h0_dot)
            (h0_ne0 (.kron 2 false) rfl (by simp [labelLayer]))))
        htail0
    rw [p1AVal_sub_path, hr0, sub_zero, p1AVal_sub_path,
      p1AVal_mul_zero_of_both R f (h0_fp0_arrow .rel7_0 rfl rfl (by tauto)) (h0_ne0 (.kron 2 true) rfl (by simp [labelLayer])),
      zero_sub]
    change -((p1AVal f (xP R * ar7_1 R * yQ R) (pSrcVec0 R i r) 7).1 t) = _
    rw [h_k0_r7 true false t]; rfl
  have hrel7SF : ∀ t : Fin (j + 4),
      hom2FromP0Equiv R i (j + 4) (-2) (q + 1 + 1) ((p1VarToCoord R i j (q + 1 + 1) (p1VarD f)).2 ⟨.rel7S false, rfl⟩) ⟨by omega⟩ r t =
      -(yPAct R i (fun r1 ↦ if ht : t.1 < j + 3 then hom2FromP1Equiv R i (j + 3) (-1) (q + 1) b.2.2 ⟨by omega⟩ r1 ⟨t.1, ht⟩ else 0) r) := by
    intro t
    have hstep := hom2FromP0Equiv_p1VarD R f ⟨.rel7S false, rfl⟩ rfl rfl (hV0 (.rel7S false)) (by dsimp [P1Label.deg]; omega) r t
    rw [hstep]; simp only [q, hne_q, ↓reduceIte, one_mul]
    dsimp only [p1LabelBoundary]
    have htail0 : ∀ v, p1AVal f (spb1 R * ag R * aq1 R 1 * yQ R +
        yP R * pb1 R * ag R * aq1R R 1 - spb0 R * ag R * aq1 R 0 * xQ R +
        aNR R false * ag R * aq1 R 1 * xQ R) v = 0 :=
      p1AVal_add_zero R f
        (p1AVal_sub_zero R f
          (p1AVal_add_zero R f
            (p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_g_right _ (fun v ↦ (h0_spb v).2.1))
              (h0_ne0 (.q 1 1) rfl (by decide))) (h0_ne0 (.kron 2 false) rfl (by simp [labelLayer])))
            (p1AVal_mul_zero_of_both R f
              (h0_g_right _ (p1AVal_mul_zero_of_both R f (h0_ne0 (.kron 0 false) rfl (by simp [labelLayer])) (fun v ↦ (h0_pb v).2)))
              (h0_ne0 (.qR 1 1) rfl (by decide))))
          (p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_g_right _ (fun v ↦ (h0_spb v).1))
            (h0_ne0 (.q 1 0) rfl (by decide))) (h0_ne0 (.kron 2 true) rfl (by simp [labelLayer]))))
        (p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_g_right _ (h0_ne0 (.mnR 1 false) rfl (by decide)))
          (h0_ne0 (.q 1 1) rfl (by decide))) (h0_ne0 (.kron 2 true) rfl (by simp [labelLayer])))
    have hr0 : ∀ v, p1AVal f (-(aiota00 R * tele3 R (ab R) (abR R) (at_ R) (aq0 R) (aq0R R)) +
        aiotaRY R * dot3 R (ab R) (at_ R) (aq0 R) * xQ R +
        (spb1 R * ag R * aq1 R 1 * yQ R + yP R * pb1 R * ag R * aq1R R 1 - spb0 R * ag R * aq1 R 0 * xQ R +
          aNR R false * ag R * aq1 R 1 * xQ R)) v = 0 :=
      p1AVal_add_zero R f
        (p1AVal_add_zero R f
          (p1AVal_neg_zero R f (p1AVal_mul_zero_of_both R f (h0_fp0_arrow .iota00 rfl rfl (by tauto)) h0_tele))
          (p1AVal_mul_zero_of_both R f (p1AVal_mul_zero_of_both R f (h0_fp0_arrow .iotaRY rfl rfl (by tauto)) h0_dot)
            (h0_ne0 (.kron 2 true) rfl (by simp [labelLayer]))))
        htail0
    rw [p1AVal_sub_path, hr0, sub_zero, p1AVal_sub_path,
      p1AVal_mul_zero_of_both R f (h0_fp0_arrow .rel7_0 rfl rfl (by tauto)) (h0_ne0 (.kron 2 false) rfl (by simp [labelLayer])),
      zero_sub]
    change -((p1AVal f (yP R * ar7_1 R * xQ R) (pSrcVec0 R i r) 7).1 t) = _
    rw [h_k0_r7 false true t]; rfl
  exact ⟨fun k ↦ by fin_cases k <;> exact hrel6S _, hrel7ST, hrel7SF⟩

set_option maxHeartbeats 800000 in
/-- Evaluate the connecting map `splitFP01Delta R i j (q + 1) b` on `rel6S`, `rel7S` (and `iotaR*` for `j = n + 3`)
and project via `w0SDR.p (q + 2)`. Unified formula for ALL `i, j`! -/
private lemma fpConnectMap_eq (i j : ℕ) (p : Fin (2 * j + 3) → Fin (pSrcDim1 i) → R)
    (d : Fin (2 * j + 5)) (r : Fin (pSrcDim0 i)) :
    fpConnectMap R i j p d r =
      (if h : d.1 < 2 * j + 3 then yPAct R i (p ⟨d.1, h⟩) r else 0) -
      (if h : 2 ≤ d.1 then xPAct R i (p ⟨d.1 - 2, by omega⟩) r else 0) := by
  have hxP_zero : xPAct R i (fun _ ↦ 0) r = 0 := by
    cases i with | zero => rfl | succ i' => cases i' with | zero => exact r.elim0 | succ m => simp [xPAct]
  have hyP_zero : yPAct R i (fun _ ↦ 0) r = 0 := by
    cases i with | zero => rfl | succ i' => cases i' with | zero => exact r.elim0 | succ m => simp [yPAct]
  by_cases hj : j ≤ 2
  · rw [fpConnectMap_def]
    let q := pSrcQ i
    set b : (fp1Complex R i j).X (pSrcQ i + 1) := (w1SDR R i j).i (pSrcQ i + 1) (fun _ ↦ p)
    set f : P1Var0 R i j (q + 1) := layerFToP1Var R i j (q + 1) ((layerFSplitEquiv R i j (q + 1)).symm (0, (0, b)))
    obtain ⟨hrel6S, hrel7ST, hrel7SF⟩ := fpConnectMap_eval_67 R i j p r
    rw [w0SDR_le2_p_eval R i j hj]
    have hb_r6 := w1SDR_i_le2_r6 R i j hj p
    have hb_r7 := w1SDR_i_le2_r7 R i j hj p
    change (if h : d.1 < j + 4 then -(hom2FromP0Equiv R i (j + 4) (-2) (q + 1 + 1)
          ((p1VarToCoord R i j (q + 1 + 1) (p1VarD f)).2 ⟨.rel7S false, rfl⟩) ⟨by omega⟩ r ⟨d.1, h⟩) else 0) +
        (if h : 0 < d.1 ∧ d.1 - 1 < j + 4 then hom2FromP0Equiv R i (j + 4) (-2) (q + 1 + 1)
          ((p1VarToCoord R i j (q + 1 + 1) (p1VarD f)).2 ⟨.rel7S true, rfl⟩) ⟨by omega⟩ r ⟨d.1 - 1, h.2⟩ else 0) +
        (if 2 * j ≤ d.1 then
          match d.1 - 2 * j with
          | 0 => hom2FromP0Equiv R i 1 (-2) (q + 1 + 1) ((p1VarToCoord R i j (q + 1 + 1) (p1VarD f)).2 ⟨.rel6S 0, rfl⟩) ⟨by omega⟩ r 0
          | 1 => hom2FromP0Equiv R i 1 (-2) (q + 1 + 1) ((p1VarToCoord R i j (q + 1 + 1) (p1VarD f)).2 ⟨.rel6S 1, rfl⟩) ⟨by omega⟩ r 0
          | 2 => -(hom2FromP0Equiv R i 1 (-2) (q + 1 + 1) ((p1VarToCoord R i j (q + 1 + 1) (p1VarD f)).2 ⟨.rel6S 4, rfl⟩) ⟨by omega⟩ r 0)
          | 3 => -(hom2FromP0Equiv R i 1 (-2) (q + 1 + 1) ((p1VarToCoord R i j (q + 1 + 1) (p1VarD f)).2 ⟨.rel6S 2, rfl⟩) ⟨by omega⟩ r 0)
          | 4 => -(hom2FromP0Equiv R i 1 (-2) (q + 1 + 1) ((p1VarToCoord R i j (q + 1 + 1) (p1VarD f)).2 ⟨.rel6S 3, rfl⟩) ⟨by omega⟩ r 0)
          | _ => 0
         else 0) = _
    dsimp only [f, b, q]
    simp only [hrel6S, hrel7ST, hrel7SF, hb_r6, hb_r7, Fin.val_zero, Fin.val_one, Fin.val_two]
    exact fpConnectMap_le2_arith R i j hj p d r
  · obtain ⟨n, rfl⟩ : ∃ n, j = n + 3 := ⟨j - 3, by omega⟩
    rw [fpConnectMap_def]
    let q := pSrcQ i
    have hne_q : ¬ (q + 1 = pSrcQ i) := by omega
    set b : (fp1Complex R i (n + 3)).X (pSrcQ i + 1) := (w1SDR R i (n + 3)).i (pSrcQ i + 1) (fun _ ↦ p)
    set x : LayerFX R i (n + 3) (q + 1) := (layerFSplitEquiv R i (n + 3) (q + 1)).symm (0, (0, b))
    set f : P1Var0 R i (n + 3) (q + 1) := layerFToP1Var R i (n + 3) (q + 1) x
    obtain ⟨hrel6S, hrel7ST, hrel7SF⟩ := fpConnectMap_eval_67 R i (n + 3) p r
    have hV0 : ∀ (l : P1Label) (v : (graphRaw R i).Carrier),
        (graphRaw R (n + 3)).labelEnd l (p1VVal f v) = p1VVal f ((graphRaw R i).labelEnd l v) :=
      fun _ _ ↦ by rw [p1VVal_layerFToP1Var]; simp
    have h0_ne0 : ∀ (l : P1Label) (hl0 : l.isPin = false) (hl : labelLayer l ≠ 0) v,
        p1AVal f (pA R (withPin := false) l hl0) v = 0 := fun l hl0 hl ↦
      p1AVal_layerFToP1Var_of_ne0 R x ⟨l, hl0⟩ hl
    have h0_fp0_arrow : ∀ (l : P1Label) (hl0 : l.isPin = false) (hl : labelLayer l = 0),
        (l = .iota00 ∨ l = .iota01 ∨ l = .iotaR0 ∨ l = .iotaRX ∨ l = .iotaRY ∨ l = .rel7_0) →
        ∀ v, p1AVal f (pA R (withPin := false) l hl0) v = 0 := by
      intro l hl0 hl h v
      rw [p1AVal_layerFToP1Var_of_layer0 R x ⟨l, hl0⟩ hl v]
      have hx0 : x ⟨⟨l, hl0⟩, hl⟩ = 0 := by
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl
        · change (hom2SplitCod0Equiv R _ _ _ _ _ _).symm (0, 0) = 0; exact map_zero _
        · change (hom2SplitCod0Equiv R _ _ _ _ _ _).symm (0, 0) = 0; exact map_zero _
        · change (hom2SplitCod0Equiv R _ _ _ _ _ _).symm (0, 0) = 0; exact map_zero _
        · change (hom2SplitCod0Equiv R _ _ _ _ _ _).symm (0, 0) = 0; exact map_zero _
        · change (hom2SplitCod0Equiv R _ _ _ _ _ _).symm (0, 0) = 0; exact map_zero _
        · rfl
      rw [hx0, Hom2.toLM_zero, LinearMap.zero_apply, map_zero]
    have hb_i1 : ∀ (k : Fin n) (r1 : Fin (pSrcDim1 i)),
        hom2FromP1Deg1Equiv R i n 0 (q + 1) b.1 ⟨by omega⟩ r1 k = p ⟨2 * n + 5 - k.1, by omega⟩ r1 := by
      intro k r1
      change hom2FromP1Deg1Equiv R i n 0 (q + 1) ((hom2FromP1Deg1Equiv R i n 0 (q + 1)).symm _) _ r1 k = _
      rw [(hom2FromP1Deg1Equiv R i n 0 (q + 1)).apply_symm_apply]
    have hb_r6 : ∀ (c : Fin 3) (r1 : Fin (pSrcDim1 i)),
        hom2FromP1Equiv R i 1 (-1) (q + 1) (b.2.1 c) ⟨by omega⟩ r1 0 = p ⟨2 * n + 6 + c.1, by omega⟩ r1 := by
      intro c r1
      change hom2FromP1Equiv R i 1 (-1) (q + 1) ((hom2FromP1Equiv R i 1 (-1) (q + 1)).symm _) _ r1 0 = _
      rw [(hom2FromP1Equiv R i 1 (-1) (q + 1)).apply_symm_apply]
    have hb_r7 : ∀ (t : Fin (n + 6)) (r1 : Fin (pSrcDim1 i)),
        hom2FromP1Equiv R i (n + 6) (-1) (q + 1) b.2.2 ⟨by omega⟩ r1 t = p ⟨t.1, by omega⟩ r1 := by
      intro t r1
      change hom2FromP1Equiv R i (n + 6) (-1) (q + 1) ((hom2FromP1Equiv R i (n + 6) (-1) (q + 1)).symm _) _ r1 t = _
      rw [(hom2FromP1Equiv R i (n + 6) (-1) (q + 1)).apply_symm_apply]
    -- Also evaluate `iotaR0_P`, `iotaRX_P`, `iotaRY_P` of `p1VarD f` on `r, k`
    have hiotaR0 : ∀ k : Fin n,
        hom2FromP0Deg1Equiv R i n (-1) (q + 1 + 1)
          ((hom2SplitCod0Equiv R _ _ _ _ _ _ ((p1VarToCoord R i (n + 3) (q + 1 + 1) (p1VarD f)).2 ⟨.iotaR0, rfl⟩)).2) ⟨by omega⟩ r k = 0 := by
      intro k
      have hstep := p1VarD_coord_p0_deg1 R f ⟨.iotaR0, rfl⟩ rfl (hV0 .iotaR0) (by dsimp [P1Label.deg]; omega) r k
      refine (hom2FromP0Deg1Equiv_split_P R _ ⟨by omega⟩ r k).trans (hstep.trans ?_)
      simp only [q, hne_q, ↓reduceIte, one_mul]
      dsimp only [p1LabelBoundary]
      rw [p1AVal_sub_zero R f
        (p1AVal_mul_zero_of_both R f (h0_fp0_arrow .iota00 rfl rfl (by tauto)) (h0_ne0 (.kron 1 true) rfl (by simp [labelLayer])))
        (p1AVal_mul_zero_of_both R f (h0_fp0_arrow .iota01 rfl rfl (by tauto)) (h0_ne0 (.kron 1 false) rfl (by simp [labelLayer])))]
      rfl
    have h_k0_i1 : ∀ (isX : Bool) (k : Fin n),
        (p1AVal f (pA R (withPin := false) (.kron 0 isX) rfl * aiota1 R) (pSrcVec0 R i r) 3).2 k =
        if isX then xPAct R i (p ⟨2 * n + 5 - k.1, by omega⟩) r
        else yPAct R i (p ⟨2 * n + 5 - k.1, by omega⟩) r := by
      intro isX k
      rw [p1AVal_mul_path, h0_ne0 (.kron 0 isX) rfl (by simp [labelLayer]), map_zero, add_zero]
      let L : (graphRaw R i).Carrier →ₗ[R] R :=
        { toFun := fun v ↦ (p1AVal f (aiota1 R) v 3).2 k
          map_add' := fun u v ↦ by simp
          map_smul' := fun c' v ↦ by simp }
      change L (((graphRaw R i).action false (pA R (withPin := false) (.kron 0 isX) rfl)).unop (pSrcVec0 R i r)) = _
      rw [apply_kron0_pSrcVec0 R L isX r]
      have hL : ∀ r1, L (pSrcVec1 R i r1) = p ⟨2 * n + 5 - k.1, by omega⟩ r1 := fun r1 ↦ by
        dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
        rw [p1AVal_layerFToP1Var_of_layer0 R x ⟨.iota1, rfl⟩ rfl, singleV_apply_self]
        have hcomp : x ⟨⟨.iota1, rfl⟩, rfl⟩ = (hom2SplitCod0Equiv R _ _ _ _ _ _).symm (0, b.1) := rfl
        rw [hcomp]
        have h1 : ((hom2SplitCod0Equiv R (graphDim0 i 1) (graphDim1 i 1) (r1Dim0_3 (n + 3)) 4 (graphDim1 (n + 3) 3) (0 + (q + 1 - 1))).symm (0, b.1)).toLM (pSrcVec1 R i r1 1) =
            (0, hom2FromP1Deg1Equiv R i n 0 (q + 1) b.1 ⟨by omega⟩ r1) :=
          (hom2SplitCod0Equiv_symm_snd_toLM_of_b00_zero R b.1 (pSrcVec1 R i r1 1)).trans
            (congrArg (Prod.mk 0) (congrArg Prod.snd (hom2FromP1Deg1Equiv_toLM R b.1 (by omega : q + 1 = pSrcQ i + 1 - 0) r1)))
        dsimp only [P1Label.tgt]
        rw [h1]; exact hb_i1 k r1
      simp only [hL]
    have hiotaRX : ∀ k : Fin n,
        hom2FromP0Deg1Equiv R i n (-1) (q + 1 + 1)
          ((hom2SplitCod0Equiv R _ _ _ _ _ _ ((p1VarToCoord R i (n + 3) (q + 1 + 1) (p1VarD f)).2 ⟨.iotaRX, rfl⟩)).2) ⟨by omega⟩ r k =
        -(xPAct R i (p ⟨2 * n + 5 - k.1, by omega⟩) r) := by
      intro k
      have hstep := p1VarD_coord_p0_deg1 R f ⟨.iotaRX, rfl⟩ rfl (hV0 .iotaRX) (by dsimp [P1Label.deg]; omega) r k
      refine (hom2FromP0Deg1Equiv_split_P R _ ⟨by omega⟩ r k).trans (hstep.trans ?_)
      simp only [q, hne_q, ↓reduceIte, one_mul]
      dsimp only [p1LabelBoundary]
      rw [p1AVal_sub_path,
        p1AVal_mul_zero_of_both R f (h0_fp0_arrow .iota01 rfl rfl (by tauto)) (h0_ne0 (.kron 1 true) rfl (by simp [labelLayer])),
        zero_sub]
      change -((p1AVal f (xP R * aiota1 R) (pSrcVec0 R i r) 3).2 k) = _
      rw [h_k0_i1 true k]; rfl
    have hiotaRY : ∀ k : Fin n,
        hom2FromP0Deg1Equiv R i n (-1) (q + 1 + 1)
          ((hom2SplitCod0Equiv R _ _ _ _ _ _ ((p1VarToCoord R i (n + 3) (q + 1 + 1) (p1VarD f)).2 ⟨.iotaRY, rfl⟩)).2) ⟨by omega⟩ r k =
        -(yPAct R i (p ⟨2 * n + 5 - k.1, by omega⟩) r) := by
      intro k
      have hstep := p1VarD_coord_p0_deg1 R f ⟨.iotaRY, rfl⟩ rfl (hV0 .iotaRY) (by dsimp [P1Label.deg]; omega) r k
      refine (hom2FromP0Deg1Equiv_split_P R _ ⟨by omega⟩ r k).trans (hstep.trans ?_)
      simp only [q, hne_q, ↓reduceIte, one_mul]
      dsimp only [p1LabelBoundary]
      rw [p1AVal_sub_path,
        p1AVal_mul_zero_of_both R f (h0_fp0_arrow .iota00 rfl rfl (by tauto)) (h0_ne0 (.kron 1 false) rfl (by simp [labelLayer])),
        zero_sub]
      change -((p1AVal f (yP R * aiota1 R) (pSrcVec0 R i r) 3).2 k) = _
      rw [h_k0_i1 false k]; rfl
    rw [w0SDR_ge3_p_eval R i n]
    change (if h1 : d.1 < n + 6 then
        -(hom2FromP0Equiv R i (n + 7) (-2) (q + 1 + 1) ((p1VarToCoord R i (n + 3) (q + 1 + 1) (p1VarD f)).2 ⟨.rel7S false, rfl⟩) ⟨by omega⟩ r ⟨d.1, by omega⟩) +
        (if h0 : 0 < d.1 then hom2FromP0Equiv R i (n + 7) (-2) (q + 1 + 1) ((p1VarToCoord R i (n + 3) (q + 1 + 1) (p1VarD f)).2 ⟨.rel7S true, rfl⟩) ⟨by omega⟩ r ⟨d.1 - 1, by omega⟩ else 0)
      else if h2 : d.1 = n + 6 then
        -(hom2FromP0Equiv R i (n + 7) (-2) (q + 1 + 1) ((p1VarToCoord R i (n + 3) (q + 1 + 1) (p1VarD f)).2 ⟨.rel7S false, rfl⟩) ⟨by omega⟩ r ⟨n + 6, by omega⟩) +
        hom2FromP0Equiv R i (n + 7) (-2) (q + 1 + 1) ((p1VarToCoord R i (n + 3) (q + 1 + 1) (p1VarD f)).2 ⟨.rel7S true, rfl⟩) ⟨by omega⟩ r ⟨n + 5, by omega⟩ -
        (if hn : n = 0 then -(hom2FromP0Equiv R i 1 (-2) (q + 1 + 1) ((p1VarToCoord R i (n + 3) (q + 1 + 1) (p1VarD f)).2 ⟨.rel6S 0, rfl⟩) ⟨by omega⟩ r 0)
         else hom2FromP0Deg1Equiv R i n (-1) (q + 1 + 1) ((hom2SplitCod0Equiv R _ _ _ _ _ _ ((p1VarToCoord R i (n + 3) (q + 1 + 1) (p1VarD f)).2 ⟨.iotaRY, rfl⟩)).2) ⟨by omega⟩ r ⟨n - 1, by omega⟩)
      else if h3 : d.1 < 2 * n + 7 then
        let k := 2 * n + 6 - d.1
        hom2FromP0Deg1Equiv R i n (-1) (q + 1 + 1) ((hom2SplitCod0Equiv R _ _ _ _ _ _ ((p1VarToCoord R i (n + 3) (q + 1 + 1) (p1VarD f)).2 ⟨.iotaR0, rfl⟩)).2) ⟨by omega⟩ r ⟨k, by omega⟩ -
        (if hk : k = 0 then -(hom2FromP0Equiv R i 1 (-2) (q + 1 + 1) ((p1VarToCoord R i (n + 3) (q + 1 + 1) (p1VarD f)).2 ⟨.rel6S 0, rfl⟩) ⟨by omega⟩ r 0)
         else hom2FromP0Deg1Equiv R i n (-1) (q + 1 + 1) ((hom2SplitCod0Equiv R _ _ _ _ _ _ ((p1VarToCoord R i (n + 3) (q + 1 + 1) (p1VarD f)).2 ⟨.iotaRY, rfl⟩)).2) ⟨by omega⟩ r ⟨k - 1, by omega⟩) +
        (if hk1 : k + 1 < n then hom2FromP0Deg1Equiv R i n (-1) (q + 1 + 1) ((hom2SplitCod0Equiv R _ _ _ _ _ _ ((p1VarToCoord R i (n + 3) (q + 1 + 1) (p1VarD f)).2 ⟨.iotaRX, rfl⟩)).2) ⟨by omega⟩ r ⟨k + 1, hk1⟩
         else hom2FromP0Equiv R i (n + 7) (-2) (q + 1 + 1) ((p1VarToCoord R i (n + 3) (q + 1 + 1) (p1VarD f)).2 ⟨.rel7S true, rfl⟩) ⟨by omega⟩ r ⟨n + 6, by omega⟩)
      else if h4 : d.1 = 2 * n + 7 then
        hom2FromP0Equiv R i 1 (-2) (q + 1 + 1) ((p1VarToCoord R i (n + 3) (q + 1 + 1) (p1VarD f)).2 ⟨.rel6S 1, rfl⟩) ⟨by omega⟩ r 0 +
        (if hn : n = 0 then hom2FromP0Equiv R i (n + 7) (-2) (q + 1 + 1) ((p1VarToCoord R i (n + 3) (q + 1 + 1) (p1VarD f)).2 ⟨.rel7S true, rfl⟩) ⟨by omega⟩ r ⟨6, by omega⟩
         else hom2FromP0Deg1Equiv R i n (-1) (q + 1 + 1) ((hom2SplitCod0Equiv R _ _ _ _ _ _ ((p1VarToCoord R i (n + 3) (q + 1 + 1) (p1VarD f)).2 ⟨.iotaRX, rfl⟩)).2) ⟨by omega⟩ r ⟨0, by omega⟩)
      else if h5 : d.1 = 2 * n + 8 then
        -(hom2FromP0Equiv R i 1 (-2) (q + 1 + 1) ((p1VarToCoord R i (n + 3) (q + 1 + 1) (p1VarD f)).2 ⟨.rel6S 4, rfl⟩) ⟨by omega⟩ r 0)
      else if h6 : d.1 = 2 * n + 9 then
        -(hom2FromP0Equiv R i 1 (-2) (q + 1 + 1) ((p1VarToCoord R i (n + 3) (q + 1 + 1) (p1VarD f)).2 ⟨.rel6S 2, rfl⟩) ⟨by omega⟩ r 0)
      else
        -(hom2FromP0Equiv R i 1 (-2) (q + 1 + 1) ((p1VarToCoord R i (n + 3) (q + 1 + 1) (p1VarD f)).2 ⟨.rel6S 3, rfl⟩) ⟨by omega⟩ r 0)) = _
    dsimp only [f, x, b, q] at hiotaR0 hiotaRX hiotaRY hb_r6 hb_r7 ⊢
    simp only [hrel6S, hrel7ST, hrel7SF, hiotaR0, hiotaRX, hiotaRY, hb_r6, hb_r7, Fin.val_zero, Fin.val_one, Fin.val_two]
    by_cases h1 : d.1 < n + 6
    · have hlt : d.1 < 2 * (n + 3) + 3 := by omega
      simp only [h1, hlt, ↓reduceDIte, neg_neg]
      by_cases h2 : 2 ≤ d.1
      · have hpos : 0 < d.1 := by omega
        have hpos1 : 0 < d.1 - 1 := by omega
        have hsub : d.1 - 1 - 1 = d.1 - 2 := by omega
        simp only [h2, hpos, hpos1, ↓reduceDIte, hsub]; abel
      · by_cases hpos : 0 < d.1
        · have hnp : ¬ (0 < d.1 - 1) := by omega
          simp only [h2, hpos, hnp, ↓reduceDIte, hxP_zero]; abel
        · simp only [h2, hpos, ↓reduceDIte]; abel
    · by_cases h2 : d.1 = n + 6
      · have hlt : d.1 < 2 * (n + 3) + 3 := by omega
        have hge2 : 2 ≤ d.1 := by omega
        have hlt6 : ¬ (n + 6 < n + 3 + 3) := by omega
        have hpos5 : 0 < n + 5 := by omega
        have hsub5 : (⟨n + 5 - 1, by omega⟩ : Fin (2 * (n + 3) + 3)) = ⟨d.1 - 2, by omega⟩ := Fin.ext (by dsimp; omega)
        simp only [h1, hlt, hge2, hlt6, hpos5, ↓reduceDIte]
        simp only [h2, ↓reduceDIte, hyP_zero, neg_zero, zero_add, hsub5]
        by_cases hn : n = 0
        · subst hn
          have hd6 : (⟨2 * 0 + 6 + 0, by omega⟩ : Fin 9) = ⟨d.1, by omega⟩ := Fin.ext (by dsimp; omega)
          simp only [↓reduceDIte, hd6]; abel
        · have hdn : (⟨2 * n + 5 - (n - 1), by omega⟩ : Fin (2 * (n + 3) + 3)) = ⟨n + 6, by omega⟩ := Fin.ext (by dsimp; omega)
          simp only [hn, ↓reduceDIte, hdn]; abel
      · by_cases h3 : d.1 < 2 * n + 7
        · have hlt : d.1 < 2 * (n + 3) + 3 := by omega
          have hge2 : 2 ≤ d.1 := by omega
          simp only [h1, h2, h3, hlt, hge2, ↓reduceDIte, zero_sub]
          have hY : (if hk : 2 * n + 6 - d.1 = 0 then -(yPAct R i (fun r1 ↦ p ⟨2 * n + 6 + 0, by omega⟩ r1) r)
              else -(yPAct R i (p ⟨2 * n + 5 - (2 * n + 6 - d.1 - 1), by omega⟩) r)) =
              -(yPAct R i (p ⟨d.1, by omega⟩) r) := by
            by_cases hk : 2 * n + 6 - d.1 = 0
            · have heq : (⟨2 * n + 6 + 0, by omega⟩ : Fin (2 * (n + 3) + 3)) = ⟨d.1, by omega⟩ := Fin.ext (by dsimp; omega)
              simp only [hk, ↓reduceDIte, heq]
            · have heq : (⟨2 * n + 5 - (2 * n + 6 - d.1 - 1), by omega⟩ : Fin (2 * (n + 3) + 3)) = ⟨d.1, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              simp only [hk, ↓reduceDIte, heq]
          have hX : (if hk1 : 2 * n + 6 - d.1 + 1 < n then
              -(xPAct R i (p ⟨2 * n + 5 - (2 * n + 6 - d.1 + 1), by omega⟩) r)
              else -(xPAct R i (fun r1 ↦ if ht : 0 < n + 6 then p ⟨n + 6 - 1, by omega⟩ r1 else 0) r)) =
              -(xPAct R i (p ⟨d.1 - 2, by omega⟩) r) := by
            by_cases hk1 : 2 * n + 6 - d.1 + 1 < n
            · have heq : (⟨2 * n + 5 - (2 * n + 6 - d.1 + 1), by omega⟩ : Fin (2 * (n + 3) + 3)) = ⟨d.1 - 2, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              simp only [hk1, ↓reduceDIte, heq]
            · have hpos6 : 0 < n + 6 := by omega
              have heq : (⟨n + 6 - 1, by omega⟩ : Fin (2 * (n + 3) + 3)) = ⟨d.1 - 2, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              simp only [hk1, hpos6, ↓reduceDIte, heq]
          rw [hY, hX]; abel
        · by_cases h4 : d.1 = 2 * n + 7
          · have hlt : d.1 < 2 * (n + 3) + 3 := by omega
            have hge2 : 2 ≤ d.1 := by omega
            have hdy : (⟨2 * n + 6 + 1, by omega⟩ : Fin (2 * (n + 3) + 3)) = ⟨d.1, by omega⟩ := Fin.ext (by dsimp; omega)
            simp only [h1, h2, h3, hlt, hge2, ↓reduceDIte]
            simp only [h4, ↓reduceDIte, hdy]
            by_cases hn : n = 0
            · subst hn
              have hpos6 : 0 < (6 : ℕ) := by omega
              have hdx : (⟨6 - 1, by omega⟩ : Fin 9) = ⟨d.1 - 2, by omega⟩ := Fin.ext (by dsimp; omega)
              simp only [↓reduceDIte, hpos6, hdx]; abel
            · have hdx : (⟨2 * n + 5, by omega⟩ : Fin (2 * (n + 3) + 3)) = ⟨2 * n + 7 - 2, by omega⟩ := Fin.ext (by dsimp; omega)
              simp only [hn, ↓reduceDIte, Nat.sub_zero, hdx]; abel
          · by_cases h5 : d.1 = 2 * n + 8
            · have hlt : d.1 < 2 * (n + 3) + 3 := by omega
              have hge2 : 2 ≤ d.1 := by omega
              have hdy : (⟨2 * n + 6 + 2, by omega⟩ : Fin (2 * (n + 3) + 3)) = ⟨d.1, by omega⟩ := Fin.ext (by dsimp; omega)
              have hdx : (⟨2 * n + 6 + 0, by omega⟩ : Fin (2 * (n + 3) + 3)) = ⟨d.1 - 2, by omega⟩ := Fin.ext (by dsimp; omega)
              simp only [h1, h2, h3, h4, hlt, hge2, ↓reduceDIte]
              simp only [h5, ↓reduceDIte, hdy, hdx]; abel
            · by_cases h6 : d.1 = 2 * n + 9
              · have hlt : ¬ (d.1 < 2 * (n + 3) + 3) := by omega
                have hge2 : 2 ≤ d.1 := by omega
                have hdx : (⟨2 * n + 6 + 1, by omega⟩ : Fin (2 * (n + 3) + 3)) = ⟨d.1 - 2, by omega⟩ := Fin.ext (by dsimp; omega)
                simp only [h1, h2, h3, h4, h5, hlt, hge2, ↓reduceDIte]
                simp only [h6, ↓reduceDIte, hdx]; abel
              · have h7 : d.1 = 2 * n + 10 := by have := d.2; omega
                have hlt : ¬ (d.1 < 2 * (n + 3) + 3) := by omega
                have hge2 : 2 ≤ d.1 := by omega
                have hdx : (⟨2 * n + 6 + 2, by omega⟩ : Fin (2 * (n + 3) + 3)) = ⟨d.1 - 2, by omega⟩ := Fin.ext (by dsimp; omega)
                simp only [h1, h2, h3, h4, h5, h6, hlt, hge2, ↓reduceDIte, hdx]; abel

/-- For `i = 1`, `fp0Complex R 1 j` contracts to `0` since `pSrcDim0 1 = 0`. -/
def w0Zero1 (j : ℕ) : SDR (fp0Complex R 1 j) (GradedComplex.zero R) :=
  let eZero : GradedIso (SDR.singleComplex (R := R) 3 (Fin (2 * j + 5) → Fin 0 → R)) (GradedComplex.zero R) :=
    { e := fun _ ↦
        { toFun := fun _ ↦ PUnit.unit
          invFun := fun _ ↦ 0
          left_inv := fun x ↦ funext fun h ↦ funext fun d ↦ funext fun r ↦ r.elim0
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      comm := fun _ _ ↦ rfl }
  (w0SDR R 1 j).trans (SDR.ofIso eZero)

/-- Contraction of `fPComplex R i j` onto `singleComplex 2 (Fin (2 * (i + j) + 1) → R)`. -/
def fPSDR (i j : ℕ) :
    SDR (fPComplex R i j) (SDR.singleComplex (R := R) 2 (Fin (2 * (i + j) + 1) → R)) :=
  match i with
  | 0 =>
    let δm := (w0SDR R 0 j).mergedTwist (w1SDR R 0 j) (splitFP01Delta R 0 j)
    let hδm := (w0SDR R 0 j).mergedTwist_anti (w1SDR R 0 j) (splitFP01Delta R 0 j) (splitFP01_hδ R 0 j)
    let sMerge := SDR.merge (w0SDR R 0 j) (w1SDR R 0 j) (splitFP01Delta R 0 j) (splitFP01_hδ R 0 j)
    let sTwo := ((SDR.ofIso (splitFP01Iso R 0 j)).trans sMerge).trans
      (SDR.ofIso (twistSingleToTwoTermIso 2 δm hδm))
    let eCod : (Fin (2 * j + 5) → Fin 1 → R) ≃ₗ[R] (Fin ((2 * j + 1) + 4) → R) :=
      { toFun := fun f d ↦ f ⟨d.1, by omega⟩ 0
        invFun := fun g d _ ↦ g ⟨d.1, by omega⟩
        left_inv := fun f ↦ funext fun d ↦ funext fun r ↦ by fin_cases r; rfl
        right_inv := fun g ↦ funext fun d ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let eDom : (Fin (2 * j + 3) → Fin 2 → R) ≃ₗ[R] (Fin ((2 * j + 1) + 2) → Fin 2 → R) :=
      { toFun := fun f d r ↦ f ⟨d.1, by omega⟩ r
        invFun := fun g d r ↦ g ⟨d.1, by omega⟩ r
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let iso2 : GradedIso (SDR.twoTermComplex (R := R) 2 (twistSingleMap 2 δm))
        (SDR.twoTermComplex (R := R) 2 (step2SurjOp R (2 * j + 1))) :=
      twoTermComplexIso 2 eDom eCod (fun p ↦ funext fun d ↦ by
        change fpConnectMap R 0 j p ⟨d.1, by omega⟩ 0 = _
        rw [fpConnectMap_eq R 0 j p ⟨d.1, by omega⟩ 0]
        rfl)
    ((sTwo.trans (SDR.ofIso iso2)).trans (step2SurjSDR R 2 (2 * j + 1))).trans
      (SDR.ofIso (singleComplexIso 2 (finFunCongr R R (by omega))))
  | 1 =>
    -- Here `pSrcDim0 1 = 0`, so `w0SDR` has target `singleComplex 3 (Fin (2*j+5) → Fin 0 → R) ≃ 0`!
    let sMerge := SDR.mergeZeroLeft (w0Zero1 R j) (w1SDR R 1 j) (splitFP01Delta R 1 j) (splitFP01_hδ R 1 j)
    let eH : (Fin (2 * j + 3) → Fin 1 → R) ≃ₗ[R] (Fin (2 * (1 + j) + 1) → R) :=
      { toFun := fun f d ↦ f ⟨d.1, by omega⟩ 0
        invFun := fun g d _ ↦ g ⟨d.1, by omega⟩
        left_inv := fun f ↦ funext fun d ↦ funext fun r ↦ by fin_cases r; rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    ((SDR.ofIso (splitFP01Iso R 1 j)).trans sMerge).trans (SDR.ofIso (singleComplexIso 2 eH))
  | m + 2 =>
    let δm := (w0SDR R (m + 2) j).mergedTwist (w1SDR R (m + 2) j) (splitFP01Delta R (m + 2) j)
    let hδm := (w0SDR R (m + 2) j).mergedTwist_anti (w1SDR R (m + 2) j) (splitFP01Delta R (m + 2) j) (splitFP01_hδ R (m + 2) j)
    let sMerge := SDR.merge (w0SDR R (m + 2) j) (w1SDR R (m + 2) j) (splitFP01Delta R (m + 2) j) (splitFP01_hδ R (m + 2) j)
    let sTwo := ((SDR.ofIso (splitFP01Iso R (m + 2) j)).trans sMerge).trans
      (SDR.ofIso (twistSingleToTwoTermIso 1 δm hδm))
    let iso2 : GradedIso (SDR.twoTermComplex (R := R) 1 (twistSingleMap 1 δm))
        (SDR.twoTermComplex (R := R) 1 (step2InjOp R (2 * j + 3) m)) :=
      twoTermComplexIso 1 (LinearEquiv.refl R _) (LinearEquiv.refl R _) (fun p ↦ funext fun d ↦ funext fun r ↦ by
        change fpConnectMap R (m + 2) j p d r = _
        rw [fpConnectMap_eq R (m + 2) j p d r]
        dsimp only [step2InjOp, xPAct, yPAct, LinearMap.coe_mk, AddHom.coe_mk]
        congr 1
        · by_cases h1 : d.1 < 2 * j + 3 <;> by_cases h2 : 0 < r.1 <;> simp [h1, h2]
        · by_cases h1 : 2 ≤ d.1 <;> by_cases h2 : r.1 < m <;> simp [h1, h2])
    ((sTwo.trans (SDR.ofIso iso2)).trans (step2InjSDR R 1 (2 * j + 3) m)).trans
      (SDR.ofIso (singleComplexIso 2 (finFunCongr R R (by omega))))

/-- Main theorem of `GraphHomF.lean`: Layer 0 (`fComplex R i j`) strongly deformation retracts
onto `singleComplex 2 (Fin (2 * (i + j) + 1) → R)` for ALL `i, j : ℕ`! -/
def fSDR (i j : ℕ) :
    SDR (fComplex R i j) (SDR.singleComplex (R := R) 2 (Fin (2 * (i + j) + 1) → R)) :=
  (SDR.ofIso (splitFOIso R i j)).trans
    (SDR.mergeZeroLeft (fOSDR R i j) (fPSDR R i j) (splitFODelta R i j) (splitFO_hδ R i j))

end ContractionFP

/-! ## Section 5: Export formulas for `(fSDR R i j).p 2` -/

section ExportsF

private lemma sdr_mergeZeroLeft_p {A B H_B : GradedComplex R}
    (SA : SDR A (GradedComplex.zero R)) (SB : SDR B H_B)
    (δ : ∀ s, B.X s →ₗ[R] A.X (s + 1))
    (hδ : ∀ s (b : B.X s), A.d (s + 1) (δ s b) + δ (s + 1) (B.d s b) = 0)
    (s : ℤ) (x : (A.twist B δ hδ).X s) :
    (SDR.mergeZeroLeft SA SB δ hδ).p s x = SB.p s x.2 := by
  change SB.normalize.1.p s x.2 = SB.p s x.2
  rw [SB.normalize.2.2.1]

private lemma sdr_merge_p_snd {A H_A B H_B : GradedComplex R}
    (SA : SDR A H_A) (SB : SDR B H_B)
    (δ : ∀ s, B.X s →ₗ[R] A.X (s + 1))
    (hδ : ∀ s (b : B.X s), A.d (s + 1) (δ s b) + δ (s + 1) (B.d s b) = 0)
    (s : ℤ) (x : (A.twist B δ hδ).X s) :
    ((SDR.merge SA SB δ hδ).p s x).2 = SB.p s x.2 := by
  change SB.normalize.1.p s x.2 = SB.p s x.2
  rw [SB.normalize.2.2.1]

private lemma sdr_merge_p_fst_of_zero {A H_A B H_B : GradedComplex R}
    (SA : SDR A H_A) (SB : SDR B H_B)
    (δ : ∀ s, B.X s →ₗ[R] A.X (s + 1))
    (hδ : ∀ s (b : B.X s), A.d (s + 1) (δ s b) + δ (s + 1) (B.d s b) = 0)
    (s : ℤ) (a : A.X s) :
    ((SDR.merge SA SB δ hδ).p s (a, 0)).1 = SA.p s a := by
  change SA.normalize.1.p s a -
    H_A.cast (by omega : (s - 1) + 1 = s)
      (SA.normalize.1.p ((s - 1) + 1) (δ (s - 1) (SB.normalize.1.h s 0))) = SA.p s a
  rw [map_zero, map_zero, map_zero, map_zero, sub_zero, SA.normalize.2.2.1]

/-- For `i = 0`, `(fSDR R 0 j).p 2 x ⟨rfl⟩ d` depends only on the `FP_1` component (`rel7_1`, `rel6`,
and `iota1_P` when `j ≥ 3`). -/
lemma fSDR_p_zero (j : ℕ) (x : LayerFX R 0 j 2) (d : Fin (2 * (0 + j) + 1)) :
    (fSDR R 0 j).p 2 x ⟨rfl⟩ d =
      (w1SDR R 0 j).p 2 ((layerFSplitEquiv R 0 j 2 x).2.2) ⟨rfl⟩ ⟨d.1, by omega⟩ 0 := by
  change (SDR.mergeZeroLeft (fOSDR R 0 j) (fPSDR R 0 j) (splitFODelta R 0 j) (splitFO_hδ R 0 j)).p 2
    ((splitFOIso R 0 j).e 2 x) ⟨rfl⟩ d = _
  rw [sdr_mergeZeroLeft_p]
  change (((SDR.merge (w0SDR R 0 j) (w1SDR R 0 j) (splitFP01Delta R 0 j) (splitFP01_hδ R 0 j)).p 2
    ((splitFP01Iso R 0 j).e 2 ((layerFSplitEquiv R 0 j 2 x).2))).2 ⟨rfl⟩) ⟨d.1, by omega⟩ 0 = _
  rw [sdr_merge_p_snd]; rfl

/-- For `i = 1`, `(fSDR R 1 j).p 2 x ⟨rfl⟩ d` depends only on the `FP_1` component. -/
lemma fSDR_p_one (j : ℕ) (x : LayerFX R 1 j 2) (d : Fin (2 * (1 + j) + 1)) :
    (fSDR R 1 j).p 2 x ⟨rfl⟩ d =
      (w1SDR R 1 j).p 2 ((layerFSplitEquiv R 1 j 2 x).2.2) ⟨rfl⟩ ⟨d.1, by omega⟩ 0 := by
  change (SDR.mergeZeroLeft (fOSDR R 1 j) (fPSDR R 1 j) (splitFODelta R 1 j) (splitFO_hδ R 1 j)).p 2
    ((splitFOIso R 1 j).e 2 x) ⟨rfl⟩ d = _
  rw [sdr_mergeZeroLeft_p]
  change (SDR.mergeZeroLeft (w0Zero1 R j) (w1SDR R 1 j) (splitFP01Delta R 1 j) (splitFP01_hδ R 1 j)).p 2
    ((splitFP01Iso R 1 j).e 2 ((layerFSplitEquiv R 1 j 2 x).2)) ⟨rfl⟩ ⟨d.1, by omega⟩ 0 = _
  rw [sdr_mergeZeroLeft_p]; rfl

/-- For `i = m + 2`, `(fSDR R (m + 2) j).p 2 x ⟨rfl⟩ d` depends only on the `FP_0` component
via `step2InjProj R (2 * j + 3) m ((w0SDR R (m + 2) j).p 2 fp0 ⟨rfl⟩)`. -/
lemma fSDR_p_succ2 (m j : ℕ) (x : LayerFX R (m + 2) j 2) (d : Fin (2 * (m + 2 + j) + 1)) :
    (fSDR R (m + 2) j).p 2 x ⟨rfl⟩ d =
      step2InjProj R (2 * j + 3) m
        ((w0SDR R (m + 2) j).p 2 ((layerFSplitEquiv R (m + 2) j 2 x).2.1) ⟨rfl⟩)
        (d.cast (by omega)) := by
  -- Note: `FP1X R (m + 2) j 2 = 0` because every arrow in `FP_1` lives in degree `0` or `1` when `i = m + 2`!
  have hfp1_zero : (layerFSplitEquiv R (m + 2) j 2 x).2.2 = 0 := by
    have h0 : ∀ b : FP1X R (m + 2) j 2, b = 0 := fun ⟨i1, r6, r7⟩ ↦ by
      refine Prod.ext ?_ (Prod.ext (funext fun k ↦ ?_) ?_)
      · apply Hom2.ext
        · funext h; exfalso; have := h.down; omega
        · funext h; exfalso; have := h.down; omega
        · funext h; apply LinearMap.ext; intro v; have hv : v = 0 := funext fun r ↦ r.elim0; rw [hv, map_zero]; rfl
        · funext h; exfalso; have := h.down; omega
      · apply (hom2FromP1Equiv R (m + 2) 1 (-1) 2).injective
        change hom2FromP1Equiv R (m + 2) 1 (-1) 2 (r6 k) = hom2FromP1Equiv R (m + 2) 1 (-1) 2 0
        rw [map_zero]; funext h; exfalso; have := h.down; dsimp [pSrcQ] at this; omega
      · apply (hom2FromP1Equiv R (m + 2) (j + 3) (-1) 2).injective
        change hom2FromP1Equiv R (m + 2) (j + 3) (-1) 2 r7 = hom2FromP1Equiv R (m + 2) (j + 3) (-1) 2 0
        rw [map_zero]; funext h; exfalso; have := h.down; dsimp [pSrcQ] at this; omega
    exact h0 _
  change (SDR.mergeZeroLeft (fOSDR R (m + 2) j) (fPSDR R (m + 2) j) (splitFODelta R (m + 2) j) (splitFO_hδ R (m + 2) j)).p 2
    ((splitFOIso R (m + 2) j).e 2 x) ⟨rfl⟩ d = _
  rw [sdr_mergeZeroLeft_p]
  let fp0 : (fp0Complex R (m + 2) j).X 2 := (layerFSplitEquiv R (m + 2) j 2 x).2.1
  have hpair : ((splitFP01Iso R (m + 2) j).e 2 (layerFSplitEquiv R (m + 2) j 2 x).2) = (fp0, 0) :=
    Prod.ext rfl hfp1_zero
  change step2InjProj R (2 * j + 3) m
    ((((SDR.merge (w0SDR R (m + 2) j) (w1SDR R (m + 2) j)
      (splitFP01Delta R (m + 2) j) (splitFP01_hδ R (m + 2) j)).p 2
        ((splitFP01Iso R (m + 2) j).e 2 (layerFSplitEquiv R (m + 2) j 2 x).2)).1 ⟨rfl⟩))
    (d.cast (by omega)) = _
  rw [hpair, sdr_merge_p_fst_of_zero]

end ExportsF

end LayerF

end IntegralARC.ProjectiveLine
