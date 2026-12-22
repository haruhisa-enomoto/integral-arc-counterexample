/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Tactic.Abel

/-!
# Strong deformation retracts and triangular homological perturbation

This module provides a lightweight, self-contained chain-complex and strong deformation retract
(SDR) toolkit over any commutative ring `R : Type`:

1. `GradedComplex R`: a `ℤ`-graded `R`-module with degree `+1` differential `d` satisfying `d² = 0`.
2. `SDR C H`: a strong deformation retract `(i, p, h)` with `p ∘ i = id`, `d i = i d`,
   `p d = d p`, and `d h + h d = id - i p`.
3. `SDR.normalize`: upgrades any SDR to satisfy the side conditions `p ∘ h = 0` and `h ∘ i = 0`.
4. `SDR.trans`: composes two SDRs `C ⇝ H₁ ⇝ H₂`.
5. `SDR.merge`: 2-block triangular homological perturbation for an extension
   `0 → A → A × B → B → 0` with differential `d(a, b) = (d_A a + δ b, d_B b)`.
6. Elementary constructors: `equivZeroSDR`, `splitSurjSDR`, `splitInjSDR`, `ofIso`,
   and cohomology transfer (`acyclic_of_sdr`, `isCoboundary_of_sdr`, `cocycle_lift_of_sdr`).
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

/-! ## Section 1: Graded complexes and strong deformation retracts -/

/-- A `ℤ`-graded cochain complex of `R`-modules. -/
structure GradedComplex (R : Type) [CommRing R] where
  X : ℤ → Type
  [add : ∀ s, AddCommGroup (X s)]
  [mod : ∀ s, Module R (X s)]
  d : ∀ s, X s →ₗ[R] X (s + 1)
  d_comp : ∀ s (x : X s), d (s + 1) (d s x) = 0

attribute [instance] GradedComplex.add GradedComplex.mod

namespace GradedComplex

variable {R : Type} [CommRing R]

/-- Cast along an equality of degrees `s = t`. -/
def cast (C : GradedComplex R) {s t : ℤ} (h : s = t) : C.X s →ₗ[R] C.X t :=
  h ▸ LinearMap.id

@[simp] lemma cast_rfl (C : GradedComplex R) {s : ℤ} (x : C.X s) :
    C.cast rfl x = x := rfl

lemma cast_cast (C : GradedComplex R) {s t u : ℤ} (h₁ : s = t) (h₂ : t = u) (x : C.X s) :
    C.cast h₂ (C.cast h₁ x) = C.cast (h₁.trans h₂) x := by
  subst h₁; subst h₂; rfl

lemma d_cast (C : GradedComplex R) {s t : ℤ} (h : s = t) (x : C.X s) :
    C.d t (C.cast h x) = C.cast (congrArg (· + 1) h) (C.d s x) := by
  subst h; rfl

/-- The zero graded complex. -/
def zero (R : Type) [CommRing R] : GradedComplex R where
  X _ := PUnit
  add _ := inferInstance
  mod _ := inferInstance
  d _ := 0
  d_comp _ _ := rfl

/-- Direct sum of two graded complexes. -/
def prod (A B : GradedComplex R) : GradedComplex R where
  X s := A.X s × B.X s
  add _ := inferInstance
  mod _ := inferInstance
  d s := (A.d s).prodMap (B.d s)
  d_comp s x := Prod.ext (A.d_comp s x.1) (B.d_comp s x.2)

lemma prod_cast (A B : GradedComplex R) {s t : ℤ} (h : s = t) (z : (A.prod B).X s) :
    (A.prod B).cast h z = (A.cast h z.1, B.cast h z.2) := by
  subst h; rfl

/-- Triangular extension `0 → A → A × B → B → 0` with twisted differential
`d(a, b) = (d_A a + δ b, d_B b)` where `d_A ∘ δ + δ ∘ d_B = 0`. -/
def twist (A B : GradedComplex R) (δ : ∀ s, B.X s →ₗ[R] A.X (s + 1))
    (hδ : ∀ s (b : B.X s), A.d (s + 1) (δ s b) + δ (s + 1) (B.d s b) = 0) :
    GradedComplex R where
  X s := A.X s × B.X s
  add _ := inferInstance
  mod _ := inferInstance
  d s :=
    { toFun := fun x ↦ (A.d s x.1 + δ s x.2, B.d s x.2)
      map_add' := fun x y ↦ Prod.ext (by simp; abel) (map_add (B.d s) x.2 y.2)
      map_smul' := fun r x ↦ Prod.ext (by simp [smul_add]) (map_smul (B.d s) r x.2) }
  d_comp s x := Prod.ext
    (by
      change A.d (s + 1) (A.d s x.1 + δ s x.2) + δ (s + 1) (B.d s x.2) = 0
      rw [map_add, A.d_comp, zero_add]
      exact hδ s x.2)
    (B.d_comp s x.2)

lemma twist_cast (A B : GradedComplex R) (δ : ∀ s, B.X s →ₗ[R] A.X (s + 1))
    (hδ : ∀ s (b : B.X s), A.d (s + 1) (δ s b) + δ (s + 1) (B.d s b) = 0)
    {s t : ℤ} (h : s = t) (z : (A.twist B δ hδ).X s) :
    (A.twist B δ hδ).cast h z = (A.cast h z.1, B.cast h z.2) := by
  subst h; rfl

/-- A cocycle of degree `s` is a coboundary (`∃ y, d y = x` up to degree cast). -/
def IsCoboundary (C : GradedComplex R) {s : ℤ} (x : C.X s) : Prop :=
  ∃ y : C.X (s - 1), C.cast (by omega : (s - 1) + 1 = s) (C.d (s - 1) y) = x

/-- A graded complex is acyclic if every cocycle is a coboundary. -/
def IsAcyclic (C : GradedComplex R) : Prop :=
  ∀ (s : ℤ) (x : C.X s), C.d s x = 0 → C.IsCoboundary x

lemma zero_isAcyclic (R : Type) [CommRing R] : (GradedComplex.zero R).IsAcyclic :=
  fun _ _ _ ↦ ⟨PUnit.unit, rfl⟩

end GradedComplex

/-- A degreewise linear isomorphism commuting with differentials. -/
structure GradedIso {R : Type} [CommRing R] (C D : GradedComplex R) where
  e : ∀ s, C.X s ≃ₗ[R] D.X s
  comm : ∀ s (x : C.X s), D.d s (e s x) = e (s + 1) (C.d s x)

/-- A strong deformation retract from `C` onto `H`. -/
structure SDR {R : Type} [CommRing R] (C H : GradedComplex R) where
  i : ∀ s, H.X s →ₗ[R] C.X s
  p : ∀ s, C.X s →ₗ[R] H.X s
  h : ∀ s, C.X s →ₗ[R] C.X (s - 1)
  p_i : ∀ s (u : H.X s), p s (i s u) = u
  d_i : ∀ s (u : H.X s), C.d s (i s u) = i (s + 1) (H.d s u)
  p_d : ∀ s (x : C.X s), p (s + 1) (C.d s x) = H.d s (p s x)
  htpy : ∀ s (x : C.X s),
    C.cast (by omega : (s - 1) + 1 = s) (C.d (s - 1) (h s x)) +
      C.cast (by omega : (s + 1) - 1 = s) (h (s + 1) (C.d s x)) =
    x - i s (p s x)

namespace SDR

variable {R : Type} [CommRing R]

lemma cast_i {C H : GradedComplex R} (S : SDR C H) {s t : ℤ} (heq : s = t) (u : H.X s) :
    C.cast heq (S.i s u) = S.i t (H.cast heq u) := by
  subst heq; rfl

lemma cast_p {C H : GradedComplex R} (S : SDR C H) {s t : ℤ} (heq : s = t) (x : C.X s) :
    H.cast heq (S.p s x) = S.p t (C.cast heq x) := by
  subst heq; rfl

lemma cast_h {C H : GradedComplex R} (S : SDR C H) {s t : ℤ} (heq : s = t) (x : C.X s) :
    C.cast (congrArg (· - 1) heq) (S.h s x) = S.h t (C.cast heq x) := by
  subst heq; rfl

/-- An SDR with side conditions `p ∘ h = 0` and `h ∘ i = 0`. -/
structure Normalized {C H : GradedComplex R} (S : SDR C H) : Prop where
  p_h : ∀ s (x : C.X s), S.p (s - 1) (S.h s x) = 0
  h_i : ∀ s (u : H.X s), S.h s (S.i s u) = 0

/-- Upgrade any SDR to satisfy the side conditions `p ∘ h = 0` and `h ∘ i = 0`
by replacing `h` with `(1 - i p) ∘ h ∘ (1 - i p)`. -/
def normalize {C H : GradedComplex R} (S : SDR C H) :
    { S' : SDR C H // S'.i = S.i ∧ S'.p = S.p ∧ S'.Normalized } := by
  let q : ∀ s, C.X s →ₗ[R] C.X s := fun s ↦ LinearMap.id - (S.i s).comp (S.p s)
  have hq_i : ∀ s u, q s (S.i s u) = 0 := fun s u ↦ by
    change S.i s u - S.i s (S.p s (S.i s u)) = 0
    rw [S.p_i, sub_self]
  have hp_q : ∀ s x, S.p s (q s x) = 0 := fun s x ↦ by
    change S.p s (x - S.i s (S.p s x)) = 0
    rw [map_sub, S.p_i, sub_self]
  have hq_q : ∀ s x, q s (q s x) = q s x := fun s x ↦ by
    change q s x - S.i s (S.p s (q s x)) = q s x
    rw [hp_q, map_zero, sub_zero]
  have hd_q : ∀ s x, C.d s (q s x) = q (s + 1) (C.d s x) := fun s x ↦ by
    change C.d s (x - S.i s (S.p s x)) = C.d s x - S.i (s + 1) (S.p (s + 1) (C.d s x))
    rw [map_sub, S.d_i, S.p_d]
  have hq_cast : ∀ {s t : ℤ} (heq : s = t) (x : C.X s), C.cast heq (q s x) = q t (C.cast heq x) := by
    intro s t heq x; subst heq; rfl
  let h' : ∀ s, C.X s →ₗ[R] C.X (s - 1) := fun s ↦ (q (s - 1)).comp ((S.h s).comp (q s))
  refine ⟨{
    i := S.i
    p := S.p
    h := h'
    p_i := S.p_i
    d_i := S.d_i
    p_d := S.p_d
    htpy := fun s x ↦ by
      have h1 : C.cast (by omega : (s - 1) + 1 = s) (C.d (s - 1) (h' s x)) =
          q s (C.cast (by omega : (s - 1) + 1 = s) (C.d (s - 1) (S.h s (q s x)))) := by
        change C.cast _ (C.d (s - 1) (q (s - 1) (S.h s (q s x)))) = _
        rw [hd_q, hq_cast]
      have h2 : C.cast (by omega : (s + 1) - 1 = s) (h' (s + 1) (C.d s x)) =
          q s (C.cast (by omega : (s + 1) - 1 = s) (S.h (s + 1) (C.d s (q s x)))) := by
        change C.cast _ (q ((s + 1) - 1) (S.h (s + 1) (q (s + 1) (C.d s x)))) = _
        rw [← hd_q, ← hq_cast]
      rw [h1, h2, ← map_add, S.htpy s (q s x), hp_q, map_zero, sub_zero]
      exact hq_q s x },
    rfl, rfl,
    ⟨fun s x ↦ hp_q (s - 1) (S.h s (q s x)),
     fun s u ↦ by
       change q (s - 1) (S.h s (q s (S.i s u))) = 0
       rw [hq_i, map_zero, map_zero]⟩⟩

/-- Identity SDR on any graded complex. -/
def refl (C : GradedComplex R) : SDR C C where
  i _ := LinearMap.id
  p _ := LinearMap.id
  h _ := 0
  p_i _ _ := rfl
  d_i _ _ := rfl
  p_d _ _ := rfl
  htpy _ x := by simp

/-- Transport an SDR along a graded isomorphism. -/
def ofIso {C D : GradedComplex R} (e : GradedIso C D) : SDR C D where
  i s := (e.e s).symm.toLinearMap
  p s := (e.e s).toLinearMap
  h _ := 0
  p_i s u := (e.e s).apply_symm_apply u
  d_i s u := by
    apply (e.e (s + 1)).injective
    rw [← e.comm]
    simp
  p_d s x := (e.comm s x).symm
  htpy s x := by simp

/-- Composition of two SDRs `C ⇝ H₁` and `H₁ ⇝ H₂`. -/
def trans {C H₁ H₂ : GradedComplex R} (S₁ : SDR C H₁) (S₂ : SDR H₁ H₂) : SDR C H₂ where
  i s := (S₁.i s).comp (S₂.i s)
  p s := (S₂.p s).comp (S₁.p s)
  h s := S₁.h s + (S₁.i (s - 1)).comp ((S₂.h s).comp (S₁.p s))
  p_i s u := by simp [S₁.p_i, S₂.p_i]
  d_i s u := by simp [S₁.d_i, S₂.d_i]
  p_d s x := by simp [S₁.p_d, S₂.p_d]
  htpy s x := by
    simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add, S₁.d_i, S₁.p_d]
    have h1 := S₁.htpy s x
    have h2 := S₂.htpy s (S₁.p s x)
    have hcast1 : C.cast (by omega : (s - 1) + 1 = s) (S₁.i ((s - 1) + 1) (H₁.d (s - 1) (S₂.h s (S₁.p s x)))) =
        S₁.i s (H₁.cast (by omega : (s - 1) + 1 = s) (H₁.d (s - 1) (S₂.h s (S₁.p s x)))) :=
      S₁.cast_i (by omega) _
    have hcast2 : C.cast (by omega : (s + 1) - 1 = s) (S₁.i ((s + 1) - 1) (S₂.h (s + 1) (H₁.d s (S₁.p s x)))) =
        S₁.i s (H₁.cast (by omega : (s + 1) - 1 = s) (S₂.h (s + 1) (H₁.d s (S₁.p s x)))) :=
      S₁.cast_i (by omega) _
    rw [hcast1, hcast2]
    have hsum :
        (C.cast (by omega) (C.d (s - 1) (S₁.h s x)) +
          S₁.i s (H₁.cast (by omega) (H₁.d (s - 1) (S₂.h s (S₁.p s x))))) +
        (C.cast (by omega) (S₁.h (s + 1) (C.d s x)) +
          S₁.i s (H₁.cast (by omega) (S₂.h (s + 1) (H₁.d s (S₁.p s x))))) =
        (C.cast (by omega) (C.d (s - 1) (S₁.h s x)) + C.cast (by omega) (S₁.h (s + 1) (C.d s x))) +
        S₁.i s (H₁.cast (by omega) (H₁.d (s - 1) (S₂.h s (S₁.p s x))) +
          H₁.cast (by omega) (S₂.h (s + 1) (H₁.d s (S₁.p s x)))) := by
      rw [map_add]; abel
    rw [hsum, h1, h2, map_sub]
    abel

/-- Direct sum (product) of two SDRs `A ⇝ H_A` and `B ⇝ H_B`. -/
def prod {A H_A B H_B : GradedComplex R} (SA : SDR A H_A) (SB : SDR B H_B) :
    SDR (A.prod B) (H_A.prod H_B) where
  i s := (SA.i s).prodMap (SB.i s)
  p s := (SA.p s).prodMap (SB.p s)
  h s := (SA.h s).prodMap (SB.h s)
  p_i s u := Prod.ext (SA.p_i s u.1) (SB.p_i s u.2)
  d_i s u := Prod.ext (SA.d_i s u.1) (SB.d_i s u.2)
  p_d s x := Prod.ext (SA.p_d s x.1) (SB.p_d s x.2)
  htpy s x := by
    rw [GradedComplex.prod_cast A B, GradedComplex.prod_cast A B]
    exact Prod.ext (SA.htpy s x.1) (SB.htpy s x.2)

/-! ## Section 2: 2-block triangular homological perturbation (`SDR.merge`) -/

/-- Induced perturbation `δ_H = p_A ∘ δ ∘ i_B` on `H_B → H_A[1]`. -/
def mergedTwist {A H_A B H_B : GradedComplex R} (SA : SDR A H_A) (SB : SDR B H_B)
    (δ : ∀ s, B.X s →ₗ[R] A.X (s + 1)) (s : ℤ) : H_B.X s →ₗ[R] H_A.X (s + 1) :=
  (SA.p (s + 1)).comp ((δ s).comp (SB.i s))

lemma mergedTwist_anti {A H_A B H_B : GradedComplex R} (SA : SDR A H_A) (SB : SDR B H_B)
    (δ : ∀ s, B.X s →ₗ[R] A.X (s + 1))
    (hδ : ∀ s (b : B.X s), A.d (s + 1) (δ s b) + δ (s + 1) (B.d s b) = 0)
    (s : ℤ) (v : H_B.X s) :
    H_A.d (s + 1) (mergedTwist SA SB δ s v) +
      mergedTwist SA SB δ (s + 1) (H_B.d s v) = 0 := by
  dsimp only [mergedTwist, LinearMap.comp_apply]
  rw [← SA.p_d, ← SB.d_i, ← map_add, hδ, map_zero]

/-- **2-Block Triangular Homological Perturbation Lemma:**
Given a triangular extension `C = A.twist B δ` and SDRs `A ⇝ H_A`, `B ⇝ H_B`,
there is an explicit SDR from `A.twist B δ` onto `H_A.twist H_B (p_A ∘ δ ∘ i_B)`. -/
def merge {A H_A B H_B : GradedComplex R} (SA0 : SDR A H_A) (SB0 : SDR B H_B)
    (δ : ∀ s, B.X s →ₗ[R] A.X (s + 1))
    (hδ : ∀ s (b : B.X s), A.d (s + 1) (δ s b) + δ (s + 1) (B.d s b) = 0) :
    SDR (A.twist B δ hδ)
      (H_A.twist H_B (mergedTwist SA0 SB0 δ) (mergedTwist_anti SA0 SB0 δ hδ)) := by
  let nA := SA0.normalize
  let nB := SB0.normalize
  let SA : SDR A H_A := nA.1
  let SB : SDR B H_B := nB.1
  have hSA_i : SA.i = SA0.i := nA.2.1
  have hSA_p : SA.p = SA0.p := nA.2.2.1
  have hSB_i : SB.i = SB0.i := nB.2.1
  have hSB_p : SB.p = SB0.p := nB.2.2.1
  have hNormA : SA.Normalized := nA.2.2.2
  have hNormB : SB.Normalized := nB.2.2.2
  have hmt : ∀ s v, mergedTwist SA0 SB0 δ s v = SA.p (s + 1) (δ s (SB.i s v)) := fun s v ↦ by
    dsimp only [mergedTwist, LinearMap.comp_apply]; rw [hSA_p, hSB_i]
  have hδ_cast : ∀ {s t : ℤ} (heq : s = t) (b : B.X s),
      A.cast (congrArg (· + 1) heq) (δ s b) = δ t (B.cast heq b) := by
    intro s t heq b; subst heq; rfl
  let C := A.twist B δ hδ
  let H := H_A.twist H_B (mergedTwist SA0 SB0 δ) (mergedTwist_anti SA0 SB0 δ hδ)
  let iMap : ∀ s, H.X s →ₗ[R] C.X s := fun s ↦
    { toFun := fun u ↦
        (SA.i s u.1 - A.cast (by omega : (s + 1) - 1 = s) (SA.h (s + 1) (δ s (SB.i s u.2))),
         SB.i s u.2)
      map_add' := fun u v ↦ Prod.ext (by
          change SA.i s (u.1 + v.1) - A.cast _ (SA.h (s + 1) (δ s (SB.i s (u.2 + v.2)))) =
            (SA.i s u.1 - _) + (SA.i s v.1 - _)
          simp only [map_add]; abel)
        (map_add (SB.i s) u.2 v.2)
      map_smul' := fun r u ↦ Prod.ext (by
          change SA.i s (r • u.1) - A.cast _ (SA.h (s + 1) (δ s (SB.i s (r • u.2)))) =
            r • (SA.i s u.1 - _)
          simp only [map_smul, smul_sub])
        (map_smul (SB.i s) r u.2) }
  let pMap : ∀ s, C.X s →ₗ[R] H.X s := fun s ↦
    { toFun := fun x ↦
        (SA.p s x.1 -
          H_A.cast (by omega : (s - 1) + 1 = s) (SA.p ((s - 1) + 1) (δ (s - 1) (SB.h s x.2))),
         SB.p s x.2)
      map_add' := fun x y ↦ Prod.ext (by
          change SA.p s (x.1 + y.1) - H_A.cast _ (SA.p _ (δ _ (SB.h s (x.2 + y.2)))) =
            (SA.p s x.1 - _) + (SA.p s y.1 - _)
          simp only [map_add]; abel)
        (map_add (SB.p s) x.2 y.2)
      map_smul' := fun r x ↦ Prod.ext (by
          change SA.p s (r • x.1) - H_A.cast _ (SA.p _ (δ _ (SB.h s (r • x.2)))) =
            r • (SA.p s x.1 - _)
          simp only [map_smul, smul_sub])
        (map_smul (SB.p s) r x.2) }
  let hMap : ∀ s, C.X s →ₗ[R] C.X (s - 1) := fun s ↦
    { toFun := fun x ↦
        (SA.h s x.1 -
          A.cast (by omega : ((s - 1) + 1) - 1 = s - 1)
            (SA.h ((s - 1) + 1) (δ (s - 1) (SB.h s x.2))),
         SB.h s x.2)
      map_add' := fun x y ↦ Prod.ext (by
          change SA.h s (x.1 + y.1) - A.cast _ (SA.h _ (δ _ (SB.h s (x.2 + y.2)))) =
            (SA.h s x.1 - _) + (SA.h s y.1 - _)
          simp only [map_add]; abel)
        (map_add (SB.h s) x.2 y.2)
      map_smul' := fun r x ↦ Prod.ext (by
          change SA.h s (r • x.1) - A.cast _ (SA.h _ (δ _ (SB.h s (r • x.2)))) =
            r • (SA.h s x.1 - _)
          simp only [map_smul, smul_sub])
        (map_smul (SB.h s) r x.2) }
  refine
    { i := iMap
      p := pMap
      h := hMap
      p_i := fun s u ↦ Prod.ext ?_ (SB.p_i s u.2)
      d_i := fun s u ↦ Prod.ext ?_ (SB.d_i s u.2)
      p_d := fun s x ↦ Prod.ext ?_ (SB.p_d s x.2)
      htpy := fun s x ↦ ?_ }
  · -- `p_i` first component
    change SA.p s (SA.i s u.1 - A.cast (by omega) (SA.h (s + 1) (δ s (SB.i s u.2)))) -
        H_A.cast (by omega) (SA.p ((s - 1) + 1) (δ (s - 1) (SB.h s (SB.i s u.2)))) = u.1
    rw [map_sub, SA.p_i, hNormB.h_i, map_zero, map_zero, map_zero, sub_zero]
    rw [← SA.cast_p (by omega : (s + 1) - 1 = s), hNormA.p_h, map_zero, sub_zero]
  · -- `d_i` first component
    change A.d s (SA.i s u.1 - A.cast (by omega : (s + 1) - 1 = s) (SA.h (s + 1) (δ s (SB.i s u.2)))) +
        δ s (SB.i s u.2) =
      SA.i (s + 1) (H_A.d s u.1 + mergedTwist SA0 SB0 δ s u.2) -
        A.cast (by omega : ((s + 1) + 1) - 1 = s + 1) (SA.h ((s + 1) + 1) (δ (s + 1) (SB.i (s + 1) (H_B.d s u.2))))
    rw [map_sub, SA.d_i, map_add, hmt s u.2, ← SB.d_i]
    have hAht := SA.htpy (s + 1) (δ s (SB.i s u.2))
    have hcast_d : A.d s (A.cast (by omega : (s + 1) - 1 = s) (SA.h (s + 1) (δ s (SB.i s u.2)))) =
        A.cast (by omega : ((s + 1) - 1) + 1 = s + 1) (A.d ((s + 1) - 1) (SA.h (s + 1) (δ s (SB.i s u.2)))) := by
      rw [A.d_cast (by omega : (s + 1) - 1 = s)]
    rw [hcast_d]
    have hanti : A.d (s + 1) (δ s (SB.i s u.2)) = - δ (s + 1) (B.d s (SB.i s u.2)) :=
      eq_neg_of_add_eq_zero_left (hδ s (SB.i s u.2))
    rw [hanti, map_neg, map_neg] at hAht
    have hsol : A.cast (by omega : ((s + 1) - 1) + 1 = s + 1)
          (A.d ((s + 1) - 1) (SA.h (s + 1) (δ s (SB.i s u.2)))) =
        δ s (SB.i s u.2) - SA.i (s + 1) (SA.p (s + 1) (δ s (SB.i s u.2))) +
          A.cast (by omega : ((s + 1) + 1) - 1 = s + 1)
            (SA.h ((s + 1) + 1) (δ (s + 1) (B.d s (SB.i s u.2)))) := by
      have := congrArg (fun z ↦ z + A.cast (by omega : ((s + 1) + 1) - 1 = s + 1)
          (SA.h ((s + 1) + 1) (δ (s + 1) (B.d s (SB.i s u.2))))) hAht
      simpa [sub_eq_add_neg, add_assoc] using this
    rw [hsol]
    abel
  · -- `p_d` first component
    change SA.p (s + 1) (A.d s x.1 + δ s x.2) -
        H_A.cast (by omega : ((s + 1) - 1) + 1 = s + 1)
          (SA.p (((s + 1) - 1) + 1) (δ ((s + 1) - 1) (SB.h (s + 1) (B.d s x.2)))) =
      H_A.d s (SA.p s x.1 - H_A.cast (by omega : (s - 1) + 1 = s)
          (SA.p ((s - 1) + 1) (δ (s - 1) (SB.h s x.2)))) +
        mergedTwist SA0 SB0 δ s (SB.p s x.2)
    rw [map_add, SA.p_d, map_sub, hmt s (SB.p s x.2)]
    have hBht := SB.htpy s x.2
    have h1 : H_A.cast (by omega : ((s + 1) - 1) + 1 = s + 1)
          (SA.p (((s + 1) - 1) + 1) (δ ((s + 1) - 1) (SB.h (s + 1) (B.d s x.2)))) =
        SA.p (s + 1) (δ s (B.cast (by omega : (s + 1) - 1 = s) (SB.h (s + 1) (B.d s x.2)))) := by
      rw [SA.cast_p, hδ_cast (by omega : (s + 1) - 1 = s)]
    have h2 : H_A.d s (H_A.cast (by omega : (s - 1) + 1 = s)
          (SA.p ((s - 1) + 1) (δ (s - 1) (SB.h s x.2)))) =
        SA.p (s + 1) (A.d s (A.cast (by omega : (s - 1) + 1 = s) (δ (s - 1) (SB.h s x.2)))) := by
      rw [SA.cast_p, ← SA.p_d]
    have h3 : A.d s (A.cast (by omega : (s - 1) + 1 = s) (δ (s - 1) (SB.h s x.2))) =
        - δ s (B.cast (by omega : (s - 1) + 1 = s) (B.d (s - 1) (SB.h s x.2))) := by
      rw [A.d_cast (by omega : (s - 1) + 1 = s),
        eq_neg_of_add_eq_zero_left (hδ (s - 1) (SB.h s x.2)), map_neg,
        hδ_cast (by omega : (s - 1) + 1 = s)]
    rw [h1, h2, h3, map_neg, sub_neg_eq_add]
    have hBsol : B.cast (by omega : (s + 1) - 1 = s) (SB.h (s + 1) (B.d s x.2)) =
        x.2 - SB.i s (SB.p s x.2) -
          B.cast (by omega : (s - 1) + 1 = s) (B.d (s - 1) (SB.h s x.2)) := by
      have := congrArg (fun z ↦ z - B.cast (by omega : (s - 1) + 1 = s) (B.d (s - 1) (SB.h s x.2))) hBht
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
    rw [hBsol, map_sub, map_sub, map_sub, map_sub]
    abel
  · -- `htpy` both components
    rw [GradedComplex.twist_cast A B δ hδ, GradedComplex.twist_cast A B δ hδ]
    refine Prod.ext ?_ (SB.htpy s x.2)
    change A.cast (by omega : (s - 1) + 1 = s)
        (A.d (s - 1) (SA.h s x.1 - A.cast (by omega : ((s - 1) + 1) - 1 = s - 1)
          (SA.h ((s - 1) + 1) (δ (s - 1) (SB.h s x.2)))) + δ (s - 1) (SB.h s x.2)) +
      A.cast (by omega : (s + 1) - 1 = s)
        (SA.h (s + 1) (A.d s x.1 + δ s x.2) -
          A.cast (by omega : (((s + 1) - 1) + 1) - 1 = (s + 1) - 1)
            (SA.h (((s + 1) - 1) + 1) (δ ((s + 1) - 1) (SB.h (s + 1) (B.d s x.2))))) =
      x.1 - (SA.i s (SA.p s x.1 - H_A.cast (by omega : (s - 1) + 1 = s)
          (SA.p ((s - 1) + 1) (δ (s - 1) (SB.h s x.2)))) -
        A.cast (by omega : (s + 1) - 1 = s) (SA.h (s + 1) (δ s (SB.i s (SB.p s x.2)))))
    simp only [map_add, map_sub]
    have hA1 := SA.htpy s x.1
    have hA2 := SA.htpy ((s - 1) + 1) (δ (s - 1) (SB.h s x.2))
    have hB := SB.htpy s x.2
    have ht1 : A.cast (by omega : (s - 1) + 1 = s)
          (A.d (s - 1) (A.cast (by omega : ((s - 1) + 1) - 1 = s - 1)
            (SA.h ((s - 1) + 1) (δ (s - 1) (SB.h s x.2))))) =
        A.cast (by omega : (s - 1) + 1 = s)
          (A.cast (by omega : (((s - 1) + 1) - 1) + 1 = (s - 1) + 1)
            (A.d (((s - 1) + 1) - 1) (SA.h ((s - 1) + 1) (δ (s - 1) (SB.h s x.2))))) := by
      rw [A.d_cast (by omega : ((s - 1) + 1) - 1 = s - 1)]
    have ht2 : A.cast (by omega : (s - 1) + 1 = s)
          (A.cast (by omega : (((s - 1) + 1) + 1) - 1 = (s - 1) + 1)
            (SA.h (((s - 1) + 1) + 1) (A.d ((s - 1) + 1) (δ (s - 1) (SB.h s x.2))))) =
        - A.cast (by omega : (s + 1) - 1 = s)
            (SA.h (s + 1) (δ s (B.cast (by omega : (s - 1) + 1 = s) (B.d (s - 1) (SB.h s x.2))))) := by
      rw [eq_neg_of_add_eq_zero_left (hδ (s - 1) (SB.h s x.2)), map_neg, map_neg, map_neg]
      congr 1
      rw [A.cast_cast]
      have hheq : ((s - 1) + 1) + 1 = s + 1 := by omega
      have hcast_h : A.cast (congrArg (· - 1) hheq)
          (SA.h (((s - 1) + 1) + 1) (δ ((s - 1) + 1) (B.d (s - 1) (SB.h s x.2)))) =
        SA.h (s + 1) (A.cast hheq (δ ((s - 1) + 1) (B.d (s - 1) (SB.h s x.2)))) :=
        SA.cast_h hheq _
      have hcast_δ : A.cast hheq (δ ((s - 1) + 1) (B.d (s - 1) (SB.h s x.2))) =
          δ s (B.cast (by omega : (s - 1) + 1 = s) (B.d (s - 1) (SB.h s x.2))) :=
        hδ_cast (by omega : (s - 1) + 1 = s) _
      rw [← hcast_δ, ← hcast_h, A.cast_cast]
    have htA2 : A.cast (by omega : (s - 1) + 1 = s)
          (A.d (s - 1) (A.cast (by omega : ((s - 1) + 1) - 1 = s - 1)
            (SA.h ((s - 1) + 1) (δ (s - 1) (SB.h s x.2))))) =
        A.cast (by omega : (s - 1) + 1 = s) (δ (s - 1) (SB.h s x.2)) -
          SA.i s (H_A.cast (by omega : (s - 1) + 1 = s)
            (SA.p ((s - 1) + 1) (δ (s - 1) (SB.h s x.2)))) +
          A.cast (by omega : (s + 1) - 1 = s)
            (SA.h (s + 1) (δ s (B.cast (by omega : (s - 1) + 1 = s) (B.d (s - 1) (SB.h s x.2))))) := by
      have hc := congrArg (A.cast (by omega : (s - 1) + 1 = s)) hA2
      rw [map_add, map_sub, SA.cast_i, ht2] at hc
      rw [ht1]
      have := congrArg (fun z ↦ z + A.cast (by omega : (s + 1) - 1 = s)
          (SA.h (s + 1) (δ s (B.cast (by omega : (s - 1) + 1 = s) (B.d (s - 1) (SB.h s x.2)))))) hc
      simpa [sub_eq_add_neg, add_assoc] using this
    have ht3 : A.cast (by omega : (s + 1) - 1 = s)
          (A.cast (by omega : (((s + 1) - 1) + 1) - 1 = (s + 1) - 1)
            (SA.h (((s + 1) - 1) + 1) (δ ((s + 1) - 1) (SB.h (s + 1) (B.d s x.2))))) =
        A.cast (by omega : (s + 1) - 1 = s)
          (SA.h (s + 1) (δ s (B.cast (by omega : (s + 1) - 1 = s) (SB.h (s + 1) (B.d s x.2))))) := by
      rw [A.cast_cast]
      have hheq : ((s + 1) - 1) + 1 = s + 1 := by omega
      have hcast_h := SA.cast_h hheq (δ ((s + 1) - 1) (SB.h (s + 1) (B.d s x.2)))
      have hcast_δ := hδ_cast (by omega : (s + 1) - 1 = s) (SB.h (s + 1) (B.d s x.2))
      rw [← hcast_δ, ← hcast_h, A.cast_cast]
    rw [htA2, ht3]
    have hBcomb :
        A.cast (by omega : (s + 1) - 1 = s) (SA.h (s + 1) (δ s x.2)) -
          A.cast (by omega : (s + 1) - 1 = s)
            (SA.h (s + 1) (δ s (B.cast (by omega : (s + 1) - 1 = s) (SB.h (s + 1) (B.d s x.2))))) -
          A.cast (by omega : (s + 1) - 1 = s)
            (SA.h (s + 1) (δ s (B.cast (by omega : (s - 1) + 1 = s) (B.d (s - 1) (SB.h s x.2))))) =
        A.cast (by omega : (s + 1) - 1 = s) (SA.h (s + 1) (δ s (SB.i s (SB.p s x.2)))) := by
      rw [← map_sub, ← map_sub, ← map_sub, ← map_sub, ← map_sub, ← map_sub]
      congr 3
      have := congrArg (fun z ↦ x.2 - z) hB
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
    calc
      A.cast (by omega) (A.d (s - 1) (SA.h s x.1)) -
        (A.cast (by omega) (δ (s - 1) (SB.h s x.2)) -
          SA.i s (H_A.cast (by omega) (SA.p ((s - 1) + 1) (δ (s - 1) (SB.h s x.2)))) +
          A.cast (by omega) (SA.h (s + 1) (δ s (B.cast (by omega) (B.d (s - 1) (SB.h s x.2)))))) +
        A.cast (by omega) (δ (s - 1) (SB.h s x.2)) +
        (A.cast (by omega) (SA.h (s + 1) (A.d s x.1)) +
          A.cast (by omega) (SA.h (s + 1) (δ s x.2)) -
          A.cast (by omega) (SA.h (s + 1) (δ s (B.cast (by omega) (SB.h (s + 1) (B.d s x.2))))))
        = (A.cast (by omega) (A.d (s - 1) (SA.h s x.1)) +
            A.cast (by omega) (SA.h (s + 1) (A.d s x.1))) +
          (A.cast (by omega) (SA.h (s + 1) (δ s x.2)) -
            A.cast (by omega) (SA.h (s + 1) (δ s (B.cast (by omega) (SB.h (s + 1) (B.d s x.2))))) -
            A.cast (by omega) (SA.h (s + 1) (δ s (B.cast (by omega) (B.d (s - 1) (SB.h s x.2)))))) +
          SA.i s (H_A.cast (by omega) (SA.p ((s - 1) + 1) (δ (s - 1) (SB.h s x.2)))) := by abel
      _ = (x.1 - SA.i s (SA.p s x.1)) +
          A.cast (by omega) (SA.h (s + 1) (δ s (SB.i s (SB.p s x.2)))) +
          SA.i s (H_A.cast (by omega) (SA.p ((s - 1) + 1) (δ (s - 1) (SB.h s x.2)))) := by
          rw [hA1, hBcomb]
      _ = _ := by abel

/-! ## Section 3: Elementary 1-term and 2-term SDR constructors -/

/-- A single-degree complex `M` concentrated in degree `q`, built via `PLift (s = q) → M`
so all `AddCommGroup`/`Module` instances are definitional without `if`-splits. -/
def singleComplex (q : ℤ) (M : Type) [AddCommGroup M] [Module R M] : GradedComplex R where
  X s := PLift (s = q) → M
  add _ := inferInstance
  mod _ := inferInstance
  d _ := 0
  d_comp _ _ := rfl

/-- A 2-term complex `M --f--> N` concentrated in degrees `q` and `q + 1`. -/
def twoTermComplex (q : ℤ) {M N : Type} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) : GradedComplex R where
  X s := (PLift (s = q) → M) × (PLift (s = q + 1) → N)
  add _ := inferInstance
  mod _ := inferInstance
  d s :=
    { toFun := fun x ↦ (fun _ : PLift (s + 1 = q) ↦ (0 : M),
        fun h : PLift (s + 1 = q + 1) ↦ f (x.1 ⟨by have := h.down; omega⟩))
      map_add' := fun x y ↦ Prod.ext (funext fun _ ↦ (add_zero 0).symm) (funext fun _ ↦ map_add f _ _)
      map_smul' := fun r x ↦ Prod.ext (funext fun _ ↦ (smul_zero r).symm) (funext fun _ ↦ map_smul f r _) }
  d_comp s x := Prod.ext (funext fun _ ↦ rfl) (funext fun _ ↦ by
    change f 0 = 0; exact map_zero f)

private lemma twoTerm_cast {q : ℤ} {M N : Type} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) {s t : ℤ} (heq : s = t)
    (x : (twoTermComplex q f).X s) :
    (twoTermComplex q f).cast heq x =
      (fun h ↦ x.1 ⟨heq.trans h.down⟩, fun h ↦ x.2 ⟨heq.trans h.down⟩) := by
  subst heq; rfl

/-- If `f : M →ₗ[R] N` has a right inverse `sec : N →ₗ[R] M` (`f ∘ sec = id`), then the 2-term
complex `M --f--> N` (in degrees `q, q+1`) retracts onto `K` (in degree `q`) for any
`ι : K →ₗ[R] M`, `π : M →ₗ[R] K` with `π ∘ ι = id`, `f ∘ ι = 0`, `ι ∘ π + sec ∘ f = id`. -/
def splitSurjSDR (q : ℤ) {M N K : Type} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup K] [Module R K]
    (f : M →ₗ[R] N) (sec : N →ₗ[R] M) (ι : K →ₗ[R] M) (π : M →ₗ[R] K)
    (hf_sec : ∀ y, f (sec y) = y) (hπ_ι : ∀ k, π (ι k) = k)
    (hf_ι : ∀ k, f (ι k) = 0) (hsplit : ∀ x, ι (π x) + sec (f x) = x) :
    SDR (twoTermComplex q f) (singleComplex q K) :=
  let iM : ∀ s, (singleComplex q K).X s →ₗ[R] (twoTermComplex q f).X s := fun s ↦
    { toFun := fun u ↦ (fun h ↦ ι (u h), fun _ ↦ 0)
      map_add' := fun u v ↦ Prod.ext (funext fun h ↦ map_add ι _ _) (funext fun _ ↦ (add_zero 0).symm)
      map_smul' := fun r u ↦ Prod.ext (funext fun h ↦ map_smul ι r _) (funext fun _ ↦ (smul_zero r).symm) }
  let pM : ∀ s, (twoTermComplex q f).X s →ₗ[R] (singleComplex q K).X s := fun s ↦
    { toFun := fun x h ↦ π (x.1 h)
      map_add' := fun x y ↦ funext fun h ↦ map_add π _ _
      map_smul' := fun r x ↦ funext fun h ↦ map_smul π r _ }
  let hM : ∀ s, (twoTermComplex q f).X s →ₗ[R] (twoTermComplex q f).X (s - 1) := fun s ↦
    { toFun := fun x ↦ (fun h ↦ sec (x.2 ⟨by have := h.down; omega⟩), fun _ ↦ 0)
      map_add' := fun x y ↦ Prod.ext (funext fun h ↦ map_add sec _ _) (funext fun _ ↦ (add_zero 0).symm)
      map_smul' := fun r x ↦ Prod.ext (funext fun h ↦ map_smul sec r _) (funext fun _ ↦ (smul_zero r).symm) }
  { i := iM
    p := pM
    h := hM
    p_i := fun s u ↦ funext fun h ↦ hπ_ι (u h)
    d_i := fun s u ↦ Prod.ext (funext fun _ ↦ (map_zero ι).symm)
      (funext fun h ↦ hf_ι (u ⟨by have := h.down; omega⟩))
    p_d := fun s x ↦ funext fun _ ↦ by change π 0 = 0; exact map_zero π
    htpy := fun s x ↦ by
      rw [twoTerm_cast f, twoTerm_cast f]
      refine Prod.ext (funext fun h ↦ ?_) (funext fun h ↦ ?_)
      · change 0 + sec (f (x.1 h)) = x.1 h - ι (π (x.1 h))
        rw [zero_add]
        exact eq_sub_of_add_eq' (hsplit (x.1 h))
      · change f (sec (x.2 h)) + 0 = x.2 h - 0
        rw [add_zero, sub_zero]
        exact hf_sec (x.2 h) }

/-- Dual version: if `f : M →ₗ[R] N` has a left inverse `ret : N →ₗ[R] M` (`ret ∘ f = id`),
and `ι : K →ₗ[R] N`, `π : N →ₗ[R] K` satisfy `π ∘ ι = id`, `π ∘ f = 0`, `ι ∘ π + f ∘ ret = id`,
then the 2-term complex `M --f--> N` (in degrees `q, q+1`) retracts onto `K` (in degree `q + 1`). -/
def splitInjSDR (q : ℤ) {M N K : Type} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup K] [Module R K]
    (f : M →ₗ[R] N) (ret : N →ₗ[R] M) (ι : K →ₗ[R] N) (π : N →ₗ[R] K)
    (hret_f : ∀ x, ret (f x) = x) (hπ_ι : ∀ k, π (ι k) = k)
    (hπ_f : ∀ x, π (f x) = 0) (hsplit : ∀ y, ι (π y) + f (ret y) = y) :
    SDR (twoTermComplex q f) (singleComplex (q + 1) K) :=
  let iM : ∀ s, (singleComplex (q + 1) K).X s →ₗ[R] (twoTermComplex q f).X s := fun s ↦
    { toFun := fun u ↦ (fun _ ↦ 0, fun h ↦ ι (u h))
      map_add' := fun u v ↦ Prod.ext (funext fun _ ↦ (add_zero 0).symm) (funext fun h ↦ map_add ι _ _)
      map_smul' := fun r u ↦ Prod.ext (funext fun _ ↦ (smul_zero r).symm) (funext fun h ↦ map_smul ι r _) }
  let pM : ∀ s, (twoTermComplex q f).X s →ₗ[R] (singleComplex (q + 1) K).X s := fun s ↦
    { toFun := fun x h ↦ π (x.2 h)
      map_add' := fun x y ↦ funext fun h ↦ map_add π _ _
      map_smul' := fun r x ↦ funext fun h ↦ map_smul π r _ }
  let hM : ∀ s, (twoTermComplex q f).X s →ₗ[R] (twoTermComplex q f).X (s - 1) := fun s ↦
    { toFun := fun x ↦ (fun h ↦ ret (x.2 ⟨by have := h.down; omega⟩), fun _ ↦ 0)
      map_add' := fun x y ↦ Prod.ext (funext fun h ↦ map_add ret _ _) (funext fun _ ↦ (add_zero 0).symm)
      map_smul' := fun r x ↦ Prod.ext (funext fun h ↦ map_smul ret r _) (funext fun _ ↦ (smul_zero r).symm) }
  { i := iM
    p := pM
    h := hM
    p_i := fun s u ↦ funext fun h ↦ hπ_ι (u h)
    d_i := fun s u ↦ Prod.ext (funext fun _ ↦ rfl)
      (funext fun _ ↦ (map_zero f).trans (map_zero ι).symm)
    p_d := fun s x ↦ funext fun h ↦ hπ_f (x.1 ⟨by have := h.down; omega⟩)
    htpy := fun s x ↦ by
      rw [twoTerm_cast f, twoTerm_cast f]
      refine Prod.ext (funext fun h ↦ ?_) (funext fun h ↦ ?_)
      · change 0 + ret (f (x.1 h)) = x.1 h - 0
        rw [zero_add, sub_zero]
        exact hret_f (x.1 h)
      · change f (ret (x.2 h)) + 0 = x.2 h - ι (π (x.2 h))
        rw [add_zero]
        exact eq_sub_of_add_eq' (hsplit (x.2 h)) }

/-- A 2-term complex `M --e--> N` with `e : M ≃ₗ[R] N` contracts to `GradedComplex.zero R`. -/
def equivZeroSDR (q : ℤ) {M N : Type} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) :
    SDR (twoTermComplex q e.toLinearMap) (GradedComplex.zero R) :=
  let hM : ∀ s, (twoTermComplex q e.toLinearMap).X s →ₗ[R] (twoTermComplex q e.toLinearMap).X (s - 1) := fun s ↦
    { toFun := fun x ↦ (fun h ↦ e.symm (x.2 ⟨by have := h.down; omega⟩), fun _ ↦ 0)
      map_add' := fun x y ↦ Prod.ext (funext fun h ↦ map_add e.symm _ _) (funext fun _ ↦ (add_zero 0).symm)
      map_smul' := fun r x ↦ Prod.ext (funext fun h ↦ map_smul e.symm r _) (funext fun _ ↦ (smul_zero r).symm) }
  { i := fun _ ↦ 0
    p := fun _ ↦ 0
    h := hM
    p_i := fun _ _ ↦ rfl
    d_i := fun _ _ ↦ map_zero _
    p_d := fun _ _ ↦ rfl
    htpy := fun s x ↦ by
      rw [twoTerm_cast e.toLinearMap, twoTerm_cast e.toLinearMap]
      refine Prod.ext (funext fun h ↦ ?_) (funext fun h ↦ ?_)
      · change 0 + e.symm (e (x.1 h)) = x.1 h - 0
        rw [zero_add, sub_zero, e.symm_apply_apply]
      · change e (e.symm (x.2 h)) + 0 = x.2 h - 0
        rw [add_zero, sub_zero, e.apply_symm_apply] }

/-- A graded complex whose `s`-th term is zero for all `s` retracts onto `GradedComplex.zero R`. -/
def subsingletonZeroSDR (C : GradedComplex R) (hC : ∀ s, Subsingleton (C.X s)) :
    SDR C (GradedComplex.zero R) where
  i _ := 0
  p _ := 0
  h _ := 0
  p_i _ _ := rfl
  d_i s _ := (hC (s + 1)).elim _ _
  p_d _ _ := rfl
  htpy s _ := (hC s).elim _ _

/-! ## Section 4: Cohomology transfer along SDRs -/

/-- If `C` retracts onto `H` and `H` is acyclic, then `C` is acyclic. -/
theorem acyclic_of_sdr {C H : GradedComplex R} (S : SDR C H) (hH : H.IsAcyclic) :
    C.IsAcyclic := by
  intro s x hx
  have hp : H.d s (S.p s x) = 0 := by rw [← S.p_d, hx, map_zero]
  obtain ⟨u, hu⟩ := hH s (S.p s x) hp
  refine ⟨S.h s x + S.i (s - 1) u, ?_⟩
  rw [map_add, map_add, S.d_i, S.cast_i (by omega : (s - 1) + 1 = s), hu]
  have hht := S.htpy s x
  rw [hx, map_zero, map_zero, add_zero] at hht
  rw [hht]
  abel

/-- Cohomology transfer for a single degree `s`: if `S.p s x` is a coboundary in `H`
and `x` is a cocycle in `C`, then `x` is a coboundary in `C`. -/
theorem isCoboundary_of_sdr {C H : GradedComplex R} (S : SDR C H) {s : ℤ} {x : C.X s}
    (hx : C.d s x = 0) (hp : H.IsCoboundary (S.p s x)) : C.IsCoboundary x := by
  obtain ⟨u, hu⟩ := hp
  refine ⟨S.h s x + S.i (s - 1) u, ?_⟩
  rw [map_add, map_add, S.d_i, S.cast_i (by omega : (s - 1) + 1 = s), hu]
  have hht := S.htpy s x
  rw [hx, map_zero, map_zero, add_zero] at hht
  rw [hht]
  abel

/-- Every `H`-cocycle lifts via `S.i` to a `C`-cocycle with the same `S.p`-image. -/
theorem cocycle_lift_of_sdr {C H : GradedComplex R} (S : SDR C H) {s : ℤ} {u : H.X s}
    (hu : H.d s u = 0) : C.d s (S.i s u) = 0 ∧ S.p s (S.i s u) = u :=
  ⟨by rw [S.d_i, hu, map_zero], S.p_i s u⟩

/-- Strip a trailing `zero` factor from `H.twist (zero R) _ _`. -/
def stripZeroRight (H : GradedComplex R) (δ : ∀ s, (GradedComplex.zero R).X s →ₗ[R] H.X (s + 1))
    (hδ : ∀ s b, H.d (s + 1) (δ s b) + δ (s + 1) ((GradedComplex.zero R).d s b) = 0) :
    GradedIso (H.twist (GradedComplex.zero R) δ hδ) H where
  e s :=
    { toFun := fun x ↦ x.1
      invFun := fun a ↦ (a, PUnit.unit)
      left_inv := fun ⟨_, PUnit.unit⟩ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  comm s x := by
    have h0 : δ s x.2 = 0 := by
      have : x.2 = 0 := rfl
      rw [this, map_zero]
    change H.d s x.1 = H.d s x.1 + δ s x.2
    rw [h0, add_zero]

/-- Strip a leading `zero` factor from `(zero R).twist H _ _`. -/
def stripZeroLeft (H : GradedComplex R) (δ : ∀ s, H.X s →ₗ[R] (GradedComplex.zero R).X (s + 1))
    (hδ : ∀ s b, (GradedComplex.zero R).d (s + 1) (δ s b) + δ (s + 1) (H.d s b) = 0) :
    GradedIso ((GradedComplex.zero R).twist H δ hδ) H where
  e _ :=
    { toFun := fun x ↦ x.2
      invFun := fun b ↦ (PUnit.unit, b)
      left_inv := fun ⟨PUnit.unit, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  comm _ _ := rfl

/-- Merge `A.twist B` when `B` is contractible (`B ⇝ zero`), retracting directly onto `H_A`. -/
def mergeZeroRight {A H_A B : GradedComplex R} (SA : SDR A H_A)
    (SB : SDR B (GradedComplex.zero R))
    (δ : ∀ s, B.X s →ₗ[R] A.X (s + 1))
    (hδ : ∀ s (b : B.X s), A.d (s + 1) (δ s b) + δ (s + 1) (B.d s b) = 0) :
    SDR (A.twist B δ hδ) H_A :=
  (merge SA SB δ hδ).trans (ofIso (stripZeroRight H_A _ _))

/-- Merge `A.twist B` when `A` is contractible (`A ⇝ zero`), retracting directly onto `H_B`. -/
def mergeZeroLeft {A B H_B : GradedComplex R} (SA : SDR A (GradedComplex.zero R))
    (SB : SDR B H_B)
    (δ : ∀ s, B.X s →ₗ[R] A.X (s + 1))
    (hδ : ∀ s (b : B.X s), A.d (s + 1) (δ s b) + δ (s + 1) (B.d s b) = 0) :
    SDR (A.twist B δ hδ) H_B :=
  (merge SA SB δ hδ).trans (ofIso (stripZeroLeft H_B _ _))

/-- Result of splitting a graded complex `C` into a subcomplex `A` (on `AX`) and quotient `B`
(on `BX`) with twist `δ : BX s → AX (s + 1)`. -/
structure SplitTwist (C : GradedComplex R)
    (AX BX : ℤ → Type) [∀ s, AddCommGroup (AX s)] [∀ s, Module R (AX s)]
    [∀ s, AddCommGroup (BX s)] [∀ s, Module R (BX s)] where
  dA : ∀ s, AX s →ₗ[R] AX (s + 1)
  dB : ∀ s, BX s →ₗ[R] BX (s + 1)
  hdA : ∀ s a, dA (s + 1) (dA s a) = 0
  hdB : ∀ s b, dB (s + 1) (dB s b) = 0
  δ : ∀ s, BX s →ₗ[R] AX (s + 1)
  hδ : ∀ s b, dA (s + 1) (δ s b) + δ (s + 1) (dB s b) = 0
  iso : GradedIso C (GradedComplex.twist ⟨AX, dA, hdA⟩ ⟨BX, dB, hdB⟩ δ hδ)

/-- Automatic subcomplex/quotient splitting of a graded complex `C` given a degreewise linear
equivalence `e : C.X s ≃ₗ[R] AX s × BX s` such that `A` is closed under `d`.
Automatically derives `d_A² = 0`, `d_B² = 0`, `d_A δ + δ d_B = 0`, and `GradedIso C (A.twist B δ)`. -/
def splitTwist (C : GradedComplex R)
    (AX BX : ℤ → Type) [∀ s, AddCommGroup (AX s)] [∀ s, Module R (AX s)]
    [∀ s, AddCommGroup (BX s)] [∀ s, Module R (BX s)]
    (e : ∀ s, C.X s ≃ₗ[R] AX s × BX s)
    (hclosed : ∀ s (a : AX s), (e (s + 1) (C.d s ((e s).symm (a, 0)))).2 = 0) :
    SplitTwist C AX BX := by
  let inl : ∀ s, AX s →ₗ[R] C.X s := fun s ↦ (e s).symm.toLinearMap.comp (LinearMap.inl R (AX s) (BX s))
  let inr : ∀ s, BX s →ₗ[R] C.X s := fun s ↦ (e s).symm.toLinearMap.comp (LinearMap.inr R (AX s) (BX s))
  let fst : ∀ s, C.X s →ₗ[R] AX s := fun s ↦ (LinearMap.fst R (AX s) (BX s)).comp (e s).toLinearMap
  let snd : ∀ s, C.X s →ₗ[R] BX s := fun s ↦ (LinearMap.snd R (AX s) (BX s)).comp (e s).toLinearMap
  let dA : ∀ s, AX s →ₗ[R] AX (s + 1) := fun s ↦ (fst (s + 1)).comp ((C.d s).comp (inl s))
  let dB : ∀ s, BX s →ₗ[R] BX (s + 1) := fun s ↦ (snd (s + 1)).comp ((C.d s).comp (inr s))
  let δ : ∀ s, BX s →ₗ[R] AX (s + 1) := fun s ↦ (fst (s + 1)).comp ((C.d s).comp (inr s))
  have hd_inl : ∀ s (a : AX s), C.d s (inl s a) = inl (s + 1) (dA s a) := fun s a ↦ by
    apply (e (s + 1)).injective
    refine Prod.ext ?_ ?_
    · change (e (s + 1) (C.d s ((e s).symm (a, 0)))).1 = ((e (s + 1)) ((e (s + 1)).symm (dA s a, 0))).1
      rw [(e (s + 1)).apply_symm_apply]; rfl
    · change (e (s + 1) (C.d s ((e s).symm (a, 0)))).2 = ((e (s + 1)) ((e (s + 1)).symm (dA s a, 0))).2
      rw [(e (s + 1)).apply_symm_apply]; exact hclosed s a
  have hd_inr : ∀ s (b : BX s), C.d s (inr s b) = inl (s + 1) (δ s b) + inr (s + 1) (dB s b) := fun s b ↦ by
    apply (e (s + 1)).injective
    rw [map_add]
    refine Prod.ext ?_ ?_
    · change (e (s + 1) (C.d s ((e s).symm (0, b)))).1 =
        ((e (s + 1)) ((e (s + 1)).symm (δ s b, 0))).1 + ((e (s + 1)) ((e (s + 1)).symm (0, dB s b))).1
      rw [(e (s + 1)).apply_symm_apply, (e (s + 1)).apply_symm_apply, add_zero]; rfl
    · change (e (s + 1) (C.d s ((e s).symm (0, b)))).2 =
        ((e (s + 1)) ((e (s + 1)).symm (δ s b, 0))).2 + ((e (s + 1)) ((e (s + 1)).symm (0, dB s b))).2
      rw [(e (s + 1)).apply_symm_apply, (e (s + 1)).apply_symm_apply, zero_add]; rfl
  have hdA2 : ∀ s (a : AX s), dA (s + 1) (dA s a) = 0 := fun s a ↦ by
    have h0 := congrArg (fst (s + 1 + 1)) (C.d_comp s (inl s a))
    rw [hd_inl, map_zero] at h0
    exact h0
  have hdd_inr : ∀ s (b : BX s),
      e (s + 1 + 1) (C.d (s + 1) (C.d s (inr s b))) =
        (dA (s + 1) (δ s b) + δ (s + 1) (dB s b), dB (s + 1) (dB s b)) := fun s b ↦ by
    rw [hd_inr, map_add, hd_inl, hd_inr, map_add, map_add]
    refine Prod.ext ?_ ?_
    · change ((e (s + 1 + 1)) ((e (s + 1 + 1)).symm (dA (s + 1) (δ s b), 0))).1 +
        (((e (s + 1 + 1)) ((e (s + 1 + 1)).symm (δ (s + 1) (dB s b), 0))).1 +
          ((e (s + 1 + 1)) ((e (s + 1 + 1)).symm (0, dB (s + 1) (dB s b)))).1) = _
      rw [(e (s + 1 + 1)).apply_symm_apply, (e (s + 1 + 1)).apply_symm_apply,
        (e (s + 1 + 1)).apply_symm_apply, add_zero]
    · change ((e (s + 1 + 1)) ((e (s + 1 + 1)).symm (dA (s + 1) (δ s b), 0))).2 +
        (((e (s + 1 + 1)) ((e (s + 1 + 1)).symm (δ (s + 1) (dB s b), 0))).2 +
          ((e (s + 1 + 1)) ((e (s + 1 + 1)).symm (0, dB (s + 1) (dB s b)))).2) = _
      rw [(e (s + 1 + 1)).apply_symm_apply, (e (s + 1 + 1)).apply_symm_apply,
        (e (s + 1 + 1)).apply_symm_apply, zero_add, zero_add]
  have hdB2 : ∀ s (b : BX s), dB (s + 1) (dB s b) = 0 := fun s b ↦ by
    have h := hdd_inr s b
    rw [C.d_comp, map_zero] at h
    exact (congrArg Prod.snd h).symm
  have hδ : ∀ s (b : BX s), dA (s + 1) (δ s b) + δ (s + 1) (dB s b) = 0 := fun s b ↦ by
    have h := hdd_inr s b
    rw [C.d_comp, map_zero] at h
    exact (congrArg Prod.fst h).symm
  refine ⟨dA, dB, hdA2, hdB2, δ, hδ, ⟨e, fun s x ↦ ?_⟩⟩
  have hx : x = inl s (e s x).1 + inr s (e s x).2 := by
    apply (e s).injective
    rw [map_add]
    refine Prod.ext ?_ ?_
    · change (e s x).1 = ((e s) ((e s).symm ((e s x).1, 0))).1 + ((e s) ((e s).symm (0, (e s x).2))).1
      rw [(e s).apply_symm_apply, (e s).apply_symm_apply, add_zero]
    · change (e s x).2 = ((e s) ((e s).symm ((e s x).1, 0))).2 + ((e s) ((e s).symm (0, (e s x).2))).2
      rw [(e s).apply_symm_apply, (e s).apply_symm_apply, zero_add]
  change (dA s (e s x).1 + δ s (e s x).2, dB s (e s x).2) = e (s + 1) (C.d s x)
  conv_rhs => rw [hx]
  rw [map_add (C.d s), hd_inl, hd_inr, map_add (e (s + 1)), map_add (e (s + 1))]
  refine Prod.ext ?_ ?_
  · change dA s (e s x).1 + δ s (e s x).2 =
      ((e (s + 1)) ((e (s + 1)).symm (dA s (e s x).1, 0))).1 +
      (((e (s + 1)) ((e (s + 1)).symm (δ s (e s x).2, 0))).1 +
        ((e (s + 1)) ((e (s + 1)).symm (0, dB s (e s x).2))).1)
    rw [(e (s + 1)).apply_symm_apply, (e (s + 1)).apply_symm_apply, (e (s + 1)).apply_symm_apply, add_zero]
  · change dB s (e s x).2 =
      ((e (s + 1)) ((e (s + 1)).symm (dA s (e s x).1, 0))).2 +
      (((e (s + 1)) ((e (s + 1)).symm (δ s (e s x).2, 0))).2 +
        ((e (s + 1)) ((e (s + 1)).symm (0, dB s (e s x).2))).2)
    rw [(e (s + 1)).apply_symm_apply, (e (s + 1)).apply_symm_apply, (e (s + 1)).apply_symm_apply,
      zero_add, zero_add]

end SDR

end IntegralARC.ProjectiveLine
