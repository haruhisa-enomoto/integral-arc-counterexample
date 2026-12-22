/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Lift.PathLift
public import IntegralARC.Kernel.ShuffleDGA
public import IntegralARC.Kernel.FreeTwistedExt

/-! # Two-quiver quotient-free shuffle DG algebra `(D₁ ⊗ D₂₀) *_{D₁₀ ⊗ D₂₀} (D₁₀ ⊗ D₂)`

Generalizes `IntegralARC.Kernel.ShuffleDGA` from `(D, D)` to a pair of quiver DG presentations
`D₁ : QuiverDGData R (n := n₁)` with pin predicate `isPin₁` and `D₂ : QuiverDGData R (n := n₂)`
with pin predicate `isPin₂`, reusing `eraseNth`, `pinCount`, `HasPinCount`, `IsPinFree`,
`keepBoundary`, `dKeep`, `dDrop`, `FirstPinSplit`, and `splitFirstPin` directly from `ShuffleDGA`.

## Main definitions and results

* `ShuffleIdx2`, `shuffleDGA2`: basis index and two-quiver shuffle `DifferentialGradedAlgebra.{0, 0} R`.
* `shuffleInclL2`, `shuffleInclR2`, `shuffleInclL2_comm_R2`: canonical inclusions and graded
  commutativity when either factor is pin-free.
* `shuffleLiftPair2`, `shuffleLiftPair2_comp_inclL2`, `shuffleLiftPair2_comp_inclR2`,
  `shuffleHom2_ext`: universal property and uniqueness.
* `shuffleSwap2`, `shuffleSwap2_single`, `shuffleSwap2_comp_swap2`: involutive swap isomorphism.
* `shuffleDGA2ToDiag`, `shuffleDiagToDGA2`: mutually inverse diagonal comparison with `shuffleDGA`.
* `shuffleGradedVertexBasis2`: `GradedVertexBasis` of `shuffleDGA2` over `n₁ * n₂` vertices.
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift
open scoped BigOperators DirectSum

set_option backward.isDefEq.respectTransparency false

/-! ## Section 1: Private sign and pin-count helpers -/

section Aux2

private lemma sgn_sq (a : ℤ) : (a.negOnePow : ℤ) * (a.negOnePow : ℤ) = 1 := by
  rw [← Units.val_mul, Int.units_mul_self, Units.val_one]

private lemma sgn_add (a b : ℤ) :
    ((a + b).negOnePow : ℤ) = (a.negOnePow : ℤ) * (b.negOnePow : ℤ) := by
  rw [Int.negOnePow_add, Units.val_mul]

private lemma sgn_add_one (a : ℤ) : ((a + 1).negOnePow : ℤ) = -(a.negOnePow : ℤ) := by
  rw [sgn_add, Int.negOnePow_one, Units.val_neg, Units.val_one, mul_neg_one]

private lemma sgn_eq_of_even_sub {a b : ℤ} (h : Even (a - b)) :
    (a.negOnePow : ℤ) = (b.negOnePow : ℤ) := by
  rcases h with ⟨k, hk⟩
  rw [show a = b + (k + k) by omega, Int.negOnePow_add, Int.negOnePow_even _ ⟨k, rfl⟩, mul_one]

private lemma sgn_smul_add_cancel {M : Type*} [AddCommGroup M] (a : ℤ) (x : M) :
    ((a + 1).negOnePow : ℤ) • x + (a.negOnePow : ℤ) • x = 0 := by
  rw [sgn_add_one, neg_smul, neg_add_cancel]

private lemma sgn_smul_add_cancel' {M : Type*} [AddCommGroup M] (a : ℤ) (x : M) :
    (a.negOnePow : ℤ) • x + ((a + 1).negOnePow : ℤ) • x = 0 := by
  rw [add_comm]; exact sgn_smul_add_cancel a x

private lemma sgn_smul_smul {M : Type*} [AddCommGroup M] (a : ℤ) (x : M) :
    (a.negOnePow : ℤ) • ((a.negOnePow : ℤ) • x) = x := by
  rw [smul_smul, sgn_sq, one_zsmul]

private lemma sum_range_pair_zero {M : Type*} [AddCommGroup M] :
    ∀ (m : ℕ) (f : ℕ → ℕ → M),
      (∀ a b, a ≤ b → b < m - 1 → f a b + f (b + 1) a = 0) →
      ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range (m - 1), f a b = 0
  | 0, _, _ => by simp
  | 1, _, _ => by simp
  | m + 2, f, hf => by
    rw [Finset.sum_range_succ' (f := fun a ↦ ∑ b ∈ Finset.range (m + 2 - 1), f a b) (m + 1)]
    have h1 : ∑ b ∈ Finset.range (m + 2 - 1), f 0 b =
        ∑ b ∈ Finset.range (m + 1), f 0 b := rfl
    have h2 : ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 2 - 1), f (a + 1) b =
        ∑ a ∈ Finset.range (m + 1),
          ((∑ b ∈ Finset.range m, f (a + 1) (b + 1)) + f (a + 1) 0) :=
      Finset.sum_congr rfl fun a _ ↦ Finset.sum_range_succ' (f := fun b ↦ f (a + 1) b) m
    rw [h1, h2, Finset.sum_add_distrib]
    have hih : ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1 - 1), f (a + 1) (b + 1) = 0 :=
      sum_range_pair_zero (m + 1) (fun a b ↦ f (a + 1) (b + 1)) fun a b hab hb ↦
        hf (a + 1) (b + 1) (by omega) (by omega)
    have hpair : ∑ a ∈ Finset.range (m + 1), f (a + 1) 0 + ∑ b ∈ Finset.range (m + 1), f 0 b = 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun b hb ↦ by
        rw [add_comm]
        exact hf 0 b (Nat.zero_le _) (by simpa using hb)
    simp only [Nat.add_sub_cancel] at hih
    rw [hih, zero_add, hpair]

private lemma ofPath_cons_eq {R : Type} [CommRing R] {n : ℕ} [Q : Quiver.{0} (Fin n)]
    {i j k : Fin n} (p : Quiver.Path i j) (e : Q.Hom j k) :
    (ofPath ⟨i, k, p.cons e⟩ : pathAlgebra R (Fin n)) = ofArrow e * ofPath ⟨i, j, p⟩ := by
  rw [ofArrow_eq_ofPath, ofPath_mul_ofPath_of_comp]; rfl

private lemma hasPinCount_induction {R : Type} [CommRing R] {n : ℕ} [Q : Quiver.{0} (Fin n)]
    {isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool} {m : ℕ}
    (P : pathAlgebra R (Fin n) → Prop) (h0 : P 0)
    (hadd : ∀ x y, P x → P y → P (x + y)) (hsmul : ∀ (r : R) x, P x → P (r • x))
    (hpath : ∀ p : TauCeti.Quiver.TotalPath (Fin n), pinCount isPin p.2.2 = m → P (ofPath p))
    {x : pathAlgebra R (Fin n)} (hx : HasPinCount isPin m x) : P x := by
  rw [pathAlgebra_eq_sum x]
  exact Finset.sum_induction _ _ hadd h0 fun p hp ↦ hsmul _ _ (hpath p (hx p hp))

private lemma hasPinCount_gradeBy_induction {R : Type} [CommRing R] {n : ℕ} [Q : Quiver.{0} (Fin n)]
    {isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool} {m : ℕ}
    {wt : ∀ {i j : Fin n}, Q.Hom i j → ℤ} {d : ℤ}
    (P : pathAlgebra R (Fin n) → Prop) (h0 : P 0)
    (hadd : ∀ x y, P x → P y → P (x + y)) (hsmul : ∀ (r : R) x, P x → P (r • x))
    (hpath : ∀ p : TauCeti.Quiver.TotalPath (Fin n),
      pinCount isPin p.2.2 = m → p.2.2.addWeight wt = d → P (ofPath p))
    {x : pathAlgebra R (Fin n)} (hx : HasPinCount isPin m x) (hd : x ∈ gradeBy R wt d) : P x := by
  rw [mem_gradeBy_iff] at hd
  rw [pathAlgebra_eq_sum x]
  exact Finset.sum_induction _ _ hadd h0 fun p hp ↦ hsmul _ _ (hpath p (hx p hp) (hd p hp))

private lemma hasPinCount_left_idem_induction {R : Type} [CommRing R] {n : ℕ}
    [Q : Quiver.{0} (Fin n)] {isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool} {m : ℕ}
    {j₀ : Fin n} (P : pathAlgebra R (Fin n) → Prop) (h0 : P 0)
    (hadd : ∀ x y, P x → P y → P (x + y)) (hsmul : ∀ (r : R) x, P x → P (r • x))
    (hpath : ∀ (i : Fin n) (p : Quiver.Path i j₀), pinCount isPin p = m → P (ofPath ⟨i, j₀, p⟩))
    {x : pathAlgebra R (Fin n)} (hx : HasPinCount isPin m x)
    (hid : vertexIdempotent R j₀ * x = x) : P x := by
  rw [← hid, pathAlgebra_eq_sum x, Finset.mul_sum]
  refine Finset.sum_induction _ _ hadd h0 fun p hp ↦ ?_
  rw [mul_smul_comm]
  refine hsmul _ _ ?_
  rcases p with ⟨i, j, p⟩
  by_cases h : j₀ = j
  · subst h
    rw [vertexIdempotent_mul_ofPath]
    exact hpath i p (hx _ hp)
  · rw [vertexIdempotent_mul_ofPath_of_ne ⟨i, j, p⟩ h]
    exact h0

private lemma firstPinSplit_unique {R : Type} [CommRing R] {n : ℕ} [Q : Quiver.{0} (Fin n)]
    {isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool}
    {i j₁ j₂ k₁ k₂ l : Fin n}
    (pref₁ : Quiver.Path k₁ l) (a₁ : Q.Hom j₁ k₁) (rest₁ : Quiver.Path i j₁)
    (pref₂ : Quiver.Path k₂ l) (a₂ : Q.Hom j₂ k₂) (rest₂ : Quiver.Path i j₂)
    (hpref₁ : pinCount isPin pref₁ = 0) (ha₁ : isPin a₁ = true)
    (hpref₂ : pinCount isPin pref₂ = 0) (ha₂ : isPin a₂ = true)
    (heq : (rest₁.cons a₁).comp pref₁ = (rest₂.cons a₂).comp pref₂) :
    (ofPath ⟨k₁, l, pref₁⟩ * ofArrow a₁ : pathAlgebra R (Fin n)) =
      ofPath ⟨k₂, l, pref₂⟩ * ofArrow a₂ ∧
    (⟨i, j₁, rest₁⟩ : TauCeti.Quiver.TotalPath (Fin n)) = ⟨i, j₂, rest₂⟩ := by
  cases pref₁ with
  | nil =>
    cases pref₂ with
    | nil =>
      simp only [Quiver.Path.comp_nil] at heq
      cases heq
      exact ⟨rfl, rfl⟩
    | cons pref₂ b₂ =>
      rw [Quiver.Path.comp_nil, Quiver.Path.comp_cons] at heq
      cases heq
      simp [ha₁] at hpref₂
  | cons pref₁ b₁ =>
    cases pref₂ with
    | nil =>
      rw [Quiver.Path.comp_nil, Quiver.Path.comp_cons] at heq
      cases heq
      simp [ha₂] at hpref₁
    | cons pref₂ b₂ =>
      rw [Quiver.Path.comp_cons, Quiver.Path.comp_cons] at heq
      have hcons_inj : ∀ {u v₁ v₂ w : Fin n} {p₁ : Quiver.Path u v₁} {e₁ : Q.Hom v₁ w}
          {p₂ : Quiver.Path u v₂} {e₂ : Q.Hom v₂ w},
          p₁.cons e₁ = p₂.cons e₂ → ∃ hv : v₁ = v₂, HEq p₁ p₂ ∧ HEq e₁ e₂ := by
        rintro _ _ _ _ _ _ _ _ h; cases h; exact ⟨rfl, HEq.rfl, HEq.rfl⟩
      obtain ⟨hk, hp', hb'⟩ := hcons_inj heq
      cases hk
      cases eq_of_heq hb'
      have hp'' := eq_of_heq hp'
      have hb : isPin b₁ = false := by cases h : isPin b₁ <;> simp [h] at hpref₁ ⊢
      simp only [pinCount_cons, hb, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hpref₁ hpref₂
      obtain ⟨h1, h2⟩ := firstPinSplit_unique (R := R) pref₁ a₁ rest₁ pref₂ a₂ rest₂
        hpref₁ ha₁ hpref₂ ha₂ hp''
      refine ⟨?_, h2⟩
      rw [ofPath_cons_eq, ofPath_cons_eq, mul_assoc, mul_assoc, h1]

end Aux2

/-! ## Section 4: The shuffle DG algebra `shuffleDGA2` -/

section ShuffleDGA2

variable {R : Type} [CommRing R] {n₁ n₂ : ℕ} [Q₁ : Quiver.{0} (Fin n₁)] [Q₂ : Quiver.{0} (Fin n₂)]

/-- Basis index of the shuffle DG algebra: a word `w : List Bool` and two paths `(p, q)` whose pin
counts match `w.count false` and `w.count true`. -/
def ShuffleIdx2 (isPin₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → Bool) (isPin₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → Bool) : Type :=
  { t : List Bool × TauCeti.Quiver.TotalPath (Fin n₁) × TauCeti.Quiver.TotalPath (Fin n₂) //
    pinCount isPin₁ t.2.1.2.2 = t.1.count false ∧ pinCount isPin₂ t.2.2.2.2 = t.1.count true }

/-- Trivial (vertex-idempotent) shuffle basis index `([], nil i, nil j)`. -/
def shuffleNil2 (isPin₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → Bool) (isPin₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → Bool) (i : Fin n₁) (j : Fin n₂) : ShuffleIdx2 isPin₁ isPin₂ :=
  ⟨([], ⟨i, i, .nil⟩, ⟨j, j, .nil⟩), rfl, rfl⟩

/-- Cohomological degree of a shuffle basis index. -/
def shuffleDeg2 (D₁ : QuiverDGData R (n := n₁)) (D₂ : QuiverDGData R (n := n₂)) (isPin₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → Bool) (isPin₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → Bool)
    (s : ShuffleIdx2 isPin₁ isPin₂) : ℤ :=
  s.1.2.1.2.2.addWeight D₁.degree + s.1.2.2.2.2.addWeight D₂.degree

/-- Basis element `single s 1` in `ShuffleIdx2 isPin₁ isPin₂ →₀ R`, embedded bilinearly from pairs of
path-algebra elements at a fixed shuffle word `w`. -/
def embedShuffle2 (isPin₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → Bool) (isPin₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → Bool) (w : List Bool) :
    pathAlgebra R (Fin n₁) →ₗ[R] pathAlgebra R (Fin n₂) →ₗ[R] (ShuffleIdx2 isPin₁ isPin₂ →₀ R) :=
  liftLinear R fun p ↦
    liftLinear R fun q ↦
      if h : pinCount isPin₁ p.2.2 = w.count false ∧ pinCount isPin₂ q.2.2 = w.count true then
        Finsupp.single ⟨(w, p, q), h⟩ 1
      else 0

lemma embedShuffle2_ofPath {isPin₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → Bool} {isPin₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → Bool} (w : List Bool)
    (p : TauCeti.Quiver.TotalPath (Fin n₁)) (q : TauCeti.Quiver.TotalPath (Fin n₂))
    (h : pinCount isPin₁ p.2.2 = w.count false ∧ pinCount isPin₂ q.2.2 = w.count true) :
    embedShuffle2 (R := R) isPin₁ isPin₂ w (ofPath p) (ofPath q) = Finsupp.single ⟨(w, p, q), h⟩ 1 := by
  simp [embedShuffle2, liftLinear_ofPath, h]

lemma embedShuffle2_single {isPin₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → Bool} {isPin₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → Bool} (s : ShuffleIdx2 isPin₁ isPin₂) :
    embedShuffle2 (R := R) isPin₁ isPin₂ s.1.1 (ofPath s.1.2.1) (ofPath s.1.2.2) = Finsupp.single s 1 := by
  rcases s with ⟨⟨w, p, q⟩, h⟩
  exact embedShuffle2_ofPath w p q h

lemma embedShuffle2_ofPath_of_not {isPin₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → Bool} {isPin₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → Bool} (w : List Bool)
    (p : TauCeti.Quiver.TotalPath (Fin n₁)) (q : TauCeti.Quiver.TotalPath (Fin n₂))
    (h : ¬ (pinCount isPin₁ p.2.2 = w.count false ∧ pinCount isPin₂ q.2.2 = w.count true)) :
    embedShuffle2 (R := R) isPin₁ isPin₂ w (ofPath p) (ofPath q) = 0 := by
  simp [embedShuffle2, liftLinear_ofPath, h]

variable (R) in
/-- Multiplicative identity `∑ i j, single ([], nil i, nil j) 1`. -/
def shuffleOne2 (isPin₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → Bool) (isPin₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → Bool) : ShuffleIdx2 isPin₁ isPin₂ →₀ R :=
  ∑ i : Fin n₁, ∑ j : Fin n₂, Finsupp.single (shuffleNil2 isPin₁ isPin₂ i j) 1

lemma shuffleOne2_eq_embed (isPin₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → Bool) (isPin₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → Bool) :
    shuffleOne2 R isPin₁ isPin₂ = embedShuffle2 isPin₁ isPin₂ [] 1 1 := by
  simp only [shuffleOne2, one_def, map_sum, LinearMap.sum_apply, vertexIdempotent_eq_ofPath]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [embedShuffle2_ofPath [] _ _ ⟨rfl, rfl⟩]; rfl

/-- Product of two shuffle basis elements. -/
def shuffleMulIdx2 (D₁ : QuiverDGData R (n := n₁)) (D₂ : QuiverDGData R (n := n₂)) (isPin₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → Bool) (isPin₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → Bool)
    (s₁ s₂ : ShuffleIdx2 isPin₁ isPin₂) : ShuffleIdx2 isPin₁ isPin₂ →₀ R :=
  ((s₁.1.2.2.2.2.addWeight D₂.degree * s₂.1.2.1.2.2.addWeight D₁.degree).negOnePow : ℤ) •
    embedShuffle2 isPin₁ isPin₂ (s₁.1.1 ++ s₂.1.1)
      (ofPath s₁.1.2.1 * ofPath s₂.1.2.1) (ofPath s₁.1.2.2 * ofPath s₂.1.2.2)

/-- Bilinear multiplication on `ShuffleIdx2 isPin₁ isPin₂ →₀ R`. -/
def shuffleMulBil2 (D₁ : QuiverDGData R (n := n₁)) (D₂ : QuiverDGData R (n := n₂)) (isPin₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → Bool) (isPin₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → Bool) :
    (ShuffleIdx2 isPin₁ isPin₂ →₀ R) →ₗ[R] (ShuffleIdx2 isPin₁ isPin₂ →₀ R) →ₗ[R] (ShuffleIdx2 isPin₁ isPin₂ →₀ R) :=
  (Finsupp.basisSingleOne : Module.Basis (ShuffleIdx2 isPin₁ isPin₂) R _).constr R fun s₁ ↦
    (Finsupp.basisSingleOne : Module.Basis (ShuffleIdx2 isPin₁ isPin₂) R _).constr R fun s₂ ↦
      shuffleMulIdx2 D₁ D₂ isPin₁ isPin₂ s₁ s₂

lemma shuffleMulBil2_single (D₁ : QuiverDGData R (n := n₁)) (D₂ : QuiverDGData R (n := n₂))
    (isPin₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → Bool) (isPin₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → Bool) (s₁ s₂ : ShuffleIdx2 isPin₁ isPin₂) :
    shuffleMulBil2 D₁ D₂ isPin₁ isPin₂ (Finsupp.single s₁ 1) (Finsupp.single s₂ 1) =
      shuffleMulIdx2 D₁ D₂ isPin₁ isPin₂ s₁ s₂ := by
  dsimp only [shuffleMulBil2]
  rw [show Finsupp.single s₁ (1 : R) = Finsupp.basisSingleOne s₁ from rfl,
      show Finsupp.single s₂ (1 : R) = Finsupp.basisSingleOne s₂ from rfl,
      Module.Basis.constr_basis, Module.Basis.constr_basis]

lemma shuffleMulBil2_single_r (D₁ : QuiverDGData R (n := n₁)) (D₂ : QuiverDGData R (n := n₂))
    (isPin₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → Bool) (isPin₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → Bool)
    (s₁ s₂ : ShuffleIdx2 isPin₁ isPin₂) (r₁ r₂ : R) :
    shuffleMulBil2 D₁ D₂ isPin₁ isPin₂ (Finsupp.single s₁ r₁) (Finsupp.single s₂ r₂) =
      (r₁ * r₂) • shuffleMulIdx2 D₁ D₂ isPin₁ isPin₂ s₁ s₂ := by
  rw [show Finsupp.single s₁ r₁ = r₁ • Finsupp.single s₁ 1 by simp,
      show Finsupp.single s₂ r₂ = r₂ • Finsupp.single s₂ 1 by simp,
      map_smul, map_smul, LinearMap.smul_apply, shuffleMulBil2_single D₁ D₂ isPin₁ isPin₂, smul_smul, mul_comm]

lemma shuffleMulBil2_embed (D₁ : QuiverDGData R (n := n₁)) (D₂ : QuiverDGData R (n := n₂))
    (isPin₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → Bool) (isPin₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → Bool)
    {w₁ w₂ : List Bool} {x₁ x₂ : pathAlgebra R (Fin n₁)} {y₁ y₂ : pathAlgebra R (Fin n₂)} {dq₁ dp₂ : ℤ}
    (hx₁ : HasPinCount isPin₁ (w₁.count false) x₁)
    (hy₁ : HasPinCount isPin₂ (w₁.count true) y₁)
    (hx₂ : HasPinCount isPin₁ (w₂.count false) x₂)
    (hy₂ : HasPinCount isPin₂ (w₂.count true) y₂)
    (hdy₁ : y₁ ∈ gradeBy R D₂.degree dq₁)
    (hdp₂ : x₂ ∈ gradeBy R D₁.degree dp₂) :
    shuffleMulBil2 D₁ D₂ isPin₁ isPin₂ (embedShuffle2 isPin₁ isPin₂ w₁ x₁ y₁) (embedShuffle2 isPin₁ isPin₂ w₂ x₂ y₂) =
      ((dq₁ * dp₂).negOnePow : ℤ) • embedShuffle2 isPin₁ isPin₂ (w₁ ++ w₂) (x₁ * x₂) (y₁ * y₂) := by
  refine hasPinCount_induction (fun u ↦
      shuffleMulBil2 D₁ D₂ isPin₁ isPin₂ (embedShuffle2 isPin₁ isPin₂ w₁ u y₁) (embedShuffle2 isPin₁ isPin₂ w₂ x₂ y₂) =
        ((dq₁ * dp₂).negOnePow : ℤ) • embedShuffle2 isPin₁ isPin₂ (w₁ ++ w₂) (u * x₂) (y₁ * y₂)) (by simp)
    (fun a b ha hb ↦ by simp only [map_add, LinearMap.add_apply, add_mul, smul_add, ha, hb])
    (fun r a ha ↦ by
      simp only [map_smul, LinearMap.smul_apply, smul_mul_assoc, smul_comm _ r, ha]) ?_ hx₁
  intro p₁ hp₁
  refine hasPinCount_gradeBy_induction (fun u ↦
      shuffleMulBil2 D₁ D₂ isPin₁ isPin₂ (embedShuffle2 isPin₁ isPin₂ w₁ (ofPath p₁) u) (embedShuffle2 isPin₁ isPin₂ w₂ x₂ y₂) =
        ((dq₁ * dp₂).negOnePow : ℤ) • embedShuffle2 isPin₁ isPin₂ (w₁ ++ w₂) (ofPath p₁ * x₂) (u * y₂))
    (by simp)
    (fun a b ha hb ↦ by simp only [map_add, LinearMap.add_apply, add_mul, smul_add, ha, hb])
    (fun r a ha ↦ by
      simp only [map_smul, LinearMap.smul_apply, smul_mul_assoc, smul_comm _ r, ha]) ?_ hy₁ hdy₁
  intro q₁ hq₁ hdq₁
  refine hasPinCount_gradeBy_induction (fun u ↦
      shuffleMulBil2 D₁ D₂ isPin₁ isPin₂ (embedShuffle2 isPin₁ isPin₂ w₁ (ofPath p₁) (ofPath q₁))
        (embedShuffle2 isPin₁ isPin₂ w₂ u y₂) =
        ((dq₁ * dp₂).negOnePow : ℤ) •
          embedShuffle2 isPin₁ isPin₂ (w₁ ++ w₂) (ofPath p₁ * u) (ofPath q₁ * y₂)) (by simp)
    (fun a b ha hb ↦ by simp only [map_add, LinearMap.add_apply, mul_add, smul_add, ha, hb])
    (fun r a ha ↦ by
      simp only [map_smul, LinearMap.smul_apply, mul_smul_comm, smul_comm _ r, ha]) ?_ hx₂ hdp₂
  intro p₂ hp₂ hdp₂'
  refine hasPinCount_induction (fun u ↦
      shuffleMulBil2 D₁ D₂ isPin₁ isPin₂ (embedShuffle2 isPin₁ isPin₂ w₁ (ofPath p₁) (ofPath q₁))
        (embedShuffle2 isPin₁ isPin₂ w₂ (ofPath p₂) u) =
        ((dq₁ * dp₂).negOnePow : ℤ) •
          embedShuffle2 isPin₁ isPin₂ (w₁ ++ w₂) (ofPath p₁ * ofPath p₂) (ofPath q₁ * u)) (by simp)
    (fun a b ha hb ↦ by simp only [map_add, LinearMap.add_apply, mul_add, smul_add, ha, hb])
    (fun r a ha ↦ by
      simp only [map_smul, LinearMap.smul_apply, mul_smul_comm, smul_comm _ r, ha]) ?_ hy₂
  intro q₂ hq₂
  rw [embedShuffle2_ofPath w₁ p₁ q₁ ⟨hp₁, hq₁⟩, embedShuffle2_ofPath w₂ p₂ q₂ ⟨hp₂, hq₂⟩,
    shuffleMulBil2_single D₁ D₂ isPin₁ isPin₂, shuffleMulIdx2, hdq₁, hdp₂']

lemma shuffleMulBil2_embed_single (D₁ : QuiverDGData R (n := n₁)) (D₂ : QuiverDGData R (n := n₂))
    (isPin₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → Bool) (isPin₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → Bool)
    (w₁ w₂ : List Bool) (p₁ p₂ : TauCeti.Quiver.TotalPath (Fin n₁)) (q₁ q₂ : TauCeti.Quiver.TotalPath (Fin n₂))
    (h₁ : pinCount isPin₁ p₁.2.2 = w₁.count false ∧ pinCount isPin₂ q₁.2.2 = w₁.count true)
    (h₂ : pinCount isPin₁ p₂.2.2 = w₂.count false ∧ pinCount isPin₂ q₂.2.2 = w₂.count true) :
    shuffleMulBil2 D₁ D₂ isPin₁ isPin₂
        (Finsupp.single ⟨(w₁, p₁, q₁), h₁⟩ 1) (Finsupp.single ⟨(w₂, p₂, q₂), h₂⟩ 1) =
      ((q₁.2.2.addWeight D₂.degree * p₂.2.2.addWeight D₁.degree).negOnePow : ℤ) •
        embedShuffle2 isPin₁ isPin₂ (w₁ ++ w₂) (ofPath p₁ * ofPath p₂) (ofPath q₁ * ofPath q₂) :=
  shuffleMulBil2_single D₁ D₂ isPin₁ isPin₂ _ _

lemma shuffleMulBil2_embed_uncond (D₁ : QuiverDGData R (n := n₁)) (D₂ : QuiverDGData R (n := n₂))
    (isPin₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → Bool) (isPin₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → Bool)
    (w₁ w₂ : List Bool) {p₁ p₂ : TauCeti.Quiver.TotalPath (Fin n₁)} {q₁ q₂ : TauCeti.Quiver.TotalPath (Fin n₂)} :
    pinCount isPin₁ p₁.2.2 = w₁.count false → pinCount isPin₂ q₁.2.2 = w₁.count true →
    pinCount isPin₁ p₂.2.2 = w₂.count false → pinCount isPin₂ q₂.2.2 = w₂.count true →
    shuffleMulBil2 D₁ D₂ isPin₁ isPin₂
        (embedShuffle2 isPin₁ isPin₂ w₁ (ofPath p₁) (ofPath q₁))
        (embedShuffle2 isPin₁ isPin₂ w₂ (ofPath p₂) (ofPath q₂)) =
      ((q₁.2.2.addWeight D₂.degree * p₂.2.2.addWeight D₁.degree).negOnePow : ℤ) •
        embedShuffle2 isPin₁ isPin₂ (w₁ ++ w₂) (ofPath p₁ * ofPath p₂) (ofPath q₁ * ofPath q₂) :=
  fun hp₁ hq₁ hp₂ hq₂ ↦
    shuffleMulBil2_embed D₁ D₂ isPin₁ isPin₂ (HasPinCount.ofPath _ hp₁) (HasPinCount.ofPath _ hq₁)
      (HasPinCount.ofPath _ hp₂) (HasPinCount.ofPath _ hq₂)
      (ofPath_mem_gradeBy D₂.degree q₁) (ofPath_mem_gradeBy D₁.degree p₂)

lemma shuffleRing2_proofs (D₁ : QuiverDGData R (n := n₁)) (D₂ : QuiverDGData R (n := n₂))
    (isPin₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → Bool) (isPin₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → Bool) :
    let m := shuffleMulBil2 D₁ D₂ isPin₁ isPin₂
    let u := shuffleOne2 R isPin₁ isPin₂
    (∀ a b c, m (m a b) c = m a (m b c)) ∧
    (∀ a, m u a = a) ∧ (∀ a, m a u = a) ∧
    (∀ (r : R) a b, m (r • a) b = r • m a b) ∧
    (∀ (r : R) a b, m a (r • b) = r • m a b) := by
  refine ⟨?_, ?_, ?_, fun r a b ↦ by simp, fun r a b ↦ by simp⟩
  · intro a b c
    refine Finsupp.induction_linear a (by simp)
      (fun x y hx hy ↦ by simp only [map_add, LinearMap.add_apply, hx, hy]) (fun s₁ r₁ ↦ ?_)
    refine Finsupp.induction_linear b (by simp)
      (fun x y hx hy ↦ by simp only [map_add, LinearMap.add_apply, hx, hy]) (fun s₂ r₂ ↦ ?_)
    refine Finsupp.induction_linear c (by simp)
      (fun x y hx hy ↦ by simp only [map_add, LinearMap.add_apply, hx, hy]) (fun s₃ r₃ ↦ ?_)
    rw [show Finsupp.single s₁ r₁ = r₁ • Finsupp.single s₁ 1 by simp,
        show Finsupp.single s₂ r₂ = r₂ • Finsupp.single s₂ 1 by simp,
        show Finsupp.single s₃ r₃ = r₃ • Finsupp.single s₃ 1 by simp]
    simp only [map_smul, LinearMap.smul_apply]
    congr 1; congr 1; congr 1
    rcases s₁ with ⟨⟨w₁, p₁, q₁⟩, hp₁, hq₁⟩
    rcases s₂ with ⟨⟨w₂, p₂, q₂⟩, hp₂, hq₂⟩
    rcases s₃ with ⟨⟨w₃, p₃, q₃⟩, hp₃, hq₃⟩
    rw [shuffleMulBil2_single D₁ D₂ isPin₁ isPin₂, shuffleMulBil2_single D₁ D₂ isPin₁ isPin₂]
    dsimp only [shuffleMulIdx2]
    rw [map_zsmul, LinearMap.smul_apply, map_zsmul,
      ← embedShuffle2_ofPath w₁ p₁ q₁ ⟨hp₁, hq₁⟩,
      ← embedShuffle2_ofPath w₃ p₃ q₃ ⟨hp₃, hq₃⟩,
      shuffleMulBil2_embed D₁ D₂ isPin₁ isPin₂
        (by rw [List.count_append]; exact (HasPinCount.ofPath _ hp₁).mul (HasPinCount.ofPath _ hp₂))
        (by rw [List.count_append]; exact (HasPinCount.ofPath _ hq₁).mul (HasPinCount.ofPath _ hq₂))
        (HasPinCount.ofPath _ hp₃) (HasPinCount.ofPath _ hq₃)
        (ofPath_mul_ofPath_mem_gradeBy (wt := D₂.degree) q₁ q₂) (ofPath_mem_gradeBy D₁.degree p₃),
      shuffleMulBil2_embed D₁ D₂ isPin₁ isPin₂
        (HasPinCount.ofPath _ hp₁) (HasPinCount.ofPath _ hq₁)
        (by rw [List.count_append]; exact (HasPinCount.ofPath _ hp₂).mul (HasPinCount.ofPath _ hp₃))
        (by rw [List.count_append]; exact (HasPinCount.ofPath _ hq₂).mul (HasPinCount.ofPath _ hq₃))
        (ofPath_mem_gradeBy D₂.degree q₁) (ofPath_mul_ofPath_mem_gradeBy (wt := D₁.degree) p₂ p₃)]
    rw [List.append_assoc, mul_assoc, mul_assoc, smul_smul, smul_smul]
    congr 1
    rw [← sgn_add, ← sgn_add]
    exact congrArg (fun z : ℤ ↦ (z.negOnePow : ℤ)) (by ring)
  · intro a
    refine Finsupp.induction_linear a (by simp)
      (fun x y hx hy ↦ by simp only [map_add, hx, hy]) (fun s r ↦ ?_)
    rw [show Finsupp.single s r = r • Finsupp.single s 1 by simp, map_smul]
    congr 1
    rw [shuffleOne2_eq_embed, ← embedShuffle2_single s,
      shuffleMulBil2_embed D₁ D₂ isPin₁ isPin₂ (w₁ := []) (HasPinCount.one isPin₁) (HasPinCount.one isPin₂)
        (HasPinCount.ofPath _ s.2.1) (HasPinCount.ofPath _ s.2.2)
        (SetLike.one_mem_graded _) (ofPath_mem_gradeBy D₁.degree s.1.2.1)]
    simp [embedShuffle2_single]
  · intro a
    refine Finsupp.induction_linear a (by simp)
      (fun x y hx hy ↦ by simp only [map_add, LinearMap.add_apply, hx, hy]) (fun s r ↦ ?_)
    rw [show Finsupp.single s r = r • Finsupp.single s 1 by simp, map_smul, LinearMap.smul_apply]
    congr 1
    rw [shuffleOne2_eq_embed, ← embedShuffle2_single s,
      shuffleMulBil2_embed D₁ D₂ isPin₁ isPin₂ (w₂ := []) (HasPinCount.ofPath _ s.2.1) (HasPinCount.ofPath _ s.2.2)
        (HasPinCount.one isPin₁) (HasPinCount.one isPin₂)
        (ofPath_mem_gradeBy D₂.degree s.1.2.2) (SetLike.one_mem_graded _)]
    simp [embedShuffle2_single]

/-- Ring structure on `ShuffleIdx2 isPin₁ isPin₂ →₀ R` (not a global instance, since it depends on
`D₁.degree`). -/
@[instance_reducible]
def shuffleRing2 (D₁ : QuiverDGData R (n := n₁)) (D₂ : QuiverDGData R (n := n₂)) (isPin₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → Bool) (isPin₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → Bool) :
    Ring (ShuffleIdx2 isPin₁ isPin₂ →₀ R) :=
  { mul := fun a b ↦ shuffleMulBil2 D₁ D₂ isPin₁ isPin₂ a b
    one := shuffleOne2 R isPin₁ isPin₂
    mul_assoc := (shuffleRing2_proofs D₁ D₂ isPin₁ isPin₂).1
    one_mul := (shuffleRing2_proofs D₁ D₂ isPin₁ isPin₂).2.1
    mul_one := (shuffleRing2_proofs D₁ D₂ isPin₁ isPin₂).2.2.1
    left_distrib := fun a b c ↦ map_add (shuffleMulBil2 D₁ D₂ isPin₁ isPin₂ a) b c
    right_distrib := fun a b c ↦ LinearMap.map_add₂ (shuffleMulBil2 D₁ D₂ isPin₁ isPin₂) a b c
    zero_mul := fun a ↦ LinearMap.map_zero₂ (shuffleMulBil2 D₁ D₂ isPin₁ isPin₂) a
    mul_zero := fun a ↦ map_zero (shuffleMulBil2 D₁ D₂ isPin₁ isPin₂ a)
    __ := (inferInstance : AddCommGroup (ShuffleIdx2 isPin₁ isPin₂ →₀ R)) }

/-- `R`-algebra structure on `ShuffleIdx2 isPin₁ isPin₂ →₀ R` compatible with its `Finsupp` module
structure. -/
@[instance_reducible]
def shuffleAlgebra2 (D₁ : QuiverDGData R (n := n₁)) (D₂ : QuiverDGData R (n := n₂)) (isPin₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → Bool) (isPin₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → Bool) :
    @Algebra R (ShuffleIdx2 isPin₁ isPin₂ →₀ R) _ (shuffleRing2 D₁ D₂ isPin₁ isPin₂).toSemiring :=
  letI : Ring (ShuffleIdx2 isPin₁ isPin₂ →₀ R) := shuffleRing2 D₁ D₂ isPin₁ isPin₂
  Algebra.ofModule (shuffleRing2_proofs D₁ D₂ isPin₁ isPin₂).2.2.2.1 (shuffleRing2_proofs D₁ D₂ isPin₁ isPin₂).2.2.2.2

/-- Degree-`m` submodule of `ShuffleIdx2 isPin₁ isPin₂ →₀ R`: elements supported on indices of total degree
`m`. -/
def shuffleGrading2 (D₁ : QuiverDGData R (n := n₁)) (D₂ : QuiverDGData R (n := n₂)) (isPin₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → Bool) (isPin₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → Bool)
    (m : ℤ) : Submodule R (ShuffleIdx2 isPin₁ isPin₂ →₀ R) where
  carrier := { f | ∀ s ∈ f.support, shuffleDeg2 D₁ D₂ isPin₁ isPin₂ s = m }
  add_mem' {a b} ha hb s hs := by
    classical
    rcases Finset.mem_union.mp (Finsupp.support_add hs) with h | h
    · exact ha s h
    · exact hb s h
  zero_mem' s hs := by simp at hs
  smul_mem' r f hf s hs := hf s (Finsupp.support_smul hs)

lemma single_mem_shuffleGrading2 {D₁ : QuiverDGData R (n := n₁)} {D₂ : QuiverDGData R (n := n₂)}
    {isPin₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → Bool} {isPin₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → Bool} (s : ShuffleIdx2 isPin₁ isPin₂) (r : R) :
    Finsupp.single s r ∈ shuffleGrading2 D₁ D₂ isPin₁ isPin₂ (shuffleDeg2 D₁ D₂ isPin₁ isPin₂ s) := by
  intro t ht
  rw [Finset.mem_singleton.mp (Finsupp.support_single_subset ht)]

lemma embedShuffle2_mem_shuffleGrading2 (D₁ : QuiverDGData R (n := n₁)) (D₂ : QuiverDGData R (n := n₂))
    (isPin₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → Bool) (isPin₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → Bool) (w : List Bool) {dx dy : ℤ}
    {x : pathAlgebra R (Fin n₁)} {y : pathAlgebra R (Fin n₂)} (hx : x ∈ gradeBy R D₁.degree dx)
    (hy : y ∈ gradeBy R D₂.degree dy) :
    embedShuffle2 isPin₁ isPin₂ w x y ∈ shuffleGrading2 D₁ D₂ isPin₁ isPin₂ (dx + dy) := by
  rw [mem_gradeBy_iff] at hx hy
  rw [pathAlgebra_eq_sum x, map_sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun p hp ↦ ?_
  rw [pathAlgebra_eq_sum y, map_sum]
  refine Submodule.sum_mem _ fun q hq ↦ ?_
  rw [map_smul, map_smul, LinearMap.smul_apply]
  refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_)
  by_cases h : pinCount isPin₁ p.2.2 = w.count false ∧ pinCount isPin₂ q.2.2 = w.count true
  · rw [embedShuffle2_ofPath w p q h]
    have hdx : p.2.2.addWeight D₁.degree = dx := hx p hp
    have hdy : q.2.2.addWeight D₂.degree = dy := hy q hq
    rw [← hdx, ← hdy]
    exact single_mem_shuffleGrading2 ⟨(w, p, q), h⟩ 1
  · rw [embedShuffle2_ofPath_of_not w p q h]
    exact zero_mem _

lemma shuffleGrading2_eq_span (D₁ : QuiverDGData R (n := n₁)) (D₂ : QuiverDGData R (n := n₂))
    (isPin₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → Bool) (isPin₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → Bool) (m : ℤ) :
    shuffleGrading2 D₁ D₂ isPin₁ isPin₂ m =
      Submodule.span R { f | ∃ s : ShuffleIdx2 isPin₁ isPin₂, shuffleDeg2 D₁ D₂ isPin₁ isPin₂ s = m ∧ f = Finsupp.single s 1 } := by
  apply le_antisymm
  · intro f hf
    rw [← Finsupp.sum_single f, Finsupp.sum]
    refine Submodule.sum_mem _ fun s hs ↦ ?_
    rw [show Finsupp.single s (f s) = f s • Finsupp.single s 1 by simp]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, hf s hs, rfl⟩)
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨s, rfl, rfl⟩
    exact single_mem_shuffleGrading2 s 1

def shuffleDecompose2 (D₁ : QuiverDGData R (n := n₁)) (D₂ : QuiverDGData R (n := n₂))
    (isPin₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → Bool) (isPin₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → Bool) (f : ShuffleIdx2 isPin₁ isPin₂ →₀ R) :
    ⨁ m : ℤ, shuffleGrading2 D₁ D₂ isPin₁ isPin₂ m :=
  f.sum fun s r ↦
    DirectSum.of (fun m : ℤ ↦ shuffleGrading2 D₁ D₂ isPin₁ isPin₂ m) (shuffleDeg2 D₁ D₂ isPin₁ isPin₂ s)
      ⟨Finsupp.single s r, single_mem_shuffleGrading2 s r⟩

/-- `GradedAlgebra` instance for `shuffleGrading2`. -/
@[instance_reducible]
def shuffleGradedAlgebra2 (D₁ : QuiverDGData R (n := n₁)) (D₂ : QuiverDGData R (n := n₂))
    (isPin₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → Bool) (isPin₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → Bool) :
    letI := shuffleRing2 D₁ D₂ isPin₁ isPin₂
    letI := shuffleAlgebra2 D₁ D₂ isPin₁ isPin₂
    GradedAlgebra (shuffleGrading2 D₁ D₂ isPin₁ isPin₂) :=
  letI : Ring (ShuffleIdx2 isPin₁ isPin₂ →₀ R) := shuffleRing2 D₁ D₂ isPin₁ isPin₂
  letI : Algebra R (ShuffleIdx2 isPin₁ isPin₂ →₀ R) := shuffleAlgebra2 D₁ D₂ isPin₁ isPin₂
  { one_mem := by
      change shuffleOne2 R isPin₁ isPin₂ ∈ shuffleGrading2 D₁ D₂ isPin₁ isPin₂ 0
      rw [shuffleOne2_eq_embed]
      simpa using embedShuffle2_mem_shuffleGrading2 D₁ D₂ isPin₁ isPin₂ [] (dx := 0) (dy := 0)
        (SetLike.one_mem_graded _) (SetLike.one_mem_graded _)
    mul_mem := fun m₁ m₂ a b ha hb ↦ by
      change shuffleMulBil2 D₁ D₂ isPin₁ isPin₂ a b ∈ shuffleGrading2 D₁ D₂ isPin₁ isPin₂ (m₁ + m₂)
      rw [shuffleGrading2_eq_span] at ha hb
      refine Submodule.span_induction
        (p := fun u _ ↦ shuffleMulBil2 D₁ D₂ isPin₁ isPin₂ u b ∈ shuffleGrading2 D₁ D₂ isPin₁ isPin₂ (m₁ + m₂))
        ?_ (by simp)
        (fun _ _ _ _ h₁ h₂ ↦ by simp only [map_add, LinearMap.add_apply]; exact add_mem h₁ h₂)
        (fun r _ _ h₁ ↦ by simp only [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ r h₁)
        ha
      rintro _ ⟨s₁, hs₁, rfl⟩
      refine Submodule.span_induction
        (p := fun v _ ↦ shuffleMulBil2 D₁ D₂ isPin₁ isPin₂ (Finsupp.single s₁ 1) v ∈ shuffleGrading2 D₁ D₂ isPin₁ isPin₂ (m₁ + m₂))
        ?_ (by simp)
        (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact add_mem h₁ h₂)
        (fun r _ _ h₁ ↦ by rw [map_smul]; exact Submodule.smul_mem _ r h₁) hb
      rintro _ ⟨s₂, hs₂, rfl⟩
      rw [shuffleMulBil2_single D₁ D₂ isPin₁ isPin₂, shuffleMulIdx2]
      refine zsmul_mem ?_ _
      have hmem := embedShuffle2_mem_shuffleGrading2 D₁ D₂ isPin₁ isPin₂ (s₁.1.1 ++ s₂.1.1)
        (ofPath_mul_ofPath_mem_gradeBy (wt := D₁.degree) s₁.1.2.1 s₂.1.2.1)
        (ofPath_mul_ofPath_mem_gradeBy (wt := D₂.degree) s₁.1.2.2 s₂.1.2.2)
      rwa [show s₁.1.2.1.2.2.addWeight D₁.degree + s₂.1.2.1.2.2.addWeight D₁.degree +
          (s₁.1.2.2.2.2.addWeight D₂.degree + s₂.1.2.2.2.2.addWeight D₂.degree) = m₁ + m₂ by
        dsimp only [shuffleDeg2] at hs₁ hs₂; omega] at hmem
    decompose' := shuffleDecompose2 D₁ D₂ isPin₁ isPin₂
    left_inv := fun f ↦ by
      classical
      rw [shuffleDecompose2, Finsupp.sum, map_sum]
      conv_rhs => rw [← Finsupp.sum_single f, Finsupp.sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp [DirectSum.coeAddMonoidHom_of]
    right_inv := fun x ↦ by
      classical
      induction x using DirectSum.induction_on with
      | zero => simp [shuffleDecompose2]
      | of m f =>
        rw [DirectSum.coeAddMonoidHom_of, shuffleDecompose2, Finsupp.sum]
        have hmem_s : ∀ s : ShuffleIdx2 isPin₁ isPin₂,
            Finsupp.single s (f.1 s) ∈ shuffleGrading2 D₁ D₂ isPin₁ isPin₂ m := fun s ↦ by
          by_cases hs : s ∈ f.1.support
          · have hm : shuffleDeg2 D₁ D₂ isPin₁ isPin₂ s = m := f.2 s hs
            exact hm ▸ single_mem_shuffleGrading2 s (f.1 s)
          · rw [Finsupp.notMem_support_iff.mp hs, Finsupp.single_zero]; exact zero_mem _
        have hterm : ∀ s ∈ f.1.support,
            DirectSum.of (fun t : ℤ ↦ shuffleGrading2 D₁ D₂ isPin₁ isPin₂ t) (shuffleDeg2 D₁ D₂ isPin₁ isPin₂ s)
              ⟨Finsupp.single s (f.1 s), single_mem_shuffleGrading2 s (f.1 s)⟩ =
            DirectSum.of (fun t : ℤ ↦ shuffleGrading2 D₁ D₂ isPin₁ isPin₂ t) m
              ⟨Finsupp.single s (f.1 s), hmem_s s⟩ := by
          intro s hs
          have hm : shuffleDeg2 D₁ D₂ isPin₁ isPin₂ s = m := f.2 s hs
          cases hm; rfl
        rw [Finset.sum_congr rfl hterm, ← map_sum]
        congr 1; apply Subtype.ext
        rw [AddSubmonoidClass.coe_finsetSum]
        exact Finsupp.sum_single f.1
      | add x y hx hy =>
        rw [map_add]
        have hadd : ∀ a b : ShuffleIdx2 isPin₁ isPin₂ →₀ R,
            shuffleDecompose2 D₁ D₂ isPin₁ isPin₂ (a + b) =
              shuffleDecompose2 D₁ D₂ isPin₁ isPin₂ a + shuffleDecompose2 D₁ D₂ isPin₁ isPin₂ b := fun a b ↦ by
          simp only [shuffleDecompose2]
          exact Finsupp.sum_add_index'
            (fun s ↦ by
              have hz : (⟨Finsupp.single s 0, single_mem_shuffleGrading2 s 0⟩ :
                  shuffleGrading2 D₁ D₂ isPin₁ isPin₂ (shuffleDeg2 D₁ D₂ isPin₁ isPin₂ s)) = 0 := by
                apply Subtype.ext; exact Finsupp.single_zero s
              rw [hz, map_zero])
            (fun s r₁ r₂ ↦ by
              rw [← map_add]; congr 1; apply Subtype.ext; exact Finsupp.single_add s r₁ r₂)
        rw [hadd, hx, hy] }

/-- Differential on a single shuffle basis index. -/
def shuffleDIdx2 (D₁ : QuiverDGData R (n := n₁)) (D₂ : QuiverDGData R (n := n₂)) (isPin₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → Bool) (isPin₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → Bool)
    (s : ShuffleIdx2 isPin₁ isPin₂) : ShuffleIdx2 isPin₁ isPin₂ →₀ R :=
  let w := s.1.1
  let p : pathAlgebra R (Fin n₁) := ofPath s.1.2.1
  let q : pathAlgebra R (Fin n₂) := ofPath s.1.2.2
  embedShuffle2 isPin₁ isPin₂ w (dKeep D₁ isPin₁ p) q
    + ∑ k ∈ Finset.range (w.count false),
        embedShuffle2 isPin₁ isPin₂ (eraseNth false w k) (dDrop D₁ isPin₁ k p) q
    + ((s.1.2.1.2.2.addWeight D₁.degree).negOnePow : ℤ) • (
        embedShuffle2 isPin₁ isPin₂ w p (dKeep D₂ isPin₂ q)
        + ∑ k ∈ Finset.range (w.count true),
            embedShuffle2 isPin₁ isPin₂ (eraseNth true w k) p (dDrop D₂ isPin₂ k q))

/-- `R`-linear differential on `ShuffleIdx2 isPin₁ isPin₂ →₀ R`. -/
def shuffleD2 (D₁ : QuiverDGData R (n := n₁)) (D₂ : QuiverDGData R (n := n₂)) (isPin₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → Bool) (isPin₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → Bool) :
    (ShuffleIdx2 isPin₁ isPin₂ →₀ R) →ₗ[R] (ShuffleIdx2 isPin₁ isPin₂ →₀ R) :=
  (Finsupp.basisSingleOne : Module.Basis (ShuffleIdx2 isPin₁ isPin₂) R _).constr R (shuffleDIdx2 D₁ D₂ isPin₁ isPin₂)

lemma shuffleD2_single (D₁ : QuiverDGData R (n := n₁)) (D₂ : QuiverDGData R (n := n₂)) (isPin₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → Bool) (isPin₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → Bool)
    (s : ShuffleIdx2 isPin₁ isPin₂) :
    shuffleD2 D₁ D₂ isPin₁ isPin₂ (Finsupp.single s 1) = shuffleDIdx2 D₁ D₂ isPin₁ isPin₂ s := by
  dsimp only [shuffleD2]
  rw [show Finsupp.single s (1 : R) = Finsupp.basisSingleOne s from rfl,
      Module.Basis.constr_basis]

lemma shuffleD2_embed (D₁ : QuiverDGData R (n := n₁)) (D₂ : QuiverDGData R (n := n₂)) (isPin₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → Bool) (isPin₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → Bool)
    {w : List Bool} {x : pathAlgebra R (Fin n₁)} {y : pathAlgebra R (Fin n₂)} {dx : ℤ}
    (hx : HasPinCount isPin₁ (w.count false) x) (hy : HasPinCount isPin₂ (w.count true) y)
    (hdx : x ∈ gradeBy R D₁.degree dx) :
    shuffleD2 D₁ D₂ isPin₁ isPin₂ (embedShuffle2 isPin₁ isPin₂ w x y) =
      embedShuffle2 isPin₁ isPin₂ w (dKeep D₁ isPin₁ x) y
      + ∑ k ∈ Finset.range (w.count false),
          embedShuffle2 isPin₁ isPin₂ (eraseNth false w k) (dDrop D₁ isPin₁ k x) y
      + (dx.negOnePow : ℤ) • (
          embedShuffle2 isPin₁ isPin₂ w x (dKeep D₂ isPin₂ y)
          + ∑ k ∈ Finset.range (w.count true),
              embedShuffle2 isPin₁ isPin₂ (eraseNth true w k) x (dDrop D₂ isPin₂ k y)) := by
  refine hasPinCount_gradeBy_induction (fun u ↦
      shuffleD2 D₁ D₂ isPin₁ isPin₂ (embedShuffle2 isPin₁ isPin₂ w u y) =
        embedShuffle2 isPin₁ isPin₂ w (dKeep D₁ isPin₁ u) y
        + ∑ k ∈ Finset.range (w.count false),
            embedShuffle2 isPin₁ isPin₂ (eraseNth false w k) (dDrop D₁ isPin₁ k u) y
        + (dx.negOnePow : ℤ) • (
            embedShuffle2 isPin₁ isPin₂ w u (dKeep D₂ isPin₂ y)
            + ∑ k ∈ Finset.range (w.count true),
                embedShuffle2 isPin₁ isPin₂ (eraseNth true w k) u (dDrop D₂ isPin₂ k y))) (by simp)
    (fun a b ha hb ↦ by
      simp only [map_add, LinearMap.add_apply, Finset.sum_add_distrib, smul_add, ha, hb]; abel)
    (fun r a ha ↦ by
      simp only [map_smul, LinearMap.smul_apply, Finset.smul_sum, smul_add,
        smul_comm (dx.negOnePow : ℤ) r, ha]) ?_ hx hdx
  intro p hp hdp
  refine hasPinCount_induction (fun u ↦
      shuffleD2 D₁ D₂ isPin₁ isPin₂ (embedShuffle2 isPin₁ isPin₂ w (ofPath p) u) =
        embedShuffle2 isPin₁ isPin₂ w (dKeep D₁ isPin₁ (ofPath p)) u
        + ∑ k ∈ Finset.range (w.count false),
            embedShuffle2 isPin₁ isPin₂ (eraseNth false w k) (dDrop D₁ isPin₁ k (ofPath p)) u
        + (dx.negOnePow : ℤ) • (
            embedShuffle2 isPin₁ isPin₂ w (ofPath p) (dKeep D₂ isPin₂ u)
            + ∑ k ∈ Finset.range (w.count true),
                embedShuffle2 isPin₁ isPin₂ (eraseNth true w k) (ofPath p) (dDrop D₂ isPin₂ k u))) (by simp)
    (fun a b ha hb ↦ by
      simp only [map_add, LinearMap.add_apply, Finset.sum_add_distrib, smul_add, ha, hb]; abel)
    (fun r a ha ↦ by
      simp only [map_smul, LinearMap.smul_apply, Finset.smul_sum, smul_add,
        smul_comm (dx.negOnePow : ℤ) r, ha]) ?_ hy
  intro q hq
  rw [embedShuffle2_ofPath w p q ⟨hp, hq⟩, shuffleD2_single D₁ D₂ isPin₁ isPin₂, shuffleDIdx2, hdp]

lemma shuffleD2_mem (D₁ : QuiverDGData R (n := n₁)) (D₂ : QuiverDGData R (n := n₂)) (isPin₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → Bool) (isPin₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → Bool)
    (m : ℤ) (a : ShuffleIdx2 isPin₁ isPin₂ →₀ R) (ha : a ∈ shuffleGrading2 D₁ D₂ isPin₁ isPin₂ m) :
    shuffleD2 D₁ D₂ isPin₁ isPin₂ a ∈ shuffleGrading2 D₁ D₂ isPin₁ isPin₂ (m + 1) := by
  rw [shuffleGrading2_eq_span] at ha
  refine Submodule.span_induction
    (p := fun u _ ↦ shuffleD2 D₁ D₂ isPin₁ isPin₂ u ∈ shuffleGrading2 D₁ D₂ isPin₁ isPin₂ (m + 1))
    ?_ (by simp) (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact add_mem h₁ h₂)
    (fun r _ _ h₁ ↦ by rw [map_smul]; exact Submodule.smul_mem _ r h₁) ha
  rintro _ ⟨s, rfl, rfl⟩
  rw [shuffleD2_single D₁ D₂ isPin₁ isPin₂, shuffleDIdx2]
  refine add_mem (add_mem ?_ ?_) (zsmul_mem (add_mem ?_ ?_) _)
  · simpa [shuffleDeg2, add_right_comm] using
      embedShuffle2_mem_shuffleGrading2 D₁ D₂ isPin₁ isPin₂ s.1.1
        (dKeep_mem_gradeBy D₁ isPin₁ (ofPath_mem_gradeBy D₁.degree s.1.2.1))
        (ofPath_mem_gradeBy D₂.degree s.1.2.2)
  · exact Submodule.sum_mem _ fun k _ ↦ by
      simpa [shuffleDeg2, add_right_comm] using
        embedShuffle2_mem_shuffleGrading2 D₁ D₂ isPin₁ isPin₂ (eraseNth false s.1.1 k)
          (dDrop_mem_gradeBy D₁ isPin₁ (ofPath_mem_gradeBy D₁.degree s.1.2.1) k)
          (ofPath_mem_gradeBy D₂.degree s.1.2.2)
  · simpa [shuffleDeg2, add_assoc] using
      embedShuffle2_mem_shuffleGrading2 D₁ D₂ isPin₁ isPin₂ s.1.1
        (ofPath_mem_gradeBy D₁.degree s.1.2.1)
        (dKeep_mem_gradeBy D₂ isPin₂ (ofPath_mem_gradeBy D₂.degree s.1.2.2))
  · exact Submodule.sum_mem _ fun k _ ↦ by
      simpa [shuffleDeg2, add_assoc] using
        embedShuffle2_mem_shuffleGrading2 D₁ D₂ isPin₁ isPin₂ (eraseNth true s.1.1 k)
          (ofPath_mem_gradeBy D₁.degree s.1.2.1)
          (dDrop_mem_gradeBy D₂ isPin₂ (ofPath_mem_gradeBy D₂.degree s.1.2.2) k)

lemma shuffleD2_leibniz (D₁ : QuiverDGData R (n := n₁)) (D₂ : QuiverDGData R (n := n₂)) (isPin₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → Bool) (isPin₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → Bool)
    (hpf₁ : ∀ {i j : Fin n₁} (e : Q₁.Hom i j), IsPinFree isPin₁ (D₁.boundary e)) (hpf₂ : ∀ {i j : Fin n₂} (e : Q₂.Hom i j), IsPinFree isPin₂ (D₂.boundary e))
    (m₁ m₂ : ℤ) (a b : ShuffleIdx2 isPin₁ isPin₂ →₀ R)
    (ha : a ∈ shuffleGrading2 D₁ D₂ isPin₁ isPin₂ m₁) (hb : b ∈ shuffleGrading2 D₁ D₂ isPin₁ isPin₂ m₂) :
    shuffleD2 D₁ D₂ isPin₁ isPin₂ (shuffleMulBil2 D₁ D₂ isPin₁ isPin₂ a b) =
      shuffleMulBil2 D₁ D₂ isPin₁ isPin₂ (shuffleD2 D₁ D₂ isPin₁ isPin₂ a) b +
        (m₁.negOnePow : ℤ) • shuffleMulBil2 D₁ D₂ isPin₁ isPin₂ a (shuffleD2 D₁ D₂ isPin₁ isPin₂ b) := by
  rw [shuffleGrading2_eq_span] at ha hb
  refine Submodule.span_induction
    (p := fun u _ ↦ shuffleD2 D₁ D₂ isPin₁ isPin₂ (shuffleMulBil2 D₁ D₂ isPin₁ isPin₂ u b) =
      shuffleMulBil2 D₁ D₂ isPin₁ isPin₂ (shuffleD2 D₁ D₂ isPin₁ isPin₂ u) b +
        (m₁.negOnePow : ℤ) • shuffleMulBil2 D₁ D₂ isPin₁ isPin₂ u (shuffleD2 D₁ D₂ isPin₁ isPin₂ b))
    ?_ (by simp)
    (fun _ _ _ _ h₁ h₂ ↦ by simp only [map_add, LinearMap.add_apply, smul_add, h₁, h₂]; abel)
    (fun r _ _ h₁ ↦ by
      simp only [map_smul, LinearMap.smul_apply, smul_add, smul_comm (m₁.negOnePow : ℤ) r, h₁]) ha
  rintro _ ⟨s₁, hs₁, rfl⟩
  refine Submodule.span_induction
    (p := fun v _ ↦ shuffleD2 D₁ D₂ isPin₁ isPin₂ (shuffleMulBil2 D₁ D₂ isPin₁ isPin₂ (Finsupp.single s₁ 1) v) =
      shuffleMulBil2 D₁ D₂ isPin₁ isPin₂ (shuffleD2 D₁ D₂ isPin₁ isPin₂ (Finsupp.single s₁ 1)) v +
        (m₁.negOnePow : ℤ) • shuffleMulBil2 D₁ D₂ isPin₁ isPin₂ (Finsupp.single s₁ 1) (shuffleD2 D₁ D₂ isPin₁ isPin₂ v))
    ?_ (by simp)
    (fun _ _ _ _ h₁ h₂ ↦ by simp only [map_add, smul_add, h₁, h₂]; abel)
    (fun r _ _ h₁ ↦ by simp only [map_smul, smul_add, smul_comm (m₁.negOnePow : ℤ) r, h₁]) hb
  rintro _ ⟨s₂, _, rfl⟩
  rcases s₁ with ⟨⟨w₁, p₁, q₁⟩, hp₁, hq₁⟩
  rcases s₂ with ⟨⟨w₂, p₂, q₂⟩, hp₂, hq₂⟩
  set dp₁ := p₁.2.2.addWeight D₁.degree
  set dq₁ := q₁.2.2.addWeight D₂.degree
  set dp₂ := p₂.2.2.addWeight D₁.degree
  set dq₂ := q₂.2.2.addWeight D₂.degree
  have hm₁ : m₁ = dp₁ + dq₁ := hs₁.symm
  set xp₁ : pathAlgebra R (Fin n₁) := ofPath p₁
  set xq₁ : pathAlgebra R (Fin n₂) := ofPath q₁
  set xp₂ : pathAlgebra R (Fin n₁) := ofPath p₂
  set xq₂ : pathAlgebra R (Fin n₂) := ofPath q₂
  have hpc_p₁ : HasPinCount isPin₁ (w₁.count false) xp₁ := HasPinCount.ofPath _ hp₁
  have hpc_q₁ : HasPinCount isPin₂ (w₁.count true) xq₁ := HasPinCount.ofPath _ hq₁
  have hpc_p₂ : HasPinCount isPin₁ (w₂.count false) xp₂ := HasPinCount.ofPath _ hp₂
  have hpc_q₂ : HasPinCount isPin₂ (w₂.count true) xq₂ := HasPinCount.ofPath _ hq₂
  have hg_p₁ : xp₁ ∈ gradeBy R D₁.degree dp₁ := ofPath_mem_gradeBy D₁.degree p₁
  have hg_q₁ : xq₁ ∈ gradeBy R D₂.degree dq₁ := ofPath_mem_gradeBy D₂.degree q₁
  have hg_p₂ : xp₂ ∈ gradeBy R D₁.degree dp₂ := ofPath_mem_gradeBy D₁.degree p₂
  have hg_q₂ : xq₂ ∈ gradeBy R D₂.degree dq₂ := ofPath_mem_gradeBy D₂.degree q₂
  rw [shuffleMulBil2_single D₁ D₂ isPin₁ isPin₂, shuffleMulIdx2, map_zsmul, shuffleD2_single D₁ D₂ isPin₁ isPin₂,
    shuffleD2_single D₁ D₂ isPin₁ isPin₂, shuffleDIdx2, shuffleDIdx2]
  rw [shuffleD2_embed D₁ D₂ isPin₁ isPin₂ (dx := dp₁ + dp₂)
    (by rw [List.count_append]; exact hpc_p₁.mul hpc_p₂)
    (by rw [List.count_append]; exact hpc_q₁.mul hpc_q₂)
    (SetLike.mul_mem_graded hg_p₁ hg_p₂)]
  rw [dKeep_mul D₁ isPin₁ hg_p₁, dKeep_mul D₂ isPin₂ hg_q₁, List.count_append, List.count_append,
    Finset.sum_range_add, Finset.sum_range_add]
  have hsumP1 : ∑ k ∈ Finset.range (w₁.count false),
      embedShuffle2 isPin₁ isPin₂ (eraseNth false (w₁ ++ w₂) k) (dDrop D₁ isPin₁ k (xp₁ * xp₂)) (xq₁ * xq₂) =
      ∑ k ∈ Finset.range (w₁.count false),
        embedShuffle2 isPin₁ isPin₂ (eraseNth false w₁ k ++ w₂) (dDrop D₁ isPin₁ k xp₁ * xp₂) (xq₁ * xq₂) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [Finset.mem_range] at hk
      rw [eraseNth_append_left false w₁ w₂ k hk,
        dDrop_mul_of_hasPinCount_left D₁ isPin₁ hpc_p₁ k hk]
  have hsumP2 : ∑ k ∈ Finset.range (w₂.count false),
      embedShuffle2 isPin₁ isPin₂ (eraseNth false (w₁ ++ w₂) (w₁.count false + k))
        (dDrop D₁ isPin₁ (w₁.count false + k) (xp₁ * xp₂)) (xq₁ * xq₂) =
      ∑ k ∈ Finset.range (w₂.count false),
        (dp₁.negOnePow : ℤ) • embedShuffle2 isPin₁ isPin₂ (w₁ ++ eraseNth false w₂ k)
          (xp₁ * dDrop D₁ isPin₁ k xp₂) (xq₁ * xq₂) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [eraseNth_append_right, dDrop_mul_of_hasPinCount_right D₁ isPin₁ hpc_p₁ hg_p₁ k,
        map_zsmul, LinearMap.smul_apply]
  have hsumQ1 : ∑ k ∈ Finset.range (w₁.count true),
      embedShuffle2 isPin₁ isPin₂ (eraseNth true (w₁ ++ w₂) k) (xp₁ * xp₂) (dDrop D₂ isPin₂ k (xq₁ * xq₂)) =
      ∑ k ∈ Finset.range (w₁.count true),
        embedShuffle2 isPin₁ isPin₂ (eraseNth true w₁ k ++ w₂) (xp₁ * xp₂) (dDrop D₂ isPin₂ k xq₁ * xq₂) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [Finset.mem_range] at hk
      rw [eraseNth_append_left true w₁ w₂ k hk,
        dDrop_mul_of_hasPinCount_left D₂ isPin₂ hpc_q₁ k hk]
  have hsumQ2 : ∑ k ∈ Finset.range (w₂.count true),
      embedShuffle2 isPin₁ isPin₂ (eraseNth true (w₁ ++ w₂) (w₁.count true + k))
        (xp₁ * xp₂) (dDrop D₂ isPin₂ (w₁.count true + k) (xq₁ * xq₂)) =
      ∑ k ∈ Finset.range (w₂.count true),
        (dq₁.negOnePow : ℤ) • embedShuffle2 isPin₁ isPin₂ (w₁ ++ eraseNth true w₂ k)
          (xp₁ * xp₂) (xq₁ * dDrop D₂ isPin₂ k xq₂) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [eraseNth_append_right, dDrop_mul_of_hasPinCount_right D₂ isPin₂ hpc_q₁ hg_q₁ k, map_zsmul]
  rw [hsumP1, hsumP2, hsumQ1, hsumQ2]
  dsimp only
  simp only [map_add, LinearMap.add_apply, map_sum, LinearMap.sum_apply, map_zsmul,
    LinearMap.smul_apply, smul_add, smul_smul,
    ← embedShuffle2_ofPath w₁ p₁ q₁ ⟨hp₁, hq₁⟩, ← embedShuffle2_ofPath w₂ p₂ q₂ ⟨hp₂, hq₂⟩]
  rw [shuffleMulBil2_embed D₁ D₂ isPin₁ isPin₂ (dKeep_hasPinCount D₁ isPin₁ hpf₁ hpc_p₁) hpc_q₁ hpc_p₂ hpc_q₂ hg_q₁ hg_p₂,
      shuffleMulBil2_embed D₁ D₂ isPin₁ isPin₂ hpc_p₁ (dKeep_hasPinCount D₂ isPin₂ hpf₂ hpc_q₁) hpc_p₂ hpc_q₂
        (dKeep_mem_gradeBy D₂ isPin₂ hg_q₁) hg_p₂,
      shuffleMulBil2_embed D₁ D₂ isPin₁ isPin₂ hpc_p₁ hpc_q₁ (dKeep_hasPinCount D₁ isPin₁ hpf₁ hpc_p₂) hpc_q₂
        hg_q₁ (dKeep_mem_gradeBy D₁ isPin₁ hg_p₂),
      shuffleMulBil2_embed D₁ D₂ isPin₁ isPin₂ hpc_p₁ hpc_q₁ hpc_p₂ (dKeep_hasPinCount D₂ isPin₂ hpf₂ hpc_q₂)
        hg_q₁ hg_p₂]
  have hrP1 : ∑ k ∈ Finset.range (w₁.count false),
      shuffleMulBil2 D₁ D₂ isPin₁ isPin₂ (embedShuffle2 isPin₁ isPin₂ (eraseNth false w₁ k) (dDrop D₁ isPin₁ k xp₁) xq₁)
        (embedShuffle2 isPin₁ isPin₂ w₂ xp₂ xq₂) =
      ∑ k ∈ Finset.range (w₁.count false),
        ((dq₁ * dp₂).negOnePow : ℤ) •
          embedShuffle2 isPin₁ isPin₂ (eraseNth false w₁ k ++ w₂) (dDrop D₁ isPin₁ k xp₁ * xp₂) (xq₁ * xq₂) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [Finset.mem_range] at hk
      exact shuffleMulBil2_embed D₁ D₂ isPin₁ isPin₂
        (by rw [count_eraseNth_self false w₁ k hk]; exact dDrop_hasPinCount D₁ isPin₁ hpf₁ hpc_p₁ k)
        (by rw [count_eraseNth_ne (by decide) w₁ k]; exact hpc_q₁)
        hpc_p₂ hpc_q₂ hg_q₁ hg_p₂
  have hrQ1 : ∑ k ∈ Finset.range (w₁.count true),
      shuffleMulBil2 D₁ D₂ isPin₁ isPin₂ (embedShuffle2 isPin₁ isPin₂ (eraseNth true w₁ k) xp₁ (dDrop D₂ isPin₂ k xq₁))
        (embedShuffle2 isPin₁ isPin₂ w₂ xp₂ xq₂) =
      ∑ k ∈ Finset.range (w₁.count true),
        (((dq₁ + 1) * dp₂).negOnePow : ℤ) •
          embedShuffle2 isPin₁ isPin₂ (eraseNth true w₁ k ++ w₂) (xp₁ * xp₂) (dDrop D₂ isPin₂ k xq₁ * xq₂) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [Finset.mem_range] at hk
      exact shuffleMulBil2_embed D₁ D₂ isPin₁ isPin₂
        (by rw [count_eraseNth_ne (by decide) w₁ k]; exact hpc_p₁)
        (by rw [count_eraseNth_self true w₁ k hk]; exact dDrop_hasPinCount D₂ isPin₂ hpf₂ hpc_q₁ k)
        hpc_p₂ hpc_q₂ (dDrop_mem_gradeBy D₂ isPin₂ hg_q₁ k) hg_p₂
  have hrP2 : ∑ k ∈ Finset.range (w₂.count false),
      shuffleMulBil2 D₁ D₂ isPin₁ isPin₂ (embedShuffle2 isPin₁ isPin₂ w₁ xp₁ xq₁)
        (embedShuffle2 isPin₁ isPin₂ (eraseNth false w₂ k) (dDrop D₁ isPin₁ k xp₂) xq₂) =
      ∑ k ∈ Finset.range (w₂.count false),
        ((dq₁ * (dp₂ + 1)).negOnePow : ℤ) •
          embedShuffle2 isPin₁ isPin₂ (w₁ ++ eraseNth false w₂ k) (xp₁ * dDrop D₁ isPin₁ k xp₂) (xq₁ * xq₂) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [Finset.mem_range] at hk
      exact shuffleMulBil2_embed D₁ D₂ isPin₁ isPin₂ hpc_p₁ hpc_q₁
        (by rw [count_eraseNth_self false w₂ k hk]; exact dDrop_hasPinCount D₁ isPin₁ hpf₁ hpc_p₂ k)
        (by rw [count_eraseNth_ne (by decide) w₂ k]; exact hpc_q₂)
        hg_q₁ (dDrop_mem_gradeBy D₁ isPin₁ hg_p₂ k)
  have hrQ2 : ∑ k ∈ Finset.range (w₂.count true),
      shuffleMulBil2 D₁ D₂ isPin₁ isPin₂ (embedShuffle2 isPin₁ isPin₂ w₁ xp₁ xq₁)
        (embedShuffle2 isPin₁ isPin₂ (eraseNth true w₂ k) xp₂ (dDrop D₂ isPin₂ k xq₂)) =
      ∑ k ∈ Finset.range (w₂.count true),
        ((dq₁ * dp₂).negOnePow : ℤ) •
          embedShuffle2 isPin₁ isPin₂ (w₁ ++ eraseNth true w₂ k) (xp₁ * xp₂) (xq₁ * dDrop D₂ isPin₂ k xq₂) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [Finset.mem_range] at hk
      exact shuffleMulBil2_embed D₁ D₂ isPin₁ isPin₂ hpc_p₁ hpc_q₁
        (by rw [count_eraseNth_ne (by decide) w₂ k]; exact hpc_p₂)
        (by rw [count_eraseNth_self true w₂ k hk]; exact dDrop_hasPinCount D₂ isPin₂ hpf₂ hpc_q₂ k)
        hg_q₁ hg_p₂
  rw [hrP1, hrQ1, hrP2, hrQ2]
  simp only [Finset.smul_sum, smul_smul, hm₁]
  have hs1 : ((dq₁ * dp₂).negOnePow : ℤ) * (dp₁.negOnePow : ℤ) =
      ((dp₁ + dq₁).negOnePow : ℤ) * ((dq₁ * (dp₂ + 1)).negOnePow : ℤ) := by
    rw [← sgn_add, ← sgn_add]
    exact sgn_eq_of_even_sub ⟨-dq₁, by ring⟩
  have hs2 : ((dq₁ * dp₂).negOnePow : ℤ) * ((dp₁ + dp₂).negOnePow : ℤ) =
      (dp₁.negOnePow : ℤ) * (((dq₁ + 1) * dp₂).negOnePow : ℤ) := by
    rw [← sgn_add, ← sgn_add]
    exact sgn_eq_of_even_sub ⟨0, by ring⟩
  have hs3 : ((dq₁ * dp₂).negOnePow : ℤ) * (((dp₁ + dp₂).negOnePow : ℤ) * (dq₁.negOnePow : ℤ)) =
      ((dp₁ + dq₁).negOnePow : ℤ) * ((dp₂.negOnePow : ℤ) * ((dq₁ * dp₂).negOnePow : ℤ)) := by
    simp only [← sgn_add]
    exact sgn_eq_of_even_sub ⟨0, by ring⟩
  have hq2_rhs : ((dp₁ + dq₁).negOnePow : ℤ) * (dp₂.negOnePow : ℤ) * ((dq₁ * dp₂).negOnePow : ℤ) =
      ((dq₁ * dp₂).negOnePow : ℤ) * ((dp₁ + dp₂).negOnePow : ℤ) * (dq₁.negOnePow : ℤ) := by
    simp only [← sgn_add]; exact sgn_eq_of_even_sub ⟨0, by ring⟩
  have hp2_rhs : ((dp₁ + dq₁).negOnePow : ℤ) * ((dq₁ * (dp₂ + 1)).negOnePow : ℤ) =
      ((dq₁ * dp₂).negOnePow : ℤ) * (dp₁.negOnePow : ℤ) := hs1.symm
  have hq1_rhs : (dp₁.negOnePow : ℤ) * (((dq₁ + 1) * dp₂).negOnePow : ℤ) =
      ((dq₁ * dp₂).negOnePow : ℤ) * ((dp₁ + dp₂).negOnePow : ℤ) := hs2.symm
  dsimp only [dp₁, dq₁, dp₂, dq₂, xp₁, xq₁, xp₂, xq₂] at hp2_rhs hq1_rhs hq2_rhs ⊢
  simp only [← mul_assoc, hp2_rhs, hq1_rhs, hq2_rhs]
  abel

lemma shuffleD2_sq_zero (D₁ : QuiverDGData R (n := n₁)) (D₂ : QuiverDGData R (n := n₂)) (isPin₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → Bool) (isPin₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → Bool)
    (hpf₁ : ∀ {i j : Fin n₁} (e : Q₁.Hom i j), IsPinFree isPin₁ (D₁.boundary e)) (hpf₂ : ∀ {i j : Fin n₂} (e : Q₂.Hom i j), IsPinFree isPin₂ (D₂.boundary e))
    (a : ShuffleIdx2 isPin₁ isPin₂ →₀ R) :
    shuffleD2 D₁ D₂ isPin₁ isPin₂ (shuffleD2 D₁ D₂ isPin₁ isPin₂ a) = 0 := by
  refine Finsupp.induction_linear a (by simp)
    (fun x y hx hy ↦ by simp only [map_add, hx, hy, add_zero]) (fun s r ↦ ?_)
  rw [show Finsupp.single s r = r • Finsupp.single s 1 by simp, map_smul, map_smul]
  suffices h : shuffleD2 D₁ D₂ isPin₁ isPin₂ (shuffleD2 D₁ D₂ isPin₁ isPin₂ (Finsupp.single s 1)) = 0 by rw [h, smul_zero]
  rcases s with ⟨⟨w, p, q⟩, hp, hq⟩
  set dp := p.2.2.addWeight D₁.degree
  set xp : pathAlgebra R (Fin n₁) := ofPath p
  set xq : pathAlgebra R (Fin n₂) := ofPath q
  have hpc_p : HasPinCount isPin₁ (w.count false) xp := HasPinCount.ofPath _ hp
  have hpc_q : HasPinCount isPin₂ (w.count true) xq := HasPinCount.ofPath _ hq
  have hg_p : xp ∈ gradeBy R D₁.degree dp := ofPath_mem_gradeBy D₁.degree p
  rw [shuffleD2_single D₁ D₂ isPin₁ isPin₂, shuffleDIdx2]
  dsimp only
  simp only [map_add, map_sum, map_zsmul]
  rw [shuffleD2_embed D₁ D₂ isPin₁ isPin₂ (dKeep_hasPinCount D₁ isPin₁ hpf₁ hpc_p) hpc_q
        (dKeep_mem_gradeBy D₁ isPin₁ hg_p),
      shuffleD2_embed D₁ D₂ isPin₁ isPin₂ hpc_p (dKeep_hasPinCount D₂ isPin₂ hpf₂ hpc_q) hg_p,
      dKeep_dKeep D₁ isPin₁ hpf₁ xp, dKeep_dKeep D₂ isPin₂ hpf₂ xq]
  have hdP : ∑ k ∈ Finset.range (w.count false),
      shuffleD2 D₁ D₂ isPin₁ isPin₂ (embedShuffle2 isPin₁ isPin₂ (eraseNth false w k) (dDrop D₁ isPin₁ k xp) xq) =
      ∑ k ∈ Finset.range (w.count false),
        (embedShuffle2 isPin₁ isPin₂ (eraseNth false w k) (dKeep D₁ isPin₁ (dDrop D₁ isPin₁ k xp)) xq
        + ∑ j ∈ Finset.range (w.count false - 1),
            embedShuffle2 isPin₁ isPin₂ (eraseNth false (eraseNth false w k) j)
              (dDrop D₁ isPin₁ j (dDrop D₁ isPin₁ k xp)) xq
        + ((dp + 1).negOnePow : ℤ) • (
            embedShuffle2 isPin₁ isPin₂ (eraseNth false w k) (dDrop D₁ isPin₁ k xp) (dKeep D₂ isPin₂ xq)
            + ∑ j ∈ Finset.range (w.count true),
                embedShuffle2 isPin₁ isPin₂ (eraseNth true (eraseNth false w k) j)
                  (dDrop D₁ isPin₁ k xp) (dDrop D₂ isPin₂ j xq))) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [Finset.mem_range] at hk
      rw [shuffleD2_embed D₁ D₂ isPin₁ isPin₂
        (by rw [count_eraseNth_self false w k hk]; exact dDrop_hasPinCount D₁ isPin₁ hpf₁ hpc_p k)
        (by rw [count_eraseNth_ne (by decide) w k]; exact hpc_q)
        (dDrop_mem_gradeBy D₁ isPin₁ hg_p k),
        count_eraseNth_self false w k hk, count_eraseNth_ne (by decide) w k]
  have hdQ : ∑ k ∈ Finset.range (w.count true),
      shuffleD2 D₁ D₂ isPin₁ isPin₂ (embedShuffle2 isPin₁ isPin₂ (eraseNth true w k) xp (dDrop D₂ isPin₂ k xq)) =
      ∑ k ∈ Finset.range (w.count true),
        (embedShuffle2 isPin₁ isPin₂ (eraseNth true w k) (dKeep D₁ isPin₁ xp) (dDrop D₂ isPin₂ k xq)
        + ∑ j ∈ Finset.range (w.count false),
            embedShuffle2 isPin₁ isPin₂ (eraseNth false (eraseNth true w k) j)
              (dDrop D₁ isPin₁ j xp) (dDrop D₂ isPin₂ k xq)
        + (dp.negOnePow : ℤ) • (
            embedShuffle2 isPin₁ isPin₂ (eraseNth true w k) xp (dKeep D₂ isPin₂ (dDrop D₂ isPin₂ k xq))
            + ∑ j ∈ Finset.range (w.count true - 1),
                embedShuffle2 isPin₁ isPin₂ (eraseNth true (eraseNth true w k) j)
                  xp (dDrop D₂ isPin₂ j (dDrop D₂ isPin₂ k xq)))) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [Finset.mem_range] at hk
      rw [shuffleD2_embed D₁ D₂ isPin₁ isPin₂
        (by rw [count_eraseNth_ne (by decide) w k]; exact hpc_p)
        (by rw [count_eraseNth_self true w k hk]; exact dDrop_hasPinCount D₂ isPin₂ hpf₂ hpc_q k)
        hg_p,
        count_eraseNth_ne (by decide) w k, count_eraseNth_self true w k hk]
  rw [hdP, hdQ]
  simp only [map_zero, LinearMap.zero_apply, zero_add, Finset.sum_add_distrib, smul_add,
    Finset.smul_sum, sgn_smul_smul, sgn_add_one, neg_smul, Finset.sum_neg_distrib]
  -- Cancel pure-p (dKeep, dDrop) + (dDrop, dKeep)
  have hpk : ∑ k ∈ Finset.range (w.count false),
        embedShuffle2 isPin₁ isPin₂ (eraseNth false w k) (dDrop D₁ isPin₁ k (dKeep D₁ isPin₁ xp)) xq +
      ∑ k ∈ Finset.range (w.count false),
        embedShuffle2 isPin₁ isPin₂ (eraseNth false w k) (dKeep D₁ isPin₁ (dDrop D₁ isPin₁ k xp)) xq = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [← LinearMap.add_apply, ← map_add, dDrop_dKeep_add_dKeep_dDrop D₁ isPin₁ hpf₁,
        map_zero, LinearMap.zero_apply]
  -- Cancel pure-q (dKeep, dDrop) + (dDrop, dKeep)
  have hqk : ∑ k ∈ Finset.range (w.count true),
        embedShuffle2 isPin₁ isPin₂ (eraseNth true w k) xp (dDrop D₂ isPin₂ k (dKeep D₂ isPin₂ xq)) +
      ∑ k ∈ Finset.range (w.count true),
        embedShuffle2 isPin₁ isPin₂ (eraseNth true w k) xp (dKeep D₂ isPin₂ (dDrop D₂ isPin₂ k xq)) = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [← map_add, dDrop_dKeep_add_dKeep_dDrop D₂ isPin₂ hpf₂, map_zero]
  -- Cancel pure-p double dDrop
  have hpp : ∑ k ∈ Finset.range (w.count false), ∑ j ∈ Finset.range (w.count false - 1),
      embedShuffle2 isPin₁ isPin₂ (eraseNth false (eraseNth false w k) j)
        (dDrop D₁ isPin₁ j (dDrop D₁ isPin₁ k xp)) xq = 0 :=
    sum_range_pair_zero (w.count false) _ fun a b hab _ ↦ by
      rw [eraseNth_comm_same false w a b hab, ← LinearMap.add_apply, ← map_add,
        dDrop_dDrop_anti D₁ isPin₁ hpf₁ hab, map_zero, LinearMap.zero_apply]
  -- Cancel pure-q double dDrop
  have hqq : ∑ k ∈ Finset.range (w.count true), ∑ j ∈ Finset.range (w.count true - 1),
      embedShuffle2 isPin₁ isPin₂ (eraseNth true (eraseNth true w k) j)
        xp (dDrop D₂ isPin₂ j (dDrop D₂ isPin₂ k xq)) = 0 :=
    sum_range_pair_zero (w.count true) _ fun a b hab _ ↦ by
      rw [eraseNth_comm_same true w a b hab, ← map_add,
        dDrop_dDrop_anti D₂ isPin₂ hpf₂ hab, map_zero]
  -- Rewrite cross double dDrop sums to match
  have hcross : ∑ k ∈ Finset.range (w.count true), ∑ j ∈ Finset.range (w.count false),
        (dp.negOnePow : ℤ) • embedShuffle2 isPin₁ isPin₂ (eraseNth false (eraseNth true w k) j)
          (dDrop D₁ isPin₁ j xp) (dDrop D₂ isPin₂ k xq) =
      ∑ j ∈ Finset.range (w.count false), ∑ k ∈ Finset.range (w.count true),
        (dp.negOnePow : ℤ) • embedShuffle2 isPin₁ isPin₂ (eraseNth true (eraseNth false w j) k)
          (dDrop D₁ isPin₁ j xp) (dDrop D₂ isPin₂ k xq) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [eraseNth_comm_ne (by decide)]
  have hqq' : ∑ k ∈ Finset.range (w.count true),
      (dp.negOnePow : ℤ) • ∑ j ∈ Finset.range (w.count true - 1),
        (dp.negOnePow : ℤ) • embedShuffle2 isPin₁ isPin₂ (eraseNth true (eraseNth true w k) j)
          xp (dDrop D₂ isPin₂ j (dDrop D₂ isPin₂ k xq)) = 0 := by
    simp only [Finset.smul_sum, sgn_smul_smul]; exact hqq
  dsimp only [dp, xp, xq] at hpk hqk hpp hqq hcross ⊢
  simp only [sgn_smul_smul]
  rw [hpp, hqq, hcross, eq_neg_of_add_eq_zero_right hpk, eq_neg_of_add_eq_zero_right hqk]
  abel

/-- The quotient-free amalgamated free-product DG algebra `(D₁ ⊗ D₀) *_{D₀ ⊗ D₀} (D₀ ⊗ D₁)`. -/
def shuffleDGA2 (D₁ : QuiverDGData R (n := n₁)) (D₂ : QuiverDGData R (n := n₂)) (isPin₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → Bool) (isPin₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → Bool)
    (hpf₁ : ∀ {i j : Fin n₁} (e : Q₁.Hom i j), IsPinFree isPin₁ (D₁.boundary e)) (hpf₂ : ∀ {i j : Fin n₂} (e : Q₂.Hom i j), IsPinFree isPin₂ (D₂.boundary e)) :
    DifferentialGradedAlgebra.{0, 0} R where
  A := ShuffleIdx2 isPin₁ isPin₂ →₀ R
  ring := shuffleRing2 D₁ D₂ isPin₁ isPin₂
  isAlg := shuffleAlgebra2 D₁ D₂ isPin₁ isPin₂
  grading := shuffleGrading2 D₁ D₂ isPin₁ isPin₂
  gradedAlg := shuffleGradedAlgebra2 D₁ D₂ isPin₁ isPin₂
  d := shuffleD2 D₁ D₂ isPin₁ isPin₂
  d_comp_d := LinearMap.ext (shuffleD2_sq_zero D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂)
  d_mem := shuffleD2_mem D₁ D₂ isPin₁ isPin₂
  leibniz := shuffleD2_leibniz D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂

end ShuffleDGA2

/-! ## Section 5: Canonical inclusions and graded commutativity -/

section Inclusions2

variable {R : Type} [CommRing R] {n₁ n₂ : ℕ} [Q₁ : Quiver.{0} (Fin n₁)] [Q₂ : Quiver.{0} (Fin n₂)]
  (D₁ : QuiverDGData R (n := n₁)) (D₂ : QuiverDGData R (n := n₂))
  (isPin₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → Bool)
  (isPin₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → Bool)
  (hpf₁ : ∀ {i j : Fin n₁} (e : Q₁.Hom i j), IsPinFree isPin₁ (D₁.boundary e))
  (hpf₂ : ∀ {i j : Fin n₂} (e : Q₂.Hom i j), IsPinFree isPin₂ (D₂.boundary e))

/-- Left algebra inclusion `D₁.algebra.A →ₐ[R] shuffleDGA2.A`. -/
def shuffleInclL2Alg : pathAlgebra R (Fin n₁) →ₐ[R] (shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).A :=
  letI : Ring (ShuffleIdx2 isPin₁ isPin₂ →₀ R) := shuffleRing2 D₁ D₂ isPin₁ isPin₂
  letI : Algebra R (ShuffleIdx2 isPin₁ isPin₂ →₀ R) := shuffleAlgebra2 D₁ D₂ isPin₁ isPin₂
  pathLift R (B := (shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).A)
    (fun p ↦ embedShuffle2 isPin₁ isPin₂ (List.replicate (pinCount isPin₁ p.2.2) false) (ofPath p) 1)
    (fun {a b c} p q ↦ by
      change shuffleMulBil2 D₁ D₂ isPin₁ isPin₂ _ _ = _
      rw [shuffleMulBil2_embed D₁ D₂ isPin₁ isPin₂
        (by simpa [List.count_replicate] using HasPinCount.ofPath (R := R) (isPin := isPin₁) ⟨a, b, p⟩ rfl)
        (by simpa [List.count_replicate] using HasPinCount.one (R := R) isPin₂)
        (by simpa [List.count_replicate] using HasPinCount.ofPath (R := R) (isPin := isPin₁) ⟨c, a, q⟩ rfl)
        (by simpa [List.count_replicate] using HasPinCount.one (R := R) isPin₂)
        (SetLike.one_mem_graded _) (ofPath_mem_gradeBy D₁.degree ⟨c, a, q⟩)]
      simp only [zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul, mul_one,
        ofPath_mul_ofPath_of_comp, pinCount_comp, List.replicate_add])
    (fun {x y} hxy ↦ by
      change shuffleMulBil2 D₁ D₂ isPin₁ isPin₂ _ _ = 0
      rw [shuffleMulBil2_embed D₁ D₂ isPin₁ isPin₂
        (by simpa [List.count_replicate] using HasPinCount.ofPath (R := R) (isPin := isPin₁) x rfl)
        (by simpa [List.count_replicate] using HasPinCount.one (R := R) isPin₂)
        (by simpa [List.count_replicate] using HasPinCount.ofPath (R := R) (isPin := isPin₁) y rfl)
        (by simpa [List.count_replicate] using HasPinCount.one (R := R) isPin₂)
        (SetLike.one_mem_graded _) (ofPath_mem_gradeBy D₁.degree y),
        ofPath_mul_ofPath_of_not_composable hxy, map_zero, LinearMap.zero_apply, smul_zero])
    (by
      have hfin : Fintype.ofFinite (Fin n₁) = Fin.fintype n₁ := Subsingleton.elim _ _
      rw [hfin]
      change ∑ i : Fin n₁, embedShuffle2 isPin₁ isPin₂ (List.replicate (pinCount isPin₁ (Quiver.Path.nil (a := i))) false)
        (ofPath ⟨i, i, .nil⟩) 1 = shuffleOne2 R isPin₁ isPin₂
      simp only [pinCount_nil, List.replicate_zero, ← vertexIdempotent_eq_ofPath]
      rw [← LinearMap.sum_apply, ← map_sum, ← one_def, shuffleOne2_eq_embed])

/-- Left inclusion `D₁.algebra → shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂`, sending `ofPath p` to
`∑ j, single (replicate (pinCount p) false, p, nil j) 1`. -/
def shuffleInclL2 : D₁.algebra.Hom (shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂) where
  toAlgebraHom := shuffleInclL2Alg D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂
  map_grading := fun m x hx ↦ by
    change x ∈ gradeBy R D₁.degree m at hx
    rw [gradeBy_eq_span_image_basis] at hx
    refine Submodule.span_induction
      (p := fun u _ ↦ shuffleInclL2Alg D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ u ∈ shuffleGrading2 D₁ D₂ isPin₁ isPin₂ m)
      ?_ (by simp)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact add_mem h₁ h₂)
      (fun r _ _ h₁ ↦ by rw [map_smul]; exact Submodule.smul_mem _ r h₁) hx
    rintro _ ⟨p, hp, rfl⟩
    rw [coe_pathAlgebraBasis]
    change pathLift R (B := (shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).A) _ _ _ _ (ofPath p) ∈ shuffleGrading2 D₁ D₂ isPin₁ isPin₂ m
    rw [pathLift_ofPath]
    change p.2.2.addWeight D₁.degree = m at hp
    simpa [hp] using embedShuffle2_mem_shuffleGrading2 D₁ D₂ isPin₁ isPin₂
      (List.replicate (pinCount isPin₁ p.2.2) false) (ofPath_mem_gradeBy D₁.degree p)
      (SetLike.one_mem_graded _)
  map_d := fun x ↦ by
    have hg_hpc : ∀ (m : ℕ) (u : pathAlgebra R (Fin n₁)), HasPinCount isPin₁ m u →
        shuffleInclL2Alg D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ u = embedShuffle2 isPin₁ isPin₂ (List.replicate m false) u 1 :=
      fun m u hu ↦ hasPinCount_induction
        (fun v ↦ shuffleInclL2Alg D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ v = embedShuffle2 isPin₁ isPin₂ (List.replicate m false) v 1)
        (by simp)
        (fun a b ha hb ↦ by simp only [map_add, LinearMap.add_apply, ha, hb])
        (fun r a ha ↦ by simp only [map_smul, LinearMap.smul_apply, ha])
        (fun r hr ↦ by
          change pathLift R (B := (shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).A) _ _ _ _ (ofPath r) = _
          rw [pathLift_ofPath, hr]) hu
    change shuffleInclL2Alg D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ (liftDerivation R D₁.degree D₁.boundary x) =
      shuffleD2 D₁ D₂ isPin₁ isPin₂ (shuffleInclL2Alg D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ x)
    rw [pathAlgebra_eq_sum x]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun ⟨i, j, p⟩ _ ↦ ?_
    congr 1
    rw [← dKeep_add_sum_dDrop D₁ isPin₁ p, map_add, map_sum,
      hg_hpc _ _ (dKeep_hasPinCount D₁ isPin₁ hpf₁ (HasPinCount.ofPath ⟨i, j, p⟩ rfl)),
      hg_hpc _ _ (HasPinCount.ofPath ⟨i, j, p⟩ rfl),
      shuffleD2_embed D₁ D₂ isPin₁ isPin₂ (by simpa using HasPinCount.ofPath (R := R) (isPin := isPin₁) ⟨i, j, p⟩ rfl)
        (by simpa [List.count_replicate] using HasPinCount.one (R := R) isPin₂) (ofPath_mem_gradeBy D₁.degree ⟨i, j, p⟩)]
    simp only [dKeep_one, map_zero, LinearMap.zero_apply, List.count_replicate, beq_self_eq_true,
      ↓reduceIte, Bool.false_eq_true, Finset.range_zero, Finset.sum_empty, add_zero, smul_zero]
    have hsum : ∑ k ∈ Finset.range (pinCount isPin₁ p),
          shuffleInclL2Alg D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ (dDrop D₁ isPin₁ k (ofPath ⟨i, j, p⟩)) =
        ∑ k ∈ Finset.range (pinCount isPin₁ p),
          embedShuffle2 isPin₁ isPin₂ (eraseNth false (List.replicate (pinCount isPin₁ p) false) k)
            (dDrop D₁ isPin₁ k (ofPath ⟨i, j, p⟩)) 1 :=
      Finset.sum_congr rfl fun k hk ↦ by
        rw [Finset.mem_range] at hk
        rw [eraseNth_replicate false _ k hk]
        exact hg_hpc _ _ (dDrop_hasPinCount D₁ isPin₁ hpf₁
          (HasPinCount.ofPath (R := R) (isPin := isPin₁) ⟨i, j, p⟩ rfl) k)
    rw [hsum]
    simp [dDrop_one]

lemma shuffleInclL2_ofPath (p : TauCeti.Quiver.TotalPath (Fin n₁)) :
    (shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom (ofPath p) =
      embedShuffle2 isPin₁ isPin₂ (List.replicate (pinCount isPin₁ p.2.2) false) (ofPath p) 1 := by
  change pathLift R (B := (shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).A) _ _ _ _ (ofPath p) = _
  rw [pathLift_ofPath]

lemma shuffleInclL2_of_hasPinCount {m : ℕ} {x : pathAlgebra R (Fin n₁)}
    (hx : HasPinCount isPin₁ m x) :
    (shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom x =
      embedShuffle2 isPin₁ isPin₂ (List.replicate m false) x 1 :=
  hasPinCount_induction
    (fun v ↦ (shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom v =
      embedShuffle2 isPin₁ isPin₂ (List.replicate m false) v 1)
    (by simp)
    (fun a b ha hb ↦ by simp only [map_add, LinearMap.add_apply, ha, hb])
    (fun r a ha ↦ by simp only [map_smul, LinearMap.smul_apply, ha])
    (fun p hp ↦ by rw [shuffleInclL2_ofPath, hp]) hx

/-- Right algebra inclusion `D₁.algebra.A →ₐ[R] shuffleDGA2.A`. -/
def shuffleInclR2Alg : pathAlgebra R (Fin n₂) →ₐ[R] (shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).A :=
  letI : Ring (ShuffleIdx2 isPin₁ isPin₂ →₀ R) := shuffleRing2 D₁ D₂ isPin₁ isPin₂
  letI : Algebra R (ShuffleIdx2 isPin₁ isPin₂ →₀ R) := shuffleAlgebra2 D₁ D₂ isPin₁ isPin₂
  pathLift R (B := (shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).A)
    (fun q ↦ embedShuffle2 isPin₁ isPin₂ (List.replicate (pinCount isPin₂ q.2.2) true) 1 (ofPath q))
    (fun {a b c} p q ↦ by
      change shuffleMulBil2 D₁ D₂ isPin₁ isPin₂ _ _ = _
      rw [shuffleMulBil2_embed D₁ D₂ isPin₁ isPin₂
        (by simpa [List.count_replicate] using HasPinCount.one (R := R) isPin₁)
        (by simpa [List.count_replicate] using HasPinCount.ofPath (R := R) (isPin := isPin₂) ⟨a, b, p⟩ rfl)
        (by simpa [List.count_replicate] using HasPinCount.one (R := R) isPin₁)
        (by simpa [List.count_replicate] using HasPinCount.ofPath (R := R) (isPin := isPin₂) ⟨c, a, q⟩ rfl)
        (ofPath_mem_gradeBy D₂.degree ⟨a, b, p⟩) (SetLike.one_mem_graded _)]
      simp only [mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul, mul_one,
        ofPath_mul_ofPath_of_comp, pinCount_comp, List.replicate_add])
    (fun {x y} hxy ↦ by
      change shuffleMulBil2 D₁ D₂ isPin₁ isPin₂ _ _ = 0
      rw [shuffleMulBil2_embed D₁ D₂ isPin₁ isPin₂
        (by simpa [List.count_replicate] using HasPinCount.one (R := R) isPin₁)
        (by simpa [List.count_replicate] using HasPinCount.ofPath (R := R) (isPin := isPin₂) x rfl)
        (by simpa [List.count_replicate] using HasPinCount.one (R := R) isPin₁)
        (by simpa [List.count_replicate] using HasPinCount.ofPath (R := R) (isPin := isPin₂) y rfl)
        (ofPath_mem_gradeBy D₂.degree x) (SetLike.one_mem_graded _),
        ofPath_mul_ofPath_of_not_composable hxy, map_zero, smul_zero])
    (by
      have hfin : Fintype.ofFinite (Fin n₂) = Fin.fintype n₂ := Subsingleton.elim _ _
      rw [hfin]
      change ∑ j : Fin n₂, embedShuffle2 isPin₁ isPin₂ (List.replicate (pinCount isPin₂ (Quiver.Path.nil (a := j))) true)
        1 (ofPath ⟨j, j, .nil⟩) = shuffleOne2 R isPin₁ isPin₂
      simp only [pinCount_nil, List.replicate_zero, ← vertexIdempotent_eq_ofPath]
      rw [← map_sum, ← one_def, shuffleOne2_eq_embed])

/-- Right inclusion `D₂.algebra → shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂`, sending `ofPath q` to
`∑ i, single (replicate (pinCount q) true, nil i, q) 1`. -/
def shuffleInclR2 : D₂.algebra.Hom (shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂) where
  toAlgebraHom := shuffleInclR2Alg D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂
  map_grading := fun m x hx ↦ by
    change x ∈ gradeBy R D₂.degree m at hx
    rw [gradeBy_eq_span_image_basis] at hx
    refine Submodule.span_induction
      (p := fun u _ ↦ shuffleInclR2Alg D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ u ∈ shuffleGrading2 D₁ D₂ isPin₁ isPin₂ m)
      ?_ (by simp)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact add_mem h₁ h₂)
      (fun r _ _ h₁ ↦ by rw [map_smul]; exact Submodule.smul_mem _ r h₁) hx
    rintro _ ⟨q, hq, rfl⟩
    rw [coe_pathAlgebraBasis]
    change pathLift R (B := (shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).A) _ _ _ _ (ofPath q) ∈ shuffleGrading2 D₁ D₂ isPin₁ isPin₂ m
    rw [pathLift_ofPath]
    change q.2.2.addWeight D₂.degree = m at hq
    simpa [hq] using embedShuffle2_mem_shuffleGrading2 D₁ D₂ isPin₁ isPin₂
      (List.replicate (pinCount isPin₂ q.2.2) true) (SetLike.one_mem_graded _)
      (ofPath_mem_gradeBy D₂.degree q)
  map_d := fun x ↦ by
    have hg_hpc : ∀ (m : ℕ) (u : pathAlgebra R (Fin n₂)), HasPinCount isPin₂ m u →
        shuffleInclR2Alg D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ u = embedShuffle2 isPin₁ isPin₂ (List.replicate m true) 1 u :=
      fun m u hu ↦ hasPinCount_induction
        (fun v ↦ shuffleInclR2Alg D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ v = embedShuffle2 isPin₁ isPin₂ (List.replicate m true) 1 v)
        (by simp)
        (fun a b ha hb ↦ by simp only [map_add, ha, hb])
        (fun r a ha ↦ by simp only [map_smul, ha])
        (fun r hr ↦ by
          change pathLift R (B := (shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).A) _ _ _ _ (ofPath r) = _
          rw [pathLift_ofPath, hr]) hu
    change shuffleInclR2Alg D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ (liftDerivation R D₂.degree D₂.boundary x) =
      shuffleD2 D₁ D₂ isPin₁ isPin₂ (shuffleInclR2Alg D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ x)
    rw [pathAlgebra_eq_sum x]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun ⟨i, j, q⟩ _ ↦ ?_
    congr 1
    rw [← dKeep_add_sum_dDrop D₂ isPin₂ q, map_add, map_sum,
      hg_hpc _ _ (dKeep_hasPinCount D₂ isPin₂ hpf₂ (HasPinCount.ofPath ⟨i, j, q⟩ rfl)),
      hg_hpc _ _ (HasPinCount.ofPath ⟨i, j, q⟩ rfl),
      shuffleD2_embed D₁ D₂ isPin₁ isPin₂ (by simpa [List.count_replicate] using HasPinCount.one (R := R) isPin₁)
        (by simpa using HasPinCount.ofPath (R := R) (isPin := isPin₂) ⟨i, j, q⟩ rfl)
        (SetLike.one_mem_graded _)]
    simp only [dKeep_one, map_zero, LinearMap.zero_apply, List.count_replicate, beq_self_eq_true,
      ↓reduceIte, Bool.true_eq_false, Finset.range_zero, Finset.sum_empty, add_zero, zero_add,
      Int.negOnePow_zero, Units.val_one, one_zsmul]
    have hsum : ∑ k ∈ Finset.range (pinCount isPin₂ q),
          shuffleInclR2Alg D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ (dDrop D₂ isPin₂ k (ofPath ⟨i, j, q⟩)) =
        ∑ k ∈ Finset.range (pinCount isPin₂ q),
          embedShuffle2 isPin₁ isPin₂ (eraseNth true (List.replicate (pinCount isPin₂ q) true) k)
            1 (dDrop D₂ isPin₂ k (ofPath ⟨i, j, q⟩)) :=
      Finset.sum_congr rfl fun k hk ↦ by
        rw [Finset.mem_range] at hk
        rw [eraseNth_replicate true _ k hk]
        exact hg_hpc _ _ (dDrop_hasPinCount D₂ isPin₂ hpf₂
          (HasPinCount.ofPath (R := R) (isPin := isPin₂) ⟨i, j, q⟩ rfl) k)
    rw [hsum]
    simp [dDrop_one]

lemma shuffleInclR2_ofPath (q : TauCeti.Quiver.TotalPath (Fin n₂)) :
    (shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom (ofPath q) =
      embedShuffle2 isPin₁ isPin₂ (List.replicate (pinCount isPin₂ q.2.2) true) 1 (ofPath q) := by
  change pathLift R (B := (shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).A) _ _ _ _ (ofPath q) = _
  rw [pathLift_ofPath]

lemma shuffleInclR2_of_hasPinCount {m : ℕ} {y : pathAlgebra R (Fin n₂)}
    (hy : HasPinCount isPin₂ m y) :
    (shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom y =
      embedShuffle2 isPin₁ isPin₂ (List.replicate m true) 1 y :=
  hasPinCount_induction
    (fun v ↦ (shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom v =
      embedShuffle2 isPin₁ isPin₂ (List.replicate m true) 1 v)
    (by simp)
    (fun a b ha hb ↦ by simp only [map_add, ha, hb])
    (fun r a ha ↦ by simp only [map_smul, ha])
    (fun q hq ↦ by rw [shuffleInclR2_ofPath, hq]) hy

lemma shuffleInclL2_mul_inclR2_ofPath (p : TauCeti.Quiver.TotalPath (Fin n₁)) (q : TauCeti.Quiver.TotalPath (Fin n₂)) :
    (shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom (ofPath p) *
        (shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom (ofPath q) =
      embedShuffle2 isPin₁ isPin₂
        (List.replicate (pinCount isPin₁ p.2.2) false ++ List.replicate (pinCount isPin₂ q.2.2) true)
        (ofPath p) (ofPath q) := by
  rw [shuffleInclL2_ofPath, shuffleInclR2_ofPath]
  change shuffleMulBil2 D₁ D₂ isPin₁ isPin₂ _ _ = _
  rw [shuffleMulBil2_embed D₁ D₂ isPin₁ isPin₂
    (by simpa [List.count_replicate] using HasPinCount.ofPath (R := R) (isPin := isPin₁) p rfl)
    (by simpa [List.count_replicate] using HasPinCount.one (R := R) isPin₂)
    (by simpa [List.count_replicate] using HasPinCount.one (R := R) isPin₁)
    (by simpa [List.count_replicate] using HasPinCount.ofPath (R := R) (isPin := isPin₂) q rfl)
    (SetLike.one_mem_graded _) (SetLike.one_mem_graded _)]
  simp

lemma shuffleInclR2_mul_inclL2_ofPath (p : TauCeti.Quiver.TotalPath (Fin n₁)) (q : TauCeti.Quiver.TotalPath (Fin n₂)) :
    (shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom (ofPath q) *
        (shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom (ofPath p) =
      ((p.2.2.addWeight D₁.degree * q.2.2.addWeight D₂.degree).negOnePow : ℤ) •
        embedShuffle2 isPin₁ isPin₂
          (List.replicate (pinCount isPin₂ q.2.2) true ++ List.replicate (pinCount isPin₁ p.2.2) false)
          (ofPath p) (ofPath q) := by
  rw [shuffleInclR2_ofPath, shuffleInclL2_ofPath]
  change shuffleMulBil2 D₁ D₂ isPin₁ isPin₂ _ _ = _
  rw [shuffleMulBil2_embed D₁ D₂ isPin₁ isPin₂
    (by simpa [List.count_replicate] using HasPinCount.one (R := R) isPin₁)
    (by simpa [List.count_replicate] using HasPinCount.ofPath (R := R) (isPin := isPin₂) q rfl)
    (by simpa [List.count_replicate] using HasPinCount.ofPath (R := R) (isPin := isPin₁) p rfl)
    (by simpa [List.count_replicate] using HasPinCount.one (R := R) isPin₂)
    (ofPath_mem_gradeBy D₂.degree q) (ofPath_mem_gradeBy D₁.degree p)]
  simp [mul_comm]

lemma shuffleInclL2_idem_mul_inclR2_idem (i : Fin n₁) (j : Fin n₂) :
    (shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom (vertexIdempotent R i) *
        (shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom (vertexIdempotent R j) =
      Finsupp.single (shuffleNil2 isPin₁ isPin₂ i j) 1 := by
  rw [vertexIdempotent_eq_ofPath, vertexIdempotent_eq_ofPath, shuffleInclL2_mul_inclR2_ofPath]
  simp only [pinCount_nil, List.replicate_zero, List.append_nil]
  rw [embedShuffle2_ofPath [] _ _ ⟨rfl, rfl⟩]; rfl

lemma shuffleInclL2_comm_R2_ofPath (p : TauCeti.Quiver.TotalPath (Fin n₁)) (q : TauCeti.Quiver.TotalPath (Fin n₂))
    (hpq : pinCount isPin₁ p.2.2 = 0 ∨ pinCount isPin₂ q.2.2 = 0) :
    (shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom (ofPath q) *
        (shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom (ofPath p) =
      ((p.2.2.addWeight D₁.degree * q.2.2.addWeight D₂.degree).negOnePow : ℤ) •
        ((shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom (ofPath p) *
          (shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom (ofPath q)) := by
  rw [shuffleInclR2_mul_inclL2_ofPath, shuffleInclL2_mul_inclR2_ofPath]
  rcases hpq with hp | hq
  · rw [hp, List.replicate_zero, List.nil_append, List.append_nil]
  · rw [hq, List.replicate_zero, List.nil_append, List.append_nil]

/-- `shuffleInclL2` and `shuffleInclR2` graded-commute on homogeneous elements whenever either factor
is pin-free. -/
lemma shuffleInclL2_comm_R2 {dx dy : ℤ} {x : pathAlgebra R (Fin n₁)} {y : pathAlgebra R (Fin n₂)}
    (hx : x ∈ gradeBy R D₁.degree dx) (hy : y ∈ gradeBy R D₂.degree dy)
    (hpf : IsPinFree isPin₁ x ∨ IsPinFree isPin₂ y) :
    (shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom y *
        (shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom x =
      ((dx * dy).negOnePow : ℤ) •
        ((shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom x *
          (shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom y) := by
  rw [mem_gradeBy_iff] at hx hy
  rw [pathAlgebra_eq_sum x, pathAlgebra_eq_sum y, map_sum, map_sum, Finset.sum_mul, Finset.sum_mul,
    Finset.smul_sum]
  simp_rw [Finset.mul_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  simp only [map_smul, smul_mul_assoc, mul_smul_comm]
  conv_rhs =>
    rw [smul_comm ((dx * dy).negOnePow : ℤ) ((pathAlgebraBasis R (Fin n₂)).repr y q),
        smul_comm ((dx * dy).negOnePow : ℤ) ((pathAlgebraBasis R (Fin n₁)).repr x p),
        smul_comm ((pathAlgebraBasis R (Fin n₂)).repr y q) ((pathAlgebraBasis R (Fin n₁)).repr x p)]
  congr 1; congr 1
  rw [← hx p hp, ← hy q hq]
  exact shuffleInclL2_comm_R2_ofPath D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ p q (hpf.imp (fun h ↦ h p hp) (fun h ↦ h q hq))

end Inclusions2

/-! ## Section 6: Universal property and uniqueness -/


section Universal2

variable {R : Type} [CommRing R] {n₁ n₂ : ℕ} [Q₁ : Quiver.{0} (Fin n₁)] [Q₂ : Quiver.{0} (Fin n₂)]
  (D₁ : QuiverDGData R (n := n₁)) (D₂ : QuiverDGData R (n := n₂))
  (isPin₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → Bool)
  (isPin₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → Bool)

/-- Recursive evaluation of a shuffle basis triple `(w, p, q)` into a target DGA `E`. -/
def evalShuffle2 {E : DifferentialGradedAlgebra.{0, 0} R} (f₁ : D₁.algebra.Hom E) (f₂ : D₂.algebra.Hom E) :
    ∀ (w : List Bool) (p : TauCeti.Quiver.TotalPath (Fin n₁)) (q : TauCeti.Quiver.TotalPath (Fin n₂)),
      pinCount isPin₁ p.2.2 = w.count false → pinCount isPin₂ q.2.2 = w.count true → E.A
  | [], p, q, _, _ => f₁.toAlgebraHom (ofPath p) * f₂.toAlgebraHom (ofPath q)
  | false :: w', ⟨i, j, p⟩, q, hp, hq =>
    let s := splitFirstPin isPin₁ p (by simp only [List.count_cons_self] at hp; omega)
    f₁.toAlgebraHom (ofPath ⟨s.mid₂, j, s.pref⟩ * ofArrow s.arrow) *
      evalShuffle2 f₁ f₂ w' ⟨i, s.mid₁, s.rest⟩ q
        (by have h1 := s.pinCount_eq; simp only [List.count_cons_self] at hp; dsimp only; omega)
        (by simp only [List.count_cons_of_ne (by decide : false ≠ true)] at hq; exact hq)
  | true :: w', p, ⟨k, l, q⟩, hp, hq =>
    let s := splitFirstPin isPin₂ q (by simp only [List.count_cons_self] at hq; omega)
    ((p.2.2.addWeight D₁.degree * (s.pref.addWeight D₂.degree + D₂.degree s.arrow)).negOnePow : ℤ) •
      (f₂.toAlgebraHom (ofPath ⟨s.mid₂, l, s.pref⟩ * ofArrow s.arrow) *
        evalShuffle2 f₁ f₂ w' p ⟨k, s.mid₁, s.rest⟩
          (by simp only [List.count_cons_of_ne (by decide : true ≠ false)] at hp; exact hp)
          (by have h1 := s.pinCount_eq; simp only [List.count_cons_self] at hq; dsimp only; omega))

private lemma evalShuffle2_cons_false {E : DifferentialGradedAlgebra.{0, 0} R}
    (f₁ : D₁.algebra.Hom E) (f₂ : D₂.algebra.Hom E) (w' : List Bool) {i j₁ j₂ l : Fin n₁}
    (pref : Quiver.Path j₂ l) (a : Q₁.Hom j₁ j₂) (rest : Quiver.Path i j₁)
    (q : TauCeti.Quiver.TotalPath (Fin n₂))
    (hpref : pinCount isPin₁ pref = 0) (ha : isPin₁ a = true)
    (hrest : pinCount isPin₁ rest = w'.count false) (hq : pinCount isPin₂ q.2.2 = w'.count true)
    (hp : pinCount isPin₁ ((rest.cons a).comp pref) = (false :: w').count false)
    (hq' : pinCount isPin₂ q.2.2 = (false :: w').count true) :
    evalShuffle2 D₁ D₂ isPin₁ isPin₂ f₁ f₂ (false :: w') ⟨i, l, (rest.cons a).comp pref⟩ q hp hq' =
      f₁.toAlgebraHom (ofPath ⟨j₂, l, pref⟩ * ofArrow a) *
        evalShuffle2 D₁ D₂ isPin₁ isPin₂ f₁ f₂ w' ⟨i, j₁, rest⟩ q hrest hq := by
  dsimp only [evalShuffle2]
  set s := splitFirstPin isPin₁ ((rest.cons a).comp pref) (by simp at hp; omega)
  obtain ⟨h1, h2⟩ := firstPinSplit_unique (R := R) s.pref s.arrow s.rest pref a rest
    s.hpref s.hpin hpref ha s.heq
  rw [h1]
  congr 1
  have hev : ∀ {u v : TauCeti.Quiver.TotalPath (Fin n₁)} (h : u = v) hu hv hu' hv',
      evalShuffle2 D₁ D₂ isPin₁ isPin₂ f₁ f₂ w' u q hu hu' = evalShuffle2 D₁ D₂ isPin₁ isPin₂ f₁ f₂ w' v q hv hv' := by
    rintro _ _ rfl _ _ _ _; rfl
  exact hev h2 _ _ _ _

private lemma evalShuffle2_cons_true {E : DifferentialGradedAlgebra.{0, 0} R}
    (f₁ : D₁.algebra.Hom E) (f₂ : D₂.algebra.Hom E) (w' : List Bool) (p : TauCeti.Quiver.TotalPath (Fin n₁))
    {i j₁ j₂ l : Fin n₂}
    (pref : Quiver.Path j₂ l) (a : Q₂.Hom j₁ j₂) (rest : Quiver.Path i j₁)
    (hpref : pinCount isPin₂ pref = 0) (ha : isPin₂ a = true)
    (hp : pinCount isPin₁ p.2.2 = w'.count false) (hrest : pinCount isPin₂ rest = w'.count true)
    (hp' : pinCount isPin₁ p.2.2 = (true :: w').count false)
    (hq : pinCount isPin₂ ((rest.cons a).comp pref) = (true :: w').count true) :
    evalShuffle2 D₁ D₂ isPin₁ isPin₂ f₁ f₂ (true :: w') p ⟨i, l, (rest.cons a).comp pref⟩ hp' hq =
      ((p.2.2.addWeight D₁.degree * (pref.addWeight D₂.degree + D₂.degree a)).negOnePow : ℤ) •
        (f₂.toAlgebraHom (ofPath ⟨j₂, l, pref⟩ * ofArrow a) *
          evalShuffle2 D₁ D₂ isPin₁ isPin₂ f₁ f₂ w' p ⟨i, j₁, rest⟩ hp hrest) := by
  dsimp only [evalShuffle2]
  set s := splitFirstPin isPin₂ ((rest.cons a).comp pref) (by simp at hq; omega)
  obtain ⟨h1, h2⟩ := firstPinSplit_unique (R := R) s.pref s.arrow s.rest pref a rest
    s.hpref s.hpin hpref ha s.heq
  have hwt : s.pref.addWeight D₂.degree + D₂.degree s.arrow = pref.addWeight D₂.degree + D₂.degree a := by
    have hs1 := s.addWeight_eq D₂.degree
    rw [Quiver.Path.addWeight_comp, Quiver.Path.addWeight_cons] at hs1
    have hrest_wt : s.rest.addWeight D₂.degree = rest.addWeight D₂.degree := by
      have := congrArg (fun t : TauCeti.Quiver.TotalPath (Fin n₂) ↦ t.2.2.addWeight D₂.degree) h2
      exact this
    omega
  rw [h1, hwt]
  congr 1; congr 1
  have hev : ∀ {u v : TauCeti.Quiver.TotalPath (Fin n₂)} (h : u = v) hu hv hu' hv',
      evalShuffle2 D₁ D₂ isPin₁ isPin₂ f₁ f₂ w' p u hu' hu = evalShuffle2 D₁ D₂ isPin₁ isPin₂ f₁ f₂ w' p v hv' hv := by
    rintro _ _ rfl _ _ _ _; rfl
  exact hev h2 _ _ _ _

/-- Underlying `R`-linear map of `shuffleLiftPair2`. -/
def shuffleLiftLin2 {E : DifferentialGradedAlgebra.{0, 0} R} (f₁ : D₁.algebra.Hom E) (f₂ : D₂.algebra.Hom E) :
    (ShuffleIdx2 isPin₁ isPin₂ →₀ R) →ₗ[R] E.A :=
  (Finsupp.basisSingleOne : Module.Basis (ShuffleIdx2 isPin₁ isPin₂) R _).constr R fun s ↦
    evalShuffle2 D₁ D₂ isPin₁ isPin₂ f₁ f₂ s.1.1 s.1.2.1 s.1.2.2 s.2.1 s.2.2

lemma shuffleLiftLin2_single {E : DifferentialGradedAlgebra.{0, 0} R} (f₁ : D₁.algebra.Hom E) (f₂ : D₂.algebra.Hom E)
    (s : ShuffleIdx2 isPin₁ isPin₂) :
    shuffleLiftLin2 D₁ D₂ isPin₁ isPin₂ f₁ f₂ (Finsupp.single s 1) =
      evalShuffle2 D₁ D₂ isPin₁ isPin₂ f₁ f₂ s.1.1 s.1.2.1 s.1.2.2 s.2.1 s.2.2 := by
  dsimp only [shuffleLiftLin2]
  rw [show Finsupp.single s (1 : R) = Finsupp.basisSingleOne s from rfl,
      Module.Basis.constr_basis]

lemma shuffleLiftLin2_embed_ofPath {E : DifferentialGradedAlgebra.{0, 0} R} (f₁ : D₁.algebra.Hom E) (f₂ : D₂.algebra.Hom E)
    (w : List Bool) (p : TauCeti.Quiver.TotalPath (Fin n₁)) (q : TauCeti.Quiver.TotalPath (Fin n₂))
    (hp : pinCount isPin₁ p.2.2 = w.count false) (hq : pinCount isPin₂ q.2.2 = w.count true) :
    shuffleLiftLin2 D₁ D₂ isPin₁ isPin₂ f₁ f₂ (embedShuffle2 isPin₁ isPin₂ w (ofPath p) (ofPath q)) =
      evalShuffle2 D₁ D₂ isPin₁ isPin₂ f₁ f₂ w p q hp hq := by
  rw [embedShuffle2_ofPath w p q ⟨hp, hq⟩, shuffleLiftLin2_single]

private lemma evalShuffle2_left_mul_pinFree_L {E : DifferentialGradedAlgebra.{0, 0} R}
    (f₁ : D₁.algebra.Hom E) (f₂ : D₂.algebra.Hom E)
    (hcomm : ∀ (p : TauCeti.Quiver.TotalPath (Fin n₁)) (q : TauCeti.Quiver.TotalPath (Fin n₂)),
      pinCount isPin₁ p.2.2 = 0 ∨ pinCount isPin₂ q.2.2 = 0 →
      f₂.toAlgebraHom (ofPath q) * f₁.toAlgebraHom (ofPath p) =
        ((p.2.2.addWeight D₁.degree * q.2.2.addWeight D₂.degree).negOnePow : ℤ) •
          (f₁.toAlgebraHom (ofPath p) * f₂.toAlgebraHom (ofPath q))) :
    ∀ (w : List Bool) (p₁ p₂ : TauCeti.Quiver.TotalPath (Fin n₁)) (q : TauCeti.Quiver.TotalPath (Fin n₂))
      (_ : pinCount isPin₁ p₁.2.2 = 0)
      (hp₂ : pinCount isPin₁ p₂.2.2 = w.count false) (hq : pinCount isPin₂ q.2.2 = w.count true),
      f₁.toAlgebraHom (ofPath p₁) * evalShuffle2 D₁ D₂ isPin₁ isPin₂ f₁ f₂ w p₂ q hp₂ hq =
        shuffleLiftLin2 D₁ D₂ isPin₁ isPin₂ f₁ f₂ (embedShuffle2 isPin₁ isPin₂ w (ofPath p₁ * ofPath p₂) (ofPath q))
  | [], ⟨i₁, j₁, p₁⟩, ⟨i₂, j₂, p₂⟩, q, hp₁, hp₂, hq => by
    simp only [evalShuffle2, ← mul_assoc, ← map_mul]
    by_cases h : j₂ = i₁
    · subst h
      rw [ofPath_mul_ofPath_of_comp,
        shuffleLiftLin2_embed_ofPath D₁ D₂ isPin₁ isPin₂ f₁ f₂ [] _ _ (by rw [pinCount_comp, hp₁, hp₂, Nat.zero_add]) hq]
      rfl
    · rw [ofPath_mul_ofPath_of_not_composable h, map_zero, zero_mul, map_zero, LinearMap.zero_apply,
        map_zero]
  | false :: w', ⟨i₁, j₁, p₁⟩, ⟨i₂, j₂, p₂⟩, q, hp₁, hp₂, hq => by
    dsimp only [evalShuffle2]
    set s := splitFirstPin isPin₁ p₂ (by simp only [List.count_cons_self] at hp₂; omega)
    rw [← mul_assoc, ← map_mul, ← mul_assoc]
    by_cases h : j₂ = i₁
    · subst h
      rw [ofPath_mul_ofPath_of_comp, ofPath_mul_ofPath_of_comp,
        show p₂.comp p₁ = (s.rest.cons s.arrow).comp (s.pref.comp p₁) by
          rw [← Quiver.Path.comp_assoc, s.heq]]
      rw [shuffleLiftLin2_embed_ofPath D₁ D₂ isPin₁ isPin₂ f₁ f₂ (false :: w') _ q
        (by rw [pinCount_comp, pinCount_comp, hp₁, s.hpref, pinCount_cons, s.hpin]
            have := s.pinCount_eq; simp at hp₂ ⊢; omega) hq]
      exact (evalShuffle2_cons_false D₁ D₂ isPin₁ isPin₂ f₁ f₂ w' (s.pref.comp p₁) s.arrow s.rest q
        (by rw [pinCount_comp, hp₁, s.hpref]) s.hpin _ _ _ _).symm
    · rw [ofPath_mul_ofPath_of_not_composable h, ofPath_mul_ofPath_of_not_composable h]
      simp
  | true :: w', ⟨i₁, j₁, p₁⟩, ⟨i₂, j₂, p₂⟩, ⟨k, l, q⟩, hp₁, hp₂, hq => by
    dsimp only [evalShuffle2]
    set s := splitFirstPin isPin₂ q (by simp at hq; omega)
    rw [mul_smul_comm, ← mul_assoc]
    have hq_head : (ofPath ⟨s.mid₂, l, s.pref⟩ * ofArrow s.arrow : pathAlgebra R (Fin n₂)) =
        ofPath ⟨s.mid₁, l, s.arrow.toPath.comp s.pref⟩ := by
      rw [ofArrow_eq_ofPath, ofPath_mul_ofPath_of_comp]
    have hc := hcomm ⟨i₁, j₁, p₁⟩ ⟨s.mid₁, l, s.arrow.toPath.comp s.pref⟩ (Or.inl hp₁)
    rw [← hq_head] at hc
    rw [Quiver.Path.addWeight_comp, Quiver.Hom.toPath, Quiver.Path.addWeight_cons,
      Quiver.Path.addWeight_nil, zero_add, add_comm] at hc
    have hc' : f₁.toAlgebraHom (ofPath ⟨i₁, j₁, p₁⟩) *
          f₂.toAlgebraHom (ofPath ⟨s.mid₂, l, s.pref⟩ * ofArrow s.arrow) =
        ((p₁.addWeight D₁.degree * (s.pref.addWeight D₂.degree + D₂.degree s.arrow)).negOnePow : ℤ) •
          (f₂.toAlgebraHom (ofPath ⟨s.mid₂, l, s.pref⟩ * ofArrow s.arrow) *
            f₁.toAlgebraHom (ofPath ⟨i₁, j₁, p₁⟩)) := by
      rw [hc, sgn_smul_smul]
    rw [hc', smul_mul_assoc, smul_smul, mul_assoc,
      evalShuffle2_left_mul_pinFree_L f₁ f₂ hcomm w' ⟨i₁, j₁, p₁⟩ ⟨i₂, j₂, p₂⟩
        ⟨k, s.mid₁, s.rest⟩ hp₁ (by simpa using hp₂)
        (by have := s.pinCount_eq; simp only [List.count_cons_self] at hq; dsimp only; omega)]
    by_cases h : j₂ = i₁
    · subst h
      rw [ofPath_mul_ofPath_of_comp,
        shuffleLiftLin2_embed_ofPath D₁ D₂ isPin₁ isPin₂ f₁ f₂ w' _ _ (by rw [pinCount_comp, hp₁]; simpa using hp₂) _,
        shuffleLiftLin2_embed_ofPath D₁ D₂ isPin₁ isPin₂ f₁ f₂ (true :: w') _ _ (by rw [pinCount_comp, hp₁, Nat.zero_add, hp₂]) hq]
      dsimp only [evalShuffle2]
      rw [Quiver.Path.addWeight_comp, add_mul, ← sgn_add, add_comm]
    · rw [ofPath_mul_ofPath_of_not_composable h]
      simp

private lemma evalShuffle2_left_mul_pinFree_R {E : DifferentialGradedAlgebra.{0, 0} R}
    (f₁ : D₁.algebra.Hom E) (f₂ : D₂.algebra.Hom E)
    (hcomm : ∀ (p : TauCeti.Quiver.TotalPath (Fin n₁)) (q : TauCeti.Quiver.TotalPath (Fin n₂)),
      pinCount isPin₁ p.2.2 = 0 ∨ pinCount isPin₂ q.2.2 = 0 →
      f₂.toAlgebraHom (ofPath q) * f₁.toAlgebraHom (ofPath p) =
        ((p.2.2.addWeight D₁.degree * q.2.2.addWeight D₂.degree).negOnePow : ℤ) •
          (f₁.toAlgebraHom (ofPath p) * f₂.toAlgebraHom (ofPath q))) :
    ∀ (w : List Bool) (p : TauCeti.Quiver.TotalPath (Fin n₁)) (q₁ q₂ : TauCeti.Quiver.TotalPath (Fin n₂))
      (_ : pinCount isPin₂ q₁.2.2 = 0)
      (hp : pinCount isPin₁ p.2.2 = w.count false) (hq₂ : pinCount isPin₂ q₂.2.2 = w.count true),
      f₂.toAlgebraHom (ofPath q₁) * evalShuffle2 D₁ D₂ isPin₁ isPin₂ f₁ f₂ w p q₂ hp hq₂ =
        ((p.2.2.addWeight D₁.degree * q₁.2.2.addWeight D₂.degree).negOnePow : ℤ) •
          shuffleLiftLin2 D₁ D₂ isPin₁ isPin₂ f₁ f₂ (embedShuffle2 isPin₁ isPin₂ w (ofPath p) (ofPath q₁ * ofPath q₂))
  | [], p, ⟨i₁, j₁, q₁⟩, ⟨i₂, j₂, q₂⟩, hq₁, hp, hq₂ => by
    dsimp only [evalShuffle2]
    rw [← mul_assoc, hcomm p ⟨i₁, j₁, q₁⟩ (Or.inr hq₁), smul_mul_assoc, mul_assoc, ← map_mul]
    congr 1
    by_cases h : j₂ = i₁
    · subst h
      rw [ofPath_mul_ofPath_of_comp,
        shuffleLiftLin2_embed_ofPath D₁ D₂ isPin₁ isPin₂ f₁ f₂ [] p _ hp (by rw [pinCount_comp, hq₁, hq₂, Nat.zero_add])]
      rfl
    · rw [ofPath_mul_ofPath_of_not_composable h]
      simp
  | false :: w', ⟨i, j, p⟩, q₁, q₂, hq₁, hp, hq₂ => by
    dsimp only [evalShuffle2]
    set s := splitFirstPin isPin₁ p (by simp at hp; omega)
    rw [← mul_assoc]
    have hp_head : (ofPath ⟨s.mid₂, j, s.pref⟩ * ofArrow s.arrow : pathAlgebra R (Fin n₁)) =
        ofPath ⟨s.mid₁, j, s.arrow.toPath.comp s.pref⟩ := by
      rw [ofArrow_eq_ofPath, ofPath_mul_ofPath_of_comp]
    have hc := hcomm ⟨s.mid₁, j, s.arrow.toPath.comp s.pref⟩ q₁ (Or.inr hq₁)
    rw [← hp_head, Quiver.Path.addWeight_comp, Quiver.Hom.toPath, Quiver.Path.addWeight_cons,
      Quiver.Path.addWeight_nil, zero_add, add_comm] at hc
    rw [hc, smul_mul_assoc, mul_assoc,
      evalShuffle2_left_mul_pinFree_R f₁ f₂ hcomm w' ⟨i, s.mid₁, s.rest⟩ q₁ q₂ hq₁
        (by have := s.pinCount_eq; simp only [List.count_cons_self] at hp; dsimp only; omega) (by simpa using hq₂),
      mul_smul_comm, smul_smul]
    rcases q₁ with ⟨i₁, j₁, q₁⟩
    rcases q₂ with ⟨i₂, j₂, q₂⟩
    by_cases h : j₂ = i₁
    · subst h
      rw [ofPath_mul_ofPath_of_comp,
        shuffleLiftLin2_embed_ofPath D₁ D₂ isPin₁ isPin₂ f₁ f₂ w' _ _ _ (by rw [pinCount_comp, hq₁]; simpa using hq₂),
        shuffleLiftLin2_embed_ofPath D₁ D₂ isPin₁ isPin₂ f₁ f₂ (false :: w') _ _ hp (by rw [pinCount_comp, hq₁, hq₂, Nat.zero_add])]
      dsimp only [evalShuffle2]
      rw [← sgn_add, ← add_mul, ← s.addWeight_eq D₁.degree]
    · rw [ofPath_mul_ofPath_of_not_composable h]
      simp
  | true :: w', p, ⟨i₁, j₁, q₁⟩, ⟨i₂, j₂, q₂⟩, hq₁, hp, hq₂ => by
    dsimp only [evalShuffle2]
    set s := splitFirstPin isPin₂ q₂ (by simp at hq₂; omega)
    rw [mul_smul_comm, ← mul_assoc, ← map_mul, ← mul_assoc]
    by_cases h : j₂ = i₁
    · subst h
      rw [ofPath_mul_ofPath_of_comp, ofPath_mul_ofPath_of_comp,
        show q₂.comp q₁ = (s.rest.cons s.arrow).comp (s.pref.comp q₁) by
          rw [← Quiver.Path.comp_assoc, s.heq],
        shuffleLiftLin2_embed_ofPath D₁ D₂ isPin₁ isPin₂ f₁ f₂ (true :: w') p _ hp
          (by rw [pinCount_comp, pinCount_comp, hq₁, s.hpref, pinCount_cons, s.hpin]
              have := s.pinCount_eq; simp at hq₂ ⊢; omega),
        evalShuffle2_cons_true D₁ D₂ isPin₁ isPin₂ f₁ f₂ w' p (s.pref.comp q₁) s.arrow s.rest
          (by rw [pinCount_comp, hq₁, s.hpref]) s.hpin
          (by simpa using hp) (by have := s.pinCount_eq; simp only [List.count_cons_self] at hq₂; omega)
          hp (by rw [pinCount_comp, pinCount_comp, hq₁, s.hpref, pinCount_cons, s.hpin]
                 have h1 := s.pinCount_eq
                 simp only [List.count_cons_self] at hq₂
                 simp only [List.count_cons_self, ↓reduceIte, Nat.zero_add]
                 omega),
        smul_smul, Quiver.Path.addWeight_comp, ← sgn_add]
      congr 1
      exact sgn_eq_of_even_sub ⟨-(p.2.2.addWeight D₁.degree * q₁.addWeight D₂.degree), by dsimp only [s]; ring⟩
    · rw [ofPath_mul_ofPath_of_not_composable h, ofPath_mul_ofPath_of_not_composable h]
      simp

private lemma evalShuffle2_left_mul_pinFree_L_lin {E : DifferentialGradedAlgebra.{0, 0} R}
    (f₁ : D₁.algebra.Hom E) (f₂ : D₂.algebra.Hom E)
    (hcomm : ∀ (p : TauCeti.Quiver.TotalPath (Fin n₁)) (q : TauCeti.Quiver.TotalPath (Fin n₂)),
      pinCount isPin₁ p.2.2 = 0 ∨ pinCount isPin₂ q.2.2 = 0 →
      f₂.toAlgebraHom (ofPath q) * f₁.toAlgebraHom (ofPath p) =
        ((p.2.2.addWeight D₁.degree * q.2.2.addWeight D₂.degree).negOnePow : ℤ) •
          (f₁.toAlgebraHom (ofPath p) * f₂.toAlgebraHom (ofPath q)))
    (w : List Bool) {x₁ x₂ : pathAlgebra R (Fin n₁)} {y : pathAlgebra R (Fin n₂)}
    (hx₁ : IsPinFree isPin₁ x₁) (hx₂ : HasPinCount isPin₁ (w.count false) x₂)
    (hy : HasPinCount isPin₂ (w.count true) y) :
    f₁.toAlgebraHom x₁ * shuffleLiftLin2 D₁ D₂ isPin₁ isPin₂ f₁ f₂ (embedShuffle2 isPin₁ isPin₂ w x₂ y) =
      shuffleLiftLin2 D₁ D₂ isPin₁ isPin₂ f₁ f₂ (embedShuffle2 isPin₁ isPin₂ w (x₁ * x₂) y) := by
  refine hasPinCount_induction (fun u ↦
      f₁.toAlgebraHom u * shuffleLiftLin2 D₁ D₂ isPin₁ isPin₂ f₁ f₂ (embedShuffle2 isPin₁ isPin₂ w x₂ y) =
        shuffleLiftLin2 D₁ D₂ isPin₁ isPin₂ f₁ f₂ (embedShuffle2 isPin₁ isPin₂ w (u * x₂) y)) (by simp)
    (fun a b ha hb ↦ by simp only [map_add, add_mul, LinearMap.add_apply, ha, hb])
    (fun r a ha ↦ by simp only [map_smul, smul_mul_assoc, LinearMap.smul_apply, ha]) ?_ hx₁
  intro p₁ hp₁
  refine hasPinCount_induction (fun u ↦
      f₁.toAlgebraHom (ofPath p₁) * shuffleLiftLin2 D₁ D₂ isPin₁ isPin₂ f₁ f₂ (embedShuffle2 isPin₁ isPin₂ w u y) =
        shuffleLiftLin2 D₁ D₂ isPin₁ isPin₂ f₁ f₂ (embedShuffle2 isPin₁ isPin₂ w (ofPath p₁ * u) y)) (by simp)
    (fun a b ha hb ↦ by simp only [map_add, mul_add, LinearMap.add_apply, ha, hb])
    (fun r a ha ↦ by simp only [map_smul, mul_smul_comm, LinearMap.smul_apply, ha]) ?_ hx₂
  intro p₂ hp₂
  refine hasPinCount_induction (fun u ↦
      f₁.toAlgebraHom (ofPath p₁) *
          shuffleLiftLin2 D₁ D₂ isPin₁ isPin₂ f₁ f₂ (embedShuffle2 isPin₁ isPin₂ w (ofPath p₂) u) =
        shuffleLiftLin2 D₁ D₂ isPin₁ isPin₂ f₁ f₂ (embedShuffle2 isPin₁ isPin₂ w (ofPath p₁ * ofPath p₂) u)) (by simp)
    (fun a b ha hb ↦ by simp only [map_add, mul_add, ha, hb])
    (fun r a ha ↦ by simp only [map_smul, mul_smul_comm, ha]) ?_ hy
  intro q hq
  rw [shuffleLiftLin2_embed_ofPath D₁ D₂ isPin₁ isPin₂ f₁ f₂ w p₂ q hp₂ hq]
  exact evalShuffle2_left_mul_pinFree_L D₁ D₂ isPin₁ isPin₂ f₁ f₂ hcomm w p₁ p₂ q hp₁ hp₂ hq

private lemma evalShuffle2_left_mul_pinFree_R_lin {E : DifferentialGradedAlgebra.{0, 0} R}
    (f₁ : D₁.algebra.Hom E) (f₂ : D₂.algebra.Hom E)
    (hcomm : ∀ (p : TauCeti.Quiver.TotalPath (Fin n₁)) (q : TauCeti.Quiver.TotalPath (Fin n₂)),
      pinCount isPin₁ p.2.2 = 0 ∨ pinCount isPin₂ q.2.2 = 0 →
      f₂.toAlgebraHom (ofPath q) * f₁.toAlgebraHom (ofPath p) =
        ((p.2.2.addWeight D₁.degree * q.2.2.addWeight D₂.degree).negOnePow : ℤ) •
          (f₁.toAlgebraHom (ofPath p) * f₂.toAlgebraHom (ofPath q)))
    (w : List Bool) {p : TauCeti.Quiver.TotalPath (Fin n₁)} {y₁ y₂ : pathAlgebra R (Fin n₂)}
    {dy₁ : ℤ} (hy₁ : IsPinFree isPin₂ y₁) (hdy₁ : y₁ ∈ gradeBy R D₂.degree dy₁)
    (hp : pinCount isPin₁ p.2.2 = w.count false) (hy₂ : HasPinCount isPin₂ (w.count true) y₂) :
    f₂.toAlgebraHom y₁ * shuffleLiftLin2 D₁ D₂ isPin₁ isPin₂ f₁ f₂ (embedShuffle2 isPin₁ isPin₂ w (ofPath p) y₂) =
      ((p.2.2.addWeight D₁.degree * dy₁).negOnePow : ℤ) •
        shuffleLiftLin2 D₁ D₂ isPin₁ isPin₂ f₁ f₂ (embedShuffle2 isPin₁ isPin₂ w (ofPath p) (y₁ * y₂)) := by
  refine hasPinCount_gradeBy_induction (fun u ↦
      f₂.toAlgebraHom u * shuffleLiftLin2 D₁ D₂ isPin₁ isPin₂ f₁ f₂ (embedShuffle2 isPin₁ isPin₂ w (ofPath p) y₂) =
        ((p.2.2.addWeight D₁.degree * dy₁).negOnePow : ℤ) •
          shuffleLiftLin2 D₁ D₂ isPin₁ isPin₂ f₁ f₂ (embedShuffle2 isPin₁ isPin₂ w (ofPath p) (u * y₂))) (by simp)
    (fun a b ha hb ↦ by simp only [map_add, add_mul, smul_add, ha, hb])
    (fun r a ha ↦ by simp only [map_smul, smul_mul_assoc, smul_comm _ r, ha]) ?_ hy₁ hdy₁
  intro q₁ hq₁ hdq₁
  refine hasPinCount_induction (fun u ↦
      f₂.toAlgebraHom (ofPath q₁) *
          shuffleLiftLin2 D₁ D₂ isPin₁ isPin₂ f₁ f₂ (embedShuffle2 isPin₁ isPin₂ w (ofPath p) u) =
        ((p.2.2.addWeight D₁.degree * dy₁).negOnePow : ℤ) •
          shuffleLiftLin2 D₁ D₂ isPin₁ isPin₂ f₁ f₂ (embedShuffle2 isPin₁ isPin₂ w (ofPath p) (ofPath q₁ * u))) (by simp)
    (fun a b ha hb ↦ by simp only [map_add, mul_add, smul_add, ha, hb])
    (fun r a ha ↦ by simp only [map_smul, mul_smul_comm, smul_comm _ r, ha]) ?_ hy₂
  intro q₂ hq₂
  rw [shuffleLiftLin2_embed_ofPath D₁ D₂ isPin₁ isPin₂ f₁ f₂ w p q₂ hp hq₂, ← hdq₁]
  exact evalShuffle2_left_mul_pinFree_R D₁ D₂ isPin₁ isPin₂ f₁ f₂ hcomm w p q₁ q₂ hq₁ hp hq₂

private lemma evalShuffle2_left_mul_head_L {E : DifferentialGradedAlgebra.{0, 0} R}
    (f₁ : D₁.algebra.Hom E) (f₂ : D₂.algebra.Hom E) (w' : List Bool) {j₁ j₂ : Fin n₁}
    (a : Q₁.Hom j₁ j₂) (ha : isPin₁ a = true)
    {x₁ x₂ : pathAlgebra R (Fin n₁)} {y : pathAlgebra R (Fin n₂)} (hx₁ : IsPinFree isPin₁ x₁)
    (hx₁r : x₁ * vertexIdempotent R j₂ = x₁)
    (hx₂ : HasPinCount isPin₁ (w'.count false) x₂) (hx₂l : vertexIdempotent R j₁ * x₂ = x₂)
    (hy : HasPinCount isPin₂ (w'.count true) y) :
    f₁.toAlgebraHom (x₁ * ofArrow a) * shuffleLiftLin2 D₁ D₂ isPin₁ isPin₂ f₁ f₂ (embedShuffle2 isPin₁ isPin₂ w' x₂ y) =
      shuffleLiftLin2 D₁ D₂ isPin₁ isPin₂ f₁ f₂ (embedShuffle2 isPin₁ isPin₂ (false :: w') (x₁ * ofArrow a * x₂) y) := by
  have hx₁_ind : ∀ u : pathAlgebra R (Fin n₁), HasPinCount isPin₁ 0 u →
      u * vertexIdempotent R j₂ = u →
      f₁.toAlgebraHom (u * ofArrow a) * shuffleLiftLin2 D₁ D₂ isPin₁ isPin₂ f₁ f₂ (embedShuffle2 isPin₁ isPin₂ w' x₂ y) =
        shuffleLiftLin2 D₁ D₂ isPin₁ isPin₂ f₁ f₂ (embedShuffle2 isPin₁ isPin₂ (false :: w') (u * ofArrow a * x₂) y) := by
    intro u hu hur
    rw [← hur, pathAlgebra_eq_sum u, Finset.sum_mul]
    simp only [Finset.sum_mul, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun ⟨i₁, k₁, pref⟩ hpref ↦ ?_
    rw [smul_mul_assoc, smul_mul_assoc, smul_mul_assoc]
    simp only [map_smul, smul_mul_assoc, LinearMap.smul_apply]
    congr 1
    by_cases h : i₁ = j₂
    · subst h
      rw [ofPath_mul_vertexIdempotent]
      refine hasPinCount_left_idem_induction (fun u ↦
          f₁.toAlgebraHom (ofPath ⟨i₁, k₁, pref⟩ * ofArrow a) *
              shuffleLiftLin2 D₁ D₂ isPin₁ isPin₂ f₁ f₂ (embedShuffle2 isPin₁ isPin₂ w' u y) =
            shuffleLiftLin2 D₁ D₂ isPin₁ isPin₂ f₁ f₂
              (embedShuffle2 isPin₁ isPin₂ (false :: w') (ofPath ⟨i₁, k₁, pref⟩ * ofArrow a * u) y))
        (by simp)
        (fun a b ha' hb' ↦ by simp only [map_add, mul_add, LinearMap.add_apply, ha', hb'])
        (fun r a ha' ↦ by simp only [map_smul, mul_smul_comm, LinearMap.smul_apply, ha'])
        ?_ hx₂ hx₂l
      intro i₂ rest hrest
      refine hasPinCount_induction (fun u ↦
          f₁.toAlgebraHom (ofPath ⟨i₁, k₁, pref⟩ * ofArrow a) *
              shuffleLiftLin2 D₁ D₂ isPin₁ isPin₂ f₁ f₂ (embedShuffle2 isPin₁ isPin₂ w' (ofPath ⟨i₂, j₁, rest⟩) u) =
            shuffleLiftLin2 D₁ D₂ isPin₁ isPin₂ f₁ f₂
              (embedShuffle2 isPin₁ isPin₂ (false :: w')
                (ofPath ⟨i₁, k₁, pref⟩ * ofArrow a * ofPath ⟨i₂, j₁, rest⟩) u)) (by simp)
        (fun a b ha' hb' ↦ by simp only [map_add, mul_add, ha', hb'])
        (fun r a ha' ↦ by simp only [map_smul, mul_smul_comm, ha']) ?_ hy
      intro q hq
      rw [shuffleLiftLin2_embed_ofPath D₁ D₂ isPin₁ isPin₂ f₁ f₂ w' ⟨i₂, j₁, rest⟩ q hrest hq,
        mul_assoc, ← ofPath_cons_eq rest a, ofPath_mul_ofPath_of_comp,
        shuffleLiftLin2_embed_ofPath D₁ D₂ isPin₁ isPin₂ f₁ f₂ (false :: w') _ q
          (by rw [pinCount_comp, pinCount_cons, hu _ hpref, ha, hrest]; simp; omega)
          (by simpa using hq)]
      exact (evalShuffle2_cons_false D₁ D₂ isPin₁ isPin₂ f₁ f₂ w' pref a rest q (hu _ hpref) ha hrest hq _ _).symm
    · rw [ofPath_mul_vertexIdempotent_of_ne ⟨i₁, k₁, pref⟩ (Ne.symm h)]; simp
  exact hx₁_ind x₁ hx₁ hx₁r

private lemma evalShuffle2_left_mul_head_R {E : DifferentialGradedAlgebra.{0, 0} R}
    (f₁ : D₁.algebra.Hom E) (f₂ : D₂.algebra.Hom E) (w' : List Bool) {j₁ j₂ : Fin n₂}
    (a : Q₂.Hom j₁ j₂) (ha : isPin₂ a = true)
    {x : pathAlgebra R (Fin n₁)} {y₁ y₂ : pathAlgebra R (Fin n₂)} {dx dy₁ : ℤ}
    (hx : HasPinCount isPin₁ (w'.count false) x) (hdx : x ∈ gradeBy R D₁.degree dx)
    (hy₁ : IsPinFree isPin₂ y₁) (hdy₁ : y₁ ∈ gradeBy R D₂.degree dy₁)
    (hy₁r : y₁ * vertexIdempotent R j₂ = y₁)
    (hy₂ : HasPinCount isPin₂ (w'.count true) y₂) (hy₂l : vertexIdempotent R j₁ * y₂ = y₂) :
    ((dx * (dy₁ + D₂.degree a)).negOnePow : ℤ) •
      (f₂.toAlgebraHom (y₁ * ofArrow a) * shuffleLiftLin2 D₁ D₂ isPin₁ isPin₂ f₁ f₂ (embedShuffle2 isPin₁ isPin₂ w' x y₂)) =
      shuffleLiftLin2 D₁ D₂ isPin₁ isPin₂ f₁ f₂ (embedShuffle2 isPin₁ isPin₂ (true :: w') x (y₁ * ofArrow a * y₂)) := by
  rw [← hy₁r]
  refine hasPinCount_gradeBy_induction (fun u ↦
      ((dx * (dy₁ + D₂.degree a)).negOnePow : ℤ) •
        (f₂.toAlgebraHom (u * vertexIdempotent R j₂ * ofArrow a) *
          shuffleLiftLin2 D₁ D₂ isPin₁ isPin₂ f₁ f₂ (embedShuffle2 isPin₁ isPin₂ w' x y₂)) =
        shuffleLiftLin2 D₁ D₂ isPin₁ isPin₂ f₁ f₂
          (embedShuffle2 isPin₁ isPin₂ (true :: w') x (u * vertexIdempotent R j₂ * ofArrow a * y₂))) (by simp)
    (fun a b ha' hb' ↦ by simp only [add_mul, map_add, smul_add, ha', hb'])
    (fun r a ha' ↦ by simp only [smul_mul_assoc, map_smul, smul_comm _ r, ha']) ?_ hy₁ hdy₁
  rintro ⟨i₁, k₁, pref⟩ hpref hdpref
  by_cases h : i₁ = j₂
  · subst h
    rw [ofPath_mul_vertexIdempotent]
    refine hasPinCount_gradeBy_induction (fun u ↦
        ((dx * (dy₁ + D₂.degree a)).negOnePow : ℤ) •
          (f₂.toAlgebraHom (ofPath ⟨i₁, k₁, pref⟩ * ofArrow a) *
            shuffleLiftLin2 D₁ D₂ isPin₁ isPin₂ f₁ f₂ (embedShuffle2 isPin₁ isPin₂ w' u y₂)) =
          shuffleLiftLin2 D₁ D₂ isPin₁ isPin₂ f₁ f₂
            (embedShuffle2 isPin₁ isPin₂ (true :: w') u (ofPath ⟨i₁, k₁, pref⟩ * ofArrow a * y₂))) (by simp)
      (fun a' b' ha' hb' ↦ by
        rw [map_add, LinearMap.add_apply, map_add, mul_add (f₂.toAlgebraHom _), smul_add, ha', hb',
          ← map_add, ← LinearMap.add_apply, ← map_add])
      (fun r a' ha' ↦ by
        simp only [map_smul, LinearMap.smul_apply, mul_smul_comm, smul_comm _ r, ha']) ?_ hx hdx
    intro p hp hdp
    refine hasPinCount_left_idem_induction (fun u ↦
        ((dx * (dy₁ + D₂.degree a)).negOnePow : ℤ) •
          (f₂.toAlgebraHom (ofPath ⟨i₁, k₁, pref⟩ * ofArrow a) *
            shuffleLiftLin2 D₁ D₂ isPin₁ isPin₂ f₁ f₂ (embedShuffle2 isPin₁ isPin₂ w' (ofPath p) u)) =
          shuffleLiftLin2 D₁ D₂ isPin₁ isPin₂ f₁ f₂
            (embedShuffle2 isPin₁ isPin₂ (true :: w') (ofPath p) (ofPath ⟨i₁, k₁, pref⟩ * ofArrow a * u)))
      (by simp)
      (fun a' b' ha' hb' ↦ by
        rw [map_add, map_add, mul_add (f₂.toAlgebraHom _), smul_add, ha', hb',
          ← map_add, ← map_add, ← mul_add (ofPath ⟨i₁, k₁, pref⟩ * ofArrow a)])
      (fun r a ha' ↦ by simp only [map_smul, mul_smul_comm, smul_comm _ r, ha']) ?_ hy₂ hy₂l
    intro i₂ rest hrest
    rw [shuffleLiftLin2_embed_ofPath D₁ D₂ isPin₁ isPin₂ f₁ f₂ w' p ⟨i₂, j₁, rest⟩ hp hrest,
      mul_assoc, ← ofPath_cons_eq rest a, ofPath_mul_ofPath_of_comp,
      shuffleLiftLin2_embed_ofPath D₁ D₂ isPin₁ isPin₂ f₁ f₂ (true :: w') p _
        (by simpa using hp)
        (by rw [pinCount_comp, pinCount_cons, hpref, ha, hrest]; simp; omega),
      ← hdp, ← hdpref]
    exact (evalShuffle2_cons_true D₁ D₂ isPin₁ isPin₂ f₁ f₂ w' p pref a rest hpref ha hp hrest _ _).symm
  · rw [ofPath_mul_vertexIdempotent_of_ne ⟨i₁, k₁, pref⟩ (Ne.symm h)]; simp

lemma shuffleLiftPair2_proofs {hpf₁ : ∀ {i j : Fin n₁} (e : Q₁.Hom i j), IsPinFree isPin₁ (D₁.boundary e)} {hpf₂ : ∀ {i j : Fin n₂} (e : Q₂.Hom i j), IsPinFree isPin₂ (D₂.boundary e)}
    {E : DifferentialGradedAlgebra.{0, 0} R} (f₁ : D₁.algebra.Hom E) (f₂ : D₂.algebra.Hom E)
    (hcomm : ∀ (p : TauCeti.Quiver.TotalPath (Fin n₁)) (q : TauCeti.Quiver.TotalPath (Fin n₂)),
      pinCount isPin₁ p.2.2 = 0 ∨ pinCount isPin₂ q.2.2 = 0 →
      f₂.toAlgebraHom (ofPath q) * f₁.toAlgebraHom (ofPath p) =
        ((p.2.2.addWeight D₁.degree * q.2.2.addWeight D₂.degree).negOnePow : ℤ) •
          (f₁.toAlgebraHom (ofPath p) * f₂.toAlgebraHom (ofPath q))) :
    let g := shuffleLiftLin2 D₁ D₂ isPin₁ isPin₂ f₁ f₂
    g (shuffleOne2 R isPin₁ isPin₂) = 1 ∧
    (∀ a b, g (shuffleMulBil2 D₁ D₂ isPin₁ isPin₂ a b) = g a * g b) ∧
    (∀ m a, a ∈ shuffleGrading2 D₁ D₂ isPin₁ isPin₂ m → g a ∈ E.grading m) ∧
    (∀ a, g (shuffleD2 D₁ D₂ isPin₁ isPin₂ a) = E.d (g a)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [shuffleOne2, map_sum]
    simp_rw [map_sum, shuffleLiftLin2_single D₁ D₂ isPin₁ isPin₂, shuffleNil2, evalShuffle2,
      ← vertexIdempotent_eq_ofPath, ← Finset.mul_sum, ← Finset.sum_mul, ← map_sum, ← one_def,
      map_one, mul_one]
  · intro a b
    refine Finsupp.induction_linear a (by simp)
      (fun x y hx hy ↦ by simp only [map_add, LinearMap.add_apply, add_mul, hx, hy]) (fun s₁ r₁ ↦ ?_)
    refine Finsupp.induction_linear b (by simp)
      (fun x y hx hy ↦ by simp only [map_add, mul_add, hx, hy]) (fun s₂ r₂ ↦ ?_)
    rw [show Finsupp.single s₁ r₁ = r₁ • Finsupp.single s₁ 1 by simp,
        show Finsupp.single s₂ r₂ = r₂ • Finsupp.single s₂ 1 by simp]
    simp only [map_smul, LinearMap.smul_apply, smul_mul_smul_comm, smul_smul]
    rw [mul_comm r₂ r₁]
    congr 1
    rcases s₁ with ⟨⟨w₁, p₁, q₁⟩, hp₁, hq₁⟩
    rcases s₂ with ⟨⟨w₂, p₂, q₂⟩, hp₂, hq₂⟩
    have hmul : ∀ (w₁ : List Bool) (p₁ : TauCeti.Quiver.TotalPath (Fin n₁)) (q₁ : TauCeti.Quiver.TotalPath (Fin n₂))
        (hp₁ : pinCount isPin₁ p₁.2.2 = w₁.count false)
        (hq₁ : pinCount isPin₂ q₁.2.2 = w₁.count true),
        shuffleLiftLin2 D₁ D₂ isPin₁ isPin₂ f₁ f₂
          (shuffleMulBil2 D₁ D₂ isPin₁ isPin₂ (Finsupp.single ⟨(w₁, p₁, q₁), hp₁, hq₁⟩ 1)
            (Finsupp.single ⟨(w₂, p₂, q₂), hp₂, hq₂⟩ 1)) =
        evalShuffle2 D₁ D₂ isPin₁ isPin₂ f₁ f₂ w₁ p₁ q₁ hp₁ hq₁ *
          evalShuffle2 D₁ D₂ isPin₁ isPin₂ f₁ f₂ w₂ p₂ q₂ hp₂ hq₂ := by
      intro w₁
      induction w₁ with
      | nil =>
        intro p₁ q₁ hp₁ hq₁
        rw [shuffleMulBil2_single D₁ D₂ isPin₁ isPin₂, shuffleMulIdx2, List.nil_append, map_zsmul]
        dsimp only [evalShuffle2]
        rw [mul_assoc,
          evalShuffle2_left_mul_pinFree_R D₁ D₂ isPin₁ isPin₂ f₁ f₂ hcomm w₂ p₂ q₁ q₂ hq₁ hp₂ hq₂,
          mul_smul_comm,
          evalShuffle2_left_mul_pinFree_L_lin D₁ D₂ isPin₁ isPin₂ f₁ f₂ hcomm w₂ (HasPinCount.ofPath _ hp₁)
            (HasPinCount.ofPath _ hp₂)
            (by simpa using (HasPinCount.ofPath _ hq₁).mul (HasPinCount.ofPath _ hq₂)),
          mul_comm]
      | cons b w₁' ih =>
        cases b
        · rintro ⟨i₁, j₁, p₁⟩ q₁ hp₁ hq₁
          dsimp only [evalShuffle2]
          set s := splitFirstPin isPin₁ p₁ (by simp only [List.count_cons_self] at hp₁; omega)
          rw [mul_assoc, ← ih ⟨i₁, s.mid₁, s.rest⟩ q₁
            (by have := s.pinCount_eq; simp only [List.count_cons_self] at hp₁; dsimp only; omega) (by simpa using hq₁),
            shuffleMulBil2_single D₁ D₂ isPin₁ isPin₂, shuffleMulIdx2, shuffleMulBil2_single D₁ D₂ isPin₁ isPin₂, shuffleMulIdx2]
          dsimp only
          rw [map_zsmul, map_zsmul, mul_smul_comm]
          congr 1
          rw [evalShuffle2_left_mul_head_L D₁ D₂ isPin₁ isPin₂ f₁ f₂ (w₁' ++ w₂) s.arrow s.hpin
            (HasPinCount.ofPath _ s.hpref) (ofPath_mul_vertexIdempotent s.pref)
            (by rw [List.count_append]
                exact (HasPinCount.ofPath _ (by have := s.pinCount_eq; simp only [List.count_cons_self] at hp₁; dsimp only; omega)).mul
                  (HasPinCount.ofPath _ hp₂))
            (by rw [← mul_assoc, vertexIdempotent_mul_ofPath])
            (by rw [List.count_append]
                exact (HasPinCount.ofPath _ (by simpa using hq₁)).mul (HasPinCount.ofPath _ hq₂)),
            ← mul_assoc, ← s.ofPath_eq (R := R)]
          rfl
        · rintro p₁ ⟨k₁, l₁, q₁⟩ hp₁ hq₁
          dsimp only [evalShuffle2]
          set s := splitFirstPin isPin₂ q₁ (by simp only [List.count_cons_self] at hq₁; omega)
          rw [smul_mul_assoc, mul_assoc, ← ih p₁ ⟨k₁, s.mid₁, s.rest⟩
            (by simpa using hp₁) (by have := s.pinCount_eq; simp only [List.count_cons_self] at hq₁; dsimp only; omega),
            shuffleMulBil2_single D₁ D₂ isPin₁ isPin₂, shuffleMulIdx2, shuffleMulBil2_single D₁ D₂ isPin₁ isPin₂, shuffleMulIdx2]
          dsimp only
          rw [map_zsmul, map_zsmul, mul_smul_comm, smul_smul]
          have hhead := evalShuffle2_left_mul_head_R D₁ D₂ isPin₁ isPin₂ f₁ f₂ (w₁' ++ w₂) s.arrow s.hpin
            (dx := p₁.2.2.addWeight D₁.degree + p₂.2.2.addWeight D₁.degree)
            (dy₁ := s.pref.addWeight D₂.degree)
            (by rw [List.count_append]
                exact (HasPinCount.ofPath _ (by simpa using hp₁)).mul (HasPinCount.ofPath _ hp₂))
            (ofPath_mul_ofPath_mem_gradeBy (wt := D₁.degree) p₁ p₂)
            (HasPinCount.ofPath _ s.hpref) (ofPath_mem_gradeBy D₂.degree ⟨s.mid₂, l₁, s.pref⟩)
            (ofPath_mul_vertexIdempotent s.pref)
            (by rw [List.count_append]
                exact (HasPinCount.ofPath (R := R) ⟨k₁, s.mid₁, s.rest⟩
                  (by have := s.pinCount_eq; simp only [List.count_cons_self] at hq₁; dsimp only; omega)).mul
                  (HasPinCount.ofPath _ hq₂))
            (by rw [← mul_assoc, vertexIdempotent_mul_ofPath])
          rw [← mul_assoc, ← s.ofPath_eq (R := R)] at hhead
          change ((q₁.addWeight D₂.degree * p₂.2.2.addWeight D₁.degree).negOnePow : ℤ) •
            shuffleLiftLin2 D₁ D₂ isPin₁ isPin₂ f₁ f₂
              (embedShuffle2 isPin₁ isPin₂ (true :: (w₁' ++ w₂)) (ofPath p₁ * ofPath p₂)
                (ofPath ⟨k₁, l₁, q₁⟩ * ofPath q₂)) = _
          rw [← hhead, smul_smul]
          congr 1
          rw [← sgn_add, ← sgn_add, s.addWeight_eq D₂.degree]
          exact sgn_eq_of_even_sub ⟨(s.pref.addWeight D₂.degree + D₂.degree s.arrow) * p₂.2.2.addWeight D₁.degree, by ring⟩
    rw [shuffleLiftLin2_single D₁ D₂ isPin₁ isPin₂, shuffleLiftLin2_single D₁ D₂ isPin₁ isPin₂]
    exact hmul w₁ p₁ q₁ hp₁ hq₁
  · intro m a ha
    rw [shuffleGrading2_eq_span] at ha
    refine Submodule.span_induction
      (p := fun u _ ↦ shuffleLiftLin2 D₁ D₂ isPin₁ isPin₂ f₁ f₂ u ∈ E.grading m)
      ?_ (by simp) (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact add_mem h₁ h₂)
      (fun r _ _ h₁ ↦ by rw [map_smul]; exact Submodule.smul_mem _ r h₁) ha
    rintro _ ⟨⟨⟨w, p, q⟩, hp, hq⟩, rfl, rfl⟩
    rw [shuffleLiftLin2_single D₁ D₂ isPin₁ isPin₂]
    have hgr : ∀ (w : List Bool) (p : TauCeti.Quiver.TotalPath (Fin n₁)) (q : TauCeti.Quiver.TotalPath (Fin n₂))
        (hp : pinCount isPin₁ p.2.2 = w.count false) (hq : pinCount isPin₂ q.2.2 = w.count true),
        evalShuffle2 D₁ D₂ isPin₁ isPin₂ f₁ f₂ w p q hp hq ∈
          E.grading (p.2.2.addWeight D₁.degree + q.2.2.addWeight D₂.degree) := by
      intro w
      induction w with
      | nil =>
        intro p q _ _
        exact SetLike.mul_mem_graded
          (f₁.map_grading _ _ (ofPath_mem_gradeBy D₁.degree p))
          (f₂.map_grading _ _ (ofPath_mem_gradeBy D₂.degree q))
      | cons b w' ih =>
        cases b
        · rintro ⟨i, j, p⟩ q hp hq
          dsimp only [evalShuffle2]
          set s := splitFirstPin isPin₁ p (by simp only [List.count_cons_self] at hp; omega)
          have hm := SetLike.mul_mem_graded
            (f₁.map_grading _ _ (SetLike.mul_mem_graded
              (ofPath_mem_gradeBy D₁.degree ⟨s.mid₂, j, s.pref⟩)
              (ofArrow_mem_gradeBy D₁.degree s.arrow)))
            (ih ⟨i, s.mid₁, s.rest⟩ q
              (by have := s.pinCount_eq; simp only [List.count_cons_self] at hp; dsimp only; omega) (by simpa using hq))
          rwa [← add_assoc, ← s.addWeight_eq D₁.degree] at hm
        · rintro p ⟨k, l, q⟩ hp hq
          dsimp only [evalShuffle2]
          set s := splitFirstPin isPin₂ q (by simp only [List.count_cons_self] at hq; omega)
          have hm := zsmul_mem (SetLike.mul_mem_graded
            (f₂.map_grading _ _ (SetLike.mul_mem_graded
              (ofPath_mem_gradeBy D₂.degree ⟨s.mid₂, l, s.pref⟩)
              (ofArrow_mem_gradeBy D₂.degree s.arrow)))
            (ih p ⟨k, s.mid₁, s.rest⟩
              (by simpa using hp) (by have := s.pinCount_eq; simp only [List.count_cons_self] at hq; dsimp only; omega)))
            ((p.2.2.addWeight D₁.degree * (s.pref.addWeight D₂.degree + D₂.degree s.arrow)).negOnePow : ℤ)
          rwa [show s.pref.addWeight D₂.degree + D₂.degree s.arrow +
              (p.2.2.addWeight D₁.degree + s.rest.addWeight D₂.degree) =
              p.2.2.addWeight D₁.degree + q.addWeight D₂.degree by
            rw [s.addWeight_eq D₂.degree]; ring] at hm
    exact hgr w p q hp hq
  · intro a
    refine Finsupp.induction_linear a (by simp)
      (fun x y hx hy ↦ by simp only [map_add, hx, hy]) (fun s r ↦ ?_)
    rw [show Finsupp.single s r = r • Finsupp.single s 1 by simp, map_smul, map_smul,
      map_smul, map_smul]
    congr 1
    rcases s with ⟨⟨w, p, q⟩, hp, hq⟩
    have hnil_lin : ∀ {x : pathAlgebra R (Fin n₁)} {y : pathAlgebra R (Fin n₂)}, IsPinFree isPin₁ x → IsPinFree isPin₂ y →
        shuffleLiftLin2 D₁ D₂ isPin₁ isPin₂ f₁ f₂ (embedShuffle2 isPin₁ isPin₂ [] x y) =
          f₁.toAlgebraHom x * f₂.toAlgebraHom y := fun {x y} hx hy ↦ by
      refine hasPinCount_induction (fun u ↦
          shuffleLiftLin2 D₁ D₂ isPin₁ isPin₂ f₁ f₂ (embedShuffle2 isPin₁ isPin₂ [] u y) =
            f₁.toAlgebraHom u * f₂.toAlgebraHom y) (by simp)
        (fun a b ha hb ↦ by simp only [map_add, LinearMap.add_apply, add_mul, ha, hb])
        (fun r a ha ↦ by simp only [map_smul, LinearMap.smul_apply, smul_mul_assoc, ha]) ?_ hx
      intro p hp
      refine hasPinCount_induction (fun u ↦
          shuffleLiftLin2 D₁ D₂ isPin₁ isPin₂ f₁ f₂ (embedShuffle2 isPin₁ isPin₂ [] (ofPath p) u) =
            f₁.toAlgebraHom (ofPath p) * f₂.toAlgebraHom u) (by simp)
        (fun a b ha hb ↦ by simp only [map_add, mul_add, ha, hb])
        (fun r a ha ↦ by simp only [map_smul, mul_smul_comm, ha]) ?_ hy
      intro q hq
      exact shuffleLiftLin2_embed_ofPath D₁ D₂ isPin₁ isPin₂ f₁ f₂ [] p q hp hq
    have hgr_eval : ∀ (w : List Bool) (p : TauCeti.Quiver.TotalPath (Fin n₁)) (q : TauCeti.Quiver.TotalPath (Fin n₂))
        (hp : pinCount isPin₁ p.2.2 = w.count false) (hq : pinCount isPin₂ q.2.2 = w.count true),
        evalShuffle2 D₁ D₂ isPin₁ isPin₂ f₁ f₂ w p q hp hq ∈
          E.grading (p.2.2.addWeight D₁.degree + q.2.2.addWeight D₂.degree) := by
      intro w
      induction w with
      | nil =>
        intro p q _ _
        exact SetLike.mul_mem_graded
          (f₁.map_grading _ _ (ofPath_mem_gradeBy D₁.degree p))
          (f₂.map_grading _ _ (ofPath_mem_gradeBy D₂.degree q))
      | cons b w' ih =>
        cases b
        · rintro ⟨i, j, p⟩ q hp hq
          dsimp only [evalShuffle2]
          set s := splitFirstPin isPin₁ p (by simp only [List.count_cons_self] at hp; omega)
          have hm := SetLike.mul_mem_graded
            (f₁.map_grading _ _ (SetLike.mul_mem_graded
              (ofPath_mem_gradeBy D₁.degree ⟨s.mid₂, j, s.pref⟩)
              (ofArrow_mem_gradeBy D₁.degree s.arrow)))
            (ih ⟨i, s.mid₁, s.rest⟩ q
              (by have := s.pinCount_eq; simp only [List.count_cons_self] at hp; dsimp only; omega) (by simpa using hq))
          rwa [← add_assoc, ← s.addWeight_eq D₁.degree] at hm
        · rintro p ⟨k, l, q⟩ hp hq
          dsimp only [evalShuffle2]
          set s := splitFirstPin isPin₂ q (by simp only [List.count_cons_self] at hq; omega)
          have hm := zsmul_mem (SetLike.mul_mem_graded
            (f₂.map_grading _ _ (SetLike.mul_mem_graded
              (ofPath_mem_gradeBy D₂.degree ⟨s.mid₂, l, s.pref⟩)
              (ofArrow_mem_gradeBy D₂.degree s.arrow)))
            (ih p ⟨k, s.mid₁, s.rest⟩
              (by simpa using hp) (by have := s.pinCount_eq; simp only [List.count_cons_self] at hq; dsimp only; omega)))
            ((p.2.2.addWeight D₁.degree * (s.pref.addWeight D₂.degree + D₂.degree s.arrow)).negOnePow : ℤ)
          rwa [show s.pref.addWeight D₂.degree + D₂.degree s.arrow +
              (p.2.2.addWeight D₁.degree + s.rest.addWeight D₂.degree) =
              p.2.2.addWeight D₁.degree + q.addWeight D₂.degree by
            rw [s.addWeight_eq D₂.degree]; ring] at hm
    have hd_all : ∀ (w : List Bool) (p : TauCeti.Quiver.TotalPath (Fin n₁)) (q : TauCeti.Quiver.TotalPath (Fin n₂))
        (hp : pinCount isPin₁ p.2.2 = w.count false) (hq : pinCount isPin₂ q.2.2 = w.count true),
        shuffleLiftLin2 D₁ D₂ isPin₁ isPin₂ f₁ f₂ (shuffleD2 D₁ D₂ isPin₁ isPin₂ (Finsupp.single ⟨(w, p, q), hp, hq⟩ 1)) =
          E.d (evalShuffle2 D₁ D₂ isPin₁ isPin₂ f₁ f₂ w p q hp hq) := by
      intro w
      induction w with
      | nil =>
        intro p q hp hq
        rw [shuffleD2_single D₁ D₂ isPin₁ isPin₂, shuffleDIdx2]
        dsimp only [evalShuffle2]
        simp only [List.count_nil, Finset.range_zero, Finset.sum_empty, add_zero, map_add, map_zsmul]
        rw [hnil_lin (dKeep_hasPinCount D₁ isPin₁ hpf₁ (HasPinCount.ofPath _ hp))
              (HasPinCount.ofPath _ hq),
            hnil_lin (HasPinCount.ofPath _ hp)
              (dKeep_hasPinCount D₂ isPin₂ hpf₂ (HasPinCount.ofPath _ hq)),
            dKeep_eq_d_of_isPinFree D₁ isPin₁ (HasPinCount.ofPath _ hp),
            dKeep_eq_d_of_isPinFree D₂ isPin₂ (HasPinCount.ofPath _ hq),
            f₁.map_d, f₂.map_d,
            E.leibniz _ _ _ _ (f₁.map_grading _ _ (ofPath_mem_gradeBy D₁.degree p))
              (f₂.map_grading _ _ (ofPath_mem_gradeBy D₂.degree q))]
      | cons b w' ih =>
        cases b
        · rintro ⟨i, j, p⟩ q hp hq
          dsimp only [evalShuffle2]
          set s := splitFirstPin isPin₁ p (by simp only [List.count_cons_self] at hp; omega)
          have hrest_pc : pinCount isPin₁ s.rest = w'.count false := by
            have := s.pinCount_eq; simp only [List.count_cons_self] at hp; omega
          have hq_pc : pinCount isPin₂ q.2.2 = w'.count true := by simpa using hq
          set xpref : pathAlgebra R (Fin n₁) := ofPath ⟨s.mid₂, j, s.pref⟩
          set xa : pathAlgebra R (Fin n₁) := ofArrow s.arrow
          set xrest : pathAlgebra R (Fin n₁) := ofPath ⟨i, s.mid₁, s.rest⟩
          set xq : pathAlgebra R (Fin n₂) := ofPath q
          set dpref := s.pref.addWeight D₁.degree
          set da := D₁.degree s.arrow
          set drest := s.rest.addWeight D₁.degree
          have hpref_pc : IsPinFree isPin₁ xpref := HasPinCount.ofPath _ s.hpref
          have hpref_g : xpref ∈ gradeBy R D₁.degree dpref :=
            ofPath_mem_gradeBy (k := R) D₁.degree ⟨s.mid₂, _, s.pref⟩
          have ha_g : xa ∈ gradeBy R D₁.degree da := ofArrow_mem_gradeBy D₁.degree s.arrow
          have ha_pc : HasPinCount isPin₁ 1 xa := by
            simpa [xa, s.hpin] using HasPinCount.ofArrow (R := R) isPin₁ s.arrow
          have hhead_g : xpref * xa ∈ gradeBy R D₁.degree (dpref + da) :=
            SetLike.mul_mem_graded hpref_g ha_g
          have hhead_pc : HasPinCount isPin₁ 1 (xpref * xa) := by
            simpa using hpref_pc.mul ha_pc
          have hrest_hpc : HasPinCount isPin₁ (w'.count false) xrest := HasPinCount.ofPath _ hrest_pc
          have hq_hpc : HasPinCount isPin₂ (w'.count true) xq := HasPinCount.ofPath _ hq_pc
          have hp_eq : (ofPath ⟨i, j, p⟩ : pathAlgebra R (Fin n₁)) = xpref * xa * xrest := s.ofPath_eq
          have hdk_p : dKeep D₁ isPin₁ (ofPath ⟨i, j, p⟩) =
              dKeep D₁ isPin₁ xpref * xa * xrest +
                ((dpref + da).negOnePow : ℤ) • (xpref * xa * dKeep D₁ isPin₁ xrest) := by
            rw [hp_eq, dKeep_mul D₁ isPin₁ hhead_g, dKeep_mul D₁ isPin₁ hpref_g, dKeep_ofArrow,
              keepBoundary, if_pos s.hpin, mul_zero, smul_zero, add_zero]
          have hdd0_p' : dDrop D₁ isPin₁ 0 (ofPath ⟨i, j, p⟩) =
              (dpref.negOnePow : ℤ) • ((xpref * D₁.boundary s.arrow) * xrest) := by
            rw [hp_eq, mul_assoc, dDrop_mul_left_of_isPinFree D₁ isPin₁ hpref_pc hpref_g 0,
              dDrop_ofArrow_mul_pin_zero D₁ isPin₁ s.arrow s.hpin, mul_assoc]
          have hdds_p : ∀ k : ℕ, dDrop D₁ isPin₁ (k + 1) (ofPath ⟨i, j, p⟩) =
              ((dpref + da).negOnePow : ℤ) • (xpref * xa * dDrop D₁ isPin₁ k xrest) := fun k ↦ by
            rw [hp_eq, show k + 1 = 1 + k by omega,
              dDrop_mul_of_hasPinCount_right D₁ isPin₁ hhead_pc hhead_g k]
          have hd_head : D₁.algebra.d (xpref * xa) =
              dKeep D₁ isPin₁ xpref * xa + (dpref.negOnePow : ℤ) • (xpref * D₁.boundary s.arrow) := by
            change liftDerivation R D₁.degree D₁.boundary (xpref * xa) = _
            rw [liftDerivation_mul R D₁.degree D₁.boundary D₁.boundary_left D₁.boundary_right hpref_g,
              dKeep_eq_d_of_isPinFree D₁ isPin₁ hpref_pc,
              liftDerivation_ofArrow R D₁.degree D₁.boundary D₁.boundary_right, Units.smul_def]
          rw [E.leibniz (dpref + da) (drest + q.2.2.addWeight D₂.degree) _ _
            (f₁.map_grading _ _ hhead_g) (hgr_eval w' ⟨i, s.mid₁, s.rest⟩ q hrest_pc hq_pc),
            ← f₁.map_d, hd_head, ← ih ⟨i, s.mid₁, s.rest⟩ q hrest_pc hq_pc,
            ← shuffleLiftLin2_embed_ofPath D₁ D₂ isPin₁ isPin₂ f₁ f₂ w' ⟨i, s.mid₁, s.rest⟩ q hrest_pc hq_pc,
            map_add, map_zsmul, add_mul, smul_mul_assoc,
            shuffleD2_single D₁ D₂ isPin₁ isPin₂, shuffleDIdx2, shuffleD2_single D₁ D₂ isPin₁ isPin₂, shuffleDIdx2]
          dsimp only
          simp only [List.count_cons_self, Finset.sum_range_succ', eraseNth_cons_self_zero,
            eraseNth_cons_self_succ, List.count_cons_of_ne (by decide : false ≠ true),
            eraseNth_cons_ne (by decide : false ≠ true),
            map_add, map_sum, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply,
            mul_add, Finset.mul_sum, mul_smul_comm, smul_add, Finset.smul_sum, smul_smul]
          rw [evalShuffle2_left_mul_head_L D₁ D₂ isPin₁ isPin₂ f₁ f₂ w' s.arrow s.hpin
                (dKeep_hasPinCount D₁ isPin₁ hpf₁ hpref_pc) (dKeep_right_idem D₁ isPin₁ s.pref)
                hrest_hpc (vertexIdempotent_mul_ofPath s.rest) hq_hpc,
              evalShuffle2_left_mul_pinFree_L_lin D₁ D₂ isPin₁ isPin₂ f₁ f₂ hcomm w'
                (by simpa using hpref_pc.mul (hpf₁ s.arrow)) hrest_hpc hq_hpc,
              evalShuffle2_left_mul_head_L D₁ D₂ isPin₁ isPin₂ f₁ f₂ w' s.arrow s.hpin
                hpref_pc (ofPath_mul_vertexIdempotent s.pref)
                (dKeep_hasPinCount D₁ isPin₁ hpf₁ hrest_hpc) (dKeep_left_idem D₁ isPin₁ s.rest)
                hq_hpc,
              evalShuffle2_left_mul_head_L D₁ D₂ isPin₁ isPin₂ f₁ f₂ w' s.arrow s.hpin
                hpref_pc (ofPath_mul_vertexIdempotent s.pref)
                hrest_hpc (vertexIdempotent_mul_ofPath s.rest)
                (dKeep_hasPinCount D₂ isPin₂ hpf₂ hq_hpc)]
          have hsP : ∑ k ∈ Finset.range (w'.count false),
              ((dpref + da).negOnePow : ℤ) • (f₁.toAlgebraHom (xpref * xa) *
                shuffleLiftLin2 D₁ D₂ isPin₁ isPin₂ f₁ f₂ (embedShuffle2 isPin₁ isPin₂ (eraseNth false w' k)
                  (dDrop D₁ isPin₁ k xrest) xq)) =
              ∑ k ∈ Finset.range (w'.count false),
                shuffleLiftLin2 D₁ D₂ isPin₁ isPin₂ f₁ f₂ (embedShuffle2 isPin₁ isPin₂ (false :: eraseNth false w' k)
                  (dDrop D₁ isPin₁ (k + 1) (ofPath ⟨i, j, p⟩)) xq) :=
            Finset.sum_congr rfl fun k hk ↦ by
              rw [Finset.mem_range] at hk
              rw [hdds_p k, map_zsmul, LinearMap.smul_apply, map_zsmul,
                evalShuffle2_left_mul_head_L D₁ D₂ isPin₁ isPin₂ f₁ f₂ (eraseNth false w' k) s.arrow s.hpin
                  hpref_pc (ofPath_mul_vertexIdempotent s.pref)
                  (by rw [count_eraseNth_self false w' k hk]
                      exact dDrop_hasPinCount D₁ isPin₁ hpf₁ hrest_hpc k)
                  (by rw [dDrop_ofPath]; exact dDropPath_left_idem D₁ isPin₁ s.rest k)
                  (by rw [count_eraseNth_ne (by decide) w' k]; exact hq_hpc)]
          have hsQ : ∑ k ∈ Finset.range (w'.count true),
              (((dpref + da).negOnePow : ℤ) * (drest.negOnePow : ℤ)) •
                (f₁.toAlgebraHom (xpref * xa) *
                  shuffleLiftLin2 D₁ D₂ isPin₁ isPin₂ f₁ f₂ (embedShuffle2 isPin₁ isPin₂ (eraseNth true w' k)
                    xrest (dDrop D₂ isPin₂ k xq))) =
              ∑ k ∈ Finset.range (w'.count true),
                ((p.addWeight D₁.degree).negOnePow : ℤ) •
                  shuffleLiftLin2 D₁ D₂ isPin₁ isPin₂ f₁ f₂ (embedShuffle2 isPin₁ isPin₂ (false :: eraseNth true w' k)
                    (ofPath ⟨i, j, p⟩) (dDrop D₂ isPin₂ k xq)) :=
            Finset.sum_congr rfl fun k hk ↦ by
              rw [Finset.mem_range] at hk
              rw [← sgn_add, ← s.addWeight_eq D₁.degree, hp_eq,
                evalShuffle2_left_mul_head_L D₁ D₂ isPin₁ isPin₂ f₁ f₂ (eraseNth true w' k) s.arrow s.hpin
                  hpref_pc (ofPath_mul_vertexIdempotent s.pref)
                  (by rw [count_eraseNth_ne (by decide) w' k]; exact hrest_hpc)
                  (vertexIdempotent_mul_ofPath s.rest)
                  (by rw [count_eraseNth_self true w' k hk]
                      exact dDrop_hasPinCount D₂ isPin₂ hpf₂ hq_hpc k)]
          rw [hsP, hsQ, ← sgn_add, ← s.addWeight_eq D₁.degree, hdk_p, hdd0_p',
            hp_eq]
          simp only [map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply]
          dsimp only [xa, xpref, xrest, xq, dpref, da, drest]
          abel
        · rintro p ⟨k, l, q⟩ hp hq
          dsimp only [evalShuffle2]
          set s := splitFirstPin isPin₂ q (by simp only [List.count_cons_self] at hq; omega)
          have hrest_pc : pinCount isPin₂ s.rest = w'.count true := by
            have := s.pinCount_eq; simp only [List.count_cons_self] at hq; omega
          have hp_pc : pinCount isPin₁ p.2.2 = w'.count false := by simpa using hp
          set xp : pathAlgebra R (Fin n₁) := ofPath p
          set xpref : pathAlgebra R (Fin n₂) := ofPath ⟨s.mid₂, l, s.pref⟩
          set xa : pathAlgebra R (Fin n₂) := ofArrow s.arrow
          set xrest : pathAlgebra R (Fin n₂) := ofPath ⟨k, s.mid₁, s.rest⟩
          set dp := p.2.2.addWeight D₁.degree
          set dpref := s.pref.addWeight D₂.degree
          set da := D₂.degree s.arrow
          have hp_hpc : HasPinCount isPin₁ (w'.count false) xp := HasPinCount.ofPath _ hp_pc
          have hp_g : xp ∈ gradeBy R D₁.degree dp := ofPath_mem_gradeBy D₁.degree p
          have hpref_pc : IsPinFree isPin₂ xpref := HasPinCount.ofPath _ s.hpref
          have hpref_g : xpref ∈ gradeBy R D₂.degree dpref :=
            ofPath_mem_gradeBy (k := R) D₂.degree ⟨s.mid₂, _, s.pref⟩
          have ha_g : xa ∈ gradeBy R D₂.degree da := ofArrow_mem_gradeBy D₂.degree s.arrow
          have ha_pc : HasPinCount isPin₂ 1 xa := by
            simpa [xa, s.hpin] using HasPinCount.ofArrow (R := R) isPin₂ s.arrow
          have hhead_g : xpref * xa ∈ gradeBy R D₂.degree (dpref + da) :=
            SetLike.mul_mem_graded hpref_g ha_g
          have hhead_pc : HasPinCount isPin₂ 1 (xpref * xa) := by
            simpa using hpref_pc.mul ha_pc
          have hrest_hpc : HasPinCount isPin₂ (w'.count true) xrest := HasPinCount.ofPath _ hrest_pc
          have hq_eq : (ofPath ⟨k, l, q⟩ : pathAlgebra R (Fin n₂)) = xpref * xa * xrest := s.ofPath_eq
          have hdk_q : dKeep D₂ isPin₂ (ofPath ⟨k, l, q⟩) =
              dKeep D₂ isPin₂ xpref * xa * xrest +
                ((dpref + da).negOnePow : ℤ) • (xpref * xa * dKeep D₂ isPin₂ xrest) := by
            rw [hq_eq, dKeep_mul D₂ isPin₂ hhead_g, dKeep_mul D₂ isPin₂ hpref_g, dKeep_ofArrow,
              keepBoundary, if_pos s.hpin, mul_zero, smul_zero, add_zero]
          have hdd0_q : dDrop D₂ isPin₂ 0 (ofPath ⟨k, l, q⟩) =
              (dpref.negOnePow : ℤ) • ((xpref * D₂.boundary s.arrow) * xrest) := by
            rw [hq_eq, mul_assoc, dDrop_mul_left_of_isPinFree D₂ isPin₂ hpref_pc hpref_g 0,
              dDrop_ofArrow_mul_pin_zero D₂ isPin₂ s.arrow s.hpin, mul_assoc]
          have hdds_q : ∀ m : ℕ, dDrop D₂ isPin₂ (m + 1) (ofPath ⟨k, l, q⟩) =
              ((dpref + da).negOnePow : ℤ) • (xpref * xa * dDrop D₂ isPin₂ m xrest) := fun m ↦ by
            rw [hq_eq, show m + 1 = 1 + m by omega,
              dDrop_mul_of_hasPinCount_right D₂ isPin₂ hhead_pc hhead_g m]
          have hd_head : D₂.algebra.d (xpref * xa) =
              dKeep D₂ isPin₂ xpref * xa + (dpref.negOnePow : ℤ) • (xpref * D₂.boundary s.arrow) := by
            change liftDerivation R D₂.degree D₂.boundary (xpref * xa) = _
            rw [liftDerivation_mul R D₂.degree D₂.boundary D₂.boundary_left D₂.boundary_right hpref_g,
              dKeep_eq_d_of_isPinFree D₂ isPin₂ hpref_pc,
              liftDerivation_ofArrow R D₂.degree D₂.boundary D₂.boundary_right, Units.smul_def]
          have pullR : ∀ (c : ℤ) (w'' : List Bool) {u : pathAlgebra R (Fin n₁)} {v₁ v₂ : pathAlgebra R (Fin n₂)} {du dv₁ : ℤ},
              HasPinCount isPin₁ (w''.count false) u → u ∈ gradeBy R D₁.degree du →
              IsPinFree isPin₂ v₁ → v₁ ∈ gradeBy R D₂.degree dv₁ →
              v₁ * vertexIdempotent R s.mid₂ = v₁ →
              HasPinCount isPin₂ (w''.count true) v₂ → vertexIdempotent R s.mid₁ * v₂ = v₂ →
              f₂.toAlgebraHom (v₁ * xa) *
                shuffleLiftLin2 D₁ D₂ isPin₁ isPin₂ f₁ f₂ (embedShuffle2 isPin₁ isPin₂ w'' u v₂) =
              ((du * (dv₁ + da)).negOnePow : ℤ) •
                shuffleLiftLin2 D₁ D₂ isPin₁ isPin₂ f₁ f₂ (embedShuffle2 isPin₁ isPin₂ (true :: w'') u (v₁ * xa * v₂)) :=
            fun _ w'' _ _ _ _ _ hu hdu hv₁ hdv₁ hv₁r hv₂ hv₂l ↦ by
              rw [← evalShuffle2_left_mul_head_R D₁ D₂ isPin₁ isPin₂ f₁ f₂ w'' s.arrow s.hpin hu hdu hv₁ hdv₁ hv₁r
                hv₂ hv₂l, sgn_smul_smul]
          rw [map_zsmul, E.leibniz (dpref + da) (dp + s.rest.addWeight D₂.degree) _ _
            (f₂.map_grading _ _ hhead_g) (hgr_eval w' p ⟨k, s.mid₁, s.rest⟩ hp_pc hrest_pc),
            ← f₂.map_d, hd_head, ← ih p ⟨k, s.mid₁, s.rest⟩ hp_pc hrest_pc,
            ← shuffleLiftLin2_embed_ofPath D₁ D₂ isPin₁ isPin₂ f₁ f₂ w' p ⟨k, s.mid₁, s.rest⟩ hp_pc hrest_pc,
            shuffleD2_single D₁ D₂ isPin₁ isPin₂, shuffleDIdx2, shuffleD2_single D₁ D₂ isPin₁ isPin₂, shuffleDIdx2]
          dsimp only
          simp only [List.count_cons_self, Finset.sum_range_succ', eraseNth_cons_self_zero,
            eraseNth_cons_self_succ, List.count_cons_of_ne (by decide : true ≠ false),
            eraseNth_cons_ne (by decide : true ≠ false),
            map_add, map_sum, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply,
            add_mul, mul_add, smul_mul_assoc, Finset.mul_sum, mul_smul_comm, smul_add,
            Finset.smul_sum, smul_smul]
          rw [pullR 0 w' hp_hpc hp_g (dKeep_hasPinCount D₂ isPin₂ hpf₂ hpref_pc)
                (dKeep_mem_gradeBy D₂ isPin₂ hpref_g) (dKeep_right_idem D₂ isPin₂ s.pref)
                hrest_hpc (vertexIdempotent_mul_ofPath s.rest),
              evalShuffle2_left_mul_pinFree_R_lin D₁ D₂ isPin₁ isPin₂ f₁ f₂ hcomm w' (dy₁ := dpref + da + 1)
                (by simpa using hpref_pc.mul (hpf₂ s.arrow))
                (by rw [show dpref + da + 1 = dpref + (da + 1) by ring]
                    exact SetLike.mul_mem_graded hpref_g (D₂.boundary_degree s.arrow))
                hp_pc hrest_hpc,
              pullR 0 w' (dKeep_hasPinCount D₁ isPin₁ hpf₁ hp_hpc) (dKeep_mem_gradeBy D₁ isPin₁ hp_g)
                hpref_pc hpref_g (ofPath_mul_vertexIdempotent s.pref)
                hrest_hpc (vertexIdempotent_mul_ofPath s.rest),
              pullR 0 w' hp_hpc hp_g hpref_pc hpref_g (ofPath_mul_vertexIdempotent s.pref)
                (dKeep_hasPinCount D₂ isPin₂ hpf₂ hrest_hpc) (dKeep_left_idem D₂ isPin₂ s.rest)]
          have hsP : ∀ m ∈ Finset.range (w'.count false),
              f₂.toAlgebraHom (xpref * xa) *
                shuffleLiftLin2 D₁ D₂ isPin₁ isPin₂ f₁ f₂ (embedShuffle2 isPin₁ isPin₂ (eraseNth false w' m)
                  (dDrop D₁ isPin₁ m xp) xrest) =
              (((dp + 1) * (dpref + da)).negOnePow : ℤ) •
                shuffleLiftLin2 D₁ D₂ isPin₁ isPin₂ f₁ f₂ (embedShuffle2 isPin₁ isPin₂ (true :: eraseNth false w' m)
                  (dDrop D₁ isPin₁ m xp) (xpref * xa * xrest)) := fun m hm ↦ by
            rw [Finset.mem_range] at hm
            exact pullR 0 (eraseNth false w' m)
              (by rw [count_eraseNth_self false w' m hm]
                  exact dDrop_hasPinCount D₁ isPin₁ hpf₁ hp_hpc m)
              (dDrop_mem_gradeBy D₁ isPin₁ hp_g m) hpref_pc hpref_g (ofPath_mul_vertexIdempotent s.pref)
              (by rw [count_eraseNth_ne (by decide) w' m]; exact hrest_hpc)
              (vertexIdempotent_mul_ofPath s.rest)
          have hsQ : ∀ m ∈ Finset.range (w'.count true),
              f₂.toAlgebraHom (xpref * xa) *
                shuffleLiftLin2 D₁ D₂ isPin₁ isPin₂ f₁ f₂ (embedShuffle2 isPin₁ isPin₂ (eraseNth true w' m)
                  xp (dDrop D₂ isPin₂ m xrest)) =
              ((dp * (dpref + da)).negOnePow : ℤ) •
                shuffleLiftLin2 D₁ D₂ isPin₁ isPin₂ f₁ f₂ (embedShuffle2 isPin₁ isPin₂ (true :: eraseNth true w' m)
                  xp (xpref * xa * dDrop D₂ isPin₂ m xrest)) := fun m hm ↦ by
            rw [Finset.mem_range] at hm
            exact pullR 0 (eraseNth true w' m)
              (by rw [count_eraseNth_ne (by decide) w' m]; exact hp_hpc) hp_g
              hpref_pc hpref_g (ofPath_mul_vertexIdempotent s.pref)
              (by rw [count_eraseNth_self true w' m hm]
                  exact dDrop_hasPinCount D₂ isPin₂ hpf₂ hrest_hpc m)
              (by rw [dDrop_ofPath]; exact dDropPath_left_idem D₂ isPin₂ s.rest m)
          have heq1 : ((dp * (dpref + da)).negOnePow : ℤ) * ((dp * (dpref + 1 + da)).negOnePow : ℤ) =
              (dp.negOnePow : ℤ) := by
            rw [← sgn_add]; exact sgn_eq_of_even_sub ⟨dp * (dpref + da), by ring⟩
          have heq2 : ((dp * (dpref + da)).negOnePow : ℤ) * (dpref.negOnePow : ℤ) *
              ((dp * (dpref + da + 1)).negOnePow : ℤ) = (dp.negOnePow : ℤ) * (dpref.negOnePow : ℤ) := by
            simp only [← sgn_add]; exact sgn_eq_of_even_sub ⟨dp * (dpref + da), by ring⟩
          have heq3 : ((dp * (dpref + da)).negOnePow : ℤ) * ((dpref + da).negOnePow : ℤ) *
              (((dp + 1) * (dpref + da)).negOnePow : ℤ) = 1 := by
            simp only [← sgn_add]
            exact sgn_eq_of_even_sub (b := 0) ⟨(dp + 1) * (dpref + da), by ring⟩
          have heq4 : ((dp * (dpref + da)).negOnePow : ℤ) * ((dpref + da).negOnePow : ℤ) *
              (dp.negOnePow : ℤ) * ((dp * (dpref + da)).negOnePow : ℤ) =
              (dp.negOnePow : ℤ) * ((dpref + da).negOnePow : ℤ) := by
            simp only [← sgn_add]; exact sgn_eq_of_even_sub ⟨dp * (dpref + da), by ring⟩
          have hsP' : ∑ m ∈ Finset.range (w'.count false),
              (((dp * (dpref + da)).negOnePow : ℤ) * ((dpref + da).negOnePow : ℤ)) •
                (f₂.toAlgebraHom (xpref * xa) *
                  shuffleLiftLin2 D₁ D₂ isPin₁ isPin₂ f₁ f₂ (embedShuffle2 isPin₁ isPin₂ (eraseNth false w' m)
                    (dDrop D₁ isPin₁ m xp) xrest)) =
              ∑ m ∈ Finset.range (w'.count false),
                shuffleLiftLin2 D₁ D₂ isPin₁ isPin₂ f₁ f₂ (embedShuffle2 isPin₁ isPin₂ (true :: eraseNth false w' m)
                  (dDrop D₁ isPin₁ m xp) (xpref * xa * xrest)) :=
            Finset.sum_congr rfl fun m hm ↦ by
              rw [hsP m hm, smul_smul, heq3, one_zsmul]
          have hsQ' : ∑ m ∈ Finset.range (w'.count true),
              (((dp * (dpref + da)).negOnePow : ℤ) * ((dpref + da).negOnePow : ℤ) * (dp.negOnePow : ℤ)) •
                (f₂.toAlgebraHom (xpref * xa) *
                  shuffleLiftLin2 D₁ D₂ isPin₁ isPin₂ f₁ f₂ (embedShuffle2 isPin₁ isPin₂ (eraseNth true w' m)
                    xp (dDrop D₂ isPin₂ m xrest))) =
              ∑ m ∈ Finset.range (w'.count true),
                (dp.negOnePow : ℤ) •
                  shuffleLiftLin2 D₁ D₂ isPin₁ isPin₂ f₁ f₂ (embedShuffle2 isPin₁ isPin₂ (true :: eraseNth true w' m)
                    xp (dDrop D₂ isPin₂ (m + 1) (ofPath ⟨k, l, q⟩))) :=
            Finset.sum_congr rfl fun m hm ↦ by
              rw [hsQ m hm, smul_smul, heq4,
                hdds_q m, map_zsmul, map_zsmul, smul_smul]
          rw [hdk_q, hdd0_q, hq_eq]
          simp only [map_add, map_zsmul, smul_add, smul_smul, ← mul_assoc, ← mul_add dp dpref da]
          rw [hsP', hsQ', heq1, heq2, heq3, heq4, one_zsmul, hq_eq]
          dsimp only [dp, xp]
          simp only [Nat.add_comm _ 1]
          abel
    rw [shuffleLiftLin2_single D₁ D₂ isPin₁ isPin₂]
    exact hd_all w p q hp hq

/-- Universal property of `shuffleDGA2`: any pair of DG algebra homomorphisms `f₁, f₂ : D₁ → E`
that graded-commute whenever either factor is pin-free glue to a strict DG algebra homomorphism
`shuffleDGA2 → E`. -/
def shuffleLiftPair2 {hpf₁ : ∀ {i j : Fin n₁} (e : Q₁.Hom i j), IsPinFree isPin₁ (D₁.boundary e)} {hpf₂ : ∀ {i j : Fin n₂} (e : Q₂.Hom i j), IsPinFree isPin₂ (D₂.boundary e)}
    {E : DifferentialGradedAlgebra.{0, 0} R} (f₁ : D₁.algebra.Hom E) (f₂ : D₂.algebra.Hom E)
    (hcomm : ∀ (p : TauCeti.Quiver.TotalPath (Fin n₁)) (q : TauCeti.Quiver.TotalPath (Fin n₂)),
      pinCount isPin₁ p.2.2 = 0 ∨ pinCount isPin₂ q.2.2 = 0 →
      f₂.toAlgebraHom (ofPath q) * f₁.toAlgebraHom (ofPath p) =
        ((p.2.2.addWeight D₁.degree * q.2.2.addWeight D₂.degree).negOnePow : ℤ) •
          (f₁.toAlgebraHom (ofPath p) * f₂.toAlgebraHom (ofPath q))) :
    (shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).Hom E :=
  let h := shuffleLiftPair2_proofs D₁ D₂ isPin₁ isPin₂ (hpf₁ := hpf₁) (hpf₂ := hpf₂) f₁ f₂ hcomm
  letI : Ring (ShuffleIdx2 isPin₁ isPin₂ →₀ R) := shuffleRing2 D₁ D₂ isPin₁ isPin₂
  letI : Algebra R (ShuffleIdx2 isPin₁ isPin₂ →₀ R) := shuffleAlgebra2 D₁ D₂ isPin₁ isPin₂
  { toAlgebraHom :=
      { toFun := shuffleLiftLin2 D₁ D₂ isPin₁ isPin₂ f₁ f₂
        map_one' := h.1
        map_mul' := h.2.1
        map_zero' := map_zero _
        map_add' := map_add _
        commutes' := fun r ↦ by
          change shuffleLiftLin2 D₁ D₂ isPin₁ isPin₂ f₁ f₂ (r • shuffleOne2 R isPin₁ isPin₂) = algebraMap R E.A r
          rw [map_smul, h.1, ← Algebra.algebraMap_eq_smul_one] }
    map_grading := h.2.2.1
    map_d := h.2.2.2 }

lemma shuffleLiftPair2_single
    {hpf₁ : ∀ {i j : Fin n₁} (e : Q₁.Hom i j), IsPinFree isPin₁ (D₁.boundary e)} {hpf₂ : ∀ {i j : Fin n₂} (e : Q₂.Hom i j), IsPinFree isPin₂ (D₂.boundary e)}
    {E : DifferentialGradedAlgebra.{0, 0} R} (f₁ : D₁.algebra.Hom E) (f₂ : D₂.algebra.Hom E) (hcomm)
    (s : ShuffleIdx2 isPin₁ isPin₂) :
    (shuffleLiftPair2 D₁ D₂ isPin₁ isPin₂ (hpf₁ := hpf₁) (hpf₂ := hpf₂) f₁ f₂ hcomm).toAlgebraHom
      (Finsupp.single s 1) =
      evalShuffle2 D₁ D₂ isPin₁ isPin₂ f₁ f₂ s.1.1 s.1.2.1 s.1.2.2 s.2.1 s.2.2 :=
  shuffleLiftLin2_single D₁ D₂ isPin₁ isPin₂ f₁ f₂ s

private lemma shuffleDgaHom2_ext {A B : DifferentialGradedAlgebra.{0, 0} R} {f g : A.Hom B}
    (h : f.toAlgebraHom = g.toAlgebraHom) : f = g := by
  cases f; cases g; congr

lemma shuffleLiftPair2_comp_inclL2
    (hpf₁ : ∀ {i j : Fin n₁} (e : Q₁.Hom i j), IsPinFree isPin₁ (D₁.boundary e)) (hpf₂ : ∀ {i j : Fin n₂} (e : Q₂.Hom i j), IsPinFree isPin₂ (D₂.boundary e))
    {E : DifferentialGradedAlgebra.{0, 0} R} (f₁ : D₁.algebra.Hom E) (f₂ : D₂.algebra.Hom E) (hcomm) :
    (shuffleLiftPair2 D₁ D₂ isPin₁ isPin₂ (hpf₁ := hpf₁) (hpf₂ := hpf₂) f₁ f₂ hcomm).comp
      (shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂) = f₁ := by
  apply shuffleDgaHom2_ext
  apply AlgHom.toLinearMap_injective
  apply (pathAlgebraBasis R (Fin n₁)).ext
  intro p
  rw [coe_pathAlgebraBasis]
  change shuffleLiftLin2 D₁ D₂ isPin₁ isPin₂ f₁ f₂
    ((shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom (ofPath p)) = f₁.toAlgebraHom (ofPath p)
  rw [shuffleInclL2_ofPath, one_def, map_sum, map_sum]
  have hterm : ∀ (m : ℕ) (p : TauCeti.Quiver.TotalPath (Fin n₁)) (j : Fin n₂)
      (hp : pinCount isPin₁ p.2.2 = (List.replicate m false).count false)
      (hj : pinCount isPin₂ (Quiver.Path.nil (a := j)) = (List.replicate m false).count true),
      evalShuffle2 D₁ D₂ isPin₁ isPin₂ f₁ f₂ (List.replicate m false) p ⟨j, j, .nil⟩ hp hj =
        f₁.toAlgebraHom (ofPath p) * f₂.toAlgebraHom (vertexIdempotent R j) := by
    intro m
    induction m with
    | zero => intro p j _ _; rw [vertexIdempotent_eq_ofPath]; rfl
    | succ m ih =>
      rintro ⟨i, k, p⟩ j hp hj
      simp only [List.replicate_succ]
      dsimp only [evalShuffle2]
      set s := splitFirstPin isPin₁ p (by simp at hp; omega)
      rw [ih ⟨i, s.mid₁, s.rest⟩ j _ _, ← mul_assoc, ← map_mul, ← s.ofPath_eq (R := R)]
  have hsum : ∑ j : Fin n₂, shuffleLiftLin2 D₁ D₂ isPin₁ isPin₂ f₁ f₂
      (embedShuffle2 isPin₁ isPin₂ (List.replicate (pinCount isPin₁ p.2.2) false) (ofPath p)
        (vertexIdempotent R j)) =
      ∑ j : Fin n₂, f₁.toAlgebraHom (ofPath p) * f₂.toAlgebraHom (vertexIdempotent R j) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [vertexIdempotent_eq_ofPath,
        shuffleLiftLin2_embed_ofPath D₁ D₂ isPin₁ isPin₂ f₁ f₂ _ p ⟨j, j, .nil⟩
          (by simp [List.count_replicate]) (by simp [List.count_replicate])]
      rw [← vertexIdempotent_eq_ofPath]
      exact hterm _ p j _ _
  rw [hsum, ← Finset.mul_sum, ← map_sum, ← one_def, map_one, mul_one]

lemma shuffleLiftPair2_comp_inclR2
    (hpf₁ : ∀ {i j : Fin n₁} (e : Q₁.Hom i j), IsPinFree isPin₁ (D₁.boundary e)) (hpf₂ : ∀ {i j : Fin n₂} (e : Q₂.Hom i j), IsPinFree isPin₂ (D₂.boundary e))
    {E : DifferentialGradedAlgebra.{0, 0} R} (f₁ : D₁.algebra.Hom E) (f₂ : D₂.algebra.Hom E) (hcomm) :
    (shuffleLiftPair2 D₁ D₂ isPin₁ isPin₂ (hpf₁ := hpf₁) (hpf₂ := hpf₂) f₁ f₂ hcomm).comp
      (shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂) = f₂ := by
  apply shuffleDgaHom2_ext
  apply AlgHom.toLinearMap_injective
  apply (pathAlgebraBasis R (Fin n₂)).ext
  intro q
  rw [coe_pathAlgebraBasis]
  change shuffleLiftLin2 D₁ D₂ isPin₁ isPin₂ f₁ f₂
    ((shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom (ofPath q)) = f₂.toAlgebraHom (ofPath q)
  rw [shuffleInclR2_ofPath, one_def, map_sum, LinearMap.sum_apply, map_sum]
  have hterm : ∀ (m : ℕ) (i : Fin n₁) (q : TauCeti.Quiver.TotalPath (Fin n₂))
      (hi : pinCount isPin₁ (Quiver.Path.nil (a := i)) = (List.replicate m true).count false)
      (hq : pinCount isPin₂ q.2.2 = (List.replicate m true).count true),
      evalShuffle2 D₁ D₂ isPin₁ isPin₂ f₁ f₂ (List.replicate m true) ⟨i, i, .nil⟩ q hi hq =
        f₁.toAlgebraHom (vertexIdempotent R i) * f₂.toAlgebraHom (ofPath q) := by
    intro m
    induction m with
    | zero => intro i q _ _; rw [vertexIdempotent_eq_ofPath]; rfl
    | succ m ih =>
      rintro i ⟨j, k, q⟩ hi hq
      simp only [List.replicate_succ]
      dsimp only [evalShuffle2]
      set s := splitFirstPin isPin₂ q (by simp at hq; omega)
      rw [Quiver.Path.addWeight_nil, zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul,
        ih i ⟨j, s.mid₁, s.rest⟩ _ _, ← mul_assoc]
      have hhead : (ofPath ⟨s.mid₂, k, s.pref⟩ * ofArrow s.arrow : pathAlgebra R (Fin n₂)) =
          ofPath ⟨s.mid₁, k, s.arrow.toPath.comp s.pref⟩ := by
        rw [ofArrow_eq_ofPath, ofPath_mul_ofPath_of_comp]
      rw [vertexIdempotent_eq_ofPath, hhead,
        hcomm ⟨i, i, .nil⟩ ⟨s.mid₁, k, s.arrow.toPath.comp s.pref⟩ (Or.inl rfl),
        Quiver.Path.addWeight_nil, zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul,
        ← hhead, mul_assoc, ← map_mul, ← s.ofPath_eq (R := R)]
  have hsum : ∑ i : Fin n₁, shuffleLiftLin2 D₁ D₂ isPin₁ isPin₂ f₁ f₂
      (embedShuffle2 isPin₁ isPin₂ (List.replicate (pinCount isPin₂ q.2.2) true)
        (vertexIdempotent R i) (ofPath q)) =
      ∑ i : Fin n₁, f₁.toAlgebraHom (vertexIdempotent R i) * f₂.toAlgebraHom (ofPath q) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [vertexIdempotent_eq_ofPath,
        shuffleLiftLin2_embed_ofPath D₁ D₂ isPin₁ isPin₂ f₁ f₂ _ ⟨i, i, .nil⟩ q
          (by simp [List.count_replicate]) (by simp [List.count_replicate])]
      rw [← vertexIdempotent_eq_ofPath]
      exact hterm _ i q _ _
  rw [hsum, ← Finset.sum_mul, ← map_sum, ← one_def, map_one, one_mul]

/-- Two DG algebra homomorphisms out of `shuffleDGA2` agree iff they agree on `shuffleInclL2` and
`shuffleInclR2`. -/
lemma shuffleHom2_ext
    (hpf₁ : ∀ {i j : Fin n₁} (e : Q₁.Hom i j), IsPinFree isPin₁ (D₁.boundary e)) (hpf₂ : ∀ {i j : Fin n₂} (e : Q₂.Hom i j), IsPinFree isPin₂ (D₂.boundary e))
    {E : DifferentialGradedAlgebra.{0, 0} R}
    {g₁ g₂ : (shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).Hom E}
    (hL : g₁.comp (shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂) = g₂.comp (shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂))
    (hR : g₁.comp (shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂) = g₂.comp (shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂)) :
    g₁ = g₂ := by
  have heL : ∀ x, g₁.toAlgebraHom ((shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom x) =
      g₂.toAlgebraHom ((shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom x) := fun x ↦
    congrArg (fun f ↦ f.toAlgebraHom x) hL
  have heR : ∀ y, g₁.toAlgebraHom ((shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom y) =
      g₂.toAlgebraHom ((shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom y) := fun y ↦
    congrArg (fun f ↦ f.toAlgebraHom y) hR
  have hsingle : ∀ (w : List Bool) (p : TauCeti.Quiver.TotalPath (Fin n₁)) (q : TauCeti.Quiver.TotalPath (Fin n₂))
      (hp : pinCount isPin₁ p.2.2 = w.count false) (hq : pinCount isPin₂ q.2.2 = w.count true),
      g₁.toAlgebraHom (Finsupp.single ⟨(w, p, q), hp, hq⟩ 1) =
        g₂.toAlgebraHom (Finsupp.single ⟨(w, p, q), hp, hq⟩ 1) := by
    intro w
    induction w with
    | nil =>
      intro p q hp hq
      have heq : (Finsupp.single ⟨([], p, q), hp, hq⟩ 1 : (shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).A) =
          (shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom (ofPath p) *
            (shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom (ofPath q) := by
        rw [shuffleInclL2_mul_inclR2_ofPath]
        have hp0 : pinCount isPin₁ p.2.2 = 0 := hp
        have hq0 : pinCount isPin₂ q.2.2 = 0 := hq
        rw [show List.replicate (pinCount isPin₁ p.2.2) false ++
              List.replicate (pinCount isPin₂ q.2.2) true = [] by rw [hp0, hq0]; rfl,
            embedShuffle2_ofPath [] p q ⟨hp, hq⟩]
      rw [heq, map_mul, map_mul, heL, heR]
    | cons b w' ih =>
      cases b
      · rintro ⟨i, j, p⟩ q hp hq
        set s := splitFirstPin isPin₁ p (by simp at hp; omega)
        have hrest_pc : pinCount isPin₁ s.rest = w'.count false := by
          have := s.pinCount_eq; simp only [List.count_cons_self] at hp; omega
        have hq_pc : pinCount isPin₂ q.2.2 = w'.count true := by simpa using hq
        have hhead_pc : HasPinCount (R := R) isPin₁ 1 (ofPath ⟨s.mid₂, j, s.pref⟩ * ofArrow s.arrow) := by
          have ha : HasPinCount (R := R) isPin₁ 1 (ofArrow s.arrow) := by
            simpa [s.hpin] using HasPinCount.ofArrow (R := R) isPin₁ s.arrow
          simpa using (HasPinCount.ofPath (R := R) ⟨s.mid₂, j, s.pref⟩ s.hpref).mul ha
        have h1_eq : (embedShuffle2 isPin₁ isPin₂ (List.replicate 1 false)
              (ofPath ⟨s.mid₂, j, s.pref⟩ * ofArrow s.arrow) 1) =
            (shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom
              (ofPath ⟨s.mid₂, j, s.pref⟩ * ofArrow s.arrow) :=
          (shuffleInclL2_of_hasPinCount D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ hhead_pc).symm
        let lhs : (shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).A :=
          Finsupp.single ⟨(false :: w', ⟨i, j, p⟩, q), hp, hq⟩ 1
        let mid : (shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).A :=
          (shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom
            (ofPath ⟨s.mid₂, j, s.pref⟩ * ofArrow s.arrow)
        let rhs : (shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).A :=
          Finsupp.single ⟨(w', ⟨i, s.mid₁, s.rest⟩, q), hrest_pc, hq_pc⟩ 1
        have heq : lhs = mid * rhs := by
          change Finsupp.single ⟨(false :: w', ⟨i, j, p⟩, q), hp, hq⟩ 1 =
            shuffleMulBil2 D₁ D₂ isPin₁ isPin₂
              ((shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom
                (ofPath ⟨s.mid₂, j, s.pref⟩ * ofArrow s.arrow))
              (Finsupp.single ⟨(w', ⟨i, s.mid₁, s.rest⟩, q), hrest_pc, hq_pc⟩ 1)
          rw [← h1_eq, ← embedShuffle2_ofPath w' ⟨i, s.mid₁, s.rest⟩ q ⟨hrest_pc, hq_pc⟩]
          rw [shuffleMulBil2_embed D₁ D₂ isPin₁ isPin₂
            (by simpa [List.count_replicate] using hhead_pc)
            (by simpa [List.count_replicate] using HasPinCount.one (R := R) isPin₂)
            (HasPinCount.ofPath _ hrest_pc) (HasPinCount.ofPath _ hq_pc)
            (SetLike.one_mem_graded _) (ofPath_mem_gradeBy D₁.degree _),
            ← s.ofPath_eq (R := R), one_mul]
          simp only [zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul, List.replicate_one,
            List.singleton_append]
          exact (embedShuffle2_ofPath (false :: w') ⟨i, j, p⟩ q ⟨hp, hq⟩).symm
        change g₁.toAlgebraHom lhs = g₂.toAlgebraHom lhs
        rw [heq, map_mul, map_mul, heL, ih ⟨i, s.mid₁, s.rest⟩ q hrest_pc hq_pc]
      · rintro p ⟨k, l, q⟩ hp hq
        set s := splitFirstPin isPin₂ q (by simp at hq; omega)
        have hrest_pc : pinCount isPin₂ s.rest = w'.count true := by
          have := s.pinCount_eq; simp only [List.count_cons_self] at hq; omega
        have hp_pc : pinCount isPin₁ p.2.2 = w'.count false := by simpa using hp
        have hhead_pc : HasPinCount (R := R) isPin₂ 1 (ofPath ⟨s.mid₂, l, s.pref⟩ * ofArrow s.arrow) := by
          have ha : HasPinCount (R := R) isPin₂ 1 (ofArrow s.arrow) := by
            simpa [s.hpin] using HasPinCount.ofArrow (R := R) isPin₂ s.arrow
          simpa using (HasPinCount.ofPath (R := R) ⟨s.mid₂, l, s.pref⟩ s.hpref).mul ha
        have h1_eq : (embedShuffle2 isPin₁ isPin₂ (List.replicate 1 true) 1
              (ofPath ⟨s.mid₂, l, s.pref⟩ * ofArrow s.arrow)) =
            (shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom
              (ofPath ⟨s.mid₂, l, s.pref⟩ * ofArrow s.arrow) :=
          (shuffleInclR2_of_hasPinCount D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ hhead_pc).symm
        let lhs : (shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).A :=
          Finsupp.single ⟨(true :: w', p, ⟨k, l, q⟩), hp, hq⟩ 1
        let mid : (shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).A :=
          (shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom
            (ofPath ⟨s.mid₂, l, s.pref⟩ * ofArrow s.arrow)
        let rhs : (shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).A :=
          Finsupp.single ⟨(w', p, ⟨k, s.mid₁, s.rest⟩), hp_pc, hrest_pc⟩ 1
        have heq : lhs =
            ((p.2.2.addWeight D₁.degree * (s.pref.addWeight D₂.degree + D₂.degree s.arrow)).negOnePow : ℤ) •
              (mid * rhs) := by
          change (Finsupp.single (α := ShuffleIdx2 isPin₁ isPin₂) ⟨(true :: w', p, ⟨k, l, q⟩), hp, hq⟩ 1 :
                ShuffleIdx2 isPin₁ isPin₂ →₀ R) =
            _ • shuffleMulBil2 D₁ D₂ isPin₁ isPin₂
              ((shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom
                (ofPath ⟨s.mid₂, l, s.pref⟩ * ofArrow s.arrow))
              (Finsupp.single (α := ShuffleIdx2 isPin₁ isPin₂) ⟨(w', p, ⟨k, s.mid₁, s.rest⟩), hp_pc, hrest_pc⟩ 1)
          rw [← h1_eq, ← embedShuffle2_ofPath w' p ⟨k, s.mid₁, s.rest⟩ ⟨hp_pc, hrest_pc⟩]
          rw [shuffleMulBil2_embed D₁ D₂ isPin₁ isPin₂
            (by simpa [List.count_replicate] using HasPinCount.one (R := R) isPin₁)
            (by simpa [List.count_replicate] using hhead_pc)
            (HasPinCount.ofPath _ hp_pc) (HasPinCount.ofPath _ hrest_pc)
            (SetLike.mul_mem_graded (ofPath_mem_gradeBy (k := R) D₂.degree _) (ofArrow_mem_gradeBy D₂.degree _))
            (ofPath_mem_gradeBy (k := R) D₁.degree p),
            ← s.ofPath_eq (R := R), one_mul, mul_comm (s.pref.addWeight D₂.degree + D₂.degree s.arrow),
            sgn_smul_smul, List.replicate_one, List.singleton_append]
          exact (embedShuffle2_ofPath (true :: w') p ⟨k, l, q⟩ ⟨hp, hq⟩).symm
        change g₁.toAlgebraHom lhs = g₂.toAlgebraHom lhs
        rw [heq, map_zsmul, map_zsmul, map_mul, map_mul, heR,
          ih p ⟨k, s.mid₁, s.rest⟩ hp_pc hrest_pc]
  apply shuffleDgaHom2_ext
  apply AlgHom.ext
  intro a
  refine Finsupp.induction_linear a (by simp)
    (fun x y hx hy ↦ by simp only [map_add, hx, hy]) (fun ⟨⟨w, p, q⟩, hp, hq⟩ r ↦ ?_)
  rw [show (Finsupp.single ⟨(w, p, q), hp, hq⟩ r : ShuffleIdx2 isPin₁ isPin₂ →₀ R) =
      r • Finsupp.single ⟨(w, p, q), hp, hq⟩ 1 by simp]
  change g₁.toAlgebraHom (r • Finsupp.single ⟨(w, p, q), hp, hq⟩ 1) =
    g₂.toAlgebraHom (r • Finsupp.single ⟨(w, p, q), hp, hq⟩ 1)
  rw [map_smul, map_smul, hsingle w p q hp hq]

end Universal2


/-! ## Section 7: Swap isomorphism, diagonal comparison, and `GradedVertexBasis` -/

section SwapAndDiag

variable {R : Type} [CommRing R]

section Swap

variable {n₁ n₂ : ℕ} [Q₁ : Quiver.{0} (Fin n₁)] [Q₂ : Quiver.{0} (Fin n₂)]
  (D₁ : QuiverDGData R (n := n₁)) (D₂ : QuiverDGData R (n := n₂))
  (isPin₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → Bool)
  (isPin₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → Bool)
  (hpf₁ : ∀ {i j : Fin n₁} (e : Q₁.Hom i j), IsPinFree isPin₁ (D₁.boundary e))
  (hpf₂ : ∀ {i j : Fin n₂} (e : Q₂.Hom i j), IsPinFree isPin₂ (D₂.boundary e))

/-- Swap isomorphism `shuffleDGA2 D₁ D₂ ≃ shuffleDGA2 D₂ D₁`. -/
def shuffleSwap2 :
    (shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).Hom (shuffleDGA2 D₂ D₁ isPin₂ isPin₁ hpf₂ hpf₁) :=
  shuffleLiftPair2 D₁ D₂ isPin₁ isPin₂ (hpf₁ := hpf₁) (hpf₂ := hpf₂)
    (shuffleInclR2 D₂ D₁ isPin₂ isPin₁ hpf₂ hpf₁)
    (shuffleInclL2 D₂ D₁ isPin₂ isPin₁ hpf₂ hpf₁)
    (fun p q hpq ↦ by
      have h := shuffleInclL2_comm_R2_ofPath D₂ D₁ isPin₂ isPin₁ hpf₂ hpf₁ q p hpq.symm
      rw [h, mul_comm, sgn_smul_smul])

lemma shuffleSwap2_comp_inclL2 :
    (shuffleSwap2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).comp (shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂) =
      shuffleInclR2 D₂ D₁ isPin₂ isPin₁ hpf₂ hpf₁ :=
  shuffleLiftPair2_comp_inclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ _ _ _

lemma shuffleSwap2_comp_inclR2 :
    (shuffleSwap2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).comp (shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂) =
      shuffleInclL2 D₂ D₁ isPin₂ isPin₁ hpf₂ hpf₁ :=
  shuffleLiftPair2_comp_inclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ _ _ _

lemma shuffleSwap2_comp_swap2 :
    (shuffleSwap2 D₂ D₁ isPin₂ isPin₁ hpf₂ hpf₁).comp (shuffleSwap2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂) =
      (shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).idHom := by
  refine shuffleHom2_ext D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ ?_ ?_
  · apply shuffleDgaHom2_ext
    apply AlgHom.ext; intro x
    change (shuffleSwap2 D₂ D₁ isPin₂ isPin₁ hpf₂ hpf₁).toAlgebraHom
        ((shuffleSwap2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom
          ((shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom x)) =
      (shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom x
    rw [show (shuffleSwap2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom
          ((shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom x) =
        (shuffleInclR2 D₂ D₁ isPin₂ isPin₁ hpf₂ hpf₁).toAlgebraHom x from
      congrArg (fun f ↦ f.toAlgebraHom x) (shuffleSwap2_comp_inclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂)]
    exact congrArg (fun f ↦ f.toAlgebraHom x) (shuffleSwap2_comp_inclR2 D₂ D₁ isPin₂ isPin₁ hpf₂ hpf₁)
  · apply shuffleDgaHom2_ext
    apply AlgHom.ext; intro y
    change (shuffleSwap2 D₂ D₁ isPin₂ isPin₁ hpf₂ hpf₁).toAlgebraHom
        ((shuffleSwap2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom
          ((shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom y)) =
      (shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom y
    rw [show (shuffleSwap2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom
          ((shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom y) =
        (shuffleInclL2 D₂ D₁ isPin₂ isPin₁ hpf₂ hpf₁).toAlgebraHom y from
      congrArg (fun f ↦ f.toAlgebraHom y) (shuffleSwap2_comp_inclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂)]
    exact congrArg (fun f ↦ f.toAlgebraHom y) (shuffleSwap2_comp_inclL2 D₂ D₁ isPin₂ isPin₁ hpf₂ hpf₁)

/-- Explicit action of `shuffleSwap2` on a basis index `(w, p, q)`. -/
lemma shuffleSwap2_single (w : List Bool) (p : TauCeti.Quiver.TotalPath (Fin n₁))
    (q : TauCeti.Quiver.TotalPath (Fin n₂))
    (hp : pinCount isPin₁ p.2.2 = w.count false) (hq : pinCount isPin₂ q.2.2 = w.count true) :
    (shuffleSwap2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom
        (Finsupp.single (⟨(w, p, q), hp, hq⟩ : ShuffleIdx2 isPin₁ isPin₂) 1) =
      ((p.2.2.addWeight D₁.degree * q.2.2.addWeight D₂.degree).negOnePow : ℤ) •
        Finsupp.single (⟨(w.map (!·), q, p),
          by rw [hq]; clear hq hp; induction w with
            | nil => rfl
            | cons b ws ih => cases b <;> simp [ih],
          by rw [hp]; clear hq hp; induction w with
            | nil => rfl
            | cons b ws ih => cases b <;> simp [ih]⟩ : ShuffleIdx2 isPin₂ isPin₁) 1 := by
  have hcount_f : ∀ u : List Bool, (u.map (!·)).count false = u.count true := by
    intro u; induction u with | nil => rfl | cons b us ih => cases b <;> simp [ih]
  have hcount_t : ∀ u : List Bool, (u.map (!·)).count true = u.count false := by
    intro u; induction u with | nil => rfl | cons b us ih => cases b <;> simp [ih]
  induction w generalizing p q with
  | nil =>
    have hp0 : pinCount isPin₁ p.2.2 = 0 := hp
    have hq0 : pinCount isPin₂ q.2.2 = 0 := hq
    have heq : (Finsupp.single (⟨([], p, q), hp, hq⟩ : ShuffleIdx2 isPin₁ isPin₂) 1 :
          (shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).A) =
        (shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom (ofPath p) *
          (shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom (ofPath q) := by
      rw [shuffleInclL2_mul_inclR2_ofPath]
      rw [show List.replicate (pinCount isPin₁ p.2.2) false ++ List.replicate (pinCount isPin₂ q.2.2) true = [] by rw [hp0, hq0]; rfl]
      exact (embedShuffle2_ofPath [] p q ⟨hp, hq⟩).symm
    have hL : (shuffleSwap2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom
        ((shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom (ofPath p)) =
        (shuffleInclR2 D₂ D₁ isPin₂ isPin₁ hpf₂ hpf₁).toAlgebraHom (ofPath p) :=
      congrArg (fun f ↦ f.toAlgebraHom (ofPath p)) (shuffleSwap2_comp_inclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂)
    have hR : (shuffleSwap2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom
        ((shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom (ofPath q)) =
        (shuffleInclL2 D₂ D₁ isPin₂ isPin₁ hpf₂ hpf₁).toAlgebraHom (ofPath q) :=
      congrArg (fun f ↦ f.toAlgebraHom (ofPath q)) (shuffleSwap2_comp_inclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂)
    rw [heq, map_mul, hL, hR, shuffleInclR2_mul_inclL2_ofPath, mul_comm (q.2.2.addWeight D₂.degree)]
    rw [show List.replicate (pinCount isPin₁ p.2.2) true ++ List.replicate (pinCount isPin₂ q.2.2) false = [] by rw [hp0, hq0]; rfl]
    rw [embedShuffle2_ofPath [] q p ⟨hq, hp⟩]; rfl
  | cons b w' ih =>
    cases b
    · rcases p with ⟨i, j, p⟩
      set s := splitFirstPin isPin₁ p (by simp at hp; omega)
      have hrest_pc : pinCount isPin₁ s.rest = w'.count false := by
        have := s.pinCount_eq; simp only [List.count_cons_self] at hp; omega
      have hq_pc : pinCount isPin₂ q.2.2 = w'.count true := by simpa using hq
      have hhead_pc : HasPinCount (R := R) isPin₁ 1 (ofPath ⟨s.mid₂, j, s.pref⟩ * ofArrow s.arrow) := by
        have ha : HasPinCount (R := R) isPin₁ 1 (ofArrow s.arrow) := by
          simpa [s.hpin] using HasPinCount.ofArrow (R := R) isPin₁ s.arrow
        simpa using (HasPinCount.ofPath (R := R) ⟨s.mid₂, j, s.pref⟩ s.hpref).mul ha
      have hhead_g : (ofPath ⟨s.mid₂, j, s.pref⟩ * ofArrow s.arrow : pathAlgebra R (Fin n₁)) ∈
          gradeBy R D₁.degree (s.pref.addWeight D₁.degree + D₁.degree s.arrow) :=
        SetLike.mul_mem_graded (ofPath_mem_gradeBy (k := R) D₁.degree ⟨s.mid₂, j, s.pref⟩)
          (ofArrow_mem_gradeBy D₁.degree s.arrow)
      let rhs : (shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).A :=
        Finsupp.single (⟨(w', ⟨i, s.mid₁, s.rest⟩, q), hrest_pc, hq_pc⟩ : ShuffleIdx2 isPin₁ isPin₂) 1
      have heq : (Finsupp.single (⟨(false :: w', ⟨i, j, p⟩, q), hp, hq⟩ : ShuffleIdx2 isPin₁ isPin₂) 1 :
            (shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).A) =
          (shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom
              (ofPath ⟨s.mid₂, j, s.pref⟩ * ofArrow s.arrow) * rhs := by
        change _ = shuffleMulBil2 D₁ D₂ isPin₁ isPin₂ _ _
        dsimp only [rhs]
        rw [shuffleInclL2_of_hasPinCount D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ hhead_pc,
          ← embedShuffle2_ofPath w' ⟨i, s.mid₁, s.rest⟩ q ⟨hrest_pc, hq_pc⟩,
          shuffleMulBil2_embed D₁ D₂ isPin₁ isPin₂
            (by simpa [List.count_replicate] using hhead_pc)
            (by simpa [List.count_replicate] using HasPinCount.one (R := R) isPin₂)
            (HasPinCount.ofPath _ hrest_pc) (HasPinCount.ofPath _ hq_pc)
            (SetLike.one_mem_graded _) (ofPath_mem_gradeBy D₁.degree _),
          ← s.ofPath_eq (R := R), one_mul]
        simp only [zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul, List.replicate_one, List.singleton_append]
        exact (embedShuffle2_ofPath (false :: w') ⟨i, j, p⟩ q ⟨hp, hq⟩).symm
      have hL : (shuffleSwap2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom
          ((shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom
            (ofPath ⟨s.mid₂, j, s.pref⟩ * ofArrow s.arrow)) =
          (shuffleInclR2 D₂ D₁ isPin₂ isPin₁ hpf₂ hpf₁).toAlgebraHom
            (ofPath ⟨s.mid₂, j, s.pref⟩ * ofArrow s.arrow) :=
        congrArg (fun f ↦ f.toAlgebraHom (ofPath ⟨s.mid₂, j, s.pref⟩ * ofArrow s.arrow))
          (shuffleSwap2_comp_inclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂)
      rw [heq, map_mul, hL]
      dsimp only [rhs]
      rw [ih ⟨i, s.mid₁, s.rest⟩ q hrest_pc hq_pc, mul_smul_comm]
      change _ • shuffleMulBil2 D₂ D₁ isPin₂ isPin₁ _ _ = _
      rw [shuffleInclR2_of_hasPinCount D₂ D₁ isPin₂ isPin₁ hpf₂ hpf₁ hhead_pc,
        ← embedShuffle2_ofPath (w'.map (!·)) q ⟨i, s.mid₁, s.rest⟩
          ⟨(hcount_f w').symm ▸ hq_pc, (hcount_t w').symm ▸ hrest_pc⟩,
        shuffleMulBil2_embed D₂ D₁ isPin₂ isPin₁
          (by simpa [List.count_replicate] using HasPinCount.one (R := R) isPin₂)
          (by simpa [List.count_replicate] using hhead_pc)
          (HasPinCount.ofPath _ (by rw [hcount_f]; exact hq_pc))
          (HasPinCount.ofPath _ (by rw [hcount_t]; exact hrest_pc))
          hhead_g (ofPath_mem_gradeBy D₂.degree q),
        one_mul, ← s.ofPath_eq (R := R), smul_smul, ← sgn_add]
      have hsign : (s.rest.addWeight D₁.degree * q.2.2.addWeight D₂.degree +
          (s.pref.addWeight D₁.degree + D₁.degree s.arrow) * q.2.2.addWeight D₂.degree) =
          p.addWeight D₁.degree * q.2.2.addWeight D₂.degree := by
        rw [s.addWeight_eq D₁.degree]; ring
      rw [hsign]
      simp only [List.replicate_one, List.singleton_append]
      congr 1
      exact embedShuffle2_ofPath (true :: w'.map (!·)) q ⟨i, j, p⟩
        ⟨by simp [hcount_f, hq_pc], by rw [List.count_cons_self, hcount_t, ← hrest_pc, s.pinCount_eq]; omega⟩
    · rcases q with ⟨k, l, q⟩
      set s := splitFirstPin isPin₂ q (by simp at hq; omega)
      have hrest_pc : pinCount isPin₂ s.rest = w'.count true := by
        have := s.pinCount_eq; simp only [List.count_cons_self] at hq; omega
      have hp_pc : pinCount isPin₁ p.2.2 = w'.count false := by simpa using hp
      have hhead_pc : HasPinCount (R := R) isPin₂ 1 (ofPath ⟨s.mid₂, l, s.pref⟩ * ofArrow s.arrow) := by
        have ha : HasPinCount (R := R) isPin₂ 1 (ofArrow s.arrow) := by
          simpa [s.hpin] using HasPinCount.ofArrow (R := R) isPin₂ s.arrow
        simpa using (HasPinCount.ofPath (R := R) ⟨s.mid₂, l, s.pref⟩ s.hpref).mul ha
      have hhead_g : (ofPath ⟨s.mid₂, l, s.pref⟩ * ofArrow s.arrow : pathAlgebra R (Fin n₂)) ∈
          gradeBy R D₂.degree (s.pref.addWeight D₂.degree + D₂.degree s.arrow) :=
        SetLike.mul_mem_graded (ofPath_mem_gradeBy (k := R) D₂.degree ⟨s.mid₂, l, s.pref⟩)
          (ofArrow_mem_gradeBy D₂.degree s.arrow)
      let rhs : (shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).A :=
        Finsupp.single (⟨(w', p, ⟨k, s.mid₁, s.rest⟩), hp_pc, hrest_pc⟩ : ShuffleIdx2 isPin₁ isPin₂) 1
      have heq : (Finsupp.single (⟨(true :: w', p, ⟨k, l, q⟩), hp, hq⟩ : ShuffleIdx2 isPin₁ isPin₂) 1 :
            (shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).A) =
          ((p.2.2.addWeight D₁.degree * (s.pref.addWeight D₂.degree + D₂.degree s.arrow)).negOnePow : ℤ) •
            ((shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom
                (ofPath ⟨s.mid₂, l, s.pref⟩ * ofArrow s.arrow) * rhs) := by
        change _ = _ • shuffleMulBil2 D₁ D₂ isPin₁ isPin₂ _ _
        dsimp only [rhs]
        rw [shuffleInclR2_of_hasPinCount D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ hhead_pc,
          ← embedShuffle2_ofPath w' p ⟨k, s.mid₁, s.rest⟩ ⟨hp_pc, hrest_pc⟩,
          shuffleMulBil2_embed D₁ D₂ isPin₁ isPin₂
            (by simpa [List.count_replicate] using HasPinCount.one (R := R) isPin₁)
            (by simpa [List.count_replicate] using hhead_pc)
            (HasPinCount.ofPath _ hp_pc) (HasPinCount.ofPath _ hrest_pc)
            hhead_g (ofPath_mem_gradeBy D₁.degree p),
          one_mul, ← s.ofPath_eq (R := R), mul_comm (s.pref.addWeight D₂.degree + D₂.degree s.arrow),
          sgn_smul_smul]
        simp only [List.replicate_one, List.singleton_append]
        exact (embedShuffle2_ofPath (true :: w') p ⟨k, l, q⟩ ⟨hp, hq⟩).symm
      have hR : (shuffleSwap2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom
          ((shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom
            (ofPath ⟨s.mid₂, l, s.pref⟩ * ofArrow s.arrow)) =
          (shuffleInclL2 D₂ D₁ isPin₂ isPin₁ hpf₂ hpf₁).toAlgebraHom
            (ofPath ⟨s.mid₂, l, s.pref⟩ * ofArrow s.arrow) :=
        congrArg (fun f ↦ f.toAlgebraHom (ofPath ⟨s.mid₂, l, s.pref⟩ * ofArrow s.arrow))
          (shuffleSwap2_comp_inclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂)
      rw [heq, map_zsmul, map_mul, hR]
      dsimp only [rhs]
      rw [ih p ⟨k, s.mid₁, s.rest⟩ hp_pc hrest_pc, mul_smul_comm]
      change _ • _ • shuffleMulBil2 D₂ D₁ isPin₂ isPin₁ _ _ = _
      rw [shuffleInclL2_of_hasPinCount D₂ D₁ isPin₂ isPin₁ hpf₂ hpf₁ hhead_pc,
        ← embedShuffle2_ofPath (w'.map (!·)) ⟨k, s.mid₁, s.rest⟩ p
          ⟨(hcount_f w').symm ▸ hrest_pc, (hcount_t w').symm ▸ hp_pc⟩,
        shuffleMulBil2_embed D₂ D₁ isPin₂ isPin₁
          (by simpa [List.count_replicate] using hhead_pc)
          (by simpa [List.count_replicate] using HasPinCount.one (R := R) isPin₁)
          (HasPinCount.ofPath _ (by rw [hcount_f]; exact hrest_pc))
          (HasPinCount.ofPath _ (by rw [hcount_t]; exact hp_pc))
          (SetLike.one_mem_graded _) (ofPath_mem_gradeBy D₂.degree _),
        ← s.ofPath_eq (R := R), one_mul]
      simp only [zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul, smul_smul, ← sgn_add]
      have hsign : (p.2.2.addWeight D₁.degree * (s.pref.addWeight D₂.degree + D₂.degree s.arrow) +
          p.2.2.addWeight D₁.degree * s.rest.addWeight D₂.degree) =
          p.2.2.addWeight D₁.degree * q.addWeight D₂.degree := by
        rw [s.addWeight_eq D₂.degree]; ring
      rw [hsign]
      simp only [List.replicate_one, List.singleton_append]
      congr 1
      exact embedShuffle2_ofPath (false :: w'.map (!·)) ⟨k, l, q⟩ p
        ⟨by rw [List.count_cons_self, hcount_f, ← hrest_pc, s.pinCount_eq]; omega, by simp [hcount_t, hp_pc]⟩

/-- Homogeneous vertex-cut `R`-basis of `shuffleDGA2 D₁ D₂` indexed by `ShuffleIdx2 isPin₁ isPin₂`,
with `n₁ * n₂` vertex idempotents `e_{(i, j)} = single (shuffleNil2 i j) 1`. -/
def shuffleGradedVertexBasis2 :
    GradedVertexBasis (shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂) (n₁ * n₂)
      (ShuffleIdx2 isPin₁ isPin₂) where
  idem k := Finsupp.single (shuffleNil2 isPin₁ isPin₂ (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) 1
  idem_mem k := by
    have h := single_mem_shuffleGrading2 (D₁ := D₁) (D₂ := D₂)
      (shuffleNil2 isPin₁ isPin₂ (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) (1 : R)
    change Finsupp.single _ 1 ∈ shuffleGrading2 D₁ D₂ isPin₁ isPin₂ 0
    simpa [shuffleDeg2, shuffleNil2] using h
  idem_mul u v := by
    change shuffleMulBil2 D₁ D₂ isPin₁ isPin₂ _ _ = _
    rw [shuffleMulBil2_single D₁ D₂ isPin₁ isPin₂, shuffleMulIdx2]
    simp only [shuffleNil2, List.nil_append, Quiver.Path.addWeight_nil, mul_zero,
      Int.negOnePow_zero, Units.val_one, one_zsmul]
    set pu := finProdFinEquiv.symm u
    set pv := finProdFinEquiv.symm v
    by_cases h1 : pv.1 = pu.1
    · by_cases h2 : pv.2 = pu.2
      · have huv : u = v := finProdFinEquiv.symm.injective (Prod.ext h1.symm h2.symm)
        subst huv
        rw [if_pos rfl, ofPath_mul_ofPath_of_comp, ofPath_mul_ofPath_of_comp,
          Quiver.Path.comp_nil, Quiver.Path.comp_nil]
        exact embedShuffle2_ofPath [] _ _ ⟨rfl, rfl⟩
      · have huv : u ≠ v := fun h ↦ h2 (congrArg (fun x ↦ (finProdFinEquiv.symm x).2) h.symm)
        rw [ite_eq_right (fun h ↦ absurd h huv)]
        rw [ofPath_mul_ofPath_of_not_composable (k := R)
          (x := (⟨pu.2, pu.2, .nil⟩ : TauCeti.Quiver.TotalPath (Fin n₂)))
          (y := ⟨pv.2, pv.2, .nil⟩) h2, map_zero]
    · have huv : u ≠ v := fun h ↦ h1 (congrArg (fun x ↦ (finProdFinEquiv.symm x).1) h.symm)
      rw [ite_eq_right (fun h ↦ absurd h huv), ofPath_mul_ofPath_of_not_composable h1,
        map_zero, LinearMap.zero_apply]
  idem_d k := by
    change shuffleD2 D₁ D₂ isPin₁ isPin₂ _ = 0
    rw [shuffleD2_single D₁ D₂ isPin₁ isPin₂, shuffleDIdx2]
    simp [shuffleNil2, ← vertexIdempotent_eq_ofPath]
  idem_sum := by
    change ∑ k : Fin (n₁ * n₂), _ = shuffleOne2 R isPin₁ isPin₂
    rw [shuffleOne2, ← Fintype.sum_prod_type']
    exact Fintype.sum_equiv finProdFinEquiv.symm _ _ fun k ↦ rfl
  basis := Finsupp.basisSingleOne
  bDeg := shuffleDeg2 D₁ D₂ isPin₁ isPin₂
  bLeft s := finProdFinEquiv (s.1.2.1.2.1, s.1.2.2.2.1)
  bRight s := finProdFinEquiv (s.1.2.1.1, s.1.2.2.1)
  basis_mem s := single_mem_shuffleGrading2 s 1
  basis_left s := by
    change shuffleMulBil2 D₁ D₂ isPin₁ isPin₂ (Finsupp.single _ 1) (Finsupp.single s 1) = Finsupp.single s 1
    rw [shuffleMulBil2_single D₁ D₂ isPin₁ isPin₂, shuffleMulIdx2]
    simp only [Equiv.symm_apply_apply, shuffleNil2, List.nil_append, Quiver.Path.addWeight_nil,
      zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul, ← vertexIdempotent_eq_ofPath]
    rcases s with ⟨⟨w, ⟨i₁, j₁, p⟩, ⟨i₂, j₂, q⟩⟩, hp, hq⟩
    simp only [vertexIdempotent_mul_ofPath]
    exact embedShuffle2_ofPath w ⟨i₁, j₁, p⟩ ⟨i₂, j₂, q⟩ ⟨hp, hq⟩
  basis_right s := by
    change shuffleMulBil2 D₁ D₂ isPin₁ isPin₂ (Finsupp.single s 1) (Finsupp.single _ 1) = Finsupp.single s 1
    rw [shuffleMulBil2_single D₁ D₂ isPin₁ isPin₂, shuffleMulIdx2]
    simp only [Equiv.symm_apply_apply, shuffleNil2, List.append_nil, Quiver.Path.addWeight_nil,
      mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul, ← vertexIdempotent_eq_ofPath]
    rcases s with ⟨⟨w, ⟨i₁, j₁, p⟩, ⟨i₂, j₂, q⟩⟩, hp, hq⟩
    simp only [ofPath_mul_vertexIdempotent]
    exact embedShuffle2_ofPath w ⟨i₁, j₁, p⟩ ⟨i₂, j₂, q⟩ ⟨hp, hq⟩

lemma shuffleGradedVertexBasis2_idem (i : Fin n₁) (j : Fin n₂) :
    (shuffleGradedVertexBasis2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).idem (finProdFinEquiv (i, j)) =
      Finsupp.single (shuffleNil2 isPin₁ isPin₂ i j) (1 : R) := by
  change Finsupp.single (shuffleNil2 isPin₁ isPin₂ (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1
    (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2) (1 : R) = _
  rw [Equiv.symm_apply_apply]

end Swap

section Diag

variable {n : ℕ} [Q : Quiver.{0} (Fin n)]
  (D : QuiverDGData R (n := n)) (isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool)
  (hpf : ∀ {i j : Fin n} (e : Q.Hom i j), IsPinFree isPin (D.boundary e))

/-- Canonical comparison `shuffleDGA2 D D → shuffleDGA D`. -/
def shuffleDGA2ToDiag :
    (shuffleDGA2 D D isPin isPin hpf hpf).Hom (shuffleDGA D isPin hpf) :=
  shuffleLiftPair2 D D isPin isPin (hpf₁ := hpf) (hpf₂ := hpf)
    (shuffleInclL D isPin hpf) (shuffleInclR D isPin hpf)
    (fun p q hpq ↦ shuffleInclL_comm_R_ofPath D isPin hpf p q hpq)

/-- Canonical comparison `shuffleDGA D → shuffleDGA2 D D`. -/
def shuffleDiagToDGA2 :
    (shuffleDGA D isPin hpf).Hom (shuffleDGA2 D D isPin isPin hpf hpf) :=
  shuffleLiftPair D isPin (hpin_free := hpf)
    (shuffleInclL2 D D isPin isPin hpf hpf) (shuffleInclR2 D D isPin isPin hpf hpf)
    (fun p q hpq ↦ shuffleInclL2_comm_R2_ofPath D D isPin isPin hpf hpf p q hpq)

lemma shuffleDGA2ToDiag_comp_inclL2 :
    (shuffleDGA2ToDiag D isPin hpf).comp (shuffleInclL2 D D isPin isPin hpf hpf) =
      shuffleInclL D isPin hpf :=
  shuffleLiftPair2_comp_inclL2 D D isPin isPin hpf hpf _ _ _

lemma shuffleDGA2ToDiag_comp_inclR2 :
    (shuffleDGA2ToDiag D isPin hpf).comp (shuffleInclR2 D D isPin isPin hpf hpf) =
      shuffleInclR D isPin hpf :=
  shuffleLiftPair2_comp_inclR2 D D isPin isPin hpf hpf _ _ _

lemma shuffleDiagToDGA2_comp_inclL :
    (shuffleDiagToDGA2 D isPin hpf).comp (shuffleInclL D isPin hpf) =
      shuffleInclL2 D D isPin isPin hpf hpf :=
  shuffleLiftPair_comp_inclL D isPin hpf _ _ _

lemma shuffleDiagToDGA2_comp_inclR :
    (shuffleDiagToDGA2 D isPin hpf).comp (shuffleInclR D isPin hpf) =
      shuffleInclR2 D D isPin isPin hpf hpf :=
  shuffleLiftPair_comp_inclR D isPin hpf _ _ _

lemma shuffleDiagToDGA2_comp_toDiag :
    (shuffleDiagToDGA2 D isPin hpf).comp (shuffleDGA2ToDiag D isPin hpf) =
      (shuffleDGA2 D D isPin isPin hpf hpf).idHom := by
  refine shuffleHom2_ext D D isPin isPin hpf hpf ?_ ?_
  · apply shuffleDgaHom2_ext; apply AlgHom.ext; intro x
    have h1 := congrArg (fun f ↦ f.toAlgebraHom x) (shuffleDGA2ToDiag_comp_inclL2 D isPin hpf)
    have h2 := congrArg (fun f ↦ f.toAlgebraHom x) (shuffleDiagToDGA2_comp_inclL D isPin hpf)
    exact (congrArg (shuffleDiagToDGA2 D isPin hpf).toAlgebraHom h1).trans h2
  · apply shuffleDgaHom2_ext; apply AlgHom.ext; intro y
    have h1 := congrArg (fun f ↦ f.toAlgebraHom y) (shuffleDGA2ToDiag_comp_inclR2 D isPin hpf)
    have h2 := congrArg (fun f ↦ f.toAlgebraHom y) (shuffleDiagToDGA2_comp_inclR D isPin hpf)
    exact (congrArg (shuffleDiagToDGA2 D isPin hpf).toAlgebraHom h1).trans h2

lemma shuffleDGA2ToDiag_comp_diagTo :
    (shuffleDGA2ToDiag D isPin hpf).comp (shuffleDiagToDGA2 D isPin hpf) =
      (shuffleDGA D isPin hpf).idHom := by
  refine shuffleHom_ext D isPin hpf ?_ ?_
  · apply shuffleDgaHom2_ext; apply AlgHom.ext; intro x
    have h1 := congrArg (fun f ↦ f.toAlgebraHom x) (shuffleDiagToDGA2_comp_inclL D isPin hpf)
    have h2 := congrArg (fun f ↦ f.toAlgebraHom x) (shuffleDGA2ToDiag_comp_inclL2 D isPin hpf)
    exact (congrArg (shuffleDGA2ToDiag D isPin hpf).toAlgebraHom h1).trans h2
  · apply shuffleDgaHom2_ext; apply AlgHom.ext; intro y
    have h1 := congrArg (fun f ↦ f.toAlgebraHom y) (shuffleDiagToDGA2_comp_inclR D isPin hpf)
    have h2 := congrArg (fun f ↦ f.toAlgebraHom y) (shuffleDGA2ToDiag_comp_inclR2 D isPin hpf)
    exact (congrArg (shuffleDGA2ToDiag D isPin hpf).toAlgebraHom h1).trans h2

end Diag

end SwapAndDiag

end IntegralARC.Kernel
