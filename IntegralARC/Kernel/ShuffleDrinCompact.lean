/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Kernel.ShuffleDGA2
public import IntegralARC.Kernel.DrinfeldQuotientCompact
public import IntegralARC.Kernel.CompactLocalization
public import IntegralARC.Kernel.ProjectiveRestriction
public import IntegralARC.Kernel.TwistedEnd
public import IntegralARC.Kernel.ColumnProjective

/-! # Compact localization for right Drinfeld quotients of two-quiver shuffle DG algebras

Given two weighted quiver DG presentations `(D₁, isPin₁, hpf₁)` and `(D₂, isPin₂, hpf₂)` together
with a family `T : ι → DrinfeldTest D₂` whose differentials `(T k).δ a b` are pin-free, we form
`B = shuffleDGA2 D₁ D₂` and `S = shuffleDGA2 D₁ (drinData T)` (with all Drinfeld arrows marked
pin-free) and the canonical map `shuffleDrinRHom : B.Hom S`.

## Main results

* `shuffleInclL2_leftOrthogonal`: `B|_{D₁}` is homotopically projective over `D₁`.
* `shuffleDrinRHom_leftOrthogonal`: `S|_B` is homotopically projective over `B`.
* `isHomologicalEpi_shuffleDrinR`: `shuffleDrinRHom` is a homological epimorphism.
* `shuffleTestR`, `shuffleDrinR_test_compact`: the induced finite twisted complexes over `B` are
  homotopically projective and compact in `derivedCategory' B`.
* `exists_derivedRestriction_shuffleDrinR_iso_iff`, `shuffleDrinR_compactLocalization`:
  `shuffleDrinRHom` is a compact localization cut out by `{shuffleTestR k i}`.
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory DifferentialGraded DifferentialGradedModule MulOpposite
  TauCeti TauCeti.PathAlgebra IntegralARC.Lift
open scoped BigOperators DirectSum

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

set_option backward.isDefEq.respectTransparency false

/-! ## Section 1: Weight, word-splitting, and path-splitting helpers -/

section Helpers

private lemma sgn_sq' (a : ℤ) : (a.negOnePow : ℤ) * (a.negOnePow : ℤ) = 1 := by
  rw [← Units.val_mul, Int.units_mul_self, Units.val_one]

private lemma sgn_add' (a b : ℤ) :
    ((a + b).negOnePow : ℤ) = (a.negOnePow : ℤ) * (b.negOnePow : ℤ) := by
  rw [Int.negOnePow_add, Units.val_mul]

private lemma sgn_sub' (a b : ℤ) :
    ((a - b).negOnePow : ℤ) = (a.negOnePow : ℤ) * (b.negOnePow : ℤ) := by
  rw [Int.negOnePow_sub, Units.val_mul]

private lemma sgn_neg' (a : ℤ) : ((-a).negOnePow : ℤ) = (a.negOnePow : ℤ) := by
  rw [Int.negOnePow_neg]

private lemma sgn_smul_smul' {M : Type*} [AddCommGroup M] (a : ℤ) (x : M) :
    (a.negOnePow : ℤ) • ((a.negOnePow : ℤ) • x) = x := by
  rw [smul_smul, sgn_sq', one_zsmul]

private lemma sgn_eq_of_even_sub' {a b : ℤ} (h : Even (a - b)) :
    (a.negOnePow : ℤ) = (b.negOnePow : ℤ) := by
  rcases h with ⟨k, hk⟩
  rw [show a = b + (k + k) by omega, Int.negOnePow_add, Int.negOnePow_even _ ⟨k, rfl⟩, mul_one]

private lemma op_rsmul_smul' {R : Type} [CommRing R] {A : DifferentialGradedAlgebra.{0, 0} R}
    {N : DifferentialGradedModule.{0, 0, 0} A} (c : R) (a : A.A) (z : N.M) :
    op (c • a) • z = c • (op a • z) := by
  rw [op_smul, smul_assoc]

private lemma ofPath_cons_eq' {R : Type} [CommRing R] {n : ℕ} [Q : Quiver.{0} (Fin n)]
    {i j k : Fin n} (p : Quiver.Path i j) (e : Q.Hom j k) :
    (ofPath ⟨i, k, p.cons e⟩ : pathAlgebra R (Fin n)) = ofArrow e * ofPath ⟨i, j, p⟩ := by
  rw [ofArrow_eq_ofPath, ofPath_mul_ofPath_of_comp]; rfl

theorem dKeep_ofPath_mem_ltSpan {R : Type} [CommRing R] {n : ℕ} [Q : Quiver.{0} (Fin n)]
    {wt : ∀ {i j : Fin n}, Q.Hom i j → ℕ} {D : QuiverDGData R (n := n)}
    (isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool) (hw : IsWeighted R wt D)
    {a b : Fin n} (p : Quiver.Path a b) :
    dKeep D isPin (ofPath ⟨a, b, p⟩) ∈ ltSpan R wt (p.addWeight wt) := by
  induction p with
  | nil =>
    rw [← vertexIdempotent_eq_ofPath, dKeep_vertexIdempotent]
    exact Submodule.zero_mem _
  | @cons b c p e ih =>
    rw [ofPath_cons_eq', dKeep_mul D isPin (ofArrow_mem_gradeBy D.degree e), dKeep_ofArrow,
      Quiver.Path.addWeight_cons]
    refine Submodule.add_mem _ ?_ ?_
    · rw [add_comm]
      dsimp only [keepBoundary]
      split_ifs
      · rw [zero_mul]; exact Submodule.zero_mem _
      · exact mul_ofPath_mem_ltSpan wt p (hw e)
    · refine zsmul_mem ?_ _
      have h := ofPath_mul_mem_ltSpan (R := R) wt e.toPath ih
      rw [← ofArrow_eq_ofPath] at h
      rwa [show e.toPath.addWeight wt = wt e from by
        change (Quiver.Path.nil.cons e).addWeight wt = wt e
        rw [Quiver.Path.addWeight_cons, Quiver.Path.addWeight_nil, zero_add], add_comm] at h

theorem dDrop_ofPath_mem_ltSpan {R : Type} [CommRing R] {n : ℕ} [Q : Quiver.{0} (Fin n)]
    {wt : ∀ {i j : Fin n}, Q.Hom i j → ℕ} {D : QuiverDGData R (n := n)}
    (isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool) (hw : IsWeighted R wt D)
    {a b : Fin n} (p : Quiver.Path a b) (k : ℕ) :
    dDrop D isPin k (ofPath ⟨a, b, p⟩) ∈ ltSpan R wt (p.addWeight wt) := by
  induction p generalizing k with
  | nil =>
    rw [← vertexIdempotent_eq_ofPath, dDrop_vertexIdempotent]
    exact Submodule.zero_mem _
  | @cons b c p e ih =>
    rw [dDrop_ofPath, Quiver.Path.addWeight_cons]
    dsimp only [dDropPath]
    split_ifs with he
    · cases k with
      | zero =>
        rw [add_comm]; exact mul_ofPath_mem_ltSpan wt p (hw e)
      | succ k =>
        dsimp only
        refine zsmul_mem ?_ _
        have h := ofPath_mul_mem_ltSpan (R := R) wt e.toPath (ih k)
        rw [← ofArrow_eq_ofPath, dDrop_ofPath] at h
        rwa [show e.toPath.addWeight wt = wt e from by
          change (Quiver.Path.nil.cons e).addWeight wt = wt e
          rw [Quiver.Path.addWeight_cons, Quiver.Path.addWeight_nil, zero_add], add_comm] at h
    · refine zsmul_mem ?_ _
      have h := ofPath_mul_mem_ltSpan (R := R) wt e.toPath (ih k)
      rw [← ofArrow_eq_ofPath, dDrop_ofPath] at h
      rwa [show e.toPath.addWeight wt = wt e from by
        change (Quiver.Path.nil.cons e).addWeight wt = wt e
        rw [Quiver.Path.addWeight_cons, Quiver.Path.addWeight_nil, zero_add], add_comm] at h

/-- Split a boolean word into `(w_H, w_T)` where `w_H` is the shortest prefix containing at least
`k` occurrences of `true` (if `k ≤ w.count true`, then `w_H.count true = k` and `w_H` is either
empty or ends in `true`). -/
def splitAfterNTrue : ℕ → List Bool → List Bool × List Bool
  | 0, w => ([], w)
  | _ + 1, [] => ([], [])
  | k + 1, true :: w =>
    let r := splitAfterNTrue k w
    (true :: r.1, r.2)
  | k + 1, false :: w =>
    let r := splitAfterNTrue (k + 1) w
    (false :: r.1, r.2)

lemma splitAfterNTrue_append (k : ℕ) (w : List Bool) :
    (splitAfterNTrue k w).1 ++ (splitAfterNTrue k w).2 = w := by
  induction w generalizing k with
  | nil => cases k <;> rfl
  | cons b w ih =>
    cases k with
    | zero => cases b <;> rfl
    | succ k =>
      cases b
      · dsimp only [splitAfterNTrue]; rw [List.cons_append, ih (k + 1)]
      · dsimp only [splitAfterNTrue]; rw [List.cons_append, ih k]

lemma splitAfterNTrue_count_true (k : ℕ) (w : List Bool) (hk : k ≤ w.count true) :
    (splitAfterNTrue k w).1.count true = k := by
  induction w generalizing k with
  | nil =>
    cases k with
    | zero => rfl
    | succ k => simp at hk
  | cons b w ih =>
    cases k with
    | zero => cases b <;> rfl
    | succ k =>
      cases b
      · simp only [List.count_cons_of_ne (by decide : false ≠ true)] at hk
        dsimp only [splitAfterNTrue]
        rw [List.count_cons_of_ne (by decide : false ≠ true), ih (k + 1) hk]
      · simp only [List.count_cons_self] at hk
        dsimp only [splitAfterNTrue]
        rw [List.count_cons_self, ih k (by omega)]

lemma splitAfterNTrue_count_false_le (k : ℕ) (w : List Bool) :
    (splitAfterNTrue k w).1.count false ≤ w.count false := by
  have h := congrArg (List.count false) (splitAfterNTrue_append k w)
  rw [List.count_append] at h; omega

lemma splitAfterNTrue_append_right (k : ℕ) (w w' : List Bool) (hk : k ≤ w.count true) :
    splitAfterNTrue k (w ++ w') = ((splitAfterNTrue k w).1, (splitAfterNTrue k w).2 ++ w') := by
  induction w generalizing k with
  | nil =>
    cases k with
    | zero => cases w' <;> rfl
    | succ k => simp at hk
  | cons b w ih =>
    cases k with
    | zero => cases b <;> rfl
    | succ k =>
      cases b
      · simp only [List.count_cons_of_ne (by decide : false ≠ true)] at hk
        dsimp only [List.cons_append, splitAfterNTrue]
        rw [ih (k + 1) hk]
      · simp only [List.count_cons_self] at hk
        dsimp only [List.cons_append, splitAfterNTrue]
        rw [ih k (by omega)]

lemma splitAfterNTrue_idemp (k : ℕ) (w : List Bool) (hk : k ≤ w.count true) :
    splitAfterNTrue k (splitAfterNTrue k w).1 = ((splitAfterNTrue k w).1, []) := by
  induction w generalizing k with
  | nil =>
    cases k with
    | zero => rfl
    | succ k => simp at hk
  | cons b w ih =>
    cases k with
    | zero => cases b <;> rfl
    | succ k =>
      cases b
      · simp only [List.count_cons_of_ne (by decide : false ≠ true)] at hk
        dsimp only [splitAfterNTrue]
        rw [ih (k + 1) hk]
      · simp only [List.count_cons_self] at hk
        dsimp only [splitAfterNTrue]
        rw [ih k (by omega)]

lemma splitAfterNTrue_snd_count_true (k : ℕ) (w : List Bool) (hk : k ≤ w.count true) :
    (splitAfterNTrue k w).2.count true = w.count true - k := by
  have h := congrArg (List.count true) (splitAfterNTrue_append k w)
  rw [List.count_append, splitAfterNTrue_count_true k w hk] at h; omega

lemma splitAfterNTrue_snd_count_false (k : ℕ) (w : List Bool) :
    (splitAfterNTrue k w).2.count false = w.count false - (splitAfterNTrue k w).1.count false := by
  have h := congrArg (List.count false) (splitAfterNTrue_append k w)
  rw [List.count_append] at h; omega

lemma replicate_false_of_count_true_zero : ∀ (w : List Bool),
    w.count true = 0 → w = List.replicate (w.count false) false
  | [], _ => rfl
  | true :: _, h => by simp at h
  | false :: w, h => by
    simp only [List.count_cons_of_ne (by decide : false ≠ true)] at h
    rw [List.count_cons_self, List.replicate_succ]
    exact congrArg (false :: ·) (replicate_false_of_count_true_zero w h)

/-- Factorization of a path `p : i ⟶ j` after its first `k` (leftmost/outermost) pin arrows:
`tail.comp head = p`, `pinCount head = k`. -/
structure AfterNPinsSplit {n : ℕ} [Q : Quiver.{0} (Fin n)]
    (isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool) (k : ℕ) {i j : Fin n} (p : Quiver.Path i j) where
  mid : Fin n
  head : Quiver.Path mid j
  tail : Quiver.Path i mid
  hpin : pinCount isPin head = k
  heq : tail.comp head = p

/-- Split a path `p : i ⟶ j` with at least `k` pin arrows right after its `k`-th leftmost pin
arrow. When `k = 0`, `head = .nil` and `tail = p`. -/
def splitAfterNPins {n : ℕ} [Q : Quiver.{0} (Fin n)]
    (isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool) (k : ℕ) :
    ∀ {i j : Fin n} (p : Quiver.Path i j), k ≤ pinCount isPin p →
      AfterNPinsSplit isPin k p :=
  Nat.rec
    (motive := fun k ↦ ∀ {i j : Fin n} (p : Quiver.Path i j), k ≤ pinCount isPin p →
      AfterNPinsSplit isPin k p)
    (fun p _ ↦ ⟨_, .nil, p, rfl, Quiver.Path.comp_nil p⟩)
    (fun _ ih {_ _} p hk ↦
      let s := splitFirstPin isPin p (by omega)
      let r := ih s.rest (by have := s.pinCount_eq; omega)
      ⟨r.mid, (r.head.cons s.arrow).comp s.pref, r.tail,
        by rw [pinCount_comp, pinCount_cons, s.hpref, s.hpin, r.hpin]; simp [add_comm],
        by
          have h1 : r.tail.comp ((r.head.cons s.arrow).comp s.pref) =
              ((r.tail.comp r.head).cons s.arrow).comp s.pref := by
            rw [← Quiver.Path.comp_assoc, Quiver.Path.comp_cons]
          rw [h1, r.heq, s.heq]⟩)
    k

lemma AfterNPinsSplit.pinCount_tail {n : ℕ} [Q : Quiver.{0} (Fin n)]
    {isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool} {k : ℕ} {i j : Fin n} {p : Quiver.Path i j}
    (r : AfterNPinsSplit isPin k p) :
    pinCount isPin r.tail = pinCount isPin p - k := by
  have h := congrArg (pinCount isPin) r.heq
  rw [pinCount_comp, r.hpin] at h; omega

lemma AfterNPinsSplit.addWeight_head_le {n : ℕ} [Q : Quiver.{0} (Fin n)]
    {isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool} {k : ℕ} {i j : Fin n} {p : Quiver.Path i j}
    (wt : ∀ {a b : Fin n}, Q.Hom a b → ℕ) (r : AfterNPinsSplit isPin k p) :
    r.head.addWeight wt ≤ p.addWeight wt := by
  have h := congrArg (Quiver.Path.addWeight wt) r.heq
  rw [Quiver.Path.addWeight_comp] at h; omega

lemma AfterNPinsSplit.ofPath_eq {R : Type} [CommRing R] {n : ℕ} [Q : Quiver.{0} (Fin n)]
    {isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool} {k : ℕ} {i j : Fin n} {p : Quiver.Path i j}
    (r : AfterNPinsSplit isPin k p) :
    (ofPath ⟨i, j, p⟩ : pathAlgebra R (Fin n)) =
      ofPath ⟨r.mid, j, r.head⟩ * ofPath ⟨i, r.mid, r.tail⟩ := by
  rw [ofPath_mul_ofPath_of_comp, r.heq]

/-- Helper: leftmost-pin split ignores a right-composed factor `u` when `p` already has a pin. -/
private lemma splitFirstPin_comp_right_eq {n : ℕ} [Q : Quiver.{0} (Fin n)]
    (isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool) {i' i j : Fin n}
    (u : Quiver.Path i' i) (p : Quiver.Path i j) (hp : 0 < pinCount isPin p)
    (hup : 0 < pinCount isPin (u.comp p)) :
    let s := splitFirstPin isPin p hp
    let s' := splitFirstPin isPin (u.comp p) hup
    ∃ (_ : s'.mid₁ = s.mid₁) (_ : s'.mid₂ = s.mid₂),
      HEq s'.pref s.pref ∧ HEq s'.arrow s.arrow ∧ HEq s'.rest (u.comp s.rest) := by
  induction p with
  | nil => simp at hp
  | @cons j k p e ih =>
    have hcons : ∀ (q : Quiver.Path i' k) (hq : q = (u.comp p).cons e)
        (hup : 0 < pinCount isPin q),
        let s := splitFirstPin isPin (p.cons e) hp
        let s' := splitFirstPin isPin q hup
        ∃ (_ : s'.mid₁ = s.mid₁) (_ : s'.mid₂ = s.mid₂),
          HEq s'.pref s.pref ∧ HEq s'.arrow s.arrow ∧ HEq s'.rest (u.comp s.rest) := by
      rintro _ rfl hup
      have hmk : ∀ (s s0 : FirstPinSplit isPin (p.cons e))
          (s' s0' : FirstPinSplit isPin ((u.comp p).cons e)),
          s = s0 → s' = s0' →
          (∃ (h1 : s0'.mid₁ = s0.mid₁) (h2 : s0'.mid₂ = s0.mid₂),
            HEq s0'.pref s0.pref ∧ HEq s0'.arrow s0.arrow ∧ HEq s0'.rest (u.comp s0.rest)) →
          ∃ (_ : s'.mid₁ = s.mid₁) (_ : s'.mid₂ = s.mid₂),
            HEq s'.pref s.pref ∧ HEq s'.arrow s.arrow ∧ HEq s'.rest (u.comp s.rest) := by
        rintro _ _ _ _ rfl rfl h; exact h
      by_cases he : isPin e = true
      · refine hmk _ ⟨j, k, p, e, .nil, he, rfl, Quiver.Path.comp_nil _⟩
          _ ⟨j, k, u.comp p, e, .nil, he, rfl, Quiver.Path.comp_nil _⟩
          (dite_eq_left he) (dite_eq_left he) ⟨rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩
      · have hp' : 0 < pinCount isPin p := by
          have hef : isPin e = false := Bool.eq_false_iff.mpr he
          simpa [hef] using hp
        have hup' : 0 < pinCount isPin (u.comp p) := by
          rw [pinCount_comp]; omega
        obtain ⟨h1, h2, hpr, har, hre⟩ := ih hp' hup'
        refine hmk _
          ⟨(splitFirstPin isPin p hp').mid₁, (splitFirstPin isPin p hp').mid₂,
            (splitFirstPin isPin p hp').rest, (splitFirstPin isPin p hp').arrow,
            (splitFirstPin isPin p hp').pref.cons e, (splitFirstPin isPin p hp').hpin,
            by rw [pinCount_cons, (splitFirstPin isPin p hp').hpref]; simp [Bool.eq_false_iff.mpr he],
            by rw [Quiver.Path.comp_cons, (splitFirstPin isPin p hp').heq]⟩
          _
          ⟨(splitFirstPin isPin (u.comp p) hup').mid₁, (splitFirstPin isPin (u.comp p) hup').mid₂,
            (splitFirstPin isPin (u.comp p) hup').rest, (splitFirstPin isPin (u.comp p) hup').arrow,
            (splitFirstPin isPin (u.comp p) hup').pref.cons e, (splitFirstPin isPin (u.comp p) hup').hpin,
            by rw [pinCount_cons, (splitFirstPin isPin (u.comp p) hup').hpref]; simp [Bool.eq_false_iff.mpr he],
            by rw [Quiver.Path.comp_cons, (splitFirstPin isPin (u.comp p) hup').heq]⟩
          (dite_eq_right he) (dite_eq_right he) ⟨h1, h2, ?_, har, hre⟩
        have hcons_heq : ∀ {a b : Fin n} (p₁ : Quiver.Path a j) (p₂ : Quiver.Path b j),
            a = b → HEq p₁ p₂ → HEq (p₁.cons e) (p₂.cons e) := by
          rintro a _ p₁ p₂ rfl h; cases eq_of_heq h; exact HEq.rfl
        exact hcons_heq _ _ h2 hpr
    exact hcons (u.comp (p.cons e)) (Quiver.Path.comp_cons u p e) hup

private lemma splitAfterNPins_congr {n : ℕ} [Q : Quiver.{0} (Fin n)]
    (isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool) (k : ℕ) {i j₁ j₂ : Fin n}
    {p₁ : Quiver.Path i j₁} {p₂ : Quiver.Path i j₂}
    (hj : j₁ = j₂) (hp : HEq p₁ p₂) (h1 : k ≤ pinCount isPin p₁) (h2 : k ≤ pinCount isPin p₂) :
    let r₁ := splitAfterNPins isPin k p₁ h1
    let r₂ := splitAfterNPins isPin k p₂ h2
    r₁.mid = r₂.mid ∧ HEq r₁.head r₂.head ∧ HEq r₁.tail r₂.tail := by
  subst hj; cases eq_of_heq hp; exact ⟨rfl, HEq.rfl, HEq.rfl⟩

/-- Splitting `u.comp p` after `k` pins (when `k ≤ pinCount p`) leaves `head` unchanged and prepends
`u` to `tail`. -/
lemma splitAfterNPins_comp_right {n : ℕ} [Q : Quiver.{0} (Fin n)]
    (isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool) :
    ∀ (k : ℕ) {i' i j : Fin n} (u : Quiver.Path i' i) (p : Quiver.Path i j)
      (hp : k ≤ pinCount isPin p) (hup : k ≤ pinCount isPin (u.comp p)),
      let r := splitAfterNPins isPin k p hp
      let r' := splitAfterNPins isPin k (u.comp p) hup
      (⟨r'.mid, j, r'.head⟩ : TauCeti.Quiver.TotalPath (Fin n)) = ⟨r.mid, j, r.head⟩ ∧
      (⟨i', r'.mid, r'.tail⟩ : TauCeti.Quiver.TotalPath (Fin n)) = ⟨i', r.mid, u.comp r.tail⟩
  | 0, _, _, _, _, _, _, _ => ⟨rfl, rfl⟩
  | k + 1, i', i, j, u, p, hp, hup => by
    have hp0 : 0 < pinCount isPin p := by omega
    have hup0 : 0 < pinCount isPin (u.comp p) := by omega
    set s := splitFirstPin isPin p hp0
    set s' := splitFirstPin isPin (u.comp p) hup0
    have hks : k ≤ pinCount isPin s.rest := by have := s.pinCount_eq; omega
    have hks' : k ≤ pinCount isPin s'.rest := by have := s'.pinCount_eq; omega
    have hkus : k ≤ pinCount isPin (u.comp s.rest) := by rw [pinCount_comp]; omega
    obtain ⟨h1, h2, hpr, har, hre⟩ := splitFirstPin_comp_right_eq isPin u p hp0 hup0
    have ⟨hm1, hh1, ht1⟩ := splitAfterNPins_congr isPin k h1 hre hks' hkus
    have ⟨ihH, ihT⟩ := splitAfterNPins_comp_right isPin k u s.rest hks hkus
    set r := splitAfterNPins isPin k s.rest hks
    set r' := splitAfterNPins isPin k s'.rest hks'
    set r'' := splitAfterNPins isPin k (u.comp s.rest) hkus
    have hm2 : r''.mid = r.mid := congrArg Sigma.fst ihH
    have htp_heq : ∀ {a b c d : Fin n} {p₁ : Quiver.Path a b} {p₂ : Quiver.Path c d},
        (⟨a, b, p₁⟩ : TauCeti.Quiver.TotalPath (Fin n)) = ⟨c, d, p₂⟩ → HEq p₁ p₂ := by
      rintro _ _ _ _ _ _ h; cases h; exact HEq.rfl
    have hh2 : HEq r''.head r.head := htp_heq ihH
    have ht2 : HEq r''.tail (u.comp r.tail) := htp_heq ihT
    have hm : r'.mid = r.mid := hm1.trans hm2
    have hh : HEq r'.head r.head := hh1.trans hh2
    have ht : HEq r'.tail (u.comp r.tail) := ht1.trans ht2
    change (⟨r'.mid, j, (r'.head.cons s'.arrow).comp s'.pref⟩ : TauCeti.Quiver.TotalPath (Fin n)) =
        ⟨r.mid, j, (r.head.cons s.arrow).comp s.pref⟩ ∧
      (⟨i', r'.mid, r'.tail⟩ : TauCeti.Quiver.TotalPath (Fin n)) = ⟨i', r.mid, u.comp r.tail⟩
    constructor
    · generalize r'.head = hr' at hh ⊢; generalize r.head = hr at hh ⊢
      generalize r'.mid = mr' at hm hr' ⊢; generalize r.mid = mr at hm hr ⊢
      generalize s'.arrow = a' at har ⊢; generalize s.arrow = a at har ⊢
      generalize s'.mid₁ = m1' at h1 hr' a' ⊢; generalize s.mid₁ = m1 at h1 hr a ⊢
      generalize s'.pref = pr' at hpr ⊢; generalize s.pref = pr at hpr ⊢
      generalize s'.mid₂ = m2' at h2 a' pr' ⊢; generalize s.mid₂ = m2 at h2 a pr ⊢
      subst hm; subst h1; subst h2
      cases eq_of_heq hh; cases eq_of_heq har; cases eq_of_heq hpr; rfl
    · generalize r'.tail = tr' at ht ⊢; generalize u.comp r.tail = tr at ht ⊢
      generalize r'.mid = mr' at hm tr' ⊢; generalize r.mid = mr at hm tr ⊢
      subst hm; cases eq_of_heq ht; rfl

/-- Splitting the `head` of `splitAfterNPins` after `k` pins returns `(head, .nil)`. -/
lemma splitAfterNPins_idemp {n : ℕ} [Q : Quiver.{0} (Fin n)]
    (isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool) (k : ℕ) {i j : Fin n} (p : Quiver.Path i j)
    (hp : k ≤ pinCount isPin p) :
    let r := splitAfterNPins isPin k p hp
    let r' := splitAfterNPins isPin k r.head (le_of_eq r.hpin.symm)
    (⟨r'.mid, j, r'.head⟩ : TauCeti.Quiver.TotalPath (Fin n)) = ⟨r.mid, j, r.head⟩ ∧
    (⟨r.mid, r'.mid, r'.tail⟩ : TauCeti.Quiver.TotalPath (Fin n)) = ⟨r.mid, r.mid, .nil⟩ := by
  dsimp only
  set r := splitAfterNPins isPin k p hp
  have hcr := splitAfterNPins_comp_right isPin k r.tail r.head (le_of_eq r.hpin.symm)
    (by rw [r.heq]; exact hp)
  have hsame : ∀ (q : Quiver.Path i j) (hq : q = p) (h1 : k ≤ pinCount isPin q),
      let r1 := splitAfterNPins isPin k q h1
      (⟨r1.mid, j, r1.head⟩ : TauCeti.Quiver.TotalPath (Fin n)) = ⟨r.mid, j, r.head⟩ ∧
      (⟨i, r1.mid, r1.tail⟩ : TauCeti.Quiver.TotalPath (Fin n)) = ⟨i, r.mid, r.tail⟩ := by
    rintro _ rfl _; exact ⟨rfl, rfl⟩
  obtain ⟨hH0, hT0⟩ := hsame (r.tail.comp r.head) r.heq (by rw [r.heq]; exact hp)
  have hH : (⟨(splitAfterNPins isPin k r.head (le_of_eq r.hpin.symm)).mid, j,
      (splitAfterNPins isPin k r.head (le_of_eq r.hpin.symm)).head⟩ : TauCeti.Quiver.TotalPath (Fin n)) =
      ⟨r.mid, j, r.head⟩ := hcr.1.symm.trans hH0
  have hT : (⟨i, (splitAfterNPins isPin k r.head (le_of_eq r.hpin.symm)).mid,
      r.tail.comp (splitAfterNPins isPin k r.head (le_of_eq r.hpin.symm)).tail⟩ : TauCeti.Quiver.TotalPath (Fin n)) =
      ⟨i, r.mid, r.tail⟩ := hcr.2.symm.trans hT0
  refine ⟨hH, ?_⟩
  set r' := splitAfterNPins isPin k r.head (le_of_eq r.hpin.symm)
  have hm : r'.mid = r.mid := congrArg Sigma.fst hH
  have hT2 : (⟨r'.mid, r.tail.comp r'.tail⟩ : Σ m : Fin n, Quiver.Path i m) = ⟨r.mid, r.tail⟩ :=
    eq_of_heq (Sigma.mk.inj_iff.mp hT).2
  have hteq : HEq (r.tail.comp r'.tail) r.tail := (Sigma.mk.inj_iff.mp hT2).2
  rcases r' with ⟨mr', hr', tr', _, _⟩
  dsimp only at hm hteq
  subst hm
  have hlen := congrArg Quiver.Path.length (eq_of_heq hteq)
  rw [Quiver.Path.length_comp] at hlen
  cases tr' with
  | nil => rfl
  | cons _ _ => simp at hlen

end Helpers

/-! ## Section 2: Abstract weighted head-decomposition left-orthogonality -/

section AbstractWeighted

variable {R : Type} [CommRing R]

private theorem d_bound_gen {A : DifferentialGradedAlgebra.{0, 0} R}
    (N : DifferentialGradedModule.{0, 0, 0} A) (hN : N.toCochainComplex.Acyclic)
    {m : ℤ} {y : N.M} (hy : y ∈ N.grading m) (hdy : N.d y = 0) : N.d (bound N m y) = y := by
  by_cases h0 : y = 0
  · subst h0; rw [bound_zero, map_zero]
  · unfold bound
    obtain ⟨z, hz, hdz⟩ := exists_d_eq_of_isZero_homology N m ((hN m).isZero_homology) y hy hdy
    have h1 : y ≠ 0 ∧ ∃ z ∈ N.grading (m - 1), N.d z = y := ⟨h0, z, hz, hdz⟩
    rw [dite_eq_left h1]
    exact h1.2.choose_spec.2

/-- A `ℕ`-weighted right-`A`-module head decomposition of a free-`R`-module DG algebra `C`
over a DG algebra `A` along `φ : A.Hom C`. -/
structure WeightedHeadDecomp {A C : DifferentialGradedAlgebra.{0, 0} R} (φ : A.Hom C)
    (ι : Type) where
  basis : Module.Basis ι R C.A
  deg : ι → ℤ
  single_mem : ∀ s, basis s ∈ C.grading (deg s)
  head : ι → ι
  tail : ι → A.A
  wt : ι → ℕ
  idem : ι → A.A
  reconstruct : ∀ s, basis s = basis (head s) * φ.toAlgebraHom (tail s)
  head_head : ∀ s, head (head s) = head s
  tail_head : ∀ s, tail (head s) = idem (head s)
  idem_mem : ∀ s, idem s ∈ A.grading 0
  idem_d : ∀ s, A.d (idem s) = 0
  tail_mem : ∀ s, tail s ∈ A.grading (deg s - deg (head s))
  wt_head : ∀ s, wt (head s) = wt s
  mul_step : ∀ (N : DifferentialGradedModule.{0, 0, 0} A) (f : ι → N.M) (s : ι) (y : A.A),
    basis.constr R (fun t ↦ op (tail t) • f (head t)) (basis s * φ.toAlgebraHom y) =
      op y • (op (tail s) • f (head s))
  d_head_lt : ∀ s, C.d (basis (head s)) ∈
    Submodule.span R { x | ∃ t : ι, wt t < wt s ∧ x = basis t }
  mul_wt_le : ∀ (K : ℕ) (s : ι) (y : A.A), wt s < K →
    basis s * φ.toAlgebraHom y ∈
      Submodule.span R { x | ∃ t : ι, wt t < K ∧ x = basis t }

namespace WeightedHeadDecomp

variable {A C : DifferentialGradedAlgebra.{0, 0} R} {φ : A.Hom C} {ι : Type}
  (W : WeightedHeadDecomp φ ι)

/-- Span of basis elements of head weight `< K`. -/
def hSpan (K : ℕ) : Submodule R C.A :=
  Submodule.span R { x | ∃ t : ι, W.wt t < K ∧ x = W.basis t }

lemma induction_C {P : C.A → Prop} (x : C.A) (h0 : P 0)
    (hadd : ∀ a b, P a → P b → P (a + b)) (hsmul : ∀ (r : R) a, P a → P (r • a))
    (hs : ∀ s, P (W.basis s)) : P x := by
  rw [← W.basis.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
  exact Finset.sum_induction _ _ hadd h0 fun s _ ↦ hsmul _ _ (hs s)

lemma hSpan_mono {K K' : ℕ} (h : K ≤ K') : W.hSpan K ≤ W.hSpan K' :=
  Submodule.span_mono fun _ ⟨t, ht, hx⟩ ↦ ⟨t, lt_of_lt_of_le ht h, hx⟩

lemma basisElem_mem_hSpan {K : ℕ} (s : ι) (h : W.wt s < K) : W.basis s ∈ W.hSpan K :=
  Submodule.subset_span ⟨s, h, rfl⟩

lemma mul_mem_hSpan {K : ℕ} {x : C.A} (hx : x ∈ W.hSpan K) (y : A.A) :
    x * φ.toAlgebraHom y ∈ W.hSpan K := by
  induction hx using Submodule.span_induction with
  | mem _ hu => obtain ⟨s, hs, rfl⟩ := hu; exact W.mul_wt_le K s y hs
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add _ _ _ _ h1 h2 => rw [add_mul]; exact Submodule.add_mem _ h1 h2
  | smul r _ _ h1 => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r h1

lemma d_mem_hSpan {K : ℕ} {x : C.A} (hx : x ∈ W.hSpan K) : C.d x ∈ W.hSpan K := by
  induction hx using Submodule.span_induction with
  | mem _ hu =>
    obtain ⟨s, hs, rfl⟩ := hu
    rw [W.reconstruct s, C.leibniz _ _ _ _ (W.single_mem (W.head s))
      (φ.map_grading _ _ (W.tail_mem s)), ← φ.map_d]
    refine Submodule.add_mem _ (W.mul_mem_hSpan (W.hSpan_mono (by omega) (W.d_head_lt s)) _) ?_
    exact zsmul_mem (W.mul_mem_hSpan (W.basisElem_mem_hSpan (W.head s) (by rwa [W.wt_head])) _) _
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
  | smul r _ _ h1 => rw [map_smul]; exact Submodule.smul_mem _ r h1

lemma grading_eq_span (m : ℤ) :
    C.grading m = Submodule.span R { x | ∃ s : ι, W.deg s = m ∧ x = W.basis s } := by
  classical
  apply le_antisymm
  · intro x hx
    have hsum : ∑ t ∈ (W.basis.repr x).support, (W.basis.repr x t) • W.basis t = x := by
      simpa [Finsupp.linearCombination_apply, Finsupp.sum] using W.basis.linearCombination_repr x
    have hcomp : ∀ s ∈ (W.basis.repr x).support, W.deg s = m := by
      intro s hs
      have hdec := (DirectSum.Decomposition.isInternal C.grading).submodule_iSupIndep
      rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero] at hdec
      by_contra hne
      let S := ((W.basis.repr x).support.image W.deg) ∪ {m}
      let g : ℤ → C.A := fun d ↦
        (∑ t ∈ (W.basis.repr x).support.filter (fun t ↦ W.deg t = d),
          (W.basis.repr x t) • W.basis t) - if d = m then x else 0
      have hgd : ∀ d ∈ S, g d ∈ C.grading d := fun d _ ↦ by
        refine Submodule.sub_mem _ (Submodule.sum_mem _ fun t ht ↦ ?_) ?_
        · exact Submodule.smul_mem _ _ ((Finset.mem_filter.mp ht).2 ▸ W.single_mem t)
        · split_ifs with hdm
          · subst hdm; exact hx
          · exact Submodule.zero_mem _
      have hg0 : ∑ d ∈ S, g d = 0 := by
        simp only [g, Finset.sum_sub_distrib, Finset.sum_ite_eq',
          show m ∈ S from Finset.mem_union_right _ (Finset.mem_singleton_self m), ite_true]
        rw [sub_eq_zero, Finset.sum_fiberwise_of_maps_to (g := W.deg)
          (fun t ht ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _ ht)), hsum]
      have hgs := hdec S g hgd hg0 (W.deg s)
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs))
      simp only [g, ite_eq_right (fun h ↦ hne h), sub_zero] at hgs
      have hgs' := congrArg W.basis.repr hgs
      simp only [map_sum, map_smul, Module.Basis.repr_self, map_zero] at hgs'
      let ev : (ι →₀ R) →+ R := AddMonoidHom.mk' (fun f ↦ f s) fun _ _ ↦ rfl
      have heval := congrArg ev hgs'
      simp only [ev, AddMonoidHom.mk'_apply, map_sum, Finsupp.zero_apply,
        Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at heval
      simp only [Finset.sum_ite_eq', Finset.mem_filter, hs, true_and, ite_true] at heval
      exact Finsupp.mem_support_iff.mp hs heval
    rw [← hsum]
    exact Submodule.sum_mem _ fun s hs ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, hcomp s hs, rfl⟩)
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨s, rfl, rfl⟩
    exact W.single_mem s

variable (N : DifferentialGradedModule.{0, 0, 0} A)

/-- One step of the null-homotopy on `C|_A → N`. -/
def step (f : C.A →ₗ[R] N.M) : C.A →ₗ[R] N.M :=
  W.basis.constr R fun s ↦ op (W.tail s) • bound N (W.deg (W.head s)) (f (W.basis (W.head s)))

lemma step_basis (f : C.A →ₗ[R] N.M) (s : ι) :
    W.step N f (W.basis s) = op (W.tail s) • bound N (W.deg (W.head s)) (f (W.basis (W.head s))) :=
  W.basis.constr_basis R _ s

lemma step_mul (f : C.A →ₗ[R] N.M) (x : C.A) (y : A.A) :
    W.step N f (x * φ.toAlgebraHom y) = op y • W.step N f x := by
  refine W.induction_C (P := fun z ↦ W.step N f (z * φ.toAlgebraHom y) = op y • W.step N f z) x
    (by rw [zero_mul, map_zero, smul_zero])
    (fun a b ha hb ↦ by rw [add_mul, map_add, map_add, smul_add, ha, hb])
    (fun r a ha ↦ by rw [smul_mul_assoc, map_smul, map_smul, op_smul_rsmul', ha]) fun s ↦ ?_
  rw [step_basis]
  exact W.mul_step N (fun t ↦ bound N (W.deg t) (f (W.basis t))) s y

def stepLin (f : C.A →ₗ[R] N.M) :
    (restrictScalars φ (regularModule C)).M →ₗ[A.Aᵐᵒᵖ] N.M where
  toFun := W.step N f
  map_add' := map_add _
  map_smul' b x := by
    have h := W.step_mul N f x b.unop
    rwa [op_unop] at h

lemma step_mem (f : C.A →ₗ[R] N.M) {m : ℤ} {x : C.A} (hx : x ∈ C.grading m) :
    W.step N f x ∈ N.grading (m - 1) := by
  rw [W.grading_eq_span] at hx
  induction hx using Submodule.span_induction with
  | mem _ hu =>
    obtain ⟨s, rfl, rfl⟩ := hu
    rw [W.step_basis]
    exact N.mem_grading_congr (by ring)
      (N.smul_mem _ _ _ _ (bound_mem N _ _) (W.tail_mem s))
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
  | smul r _ _ h1 => rw [map_smul]; exact Submodule.smul_mem _ r h1

lemma step_eq_zero (f : C.A →ₗ[R] N.M) {K : ℕ}
    (hf : ∀ x ∈ W.hSpan K, f x = 0) {x : C.A} (hx : x ∈ W.hSpan K) : W.step N f x = 0 := by
  induction hx using Submodule.span_induction with
  | mem _ hu =>
    obtain ⟨s, hs, rfl⟩ := hu
    rw [W.step_basis, hf _ (W.basisElem_mem_hSpan _ (by rwa [W.wt_head])),
      bound_zero, smul_zero]
  | zero => exact map_zero _
  | add _ _ _ _ h1 h2 => rw [map_add, h1, h2, add_zero]
  | smul r _ _ h1 => rw [map_smul, h1, smul_zero]

/-- Residual map after one step. -/
def nextHom (g : restrictScalars φ (regularModule C) ⟶ N) :
    restrictScalars φ (regularModule C) ⟶ N :=
  g - commutatorHom (W.stepLin N g.toFun) (fun _ _ hx ↦ W.step_mem N g.toFun hx)

lemma nextHom_apply (g : restrictScalars φ (regularModule C) ⟶ N) (x : C.A) :
    (W.nextHom N g).toFun x = g.toFun x - (N.d (W.step N g.toFun x) + W.step N g.toFun (C.d x)) := by
  rw [nextHom, Hom.hom_sub_toFun, LinearMap.sub_apply, commutatorHom_toFun_apply]; rfl

lemma nextHom_eq_zero (hN : N.toCochainComplex.Acyclic)
    (g : restrictScalars φ (regularModule C) ⟶ N) {K : ℕ}
    (hg : ∀ x ∈ W.hSpan K, g.toFun x = 0) {x : C.A} (hx : x ∈ W.hSpan (K + 1)) :
    (W.nextHom N g).toFun x = 0 := by
  induction hx using Submodule.span_induction with
  | mem _ hu =>
    obtain ⟨s, hs, rfl⟩ := hu
    set h := W.head s
    have hsm := (W.nextHom N g).map_smul (W.basis h) (W.tail s)
    change (W.nextHom N g).toFun (W.basis h * φ.toAlgebraHom (W.tail s)) = _ at hsm
    rw [W.reconstruct s, hsm, W.nextHom_apply]
    have hdh : W.step N g.toFun (C.d (W.basis h)) = 0 :=
      W.step_eq_zero N _ hg (W.hSpan_mono (by omega) (W.d_head_lt s))
    rw [hdh, add_zero]
    rcases Nat.lt_or_ge (W.wt s) K with hK | hK
    · have hm : W.basis h ∈ W.hSpan K := W.basisElem_mem_hSpan h (by rw [W.wt_head]; exact hK)
      rw [hg _ hm, W.step_eq_zero N _ hg hm, map_zero, sub_zero, smul_zero]
    · have hdmem : C.d (W.basis h) ∈ W.hSpan K := W.hSpan_mono (by omega) (W.d_head_lt s)
      have hgr : g.toFun (W.basis h) ∈ N.grading (W.deg h) :=
        g.map_grading _ _ (W.single_mem h)
      have hcyc : N.d (g.toFun (W.basis h)) = 0 := by
        have := LinearMap.congr_fun g.map_d (W.basis h)
        simp only [LinearMap.coe_comp, Function.comp_apply] at this
        rw [← this]; exact hg _ hdmem
      rw [W.step_basis, W.head_head s, W.tail_head s]
      dsimp only [h] at hgr hcyc ⊢
      have hdb : N.d (bound N (W.deg (W.head s)) (g.toFun (W.basis (W.head s)))) =
          g.toFun (W.basis (W.head s)) := d_bound_gen N hN hgr hcyc
      rw [N.leibniz _ 0 _ _ (bound_mem N _ _) (W.idem_mem (W.head s)), W.idem_d (W.head s),
        op_zero, zero_smul, smul_zero, add_zero]
      erw [hdb]
      have hge := g.map_smul (W.basis h) (W.idem h)
      change g.toFun (W.basis h * φ.toAlgebraHom (W.idem h)) = _ at hge
      have hhr : W.basis h * φ.toAlgebraHom (W.idem h) = W.basis h := by
        conv_rhs => rw [W.reconstruct h, W.head_head s, W.tail_head s]
      rw [hhr] at hge
      rw [← hge, sub_self, smul_zero]
  | zero => exact map_zero _
  | add _ _ _ _ h1 h2 => rw [map_add, h1, h2, add_zero]
  | smul r _ _ h1 => rw [map_smul, h1, smul_zero]

/-- Iterated residual maps. -/
def homSeq (g : restrictScalars φ (regularModule C) ⟶ N) :
    ℕ → (restrictScalars φ (regularModule C) ⟶ N)
  | 0 => g
  | K + 1 => W.nextHom N (homSeq g K)

lemma homSeq_eq_zero (hN : N.toCochainComplex.Acyclic)
    (g : restrictScalars φ (regularModule C) ⟶ N) (K : ℕ) :
    ∀ x ∈ W.hSpan K, (W.homSeq N g K).toFun x = 0 := by
  induction K with
  | zero =>
    intro x hx
    have hbot : W.hSpan 0 = ⊥ := by
      rw [hSpan, Submodule.span_eq_bot]; rintro _ ⟨_, h, _⟩; exact absurd h (Nat.not_lt_zero _)
    rw [hbot, Submodule.mem_bot] at hx; rw [hx, map_zero]
  | succ K ih => exact fun _ hx ↦ W.nextHom_eq_zero N hN _ ih hx

/-- Total null-homotopy. -/
def totalHom (g : restrictScalars φ (regularModule C) ⟶ N) : C.A →ₗ[R] N.M :=
  W.basis.constr R fun s ↦ ∑ K ∈ Finset.range (W.wt s + 1), W.step N (W.homSeq N g K).toFun (W.basis s)

lemma totalHom_eq_sum (hN : N.toCochainComplex.Acyclic)
    (g : restrictScalars φ (regularModule C) ⟶ N) {L : ℕ} {x : C.A} (hx : x ∈ W.hSpan L) :
    W.totalHom N g x = ∑ K ∈ Finset.range L, W.step N (W.homSeq N g K).toFun x := by
  induction hx using Submodule.span_induction with
  | mem _ hu =>
    obtain ⟨s, hs, rfl⟩ := hu
    rw [totalHom, W.basis.constr_basis]
    refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun K _ hK ↦ ?_
    rw [Finset.mem_range, not_lt] at hK
    exact W.step_eq_zero N _ (W.homSeq_eq_zero N hN g K) (W.basisElem_mem_hSpan s (by omega))
  | zero => simp
  | add _ _ _ _ h1 h2 => rw [map_add, h1, h2, ← Finset.sum_add_distrib]; simp
  | smul r _ _ h1 => rw [map_smul, h1, Finset.smul_sum]; simp

include W in
/-- **A weighted head decomposition makes `C|_A` homotopically projective over `A`.** -/
theorem leftOrthogonal :
    (acyclic' A).leftOrthogonal ((toHomotopyCategory A).obj (restrictScalars φ (regularModule C))) := by
  rw [leftOrthogonal_acyclic_iff]
  intro N hN g
  have hlin : ∀ (b : A.Aᵐᵒᵖ) (x : C.A),
      W.totalHom N g (x * φ.toAlgebraHom b.unop) = b • W.totalHom N g x := fun b x ↦ by
    refine W.induction_C (P := fun z ↦ W.totalHom N g (z * φ.toAlgebraHom b.unop) = b • W.totalHom N g z) x
      (by rw [zero_mul, map_zero, smul_zero])
      (fun a c ha hc ↦ by rw [add_mul, map_add, map_add, smul_add, ha, hc])
      (fun r a ha ↦ by
        rw [smul_mul_assoc, map_smul, map_smul, ha, ← op_unop b, op_smul_rsmul']) fun s ↦ ?_
    have hs := W.basisElem_mem_hSpan s (Nat.lt_succ_self _)
    rw [W.totalHom_eq_sum N hN g hs, W.totalHom_eq_sum N hN g (W.mul_mem_hSpan hs _),
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun K _ ↦ by rw [W.step_mul, op_unop]
  refine ⟨{ toLinearMap := { toFun := W.totalHom N g, map_add' := map_add _, map_smul' := hlin }
            map_grading := fun m x hx ↦ by
              change W.totalHom N g x ∈ N.grading (m - 1)
              change x ∈ C.grading m at hx
              rw [W.grading_eq_span] at hx
              induction hx using Submodule.span_induction with
              | mem _ hu =>
                obtain ⟨s, rfl, rfl⟩ := hu
                rw [totalHom, W.basis.constr_basis]
                exact Submodule.sum_mem _ fun K _ ↦ W.step_mem N _ (W.single_mem s)
              | zero => rw [map_zero]; exact Submodule.zero_mem _
              | add _ _ _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
              | smul r _ _ h1 => rw [map_smul]; exact Submodule.smul_mem _ r h1
            homotopy_eq := fun x ↦ ?_ }⟩
  change g.toFun x - (0 : restrictScalars φ (regularModule C) ⟶ N).toFun x =
    N.d (W.totalHom N g x) + W.totalHom N g (C.d x)
  rw [Hom.hom_zero_toFun, LinearMap.zero_apply, sub_zero]
  have key : g.toFun = N.d ∘ₗ W.totalHom N g + W.totalHom N g ∘ₗ C.d := by
    refine W.basis.ext fun s ↦ ?_
    simp only [LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply]
    have hs := W.basisElem_mem_hSpan s (Nat.lt_succ_self _)
    rw [W.totalHom_eq_sum N hN g hs, W.totalHom_eq_sum N hN g (W.d_mem_hSpan hs),
      map_sum, ← Finset.sum_add_distrib]
    have hst : ∀ K, N.d (W.step N (W.homSeq N g K).toFun (W.basis s)) +
        W.step N (W.homSeq N g K).toFun (C.d (W.basis s)) =
        (W.homSeq N g K).toFun (W.basis s) - (W.homSeq N g (K + 1)).toFun (W.basis s) :=
      fun K ↦ by rw [homSeq, W.nextHom_apply, sub_sub_cancel]
    simp_rw [hst]
    rw [Finset.sum_range_sub', W.homSeq_eq_zero N hN g _ _ hs, sub_zero]; rfl
  exact LinearMap.congr_fun key x

end WeightedHeadDecomp

end AbstractWeighted

/-! ## Section 3: Setup for right Drinfeld quotient of `shuffleDGA2` and induced tests -/

section Setup

variable {R : Type} [CommRing R]
  {n₁ n₂ : ℕ} [Q₁ : Quiver.{0} (Fin n₁)] [Q₂ : Quiver.{0} (Fin n₂)]
  (D₁ : QuiverDGData R (n := n₁)) (D₂ : QuiverDGData R (n := n₂))
  (isPin₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → Bool)
  (isPin₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → Bool)
  (hpf₁ : ∀ {i j : Fin n₁} (e : Q₁.Hom i j), IsPinFree isPin₁ (D₁.boundary e))
  (hpf₂ : ∀ {i j : Fin n₂} (e : Q₂.Hom i j), IsPinFree isPin₂ (D₂.boundary e))

/-- Extend `isPin₂` to `drinQuiver T` by marking all Drinfeld arrows pin-free. -/
def drinIsPin {ι : Type} (T : ι → DrinfeldTest D₂) :
    ∀ {i j : Fin n₂}, @Quiver.Hom (Fin n₂) (drinQuiver T) i j → Bool
  | _, _, Sum.inl α => isPin₂ α
  | _, _, Sum.inr _ => false

lemma pinCount_drinIsPin_liftOld {ι : Type} (T : ι → DrinfeldTest D₂)
    {a b : Fin n₂} (q : Quiver.Path a b) :
    @pinCount n₂ (drinQuiver T) (drinIsPin D₂ isPin₂ T) a b
      (@liftOld (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T) a b q) =
      pinCount isPin₂ q := by
  induction q with
  | nil => rfl
  | cons q α ih =>
    rw [@liftOld_cons (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T),
      @pinCount_cons n₂ (drinQuiver T), pinCount_cons, ih]; rfl

lemma drinInclAlg_hasPinCount {ι : Type} (T : ι → DrinfeldTest D₂) {m : ℕ}
    {x : pathAlgebra R (Fin n₂)} (hx : HasPinCount isPin₂ m x) :
    @HasPinCount n₂ (drinQuiver T) R _ (drinIsPin D₂ isPin₂ T) m (drinInclAlg T x) := by
  rw [pathAlgebra_eq_sum x, map_sum]
  refine @HasPinCount.sum n₂ (drinQuiver T) R _ _ _ _ m _ fun ⟨a, b, q⟩ hq ↦ ?_
  rw [map_smul, drinInclAlg_ofPath]
  exact @HasPinCount.smul n₂ (drinQuiver T) R _ _ m _ _
    (@HasPinCount.ofPath n₂ (drinQuiver T) R _ _ m _
      ((pinCount_drinIsPin_liftOld D₂ isPin₂ T q).trans (hx _ hq)))

include hpf₂ in
/-- If `D₂` has pin-free boundaries and every `(T k).δ a b` is pin-free, then `drinData T` has
pin-free boundaries for `drinIsPin`. -/
theorem drinIsPinFree {ι : Type} (T : ι → DrinfeldTest D₂)
    (hTpf : ∀ k a b, IsPinFree isPin₂ ((T k).δ a b))
    {i j : Fin n₂} (e : @Quiver.Hom (Fin n₂) (drinQuiver T) i j) :
    @IsPinFree n₂ (drinQuiver T) R _ (drinIsPin D₂ isPin₂ T)
      (@QuiverDGData.boundary R _ n₂ (drinQuiver T) (drinData T) i j e) := by
  rcases e with α | ⟨k, a, b, rfl, rfl⟩
  · exact drinInclAlg_hasPinCount D₂ isPin₂ T (hpf₂ α)
  · have hδpf : ∀ x y, @IsPinFree n₂ (drinQuiver T) R _ (drinIsPin D₂ isPin₂ T)
        (drinInclAlg T ((T k).δ x y)) := fun x y ↦ drinInclAlg_hasPinCount D₂ isPin₂ T (hTpf k x y)
    have hgen : ∀ x y : Fin (T k).size,
        @IsPinFree n₂ (drinQuiver T) R _ (drinIsPin D₂ isPin₂ T) (drinGen T k x y) :=
      fun x y ↦ @HasPinCount.ofArrow_false n₂ (drinQuiver T) R _ (drinIsPin D₂ isPin₂ T) _ _
        (drinArrow T k x y) rfl
    change @IsPinFree n₂ (drinQuiver T) R _ (drinIsPin D₂ isPin₂ T) (drinGenBoundary T k a b)
    refine @HasPinCount.sub n₂ (drinQuiver T) R _ _ 0 _ _
      (@HasPinCount.sub n₂ (drinQuiver T) R _ _ 0 _ _ ?_ ?_) ?_
    · split_ifs
      · exact @HasPinCount.zsmul n₂ (drinQuiver T) R _ _ 0 _ _
          (@HasPinCount.vertexIdempotent n₂ (drinQuiver T) R _ _ _)
      · exact @HasPinCount.zero n₂ (drinQuiver T) R _ _ 0
    · exact @HasPinCount.zsmul n₂ (drinQuiver T) R _ _ 0 _ _
        (@HasPinCount.sum n₂ (drinQuiver T) R _ _ _ _ 0 _ fun c _ ↦ by
          simpa using @HasPinCount.mul n₂ (drinQuiver T) R _ (drinIsPin D₂ isPin₂ T) 0 0 _ _
            (hδpf a c) (hgen c b))
    · exact @HasPinCount.zsmul n₂ (drinQuiver T) R _ _ 0 _ _
        (@HasPinCount.sum n₂ (drinQuiver T) R _ _ _ _ 0 _ fun c _ ↦ by
          simpa using @HasPinCount.mul n₂ (drinQuiver T) R _ (drinIsPin D₂ isPin₂ T) 0 0 _ _
            (hgen a c) (hδpf c b))

variable {ι : Type} (T : ι → DrinfeldTest D₂)
  (hTpf : ∀ k a b, IsPinFree isPin₂ ((T k).δ a b))

/-- The source shuffle DG algebra `B = shuffleDGA2 D₁ D₂`. -/
abbrev shuffleB : DifferentialGradedAlgebra.{0, 0} R :=
  shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂

/-- The target shuffle DG algebra `S = shuffleDGA2 D₁ (drinData T)`. -/
abbrev shuffleS : DifferentialGradedAlgebra.{0, 0} R :=
  @shuffleDGA2 R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ (drinIsPin D₂ isPin₂ T)
    hpf₁ (fun {_ _} e ↦ drinIsPinFree D₂ isPin₂ hpf₂ T hTpf e)

/-- Canonical DG algebra map `shuffleDGA2 D₁ D₂ → shuffleDGA2 D₁ (drinData T)`. -/
def shuffleDrinRHom :
    (shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).Hom
      (shuffleS D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf) :=
  shuffleLiftPair2 D₁ D₂ isPin₁ isPin₂ (hpf₁ := hpf₁) (hpf₂ := hpf₂)
    (@shuffleInclL2 R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ (drinIsPin D₂ isPin₂ T)
      hpf₁ (drinIsPinFree D₂ isPin₂ hpf₂ T hTpf))
    ((@shuffleInclR2 R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ (drinIsPin D₂ isPin₂ T)
      hpf₁ (drinIsPinFree D₂ isPin₂ hpf₂ T hTpf)).comp (drinHom T))
    (fun p ⟨a, b, q⟩ hpq ↦ by
      change (@shuffleInclR2 R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ (drinIsPin D₂ isPin₂ T)
          hpf₁ (fun {_ _} e ↦ drinIsPinFree D₂ isPin₂ hpf₂ T hTpf e)).toAlgebraHom
            (drinInclAlg T (ofPath ⟨a, b, q⟩)) * _ = _
      have hcomm := @shuffleInclL2_comm_R2_ofPath R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T)
        isPin₁ (drinIsPin D₂ isPin₂ T) hpf₁ (fun {_ _} e ↦ drinIsPinFree D₂ isPin₂ hpf₂ T hTpf e) p
        ⟨a, b, @liftOld (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T) a b q⟩
        (hpq.imp id fun h ↦ (pinCount_drinIsPin_liftOld D₂ isPin₂ T q).trans h)
      have hdeg : @Quiver.Path.addWeight (Fin n₂) (drinQuiver T) ℤ _
          (@QuiverDGData.degree R _ n₂ (drinQuiver T) (drinData T)) a b
          (@liftOld (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T) a b q) =
          q.addWeight D₂.degree :=
        @addWeight_liftOld R _ n₂ (drinQuiver T) Q₂.Hom (DrinArrow T) (drinCls T) (drinData T) D₂
          (fun _ ↦ rfl) a b q
      rw [hdeg, ← drinInclAlg_ofPath T q] at hcomm
      exact hcomm)

lemma shuffleDrinRHom_comp_inclL2 :
    (shuffleDrinRHom D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf).comp
        (shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂) =
      @shuffleInclL2 R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ (drinIsPin D₂ isPin₂ T)
        hpf₁ (drinIsPinFree D₂ isPin₂ hpf₂ T hTpf) :=
  shuffleLiftPair2_comp_inclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ _ _ _

lemma shuffleDrinRHom_comp_inclR2 :
    (shuffleDrinRHom D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf).comp
        (shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂) =
      (@shuffleInclR2 R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ (drinIsPin D₂ isPin₂ T)
        hpf₁ (drinIsPinFree D₂ isPin₂ hpf₂ T hTpf)).comp (drinHom T) :=
  shuffleLiftPair2_comp_inclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ _ _ _

lemma addWeight_liftOld_drinDegree {a b : Fin n₂} (q : Quiver.Path a b) :
    @Quiver.Path.addWeight (Fin n₂) (drinQuiver T) ℤ _ (drinDegree T) a b
      (@liftOld (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T) a b q) =
      q.addWeight D₂.degree :=
  @addWeight_liftOld R _ n₂ (drinQuiver T) Q₂.Hom (DrinArrow T) (drinCls T) (drinData T) D₂
    (fun _ ↦ rfl) a b q

/-- Lift a `ShuffleIdx2` for `(D₁, D₂)` to `(D₁, drinData T)` via `liftOld`. -/
def liftShuffleIdx (s : ShuffleIdx2 isPin₁ isPin₂) :
    @ShuffleIdx2 n₁ n₂ Q₁ (drinQuiver T) isPin₁ (drinIsPin D₂ isPin₂ T) :=
  ⟨(s.1.1, s.1.2.1,
    (⟨s.1.2.2.1, s.1.2.2.2.1,
      @liftOld (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T) _ _ s.1.2.2.2.2⟩ :
        @TauCeti.Quiver.TotalPath (Fin n₂) (drinQuiver T))),
    s.2.1, (pinCount_drinIsPin_liftOld D₂ isPin₂ T _).trans s.2.2⟩

lemma shuffleDrinRHom_single (s : ShuffleIdx2 isPin₁ isPin₂) :
    (shuffleDrinRHom D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf).toAlgebraHom
        (Finsupp.single s (1 : R)) =
      Finsupp.single (liftShuffleIdx D₂ isPin₁ isPin₂ T s) (1 : R) := by
  let φ := shuffleDrinRHom D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf
  let _ := (shuffleB D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).ring
  let _ := (shuffleS D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf).ring
  have hL : ∀ x, φ.toAlgebraHom ((shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom x) =
      (@shuffleInclL2 R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ (drinIsPin D₂ isPin₂ T)
        hpf₁ (drinIsPinFree D₂ isPin₂ hpf₂ T hTpf)).toAlgebraHom x :=
    fun x ↦ congrArg (fun f ↦ f.toAlgebraHom x) (shuffleDrinRHom_comp_inclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf)
  have hR : ∀ y, φ.toAlgebraHom ((shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom y) =
      (@shuffleInclR2 R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ (drinIsPin D₂ isPin₂ T)
        hpf₁ (drinIsPinFree D₂ isPin₂ hpf₂ T hTpf)).toAlgebraHom (drinInclAlg T y) :=
    fun y ↦ congrArg (fun f ↦ f.toAlgebraHom y) (shuffleDrinRHom_comp_inclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf)
  rcases s with ⟨⟨w, p, q⟩, hp, hq⟩
  induction w generalizing p q with
  | nil =>
    have hp0 : pinCount isPin₁ p.2.2 = 0 := hp
    have hq0 : pinCount isPin₂ q.2.2 = 0 := hq
    have heq : (Finsupp.single (⟨([], p, q), hp, hq⟩ : ShuffleIdx2 isPin₁ isPin₂) (1 : R) :
          (shuffleB D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).A) =
        (shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom (ofPath p) *
          (shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom (ofPath q) := by
      rw [shuffleInclL2_mul_inclR2_ofPath,
        show List.replicate (pinCount isPin₁ p.2.2) false ++ List.replicate (pinCount isPin₂ q.2.2) true = []
          by rw [hp0, hq0]; rfl]
      exact (embedShuffle2_ofPath [] p q ⟨hp, hq⟩).symm
    rcases q with ⟨a, b, q⟩
    change φ.toAlgebraHom (Finsupp.single _ (1 : R)) = _
    rw [heq, map_mul, hL, hR, drinInclAlg_ofPath,
      @shuffleInclL2_mul_inclR2_ofPath R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁
        (drinIsPin D₂ isPin₂ T) hpf₁ (drinIsPinFree D₂ isPin₂ hpf₂ T hTpf),
      show List.replicate (pinCount isPin₁ p.2.2) false ++
          List.replicate (@pinCount n₂ (drinQuiver T) (drinIsPin D₂ isPin₂ T) a b _) true = [] by
        rw [hp0, pinCount_drinIsPin_liftOld, hq0]; rfl]
    exact @embedShuffle2_ofPath R _ n₁ n₂ Q₁ (drinQuiver T) _ _ [] _ _ _
  | cons b w' ih =>
    cases b
    · rcases p with ⟨i, j, p⟩
      set sp := splitFirstPin isPin₁ p (by simp at hp; omega)
      have hrest_pc : pinCount isPin₁ sp.rest = w'.count false := by
        have := sp.pinCount_eq; simp only [List.count_cons_self] at hp; omega
      have hq_pc : pinCount isPin₂ q.2.2 = w'.count true := by simpa using hq
      have hhead_pc : HasPinCount (R := R) isPin₁ 1 (ofPath ⟨sp.mid₂, j, sp.pref⟩ * ofArrow sp.arrow) := by
        have ha : HasPinCount (R := R) isPin₁ 1 (ofArrow sp.arrow) := by
          simpa [sp.hpin] using HasPinCount.ofArrow (R := R) isPin₁ sp.arrow
        simpa using (HasPinCount.ofPath (R := R) ⟨sp.mid₂, j, sp.pref⟩ sp.hpref).mul ha
      let rhs : (shuffleB D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).A :=
        Finsupp.single (⟨(w', ⟨i, sp.mid₁, sp.rest⟩, q), hrest_pc, hq_pc⟩ : ShuffleIdx2 isPin₁ isPin₂) 1
      have heq : (Finsupp.single (⟨(false :: w', ⟨i, j, p⟩, q), hp, hq⟩ : ShuffleIdx2 isPin₁ isPin₂) (1 : R) :
            (shuffleB D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).A) =
          (shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom
              (ofPath ⟨sp.mid₂, j, sp.pref⟩ * ofArrow sp.arrow) * rhs := by
        change _ = shuffleMulBil2 D₁ D₂ isPin₁ isPin₂ _ _
        dsimp only [rhs]
        rw [shuffleInclL2_of_hasPinCount D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ hhead_pc,
          ← embedShuffle2_ofPath w' ⟨i, sp.mid₁, sp.rest⟩ q ⟨hrest_pc, hq_pc⟩,
          shuffleMulBil2_embed D₁ D₂ isPin₁ isPin₂
            (by simpa [List.count_replicate] using hhead_pc)
            (by simpa [List.count_replicate] using HasPinCount.one (R := R) isPin₂)
            (HasPinCount.ofPath _ hrest_pc) (HasPinCount.ofPath _ hq_pc)
            (SetLike.one_mem_graded _) (ofPath_mem_gradeBy (k := R) D₁.degree ⟨i, sp.mid₁, sp.rest⟩),
          ← sp.ofPath_eq (R := R), one_mul]
        simp only [zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul, List.replicate_one,
          List.singleton_append]
        exact (embedShuffle2_ofPath (false :: w') ⟨i, j, p⟩ q ⟨hp, hq⟩).symm
      change φ.toAlgebraHom _ = _
      rw [heq, map_mul, hL]
      dsimp only [rhs]
      rw [ih ⟨i, sp.mid₁, sp.rest⟩ q hrest_pc hq_pc]
      change @shuffleMulBil2 R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ (drinIsPin D₂ isPin₂ T) _ _ = _
      rw [@shuffleInclL2_of_hasPinCount R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁
            (drinIsPin D₂ isPin₂ T) hpf₁ (drinIsPinFree D₂ isPin₂ hpf₂ T hTpf) _ _ hhead_pc,
        ← @embedShuffle2_single R _ n₁ n₂ Q₁ (drinQuiver T) _ _ (liftShuffleIdx D₂ isPin₁ isPin₂ T _)]
      dsimp only [liftShuffleIdx]
      rw [@shuffleMulBil2_embed R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ (drinIsPin D₂ isPin₂ T)
          _ _ _ _ _ _ 0 (sp.rest.addWeight D₁.degree)
          (by simpa [List.count_replicate] using hhead_pc)
          (by simpa [List.count_replicate] using @HasPinCount.one n₂ (drinQuiver T) R _ _)
          (HasPinCount.ofPath _ hrest_pc)
          (@HasPinCount.ofPath n₂ (drinQuiver T) R _ _ _ _
            ((pinCount_drinIsPin_liftOld D₂ isPin₂ T _).trans hq_pc))
          (SetLike.one_mem_graded _) (ofPath_mem_gradeBy (k := R) D₁.degree ⟨i, sp.mid₁, sp.rest⟩),
        ← sp.ofPath_eq (R := R), one_mul]
      simp only [zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul, List.replicate_one,
        List.singleton_append]
      exact @embedShuffle2_ofPath R _ n₁ n₂ Q₁ (drinQuiver T) _ _ (false :: w') _ _ _
    · rcases q with ⟨a, b, q⟩
      set sq := splitFirstPin isPin₂ q (by simp at hq; omega)
      have hrest_pc : pinCount isPin₂ sq.rest = w'.count true := by
        have := sq.pinCount_eq; simp only [List.count_cons_self] at hq; omega
      have hp_pc : pinCount isPin₁ p.2.2 = w'.count false := by simpa using hp
      have hhead_pc : HasPinCount (R := R) isPin₂ 1 (ofPath ⟨sq.mid₂, b, sq.pref⟩ * ofArrow sq.arrow) := by
        have ha : HasPinCount (R := R) isPin₂ 1 (ofArrow sq.arrow) := by
          simpa [sq.hpin] using HasPinCount.ofArrow (R := R) isPin₂ sq.arrow
        simpa using (HasPinCount.ofPath (R := R) ⟨sq.mid₂, b, sq.pref⟩ sq.hpref).mul ha
      have hhead_g : (ofPath ⟨sq.mid₂, b, sq.pref⟩ * ofArrow sq.arrow : pathAlgebra R (Fin n₂)) ∈
          gradeBy R D₂.degree (sq.pref.addWeight D₂.degree + D₂.degree sq.arrow) :=
        SetLike.mul_mem_graded (ofPath_mem_gradeBy (k := R) D₂.degree ⟨sq.mid₂, b, sq.pref⟩)
          (ofArrow_mem_gradeBy D₂.degree sq.arrow)
      let rhs : (shuffleB D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).A :=
        Finsupp.single (⟨(w', p, ⟨a, sq.mid₁, sq.rest⟩), hp_pc, hrest_pc⟩ : ShuffleIdx2 isPin₁ isPin₂) 1
      have heq : (Finsupp.single (⟨(true :: w', p, ⟨a, b, q⟩), hp, hq⟩ : ShuffleIdx2 isPin₁ isPin₂) (1 : R) :
            (shuffleB D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).A) =
          ((p.2.2.addWeight D₁.degree * (sq.pref.addWeight D₂.degree + D₂.degree sq.arrow)).negOnePow : ℤ) •
            ((shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom
                (ofPath ⟨sq.mid₂, b, sq.pref⟩ * ofArrow sq.arrow) * rhs) := by
        change _ = _ • shuffleMulBil2 D₁ D₂ isPin₁ isPin₂ _ _
        dsimp only [rhs]
        rw [shuffleInclR2_of_hasPinCount D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ hhead_pc,
          ← embedShuffle2_ofPath w' p ⟨a, sq.mid₁, sq.rest⟩ ⟨hp_pc, hrest_pc⟩,
          shuffleMulBil2_embed D₁ D₂ isPin₁ isPin₂
            (by simpa [List.count_replicate] using HasPinCount.one (R := R) isPin₁)
            (by simpa [List.count_replicate] using hhead_pc)
            (HasPinCount.ofPath _ hp_pc) (HasPinCount.ofPath _ hrest_pc)
            hhead_g (ofPath_mem_gradeBy D₁.degree p),
          one_mul, ← sq.ofPath_eq (R := R), mul_comm (sq.pref.addWeight D₂.degree + D₂.degree sq.arrow),
          sgn_smul_smul']
        simp only [List.replicate_one, List.singleton_append]
        exact (embedShuffle2_ofPath (true :: w') p ⟨a, b, q⟩ ⟨hp, hq⟩).symm
      change φ.toAlgebraHom _ = _
      rw [heq, map_zsmul, map_mul, hR]
      dsimp only [rhs]
      rw [ih p ⟨a, sq.mid₁, sq.rest⟩ hp_pc hrest_pc]
      change _ • @shuffleMulBil2 R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ (drinIsPin D₂ isPin₂ T) _ _ = _
      have hhead_pc' := drinInclAlg_hasPinCount D₂ isPin₂ T hhead_pc
      have hhead_g' : drinInclAlg T (ofPath ⟨sq.mid₂, b, sq.pref⟩ * ofArrow sq.arrow) ∈
          (drinAlg T).grading (sq.pref.addWeight D₂.degree + D₂.degree sq.arrow) :=
        (drinHom T).map_grading _ _ hhead_g
      rw [@shuffleInclR2_of_hasPinCount R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁
            (drinIsPin D₂ isPin₂ T) hpf₁ (drinIsPinFree D₂ isPin₂ hpf₂ T hTpf) _ _ hhead_pc',
        ← @embedShuffle2_single R _ n₁ n₂ Q₁ (drinQuiver T) _ _ (liftShuffleIdx D₂ isPin₁ isPin₂ T _)]
      dsimp only [liftShuffleIdx]
      rw [@shuffleMulBil2_embed R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ (drinIsPin D₂ isPin₂ T)
          _ _ _ _ _ _ (sq.pref.addWeight D₂.degree + D₂.degree sq.arrow) (p.2.2.addWeight D₁.degree)
          (by simpa [List.count_replicate] using HasPinCount.one (R := R) isPin₁)
          (by simpa [List.count_replicate] using hhead_pc')
          (HasPinCount.ofPath _ hp_pc)
          (@HasPinCount.ofPath n₂ (drinQuiver T) R _ _ _ _
            ((pinCount_drinIsPin_liftOld D₂ isPin₂ T _).trans hrest_pc))
          hhead_g' (ofPath_mem_gradeBy D₁.degree p),
        one_mul, mul_comm (sq.pref.addWeight D₂.degree + D₂.degree sq.arrow), sgn_smul_smul']
      rw [← drinInclAlg_ofPath, ← map_mul, ← sq.ofPath_eq (R := R), drinInclAlg_ofPath]
      simp only [List.replicate_one, List.singleton_append]
      exact @embedShuffle2_ofPath R _ n₁ n₂ Q₁ (drinQuiver T) _ _ (true :: w') _ _ _

/-- Induced right-coordinate twisted complex `e_i ⊗ (T k)` over `shuffleDGA2 D₁ D₂`. -/
def shuffleTestR (k : ι) (i : Fin n₁) :
    TwistCol.Data (shuffleB D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂) (Fin (T k).size) where
  deg a := (T k).deg a
  f a := Finsupp.single (shuffleNil2 isPin₁ isPin₂ i ((T k).v a)) (1 : R)
  f_mem a := by
    rw [← shuffleInclL2_idem_mul_inclR2_idem]
    simpa using SetLike.mul_mem_graded
      ((shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).map_grading 0 _
        (vertexIdempotent_mem_gradeBy_zero D₁.degree i))
      ((shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).map_grading 0 _
        (vertexIdempotent_mem_gradeBy_zero D₂.degree ((T k).v a)))
  f_idem a := by
    have h := (shuffleGradedVertexBasis2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).idem_self
      (finProdFinEquiv (i, (T k).v a))
    rwa [shuffleGradedVertexBasis2_idem] at h
  f_d a := by
    have h := (shuffleGradedVertexBasis2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).idem_d
      (finProdFinEquiv (i, (T k).v a))
    rwa [shuffleGradedVertexBasis2_idem] at h
  δ a b :=
    let eB : (shuffleB D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).A :=
      Finsupp.single (shuffleNil2 isPin₁ isPin₂ i ((T k).v b)) (1 : R)
    (shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom ((T k).δ a b) * eB
  δ_mem a b := by
    have h1 := (shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).map_grading _ _ ((T k).δ_mem a b)
    have h2 : Finsupp.single (shuffleNil2 isPin₁ isPin₂ i ((T k).v b)) (1 : R) ∈
        (shuffleB D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).grading 0 := by
      have h := (shuffleGradedVertexBasis2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).idem_mem
        (finProdFinEquiv (i, (T k).v b))
      rwa [shuffleGradedVertexBasis2_idem] at h
    simpa using SetLike.mul_mem_graded h1 h2
  δ_left a b := by
    rw [← shuffleInclL2_idem_mul_inclR2_idem, ← shuffleInclL2_idem_mul_inclR2_idem]
    have hc : (shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom ((T k).δ a b) *
        (shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom (vertexIdempotent R i) =
        (shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom (vertexIdempotent R i) *
          (shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom ((T k).δ a b) := by
      have h := shuffleInclL2_comm_R2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂
        (vertexIdempotent_mem_gradeBy_zero D₁.degree i) ((T k).δ_mem a b)
        (Or.inl (HasPinCount.vertexIdempotent isPin₁ i))
      simpa using h
    calc _ = (shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom (vertexIdempotent R i) *
          ((shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom (vertexIdempotent R ((T k).v a)) *
            (shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom ((T k).δ a b)) *
          ((shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom (vertexIdempotent R i) *
            (shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom (vertexIdempotent R ((T k).v b))) := by
              simp only [mul_assoc]
      _ = _ := by
          rw [← map_mul, (T k).δ_left, ← mul_assoc, ← mul_assoc,
            show (shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom (vertexIdempotent R i) *
                (shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom ((T k).δ a b) *
                (shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom (vertexIdempotent R i) =
              (shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom ((T k).δ a b) *
                ((shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom (vertexIdempotent R i) *
                  (shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom (vertexIdempotent R i)) by
              rw [← hc, mul_assoc],
            ← map_mul, vertexIdempotent_mul_self, mul_assoc]
  δ_right a b := by
    rw [mul_assoc]
    have h := (shuffleGradedVertexBasis2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).idem_self
      (finProdFinEquiv (i, (T k).v b))
    rw [shuffleGradedVertexBasis2_idem] at h
    exact congrArg _ h
  mc j l := by
    let B := shuffleB D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂
    let iL := (shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom
    let iR := (shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom
    have hc : ∀ (x : pathAlgebra R (Fin n₂)),
        iL (vertexIdempotent R i) * iR x = iR x * iL (vertexIdempotent R i) := fun x ↦ by
      rw [pathAlgebra_eq_sum x, map_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [map_smul, mul_smul_comm, smul_mul_assoc]
      congr 1
      have h := shuffleInclL2_comm_R2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂
        (vertexIdempotent_mem_gradeBy_zero D₁.degree i) (ofPath_mem_gradeBy D₂.degree q)
        (Or.inl (HasPinCount.vertexIdempotent isPin₁ i))
      simpa using h.symm
    let eB (v : Fin n₂) : B.A := Finsupp.single (shuffleNil2 isPin₁ isPin₂ i v) (1 : R)
    have heB (v : Fin n₂) : eB v = iL (vertexIdempotent R i) * iR (vertexIdempotent R v) :=
      (shuffleInclL2_idem_mul_inclR2_idem D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ i v).symm
    have hterm : ∀ c, (iR ((T k).δ j c) * eB ((T k).v c)) * (iR ((T k).δ c l) * eB ((T k).v l)) =
        iR ((T k).δ j c * (T k).δ c l) * eB ((T k).v l) := fun c ↦ by
      rw [heB, heB]
      calc _ = iR ((T k).δ j c) * (iL (vertexIdempotent R i) *
            (iR (vertexIdempotent R ((T k).v c)) * iR ((T k).δ c l))) *
            (iL (vertexIdempotent R i) * iR (vertexIdempotent R ((T k).v l))) := by simp only [mul_assoc]
        _ = iR ((T k).δ j c) * (iR ((T k).δ c l) * iL (vertexIdempotent R i)) *
            (iL (vertexIdempotent R i) * iR (vertexIdempotent R ((T k).v l))) := by
              rw [← map_mul, (T k).δ_left, hc]
        _ = (iR ((T k).δ j c) * iR ((T k).δ c l)) *
            ((iL (vertexIdempotent R i) * iL (vertexIdempotent R i)) * iR (vertexIdempotent R ((T k).v l))) := by
              simp only [mul_assoc]
        _ = _ := by rw [← map_mul, ← map_mul, vertexIdempotent_mul_self]
    have hd_idem : B.d (eB ((T k).v l)) = 0 := by
      have h := (shuffleGradedVertexBasis2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).idem_d
        (finProdFinEquiv (i, (T k).v l))
      rwa [shuffleGradedVertexBasis2_idem] at h
    have hmem_idem : eB ((T k).v l) ∈ B.grading 0 := by
      have h := (shuffleGradedVertexBasis2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).idem_mem
        (finProdFinEquiv (i, (T k).v l))
      rwa [shuffleGradedVertexBasis2_idem] at h
    have hd_eq : B.d (iR ((T k).δ j l) * eB ((T k).v l)) =
        iR (liftDerivation R D₂.degree D₂.boundary ((T k).δ j l)) * eB ((T k).v l) := by
      rw [B.leibniz _ 0 _ _
        ((shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).map_grading _ _ ((T k).δ_mem j l)) hmem_idem,
        hd_idem, mul_zero, smul_zero, add_zero,
        ← (shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).map_d]
    change ∑ c, (iR ((T k).δ j c) * eB ((T k).v c)) * (iR ((T k).δ c l) * eB ((T k).v l)) +
      (((T k).deg j).negOnePow : ℤ) • B.d (iR ((T k).δ j l) * eB ((T k).v l)) = 0
    simp_rw [hterm]
    rw [show B.d (iR ((T k).δ j l) * eB ((T k).v l)) =
        iR (liftDerivation R D₂.degree D₂.boundary ((T k).δ j l)) * eB ((T k).v l) from hd_eq]
    rw [← Finset.sum_mul, ← smul_mul_assoc, ← add_mul, ← map_sum, ← map_zsmul, ← map_add]
    exact (congrArg (fun z ↦ iR z * eB ((T k).v l)) ((T k).mc j l)).trans
      (by rw [map_zero, zero_mul])

/-- `shuffleTestR k i` is homotopically projective over `shuffleDGA2 D₁ D₂`. -/
theorem shuffleDrinR_test_leftOrthogonal (k : ι) (i : Fin n₁) :
    (acyclic' (shuffleB D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂)).leftOrthogonal
      ((toHomotopyCategory (shuffleB D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂)).obj
        (TwistCol.module (shuffleTestR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T k i))) :=
  TwistCol.leftOrthogonal _ (fun a ↦ a.1) fun a b hab ↦ by
    by_contra hle
    apply hab
    change (shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom ((T k).δ a b) * _ = 0
    rw [(T k).δ_tri a b (by omega), map_zero, zero_mul]

/-- **`shuffleTestR k i` is compact in `derivedCategory' (shuffleDGA2 D₁ D₂)`**, with no finiteness
assumption on the arrow sets of `Q₁` or `Q₂`. -/
theorem shuffleDrinR_test_compact (k : ι) (i : Fin n₁) :
    IsCompactObject.{0}
      ((toDerivedCategory' (shuffleB D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂)).obj
        (TwistCol.module (shuffleTestR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T k i))) := by
  classical
  let t := shuffleTestR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T k i
  let B := shuffleB D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂
  have hfin : IsFinite (TwistCol.module t) := by
    refine ⟨⟨Finset.univ.image (TwistCol.gen t), eq_top_iff.mpr fun x _ ↦ ?_⟩⟩
    rw [← (TwistCol.basis t).expand x]
    exact Submodule.sum_mem _ fun a _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
  exact isCompactObject_q_of_isFinite B hfin fun _ ↦
    bijective_q_map_of_leftOrthogonal (shuffleDrinR_test_leftOrthogonal D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T k i) _

end Setup

/-! ## Section 4: Left-orthogonality of `shuffleInclL2` and `shuffleDrinRHom` -/

section LeftOrthogonal

variable {R : Type} [CommRing R]
  {n₁ n₂ : ℕ} [Q₁ : Quiver.{0} (Fin n₁)] [Q₂ : Quiver.{0} (Fin n₂)]
  (D₁ : QuiverDGData R (n := n₁)) (D₂ : QuiverDGData R (n := n₂))
  (isPin₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → Bool)
  (isPin₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → Bool)
  (hpf₁ : ∀ {i j : Fin n₁} (e : Q₁.Hom i j), IsPinFree isPin₁ (D₁.boundary e))
  (hpf₂ : ∀ {i j : Fin n₂} (e : Q₂.Hom i j), IsPinFree isPin₂ (D₂.boundary e))

/-- Helper: `embedShuffle2 w x y` lies in the span of basis elements whose components lie in
the supports of `x` and `y` with the same word `w`. -/
private lemma embedShuffle2_mem_span_ltSpan
    {wt₁ : ∀ {a b : Fin n₁}, Q₁.Hom a b → ℕ} {wt₂ : ∀ {a b : Fin n₂}, Q₂.Hom a b → ℕ}
    {K₁ K₂ : ℕ} {w : List Bool} {x : pathAlgebra R (Fin n₁)} {y : pathAlgebra R (Fin n₂)}
    (hx : x ∈ ltSpan R wt₁ K₁) (hy : y ∈ ltSpan R wt₂ K₂)
    (P : Submodule R (ShuffleIdx2 isPin₁ isPin₂ →₀ R))
    (hP : ∀ (s : ShuffleIdx2 isPin₁ isPin₂),
      s.1.2.1.2.2.addWeight wt₁ + s.1.2.2.2.2.addWeight wt₂ + 1 < K₁ + K₂ →
      Finsupp.single s (1 : R) ∈ P) :
    embedShuffle2 isPin₁ isPin₂ w x y ∈ P := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ h1 h2 => simp only [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ h1 h2
  | smul r _ _ h1 => simp only [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ r h1
  | mem _ hu =>
    obtain ⟨p, hp, rfl⟩ := hu
    change p.2.2.addWeight wt₁ < K₁ at hp
    induction hy using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
    | smul r _ _ h1 => rw [map_smul]; exact Submodule.smul_mem _ r h1
    | mem _ hv =>
      obtain ⟨q, hq, rfl⟩ := hv
      change q.2.2.addWeight wt₂ < K₂ at hq
      by_cases h : pinCount isPin₁ p.2.2 = w.count false ∧ pinCount isPin₂ q.2.2 = w.count true
      · rw [embedShuffle2_ofPath w p q h]
        exact hP ⟨(w, p, q), h⟩ (by dsimp only; omega)
      · rw [embedShuffle2_ofPath_of_not w p q h]
        exact Submodule.zero_mem _

/-- **Left-orthogonality of `shuffleInclL2`**: when `D₁` and `D₂` are weighted, `shuffleDGA2 D₁ D₂`
restricted to `D₁` is homotopically projective over `D₁`. -/
theorem shuffleInclL2_leftOrthogonal
    {wt₁ : ∀ {a b : Fin n₁}, Q₁.Hom a b → ℕ} {wt₂ : ∀ {a b : Fin n₂}, Q₂.Hom a b → ℕ}
    (hw₁ : IsWeighted R wt₁ D₁) (hw₂ : IsWeighted R wt₂ D₂) :
    (acyclic' D₁.algebra).leftOrthogonal
      ((toHomotopyCategory D₁.algebra).obj
        (restrictScalars (shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂)
          (regularModule (shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂)))) := by
  let wH (s : ShuffleIdx2 isPin₁ isPin₂) : List Bool := (splitAfterNTrue (s.1.1.count true) s.1.1).1
  let wT (s : ShuffleIdx2 isPin₁ isPin₂) : List Bool := (splitAfterNTrue (s.1.1.count true) s.1.1).2
  let k₁ (s : ShuffleIdx2 isPin₁ isPin₂) : ℕ := (wH s).count false
  have hk₁ (s : ShuffleIdx2 isPin₁ isPin₂) : k₁ s ≤ pinCount isPin₁ s.1.2.1.2.2 := by
    rw [s.2.1]; exact splitAfterNTrue_count_false_le _ _
  let rP (s : ShuffleIdx2 isPin₁ isPin₂) := splitAfterNPins isPin₁ (k₁ s) s.1.2.1.2.2 (hk₁ s)
  let hd (s : ShuffleIdx2 isPin₁ isPin₂) : ShuffleIdx2 isPin₁ isPin₂ :=
    ⟨(wH s, ⟨(rP s).mid, s.1.2.1.2.1, (rP s).head⟩, s.1.2.2),
      (rP s).hpin, (s.2.2).trans (splitAfterNTrue_count_true _ _ le_rfl).symm⟩
  let tl (s : ShuffleIdx2 isPin₁ isPin₂) : pathAlgebra R (Fin n₁) :=
    ((s.1.2.2.2.2.addWeight D₂.degree * (rP s).tail.addWeight D₁.degree).negOnePow : ℤ) •
      ofPath ⟨s.1.2.1.1, (rP s).mid, (rP s).tail⟩
  let W : WeightedHeadDecomp (shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂)
      (ShuffleIdx2 isPin₁ isPin₂) :=
    { basis := (shuffleGradedVertexBasis2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).basis
      deg := shuffleDeg2 D₁ D₂ isPin₁ isPin₂
      single_mem := fun s ↦ single_mem_shuffleGrading2 s 1
      head := hd
      tail := tl
      wt := fun s ↦ (rP s).head.addWeight wt₁ + s.1.2.2.2.2.addWeight wt₂
      idem := fun s ↦ vertexIdempotent R s.1.2.1.1
      reconstruct := fun s ↦ by
        change Finsupp.single s 1 = shuffleMulBil2 D₁ D₂ isPin₁ isPin₂ (Finsupp.single (hd s) 1)
          ((shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom (tl s))
        dsimp only [tl]
        rw [map_zsmul, map_zsmul, shuffleInclL2_ofPath, ← embedShuffle2_single (hd s),
          shuffleMulBil2_embed D₁ D₂ isPin₁ isPin₂
            (HasPinCount.ofPath _ (hd s).2.1) (HasPinCount.ofPath _ (hd s).2.2)
            (by simpa [List.count_replicate] using HasPinCount.ofPath (R := R) (isPin := isPin₁)
                  ⟨s.1.2.1.1, (rP s).mid, (rP s).tail⟩ rfl)
            (by simpa [List.count_replicate] using HasPinCount.one (R := R) isPin₂)
            (ofPath_mem_gradeBy D₂.degree s.1.2.2)
            (ofPath_mem_gradeBy D₁.degree ⟨s.1.2.1.1, (rP s).mid, (rP s).tail⟩),
          sgn_smul_smul', ← (rP s).ofPath_eq, mul_one]
        have hw_eq : wH s ++ List.replicate (pinCount isPin₁ (rP s).tail) false = s.1.1 := by
          have ht0 : (wT s).count true = 0 := by
            have := splitAfterNTrue_snd_count_true (s.1.1.count true) s.1.1 le_rfl
            change (wT s).count true = s.1.1.count true - s.1.1.count true at this
            omega
          have htf : (wT s).count false = pinCount isPin₁ (rP s).tail := by
            rw [splitAfterNTrue_snd_count_false, (rP s).pinCount_tail, s.2.1]
          rw [← htf, ← replicate_false_of_count_true_zero (wT s) ht0]
          exact splitAfterNTrue_append _ _
        dsimp only [hd]; rw [hw_eq]; exact (embedShuffle2_single s).symm
      head_head := fun s ↦ by
        have hcnt : (wH s).count true = s.1.1.count true := splitAfterNTrue_count_true _ _ le_rfl
        have hidw : (splitAfterNTrue ((wH s).count true) (wH s)).1 = wH s := by
          rw [hcnt]; dsimp only [wH]; rw [splitAfterNTrue_idemp (s.1.1.count true) s.1.1 le_rfl]
        apply Subtype.ext; apply Prod.ext
        · exact hidw
        · refine Prod.ext ?_ rfl
          have hsame : ∀ (k' : ℕ) (hk' : k' = k₁ s) (h' : k' ≤ pinCount isPin₁ (rP s).head),
              (⟨(splitAfterNPins isPin₁ k' (rP s).head h').mid, s.1.2.1.2.1,
                (splitAfterNPins isPin₁ k' (rP s).head h').head⟩ : TauCeti.Quiver.TotalPath (Fin n₁)) =
              ⟨(rP s).mid, s.1.2.1.2.1, (rP s).head⟩ := fun k' hk' h' ↦ by
            subst hk'; exact (splitAfterNPins_idemp isPin₁ (k₁ s) s.1.2.1.2.2 (hk₁ s)).1
          exact hsame (k₁ (hd s)) (congrArg (List.count false) hidw) (hk₁ (hd s))
      tail_head := fun s ↦ by
        have hcnt : (wH s).count true = s.1.1.count true := splitAfterNTrue_count_true _ _ le_rfl
        have hidw : (splitAfterNTrue ((wH s).count true) (wH s)).1 = wH s := by
          rw [hcnt]; dsimp only [wH]; rw [splitAfterNTrue_idemp (s.1.1.count true) s.1.1 le_rfl]
        have hsame : ∀ (k' : ℕ) (hk' : k' = k₁ s) (h' : k' ≤ pinCount isPin₁ (rP s).head),
            ((s.1.2.2.2.2.addWeight D₂.degree *
                (splitAfterNPins isPin₁ k' (rP s).head h').tail.addWeight D₁.degree).negOnePow : ℤ) •
              ofPath ⟨(rP s).mid, (splitAfterNPins isPin₁ k' (rP s).head h').mid,
                (splitAfterNPins isPin₁ k' (rP s).head h').tail⟩ =
              vertexIdempotent R (rP s).mid := fun k' hk' h' ↦ by
          subst hk'
          have ht := (splitAfterNPins_idemp isPin₁ (k₁ s) s.1.2.1.2.2 (hk₁ s)).2
          have hdeg : (splitAfterNPins isPin₁ (k₁ s) (rP s).head h').tail.addWeight D₁.degree = 0 := by
            have := congrArg (fun x : TauCeti.Quiver.TotalPath (Fin n₁) ↦ x.2.2.addWeight D₁.degree) ht
            simpa using this
          rw [hdeg, mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul, ht,
            ← vertexIdempotent_eq_ofPath]
        exact hsame (k₁ (hd s)) (congrArg (List.count false) hidw) (hk₁ (hd s))
      idem_mem := fun s ↦ vertexIdempotent_mem_gradeBy_zero D₁.degree s.1.2.1.1
      idem_d := fun s ↦ liftDerivation_vertexIdempotent R D₁.degree D₁.boundary s.1.2.1.1
      tail_mem := fun s ↦ by
        dsimp only [tl, shuffleDeg2, hd]
        refine zsmul_mem ?_ _
        have h := congrArg (Quiver.Path.addWeight D₁.degree) (rP s).heq
        rw [Quiver.Path.addWeight_comp] at h
        refine (show (rP s).tail.addWeight D₁.degree =
            (s.1.2.1.2.2.addWeight D₁.degree + s.1.2.2.2.2.addWeight D₂.degree) -
              ((rP s).head.addWeight D₁.degree + s.1.2.2.2.2.addWeight D₂.degree) by omega) ▸
          ofPath_mem_gradeBy D₁.degree ⟨s.1.2.1.1, (rP s).mid, (rP s).tail⟩
      wt_head := fun s ↦ by
        have hcnt : (wH s).count true = s.1.1.count true := splitAfterNTrue_count_true _ _ le_rfl
        have hidw : (splitAfterNTrue ((wH s).count true) (wH s)).1 = wH s := by
          rw [hcnt]; dsimp only [wH]; rw [splitAfterNTrue_idemp (s.1.1.count true) s.1.1 le_rfl]
        change (rP (hd s)).head.addWeight wt₁ + s.1.2.2.2.2.addWeight wt₂ =
          (rP s).head.addWeight wt₁ + s.1.2.2.2.2.addWeight wt₂
        congr 1
        have hsame : ∀ (k' : ℕ) (hk' : k' = k₁ s) (h' : k' ≤ pinCount isPin₁ (rP s).head),
            (splitAfterNPins isPin₁ k' (rP s).head h').head.addWeight wt₁ =
              (rP s).head.addWeight wt₁ := fun k' hk' h' ↦ by
          subst hk'
          exact congrArg (fun x : TauCeti.Quiver.TotalPath (Fin n₁) ↦ x.2.2.addWeight wt₁)
            (splitAfterNPins_idemp isPin₁ (k₁ s) s.1.2.1.2.2 (hk₁ s)).1
        exact hsame (k₁ (hd s)) (congrArg (List.count false) hidw) (hk₁ (hd s))
      mul_step := fun N f s y ↦ by
        let _ : Module (pathAlgebra R (Fin n₁))ᵐᵒᵖ N.M := N.rmodule
        let G := ((shuffleGradedVertexBasis2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).basis.constr R
          (fun t ↦ op (tl t) • f (hd t)))
        let fs : (shuffleB D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).A := Finsupp.single s (1 : R)
        change G (fs *
          (shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom y) = _
        have hG : ∀ t, G (Finsupp.single t (1 : R)) = op (tl t) • f (hd t) := fun t ↦
          (shuffleGradedVertexBasis2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).basis.constr_basis R _ t
        rw [pathAlgebra_eq_sum y, map_sum, Finset.mul_sum, map_sum, Finset.op_sum, Finset.sum_smul]
        refine Finset.sum_congr rfl fun ⟨a, b, u⟩ _ ↦ ?_
        rw [map_smul, mul_smul_comm, map_smul]
        have hrsmul : ∀ (c : R) (x : pathAlgebra R (Fin n₁)) (z : N.M),
            op (c • x) • z = c • (op x • z) := fun c x z ↦ op_rsmul_smul' (A := D₁.algebra) c x z
        rw [hrsmul]
        congr 1
        rw [show (fs *
            (shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom (ofPath ⟨a, b, u⟩)) =
          shuffleMulBil2 D₁ D₂ isPin₁ isPin₂ (Finsupp.single s 1)
            ((shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom (ofPath ⟨a, b, u⟩)) from rfl]
        rw [shuffleInclL2_ofPath, ← embedShuffle2_single s,
          shuffleMulBil2_embed D₁ D₂ isPin₁ isPin₂
            (HasPinCount.ofPath _ s.2.1) (HasPinCount.ofPath _ s.2.2)
            (by simpa [List.count_replicate] using HasPinCount.ofPath (R := R) (isPin := isPin₁) ⟨a, b, u⟩ rfl)
            (by simpa [List.count_replicate] using HasPinCount.one (R := R) isPin₂)
            (ofPath_mem_gradeBy D₂.degree s.1.2.2) (ofPath_mem_gradeBy D₁.degree ⟨a, b, u⟩),
          mul_one]
        rcases s with ⟨⟨w, ⟨i₁, j₁, p⟩, q⟩, hp, hq⟩
        dsimp only
        by_cases hbi : b = i₁
        · subst hbi
          set s : ShuffleIdx2 isPin₁ isPin₂ := ⟨(w, ⟨b, j₁, p⟩, q), hp, hq⟩
          set s' : ShuffleIdx2 isPin₁ isPin₂ := ⟨(w ++ List.replicate (pinCount isPin₁ u) false,
            ⟨a, j₁, u.comp p⟩, q),
            by rw [pinCount_comp, List.count_append, List.count_replicate, hp]; simp,
            by rw [List.count_append, List.count_replicate, hq]; simp⟩
          rw [ofPath_mul_ofPath_of_comp,
            embedShuffle2_ofPath (w ++ List.replicate (pinCount isPin₁ u) false)
              ⟨a, j₁, u.comp p⟩ q s'.2,
            map_zsmul, hG s']
          have hw_cnt : s'.1.1.count true = w.count true := by
            simp [s', List.count_append, List.count_replicate]
          have hwh_eq : wH s' = wH s := by
            dsimp only [wH]; rw [hw_cnt]
            dsimp only [s', s]
            rw [splitAfterNTrue_append_right (w.count true) w _ le_rfl]
          have hsplit : ∀ (k' : ℕ) (hk' : k' = k₁ s) (h' : k' ≤ pinCount isPin₁ (u.comp p)),
              (⟨(splitAfterNPins isPin₁ k' (u.comp p) h').mid, j₁,
                  (splitAfterNPins isPin₁ k' (u.comp p) h').head⟩ : TauCeti.Quiver.TotalPath (Fin n₁)) =
                ⟨(rP s).mid, j₁, (rP s).head⟩ ∧
              (⟨a, (splitAfterNPins isPin₁ k' (u.comp p) h').mid,
                  (splitAfterNPins isPin₁ k' (u.comp p) h').tail⟩ : TauCeti.Quiver.TotalPath (Fin n₁)) =
                ⟨a, (rP s).mid, u.comp (rP s).tail⟩ := by
            rintro _ rfl h'; exact splitAfterNPins_comp_right isPin₁ (k₁ s) u p (hk₁ s) h'
          obtain ⟨hH, hT⟩ := hsplit (k₁ s') (congrArg (List.count false) hwh_eq) (hk₁ s')
          have hhd : hd s' = hd s := Subtype.ext (Prod.ext hwh_eq (Prod.ext hH rfl))
          have htl : tl s' = ((q.2.2.addWeight D₂.degree * u.addWeight D₁.degree).negOnePow : ℤ) •
              (tl s * ofPath ⟨a, b, u⟩) := by
            dsimp only [tl]
            have htdeg : (rP s').tail.addWeight D₁.degree =
                u.addWeight D₁.degree + (rP s).tail.addWeight D₁.degree := by
              have := congrArg (fun x : TauCeti.Quiver.TotalPath (Fin n₁) ↦ x.2.2.addWeight D₁.degree) hT
              simpa [Quiver.Path.addWeight_comp, add_comm] using this
            rw [hT, htdeg, smul_mul_assoc, ofPath_mul_ofPath_of_comp, smul_smul, ← sgn_add']
            congr 1; exact congrArg (fun z : ℤ ↦ (z.negOnePow : ℤ)) (by ring)
          rw [hhd, htl, op_smul, op_mul, smul_assoc, sgn_smul_smul', mul_smul]
        · rw [ofPath_mul_ofPath_of_not_composable (k := R)
              (x := (⟨i₁, j₁, p⟩ : TauCeti.Quiver.TotalPath (Fin n₁))) (y := ⟨a, b, u⟩) hbi,
            map_zero, LinearMap.zero_apply, smul_zero, map_zero]
          dsimp only [tl]
          rw [← mul_smul, ← op_mul, smul_mul_assoc,
            ofPath_mul_ofPath_of_not_composable (k := R)
              (x := (⟨i₁, _, _⟩ : TauCeti.Quiver.TotalPath (Fin n₁))) (y := ⟨a, b, u⟩) hbi,
            smul_zero, op_zero, zero_smul]
      d_head_lt := fun s ↦ by
        change shuffleD2 D₁ D₂ isPin₁ isPin₂ (Finsupp.single (hd s) 1) ∈ _
        rw [shuffleD2_single D₁ D₂ isPin₁ isPin₂, shuffleDIdx2]
        refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_)
          (Submodule.smul_of_tower_mem _ _ (Submodule.add_mem _ ?_ ?_))
        · exact embedShuffle2_mem_span_ltSpan isPin₁ isPin₂
            (dKeep_ofPath_mem_ltSpan isPin₁ hw₁ (rP s).head)
            (ofPath_mem_ltSpan wt₂ s.1.2.2.2.2 (Nat.lt_succ_self _)) _ fun t ht ↦
              Submodule.subset_span ⟨t, by
                have := (rP t).addWeight_head_le wt₁; omega, rfl⟩
        · exact Submodule.sum_mem _ fun k _ ↦
            embedShuffle2_mem_span_ltSpan isPin₁ isPin₂
              (dDrop_ofPath_mem_ltSpan isPin₁ hw₁ (rP s).head k)
              (ofPath_mem_ltSpan wt₂ s.1.2.2.2.2 (Nat.lt_succ_self _)) _ fun t ht ↦
                Submodule.subset_span ⟨t, by
                  have := (rP t).addWeight_head_le wt₁; omega, rfl⟩
        · exact embedShuffle2_mem_span_ltSpan isPin₁ isPin₂
            (ofPath_mem_ltSpan wt₁ (rP s).head (Nat.lt_succ_self _))
            (dKeep_ofPath_mem_ltSpan isPin₂ hw₂ s.1.2.2.2.2) _ fun t ht ↦
              Submodule.subset_span ⟨t, by
                have := (rP t).addWeight_head_le wt₁; omega, rfl⟩
        · exact Submodule.sum_mem _ fun k _ ↦
            embedShuffle2_mem_span_ltSpan isPin₁ isPin₂
              (ofPath_mem_ltSpan wt₁ (rP s).head (Nat.lt_succ_self _))
              (dDrop_ofPath_mem_ltSpan isPin₂ hw₂ s.1.2.2.2.2 k) _ fun t ht ↦
                Submodule.subset_span ⟨t, by
                  have := (rP t).addWeight_head_le wt₁; omega, rfl⟩
      mul_wt_le := fun K s y hs ↦ by
        rw [pathAlgebra_eq_sum y, map_sum, Finset.mul_sum]
        refine Submodule.sum_mem _ fun ⟨a, b, u⟩ _ ↦ ?_
        rw [map_smul, mul_smul_comm]
        refine Submodule.smul_mem _ _ ?_
        change shuffleMulBil2 D₁ D₂ isPin₁ isPin₂ (Finsupp.single s 1)
          ((shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom (ofPath ⟨a, b, u⟩)) ∈ _
        rw [shuffleInclL2_ofPath, ← embedShuffle2_single s,
          shuffleMulBil2_embed D₁ D₂ isPin₁ isPin₂
            (HasPinCount.ofPath _ s.2.1) (HasPinCount.ofPath _ s.2.2)
            (by simpa [List.count_replicate] using HasPinCount.ofPath (R := R) (isPin := isPin₁) ⟨a, b, u⟩ rfl)
            (by simpa [List.count_replicate] using HasPinCount.one (R := R) isPin₂)
            (ofPath_mem_gradeBy D₂.degree s.1.2.2) (ofPath_mem_gradeBy D₁.degree ⟨a, b, u⟩),
          mul_one]
        refine zsmul_mem ?_ _
        rcases s with ⟨⟨w, ⟨i₁, j₁, p⟩, q⟩, hp, hq⟩
        dsimp only at hs ⊢
        by_cases hbi : b = i₁
        · subst hbi
          rw [ofPath_mul_ofPath_of_comp,
            embedShuffle2_ofPath (w ++ List.replicate (pinCount isPin₁ u) false)
              ⟨a, j₁, u.comp p⟩ q
              ⟨by rw [pinCount_comp, List.count_append, List.count_replicate, hp]; simp,
               by rw [List.count_append, List.count_replicate, hq]; simp⟩]
          refine Submodule.subset_span ⟨_, ?_, rfl⟩
          set s : ShuffleIdx2 isPin₁ isPin₂ := ⟨(w, ⟨b, j₁, p⟩, q), hp, hq⟩
          set s' : ShuffleIdx2 isPin₁ isPin₂ := ⟨(w ++ List.replicate (pinCount isPin₁ u) false,
            ⟨a, j₁, u.comp p⟩, q),
            by rw [pinCount_comp, List.count_append, List.count_replicate, hp]; simp,
            by rw [List.count_append, List.count_replicate, hq]; simp⟩
          have hw_cnt : s'.1.1.count true = w.count true := by
            simp [s', List.count_append, List.count_replicate]
          have hwh_eq : wH s' = wH s := by
            dsimp only [wH]; rw [hw_cnt]
            dsimp only [s', s]
            rw [splitAfterNTrue_append_right (w.count true) w _ le_rfl]
          have hsplit : ∀ (k' : ℕ) (hk' : k' = k₁ s) (h' : k' ≤ pinCount isPin₁ (u.comp p)),
              (⟨(splitAfterNPins isPin₁ k' (u.comp p) h').mid, j₁,
                  (splitAfterNPins isPin₁ k' (u.comp p) h').head⟩ : TauCeti.Quiver.TotalPath (Fin n₁)) =
                ⟨(rP s).mid, j₁, (rP s).head⟩ :=
            fun _ hk' h' ↦ by subst hk'; exact (splitAfterNPins_comp_right isPin₁ (k₁ s) u p (hk₁ s) h').1
          have hH := congrArg (fun x : TauCeti.Quiver.TotalPath (Fin n₁) ↦ x.2.2.addWeight wt₁)
            (hsplit (k₁ s') (congrArg (List.count false) hwh_eq) (hk₁ s'))
          change (rP s').head.addWeight wt₁ = (rP s).head.addWeight wt₁ at hH
          change (rP s).head.addWeight wt₁ + q.2.2.addWeight wt₂ < K at hs
          change (rP s').head.addWeight wt₁ + q.2.2.addWeight wt₂ < K
          omega
        · rw [ofPath_mul_ofPath_of_not_composable (k := R)
              (x := (⟨i₁, j₁, p⟩ : TauCeti.Quiver.TotalPath (Fin n₁))) (y := ⟨a, b, u⟩) hbi,
            map_zero, LinearMap.zero_apply]
          exact Submodule.zero_mem _ }
  exact W.leftOrthogonal

/-! ### Part 4b: Left-orthogonality of `shuffleDrinRHom` -/

/-- Factorization of a path in `drinQuiver T` into its maximal initial `Q₂`-only part `pre` and
remaining part `post` (either `nil` or starting with a `DrinArrow T`). -/
structure DrinPathSplit {R : Type} [CommRing R] {n₂ : ℕ} [Q₂ : Quiver.{0} (Fin n₂)]
    {D₂ : QuiverDGData R (n := n₂)} {ι : Type} (T : ι → DrinfeldTest D₂)
    {a b : Fin n₂} (q : @Quiver.Path (Fin n₂) (drinQuiver T) a b) where
  mid : Fin n₂
  pre : Quiver.Path a mid
  post : @Quiver.Path (Fin n₂) (drinQuiver T) mid b
  heq : @Quiver.Path.comp (Fin n₂) (drinQuiver T) _ _ _
    (@liftOld (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T) _ _ pre) post = q

/-- Split a path in `drinQuiver T` at its first Drinfeld arrow (if any). -/
def splitDrinPath {ι : Type} (T : ι → DrinfeldTest D₂)
    {a b : Fin n₂} (q : @Quiver.Path (Fin n₂) (drinQuiver T) a b) : DrinPathSplit T q :=
  match h : @splitPath (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T) a b q with
  | .inl q0 =>
    ⟨b, q0, @Quiver.Path.nil (Fin n₂) (drinQuiver T) b, by
      have ha := @assemble_splitPath (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T) a b q
      rw [h] at ha; exact (@Quiver.Path.comp_nil (Fin n₂) (drinQuiver T) _ _ _).trans ha⟩
  | .inr (@FirstNew.mk _ _ _ (drinQuiver T) _ _ c d pre g post) =>
    ⟨c, pre, @Quiver.Path.comp (Fin n₂) (drinQuiver T) _ _ _
      (@Quiver.Hom.toPath (Fin n₂) (drinQuiver T) _ _
        (@newArrow (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T) c d g)) post,
      by
        have ha := @assemble_splitPath (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T) a b q
        rw [h] at ha; exact ha⟩

lemma DrinPathSplit.pinCount_post_le {ι : Type} (T : ι → DrinfeldTest D₂)
    {a b : Fin n₂} {q : @Quiver.Path (Fin n₂) (drinQuiver T) a b} (r : DrinPathSplit T q) :
    @pinCount n₂ (drinQuiver T) (drinIsPin D₂ isPin₂ T) _ _ r.post ≤
      @pinCount n₂ (drinQuiver T) (drinIsPin D₂ isPin₂ T) _ _ q := by
  have h := congrArg (@pinCount n₂ (drinQuiver T) (drinIsPin D₂ isPin₂ T) a b) r.heq
  rw [@pinCount_comp n₂ (drinQuiver T)] at h; omega

lemma DrinPathSplit.pinCount_pre {ι : Type} (T : ι → DrinfeldTest D₂)
    {a b : Fin n₂} {q : @Quiver.Path (Fin n₂) (drinQuiver T) a b} (r : DrinPathSplit T q) :
    pinCount isPin₂ r.pre =
      @pinCount n₂ (drinQuiver T) (drinIsPin D₂ isPin₂ T) _ _ q -
        @pinCount n₂ (drinQuiver T) (drinIsPin D₂ isPin₂ T) _ _ r.post := by
  have h := congrArg (@pinCount n₂ (drinQuiver T) (drinIsPin D₂ isPin₂ T) a b) r.heq
  rw [@pinCount_comp n₂ (drinQuiver T), pinCount_drinIsPin_liftOld] at h; omega

lemma DrinPathSplit.addWeight_post_le {ι : Type} (T : ι → DrinfeldTest D₂)
    (wt : ∀ {i j : Fin n₂}, @Quiver.Hom (Fin n₂) (drinQuiver T) i j → ℕ)
    {a b : Fin n₂} {q : @Quiver.Path (Fin n₂) (drinQuiver T) a b} (r : DrinPathSplit T q) :
    @Quiver.Path.addWeight (Fin n₂) (drinQuiver T) ℕ _ wt _ _ r.post ≤
      @Quiver.Path.addWeight (Fin n₂) (drinQuiver T) ℕ _ wt _ _ q := by
  have h := congrArg (@Quiver.Path.addWeight (Fin n₂) (drinQuiver T) ℕ _ wt a b) r.heq
  rw [@Quiver.Path.addWeight_comp (Fin n₂) (drinQuiver T)] at h; omega

lemma splitDrinPath_of_inl {ι : Type} (T : ι → DrinfeldTest D₂)
    {a b : Fin n₂} {q : @Quiver.Path (Fin n₂) (drinQuiver T) a b} {q0 : Quiver.Path a b}
    (h : @splitPath (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T) a b q = .inl q0) :
    (⟨(splitDrinPath D₂ T q).mid, b, (splitDrinPath D₂ T q).post⟩ :
      @TauCeti.Quiver.TotalPath (Fin n₂) (drinQuiver T)) = ⟨b, b, @Quiver.Path.nil (Fin n₂) (drinQuiver T) b⟩ ∧
    (⟨a, (splitDrinPath D₂ T q).mid, (splitDrinPath D₂ T q).pre⟩ :
      TauCeti.Quiver.TotalPath (Fin n₂)) = ⟨a, b, q0⟩ := by
  dsimp only [splitDrinPath]
  split <;> simp_all

lemma splitDrinPath_of_inr {ι : Type} (T : ι → DrinfeldTest D₂)
    {a b : Fin n₂} {q : @Quiver.Path (Fin n₂) (drinQuiver T) a b}
    {c d : Fin n₂} {pre : Quiver.Path a c} {g : DrinArrow T c d}
    {post : @Quiver.Path (Fin n₂) (drinQuiver T) d b}
    (h : @splitPath (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T) a b q =
      .inr (@FirstNew.mk _ _ _ (drinQuiver T) _ _ c d pre g post)) :
    (⟨(splitDrinPath D₂ T q).mid, b, (splitDrinPath D₂ T q).post⟩ :
      @TauCeti.Quiver.TotalPath (Fin n₂) (drinQuiver T)) =
      ⟨c, b, @Quiver.Path.comp (Fin n₂) (drinQuiver T) _ _ _
        (@Quiver.Hom.toPath (Fin n₂) (drinQuiver T) _ _
          (@newArrow (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T) c d g)) post⟩ ∧
    (⟨a, (splitDrinPath D₂ T q).mid, (splitDrinPath D₂ T q).pre⟩ :
      TauCeti.Quiver.TotalPath (Fin n₂)) = ⟨a, c, pre⟩ := by
  dsimp only [splitDrinPath]
  split
  · rename_i h'; rw [h] at h'; cases h'
  · rename_i c' d' pre' g' post' h'
    rw [h] at h'
    cases h'
    exact ⟨rfl, rfl⟩

lemma splitDrinPath_comp_old {ι : Type} (T : ι → DrinfeldTest D₂)
    {a' a b : Fin n₂} (q' : Quiver.Path a' a) (q : @Quiver.Path (Fin n₂) (drinQuiver T) a b) :
    let r := splitDrinPath D₂ T q
    let r' := splitDrinPath D₂ T (@Quiver.Path.comp (Fin n₂) (drinQuiver T) _ _ _
      (@liftOld (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T) _ _ q') q)
    (⟨r'.mid, b, r'.post⟩ : @TauCeti.Quiver.TotalPath (Fin n₂) (drinQuiver T)) = ⟨r.mid, b, r.post⟩ ∧
    (⟨a', r'.mid, r'.pre⟩ : TauCeti.Quiver.TotalPath (Fin n₂)) = ⟨a', r.mid, q'.comp r.pre⟩ := by
  have hcomp : ∀ {x y : Fin n₂} (p₁ : Quiver.Path a x) (p₂ : Quiver.Path a y),
      (⟨a, x, p₁⟩ : TauCeti.Quiver.TotalPath (Fin n₂)) = ⟨a, y, p₂⟩ →
      (⟨a', x, q'.comp p₁⟩ : TauCeti.Quiver.TotalPath (Fin n₂)) = ⟨a', y, q'.comp p₂⟩ := by
    intro x y p₁ p₂ h; cases h; rfl
  rcases hs : @splitPath (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T) a b q with q0 | fb
  · have hc : @splitPath (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T) a' b
        (@Quiver.Path.comp (Fin n₂) (drinQuiver T) _ _ _
          (@liftOld (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T) _ _ q') q) =
        .inl (q'.comp q0) :=
      @splitPath_comp_inl (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T) _ _ _ _ _ _ _
        (@splitPath_liftOld (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T) _ _ q') hs
    obtain ⟨h1, h2⟩ := splitDrinPath_of_inl D₂ T hs
    obtain ⟨h1', h2'⟩ := splitDrinPath_of_inl D₂ T hc
    exact ⟨h1'.trans h1.symm, h2'.trans (hcomp _ _ h2).symm⟩
  · rcases fb with ⟨c, d, pre, g, post⟩
    have hc := @splitPath_liftOld_comp_inr (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T)
      _ _ _ q' q (@FirstNew.mk _ _ _ (drinQuiver T) _ _ c d pre g post) hs
    obtain ⟨h1, h2⟩ := splitDrinPath_of_inr D₂ T hs
    obtain ⟨h1', h2'⟩ := splitDrinPath_of_inr D₂ T hc
    exact ⟨h1'.trans h1.symm, h2'.trans (hcomp _ _ h2).symm⟩

lemma splitDrinPath_idemp {ι : Type} (T : ι → DrinfeldTest D₂)
    {a b : Fin n₂} (q : @Quiver.Path (Fin n₂) (drinQuiver T) a b) :
    let r := splitDrinPath D₂ T q
    let r' := splitDrinPath D₂ T r.post
    (⟨r'.mid, b, r'.post⟩ : @TauCeti.Quiver.TotalPath (Fin n₂) (drinQuiver T)) = ⟨r.mid, b, r.post⟩ ∧
    (⟨r.mid, r'.mid, r'.pre⟩ : TauCeti.Quiver.TotalPath (Fin n₂)) = ⟨r.mid, r.mid, .nil⟩ := by
  have hfn : ∀ {x y : Fin n₂} (p : @Quiver.Path (Fin n₂) (drinQuiver T) x b)
      (p0 : @Quiver.Path (Fin n₂) (drinQuiver T) y b),
      (⟨x, b, p⟩ : @TauCeti.Quiver.TotalPath (Fin n₂) (drinQuiver T)) = ⟨y, b, p0⟩ →
      ((⟨(splitDrinPath D₂ T p0).mid, b, (splitDrinPath D₂ T p0).post⟩ :
          @TauCeti.Quiver.TotalPath (Fin n₂) (drinQuiver T)) = ⟨y, b, p0⟩ ∧
        (⟨y, (splitDrinPath D₂ T p0).mid, (splitDrinPath D₂ T p0).pre⟩ :
          TauCeti.Quiver.TotalPath (Fin n₂)) = ⟨y, y, .nil⟩) →
      (⟨(splitDrinPath D₂ T p).mid, b, (splitDrinPath D₂ T p).post⟩ :
          @TauCeti.Quiver.TotalPath (Fin n₂) (drinQuiver T)) = ⟨x, b, p⟩ ∧
        (⟨x, (splitDrinPath D₂ T p).mid, (splitDrinPath D₂ T p).pre⟩ :
          TauCeti.Quiver.TotalPath (Fin n₂)) = ⟨x, x, .nil⟩ := by
    rintro x y p p0 h hp; cases h; exact hp
  rcases hs : @splitPath (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T) a b q with q0 | fb
  · exact hfn _ _ (splitDrinPath_of_inl D₂ T hs).1
      (splitDrinPath_of_inl D₂ T (@splitPath_liftOld (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T)
        (drinCls T) b b (@Quiver.Path.nil (Fin n₂) Q₂ b)))
  · rcases fb with ⟨c, d, pre, g, post⟩
    refine hfn _ _ (splitDrinPath_of_inr D₂ T hs).1 (splitDrinPath_of_inr D₂ T ?_)
    have h := @splitPath_assemble_inr (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T)
      c c d b Quiver.Path.nil g post
    simpa [@liftOld_nil (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T),
      @Quiver.Path.nil_comp (Fin n₂) (drinQuiver T)] using h

/-- **Left-orthogonality of `shuffleDrinRHom`**: when `D₁` and `D₂` are weighted,
`shuffleDGA2 D₁ (drinData T)` restricted to `shuffleDGA2 D₁ D₂` is homotopically projective. -/
theorem shuffleDrinRHom_leftOrthogonal
    {wt₁ : ∀ {a b : Fin n₁}, Q₁.Hom a b → ℕ} {wt₂ : ∀ {a b : Fin n₂}, Q₂.Hom a b → ℕ}
    (hw₁ : IsWeighted R wt₁ D₁) (hw₂ : IsWeighted R wt₂ D₂)
    {ι : Type} (T : ι → DrinfeldTest D₂)
    (hTpf : ∀ k a b, IsPinFree isPin₂ ((T k).δ a b)) :
    (acyclic' (shuffleB D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂)).leftOrthogonal
      ((toHomotopyCategory (shuffleB D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂)).obj
        (restrictScalars (shuffleDrinRHom D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf)
          (regularModule (shuffleS D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf)))) := by
  classical
  choose M hM using exists_drin_weight_bound T wt₂
  have hw₂' : @IsWeighted R _ n₂ (drinQuiver T) (drinWt T wt₂ M) (drinData T) :=
    fun e ↦ isWeighted_drinData T wt₂ M hw₂ hM e
  let isPin2p : ∀ {i j : Fin n₂}, @Quiver.Hom (Fin n₂) (drinQuiver T) i j → Bool :=
    fun {_ _} e ↦ drinIsPin D₂ isPin₂ T e
  let hpf2p : ∀ {i j : Fin n₂} (e : @Quiver.Hom (Fin n₂) (drinQuiver T) i j),
      @IsPinFree n₂ (drinQuiver T) R _ isPin2p (@QuiverDGData.boundary R _ n₂ (drinQuiver T) (drinData T) i j e) :=
    fun {_ _} e ↦ drinIsPinFree D₂ isPin₂ hpf₂ T hTpf e
  let Idxp := @ShuffleIdx2 n₁ n₂ Q₁ (drinQuiver T) isPin₁ isPin2p
  let B := shuffleB D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂
  let S := shuffleS D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf
  let φ := shuffleDrinRHom D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf
  let eS (s : Idxp) : S.A := Finsupp.single s (1 : R)
  let eB (t : ShuffleIdx2 isPin₁ isPin₂) : B.A := Finsupp.single t (1 : R)
  let degDrin : ∀ {a b : Fin n₂}, @Quiver.Path (Fin n₂) (drinQuiver T) a b → ℤ :=
    fun {_ _} q ↦ @Quiver.Path.addWeight (Fin n₂) (drinQuiver T) ℤ _
      (@QuiverDGData.degree R _ n₂ (drinQuiver T) (drinData T)) _ _ q
  let rQ (s : Idxp) := splitDrinPath D₂ T s.1.2.2.2.2
  let k₂ (s : Idxp) : ℕ := @pinCount n₂ (drinQuiver T) isPin2p _ _ (rQ s).post
  have hk₂ (s : Idxp) : k₂ s ≤ s.1.1.count true := by
    rw [← s.2.2]; exact (rQ s).pinCount_post_le D₂ isPin₂ T
  let wH (s : Idxp) : List Bool := (splitAfterNTrue (k₂ s) s.1.1).1
  let wT (s : Idxp) : List Bool := (splitAfterNTrue (k₂ s) s.1.1).2
  let k₁ (s : Idxp) : ℕ := (wH s).count false
  have hk₁ (s : Idxp) : k₁ s ≤ pinCount isPin₁ s.1.2.1.2.2 := by
    rw [s.2.1]; exact splitAfterNTrue_count_false_le _ _
  let rP (s : Idxp) := splitAfterNPins isPin₁ (k₁ s) s.1.2.1.2.2 (hk₁ s)
  let hd (s : Idxp) : Idxp :=
    ⟨(wH s, ⟨(rP s).mid, s.1.2.1.2.1, (rP s).head⟩,
      (⟨(rQ s).mid, s.1.2.2.2.1, (rQ s).post⟩ : @TauCeti.Quiver.TotalPath (Fin n₂) (drinQuiver T))),
      (rP s).hpin, (splitAfterNTrue_count_true _ _ (hk₂ s)).symm⟩
  let tlIdx (s : Idxp) : ShuffleIdx2 isPin₁ isPin₂ :=
    ⟨(wT s, ⟨s.1.2.1.1, (rP s).mid, (rP s).tail⟩, ⟨s.1.2.2.1, (rQ s).mid, (rQ s).pre⟩),
      by rw [splitAfterNTrue_snd_count_false, (rP s).pinCount_tail, s.2.1],
      by rw [splitAfterNTrue_snd_count_true _ _ (hk₂ s), (rQ s).pinCount_pre D₂ isPin₂ T, s.2.2]⟩
  let tl (s : Idxp) : B.A :=
    ((degDrin (rQ s).post * (rP s).tail.addWeight D₁.degree).negOnePow : ℤ) •
      (Finsupp.single (tlIdx s) (1 : R) : ShuffleIdx2 isPin₁ isPin₂ →₀ R)
  have hhd_eq (s : Idxp) : hd (hd s) = hd s ∧
      tl (hd s) = (Finsupp.single (shuffleNil2 isPin₁ isPin₂ (rP s).mid (rQ s).mid) (1 : R) :
        ShuffleIdx2 isPin₁ isPin₂ →₀ R) ∧
      (rP (hd s)).head.addWeight wt₁ +
        @Quiver.Path.addWeight (Fin n₂) (drinQuiver T) ℕ _ (drinWt T wt₂ M) _ _ (rQ (hd s)).post =
      (rP s).head.addWeight wt₁ +
        @Quiver.Path.addWeight (Fin n₂) (drinQuiver T) ℕ _ (drinWt T wt₂ M) _ _ (rQ s).post := by
    have ⟨hQpost, hQpre⟩ := splitDrinPath_idemp D₂ T s.1.2.2.2.2
    have hk₂_eq : k₂ (hd s) = k₂ s :=
      congrArg (fun x : @TauCeti.Quiver.TotalPath (Fin n₂) (drinQuiver T) ↦ @pinCount n₂ (drinQuiver T) isPin2p _ _ x.2.2) hQpost
    have hw_eq : splitAfterNTrue (k₂ (hd s)) (wH s) = (wH s, []) := by
      rw [hk₂_eq]; exact splitAfterNTrue_idemp (k₂ s) s.1.1 (hk₂ s)
    have hwH_eq : wH (hd s) = wH s := by dsimp only [wH, hd]; rw [hw_eq]
    have hwT_eq : wT (hd s) = [] := by dsimp only [wT, hd]; rw [hw_eq]
    have hk₁_eq : k₁ (hd s) = k₁ s := congrArg (List.count false) hwH_eq
    have hPsame : ∀ (k' : ℕ) (hk' : k' = k₁ s) (h' : k' ≤ pinCount isPin₁ (rP s).head),
        (⟨(splitAfterNPins isPin₁ k' (rP s).head h').mid, s.1.2.1.2.1,
          (splitAfterNPins isPin₁ k' (rP s).head h').head⟩ : TauCeti.Quiver.TotalPath (Fin n₁)) =
          ⟨(rP s).mid, s.1.2.1.2.1, (rP s).head⟩ ∧
        (⟨(rP s).mid, (splitAfterNPins isPin₁ k' (rP s).head h').mid,
          (splitAfterNPins isPin₁ k' (rP s).head h').tail⟩ : TauCeti.Quiver.TotalPath (Fin n₁)) =
          ⟨(rP s).mid, (rP s).mid, .nil⟩ := by
      rintro _ rfl h'; exact splitAfterNPins_idemp isPin₁ (k₁ s) s.1.2.1.2.2 (hk₁ s)
    obtain ⟨hPhead, hPtail⟩ := hPsame (k₁ (hd s)) hk₁_eq (hk₁ (hd s))
    refine ⟨Subtype.ext (Prod.ext hwH_eq (Prod.ext hPhead hQpost)), ?_, ?_⟩
    · have htdeg : (rP (hd s)).tail.addWeight D₁.degree = 0 := by
        have := congrArg (fun x : TauCeti.Quiver.TotalPath (Fin n₁) ↦ x.2.2.addWeight D₁.degree) hPtail
        simpa using this
      have hidx : tlIdx (hd s) = shuffleNil2 isPin₁ isPin₂ (rP s).mid (rQ s).mid :=
        Subtype.ext (Prod.ext hwT_eq (Prod.ext hPtail hQpre))
      change ((degDrin (rQ (hd s)).post * (rP (hd s)).tail.addWeight D₁.degree).negOnePow : ℤ) • _ = _
      rw [htdeg, mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul, hidx]
    · congr 1
      · exact congrArg (fun x : TauCeti.Quiver.TotalPath (Fin n₁) ↦ x.2.2.addWeight wt₁) hPhead
      · exact congrArg (fun x : @TauCeti.Quiver.TotalPath (Fin n₂) (drinQuiver T) ↦
          @Quiver.Path.addWeight (Fin n₂) (drinQuiver T) ℕ _ (drinWt T wt₂ M) _ _ x.2.2) hQpost
  have hmul_comp : ∀ (s : Idxp) (t : ShuffleIdx2 isPin₁ isPin₂)
      (hp : t.1.2.1.2.1 = s.1.2.1.1) (hq : t.1.2.2.2.1 = s.1.2.2.1),
      ∃ s' : Idxp,
        eS s * φ.toAlgebraHom (eB t) =
          ((degDrin s.1.2.2.2.2 * t.1.2.1.2.2.addWeight D₁.degree).negOnePow : ℤ) • eS s' ∧
        hd s' = hd s ∧
        tl s' = ((degDrin s.1.2.2.2.2 * t.1.2.1.2.2.addWeight D₁.degree).negOnePow : ℤ) •
          (tl s * eB t) := by
    rintro ⟨⟨w, ⟨i₁, j₁, p⟩, ⟨i₂, j₂, q⟩⟩, hpc, hqc⟩ ⟨⟨wt, ⟨a₁, b₁, u₁⟩, ⟨a₂, b₂, u₂⟩⟩, hupc, huqc⟩ hp hq
    dsimp only at hp hq; subst hp; subst hq
    set s : Idxp := ⟨(w, ⟨b₁, j₁, p⟩, ⟨b₂, j₂, q⟩), hpc, hqc⟩
    set t : ShuffleIdx2 isPin₁ isPin₂ := ⟨(wt, ⟨a₁, b₁, u₁⟩, ⟨a₂, b₂, u₂⟩), hupc, huqc⟩
    let lu₂ := @liftOld (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T) a₂ b₂ u₂
    set s' : Idxp := ⟨(w ++ wt, ⟨a₁, j₁, u₁.comp p⟩,
        (⟨a₂, j₂, @Quiver.Path.comp (Fin n₂) (drinQuiver T) _ _ _ lu₂ q⟩ : @TauCeti.Quiver.TotalPath (Fin n₂) (drinQuiver T))),
      by rw [pinCount_comp, List.count_append, hpc, hupc],
      by rw [@pinCount_comp n₂ (drinQuiver T), List.count_append, hqc, pinCount_drinIsPin_liftOld, huqc]⟩
    refine ⟨s', ?_, ?_, ?_⟩
    · change @shuffleMulBil2 R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ isPin2p
        (Finsupp.single s 1) (φ.toAlgebraHom (Finsupp.single t 1)) = _
      rw [shuffleDrinRHom_single, ← @embedShuffle2_single R _ n₁ n₂ Q₁ (drinQuiver T) isPin₁ isPin2p s,
        ← @embedShuffle2_single R _ n₁ n₂ Q₁ (drinQuiver T) isPin₁ isPin2p (liftShuffleIdx D₂ isPin₁ isPin₂ T t)]
      dsimp only [liftShuffleIdx, s, t]
      rw [@shuffleMulBil2_embed R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ isPin2p _ _ _ _ _ _
          (degDrin q) (u₁.addWeight D₁.degree)
          (HasPinCount.ofPath _ hpc) (@HasPinCount.ofPath n₂ (drinQuiver T) R _ _ _ _ hqc)
          (HasPinCount.ofPath _ hupc)
          (@HasPinCount.ofPath n₂ (drinQuiver T) R _ _ _ _ ((pinCount_drinIsPin_liftOld D₂ isPin₂ T u₂).trans huqc))
          (@ofPath_mem_gradeBy R _ (Fin n₂) (drinQuiver T) ℤ _ (drinDegree T) ⟨b₂, j₂, q⟩)
          (ofPath_mem_gradeBy (k := R) D₁.degree ⟨a₁, b₁, u₁⟩),
        ofPath_mul_ofPath_of_comp, @ofPath_mul_ofPath_of_comp R (Fin n₂) _ (drinQuiver T)]
      congr 1
      exact @embedShuffle2_ofPath R _ n₁ n₂ Q₁ (drinQuiver T) isPin₁ isPin2p (w ++ wt)
        ⟨a₁, j₁, u₁.comp p⟩ ⟨a₂, j₂, @Quiver.Path.comp (Fin n₂) (drinQuiver T) _ _ _ lu₂ q⟩ s'.2
    · obtain ⟨hQpost, _⟩ := splitDrinPath_comp_old D₂ T u₂ q
      have hk₂_eq : k₂ s' = k₂ s :=
        congrArg (fun x : @TauCeti.Quiver.TotalPath (Fin n₂) (drinQuiver T) ↦ @pinCount n₂ (drinQuiver T) isPin2p _ _ x.2.2) hQpost
      have hw_eq : splitAfterNTrue (k₂ s') (w ++ wt) = (wH s, wT s ++ wt) := by
        rw [hk₂_eq]; exact splitAfterNTrue_append_right (k₂ s) w wt (hk₂ s)
      have hwH_eq : wH s' = wH s := by dsimp only [wH, s']; rw [hw_eq]
      have hP : ∀ (k' : ℕ) (hk' : k' = k₁ s) (h' : k' ≤ pinCount isPin₁ (u₁.comp p)),
          (⟨(splitAfterNPins isPin₁ k' (u₁.comp p) h').mid, j₁,
            (splitAfterNPins isPin₁ k' (u₁.comp p) h').head⟩ : TauCeti.Quiver.TotalPath (Fin n₁)) =
            ⟨(rP s).mid, j₁, (rP s).head⟩ := by
        rintro _ rfl h'; exact (splitAfterNPins_comp_right isPin₁ (k₁ s) u₁ p (hk₁ s) h').1
      exact Subtype.ext (Prod.ext hwH_eq (Prod.ext (hP _ (congrArg (List.count false) hwH_eq) (hk₁ s')) hQpost))
    · obtain ⟨hQpost, hQpre⟩ := splitDrinPath_comp_old D₂ T u₂ q
      have hk₂_eq : k₂ s' = k₂ s :=
        congrArg (fun x : @TauCeti.Quiver.TotalPath (Fin n₂) (drinQuiver T) ↦ @pinCount n₂ (drinQuiver T) isPin2p _ _ x.2.2) hQpost
      have hw_eq : splitAfterNTrue (k₂ s') (w ++ wt) = (wH s, wT s ++ wt) := by
        rw [hk₂_eq]; exact splitAfterNTrue_append_right (k₂ s) w wt (hk₂ s)
      have hwH_eq : wH s' = wH s := by dsimp only [wH, s']; rw [hw_eq]
      have hwT_eq : wT s' = wT s ++ wt := by dsimp only [wT, s']; rw [hw_eq]
      have hP : ∀ (k' : ℕ) (hk' : k' = k₁ s) (h' : k' ≤ pinCount isPin₁ (u₁.comp p)),
          (⟨a₁, (splitAfterNPins isPin₁ k' (u₁.comp p) h').mid,
            (splitAfterNPins isPin₁ k' (u₁.comp p) h').tail⟩ : TauCeti.Quiver.TotalPath (Fin n₁)) =
            ⟨a₁, (rP s).mid, u₁.comp (rP s).tail⟩ := by
        rintro _ rfl h'; exact (splitAfterNPins_comp_right isPin₁ (k₁ s) u₁ p (hk₁ s) h').2
      have hPtail := hP _ (congrArg (List.count false) hwH_eq) (hk₁ s')
      have hdpost : degDrin (rQ s').post = degDrin (rQ s).post :=
        congrArg (fun x : @TauCeti.Quiver.TotalPath (Fin n₂) (drinQuiver T) ↦ degDrin x.2.2) hQpost
      have hdtail : (rP s').tail.addWeight D₁.degree =
          u₁.addWeight D₁.degree + (rP s).tail.addWeight D₁.degree := by
        have := congrArg (fun x : TauCeti.Quiver.TotalPath (Fin n₁) ↦ x.2.2.addWeight D₁.degree) hPtail
        simpa [Quiver.Path.addWeight_comp, add_comm] using this
      have hdq : degDrin q = (rQ s).pre.addWeight D₂.degree + degDrin (rQ s).post := by
        have := congrArg (degDrin ·) (rQ s).heq
        dsimp only [degDrin] at this ⊢
        rw [@Quiver.Path.addWeight_comp (Fin n₂) (drinQuiver T),
          @addWeight_liftOld R _ n₂ (drinQuiver T) Q₂.Hom (DrinArrow T) (drinCls T) (drinData T) D₂ (fun _ ↦ rfl)] at this
        exact this.symm
      have hprod : eB (tlIdx s) * eB t =
          (((rQ s).pre.addWeight D₂.degree * u₁.addWeight D₁.degree).negOnePow : ℤ) • eB (tlIdx s') := by
        change shuffleMulBil2 D₁ D₂ isPin₁ isPin₂ (Finsupp.single (tlIdx s) 1) (Finsupp.single t 1) = _
        rw [← embedShuffle2_single (tlIdx s), ← embedShuffle2_single t,
          shuffleMulBil2_embed D₁ D₂ isPin₁ isPin₂
            (HasPinCount.ofPath _ (tlIdx s).2.1) (HasPinCount.ofPath _ (tlIdx s).2.2)
            (HasPinCount.ofPath _ t.2.1) (HasPinCount.ofPath _ t.2.2)
            (ofPath_mem_gradeBy (k := R) D₂.degree ⟨b₂, (rQ s).mid, (rQ s).pre⟩)
            (ofPath_mem_gradeBy (k := R) D₁.degree ⟨a₁, b₁, u₁⟩),
          ofPath_mul_ofPath_of_comp, ofPath_mul_ofPath_of_comp]
        congr 1
        have hidx : (⟨(wT s ++ wt, ⟨a₁, (rP s).mid, u₁.comp (rP s).tail⟩,
              ⟨a₂, (rQ s).mid, u₂.comp (rQ s).pre⟩),
            by rw [← hwT_eq, ← hPtail]; exact (tlIdx s').2.1,
            by rw [← hwT_eq, ← hQpre]; exact (tlIdx s').2.2⟩ : ShuffleIdx2 isPin₁ isPin₂) = tlIdx s' :=
          Subtype.ext (Prod.ext hwT_eq.symm (Prod.ext hPtail.symm hQpre.symm))
        rw [embedShuffle2_ofPath _ _ _ (by rw [← hwT_eq, ← hPtail, ← hQpre]; exact (tlIdx s').2), hidx]
      change ((degDrin (rQ s').post * (rP s').tail.addWeight D₁.degree).negOnePow : ℤ) • eB (tlIdx s') =
        ((degDrin q * u₁.addWeight D₁.degree).negOnePow : ℤ) •
          (((degDrin (rQ s).post * (rP s).tail.addWeight D₁.degree).negOnePow : ℤ) • eB (tlIdx s) * eB t)
      rw [smul_mul_assoc, hprod, smul_smul, smul_smul, ← sgn_add', ← sgn_add']
      congr 1
      refine sgn_eq_of_even_sub' ⟨-(u₁.addWeight D₁.degree * (rQ s).pre.addWeight D₂.degree), ?_⟩
      rw [hdpost, hdtail, hdq]; ring
  let W : WeightedHeadDecomp φ Idxp :=
    { basis := (@shuffleGradedVertexBasis2 R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ isPin2p hpf₁ hpf2p).basis
      deg := @shuffleDeg2 R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ isPin2p
      single_mem := fun s ↦ @single_mem_shuffleGrading2 R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ isPin2p s 1
      head := hd
      tail := tl
      wt := fun s ↦ (rP s).head.addWeight wt₁ +
        @Quiver.Path.addWeight (Fin n₂) (drinQuiver T) ℕ _ (drinWt T wt₂ M) _ _ (rQ s).post
      idem := fun s ↦ Finsupp.single (shuffleNil2 isPin₁ isPin₂ s.1.2.1.1 s.1.2.2.1) (1 : R)
      reconstruct := fun s ↦ by
        change eS s = eS (hd s) * φ.toAlgebraHom (tl s)
        have : φ.toAlgebraHom (tl s) =
            ((degDrin (rQ s).post * (rP s).tail.addWeight D₁.degree).negOnePow : ℤ) •
              eS (liftShuffleIdx D₂ isPin₁ isPin₂ T (tlIdx s)) := by
          dsimp only [tl]; rw [map_zsmul]; exact congrArg _ (shuffleDrinRHom_single _ _ _ _ _ _ _ _ _)
        rw [this, mul_smul_comm]
        change _ = _ • @shuffleMulBil2 R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ isPin2p
          (Finsupp.single (hd s) 1) (Finsupp.single (liftShuffleIdx D₂ isPin₁ isPin₂ T (tlIdx s)) 1)
        rw [← @embedShuffle2_single R _ n₁ n₂ Q₁ (drinQuiver T) isPin₁ isPin2p (hd s),
          ← @embedShuffle2_single R _ n₁ n₂ Q₁ (drinQuiver T) isPin₁ isPin2p (liftShuffleIdx D₂ isPin₁ isPin₂ T (tlIdx s))]
        dsimp only [hd, liftShuffleIdx, tlIdx]
        rw [@shuffleMulBil2_embed R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ isPin2p _ _ _ _ _ _
            (degDrin (rQ s).post) ((rP s).tail.addWeight D₁.degree)
            (HasPinCount.ofPath _ (rP s).hpin)
            (@HasPinCount.ofPath n₂ (drinQuiver T) R _ _ _ _ (splitAfterNTrue_count_true _ _ (hk₂ s)).symm)
            (HasPinCount.ofPath _ (by rw [splitAfterNTrue_snd_count_false, (rP s).pinCount_tail, s.2.1]))
            (@HasPinCount.ofPath n₂ (drinQuiver T) R _ _ _ _ ((pinCount_drinIsPin_liftOld D₂ isPin₂ T _).trans
              (by rw [splitAfterNTrue_snd_count_true _ _ (hk₂ s), (rQ s).pinCount_pre D₂ isPin₂ T, s.2.2])))
            (@ofPath_mem_gradeBy R _ (Fin n₂) (drinQuiver T) ℤ _ (drinDegree T) ⟨(rQ s).mid, s.1.2.2.2.1, (rQ s).post⟩)
            (ofPath_mem_gradeBy (k := R) D₁.degree ⟨s.1.2.1.1, (rP s).mid, (rP s).tail⟩),
          sgn_smul_smul', ofPath_mul_ofPath_of_comp, @ofPath_mul_ofPath_of_comp R (Fin n₂) _ (drinQuiver T),
          splitAfterNTrue_append]
        have hp' : (⟨s.1.2.1.1, s.1.2.1.2.1, (rP s).tail.comp (rP s).head⟩ : TauCeti.Quiver.TotalPath (Fin n₁)) =
            s.1.2.1 := by rw [(rP s).heq]
        have hq' : (⟨s.1.2.2.1, s.1.2.2.2.1, @Quiver.Path.comp (Fin n₂) (drinQuiver T) _ _ _
              (@liftOld (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T) _ _ (rQ s).pre) (rQ s).post⟩ :
              @TauCeti.Quiver.TotalPath (Fin n₂) (drinQuiver T)) = s.1.2.2 := by rw [(rQ s).heq]
        rw [hp', hq', @embedShuffle2_single R _ n₁ n₂ Q₁ (drinQuiver T) isPin₁ isPin2p s]
      head_head := fun s ↦ (hhd_eq s).1
      tail_head := fun s ↦ (hhd_eq s).2.1
      idem_mem := fun s ↦ by
        have h := (shuffleGradedVertexBasis2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).idem_mem
          (finProdFinEquiv (s.1.2.1.1, s.1.2.2.1))
        rwa [shuffleGradedVertexBasis2_idem] at h
      idem_d := fun s ↦ by
        have h := (shuffleGradedVertexBasis2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).idem_d
          (finProdFinEquiv (s.1.2.1.1, s.1.2.2.1))
        rwa [shuffleGradedVertexBasis2_idem] at h
      tail_mem := fun s ↦ by
        dsimp only [tl]
        refine Submodule.smul_of_tower_mem _ _ ?_
        have hp := congrArg (Quiver.Path.addWeight D₁.degree) (rP s).heq
        rw [Quiver.Path.addWeight_comp] at hp
        have hq := congrArg (degDrin ·) (rQ s).heq
        dsimp only [degDrin] at hq
        rw [@Quiver.Path.addWeight_comp (Fin n₂) (drinQuiver T),
          @addWeight_liftOld R _ n₂ (drinQuiver T) Q₂.Hom (DrinArrow T) (drinCls T) (drinData T) D₂ (fun _ ↦ rfl)] at hq
        have hdeg : shuffleDeg2 D₁ D₂ isPin₁ isPin₂ (tlIdx s) =
            @shuffleDeg2 R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ isPin2p s -
              @shuffleDeg2 R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ isPin2p (hd s) := by
          dsimp only [shuffleDeg2, tlIdx, hd]
          change (rP s).tail.addWeight D₁.degree + (rQ s).pre.addWeight D₂.degree = _
          linarith
        rw [← hdeg]
        exact single_mem_shuffleGrading2 (tlIdx s) 1
      wt_head := fun s ↦ (hhd_eq s).2.2
      mul_step := fun N f s y ↦ by
        let G := ((@shuffleGradedVertexBasis2 R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ isPin2p hpf₁ hpf2p).basis.constr R
          (fun t ↦ op (tl t) • f (hd t)))
        change G (eS s * φ.toAlgebraHom y) = op y • (op (tl s) • f (hd s))
        have hG : ∀ t, G (Finsupp.single t (1 : R)) = op (tl t) • f (hd t) := fun t ↦
          (@shuffleGradedVertexBasis2 R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ isPin2p hpf₁ hpf2p).basis.constr_basis R _ t
        induction y using Finsupp.induction_linear with
        | zero => simp
        | add y1 y2 h1 h2 =>
          change G (_ * φ.toAlgebraHom ((y1 : B.A) + y2)) = _
          rw [map_add, mul_add, map_add, h1, h2, ← add_smul, ← MulOpposite.op_add]
        | single t r =>
          rw [← Finsupp.smul_single_one t r]
          change G (_ * φ.toAlgebraHom (r • eB t)) = op (r • eB t) • _
          rw [map_smul, mul_smul_comm, map_smul, op_smul, smul_assoc]
          congr 1
          by_cases hp : t.1.2.1.2.1 = s.1.2.1.1
          · by_cases hq : t.1.2.2.2.1 = s.1.2.2.1
            · obtain ⟨s', hmul, hhd, htl⟩ := hmul_comp s t hp hq
              rw [hmul, map_zsmul, hG s', hhd, htl, op_smul, op_mul, smul_assoc, sgn_smul_smul', mul_smul]
            · have hz1 : eS s * φ.toAlgebraHom (eB t) = 0 := by
                change @shuffleMulBil2 R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ isPin2p
                  (Finsupp.single s 1) (φ.toAlgebraHom (Finsupp.single t 1)) = 0
                rw [shuffleDrinRHom_single, ← @embedShuffle2_single R _ n₁ n₂ Q₁ (drinQuiver T) isPin₁ isPin2p s,
                  ← @embedShuffle2_single R _ n₁ n₂ Q₁ (drinQuiver T) isPin₁ isPin2p (liftShuffleIdx D₂ isPin₁ isPin₂ T t)]
                dsimp only [liftShuffleIdx]
                rw [@shuffleMulBil2_embed R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ isPin2p _ _ _ _ _ _
                    (degDrin s.1.2.2.2.2) (t.1.2.1.2.2.addWeight D₁.degree)
                    (HasPinCount.ofPath _ s.2.1) (@HasPinCount.ofPath n₂ (drinQuiver T) R _ _ _ _ s.2.2)
                    (HasPinCount.ofPath _ t.2.1) (@HasPinCount.ofPath n₂ (drinQuiver T) R _ _ _ _
                      ((pinCount_drinIsPin_liftOld D₂ isPin₂ T t.1.2.2.2.2).trans t.2.2))
                    (@ofPath_mem_gradeBy R _ (Fin n₂) (drinQuiver T) ℤ _ (drinDegree T) s.1.2.2)
                    (ofPath_mem_gradeBy (k := R) D₁.degree t.1.2.1),
                  @ofPath_mul_ofPath_of_not_composable R (Fin n₂) _ (drinQuiver T) _ _ hq, map_zero, smul_zero]
              have hz2 : tl s * eB t = 0 := by
                dsimp only [tl]; rw [smul_mul_assoc]
                change _ • shuffleMulBil2 D₁ D₂ isPin₁ isPin₂ (Finsupp.single (tlIdx s) 1) (Finsupp.single t 1) = 0
                rw [← embedShuffle2_single (tlIdx s), ← embedShuffle2_single t,
                  shuffleMulBil2_embed D₁ D₂ isPin₁ isPin₂
                    (HasPinCount.ofPath _ (tlIdx s).2.1) (HasPinCount.ofPath _ (tlIdx s).2.2)
                    (HasPinCount.ofPath _ t.2.1) (HasPinCount.ofPath _ t.2.2)
                    (ofPath_mem_gradeBy (k := R) D₂.degree (tlIdx s).1.2.2)
                    (ofPath_mem_gradeBy (k := R) D₁.degree t.1.2.1),
                  ofPath_mul_ofPath_of_not_composable (k := R) (x := (tlIdx s).1.2.2) (y := t.1.2.2) hq,
                  map_zero, smul_zero, smul_zero]
              rw [hz1, map_zero, ← mul_smul, ← op_mul, hz2, op_zero, zero_smul]
          · have hz1 : eS s * φ.toAlgebraHom (eB t) = 0 := by
              change @shuffleMulBil2 R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ isPin2p
                (Finsupp.single s 1) (φ.toAlgebraHom (Finsupp.single t 1)) = 0
              rw [shuffleDrinRHom_single, ← @embedShuffle2_single R _ n₁ n₂ Q₁ (drinQuiver T) isPin₁ isPin2p s,
                ← @embedShuffle2_single R _ n₁ n₂ Q₁ (drinQuiver T) isPin₁ isPin2p (liftShuffleIdx D₂ isPin₁ isPin₂ T t)]
              dsimp only [liftShuffleIdx]
              rw [@shuffleMulBil2_embed R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ isPin2p _ _ _ _ _ _
                  (degDrin s.1.2.2.2.2) (t.1.2.1.2.2.addWeight D₁.degree)
                  (HasPinCount.ofPath _ s.2.1) (@HasPinCount.ofPath n₂ (drinQuiver T) R _ _ _ _ s.2.2)
                  (HasPinCount.ofPath _ t.2.1) (@HasPinCount.ofPath n₂ (drinQuiver T) R _ _ _ _
                      ((pinCount_drinIsPin_liftOld D₂ isPin₂ T t.1.2.2.2.2).trans t.2.2))
                  (@ofPath_mem_gradeBy R _ (Fin n₂) (drinQuiver T) ℤ _ (drinDegree T) s.1.2.2)
                  (ofPath_mem_gradeBy (k := R) D₁.degree t.1.2.1),
                ofPath_mul_ofPath_of_not_composable (k := R) (x := s.1.2.1) (y := t.1.2.1) hp,
                map_zero, LinearMap.zero_apply, smul_zero]
            have hz2 : tl s * eB t = 0 := by
              dsimp only [tl]; rw [smul_mul_assoc]
              change _ • shuffleMulBil2 D₁ D₂ isPin₁ isPin₂ (Finsupp.single (tlIdx s) 1) (Finsupp.single t 1) = 0
              rw [← embedShuffle2_single (tlIdx s), ← embedShuffle2_single t,
                shuffleMulBil2_embed D₁ D₂ isPin₁ isPin₂
                  (HasPinCount.ofPath _ (tlIdx s).2.1) (HasPinCount.ofPath _ (tlIdx s).2.2)
                  (HasPinCount.ofPath _ t.2.1) (HasPinCount.ofPath _ t.2.2)
                  (ofPath_mem_gradeBy (k := R) D₂.degree (tlIdx s).1.2.2)
                  (ofPath_mem_gradeBy (k := R) D₁.degree t.1.2.1),
                ofPath_mul_ofPath_of_not_composable (k := R) (x := (tlIdx s).1.2.1) (y := t.1.2.1) hp,
                map_zero, LinearMap.zero_apply, smul_zero, smul_zero]
            rw [hz1, map_zero, ← mul_smul, ← op_mul, hz2, op_zero, zero_smul]
      d_head_lt := fun s ↦ by
        change @shuffleD2 R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ isPin2p (Finsupp.single (hd s) 1) ∈ _
        rw [@shuffleD2_single R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ isPin2p]
        dsimp only [shuffleDIdx2]
        refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_)
          (Submodule.smul_of_tower_mem _ _ (Submodule.add_mem _ ?_ ?_))
        · exact @embedShuffle2_mem_span_ltSpan R _ n₁ n₂ Q₁ (drinQuiver T) isPin₁ isPin2p wt₁ (drinWt T wt₂ M)
            _ _ _ _ _
            (dKeep_ofPath_mem_ltSpan isPin₁ hw₁ (rP s).head)
            (@ofPath_mem_ltSpan R _ n₂ (drinQuiver T) (drinWt T wt₂ M) _ _ _ (rQ s).post (Nat.lt_succ_self _))
            _ fun t ht ↦ Submodule.subset_span ⟨t, by
              have h1 := (rP t).addWeight_head_le wt₁
              have h2 := (rQ t).addWeight_post_le D₂ T (drinWt T wt₂ M)
              omega, rfl⟩
        · exact Submodule.sum_mem _ fun k _ ↦
            @embedShuffle2_mem_span_ltSpan R _ n₁ n₂ Q₁ (drinQuiver T) isPin₁ isPin2p wt₁ (drinWt T wt₂ M)
              _ _ _ _ _
              (dDrop_ofPath_mem_ltSpan isPin₁ hw₁ (rP s).head k)
              (@ofPath_mem_ltSpan R _ n₂ (drinQuiver T) (drinWt T wt₂ M) _ _ _ (rQ s).post (Nat.lt_succ_self _))
              _ fun t ht ↦ Submodule.subset_span ⟨t, by
                have h1 := (rP t).addWeight_head_le wt₁
                have h2 := (rQ t).addWeight_post_le D₂ T (drinWt T wt₂ M)
                omega, rfl⟩
        · exact @embedShuffle2_mem_span_ltSpan R _ n₁ n₂ Q₁ (drinQuiver T) isPin₁ isPin2p wt₁ (drinWt T wt₂ M)
            _ _ _ _ _
            (ofPath_mem_ltSpan wt₁ (rP s).head (Nat.lt_succ_self _))
            (@dKeep_ofPath_mem_ltSpan R _ n₂ (drinQuiver T) (drinWt T wt₂ M) (drinData T) isPin2p hw₂' _ _ (rQ s).post)
            _ fun t ht ↦ Submodule.subset_span ⟨t, by
              have h1 := (rP t).addWeight_head_le wt₁
              have h2 := (rQ t).addWeight_post_le D₂ T (drinWt T wt₂ M)
              omega, rfl⟩
        · exact Submodule.sum_mem _ fun k _ ↦
            @embedShuffle2_mem_span_ltSpan R _ n₁ n₂ Q₁ (drinQuiver T) isPin₁ isPin2p wt₁ (drinWt T wt₂ M)
              _ _ _ _ _
              (ofPath_mem_ltSpan wt₁ (rP s).head (Nat.lt_succ_self _))
              (@dDrop_ofPath_mem_ltSpan R _ n₂ (drinQuiver T) (drinWt T wt₂ M) (drinData T) isPin2p hw₂' _ _ (rQ s).post k)
              _ fun t ht ↦ Submodule.subset_span ⟨t, by
                have h1 := (rP t).addWeight_head_le wt₁
                have h2 := (rQ t).addWeight_post_le D₂ T (drinWt T wt₂ M)
                omega, rfl⟩
      mul_wt_le := fun K s y hs ↦ by
        induction y using Finsupp.induction_linear with
        | zero => rw [show (0 : ShuffleIdx2 isPin₁ isPin₂ →₀ R) = (0 : B.A) from rfl, map_zero, mul_zero]; exact Submodule.zero_mem _
        | add y1 y2 h1 h2 =>
          rw [show (y1 + y2 : ShuffleIdx2 isPin₁ isPin₂ →₀ R) = (y1 : B.A) + y2 from rfl, map_add, mul_add]
          exact Submodule.add_mem _ h1 h2
        | single t r =>
          rw [← Finsupp.smul_single_one t r]
          change eS s * φ.toAlgebraHom (r • eB t) ∈ _
          rw [map_smul, mul_smul_comm]
          refine Submodule.smul_mem _ r ?_
          by_cases hp : t.1.2.1.2.1 = s.1.2.1.1
          · by_cases hq : t.1.2.2.2.1 = s.1.2.2.1
            · obtain ⟨s', hmul, hhd, _⟩ := hmul_comp s t hp hq
              rw [hmul]
              refine Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨s', ?_, rfl⟩)
              have hw1 : (rP s').head.addWeight wt₁ +
                  @Quiver.Path.addWeight (Fin n₂) (drinQuiver T) ℕ _ (drinWt T wt₂ M) _ _ (rQ s').post =
                  (rP s).head.addWeight wt₁ +
                  @Quiver.Path.addWeight (Fin n₂) (drinQuiver T) ℕ _ (drinWt T wt₂ M) _ _ (rQ s).post := by
                have h1 := congrArg (fun x : Idxp ↦ x.1.2.1.2.2.addWeight wt₁ +
                  @Quiver.Path.addWeight (Fin n₂) (drinQuiver T) ℕ _ (drinWt T wt₂ M) _ _ x.1.2.2.2.2) hhd
                exact h1
              exact hw1 ▸ hs
            · have hz1 : eS s * φ.toAlgebraHom (eB t) = 0 := by
                change @shuffleMulBil2 R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ isPin2p
                  (Finsupp.single s 1) (φ.toAlgebraHom (Finsupp.single t 1)) = 0
                rw [shuffleDrinRHom_single, ← @embedShuffle2_single R _ n₁ n₂ Q₁ (drinQuiver T) isPin₁ isPin2p s,
                  ← @embedShuffle2_single R _ n₁ n₂ Q₁ (drinQuiver T) isPin₁ isPin2p (liftShuffleIdx D₂ isPin₁ isPin₂ T t)]
                dsimp only [liftShuffleIdx]
                rw [@shuffleMulBil2_embed R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ isPin2p _ _ _ _ _ _
                    (degDrin s.1.2.2.2.2) (t.1.2.1.2.2.addWeight D₁.degree)
                    (HasPinCount.ofPath _ s.2.1) (@HasPinCount.ofPath n₂ (drinQuiver T) R _ _ _ _ s.2.2)
                    (HasPinCount.ofPath _ t.2.1) (@HasPinCount.ofPath n₂ (drinQuiver T) R _ _ _ _
                      ((pinCount_drinIsPin_liftOld D₂ isPin₂ T t.1.2.2.2.2).trans t.2.2))
                    (@ofPath_mem_gradeBy R _ (Fin n₂) (drinQuiver T) ℤ _ (drinDegree T) s.1.2.2)
                    (ofPath_mem_gradeBy (k := R) D₁.degree t.1.2.1),
                  @ofPath_mul_ofPath_of_not_composable R (Fin n₂) _ (drinQuiver T) _ _ hq, map_zero, smul_zero]
              rw [hz1]; exact Submodule.zero_mem _
          · have hz1 : eS s * φ.toAlgebraHom (eB t) = 0 := by
              change @shuffleMulBil2 R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ isPin2p
                (Finsupp.single s 1) (φ.toAlgebraHom (Finsupp.single t 1)) = 0
              rw [shuffleDrinRHom_single, ← @embedShuffle2_single R _ n₁ n₂ Q₁ (drinQuiver T) isPin₁ isPin2p s,
                ← @embedShuffle2_single R _ n₁ n₂ Q₁ (drinQuiver T) isPin₁ isPin2p (liftShuffleIdx D₂ isPin₁ isPin₂ T t)]
              dsimp only [liftShuffleIdx]
              rw [@shuffleMulBil2_embed R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ isPin2p _ _ _ _ _ _
                  (degDrin s.1.2.2.2.2) (t.1.2.1.2.2.addWeight D₁.degree)
                  (HasPinCount.ofPath _ s.2.1) (@HasPinCount.ofPath n₂ (drinQuiver T) R _ _ _ _ s.2.2)
                  (HasPinCount.ofPath _ t.2.1) (@HasPinCount.ofPath n₂ (drinQuiver T) R _ _ _ _
                      ((pinCount_drinIsPin_liftOld D₂ isPin₂ T t.1.2.2.2.2).trans t.2.2))
                  (@ofPath_mem_gradeBy R _ (Fin n₂) (drinQuiver T) ℤ _ (drinDegree T) s.1.2.2)
                  (ofPath_mem_gradeBy (k := R) D₁.degree t.1.2.1),
                ofPath_mul_ofPath_of_not_composable (k := R) (x := s.1.2.1) (y := t.1.2.1) hp,
                map_zero, LinearMap.zero_apply, smul_zero]
            rw [hz1]; exact Submodule.zero_mem _ }
  exact W.leftOrthogonal

end LeftOrthogonal

/-! ## Section 5: `shuffleDrinRHom` is a homological epimorphism -/

section HomologicalEpi

/-! ### Part 5a: Abstract `dKeep`/`dDrop` count-span invariance -/

private lemma dKeep_ofPath_mem_countSpan {R : Type} [CommRing R] {n : ℕ} [Q : Quiver.{0} (Fin n)]
    {H₀ H₁ : Fin n → Fin n → Type} (cls : ∀ {i j : Fin n}, Q.Hom i j ≃ (H₀ i j ⊕ H₁ i j))
    (D : QuiverDGData R (n := n)) (isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool)
    (hbd : ∀ {i j : Fin n} (e : Q.Hom i j),
      D.boundary e ∈ countSpan R cls ((cls e).elim (fun _ ↦ 0) (fun _ ↦ 1)))
    {a b : Fin n} (p : Quiver.Path a b) :
    dKeep D isPin (ofPath ⟨a, b, p⟩) ∈ countSpan R cls (newCount cls p) := by
  induction p with
  | nil =>
    rw [← vertexIdempotent_eq_ofPath, dKeep_vertexIdempotent]; exact Submodule.zero_mem _
  | @cons b c p e ih =>
    rw [ofPath_cons_eq', dKeep_mul D isPin (ofArrow_mem_gradeBy D.degree e), dKeep_ofArrow]
    have hnc : newCount cls (p.cons e) =
        (cls e).elim (fun _ ↦ 0) (fun _ ↦ 1) + newCount cls p := by
      simp only [newCount]; rcases cls e with _ | _ <;> simp [add_comm]
    rw [hnc]
    refine Submodule.add_mem _ ?_ ?_
    · dsimp only [keepBoundary]
      split_ifs
      · rw [zero_mul]; exact Submodule.zero_mem _
      · exact mul_mem_countSpan cls (hbd e) (ofPath_mem_countSpan cls p le_rfl)
    · refine Submodule.smul_of_tower_mem _ _ ?_
      rw [ofArrow_eq_ofPath]
      refine mul_mem_countSpan cls (ofPath_mem_countSpan cls e.toPath ?_) ih
      change newCount cls (Quiver.Path.nil.cons e) ≤ _
      simp only [newCount]; rcases cls e with _ | _ <;> simp

private lemma dDrop_ofPath_mem_countSpan {R : Type} [CommRing R] {n : ℕ} [Q : Quiver.{0} (Fin n)]
    {H₀ H₁ : Fin n → Fin n → Type} (cls : ∀ {i j : Fin n}, Q.Hom i j ≃ (H₀ i j ⊕ H₁ i j))
    (D : QuiverDGData R (n := n)) (isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool)
    (hbd : ∀ {i j : Fin n} (e : Q.Hom i j),
      D.boundary e ∈ countSpan R cls ((cls e).elim (fun _ ↦ 0) (fun _ ↦ 1)))
    {a b : Fin n} (p : Quiver.Path a b) (k : ℕ) :
    dDrop D isPin k (ofPath ⟨a, b, p⟩) ∈ countSpan R cls (newCount cls p) := by
  induction p generalizing k with
  | nil =>
    rw [← vertexIdempotent_eq_ofPath, dDrop_vertexIdempotent]; exact Submodule.zero_mem _
  | @cons b c p e ih =>
    rw [dDrop_ofPath]; dsimp only [dDropPath]
    have hnc : newCount cls (p.cons e) =
        (cls e).elim (fun _ ↦ 0) (fun _ ↦ 1) + newCount cls p := by
      simp only [newCount]; rcases cls e with _ | _ <;> simp [add_comm]
    have he_mem : (ofArrow (k := R) e : pathAlgebra R (Fin n)) ∈
        countSpan R cls ((cls e).elim (fun _ ↦ 0) (fun _ ↦ 1)) := by
      rw [ofArrow_eq_ofPath]; refine ofPath_mem_countSpan cls e.toPath ?_
      change newCount cls (Quiver.Path.nil.cons e) ≤ _
      simp only [newCount]; rcases cls e with _ | _ <;> simp
    rw [hnc]
    split_ifs
    · cases k with
      | zero => exact mul_mem_countSpan cls (hbd e) (ofPath_mem_countSpan cls p le_rfl)
      | succ k =>
        dsimp only
        have h := ih k; rw [dDrop_ofPath] at h
        exact Submodule.smul_of_tower_mem _ _ (mul_mem_countSpan cls he_mem h)
    · have h := ih k; rw [dDrop_ofPath] at h
      exact Submodule.smul_of_tower_mem _ _ (mul_mem_countSpan cls he_mem h)

private lemma drin_boundary_mem_countSpan {R : Type} [CommRing R] {n : ℕ} [Q : Quiver.{0} (Fin n)]
    {D : QuiverDGData R (n := n)} {ι : Type} (T : ι → DrinfeldTest D)
    {i j : Fin n} (e : @Quiver.Hom (Fin n) (drinQuiver T) i j) :
    drinBoundary T e ∈ @countSpan R _ n (drinQuiver T) Q.Hom (DrinArrow T) (drinCls T)
      ((@drinCls R _ n Q D ι T i j e).elim (fun _ ↦ 0) (fun _ ↦ 1)) := by
  rcases e with α | ⟨k, a, b, rfl, rfl⟩
  · exact drinInclAlg_mem_countSpan T (D.boundary α)
  · have h1g : ∀ x y : Fin (T k).size, drinGen T k x y ∈
        @countSpan R _ n (drinQuiver T) Q.Hom (DrinArrow T) (drinCls T) 1 := fun x y ↦ by
      unfold drinGen; rw [@ofArrow_eq_ofPath R (Fin n) _ (drinQuiver T)]
      refine @ofPath_mem_countSpan R _ n (drinQuiver T) Q.Hom (DrinArrow T) (drinCls T) 1 _ _ _ ?_
      change @newCount (Fin n) Q.Hom (DrinArrow T) (drinQuiver T) (drinCls T) _ _
        (@Quiver.Path.cons (Fin n) (drinQuiver T) _ _ _ (@Quiver.Path.nil (Fin n) (drinQuiver T) _)
          (@newArrow (Fin n) Q.Hom (DrinArrow T) (drinQuiver T) (drinCls T) _ _ ⟨k, x, y, rfl, rfl⟩)) ≤ 1
      rw [@newCount_cons_new (Fin n) Q.Hom (DrinArrow T) (drinQuiver T) (drinCls T),
        @newCount_nil (Fin n) Q.Hom (DrinArrow T) (drinQuiver T) (drinCls T)]
    change drinGenBoundary T k a b ∈
      @countSpan R _ n (drinQuiver T) Q.Hom (DrinArrow T) (drinCls T) 1
    refine Submodule.sub_mem _ (Submodule.sub_mem _ ?_ ?_) ?_
    · split_ifs
      · refine Submodule.smul_of_tower_mem _ _ ?_
        rw [@vertexIdempotent_eq_ofPath R (Fin n) _ (drinQuiver T)]
        exact @ofPath_mem_countSpan R _ n (drinQuiver T) Q.Hom (DrinArrow T) (drinCls T) 1 _ _ _ (by simp)
      · exact Submodule.zero_mem _
    · refine Submodule.smul_of_tower_mem _ _ (Submodule.sum_mem _ fun r _ ↦ ?_)
      rw [← zero_add 1]
      exact @mul_mem_countSpan R _ n (drinQuiver T) Q.Hom (DrinArrow T) (drinCls T) 0 1 _ _
        (drinInclAlg_mem_countSpan T _) (h1g r b)
    · refine Submodule.smul_of_tower_mem _ _ (Submodule.sum_mem _ fun r _ ↦ ?_)
      rw [← add_zero 1]
      exact @mul_mem_countSpan R _ n (drinQuiver T) Q.Hom (DrinArrow T) (drinCls T) 1 0 _ _
        (h1g a r) (drinInclAlg_mem_countSpan T _)

/-! ### Part 5b: Abstract single-step Drinfeld homotopy cancellation -/

private lemma sgn_add_sub_one (m a b : ℤ) :
    ((m + (b - a + 1)).negOnePow : ℤ) =
      -((m.negOnePow : ℤ) * (a.negOnePow : ℤ) * (b.negOnePow : ℤ)) := by
  rw [Int.negOnePow_add, Int.negOnePow_add, Int.negOnePow_sub, Int.negOnePow_one,
    Units.val_mul, Units.val_mul, Units.val_mul, Units.val_neg, Units.val_one]; ring

private lemma sgn_add_sub_mone (m a b : ℤ) :
    ((m + (b - a - 1)).negOnePow : ℤ) =
      -((m.negOnePow : ℤ) * (a.negOnePow : ℤ) * (b.negOnePow : ℤ)) := by
  rw [Int.negOnePow_add, Int.negOnePow_sub, Int.negOnePow_sub, Int.negOnePow_one,
    Units.val_mul, Units.val_mul, Units.val_mul, Units.val_neg, Units.val_one]; ring

/-- Abstract single-step identity `Y.d (st δ (u * h_{ab})) + st δ (S.d (u * h_{ab})) = δ (u * h_{ab})`,
mirroring `DrinHom.step_comm_gen` for any DG algebra `S`. -/
private theorem abstract_step_comm_gen {R : Type} [CommRing R]
    {S : DifferentialGradedAlgebra.{0, 0} R} {Y : DifferentialGradedModule.{0, 0, 0} S}
    {n : ℕ} {ι : Type} (sz : ι → ℕ) (dg : ∀ k, Fin (sz k) → ℤ)
    (eV : Fin n → S.A) (vx : ∀ k, Fin (sz k) → Fin n)
    (gen Δ : ∀ k (a b : Fin (sz k)), S.A) (cSpan : ℕ → Submodule R S.A)
    (hc_mono : ∀ {a b}, a ≤ b → cSpan a ≤ cSpan b)
    (hc_mul : ∀ {a b x y}, x ∈ cSpan a → y ∈ cSpan b → x * y ∈ cSpan (a + b))
    (he0 : ∀ v, eV v ∈ cSpan 0) (hone : (1 : S.A) ∈ cSpan 0)
    (hgen_m : ∀ k x y, gen k x y ∈ S.grading (dg k y - dg k x - 1))
    (hgen_r : ∀ k x y, gen k x y * eV (vx k y) = gen k x y)
    (hΔ_m : ∀ k x y, Δ k x y ∈ S.grading (dg k y - dg k x + 1))
    (hΔ_0 : ∀ k x y, Δ k x y ∈ cSpan 0)
    (hbd : ∀ k a b, S.d (gen k a b) =
      (if a = b then ((dg k a).negOnePow : ℤ) • eV (vx k a) else 0)
      - ((dg k a).negOnePow : ℤ) • ∑ c, Δ k a c * gen k c b
      - ((dg k a).negOnePow : ℤ) • ∑ c, gen k a c * Δ k c b)
    (st : S.A →ₗ[R] Y.M) (δ : S.A →ₗ[R] Y.M)
    (hδr : ∀ x c, c ∈ cSpan 0 → δ (x * c) = op c • δ x)
    (hδm : ∀ m x, x ∈ S.grading m → δ x ∈ Y.grading m)
    (hδd : ∀ x, δ (S.d x) = Y.d (δ x))
    {K : ℕ} (hδ0 : ∀ x ∈ cSpan K, δ x = 0)
    (hst0 : ∀ x ∈ cSpan K, st x = 0)
    (hst_gen : ∀ k a b {m : ℤ} {u v : S.A}, u ∈ S.grading m → v ∈ cSpan 0 →
      st (u * gen k a b * v) =
        (-((m.negOnePow : ℤ) * ((dg k a).negOnePow : ℤ))) •
          ∑ c, op (gen k c b * v) • δ (u * gen k a c))
    (k : ι) (a b : Fin (sz k)) {m : ℤ} {u : S.A} (hu : u ∈ S.grading m) (huK : u ∈ cSpan K) :
    Y.d (st (u * gen k a b)) + st (S.d (u * gen k a b)) = δ (u * gen k a b) := by
  let sg (x : Fin (sz k)) : ℤ := ((dg k x).negOnePow : ℤ)
  have hsq2 : ∀ z : ℤ, (z.negOnePow : ℤ) * (z.negOnePow : ℤ) = 1 := sgn_sq'
  have hs_u : ∀ x y, st (u * gen k x y) =
      (-((m.negOnePow : ℤ) * sg x)) • ∑ c, op (gen k c y) • δ (u * gen k x c) := fun x y ↦ by
    simpa only [mul_one] using hst_gen k x y hu hone
  have hdu : S.d u ∈ S.grading (m + 1) := S.d_mem m u hu
  have hd_u : S.d (u * gen k a b) =
      S.d u * gen k a b + (m.negOnePow : ℤ) • (u * S.d (gen k a b)) :=
    S.leibniz m _ u _ hu (hgen_m k a b)
  have hstep_du : st (S.d u * gen k a b) =
      ((m.negOnePow : ℤ) * sg a) • ∑ c, op (gen k c b) • δ (S.d u * gen k a c) := by
    simpa only [mul_one, Int.negOnePow_add, Int.negOnePow_one, Units.val_mul, Units.val_neg,
      Units.val_one, mul_neg, mul_one, neg_mul, neg_neg] using hst_gen k a b hdu hone
  have hite_d : ∀ c, δ (u * if a = c then sg a • eV (vx k a) else 0) = 0 := by
    intro c; split_ifs
    · rw [mul_smul_comm, map_zsmul, hδ0 _ (by simpa using hc_mul huK (he0 (vx k a))), smul_zero]
    · simp
  have hite_s : st (u * if a = b then sg a • eV (vx k a) else 0) = 0 := by
    split_ifs
    · rw [mul_smul_comm, map_zsmul, hst0 _ (by simpa using hc_mul huK (he0 (vx k a))), smul_zero]
    · simp
  have hstep_dh : (m.negOnePow : ℤ) • st (u * S.d (gen k a b)) =
      -(∑ r, ∑ c, op (gen k c b) • δ (u * Δ k a r * gen k r c))
      + ∑ r, ∑ c, op (gen k c r * Δ k r b) • δ (u * gen k a c) := by
    rw [hbd k a b]
    change (m.negOnePow : ℤ) • st (u * ((if a = b then sg a • eV (vx k a) else 0)
      - sg a • ∑ c, Δ k a c * gen k c b - sg a • ∑ c, gen k a c * Δ k c b)) = _
    simp only [mul_sub, mul_smul_comm, Finset.mul_sum, map_sub, map_zsmul, map_sum, hite_s, zero_sub]
    have ht1 : (m.negOnePow : ℤ) • sg a • ∑ r, st (u * (Δ k a r * gen k r b)) =
        ∑ r, ∑ c, op (gen k c b) • δ (u * Δ k a r * gen k r c) := by
      rw [Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← mul_assoc]
      have hs := hst_gen k r b (SetLike.mul_mem_graded hu (hΔ_m k a r)) hone
      simp only [mul_one, sgn_add_sub_one, neg_mul, neg_neg] at hs
      rw [hs, smul_smul, smul_smul]
      have hc : (m.negOnePow : ℤ) * sg a * ((m.negOnePow : ℤ) * sg a * sg r * sg r) = 1 := by
        dsimp only [sg]; calc _ = ((m.negOnePow : ℤ) * m.negOnePow) *
            (((dg k a).negOnePow : ℤ) * (dg k a).negOnePow) *
            (((dg k r).negOnePow : ℤ) * (dg k r).negOnePow) := by ring
          _ = 1 := by rw [hsq2, hsq2, hsq2]; ring
      rw [show ((m.negOnePow : ℤ) * sg a * (((m.negOnePow : ℤ) * ((dg k a).negOnePow : ℤ) *
          ((dg k r).negOnePow : ℤ)) * ((dg k r).negOnePow : ℤ))) = 1 from hc, one_zsmul]
    have ht2 : (m.negOnePow : ℤ) • sg a • ∑ r, st (u * (gen k a r * Δ k r b)) =
        -(∑ r, ∑ c, op (gen k c r * Δ k r b) • δ (u * gen k a c)) := by
      rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← mul_assoc, hst_gen k a r hu (hΔ_0 k r b), smul_smul, smul_smul]
      have hc : (m.negOnePow : ℤ) * (sg a * -((m.negOnePow : ℤ) * sg a)) = -1 := by
        dsimp only [sg]; calc _ = -(((m.negOnePow : ℤ) * m.negOnePow) *
            (((dg k a).negOnePow : ℤ) * (dg k a).negOnePow)) := by ring
          _ = -1 := by rw [hsq2, hsq2]; ring
      rw [show (m.negOnePow : ℤ) * sg a * -((m.negOnePow : ℤ) * ((dg k a).negOnePow : ℤ)) = -1 from by
        linarith [hc], neg_one_zsmul]
    rw [smul_sub, smul_neg, ht1, ht2, sub_neg_eq_add]
  have hd_step : Y.d (st (u * gen k a b)) =
      -((m.negOnePow : ℤ) * sg a) • ∑ c, op (gen k c b) • δ (S.d u * gen k a c)
      + ∑ c, ∑ r, op (gen k c b) • δ (u * Δ k a r * gen k r c)
      + ∑ c, ∑ r, op (Δ k r c * gen k c b) • δ (u * gen k a r)
      + δ (u * gen k a b)
      - ∑ c, ∑ r, op (Δ k c r * gen k r b) • δ (u * gen k a c)
      - ∑ c, ∑ r, op (gen k c r * Δ k r b) • δ (u * gen k a c) := by
    rw [hs_u a b, map_zsmul, map_sum, neg_smul, neg_smul, Finset.smul_sum]
    have hper : ∀ c : Fin (sz k),
        -((m.negOnePow : ℤ) * sg a) • Y.d (op (gen k c b) • δ (u * gen k a c)) =
        -((m.negOnePow : ℤ) * sg a) • (op (gen k c b) • δ (S.d u * gen k a c))
        + ∑ r, op (gen k c b) • δ (u * Δ k a r * gen k r c)
        + ∑ r, op (Δ k r c * gen k c b) • δ (u * gen k a r)
        + (if c = b then δ (u * gen k a c) else 0)
        - ∑ r, op (Δ k c r * gen k r b) • δ (u * gen k a c)
        - ∑ r, op (gen k c r * Δ k r b) • δ (u * gen k a c) := fun c ↦ by
      have huc := hδm _ _ (SetLike.mul_mem_graded hu (hgen_m k a c))
      rw [Y.leibniz _ _ _ _ huc (hgen_m k c b), ← hδd, S.leibniz m _ u _ hu (hgen_m k a c), hbd k a c]
      simp only [mul_sub, mul_smul_comm, Finset.mul_sum, map_add, map_sub, map_zsmul, map_sum,
        hite_d c, zero_sub]
      rw [hbd k c b, sgn_add_sub_mone, MulOpposite.op_sub, MulOpposite.op_sub, sub_smul, sub_smul, op_smul, op_smul,
        show op (∑ r, Δ k c r * gen k r b) = ∑ r, op (Δ k c r * gen k r b) from map_sum opAddEquiv _ _,
        show op (∑ r, gen k c r * Δ k r b) = ∑ r, op (gen k c r * Δ k r b) from map_sum opAddEquiv _ _,
        smul_assoc, smul_assoc, Finset.sum_smul, Finset.sum_smul]
      try rw [hite_d c, zero_sub]
      change -((m.negOnePow : ℤ) * sg a) • _ = _
      have hsq : ∀ y : Y.M, ((m.negOnePow : ℤ) * sg a) • (((m.negOnePow : ℤ) * sg a) • y) = y := fun y ↦ by
        rw [smul_smul]; dsimp only [sg]
        rw [show ((m.negOnePow : ℤ) * (dg k a).negOnePow) * ((m.negOnePow : ℤ) * (dg k a).negOnePow) = 1 from by
          nlinarith [hsq2 m, hsq2 (dg k a)], one_zsmul]
      have hsc : ∀ y : Y.M, ((m.negOnePow : ℤ) * sg a) •
          (((m.negOnePow : ℤ) * sg a * sg c) • (sg c • y)) = y := fun y ↦ by
        simp only [smul_smul]; dsimp only [sg]
        rw [show (m.negOnePow : ℤ) * (dg k a).negOnePow *
            ((m.negOnePow : ℤ) * (dg k a).negOnePow * (dg k c).negOnePow * (dg k c).negOnePow) = 1 from by
          calc _ = ((m.negOnePow : ℤ) * m.negOnePow) *
              (((dg k a).negOnePow : ℤ) * (dg k a).negOnePow) *
              (((dg k c).negOnePow : ℤ) * (dg k c).negOnePow) := by ring
            _ = 1 := by rw [hsq2, hsq2, hsq2]; ring, one_zsmul]
      have hite_cb : ((m.negOnePow : ℤ) * sg a) • (((m.negOnePow : ℤ) * sg a * sg c) •
          (op (if c = b then sg c • eV (vx k c) else 0) • δ (u * gen k a c))) =
          if c = b then δ (u * gen k a c) else 0 := by
        split_ifs
        · rw [op_smul, smul_assoc, hsc, ← hδr _ _ (he0 _), mul_assoc, hgen_r]
        · simp
      have hr_rew : ∀ r, op (gen k c b) • δ (u * (gen k a r * Δ k r c)) =
          op (Δ k r c * gen k c b) • δ (u * gen k a r) := fun r ↦ by
        rw [← mul_assoc, hδr _ _ (hΔ_0 k r c), op_mul, mul_smul]
      have hl_rew : ∀ r, u * (Δ k a r * gen k r c) = u * Δ k a r * gen k r c := fun _ ↦ (mul_assoc _ _ _).symm
      have hsc_sum : ∀ (f : Fin (sz k) → Y.M),
          ((m.negOnePow : ℤ) * sg a) • (((m.negOnePow : ℤ) * sg a * sg c) • (sg c • ∑ r, f r)) =
            ∑ r, f r := fun f ↦ hsc (∑ r, f r)
      have hsq_op : ∀ (f : Fin (sz k) → Y.M),
          ((m.negOnePow : ℤ) * sg a) • (op (gen k c b) • ((m.negOnePow : ℤ) • sg a • ∑ r, f r)) =
            ∑ r, op (gen k c b) • f r := fun f ↦ by
        rw [smul_smul, ← smul_comm ((m.negOnePow : ℤ) * sg a) (op _), hsq, Finset.smul_sum]
      try rw [hite_d c, zero_sub]
      change -((m.negOnePow : ℤ) * sg a) •
        (op (gen k c b) • (δ (S.d u * gen k a c) + (m.negOnePow : ℤ) •
          (-(sg a • ∑ r, δ (u * (Δ k a r * gen k r c))) - sg a • ∑ r, δ (u * (gen k a r * Δ k r c)))) +
        -((m.negOnePow : ℤ) * sg a * sg c) •
          ((op (if c = b then sg c • eV (vx k c) else 0) • δ (u * gen k a c) -
            sg c • ∑ r, op (Δ k c r * gen k r b) • δ (u * gen k a c)) -
            sg c • ∑ r, op (gen k c r * Δ k r b) • δ (u * gen k a c))) = _
      simp only [smul_add, smul_sub, smul_neg, neg_smul, neg_neg, hite_cb, hsc_sum, hsq_op, hl_rew, hr_rew]
      abel
    have hsum : -(∑ c, ((m.negOnePow : ℤ) * sg a) • Y.d (op (gen k c b) • δ (u * gen k a c))) =
        ∑ c, -((m.negOnePow : ℤ) * sg a) • Y.d (op (gen k c b) • δ (u * gen k a c)) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun c _ ↦ by rw [neg_smul]
    rw [hsum]
    simp_rw [hper, Finset.sum_sub_distrib, Finset.sum_add_distrib, neg_smul,
      Finset.sum_neg_distrib, Finset.smul_sum, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hd_u, map_add, map_zsmul, hstep_du, hstep_dh, hd_step, neg_smul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun c r ↦ op (gen k c b) • δ (u * Δ k a r * gen k r c))]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun c r ↦ op (Δ k r c * gen k c b) • δ (u * gen k a r))]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun c r ↦ op (gen k c r * Δ k r b) • δ (u * gen k a c))]
  abel

/-! ### Part 5c: Applying the step homotopy to `shuffleDrinRHom` -/

variable {R : Type} [CommRing R]
  {n₁ n₂ : ℕ} [Q₁ : Quiver.{0} (Fin n₁)] [Q₂ : Quiver.{0} (Fin n₂)]
  (D₁ : QuiverDGData R (n := n₁)) (D₂ : QuiverDGData R (n := n₂))
  (isPin₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → Bool)
  (isPin₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → Bool)
  (hpf₁ : ∀ {i j : Fin n₁} (e : Q₁.Hom i j), IsPinFree isPin₁ (D₁.boundary e))
  (hpf₂ : ∀ {i j : Fin n₂} (e : Q₂.Hom i j), IsPinFree isPin₂ (D₂.boundary e))
  {ι : Type} (T : ι → DrinfeldTest D₂)
  (hTpf : ∀ k a b, IsPinFree isPin₂ ((T k).δ a b))

/-- Span of basis elements of `shuffleS` with at most `K` Drinfeld arrows in the second factor. -/
private def sCountSpan (K : ℕ) : Submodule R (shuffleS D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf).A :=
  Submodule.span R { x | ∃ s : @ShuffleIdx2 n₁ n₂ Q₁ (drinQuiver T) isPin₁ (drinIsPin D₂ isPin₂ T),
    @newCount (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T) _ _ s.1.2.2.2.2 ≤ K ∧
    x = Finsupp.single s (1 : R) }

private lemma sCountSpan_mono {K₁ K₂ : ℕ} (h : K₁ ≤ K₂) :
    sCountSpan D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf K₁ ≤
      sCountSpan D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf K₂ :=
  Submodule.span_mono fun _ ⟨s, hs, hx⟩ ↦ ⟨s, hs.trans h, hx⟩

private lemma sCountSpan_single (K : ℕ)
    (s : @ShuffleIdx2 n₁ n₂ Q₁ (drinQuiver T) isPin₁ (drinIsPin D₂ isPin₂ T))
    (hs : @newCount (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T) _ _ s.1.2.2.2.2 ≤ K) :
    (Finsupp.single s (1 : R) : (shuffleS D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf).A) ∈
      sCountSpan D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf K :=
  Submodule.subset_span ⟨s, hs, rfl⟩

private lemma embedShuffle2_mem_sCountSpan {K : ℕ} {w : List Bool}
    (x : pathAlgebra R (Fin n₁)) {y : @pathAlgebra R (Fin n₂) _ (drinQuiver T)}
    (hy : y ∈ @countSpan R _ n₂ (drinQuiver T) Q₂.Hom (DrinArrow T) (drinCls T) K) :
    (@embedShuffle2 R _ n₁ n₂ Q₁ (drinQuiver T) isPin₁ (drinIsPin D₂ isPin₂ T) w x y :
      (shuffleS D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf).A) ∈
      sCountSpan D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf K := by
  induction hy using Submodule.span_induction with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
  | smul r _ _ h1 => rw [map_smul]; exact Submodule.smul_mem _ r h1
  | mem _ hu =>
    obtain ⟨q, hq, rfl⟩ := hu
    rw [pathAlgebra_eq_sum x, map_sum, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun p _ ↦ ?_
    rw [map_smul, LinearMap.smul_apply]
    refine Submodule.smul_mem _ _ ?_
    by_cases h : pinCount isPin₁ p.2.2 = w.count false ∧
        @pinCount n₂ (drinQuiver T) (drinIsPin D₂ isPin₂ T) _ _ q.2.2 = w.count true
    · rw [@embedShuffle2_ofPath R _ n₁ n₂ Q₁ (drinQuiver T) _ _ w p q h]
      exact sCountSpan_single D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf K ⟨(w, p, q), h⟩ hq
    · rw [@embedShuffle2_ofPath_of_not R _ n₁ n₂ Q₁ (drinQuiver T) _ _ w p q h]
      exact Submodule.zero_mem _

private lemma sCountSpan_mul {K₁ K₂ : ℕ}
    {x y : (shuffleS D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf).A}
    (hx : x ∈ sCountSpan D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf K₁)
    (hy : y ∈ sCountSpan D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf K₂) :
    x * y ∈ sCountSpan D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf (K₁ + K₂) := by
  induction hx using Submodule.span_induction with
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add _ _ _ _ h1 h2 => rw [add_mul]; exact Submodule.add_mem _ h1 h2
  | smul r _ _ h1 => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r h1
  | mem _ hu =>
    obtain ⟨s₁, hs₁, rfl⟩ := hu
    induction hy using Submodule.span_induction with
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ h1 h2 => rw [mul_add]; exact Submodule.add_mem _ h1 h2
    | smul r _ _ h1 => rw [mul_smul_comm]; exact Submodule.smul_mem _ r h1
    | mem _ hv =>
      obtain ⟨s₂, hs₂, rfl⟩ := hv
      change @shuffleMulBil2 R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁
        (drinIsPin D₂ isPin₂ T) (Finsupp.single s₁ 1) (Finsupp.single s₂ 1) ∈ _
      rw [← @embedShuffle2_single R _ n₁ n₂ Q₁ (drinQuiver T) _ _ s₁,
        ← @embedShuffle2_single R _ n₁ n₂ Q₁ (drinQuiver T) _ _ s₂,
        @shuffleMulBil2_embed R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁
          (drinIsPin D₂ isPin₂ T) _ _ _ _ _ _ _ _
          (HasPinCount.ofPath _ s₁.2.1) (@HasPinCount.ofPath n₂ (drinQuiver T) R _ _ _ _ s₁.2.2)
          (HasPinCount.ofPath _ s₂.2.1) (@HasPinCount.ofPath n₂ (drinQuiver T) R _ _ _ _ s₂.2.2)
          (@ofPath_mem_gradeBy R _ (Fin n₂) (drinQuiver T) ℤ _ (drinDegree T) s₁.1.2.2)
          (ofPath_mem_gradeBy (k := R) D₁.degree s₂.1.2.1)]
      refine Submodule.smul_of_tower_mem _ _ (embedShuffle2_mem_sCountSpan _ _ _ _ _ _ _ _ _ ?_)
      exact @mul_mem_countSpan R _ n₂ (drinQuiver T) Q₂.Hom (DrinArrow T) (drinCls T) K₁ K₂ _ _
        (@ofPath_mem_countSpan R _ n₂ (drinQuiver T) Q₂.Hom (DrinArrow T) (drinCls T) K₁ _ _ _ hs₁)
        (@ofPath_mem_countSpan R _ n₂ (drinQuiver T) Q₂.Hom (DrinArrow T) (drinCls T) K₂ _ _ _ hs₂)

private lemma sCountSpan_d {K : ℕ} {x : (shuffleS D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf).A}
    (hx : x ∈ sCountSpan D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf K) :
    (shuffleS D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf).d x ∈
      sCountSpan D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf K := by
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
  | smul r _ _ h1 => rw [map_smul]; exact Submodule.smul_mem _ r h1
  | mem _ hu =>
    obtain ⟨s, hs, rfl⟩ := hu
    change @shuffleD2 R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ (drinIsPin D₂ isPin₂ T)
      (Finsupp.single s 1) ∈ _
    rw [@shuffleD2_single R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ (drinIsPin D₂ isPin₂ T)]
    dsimp only [shuffleDIdx2]
    have hqK := @ofPath_mem_countSpan R _ n₂ (drinQuiver T) Q₂.Hom (DrinArrow T) (drinCls T) K _ _ _ hs
    have hdk : @countSpan R _ n₂ (drinQuiver T) Q₂.Hom (DrinArrow T) (drinCls T)
        (@newCount (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T) _ _ s.1.2.2.2.2) ≤
        @countSpan R _ n₂ (drinQuiver T) Q₂.Hom (DrinArrow T) (drinCls T) K :=
      @countSpan_mono R _ n₂ (drinQuiver T) Q₂.Hom (DrinArrow T) (drinCls T) _ _ hs
    refine Submodule.add_mem _ (Submodule.add_mem _
      (embedShuffle2_mem_sCountSpan _ _ _ _ _ _ _ _ _ hqK)
      (Submodule.sum_mem _ fun _ _ ↦ embedShuffle2_mem_sCountSpan _ _ _ _ _ _ _ _ _ hqK))
      (Submodule.smul_of_tower_mem _ _ (Submodule.add_mem _
        (embedShuffle2_mem_sCountSpan _ _ _ _ _ _ _ _ _
          (hdk (@dKeep_ofPath_mem_countSpan R _ n₂ (drinQuiver T) Q₂.Hom (DrinArrow T) (drinCls T)
            (drinData T) (drinIsPin D₂ isPin₂ T) (fun {_ _} e ↦ drin_boundary_mem_countSpan T e) _ _ s.1.2.2.2.2)))
        (Submodule.sum_mem _ fun k _ ↦ embedShuffle2_mem_sCountSpan _ _ _ _ _ _ _ _ _
          (hdk (@dDrop_ofPath_mem_countSpan R _ n₂ (drinQuiver T) Q₂.Hom (DrinArrow T) (drinCls T)
            (drinData T) (drinIsPin D₂ isPin₂ T) (fun {_ _} e ↦ drin_boundary_mem_countSpan T e) _ _ s.1.2.2.2.2 k)))))

private lemma φ_mem_sCountSpan_zero (y : (shuffleB D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).A) :
    (shuffleDrinRHom D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf).toAlgebraHom y ∈
      sCountSpan D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf 0 := by
  induction y using Finsupp.induction_linear with
  | zero =>
    rw [show (0 : ShuffleIdx2 isPin₁ isPin₂ →₀ R) = 0 from rfl]
    change (shuffleDrinRHom _ _ _ _ _ _ _ _).toAlgebraHom 0 ∈ _
    rw [map_zero]; exact Submodule.zero_mem _
  | add y1 y2 h1 h2 =>
    change (shuffleDrinRHom _ _ _ _ _ _ _ _).toAlgebraHom
      ((y1 : (shuffleB D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).A) + y2) ∈ _
    rw [map_add]; exact Submodule.add_mem _ h1 h2
  | single t r =>
    rw [← Finsupp.smul_single_one t r]
    change (shuffleDrinRHom _ _ _ _ _ _ _ _).toAlgebraHom
      (r • (Finsupp.single t (1 : R) : ShuffleIdx2 isPin₁ isPin₂ →₀ R)) ∈ _
    rw [map_smul, shuffleDrinRHom_single]
    refine Submodule.smul_mem _ r (sCountSpan_single _ _ _ _ _ _ _ _ 0 _ ?_)
    exact Nat.le_zero.mpr (@newCount_liftOld (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T) _ _ _)

private lemma exists_φ_of_mem_sCountSpan_zero {x : (shuffleS D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf).A}
    (hx : x ∈ sCountSpan D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf 0) :
    ∃ y : (shuffleB D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).A,
      x = (shuffleDrinRHom D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf).toAlgebraHom y := by
  induction hx using Submodule.span_induction with
  | zero => exact ⟨0, (map_zero _).symm⟩
  | add _ _ _ _ h1 h2 =>
    obtain ⟨y1, rfl⟩ := h1; obtain ⟨y2, rfl⟩ := h2; exact ⟨y1 + y2, (map_add _ _ _).symm⟩
  | smul r _ _ h1 =>
    obtain ⟨y1, rfl⟩ := h1; exact ⟨r • y1, (map_smul _ _ _).symm⟩
  | mem _ hu =>
    obtain ⟨⟨⟨w, p, ⟨a, b, q⟩⟩, hp, hq⟩, hcnt, rfl⟩ := hu
    obtain ⟨q0, hq0, -⟩ := @exists_liftOld_of_newCount_eq_zero (Fin n₂) Q₂.Hom (DrinArrow T)
      (drinQuiver T) (drinCls T) a b q (Nat.le_zero.mp hcnt)
    have hq0_pc : pinCount isPin₂ q0 = w.count true := by
      rw [← pinCount_drinIsPin_liftOld D₂ isPin₂ T q0, ← hq0]; exact hq
    refine ⟨Finsupp.single ⟨(w, p, ⟨a, b, q0⟩), hp, hq0_pc⟩ (1 : R), ?_⟩
    rw [shuffleDrinRHom_single]
    congr 1; apply Subtype.ext; dsimp only [liftShuffleIdx]; rw [hq0]

private abbrev shGen (k : ι) (a b : Fin (T k).size) :
    (shuffleS D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf).A :=
  (@shuffleInclR2 R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ (drinIsPin D₂ isPin₂ T)
    hpf₁ (fun {_ _} e ↦ drinIsPinFree D₂ isPin₂ hpf₂ T hTpf e)).toAlgebraHom (drinGen T k a b)

private abbrev shDel (k : ι) (a b : Fin (T k).size) :
    (shuffleS D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf).A :=
  (@shuffleInclR2 R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ (drinIsPin D₂ isPin₂ T)
    hpf₁ (fun {_ _} e ↦ drinIsPinFree D₂ isPin₂ hpf₂ T hTpf e)).toAlgebraHom (drinDelta T k a b)

private abbrev shVtx (v : Fin n₂) :
    (shuffleS D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf).A :=
  (@shuffleInclR2 R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ (drinIsPin D₂ isPin₂ T)
    hpf₁ (fun {_ _} e ↦ drinIsPinFree D₂ isPin₂ hpf₂ T hTpf e)).toAlgebraHom
    (@vertexIdempotent R (Fin n₂) _ (drinQuiver T) v)

private lemma shGen_mul_shVtx (k : ι) (a b : Fin (T k).size) :
    shGen D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf k a b *
      shVtx D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf ((T k).v b) =
      shGen D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf k a b := by
  dsimp only [shGen, shVtx]; rw [← map_mul, drinGen_r]

private lemma shGen_eq_embed (k : ι) (a b : Fin (T k).size) :
    shGen D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf k a b =
      @embedShuffle2 R _ n₁ n₂ Q₁ (drinQuiver T) isPin₁ (drinIsPin D₂ isPin₂ T) [] 1 (drinGen T k a b) := by
  dsimp only [shGen]
  have h := @shuffleInclR2_of_hasPinCount R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁
    (drinIsPin D₂ isPin₂ T) hpf₁ (fun {_ _} e ↦ drinIsPinFree D₂ isPin₂ hpf₂ T hTpf e) 0 (drinGen T k a b)
    (@HasPinCount.ofArrow_false n₂ (drinQuiver T) R _ _ _ _ (drinArrow T k a b) rfl)
  simpa using h

private lemma sSingle_mul_shGen
    (s : @ShuffleIdx2 n₁ n₂ Q₁ (drinQuiver T) isPin₁ (drinIsPin D₂ isPin₂ T))
    (k : ι) (a b : Fin (T k).size) :
    let eS : (shuffleS D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf).A := Finsupp.single s (1 : R)
    eS * shGen D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf k a b =
      @embedShuffle2 R _ n₁ n₂ Q₁ (drinQuiver T) isPin₁ (drinIsPin D₂ isPin₂ T) s.1.1
        (ofPath s.1.2.1) (@ofPath R (Fin n₂) _ (drinQuiver T) s.1.2.2 * drinGen T k a b) := by
  change @shuffleMulBil2 R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ (drinIsPin D₂ isPin₂ T)
    (Finsupp.single s 1) (shGen D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf k a b) = _
  rw [shGen_eq_embed, ← @embedShuffle2_single R _ n₁ n₂ Q₁ (drinQuiver T) _ _ s,
    @shuffleMulBil2_embed R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ (drinIsPin D₂ isPin₂ T)
      _ _ _ _ _ _ _ 0
      (HasPinCount.ofPath _ s.2.1) (@HasPinCount.ofPath n₂ (drinQuiver T) R _ _ _ _ s.2.2)
      (by simpa using HasPinCount.one (R := R) isPin₁)
      (by simpa using @HasPinCount.ofArrow_false n₂ (drinQuiver T) R _ (drinIsPin D₂ isPin₂ T) _ _ (drinArrow T k a b) rfl)
      (@ofPath_mem_gradeBy R _ (Fin n₂) (drinQuiver T) ℤ _ (drinDegree T) s.1.2.2)
      (SetLike.one_mem_graded _)]
  simp only [mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul, List.append_nil, mul_one]

private lemma shGen_mul_sSingle
    (k : ι) (a b : Fin (T k).size)
    (s : @ShuffleIdx2 n₁ n₂ Q₁ (drinQuiver T) isPin₁ (drinIsPin D₂ isPin₂ T)) :
    let eS : (shuffleS D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf).A := Finsupp.single s (1 : R)
    shGen D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf k a b * eS =
      ((((T k).deg b - (T k).deg a - 1) * s.1.2.1.2.2.addWeight D₁.degree).negOnePow : ℤ) •
        @embedShuffle2 R _ n₁ n₂ Q₁ (drinQuiver T) isPin₁ (drinIsPin D₂ isPin₂ T) s.1.1
          (ofPath s.1.2.1) (drinGen T k a b * @ofPath R (Fin n₂) _ (drinQuiver T) s.1.2.2) := by
  change @shuffleMulBil2 R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ (drinIsPin D₂ isPin₂ T)
    (shGen D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf k a b) (Finsupp.single s 1) = _
  rw [shGen_eq_embed, ← @embedShuffle2_single R _ n₁ n₂ Q₁ (drinQuiver T) _ _ s,
    @shuffleMulBil2_embed R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ (drinIsPin D₂ isPin₂ T)
      _ _ _ _ _ _ ((T k).deg b - (T k).deg a - 1) (s.1.2.1.2.2.addWeight D₁.degree)
      (by simpa using HasPinCount.one (R := R) isPin₁)
      (by simpa using @HasPinCount.ofArrow_false n₂ (drinQuiver T) R _ (drinIsPin D₂ isPin₂ T) _ _ (drinArrow T k a b) rfl)
      (HasPinCount.ofPath _ s.2.1) (@HasPinCount.ofPath n₂ (drinQuiver T) R _ _ _ _ s.2.2)
      (drinGen_mem T k a b)
      (ofPath_mem_gradeBy (k := R) D₁.degree s.1.2.1)]
  simp only [List.nil_append, one_mul]

/-- One step of the contracting homotopy on a basis index of `shuffleS`. -/
private def sStepOnIdx (Y : DifferentialGradedModule.{0, 0, 0} (shuffleS D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf))
    (δ : (shuffleS D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf).A →ₗ[R] Y.M)
    (s : @ShuffleIdx2 n₁ n₂ Q₁ (drinQuiver T) isPin₁ (drinIsPin D₂ isPin₂ T)) : Y.M :=
  match h : @splitPath (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T) s.1.2.2.1 s.1.2.2.2.1 s.1.2.2.2.2 with
  | .inl _ => 0
  | .inr (@FirstNew.mk _ _ _ (drinQuiver T) _ _ c d pre g post) =>
    have ha : @Quiver.Path.comp (Fin n₂) (drinQuiver T) _ _ _
        (@liftOld (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T) _ _ pre)
        (@Quiver.Path.comp (Fin n₂) (drinQuiver T) _ _ _
          (@Quiver.Hom.toPath (Fin n₂) (drinQuiver T) _ _
            (@newArrow (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T) c d g)) post) = s.1.2.2.2.2 := by
      have := @assemble_splitPath (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T) _ _ s.1.2.2.2.2
      rw [h] at this; exact this
    have hpc_g : @pinCount n₂ (drinQuiver T) (drinIsPin D₂ isPin₂ T) c d
        (@Quiver.Hom.toPath (Fin n₂) (drinQuiver T) _ _
          (@newArrow (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T) c d g)) = 0 := by
      change @pinCount n₂ (drinQuiver T) (drinIsPin D₂ isPin₂ T) c d
        (@Quiver.Path.cons (Fin n₂) (drinQuiver T) _ _ _ (@Quiver.Path.nil (Fin n₂) (drinQuiver T) c) (Sum.inr g)) = 0
      rw [@pinCount_cons n₂ (drinQuiver T), @pinCount_nil n₂ (drinQuiver T)]; rfl
    have hpc_sum : @pinCount n₂ (drinQuiver T) (drinIsPin D₂ isPin₂ T) s.1.2.2.1 c
          (@liftOld (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T) _ _ pre) +
        @pinCount n₂ (drinQuiver T) (drinIsPin D₂ isPin₂ T) d s.1.2.2.2.1 post = s.1.1.count true := by
      have := congrArg (@pinCount n₂ (drinQuiver T) (drinIsPin D₂ isPin₂ T) _ _) ha
      rw [@pinCount_comp n₂ (drinQuiver T), @pinCount_comp n₂ (drinQuiver T), hpc_g, add_zero] at this
      have hs2 := s.2.2; dsimp only at hs2 this; omega
    let k₂ := @pinCount n₂ (drinQuiver T) (drinIsPin D₂ isPin₂ T) d s.1.2.2.2.1 post
    let wH := (splitAfterNTrue k₂ s.1.1).1
    let wT := (splitAfterNTrue k₂ s.1.1).2
    let rP := splitAfterNPins isPin₁ (wH.count false) s.1.2.1.2.2 (by
      rw [s.2.1]; exact splitAfterNTrue_count_false_le _ _)
    let uIdx : @ShuffleIdx2 n₁ n₂ Q₁ (drinQuiver T) isPin₁ (drinIsPin D₂ isPin₂ T) :=
      ⟨(wH, ⟨rP.mid, s.1.2.1.2.1, rP.head⟩,
        (⟨d, s.1.2.2.2.1, post⟩ : @TauCeti.Quiver.TotalPath (Fin n₂) (drinQuiver T))),
        rP.hpin, (splitAfterNTrue_count_true k₂ s.1.1 (by omega)).symm⟩
    let vIdx : @ShuffleIdx2 n₁ n₂ Q₁ (drinQuiver T) isPin₁ (drinIsPin D₂ isPin₂ T) :=
      ⟨(wT, ⟨s.1.2.1.1, rP.mid, rP.tail⟩,
        (⟨s.1.2.2.1, c, @liftOld (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T) _ _ pre⟩ :
          @TauCeti.Quiver.TotalPath (Fin n₂) (drinQuiver T))),
        by rw [splitAfterNTrue_snd_count_false, rP.pinCount_tail, s.2.1],
        by rw [splitAfterNTrue_snd_count_true k₂ s.1.1 (by omega)]; dsimp only at *; omega⟩
    let u : (shuffleS D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf).A := Finsupp.single uIdx 1
    let m : ℤ := rP.head.addWeight D₁.degree +
      @Quiver.Path.addWeight (Fin n₂) (drinQuiver T) ℤ _ (drinDegree T) d s.1.2.2.2.1 post
    let dpost : ℤ := @Quiver.Path.addWeight (Fin n₂) (drinQuiver T) ℤ _ (drinDegree T) c s.1.2.2.2.1
      (@Quiver.Path.comp (Fin n₂) (drinQuiver T) _ _ _
        (@Quiver.Hom.toPath (Fin n₂) (drinQuiver T) _ _
          (@newArrow (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T) c d g)) post)
    let v : (shuffleS D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf).A :=
      ((dpost * rP.tail.addWeight D₁.degree).negOnePow : ℤ) • Finsupp.single vIdx (1 : R)
    (-((m.negOnePow : ℤ) * dSign D₂ (T g.k) g.a)) •
      ∑ r : Fin (T g.k).size,
        op (shGen D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf g.k r g.b * v) •
          δ (u * shGen D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf g.k g.a r)

/-- One step of the contracting homotopy as an `R`-linear map `shuffleS →ₗ[R] Y.M`. -/
private def sStep (Y : DifferentialGradedModule.{0, 0, 0} (shuffleS D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf))
    (δ : (shuffleS D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf).A →ₗ[R] Y.M) :
    (shuffleS D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf).A →ₗ[R] Y.M :=
  (@shuffleGradedVertexBasis2 R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁
    (drinIsPin D₂ isPin₂ T) hpf₁ (fun {_ _} e ↦ drinIsPinFree D₂ isPin₂ hpf₂ T hTpf e)).basis.constr R
    (sStepOnIdx D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf Y δ)

private lemma sStep_single
    (Y : DifferentialGradedModule.{0, 0, 0} (shuffleS D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf))
    (δ : (shuffleS D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf).A →ₗ[R] Y.M)
    (s : @ShuffleIdx2 n₁ n₂ Q₁ (drinQuiver T) isPin₁ (drinIsPin D₂ isPin₂ T)) :
    sStep D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf Y δ (Finsupp.single s (1 : R)) =
      sStepOnIdx D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf Y δ s :=
  (@shuffleGradedVertexBasis2 R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁
    (drinIsPin D₂ isPin₂ T) hpf₁ (fun {_ _} e ↦ drinIsPinFree D₂ isPin₂ hpf₂ T hTpf e)).basis.constr_basis R _ s

private lemma sStep_eq_zero_of_old
    (Y : DifferentialGradedModule.{0, 0, 0} (shuffleS D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf))
    (δ : (shuffleS D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf).A →ₗ[R] Y.M)
    {x : (shuffleS D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf).A}
    (hx : x ∈ sCountSpan D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf 0) :
    sStep D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf Y δ x = 0 := by
  induction hx using Submodule.span_induction with
  | zero => exact map_zero _
  | add _ _ _ _ h1 h2 => rw [map_add, h1, h2, add_zero]
  | smul _ _ _ h1 => rw [map_smul, h1, smul_zero]
  | mem _ hu =>
    obtain ⟨s, hs, rfl⟩ := hu
    obtain ⟨q0, -, hsp⟩ := @exists_liftOld_of_newCount_eq_zero (Fin n₂) Q₂.Hom (DrinArrow T)
      (drinQuiver T) (drinCls T) _ _ _ (Nat.le_zero.mp hs)
    rw [sStep_single, sStepOnIdx]
    split
    · rfl
    · rename_i h'; rw [hsp] at h'; cases h'

private lemma sStep_eq_zero
    (Y : DifferentialGradedModule.{0, 0, 0} (shuffleS D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf))
    (δ : (shuffleS D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf).A →ₗ[R] Y.M) {K : ℕ}
    (hδ0 : ∀ x ∈ sCountSpan D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf K, δ x = 0)
    {x : (shuffleS D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf).A}
    (hx : x ∈ sCountSpan D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf K) :
    sStep D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf Y δ x = 0 := by
  induction hx using Submodule.span_induction with
  | zero => exact map_zero _
  | add _ _ _ _ h1 h2 => rw [map_add, h1, h2, add_zero]
  | smul _ _ _ h1 => rw [map_smul, h1, smul_zero]
  | mem _ hu =>
    obtain ⟨s, hs, rfl⟩ := hu
    rw [sStep_single, sStepOnIdx]
    split
    · rfl
    · rename_i c d pre g post hsp
      have hpos := @newCount_pos_of_splitPath_inr (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T)
        (drinCls T) _ _ _ _ hsp
      dsimp only at hpos
      dsimp only
      rw [Finset.sum_eq_zero fun r _ ↦ ?_, smul_zero]
      have hgen1 : shGen D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf g.k g.a r ∈
          sCountSpan D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf 1 := by
        rw [shGen_eq_embed]
        refine embedShuffle2_mem_sCountSpan _ _ _ _ _ _ _ _ _ ?_
        unfold drinGen; rw [@ofArrow_eq_ofPath R (Fin n₂) _ (drinQuiver T)]
        refine @ofPath_mem_countSpan R _ n₂ (drinQuiver T) Q₂.Hom (DrinArrow T) (drinCls T) 1 _ _ _ ?_
        change @newCount (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T) _ _
          (@Quiver.Path.cons (Fin n₂) (drinQuiver T) _ _ _ (@Quiver.Path.nil (Fin n₂) (drinQuiver T) _)
            (@newArrow (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T) _ _ ⟨g.k, g.a, r, rfl, rfl⟩)) ≤ 1
        rw [@newCount_cons_new (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T),
          @newCount_nil (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T)]
      rw [hδ0 _ (sCountSpan_mono _ _ _ _ _ _ _ _ (show @newCount (Fin n₂) Q₂.Hom (DrinArrow T)
          (drinQuiver T) (drinCls T) _ _ post + 1 ≤ K by omega)
        (sCountSpan_mul _ _ _ _ _ _ _ _ (sCountSpan_single _ _ _ _ _ _ _ _ _ _ le_rfl) hgen1)), smul_zero]

private lemma sStep_mem
    (Y : DifferentialGradedModule.{0, 0, 0} (shuffleS D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf))
    (δ : (shuffleS D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf).A →ₗ[R] Y.M)
    (hδm : ∀ m x, x ∈ (shuffleS D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf).grading m → δ x ∈ Y.grading m)
    {m : ℤ} {x : (shuffleS D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf).A}
    (hx : x ∈ (shuffleS D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf).grading m) :
    sStep D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf Y δ x ∈ Y.grading (m - 1) := by
  change x ∈ @shuffleGrading2 R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ (drinIsPin D₂ isPin₂ T) m at hx
  rw [@shuffleGrading2_eq_span R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ (drinIsPin D₂ isPin₂ T)] at hx
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
  | smul r _ _ h1 => rw [map_smul]; exact Submodule.smul_mem _ r h1
  | mem _ hu =>
    obtain ⟨s, hs, rfl⟩ := hu
    rw [sStep_single, sStepOnIdx]
    split
    · exact Submodule.zero_mem _
    · rename_i c d pre g post hsp
      have ha := (@assemble_splitPath (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T)
        _ _ s.1.2.2.2.2).symm.trans (by rw [hsp])
      dsimp only [assemble] at ha
      let k₂ := @pinCount n₂ (drinQuiver T) (drinIsPin D₂ isPin₂ T) d s.1.2.2.2.1 post
      let rP := splitAfterNPins isPin₁ ((splitAfterNTrue k₂ s.1.1).1.count false)
        s.1.2.1.2.2 (by rw [s.2.1]; exact splitAfterNTrue_count_false_le _ _)
      have hdp := congrArg (Quiver.Path.addWeight D₁.degree) rP.heq
      rw [Quiver.Path.addWeight_comp] at hdp
      have hdq := congrArg (@Quiver.Path.addWeight (Fin n₂) (drinQuiver T) ℤ _ (drinDegree T) _ _) ha
      rw [@Quiver.Path.addWeight_comp (Fin n₂) (drinQuiver T),
        @Quiver.Path.addWeight_comp (Fin n₂) (drinQuiver T)] at hdq
      have hdg : @Quiver.Path.addWeight (Fin n₂) (drinQuiver T) ℤ _ (drinDegree T) c d
          (@Quiver.Hom.toPath (Fin n₂) (drinQuiver T) _ _
            (@newArrow (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T) c d g)) =
          (T g.k).deg g.b - (T g.k).deg g.a - 1 := by
        change @Quiver.Path.addWeight (Fin n₂) (drinQuiver T) ℤ _ (drinDegree T) c d
          (@Quiver.Path.cons (Fin n₂) (drinQuiver T) _ _ _ (@Quiver.Path.nil (Fin n₂) (drinQuiver T) c) (Sum.inr g)) = _
        rw [@Quiver.Path.addWeight_cons (Fin n₂) (drinQuiver T),
          @Quiver.Path.addWeight_nil (Fin n₂) (drinQuiver T), zero_add]; rfl
      dsimp only
      refine Submodule.smul_of_tower_mem _ _ (Submodule.sum_mem _ fun r _ ↦ ?_)
      have hg1 : shGen D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf g.k g.a r ∈
          (shuffleS D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf).grading ((T g.k).deg r - (T g.k).deg g.a - 1) :=
        (@shuffleInclR2 R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ (drinIsPin D₂ isPin₂ T)
          hpf₁ (fun {_ _} e ↦ drinIsPinFree D₂ isPin₂ hpf₂ T hTpf e)).map_grading _ _ (drinGen_mem T g.k g.a r)
      have hg2 : shGen D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf g.k r g.b ∈
          (shuffleS D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf).grading ((T g.k).deg g.b - (T g.k).deg r - 1) :=
        (@shuffleInclR2 R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ (drinIsPin D₂ isPin₂ T)
          hpf₁ (fun {_ _} e ↦ drinIsPinFree D₂ isPin₂ hpf₂ T hTpf e)).map_grading _ _ (drinGen_mem T g.k r g.b)
      have hpc_g : @pinCount n₂ (drinQuiver T) (drinIsPin D₂ isPin₂ T) c d
          (@Quiver.Hom.toPath (Fin n₂) (drinQuiver T) _ _
            (@newArrow (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T) c d g)) = 0 := by
        change @pinCount n₂ (drinQuiver T) (drinIsPin D₂ isPin₂ T) c d
          (@Quiver.Path.cons (Fin n₂) (drinQuiver T) _ _ _ (@Quiver.Path.nil (Fin n₂) (drinQuiver T) c) (Sum.inr g)) = 0
        rw [@pinCount_cons n₂ (drinQuiver T), @pinCount_nil n₂ (drinQuiver T)]; rfl
      have hpc_sum := congrArg (@pinCount n₂ (drinQuiver T) (drinIsPin D₂ isPin₂ T) _ _) ha
      rw [@pinCount_comp n₂ (drinQuiver T), @pinCount_comp n₂ (drinQuiver T), hpc_g, add_zero] at hpc_sum
      have hk₂ : k₂ ≤ s.1.1.count true := by have hs2 := s.2.2; dsimp only [k₂] at hs2 hpc_sum ⊢; omega
      let uIdx : @ShuffleIdx2 n₁ n₂ Q₁ (drinQuiver T) isPin₁ (drinIsPin D₂ isPin₂ T) :=
        ⟨((splitAfterNTrue k₂ s.1.1).1, ⟨rP.mid, s.1.2.1.2.1, rP.head⟩, ⟨d, s.1.2.2.2.1, post⟩),
          rP.hpin, (splitAfterNTrue_count_true k₂ s.1.1 hk₂).symm⟩
      let vIdx : @ShuffleIdx2 n₁ n₂ Q₁ (drinQuiver T) isPin₁ (drinIsPin D₂ isPin₂ T) :=
        ⟨((splitAfterNTrue k₂ s.1.1).2, ⟨s.1.2.1.1, rP.mid, rP.tail⟩,
          ⟨s.1.2.2.1, c, @liftOld (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T) _ _ pre⟩),
          by rw [splitAfterNTrue_snd_count_false, rP.pinCount_tail, s.2.1],
          by rw [splitAfterNTrue_snd_count_true k₂ s.1.1 hk₂]; have hs2 := s.2.2; dsimp only [k₂] at hs2 hpc_sum ⊢; omega⟩
      let eU : (shuffleS D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf).A := Finsupp.single uIdx (1 : R)
      let eV : (shuffleS D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf).A := Finsupp.single vIdx (1 : R)
      have hu_m := hδm _ _ (SetLike.mul_mem_graded
        (@single_mem_shuffleGrading2 R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ (drinIsPin D₂ isPin₂ T) uIdx 1 : eU ∈ _) hg1)
      have hv_m := SetLike.mul_mem_graded hg2 (Submodule.smul_of_tower_mem _
        (((@Quiver.Path.addWeight (Fin n₂) (drinQuiver T) ℤ _ (drinDegree T) c s.1.2.2.2.1
          (@Quiver.Path.comp (Fin n₂) (drinQuiver T) _ _ _
            (@Quiver.Hom.toPath (Fin n₂) (drinQuiver T) _ _
              (@newArrow (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T) c d g)) post) *
          rP.tail.addWeight D₁.degree).negOnePow : ℤ))
        (@single_mem_shuffleGrading2 R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ (drinIsPin D₂ isPin₂ T) vIdx 1 : eV ∈ _))
      have hsm := Y.smul_mem
        (@shuffleDeg2 R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ (drinIsPin D₂ isPin₂ T) uIdx +
          ((T g.k).deg r - (T g.k).deg g.a - 1))
        (((T g.k).deg g.b - (T g.k).deg r - 1) +
          @shuffleDeg2 R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ (drinIsPin D₂ isPin₂ T) vIdx)
        _ _ hu_m hv_m
      have hdeg_eq : (@shuffleDeg2 R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ (drinIsPin D₂ isPin₂ T) uIdx +
          ((T g.k).deg r - (T g.k).deg g.a - 1)) +
          (((T g.k).deg g.b - (T g.k).deg r - 1) +
            @shuffleDeg2 R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ (drinIsPin D₂ isPin₂ T) vIdx) = m - 1 := by
        change (rP.head.addWeight D₁.degree +
            @Quiver.Path.addWeight (Fin n₂) (drinQuiver T) ℤ _ (drinDegree T) _ _ post +
            ((T g.k).deg r - (T g.k).deg g.a - 1)) +
          (((T g.k).deg g.b - (T g.k).deg r - 1) +
            (rP.tail.addWeight D₁.degree +
              @Quiver.Path.addWeight (Fin n₂) (drinQuiver T) ℤ _ (drinDegree T) _ _
                (@liftOld (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T) _ _ pre))) = m - 1
        change s.1.2.1.2.2.addWeight D₁.degree +
          @Quiver.Path.addWeight (Fin n₂) (drinQuiver T) ℤ _ (drinDegree T) _ _ s.1.2.2.2.2 = m at hs
        rw [hdg] at hdq
        change _ = m - 1
        rw [← hs, ← hdp, hdq]; ring
      exact Y.mem_grading_congr hdeg_eq hsm

/-- Evaluating `sStep` on `u * shGen k a b * v` when `u` is a pure head (`splitAfterNTrue` and
`splitAfterNPins` are both the identity on `u`) and `v` is any single old basis element. -/
private lemma sStep_on_head
    (Y : DifferentialGradedModule.{0, 0, 0} (shuffleS D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf))
    (δ : (shuffleS D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf).A →ₗ[R] Y.M)
    (hδr : ∀ x c, c ∈ sCountSpan D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf 0 → δ (x * c) = op c • δ x)
    (k : ι) (a b : Fin (T k).size)
    (uIdx : @ShuffleIdx2 n₁ n₂ Q₁ (drinQuiver T) isPin₁ (drinIsPin D₂ isPin₂ T))
    (hu_w : splitAfterNTrue (uIdx.1.1.count true) uIdx.1.1 = (uIdx.1.1, []))
    (hu_p : (⟨(splitAfterNPins isPin₁ (uIdx.1.1.count false) uIdx.1.2.1.2.2 (le_of_eq uIdx.2.1.symm)).mid,
        uIdx.1.2.1.2.1,
        (splitAfterNPins isPin₁ (uIdx.1.1.count false) uIdx.1.2.1.2.2 (le_of_eq uIdx.2.1.symm)).head⟩ :
        TauCeti.Quiver.TotalPath (Fin n₁)) = uIdx.1.2.1 ∧
      (⟨uIdx.1.2.1.1,
        (splitAfterNPins isPin₁ (uIdx.1.1.count false) uIdx.1.2.1.2.2 (le_of_eq uIdx.2.1.symm)).mid,
        (splitAfterNPins isPin₁ (uIdx.1.1.count false) uIdx.1.2.1.2.2 (le_of_eq uIdx.2.1.symm)).tail⟩ :
        TauCeti.Quiver.TotalPath (Fin n₁)) = ⟨uIdx.1.2.1.1, uIdx.1.2.1.1, .nil⟩)
    (vIdx : @ShuffleIdx2 n₁ n₂ Q₁ (drinQuiver T) isPin₁ (drinIsPin D₂ isPin₂ T))
    (hv_old : @newCount (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T) _ _ vIdx.1.2.2.2.2 = 0) :
    let u : (shuffleS D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf).A := Finsupp.single uIdx 1
    let v : (shuffleS D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf).A := Finsupp.single vIdx 1
    let m : ℤ := @shuffleDeg2 R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ (drinIsPin D₂ isPin₂ T) uIdx
    sStep D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf Y δ (u * shGen D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf k a b * v) =
      (-((m.negOnePow : ℤ) * dSign D₂ (T k) a)) •
        ∑ r : Fin (T k).size,
          op (shGen D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf k r b * v) •
            δ (u * shGen D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf k a r) := by
  let S := shuffleS D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf
  rcases uIdx with ⟨⟨w₁, ⟨i₁, j₁, p₁⟩, ⟨d₁, e₁, post⟩⟩, hp₁, hq₁⟩
  rcases vIdx with ⟨⟨w₂, ⟨i₂, j₂, p₂⟩, ⟨c₂, d₂, q₂⟩⟩, hp₂, hq₂⟩
  obtain ⟨pre, rfl, -⟩ := @exists_liftOld_of_newCount_eq_zero (Fin n₂) Q₂.Hom (DrinArrow T)
    (drinQuiver T) (drinCls T) c₂ d₂ q₂ hv_old
  let uIdx0 : @ShuffleIdx2 n₁ n₂ Q₁ (drinQuiver T) isPin₁ (drinIsPin D₂ isPin₂ T) :=
    ⟨(w₁, ⟨i₁, j₁, p₁⟩, ⟨d₁, e₁, post⟩), hp₁, hq₁⟩
  let vIdx0 : @ShuffleIdx2 n₁ n₂ Q₁ (drinQuiver T) isPin₁ (drinIsPin D₂ isPin₂ T) :=
    ⟨(w₂, ⟨i₂, j₂, p₂⟩, ⟨c₂, d₂, @liftOld (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T) _ _ pre⟩), hp₂, hq₂⟩
  let u : S.A := Finsupp.single uIdx0 1
  let v : S.A := Finsupp.single vIdx0 1
  dsimp only at hu_w hp₁ hq₁ hp₂ hq₂ ⊢
  by_cases h1 : (T k).v a = d₁
  · subst h1
    by_cases h2 : d₂ = (T k).v b
    · subst h2
      by_cases h3 : j₂ = i₁
      · subst h3
        let g : DrinArrow T ((T k).v b) ((T k).v a) := ⟨k, a, b, rfl, rfl⟩
        let qpost := @Quiver.Path.comp (Fin n₂) (drinQuiver T) _ _ _
          (@Quiver.Hom.toPath (Fin n₂) (drinQuiver T) _ _
            (@newArrow (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T) _ _ g)) post
        let qfull := @Quiver.Path.comp (Fin n₂) (drinQuiver T) _ _ _
          (@liftOld (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T) _ _ pre) qpost
        have hpc_g : @pinCount n₂ (drinQuiver T) (drinIsPin D₂ isPin₂ T) _ _
            (@Quiver.Hom.toPath (Fin n₂) (drinQuiver T) _ _
              (@newArrow (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T) _ _ g)) = 0 := by
          change @pinCount n₂ (drinQuiver T) (drinIsPin D₂ isPin₂ T) _ _
            (@Quiver.Path.cons (Fin n₂) (drinQuiver T) _ _ _ (@Quiver.Path.nil (Fin n₂) (drinQuiver T) _) (Sum.inr g)) = 0
          rw [@pinCount_cons n₂ (drinQuiver T), @pinCount_nil n₂ (drinQuiver T)]; rfl
        have hpc_qp : @pinCount n₂ (drinQuiver T) (drinIsPin D₂ isPin₂ T) _ _ qpost = w₁.count true := by
          dsimp only [qpost]; rw [@pinCount_comp n₂ (drinQuiver T), hpc_g, add_zero]; exact hq₁
        let sIdx : @ShuffleIdx2 n₁ n₂ Q₁ (drinQuiver T) isPin₁ (drinIsPin D₂ isPin₂ T) :=
          ⟨(w₁ ++ w₂, ⟨i₂, j₁, p₂.comp p₁⟩,
            (⟨c₂, e₁, qfull⟩ : @TauCeti.Quiver.TotalPath (Fin n₂) (drinQuiver T))),
            by rw [pinCount_comp, List.count_append, hp₁, hp₂],
            by dsimp only [qfull]; rw [@pinCount_comp n₂ (drinQuiver T), List.count_append, hpc_qp, hq₂]⟩
        let dpost : ℤ := @Quiver.Path.addWeight (Fin n₂) (drinQuiver T) ℤ _ (drinDegree T) _ _ qpost
        have hprod : u * shGen D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf k a b * v =
            ((dpost * p₂.addWeight D₁.degree).negOnePow : ℤ) • (Finsupp.single sIdx (1 : R) : S.A) := by
          have hug : u * shGen D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf k a b =
              @embedShuffle2 R _ n₁ n₂ Q₁ (drinQuiver T) _ _ w₁ (ofPath ⟨j₂, j₁, p₁⟩)
                (@ofPath R (Fin n₂) _ (drinQuiver T) ⟨(T k).v a, e₁, post⟩ * drinGen T k a b) :=
            sSingle_mul_shGen D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf _ k a b
          have hqg : @ofPath R (Fin n₂) _ (drinQuiver T) ⟨(T k).v a, e₁, post⟩ * drinGen T k a b =
              @ofPath R (Fin n₂) _ (drinQuiver T) ⟨(T k).v b, e₁, qpost⟩ := by
            unfold drinGen; rw [@ofArrow_eq_ofPath R (Fin n₂) _ (drinQuiver T),
              @ofPath_mul_ofPath_of_comp R (Fin n₂) _ (drinQuiver T)]; rfl
          rw [hqg] at hug
          change @shuffleMulBil2 R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ (drinIsPin D₂ isPin₂ T)
            (u * shGen D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf k a b) (Finsupp.single _ 1) = _
          rw [hug, ← @embedShuffle2_single R _ n₁ n₂ Q₁ (drinQuiver T) _ _
              (⟨(w₂, ⟨i₂, j₂, p₂⟩, ⟨c₂, (T k).v b, @liftOld (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T) _ _ pre⟩), hp₂, hq₂⟩ :
                @ShuffleIdx2 n₁ n₂ Q₁ (drinQuiver T) isPin₁ (drinIsPin D₂ isPin₂ T)),
            @shuffleMulBil2_embed R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ (drinIsPin D₂ isPin₂ T)
              _ _ _ _ _ _ dpost (p₂.addWeight D₁.degree)
              (HasPinCount.ofPath _ hp₁) (@HasPinCount.ofPath n₂ (drinQuiver T) R _ _ _ _ hpc_qp)
              (HasPinCount.ofPath _ hp₂) (@HasPinCount.ofPath n₂ (drinQuiver T) R _ _ _ _ hq₂)
              (@ofPath_mem_gradeBy R _ (Fin n₂) (drinQuiver T) ℤ _ (drinDegree T) ⟨(T k).v b, e₁, qpost⟩)
              (ofPath_mem_gradeBy (k := R) D₁.degree ⟨i₂, j₂, p₂⟩),
            ofPath_mul_ofPath_of_comp, @ofPath_mul_ofPath_of_comp R (Fin n₂) _ (drinQuiver T)]
          congr 1
          exact @embedShuffle2_ofPath R _ n₁ n₂ Q₁ (drinQuiver T) _ _ (w₁ ++ w₂) _ _ sIdx.2
        rw [hprod, map_zsmul, sStep_single, sStepOnIdx]
        have hsp : @splitPath (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T) c₂ e₁ qfull =
            .inr (@FirstNew.mk _ _ _ (drinQuiver T) _ _ ((T k).v b) ((T k).v a) pre g post) :=
          @splitPath_assemble_inr (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T) _ _ _ _ pre g post
        split
        · rename_i h'; rw [hsp] at h'; cases h'
        · rename_i c' d' pre' g' post' h'
          rw [hsp] at h'; cases h'
          have hw_split : splitAfterNTrue (@pinCount n₂ (drinQuiver T) (drinIsPin D₂ isPin₂ T) _ _ post) (w₁ ++ w₂) =
              (w₁, w₂) := by
            rw [hq₁, splitAfterNTrue_append_right _ _ _ le_rfl, hu_w, List.nil_append]
          have hwH : (splitAfterNTrue (@pinCount n₂ (drinQuiver T) (drinIsPin D₂ isPin₂ T) _ _ post) (w₁ ++ w₂)).1 = w₁ := by
            rw [hw_split]
          have hwT : (splitAfterNTrue (@pinCount n₂ (drinQuiver T) (drinIsPin D₂ isPin₂ T) _ _ post) (w₁ ++ w₂)).2 = w₂ := by
            rw [hw_split]
          have hP : ∀ (k' : ℕ) (hk' : k' = w₁.count false) (h : k' ≤ pinCount isPin₁ (p₂.comp p₁)),
              (⟨(splitAfterNPins isPin₁ k' (p₂.comp p₁) h).mid, j₁,
                (splitAfterNPins isPin₁ k' (p₂.comp p₁) h).head⟩ : TauCeti.Quiver.TotalPath (Fin n₁)) = ⟨j₂, j₁, p₁⟩ ∧
              (⟨i₂, (splitAfterNPins isPin₁ k' (p₂.comp p₁) h).mid,
                (splitAfterNPins isPin₁ k' (p₂.comp p₁) h).tail⟩ : TauCeti.Quiver.TotalPath (Fin n₁)) = ⟨i₂, j₂, p₂⟩ := by
            rintro _ rfl h
            have hcr := splitAfterNPins_comp_right isPin₁ (w₁.count false) p₂ p₁ (le_of_eq hp₁.symm) h
            have hcomp : ∀ {x : Fin n₁} (pt : Quiver.Path j₂ x),
                (⟨j₂, x, pt⟩ : TauCeti.Quiver.TotalPath (Fin n₁)) = ⟨j₂, j₂, .nil⟩ →
                (⟨i₂, x, p₂.comp pt⟩ : TauCeti.Quiver.TotalPath (Fin n₁)) = ⟨i₂, j₂, p₂⟩ := by
              intro x pt hpt; cases hpt; rfl
            exact ⟨hcr.1.trans hu_p.1, hcr.2.trans (hcomp _ hu_p.2)⟩
          set k₂' := @pinCount n₂ (drinQuiver T) (drinIsPin D₂ isPin₂ T) _ _ post
          set rP' := splitAfterNPins isPin₁ ((splitAfterNTrue k₂' (w₁ ++ w₂)).1.count false)
            (p₂.comp p₁) (by rw [sIdx.2.1]; exact splitAfterNTrue_count_false_le _ _)
          obtain ⟨hPH, hPT⟩ := hP _ (congrArg (List.count false) hwH) _
          have hu_eq : ∀ (hpa : pinCount isPin₁ rP'.head = (splitAfterNTrue k₂' (w₁ ++ w₂)).1.count false)
              (hqa : @pinCount n₂ (drinQuiver T) (drinIsPin D₂ isPin₂ T) _ _ post = (splitAfterNTrue k₂' (w₁ ++ w₂)).1.count true),
              (⟨((splitAfterNTrue k₂' (w₁ ++ w₂)).1, ⟨rP'.mid, j₁, rP'.head⟩, ⟨(T k).v a, e₁, post⟩), hpa, hqa⟩ :
                @ShuffleIdx2 n₁ n₂ Q₁ (drinQuiver T) isPin₁ (drinIsPin D₂ isPin₂ T)) =
              ⟨(w₁, ⟨j₂, j₁, p₁⟩, ⟨(T k).v a, e₁, post⟩), hp₁, hq₁⟩ := fun _ _ ↦
            Subtype.ext (Prod.ext hwH (Prod.ext hPH rfl))
          have hv_eq : ∀ (hpa : pinCount isPin₁ rP'.tail = (splitAfterNTrue k₂' (w₁ ++ w₂)).2.count false)
              (hqa : @pinCount n₂ (drinQuiver T) (drinIsPin D₂ isPin₂ T) _ _
                  (@liftOld (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T) _ _ pre) =
                  (splitAfterNTrue k₂' (w₁ ++ w₂)).2.count true),
              (⟨((splitAfterNTrue k₂' (w₁ ++ w₂)).2, ⟨i₂, rP'.mid, rP'.tail⟩,
                ⟨c₂, (T k).v b, @liftOld (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T) _ _ pre⟩), hpa, hqa⟩ :
                @ShuffleIdx2 n₁ n₂ Q₁ (drinQuiver T) isPin₁ (drinIsPin D₂ isPin₂ T)) =
              ⟨(w₂, ⟨i₂, j₂, p₂⟩,
                ⟨c₂, (T k).v b, @liftOld (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T) _ _ pre⟩), hp₂, hq₂⟩ := fun _ _ ↦
            Subtype.ext (Prod.ext hwT (Prod.ext hPT rfl))
          have hdm : rP'.head.addWeight D₁.degree = p₁.addWeight D₁.degree :=
            congrArg (fun x : TauCeti.Quiver.TotalPath (Fin n₁) ↦ x.2.2.addWeight D₁.degree) hPH
          have hdt : rP'.tail.addWeight D₁.degree = p₂.addWeight D₁.degree :=
            congrArg (fun x : TauCeti.Quiver.TotalPath (Fin n₁) ↦ x.2.2.addWeight D₁.degree) hPT
          dsimp only [shuffleDeg2]
          have hk₂'_le : k₂' ≤ (w₁ ++ w₂).count true := by
            rw [List.count_append, show k₂' = w₁.count true from hq₁]; omega
          rw [hu_eq rP'.hpin (splitAfterNTrue_count_true k₂' (w₁ ++ w₂) hk₂'_le).symm,
            hv_eq (by rw [splitAfterNTrue_snd_count_false, rP'.pinCount_tail, sIdx.2.1])
              (by rw [splitAfterNTrue_snd_count_true k₂' (w₁ ++ w₂) hk₂'_le, List.count_append, hq₂,
                    show k₂' = w₁.count true from hq₁]; omega),
            hdm, hdt, smul_comm ((dpost * p₂.addWeight D₁.degree).negOnePow : ℤ),
            Finset.smul_sum]
          congr 1
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [mul_smul_comm, show op (((dpost * p₂.addWeight D₁.degree).negOnePow : ℤ) • _) =
              ((dpost * p₂.addWeight D₁.degree).negOnePow : ℤ) • op _ from rfl,
            smul_assoc, sgn_smul_smul']
      · have hprod0 : u * shGen D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf k a b * v = 0 := by
          have hug := sSingle_mul_shGen D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf
            ⟨(w₁, ⟨i₁, j₁, p₁⟩, ⟨(T k).v a, e₁, post⟩), hp₁, hq₁⟩ k a b
          have hpc_g : @HasPinCount n₂ (drinQuiver T) R _ (drinIsPin D₂ isPin₂ T) (w₁.count true)
              (@ofPath R (Fin n₂) _ (drinQuiver T) ⟨(T k).v a, e₁, post⟩ * drinGen T k a b) := by
            simpa using @HasPinCount.mul n₂ (drinQuiver T) R _ (drinIsPin D₂ isPin₂ T) (w₁.count true) 0 _ _
              (@HasPinCount.ofPath n₂ (drinQuiver T) R _ (drinIsPin D₂ isPin₂ T) (w₁.count true)
                ⟨(T k).v a, e₁, post⟩ hq₁)
              (@HasPinCount.ofArrow_false n₂ (drinQuiver T) R _ (drinIsPin D₂ isPin₂ T) _ _ (drinArrow T k a b) rfl)
          have hmg : @ofPath R (Fin n₂) _ (drinQuiver T) ⟨(T k).v a, e₁, post⟩ * drinGen T k a b ∈
              @gradeBy R _ (Fin n₂) (drinQuiver T) ℤ _ (drinDegree T) _ :=
            SetLike.mul_mem_graded (@ofPath_mem_gradeBy R _ (Fin n₂) (drinQuiver T) ℤ _ (drinDegree T) _)
              (drinGen_mem T k a b)
          change @shuffleMulBil2 R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ (drinIsPin D₂ isPin₂ T)
            (u * shGen D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf k a b) (Finsupp.single vIdx0 1) = 0
          rw [hug, ← @embedShuffle2_single R _ n₁ n₂ Q₁ (drinQuiver T) _ _ vIdx0]
          dsimp only [vIdx0]
          rw [@shuffleMulBil2_embed R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ (drinIsPin D₂ isPin₂ T)
              _ _ _ _ _ _ _ (p₂.addWeight D₁.degree)
              (HasPinCount.ofPath _ hp₁) hpc_g
              (HasPinCount.ofPath _ hp₂) (@HasPinCount.ofPath n₂ (drinQuiver T) R _ _ _ _ hq₂)
              hmg (ofPath_mem_gradeBy (k := R) D₁.degree ⟨i₂, j₂, p₂⟩),
            ofPath_mul_ofPath_of_not_composable (k := R) (x := ⟨i₁, j₁, p₁⟩) (y := ⟨i₂, j₂, p₂⟩) h3,
            map_zero, LinearMap.zero_apply, smul_zero]
        let iL := (@shuffleInclL2 R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ (drinIsPin D₂ isPin₂ T)
          hpf₁ (fun {_ _} e ↦ drinIsPinFree D₂ isPin₂ hpf₂ T hTpf e)).toAlgebraHom
        let eL : S.A := iL (vertexIdempotent R j₂)
        have heL_mem : eL ∈ sCountSpan D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf 0 := by
          have heq : (shuffleDrinRHom D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf).toAlgebraHom
              ((shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom (vertexIdempotent R j₂)) = eL :=
            congrArg (fun f : D₁.algebra.Hom S ↦ f.toAlgebraHom (vertexIdempotent R j₂))
              (shuffleDrinRHom_comp_inclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf)
          rw [← heq]
          exact φ_mem_sCountSpan_zero D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf _
        have heL_v : eL * v = v := by
          change @shuffleMulBil2 R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ (drinIsPin D₂ isPin₂ T)
            eL (Finsupp.single vIdx0 1) = Finsupp.single vIdx0 1
          rw [show eL = @embedShuffle2 R _ n₁ n₂ Q₁ (drinQuiver T) _ _ [] (vertexIdempotent R j₂) 1 by
              simpa using @shuffleInclL2_of_hasPinCount R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T)
                isPin₁ (drinIsPin D₂ isPin₂ T) hpf₁ (fun {_ _} e ↦ drinIsPinFree D₂ isPin₂ hpf₂ T hTpf e)
                0 (vertexIdempotent R j₂) (HasPinCount.vertexIdempotent isPin₁ j₂),
            ← @embedShuffle2_single R _ n₁ n₂ Q₁ (drinQuiver T) _ _ vIdx0]
          dsimp only [vIdx0]
          rw [@shuffleMulBil2_embed R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ (drinIsPin D₂ isPin₂ T)
              _ _ _ _ _ _ 0 (p₂.addWeight D₁.degree)
              (by simpa using HasPinCount.vertexIdempotent (R := R) isPin₁ j₂)
              (by simpa using @HasPinCount.one n₂ (drinQuiver T) R _ (drinIsPin D₂ isPin₂ T))
              (HasPinCount.ofPath _ hp₂) (@HasPinCount.ofPath n₂ (drinQuiver T) R _ _ _ _ hq₂)
              (SetLike.one_mem_graded _) (ofPath_mem_gradeBy (k := R) D₁.degree ⟨i₂, j₂, p₂⟩),
            show (vertexIdempotent R j₂ : pathAlgebra R (Fin n₁)) * ofPath ⟨i₂, j₂, p₂⟩ = ofPath ⟨i₂, j₂, p₂⟩ from by
              rw [vertexIdempotent_eq_ofPath, ofPath_mul_ofPath_of_comp]; rfl, one_mul]
          simpa [vIdx0] using @embedShuffle2_single R _ n₁ n₂ Q₁ (drinQuiver T) _ _ vIdx0
        have hu_eL : u * eL = 0 := by
          change @shuffleMulBil2 R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ (drinIsPin D₂ isPin₂ T)
            (Finsupp.single uIdx0 1) eL = 0
          rw [show eL = @embedShuffle2 R _ n₁ n₂ Q₁ (drinQuiver T) _ _ [] (vertexIdempotent R j₂) 1 by
              simpa using @shuffleInclL2_of_hasPinCount R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T)
                isPin₁ (drinIsPin D₂ isPin₂ T) hpf₁ (fun {_ _} e ↦ drinIsPinFree D₂ isPin₂ hpf₂ T hTpf e)
                0 (vertexIdempotent R j₂) (HasPinCount.vertexIdempotent isPin₁ j₂),
            ← @embedShuffle2_single R _ n₁ n₂ Q₁ (drinQuiver T) _ _ uIdx0]
          dsimp only [uIdx0]
          rw [@shuffleMulBil2_embed R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ (drinIsPin D₂ isPin₂ T)
              _ _ _ _ _ _ _ 0
              (HasPinCount.ofPath _ hp₁) (@HasPinCount.ofPath n₂ (drinQuiver T) R _ _ _ _ hq₁)
              (by simpa using HasPinCount.vertexIdempotent (R := R) isPin₁ j₂)
              (by simpa using @HasPinCount.one n₂ (drinQuiver T) R _ (drinIsPin D₂ isPin₂ T))
              (@ofPath_mem_gradeBy R _ (Fin n₂) (drinQuiver T) ℤ _ (drinDegree T) _)
              (vertexIdempotent_mem_gradeBy_zero D₁.degree j₂),
            show (ofPath ⟨i₁, j₁, p₁⟩ : pathAlgebra R (Fin n₁)) * vertexIdempotent R j₂ = 0 from by
              rw [vertexIdempotent_eq_ofPath]; exact ofPath_mul_ofPath_of_not_composable h3,
            map_zero, LinearMap.zero_apply, smul_zero]
        have hcomm_eL : ∀ x y, shGen D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf k x y * eL =
            eL * shGen D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf k x y := fun x y ↦ by
          have h := @shuffleInclL2_comm_R2 R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁
            (drinIsPin D₂ isPin₂ T) hpf₁ (fun {_ _} e ↦ drinIsPinFree D₂ isPin₂ hpf₂ T hTpf e)
            0 _ (vertexIdempotent R j₂) (drinGen T k x y)
            (vertexIdempotent_mem_gradeBy_zero D₁.degree j₂) (drinGen_mem T k x y)
            (Or.inl (HasPinCount.vertexIdempotent isPin₁ j₂))
          simpa [eL, iL, shGen] using h
        rw [hprod0, map_zero, Finset.sum_eq_zero, smul_zero]
        intro r _
        change op (shGen D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf k r b * v) •
          δ (u * shGen D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf k a r) = 0
        conv_lhs => rw [← heL_v]
        rw [← mul_assoc, hcomm_eL r b, mul_assoc, op_mul, mul_smul, ← hδr _ _ heL_mem,
          mul_assoc, hcomm_eL a r, ← mul_assoc, hu_eL, zero_mul, map_zero, smul_zero]
    · have hz : ∀ r, shGen D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf k r b * v = 0 := fun r ↦ by
        rw [shGen_mul_sSingle]; unfold drinGen
        rw [@ofArrow_eq_ofPath R (Fin n₂) _ (drinQuiver T),
          @ofPath_mul_ofPath_of_not_composable R (Fin n₂) _ (drinQuiver T) _ _ h2, map_zero, smul_zero]
      change sStep D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf Y δ
          (u * shGen D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf k a b * v) =
        _ • ∑ r, op (shGen D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf k r b * v) •
          δ (u * shGen D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf k a r)
      rw [mul_assoc, hz a, mul_zero, map_zero,
        Finset.sum_eq_zero fun r _ ↦ by rw [hz r, op_zero, zero_smul], smul_zero]
  · have hz : ∀ r, u * shGen D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf k a r = 0 := fun r ↦ by
      rw [sSingle_mul_shGen]; unfold drinGen
      rw [@ofArrow_eq_ofPath R (Fin n₂) _ (drinQuiver T),
        @ofPath_mul_ofPath_of_not_composable R (Fin n₂) _ (drinQuiver T) _ _ h1, map_zero]
    change sStep D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf Y δ
        (u * shGen D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf k a b * v) =
      _ • ∑ r, op (shGen D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf k r b * v) •
        δ (u * shGen D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf k a r)
    rw [hz b, zero_mul, map_zero,
      Finset.sum_eq_zero fun r _ ↦ by rw [hz r, map_zero, smul_zero], smul_zero]

private lemma sStep_mul_gen_mul_old
    (Y : DifferentialGradedModule.{0, 0, 0} (shuffleS D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf))
    (δ : (shuffleS D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf).A →ₗ[R] Y.M)
    (hδr : ∀ x c, c ∈ sCountSpan D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf 0 → δ (x * c) = op c • δ x)
    (k : ι) (a b : Fin (T k).size) {m : ℤ}
    {u v : (shuffleS D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf).A}
    (hu : u ∈ (shuffleS D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf).grading m)
    (hv : v ∈ sCountSpan D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf 0) :
    sStep D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf Y δ
        (u * shGen D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf k a b * v) =
      (-((m.negOnePow : ℤ) * dSign D₂ (T k) a)) •
        ∑ r : Fin (T k).size,
          op (shGen D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf k r b * v) •
            δ (u * shGen D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf k a r) := by
  let S := shuffleS D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf
  have hhead : ∀ (uIdx : @ShuffleIdx2 n₁ n₂ Q₁ (drinQuiver T) isPin₁ (drinIsPin D₂ isPin₂ T))
      (_ : splitAfterNTrue (uIdx.1.1.count true) uIdx.1.1 = (uIdx.1.1, []))
      (_ : (⟨(splitAfterNPins isPin₁ (uIdx.1.1.count false) uIdx.1.2.1.2.2 (le_of_eq uIdx.2.1.symm)).mid,
          uIdx.1.2.1.2.1,
          (splitAfterNPins isPin₁ (uIdx.1.1.count false) uIdx.1.2.1.2.2 (le_of_eq uIdx.2.1.symm)).head⟩ :
          TauCeti.Quiver.TotalPath (Fin n₁)) = uIdx.1.2.1 ∧
        (⟨uIdx.1.2.1.1,
          (splitAfterNPins isPin₁ (uIdx.1.1.count false) uIdx.1.2.1.2.2 (le_of_eq uIdx.2.1.symm)).mid,
          (splitAfterNPins isPin₁ (uIdx.1.1.count false) uIdx.1.2.1.2.2 (le_of_eq uIdx.2.1.symm)).tail⟩ :
          TauCeti.Quiver.TotalPath (Fin n₁)) = ⟨uIdx.1.2.1.1, uIdx.1.2.1.1, .nil⟩)
      (v' : S.A) (_ : v' ∈ sCountSpan D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf 0),
      let u0 : S.A := Finsupp.single uIdx 1
      let m0 : ℤ := @shuffleDeg2 R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ (drinIsPin D₂ isPin₂ T) uIdx
      sStep D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf Y δ
          (u0 * shGen D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf k a b * v') =
        (-((m0.negOnePow : ℤ) * dSign D₂ (T k) a)) •
          ∑ r : Fin (T k).size,
            op (shGen D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf k r b * v') •
              δ (u0 * shGen D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf k a r) := by
    intro uIdx hu_w hu_p v' hv'
    dsimp only
    induction hv' using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ h1 h2 =>
      simp only [mul_add, map_add, MulOpposite.op_add, add_smul, Finset.sum_add_distrib, smul_add]; rw [h1, h2]
    | smul rc _ _ h1 =>
      rw [mul_smul_comm, map_smul, h1, smul_comm rc, Finset.smul_sum]
      refine congrArg _ (Finset.sum_congr rfl fun r _ ↦ ?_)
      rw [mul_smul_comm, op_smul, smul_assoc]
    | mem _ hw =>
      obtain ⟨vIdx, hv0, rfl⟩ := hw
      exact sStep_on_head D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf Y δ hδr k a b uIdx hu_w hu_p vIdx (Nat.le_zero.mp hv0)
  change u ∈ @shuffleGrading2 R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ (drinIsPin D₂ isPin₂ T) m at hu
  rw [@shuffleGrading2_eq_span R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ (drinIsPin D₂ isPin₂ T)] at hu
  induction hu using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ h1 h2 =>
    simp only [add_mul, map_add, smul_add, Finset.sum_add_distrib]; rw [h1, h2]
  | smul rc _ _ h1 =>
    rw [smul_mul_assoc, smul_mul_assoc, map_smul, h1, smul_comm rc, Finset.smul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun r _ ↦ ?_)
    rw [smul_mul_assoc, map_smul, smul_comm rc]
  | mem _ hu0 =>
    obtain ⟨⟨⟨w, ⟨i₁, j₁, p⟩, q⟩, hp, hq⟩, hm, rfl⟩ := hu0
    set wH := (splitAfterNTrue (w.count true) w).1
    set wT := (splitAfterNTrue (w.count true) w).2
    have hwf : wH.count false ≤ pinCount isPin₁ p := by
      rw [hp]; exact splitAfterNTrue_count_false_le _ _
    set rP := splitAfterNPins isPin₁ (wH.count false) p hwf
    let uH : @ShuffleIdx2 n₁ n₂ Q₁ (drinQuiver T) isPin₁ (drinIsPin D₂ isPin₂ T) :=
      ⟨(wH, ⟨rP.mid, j₁, rP.head⟩, q), rP.hpin, hq.trans (splitAfterNTrue_count_true _ _ le_rfl).symm⟩
    have huH_w : splitAfterNTrue (wH.count true) wH = (wH, []) := by
      rw [splitAfterNTrue_count_true _ _ le_rfl]; exact splitAfterNTrue_idemp _ _ le_rfl
    have huH_p := splitAfterNPins_idemp isPin₁ (wH.count false) p hwf
    let iL := (@shuffleInclL2 R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ (drinIsPin D₂ isPin₂ T)
      hpf₁ (fun {_ _} e ↦ drinIsPinFree D₂ isPin₂ hpf₂ T hTpf e)).toAlgebraHom
    let pF : S.A := iL (ofPath ⟨i₁, rP.mid, rP.tail⟩)
    let dq : ℤ := @Quiver.Path.addWeight (Fin n₂) (drinQuiver T) ℤ _ (drinDegree T) _ _ q.2.2
    let dpF : ℤ := rP.tail.addWeight D₁.degree
    let mH : ℤ := rP.head.addWeight D₁.degree + dq
    let u0 : S.A := Finsupp.single ⟨(w, ⟨i₁, j₁, p⟩, q), hp, hq⟩ 1
    let uH0 : S.A := Finsupp.single uH 1
    have hu_fact : u0 = ((dq * dpF).negOnePow : ℤ) • (uH0 * pF) := by
      change Finsupp.single _ 1 = _ • @shuffleMulBil2 R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T)
        isPin₁ (drinIsPin D₂ isPin₂ T) (Finsupp.single uH 1) (iL (ofPath ⟨i₁, rP.mid, rP.tail⟩))
      rw [show iL (ofPath ⟨i₁, rP.mid, rP.tail⟩) =
          @embedShuffle2 R _ n₁ n₂ Q₁ (drinQuiver T) _ _ (List.replicate (pinCount isPin₁ rP.tail) false)
            (ofPath ⟨i₁, rP.mid, rP.tail⟩) 1 from
          @shuffleInclL2_ofPath R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ (drinIsPin D₂ isPin₂ T)
            hpf₁ (fun {_ _} e ↦ drinIsPinFree D₂ isPin₂ hpf₂ T hTpf e) ⟨i₁, rP.mid, rP.tail⟩,
        ← @embedShuffle2_single R _ n₁ n₂ Q₁ (drinQuiver T) _ _ uH,
        @shuffleMulBil2_embed R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ (drinIsPin D₂ isPin₂ T)
          _ _ _ _ _ _ dq dpF
          (HasPinCount.ofPath _ uH.2.1) (@HasPinCount.ofPath n₂ (drinQuiver T) R _ _ _ _ uH.2.2)
          (by simpa [List.count_replicate] using HasPinCount.ofPath (R := R) ⟨i₁, rP.mid, rP.tail⟩ rfl)
          (by simpa [List.count_replicate] using @HasPinCount.one n₂ (drinQuiver T) R _ _)
          (@ofPath_mem_gradeBy R _ (Fin n₂) (drinQuiver T) ℤ _ (drinDegree T) q)
          (ofPath_mem_gradeBy (k := R) D₁.degree ⟨i₁, rP.mid, rP.tail⟩),
        sgn_smul_smul', ← rP.ofPath_eq, mul_one]
      have hw_eq : wH ++ List.replicate (pinCount isPin₁ rP.tail) false = w := by
        have ht0 : wT.count true = 0 := by
          have := splitAfterNTrue_snd_count_true (w.count true) w le_rfl
          change wT.count true = w.count true - w.count true at this; omega
        have htf : wT.count false = pinCount isPin₁ rP.tail := by
          rw [splitAfterNTrue_snd_count_false, rP.pinCount_tail, hp]
        rw [← htf, ← replicate_false_of_count_true_zero wT ht0]
        exact splitAfterNTrue_append _ _
      dsimp only [uH]; rw [hw_eq]
      exact (@embedShuffle2_single R _ n₁ n₂ Q₁ (drinQuiver T) _ _ ⟨(w, ⟨i₁, j₁, p⟩, q), hp, hq⟩).symm
    have hpF_old : pF ∈ sCountSpan D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf 0 := by
      have heq : (shuffleDrinRHom D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf).toAlgebraHom
          ((shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom (ofPath ⟨i₁, rP.mid, rP.tail⟩)) = pF :=
        congrArg (fun f : D₁.algebra.Hom S ↦ f.toAlgebraHom (ofPath ⟨i₁, rP.mid, rP.tail⟩))
          (shuffleDrinRHom_comp_inclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf)
      rw [← heq]
      exact φ_mem_sCountSpan_zero D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf _
    have hcomm : ∀ x y, pF * shGen D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf k x y =
        ((dpF * ((T k).deg y - (T k).deg x - 1)).negOnePow : ℤ) •
          (shGen D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf k x y * pF) := fun x y ↦ by
      have h := @shuffleInclL2_comm_R2 R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁
        (drinIsPin D₂ isPin₂ T) hpf₁ (fun {_ _} e ↦ drinIsPinFree D₂ isPin₂ hpf₂ T hTpf e)
        dpF ((T k).deg y - (T k).deg x - 1) (ofPath ⟨i₁, rP.mid, rP.tail⟩) (drinGen T k x y)
        (ofPath_mem_gradeBy (k := R) D₁.degree ⟨i₁, rP.mid, rP.tail⟩) (drinGen_mem T k x y)
        (Or.inr (@HasPinCount.ofArrow_false n₂ (drinQuiver T) R _ _ _ _ (drinArrow T k x y) rfl))
      have h2 := congrArg (((dpF * ((T k).deg y - (T k).deg x - 1)).negOnePow : ℤ) • ·) h
      dsimp only at h2; rw [sgn_smul_smul'] at h2; exact h2.symm
    have hdm : mH + dpF = m := by
      have hdp := congrArg (Quiver.Path.addWeight D₁.degree) rP.heq
      rw [Quiver.Path.addWeight_comp] at hdp
      change p.addWeight D₁.degree + dq = m at hm
      dsimp only [mH, dpF]; linarith
    change sStep D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf Y δ
        (u0 * shGen D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf k a b * v) = _
    conv_lhs =>
      rw [hu_fact, smul_mul_assoc, smul_mul_assoc, mul_assoc uH0 pF, hcomm a b,
        mul_smul_comm, smul_mul_assoc, ← mul_assoc uH0, mul_assoc (uH0 * _)]
    rw [map_zsmul, map_zsmul, hhead uH huH_w huH_p (pF * v) (by simpa using sCountSpan_mul _ _ _ _ _ _ _ _ hpF_old hv)]
    have hterm : ∀ r : Fin (T k).size,
        ((dq * dpF).negOnePow : ℤ) • ((dpF * ((T k).deg b - (T k).deg a - 1)).negOnePow : ℤ) •
          (-((mH.negOnePow : ℤ) * dSign D₂ (T k) a)) •
            (op (shGen D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf k r b * (pF * v)) •
              δ (uH0 * shGen D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf k a r)) =
        (-((m.negOnePow : ℤ) * dSign D₂ (T k) a)) •
          (op (shGen D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf k r b * v) •
            δ (u0 * shGen D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf k a r)) := fun r ↦ by
      have hcomm_r := @shuffleInclL2_comm_R2 R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁
        (drinIsPin D₂ isPin₂ T) hpf₁ (fun {_ _} e ↦ drinIsPinFree D₂ isPin₂ hpf₂ T hTpf e)
        dpF ((T k).deg b - (T k).deg r - 1) (ofPath ⟨i₁, rP.mid, rP.tail⟩) (drinGen T k r b)
        (ofPath_mem_gradeBy (k := R) D₁.degree ⟨i₁, rP.mid, rP.tail⟩) (drinGen_mem T k r b)
        (Or.inr (@HasPinCount.ofArrow_false n₂ (drinQuiver T) R _ _ _ _ (drinArrow T k r b) rfl))
      have hcomm_r' : shGen D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf k r b * pF =
          ((dpF * ((T k).deg b - (T k).deg r - 1)).negOnePow : ℤ) •
            (pF * shGen D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf k r b) := hcomm_r
      rw [← mul_assoc _ pF v, hcomm_r', smul_mul_assoc, mul_assoc pF,
        show op (((dpF * ((T k).deg b - (T k).deg r - 1)).negOnePow : ℤ) • _) =
          ((dpF * ((T k).deg b - (T k).deg r - 1)).negOnePow : ℤ) • op _ from rfl,
        smul_assoc, op_mul, mul_smul, ← hδr _ _ hpF_old,
        show uH0 * shGen D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf k a r * pF =
          ((dpF * ((T k).deg r - (T k).deg a - 1)).negOnePow : ℤ) •
            (uH0 * pF * shGen D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf k a r) by
          rw [mul_assoc uH0, mul_assoc uH0 pF, hcomm a r, mul_smul_comm, sgn_smul_smul'],
        map_zsmul, smul_comm (op _),
        show u0 * shGen D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf k a r =
          ((dq * dpF).negOnePow : ℤ) • (uH0 * pF * shGen D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf k a r) by
          rw [hu_fact, smul_mul_assoc],
        map_zsmul, smul_comm (op _)]
      simp only [smul_smul]
      refine congrArg (· • _) ?_
      have hev : (((mH + dpF * ((T k).deg b - (T k).deg a - 1) +
          dpF * ((T k).deg b - (T k).deg r - 1) + dpF * ((T k).deg r - (T k).deg a - 1)).negOnePow : ℤ)) =
          (m.negOnePow : ℤ) := by
        refine sgn_eq_of_even_sub' ⟨dpF * ((T k).deg b - (T k).deg a - 2), ?_⟩
        rw [← hdm]; ring
      simp only [sgn_add'] at hev
      rw [← hev]; ring
    rw [Finset.smul_sum, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ hterm r

private lemma sStep_mul_old
    (Y : DifferentialGradedModule.{0, 0, 0} (shuffleS D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf))
    (δ : (shuffleS D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf).A →ₗ[R] Y.M)
    (hδr : ∀ x c, c ∈ sCountSpan D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf 0 → δ (x * c) = op c • δ x)
    (x : (shuffleS D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf).A)
    {c : (shuffleS D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf).A}
    (hc : c ∈ sCountSpan D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf 0) :
    sStep D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf Y δ (x * c) =
      op c • sStep D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf Y δ x := by
  let S := shuffleS D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf
  induction x using Finsupp.induction_linear with
  | zero =>
    rw [show (0 : @ShuffleIdx2 n₁ n₂ Q₁ (drinQuiver T) isPin₁ (drinIsPin D₂ isPin₂ T) →₀ R) = (0 : S.A) from rfl,
      zero_mul, map_zero, smul_zero]
  | add x1 x2 h1 h2 =>
    let a1 : S.A := x1; let a2 : S.A := x2
    change sStep _ _ _ _ _ _ _ _ _ _ ((a1 + a2) * c) = op c • sStep _ _ _ _ _ _ _ _ _ _ (a1 + a2)
    rw [add_mul, map_add, map_add, smul_add, h1, h2]
  | single s r =>
    rw [← Finsupp.smul_single_one s r]
    let eS : S.A := Finsupp.single s 1
    change sStep _ _ _ _ _ _ _ _ _ _ ((r • eS) * c) = op c • sStep _ _ _ _ _ _ _ _ _ _ (r • eS)
    rw [smul_mul_assoc, map_smul, map_smul, op_smul_rsmul']
    congr 1
    rcases hs : @splitPath (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T) _ _ s.1.2.2.2.2 with q0 | fb
    · have hs0 : eS ∈ sCountSpan D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf 0 := by
        refine sCountSpan_single _ _ _ _ _ _ _ _ 0 s (Nat.le_zero.mpr ?_)
        have ha := congrArg (@newCount (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T) _ _)
          ((@assemble_splitPath (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T) _ _ s.1.2.2.2.2).symm.trans
            (by rw [hs]))
        exact ha.trans (@newCount_liftOld (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T) _ _ q0)
      rw [sStep_eq_zero_of_old _ _ _ _ _ _ _ _ _ _ hs0, smul_zero,
        sStep_eq_zero_of_old _ _ _ _ _ _ _ _ _ _ (by simpa using sCountSpan_mul _ _ _ _ _ _ _ _ hs0 hc)]
    · rcases fb with ⟨v1, v2, pre, ⟨k, a, b, rfl, rfl⟩, post⟩
      have ha : @Quiver.Path.comp (Fin n₂) (drinQuiver T) _ _ _
          (@liftOld (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T) _ _ pre)
          (@Quiver.Path.comp (Fin n₂) (drinQuiver T) _ _ _
            (@Quiver.Hom.toPath (Fin n₂) (drinQuiver T) _ _ (drinArrow T k a b)) post) = s.1.2.2.2.2 := by
        have := @assemble_splitPath (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T) _ _ s.1.2.2.2.2
        rw [hs] at this; exact this
      have hpc_g : @pinCount n₂ (drinQuiver T) (drinIsPin D₂ isPin₂ T) _ _
          (@Quiver.Hom.toPath (Fin n₂) (drinQuiver T) _ _ (drinArrow T k a b)) = 0 := by
        change @pinCount n₂ (drinQuiver T) (drinIsPin D₂ isPin₂ T) _ _
          (@Quiver.Path.cons (Fin n₂) (drinQuiver T) _ _ _ (@Quiver.Path.nil (Fin n₂) (drinQuiver T) _)
            (drinArrow T k a b)) = 0
        rw [@pinCount_cons n₂ (drinQuiver T), @pinCount_nil n₂ (drinQuiver T)]; rfl
      have hpc_sum := congrArg (@pinCount n₂ (drinQuiver T) (drinIsPin D₂ isPin₂ T) _ _) ha
      rw [@pinCount_comp n₂ (drinQuiver T), @pinCount_comp n₂ (drinQuiver T), hpc_g, add_zero] at hpc_sum
      set k₂ := @pinCount n₂ (drinQuiver T) (drinIsPin D₂ isPin₂ T) _ _ post
      have hk₂ : k₂ ≤ s.1.1.count true := by have hs2 := s.2.2; dsimp only at hs2 hpc_sum; omega
      set wH := (splitAfterNTrue k₂ s.1.1).1
      set wT := (splitAfterNTrue k₂ s.1.1).2
      have hk₁ : wH.count false ≤ pinCount isPin₁ s.1.2.1.2.2 := by
        rw [s.2.1]; exact splitAfterNTrue_count_false_le _ _
      set rP := splitAfterNPins isPin₁ (wH.count false) s.1.2.1.2.2 hk₁
      let uIdx : @ShuffleIdx2 n₁ n₂ Q₁ (drinQuiver T) isPin₁ (drinIsPin D₂ isPin₂ T) :=
        ⟨(wH, ⟨rP.mid, s.1.2.1.2.1, rP.head⟩, ⟨(T k).v a, s.1.2.2.2.1, post⟩),
          rP.hpin, (splitAfterNTrue_count_true k₂ s.1.1 hk₂).symm⟩
      let vIdx : @ShuffleIdx2 n₁ n₂ Q₁ (drinQuiver T) isPin₁ (drinIsPin D₂ isPin₂ T) :=
        ⟨(wT, ⟨s.1.2.1.1, rP.mid, rP.tail⟩,
          ⟨s.1.2.2.1, (T k).v b, @liftOld (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T) _ _ pre⟩),
          by rw [splitAfterNTrue_snd_count_false, rP.pinCount_tail, s.2.1],
          by rw [splitAfterNTrue_snd_count_true k₂ s.1.1 hk₂]; have hs2 := s.2.2; dsimp only at hs2 hpc_sum ⊢; omega⟩
      let u : S.A := Finsupp.single uIdx 1
      let dpost : ℤ := @Quiver.Path.addWeight (Fin n₂) (drinQuiver T) ℤ _ (drinDegree T) _ _
        (@Quiver.Path.comp (Fin n₂) (drinQuiver T) _ _ _
          (@Quiver.Hom.toPath (Fin n₂) (drinQuiver T) _ _ (drinArrow T k a b)) post)
      let v : S.A := ((dpost * rP.tail.addWeight D₁.degree).negOnePow : ℤ) • Finsupp.single vIdx (1 : R)
      have hv0 : v ∈ sCountSpan D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf 0 :=
        Submodule.smul_of_tower_mem _ _ (sCountSpan_single _ _ _ _ _ _ _ _ 0 vIdx
          (Nat.le_zero.mpr (@newCount_liftOld (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T) _ _ pre)))
      have hu_m : u ∈ S.grading _ :=
        @single_mem_shuffleGrading2 R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ (drinIsPin D₂ isPin₂ T) uIdx 1
      have heS_eq : eS = u * shGen D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf k a b * v := by
        have hug := sSingle_mul_shGen D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf uIdx k a b
        have hqg : @ofPath R (Fin n₂) _ (drinQuiver T) ⟨(T k).v a, s.1.2.2.2.1, post⟩ * drinGen T k a b =
            @ofPath R (Fin n₂) _ (drinQuiver T) ⟨(T k).v b, s.1.2.2.2.1,
              @Quiver.Path.comp (Fin n₂) (drinQuiver T) _ _ _
                (@Quiver.Hom.toPath (Fin n₂) (drinQuiver T) _ _ (drinArrow T k a b)) post⟩ := by
          unfold drinGen; rw [@ofArrow_eq_ofPath R (Fin n₂) _ (drinQuiver T),
            @ofPath_mul_ofPath_of_comp R (Fin n₂) _ (drinQuiver T)]
        rw [mul_smul_comm]
        change _ = _ • @shuffleMulBil2 R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ (drinIsPin D₂ isPin₂ T)
          (u * shGen D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf k a b) (Finsupp.single vIdx 1)
        rw [hug, show uIdx.1.2.2 = ⟨(T k).v a, s.1.2.2.2.1, post⟩ from rfl, hqg,
          ← @embedShuffle2_single R _ n₁ n₂ Q₁ (drinQuiver T) _ _ vIdx,
          @shuffleMulBil2_embed R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ (drinIsPin D₂ isPin₂ T)
            _ _ _ _ _ _ dpost (rP.tail.addWeight D₁.degree)
            (HasPinCount.ofPath _ uIdx.2.1)
            (@HasPinCount.ofPath n₂ (drinQuiver T) R _ _ _ _ (by
              rw [@pinCount_comp n₂ (drinQuiver T), hpc_g, add_zero]; exact uIdx.2.2))
            (HasPinCount.ofPath _ vIdx.2.1) (@HasPinCount.ofPath n₂ (drinQuiver T) R _ _ _ _ vIdx.2.2)
            (@ofPath_mem_gradeBy R _ (Fin n₂) (drinQuiver T) ℤ _ (drinDegree T)
              ⟨(T k).v b, s.1.2.2.2.1, @Quiver.Path.comp (Fin n₂) (drinQuiver T) _ _ _
                (@Quiver.Hom.toPath (Fin n₂) (drinQuiver T) _ _ (drinArrow T k a b)) post⟩)
            (ofPath_mem_gradeBy (k := R) D₁.degree vIdx.1.2.1),
          sgn_smul_smul', ofPath_mul_ofPath_of_comp, @ofPath_mul_ofPath_of_comp R (Fin n₂) _ (drinQuiver T),
          splitAfterNTrue_append]
        have hp' : (⟨s.1.2.1.1, s.1.2.1.2.1, rP.tail.comp rP.head⟩ : TauCeti.Quiver.TotalPath (Fin n₁)) =
            s.1.2.1 := by rw [rP.heq]
        have hq' : (⟨s.1.2.2.1, s.1.2.2.2.1, @Quiver.Path.comp (Fin n₂) (drinQuiver T) _ _ _
              (@liftOld (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T) _ _ pre)
              (@Quiver.Path.comp (Fin n₂) (drinQuiver T) _ _ _
                (@Quiver.Hom.toPath (Fin n₂) (drinQuiver T) _ _ (drinArrow T k a b)) post)⟩ :
              @TauCeti.Quiver.TotalPath (Fin n₂) (drinQuiver T)) = s.1.2.2 := by rw [ha]
        dsimp only [uIdx, vIdx, wH, wT]; rw [hp', hq']
        exact (@embedShuffle2_single R _ n₁ n₂ Q₁ (drinQuiver T) _ _ s).symm
      rw [heS_eq, mul_assoc (u * _),
        sStep_mul_gen_mul_old _ _ _ _ _ _ _ _ Y δ hδr k a b hu_m
          (by simpa using sCountSpan_mul _ _ _ _ _ _ _ _ hv0 hc),
        sStep_mul_gen_mul_old _ _ _ _ _ _ _ _ Y δ hδr k a b hu_m hv0,
        smul_comm (op c)]
      congr 1; rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [← mul_assoc, op_mul, mul_smul]

/-- **Adjoining Drinfeld contracting homotopies in the right coordinate of `shuffleDGA2` is a
homological epimorphism.** -/
theorem isHomologicalEpi_shuffleDrinR
    {wt₁ : ∀ {a b : Fin n₁}, Q₁.Hom a b → ℕ} {wt₂ : ∀ {a b : Fin n₂}, Q₂.Hom a b → ℕ}
    (hw₁ : IsWeighted R wt₁ D₁) (hw₂ : IsWeighted R wt₂ D₂) :
    IsHomologicalEpi (shuffleDrinRHom D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf) := by
  let S := shuffleS D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf
  let B := shuffleB D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂
  let φ := shuffleDrinRHom D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf
  let cSpan := sCountSpan D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf
  refine isHomologicalEpi_of_restriction φ
    (shuffleDrinRHom_leftOrthogonal D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ hw₁ hw₂ T hTpf)
    fun N g g' h1 ↦ ?_
  let st := sStep D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf N
  let G : S.A →ₗ[R] N.M := g.toFun
  let G' : S.A →ₗ[R] N.M := g'.toFun
  let δ₀ : S.A →ₗ[R] N.M := G - G'
  have hδ₀_r : ∀ x c, c ∈ cSpan 0 → δ₀ (x * c) = op c • δ₀ x := by
    intro x c hc
    obtain ⟨y, rfl⟩ := exists_φ_of_mem_sCountSpan_zero D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf hc
    have e1 : G (x * φ.toAlgebraHom y) = op (φ.toAlgebraHom y) • G x := g.map_smul x y
    have e2 : G' (x * φ.toAlgebraHom y) = op (φ.toAlgebraHom y) • G' x := g'.map_smul x y
    change G _ - G' _ = op _ • (G x - G' x)
    rw [e1, e2, smul_sub]
  have hδ₀_m : ∀ m x, x ∈ S.grading m → δ₀ x ∈ N.grading m :=
    fun m x hx ↦ Submodule.sub_mem _ (g.map_grading m x hx) (g'.map_grading m x hx)
  have hδ₀_d : ∀ x, δ₀ (S.d x) = N.d (δ₀ x) := fun x ↦ by
    have e1 := LinearMap.congr_fun g.map_d x
    have e2 := LinearMap.congr_fun g'.map_d x
    change g.toFun (S.d x) - g'.toFun (S.d x) = N.d (g.toFun x - g'.toFun x)
    rw [map_sub]; exact congrArg₂ (· - ·) e1 e2
  have hδ₀_0 : ∀ x ∈ cSpan 0, δ₀ x = 0 := fun x hx ↦ by
    rw [← one_mul x, hδ₀_r 1 x hx, show δ₀ 1 = 0 from sub_eq_zero.mpr h1, smul_zero]
  let iR := (@shuffleInclR2 R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ (drinIsPin D₂ isPin₂ T)
    hpf₁ (fun {_ _} e ↦ drinIsPinFree D₂ isPin₂ hpf₂ T hTpf e))
  have hiR_drin : ∀ y, iR.toAlgebraHom (drinInclAlg T y) ∈ cSpan 0 := fun y ↦ by
    rw [show iR.toAlgebraHom (drinInclAlg T y) =
        φ.toAlgebraHom ((shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom y) from
      (congrArg (fun f ↦ f.toAlgebraHom y) (shuffleDrinRHom_comp_inclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf)).symm]
    exact φ_mem_sCountSpan_zero D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf _
  have he0 : ∀ v, shVtx D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf v ∈ cSpan 0 := fun v ↦ by
    dsimp only [shVtx]; rw [← drinInclAlg_vertexIdempotent T v]; exact hiR_drin _
  have hone : (1 : S.A) ∈ cSpan 0 := by
    rw [← map_one φ.toAlgebraHom]; exact φ_mem_sCountSpan_zero D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf 1
  have hΔ0 : ∀ k a b, shDel D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf k a b ∈ cSpan 0 :=
    fun k a b ↦ hiR_drin ((T k).δ a b)
  have hbd : ∀ k a b, S.d (shGen D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf k a b) =
      (if a = b then (((T k).deg a).negOnePow : ℤ) • shVtx D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf ((T k).v a) else 0)
      - (((T k).deg a).negOnePow : ℤ) • ∑ c, shDel D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf k a c *
          shGen D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf k c b
      - (((T k).deg a).negOnePow : ℤ) • ∑ c, shGen D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf k a c *
          shDel D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf k c b := fun k a b ↦ by
    dsimp only [shGen, shDel, shVtx]
    rw [← iR.map_d, show (drinAlg T).d (drinGen T k a b) = drinGenBoundary T k a b from drin_d_gen T k a b,
      drinGenBoundary, map_sub, map_sub, map_zsmul, map_zsmul, map_sum, map_sum]
    simp only [map_mul, apply_ite iR.toAlgebraHom, map_zsmul, map_zero, dSign]; rfl
  have hstep_eq : ∀ (δ : S.A →ₗ[R] N.M) (hδr : ∀ x c, c ∈ cSpan 0 → δ (x * c) = op c • δ x)
      (hδm : ∀ m x, x ∈ S.grading m → δ x ∈ N.grading m)
      (hδd : ∀ x, δ (S.d x) = N.d (δ x))
      {K : ℕ} (hδ0 : ∀ x ∈ cSpan K, δ x = 0) {x : S.A} (hx : x ∈ cSpan (K + 1)),
      N.d (st δ x) + st δ (S.d x) = δ x := by
    intro δ hδr hδm hδd K hδ0 x hx
    induction hx using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ h1 h2 => simp only [map_add]; rw [← h1, ← h2]; abel
    | smul r _ _ h1 => simp only [map_smul, ← smul_add, h1]
    | mem _ hu =>
      obtain ⟨s, hs, rfl⟩ := hu
      let eS : S.A := Finsupp.single s 1
      rcases hsp : @splitPath (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T) _ _ s.1.2.2.2.2 with q0 | fb
      · have hs0 : eS ∈ cSpan 0 := sCountSpan_single _ _ _ _ _ _ _ _ 0 s (Nat.le_zero.mpr (by
          have ha := congrArg (@newCount (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T) _ _)
            ((@assemble_splitPath (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T) _ _ s.1.2.2.2.2).symm.trans
              (by rw [hsp]))
          exact ha.trans (@newCount_liftOld (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T) _ _ q0)))
        rw [sStep_eq_zero_of_old _ _ _ _ _ _ _ _ N δ hs0,
          sStep_eq_zero_of_old _ _ _ _ _ _ _ _ N δ (sCountSpan_d _ _ _ _ _ _ _ _ hs0),
          hδ0 _ (sCountSpan_mono _ _ _ _ _ _ _ _ (Nat.zero_le K) hs0), map_zero, add_zero]
      · rcases fb with ⟨v1, v2, pre, ⟨k, a, b, rfl, rfl⟩, post⟩
        have ha : @Quiver.Path.comp (Fin n₂) (drinQuiver T) _ _ _
            (@liftOld (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T) _ _ pre)
            (@Quiver.Path.comp (Fin n₂) (drinQuiver T) _ _ _
              (@Quiver.Hom.toPath (Fin n₂) (drinQuiver T) _ _ (drinArrow T k a b)) post) = s.1.2.2.2.2 := by
          have := @assemble_splitPath (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T) _ _ s.1.2.2.2.2
          rw [hsp] at this; exact this
        have hpc_g : @pinCount n₂ (drinQuiver T) (drinIsPin D₂ isPin₂ T) _ _
            (@Quiver.Hom.toPath (Fin n₂) (drinQuiver T) _ _ (drinArrow T k a b)) = 0 := by
          change @pinCount n₂ (drinQuiver T) (drinIsPin D₂ isPin₂ T) _ _
            (@Quiver.Path.cons (Fin n₂) (drinQuiver T) _ _ _ (@Quiver.Path.nil (Fin n₂) (drinQuiver T) _)
              (drinArrow T k a b)) = 0
          rw [@pinCount_cons n₂ (drinQuiver T), @pinCount_nil n₂ (drinQuiver T)]; rfl
        have hpc_sum := congrArg (@pinCount n₂ (drinQuiver T) (drinIsPin D₂ isPin₂ T) _ _) ha
        rw [@pinCount_comp n₂ (drinQuiver T), @pinCount_comp n₂ (drinQuiver T), hpc_g, add_zero] at hpc_sum
        set k₂ := @pinCount n₂ (drinQuiver T) (drinIsPin D₂ isPin₂ T) _ _ post
        have hk₂ : k₂ ≤ s.1.1.count true := by have hs2 := s.2.2; dsimp only at hs2 hpc_sum; omega
        set wH := (splitAfterNTrue k₂ s.1.1).1
        set wT := (splitAfterNTrue k₂ s.1.1).2
        have hk₁ : wH.count false ≤ pinCount isPin₁ s.1.2.1.2.2 := by
          rw [s.2.1]; exact splitAfterNTrue_count_false_le _ _
        set rP := splitAfterNPins isPin₁ (wH.count false) s.1.2.1.2.2 hk₁
        let uIdx : @ShuffleIdx2 n₁ n₂ Q₁ (drinQuiver T) isPin₁ (drinIsPin D₂ isPin₂ T) :=
          ⟨(wH, ⟨rP.mid, s.1.2.1.2.1, rP.head⟩, ⟨(T k).v a, s.1.2.2.2.1, post⟩),
            rP.hpin, (splitAfterNTrue_count_true k₂ s.1.1 hk₂).symm⟩
        let vIdx : @ShuffleIdx2 n₁ n₂ Q₁ (drinQuiver T) isPin₁ (drinIsPin D₂ isPin₂ T) :=
          ⟨(wT, ⟨s.1.2.1.1, rP.mid, rP.tail⟩,
            ⟨s.1.2.2.1, (T k).v b, @liftOld (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T) _ _ pre⟩),
            by rw [splitAfterNTrue_snd_count_false, rP.pinCount_tail, s.2.1],
            by rw [splitAfterNTrue_snd_count_true k₂ s.1.1 hk₂]; have hs2 := s.2.2; dsimp only at hs2 hpc_sum ⊢; omega⟩
        let u : S.A := Finsupp.single uIdx 1
        let dpost : ℤ := @Quiver.Path.addWeight (Fin n₂) (drinQuiver T) ℤ _ (drinDegree T) _ _
          (@Quiver.Path.comp (Fin n₂) (drinQuiver T) _ _ _
            (@Quiver.Hom.toPath (Fin n₂) (drinQuiver T) _ _ (drinArrow T k a b)) post)
        let v : S.A := ((dpost * rP.tail.addWeight D₁.degree).negOnePow : ℤ) • Finsupp.single vIdx (1 : R)
        have hv0 : v ∈ cSpan 0 := Submodule.smul_of_tower_mem _ _ (sCountSpan_single _ _ _ _ _ _ _ _ 0 vIdx
          (Nat.le_zero.mpr (@newCount_liftOld (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T) _ _ pre)))
        have hu_m : u ∈ S.grading _ :=
          @single_mem_shuffleGrading2 R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ (drinIsPin D₂ isPin₂ T) uIdx 1
        have hv_m : v ∈ S.grading _ := Submodule.smul_of_tower_mem _ _
          (@single_mem_shuffleGrading2 R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ (drinIsPin D₂ isPin₂ T) vIdx 1)
        have huK : u ∈ cSpan K := sCountSpan_single _ _ _ _ _ _ _ _ K uIdx (by
          have hpos := @newCount_pos_of_splitPath_inr (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T)
            (drinCls T) _ _ _ _ hsp
          have hs' : @newCount (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T) _ _ s.1.2.2.2.2 ≤ K + 1 := hs
          dsimp only [uIdx] at hpos ⊢; exact Nat.le_of_succ_le_succ (by omega))
        have heS_eq : eS = u * shGen D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf k a b * v := by
          have hug := sSingle_mul_shGen D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf uIdx k a b
          have hqg : @ofPath R (Fin n₂) _ (drinQuiver T) ⟨(T k).v a, s.1.2.2.2.1, post⟩ * drinGen T k a b =
              @ofPath R (Fin n₂) _ (drinQuiver T) ⟨(T k).v b, s.1.2.2.2.1,
                @Quiver.Path.comp (Fin n₂) (drinQuiver T) _ _ _
                  (@Quiver.Hom.toPath (Fin n₂) (drinQuiver T) _ _ (drinArrow T k a b)) post⟩ := by
            unfold drinGen; rw [@ofArrow_eq_ofPath R (Fin n₂) _ (drinQuiver T),
              @ofPath_mul_ofPath_of_comp R (Fin n₂) _ (drinQuiver T)]
          rw [mul_smul_comm]
          change _ = _ • @shuffleMulBil2 R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ (drinIsPin D₂ isPin₂ T)
            (u * shGen D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf k a b) (Finsupp.single vIdx 1)
          rw [hug, show uIdx.1.2.2 = ⟨(T k).v a, s.1.2.2.2.1, post⟩ from rfl, hqg,
            ← @embedShuffle2_single R _ n₁ n₂ Q₁ (drinQuiver T) _ _ vIdx,
            @shuffleMulBil2_embed R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ (drinIsPin D₂ isPin₂ T)
              _ _ _ _ _ _ dpost (rP.tail.addWeight D₁.degree)
              (HasPinCount.ofPath _ uIdx.2.1)
              (@HasPinCount.ofPath n₂ (drinQuiver T) R _ _ _ _ (by
                rw [@pinCount_comp n₂ (drinQuiver T), hpc_g, add_zero]; exact uIdx.2.2))
              (HasPinCount.ofPath _ vIdx.2.1) (@HasPinCount.ofPath n₂ (drinQuiver T) R _ _ _ _ vIdx.2.2)
              (@ofPath_mem_gradeBy R _ (Fin n₂) (drinQuiver T) ℤ _ (drinDegree T)
                ⟨(T k).v b, s.1.2.2.2.1, @Quiver.Path.comp (Fin n₂) (drinQuiver T) _ _ _
                  (@Quiver.Hom.toPath (Fin n₂) (drinQuiver T) _ _ (drinArrow T k a b)) post⟩)
              (ofPath_mem_gradeBy (k := R) D₁.degree vIdx.1.2.1),
            sgn_smul_smul', ofPath_mul_ofPath_of_comp, @ofPath_mul_ofPath_of_comp R (Fin n₂) _ (drinQuiver T),
            splitAfterNTrue_append]
          have hp' : (⟨s.1.2.1.1, s.1.2.1.2.1, rP.tail.comp rP.head⟩ : TauCeti.Quiver.TotalPath (Fin n₁)) =
              s.1.2.1 := by rw [rP.heq]
          have hq' : (⟨s.1.2.2.1, s.1.2.2.2.1, @Quiver.Path.comp (Fin n₂) (drinQuiver T) _ _ _
                (@liftOld (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T) _ _ pre)
                (@Quiver.Path.comp (Fin n₂) (drinQuiver T) _ _ _
                  (@Quiver.Hom.toPath (Fin n₂) (drinQuiver T) _ _ (drinArrow T k a b)) post)⟩ :
                @TauCeti.Quiver.TotalPath (Fin n₂) (drinQuiver T)) = s.1.2.2 := by rw [ha]
          dsimp only [uIdx, vIdx, wH, wT]; rw [hp', hq']
          exact (@embedShuffle2_single R _ n₁ n₂ Q₁ (drinQuiver T) _ _ s).symm
        have hcomm := abstract_step_comm_gen (S := S) (Y := N)
          (fun k ↦ (T k).size) (fun k ↦ (T k).deg) (shVtx D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf)
          (fun k ↦ (T k).v) (shGen D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf)
          (shDel D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf) cSpan
          (sCountSpan_mono D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf)
          (sCountSpan_mul D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf) he0 hone
          (fun k x y ↦ iR.map_grading _ _ (drinGen_mem T k x y))
          (shGen_mul_shVtx D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf)
          (fun k x y ↦ iR.map_grading _ _ (drinDelta_mem T k x y)) hΔ0 hbd (st δ) δ
          hδr hδm hδd hδ0 (fun x hx ↦ sStep_eq_zero _ _ _ _ _ _ _ _ N δ hδ0 hx)
          (fun k a b {_ _ _} hu hv ↦ sStep_mul_gen_mul_old _ _ _ _ _ _ _ _ N δ hδr k a b hu hv)
          k a b hu_m huK
        have hug_m := SetLike.mul_mem_graded hu_m (iR.map_grading _ _ (drinGen_mem T k a b))
        have hst_m := sStep_mem _ _ _ _ _ _ _ _ N δ hδm hug_m
        change N.d (st δ eS) + st δ (S.d eS) = δ eS
        rw [heS_eq, sStep_mul_old _ _ _ _ _ _ _ _ N δ hδr _ hv0,
          S.leibniz _ _ _ _ hug_m hv_m, map_add, map_zsmul,
          sStep_mul_old _ _ _ _ _ _ _ _ N δ hδr _ hv0,
          sStep_mul_old _ _ _ _ _ _ _ _ N δ hδr _ (sCountSpan_d _ _ _ _ _ _ _ _ hv0),
          N.leibniz _ _ _ _ hst_m hv_m, hδr _ _ hv0, ← hcomm, smul_add,
          Int.negOnePow_sub, Int.negOnePow_one, Units.val_mul, Units.val_neg, Units.val_one,
          mul_neg, mul_one, neg_smul]
        abel
  let sq : ℕ → (S.A →ₗ[R] N.M) := Nat.rec δ₀ fun _ prev ↦ prev - (N.d ∘ₗ st prev + st prev ∘ₗ S.d)
  have hcyc : ∀ K,
      (∀ x c, c ∈ cSpan 0 → sq K (x * c) = op c • sq K x) ∧
      (∀ m x, x ∈ S.grading m → sq K x ∈ N.grading m) ∧
      (∀ x, sq K (S.d x) = N.d (sq K x)) ∧
      (∀ x ∈ cSpan K, sq K x = 0) := by
    intro K; induction K with
    | zero => exact ⟨hδ₀_r, hδ₀_m, hδ₀_d, hδ₀_0⟩
    | succ K ih =>
      obtain ⟨hr, hm, hd, h0⟩ := ih
      have hnext : ∀ x, sq (K + 1) x = sq K x - (N.d (st (sq K) x) + st (sq K) (S.d x)) := fun _ ↦ rfl
      refine ⟨fun x c hc ↦ ?_, fun m x hx ↦ ?_, fun x ↦ ?_, fun x hx ↦ by
        rw [hnext, hstep_eq _ hr hm hd h0 hx, sub_self]⟩
      · rw [hnext, hnext, hr x c hc, sStep_mul_old _ _ _ _ _ _ _ _ N _ hr x hc, smul_sub, smul_add]
        congr 1
        induction x using DirectSum.Decomposition.inductionOn S.grading with
        | zero => simp
        | add _ _ h1 h2 =>
          simp only [add_mul, map_add, smul_add]
          rw [show ∀ a1 a2 b1 b2 : N.M, (a1 + a2) + (b1 + b2) = (a1 + b1) + (a2 + b2) from fun _ _ _ _ ↦ by abel,
            h1, h2]
          abel
        | @homogeneous m x =>
          obtain ⟨y, rfl⟩ := exists_φ_of_mem_sCountSpan_zero D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf hc
          induction y using DirectSum.Decomposition.inductionOn B.grading with
          | zero => simp
          | add _ _ h1 h2 =>
            simp only [map_add, mul_add, MulOpposite.op_add, add_smul]
            rw [show ∀ a1 a2 b1 b2 : N.M, (a1 + a2) + (b1 + b2) = (a1 + b1) + (a2 + b2) from fun _ _ _ _ ↦ by abel]
            rw [h1 (φ_mem_sCountSpan_zero D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf _),
              h2 (φ_mem_sCountSpan_zero D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf _)]
            abel
          | @homogeneous q y =>
            have hy0 := φ_mem_sCountSpan_zero D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf y.1
            have hyq := φ.map_grading q y.1 y.2
            have hsm := sStep_mem _ _ _ _ _ _ _ _ N _ hm x.2
            rw [N.leibniz _ _ _ _ hsm hyq, S.leibniz _ _ _ _ x.2 hyq, map_add, map_zsmul,
              sStep_mul_old _ _ _ _ _ _ _ _ N _ hr _ hy0,
              sStep_mul_old _ _ _ _ _ _ _ _ N _ hr _ (sCountSpan_d _ _ _ _ _ _ _ _ hy0),
              Int.negOnePow_sub, Int.negOnePow_one, Units.val_mul, Units.val_neg, Units.val_one,
              mul_neg, mul_one, neg_smul]
            abel
      · rw [hnext]
        exact Submodule.sub_mem _ (hm m x hx) (Submodule.add_mem _
          (N.mem_grading_congr (by omega) (N.d_mem _ _ (sStep_mem _ _ _ _ _ _ _ _ N _ hm hx)))
          (N.mem_grading_congr (by omega) (sStep_mem _ _ _ _ _ _ _ _ N _ hm (S.d_mem m x hx))))
      · rw [hnext, hnext, hd x, map_sub, map_add,
          show N.d (N.d _) = 0 from LinearMap.congr_fun N.d_comp_d _,
          show S.d (S.d x) = 0 from LinearMap.congr_fun S.d_comp_d x, map_zero, add_zero, zero_add]
  let H : S.A →ₗ[R] N.M :=
    (@shuffleGradedVertexBasis2 R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁
      (drinIsPin D₂ isPin₂ T) hpf₁ (fun {_ _} e ↦ drinIsPinFree D₂ isPin₂ hpf₂ T hTpf e)).basis.constr R fun s ↦
      ∑ K ∈ Finset.range (@newCount (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T) _ _ s.1.2.2.2.2 + 1),
        st (sq K) (Finsupp.single s (1 : R))
  have hH_single : ∀ s, H (Finsupp.single s (1 : R)) =
      ∑ K ∈ Finset.range (@newCount (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T) _ _ s.1.2.2.2.2 + 1),
        st (sq K) (Finsupp.single s (1 : R)) := fun s ↦
    (@shuffleGradedVertexBasis2 R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁
      (drinIsPin D₂ isPin₂ T) hpf₁ (fun {_ _} e ↦ drinIsPinFree D₂ isPin₂ hpf₂ T hTpf e)).basis.constr_basis R _ s
  have hH_sum : ∀ {L : ℕ} {x : S.A}, x ∈ cSpan L →
      H x = ∑ K ∈ Finset.range L, st (sq K) x := by
    intro L x hx
    induction hx using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [map_add, h1, h2, ← Finset.sum_add_distrib]; simp
    | smul r _ _ h1 => rw [map_smul, h1, Finset.smul_sum]; simp
    | mem _ hu =>
      obtain ⟨s, hs, rfl⟩ := hu
      rw [hH_single s]
      have hs' : @newCount (Fin n₂) Q₂.Hom (DrinArrow T) (drinQuiver T) (drinCls T) _ _ s.1.2.2.2.2 ≤ L := hs
      refine (Finset.sum_subset (Finset.range_subset_range.mpr (Nat.succ_le_succ hs')) fun K _ hK ↦ ?_).trans
        (Finset.sum_subset (Finset.range_subset_range.mpr (Nat.le_succ L)) fun K hK1 hK2 ↦ ?_).symm
      · rw [Finset.mem_range, not_lt] at hK
        exact sStep_eq_zero _ _ _ _ _ _ _ _ N _ (hcyc K).2.2.2
          (sCountSpan_single _ _ _ _ _ _ _ _ K s (Nat.le_trans (Nat.le_succ _) hK))
      · rw [Finset.mem_range] at hK1 hK2
        exact sStep_eq_zero _ _ _ _ _ _ _ _ N _ (hcyc K).2.2.2
          (sCountSpan_single _ _ _ _ _ _ _ _ K s (Nat.le_trans hs' (by omega)))
  refine ⟨{
    toLinearMap :=
      { toFun := H
        map_add' := map_add H
        map_smul' := fun b x ↦ by
          have hb0 := φ_mem_sCountSpan_zero D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf b.unop
          have hmul_x : ∀ (xS : S.A), H (xS * φ.toAlgebraHom b.unop) = op (φ.toAlgebraHom b.unop) • H xS := by
            intro xS
            induction xS using Finsupp.induction_linear with
            | zero =>
              change H ((0 : S.A) * _) = op _ • H 0
              rw [zero_mul, map_zero, smul_zero]
            | add x1 x2 h1 h2 =>
              let a1 : S.A := x1; let a2 : S.A := x2
              change H ((a1 + a2) * _) = op _ • H (a1 + a2)
              rw [add_mul, map_add, map_add, smul_add, h1, h2]
            | single s r =>
              rw [← Finsupp.smul_single_one s r]
              let eS : S.A := Finsupp.single s 1
              change H ((r • eS) * _) = op _ • H (r • eS)
              rw [smul_mul_assoc, map_smul, map_smul, op_smul_rsmul']
              congr 1
              have hsL := sCountSpan_single D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf _ s le_rfl
              rw [hH_sum hsL, hH_sum (by simpa using sCountSpan_mul _ _ _ _ _ _ _ _ hsL hb0), Finset.smul_sum]
              exact Finset.sum_congr rfl fun K _ ↦ sStep_mul_old _ _ _ _ _ _ _ _ N _ (hcyc K).1 eS hb0
          exact hmul_x x }
    map_grading := fun m x hx ↦ by
      change H x ∈ N.grading (m - 1)
      change x ∈ S.grading m at hx
      change x ∈ @shuffleGrading2 R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ (drinIsPin D₂ isPin₂ T) m at hx
      rw [@shuffleGrading2_eq_span R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ (drinIsPin D₂ isPin₂ T)] at hx
      induction hx using Submodule.span_induction with
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add _ _ _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
      | smul r _ _ h1 => rw [map_smul]; exact Submodule.smul_mem _ r h1
      | mem _ hu =>
        obtain ⟨s, rfl, rfl⟩ := hu
        rw [hH_single s]
        exact Submodule.sum_mem _ fun K _ ↦ sStep_mem _ _ _ _ _ _ _ _ N _ (hcyc K).2.1
          (@single_mem_shuffleGrading2 R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ (drinIsPin D₂ isPin₂ T) s 1)
    homotopy_eq := fun x ↦ by
      have hhom_x : ∀ (xS : S.A), δ₀ xS = N.d (H xS) + H (S.d xS) := by
        intro xS
        induction xS using Finsupp.induction_linear with
        | zero =>
          change δ₀ 0 = N.d (H 0) + H (S.d 0)
          rw [map_zero, map_zero, map_zero, map_zero, map_zero, add_zero]
        | add x1 x2 h1 h2 =>
          let a1 : S.A := x1; let a2 : S.A := x2
          change δ₀ (a1 + a2) = N.d (H (a1 + a2)) + H (S.d (a1 + a2))
          simp only [map_add]; rw [h1, h2]; abel
        | single s r =>
          rw [← Finsupp.smul_single_one s r]
          let eS : S.A := Finsupp.single s 1
          change δ₀ (r • eS) = N.d (H (r • eS)) + H (S.d (r • eS))
          simp only [map_smul, ← smul_add]; congr 1
          have hsL := sCountSpan_single D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf _ s (Nat.lt_succ_self _).le
          rw [hH_sum hsL, hH_sum (sCountSpan_d _ _ _ _ _ _ _ _ hsL), map_sum, ← Finset.sum_add_distrib]
          have hst : ∀ K, N.d (st (sq K) eS) + st (sq K) (S.d eS) = sq K eS - sq (K + 1) eS := fun K ↦ by
            change _ = sq K eS - (sq K eS - (N.d (st (sq K) eS) + st (sq K) (S.d eS))); rw [sub_sub_cancel]
          rw [show (∑ K ∈ Finset.range _, _) = ∑ K ∈ Finset.range _, (sq K eS - sq (K + 1) eS) from
            Finset.sum_congr rfl fun K _ ↦ hst K,
            Finset.sum_range_sub', (hcyc _).2.2.2 eS hsL, sub_zero]
          rfl
      exact hhom_x x }⟩

end HomologicalEpi

/-! ## Section 6: Graded endomorphism DGA, parity twist, and strict lifting -/

section CompactLoc

/-! ### Part 6a: General parity automorphism and opposite graded endomorphism DGA -/

private def parityMap {R : Type} [CommRing R] {M : Type} [AddCommGroup M] [Module R M]
    (G : ℤ → Submodule R M) [DirectSum.Decomposition G] : M →ₗ[R] M :=
  (DirectSum.toModule R ℤ M fun m ↦ (m.negOnePow : ℤ) • (G m).subtype).comp
    (DirectSum.decomposeLinearEquiv G).toLinearMap

private lemma parityMap_of_mem {R : Type} [CommRing R] {M : Type} [AddCommGroup M] [Module R M]
    (G : ℤ → Submodule R M) [DirectSum.Decomposition G] {m : ℤ} {x : M} (hx : x ∈ G m) :
    parityMap G x = (m.negOnePow : ℤ) • x := by
  change DirectSum.toModule R ℤ M (fun m ↦ (m.negOnePow : ℤ) • (G m).subtype)
      (DirectSum.decompose G x) = (m.negOnePow : ℤ) • x
  rw [DirectSum.decompose_of_mem G hx]
  simpa only [DirectSum.lof_eq_of, LinearMap.smul_apply, Submodule.coe_subtype] using
    (DirectSum.toModule_lof R m (⟨x, hx⟩ : G m) (φ := fun m ↦ (m.negOnePow : ℤ) • (G m).subtype))

private lemma parityMap_mem {R : Type} [CommRing R] {M : Type} [AddCommGroup M] [Module R M]
    (G : ℤ → Submodule R M) [DirectSum.Decomposition G] {m : ℤ} {x : M} (hx : x ∈ G m) :
    parityMap G x ∈ G m := by
  rw [parityMap_of_mem G hx]; exact Submodule.smul_of_tower_mem _ _ hx

private lemma parityMap_invol {R : Type} [CommRing R] {M : Type} [AddCommGroup M] [Module R M]
    (G : ℤ → Submodule R M) [DirectSum.Decomposition G] (x : M) :
    parityMap G (parityMap G x) = x := by
  induction x using DirectSum.Decomposition.inductionOn G with
  | zero => simp
  | add _ _ h1 h2 => rw [map_add, map_add, h1, h2]
  | @homogeneous m x => rw [parityMap_of_mem G x.2, map_zsmul, parityMap_of_mem G x.2, sgn_smul_smul']

private lemma parityMap_mul {R : Type} [CommRing R] (A : DifferentialGradedAlgebra.{0, 0} R)
    (x y : A.A) : parityMap A.grading (x * y) = parityMap A.grading x * parityMap A.grading y := by
  induction x using DirectSum.Decomposition.inductionOn A.grading with
  | zero => simp
  | add _ _ h1 h2 => simp only [add_mul, map_add, h1, h2]
  | @homogeneous m x =>
    induction y using DirectSum.Decomposition.inductionOn A.grading with
    | zero => simp
    | add _ _ h1 h2 => simp only [mul_add, map_add, h1, h2]
    | @homogeneous n y =>
      rw [parityMap_of_mem A.grading (SetLike.mul_mem_graded x.2 y.2),
        parityMap_of_mem A.grading x.2, parityMap_of_mem A.grading y.2,
        smul_mul_smul_comm, sgn_add']

private lemma parityMap_one {R : Type} [CommRing R] (A : DifferentialGradedAlgebra.{0, 0} R) :
    parityMap A.grading (1 : A.A) = 1 := by
  rw [parityMap_of_mem A.grading (SetLike.one_mem_graded A.grading), Int.negOnePow_zero, Units.val_one, one_zsmul]

private def parityAlgHom {R : Type} [CommRing R] (A : DifferentialGradedAlgebra.{0, 0} R)
    (k : ℤ) : A.A →ₐ[R] A.A := by
  classical
  exact if Even k then AlgHom.id R A.A else
  { toFun := parityMap A.grading
    map_one' := parityMap_one A
    map_mul' := parityMap_mul A
    map_zero' := map_zero _
    map_add' := map_add _
    commutes' := fun r ↦ by
      change parityMap A.grading (algebraMap R A.A r) = algebraMap R A.A r
      rw [Algebra.algebraMap_eq_smul_one, map_smul, parityMap_one] }

private lemma parityAlgHom_of_mem {R : Type} [CommRing R] (A : DifferentialGradedAlgebra.{0, 0} R)
    (k m : ℤ) {x : A.A} (hx : x ∈ A.grading m) :
    parityAlgHom A k x = ((m * k).negOnePow : ℤ) • x := by
  dsimp only [parityAlgHom]
  split_ifs with hk
  · rcases hk with ⟨t, rfl⟩
    rw [AlgHom.id_apply, show (m * (t + t)).negOnePow = 1 from Int.negOnePow_even _ ⟨m * t, by ring⟩,
      Units.val_one, one_zsmul]
  · rw [AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    change parityMap A.grading x = _
    rw [parityMap_of_mem A.grading hx]
    congr 1
    rcases Int.not_even_iff_odd.mp hk with ⟨t, rfl⟩
    exact sgn_eq_of_even_sub' ⟨-m * t, by ring⟩

private lemma parityAlgHom_mem {R : Type} [CommRing R] (A : DifferentialGradedAlgebra.{0, 0} R)
    (k m : ℤ) {x : A.A} (hx : x ∈ A.grading m) :
    parityAlgHom A k x ∈ A.grading m := by
  rw [parityAlgHom_of_mem A k m hx]; exact Submodule.smul_of_tower_mem _ _ hx

/-- Degree-`m` homogeneous opposite endomorphisms of a right DG module `Q`. -/
private def gradEndSub {R : Type} [CommRing R] {A : DifferentialGradedAlgebra.{0, 0} R}
    (Q : DifferentialGradedModule.{0, 0, 0} A) (m : ℤ) : Submodule R (Module.End R Q.M)ᵐᵒᵖ where
  carrier := { f | ∀ q y, y ∈ Q.grading q → f.unop y ∈ Q.grading (q + m) }
  zero_mem' _ _ _ := Submodule.zero_mem _
  add_mem' hf hg q y hy := Submodule.add_mem _ (hf q y hy) (hg q y hy)
  smul_mem' r _ hf q y hy := Submodule.smul_mem _ r (hf q y hy)

/-- The opposite graded endomorphism subalgebra `⨁_m End_R^m(Q)^op`. -/
private def gradEndSubalg {R : Type} [CommRing R] {A : DifferentialGradedAlgebra.{0, 0} R}
    (Q : DifferentialGradedModule.{0, 0, 0} A) : Subalgebra R (Module.End R Q.M)ᵐᵒᵖ where
  carrier := (⨆ m : ℤ, gradEndSub Q m : Submodule R (Module.End R Q.M)ᵐᵒᵖ)
  mul_mem' {f g} hf hg := by
    change f ∈ ⨆ m, gradEndSub Q m at hf; change g ∈ ⨆ m, gradEndSub Q m at hg
    induction hf using Submodule.iSup_induction' with
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add _ _ _ _ h1 h2 => rw [add_mul]; exact Submodule.add_mem _ h1 h2
    | mem m f hf =>
      induction hg using Submodule.iSup_induction' with
      | zero => rw [mul_zero]; exact Submodule.zero_mem _
      | add _ _ _ _ h1 h2 => rw [mul_add]; exact Submodule.add_mem _ h1 h2
      | mem n g hg =>
        exact Submodule.mem_iSup_of_mem (m + n) fun q y hy ↦
          Q.mem_grading_congr (by ring) (hg (q + m) (f.unop y) (hf q y hy))
  one_mem' := Submodule.mem_iSup_of_mem 0 fun q y hy ↦ Q.mem_grading_congr (by ring) hy
  add_mem' := Submodule.add_mem _
  zero_mem' := Submodule.zero_mem _
  algebraMap_mem' r := Submodule.mem_iSup_of_mem 0 fun q y hy ↦ by
    change r • y ∈ Q.grading (q + 0); rw [add_zero]; exact Submodule.smul_mem _ r hy

private def gradEndGr {R : Type} [CommRing R] {A : DifferentialGradedAlgebra.{0, 0} R}
    (Q : DifferentialGradedModule.{0, 0, 0} A) (m : ℤ) : Submodule R (gradEndSubalg Q) :=
  (gradEndSub Q m).comap (gradEndSubalg Q).toSubmodule.subtype

private lemma gradEndGr_isInternal {R : Type} [CommRing R] {A : DifferentialGradedAlgebra.{0, 0} R}
    (Q : DifferentialGradedModule.{0, 0, 0} A) : DirectSum.IsInternal (gradEndGr Q) := by
  classical
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨?_, eq_top_iff.mpr fun ⟨u, hu⟩ _ ↦ by
    have htop : ∀ (u : (Module.End R Q.M)ᵐᵒᵖ) (hu : u ∈ ⨆ m, gradEndSub Q m),
        (⟨u, hu⟩ : gradEndSubalg Q) ∈ ⨆ m, gradEndGr Q m := fun u hu ↦ by
      induction hu using Submodule.iSup_induction' with
      | mem m u hu => exact Submodule.mem_iSup_of_mem m hu
      | zero => exact Submodule.zero_mem _
      | add _ _ _ _ h1 h2 => exact Submodule.add_mem _ h1 h2
    exact htop u hu⟩
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s v hv hsum m hm
  apply Subtype.ext; apply MulOpposite.unop_injective; apply LinearMap.ext; intro y
  rw [Submodule.coe_zero, unop_zero, LinearMap.zero_apply]
  induction y using DirectSum.Decomposition.inductionOn Q.grading with
  | zero => exact map_zero _
  | add _ _ h1 h2 => rw [map_add, h1, h2, add_zero]
  | @homogeneous q y =>
    have hQ := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero Q.grading).mp
      (DirectSum.Decomposition.isInternal Q.grading).submodule_iSupIndep
      (s.image (q + ·)) (fun j ↦ (v (j - q)).1.unop y.1)
      (fun j hj ↦ by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
        simpa using hv i hi q y.1 y.2)
      (by
        rw [Finset.sum_image fun i _ j _ h ↦ by simpa using h]
        let ev : gradEndSubalg Q →+ Q.M := AddMonoidHom.mk' (fun z ↦ z.1.unop y.1) fun _ _ ↦ rfl
        have := congrArg ev hsum
        simpa [ev, map_sum] using this)
      (q + m) (Finset.mem_image_of_mem _ hm)
    simpa using hQ

private def gradEndRawD {R : Type} [CommRing R] {A : DifferentialGradedAlgebra.{0, 0} R}
    (Q : DifferentialGradedModule.{0, 0, 0} A) (f : (Module.End R Q.M)ᵐᵒᵖ) : (Module.End R Q.M)ᵐᵒᵖ :=
  op (Q.d.comp (f.unop.comp (parityMap Q.grading)) - f.unop.comp (Q.d.comp (parityMap Q.grading)))

private lemma gradEndRawD_apply {R : Type} [CommRing R] {A : DifferentialGradedAlgebra.{0, 0} R}
    (Q : DifferentialGradedModule.{0, 0, 0} A) (f : (Module.End R Q.M)ᵐᵒᵖ)
    {q : ℤ} {y : Q.M} (hy : y ∈ Q.grading q) :
    (gradEndRawD Q f).unop y = (q.negOnePow : ℤ) • (Q.d (f.unop y) - f.unop (Q.d y)) := by
  change Q.d (f.unop (parityMap Q.grading y)) - f.unop (Q.d (parityMap Q.grading y)) = _
  rw [parityMap_of_mem Q.grading hy, map_zsmul, map_zsmul, map_zsmul, map_zsmul, smul_sub]

/-- The opposite graded endomorphism DG algebra `End_R^{\mathrm{gr}}(Q)^{\mathrm{op}}`. -/
private def gradEndOppDGA {R : Type} [CommRing R] {A : DifferentialGradedAlgebra.{0, 0} R}
    (Q : DifferentialGradedModule.{0, 0, 0} A) : DifferentialGradedAlgebra.{0, 0} R :=
  letI : DirectSum.Decomposition (gradEndGr Q) := (gradEndGr_isInternal Q).chooseDecomposition
  { A := gradEndSubalg Q
    grading := gradEndGr Q
    gradedAlg :=
      { one_mem := fun q y hy ↦ Q.mem_grading_congr (by ring) hy
        mul_mem := fun {m n} _ _ hf hg q y hy ↦
          Q.mem_grading_congr (by ring) (hg (q + m) _ (hf q y hy))
        decompose' := DirectSum.decompose (gradEndGr Q)
        left_inv := DirectSum.Decomposition.left_inv
        right_inv := DirectSum.Decomposition.right_inv }
    d :=
      { toFun := fun f ↦ ⟨gradEndRawD Q f.1, by
          obtain ⟨f, hf⟩ := f; change f ∈ ⨆ m, gradEndSub Q m at hf
          induction hf using Submodule.iSup_induction' with
          | zero =>
            refine Submodule.mem_iSup_of_mem 0 fun q y _ ↦ ?_
            simp [gradEndRawD]
          | add f1 f2 _ _ h1 h2 =>
            rw [show gradEndRawD Q (f1 + f2) = gradEndRawD Q f1 + gradEndRawD Q f2 by
              apply unop_injective; ext y; simp [gradEndRawD]; abel]
            exact Submodule.add_mem _ h1 h2
          | mem m f hf =>
            refine Submodule.mem_iSup_of_mem (m + 1) fun q y hy ↦ ?_
            rw [gradEndRawD_apply Q f hy]
            exact Submodule.smul_of_tower_mem _ _ (Submodule.sub_mem _
              (Q.mem_grading_congr (by ring) (Q.d_mem _ _ (hf q y hy)))
              (Q.mem_grading_congr (by ring) (hf (q + 1) _ (Q.d_mem q y hy))))⟩
        map_add' := fun f g ↦ Subtype.ext (unop_injective (LinearMap.ext fun y ↦ by
          simp [gradEndRawD]; abel))
        map_smul' := fun r f ↦ Subtype.ext (unop_injective (LinearMap.ext fun y ↦ by
          simp [gradEndRawD, smul_sub])) }
    d_comp_d := LinearMap.ext fun f ↦ Subtype.ext (unop_injective (LinearMap.ext fun y ↦ by
      change (gradEndRawD Q (gradEndRawD Q f.1)).unop y = 0
      induction y using DirectSum.Decomposition.inductionOn Q.grading with
      | zero => exact map_zero _
      | add _ _ h1 h2 => rw [map_add, h1, h2, add_zero]
      | @homogeneous q y =>
        rw [gradEndRawD_apply Q _ y.2, gradEndRawD_apply Q _ y.2, gradEndRawD_apply Q _ (Q.d_mem q y.1 y.2),
          map_zsmul, map_sub,
          show Q.d (Q.d (f.1.unop y.1)) = 0 from LinearMap.congr_fun Q.d_comp_d _,
          show Q.d (Q.d y.1) = 0 from LinearMap.congr_fun Q.d_comp_d _, map_zero,
          Int.negOnePow_succ, Units.val_neg, zero_sub, sub_zero, neg_smul, smul_neg,
          neg_sub_neg, sub_self, smul_zero]))
    d_mem := fun m f hf q y hy ↦ by
      change (gradEndRawD Q f.1).unop y ∈ Q.grading (q + (m + 1))
      rw [gradEndRawD_apply Q f.1 hy]
      exact Submodule.smul_of_tower_mem _ _ (Submodule.sub_mem _
        (Q.mem_grading_congr (by ring) (Q.d_mem _ _ (hf q y hy)))
        (Q.mem_grading_congr (by ring) (hf (q + 1) _ (Q.d_mem q y hy))))
    leibniz := fun m _ f g hf _ ↦ Subtype.ext (unop_injective (LinearMap.ext fun y ↦ by
      change (gradEndRawD Q (f.1 * g.1)).unop y =
        (gradEndRawD Q f.1 * g.1 + (m.negOnePow : ℤ) • (f.1 * gradEndRawD Q g.1)).unop y
      induction y using DirectSum.Decomposition.inductionOn Q.grading with
      | zero => simp
      | add _ _ h1 h2 => simp only [map_add, h1, h2]
      | @homogeneous q y =>
        rw [gradEndRawD_apply Q _ y.2]
        change (q.negOnePow : ℤ) • (Q.d (g.1.unop (f.1.unop y.1)) - g.1.unop (f.1.unop (Q.d y.1))) =
          g.1.unop ((gradEndRawD Q f.1).unop y.1) +
            (m.negOnePow : ℤ) • (gradEndRawD Q g.1).unop (f.1.unop y.1)
        have hfy : f.1.unop y.1 ∈ Q.grading (q + m) := hf q y.1 y.2
        rw [gradEndRawD_apply Q f.1 y.2, gradEndRawD_apply Q g.1 hfy,
          map_zsmul, map_sub, smul_smul, sgn_add', ← mul_assoc, mul_comm (m.negOnePow : ℤ),
          mul_assoc, sgn_sq', mul_one, ← smul_add, add_comm (g.1.unop (Q.d (f.1.unop y.1)) - _),
          sub_add_sub_cancel])) }

private def ractLin {R : Type} [CommRing R] {A : DifferentialGradedAlgebra.{0, 0} R}
    (Q : DifferentialGradedModule.{0, 0, 0} A) (a : A.A) : Module.End R Q.M where
  toFun y := op a • y
  map_add' _ _ := smul_add _ _ _
  map_smul' r y := by simp [op_smul_rsmul']

/-- The canonical DG algebra homomorphism `A → End_R^{\mathrm{gr}}(Q)^{\mathrm{op}}` given by
the right `A`-module action on `Q`. -/
private def actEndHom {R : Type} [CommRing R] {A : DifferentialGradedAlgebra.{0, 0} R}
    (Q : DifferentialGradedModule.{0, 0, 0} A) : A.Hom (gradEndOppDGA Q) where
  toAlgebraHom :=
    { toFun := fun a ↦ ⟨op (ractLin Q a), by
        induction a using DirectSum.Decomposition.inductionOn A.grading with
        | zero =>
          refine Submodule.mem_iSup_of_mem 0 fun _ _ _ ↦ by simp [ractLin]
        | add a1 a2 h1 h2 =>
          rw [show op (ractLin Q (a1 + a2)) = op (ractLin Q a1) + op (ractLin Q a2) by
            apply unop_injective; ext y; simp [ractLin, MulOpposite.op_add, add_smul]]
          exact Submodule.add_mem _ h1 h2
        | @homogeneous m a =>
          exact Submodule.mem_iSup_of_mem m fun q y hy ↦ Q.smul_mem q m y a.1 hy a.2⟩
      map_one' := Subtype.ext (unop_injective (LinearMap.ext fun y ↦ by simp [ractLin]))
      map_mul' := fun a b ↦ Subtype.ext (unop_injective (LinearMap.ext fun y ↦ by
        change op (a * b) • y = op b • op a • y
        rw [MulOpposite.op_mul, mul_smul]))
      map_zero' := Subtype.ext (unop_injective (LinearMap.ext fun y ↦ by simp [ractLin]))
      map_add' := fun a b ↦ Subtype.ext (unop_injective (LinearMap.ext fun y ↦ by
        change op (a + b) • y = op a • y + op b • y
        rw [MulOpposite.op_add, add_smul]))
      commutes' := fun r ↦ Subtype.ext (unop_injective (LinearMap.ext fun y ↦ by
        change op (algebraMap R A.A r) • y = r • y
        rw [Algebra.algebraMap_eq_smul_one, op_rsmul_smul', op_one, one_smul])) }
  map_grading := fun m a ha q y hy ↦ Q.smul_mem q m y a hy ha
  map_d := fun a ↦ Subtype.ext (unop_injective (LinearMap.ext fun y ↦ by
    change op (A.d a) • y = (gradEndRawD Q (op (ractLin Q a))).unop y
    induction a using DirectSum.Decomposition.inductionOn A.grading with
    | zero =>
      rw [map_zero, MulOpposite.op_zero, zero_smul]
      change 0 = Q.d (op (0 : A.A) • parityMap Q.grading y) - op (0 : A.A) • Q.d (parityMap Q.grading y)
      simp
    | add a1 a2 h1 h2 =>
      rw [map_add, MulOpposite.op_add, add_smul, h1, h2]
      change Q.d (op a1 • parityMap Q.grading y) - op a1 • Q.d (parityMap Q.grading y) +
        (Q.d (op a2 • parityMap Q.grading y) - op a2 • Q.d (parityMap Q.grading y)) =
        Q.d (op (a1 + a2) • parityMap Q.grading y) - op (a1 + a2) • Q.d (parityMap Q.grading y)
      rw [MulOpposite.op_add, add_smul, add_smul, map_add]; abel
    | @homogeneous m a =>
      induction y using DirectSum.Decomposition.inductionOn Q.grading with
      | zero => simp
      | add y1 y2 h1 h2 => simp only [smul_add, map_add, h1, h2]
      | @homogeneous q y =>
        rw [gradEndRawD_apply Q _ y.2]
        change op (A.d a.1) • y.1 = (q.negOnePow : ℤ) • (Q.d (op a.1 • y.1) - op a.1 • Q.d y.1)
        rw [Q.leibniz q m y.1 a.1 y.2 a.2, add_sub_cancel_left, sgn_smul_smul']))

/-- Turn a DG algebra map `ρ : C → End_R^{\mathrm{gr}}(Q)^{\mathrm{op}}` into a right DG
`C`-module with the same underlying graded complex as `Q`. -/
private def moduleOfEndHom {R : Type} [CommRing R] {A C : DifferentialGradedAlgebra.{0, 0} R}
    (Q : DifferentialGradedModule.{0, 0, 0} A) (ρ : C.Hom (gradEndOppDGA Q)) :
    DifferentialGradedModule.{0, 0, 0} C := by
  letI : Module C.Aᵐᵒᵖ Q.M :=
    { smul := fun c y ↦ (ρ.toAlgebraHom c.unop).1.unop y
      one_smul := fun y ↦ by
        change (ρ.toAlgebraHom (1 : C.A)).1.unop y = y
        rw [map_one]; rfl
      mul_smul := fun c d y ↦ by
        change (ρ.toAlgebraHom (d.unop * c.unop)).1.unop y =
          (ρ.toAlgebraHom c.unop).1.unop ((ρ.toAlgebraHom d.unop).1.unop y)
        rw [map_mul]; rfl
      smul_zero := fun _ ↦ map_zero _
      smul_add := fun _ _ _ ↦ map_add _ _ _
      add_smul := fun c d y ↦ by
        change (ρ.toAlgebraHom (c.unop + d.unop)).1.unop y =
          (ρ.toAlgebraHom c.unop).1.unop y + (ρ.toAlgebraHom d.unop).1.unop y
        rw [map_add]; rfl
      zero_smul := fun y ↦ by
        change (ρ.toAlgebraHom (0 : C.A)).1.unop y = 0
        rw [map_zero]; rfl }
  haveI : IsScalarTower R C.Aᵐᵒᵖ Q.M := ⟨fun r c y ↦ by
    change (ρ.toAlgebraHom (r • c.unop)).1.unop y = r • (ρ.toAlgebraHom c.unop).1.unop y
    rw [map_smul]; rfl⟩
  exact
    { M := Q.M
      grading := Q.grading
      d := Q.d
      d_comp_d := Q.d_comp_d
      d_mem := Q.d_mem
      smul_mem := fun q m y c hy hc ↦ ρ.map_grading m c hc q y hy
      leibniz := fun q m y c hy _ ↦ by
        change Q.d ((ρ.toAlgebraHom c).1.unop y) =
          (ρ.toAlgebraHom c).1.unop (Q.d y) + (q.negOnePow : ℤ) • (ρ.toAlgebraHom (C.d c)).1.unop y
        rw [ρ.map_d c]
        change _ = _ + (q.negOnePow : ℤ) • (gradEndRawD Q (ρ.toAlgebraHom c).1).unop y
        rw [gradEndRawD_apply Q _ hy, sgn_smul_smul', add_sub_cancel] }

private def restrictModuleOfEndHomIso {R : Type} [CommRing R]
    {A C : DifferentialGradedAlgebra.{0, 0} R} (φ : A.Hom C)
    (Q : DifferentialGradedModule.{0, 0, 0} A) (ρ : C.Hom (gradEndOppDGA Q))
    (hρ : ρ.comp φ = actEndHom Q) :
    restrictScalars φ (moduleOfEndHom Q ρ) ≅ Q where
  hom :=
    { toFun := LinearMap.id
      map_smul := fun y a ↦ by
        have hρa : ρ.toAlgebraHom (φ.toAlgebraHom a) = (actEndHom Q).toAlgebraHom a :=
          congrArg (fun f : A.Hom (gradEndOppDGA Q) ↦ f.toAlgebraHom a) hρ
        exact congrArg (fun z : (gradEndOppDGA Q).A ↦ z.1.unop y) hρa
      map_grading := fun _ _ hy ↦ hy
      map_d := rfl }
  inv :=
    { toFun := LinearMap.id
      map_smul := fun y a ↦ by
        have hρa : ρ.toAlgebraHom (φ.toAlgebraHom a) = (actEndHom Q).toAlgebraHom a :=
          congrArg (fun f : A.Hom (gradEndOppDGA Q) ↦ f.toAlgebraHom a) hρ
        exact (congrArg (fun z : (gradEndOppDGA Q).A ↦ z.1.unop y) hρa).symm
      map_grading := fun _ _ hy ↦ hy
      map_d := rfl }

private lemma parityTwist_leibniz {R : Type} [CommRing R] {A : DifferentialGradedAlgebra.{0, 0} R}
    (k : ℤ) (M : DifferentialGradedModule.{0, 0, 0} A) (q m : ℤ) (y : M.M) (a : A.A)
    (hy : y ∈ M.grading q) (ha : a ∈ A.grading m) :
    (k.negOnePow : ℤ) • M.d (op (parityAlgHom A k a) • y) =
      op (parityAlgHom A k a) • ((k.negOnePow : ℤ) • M.d y) +
      (q.negOnePow : ℤ) • (op (parityAlgHom A k (A.d a)) • y) := by
  rw [M.leibniz q m y (parityAlgHom A k a) hy (parityAlgHom_mem A k m ha),
    parityAlgHom_of_mem A k m ha, parityAlgHom_of_mem A k (m + 1) (A.d_mem m a ha),
    map_zsmul,
    show op (((m * k).negOnePow : ℤ) • a) = ((m * k).negOnePow : ℤ) • op a from rfl,
    show op (((m * k).negOnePow : ℤ) • A.d a) = ((m * k).negOnePow : ℤ) • op (A.d a) from rfl,
    show op ((((m + 1) * k).negOnePow : ℤ) • A.d a) = (((m + 1) * k).negOnePow : ℤ) • op (A.d a) from rfl,
    smul_add, smul_comm (k.negOnePow : ℤ) (((m * k).negOnePow : ℤ) • op a)]
  congr 1
  simp only [smul_assoc, smul_smul, ← sgn_add']
  congr 1
  exact sgn_eq_of_even_sub' ⟨0, by ring⟩

/-- Parity-twisted right DG `A`-module `M⟨k⟩` (same carrier and grading; when `k` is odd, action is
twisted by `parityAlgHom A 1` and `d` is negated). -/
private def parityTwistMod {R : Type} [CommRing R] {A : DifferentialGradedAlgebra.{0, 0} R}
    (k : ℤ) (M : DifferentialGradedModule.{0, 0, 0} A) : DifferentialGradedModule.{0, 0, 0} A := by
  let rmod : Module A.Aᵐᵒᵖ M.M := Module.compHom M.M (RingHom.op (parityAlgHom A k).toRingHom)
  have htw : @IsScalarTower R A.Aᵐᵒᵖ M.M _ rmod.toSMul _ :=
    ⟨fun r a y ↦ by
      show @SMul.smul _ _ M.rmodule.toSMul (op (parityAlgHom A k (r • a.unop))) y =
        r • @SMul.smul _ _ M.rmodule.toSMul (op (parityAlgHom A k a.unop)) y
      rw [map_smul]
      exact op_rsmul_smul' r (parityAlgHom A k a.unop) y⟩
  haveI := htw
  exact
    { M := M.M
      addCommGroup := M.addCommGroup
      module := M.module
      rmodule := rmod
      grading := M.grading
      d := (k.negOnePow : ℤ) • M.d
      d_comp_d := LinearMap.ext fun y ↦ by
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.smul_apply, map_zsmul,
          show M.d (M.d y) = 0 from LinearMap.congr_fun M.d_comp_d y, smul_zero, LinearMap.zero_apply]
      d_mem := fun m y hy ↦ Submodule.smul_of_tower_mem _ (k.negOnePow : ℤ) (M.d_mem m y hy)
      smul_mem := fun q m y a hy ha ↦ M.smul_mem q m y _ hy (parityAlgHom_mem A k m ha)
      leibniz := parityTwist_leibniz k M }

private lemma kProj_parityTwistMod {R : Type} [CommRing R] {A : DifferentialGradedAlgebra.{0, 0} R}
    (k : ℤ) {M : DifferentialGradedModule.{0, 0, 0} A} (hM : kProj A M) :
    kProj A (parityTwistMod k M) := by
  let f : M ⟶ parityTwistMod k M :=
    { toFun := if Even k then LinearMap.id else parityMap M.grading
      map_smul := fun y a ↦ by
        split_ifs with hk
        · show @SMul.smul _ _ M.rmodule.toSMul (op a) y =
            @SMul.smul _ _ M.rmodule.toSMul (op (parityAlgHom A k a)) y
          rw [show parityAlgHom A k = AlgHom.id R A.A by simp [parityAlgHom, hk], AlgHom.id_apply]
        · induction y using DirectSum.Decomposition.inductionOn M.grading with
          | zero => simp
          | add _ _ h1 h2 => simp only [smul_add, map_add, h1, h2]
          | @homogeneous q y =>
            induction a using DirectSum.Decomposition.inductionOn A.grading with
            | zero => simp
            | add _ _ h1 h2 => simp only [MulOpposite.op_add, add_smul, map_add, h1, h2]
            | @homogeneous m a =>
              change parityMap M.grading (op a.1 • y.1) = op (parityAlgHom A k a.1) • parityMap M.grading y.1
              rw [parityMap_of_mem M.grading (M.smul_mem q m y.1 a.1 y.2 a.2),
                parityMap_of_mem M.grading y.2, parityAlgHom_of_mem A k m a.2,
                show op (((m * k).negOnePow : ℤ) • a.1) = ((m * k).negOnePow : ℤ) • op a.1 from rfl,
                smul_assoc, smul_comm (op a.1), smul_smul, ← sgn_add']
              congr 1
              rcases Int.not_even_iff_odd.mp hk with ⟨t, rfl⟩
              exact sgn_eq_of_even_sub' ⟨-m * t, by ring⟩
      map_grading := fun q y hy ↦ by
        split_ifs
        · exact hy
        · exact parityMap_mem M.grading hy
      map_d := LinearMap.ext fun y ↦ by
        split_ifs with hk
        · rcases hk with ⟨t, rfl⟩
          change M.d y = ((t + t).negOnePow : ℤ) • M.d y
          rw [Int.negOnePow_even _ ⟨t, rfl⟩, Units.val_one, one_zsmul]
        · induction y using DirectSum.Decomposition.inductionOn M.grading with
          | zero => simp
          | add _ _ h1 h2 => simp only [LinearMap.coe_comp, Function.comp_apply, map_add, h1, h2]
          | @homogeneous q y =>
            change parityMap M.grading (M.d y.1) = (k.negOnePow : ℤ) • M.d (parityMap M.grading y.1)
            rw [parityMap_of_mem M.grading (M.d_mem q y.1 y.2), parityMap_of_mem M.grading y.2,
              map_zsmul, smul_smul, Int.negOnePow_succ, Units.val_neg]
            rcases Int.not_even_iff_odd.mp hk with ⟨t, rfl⟩
            rw [show (2 * t + 1).negOnePow = -1 from Int.negOnePow_odd _ ⟨t, rfl⟩,
              Units.val_neg, Units.val_one, neg_one_mul] }
  let g : parityTwistMod k M ⟶ M :=
    { toFun := f.toFun
      map_smul := fun y a ↦ by
        have := congrArg f.toFun (f.map_smul (f.toFun y) a)
        have hinv : ∀ z : M.M, f.toFun (f.toFun z) = z := fun z ↦ by
          dsimp only [f]; split_ifs
          · rfl
          · exact parityMap_invol M.grading z
        have h1 := congrArg f.toFun (f.map_smul (f.toFun y) a)
        exact (congrArg (fun z ↦ f.toFun (@SMul.smul _ _ (parityTwistMod k M).rmodule.toSMul (op a) z))
          (hinv y)).symm.trans (h1.symm.trans (hinv _))
      map_grading := f.map_grading
      map_d := LinearMap.ext fun y ↦ by
        have hinv : ∀ z : M.M, f.toFun (f.toFun z) = z := fun z ↦ by
          dsimp only [f]; split_ifs
          · rfl
          · exact parityMap_invol M.grading z
        have h1 := congrArg f.toFun (LinearMap.congr_fun f.map_d (f.toFun y))
        simp only [LinearMap.coe_comp, Function.comp_apply, hinv] at h1 ⊢
        exact h1.symm }
  have e : M ≅ parityTwistMod k M :=
    { hom := f, inv := g
      hom_inv_id := Hom.ext (LinearMap.ext fun z ↦ by dsimp [f, g]; split_ifs <;> [rfl; exact parityMap_invol _ z])
      inv_hom_id := Hom.ext (LinearMap.ext fun z ↦ by dsimp [f, g]; split_ifs <;> [rfl; exact parityMap_invol _ z]) }
  exact (acyclic' A).leftOrthogonal.prop_of_iso ((toHomotopyCategory A).mapIso e) hM

/-! ### Part 6b: Relating `twistHomCx` and locality against `shuffleTestR k i` -/

section TwistEvalR

variable {R : Type} [CommRing R] {n₁ n₂ : ℕ}
  [Q₁ : Quiver.{0} (Fin n₁)] [Q₂ : Quiver.{0} (Fin n₂)]
  (D₁ : QuiverDGData R (n := n₁)) (D₂ : QuiverDGData R (n := n₂))
  (isPin₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → Bool)
  (isPin₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → Bool)
  (hpf₁ : ∀ {i j : Fin n₁} (e : Q₁.Hom i j), IsPinFree isPin₁ (D₁.boundary e))
  (hpf₂ : ∀ {i j : Fin n₂} (e : Q₂.Hom i j), IsPinFree isPin₂ (D₂.boundary e))

private lemma eL_comm_iR (i : Fin n₁) (y : pathAlgebra R (Fin n₂)) :
    (shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom y *
        (shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom (vertexIdempotent R i) =
      (shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom (vertexIdempotent R i) *
        (shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom y := by
  induction y using DirectSum.Decomposition.inductionOn D₂.algebra.grading with
  | zero => simp
  | add _ _ h1 h2 => simp only [map_add, add_mul, mul_add, h1, h2]
  | @homogeneous dy y =>
    have hpf : IsPinFree isPin₁ (vertexIdempotent R i) := HasPinCount.vertexIdempotent isPin₁ i
    have hc := shuffleInclL2_comm_R2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂
      (vertexIdempotent_mem_gradeBy_zero D₁.degree i) y.2 (Or.inl hpf)
    simpa only [zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul] using hc

private lemma iR_e_comm_iL (v : Fin n₂) (x : pathAlgebra R (Fin n₁)) :
    (shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom (vertexIdempotent R v) *
        (shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom x =
      (shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom x *
        (shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom (vertexIdempotent R v) := by
  induction x using DirectSum.Decomposition.inductionOn D₁.algebra.grading with
  | zero => simp
  | add _ _ h1 h2 => simp only [map_add, add_mul, mul_add, h1, h2]
  | @homogeneous dx x =>
    have hpf : IsPinFree isPin₂ (vertexIdempotent R v) := HasPinCount.vertexIdempotent isPin₂ v
    have hc := shuffleInclL2_comm_R2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂
      x.2 (vertexIdempotent_mem_gradeBy_zero D₂.degree v) (Or.inr hpf)
    simpa only [mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul] using hc

private lemma eL_d_eq_zero (i : Fin n₁) :
    (shuffleB D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).d
      ((shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom (vertexIdempotent R i)) = 0 := by
  rw [← (shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).map_d]
  exact (congrArg _ (liftDerivation_vertexIdempotent R D₁.degree D₁.boundary i)).trans (map_zero _)

private lemma iR_e_d_eq_zero (v : Fin n₂) :
    (shuffleB D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).d
      ((shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom (vertexIdempotent R v)) = 0 := by
  rw [← (shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).map_d]
  exact (congrArg _ (liftDerivation_vertexIdempotent R D₂.degree D₂.boundary v)).trans (map_zero _)

private lemma shuffleTestR_delta_eq {ι : Type} (T : ι → DrinfeldTest D₂)
    (k : ι) (i : Fin n₁) (a b : Fin (T k).size) :
    (shuffleTestR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T k i).δ a b =
      (shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom (vertexIdempotent R i) *
        (shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom ((T k).δ a b) := by
  let eS : (shuffleB D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).A :=
    Finsupp.single (shuffleNil2 isPin₁ isPin₂ i ((T k).v b)) (1 : R)
  change (shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom ((T k).δ a b) * eS = _
  rw [show eS = _ * _ from (shuffleInclL2_idem_mul_inclR2_idem D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ i ((T k).v b)).symm,
    ← mul_assoc, eL_comm_iR, mul_assoc, ← map_mul, (T k).δ_right a b]

private lemma eL_sum_eq_one :
    ∑ i : Fin n₁, (shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom (vertexIdempotent R i) = 1 := by
  rw [← map_sum, ← one_def, map_one]

/-- Evaluation map from `TwistCol.module (shuffleTestR k i)` to a right DG `B`-module `Q`. -/
private def twistEvalR {ι : Type} (T : ι → DrinfeldTest D₂)
    (Q : DifferentialGradedModule.{0, 0, 0} (shuffleB D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂))
    (k : ι) (i : Fin n₁) (y : Fin (T k).size → Q.M) :
    (TwistCol.module (shuffleTestR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T k i)).M →ₗ[R] Q.M where
  toFun x := ∑ a, op (TwistCol.ent _ x a) • y a
  map_add' x z := by
    simp only [TwistCol.ent_add, Pi.add_apply, MulOpposite.op_add, add_smul, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    exact op_rsmul_smul' r _ _

private lemma twistEvalR_mem {ι : Type} (T : ι → DrinfeldTest D₂)
    (Q : DifferentialGradedModule.{0, 0, 0} (shuffleB D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂))
    (k : ι) (i : Fin n₁) {p : ℤ} {y : Fin (T k).size → Q.M}
    (hy : y ∈ twistHomGr (restrictScalars (shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂) Q) (T k) p) :
    twistEvalR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T Q k i y ∈
      HomogeneousMap (shuffleB D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂)
        (TwistCol.module (shuffleTestR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T k i)) Q p := by
  refine ⟨fun q x hx ↦ ?_, fun r x ↦ ?_⟩
  · change ∑ a, op (TwistCol.ent (shuffleTestR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T k i) x a) • y a ∈ Q.grading (q + p)
    refine Submodule.sum_mem _ fun a _ ↦ ?_
    exact Q.mem_grading_congr (by omega)
      (Q.smul_mem ((T k).deg a + p) (q - (T k).deg a) (y a)
        (TwistCol.ent (shuffleTestR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T k i) x a) (hy a).1 (hx a))
  · change ∑ a, op (TwistCol.ent _ (op r • x) a) • y a = op r • ∑ a, op (TwistCol.ent _ x a) • y a
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [TwistCol.ent_smul, MulOpposite.op_mul, mul_smul]

private lemma twistEvalR_hom_d {ι : Type} (T : ι → DrinfeldTest D₂)
    (Q : DifferentialGradedModule.{0, 0, 0} (shuffleB D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂))
    (k : ι) (i : Fin n₁) {p : ℤ} {y : Fin (T k).size → Q.M}
    (hy : y ∈ twistHomGr (restrictScalars (shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂) Q) (T k) p)
    (hyL : ∀ a, op ((shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom (vertexIdempotent R i)) • y a = y a)
    {q : ℤ} {x : (TwistCol.module (shuffleTestR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T k i)).M}
    (hx : x ∈ (TwistCol.module (shuffleTestR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T k i)).grading q) :
    Q.d (twistEvalR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T Q k i y x) -
        (p.negOnePow : ℤ) • twistEvalR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T Q k i y
          ((TwistCol.module (shuffleTestR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T k i)).d x) =
      twistEvalR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T Q k i
        (twistHomD (restrictScalars (shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂) Q) (T k) y) x := by
  let B := shuffleB D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂
  let iR := shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂
  simp only [twistEvalR, LinearMap.coe_mk, AddHom.coe_mk, map_sum, Finset.smul_sum]
  have hleib : ∀ a, Q.d (op (TwistCol.ent (shuffleTestR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T k i) x a) • y a) =
      op (TwistCol.ent (shuffleTestR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T k i) x a) • Q.d (y a) +
      (((T k).deg a + p).negOnePow : ℤ) • (op (B.d (TwistCol.ent (shuffleTestR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T k i) x a)) • y a) :=
    fun a ↦ Q.leibniz _ _ _ _ (hy a).1 (hx a)
  simp_rw [hleib]
  simp only [Finset.sum_add_distrib, TwistCol.ent_d, MulOpposite.op_add, add_smul, smul_add,
    TwistCol.sgn, sgn_add']
  have hdel_smul : ∀ c b, op ((shuffleTestR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T k i).δ c b) • y c =
      op (iR.toAlgebraHom ((T k).δ c b)) • y c := fun c b ↦ by
    rw [shuffleTestR_delta_eq, MulOpposite.op_mul, mul_smul, hyL c]
  have hdbl : ∑ j, (p.negOnePow : ℤ) • ∑ b, op ((shuffleTestR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T k i).δ j b *
        TwistCol.ent (shuffleTestR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T k i) x b) • y j =
      ∑ b, op (TwistCol.ent (shuffleTestR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T k i) x b) •
        ((p.negOnePow : ℤ) • ∑ j, op (iR.toAlgebraHom ((T k).δ j b)) • y j) := by
    simp_rw [Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [MulOpposite.op_mul, mul_smul, hdel_smul j b, smul_comm]
  have hsum1 : ∀ x1, op (∑ x2, (shuffleTestR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T k i).δ x1 x2 *
        TwistCol.ent (shuffleTestR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T k i) x x2) • y x1 =
      ∑ x2, op ((shuffleTestR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T k i).δ x1 x2 *
        TwistCol.ent (shuffleTestR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T k i) x x2) • y x1 := fun x1 ↦ by
    rw [Finset.op_sum, Finset.sum_smul]
  have hsum2 : ∀ x1, op (((T k).deg x1).negOnePow.1 • B.d (TwistCol.ent (shuffleTestR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T k i) x x1)) • y x1 =
      (((T k).deg x1).negOnePow : ℤ) • op (B.d (TwistCol.ent (shuffleTestR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T k i) x x1)) • y x1 := fun x1 ↦ by
    change ((((T k).deg x1).negOnePow : ℤ) • op (B.d (TwistCol.ent (shuffleTestR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T k i) x x1))) • y x1 = _
    rw [smul_assoc]
  have hs : ∀ a, (((T k).deg a).negOnePow : ℤ) * (p.negOnePow : ℤ) =
      (p.negOnePow : ℤ) * (((T k).deg a).negOnePow : ℤ) := fun _ ↦ mul_comm _ _
  have htd := fun b ↦ twistHomD_apply_of_mem (restrictScalars (shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂) Q) (T k) hy b
  simp_rw [htd]
  change (∑ a, op (TwistCol.ent (shuffleTestR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T k i) x a) • Q.d (y a) +
      ∑ a, ((((T k).deg a).negOnePow : ℤ) * (p.negOnePow : ℤ)) •
        op (B.d (TwistCol.ent (shuffleTestR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T k i) x a)) • y a) -
    (∑ x1, (p.negOnePow : ℤ) • op (∑ x2, (shuffleTestR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T k i).δ x1 x2 *
        TwistCol.ent (shuffleTestR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T k i) x x2) • y x1 +
      ∑ x1, (p.negOnePow : ℤ) • op (((T k).deg x1).negOnePow.1 •
        B.d (TwistCol.ent (shuffleTestR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T k i) x x1)) • y x1) =
    ∑ b, op (TwistCol.ent (shuffleTestR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T k i) x b) •
      (Q.d (y b) - (p.negOnePow : ℤ) • ∑ j, op (iR.toAlgebraHom ((T k).δ j b)) • y j)
  simp_rw [hs, hsum1, hsum2, smul_smul, smul_sub, Finset.sum_sub_distrib, ← hdbl]
  abel

private lemma twistEvalR_gen {ι : Type} (T : ι → DrinfeldTest D₂)
    (Q : DifferentialGradedModule.{0, 0, 0} (shuffleB D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂))
    (k : ι) (i : Fin n₁) {y : Fin (T k).size → Q.M}
    (hyL : ∀ a, op ((shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom (vertexIdempotent R i)) • y a = y a)
    (hyR : ∀ a, op ((shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom (vertexIdempotent R ((T k).v a))) • y a = y a)
    (a : Fin (T k).size) :
    twistEvalR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T Q k i y
      (TwistCol.gen (shuffleTestR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T k i) a) = y a := by
  simp only [twistEvalR, LinearMap.coe_mk, AddHom.coe_mk, TwistCol.ent_gen,
    Pi.single_apply, apply_ite op, MulOpposite.op_zero, zero_smul, ite_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  let eS : (shuffleB D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).A :=
    Finsupp.single (shuffleNil2 isPin₁ isPin₂ i ((T k).v a)) (1 : R)
  change op eS • y a = y a
  rw [show eS = _ * _ from (shuffleInclL2_idem_mul_inclR2_idem D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ i ((T k).v a)).symm,
    MulOpposite.op_mul, mul_smul, hyL a, hyR a]

private lemma shuffle_twistHomCx_acyclic_of_local {ι : Type} (T : ι → DrinfeldTest D₂)
    (Q : DifferentialGradedModule.{0, 0, 0} (shuffleB D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂))
    (k : ι)
    (hloc : ∀ (i : Fin n₁) (m : ℤ)
      (F : TwistCol.module (shuffleTestR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T k i) ⟶ Q.shift m),
      (toHomotopyCategory (shuffleB D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂)).map F = 0) :
    (twistHomCx (restrictScalars (shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂) Q) (T k)).Acyclic := by
  let B := shuffleB D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂
  let iL := shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂
  let iR := shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂
  let QR := restrictScalars iR Q
  intro m z hz hdz
  let z0 : Fin (T k).size → Q.M := z
  let p := m + 1
  have hz' : z ∈ twistHomGr QR (T k) p := hz
  have hpiece : ∀ i : Fin n₁, ∃ wi : Fin (T k).size → Q.M,
      wi ∈ twistHomGr QR (T k) m ∧
      twistHomD QR (T k) wi = fun a ↦ op (iL.toAlgebraHom (vertexIdempotent R i)) • z0 a := by
    intro i
    let eL : B.A := iL.toAlgebraHom (vertexIdempotent R i)
    let zi : Fin (T k).size → Q.M := fun a ↦ op eL • z0 a
    have heL_mem : eL ∈ B.grading 0 := iL.map_grading 0 _ (vertexIdempotent_mem_gradeBy_zero D₁.degree i)
    have hziL : ∀ a, op eL • zi a = zi a := fun a ↦ by
      dsimp only [zi, eL]
      rw [← mul_smul, ← MulOpposite.op_mul, ← map_mul, vertexIdempotent_mul_self]
    have hzi : zi ∈ twistHomGr QR (T k) p := fun a ↦ by
      refine ⟨?_, ?_⟩
      · change op eL • z0 a ∈ Q.grading ((T k).deg a + p)
        exact Q.mem_grading_congr (by omega) (Q.smul_mem ((T k).deg a + p) 0 (z0 a) eL (hz' a).1 heL_mem)
      · change op (iR.toAlgebraHom (vertexIdempotent R ((T k).v a))) • (op eL • z0 a) = op eL • z0 a
        rw [← mul_smul, ← MulOpposite.op_mul, ← eL_comm_iR, MulOpposite.op_mul, mul_smul]
        exact congrArg (op eL • ·) (hz' a).2
    have hdzi : twistHomD QR (T k) zi = 0 := by
      funext b
      rw [Pi.zero_apply, twistHomD_apply_of_mem QR (T k) hzi b]
      have hd0 : twistHomD QR (T k) z b = 0 := congrArg (· b) hdz
      rw [twistHomD_apply_of_mem QR (T k) hz' b] at hd0
      change Q.d (op eL • z0 b) - (p.negOnePow : ℤ) • ∑ c, op (iR.toAlgebraHom ((T k).δ c b)) • (op eL • z0 c) = 0
      rw [Q.leibniz _ 0 (z0 b) eL (hz' b).1 heL_mem, eL_d_eq_zero, MulOpposite.op_zero, zero_smul, smul_zero, add_zero]
      have hcomm : ∑ c, op (iR.toAlgebraHom ((T k).δ c b)) • (op eL • z0 c) =
          op eL • ∑ c, op (iR.toAlgebraHom ((T k).δ c b)) • z0 c := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [← mul_smul, ← MulOpposite.op_mul, ← eL_comm_iR, MulOpposite.op_mul, mul_smul]
      have hd0' : Q.d (z0 b) - (p.negOnePow : ℤ) • ∑ c, op (iR.toAlgebraHom ((T k).δ c b)) • z0 c = 0 := hd0
      rw [hcomm, ← smul_comm (op eL), ← smul_sub, hd0', smul_zero]
    let tR := shuffleTestR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T k i
    have hf_mem := twistEvalR_mem D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T Q k i hzi
    let F : TwistCol.module tR ⟶ Q.shift p :=
      { toFun := twistEvalR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T Q k i zi
        map_smul := fun x a ↦ hf_mem.2 a x
        map_grading := fun q x hx ↦ hf_mem.1 q x hx
        map_d := LinearMap.ext fun x ↦ by
          induction x using DirectSum.Decomposition.inductionOn (TwistCol.module tR).grading with
          | zero => simp
          | add u v hu hv =>
            simp only [LinearMap.coe_comp, Function.comp_apply, map_add] at hu hv ⊢
            exact congrArg₂ (· + ·) hu hv
          | @homogeneous q x =>
            rw [LinearMap.comp_apply, LinearMap.comp_apply]
            change twistEvalR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T Q k i zi ((TwistCol.module tR).d x.1) =
              p.negOnePow • Q.d (twistEvalR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T Q k i zi x.1)
            rw [Units.smul_def]
            have h := twistEvalR_hom_d D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T Q k i hzi hziL x.2
            rw [hdzi, show twistEvalR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T Q k i 0 x.1 = 0 by simp [twistEvalR],
              sub_eq_zero] at h
            rw [h, sgn_smul_smul'] }
    have hF0 : (toHomotopyCategory B).map F = (toHomotopyCategory B).map (0 : TwistCol.module tR ⟶ Q.shift p) := by
      rw [hloc i p F, Functor.map_zero]
    obtain ⟨c, hc⟩ := (toHomotopyCategory_map_eq_iff_exists_homogeneousMapDifferential B
      (f := ⟨twistEvalR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T Q k i zi, hf_mem⟩) (g := 0) rfl rfl).mp hF0
    have hpm : p - 1 = m := by omega
    let wi : Fin (T k).size → Q.M := fun a ↦ c.1 (TwistCol.gen tR a)
    have hwi_f : ∀ a, op (eL * iR.toAlgebraHom (vertexIdempotent R ((T k).v a))) • wi a = wi a := fun a ↦ by
      rw [shuffleInclL2_idem_mul_inclR2_idem]
      exact (c.2.2 _ _).symm.trans (congrArg c.1 ((TwistCol.basis tR).gen_f a))
    have hwiL : ∀ a, op eL • wi a = wi a := fun a ↦ by
      conv_lhs => rw [← hwi_f a]
      rw [← mul_smul, ← MulOpposite.op_mul, mul_assoc, eL_comm_iR, ← mul_assoc, ← map_mul,
        vertexIdempotent_mul_self, hwi_f a]
    have hwiR : ∀ a, op (iR.toAlgebraHom (vertexIdempotent R ((T k).v a))) • wi a = wi a := fun a ↦ by
      conv_lhs => rw [← hwi_f a]
      rw [← mul_smul, ← MulOpposite.op_mul, mul_assoc, ← map_mul, vertexIdempotent_mul_self, hwi_f a]
    have hwi : wi ∈ twistHomGr QR (T k) m := fun a ↦
      ⟨Q.mem_grading_congr (by dsimp [TwistCol.basis, tR, shuffleTestR]; omega)
        (c.2.1 _ _ ((TwistCol.basis tR).gen_mem a)), hwiR a⟩
    refine ⟨wi, hwi, ?_⟩
    have hcw : c.1 = twistEvalR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T Q k i wi := LinearMap.ext fun x ↦ by
      conv_lhs => rw [← (TwistCol.basis tR).expand x]
      simp only [map_sum, c.2.2]; rfl
    funext a
    have hca := LinearMap.congr_fun hc (TwistCol.gen tR a)
    change Q.d (c.1 _) - DifferentialGraded.gradedSign R (p - 1) • c.1 _ =
      twistEvalR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T Q k i zi (TwistCol.gen tR a) - 0 at hca
    rw [sub_zero, ← DifferentialGraded.intCast_negOnePow, Int.cast_smul_eq_zsmul, hcw, hpm] at hca
    have hhom := twistEvalR_hom_d D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T Q k i hwi hwiL
      (x := TwistCol.gen tR a) ((TwistCol.basis tR).gen_mem a)
    have hca' : twistEvalR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T Q k i (twistHomD QR (T k) wi) (TwistCol.gen tR a) =
        twistEvalR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T Q k i zi (TwistCol.gen tR a) := hhom.symm.trans hca
    let dwi0 : Fin (T k).size → Q.M := twistHomD QR (T k) wi
    have hdwiL : ∀ b, op eL • dwi0 b = dwi0 b := fun b ↦ by
      change op eL • (show Q.M from twistHomD QR (T k) wi b) = _
      have htw := twistHomD_apply_of_mem QR (T k) hwi b
      change dwi0 b = Q.d (wi b) - (m.negOnePow : ℤ) • ∑ j, op (iR.toAlgebraHom ((T k).δ j b)) • wi j at htw
      change op eL • dwi0 b = dwi0 b
      rw [htw, smul_sub, smul_comm (op eL), Finset.smul_sum]
      congr 1
      · have := Q.leibniz _ 0 (wi b) eL (hwi b).1 heL_mem
        rw [eL_d_eq_zero, MulOpposite.op_zero, zero_smul, smul_zero, add_zero, hwiL b] at this
        exact this.symm
      · congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← mul_smul, ← MulOpposite.op_mul, eL_comm_iR, MulOpposite.op_mul, mul_smul, hwiL j]
    rw [twistEvalR_gen D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T Q k i hdwiL
        (fun b ↦ (twistHomD_mem QR (T k) hwi b).2),
      twistEvalR_gen D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T Q k i hziL (fun b ↦ (hzi b).2)] at hca'
    exact hca'
  choose w hw hdw using hpiece
  refine ⟨∑ i, w i, Submodule.sum_mem _ fun i _ ↦ hw i, ?_⟩
  rw [map_sum]
  funext a
  have hdwa : ∀ i, twistHomD QR (T k) (w i) a = op (iL.toAlgebraHom (vertexIdempotent R i)) • z0 a :=
    fun i ↦ congrArg (· a) (hdw i)
  rw [Finset.sum_apply]
  change ∑ c, twistHomD QR (T k) (w c) a = z0 a
  simp only [hdwa, ← Finset.sum_smul, ← Finset.op_sum]
  rw [show ∑ x, iL.toAlgebraHom (vertexIdempotent R x) = 1 from eL_sum_eq_one D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂,
    op_one, one_smul]

private lemma shuffle_toHomotopyCategory_eq_zero_of_twistHomCx_acyclic {ι : Type} (T : ι → DrinfeldTest D₂)
    (Q : DifferentialGradedModule.{0, 0, 0} (shuffleB D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂))
    (k : ι) (i : Fin n₁)
    (hac : (twistHomCx (restrictScalars (shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂) Q) (T k)).Acyclic)
    (p : ℤ) (F : TwistCol.module (shuffleTestR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T k i) ⟶ Q.shift p) :
    (toHomotopyCategory (shuffleB D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂)).map F = 0 := by
  let B := shuffleB D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂
  let iL := shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂
  let iR := shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂
  let QR := restrictScalars iR Q
  let eL := iL.toAlgebraHom (vertexIdempotent R i)
  have heL_mem : eL ∈ B.grading 0 := iL.map_grading 0 _ (vertexIdempotent_mem_gradeBy_zero D₁.degree i)
  let tR := shuffleTestR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T k i
  let z : Fin (T k).size → Q.M := fun a ↦ F.toFun (TwistCol.gen tR a)
  have hz_f : ∀ a, op (eL * iR.toAlgebraHom (vertexIdempotent R ((T k).v a))) • z a = z a := fun a ↦ by
    rw [shuffleInclL2_idem_mul_inclR2_idem]
    exact (F.map_smul _ _).symm.trans (congrArg F.toFun ((TwistCol.basis tR).gen_f a))
  have hzL : ∀ a, op eL • z a = z a := fun a ↦ by
    conv_lhs => rw [← hz_f a]
    rw [← mul_smul, ← MulOpposite.op_mul, mul_assoc, eL_comm_iR, ← mul_assoc, ← map_mul,
      vertexIdempotent_mul_self, hz_f a]
  have hzR : ∀ a, op (iR.toAlgebraHom (vertexIdempotent R ((T k).v a))) • z a = z a := fun a ↦ by
    conv_lhs => rw [← hz_f a]
    rw [← mul_smul, ← MulOpposite.op_mul, mul_assoc, ← map_mul, vertexIdempotent_mul_self, hz_f a]
  have hz : z ∈ twistHomGr QR (T k) p := fun a ↦ ⟨F.map_grading _ _ ((TwistCol.basis tR).gen_mem a), hzR a⟩
  have hF : F.toFun = twistEvalR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T Q k i z := LinearMap.ext fun x ↦ by
    conv_lhs => rw [← (TwistCol.basis tR).expand x]
    simp only [map_sum, F.map_smul]; rfl
  let dz0 : Fin (T k).size → Q.M := twistHomD QR (T k) z
  have hdzL : ∀ b, op eL • dz0 b = dz0 b := fun b ↦ by
    have htw := twistHomD_apply_of_mem QR (T k) hz b
    change dz0 b = Q.d (z b) - (p.negOnePow : ℤ) • ∑ j, op (iR.toAlgebraHom ((T k).δ j b)) • z j at htw
    rw [htw, smul_sub, smul_comm (op eL), Finset.smul_sum]
    congr 1
    · have := Q.leibniz _ 0 (z b) eL (hz b).1 heL_mem
      rw [eL_d_eq_zero, MulOpposite.op_zero, zero_smul, smul_zero, add_zero, hzL b] at this
      exact this.symm
    · congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← mul_smul, ← MulOpposite.op_mul, eL_comm_iR, MulOpposite.op_mul, mul_smul, hzL j]
  have hdz : twistHomD QR (T k) z = 0 := by
    funext a
    have h := twistEvalR_hom_d D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T Q k i hz hzL ((TwistCol.basis tR).gen_mem a)
    have hgen : twistEvalR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T Q k i dz0 (TwistCol.gen tR a) = dz0 a :=
      twistEvalR_gen D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T Q k i hdzL (fun b ↦ (twistHomD_mem QR (T k) hz b).2) a
    rw [Pi.zero_apply, show twistHomD QR (T k) z a = dz0 a from rfl, ← hgen]
    have h' : Q.d (twistEvalR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T Q k i z (TwistCol.gen tR a)) -
        (p.negOnePow : ℤ) • twistEvalR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T Q k i z
          ((TwistCol.module tR).d (TwistCol.gen tR a)) =
        twistEvalR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T Q k i dz0 (TwistCol.gen tR a) := h
    rw [← h', ← hF, sub_eq_zero]
    have hfd := LinearMap.congr_fun F.map_d (TwistCol.gen tR a)
    rw [LinearMap.comp_apply, LinearMap.comp_apply] at hfd
    change F.toFun _ = p.negOnePow • Q.d (F.toFun _) at hfd
    rw [Units.smul_def] at hfd
    have hfd' := congrArg ((p.negOnePow : ℤ) • ·) hfd
    rw [sgn_smul_smul'] at hfd'
    exact hfd'.symm
  obtain ⟨w, hw, hdw⟩ := hac (p - 1) z (by rwa [sub_add_cancel]) hdz
  let w0 : Fin (T k).size → Q.M := w
  let w' : Fin (T k).size → Q.M := fun a ↦ op eL • w0 a
  have hw'L : ∀ a, op eL • w' a = w' a := fun a ↦ by
    dsimp only [w', eL]; rw [← mul_smul, ← MulOpposite.op_mul, ← map_mul, vertexIdempotent_mul_self]
  have hw' : w' ∈ twistHomGr QR (T k) (p - 1) := fun a ↦ by
    refine ⟨?_, ?_⟩
    · change op eL • w0 a ∈ Q.grading ((T k).deg a + (p - 1))
      exact Q.mem_grading_congr (by omega) (Q.smul_mem ((T k).deg a + (p - 1)) 0 (w0 a) eL (hw a).1 heL_mem)
    · change op (iR.toAlgebraHom (vertexIdempotent R ((T k).v a))) • (op eL • w0 a) = op eL • w0 a
      rw [← mul_smul, ← MulOpposite.op_mul, ← eL_comm_iR, MulOpposite.op_mul, mul_smul]
      exact congrArg (op eL • ·) (hw a).2
  have hdw' : twistHomD QR (T k) w' = z := by
    funext b
    rw [twistHomD_apply_of_mem QR (T k) hw' b]
    have hb := congrArg (· b) hdw
    rw [twistHomD_apply_of_mem QR (T k) hw b] at hb
    change Q.d (op eL • w0 b) - ((p - 1).negOnePow : ℤ) • ∑ j, op (iR.toAlgebraHom ((T k).δ j b)) • (op eL • w0 j) = z b
    rw [Q.leibniz _ 0 (w0 b) eL (hw b).1 heL_mem, eL_d_eq_zero, MulOpposite.op_zero, zero_smul, smul_zero, add_zero]
    have hcomm : ∑ j, op (iR.toAlgebraHom ((T k).δ j b)) • (op eL • w0 j) =
        op eL • ∑ j, op (iR.toAlgebraHom ((T k).δ j b)) • w0 j := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [← mul_smul, ← MulOpposite.op_mul, ← eL_comm_iR, MulOpposite.op_mul, mul_smul]
    have hb' : Q.d (w0 b) - ((p - 1).negOnePow : ℤ) • ∑ j, op (iR.toAlgebraHom ((T k).δ j b)) • w0 j = z b := hb
    rw [hcomm, ← smul_comm (op eL), ← smul_sub, hb', hzL b]
  have h0 : (toHomotopyCategory B).map F = (toHomotopyCategory B).map (0 : TwistCol.module tR ⟶ Q.shift p) := by
    refine (toHomotopyCategory_map_eq_iff_exists_homogeneousMapDifferential B
      (f := ⟨twistEvalR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T Q k i z,
        twistEvalR_mem D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T Q k i hz⟩) (g := 0) hF rfl).mpr
      ⟨⟨twistEvalR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T Q k i w',
        twistEvalR_mem D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T Q k i hw'⟩, LinearMap.ext fun x ↦ ?_⟩
    induction x using DirectSum.Decomposition.inductionOn (TwistCol.module tR).grading with
    | zero => simp
    | add u v hu hv =>
      change Q.d _ - _ = _ at hu hv ⊢
      simp only [map_add, smul_add, sub_zero] at hu hv ⊢
      rw [show ∀ a b c d : Q.M, (a + b) - (c + d) = (a - c) + (b - d) from fun _ _ _ _ ↦ by abel, hu, hv]
    | @homogeneous q x =>
      change Q.d (twistEvalR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T Q k i w' x.1) -
          DifferentialGraded.gradedSign R (p - 1) •
            twistEvalR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T Q k i w' _ =
        twistEvalR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T Q k i z x.1 - 0
      rw [sub_zero, ← DifferentialGraded.intCast_negOnePow, Int.cast_smul_eq_zsmul]
      exact (twistEvalR_hom_d D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T Q k i hw' hw'L x.2).trans
        (congrArg (fun u ↦ twistEvalR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T Q k i u x.1) hdw')
  rwa [Functor.map_zero] at h0

private lemma twistHomCx_restrict_shuffleDrinR_acyclic {ι : Type} (T : ι → DrinfeldTest D₂)
    (hTpf : ∀ k a b, IsPinFree isPin₂ ((T k).δ a b))
    (X : DifferentialGradedModule.{0, 0, 0} (shuffleS D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf))
    (k : ι) :
    (twistHomCx (restrictScalars (shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂)
      (restrictScalars (shuffleDrinRHom D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf) X)) (T k)).Acyclic := by
  let iR := shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂
  let φ := shuffleDrinRHom D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf
  let iRS := @shuffleInclR2 R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ (drinIsPin D₂ isPin₂ T)
    hpf₁ (fun {_ _} e ↦ drinIsPinFree D₂ isPin₂ hpf₂ T hTpf e)
  let M₁ := restrictScalars iR (restrictScalars φ X)
  let M₂ := restrictScalars (drinHom T) (restrictScalars iRS X)
  have hact : ∀ (a : D₂.algebra.A) (x : X.M),
      @SMul.smul _ _ M₁.rmodule.toSMul (op a) x = @SMul.smul _ _ M₂.rmodule.toSMul (op a) x := fun a x ↦ by
    have hcomp := congrArg (fun f : D₂.algebra.Hom _ ↦ f.toAlgebraHom a)
      (shuffleDrinRHom_comp_inclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf)
    exact congrArg (fun s ↦ @SMul.smul _ _ X.rmodule.toSMul (op s) x) hcomp
  have hac2 := twistHomCx_restrict_acyclic T (restrictScalars iRS X) k
  intro m z hz hdz
  have hz2 : z ∈ twistHomGr M₂ (T k) (m + 1) := fun a ↦ ⟨(hz a).1, (hact _ _).symm.trans (hz a).2⟩
  have hdz2 : twistHomD M₂ (T k) z = 0 := by
    funext b
    rw [twistHomD_apply_of_mem M₂ (T k) hz2 b]
    have h1 := congrArg (· b) hdz
    rw [twistHomD_apply_of_mem M₁ (T k) hz b] at h1
    rw [← h1]; congr 2; exact Finset.sum_congr rfl fun c _ ↦ (hact _ _).symm
  obtain ⟨w, hw, hdw⟩ := hac2 m z hz2 hdz2
  refine ⟨w, fun a ↦ ⟨(hw a).1, (hact _ _).trans (hw a).2⟩, ?_⟩
  funext b
  rw [twistHomD_apply_of_mem M₁ (T k) (fun a ↦ ⟨(hw a).1, (hact _ _).trans (hw a).2⟩) b]
  have h1 := congrArg (· b) hdw
  rw [twistHomD_apply_of_mem M₂ (T k) hw b] at h1
  rw [← h1]; congr 2; exact Finset.sum_congr rfl fun c _ ↦ hact _ _

end TwistEvalR

/-! ### Part 6c: Strict lift of local K-projective `B`-modules to `S`-modules -/

section StrictLift

variable {R : Type} [CommRing R] {n₁ n₂ : ℕ}
  [Q₁ : Quiver.{0} (Fin n₁)] [Q₂ : Quiver.{0} (Fin n₂)]
  (D₁ : QuiverDGData R (n := n₁)) (D₂ : QuiverDGData R (n := n₂))
  (isPin₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → Bool)
  (isPin₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → Bool)
  (hpf₁ : ∀ {i j : Fin n₁} (e : Q₁.Hom i j), IsPinFree isPin₁ (D₁.boundary e))
  (hpf₂ : ∀ {i j : Fin n₂} (e : Q₂.Hom i j), IsPinFree isPin₂ (D₂.boundary e))

private lemma iL_comm_iR_of_pinFree {dx dy : ℤ} {x : pathAlgebra R (Fin n₁)} {y : pathAlgebra R (Fin n₂)}
    (hx : x ∈ D₁.algebra.grading dx) (hy : y ∈ D₂.algebra.grading dy) (hpf : IsPinFree isPin₂ y) :
    (shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom x *
        (shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom y =
      ((dx * dy).negOnePow : ℤ) •
        ((shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom y *
          (shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom x) := by
  have hc := shuffleInclL2_comm_R2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ hx hy (Or.inr hpf)
  rw [hc, sgn_smul_smul']

private lemma iR_e_smul_idem (Q : DifferentialGradedModule.{0, 0, 0} (shuffleB D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂))
    (v : Fin n₂) (y : Q.M) :
    op ((shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom (vertexIdempotent R v)) •
      op ((shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom (vertexIdempotent R v)) • y =
    op ((shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom (vertexIdempotent R v)) • y := by
  rw [← mul_smul, ← MulOpposite.op_mul, ← map_mul, vertexIdempotent_mul_self]

private lemma d_iR_e_smul (Q : DifferentialGradedModule.{0, 0, 0} (shuffleB D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂))
    (v : Fin n₂) (y : Q.M) :
    Q.d (op ((shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom (vertexIdempotent R v)) • y) =
      op ((shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom (vertexIdempotent R v)) • Q.d y := by
  induction y using DirectSum.Decomposition.inductionOn Q.grading with
  | zero => simp
  | add _ _ h1 h2 => simp only [smul_add, map_add, h1, h2]
  | @homogeneous q y =>
    rw [Q.leibniz q 0 y.1 _ y.2 ((shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).map_grading 0 _
      (vertexIdempotent_mem_gradeBy_zero D₂.degree v)), iR_e_d_eq_zero, MulOpposite.op_zero,
      zero_smul, smul_zero, add_zero]

private def idempSub (Q : DifferentialGradedModule.{0, 0, 0} (shuffleB D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂))
    (v : Fin n₂) : Submodule R Q.M where
  carrier := { y | op ((shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom (vertexIdempotent R v)) • y = y }
  zero_mem' := smul_zero _
  add_mem' hx hy := by show _ = _; rw [smul_add, hx, hy]
  smul_mem' r x hx := by show _ = _; rw [smul_comm, hx]

private def idempGr (Q : DifferentialGradedModule.{0, 0, 0} (shuffleB D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂))
    (v : Fin n₂) (q : ℤ) : Submodule R (idempSub D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ Q v) :=
  (Q.grading q).comap (idempSub D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ Q v).subtype

private lemma idempGr_isInternal
    (Q : DifferentialGradedModule.{0, 0, 0} (shuffleB D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂)) (v : Fin n₂) :
    DirectSum.IsInternal (idempGr D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ Q v) := by
  classical
  let iR := shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨?_, eq_top_iff.mpr fun ⟨y, hy⟩ _ ↦ by
    have hproj : ∀ z : Q.M, (⟨op (iR.toAlgebraHom (vertexIdempotent R v)) • z,
        iR_e_smul_idem D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ Q v z⟩ : idempSub D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ Q v) ∈
        ⨆ q, idempGr D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ Q v q := fun z ↦ by
      induction z using DirectSum.Decomposition.inductionOn Q.grading with
      | zero =>
        refine Submodule.mem_iSup_of_mem 0 ?_
        change op (iR.toAlgebraHom (vertexIdempotent R v)) • (0 : Q.M) ∈ Q.grading 0; rw [smul_zero]; exact Submodule.zero_mem _
      | add z1 z2 h1 h2 =>
        have hsum : (⟨op (iR.toAlgebraHom (vertexIdempotent R v)) • (z1 + z2),
              iR_e_smul_idem D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ Q v (z1 + z2)⟩ :
            idempSub D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ Q v) =
            ⟨op (iR.toAlgebraHom (vertexIdempotent R v)) • z1,
              iR_e_smul_idem D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ Q v z1⟩ +
            ⟨op (iR.toAlgebraHom (vertexIdempotent R v)) • z2,
              iR_e_smul_idem D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ Q v z2⟩ := Subtype.ext (smul_add _ _ _)
        rw [hsum]; exact Submodule.add_mem _ h1 h2
      | @homogeneous q z =>
        refine Submodule.mem_iSup_of_mem q ?_
        exact Q.mem_grading_congr (by omega)
          (Q.smul_mem q 0 z.1 _ z.2 (iR.map_grading 0 _ (vertexIdempotent_mem_gradeBy_zero D₂.degree v)))
    simpa [show (⟨op (iR.toAlgebraHom (vertexIdempotent R v)) • y,
      iR_e_smul_idem D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ Q v y⟩ : idempSub D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ Q v) = ⟨y, hy⟩ from
      Subtype.ext hy] using hproj y⟩
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s f hf hsum m hm
  apply Subtype.ext
  have hQ := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero Q.grading).mp
    (DirectSum.Decomposition.isInternal Q.grading).submodule_iSupIndep
    s (fun q ↦ (f q).1) (fun q hq ↦ hf q hq)
    (by simpa [map_sum] using congrArg (idempSub D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ Q v).subtype hsum) m hm
  exact hQ

/-- Direct summand `Q · (1 ⊗ e_v)` as a right DG `D₁.algebra`-module. -/
private def idempSummand (Q : DifferentialGradedModule.{0, 0, 0} (shuffleB D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂))
    (v : Fin n₂) : DifferentialGradedModule.{0, 0, 0} D₁.algebra := by
  let iL := shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂
  let iR := shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂
  letI : DirectSum.Decomposition (idempGr D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ Q v) :=
    (idempGr_isInternal D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ Q v).chooseDecomposition
  letI : Module D₁.algebra.Aᵐᵒᵖ (idempSub D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ Q v) :=
    { smul := fun a y ↦ ⟨op (iL.toAlgebraHom a.unop) • y.1, by
        show op (iR.toAlgebraHom (vertexIdempotent R v)) • (op (iL.toAlgebraHom a.unop) • y.1) = _
        rw [← mul_smul, ← MulOpposite.op_mul, ← iR_e_comm_iL, MulOpposite.op_mul, mul_smul, y.2]⟩
      one_smul := fun y ↦ Subtype.ext (by change op (iL.toAlgebraHom 1) • y.1 = y.1; rw [map_one, op_one, one_smul])
      mul_smul := fun a b y ↦ Subtype.ext (by
        change op (iL.toAlgebraHom (b.unop * a.unop)) • y.1 = op (iL.toAlgebraHom a.unop) • op (iL.toAlgebraHom b.unop) • y.1
        rw [map_mul, MulOpposite.op_mul, mul_smul])
      smul_zero := fun _ ↦ Subtype.ext (smul_zero _)
      smul_add := fun _ _ _ ↦ Subtype.ext (smul_add _ _ _)
      add_smul := fun a b y ↦ Subtype.ext (by
        change op (iL.toAlgebraHom (a.unop + b.unop)) • y.1 = op (iL.toAlgebraHom a.unop) • y.1 + op (iL.toAlgebraHom b.unop) • y.1
        rw [map_add, MulOpposite.op_add, add_smul])
      zero_smul := fun y ↦ Subtype.ext (by
        change op (iL.toAlgebraHom 0) • y.1 = 0; rw [map_zero, MulOpposite.op_zero, zero_smul]) }
  haveI : IsScalarTower R D₁.algebra.Aᵐᵒᵖ (idempSub D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ Q v) :=
    ⟨fun r a y ↦ Subtype.ext (by
      change op (iL.toAlgebraHom (r • a.unop)) • y.1 = r • (op (iL.toAlgebraHom a.unop) • y.1)
      rw [map_smul]; exact op_rsmul_smul' r _ _)⟩
  exact
    { M := idempSub D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ Q v
      grading := idempGr D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ Q v
      d :=
        { toFun := fun y ↦ ⟨Q.d y.1, by
            show op (iR.toAlgebraHom (vertexIdempotent R v)) • Q.d y.1 = Q.d y.1
            rw [← d_iR_e_smul, y.2]⟩
          map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
          map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
      d_comp_d := LinearMap.ext fun y ↦ Subtype.ext (LinearMap.congr_fun Q.d_comp_d y.1)
      d_mem := fun q y hy ↦ Q.d_mem q y.1 hy
      smul_mem := fun q m y a hy ha ↦ Q.smul_mem q m y.1 (iL.toAlgebraHom a) hy (iL.map_grading m a ha)
      leibniz := fun q m y a hy ha ↦ Subtype.ext (by
        change Q.d (op (iL.toAlgebraHom a) • y.1) =
          op (iL.toAlgebraHom a) • Q.d y.1 + (q.negOnePow : ℤ) • (op (iL.toAlgebraHom (D₁.algebra.d a)) • y.1)
        rw [Q.leibniz q m y.1 (iL.toAlgebraHom a) hy (iL.map_grading m a ha), iL.map_d]) }

private lemma kProj_idempSummand
    (Q : DifferentialGradedModule.{0, 0, 0} (shuffleB D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂)) (v : Fin n₂)
    (hQL : (acyclic' D₁.algebra).leftOrthogonal
      ((toHomotopyCategory D₁.algebra).obj (restrictScalars (shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂) Q))) :
    (acyclic' D₁.algebra).leftOrthogonal
      ((toHomotopyCategory D₁.algebra).obj (idempSummand D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ Q v)) := by
  let iL := shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂
  let iR := shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂
  let ι : idempSummand D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ Q v ⟶ restrictScalars iL Q :=
    { toFun := (idempSub D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ Q v).subtype
      map_smul := fun _ _ ↦ rfl
      map_grading := fun _ _ hy ↦ hy
      map_d := rfl }
  let π : restrictScalars iL Q ⟶ idempSummand D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ Q v :=
    { toFun :=
        { toFun := fun z ↦ ⟨op (iR.toAlgebraHom (vertexIdempotent R v)) • (show Q.M from z),
            iR_e_smul_idem D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ Q v z⟩
          map_add' := fun _ _ ↦ Subtype.ext (smul_add _ _ _)
          map_smul' := fun _ _ ↦ Subtype.ext (smul_comm _ _ _) }
      map_smul := fun z a ↦ Subtype.ext (by
        let z0 : Q.M := z
        change op (iR.toAlgebraHom (vertexIdempotent R v)) • (op (iL.toAlgebraHom a) • z0) =
          op (iL.toAlgebraHom a) • (op (iR.toAlgebraHom (vertexIdempotent R v)) • z0)
        rw [← mul_smul, ← MulOpposite.op_mul, ← iR_e_comm_iL, MulOpposite.op_mul, mul_smul])
      map_grading := fun q z hz ↦ by
        let z0 : Q.M := z
        change op (iR.toAlgebraHom (vertexIdempotent R v)) • z0 ∈ Q.grading q
        exact Q.mem_grading_congr (by omega)
          (Q.smul_mem q 0 z0 _ hz (iR.map_grading 0 _ (vertexIdempotent_mem_gradeBy_zero D₂.degree v)))
      map_d := LinearMap.ext fun z ↦ Subtype.ext (d_iR_e_smul D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ Q v z).symm }
  have hcomp : ι ≫ π = 𝟙 (idempSummand D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ Q v) :=
    Hom.ext (LinearMap.ext fun y ↦ Subtype.ext y.2)
  rw [leftOrthogonal_acyclic_iff]
  intro N hN g
  have h0 : Homotopic (π ≫ g) 0 := (leftOrthogonal_acyclic_iff _).mp hQL N hN (π ≫ g)
  have hm := (CategoryTheory.Quotient.functor_map_eq_iff (homotopyRel D₁.algebra) (π ≫ g) 0).mpr h0
  refine (CategoryTheory.Quotient.functor_map_eq_iff (homotopyRel D₁.algebra) g 0).mp ?_
  calc (toHomotopyCategory D₁.algebra).map g
      = (toHomotopyCategory D₁.algebra).map (ι ≫ (π ≫ g)) := by rw [← Category.assoc, hcomp, Category.id_comp]
    _ = (toHomotopyCategory D₁.algebra).map ι ≫ (toHomotopyCategory D₁.algebra).map (π ≫ g) := Functor.map_comp _ _ _
    _ = (toHomotopyCategory D₁.algebra).map ι ≫ (toHomotopyCategory D₁.algebra).map 0 := by rw [hm]
    _ = (toHomotopyCategory D₁.algebra).map 0 := by rw [Functor.map_zero, Limits.comp_zero, Functor.map_zero]

private def twistHomSub (Q : DifferentialGradedModule.{0, 0, 0} (shuffleB D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂))
    (t : DrinfeldTest D₂) : Submodule R (Fin t.size → Q.M) where
  carrier := { y | ∀ b, op ((shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom (vertexIdempotent R (t.v b))) • y b = y b }
  zero_mem' _ := smul_zero _
  add_mem' hx hy b := by show _ = _; simp only [Pi.add_apply, smul_add, hx b, hy b]
  smul_mem' r x hx b := by show _ = _; simp only [Pi.smul_apply, smul_comm, hx b]

private def twistHomModGr (Q : DifferentialGradedModule.{0, 0, 0} (shuffleB D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂))
    (t : DrinfeldTest D₂) (p : ℤ) : Submodule R (twistHomSub D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ Q t) :=
  (twistHomGr (restrictScalars (shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂) Q) t p).comap
    (twistHomSub D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ Q t).subtype

private lemma twistHomModGr_isInternal
    (Q : DifferentialGradedModule.{0, 0, 0} (shuffleB D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂))
    (t : DrinfeldTest D₂) :
    DirectSum.IsInternal (twistHomModGr D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ Q t) := by
  classical
  let iR := shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂
  let QR := restrictScalars iR Q
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨?_, eq_top_iff.mpr fun ⟨y, hy⟩ _ ↦ by
    have hproj : ∀ z : Fin t.size → Q.M,
        (⟨fun b ↦ op (iR.toAlgebraHom (vertexIdempotent R (t.v b))) • z b,
          fun b ↦ iR_e_smul_idem D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ Q (t.v b) (z b)⟩ :
          twistHomSub D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ Q t) ∈
        ⨆ p, twistHomModGr D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ Q t p := fun z ↦ by
      have hz_sum : (⟨fun b ↦ op (iR.toAlgebraHom (vertexIdempotent R (t.v b))) • z b,
            fun b ↦ iR_e_smul_idem D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ Q (t.v b) (z b)⟩ :
          twistHomSub D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ Q t) =
          ∑ a : Fin t.size, ⟨Pi.single a (op (iR.toAlgebraHom (vertexIdempotent R (t.v a))) • z a), fun b ↦ by
            by_cases h : b = a
            · subst h; simp only [Pi.single_eq_same]; exact iR_e_smul_idem _ _ _ _ _ _ _ _ _
            · simp only [Pi.single_eq_of_ne h, smul_zero]⟩ := by
        apply Subtype.ext; funext b
        let ev : twistHomSub D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ Q t →+ Q.M := AddMonoidHom.mk' (fun u ↦ u.1 b) fun _ _ ↦ rfl
        simpa [ev, map_sum, Pi.single_apply] using (Finset.sum_ite_eq' Finset.univ b
          (fun a ↦ op (iR.toAlgebraHom (vertexIdempotent R (t.v a))) • z a)).symm
      rw [hz_sum]
      refine Submodule.sum_mem _ fun a _ ↦ ?_
      have hsingle : ∀ u : Q.M,
          (⟨Pi.single a (op (iR.toAlgebraHom (vertexIdempotent R (t.v a))) • u), fun b ↦ by
            by_cases h : b = a
            · subst h; simp only [Pi.single_eq_same]; exact iR_e_smul_idem _ _ _ _ _ _ _ _ _
            · simp only [Pi.single_eq_of_ne h, smul_zero]⟩ :
            twistHomSub D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ Q t) ∈
          ⨆ p, twistHomModGr D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ Q t p := fun u ↦ by
        induction u using DirectSum.Decomposition.inductionOn Q.grading with
        | zero =>
          refine Submodule.mem_iSup_of_mem 0 fun b ↦ ?_
          simp [smul_zero]
        | add u1 u2 h1 h2 =>
          have hp : ∀ w : Q.M, Pi.single a (op (iR.toAlgebraHom (vertexIdempotent R (t.v a))) • w) ∈
              twistHomSub D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ Q t := fun w b ↦ by
            by_cases h : b = a
            · subst h; simp only [Pi.single_eq_same]; exact iR_e_smul_idem _ _ _ _ _ _ _ _ _
            · simp only [Pi.single_eq_of_ne h, smul_zero]
          have hadd : (⟨Pi.single a (op (iR.toAlgebraHom (vertexIdempotent R (t.v a))) • (u1 + u2)), hp (u1 + u2)⟩ :
              twistHomSub D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ Q t) =
              ⟨Pi.single a (op (iR.toAlgebraHom (vertexIdempotent R (t.v a))) • u1), hp u1⟩ +
              ⟨Pi.single a (op (iR.toAlgebraHom (vertexIdempotent R (t.v a))) • u2), hp u2⟩ := by
            apply Subtype.ext; funext b; by_cases h : b = a <;> simp [Pi.single_apply, h, smul_add]
          rw [hadd]; exact Submodule.add_mem _ h1 h2
        | @homogeneous q u =>
          refine Submodule.mem_iSup_of_mem (q - t.deg a) fun b ↦ ?_
          by_cases h : b = a
          · subst h
            refine ⟨?_, ?_⟩
            · simp only [Submodule.coe_subtype, Pi.single_eq_same]
              exact Q.mem_grading_congr (by omega)
                (Q.smul_mem q 0 u.1 _ u.2 (iR.map_grading 0 _ (vertexIdempotent_mem_gradeBy_zero D₂.degree (t.v b))))
            · simp only [Submodule.coe_subtype, Pi.single_eq_same]
              exact iR_e_smul_idem D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ Q (t.v b) u.1
          · simp [Pi.single_eq_of_ne h]
      exact hsingle (z a)
    simpa [show (⟨fun b ↦ op (iR.toAlgebraHom (vertexIdempotent R (t.v b))) • y b,
      fun b ↦ iR_e_smul_idem D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ Q (t.v b) (y b)⟩ :
      twistHomSub D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ Q t) = ⟨y, hy⟩ from Subtype.ext (funext hy)] using hproj y⟩
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s f hf hsum m hm
  apply Subtype.ext
  exact (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero (twistHomGr QR t)).mp
    (twistHomCx QR t).indep s (fun p ↦ (f p).1) (fun p hp ↦ hf p hp)
    (by simpa [map_sum] using congrArg (twistHomSub D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ Q t).subtype hsum) m hm

/-- The Hom complex `Hom_{D₂}(t, Q)` equipped with its right DG `D₁.algebra`-module structure. -/
private def shuffleTwistHomMod
    (Q : DifferentialGradedModule.{0, 0, 0} (shuffleB D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂))
    (t : DrinfeldTest D₂) (htpf : ∀ a b, IsPinFree isPin₂ (t.δ a b)) :
    DifferentialGradedModule.{0, 0, 0} D₁.algebra := by
  let iL := shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂
  let iR := shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂
  let QR := restrictScalars iR Q
  letI : DirectSum.Decomposition (twistHomModGr D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ Q t) :=
    (twistHomModGr_isInternal D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ Q t).chooseDecomposition
  letI : Module D₁.algebra.Aᵐᵒᵖ (twistHomSub D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ Q t) :=
    { smul := fun a y ↦ ⟨fun b ↦ op (iL.toAlgebraHom (parityAlgHom D₁.algebra (t.deg b) a.unop)) • y.1 b, fun b ↦ by
        show op (iR.toAlgebraHom (vertexIdempotent R (t.v b))) • _ = _
        rw [← mul_smul, ← MulOpposite.op_mul, ← iR_e_comm_iL, MulOpposite.op_mul, mul_smul, y.2 b]⟩
      one_smul := fun y ↦ Subtype.ext (funext fun b ↦ by
        change op (iL.toAlgebraHom (parityAlgHom D₁.algebra (t.deg b) 1)) • y.1 b = y.1 b
        rw [map_one, map_one, op_one, one_smul])
      mul_smul := fun a c y ↦ Subtype.ext (funext fun b ↦ by
        change op (iL.toAlgebraHom (parityAlgHom D₁.algebra (t.deg b) (c.unop * a.unop))) • y.1 b =
          op (iL.toAlgebraHom (parityAlgHom D₁.algebra (t.deg b) a.unop)) •
            op (iL.toAlgebraHom (parityAlgHom D₁.algebra (t.deg b) c.unop)) • y.1 b
        rw [map_mul, map_mul, MulOpposite.op_mul, mul_smul])
      smul_zero := fun _ ↦ Subtype.ext (funext fun _ ↦ smul_zero _)
      smul_add := fun _ _ _ ↦ Subtype.ext (funext fun _ ↦ smul_add _ _ _)
      add_smul := fun a c y ↦ Subtype.ext (funext fun b ↦ by
        change op (iL.toAlgebraHom (parityAlgHom D₁.algebra (t.deg b) (a.unop + c.unop))) • y.1 b =
          op (iL.toAlgebraHom (parityAlgHom D₁.algebra (t.deg b) a.unop)) • y.1 b +
            op (iL.toAlgebraHom (parityAlgHom D₁.algebra (t.deg b) c.unop)) • y.1 b
        rw [map_add, map_add, MulOpposite.op_add, add_smul])
      zero_smul := fun y ↦ Subtype.ext (funext fun b ↦ by
        change op (iL.toAlgebraHom (parityAlgHom D₁.algebra (t.deg b) 0)) • y.1 b = 0
        rw [map_zero, map_zero, MulOpposite.op_zero, zero_smul]) }
  haveI : IsScalarTower R D₁.algebra.Aᵐᵒᵖ (twistHomSub D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ Q t) :=
    ⟨fun r a y ↦ Subtype.ext (funext fun b ↦ by
      change op (iL.toAlgebraHom (parityAlgHom D₁.algebra (t.deg b) (r • a.unop))) • y.1 b = _
      rw [map_smul, map_smul]; exact op_rsmul_smul' r _ _)⟩
  exact
    { M := twistHomSub D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ Q t
      grading := twistHomModGr D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ Q t
      d :=
        { toFun := fun y ↦ ⟨twistHomD QR t y.1, by
            induction y using DirectSum.Decomposition.inductionOn
                (twistHomModGr D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ Q t) with
            | zero => intro b; simp
            | add y1 y2 h1 h2 =>
              intro b; simp only [Submodule.coe_add, map_add, Pi.add_apply, smul_add, h1 b, h2 b]
            | @homogeneous p y => exact fun b ↦ (twistHomD_mem QR t y.2 b).2⟩
          map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
          map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
      d_comp_d := LinearMap.ext fun y ↦ Subtype.ext ((twistHomCx QR t).d_d y.1)
      d_mem := fun p y hy ↦ twistHomD_mem QR t hy
      smul_mem := fun p m y a hy ha b ↦ ⟨Q.mem_grading_congr (by omega)
        (Q.smul_mem (t.deg b + p) m (y.1 b) _ (hy b).1 (iL.map_grading m _ (parityAlgHom_mem D₁.algebra _ m ha))),
        by
          show op (iR.toAlgebraHom (vertexIdempotent R (t.v b))) •
            (op (iL.toAlgebraHom (parityAlgHom D₁.algebra (t.deg b) a)) • y.1 b) = _
          rw [← mul_smul, ← MulOpposite.op_mul, ← iR_e_comm_iL, MulOpposite.op_mul, mul_smul, y.2 b]; rfl⟩
      leibniz := fun p m y a hy ha ↦ Subtype.ext (funext fun b ↦ by
        have hya : (fun c ↦ op (iL.toAlgebraHom (parityAlgHom D₁.algebra (t.deg c) a)) • y.1 c) ∈
            twistHomGr QR t (p + m) := fun c ↦ ⟨Q.mem_grading_congr (by omega)
          (Q.smul_mem (t.deg c + p) m (y.1 c) _ (hy c).1 (iL.map_grading m _ (parityAlgHom_mem D₁.algebra _ m ha))),
          by
            show op (iR.toAlgebraHom (vertexIdempotent R (t.v c))) •
              (op (iL.toAlgebraHom (parityAlgHom D₁.algebra (t.deg c) a)) • y.1 c) = _
            rw [← mul_smul, ← MulOpposite.op_mul, ← iR_e_comm_iL, MulOpposite.op_mul, mul_smul, y.2 c]⟩
        let dy0 : Fin t.size → Q.M := twistHomD QR t y.1
        change twistHomD QR t (fun c ↦ op (iL.toAlgebraHom (parityAlgHom D₁.algebra (t.deg c) a)) • y.1 c) b =
          op (iL.toAlgebraHom (parityAlgHom D₁.algebra (t.deg b) a)) • dy0 b +
          (p.negOnePow : ℤ) • (op (iL.toAlgebraHom (parityAlgHom D₁.algebra (t.deg b) (D₁.algebra.d a))) • y.1 b)
        have hdy_eq : dy0 b = Q.d (y.1 b) - (p.negOnePow : ℤ) • ∑ c, op (iR.toAlgebraHom (t.δ c b)) • y.1 c :=
          twistHomD_apply_of_mem QR t hy b
        rw [twistHomD_apply_of_mem QR t hya b, hdy_eq]
        change Q.d (op (iL.toAlgebraHom (parityAlgHom D₁.algebra (t.deg b) a)) • y.1 b) -
            ((p + m).negOnePow : ℤ) • ∑ c, op (iR.toAlgebraHom (t.δ c b)) •
              (op (iL.toAlgebraHom (parityAlgHom D₁.algebra (t.deg c) a)) • y.1 c) =
          op (iL.toAlgebraHom (parityAlgHom D₁.algebra (t.deg b) a)) •
            (Q.d (y.1 b) - (p.negOnePow : ℤ) • ∑ c, op (iR.toAlgebraHom (t.δ c b)) • y.1 c) +
          (p.negOnePow : ℤ) • (op (iL.toAlgebraHom (parityAlgHom D₁.algebra (t.deg b) (D₁.algebra.d a))) • y.1 b)
        rw [Q.leibniz (t.deg b + p) m (y.1 b) _ (hy b).1 (iL.map_grading m _ (parityAlgHom_mem D₁.algebra _ m ha)),
          ← iL.map_d, parityAlgHom_of_mem D₁.algebra (t.deg b) m ha,
          parityAlgHom_of_mem D₁.algebra (t.deg b) (m + 1) (D₁.algebra.d_mem m a ha),
          map_zsmul, map_zsmul, map_zsmul, smul_sub, Finset.smul_sum, smul_comm (op _) (p.negOnePow : ℤ),
          Finset.smul_sum]
        have hda : (((t.deg b + p).negOnePow : ℤ)) •
            op (((m * t.deg b).negOnePow : ℤ) • iL.toAlgebraHom (D₁.algebra.d a)) • y.1 b =
            (p.negOnePow : ℤ) • op ((((m + 1) * t.deg b).negOnePow : ℤ) • iL.toAlgebraHom (D₁.algebra.d a)) • y.1 b := by
          simp only [show ∀ (s : ℤ) (u : (shuffleB D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).A), op (s • u) = s • op u from
            fun _ _ ↦ rfl, smul_assoc, smul_smul, ← sgn_add']
          congr 1; exact sgn_eq_of_even_sub' ⟨0, by ring⟩
        have hsum : ∑ c, ((p + m).negOnePow : ℤ) • op (iR.toAlgebraHom (t.δ c b)) •
              (op (iL.toAlgebraHom (parityAlgHom D₁.algebra (t.deg c) a)) • y.1 c) =
            ∑ c, (p.negOnePow : ℤ) • op (((m * t.deg b).negOnePow : ℤ) • iL.toAlgebraHom a) •
              (op (iR.toAlgebraHom (t.δ c b)) • y.1 c) := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [parityAlgHom_of_mem D₁.algebra (t.deg c) m ha, map_zsmul]
          simp only [show ∀ (s : ℤ) (u : (shuffleB D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).A), op (s • u) = s • op u from
            fun _ _ ↦ rfl, smul_assoc, smul_comm (op _) (_ : ℤ)]
          rw [← mul_smul (op (iR.toAlgebraHom (t.δ c b))), ← MulOpposite.op_mul,
            iL_comm_iR_of_pinFree D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ ha (t.δ_mem c b) (htpf c b),
            show ∀ (s : ℤ) (u : (shuffleB D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).A), op (s • u) = s • op u from
              fun _ _ ↦ rfl, smul_assoc, MulOpposite.op_mul, mul_smul]
          have hzsm : ∀ (s t : ℤ) (z : Q.M), s • t • z = (s * t) • z := fun s t z ↦ smul_smul s t z
          simp only [hzsm, ← sgn_add']
          congr 1; exact sgn_eq_of_even_sub' (b := p + m * t.deg b) ⟨m, by ring⟩
        rw [hda, hsum, map_zsmul, Finset.smul_sum (r := (p.negOnePow : ℤ))]; abel) }

private lemma shuffleTwistHomMod_acyclic
    (Q : DifferentialGradedModule.{0, 0, 0} (shuffleB D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂))
    (t : DrinfeldTest D₂) (htpf : ∀ a b, IsPinFree isPin₂ (t.δ a b))
    (hac : (twistHomCx (restrictScalars (shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂) Q) t).Acyclic) :
    (shuffleTwistHomMod D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ Q t htpf).toCochainComplex.Acyclic := by
  rw [Lift.FiniteDirectedDGA.acyclic_iff_exists_d_eq]
  intro m y hy hdy
  obtain ⟨w, hw, hdw⟩ := hac m y.1 hy (congrArg Subtype.val hdy)
  exact ⟨⟨w, fun b ↦ (hw b).2⟩, hw, Subtype.ext hdw⟩

/-- `IsDrinTestAction` augmented with graded commutativity against the left `D₁`-action. -/
private structure ShuffleDrinTestAction
    (Q : DifferentialGradedModule.{0, 0, 0} (shuffleB D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂))
    (t : DrinfeldTest D₂) (F : Fin t.size → Fin t.size → Q.M →ₗ[R] Q.M) (a : Fin t.size) : Prop where
  base : IsDrinTestAction (restrictScalars (shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂) Q) t F a
  commL : ∀ b m x y, x ∈ D₁.algebra.grading m →
    F a b (op ((shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom x) • y) =
      ((m * (t.deg b - t.deg a - 1)).negOnePow : ℤ) •
        (op ((shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom x) • F a b y)

/-- Downward induction constructing graded-`D₁`-commuting Drinfeld generator actions on `Q`. -/
private lemma exists_isShuffleDrinAction
    (Q : DifferentialGradedModule.{0, 0, 0} (shuffleB D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂))
    (t : DrinfeldTest D₂) (htpf : ∀ a b, IsPinFree isPin₂ (t.δ a b))
    (hQL : (acyclic' D₁.algebra).leftOrthogonal
      ((toHomotopyCategory D₁.algebra).obj (restrictScalars (shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂) Q)))
    (hac : (twistHomCx (restrictScalars (shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂) Q) t).Acyclic) :
    ∃ F : Fin t.size → Fin t.size → Q.M →ₗ[R] Q.M,
      ∀ a, ShuffleDrinTestAction D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ Q t F a := by
  let iL := shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂
  let iR := shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂
  let QR := restrictScalars iR Q
  suffices ∀ r : ℕ, ∃ F : Fin t.size → Fin t.size → Q.M →ₗ[R] Q.M,
      ∀ a : Fin t.size, t.size ≤ a.1 + r → ShuffleDrinTestAction D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ Q t F a by
    obtain ⟨F, hF⟩ := this t.size
    exact ⟨F, fun a ↦ hF a (Nat.le_add_left _ _)⟩
  intro r
  induction r with
  | zero => exact ⟨fun _ _ ↦ 0, fun a ha ↦ absurd ha (by omega)⟩
  | succ r ih =>
    by_cases hsz : r < t.size
    · obtain ⟨F, hF⟩ := ih
      let a0 : Fin t.size := ⟨t.size - 1 - r, by omega⟩
      have hgt : ∀ c : Fin t.size, a0.1 < c.1 →
          ShuffleDrinTestAction D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ Q t F c :=
        fun c hc ↦ hF c (by dsimp [a0] at hc; omega)
      let sa : ℤ := dSign D₂ t a0
      have hsa_sq : sa * sa = 1 := sgn_sq' _
      let V := parityTwistMod (t.deg a0 + 1) (idempSummand D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ Q (t.v a0))
      let W := shuffleTwistHomMod D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ Q t htpf
      have hVkP : (acyclic' D₁.algebra).leftOrthogonal ((toHomotopyCategory D₁.algebra).obj V) :=
        kProj_parityTwistMod _ (kProj_idempSummand D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ Q (t.v a0) hQL)
      have hWac : W.toCochainComplex.Acyclic :=
        shuffleTwistHomMod_acyclic D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ Q t htpf hac
      let parQ := parityMap Q.grading
      let uFun : Q.M →ₗ[R] (Fin t.size → Q.M) :=
        { toFun := fun y b ↦
            -(if a0 = b then op (iR.toAlgebraHom (vertexIdempotent R (t.v a0))) • parQ y else 0) +
              ∑ c, F c b (op (iR.toAlgebraHom (t.δ a0 c)) • parQ y)
          map_add' := fun x y ↦ funext fun b ↦ by
            simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
            split_ifs <;> abel
          map_smul' := fun rc x ↦ funext fun b ↦ by
            simp only [Pi.smul_apply, map_smul, RingHom.id_apply, smul_comm (op _) rc,
              smul_add, smul_neg, Finset.smul_sum]
            split_ifs <;> simp }
      have huFun_src : ∀ y b, op (iR.toAlgebraHom (vertexIdempotent R (t.v b))) • uFun y b = uFun y b := fun y b ↦ by
        change op _ • (-(if a0 = b then _ else 0) + ∑ c, F c b (op (iR.toAlgebraHom (t.δ a0 c)) • parQ y)) = _
        rw [smul_add, smul_neg, Finset.smul_sum]
        congr 1
        · congr 1; split_ifs with h
          · subst h; exact iR_e_smul_idem D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ Q (t.v a0) _
          · exact smul_zero _
        · refine Finset.sum_congr rfl fun c _ ↦ ?_
          by_cases hc : a0.1 < c.1
          · exact (hgt c hc).base.src b _
          · rw [t.δ_tri a0 c (by omega), map_zero, MulOpposite.op_zero, zero_smul, map_zero, smul_zero]
      let u : V.M →ₗ[R] W.M :=
        { toFun := fun y ↦ ⟨uFun y.1, huFun_src y.1⟩
          map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
          map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
      have huFun_gr : ∀ q (y : Q.M), y ∈ Q.grading q → uFun y ∈ twistHomGr QR t (q + -t.deg a0) := fun q y hy b ↦ by
        refine ⟨Submodule.add_mem _ (Submodule.neg_mem _ ?_) (Submodule.sum_mem _ fun c _ ↦ ?_), huFun_src y b⟩
        · split_ifs with h
          · subst h
            change op (iR.toAlgebraHom (vertexIdempotent R (t.v a0))) • parQ y ∈ Q.grading (t.deg a0 + (q + -t.deg a0))
            exact Q.mem_grading_congr (by omega)
              (Q.smul_mem q 0 (parQ y) _ (parityMap_mem Q.grading hy)
                (iR.map_grading 0 _ (vertexIdempotent_mem_gradeBy_zero D₂.degree (t.v a0))))
          · exact Submodule.zero_mem _
        · by_cases hc : a0.1 < c.1
          · change F c b (op (iR.toAlgebraHom (t.δ a0 c)) • parQ y) ∈ Q.grading (t.deg b + (q + -t.deg a0))
            exact Q.mem_grading_congr (by omega) ((hgt c hc).base.mem b _ _
              (Q.smul_mem q _ (parQ y) _ (parityMap_mem Q.grading hy) (iR.map_grading _ _ (t.δ_mem a0 c))))
          · rw [t.δ_tri a0 c (by omega), map_zero, MulOpposite.op_zero, zero_smul, map_zero]
            exact Submodule.zero_mem _
      have hu_mem : u ∈ HomogeneousMap D₁.algebra V W (-t.deg a0) := by
        refine ⟨fun q y hy ↦ huFun_gr q y.1 hy, fun a y ↦ ?_⟩
        apply Subtype.ext; funext b
        have hpar_comm : ∀ (m q : ℤ) (a : D₁.algebra.A) (z : Q.M), a ∈ D₁.algebra.grading m → z ∈ Q.grading q →
            uFun (op (iL.toAlgebraHom (parityAlgHom D₁.algebra (t.deg a0 + 1) a)) • z) b =
            op (iL.toAlgebraHom (parityAlgHom D₁.algebra (t.deg b) a)) • uFun z b := fun m q a z ha hz ↦ by
          rw [parityAlgHom_of_mem D₁.algebra (t.deg a0 + 1) m ha,
            parityAlgHom_of_mem D₁.algebra (t.deg b) m ha, map_zsmul, map_zsmul]
          have hz1 : op (iL.toAlgebraHom a) • z ∈ Q.grading (q + m) :=
            Q.smul_mem q m z _ hz (iL.map_grading m a ha)
          change -(if a0 = b then op (iR.toAlgebraHom (vertexIdempotent R (t.v a0))) •
              parQ (op (((m * (t.deg a0 + 1)).negOnePow : ℤ) • iL.toAlgebraHom a) • z) else 0) +
            ∑ c, F c b (op (iR.toAlgebraHom (t.δ a0 c)) •
              parQ (op (((m * (t.deg a0 + 1)).negOnePow : ℤ) • iL.toAlgebraHom a) • z)) =
            op (((m * t.deg b).negOnePow : ℤ) • iL.toAlgebraHom a) •
              (-(if a0 = b then op (iR.toAlgebraHom (vertexIdempotent R (t.v a0))) • parQ z else 0) +
                ∑ c, F c b (op (iR.toAlgebraHom (t.δ a0 c)) • parQ z))
          have hpa : parQ (op (((m * (t.deg a0 + 1)).negOnePow : ℤ) • iL.toAlgebraHom a) • z) =
              ((m * t.deg a0).negOnePow : ℤ) • (op (iL.toAlgebraHom a) • parQ z) := by
            rw [show op (((m * (t.deg a0 + 1)).negOnePow : ℤ) • iL.toAlgebraHom a) =
              ((m * (t.deg a0 + 1)).negOnePow : ℤ) • op (iL.toAlgebraHom a) from rfl,
              smul_assoc, map_zsmul, parityMap_of_mem Q.grading hz1, parityMap_of_mem Q.grading hz,
              smul_comm (op (iL.toAlgebraHom a)) (q.negOnePow : ℤ), smul_smul, smul_smul,
              ← sgn_add', ← sgn_add']
            congr 1; exact sgn_eq_of_even_sub' ⟨m, by ring⟩
          rw [hpa, show op (((m * t.deg b).negOnePow : ℤ) • iL.toAlgebraHom a) =
            ((m * t.deg b).negOnePow : ℤ) • op (iL.toAlgebraHom a) from rfl,
            smul_assoc, smul_add, smul_neg, smul_add, smul_neg, Finset.smul_sum, Finset.smul_sum]
          congr 1
          · congr 1; split_ifs with h
            · subst h
              rw [smul_comm (op _) (((m * t.deg a0).negOnePow : ℤ)), ← mul_smul, ← MulOpposite.op_mul,
                ← iR_e_comm_iL, MulOpposite.op_mul, mul_smul]
            · simp
          · refine Finset.sum_congr rfl fun c _ ↦ ?_
            by_cases hc : a0.1 < c.1
            · rw [smul_comm (op _) (((m * t.deg a0).negOnePow : ℤ)), ← mul_smul, ← MulOpposite.op_mul,
                iL_comm_iR_of_pinFree D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ ha (t.δ_mem a0 c) (htpf a0 c),
                show op (((m * (t.deg c - t.deg a0 + 1)).negOnePow : ℤ) • _) =
                  ((m * (t.deg c - t.deg a0 + 1)).negOnePow : ℤ) • op _ from rfl,
                smul_assoc, MulOpposite.op_mul, mul_smul, map_zsmul, map_zsmul,
                (hgt c hc).commL b m a _ ha, smul_smul, smul_smul, ← sgn_add', ← sgn_add']
              congr 1; exact sgn_eq_of_even_sub' ⟨0, by ring⟩
            · simp [t.δ_tri a0 c (by omega)]
        induction a using DirectSum.Decomposition.inductionOn D₁.algebra.grading with
        | zero =>
          change uFun (op (iL.toAlgebraHom (parityAlgHom D₁.algebra (t.deg a0 + 1) 0)) • y.1) b =
            op (iL.toAlgebraHom (parityAlgHom D₁.algebra (t.deg b) 0)) • uFun y.1 b
          simp only [map_zero, MulOpposite.op_zero, zero_smul, Pi.zero_apply]
        | add a1 a2 h1 h2 =>
          change uFun (op (iL.toAlgebraHom (parityAlgHom D₁.algebra (t.deg a0 + 1) (a1 + a2))) • y.1) b = _
          change uFun (op (iL.toAlgebraHom (parityAlgHom D₁.algebra (t.deg a0 + 1) a1)) • y.1) b = _ at h1
          change uFun (op (iL.toAlgebraHom (parityAlgHom D₁.algebra (t.deg a0 + 1) a2)) • y.1) b = _ at h2
          simp only [map_add, MulOpposite.op_add, add_smul, Pi.add_apply] at h1 h2 ⊢
          exact congrArg₂ (· + ·) h1 h2
        | @homogeneous m a =>
          have hy1 : ∀ z : Q.M,
              uFun (op (iL.toAlgebraHom (parityAlgHom D₁.algebra (t.deg a0 + 1) a.1)) • z) b =
              op (iL.toAlgebraHom (parityAlgHom D₁.algebra (t.deg b) a.1)) • uFun z b := fun z ↦ by
            induction z using DirectSum.Decomposition.inductionOn Q.grading with
            | zero => simp
            | add _ _ h1 h2 =>
              simp only [smul_add, map_add, Pi.add_apply] at h1 h2 ⊢
              exact congrArg₂ (· + ·) h1 h2
            | @homogeneous q z => exact hpar_comm m q a.1 z.1 a.2 z.2
          exact hy1 y.1
      let thD : (Fin t.size → Q.M) → (Fin t.size → Q.M) := twistHomD QR t
      have hu_d_sum : ∀ y : Q.M, ∀ b, thD (uFun y) b + uFun (Q.d y) b = 0 := fun y ↦ by
        induction y using DirectSum.Decomposition.inductionOn Q.grading with
        | zero => intro b; dsimp only [thD]; rw [map_zero, map_zero, map_zero, map_zero, Pi.zero_apply, add_zero]
        | add x1 x2 h1 h2 =>
          intro b
          have ha1 : thD (uFun (x1 + x2)) b = thD (uFun x1) b + thD (uFun x2) b := by
            dsimp only [thD]; rw [map_add, map_add]; rfl
          have ha2 : uFun (Q.d (x1 + x2)) b = uFun (Q.d x1) b + uFun (Q.d x2) b := by
            rw [map_add, map_add]; rfl
          rw [ha1, ha2, show ∀ a b c d : Q.M, (a + b) + (c + d) = (a + c) + (b + d) from fun _ _ _ _ ↦ by abel,
            h1 b, h2 b, add_zero]
        | @homogeneous q y =>
          intro b
          obtain ⟨y, hy⟩ := y
          have hu_gr := huFun_gr q y hy
          have htd_y : thD (uFun y) b = Q.d (uFun y b) - ((q + -t.deg a0).negOnePow : ℤ) •
              ∑ c, op (iR.toAlgebraHom (t.δ c b)) • uFun y c := twistHomD_apply_of_mem QR t hu_gr b
          rw [htd_y]
          have hp_sign : ((q + -t.deg a0).negOnePow : ℤ) = (q.negOnePow : ℤ) * sa := by
            rw [sgn_add', sgn_neg']
          have hu_y : ∀ x : Fin t.size, uFun y x = (q.negOnePow : ℤ) • (
              -(if a0 = x then op (iR.toAlgebraHom (vertexIdempotent R (t.v a0))) • y else 0) +
                ∑ c, F c x (op (iR.toAlgebraHom (t.δ a0 c)) • y)) := fun x ↦ by
            change -(if a0 = x then op (iR.toAlgebraHom (vertexIdempotent R (t.v a0))) • parQ y else 0) +
                ∑ c, F c x (op (iR.toAlgebraHom (t.δ a0 c)) • parQ y) = _
            rw [parityMap_of_mem Q.grading hy]
            simp only [smul_add, smul_neg, Finset.smul_sum, smul_comm (op _) (q.negOnePow : ℤ),
              map_zsmul, apply_ite ((q.negOnePow : ℤ) • ·), smul_zero]
          have hu_dy : uFun (Q.d y) b = -((q.negOnePow : ℤ) • (
              -(if a0 = b then op (iR.toAlgebraHom (vertexIdempotent R (t.v a0))) • Q.d y else 0) +
                ∑ c, F c b (op (iR.toAlgebraHom (t.δ a0 c)) • Q.d y))) := by
            change -(if a0 = b then op (iR.toAlgebraHom (vertexIdempotent R (t.v a0))) • parQ (Q.d y) else 0) +
                ∑ c, F c b (op (iR.toAlgebraHom (t.δ a0 c)) • parQ (Q.d y)) = _
            rw [parityMap_of_mem Q.grading (Q.d_mem q y hy), Int.negOnePow_succ, Units.val_neg,
              neg_smul, smul_add, neg_add, Finset.smul_sum, ← Finset.sum_neg_distrib]
            congr 1
            · split_ifs
              · rw [smul_neg, smul_neg, smul_comm (op _) (q.negOnePow : ℤ)]
              · simp
            · refine Finset.sum_congr rfl fun c _ ↦ ?_
              rw [smul_neg, map_neg, smul_comm (op _) (q.negOnePow : ℤ), map_zsmul]
          change Q.d (uFun y b) - ((q + -t.deg a0).negOnePow : ℤ) •
              ∑ c, op (iR.toAlgebraHom (t.δ c b)) • uFun y c + uFun (Q.d y) b = 0
          rw [hu_y b, hu_dy, hp_sign]
          have hpull : ∑ c, op (iR.toAlgebraHom (t.δ c b)) • uFun y c = (q.negOnePow : ℤ) •
              ∑ c, op (iR.toAlgebraHom (t.δ c b)) •
                (-(if a0 = c then op (iR.toAlgebraHom (vertexIdempotent R (t.v a0))) • y else 0) +
                  ∑ j, F j c (op (iR.toAlgebraHom (t.δ a0 j)) • y)) := by
            rw [Finset.smul_sum]
            exact Finset.sum_congr rfl fun c _ ↦ by rw [hu_y c, smul_comm (op _) (q.negOnePow : ℤ)]
          rw [hpull, smul_smul, mul_right_comm (q.negOnePow : ℤ) sa (q.negOnePow : ℤ), sgn_sq', one_mul]
          simp only [map_zsmul, map_add, map_neg, map_sum, smul_add, smul_neg, smul_sub,
            Finset.sum_add_distrib, Finset.smul_sum]
          have hd_ite : Q.d (if a0 = b then op (iR.toAlgebraHom (vertexIdempotent R (t.v a0))) • y else 0) =
              if a0 = b then op (iR.toAlgebraHom (vertexIdempotent R (t.v a0))) • Q.d y else 0 := by
            split_ifs
            · exact d_iR_e_smul D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ Q (t.v a0) y
            · exact map_zero _
          have hd_F : ∀ c, Q.d (F c b (op (iR.toAlgebraHom (t.δ a0 c)) • y)) =
              F c b (op (iR.toAlgebraHom (t.δ a0 c)) • Q.d y) +
              (q.negOnePow : ℤ) • F c b (op (iR.toAlgebraHom (D₂.algebra.d (t.δ a0 c))) • y) -
              ((q.negOnePow : ℤ) * sa) • (
                (if c = b then op (iR.toAlgebraHom (t.δ a0 c)) • y else 0) -
                ∑ j, F j b (op (iR.toAlgebraHom (t.δ c j)) • op (iR.toAlgebraHom (t.δ a0 c)) • y) -
                ∑ j, op (iR.toAlgebraHom (t.δ j b)) • F c j (op (iR.toAlgebraHom (t.δ a0 c)) • y)) := fun c ↦ by
            by_cases hc : a0.1 < c.1
            · have hzc := Q.smul_mem q _ y _ hy (iR.map_grading _ _ (t.δ_mem a0 c))
              have hdeq : Q.d (F c b (op (iR.toAlgebraHom (t.δ a0 c)) • y)) =
                  F c b (Q.d (op (iR.toAlgebraHom (t.δ a0 c)) • y)) +
                  ((q + (t.deg c - t.deg a0 + 1)).negOnePow : ℤ) • (
                    (if c = b then dSign D₂ t c • (op (iR.toAlgebraHom (vertexIdempotent R (t.v c))) •
                      op (iR.toAlgebraHom (t.δ a0 c)) • y) else 0) -
                    dSign D₂ t c • ∑ j, F j b (op (iR.toAlgebraHom (t.δ c j)) • op (iR.toAlgebraHom (t.δ a0 c)) • y) -
                    dSign D₂ t c • ∑ j, op (iR.toAlgebraHom (t.δ j b)) • F c j (op (iR.toAlgebraHom (t.δ a0 c)) • y)) :=
                (hgt c hc).base.d_eq b _ _ hzc
              rw [hdeq, Q.leibniz q _ y _ hy (iR.map_grading _ _ (t.δ_mem a0 c)), ← iR.map_d, map_add, map_zsmul]
              have hsc : ((q + (t.deg c - t.deg a0 + 1)).negOnePow : ℤ) =
                  -((q.negOnePow : ℤ) * sa * dSign D₂ t c) := by
                rw [sgn_add', sgn_add', sgn_sub', Int.negOnePow_one, Units.val_neg, Units.val_one]
                simp only [sa, dSign]; ring
              rw [hsc, neg_smul, ← sub_eq_add_neg, mul_smul]
              congr 2
              rw [smul_sub, smul_sub, smul_smul, smul_smul, sgn_sq', one_smul]
              congr 1
              · congr 1; split_ifs with hcb
                · subst hcb
                  rw [dSign, smul_smul, sgn_sq', one_smul, ← MulOpposite.op_mul, ← map_mul, t.δ_right a0 c]
                · exact smul_zero _
              · rw [smul_smul, sgn_sq', one_smul]
            · simp [t.δ_tri a0 c (by omega)]
          have hite_sum : ∑ c, sa • op (iR.toAlgebraHom (t.δ c b)) •
              (if a0 = c then op (iR.toAlgebraHom (vertexIdempotent R (t.v a0))) • y else 0) =
              sa • op (iR.toAlgebraHom (t.δ a0 b)) • y := by
            rw [Finset.sum_eq_single a0]
            · rw [if_pos rfl, ← mul_smul, ← MulOpposite.op_mul, ← map_mul, t.δ_left a0 b]
            · intro c _ hc; rw [if_neg hc.symm, smul_zero, smul_zero]
            · simp
          rw [hd_ite, Finset.sum_neg_distrib, hite_sum]
          simp only [hd_F, Finset.sum_add_distrib, Finset.sum_sub_distrib, smul_add, smul_sub,
            smul_neg, Finset.smul_sum, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
            smul_smul, ← mul_assoc, sgn_sq', one_mul, one_smul]
          have hmc_term : ∑ c, F c b (op (iR.toAlgebraHom (D₂.algebra.d (t.δ a0 c))) • y) +
              ∑ c, ∑ j, sa • F j b (op (iR.toAlgebraHom (t.δ c j)) • op (iR.toAlgebraHom (t.δ a0 c)) • y) = 0 := by
            rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ), ← Finset.sum_add_distrib]
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            have h1 : ∑ c, sa • F j b (op (iR.toAlgebraHom (t.δ c j)) • op (iR.toAlgebraHom (t.δ a0 c)) • y) =
                sa • F j b (op (iR.toAlgebraHom (∑ c, t.δ a0 c * t.δ c j)) • y) := by
              rw [← Finset.smul_sum, ← map_sum (F j b)]
              congr 2
              rw [map_sum iR.toAlgebraHom, Finset.op_sum, Finset.sum_smul]
              exact Finset.sum_congr rfl fun c _ ↦ by rw [map_mul, MulOpposite.op_mul, mul_smul]
            rw [h1, show F j b (op (iR.toAlgebraHom (D₂.algebra.d (t.δ a0 j))) • y) =
                sa • F j b (op (iR.toAlgebraHom (sa • D₂.algebra.d (t.δ a0 j))) • y) from by
              rw [map_zsmul]
              change _ = sa • F j b ((sa • op (iR.toAlgebraHom (D₂.algebra.d (t.δ a0 j)))) • y)
              rw [smul_assoc, map_zsmul, smul_smul, hsa_sq, one_smul],
              ← smul_add, ← map_add, ← add_smul, ← MulOpposite.op_add, ← map_add, add_comm]
            change sa • F j b (op (iR.toAlgebraHom (∑ c, t.δ a0 c * t.δ c j +
              ((t.deg a0).negOnePow : ℤ) • liftDerivation R D₂.degree D₂.boundary (t.δ a0 j))) • y) = 0
            rw [t.mc a0 j, map_zero, MulOpposite.op_zero, zero_smul, map_zero, smul_zero]
          have hite_b2 : ∑ x : Fin t.size, sa • (if x = b then op (iR.toAlgebraHom (t.δ a0 x)) • y else 0) =
              sa • op (iR.toAlgebraHom (t.δ a0 b)) • y := by
            rw [Finset.sum_eq_single b]
            · simp
            · intro x _ hx; rw [if_neg hx, smul_zero]
            · simp
          have hswap : ∑ c, ∑ j, sa • op (iR.toAlgebraHom (t.δ j b)) • F c j (op (iR.toAlgebraHom (t.δ a0 c)) • y) =
              ∑ c, ∑ j, sa • op (iR.toAlgebraHom (t.δ c b)) • F j c (op (iR.toAlgebraHom (t.δ a0 j)) • y) := Finset.sum_comm
          rw [hite_b2, hswap]
          simp only [mul_smul, Finset.sum_neg_distrib]
          have heq : ∀ x0 x1 x2 x3 x4 x5 : Q.M,
              -x0 + (x1 + x2 - (x3 - x4 - x5)) - (-x3 + x5) + -(-x0 + x1) = x2 + x4 :=
            fun _ _ _ _ _ _ ↦ by abel
          rw [heq, hmc_term]
      have hu_cl : homogeneousMapDifferential D₁.algebra ⟨u, hu_mem⟩ = 0 := by
        apply Subtype.ext; apply LinearMap.ext; intro y; apply Subtype.ext; funext b
        change thD (uFun y.1) b - DifferentialGraded.gradedSign R (-t.deg a0) •
            uFun (((t.deg a0 + 1).negOnePow : ℤ) • Q.d y.1) b = 0
        rw [← DifferentialGraded.intCast_negOnePow, Int.cast_smul_eq_zsmul, map_zsmul, Pi.smul_apply, smul_smul,
          sgn_neg', Int.negOnePow_succ, Units.val_neg, mul_neg, hsa_sq, neg_one_zsmul, sub_neg_eq_add]
        exact hu_d_sum y.1 b
      obtain ⟨c, hc⟩ := exists_homogeneousMapDifferential_eq hVkP hWac ⟨u, hu_mem⟩ hu_cl
      let proj : Q.M →ₗ[R] V.M :=
        { toFun := fun y ↦ ⟨op (iR.toAlgebraHom (vertexIdempotent R (t.v a0))) • y,
            iR_e_smul_idem D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ Q (t.v a0) y⟩
          map_add' := fun _ _ ↦ Subtype.ext (smul_add _ _ _)
          map_smul' := fun _ _ ↦ Subtype.ext (smul_comm _ _ _) }
      let H : Q.M →ₗ[R] (Fin t.size → Q.M) :=
        (-sa) • (twistHomSub D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ Q t).subtype.comp (c.1.comp proj)
      have hH_e : ∀ y, H (op (iR.toAlgebraHom (vertexIdempotent R (t.v a0))) • y) = H y := fun y ↦ by
        change (-sa) • (c.1 (proj _)).1 = (-sa) • (c.1 (proj y)).1
        congr 3; exact Subtype.ext (iR_e_smul_idem D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ Q (t.v a0) y)
      have hH_mem : ∀ q y, y ∈ Q.grading q → H y ∈ twistHomGr QR t (q + (-t.deg a0 - 1)) := fun q y hy ↦ by
        refine Submodule.smul_of_tower_mem _ (-sa) (c.2.1 q (proj y) ?_)
        exact Q.mem_grading_congr (by omega)
          (Q.smul_mem q 0 y _ hy (iR.map_grading 0 _ (vertexIdempotent_mem_gradeBy_zero D₂.degree (t.v a0))))
      have hH_eq : ∀ (y : Q.M) (b : Fin t.size), (-sa) • uFun y b = thD (H y) b - H (Q.d y) b := by
        intro y b
        have hcy := congrArg (fun z : W.M ↦ z.1 b) (LinearMap.congr_fun hc (proj y))
        change thD (c.1 (proj y)).1 b - DifferentialGraded.gradedSign R (-t.deg a0 - 1) •
            (c.1 ⟨((t.deg a0 + 1).negOnePow : ℤ) • Q.d (proj y).1,
              by show op _ • _ = _; rw [smul_comm, ← d_iR_e_smul, (proj y).2]⟩).1 b = uFun (proj y).1 b at hcy
        have hsign_c : ((-t.deg a0 - 1).negOnePow : ℤ) * ((t.deg a0 + 1).negOnePow : ℤ) = 1 := by
          rw [show -t.deg a0 - 1 = -(t.deg a0 + 1) by ring, sgn_neg', sgn_sq']
        have hproj_d : (⟨((t.deg a0 + 1).negOnePow : ℤ) • Q.d (proj y).1,
              by show op _ • _ = _; rw [smul_comm, ← d_iR_e_smul, (proj y).2]⟩ : V.M) =
            ((t.deg a0 + 1).negOnePow : ℤ) • proj (Q.d y) := Subtype.ext (by
          change ((t.deg a0 + 1).negOnePow : ℤ) • Q.d (op (iR.toAlgebraHom (vertexIdempotent R (t.v a0))) • y) =
            ((t.deg a0 + 1).negOnePow : ℤ) • (op (iR.toAlgebraHom (vertexIdempotent R (t.v a0))) • Q.d y)
          rw [d_iR_e_smul])
        rw [← DifferentialGraded.intCast_negOnePow, Int.cast_smul_eq_zsmul, hproj_d, map_zsmul,
          show ∀ (s : ℤ) (w : W.M), (s • w).1 = s • w.1 from fun _ _ ↦ rfl,
          Pi.smul_apply, smul_smul, hsign_c, one_zsmul] at hcy
        have hu_proj : uFun (proj y).1 b = uFun y b := by
          change -(if a0 = b then op (iR.toAlgebraHom (vertexIdempotent R (t.v a0))) •
              parQ (op (iR.toAlgebraHom (vertexIdempotent R (t.v a0))) • y) else 0) +
              ∑ j, F j b (op (iR.toAlgebraHom (t.δ a0 j)) •
              parQ (op (iR.toAlgebraHom (vertexIdempotent R (t.v a0))) • y)) = _
          have hp_e : ∀ w : Q.M, parQ (op (iR.toAlgebraHom (vertexIdempotent R (t.v a0))) • w) =
              op (iR.toAlgebraHom (vertexIdempotent R (t.v a0))) • parQ w := fun w ↦ by
            induction w using DirectSum.Decomposition.inductionOn Q.grading with
            | zero => simp
            | add _ _ h1 h2 => simp only [smul_add, map_add, h1, h2]
            | @homogeneous q z =>
              rw [parityMap_of_mem Q.grading z.2, parityMap_of_mem Q.grading
                (by
                  change op (iR.toAlgebraHom (vertexIdempotent R (t.v a0))) • z.1 ∈ Q.grading q
                  exact Q.mem_grading_congr (by omega)
                    (Q.smul_mem q 0 z.1 _ z.2 (iR.map_grading 0 _ (vertexIdempotent_mem_gradeBy_zero D₂.degree (t.v a0))))),
                smul_comm]
          rw [hp_e y]; congr 1
          · split_ifs
            · rw [iR_e_smul_idem]
            · rfl
          · exact Finset.sum_congr rfl fun j _ ↦ by
              rw [← mul_smul, ← MulOpposite.op_mul, ← map_mul, t.δ_left a0 j]
        rw [hu_proj] at hcy
        have hscaled := congrArg ((-sa) • ·) hcy.symm
        rw [hscaled, smul_sub]
        have hH_def : H y = (-sa) • (c.1 (proj y)).1 := rfl
        have hHd_def : H (Q.d y) = (-sa) • (c.1 (proj (Q.d y))).1 := rfl
        rw [hH_def, hHd_def]
        have hth : thD ((-sa) • (c.1 (proj y)).1) b = (-sa) • thD (c.1 (proj y)).1 b := by
          dsimp only [thD]; rw [map_zsmul]; rfl
        rw [hth, Pi.smul_apply]
      let F' : Fin t.size → Fin t.size → Q.M →ₗ[R] Q.M := fun a b ↦
        if a = a0 then (LinearMap.proj b).comp H else F a b
      refine ⟨F', fun a ha ↦ ?_⟩
      by_cases haa : a = a0
      · subst haa
        have hF'_eq : ∀ c, a0.1 < c.1 → ∀ b, F' c b = F c b := fun c hc b ↦ if_neg (fun h ↦ by subst h; omega)
        have hF'_a0 : ∀ b, F' a0 b = (LinearMap.proj b).comp H := fun b ↦ if_pos rfl
        refine ⟨⟨fun b y ↦ by
            simp only [hF'_a0, LinearMap.comp_apply, LinearMap.proj_apply]
            exact congrArg (· b) (hH_e y),
          fun b y ↦ by
            simp only [hF'_a0, LinearMap.comp_apply, LinearMap.proj_apply]
            induction y using DirectSum.Decomposition.inductionOn Q.grading with
            | zero => simp
            | add x1 x2 h1 h2 => simp only [map_add, Pi.add_apply, smul_add, h1, h2]
            | @homogeneous q y => exact (hH_mem q y.1 y.2 b).2,
          fun b q y hy ↦ by
            simp only [hF'_a0, LinearMap.comp_apply, LinearMap.proj_apply]
            exact Q.mem_grading_congr (by omega) (hH_mem q y hy b).1,
          fun b q y hy ↦ ?_⟩, fun b m x y hx ↦ ?_⟩
        · simp only [hF'_a0, LinearMap.comp_apply, LinearMap.proj_apply]
          let y0 : Q.M := y
          have hsumF : ∑ j, F' j b (op (iR.toAlgebraHom (t.δ a0 j)) • y0) =
              ∑ j, F j b (op (iR.toAlgebraHom (t.δ a0 j)) • y0) := Finset.sum_congr rfl fun j _ ↦ by
            by_cases hj : a0.1 < j.1
            · rw [hF'_eq j hj b]
            · simp [t.δ_tri a0 j (by omega)]
          have heq0 := hH_eq y0 b
          have htd0 : thD (H y0) b = Q.d (H y0 b) - ((q + (-t.deg a0 - 1)).negOnePow : ℤ) •
              ∑ j, op (iR.toAlgebraHom (t.δ j b)) • H y0 j := twistHomD_apply_of_mem QR t (hH_mem q y0 hy) b
          have hr_sign : ((q + (-t.deg a0 - 1)).negOnePow : ℤ) = -((q.negOnePow : ℤ) * sa) := by
            rw [sgn_add', sgn_sub', sgn_neg', Int.negOnePow_one, Units.val_neg, Units.val_one]
            simp only [sa]; ring
          rw [htd0, hr_sign] at heq0
          have huy : (-sa) • uFun y0 b = (q.negOnePow : ℤ) • (
              (if a0 = b then sa • (op (iR.toAlgebraHom (vertexIdempotent R (t.v a0))) • y0) else 0) -
                sa • ∑ j, F j b (op (iR.toAlgebraHom (t.δ a0 j)) • y0)) := by
            change (-sa) • (-(if a0 = b then op (iR.toAlgebraHom (vertexIdempotent R (t.v a0))) • parQ y0 else 0) +
                ∑ j, F j b (op (iR.toAlgebraHom (t.δ a0 j)) • parQ y0)) =
              (q.negOnePow : ℤ) • ((if a0 = b then sa • (op (iR.toAlgebraHom (vertexIdempotent R (t.v a0))) • y0) else 0) -
                sa • ∑ j, F j b (op (iR.toAlgebraHom (t.δ a0 j)) • y0))
            rw [parityMap_of_mem Q.grading hy, neg_smul, smul_add, neg_add, smul_neg, neg_neg, smul_sub, Finset.smul_sum,
              Finset.smul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
            congr 1
            · split_ifs
              · rw [smul_comm (op _) (q.negOnePow : ℤ), smul_comm sa (q.negOnePow : ℤ)]
              · simp
            · rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
              exact Finset.sum_congr rfl fun j _ ↦ by
                rw [smul_comm (op _) (q.negOnePow : ℤ), map_zsmul, smul_comm sa (q.negOnePow : ℤ)]
          rw [huy, neg_smul, sub_neg_eq_add, smul_sub, mul_smul] at heq0
          have heq1 : (q.negOnePow : ℤ) • (if a0 = b then sa • op (iR.toAlgebraHom (vertexIdempotent R (t.v a0))) • y0 else 0) -
              (q.negOnePow : ℤ) • sa • ∑ j, F j b (op (iR.toAlgebraHom (t.δ a0 j)) • y0) -
              (Q.d (H y0 b) + (q.negOnePow : ℤ) • sa • ∑ j, op (iR.toAlgebraHom (t.δ j b)) • H y0 j - H (Q.d y0) b) = 0 :=
            sub_eq_zero.mpr heq0
          change Q.d (H y0 b) = H (Q.d y0) b + (q.negOnePow : ℤ) • (
              (if a0 = b then sa • (op (iR.toAlgebraHom (vertexIdempotent R (t.v a0))) • y0) else 0) -
                sa • ∑ j, F' j b (op (iR.toAlgebraHom (t.δ a0 j)) • y0) -
                sa • ∑ j, op (iR.toAlgebraHom (t.δ j b)) • H y0 j)
          rw [hsumF, ← sub_eq_zero, smul_sub, smul_sub]
          rw [show ∀ x1 x2 x3 x4 x5 : Q.M,
              x1 - (x2 + (x3 - x4 - x5)) = -((x3 - x4) - (x1 + x5 - x2)) from fun _ _ _ _ _ ↦ by abel,
            heq1, neg_zero]
        · simp only [hF'_a0, LinearMap.comp_apply, LinearMap.proj_apply]
          let smV : V.M → V.M := fun z ↦ @SMul.smul _ _ V.rmodule.toSMul (op x) z
          have hproj_L : proj (op (iL.toAlgebraHom x) • y) =
              ((m * (t.deg a0 + 1)).negOnePow : ℤ) • smV (proj y) := by
            apply Subtype.ext
            change op (iR.toAlgebraHom (vertexIdempotent R (t.v a0))) • (op (iL.toAlgebraHom x) • y) =
              ((m * (t.deg a0 + 1)).negOnePow : ℤ) •
                (op (iL.toAlgebraHom (parityAlgHom D₁.algebra (t.deg a0 + 1) x)) •
                  (op (iR.toAlgebraHom (vertexIdempotent R (t.v a0))) • y))
            rw [parityAlgHom_of_mem D₁.algebra (t.deg a0 + 1) m hx, map_zsmul,
              show op (((m * (t.deg a0 + 1)).negOnePow : ℤ) • iL.toAlgebraHom x) =
                ((m * (t.deg a0 + 1)).negOnePow : ℤ) • op (iL.toAlgebraHom x) from rfl,
              smul_assoc, sgn_smul_smul', ← mul_smul, ← MulOpposite.op_mul, ← mul_smul, ← MulOpposite.op_mul,
              iR_e_comm_iL]
          have hc_L : c.1 (smV (proj y)) = @SMul.smul _ _ W.rmodule.toSMul (op x) (c.1 (proj y)) := c.2.2 x (proj y)
          change (-sa) • (c.1 (proj (op (iL.toAlgebraHom x) • y))).1 b =
            ((m * (t.deg b - t.deg a0 - 1)).negOnePow : ℤ) • (op (iL.toAlgebraHom x) • ((-sa) • (c.1 (proj y)).1 b))
          rw [hproj_L, map_zsmul, hc_L]
          change (-sa) • (((m * (t.deg a0 + 1)).negOnePow : ℤ) •
              (op (iL.toAlgebraHom (parityAlgHom D₁.algebra (t.deg b) x)) • (c.1 (proj y)).1 b)) = _
          rw [parityAlgHom_of_mem D₁.algebra (t.deg b) m hx, map_zsmul,
            show op (((m * t.deg b).negOnePow : ℤ) • iL.toAlgebraHom x) =
              ((m * t.deg b).negOnePow : ℤ) • op (iL.toAlgebraHom x) from rfl,
            smul_assoc, smul_comm (op (iL.toAlgebraHom x)) (-sa), smul_smul, smul_smul, smul_smul]
          congr 1
          calc (-sa) * ((m * (t.deg a0 + 1)).negOnePow : ℤ) * ((m * t.deg b).negOnePow : ℤ)
              = (-sa) * (((m * (t.deg a0 + 1)).negOnePow : ℤ) * ((m * t.deg b).negOnePow : ℤ)) := mul_assoc _ _ _
            _ = (-sa) * ((m * (t.deg b - t.deg a0 - 1)).negOnePow : ℤ) := by
                rw [← sgn_add', sgn_eq_of_even_sub' (b := m * (t.deg b - t.deg a0 - 1)) ⟨m * (t.deg a0 + 1), by ring⟩]
            _ = ((m * (t.deg b - t.deg a0 - 1)).negOnePow : ℤ) * (-sa) := mul_comm _ _
      · have hagt : a0.1 < a.1 := by have : a.1 ≠ a0.1 := fun h ↦ haa (Fin.ext h); dsimp [a0] at this ⊢; omega
        have hFa := hgt a hagt
        have hF'_eq : ∀ c, a0.1 < c.1 → ∀ b, F' c b = F c b := fun c hc b ↦ if_neg (fun h ↦ by subst h; omega)
        refine ⟨⟨fun b y ↦ by rw [hF'_eq a hagt b]; exact hFa.base.tgt b y,
          fun b y ↦ by rw [hF'_eq a hagt b]; exact hFa.base.src b y,
          fun b q y hy ↦ by rw [hF'_eq a hagt b]; exact hFa.base.mem b q y hy,
          fun b q y hy ↦ ?_⟩, fun b m x y hx ↦ by rw [hF'_eq a hagt b]; exact hFa.commL b m x y hx⟩
        rw [hF'_eq a hagt b]
        let y0 : Q.M := y
        change Q.d (F a b y0) = F a b (Q.d y0) + (q.negOnePow : ℤ) • (
          (if a = b then dSign D₂ t a • (op (iR.toAlgebraHom (vertexIdempotent R (t.v a))) • y0) else 0) -
          dSign D₂ t a • ∑ c, F' c b (op (iR.toAlgebraHom (t.δ a c)) • y0) -
          dSign D₂ t a • ∑ c, op (iR.toAlgebraHom (t.δ c b)) • F' a c y0)
        have hs1 : ∑ c, F' c b (op (iR.toAlgebraHom (t.δ a c)) • y0) =
            ∑ c, F c b (op (iR.toAlgebraHom (t.δ a c)) • y0) :=
          Finset.sum_congr rfl fun c _ ↦ by
            by_cases hc : a.1 < c.1
            · rw [hF'_eq c (hagt.trans hc) b]
            · simp [t.δ_tri a c (by omega)]
        have hs2 : ∑ c, op (iR.toAlgebraHom (t.δ c b)) • F' a c y0 =
            ∑ c, op (iR.toAlgebraHom (t.δ c b)) • F a c y0 :=
          Finset.sum_congr rfl fun c _ ↦ by rw [hF'_eq a hagt c]
        rw [hs1, hs2]; exact hFa.base.d_eq b q y0 hy
    · obtain ⟨F, hF⟩ := ih
      exact ⟨F, fun a ha ↦ hF a (by omega)⟩

/-- Extend a right DG `B`-module `Q` (whose `D₁`-restriction is K-projective and whose `D₂`-Hom
complexes are acyclic) strictly to a right DG `S`-module. -/
private lemma exists_restrict_shuffleDrinR_iso {ι : Type} (T : ι → DrinfeldTest D₂)
    (hTpf : ∀ k a b, IsPinFree isPin₂ ((T k).δ a b))
    (Q : DifferentialGradedModule.{0, 0, 0} (shuffleB D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂))
    (hQL : (acyclic' D₁.algebra).leftOrthogonal
      ((toHomotopyCategory D₁.algebra).obj (restrictScalars (shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂) Q)))
    (hac : ∀ k, (twistHomCx (restrictScalars (shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂) Q) (T k)).Acyclic) :
    ∃ Z : DifferentialGradedModule.{0, 0, 0} (shuffleS D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf),
      Nonempty (restrictScalars (shuffleDrinRHom D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf) Z ≅ Q) := by
  let iL := shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂
  let iR := shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂
  let φ := shuffleDrinRHom D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf
  let hpf₂' := fun {i j : Fin n₂} (e : (drinQuiver T).Hom i j) ↦
    drinIsPinFree D₂ isPin₂ hpf₂ T hTpf e
  let iLS := @shuffleInclL2 R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ (drinIsPin D₂ isPin₂ T) hpf₁ hpf₂'
  let iRS := @shuffleInclR2 R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ (drinIsPin D₂ isPin₂ T) hpf₁ hpf₂'
  choose F hF using fun k ↦ exists_isShuffleDrinAction D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ Q (T k) (hTpf k) hQL (hac k)
  let Hval : ∀ (k : ι) (a b : Fin (T k).size), (gradEndOppDGA Q).A := fun k a b ↦
    ⟨op (F k a b), Submodule.mem_iSup_of_mem _ fun q y hy ↦ (hF k a).base.mem b q y hy⟩
  let sol : DrinSolution T ((actEndHom Q).comp iR) :=
    { H := Hval
      H_mem := fun k a b q y hy ↦ (hF k a).base.mem b q y hy
      H_left := fun k a b ↦ Subtype.ext (unop_injective (LinearMap.ext fun y ↦ (hF k a).base.tgt b y))
      H_right := fun k a b ↦ Subtype.ext (unop_injective (LinearMap.ext fun y ↦ (hF k a).base.src b y))
      H_d := fun k a b ↦ Subtype.ext (unop_injective (LinearMap.ext fun y ↦ by
        change (gradEndRawD Q (op (F k a b))).unop y = _
        induction y using DirectSum.Decomposition.inductionOn Q.grading with
        | zero => simp [gradEndRawD]
        | add _ _ h1 h2 => simp only [map_add, h1, h2]
        | @homogeneous q y =>
          have hdeq : Q.d (F k a b y.1) = F k a b (Q.d y.1) + (q.negOnePow : ℤ) • (
              (if a = b then dSign D₂ (T k) a • (op (iR.toAlgebraHom (vertexIdempotent R ((T k).v a))) • y.1) else 0) -
              dSign D₂ (T k) a • ∑ c, F k c b (op (iR.toAlgebraHom ((T k).δ a c)) • y.1) -
              dSign D₂ (T k) a • ∑ c, op (iR.toAlgebraHom ((T k).δ c b)) • F k a c y.1) :=
            (hF k a).base.d_eq b q y.1 y.2
          rw [gradEndRawD_apply Q _ y.2, show (op (F k a b)).unop = F k a b from rfl,
            hdeq, add_sub_cancel_left, sgn_smul_smul']
          let ev : (gradEndOppDGA Q).A →+ Q.M := AddMonoidHom.mk' (fun z ↦ z.1.unop y.1) fun _ _ ↦ rfl
          have hite : ev (if a = b then dSign D₂ (T k) a • ((actEndHom Q).comp iR).toAlgebraHom (vertexIdempotent R ((T k).v a))
              else 0) =
              if a = b then dSign D₂ (T k) a • (op (iR.toAlgebraHom (vertexIdempotent R ((T k).v a))) • y.1) else 0 := by
            split_ifs <;> rfl
          have hs1 : ev (∑ c, ((actEndHom Q).comp iR).toAlgebraHom ((T k).δ a c) * Hval k c b) =
              ∑ c, F k c b (op (iR.toAlgebraHom ((T k).δ a c)) • y.1) :=
            (map_sum ev _ _).trans (Finset.sum_congr rfl fun _ _ ↦ rfl)
          have hs2 : ev (∑ c, Hval k a c * ((actEndHom Q).comp iR).toAlgebraHom ((T k).δ c b)) =
              ∑ c, op (iR.toAlgebraHom ((T k).δ c b)) • F k a c y.1 :=
            (map_sum ev _ _).trans (Finset.sum_congr rfl fun _ _ ↦ rfl)
          show _ = ev ((if a = b then dSign D₂ (T k) a • ((actEndHom Q).comp iR).toAlgebraHom (vertexIdempotent R ((T k).v a))
              else 0) - dSign D₂ (T k) a • ∑ c, ((actEndHom Q).comp iR).toAlgebraHom ((T k).δ a c) * Hval k c b -
              dSign D₂ (T k) a • ∑ c, Hval k a c * ((actEndHom Q).comp iR).toAlgebraHom ((T k).δ c b))
          rw [map_sub, map_sub, map_zsmul, map_zsmul, hite, hs1, hs2])) }
  let fL : D₁.algebra.Hom (gradEndOppDGA Q) := (actEndHom Q).comp iL
  let fR : (drinAlg T).Hom (gradEndOppDGA Q) := sol.dgHom
  have hcomm_mul : ∀ (p : TauCeti.Quiver.TotalPath (Fin n₁)) {a b : (gradEndOppDGA Q).A} {da db : ℤ},
      a * fL.toAlgebraHom (ofPath p) = ((p.2.2.addWeight D₁.degree * da).negOnePow : ℤ) • (fL.toAlgebraHom (ofPath p) * a) →
      b * fL.toAlgebraHom (ofPath p) = ((p.2.2.addWeight D₁.degree * db).negOnePow : ℤ) • (fL.toAlgebraHom (ofPath p) * b) →
      (a * b) * fL.toAlgebraHom (ofPath p) = ((p.2.2.addWeight D₁.degree * (da + db)).negOnePow : ℤ) • (fL.toAlgebraHom (ofPath p) * (a * b)) :=
    fun p {_ _ da db} ha hb ↦ by
      rw [mul_assoc, hb, mul_smul_comm, ← mul_assoc, ha, smul_mul_assoc, smul_smul, ← sgn_add', mul_assoc]
      congr 1; exact congrArg (fun n : ℤ ↦ (n.negOnePow : ℤ)) (by ring)
  have hcomm_arr : ∀ (p : TauCeti.Quiver.TotalPath (Fin n₁)) {u v : Fin n₂} (α : (drinQuiver T).Hom u v),
      pinCount isPin₁ p.2.2 = 0 ∨ drinIsPin D₂ isPin₂ T α = false →
      fR.toAlgebraHom (@ofArrow R (Fin n₂) _ (drinQuiver T) _ _ α) * fL.toAlgebraHom (ofPath p) =
        ((p.2.2.addWeight D₁.degree * drinDegree T α).negOnePow : ℤ) •
          (fL.toAlgebraHom (ofPath p) * fR.toAlgebraHom (@ofArrow R (Fin n₂) _ (drinQuiver T) _ _ α)) := by
    intro p u v α hα
    rcases α with α0 | ⟨k, a, b, rfl, rfl⟩
    · have hfr : fR.toAlgebraHom (@ofArrow R (Fin n₂) _ (drinQuiver T) _ _ (Sum.inl α0)) =
          (actEndHom Q).toAlgebraHom (iR.toAlgebraHom (ofArrow α0)) := by
        rw [← drinInclAlg_ofArrow]; exact sol.incl (ofArrow α0)
      rw [hfr]
      change (actEndHom Q).toAlgebraHom (iR.toAlgebraHom (ofArrow α0)) *
          (actEndHom Q).toAlgebraHom (iL.toAlgebraHom (ofPath p)) =
        ((p.2.2.addWeight D₁.degree * drinDegree T (Sum.inl α0)).negOnePow : ℤ) •
          ((actEndHom Q).toAlgebraHom (iL.toAlgebraHom (ofPath p)) *
            (actEndHom Q).toAlgebraHom (iR.toAlgebraHom (ofArrow α0)))
      rw [← map_mul, ← map_mul, ← map_zsmul]
      congr 1
      have hc := shuffleInclL2_comm_R2_ofPath D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ p ⟨u, v, α0.toPath⟩ (hα.imp_right fun h ↦ by
        change pinCount isPin₂ (Quiver.Path.nil.cons α0) = 0
        rw [pinCount_cons, pinCount_nil, show isPin₂ α0 = false from h]; rfl)
      rw [← ofArrow_eq_ofPath, Quiver.Hom.toPath, Quiver.Path.addWeight_cons, Quiver.Path.addWeight_nil, zero_add] at hc
      exact hc
    · have hfr : fR.toAlgebraHom (@ofArrow R (Fin n₂) _ (drinQuiver T) _ _ (Sum.inr ⟨k, a, b, rfl, rfl⟩)) =
          sol.H k a b := sol.gen k a b
      rw [hfr]
      apply Subtype.ext; apply unop_injective; apply LinearMap.ext; intro y
      change op (iL.toAlgebraHom (ofPath p)) • F k a b y =
        ((p.2.2.addWeight D₁.degree * ((T k).deg b - (T k).deg a - 1)).negOnePow : ℤ) •
          F k a b (op (iL.toAlgebraHom (ofPath p)) • y)
      rw [(hF k a).commL b _ (ofPath p) y (ofPath_mem_gradeBy D₁.degree p), sgn_smul_smul']
  have hcomm : ∀ (p : TauCeti.Quiver.TotalPath (Fin n₁))
      (q : @TauCeti.Quiver.TotalPath (Fin n₂) (drinQuiver T)),
      pinCount isPin₁ p.2.2 = 0 ∨ @pinCount n₂ (drinQuiver T) (drinIsPin D₂ isPin₂ T) _ _ q.2.2 = 0 →
      fR.toAlgebraHom (@ofPath R (Fin n₂) _ (drinQuiver T) q) * fL.toAlgebraHom (ofPath p) =
        ((p.2.2.addWeight D₁.degree * @Quiver.Path.addWeight (Fin n₂) (drinQuiver T) ℤ _ (drinDegree T) _ _ q.2.2).negOnePow : ℤ) •
          (fL.toAlgebraHom (ofPath p) * fR.toAlgebraHom (@ofPath R (Fin n₂) _ (drinQuiver T) q)) := by
    intro p ⟨u, v, q⟩ hq
    induction q with
    | nil =>
      rw [@Quiver.Path.addWeight_nil (Fin n₂) (drinQuiver T), mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul]
      rw [← @vertexIdempotent_eq_ofPath R (Fin n₂) _ (drinQuiver T), ← drinInclAlg_vertexIdempotent]
      have hfr : fR.toAlgebraHom (drinInclAlg T (vertexIdempotent R u)) =
          (actEndHom Q).toAlgebraHom (iR.toAlgebraHom (vertexIdempotent R u)) := sol.incl _
      rw [hfr]
      change (actEndHom Q).toAlgebraHom (iR.toAlgebraHom _) * (actEndHom Q).toAlgebraHom (iL.toAlgebraHom _) =
        (actEndHom Q).toAlgebraHom (iL.toAlgebraHom _) * (actEndHom Q).toAlgebraHom (iR.toAlgebraHom _)
      rw [← map_mul, ← map_mul, iR_e_comm_iL]
    | @cons w z q' α ih =>
      have hq' : pinCount isPin₁ p.2.2 = 0 ∨ @pinCount n₂ (drinQuiver T) (drinIsPin D₂ isPin₂ T) _ _ q' = 0 :=
        hq.imp_right fun h ↦ by
          rw [@pinCount_cons n₂ (drinQuiver T)] at h; split_ifs at h <;> omega
      have hα : pinCount isPin₁ p.2.2 = 0 ∨ drinIsPin D₂ isPin₂ T α = false :=
        hq.imp_right fun h ↦ by
          rw [@pinCount_cons n₂ (drinQuiver T)] at h
          cases hc : drinIsPin D₂ isPin₂ T α
          · rfl
          · simp [hc] at h
      have hpath : @ofPath R (Fin n₂) _ (drinQuiver T) ⟨u, z, @Quiver.Path.cons (Fin n₂) (drinQuiver T) _ _ _ q' α⟩ =
          @ofArrow R (Fin n₂) _ (drinQuiver T) _ _ α * @ofPath R (Fin n₂) _ (drinQuiver T) ⟨u, w, q'⟩ :=
        @ofPath_cons_eq' R _ n₂ (drinQuiver T) u w z q' α
      rw [hpath, map_mul, @Quiver.Path.addWeight_cons (Fin n₂) (drinQuiver T), add_comm]
      exact hcomm_mul p (hcomm_arr p α hα) (ih hq')
  let ρ : (shuffleS D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf).Hom (gradEndOppDGA Q) :=
    @shuffleLiftPair2 R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁ (drinIsPin D₂ isPin₂ T)
      hpf₁ hpf₂' (gradEndOppDGA Q) fL fR hcomm
  have hρ : ρ.comp φ = actEndHom Q := by
    have hdga_ext : ∀ {A C : DifferentialGradedAlgebra.{0, 0} R} {g₁ g₂ : A.Hom C},
        g₁.toAlgebraHom = g₂.toAlgebraHom → g₁ = g₂ := by
      rintro A C ⟨f₁, _, _⟩ ⟨f₂, _, _⟩ rfl; rfl
    refine shuffleHom2_ext D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ ?_ ?_
    · apply hdga_ext; apply AlgHom.ext; intro x
      have h1 := congrArg (fun g ↦ g.toAlgebraHom x) (shuffleDrinRHom_comp_inclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf)
      have h2 := congrArg (fun g ↦ g.toAlgebraHom x)
        (@shuffleLiftPair2_comp_inclL2 R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁
          (drinIsPin D₂ isPin₂ T) hpf₁ hpf₂' (gradEndOppDGA Q) fL fR hcomm)
      exact (congrArg ρ.toAlgebraHom h1).trans h2
    · apply hdga_ext; apply AlgHom.ext; intro y
      have h1 := congrArg (fun g ↦ g.toAlgebraHom y) (shuffleDrinRHom_comp_inclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf)
      have h2 := congrArg (fun g ↦ g.toAlgebraHom (drinInclAlg T y))
        (@shuffleLiftPair2_comp_inclR2 R _ n₁ n₂ Q₁ (drinQuiver T) D₁ (drinData T) isPin₁
          (drinIsPin D₂ isPin₂ T) hpf₁ hpf₂' (gradEndOppDGA Q) fL fR hcomm)
      exact (congrArg ρ.toAlgebraHom h1).trans (h2.trans (sol.incl y))
  exact ⟨moduleOfEndHom Q ρ, ⟨restrictModuleOfEndHomIso φ Q ρ hρ⟩⟩

end StrictLift

end CompactLoc

/-! ## Section 7: Compact localization for `shuffleDrinRHom` -/

section Main

variable {R : Type} [CommRing R] {n₁ n₂ : ℕ}
  [Q₁ : Quiver.{0} (Fin n₁)] [Q₂ : Quiver.{0} (Fin n₂)]
  {D₁ : QuiverDGData R (n := n₁)} {D₂ : QuiverDGData R (n := n₂)}
  {isPin₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → Bool}
  {isPin₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → Bool}
  {hpf₁ : ∀ {i j : Fin n₁} (e : Q₁.Hom i j), IsPinFree isPin₁ (D₁.boundary e)}
  {hpf₂ : ∀ {i j : Fin n₂} (e : Q₂.Hom i j), IsPinFree isPin₂ (D₂.boundary e)}
  {wt₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → ℕ} {wt₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → ℕ}
  {ι : Type} {T : ι → DrinfeldTest D₂} {hTpf : ∀ k a b, IsPinFree isPin₂ ((T k).δ a b)}

/-- Essential image of `derivedRestriction shuffleDrinRHom` consists precisely of the objects
right-shift-orthogonal to all induced tests `shuffleTestR k i`. -/
theorem exists_derivedRestriction_shuffleDrinR_iso_iff
    (hw₁ : IsWeighted R wt₁ D₁) (hw₂ : IsWeighted R wt₂ D₂)
    (Y : derivedCategory' (shuffleB D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂)) :
    (∀ (k : ι) (i : Fin n₁), ShiftOrthogonal
      ((toDerivedCategory' (shuffleB D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂)).obj
        (TwistCol.module (shuffleTestR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T k i))) Y) ↔
    ∃ Z, Nonempty ((derivedRestriction (shuffleDrinRHom D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf)).obj Z ≅ Y) := by
  let B := shuffleB D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂
  let φ := shuffleDrinRHom D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf
  let iL := shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂
  constructor
  · intro hY
    obtain ⟨X, ⟨eX⟩⟩ := exists_toDerivedCategory_iso Y
    obtain ⟨P, f, hf, hP⟩ := exists_quasiIso_leftOrthogonal_acyclic B X
    have : IsIso ((toDerivedCategory' B).map f) := (isIso_q_map_toHomotopyCategory_map_iff B f).mpr hf
    let eP := asIso ((toDerivedCategory' B).map f) ≪≫ eX
    have hPl : ∀ k i, ShiftOrthogonal ((toDerivedCategory' B).obj
        (TwistCol.module (shuffleTestR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T k i))) ((toDerivedCategory' B).obj P) :=
      fun k i ↦ (hY k i).iso (Iso.refl _) eP.symm
    have hPL : (acyclic' D₁.algebra).leftOrthogonal ((toHomotopyCategory D₁.algebra).obj (restrictScalars iL P)) :=
      kProj_restrict iL (shuffleInclL2_leftOrthogonal D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ hw₁ hw₂) hP
    obtain ⟨Z, ⟨g⟩⟩ := exists_restrict_shuffleDrinR_iso D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf P hPL
      fun k ↦ shuffle_twistHomCx_acyclic_of_local D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T P k fun i m F ↦
        toHomotopyCategory_map_eq_zero_of_local
          (shuffleDrinR_test_leftOrthogonal D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T k i) (hPl k i) m F
    exact ⟨(toDerivedCategory' _).obj Z,
      ⟨derivedRestrictionObjIso φ Z ≪≫ (toDerivedCategory' B).mapIso g ≪≫ eP⟩⟩
  · rintro ⟨Z, ⟨eZ⟩⟩ k i
    obtain ⟨X, ⟨eX⟩⟩ := exists_toDerivedCategory_iso Z
    refine ShiftOrthogonal.iso ?_ (Iso.refl _)
      ((derivedRestrictionObjIso φ X).symm ≪≫ (derivedRestriction φ).mapIso eX ≪≫ eZ)
    intro m f
    exact local_of_toHomotopyCategory_map_eq_zero
      (shuffleDrinR_test_leftOrthogonal D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T k i)
      (shuffle_toHomotopyCategory_eq_zero_of_twistHomCx_acyclic D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T _ k i
        (twistHomCx_restrict_shuffleDrinR_acyclic D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf X k)) m f

/-- **Right Drinfeld quotients of weighted two-quiver shuffle DG algebras are compact
localizations**, cut out by the finite family `{shuffleTestR k i}` over `(k, i) : ι × Fin n₁`. -/
theorem shuffleDrinR_compactLocalization
    (hw₁ : IsWeighted R wt₁ D₁) (hw₂ : IsWeighted R wt₂ D₂) :
    CompactLocalization (shuffleDrinRHom D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf) :=
  ⟨isHomologicalEpi_shuffleDrinR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T hTpf hw₁ hw₂, ι × Fin n₁,
    fun p ↦ (toDerivedCategory' (shuffleB D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂)).obj
      (TwistCol.module (shuffleTestR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T p.1 p.2)),
    fun p ↦ shuffleDrinR_test_compact D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ T p.1 p.2,
    fun Y ↦ by
      rw [← exists_derivedRestriction_shuffleDrinR_iso_iff hw₁ hw₂ (T := T) (hTpf := hTpf) Y]
      exact ⟨fun h k i ↦ h (k, i), fun h p ↦ h p.1 p.2⟩⟩

end Main

end IntegralARC.Kernel
