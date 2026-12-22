/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Kernel.DrinfeldQuotient
public import IntegralARC.Kernel.MatrixBlocksEpi

/-! # Weightedness, homological epimorphism, and universal property for Drinfeld quotients

Proves that for any weighted quiver DG presentation `D` and any family `T` of strictly upper
triangular twisted complexes (`DrinfeldTest D`):
1. `drinData T` is weighted (`isWeighted_drinData`), so its restriction to `D` is homotopically
   projective.
2. Every `D`-linear degree-0 chain map `drinAlg T → N` (into a DG `drinAlg T`-module `N`) vanishing
   on `D` is `D`-linearly null-homotopic (`drin_exists_nullHomotopy`), via the step formula
   `post * h_{a, b} * pre ↦ -((-1)^|post| * s(a)) • ∑ c, op (h_{c, b} * pre) • δ (post * h_{a, c})`.
3. `drinHom T : D.algebra.Hom (drinAlg T)` is a homological epimorphism (`isHomologicalEpi_drinHom`).
4. `DrinSolution.dgHom`: universal property extending `f : D.algebra.Hom C` + contracting homotopies
   for `f_*(T k)` to a DG algebra map `drinAlg T → C`.
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift DifferentialGradedModule MulOpposite
open scoped BigOperators

/-! ## Section 1: Abstract single-quiver step homotopy (`[Quiver.{0} (Fin n)]` = `Q⁺`) -/

namespace DrinHom

variable {R : Type} [CommRing R] {n : ℕ} [Quiver.{0} (Fin n)]
  {H₀ H₁ : Fin n → Fin n → Type} (cls : ∀ {i j : Fin n}, (i ⟶ j) ≃ (H₀ i j ⊕ H₁ i j))
  {ι : Type} (sz : ι → ℕ) (vx : ∀ k, Fin (sz k) → Fin n) (dg : ∀ k, Fin (sz k) → ℤ)
  (arrowOf : ∀ k (a b : Fin (sz k)), H₁ (vx k b) (vx k a))
  (proj : ∀ {i j : Fin n}, H₁ i j → Σ k : ι, Fin (sz k) × Fin (sz k))
  (proj_arrow : ∀ k a b, proj (arrowOf k a b) = ⟨k, a, b⟩)
  (proj_src : ∀ {i j} (g : H₁ i j), vx (proj g).1 (proj g).2.2 = i)
  (proj_tgt : ∀ {i j} (g : H₁ i j), vx (proj g).1 (proj g).2.1 = j)
  (arrow_proj : ∀ {i j} (g : H₁ i j),
    (ofArrow (k := R) (newArrow cls g) : pathAlgebra R (Fin n)) =
      ofArrow (k := R) (newArrow cls (arrowOf (proj g).1 (proj g).2.1 (proj g).2.2)))

abbrev sgn (k : ι) (a : Fin (sz k)) : ℤ := ((dg k a).negOnePow : ℤ)

abbrev gen (k : ι) (a b : Fin (sz k)) : pathAlgebra R (Fin n) :=
  ofArrow (k := R) (newArrow cls (arrowOf k a b))

private lemma negOnePow_sq (m : ℤ) : (m.negOnePow : ℤ) * (m.negOnePow : ℤ) = 1 := by
  rw [← Units.val_mul, Int.units_mul_self, Units.val_one]

private lemma negOnePow_add_sub (a b c : ℤ) :
    ((a + (b - c + 1)).negOnePow : ℤ) =
      -((a.negOnePow : ℤ) * (c.negOnePow : ℤ) * (b.negOnePow : ℤ)) := by
  rw [Int.negOnePow_add, Int.negOnePow_add, Int.negOnePow_sub, Int.negOnePow_one,
    Units.val_mul, Units.val_mul, Units.val_mul, Units.val_neg, Units.val_one]; ring

private lemma negOnePow_add_sub' (a b c : ℤ) :
    ((a + (b - c - 1)).negOnePow : ℤ) =
      -((a.negOnePow : ℤ) * (c.negOnePow : ℤ) * (b.negOnePow : ℤ)) := by
  rw [Int.negOnePow_add, Int.negOnePow_sub, Int.negOnePow_sub, Int.negOnePow_one,
    Units.val_mul, Units.val_mul, Units.val_mul, Units.val_neg, Units.val_one]; ring

variable (S : QuiverDGData R (n := n)) (Y : DifferentialGradedModule.{0, 0, 0} S.algebra)

local notation "P" => pathAlgebra R (Fin n)
local notation "e" => vertexIdempotent (k := R) (Q := Fin n)
local notation "G" => gradeBy R S.degree
local notation "dS" => liftDerivation R S.degree S.boundary

attribute [local instance] dgModuleP dgTowerP

/-- One step of the contracting homotopy, evaluated on a path split at its first new letter. -/
def stepOnPath (δ : P →ₗ[R] Y.M) (x : Quiver.TotalPath (Fin n)) : Y.M :=
  match splitPath cls x.2.2 with
  | .inl _ => 0
  | .inr fb =>
    let k := (proj fb.g).1
    let a := (proj fb.g).2.1
    let b := (proj fb.g).2.2
    let m : ℤ := fb.post.addWeight S.degree
    let u : P := ofPath (k := R) ⟨fb.d, x.2.1, fb.post⟩
    let w : P := ofPath (k := R) ⟨x.1, fb.c, liftOld cls fb.pre⟩
    (-((m.negOnePow : ℤ) * sgn sz dg k a)) •
      ∑ c : Fin (sz k), op (gen (R := R) cls sz vx arrowOf k c b * w) • δ (u * gen (R := R) cls sz vx arrowOf k a c)

/-- One step of the contracting homotopy as an `R`-linear map. -/
def step (δ : P →ₗ[R] Y.M) : P →ₗ[R] Y.M :=
  liftLinear R (stepOnPath cls sz vx dg arrowOf proj S Y δ)

theorem step_on_old (δ : P →ₗ[R] Y.M) {a b : Fin n} (q : @Quiver.Path (Fin n) (oldQuiver H₀) a b) :
    step cls sz vx dg arrowOf proj S Y δ (ofPath (k := R) ⟨a, b, liftOld cls q⟩) = 0 := by
  simp [step, stepOnPath, splitPath_liftOld]

include proj_arrow in
theorem step_on_split (δ : P →ₗ[R] Y.M) (k : ι) (a b : Fin (sz k)) {x y : Fin n}
    (pre : @Quiver.Path (Fin n) (oldQuiver H₀) x (vx k b)) (post : Quiver.Path (vx k a) y) :
    step cls sz vx dg arrowOf proj S Y δ
        (ofPath (k := R) ⟨_, _, post⟩ * gen (R := R) cls sz vx arrowOf k a b * ofPath (k := R) ⟨_, _, liftOld cls pre⟩) =
      (-(((post.addWeight S.degree).negOnePow : ℤ) * sgn sz dg k a)) •
        ∑ c : Fin (sz k), op (gen (R := R) cls sz vx arrowOf k c b * ofPath (k := R) ⟨_, _, liftOld cls pre⟩) •
          δ (ofPath (k := R) ⟨_, _, post⟩ * gen (R := R) cls sz vx arrowOf k a c) := by
  have hp : ofPath (k := R) ⟨vx k a, y, post⟩ * gen (R := R) cls sz vx arrowOf k a b *
      ofPath (k := R) ⟨x, vx k b, liftOld cls pre⟩ =
      ofPath (k := R) ⟨x, y,
        (liftOld cls pre).comp ((newArrow cls (arrowOf k a b)).toPath.comp post)⟩ := by
    rw [gen, ofArrow_eq_ofPath,
      show ofPath (k := R) ⟨vx k a, y, post⟩ *
          ofPath (k := R) ⟨vx k b, vx k a, (newArrow cls (arrowOf k a b)).toPath⟩ =
        ofPath (k := R) ⟨vx k b, y, (newArrow cls (arrowOf k a b)).toPath.comp post⟩ from
        ofPath_mul_ofPath_of_comp _ _,
      ofPath_mul_ofPath_of_comp]
  rw [hp, step, liftLinear_ofPath, stepOnPath]
  dsimp only
  rw [splitPath_assemble_inr]
  dsimp only
  have hp' := proj_arrow k a b
  generalize proj (arrowOf k a b) = p at hp' ⊢
  subst hp'; rfl

include proj_arrow in
theorem step_mul_gen_mul_old (δ : P →ₗ[R] Y.M) (k : ι) (a b : Fin (sz k))
    {m : ℤ} {u : P} (hu : u ∈ G m) {w : P} (hw : w ∈ countSpan R cls 0) :
    step cls sz vx dg arrowOf proj S Y δ (u * gen (R := R) cls sz vx arrowOf k a b * w) =
      (-((m.negOnePow : ℤ) * sgn sz dg k a)) •
        ∑ c : Fin (sz k), op (gen (R := R) cls sz vx arrowOf k c b * w) •
          δ (u * gen (R := R) cls sz vx arrowOf k a c) := by
  rw [gradeBy_eq_span_range] at hu
  induction hu using Submodule.span_induction with
  | zero => simp
  | add u1 u2 _ _ h1 h2 =>
    simp only [add_mul, map_add, smul_add, Finset.sum_add_distrib]; rw [h1, h2]
  | smul r u1 _ h1 =>
    rw [smul_mul_assoc, smul_mul_assoc, map_smul, h1, smul_comm r, Finset.smul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun c _ ↦ ?_)
    rw [smul_mul_assoc, map_smul, smul_comm r]
  | mem u0 hu0 =>
    obtain ⟨⟨⟨v1, v2, post⟩, hpost⟩, rfl⟩ := hu0
    dsimp only at hpost ⊢
    induction hw using Submodule.span_induction with
    | zero => simp
    | add w1 w2 _ _ h1 h2 =>
      simp only [mul_add, map_add, op_add, add_smul, Finset.sum_add_distrib, smul_add]; rw [h1, h2]
    | smul r w1 _ h1 =>
      rw [mul_smul_comm, map_smul, h1, smul_comm r, Finset.smul_sum]
      refine congrArg _ (Finset.sum_congr rfl fun c _ ↦ ?_)
      rw [mul_smul_comm, op_smul, smul_assoc]
    | mem w0 hw0 =>
      obtain ⟨⟨z1, z2, p⟩, hp, rfl⟩ := hw0
      obtain ⟨pre, hpre, -⟩ := exists_liftOld_of_newCount_eq_zero cls (Nat.le_zero.mp hp)
      dsimp only at hpre; rw [hpre]
      by_cases h1 : v1 = vx k a
      · subst h1
        by_cases h2 : z2 = vx k b
        · subst h2; rw [← hpost]
          exact step_on_split cls sz vx dg arrowOf proj proj_arrow S Y δ k a b pre post
        · have hz : ∀ c, gen (R := R) cls sz vx arrowOf k c b *
              ofPath (k := R) ⟨z1, z2, liftOld cls pre⟩ = 0 := by
            intro c; rw [gen, ofArrow_eq_ofPath]
            exact ofPath_mul_ofPath_of_not_composable h2
          rw [mul_assoc, hz a, mul_zero, map_zero]
          simp_rw [hz, op_zero, zero_smul, Finset.sum_const_zero, smul_zero]
      · have hz : ∀ c, ofPath (k := R) ⟨v1, v2, post⟩ * gen (R := R) cls sz vx arrowOf k a c = 0 := by
          intro c; rw [gen, ofArrow_eq_ofPath]
          exact ofPath_mul_ofPath_of_not_composable (Ne.symm h1)
        rw [hz b, zero_mul, map_zero]
        simp_rw [hz, map_zero, smul_zero, Finset.sum_const_zero, smul_zero]

theorem step_eq_zero_of_old (δ : P →ₗ[R] Y.M) {w : P} (hw : w ∈ countSpan R cls 0) :
    step cls sz vx dg arrowOf proj S Y δ w = 0 := by
  induction hw using Submodule.span_induction with
  | zero => exact map_zero _
  | add _ _ _ _ h1 h2 => rw [map_add, h1, h2, add_zero]
  | smul _ _ _ h1 => rw [map_smul, h1, smul_zero]
  | mem u hu =>
    obtain ⟨⟨a, b, p⟩, hp, rfl⟩ := hu
    obtain ⟨q, hq, -⟩ := exists_liftOld_of_newCount_eq_zero cls (Nat.le_zero.mp hp)
    dsimp only at hq; rw [hq]
    exact step_on_old cls sz vx dg arrowOf proj S Y δ q

include proj_arrow proj_src proj_tgt arrow_proj in
theorem step_mul_old (δ : P →ₗ[R] Y.M) (x : P) {c : P} (hc : c ∈ countSpan R cls 0) :
    step cls sz vx dg arrowOf proj S Y δ (x * c) =
      op c • step cls sz vx dg arrowOf proj S Y δ x := by
  induction x using induction_linear with
  | zero => simp
  | add x1 x2 h1 h2 => simp only [add_mul, map_add, smul_add, h1, h2]
  | single p r =>
    obtain ⟨a, b, q⟩ := p
    rw [single_eq_smul_ofPath, smul_mul_assoc, map_smul, map_smul, smul_comm]
    congr 1
    rcases hs : splitPath cls q with q0 | fb
    · have hq0 : ofPath (k := R) ⟨a, b, q⟩ ∈ countSpan R cls 0 := by
        rw [← assemble_splitPath cls q, hs, assemble]
        exact ofPath_mem_countSpan cls _ (by rw [newCount_liftOld])
      have hmul0 : ofPath (k := R) ⟨a, b, q⟩ * c ∈ countSpan R cls 0 := by
        simpa using mul_mem_countSpan (m := 0) (m' := 0) cls hq0 hc
      rw [step_eq_zero_of_old cls sz vx dg arrowOf proj S Y δ hq0, smul_zero,
        step_eq_zero_of_old cls sz vx dg arrowOf proj S Y δ hmul0]
    · obtain ⟨v1, v2, pre, g, post⟩ := fb
      set k := (proj g).1; set i := (proj g).2.1; set j := (proj g).2.2
      have hv1 : vx k j = v1 := proj_src g
      have hv2 : vx k i = v2 := proj_tgt g
      have hq : ofPath (k := R) ⟨a, b, q⟩ =
          ofPath (k := R) ⟨v2, b, post⟩ * gen (R := R) cls sz vx arrowOf k i j *
            ofPath (k := R) ⟨a, v1, liftOld cls pre⟩ := by
        rw [← assemble_splitPath cls q, hs, assemble,
          ← Quiver.Path.comp_assoc, ← ofPath_mul_ofPath_of_comp (k := R),
          ← ofPath_mul_ofPath_of_comp (k := R), ← ofArrow_eq_ofPath, arrow_proj g, mul_assoc]
      have hpre : ofPath (k := R) ⟨a, v1, liftOld cls pre⟩ ∈ countSpan R cls 0 :=
        ofPath_mem_countSpan cls _ (by rw [newCount_liftOld])
      have hpost_m : ofPath (k := R) ⟨v2, b, post⟩ ∈ G (post.addWeight S.degree) :=
        ofPath_mem_gradeBy S.degree ⟨v2, b, post⟩
      have hpc : ofPath (k := R) ⟨a, v1, liftOld cls pre⟩ * c ∈ countSpan R cls 0 := by
        simpa using mul_mem_countSpan (m := 0) (m' := 0) cls hpre hc
      rw [hq, mul_assoc,
        step_mul_gen_mul_old cls sz vx dg arrowOf proj proj_arrow S Y δ k i j hpost_m hpc,
        step_mul_gen_mul_old cls sz vx dg arrowOf proj proj_arrow S Y δ k i j hpost_m hpre,
        smul_comm (op c)]
      congr 1; rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [← mul_assoc, op_mul, mul_smul]

theorem step_mem (hdeg : ∀ k a b, S.degree (newArrow cls (arrowOf k a b)) = dg k b - dg k a - 1)
    (hdeg_g : ∀ {u v} (g : H₁ u v), S.degree (newArrow cls g) = dg (proj g).1 (proj g).2.2 - dg (proj g).1 (proj g).2.1 - 1)
    (δ : P →ₗ[R] Y.M) (hδm : ∀ m x, x ∈ G m → δ x ∈ Y.grading m)
    {m : ℤ} {x : P} (hx : x ∈ G m) :
    step cls sz vx dg arrowOf proj S Y δ x ∈ Y.grading (m - 1) := by
  rw [gradeBy_eq_span_range] at hx
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
  | smul _ _ _ h1 => rw [map_smul]; exact Submodule.smul_mem _ _ h1
  | mem w hw =>
    obtain ⟨⟨⟨a, b, q⟩, hq⟩, rfl⟩ := hw
    dsimp only at hq ⊢
    rw [step, liftLinear_ofPath, stepOnPath]; dsimp only
    rcases hs : splitPath cls q with q0 | fb
    · exact Submodule.zero_mem _
    · obtain ⟨v1, v2, pre, g, post⟩ := fb
      dsimp only
      set k := (proj g).1; set i := (proj g).2.1; set j := (proj g).2.2
      have hdg : S.degree (newArrow cls g) = dg k j - dg k i - 1 := hdeg_g g
      have htp : (newArrow cls g).toPath.addWeight S.degree = S.degree (newArrow cls g) := by
        change (Quiver.Path.nil.cons (newArrow cls g)).addWeight S.degree = _
        rw [Quiver.Path.addWeight_cons, Quiver.Path.addWeight_nil, zero_add]
      have hdeg_q : (liftOld cls pre).addWeight S.degree + (dg k j - dg k i - 1) +
          post.addWeight S.degree = m := by
        rw [← hq, ← assemble_splitPath cls q, hs, assemble,
          Quiver.Path.addWeight_comp, Quiver.Path.addWeight_comp, htp, hdg]
        ring
      refine Submodule.smul_of_tower_mem _ _ (Submodule.sum_mem _ fun c _ ↦ ?_)
      have hg1 : gen (R := R) cls sz vx arrowOf k i c ∈ G (dg k c - dg k i - 1) := by
        rw [← hdeg]; exact ofArrow_mem_gradeBy S.degree _
      have hg2 : gen (R := R) cls sz vx arrowOf k c j ∈ G (dg k j - dg k c - 1) := by
        rw [← hdeg]; exact ofArrow_mem_gradeBy S.degree _
      have hu := hδm _ _ (gradeBy_mul_gradeBy_le _ _ (Submodule.mul_mem_mul
        (ofPath_mem_gradeBy S.degree ⟨v2, b, post⟩) hg1))
      have hv := gradeBy_mul_gradeBy_le _ _ (Submodule.mul_mem_mul hg2
        (ofPath_mem_gradeBy S.degree ⟨a, v1, liftOld cls pre⟩))
      exact Y.mem_grading_congr (by linarith) (Y.smul_mem _ _ _ _ hu hv)

include proj_src proj_tgt in
theorem step_eq_zero (δ : P →ₗ[R] Y.M) {K : ℕ}
    (hδ0 : ∀ x ∈ countSpan R cls K, δ x = 0) {x : P} (hx : x ∈ countSpan R cls K) :
    step cls sz vx dg arrowOf proj S Y δ x = 0 := by
  induction hx using Submodule.span_induction with
  | zero => exact map_zero _
  | add _ _ _ _ h1 h2 => rw [map_add, h1, h2, add_zero]
  | smul _ _ _ h1 => rw [map_smul, h1, smul_zero]
  | mem w hw =>
    obtain ⟨⟨a, b, q⟩, hq, rfl⟩ := hw
    rw [step, liftLinear_ofPath, stepOnPath]; dsimp only
    rcases hs : splitPath cls q with q0 | fb
    · rfl
    · obtain ⟨v1, v2, pre, g, post⟩ := fb
      have h1 : newCount cls q ≤ K := hq
      have hcnt : newCount cls post + 1 ≤ K := by
        have ha := congrArg (newCount cls) ((assemble_splitPath cls q).symm.trans (congrArg (assemble cls) hs))
        simp only [assemble, newCount_comp, newCount_liftOld] at ha
        have h2 : newCount cls (newArrow cls g).toPath = 1 := by
          change newCount cls (Quiver.Path.nil.cons (newArrow cls g)) = 1
          rw [newCount_cons_new, newCount_nil]
        omega
      dsimp only
      rw [Finset.sum_eq_zero, smul_zero]
      intro c _
      have hmem : ofPath (k := R) ⟨v2, b, post⟩ * gen (R := R) cls sz vx arrowOf (proj g).1 (proj g).2.1 c ∈
          countSpan R cls K := by
        rw [gen, ofArrow_eq_ofPath]
        exact countSpan_mono cls hcnt (mul_mem_countSpan cls
          (ofPath_mem_countSpan cls post le_rfl)
          (ofPath_mem_countSpan cls _ (by
            change newCount cls (Quiver.Path.nil.cons _) ≤ 1
            rw [newCount_cons_new, newCount_nil])))
      rw [hδ0 _ hmem, smul_zero]

include proj_arrow in
/-- **Main single-step identity** on `u * h_{a, b}`. -/
theorem step_comm_gen (Δ : ∀ k (a b : Fin (sz k)), P)
    (hdeg : ∀ k a b, S.degree (newArrow cls (arrowOf k a b)) = dg k b - dg k a - 1)
    (hΔdeg : ∀ k a b, Δ k a b ∈ G (dg k b - dg k a + 1))
    (hΔ0 : ∀ k a b, Δ k a b ∈ countSpan R cls 0)
    (hbd : ∀ k a b, dS (gen (R := R) cls sz vx arrowOf k a b) =
      (if a = b then sgn sz dg k a • e (vx k a) else 0)
      - sgn sz dg k a • ∑ c, Δ k a c * gen (R := R) cls sz vx arrowOf k c b
      - sgn sz dg k a • ∑ c, gen (R := R) cls sz vx arrowOf k a c * Δ k c b)
    (δ : P →ₗ[R] Y.M)
    (hδr : ∀ x c, c ∈ countSpan R cls 0 → δ (x * c) = op c • δ x)
    (hδm : ∀ m x, x ∈ G m → δ x ∈ Y.grading m)
    (hδd : ∀ x, δ (dS x) = Y.d (δ x))
    {K : ℕ} (hδ0 : ∀ x ∈ countSpan R cls K, δ x = 0)
    (k : ι) (a b : Fin (sz k)) {m : ℤ} {u : P} (hu : u ∈ G m) (huK : u ∈ countSpan R cls K) :
    Y.d (step cls sz vx dg arrowOf proj S Y δ (u * gen (R := R) cls sz vx arrowOf k a b)) +
      step cls sz vx dg arrowOf proj S Y δ (dS (u * gen (R := R) cls sz vx arrowOf k a b)) =
      δ (u * gen (R := R) cls sz vx arrowOf k a b) := by
  have he0 : ∀ v : Fin n, e v ∈ countSpan R cls 0 := fun v ↦ by
    rw [vertexIdempotent_eq_ofPath]; exact ofPath_mem_countSpan cls _ (by simp)
  have hone : (1 : P) ∈ countSpan R cls 0 := by
    rw [one_def]; exact Submodule.sum_mem _ fun v _ ↦ he0 v
  have hgen_m : ∀ x y, gen (R := R) cls sz vx arrowOf k x y ∈ G (dg k y - dg k x - 1) := fun x y ↦ by
    rw [← hdeg]; exact ofArrow_mem_gradeBy S.degree _
  have hgen_r : ∀ x y, gen (R := R) cls sz vx arrowOf k x y * e (vx k y) = gen (R := R) cls sz vx arrowOf k x y :=
    fun _ _ ↦ ofArrow_mul_vertexIdempotent_self _
  have hs_u : ∀ x y, step cls sz vx dg arrowOf proj S Y δ (u * gen (R := R) cls sz vx arrowOf k x y) =
      (-((m.negOnePow : ℤ) * sgn sz dg k x)) •
        ∑ c, op (gen (R := R) cls sz vx arrowOf k c y) • δ (u * gen (R := R) cls sz vx arrowOf k x c) := fun x y ↦ by
    simpa only [mul_one] using
      step_mul_gen_mul_old cls sz vx dg arrowOf proj proj_arrow S Y δ k x y hu hone
  have hdu : dS u ∈ G (m + 1) := S.algebra.d_mem m u hu
  have hd_u : dS (u * gen (R := R) cls sz vx arrowOf k a b) =
      dS u * gen (R := R) cls sz vx arrowOf k a b + (m.negOnePow : ℤ) • (u * dS (gen (R := R) cls sz vx arrowOf k a b)) :=
    S.algebra.leibniz m _ u _ hu (hgen_m a b)
  have hstep_du : step cls sz vx dg arrowOf proj S Y δ (dS u * gen (R := R) cls sz vx arrowOf k a b) =
      ((m.negOnePow : ℤ) * sgn sz dg k a) •
        ∑ c, op (gen (R := R) cls sz vx arrowOf k c b) • δ (dS u * gen (R := R) cls sz vx arrowOf k a c) := by
    simpa only [mul_one, Int.negOnePow_add, Int.negOnePow_one, Units.val_mul, Units.val_neg,
      Units.val_one, mul_neg, mul_one, neg_mul, neg_neg] using
      step_mul_gen_mul_old cls sz vx dg arrowOf proj proj_arrow S Y δ k a b hdu hone
  have hite_d : ∀ c, δ (u * if a = c then sgn sz dg k a • e (vx k a) else 0) = 0 := by
    intro c; split_ifs
    · rw [mul_smul_comm, map_zsmul, hδ0 _ (by
        have := mul_mem_countSpan cls huK (he0 (vx k a)); simpa using this), smul_zero]
    · simp
  have step_eq_zero_of_u : ∀ x ∈ countSpan R cls K,
      step cls sz vx dg arrowOf proj S Y δ x = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | zero => exact map_zero _
    | add _ _ _ _ h1 h2 => rw [map_add, h1, h2, add_zero]
    | smul _ _ _ h1 => rw [map_smul, h1, smul_zero]
    | mem w hw =>
      obtain ⟨⟨v1, v2, q⟩, hq, rfl⟩ := hw
      rw [step, liftLinear_ofPath, stepOnPath]; dsimp only
      rcases hs : splitPath cls q with q0 | fb
      · rfl
      · obtain ⟨z1, z2, pre, g, post⟩ := fb
        have h1 : newCount cls q ≤ K := hq
        have hcnt : newCount cls post + 1 ≤ K := by
          have ha := congrArg (newCount cls) ((assemble_splitPath cls q).symm.trans (congrArg (assemble cls) hs))
          simp only [assemble, newCount_comp, newCount_liftOld] at ha
          have h2 : newCount cls (newArrow cls g).toPath = 1 := by
            change newCount cls (Quiver.Path.nil.cons _) = 1
            rw [newCount_cons_new, newCount_nil]
          omega
        dsimp only
        rw [Finset.sum_eq_zero, smul_zero]
        intro c _
        have hmem : ofPath (k := R) ⟨z2, v2, post⟩ * gen (R := R) cls sz vx arrowOf (proj g).1 (proj g).2.1 c ∈
            countSpan R cls K := by
          rw [gen, ofArrow_eq_ofPath]
          exact countSpan_mono cls hcnt (mul_mem_countSpan cls
            (ofPath_mem_countSpan cls post le_rfl)
            (ofPath_mem_countSpan cls _ (by
              change newCount cls (Quiver.Path.nil.cons _) ≤ 1
              rw [newCount_cons_new, newCount_nil])))
        rw [hδ0 _ hmem, smul_zero]
  have hite_s : step cls sz vx dg arrowOf proj S Y δ
      (u * if a = b then sgn sz dg k a • e (vx k a) else 0) = 0 := by
    split_ifs
    · rw [mul_smul_comm, map_zsmul, step_eq_zero_of_u, smul_zero]
      have := mul_mem_countSpan cls huK (he0 (vx k a)); simpa using this
    · simp
  -- Now expand `step (u * dS h_{ab})`
  have hstep_dh : (m.negOnePow : ℤ) • step cls sz vx dg arrowOf proj S Y δ
      (u * dS (gen (R := R) cls sz vx arrowOf k a b)) =
      -(∑ r, ∑ c, op (gen (R := R) cls sz vx arrowOf k c b) •
          δ (u * Δ k a r * gen (R := R) cls sz vx arrowOf k r c))
      + ∑ r, ∑ c, op (gen (R := R) cls sz vx arrowOf k c r * Δ k r b) •
          δ (u * gen (R := R) cls sz vx arrowOf k a c) := by
    rw [hbd k a b]
    simp only [mul_sub, mul_smul_comm, Finset.mul_sum, map_sub, map_zsmul, map_sum, hite_s, zero_sub]
    have ht1 : (m.negOnePow : ℤ) • sgn sz dg k a • ∑ r,
        step cls sz vx dg arrowOf proj S Y δ (u * (Δ k a r * gen (R := R) cls sz vx arrowOf k r b)) =
        ∑ r, ∑ c, op (gen (R := R) cls sz vx arrowOf k c b) •
          δ (u * Δ k a r * gen (R := R) cls sz vx arrowOf k r c) := by
      rw [Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← mul_assoc]
      have hud : u * Δ k a r ∈ G (m + (dg k r - dg k a + 1)) :=
        gradeBy_mul_gradeBy_le _ _ (Submodule.mul_mem_mul hu (hΔdeg k a r))
      have hs := step_mul_gen_mul_old cls sz vx dg arrowOf proj proj_arrow S Y δ k r b hud hone
      simp only [mul_one, negOnePow_add_sub, neg_mul, neg_neg] at hs
      rw [hs]
      simp only [smul_smul]
      have hm2 := negOnePow_sq m
      have ha2 := negOnePow_sq (dg k a)
      have hr2 := negOnePow_sq (dg k r)
      have hc : (m.negOnePow : ℤ) * (sgn sz dg k a *
          (((m.negOnePow : ℤ) * sgn sz dg k a * sgn sz dg k r) * sgn sz dg k r)) = 1 := by
        dsimp only [sgn]
        calc _ = ((m.negOnePow : ℤ) * (m.negOnePow : ℤ)) *
            (((dg k a).negOnePow : ℤ) * ((dg k a).negOnePow : ℤ)) *
            (((dg k r).negOnePow : ℤ) * ((dg k r).negOnePow : ℤ)) := by ring
          _ = 1 := by rw [hm2, ha2, hr2]; ring
      rw [hc, one_zsmul]
    have ht2 : (m.negOnePow : ℤ) • sgn sz dg k a • ∑ r,
        step cls sz vx dg arrowOf proj S Y δ (u * (gen (R := R) cls sz vx arrowOf k a r * Δ k r b)) =
        -(∑ r, ∑ c, op (gen (R := R) cls sz vx arrowOf k c r * Δ k r b) •
          δ (u * gen (R := R) cls sz vx arrowOf k a c)) := by
      rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← mul_assoc, step_mul_gen_mul_old cls sz vx dg arrowOf proj proj_arrow S Y δ k a r hu
        (hΔ0 k r b), smul_smul, smul_smul,
        show (m.negOnePow : ℤ) * sgn sz dg k a * -((m.negOnePow : ℤ) * sgn sz dg k a) = -1 from by
          dsimp only [sgn]
          calc _ = -(((m.negOnePow : ℤ) * (m.negOnePow : ℤ)) *
              (((dg k a).negOnePow : ℤ) * ((dg k a).negOnePow : ℤ))) := by ring
            _ = -1 := by rw [negOnePow_sq m, negOnePow_sq (dg k a)]; ring,
        neg_one_zsmul]
    rw [smul_sub, smul_neg, ht1, ht2, sub_neg_eq_add]
  -- Expand `Y.d (step (u * h_{ab}))`
  have hd_step : Y.d (step cls sz vx dg arrowOf proj S Y δ (u * gen (R := R) cls sz vx arrowOf k a b)) =
      -((m.negOnePow : ℤ) * sgn sz dg k a) •
        ∑ c, op (gen (R := R) cls sz vx arrowOf k c b) • δ (dS u * gen (R := R) cls sz vx arrowOf k a c)
      + ∑ c, ∑ r, op (gen (R := R) cls sz vx arrowOf k c b) •
          δ (u * Δ k a r * gen (R := R) cls sz vx arrowOf k r c)
      + ∑ c, ∑ r, op (Δ k r c * gen (R := R) cls sz vx arrowOf k c b) •
          δ (u * gen (R := R) cls sz vx arrowOf k a r)
      + δ (u * gen (R := R) cls sz vx arrowOf k a b)
      - ∑ c, ∑ r, op (Δ k c r * gen (R := R) cls sz vx arrowOf k r b) •
          δ (u * gen (R := R) cls sz vx arrowOf k a c)
      - ∑ c, ∑ r, op (gen (R := R) cls sz vx arrowOf k c r * Δ k r b) •
          δ (u * gen (R := R) cls sz vx arrowOf k a c) := by
    rw [hs_u a b, map_zsmul, map_sum, neg_smul, neg_smul, Finset.smul_sum]
    have hsq : ∀ y : Y.M, ((m.negOnePow : ℤ) * sgn sz dg k a) •
        (((m.negOnePow : ℤ) * sgn sz dg k a) • y) = y := fun y ↦ by
      rw [smul_smul]
      have hm2 := negOnePow_sq m; have ha2 := negOnePow_sq (dg k a)
      rw [show ((m.negOnePow : ℤ) * sgn sz dg k a) * ((m.negOnePow : ℤ) * sgn sz dg k a) = 1 from by
        nlinarith [show sgn sz dg k a = (dg k a).negOnePow from rfl], one_zsmul]
    have hper : ∀ c : Fin (sz k),
        -((m.negOnePow : ℤ) * sgn sz dg k a) •
          Y.d (op (gen (R := R) cls sz vx arrowOf k c b) • δ (u * gen (R := R) cls sz vx arrowOf k a c)) =
        -((m.negOnePow : ℤ) * sgn sz dg k a) •
          (op (gen (R := R) cls sz vx arrowOf k c b) • δ (dS u * gen (R := R) cls sz vx arrowOf k a c))
        + ∑ r, op (gen (R := R) cls sz vx arrowOf k c b) • δ (u * Δ k a r * gen (R := R) cls sz vx arrowOf k r c)
        + ∑ r, op (Δ k r c * gen (R := R) cls sz vx arrowOf k c b) • δ (u * gen (R := R) cls sz vx arrowOf k a r)
        + (if c = b then δ (u * gen (R := R) cls sz vx arrowOf k a c) else 0)
        - ∑ r, op (Δ k c r * gen (R := R) cls sz vx arrowOf k r b) • δ (u * gen (R := R) cls sz vx arrowOf k a c)
        - ∑ r, op (gen (R := R) cls sz vx arrowOf k c r * Δ k r b) • δ (u * gen (R := R) cls sz vx arrowOf k a c) := by
      intro c
      have huc := hδm _ _ (gradeBy_mul_gradeBy_le _ _ (Submodule.mul_mem_mul hu (hgen_m a c)))
      rw [Y.leibniz _ _ _ _ huc (hgen_m c b), ← hδd,
        S.algebra.leibniz m _ u _ hu (hgen_m a c), hbd k a c]
      simp only [mul_sub, mul_smul_comm, Finset.mul_sum, map_add, map_sub, map_zsmul, map_sum,
        hite_d c, zero_sub]
      change -((m.negOnePow : ℤ) * sgn sz dg k a) •
        (op (gen (R := R) cls sz vx arrowOf k c b) • _ +
          ((m + (dg k c - dg k a - 1)).negOnePow : ℤ) •
            (op (dS (gen (R := R) cls sz vx arrowOf k c b)) • δ (u * gen (R := R) cls sz vx arrowOf k a c))) = _
      rw [hbd k c b, negOnePow_add_sub', op_sub, op_sub, sub_smul, sub_smul,
        op_smul, op_smul,
        show op (∑ r, Δ k c r * gen (R := R) cls sz vx arrowOf k r b) =
          ∑ r, op (Δ k c r * gen (R := R) cls sz vx arrowOf k r b) from map_sum opAddEquiv _ _,
        show op (∑ r, gen (R := R) cls sz vx arrowOf k c r * Δ k r b) =
          ∑ r, op (gen (R := R) cls sz vx arrowOf k c r * Δ k r b) from map_sum opAddEquiv _ _,
        smul_assoc, smul_assoc, Finset.sum_smul, Finset.sum_smul]
      have hsc : ∀ y : Y.M, ((m.negOnePow : ℤ) * sgn sz dg k a) •
          (((m.negOnePow : ℤ) * sgn sz dg k a * sgn sz dg k c) • (sgn sz dg k c • y)) = y := by
        intro y; simp only [smul_smul]
        rw [show (m.negOnePow : ℤ) * sgn sz dg k a *
            ((m.negOnePow : ℤ) * sgn sz dg k a * sgn sz dg k c * sgn sz dg k c) = 1 from by
          dsimp only [sgn]
          calc _ = ((m.negOnePow : ℤ) * (m.negOnePow : ℤ)) *
              (((dg k a).negOnePow : ℤ) * ((dg k a).negOnePow : ℤ)) *
              (((dg k c).negOnePow : ℤ) * ((dg k c).negOnePow : ℤ)) := by ring
            _ = 1 := by rw [negOnePow_sq m, negOnePow_sq (dg k a), negOnePow_sq (dg k c)]; ring,
          one_zsmul]
      have hite_cb : ((m.negOnePow : ℤ) * sgn sz dg k a) •
          (((m.negOnePow : ℤ) * sgn sz dg k a * sgn sz dg k c) •
            (op (if c = b then sgn sz dg k c • e (vx k c) else 0) •
              δ (u * gen (R := R) cls sz vx arrowOf k a c))) =
          if c = b then δ (u * gen (R := R) cls sz vx arrowOf k a c) else 0 := by
        split_ifs
        · rw [op_smul, smul_assoc, hsc, ← hδr _ _ (he0 _), mul_assoc, hgen_r]
        · simp
      have hr_rew : ∀ r, op (gen (R := R) cls sz vx arrowOf k c b) •
            δ (u * (gen (R := R) cls sz vx arrowOf k a r * Δ k r c)) =
          op (Δ k r c * gen (R := R) cls sz vx arrowOf k c b) •
            δ (u * gen (R := R) cls sz vx arrowOf k a r) := by
        intro r; rw [← mul_assoc, hδr _ _ (hΔ0 k r c), op_mul, mul_smul]
      have hl_rew : ∀ r, u * (Δ k a r * gen (R := R) cls sz vx arrowOf k r c) =
          u * Δ k a r * gen (R := R) cls sz vx arrowOf k r c := fun _ ↦ (mul_assoc _ _ _).symm
      have hsc_sum : ∀ (f : Fin (sz k) → Y.M),
          ((m.negOnePow : ℤ) * sgn sz dg k a) •
            (((m.negOnePow : ℤ) * sgn sz dg k a * sgn sz dg k c) •
              (sgn sz dg k c • ∑ r, f r)) = ∑ r, f r := fun f ↦ hsc (∑ r, f r)
      have hsq_op : ∀ (f : Fin (sz k) → Y.M),
          ((m.negOnePow : ℤ) * sgn sz dg k a) •
            (op (gen (R := R) cls sz vx arrowOf k c b) •
              ((m.negOnePow : ℤ) • sgn sz dg k a • ∑ r, f r)) =
            ∑ r, op (gen (R := R) cls sz vx arrowOf k c b) • f r := by
        intro f
        rw [smul_smul, ← smul_comm ((m.negOnePow : ℤ) * sgn sz dg k a) (op _), hsq,
          Finset.smul_sum]
      simp only [smul_add, smul_sub, smul_neg, neg_smul, neg_neg, hite_cb, hsc_sum, hsq_op,
        hl_rew, hr_rew]
      abel
    have hsum : -(∑ c, ((m.negOnePow : ℤ) * sgn sz dg k a) •
        Y.d (op (gen (R := R) cls sz vx arrowOf k c b) • δ (u * gen (R := R) cls sz vx arrowOf k a c))) =
        ∑ c, -((m.negOnePow : ℤ) * sgn sz dg k a) •
          Y.d (op (gen (R := R) cls sz vx arrowOf k c b) • δ (u * gen (R := R) cls sz vx arrowOf k a c)) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun c _ ↦ by rw [neg_smul]
    rw [hsum]
    simp_rw [hper, Finset.sum_sub_distrib, Finset.sum_add_distrib, neg_smul,
      Finset.sum_neg_distrib, Finset.smul_sum, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hd_step, hd_u, map_add, map_zsmul, hstep_du, hstep_dh, neg_smul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun r c ↦ op (gen (R := R) cls sz vx arrowOf k c b) • δ (u * Δ k a r * gen (R := R) cls sz vx arrowOf k r c))]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun c r ↦ op (Δ k r c * gen (R := R) cls sz vx arrowOf k c b) • δ (u * gen (R := R) cls sz vx arrowOf k a r))]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun r c ↦ op (gen (R := R) cls sz vx arrowOf k c r * Δ k r b) • δ (u * gen (R := R) cls sz vx arrowOf k a c))]
  abel

end DrinHom

/-! ## Section 2: Application to `drinData T` — weightedness, epi, and universal property -/

section Apply

variable {R : Type} [CommRing R] {n : ℕ} [Q : Quiver.{0} (Fin n)] {D : QuiverDGData R (n := n)}
  {ι : Type} (T : ι → DrinfeldTest D)

local notation "Q⁺" => drinQuiver T
local notation "P" => pathAlgebra R (Fin n)
local notation "P⁺" => @pathAlgebra R (Fin n) _ (drinQuiver T)

/-- Arrow classification of `drinQuiver T`. -/
def drinCls : ∀ {i j : Fin n}, @Quiver.Hom (Fin n) Q⁺ i j ≃ (Q.Hom i j ⊕ DrinArrow T i j) :=
  fun {_ _} ↦ Equiv.refl _

theorem mapPath_drinIncl {a b : Fin n} (q : Quiver.Path a b) :
    @Prefunctor.mapPath (Fin n) Q (Fin n) Q⁺ (drinIncl T) a b q =
      @liftOld (Fin n) Q.Hom (DrinArrow T) Q⁺ (drinCls T) a b q := by
  induction q with
  | nil => rfl
  | cons q α ih => rw [@Prefunctor.mapPath_cons (Fin n) Q (Fin n) Q⁺, ih]; rfl

theorem drinInclAlg_ofPath {a b : Fin n} (q : Quiver.Path a b) :
    drinInclAlg T (ofPath (k := R) ⟨a, b, q⟩) =
      @ofPath R (Fin n) _ Q⁺ ⟨a, b, @liftOld (Fin n) Q.Hom (DrinArrow T) Q⁺ (drinCls T) a b q⟩ := by
  refine (@mapAlgHom_ofPath (Fin n) (Fin n) Q Q⁺ R _ _ _ (drinIncl T)
    (drinIncl_bijective T) ⟨a, b, q⟩).trans ?_
  rw [@Prefunctor.mapTotalPath_mk (Fin n) (Fin n) Q Q⁺]
  exact congrArg _ (congrArg (fun p ↦ (⟨a, b, p⟩ : @Quiver.TotalPath (Fin n) Q⁺))
    (mapPath_drinIncl T q))

theorem drinInclAlg_mem_countSpan (x : P) :
    drinInclAlg T x ∈ @countSpan R _ n Q⁺ Q.Hom (DrinArrow T) (drinCls T) 0 := by
  induction x using induction_linear with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | single p c =>
    obtain ⟨a, b, q⟩ := p
    rw [single_eq_smul_ofPath, map_smul, drinInclAlg_ofPath]
    refine Submodule.smul_mem _ c (@ofPath_mem_countSpan R _ n Q⁺ Q.Hom (DrinArrow T)
      (drinCls T) 0 a b _ ?_)
    rw [@newCount_liftOld (Fin n) Q.Hom (DrinArrow T) Q⁺]

theorem exists_drinInclAlg_of_mem_countSpan {x : P⁺}
    (hx : x ∈ @countSpan R _ n Q⁺ Q.Hom (DrinArrow T) (drinCls T) 0) :
    ∃ y : P, drinInclAlg T y = x := by
  induction hx using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨⟨a, b, p⟩, hp, rfl⟩ := hu
    obtain ⟨q, rfl, -⟩ := @exists_liftOld_of_newCount_eq_zero (Fin n) Q.Hom (DrinArrow T) Q⁺
      (drinCls T) a b p (Nat.le_zero.mp hp)
    exact ⟨_, drinInclAlg_ofPath T q⟩
  | zero => exact ⟨0, map_zero _⟩
  | add u w _ _ hu hw => obtain ⟨y, rfl⟩ := hu; obtain ⟨z, rfl⟩ := hw; exact ⟨y + z, map_add _ _ _⟩
  | smul r u _ hu => obtain ⟨y, rfl⟩ := hu; exact ⟨r • y, map_smul _ _ _⟩

theorem addWeight_liftOld_drinWt (wt : ∀ {i j : Fin n}, Q.Hom i j → ℕ) (M : ι → ℕ)
    {a b : Fin n} (q : Quiver.Path a b) :
    @Quiver.Path.addWeight (Fin n) Q⁺ ℕ _ (drinWt T wt M) a b
      (@liftOld (Fin n) Q.Hom (DrinArrow T) Q⁺ (drinCls T) a b q) = q.addWeight wt := by
  induction q with
  | nil =>
    rw [@liftOld_nil (Fin n) Q.Hom (DrinArrow T) Q⁺ (drinCls T),
      @Quiver.Path.addWeight_nil (Fin n) Q⁺, Quiver.Path.addWeight_nil]
  | cons q α ih =>
    rw [@liftOld_cons (Fin n) Q.Hom (DrinArrow T) Q⁺ (drinCls T),
      @Quiver.Path.addWeight_cons (Fin n) Q⁺, ih, Quiver.Path.addWeight_cons]; rfl

theorem drinInclAlg_mem_ltSpan (wt : ∀ {i j : Fin n}, Q.Hom i j → ℕ) (M : ι → ℕ)
    {K : ℕ} {x : P} (hx : x ∈ ltSpan R wt K) :
    drinInclAlg T x ∈ @ltSpan R _ n Q⁺ (drinWt T wt M) K := by
  induction hx using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨⟨a, b, q⟩, hq, rfl⟩ := hu
    rw [drinInclAlg_ofPath]
    exact @ofPath_mem_ltSpan R _ n Q⁺ (drinWt T wt M) K a b _
      (by rwa [addWeight_liftOld_drinWt])
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add u w _ _ hu hw => rw [map_add]; exact Submodule.add_mem _ hu hw
  | smul r u _ hu => rw [map_smul]; exact Submodule.smul_mem _ r hu

/-- Every `DrinfeldTest` matrix has a uniform weight bound. -/
theorem exists_drin_weight_bound (wt : ∀ {i j : Fin n}, Q.Hom i j → ℕ) (k : ι) :
    ∃ M : ℕ, ∀ a b : Fin (T k).size, (T k).δ a b ∈ ltSpan R wt (M + 1) := by
  have h1 : ∀ x : P, ∃ m : ℕ, x ∈ ltSpan R wt (m + 1) := by
    intro x
    induction x using induction_linear with
    | zero => exact ⟨0, Submodule.zero_mem _⟩
    | add x y hx hy =>
      obtain ⟨mx, hmx⟩ := hx; obtain ⟨my, hmy⟩ := hy
      exact ⟨max mx my, Submodule.add_mem _
        (ltSpan_mono wt (by omega) hmx) (ltSpan_mono wt (by omega) hmy)⟩
    | single p c =>
      obtain ⟨a, b, q⟩ := p
      rw [single_eq_smul_ofPath]
      exact ⟨q.addWeight wt, Submodule.smul_mem _ c (ofPath_mem_ltSpan wt q (by omega))⟩
  choose f hf using fun p : Fin (T k).size × Fin (T k).size ↦ h1 ((T k).δ p.1 p.2)
  exact ⟨Finset.univ.sup f, fun a b ↦ ltSpan_mono wt (Nat.add_le_add_right
    (Finset.le_sup (f := f) (Finset.mem_univ (a, b))) 1) (hf (a, b))⟩

/-- **Drinfeld quotients preserve weightedness.** -/
theorem isWeighted_drinData (wt : ∀ {i j : Fin n}, Q.Hom i j → ℕ) (M : ι → ℕ)
    (hw : IsWeighted R wt D) (hM : ∀ k a b, (T k).δ a b ∈ ltSpan R wt (M k + 1)) :
    @IsWeighted R _ n Q⁺ (drinWt T wt M) (drinData T) := by
  intro i j α
  rcases α with α | ⟨k, a, b, rfl, rfl⟩
  · exact drinInclAlg_mem_ltSpan T wt M (hw α)
  · change drinGenBoundary T k a b ∈ @ltSpan R _ n Q⁺ (drinWt T wt M)
      ((M k + 1) * (b.1 + (T k).size - a.1) + 1)
    have hgen : ∀ x y : Fin (T k).size,
        @Quiver.Path.addWeight (Fin n) Q⁺ ℕ _ (drinWt T wt M) _ _
          (@Quiver.Hom.toPath (Fin n) Q⁺ _ _ (drinArrow T k x y)) =
          (M k + 1) * (y.1 + (T k).size - x.1) + 1 := fun x y ↦ by
      rw [show @Quiver.Hom.toPath (Fin n) Q⁺ _ _ (drinArrow T k x y) =
          @Quiver.Path.cons (Fin n) Q⁺ _ _ _ (@Quiver.Path.nil (Fin n) Q⁺ _) (drinArrow T k x y)
          from rfl, @Quiver.Path.addWeight_cons (Fin n) Q⁺,
        @Quiver.Path.addWeight_nil (Fin n) Q⁺, zero_add]; rfl
    refine Submodule.sub_mem _ (Submodule.sub_mem _ ?_ ?_) ?_
    · split_ifs
      · refine Submodule.smul_of_tower_mem _ _ ?_
        rw [@vertexIdempotent_eq_ofPath R (Fin n) _ Q⁺]
        exact @ofPath_mem_ltSpan R _ n Q⁺ (drinWt T wt M) _ _ _ _
          (by rw [@Quiver.Path.addWeight_nil (Fin n) Q⁺]; omega)
      · exact Submodule.zero_mem _
    · refine Submodule.smul_of_tower_mem _ _ (Submodule.sum_mem _ fun c _ ↦ ?_)
      by_cases hac : c.1 ≤ a.1
      · rw [drinDelta, (T k).δ_tri a c hac, map_zero, zero_mul]; exact Submodule.zero_mem _
      · have hd := drinInclAlg_mem_ltSpan T wt M (hM k a c)
        have hmul := @mul_ofPath_mem_ltSpan R _ n Q⁺ (drinWt T wt M) (M k + 1) _ _
          (@Quiver.Hom.toPath (Fin n) Q⁺ _ _ (drinArrow T k c b)) _ hd
        rw [hgen c b, ← @ofArrow_eq_ofPath R (Fin n) _ Q⁺] at hmul
        have hle : M k + 1 + ((M k + 1) * (b.1 + (T k).size - c.1) + 1) ≤
            (M k + 1) * (b.1 + (T k).size - a.1) + 1 := by
          have ha := a.2; have hc := c.2
          have hdiff : b.1 + (T k).size - c.1 + 1 ≤ b.1 + (T k).size - a.1 := by omega
          nlinarith
        exact (@ltSpan_mono R _ n Q⁺ (drinWt T wt M) _ _ hle) hmul
    · refine Submodule.smul_of_tower_mem _ _ (Submodule.sum_mem _ fun c _ ↦ ?_)
      by_cases hcb : b.1 ≤ c.1
      · rw [drinDelta, (T k).δ_tri c b hcb, map_zero, mul_zero]; exact Submodule.zero_mem _
      · have hd := drinInclAlg_mem_ltSpan T wt M (hM k c b)
        have hmul := @ofPath_mul_mem_ltSpan R _ n Q⁺ (drinWt T wt M) (M k + 1) _ _
          (@Quiver.Hom.toPath (Fin n) Q⁺ _ _ (drinArrow T k a c)) _ hd
        rw [hgen a c, ← @ofArrow_eq_ofPath R (Fin n) _ Q⁺] at hmul
        have hle : (M k + 1) * (c.1 + (T k).size - a.1) + 1 + (M k + 1) ≤
            (M k + 1) * (b.1 + (T k).size - a.1) + 1 := by
          have ha := a.2; have hc := c.2
          have hdiff : c.1 + (T k).size - a.1 + 1 ≤ b.1 + (T k).size - a.1 := by omega
          nlinarith
        exact (@ltSpan_mono R _ n Q⁺ (drinWt T wt M) _ _ hle) hmul

/-- A solution to the Drinfeld quotient relations in a target DG algebra `C`. -/
structure DrinSolution {C : DifferentialGradedAlgebra.{0, 0} R} (f : D.algebra.Hom C) where
  H : ∀ k : ι, Fin (T k).size → Fin (T k).size → C.A
  H_mem : ∀ k a b, H k a b ∈ C.grading ((T k).deg b - (T k).deg a - 1)
  H_left : ∀ k a b, f.toAlgebraHom (vertexIdempotent R ((T k).v a)) * H k a b = H k a b
  H_right : ∀ k a b, H k a b * f.toAlgebraHom (vertexIdempotent R ((T k).v b)) = H k a b
  H_d : ∀ k a b, C.d (H k a b) =
    (if a = b then dSign D (T k) a • f.toAlgebraHom (vertexIdempotent R ((T k).v a)) else 0)
    - dSign D (T k) a • ∑ c, f.toAlgebraHom ((T k).δ a c) * H k c b
    - dSign D (T k) a • ∑ c, H k a c * f.toAlgebraHom ((T k).δ c b)

end Apply

end IntegralARC.Kernel
