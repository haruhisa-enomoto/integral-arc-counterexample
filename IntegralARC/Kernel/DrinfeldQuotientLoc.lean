/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Kernel.DrinfeldQuotientEpi

/-! # Homological epimorphism and universal property for Drinfeld quotients

Completes the epimorphism and universal-property half of `DrinfeldQuotientEpi.lean`:
1. `DrinHom.step_comm_eq` and `DrinHom.exists_nullHomotopy`: iterates `step` over `countSpan K`.
2. `isHomologicalEpi_drinHom`: for any weighted quiver DG presentation `D` and any family `T` of
   strictly upper triangular twisted complexes, `drinHom T : D.algebra.Hom (drinAlg T)` is a
   homological epimorphism.
3. `DrinSolution.dgHom`, `DrinSolution.incl`, `DrinSolution.gen`, and `drinAlg_ext`: universal
   property of `drinAlg T`.
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift DifferentialGradedModule MulOpposite
open scoped BigOperators

/-! ## Section 1: Iterated step homotopy -/

namespace DrinHom

variable {R : Type} [CommRing R] {n : ℕ} [Quiver.{0} (Fin n)]
  {H₀ H₁ : Fin n → Fin n → Type} (cls : ∀ {i j : Fin n}, (i ⟶ j) ≃ (H₀ i j ⊕ H₁ i j))
  {ι : Type} (sz : ι → ℕ) (vx : ∀ k, Fin (sz k) → Fin n) (dg : ∀ k, Fin (sz k) → ℤ)
  (arrowOf : ∀ k (a b : Fin (sz k)), H₁ (vx k b) (vx k a))
  (proj : ∀ {i j : Fin n}, H₁ i j → Σ k : ι, Fin (sz k) × Fin (sz k))
  (S : QuiverDGData R (n := n)) (Y : DifferentialGradedModule.{0, 0, 0} S.algebra)

local notation "P" => pathAlgebra R (Fin n)
local notation "G" => gradeBy R S.degree
local notation "dS" => liftDerivation R S.degree S.boundary

attribute [local instance] dgModuleP dgTowerP

/-- `step` satisfies `Y.d (step δ x) + step δ (dS x) = δ x` on `countSpan (K + 1)` when `δ`
vanishes on `countSpan K`. -/
theorem step_comm_eq
    (proj_arrow : ∀ k a b, proj (arrowOf k a b) = ⟨k, a, b⟩)
    (proj_src : ∀ {i j} (g : H₁ i j), vx (proj g).1 (proj g).2.2 = i)
    (proj_tgt : ∀ {i j} (g : H₁ i j), vx (proj g).1 (proj g).2.1 = j)
    (arrow_proj : ∀ {i j} (g : H₁ i j),
      (ofArrow (k := R) (newArrow cls g) : P) =
        ofArrow (k := R) (newArrow cls (arrowOf (proj g).1 (proj g).2.1 (proj g).2.2)))
    (Δ : ∀ k (a b : Fin (sz k)), P)
    (hdeg : ∀ k a b, S.degree (newArrow cls (arrowOf k a b)) = dg k b - dg k a - 1)
    (hdeg_g : ∀ {u v} (g : H₁ u v),
      S.degree (newArrow cls g) = dg (proj g).1 (proj g).2.2 - dg (proj g).1 (proj g).2.1 - 1)
    (hΔdeg : ∀ k a b, Δ k a b ∈ G (dg k b - dg k a + 1))
    (hΔ0 : ∀ k a b, Δ k a b ∈ countSpan R cls 0)
    (hd_old : ∀ {w : P}, w ∈ countSpan R cls 0 → dS w ∈ countSpan R cls 0)
    (hbd : ∀ k a b, dS (gen (R := R) cls sz vx arrowOf k a b) =
      (if a = b then sgn sz dg k a • vertexIdempotent R (vx k a) else 0)
      - sgn sz dg k a • ∑ c, Δ k a c * gen (R := R) cls sz vx arrowOf k c b
      - sgn sz dg k a • ∑ c, gen (R := R) cls sz vx arrowOf k a c * Δ k c b)
    (δ : P →ₗ[R] Y.M)
    (hδr : ∀ x c, c ∈ countSpan R cls 0 → δ (x * c) = op c • δ x)
    (hδm : ∀ m x, x ∈ G m → δ x ∈ Y.grading m)
    (hδd : ∀ x, δ (dS x) = Y.d (δ x))
    {K : ℕ} (hδ0 : ∀ x ∈ countSpan R cls K, δ x = 0)
    {x : P} (hx : x ∈ countSpan R cls (K + 1)) :
    Y.d (step cls sz vx dg arrowOf proj S Y δ x) +
      step cls sz vx dg arrowOf proj S Y δ (dS x) = δ x := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ h1 h2 => simp only [map_add]; rw [← h1, ← h2]; abel
  | smul r _ _ h1 => simp only [map_smul, ← smul_add, h1]
  | mem w hw =>
    obtain ⟨⟨a, b, q⟩, hq, rfl⟩ := hw
    rcases hs : splitPath cls q with q0 | fb
    · have hq0 : ofPath (k := R) ⟨a, b, q⟩ ∈ countSpan R cls 0 := by
        rw [← assemble_splitPath cls q, hs, assemble]
        exact ofPath_mem_countSpan cls _ (by rw [newCount_liftOld])
      rw [step_eq_zero_of_old cls sz vx dg arrowOf proj S Y δ hq0,
        step_eq_zero_of_old cls sz vx dg arrowOf proj S Y δ (hd_old hq0),
        hδ0 _ (countSpan_mono cls (Nat.zero_le K) hq0), map_zero, add_zero]
    · obtain ⟨v1, v2, pre, g, post⟩ := fb
      set k := (proj g).1; set i := (proj g).2.1; set j := (proj g).2.2
      have hpre0 : ofPath (k := R) ⟨a, v1, liftOld cls pre⟩ ∈ countSpan R cls 0 :=
        ofPath_mem_countSpan cls _ (by rw [newCount_liftOld])
      have hpostK : ofPath (k := R) ⟨v2, b, post⟩ ∈ countSpan R cls K := by
        have ha := congrArg (newCount cls)
          ((assemble_splitPath cls q).symm.trans (congrArg (assemble cls) hs))
        simp only [assemble, newCount_comp, newCount_liftOld] at ha
        have h2 : newCount cls (newArrow cls g).toPath = 1 := by
          change newCount cls (Quiver.Path.nil.cons _) = 1
          rw [newCount_cons_new, newCount_nil]
        have h1 : newCount cls q ≤ K + 1 := hq
        exact ofPath_mem_countSpan cls post (by omega)
      have hq_eq : ofPath (k := R) ⟨a, b, q⟩ =
          (ofPath (k := R) ⟨v2, b, post⟩ * gen (R := R) cls sz vx arrowOf k i j) *
            ofPath (k := R) ⟨a, v1, liftOld cls pre⟩ := by
        rw [← assemble_splitPath cls q, hs, assemble, ← Quiver.Path.comp_assoc,
          ← ofPath_mul_ofPath_of_comp (k := R), ← ofPath_mul_ofPath_of_comp (k := R),
          ← ofArrow_eq_ofPath, arrow_proj g, mul_assoc]
      set ug : P := ofPath (k := R) ⟨v2, b, post⟩ * gen (R := R) cls sz vx arrowOf k i j
      set pr : P := ofPath (k := R) ⟨a, v1, liftOld cls pre⟩
      have hpost_m := ofPath_mem_gradeBy (k := R) S.degree ⟨v2, b, post⟩
      have hgen_m : gen (R := R) cls sz vx arrowOf k i j ∈ G (dg k j - dg k i - 1) := by
        rw [← hdeg]; exact ofArrow_mem_gradeBy S.degree _
      have hug_m : ug ∈ G (post.addWeight S.degree + (dg k j - dg k i - 1)) :=
        gradeBy_mul_gradeBy_le _ _ (Submodule.mul_mem_mul hpost_m hgen_m)
      have hpr_m := ofPath_mem_gradeBy (k := R) S.degree ⟨a, v1, liftOld cls pre⟩
      have hcomm := step_comm_gen cls sz vx dg arrowOf proj proj_arrow S Y Δ hdeg hΔdeg hΔ0 hbd
        δ hδr hδm hδd hδ0 k i j hpost_m hpostK
      have hstep_m := step_mem cls sz vx dg arrowOf proj S Y hdeg hdeg_g δ hδm hug_m
      have hd_ugpr : dS (ug * pr) = dS ug * pr +
          ((post.addWeight S.degree + (dg k j - dg k i - 1)).negOnePow : ℤ) • (ug * dS pr) :=
        S.algebra.leibniz _ _ ug pr hug_m hpr_m
      dsimp only
      rw [hq_eq,
        step_mul_old cls sz vx dg arrowOf proj proj_arrow proj_src proj_tgt arrow_proj S Y δ ug hpre0,
        hd_ugpr, map_add, map_zsmul,
        step_mul_old cls sz vx dg arrowOf proj proj_arrow proj_src proj_tgt arrow_proj S Y δ (dS ug) hpre0,
        step_mul_old cls sz vx dg arrowOf proj proj_arrow proj_src proj_tgt arrow_proj S Y δ ug (hd_old hpre0),
        Y.leibniz _ _ _ pr hstep_m hpr_m, hδr ug pr hpre0, ← hcomm, smul_add]
      have hneg : ((post.addWeight S.degree + (dg k j - dg k i - 1) - 1).negOnePow : ℤ) =
          -((post.addWeight S.degree + (dg k j - dg k i - 1)).negOnePow : ℤ) := by
        rw [Int.negOnePow_sub, Int.negOnePow_one, Units.val_mul, Units.val_neg, Units.val_one]; ring
      change _ + ((post.addWeight S.degree + (dg k j - dg k i - 1) - 1).negOnePow : ℤ) • _ + _ = _
      rw [hneg, neg_smul]
      abel

/-- `stepComm δ = Y.d ∘ step δ + step δ ∘ dS`. -/
def stepComm (δ : P →ₗ[R] Y.M) : P →ₗ[R] Y.M :=
  Y.d ∘ₗ step cls sz vx dg arrowOf proj S Y δ + step cls sz vx dg arrowOf proj S Y δ ∘ₗ dS

/-- Residual cycle after `k` steps of the homotopy. -/
def stepSeq (δ : P →ₗ[R] Y.M) : ℕ → (P →ₗ[R] Y.M)
  | 0 => δ
  | k + 1 => stepSeq δ k - stepComm cls sz vx dg arrowOf proj S Y (stepSeq δ k)

/-- The total homotopy on a single path. -/
def totalOnPath (δ : P →ₗ[R] Y.M) (x : Quiver.TotalPath (Fin n)) : Y.M :=
  ∑ k ∈ Finset.range (newCount cls x.2.2 + 1),
    step cls sz vx dg arrowOf proj S Y (stepSeq cls sz vx dg arrowOf proj S Y δ k) (ofPath (k := R) x)

/-- The total homotopy as an `R`-linear map. -/
def totalHom (δ : P →ₗ[R] Y.M) : P →ₗ[R] Y.M :=
  liftLinear R (totalOnPath cls sz vx dg arrowOf proj S Y δ)

/-- **A relative cycle vanishing on the old subalgebra is null-homotopic** by an old-linear
homotopy. -/
theorem exists_nullHomotopy
    (proj_arrow : ∀ k a b, proj (arrowOf k a b) = ⟨k, a, b⟩)
    (proj_src : ∀ {i j} (g : H₁ i j), vx (proj g).1 (proj g).2.2 = i)
    (proj_tgt : ∀ {i j} (g : H₁ i j), vx (proj g).1 (proj g).2.1 = j)
    (arrow_proj : ∀ {i j} (g : H₁ i j),
      (ofArrow (k := R) (newArrow cls g) : P) =
        ofArrow (k := R) (newArrow cls (arrowOf (proj g).1 (proj g).2.1 (proj g).2.2)))
    (Δ : ∀ k (a b : Fin (sz k)), P)
    (hdeg : ∀ k a b, S.degree (newArrow cls (arrowOf k a b)) = dg k b - dg k a - 1)
    (hdeg_g : ∀ {u v} (g : H₁ u v),
      S.degree (newArrow cls g) = dg (proj g).1 (proj g).2.2 - dg (proj g).1 (proj g).2.1 - 1)
    (hΔdeg : ∀ k a b, Δ k a b ∈ G (dg k b - dg k a + 1))
    (hΔ0 : ∀ k a b, Δ k a b ∈ countSpan R cls 0)
    (hd_old : ∀ {w : P}, w ∈ countSpan R cls 0 → dS w ∈ countSpan R cls 0)
    (hd_cnt : ∀ {K : ℕ} {x : P}, x ∈ countSpan R cls K → dS x ∈ countSpan R cls K)
    (hbd : ∀ k a b, dS (gen (R := R) cls sz vx arrowOf k a b) =
      (if a = b then sgn sz dg k a • vertexIdempotent R (vx k a) else 0)
      - sgn sz dg k a • ∑ c, Δ k a c * gen (R := R) cls sz vx arrowOf k c b
      - sgn sz dg k a • ∑ c, gen (R := R) cls sz vx arrowOf k a c * Δ k c b)
    (δ : P →ₗ[R] Y.M)
    (hδr : ∀ x c, c ∈ countSpan R cls 0 → δ (x * c) = op c • δ x)
    (hδm : ∀ m x, x ∈ G m → δ x ∈ Y.grading m)
    (hδd : ∀ x, δ (dS x) = Y.d (δ x))
    (h0 : ∀ x ∈ countSpan R cls 0, δ x = 0) :
    ∃ H : P →ₗ[R] Y.M,
      (∀ x c, c ∈ countSpan R cls 0 → H (x * c) = op c • H x) ∧
      (∀ m x, x ∈ G m → H x ∈ Y.grading (m - 1)) ∧
      ∀ x, δ x = Y.d (H x) + H (dS x) := by
  let sq := stepSeq cls sz vx dg arrowOf proj S Y δ
  have hcyc : ∀ k,
      (∀ x c, c ∈ countSpan R cls 0 → sq k (x * c) = op c • sq k x) ∧
      (∀ m x, x ∈ G m → sq k x ∈ Y.grading m) ∧
      (∀ x, sq k (dS x) = Y.d (sq k x)) := by
    intro k; induction k with
    | zero => exact ⟨hδr, hδm, hδd⟩
    | succ k ih =>
      obtain ⟨hr, hm, hd⟩ := ih
      refine ⟨fun x c hc ↦ ?_, fun m x hx ↦ ?_, fun x ↦ ?_⟩
      · have hxc : ∀ (y : P), (sq k - stepComm cls sz vx dg arrowOf proj S Y (sq k)) y =
            sq k y - (Y.d (step cls sz vx dg arrowOf proj S Y (sq k) y) +
              step cls sz vx dg arrowOf proj S Y (sq k) (dS y)) := fun _ ↦ rfl
        change (sq k - stepComm cls sz vx dg arrowOf proj S Y (sq k)) (x * c) =
          op c • (sq k - stepComm cls sz vx dg arrowOf proj S Y (sq k)) x
        rw [hxc, hxc, hr x c hc,
          step_mul_old cls sz vx dg arrowOf proj proj_arrow proj_src proj_tgt arrow_proj S Y (sq k) x hc,
          smul_sub, smul_add]
        congr 1
        have hlin : ∀ (x c : P), c ∈ countSpan R cls 0 →
            Y.d (op c • step cls sz vx dg arrowOf proj S Y (sq k) x) +
              step cls sz vx dg arrowOf proj S Y (sq k) (dS (x * c)) =
            op c • Y.d (step cls sz vx dg arrowOf proj S Y (sq k) x) +
              op c • step cls sz vx dg arrowOf proj S Y (sq k) (dS x) := by
          intro x' c' hc'
          induction x' using induction_linear with
          | zero => simp
          | add x1 x2 h1 h2 =>
            simp only [add_mul, map_add, smul_add]
            calc Y.d (op c' • step cls sz vx dg arrowOf proj S Y (sq k) x1) +
                  Y.d (op c' • step cls sz vx dg arrowOf proj S Y (sq k) x2) +
                  (step cls sz vx dg arrowOf proj S Y (sq k) (dS (x1 * c')) +
                    step cls sz vx dg arrowOf proj S Y (sq k) (dS (x2 * c')))
                = (Y.d (op c' • step cls sz vx dg arrowOf proj S Y (sq k) x1) +
                    step cls sz vx dg arrowOf proj S Y (sq k) (dS (x1 * c'))) +
                  (Y.d (op c' • step cls sz vx dg arrowOf proj S Y (sq k) x2) +
                    step cls sz vx dg arrowOf proj S Y (sq k) (dS (x2 * c'))) := by abel
              _ = _ := by rw [h1, h2]; abel
          | single px rx =>
            rw [single_eq_smul_ofPath]
            simp only [smul_mul_assoc, map_smul, smul_comm (op c') rx, ← smul_add]
            congr 1
            induction hc' using Submodule.span_induction with
            | zero => simp
            | add c1 c2 _ _ h1 h2 =>
              simp only [mul_add, op_add, add_smul, map_add]
              calc Y.d (op c1 • step cls sz vx dg arrowOf proj S Y (sq k) (ofPath (k := R) px)) +
                    Y.d (op c2 • step cls sz vx dg arrowOf proj S Y (sq k) (ofPath (k := R) px)) +
                    (step cls sz vx dg arrowOf proj S Y (sq k) (dS (ofPath (k := R) px * c1)) +
                      step cls sz vx dg arrowOf proj S Y (sq k) (dS (ofPath (k := R) px * c2)))
                  = (Y.d (op c1 • step cls sz vx dg arrowOf proj S Y (sq k) (ofPath (k := R) px)) +
                      step cls sz vx dg arrowOf proj S Y (sq k) (dS (ofPath (k := R) px * c1))) +
                    (Y.d (op c2 • step cls sz vx dg arrowOf proj S Y (sq k) (ofPath (k := R) px)) +
                      step cls sz vx dg arrowOf proj S Y (sq k) (dS (ofPath (k := R) px * c2))) := by abel
                _ = _ := by rw [h1, h2]
            | smul rc c1 _ h1 =>
              simp only [mul_smul_comm, op_smul, smul_assoc, LinearMap.map_smul, ← smul_add, h1]
            | mem pc hpc =>
              obtain ⟨⟨a, b, q⟩, hq, rfl⟩ := hpc
              have hq0 : ofPath (k := R) ⟨a, b, q⟩ ∈ countSpan R cls 0 :=
                ofPath_mem_countSpan cls q hq
              have hpx_m := ofPath_mem_gradeBy (k := R) S.degree px
              have hq_m := ofPath_mem_gradeBy (k := R) S.degree ⟨a, b, q⟩
              dsimp only
              rw [Y.leibniz _ _ _ _ (step_mem cls sz vx dg arrowOf proj S Y hdeg hdeg_g _ hm hpx_m) hq_m,
                S.algebra.leibniz _ _ _ _ hpx_m hq_m, map_add, map_zsmul,
                step_mul_old cls sz vx dg arrowOf proj proj_arrow proj_src proj_tgt arrow_proj S Y (sq k) _ hq0,
                step_mul_old cls sz vx dg arrowOf proj proj_arrow proj_src proj_tgt arrow_proj S Y (sq k) _ (hd_old hq0),
                show ((px.2.2.addWeight S.degree - 1).negOnePow : ℤ) =
                  -((px.2.2.addWeight S.degree).negOnePow : ℤ) from by
                    rw [Int.negOnePow_sub, Int.negOnePow_one, Units.val_mul, Units.val_neg, Units.val_one]; ring,
                neg_smul]
              rw [smul_add]; abel
        exact hlin x c hc
      · refine Submodule.sub_mem _ (hm m x hx) (Submodule.add_mem _ ?_ ?_)
        · exact Y.mem_grading_congr (by ring)
            (Y.d_mem _ _ (step_mem cls sz vx dg arrowOf proj S Y hdeg hdeg_g _ hm hx))
        · exact Y.mem_grading_congr (by ring)
            (step_mem cls sz vx dg arrowOf proj S Y hdeg hdeg_g _ hm (S.algebra.d_mem m x hx))
      · change sq k (dS x) - (Y.d (step cls sz vx dg arrowOf proj S Y (sq k) (dS x)) +
            step cls sz vx dg arrowOf proj S Y (sq k) (dS (dS x))) =
          Y.d (sq k x - (Y.d (step cls sz vx dg arrowOf proj S Y (sq k) x) +
            step cls sz vx dg arrowOf proj S Y (sq k) (dS x)))
        have hdd : dS (dS x) = 0 := LinearMap.congr_fun S.algebra.d_comp_d x
        have hddY : ∀ y : Y.M, Y.d (Y.d y) = 0 := LinearMap.congr_fun Y.d_comp_d
        rw [hd x, hdd, map_zero, add_zero, map_sub, map_add, hddY, zero_add]
  have hseq0 : ∀ k, ∀ x ∈ countSpan R cls k, sq k x = 0 := by
    intro k; induction k with
    | zero => exact h0
    | succ k ih =>
      intro x hx
      obtain ⟨hr, hm, hd⟩ := hcyc k
      change sq k x - (Y.d (step cls sz vx dg arrowOf proj S Y (sq k) x) +
        step cls sz vx dg arrowOf proj S Y (sq k) (dS x)) = 0
      exact sub_eq_zero.mpr (step_comm_eq cls sz vx dg arrowOf proj S Y proj_arrow proj_src
        proj_tgt arrow_proj Δ hdeg hdeg_g hΔdeg hΔ0 hd_old hbd (sq k) hr hm hd ih hx).symm
  have hsum : ∀ {K : ℕ} {x : P}, x ∈ countSpan R cls K →
      totalHom cls sz vx dg arrowOf proj S Y δ x =
        ∑ k ∈ Finset.range (K + 1), step cls sz vx dg arrowOf proj S Y (sq k) x := by
    intro K x hx
    induction hx using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ h1 h2 => simp only [map_add, h1, h2, Finset.sum_add_distrib]
    | smul _ _ _ h1 => simp only [map_smul, h1, Finset.smul_sum]
    | mem w hw =>
      obtain ⟨⟨a, b, p⟩, hp, rfl⟩ := hw
      rw [totalHom, liftLinear_ofPath, totalOnPath]; dsimp only
      have h1 : newCount cls p ≤ K := hp
      refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun k _ hk ↦ ?_
      rw [Finset.mem_range, not_lt] at hk
      exact step_eq_zero cls sz vx dg arrowOf proj proj_src proj_tgt S Y (sq k) (hseq0 k)
        (ofPath_mem_countSpan cls p (by omega))
  refine ⟨totalHom cls sz vx dg arrowOf proj S Y δ, fun x c hc ↦ ?_, fun m x hx ↦ ?_, fun x ↦ ?_⟩
  · induction x using induction_linear with
    | zero => simp
    | add _ _ h1 h2 => simp only [add_mul, map_add, smul_add, h1, h2]
    | single p r =>
      obtain ⟨a, b, q⟩ := p
      rw [single_eq_smul_ofPath, smul_mul_assoc, map_smul, map_smul, smul_comm (op c) r]
      congr 1
      have hq := ofPath_mem_countSpan (R := R) cls q le_rfl
      rw [hsum hq, hsum (by simpa using mul_mem_countSpan cls hq hc), Finset.smul_sum]
      exact Finset.sum_congr rfl fun k _ ↦
        step_mul_old cls sz vx dg arrowOf proj proj_arrow proj_src proj_tgt arrow_proj S Y (sq k) _ hc
  · rw [gradeBy_eq_span_range] at hx
    induction hx using Submodule.span_induction with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
    | smul _ _ _ h1 => rw [map_smul]; exact Submodule.smul_mem _ _ h1
    | mem w hw =>
      obtain ⟨⟨⟨a, b, p⟩, hp⟩, rfl⟩ := hw
      dsimp only at hp ⊢
      rw [totalHom, liftLinear_ofPath, totalOnPath]
      have hmem : ofPath (k := R) ⟨a, b, p⟩ ∈ G m := by
        rw [← hp]; exact ofPath_mem_gradeBy (k := R) S.degree ⟨a, b, p⟩
      exact Submodule.sum_mem _ fun k _ ↦
        step_mem cls sz vx dg arrowOf proj S Y hdeg hdeg_g (sq k) (hcyc k).2.1 hmem
  · induction x using induction_linear with
    | zero => simp
    | add _ _ h1 h2 => simp only [map_add]; rw [h1, h2]; abel
    | single p r =>
      obtain ⟨a, b, q⟩ := p
      rw [single_eq_smul_ofPath]; simp only [map_smul, ← smul_add]; congr 1
      have hq := ofPath_mem_countSpan (R := R) cls q le_rfl
      rw [hsum hq, hsum (hd_cnt hq), map_sum, ← Finset.sum_add_distrib]
      have hst : ∀ k, Y.d (step cls sz vx dg arrowOf proj S Y (sq k) (ofPath (k := R) ⟨a, b, q⟩)) +
          step cls sz vx dg arrowOf proj S Y (sq k) (dS (ofPath (k := R) ⟨a, b, q⟩)) =
          sq k (ofPath (k := R) ⟨a, b, q⟩) - sq (k + 1) (ofPath (k := R) ⟨a, b, q⟩) :=
        fun k ↦ (sub_sub_cancel _ _).symm
      simp_rw [hst]
      rw [Finset.sum_range_sub', hseq0 _ _ (countSpan_mono cls (Nat.le_succ _) hq), sub_zero]
      rfl

end DrinHom

section SingleQuiver

variable {R : Type} [CommRing R] {n : ℕ} [Quiver.{0} (Fin n)]

theorem drin_d_mem_countSpan_of_arrows {H₀ H₁ : Fin n → Fin n → Type}
    (cls : ∀ {i j : Fin n}, (i ⟶ j) ≃ (H₀ i j ⊕ H₁ i j))
    (S : QuiverDGData R (n := n))
    (h_old : ∀ {i j : Fin n} (α : H₀ i j), S.boundary (cls.symm (.inl α)) ∈ countSpan R cls 0)
    (h_new : ∀ {i j : Fin n} (β : H₁ i j), S.boundary (cls.symm (.inr β)) ∈ countSpan R cls 1)
    {m : ℕ} {x : pathAlgebra R (Fin n)} (hx : x ∈ countSpan R cls m) :
    liftDerivation R S.degree S.boundary x ∈ countSpan R cls m := by
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
  | smul _ _ _ h1 => rw [map_smul]; exact Submodule.smul_mem _ _ h1
  | mem w hw =>
    obtain ⟨⟨a, b, p⟩, hp, rfl⟩ := hw
    have hp_le : newCount cls p ≤ m := hp
    clear hp
    induction p generalizing m with
    | nil =>
      change liftDerivation R S.degree S.boundary (ofPath (k := R) ⟨a, a, Quiver.Path.nil⟩) ∈ _
      rw [← vertexIdempotent_eq_ofPath, liftDerivation_vertexIdempotent]
      exact Submodule.zero_mem _
    | @cons b c p α ih =>
      have hcons : ofPath (k := R) ⟨a, c, p.cons α⟩ =
          ofArrow (k := R) α * ofPath (k := R) ⟨a, b, p⟩ := by
        rw [ofArrow_eq_ofPath]; exact (ofPath_mul_ofPath_of_comp (k := R) α.toPath p).symm
      change liftDerivation R S.degree S.boundary (ofPath (k := R) ⟨a, c, p.cons α⟩) ∈ _
      rw [hcons, show liftDerivation R S.degree S.boundary
            (ofArrow (k := R) α * ofPath (k := R) ⟨a, b, p⟩) =
          liftDerivation R S.degree S.boundary (ofArrow (k := R) α) * ofPath (k := R) ⟨a, b, p⟩ +
            ((S.degree α).negOnePow : ℤ) • (ofArrow (k := R) α *
              liftDerivation R S.degree S.boundary (ofPath (k := R) ⟨a, b, p⟩)) from
          S.algebra.leibniz _ _ _ _ (ofArrow_mem_gradeBy S.degree α) (ofPath_mem_gradeBy S.degree _),
        liftDerivation_ofArrow R S.degree S.boundary S.boundary_right]
      obtain ⟨α', rfl⟩ : ∃ α', α = cls.symm α' := ⟨cls α, (Equiv.symm_apply_apply _ _).symm⟩
      rcases α' with α' | β
      · have hp' : newCount cls p ≤ m := by rwa [newCount_cons_old] at hp_le
        refine Submodule.add_mem _ ?_ (Submodule.smul_of_tower_mem _ _ ?_)
        · rw [← zero_add m]
          exact mul_mem_countSpan cls (h_old α') (ofPath_mem_countSpan cls p hp')
        · rw [← zero_add m, ofArrow_eq_ofPath]
          exact mul_mem_countSpan cls (ofPath_mem_countSpan cls _ (by
            change newCount cls (Quiver.Path.nil.cons (cls.symm (.inl α'))) ≤ 0
            rw [newCount_cons_old, newCount_nil])) (ih hp')
      · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by
          have := newCount_cons_new cls p β
          change newCount cls (p.cons (newArrow cls β)) ≤ m at hp_le; omega⟩
        have hp' : newCount cls p ≤ m' := by
          have := newCount_cons_new cls p β
          change newCount cls (p.cons (newArrow cls β)) ≤ m' + 1 at hp_le; omega
        refine Submodule.add_mem _ ?_ (Submodule.smul_of_tower_mem _ _ ?_)
        · rw [add_comm]
          exact mul_mem_countSpan cls (h_new β) (ofPath_mem_countSpan cls p hp')
        · rw [add_comm, ofArrow_eq_ofPath]
          exact mul_mem_countSpan cls (ofPath_mem_countSpan cls _ (by
            change newCount cls (Quiver.Path.nil.cons (newArrow cls β)) ≤ 1
            rw [newCount_cons_new, newCount_nil])) (ih hp')

/-- Any `QuiverEvaluation` of `S` respecting degrees and arrow boundaries gives a DGA hom. -/
def evalToDGHom (S : QuiverDGData R (n := n)) {C : DifferentialGradedAlgebra.{0, 0} R}
    (ev : QuiverEvaluation R n C.A)
    (hid : ∀ v, ev.idem v ∈ C.grading 0)
    (hid_d : ∀ v, C.d (ev.idem v) = 0)
    (har : ∀ {i j : Fin n} (α : i ⟶ j), ev.arrow α ∈ C.grading (S.degree α))
    (har_d : ∀ {i j : Fin n} (α : i ⟶ j), C.d (ev.arrow α) = ev.algHom (S.boundary α)) :
    S.algebra.Hom C where
  toAlgebraHom := ev.algHom
  map_grading m x hx := by
    change x ∈ gradeBy R S.degree m at hx
    rw [gradeBy_eq_span_range] at hx
    induction hx using Submodule.span_induction with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
    | smul _ _ _ h1 => rw [map_smul]; exact Submodule.smul_mem _ _ h1
    | mem w hw =>
      obtain ⟨⟨⟨a, b, p⟩, hp⟩, rfl⟩ := hw
      have hpw : p.addWeight S.degree = m := hp
      dsimp only; clear hp
      induction p generalizing m with
      | nil =>
        rw [Quiver.Path.addWeight_nil] at hpw; subst hpw
        change ev.algHom (ofPath (k := R) ⟨a, a, Quiver.Path.nil⟩) ∈ _
        rw [← vertexIdempotent_eq_ofPath, QuiverEvaluation.algHom_idem]; exact hid a
      | @cons b c p α ih =>
        rw [Quiver.Path.addWeight_cons] at hpw
        have hcons : ofPath (k := R) ⟨a, c, p.cons α⟩ =
            ofArrow (k := R) α * ofPath (k := R) ⟨a, b, p⟩ := by
          rw [ofArrow_eq_ofPath]; exact (ofPath_mul_ofPath_of_comp (k := R) α.toPath p).symm
        change ev.algHom (ofPath (k := R) ⟨a, c, p.cons α⟩) ∈ _
        rw [hcons, map_mul, QuiverEvaluation.algHom_arrow]
        have hm := SetLike.mul_mem_graded (har α)
          (ih (m := p.addWeight S.degree) rfl)
        rwa [show S.degree α + p.addWeight S.degree = m by omega] at hm
  map_d x := by
    induction x using induction_linear with
    | zero => simp
    | add _ _ h1 h2 => simp only [map_add, h1, h2]
    | single p r =>
      obtain ⟨a, b, q⟩ := p
      rw [single_eq_smul_ofPath]; simp only [map_smul]; congr 1
      induction q with
      | nil =>
        rw [← vertexIdempotent_eq_ofPath, QuiverEvaluation.algHom_idem,
          show S.algebra.d (vertexIdempotent R a) = 0 from liftDerivation_vertexIdempotent R _ _ a,
          map_zero, hid_d a]
      | @cons b c q α ih =>
        have hcons : ofPath (k := R) ⟨a, c, q.cons α⟩ =
            ofArrow (k := R) α * ofPath (k := R) ⟨a, b, q⟩ := by
          rw [ofArrow_eq_ofPath]; exact (ofPath_mul_ofPath_of_comp (k := R) α.toPath q).symm
        change ev.algHom (S.algebra.d (ofPath (k := R) ⟨a, c, q.cons α⟩)) = _
        rw [hcons, map_mul ev.algHom,
          DGA.leibniz_left C (by rw [QuiverEvaluation.algHom_arrow]; exact har α),
          QuiverEvaluation.algHom_arrow, har_d α,
          show C.d (ev.algHom (ofPath (k := R) ⟨a, b, q⟩)) =
            ev.algHom (S.algebra.d (ofPath (k := R) ⟨a, b, q⟩)) from ih.symm,
          S.algebra.leibniz _ _ (ofArrow (k := R) α) (ofPath (k := R) ⟨a, b, q⟩)
            (ofArrow_mem_gradeBy S.degree α) (ofPath_mem_gradeBy S.degree ⟨a, b, q⟩),
          show S.algebra.d (ofArrow (k := R) α) = S.boundary α from
            liftDerivation_ofArrow R S.degree S.boundary S.boundary_right α,
          map_add, map_mul ev.algHom, map_zsmul, map_mul ev.algHom, QuiverEvaluation.algHom_arrow]

end SingleQuiver

/-! ## Section 2: `isHomologicalEpi_drinHom` and universal property `DrinSolution.dgHom` -/

section EpiAndUniv

attribute [local instance] dgModuleP

variable {R : Type} [CommRing R] {n : ℕ} [Q : Quiver.{0} (Fin n)] {D : QuiverDGData R (n := n)}
  {ι : Type} (T : ι → DrinfeldTest D)

local notation "Q⁺" => drinQuiver T
local notation "P⁺" => @pathAlgebra R (Fin n) _ (drinQuiver T)

private theorem drin_d_mem_countSpan {m : ℕ} {x : P⁺}
    (hx : x ∈ @countSpan R _ n Q⁺ Q.Hom (DrinArrow T) (drinCls T) m) :
    (drinAlg T).d x ∈ @countSpan R _ n Q⁺ Q.Hom (DrinArrow T) (drinCls T) m :=
  @drin_d_mem_countSpan_of_arrows R _ n Q⁺ Q.Hom (DrinArrow T) (drinCls T) (drinData T)
    (fun {_ _} α ↦ drinInclAlg_mem_countSpan T (D.boundary α))
    (fun {u v} β ↦ by
      rcases β with ⟨k, i, j, rfl, rfl⟩
      have h1g : ∀ x y : Fin (T k).size, drinGen T k x y ∈
          @countSpan R _ n Q⁺ Q.Hom (DrinArrow T) (drinCls T) 1 := fun x y ↦ by
        unfold drinGen
        rw [@ofArrow_eq_ofPath R (Fin n) _ Q⁺]
        refine @ofPath_mem_countSpan R _ n Q⁺ Q.Hom (DrinArrow T) (drinCls T) 1 _ _ _ ?_
        have hn := @newCount_cons_new (Fin n) Q.Hom (DrinArrow T) Q⁺ (drinCls T) _ _ _
          (@Quiver.Path.nil (Fin n) Q⁺ ((T k).v y))
          (⟨k, x, y, rfl, rfl⟩ : DrinArrow T ((T k).v y) ((T k).v x))
        have h0 := @newCount_nil (Fin n) Q.Hom (DrinArrow T) Q⁺ (drinCls T) ((T k).v y)
        change @newCount (Fin n) Q.Hom (DrinArrow T) Q⁺ (drinCls T) _ _
          (@Quiver.Path.cons (Fin n) Q⁺ _ _ _ (@Quiver.Path.nil (Fin n) Q⁺ _)
            (@newArrow (Fin n) Q.Hom (DrinArrow T) Q⁺ (drinCls T) _ _
              (⟨k, x, y, rfl, rfl⟩ : DrinArrow T ((T k).v y) ((T k).v x)))) ≤ 1
        omega
      refine Submodule.sub_mem _ (Submodule.sub_mem _ ?_ ?_) ?_
      · split_ifs
        · refine Submodule.smul_of_tower_mem _ _ ?_
          rw [@vertexIdempotent_eq_ofPath R (Fin n) _ Q⁺]
          exact @ofPath_mem_countSpan R _ n Q⁺ Q.Hom (DrinArrow T) (drinCls T) 1 _ _ _ (by simp)
        · exact Submodule.zero_mem _
      · refine Submodule.smul_of_tower_mem _ _ (Submodule.sum_mem _ fun r _ ↦ ?_)
        rw [← zero_add 1]
        exact @mul_mem_countSpan R _ n Q⁺ Q.Hom (DrinArrow T) (drinCls T) 0 1 _ _
          (drinInclAlg_mem_countSpan T _) (h1g r j)
      · refine Submodule.smul_of_tower_mem _ _ (Submodule.sum_mem _ fun r _ ↦ ?_)
        rw [← add_zero 1]
        exact @mul_mem_countSpan R _ n Q⁺ Q.Hom (DrinArrow T) (drinCls T) 1 0 _ _
          (h1g i r) (drinInclAlg_mem_countSpan T _))
    m x hx

/-- **Adjoining Drinfeld contracting homotopies to a weighted presentation is a homological
epimorphism.** -/
theorem isHomologicalEpi_drinHom (wt : ∀ {i j : Fin n}, Q.Hom i j → ℕ)
    (hw : IsWeighted R wt D) : IsHomologicalEpi (drinHom T) := by
  choose M hM using exists_drin_weight_bound T wt
  refine isHomologicalEpi_of_restriction (drinHom T) ?_ fun N g g' h1 ↦ ?_
  · exact @leftOrthogonal_restrictScalars_of_isWeighted R _ n Q⁺ Q.Hom (DrinArrow T) (drinCls T)
      (drinWt T wt M) (drinData T) D (drinHom T) (fun q ↦ drinInclAlg_ofPath T q) (fun _ ↦ rfl)
      (isWeighted_drinData T wt M hw hM)
  · let G : (drinAlg T).A →ₗ[R] N.M := g.toFun
    let G' : (drinAlg T).A →ₗ[R] N.M := g'.toFun
    let δ : P⁺ →ₗ[R] N.M := G - G'
    have hmul : ∀ x c, c ∈ @countSpan R _ n Q⁺ Q.Hom (DrinArrow T) (drinCls T) 0 →
        δ (x * c) = op c • δ x := by
      intro x c hc
      obtain ⟨y, rfl⟩ := exists_drinInclAlg_of_mem_countSpan T hc
      have e1 : G (x * drinInclAlg T y) = op (drinInclAlg T y) • G x := g.map_smul x y
      have e2 : G' (x * drinInclAlg T y) = op (drinInclAlg T y) • G' x := g'.map_smul x y
      change G _ - G' _ = op (drinInclAlg T y) • (G x - G' x)
      rw [e1, e2, smul_sub]
    have h0 : ∀ c ∈ @countSpan R _ n Q⁺ Q.Hom (DrinArrow T) (drinCls T) 0, δ c = 0 := by
      intro c hc
      rw [← one_mul c, hmul 1 c hc, show δ 1 = 0 from sub_eq_zero.mpr h1, smul_zero]
    obtain ⟨H, hHB, hHgr, hHd⟩ := @DrinHom.exists_nullHomotopy R _ n Q⁺ Q.Hom (DrinArrow T)
      (drinCls T) ι (fun k ↦ (T k).size) (fun k ↦ (T k).v) (fun k ↦ (T k).deg)
      (fun k a b ↦ ⟨k, a, b, rfl, rfl⟩) (fun {_ _} g ↦ ⟨g.k, g.a, g.b⟩)
      (drinData T) N (fun _ _ _ ↦ rfl) (fun g ↦ g.hs) (fun g ↦ g.ht)
      (fun {_ _} g ↦ by rcases g with ⟨k, a, b, rfl, rfl⟩; rfl)
      (drinDelta T) (fun _ _ _ ↦ rfl) (fun {i j} g ↦ by rcases g with ⟨k, a, b, rfl, rfl⟩; rfl)
      (drinDelta_mem T) (fun k a b ↦ drinInclAlg_mem_countSpan T _)
      (fun hx ↦ drin_d_mem_countSpan T hx) (fun hx ↦ drin_d_mem_countSpan T hx)
      (fun k a b ↦ drin_d_gen T k a b) δ hmul
      (fun m x hx ↦ Submodule.sub_mem _ (g.map_grading m x hx) (g'.map_grading m x hx))
      (fun x ↦ by
        have e1 : g.toFun ((drinAlg T).d x) = N.d (g.toFun x) := LinearMap.congr_fun g.map_d x
        have e2 : g'.toFun ((drinAlg T).d x) = N.d (g'.toFun x) := LinearMap.congr_fun g'.map_d x
        change g.toFun _ - g'.toFun _ = N.d (g.toFun x - g'.toFun x); rw [map_sub, e1, e2])
      h0
    exact ⟨{ toLinearMap := { toFun := H, map_add' := H.map_add,
                              map_smul' := fun c x ↦ hHB x _ (drinInclAlg_mem_countSpan T c.unop) }
             map_grading := hHgr
             homotopy_eq := hHd }⟩

end EpiAndUniv

section Solution

variable {R : Type} [CommRing R] {n : ℕ} [Q : Quiver.{0} (Fin n)] {D : QuiverDGData R (n := n)}
  {ι : Type} {T : ι → DrinfeldTest D}

local notation "Q⁺" => drinQuiver T

/-- Extend a `DrinSolution` to an `R`-algebra map `drinAlg T → C`. -/
def DrinSolution.eval {C : DifferentialGradedAlgebra.{0, 0} R} {f : D.algebra.Hom C}
    (s : DrinSolution T f) : @QuiverEvaluation R _ n Q⁺ C.A _ _ :=
  @QuiverEvaluation.mk R _ n Q⁺ C.A _ _
    (fun v ↦ f.toAlgebraHom (@vertexIdempotent R (Fin n) _ Q v))
    ⟨⟨fun v ↦ by change _ * _ = _; rw [← map_mul, @vertexIdempotent_mul_self R (Fin n) _ Q],
      fun u v huv ↦ by
        change _ * _ = 0
        rw [← map_mul, @vertexIdempotent_mul_vertexIdempotent_of_ne R (Fin n) _ Q _ _ huv, map_zero]⟩,
      by rw [← map_sum, ← @one_def R (Fin n) _ Q _, map_one]⟩
    (fun {_ _} e ↦ match e with
      | Sum.inl α => f.toAlgebraHom (@ofArrow R (Fin n) _ Q _ _ α)
      | Sum.inr β => s.H β.k β.a β.b)
    (fun {u v} e ↦ by
      cases e with
      | inl α => rw [← map_mul, @vertexIdempotent_mul_ofArrow_self R (Fin n) _ Q]
      | inr β => rcases β with ⟨k, a, b, rfl, rfl⟩; exact s.H_left k a b)
    (fun {u v} e ↦ by
      cases e with
      | inl α => rw [← map_mul, @ofArrow_mul_vertexIdempotent_self R (Fin n) _ Q]
      | inr β => rcases β with ⟨k, a, b, rfl, rfl⟩; exact s.H_right k a b)

/-- The extended `R`-algebra homomorphism `drinAlg T → C`. -/
def DrinSolution.algHom {C : DifferentialGradedAlgebra.{0, 0} R} {f : D.algebra.Hom C}
    (s : DrinSolution T f) : (drinAlg T).A →ₐ[R] C.A :=
  @QuiverEvaluation.algHom R _ n Q⁺ _ _ _ s.eval

theorem DrinSolution.incl {C : DifferentialGradedAlgebra.{0, 0} R} {f : D.algebra.Hom C}
    (s : DrinSolution T f) (x : pathAlgebra R (Fin n)) :
    s.algHom (drinInclAlg T x) = f.toAlgebraHom x := by
  have h : s.algHom.comp (drinInclAlg T) = f.toAlgebraHom := by
    refine @algHom_ext_vertexIdempotent_ofArrow R (Fin n) _ Q _ C.A _ _ _ _ (fun v ↦ ?_) (fun {i j} α ↦ ?_)
    · change s.algHom (drinInclAlg T (vertexIdempotent R v)) = _
      rw [drinInclAlg_vertexIdempotent]
      exact @QuiverEvaluation.algHom_idem R _ n Q⁺ _ _ _ s.eval v
    · change s.algHom (drinInclAlg T (ofArrow α)) = _
      rw [drinInclAlg_ofArrow]
      exact @QuiverEvaluation.algHom_arrow R _ n Q⁺ _ _ _ s.eval i j (Sum.inl α)
  exact DFunLike.congr_fun h x

theorem DrinSolution.gen {C : DifferentialGradedAlgebra.{0, 0} R} {f : D.algebra.Hom C}
    (s : DrinSolution T f) (k : ι) (a b : Fin (T k).size) :
    s.algHom (drinGen T k a b) = s.H k a b :=
  @QuiverEvaluation.algHom_arrow R _ n Q⁺ _ _ _ s.eval _ _ (drinArrow T k a b)

/-- **Universal property of `drinAlg T`**: a `DrinSolution` yields a DG algebra homomorphism
`drinAlg T → C`. -/
def DrinSolution.dgHom {C : DifferentialGradedAlgebra.{0, 0} R} {f : D.algebra.Hom C}
    (s : DrinSolution T f) : (drinAlg T).Hom C :=
  @evalToDGHom R _ n Q⁺ (drinData T) C s.eval
    (fun v ↦ f.map_grading 0 _ (vertexIdempotent_mem_gradeBy_zero D.degree v))
    (fun v ↦ by
      change C.d (f.toAlgebraHom (vertexIdempotent R v)) = 0
      rw [← f.map_d]
      exact congrArg f.toAlgebraHom (liftDerivation_vertexIdempotent R D.degree D.boundary v)
        |>.trans (map_zero _))
    (fun {_ _} α ↦ by
      rcases α with α | ⟨k, i, j, rfl, rfl⟩
      · exact f.map_grading _ _ (ofArrow_mem_gradeBy D.degree α)
      · exact s.H_mem k i j)
    (fun {_ _} α ↦ by
      rcases α with α | ⟨k, i, j, rfl, rfl⟩
      · change C.d (f.toAlgebraHom (ofArrow α)) = s.algHom (drinInclAlg T (D.boundary α))
        rw [s.incl, ← f.map_d]
        exact congrArg f.toAlgebraHom
          (liftDerivation_ofArrow R D.degree D.boundary D.boundary_right α)
      · change C.d (s.H k i j) = s.algHom (drinGenBoundary T k i j)
        rw [s.H_d, drinGenBoundary, map_sub, map_sub, map_zsmul, map_zsmul, map_sum, map_sum]
        have hite : (if i = j then dSign D (T k) i • f.toAlgebraHom (vertexIdempotent R ((T k).v i)) else 0) =
            s.algHom (if i = j then dSign D (T k) i • @vertexIdempotent R (Fin n) _ Q⁺ ((T k).v i) else 0) := by
          split_ifs
          · rw [map_zsmul]; congr 1
            exact (@QuiverEvaluation.algHom_idem R _ n Q⁺ _ _ _ s.eval _).symm
          · rw [map_zero]
        have hs1 : ∑ c, f.toAlgebraHom ((T k).δ i c) * s.H k c j =
            ∑ c, s.algHom (drinDelta T k i c * drinGen T k c j) :=
          Finset.sum_congr rfl fun c _ ↦ by rw [map_mul, drinDelta, s.incl, s.gen]
        have hs2 : ∑ c, s.H k i c * f.toAlgebraHom ((T k).δ c j) =
            ∑ c, s.algHom (drinGen T k i c * drinDelta T k c j) :=
          Finset.sum_congr rfl fun c _ ↦ by rw [map_mul, drinDelta, s.incl, s.gen]
        rw [hite, hs1, hs2])

/-- Two `R`-algebra maps out of `drinAlg T` agreeing on `D` and on all `drinGen` are equal. -/
theorem drinAlg_ext {B : Type*} [Semiring B] [Algebra R B]
    {g1 g2 : (drinAlg T).A →ₐ[R] B}
    (hD : ∀ x, g1 (drinInclAlg T x) = g2 (drinInclAlg T x))
    (hG : ∀ k a b, g1 (drinGen T k a b) = g2 (drinGen T k a b)) : g1 = g2 := by
  refine @algHom_ext_vertexIdempotent_ofArrow R (Fin n) _ Q⁺ _ B _ _ g1 g2 (fun v ↦ ?_) (fun {i j} α ↦ ?_)
  · rw [← drinInclAlg_vertexIdempotent]; exact hD _
  · rcases α with α | ⟨k, a, b, rfl, rfl⟩
    · rw [← drinInclAlg_ofArrow]; exact hD _
    · exact hG k a b

end Solution

end IntegralARC.Kernel
