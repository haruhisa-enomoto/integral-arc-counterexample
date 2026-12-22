/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Kernel.TwistedEnd
public import IntegralARC.Kernel.DrinfeldQuotientLoc
public import IntegralARC.Kernel.CompactSplit
public import IntegralARC.Kernel.CompactLocalization

/-! # Extending `TwistEnd` maps across Drinfeld DG quotients

Let `D : QuiverDGData R (n := n)`, let `T : TwistCol.Data A ι` be a strictly weighted finite
twisted complex over a DG algebra `A` partitioned across the vertices of `D` by `v : ι → Fin n`,
and let `φ : D.algebra.Hom (TwistEnd.dga T)` send each vertex idempotent `e_k` to the diagonal
projection onto `{i // v i = k}`.

For any `DrinfeldTest D` `t`, the induced twisted complex `induceTest T v φ t` over `A` is again
strictly weighted, hence homotopically projective. Therefore, if `induceTest T v φ (P k)` is
acyclic for every `k`, then its identity map is null-homotopic, giving a `DrinSolution` extending
`φ` to `(drinAlg P).Hom (TwistEnd.dga T)` (`exists_drinSolution_of_acyclic`).
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory DifferentialGraded DifferentialGradedModule MulOpposite
  TauCeti TauCeti.PathAlgebra IntegralARC.Lift IntegralARC.WindowLift
open scoped BigOperators

section DrinExtend

variable {R : Type} [CommRing R] {n : ℕ} [Q : Quiver.{0} (Fin n)]
  {D : QuiverDGData R (n := n)} {A : DifferentialGradedAlgebra.{0, 0} R}
  {ι : Type} [Fintype ι] [DecidableEq ι] (T : TwistCol.Data A ι)
  (v : ι → Fin n) (φ : D.algebra.Hom (TwistEnd.dga T))

/-- Predicate that `φ` sends each vertex idempotent `e_k` to the diagonal cut on `{i // v i = k}`. -/
def DiagVertexMap : Prop :=
  ∀ (k : Fin n) (j i : ι),
    TwistEnd.val T (φ.toAlgebraHom (vertexIdempotent R k)) j i =
      if j = i ∧ v j = k then T.f j else 0

theorem diagVertexMap_entry_eq_zero (hv : DiagVertexMap T v φ)
    {a b : Fin n} {x : pathAlgebra R (Fin n)}
    (hl : vertexIdempotent R a * x = x) (hr : x * vertexIdempotent R b = x)
    {j i : ι} (h : v j ≠ a ∨ v i ≠ b) :
    TwistEnd.val T (φ.toAlgebraHom x) j i = 0 := by
  have hmul : φ.toAlgebraHom x =
      φ.toAlgebraHom (vertexIdempotent R a) * φ.toAlgebraHom x *
        φ.toAlgebraHom (vertexIdempotent R b) := by
    rw [← map_mul, ← map_mul, hl, hr]
  rw [hmul]
  change ∑ l, (∑ r, TwistEnd.val T (φ.toAlgebraHom (vertexIdempotent R a)) j r *
      TwistEnd.val T (φ.toAlgebraHom x) r l) *
    TwistEnd.val T (φ.toAlgebraHom (vertexIdempotent R b)) l i = 0
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  rw [hv b l i]
  by_cases hli : l = i ∧ v l = b
  · rcases hli with ⟨rfl, rfl⟩
    have hja : v j ≠ a := h.resolve_right (not_not.mpr rfl)
    have hinner : ∑ r, TwistEnd.val T (φ.toAlgebraHom (vertexIdempotent R a)) j r *
        TwistEnd.val T (φ.toAlgebraHom x) r l = 0 := by
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [hv a j r, ite_eq_right (by intro ⟨_, h1⟩; exact hja h1), zero_mul]
    rw [hinner, zero_mul]
  · rw [ite_eq_right hli, mul_zero]

/-- Induced twisted complex over `A` obtained by applying `φ` to a `DrinfeldTest` `t`. -/
def induceTest (t : DrinfeldTest D) : TwistCol.Data A (Fin t.size × ι) where
  deg p := t.deg p.1 + T.deg p.2
  f p := T.f p.2
  f_mem p := T.f_mem p.2
  f_idem p := T.f_idem p.2
  f_d p := T.f_d p.2
  δ p q := (if p.1 = q.1 then ((t.deg p.1).negOnePow : ℤ) • T.δ p.2 q.2 else 0) +
    TwistEnd.val T (φ.toAlgebraHom (t.δ p.1 q.1)) p.2 q.2
  δ_mem p q := by
    refine Submodule.add_mem _ ?_ ?_
    · rcases p with ⟨a, j⟩; rcases q with ⟨b, i⟩; dsimp only
      split_ifs with h
      · subst h
        have hm := zsmul_mem (T.δ_mem j i) ((t.deg a).negOnePow : ℤ)
        have hd : T.deg i - T.deg j + 1 = t.deg a + T.deg i - (t.deg a + T.deg j) + 1 := by ring
        exact hd ▸ hm
      · exact Submodule.zero_mem _
    · have hm := φ.map_grading _ _ (t.δ_mem p.1 q.1) p.2 q.2
      have hd : t.deg q.1 - t.deg p.1 + 1 + T.deg q.2 - T.deg p.2 =
          t.deg q.1 + T.deg q.2 - (t.deg p.1 + T.deg p.2) + 1 := by ring
      exact hd ▸ hm
  δ_left p q := by
    dsimp only
    rw [mul_add, ((φ.toAlgebraHom (t.δ p.1 q.1) : TwistEnd.Mat T).cut p.2 q.2).1]
    congr 1; split_ifs
    · rw [mul_smul_comm, T.δ_left]
    · rw [mul_zero]
  δ_right p q := by
    dsimp only
    rw [add_mul, ((φ.toAlgebraHom (t.δ p.1 q.1) : TwistEnd.Mat T).cut p.2 q.2).2]
    congr 1; split_ifs
    · rw [smul_mul_assoc, T.δ_right]
    · rw [zero_mul]
  mc := by
    rintro ⟨a, j⟩ ⟨c, l⟩
    dsimp only
    simp only [Fintype.sum_prod_type]
    have hdiag : ∀ b : Fin t.size, ∀ x y : ι,
        TwistEnd.val T (φ.toAlgebraHom (t.δ b b)) x y = 0 := fun b x y ↦ by
      rw [t.δ_tri b b le_rfl, map_zero]; rfl
    have hsgn : ∀ m : ℤ, (m.negOnePow : ℤ) * (m.negOnePow : ℤ) = 1 := dSign_sq
    by_cases hac : a = c
    · subst hac
      have hprod : ∀ b : Fin t.size, ∀ i : ι,
          TwistEnd.val T (φ.toAlgebraHom (t.δ a b)) j i *
            TwistEnd.val T (φ.toAlgebraHom (t.δ b a)) i l = 0 := by
        intro b i
        by_cases hba : b.1 ≤ a.1
        · rw [t.δ_tri a b hba, map_zero]; change (0 : A.A) * _ = 0; exact zero_mul _
        · rw [t.δ_tri b a (by omega), map_zero]; change _ * (0 : A.A) = 0; exact mul_zero _
      have hsum : ∑ b : Fin t.size, ∑ i : ι,
          ((if a = b then ((t.deg a).negOnePow : ℤ) • T.δ j i else 0) +
            TwistEnd.val T (φ.toAlgebraHom (t.δ a b)) j i) *
          ((if b = a then ((t.deg b).negOnePow : ℤ) • T.δ i l else 0) +
            TwistEnd.val T (φ.toAlgebraHom (t.δ b a)) i l) =
          ∑ i : ι, T.δ j i * T.δ i l := by
        simp only [add_mul, mul_add, hprod, add_zero, Finset.sum_add_distrib]
        rw [Finset.sum_eq_single a (fun b _ hb ↦ Finset.sum_eq_zero fun i _ ↦ by
              simp [hb.symm, hb]) (by simp)]
        have hz1 : ∑ b : Fin t.size, ∑ i : ι,
            TwistEnd.val T (φ.toAlgebraHom (t.δ a b)) j i *
              (if b = a then ((t.deg b).negOnePow : ℤ) • T.δ i l else 0) = 0 :=
          Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun i _ ↦ by
            by_cases hba : b = a
            · subst hba; rw [hdiag, zero_mul]
            · simp [hba]
        have hz2 : ∑ b : Fin t.size, ∑ i : ι,
            (if a = b then ((t.deg a).negOnePow : ℤ) • T.δ j i else 0) *
              TwistEnd.val T (φ.toAlgebraHom (t.δ b a)) i l = 0 :=
          Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun i _ ↦ by
            by_cases hab : a = b
            · subst hab; rw [hdiag, mul_zero]
            · simp [hab]
        rw [hz1, hz2, add_zero, add_zero]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [↓reduceIte, smul_mul_assoc, mul_smul_comm, smul_smul, hsgn, one_smul]
      rw [hsum, ite_eq_left rfl, hdiag, add_zero, map_zsmul, smul_smul, Int.negOnePow_add,
        Units.val_mul, show (t.deg a).negOnePow.val * (T.deg j).negOnePow.val * (t.deg a).negOnePow.val =
          ((t.deg a).negOnePow.val * (t.deg a).negOnePow.val) * (T.deg j).negOnePow.val by ring,
        hsgn, one_mul]
      exact T.mc j l
    · have hsum : ∑ b : Fin t.size, ∑ i : ι,
          ((if a = b then ((t.deg a).negOnePow : ℤ) • T.δ j i else 0) +
            TwistEnd.val T (φ.toAlgebraHom (t.δ a b)) j i) *
          ((if b = c then ((t.deg b).negOnePow : ℤ) • T.δ i l else 0) +
            TwistEnd.val T (φ.toAlgebraHom (t.δ b c)) i l) =
          ((t.deg a).negOnePow : ℤ) • (∑ i : ι, T.δ j i * TwistEnd.val T (φ.toAlgebraHom (t.δ a c)) i l) +
          ((t.deg c).negOnePow : ℤ) • (∑ i : ι, TwistEnd.val T (φ.toAlgebraHom (t.δ a c)) j i * T.δ i l) +
          TwistEnd.val T (φ.toAlgebraHom (∑ b : Fin t.size, t.δ a b * t.δ b c)) j l := by
        simp only [add_mul, mul_add, Finset.sum_add_distrib]
        have hz0 : ∑ b : Fin t.size, ∑ i : ι,
            (if a = b then ((t.deg a).negOnePow : ℤ) • T.δ j i else 0) *
              (if b = c then ((t.deg b).negOnePow : ℤ) • T.δ i l else 0) = 0 :=
          Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun i _ ↦ by
            by_cases hab : a = b
            · subst hab; simp [hac]
            · simp [hab]
        have h1 : ∑ b : Fin t.size, ∑ i : ι,
            (if a = b then ((t.deg a).negOnePow : ℤ) • T.δ j i else 0) *
              TwistEnd.val T (φ.toAlgebraHom (t.δ b c)) i l =
            ((t.deg a).negOnePow : ℤ) • ∑ i : ι, T.δ j i * TwistEnd.val T (φ.toAlgebraHom (t.δ a c)) i l := by
          rw [Finset.sum_eq_single a (fun b _ hb ↦ Finset.sum_eq_zero fun i _ ↦ by simp [hb.symm]) (by simp)]
          simp only [↓reduceIte, smul_mul_assoc, Finset.smul_sum]
        have h2 : ∑ b : Fin t.size, ∑ i : ι,
            TwistEnd.val T (φ.toAlgebraHom (t.δ a b)) j i *
              (if b = c then ((t.deg b).negOnePow : ℤ) • T.δ i l else 0) =
            ((t.deg c).negOnePow : ℤ) • ∑ i : ι, TwistEnd.val T (φ.toAlgebraHom (t.δ a c)) j i * T.δ i l := by
          rw [Finset.sum_eq_single c (fun b _ hb ↦ Finset.sum_eq_zero fun i _ ↦ by simp [hb]) (by simp)]
          simp only [↓reduceIte, mul_smul_comm, Finset.smul_sum]
        have h3 : TwistEnd.val T (φ.toAlgebraHom (∑ b : Fin t.size, t.δ a b * t.δ b c)) j l =
            ∑ b : Fin t.size, ∑ i : ι, TwistEnd.val T (φ.toAlgebraHom (t.δ a b)) j i *
              TwistEnd.val T (φ.toAlgebraHom (t.δ b c)) i l := by
          rw [map_sum]
          refine (TwistEnd.val_sum T Finset.univ
            (fun b : Fin t.size ↦ (φ.toAlgebraHom (t.δ a b * t.δ b c) : TwistEnd.Mat T)) j l).trans ?_
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [map_mul]; rfl
        rw [hz0, h1, h2, h3]; abel
      have hd_eq := congrArg (fun M : TwistEnd.Mat T ↦ TwistEnd.val T M j l)
        (show TwistEnd.dLin T (φ.toAlgebraHom (t.δ a c)) = φ.toAlgebraHom (D.algebra.d (t.δ a c))
          from (φ.map_d (t.δ a c)).symm)
      rw [TwistEnd.val_dLin_homog T (φ.map_grading _ _ (t.δ_mem a c))] at hd_eq
      have hmc_eq := congrArg (fun x ↦ TwistEnd.val T (φ.toAlgebraHom x) j l) (t.mc a c)
      rw [map_add, map_zsmul, map_zero] at hmc_eq
      replace hmc_eq : TwistEnd.val T (φ.toAlgebraHom (∑ b : Fin t.size, t.δ a b * t.δ b c)) j l +
        ((t.deg a).negOnePow : ℤ) • TwistEnd.val T (φ.toAlgebraHom (D.algebra.d (t.δ a c))) j l = 0 := hmc_eq
      have hd_eq' : TwistEnd.val T (φ.toAlgebraHom (D.algebra.d (t.δ a c))) j l =
          ∑ i, T.δ j i * TwistEnd.val T (φ.toAlgebraHom (t.δ a c)) i l +
            TwistCol.sgn T j • A.d (TwistEnd.val T (φ.toAlgebraHom (t.δ a c)) j l) -
          ((t.deg c - t.deg a + 1).negOnePow : ℤ) •
            ∑ i, TwistEnd.val T (φ.toAlgebraHom (t.δ a c)) j i * T.δ i l := hd_eq.symm
      rw [hd_eq', smul_sub, smul_add, smul_smul, smul_smul] at hmc_eq
      have hs1 : (t.deg a).negOnePow.val * TwistCol.sgn T j = ((t.deg a + T.deg j).negOnePow : ℤ) := by
        rw [TwistCol.sgn, Int.negOnePow_add, Units.val_mul]
      have hs2 : -((t.deg a).negOnePow.val * ((t.deg c - t.deg a + 1).negOnePow : ℤ)) =
          ((t.deg c).negOnePow : ℤ) := by
        rw [Int.negOnePow_add, Int.negOnePow_sub, Int.negOnePow_one, Units.val_mul, Units.val_mul,
          Units.val_neg, Units.val_one]
        have := hsgn (t.deg a)
        calc -((t.deg a).negOnePow.val * ((t.deg c).negOnePow.val * (t.deg a).negOnePow.val * -1))
            = ((t.deg a).negOnePow.val * (t.deg a).negOnePow.val) * (t.deg c).negOnePow.val := by ring
          _ = (t.deg c).negOnePow.val := by rw [this, one_mul]
      rw [hs1, sub_eq_add_neg, ← neg_smul, hs2] at hmc_eq
      rw [hsum]
      simp only [hac, ↓reduceIte, zero_add]
      rw [← hmc_eq]; abel

theorem diagVertexMap_delta_eq_zero (hv : DiagVertexMap T v φ) {j i : ι} (hne : v j ≠ v i) :
    T.δ j i = 0 := by
  have hd := congrArg (fun M : TwistEnd.Mat T ↦ TwistEnd.val T M j i)
    (show TwistEnd.dLin T (φ.toAlgebraHom (vertexIdempotent R (v i))) =
        φ.toAlgebraHom (D.algebra.d (vertexIdempotent R (v i))) from (φ.map_d _).symm)
  rw [TwistEnd.val_dLin_homog T (φ.map_grading 0 _ (vertexIdempotent_mem_gradeBy_zero D.degree _)),
    Int.negOnePow_zero, Units.val_one, one_smul] at hd
  rw [hv (v i) j i, ite_eq_right (by intro ⟨h, _⟩; subst h; exact hne rfl), map_zero, smul_zero,
    add_zero] at hd
  have h1 : ∑ l, T.δ j l * TwistEnd.val T (φ.toAlgebraHom (vertexIdempotent R (v i))) l i = T.δ j i := by
    rw [Finset.sum_eq_single i (fun l _ hl ↦ by rw [hv, ite_eq_right (by intro ⟨h, _⟩; exact hl h), mul_zero]) (by simp),
      hv, ite_eq_left ⟨rfl, rfl⟩, T.δ_right]
  have h2 : ∑ l, TwistEnd.val T (φ.toAlgebraHom (vertexIdempotent R (v i))) j l * T.δ l i = 0 :=
    Finset.sum_eq_zero fun l _ ↦ by rw [hv, ite_eq_right (by intro ⟨_, h⟩; exact hne h), zero_mul]
  rw [h1, h2, sub_zero] at hd
  refine hd.trans ?_
  change TwistEnd.val T (φ.toAlgebraHom (liftDerivation R D.degree D.boundary (vertexIdempotent R (v i)))) j i = 0
  rw [liftDerivation_vertexIdempotent, map_zero]; rfl

theorem induceTest_delta_eq_zero (hv : DiagVertexMap T v φ) (t : DrinfeldTest D)
    {p q : Fin t.size × ι} (h : (v p.2 = t.v p.1 ∧ v q.2 ≠ t.v q.1) ∨ (v p.2 ≠ t.v p.1 ∧ v q.2 = t.v q.1)) :
    (induceTest T φ t).δ p q = 0 := by
  change (if p.1 = q.1 then ((t.deg p.1).negOnePow : ℤ) • T.δ p.2 q.2 else 0) +
    TwistEnd.val T (φ.toAlgebraHom (t.δ p.1 q.1)) p.2 q.2 = 0
  have h2 : TwistEnd.val T (φ.toAlgebraHom (t.δ p.1 q.1)) p.2 q.2 = 0 :=
    diagVertexMap_entry_eq_zero T v φ hv (t.δ_left p.1 q.1) (t.δ_right p.1 q.1)
      (h.elim (fun x ↦ Or.inr x.2) (fun x ↦ Or.inl x.1))
  have h1 : (if p.1 = q.1 then ((t.deg p.1).negOnePow : ℤ) • T.δ p.2 q.2 else 0) = 0 := by
    split_ifs with hpq
    · have hne : v p.2 ≠ v q.2 := by
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact fun he ↦ h2 (hpq ▸ he.symm.trans h1);
          exact fun he ↦ h1 (he.trans (hpq ▸ h2))]
      rw [diagVertexMap_delta_eq_zero T v φ hv hne, smul_zero]
    · rfl
  rw [h1, h2, add_zero]

/-- Sub-twisted-complex of `induceTest T φ t` supported on matching vertex pairs `v i = t.v a`. -/
def induceTestSub (hv : DiagVertexMap T v φ) (t : DrinfeldTest D) :
    TwistCol.Data A { p : Fin t.size × ι // v p.2 = t.v p.1 } where
  deg p := (induceTest T φ t).deg p.1
  f p := (induceTest T φ t).f p.1
  f_mem p := (induceTest T φ t).f_mem p.1
  f_idem p := (induceTest T φ t).f_idem p.1
  f_d p := (induceTest T φ t).f_d p.1
  δ p q := (induceTest T φ t).δ p.1 q.1
  δ_mem p q := (induceTest T φ t).δ_mem p.1 q.1
  δ_left p q := (induceTest T φ t).δ_left p.1 q.1
  δ_right p q := (induceTest T φ t).δ_right p.1 q.1
  mc p r := by
    have hmc := (induceTest T φ t).mc p.1 r.1
    rw [← hmc]; congr 1
    refine (Finset.sum_subtype (Finset.univ.filter fun q : Fin t.size × ι ↦ v q.2 = t.v q.1)
      (fun _ ↦ by simp) (fun q : Fin t.size × ι ↦ (induceTest T φ t).δ p.1 q * (induceTest T φ t).δ q r.1)).symm.trans ?_
    refine Finset.sum_subset (Finset.filter_subset _ _) fun q _ hq ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    rw [induceTest_delta_eq_zero T v φ hv t (Or.inl ⟨p.2, hq⟩), zero_mul]

/-- The induced twisted complex `induceTestSub` is strictly weighted whenever `T` is. -/
theorem induceTestSub_weighted (hv : DiagVertexMap T v φ) (t : DrinfeldTest D)
    (w : ι → ℕ) (hw : ∀ j i, T.δ j i ≠ 0 → w j < w i) :
    ∀ p q : { p : Fin t.size × ι // v p.2 = t.v p.1 },
      (induceTestSub T v φ hv t).δ p q ≠ 0 →
        p.1.1.1 * (Finset.univ.sup w + 1) + w p.1.2 <
          q.1.1.1 * (Finset.univ.sup w + 1) + w q.1.2 := by
  rintro ⟨⟨a, j⟩, _⟩ ⟨⟨b, i⟩, _⟩ hne
  change (if a = b then ((t.deg a).negOnePow : ℤ) • T.δ j i else 0) +
    TwistEnd.val T (φ.toAlgebraHom (t.δ a b)) j i ≠ 0 at hne
  by_cases hab : a = b
  · subst hab
    rw [t.δ_tri a a le_rfl] at hne
    have h0 : TwistEnd.val T (φ.toAlgebraHom 0) j i = 0 := by rw [map_zero]; rfl
    simp only [ite_true, h0, add_zero] at hne
    have hδ : T.δ j i ≠ 0 := fun h ↦ hne (by simp [h])
    exact Nat.add_lt_add_left (hw j i hδ) _
  · rw [ite_eq_right hab, zero_add] at hne
    have hlt : a.1 < b.1 := by
      by_contra hle
      exact hne (by rw [t.δ_tri a b (by omega), map_zero]; rfl)
    have hle_j : w j ≤ Finset.univ.sup w := Finset.le_sup (Finset.mem_univ j)
    nlinarith

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

/-- **Extend a `TwistEnd` map across a Drinfeld DG quotient whenever every induced test is acyclic.** -/
theorem exists_drinSolution_of_acyclic (hv : DiagVertexMap T v φ)
    (w : ι → ℕ) (hw : ∀ j i, T.δ j i ≠ 0 → w j < w i)
    {κ : Type} (P : κ → DrinfeldTest D)
    (hacyc : ∀ k : κ, acyclic' A ((toHomotopyCategory A).obj
      (TwistCol.module (induceTestSub T v φ hv (P k))))) :
    Nonempty (@DrinSolution R _ n Q D κ P (TwistEnd.dga T) φ) := by
  have hsingle : ∀ (t : DrinfeldTest D),
      acyclic' A ((toHomotopyCategory A).obj (TwistCol.module (induceTestSub T v φ hv t))) →
      ∃ H : Fin t.size → Fin t.size → (TwistEnd.dga T).A,
        (∀ a b, H a b ∈ (TwistEnd.dga T).grading (t.deg b - t.deg a - 1)) ∧
        (∀ a b, φ.toAlgebraHom (vertexIdempotent R (t.v a)) * H a b = H a b) ∧
        (∀ a b, H a b * φ.toAlgebraHom (vertexIdempotent R (t.v b)) = H a b) ∧
        (∀ a b, (TwistEnd.dga T).d (H a b) =
          (if a = b then dSign D t a • φ.toAlgebraHom (vertexIdempotent R (t.v a)) else 0)
            - dSign D t a • ∑ c, φ.toAlgebraHom (t.δ a c) * H c b
            - dSign D t a • ∑ c, H a c * φ.toAlgebraHom (t.δ c b)) := by
    intro t ht
    let S := induceTestSub T v φ hv t
    let M := TwistCol.module S
    have hkp := TwistCol.leftOrthogonal S _ (induceTestSub_weighted T v φ hv t w hw)
    have hhom0 : Homotopic (𝟙 M) 0 := (General.leftOrthogonal_acyclic_iff M).mp hkp M ht (𝟙 M)
    obtain ⟨h, hdeg, hrel⟩ := (General.isNullHomotopic_iff_homotopic_zero (𝟙 M)).mpr hhom0
    let H : Fin t.size → Fin t.size → TwistEnd.Mat T := fun a b ↦
      ⟨Matrix.of fun j i ↦
        if hj : v j = t.v a then
          if hi : v i = t.v b then
            TwistCol.ent S (h (TwistCol.gen S ⟨(b, i), hi⟩)) ⟨(a, j), hj⟩
          else 0
        else 0, fun j i ↦ by
        dsimp only [Matrix.of_apply]
        split_ifs with hj hi
        · refine ⟨TwistCol.f_ent S _ ⟨(a, j), hj⟩, ?_⟩
          have hsm := h.map_smul (op (T.f i)) (TwistCol.gen S ⟨(b, i), hi⟩)
          have hgf : op (T.f i) • TwistCol.gen S ⟨(b, i), hi⟩ = TwistCol.gen S ⟨(b, i), hi⟩ :=
            (TwistCol.basis S).gen_f ⟨(b, i), hi⟩
          rw [hgf] at hsm
          exact (congrArg (fun z ↦ TwistCol.ent S z ⟨(a, j), hj⟩) hsm).symm
        all_goals simp⟩
    refine ⟨fun a b ↦ H a b, fun a b j i ↦ ?_, fun a b ↦ ?_, fun a b ↦ ?_, fun a b ↦ ?_⟩
    · change (if hj : v j = t.v a then if hi : v i = t.v b then _ else 0 else 0) ∈ _
      split_ifs with hj hi
      · have hm := hdeg _ _ ((TwistCol.basis S).gen_mem ⟨(b, i), hi⟩) ⟨(a, j), hj⟩
        have hd : t.deg b + T.deg i - 1 - (t.deg a + T.deg j) =
            t.deg b - t.deg a - 1 + T.deg i - T.deg j := by ring
        exact hd ▸ hm
      all_goals exact Submodule.zero_mem _
    · refine TwistEnd.ext T fun j i ↦ ?_
      change ∑ l, TwistEnd.val T (φ.toAlgebraHom (vertexIdempotent R (t.v a))) j l *
          TwistEnd.val T (H a b) l i = TwistEnd.val T (H a b) j i
      rw [Finset.sum_eq_single j (fun l _ hl ↦ by
            rw [hv, ite_eq_right (by intro ⟨h, _⟩; exact hl h.symm), zero_mul]) (by simp), hv]
      by_cases hj : v j = t.v a
      · rw [ite_eq_left ⟨rfl, hj⟩, ((H a b).cut j i).1]
      · rw [ite_eq_right (by intro ⟨_, h⟩; exact hj h), zero_mul]
        change 0 = if h : v j = t.v a then _ else 0; rw [dite_eq_right hj]
    · refine TwistEnd.ext T fun j i ↦ ?_
      change ∑ l, TwistEnd.val T (H a b) j l *
          TwistEnd.val T (φ.toAlgebraHom (vertexIdempotent R (t.v b))) l i = TwistEnd.val T (H a b) j i
      rw [Finset.sum_eq_single i (fun l _ hl ↦ by
            rw [hv, ite_eq_right (by intro ⟨h, _⟩; exact hl h), mul_zero]) (by simp), hv]
      by_cases hi : v i = t.v b
      · rw [ite_eq_left ⟨rfl, hi⟩, ((H a b).cut j i).2]
      · rw [ite_eq_right (by intro ⟨_, h⟩; exact hi h), mul_zero]
        change 0 = if _ : v j = t.v a then if _ : v i = t.v b then _ else 0 else 0
        split_ifs <;> rfl
    · refine TwistEnd.ext T fun j i ↦ ?_
      have hHmem : H a b ∈ TwistEnd.gr T (t.deg b - t.deg a - 1) := fun j' i' ↦ by
        change (if hj : v j' = t.v a then if hi : v i' = t.v b then _ else 0 else 0) ∈ _
        split_ifs with hj hi
        · have hm := hdeg _ _ ((TwistCol.basis S).gen_mem ⟨(b, i'), hi⟩) ⟨(a, j'), hj⟩
          have hd : t.deg b + T.deg i' - 1 - (t.deg a + T.deg j') =
              t.deg b - t.deg a - 1 + T.deg i' - T.deg j' := by ring
          exact hd ▸ hm
        all_goals exact Submodule.zero_mem _
      by_cases hj : v j = t.v a
      · by_cases hi : v i = t.v b
        · have hgid := congrArg (fun z ↦ TwistCol.ent S z ⟨(a, j), hj⟩)
            (hrel (TwistCol.gen S ⟨(b, i), hi⟩))
          change TwistCol.ent S (TwistCol.gen S ⟨(b, i), hi⟩) ⟨(a, j), hj⟩ =
            TwistCol.ent S (M.d (h (TwistCol.gen S ⟨(b, i), hi⟩))) ⟨(a, j), hj⟩ +
            TwistCol.ent S (h (M.d (TwistCol.gen S ⟨(b, i), hi⟩))) ⟨(a, j), hj⟩ at hgid
          rw [TwistCol.ent_gen, TwistCol.ent_d, TwistCol.d_gen, map_sum, TwistCol.ent_sum,
            Finset.sum_apply] at hgid
          let φM : pathAlgebra R (Fin n) → TwistEnd.Mat T := fun x ↦ φ.toAlgebraHom x
          have hdh_sum : ∑ q : { p : Fin t.size × ι // v p.2 = t.v p.1 },
              S.δ ⟨(a, j), hj⟩ q * TwistCol.ent S (h (TwistCol.gen S ⟨(b, i), hi⟩)) q =
              ((t.deg a).negOnePow : ℤ) • (∑ l, T.δ j l * TwistEnd.val T (H a b) l i) +
              ∑ c, TwistEnd.val T (φM (t.δ a c) * H c b) j i := by
            have h1 : ∀ q : { p : Fin t.size × ι // v p.2 = t.v p.1 },
                S.δ ⟨(a, j), hj⟩ q * TwistCol.ent S (h (TwistCol.gen S ⟨(b, i), hi⟩)) q =
                (induceTest T φ t).δ (a, j) q.1 * TwistEnd.val T (H q.1.1 b) q.1.2 i := by
              rintro ⟨⟨c, l⟩, hcl⟩
              change _ = _ * (if h1 : v l = t.v c then if h2 : v i = t.v b then _ else 0 else 0)
              rw [dite_eq_left hcl, dite_eq_left hi]; rfl
            simp_rw [h1]
            refine (Finset.sum_subtype (Finset.univ.filter fun q : Fin t.size × ι ↦ v q.2 = t.v q.1)
              (fun _ ↦ by simp) (fun q : Fin t.size × ι ↦ (induceTest T φ t).δ (a, j) q * TwistEnd.val T (H q.1 b) q.2 i)).symm.trans ?_
            rw [Finset.sum_subset (Finset.filter_subset _ _) fun q _ hq ↦ by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
                  rw [induceTest_delta_eq_zero T v φ hv t (Or.inl ⟨hj, hq⟩), zero_mul],
              Fintype.sum_prod_type]
            simp only [induceTest, add_mul, Finset.sum_add_distrib]
            congr 1
            rw [Finset.sum_eq_single a (fun c _ hc ↦ Finset.sum_eq_zero fun l _ ↦ by simp [hc.symm]) (by simp)]
            simp only [↓reduceIte, smul_mul_assoc, Finset.smul_sum]
          have hhd_sum : ∑ q : { p : Fin t.size × ι // v p.2 = t.v p.1 },
              TwistCol.ent S (h (op (S.δ q ⟨(b, i), hi⟩) • TwistCol.gen S q)) ⟨(a, j), hj⟩ =
              ((t.deg b).negOnePow : ℤ) • (∑ l, TwistEnd.val T (H a b) j l * T.δ l i) +
              ∑ c, TwistEnd.val T (H a c * φM (t.δ c b)) j i := by
            have h1 : ∀ q : { p : Fin t.size × ι // v p.2 = t.v p.1 },
                TwistCol.ent S (h (op (S.δ q ⟨(b, i), hi⟩) • TwistCol.gen S q)) ⟨(a, j), hj⟩ =
                TwistEnd.val T (H a q.1.1) j q.1.2 * (induceTest T φ t).δ q.1 (b, i) := by
              rintro ⟨⟨c, l⟩, hcl⟩
              rw [h.map_smul]
              change _ = (if h1 : v j = t.v a then if h2 : v l = t.v c then _ else 0 else 0) * _
              rw [dite_eq_left hj, dite_eq_left hcl]; rfl
            simp_rw [h1]
            refine (Finset.sum_subtype (Finset.univ.filter fun q : Fin t.size × ι ↦ v q.2 = t.v q.1)
              (fun _ ↦ by simp) (fun q : Fin t.size × ι ↦ TwistEnd.val T (H a q.1) j q.2 * (induceTest T φ t).δ q (b, i))).symm.trans ?_
            rw [Finset.sum_subset (Finset.filter_subset _ _) fun q _ hq ↦ by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
                  rw [induceTest_delta_eq_zero T v φ hv t (Or.inr ⟨hq, hi⟩), mul_zero],
              Fintype.sum_prod_type]
            simp only [induceTest, mul_add, Finset.sum_add_distrib]
            congr 1
            rw [Finset.sum_eq_single b (fun c _ hc ↦ Finset.sum_eq_zero fun l _ ↦ by simp [hc]) (by simp)]
            simp only [↓reduceIte, mul_smul_comm, Finset.smul_sum]
          rw [hdh_sum, hhd_sum] at hgid
          have hHab : TwistCol.ent S (h (TwistCol.gen S ⟨(b, i), hi⟩)) ⟨(a, j), hj⟩ =
              TwistEnd.val T (H a b) j i := by
            change _ = if h1 : v j = t.v a then if h2 : v i = t.v b then _ else 0 else 0
            rw [dite_eq_left hj, dite_eq_left hi]
          have hsingle_eq : (Pi.single ⟨(b, i), hi⟩ (S.f ⟨(b, i), hi⟩) :
              { p : Fin t.size × ι // v p.2 = t.v p.1 } → A.A) ⟨(a, j), hj⟩ =
              if a = b then TwistEnd.val T (φ.toAlgebraHom (vertexIdempotent R (t.v a))) j i else 0 := by
            by_cases hab : a = b
            · subst hab; rw [ite_eq_left rfl, hv]
              by_cases hji : j = i
              · subst hji; rw [ite_eq_left ⟨rfl, hj⟩, Pi.single_eq_same]; rfl
              · rw [ite_eq_right (by intro ⟨h, _⟩; exact hji h),
                  Pi.single_eq_of_ne (fun h ↦ hji (congrArg (fun z ↦ z.1.2) h))]
            · rw [ite_eq_right hab,
                Pi.single_eq_of_ne (fun h ↦ hab (congrArg (fun z ↦ z.1.1) h))]
          rw [hHab, hsingle_eq] at hgid
          change TwistEnd.val T (TwistEnd.dLin T (H a b)) j i = _
          rw [TwistEnd.val_dLin_homog T hHmem]
          have hrhs : TwistEnd.val T ((if a = b then dSign D t a • φM (vertexIdempotent R (t.v a)) else 0)
              - dSign D t a • ∑ c, φM (t.δ a c) * H c b
              - dSign D t a • ∑ c, H a c * φM (t.δ c b)) j i =
              dSign D t a • (if a = b then TwistEnd.val T (φ.toAlgebraHom (vertexIdempotent R (t.v a))) j i else 0)
              - dSign D t a • ∑ c, TwistEnd.val T (φM (t.δ a c) * H c b) j i
              - dSign D t a • ∑ c, TwistEnd.val T (H a c * φM (t.δ c b)) j i := by
            change TwistEnd.val T (if a = b then _ else _) j i -
              TwistEnd.val T (dSign D t a • ∑ c, φM (t.δ a c) * H c b) j i -
              TwistEnd.val T (dSign D t a • ∑ c, H a c * φM (t.δ c b)) j i = _
            rw [TwistEnd.val_zsmul, TwistEnd.val_zsmul, TwistEnd.val_sum, TwistEnd.val_sum]
            split_ifs
            · rw [TwistEnd.val_zsmul]
            · rw [smul_zero]; rfl
          change _ = TwistEnd.val T ((if a = b then dSign D t a • φM (vertexIdempotent R (t.v a)) else 0)
              - dSign D t a • ∑ c, φM (t.δ a c) * H c b
              - dSign D t a • ∑ c, H a c * φM (t.δ c b)) j i
          rw [hrhs, hgid, smul_add, smul_add, smul_add, smul_add,
            smul_smul, dSign_sq, one_smul,
            smul_smul, smul_smul]
          have hs1 : dSign D t a * TwistCol.sgn S ⟨(a, j), hj⟩ = TwistCol.sgn T j := by
            change (t.deg a).negOnePow.val * ((t.deg a + T.deg j).negOnePow : ℤ) = (T.deg j).negOnePow.val
            rw [Int.negOnePow_add, Units.val_mul, ← mul_assoc, dSign_sq, one_mul]
          have hs2 : dSign D t a * (t.deg b).negOnePow.val = -((t.deg b - t.deg a - 1).negOnePow : ℤ) := by
            rw [dSign, Int.negOnePow_sub, Int.negOnePow_sub, Int.negOnePow_one, Units.val_mul,
              Units.val_mul, Units.val_neg, Units.val_one]; ring
          rw [hs1, hs2, neg_smul]; abel
        · have hzH : ∀ c l, TwistEnd.val T (H c b) l i = 0 := fun c l ↦ by
            change (if _ : v l = t.v c then if _ : v i = t.v b then _ else 0 else 0) = 0
            split_ifs <;> rfl
          change TwistEnd.val T (TwistEnd.dLin T (H a b)) j i = _
          rw [TwistEnd.val_dLin_homog T hHmem, hzH, map_zero, smul_zero, add_zero]
          have hl1 : ∑ l, T.δ j l * TwistEnd.val T (H a b) l i = 0 :=
            Finset.sum_eq_zero fun l _ ↦ by rw [hzH, mul_zero]
          have hl2 : ∑ l, TwistEnd.val T (H a b) j l * T.δ l i = 0 :=
            Finset.sum_eq_zero fun l _ ↦ by
              by_cases hl : v l = t.v b
              · rw [diagVertexMap_delta_eq_zero T v φ hv (hl ▸ Ne.symm hi), mul_zero]
              · change (if _ : v j = t.v a then if _ : v l = t.v b then _ else 0 else 0) * _ = 0
                split_ifs <;> simp
          rw [hl1, hl2, smul_zero, sub_zero]
          symm
          let φM : pathAlgebra R (Fin n) → TwistEnd.Mat T := fun x ↦ φ.toAlgebraHom x
          change TwistEnd.val T (if a = b then dSign D t a • φM (vertexIdempotent R (t.v a)) else 0) j i -
            TwistEnd.val T (dSign D t a • ∑ c, φM (t.δ a c) * H c b) j i -
            TwistEnd.val T (dSign D t a • ∑ c, H a c * φM (t.δ c b)) j i = 0
          rw [TwistEnd.val_zsmul, TwistEnd.val_zsmul, TwistEnd.val_sum, TwistEnd.val_sum]
          have hr0 : TwistEnd.val T (if a = b then dSign D t a • φM (vertexIdempotent R (t.v a)) else 0) j i = 0 := by
            split_ifs with hab
            · subst hab
              rw [TwistEnd.val_zsmul, show TwistEnd.val T (φM (vertexIdempotent R (t.v a))) j i =
                if j = i ∧ v j = t.v a then T.f j else 0 from hv _ _ _,
                ite_eq_right (fun ⟨h1, h2⟩ ↦ hi (h1 ▸ h2)), smul_zero]
            · rfl
          have hr1 : ∑ c, TwistEnd.val T (φM (t.δ a c) * H c b) j i = 0 :=
            Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun l _ ↦ by
              exact mul_eq_zero_of_right _ (hzH c l)
          have hr2 : ∑ c, TwistEnd.val T (H a c * φM (t.δ c b)) j i = 0 :=
            Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun l _ ↦
              mul_eq_zero_of_right _ (diagVertexMap_entry_eq_zero T v φ hv (t.δ_left c b) (t.δ_right c b) (Or.inr hi))
          rw [hr0, hr1, hr2]; simp
      · have hzH : ∀ c l, TwistEnd.val T (H a c) j l = 0 := fun c l ↦ by
          change (if _ : v j = t.v a then if _ : v l = t.v c then _ else 0 else 0) = 0
          rw [dite_eq_right hj]
        change TwistEnd.val T (TwistEnd.dLin T (H a b)) j i = _
        rw [TwistEnd.val_dLin_homog T hHmem, hzH, map_zero, smul_zero, add_zero]
        have hl1 : ∑ l, T.δ j l * TwistEnd.val T (H a b) l i = 0 :=
          Finset.sum_eq_zero fun l _ ↦ by
            by_cases hl : v l = t.v a
            · rw [diagVertexMap_delta_eq_zero T v φ hv (hl ▸ hj), zero_mul]
            · change _ * (if _ : v l = t.v a then if _ : v i = t.v b then _ else 0 else 0) = 0
              rw [dite_eq_right hl, mul_zero]
        have hl2 : ∑ l, TwistEnd.val T (H a b) j l * T.δ l i = 0 :=
          Finset.sum_eq_zero fun l _ ↦ by rw [hzH, zero_mul]
        rw [hl1, hl2, smul_zero, sub_zero]
        symm
        let φM : pathAlgebra R (Fin n) → TwistEnd.Mat T := fun x ↦ φ.toAlgebraHom x
        change TwistEnd.val T (if a = b then dSign D t a • φM (vertexIdempotent R (t.v a)) else 0) j i -
          TwistEnd.val T (dSign D t a • ∑ c, φM (t.δ a c) * H c b) j i -
          TwistEnd.val T (dSign D t a • ∑ c, H a c * φM (t.δ c b)) j i = 0
        rw [TwistEnd.val_zsmul, TwistEnd.val_zsmul, TwistEnd.val_sum, TwistEnd.val_sum]
        have hr0 : TwistEnd.val T (if a = b then dSign D t a • φM (vertexIdempotent R (t.v a)) else 0) j i = 0 := by
          split_ifs with hab
          · subst hab
            rw [TwistEnd.val_zsmul, show TwistEnd.val T (φM (vertexIdempotent R (t.v a))) j i =
              if j = i ∧ v j = t.v a then T.f j else 0 from hv _ _ _,
              ite_eq_right (fun ⟨_, h2⟩ ↦ hj h2), smul_zero]
          · rfl
        have hr1 : ∑ c, TwistEnd.val T (φM (t.δ a c) * H c b) j i = 0 :=
          Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun l _ ↦
            mul_eq_zero_of_left (diagVertexMap_entry_eq_zero T v φ hv (t.δ_left a c) (t.δ_right a c) (Or.inl hj)) _
        have hr2 : ∑ c, TwistEnd.val T (H a c * φM (t.δ c b)) j i = 0 :=
          Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun l _ ↦
            mul_eq_zero_of_left (hzH c l) _
        rw [hr0, hr1, hr2]; simp
  choose H hmem hl hr hd using fun k ↦ hsingle (P k) (hacyc k)
  exact ⟨@DrinSolution.mk R _ n Q D κ P (TwistEnd.dga T) φ H hmem hl hr hd⟩

end DrinExtend

end IntegralARC.Kernel
