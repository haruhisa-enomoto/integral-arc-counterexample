/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Kernel.TwistCol
public import IntegralARC.Kernel.DrinfeldQuotient
public import IntegralARC.Lift.RegradeDerived

/-! # Homological operations on finite twisted complexes (`TwistCol.Data`)

Provides elementary, proof-friendly operations that preserve acyclicity of `TwistCol.module T`:
- `push`: pushforward of `TwistCol.Data` along any DG algebra map `f : A.Hom B`.
- `acyclic_of_drinTest`: every test `P k` pushed forward along `drinHom P` is acyclic.
- `exists_d_eq_right`: solving `d y = x` preserving right-multiplication by a closed idempotent `e`.
- `reindex`, `shift`, `changeSign`, `ofEq`: reindexing, degree shifting, and column sign rescaling.
- `gaussian`: strong deformation retract eliminating a pair `(a, b)` connected by a closed degree-0
  invertible entry `δ a b` (with `δ a a = δ b b = δ b a = 0`).
- `subBy`, `quotBy`, `isAcyclic_of_split`, `isAcyclic_quot_of_split`, `isAcyclic_sub_of_split`:
  two-out-of-three acyclicity for a 2-step upward-closed filtration `p : ι → Prop`.
- `isAcyclic_cone_iff` / two-out-of-three for `TwistCol.cone`.
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel.TwistCol

open CategoryTheory DifferentialGraded DifferentialGradedModule MulOpposite
  TauCeti TauCeti.PathAlgebra IntegralARC.Lift IntegralARC.Lift.FiniteDirectedDGA
open scoped BigOperators

section Basic

variable {k : Type} [CommRing k] {A : DifferentialGradedAlgebra.{0, 0} k}

/-- Shorthand for acyclicity of `TwistCol.module T`. -/
abbrev IsAcyclic {ι : Type} [Fintype ι] [DecidableEq ι] (T : Data A ι) : Prop :=
  (module T).toCochainComplex.Acyclic

lemma isAcyclic_toHomotopy {ι : Type} [Fintype ι] [DecidableEq ι] {T : Data A ι} (h : IsAcyclic T) :
    acyclic' A ((toHomotopyCategory A).obj (module T)) := h

/-- Right-cut cocycle lifting: if `T` is acyclic and `e` is a closed degree-0 idempotent with
`x i * e = x i`, then a cocycle `x` of degree `m + 1` has a primitive `y` of degree `m` also
satisfying `y i * e = y i`. -/
theorem exists_d_eq_right {ι : Type} [Fintype ι] [DecidableEq ι] {T : Data A ι} (hT : IsAcyclic T)
    {e : A.A} (he_mem : e ∈ A.grading 0) (he_idem : e * e = e) (hde : A.d e = 0)
    {m : ℤ} {x : (module T).M} (hx : x ∈ (module T).grading (m + 1)) (hdx : (module T).d x = 0)
    (hxe : ∀ i, ent T x i * e = ent T x i) :
    ∃ y ∈ (module T).grading m, (module T).d y = x ∧ ∀ i, ent T y i * e = ent T y i := by
  obtain ⟨y, hy, hdy⟩ := exists_d_eq_of_acyclic hT m x hx hdx
  have hye_sub : ∀ i, T.f i * (ent T y i * e) = ent T y i * e := fun i ↦ by
    rw [← mul_assoc, f_ent]
  let ye : (module T).M := (⟨fun i ↦ ent T y i * e, hye_sub⟩ : sub T)
  refine ⟨ye, fun i ↦ ?_, ?_, fun i ↦ ?_⟩
  · have hm := SetLike.mul_mem_graded (hy i) he_mem
    rwa [add_zero] at hm
  · refine ent_ext T (funext fun j ↦ ?_)
    rw [ent_d]
    have hdj : ent T ((module T).d y) j = ent T x j := congrArg (fun z ↦ ent T z j) hdy
    rw [ent_d] at hdj
    change ∑ i, T.δ j i * (ent T y i * e) + sgn T j • A.d (ent T y j * e) = ent T x j
    have hleib := DGA.leibniz_left A ((mem_grading_iff T).mp hy j) e
    rw [hde, mul_zero, smul_zero, add_zero] at hleib
    rw [hleib, ← smul_mul_assoc]
    have hs : ∑ i, T.δ j i * (ent T y i * e) = (∑ i, T.δ j i * ent T y i) * e := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm
    rw [hs, ← add_mul, hdj, hxe j]
  · change ent T y i * e * e = ent T y i * e
    rw [mul_assoc, he_idem]

/-- Push forward a `TwistCol.Data` along any DG algebra homomorphism `f : A.Hom B`. -/
def push {B : DifferentialGradedAlgebra.{0, 0} k} {ι : Type} [Fintype ι]
    (f : A.Hom B) (T : Data A ι) : Data B ι where
  deg := T.deg
  f i := f.toAlgebraHom (T.f i)
  f_mem i := f.map_grading 0 _ (T.f_mem i)
  f_idem i := by rw [← map_mul, T.f_idem]
  f_d i := by rw [← f.map_d, T.f_d, map_zero]
  δ j i := f.toAlgebraHom (T.δ j i)
  δ_mem j i := f.map_grading _ _ (T.δ_mem j i)
  δ_left j i := by rw [← map_mul, T.δ_left]
  δ_right j i := by rw [← map_mul, T.δ_right]
  mc j l := by
    have h := congrArg f.toAlgebraHom (T.mc j l)
    rw [map_add, map_sum, map_zsmul, map_zero, f.map_d] at h
    simpa only [map_mul] using h

/-- An empty twisted complex is acyclic. -/
theorem isAcyclic_of_isEmpty {ι : Type} [Fintype ι] [DecidableEq ι] [IsEmpty ι] (T : Data A ι) : IsAcyclic T :=
  acyclic_of_exists_d_eq fun _ _ _ _ ↦ ⟨0, Submodule.zero_mem _, ent_ext T (funext fun i ↦ IsEmpty.elim ‹_› i)⟩

/-- Reindex a `TwistCol.Data` along an equivalence `e : ι' ≃ ι`. -/
def reindex {ι ι' : Type} [Fintype ι] [Fintype ι'] (T : Data A ι) (e : ι' ≃ ι) : Data A ι' where
  deg i := T.deg (e i)
  f i := T.f (e i)
  f_mem i := T.f_mem (e i)
  f_idem i := T.f_idem (e i)
  f_d i := T.f_d (e i)
  δ j i := T.δ (e j) (e i)
  δ_mem j i := T.δ_mem (e j) (e i)
  δ_left j i := T.δ_left (e j) (e i)
  δ_right j i := T.δ_right (e j) (e i)
  mc j l := by rw [e.sum_comp (fun i ↦ T.δ (e j) i * T.δ i (e l))]; exact T.mc (e j) (e l)

theorem isAcyclic_reindex {ι ι' : Type} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] {T : Data A ι} (e : ι' ≃ ι)
    (hT : IsAcyclic T) : IsAcyclic (reindex T e) := by
  refine acyclic_of_exists_d_eq fun m x hx hdx ↦ ?_
  let x' : (module T).M := (⟨fun i ↦ ent _ x (e.symm i), fun i ↦ by
    simpa [reindex] using f_ent (reindex T e) x (e.symm i)⟩ : sub T)
  have hx' : x' ∈ (module T).grading (m + 1) := fun i ↦ by
    change ent _ x (e.symm i) ∈ A.grading (m + 1 - T.deg i)
    simpa [reindex] using (mem_grading_iff _).mp hx (e.symm i)
  have hdx' : (module T).d x' = 0 := ent_ext T (funext fun j ↦ by
    rw [ent_d]
    have h := congrArg (fun z ↦ ent _ z (e.symm j)) hdx
    rw [ent_d] at h
    change ∑ i, T.δ j i * ent _ x (e.symm i) + sgn T j • A.d (ent _ x (e.symm j)) = 0
    rw [← e.sum_comp (fun i ↦ T.δ j i * ent _ x (e.symm i))]
    have h' : ∑ i : ι', T.δ (e (e.symm j)) (e i) * ent _ x i +
        sgn T (e (e.symm j)) • A.d (ent _ x (e.symm j)) = 0 := h
    simpa only [Equiv.apply_symm_apply, Equiv.symm_apply_apply] using h')
  obtain ⟨y', hy', hdy'⟩ := exists_d_eq_of_acyclic hT m x' hx' hdx'
  let y : (module (reindex T e)).M := (⟨fun i ↦ ent T y' (e i), fun i ↦ f_ent T y' (e i)⟩ : sub _)
  refine ⟨y, fun i ↦ (mem_grading_iff T).mp hy' (e i), ent_ext _ (funext fun j ↦ ?_)⟩
  rw [ent_d]
  have h := congrArg (fun z ↦ ent T z (e j)) hdy'
  rw [ent_d] at h
  change ∑ i, T.δ (e j) (e i) * ent T y' (e i) + sgn (reindex T e) j • A.d (ent T y' (e j)) = ent _ x j
  rw [e.sum_comp (fun i ↦ T.δ (e j) i * ent T y' i)]
  have hx'e : ent T x' (e j) = ent _ x j := by change ent _ x (e.symm (e j)) = _; rw [Equiv.symm_apply_apply]
  exact h.trans hx'e

/-- Equality of `TwistCol.Data` fields preserves acyclicity. -/
theorem isAcyclic_of_congr {ι : Type} [Fintype ι] [DecidableEq ι] {T₁ T₂ : Data A ι}
    (hdeg : ∀ i, T₁.deg i = T₂.deg i) (hf : ∀ i, T₁.f i = T₂.f i)
    (hδ : ∀ j i, T₁.δ j i = T₂.δ j i) (h1 : IsAcyclic T₁) : IsAcyclic T₂ := by
  have hfd : T₁.deg = T₂.deg := funext hdeg
  have hff : T₁.f = T₂.f := funext hf
  have hfδ : T₁.δ = T₂.δ := funext fun j ↦ funext (hδ j)
  cases T₁; cases T₂; dsimp only at hfd hff hfδ; subst hfd hff hfδ; exact h1

/-- Degree shift of a `TwistCol.Data` by `c : ℤ`: scales `δ` by `(-1)^c` so `d_shifted = (-1)^c d`. -/
def shift {ι : Type} [Fintype ι] (T : Data A ι) (c : ℤ) : Data A ι where
  deg i := T.deg i + c
  f := T.f
  f_mem := T.f_mem
  f_idem := T.f_idem
  f_d := T.f_d
  δ j i := (c.negOnePow : ℤ) • T.δ j i
  δ_mem j i := by
    have hm := zsmul_mem (T.δ_mem j i) (c.negOnePow : ℤ)
    convert hm using 2; ring
  δ_left j i := by rw [mul_smul_comm, T.δ_left]
  δ_right j i := by rw [smul_mul_assoc, T.δ_right]
  mc j l := by
    have h1 : ∀ i, (c.negOnePow : ℤ) • T.δ j i * ((c.negOnePow : ℤ) • T.δ i l) = T.δ j i * T.δ i l :=
      fun i ↦ by rw [smul_mul_smul_comm, dSign_sq, one_smul]
    have h2 : (((T.deg j + c).negOnePow : ℤ)) • A.d ((c.negOnePow : ℤ) • T.δ j l) =
        ((T.deg j).negOnePow : ℤ) • A.d (T.δ j l) := by
      rw [map_zsmul, smul_smul, Int.negOnePow_add, Units.val_mul, mul_assoc, dSign_sq, mul_one]
    simp only [h1, h2]; exact T.mc j l

theorem isAcyclic_shift {ι : Type} [Fintype ι] [DecidableEq ι] {T : Data A ι} (c : ℤ) (hT : IsAcyclic T) :
    IsAcyclic (shift T c) := by
  refine acyclic_of_exists_d_eq fun m x hx hdx ↦ ?_
  let x' : (module T).M := (⟨ent _ x, f_ent _ x⟩ : sub T)
  have hx' : x' ∈ (module T).grading (m - c + 1) := fun i ↦ by
    have h := (mem_grading_iff _).mp hx i
    change ent _ x i ∈ A.grading (m - c + 1 - T.deg i)
    dsimp only [shift] at h; rwa [show m - c + 1 - T.deg i = m + 1 - (T.deg i + c) by ring]
  have hdx' : (module T).d x' = 0 := ent_ext T (funext fun j ↦ by
    rw [ent_d]
    have h := congrArg (fun z ↦ (c.negOnePow : ℤ) • ent _ z j) hdx
    rw [ent_d] at h
    change ∑ i, T.δ j i * ent _ x i + sgn T j • A.d (ent _ x j) = 0
    have h0 : ent (shift T c) 0 j = 0 := rfl
    rw [h0, smul_zero] at h
    have h' : (c.negOnePow : ℤ) • (∑ i, (c.negOnePow : ℤ) • T.δ j i * ent _ x i +
        ((T.deg j + c).negOnePow : ℤ) • A.d (ent _ x j)) = 0 := h
    rw [smul_add, Finset.smul_sum] at h'
    simp only [smul_mul_assoc, smul_smul, dSign_sq, one_smul] at h'
    rw [Int.negOnePow_add, Units.val_mul, mul_left_comm, dSign_sq, mul_one] at h'
    exact h')
  obtain ⟨y', hy', hdy'⟩ := exists_d_eq_of_acyclic hT (m - c) x' hx' hdx'
  let y : (module (shift T c)).M := (⟨fun i ↦ (c.negOnePow : ℤ) • ent T y' i, fun i ↦ by
    dsimp only [shift]; rw [mul_smul_comm, f_ent]⟩ : sub _)
  refine ⟨y, fun i ↦ ?_, ent_ext _ (funext fun j ↦ ?_)⟩
  · have h := zsmul_mem ((mem_grading_iff T).mp hy' i) (c.negOnePow : ℤ)
    change (c.negOnePow : ℤ) • ent T y' i ∈ A.grading (m - (T.deg i + c))
    rwa [show m - (T.deg i + c) = m - c - T.deg i by ring]
  · rw [ent_d]
    have h := congrArg (fun z ↦ ent T z j) hdy'
    rw [ent_d] at h
    change ∑ i, (c.negOnePow : ℤ) • T.δ j i * ((c.negOnePow : ℤ) • ent T y' i) +
      ((T.deg j + c).negOnePow : ℤ) • A.d ((c.negOnePow : ℤ) • ent T y' j) = ent _ x j
    simp only [smul_mul_smul_comm, map_zsmul, smul_smul, dSign_sq, one_smul, Int.negOnePow_add,
      Units.val_mul, mul_assoc, mul_one]
    exact h

/-- Column sign rescaling by `ε : ι → ℤˣ`: replaces `δ j i` by `(ε j * ε i) • δ j i`. -/
def changeSign {ι : Type} [Fintype ι] (T : Data A ι) (ε : ι → ℤˣ) : Data A ι where
  deg := T.deg
  f := T.f
  f_mem := T.f_mem
  f_idem := T.f_idem
  f_d := T.f_d
  δ j i := ((ε j * ε i : ℤˣ) : ℤ) • T.δ j i
  δ_mem j i := zsmul_mem (T.δ_mem j i) _
  δ_left j i := by rw [mul_smul_comm, T.δ_left]
  δ_right j i := by rw [smul_mul_assoc, T.δ_right]
  mc j l := by
    have h1 : ∀ i, ((ε j * ε i : ℤˣ) : ℤ) • T.δ j i * (((ε i * ε l : ℤˣ) : ℤ) • T.δ i l) =
        ((ε j * ε l : ℤˣ) : ℤ) • (T.δ j i * T.δ i l) := fun i ↦ by
      rw [smul_mul_smul_comm]
      congr 1
      have hi : (ε i : ℤ) * (ε i : ℤ) = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
      simp only [Units.val_mul]
      calc (ε j : ℤ) * (ε i : ℤ) * ((ε i : ℤ) * (ε l : ℤ))
          = (ε j : ℤ) * ((ε i : ℤ) * (ε i : ℤ)) * (ε l : ℤ) := by ring
        _ = (ε j : ℤ) * (ε l : ℤ) := by rw [hi, mul_one]
    simp only [h1, ← Finset.smul_sum, map_zsmul, smul_comm ((T.deg j).negOnePow : ℤ), ← smul_add,
      T.mc, smul_zero]

theorem isAcyclic_changeSign {ι : Type} [Fintype ι] [DecidableEq ι] {T : Data A ι} (ε : ι → ℤˣ)
    (hT : IsAcyclic T) : IsAcyclic (changeSign T ε) := by
  have hsq : ∀ i, (ε i : ℤ) * (ε i : ℤ) = 1 := fun i ↦ by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  refine acyclic_of_exists_d_eq fun m x hx hdx ↦ ?_
  let x' : (module T).M := (⟨fun i ↦ (ε i : ℤ) • ent _ x i, fun i ↦ by
    rw [mul_smul_comm]; exact congrArg _ (f_ent (changeSign T ε) x i)⟩ : sub T)
  have hx' : x' ∈ (module T).grading (m + 1) := fun i ↦ zsmul_mem ((mem_grading_iff _).mp hx i) _
  have hdx' : (module T).d x' = 0 := ent_ext T (funext fun j ↦ by
    rw [ent_d]
    have h := congrArg (fun z ↦ (ε j : ℤ) • ent _ z j) hdx
    rw [ent_d] at h
    have h0 : ent (changeSign T ε) 0 j = 0 := rfl
    rw [h0, smul_zero] at h
    have h' : (ε j : ℤ) • (∑ i, ((ε j * ε i : ℤˣ) : ℤ) • T.δ j i * ent _ x i +
        sgn T j • A.d (ent _ x j)) = 0 := h
    rw [smul_add, Finset.smul_sum] at h'
    change ∑ i, T.δ j i * ((ε i : ℤ) • ent _ x i) + sgn T j • A.d ((ε j : ℤ) • ent _ x j) = 0
    rw [← h']; congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_smul_comm, smul_mul_assoc, smul_smul]
      congr 1; simp only [Units.val_mul, ← mul_assoc, hsq, one_mul]
    · rw [map_zsmul, smul_comm])
  obtain ⟨y', hy', hdy'⟩ := exists_d_eq_of_acyclic hT m x' hx' hdx'
  let y : (module (changeSign T ε)).M := (⟨fun i ↦ (ε i : ℤ) • ent T y' i, fun i ↦ by
    dsimp only [changeSign]; rw [mul_smul_comm, f_ent]⟩ : sub _)
  refine ⟨y, fun i ↦ zsmul_mem ((mem_grading_iff T).mp hy' i) _, ent_ext _ (funext fun j ↦ ?_)⟩
  rw [ent_d]
  have h := congrArg (fun z ↦ (ε j : ℤ) • ent T z j) hdy'
  rw [ent_d] at h
  change ∑ i, ((ε j * ε i : ℤˣ) : ℤ) • T.δ j i * ((ε i : ℤ) • ent T y' i) +
    sgn T j • A.d ((ε j : ℤ) • ent T y' j) = ent _ x j
  have hl : (ε j : ℤ) • (∑ i, T.δ j i * ent T y' i + sgn T j • A.d (ent T y' j)) = ent _ x j := by
    have hx'' : (ε j : ℤ) • ((ε j : ℤ) • ent _ x j) = ent _ x j := by rw [smul_smul, hsq, one_smul]
    exact h.trans hx''
  rw [← hl, smul_add, Finset.smul_sum]; congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_mul_smul_comm]
    congr 1; simp only [Units.val_mul, mul_assoc, hsq, mul_one]
  · rw [map_zsmul, smul_comm]

end Basic

section DrinfeldAcyclic

/-- **Every Drinfeld test `P k` becomes acyclic after pushing forward along `drinHom P`.** -/
theorem isAcyclic_of_drinTest {R : Type} [CommRing R] {n : ℕ} [Q : Quiver.{0} (Fin n)]
    {D : QuiverDGData R (n := n)} {κ : Type} (P : κ → DrinfeldTest D) (k : κ) :
    IsAcyclic (push (@drinHom R _ n Q D κ P) (P k).toTwistCol) := by
  let A := @drinAlg R _ n Q D κ P
  let T := push (@drinHom R _ n Q D κ P) (P k).toTwistCol
  refine acyclic_of_exists_d_eq fun m x hx hdx ↦ ?_
  let h : Fin (P k).size → Fin (P k).size → A.A :=
    fun a b ↦ @drinGen R _ n Q D κ P k a b
  have hy_sub : ∀ a, T.f a * (∑ b, h a b * ent T x b) = ∑ b, h a b * ent T x b := fun a ↦ by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ by
      rw [← mul_assoc]
      have hl := @drinGen_l R _ n Q D κ P k a b
      have hv := @drinInclAlg_vertexIdempotent R _ n Q D κ P ((P k).v a)
      change drinInclAlg P (vertexIdempotent R ((P k).v a)) * h a b * ent T x b = _
      rw [hv]; exact congrArg (· * ent T x b) hl
  let y : (module T).M := (⟨fun a ↦ ∑ b, h a b * ent T x b, hy_sub⟩ : sub T)
  refine ⟨y, fun a ↦ by
    change ∑ b, h a b * ent T x b ∈ A.grading (m - (P k).deg a)
    refine Submodule.sum_mem _ fun b _ ↦ ?_
    have hm := SetLike.mul_mem_graded (@drinGen_mem R _ n Q D κ P k a b) ((mem_grading_iff T).mp hx b)
    have hd : (P k).deg b - (P k).deg a - 1 + (m + 1 - (P k).deg b) = m - (P k).deg a := by ring
    exact hd ▸ hm, ent_ext T (funext fun a ↦ ?_)⟩
  · rw [ent_d]
    have hdx_b : ∀ b, sgn T b • A.d (ent T x b) = -∑ c, T.δ b c * ent T x c := fun b ↦ by
      have hb := congrArg (fun z ↦ ent T z b) hdx
      rw [ent_d] at hb
      exact eq_neg_of_add_eq_zero_right hb
    change ∑ c, T.δ a c * (∑ b, h c b * ent T x b) +
      sgn T a • A.d (∑ b, h a b * ent T x b) = ent T x a
    rw [map_sum, Finset.smul_sum]
    have hterm : ∀ b, sgn T a • A.d (h a b * ent T x b) =
        (sgn T a • A.d (h a b)) * ent T x b + h a b * ∑ c, T.δ b c * ent T x c := fun b ↦ by
      rw [DGA.leibniz_left A (@drinGen_mem R _ n Q D κ P k a b) (ent T x b),
        smul_add, ← smul_mul_assoc, smul_smul]
      have hs : sgn T a * (((P k).deg b - (P k).deg a - 1).negOnePow : ℤ) = -sgn T b := by
        change (((P k).deg a).negOnePow : ℤ) * _ = -(((P k).deg b).negOnePow : ℤ)
        rw [Int.negOnePow_sub, Int.negOnePow_sub, Int.negOnePow_one, Units.val_mul, Units.val_mul,
          Units.val_neg, Units.val_one]
        have := dSign_sq ((P k).deg a)
        calc (((P k).deg a).negOnePow : ℤ) *
              ((((P k).deg b).negOnePow : ℤ) * (((P k).deg a).negOnePow : ℤ) * -1)
            = -((((P k).deg a).negOnePow : ℤ) * (((P k).deg a).negOnePow : ℤ)) *
                (((P k).deg b).negOnePow : ℤ) := by ring
          _ = -(((P k).deg b).negOnePow : ℤ) := by rw [this, neg_one_mul]
      rw [hs, neg_smul, ← mul_smul_comm, hdx_b b, mul_neg, neg_neg]
    have hdh : ∀ b, sgn T a • A.d (h a b) =
        (if a = b then T.f a else 0) - ∑ c, T.δ a c * h c b - ∑ c, h a c * T.δ c b := fun b ↦ by
      have hg : A.d (h a b) = @drinGenBoundary R _ n Q D κ P k a b :=
        @drin_d_gen R _ n Q D κ P k a b
      rw [hg]
      change dSign D (P k) a • ((if a = b then dSign D (P k) a • _ else 0) -
        dSign D (P k) a • ∑ c, T.δ a c * h c b - dSign D (P k) a • ∑ c, h a c * T.δ c b) = _
      rw [smul_sub, smul_sub, smul_smul, smul_smul, dSign_sq, one_smul, one_smul]
      congr 2
      split_ifs with hab
      · rw [smul_smul, dSign_sq, one_smul]
        exact (@drinInclAlg_vertexIdempotent R _ n Q D κ P ((P k).v a)).symm
      · exact smul_zero _
    simp only [hterm, hdh, Finset.sum_add_distrib, sub_mul, Finset.sum_sub_distrib,
      Finset.mul_sum, Finset.sum_mul, mul_assoc]
    have h0 : ∑ b, (if a = b then T.f a else 0) * ent T x b = ent T x a := by
      rw [Finset.sum_eq_single a (fun b _ hb ↦ by rw [ite_eq_right (Ne.symm hb), zero_mul]) (by simp),
        ite_eq_left rfl, f_ent]
    have h1 : ∑ c, ∑ b, T.δ a c * (h c b * ent T x b) =
        ∑ b, ∑ c, T.δ a c * (h c b * ent T x b) := Finset.sum_comm
    have h2 : ∑ b, ∑ c, h a c * (T.δ c b * ent T x b) =
        ∑ c, ∑ b, h a c * (T.δ c b * ent T x b) := Finset.sum_comm
    rw [h0, h1, h2]; abel

end DrinfeldAcyclic

section Gaussian

variable {k : Type} [CommRing k] {A : DifferentialGradedAlgebra.{0, 0} k}

/-- Gaussian elimination of a pair `(a, b)` connected by a closed degree-0 invertible entry `δ a b`. -/
def gaussian {ι : Type} [Fintype ι] [DecidableEq ι] (T : Data A ι) (a b : ι)
    (hab : a ≠ b) (hdeg : T.deg a = T.deg b + 1)
    (haa : T.δ a a = 0) (hbb : T.δ b b = 0) (hba : T.δ b a = 0) (hdab : A.d (T.δ a b) = 0)
    (v : A.A) (hv_mem : v ∈ A.grading 0) (hdv : A.d v = 0)
    (hv_l : T.f b * v = v) (hv_r : v * T.f a = v)
    (huv : T.δ a b * v = T.f a) (hvu : v * T.δ a b = T.f b) :
    Data A { i : ι // i ≠ a ∧ i ≠ b } where
  deg i := T.deg i.1
  f i := T.f i.1
  f_mem i := T.f_mem i.1
  f_idem i := T.f_idem i.1
  f_d i := T.f_d i.1
  δ j i := T.δ j.1 i.1 - T.δ j.1 b * v * T.δ a i.1
  δ_mem j i := by
    refine Submodule.sub_mem _ (T.δ_mem j.1 i.1) ?_
    have hm := SetLike.mul_mem_graded (SetLike.mul_mem_graded (T.δ_mem j.1 b) hv_mem) (T.δ_mem a i.1)
    have hd : T.deg b - T.deg j.1 + 1 + 0 + (T.deg i.1 - T.deg a + 1) =
        T.deg i.1 - T.deg j.1 + 1 := by omega
    exact hd ▸ hm
  δ_left j i := by rw [mul_sub, T.δ_left, ← mul_assoc, ← mul_assoc, T.δ_left]
  δ_right j i := by rw [sub_mul, T.δ_right, mul_assoc, T.δ_right]
  mc j l := by
    let s : Finset ι := Finset.univ.filter fun i ↦ i ≠ a ∧ i ≠ b
    have hsplit : ∀ f : ι → A.A,
        ∑ i : ι, f i = f a + f b + ∑ i : { i : ι // i ≠ a ∧ i ≠ b }, f i.1 := fun f ↦ by
      rw [← Finset.sum_subtype s (fun _ ↦ by simp [s])]
      have hu : Finset.univ = insert a (insert b s) := by
        ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, s,
          true_iff]; tauto
      rw [hu, Finset.sum_insert (by simp [s, hab]), Finset.sum_insert (by simp [s]), add_assoc]
    have hmc_ab : ∑ i : { i : ι // i ≠ a ∧ i ≠ b }, T.δ a i.1 * T.δ i.1 b = 0 := by
      have h := T.mc a b
      rw [hsplit, haa, hbb, zero_mul, mul_zero, add_zero, zero_add, hdab, smul_zero, add_zero] at h
      exact h
    have hmc_al : ((T.deg a).negOnePow : ℤ) • A.d (T.δ a l.1) =
        -(T.δ a b * T.δ b l.1) - ∑ i : { i : ι // i ≠ a ∧ i ≠ b }, T.δ a i.1 * T.δ i.1 l.1 := by
      have h := T.mc a l.1; rw [hsplit, haa, zero_mul, zero_add] at h
      rw [← sub_zero (((T.deg a).negOnePow : ℤ) • A.d (T.δ a l.1)), ← h]; abel
    have hmc_jb : ((T.deg j.1).negOnePow : ℤ) • A.d (T.δ j.1 b) =
        -(T.δ j.1 a * T.δ a b) - ∑ i : { i : ι // i ≠ a ∧ i ≠ b }, T.δ j.1 i.1 * T.δ i.1 b := by
      have h := T.mc j.1 b; rw [hsplit, hbb, mul_zero, add_zero] at h
      rw [← sub_zero (((T.deg j.1).negOnePow : ℤ) • A.d (T.δ j.1 b)), ← h]; abel
    have hmc_jl : ∑ i : { i : ι // i ≠ a ∧ i ≠ b }, T.δ j.1 i.1 * T.δ i.1 l.1 +
        ((T.deg j.1).negOnePow : ℤ) • A.d (T.δ j.1 l.1) =
        -(T.δ j.1 a * T.δ a l.1) - T.δ j.1 b * T.δ b l.1 := by
      have h := T.mc j.1 l.1; rw [hsplit] at h
      rw [← sub_zero (∑ i : { i : ι // i ≠ a ∧ i ≠ b }, T.δ j.1 i.1 * T.δ i.1 l.1 +
        ((T.deg j.1).negOnePow : ℤ) • A.d (T.δ j.1 l.1)), ← h]; abel
    have hdv_mem : T.δ j.1 b * v ∈ A.grading (T.deg a - T.deg j.1) := by
      have hm := SetLike.mul_mem_graded (T.δ_mem j.1 b) hv_mem
      have hd : T.deg b - T.deg j.1 + 1 + 0 = T.deg a - T.deg j.1 := by omega
      exact hd ▸ hm
    have hd_prod : ((T.deg j.1).negOnePow : ℤ) • A.d (T.δ j.1 b * v * T.δ a l.1) =
        (((T.deg j.1).negOnePow : ℤ) • A.d (T.δ j.1 b)) * v * T.δ a l.1 +
        T.δ j.1 b * v * (((T.deg a).negOnePow : ℤ) • A.d (T.δ a l.1)) := by
      rw [DGA.leibniz_left A hdv_mem (T.δ a l.1), DGA.leibniz_left A (T.δ_mem j.1 b) v,
        hdv, mul_zero, smul_zero, add_zero, smul_add, smul_mul_assoc, smul_mul_assoc,
        smul_smul, mul_smul_comm, ← Units.val_mul, ← Int.negOnePow_add, add_sub_cancel]
    have h4 : ∑ i : { i : ι // i ≠ a ∧ i ≠ b },
        T.δ j.1 b * v * T.δ a i.1 * (T.δ i.1 b * v * T.δ a l.1) = 0 := by
      have : ∀ i : { i : ι // i ≠ a ∧ i ≠ b },
          T.δ j.1 b * v * T.δ a i.1 * (T.δ i.1 b * v * T.δ a l.1) =
          (T.δ j.1 b * v) * (T.δ a i.1 * T.δ i.1 b) * (v * T.δ a l.1) := fun _ ↦ by
        simp only [mul_assoc]
      simp only [this, ← Finset.sum_mul, ← Finset.mul_sum, hmc_ab, mul_zero, zero_mul]
    have _ := hba
    have _ := hv_l
    have _ := hv_r
    rw [map_sub, smul_sub, hd_prod, hmc_jb, hmc_al]
    simp only [sub_mul, mul_sub, neg_mul, mul_neg, Finset.sum_sub_distrib, Finset.sum_mul,
      Finset.mul_sum]
    have hp1 : T.δ j.1 a * T.δ a b * v * T.δ a l.1 = T.δ j.1 a * T.δ a l.1 := by
      calc _ = T.δ j.1 a * (T.δ a b * v) * T.δ a l.1 := by simp only [mul_assoc]
        _ = T.δ j.1 a * T.f a * T.δ a l.1 := by rw [huv]
        _ = T.δ j.1 a * T.δ a l.1 := by rw [T.δ_right]
    have hp2 : T.δ j.1 b * v * (T.δ a b * T.δ b l.1) = T.δ j.1 b * T.δ b l.1 := by
      calc _ = T.δ j.1 b * (v * T.δ a b) * T.δ b l.1 := by simp only [mul_assoc]
        _ = T.δ j.1 b * T.f b * T.δ b l.1 := by rw [hvu]
        _ = T.δ j.1 b * T.δ b l.1 := by rw [T.δ_right]
    rw [h4, hp1, hp2]
    simp only [mul_assoc]
    have hjl' : (∑ i : { i : ι // i ≠ a ∧ i ≠ b }, T.δ j.1 i.1 * T.δ i.1 l.1) +
        ((T.deg j.1).negOnePow : ℤ) • A.d (T.δ j.1 l.1) =
        -(T.δ j.1 a * T.δ a l.1) - T.δ j.1 b * T.δ b l.1 := hmc_jl
    calc _ = ((∑ i : { i : ι // i ≠ a ∧ i ≠ b }, T.δ j.1 i.1 * T.δ i.1 l.1) +
              ((T.deg j.1).negOnePow : ℤ) • A.d (T.δ j.1 l.1)) +
              (T.δ j.1 a * T.δ a l.1 + T.δ j.1 b * T.δ b l.1) := by abel
      _ = 0 := by rw [hjl']; abel

/-- Gaussian elimination preserves acyclicity (in fact is a strong deformation retract). -/
theorem isAcyclic_gaussian_iff {ι : Type} [Fintype ι] [DecidableEq ι] (T : Data A ι) (a b : ι)
    (hab : a ≠ b) (hdeg : T.deg a = T.deg b + 1)
    (haa : T.δ a a = 0) (hbb : T.δ b b = 0) (hba : T.δ b a = 0) (hdab : A.d (T.δ a b) = 0)
    (v : A.A) (hv_mem : v ∈ A.grading 0) (hdv : A.d v = 0)
    (hv_l : T.f b * v = v) (hv_r : v * T.f a = v)
    (huv : T.δ a b * v = T.f a) (hvu : v * T.δ a b = T.f b) :
    IsAcyclic T ↔ IsAcyclic (gaussian T a b hab hdeg haa hbb hba hdab v hv_mem hdv hv_l hv_r huv hvu) := by
  let T' := gaussian T a b hab hdeg haa hbb hba hdab v hv_mem hdv hv_l hv_r huv hvu
  let ι' := { i : ι // i ≠ a ∧ i ≠ b }
  let s : Finset ι := Finset.univ.filter fun i ↦ i ≠ a ∧ i ≠ b
  have hsplit : ∀ f : ι → A.A, ∑ i : ι, f i = f a + f b + ∑ i : ι', f i.1 := fun f ↦ by
    rw [← Finset.sum_subtype s (fun _ ↦ by simp [s])]
    have hu : Finset.univ = insert a (insert b s) := by
      ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, s,
        true_iff]; tauto
    rw [hu, Finset.sum_insert (by simp [s, hab]), Finset.sum_insert (by simp [s]), add_assoc]
  have hmc_ab : ∑ i : ι', T.δ a i.1 * T.δ i.1 b = 0 := by
    have h := T.mc a b
    rw [hsplit, haa, hbb, zero_mul, mul_zero, add_zero, zero_add, hdab, smul_zero, add_zero] at h
    exact h
  have hmc_al : ∀ l : ι', ((T.deg a).negOnePow : ℤ) • A.d (T.δ a l.1) =
      -(T.δ a b * T.δ b l.1) - ∑ i : ι', T.δ a i.1 * T.δ i.1 l.1 := fun l ↦ by
    have h := T.mc a l.1; rw [hsplit, haa, zero_mul, zero_add] at h
    rw [← sub_zero (((T.deg a).negOnePow : ℤ) • A.d (T.δ a l.1)), ← h]; abel
  have hmc_jb : ∀ j : ι', ((T.deg j.1).negOnePow : ℤ) • A.d (T.δ j.1 b) =
      -(T.δ j.1 a * T.δ a b) - ∑ i : ι', T.δ j.1 i.1 * T.δ i.1 b := fun j ↦ by
    have h := T.mc j.1 b; rw [hsplit, hbb, mul_zero, add_zero] at h
    rw [← sub_zero (((T.deg j.1).negOnePow : ℤ) • A.d (T.δ j.1 b)), ← h]; abel
  have hsgn_ab : sgn T a = -sgn T b := by
    change ((T.deg a).negOnePow : ℤ) = -((T.deg b).negOnePow : ℤ)
    rw [hdeg, Int.negOnePow_add, Int.negOnePow_one, Units.val_mul, Units.val_neg, Units.val_one]; ring
  -- Chain map `p : T → T'`
  let p : (module T).M → (module T').M := fun x ↦
    (⟨fun j ↦ ent T x j.1 - T.δ j.1 b * v * ent T x a, fun j ↦ by
      dsimp only [T', gaussian]; rw [mul_sub, f_ent, ← mul_assoc, ← mul_assoc, T.δ_left]⟩ : sub T')
  have hp_mem : ∀ n x, x ∈ (module T).grading n → p x ∈ (module T').grading n := fun n x hx j ↦ by
    refine Submodule.sub_mem _ (hx j.1) ?_
    have hm := SetLike.mul_mem_graded (SetLike.mul_mem_graded (T.δ_mem j.1 b) hv_mem) (hx a)
    have hd : T.deg b - T.deg j.1 + 1 + 0 + (n - T.deg a) = n - T.deg j.1 := by omega
    exact hd ▸ hm
  have hp_d : ∀ x, (module T').d (p x) = p ((module T).d x) := fun x ↦
    ent_ext T' (funext fun j ↦ by
      rw [ent_d]
      change ∑ i : ι', (T.δ j.1 i.1 - T.δ j.1 b * v * T.δ a i.1) * (ent T x i.1 - T.δ i.1 b * v * ent T x a) +
        sgn T j.1 • A.d (ent T x j.1 - T.δ j.1 b * v * ent T x a) =
        ent T ((module T).d x) j.1 - T.δ j.1 b * v * ent T ((module T).d x) a
      rw [ent_d, ent_d, hsplit, hsplit, haa, zero_mul, zero_add]
      have hdv_mem : T.δ j.1 b * v ∈ A.grading (T.deg a - T.deg j.1) := by
        have hm := SetLike.mul_mem_graded (T.δ_mem j.1 b) hv_mem
        have hd : T.deg b - T.deg j.1 + 1 + 0 = T.deg a - T.deg j.1 := by omega
        exact hd ▸ hm
      have hd1 : sgn T j.1 • A.d (T.δ j.1 b * v * ent T x a) =
          (sgn T j.1 • A.d (T.δ j.1 b)) * v * ent T x a + T.δ j.1 b * v * (sgn T a • A.d (ent T x a)) := by
        rw [DGA.leibniz_left A hdv_mem (ent T x a), DGA.leibniz_left A (T.δ_mem j.1 b) v,
          hdv, mul_zero, smul_zero, add_zero, smul_add, smul_mul_assoc, smul_mul_assoc,
          smul_smul, mul_smul_comm, sgn, sgn, ← Units.val_mul, ← Int.negOnePow_add, add_sub_cancel]
      have h4 : ∑ i : ι', T.δ j.1 b * v * T.δ a i.1 * (T.δ i.1 b * v * ent T x a) = 0 := by
        have : ∀ i : ι', T.δ j.1 b * v * T.δ a i.1 * (T.δ i.1 b * v * ent T x a) =
            (T.δ j.1 b * v) * (T.δ a i.1 * T.δ i.1 b) * (v * ent T x a) := fun _ ↦ by
          simp only [mul_assoc]
        simp only [this, ← Finset.sum_mul, ← Finset.mul_sum, hmc_ab, mul_zero, zero_mul]
      rw [map_sub, smul_sub, hd1]
      change _ = _
      have hjb := hmc_jb j
      rw [show sgn T j.1 • A.d (T.δ j.1 b) = ((T.deg j.1).negOnePow : ℤ) • A.d (T.δ j.1 b) from rfl, hjb]
      simp only [sub_mul, mul_sub, add_mul, mul_add, neg_mul, mul_neg, Finset.sum_sub_distrib,
        Finset.sum_mul, Finset.mul_sum, h4]
      have hp1 : T.δ j.1 a * T.δ a b * v * ent T x a = T.δ j.1 a * ent T x a := by
        calc _ = T.δ j.1 a * (T.δ a b * v) * ent T x a := by simp only [mul_assoc]
          _ = T.δ j.1 a * T.f a * ent T x a := by rw [huv]
          _ = T.δ j.1 a * ent T x a := by rw [T.δ_right]
      have hp2 : T.δ j.1 b * v * (T.δ a b * ent T x b) = T.δ j.1 b * ent T x b := by
        calc _ = T.δ j.1 b * (v * T.δ a b) * ent T x b := by simp only [mul_assoc]
          _ = T.δ j.1 b * T.f b * ent T x b := by rw [hvu]
          _ = T.δ j.1 b * ent T x b := by rw [T.δ_right]
      rw [hp1, hp2]; simp only [mul_assoc]; abel)
  -- Chain map `ιm : T' → T`
  let ιm : (module T').M → (module T).M := fun y ↦
    (⟨fun j ↦ if hj : j = a then 0 else if hjb : j = b then -(v * ∑ i : ι', T.δ a i.1 * ent T' y i)
              else ent T' y ⟨j, hj, hjb⟩, fun j ↦ by
      dsimp only; split_ifs with hj hjb
      · exact mul_zero _
      · subst hjb; rw [mul_neg, ← mul_assoc, hv_l]
      · exact f_ent T' y ⟨j, hj, hjb⟩⟩ : sub T)
  have hι_mem : ∀ n y, y ∈ (module T').grading n → ιm y ∈ (module T).grading n := fun n y hy j ↦ by
    change (if hj : j = a then 0 else if hjb : j = b then _ else _) ∈ _
    split_ifs with hj hjb
    · exact Submodule.zero_mem _
    · subst hjb
      refine Submodule.neg_mem _ ?_
      have hsum_mem : ∑ i : ι', T.δ a i.1 * ent T' y i ∈ A.grading (n - T.deg a + 1) :=
        Submodule.sum_mem _ fun i _ ↦ by
          have hi := SetLike.mul_mem_graded (T.δ_mem a i.1) ((mem_grading_iff T').mp hy i)
          have hd : T.deg i.1 - T.deg a + 1 + (n - T.deg i.1) = n - T.deg a + 1 := by ring
          exact hd ▸ hi
      have hm := SetLike.mul_mem_graded hv_mem hsum_mem
      have hd : 0 + (n - T.deg a + 1) = n - T.deg j := by omega
      exact hd ▸ hm
    · exact hy ⟨j, hj, hjb⟩
  have hι_d : ∀ y, (module T).d (ιm y) = ιm ((module T').d y) := fun y ↦
    ent_ext T (funext fun j ↦ by
      rw [ent_d, hsplit]
      have ha_e : ent T (ιm y) a = 0 := dif_pos rfl
      have hb_e : ent T (ιm y) b = -(v * ∑ i : ι', T.δ a i.1 * ent T' y i) := by
        change (if h : b = a then 0 else if h2 : b = b then _ else _) = _
        rw [dif_neg hab.symm, dif_pos rfl]
      have hi_e : ∀ i : ι', ent T (ιm y) i.1 = ent T' y i := fun i ↦ by
        change (if h : i.1 = a then 0 else if h2 : i.1 = b then _ else _) = _
        rw [dif_neg i.2.1, dif_neg i.2.2]
      by_cases hja : j = a
      · subst hja; rw [ha_e, hb_e, haa, zero_mul, zero_add, map_zero, smul_zero, add_zero]
        simp only [hi_e, mul_neg, ← mul_assoc, huv, Finset.mul_sum, T.δ_left]
        rw [show ent T (ιm ((module T').d y)) j = 0 from dif_pos rfl, neg_add_cancel]
      · by_cases hjb : j = b
        · subst hjb; rw [ha_e, hb_e, hba, hbb, zero_mul, zero_mul, zero_add, zero_add]
          simp only [hi_e, map_neg, map_sum]
          have hdv_s : A.d (v * ∑ i : ι', T.δ a i.1 * ent T' y i) =
              v * ∑ i : ι', A.d (T.δ a i.1 * ent T' y i) := by
            rw [DGA.leibniz_left A hv_mem, hdv, zero_mul, zero_add, Int.negOnePow_zero,
              Units.val_one, one_smul, map_sum]
          rw [hdv_s, smul_neg, ← mul_smul_comm, Finset.smul_sum]
          have hterm : ∀ i : ι', sgn T j • A.d (T.δ a i.1 * ent T' y i) =
              -(sgn T a • A.d (T.δ a i.1)) * ent T' y i + T.δ a i.1 * (sgn T i.1 • A.d (ent T' y i)) :=
            fun i ↦ by
              rw [DGA.leibniz_left A (T.δ_mem a i.1) (ent T' y i), smul_add, ← smul_mul_assoc,
                smul_smul, ← mul_smul_comm]
              have hs1 : sgn T j = -sgn T a := by rw [hsgn_ab, neg_neg]
              have hs2 : sgn T j * ((T.deg i.1 - T.deg a + 1).negOnePow : ℤ) = sgn T i.1 := by
                rw [sgn, sgn, ← Units.val_mul, ← Int.negOnePow_add]
                congr 2; omega
              rw [hs2, hs1, neg_smul]
          simp only [hterm, Finset.sum_add_distrib]
          rw [show ent T (ιm ((module T').d y)) j = -(v * ∑ i : ι', T.δ a i.1 * ent T' ((module T').d y) i) from
            by change (if h : j = a then 0 else if h2 : j = j then _ else _) = _; rw [dite_eq_right hja, dite_eq_left rfl]]
          simp only [ent_d, Finset.mul_sum, mul_add]
          have hda : ∀ i : ι', -(sgn T a • A.d (T.δ a i.1)) =
              T.δ a j * T.δ j i.1 + ∑ l : ι', T.δ a l.1 * T.δ l.1 i.1 := fun i ↦ by
            have := hmc_al i
            rw [show sgn T a • A.d (T.δ a i.1) = ((T.deg a).negOnePow : ℤ) • A.d (T.δ a i.1) from rfl, this]
            abel
          have hδ' : ∀ x l : ι', T'.δ x l = T.δ x.1 l.1 - T.δ x.1 j * v * T.δ a l.1 := fun _ _ ↦ rfl
          simp only [hda, hδ', add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul,
            mul_sub, sub_mul, Finset.sum_sub_distrib]
          have h4 : ∑ i : ι', ∑ l : ι', v * (T.δ a i.1 * (T.δ i.1 j * (v * (T.δ a l.1 * ent T' y l)))) = 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_eq_zero fun l _ ↦ ?_
            have : ∀ i : ι', v * (T.δ a i.1 * (T.δ i.1 j * (v * (T.δ a l.1 * ent T' y l)))) =
                v * (T.δ a i.1 * T.δ i.1 j) * (v * (T.δ a l.1 * ent T' y l)) := fun _ ↦ by
              simp only [mul_assoc]
            simp only [this, ← Finset.sum_mul, ← Finset.mul_sum, hmc_ab, mul_zero, zero_mul]
          have h5 : ∀ i : ι', v * (T.δ a j * T.δ j i.1 * ent T' y i) = T.δ j i.1 * ent T' y i := fun i ↦ by
            calc _ = (v * T.δ a j) * T.δ j i.1 * ent T' y i := by simp only [mul_assoc]
              _ = T.f j * T.δ j i.1 * ent T' y i := by rw [hvu]
              _ = T.δ j i.1 * ent T' y i := by rw [T.δ_left]
          simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc] at h4 h5 ⊢
          have h5' : ∀ i : ι', v * (T.δ a j * (T.δ j i.1 * ent T' y i)) = T.δ j i.1 * ent T' y i := h5
          simp only [h5']
          have hsw : ∑ i : ι', ∑ l : ι', v * (T.δ a l.1 * (T.δ l.1 i.1 * ent T' y i)) =
              ∑ i : ι', ∑ l : ι', v * (T.δ a i.1 * (T.δ i.1 l.1 * ent T' y l)) := Finset.sum_comm
          have h4' : ∑ x : ι', ∑ l : ι', v * (T.δ a x.1 * (T.δ x.1 j * (v * (T.δ a l.1 * ent T' y l)))) = 0 := h4
          have hsgn' : ∀ x : ι', sgn T' x = sgn T x.1 := fun _ ↦ rfl
          simp only [hsgn']
          rw [h4', hsw]; abel
        · rw [ha_e, hb_e, mul_zero, zero_add]
          simp only [hi_e]
          rw [hi_e ⟨j, hja, hjb⟩, show ent T (ιm ((module T').d y)) j = ent T' ((module T').d y) ⟨j, hja, hjb⟩ from
            by change (if h : j = a then 0 else if h2 : j = b then _ else _) = _; rw [dite_eq_right hja, dite_eq_right hjb]]
          rw [ent_d]
          have hδ' : ∀ x l : ι', T'.δ x l = T.δ x.1 l.1 - T.δ x.1 b * v * T.δ a l.1 := fun _ _ ↦ rfl
          have hsgn' : ∀ x : ι', sgn T' x = sgn T x.1 := fun _ ↦ rfl
          simp only [hδ', hsgn', sub_mul, Finset.sum_sub_distrib, mul_neg, Finset.mul_sum, mul_assoc]
          abel)
  constructor
  · intro hT
    refine acyclic_of_exists_d_eq fun m y hy hdy ↦ ?_
    have hι0 : ιm 0 = 0 := ent_ext T (funext fun j ↦ by
      change (if h : j = a then 0 else if h2 : j = b then _ else _) = 0
      split_ifs
      · rfl
      · simp only [show ∀ i : ι', ent T' 0 i = 0 from fun _ ↦ rfl, mul_zero, Finset.sum_const_zero, neg_zero]
      · rfl)
    obtain ⟨x, hx, hdx⟩ := exists_d_eq_of_acyclic hT m (ιm y) (hι_mem _ y hy) (by rw [hι_d, hdy, hι0])
    refine ⟨p x, hp_mem _ x hx, ?_⟩
    rw [hp_d, hdx]
    exact ent_ext T' (funext fun j ↦ by
      change ent T (ιm y) j.1 - T.δ j.1 b * v * ent T (ιm y) a = ent T' y j
      have ha_e : ent T (ιm y) a = 0 := dif_pos rfl
      have hj_e : ent T (ιm y) j.1 = ent T' y j := by
        change (if h : j.1 = a then 0 else if h2 : j.1 = b then _ else _) = _
        rw [dif_neg j.2.1, dif_neg j.2.2]
      rw [ha_e, hj_e, mul_zero, sub_zero])
  · intro hT'
    refine acyclic_of_exists_d_eq fun m x hx hdx ↦ ?_
    obtain ⟨y, hy, hdy⟩ := exists_d_eq_of_acyclic hT' m (p x) (hp_mem _ x hx) (by
      rw [hp_d, hdx]
      exact ent_ext T' (funext fun j ↦ by
        change (0 : A.A) - T.δ j.1 b * v * 0 = 0; rw [mul_zero, sub_zero]))
    let hx_elt : (module T).M :=
      (⟨fun j ↦ if j = b then v * ent T x a else 0, fun j ↦ by
        dsimp only; split_ifs with hjb
        · subst hjb; rw [← mul_assoc, hv_l]
        · exact mul_zero _⟩ : sub T)
    have hh_mem : hx_elt ∈ (module T).grading m := fun j ↦ by
      change (if j = b then v * ent T x a else 0) ∈ _
      split_ifs with hjb
      · subst hjb
        have hm := SetLike.mul_mem_graded hv_mem (hx a)
        have hd : 0 + (m + 1 - T.deg a) = m - T.deg j := by omega
        exact hd ▸ hm
      · exact Submodule.zero_mem _
    refine ⟨ιm y + hx_elt, Submodule.add_mem _ (hι_mem _ y hy) hh_mem, ?_⟩
    rw [map_add, hι_d, hdy]
    have hdxa : sgn T a • A.d (ent T x a) = -(T.δ a b * ent T x b) - ∑ i : ι', T.δ a i.1 * ent T x i.1 := by
      have h := congrArg (fun z ↦ ent T z a) hdx
      rw [ent_d, hsplit, haa, zero_mul, zero_add] at h
      have h0 : ent T 0 a = 0 := rfl
      rw [h0] at h
      rw [← sub_zero (sgn T a • A.d (ent T x a)), ← h]; abel
    refine ent_ext T (funext fun j ↦ ?_)
    rw [ent_add, Pi.add_apply, ent_d, hsplit]
    have ha_h : ent T hx_elt a = 0 := if_neg hab
    have hb_h : ent T hx_elt b = v * ent T x a := if_pos rfl
    have hi_h : ∀ i : ι', ent T hx_elt i.1 = 0 := fun i ↦ if_neg i.2.2
    rw [ha_h, hb_h, mul_zero, zero_add]
    simp only [hi_h, mul_zero, Finset.sum_const_zero, add_zero]
    by_cases hja : j = a
    · subst hja
      have h1 : ent T (ιm (p x)) j = 0 := dif_pos rfl
      rw [h1, zero_add, ha_h, map_zero, smul_zero, add_zero, ← mul_assoc, huv, f_ent]
    · by_cases hjb : j = b
      · subst hjb
        have h1 : ent T (ιm (p x)) j = -(v * ∑ i : ι', T.δ a i.1 * (ent T x i.1 - T.δ i.1 j * v * ent T x a)) := by
          change (if h : j = a then 0 else if h2 : j = j then -(v * ∑ i : ι', T.δ a i.1 * ent T' (p x) i) else _) = _
          rw [dite_eq_right hja, dite_eq_left rfl]; rfl
        have h4 : ∑ i : ι', T.δ a i.1 * (T.δ i.1 j * v * ent T x a) = 0 := by
          have : ∀ i : ι', T.δ a i.1 * (T.δ i.1 j * v * ent T x a) =
              (T.δ a i.1 * T.δ i.1 j) * (v * ent T x a) := fun _ ↦ by simp only [mul_assoc]
          simp only [this, ← Finset.sum_mul, hmc_ab, zero_mul]
        rw [h1, hb_h, hbb, zero_mul, zero_add]
        simp only [mul_sub, Finset.sum_sub_distrib, h4, sub_zero]
        have hdv_x : sgn T j • A.d (v * ent T x a) = -(v * (sgn T a • A.d (ent T x a))) := by
          rw [DGA.leibniz_left A hv_mem, hdv, zero_mul, zero_add, Int.negOnePow_zero,
            Units.val_one, one_smul, ← mul_smul_comm, hsgn_ab, neg_smul, mul_neg, neg_neg]
        rw [hdv_x, hdxa]
        simp only [mul_sub, mul_neg, ← mul_assoc, hvu, f_ent]; abel
      · have h1 : ent T (ιm (p x)) j = ent T x j - T.δ j b * v * ent T x a := by
          change (if h : j = a then 0 else if h2 : j = b then _ else ent T' (p x) ⟨j, h, h2⟩) = _
          rw [dite_eq_right hja, dite_eq_right hjb]; rfl
        have h2 : ent T hx_elt j = 0 := if_neg hjb
        rw [h1, h2, map_zero, smul_zero, add_zero, ← mul_assoc, sub_add_cancel]

end Gaussian

section Split

variable {k : Type} [CommRing k] {A : DifferentialGradedAlgebra.{0, 0} k}

lemma sum_subtype_of_zero {ι M : Type*} [Fintype ι] [AddCommMonoid M] (p : ι → Prop)
    [DecidablePred p] (f : ι → M) (hf : ∀ i, ¬ p i → f i = 0) :
    ∑ i : ι, f i = ∑ i : { i : ι // p i }, f i.1 := by
  let s := Finset.univ.filter p
  have hs : ∑ i : ι, f i = ∑ i ∈ s, f i :=
    (Finset.sum_subset (Finset.subset_univ s) fun i _ hi ↦
      hf i (by simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact hi)).symm
  exact hs.trans (Finset.sum_subtype s (fun _ ↦ by
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]) f)

/-- Sub-twisted-complex on an upward-closed predicate `p : ι → Prop` (`δ j i ≠ 0 → p i → p j`). -/
def subBy {ι : Type} [Fintype ι] (T : Data A ι) (p : ι → Prop) [DecidablePred p]
    (hp : ∀ j i, p i → ¬ p j → T.δ j i = 0) : Data A { i : ι // p i } where
  deg i := T.deg i.1
  f i := T.f i.1
  f_mem i := T.f_mem i.1
  f_idem i := T.f_idem i.1
  f_d i := T.f_d i.1
  δ j i := T.δ j.1 i.1
  δ_mem j i := T.δ_mem j.1 i.1
  δ_left j i := T.δ_left j.1 i.1
  δ_right j i := T.δ_right j.1 i.1
  mc j l := by
    rw [← sum_subtype_of_zero p (fun i ↦ T.δ j.1 i * T.δ i l.1) fun i hi ↦ by
      rw [hp i l.1 l.2 hi, mul_zero]]
    exact T.mc j.1 l.1

/-- Quotient twisted complex on the complement `{ i : ι // ¬ p i }` of an upward-closed `p`. -/
def quotBy {ι : Type} [Fintype ι] (T : Data A ι) (p : ι → Prop) [DecidablePred p]
    (hp : ∀ j i, p i → ¬ p j → T.δ j i = 0) : Data A { i : ι // ¬ p i } where
  deg i := T.deg i.1
  f i := T.f i.1
  f_mem i := T.f_mem i.1
  f_idem i := T.f_idem i.1
  f_d i := T.f_d i.1
  δ j i := T.δ j.1 i.1
  δ_mem j i := T.δ_mem j.1 i.1
  δ_left j i := T.δ_left j.1 i.1
  δ_right j i := T.δ_right j.1 i.1
  mc j l := by
    rw [← sum_subtype_of_zero (fun i ↦ ¬ p i) (fun i ↦ T.δ j.1 i * T.δ i l.1) fun i hi ↦ by
      rw [hp j.1 i (not_not.mp hi) j.2, zero_mul]]
    exact T.mc j.1 l.1

/-- Two-out-of-three (1): if both `subBy` and `quotBy` are acyclic, then `T` is acyclic. -/
theorem isAcyclic_of_split {ι : Type} [Fintype ι] [DecidableEq ι] (T : Data A ι) (p : ι → Prop) [DecidablePred p]
    (hp : ∀ j i, p i → ¬ p j → T.δ j i = 0)
    (hsub : IsAcyclic (subBy T p hp)) (hquot : IsAcyclic (quotBy T p hp)) : IsAcyclic T := by
  let Ts := subBy T p hp; let Tq := quotBy T p hp
  have hsum_q : ∀ (j : ι), ¬ p j → ∀ f : ι → A.A,
      ∑ i : ι, T.δ j i * f i = ∑ i : { i : ι // ¬ p i }, T.δ j i.1 * f i.1 := fun j hj f ↦
    sum_subtype_of_zero (fun i ↦ ¬ p i) (fun i ↦ T.δ j i * f i) fun i hi ↦ by
      rw [hp j i (not_not.mp hi) hj, zero_mul]
  refine acyclic_of_exists_d_eq fun m x hx hdx ↦ ?_
  let xq : (module Tq).M := (⟨fun i ↦ ent T x i.1, fun i ↦ f_ent T x i.1⟩ : sub Tq)
  have hxq : xq ∈ (module Tq).grading (m + 1) := fun i ↦ hx i.1
  have hdxq : (module Tq).d xq = 0 := ent_ext Tq (funext fun j ↦ by
    rw [ent_d]
    have h := congrArg (fun z ↦ ent T z j.1) hdx
    rw [ent_d, hsum_q j.1 j.2] at h; exact h)
  obtain ⟨yq, hyq, hdyq⟩ := exists_d_eq_of_acyclic hquot m xq hxq hdxq
  let yq_ext : (module T).M :=
    (⟨fun i ↦ if hi : p i then 0 else ent Tq yq ⟨i, hi⟩, fun i ↦ by
      dsimp only; split_ifs with hi
      · exact mul_zero _
      · exact f_ent Tq yq ⟨i, hi⟩⟩ : sub T)
  have hyq_ext : yq_ext ∈ (module T).grading m := fun i ↦ by
    change (if hi : p i then 0 else _) ∈ _
    split_ifs with hi
    · exact Submodule.zero_mem _
    · exact hyq ⟨i, hi⟩
  let r : (module T).M := x - (module T).d yq_ext
  have hr_q : ∀ j, ¬ p j → ent T r j = 0 := fun j hj ↦ by
    have h := congrArg (fun z ↦ ent Tq z ⟨j, hj⟩) hdyq
    rw [ent_d] at h
    have hrj : ent T ((module T).d yq_ext) j = ent T x j := by
      rw [ent_d, hsum_q j hj]
      have : ∀ i : { i : ι // ¬ p i }, ent T yq_ext i.1 = ent Tq yq i := fun i ↦ by
        change (if hi : p i.1 then 0 else _) = _; rw [dif_neg i.2]
      have hj' : ent T yq_ext j = ent Tq yq ⟨j, hj⟩ := this ⟨j, hj⟩
      simp only [this, hj']; exact h
    change ent T x j - ent T ((module T).d yq_ext) j = 0
    rw [hrj, sub_self]
  let rs : (module Ts).M := (⟨fun i ↦ ent T r i.1, fun i ↦ f_ent T r i.1⟩ : sub Ts)
  have hrs : rs ∈ (module Ts).grading (m + 1) := fun i ↦
    (Submodule.sub_mem _ hx ((module T).d_mem m _ hyq_ext)) i.1
  have hdrs : (module Ts).d rs = 0 := ent_ext Ts (funext fun j ↦ by
    rw [ent_d]
    have h : ent T ((module T).d r) j.1 = 0 := by
      rw [map_sub, hdx, show (module T).d ((module T).d yq_ext) = 0 from dLin_dLin T yq_ext, sub_self]; rfl
    rw [ent_d] at h
    change ∑ i, Ts.δ j i * ent Ts rs i + sgn Ts j • A.d (ent Ts rs j) = 0
    rw [← h]; congr 1
    exact (sum_subtype_of_zero p (fun i ↦ T.δ j.1 i * ent T r i) fun i hi ↦ by
      rw [hr_q i hi, mul_zero]).symm)
  obtain ⟨ys, hys, hdys⟩ := exists_d_eq_of_acyclic hsub m rs hrs hdrs
  let ys_ext : (module T).M :=
    (⟨fun i ↦ if hi : p i then ent Ts ys ⟨i, hi⟩ else 0, fun i ↦ by
      dsimp only; split_ifs with hi
      · exact f_ent Ts ys ⟨i, hi⟩
      · exact mul_zero _⟩ : sub T)
  have hys_ext : ys_ext ∈ (module T).grading m := fun i ↦ by
    change (if hi : p i then _ else 0) ∈ _
    split_ifs with hi
    · exact hys ⟨i, hi⟩
    · exact Submodule.zero_mem _
  refine ⟨ys_ext + yq_ext, Submodule.add_mem _ hys_ext hyq_ext, ?_⟩
  rw [map_add]
  refine ent_ext T (funext fun j ↦ ?_)
  rw [ent_add, Pi.add_apply]
  by_cases hj : p j
  · have h := congrArg (fun z ↦ ent Ts z ⟨j, hj⟩) hdys
    rw [ent_d] at h
    have hdj : ent T ((module T).d ys_ext) j = ent T r j := by
      rw [ent_d]
      have hsub_s : ∑ i : ι, T.δ j i * ent T ys_ext i =
          ∑ i : { i : ι // p i }, T.δ j i.1 * ent Ts ys i :=
        (sum_subtype_of_zero p (fun i ↦ T.δ j i * ent T ys_ext i) fun i hi ↦ by
          change T.δ j i * (if h : p i then _ else 0) = 0; rw [dite_eq_right hi, mul_zero]).trans
          (Finset.sum_congr rfl fun i _ ↦ by
            change T.δ j i.1 * (if h : p i.1 then _ else 0) = _; rw [dite_eq_left i.2])
      rw [hsub_s, show ent T ys_ext j = ent Ts ys ⟨j, hj⟩ from dif_pos hj]
      exact h
    rw [hdj]; change ent T x j - ent T ((module T).d yq_ext) j + ent T ((module T).d yq_ext) j = ent T x j
    exact sub_add_cancel _ _
  · have hdj : ent T ((module T).d ys_ext) j = 0 := by
      rw [ent_d, hsum_q j hj]
      have : ∀ i : { i : ι // ¬ p i }, ent T ys_ext i.1 = 0 := fun i ↦ dite_eq_right i.2
      simp only [this, mul_zero, Finset.sum_const_zero, zero_add,
        show ent T ys_ext j = 0 from dite_eq_right hj, map_zero, smul_zero]
    rw [hdj, zero_add]
    have := hr_q j hj
    exact (sub_eq_zero.mp this).symm

/-- Two-out-of-three (2): if `T` and `subBy` are acyclic, then `quotBy` is acyclic. -/
theorem isAcyclic_quot_of_split {ι : Type} [Fintype ι] [DecidableEq ι] (T : Data A ι) (p : ι → Prop) [DecidablePred p]
    (hp : ∀ j i, p i → ¬ p j → T.δ j i = 0)
    (hT : IsAcyclic T) (hsub : IsAcyclic (subBy T p hp)) : IsAcyclic (quotBy T p hp) := by
  let Ts := subBy T p hp; let Tq := quotBy T p hp
  have hsum_q : ∀ (j : ι), ¬ p j → ∀ f : ι → A.A,
      ∑ i : ι, T.δ j i * f i = ∑ i : { i : ι // ¬ p i }, T.δ j i.1 * f i.1 := fun j hj f ↦
    sum_subtype_of_zero (fun i ↦ ¬ p i) (fun i ↦ T.δ j i * f i) fun i hi ↦ by
      rw [hp j i (not_not.mp hi) hj, zero_mul]
  refine acyclic_of_exists_d_eq fun m xq hxq hdxq ↦ ?_
  let x_ext : (module T).M :=
    (⟨fun i ↦ if hi : p i then 0 else ent Tq xq ⟨i, hi⟩, fun i ↦ by
      dsimp only; split_ifs with hi; · exact mul_zero _
      · exact f_ent Tq xq ⟨i, hi⟩⟩ : sub T)
  have hx_ext : x_ext ∈ (module T).grading (m + 1) := fun i ↦ by
    change (if hi : p i then 0 else _) ∈ _
    split_ifs with hi; · exact Submodule.zero_mem _
    · exact hxq ⟨i, hi⟩
  have hdx_q : ∀ j, ¬ p j → ent T ((module T).d x_ext) j = 0 := fun j hj ↦ by
    rw [ent_d, hsum_q j hj]
    have : ∀ i : { i : ι // ¬ p i }, ent T x_ext i.1 = ent Tq xq i := fun i ↦ dite_eq_right i.2
    have hj' : ent T x_ext j = ent Tq xq ⟨j, hj⟩ := dite_eq_right hj
    have h := congrArg (fun z ↦ ent Tq z ⟨j, hj⟩) hdxq
    rw [ent_d] at h; simp only [this, hj']; exact h
  let dx_s : (module Ts).M :=
    (⟨fun i ↦ ent T ((module T).d x_ext) i.1, fun i ↦ f_ent T _ i.1⟩ : sub Ts)
  have hdx_s_mem : dx_s ∈ (module Ts).grading ((m + 1) + 1) := fun i ↦
    ((module T).d_mem (m + 1) _ hx_ext) i.1
  have hddx_s : (module Ts).d dx_s = 0 := ent_ext Ts (funext fun j ↦ by
    rw [ent_d]
    have h : ent T ((module T).d ((module T).d x_ext)) j.1 = 0 := by
      rw [show (module T).d ((module T).d x_ext) = 0 from dLin_dLin T x_ext]; rfl
    rw [ent_d] at h
    change ∑ i, Ts.δ j i * ent Ts dx_s i + sgn Ts j • A.d (ent Ts dx_s j) = 0
    rw [← h]; congr 1
    exact (sum_subtype_of_zero p (fun i ↦ T.δ j.1 i * ent T ((module T).d x_ext) i) fun i hi ↦ by
      rw [hdx_q i hi, mul_zero]).symm)
  obtain ⟨zs, hzs, hdzs⟩ := exists_d_eq_of_acyclic hsub (m + 1) dx_s hdx_s_mem hddx_s
  let z_ext : (module T).M :=
    (⟨fun i ↦ if hi : p i then ent Ts zs ⟨i, hi⟩ else 0, fun i ↦ by
      dsimp only; split_ifs with hi; · exact f_ent Ts zs ⟨i, hi⟩
      · exact mul_zero _⟩ : sub T)
  have hz_ext : z_ext ∈ (module T).grading (m + 1) := fun i ↦ by
    change (if hi : p i then _ else 0) ∈ _
    split_ifs with hi; · exact hzs ⟨i, hi⟩
    · exact Submodule.zero_mem _
  have hdz_eq : (module T).d z_ext = (module T).d x_ext := ent_ext T (funext fun j ↦ by
    by_cases hj : p j
    · have h := congrArg (fun z ↦ ent Ts z ⟨j, hj⟩) hdzs
      rw [ent_d] at h; rw [ent_d]
      have hs : ∑ i : ι, T.δ j i * ent T z_ext i = ∑ i : { i : ι // p i }, T.δ j i.1 * ent Ts zs i :=
        (sum_subtype_of_zero p (fun i ↦ T.δ j i * ent T z_ext i) fun i hi ↦ by
          change T.δ j i * (if h : p i then _ else 0) = 0; rw [dite_eq_right hi, mul_zero]).trans
          (Finset.sum_congr rfl fun i _ ↦ by
            change T.δ j i.1 * (if h : p i.1 then _ else 0) = _; rw [dite_eq_left i.2])
      rw [hs, show ent T z_ext j = ent Ts zs ⟨j, hj⟩ from dif_pos hj]; exact h
    · rw [hdx_q j hj, ent_d, hsum_q j hj]
      have : ∀ i : { i : ι // ¬ p i }, ent T z_ext i.1 = 0 := fun i ↦ dite_eq_right i.2
      simp only [this, mul_zero, Finset.sum_const_zero, zero_add,
        show ent T z_ext j = 0 from dite_eq_right hj, map_zero, smul_zero])
  obtain ⟨y, hy, hdy⟩ := exists_d_eq_of_acyclic hT m (x_ext - z_ext)
    (Submodule.sub_mem _ hx_ext hz_ext) (by rw [map_sub, hdz_eq, sub_self])
  let yq : (module Tq).M := (⟨fun i ↦ ent T y i.1, fun i ↦ f_ent T y i.1⟩ : sub Tq)
  refine ⟨yq, fun i ↦ hy i.1, ent_ext Tq (funext fun j ↦ ?_)⟩
  rw [ent_d]
  have h := congrArg (fun z ↦ ent T z j.1) hdy
  rw [ent_d, hsum_q j.1 j.2] at h
  have hr : ent T (x_ext - z_ext) j.1 = ent Tq xq j := by
    change ent T x_ext j.1 - ent T z_ext j.1 = ent Tq xq j
    rw [show ent T x_ext j.1 = ent Tq xq j from dif_neg j.2,
      show ent T z_ext j.1 = 0 from dif_neg j.2, sub_zero]
  exact h.trans hr

/-- Two-out-of-three (3): if `T` and `quotBy` are acyclic, then `subBy` is acyclic. -/
theorem isAcyclic_sub_of_split {ι : Type} [Fintype ι] [DecidableEq ι] (T : Data A ι) (p : ι → Prop) [DecidablePred p]
    (hp : ∀ j i, p i → ¬ p j → T.δ j i = 0)
    (hT : IsAcyclic T) (hquot : IsAcyclic (quotBy T p hp)) : IsAcyclic (subBy T p hp) := by
  let Ts := subBy T p hp; let Tq := quotBy T p hp
  have hsum_q : ∀ (j : ι), ¬ p j → ∀ f : ι → A.A,
      ∑ i : ι, T.δ j i * f i = ∑ i : { i : ι // ¬ p i }, T.δ j i.1 * f i.1 := fun j hj f ↦
    sum_subtype_of_zero (fun i ↦ ¬ p i) (fun i ↦ T.δ j i * f i) fun i hi ↦ by
      rw [hp j i (not_not.mp hi) hj, zero_mul]
  refine acyclic_of_exists_d_eq fun m xs hxs hdxs ↦ ?_
  let x_ext : (module T).M :=
    (⟨fun i ↦ if hi : p i then ent Ts xs ⟨i, hi⟩ else 0, fun i ↦ by
      dsimp only; split_ifs with hi; · exact f_ent Ts xs ⟨i, hi⟩
      · exact mul_zero _⟩ : sub T)
  have hx_ext : x_ext ∈ (module T).grading (m + 1) := fun i ↦ by
    change (if hi : p i then _ else 0) ∈ _
    split_ifs with hi; · exact hxs ⟨i, hi⟩
    · exact Submodule.zero_mem _
  have hdx_ext : (module T).d x_ext = 0 := ent_ext T (funext fun j ↦ by
    by_cases hj : p j
    · have h := congrArg (fun z ↦ ent Ts z ⟨j, hj⟩) hdxs
      rw [ent_d] at h; rw [ent_d]
      have hs : ∑ i : ι, T.δ j i * ent T x_ext i = ∑ i : { i : ι // p i }, T.δ j i.1 * ent Ts xs i :=
        (sum_subtype_of_zero p (fun i ↦ T.δ j i * ent T x_ext i) fun i hi ↦ by
          change T.δ j i * (if h : p i then _ else 0) = 0; rw [dite_eq_right hi, mul_zero]).trans
          (Finset.sum_congr rfl fun i _ ↦ by
            change T.δ j i.1 * (if h : p i.1 then _ else 0) = _; rw [dite_eq_left i.2])
      rw [hs, show ent T x_ext j = ent Ts xs ⟨j, hj⟩ from dif_pos hj]; exact h
    · rw [ent_d, hsum_q j hj]
      have : ∀ i : { i : ι // ¬ p i }, ent T x_ext i.1 = 0 := fun i ↦ dite_eq_right i.2
      simp only [this, mul_zero, Finset.sum_const_zero, zero_add,
        show ent T x_ext j = 0 from dite_eq_right hj, map_zero, smul_zero]; rfl)
  obtain ⟨y, hy, hdy⟩ := exists_d_eq_of_acyclic hT m x_ext hx_ext hdx_ext
  let yq : (module Tq).M := (⟨fun i ↦ ent T y i.1, fun i ↦ f_ent T y i.1⟩ : sub Tq)
  have hyq : yq ∈ (module Tq).grading ((m - 1) + 1) := by rw [sub_add_cancel]; exact fun i ↦ hy i.1
  have hdyq : (module Tq).d yq = 0 := ent_ext Tq (funext fun j ↦ by
    rw [ent_d]
    have h := congrArg (fun z ↦ ent T z j.1) hdy
    rw [ent_d, hsum_q j.1 j.2, show ent T x_ext j.1 = 0 from dif_neg j.2] at h; exact h)
  obtain ⟨wq, hwq, hdwq⟩ := exists_d_eq_of_acyclic hquot (m - 1) yq hyq hdyq
  let w_ext : (module T).M :=
    (⟨fun i ↦ if hi : p i then 0 else ent Tq wq ⟨i, hi⟩, fun i ↦ by
      dsimp only; split_ifs with hi; · exact mul_zero _
      · exact f_ent Tq wq ⟨i, hi⟩⟩ : sub T)
  have hw_ext : w_ext ∈ (module T).grading (m - 1) := fun i ↦ by
    change (if hi : p i then 0 else _) ∈ _
    split_ifs with hi; · exact Submodule.zero_mem _
    · exact hwq ⟨i, hi⟩
  let u : (module T).M := y - (module T).d w_ext
  have hu_mem : u ∈ (module T).grading m :=
    Submodule.sub_mem _ hy (by have := (module T).d_mem (m - 1) _ hw_ext; rwa [sub_add_cancel] at this)
  have hu_q : ∀ j, ¬ p j → ent T u j = 0 := fun j hj ↦ by
    have h := congrArg (fun z ↦ ent Tq z ⟨j, hj⟩) hdwq
    rw [ent_d] at h
    have hdwj : ent T ((module T).d w_ext) j = ent T y j := by
      rw [ent_d, hsum_q j hj]
      have : ∀ i : { i : ι // ¬ p i }, ent T w_ext i.1 = ent Tq wq i := fun i ↦ dite_eq_right i.2
      have hj' : ent T w_ext j = ent Tq wq ⟨j, hj⟩ := dite_eq_right hj
      simp only [this, hj']; exact h
    change ent T y j - ent T ((module T).d w_ext) j = 0; rw [hdwj, sub_self]
  let us : (module Ts).M := (⟨fun i ↦ ent T u i.1, fun i ↦ f_ent T u i.1⟩ : sub Ts)
  refine ⟨us, fun i ↦ hu_mem i.1, ent_ext Ts (funext fun j ↦ ?_)⟩
  rw [ent_d]
  have h : ent T ((module T).d u) j.1 = ent Ts xs j := by
    rw [map_sub, hdy, show (module T).d ((module T).d w_ext) = 0 from dLin_dLin T w_ext, sub_zero]
    exact dif_pos j.2
  rw [ent_d] at h; rw [← h]; congr 1
  exact (sum_subtype_of_zero p (fun i ↦ T.δ j.1 i * ent T u i) fun i hi ↦ by
    rw [hu_q i hi, mul_zero]).symm

end Split

end IntegralARC.Kernel.TwistCol
