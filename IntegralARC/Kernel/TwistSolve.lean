/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Kernel.DrinfeldTwisted
public import IntegralARC.Kernel.TwistColOps

/-!
# Solving rectangular systems against an acyclic twisted complex

An acyclic, strictly weighted finite twisted complex `N` over `V` has a contraction `h` in its
endomorphism algebra (`exists_contraction`). Its entries (`Contr`) can be pushed along any
multiplicative DG map `V → E`, unital or not. Every cocycle matrix over `E` with one side indexed
by `N` is then a boundary:

* `Contr.exists_row_primitive`: matrices with rows in a twisted complex `T` over `E` and columns in `N`;
* `Contr.exists_col_primitive`: matrices with rows in `N` and columns in `T`.
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel.TwistCol

open CategoryTheory DifferentialGraded DifferentialGradedModule MulOpposite
  TauCeti TauCeti.PathAlgebra IntegralARC.Lift IntegralARC.WindowLift
open scoped BigOperators

variable {k : Type} [CommRing k] {V E : DifferentialGradedAlgebra.{0, 0} k}
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

/-- The identity of an acyclic weighted twisted complex is a boundary. -/
theorem exists_contraction (N : Data V ι) (w : ι → ℕ) (hw : ∀ j i, N.δ j i ≠ 0 → w j < w i)
    (hN : IsAcyclic N) : ∃ h : TwistEnd.Mat N, h ∈ TwistEnd.gr N (-1) ∧ TwistEnd.dLin N h = 1 := by
  let M := module N
  have hkp := leftOrthogonal N w hw
  have hhom0 : Homotopic (𝟙 M) 0 := (General.leftOrthogonal_acyclic_iff M).mp hkp M hN (𝟙 M)
  obtain ⟨h, hdeg, hrel⟩ := (General.isNullHomotopic_iff_homotopic_zero (𝟙 M)).mpr hhom0
  let H : TwistEnd.Mat N := ⟨Matrix.of fun j i ↦ ent N (h (gen N i)) j, fun j i ↦ by
    refine ⟨f_ent N _ j, ?_⟩
    have hsm := h.map_smul (op (N.f i)) (gen N i)
    have hgf : op (N.f i) • gen N i = gen N i := (basis N).gen_f i
    rw [hgf] at hsm
    exact (congrArg (fun z ↦ ent N z j) hsm).symm⟩
  have hH : H ∈ TwistEnd.gr N (-1) := fun j i ↦ by
    have hm := hdeg _ _ ((basis N).gen_mem i) j
    have hd : N.deg i - 1 - N.deg j = -1 + N.deg i - N.deg j := by ring
    exact hd ▸ hm
  have hHv : ∀ x : M.M, TwistEnd.mulVec N H x = h x := fun x ↦ by
    have hx : h x = ∑ i, op (ent N x i) • h (gen N i) := by
      conv_lhs => rw [← (basis N).expand x]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ h.map_smul _ _
    refine ent_ext N (funext fun j ↦ ?_)
    rw [hx, ent_sum, Finset.sum_apply]
    rfl
  refine ⟨H, hH, TwistEnd.ext_mulVec N fun x ↦ ?_⟩
  rw [TwistEnd.mulVec_d N hH, hHv, hHv]
  have h1 : TwistEnd.mulVec N 1 x = x := ent_ext N (funext fun j ↦ by
    rw [TwistEnd.ent_mulVec, Finset.sum_eq_single j]
    · exact (congrArg (· * _) (Matrix.diagonal_apply_eq N.f j)).trans (f_ent N x j)
    · intro i _ hi
      exact (congrArg (· * _) (Matrix.diagonal_apply_ne N.f (Ne.symm hi))).trans (zero_mul _)
    · simp)
  rw [h1, Int.negOnePow_neg, Int.negOnePow_one, Units.val_neg, Units.val_one, neg_smul, one_smul,
    sub_neg_eq_add]
  exact (hrel x).symm

/-- A contraction of a finite twisted complex, as elements of one DG algebra. -/
structure Contr (E : DifferentialGradedAlgebra.{0, 0} k) (ι : Type) [Fintype ι] [DecidableEq ι] where
  deg : ι → ℤ
  f : ι → E.A
  δ : ι → ι → E.A
  H : ι → ι → E.A
  H_mem : ∀ a b, H a b ∈ E.grading (-1 + deg b - deg a)
  H_left : ∀ a b, f a * H a b = H a b
  H_right : ∀ a b, H a b * f b = H a b
  H_d : ∀ a b, (∑ c, δ a c * H c b) + ((deg a).negOnePow : ℤ) • E.d (H a b) + ∑ c, H a c * δ c b =
    if a = b then f a else 0

/-- Transport a contraction along an additive multiplicative map commuting with `d`; the map need
not preserve `1`. -/
def Contr.map (C : Contr V ι) (φ : V.A →+ E.A) (hmul : ∀ x y, φ (x * y) = φ x * φ y)
    (hd : ∀ {n : ℤ} {x}, x ∈ V.grading n → E.d (φ x) = φ (V.d x))
    (hgr : ∀ {n : ℤ} {x}, x ∈ V.grading n → φ x ∈ E.grading n) : Contr E ι where
  deg := C.deg
  f i := φ (C.f i)
  δ j i := φ (C.δ j i)
  H j i := φ (C.H j i)
  H_mem a b := hgr (C.H_mem a b)
  H_left a b := by rw [← hmul, C.H_left]
  H_right a b := by rw [← hmul, C.H_right]
  H_d a b := by
    have h := congrArg φ (C.H_d a b)
    rw [map_add, map_add, map_sum, map_sum, map_zsmul, ← hd (C.H_mem a b)] at h
    simp only [hmul] at h
    refine h.trans ?_
    split_ifs
    · rfl
    · exact map_zero φ

/-- An acyclic weighted twisted complex has a contraction. -/
theorem exists_contr (N : Data V ι) (w : ι → ℕ)
    (hw : ∀ j i, N.δ j i ≠ 0 → w j < w i) (hN : IsAcyclic N) :
    ∃ C : Contr V ι, C.deg = N.deg ∧ C.f = N.f ∧ C.δ = N.δ := by
  obtain ⟨h, hm, hd⟩ := exists_contraction N w hw hN
  refine ⟨{ deg := N.deg, f := N.f, δ := N.δ, H := fun a b ↦ TwistEnd.val N h a b
            H_mem := hm
            H_left := fun a b ↦ (h.cut a b).1
            H_right := fun a b ↦ (h.cut a b).2
            H_d := fun a b ↦ ?_ }, rfl, rfl, rfl⟩
  have h1 := congrArg (fun M ↦ TwistEnd.val N M a b) hd
  rw [TwistEnd.val_dLin_homog N hm, Int.negOnePow_neg, Int.negOnePow_one, Units.val_neg,
    Units.val_one, neg_smul, one_smul, sub_neg_eq_add] at h1
  refine h1.trans ?_
  by_cases hab : a = b
  · subst hab
    rw [ite_eq_left rfl]
    exact Matrix.diagonal_apply_eq N.f a
  · rw [ite_eq_right hab]
    exact Matrix.diagonal_apply_ne N.f hab

private lemma sq_smul {M : Type*} [AddCommGroup M] (m : ℤ) (x : M) :
    (m.negOnePow : ℤ) • ((m.negOnePow : ℤ) • x) = x := by
  rw [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_zsmul]

/-- **Row systems.** A cocycle of degree `n` with rows in `T` and columns in the acyclic `N` is
the boundary of a matrix of degree `n - 1`. Left cuts of rows are preserved. -/
theorem Contr.exists_row_primitive (N : Contr E ι) (tdeg : κ → ℤ) (tδ : κ → κ → E.A) {n : ℤ} (x : κ → ι → E.A)
    (hxM : ∀ j i, x j i ∈ E.grading (n + N.deg i - tdeg j))
    (hxR : ∀ j i, x j i * N.f i = x j i)
    (hdx : ∀ j l, (∑ i, tδ j i * x i l) + ((tdeg j).negOnePow : ℤ) • E.d (x j l) =
      (n.negOnePow : ℤ) • ∑ i, x j i * N.δ i l) :
    ∃ y : κ → ι → E.A,
      (∀ j i, y j i ∈ E.grading (n - 1 + N.deg i - tdeg j)) ∧
      (∀ j i, y j i * N.f i = y j i) ∧
      (∀ j e, (∀ i, e * x j i = x j i) → ∀ i, e * y j i = y j i) ∧
      ∀ j l, (∑ i, tδ j i * y i l) + ((tdeg j).negOnePow : ℤ) • E.d (y j l) +
        (n.negOnePow : ℤ) • ∑ i, y j i * N.δ i l = x j l := by
  let H := N.H
  have hM := N.H_mem
  have hL := N.H_left
  have hR := N.H_right
  have hH := N.H_d
  refine ⟨fun j b ↦ (n.negOnePow : ℤ) • ∑ a, x j a * H a b, fun j b ↦ ?_, fun j b ↦ ?_,
    fun j e he b ↦ ?_, fun j b ↦ ?_⟩
  · refine zsmul_mem (Submodule.sum_mem _ fun a _ ↦ ?_) _
    have hd : n + N.deg a - tdeg j + (-1 + N.deg b - N.deg a) = n - 1 + N.deg b - tdeg j := by ring
    exact hd ▸ SetLike.mul_mem_graded (hxM j a) (hM a b)
  · rw [smul_mul_assoc, Finset.sum_mul]
    exact congrArg _ (Finset.sum_congr rfl fun a _ ↦ by rw [mul_assoc, hR])
  · rw [mul_smul_comm, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun a _ ↦ by rw [← mul_assoc, he])
  · have hs : ∀ a, ((tdeg j).negOnePow : ℤ) * ((n + N.deg a - tdeg j).negOnePow : ℤ) =
        (n.negOnePow : ℤ) * ((N.deg a).negOnePow : ℤ) := fun a ↦ by
      rw [← Units.val_mul, ← Units.val_mul, ← Int.negOnePow_add, ← Int.negOnePow_add]
      congr 2; ring
    have h1 : (∑ i, tδ j i * ((n.negOnePow : ℤ) • ∑ a, x i a * H a b)) =
        (n.negOnePow : ℤ) • ∑ a, (∑ i, tδ j i * x i a) * H a b := by
      simp only [mul_smul_comm, ← Finset.smul_sum, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
    have h2 : ((tdeg j).negOnePow : ℤ) • E.d ((n.negOnePow : ℤ) • ∑ a, x j a * H a b) =
        (n.negOnePow : ℤ) • (∑ a, (((tdeg j).negOnePow : ℤ) • E.d (x j a)) * H a b) +
          ∑ a, x j a * (((N.deg a).negOnePow : ℤ) • E.d (H a b)) := by
      rw [map_zsmul, smul_comm, map_sum, Finset.smul_sum]
      have : ∀ a, ((tdeg j).negOnePow : ℤ) • E.d (x j a * H a b) =
          (((tdeg j).negOnePow : ℤ) • E.d (x j a)) * H a b +
            (n.negOnePow : ℤ) • (x j a * (((N.deg a).negOnePow : ℤ) • E.d (H a b))) := fun a ↦ by
        rw [DGA.leibniz_left E (hxM j a), smul_add, smul_mul_assoc, smul_smul, hs, mul_smul,
          mul_smul_comm]
      rw [Finset.sum_congr rfl fun a _ ↦ this a, Finset.sum_add_distrib, smul_add,
        ← Finset.smul_sum, sq_smul]
    have h3 : (n.negOnePow : ℤ) • ∑ i, ((n.negOnePow : ℤ) • ∑ a, x j a * H a i) *
        N.δ i b = ∑ a, x j a * ∑ c, H a c * N.δ c b := by
      simp only [smul_mul_assoc, ← Finset.smul_sum, sq_smul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
    have h4 : (n.negOnePow : ℤ) • (∑ a, (∑ i, tδ j i * x i a) * H a b) +
        (n.negOnePow : ℤ) • (∑ a, (((tdeg j).negOnePow : ℤ) • E.d (x j a)) * H a b) =
        ∑ a, x j a * ∑ c, N.δ a c * H c b := by
      rw [← smul_add, ← Finset.sum_add_distrib,
        Finset.sum_congr rfl fun a _ ↦ by rw [← add_mul, hdx j a, smul_mul_assoc],
        ← Finset.smul_sum, sq_smul]
      simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
    rw [h1, h2, h3, ← add_assoc, h4, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      Finset.sum_congr rfl fun a _ ↦ by rw [← mul_add, ← mul_add, hH a b]]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hxR]

/-- The explicit solution of a column system. -/
def Contr.colPrim (N : Contr E ι) (x : ι → κ → E.A) (j : ι) (l : κ) : E.A := ∑ a, N.H j a * x a l

omit [Fintype κ] in
lemma Contr.colPrim_mem_subalgebra (N : Contr E ι) (x : ι → κ → E.A) (K : Subalgebra k E.A)
    (hH : ∀ a b, N.H a b ∈ K) (hx : ∀ a b, x a b ∈ K) (j : ι) (l : κ) : N.colPrim x j l ∈ K :=
  K.sum_mem fun a _ ↦ K.mul_mem (hH j a) (hx a l)

/-- **Column systems.** A cocycle of degree `n` with rows in the acyclic `N` and columns in `T` is
the boundary of a matrix of degree `n - 1`. Right cuts of columns are preserved. -/
theorem Contr.colPrim_spec (N : Contr E ι) (tdeg : κ → ℤ) (tδ : κ → κ → E.A) {n : ℤ} (x : ι → κ → E.A)
    (hxM : ∀ j i, x j i ∈ E.grading (n + tdeg i - N.deg j))
    (hxL : ∀ j i, N.f j * x j i = x j i)
    (hdx : ∀ j l, (∑ i, N.δ j i * x i l) +
      ((N.deg j).negOnePow : ℤ) • E.d (x j l) = (n.negOnePow : ℤ) • ∑ i, x j i * tδ i l) :
      (∀ j i, N.colPrim x j i ∈ E.grading (n - 1 + tdeg i - N.deg j)) ∧
      (∀ j i, N.f j * N.colPrim x j i = N.colPrim x j i) ∧
      (∀ i e, (∀ j, x j i * e = x j i) → ∀ j, N.colPrim x j i * e = N.colPrim x j i) ∧
      ∀ j l, (∑ i, N.δ j i * N.colPrim x i l) + ((N.deg j).negOnePow : ℤ) • E.d (N.colPrim x j l) +
        (n.negOnePow : ℤ) • ∑ i, N.colPrim x j i * tδ i l = x j l := by
  dsimp only [Contr.colPrim]
  let H := N.H
  have hM := N.H_mem
  have hL := N.H_left
  have hR := N.H_right
  have hH := N.H_d
  refine ⟨fun j l ↦ ?_, fun j l ↦ ?_, fun l e he j ↦ ?_,
    fun j l ↦ ?_⟩
  · refine Submodule.sum_mem _ fun a _ ↦ ?_
    have hd : -1 + N.deg a - N.deg j + (n + tdeg l - N.deg a) = n - 1 + tdeg l - N.deg j := by ring
    exact hd ▸ SetLike.mul_mem_graded (hM j a) (hxM a l)
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [← mul_assoc, hL]
  · rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [mul_assoc, he]
  · have hs : ∀ a, ((N.deg j).negOnePow : ℤ) * ((-1 + N.deg a - N.deg j).negOnePow : ℤ) =
        -((N.deg a).negOnePow : ℤ) := fun a ↦ by
      rw [← Units.val_mul, ← Int.negOnePow_add,
        show N.deg j + (-1 + N.deg a - N.deg j) = N.deg a - 1 by ring, Int.negOnePow_sub,
        Int.negOnePow_one, mul_neg_one, Units.val_neg]
    have h1 : (∑ i, N.δ j i * ∑ a, H i a * x a l) =
        ∑ a, (∑ i, N.δ j i * H i a) * x a l := by
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
    have h2 : ((N.deg j).negOnePow : ℤ) • E.d (∑ a, H j a * x a l) =
        (∑ a, (((N.deg j).negOnePow : ℤ) • E.d (H j a)) * x a l) -
          ∑ a, H j a * (((N.deg a).negOnePow : ℤ) • E.d (x a l)) := by
      rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [DGA.leibniz_left E (hM j a), smul_add, smul_mul_assoc, smul_smul, hs, neg_smul,
        mul_smul_comm, sub_eq_add_neg]
    have h3 : (n.negOnePow : ℤ) • ∑ i, (∑ a, H j a * x a i) * tδ i l =
        ∑ a, H j a * ((n.negOnePow : ℤ) • ∑ i, x a i * tδ i l) := by
      simp only [mul_smul_comm, ← Finset.smul_sum, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
    have h4 : (∑ a, H j a * ((n.negOnePow : ℤ) • ∑ i, x a i * tδ i l)) -
        (∑ a, H j a * (((N.deg a).negOnePow : ℤ) • E.d (x a l))) =
        ∑ a, (∑ c, H j c * N.δ c a) * x a l := by
      rw [← Finset.sum_sub_distrib]
      simp only [← mul_sub, ← hdx, add_sub_cancel_right, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
    have h5 : ∀ p q r s : E.A, p + (q - r) + s = p + q + (s - r) := fun p q r s ↦ by abel
    rw [h1, h2, h3, h5, h4, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      Finset.sum_congr rfl fun a _ ↦ by rw [← add_mul, ← add_mul, hH j a]]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, hxL]

/-- **Column systems,** existential form. A cocycle of degree `n` with rows in the acyclic `N` and columns in `T` is
the boundary of a matrix of degree `n - 1`. Right cuts of columns are preserved. -/
theorem Contr.exists_col_primitive (N : Contr E ι) (tdeg : κ → ℤ) (tδ : κ → κ → E.A) {n : ℤ} (x : ι → κ → E.A)
    (hxM : ∀ j i, x j i ∈ E.grading (n + tdeg i - N.deg j))
    (hxL : ∀ j i, N.f j * x j i = x j i)
    (hdx : ∀ j l, (∑ i, N.δ j i * x i l) +
      ((N.deg j).negOnePow : ℤ) • E.d (x j l) = (n.negOnePow : ℤ) • ∑ i, x j i * tδ i l) :
    ∃ y : ι → κ → E.A,
      (∀ j i, y j i ∈ E.grading (n - 1 + tdeg i - N.deg j)) ∧
      (∀ j i, N.f j * y j i = y j i) ∧
      (∀ i e, (∀ j, x j i * e = x j i) → ∀ j, y j i * e = y j i) ∧
      ∀ j l, (∑ i, N.δ j i * y i l) + ((N.deg j).negOnePow : ℤ) • E.d (y j l) +
        (n.negOnePow : ℤ) • ∑ i, y j i * tδ i l = x j l :=
  ⟨N.colPrim x, N.colPrim_spec tdeg tδ x hxM hxL hdx⟩

end IntegralARC.Kernel.TwistCol
