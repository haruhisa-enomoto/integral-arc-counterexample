module

public import StacksFrontier.Algebra.DifferentialGraded.Endomorphism.BimoduleOfTensor

/-! # Pure tensors in the enveloping algebra

For a DG algebra `R` write `Rᵉ = Rᵒᵖ ⊗ R` (`tensorAlgebra R R`) and `pt r s` for the pure tensor
of `r` (read in the graded opposite) and `s`. On homogeneous elements

* `pt r s ∈ Rᵉ` has degree `|r| + |s|` (`pt_mem`),
* `pt r s * pt r' s' = (-1)^(|s| |r'| + |r| |r'|) pt (r' r) (s s')` (`pt_mul`),
* `d (pt r s) = pt (d r) s + (-1)^|r| pt r (d s)` (`pt_d`),

and the pure tensors span `Rᵉ` (`induction_pt`). A right `Rᵉ`-module is a right `R`-module through
`b ↦ pt 1 b` (`includeRight_eq`).
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel.Env

open DifferentialGraded DifferentialGradedAlgebra DifferentialGraded.Bimodule MulOpposite
open scoped TensorProduct GradedTensorProduct

variable {k : Type} [CommRing k] (R : DifferentialGradedAlgebra.{0, 0} k)

/-- The enveloping algebra `Rᵒᵖ ⊗ R`. -/
abbrev E : DifferentialGradedAlgebra.{0, 0} k := tensorAlgebra R R

/-- An element of `R` read in its graded opposite. -/
def lo : R.A ≃ₗ[k] (oppAlgebra R).A := (opposite k R).equiv.symm

theorem equiv_lo (r : R.A) : (opposite k R).equiv (lo R r) = r :=
  (opposite k R).equiv.apply_symm_apply r

theorem lo_mem {p : ℤ} {r : R.A} (hr : r ∈ R.grading p) : lo R r ∈ (oppAlgebra R).grading p :=
  ((opposite k R).mem_grading_iff p _).mpr (by rw [equiv_lo]; exact hr)

theorem lo_one : lo R 1 = 1 := by
  apply (opposite k R).equiv.injective
  rw [equiv_lo, (opposite k R).map_one]

theorem lo_d (r : R.A) : (oppAlgebra R).d (lo R r) = lo R (R.d r) := by
  apply (opposite k R).equiv.injective
  rw [(opposite k R).map_d, equiv_lo, equiv_lo]

theorem lo_mul {p p' : ℤ} {r r' : R.A} (hr : r ∈ R.grading p) (hr' : r' ∈ R.grading p') :
    lo R r * lo R r' = (p * p').negOnePow • lo R (r' * r) := by
  apply (opposite k R).equiv.injective
  rw [(opposite k R).map_mul_of_mem p p' _ _ (lo_mem R hr) (lo_mem R hr'), equiv_lo, equiv_lo,
    Units.smul_def, Units.smul_def, map_zsmul, equiv_lo]

/-- The pure tensors, as a bilinear map. -/
def ptL : R.A →ₗ[k] R.A →ₗ[k] (E R).A :=
  ((TensorProduct.mk k (oppAlgebra R).A R.A).compl₁₂ (lo R).toLinearMap LinearMap.id).compr₂
    (GradedTensorProduct.of k (oppAlgebra R).grading R.grading).toLinearMap

/-- The pure tensor `r ⊗ s` of `Rᵉ`. -/
def pt (r s : R.A) : (E R).A := ptL R r s

theorem pt_def (r s : R.A) :
    pt R r s = (lo R r ᵍ⊗ₜ[k] s : (oppAlgebra R).grading ᵍ⊗[k] R.grading) := rfl

theorem pt_add_left (r r' s : R.A) : pt R (r + r') s = pt R r s + pt R r' s := by
  simp only [pt, map_add, LinearMap.add_apply]

theorem pt_add_right (r s s' : R.A) : pt R r (s + s') = pt R r s + pt R r s' := by
  simp only [pt, map_add]

theorem pt_zero_left (s : R.A) : pt R 0 s = 0 := by simp only [pt, map_zero, LinearMap.zero_apply]

theorem pt_zero_right (r : R.A) : pt R r 0 = 0 := by simp only [pt, map_zero]

theorem pt_smul_left (c : k) (r s : R.A) : pt R (c • r) s = c • pt R r s := by
  simp only [pt, map_smul, LinearMap.smul_apply]

theorem pt_smul_right (c : k) (r s : R.A) : pt R r (c • s) = c • pt R r s := by
  simp only [pt, map_smul]

theorem pt_zsmul_left (c : ℤ) (r s : R.A) : pt R (c • r) s = c • pt R r s := by
  simp only [pt, map_zsmul, LinearMap.smul_apply]

theorem pt_zsmul_right (c : ℤ) (r s : R.A) : pt R r (c • s) = c • pt R r s := by
  simp only [pt, map_zsmul]

theorem pt_sum_left {ι : Type*} (t : Finset ι) (r : ι → R.A) (s : R.A) :
    pt R (∑ i ∈ t, r i) s = ∑ i ∈ t, pt R (r i) s := by
  simp only [pt, map_sum, LinearMap.sum_apply]

theorem pt_sum_right {ι : Type*} (t : Finset ι) (r : R.A) (s : ι → R.A) :
    pt R r (∑ i ∈ t, s i) = ∑ i ∈ t, pt R r (s i) := by
  simp only [pt, map_sum]

theorem pt_mem {p q : ℤ} {r s : R.A} (hr : r ∈ R.grading p) (hs : s ∈ R.grading q) :
    pt R r s ∈ (E R).grading (p + q) :=
  tmul_mem_grading (oppAlgebra R) R p q (lo R r) s (lo_mem R hr) hs

theorem pt_one_one : pt R 1 1 = 1 := by
  rw [pt_def, lo_one]
  rfl

/-- **The product of pure tensors.** -/
theorem pt_mul {p q p' q' : ℤ} {r s r' s' : R.A} (hr : r ∈ R.grading p) (hs : s ∈ R.grading q)
    (hr' : r' ∈ R.grading p') (hs' : s' ∈ R.grading q') :
    pt R r s * pt R r' s' = (q * p' + p * p').negOnePow • pt R (r' * r) (s * s') := by
  have h := tmul_mul (oppAlgebra R) R p q p' q' ⟨lo R r, lo_mem R hr⟩ ⟨s, hs⟩
    ⟨lo R r', lo_mem R hr'⟩ ⟨s', hs'⟩
  change pt R r s * pt R r' s' = (q * p').negOnePow • ((lo R r * lo R r') ᵍ⊗ₜ[k] (s * s') :
    (oppAlgebra R).grading ᵍ⊗[k] R.grading) at h
  rw [h, lo_mul R hr hr', units_smul_tmul_left, smul_smul, Int.negOnePow_add]
  rfl

theorem pt_mul_of_left_zero {q p' q' : ℤ} {r s r' s' : R.A} (hr : r ∈ R.grading 0)
    (hs : s ∈ R.grading q) (hr' : r' ∈ R.grading p') (hs' : s' ∈ R.grading q') :
    pt R r s * pt R r' s' = (q * p').negOnePow • pt R (r' * r) (s * s') := by
  rw [pt_mul R hr hs hr' hs', zero_mul, add_zero]

/-- Multiplying by `pt e e'` with `e, e'` of degree zero, on arbitrary pure tensors. -/
theorem pt_mul_of_zero {e e' : R.A} (he : e ∈ R.grading 0) (he' : e' ∈ R.grading 0)
    (r s : R.A) : pt R e e' * pt R r s = pt R (r * e) (e' * s) := by
  induction r using DirectSum.Decomposition.inductionOn R.grading with
  | zero => rw [pt_zero_left, mul_zero, zero_mul, pt_zero_left]
  | add r r' hr hr' => rw [pt_add_left, mul_add, hr, hr', add_mul, pt_add_left]
  | @homogeneous p r =>
  induction s using DirectSum.Decomposition.inductionOn R.grading with
  | zero => rw [pt_zero_right, mul_zero, mul_zero, pt_zero_right]
  | add s s' hs hs' => rw [pt_add_right, mul_add, hs, hs', mul_add, pt_add_right]
  | @homogeneous q s =>
    rw [pt_mul R he he' r.2 s.2]
    simp

/-- Multiplying on the right by `pt 1 s'`. -/
theorem pt_mul_pt_one (r s s' : R.A) : pt R r s * pt R 1 s' = pt R r (s * s') := by
  induction r using DirectSum.Decomposition.inductionOn R.grading with
  | zero => rw [pt_zero_left, zero_mul, pt_zero_left]
  | add r r' hr hr' => rw [pt_add_left, add_mul, hr, hr', pt_add_left]
  | @homogeneous p r =>
  induction s using DirectSum.Decomposition.inductionOn R.grading with
  | zero => rw [pt_zero_right, zero_mul, zero_mul, pt_zero_right]
  | add s s'' hs hs' => rw [pt_add_right, add_mul, hs, hs', add_mul, pt_add_right]
  | @homogeneous q s =>
  induction s' using DirectSum.Decomposition.inductionOn R.grading with
  | zero => rw [pt_zero_right, mul_zero, mul_zero, pt_zero_right]
  | add s₁ s₂ h₁ h₂ => rw [pt_add_right, mul_add, h₁, h₂, mul_add, pt_add_right]
  | @homogeneous q' s' =>
    rw [pt_mul R r.2 s.2 (SetLike.GradedOne.one_mem) s'.2, mul_zero, mul_zero, add_zero,
      Int.negOnePow_zero, one_smul, one_mul]

/-- **The differential of a pure tensor.** -/
theorem pt_d {p : ℤ} {r : R.A} (hr : r ∈ R.grading p) (s : R.A) :
    (E R).d (pt R r s) = pt R (R.d r) s + (p.negOnePow : ℤ) • pt R r (R.d s) := by
  have h := tensorProductDifferential_tmul (oppAlgebra R) R p ⟨lo R r, lo_mem R hr⟩ s
  rw [pt_def, pt_def, pt_def, ← lo_d]
  exact h

/-- The differential of a pure tensor with a closed right factor. -/
theorem pt_d_of_closed (r : R.A) {s : R.A} (hs : R.d s = 0) :
    (E R).d (pt R r s) = pt R (R.d r) s := by
  induction r using DirectSum.Decomposition.inductionOn R.grading with
  | zero => rw [pt_zero_left, map_zero, map_zero, pt_zero_left]
  | add r r' hr hr' => rw [pt_add_left, map_add, hr, hr', map_add, pt_add_left]
  | @homogeneous p r => rw [pt_d R r.2, hs, pt_zero_right, smul_zero, add_zero]

/-- **The pure tensors of homogeneous elements span `Rᵉ`.** -/
theorem induction_pt {P : (E R).A → Prop} (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hpt : ∀ (p q : ℤ) (r s : R.A), r ∈ R.grading p → s ∈ R.grading q → P (pt R r s))
    (x : (E R).A) : P x := by
  obtain ⟨t, rfl⟩ := (GradedTensorProduct.of k (oppAlgebra R).grading R.grading).surjective x
  induction t using TensorProduct.inductionOn with
  | add t t' ht ht' => rw [map_add]; exact hadd _ _ ht ht'
  | tmul u s =>
    obtain ⟨r, rfl⟩ := (lo R).surjective u
    induction r using DirectSum.Decomposition.inductionOn R.grading with
    | zero =>
      rw [map_zero, TensorProduct.zero_tmul, map_zero]; exact h0
    | add r r' hr hr' =>
      rw [map_add, TensorProduct.add_tmul, map_add]; exact hadd _ _ hr hr'
    | @homogeneous p r =>
    induction s using DirectSum.Decomposition.inductionOn R.grading with
    | zero =>
      rw [TensorProduct.tmul_zero, map_zero]; exact h0
    | add s s' hs hs' =>
      rw [TensorProduct.tmul_add, map_add]; exact hadd _ _ hs hs'
    | @homogeneous q s => exact hpt p q r s r.2 s.2

/-- The right inclusion `b ↦ 1 ⊗ b`. -/
theorem includeRight_eq (b : R.A) :
    (tensorIncludeRightHom (oppAlgebra R) R).toAlgebraHom b = pt R 1 b := by
  rw [pt_def, lo_one]
  rfl

/-- The sign twist `x ↦ (-1)^(e |x|) x`. -/
def tw (e : ℤ) : R.A →ₗ[k] R.A := if Even e then LinearMap.id else koszulSign R

theorem tw_of_mem (e : ℤ) {m : ℤ} {x : R.A} (hx : x ∈ R.grading m) :
    tw R e x = ((m * e).negOnePow : ℤ) • x := by
  unfold tw
  split_ifs with he
  · rw [LinearMap.id_apply, Int.negOnePow_even _ (he.mul_left m), Units.val_one, one_smul]
  · have h := koszulSign_apply_coe R m ⟨x, hx⟩
    rw [h]
    rw [Int.not_even_iff_odd] at he
    obtain ⟨t, ht⟩ := he
    have h2 : (m * (2 * t)).negOnePow = 1 := Int.negOnePow_even _ ⟨m * t, by ring⟩
    rw [ht, mul_add, mul_one, Int.negOnePow_add, h2, one_mul]

theorem tw_tw (e : ℤ) (x : R.A) : tw R e (tw R e x) = x := by
  induction x using DirectSum.Decomposition.inductionOn R.grading with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | @homogeneous m x =>
    have h1 := tw_of_mem R e x.2
    rw [h1, map_zsmul, tw_of_mem R e x.2, smul_smul, ← Units.val_mul, Int.units_mul_self,
      Units.val_one, one_smul]

theorem tw_mul_of_zero (e : ℤ) (x : R.A) {f : R.A} (hf : f ∈ R.grading 0) :
    tw R e (x * f) = tw R e x * f := by
  induction x using DirectSum.Decomposition.inductionOn R.grading with
  | zero => rw [zero_mul, map_zero, zero_mul]
  | add x y hx hy => rw [add_mul, map_add, map_add, hx, hy, add_mul]
  | @homogeneous m x =>
    have h := SetLike.mul_mem_graded x.2 hf
    rw [add_zero] at h
    rw [tw_of_mem R e h, tw_of_mem R e x.2, smul_mul_assoc]

theorem negOnePow_smul_smul (a b : ℤ) (x : (E R).A) :
    ((a.negOnePow : ℤ)) • ((b.negOnePow : ℤ)) • x = (((a + b).negOnePow : ℤ)) • x := by
  rw [smul_smul, ← Units.val_mul, ← Int.negOnePow_add]

theorem negOnePow_congr_smul {a b : ℤ} (h : Even (a - b)) (x : (E R).A) :
    ((a.negOnePow : ℤ)) • x = ((b.negOnePow : ℤ)) • x := by
  rw [(Int.negOnePow_eq_iff a b).mpr h]

/-- A pure tensor times a twisted pure tensor. -/
theorem pt_mul_tw {m e₁ e₂ : ℤ} (g : ℤ) {u v y f : R.A} (hu : u ∈ R.grading e₁)
    (hv : v ∈ R.grading e₂) (hy : y ∈ R.grading m) (hf : f ∈ R.grading 0) :
    pt R u v * pt R (tw R g y) f = (((e₂ + e₁ + g) * m).negOnePow : ℤ) • pt R (y * u) (v * f) := by
  rw [tw_of_mem R g hy, pt_zsmul_left, mul_smul_comm, pt_mul R hu hv hy hf, Units.smul_def,
    negOnePow_smul_smul]
  congr 3
  ring

/-- The linear map out of `Rᵉ` determined by a bilinear map on pure tensors. -/
def liftE {W : Type} [AddCommGroup W] [Module k W] (β : R.A →ₗ[k] R.A →ₗ[k] W) :
    (E R).A →ₗ[k] W :=
  (TensorProduct.lift (β.compl₁₂ (opposite k R).equiv.toLinearMap LinearMap.id)) ∘ₗ
    (GradedTensorProduct.of k (oppAlgebra R).grading R.grading).symm.toLinearMap

theorem liftE_pt {W : Type} [AddCommGroup W] [Module k W] (β : R.A →ₗ[k] R.A →ₗ[k] W)
    (r s : R.A) : liftE R β (pt R r s) = β r s := by
  change (TensorProduct.lift (β.compl₁₂ (opposite k R).equiv.toLinearMap LinearMap.id))
    ((GradedTensorProduct.of k (oppAlgebra R).grading R.grading).symm
      ((GradedTensorProduct.of k (oppAlgebra R).grading R.grading) (lo R r ⊗ₜ[k] s))) = _
  rw [LinearEquiv.symm_apply_apply, TensorProduct.lift.tmul]
  simp [equiv_lo]

/-- A linear map out of `Rᵉ` is determined by its values on pure tensors. -/
theorem linearMap_ext_pt {W : Type} [AddCommGroup W] [Module k W] {F G : (E R).A →ₗ[k] W}
    (h : ∀ r s, F (pt R r s) = G (pt R r s)) : F = G := by
  apply LinearMap.ext
  intro x
  induction x using induction_pt R with
  | h0 => rw [map_zero, map_zero]
  | hadd x y hx hy => rw [map_add, map_add, hx, hy]
  | hpt p q r s _ _ => exact h r s

end IntegralARC.Kernel.Env
