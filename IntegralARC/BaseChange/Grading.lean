module

public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.LinearAlgebra.DirectSum.TensorProduct
public import Mathlib.RingTheory.TensorProduct.Maps

/-! # Extending a grading

Tensoring the decomposition of a graded module gives the decomposition
of its scalar extension. The equivalences on the ambient module and on
the pieces need only commute with the inclusions. In particular the
construction does not require a flat scalar extension.
-/

@[expose] public noncomputable section

namespace IntegralARC.BaseChange.Grading

open TensorProduct DirectSum

variable {R S X Y ι : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module S Y] [DecidableEq ι]
  (A : ι → Submodule R X) [DirectSum.Decomposition A] (B : ι → Submodule S Y)
  (e : S ⊗[R] X ≃ₗ[S] Y) (f : ∀ i, S ⊗[R] A i ≃ₗ[S] B i)

/-- Distribute scalar extension over the original direct sum. -/
def split : Y ≃ₗ[S] ⨁ i, B i :=
  e.symm ≪≫ₗ LinearEquiv.baseChange R S _ _ (decomposeLinearEquiv A) ≪≫ₗ
    directSumRight R S S (fun i ↦ A i) ≪≫ₗ congrLinearEquiv f

lemma split_tmul (s : S) (x : X) (i : ι) :
    split A B e f (e (s ⊗ₜ[R] x)) i = f i (s ⊗ₜ[R] decompose A x i) := by
  simp only [split, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    LinearEquiv.baseChange_tmul, coe_congrLinearEquiv, lmap_apply, directSumRight_tmul]
  rfl

variable (comm : ∀ (i : ι) (s : S) (x : A i), (f i (s ⊗ₜ[R] x) : Y) = e (s ⊗ₜ[R] (x : X)))

include comm in
lemma reassemble (y : Y) : coeLinearMap B (split A B e f y) = y := by
  obtain ⟨z, rfl⟩ := e.surjective y
  induction z using TensorProduct.inductionOn with
  | add _ _ ha hb => rw [map_add, map_add, map_add, ha, hb]
  | tmul s x =>
    induction x using DirectSum.Decomposition.inductionOn A with
    | zero => simp
    | add _ _ ha hb => rw [tmul_add, map_add, map_add, map_add, ha, hb]
    | @homogeneous i x =>
      simp only [split, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
        LinearEquiv.baseChange_tmul, decomposeLinearEquiv_apply_coe, directSumRight_tmul_lof,
        coe_congrLinearEquiv, lmap_lof]
      rw [lof_eq_of, coeLinearMap_of]
      exact comm i s x

/-- Compatible identifications of the homogeneous pieces give a grading. -/
@[instance_reducible] def decomposition
    (hc : ∀ (i : ι) (s : S) (x : A i), (f i (s ⊗ₜ[R] x) : Y) = e (s ⊗ₜ[R] (x : X))) :
    DirectSum.Decomposition B where
  decompose' := split A B e f
  left_inv := reassemble A B e f hc
  right_inv d := by
    obtain ⟨y, rfl⟩ := (split A B e f).surjective d
    change split A B e f (coeLinearMap B (split A B e f y)) = _
    rw [reassemble A B e f hc]

end IntegralARC.BaseChange.Grading
