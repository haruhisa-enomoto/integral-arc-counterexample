/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Kernel.FDDrinfeld
public import IntegralARC.Kernel.FDDrinfeldCompact
public import IntegralARC.PuncturedSquare.Pushout
public import IntegralARC.ProjectiveLine.GraphLocalTri

/-! # Drinfeld DG localizations `𝒰_C`, `𝒱_C`, and `𝒱𝒰_C` on the punctured square `C`

Over any commutative ring `R : Type`, let `C = puncturedSquareFD R` be the 64-vertex punctured
square DG algebra with vertices indexed by `finProdFinEquiv : Fin 8 × Fin 8 ≃ Fin 64`. This file:

1. Pulls `P1Test R false` tests on `A₀ = p1DiagFD R` into `FDDrinfeldTest C` along the first- and
   second-coordinate slice embeddings `a ↦ psInclD R (a ⊗ e_{j₀})` and
   `a ↦ psInclD R (e_{i₀} ⊗ a)` (`fdTest1`, `fdTest2`).
2. Defines the test families `psTestsU`, `psTestsV`, and the intermediate `psTestsVU` (`𝒱` in the
   first coordinate, `𝒰` in the second), together with the quotient-free Drinfeld localizations
   `psLocU`, `psLocV`, `psLocVU`, their canonical inclusions and comparison maps (`psLocUHom`,
   `psLocVHom`, `psLocVUHom`, `psLocUVUHom`, `psLocVUVHom`, `psLocUVHom`), homological epimorphism
   proofs, and two-sided `CompactLocalization` instances.
3. Proves locality of the graph modules `psGraphMod R n` (`Y_n`): `psGraphMod R n` has acyclic
   `fdTwistHomCx` against `psTestsU` for all `n` and `psGraphMod R (n + 1)` against `psTestsV`
   (and `psTestsVU`) for all `n`, hence both lift along the corresponding `derivedRestriction`
   functors.
-/

@[expose] public noncomputable section

namespace IntegralARC.PuncturedSquare

open CategoryTheory TauCeti TauCeti.PathAlgebra DifferentialGraded DifferentialGradedAlgebra
  DifferentialGradedModule MulOpposite IntegralARC.Lift IntegralARC.Kernel
  IntegralARC.ProjectiveLine
open scoped BigOperators TensorProduct DirectSum GradedTensorProduct

attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

set_option backward.isDefEq.respectTransparency false

local instance (priority := high) psLocAlgModHigh {R : Type 0} [CommRing R]
    (A : DifferentialGradedAlgebra.{0, 0} R) : Module R A.A := A.isAlg.toModule

local instance (priority := high) psLocModHigh {R : Type 0} [CommRing R]
    {A : DifferentialGradedAlgebra.{0, 0} R} (M : DifferentialGradedModule.{0, 0, 0} A) :
    Module R M.M := M.module

/-! ## Section 1: Slice embeddings `A₀ → C` and `FDDrinfeldTest` pullbacks -/

section Slices

variable (R : Type) [CommRing R]

private lemma gtmul_mul_deg0 {S₁ S₂ : DifferentialGradedAlgebra.{0, 0} R}
    (a₁ a₂ : S₁.A) (b₁ b₂ : S₂.A) (hb₁ : b₁ ∈ S₂.grading 0) :
    ((a₁ ᵍ⊗ₜ[R] b₁ : S₁.grading ᵍ⊗[R] S₂.grading) *
      (a₂ ᵍ⊗ₜ[R] b₂ : S₁.grading ᵍ⊗[R] S₂.grading)) =
    ((a₁ * a₂) ᵍ⊗ₜ[R] (b₁ * b₂) : S₁.grading ᵍ⊗[R] S₂.grading) := by
  induction a₂ using DirectSum.Decomposition.inductionOn S₁.grading with
  | zero => simp [GradedTensorProduct.tmul]
  | add x y hx hy =>
    simp only [GradedTensorProduct.tmul, TensorProduct.add_tmul, map_add, mul_add] at hx hy ⊢
    rw [hx, hy]
  | @homogeneous p a₂ =>
    simpa using GradedTensorProduct.tmul_coe_mul_coe_tmul S₁.grading S₂.grading a₁ ⟨b₁, hb₁⟩ a₂ b₂

private lemma gtmul_mul_deg0_right {S₁ S₂ : DifferentialGradedAlgebra.{0, 0} R}
    (a₁ a₂ : S₁.A) (b₁ b₂ : S₂.A) (ha₂ : a₂ ∈ S₁.grading 0) :
    ((a₁ ᵍ⊗ₜ[R] b₁ : S₁.grading ᵍ⊗[R] S₂.grading) *
      (a₂ ᵍ⊗ₜ[R] b₂ : S₁.grading ᵍ⊗[R] S₂.grading)) =
    ((a₁ * a₂) ᵍ⊗ₜ[R] (b₁ * b₂) : S₁.grading ᵍ⊗[R] S₂.grading) := by
  induction b₁ using DirectSum.Decomposition.inductionOn S₂.grading with
  | zero => simp [GradedTensorProduct.tmul]
  | add x y hx hy =>
    simp only [GradedTensorProduct.tmul, TensorProduct.tmul_add, map_add, add_mul] at hx hy ⊢
    rw [hx, hy]
  | @homogeneous q b₁ =>
    simpa using GradedTensorProduct.tmul_coe_mul_coe_tmul S₁.grading S₂.grading a₁ b₁ ⟨a₂, ha₂⟩ b₂

/-- First-coordinate slice `A₀ →ₗ[R] C` sending `a ↦ psInclD R (a ⊗ e_{j₀})`. -/
def psSliceD1 (j₀ : Fin 8) : (p1DiagFD R).toDGA.A →ₗ[R] (puncturedSquareFD R).toDGA.A where
  toFun a := (psInclD R).toAlgebraHom
    (a ᵍ⊗ₜ[R] (p1DiagFD R).idem (j₀ : Fin (p1DiagFD R).numVertices) :
      (p1DiagFD R).toDGA.grading ᵍ⊗[R] (p1DiagFD R).toDGA.grading)
  map_add' a₁ a₂ := by simp only [GradedTensorProduct.tmul, TensorProduct.add_tmul, map_add]
  map_smul' c a := by
    simp only [GradedTensorProduct.tmul, ← TensorProduct.smul_tmul', map_smul, RingHom.id_apply]

/-- Second-coordinate slice `A₀ →ₗ[R] C` sending `a ↦ psInclD R (e_{i₀} ⊗ a)`. -/
def psSliceD2 (i₀ : Fin 8) : (p1DiagFD R).toDGA.A →ₗ[R] (puncturedSquareFD R).toDGA.A where
  toFun a := (psInclD R).toAlgebraHom
    ((p1DiagFD R).idem (i₀ : Fin (p1DiagFD R).numVertices) ᵍ⊗ₜ[R] a :
      (p1DiagFD R).toDGA.grading ᵍ⊗[R] (p1DiagFD R).toDGA.grading)
  map_add' a₁ a₂ := by simp only [GradedTensorProduct.tmul, TensorProduct.tmul_add, map_add]
  map_smul' c a := by
    simp only [GradedTensorProduct.tmul, ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul',
      map_smul, RingHom.id_apply]

lemma psSliceD1_mul (j₀ : Fin 8) (a₁ a₂ : (p1DiagFD R).toDGA.A) :
    psSliceD1 R j₀ (a₁ * a₂) = psSliceD1 R j₀ a₁ * psSliceD1 R j₀ a₂ := by
  simp only [psSliceD1, LinearMap.coe_mk, AddHom.coe_mk, ← map_mul]
  congr 1
  rw [gtmul_mul_deg0 R a₁ a₂ _ _ ((p1DiagFD R).idem_deg0 _), (p1DiagFD R).idem_self]

lemma psSliceD2_mul (i₀ : Fin 8) (a₁ a₂ : (p1DiagFD R).toDGA.A) :
    psSliceD2 R i₀ (a₁ * a₂) = psSliceD2 R i₀ a₁ * psSliceD2 R i₀ a₂ := by
  simp only [psSliceD2, LinearMap.coe_mk, AddHom.coe_mk, ← map_mul]
  congr 1
  rw [gtmul_mul_deg0_right R _ _ a₁ a₂ ((p1DiagFD R).idem_deg0 _), (p1DiagFD R).idem_self]

lemma psSliceD1_mem (j₀ : Fin 8) {n : ℤ} {a : (p1DiagFD R).toDGA.A}
    (ha : a ∈ (p1DiagFD R).toDGA.grading n) :
    psSliceD1 R j₀ a ∈ (puncturedSquareFD R).toDGA.grading n := by
  apply (psInclD R).map_grading n
  have h := DifferentialGradedAlgebra.tmul_mem_grading (p1DiagFD R).toDGA (p1DiagFD R).toDGA n 0
    a ((p1DiagFD R).idem (j₀ : Fin (p1DiagFD R).numVertices)) ha ((p1DiagFD R).idem_deg0 _)
  rw [add_zero] at h
  exact h

lemma psSliceD2_mem (i₀ : Fin 8) {n : ℤ} {a : (p1DiagFD R).toDGA.A}
    (ha : a ∈ (p1DiagFD R).toDGA.grading n) :
    psSliceD2 R i₀ a ∈ (puncturedSquareFD R).toDGA.grading n := by
  apply (psInclD R).map_grading n
  have h := DifferentialGradedAlgebra.tmul_mem_grading (p1DiagFD R).toDGA (p1DiagFD R).toDGA 0 n
    ((p1DiagFD R).idem (i₀ : Fin (p1DiagFD R).numVertices)) a ((p1DiagFD R).idem_deg0 _) ha
  rw [zero_add] at h
  exact h

lemma psSliceD1_d (j₀ : Fin 8) (a : (p1DiagFD R).toDGA.A) :
    psSliceD1 R j₀ ((p1DiagFD R).toDGA.d a) = (puncturedSquareFD R).toDGA.d (psSliceD1 R j₀ a) := by
  simp only [psSliceD1, LinearMap.coe_mk, AddHom.coe_mk, ← (psInclD R).map_d]
  congr 1
  induction a using DirectSum.Decomposition.inductionOn (p1DiagFD R).toDGA.grading with
  | zero => simp [GradedTensorProduct.tmul]
  | add x y hx hy =>
    simp only [map_add, GradedTensorProduct.tmul, TensorProduct.add_tmul] at hx hy ⊢
    rw [hx, hy]
  | @homogeneous p a =>
    have hd := tensorProductDifferential_tmul (p1DiagFD R).toDGA (p1DiagFD R).toDGA p a
      ((p1DiagFD R).idem (j₀ : Fin (p1DiagFD R).numVertices))
    have hd0 : (p1DiagFD R).toDGA.d ((p1DiagFD R).idem (j₀ : Fin (p1DiagFD R).numVertices)) = 0 :=
      (p1DiagFD R).idem_d _
    change ((p1DiagFD R).toDGA.d a.1 ᵍ⊗ₜ[R] _) =
      ((p1DiagFD R).toDGA.tensorProduct (p1DiagFD R).toDGA).d
        (a.1 ᵍ⊗ₜ[R] (p1DiagFD R).idem (j₀ : Fin (p1DiagFD R).numVertices))
    rw [hd, hd0]
    simp [GradedTensorProduct.tmul]

lemma psSliceD2_d (i₀ : Fin 8) (a : (p1DiagFD R).toDGA.A) :
    psSliceD2 R i₀ ((p1DiagFD R).toDGA.d a) = (puncturedSquareFD R).toDGA.d (psSliceD2 R i₀ a) := by
  simp only [psSliceD2, LinearMap.coe_mk, AddHom.coe_mk, ← (psInclD R).map_d]
  congr 1
  have hd := tensorProductDifferential_tmul (p1DiagFD R).toDGA (p1DiagFD R).toDGA 0
    ⟨(p1DiagFD R).idem (i₀ : Fin (p1DiagFD R).numVertices), (p1DiagFD R).idem_deg0 _⟩ a
  have hd0 : (p1DiagFD R).toDGA.d ((p1DiagFD R).idem (i₀ : Fin (p1DiagFD R).numVertices)) = 0 :=
    (p1DiagFD R).idem_d _
  change ((p1DiagFD R).idem (i₀ : Fin (p1DiagFD R).numVertices) ᵍ⊗ₜ[R] (p1DiagFD R).toDGA.d a) =
    ((p1DiagFD R).toDGA.tensorProduct (p1DiagFD R).toDGA).d
      ((p1DiagFD R).idem (i₀ : Fin (p1DiagFD R).numVertices) ᵍ⊗ₜ[R] a)
  rw [hd, hd0]
  simp [GradedTensorProduct.tmul]

lemma psInclD_idem (i j : Fin 8) :
    (psInclD R).toAlgebraHom
        ((p1DiagFD R).idem (i : Fin (p1DiagFD R).numVertices) ᵍ⊗ₜ[R]
          (p1DiagFD R).idem (j : Fin (p1DiagFD R).numVertices) :
          (p1DiagFD R).toDGA.grading ᵍ⊗[R] (p1DiagFD R).toDGA.grading) =
      (puncturedSquareFD R).idem
        (finProdFinEquiv (i, j) : Fin (puncturedSquareFD R).numVertices) := by
  have hi : (p1ForgetHom R).toAlgebraHom ((p1DiagFD R).idem (i : Fin (p1DiagFD R).numVertices)) =
      (p1PinFD R).idem (i : Fin (p1PinFD R).numVertices) :=
    p1ForgetAlgHom_vertexIdempotent R (P1V.of false i)
  have hj : (p1ForgetHom R).toAlgebraHom ((p1DiagFD R).idem (j : Fin (p1DiagFD R).numVertices)) =
      (p1PinFD R).idem (j : Fin (p1PinFD R).numVertices) :=
    p1ForgetAlgHom_vertexIdempotent R (P1V.of false j)
  apply PSAlg.ext_val
  · change (tensorHomPair (p1ForgetHom R) (p1ForgetHom R)).toAlgebraHom
        ((p1DiagFD R).idem (i : Fin (p1DiagFD R).numVertices) ᵍ⊗ₜ[R]
          (p1DiagFD R).idem (j : Fin (p1DiagFD R).numVertices) :
          (p1DiagFD R).toDGA.grading ᵍ⊗[R] (p1DiagFD R).toDGA.grading) =
      (psIdem R (finProdFinEquiv (i, j))).d0.1
    rw [tensorHomPair_tmul, hi, hj]
    simp [psIdem]
  · rfl
  · rfl
  · rfl
  · rfl

lemma psSliceD1_idem (j₀ i : Fin 8) :
    psSliceD1 R j₀ ((p1DiagFD R).idem (i : Fin (p1DiagFD R).numVertices)) =
      (puncturedSquareFD R).idem
        (finProdFinEquiv (i, j₀) : Fin (puncturedSquareFD R).numVertices) :=
  psInclD_idem R i j₀

lemma psSliceD2_idem (i₀ j : Fin 8) :
    psSliceD2 R i₀ ((p1DiagFD R).idem (j : Fin (p1DiagFD R).numVertices)) =
      (puncturedSquareFD R).idem
        (finProdFinEquiv (i₀, j) : Fin (puncturedSquareFD R).numVertices) :=
  psInclD_idem R i₀ j

lemma psProjAA_psSliceD1 (j₀ : Fin 8) (a : (p1DiagFD R).toDGA.A) :
    (psProjAA R).toAlgebraHom (psSliceD1 R j₀ a) =
      ((p1ForgetHom R).toAlgebraHom a ᵍ⊗ₜ[R]
        (p1PinFD R).idem (j₀ : Fin (p1PinFD R).numVertices) :
        (p1PinFD R).toDGA.grading ᵍ⊗[R] (p1PinFD R).toDGA.grading) := by
  have hj : (p1ForgetHom R).toAlgebraHom ((p1DiagFD R).idem (j₀ : Fin (p1DiagFD R).numVertices)) =
      (p1PinFD R).idem (j₀ : Fin (p1PinFD R).numVertices) :=
    p1ForgetAlgHom_vertexIdempotent R (P1V.of false j₀)
  change (tensorHomPair (p1ForgetHom R) (p1ForgetHom R)).toAlgebraHom _ + 0 + 0 + 0 + 0 = _
  rw [add_zero, add_zero, add_zero, add_zero, tensorHomPair_tmul, hj]

lemma psProjAA_psSliceD2 (i₀ : Fin 8) (a : (p1DiagFD R).toDGA.A) :
    (psProjAA R).toAlgebraHom (psSliceD2 R i₀ a) =
      ((p1PinFD R).idem (i₀ : Fin (p1PinFD R).numVertices) ᵍ⊗ₜ[R]
        (p1ForgetHom R).toAlgebraHom a :
        (p1PinFD R).toDGA.grading ᵍ⊗[R] (p1PinFD R).toDGA.grading) := by
  have hi : (p1ForgetHom R).toAlgebraHom ((p1DiagFD R).idem (i₀ : Fin (p1DiagFD R).numVertices)) =
      (p1PinFD R).idem (i₀ : Fin (p1PinFD R).numVertices) :=
    p1ForgetAlgHom_vertexIdempotent R (P1V.of false i₀)
  change (tensorHomPair (p1ForgetHom R) (p1ForgetHom R)).toAlgebraHom _ + 0 + 0 + 0 + 0 = _
  rw [add_zero, add_zero, add_zero, add_zero, tensorHomPair_tmul, hi]

/-- Build an `FDDrinfeldTest` on `puncturedSquareFD R` by pushing a `P1Test R false` along a
non-unital DG algebra map preserving the specified vertex idempotents. -/
def mkFDTestOfSlice (f : (p1DiagFD R).toDGA.A →ₗ[R] (puncturedSquareFD R).toDGA.A)
    (v : Fin 8 → Fin 64)
    (hmul : ∀ a₁ a₂, f (a₁ * a₂) = f a₁ * f a₂)
    (hmem : ∀ {n : ℤ} {a}, a ∈ (p1DiagFD R).toDGA.grading n →
      f a ∈ (puncturedSquareFD R).toDGA.grading n)
    (hd : ∀ a, f ((p1DiagFD R).toDGA.d a) = (puncturedSquareFD R).toDGA.d (f a))
    (hidem : ∀ i : Fin 8, f ((p1DiagFD R).idem (i : Fin (p1DiagFD R).numVertices)) =
      (puncturedSquareFD R).idem (v i : Fin (puncturedSquareFD R).numVertices))
    (t : P1Test R false) : FDDrinfeldTest (puncturedSquareFD R) :=
  letI : Quiver.{0} (Fin 8) := p1DiagQuiver false
  { size := t.size
    vert := fun a ↦ v (t.v a)
    deg := t.deg
    delta := fun j i ↦ f (t.δ j i)
    delta_mem := fun j i ↦ hmem (t.δ_mem j i)
    delta_left := fun j i ↦ by
      rw [← hidem, ← hmul]; exact congrArg f (t.δ_left j i)
    delta_right := fun j i ↦ by
      rw [← hidem, ← hmul]; exact congrArg f (t.δ_right j i)
    delta_upper := fun j i h ↦ by
      rw [t.δ_tri j i h]; exact map_zero f
    mc := fun j l ↦ by
      have h := congrArg f (t.mc j l)
      rw [map_add, map_sum, map_zero, map_zsmul] at h
      simp_rw [hmul] at h
      exact (hd (t.δ j l)) ▸ h }

/-- Embed a `P1Test R false` into the first coordinate of `puncturedSquareFD R` at fixed `j₀`. -/
def fdTest1 (t : P1Test R false) (j₀ : Fin 8) : FDDrinfeldTest (puncturedSquareFD R) :=
  mkFDTestOfSlice R (psSliceD1 R j₀) (fun i ↦ finProdFinEquiv (i, j₀))
    (psSliceD1_mul R j₀) (psSliceD1_mem R j₀) (psSliceD1_d R j₀) (psSliceD1_idem R j₀) t

/-- Embed a `P1Test R false` into the second coordinate of `puncturedSquareFD R` at fixed `i₀`. -/
def fdTest2 (i₀ : Fin 8) (t : P1Test R false) : FDDrinfeldTest (puncturedSquareFD R) :=
  mkFDTestOfSlice R (psSliceD2 R i₀) (fun j ↦ finProdFinEquiv (i₀, j))
    (psSliceD2_mul R i₀) (psSliceD2_mem R i₀) (psSliceD2_d R i₀) (psSliceD2_idem R i₀) t

end Slices

/-! ## Section 2: Test families, localized DG algebras, and `CompactLocalization` -/

section Localizations

variable (R : Type) [CommRing R]

/-- The 160 Drinfeld tests defining `𝒰_C` (10 `𝒰₀` tests in each coordinate at every slice). -/
def psTestsU : (Fin 10 × Fin 8) ⊕ (Fin 8 × Fin 10) → FDDrinfeldTest (puncturedSquareFD R)
  | .inl (k, j₀) => fdTest1 R (p1TestsU R false k) j₀
  | .inr (i₀, k) => fdTest2 R i₀ (p1TestsU R false k)

/-- The 192 Drinfeld tests defining `𝒱_C` (12 `𝒱₀` tests in each coordinate at every slice). -/
def psTestsV :
    ((Fin 10 ⊕ Fin 2) × Fin 8) ⊕ (Fin 8 × (Fin 10 ⊕ Fin 2)) →
      FDDrinfeldTest (puncturedSquareFD R)
  | .inl (k, j₀) => fdTest1 R (p1TestsV R false k) j₀
  | .inr (i₀, k) => fdTest2 R i₀ (p1TestsV R false k)

/-- The 176 intermediate Drinfeld tests defining `𝒱𝒰_C` (`𝒱₀` in coordinate 1, `𝒰₀` in
coordinate 2). -/
def psTestsVU :
    ((Fin 10 ⊕ Fin 2) × Fin 8) ⊕ (Fin 8 × Fin 10) → FDDrinfeldTest (puncturedSquareFD R)
  | .inl (k, j₀) => fdTest1 R (p1TestsV R false k) j₀
  | .inr (i₀, k) => fdTest2 R i₀ (p1TestsU R false k)

/-- The Drinfeld DG localization `𝒰_C` of `puncturedSquareFD R`. -/
def psLocU : DifferentialGradedAlgebra.{0, 0} R :=
  fdDrinAlg (puncturedSquareFD R) (psTestsU R)

/-- The Drinfeld DG localization `𝒱_C` of `puncturedSquareFD R`. -/
def psLocV : DifferentialGradedAlgebra.{0, 0} R :=
  fdDrinAlg (puncturedSquareFD R) (psTestsV R)

/-- The intermediate Drinfeld DG localization `𝒱𝒰_C` of `puncturedSquareFD R`. -/
def psLocVU : DifferentialGradedAlgebra.{0, 0} R :=
  fdDrinAlg (puncturedSquareFD R) (psTestsVU R)

/-- Canonical localization homomorphism `C → 𝒰_C`. -/
def psLocUHom : (puncturedSquareFD R).toDGA.Hom (psLocU R) :=
  fdDrinHom (puncturedSquareFD R) (psTestsU R)

/-- Canonical localization homomorphism `C → 𝒱_C`. -/
def psLocVHom : (puncturedSquareFD R).toDGA.Hom (psLocV R) :=
  fdDrinHom (puncturedSquareFD R) (psTestsV R)

/-- Canonical localization homomorphism `C → 𝒱𝒰_C`. -/
def psLocVUHom : (puncturedSquareFD R).toDGA.Hom (psLocVU R) :=
  fdDrinHom (puncturedSquareFD R) (psTestsVU R)

private lemma fdDrinfeldTest_map_id {B : FiniteDirectedDGA R} (t : FDDrinfeldTest B) :
    t.map B.toDGA.idHom id (fun _ ↦ rfl) = t := by
  cases t; rfl

/-- Canonical comparison homomorphism `𝒰_C → 𝒱𝒰_C`. -/
def psLocUVUHom : (psLocU R).Hom (psLocVU R) :=
  fdDrinMap (puncturedSquareFD R).toDGA.idHom id (fun _ ↦ rfl) (psTestsU R) (psTestsVU R)
    (Sum.map (Prod.map Sum.inl id) id) fun k ↦ by
      rcases k with ⟨k, j₀⟩ | ⟨i₀, k⟩
      · exact (fdDrinfeldTest_map_id R _).symm
      · exact (fdDrinfeldTest_map_id R _).symm

/-- Canonical comparison homomorphism `𝒱𝒰_C → 𝒱_C`. -/
def psLocVUVHom : (psLocVU R).Hom (psLocV R) :=
  fdDrinMap (puncturedSquareFD R).toDGA.idHom id (fun _ ↦ rfl) (psTestsVU R) (psTestsV R)
    (Sum.map id (Prod.map id Sum.inl)) fun k ↦ by
      rcases k with ⟨k, j₀⟩ | ⟨i₀, k⟩
      · exact (fdDrinfeldTest_map_id R _).symm
      · exact (fdDrinfeldTest_map_id R _).symm

/-- Canonical comparison homomorphism `𝒰_C → 𝒱_C`. -/
def psLocUVHom : (psLocU R).Hom (psLocV R) :=
  fdDrinMap (puncturedSquareFD R).toDGA.idHom id (fun _ ↦ rfl) (psTestsU R) (psTestsV R)
    (Sum.map (Prod.map Sum.inl id) (Prod.map id Sum.inl)) fun k ↦ by
      rcases k with ⟨k, j₀⟩ | ⟨i₀, k⟩
      · exact (fdDrinfeldTest_map_id R _).symm
      · exact (fdDrinfeldTest_map_id R _).symm

lemma psLocUVUHom_comp : (psLocUVUHom R).comp (psLocUHom R) = psLocVUHom R :=
  FDDrinSolution.dgHom_comp _

lemma psLocVUVHom_comp : (psLocVUVHom R).comp (psLocVUHom R) = psLocVHom R :=
  FDDrinSolution.dgHom_comp _

lemma psLocUVHom_comp : (psLocUVHom R).comp (psLocUHom R) = psLocVHom R :=
  FDDrinSolution.dgHom_comp _

theorem isHomologicalEpi_psLocUHom : IsHomologicalEpi (psLocUHom R) :=
  isHomologicalEpi_fdDrinHom (puncturedSquareFD R) (psTestsU R)

theorem isHomologicalEpi_psLocVHom : IsHomologicalEpi (psLocVHom R) :=
  isHomologicalEpi_fdDrinHom (puncturedSquareFD R) (psTestsV R)

theorem isHomologicalEpi_psLocVUHom : IsHomologicalEpi (psLocVUHom R) :=
  isHomologicalEpi_fdDrinHom (puncturedSquareFD R) (psTestsVU R)

theorem psLocUHom_compactLocalization : CompactLocalization (psLocUHom R) :=
  fdDrinHom_compactLocalization (puncturedSquareFD R) (psTestsU R)

theorem psLocUHom_compactLocalization_opp :
    CompactLocalization (DifferentialGradedAlgebra.oppHom (psLocUHom R)) :=
  fdDrinHom_compactLocalization_opp (puncturedSquareFD R) (psTestsU R)

theorem psLocVHom_compactLocalization : CompactLocalization (psLocVHom R) :=
  fdDrinHom_compactLocalization (puncturedSquareFD R) (psTestsV R)

theorem psLocVHom_compactLocalization_opp :
    CompactLocalization (DifferentialGradedAlgebra.oppHom (psLocVHom R)) :=
  fdDrinHom_compactLocalization_opp (puncturedSquareFD R) (psTestsV R)

theorem psLocVUHom_compactLocalization : CompactLocalization (psLocVUHom R) :=
  fdDrinHom_compactLocalization (puncturedSquareFD R) (psTestsVU R)

theorem psLocVUHom_compactLocalization_opp :
    CompactLocalization (DifferentialGradedAlgebra.oppHom (psLocVUHom R)) :=
  fdDrinHom_compactLocalization_opp (puncturedSquareFD R) (psTestsVU R)

end Localizations

/-! ## Section 3: Locality of the graph modules `psGraphMod R n` -/

section GraphLocality

variable {R : Type} [CommRing R]

private lemma zeroDiff_action_forget (D : P1ZeroDiffRaw R) (a : pathAlgebra R (P1V false)) :
    D.action true (p1ForgetAlgHom R a) = D.action false a := by
  have hspan : a ∈ Submodule.span R (Set.range (pathAlgebraBasis R (P1V false))) := by
    rw [(pathAlgebraBasis R (P1V false)).span_eq]; trivial
  refine Submodule.span_induction
    (p := fun x _ ↦ D.action true (p1ForgetAlgHom R x) = D.action false x)
    ?_ (by simp) (fun _ _ _ _ hx hy ↦ by simp [hx, hy])
    (fun _ _ _ hx ↦ by simp [hx]) hspan
  rintro _ ⟨⟨i, j, p⟩, rfl⟩
  rw [coe_pathAlgebraBasis]
  dsimp only
  induction p with
  | nil =>
    rw [← vertexIdempotent_eq_ofPath, p1ForgetAlgHom_vertexIdempotent]
    exact MulOpposite.unop_injective
      (by rw [D.action_vertexIdempotent, D.action_vertexIdempotent]; rfl)
  | @cons j k q e ih =>
    have hsplit : (ofPath ⟨i, k, q.cons e⟩ : pathAlgebra R (P1V false)) =
        ofArrow (k := R) e * ofPath ⟨i, j, q⟩ := by
      rw [ofArrow_eq_ofPath, ofPath_mul_ofPath_of_comp]; rfl
    rw [hsplit, map_mul, map_mul, map_mul, p1ForgetAlgHom_ofArrow, ih]
    congr 1
    exact MulOpposite.unop_injective (by rw [D.action_ofArrow, D.action_ofArrow]; rfl)

private lemma exists_sum_act_of_twistHomCx_acyclic (n : ℕ) (t : P1Test R false)
    (ht : letI : Quiver.{0} (Fin 8) := p1DiagQuiver false
      (twistHomCx ((graphRaw R n).toDGMod false (graphRaw_closed R false n)) t).Acyclic)
    (p : ℤ) (z : Fin (dtSz t) → (graphRaw R n).Carrier)
    (hz : ∀ a, z a ∈ (graphRaw R n).degSub (dtDeg t a + (p + 1)) ∧
      (graphRaw R n).projV (dtV t a) (z a) = z a)
    (hdz : ∀ b, ∑ c, ((graphRaw R n).action false (dtDel t c b)).unop (z c) = 0) :
    ∃ w : Fin (dtSz t) → (graphRaw R n).Carrier,
      (∀ a, w a ∈ (graphRaw R n).degSub (dtDeg t a + p) ∧
        (graphRaw R n).projV (dtV t a) (w a) = w a) ∧
      ∀ b, ∑ c, ((graphRaw R n).action false (dtDel t c b)).unop (w c) = z b := by
  let _ : Quiver.{0} (Fin 8) := p1DiagQuiver false
  let D := graphRaw R n
  let Y := D.toDGMod false (graphRaw_closed R false n)
  have hz' : z ∈ twistHomGr Y t (p + 1) := fun a ↦ by
    refine ⟨(hz a).1, ?_⟩
    change (D.action false (vertexIdempotent R (P1V.of false (t.v a)))).unop (z a) = z a
    rw [D.action_vertexIdempotent]; exact (hz a).2
  have hdz' : twistHomD Y t z = 0 := funext fun b ↦ by
    rw [twistHomD_apply_of_mem Y t hz' b]
    change (0 : D.Carrier) - ((p + 1).negOnePow : ℤ) •
      ∑ c, (D.action false (t.δ c b)).unop (z c) = 0
    rw [hdz b, smul_zero, sub_self]
  obtain ⟨w, hw, hdw⟩ := ht p z hz' hdz'
  let s : ℤ := -(p.negOnePow : ℤ)
  refine ⟨fun a ↦ s • w a, fun a ↦ ⟨zsmul_mem (hw a).1 s, ?_⟩, fun b ↦ ?_⟩
  · have hwa : (D.action false (vertexIdempotent R (P1V.of false (t.v a)))).unop (w a) = w a :=
      (hw a).2
    rw [D.action_vertexIdempotent] at hwa
    exact (map_zsmul (D.projV (t.v a)) s (w a)).trans (congrArg (s • ·) hwa)
  · have hb := congrFun hdw b
    rw [twistHomD_apply_of_mem Y t hw b] at hb
    change (0 : D.Carrier) - (p.negOnePow : ℤ) •
      ∑ c, (D.action false (t.δ c b)).unop (w c) = z b at hb
    rw [zero_sub] at hb
    change ∑ c, (D.action false (t.δ c b)).unop (s • (w c : D.Carrier)) = z b
    simp only [s, neg_smul, map_neg, map_zsmul, Finset.sum_neg_distrib, ← Finset.smul_sum, hb]

private def basis0 (D : P1ZeroDiffRaw R) (v : Fin 8) (r : Fin (D.dim0 v)) : D.Carrier :=
  putV D v (Pi.single r 1) 0

private def basis1 (D : P1ZeroDiffRaw R) (v : Fin 8) (s : Fin (D.dim1 v)) : D.Carrier :=
  putV D v 0 (Pi.single s 1)

private def coord0 (D : P1ZeroDiffRaw R) (v : Fin 8) (r : Fin (D.dim0 v)) : D.Carrier →ₗ[R] R where
  toFun x := (x v).1 r
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def coord1 (D : P1ZeroDiffRaw R) (v : Fin 8) (s : Fin (D.dim1 v)) : D.Carrier →ₗ[R] R where
  toFun x := (x v).2 s
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma projV_expand (D : P1ZeroDiffRaw R) (v : Fin 8) (x : D.Carrier) :
    D.projV v x =
      ∑ r : Fin (D.dim0 v), coord0 D v r x • basis0 D v r +
      ∑ s : Fin (D.dim1 v), coord1 D v s x • basis1 D v s := by
  funext w
  rw [Pi.add_apply, Finset.sum_apply, Finset.sum_apply]
  by_cases hw : w = v
  · subst hw
    rw [D.projV_apply_self]
    refine Prod.ext (funext fun r ↦ ?_) (funext fun s ↦ ?_)
    · simp only [Prod.fst_add, Prod.fst_sum, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
        Prod.smul_fst, smul_eq_mul, basis0, basis1, coord0, LinearMap.coe_mk, AddHom.coe_mk,
        putV_self, Pi.zero_apply, smul_zero, Finset.sum_const_zero, add_zero, Pi.single_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    · simp only [Prod.snd_add, Prod.snd_sum, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
        Prod.smul_snd, smul_eq_mul, basis0, basis1, coord1, LinearMap.coe_mk, AddHom.coe_mk,
        putV_self, Pi.zero_apply, smul_zero, Finset.sum_const_zero, zero_add, Pi.single_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  · rw [D.projV_apply_ne hw]
    simp [basis0, basis1, putV_ne D hw]

private def contractR {M : Type} [AddCommGroup M] [Module R M] (φ : M →ₗ[R] R) :
    (M ⊗[R] M) →ₗ[R] M :=
  (TensorProduct.rid R M).toLinearMap.comp (TensorProduct.map LinearMap.id φ)

private def contractL {M : Type} [AddCommGroup M] [Module R M] (φ : M →ₗ[R] R) :
    (M ⊗[R] M) →ₗ[R] M :=
  (TensorProduct.lid R M).toLinearMap.comp (TensorProduct.map φ LinearMap.id)

private lemma contractR_tmul {M : Type} [AddCommGroup M] [Module R M] (φ : M →ₗ[R] R) (x y : M) :
    contractR φ (x ⊗ₜ[R] y) = φ y • x := by
  simp [contractR]

private lemma contractL_tmul {M : Type} [AddCommGroup M] [Module R M] (φ : M →ₗ[R] R) (x y : M) :
    contractL φ (x ⊗ₜ[R] y) = φ x • y := by
  simp [contractL]

private lemma map_projV_right_expand (D : P1ZeroDiffRaw R) (v : Fin 8)
    (z : D.Carrier ⊗[R] D.Carrier) :
    TensorProduct.map LinearMap.id (D.projV v) z =
      ∑ r : Fin (D.dim0 v), contractR (coord0 D v r) z ⊗ₜ[R] basis0 D v r +
      ∑ s : Fin (D.dim1 v), contractR (coord1 D v s) z ⊗ₜ[R] basis1 D v s := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib] at hx hy ⊢
    rw [hx, hy]; abel
  | tmul x y =>
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, contractR_tmul, TensorProduct.smul_tmul,
      ← TensorProduct.tmul_sum, ← TensorProduct.tmul_add, projV_expand D v y]

private lemma map_projV_left_expand (D : P1ZeroDiffRaw R) (v : Fin 8)
    (z : D.Carrier ⊗[R] D.Carrier) :
    TensorProduct.map (D.projV v) LinearMap.id z =
      ∑ r : Fin (D.dim0 v), basis0 D v r ⊗ₜ[R] contractL (coord0 D v r) z +
      ∑ s : Fin (D.dim1 v), basis1 D v s ⊗ₜ[R] contractL (coord1 D v s) z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib] at hx hy ⊢
    rw [hx, hy]; abel
  | tmul x y =>
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, contractL_tmul, ← TensorProduct.smul_tmul,
      ← TensorProduct.sum_tmul, ← TensorProduct.add_tmul, projV_expand D v x]

private lemma contractR_mem_degSub (n : ℕ) (d : ℤ)
    (φ : (graphRaw R n).Carrier →ₗ[R] R)
    (hφ : ∀ {b : ℤ} {y}, y ∈ (graphRaw R n).degSub b → b ≠ d → φ y = 0)
    {q : ℤ} {z : (psGraphMod R n).M} (hz : z ∈ (psGraphMod R n).grading q) :
    contractR φ z ∈ (graphRaw R n).degSub (q - d) := by
  refine Submodule.span_induction
    (p := fun u _ ↦ contractR φ u ∈ (graphRaw R n).degSub (q - d))
    ?_ (by simp) (fun _ _ _ _ hu hv ↦ by rw [map_add]; exact add_mem hu hv)
    (fun c _ _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hu) hz
  rintro _ ⟨a, b, m₁, m₂, hm₁, hm₂, rfl, rfl⟩
  rw [contractR_tmul]
  by_cases hbd : b = d
  · subst hbd
    rw [add_sub_cancel_right]
    exact Submodule.smul_mem _ _ hm₁
  · rw [hφ hm₂ hbd, zero_smul]; exact zero_mem _

private lemma contractL_mem_degSub (n : ℕ) (d : ℤ)
    (φ : (graphRaw R n).Carrier →ₗ[R] R)
    (hφ : ∀ {a : ℤ} {x}, x ∈ (graphRaw R n).degSub a → a ≠ d → φ x = 0)
    {q : ℤ} {z : (psGraphMod R n).M} (hz : z ∈ (psGraphMod R n).grading q) :
    contractL φ z ∈ (graphRaw R n).degSub (q - d) := by
  refine Submodule.span_induction
    (p := fun u _ ↦ contractL φ u ∈ (graphRaw R n).degSub (q - d))
    ?_ (by simp) (fun _ _ _ _ hu hv ↦ by rw [map_add]; exact add_mem hu hv)
    (fun c _ _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hu) hz
  rintro _ ⟨a, b, m₁, m₂, hm₁, hm₂, rfl, rfl⟩
  rw [contractL_tmul]
  by_cases had : a = d
  · subst had
    rw [add_sub_cancel_left]
    exact Submodule.smul_mem _ _ hm₂
  · rw [hφ hm₁ had, zero_smul]; exact zero_mem _

private lemma coord0_eq_zero_of_ne (D : P1ZeroDiffRaw R) (v : Fin 8) (r : Fin (D.dim0 v))
    {b : ℤ} {y : D.Carrier} (hy : y ∈ D.degSub b) (hb : b ≠ 0) : coord0 D v r y = 0 := by
  by_cases hb1 : b = 1
  · subst hb1; simp [coord0, fst_eq_zero_of_mem_degSub_one hy v]
  · rw [eq_zero_of_mem_degSub_of_ne hy hb hb1, map_zero]

private lemma coord1_eq_zero_of_ne (D : P1ZeroDiffRaw R) (v : Fin 8) (s : Fin (D.dim1 v))
    {b : ℤ} {y : D.Carrier} (hy : y ∈ D.degSub b) (hb : b ≠ 1) : coord1 D v s y = 0 := by
  by_cases hb0 : b = 0
  · subst hb0; simp [coord1, snd_eq_zero_of_mem_degSub_zero hy v]
  · rw [eq_zero_of_mem_degSub_of_ne hy hb0 hb, map_zero]

private lemma psGraphMod_d_eq_zero (n : ℕ) (z : (psGraphMod R n).M) :
    (psGraphMod R n).d z = 0 := by
  change dgExtDifferential (graphModPin R n) (graphModPin R n) z = 0
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, hx, hy, add_zero]
  | tmul m₁ m₂ =>
    simp [dgExtDifferential, graphModPin, P1ZeroDiffRaw.toDGMod]

private lemma psGraphMod_smul_sliceD1_tmul (n : ℕ) (j₀ : Fin 8) {d b : ℤ}
    {a : (p1DiagFD R).toDGA.A} (ha : a ∈ (p1DiagFD R).toDGA.grading d)
    (m₁ : (graphRaw R n).Carrier) {m₂ : (graphRaw R n).Carrier}
    (hm₂ : m₂ ∈ (graphRaw R n).degSub b) :
    rightMulLin (psGraphMod R n) (psSliceD1 R j₀ a) (m₁ ⊗ₜ[R] m₂) =
      ((d * b).negOnePow : ℤ) •
        (((graphRaw R n).action false a).unop m₁ ⊗ₜ[R] (graphRaw R n).projV j₀ m₂) := by
  change dgExtAct (graphModPin R n) (graphModPin R n) ((psProjAA R).toAlgebraHom (psSliceD1 R j₀ a))
    (m₁ ⊗ₜ[R] m₂) = _
  rw [psProjAA_psSliceD1]
  have haf : (p1ForgetHom R).toAlgebraHom a ∈ (p1PinFD R).toDGA.grading d :=
    (p1ForgetHom R).map_grading d a ha
  have hact := dgExtAct_tmul (graphModPin R n) (graphModPin R n)
    (⟨(p1ForgetHom R).toAlgebraHom a, haf⟩ : (p1PinFD R).toDGA.grading d)
    ((p1PinFD R).idem (j₀ : Fin (p1PinFD R).numVertices)) m₁
    (⟨m₂, hm₂⟩ : (graphModPin R n).grading b)
  refine hact.trans ?_
  congr 1
  congr 1
  · change ((graphRaw R n).action true (p1ForgetAlgHom R a)).unop m₁ = _
    rw [zeroDiff_action_forget]
  · change ((graphRaw R n).action true (vertexIdempotent R (P1V.of true j₀))).unop m₂ = _
    rw [(graphRaw R n).action_vertexIdempotent]; rfl

private lemma psGraphMod_smul_sliceD2_tmul (n : ℕ) (i₀ : Fin 8)
    (a : (p1DiagFD R).toDGA.A) (m₁ m₂ : (graphRaw R n).Carrier) :
    rightMulLin (psGraphMod R n) (psSliceD2 R i₀ a) (m₁ ⊗ₜ[R] m₂) =
      (graphRaw R n).projV i₀ m₁ ⊗ₜ[R] ((graphRaw R n).action false a).unop m₂ := by
  change dgExtAct (graphModPin R n) (graphModPin R n) ((psProjAA R).toAlgebraHom (psSliceD2 R i₀ a))
    (m₁ ⊗ₜ[R] m₂) = _
  rw [psProjAA_psSliceD2]
  induction m₂ using DirectSum.Decomposition.inductionOn (graphModPin R n).grading with
  | zero => simp
  | add x y hx hy => simp [TensorProduct.tmul_add, map_add, hx, hy]
  | @homogeneous b m₂ =>
    have hact := dgExtAct_tmul (graphModPin R n) (graphModPin R n)
      (⟨(p1PinFD R).idem (i₀ : Fin (p1PinFD R).numVertices), (p1PinFD R).idem_deg0 _⟩ :
        (p1PinFD R).toDGA.grading 0)
      ((p1ForgetHom R).toAlgebraHom a) m₁ m₂
    refine hact.trans ?_
    rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul]
    congr 1
    · change ((graphRaw R n).action true (vertexIdempotent R (P1V.of true i₀))).unop m₁ = _
      rw [(graphRaw R n).action_vertexIdempotent]; rfl
    · change ((graphRaw R n).action true (p1ForgetAlgHom R a)).unop m₂.1 = _
      rw [zeroDiff_action_forget]

private lemma psGraphMod_smul_idem (n : ℕ) (i j : Fin 8) (z : (psGraphMod R n).M) :
    rightMulLin (psGraphMod R n) ((puncturedSquareFD R).idem (finProdFinEquiv (i, j) : Fin 64)) z =
      TensorProduct.map ((graphRaw R n).projV i) ((graphRaw R n).projV j) z := by
  rw [← psSliceD2_idem R i j]
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul m₁ m₂ =>
    rw [psGraphMod_smul_sliceD2_tmul, TensorProduct.map_tmul]
    congr 1
    change ((graphRaw R n).action false (vertexIdempotent R (P1V.of false j))).unop m₂ = _
    rw [(graphRaw R n).action_vertexIdempotent]; rfl

private lemma contractR_smul_sliceD1 (n : ℕ) (j₀ : Fin 8) (d : ℤ)
    {a : (p1DiagFD R).toDGA.A} (ha : a ∈ (p1DiagFD R).toDGA.grading d)
    (b₀ : ℤ) (φ : (graphRaw R n).Carrier →ₗ[R] R)
    (hφ : ∀ {b : ℤ} {y}, y ∈ (graphRaw R n).degSub b → b ≠ b₀ → φ y = 0)
    (hφv : ∀ y, φ ((graphRaw R n).projV j₀ y) = φ y)
    (z : (psGraphMod R n).M) :
    contractR φ (rightMulLin (psGraphMod R n) (psSliceD1 R j₀ a) z) =
      ((d * b₀).negOnePow : ℤ) • ((graphRaw R n).action false a).unop (contractR φ z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, map_add, map_add, smul_add]
  | tmul m₁ m₂ =>
    induction m₂ using DirectSum.Decomposition.inductionOn (graphModPin R n).grading with
    | zero => simp only [TensorProduct.tmul_zero, map_zero, smul_zero]
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, smul_add, hx, hy]
    | @homogeneous b m₂ =>
      rw [psGraphMod_smul_sliceD1_tmul n j₀ ha m₁ m₂.2, map_zsmul, contractR_tmul, hφv,
        contractR_tmul, map_smul, smul_comm]
      by_cases hbb : b = b₀
      · subst hbb; exact smul_comm _ _ _
      · rw [hφ m₂.2 hbb]; simp only [zero_smul, smul_zero]

private lemma contractL_smul_sliceD2 (n : ℕ) (i₀ : Fin 8) (a : (p1DiagFD R).toDGA.A)
    (φ : (graphRaw R n).Carrier →ₗ[R] R)
    (hφv : ∀ x, φ ((graphRaw R n).projV i₀ x) = φ x)
    (z : (psGraphMod R n).M) :
    contractL φ (rightMulLin (psGraphMod R n) (psSliceD2 R i₀ a) z) =
      ((graphRaw R n).action false a).unop (contractL φ z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul m₁ m₂ =>
    rw [psGraphMod_smul_sliceD2_tmul, contractL_tmul, hφv, contractL_tmul, map_smul]

private lemma tmap_projV_idem_left (D : P1ZeroDiffRaw R) (i j : Fin 8)
    (z : D.Carrier ⊗[R] D.Carrier) :
    TensorProduct.map (D.projV i) LinearMap.id (TensorProduct.map (D.projV i) (D.projV j) z) =
      TensorProduct.map (D.projV i) (D.projV j) z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
    simp only [TensorProduct.map_tmul, LinearMap.id_apply]
    have hi : D.projV i (D.projV i x) = D.projV i x := by
      have := LinearMap.congr_fun (D.projV_comp_projV i i) x
      simpa using this
    rw [hi]

private lemma tmap_projV_idem_right (D : P1ZeroDiffRaw R) (i j : Fin 8)
    (z : D.Carrier ⊗[R] D.Carrier) :
    TensorProduct.map LinearMap.id (D.projV j) (TensorProduct.map (D.projV i) (D.projV j) z) =
      TensorProduct.map (D.projV i) (D.projV j) z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
    simp only [TensorProduct.map_tmul, LinearMap.id_apply]
    have hj : D.projV j (D.projV j y) = D.projV j y := by
      have := LinearMap.congr_fun (D.projV_comp_projV j j) y
      simpa using this
    rw [hj]

private lemma psGraphMod_fdTwistHomCx_acyclic_of_sum (n : ℕ)
    (t : FDDrinfeldTest (puncturedSquareFD R))
    (hex : ∀ (m : ℤ) (z : Fin t.size → (psGraphMod R n).M),
      z ∈ fdTwistHomGr (psGraphMod R n) t (m + 1) →
      (∀ b, ∑ c, rightMulLin (psGraphMod R n) (t.delta c b) (z c) = 0) →
      ∃ w ∈ fdTwistHomGr (psGraphMod R n) t m,
        ∀ b, ∑ c, rightMulLin (psGraphMod R n) (t.delta c b) (w c) = z b) :
    (fdTwistHomCx (psGraphMod R n) t).Acyclic := by
  let _ := (psGraphMod R n).rmodule
  intro m z hz hdz
  have hdz' : ∀ b, ∑ c, rightMulLin (psGraphMod R n) (t.delta c b) (z c) = 0 := fun b ↦ by
    have hb := congrFun hdz b
    change fdTwistHomD (psGraphMod R n) t z b = 0 at hb
    rw [fdTwistHomD_apply_of_mem _ _ hz b, psGraphMod_d_eq_zero, zero_sub, neg_eq_zero] at hb
    have h2 := congrArg ((((m + 1).negOnePow : ℤ)) • ·) hb
    rwa [smul_smul, dSign_sq, one_zsmul, smul_zero] at h2
  obtain ⟨w, hw, hdw⟩ := hex m z hz hdz'
  let s : ℤ := -(m.negOnePow : ℤ)
  refine ⟨s • w, zsmul_mem hw s, funext fun b ↦ ?_⟩
  change fdTwistHomD (psGraphMod R n) t (s • w) b = z b
  rw [fdTwistHomD_apply_of_mem _ _ (zsmul_mem hw s) b, psGraphMod_d_eq_zero]
  simp only [Pi.smul_apply, smul_comm (op (t.delta _ b)) s, ← Finset.smul_sum, smul_smul, s,
    mul_neg, dSign_sq, neg_one_zsmul, zero_sub, neg_neg]
  exact hdw b

private lemma psGraphMod_fdTest1_acyclic (n : ℕ) (t : P1Test R false) (j₀ : Fin 8)
    (ht : letI : Quiver.{0} (Fin 8) := p1DiagQuiver false
      (twistHomCx ((graphRaw R n).toDGMod false (graphRaw_closed R false n)) t).Acyclic) :
    (fdTwistHomCx (psGraphMod R n) (fdTest1 R t j₀)).Acyclic := by
  let _ : Quiver.{0} (Fin 8) := p1DiagQuiver false
  let D := graphRaw R n
  refine psGraphMod_fdTwistHomCx_acyclic_of_sum n (fdTest1 R t j₀) fun m z hz hdz ↦ ?_
  have hz_projL : ∀ (a : Fin t.size) (φ : D.Carrier →ₗ[R] R),
      D.projV (t.v a) (contractR φ (z a)) = contractR φ (z a) := fun a φ ↦ by
    have h : rightMulLin (psGraphMod R n)
        ((puncturedSquareFD R).idem (finProdFinEquiv (t.v a, j₀) : Fin 64)) (z a) = z a :=
      (hz a).2
    rw [psGraphMod_smul_idem] at h
    have hcomm : ∀ u : D.Carrier ⊗[R] D.Carrier,
        D.projV (t.v a) (contractR φ u) =
          contractR φ (TensorProduct.map (D.projV (t.v a)) LinearMap.id u) := fun u ↦ by
      induction u using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul x y => simp [contractR_tmul]
    conv_lhs => rw [← h]
    rw [hcomm, show TensorProduct.map (D.projV (t.v a)) LinearMap.id
        (TensorProduct.map ((graphRaw R n).projV (t.v a)) ((graphRaw R n).projV j₀) (z a)) =
        TensorProduct.map ((graphRaw R n).projV (t.v a)) ((graphRaw R n).projV j₀) (z a) from
      tmap_projV_idem_left D (t.v a) j₀ (z a), h]
  have hz_projR : ∀ a : Fin t.size,
      TensorProduct.map LinearMap.id (D.projV j₀) (z a) = z a := fun a ↦ by
    have h : rightMulLin (psGraphMod R n)
        ((puncturedSquareFD R).idem (finProdFinEquiv (t.v a, j₀) : Fin 64)) (z a) = z a :=
      (hz a).2
    rw [psGraphMod_smul_idem] at h
    exact (congrArg _ h.symm).trans ((tmap_projV_idem_right D (t.v a) j₀ (z a)).trans h)
  have hw0_ex : ∀ r : Fin (D.dim0 j₀), ∃ w0 : Fin t.size → D.Carrier,
      (∀ a, w0 a ∈ D.degSub (t.deg a + m) ∧ D.projV (t.v a) (w0 a) = w0 a) ∧
      ∀ b, ∑ c, (D.action false (t.δ c b)).unop (w0 c) = contractR (coord0 D j₀ r) (z b) := by
    intro r
    refine exists_sum_act_of_twistHomCx_acyclic n t ht m (fun a ↦ contractR (coord0 D j₀ r) (z a))
      ?_ fun b ↦ ?_
    · intro a
      refine ⟨?_, hz_projL a _⟩
      have hm := contractR_mem_degSub n 0 (coord0 D j₀ r) (coord0_eq_zero_of_ne D j₀ r) (hz a).1
      rwa [sub_zero] at hm
    have h := congrArg (contractR (coord0 D j₀ r)) (hdz b)
    rw [map_sum, map_zero] at h
    refine (Finset.sum_congr rfl fun c _ ↦ ?_).symm.trans h
    have hc := contractR_smul_sliceD1 n j₀ (t.deg b - t.deg c + 1) (t.δ_mem c b) 0
      (coord0 D j₀ r) (coord0_eq_zero_of_ne D j₀ r)
      (fun y ↦ by simp [coord0, P1ZeroDiffRaw.projV]) (z c)
    simpa [fdTest1, mkFDTestOfSlice] using hc
  have hw1_ex : ∀ s : Fin (D.dim1 j₀), ∃ w1 : Fin t.size → D.Carrier,
      (∀ a, w1 a ∈ D.degSub (t.deg a + (m - 1)) ∧ D.projV (t.v a) (w1 a) = w1 a) ∧
      ∀ b, ∑ c, (D.action false (t.δ c b)).unop (w1 c) =
        ((t.deg b).negOnePow : ℤ) • contractR (coord1 D j₀ s) (z b) := by
    intro s
    refine exists_sum_act_of_twistHomCx_acyclic n t ht (m - 1)
      (fun a ↦ ((t.deg a).negOnePow : ℤ) • contractR (coord1 D j₀ s) (z a)) ?_ fun b ↦ ?_
    · intro a
      refine ⟨zsmul_mem ?_ _, by rw [map_zsmul, hz_projL a _]⟩
      have hm := contractR_mem_degSub n 1 (coord1 D j₀ s) (coord1_eq_zero_of_ne D j₀ s) (hz a).1
      convert hm using 2; change t.deg a + (m - 1 + 1) = t.deg a + (m + 1) - 1; omega
    have h := congrArg (fun u ↦ (-((t.deg b).negOnePow : ℤ)) • contractR (coord1 D j₀ s) u) (hdz b)
    rw [map_sum, map_zero, smul_zero, Finset.smul_sum] at h
    refine (Finset.sum_congr rfl fun c _ ↦ ?_).trans h
    have hc := contractR_smul_sliceD1 n j₀ (t.deg b - t.deg c + 1) (t.δ_mem c b) 1
      (coord1 D j₀ s) (coord1_eq_zero_of_ne D j₀ s)
      (fun y ↦ by simp [coord1, P1ZeroDiffRaw.projV]) (z c)
    rw [mul_one, fd_negOnePow_sub_add_one] at hc
    rw [map_zsmul]
    change _ = (-((t.deg b).negOnePow : ℤ)) •
      contractR (coord1 D j₀ s) (rightMulLin (psGraphMod R n) (psSliceD1 R j₀ (t.δ c b)) (z c))
    rw [hc, smul_smul]
    congr 1
    calc
      ((t.deg c).negOnePow : ℤ) =
          (((t.deg b).negOnePow : ℤ) * ((t.deg b).negOnePow : ℤ)) * ((t.deg c).negOnePow : ℤ) := by
        rw [dSign_sq, one_mul]
      _ = -((t.deg b).negOnePow : ℤ) * -(((t.deg c).negOnePow : ℤ) * ((t.deg b).negOnePow : ℤ)) := by
        ring
  choose w0 hw0_mem hw0_eq using hw0_ex
  choose w1 hw1_mem hw1_eq using hw1_ex
  let w : Fin t.size → (psGraphMod R n).M := fun a ↦
    ∑ r : Fin (D.dim0 j₀), w0 r a ⊗ₜ[R] basis0 D j₀ r +
    ∑ s : Fin (D.dim1 j₀), (-((t.deg a).negOnePow : ℤ) • w1 s a) ⊗ₜ[R] basis1 D j₀ s
  refine ⟨w, ?_, ?_⟩
  · intro (a : Fin t.size)
    refine ⟨?_, ?_⟩
    · refine add_mem (Submodule.sum_mem _ fun r _ ↦ ?_) (Submodule.sum_mem _ fun s _ ↦ ?_)
      · have hm := dgExtTmul_mem (graphModPin R n) (graphModPin R n) (hw0_mem r a).1
          (putV_mem_degSub_zero D j₀ (Pi.single r 1))
        rwa [add_zero] at hm
      · have hm := dgExtTmul_mem (graphModPin R n) (graphModPin R n)
          (m₁ := -((t.deg a).negOnePow : ℤ) • w1 s a)
          (zsmul_mem (hw1_mem s a).1 (-((t.deg a).negOnePow : ℤ)))
          (putV_mem_degSub_one D j₀ (Pi.single s 1))
        rwa [show t.deg a + (m - 1) + 1 = t.deg a + m by omega] at hm
    · change rightMulLin (psGraphMod R n)
          ((puncturedSquareFD R).idem (finProdFinEquiv (t.v a, j₀) : Fin 64)) (w a) = w a
      rw [psGraphMod_smul_idem]
      change TensorProduct.map (D.projV (t.v a)) (D.projV j₀)
        (∑ r : Fin (D.dim0 j₀), w0 r a ⊗ₜ[R] basis0 D j₀ r +
         ∑ s : Fin (D.dim1 j₀), (-((t.deg a).negOnePow : ℤ) • w1 s a) ⊗ₜ[R] basis1 D j₀ s) = _
      simp only [map_add, map_sum, TensorProduct.map_tmul, map_zsmul, basis0, basis1,
        projV_putV, (hw0_mem _ a).2, (hw1_mem _ a).2]; rfl
  · intro (b : Fin t.size)
    change ∑ c : Fin t.size, rightMulLin (psGraphMod R n) (psSliceD1 R j₀ (t.δ c b)) (w c) = z b
    have hterm : ∀ c : Fin t.size, rightMulLin (psGraphMod R n) (psSliceD1 R j₀ (t.δ c b)) (w c) =
        ∑ r : Fin (D.dim0 j₀),
          (D.action false (t.δ c b)).unop (w0 r c) ⊗ₜ[R] basis0 D j₀ r +
        ∑ s : Fin (D.dim1 j₀),
          (((t.deg b).negOnePow : ℤ) • (D.action false (t.δ c b)).unop (w1 s c)) ⊗ₜ[R]
            basis1 D j₀ s := fun c ↦ by
      simp only [w, map_add, map_sum]
      congr 1
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        dsimp only [basis0]
        rw [psGraphMod_smul_sliceD1_tmul n j₀ (t.δ_mem c b) (w0 r c)
          (putV_mem_degSub_zero D j₀ _), mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul]
        exact congrArg (_ ⊗ₜ[R] ·) (projV_putV D j₀ _ _)
      · refine Finset.sum_congr rfl fun s _ ↦ ?_
        dsimp only [basis1]
        rw [psGraphMod_smul_sliceD1_tmul n j₀ (t.δ_mem c b) _ (putV_mem_degSub_one D j₀ _),
          mul_one, fd_negOnePow_sub_add_one, map_zsmul, TensorProduct.smul_tmul', smul_smul]
        have hs : -(((t.deg c).negOnePow : ℤ) * ((t.deg b).negOnePow : ℤ)) *
            -((t.deg c).negOnePow : ℤ) = ((t.deg b).negOnePow : ℤ) := by
          calc
            _ = (((t.deg c).negOnePow : ℤ) * ((t.deg c).negOnePow : ℤ)) *
                ((t.deg b).negOnePow : ℤ) := by ring
            _ = ((t.deg b).negOnePow : ℤ) := by rw [dSign_sq, one_mul]
        rw [hs]
        exact congrArg (_ ⊗ₜ[R] ·) (projV_putV D j₀ _ _)
    simp_rw [hterm, Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := Finset.univ) (t := (Finset.univ : Finset (Fin (D.dim0 j₀)))),
      Finset.sum_comm (s := Finset.univ) (t := (Finset.univ : Finset (Fin (D.dim1 j₀))))]
    refine (congrArg₂ (· + ·) ?_ ?_).trans
      ((map_projV_right_expand D j₀ (z b)).symm.trans (hz_projR b))
    · refine Finset.sum_congr rfl fun r _ ↦ by rw [← TensorProduct.sum_tmul, hw0_eq r b]
    · refine Finset.sum_congr rfl fun s _ ↦ by
        rw [← TensorProduct.sum_tmul, ← Finset.smul_sum, hw1_eq s b, smul_smul, dSign_sq, one_zsmul]

private lemma psGraphMod_fdTest2_acyclic (n : ℕ) (i₀ : Fin 8) (t : P1Test R false)
    (ht : letI : Quiver.{0} (Fin 8) := p1DiagQuiver false
      (twistHomCx ((graphRaw R n).toDGMod false (graphRaw_closed R false n)) t).Acyclic) :
    (fdTwistHomCx (psGraphMod R n) (fdTest2 R i₀ t)).Acyclic := by
  let _ : Quiver.{0} (Fin 8) := p1DiagQuiver false
  let D := graphRaw R n
  refine psGraphMod_fdTwistHomCx_acyclic_of_sum n (fdTest2 R i₀ t) fun m z hz hdz ↦ ?_
  have hz_projR : ∀ (a : Fin t.size) (φ : D.Carrier →ₗ[R] R),
      D.projV (t.v a) (contractL φ (z a)) = contractL φ (z a) := fun a φ ↦ by
    have h : rightMulLin (psGraphMod R n)
        ((puncturedSquareFD R).idem (finProdFinEquiv (i₀, t.v a) : Fin 64)) (z a) = z a :=
      (hz a).2
    rw [psGraphMod_smul_idem] at h
    have hcomm : ∀ u : D.Carrier ⊗[R] D.Carrier,
        D.projV (t.v a) (contractL φ u) =
          contractL φ (TensorProduct.map LinearMap.id (D.projV (t.v a)) u) := fun u ↦ by
      induction u using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul x y => simp [contractL_tmul]
    conv_lhs => rw [← h]
    rw [hcomm, show TensorProduct.map LinearMap.id (D.projV (t.v a))
        (TensorProduct.map ((graphRaw R n).projV i₀) ((graphRaw R n).projV (t.v a)) (z a)) =
        TensorProduct.map ((graphRaw R n).projV i₀) ((graphRaw R n).projV (t.v a)) (z a) from
      tmap_projV_idem_right D i₀ (t.v a) (z a), h]
  have hz_projL : ∀ a : Fin t.size,
      TensorProduct.map (D.projV i₀) LinearMap.id (z a) = z a := fun a ↦ by
    have h : rightMulLin (psGraphMod R n)
        ((puncturedSquareFD R).idem (finProdFinEquiv (i₀, t.v a) : Fin 64)) (z a) = z a :=
      (hz a).2
    rw [psGraphMod_smul_idem] at h
    exact (congrArg _ h.symm).trans ((tmap_projV_idem_left D i₀ (t.v a) (z a)).trans h)
  have hw0_ex : ∀ r : Fin (D.dim0 i₀), ∃ w0 : Fin t.size → D.Carrier,
      (∀ a, w0 a ∈ D.degSub (t.deg a + m) ∧ D.projV (t.v a) (w0 a) = w0 a) ∧
      ∀ b, ∑ c, (D.action false (t.δ c b)).unop (w0 c) = contractL (coord0 D i₀ r) (z b) := by
    intro r
    refine exists_sum_act_of_twistHomCx_acyclic n t ht m (fun a ↦ contractL (coord0 D i₀ r) (z a))
      ?_ fun b ↦ ?_
    · intro a
      refine ⟨?_, hz_projR a _⟩
      have hm := contractL_mem_degSub n 0 (coord0 D i₀ r) (coord0_eq_zero_of_ne D i₀ r) (hz a).1
      rwa [sub_zero] at hm
    have h := congrArg (contractL (coord0 D i₀ r)) (hdz b)
    rw [map_sum, map_zero] at h
    refine (Finset.sum_congr rfl fun c _ ↦ ?_).symm.trans h
    exact contractL_smul_sliceD2 n i₀ (t.δ c b) (coord0 D i₀ r)
      (fun x ↦ by simp [coord0, P1ZeroDiffRaw.projV]) (z c)
  have hw1_ex : ∀ s : Fin (D.dim1 i₀), ∃ w1 : Fin t.size → D.Carrier,
      (∀ a, w1 a ∈ D.degSub (t.deg a + (m - 1)) ∧ D.projV (t.v a) (w1 a) = w1 a) ∧
      ∀ b, ∑ c, (D.action false (t.δ c b)).unop (w1 c) = contractL (coord1 D i₀ s) (z b) := by
    intro s
    refine exists_sum_act_of_twistHomCx_acyclic n t ht (m - 1)
      (fun a ↦ contractL (coord1 D i₀ s) (z a)) ?_ fun b ↦ ?_
    · intro a
      refine ⟨?_, hz_projR a _⟩
      have hm := contractL_mem_degSub n 1 (coord1 D i₀ s) (coord1_eq_zero_of_ne D i₀ s) (hz a).1
      convert hm using 2; change t.deg a + (m - 1 + 1) = t.deg a + (m + 1) - 1; omega
    have h := congrArg (contractL (coord1 D i₀ s)) (hdz b)
    rw [map_sum, map_zero] at h
    refine (Finset.sum_congr rfl fun c _ ↦ ?_).symm.trans h
    exact contractL_smul_sliceD2 n i₀ (t.δ c b) (coord1 D i₀ s)
      (fun x ↦ by simp [coord1, P1ZeroDiffRaw.projV]) (z c)
  choose w0 hw0_mem hw0_eq using hw0_ex
  choose w1 hw1_mem hw1_eq using hw1_ex
  let w : Fin t.size → (psGraphMod R n).M := fun a ↦
    ∑ r : Fin (D.dim0 i₀), basis0 D i₀ r ⊗ₜ[R] w0 r a +
    ∑ s : Fin (D.dim1 i₀), basis1 D i₀ s ⊗ₜ[R] w1 s a
  refine ⟨w, ?_, ?_⟩
  · intro (a : Fin t.size)
    refine ⟨?_, ?_⟩
    · refine add_mem (Submodule.sum_mem _ fun r _ ↦ ?_) (Submodule.sum_mem _ fun s _ ↦ ?_)
      · have hm := dgExtTmul_mem (graphModPin R n) (graphModPin R n)
          (putV_mem_degSub_zero D i₀ (Pi.single r 1)) (hw0_mem r a).1
        rwa [zero_add] at hm
      · have hm := dgExtTmul_mem (graphModPin R n) (graphModPin R n)
          (putV_mem_degSub_one D i₀ (Pi.single s 1)) (hw1_mem s a).1
        rwa [show (1 : ℤ) + (t.deg a + (m - 1)) = t.deg a + m by omega] at hm
    · change rightMulLin (psGraphMod R n)
          ((puncturedSquareFD R).idem (finProdFinEquiv (i₀, t.v a) : Fin 64)) (w a) = w a
      rw [psGraphMod_smul_idem]
      change TensorProduct.map (D.projV i₀) (D.projV (t.v a))
        (∑ r : Fin (D.dim0 i₀), basis0 D i₀ r ⊗ₜ[R] w0 r a +
         ∑ s : Fin (D.dim1 i₀), basis1 D i₀ s ⊗ₜ[R] w1 s a) = _
      simp only [map_add, map_sum, TensorProduct.map_tmul, basis0, basis1,
        projV_putV, (hw0_mem _ a).2, (hw1_mem _ a).2]; rfl
  · intro (b : Fin t.size)
    change ∑ c : Fin t.size, rightMulLin (psGraphMod R n) (psSliceD2 R i₀ (t.δ c b)) (w c) = z b
    have hterm : ∀ c : Fin t.size, rightMulLin (psGraphMod R n) (psSliceD2 R i₀ (t.δ c b)) (w c) =
        ∑ r : Fin (D.dim0 i₀),
          basis0 D i₀ r ⊗ₜ[R] (D.action false (t.δ c b)).unop (w0 r c) +
        ∑ s : Fin (D.dim1 i₀),
          basis1 D i₀ s ⊗ₜ[R] (D.action false (t.δ c b)).unop (w1 s c) := fun c ↦ by
      simp only [w, map_add, map_sum]
      congr 1
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [psGraphMod_smul_sliceD2_tmul n i₀ (t.δ c b) (basis0 D i₀ r) (w0 r c)]
        exact congrArg (· ⊗ₜ[R] _) (projV_putV D i₀ _ _)
      · refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [psGraphMod_smul_sliceD2_tmul n i₀ (t.δ c b) (basis1 D i₀ s) (w1 s c)]
        exact congrArg (· ⊗ₜ[R] _) (projV_putV D i₀ _ _)
    simp_rw [hterm, Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := Finset.univ) (t := (Finset.univ : Finset (Fin (D.dim0 i₀)))),
      Finset.sum_comm (s := Finset.univ) (t := (Finset.univ : Finset (Fin (D.dim1 i₀))))]
    refine (congrArg₂ (· + ·) ?_ ?_).trans
      ((map_projV_left_expand D i₀ (z b)).symm.trans (hz_projL b))
    · refine Finset.sum_congr rfl fun r _ ↦ by rw [← TensorProduct.tmul_sum, hw0_eq r b]
    · refine Finset.sum_congr rfl fun s _ ↦ by rw [← TensorProduct.tmul_sum, hw1_eq s b]

variable (R)

/-- `psGraphMod R n` has acyclic `fdTwistHomCx` against every test in `psTestsU R`. -/
theorem psGraphMod_twistHomCx_U_acyclic (n : ℕ) (k : (Fin 10 × Fin 8) ⊕ (Fin 8 × Fin 10)) :
    (fdTwistHomCx (psGraphMod R n) (psTestsU R k)).Acyclic := by
  rcases k with ⟨k, j₀⟩ | ⟨i₀, k⟩
  · exact psGraphMod_fdTest1_acyclic n (p1TestsU R false k) j₀
      (graphRaw_testsU_acyclic R false k n)
  · exact psGraphMod_fdTest2_acyclic n i₀ (p1TestsU R false k)
      (graphRaw_testsU_acyclic R false k n)

/-- `psGraphMod R (n + 1)` has acyclic `fdTwistHomCx` against every test in `psTestsV R`. -/
theorem psGraphMod_twistHomCx_V_succ_acyclic (n : ℕ)
    (k : ((Fin 10 ⊕ Fin 2) × Fin 8) ⊕ (Fin 8 × (Fin 10 ⊕ Fin 2))) :
    (fdTwistHomCx (psGraphMod R (n + 1)) (psTestsV R k)).Acyclic := by
  rcases k with ⟨k, j₀⟩ | ⟨i₀, k⟩
  · exact psGraphMod_fdTest1_acyclic (n + 1) (p1TestsV R false k) j₀
      (graphRaw_testsV_succ_acyclic R false k n)
  · exact psGraphMod_fdTest2_acyclic (n + 1) i₀ (p1TestsV R false k)
      (graphRaw_testsV_succ_acyclic R false k n)

/-- `psGraphMod R (n + 1)` has acyclic `fdTwistHomCx` against every test in `psTestsVU R`. -/
theorem psGraphMod_twistHomCx_VU_succ_acyclic (n : ℕ)
    (k : ((Fin 10 ⊕ Fin 2) × Fin 8) ⊕ (Fin 8 × Fin 10)) :
    (fdTwistHomCx (psGraphMod R (n + 1)) (psTestsVU R k)).Acyclic := by
  rcases k with ⟨k, j₀⟩ | ⟨i₀, k⟩
  · exact psGraphMod_fdTest1_acyclic (n + 1) (p1TestsV R false k) j₀
      (graphRaw_testsV_succ_acyclic R false k n)
  · exact psGraphMod_fdTest2_acyclic (n + 1) i₀ (p1TestsU R false k)
      (graphRaw_testsU_acyclic R false k (n + 1))

/-- For every `n : ℕ`, `psGraphMod R n` lifts along `derivedRestriction (psLocUHom R)`. -/
theorem exists_psGraphMod_locU_iso (n : ℕ) :
    ∃ Z, Nonempty ((derivedRestriction (psLocUHom R)).obj Z ≅
      (toDerivedCategory' (puncturedSquareFD R).toDGA).obj (psGraphMod R n)) :=
  (exists_derivedRestriction_fdDrin_iso_iff (puncturedSquareFD R) (psTestsU R) _).mp
    (psGraphMod_twistHomCx_U_acyclic R n)

/-- For every `n : ℕ`, `psGraphMod R (n + 1)` lifts along `derivedRestriction (psLocVHom R)`. -/
theorem exists_psGraphMod_succ_locV_iso (n : ℕ) :
    ∃ Z, Nonempty ((derivedRestriction (psLocVHom R)).obj Z ≅
      (toDerivedCategory' (puncturedSquareFD R).toDGA).obj (psGraphMod R (n + 1))) :=
  (exists_derivedRestriction_fdDrin_iso_iff (puncturedSquareFD R) (psTestsV R) _).mp
    (psGraphMod_twistHomCx_V_succ_acyclic R n)

/-- `psGraphMod R n` is shift-orthogonal to every compact generator of the kernel of `psLocUHom`. -/
theorem psGraphMod_local_U (n : ℕ) (k : (Fin 10 × Fin 8) ⊕ (Fin 8 × Fin 10)) :
    ShiftOrthogonal
      ((toDerivedCategory' (puncturedSquareFD R).toDGA).obj
        (TwistCol.module (psTestsU R k).toTwistCol))
      ((toDerivedCategory' (puncturedSquareFD R).toDGA).obj (psGraphMod R n)) :=
  (fdDrinHom_shiftOrthogonal_iff (puncturedSquareFD R) (psTestsU R) _).mpr
    (exists_psGraphMod_locU_iso R n) k

/-- `psGraphMod R (n + 1)` is shift-orthogonal to every compact generator of the kernel of
`psLocVHom`. -/
theorem psGraphMod_succ_local_V (n : ℕ)
    (k : ((Fin 10 ⊕ Fin 2) × Fin 8) ⊕ (Fin 8 × (Fin 10 ⊕ Fin 2))) :
    ShiftOrthogonal
      ((toDerivedCategory' (puncturedSquareFD R).toDGA).obj
        (TwistCol.module (psTestsV R k).toTwistCol))
      ((toDerivedCategory' (puncturedSquareFD R).toDGA).obj (psGraphMod R (n + 1))) :=
  (fdDrinHom_shiftOrthogonal_iff (puncturedSquareFD R) (psTestsV R) _).mpr
    (exists_psGraphMod_succ_locV_iso R n) k

end GraphLocality

end IntegralARC.PuncturedSquare
