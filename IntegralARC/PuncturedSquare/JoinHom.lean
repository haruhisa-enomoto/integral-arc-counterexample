/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.PuncturedSquare.PSTheta

/-! # Derived morphisms on the punctured square `C` (Lemma 4.2)

Over any field `k : Type` `[Field k]`, let `C = (puncturedSquareFD k).toDGA` be the punctured
pushout square DG algebra `(A ⊗ A₀) ∪_{A₀ ⊗ A₀} (A₀ ⊗ A)` and `Y_i = psGraphMod k i` the
restricted exterior product `L_i ⊠ L_i` along `psProjAA k : C → A ⊗ A`.

This file builds on `IntegralARC.PuncturedSquare.PSTheta` (which defines `PSTheta` and proves
`psThetaProj_cohomologyMap_bijective`, the exterior-product Künneth helpers, and
`tensorPreservesQuasiIso_psThetaIncl`) to prove:
- K-flatness of the pushout inclusions `D, C₁, C₂ → C` (`tensorPreservesQuasiIso_psInclD/1/2`).
- Lemma 4.2 (`\label{join}`):
  1. `psGraphMod_hom_subsingleton_ne`: for `i ≠ j` and all `l : ℤ`, `Hom_{D(C)}(Y_i, Y_j⟦l⟧) = 0`.
  2. `psGraphMod_hom_subsingleton_diag`: for `i : ℕ` and `l ≠ 0, 3`, `Hom_{D(C)}(Y_i, Y_i⟦l⟧) = 0`.
  3. `psGraphMod_scalarEnd_bijective`: `k → End_{D(C)}(Y_i)` via `c ↦ dgSmulR k c (Y_i)` is bijective.
  4. `psOmegaRes` and `psOmegaRes_bijective`: the `ω`-restriction map `Hom_{D(C)}(Y_i, Y_j⟦3⟧) → k`
     (defined via the 1-arrow cone extension `C⟨θ⟩` with `|θ| = -3`, `dθ = psOmega`, which is
     quasi-isomorphic to `A ⊗ A` via `psThetaProj`) is bijective when `i = j`.
-/

@[expose] public noncomputable section

namespace IntegralARC.PuncturedSquare

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated
open TauCeti TauCeti.PathAlgebra MulOpposite
open DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule DifferentialGraded.Bimodule
open IntegralARC.Lift IntegralARC.ProjectiveLine IntegralARC.Kernel
open scoped TensorProduct DirectSum GradedTensorProduct BigOperators

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

local instance (priority := high) jhModHigh' {R : Type 0} [CommRing R]
    {A : DifferentialGradedAlgebra.{0, 0} R} (M : DifferentialGradedModule.{0, 0, 0} A) :
    Module R M.M := M.module

local instance (priority := high) jhAlgModHigh' {R : Type 0} [CommRing R]
    (A : DifferentialGradedAlgebra.{0, 0} R) :
    Module R A.A := A.isAlg.toModule

section PSLeftKFlat

variable (k : Type) [Field k]

/-- Left multiplication by `aaSub k false false` commutes with every `aaProj k a b`. -/
lemma aaProj_mul_ff_left (a b : Bool) {u v : (p1AA k).A} (hu : u ∈ aaSub k false false) :
    aaProj k a b (u * v) = u * aaProj k a b v := by
  conv_lhs => rw [← aaProj_sum k v]
  simp only [mul_add, map_add]
  have h1 := aaSub_mul_ff_ff k hu ⟨v, rfl⟩
  have h2 := aaSub_mul_ff_tf k hu ⟨v, rfl⟩
  have h3 := aaSub_mul_ff_ft k hu ⟨v, rfl⟩
  have h4 := aaSub_mul_ff_tt k hu ⟨v, rfl⟩
  cases a <;> cases b
  · rw [@aaProj_eq_self_of_mem k _ false false _ h1,
      @aaProj_eq_zero_of_ne k _ false false true false (by decide) _ h2,
      @aaProj_eq_zero_of_ne k _ false false false true (by decide) _ h3,
      @aaProj_eq_zero_of_ne k _ false false true true (by decide) _ h4,
      add_zero, add_zero, add_zero]
  · rw [@aaProj_eq_zero_of_ne k _ false true false false (by decide) _ h1,
      @aaProj_eq_zero_of_ne k _ false true true false (by decide) _ h2,
      @aaProj_eq_self_of_mem k _ false true _ h3,
      @aaProj_eq_zero_of_ne k _ false true true true (by decide) _ h4,
      zero_add, zero_add, add_zero]
  · rw [@aaProj_eq_zero_of_ne k _ true false false false (by decide) _ h1,
      @aaProj_eq_self_of_mem k _ true false _ h2,
      @aaProj_eq_zero_of_ne k _ true false false true (by decide) _ h3,
      @aaProj_eq_zero_of_ne k _ true false true true (by decide) _ h4,
      zero_add, add_zero, add_zero]
  · rw [@aaProj_eq_zero_of_ne k _ true true false false (by decide) _ h1,
      @aaProj_eq_zero_of_ne k _ true true true false (by decide) _ h2,
      @aaProj_eq_zero_of_ne k _ true true false true (by decide) _ h3,
      @aaProj_eq_self_of_mem k _ true true _ h4,
      zero_add, zero_add, zero_add]

lemma aaSub_mul_ff_any {a b : Bool} {u v : (p1AA k).A}
    (hu : u ∈ aaSub k false false) (hv : v ∈ aaSub k a b) : u * v ∈ aaSub k a b := by
  cases a <;> cases b
  · exact aaSub_mul_ff_ff k hu hv
  · exact aaSub_mul_ff_ft k hu hv
  · exact aaSub_mul_ff_tf k hu hv
  · exact aaSub_mul_ff_tt k hu hv

lemma aaSub_mul_any_ff {a b : Bool} {u v : (p1AA k).A}
    (hu : u ∈ aaSub k a b) (hv : v ∈ aaSub k false false) : u * v ∈ aaSub k a b := by
  cases a <;> cases b
  · exact aaSub_mul_ff_ff k hu hv
  · exact aaSub_mul_ft_ff k hu hv
  · exact aaSub_mul_tf_ff k hu hv
  · exact aaSub_mul_tt_ff k hu hv

/-- For each `(a, b)`, `aaProj k a b ∘ d` squares to `0` on `aaSub k a b`. -/
lemma aaProj_d_sq (a b : Bool) (z : aaSub k a b) :
    aaProj k a b ((p1AA k).d (aaProj k a b ((p1AA k).d z.1))) = 0 := by
  have hsum := aaProj_sum k ((p1AA k).d z.1)
  have hdd : (p1AA k).d ((p1AA k).d z.1) = 0 := LinearMap.congr_fun (p1AA k).d_comp_d z.1
  have hd := congrArg (fun u ↦ aaProj k a b ((p1AA k).d u)) hsum
  simp only [map_add, hdd, map_zero] at hd
  cases a <;> cases b
  · rw [aaProj_d_eq_zero k (Or.inl ⟨rfl, rfl⟩) z.2,
      aaProj_d_eq_zero k (Or.inr (Or.inl ⟨rfl, rfl⟩)) z.2,
      aaProj_d_eq_zero k (Or.inl ⟨rfl, rfl⟩) z.2] at hd; simpa using hd
  · rw [aaProj_d_eq_zero k (Or.inr (Or.inl ⟨rfl, rfl⟩)) ⟨_, rfl⟩,
      aaProj_d_eq_zero k (Or.inl ⟨rfl, rfl⟩) z.2,
      aaProj_d_eq_zero k (Or.inl ⟨rfl, rfl⟩) z.2] at hd; simpa using hd
  · rw [aaProj_d_eq_zero k (Or.inl ⟨rfl, rfl⟩) ⟨_, rfl⟩,
      aaProj_d_eq_zero k (Or.inr (Or.inl ⟨rfl, rfl⟩)) z.2,
      aaProj_d_eq_zero k (Or.inr (Or.inl ⟨rfl, rfl⟩)) z.2] at hd; simpa using hd
  · rw [aaProj_d_eq_zero k (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)) z.2,
      aaProj_d_eq_zero k (Or.inr (Or.inl ⟨rfl, rfl⟩)) ⟨_, rfl⟩,
      aaProj_d_eq_zero k (Or.inl ⟨rfl, rfl⟩) ⟨_, rfl⟩] at hd; simpa using hd

/-- `aaSub k a b` as a DG `(degreeZero k k)`-module with differential `aaProj k a b ∘ d`. -/
def aaSubDGMod (a b : Bool) : DifferentialGradedModule.{0, 0, 0} (degreeZero k k) :=
  letI := idemSubDecomposition k (p1AA k).grading (aaSub k a b) (aaProj k a b)
    (fun x ↦ ⟨x, rfl⟩) (fun _ hx ↦ aaProj_eq_self_of_mem k hx)
    (fun n x hx ↦ aaProj_mem_grading k a b n x hx)
  mkDegZeroMod k (aaSub k a b)
    (fun n ↦ ((p1AA k).grading n).comap (aaSub k a b).subtype)
    { toFun := fun t ↦ PSAlg.aaSubMk k a b ((p1AA k).d t.1)
      map_add' := fun _ _ ↦ Subtype.ext (by simp [PSAlg.aaSubMk_val, map_add])
      map_smul' := fun _ _ ↦ Subtype.ext (by simp [PSAlg.aaSubMk_val, map_smul]) }
    (LinearMap.ext fun t ↦ Subtype.ext (aaProj_d_sq k a b t))
    (fun n t ht ↦ aaProj_mem_grading k a b (n + 1) _ ((p1AA k).d_mem n t.1 ht))

/-- `aaSub k a b` as a DG `(D, k)`-bimodule via left multiplication by `mapD`. -/
def aaSubLeftBimD (a b : Bool) :
    Bimodule ((p1DiagFD k).toDGA.tensorProduct (p1DiagFD k).toDGA) (degreeZero k k) :=
  let mapD := DifferentialGradedAlgebra.tensorHomPair (p1ForgetHom k) (p1ForgetHom k)
  let act : ((p1DiagFD k).toDGA.tensorProduct (p1DiagFD k).toDGA).A →ₗ[k]
      Module.End k (aaSubDGMod k a b).M :=
    { toFun := fun z ↦
        { toFun := fun t ↦ ⟨mapD.toAlgebraHom z * t.1, aaSub_mul_ff_any k (mapD_mem_aaSubFF k z) t.2⟩
          map_add' := fun t₁ t₂ ↦ Subtype.ext (by
            change mapD.toAlgebraHom z * (t₁.1 + t₂.1) = _; exact mul_add _ _ _)
          map_smul' := fun r t ↦ Subtype.ext (by
            change mapD.toAlgebraHom z * (r • t.1) = _; exact mul_smul_comm _ _ _) }
      map_add' := fun z₁ z₂ ↦ LinearMap.ext fun t ↦ Subtype.ext (by
        change mapD.toAlgebraHom (z₁ + z₂) * t.1 = _; rw [map_add, add_mul]; rfl)
      map_smul' := fun r z ↦ LinearMap.ext fun t ↦ Subtype.ext (by
        change mapD.toAlgebraHom (r • z) * t.1 = _; rw [map_smul, smul_mul_assoc]; rfl) }
  mkLeftBim k (aaSubDGMod k a b) act
    (fun n p z t hz ht ↦ by
      have h := SetLike.GradedMul.mul_mem (mapD.map_grading n z hz) ht
      rwa [show n + p = p + n by omega] at h)
    (fun t ↦ Subtype.ext (by change mapD.toAlgebraHom 1 * t.1 = t.1; rw [map_one, one_mul]))
    (fun z₁ z₂ t ↦ Subtype.ext (by
      change mapD.toAlgebraHom (z₁ * z₂) * t.1 = _; rw [map_mul, mul_assoc]; rfl))
    (fun n z t hz ↦ by
      let := (aaSubDGMod k a b).decomposition
      induction t using DirectSum.Decomposition.inductionOn (aaSubDGMod k a b).grading with
      | zero => exact (map_zero _).trans (by
          change (0 : (aaSubDGMod k a b).M) = _ - _
          rw [map_zero, map_zero, map_zero, smul_zero, sub_self])
      | add t₁ t₂ h₁ h₂ => simp only [map_add, smul_add, h₁, h₂]; abel
      | @homogeneous m t =>
        apply Subtype.ext
        have hl := (p1AA k).leibniz n m (mapD.toAlgebraHom z) t.1.1 (mapD.map_grading n z hz) t.2
        have hdz : (p1AA k).d (mapD.toAlgebraHom z) = mapD.toAlgebraHom
            (((p1DiagFD k).toDGA.tensorProduct (p1DiagFD k).toDGA).d z) := (mapD.map_d z).symm
        change mapD.toAlgebraHom (((p1DiagFD k).toDGA.tensorProduct (p1DiagFD k).toDGA).d z) * t.1.1 =
          aaProj k a b ((p1AA k).d (mapD.toAlgebraHom z * t.1.1)) -
            (n.negOnePow : ℤ) • (mapD.toAlgebraHom z * aaProj k a b ((p1AA k).d t.1.1))
        rw [hl, map_add, map_zsmul, hdz]
        have hm1 : mapD.toAlgebraHom (((p1DiagFD k).toDGA.tensorProduct (p1DiagFD k).toDGA).d z) ∈
            aaSub k false false := mapD_mem_aaSubFF k _
        have hm2 : mapD.toAlgebraHom z ∈ aaSub k false false := mapD_mem_aaSubFF k z
        rw [@aaProj_eq_self_of_mem k _ a b _ (aaSub_mul_ff_any k hm1 t.1.2),
          aaProj_mul_ff_left k a b hm2, add_sub_cancel_right])

lemma aaSubLeftBimD_leftActionTotal (a b : Bool)
    (z : ((p1DiagFD k).toDGA.tensorProduct (p1DiagFD k).toDGA).A) (t : (aaSubDGMod k a b).M) :
    leftActionTotal ((p1DiagFD k).toDGA.tensorProduct (p1DiagFD k).toDGA) (degreeZero k k)
      (aaSubLeftBimD k a b).rightModule (aaSubLeftBimD k a b).leftAction.val z t =
      ⟨(DifferentialGradedAlgebra.tensorHomPair (p1ForgetHom k) (p1ForgetHom k)).toAlgebraHom z * t.1,
        aaSub_mul_ff_any k (mapD_mem_aaSubFF k z) t.2⟩ := by
  dsimp only [aaSubLeftBimD]
  exact mkLeftBim_leftActionTotal k (aaSubDGMod k a b) _ _ _ _ _ z t

lemma isLeftKFlat_aaSubLeftBimD_tt : IsLeftKFlat k (aaSubLeftBimD k true true) := by
  let D := (p1DiagFD k).toDGA.tensorProduct (p1DiagFD k).toDGA
  let e44D : D.A := ((p1DiagFD k).tensorFD (p1DiagFD k)).idem (finProdFinEquiv ((4 : Fin 8), (4 : Fin 8)) : Fin 64)
  let e55D : D.A := ((p1DiagFD k).tensorFD (p1DiagFD k)).idem (finProdFinEquiv ((5 : Fin 8), (5 : Fin 8)) : Fin 64)
  have he44 : e44D = GradedTensorProduct.of k (p1DiagFD k).toDGA.grading (p1DiagFD k).toDGA.grading
      ((p1DiagFD k).idem (4 : Fin 8) ⊗ₜ[k] (p1DiagFD k).idem (4 : Fin 8)) := by
    have h := finProdFinEquiv.symm_apply_apply ((4 : Fin 8), (4 : Fin 8))
    change GradedTensorProduct.of k (p1DiagFD k).toDGA.grading (p1DiagFD k).toDGA.grading
      ((p1DiagFD k).idem (finProdFinEquiv.symm (finProdFinEquiv ((4 : Fin 8), (4 : Fin 8)))).1 ⊗ₜ[k]
        (p1DiagFD k).idem (finProdFinEquiv.symm (finProdFinEquiv ((4 : Fin 8), (4 : Fin 8)))).2) = _
    rw [h]
  have he55 : e55D = GradedTensorProduct.of k (p1DiagFD k).toDGA.grading (p1DiagFD k).toDGA.grading
      ((p1DiagFD k).idem (5 : Fin 8) ⊗ₜ[k] (p1DiagFD k).idem (5 : Fin 8)) := by
    have h := finProdFinEquiv.symm_apply_apply ((5 : Fin 8), (5 : Fin 8))
    change GradedTensorProduct.of k (p1DiagFD k).toDGA.grading (p1DiagFD k).toDGA.grading
      ((p1DiagFD k).idem (finProdFinEquiv.symm (finProdFinEquiv ((5 : Fin 8), (5 : Fin 8)))).1 ⊗ₜ[k]
        (p1DiagFD k).idem (finProdFinEquiv.symm (finProdFinEquiv ((5 : Fin 8), (5 : Fin 8)))).2) = _
    rw [h]
  let L := leftIdemDGMod k e44D (((p1DiagFD k).tensorFD (p1DiagFD k)).idem_self _)
    (((p1DiagFD k).tensorFD (p1DiagFD k)).idem_deg0 _) (((p1DiagFD k).tensorFD (p1DiagFD k)).idem_d _)
  let R55 := rightIdemDGMod k e55D (((p1DiagFD k).tensorFD (p1DiagFD k)).idem_self _)
    (((p1DiagFD k).tensorFD (p1DiagFD k)).idem_deg0 _) (((p1DiagFD k).tensorFD (p1DiagFD k)).idem_d _)
  let V := DifferentialGradedModule.shift R55 2
  let M := leftIdemTensorBim k e44D (((p1DiagFD k).tensorFD (p1DiagFD k)).idem_self _)
    (((p1DiagFD k).tensorFD (p1DiagFD k)).idem_deg0 _) (((p1DiagFD k).tensorFD (p1DiagFD k)).idem_d _) V
  let mapD := DifferentialGradedAlgebra.tensorHomPair (p1ForgetHom k) (p1ForgetHom k)
  let eL : leftIdemSub k (A := D)
      (GradedTensorProduct.of k (p1DiagFD k).toDGA.grading (p1DiagFD k).toDGA.grading
        ((p1DiagFD k).idem (4 : Fin 8) ⊗ₜ[k] (p1DiagFD k).idem (4 : Fin 8))) ≃ₗ[k] L.M :=
    (LinearEquiv.ofEq _ _ (congrArg (leftIdemSub k) he44.symm)).trans
      (LinearEquiv.ofEq _ _ (modIdemSub_regular_eq k e44D).symm)
  let eR : rightIdemSub k (A := D)
      (GradedTensorProduct.of k (p1DiagFD k).toDGA.grading (p1DiagFD k).toDGA.grading
        ((p1DiagFD k).idem (5 : Fin 8) ⊗ₜ[k] (p1DiagFD k).idem (5 : Fin 8))) ≃ₗ[k] V.M :=
    LinearEquiv.ofEq _ _ (congrArg (rightIdemSub k) he55.symm)
  let eDom := TensorProduct.congr eL eR
  let φ : L.M ⊗[k] V.M →ₗ[k] (aaSubDGMod k true true).M := (aaSubTTMul k).comp eDom.symm.toLinearMap
  have hφ_tmul : ∀ (u : L.M) (v : V.M),
      (φ (u ⊗ₜ[k] v)).1 = mapD.toAlgebraHom u.1 * p1EtaEta k * mapD.toAlgebraHom v.1 := fun _ _ ↦ rfl
  let fBim : M ⟶ aaSubLeftBimD k true true := mkLeftBimHom k φ
    (fun n w hw ↦ by
      change w ∈ dgExtGrading L V n at hw
      refine Submodule.span_induction (p := fun t _ ↦ φ t ∈ (aaSubDGMod k true true).grading n) ?_
        (by rw [map_zero φ]; exact zero_mem _)
        (fun a b _ _ ha hb ↦ by rw [map_add φ]; exact add_mem ha hb)
        (fun r a _ ha ↦ by rw [map_smul φ]; exact Submodule.smul_mem _ r ha) hw
      rintro _ ⟨i, j, u, v, hu, hv, rfl, rfl⟩
      change (φ (u ⊗ₜ[k] v)).1 ∈ (p1AA k).grading (i + j)
      rw [hφ_tmul]
      have h := SetLike.GradedMul.mul_mem
        (SetLike.GradedMul.mul_mem (mapD.map_grading i u.1 hu) (p1EtaEta_mem_grading k))
        (mapD.map_grading (j + 2) v.1 hv)
      rwa [show i + -2 + (j + 2) = i + j by omega] at h)
    (fun w ↦ by
      change φ (dgExtDifferential L V (w : L.M ⊗[k] V.M)) = (aaSubDGMod k true true).d (φ w)
      induction (w : L.M ⊗[k] V.M) using TensorProduct.inductionOn with
      | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
      | tmul u v =>
        induction u using DirectSum.Decomposition.inductionOn L.grading with
        | zero => rw [TensorProduct.zero_tmul, map_zero, map_zero, map_zero]
        | add a b ha hb => rw [TensorProduct.add_tmul, map_add, map_add, map_add, map_add, ha, hb]
        | @homogeneous i u =>
          induction v using DirectSum.Decomposition.inductionOn V.grading with
          | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero, map_zero]
          | add a b ha hb => rw [TensorProduct.tmul_add, map_add, map_add, map_add, map_add, ha, hb]
          | @homogeneous j v =>
            apply Subtype.ext
            rw [dgExtDifferential_tmul L V i u v.1, map_add φ, map_zsmul φ]
            have h1 := (p1AA k).leibniz i (-2 + (j + 2)) (mapD.toAlgebraHom u.1.1)
              (p1EtaEta k * mapD.toAlgebraHom v.1.1) (mapD.map_grading i u.1.1 u.2)
              (SetLike.GradedMul.mul_mem (p1EtaEta_mem_grading k) (mapD.map_grading (j + 2) v.1.1 v.2))
            have h2 := (p1AA k).leibniz (-2) (j + 2) (p1EtaEta k) (mapD.toAlgebraHom v.1.1)
              (p1EtaEta_mem_grading k) (mapD.map_grading (j + 2) v.1.1 v.2)
            have hkill : aaProj k true true (mapD.toAlgebraHom u.1.1 *
                ((p1AA k).d (p1EtaEta k) * mapD.toAlgebraHom v.1.1)) = 0 := by
              have hu_ff : mapD.toAlgebraHom u.1.1 ∈ aaSub k false false := mapD_mem_aaSubFF k _
              have hv_ff : mapD.toAlgebraHom v.1.1 ∈ aaSub k false false := mapD_mem_aaSubFF k _
              rw [aaProj_mul_ff_left k true true hu_ff]
              have hs := aaProj_sum k ((p1AA k).d (p1EtaEta k))
              rw [show aaProj k true true ((p1AA k).d (p1EtaEta k)) = 0 from aaProj_tt_d_etaEta k, add_zero] at hs
              rw [← hs, add_mul, add_mul, map_add, map_add,
                @aaProj_eq_zero_of_ne k _ true true false false (by decide) _ (aaSub_mul_ff_ff k ⟨_, rfl⟩ hv_ff),
                @aaProj_eq_zero_of_ne k _ true true true false (by decide) _ (aaSub_mul_tf_ff k ⟨_, rfl⟩ hv_ff),
                @aaProj_eq_zero_of_ne k _ true true false true (by decide) _ (aaSub_mul_ft_ff k ⟨_, rfl⟩ hv_ff),
                add_zero, add_zero, mul_zero]
            have hdu_ff : mapD.toAlgebraHom (D.d u.1.1) ∈ aaSub k false false := mapD_mem_aaSubFF k _
            have hu_ff : mapD.toAlgebraHom u.1.1 ∈ aaSub k false false := mapD_mem_aaSubFF k _
            have hv_ff : mapD.toAlgebraHom v.1.1 ∈ aaSub k false false := mapD_mem_aaSubFF k _
            have hdv_ff : mapD.toAlgebraHom (D.d v.1.1) ∈ aaSub k false false := mapD_mem_aaSubFF k _
            change (φ (L.d u.1 ⊗ₜ[k] v.1)).1 + (i.negOnePow : ℤ) • (φ (u.1 ⊗ₜ[k] V.d v.1)).1 =
              aaProj k true true ((p1AA k).d (φ (u.1 ⊗ₜ[k] v.1)).1)
            rw [hφ_tmul, hφ_tmul, hφ_tmul,
              mul_assoc (mapD.toAlgebraHom u.1.1) (p1EtaEta k) (mapD.toAlgebraHom v.1.1),
              h1, h2, show ((-2 : ℤ).negOnePow : ℤ) = 1 from by decide, one_zsmul,
              ← mapD.map_d u.1.1, ← mapD.map_d v.1.1, mul_add]
            simp only [map_add, map_zsmul, hkill, zero_add]
            rw [← mul_assoc (mapD.toAlgebraHom (D.d u.1.1)),
              ← mul_assoc (mapD.toAlgebraHom u.1.1),
              @aaProj_eq_self_of_mem k _ true true _ (aaSub_mul_tt_ff k (aaSub_mul_ff_tt k hdu_ff (p1EtaEta_mem k)) hv_ff),
              @aaProj_eq_self_of_mem k _ true true _ (aaSub_mul_tt_ff k (aaSub_mul_ff_tt k hu_ff (p1EtaEta_mem k)) hdv_ff)]
            have hneg2 : (2 : ℤ).negOnePow = 1 := by decide
            change mapD.toAlgebraHom (D.d u.1.1) * p1EtaEta k * mapD.toAlgebraHom v.1.1 +
              (i.negOnePow : ℤ) • (mapD.toAlgebraHom u.1.1 * p1EtaEta k *
                mapD.toAlgebraHom ((2 : ℤ).negOnePow • D.d v.1.1)) = _
            rw [hneg2, one_smul])
    (fun z w ↦ by
      induction (w : L.M ⊗[k] V.M) using TensorProduct.inductionOn with
      | add a b ha hb =>
        exact (congrArg φ (map_add _ a b)).trans ((map_add φ _ _).trans
          ((congrArg₂ (· + ·) ha hb).trans ((map_add _ _ _).symm.trans (congrArg _ (map_add φ a b).symm))))
      | tmul u v =>
        refine (congrArg φ (leftIdemTensorBim_leftActionTotal k e44D _ _ _ V z u v)).trans ?_
        have hact : leftActionTotal D (degreeZero k k) (aaSubLeftBimD k true true).rightModule
            (aaSubLeftBimD k true true).leftAction.val z (φ (u ⊗ₜ[k] v)) =
            ⟨mapD.toAlgebraHom z * (φ (u ⊗ₜ[k] v)).1, aaSub_mul_ff_tt k (mapD_mem_aaSubFF k z) (φ (u ⊗ₜ[k] v)).2⟩ :=
          aaSubLeftBimD_leftActionTotal k true true z (φ (u ⊗ₜ[k] v))
        refine Eq.trans ?_ hact.symm
        apply Subtype.ext
        have hlhs : (φ (⟨z * u.1, show z * u.1 * e44D = z * u.1 by rw [mul_assoc, show u.1 * e44D = u.1 from u.2]⟩ ⊗ₜ[k] v)).1 =
            mapD.toAlgebraHom (z * u.1) * p1EtaEta k * mapD.toAlgebraHom v.1 :=
          hφ_tmul ⟨z * u.1, _⟩ v
        change (φ (⟨z * u.1, _⟩ ⊗ₜ[k] v)).1 = mapD.toAlgebraHom z * (φ (u ⊗ₜ[k] v)).1
        rw [hlhs, hφ_tmul u v, map_mul]; simp only [mul_assoc])
  exact isLeftKFlat_of_bijective k fBim ((aaSubTT_mul_bijective k).comp eDom.symm.bijective)
    (isLeftKFlat_leftIdemTensorBim k e44D (((p1DiagFD k).tensorFD (p1DiagFD k)).idem_self _)
      (((p1DiagFD k).tensorFD (p1DiagFD k)).idem_deg0 _) (((p1DiagFD k).tensorFD (p1DiagFD k)).idem_d _) V
      (isBoundedDG_shift k (rightIdemDGMod_bounded k ((p1DiagFD k).tensorFD (p1DiagFD k))
        (finProdFinEquiv ((5 : Fin 8), (5 : Fin 8)) : Fin 64)) 2))

/-- Generic `k`-linear equiv for the right-pin multiplication
`(B₁ ⊗ A₀)(1 ⊗ e₄) ⊗ (e₅ A₀) →ₗ range (TensorProduct.map p₁ (pinProj true))`. -/
def leftIdemOneEquiv {A : DifferentialGradedAlgebra.{0, 0} k} :
    A.A ≃ₗ[k] leftIdemSub k (A := A) (1 : A.A) where
  toFun a := ⟨a, (mem_leftIdemSub k).mpr (mul_one a)⟩
  invFun u := u.1
  left_inv _ := rfl
  right_inv _ := Subtype.ext rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma p1Idem4_tensor_left (B : FiniteDirectedDGA k) :
    let A := B.toDGA.tensorProduct (p1DiagFD k).toDGA
    let e : A.A := GradedTensorProduct.of k B.toDGA.grading (p1DiagFD k).toDGA.grading
      (1 ⊗ₜ[k] (p1DiagFD k).idem (4 : Fin 8))
    e * e = e ∧ e ∈ A.grading 0 ∧ A.d e = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [gradedTensor_tmul_mul_tmul k (1 : B.toDGA.A)
      ⟨(p1DiagFD k).idem (4 : Fin 8), (p1DiagFD k).idem_deg0 (4 : Fin 8)⟩
      ⟨1, SetLike.GradedOne.one_mem⟩ ((p1DiagFD k).idem (4 : Fin 8))]
    simp [mul_one, (p1DiagFD k).idem_self (4 : Fin 8)]
  · exact DifferentialGradedAlgebra.tmul_mem_grading _ _ 0 0 _ _
      SetLike.GradedOne.one_mem ((p1DiagFD k).idem_deg0 (4 : Fin 8))
  · change DifferentialGradedAlgebra.tensorProductDifferential _ _ (1 ᵍ⊗ₜ[k] (p1DiagFD k).idem (4 : Fin 8)) = 0
    rw [DifferentialGradedAlgebra.tensorProductDifferential_tmul_aux _ _ 0
      ⟨1, SetLike.GradedOne.one_mem⟩ ((p1DiagFD k).idem (4 : Fin 8)),
      B.toDGA.d_one, (p1DiagFD k).idem_d (4 : Fin 8)]
    simp [GradedTensorProduct.tmul]

lemma p1Idem4_tensor_right (B : FiniteDirectedDGA k) :
    let A := (p1DiagFD k).toDGA.tensorProduct B.toDGA
    let e : A.A := GradedTensorProduct.of k (p1DiagFD k).toDGA.grading B.toDGA.grading
      ((p1DiagFD k).idem (4 : Fin 8) ⊗ₜ[k] 1)
    e * e = e ∧ e ∈ A.grading 0 ∧ A.d e = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [gradedTensor_tmul_mul_tmul k ((p1DiagFD k).idem (4 : Fin 8))
      ⟨1, SetLike.GradedOne.one_mem⟩
      ⟨(p1DiagFD k).idem (4 : Fin 8), (p1DiagFD k).idem_deg0 (4 : Fin 8)⟩ (1 : B.toDGA.A)]
    simp [mul_one, (p1DiagFD k).idem_self (4 : Fin 8)]
  · exact DifferentialGradedAlgebra.tmul_mem_grading _ _ 0 0 _ _
      ((p1DiagFD k).idem_deg0 (4 : Fin 8)) SetLike.GradedOne.one_mem
  · change DifferentialGradedAlgebra.tensorProductDifferential _ _ ((p1DiagFD k).idem (4 : Fin 8) ᵍ⊗ₜ[k] 1) = 0
    rw [DifferentialGradedAlgebra.tensorProductDifferential_tmul_aux _ _ 0
      ⟨(p1DiagFD k).idem (4 : Fin 8), (p1DiagFD k).idem_deg0 (4 : Fin 8)⟩ (1 : B.toDGA.A),
      (p1DiagFD k).idem_d (4 : Fin 8), B.toDGA.d_one]
    simp [GradedTensorProduct.tmul]

lemma aaSubFT_mul_bijective_gen (B₁ : FiniteDirectedDGA k)
    (φ₁ : B₁.toDGA.Hom (p1PinFD k).toDGA)
    (p₁ : Module.End k (p1PinFD k).toDGA.A) (hp₁ : ∀ x, p₁ (p₁ x) = p₁ x)
    (eφ₁ : B₁.toDGA.A ≃ₗ[k] LinearMap.range p₁)
    (heφ₁ : ∀ x, (eφ₁ x).1 = φ₁.toAlgebraHom x) :
    let e04 : (B₁.toDGA.tensorProduct (p1DiagFD k).toDGA).A :=
      GradedTensorProduct.of k B₁.toDGA.grading (p1DiagFD k).toDGA.grading
        (1 ⊗ₜ[k] (p1DiagFD k).idem (4 : Fin 8))
    let f : leftIdemSub k e04 ⊗[k] rightIdemSub k ((p1DiagFD k).idem (5 : Fin 8)) →ₗ[k]
        (p1AA k).A :=
      TensorProduct.lift
        { toFun := fun u ↦
            { toFun := fun v ↦
                (DifferentialGradedAlgebra.tensorHomPair φ₁ (p1ForgetHom k)).toAlgebraHom u.1 *
                  aaOf k (1 ⊗ₜ[k] (p1Eta k * (p1ForgetHom k).toAlgebraHom v.1))
              map_add' := fun v₁ v₂ ↦ by
                change _ * aaOf k (1 ⊗ₜ[k] (p1Eta k * (p1ForgetHom k).toAlgebraHom (v₁.1 + v₂.1))) = _
                rw [map_add, mul_add, TensorProduct.tmul_add, map_add, mul_add]
              map_smul' := fun r v ↦ by
                change _ * aaOf k (1 ⊗ₜ[k] (p1Eta k * (p1ForgetHom k).toAlgebraHom (r • v.1))) = _
                rw [map_smul, mul_smul_comm, TensorProduct.tmul_smul, map_smul, mul_smul_comm]; rfl }
          map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [map_add, add_mul]
          map_smul' := fun r _ ↦ LinearMap.ext fun _ ↦ by simp [map_smul, smul_mul_assoc] }
    Function.Injective f ∧ LinearMap.range f =
      (LinearMap.range (TensorProduct.map p₁ (pinProj k true))).map (aaOf k).toLinearMap := by
  intro e04 f
  let eL : B₁.toDGA.A ⊗[k] leftIdemSub k ((p1DiagFD k).idem (4 : Fin 8)) ≃ₗ[k] leftIdemSub k e04 :=
    (TensorProduct.congr (leftIdemOneEquiv k) (LinearEquiv.refl k _)).trans
      (leftIdemTensorEquiv k (1 : B₁.toDGA.A) ((p1DiagFD k).idem (4 : Fin 8))
        (mul_one 1) ((p1DiagFD k).idem_self (4 : Fin 8))
        SetLike.GradedOne.one_mem ((p1DiagFD k).idem_deg0 (4 : Fin 8)))
  let eRng := idemProdRangeEquiv k p₁ (pinProj k true) hp₁
    (fun x ↦ by rw [show pinProj k true (pinProj k true x) = (pinProj k true).comp (pinProj k true) x from rfl]; simp [pinProj_comp])
  let eTot : (B₁.toDGA.A ⊗[k] leftIdemSub k ((p1DiagFD k).idem (4 : Fin 8))) ⊗[k]
      rightIdemSub k ((p1DiagFD k).idem (5 : Fin 8)) ≃ₗ[k]
      LinearMap.range (TensorProduct.map p₁ (pinProj k true)) :=
    (TensorProduct.assoc k _ _ _).trans
      ((TensorProduct.congr eφ₁ (pinSplitEquiv k)).trans eRng)
  let eDom := TensorProduct.congr eL (LinearEquiv.refl k (rightIdemSub k ((p1DiagFD k).idem (5 : Fin 8))))
  have heq : f.comp eDom.toLinearMap =
      ((aaOf k).toLinearMap.comp (LinearMap.range (TensorProduct.map p₁ (pinProj k true))).subtype).comp
        eTot.toLinearMap := by
    refine TensorProduct.ext' fun u v ↦ ?_
    induction u using TensorProduct.inductionOn with
    | add u₁ u₂ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂]
    | tmul a b =>
      change (DifferentialGradedAlgebra.tensorHomPair φ₁ (p1ForgetHom k)).toAlgebraHom
          (a ᵍ⊗ₜ[k] b.1 : B₁.toDGA.grading ᵍ⊗[k] (p1DiagFD k).toDGA.grading) *
          aaOf k (1 ⊗ₜ[k] (p1Eta k * (p1ForgetHom k).toAlgebraHom v.1)) =
        aaOf k ((eφ₁ a).1 ⊗ₜ[k] ((p1ForgetHom k).toAlgebraHom b.1 * p1Eta k * (p1ForgetHom k).toAlgebraHom v.1))
      rw [DifferentialGradedAlgebra.tensorHomPair_tmul]
      have hmul : ∀ (y : (p1PinFD k).toDGA.A),
          aaOf k (φ₁.toAlgebraHom a ⊗ₜ[k] y) *
            aaOf k (1 ⊗ₜ[k] (p1Eta k * (p1ForgetHom k).toAlgebraHom v.1)) =
          aaOf k (φ₁.toAlgebraHom a ⊗ₜ[k] (y * (p1Eta k * (p1ForgetHom k).toAlgebraHom v.1))) := by
        intro y
        induction y using DirectSum.Decomposition.inductionOn (p1PinFD k).toDGA.grading with
        | zero => simp [TensorProduct.tmul_zero, map_zero, zero_mul]
        | add y₁ y₂ h₁ h₂ =>
          rw [TensorProduct.tmul_add, map_add, add_mul, h₁, h₂, add_mul, TensorProduct.tmul_add, map_add]
        | @homogeneous q y =>
          rw [gradedTensor_tmul_mul_tmul k (φ₁.toAlgebraHom a) y ⟨1, SetLike.GradedOne.one_mem⟩ _,
            mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul, mul_one]
      change aaOf k (φ₁.toAlgebraHom a ⊗ₜ[k] (p1ForgetHom k).toAlgebraHom b.1) * _ = _
      rw [hmul, heφ₁, mul_assoc]
  constructor
  · have hinj : Function.Injective (⇑f ∘ ⇑eDom) := by
      rw [show ⇑f ∘ ⇑eDom = ⇑(aaOf k) ∘ Subtype.val ∘ ⇑eTot from funext fun x ↦ LinearMap.congr_fun heq x]
      exact (aaOf k).injective.comp (Subtype.val_injective.comp eTot.injective)
    exact fun x y hxy ↦ eDom.symm.injective (hinj (by simp [hxy]))
  · ext z; simp only [LinearMap.mem_range, Submodule.mem_map]
    constructor
    · rintro ⟨x, rfl⟩
      have h := LinearMap.congr_fun heq (eDom.symm x)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h
      exact ⟨(eTot (eDom.symm x)).1, (eTot (eDom.symm x)).2, h.symm⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨eDom (eTot.symm ⟨y, hy⟩), ?_⟩
      have h := LinearMap.congr_fun heq (eTot.symm ⟨y, hy⟩)
      exact h.trans (by
        change aaOf k (eTot (eTot.symm ⟨y, hy⟩)).1 = aaOf k y
        rw [LinearEquiv.apply_symm_apply])

lemma aaSubTF_mul_bijective_gen (B₂ : FiniteDirectedDGA k)
    (φ₂ : B₂.toDGA.Hom (p1PinFD k).toDGA)
    (p₂ : Module.End k (p1PinFD k).toDGA.A) (hp₂ : ∀ x, p₂ (p₂ x) = p₂ x)
    (eφ₂ : B₂.toDGA.A ≃ₗ[k] LinearMap.range p₂)
    (heφ₂ : ∀ x, (eφ₂ x).1 = φ₂.toAlgebraHom x) :
    let e40 : ((p1DiagFD k).toDGA.tensorProduct B₂.toDGA).A :=
      GradedTensorProduct.of k (p1DiagFD k).toDGA.grading B₂.toDGA.grading
        ((p1DiagFD k).idem (4 : Fin 8) ⊗ₜ[k] 1)
    let f : leftIdemSub k e40 ⊗[k] rightIdemSub k ((p1DiagFD k).idem (5 : Fin 8)) →ₗ[k]
        (p1AA k).A :=
      TensorProduct.lift
        { toFun := fun u ↦
            { toFun := fun v ↦
                (DifferentialGradedAlgebra.tensorHomPair (p1ForgetHom k) φ₂).toAlgebraHom u.1 *
                  aaOf k ((p1Eta k * (p1ForgetHom k).toAlgebraHom v.1) ⊗ₜ[k] 1)
              map_add' := fun v₁ v₂ ↦ by
                change _ * aaOf k ((p1Eta k * (p1ForgetHom k).toAlgebraHom (v₁.1 + v₂.1)) ⊗ₜ[k] 1) = _
                rw [map_add, mul_add, TensorProduct.add_tmul, map_add, mul_add]
              map_smul' := fun r v ↦ by
                change _ * aaOf k ((p1Eta k * (p1ForgetHom k).toAlgebraHom (r • v.1)) ⊗ₜ[k] 1) = _
                rw [map_smul, mul_smul_comm, ← TensorProduct.smul_tmul', map_smul, mul_smul_comm]; rfl }
          map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [map_add, add_mul]
          map_smul' := fun r _ ↦ LinearMap.ext fun _ ↦ by simp [map_smul, smul_mul_assoc] }
    Function.Injective f ∧ LinearMap.range f =
      (LinearMap.range (TensorProduct.map (pinProj k true) p₂)).map (aaOf k).toLinearMap := by
  intro e40 f
  let eL : leftIdemSub k ((p1DiagFD k).idem (4 : Fin 8)) ⊗[k] B₂.toDGA.A ≃ₗ[k] leftIdemSub k e40 :=
    (TensorProduct.congr (LinearEquiv.refl k _) (leftIdemOneEquiv k)).trans
      (leftIdemTensorEquiv k ((p1DiagFD k).idem (4 : Fin 8)) (1 : B₂.toDGA.A)
        ((p1DiagFD k).idem_self (4 : Fin 8)) (mul_one 1)
        ((p1DiagFD k).idem_deg0 (4 : Fin 8)) SetLike.GradedOne.one_mem)
  let R5 := rightIdemDGMod k ((p1DiagFD k).idem (5 : Fin 8))
    ((p1DiagFD k).idem_self (5 : Fin 8)) ((p1DiagFD k).idem_deg0 (5 : Fin 8)) ((p1DiagFD k).idem_d (5 : Fin 8))
  let B2M := restrictScalars B₂.toDGA.baseHom (regularModule B₂.toDGA)
  let eRng := idemProdRangeEquiv k (pinProj k true) p₂
    (fun x ↦ by rw [show pinProj k true (pinProj k true x) = (pinProj k true).comp (pinProj k true) x from rfl]; simp [pinProj_comp]) hp₂
  let eMid : (leftIdemSub k ((p1DiagFD k).idem (4 : Fin 8)) ⊗[k] B2M.M) ⊗[k] R5.M ≃ₗ[k]
      (leftIdemSub k ((p1DiagFD k).idem (4 : Fin 8)) ⊗[k] R5.M) ⊗[k] B2M.M :=
    (TensorProduct.assoc k _ _ _).trans
      ((TensorProduct.congr (LinearEquiv.refl k _)
        (gradedSwapEquiv k B2M (DifferentialGradedModule.shift R5 1))).trans
      (TensorProduct.assoc k _ _ _).symm)
  let eTot : (leftIdemSub k ((p1DiagFD k).idem (4 : Fin 8)) ⊗[k] B2M.M) ⊗[k] R5.M ≃ₗ[k]
      LinearMap.range (TensorProduct.map (pinProj k true) p₂) :=
    eMid.trans ((TensorProduct.congr (pinSplitEquiv k) eφ₂).trans eRng)
  let eDom := TensorProduct.congr eL (LinearEquiv.refl k (rightIdemSub k ((p1DiagFD k).idem (5 : Fin 8))))
  have heq : f.comp eDom.toLinearMap =
      ((aaOf k).toLinearMap.comp (LinearMap.range (TensorProduct.map (pinProj k true) p₂)).subtype).comp
        eTot.toLinearMap := by
    let g₁ : (leftIdemSub k ((p1DiagFD k).idem (4 : Fin 8)) ⊗[k] B₂.toDGA.A) ⊗[k]
        rightIdemSub k ((p1DiagFD k).idem (5 : Fin 8)) →ₗ[k] (p1AA k).A := f.comp eDom.toLinearMap
    let g₂ : (leftIdemSub k ((p1DiagFD k).idem (4 : Fin 8)) ⊗[k] B₂.toDGA.A) ⊗[k]
        rightIdemSub k ((p1DiagFD k).idem (5 : Fin 8)) →ₗ[k] (p1AA k).A :=
      ((aaOf k).toLinearMap.comp (LinearMap.range (TensorProduct.map (pinProj k true) p₂)).subtype).comp
        eTot.toLinearMap
    refine TensorProduct.ext' fun u v ↦ ?_
    change g₁ (u ⊗ₜ[k] v) = g₂ (u ⊗ₜ[k] v)
    induction u using TensorProduct.inductionOn with
    | add u₁ u₂ h₁ h₂ => rw [TensorProduct.add_tmul, map_add, map_add, h₁, h₂]
    | tmul a b =>
      induction b using DirectSum.Decomposition.inductionOn B₂.toDGA.grading with
      | zero => rw [TensorProduct.tmul_zero, TensorProduct.zero_tmul, map_zero, map_zero]
      | add b₁ b₂ h₁ h₂ => rw [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, map_add, h₁, h₂]
      | @homogeneous q b =>
        induction v using DirectSum.Decomposition.inductionOn R5.grading with
        | zero =>
          change g₁ ((a ⊗ₜ[k] b.1) ⊗ₜ[k] (0 : rightIdemSub k _)) = g₂ ((a ⊗ₜ[k] b.1) ⊗ₜ[k] (0 : rightIdemSub k _))
          rw [TensorProduct.tmul_zero, map_zero, map_zero]
        | add v₁ v₂ h₁ h₂ =>
          let w₁ : rightIdemSub k ((p1DiagFD k).idem (5 : Fin 8)) := v₁
          let w₂ : rightIdemSub k ((p1DiagFD k).idem (5 : Fin 8)) := v₂
          change g₁ ((a ⊗ₜ[k] b.1) ⊗ₜ[k] (w₁ + w₂)) = g₂ ((a ⊗ₜ[k] b.1) ⊗ₜ[k] (w₁ + w₂))
          rw [TensorProduct.tmul_add, map_add, map_add, h₁, h₂]
        | @homogeneous r v =>
          have hb' : φ₂.toAlgebraHom b.1 ∈ (p1PinFD k).toDGA.grading q := φ₂.map_grading q b.1 b.2
          have hev' : p1Eta k * (p1ForgetHom k).toAlgebraHom v.1.1 ∈ (p1PinFD k).toDGA.grading (-1 + r) :=
            SetLike.GradedMul.mul_mem (p1Eta_mem_grading k) ((p1ForgetHom k).map_grading r v.1.1 v.2)
          have hsw : gradedSwapEquiv k B2M (DifferentialGradedModule.shift R5 1) (b.1 ⊗ₜ[k] v.1) =
              ((q * (r - 1)).negOnePow : ℤ) • (v.1 ⊗ₜ[k] b.1) :=
            swap_hom_tmul B2M (DifferentialGradedModule.shift R5 1) b
              ⟨v.1, by change v.1 ∈ R5.grading (r - 1 + 1); rw [sub_add_cancel]; exact v.2⟩
          change g₁ ((a ⊗ₜ[k] b.1) ⊗ₜ[k] v.1) = g₂ ((a ⊗ₜ[k] b.1) ⊗ₜ[k] v.1)
          have hlhs : g₁ ((a ⊗ₜ[k] b.1) ⊗ₜ[k] v.1) =
              (DifferentialGradedAlgebra.tensorHomPair (p1ForgetHom k) φ₂).toAlgebraHom
                (a.1 ᵍ⊗ₜ[k] b.1 : (p1DiagFD k).toDGA.grading ᵍ⊗[k] B₂.toDGA.grading) *
                aaOf k ((p1Eta k * (p1ForgetHom k).toAlgebraHom v.1.1) ⊗ₜ[k] 1) := rfl
          rw [hlhs, DifferentialGradedAlgebra.tensorHomPair_tmul]
          change aaOf k ((p1ForgetHom k).toAlgebraHom a.1 ⊗ₜ[k] φ₂.toAlgebraHom b.1) * _ = _
          rw [gradedTensor_tmul_mul_tmul k _ ⟨_, hb'⟩ ⟨_, hev'⟩ 1, mul_one]
          change ((q * (-1 + r)).negOnePow : ℤ) • aaOf k
              (((p1ForgetHom k).toAlgebraHom a.1 * (p1Eta k * (p1ForgetHom k).toAlgebraHom v.1.1)) ⊗ₜ[k]
                φ₂.toAlgebraHom b.1) = _
          rw [← mul_assoc]
          have hm : eMid ((a ⊗ₜ[k] b.1) ⊗ₜ[k] v.1) =
              (((q * (r - 1)).negOnePow : ℤ) : k) • ((a ⊗ₜ[k] v.1) ⊗ₜ[k] b.1) := by
            dsimp only [eMid, LinearEquiv.trans_apply, TensorProduct.assoc_tmul, TensorProduct.congr_tmul,
              LinearEquiv.refl_apply, TensorProduct.assoc_symm_tmul]
            rw [hsw, ← Int.cast_smul_eq_zsmul k, TensorProduct.tmul_smul, map_smul,
              TensorProduct.assoc_symm_tmul]
          change _ = aaOf k (eRng (TensorProduct.congr (pinSplitEquiv k) eφ₂ (eMid ((a ⊗ₜ[k] b.1) ⊗ₜ[k] v.1)))).1
          rw [hm]
          let z0 : (leftIdemSub k ((p1DiagFD k).idem (4 : Fin 8)) ⊗[k] rightIdemSub k ((p1DiagFD k).idem (5 : Fin 8))) ⊗[k] B₂.toDGA.A :=
            (a ⊗ₜ[k] v.1) ⊗ₜ[k] b.1
          change _ = aaOf k (eRng (TensorProduct.congr (pinSplitEquiv k) eφ₂ ((((q * (r - 1)).negOnePow : ℤ) : k) • z0))).1
          rw [LinearEquiv.map_smul, LinearEquiv.map_smul, Submodule.coe_smul_of_tower, LinearEquiv.map_smul, Int.cast_smul_eq_zsmul k]
          rw [show q * (-1 + r) = q * (r - 1) by ring]
          congr 1; apply congrArg (aaOf k); congr 1; exact (heφ₂ b.1).symm
  constructor
  · have hinj : Function.Injective (⇑f ∘ ⇑eDom) := by
      rw [show ⇑f ∘ ⇑eDom = ⇑(aaOf k) ∘ Subtype.val ∘ ⇑eTot from funext fun x ↦ LinearMap.congr_fun heq x]
      exact (aaOf k).injective.comp (Subtype.val_injective.comp eTot.injective)
    exact fun x y hxy ↦ eDom.symm.injective (hinj (by simp [hxy]))
  · ext z; simp only [LinearMap.mem_range, Submodule.mem_map]
    constructor
    · rintro ⟨x, rfl⟩
      have h := LinearMap.congr_fun heq (eDom.symm x)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h
      exact ⟨(eTot (eDom.symm x)).1, (eTot (eDom.symm x)).2, h.symm⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨eDom (eTot.symm ⟨y, hy⟩), ?_⟩
      have h := LinearMap.congr_fun heq (eTot.symm ⟨y, hy⟩)
      exact h.trans (by
        change aaOf k (eTot (eTot.symm ⟨y, hy⟩)).1 = aaOf k y
        rw [LinearEquiv.apply_symm_apply])

lemma aaSub_range_eq (a b : Bool) :
    (LinearMap.range (TensorProduct.map (pinProj k a) (pinProj k b))).map (aaOf k).toLinearMap =
      aaSub k a b := by
  ext z; simp only [Submodule.mem_map, LinearMap.mem_range, mem_aaSub_iff]
  constructor
  · rintro ⟨w, ⟨t, rfl⟩, rfl⟩
    change aaProj k a b (aaOf k (TensorProduct.map (pinProj k a) (pinProj k b) t)) = _
    induction t using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul x y =>
      rw [TensorProduct.map_tmul]
      change aaProj k a b (pinProj k a x ᵍ⊗ₜ[k] pinProj k b y) = _
      rw [aaProj_tmul, show pinProj k a (pinProj k a x) = (pinProj k a).comp (pinProj k a) x from rfl,
        show pinProj k b (pinProj k b y) = (pinProj k b).comp (pinProj k b) y from rfl]
      simp [pinProj_comp, GradedTensorProduct.tmul]
  · intro hz
    obtain ⟨t, rfl⟩ := (aaOf k).surjective z
    refine ⟨TensorProduct.map (pinProj k a) (pinProj k b) t, ⟨_, rfl⟩, ?_⟩
    rw [← hz]; clear hz
    induction t using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul x y =>
      rw [TensorProduct.map_tmul]; exact (aaProj_tmul k a b x y).symm

/-- Helper: `pinProj k true (d (p1Eta k * ι v)) = -(p1Eta k * d (ι v))`. -/
lemma pinProj_true_d_eta_mul (v : (p1DiagFD k).toDGA.A) :
    pinProj k true ((p1PinFD k).toDGA.d (p1Eta k * (p1ForgetHom k).toAlgebraHom v)) =
      -(p1Eta k * (p1PinFD k).toDGA.d ((p1ForgetHom k).toAlgebraHom v)) := by
  induction v using DirectSum.Decomposition.inductionOn (p1DiagFD k).toDGA.grading with
  | zero => simp [map_zero, mul_zero, neg_zero]
  | add v₁ v₂ h₁ h₂ => rw [map_add, mul_add, map_add, map_add, h₁, h₂, map_add (p1PinFD k).toDGA.d, mul_add, neg_add]
  | @homogeneous r v =>
    rw [(p1PinFD k).toDGA.leibniz (-1) r (p1Eta k) ((p1ForgetHom k).toAlgebraHom v.1)
        (p1Eta_mem_grading k) ((p1ForgetHom k).map_grading r v.1 v.2),
      map_add, map_zsmul]
    have h1 : pinProj k true ((p1PinFD k).toDGA.d (p1Eta k) * (p1ForgetHom k).toAlgebraHom v.1) = 0 := by
      rw [p1Eta_d]
      change pinProj k true ((p1ForgetHom k).toAlgebraHom _ * (p1ForgetHom k).toAlgebraHom v.1) = 0
      rw [← map_mul, pinProj_true_p1ForgetHom]
    have h2 : pinProj k true (p1Eta k * (p1PinFD k).toDGA.d ((p1ForgetHom k).toAlgebraHom v.1)) =
        p1Eta k * (p1PinFD k).toDGA.d ((p1ForgetHom k).toAlgebraHom v.1) := by
      rw [← (p1ForgetHom k).map_d]
      have heta_fix : pinProj k true (p1Eta k) = p1Eta k := by rw [p1Eta_pinProj]; rfl
      conv_lhs => rw [← heta_fix, ← pinProj_false_p1ForgetHom k ((p1DiagFD k).toDGA.d v.1)]
      exact (pinProj_mul_eq k true false (by simp) _ _).trans
        (by rw [heta_fix, pinProj_false_p1ForgetHom])
    rw [h1, zero_add, h2, show ((-1 : ℤ).negOnePow : ℤ) = -1 from by decide, neg_one_zsmul]

/-- Tensor projection `P_{p₁, p₂} : A ⊗ A →ₗ A ⊗ A` from two idempotent `k`-linear maps on `A`. -/
def aaTensorProj (p₁ p₂ : Module.End k (p1PinFD k).toDGA.A) : Module.End k (p1AA k).A :=
  ((aaOf k).toLinearMap.comp (TensorProduct.map p₁ p₂)).comp (aaOf k).symm.toLinearMap

lemma aaTensorProj_tmul (p₁ p₂ : Module.End k (p1PinFD k).toDGA.A) (x y : (p1PinFD k).toDGA.A) :
    aaTensorProj k p₁ p₂ (aaOf k (x ⊗ₜ[k] y)) = aaOf k (p₁ x ⊗ₜ[k] p₂ y) := by
  simp [aaTensorProj]

lemma aaTensorProj_idem {p₁ p₂ : Module.End k (p1PinFD k).toDGA.A}
    (h₁ : ∀ x, p₁ (p₁ x) = p₁ x) (h₂ : ∀ x, p₂ (p₂ x) = p₂ x) (z : (p1AA k).A) :
    aaTensorProj k p₁ p₂ (aaTensorProj k p₁ p₂ z) = aaTensorProj k p₁ p₂ z := by
  refine aa_induction' k (P := fun z ↦ aaTensorProj k p₁ p₂ (aaTensorProj k p₁ p₂ z) = aaTensorProj k p₁ p₂ z)
    (fun u v hu hv ↦ by simp only [map_add, hu, hv])
    (fun x y ↦ by rw [aaTensorProj_tmul, aaTensorProj_tmul, h₁, h₂]) z

lemma aaTensorProj_eq_aaProj (a b : Bool) (z : (p1AA k).A) :
    aaTensorProj k (pinProj k a) (pinProj k b) z = aaProj k a b z := by
  refine aa_induction' k (P := fun z ↦ aaTensorProj k (pinProj k a) (pinProj k b) z = aaProj k a b z)
    (fun u v hu hv ↦ by simp only [map_add, hu, hv])
    (fun x y ↦ by rw [aaTensorProj_tmul]; exact (aaProj_tmul k a b x y).symm) z

lemma aaTensorProj_id_true (z : (p1AA k).A) :
    aaTensorProj k LinearMap.id (pinProj k true) z = aaProj k false true z + aaProj k true true z := by
  refine aa_induction' k (P := fun z ↦ aaTensorProj k LinearMap.id (pinProj k true) z = aaProj k false true z + aaProj k true true z)
    (fun u v hu hv ↦ by simp only [map_add, hu, hv]; abel)
    (fun x y ↦ by
      rw [aaTensorProj_tmul, LinearMap.id_apply, ← aaTensorProj_eq_aaProj, ← aaTensorProj_eq_aaProj,
        aaTensorProj_tmul, aaTensorProj_tmul, ← map_add, ← TensorProduct.add_tmul, pinProj_add]) z

lemma aaTensorProj_true_id (z : (p1AA k).A) :
    aaTensorProj k (pinProj k true) LinearMap.id z = aaProj k true false z + aaProj k true true z := by
  refine aa_induction' k (P := fun z ↦ aaTensorProj k (pinProj k true) LinearMap.id z = aaProj k true false z + aaProj k true true z)
    (fun u v hu hv ↦ by simp only [map_add, hu, hv]; abel)
    (fun x y ↦ by
      rw [aaTensorProj_tmul, LinearMap.id_apply, ← aaTensorProj_eq_aaProj, ← aaTensorProj_eq_aaProj,
        aaTensorProj_tmul, aaTensorProj_tmul, ← map_add, ← TensorProduct.tmul_add, pinProj_add]) z

lemma aaTensorProj_range (p₁ p₂ : Module.End k (p1PinFD k).toDGA.A) :
    LinearMap.range (aaTensorProj k p₁ p₂) =
      (LinearMap.range (TensorProduct.map p₁ p₂)).map (aaOf k).toLinearMap := by
  rw [aaTensorProj, LinearMap.range_comp_of_range_eq_top _ (aaOf k).symm.range, LinearMap.range_comp]

/-- `range (aaTensorProj k p₁ p₂)` as a DG `k`-module with differential `P ∘ d`. -/
def aaTensorProjDGMod (p₁ p₂ : Module.End k (p1PinFD k).toDGA.A)
    (hp₁ : ∀ x, p₁ (p₁ x) = p₁ x) (hp₂ : ∀ x, p₂ (p₂ x) = p₂ x)
    (hgr : ∀ n z, z ∈ (p1AA k).grading n → aaTensorProj k p₁ p₂ z ∈ (p1AA k).grading n)
    (hdsq : ∀ z : LinearMap.range (aaTensorProj k p₁ p₂),
      aaTensorProj k p₁ p₂ ((p1AA k).d (aaTensorProj k p₁ p₂ ((p1AA k).d z.1))) = 0) :
    DifferentialGradedModule.{0, 0, 0} (degreeZero k k) :=
  let P := aaTensorProj k p₁ p₂
  letI := idemSubDecomposition k (p1AA k).grading (LinearMap.range P) P
    (fun x ↦ ⟨x, rfl⟩) (by rintro _ ⟨w, rfl⟩; exact aaTensorProj_idem k hp₁ hp₂ w) hgr
  mkDegZeroMod k (LinearMap.range P)
    (fun n ↦ ((p1AA k).grading n).comap (LinearMap.range P).subtype)
    { toFun := fun t ↦ ⟨P ((p1AA k).d t.1), ⟨_, rfl⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp [map_add])
      map_smul' := fun _ _ ↦ Subtype.ext (by simp [map_smul]) }
    (LinearMap.ext fun t ↦ Subtype.ext (hdsq t))
    (fun n t ht ↦ hgr (n + 1) _ ((p1AA k).d_mem n t.1 ht))

lemma aaProj_rightPin_mul_comm {z w : (p1AA k).A}
    (hz : z ∈ aaSub k false false ∨ z ∈ aaSub k true false) :
    aaTensorProj k LinearMap.id (pinProj k true) (z * w) =
      z * aaTensorProj k LinearMap.id (pinProj k true) w := by
  simp only [aaTensorProj_id_true]
  rcases hz with hz | hz
  · rw [aaProj_mul_ff_left k false true hz, aaProj_mul_ff_left k true true hz, mul_add]
  · conv_lhs => rw [← aaProj_sum k w]
    simp only [mul_add, map_add]
    have h1 := aaSub_mul_tf_ff k hz ⟨w, rfl⟩
    have h2 : z * aaProj k true false w = 0 := aaSub_mul_eq_zero k (Or.inl ⟨rfl, rfl⟩) hz ⟨w, rfl⟩
    have h3 : z * aaProj k false true w ∈ aaSub k true true :=
      @aaSub_mul_mem k _ true false false true _ _ hz ⟨w, rfl⟩
        (fun h ↦ Bool.false_ne_true h.2) (fun h ↦ Bool.false_ne_true h.1)
    have h4 : z * aaProj k true true w = 0 := aaSub_mul_eq_zero k (Or.inl ⟨rfl, rfl⟩) hz ⟨w, rfl⟩
    rw [h2, h4, map_zero, map_zero,
      @aaProj_eq_zero_of_ne k _ false true true false (by decide) _ h1,
      @aaProj_eq_zero_of_ne k _ false true true true (by decide) _ h3,
      @aaProj_eq_zero_of_ne k _ true true true false (by decide) _ h1,
      @aaProj_eq_self_of_mem k _ true true _ h3]
    simp

lemma aaProj_leftPin_mul_comm {z w : (p1AA k).A}
    (hz : z ∈ aaSub k false false ∨ z ∈ aaSub k false true) :
    aaTensorProj k (pinProj k true) LinearMap.id (z * w) =
      z * aaTensorProj k (pinProj k true) LinearMap.id w := by
  simp only [aaTensorProj_true_id]
  rcases hz with hz | hz
  · rw [aaProj_mul_ff_left k true false hz, aaProj_mul_ff_left k true true hz, mul_add]
  · conv_lhs => rw [← aaProj_sum k w]
    simp only [mul_add, map_add]
    have h1 := aaSub_mul_ft_ff k hz ⟨w, rfl⟩
    have h2 : z * aaProj k true false w ∈ aaSub k true true :=
      @aaSub_mul_mem k _ false true true false _ _ hz ⟨w, rfl⟩
        (fun h ↦ Bool.false_ne_true h.1) (fun h ↦ Bool.false_ne_true h.2)
    have h3 : z * aaProj k false true w = 0 := aaSub_mul_eq_zero k (Or.inr ⟨rfl, rfl⟩) hz ⟨w, rfl⟩
    have h4 : z * aaProj k true true w = 0 := aaSub_mul_eq_zero k (Or.inr ⟨rfl, rfl⟩) hz ⟨w, rfl⟩
    rw [h3, h4, map_zero, map_zero,
      @aaProj_eq_zero_of_ne k _ true false false true (by decide) _ h1,
      @aaProj_eq_zero_of_ne k _ true false true true (by decide) _ h2,
      @aaProj_eq_zero_of_ne k _ true true false true (by decide) _ h1,
      @aaProj_eq_self_of_mem k _ true true _ h2]
    simp

lemma map1_mul_comm_rightPin (u : ((p1PinFD k).toDGA.tensorProduct (p1DiagFD k).toDGA).A) (w : (p1AA k).A) :
    let m1 := (DifferentialGradedAlgebra.tensorHomPair (p1PinFD k).toDGA.idHom (p1ForgetHom k)).toAlgebraHom
    aaTensorProj k LinearMap.id (pinProj k true) (m1 u * w) =
      m1 u * aaTensorProj k LinearMap.id (pinProj k true) w := by
  intro m1
  have hsum : aaProj k false false (m1 u) + aaProj k true false (m1 u) = m1 u := by
    have h := aaProj_sum k (m1 u)
    rw [map1_zero_right k u false, map1_zero_right k u true] at h; simpa using h
  rw [← hsum, add_mul, map_add, aaProj_rightPin_mul_comm k (Or.inl ⟨_, rfl⟩),
    aaProj_rightPin_mul_comm k (Or.inr ⟨_, rfl⟩), ← add_mul]

lemma map2_mul_comm_leftPin (u : ((p1DiagFD k).toDGA.tensorProduct (p1PinFD k).toDGA).A) (w : (p1AA k).A) :
    let m2 := (DifferentialGradedAlgebra.tensorHomPair (p1ForgetHom k) (p1PinFD k).toDGA.idHom).toAlgebraHom
    aaTensorProj k (pinProj k true) LinearMap.id (m2 u * w) =
      m2 u * aaTensorProj k (pinProj k true) LinearMap.id w := by
  intro m2
  have hsum : aaProj k false false (m2 u) + aaProj k false true (m2 u) = m2 u := by
    have h := aaProj_sum k (m2 u)
    rw [map2_zero_left k u false, map2_zero_left k u true] at h; simpa using h
  rw [← hsum, add_mul, map_add, aaProj_leftPin_mul_comm k (Or.inl ⟨_, rfl⟩),
    aaProj_leftPin_mul_comm k (Or.inr ⟨_, rfl⟩), ← add_mul]

lemma pinProj_true_d_one_tmul_eta (p₁ : Module.End k (p1PinFD k).toDGA.A)
    (hp₁ : p₁ 1 = 1) (v : (p1DiagFD k).toDGA.A) :
    aaTensorProj k p₁ (pinProj k true)
      ((p1AA k).d (aaOf k (1 ⊗ₜ[k] (p1Eta k * (p1ForgetHom k).toAlgebraHom v)))) =
      -(aaOf k (1 ⊗ₜ[k] (p1Eta k * (p1ForgetHom k).toAlgebraHom ((p1DiagFD k).toDGA.d v)))) := by
  have hd := DifferentialGradedAlgebra.tensorProductDifferential_tmul_aux
    (p1PinFD k).toDGA (p1PinFD k).toDGA 0 ⟨1, SetLike.GradedOne.one_mem⟩
    (p1Eta k * (p1ForgetHom k).toAlgebraHom v)
  change aaTensorProj k p₁ (pinProj k true) (DifferentialGradedAlgebra.tensorProductDifferential _ _
    (1 ᵍ⊗ₜ[k] (p1Eta k * (p1ForgetHom k).toAlgebraHom v))) = _
  rw [hd, (p1PinFD k).toDGA.d_one, Int.negOnePow_zero, Units.val_one, one_zsmul]
  simp only [GradedTensorProduct.tmul, TensorProduct.zero_tmul, map_zero, zero_add]
  change aaTensorProj k p₁ (pinProj k true) (aaOf k (1 ⊗ₜ[k] _)) = _
  rw [aaTensorProj_tmul, hp₁, pinProj_true_d_eta_mul, (p1ForgetHom k).map_d, TensorProduct.tmul_neg, map_neg]

lemma pinProj_true_d_eta_tmul_one (p₂ : Module.End k (p1PinFD k).toDGA.A)
    (hp₂ : p₂ 1 = 1) (v : (p1DiagFD k).toDGA.A) :
    aaTensorProj k (pinProj k true) p₂
      ((p1AA k).d (aaOf k ((p1Eta k * (p1ForgetHom k).toAlgebraHom v) ⊗ₜ[k] 1))) =
      -(aaOf k ((p1Eta k * (p1ForgetHom k).toAlgebraHom ((p1DiagFD k).toDGA.d v)) ⊗ₜ[k] 1)) := by
  induction v using DirectSum.Decomposition.inductionOn (p1DiagFD k).toDGA.grading with
  | zero => simp [map_zero, mul_zero, TensorProduct.zero_tmul, neg_zero]
  | add v₁ v₂ h₁ h₂ =>
    rw [map_add, mul_add, TensorProduct.add_tmul, map_add, map_add, map_add, h₁, h₂,
      map_add, map_add, mul_add, TensorProduct.add_tmul, map_add, neg_add]
  | @homogeneous r v =>
    have hev : p1Eta k * (p1ForgetHom k).toAlgebraHom v.1 ∈ (p1PinFD k).toDGA.grading (-1 + r) :=
      SetLike.GradedMul.mul_mem (p1Eta_mem_grading k) ((p1ForgetHom k).map_grading r v.1 v.2)
    have hd := DifferentialGradedAlgebra.tensorProductDifferential_tmul_aux
      (p1PinFD k).toDGA (p1PinFD k).toDGA (-1 + r) ⟨_, hev⟩ (1 : (p1PinFD k).toDGA.A)
    change aaTensorProj k (pinProj k true) p₂ (DifferentialGradedAlgebra.tensorProductDifferential _ _
      ((p1Eta k * (p1ForgetHom k).toAlgebraHom v.1) ᵍ⊗ₜ[k] 1)) = _
    rw [hd, (p1PinFD k).toDGA.d_one]
    simp only [GradedTensorProduct.tmul, TensorProduct.tmul_zero, map_zero, smul_zero, add_zero]
    change aaTensorProj k (pinProj k true) p₂ (aaOf k (_ ⊗ₜ[k] 1)) = _
    rw [aaTensorProj_tmul, hp₂, pinProj_true_d_eta_mul, (p1ForgetHom k).map_d, TensorProduct.neg_tmul, map_neg]

set_option maxHeartbeats 600000 in
/-- Unified left K-flatness for `aaTensorProj k p₁ (pinProj k true)` as a left `(B₁ ⊗ A₀)`-bimodule. -/
lemma isLeftKFlat_aaTensorProj_ft (B₁ : FiniteDirectedDGA k)
    (φ₁ : B₁.toDGA.Hom (p1PinFD k).toDGA)
    (p₁ : Module.End k (p1PinFD k).toDGA.A)
    (hp₁ : ∀ x, p₁ (p₁ x) = p₁ x) (hp₁_one : p₁ 1 = 1)
    (eφ₁ : B₁.toDGA.A ≃ₗ[k] LinearMap.range p₁) (heφ₁ : ∀ x, (eφ₁ x).1 = φ₁.toAlgebraHom x)
    (hM_comm : ∀ (u : (B₁.toDGA.tensorProduct (p1DiagFD k).toDGA).A) (w : (p1AA k).A),
      aaTensorProj k p₁ (pinProj k true)
        ((DifferentialGradedAlgebra.tensorHomPair φ₁ (p1ForgetHom k)).toAlgebraHom u * w) =
      (DifferentialGradedAlgebra.tensorHomPair φ₁ (p1ForgetHom k)).toAlgebraHom u *
        aaTensorProj k p₁ (pinProj k true) w)
    (hgr : ∀ n z, z ∈ (p1AA k).grading n → aaTensorProj k p₁ (pinProj k true) z ∈ (p1AA k).grading n)
    (hdsq : ∀ z : LinearMap.range (aaTensorProj k p₁ (pinProj k true)),
      aaTensorProj k p₁ (pinProj k true)
        ((p1AA k).d (aaTensorProj k p₁ (pinProj k true) ((p1AA k).d z.1))) = 0) :
    let P := aaTensorProj k p₁ (pinProj k true)
    let Q := aaTensorProjDGMod k p₁ (pinProj k true) hp₁
      (fun x ↦ by rw [show pinProj k true (pinProj k true x) = (pinProj k true).comp (pinProj k true) x from rfl]; simp [pinProj_comp])
      hgr hdsq
    let map := DifferentialGradedAlgebra.tensorHomPair φ₁ (p1ForgetHom k)
    let act : (B₁.toDGA.tensorProduct (p1DiagFD k).toDGA).A →ₗ[k] Module.End k Q.M :=
      { toFun := fun u ↦
          { toFun := fun t ↦ ⟨map.toAlgebraHom u * t.1, by
              obtain ⟨w, hw⟩ := t.2
              refine ⟨map.toAlgebraHom u * w, ?_⟩
              rw [hM_comm, hw]⟩
            map_add' := fun t₁ t₂ ↦ Subtype.ext (by change map.toAlgebraHom u * (t₁.1 + t₂.1) = _; exact mul_add _ _ _)
            map_smul' := fun r t ↦ Subtype.ext (by change map.toAlgebraHom u * (r • t.1) = _; exact mul_smul_comm _ _ _) }
        map_add' := fun u₁ u₂ ↦ LinearMap.ext fun t ↦ Subtype.ext (by
          change map.toAlgebraHom (u₁ + u₂) * t.1 = _; rw [map_add, add_mul]; rfl)
        map_smul' := fun r u ↦ LinearMap.ext fun t ↦ Subtype.ext (by
          change map.toAlgebraHom (r • u) * t.1 = _; rw [map_smul, smul_mul_assoc]; rfl) }
    ∀ (hQbim_gr hQbim_one hQbim_mul hQbim_d),
    IsLeftKFlat k (mkLeftBim k Q act hQbim_gr hQbim_one hQbim_mul hQbim_d) := by
  intro P Q map act hQbim_gr hQbim_one hQbim_mul hQbim_d
  have h1 := p1Idem4_tensor_left k B₁
  let A := B₁.toDGA.tensorProduct (p1DiagFD k).toDGA
  let e04 : A.A := GradedTensorProduct.of k B₁.toDGA.grading (p1DiagFD k).toDGA.grading
    (1 ⊗ₜ[k] (p1DiagFD k).idem (4 : Fin 8))
  let L := leftIdemDGMod k e04 h1.1 h1.2.1 h1.2.2
  let R5 := rightIdemDGMod k ((p1DiagFD k).idem (5 : Fin 8))
    ((p1DiagFD k).idem_self (5 : Fin 8)) ((p1DiagFD k).idem_deg0 (5 : Fin 8)) ((p1DiagFD k).idem_d (5 : Fin 8))
  let V := DifferentialGradedModule.shift R5 1
  let M := leftIdemTensorBim k e04 h1.1 h1.2.1 h1.2.2 V
  have hbase := aaSubFT_mul_bijective_gen k B₁ φ₁ p₁ hp₁ eφ₁ heφ₁
  let eL : L.M ≃ₗ[k] leftIdemSub k e04 := LinearEquiv.ofEq _ _ (modIdemSub_regular_eq k e04)
  let fRaw : leftIdemSub k e04 ⊗[k] rightIdemSub k ((p1DiagFD k).idem (5 : Fin 8)) →ₗ[k] (p1AA k).A :=
    TensorProduct.lift
      { toFun := fun u ↦
          { toFun := fun v ↦ map.toAlgebraHom u.1 * aaOf k (1 ⊗ₜ[k] (p1Eta k * (p1ForgetHom k).toAlgebraHom v.1))
            map_add' := fun v₁ v₂ ↦ by
              change _ * aaOf k (1 ⊗ₜ[k] (p1Eta k * (p1ForgetHom k).toAlgebraHom (v₁.1 + v₂.1))) = _
              rw [map_add, mul_add, TensorProduct.tmul_add, map_add, mul_add]
            map_smul' := fun r v ↦ by
              change _ * aaOf k (1 ⊗ₜ[k] (p1Eta k * (p1ForgetHom k).toAlgebraHom (r • v.1))) =
                r • (_ * aaOf k (1 ⊗ₜ[k] (p1Eta k * (p1ForgetHom k).toAlgebraHom v.1)))
              rw [map_smul, mul_smul_comm, TensorProduct.tmul_smul, map_smul, mul_smul_comm] }
        map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [map_add, add_mul]
        map_smul' := fun r _ ↦ LinearMap.ext fun _ ↦ by simp [map_smul, smul_mul_assoc] }
  have hmem : ∀ w, fRaw w ∈ LinearMap.range P := fun w ↦ by
    rw [aaTensorProj_range, ← hbase.2]; exact ⟨w, rfl⟩
  let φ : L.M ⊗[k] V.M →ₗ[k] Q.M :=
    (fRaw.codRestrict (LinearMap.range P) hmem).comp
      (TensorProduct.congr eL (LinearEquiv.refl k _)).toLinearMap
  have hφ_bij : Function.Bijective φ := by
    constructor
    · intro x y hxy
      exact (TensorProduct.congr eL (LinearEquiv.refl k _)).injective
        (hbase.1 (congrArg Subtype.val hxy))
    · rintro ⟨z, hz⟩
      rw [aaTensorProj_range, ← hbase.2] at hz
      obtain ⟨w, rfl⟩ := hz
      refine ⟨(TensorProduct.congr eL (LinearEquiv.refl k _)).symm w, Subtype.ext ?_⟩
      change fRaw ((TensorProduct.congr eL (LinearEquiv.refl k _))
        ((TensorProduct.congr eL (LinearEquiv.refl k _)).symm w)) = fRaw w
      rw [LinearEquiv.apply_symm_apply]
  have hφ_tmul : ∀ (u : L.M) (v : V.M),
      (φ (u ⊗ₜ[k] v)).1 = map.toAlgebraHom u.1 * aaOf k (1 ⊗ₜ[k] (p1Eta k * (p1ForgetHom k).toAlgebraHom v.1)) :=
    fun _ _ ↦ rfl
  let fBim : M ⟶ mkLeftBim k Q act hQbim_gr hQbim_one hQbim_mul hQbim_d := mkLeftBimHom k φ
    (fun n w hw ↦ by
      change w ∈ dgExtGrading L V n at hw
      refine Submodule.span_induction (p := fun t _ ↦ φ t ∈ Q.grading n) ?_
        (by rw [map_zero φ]; exact zero_mem _)
        (fun a b _ _ ha hb ↦ by rw [map_add φ]; exact add_mem ha hb)
        (fun r a _ ha ↦ by rw [map_smul φ]; exact Submodule.smul_mem _ r ha) hw
      rintro _ ⟨i, j, u, v, hu, hv, rfl, rfl⟩
      change (φ (u ⊗ₜ[k] v)).1 ∈ (p1AA k).grading (i + j)
      rw [hφ_tmul]
      have h := SetLike.GradedMul.mul_mem (map.map_grading i u.1 hu)
        (DifferentialGradedAlgebra.tmul_mem_grading _ _ 0 (-1 + (j + 1)) _ _
          SetLike.GradedOne.one_mem
          (SetLike.GradedMul.mul_mem (p1Eta_mem_grading k) ((p1ForgetHom k).map_grading (j + 1) v.1 hv)))
      rwa [show i + (0 + (-1 + (j + 1))) = i + j by omega] at h)
    (fun w ↦ by
      change φ (dgExtDifferential L V (w : L.M ⊗[k] V.M)) = Q.d (φ w)
      induction (w : L.M ⊗[k] V.M) using TensorProduct.inductionOn with
      | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
      | tmul u v =>
        induction u using DirectSum.Decomposition.inductionOn L.grading with
        | zero => rw [TensorProduct.zero_tmul, map_zero, map_zero, map_zero]
        | add a b ha hb => rw [TensorProduct.add_tmul, map_add, map_add, map_add, map_add, ha, hb]
        | @homogeneous i u =>
          induction v using DirectSum.Decomposition.inductionOn V.grading with
          | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero, map_zero]
          | add a b ha hb => rw [TensorProduct.tmul_add, map_add, map_add, map_add, map_add, ha, hb]
          | @homogeneous j v =>
            apply Subtype.ext
            rw [dgExtDifferential_tmul L V i u v.1, map_add φ, map_zsmul φ]
            have htail : aaOf k (1 ⊗ₜ[k] (p1Eta k * (p1ForgetHom k).toAlgebraHom v.1.1)) ∈
                (p1AA k).grading (0 + (-1 + (j + 1))) :=
              DifferentialGradedAlgebra.tmul_mem_grading _ _ 0 (-1 + (j + 1)) _ _
                SetLike.GradedOne.one_mem
                (SetLike.GradedMul.mul_mem (p1Eta_mem_grading k) ((p1ForgetHom k).map_grading (j + 1) v.1.1 v.2))
            have hl := (p1AA k).leibniz i (0 + (-1 + (j + 1))) (map.toAlgebraHom u.1.1) _
              (map.map_grading i u.1.1 u.2) htail
            change (φ (L.d u.1 ⊗ₜ[k] v.1)).1 + (i.negOnePow : ℤ) • (φ (u.1 ⊗ₜ[k] V.d v.1)).1 =
              P ((p1AA k).d (φ (u.1 ⊗ₜ[k] v.1)).1)
            rw [hφ_tmul, hφ_tmul, hφ_tmul, hl, map_add, map_zsmul, ← map.map_d u.1.1,
              hM_comm (A.d u.1.1), hM_comm u.1.1, pinProj_true_d_one_tmul_eta k p₁ hp₁_one v.1.1]
            have hfix : P (aaOf k (1 ⊗ₜ[k] (p1Eta k * (p1ForgetHom k).toAlgebraHom v.1.1))) =
                aaOf k (1 ⊗ₜ[k] (p1Eta k * (p1ForgetHom k).toAlgebraHom v.1.1)) := by
              rw [show P _ = _ from aaTensorProj_tmul k p₁ (pinProj k true) 1 _, hp₁_one]
              congr 1; congr 1
              have heta_fix : pinProj k true (p1Eta k) = p1Eta k := by
                rw [p1Eta_pinProj]; rfl
              conv_lhs => rw [← heta_fix, ← pinProj_false_p1ForgetHom k v.1.1]
              exact (pinProj_mul_eq k true false (by simp) _ _).trans
                (by rw [heta_fix, pinProj_false_p1ForgetHom])
            rw [hfix, mul_neg]
            change _ + (i.negOnePow : ℤ) • (map.toAlgebraHom u.1.1 *
              aaOf k (1 ⊗ₜ[k] (p1Eta k * (p1ForgetHom k).toAlgebraHom ((1 : ℤ).negOnePow • (p1DiagFD k).toDGA.d v.1.1)))) = _
            simp only [Int.negOnePow_one, Units.neg_smul, one_smul, map_neg, mul_neg, TensorProduct.tmul_neg]; rfl)
    (fun z w ↦ by
      induction (w : L.M ⊗[k] V.M) using TensorProduct.inductionOn with
      | add a b ha hb =>
        exact (congrArg φ (map_add _ a b)).trans ((map_add φ _ _).trans
          ((congrArg₂ (· + ·) ha hb).trans ((map_add _ _ _).symm.trans (congrArg _ (map_add φ a b).symm))))
      | tmul u v =>
        change φ (leftActionTotal A (degreeZero k k) M.rightModule M.leftAction.val z (u ⊗ₜ[k] v)) =
          leftActionTotal A (degreeZero k k) (mkLeftBim k Q act hQbim_gr hQbim_one hQbim_mul hQbim_d).rightModule
            (mkLeftBim k Q act hQbim_gr hQbim_one hQbim_mul hQbim_d).leftAction.val z (φ (u ⊗ₜ[k] v))
        rw [leftIdemTensorBim_leftActionTotal]
        refine Eq.trans ?_ (mkLeftBim_leftActionTotal k Q act hQbim_gr hQbim_one hQbim_mul hQbim_d z (φ (u ⊗ₜ[k] v))).symm
        apply Subtype.ext
        have hlhs : (φ (⟨z * u.1, show z * u.1 * e04 = z * u.1 by rw [mul_assoc, show u.1 * e04 = u.1 from u.2]⟩ ⊗ₜ[k] v)).1 =
            map.toAlgebraHom (z * u.1) * aaOf k (1 ⊗ₜ[k] (p1Eta k * (p1ForgetHom k).toAlgebraHom v.1)) := rfl
        have hrhs : (φ (u ⊗ₜ[k] v)).1 =
            map.toAlgebraHom u.1 * aaOf k (1 ⊗ₜ[k] (p1Eta k * (p1ForgetHom k).toAlgebraHom v.1)) := rfl
        change (φ (⟨z * u.1, _⟩ ⊗ₜ[k] v)).1 = map.toAlgebraHom z * (φ (u ⊗ₜ[k] v)).1
        rw [hlhs, hrhs, map_mul, mul_assoc])
  exact isLeftKFlat_of_bijective k fBim hφ_bij
    (isLeftKFlat_leftIdemTensorBim k e04 h1.1 h1.2.1 h1.2.2 V
      (isBoundedDG_shift k (rightIdemDGMod_bounded k (p1DiagFD k) (5 : Fin 8)) 1))

set_option maxHeartbeats 600000 in
/-- Unified left K-flatness for `aaTensorProj k (pinProj k true) p₂` as a left `(A₀ ⊗ B₂)`-bimodule. -/
lemma isLeftKFlat_aaTensorProj_tf (B₂ : FiniteDirectedDGA k)
    (φ₂ : B₂.toDGA.Hom (p1PinFD k).toDGA)
    (p₂ : Module.End k (p1PinFD k).toDGA.A)
    (hp₂ : ∀ x, p₂ (p₂ x) = p₂ x) (hp₂_one : p₂ 1 = 1)
    (eφ₂ : B₂.toDGA.A ≃ₗ[k] LinearMap.range p₂) (heφ₂ : ∀ x, (eφ₂ x).1 = φ₂.toAlgebraHom x)
    (hM_comm : ∀ (u : ((p1DiagFD k).toDGA.tensorProduct B₂.toDGA).A) (w : (p1AA k).A),
      aaTensorProj k (pinProj k true) p₂
        ((DifferentialGradedAlgebra.tensorHomPair (p1ForgetHom k) φ₂).toAlgebraHom u * w) =
      (DifferentialGradedAlgebra.tensorHomPair (p1ForgetHom k) φ₂).toAlgebraHom u *
        aaTensorProj k (pinProj k true) p₂ w)
    (hgr : ∀ n z, z ∈ (p1AA k).grading n → aaTensorProj k (pinProj k true) p₂ z ∈ (p1AA k).grading n)
    (hdsq : ∀ z : LinearMap.range (aaTensorProj k (pinProj k true) p₂),
      aaTensorProj k (pinProj k true) p₂
        ((p1AA k).d (aaTensorProj k (pinProj k true) p₂ ((p1AA k).d z.1))) = 0) :
    let P := aaTensorProj k (pinProj k true) p₂
    let Q := aaTensorProjDGMod k (pinProj k true) p₂
      (fun x ↦ by rw [show pinProj k true (pinProj k true x) = (pinProj k true).comp (pinProj k true) x from rfl]; simp [pinProj_comp])
      hp₂ hgr hdsq
    let map := DifferentialGradedAlgebra.tensorHomPair (p1ForgetHom k) φ₂
    let act : ((p1DiagFD k).toDGA.tensorProduct B₂.toDGA).A →ₗ[k] Module.End k Q.M :=
      { toFun := fun u ↦
          { toFun := fun t ↦ ⟨map.toAlgebraHom u * t.1, by
              obtain ⟨w, hw⟩ := t.2
              refine ⟨map.toAlgebraHom u * w, ?_⟩
              rw [hM_comm, hw]⟩
            map_add' := fun t₁ t₂ ↦ Subtype.ext (by change map.toAlgebraHom u * (t₁.1 + t₂.1) = _; exact mul_add _ _ _)
            map_smul' := fun r t ↦ Subtype.ext (by change map.toAlgebraHom u * (r • t.1) = _; exact mul_smul_comm _ _ _) }
        map_add' := fun u₁ u₂ ↦ LinearMap.ext fun t ↦ Subtype.ext (by
          change map.toAlgebraHom (u₁ + u₂) * t.1 = _; rw [map_add, add_mul]; rfl)
        map_smul' := fun r u ↦ LinearMap.ext fun t ↦ Subtype.ext (by
          change map.toAlgebraHom (r • u) * t.1 = _; rw [map_smul, smul_mul_assoc]; rfl) }
    ∀ (hQbim_gr hQbim_one hQbim_mul hQbim_d),
    IsLeftKFlat k (mkLeftBim k Q act hQbim_gr hQbim_one hQbim_mul hQbim_d) := by
  intro P Q map act hQbim_gr hQbim_one hQbim_mul hQbim_d
  have h1 := p1Idem4_tensor_right k B₂
  let A := (p1DiagFD k).toDGA.tensorProduct B₂.toDGA
  let e40 : A.A := GradedTensorProduct.of k (p1DiagFD k).toDGA.grading B₂.toDGA.grading
    ((p1DiagFD k).idem (4 : Fin 8) ⊗ₜ[k] 1)
  let L := leftIdemDGMod k e40 h1.1 h1.2.1 h1.2.2
  let R5 := rightIdemDGMod k ((p1DiagFD k).idem (5 : Fin 8))
    ((p1DiagFD k).idem_self (5 : Fin 8)) ((p1DiagFD k).idem_deg0 (5 : Fin 8)) ((p1DiagFD k).idem_d (5 : Fin 8))
  let V := DifferentialGradedModule.shift R5 1
  let M := leftIdemTensorBim k e40 h1.1 h1.2.1 h1.2.2 V
  have hbase := aaSubTF_mul_bijective_gen k B₂ φ₂ p₂ hp₂ eφ₂ heφ₂
  let eL : L.M ≃ₗ[k] leftIdemSub k e40 := LinearEquiv.ofEq _ _ (modIdemSub_regular_eq k e40)
  let fRaw : leftIdemSub k e40 ⊗[k] rightIdemSub k ((p1DiagFD k).idem (5 : Fin 8)) →ₗ[k] (p1AA k).A :=
    TensorProduct.lift
      { toFun := fun u ↦
          { toFun := fun v ↦ map.toAlgebraHom u.1 * aaOf k ((p1Eta k * (p1ForgetHom k).toAlgebraHom v.1) ⊗ₜ[k] 1)
            map_add' := fun v₁ v₂ ↦ by
              change _ * aaOf k ((p1Eta k * (p1ForgetHom k).toAlgebraHom (v₁.1 + v₂.1)) ⊗ₜ[k] 1) = _
              rw [map_add, mul_add, TensorProduct.add_tmul, map_add, mul_add]
            map_smul' := fun r v ↦ by
              change _ * aaOf k ((p1Eta k * (p1ForgetHom k).toAlgebraHom (r • v.1)) ⊗ₜ[k] 1) = _
              rw [map_smul, mul_smul_comm, ← TensorProduct.smul_tmul', map_smul, mul_smul_comm]; rfl }
        map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [map_add, add_mul]
        map_smul' := fun r _ ↦ LinearMap.ext fun _ ↦ by simp [map_smul, smul_mul_assoc] }
  have hmem : ∀ w, fRaw w ∈ LinearMap.range P := fun w ↦ by
    rw [aaTensorProj_range, ← hbase.2]; exact ⟨w, rfl⟩
  let φ : L.M ⊗[k] V.M →ₗ[k] Q.M :=
    (fRaw.codRestrict (LinearMap.range P) hmem).comp
      (TensorProduct.congr eL (LinearEquiv.refl k _)).toLinearMap
  have hφ_bij : Function.Bijective φ := by
    constructor
    · intro x y hxy
      exact (TensorProduct.congr eL (LinearEquiv.refl k _)).injective
        (hbase.1 (congrArg Subtype.val hxy))
    · rintro ⟨z, hz⟩
      rw [aaTensorProj_range, ← hbase.2] at hz
      obtain ⟨w, rfl⟩ := hz
      refine ⟨(TensorProduct.congr eL (LinearEquiv.refl k _)).symm w, Subtype.ext ?_⟩
      change fRaw ((TensorProduct.congr eL (LinearEquiv.refl k _))
        ((TensorProduct.congr eL (LinearEquiv.refl k _)).symm w)) = fRaw w
      rw [LinearEquiv.apply_symm_apply]
  have hφ_tmul : ∀ (u : L.M) (v : V.M),
      (φ (u ⊗ₜ[k] v)).1 = map.toAlgebraHom u.1 * aaOf k ((p1Eta k * (p1ForgetHom k).toAlgebraHom v.1) ⊗ₜ[k] 1) :=
    fun _ _ ↦ rfl
  let fBim : M ⟶ mkLeftBim k Q act hQbim_gr hQbim_one hQbim_mul hQbim_d := mkLeftBimHom k φ
    (fun n w hw ↦ by
      change w ∈ dgExtGrading L V n at hw
      refine Submodule.span_induction (p := fun t _ ↦ φ t ∈ Q.grading n) ?_
        (by rw [map_zero φ]; exact zero_mem _)
        (fun a b _ _ ha hb ↦ by rw [map_add φ]; exact add_mem ha hb)
        (fun r a _ ha ↦ by rw [map_smul φ]; exact Submodule.smul_mem _ r ha) hw
      rintro _ ⟨i, j, u, v, hu, hv, rfl, rfl⟩
      change (φ (u ⊗ₜ[k] v)).1 ∈ (p1AA k).grading (i + j)
      rw [hφ_tmul]
      have h := SetLike.GradedMul.mul_mem (map.map_grading i u.1 hu)
        (DifferentialGradedAlgebra.tmul_mem_grading _ _ (-1 + (j + 1)) 0 _ _
          (SetLike.GradedMul.mul_mem (p1Eta_mem_grading k) ((p1ForgetHom k).map_grading (j + 1) v.1 hv))
          SetLike.GradedOne.one_mem)
      rwa [show i + ((-1 + (j + 1)) + 0) = i + j by omega] at h)
    (fun w ↦ by
      change φ (dgExtDifferential L V (w : L.M ⊗[k] V.M)) = Q.d (φ w)
      induction (w : L.M ⊗[k] V.M) using TensorProduct.inductionOn with
      | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
      | tmul u v =>
        induction u using DirectSum.Decomposition.inductionOn L.grading with
        | zero => rw [TensorProduct.zero_tmul, map_zero, map_zero, map_zero]
        | add a b ha hb => rw [TensorProduct.add_tmul, map_add, map_add, map_add, map_add, ha, hb]
        | @homogeneous i u =>
          induction v using DirectSum.Decomposition.inductionOn V.grading with
          | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero, map_zero]
          | add a b ha hb => rw [TensorProduct.tmul_add, map_add, map_add, map_add, map_add, ha, hb]
          | @homogeneous j v =>
            apply Subtype.ext
            rw [dgExtDifferential_tmul L V i u v.1, map_add φ, map_zsmul φ]
            have htail : aaOf k ((p1Eta k * (p1ForgetHom k).toAlgebraHom v.1.1) ⊗ₜ[k] 1) ∈
                (p1AA k).grading ((-1 + (j + 1)) + 0) :=
              DifferentialGradedAlgebra.tmul_mem_grading _ _ (-1 + (j + 1)) 0 _ _
                (SetLike.GradedMul.mul_mem (p1Eta_mem_grading k) ((p1ForgetHom k).map_grading (j + 1) v.1.1 v.2))
                SetLike.GradedOne.one_mem
            have hl := (p1AA k).leibniz i ((-1 + (j + 1)) + 0) (map.toAlgebraHom u.1.1) _
              (map.map_grading i u.1.1 u.2) htail
            change (φ (L.d u.1 ⊗ₜ[k] v.1)).1 + (i.negOnePow : ℤ) • (φ (u.1 ⊗ₜ[k] V.d v.1)).1 =
              P ((p1AA k).d (φ (u.1 ⊗ₜ[k] v.1)).1)
            rw [hφ_tmul, hφ_tmul, hφ_tmul, hl, map_add, map_zsmul, ← map.map_d u.1.1,
              hM_comm (A.d u.1.1), hM_comm u.1.1, pinProj_true_d_eta_tmul_one k p₂ hp₂_one v.1.1]
            have hfix : P (aaOf k ((p1Eta k * (p1ForgetHom k).toAlgebraHom v.1.1) ⊗ₜ[k] 1)) =
                aaOf k ((p1Eta k * (p1ForgetHom k).toAlgebraHom v.1.1) ⊗ₜ[k] 1) := by
              rw [show P _ = _ from aaTensorProj_tmul k (pinProj k true) p₂ _ 1, hp₂_one]
              congr 1; congr 1
              have heta_fix : pinProj k true (p1Eta k) = p1Eta k := by
                rw [p1Eta_pinProj]; rfl
              conv_lhs => rw [← heta_fix, ← pinProj_false_p1ForgetHom k v.1.1]
              exact (pinProj_mul_eq k true false (by simp) _ _).trans
                (by rw [heta_fix, pinProj_false_p1ForgetHom])
            rw [hfix, mul_neg]
            change _ + (i.negOnePow : ℤ) • (map.toAlgebraHom u.1.1 *
              aaOf k ((p1Eta k * (p1ForgetHom k).toAlgebraHom ((1 : ℤ).negOnePow • (p1DiagFD k).toDGA.d v.1.1)) ⊗ₜ[k] 1)) = _
            simp only [Int.negOnePow_one, Units.neg_smul, one_smul, map_neg, mul_neg, TensorProduct.neg_tmul]; rfl)
    (fun z w ↦ by
      induction (w : L.M ⊗[k] V.M) using TensorProduct.inductionOn with
      | add a b ha hb =>
        exact (congrArg φ (map_add _ a b)).trans ((map_add φ _ _).trans
          ((congrArg₂ (· + ·) ha hb).trans ((map_add _ _ _).symm.trans (congrArg _ (map_add φ a b).symm))))
      | tmul u v =>
        change φ (leftActionTotal A (degreeZero k k) M.rightModule M.leftAction.val z (u ⊗ₜ[k] v)) =
          leftActionTotal A (degreeZero k k) (mkLeftBim k Q act hQbim_gr hQbim_one hQbim_mul hQbim_d).rightModule
            (mkLeftBim k Q act hQbim_gr hQbim_one hQbim_mul hQbim_d).leftAction.val z (φ (u ⊗ₜ[k] v))
        rw [leftIdemTensorBim_leftActionTotal]
        refine Eq.trans ?_ (mkLeftBim_leftActionTotal k Q act hQbim_gr hQbim_one hQbim_mul hQbim_d z (φ (u ⊗ₜ[k] v))).symm
        apply Subtype.ext
        have hlhs : (φ (⟨z * u.1, show z * u.1 * e40 = z * u.1 by rw [mul_assoc, show u.1 * e40 = u.1 from u.2]⟩ ⊗ₜ[k] v)).1 =
            map.toAlgebraHom (z * u.1) * aaOf k ((p1Eta k * (p1ForgetHom k).toAlgebraHom v.1) ⊗ₜ[k] 1) := rfl
        have hrhs : (φ (u ⊗ₜ[k] v)).1 =
            map.toAlgebraHom u.1 * aaOf k ((p1Eta k * (p1ForgetHom k).toAlgebraHom v.1) ⊗ₜ[k] 1) := rfl
        change (φ (⟨z * u.1, _⟩ ⊗ₜ[k] v)).1 = map.toAlgebraHom z * (φ (u ⊗ₜ[k] v)).1
        rw [hlhs, hrhs, map_mul, mul_assoc])
  exact isLeftKFlat_of_bijective k fBim hφ_bij
    (isLeftKFlat_leftIdemTensorBim k e40 h1.1 h1.2.1 h1.2.2 V
      (isBoundedDG_shift k (rightIdemDGMod_bounded k (p1DiagFD k) (5 : Fin 8)) 1))

/-- Helper: `aaTensorProj k p₁ p₂` preserves the grading for our three choices of `(p₁, p₂)`. -/
lemma aaTensorProj_mem_grading_rightPin (n : ℤ) (z : (p1AA k).A) (hz : z ∈ (p1AA k).grading n) :
    aaTensorProj k LinearMap.id (pinProj k true) z ∈ (p1AA k).grading n := by
  rw [aaTensorProj_id_true]
  exact add_mem (aaProj_mem_grading k false true n z hz) (aaProj_mem_grading k true true n z hz)

lemma aaTensorProj_mem_grading_leftPin (n : ℤ) (z : (p1AA k).A) (hz : z ∈ (p1AA k).grading n) :
    aaTensorProj k (pinProj k true) LinearMap.id z ∈ (p1AA k).grading n := by
  rw [aaTensorProj_true_id]
  exact add_mem (aaProj_mem_grading k true false n z hz) (aaProj_mem_grading k true true n z hz)

lemma aaTensorProj_dsq_rightPin (z : LinearMap.range (aaTensorProj k LinearMap.id (pinProj k true))) :
    aaTensorProj k LinearMap.id (pinProj k true)
      ((p1AA k).d (aaTensorProj k LinearMap.id (pinProj k true) ((p1AA k).d z.1))) = 0 := by
  let P := aaTensorProj k LinearMap.id (pinProj k true)
  have hdd : (p1AA k).d ((p1AA k).d z.1) = 0 := LinearMap.congr_fun (p1AA k).d_comp_d _
  have hkill : ∀ (a : Bool) (u : (p1AA k).A), u ∈ aaSub k a false → P ((p1AA k).d u) = 0 := by
    intro a u hu
    change aaTensorProj k LinearMap.id (pinProj k true) ((p1AA k).d u) = 0
    rw [aaTensorProj_id_true, aaProj_d_eq_zero k (Or.inr (Or.inl ⟨rfl, rfl⟩)) hu,
      aaProj_d_eq_zero k (Or.inr (Or.inl ⟨rfl, rfl⟩)) hu, add_zero]
  have hsum_t : (p1AA k).d z.1 =
      aaProj k false false ((p1AA k).d z.1) + aaProj k true false ((p1AA k).d z.1) + P ((p1AA k).d z.1) := by
    change _ = _ + _ + aaTensorProj k LinearMap.id (pinProj k true) ((p1AA k).d z.1)
    rw [aaTensorProj_id_true, ← add_assoc, aaProj_sum]
  have hP2 : P ((p1AA k).d ((p1AA k).d z.1)) =
      P ((p1AA k).d (aaProj k false false ((p1AA k).d z.1))) +
      P ((p1AA k).d (aaProj k true false ((p1AA k).d z.1))) +
      P ((p1AA k).d (P ((p1AA k).d z.1))) := by
    conv_lhs => rw [hsum_t]
    rw [map_add (p1AA k).d, map_add (p1AA k).d, map_add P, map_add P]
  rw [hdd, map_zero, hkill false _ ⟨_, rfl⟩, hkill true _ ⟨_, rfl⟩, zero_add, zero_add] at hP2
  exact hP2.symm

lemma aaTensorProj_dsq_leftPin (z : LinearMap.range (aaTensorProj k (pinProj k true) LinearMap.id)) :
    aaTensorProj k (pinProj k true) LinearMap.id
      ((p1AA k).d (aaTensorProj k (pinProj k true) LinearMap.id ((p1AA k).d z.1))) = 0 := by
  let P := aaTensorProj k (pinProj k true) LinearMap.id
  have hdd : (p1AA k).d ((p1AA k).d z.1) = 0 := LinearMap.congr_fun (p1AA k).d_comp_d _
  have hkill : ∀ (b : Bool) (u : (p1AA k).A), u ∈ aaSub k false b → P ((p1AA k).d u) = 0 := by
    intro b u hu
    change aaTensorProj k (pinProj k true) LinearMap.id ((p1AA k).d u) = 0
    rw [aaTensorProj_true_id, aaProj_d_eq_zero k (Or.inl ⟨rfl, rfl⟩) hu,
      aaProj_d_eq_zero k (Or.inl ⟨rfl, rfl⟩) hu, add_zero]
  have hsum_t : (p1AA k).d z.1 =
      aaProj k false false ((p1AA k).d z.1) + aaProj k false true ((p1AA k).d z.1) + P ((p1AA k).d z.1) := by
    change _ = _ + _ + aaTensorProj k (pinProj k true) LinearMap.id ((p1AA k).d z.1)
    rw [aaTensorProj_true_id]
    have hs := (aaProj_sum k ((p1AA k).d z.1)).symm
    conv_lhs => rw [hs]
    abel
  have hP2 : P ((p1AA k).d ((p1AA k).d z.1)) =
      P ((p1AA k).d (aaProj k false false ((p1AA k).d z.1))) +
      P ((p1AA k).d (aaProj k false true ((p1AA k).d z.1))) +
      P ((p1AA k).d (P ((p1AA k).d z.1))) := by
    conv_lhs => rw [hsum_t]
    rw [map_add (p1AA k).d, map_add (p1AA k).d, map_add P, map_add P]
  rw [hdd, map_zero, hkill false _ ⟨_, rfl⟩, hkill true _ ⟨_, rfl⟩, zero_add, zero_add] at hP2
  exact hP2.symm

/-- Build the `mkLeftBim` `leibniz` proof for any `aaTensorProjDGMod` whose projection commutes
with left multiplication by `map u`. -/
lemma aaTensorProj_leftBim_leibniz {A : DifferentialGradedAlgebra.{0, 0} k}
    (map : A.Hom (p1AA k))
    (p₁ p₂ : Module.End k (p1PinFD k).toDGA.A)
    (hp₁ : ∀ x, p₁ (p₁ x) = p₁ x) (hp₂ : ∀ x, p₂ (p₂ x) = p₂ x)
    (hgr : ∀ n z, z ∈ (p1AA k).grading n → aaTensorProj k p₁ p₂ z ∈ (p1AA k).grading n)
    (hdsq : ∀ z : LinearMap.range (aaTensorProj k p₁ p₂),
      aaTensorProj k p₁ p₂ ((p1AA k).d (aaTensorProj k p₁ p₂ ((p1AA k).d z.1))) = 0)
    (hcomm : ∀ (u : A.A) (w : (p1AA k).A),
      aaTensorProj k p₁ p₂ (map.toAlgebraHom u * w) = map.toAlgebraHom u * aaTensorProj k p₁ p₂ w)
    (n : ℤ) (z : A.A) (t : (aaTensorProjDGMod k p₁ p₂ hp₁ hp₂ hgr hdsq).M) (hz : z ∈ A.grading n) :
    map.toAlgebraHom (A.d z) * t.1 =
      aaTensorProj k p₁ p₂ ((p1AA k).d (map.toAlgebraHom z * t.1)) -
        (n.negOnePow : ℤ) • (map.toAlgebraHom z * aaTensorProj k p₁ p₂ ((p1AA k).d t.1)) := by
  let Q := aaTensorProjDGMod k p₁ p₂ hp₁ hp₂ hgr hdsq
  let := Q.decomposition
  induction t using DirectSum.Decomposition.inductionOn Q.grading with
  | zero =>
    change map.toAlgebraHom (A.d z) * 0 =
      aaTensorProj k p₁ p₂ ((p1AA k).d (map.toAlgebraHom z * 0)) -
        (n.negOnePow : ℤ) • (map.toAlgebraHom z * aaTensorProj k p₁ p₂ ((p1AA k).d 0))
    simp [map_zero, mul_zero]
  | add t₁ t₂ h₁ h₂ =>
    change map.toAlgebraHom (A.d z) * (t₁.1 + t₂.1) =
      aaTensorProj k p₁ p₂ ((p1AA k).d (map.toAlgebraHom z * (t₁.1 + t₂.1))) -
        (n.negOnePow : ℤ) • (map.toAlgebraHom z * aaTensorProj k p₁ p₂ ((p1AA k).d (t₁.1 + t₂.1)))
    simp only [mul_add, map_add, smul_add, h₁, h₂]; abel
  | @homogeneous m t =>
    have hl := (p1AA k).leibniz n m (map.toAlgebraHom z) t.1.1 (map.map_grading n z hz) t.2
    have hfix : aaTensorProj k p₁ p₂ t.1.1 = t.1.1 := by
      obtain ⟨w, hw⟩ := t.1.2; rw [← hw, aaTensorProj_idem k hp₁ hp₂ w]
    rw [hl, map_add, map_zsmul, ← map.map_d z, hcomm (A.d z), hfix, hcomm z, add_sub_cancel_right]

/-- Helper: `aaTensorProjDGMod` as a left `A`-bimodule via `map`. -/
def aaTensorProjLeftBim {A : DifferentialGradedAlgebra.{0, 0} k}
    (map : A.Hom (p1AA k))
    (p₁ p₂ : Module.End k (p1PinFD k).toDGA.A)
    (hp₁ : ∀ x, p₁ (p₁ x) = p₁ x) (hp₂ : ∀ x, p₂ (p₂ x) = p₂ x)
    (hgr : ∀ n z, z ∈ (p1AA k).grading n → aaTensorProj k p₁ p₂ z ∈ (p1AA k).grading n)
    (hdsq : ∀ z : LinearMap.range (aaTensorProj k p₁ p₂),
      aaTensorProj k p₁ p₂ ((p1AA k).d (aaTensorProj k p₁ p₂ ((p1AA k).d z.1))) = 0)
    (hcomm : ∀ (u : A.A) (w : (p1AA k).A),
      aaTensorProj k p₁ p₂ (map.toAlgebraHom u * w) = map.toAlgebraHom u * aaTensorProj k p₁ p₂ w) :
    Bimodule A (degreeZero k k) :=
  let Q := aaTensorProjDGMod k p₁ p₂ hp₁ hp₂ hgr hdsq
  mkLeftBim k Q
    { toFun := fun u ↦
        { toFun := fun t ↦ ⟨map.toAlgebraHom u * t.1, by obtain ⟨w, hw⟩ := t.2; exact ⟨map.toAlgebraHom u * w, by rw [hcomm, hw]⟩⟩
          map_add' := fun t₁ t₂ ↦ Subtype.ext (by change map.toAlgebraHom u * (t₁.1 + t₂.1) = _; exact mul_add _ _ _)
          map_smul' := fun r t ↦ Subtype.ext (by change map.toAlgebraHom u * (r • t.1) = _; exact mul_smul_comm _ _ _) }
      map_add' := fun u₁ u₂ ↦ LinearMap.ext fun t ↦ Subtype.ext (by
        change map.toAlgebraHom (u₁ + u₂) * t.1 = _; rw [map_add, add_mul]; rfl)
      map_smul' := fun r u ↦ LinearMap.ext fun t ↦ Subtype.ext (by
        change map.toAlgebraHom (r • u) * t.1 = _; rw [map_smul, smul_mul_assoc]; rfl) }
    (fun n p z t hz ht ↦ by
      have h := SetLike.GradedMul.mul_mem (map.map_grading n z hz) ht
      rwa [show n + p = p + n by omega] at h)
    (fun t ↦ Subtype.ext (by change map.toAlgebraHom 1 * t.1 = t.1; rw [map_one, one_mul]))
    (fun z₁ z₂ t ↦ Subtype.ext (by change map.toAlgebraHom (z₁ * z₂) * t.1 = _; rw [map_mul, mul_assoc]; rfl))
    (fun n z t hz ↦ Subtype.ext (aaTensorProj_leftBim_leibniz k map p₁ p₂ hp₁ hp₂ hgr hdsq hcomm n z t hz))

lemma aaTensorProjLeftBim_leftActionTotal {A : DifferentialGradedAlgebra.{0, 0} k}
    (map : A.Hom (p1AA k))
    (p₁ p₂ : Module.End k (p1PinFD k).toDGA.A)
    (hp₁ : ∀ x, p₁ (p₁ x) = p₁ x) (hp₂ : ∀ x, p₂ (p₂ x) = p₂ x)
    (hgr : ∀ n z, z ∈ (p1AA k).grading n → aaTensorProj k p₁ p₂ z ∈ (p1AA k).grading n)
    (hdsq : ∀ z : LinearMap.range (aaTensorProj k p₁ p₂),
      aaTensorProj k p₁ p₂ ((p1AA k).d (aaTensorProj k p₁ p₂ ((p1AA k).d z.1))) = 0)
    (hcomm : ∀ (u : A.A) (w : (p1AA k).A),
      aaTensorProj k p₁ p₂ (map.toAlgebraHom u * w) = map.toAlgebraHom u * aaTensorProj k p₁ p₂ w)
    (a : A.A) (t : (aaTensorProjDGMod k p₁ p₂ hp₁ hp₂ hgr hdsq).M) :
    (leftActionTotal A (degreeZero k k)
      (aaTensorProjLeftBim k map p₁ p₂ hp₁ hp₂ hgr hdsq hcomm).rightModule
      (aaTensorProjLeftBim k map p₁ p₂ hp₁ hp₂ hgr hdsq hcomm).leftAction.val a t).1 =
      map.toAlgebraHom a * t.1 := by
  dsimp only [aaTensorProjLeftBim]
  exact congrArg Subtype.val (mkLeftBim_leftActionTotal k _ _ _ _ _ _ a t)

/-- Helper: `aaSub k false true` and `aaSub k true false` are left K-flat over `D`. -/
lemma isLeftKFlat_aaSubLeftBimD_ft : IsLeftKFlat k (aaSubLeftBimD k false true) := by
  have hp_idem : ∀ (b : Bool) (x : (p1PinFD k).toDGA.A), pinProj k b (pinProj k b x) = pinProj k b x :=
    fun b x ↦ by rw [show pinProj k b (pinProj k b x) = (pinProj k b).comp (pinProj k b) x from rfl]; simp [pinProj_comp]
  have hcomm : ∀ (u : ((p1DiagFD k).toDGA.tensorProduct (p1DiagFD k).toDGA).A) (w : (p1AA k).A),
      aaTensorProj k (pinProj k false) (pinProj k true)
        ((DifferentialGradedAlgebra.tensorHomPair (p1ForgetHom k) (p1ForgetHom k)).toAlgebraHom u * w) =
      (DifferentialGradedAlgebra.tensorHomPair (p1ForgetHom k) (p1ForgetHom k)).toAlgebraHom u *
        aaTensorProj k (pinProj k false) (pinProj k true) w := fun u w ↦ by
    rw [aaTensorProj_eq_aaProj, aaTensorProj_eq_aaProj, aaProj_mul_ff_left k false true (mapD_mem_aaSubFF k u)]
  have hgr : ∀ n z, z ∈ (p1AA k).grading n → aaTensorProj k (pinProj k false) (pinProj k true) z ∈ (p1AA k).grading n :=
    fun n z hz ↦ by rw [aaTensorProj_eq_aaProj]; exact aaProj_mem_grading k false true n z hz
  have hdsq : ∀ z : LinearMap.range (aaTensorProj k (pinProj k false) (pinProj k true)),
      aaTensorProj k (pinProj k false) (pinProj k true)
        ((p1AA k).d (aaTensorProj k (pinProj k false) (pinProj k true) ((p1AA k).d z.1))) = 0 := by
    rintro ⟨z, w, rfl⟩
    change aaTensorProj k (pinProj k false) (pinProj k true)
      ((p1AA k).d (aaTensorProj k (pinProj k false) (pinProj k true)
        ((p1AA k).d (aaTensorProj k (pinProj k false) (pinProj k true) w)))) = 0
    rw [aaTensorProj_eq_aaProj, aaTensorProj_eq_aaProj, aaTensorProj_eq_aaProj]
    exact aaProj_d_sq k false true ⟨aaProj k false true w, ⟨w, rfl⟩⟩
  let B := aaTensorProjLeftBim k (DifferentialGradedAlgebra.tensorHomPair (p1ForgetHom k) (p1ForgetHom k))
    (pinProj k false) (pinProj k true) (hp_idem false) (hp_idem true) hgr hdsq hcomm
  have hB : IsLeftKFlat k B :=
    isLeftKFlat_aaTensorProj_ft k (p1DiagFD k) (p1ForgetHom k) (pinProj k false)
      (hp_idem false) (by rw [pinProj_one]; rfl) (p1ForgetEquiv k) (fun _ ↦ rfl) hcomm hgr hdsq
      (fun n p z t hz ht ↦ by have h := SetLike.GradedMul.mul_mem ((DifferentialGradedAlgebra.tensorHomPair (p1ForgetHom k) (p1ForgetHom k)).map_grading n z hz) ht; rwa [show n + p = p + n by omega] at h)
      (fun t ↦ Subtype.ext (by change (DifferentialGradedAlgebra.tensorHomPair (p1ForgetHom k) (p1ForgetHom k)).toAlgebraHom 1 * t.1 = t.1; rw [map_one, one_mul]))
      (fun z₁ z₂ t ↦ Subtype.ext (by change (DifferentialGradedAlgebra.tensorHomPair (p1ForgetHom k) (p1ForgetHom k)).toAlgebraHom (z₁ * z₂) * t.1 = _; rw [map_mul, mul_assoc]; rfl))
      (fun n z t hz ↦ Subtype.ext (aaTensorProj_leftBim_leibniz k _ _ _ _ _ hgr hdsq hcomm n z t hz))
  have heq : LinearMap.range (aaTensorProj k (pinProj k false) (pinProj k true)) = aaSub k false true := by
    ext z; simp only [LinearMap.mem_range, aaTensorProj_eq_aaProj]; rfl
  let e : B.rightModule.M ≃ₗ[k] (aaSubLeftBimD k false true).rightModule.M := LinearEquiv.ofEq _ _ heq
  exact isLeftKFlat_of_bijective k
    (mkLeftBimHom k e.toLinearMap (fun _ _ hx ↦ hx)
      (fun x ↦ Subtype.ext (aaTensorProj_eq_aaProj k false true _))
      (fun a x ↦ Subtype.ext ((aaTensorProjLeftBim_leftActionTotal k _ _ _ _ _ hgr hdsq hcomm a x).trans
        (congrArg Subtype.val (aaSubLeftBimD_leftActionTotal k false true a (e x))).symm)))
    e.bijective hB

lemma isLeftKFlat_aaSubLeftBimD_tf : IsLeftKFlat k (aaSubLeftBimD k true false) := by
  have hp_idem : ∀ (b : Bool) (x : (p1PinFD k).toDGA.A), pinProj k b (pinProj k b x) = pinProj k b x :=
    fun b x ↦ by rw [show pinProj k b (pinProj k b x) = (pinProj k b).comp (pinProj k b) x from rfl]; simp [pinProj_comp]
  have hcomm : ∀ (u : ((p1DiagFD k).toDGA.tensorProduct (p1DiagFD k).toDGA).A) (w : (p1AA k).A),
      aaTensorProj k (pinProj k true) (pinProj k false)
        ((DifferentialGradedAlgebra.tensorHomPair (p1ForgetHom k) (p1ForgetHom k)).toAlgebraHom u * w) =
      (DifferentialGradedAlgebra.tensorHomPair (p1ForgetHom k) (p1ForgetHom k)).toAlgebraHom u *
        aaTensorProj k (pinProj k true) (pinProj k false) w := fun u w ↦ by
    rw [aaTensorProj_eq_aaProj, aaTensorProj_eq_aaProj, aaProj_mul_ff_left k true false (mapD_mem_aaSubFF k u)]
  have hgr : ∀ n z, z ∈ (p1AA k).grading n → aaTensorProj k (pinProj k true) (pinProj k false) z ∈ (p1AA k).grading n :=
    fun n z hz ↦ by rw [aaTensorProj_eq_aaProj]; exact aaProj_mem_grading k true false n z hz
  have hdsq : ∀ z : LinearMap.range (aaTensorProj k (pinProj k true) (pinProj k false)),
      aaTensorProj k (pinProj k true) (pinProj k false)
        ((p1AA k).d (aaTensorProj k (pinProj k true) (pinProj k false) ((p1AA k).d z.1))) = 0 := by
    rintro ⟨z, w, rfl⟩
    change aaTensorProj k (pinProj k true) (pinProj k false)
      ((p1AA k).d (aaTensorProj k (pinProj k true) (pinProj k false)
        ((p1AA k).d (aaTensorProj k (pinProj k true) (pinProj k false) w)))) = 0
    rw [aaTensorProj_eq_aaProj, aaTensorProj_eq_aaProj, aaTensorProj_eq_aaProj]
    exact aaProj_d_sq k true false ⟨aaProj k true false w, ⟨w, rfl⟩⟩
  let B := aaTensorProjLeftBim k (DifferentialGradedAlgebra.tensorHomPair (p1ForgetHom k) (p1ForgetHom k))
    (pinProj k true) (pinProj k false) (hp_idem true) (hp_idem false) hgr hdsq hcomm
  have hB : IsLeftKFlat k B :=
    isLeftKFlat_aaTensorProj_tf k (p1DiagFD k) (p1ForgetHom k) (pinProj k false)
      (hp_idem false) (by rw [pinProj_one]; rfl) (p1ForgetEquiv k) (fun _ ↦ rfl) hcomm hgr hdsq
      (fun n p z t hz ht ↦ by have h := SetLike.GradedMul.mul_mem ((DifferentialGradedAlgebra.tensorHomPair (p1ForgetHom k) (p1ForgetHom k)).map_grading n z hz) ht; rwa [show n + p = p + n by omega] at h)
      (fun t ↦ Subtype.ext (by change (DifferentialGradedAlgebra.tensorHomPair (p1ForgetHom k) (p1ForgetHom k)).toAlgebraHom 1 * t.1 = t.1; rw [map_one, one_mul]))
      (fun z₁ z₂ t ↦ Subtype.ext (by change (DifferentialGradedAlgebra.tensorHomPair (p1ForgetHom k) (p1ForgetHom k)).toAlgebraHom (z₁ * z₂) * t.1 = _; rw [map_mul, mul_assoc]; rfl))
      (fun n z t hz ↦ Subtype.ext (aaTensorProj_leftBim_leibniz k _ _ _ _ _ hgr hdsq hcomm n z t hz))
  have heq : LinearMap.range (aaTensorProj k (pinProj k true) (pinProj k false)) = aaSub k true false := by
    ext z; simp only [LinearMap.mem_range, aaTensorProj_eq_aaProj]; rfl
  let e : B.rightModule.M ≃ₗ[k] (aaSubLeftBimD k true false).rightModule.M := LinearEquiv.ofEq _ _ heq
  exact isLeftKFlat_of_bijective k
    (mkLeftBimHom k e.toLinearMap (fun _ _ hx ↦ hx)
      (fun x ↦ Subtype.ext (aaTensorProj_eq_aaProj k true false _))
      (fun a x ↦ Subtype.ext ((aaTensorProjLeftBim_leftActionTotal k _ _ _ _ _ hgr hdsq hcomm a x).trans
        (congrArg Subtype.val (aaSubLeftBimD_leftActionTotal k true false a (e x))).symm)))
    e.bijective hB

/-- Component mask projection on `PSAlg k`. -/
def psMaskProj (b1 b2 b12 b21 : Bool) : Module.End k (PSAlg k) where
  toFun x := ⟨x.d0, if b1 then x.j1 else 0, if b2 then x.j2 else 0,
    if b12 then x.u12 else 0, if b21 then x.u21 else 0⟩
  map_add' x y := by apply PSAlg.ext_val <;> cases b1 <;> cases b2 <;> cases b12 <;> cases b21 <;> simp
  map_smul' r x := by apply PSAlg.ext_val <;> cases b1 <;> cases b2 <;> cases b12 <;> cases b21 <;> simp

lemma psMaskProj_idem (b1 b2 b12 b21 : Bool) (x : PSAlg k) :
    psMaskProj k b1 b2 b12 b21 (psMaskProj k b1 b2 b12 b21 x) = psMaskProj k b1 b2 b12 b21 x := by
  apply PSAlg.ext_val <;> cases b1 <;> cases b2 <;> cases b12 <;> cases b21 <;> rfl

lemma psMaskProj_mem_grading (b1 b2 b12 b21 : Bool) (n : ℤ) (x : PSAlg k)
    (hx : x ∈ (puncturedSquareFD k).toDGA.grading n) :
    psMaskProj k b1 b2 b12 b21 x ∈ (puncturedSquareFD k).toDGA.grading n := by
  refine ⟨hx.1, ?_, ?_, ?_, ?_⟩
  · cases b1 <;> [exact zero_mem _; exact hx.2.1]
  · cases b2 <;> [exact zero_mem _; exact hx.2.2.1]
  · cases b12 <;> [exact zero_mem _; exact hx.2.2.2.1]
  · cases b21 <;> [exact zero_mem _; exact hx.2.2.2.2]

/-- Underlying DG `k`-module of a masked sub-bimodule of `PSAlg k`. -/
def psMaskDGMod (b1 b2 b12 b21 : Bool)
    (hd : ∀ x : LinearMap.range (psMaskProj k b1 b2 b12 b21),
      PSAlg.diff k x.1 ∈ LinearMap.range (psMaskProj k b1 b2 b12 b21)) :
    DifferentialGradedModule.{0, 0, 0} (degreeZero k k) :=
  let C := PSAlg.toDGA k
  let S := LinearMap.range (psMaskProj k b1 b2 b12 b21)
  letI := idemSubDecomposition k C.grading S (psMaskProj k b1 b2 b12 b21)
    (fun x ↦ ⟨x, rfl⟩) (by rintro _ ⟨w, rfl⟩; exact psMaskProj_idem k b1 b2 b12 b21 w)
    (psMaskProj_mem_grading k b1 b2 b12 b21)
  mkDegZeroMod k S (fun n ↦ (C.grading n).comap S.subtype)
    { toFun := fun x ↦ ⟨C.d x.1, hd x⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add C.d _ _)
      map_smul' := fun r _ ↦ Subtype.ext (map_smul C.d r _) }
    (LinearMap.ext fun x ↦ Subtype.ext (LinearMap.congr_fun C.d_comp_d x.1))
    (fun n x hx ↦ C.d_mem n x.1 hx)

/-- Left `A`-action on `psMaskDGMod` via `ψ : A → PSAlg.toDGA k`. -/
def psMaskAct {A : DifferentialGradedAlgebra.{0, 0} k}
    (ψ : A.Hom (PSAlg.toDGA k)) (b1 b2 b12 b21 : Bool)
    (hd : ∀ x : LinearMap.range (psMaskProj k b1 b2 b12 b21),
      PSAlg.diff k x.1 ∈ LinearMap.range (psMaskProj k b1 b2 b12 b21))
    (hl : ∀ (a : A.A) (x : LinearMap.range (psMaskProj k b1 b2 b12 b21)),
      ψ.toAlgebraHom a * x.1 ∈ LinearMap.range (psMaskProj k b1 b2 b12 b21)) :
    A.A →ₗ[k] Module.End k (psMaskDGMod k b1 b2 b12 b21 hd).M where
  toFun a :=
    { toFun := fun x ↦ (⟨(ψ.toAlgebraHom a : PSAlg k) * x.1, hl a x⟩ : LinearMap.range (psMaskProj k b1 b2 b12 b21))
      map_add' := fun _ _ ↦ Subtype.ext (mul_add _ _ _)
      map_smul' := fun r _ ↦ Subtype.ext (mul_smul_comm _ _ _) }
  map_add' a₁ a₂ := LinearMap.ext fun x ↦ Subtype.ext (by
    change ((ψ.toAlgebraHom (a₁ + a₂) : PSAlg k) * x.1) = _
    rw [show (ψ.toAlgebraHom (a₁ + a₂) : PSAlg k) = (ψ.toAlgebraHom a₁ : PSAlg k) + (ψ.toAlgebraHom a₂ : PSAlg k) from map_add _ a₁ a₂, add_mul]; rfl)
  map_smul' r a := LinearMap.ext fun x ↦ Subtype.ext (by
    change ((ψ.toAlgebraHom (r • a) : PSAlg k) * x.1) = _
    rw [show (ψ.toAlgebraHom (r • a) : PSAlg k) = r • (ψ.toAlgebraHom a : PSAlg k) from map_smul _ r a, smul_mul_assoc]; rfl)

/-- A masked sub-bimodule of `PSAlg k` as a DG `(A, k)`-bimodule via `ψ : A → PSAlg.toDGA k`. -/
def psMaskBim {A : DifferentialGradedAlgebra.{0, 0} k}
    (ψ : A.Hom (PSAlg.toDGA k)) (b1 b2 b12 b21 : Bool)
    (hd : ∀ x : LinearMap.range (psMaskProj k b1 b2 b12 b21),
      PSAlg.diff k x.1 ∈ LinearMap.range (psMaskProj k b1 b2 b12 b21))
    (hl : ∀ (a : A.A) (x : LinearMap.range (psMaskProj k b1 b2 b12 b21)),
      ψ.toAlgebraHom a * x.1 ∈ LinearMap.range (psMaskProj k b1 b2 b12 b21)) :
    Bimodule A (degreeZero k k) :=
  let C := PSAlg.toDGA k
  let M := psMaskDGMod k b1 b2 b12 b21 hd
  mkLeftBim k (psMaskDGMod k b1 b2 b12 b21 hd) (psMaskAct k ψ b1 b2 b12 b21 hd hl)
    (fun n p a x ha hx ↦ by
      have h := SetLike.GradedMul.mul_mem (ψ.map_grading n a ha) hx
      rwa [show n + p = p + n by omega] at h)
    (fun x ↦ Subtype.ext (by change (ψ.toAlgebraHom 1 : PSAlg k) * x.1 = x.1; rw [show (ψ.toAlgebraHom 1 : PSAlg k) = 1 from map_one _, one_mul]))
    (fun a b x ↦ Subtype.ext (by change (ψ.toAlgebraHom (a * b) : PSAlg k) * x.1 = _; rw [show (ψ.toAlgebraHom (a * b) : PSAlg k) = (ψ.toAlgebraHom a : PSAlg k) * (ψ.toAlgebraHom b : PSAlg k) from map_mul _ a b, mul_assoc]; rfl))
    (fun n a x ha ↦ by
      let := M.decomposition
      induction x using DirectSum.Decomposition.inductionOn M.grading with
      | zero => apply Subtype.ext; change ψ.toAlgebraHom (A.d a) * 0 = C.d (ψ.toAlgebraHom a * 0) - (n.negOnePow : ℤ) • (ψ.toAlgebraHom a * C.d 0); simp
      | add x₁ x₂ h₁ h₂ =>
        apply Subtype.ext
        have h₁' := congrArg (fun t : LinearMap.range (psMaskProj k b1 b2 b12 b21) ↦ t.1) h₁
        have h₂' := congrArg (fun t : LinearMap.range (psMaskProj k b1 b2 b12 b21) ↦ t.1) h₂
        change ψ.toAlgebraHom (A.d a) * (x₁.1 + x₂.1) =
          C.d (ψ.toAlgebraHom a * (x₁.1 + x₂.1)) - (n.negOnePow : ℤ) • (ψ.toAlgebraHom a * C.d (x₁.1 + x₂.1))
        simp only [mul_add, map_add, smul_add,
          show ψ.toAlgebraHom (A.d a) * x₁.1 = C.d (ψ.toAlgebraHom a * x₁.1) - (n.negOnePow : ℤ) • (ψ.toAlgebraHom a * C.d x₁.1) from h₁',
          show ψ.toAlgebraHom (A.d a) * x₂.1 = C.d (ψ.toAlgebraHom a * x₂.1) - (n.negOnePow : ℤ) • (ψ.toAlgebraHom a * C.d x₂.1) from h₂']
        abel
      | @homogeneous m x =>
        apply Subtype.ext
        have h := C.leibniz n m (ψ.toAlgebraHom a) x.1.1 (ψ.map_grading n a ha) x.2
        change ψ.toAlgebraHom (A.d a) * x.1.1 =
          C.d (ψ.toAlgebraHom a * x.1.1) - (n.negOnePow : ℤ) • (ψ.toAlgebraHom a * C.d x.1.1)
        rw [h, ← ψ.map_d a, add_sub_cancel_right])

lemma psMaskBim_leftActionTotal {A : DifferentialGradedAlgebra.{0, 0} k}
    (ψ : A.Hom (PSAlg.toDGA k)) (b1 b2 b12 b21 : Bool) {hd hl}
    (a : A.A) (x : LinearMap.range (psMaskProj k b1 b2 b12 b21)) :
    leftActionTotal A (degreeZero k k)
      (psMaskBim k ψ b1 b2 b12 b21 hd hl).rightModule
      (psMaskBim k ψ b1 b2 b12 b21 hd hl).leftAction.val a x =
      ⟨ψ.toAlgebraHom a * x.1, hl a x⟩ := by
  dsimp only [psMaskBim]
  exact mkLeftBim_leftActionTotal k (psMaskDGMod k b1 b2 b12 b21 hd)
    (psMaskAct k ψ b1 b2 b12 b21 hd hl) _ _ _ _ a x

lemma mem_range_psMaskProj_iff (b1 b2 b12 b21 : Bool) (x : PSAlg k) :
    x ∈ LinearMap.range (psMaskProj k b1 b2 b12 b21) ↔
      (b1 = false → x.j1 = 0) ∧ (b2 = false → x.j2 = 0) ∧
      (b12 = false → x.u12 = 0) ∧ (b21 = false → x.u21 = 0) := by
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨fun h ↦ by simp [psMaskProj, h], fun h ↦ by simp [psMaskProj, h],
      fun h ↦ by simp [psMaskProj, h], fun h ↦ by simp [psMaskProj, h]⟩
  · rintro ⟨h1, h2, h12, h21⟩
    refine ⟨x, PSAlg.ext rfl ?_ ?_ ?_ ?_⟩
    · cases b1 <;> [exact (h1 rfl).symm; rfl]
    · cases b2 <;> [exact (h2 rfl).symm; rfl]
    · cases b12 <;> [exact (h12 rfl).symm; rfl]
    · cases b21 <;> [exact (h21 rfl).symm; rfl]

/-- Helper: `psMaskProj` with all `true` is `LinearMap.id`, giving left K-flatness of `ψ` from `psMaskBim`. -/
lemma isLeftKFlat_of_psMask_all {A : DifferentialGradedAlgebra.{0, 0} k}
    (ψ : A.Hom (PSAlg.toDGA k))
    (hd : ∀ x : LinearMap.range (psMaskProj k true true true true),
      PSAlg.diff k x.1 ∈ LinearMap.range (psMaskProj k true true true true))
    (hl : ∀ (a : A.A) (x : LinearMap.range (psMaskProj k true true true true)),
      ψ.toAlgebraHom a * x.1 ∈ LinearMap.range (psMaskProj k true true true true))
    (hflat : IsLeftKFlat k (psMaskBim k ψ true true true true hd hl)) :
    TensorPreservesQuasiIso (Bimodule.regular ψ) := by
  apply tensorPreservesQuasiIso_regular_of_isLeftKFlat
  let sub : (psMaskBim k ψ true true true true hd hl).rightModule.M →ₗ[k]
      (Bimodule.restrictRight (PSAlg.toDGA k).baseHom (Bimodule.regular ψ)).rightModule.M :=
    (LinearMap.range (psMaskProj k true true true true)).subtype
  exact isLeftKFlat_of_bijective k
    (mkLeftBimHom k sub (fun _ _ hx ↦ hx) (fun _ ↦ rfl) (fun a x ↦
      (congrArg sub (psMaskBim_leftActionTotal k ψ true true true true a x)).trans
        (leftActionTotal_restrictRight_regular k ψ a x.1).symm))
    ⟨Subtype.val_injective, fun y ↦ ⟨⟨y, (mem_range_psMaskProj_iff k true true true true y).mpr (by simp)⟩, rfl⟩⟩
    hflat

lemma dgaHom_ext {A B : DifferentialGradedAlgebra.{0, 0} k} {f g : A.Hom B}
    (h : f.toAlgebraHom = g.toAlgebraHom) : f = g := by
  cases f; cases g; dsimp only at h; subst h; rfl

/-- Generic graded-split filtration step for `psMaskBim`. -/
lemma isLeftKFlat_psMask_step {A : DifferentialGradedAlgebra.{0, 0} k}
    (ψ : A.Hom (PSAlg.toDGA k))
    {b1 b2 b12 b21 b1' b2' b12' b21' : Bool}
    {hd1 hl1 hd2 hl2} {Q : Bimodule A (degreeZero k k)}
    (incl : LinearMap.range (psMaskProj k b1 b2 b12 b21) →ₗ[k]
      LinearMap.range (psMaskProj k b1' b2' b12' b21'))
    (proj : LinearMap.range (psMaskProj k b1' b2' b12' b21') →ₗ[k] Q.rightModule.M)
    (retr : LinearMap.range (psMaskProj k b1' b2' b12' b21') →ₗ[k]
      LinearMap.range (psMaskProj k b1 b2 b12 b21))
    (sect : Q.rightModule.M →ₗ[k]
      LinearMap.range (psMaskProj k b1' b2' b12' b21'))
    (hi : ∀ x, (incl x).1 = x.1)
    (hpg : ∀ (n : ℤ) (x : LinearMap.range (psMaskProj k b1' b2' b12' b21')),
      x.1 ∈ PSAlg.grading k n → proj x ∈ Q.rightModule.grading n)
    (hpd : ∀ x : LinearMap.range (psMaskProj k b1' b2' b12' b21'),
      proj ⟨PSAlg.diff k x.1, hd2 x⟩ = Q.rightModule.d (proj x))
    (hpl : ∀ (a : A.A) (x : LinearMap.range (psMaskProj k b1' b2' b12' b21')),
      proj ⟨ψ.toAlgebraHom a * x.1, hl2 a x⟩ =
      leftActionTotal A (degreeZero k k) Q.rightModule Q.leftAction.val a (proj x))
    (hrg : ∀ (n : ℤ) (x : LinearMap.range (psMaskProj k b1' b2' b12' b21')),
      x.1 ∈ PSAlg.grading k n → (retr x).1 ∈ PSAlg.grading k n)
    (hrl : ∀ (a : A.A) (x : LinearMap.range (psMaskProj k b1' b2' b12' b21')),
      (retr ⟨ψ.toAlgebraHom a * x.1, hl2 a x⟩).1 = ψ.toAlgebraHom a * (retr x).1)
    (hsg : ∀ (n : ℤ) (q : Q.rightModule.M), q ∈ Q.rightModule.grading n →
      (sect q).1 ∈ PSAlg.grading k n)
    (hsl : ∀ (a : A.A) (q : Q.rightModule.M),
      (sect (leftActionTotal A (degreeZero k k) Q.rightModule Q.leftAction.val a q)).1 =
      ψ.toAlgebraHom a * (sect q).1)
    (hri : ∀ x, (retr (incl x)).1 = x.1)
    (hps : ∀ q, proj (sect q) = q)
    (hpi : ∀ x, proj (incl x) = 0)
    (hsum : ∀ z, (incl (retr z)).1 + (sect (proj z)).1 = z.1)
    (hK : IsLeftKFlat k (psMaskBim k ψ b1 b2 b12 b21 hd1 hl1))
    (hQ : IsLeftKFlat k Q) :
    IsLeftKFlat k (psMaskBim k ψ b1' b2' b12' b21' hd2 hl2) :=
  @isLeftKFlat_of_splitSES k _ A
    (psMaskBim k ψ b1 b2 b12 b21 hd1 hl1)
    (psMaskBim k ψ b1' b2' b12' b21' hd2 hl2) Q
    (mkLeftBimHom k incl (fun n (x : LinearMap.range (psMaskProj k b1 b2 b12 b21)) hx ↦ by
        change (incl x).1 ∈ PSAlg.grading k n; exact (hi x).symm ▸ hx)
      (fun (x : LinearMap.range (psMaskProj k b1 b2 b12 b21)) ↦
        Subtype.ext ((hi ⟨PSAlg.diff k x.1, hd1 x⟩).trans (congrArg (PSAlg.diff k) (hi x).symm)))
      (fun a (x : LinearMap.range (psMaskProj k b1 b2 b12 b21)) ↦
        (congrArg incl (psMaskBim_leftActionTotal k ψ b1 b2 b12 b21 a x)).trans
          ((Subtype.ext ((hi ⟨ψ.toAlgebraHom a * x.1, hl1 a x⟩).trans (congrArg (ψ.toAlgebraHom a * ·) (hi x).symm))).trans
            (psMaskBim_leftActionTotal k ψ b1' b2' b12' b21' a (incl x)).symm)))
    (mkLeftBimHom k proj hpg hpd (fun a x ↦
      (congrArg proj (psMaskBim_leftActionTotal k ψ b1' b2' b12' b21' a x)).trans (hpl a x)))
    retr sect hrg
    (fun a x ↦ (congrArg retr (psMaskBim_leftActionTotal k ψ b1' b2' b12' b21' a x)).trans
      ((Subtype.ext (hrl a x)).trans (psMaskBim_leftActionTotal k ψ b1 b2 b12 b21 a (retr x)).symm))
    hsg
    (fun a q ↦ (Subtype.ext (hsl a q)).trans (psMaskBim_leftActionTotal k ψ b1' b2' b12' b21' a (sect q)).symm)
    (fun x ↦ Subtype.ext (hri x)) hps hpi (fun z ↦ Subtype.ext (hsum z)) hK hQ

set_option maxHeartbeats 1200000 in
/-- The inclusion `psInclD k : D = A₀ ⊗ A₀ ⟶ C` is left K-flat. -/
theorem tensorPreservesQuasiIso_psInclD :
    TensorPreservesQuasiIso (Bimodule.regular (psInclD k)) := by
  let D := (p1DiagFD k).toDGA.tensorProduct (p1DiagFD k).toDGA
  let ψ : D.Hom (PSAlg.toDGA k) := psInclDAux k
  have hdl : ∀ b1 b2 b12 b21, (b12 = true → b1 = true ∧ b2 = true) → (b21 = true → b1 = true ∧ b2 = true) →
      (∀ x : LinearMap.range (psMaskProj k b1 b2 b12 b21),
        PSAlg.diff k x.1 ∈ LinearMap.range (psMaskProj k b1 b2 b12 b21)) ∧
      (∀ (a : D.A) (x : LinearMap.range (psMaskProj k b1 b2 b12 b21)),
        ψ.toAlgebraHom a * x.1 ∈ LinearMap.range (psMaskProj k b1 b2 b12 b21)) := by
    intro b1 b2 b12 b21 h12 h21
    constructor
    · intro x
      have hx := (mem_range_psMaskProj_iff k b1 b2 b12 b21 x.1).mp x.2
      rw [mem_range_psMaskProj_iff]
      refine ⟨fun hb1 ↦ Subtype.ext ?_, fun hb2 ↦ Subtype.ext ?_, fun hb12 ↦ Subtype.ext ?_, fun hb21 ↦ Subtype.ext ?_⟩
      · have h12f : b12 = false := by cases hc : b12; rfl; exact absurd (h12 hc).1 (by simp [hb1])
        have h21f : b21 = false := by cases hc : b21; rfl; exact absurd (h21 hc).1 (by simp [hb1])
        change aaProj k true false ((p1AA k).d x.1.j1.1 + (p1AA k).d x.1.u12.1 + (p1AA k).d x.1.u21.1) = 0
        rw [hx.1 hb1, hx.2.2.1 h12f, hx.2.2.2 h21f]; simp
      · have h12f : b12 = false := by cases hc : b12; rfl; exact absurd (h12 hc).2 (by simp [hb2])
        have h21f : b21 = false := by cases hc : b21; rfl; exact absurd (h21 hc).2 (by simp [hb2])
        change aaProj k false true ((p1AA k).d x.1.j2.1 + (p1AA k).d x.1.u12.1 + (p1AA k).d x.1.u21.1) = 0
        rw [hx.2.1 hb2, hx.2.2.1 h12f, hx.2.2.2 h21f]; simp
      · change aaProj k true true ((p1AA k).d x.1.u12.1) = 0; rw [hx.2.2.1 hb12]; simp
      · change aaProj k true true ((p1AA k).d x.1.u21.1) = 0; rw [hx.2.2.2 hb21]; simp
    · intro a x
      have hx := (mem_range_psMaskProj_iff k b1 b2 b12 b21 x.1).mp x.2
      rw [mem_range_psMaskProj_iff]
      refine ⟨fun hb1 ↦ Subtype.ext ?_, fun hb2 ↦ Subtype.ext ?_, fun hb12 ↦ Subtype.ext ?_, fun hb21 ↦ Subtype.ext ?_⟩
      · change _ * x.1.j1.1 + 0 * _ = 0; rw [hx.1 hb1]; simp
      · change _ * x.1.j2.1 + 0 * _ = 0; rw [hx.2.1 hb2]; simp
      · change _ * x.1.u12.1 + 0 * _ + 0 * _ = 0; rw [hx.2.2.1 hb12]; simp
      · change _ * x.1.u21.1 + 0 * _ + 0 * _ = 0; rw [hx.2.2.2 hb21]; simp
  let F0 := psMaskBim k ψ false false false false (hdl _ _ _ _ (by simp) (by simp)).1 (hdl _ _ _ _ (by simp) (by simp)).2
  let F1 := psMaskBim k ψ true false false false (hdl _ _ _ _ (by simp) (by simp)).1 (hdl _ _ _ _ (by simp) (by simp)).2
  let F2 := psMaskBim k ψ true true false false (hdl _ _ _ _ (by simp) (by simp)).1 (hdl _ _ _ _ (by simp) (by simp)).2
  let F3 := psMaskBim k ψ true true true false (hdl _ _ _ _ (by simp) (by simp)).1 (hdl _ _ _ _ (by simp) (by simp)).2
  let F4 := psMaskBim k ψ true true true true (hdl _ _ _ _ (by simp) (by simp)).1 (hdl _ _ _ _ (by simp) (by simp)).2
  have hF0 : IsLeftKFlat k F0 := by
    let f : (regularRight D.baseHom).rightModule.M →ₗ[k] F0.rightModule.M :=
      { toFun := fun z ↦ ⟨ψ.toAlgebraHom z, (mem_range_psMaskProj_iff k false false false false _).mpr ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
        map_add' := fun a b ↦ Subtype.ext (map_add ψ.toAlgebraHom a b)
        map_smul' := fun r a ↦ Subtype.ext (map_smul ψ.toAlgebraHom r a) }
    have hfb : Function.Bijective f := by
      constructor
      · intro a b hab
        have h := congrArg (fun x : F0.rightModule.M ↦ x.1.d0.1) hab
        exact (aaMapDEquivFF k).injective (Subtype.ext (by rw [aaMapDEquivFF_apply, aaMapDEquivFF_apply]; exact h))
      · rintro ⟨x, hx⟩
        have h := (mem_range_psMaskProj_iff k false false false false x).mp hx
        refine ⟨(aaMapDEquivFF k).symm x.d0, Subtype.ext (PSAlg.ext (Subtype.ext ?_) (h.1 rfl).symm (h.2.1 rfl).symm (h.2.2.1 rfl).symm (h.2.2.2 rfl).symm)⟩
        exact (aaMapDEquivFF_apply k _).symm.trans (congrArg Subtype.val ((aaMapDEquivFF k).apply_symm_apply x.d0))
    exact isLeftKFlat_of_bijective k
      (mkLeftBimHom k f (fun n z hz ↦ ψ.map_grading n z hz) (fun z ↦ Subtype.ext (ψ.map_d z))
        (fun a z ↦ (congrArg f (leftActionTotal_restrictRight_regular k D.idHom a z)).trans
          ((Subtype.ext (map_mul ψ.toAlgebraHom a z)).trans (psMaskBim_leftActionTotal k ψ _ _ _ _ a (f z)).symm)))
      hfb (isLeftKFlat_regularRight k D)
  have hQact : ∀ (a b : Bool) (z : D.A) (q : (aaSubLeftBimD k a b).rightModule.M),
      (leftActionTotal D (degreeZero k k) (aaSubLeftBimD k a b).rightModule (aaSubLeftBimD k a b).leftAction.val z q).1 =
        (ψ.toAlgebraHom z : PSAlg k).d0.1 * q.1 := fun a b z q ↦
    congrArg Subtype.val (aaSubLeftBimD_leftActionTotal k a b z q)
  have hF1 : IsLeftKFlat k F1 := isLeftKFlat_psMask_step k ψ (b1 := false) (b2 := false) (b12 := false) (b21 := false) (Q := aaSubLeftBimD k true false)
    { toFun := fun x ↦ ⟨x.1, (mem_range_psMaskProj_iff k true false false false x.1).mpr (by
        have h := (mem_range_psMaskProj_iff k false false false false x.1).mp x.2; exact ⟨by simp, h.2.1, h.2.2.1, h.2.2.2⟩)⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    { toFun := fun x ↦ x.1.j1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    { toFun := fun x ↦ ⟨⟨x.1.d0, 0, 0, 0, 0⟩, ⟨x.1, rfl⟩⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    { toFun := fun q ↦ ⟨⟨0, q, 0, 0, 0⟩, ⟨⟨0, q, 0, 0, 0⟩, rfl⟩⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    (fun _ ↦ rfl) (fun _ _ hx ↦ hx.2.1)
    (fun x ↦ Subtype.ext (by
      have h := (mem_range_psMaskProj_iff k true false false false x.1).mp x.2
      change aaProj k true false ((p1AA k).d x.1.j1.1 + (p1AA k).d x.1.u12.1 + (p1AA k).d x.1.u21.1) = aaProj k true false ((p1AA k).d x.1.j1.1)
      rw [h.2.2.1 rfl, h.2.2.2 rfl]; simp))
    (fun a x ↦ Subtype.ext ((show (ψ.toAlgebraHom a : PSAlg k).d0.1 * x.1.j1.1 + 0 * x.1.d0.1 =
        (ψ.toAlgebraHom a : PSAlg k).d0.1 * x.1.j1.1 by rw [zero_mul, add_zero]).trans (hQact true false a x.1.j1).symm))
    (fun _ _ hx ↦ ⟨hx.1, zero_mem _, zero_mem _, zero_mem _, zero_mem _⟩)
    (fun a x ↦ PSAlg.ext_val rfl
      (show (0 : (p1AA k).A) = (ψ.toAlgebraHom a : PSAlg k).d0.1 * 0 + 0 * x.1.d0.1 by simp)
      (show (0 : (p1AA k).A) = (ψ.toAlgebraHom a : PSAlg k).d0.1 * 0 + 0 * x.1.d0.1 by simp)
      (show (0 : (p1AA k).A) = (ψ.toAlgebraHom a : PSAlg k).d0.1 * 0 + 0 * x.1.d0.1 + 0 * 0 by simp)
      (show (0 : (p1AA k).A) = (ψ.toAlgebraHom a : PSAlg k).d0.1 * 0 + 0 * x.1.d0.1 + 0 * 0 by simp))
    (fun _ _ hq ↦ ⟨zero_mem _, hq, zero_mem _, zero_mem _, zero_mem _⟩)
    (fun a q ↦ PSAlg.ext_val
      (show (0 : (p1AA k).A) = (ψ.toAlgebraHom a : PSAlg k).d0.1 * 0 by simp)
      ((hQact true false a q).trans (show (ψ.toAlgebraHom a : PSAlg k).d0.1 * q.1 = (ψ.toAlgebraHom a : PSAlg k).d0.1 * q.1 + 0 * 0 by simp))
      (show (0 : (p1AA k).A) = (ψ.toAlgebraHom a : PSAlg k).d0.1 * 0 + 0 * 0 by simp)
      (show (0 : (p1AA k).A) = (ψ.toAlgebraHom a : PSAlg k).d0.1 * 0 + 0 * 0 + 0 * 0 by simp)
      (show (0 : (p1AA k).A) = (ψ.toAlgebraHom a : PSAlg k).d0.1 * 0 + 0 * 0 + 0 * q.1 by simp))
    (fun x ↦ by have h := (mem_range_psMaskProj_iff k false false false false x.1).mp x.2; exact PSAlg.ext rfl (h.1 rfl).symm (h.2.1 rfl).symm (h.2.2.1 rfl).symm (h.2.2.2 rfl).symm)
    (fun _ ↦ rfl) (fun x ↦ ((mem_range_psMaskProj_iff k false false false false x.1).mp x.2).1 rfl)
    (fun z ↦ by have h := (mem_range_psMaskProj_iff k true false false false z.1).mp z.2; exact PSAlg.ext (add_zero _) (zero_add _) ((add_zero 0).trans (h.2.1 rfl).symm) ((add_zero 0).trans (h.2.2.1 rfl).symm) ((add_zero 0).trans (h.2.2.2 rfl).symm))
    hF0 (isLeftKFlat_aaSubLeftBimD_tf k)
  have hF2 : IsLeftKFlat k F2 := isLeftKFlat_psMask_step k ψ (b1 := true) (b2 := false) (b12 := false) (b21 := false) (Q := aaSubLeftBimD k false true)
    { toFun := fun x ↦ ⟨x.1, (mem_range_psMaskProj_iff k true true false false x.1).mpr (by
        have h := (mem_range_psMaskProj_iff k true false false false x.1).mp x.2; exact ⟨by simp, by simp, h.2.2.1, h.2.2.2⟩)⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    { toFun := fun x ↦ x.1.j2, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    { toFun := fun x ↦ ⟨⟨x.1.d0, x.1.j1, 0, 0, 0⟩, ⟨x.1, rfl⟩⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    { toFun := fun q ↦ ⟨⟨0, 0, q, 0, 0⟩, ⟨⟨0, 0, q, 0, 0⟩, rfl⟩⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    (fun _ ↦ rfl) (fun _ _ hx ↦ hx.2.2.1)
    (fun x ↦ Subtype.ext (by
      have h := (mem_range_psMaskProj_iff k true true false false x.1).mp x.2
      change aaProj k false true ((p1AA k).d x.1.j2.1 + (p1AA k).d x.1.u12.1 + (p1AA k).d x.1.u21.1) = aaProj k false true ((p1AA k).d x.1.j2.1)
      rw [h.2.2.1 rfl, h.2.2.2 rfl]; simp))
    (fun a x ↦ Subtype.ext ((show (ψ.toAlgebraHom a : PSAlg k).d0.1 * x.1.j2.1 + 0 * x.1.d0.1 =
        (ψ.toAlgebraHom a : PSAlg k).d0.1 * x.1.j2.1 by rw [zero_mul, add_zero]).trans (hQact false true a x.1.j2).symm))
    (fun _ _ hx ↦ ⟨hx.1, hx.2.1, zero_mem _, zero_mem _, zero_mem _⟩)
    (fun a x ↦ PSAlg.ext_val rfl rfl
      (show (0 : (p1AA k).A) = (ψ.toAlgebraHom a : PSAlg k).d0.1 * 0 + 0 * x.1.d0.1 by simp)
      (show (0 : (p1AA k).A) = (ψ.toAlgebraHom a : PSAlg k).d0.1 * 0 + 0 * x.1.d0.1 + 0 * 0 by simp)
      (show (0 : (p1AA k).A) = (ψ.toAlgebraHom a : PSAlg k).d0.1 * 0 + 0 * x.1.d0.1 + 0 * x.1.j1.1 by simp))
    (fun _ _ hq ↦ ⟨zero_mem _, zero_mem _, hq, zero_mem _, zero_mem _⟩)
    (fun a q ↦ PSAlg.ext_val
      (show (0 : (p1AA k).A) = (ψ.toAlgebraHom a : PSAlg k).d0.1 * 0 by simp)
      (show (0 : (p1AA k).A) = (ψ.toAlgebraHom a : PSAlg k).d0.1 * 0 + 0 * 0 by simp)
      ((hQact false true a q).trans (show (ψ.toAlgebraHom a : PSAlg k).d0.1 * q.1 = (ψ.toAlgebraHom a : PSAlg k).d0.1 * q.1 + 0 * 0 by simp))
      (show (0 : (p1AA k).A) = (ψ.toAlgebraHom a : PSAlg k).d0.1 * 0 + 0 * 0 + 0 * q.1 by simp)
      (show (0 : (p1AA k).A) = (ψ.toAlgebraHom a : PSAlg k).d0.1 * 0 + 0 * 0 + 0 * 0 by simp))
    (fun x ↦ by have h := (mem_range_psMaskProj_iff k true false false false x.1).mp x.2; exact PSAlg.ext rfl rfl (h.2.1 rfl).symm (h.2.2.1 rfl).symm (h.2.2.2 rfl).symm)
    (fun _ ↦ rfl) (fun x ↦ ((mem_range_psMaskProj_iff k true false false false x.1).mp x.2).2.1 rfl)
    (fun z ↦ by have h := (mem_range_psMaskProj_iff k true true false false z.1).mp z.2; exact PSAlg.ext (add_zero _) (add_zero _) (zero_add _) ((add_zero 0).trans (h.2.2.1 rfl).symm) ((add_zero 0).trans (h.2.2.2 rfl).symm))
    hF1 (isLeftKFlat_aaSubLeftBimD_ft k)
  have hF3 : IsLeftKFlat k F3 := isLeftKFlat_psMask_step k ψ (b1 := true) (b2 := true) (b12 := false) (b21 := false) (Q := aaSubLeftBimD k true true)
    { toFun := fun x ↦ ⟨x.1, (mem_range_psMaskProj_iff k true true true false x.1).mpr (by
        have h := (mem_range_psMaskProj_iff k true true false false x.1).mp x.2; exact ⟨by simp, by simp, by simp, h.2.2.2⟩)⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    { toFun := fun x ↦ x.1.u12, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    { toFun := fun x ↦ ⟨⟨x.1.d0, x.1.j1, x.1.j2, 0, 0⟩, ⟨x.1, rfl⟩⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    { toFun := fun q ↦ ⟨⟨0, 0, 0, q, 0⟩, ⟨⟨0, 0, 0, q, 0⟩, rfl⟩⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    (fun _ ↦ rfl) (fun _ _ hx ↦ hx.2.2.2.1) (fun _ ↦ rfl)
    (fun a x ↦ Subtype.ext ((show (ψ.toAlgebraHom a : PSAlg k).d0.1 * x.1.u12.1 + 0 * x.1.d0.1 + 0 * x.1.j2.1 =
        (ψ.toAlgebraHom a : PSAlg k).d0.1 * x.1.u12.1 by simp).trans (hQact true true a x.1.u12).symm))
    (fun _ _ hx ↦ ⟨hx.1, hx.2.1, hx.2.2.1, zero_mem _, zero_mem _⟩)
    (fun a x ↦ PSAlg.ext_val rfl rfl rfl
      (show (0 : (p1AA k).A) = (ψ.toAlgebraHom a : PSAlg k).d0.1 * 0 + 0 * x.1.d0.1 + 0 * x.1.j2.1 by simp)
      (show (0 : (p1AA k).A) = (ψ.toAlgebraHom a : PSAlg k).d0.1 * 0 + 0 * x.1.d0.1 + 0 * x.1.j1.1 by simp))
    (fun _ _ hq ↦ ⟨zero_mem _, zero_mem _, zero_mem _, hq, zero_mem _⟩)
    (fun a q ↦ PSAlg.ext_val
      (show (0 : (p1AA k).A) = (ψ.toAlgebraHom a : PSAlg k).d0.1 * 0 by simp)
      (show (0 : (p1AA k).A) = (ψ.toAlgebraHom a : PSAlg k).d0.1 * 0 + 0 * 0 by simp)
      (show (0 : (p1AA k).A) = (ψ.toAlgebraHom a : PSAlg k).d0.1 * 0 + 0 * 0 by simp)
      ((hQact true true a q).trans (show (ψ.toAlgebraHom a : PSAlg k).d0.1 * q.1 = (ψ.toAlgebraHom a : PSAlg k).d0.1 * q.1 + 0 * 0 + 0 * 0 by simp))
      (show (0 : (p1AA k).A) = (ψ.toAlgebraHom a : PSAlg k).d0.1 * 0 + 0 * 0 + 0 * 0 by simp))
    (fun x ↦ by have h := (mem_range_psMaskProj_iff k true true false false x.1).mp x.2; exact PSAlg.ext rfl rfl rfl (h.2.2.1 rfl).symm (h.2.2.2 rfl).symm)
    (fun _ ↦ rfl) (fun x ↦ ((mem_range_psMaskProj_iff k true true false false x.1).mp x.2).2.2.1 rfl)
    (fun z ↦ by have h := (mem_range_psMaskProj_iff k true true true false z.1).mp z.2; exact PSAlg.ext (add_zero _) (add_zero _) (add_zero _) (zero_add _) ((add_zero 0).trans (h.2.2.2 rfl).symm))
    hF2 (isLeftKFlat_aaSubLeftBimD_tt k)
  have hF4 : IsLeftKFlat k F4 := isLeftKFlat_psMask_step k ψ (b1 := true) (b2 := true) (b12 := true) (b21 := false) (Q := aaSubLeftBimD k true true)
    { toFun := fun x ↦ ⟨x.1, (mem_range_psMaskProj_iff k true true true true x.1).mpr (by simp)⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    { toFun := fun x ↦ x.1.u21, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    { toFun := fun x ↦ ⟨⟨x.1.d0, x.1.j1, x.1.j2, x.1.u12, 0⟩, ⟨x.1, rfl⟩⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    { toFun := fun q ↦ ⟨⟨0, 0, 0, 0, q⟩, ⟨⟨0, 0, 0, 0, q⟩, rfl⟩⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    (fun _ ↦ rfl) (fun _ _ hx ↦ hx.2.2.2.2) (fun _ ↦ rfl)
    (fun a x ↦ Subtype.ext ((show (ψ.toAlgebraHom a : PSAlg k).d0.1 * x.1.u21.1 + 0 * x.1.d0.1 + 0 * x.1.j1.1 =
        (ψ.toAlgebraHom a : PSAlg k).d0.1 * x.1.u21.1 by simp).trans (hQact true true a x.1.u21).symm))
    (fun _ _ hx ↦ ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, zero_mem _⟩)
    (fun a x ↦ PSAlg.ext_val rfl rfl rfl rfl
      (show (0 : (p1AA k).A) = (ψ.toAlgebraHom a : PSAlg k).d0.1 * 0 + 0 * x.1.d0.1 + 0 * x.1.j1.1 by simp))
    (fun _ _ hq ↦ ⟨zero_mem _, zero_mem _, zero_mem _, zero_mem _, hq⟩)
    (fun a q ↦ PSAlg.ext_val
      (show (0 : (p1AA k).A) = (ψ.toAlgebraHom a : PSAlg k).d0.1 * 0 by simp)
      (show (0 : (p1AA k).A) = (ψ.toAlgebraHom a : PSAlg k).d0.1 * 0 + 0 * 0 by simp)
      (show (0 : (p1AA k).A) = (ψ.toAlgebraHom a : PSAlg k).d0.1 * 0 + 0 * 0 by simp)
      (show (0 : (p1AA k).A) = (ψ.toAlgebraHom a : PSAlg k).d0.1 * 0 + 0 * 0 + 0 * 0 by simp)
      ((hQact true true a q).trans (show (ψ.toAlgebraHom a : PSAlg k).d0.1 * q.1 = (ψ.toAlgebraHom a : PSAlg k).d0.1 * q.1 + 0 * 0 + 0 * 0 by simp)))
    (fun x ↦ by have h := (mem_range_psMaskProj_iff k true true true false x.1).mp x.2; exact PSAlg.ext rfl rfl rfl rfl (h.2.2.2 rfl).symm)
    (fun _ ↦ rfl) (fun x ↦ ((mem_range_psMaskProj_iff k true true true false x.1).mp x.2).2.2.2 rfl)
    (fun z ↦ PSAlg.ext (add_zero _) (add_zero _) (add_zero _) (add_zero _) (zero_add _))
    hF3 (isLeftKFlat_aaSubLeftBimD_tt k)
  change TensorPreservesQuasiIso (Bimodule.regular ψ)
  exact isLeftKFlat_of_psMask_all k ψ _ _ hF4

/-- Helper: `aaSub k true true` as a left `(B₁ ⊗ B₂)`-bimodule via `aaProj ff ∘ map` is left K-flat
whenever `(B₁ ⊗ B₂) e₄₄ ≃ D e₄₄` via `mapD`. -/
lemma isLeftKFlat_aaSubTT_of_idem44 (B₁ B₂ : FiniteDirectedDGA k)
    (φ₁ : B₁.toDGA.Hom (p1PinFD k).toDGA) (φ₂ : B₂.toDGA.Hom (p1PinFD k).toDGA)
    (inclD : ((p1DiagFD k).toDGA.tensorProduct (p1DiagFD k).toDGA).Hom (B₁.toDGA.tensorProduct B₂.toDGA))
    (e44 : (B₁.toDGA.tensorProduct B₂.toDGA).A)
    (he44_idem : e44 * e44 = e44) (he44_0 : e44 ∈ (B₁.toDGA.tensorProduct B₂.toDGA).grading 0)
    (he44_d : (B₁.toDGA.tensorProduct B₂.toDGA).d e44 = 0)
    (hcomp : (DifferentialGradedAlgebra.tensorHomPair φ₁ φ₂).comp inclD =
      DifferentialGradedAlgebra.tensorHomPair (p1ForgetHom k) (p1ForgetHom k))
    (he44_eq : inclD.toAlgebraHom
      (GradedTensorProduct.of k (p1DiagFD k).toDGA.grading (p1DiagFD k).toDGA.grading
        ((p1DiagFD k).idem (4 : Fin 8) ⊗ₜ[k] (p1DiagFD k).idem (4 : Fin 8))) = e44)
    (hff : ∀ u : (B₁.toDGA.tensorProduct B₂.toDGA).A, u * e44 = u →
      (DifferentialGradedAlgebra.tensorHomPair φ₁ φ₂).toAlgebraHom u ∈ aaSub k false false)
    (hinj_map : Function.Injective (DifferentialGradedAlgebra.tensorHomPair φ₁ φ₂).toAlgebraHom) :
    let A := B₁.toDGA.tensorProduct B₂.toDGA
    let map := DifferentialGradedAlgebra.tensorHomPair φ₁ φ₂
    let Q := aaSubDGMod k true true
    let act : A.A →ₗ[k] Module.End k Q.M :=
      { toFun := fun a ↦
          { toFun := fun t ↦ ⟨aaProj k false false (map.toAlgebraHom a) * t.1, aaSub_mul_ff_tt k ⟨_, rfl⟩ t.2⟩
            map_add' := fun t₁ t₂ ↦ Subtype.ext (by change _ * (t₁.1 + t₂.1) = _; exact mul_add _ _ _)
            map_smul' := fun r t ↦ Subtype.ext (by change _ * (r • t.1) = _; exact mul_smul_comm _ _ _) }
        map_add' := fun a₁ a₂ ↦ LinearMap.ext fun t ↦ Subtype.ext (by
          change aaProj k false false (map.toAlgebraHom (a₁ + a₂)) * t.1 = _
          rw [map_add, map_add, add_mul]; rfl)
        map_smul' := fun r a ↦ LinearMap.ext fun t ↦ Subtype.ext (by
          change aaProj k false false (map.toAlgebraHom (r • a)) * t.1 = _
          rw [map_smul, map_smul, smul_mul_assoc]; rfl) }
    ∀ (hgr hone hmul hd), IsLeftKFlat k (mkLeftBim k Q act hgr hone hmul hd) := by
  intro A map Q act hgr hone hmul hd
  let D := (p1DiagFD k).toDGA.tensorProduct (p1DiagFD k).toDGA
  let e44D : D.A := GradedTensorProduct.of k (p1DiagFD k).toDGA.grading (p1DiagFD k).toDGA.grading
    ((p1DiagFD k).idem (4 : Fin 8) ⊗ₜ[k] (p1DiagFD k).idem (4 : Fin 8))
  let e55D_raw : D.A := GradedTensorProduct.of k (p1DiagFD k).toDGA.grading (p1DiagFD k).toDGA.grading
    ((p1DiagFD k).idem (5 : Fin 8) ⊗ₜ[k] (p1DiagFD k).idem (5 : Fin 8))
  let e55D : D.A := ((p1DiagFD k).tensorFD (p1DiagFD k)).idem (finProdFinEquiv ((5 : Fin 8), (5 : Fin 8)) : Fin 64)
  have he55 : e55D = e55D_raw := by
    have h := finProdFinEquiv.symm_apply_apply ((5 : Fin 8), (5 : Fin 8))
    change GradedTensorProduct.of k (p1DiagFD k).toDGA.grading (p1DiagFD k).toDGA.grading
      ((p1DiagFD k).idem (finProdFinEquiv.symm (finProdFinEquiv ((5 : Fin 8), (5 : Fin 8)))).1 ⊗ₜ[k]
        (p1DiagFD k).idem (finProdFinEquiv.symm (finProdFinEquiv ((5 : Fin 8), (5 : Fin 8)))).2) = _
    rw [h]
  let L := leftIdemDGMod k e44 he44_idem he44_0 he44_d
  let R55 := rightIdemDGMod k e55D (((p1DiagFD k).tensorFD (p1DiagFD k)).idem_self _)
    (((p1DiagFD k).tensorFD (p1DiagFD k)).idem_deg0 _) (((p1DiagFD k).tensorFD (p1DiagFD k)).idem_d _)
  let V := DifferentialGradedModule.shift R55 2
  let M := leftIdemTensorBim k e44 he44_idem he44_0 he44_d V
  let mapD := (DifferentialGradedAlgebra.tensorHomPair (p1ForgetHom k) (p1ForgetHom k)).toAlgebraHom
  have hcomp_val : ∀ z : D.A, map.toAlgebraHom (inclD.toAlgebraHom z) = mapD z := fun z ↦
    congrArg (fun h : D.Hom (p1AA k) ↦ h.toAlgebraHom z) hcomp
  let fL : leftIdemSub k e44D →ₗ[k] L.M :=
    { toFun := fun u ↦ ⟨inclD.toAlgebraHom u.1, by
        change inclD.toAlgebraHom u.1 * e44 = inclD.toAlgebraHom u.1
        rw [← he44_eq, ← map_mul, (mem_leftIdemSub k).mp u.2]⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add inclD.toAlgebraHom _ _)
      map_smul' := fun r _ ↦ Subtype.ext (map_smul inclD.toAlgebraHom r _) }
  have hfL_bij : Function.Bijective fL := by
    constructor
    · intro x y hxy
      apply Subtype.ext
      exact (aaMapDEquivFF k).injective (Subtype.ext (by
        rw [aaMapDEquivFF_apply k x.1, aaMapDEquivFF_apply k y.1]
        change mapD x.1 = mapD y.1
        rw [← hcomp_val, ← hcomp_val, show inclD.toAlgebraHom x.1 = inclD.toAlgebraHom y.1 from congrArg (fun t : L.M ↦ t.1) hxy]))
    · intro u
      let z : D.A := (aaMapDEquivFF k).symm ⟨map.toAlgebraHom u.1, hff u.1 u.2⟩
      have hz : mapD z = map.toAlgebraHom u.1 :=
        (aaMapDEquivFF_apply k z).symm.trans (congrArg Subtype.val ((aaMapDEquivFF k).apply_symm_apply _))
      have hiz : inclD.toAlgebraHom z = u.1 := hinj_map (by rw [hcomp_val, hz])
      refine ⟨⟨z, (mem_leftIdemSub k).mpr ((aaMapDEquivFF k).injective (Subtype.ext (by
        rw [aaMapDEquivFF_apply, aaMapDEquivFF_apply]
        change mapD (z * e44D) = mapD z
        rw [← hcomp_val, map_mul, hiz, he44_eq, show u.1 * e44 = u.1 from u.2, ← hz, ← hcomp_val])))⟩, Subtype.ext hiz⟩
  let eL := LinearEquiv.ofBijective fL hfL_bij
  let eR : rightIdemSub k e55D_raw ≃ₗ[k] V.M := LinearEquiv.ofEq _ _ (congrArg (rightIdemSub k) he55.symm)
  let eDom := TensorProduct.congr eL eR
  let φ : L.M ⊗[k] V.M →ₗ[k] Q.M := (aaSubTTMul k).comp eDom.symm.toLinearMap
  have hφ_tmul : ∀ (u : L.M) (v : V.M),
      (φ (u ⊗ₜ[k] v)).1 = map.toAlgebraHom u.1 * p1EtaEta k * mapD v.1 := by
    intro u v
    obtain ⟨u0, rfl⟩ := eL.surjective u
    change (aaSubTTMul k ((eL.symm (eL u0)) ⊗ₜ[k] (eR.symm v))).1 = _
    rw [eL.symm_apply_apply]
    change mapD u0.1 * p1EtaEta k * mapD v.1 = map.toAlgebraHom (inclD.toAlgebraHom u0.1) * p1EtaEta k * mapD v.1
    rw [hcomp_val]
  let fBim : M ⟶ mkLeftBim k Q act hgr hone hmul hd := mkLeftBimHom k φ
    (fun n w hw ↦ by
      change w ∈ dgExtGrading L V n at hw
      refine Submodule.span_induction (p := fun t _ ↦ φ t ∈ Q.grading n) ?_
        (by rw [map_zero φ]; exact zero_mem _)
        (fun a b _ _ ha hb ↦ by rw [map_add φ]; exact add_mem ha hb)
        (fun r a _ ha ↦ by rw [map_smul φ]; exact Submodule.smul_mem _ r ha) hw
      rintro _ ⟨i, j, u, v, hu, hv, rfl, rfl⟩
      change (φ (u ⊗ₜ[k] v)).1 ∈ (p1AA k).grading (i + j)
      rw [hφ_tmul]
      have h := SetLike.GradedMul.mul_mem
        (SetLike.GradedMul.mul_mem (map.map_grading i u.1 hu) (p1EtaEta_mem_grading k))
        ((DifferentialGradedAlgebra.tensorHomPair (p1ForgetHom k) (p1ForgetHom k)).map_grading (j + 2) v.1 hv)
      rwa [show i + -2 + (j + 2) = i + j by omega] at h)
    (fun w ↦ by
      change φ (dgExtDifferential L V (w : L.M ⊗[k] V.M)) = Q.d (φ w)
      induction (w : L.M ⊗[k] V.M) using TensorProduct.inductionOn with
      | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
      | tmul u v =>
        induction u using DirectSum.Decomposition.inductionOn L.grading with
        | zero => rw [TensorProduct.zero_tmul, map_zero, map_zero, map_zero]
        | add a b ha hb => rw [TensorProduct.add_tmul, map_add, map_add, map_add, map_add, ha, hb]
        | @homogeneous i u =>
          induction v using DirectSum.Decomposition.inductionOn V.grading with
          | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero, map_zero]
          | add a b ha hb => rw [TensorProduct.tmul_add, map_add, map_add, map_add, map_add, ha, hb]
          | @homogeneous j v =>
            apply Subtype.ext
            rw [dgExtDifferential_tmul L V i u v.1, map_add φ, map_zsmul φ]
            have h1 := (p1AA k).leibniz i (-2 + (j + 2)) (map.toAlgebraHom u.1.1)
              (p1EtaEta k * mapD v.1.1) (map.map_grading i u.1.1 u.2)
              (SetLike.GradedMul.mul_mem (p1EtaEta_mem_grading k)
                ((DifferentialGradedAlgebra.tensorHomPair (p1ForgetHom k) (p1ForgetHom k)).map_grading (j + 2) v.1.1 v.2))
            have h2 := (p1AA k).leibniz (-2) (j + 2) (p1EtaEta k) (mapD v.1.1)
              (p1EtaEta_mem_grading k)
              ((DifferentialGradedAlgebra.tensorHomPair (p1ForgetHom k) (p1ForgetHom k)).map_grading (j + 2) v.1.1 v.2)
            have hu_ff := hff u.1.1 u.1.2
            have hdu_ff := hff (A.d u.1.1) (L.d u.1).2
            have hv_ff : mapD v.1.1 ∈ aaSub k false false := mapD_mem_aaSubFF k _
            have hdv_ff : mapD (D.d v.1.1) ∈ aaSub k false false := mapD_mem_aaSubFF k _
            have hkill : aaProj k true true (map.toAlgebraHom u.1.1 * ((p1AA k).d (p1EtaEta k) * mapD v.1.1)) = 0 := by
              rw [aaProj_mul_ff_left k true true hu_ff]
              have hs := aaProj_sum k ((p1AA k).d (p1EtaEta k))
              rw [show aaProj k true true ((p1AA k).d (p1EtaEta k)) = 0 from aaProj_tt_d_etaEta k, add_zero] at hs
              rw [← hs, add_mul, add_mul, map_add, map_add,
                @aaProj_eq_zero_of_ne k _ true true false false (by decide) _ (aaSub_mul_ff_ff k ⟨_, rfl⟩ hv_ff),
                @aaProj_eq_zero_of_ne k _ true true true false (by decide) _ (aaSub_mul_tf_ff k ⟨_, rfl⟩ hv_ff),
                @aaProj_eq_zero_of_ne k _ true true false true (by decide) _ (aaSub_mul_ft_ff k ⟨_, rfl⟩ hv_ff),
                add_zero, add_zero, mul_zero]
            change (φ (L.d u.1 ⊗ₜ[k] v.1)).1 + (i.negOnePow : ℤ) • (φ (u.1 ⊗ₜ[k] V.d v.1)).1 =
              aaProj k true true ((p1AA k).d (φ (u.1 ⊗ₜ[k] v.1)).1)
            rw [hφ_tmul, hφ_tmul, hφ_tmul,
              mul_assoc (map.toAlgebraHom u.1.1) (p1EtaEta k) (mapD v.1.1),
              h1, h2, show ((-2 : ℤ).negOnePow : ℤ) = 1 from by decide, one_zsmul,
              ← map.map_d u.1.1,
              ← (DifferentialGradedAlgebra.tensorHomPair (p1ForgetHom k) (p1ForgetHom k)).map_d v.1.1, mul_add]
            simp only [map_add, map_zsmul, hkill, zero_add]
            rw [← mul_assoc (map.toAlgebraHom (A.d u.1.1)), ← mul_assoc (map.toAlgebraHom u.1.1),
              @aaProj_eq_self_of_mem k _ true true _ (aaSub_mul_tt_ff k (aaSub_mul_ff_tt k hdu_ff (p1EtaEta_mem k)) hv_ff),
              @aaProj_eq_self_of_mem k _ true true _ (aaSub_mul_tt_ff k (aaSub_mul_ff_tt k hu_ff (p1EtaEta_mem k)) hdv_ff)]
            have hneg2 : (2 : ℤ).negOnePow = 1 := by decide
            change map.toAlgebraHom (A.d u.1.1) * p1EtaEta k * mapD v.1.1 +
              (i.negOnePow : ℤ) • (map.toAlgebraHom u.1.1 * p1EtaEta k * mapD ((2 : ℤ).negOnePow • D.d v.1.1)) = _
            rw [hneg2, one_smul])
    (fun z w ↦ by
      induction (w : L.M ⊗[k] V.M) using TensorProduct.inductionOn with
      | add a b ha hb =>
        exact (congrArg φ (map_add _ a b)).trans ((map_add φ _ _).trans
          ((congrArg₂ (· + ·) ha hb).trans ((map_add _ _ _).symm.trans (congrArg _ (map_add φ a b).symm))))
      | tmul u v =>
        refine (congrArg φ (leftIdemTensorBim_leftActionTotal k e44 _ _ _ V z u v)).trans ?_
        refine Eq.trans ?_ (mkLeftBim_leftActionTotal k Q act hgr hone hmul hd z (φ (u ⊗ₜ[k] v))).symm
        apply Subtype.ext
        have hzu_ff : map.toAlgebraHom (z * u.1) ∈ aaSub k false false := hff (z * u.1) (by rw [mul_assoc, show u.1 * e44 = u.1 from u.2])
        have hzu_eq : map.toAlgebraHom (z * u.1) = aaProj k false false (map.toAlgebraHom z) * map.toAlgebraHom u.1 := by
          rw [← aaProj_eq_self_of_mem k hzu_ff, map_mul]
          conv_lhs => rw [← aaProj_sum k (map.toAlgebraHom z)]
          have hu_ff : map.toAlgebraHom u.1 ∈ aaSub k false false := hff u.1 u.2
          simp only [add_mul, map_add,
            @aaProj_eq_self_of_mem k _ false false _ (aaSub_mul_ff_ff k ⟨_, rfl⟩ hu_ff),
            @aaProj_eq_zero_of_ne k _ false false true false (by decide) _ (aaSub_mul_tf_ff k ⟨_, rfl⟩ hu_ff),
            @aaProj_eq_zero_of_ne k _ false false false true (by decide) _ (aaSub_mul_ft_ff k ⟨_, rfl⟩ hu_ff),
            @aaProj_eq_zero_of_ne k _ false false true true (by decide) _ (aaSub_mul_tt_ff k ⟨_, rfl⟩ hu_ff),
            add_zero]
        have hlhs : (φ (⟨z * u.1, show z * u.1 * e44 = z * u.1 by rw [mul_assoc, show u.1 * e44 = u.1 from u.2]⟩ ⊗ₜ[k] v)).1 =
            map.toAlgebraHom (z * u.1) * p1EtaEta k * mapD v.1 := hφ_tmul _ _
        have hrhs : (φ (u ⊗ₜ[k] v)).1 = map.toAlgebraHom u.1 * p1EtaEta k * mapD v.1 := hφ_tmul u v
        change (φ (⟨z * u.1, _⟩ ⊗ₜ[k] v)).1 = aaProj k false false (map.toAlgebraHom z) * (φ (u ⊗ₜ[k] v)).1
        rw [hlhs, hrhs, hzu_eq]; simp only [mul_assoc])
  exact isLeftKFlat_of_bijective k fBim ((aaSubTT_mul_bijective k).comp eDom.symm.bijective)
    (isLeftKFlat_leftIdemTensorBim k e44 he44_idem he44_0 he44_d V
      (isBoundedDG_shift k (rightIdemDGMod_bounded k ((p1DiagFD k).tensorFD (p1DiagFD k))
        (finProdFinEquiv ((5 : Fin 8), (5 : Fin 8)) : Fin 64)) 2))

set_option maxHeartbeats 800000 in
/-- The inclusion `psIncl1 k : C₁ = A ⊗ A₀ ⟶ C` is left K-flat. -/
theorem tensorPreservesQuasiIso_psIncl1 :
    TensorPreservesQuasiIso (Bimodule.regular (psIncl1 k)) := by
  let C1 := (p1PinFD k).toDGA.tensorProduct (p1DiagFD k).toDGA
  let ψ : C1.Hom (PSAlg.toDGA k) := psIncl1Aux k
  let m1 := DifferentialGradedAlgebra.tensorHomPair (p1PinFD k).toDGA.idHom (p1ForgetHom k)
  have hm1_inj : Function.Injective m1.toAlgebraHom := by
    let e := (GradedTensorProduct.of k (p1PinFD k).toDGA.grading (p1DiagFD k).toDGA.grading).symm.trans
      (TensorProduct.congr (LinearEquiv.refl k _) (p1ForgetEquiv k))
    have he : ∀ z, m1.toAlgebraHom z = aaOf k (TensorProduct.map LinearMap.id (LinearMap.range (pinProj k false)).subtype (e z)) := by
      intro z
      obtain ⟨t, rfl⟩ := (GradedTensorProduct.of k (p1PinFD k).toDGA.grading (p1DiagFD k).toDGA.grading).surjective z
      induction t using TensorProduct.inductionOn with
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul x y =>
        change m1.toAlgebraHom (x ᵍ⊗ₜ[k] y : (p1PinFD k).toDGA.grading ᵍ⊗[k] (p1DiagFD k).toDGA.grading) = _
        rw [DifferentialGradedAlgebra.tensorHomPair_tmul]
        simp [e, aaOf, GradedTensorProduct.tmul]; rfl
    intro x y hxy
    have h1 : TensorProduct.map LinearMap.id (LinearMap.range (pinProj k false)).subtype (e x) =
        TensorProduct.map LinearMap.id (LinearMap.range (pinProj k false)).subtype (e y) :=
      (aaOf k).injective (by rw [← he x, ← he y, hxy])
    let eSub : (p1PinFD k).toDGA.A ⊗[k] LinearMap.range (pinProj k false) →ₗ[k]
        (p1PinFD k).toDGA.A ⊗[k] (p1PinFD k).toDGA.A :=
      TensorProduct.map LinearMap.id (LinearMap.range (pinProj k false)).subtype
    let eRet : (p1PinFD k).toDGA.A ⊗[k] (p1PinFD k).toDGA.A →ₗ[k]
        (p1PinFD k).toDGA.A ⊗[k] LinearMap.range (pinProj k false) :=
      TensorProduct.map LinearMap.id ((pinProj k false).codRestrict _ fun w ↦ ⟨w, rfl⟩)
    have hret : ∀ w, eRet (eSub w) = w := by
      intro w; induction w using TensorProduct.inductionOn with
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul a b =>
        simp only [eSub, eRet, TensorProduct.map_tmul, LinearMap.id_apply, Submodule.coe_subtype,
          LinearMap.codRestrict_apply]
        congr 1; apply Subtype.ext; obtain ⟨u, hu⟩ := b.2; rw [← hu]
        change pinProj k false (pinProj k false u) = pinProj k false u
        rw [show pinProj k false (pinProj k false u) = (pinProj k false).comp (pinProj k false) u from rfl]
        simp [pinProj_comp]
    exact e.injective (by rw [← hret (e x), ← hret (e y), congrArg eRet h1])
  have hdl : ∀ (b2 b12 b21 : Bool), (b12 = true → b2 = true) → (b21 = true → b2 = true) → (b2 = true → b12 = true) →
      (∀ x : LinearMap.range (psMaskProj k true b2 b12 b21),
        PSAlg.diff k x.1 ∈ LinearMap.range (psMaskProj k true b2 b12 b21)) ∧
      (∀ (a : C1.A) (x : LinearMap.range (psMaskProj k true b2 b12 b21)),
        ψ.toAlgebraHom a * x.1 ∈ LinearMap.range (psMaskProj k true b2 b12 b21)) := by
    intro b2 b12 b21 h12 h21 h2_12
    constructor
    · intro x
      have hx := (mem_range_psMaskProj_iff k true b2 b12 b21 x.1).mp x.2
      rw [mem_range_psMaskProj_iff]
      refine ⟨by simp, fun hb2 ↦ Subtype.ext ?_, fun hb12 ↦ Subtype.ext ?_, fun hb21 ↦ Subtype.ext ?_⟩
      · have h12f : b12 = false := by cases hc : b12; rfl; exact absurd (h12 hc) (by simp [hb2])
        have h21f : b21 = false := by cases hc : b21; rfl; exact absurd (h21 hc) (by simp [hb2])
        change aaProj k false true ((p1AA k).d x.1.j2.1 + (p1AA k).d x.1.u12.1 + (p1AA k).d x.1.u21.1) = 0
        rw [hx.2.1 hb2, hx.2.2.1 h12f, hx.2.2.2 h21f]; simp
      · change aaProj k true true ((p1AA k).d x.1.u12.1) = 0; rw [hx.2.2.1 hb12]; simp
      · change aaProj k true true ((p1AA k).d x.1.u21.1) = 0; rw [hx.2.2.2 hb21]; simp
    · intro a x
      have hx := (mem_range_psMaskProj_iff k true b2 b12 b21 x.1).mp x.2
      rw [mem_range_psMaskProj_iff]
      refine ⟨by simp, fun hb2 ↦ Subtype.ext ?_, fun hb12 ↦ Subtype.ext ?_, fun hb21 ↦ Subtype.ext ?_⟩
      · change _ * x.1.j2.1 + 0 * _ = 0; rw [hx.2.1 hb2]; simp
      · have h2f : b2 = false := by cases hc : b2; rfl; exact absurd (h2_12 hc) (by simp [hb12])
        change _ * x.1.u12.1 + 0 * _ + _ * x.1.j2.1 = 0; rw [hx.2.2.1 hb12, hx.2.1 h2f]; simp
      · change _ * x.1.u21.1 + 0 * _ + 0 * _ = 0; rw [hx.2.2.2 hb21]; simp
  have hsum1 : ∀ z : C1.A, aaProj k false false (m1.toAlgebraHom z) + aaProj k true false (m1.toAlgebraHom z) = m1.toAlgebraHom z := by
    intro z; have h := aaProj_sum k (m1.toAlgebraHom z); rw [map1_zero_right k z false, map1_zero_right k z true] at h; simpa using h
  let F1 := psMaskBim k ψ true false false false (hdl _ _ _ (by simp) (by simp) (by simp)).1 (hdl _ _ _ (by simp) (by simp) (by simp)).2
  let F3 := psMaskBim k ψ true true true false (hdl _ _ _ (by simp) (by simp) (by simp)).1 (hdl _ _ _ (by simp) (by simp) (by simp)).2
  let F4 := psMaskBim k ψ true true true true (hdl _ _ _ (by simp) (by simp) (by simp)).1 (hdl _ _ _ (by simp) (by simp) (by simp)).2
  have hF1 : IsLeftKFlat k F1 := by
    let f : (regularRight C1.baseHom).rightModule.M →ₗ[k] F1.rightModule.M :=
      { toFun := fun z ↦ ⟨ψ.toAlgebraHom z, (mem_range_psMaskProj_iff k true false false false _).mpr ⟨by simp, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
        map_add' := fun a b ↦ Subtype.ext (map_add ψ.toAlgebraHom a b)
        map_smul' := fun r a ↦ Subtype.ext (map_smul ψ.toAlgebraHom r a) }
    let eC1 : (p1PinFD k).toDGA.A ⊗[k] (p1DiagFD k).toDGA.A ≃ₗ[k] C1.A :=
      GradedTensorProduct.of k (p1PinFD k).toDGA.grading (p1DiagFD k).toDGA.grading
    let gAA : (p1AA k).A →ₗ[k] C1.A :=
      (eC1.toLinearMap.comp (TensorProduct.map LinearMap.id
        ((p1ForgetEquiv k).symm.toLinearMap.comp ((pinProj k false).codRestrict _ fun w ↦ ⟨w, rfl⟩)))).comp (aaOf k).symm.toLinearMap
    have hgm : ∀ w : (p1AA k).A, w ∈ aaSub k false false ∨ w ∈ aaSub k true false → m1.toAlgebraHom (gAA w) = w := by
      intro w hw
      have h0 : aaProj k false true w = 0 ∧ aaProj k true true w = 0 := by
        rcases hw with hw | hw
        · exact ⟨@aaProj_eq_zero_of_ne k _ false true false false (by decide) _ hw,
            @aaProj_eq_zero_of_ne k _ true true false false (by decide) _ hw⟩
        · exact ⟨@aaProj_eq_zero_of_ne k _ false true true false (by decide) _ hw,
            @aaProj_eq_zero_of_ne k _ true true true false (by decide) _ hw⟩
      have hstep : ∀ z : (p1AA k).A, m1.toAlgebraHom (gAA z) = aaProj k false false z + aaProj k true false z :=
        aa_induction' k (P := fun z ↦ m1.toAlgebraHom (gAA z) = aaProj k false false z + aaProj k true false z)
          (fun u v hu hv ↦ by simp only [map_add, hu, hv]; abel)
          (fun x y ↦ by
            have hinv : (p1ForgetHom k).toAlgebraHom ((p1ForgetEquiv k).symm ⟨pinProj k false y, ⟨y, rfl⟩⟩) = pinProj k false y :=
              congrArg Subtype.val ((p1ForgetEquiv k).apply_symm_apply _)
            change m1.toAlgebraHom (x ᵍ⊗ₜ[k] _ : (p1PinFD k).toDGA.grading ᵍ⊗[k] (p1DiagFD k).toDGA.grading) = _
            rw [DifferentialGradedAlgebra.tensorHomPair_tmul]
            change aaOf k (x ⊗ₜ[k] (p1ForgetHom k).toAlgebraHom ((p1ForgetEquiv k).symm ⟨pinProj k false y, ⟨y, rfl⟩⟩)) = _
            rw [hinv, ← aaTensorProj_eq_aaProj, ← aaTensorProj_eq_aaProj, aaTensorProj_tmul, aaTensorProj_tmul,
              ← map_add, ← TensorProduct.add_tmul, pinProj_add])
      rw [hstep w]
      have hs := aaProj_sum k w; rw [h0.1, h0.2, add_zero, add_zero] at hs; exact hs
    have hfb : Function.Bijective f := by
      constructor
      · intro a b hab
        apply hm1_inj; rw [← hsum1 a, ← hsum1 b]
        exact congrArg₂ (· + ·) (congrArg (fun x : F1.rightModule.M ↦ x.1.d0.1) hab)
          (congrArg (fun x : F1.rightModule.M ↦ x.1.j1.1) hab)
      · rintro ⟨x, hx⟩
        have h := (mem_range_psMaskProj_iff k true false false false x).mp hx
        refine ⟨gAA (x.d0.1 + x.j1.1), Subtype.ext ?_⟩
        have hm : m1.toAlgebraHom (gAA (x.d0.1 + x.j1.1)) = x.d0.1 + x.j1.1 := by
          rw [map_add, map_add, hgm _ (Or.inl x.d0.2), hgm _ (Or.inr x.j1.2)]
        apply PSAlg.ext_val _ _ (by change 0 = x.j2.1; rw [h.2.1 rfl]; rfl)
          (by change 0 = x.u12.1; rw [h.2.2.1 rfl]; rfl) (by change 0 = x.u21.1; rw [h.2.2.2 rfl]; rfl)
        · change aaProj k false false (m1.toAlgebraHom (gAA (x.d0.1 + x.j1.1))) = x.d0.1
          rw [hm, map_add, aaProj_eq_self_of_mem k x.d0.2, @aaProj_eq_zero_of_ne k _ false false true false (by decide) _ x.j1.2, add_zero]
        · change aaProj k true false (m1.toAlgebraHom (gAA (x.d0.1 + x.j1.1))) = x.j1.1
          rw [hm, map_add, @aaProj_eq_zero_of_ne k _ true false false false (by decide) _ x.d0.2, aaProj_eq_self_of_mem k x.j1.2, zero_add]
    exact isLeftKFlat_of_bijective k
      (mkLeftBimHom k f (fun n z hz ↦ ψ.map_grading n z hz) (fun z ↦ Subtype.ext (ψ.map_d z))
        (fun a z ↦ (congrArg f (leftActionTotal_restrictRight_regular k C1.idHom a z)).trans
          ((Subtype.ext (map_mul ψ.toAlgebraHom a z)).trans (psMaskBim_leftActionTotal k ψ _ _ _ _ a (f z)).symm)))
      hfb (isLeftKFlat_regularRight k C1)
  have hpin_idem : ∀ x : (p1PinFD k).toDGA.A, pinProj k true (pinProj k true x) = pinProj k true x :=
    fun x ↦ by rw [show pinProj k true (pinProj k true x) = (pinProj k true).comp (pinProj k true) x from rfl]; simp [pinProj_comp]
  let Qrp := aaTensorProjLeftBim k m1 LinearMap.id (pinProj k true) (fun _ ↦ rfl) hpin_idem
    (aaTensorProj_mem_grading_rightPin k) (aaTensorProj_dsq_rightPin k) (map1_mul_comm_rightPin k)
  have hQrp : IsLeftKFlat k Qrp :=
    isLeftKFlat_aaTensorProj_ft k (p1PinFD k) (p1PinFD k).toDGA.idHom LinearMap.id (fun _ ↦ rfl) rfl
      (LinearEquiv.ofTop _ LinearMap.range_id).symm (fun _ ↦ rfl)
      (map1_mul_comm_rightPin k) (aaTensorProj_mem_grading_rightPin k) (aaTensorProj_dsq_rightPin k)
      (fun n p z t hz ht ↦ by have h := SetLike.GradedMul.mul_mem (m1.map_grading n z hz) ht; rwa [show n + p = p + n by omega] at h)
      (fun t ↦ Subtype.ext (by change m1.toAlgebraHom 1 * t.1 = t.1; rw [map_one, one_mul]))
      (fun z₁ z₂ t ↦ Subtype.ext (by change m1.toAlgebraHom (z₁ * z₂) * t.1 = _; rw [map_mul, mul_assoc]; rfl))
      (fun n z t hz ↦ Subtype.ext (aaTensorProj_leftBim_leibniz k m1 _ _ _ _ _ _ (map1_mul_comm_rightPin k) n z t hz))
  have hQrp_mem : ∀ (j2 : aaSub k false true) (u12 : aaSub k true true),
      j2.1 + u12.1 ∈ LinearMap.range (aaTensorProj k LinearMap.id (pinProj k true)) := by
    intro j2 u12; refine ⟨j2.1 + u12.1, ?_⟩
    rw [aaTensorProj_id_true, map_add, map_add, aaProj_eq_self_of_mem k j2.2, aaProj_eq_self_of_mem k u12.2,
      @aaProj_eq_zero_of_ne k _ false true true true (by decide) _ u12.2,
      @aaProj_eq_zero_of_ne k _ true true false true (by decide) _ j2.2, add_zero, zero_add]
  have hQrp_act : ∀ (a : C1.A) (q : Qrp.rightModule.M),
      (leftActionTotal C1 (degreeZero k k) Qrp.rightModule Qrp.leftAction.val a q).1 =
        m1.toAlgebraHom a * q.1 :=
    aaTensorProjLeftBim_leftActionTotal k m1 LinearMap.id (pinProj k true) (fun _ ↦ rfl) hpin_idem
      (aaTensorProj_mem_grading_rightPin k) (aaTensorProj_dsq_rightPin k) (map1_mul_comm_rightPin k)
  have hF3 : IsLeftKFlat k F3 := isLeftKFlat_psMask_step k ψ (b1 := true) (b2 := false) (b12 := false) (b21 := false) (Q := Qrp)
    { toFun := fun x ↦ ⟨x.1, (mem_range_psMaskProj_iff k true true true false x.1).mpr (by
        have h := (mem_range_psMaskProj_iff k true false false false x.1).mp x.2; exact ⟨by simp, by simp, by simp, h.2.2.2⟩)⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    { toFun := fun x ↦ ⟨x.1.j2.1 + x.1.u12.1, hQrp_mem x.1.j2 x.1.u12⟩
      map_add' := fun x₁ x₂ ↦ Subtype.ext (by
        change (x₁.1.j2.1 + x₂.1.j2.1) + (x₁.1.u12.1 + x₂.1.u12.1) = (x₁.1.j2.1 + x₁.1.u12.1) + (x₂.1.j2.1 + x₂.1.u12.1)
        abel)
      map_smul' := fun r x ↦ Subtype.ext (by change r • x.1.j2.1 + r • x.1.u12.1 = r • (x.1.j2.1 + x.1.u12.1); rw [smul_add]) }
    { toFun := fun x ↦ ⟨⟨x.1.d0, x.1.j1, 0, 0, 0⟩, ⟨x.1, rfl⟩⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    { toFun := fun q ↦ ⟨⟨0, 0, PSAlg.aaSubMk k false true q.1, PSAlg.aaSubMk k true true q.1, 0⟩,
        ⟨⟨0, 0, PSAlg.aaSubMk k false true q.1, PSAlg.aaSubMk k true true q.1, 0⟩, rfl⟩⟩
      map_add' := fun q₁ q₂ ↦ Subtype.ext (PSAlg.ext_val (add_zero _).symm (add_zero _).symm (map_add _ q₁.1 q₂.1) (map_add _ q₁.1 q₂.1) (add_zero _).symm)
      map_smul' := fun r q ↦ Subtype.ext (PSAlg.ext_val (smul_zero _).symm (smul_zero _).symm (map_smul _ r q.1) (map_smul _ r q.1) (smul_zero _).symm) }
    (fun _ ↦ rfl) (fun _ _ hx ↦ add_mem hx.2.2.1 hx.2.2.2.1)
    (fun x ↦ Subtype.ext (by
      have h := (mem_range_psMaskProj_iff k true true true false x.1).mp x.2
      change aaProj k false true ((p1AA k).d x.1.j2.1 + (p1AA k).d x.1.u12.1 + (p1AA k).d x.1.u21.1) +
        aaProj k true true ((p1AA k).d x.1.u12.1) = aaTensorProj k LinearMap.id (pinProj k true) ((p1AA k).d (x.1.j2.1 + x.1.u12.1))
      rw [h.2.2.2 rfl, Submodule.coe_zero, map_zero, add_zero, aaTensorProj_id_true,
        map_add (p1AA k).d, map_add (aaProj k true true),
        aaProj_d_eq_zero k (Or.inl ⟨rfl, rfl⟩) x.1.j2.2, zero_add]))
    (fun a x ↦ Subtype.ext (by
      refine Eq.trans ?_ (hQrp_act a ⟨x.1.j2.1 + x.1.u12.1, hQrp_mem x.1.j2 x.1.u12⟩).symm
      change aaProj k false false (m1.toAlgebraHom a) * x.1.j2.1 + 0 * x.1.d0.1 +
        (aaProj k false false (m1.toAlgebraHom a) * x.1.u12.1 + 0 * x.1.d0.1 + aaProj k true false (m1.toAlgebraHom a) * x.1.j2.1) =
        m1.toAlgebraHom a * (x.1.j2.1 + x.1.u12.1)
      conv_rhs => rw [← hsum1 a]
      rw [add_mul, mul_add, mul_add, aaSub_mul_eq_zero k (Or.inl ⟨rfl, rfl⟩) ⟨_, rfl⟩ x.1.u12.2]; simp; abel))
    (fun _ _ hx ↦ ⟨hx.1, hx.2.1, zero_mem _, zero_mem _, zero_mem _⟩)
    (fun a x ↦ PSAlg.ext_val rfl rfl
      (show (0 : (p1AA k).A) = (ψ.toAlgebraHom a : PSAlg k).d0.1 * 0 + 0 * x.1.d0.1 by simp)
      (show (0 : (p1AA k).A) = (ψ.toAlgebraHom a : PSAlg k).d0.1 * 0 + 0 * x.1.d0.1 + (ψ.toAlgebraHom a : PSAlg k).j1.1 * 0 by simp)
      (show (0 : (p1AA k).A) = (ψ.toAlgebraHom a : PSAlg k).d0.1 * 0 + 0 * x.1.d0.1 + 0 * x.1.j1.1 by simp))
    (fun n q hq ↦ ⟨zero_mem _, zero_mem _, aaProj_mem_grading k false true n q.1 hq, aaProj_mem_grading k true true n q.1 hq, zero_mem _⟩)
    (fun a q ↦ by
      have hqfix : aaProj k false true q.1 + aaProj k true true q.1 = q.1 := by
        obtain ⟨w, hw⟩ := q.2; rw [← aaTensorProj_id_true, ← hw, aaTensorProj_idem k (fun _ ↦ rfl) hpin_idem w]
      have hmul : m1.toAlgebraHom a * q.1 =
          aaProj k false false (m1.toAlgebraHom a) * aaProj k false true q.1 +
          (aaProj k false false (m1.toAlgebraHom a) * aaProj k true true q.1 +
           aaProj k true false (m1.toAlgebraHom a) * aaProj k false true q.1) := by
        conv_lhs => rw [← hsum1 a, ← hqfix]
        rw [add_mul, mul_add, mul_add, aaSub_mul_eq_zero k (Or.inl ⟨rfl, rfl⟩) ⟨_, rfl⟩ ⟨_, rfl⟩, add_zero]; abel
      have h1 := aaSub_mul_ff_ft k ⟨m1.toAlgebraHom a, rfl⟩ ⟨q.1, rfl⟩
      have h2 := aaSub_mul_ff_tt k ⟨m1.toAlgebraHom a, rfl⟩ ⟨q.1, rfl⟩
      have h3 : aaProj k true false (m1.toAlgebraHom a) * aaProj k false true q.1 ∈ aaSub k true true :=
        @aaSub_mul_mem k _ true false false true _ _ ⟨_, rfl⟩ ⟨_, rfl⟩ (fun h ↦ Bool.false_ne_true h.2) (fun h ↦ Bool.false_ne_true h.1)
      apply PSAlg.ext_val (by simp) (by simp) _ _ (by simp)
      · change aaProj k false true (leftActionTotal C1 (degreeZero k k) Qrp.rightModule Qrp.leftAction.val a q).1 =
          aaProj k false false (m1.toAlgebraHom a) * aaProj k false true q.1 + 0 * _
        rw [hQrp_act, hmul, map_add, map_add, aaProj_eq_self_of_mem k h1,
          @aaProj_eq_zero_of_ne k _ false true true true (by decide) _ h2,
          @aaProj_eq_zero_of_ne k _ false true true true (by decide) _ h3]; simp
      · change aaProj k true true (leftActionTotal C1 (degreeZero k k) Qrp.rightModule Qrp.leftAction.val a q).1 =
          aaProj k false false (m1.toAlgebraHom a) * aaProj k true true q.1 + 0 * _ + aaProj k true false (m1.toAlgebraHom a) * aaProj k false true q.1
        rw [hQrp_act, hmul, map_add, map_add, @aaProj_eq_zero_of_ne k _ true true false true (by decide) _ h1,
          aaProj_eq_self_of_mem k h2, aaProj_eq_self_of_mem k h3]; simp)
    (fun x ↦ by have h := (mem_range_psMaskProj_iff k true false false false x.1).mp x.2; exact PSAlg.ext rfl rfl (h.2.1 rfl).symm (h.2.2.1 rfl).symm (h.2.2.2 rfl).symm)
    (fun q ↦ Subtype.ext (by
      obtain ⟨w, hw⟩ := q.2; change aaProj k false true q.1 + aaProj k true true q.1 = q.1
      rw [← aaTensorProj_id_true, ← hw, aaTensorProj_idem k (fun _ ↦ rfl) hpin_idem w]))
    (fun x ↦ Subtype.ext (by have h := (mem_range_psMaskProj_iff k true false false false x.1).mp x.2; change x.1.j2.1 + x.1.u12.1 = 0; rw [h.2.1 rfl, h.2.2.1 rfl]; simp))
    (fun z ↦ by
      have h := (mem_range_psMaskProj_iff k true true true false z.1).mp z.2
      apply PSAlg.ext_val (add_zero _) (add_zero _) _ _ (by dsimp; rw [add_zero]; exact (congrArg Subtype.val (h.2.2.2 rfl)).symm)
      · change 0 + aaProj k false true (z.1.j2.1 + z.1.u12.1) = z.1.j2.1
        rw [zero_add, map_add, aaProj_eq_self_of_mem k z.1.j2.2, @aaProj_eq_zero_of_ne k _ false true true true (by decide) _ z.1.u12.2, add_zero]
      · change 0 + aaProj k true true (z.1.j2.1 + z.1.u12.1) = z.1.u12.1
        rw [zero_add, map_add, @aaProj_eq_zero_of_ne k _ true true false true (by decide) _ z.1.j2.2, aaProj_eq_self_of_mem k z.1.u12.2, zero_add])
    hF1 hQrp
  -- Now `F4 / F3 ≅ aaSub true true` over `C₁`
  let inclD : ((p1DiagFD k).toDGA.tensorProduct (p1DiagFD k).toDGA).Hom C1 :=
    DifferentialGradedAlgebra.tensorHomPair (p1ForgetHom k) (p1DiagFD k).toDGA.idHom
  let e44 : C1.A := ((p1PinFD k).tensorFD (p1DiagFD k)).idem (finProdFinEquiv ((4 : Fin 8), (4 : Fin 8)) : Fin 64)
  have he44_eq_raw : e44 = GradedTensorProduct.of k (p1PinFD k).toDGA.grading (p1DiagFD k).toDGA.grading
      ((p1PinFD k).idem (4 : Fin 8) ⊗ₜ[k] (p1DiagFD k).idem (4 : Fin 8)) := by
    have h := finProdFinEquiv.symm_apply_apply ((4 : Fin 8), (4 : Fin 8))
    change GradedTensorProduct.of k (p1PinFD k).toDGA.grading (p1DiagFD k).toDGA.grading
      ((p1PinFD k).idem (finProdFinEquiv.symm (finProdFinEquiv ((4 : Fin 8), (4 : Fin 8)))).1 ⊗ₜ[k]
        (p1DiagFD k).idem (finProdFinEquiv.symm (finProdFinEquiv ((4 : Fin 8), (4 : Fin 8)))).2) = _
    rw [h]
  have hQtt_c1_gr : ∀ (n p : ℤ) (a : C1.A) (t : (aaSubDGMod k true true).M), a ∈ C1.grading n → t ∈ (aaSubDGMod k true true).grading p →
      aaProj k false false (m1.toAlgebraHom a) * t.1 ∈ (p1AA k).grading (p + n) := by
    intro n p a t ha ht
    have h := SetLike.GradedMul.mul_mem (aaProj_mem_grading k false false n _ (m1.map_grading n a ha)) ht
    rwa [show n + p = p + n by omega] at h
  let hQtt_c1_act : C1.A →ₗ[k] Module.End k (aaSubDGMod k true true).M :=
    { toFun := fun a ↦
        { toFun := fun t ↦ ⟨aaProj k false false (m1.toAlgebraHom a) * t.1, aaSub_mul_ff_tt k ⟨_, rfl⟩ t.2⟩
          map_add' := fun t₁ t₂ ↦ Subtype.ext (by change _ * (t₁.1 + t₂.1) = _; exact mul_add _ _ _)
          map_smul' := fun r t ↦ Subtype.ext (by change _ * (r • t.1) = _; exact mul_smul_comm _ _ _) }
      map_add' := fun a₁ a₂ ↦ LinearMap.ext fun t ↦ Subtype.ext (by
        change aaProj k false false (m1.toAlgebraHom (a₁ + a₂)) * t.1 = _; rw [map_add, map_add, add_mul]; rfl)
      map_smul' := fun r a ↦ LinearMap.ext fun t ↦ Subtype.ext (by
        change aaProj k false false (m1.toAlgebraHom (r • a)) * t.1 = _; rw [map_smul, map_smul, smul_mul_assoc]; rfl) }
  have hQtt_c1_one : ∀ t : (aaSubDGMod k true true).M, hQtt_c1_act 1 t = t := fun t ↦ Subtype.ext (by
    change aaProj k false false (m1.toAlgebraHom 1) * t.1 = t.1
    rw [map_one, aaProj_eq_self_of_mem k (aaProj_one_mem k), one_mul])
  have hQtt_c1_mul : ∀ (a b : C1.A) (t : (aaSubDGMod k true true).M), hQtt_c1_act (a * b) t = hQtt_c1_act a (hQtt_c1_act b t) := fun a b t ↦ Subtype.ext (by
    change aaProj k false false (m1.toAlgebraHom (a * b)) * t.1 =
      aaProj k false false (m1.toAlgebraHom a) * (aaProj k false false (m1.toAlgebraHom b) * t.1)
    rw [show aaProj k false false (m1.toAlgebraHom (a * b)) =
        (ψ.toAlgebraHom (a * b) : PSAlg k).d0.1 from rfl,
      map_mul ψ.toAlgebraHom a b, ← mul_assoc]; rfl)
  have hQtt_c1_leib : ∀ (n : ℤ) (a : C1.A) (t : (aaSubDGMod k true true).M), a ∈ C1.grading n →
      hQtt_c1_act (C1.d a) t = (aaSubDGMod k true true).d (hQtt_c1_act a t) -
        (n.negOnePow : ℤ) • hQtt_c1_act a ((aaSubDGMod k true true).d t) := by
    intro n a t ha
    let := (aaSubDGMod k true true).decomposition
    induction t using DirectSum.Decomposition.inductionOn (aaSubDGMod k true true).grading with
    | zero => apply Subtype.ext; change _ * 0 = _ - _; simp [map_zero]
    | add t₁ t₂ h₁ h₂ => simp only [map_add, smul_add, h₁, h₂]; abel
    | @homogeneous m t =>
      apply Subtype.ext
      have hl := (p1AA k).leibniz n m (aaProj k false false (m1.toAlgebraHom a)) t.1.1
        (aaProj_mem_grading k false false n _ (m1.map_grading n a ha)) t.2
      have hda_mul : aaProj k false false (m1.toAlgebraHom (C1.d a)) * t.1.1 =
          aaProj k false false ((p1AA k).d (aaProj k false false (m1.toAlgebraHom a))) * t.1.1 := by
        rw [m1.map_d]; conv_lhs => rw [← hsum1 a]
        rw [map_add, map_add, add_mul, aaProj_d_mul_eq_zero_left k (b₁ := false) (b₂ := false) (b₃ := true) ⟨_, rfl⟩ t.1.2, add_zero]
      have hd_ff : aaProj k false false ((p1AA k).d (aaProj k false false (m1.toAlgebraHom a))) =
          (p1AA k).d (aaProj k false false (m1.toAlgebraHom a)) := by
        have hs := aaProj_sum k ((p1AA k).d (aaProj k false false (m1.toAlgebraHom a)))
        rw [aaProj_d_eq_zero k (Or.inl ⟨rfl, rfl⟩) ⟨_, rfl⟩,
          aaProj_d_eq_zero k (Or.inr (Or.inl ⟨rfl, rfl⟩)) ⟨_, rfl⟩,
          aaProj_d_eq_zero k (Or.inl ⟨rfl, rfl⟩) ⟨_, rfl⟩] at hs; simpa using hs
      change aaProj k false false (m1.toAlgebraHom (C1.d a)) * t.1.1 =
        aaProj k true true ((p1AA k).d (aaProj k false false (m1.toAlgebraHom a) * t.1.1)) -
          (n.negOnePow : ℤ) • (aaProj k false false (m1.toAlgebraHom a) * aaProj k true true ((p1AA k).d t.1.1))
      rw [hda_mul, hl, map_add, map_zsmul, ← hd_ff,
        @aaProj_eq_self_of_mem k _ false false _ ⟨_, rfl⟩,
        @aaProj_eq_self_of_mem k _ true true _ (aaSub_mul_ff_tt k ⟨_, rfl⟩ t.1.2),
        aaProj_mul_ff_left k true true ⟨_, rfl⟩, add_sub_cancel_right]
  let Qtt : Bimodule C1 (degreeZero k k) := mkLeftBim k (aaSubDGMod k true true) hQtt_c1_act
    hQtt_c1_gr hQtt_c1_one hQtt_c1_mul hQtt_c1_leib
  have hQtt_flat : IsLeftKFlat k Qtt :=
    isLeftKFlat_aaSubTT_of_idem44 k (p1PinFD k) (p1DiagFD k) (p1PinFD k).toDGA.idHom (p1ForgetHom k)
      inclD e44 (((p1PinFD k).tensorFD (p1DiagFD k)).idem_self _)
      (((p1PinFD k).tensorFD (p1DiagFD k)).idem_deg0 _)
      (((p1PinFD k).tensorFD (p1DiagFD k)).idem_d _)
      (by
        apply dgaHom_ext
        let ofD := GradedTensorProduct.of k (p1DiagFD k).toDGA.grading (p1DiagFD k).toDGA.grading
        apply AlgHom.toLinearMap_injective
        have h : ((m1.comp inclD).toAlgebraHom.toLinearMap).comp ofD.toLinearMap =
            ((DifferentialGradedAlgebra.tensorHomPair (p1ForgetHom k) (p1ForgetHom k)).toAlgebraHom.toLinearMap).comp ofD.toLinearMap :=
          TensorProduct.ext' fun x y ↦ by
            change m1.toAlgebraHom (inclD.toAlgebraHom (x ᵍ⊗ₜ[k] y : (p1DiagFD k).toDGA.grading ᵍ⊗[k] (p1DiagFD k).toDGA.grading)) =
              (DifferentialGradedAlgebra.tensorHomPair (p1ForgetHom k) (p1ForgetHom k)).toAlgebraHom (x ᵍ⊗ₜ[k] y)
            rw [DifferentialGradedAlgebra.tensorHomPair_tmul, DifferentialGradedAlgebra.tensorHomPair_tmul,
              DifferentialGradedAlgebra.tensorHomPair_tmul]; rfl
        exact LinearMap.ext fun z ↦ by rw [← ofD.apply_symm_apply z]; exact LinearMap.congr_fun h (ofD.symm z))
      (by
        rw [he44_eq_raw]; change inclD.toAlgebraHom ((p1DiagFD k).idem (4 : Fin 8) ᵍ⊗ₜ[k] (p1DiagFD k).idem (4 : Fin 8)) = _
        rw [DifferentialGradedAlgebra.tensorHomPair_tmul]
        change GradedTensorProduct.of _ _ _ ((p1ForgetHom k).toAlgebraHom ((p1DiagFD k).idem (4 : Fin 8)) ⊗ₜ[k] _) = _
        rw [show (p1ForgetHom k).toAlgebraHom ((p1DiagFD k).idem (4 : Fin 8)) = (p1PinFD k).idem (4 : Fin 8) from p1ForgetAlgHom_idem k 4]; rfl)
      (fun u hu ↦ by
        have hm : m1.toAlgebraHom u * aaOf k ((p1PinFD k).idem (4 : Fin 8) ⊗ₜ[k] (p1PinFD k).idem (4 : Fin 8)) = m1.toAlgebraHom u := by
          conv_rhs => rw [← hu]
          rw [map_mul, he44_eq_raw]
          congr 1; change _ = m1.toAlgebraHom ((p1PinFD k).idem (4 : Fin 8) ᵍ⊗ₜ[k] (p1DiagFD k).idem (4 : Fin 8))
          rw [DifferentialGradedAlgebra.tensorHomPair_tmul]
          change aaOf k _ = aaOf k ((p1PinFD k).idem (4 : Fin 8) ⊗ₜ[k] (p1ForgetHom k).toAlgebraHom ((p1DiagFD k).idem (4 : Fin 8)))
          rw [show (p1ForgetHom k).toAlgebraHom ((p1DiagFD k).idem (4 : Fin 8)) = (p1PinFD k).idem (4 : Fin 8) from p1ForgetAlgHom_idem k 4]
        have hs := hsum1 u
        have h0 := congrArg (· * aaOf k ((p1PinFD k).idem (4 : Fin 8) ⊗ₜ[k] (p1PinFD k).idem (4 : Fin 8))) hs
        rw [add_mul, hm, aaProj_mul_e44_zero_of_pin k (Or.inl rfl) _ ⟨_, rfl⟩, add_zero] at h0
        rw [← h0]; exact aaSub_mul_ff_ff k ⟨_, rfl⟩ (by
          rw [mem_aaSub_iff]; change aaProj k false false ((p1PinFD k).idem (4 : Fin 8) ᵍ⊗ₜ[k] (p1PinFD k).idem (4 : Fin 8)) = _
          have h4 : (p1PinFD k).idem (4 : Fin 8) = (p1ForgetHom k).toAlgebraHom ((p1DiagFD k).idem (4 : Fin 8)) :=
            (p1ForgetAlgHom_idem k 4).symm
          rw [aaProj_tmul, h4, pinProj_false_p1ForgetHom]))
      hm1_inj hQtt_c1_gr hQtt_c1_one hQtt_c1_mul hQtt_c1_leib
  have hQtt_act : ∀ (a : C1.A) (q : Qtt.rightModule.M),
      (leftActionTotal C1 (degreeZero k k) Qtt.rightModule Qtt.leftAction.val a q).1 =
        aaProj k false false (m1.toAlgebraHom a) * q.1 := fun a q ↦
    congrArg Subtype.val (mkLeftBim_leftActionTotal k (aaSubDGMod k true true) hQtt_c1_act
      hQtt_c1_gr hQtt_c1_one hQtt_c1_mul hQtt_c1_leib a q)
  have hF4 : IsLeftKFlat k F4 := isLeftKFlat_psMask_step k ψ (b1 := true) (b2 := true) (b12 := true) (b21 := false) (Q := Qtt)
    { toFun := fun x ↦ ⟨x.1, (mem_range_psMaskProj_iff k true true true true x.1).mpr (by simp)⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    { toFun := fun x ↦ x.1.u21, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    { toFun := fun x ↦ ⟨⟨x.1.d0, x.1.j1, x.1.j2, x.1.u12, 0⟩, ⟨x.1, rfl⟩⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    { toFun := fun q ↦ ⟨⟨0, 0, 0, 0, q⟩, ⟨⟨0, 0, 0, 0, q⟩, rfl⟩⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    (fun _ ↦ rfl) (fun _ _ hx ↦ hx.2.2.2.2) (fun _ ↦ rfl)
    (fun a x ↦ Subtype.ext ((show aaProj k false false (m1.toAlgebraHom a) * x.1.u21.1 + 0 * x.1.d0.1 + 0 * x.1.j1.1 =
        aaProj k false false (m1.toAlgebraHom a) * x.1.u21.1 by simp).trans (hQtt_act a x.1.u21).symm))
    (fun _ _ hx ↦ ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, zero_mem _⟩)
    (fun a x ↦ PSAlg.ext_val rfl rfl rfl rfl
      (show (0 : (p1AA k).A) = (ψ.toAlgebraHom a : PSAlg k).d0.1 * 0 + 0 * x.1.d0.1 + 0 * x.1.j1.1 by simp))
    (fun _ _ hq ↦ ⟨zero_mem _, zero_mem _, zero_mem _, zero_mem _, hq⟩)
    (fun a q ↦ PSAlg.ext_val
      (show (0 : (p1AA k).A) = (ψ.toAlgebraHom a : PSAlg k).d0.1 * 0 by simp)
      (show (0 : (p1AA k).A) = (ψ.toAlgebraHom a : PSAlg k).d0.1 * 0 + (ψ.toAlgebraHom a : PSAlg k).j1.1 * 0 by simp)
      (show (0 : (p1AA k).A) = (ψ.toAlgebraHom a : PSAlg k).d0.1 * 0 + 0 * 0 by simp)
      (show (0 : (p1AA k).A) = (ψ.toAlgebraHom a : PSAlg k).d0.1 * 0 + 0 * 0 + (ψ.toAlgebraHom a : PSAlg k).j1.1 * 0 by simp)
      ((hQtt_act a q).trans (show aaProj k false false (m1.toAlgebraHom a) * q.1 = aaProj k false false (m1.toAlgebraHom a) * q.1 + 0 * 0 + 0 * 0 by simp)))
    (fun x ↦ by have h := (mem_range_psMaskProj_iff k true true true false x.1).mp x.2; exact PSAlg.ext rfl rfl rfl rfl (h.2.2.2 rfl).symm)
    (fun _ ↦ rfl) (fun x ↦ ((mem_range_psMaskProj_iff k true true true false x.1).mp x.2).2.2.2 rfl)
    (fun z ↦ PSAlg.ext (add_zero _) (add_zero _) (add_zero _) (add_zero _) (zero_add _))
    hF3 hQtt_flat
  change TensorPreservesQuasiIso (Bimodule.regular ψ)
  exact isLeftKFlat_of_psMask_all k ψ _ _ hF4

set_option maxHeartbeats 800000 in
/-- The inclusion `psIncl2 k : C₂ = A₀ ⊗ A ⟶ C` is left K-flat. -/
theorem tensorPreservesQuasiIso_psIncl2 :
    TensorPreservesQuasiIso (Bimodule.regular (psIncl2 k)) := by
  let C2 := (p1DiagFD k).toDGA.tensorProduct (p1PinFD k).toDGA
  let ψ : C2.Hom (PSAlg.toDGA k) := psIncl2Aux k
  let m2 := DifferentialGradedAlgebra.tensorHomPair (p1ForgetHom k) (p1PinFD k).toDGA.idHom
  have hm2_inj : Function.Injective m2.toAlgebraHom := by
    let e := (GradedTensorProduct.of k (p1DiagFD k).toDGA.grading (p1PinFD k).toDGA.grading).symm.trans
      (TensorProduct.congr (p1ForgetEquiv k) (LinearEquiv.refl k _))
    have he : ∀ z, m2.toAlgebraHom z = aaOf k (TensorProduct.map (LinearMap.range (pinProj k false)).subtype LinearMap.id (e z)) := by
      intro z
      obtain ⟨t, rfl⟩ := (GradedTensorProduct.of k (p1DiagFD k).toDGA.grading (p1PinFD k).toDGA.grading).surjective z
      induction t using TensorProduct.inductionOn with
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul x y =>
        change m2.toAlgebraHom (x ᵍ⊗ₜ[k] y : (p1DiagFD k).toDGA.grading ᵍ⊗[k] (p1PinFD k).toDGA.grading) = _
        rw [DifferentialGradedAlgebra.tensorHomPair_tmul]
        simp [e, aaOf, GradedTensorProduct.tmul]; rfl
    intro x y hxy
    have h1 : TensorProduct.map (LinearMap.range (pinProj k false)).subtype LinearMap.id (e x) =
        TensorProduct.map (LinearMap.range (pinProj k false)).subtype LinearMap.id (e y) :=
      (aaOf k).injective (by rw [← he x, ← he y, hxy])
    let eSub : LinearMap.range (pinProj k false) ⊗[k] (p1PinFD k).toDGA.A →ₗ[k]
        (p1PinFD k).toDGA.A ⊗[k] (p1PinFD k).toDGA.A :=
      TensorProduct.map (LinearMap.range (pinProj k false)).subtype LinearMap.id
    let eRet : (p1PinFD k).toDGA.A ⊗[k] (p1PinFD k).toDGA.A →ₗ[k]
        LinearMap.range (pinProj k false) ⊗[k] (p1PinFD k).toDGA.A :=
      TensorProduct.map ((pinProj k false).codRestrict _ fun w ↦ ⟨w, rfl⟩) LinearMap.id
    have hret : ∀ w, eRet (eSub w) = w := by
      intro w; induction w using TensorProduct.inductionOn with
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul a b =>
        simp only [eSub, eRet, TensorProduct.map_tmul, LinearMap.id_apply, Submodule.coe_subtype,
          LinearMap.codRestrict_apply]
        congr 1; apply Subtype.ext; obtain ⟨u, hu⟩ := a.2; rw [← hu]
        change pinProj k false (pinProj k false u) = pinProj k false u
        rw [show pinProj k false (pinProj k false u) = (pinProj k false).comp (pinProj k false) u from rfl]
        simp [pinProj_comp]
    exact e.injective (by rw [← hret (e x), ← hret (e y), congrArg eRet h1])
  have hdl : ∀ (b1 b12 b21 : Bool), (b12 = true → b1 = true) → (b21 = true → b1 = true) → (b1 = true → b21 = true) →
      (∀ x : LinearMap.range (psMaskProj k b1 true b12 b21),
        PSAlg.diff k x.1 ∈ LinearMap.range (psMaskProj k b1 true b12 b21)) ∧
      (∀ (a : C2.A) (x : LinearMap.range (psMaskProj k b1 true b12 b21)),
        ψ.toAlgebraHom a * x.1 ∈ LinearMap.range (psMaskProj k b1 true b12 b21)) := by
    intro b1 b12 b21 h12 h21 h1_21
    constructor
    · intro x
      have hx := (mem_range_psMaskProj_iff k b1 true b12 b21 x.1).mp x.2
      rw [mem_range_psMaskProj_iff]
      refine ⟨fun hb1 ↦ Subtype.ext ?_, by simp, fun hb12 ↦ Subtype.ext ?_, fun hb21 ↦ Subtype.ext ?_⟩
      · have h12f : b12 = false := by cases hc : b12; rfl; exact absurd (h12 hc) (by simp [hb1])
        have h21f : b21 = false := by cases hc : b21; rfl; exact absurd (h21 hc) (by simp [hb1])
        change aaProj k true false ((p1AA k).d x.1.j1.1 + (p1AA k).d x.1.u12.1 + (p1AA k).d x.1.u21.1) = 0
        rw [hx.1 hb1, hx.2.2.1 h12f, hx.2.2.2 h21f]; simp
      · change aaProj k true true ((p1AA k).d x.1.u12.1) = 0; rw [hx.2.2.1 hb12]; simp
      · change aaProj k true true ((p1AA k).d x.1.u21.1) = 0; rw [hx.2.2.2 hb21]; simp
    · intro a x
      have hx := (mem_range_psMaskProj_iff k b1 true b12 b21 x.1).mp x.2
      rw [mem_range_psMaskProj_iff]
      refine ⟨fun hb1 ↦ Subtype.ext ?_, by simp, fun hb12 ↦ Subtype.ext ?_, fun hb21 ↦ Subtype.ext ?_⟩
      · change _ * x.1.j1.1 + 0 * _ = 0; rw [hx.1 hb1]; simp
      · change _ * x.1.u12.1 + 0 * _ + 0 * _ = 0; rw [hx.2.2.1 hb12]; simp
      · have h1f : b1 = false := by cases hc : b1; rfl; exact absurd (h1_21 hc) (by simp [hb21])
        change _ * x.1.u21.1 + 0 * _ + _ * x.1.j1.1 = 0; rw [hx.2.2.2 hb21, hx.1 h1f]; simp
  have hsum2 : ∀ z : C2.A, aaProj k false false (m2.toAlgebraHom z) + aaProj k false true (m2.toAlgebraHom z) = m2.toAlgebraHom z := by
    intro z; have h := aaProj_sum k (m2.toAlgebraHom z); rw [map2_zero_left k z false, map2_zero_left k z true] at h; simpa using h
  let F2 := psMaskBim k ψ false true false false (hdl _ _ _ (by simp) (by simp) (by simp)).1 (hdl _ _ _ (by simp) (by simp) (by simp)).2
  let F3 := psMaskBim k ψ true true false true (hdl _ _ _ (by simp) (by simp) (by simp)).1 (hdl _ _ _ (by simp) (by simp) (by simp)).2
  let F4 := psMaskBim k ψ true true true true (hdl _ _ _ (by simp) (by simp) (by simp)).1 (hdl _ _ _ (by simp) (by simp) (by simp)).2
  have hF2 : IsLeftKFlat k F2 := by
    let f : (regularRight C2.baseHom).rightModule.M →ₗ[k] F2.rightModule.M :=
      { toFun := fun z ↦ ⟨ψ.toAlgebraHom z, (mem_range_psMaskProj_iff k false true false false _).mpr ⟨fun _ ↦ rfl, by simp, fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
        map_add' := fun a b ↦ Subtype.ext (map_add ψ.toAlgebraHom a b)
        map_smul' := fun r a ↦ Subtype.ext (map_smul ψ.toAlgebraHom r a) }
    let eC2 : (p1DiagFD k).toDGA.A ⊗[k] (p1PinFD k).toDGA.A ≃ₗ[k] C2.A :=
      GradedTensorProduct.of k (p1DiagFD k).toDGA.grading (p1PinFD k).toDGA.grading
    let gAA : (p1AA k).A →ₗ[k] C2.A :=
      (eC2.toLinearMap.comp (TensorProduct.map
        ((p1ForgetEquiv k).symm.toLinearMap.comp ((pinProj k false).codRestrict _ fun w ↦ ⟨w, rfl⟩)) LinearMap.id)).comp (aaOf k).symm.toLinearMap
    have hgm : ∀ w : (p1AA k).A, w ∈ aaSub k false false ∨ w ∈ aaSub k false true → m2.toAlgebraHom (gAA w) = w := by
      intro w hw
      have h0 : aaProj k true false w = 0 ∧ aaProj k true true w = 0 := by
        rcases hw with hw | hw
        · exact ⟨@aaProj_eq_zero_of_ne k _ true false false false (by decide) _ hw,
            @aaProj_eq_zero_of_ne k _ true true false false (by decide) _ hw⟩
        · exact ⟨@aaProj_eq_zero_of_ne k _ true false false true (by decide) _ hw,
            @aaProj_eq_zero_of_ne k _ true true false true (by decide) _ hw⟩
      have hstep : ∀ z : (p1AA k).A, m2.toAlgebraHom (gAA z) = aaProj k false false z + aaProj k false true z :=
        aa_induction' k (P := fun z ↦ m2.toAlgebraHom (gAA z) = aaProj k false false z + aaProj k false true z)
          (fun u v hu hv ↦ by simp only [map_add, hu, hv]; abel)
          (fun x y ↦ by
            have hinv : (p1ForgetHom k).toAlgebraHom ((p1ForgetEquiv k).symm ⟨pinProj k false x, ⟨x, rfl⟩⟩) = pinProj k false x :=
              congrArg Subtype.val ((p1ForgetEquiv k).apply_symm_apply _)
            change m2.toAlgebraHom (_ ᵍ⊗ₜ[k] y : (p1DiagFD k).toDGA.grading ᵍ⊗[k] (p1PinFD k).toDGA.grading) = _
            rw [DifferentialGradedAlgebra.tensorHomPair_tmul]
            change aaOf k ((p1ForgetHom k).toAlgebraHom ((p1ForgetEquiv k).symm ⟨pinProj k false x, ⟨x, rfl⟩⟩) ⊗ₜ[k] y) = _
            rw [hinv, ← aaTensorProj_eq_aaProj, ← aaTensorProj_eq_aaProj, aaTensorProj_tmul, aaTensorProj_tmul,
              ← map_add, ← TensorProduct.tmul_add, pinProj_add])
      rw [hstep w]
      have hs := aaProj_sum k w; rw [h0.1, h0.2, add_zero, add_zero] at hs; exact hs
    have hfb : Function.Bijective f := by
      constructor
      · intro a b hab
        apply hm2_inj; rw [← hsum2 a, ← hsum2 b]
        exact congrArg₂ (· + ·) (congrArg (fun x : F2.rightModule.M ↦ x.1.d0.1) hab)
          (congrArg (fun x : F2.rightModule.M ↦ x.1.j2.1) hab)
      · rintro ⟨x, hx⟩
        have h := (mem_range_psMaskProj_iff k false true false false x).mp hx
        refine ⟨gAA (x.d0.1 + x.j2.1), Subtype.ext ?_⟩
        have hm : m2.toAlgebraHom (gAA (x.d0.1 + x.j2.1)) = x.d0.1 + x.j2.1 := by
          rw [map_add, map_add, hgm _ (Or.inl x.d0.2), hgm _ (Or.inr x.j2.2)]
        apply PSAlg.ext_val _ (by change 0 = x.j1.1; rw [h.1 rfl]; rfl) _
          (by change 0 = x.u12.1; rw [h.2.2.1 rfl]; rfl) (by change 0 = x.u21.1; rw [h.2.2.2 rfl]; rfl)
        · change aaProj k false false (m2.toAlgebraHom (gAA (x.d0.1 + x.j2.1))) = x.d0.1
          rw [hm, map_add, aaProj_eq_self_of_mem k x.d0.2, @aaProj_eq_zero_of_ne k _ false false false true (by decide) _ x.j2.2, add_zero]
        · change aaProj k false true (m2.toAlgebraHom (gAA (x.d0.1 + x.j2.1))) = x.j2.1
          rw [hm, map_add, @aaProj_eq_zero_of_ne k _ false true false false (by decide) _ x.d0.2, aaProj_eq_self_of_mem k x.j2.2, zero_add]
    exact isLeftKFlat_of_bijective k
      (mkLeftBimHom k f (fun n z hz ↦ ψ.map_grading n z hz) (fun z ↦ Subtype.ext (ψ.map_d z))
        (fun a z ↦ (congrArg f (leftActionTotal_restrictRight_regular k C2.idHom a z)).trans
          ((Subtype.ext (map_mul ψ.toAlgebraHom a z)).trans (psMaskBim_leftActionTotal k ψ _ _ _ _ a (f z)).symm)))
      hfb (isLeftKFlat_regularRight k C2)
  have hpin_idem : ∀ x : (p1PinFD k).toDGA.A, pinProj k true (pinProj k true x) = pinProj k true x :=
    fun x ↦ by rw [show pinProj k true (pinProj k true x) = (pinProj k true).comp (pinProj k true) x from rfl]; simp [pinProj_comp]
  let Qlp := aaTensorProjLeftBim k m2 (pinProj k true) LinearMap.id hpin_idem (fun _ ↦ rfl)
    (aaTensorProj_mem_grading_leftPin k) (aaTensorProj_dsq_leftPin k) (map2_mul_comm_leftPin k)
  have hQlp : IsLeftKFlat k Qlp :=
    isLeftKFlat_aaTensorProj_tf k (p1PinFD k) (p1PinFD k).toDGA.idHom LinearMap.id (fun _ ↦ rfl) rfl
      (LinearEquiv.ofTop _ LinearMap.range_id).symm (fun _ ↦ rfl)
      (map2_mul_comm_leftPin k) (aaTensorProj_mem_grading_leftPin k) (aaTensorProj_dsq_leftPin k)
      (fun n p z t hz ht ↦ by have h := SetLike.GradedMul.mul_mem (m2.map_grading n z hz) ht; rwa [show n + p = p + n by omega] at h)
      (fun t ↦ Subtype.ext (by change m2.toAlgebraHom 1 * t.1 = t.1; rw [map_one, one_mul]))
      (fun z₁ z₂ t ↦ Subtype.ext (by change m2.toAlgebraHom (z₁ * z₂) * t.1 = _; rw [map_mul, mul_assoc]; rfl))
      (fun n z t hz ↦ Subtype.ext (aaTensorProj_leftBim_leibniz k m2 _ _ _ _ _ _ (map2_mul_comm_leftPin k) n z t hz))
  have hQlp_mem : ∀ (j1 : aaSub k true false) (u21 : aaSub k true true),
      j1.1 + u21.1 ∈ LinearMap.range (aaTensorProj k (pinProj k true) LinearMap.id) := by
    intro j1 u21; refine ⟨j1.1 + u21.1, ?_⟩
    rw [aaTensorProj_true_id, map_add, map_add, aaProj_eq_self_of_mem k j1.2, aaProj_eq_self_of_mem k u21.2,
      @aaProj_eq_zero_of_ne k _ true false true true (by decide) _ u21.2,
      @aaProj_eq_zero_of_ne k _ true true true false (by decide) _ j1.2, add_zero, zero_add]
  have hQlp_act : ∀ (a : C2.A) (q : Qlp.rightModule.M),
      (leftActionTotal C2 (degreeZero k k) Qlp.rightModule Qlp.leftAction.val a q).1 =
        m2.toAlgebraHom a * q.1 :=
    aaTensorProjLeftBim_leftActionTotal k m2 (pinProj k true) LinearMap.id hpin_idem (fun _ ↦ rfl)
      (aaTensorProj_mem_grading_leftPin k) (aaTensorProj_dsq_leftPin k) (map2_mul_comm_leftPin k)
  have hF3 : IsLeftKFlat k F3 := isLeftKFlat_psMask_step k ψ (b1 := false) (b2 := true) (b12 := false) (b21 := false) (Q := Qlp)
    { toFun := fun x ↦ ⟨x.1, (mem_range_psMaskProj_iff k true true false true x.1).mpr (by
        have h := (mem_range_psMaskProj_iff k false true false false x.1).mp x.2; exact ⟨by simp, by simp, h.2.2.1, by simp⟩)⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    { toFun := fun x ↦ ⟨x.1.j1.1 + x.1.u21.1, hQlp_mem x.1.j1 x.1.u21⟩
      map_add' := fun x₁ x₂ ↦ Subtype.ext (by
        change (x₁.1.j1.1 + x₂.1.j1.1) + (x₁.1.u21.1 + x₂.1.u21.1) = (x₁.1.j1.1 + x₁.1.u21.1) + (x₂.1.j1.1 + x₂.1.u21.1)
        abel)
      map_smul' := fun r x ↦ Subtype.ext (by change r • x.1.j1.1 + r • x.1.u21.1 = r • (x.1.j1.1 + x.1.u21.1); rw [smul_add]) }
    { toFun := fun x ↦ ⟨⟨x.1.d0, 0, x.1.j2, 0, 0⟩, ⟨x.1, rfl⟩⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    { toFun := fun q ↦ ⟨⟨0, PSAlg.aaSubMk k true false q.1, 0, 0, PSAlg.aaSubMk k true true q.1⟩,
        ⟨⟨0, PSAlg.aaSubMk k true false q.1, 0, 0, PSAlg.aaSubMk k true true q.1⟩, rfl⟩⟩
      map_add' := fun q₁ q₂ ↦ Subtype.ext (PSAlg.ext_val (add_zero _).symm (map_add _ q₁.1 q₂.1) (add_zero _).symm (add_zero _).symm (map_add _ q₁.1 q₂.1))
      map_smul' := fun r q ↦ Subtype.ext (PSAlg.ext_val (smul_zero _).symm (map_smul _ r q.1) (smul_zero _).symm (smul_zero _).symm (map_smul _ r q.1)) }
    (fun _ ↦ rfl) (fun _ _ hx ↦ add_mem hx.2.1 hx.2.2.2.2)
    (fun x ↦ Subtype.ext (by
      have h := (mem_range_psMaskProj_iff k true true false true x.1).mp x.2
      change aaProj k true false ((p1AA k).d x.1.j1.1 + (p1AA k).d x.1.u12.1 + (p1AA k).d x.1.u21.1) +
        aaProj k true true ((p1AA k).d x.1.u21.1) = aaTensorProj k (pinProj k true) LinearMap.id ((p1AA k).d (x.1.j1.1 + x.1.u21.1))
      rw [h.2.2.1 rfl, Submodule.coe_zero, map_zero, add_zero, aaTensorProj_true_id,
        map_add (p1AA k).d, map_add (aaProj k true true),
        aaProj_d_eq_zero k (Or.inr (Or.inl ⟨rfl, rfl⟩)) x.1.j1.2, zero_add]))
    (fun a x ↦ Subtype.ext (by
      refine Eq.trans ?_ (hQlp_act a ⟨x.1.j1.1 + x.1.u21.1, hQlp_mem x.1.j1 x.1.u21⟩).symm
      change aaProj k false false (m2.toAlgebraHom a) * x.1.j1.1 + 0 * x.1.d0.1 +
        (aaProj k false false (m2.toAlgebraHom a) * x.1.u21.1 + 0 * x.1.d0.1 + aaProj k false true (m2.toAlgebraHom a) * x.1.j1.1) =
        m2.toAlgebraHom a * (x.1.j1.1 + x.1.u21.1)
      conv_rhs => rw [← hsum2 a]
      rw [add_mul, mul_add, mul_add, aaSub_mul_eq_zero k (Or.inr ⟨rfl, rfl⟩) ⟨_, rfl⟩ x.1.u21.2]; simp; abel))
    (fun _ _ hx ↦ ⟨hx.1, zero_mem _, hx.2.2.1, zero_mem _, zero_mem _⟩)
    (fun a x ↦ PSAlg.ext_val rfl
      (show (0 : (p1AA k).A) = (ψ.toAlgebraHom a : PSAlg k).d0.1 * 0 + 0 * x.1.d0.1 by simp)
      rfl
      (show (0 : (p1AA k).A) = (ψ.toAlgebraHom a : PSAlg k).d0.1 * 0 + 0 * x.1.d0.1 + 0 * x.1.j2.1 by simp)
      (show (0 : (p1AA k).A) = (ψ.toAlgebraHom a : PSAlg k).d0.1 * 0 + 0 * x.1.d0.1 + (ψ.toAlgebraHom a : PSAlg k).j2.1 * 0 by simp))
    (fun n q hq ↦ ⟨zero_mem _, aaProj_mem_grading k true false n q.1 hq, zero_mem _, zero_mem _, aaProj_mem_grading k true true n q.1 hq⟩)
    (fun a q ↦ by
      have hqfix : aaProj k true false q.1 + aaProj k true true q.1 = q.1 := by
        obtain ⟨w, hw⟩ := q.2; rw [← aaTensorProj_true_id, ← hw, aaTensorProj_idem k hpin_idem (fun _ ↦ rfl) w]
      have hmul : m2.toAlgebraHom a * q.1 =
          aaProj k false false (m2.toAlgebraHom a) * aaProj k true false q.1 +
          (aaProj k false false (m2.toAlgebraHom a) * aaProj k true true q.1 +
           aaProj k false true (m2.toAlgebraHom a) * aaProj k true false q.1) := by
        conv_lhs => rw [← hsum2 a, ← hqfix]
        rw [add_mul, mul_add, mul_add, aaSub_mul_eq_zero k (Or.inr ⟨rfl, rfl⟩) ⟨_, rfl⟩ ⟨_, rfl⟩, add_zero]; abel
      have h1 := aaSub_mul_ff_tf k ⟨m2.toAlgebraHom a, rfl⟩ ⟨q.1, rfl⟩
      have h2 := aaSub_mul_ff_tt k ⟨m2.toAlgebraHom a, rfl⟩ ⟨q.1, rfl⟩
      have h3 : aaProj k false true (m2.toAlgebraHom a) * aaProj k true false q.1 ∈ aaSub k true true :=
        @aaSub_mul_mem k _ false true true false _ _ ⟨_, rfl⟩ ⟨_, rfl⟩ (fun h ↦ Bool.false_ne_true h.1) (fun h ↦ Bool.false_ne_true h.2)
      apply PSAlg.ext_val (by simp) _ (by simp) (by simp) _
      · change aaProj k true false (leftActionTotal C2 (degreeZero k k) Qlp.rightModule Qlp.leftAction.val a q).1 =
          aaProj k false false (m2.toAlgebraHom a) * aaProj k true false q.1 + 0 * _
        rw [hQlp_act, hmul, map_add, map_add, aaProj_eq_self_of_mem k h1,
          @aaProj_eq_zero_of_ne k _ true false true true (by decide) _ h2,
          @aaProj_eq_zero_of_ne k _ true false true true (by decide) _ h3]; simp
      · change aaProj k true true (leftActionTotal C2 (degreeZero k k) Qlp.rightModule Qlp.leftAction.val a q).1 =
          aaProj k false false (m2.toAlgebraHom a) * aaProj k true true q.1 + 0 * _ + aaProj k false true (m2.toAlgebraHom a) * aaProj k true false q.1
        rw [hQlp_act, hmul, map_add, map_add, @aaProj_eq_zero_of_ne k _ true true true false (by decide) _ h1,
          aaProj_eq_self_of_mem k h2, aaProj_eq_self_of_mem k h3]; simp)
    (fun x ↦ by have h := (mem_range_psMaskProj_iff k false true false false x.1).mp x.2; exact PSAlg.ext rfl (h.1 rfl).symm rfl (h.2.2.1 rfl).symm (h.2.2.2 rfl).symm)
    (fun q ↦ Subtype.ext (by
      obtain ⟨w, hw⟩ := q.2; change aaProj k true false q.1 + aaProj k true true q.1 = q.1
      rw [← aaTensorProj_true_id, ← hw, aaTensorProj_idem k hpin_idem (fun _ ↦ rfl) w]))
    (fun x ↦ Subtype.ext (by have h := (mem_range_psMaskProj_iff k false true false false x.1).mp x.2; change x.1.j1.1 + x.1.u21.1 = 0; rw [h.1 rfl, h.2.2.2 rfl]; simp))
    (fun z ↦ by
      have h := (mem_range_psMaskProj_iff k true true false true z.1).mp z.2
      apply PSAlg.ext_val (add_zero _) _ (add_zero _) (by dsimp; rw [add_zero]; exact (congrArg Subtype.val (h.2.2.1 rfl)).symm) _
      · change 0 + aaProj k true false (z.1.j1.1 + z.1.u21.1) = z.1.j1.1
        rw [zero_add, map_add, aaProj_eq_self_of_mem k z.1.j1.2, @aaProj_eq_zero_of_ne k _ true false true true (by decide) _ z.1.u21.2, add_zero]
      · change 0 + aaProj k true true (z.1.j1.1 + z.1.u21.1) = z.1.u21.1
        rw [zero_add, map_add, @aaProj_eq_zero_of_ne k _ true true true false (by decide) _ z.1.j1.2, aaProj_eq_self_of_mem k z.1.u21.2, zero_add])
    hF2 hQlp
  let inclD : ((p1DiagFD k).toDGA.tensorProduct (p1DiagFD k).toDGA).Hom C2 :=
    DifferentialGradedAlgebra.tensorHomPair (p1DiagFD k).toDGA.idHom (p1ForgetHom k)
  let e44 : C2.A := ((p1DiagFD k).tensorFD (p1PinFD k)).idem (finProdFinEquiv ((4 : Fin 8), (4 : Fin 8)) : Fin 64)
  have he44_eq_raw : e44 = GradedTensorProduct.of k (p1DiagFD k).toDGA.grading (p1PinFD k).toDGA.grading
      ((p1DiagFD k).idem (4 : Fin 8) ⊗ₜ[k] (p1PinFD k).idem (4 : Fin 8)) := by
    have h := finProdFinEquiv.symm_apply_apply ((4 : Fin 8), (4 : Fin 8))
    change GradedTensorProduct.of k (p1DiagFD k).toDGA.grading (p1PinFD k).toDGA.grading
      ((p1DiagFD k).idem (finProdFinEquiv.symm (finProdFinEquiv ((4 : Fin 8), (4 : Fin 8)))).1 ⊗ₜ[k]
        (p1PinFD k).idem (finProdFinEquiv.symm (finProdFinEquiv ((4 : Fin 8), (4 : Fin 8)))).2) = _
    rw [h]
  have hQtt_c2_gr : ∀ (n p : ℤ) (a : C2.A) (t : (aaSubDGMod k true true).M), a ∈ C2.grading n → t ∈ (aaSubDGMod k true true).grading p →
      aaProj k false false (m2.toAlgebraHom a) * t.1 ∈ (p1AA k).grading (p + n) := by
    intro n p a t ha ht
    have h := SetLike.GradedMul.mul_mem (aaProj_mem_grading k false false n _ (m2.map_grading n a ha)) ht
    rwa [show n + p = p + n by omega] at h
  let hQtt_c2_act : C2.A →ₗ[k] Module.End k (aaSubDGMod k true true).M :=
    { toFun := fun a ↦
        { toFun := fun t ↦ ⟨aaProj k false false (m2.toAlgebraHom a) * t.1, aaSub_mul_ff_tt k ⟨_, rfl⟩ t.2⟩
          map_add' := fun t₁ t₂ ↦ Subtype.ext (by change _ * (t₁.1 + t₂.1) = _; exact mul_add _ _ _)
          map_smul' := fun r t ↦ Subtype.ext (by change _ * (r • t.1) = _; exact mul_smul_comm _ _ _) }
      map_add' := fun a₁ a₂ ↦ LinearMap.ext fun t ↦ Subtype.ext (by
        change aaProj k false false (m2.toAlgebraHom (a₁ + a₂)) * t.1 = _; rw [map_add, map_add, add_mul]; rfl)
      map_smul' := fun r a ↦ LinearMap.ext fun t ↦ Subtype.ext (by
        change aaProj k false false (m2.toAlgebraHom (r • a)) * t.1 = _; rw [map_smul, map_smul, smul_mul_assoc]; rfl) }
  have hQtt_c2_one : ∀ t : (aaSubDGMod k true true).M, hQtt_c2_act 1 t = t := fun t ↦ Subtype.ext (by
    change aaProj k false false (m2.toAlgebraHom 1) * t.1 = t.1
    rw [map_one, aaProj_eq_self_of_mem k (aaProj_one_mem k), one_mul])
  have hQtt_c2_mul : ∀ (a b : C2.A) (t : (aaSubDGMod k true true).M), hQtt_c2_act (a * b) t = hQtt_c2_act a (hQtt_c2_act b t) := fun a b t ↦ Subtype.ext (by
    change aaProj k false false (m2.toAlgebraHom (a * b)) * t.1 =
      aaProj k false false (m2.toAlgebraHom a) * (aaProj k false false (m2.toAlgebraHom b) * t.1)
    rw [show aaProj k false false (m2.toAlgebraHom (a * b)) = (ψ.toAlgebraHom (a * b) : PSAlg k).d0.1 from rfl,
      map_mul ψ.toAlgebraHom a b, ← mul_assoc]; rfl)
  have hQtt_c2_leib : ∀ (n : ℤ) (a : C2.A) (t : (aaSubDGMod k true true).M), a ∈ C2.grading n →
      hQtt_c2_act (C2.d a) t = (aaSubDGMod k true true).d (hQtt_c2_act a t) -
        (n.negOnePow : ℤ) • hQtt_c2_act a ((aaSubDGMod k true true).d t) := by
    intro n a t ha
    let := (aaSubDGMod k true true).decomposition
    induction t using DirectSum.Decomposition.inductionOn (aaSubDGMod k true true).grading with
    | zero => apply Subtype.ext; change _ * 0 = _ - _; simp [map_zero]
    | add t₁ t₂ h₁ h₂ => simp only [map_add, smul_add, h₁, h₂]; abel
    | @homogeneous m t =>
      apply Subtype.ext
      have hl := (p1AA k).leibniz n m (aaProj k false false (m2.toAlgebraHom a)) t.1.1
        (aaProj_mem_grading k false false n _ (m2.map_grading n a ha)) t.2
      have hda_mul : aaProj k false false (m2.toAlgebraHom (C2.d a)) * t.1.1 =
          aaProj k false false ((p1AA k).d (aaProj k false false (m2.toAlgebraHom a))) * t.1.1 := by
        rw [m2.map_d]; conv_lhs => rw [← hsum2 a]
        rw [map_add, map_add, add_mul, aaProj_d_mul_eq_zero_right k (a₁ := false) (a₂ := false) (a₃ := true) ⟨_, rfl⟩ t.1.2, add_zero]
      have hd_ff : aaProj k false false ((p1AA k).d (aaProj k false false (m2.toAlgebraHom a))) =
          (p1AA k).d (aaProj k false false (m2.toAlgebraHom a)) := by
        have hs := aaProj_sum k ((p1AA k).d (aaProj k false false (m2.toAlgebraHom a)))
        rw [aaProj_d_eq_zero k (Or.inl ⟨rfl, rfl⟩) ⟨_, rfl⟩,
          aaProj_d_eq_zero k (Or.inr (Or.inl ⟨rfl, rfl⟩)) ⟨_, rfl⟩,
          aaProj_d_eq_zero k (Or.inl ⟨rfl, rfl⟩) ⟨_, rfl⟩] at hs; simpa using hs
      change aaProj k false false (m2.toAlgebraHom (C2.d a)) * t.1.1 =
        aaProj k true true ((p1AA k).d (aaProj k false false (m2.toAlgebraHom a) * t.1.1)) -
          (n.negOnePow : ℤ) • (aaProj k false false (m2.toAlgebraHom a) * aaProj k true true ((p1AA k).d t.1.1))
      rw [hda_mul, hl, map_add, map_zsmul, ← hd_ff,
        @aaProj_eq_self_of_mem k _ false false _ ⟨_, rfl⟩,
        @aaProj_eq_self_of_mem k _ true true _ (aaSub_mul_ff_tt k ⟨_, rfl⟩ t.1.2),
        aaProj_mul_ff_left k true true ⟨_, rfl⟩, add_sub_cancel_right]
  let Qtt : Bimodule C2 (degreeZero k k) := mkLeftBim k (aaSubDGMod k true true) hQtt_c2_act
    hQtt_c2_gr hQtt_c2_one hQtt_c2_mul hQtt_c2_leib
  have hQtt_flat : IsLeftKFlat k Qtt :=
    isLeftKFlat_aaSubTT_of_idem44 k (p1DiagFD k) (p1PinFD k) (p1ForgetHom k) (p1PinFD k).toDGA.idHom
      inclD e44 (((p1DiagFD k).tensorFD (p1PinFD k)).idem_self _)
      (((p1DiagFD k).tensorFD (p1PinFD k)).idem_deg0 _)
      (((p1DiagFD k).tensorFD (p1PinFD k)).idem_d _)
      (by
        apply dgaHom_ext
        let ofD := GradedTensorProduct.of k (p1DiagFD k).toDGA.grading (p1DiagFD k).toDGA.grading
        apply AlgHom.toLinearMap_injective
        have h : ((m2.comp inclD).toAlgebraHom.toLinearMap).comp ofD.toLinearMap =
            ((DifferentialGradedAlgebra.tensorHomPair (p1ForgetHom k) (p1ForgetHom k)).toAlgebraHom.toLinearMap).comp ofD.toLinearMap :=
          TensorProduct.ext' fun x y ↦ by
            change m2.toAlgebraHom (inclD.toAlgebraHom (x ᵍ⊗ₜ[k] y : (p1DiagFD k).toDGA.grading ᵍ⊗[k] (p1DiagFD k).toDGA.grading)) =
              (DifferentialGradedAlgebra.tensorHomPair (p1ForgetHom k) (p1ForgetHom k)).toAlgebraHom (x ᵍ⊗ₜ[k] y)
            rw [DifferentialGradedAlgebra.tensorHomPair_tmul, DifferentialGradedAlgebra.tensorHomPair_tmul,
              DifferentialGradedAlgebra.tensorHomPair_tmul]; rfl
        exact LinearMap.ext fun z ↦ by rw [← ofD.apply_symm_apply z]; exact LinearMap.congr_fun h (ofD.symm z))
      (by
        rw [he44_eq_raw]; change inclD.toAlgebraHom ((p1DiagFD k).idem (4 : Fin 8) ᵍ⊗ₜ[k] (p1DiagFD k).idem (4 : Fin 8)) = _
        rw [DifferentialGradedAlgebra.tensorHomPair_tmul]
        change GradedTensorProduct.of _ _ _ (_ ⊗ₜ[k] (p1ForgetHom k).toAlgebraHom ((p1DiagFD k).idem (4 : Fin 8))) = _
        rw [show (p1ForgetHom k).toAlgebraHom ((p1DiagFD k).idem (4 : Fin 8)) = (p1PinFD k).idem (4 : Fin 8) from p1ForgetAlgHom_idem k 4]; rfl)
      (fun u hu ↦ by
        have hm : m2.toAlgebraHom u * aaOf k ((p1PinFD k).idem (4 : Fin 8) ⊗ₜ[k] (p1PinFD k).idem (4 : Fin 8)) = m2.toAlgebraHom u := by
          conv_rhs => rw [← hu]
          rw [map_mul, he44_eq_raw]
          congr 1; change _ = m2.toAlgebraHom ((p1DiagFD k).idem (4 : Fin 8) ᵍ⊗ₜ[k] (p1PinFD k).idem (4 : Fin 8))
          rw [DifferentialGradedAlgebra.tensorHomPair_tmul]
          change aaOf k _ = aaOf k ((p1ForgetHom k).toAlgebraHom ((p1DiagFD k).idem (4 : Fin 8)) ⊗ₜ[k] (p1PinFD k).idem (4 : Fin 8))
          rw [show (p1ForgetHom k).toAlgebraHom ((p1DiagFD k).idem (4 : Fin 8)) = (p1PinFD k).idem (4 : Fin 8) from p1ForgetAlgHom_idem k 4]
        have hs := hsum2 u
        have h0 := congrArg (· * aaOf k ((p1PinFD k).idem (4 : Fin 8) ⊗ₜ[k] (p1PinFD k).idem (4 : Fin 8))) hs
        rw [add_mul, hm, aaProj_mul_e44_zero_of_pin k (Or.inr rfl) _ ⟨_, rfl⟩, add_zero] at h0
        rw [← h0]; exact aaSub_mul_ff_ff k ⟨_, rfl⟩ (by
          rw [mem_aaSub_iff]; change aaProj k false false ((p1PinFD k).idem (4 : Fin 8) ᵍ⊗ₜ[k] (p1PinFD k).idem (4 : Fin 8)) = _
          have h4 : (p1PinFD k).idem (4 : Fin 8) = (p1ForgetHom k).toAlgebraHom ((p1DiagFD k).idem (4 : Fin 8)) :=
            (p1ForgetAlgHom_idem k 4).symm
          rw [aaProj_tmul, h4, pinProj_false_p1ForgetHom]))
      hm2_inj hQtt_c2_gr hQtt_c2_one hQtt_c2_mul hQtt_c2_leib
  have hQtt_act : ∀ (a : C2.A) (q : Qtt.rightModule.M),
      (leftActionTotal C2 (degreeZero k k) Qtt.rightModule Qtt.leftAction.val a q).1 =
        aaProj k false false (m2.toAlgebraHom a) * q.1 := fun a q ↦
    congrArg Subtype.val (mkLeftBim_leftActionTotal k (aaSubDGMod k true true) hQtt_c2_act
      hQtt_c2_gr hQtt_c2_one hQtt_c2_mul hQtt_c2_leib a q)
  have hF4 : IsLeftKFlat k F4 := isLeftKFlat_psMask_step k ψ (b1 := true) (b2 := true) (b12 := false) (b21 := true) (Q := Qtt)
    { toFun := fun x ↦ ⟨x.1, (mem_range_psMaskProj_iff k true true true true x.1).mpr (by simp)⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    { toFun := fun x ↦ x.1.u12, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    { toFun := fun x ↦ ⟨⟨x.1.d0, x.1.j1, x.1.j2, 0, x.1.u21⟩, ⟨x.1, rfl⟩⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    { toFun := fun q ↦ ⟨⟨0, 0, 0, q, 0⟩, ⟨⟨0, 0, 0, q, 0⟩, rfl⟩⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    (fun _ ↦ rfl) (fun _ _ hx ↦ hx.2.2.2.1) (fun _ ↦ rfl)
    (fun a x ↦ Subtype.ext ((show aaProj k false false (m2.toAlgebraHom a) * x.1.u12.1 + 0 * x.1.d0.1 + 0 * x.1.j2.1 =
        aaProj k false false (m2.toAlgebraHom a) * x.1.u12.1 by simp).trans (hQtt_act a x.1.u12).symm))
    (fun _ _ hx ↦ ⟨hx.1, hx.2.1, hx.2.2.1, zero_mem _, hx.2.2.2.2⟩)
    (fun a x ↦ PSAlg.ext_val rfl rfl rfl
      (show (0 : (p1AA k).A) = (ψ.toAlgebraHom a : PSAlg k).d0.1 * 0 + 0 * x.1.d0.1 + 0 * x.1.j2.1 by simp) rfl)
    (fun _ _ hq ↦ ⟨zero_mem _, zero_mem _, zero_mem _, hq, zero_mem _⟩)
    (fun a q ↦ PSAlg.ext_val
      (show (0 : (p1AA k).A) = (ψ.toAlgebraHom a : PSAlg k).d0.1 * 0 by simp)
      (show (0 : (p1AA k).A) = (ψ.toAlgebraHom a : PSAlg k).d0.1 * 0 + 0 * 0 by simp)
      (show (0 : (p1AA k).A) = (ψ.toAlgebraHom a : PSAlg k).d0.1 * 0 + (ψ.toAlgebraHom a : PSAlg k).j2.1 * 0 by simp)
      ((hQtt_act a q).trans (show aaProj k false false (m2.toAlgebraHom a) * q.1 = aaProj k false false (m2.toAlgebraHom a) * q.1 + 0 * 0 + 0 * 0 by simp))
      (show (0 : (p1AA k).A) = (ψ.toAlgebraHom a : PSAlg k).d0.1 * 0 + 0 * 0 + (ψ.toAlgebraHom a : PSAlg k).j2.1 * 0 by simp))
    (fun x ↦ by have h := (mem_range_psMaskProj_iff k true true false true x.1).mp x.2; exact PSAlg.ext rfl rfl rfl (h.2.2.1 rfl).symm rfl)
    (fun _ ↦ rfl) (fun x ↦ ((mem_range_psMaskProj_iff k true true false true x.1).mp x.2).2.2.1 rfl)
    (fun z ↦ PSAlg.ext (add_zero _) (add_zero _) (add_zero _) (zero_add _) (add_zero _))
    hF3 hQtt_flat
  change TensorPreservesQuasiIso (Bimodule.regular ψ)
  exact isLeftKFlat_of_psMask_all k ψ _ _ hF4

end PSLeftKFlat

/-! ## Section 5: Graph module vertex structure, `C⟨θ⟩` triangle, and diagonal case (`i = j`) -/

section DiagonalAndOmega

variable (k : Type) [Field k]

/-- Abbreviation for the localization functor `DGMod A ⥤ D(A)`. -/
abbrev toD (A : DifferentialGradedAlgebra.{0, 0} k) := toDerivedCategory' A

lemma toD_map_add {A : DifferentialGradedAlgebra.{0, 0} k}
    {X Y : DifferentialGradedModule.{0, 0, 0} A} (f g : X ⟶ Y) :
    (toD k A).map (f + g) = (toD k A).map f + (toD k A).map g := by
  change (quasiIsomorphisms' A).Q.map ((toHomotopyCategory A).map (f + g)) = _
  rw [Functor.map_add, Functor.map_add]; rfl

lemma toD_map_smul {A : DifferentialGradedAlgebra.{0, 0} k}
    {X Y : DifferentialGradedModule.{0, 0, 0} A} (r : k) (f : X ⟶ Y) :
    (toD k A).map (r • f) = r • (toD k A).map f := by
  change (quasiIsomorphisms' A).Q.map ((toHomotopyCategory A).map (r • f)) = _
  rw [Functor.map_smul, Functor.map_smul]; rfl

/-- General `k`-linear grading-preserving lift of a balanced `k`-bilinear map out of `M × B`
to `(tensorObj (Bimodule.regular φ) M).M →ₗ[k] P.M`, via coinduction `Hom_k(B, P)` and evaluation
at `1 ∈ B^0`. -/
lemma exists_liftTensorGradedBil {A B : DifferentialGradedAlgebra.{0, 0} k}
    (φ : A.Hom B) (M : DifferentialGradedModule.{0, 0, 0} A)
    (P : DifferentialGradedModule.{0, 0, 0} (degreeZero k k))
    (f : M.M →ₗ[k] B.A →ₗ[k] P.M)
    (hgr : ∀ (p q : ℤ) (x : M.M) (b : B.A), x ∈ M.grading p → b ∈ B.grading q →
      f x b ∈ P.grading (p + q))
    (hbal : ∀ (a : A.A) (x : M.M) (b : B.A),
      f (letI := M.rmodule; op a • x) b = f x (φ.toAlgebraHom a * b)) :
    ∃ F : (tensorObj (Bimodule.regular φ) M).M →ₗ[k] P.M,
      (∀ (n : ℤ) (z : (tensorObj (Bimodule.regular φ) M).M),
        z ∈ (tensorObj (Bimodule.regular φ) M).grading n → F z ∈ P.grading n) ∧
      (∀ (x : M.M) (b : B.A),
        F ((tensorPure (Bimodule.regular φ) M).toLinearMap x b) = f x b) := by
  let k0 := degreeZero k k
  let Qpres := homPresentation (regularRight B.baseHom) P
  let Q : DifferentialGradedModule.{0, 0, 0} B := Qpres.module
  let _ : Module (MulOpposite B.A) Q.M := Q.rmodule
  let _ : Module (MulOpposite A.A) M.M := M.rmodule
  have hrmod_k : ∀ (X : DifferentialGradedModule.{0, 0, 0} k0) (r : k0.A) (y : X.M),
      (letI := X.rmodule; op r • y) = (r : k) • y := fun X r y ↦ by
    letI := X.rmodule; letI := X.isScalarTower
    rw [show op r = (r : k) • (1 : MulOpposite k0.A) from by simp [Algebra.smul_def],
      smul_assoc, one_smul]
  have hQ_smul : ∀ (n m p : ℤ) (g : Q.grading n) (b : B.grading m) (b' : B.grading p),
      (Qpres.homogeneousEquiv (n + m)
        ⟨letI := Q.rmodule; op (b : B.A) • (g : Q.M), Q.smul_mem n m g.1 b.1 g.2 b.2⟩).val b'.1 =
      (Qpres.homogeneousEquiv n g).val (b.1 * b'.1) := by
    intro n m p g b b'
    rw [Qpres.map_smul n m p g b b']
    congr 1
  have hQ_smul_all : ∀ (n m : ℤ) (g : Q.grading n) (b : B.grading m) (b' : B.A),
      (Qpres.homogeneousEquiv (n + m)
        ⟨letI := Q.rmodule; op (b : B.A) • (g : Q.M), Q.smul_mem n m g.1 b.1 g.2 b.2⟩).val b' =
      (Qpres.homogeneousEquiv n g).val (b.1 * b') := by
    intro n m g b b'
    induction b' using DirectSum.Decomposition.inductionOn B.grading with
    | zero => rw [mul_zero, map_zero, map_zero]
    | add u v hu hv => rw [mul_add, map_add, map_add, hu, hv]
    | @homogeneous p b' => exact hQ_smul n m p g b b'
  let mkG0 (p : ℤ) (x : M.grading p) : HomogeneousMap k0 (regularRight B.baseHom).rightModule P p :=
    ⟨f x.1, fun q b hb ↦ by
        rw [show q + p = p + q by omega]; exact hgr p q x.1 b x.2 hb,
      fun r b ↦ by
        rw [hrmod_k (regularRight B.baseHom).rightModule r b, hrmod_k P r (f x.1 b), map_smul]⟩
  let g0 (p : ℤ) (x : M.grading p) : Q.grading p := (Qpres.homogeneousEquiv p).symm (mkG0 p x)
  have hg0_val : ∀ (p : ℤ) (x : M.grading p) (b' : B.A),
      (Qpres.homogeneousEquiv p (g0 p x)).val b' = f x.1 b' := fun p x b' ↦ by
    dsimp only [g0]; rw [LinearEquiv.apply_symm_apply]
  let gHom (p : ℤ) (x : M.grading p) :
      HomogeneousMap B (Bimodule.regular φ).rightModule Q (p + 0) :=
    ⟨{ toFun := fun (b : B.A) ↦ letI := Q.rmodule; op b • (g0 p x).1
       map_add' := fun (b₁ b₂ : B.A) ↦ by
         letI := Q.rmodule; change op (b₁ + b₂) • (g0 p x).1 = op b₁ • (g0 p x).1 + op b₂ • (g0 p x).1
         rw [MulOpposite.op_add, add_smul]
       map_smul' := fun r (b : B.A) ↦ by
         letI := Q.rmodule; letI := Q.isScalarTower
         change op (r • b) • (g0 p x).1 = r • (op b • (g0 p x).1)
         rw [MulOpposite.op_smul, smul_assoc] },
      fun q (b : B.A) hb ↦ by rw [show q + (p + 0) = p + q by omega]; exact Q.smul_mem p q (g0 p x).1 b (g0 p x).2 hb,
      fun (b₁ : B.A) (b₂ : (Bimodule.regular φ).rightModule.M) ↦ by
        letI := Q.rmodule
        let b₂' : B.A := b₂
        let b₁₂ : B.A := letI := (Bimodule.regular φ).rightModule.rmodule; op b₁ • b₂
        have h : b₁₂ = b₂' * b₁ := rfl
        change op b₁₂ • (g0 p x).1 = op b₁ • (op b₂' • (g0 p x).1)
        rw [h, MulOpposite.op_mul, mul_smul]⟩
  let Rpres := homPresentation (Bimodule.regular φ) Q
  let curryComp (p : ℤ) : M.grading p →ₗ[k] Rpres.module.M :=
    { toFun := fun x ↦ ((Rpres.homogeneousEquiv (p + 0)).symm (gHom p x)).1
      map_add' := fun x₁ x₂ ↦ by
        rw [← Submodule.coe_add, ← map_add]
        refine congrArg (fun t ↦ ((Rpres.homogeneousEquiv (p + 0)).symm t).1) (Subtype.ext (LinearMap.ext fun (b : B.A) ↦ ?_))
        have hsum : g0 p (x₁ + x₂) = g0 p x₁ + g0 p x₂ := by
          apply (Qpres.homogeneousEquiv p).injective
          rw [map_add]
          apply Subtype.ext; apply LinearMap.ext; intro (b' : B.A)
          change (Qpres.homogeneousEquiv p (g0 p (x₁ + x₂))).val b' =
            (Qpres.homogeneousEquiv p (g0 p x₁)).val b' + (Qpres.homogeneousEquiv p (g0 p x₂)).val b'
          rw [hg0_val, hg0_val, hg0_val, Submodule.coe_add, map_add, LinearMap.add_apply]
        change (letI := Q.rmodule; op b • (g0 p (x₁ + x₂)).1) =
          (letI := Q.rmodule; op b • (g0 p x₁).1 + op b • (g0 p x₂).1)
        rw [hsum, Submodule.coe_add]; letI := Q.rmodule; exact smul_add _ _ _
      map_smul' := fun r x ↦ by
        rw [← Submodule.coe_smul_of_tower, ← map_smul]
        refine congrArg (fun t ↦ ((Rpres.homogeneousEquiv (p + 0)).symm t).1) (Subtype.ext (LinearMap.ext fun (b : B.A) ↦ ?_))
        have hsm : g0 p (r • x) = r • g0 p x := by
          apply (Qpres.homogeneousEquiv p).injective
          rw [map_smul]
          apply Subtype.ext; apply LinearMap.ext; intro (b' : B.A)
          change (Qpres.homogeneousEquiv p (g0 p (r • x))).val b' =
            r • (Qpres.homogeneousEquiv p (g0 p x)).val b'
          rw [hg0_val, hg0_val, Submodule.coe_smul_of_tower, map_smul, LinearMap.smul_apply]
        change (letI := Q.rmodule; op b • (g0 p (r • x)).1) =
          r • (letI := Q.rmodule; op b • (g0 p x).1)
        rw [hsm, Submodule.coe_smul_of_tower]; letI := Q.rmodule; exact smul_comm _ r _ }
  let curryLin : M.M →ₗ[k] Rpres.module.M :=
    (DirectSum.toModule k ℤ _ curryComp).comp (DirectSum.decomposeLinearEquiv M.grading).toLinearMap
  have hcurry_apply : ∀ (p : ℤ) (x : M.grading p), curryLin x.1 = (curryComp p) x := fun p x ↦ by
    change DirectSum.toModule k ℤ _ curryComp ((DirectSum.decomposeLinearEquiv M.grading) x.1) = _
    rw [DirectSum.decomposeLinearEquiv_apply_coe, DirectSum.toModule_lof]
  have hcurry_mem : ∀ (p : ℤ) (x : M.M) (hx : x ∈ M.grading p), curryLin x ∈ Rpres.module.grading (p + 0) :=
    fun p x hx ↦ by rw [hcurry_apply p ⟨x, hx⟩]; exact ((Rpres.homogeneousEquiv (p + 0)).symm _).2
  have hcurry_smul : ∀ (a : A.A) (x : M.M),
      curryLin (letI := M.rmodule; op a • x) = (letI := Rpres.module.rmodule; op a • curryLin x) := by
    intro a x
    induction x using DirectSum.Decomposition.inductionOn M.grading with
    | zero => letI := M.rmodule; letI := Rpres.module.rmodule; rw [smul_zero, map_zero, smul_zero]
    | add x₁ x₂ h₁ h₂ =>
      letI := M.rmodule; letI := Rpres.module.rmodule; rw [smul_add, map_add, h₁, h₂, map_add, smul_add]
    | @homogeneous p x =>
      induction a using DirectSum.Decomposition.inductionOn A.grading with
      | zero => letI := M.rmodule; letI := Rpres.module.rmodule; rw [MulOpposite.op_zero, zero_smul, map_zero, zero_smul]
      | add a₁ a₂ h₁ h₂ =>
        letI := M.rmodule; letI := Rpres.module.rmodule
        rw [MulOpposite.op_add, add_smul, map_add, h₁, h₂, add_smul]
      | @homogeneous m a =>
        have hsm : (letI := M.rmodule; op a.1 • x.1) ∈ M.grading (p + m) := M.smul_mem p m x.1 a.1 x.2 a.2
        have hL := hcurry_mem (p + m) _ hsm
        have hR0 := Rpres.module.smul_mem (p + 0) m (curryLin x.1) a.1 (hcurry_mem p x.1 x.2) a.2
        have hR : (letI := Rpres.module.rmodule; op a.1 • curryLin x.1) ∈ Rpres.module.grading (p + m + 0) := by
          rwa [show p + 0 + m = p + m + 0 by omega] at hR0
        refine homModule_val_ext_of_mem (Bimodule.regular φ) Q (p + m + 0) hL hR fun (b : B.A) ↦ ?_
        let fL : B.A →ₗ[k] Q.M := (Rpres.homogeneousEquiv (p + m + 0) ⟨curryLin _, hL⟩).val
        let fR : B.A →ₗ[k] Q.M := (Rpres.homogeneousEquiv (p + m + 0) ⟨_, hR⟩).val
        change fL b = fR b
        induction b using DirectSum.Decomposition.inductionOn B.grading with
        | zero => rw [map_zero fL, map_zero fR]
        | add b₁ b₂ h₁ h₂ => rw [map_add fL, map_add fR, h₁, h₂]
        | @homogeneous q b =>
          have hlhs : fL b.1 = (letI := Q.rmodule; op b.1 • (g0 (p + m) ⟨_, hsm⟩).1) := by
            have h1 : (⟨curryLin _, hL⟩ : Rpres.module.grading (p + m + 0)) =
                (Rpres.homogeneousEquiv (p + m + 0)).symm (gHom (p + m) ⟨_, hsm⟩) :=
              Subtype.ext (hcurry_apply (p + m) ⟨_, hsm⟩)
            dsimp only [fL]; rw [h1, LinearEquiv.apply_symm_apply]; rfl
          have hrhs : fR b.1 = (letI := Q.rmodule; op (φ.toAlgebraHom a.1 * b.1) • (g0 p x).1) := by
            refine (homogeneousEquiv_congr_index (Bimodule.regular φ) Q (show p + m + 0 = p + 0 + m by omega) _ hR hR0 b.1).trans ?_
            rw [(homPresentation (Bimodule.regular φ) Q).map_smul (p + 0) m q ⟨curryLin x.1, hcurry_mem p x.1 x.2⟩ a b]
            have h1 : (⟨curryLin x.1, hcurry_mem p x.1 x.2⟩ : Rpres.module.grading (p + 0)) =
                (Rpres.homogeneousEquiv (p + 0)).symm (gHom p x) :=
              Subtype.ext (hcurry_apply p x)
            rw [h1, LinearEquiv.apply_symm_apply]
            have hact : ((show B.grading (q + m) from ((Bimodule.regular φ).leftAction.val.action m a).v q (q + m)
                (by omega) b) : B.A) = φ.toAlgebraHom a.1 * b.1 := regularBimoduleStructure_action φ m q a b
            exact congrArg (gHom p x).val hact
          rw [hlhs, hrhs]
          letI := Q.rmodule
          rw [MulOpposite.op_mul, mul_smul]
          have hg0_eq : g0 (p + m) ⟨_, hsm⟩ =
              ⟨op (φ.toAlgebraHom a.1) • (g0 p x).1, Q.smul_mem p m (g0 p x).1 _ (g0 p x).2 (φ.map_grading m a.1 a.2)⟩ := by
            apply (Qpres.homogeneousEquiv (p + m)).injective
            apply Subtype.ext; apply LinearMap.ext; intro b'
            rw [hg0_val (p + m) ⟨_, hsm⟩ b', hQ_smul_all p m (g0 p x) ⟨_, φ.map_grading m a.1 a.2⟩ b',
              hg0_val p x, hbal a.1 x.1 b']
          exact congrArg (fun u : Q.M ↦ op b.1 • u) (congrArg Subtype.val hg0_eq)
  obtain ⟨e, hpure, _⟩ := exists_tensorHomComplexIso (Bimodule.regular φ) M Q
  let ψ : HomogeneousMap B (tensorObj (Bimodule.regular φ) M) Q 0 :=
    (e 0).symm ⟨curryLin, hcurry_mem, hcurry_smul⟩
  let oneB : (regularRight B.baseHom).rightModule.M := (1 : B.A)
  let eval1 : Q.M →ₗ[k] P.M :=
    (DirectSum.toModule k ℤ P.M fun n ↦
      { toFun := fun g ↦ (Qpres.homogeneousEquiv n g).val oneB
        map_add' := fun g₁ g₂ ↦ by rw [map_add]; rfl
        map_smul' := fun r g ↦ by rw [map_smul]; rfl }).comp
      (DirectSum.decomposeLinearEquiv Q.grading).toLinearMap
  have heval1 : ∀ (n : ℤ) (g : Q.grading n), eval1 g.1 = (Qpres.homogeneousEquiv n g).val oneB := fun n g ↦ by
    change DirectSum.toModule k ℤ P.M _ ((DirectSum.decomposeLinearEquiv Q.grading) g.1) = _
    rw [DirectSum.decomposeLinearEquiv_apply_coe, DirectSum.toModule_lof]; rfl
  refine ⟨eval1.comp ψ.val, fun n z hz ↦ ?_, fun x b ↦ ?_⟩
  · have hψz : ψ.val z ∈ Q.grading (n + 0) := ψ.2.1 n z hz
    rw [add_zero] at hψz
    rw [LinearMap.comp_apply, heval1 n ⟨ψ.val z, hψz⟩]
    have h1B : oneB ∈ (regularRight B.baseHom).rightModule.grading 0 :=
      (SetLike.GradedOne.one_mem : (1 : B.A) ∈ B.grading 0)
    have h := (Qpres.homogeneousEquiv n ⟨ψ.val z, hψz⟩).2.1 0 oneB h1B
    rwa [zero_add] at h
  · induction x using DirectSum.Decomposition.inductionOn M.grading with
    | zero =>
      have hp0 : (tensorPure (Bimodule.regular φ) M).toLinearMap (0 : M.M) b = 0 :=
        congrArg (fun g : B.A →ₗ[k] _ ↦ g b) (map_zero _)
      rw [hp0, map_zero, map_zero, LinearMap.zero_apply]
    | add x₁ x₂ h₁ h₂ =>
      have hpa : (tensorPure (Bimodule.regular φ) M).toLinearMap (x₁ + x₂) b =
          (tensorPure (Bimodule.regular φ) M).toLinearMap x₁ b +
          (tensorPure (Bimodule.regular φ) M).toLinearMap x₂ b :=
        congrArg (fun g : B.A →ₗ[k] _ ↦ g b) (map_add _ x₁ x₂)
      rw [hpa, map_add, h₁, h₂, map_add, LinearMap.add_apply]
    | @homogeneous p x =>
      let f1 : B.A →ₗ[k] P.M := (eval1.comp ψ.val).comp ((tensorPure (Bimodule.regular φ) M).toLinearMap x.1)
      let f2 : B.A →ₗ[k] P.M := f x.1
      change f1 b = f2 b
      induction b using DirectSum.Decomposition.inductionOn B.grading with
      | zero => rw [map_zero f1, map_zero f2]
      | add b₁ b₂ h₁ h₂ => rw [map_add f1, map_add f2, h₁, h₂]
      | @homogeneous q b =>
        have h1 := hpure 0 p ψ x.1 x.2 b.1
        have hinv : e 0 ψ = ⟨curryLin, hcurry_mem, hcurry_smul⟩ := LinearEquiv.apply_symm_apply (e 0) _
        rw [hinv] at h1
        have h2 : (⟨curryLin x.1, hcurry_mem p x.1 x.2⟩ : Rpres.module.grading (p + 0)) =
            (Rpres.homogeneousEquiv (p + 0)).symm (gHom p x) :=
          Subtype.ext (hcurry_apply p x)
        rw [h2, LinearEquiv.apply_symm_apply] at h1
        have h3 : ψ.val ((tensorPure (Bimodule.regular φ) M).toLinearMap x.1 b.1) =
            (letI := Q.rmodule; op b.1 • (g0 p x).1) := h1.symm
        change eval1 (ψ.val ((tensorPure (Bimodule.regular φ) M).toLinearMap x.1 b.1)) = f x.1 b.1
        rw [h3, heval1 (p + q) ⟨_, Q.smul_mem p q (g0 p x).1 b.1 (g0 p x).2 b.2⟩,
          hQ_smul_all p q (g0 p x) b 1, mul_one, hg0_val p x b.1]

/-- Action of `p1Eta k` on `graphModPin k n` vanishes identically. -/
lemma p1Eta_act_graphModPin_eq_zero (n : ℕ) (x : (graphModPin k n).M) :
    (letI := (graphModPin k n).rmodule; op (p1Eta k) • x) = 0 := by
  have hact := (graphRaw k n).action_ofArrow true (p1EtaArrow)
  change ((graphRaw k n).action true (p1Eta k)).unop x = 0
  rw [p1Eta, hact]
  funext v
  simp only [P1ZeroDiffRaw.labelEnd, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
  split_ifs with hv hd0 hd1
  · exact absurd hd0 (by decide)
  · subst hv
    change ((graphRaw k n).act10 .eta hd1 (x 4).2, (0 : Fin 0 → k)) = (0, 0)
    rw [show (x 4).2 = 0 from funext fun i ↦ Fin.elim0 i, map_zero]
  · exact absurd (show P1Label.eta.deg = -1 by decide) hd1
  · rfl

/-- Any element in the image of `pinProj k true` acts by `0` on `graphModPin k n`. -/
lemma pinProj_true_act_graphModPin_eq_zero (n : ℕ) (a : (p1PinFD k).toDGA.A)
    (x : (graphModPin k n).M) :
    (letI := (graphModPin k n).rmodule; op (pinProj k true a) • x) = 0 := by
  have hmem : ∀ y ∈ LinearMap.range (pinProj k true),
      (letI := (graphModPin k n).rmodule; op y • x) = 0 := by
    rintro y ⟨w, rfl⟩
    let u := (pinSplitEquiv k).symm ⟨pinProj k true w, ⟨w, rfl⟩⟩
    have hu : pinProj k true w = ((pinSplitEquiv k) u).1 :=
      (congrArg Subtype.val ((pinSplitEquiv k).apply_symm_apply ⟨pinProj k true w, ⟨w, rfl⟩⟩)).symm
    rw [hu]
    induction u using TensorProduct.inductionOn with
    | add u₁ u₂ h₁ h₂ =>
      letI := (graphModPin k n).rmodule
      rw [map_add, Submodule.coe_add, MulOpposite.op_add, add_smul, h₁, h₂, add_zero]
    | tmul a₁ a₂ =>
      change (letI := (graphModPin k n).rmodule
        op ((p1ForgetHom k).toAlgebraHom a₁.1 * p1Eta k * (p1ForgetHom k).toAlgebraHom a₂.1) • x) = 0
      letI := (graphModPin k n).rmodule
      rw [MulOpposite.op_mul, MulOpposite.op_mul, mul_smul, mul_smul, p1Eta_act_graphModPin_eq_zero, smul_zero]
  exact hmem _ ⟨a, rfl⟩

/-- Any element of `aaSub k a b` with `a = true ∨ b = true` acts by `0` on `L_n ⊠ L_n`. -/
lemma aaSub_pin_act_dgExt_eq_zero (n : ℕ) {a b : Bool} (hab : a = true ∨ b = true)
    (z : (p1AA k).A) (hz : z ∈ aaSub k a b) (x : (dgExtModule (graphModPin k n) (graphModPin k n)).M) :
    (letI := (dgExtModule (graphModPin k n) (graphModPin k n)).rmodule; op z • x) = 0 := by
  obtain ⟨w, rfl⟩ := hz
  have hzero : ∀ w : (p1AA k).A,
      dgExtAct (graphModPin k n) (graphModPin k n) (aaProj k a b w) x = 0 := by
    refine aa_induction' k (P := fun w ↦ dgExtAct (graphModPin k n) (graphModPin k n) (aaProj k a b w) x = 0)
      (fun u v hu hv ↦ by
        rw [map_add (aaProj k a b), map_add (dgExtAct _ _)]
        change dgExtAct _ _ _ x + dgExtAct _ _ _ x = 0; rw [hu, hv, add_zero])
      (fun u v ↦ ?_)
    induction u using DirectSum.Decomposition.inductionOn (p1PinFD k).toDGA.grading with
    | zero =>
      rw [TensorProduct.zero_tmul, map_zero (aaOf k), map_zero (aaProj k a b), map_zero (dgExtAct _ _)]; rfl
    | add u₁ u₂ h₁ h₂ =>
      rw [TensorProduct.add_tmul, map_add (aaOf k), map_add (aaProj k a b), map_add (dgExtAct _ _)]
      change dgExtAct _ _ _ x + dgExtAct _ _ _ x = 0; rw [h₁, h₂, add_zero]
    | @homogeneous r u =>
      induction x using TensorProduct.inductionOn with
      | add x₁ x₂ h₁ h₂ => rw [map_add, h₁, h₂, add_zero]
      | tmul m₁ m₂ =>
        induction m₂ using DirectSum.Decomposition.inductionOn (graphModPin k n).grading with
        | zero => rw [TensorProduct.tmul_zero, map_zero]
        | add m₂' m₂'' h₁ h₂ => rw [TensorProduct.tmul_add, map_add, h₁, h₂, add_zero]
        | @homogeneous q m₂ =>
          change dgExtAct _ _ (aaProj k a b (u.1 ᵍ⊗ₜ[k] v : (p1PinFD k).toDGA.grading ᵍ⊗[k] (p1PinFD k).toDGA.grading))
            (m₁ ⊗ₜ[k] m₂.1) = 0
          rw [aaProj_tmul]
          have hu' : pinProj k a u.1 ∈ (p1PinFD k).toDGA.grading r := pinProj_mem_grading k a r u.1 u.2
          change dgExtAct _ _ (GradedTensorProduct.of k _ _ (pinProj k a u.1 ⊗ₜ[k] pinProj k b v))
            (m₁ ⊗ₜ[k] m₂.1) = 0
          rw [dgExtAct_tmul (graphModPin k n) (graphModPin k n) ⟨_, hu'⟩ (pinProj k b v) m₁ m₂]
          rcases hab with rfl | rfl
          · rw [pinProj_true_act_graphModPin_eq_zero, TensorProduct.zero_tmul, smul_zero]
          · rw [pinProj_true_act_graphModPin_eq_zero, TensorProduct.tmul_zero, smul_zero]
  exact hzero w

/-- On `psGraphMod k n`, the action of `c : PSAlg k` depends only on `c.d0`. -/
lemma psGraphMod_act_eq_d0 (n : ℕ) (c : (puncturedSquareFD k).toDGA.A) (x : (psGraphMod k n).M) :
    (letI := (psGraphMod k n).rmodule; op c • x) =
      dgExtAct (graphModPin k n) (graphModPin k n) c.d0.1 x := by
  let E := dgExtModule (graphModPin k n) (graphModPin k n)
  letI := E.rmodule
  let xE : E.M := x
  change dgExtAct (graphModPin k n) (graphModPin k n) (c.d0.1 + c.j1.1 + c.j2.1 + c.u12.1 + c.u21.1) xE =
    dgExtAct (graphModPin k n) (graphModPin k n) c.d0.1 xE
  simp only [map_add]
  change dgExtAct _ _ c.d0.1 xE + dgExtAct _ _ c.j1.1 xE + dgExtAct _ _ c.j2.1 xE +
    dgExtAct _ _ c.u12.1 xE + dgExtAct _ _ c.u21.1 xE = dgExtAct _ _ c.d0.1 xE
  rw [show dgExtAct _ _ c.j1.1 xE = 0 from aaSub_pin_act_dgExt_eq_zero k n (Or.inl rfl) c.j1.1 c.j1.2 xE,
    show dgExtAct _ _ c.j2.1 xE = 0 from aaSub_pin_act_dgExt_eq_zero k n (Or.inr rfl) c.j2.1 c.j2.2 xE,
    show dgExtAct _ _ c.u12.1 xE = 0 from aaSub_pin_act_dgExt_eq_zero k n (Or.inl rfl) c.u12.1 c.u12.2 xE,
    show dgExtAct _ _ c.u21.1 xE = 0 from aaSub_pin_act_dgExt_eq_zero k n (Or.inl rfl) c.u21.1 c.u21.2 xE,
    add_zero, add_zero, add_zero, add_zero]

/-- On `psGraphMod k n`, any `c : PSAlg k` with `c.d0 = 0` acts by `0`. -/
lemma psGraphMod_act_eq_zero_of_d0 (n : ℕ) (c : (puncturedSquareFD k).toDGA.A) (hc : c.d0 = 0) (x : (psGraphMod k n).M) :
    (letI := (psGraphMod k n).rmodule; op c • x) = 0 := by
  rw [psGraphMod_act_eq_d0, hc, Submodule.coe_zero, map_zero]; rfl

/-- Basis vectors and coordinate functionals of `L_n` at vertices `4` and `5` (both 1-dimensional in degree 0). -/
def graphGen4 (n : ℕ) : (graphModPin k n).M := fun v ↦
  if h : v = (4 : Fin 8) then h ▸ (fun _ ↦ (1 : k), 0) else 0

def graphGen5 (n : ℕ) : (graphModPin k n).M := fun v ↦
  if h : v = (5 : Fin 8) then h ▸ (fun _ ↦ (1 : k), 0) else 0

def graphCoeff4 (n : ℕ) : (graphModPin k n).M →ₗ[k] k where
  toFun x := (x (4 : Fin 8)).1 (0 : Fin 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def graphCoeff5 (n : ℕ) : (graphModPin k n).M →ₗ[k] k where
  toFun x := (x (5 : Fin 8)).1 (0 : Fin 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma graphGen4_mem (n : ℕ) : graphGen4 k n ∈ (graphModPin k n).grading 0 := by
  change ∀ v, (graphGen4 k n v).2 = 0
  intro v; by_cases h : v = (4 : Fin 8)
  · subst h; rfl
  · simp [graphGen4, h]

lemma graphGen5_mem (n : ℕ) : graphGen5 k n ∈ (graphModPin k n).grading 0 := by
  change ∀ v, (graphGen5 k n v).2 = 0
  intro v; by_cases h : v = (5 : Fin 8)
  · subst h; rfl
  · simp [graphGen5, h]

lemma graphIdem4_act (n : ℕ) (x : (graphModPin k n).M) :
    (letI := (graphModPin k n).rmodule; op ((p1PinFD k).idem (4 : Fin 8)) • x) =
      graphCoeff4 k n x • graphGen4 k n := by
  change ((graphRaw k n).action true (vertexIdempotent k (P1V.of true 4))).unop x = _
  rw [P1ZeroDiffRaw.action_vertexIdempotent]
  funext v
  by_cases h : v = (4 : Fin 8)
  · subst h
    refine Prod.ext (funext fun (i : Fin 1) ↦ ?_) (funext fun (i : Fin 0) ↦ Fin.elim0 i)
    have hi : i = 0 := Fin.eq_zero i; subst hi
    change (x (4 : Fin 8)).1 0 = (x (4 : Fin 8)).1 0 * 1
    exact (mul_one _).symm
  · have hv4 : ¬ v = (P1V.of true 4).toFin := h
    simp only [P1ZeroDiffRaw.projV, LinearMap.coe_mk, AddHom.coe_mk, dif_neg hv4]
    change (0 : _) = graphCoeff4 k n x • graphGen4 k n v
    rw [graphGen4, dif_neg h, smul_zero]

lemma graphIdem5_act (n : ℕ) (x : (graphModPin k n).M) :
    (letI := (graphModPin k n).rmodule; op ((p1PinFD k).idem (5 : Fin 8)) • x) =
      graphCoeff5 k n x • graphGen5 k n := by
  change ((graphRaw k n).action true (vertexIdempotent k (P1V.of true 5))).unop x = _
  rw [P1ZeroDiffRaw.action_vertexIdempotent]
  funext v
  by_cases h : v = (5 : Fin 8)
  · subst h
    refine Prod.ext (funext fun (i : Fin 1) ↦ ?_) (funext fun (i : Fin 0) ↦ Fin.elim0 i)
    have hi : i = 0 := Fin.eq_zero i; subst hi
    change (x (5 : Fin 8)).1 0 = (x (5 : Fin 8)).1 0 * 1
    exact (mul_one _).symm
  · have hv5 : ¬ v = (P1V.of true 5).toFin := h
    simp only [P1ZeroDiffRaw.projV, LinearMap.coe_mk, AddHom.coe_mk, dif_neg hv5]
    change (0 : _) = graphCoeff5 k n x • graphGen5 k n v
    rw [graphGen5, dif_neg h, smul_zero]

lemma graphCoeff4_gen4 (n : ℕ) : graphCoeff4 k n (graphGen4 k n) = 1 := rfl
lemma graphCoeff5_gen5 (n : ℕ) : graphCoeff5 k n (graphGen5 k n) = 1 := rfl

/-- Basis vectors and coordinate functionals of `L_n ⊠ L_n` at `(4, 4)` and `(5, 5)`. -/
def psGen44 (n : ℕ) : (dgExtModule (graphModPin k n) (graphModPin k n)).M :=
  graphGen4 k n ⊗ₜ[k] graphGen4 k n

def psGen55 (n : ℕ) : (dgExtModule (graphModPin k n) (graphModPin k n)).M :=
  graphGen5 k n ⊗ₜ[k] graphGen5 k n

def psCoeff44 (n : ℕ) : (dgExtModule (graphModPin k n) (graphModPin k n)).M →ₗ[k] k :=
  (TensorProduct.lid k k).toLinearMap.comp (TensorProduct.map (graphCoeff4 k n) (graphCoeff4 k n))

def psCoeff55 (n : ℕ) : (dgExtModule (graphModPin k n) (graphModPin k n)).M →ₗ[k] k :=
  (TensorProduct.lid k k).toLinearMap.comp (TensorProduct.map (graphCoeff5 k n) (graphCoeff5 k n))

lemma psGen44_mem (n : ℕ) : psGen44 k n ∈ (dgExtModule (graphModPin k n) (graphModPin k n)).grading 0 :=
  dgExtTmul_mem (graphModPin k n) (graphModPin k n) (graphGen4_mem k n) (graphGen4_mem k n)

lemma psGen55_mem (n : ℕ) : psGen55 k n ∈ (dgExtModule (graphModPin k n) (graphModPin k n)).grading 0 :=
  dgExtTmul_mem (graphModPin k n) (graphModPin k n) (graphGen5_mem k n) (graphGen5_mem k n)

lemma psGen44_d (n : ℕ) : (dgExtModule (graphModPin k n) (graphModPin k n)).d (psGen44 k n) = 0 := by
  change dgExtDifferential (graphModPin k n) (graphModPin k n) (graphGen4 k n ⊗ₜ[k] graphGen4 k n) = 0
  rw [dgExtDifferential_tmul (graphModPin k n) (graphModPin k n) 0 ⟨_, graphGen4_mem k n⟩]
  change (0 : (graphModPin k n).M) ⊗ₜ[k] _ + _ • (_ ⊗ₜ[k] (0 : (graphModPin k n).M)) = 0
  simp

lemma psGraphMod_d_eq_zero (n : ℕ) (x : (dgExtModule (graphModPin k n) (graphModPin k n)).M) :
    (dgExtModule (graphModPin k n) (graphModPin k n)).d x = 0 := by
  let L := graphModPin k n
  suffices h : dgExtDifferential L L = 0 from LinearMap.congr_fun h x
  refine TensorProduct.ext' fun u v ↦ ?_
  let fD : L.M →ₗ[k] L.M ⊗[k] L.M := (dgExtDifferential L L).comp ((TensorProduct.mk k L.M L.M).flip v)
  suffices hu : ∀ y : L.M, fD y = 0 from hu u
  intro y
  induction y using DirectSum.Decomposition.inductionOn L.grading with
  | zero => exact map_zero fD
  | add a b ha hb => rw [map_add fD, ha, hb, add_zero]
  | @homogeneous i u =>
    change dgExtDifferential L L (u.1 ⊗ₜ[k] v) = 0
    rw [dgExtDifferential_tmul L L i u v]
    change (0 : L.M) ⊗ₜ[k] _ + _ • (_ ⊗ₜ[k] (0 : L.M)) = 0
    simp

lemma psIdem44_act (n : ℕ) (x : (psGraphMod k n).M) :
    (letI := (psGraphMod k n).rmodule;
      op ((puncturedSquareFD k).idem (finProdFinEquiv ((4 : Fin 8), (4 : Fin 8)) : Fin 64)) • x) =
      psCoeff44 k n x • psGen44 k n := by
  rw [psGraphMod_act_eq_d0]
  let L := graphModPin k n
  let e4 : (p1PinFD k).toDGA.A := (p1PinFD k).idem ((4 : Fin 8) : Fin (p1PinFD k).numVertices)
  let fL : L.M ⊗[k] L.M →ₗ[k] L.M ⊗[k] L.M := dgExtAct L L (aaOf k (e4 ⊗ₜ[k] e4))
  let fR : L.M ⊗[k] L.M →ₗ[k] L.M ⊗[k] L.M := (psCoeff44 k n).smulRight (psGen44 k n)
  suffices h : fL = fR from LinearMap.congr_fun h x
  refine TensorProduct.ext' fun u v ↦ ?_
  let gL : L.M →ₗ[k] L.M ⊗[k] L.M := fL.comp (TensorProduct.mk k L.M L.M u)
  let gR : L.M →ₗ[k] L.M ⊗[k] L.M := fR.comp (TensorProduct.mk k L.M L.M u)
  suffices hv : ∀ y : L.M, gL y = gR y from hv v
  intro y
  induction y using DirectSum.Decomposition.inductionOn L.grading with
  | zero => rw [map_zero gL, map_zero gR]
  | add a b ha hb => rw [map_add gL, map_add gR, ha, hb]
  | @homogeneous q v =>
    change dgExtAct L L (aaOf k (e4 ⊗ₜ[k] e4)) (u ⊗ₜ[k] v.1) = _
    rw [dgExtAct_tmul L L ⟨e4, (p1PinFD k).idem_deg0 _⟩ e4 u v,
      zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul,
      graphIdem4_act, graphIdem4_act, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul',
      smul_smul, mul_comm]; rfl

lemma psIdem55_act (n : ℕ) (x : (psGraphMod k n).M) :
    (letI := (psGraphMod k n).rmodule;
      op ((puncturedSquareFD k).idem (finProdFinEquiv ((5 : Fin 8), (5 : Fin 8)) : Fin 64)) • x) =
      psCoeff55 k n x • psGen55 k n := by
  rw [psGraphMod_act_eq_d0]
  let L := graphModPin k n
  let e5 : (p1PinFD k).toDGA.A := (p1PinFD k).idem ((5 : Fin 8) : Fin (p1PinFD k).numVertices)
  let fL : L.M ⊗[k] L.M →ₗ[k] L.M ⊗[k] L.M := dgExtAct L L (aaOf k (e5 ⊗ₜ[k] e5))
  let fR : L.M ⊗[k] L.M →ₗ[k] L.M ⊗[k] L.M := (psCoeff55 k n).smulRight (psGen55 k n)
  suffices h : fL = fR from LinearMap.congr_fun h x
  refine TensorProduct.ext' fun u v ↦ ?_
  let gL : L.M →ₗ[k] L.M ⊗[k] L.M := fL.comp (TensorProduct.mk k L.M L.M u)
  let gR : L.M →ₗ[k] L.M ⊗[k] L.M := fR.comp (TensorProduct.mk k L.M L.M u)
  suffices hv : ∀ y : L.M, gL y = gR y from hv v
  intro y
  induction y using DirectSum.Decomposition.inductionOn L.grading with
  | zero => rw [map_zero gL, map_zero gR]
  | add a b ha hb => rw [map_add gL, map_add gR, ha, hb]
  | @homogeneous q v =>
    change dgExtAct L L (aaOf k (e5 ⊗ₜ[k] e5)) (u ⊗ₜ[k] v.1) = _
    rw [dgExtAct_tmul L L ⟨e5, (p1PinFD k).idem_deg0 _⟩ e5 u v,
      zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul,
      graphIdem5_act, graphIdem5_act, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul',
      smul_smul, mul_comm]; rfl

lemma psCoeff44_gen44 (n : ℕ) : psCoeff44 k n (psGen44 k n) = 1 := by
  change graphCoeff4 k n (graphGen4 k n) • graphCoeff4 k n (graphGen4 k n) = 1
  simp [graphCoeff4_gen4]

lemma psCoeff55_gen55 (n : ℕ) : psCoeff55 k n (psGen55 k n) = 1 := by
  change graphCoeff5 k n (graphGen5 k n) • graphCoeff5 k n (graphGen5 k n) = 1
  simp [graphCoeff5_gen5]

/-- `L_n ⊠ L_n` viewed as a DG `C⟨θ⟩`-module via `psThetaProj k`. -/
def psThetaGraphMod (n : ℕ) : DifferentialGradedModule.{0, 0, 0} (PSTheta.toDGA k) :=
  DifferentialGradedModule.restrictScalars (psThetaProj k)
    (dgExtModule (graphModPin k n) (graphModPin k n))

/-- The idempotent `e_{(5,5)}` in `C⟨θ⟩`. -/
def psThetaIdem55 : (PSTheta.toDGA k).A :=
  ⟨(puncturedSquareFD k).idem (finProdFinEquiv ((5 : Fin 8), (5 : Fin 8)) : Fin 64), 0⟩

lemma psThetaIdem55_idem : psThetaIdem55 k * psThetaIdem55 k = psThetaIdem55 k :=
  PSTheta.ext_val ((puncturedSquareFD k).idem_self _) (by simp [psThetaIdem55])

lemma psThetaIdem55_deg0 : psThetaIdem55 k ∈ (PSTheta.toDGA k).grading 0 :=
  ⟨(puncturedSquareFD k).idem_deg0 _, zero_mem _⟩

lemma psThetaIdem55_d : (PSTheta.toDGA k).d (psThetaIdem55 k) = 0 :=
  PSTheta.ext_val (by
    change PSAlg.diff k ((puncturedSquareFD k).idem _) + omegaEmb k 0 = 0
    have hd := (puncturedSquareFD k).idem_d (finProdFinEquiv ((5 : Fin 8), (5 : Fin 8)) : Fin 64)
    change PSAlg.diff k _ = 0 at hd
    rw [hd, zero_add]
    apply PSAlg.ext_val <;> simp [omegaEmb])
    (by change -(aaProj k true true ((p1AA k).d 0)) = 0; simp)

set_option maxHeartbeats 800000 in
/-- The vertex projective right DG `C⟨θ⟩`-module `e_{(5,5)} C⟨θ⟩`. -/
def psThetaVProj55 : DifferentialGradedModule.{0, 0, 0} (PSTheta.toDGA k) :=
  let T := PSTheta.toDGA k
  let e := psThetaIdem55 k
  let S := rightIdemSub k e
  let pr : T.A →ₗ[k] T.A := LinearMap.mulLeft k e
  letI : DirectSum.Decomposition (fun n ↦ (T.grading n).comap S.subtype) :=
    idemSubDecomposition k T.grading S pr
      (fun x ↦ (mem_rightIdemSub k).mpr (by change e * (e * x) = e * x; rw [← mul_assoc, psThetaIdem55_idem]))
      (fun x hx ↦ (mem_rightIdemSub k).mp hx)
      (fun n x hx ↦ by
        have h := SetLike.GradedMul.mul_mem (psThetaIdem55_deg0 k) hx
        rwa [zero_add] at h)
  letI rmod : Module (MulOpposite T.A) S :=
    { smul := fun t x ↦ ⟨x.1 * t.unop, (mem_rightIdemSub k).mpr (by
        rw [← mul_assoc, (mem_rightIdemSub k).mp x.2])⟩
      one_smul := fun x ↦ Subtype.ext (mul_one x.1)
      mul_smul := fun t₁ t₂ x ↦ Subtype.ext (mul_assoc x.1 t₂.unop t₁.unop).symm
      smul_zero := fun t ↦ Subtype.ext (zero_mul t.unop)
      smul_add := fun t x y ↦ Subtype.ext (add_mul x.1 y.1 t.unop)
      add_smul := fun t₁ t₂ x ↦ Subtype.ext (mul_add x.1 t₁.unop t₂.unop)
      zero_smul := fun x ↦ Subtype.ext (mul_zero x.1) }
  { M := S
    module := inferInstance
    rmodule := rmod
    isScalarTower := ⟨fun r t x ↦ Subtype.ext (by change x.1 * (r • t.unop) = r • (x.1 * t.unop); exact mul_smul_comm _ _ _)⟩
    grading := fun n ↦ (T.grading n).comap S.subtype
    decomposition := inferInstance
    d :=
      { toFun := fun x ↦ ⟨T.d x.1, (mem_rightIdemSub k).mpr (by
          have hl : T.d (e * x.1) = e * T.d x.1 := by
            induction x.1 using DirectSum.Decomposition.inductionOn T.grading with
            | zero => simp
            | add a b ha hb => rw [mul_add, map_add, ha, hb, map_add, mul_add]
            | @homogeneous m a =>
              rw [T.leibniz 0 m e a.1 (psThetaIdem55_deg0 k) a.2, psThetaIdem55_d, zero_mul,
                zero_add, Int.negOnePow_zero, Units.val_one, one_zsmul]
          rw [← hl, (mem_rightIdemSub k).mp x.2])⟩
        map_add' := fun _ _ ↦ Subtype.ext (map_add T.d _ _)
        map_smul' := fun r _ ↦ Subtype.ext (map_smul T.d r _) }
    d_comp_d := LinearMap.ext fun x ↦ Subtype.ext (LinearMap.congr_fun T.d_comp_d x.1)
    d_mem := fun n x hx ↦ T.d_mem n x.1 hx
    smul_mem := fun n m x t hx ht ↦ by change x.1 * t ∈ T.grading (n + m); exact SetLike.GradedMul.mul_mem hx ht
    leibniz := fun n m x t hx ht ↦ Subtype.ext (T.leibniz n m x.1 t hx ht) }

/-- The generator `e_{(5,5)}` inside `psThetaVProj55 k`. -/
def psThetaVProj55Gen : (psThetaVProj55 k).M :=
  ⟨psThetaIdem55 k, (mem_rightIdemSub k).mpr (psThetaIdem55_idem k)⟩

lemma psThetaIdem55_mul_d (x : (PSTheta.toDGA k).A) :
    psThetaIdem55 k * (PSTheta.toDGA k).d x = (PSTheta.toDGA k).d (psThetaIdem55 k * x) := by
  let T := PSTheta.toDGA k
  induction x using DirectSum.Decomposition.inductionOn T.grading with
  | zero => simp
  | add a b ha hb => rw [map_add, mul_add, ha, hb, mul_add, map_add]
  | @homogeneous m a =>
    rw [T.leibniz 0 m (psThetaIdem55 k) a.1 (psThetaIdem55_deg0 k) a.2, psThetaIdem55_d, zero_mul,
      zero_add, Int.negOnePow_zero, Units.val_one, one_zsmul]

/-- Inclusion `e_{(5,5)} C⟨θ⟩[3] ⟶ C⟨θ⟩[3]`. -/
def psThetaVProj55Incl :
    DifferentialGradedModule.shift (psThetaVProj55 k) 3 ⟶
      DifferentialGradedModule.shift (regularModule (PSTheta.toDGA k)) 3 where
  toFun := (rightIdemSub k (psThetaIdem55 k)).subtype
  map_smul _ _ := rfl
  map_grading _ _ hx := hx
  map_d := LinearMap.ext fun _ ↦ rfl

/-- Retraction `C⟨θ⟩[3] ⟶ e_{(5,5)} C⟨θ⟩[3]`. -/
def psThetaVProj55Retr :
    DifferentialGradedModule.shift (regularModule (PSTheta.toDGA k)) 3 ⟶
      DifferentialGradedModule.shift (psThetaVProj55 k) 3 where
  toFun :=
    { toFun := fun (x : (PSTheta.toDGA k).A) ↦
        ⟨psThetaIdem55 k * x, (mem_rightIdemSub k).mpr (by rw [← mul_assoc, psThetaIdem55_idem])⟩
      map_add' := fun _ _ ↦ Subtype.ext (mul_add _ _ _)
      map_smul' := fun r _ ↦ Subtype.ext (mul_smul_comm _ _ _) }
  map_smul x a :=
    Subtype.ext (mul_assoc (psThetaIdem55 k) (x : (PSTheta.toDGA k).A) (a : (PSTheta.toDGA k).A)).symm
  map_grading n x hx := by
    have h := SetLike.GradedMul.mul_mem (psThetaIdem55_deg0 k) hx
    rwa [zero_add] at h
  map_d := LinearMap.ext fun (x : (PSTheta.toDGA k).A) ↦ Subtype.ext (by
    change psThetaIdem55 k * ((3 : ℤ).negOnePow • (PSTheta.toDGA k).d x) =
      (3 : ℤ).negOnePow • (PSTheta.toDGA k).d (psThetaIdem55 k * x)
    rw [mul_smul_comm, psThetaIdem55_mul_d])

/-- `shift (psThetaVProj55 k) 3` is left-orthogonal to acyclic DG `C⟨θ⟩`-modules (retract of `T[3]`). -/
lemma leftOrthogonal_acyclic_shift_psThetaVProj55 :
    (acyclic' (PSTheta.toDGA k)).leftOrthogonal
      ((toHomotopyCategory (PSTheta.toDGA k)).obj (DifferentialGradedModule.shift (psThetaVProj55 k) 3)) := by
  let T := PSTheta.toDGA k
  have hri : psThetaVProj55Incl k ≫ psThetaVProj55Retr k = 𝟙 _ :=
    DifferentialGradedModule.Hom.ext (LinearMap.ext fun x ↦ Subtype.ext ((mem_rightIdemSub k).mp x.2))
  intro Y f hY
  have hreg := leftOrthogonal_acyclic_toHomotopyCategory_shift_regularModule T 3
    ((toHomotopyCategory T).map (psThetaVProj55Retr k) ≫ f) hY
  calc f = (toHomotopyCategory T).map (𝟙 _) ≫ f := by rw [CategoryTheory.Functor.map_id, Category.id_comp]
    _ = (toHomotopyCategory T).map (psThetaVProj55Incl k) ≫
          ((toHomotopyCategory T).map (psThetaVProj55Retr k) ≫ f) := by
        rw [← hri, CategoryTheory.Functor.map_comp, Category.assoc]
    _ = 0 := by rw [hreg, Limits.comp_zero]

/-- `Hom_{D(C⟨θ⟩)}(e_{(5,5)} C⟨θ⟩[3], Z_j⟦s⟧) = 0` for `s ≠ 3`. -/
lemma psThetaVProj55_hom_subsingleton_ne (j : ℕ) {s : ℤ} (hs : s ≠ 3) :
    Subsingleton ((toD k (PSTheta.toDGA k)).obj (DifferentialGradedModule.shift (psThetaVProj55 k) 3) ⟶
      ((toD k (PSTheta.toDGA k)).obj (psThetaGraphMod k j))⟦s⟧) := by
  let T := PSTheta.toDGA k
  let P := DifferentialGradedModule.shift (psThetaVProj55 k) 3
  let Z := psThetaGraphMod k j
  have hsh := toDerivedShiftIso k Z s
  refine ⟨fun a b ↦ ?_⟩
  suffices h0 : ∀ u : (toD k T).obj P ⟶ (toD k T).obj (DifferentialGradedModule.shift Z s), u = 0 from
    (cancel_mono hsh.inv).mp ((h0 (a ≫ hsh.inv)).trans (h0 (b ≫ hsh.inv)).symm)
  intro u
  obtain ⟨φ, rfl⟩ := exists_map_eq (leftOrthogonal_acyclic_shift_psThetaVProj55 k) u
  have hgen_mem : psThetaVProj55Gen k ∈ P.grading (-3) := by
    change psThetaIdem55 k ∈ T.grading (-3 + 3); simpa using psThetaIdem55_deg0 k
  have hφ_mem : φ.toFun (psThetaVProj55Gen k) ∈ Z.grading (-3 + s) := φ.map_grading (-3) _ hgen_mem
  have hφ_fix : φ.toFun (psThetaVProj55Gen k) =
      psCoeff55 k j (φ.toFun (psThetaVProj55Gen k)) • psGen55 k j := by
    let g55 : P.M := psThetaVProj55Gen k
    have heq : (letI := P.rmodule; op (psThetaIdem55 k) • g55) = g55 :=
      Subtype.ext (psThetaIdem55_idem k)
    have hsm := φ.map_smul g55 (psThetaIdem55 k)
    rw [heq] at hsm
    exact hsm.trans (psIdem55_act k j (φ.toFun g55))
  have hφ0 : φ.toFun (psThetaVProj55Gen k) = 0 := by
    have hmem0 : φ.toFun (psThetaVProj55Gen k) ∈ Z.grading 0 := by
      rw [hφ_fix]; exact Submodule.smul_mem _ _ (psGen55_mem k j)
    have hne : (-3 + s : ℤ) ≠ 0 := by omega
    have h1 := DirectSum.decompose_of_mem_same Z.grading hφ_mem
    have h2 := DirectSum.decompose_of_mem_ne Z.grading hmem0 hne.symm
    have h3 : (DirectSum.decompose Z.grading (φ.toFun (psThetaVProj55Gen k)) (-3 + s) : Z.M) = 0 :=
      DirectSum.decompose_of_mem_ne Z.grading hmem0 hne.symm
    rwa [h1] at h3
  have hφ_zero : φ = 0 := by
    refine DifferentialGradedModule.Hom.ext (LinearMap.ext fun z ↦ ?_)
    let g55 : P.M := psThetaVProj55Gen k
    have hz : z = (letI := P.rmodule; op z.1 • g55) :=
      Subtype.ext ((mem_rightIdemSub k).mp z.2).symm
    rw [hz, φ.map_smul, hφ0]
    letI := (DifferentialGradedModule.shift Z s).rmodule; exact smul_zero _
  rw [hφ_zero, Functor.map_zero]

/-- Explicit `k`-linear equivalence `Hom_{D(C⟨θ⟩)}(e_{(5,5)} C⟨θ⟩[3], Z_j[3]) ≃ₗ[k] k` given by
evaluating at `e_{(5,5)}` and extracting the `(5, 5)`-coordinate. -/
def psThetaVProj55EvalEquiv (j : ℕ) :
    ((toD k (PSTheta.toDGA k)).obj (DifferentialGradedModule.shift (psThetaVProj55 k) 3) ⟶
      (toD k (PSTheta.toDGA k)).obj (DifferentialGradedModule.shift (psThetaGraphMod k j) 3)) ≃ₗ[k] k := by
  let T := PSTheta.toDGA k
  let P := DifferentialGradedModule.shift (psThetaVProj55 k) 3
  let Z := psThetaGraphMod k j
  let Z3 := DifferentialGradedModule.shift Z 3
  let mkHom : k →ₗ[k] (P ⟶ Z3) :=
    { toFun := fun c ↦
        { toFun :=
            { toFun := fun z ↦ letI := Z.rmodule; let v : Z.M := c • psGen55 k j; op z.1 • v
              map_add' := fun z₁ z₂ ↦ by
                let := Z.rmodule; let v : Z.M := c • psGen55 k j
                change op (z₁.1 + z₂.1) • v = op z₁.1 • v + op z₂.1 • v
                rw [MulOpposite.op_add, add_smul]
              map_smul' := fun r z ↦ by
                let := Z.rmodule; let := Z.isScalarTower; let v : Z.M := c • psGen55 k j
                change op (r • z.1) • v = r • (op z.1 • v)
                rw [MulOpposite.op_smul, smul_assoc] }
          map_smul := fun z t ↦ by
            let := Z.rmodule; let v : Z.M := c • psGen55 k j
            change op (z.1 * t) • v = op t • (op z.1 • v); rw [MulOpposite.op_mul, mul_smul]
          map_grading := fun n z hz ↦ by
            have h := Z.smul_mem 0 (n + 3) (c • psGen55 k j) z.1 (Submodule.smul_mem _ c (psGen55_mem k j)) hz
            rwa [zero_add] at h
          map_d := LinearMap.ext fun z ↦ by
            let := Z.rmodule; let v : Z.M := c • psGen55 k j
            change op ((3 : ℤ).negOnePow • T.d z.1) • v = (3 : ℤ).negOnePow • Z.d (op z.1 • v)
            rw [show Z.d (op z.1 • v) = 0 from psGraphMod_d_eq_zero k j (op z.1 • v), smul_zero]
            suffices hdz : ∀ t : T.A, op (T.d t) • v = 0 by
              rw [MulOpposite.op_smul, smul_assoc, hdz, smul_zero]
            intro t
            induction t using DirectSum.Decomposition.inductionOn T.grading with
            | zero => rw [map_zero, MulOpposite.op_zero, zero_smul]
            | add a b ha hb => rw [map_add, MulOpposite.op_add, add_smul, ha, hb, add_zero]
            | @homogeneous m t =>
              have hl := Z.leibniz 0 m v t.1 (Submodule.smul_mem _ c (psGen55_mem k j)) t.2
              rw [show Z.d (op t.1 • v) = 0 from psGraphMod_d_eq_zero k j (op t.1 • v),
                show Z.d v = 0 from psGraphMod_d_eq_zero k j v, smul_zero, zero_add,
                Int.negOnePow_zero, Units.val_one, one_zsmul] at hl
              exact hl.symm }
      map_add' := fun c₁ c₂ ↦ DifferentialGradedModule.Hom.ext (LinearMap.ext fun z ↦ by
        let := Z.rmodule; let g : Z.M := psGen55 k j
        change op z.1 • ((c₁ + c₂) • g) = op z.1 • (c₁ • g) + op z.1 • (c₂ • g); rw [add_smul, smul_add])
      map_smul' := fun r c ↦ DifferentialGradedModule.Hom.ext (LinearMap.ext fun z ↦ by
        let := Z.rmodule; let := Z.isScalarTower; let g : Z.M := psGen55 k j
        change (let v : Z.M := (r • c) • g; op z.1 • v) =
          (RingHom.id k) r • (let v : Z.M := c • g; op z.1 • v)
        dsimp only [RingHom.id_apply]
        rw [smul_eq_mul, mul_smul]
        have hr1 : r • (c • g) = op (r • (1 : T.A)) • (c • g) := by
          rw [MulOpposite.op_smul, smul_assoc, MulOpposite.op_one, one_smul]
        rw [hr1, ← mul_smul, ← MulOpposite.op_mul, smul_mul_assoc, one_mul, MulOpposite.op_smul, smul_assoc]) }
  let fwd : k →ₗ[k] ((toD k T).obj P ⟶ (toD k T).obj Z3) :=
    { toFun := fun c ↦ (toD k T).map (mkHom c)
      map_add' := fun c₁ c₂ ↦ by rw [map_add, Functor.map_add]
      map_smul' := fun r c ↦ by rw [map_smul, Functor.map_smul]; rfl }
  have hbij : Function.Bijective fwd := by
    constructor
    · intro c₁ c₂ hc
      have h0 : (toD k T).map (mkHom (c₁ - c₂)) = 0 := by
        rw [map_sub, Functor.map_sub, sub_eq_zero]; exact hc
      obtain ⟨H⟩ := homotopic_of_map_eq (leftOrthogonal_acyclic_shift_psThetaVProj55 k)
        (h0.trans (Functor.map_zero _ _ _).symm)
      have hH := H.homotopy_eq (psThetaVProj55Gen k)
      have hgen_mem : psThetaVProj55Gen k ∈ P.grading (-3) := by
        change psThetaIdem55 k ∈ T.grading (-3 + 3); simpa using psThetaIdem55_deg0 k
      have hH_mem := H.map_grading (-3) (psThetaVProj55Gen k) hgen_mem
      have hbot : Z3.grading (-3 - 1) = ⊥ := by
        change (psGraphMod k j).grading (-3 - 1 + 3) = ⊥
        exact psGraphMod_grading_eq_bot k j (Or.inl (by omega))
      rw [hbot, Submodule.mem_bot] at hH_mem
      have hdgen : P.d (psThetaVProj55Gen k) = 0 := Subtype.ext (by
        change (3 : ℤ).negOnePow • T.d (psThetaIdem55 k) = 0; rw [psThetaIdem55_d, smul_zero])
      rw [hdgen, hH_mem, map_zero, map_zero, add_zero,
        show (0 : P ⟶ Z3).toFun (psThetaVProj55Gen k) = 0 from rfl, sub_zero] at hH
      have hval : (mkHom (c₁ - c₂)).toFun (psThetaVProj55Gen k) = (c₁ - c₂) • psGen55 k j := by
        let := Z.rmodule; let v : Z.M := (c₁ - c₂) • psGen55 k j
        change op (psThetaIdem55 k) • v = (c₁ - c₂) • psGen55 k j
        rw [show op (psThetaIdem55 k) • v = psCoeff55 k j v • psGen55 k j from psIdem55_act k j v,
          show psCoeff55 k j v = (c₁ - c₂) * psCoeff55 k j (psGen55 k j) from (psCoeff55 k j).map_smul (c₁ - c₂) _,
          psCoeff55_gen55, mul_one]
      rw [hval] at hH
      have hc0 := congrArg (psCoeff55 k j) hH
      rw [map_smul, psCoeff55_gen55, smul_eq_mul, mul_one,
        show psCoeff55 k j (0 : Z3.M) = 0 from (psCoeff55 k j).map_zero] at hc0
      exact sub_eq_zero.mp hc0
    · intro u
      obtain ⟨φ, rfl⟩ := exists_map_eq (leftOrthogonal_acyclic_shift_psThetaVProj55 k) u
      refine ⟨psCoeff55 k j (φ.toFun (psThetaVProj55Gen k)), congrArg (toD k T).map ?_⟩
      refine DifferentialGradedModule.Hom.ext (LinearMap.ext fun z ↦ ?_)
      let g55 : P.M := psThetaVProj55Gen k
      have hz : z = (letI := P.rmodule; op z.1 • g55) :=
        Subtype.ext ((mem_rightIdemSub k).mp z.2).symm
      have heq : (letI := P.rmodule; op (psThetaIdem55 k) • g55) = g55 :=
        Subtype.ext (psThetaIdem55_idem k)
      have hfix : φ.toFun g55 = psCoeff55 k j (φ.toFun g55) • psGen55 k j := by
        have hsm := φ.map_smul g55 (psThetaIdem55 k)
        rw [heq] at hsm; exact hsm.trans (psIdem55_act k j (φ.toFun g55))
      conv_rhs => rw [hz, φ.map_smul, hfix]
      rfl
  exact (LinearEquiv.ofBijective fwd hbij).symm

/-- The degree-`-3` arrow `θ` in `C⟨θ⟩`. -/
def psThetaArrow : (PSTheta.toDGA k).A :=
  ⟨0, ⟨p1EtaEta k, p1EtaEta_mem k⟩⟩

lemma psThetaArrow_mem_grading : psThetaArrow k ∈ (PSTheta.toDGA k).grading (-3) :=
  ⟨zero_mem _, by rw [show (-3 : ℤ) + 1 = -2 by omega]; exact p1EtaEta_mem_grading k⟩

lemma psThetaArrow_d : (PSTheta.toDGA k).d (psThetaArrow k) =
    ⟨omegaEmb k ⟨p1EtaEta k, p1EtaEta_mem k⟩, 0⟩ :=
  PSTheta.ext_val (by
    change PSAlg.diff k 0 + omegaEmb k (psThetaArrow k).t = omegaEmb k _
    rw [map_zero, zero_add]; rfl)
    (by
      change -(aaProj k true true ((p1AA k).d (p1EtaEta k))) = 0
      rw [p1EtaEta, aaProj_tt_d_etaEta, neg_zero])

lemma p1EtaEta_idem_left :
    aaOf k ((p1PinFD k).idem ((4 : Fin 8) : Fin (p1PinFD k).numVertices) ⊗ₜ[k]
        (p1PinFD k).idem ((4 : Fin 8) : Fin (p1PinFD k).numVertices)) * p1EtaEta k =
      p1EtaEta k := by
  let e4 : (p1PinFD k).toDGA.A := (p1PinFD k).idem ((4 : Fin 8) : Fin (p1PinFD k).numVertices)
  have h1 := gradedTensor_tmul_mul_tmul k e4
    ⟨e4, (p1PinFD k).idem_deg0 ((4 : Fin 8) : Fin (p1PinFD k).numVertices)⟩
    ⟨p1Eta k, p1Eta_mem_grading k⟩ (p1Eta k)
  dsimp only [e4] at h1
  rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul, p1Eta_idem_left] at h1
  exact h1

lemma p1EtaEta_idem_right :
    p1EtaEta k * aaOf k ((p1PinFD k).idem ((5 : Fin 8) : Fin (p1PinFD k).numVertices) ⊗ₜ[k]
        (p1PinFD k).idem ((5 : Fin 8) : Fin (p1PinFD k).numVertices)) =
      p1EtaEta k := by
  let e5 : (p1PinFD k).toDGA.A := (p1PinFD k).idem ((5 : Fin 8) : Fin (p1PinFD k).numVertices)
  have h1 := gradedTensor_tmul_mul_tmul k (p1Eta k)
    ⟨p1Eta k, p1Eta_mem_grading k⟩
    ⟨e5, (p1PinFD k).idem_deg0 ((5 : Fin 8) : Fin (p1PinFD k).numVertices)⟩ e5
  dsimp only [e5] at h1
  rw [mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul, p1Eta_idem_right] at h1
  exact h1

/-- The inclusion `e_{(5,5)} C⟨θ⟩[3] ⟶ Y_i ⊗_C C⟨θ⟩` sending `z ↦ psGen44 ⊗ (θ * z)`. -/
def psThetaTriangleIncl (i : ℕ) :
    DifferentialGradedModule.shift (psThetaVProj55 k) 3 ⟶
      tensorObj (Bimodule.regular (psThetaIncl k)) (psGraphMod k i) where
  toFun :=
    { toFun := fun z ↦ (tensorPure (Bimodule.regular (psThetaIncl k)) (psGraphMod k i)).toLinearMap
        (psGen44 k i) (psThetaArrow k * z.1)
      map_add' := fun z₁ z₂ ↦ by
        let g : (PSTheta.toDGA k).A →ₗ[k] _ := (tensorPure (Bimodule.regular (psThetaIncl k)) (psGraphMod k i)).toLinearMap (psGen44 k i)
        exact (congrArg g (mul_add _ _ _)).trans (map_add g _ _)
      map_smul' := fun r z ↦ by
        let g : (PSTheta.toDGA k).A →ₗ[k] _ := (tensorPure (Bimodule.regular (psThetaIncl k)) (psGraphMod k i)).toLinearMap (psGen44 k i)
        exact (congrArg g (mul_smul_comm _ _ _)).trans (map_smul g r _) }
  map_smul z t := by
    let N := Bimodule.regular (psThetaIncl k)
    let Y := psGraphMod k i
    change (tensorPure N Y).toLinearMap (psGen44 k i) ((psThetaArrow k * (z.1 * t) : (PSTheta.toDGA k).A)) = _
    rw [show psThetaArrow k * (z.1 * t) = (psThetaArrow k * z.1) * t from (mul_assoc _ _ _).symm]
    exact (tensorPure N Y).map_right (psGen44 k i) (psThetaArrow k * z.1) t
  map_grading n z hz := by
    have hθz : psThetaArrow k * z.1 ∈ (PSTheta.toDGA k).grading n := by
      have h := SetLike.GradedMul.mul_mem (psThetaArrow_mem_grading k) hz
      rwa [show (-3 : ℤ) + (n + 3) = n by omega] at h
    have h := (tensorPure (Bimodule.regular (psThetaIncl k)) (psGraphMod k i)).map_grading 0 n
      ⟨psGen44 k i, psGen44_mem k i⟩ ⟨psThetaArrow k * z.1, hθz⟩
    rwa [zero_add] at h
  map_d := LinearMap.ext fun z ↦ by
    let T := PSTheta.toDGA k
    let C := (puncturedSquareFD k).toDGA
    let N := Bimodule.regular (psThetaIncl k)
    let Y := psGraphMod k i
    change (tensorPure N Y).toLinearMap (psGen44 k i) (psThetaArrow k * ((3 : ℤ).negOnePow • T.d z.1)) =
      (tensorObj N Y).d ((tensorPure N Y).toLinearMap (psGen44 k i) (psThetaArrow k * z.1))
    rw [(tensorPure N Y).map_d 0 ⟨psGen44 k i, psGen44_mem k i⟩ (psThetaArrow k * z.1)]
    change _ = (tensorPure N Y).toLinearMap (Y.d (psGen44 k i)) _ +
      ((0 : ℤ).negOnePow : ℤ) • (tensorPure N Y).toLinearMap (psGen44 k i) (T.d (psThetaArrow k * z.1))
    rw [show Y.d (psGen44 k i) = 0 from psGraphMod_d_eq_zero k i (psGen44 k i)]
    have hp0 : (tensorPure N Y).toLinearMap (0 : Y.M) (psThetaArrow k * z.1) = 0 :=
      congrArg (fun g : T.A →ₗ[k] _ ↦ g _) (map_zero _)
    rw [hp0, zero_add, Int.negOnePow_zero, Units.val_one, one_zsmul]
    have hdz : ∀ t : T.A, (tensorPure N Y).toLinearMap (psGen44 k i) (T.d (psThetaArrow k * t)) =
        (tensorPure N Y).toLinearMap (psGen44 k i) (psThetaArrow k * ((3 : ℤ).negOnePow • T.d t)) := by
      let gT : T.A →ₗ[k] (tensorObj N Y).M := (tensorPure N Y).toLinearMap (psGen44 k i)
      intro t
      induction t using DirectSum.Decomposition.inductionOn T.grading with
      | zero =>
        change gT (T.d (psThetaArrow k * 0)) = gT (psThetaArrow k * ((3 : ℤ).negOnePow • T.d 0))
        rw [mul_zero, map_zero T.d, smul_zero, mul_zero]
      | add a b ha hb =>
        change gT (T.d (psThetaArrow k * (a + b))) = gT (psThetaArrow k * ((3 : ℤ).negOnePow • T.d (a + b)))
        rw [mul_add, map_add T.d, map_add gT, map_add T.d, smul_add, mul_add, map_add gT]
        exact congrArg₂ (· + ·) ha hb
      | @homogeneous m t =>
        change gT (T.d (psThetaArrow k * t.1)) = gT (psThetaArrow k * ((3 : ℤ).negOnePow • T.d t.1))
        rw [T.leibniz (-3) m (psThetaArrow k) t.1 (psThetaArrow_mem_grading k) t.2, map_add gT]
        have hkill : (tensorPure N Y).toLinearMap (psGen44 k i) (T.d (psThetaArrow k) * t.1) = 0 := by
          rw [psThetaArrow_d]
          let ω := omegaEmb k ⟨p1EtaEta k, p1EtaEta_mem k⟩
          have hω_mem : ω ∈ C.grading (-2) := omegaEmb_mem_grading k (p1EtaEta_mem_grading k)
          have hact : ((show T.grading (m + -2) from (N.leftAction.val.action (-2) ⟨ω, hω_mem⟩).v m (m + -2)
              (by omega) t) : T.A) = ⟨ω, 0⟩ * t.1 :=
            regularBimoduleStructure_action (psThetaIncl k) (-2) m ⟨ω, hω_mem⟩ t
          have hbal := (tensorPure N Y).balance 0 m (-2) ⟨psGen44 k i, psGen44_mem k i⟩ t ⟨ω, hω_mem⟩
          rw [hact] at hbal
          rw [← hbal, psGraphMod_act_eq_zero_of_d0 k i ω rfl]
          exact congrArg (fun g : T.A →ₗ[k] _ ↦ g _) (map_zero _)
        rw [show gT (T.d (psThetaArrow k) * t.1) = 0 from hkill, zero_add,
          show ((-3 : ℤ).negOnePow : ℤ) = -1 by decide,
          show ((3 : ℤ).negOnePow) = -1 by decide, neg_one_zsmul, Units.neg_smul, one_smul, mul_neg]
    exact (hdz z.1).symm

/-- Balanced bilinear map for `psThetaTriangleProj`. -/
def psThetaTriangleProjBil (i : ℕ) :
    BalancedBilinearMap (psGraphMod k i) (Bimodule.regular (psThetaIncl k)) (psThetaGraphMod k i) where
  toLinearMap :=
    { toFun := fun x ↦
        let x' : (psThetaGraphMod k i).M := x
        { toFun := fun (w : (PSTheta.toDGA k).A) ↦ letI := (psThetaGraphMod k i).rmodule; op w • x'
          map_add' := fun (w₁ w₂ : (PSTheta.toDGA k).A) ↦ by
            letI := (psThetaGraphMod k i).rmodule
            change op (w₁ + w₂) • x' = op w₁ • x' + op w₂ • x'
            rw [MulOpposite.op_add, add_smul]
          map_smul' := fun r (w : (PSTheta.toDGA k).A) ↦ by
            letI := (psThetaGraphMod k i).rmodule; letI := (psThetaGraphMod k i).isScalarTower
            change op (r • w) • x' = r • (op w • x')
            rw [MulOpposite.op_smul, smul_assoc] }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun (w : (PSTheta.toDGA k).A) ↦ by
        letI := (psThetaGraphMod k i).rmodule
        let x₁' : (psThetaGraphMod k i).M := x₁; let x₂' : (psThetaGraphMod k i).M := x₂
        exact smul_add (op w) x₁' x₂'
      map_smul' := fun r x ↦ LinearMap.ext fun (w : (PSTheta.toDGA k).A) ↦ by
        let := (psThetaGraphMod k i).rmodule; let := (psThetaGraphMod k i).isScalarTower
        let x' : (psThetaGraphMod k i).M := x
        change op w • (r • x') = r • (op w • x')
        have hr1 : r • x' = op (r • (1 : (PSTheta.toDGA k).A)) • x' := by
          rw [MulOpposite.op_smul, smul_assoc, MulOpposite.op_one, one_smul]
        rw [hr1, ← mul_smul, ← MulOpposite.op_mul, smul_mul_assoc, one_mul, MulOpposite.op_smul, smul_assoc] }
  map_right x (w : (PSTheta.toDGA k).A) t := by
    letI := (psThetaGraphMod k i).rmodule; let x' : (psThetaGraphMod k i).M := x
    change op (w * t) • x' = op t • (op w • x'); rw [MulOpposite.op_mul, mul_smul]
  balance p q m x w a := by
    letI := (psThetaGraphMod k i).rmodule; let x' : (psThetaGraphMod k i).M := x.1
    let w' : (PSTheta.toDGA k).A := w.1
    have hact := regularBimoduleStructure_action (psThetaIncl k) m q a w
    refine Eq.trans ?_ (congrArg (fun u : (PSTheta.toDGA k).A ↦ op u • x') hact.symm)
    change op w' • (op ((psThetaIncl k).toAlgebraHom a.1) • x') = op ((psThetaIncl k).toAlgebraHom a.1 * w') • x'
    rw [← mul_smul, ← MulOpposite.op_mul]
  map_grading p q x (w : (PSTheta.toDGA k).grading q) := (psThetaGraphMod k i).smul_mem p q x.1 w.1 x.2 w.2
  map_d p x (w : (PSTheta.toDGA k).A) := by
    let Z := psThetaGraphMod k i
    letI := Z.rmodule; let x' : Z.M := x.1
    change Z.d (op w • x') = op w • Z.d x' + (p.negOnePow : ℤ) • (op ((PSTheta.toDGA k).d w) • x')
    induction w using DirectSum.Decomposition.inductionOn (PSTheta.toDGA k).grading with
    | zero =>
      rw [MulOpposite.op_zero, zero_smul, zero_smul, map_zero Z.d, map_zero (PSTheta.toDGA k).d,
        MulOpposite.op_zero, zero_smul, smul_zero, add_zero]
    | add w₁ w₂ h₁ h₂ =>
      rw [MulOpposite.op_add, add_smul, map_add Z.d, h₁, h₂, add_smul,
        map_add (PSTheta.toDGA k).d, MulOpposite.op_add, add_smul, smul_add]; abel
    | @homogeneous q w => exact Z.leibniz p q x' w.1 x.2 w.2

/-- The multiplication surjection `Y_i ⊗_C C⟨θ⟩ ⟶ Z_i` sending `x ⊗ w ↦ op w • x`. -/
def psThetaTriangleProj (i : ℕ) :
    tensorObj (Bimodule.regular (psThetaIncl k)) (psGraphMod k i) ⟶ psThetaGraphMod k i :=
  Classical.choose ((tensorDGFunctor (Bimodule.regular (psThetaIncl k))).universal
    (psGraphMod k i) (psThetaGraphMod k i) (psThetaTriangleProjBil k i))

lemma psThetaTriangleProj_pure (i : ℕ) (x : (psGraphMod k i).M) (w : (PSTheta.toDGA k).A) :
    (psThetaTriangleProj k i).toFun
      ((tensorPure (Bimodule.regular (psThetaIncl k)) (psGraphMod k i)).toLinearMap x w) =
      (letI := (psThetaGraphMod k i).rmodule; let x' : (psThetaGraphMod k i).M := x; op w • x') :=
  (Classical.choose_spec ((tensorDGFunctor (Bimodule.regular (psThetaIncl k))).universal
    (psGraphMod k i) (psThetaGraphMod k i) (psThetaTriangleProjBil k i))).1 x w

lemma jhLeftActionTotal_map {A : DifferentialGradedAlgebra.{0, 0} k}
    {M N : Bimodule A (degreeZero k k)} (f : M ⟶ N) (a : A.A) (x : M.rightModule.M) :
    f.rightHom.toFun (leftActionTotal A (degreeZero k k) M.rightModule M.leftAction.val a x) =
      leftActionTotal A (degreeZero k k) N.rightModule N.leftAction.val a (f.rightHom.toFun x) := by
  letI := M.rightModule.decomposition
  induction a using DirectSum.Decomposition.inductionOn A.grading with
  | zero =>
    rw [show leftActionTotal A (degreeZero k k) M.rightModule M.leftAction.val 0 x = 0 from
      congrArg (fun g : M.rightModule.M →ₗ[k] _ ↦ g x) (map_zero _),
      map_zero,
      show leftActionTotal A (degreeZero k k) N.rightModule N.leftAction.val 0 (f.rightHom.toFun x) = 0 from
      congrArg (fun g : N.rightModule.M →ₗ[k] _ ↦ g _) (map_zero _)]
  | add a₁ a₂ h₁ h₂ =>
    rw [show leftActionTotal A (degreeZero k k) M.rightModule M.leftAction.val (a₁ + a₂) x =
        leftActionTotal A (degreeZero k k) M.rightModule M.leftAction.val a₁ x +
        leftActionTotal A (degreeZero k k) M.rightModule M.leftAction.val a₂ x from
      congrArg (fun g : M.rightModule.M →ₗ[k] _ ↦ g x) (map_add _ a₁ a₂),
      map_add, h₁, h₂,
      show leftActionTotal A (degreeZero k k) N.rightModule N.leftAction.val (a₁ + a₂) (f.rightHom.toFun x) =
        leftActionTotal A (degreeZero k k) N.rightModule N.leftAction.val a₁ (f.rightHom.toFun x) +
        leftActionTotal A (degreeZero k k) N.rightModule N.leftAction.val a₂ (f.rightHom.toFun x) from
      congrArg (fun g : N.rightModule.M →ₗ[k] _ ↦ g _) (map_add _ a₁ a₂)]
  | @homogeneous n a =>
    induction x using DirectSum.Decomposition.inductionOn M.rightModule.grading with
    | zero => simp [map_zero]
    | add x₁ x₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | @homogeneous p x =>
      rw [leftActionTotal_apply A (degreeZero k k) M.rightModule M.leftAction.val n a,
        totalizeCochain_apply_of_eq (degreeZero k k) M.rightModule n p (p + n) rfl (M.leftAction.val.action n a) x,
        leftActionTotal_apply A (degreeZero k k) N.rightModule N.leftAction.val n a,
        totalizeCochain_apply_of_eq (degreeZero k k) N.rightModule n p (p + n) rfl (N.leftAction.val.action n a)
          ⟨f.rightHom.toFun x.1, f.rightHom.map_grading p x.1 x.2⟩]
      exact f.map_left n p a x

set_option maxHeartbeats 800000 in
/-- Exactness of `0 → e_{(5,5)} C⟨θ⟩[3] → Y_i ⊗_C C⟨θ⟩ → Z_i → 0` yields a distinguished triangle in `D(C⟨θ⟩)`. -/
lemma exists_psTheta_distTriang (i : ℕ) :
    ∃ δ : (toD k (PSTheta.toDGA k)).obj (psThetaGraphMod k i) ⟶
        ((toD k (PSTheta.toDGA k)).obj (DifferentialGradedModule.shift (psThetaVProj55 k) 3))⟦(1 : ℤ)⟧,
      Triangle.mk ((toD k (PSTheta.toDGA k)).map (psThetaTriangleIncl k i))
        ((toD k (PSTheta.toDGA k)).map (psThetaTriangleProj k i)) δ ∈
        distTriang (derivedCategory' (PSTheta.toDGA k)) := by
  let T := PSTheta.toDGA k
  let C := (puncturedSquareFD k).toDGA
  let D := (p1DiagFD k).toDGA.tensorProduct (p1DiagFD k).toDGA
  let N := Bimodule.regular (psThetaIncl k)
  let Y := psGraphMod k i
  let Z := psThetaGraphMod k i
  let P := DifferentialGradedModule.shift (psThetaVProj55 k) 3
  let ι := psThetaTriangleIncl k i
  let π := psThetaTriangleProj k i
  have hπι : ι ≫ π = 0 := DifferentialGradedModule.Hom.ext (LinearMap.ext fun z ↦ by
    dsimp only [CategoryStruct.comp, ι, π, N, Y]
    change (psThetaTriangleProj k i).toFun ((tensorPure (Bimodule.regular (psThetaIncl k)) (psGraphMod k i)).toLinearMap
      (psGen44 k i) (psThetaArrow k * z.1)) = 0
    refine (psThetaTriangleProj_pure k i (psGen44 k i) (psThetaArrow k * z.1)).trans ?_
    exact psGraphMod_act_eq_zero_of_d0 k i (psThetaArrow k * z.1).c (by simp [psThetaArrow]) (psGen44 k i))
  -- Graded splitting: σ(y) = y ⊗ 1, ρ constructed via `exists_liftTensorGradedBil`.
  let oneT : N.rightModule.M := (1 : T.A)
  let σ : Z.M →ₗ[k] (tensorObj N Y).M := (tensorPure N Y).toLinearMap.flip oneT
  have hπσ : ∀ y : Z.M, π.toFun (σ y) = y := fun y ↦ by
    change (psThetaTriangleProj k i).toFun ((tensorPure (Bimodule.regular (psThetaIncl k)) (psGraphMod k i)).toLinearMap y (1 : T.A)) = y
    refine (psThetaTriangleProj_pure k i y (1 : T.A)).trans ?_
    let := Z.rmodule; let y' : Z.M := y
    change op (1 : T.A) • y' = y'; rw [MulOpposite.op_one, one_smul]
  have hσ_gr : ∀ n y, y ∈ Z.grading n → σ y ∈ (tensorObj N Y).grading n := fun n y hy ↦ by
    have h1T : oneT ∈ N.rightModule.grading 0 := (SetLike.GradedOne.one_mem : (1 : T.A) ∈ T.grading 0)
    have h := (tensorPure N Y).map_grading n 0 ⟨y, hy⟩ ⟨oneT, h1T⟩
    rwa [add_zero] at h
  let e44C : C.A := (puncturedSquareFD k).idem (finProdFinEquiv ((4 : Fin 8), (4 : Fin 8)) : Fin 64)
  let e55D : D.A := ((p1DiagFD k).tensorFD (p1DiagFD k)).idem (finProdFinEquiv ((5 : Fin 8), (5 : Fin 8)) : Fin 64)
  let eQ : (psThetaFreeBim k).rightModule.M ≃ₗ[k] (psThetaQuotBim k).rightModule.M :=
    LinearEquiv.ofBijective (psThetaQuotMap k).rightHom.toFun (psThetaQuotMap_bijective k)
  have heQ_symm_gr : ∀ (q : ℤ) (t : (psThetaQuotBim k).rightModule.M),
      t ∈ (psThetaQuotBim k).rightModule.grading q →
      eQ.symm t ∈ (psThetaFreeBim k).rightModule.grading q := by
    intro q t ht
    classical
    let u := eQ.symm t
    letI := (psThetaFreeBim k).rightModule.decomposition
    have hcomp : ∀ m : ℤ, m ≠ q → (DirectSum.decompose (psThetaFreeBim k).rightModule.grading u m : _) = 0 := by
      intro m hmq
      apply Subtype.ext; apply eQ.injective; rw [Submodule.coe_zero, map_zero]
      have hfu : eQ u = t := eQ.apply_symm_apply t
      have h1 : ∀ r : ℤ, (DirectSum.decompose (psThetaQuotBim k).rightModule.grading (eQ u) r : _) =
          if r = q then t else 0 := by
        intro r; rw [hfu]
        split_ifs with hr
        · subst hr; exact DirectSum.decompose_of_mem_same _ ht
        · exact DirectSum.decompose_of_mem_ne _ ht (Ne.symm hr)
      have h2 : (DirectSum.decompose (psThetaQuotBim k).rightModule.grading (eQ u) m : _) =
          eQ (DirectSum.decompose (psThetaFreeBim k).rightModule.grading u m) := by
        have hdecomp : eQ u = ∑ r ∈ (DirectSum.decompose (psThetaFreeBim k).rightModule.grading u).support,
            eQ (DirectSum.decompose (psThetaFreeBim k).rightModule.grading u r) := by
          conv_lhs => rw [← DirectSum.sum_support_decompose (psThetaFreeBim k).rightModule.grading u]
          exact map_sum eQ _ _
        have hsum_eq : ∀ s : Finset ℤ,
            (DirectSum.decompose (psThetaQuotBim k).rightModule.grading
              (∑ r ∈ s, eQ (DirectSum.decompose (psThetaFreeBim k).rightModule.grading u r)) m :
                (psThetaQuotBim k).rightModule.M) =
            ∑ r ∈ s, (DirectSum.decompose (psThetaQuotBim k).rightModule.grading
              (eQ (DirectSum.decompose (psThetaFreeBim k).rightModule.grading u r)) m :
                (psThetaQuotBim k).rightModule.M) := by
          intro s; induction s using Finset.induction_on with
          | empty => simp
          | insert a s has ih =>
            rw [Finset.sum_insert has, Finset.sum_insert has]
            have hadd := congrArg (fun f ↦ (f m : (psThetaQuotBim k).rightModule.M))
              ((DirectSum.decomposeAddEquiv (psThetaQuotBim k).rightModule.grading).map_add
                (eQ (DirectSum.decompose (psThetaFreeBim k).rightModule.grading u a))
                (∑ r ∈ s, eQ (DirectSum.decompose (psThetaFreeBim k).rightModule.grading u r)))
            exact hadd.trans (congrArg (fun t ↦ (DirectSum.decompose (psThetaQuotBim k).rightModule.grading
              (eQ (DirectSum.decompose (psThetaFreeBim k).rightModule.grading u a)) m :
                (psThetaQuotBim k).rightModule.M) + t) ih)
        rw [hdecomp, hsum_eq]
        by_cases hm : m ∈ (DirectSum.decompose (psThetaFreeBim k).rightModule.grading u).support
        · rw [Finset.sum_eq_single m]
          · exact DirectSum.decompose_of_mem_same _ ((psThetaQuotMap k).rightHom.map_grading m _
              (DirectSum.decompose _ u m).2)
          · intro r _ hrm
            exact DirectSum.decompose_of_mem_ne _
              ((psThetaQuotMap k).rightHom.map_grading r _ (DirectSum.decompose _ u r).2) hrm
          · intro h; exact absurd hm h
        · rw [DFinsupp.notMem_support_iff] at hm
          rw [Finset.sum_eq_zero]
          · simp [hm]
          · intro r hr
            have hrm : r ≠ m := fun h ↦ by rw [h] at hr; exact DFinsupp.mem_support_iff.mp hr hm
            exact DirectSum.decompose_of_mem_ne _
              ((psThetaQuotMap k).rightHom.map_grading r _ (DirectSum.decompose _ u r).2) hrm
      rw [← h2, h1 m, if_neg hmq]
    change u ∈ (psThetaFreeBim k).rightModule.grading q
    rw [← DirectSum.sum_support_decompose (psThetaFreeBim k).rightModule.grading u]
    refine Submodule.sum_mem _ fun m _ ↦ ?_
    by_cases hm : m = q
    · subst hm; exact (DirectSum.decompose _ u m).2
    · rw [hcomp m hm]; exact zero_mem _
  have he55D_incl : (psThetaIncl k).toAlgebraHom ((psInclD k).toAlgebraHom e55D) = psThetaIdem55 k := by
    have h := finProdFinEquiv.symm_apply_apply ((5 : Fin 8), (5 : Fin 8))
    refine PSTheta.ext_val (x := (psThetaIncl k).toAlgebraHom ((psInclD k).toAlgebraHom e55D))
      (y := psThetaIdem55 k) ?_ rfl
    refine PSAlg.ext_val (x := (psInclD k).toAlgebraHom e55D) (y := (psThetaIdem55 k).c) ?_ rfl rfl rfl rfl
    change (DifferentialGradedAlgebra.tensorHomPair (p1ForgetHom k) (p1ForgetHom k)).toAlgebraHom
      (GradedTensorProduct.of k _ _
        ((p1DiagFD k).idem (finProdFinEquiv.symm (finProdFinEquiv ((5 : Fin 8), (5 : Fin 8)))).1 ⊗ₜ[k]
         (p1DiagFD k).idem (finProdFinEquiv.symm (finProdFinEquiv ((5 : Fin 8), (5 : Fin 8)))).2)) =
      aaOf k ((p1PinFD k).idem (5 : Fin 8) ⊗ₜ[k] (p1PinFD k).idem (5 : Fin 8))
    rw [h, DifferentialGradedAlgebra.tensorHomPair_tmul]
    change aaOf k ((p1ForgetHom k).toAlgebraHom ((p1DiagFD k).idem (5 : Fin 8)) ⊗ₜ[k]
      (p1ForgetHom k).toAlgebraHom ((p1DiagFD k).idem (5 : Fin 8))) = _
    rw [show (p1ForgetHom k).toAlgebraHom ((p1DiagFD k).idem (5 : Fin 8)) = (p1PinFD k).idem (5 : Fin 8)
      from p1ForgetAlgHom_idem k 5]
  let e55DtoP : rightIdemSub k e55D →ₗ[k] P.M :=
    { toFun := fun v ↦ ⟨(psThetaIncl k).toAlgebraHom ((psInclD k).toAlgebraHom v.1),
        (mem_rightIdemSub k).mpr (by
          have h1 : psThetaIdem55 k * (psThetaIncl k).toAlgebraHom ((psInclD k).toAlgebraHom v.1) =
              (psThetaIncl k).toAlgebraHom ((psInclD k).toAlgebraHom (e55D * v.1)) := by
            rw [← he55D_incl, ← map_mul (psThetaIncl k).toAlgebraHom]
            exact congrArg (psThetaIncl k).toAlgebraHom (map_mul (psInclD k).toAlgebraHom e55D v.1).symm
          exact h1.trans (congrArg (fun d ↦ (psThetaIncl k).toAlgebraHom ((psInclD k).toAlgebraHom d)) ((mem_rightIdemSub k).mp v.2)))⟩
      map_add' := fun v₁ v₂ ↦ Subtype.ext (by
        let fD : D.A →ₗ[k] C.A := (psInclD k).toAlgebraHom.toLinearMap
        let fT : C.A →ₗ[k] T.A := (psThetaIncl k).toAlgebraHom.toLinearMap
        change fT (fD (v₁.1 + v₂.1)) = fT (fD v₁.1) + fT (fD v₂.1)
        rw [map_add fD, map_add fT])
      map_smul' := fun r v ↦ Subtype.ext (by
        let fD : D.A →ₗ[k] C.A := (psInclD k).toAlgebraHom.toLinearMap
        let fT : C.A →ₗ[k] T.A := (psThetaIncl k).toAlgebraHom.toLinearMap
        change fT (fD (r • v.1)) = r • fT (fD v.1)
        rw [map_smul fD, map_smul fT]) }
  let pairToP (x : Y.M) : (psThetaFreeBim k).rightModule.M →ₗ[k] P.M :=
    TensorProduct.lift
      { toFun := fun u ↦
          { toFun := fun (v : rightIdemSub k e55D) ↦ psCoeff44 k i (letI := Y.rmodule; op u.1 • x) • e55DtoP v
            map_add' := fun (v₁ v₂ : rightIdemSub k e55D) ↦ by
              change psCoeff44 k i _ • e55DtoP (v₁ + v₂) = _
              rw [map_add e55DtoP, smul_add]
            map_smul' := fun r (v : rightIdemSub k e55D) ↦ by
              change psCoeff44 k i _ • e55DtoP (r • v) = _
              rw [map_smul e55DtoP, smul_comm]; rfl }
        map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v ↦ by
          let := Y.rmodule; let c₁ : C.A := u₁.1; let c₂ : C.A := u₂.1
          change psCoeff44 k i (op (c₁ + c₂) • x) • e55DtoP v =
            psCoeff44 k i (op c₁ • x) • e55DtoP v + psCoeff44 k i (op c₂ • x) • e55DtoP v
          rw [MulOpposite.op_add, add_smul,
            show psCoeff44 k i (op c₁ • x + op c₂ • x) = psCoeff44 k i (op c₁ • x) + psCoeff44 k i (op c₂ • x) from
              (psCoeff44 k i).map_add _ _, add_smul]
        map_smul' := fun r u ↦ LinearMap.ext fun v ↦ by
          let := Y.rmodule; let := Y.isScalarTower; let c₁ : C.A := u.1
          change psCoeff44 k i (op (r • c₁) • x) • e55DtoP v =
            r • (psCoeff44 k i (op c₁ • x) • e55DtoP v)
          rw [MulOpposite.op_smul, smul_assoc,
            show psCoeff44 k i (r • (op c₁ • x)) = r • psCoeff44 k i (op c₁ • x) from
              (psCoeff44 k i).map_smul _ _, smul_assoc] }
  let fBil : Y.M →ₗ[k] T.A →ₗ[k] P.M :=
    { toFun := fun x ↦
        { toFun := fun w ↦ pairToP x (eQ.symm w.t)
          map_add' := fun w₁ w₂ ↦ by
            let t₁ : (psThetaQuotBim k).rightModule.M := w₁.t
            let t₂ : (psThetaQuotBim k).rightModule.M := w₂.t
            change pairToP x (eQ.symm (t₁ + t₂)) = pairToP x (eQ.symm t₁) + pairToP x (eQ.symm t₂)
            rw [map_add eQ.symm, map_add (pairToP x)]
          map_smul' := fun r w ↦ by
            let t : (psThetaQuotBim k).rightModule.M := w.t
            change pairToP x (eQ.symm (r • t)) = r • pairToP x (eQ.symm t)
            rw [map_smul eQ.symm, map_smul (pairToP x)] }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun w ↦ by
        suffices h : ∀ z, pairToP (x₁ + x₂) z = pairToP x₁ z + pairToP x₂ z from h (eQ.symm w.t)
        intro z
        induction z using TensorProduct.inductionOn with
        | add a b ha hb =>
          rw [show pairToP (x₁ + x₂) (a + b) = pairToP (x₁ + x₂) a + pairToP (x₁ + x₂) b from (pairToP _).map_add _ _,
            show pairToP x₁ (a + b) = pairToP x₁ a + pairToP x₁ b from (pairToP _).map_add _ _,
            show pairToP x₂ (a + b) = pairToP x₂ a + pairToP x₂ b from (pairToP _).map_add _ _, ha, hb]; abel
        | tmul u v =>
          let := Y.rmodule; let c₁ : C.A := u.1
          change psCoeff44 k i (op c₁ • (x₁ + x₂)) • e55DtoP v =
            psCoeff44 k i (op c₁ • x₁) • e55DtoP v + psCoeff44 k i (op c₁ • x₂) • e55DtoP v
          rw [smul_add,
            show psCoeff44 k i (op c₁ • x₁ + op c₁ • x₂) = psCoeff44 k i (op c₁ • x₁) + psCoeff44 k i (op c₁ • x₂) from
              (psCoeff44 k i).map_add _ _, add_smul]
      map_smul' := fun r x ↦ LinearMap.ext fun w ↦ by
        suffices h : ∀ z, pairToP (r • x) z = r • pairToP x z from h (eQ.symm w.t)
        intro z
        induction z using TensorProduct.inductionOn with
        | add a b ha hb =>
          rw [show pairToP (r • x) (a + b) = pairToP (r • x) a + pairToP (r • x) b from (pairToP _).map_add _ _,
            show pairToP x (a + b) = pairToP x a + pairToP x b from (pairToP _).map_add _ _, ha, hb, smul_add]
        | tmul u v =>
          let := Y.rmodule; let c₁ : C.A := u.1
          change psCoeff44 k i (op c₁ • (r • x)) • e55DtoP v = r • (psCoeff44 k i (op c₁ • x) • e55DtoP v)
          rw [smul_comm,
            show psCoeff44 k i (r • (op c₁ • x)) = r • psCoeff44 k i (op c₁ • x) from
              (psCoeff44 k i).map_smul _ _, smul_assoc] }
  obtain ⟨ρ, hρ_gr, hρ_pure⟩ := exists_liftTensorGradedBil k (psThetaIncl k) Y (restrictScalars T.baseHom P) fBil
    (fun p q x w hx hw ↦ by
      have hu := heQ_symm_gr q w.t hw.2
      refine Submodule.span_induction (p := fun u _ ↦ pairToP x u ∈ P.grading (p + q)) ?_
        (by rw [map_zero]; exact zero_mem _)
        (fun a b _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
        (fun r a _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ r ha) hu
      rintro _ ⟨a, b, u, v, hua, hvb, rfl, rfl⟩
      change psCoeff44 k i (letI := Y.rmodule; op u.1 • x) • e55DtoP v ∈ P.grading (p + (a + b))
      by_cases hc : psCoeff44 k i (letI := Y.rmodule; op u.1 • x) = 0
      · rw [hc, zero_smul]; exact zero_mem _
      · have hux_mem : (letI := Y.rmodule; op u.1 • x) ∈ Y.grading (p + a) := Y.smul_mem p a x u.1 hx hua
        have hux_fix : (letI := Y.rmodule; op u.1 • x) =
            psCoeff44 k i (letI := Y.rmodule; op u.1 • x) • psGen44 k i := by
          letI := Y.rmodule
          have hu44 : u.1 * e44C = u.1 := u.2
          conv_lhs => rw [← hu44, MulOpposite.op_mul, mul_smul]
          exact psIdem44_act k i (op u.1 • x)
        have hpa : p + a = 0 := by
          by_contra hne
          have hmem0 : (letI := Y.rmodule; op u.1 • x) ∈ Y.grading 0 := by
            rw [hux_fix]; exact Submodule.smul_mem _ _ (psGen44_mem k i)
          have h1 := DirectSum.decompose_of_mem_same Y.grading hux_mem
          have h2 : (DirectSum.decompose Y.grading (letI := Y.rmodule; op u.1 • x) (p + a) : Y.M) = 0 :=
            DirectSum.decompose_of_mem_ne Y.grading hmem0 (Ne.symm hne)
          rw [h1, hux_fix] at h2
          exact hc (by have h3 := (congrArg (psCoeff44 k i) h2).trans (map_zero _); simpa [psCoeff44_gen44] using h3)
        rw [show p + (a + b) = b by omega]
        exact Submodule.smul_mem _ _ ((psThetaIncl k).map_grading (b + 3) _ ((psInclD k).map_grading (b + 3) _ hvb)))
    (fun a x w ↦ by
      change pairToP (letI := Y.rmodule; op a • x) (eQ.symm w.t) =
        pairToP x (eQ.symm ((psThetaIncl k).toAlgebraHom a * w).t)
      have hleft_eq : eQ.symm ((psThetaIncl k).toAlgebraHom a * w).t =
          leftActionTotal C (degreeZero k k) (psThetaFreeBim k).rightModule (psThetaFreeBim k).leftAction.val
            a (eQ.symm w.t) := by
        apply eQ.injective
        refine (eQ.apply_symm_apply _).trans ?_
        have hcomm : eQ (leftActionTotal C (degreeZero k k) (psThetaFreeBim k).rightModule
            (psThetaFreeBim k).leftAction.val a (eQ.symm w.t)) =
            leftActionTotal C (degreeZero k k) (psThetaQuotBim k).rightModule
              (psThetaQuotBim k).leftAction.val a w.t := by
          have h1 := jhLeftActionTotal_map k (psThetaQuotMap k) a (eQ.symm w.t)
          exact h1.trans (congrArg _ (eQ.apply_symm_apply w.t))
        rw [hcomm]
        refine Eq.trans ?_ (psThetaQuotBim_leftActionTotal k a w.t).symm
        apply Subtype.ext
        change aaKoszul k a.d0.1 * w.t.1 + 0 * w.c.d0.1 = aaKoszul k a.d0.1 * w.t.1; simp
      rw [hleft_eq]
      suffices h : ∀ z, pairToP (letI := Y.rmodule; op a • x) z =
          pairToP x (leftActionTotal C (degreeZero k k) (psThetaFreeBim k).rightModule
            (psThetaFreeBim k).leftAction.val a z) from h (eQ.symm w.t)
      intro z
      induction z using TensorProduct.inductionOn with
      | add u₁ u₂ h₁ h₂ =>
        let actA := leftActionTotal C (degreeZero k k) (psThetaFreeBim k).rightModule
          (psThetaFreeBim k).leftAction.val a
        rw [show pairToP (letI := Y.rmodule; op a • x) (u₁ + u₂) =
            pairToP (letI := Y.rmodule; op a • x) u₁ + pairToP (letI := Y.rmodule; op a • x) u₂ from (pairToP _).map_add _ _,
          show actA (u₁ + u₂) = actA u₁ + actA u₂ from actA.map_add _ _,
          (pairToP x).map_add, h₁, h₂]
      | tmul u v =>
        rw [leftIdemTensorBim_leftActionTotal]
        letI := Y.rmodule
        change psCoeff44 k i (op u.1 • (op a • x)) • e55DtoP v =
          psCoeff44 k i (op (a * u.1) • x) • e55DtoP v
        rw [MulOpposite.op_mul, mul_smul])
  have heQ_tmul : ∀ (u : (leftIdemDGMod k e44C ((puncturedSquareFD k).idem_self _)
      ((puncturedSquareFD k).idem_deg0 _) ((puncturedSquareFD k).idem_d _)).M)
      (v : (DifferentialGradedModule.shift (rightIdemDGMod k e55D (((p1DiagFD k).tensorFD (p1DiagFD k)).idem_self _)
        (((p1DiagFD k).tensorFD (p1DiagFD k)).idem_deg0 _) (((p1DiagFD k).tensorFD (p1DiagFD k)).idem_d _)) 3).M),
      (eQ (u ⊗ₜ[k] v)).1 = aaKoszul k u.1.d0.1 * p1EtaEta k *
        (DifferentialGradedAlgebra.tensorHomPair (p1ForgetHom k) (p1ForgetHom k)).toAlgebraHom v.1 := fun _ _ ↦ rfl
  have he44C_d0 : e44C.d0.1 = aaOf k ((p1PinFD k).idem (4 : Fin 8) ⊗ₜ[k] (p1PinFD k).idem (4 : Fin 8)) := rfl
  have hρ_ι : ∀ z : P.M, ρ (ι.toFun z) = z := by
    intro z
    change ρ ((tensorPure N Y).toLinearMap (psGen44 k i) (psThetaArrow k * z.1)) = z
    rw [show ρ ((tensorPure N Y).toLinearMap (psGen44 k i) (psThetaArrow k * z.1)) =
        fBil (psGen44 k i) (psThetaArrow k * z.1) from hρ_pure _ _]
    have hz_d : ∃ v : rightIdemSub k e55D, e55DtoP v = z := by
      have hz_fix : psThetaIdem55 k * z.1 = z.1 := (mem_rightIdemSub k).mp z.2
      have h55_d0 : (psThetaIdem55 k).c.d0.1 = aaOf k ((p1PinFD k).idem (5 : Fin 8) ⊗ₜ[k] (p1PinFD k).idem (5 : Fin 8)) := rfl
      have hzt : z.1.t = 0 := Subtype.ext (by
        have h := congrArg (fun x : PSTheta k ↦ x.t.1) hz_fix
        simp only [PSTheta.mul_t_val, psThetaIdem55, Submodule.coe_zero, zero_mul, add_zero] at h
        have h55_0 : aaOf k ((p1PinFD k).idem (5 : Fin 8) ⊗ₜ[k] (p1PinFD k).idem (5 : Fin 8)) ∈ (p1AA k).grading 0 :=
          DifferentialGradedAlgebra.tmul_mem_grading _ _ 0 0 _ _ ((p1PinFD k).idem_deg0 _) ((p1PinFD k).idem_deg0 _)
        rw [← h]
        change aaKoszul k (psThetaIdem55 k).c.d0.1 * z.1.t.1 = 0
        rw [h55_d0, show aaKoszul k (aaOf k ((p1PinFD k).idem (5 : Fin 8) ⊗ₜ[k] (p1PinFD k).idem (5 : Fin 8))) =
            aaOf k ((p1PinFD k).idem (5 : Fin 8) ⊗ₜ[k] (p1PinFD k).idem (5 : Fin 8)) from by
            simpa using aaKoszul_of_mem k h55_0,
          aaProj_e55_mul_zero_of_pin k (Or.inl rfl) _ z.1.t.2])
      have hzc : z.1.c.j1 = 0 ∧ z.1.c.j2 = 0 ∧ z.1.c.u12 = 0 ∧ z.1.c.u21 = 0 := by
        have hc := congrArg (fun x : PSTheta k ↦ x.c) hz_fix
        refine ⟨Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_⟩
        · have h := congrArg (fun x : PSAlg k ↦ x.j1.1) hc
          change (psThetaIdem55 k).c.d0.1 * z.1.c.j1.1 + 0 * _ = _ at h
          rw [← h, zero_mul, add_zero, h55_d0, aaProj_e55_mul_zero_of_pin k (Or.inl rfl) _ z.1.c.j1.2]; rfl
        · have h := congrArg (fun x : PSAlg k ↦ x.j2.1) hc
          change (psThetaIdem55 k).c.d0.1 * z.1.c.j2.1 + 0 * _ = _ at h
          rw [← h, zero_mul, add_zero, h55_d0, aaProj_e55_mul_zero_of_pin k (Or.inr rfl) _ z.1.c.j2.2]; rfl
        · have h := congrArg (fun x : PSAlg k ↦ x.u12.1) hc
          change (psThetaIdem55 k).c.d0.1 * z.1.c.u12.1 + 0 * _ + 0 * _ = _ at h
          rw [← h, zero_mul, zero_mul, add_zero, add_zero, h55_d0, aaProj_e55_mul_zero_of_pin k (Or.inl rfl) _ z.1.c.u12.2]; rfl
        · have h := congrArg (fun x : PSAlg k ↦ x.u21.1) hc
          change (psThetaIdem55 k).c.d0.1 * z.1.c.u21.1 + 0 * _ + 0 * _ = _ at h
          rw [← h, zero_mul, zero_mul, add_zero, add_zero, h55_d0, aaProj_e55_mul_zero_of_pin k (Or.inl rfl) _ z.1.c.u21.2]; rfl
      let v0 := (aaMapDEquivFF k).symm z.1.c.d0
      have hv0 : (aaMapDEquivFF k v0).1 = z.1.c.d0.1 := congrArg Subtype.val ((aaMapDEquivFF k).apply_symm_apply _)
      have hv_incl : (psThetaIncl k).toAlgebraHom ((psInclD k).toAlgebraHom v0) = z.1 := by
        apply PSTheta.ext _ hzt.symm
        apply PSAlg.ext (Subtype.ext ((aaMapDEquivFF_apply k v0).symm.trans hv0))
          hzc.1.symm hzc.2.1.symm hzc.2.2.1.symm hzc.2.2.2.symm
      refine ⟨⟨v0, (mem_rightIdemSub k).mpr ((aaMapDEquivFF k).injective (Subtype.ext ?_))⟩, Subtype.ext hv_incl⟩
      rw [aaMapDEquivFF_apply, aaMapDEquivFF_apply, map_mul]
      have h55_eq := congrArg (fun x : PSTheta k ↦ x.c.d0.1) (he55D_incl.trans (by
        have := congrArg (fun x : PSTheta k ↦ x) hz_fix; rfl))
      have hz_d0 := congrArg (fun x : PSTheta k ↦ x.c.d0.1) hz_fix
      have h1 : (DifferentialGradedAlgebra.tensorHomPair (p1ForgetHom k) (p1ForgetHom k)).toAlgebraHom e55D =
          (psThetaIdem55 k).c.d0.1 := congrArg (fun x : PSTheta k ↦ x.c.d0.1) he55D_incl
      rw [h1, ← aaMapDEquivFF_apply k v0, hv0]; exact hz_d0
    obtain ⟨v, rfl⟩ := hz_d
    let e44u : (leftIdemDGMod k e44C ((puncturedSquareFD k).idem_self _) ((puncturedSquareFD k).idem_deg0 _)
        ((puncturedSquareFD k).idem_d _)).M :=
      ⟨e44C, (puncturedSquareFD k).idem_self (finProdFinEquiv ((4 : Fin 8), (4 : Fin 8)) : Fin 64)⟩
    let v' : (DifferentialGradedModule.shift (rightIdemDGMod k e55D (((p1DiagFD k).tensorFD (p1DiagFD k)).idem_self _)
        (((p1DiagFD k).tensorFD (p1DiagFD k)).idem_deg0 _) (((p1DiagFD k).tensorFD (p1DiagFD k)).idem_d _)) 3).M := v
    let uv : (psThetaFreeBim k).rightModule.M := e44u ⊗ₜ[k] v'
    have ht_eq : eQ uv = (psThetaArrow k * (e55DtoP v).1).t := by
      apply Subtype.ext
      refine (heQ_tmul e44u v').trans ?_
      have h44_0 : e44u.1.d0.1 ∈ (p1AA k).grading 0 := ((puncturedSquareFD k).idem_deg0 _).1
      rw [show aaKoszul k e44u.1.d0.1 = e44u.1.d0.1 from by simpa using aaKoszul_of_mem k h44_0,
        show e44u.1.d0.1 = aaOf k ((p1PinFD k).idem (4 : Fin 8) ⊗ₜ[k] (p1PinFD k).idem (4 : Fin 8)) from he44C_d0,
        p1EtaEta_idem_left]
      simp only [PSTheta.mul_t_val, psThetaArrow, e55DtoP, psThetaIncl, psInclD, psInclDAux, v',
        LinearMap.coe_mk, AddHom.coe_mk, AlgHom.coe_mk, RingHom.coe_mk, ZeroHom.coe_mk, OneHom.coe_mk]
      change p1EtaEta k * _ = aaKoszul k 0 * 0 + p1EtaEta k * _
      rw [mul_zero, zero_add]; rfl
    change pairToP (psGen44 k i) (eQ.symm (psThetaArrow k * (e55DtoP v).1).t) = e55DtoP v
    rw [← ht_eq, eQ.symm_apply_apply uv]
    let g44 : Y.M := psGen44 k i
    change psCoeff44 k i (letI := Y.rmodule; op e44C • g44) • e55DtoP v = e55DtoP v
    rw [psIdem44_act, psCoeff44_gen44, one_smul, psCoeff44_gen44, one_smul]
  have hsum : ∀ z : (tensorObj N Y).M, σ (π.toFun z) + ι.toFun (ρ z) = z := by
    refine LinearMap.congr_fun (tensorObj_linearMap_ext N Y
      (σ.comp π.toFun + ι.toFun.comp ρ) LinearMap.id fun x w ↦ ?_)
    have hπ_p := psThetaTriangleProj_pure k i x w
    have hρ_p := hρ_pure x w
    change σ ((psThetaTriangleProj k i).toFun _) + ι.toFun (ρ _) = _
    rw [hπ_p, hρ_p]
    let pT : Y.M →ₗ[k] T.A →ₗ[k] (tensorObj N Y).M := (tensorPure N Y).toLinearMap
    let w' : T.A := w
    have hbalT : ∀ (x0 : Y.M) (a0 : C.A) (b0 : T.A),
        pT x0 ((psThetaIncl k).toAlgebraHom a0 * b0) = pT (letI := Y.rmodule; op a0 • x0) b0 := by
      intro x0 a0 b0
      induction x0 using DirectSum.Decomposition.inductionOn Y.grading with
      | zero =>
        let := Y.rmodule
        have h0 : op a0 • (0 : Y.M) = 0 := smul_zero _
        rw [h0, map_zero pT, LinearMap.zero_apply, LinearMap.zero_apply]
      | add x₁ x₂ ha hb =>
        let := Y.rmodule
        have hadd : op a0 • (x₁ + x₂) = op a0 • x₁ + op a0 • x₂ := smul_add _ _ _
        rw [hadd, map_add pT, LinearMap.add_apply, map_add pT, LinearMap.add_apply, ha, hb]
      | @homogeneous p x0 =>
        induction a0 using DirectSum.Decomposition.inductionOn C.grading with
        | zero =>
          let := Y.rmodule
          have h0 : op (0 : C.A) • x0.1 = 0 := by rw [MulOpposite.op_zero, zero_smul]
          rw [h0, map_zero, zero_mul, map_zero, map_zero pT, LinearMap.zero_apply]
        | add a₁ a₂ ha hb =>
          let := Y.rmodule
          have hadd : op (a₁ + a₂) • x0.1 = op a₁ • x0.1 + op a₂ • x0.1 := by rw [MulOpposite.op_add, add_smul]
          rw [hadd, map_add, add_mul, map_add, map_add pT, LinearMap.add_apply, ha, hb]
        | @homogeneous m a0 =>
          induction b0 using DirectSum.Decomposition.inductionOn T.grading with
          | zero => rw [mul_zero, map_zero, map_zero]
          | add b₁ b₂ ha hb => rw [mul_add, map_add, map_add, ha, hb]
          | @homogeneous q b0 =>
            exact ((tensorPure N Y).balance p q m x0 b0 a0 |>.trans
              (congrArg (pT x0.1) (regularBimoduleStructure_action (psThetaIncl k) m q a0 b0))).symm
    let wt : T.A := (⟨0, w'.t⟩ : PSTheta k)
    have hw_split : w' = (psThetaIncl k).toAlgebraHom w'.c + wt :=
      PSTheta.ext_val (x := w') (y := (psThetaIncl k).toAlgebraHom w'.c + wt) (add_zero _).symm (zero_add _).symm
    let xZ : Z.M := x
    let wc : C.A := w'.c
    have h1 : σ (letI := Z.rmodule; op w' • xZ) = pT x ((psThetaIncl k).toAlgebraHom wc) := by
      change pT (letI := Y.rmodule; op wc • x) (1 : T.A) = pT x ((psThetaIncl k).toAlgebraHom wc)
      rw [← hbalT x wc (1 : T.A), mul_one]
    have h2 : ι.toFun (fBil x w') = pT x wt := by
      change ι.toFun (pairToP x (eQ.symm w'.t)) = pT x (⟨0, w'.t⟩ : PSTheta k)
      have hsub : ∀ z, ι.toFun (pairToP x z) = pT x (⟨0, eQ z⟩ : PSTheta k) := by
        intro z
        induction z using TensorProduct.inductionOn with
        | add u₁ u₂ ha hb =>
          rw [show pairToP x (u₁ + u₂) = pairToP x u₁ + pairToP x u₂ from (pairToP x).map_add _ _,
            map_add ι.toFun, ha, hb, ← (pT x).map_add]
          congr 1; exact PSTheta.ext_val (x := _) (y := _) (add_zero _).symm (by
            change (eQ u₁).1 + (eQ u₂).1 = (eQ (u₁ + u₂)).1
            rw [show eQ (u₁ + u₂) = eQ u₁ + eQ u₂ from eQ.map_add _ _]; rfl)
        | tmul u v =>
          let r : k := psCoeff44 k i (letI := Y.rmodule; op u.1 • x)
          change pT (psGen44 k i) (psThetaArrow k * (r • (e55DtoP v).1)) = _
          rw [mul_smul_comm,
            show pT (psGen44 k i) (r • (psThetaArrow k * (e55DtoP v).1)) =
              r • pT (psGen44 k i) (psThetaArrow k * (e55DtoP v).1) from (pT (psGen44 k i)).map_smul r _,
            show r • pT (psGen44 k i) (psThetaArrow k * (e55DtoP v).1) =
              pT (r • psGen44 k i) (psThetaArrow k * (e55DtoP v).1) from
              (congrArg (fun g : T.A →ₗ[k] _ ↦ g _) (pT.map_smul r (psGen44 k i))).symm]
          have hfix : r • psGen44 k i = (letI := Y.rmodule; op u.1 • x) := by
            rw [show r • psGen44 k i = psCoeff44 k i (letI := Y.rmodule; op u.1 • x) • psGen44 k i from rfl,
              ← psIdem44_act]
            let := Y.rmodule; rw [← mul_smul, ← MulOpposite.op_mul, show u.1 * e44C = u.1 from u.2]
          rw [hfix, ← hbalT x u.1 (psThetaArrow k * (e55DtoP v).1)]
          congr 1
          refine PSTheta.ext_val (x := _) (y := _) ?_ ?_
          · let u' : PSAlg k := u.1
            change u' * ((0 : PSAlg k) * (e55DtoP v).1.c) = (0 : PSAlg k)
            rw [zero_mul, mul_zero]
          · refine Eq.trans ?_ (heQ_tmul u v).symm
            change aaKoszul k u.1.d0.1 * (aaKoszul k (0 : (p1AA k).A) * 0 +
                p1EtaEta k * (DifferentialGradedAlgebra.tensorHomPair (p1ForgetHom k) (p1ForgetHom k)).toAlgebraHom v.1) +
                0 * _ = _
            rw [mul_zero, zero_add, zero_mul, add_zero, mul_assoc]
      exact (hsub (eQ.symm w'.t)).trans (congrArg (fun s ↦ pT x (⟨0, s⟩ : PSTheta k)) (eQ.apply_symm_apply w'.t))
    change σ (letI := Z.rmodule; op w' • xZ) + ι.toFun (fBil x w') = pT x w'
    rw [h1, h2, ← (pT x).map_add, ← hw_split]
  exact exists_distTriang_of_shortExact ι π hπι
    (fun z₁ z₂ h ↦ by rw [← hρ_ι z₁, ← hρ_ι z₂, h])
    (fun n y hy ↦ ⟨σ y, hσ_gr n y hy, hπσ y⟩)
    (fun n z hz hπz ↦ ⟨ρ z, hρ_gr n z hz, by have := hsum z; rw [hπz, map_zero, zero_add] at this; exact this⟩)

/-- Canonical `k`-linear isomorphism `(toD' A).obj (restrictScalars φ N) ≅ (derivedRestriction φ).obj ((toD' B).obj N)`. -/
def toDerivedRestrictIso {A B : DifferentialGradedAlgebra.{0, 0} k}
    (φ : A.Hom B) (N : DifferentialGradedModule.{0, 0, 0} B) :
    (toD k A).obj (restrictScalars φ N) ≅ (derivedRestriction φ).obj ((toD k B).obj N) :=
  ((quasiIsomorphisms' A).Q.mapIso ((restrictScalarsHomotopyFunctorIso φ).app N)).symm ≪≫
    ((derivedRestrictionFactorization φ).app ((toHomotopyCategory B).obj N)).symm

/-- `k`-linear equivalence `Hom_{D(A)}(M, N|_A⟦l⟧) ≃ₗ[k] Hom_{D(B)}(M ⊗_A N', N⟦l⟧)` when `B` is left K-flat over `A`. -/
def derivedBaseChangeHomEquiv {A B : DifferentialGradedAlgebra.{0, 0} k}
    (φ : A.Hom B) (hφ : TensorPreservesQuasiIso (Bimodule.regular φ))
    (M : DifferentialGradedModule.{0, 0, 0} A) (N : DifferentialGradedModule.{0, 0, 0} B) (l : ℤ) :
    ((toD k A).obj M ⟶ ((toD k A).obj (restrictScalars φ N))⟦l⟧) ≃ₗ[k]
      ((toD k B).obj (tensorObj (Bimodule.regular φ) M) ⟶ ((toD k B).obj N)⟦l⟧) := by
  let eTgt : ((toD k A).obj (restrictScalars φ N))⟦l⟧ ≅
      (derivedRestriction φ).obj (((toD k B).obj N)⟦l⟧) :=
    (shiftFunctor (derivedCategory' A) l).mapIso (toDerivedRestrictIso k φ N) ≪≫
      ((derivedRestrictionShiftIso φ l).app ((toD k B).obj N)).symm
  let eSrc : (derivedTensorFunctor (Bimodule.regular φ)).obj ((toD k A).obj M) ≅
      (toD k B).obj (tensorObj (Bimodule.regular φ) M) :=
    derivedTensorObjIsoPlainOfPreserves k (Bimodule.regular φ) hφ M
  let adj := derivedTensorFunctor_adj_derivedRestriction φ
  letI : (derivedTensorFunctor (Bimodule.regular φ)).Linear k := derivedTensorFunctor_linear _
  let eEquiv : ((toD k A).obj M ⟶ ((toD k A).obj (restrictScalars φ N))⟦l⟧) ≃
      ((toD k B).obj (tensorObj (Bimodule.regular φ) M) ⟶ ((toD k B).obj N)⟦l⟧) :=
    { toFun := fun f ↦ eSrc.inv ≫ (adj.homEquiv _ _).symm (f ≫ eTgt.hom)
      invFun := fun g ↦ (adj.homEquiv _ _) (eSrc.hom ≫ g) ≫ eTgt.inv
      left_inv := fun f ↦ by simp [Category.assoc]
      right_inv := fun g ↦ by simp [Category.assoc] }
  refine
    { eEquiv with
      map_add' := fun f₁ f₂ ↦ by
        simp [eEquiv, Adjunction.homEquiv_counit, Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]
      map_smul' := fun r f ↦ by
        simp [eEquiv, Adjunction.homEquiv_counit, Functor.map_smul, Linear.smul_comp, Linear.comp_smul] }

/-- Derived Hom vanishing for `psThetaGraphMod` on the diagonal in degrees `l ≠ 0`. -/
lemma psThetaGraphMod_hom_subsingleton_diag (i : ℕ) {l : ℤ} (hl : l ≠ 0) :
    Subsingleton ((toD k (PSTheta.toDGA k)).obj (psThetaGraphMod k i) ⟶
      ((toD k (PSTheta.toDGA k)).obj (psThetaGraphMod k i))⟦l⟧) := by
  let T := PSTheta.toDGA k
  let AA := ((p1PinFD k).tensorFD (p1PinFD k)).toDGA
  let E := dgExtModule (graphModPin k i) (graphModPin k i)
  let eqv := derivedExtensionEquivalence (psThetaProj k) (psThetaProj_cohomologyMap_bijective k)
  have hvanAA : Subsingleton ((toD k AA).obj E ⟶ ((toD k AA).obj E)⟦l⟧) :=
    (extHom_diag_of_scalar k (p1PinFD k) (p1PinFD k)
      (fun q hq ↦ (instP1PinFDSupported k).grading_eq_bot q (Or.inr hq))
      (fun q hq ↦ (instP1PinFDSupported k).grading_eq_bot q (Or.inr hq))
      (graphModPin k i) (graphModPin k i)
      ⟨0, 1, fun q hq ↦ graphModPin_grading_eq_bot k i (by omega) (by omega)⟩
      ⟨0, 1, fun q hq ↦ graphModPin_grading_eq_bot k i (by omega) (by omega)⟩
      (fun s hs ↦ graphModPin_hom_subsingleton_diag k i hs)
      (fun s hs ↦ graphModPin_hom_subsingleton_diag k i hs)
      (graphModPin_scalarEnd_bijective k i)
      (graphModPin_scalarEnd_bijective k i)).1 l hl
  let e1 := toDerivedRestrictIso k (psThetaProj k) E
  let e2 : ((toD k T).obj (psThetaGraphMod k i))⟦l⟧ ≅
      eqv.inverse.obj (((toD k AA).obj E)⟦l⟧) :=
    (shiftFunctor (derivedCategory' T) l).mapIso e1 ≪≫
      ((derivedRestrictionShiftIso (psThetaProj k) l).app ((toD k AA).obj E)).symm
  refine ⟨fun a b ↦ ?_⟩
  have h : eqv.fullyFaithfulInverse.preimage (e1.inv ≫ a ≫ e2.hom) =
      eqv.fullyFaithfulInverse.preimage (e1.inv ≫ b ≫ e2.hom) := hvanAA.elim _ _
  have h' := congrArg eqv.inverse.map h
  simp only [Functor.FullyFaithful.map_preimage] at h'
  have h'' : (e1.inv ≫ a) ≫ e2.hom = (e1.inv ≫ b) ≫ e2.hom :=
    (Category.assoc e1.inv a e2.hom).trans (h'.trans (Category.assoc e1.inv b e2.hom).symm)
  exact (cancel_epi e1.inv).mp ((cancel_mono e2.hom).mp h'')

/-- Lemma 4.2 (diagonal vanishing): for `l ≠ 0` and `l ≠ 3`, `Hom_{D(C)}(Y_i, Y_i⟦l⟧) = 0`. -/
theorem psGraphMod_hom_subsingleton_diag (i : ℕ) (l : ℤ) (h0 : l ≠ 0) (h3 : l ≠ 3) :
    Subsingleton ((toDerivedCategory' (puncturedSquareFD k).toDGA).obj (psGraphMod k i) ⟶
      ((toDerivedCategory' (puncturedSquareFD k).toDGA).obj (psGraphMod k i))⟦l⟧) := by
  let T := PSTheta.toDGA k
  let e := derivedBaseChangeHomEquiv k (psThetaIncl k) (tensorPreservesQuasiIso_psThetaIncl k)
    (psGraphMod k i) (psThetaGraphMod k i) l
  obtain ⟨δ, hT⟩ := exists_psTheta_distTriang k i
  have hP := psThetaVProj55_hom_subsingleton_ne k i h3
  have hZ := psThetaGraphMod_hom_subsingleton_diag k i h0
  refine ⟨fun a b ↦ e.injective ?_⟩
  have hcomp : (toD k T).map (psThetaTriangleIncl k i) ≫ (e a - e b) = 0 := hP.elim _ _
  obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ hT (e a - e b) hcomp
  rw [hZ.elim g 0, Limits.comp_zero] at hg
  exact sub_eq_zero.mp hg

/-- Lemma 4.2 (degree-0 endomorphisms): `c ↦ dgSmulR k c (Y_i)` gives a bijection `k ≃ End_{D(C)}(Y_i)`. -/
theorem psGraphMod_scalarEnd_bijective (i : ℕ) :
    Function.Bijective (fun c : k ↦
      (toDerivedCategory' (puncturedSquareFD k).toDGA).map (dgSmulR k c (psGraphMod k i))) := by
  let C := (puncturedSquareFD k).toDGA
  let T := PSTheta.toDGA k
  let AA := ((p1PinFD k).tensorFD (p1PinFD k)).toDGA
  let E : DifferentialGradedModule.{0, 0, 0} AA := dgExtModule (graphModPin k i) (graphModPin k i)
  let eqv := derivedExtensionEquivalence (psThetaProj k) (psThetaProj_cohomologyMap_bijective k)
  letI : eqv.inverse.Linear k := (derivedExtensionEquivalence_linear (psThetaProj k) (psThetaProj_cohomologyMap_bijective k)).2
  letI : eqv.functor.Additive := inferInstanceAs (derivedTensorFunctor (Bimodule.regular (psThetaProj k))).Additive
  letI : eqv.inverse.Additive := Adjunction.right_adjoint_additive eqv.toAdjunction
  -- Build a `k`-linear bijection `k ≃ₗ[k] End_{D(C)}(Y_i)`.
  have hAA_bij : Function.Bijective (fun c : k ↦ (toD k AA).map (dgSmulR k c E)) :=
    (extHom_diag_of_scalar k (p1PinFD k) (p1PinFD k)
      (fun q hq ↦ (instP1PinFDSupported k).grading_eq_bot q (Or.inr hq))
      (fun q hq ↦ (instP1PinFDSupported k).grading_eq_bot q (Or.inr hq))
      (graphModPin k i) (graphModPin k i)
      ⟨0, 1, fun q hq ↦ graphModPin_grading_eq_bot k i (by omega) (by omega)⟩
      ⟨0, 1, fun q hq ↦ graphModPin_grading_eq_bot k i (by omega) (by omega)⟩
      (fun s hs ↦ graphModPin_hom_subsingleton_diag k i hs)
      (fun s hs ↦ graphModPin_hom_subsingleton_diag k i hs)
      (graphModPin_scalarEnd_bijective k i)
      (graphModPin_scalarEnd_bijective k i)).2
  let e1 : k ≃ₗ[k] ((toD k AA).obj E ⟶ (toD k AA).obj E) :=
    LinearEquiv.ofBijective
      { toFun := fun c ↦ (toD k AA).map (dgSmulR k c E)
        map_add' := fun c₁ c₂ ↦ by
          rw [← toD_map_add]; congr 1
          exact DifferentialGradedModule.Hom.ext (LinearMap.ext fun _ ↦ add_smul c₁ c₂ _)
        map_smul' := fun r c ↦ by
          change (toD k AA).map (dgSmulR k (r * c) E) = r • (toD k AA).map (dgSmulR k c E)
          rw [← toD_map_smul]; congr 1
          exact DifferentialGradedModule.Hom.ext (LinearMap.ext fun _ ↦ mul_smul r c _) }
      hAA_bij
  let isoZ : (toD k T).obj (psThetaGraphMod k i) ≅ eqv.inverse.obj ((toD k AA).obj E) :=
    toDerivedRestrictIso k (psThetaProj k) E
  let e2 : ((toD k AA).obj E ⟶ (toD k AA).obj E) ≃ₗ[k]
      ((toD k T).obj (psThetaGraphMod k i) ⟶ (toD k T).obj (psThetaGraphMod k i)) :=
    { toFun := fun f ↦ isoZ.hom ≫ eqv.inverse.map f ≫ isoZ.inv
      invFun := fun g ↦ eqv.fullyFaithfulInverse.preimage (isoZ.inv ≫ g ≫ isoZ.hom)
      left_inv := fun f ↦ by
        simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
        exact eqv.fullyFaithfulInverse.preimage_map f
      right_inv := fun g ↦ by
        dsimp only
        rw [eqv.fullyFaithfulInverse.map_preimage]
        simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
      map_add' := fun f₁ f₂ ↦ by
        rw [eqv.inverse.map_add, Preadditive.add_comp, Preadditive.comp_add]
      map_smul' := fun r f ↦ by
        change isoZ.hom ≫ eqv.inverse.map (r • f) ≫ isoZ.inv = r • (isoZ.hom ≫ eqv.inverse.map f ≫ isoZ.inv)
        rw [eqv.inverse.map_smul, Linear.smul_comp, Linear.comp_smul] }
  obtain ⟨δ, hT⟩ := exists_psTheta_distTriang k i
  let prePi : ((toD k T).obj (psThetaGraphMod k i) ⟶ (toD k T).obj (psThetaGraphMod k i)) →ₗ[k]
      ((toD k T).obj (tensorObj (Bimodule.regular (psThetaIncl k)) (psGraphMod k i)) ⟶
        (toD k T).obj (psThetaGraphMod k i)) :=
    { toFun := fun g ↦ (toD k T).map (psThetaTriangleProj k i) ≫ g
      map_add' := fun g₁ g₂ ↦ Preadditive.comp_add _ _ _ _ g₁ g₂
      map_smul' := fun r g ↦ Linear.comp_smul _ _ _ _ r g }
  have hprePi_bij : Function.Bijective prePi := by
    have hP0 : Subsingleton ((toD k T).obj (DifferentialGradedModule.shift (psThetaVProj55 k) 3) ⟶
        (toD k T).obj (psThetaGraphMod k i)) := by
      have h := psThetaVProj55_hom_subsingleton_ne k i (show (0 : ℤ) ≠ 3 by decide)
      let s0 := (shiftFunctorZero (derivedCategory' T) ℤ).app ((toD k T).obj (psThetaGraphMod k i))
      exact ⟨fun a b ↦ (cancel_mono s0.inv).mp (h.elim _ _)⟩
    have hP1 : Subsingleton (((toD k T).obj (DifferentialGradedModule.shift (psThetaVProj55 k) 3))⟦(1 : ℤ)⟧ ⟶
        (toD k T).obj (psThetaGraphMod k i)) := by
      have h := psThetaVProj55_hom_subsingleton_ne k i (show (-1 : ℤ) ≠ 3 by decide)
      refine ⟨fun a b ↦ ?_⟩
      apply (CategoryTheory.shiftFunctor (derivedCategory' T) (-1)).map_injective
      let u := (shiftFunctorAdd' (derivedCategory' T) (1 : ℤ) (-1 : ℤ) (0 : ℤ) (by omega)).symm.app
          ((toD k T).obj (DifferentialGradedModule.shift (psThetaVProj55 k) 3)) ≪≫
        (shiftFunctorZero (derivedCategory' T) ℤ).app
          ((toD k T).obj (DifferentialGradedModule.shift (psThetaVProj55 k) 3))
      exact (cancel_epi u.inv).mp (h.elim _ _)
    constructor
    · intro g₁ g₂ hg
      have hsub : (toD k T).map (psThetaTriangleProj k i) ≫ (g₁ - g₂) = 0 := by
        rw [Preadditive.comp_sub, sub_eq_zero]; exact hg
      obtain ⟨h, hh⟩ := Triangle.yoneda_exact₂ _ (rot_of_distTriang _ hT) (g₁ - g₂) hsub
      rw [hP1.elim h 0, Limits.comp_zero] at hh
      exact sub_eq_zero.mp hh
    · intro f
      obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ hT f (hP0.elim _ _)
      exact ⟨g, hg.symm⟩
  let e3 := LinearEquiv.ofBijective prePi hprePi_bij
  let eBC : ((toD k C).obj (psGraphMod k i) ⟶ ((toD k C).obj (psGraphMod k i))⟦(0 : ℤ)⟧) ≃ₗ[k]
      ((toD k T).obj (tensorObj (Bimodule.regular (psThetaIncl k)) (psGraphMod k i)) ⟶
        ((toD k T).obj (psThetaGraphMod k i))⟦(0 : ℤ)⟧) :=
    derivedBaseChangeHomEquiv k (psThetaIncl k) (tensorPreservesQuasiIso_psThetaIncl k)
      (psGraphMod k i) (psThetaGraphMod k i) 0
  let s0C := (shiftFunctorZero (derivedCategory' C) ℤ).app ((toD k C).obj (psGraphMod k i))
  let s0T := (shiftFunctorZero (derivedCategory' T) ℤ).app ((toD k T).obj (psThetaGraphMod k i))
  let e123 := (e1.trans (e2.trans e3)).symm
  let eC : ((toD k C).obj (psGraphMod k i) ⟶ (toD k C).obj (psGraphMod k i)) ≃ₗ[k] k :=
    { toFun := fun f ↦ e123 (eBC (f ≫ s0C.inv) ≫ s0T.hom)
      invFun := fun c ↦ eBC.symm ((e1.trans (e2.trans e3)) c ≫ s0T.inv) ≫ s0C.hom
      left_inv := fun f ↦ by
        change eBC.symm ((e1.trans (e2.trans e3)) (e123 (eBC (f ≫ s0C.inv) ≫ s0T.hom)) ≫ s0T.inv) ≫ s0C.hom = f
        rw [LinearEquiv.apply_symm_apply, Category.assoc, Iso.hom_inv_id, Category.comp_id,
          LinearEquiv.symm_apply_apply, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      right_inv := fun c ↦ by
        change e123 (eBC ((eBC.symm ((e1.trans (e2.trans e3)) c ≫ s0T.inv) ≫ s0C.hom) ≫ s0C.inv) ≫ s0T.hom) = c
        rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, LinearEquiv.apply_symm_apply,
          Category.assoc, Iso.inv_hom_id, Category.comp_id, LinearEquiv.symm_apply_apply]
      map_add' := fun f₁ f₂ ↦ by
        change e123 (eBC ((f₁ + f₂) ≫ s0C.inv) ≫ s0T.hom) = _
        rw [Preadditive.add_comp, map_add eBC, Preadditive.add_comp, map_add e123]
      map_smul' := fun r f ↦ by
        change e123 (eBC ((r • f) ≫ s0C.inv) ≫ s0T.hom) = r • e123 (eBC (f ≫ s0C.inv) ≫ s0T.hom)
        rw [Linear.smul_comp, map_smul eBC, Linear.smul_comp, map_smul e123] }
  have hsmul_eq : ∀ c : k, (toD k C).map (dgSmulR k c (psGraphMod k i)) =
      c • (𝟙 ((toD k C).obj (psGraphMod k i))) := fun c ↦ by
    have hid : 𝟙 ((toD k C).obj (psGraphMod k i)) = (toD k C).map (𝟙 (psGraphMod k i)) := ((toD k C).map_id _).symm
    rw [hid, ← toD_map_smul]; rfl
  have hid_ne : eC (𝟙 ((toD k C).obj (psGraphMod k i))) ≠ 0 := by
    intro h0
    have hid0 : 𝟙 ((toD k C).obj (psGraphMod k i)) = 0 := eC.injective (h0.trans (map_zero eC).symm)
    have h1 : eC.symm (1 : k) = 0 := by
      calc eC.symm 1 = eC.symm 1 ≫ 𝟙 _ := (Category.comp_id _).symm
        _ = 0 := by rw [hid0, Limits.comp_zero]
    exact one_ne_zero (eC.symm.injective (h1.trans (map_zero eC.symm).symm))
  constructor
  · intro c₁ c₂ hc
    dsimp only at hc
    rw [show (toDerivedCategory' (puncturedSquareFD k).toDGA).map (dgSmulR k c₁ (psGraphMod k i)) =
        c₁ • 𝟙 ((toD k C).obj (psGraphMod k i)) from hsmul_eq c₁,
      show (toDerivedCategory' (puncturedSquareFD k).toDGA).map (dgSmulR k c₂ (psGraphMod k i)) =
        c₂ • 𝟙 ((toD k C).obj (psGraphMod k i)) from hsmul_eq c₂] at hc
    have h := congrArg eC hc
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h
    exact mul_right_cancel₀ hid_ne h
  · intro f
    refine ⟨eC f * (eC (𝟙 _))⁻¹, eC.injective ?_⟩
    dsimp only
    rw [show (toDerivedCategory' (puncturedSquareFD k).toDGA).map
          (dgSmulR k (eC f * (eC (𝟙 _))⁻¹) (psGraphMod k i)) =
        (eC f * (eC (𝟙 _))⁻¹) • 𝟙 ((toD k C).obj (psGraphMod k i)) from hsmul_eq _,
      map_smul, smul_eq_mul, inv_mul_cancel_right₀ hid_ne]

/-- The explicit `ω`-restriction `k`-linear map
`Hom_{D(C)}(Y_i, Y_j⟦3⟧) →ₗ[k] k`, defined by base change to `C⟨θ⟩`, precomposition with
`psThetaTriangleIncl k i : e_{(5,5)} C⟨θ⟩[3] ⟶ Y_i ⊗_C C⟨θ⟩`, and evaluation at `e_{(5,5)}`. -/
def psOmegaRes (i j : ℕ) :
    ((toDerivedCategory' (puncturedSquareFD k).toDGA).obj (psGraphMod k i) ⟶
      ((toDerivedCategory' (puncturedSquareFD k).toDGA).obj (psGraphMod k j))⟦(3 : ℤ)⟧) →ₗ[k] k :=
  let T := PSTheta.toDGA k
  let eBC : ((toDerivedCategory' (puncturedSquareFD k).toDGA).obj (psGraphMod k i) ⟶
      ((toDerivedCategory' (puncturedSquareFD k).toDGA).obj (psGraphMod k j))⟦(3 : ℤ)⟧) ≃ₗ[k]
      ((toD k T).obj (tensorObj (Bimodule.regular (psThetaIncl k)) (psGraphMod k i)) ⟶
        ((toD k T).obj (psThetaGraphMod k j))⟦(3 : ℤ)⟧) :=
    derivedBaseChangeHomEquiv k (psThetaIncl k) (tensorPreservesQuasiIso_psThetaIncl k)
      (psGraphMod k i) (psThetaGraphMod k j) 3
  let sh3 := toDerivedShiftIso k (psThetaGraphMod k j) 3
  let preLin : ((toDerivedCategory' (puncturedSquareFD k).toDGA).obj (psGraphMod k i) ⟶
      ((toDerivedCategory' (puncturedSquareFD k).toDGA).obj (psGraphMod k j))⟦(3 : ℤ)⟧) →ₗ[k]
      ((toD k T).obj (DifferentialGradedModule.shift (psThetaVProj55 k) 3) ⟶
        (toD k T).obj (DifferentialGradedModule.shift (psThetaGraphMod k j) 3)) :=
    { toFun := fun f ↦ (toD k T).map (psThetaTriangleIncl k i) ≫ eBC f ≫ sh3.inv
      map_add' := fun f₁ f₂ ↦ by
        change _ ≫ eBC (f₁ + f₂) ≫ sh3.inv = _
        rw [map_add eBC, Preadditive.add_comp, Preadditive.comp_add]
      map_smul' := fun r f ↦ by
        change _ ≫ eBC (r • f) ≫ sh3.inv = r • (_ ≫ eBC f ≫ sh3.inv)
        rw [map_smul eBC, Linear.smul_comp, Linear.comp_smul] }
  (psThetaVProj55EvalEquiv k j).toLinearMap.comp preLin

/-- Lemma 4.2 (degree-3 `ω`-restriction): `psOmegaRes k i i` is bijective. -/
theorem psOmegaRes_bijective (i : ℕ) : Function.Bijective (psOmegaRes k i i) := by
  let T := PSTheta.toDGA k
  let eBC := derivedBaseChangeHomEquiv k (psThetaIncl k) (tensorPreservesQuasiIso_psThetaIncl k)
    (psGraphMod k i) (psThetaGraphMod k i) 3
  let sh3 := toDerivedShiftIso k (psThetaGraphMod k i) 3
  obtain ⟨δ, hT⟩ := exists_psTheta_distTriang k i
  have hZ3 := psThetaGraphMod_hom_subsingleton_diag k i (show (3 : ℤ) ≠ 0 by decide)
  have hZ4 := psThetaGraphMod_hom_subsingleton_diag k i (show (4 : ℤ) ≠ 0 by decide)
  have hpre_bij : Function.Bijective (fun g :
      (toD k T).obj (tensorObj (Bimodule.regular (psThetaIncl k)) (psGraphMod k i)) ⟶
        ((toD k T).obj (psThetaGraphMod k i))⟦(3 : ℤ)⟧ ↦
      (toD k T).map (psThetaTriangleIncl k i) ≫ g) := by
    constructor
    · intro g₁ g₂ hg
      have hsub : (toD k T).map (psThetaTriangleIncl k i) ≫ (g₁ - g₂) = 0 := by
        rw [Preadditive.comp_sub, sub_eq_zero]; exact hg
      obtain ⟨h, hh⟩ := Triangle.yoneda_exact₂ _ hT (g₁ - g₂) hsub
      rw [hZ3.elim h 0, Limits.comp_zero] at hh
      exact sub_eq_zero.mp hh
    · intro f
      obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ (Pretriangulated.inv_rot_of_distTriang _ hT) f (by
        let e4 := (shiftFunctorAdd' (derivedCategory' T) (3 : ℤ) (1 : ℤ) (4 : ℤ) (by omega)).app
          ((toD k T).obj (psThetaGraphMod k i))
        apply (shiftFunctor (derivedCategory' T) 1).map_injective
        rw [Functor.map_zero]
        let u := (shiftFunctorAdd' (derivedCategory' T) (-1 : ℤ) (1 : ℤ) (0 : ℤ) (by omega)).symm.app
          ((toD k T).obj (psThetaGraphMod k i)) ≪≫
          (shiftFunctorZero (derivedCategory' T) ℤ).app ((toD k T).obj (psThetaGraphMod k i))
        exact (cancel_epi u.inv).mp ((cancel_mono e4.inv).mp (hZ4.elim _ _)))
      exact ⟨g, hg.symm⟩
  have hmid : Function.Bijective (fun f : (toDerivedCategory' (puncturedSquareFD k).toDGA).obj (psGraphMod k i) ⟶
      ((toDerivedCategory' (puncturedSquareFD k).toDGA).obj (psGraphMod k i))⟦(3 : ℤ)⟧ ↦
      (toD k T).map (psThetaTriangleIncl k i) ≫ eBC f ≫ sh3.inv) := by
    have hpost : Function.Bijective (fun h :
        (toD k T).obj (DifferentialGradedModule.shift (psThetaVProj55 k) 3) ⟶
          ((toD k T).obj (psThetaGraphMod k i))⟦(3 : ℤ)⟧ ↦ h ≫ sh3.inv) :=
      ⟨fun a b hab ↦ (cancel_mono sh3.inv).mp hab, fun b ↦ ⟨b ≫ sh3.hom, by simp⟩⟩
    have hcomp := hpost.comp (hpre_bij.comp eBC.bijective)
    have heq : (fun h ↦ h ≫ sh3.inv) ∘ (fun g ↦ (toD k T).map (psThetaTriangleIncl k i) ≫ g) ∘ eBC =
        fun f ↦ (toD k T).map (psThetaTriangleIncl k i) ≫ eBC f ≫ sh3.inv :=
      funext fun f ↦ Category.assoc _ _ _
    rwa [heq] at hcomp
  exact (psThetaVProj55EvalEquiv k i).bijective.comp hmid

end DiagonalAndOmega

/-! ## Section 6: Mayer-Vietoris triangle and off-diagonal vanishing (`i ≠ j`) -/

section OffDiagonal

variable (k : Type) [Field k]

/-- Direct-product DG `A`-module `X × Y` with componentwise grading, differential, and right action. -/
def dgProdMod {A : DifferentialGradedAlgebra.{0, 0} k}
    (X Y : DifferentialGradedModule.{0, 0, 0} A) : DifferentialGradedModule.{0, 0, 0} A :=
  letI := X.rmodule; letI := Y.rmodule
  letI := X.isScalarTower; letI := Y.isScalarTower
  letI := X.decomposition; letI := Y.decomposition
  let gr (n : ℤ) : Submodule k (X.M × Y.M) := (X.grading n).prod (Y.grading n)
  let inlG (n : ℤ) : X.grading n →+ gr n :=
    { toFun := fun x ↦ ⟨(x.1, 0), ⟨x.2, zero_mem _⟩⟩
      map_zero' := Subtype.ext (Prod.ext rfl rfl)
      map_add' := fun _ _ ↦ Subtype.ext (Prod.ext rfl (add_zero _).symm) }
  let inrG (n : ℤ) : Y.grading n →+ gr n :=
    { toFun := fun y ↦ ⟨(0, y.1), ⟨zero_mem _, y.2⟩⟩
      map_zero' := Subtype.ext (Prod.ext rfl rfl)
      map_add' := fun _ _ ↦ Subtype.ext (Prod.ext (add_zero _).symm rfl) }
  letI : DirectSum.Decomposition gr :=
    { decompose' := fun p ↦
        DirectSum.map inlG (DirectSum.decompose X.grading p.1) +
        DirectSum.map inrG (DirectSum.decompose Y.grading p.2)
      left_inv := fun p ↦ by
        simp only [map_add]
        apply Prod.ext
        · change (DirectSum.coeAddMonoidHom gr _).1 + (DirectSum.coeAddMonoidHom gr _).1 = p.1
          have h1 : ∀ z : ⨁ n, X.grading n,
              (DirectSum.coeAddMonoidHom gr (DirectSum.map inlG z)).1 =
                DirectSum.coeAddMonoidHom X.grading z := by
            intro z; induction z using DirectSum.induction_on with
            | zero => simp
            | of n x => simp [inlG]
            | add a b ha hb => simp [ha, hb]
          have h2 : ∀ z : ⨁ n, Y.grading n,
              (DirectSum.coeAddMonoidHom gr (DirectSum.map inrG z)).1 = 0 := by
            intro z; induction z using DirectSum.induction_on with
            | zero => simp
            | of n y => simp [inrG]
            | add a b ha hb => simp [ha, hb]
          rw [h1, h2, add_zero]; exact DirectSum.Decomposition.left_inv p.1
        · change (DirectSum.coeAddMonoidHom gr _).2 + (DirectSum.coeAddMonoidHom gr _).2 = p.2
          have h1 : ∀ z : ⨁ n, X.grading n,
              (DirectSum.coeAddMonoidHom gr (DirectSum.map inlG z)).2 = 0 := by
            intro z; induction z using DirectSum.induction_on with
            | zero => simp
            | of n x => simp [inlG]
            | add a b ha hb => simp [ha, hb]
          have h2 : ∀ z : ⨁ n, Y.grading n,
              (DirectSum.coeAddMonoidHom gr (DirectSum.map inrG z)).2 =
                DirectSum.coeAddMonoidHom Y.grading z := by
            intro z; induction z using DirectSum.induction_on with
            | zero => simp
            | of n y => simp [inrG]
            | add a b ha hb => simp [ha, hb]
          rw [h1, h2, zero_add]; exact DirectSum.Decomposition.left_inv p.2
      right_inv := fun z ↦ by
        induction z using DirectSum.induction_on with
        | zero => simp
        | add a b ha hb =>
          simp only [map_add, Prod.fst_add, Prod.snd_add]
          change DirectSum.map inlG (DirectSum.decomposeAddEquiv X.grading _) +
            DirectSum.map inrG (DirectSum.decomposeAddEquiv Y.grading _) = a + b
          simp only [map_add]
          rw [add_add_add_comm]; exact congrArg₂ (· + ·) ha hb
        | of n p =>
          simp only [DirectSum.coeAddMonoidHom_of]
          rw [DirectSum.decompose_of_mem X.grading p.2.1, DirectSum.decompose_of_mem Y.grading p.2.2,
            DirectSum.map_of, DirectSum.map_of, ← map_add]
          congr 1; apply Subtype.ext; exact Prod.ext (add_zero _) (zero_add _) }
  { M := X.M × Y.M
    grading := gr
    decomposition := inferInstance
    d := X.d.prodMap Y.d
    d_comp_d := LinearMap.ext fun p ↦ Prod.ext (LinearMap.congr_fun X.d_comp_d p.1) (LinearMap.congr_fun Y.d_comp_d p.2)
    d_mem := fun n p hp ↦ ⟨X.d_mem n p.1 hp.1, Y.d_mem n p.2 hp.2⟩
    smul_mem := fun n m p a hp ha ↦ ⟨X.smul_mem n m p.1 a hp.1 ha, Y.smul_mem n m p.2 a hp.2 ha⟩
    leibniz := fun n m p a hp ha ↦ Prod.ext (X.leibniz n m p.1 a hp.1 ha) (Y.leibniz n m p.2 a hp.2 ha) }

/-- Helper: balanced bilinear map for `tensorBaseChangeMap`. -/
def tensorBaseChangeBil {A B C : DifferentialGradedAlgebra.{0, 0} k}
    (φ : A.Hom C) (ψ : B.Hom C) (f : A.Hom B) (hf : ψ.comp f = φ)
    (Y : DifferentialGradedModule.{0, 0, 0} C) :
    BalancedBilinearMap (restrictScalars φ Y) (Bimodule.regular φ)
      (tensorObj (Bimodule.regular ψ) (restrictScalars ψ Y)) :=
  { toLinearMap := (tensorPure (Bimodule.regular ψ) (restrictScalars ψ Y)).toLinearMap
    map_right := (tensorPure (Bimodule.regular ψ) (restrictScalars ψ Y)).map_right
    balance := fun p q m x c a ↦ by
      let gP : Y.M →ₗ[k] C.A →ₗ[k] (tensorObj (Bimodule.regular ψ) (restrictScalars ψ Y)).M :=
        (tensorPure (Bimodule.regular ψ) (restrictScalars ψ Y)).toLinearMap
      let x' : Y.M := x.1
      let c' : C.A := c.1
      let xψ : (restrictScalars ψ Y).grading p := x
      let cψ : (Bimodule.regular ψ).rightModule.grading q := c
      let fa : B.grading m := ⟨f.toAlgebraHom a.1, f.map_grading m a.1 a.2⟩
      have hact1 := regularBimoduleStructure_action φ m q a c
      have hact2 := regularBimoduleStructure_action ψ m q fa cψ
      have hbal := (tensorPure (Bimodule.regular ψ) (restrictScalars ψ Y)).balance p q m xψ cψ fa
      have hfa : ψ.toAlgebraHom (f.toAlgebraHom a.1) = φ.toAlgebraHom a.1 :=
        congrArg (fun g : A.Hom C ↦ g.toAlgebraHom a.1) hf
      have hstep : gP (letI := Y.rmodule; op (ψ.toAlgebraHom (f.toAlgebraHom a.1)) • x') c' =
          gP x' (ψ.toAlgebraHom (f.toAlgebraHom a.1) * c') :=
        hbal.trans (congrArg (gP x') hact2)
      rw [hfa] at hstep
      exact hstep.trans (congrArg (gP x') hact1.symm)
    map_grading := (tensorPure (Bimodule.regular ψ) (restrictScalars ψ Y)).map_grading
    map_d := (tensorPure (Bimodule.regular ψ) (restrictScalars ψ Y)).map_d }

/-- Helper: build the base-change change-of-rings map `Y|_A ⊗_A C ⟶ Y|_B ⊗_B C` for a factorization `ψ ∘ ι = φ`. -/
def tensorBaseChangeMap {A B C : DifferentialGradedAlgebra.{0, 0} k}
    (φ : A.Hom C) (ψ : B.Hom C) (f : A.Hom B) (hf : ψ.comp f = φ)
    (Y : DifferentialGradedModule.{0, 0, 0} C) :
    tensorObj (Bimodule.regular φ) (restrictScalars φ Y) ⟶
      tensorObj (Bimodule.regular ψ) (restrictScalars ψ Y) :=
  Classical.choose ((tensorDGFunctor (Bimodule.regular φ)).universal _ _ (tensorBaseChangeBil k φ ψ f hf Y))

lemma tensorBaseChangeMap_pure {A B C : DifferentialGradedAlgebra.{0, 0} k}
    (φ : A.Hom C) (ψ : B.Hom C) (f : A.Hom B) (hf : ψ.comp f = φ)
    (Y : DifferentialGradedModule.{0, 0, 0} C) (x : Y.M) (c : C.A) :
    (tensorBaseChangeMap k φ ψ f hf Y).toFun
      ((tensorPure (Bimodule.regular φ) (restrictScalars φ Y)).toLinearMap x c) =
      (tensorPure (Bimodule.regular ψ) (restrictScalars ψ Y)).toLinearMap x c :=
  (Classical.choose_spec ((tensorDGFunctor (Bimodule.regular φ)).universal _ _
    (tensorBaseChangeBil k φ ψ f hf Y))).1 x c

/-- Helper: balanced bilinear map for `tensorActionCounit`. -/
def tensorActionCounitBil {A C : DifferentialGradedAlgebra.{0, 0} k}
    (φ : A.Hom C) (Y : DifferentialGradedModule.{0, 0, 0} C) :
    BalancedBilinearMap (restrictScalars φ Y) (Bimodule.regular φ) Y :=
  { toLinearMap :=
      { toFun := fun x ↦
          { toFun := fun c ↦ letI := Y.rmodule; let x' : Y.M := x; let c' : C.A := c; op c' • x'
            map_add' := fun c₁ c₂ ↦ by
              let := Y.rmodule; let x' : Y.M := x; let c₁' : C.A := c₁; let c₂' : C.A := c₂
              change op (c₁' + c₂') • x' = op c₁' • x' + op c₂' • x'
              rw [MulOpposite.op_add, add_smul]
            map_smul' := fun r c ↦ by
              let := Y.rmodule; let := Y.isScalarTower; let x' : Y.M := x; let c' : C.A := c
              change op (r • c') • x' = r • (op c' • x')
              rw [MulOpposite.op_smul, smul_assoc] }
        map_add' := fun x₁ x₂ ↦ LinearMap.ext fun c ↦ by
          let := Y.rmodule; let c' : C.A := c; let x₁' : Y.M := x₁; let x₂' : Y.M := x₂
          exact smul_add (op c') x₁' x₂'
        map_smul' := fun r x ↦ LinearMap.ext fun c ↦ by
          let := Y.rmodule; let c' : C.A := c; let x' : Y.M := x
          exact smul_comm (op c') r x' }
    map_right := fun x c₁ c₂ ↦ by
      let := Y.rmodule; let x' : Y.M := x; let c₁' : C.A := c₁; let c₂' : C.A := c₂
      change op (c₁' * c₂') • x' = op c₂' • (op c₁' • x')
      rw [MulOpposite.op_mul, mul_smul]
    balance := fun p q m x c a ↦ by
      have hact := regularBimoduleStructure_action φ m q a c
      let := Y.rmodule; let x' : Y.M := x.1; let c' : C.A := c.1
      refine Eq.trans ?_ (congrArg (fun u : C.A ↦ op u • x') hact.symm)
      change op c' • (op (φ.toAlgebraHom a.1) • x') = op (φ.toAlgebraHom a.1 * c') • x'
      rw [← mul_smul, ← MulOpposite.op_mul]
    map_grading := fun p q x c ↦ Y.smul_mem p q x.1 c.1 x.2 c.2
    map_d := fun p x c ↦ by
      let := Y.rmodule; let x' : Y.M := x.1
      suffices h : ∀ u : C.A, Y.d (op u • x') =
          op u • Y.d x' + (p.negOnePow : ℤ) • (op (C.d u) • x') from h c
      intro u
      induction u using DirectSum.Decomposition.inductionOn C.grading with
      | zero =>
        rw [MulOpposite.op_zero, zero_smul, zero_smul, map_zero Y.d, map_zero C.d,
          MulOpposite.op_zero, zero_smul, smul_zero, add_zero]
      | add c₁ c₂ h₁ h₂ =>
        rw [MulOpposite.op_add, add_smul, map_add Y.d, h₁, h₂, add_smul,
          map_add C.d, MulOpposite.op_add, add_smul, smul_add]; abel
      | @homogeneous q u => exact Y.leibniz p q x' u.1 x.2 u.2 }

/-- Helper: build the action counit `Y|_A ⊗_A C ⟶ Y` sending `x ⊗ c ↦ op c • x`. -/
def tensorActionCounit {A C : DifferentialGradedAlgebra.{0, 0} k}
    (φ : A.Hom C) (Y : DifferentialGradedModule.{0, 0, 0} C) :
    tensorObj (Bimodule.regular φ) (restrictScalars φ Y) ⟶ Y :=
  Classical.choose ((tensorDGFunctor (Bimodule.regular φ)).universal _ _ (tensorActionCounitBil k φ Y))

lemma tensorActionCounit_pure {A C : DifferentialGradedAlgebra.{0, 0} k}
    (φ : A.Hom C) (Y : DifferentialGradedModule.{0, 0, 0} C) (x : Y.M) (c : C.A) :
    (tensorActionCounit k φ Y).toFun
      ((tensorPure (Bimodule.regular φ) (restrictScalars φ Y)).toLinearMap x c) =
      (letI := Y.rmodule; op c • x) :=
  (Classical.choose_spec ((tensorDGFunctor (Bimodule.regular φ)).universal _ _
    (tensorActionCounitBil k φ Y))).1 x c

/-- Helper: balance for homogeneous elements of `Y|_A ⊗_A C`. -/
lemma tensorPure_balance_total {A C : DifferentialGradedAlgebra.{0, 0} k}
    (φ : A.Hom C) (Y : DifferentialGradedModule.{0, 0, 0} C)
    (x : Y.M) (a : A.A) (c : C.A) :
    (tensorPure (Bimodule.regular φ) (restrictScalars φ Y)).toLinearMap x (φ.toAlgebraHom a * c) =
      (tensorPure (Bimodule.regular φ) (restrictScalars φ Y)).toLinearMap
        (letI := Y.rmodule; op (φ.toAlgebraHom a) • x) c := by
  let N := Bimodule.regular φ
  let Y' := restrictScalars φ Y
  let gP : Y.M →ₗ[k] C.A →ₗ[k] (tensorObj N Y').M := (tensorPure N Y').toLinearMap
  change gP x (φ.toAlgebraHom a * c) = gP (letI := Y.rmodule; op (φ.toAlgebraHom a) • x) c
  induction x using DirectSum.Decomposition.inductionOn Y.grading with
  | zero =>
    let := Y.rmodule
    have h0 : op (φ.toAlgebraHom a) • (0 : Y.M) = 0 := smul_zero _
    rw [h0, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]
  | add x₁ x₂ h₁ h₂ =>
    let := Y.rmodule
    have ha : op (φ.toAlgebraHom a) • (x₁ + x₂) =
        op (φ.toAlgebraHom a) • x₁ + op (φ.toAlgebraHom a) • x₂ := smul_add _ _ _
    rw [ha, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, h₁, h₂]
  | @homogeneous p x =>
    induction a using DirectSum.Decomposition.inductionOn A.grading with
    | zero =>
      let := Y.rmodule
      have h0 : op (φ.toAlgebraHom (0 : A.A)) • x.1 = 0 := by rw [map_zero, MulOpposite.op_zero, zero_smul]
      rw [h0, map_zero, zero_mul, map_zero, map_zero, LinearMap.zero_apply]
    | add a₁ a₂ h₁ h₂ =>
      let := Y.rmodule
      have ha : op (φ.toAlgebraHom (a₁ + a₂)) • x.1 =
          op (φ.toAlgebraHom a₁) • x.1 + op (φ.toAlgebraHom a₂) • x.1 := by
        rw [map_add, MulOpposite.op_add, add_smul]
      rw [ha, map_add, add_mul, map_add, map_add, LinearMap.add_apply, h₁, h₂]
    | @homogeneous m a =>
      induction c using DirectSum.Decomposition.inductionOn C.grading with
      | zero => rw [mul_zero, map_zero, map_zero]
      | add c₁ c₂ h₁ h₂ => rw [mul_add, map_add, map_add, h₁, h₂]
      | @homogeneous q c =>
        have hbal := (tensorPure N Y').balance p q m x c a
        have hact := regularBimoduleStructure_action φ m q a c
        exact (hbal.trans (congrArg (gP x.1) hact)).symm

/-- Canonical isomorphism `restrictScalars (tensorHomPair f₁ f₂) (M₁ ⊠ M₂) ≅ M₁|_{A₁} ⊠ M₂|_{A₂}`. -/
def restrictPairDgExtIso {A₁ A₂ B₁ B₂ : DifferentialGradedAlgebra.{0, 0} k}
    (f₁ : A₁.Hom B₁) (f₂ : A₂.Hom B₂)
    (M₁ : DifferentialGradedModule.{0, 0, 0} B₁) (M₂ : DifferentialGradedModule.{0, 0, 0} B₂) :
    restrictScalars (tensorHomPair f₁ f₂) (dgExtModule M₁ M₂) ≅
      dgExtModule (restrictScalars f₁ M₁) (restrictScalars f₂ M₂) := by
  have hsmul : ∀ (x : M₁.M ⊗[k] M₂.M) (a : (tensorProduct A₁ A₂).A),
      dgExtAct M₁ M₂ ((tensorHomPair f₁ f₂).toAlgebraHom a) x =
        dgExtAct (restrictScalars f₁ M₁) (restrictScalars f₂ M₂) a x := fun x a ↦ by
    let ofA := GradedTensorProduct.of k A₁.grading A₂.grading
    rw [← ofA.apply_symm_apply a]
    induction ofA.symm a using TensorProduct.inductionOn with
    | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]
    | tmul a₁ a₂ =>
      induction a₁ using DirectSum.Decomposition.inductionOn A₁.grading with
      | zero => simp only [TensorProduct.zero_tmul, map_zero, LinearMap.zero_apply]
      | add u v hu hv => simp only [TensorProduct.add_tmul, map_add, LinearMap.add_apply, hu, hv]
      | @homogeneous r a₁ =>
        induction x using TensorProduct.inductionOn with
        | add u v hu hv => rw [map_add, map_add, hu, hv]
        | tmul m₁ m₂ =>
          induction m₂ using DirectSum.Decomposition.inductionOn M₂.grading with
          | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero]
          | add u v hu hv => rw [TensorProduct.tmul_add, map_add, map_add, hu, hv]
          | @homogeneous q m₂ =>
            change dgExtAct M₁ M₂ ((tensorHomPair f₁ f₂).toAlgebraHom (a₁.1 ᵍ⊗ₜ[k] a₂ : A₁.grading ᵍ⊗[k] A₂.grading))
              (m₁ ⊗ₜ[k] m₂.1) = _
            rw [DifferentialGradedAlgebra.tensorHomPair_tmul]
            exact (dgExtAct_tmul M₁ M₂ ⟨f₁.toAlgebraHom a₁.1, f₁.map_grading r a₁.1 a₁.2⟩
              (f₂.toAlgebraHom a₂) m₁ m₂).trans
              (dgExtAct_tmul (restrictScalars f₁ M₁) (restrictScalars f₂ M₂) a₁ a₂ m₁ m₂).symm
  exact
    { hom := { toFun := LinearMap.id, map_smul := hsmul, map_grading := fun _ _ h ↦ h, map_d := rfl }
      inv := { toFun := LinearMap.id, map_smul := fun x a ↦ (hsmul x a).symm, map_grading := fun _ _ h ↦ h, map_d := rfl }
      hom_inv_id := rfl
      inv_hom_id := rfl }

set_option maxHeartbeats 1200000 in
/-- Lemma 4.2 (off-diagonal vanishing): for `i ≠ j` and all `l : ℤ`, `Hom_{D(C)}(Y_i, Y_j⟦l⟧) = 0`. -/
theorem psGraphMod_hom_subsingleton_ne (i j : ℕ) (hij : i ≠ j) (l : ℤ) :
    Subsingleton ((toDerivedCategory' (puncturedSquareFD k).toDGA).obj (psGraphMod k i) ⟶
      ((toDerivedCategory' (puncturedSquareFD k).toDGA).obj (psGraphMod k j))⟦l⟧) := by
  let C := (puncturedSquareFD k).toDGA
  let D := ((p1DiagFD k).tensorFD (p1DiagFD k)).toDGA
  let C1 := ((p1PinFD k).tensorFD (p1DiagFD k)).toDGA
  let C2 := ((p1DiagFD k).tensorFD (p1PinFD k)).toDGA
  let Y := psGraphMod k i
  let Yj := psGraphMod k j
  let inclD1 : D.Hom C1 := tensorHomPair (p1ForgetHom k) (p1DiagFD k).toDGA.idHom
  let inclD2 : D.Hom C2 := tensorHomPair (p1DiagFD k).toDGA.idHom (p1ForgetHom k)
  let hDGA_ext : ∀ {A B : DifferentialGradedAlgebra.{0, 0} k} (f g : A.Hom B),
      f.toAlgebraHom = g.toAlgebraHom → f = g := by
    rintro _ _ ⟨_, _, _⟩ ⟨_, _, _⟩ h; cases h; rfl
  let ofD := GradedTensorProduct.of k (p1DiagFD k).toDGA.grading (p1DiagFD k).toDGA.grading
  have hcomp1 : (psIncl1 k).comp inclD1 = psInclD k := by
    apply hDGA_ext; apply AlgHom.toLinearMap_injective
    have h : (((psIncl1 k).comp inclD1).toAlgebraHom.toLinearMap).comp ofD.toLinearMap =
        ((psInclD k).toAlgebraHom.toLinearMap).comp ofD.toLinearMap :=
      TensorProduct.ext' fun x y ↦ by
        refine PSAlg.ext_val (x := ((psIncl1 k).comp inclD1).toAlgebraHom (ofD (x ⊗ₜ[k] y)))
          (y := (psInclD k).toAlgebraHom (ofD (x ⊗ₜ[k] y))) ?_ ?_ rfl rfl rfl
        · change aaProj k false false ((tensorHomPair (p1PinFD k).toDGA.idHom (p1ForgetHom k)).toAlgebraHom
            (inclD1.toAlgebraHom (x ᵍ⊗ₜ[k] y : (p1DiagFD k).toDGA.grading ᵍ⊗[k] (p1DiagFD k).toDGA.grading))) =
            (tensorHomPair (p1ForgetHom k) (p1ForgetHom k)).toAlgebraHom (x ᵍ⊗ₜ[k] y)
          have h1 := DifferentialGradedAlgebra.tensorHomPair_tmul (p1ForgetHom k) (p1DiagFD k).toDGA.idHom x y
          have h2 := DifferentialGradedAlgebra.tensorHomPair_tmul (p1PinFD k).toDGA.idHom (p1ForgetHom k)
            ((p1ForgetHom k).toAlgebraHom x) y
          have h3 := DifferentialGradedAlgebra.tensorHomPair_tmul (p1ForgetHom k) (p1ForgetHom k) x y
          rw [show inclD1.toAlgebraHom (x ᵍ⊗ₜ[k] y) = _ from h1,
            show (p1DiagFD k).toDGA.idHom.toAlgebraHom y = y from rfl,
            show (tensorHomPair (p1PinFD k).toDGA.idHom (p1ForgetHom k)).toAlgebraHom _ = _ from h2,
            show (tensorHomPair (p1ForgetHom k) (p1ForgetHom k)).toAlgebraHom _ = _ from h3]
          change aaProj k false false ((p1ForgetHom k).toAlgebraHom x ᵍ⊗ₜ[k] (p1ForgetHom k).toAlgebraHom y) = _
          rw [aaProj_tmul, pinProj_false_p1ForgetHom, pinProj_false_p1ForgetHom]
        · change aaProj k true false ((tensorHomPair (p1PinFD k).toDGA.idHom (p1ForgetHom k)).toAlgebraHom
            (inclD1.toAlgebraHom (x ᵍ⊗ₜ[k] y : (p1DiagFD k).toDGA.grading ᵍ⊗[k] (p1DiagFD k).toDGA.grading))) = 0
          have h1 := DifferentialGradedAlgebra.tensorHomPair_tmul (p1ForgetHom k) (p1DiagFD k).toDGA.idHom x y
          have h2 := DifferentialGradedAlgebra.tensorHomPair_tmul (p1PinFD k).toDGA.idHom (p1ForgetHom k)
            ((p1ForgetHom k).toAlgebraHom x) y
          rw [show inclD1.toAlgebraHom (x ᵍ⊗ₜ[k] y) = _ from h1,
            show (p1DiagFD k).toDGA.idHom.toAlgebraHom y = y from rfl,
            show (tensorHomPair (p1PinFD k).toDGA.idHom (p1ForgetHom k)).toAlgebraHom _ = _ from h2]
          change aaProj k true false ((p1ForgetHom k).toAlgebraHom x ᵍ⊗ₜ[k] (p1ForgetHom k).toAlgebraHom y) = 0
          rw [aaProj_tmul, pinProj_true_p1ForgetHom]; simp [GradedTensorProduct.tmul]
    exact LinearMap.ext fun z ↦ by rw [← ofD.apply_symm_apply z]; exact LinearMap.congr_fun h (ofD.symm z)
  have hcomp2 : (psIncl2 k).comp inclD2 = psInclD k := by
    apply hDGA_ext; apply AlgHom.toLinearMap_injective
    have h : (((psIncl2 k).comp inclD2).toAlgebraHom.toLinearMap).comp ofD.toLinearMap =
        ((psInclD k).toAlgebraHom.toLinearMap).comp ofD.toLinearMap :=
      TensorProduct.ext' fun x y ↦ by
        refine PSAlg.ext_val (x := ((psIncl2 k).comp inclD2).toAlgebraHom (ofD (x ⊗ₜ[k] y)))
          (y := (psInclD k).toAlgebraHom (ofD (x ⊗ₜ[k] y))) ?_ rfl ?_ rfl rfl
        · change aaProj k false false ((tensorHomPair (p1ForgetHom k) (p1PinFD k).toDGA.idHom).toAlgebraHom
            (inclD2.toAlgebraHom (x ᵍ⊗ₜ[k] y : (p1DiagFD k).toDGA.grading ᵍ⊗[k] (p1DiagFD k).toDGA.grading))) =
            (tensorHomPair (p1ForgetHom k) (p1ForgetHom k)).toAlgebraHom (x ᵍ⊗ₜ[k] y)
          have h1 := DifferentialGradedAlgebra.tensorHomPair_tmul (p1DiagFD k).toDGA.idHom (p1ForgetHom k) x y
          have h2 := DifferentialGradedAlgebra.tensorHomPair_tmul (p1ForgetHom k) (p1PinFD k).toDGA.idHom
            x ((p1ForgetHom k).toAlgebraHom y)
          have h3 := DifferentialGradedAlgebra.tensorHomPair_tmul (p1ForgetHom k) (p1ForgetHom k) x y
          rw [show inclD2.toAlgebraHom (x ᵍ⊗ₜ[k] y) = _ from h1,
            show (p1DiagFD k).toDGA.idHom.toAlgebraHom x = x from rfl,
            show (tensorHomPair (p1ForgetHom k) (p1PinFD k).toDGA.idHom).toAlgebraHom _ = _ from h2,
            show (tensorHomPair (p1ForgetHom k) (p1ForgetHom k)).toAlgebraHom _ = _ from h3]
          change aaProj k false false ((p1ForgetHom k).toAlgebraHom x ᵍ⊗ₜ[k] (p1ForgetHom k).toAlgebraHom y) = _
          rw [aaProj_tmul, pinProj_false_p1ForgetHom, pinProj_false_p1ForgetHom]
        · change aaProj k false true ((tensorHomPair (p1ForgetHom k) (p1PinFD k).toDGA.idHom).toAlgebraHom
            (inclD2.toAlgebraHom (x ᵍ⊗ₜ[k] y : (p1DiagFD k).toDGA.grading ᵍ⊗[k] (p1DiagFD k).toDGA.grading))) = 0
          have h1 := DifferentialGradedAlgebra.tensorHomPair_tmul (p1DiagFD k).toDGA.idHom (p1ForgetHom k) x y
          have h2 := DifferentialGradedAlgebra.tensorHomPair_tmul (p1ForgetHom k) (p1PinFD k).toDGA.idHom
            x ((p1ForgetHom k).toAlgebraHom y)
          rw [show inclD2.toAlgebraHom (x ᵍ⊗ₜ[k] y) = _ from h1,
            show (p1DiagFD k).toDGA.idHom.toAlgebraHom x = x from rfl,
            show (tensorHomPair (p1ForgetHom k) (p1PinFD k).toDGA.idHom).toAlgebraHom _ = _ from h2]
          change aaProj k false true ((p1ForgetHom k).toAlgebraHom x ᵍ⊗ₜ[k] (p1ForgetHom k).toAlgebraHom y) = 0
          rw [aaProj_tmul, pinProj_true_p1ForgetHom]; simp [GradedTensorProduct.tmul]
    exact LinearMap.ext fun z ↦ by rw [← ofD.apply_symm_apply z]; exact LinearMap.congr_fun h (ofD.symm z)
  let MD := tensorObj (Bimodule.regular (psInclD k)) (restrictScalars (psInclD k) Y)
  let M1 := tensorObj (Bimodule.regular (psIncl1 k)) (restrictScalars (psIncl1 k) Y)
  let M2 := tensorObj (Bimodule.regular (psIncl2 k)) (restrictScalars (psIncl2 k) Y)
  let i1 := tensorBaseChangeMap k (psInclD k) (psIncl1 k) inclD1 hcomp1 Y
  let i2 := tensorBaseChangeMap k (psInclD k) (psIncl2 k) inclD2 hcomp2 Y
  let q1 := tensorActionCounit k (psIncl1 k) Y
  let q2 := tensorActionCounit k (psIncl2 k) Y
  let ι : MD ⟶ dgProdMod k M1 M2 :=
    { toFun := i1.toFun.prod (-i2.toFun)
      map_smul := fun x c ↦ Prod.ext (i1.map_smul x c) (by
        change -i2.toFun (letI := MD.rmodule; op c • x) = (letI := M2.rmodule; op c • (-i2.toFun x))
        rw [i2.map_smul]; letI := M2.rmodule; exact (smul_neg _ _).symm)
      map_grading := fun n x hx ↦ ⟨i1.map_grading n x hx, neg_mem (i2.map_grading n x hx)⟩
      map_d := LinearMap.ext fun x ↦ Prod.ext (LinearMap.congr_fun i1.map_d x) (by
        change -i2.toFun (MD.d x) = M2.d (-i2.toFun x)
        have hd : i2.toFun (MD.d x) = M2.d (i2.toFun x) := LinearMap.congr_fun i2.map_d x
        rw [map_neg, hd]) }
  let π : dgProdMod k M1 M2 ⟶ Y :=
    { toFun := q1.toFun.comp (LinearMap.fst k M1.M M2.M) + q2.toFun.comp (LinearMap.snd k M1.M M2.M)
      map_smul := fun p c ↦ by
        change q1.toFun (letI := M1.rmodule; op c • p.1) + q2.toFun (letI := M2.rmodule; op c • p.2) = _
        rw [q1.map_smul, q2.map_smul]; letI := Y.rmodule; exact (smul_add _ _ _).symm
      map_grading := fun n p hp ↦ add_mem (q1.map_grading n p.1 hp.1) (q2.map_grading n p.2 hp.2)
      map_d := LinearMap.ext fun p ↦ by
        change q1.toFun (M1.d p.1) + q2.toFun (M2.d p.2) = Y.d (q1.toFun p.1 + q2.toFun p.2)
        have h1 : q1.toFun (M1.d p.1) = Y.d (q1.toFun p.1) := LinearMap.congr_fun q1.map_d p.1
        have h2 : q2.toFun (M2.d p.2) = Y.d (q2.toFun p.2) := LinearMap.congr_fun q2.map_d p.2
        rw [map_add, h1, h2] }
  let pD : Y.M →ₗ[k] C.A →ₗ[k] MD.M := (tensorPure (Bimodule.regular (psInclD k)) (restrictScalars (psInclD k) Y)).toLinearMap
  let p1 : Y.M →ₗ[k] C.A →ₗ[k] M1.M := (tensorPure (Bimodule.regular (psIncl1 k)) (restrictScalars (psIncl1 k) Y)).toLinearMap
  let p2 : Y.M →ₗ[k] C.A →ₗ[k] M2.M := (tensorPure (Bimodule.regular (psIncl2 k)) (restrictScalars (psIncl2 k) Y)).toLinearMap
  let oneC : C.A := (1 : C.A)
  have hi1_p : ∀ (x : Y.M) (c : C.A), i1.toFun (pD x c) = p1 x c := tensorBaseChangeMap_pure k _ _ _ _ Y
  have hi2_p : ∀ (x : Y.M) (c : C.A), i2.toFun (pD x c) = p2 x c := tensorBaseChangeMap_pure k _ _ _ _ Y
  have hq1_p : ∀ (x : Y.M) (c : C.A), q1.toFun (p1 x c) = (letI := Y.rmodule; op c • x) := tensorActionCounit_pure k _ Y
  have hq2_p : ∀ (x : Y.M) (c : C.A), q2.toFun (p2 x c) = (letI := Y.rmodule; op c • x) := tensorActionCounit_pure k _ Y
  have hπι : ι ≫ π = 0 := DifferentialGradedModule.Hom.ext (tensorObj_linearMap_ext _ _ _ _ fun x c ↦ by
    let x' : Y.M := x; let c' : C.A := c
    change q1.toFun (i1.toFun (pD x' c')) + q2.toFun (-i2.toFun (pD x' c')) = 0
    rw [map_neg q2.toFun, hi1_p, hi2_p, hq1_p, hq2_p, add_neg_cancel])
  -- Complementary projections `pA` (keeps `j2, u21`) and `pB` (keeps `d0, j1, u12`).
  let pA : C.A →ₗ[k] C.A :=
    { toFun := fun (c : PSAlg k) ↦ (⟨0, 0, c.j2, 0, c.u21⟩ : PSAlg k)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let pB : C.A →ₗ[k] C.A :=
    { toFun := fun (c : PSAlg k) ↦ (⟨c.d0, c.j1, 0, c.u12, 0⟩ : PSAlg k)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hpAB : ∀ c : C.A, pB c + pA c = c := fun c ↦
    PSAlg.ext (x := pB c + pA c) (y := c) (add_zero _) (add_zero _) (zero_add _) (add_zero _) (zero_add _)
  let bilA : (restrictScalars (psIncl1 k) Y).M →ₗ[k] C.A →ₗ[k] (restrictScalars C.baseHom MD).M :=
    { toFun := fun x ↦ (pD x).comp pA
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun c ↦ by
        change pD (x₁ + x₂) (pA c) = pD x₁ (pA c) + pD x₂ (pA c)
        rw [map_add pD, LinearMap.add_apply]
      map_smul' := fun r x ↦ LinearMap.ext fun c ↦ by
        change pD (r • x) (pA c) = r • pD x (pA c)
        rw [map_smul pD, LinearMap.smul_apply] }
  let bilB : (restrictScalars (psIncl2 k) Y).M →ₗ[k] C.A →ₗ[k] (restrictScalars C.baseHom MD).M :=
    { toFun := fun x ↦ (pD x).comp pB
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun c ↦ by
        change pD (x₁ + x₂) (pB c) = pD x₁ (pB c) + pD x₂ (pB c)
        rw [map_add pD, LinearMap.add_apply]
      map_smul' := fun r x ↦ LinearMap.ext fun c ↦ by
        change pD (r • x) (pB c) = r • pD x (pB c)
        rw [map_smul pD, LinearMap.smul_apply] }
  obtain ⟨ρ1, hρ1_gr, hρ1_pure⟩ := exists_liftTensorGradedBil k (psIncl1 k) (restrictScalars (psIncl1 k) Y)
    (restrictScalars C.baseHom MD) bilA
    (fun p q x c hx hc ↦ (tensorPure (Bimodule.regular (psInclD k)) (restrictScalars (psInclD k) Y)).map_grading p q
      ⟨x, hx⟩ ⟨(pA c : PSAlg k), ⟨zero_mem _, zero_mem _, hc.2.2.1, zero_mem _, hc.2.2.2.2⟩⟩)
    (fun a x c ↦ by
      let x' : Y.M := x
      let d0 : D.A := (aaMapDEquivFF k).symm ((psIncl1 k).toAlgebraHom a).d0
      have hd0 : ((psInclD k).toAlgebraHom d0).d0.1 = ((psIncl1 k).toAlgebraHom a).d0.1 :=
        (aaMapDEquivFF_apply k d0).symm.trans (congrArg Subtype.val ((aaMapDEquivFF k).apply_symm_apply _))
      have hx_eq : (letI := Y.rmodule; op ((psIncl1 k).toAlgebraHom a) • x') =
          (letI := Y.rmodule; op ((psInclD k).toAlgebraHom d0) • x') := by
        rw [psGraphMod_act_eq_d0, psGraphMod_act_eq_d0, hd0]
      have hpA_eq : pA ((psIncl1 k).toAlgebraHom a * c) = (psInclD k).toAlgebraHom d0 * pA c := by
        refine PSAlg.ext_val (x := pA ((psIncl1 k).toAlgebraHom a * c)) (y := (psInclD k).toAlgebraHom d0 * pA c) ?_ ?_ ?_ ?_ ?_
        · change (0 : (p1AA k).A) = _ * 0; simp
        · change (0 : (p1AA k).A) = _ * 0 + 0 * 0; simp
        · change ((psIncl1 k).toAlgebraHom a).d0.1 * c.j2.1 + 0 * _ =
            ((psInclD k).toAlgebraHom d0).d0.1 * c.j2.1 + 0 * 0
          rw [hd0, zero_mul, zero_mul]
        · change (0 : (p1AA k).A) = _ * 0 + 0 * 0 + 0 * _; simp
        · change ((psIncl1 k).toAlgebraHom a).d0.1 * c.u21.1 + 0 * _ + 0 * _ =
            ((psInclD k).toAlgebraHom d0).d0.1 * c.u21.1 + 0 * _ + 0 * 0
          rw [hd0, zero_mul, zero_mul, zero_mul, zero_mul]
      change pD (letI := Y.rmodule; op ((psIncl1 k).toAlgebraHom a) • x') (pA c) =
        pD x' (pA ((psIncl1 k).toAlgebraHom a * c))
      rw [hx_eq, hpA_eq]; exact (tensorPure_balance_total k (psInclD k) Y x' d0 (pA c)).symm)
  obtain ⟨ρ2, hρ2_gr, hρ2_pure⟩ := exists_liftTensorGradedBil k (psIncl2 k) (restrictScalars (psIncl2 k) Y)
    (restrictScalars C.baseHom MD) bilB
    (fun p q x c hx hc ↦ (tensorPure (Bimodule.regular (psInclD k)) (restrictScalars (psInclD k) Y)).map_grading p q
      ⟨x, hx⟩ ⟨(pB c : PSAlg k), ⟨hc.1, hc.2.1, zero_mem _, hc.2.2.2.1, zero_mem _⟩⟩)
    (fun a x c ↦ by
      let x' : Y.M := x
      let d0 : D.A := (aaMapDEquivFF k).symm ((psIncl2 k).toAlgebraHom a).d0
      have hd0 : ((psInclD k).toAlgebraHom d0).d0.1 = ((psIncl2 k).toAlgebraHom a).d0.1 :=
        (aaMapDEquivFF_apply k d0).symm.trans (congrArg Subtype.val ((aaMapDEquivFF k).apply_symm_apply _))
      have hx_eq : (letI := Y.rmodule; op ((psIncl2 k).toAlgebraHom a) • x') =
          (letI := Y.rmodule; op ((psInclD k).toAlgebraHom d0) • x') := by
        rw [psGraphMod_act_eq_d0, psGraphMod_act_eq_d0, hd0]
      have hpB_eq : pB ((psIncl2 k).toAlgebraHom a * c) = (psInclD k).toAlgebraHom d0 * pB c := by
        refine PSAlg.ext_val (x := pB ((psIncl2 k).toAlgebraHom a * c)) (y := (psInclD k).toAlgebraHom d0 * pB c) ?_ ?_ ?_ ?_ ?_
        · change ((psIncl2 k).toAlgebraHom a).d0.1 * c.d0.1 = ((psInclD k).toAlgebraHom d0).d0.1 * c.d0.1
          rw [hd0]
        · change ((psIncl2 k).toAlgebraHom a).d0.1 * c.j1.1 + 0 * _ =
            ((psInclD k).toAlgebraHom d0).d0.1 * c.j1.1 + 0 * _
          rw [hd0, zero_mul, zero_mul]
        · change (0 : (p1AA k).A) = _ * 0 + 0 * _; simp
        · change ((psIncl2 k).toAlgebraHom a).d0.1 * c.u12.1 + 0 * _ + 0 * _ =
            ((psInclD k).toAlgebraHom d0).d0.1 * c.u12.1 + 0 * _ + 0 * _
          rw [hd0, zero_mul, zero_mul, zero_mul, zero_mul]
        · change (0 : (p1AA k).A) = _ * 0 + 0 * _ + 0 * _; simp
      change pD (letI := Y.rmodule; op ((psIncl2 k).toAlgebraHom a) • x') (pB c) =
        pD x' (pB ((psIncl2 k).toAlgebraHom a * c))
      rw [hx_eq, hpB_eq]; exact (tensorPure_balance_total k (psInclD k) Y x' d0 (pB c)).symm)
  have hρ1_p : ∀ (x : Y.M) (c : C.A), ρ1 (p1 x c) = pD x (pA c) := hρ1_pure
  have hρ2_p : ∀ (x : Y.M) (c : C.A), ρ2 (p2 x c) = pD x (pB c) := hρ2_pure
  let ρ : (dgProdMod k M1 M2).M →ₗ[k] MD.M :=
    ρ1.comp (LinearMap.fst k M1.M M2.M) - ρ2.comp (LinearMap.snd k M1.M M2.M)
  let σ : Y.M →ₗ[k] (dgProdMod k M1 M2).M := (p1.flip oneC).prod 0
  have hρ_ι : ∀ z : MD.M, ρ (ι.toFun z) = z := LinearMap.congr_fun (tensorObj_linearMap_ext _ _
    (ρ.comp ι.toFun) LinearMap.id fun x c ↦ by
      let x' : Y.M := x; let c' : C.A := c
      change ρ1 (i1.toFun (pD x' c')) - ρ2 (-i2.toFun (pD x' c')) = pD x' c'
      rw [map_neg ρ2, sub_neg_eq_add, hi1_p, hi2_p, hρ1_p, hρ2_p, ← map_add (pD x'), add_comm, hpAB])
  have hπ_σ : ∀ y : Y.M, π.toFun (σ y) = y := fun y ↦ by
    change q1.toFun (p1 y oneC) + q2.toFun 0 = y
    rw [hq1_p, map_zero q2.toFun, add_zero]; let := Y.rmodule; rw [MulOpposite.op_one, one_smul]
  -- Pure-tensor vanishing lemmas for `j1, u12` in `M1` and `j2, u21` in `M2`.
  have hkill_j1 : ∀ (x : Y.M) (t : aaSub k true false),
      p1 x (⟨0, t, 0, 0, 0⟩ : PSAlg k) = 0 := by
    intro x t
    have hsurj : ∃ a : C1.A, (psIncl1 k).toAlgebraHom a = (⟨0, t, 0, 0, 0⟩ : PSAlg k) := by
      let gAA : (p1AA k).A →ₗ[k] C1.A :=
        (GradedTensorProduct.of k (p1PinFD k).toDGA.grading (p1DiagFD k).toDGA.grading).toLinearMap.comp
          ((TensorProduct.map (pinProj k true) ((p1ForgetEquiv k).symm.toLinearMap.comp
            ((pinProj k false).codRestrict _ fun y ↦ ⟨y, rfl⟩))).comp (aaOf k).symm.toLinearMap)
      have hg : ∀ w : (p1AA k).A,
          (tensorHomPair (p1PinFD k).toDGA.idHom (p1ForgetHom k)).toAlgebraHom (gAA w) = aaProj k true false w :=
        aa_induction' k (P := fun w ↦ _)
          (fun u v hu hv ↦ by
            let m1 := (tensorHomPair (p1PinFD k).toDGA.idHom (p1ForgetHom k)).toAlgebraHom.toLinearMap
            let u' : C1.A := gAA u; let v' : C1.A := gAA v
            change m1 (gAA (u + v)) = aaProj k true false (u + v)
            rw [show gAA (u + v) = u' + v' from gAA.map_add u v,
              show m1 (u' + v') = m1 u' + m1 v' from m1.map_add u' v',
              map_add (aaProj k true false)]
            exact congrArg₂ (· + ·) hu hv)
          (fun u v ↦ by
            have hinv : (p1ForgetHom k).toAlgebraHom ((p1ForgetEquiv k).symm ⟨pinProj k false v, ⟨v, rfl⟩⟩) = pinProj k false v :=
              congrArg Subtype.val ((p1ForgetEquiv k).apply_symm_apply _)
            change (tensorHomPair (p1PinFD k).toDGA.idHom (p1ForgetHom k)).toAlgebraHom
              (pinProj k true u ᵍ⊗ₜ[k] (p1ForgetEquiv k).symm ⟨pinProj k false v, ⟨v, rfl⟩⟩ :
                (p1PinFD k).toDGA.grading ᵍ⊗[k] (p1DiagFD k).toDGA.grading) = aaProj k true false (aaOf k (u ⊗ₜ[k] v))
            rw [tensorHomPair_tmul]
            change aaOf k (pinProj k true u ⊗ₜ[k] (p1ForgetHom k).toAlgebraHom _) = aaProj k true false (aaOf k (u ⊗ₜ[k] v))
            rw [hinv, aaProj_tmul])
      refine ⟨gAA t.1, PSAlg.ext_val (x := (psIncl1 k).toAlgebraHom (gAA t.1)) (y := (⟨0, t, 0, 0, 0⟩ : PSAlg k)) ?_ ?_ rfl rfl rfl⟩
      · change aaProj k false false _ = 0
        rw [hg, show aaProj k true false t.1 = t.1 from @aaProj_eq_self_of_mem k _ true false _ t.2,
          @aaProj_eq_zero_of_ne k _ false false true false (by decide) _ t.2]
      · change aaProj k true false ((tensorHomPair (p1PinFD k).toDGA.idHom (p1ForgetHom k)).toAlgebraHom (gAA t.1)) = t.1
        rw [hg]
        have ht1 : aaProj k true false t.1 = t.1 := @aaProj_eq_self_of_mem k _ true false _ t.2
        rw [ht1, ht1]
    obtain ⟨a, ha⟩ := hsurj
    let el : C.A := (⟨0, t, 0, 0, 0⟩ : PSAlg k)
    change p1 x el = 0
    rw [← mul_one el, show el = (psIncl1 k).toAlgebraHom a from ha.symm,
      show p1 x ((psIncl1 k).toAlgebraHom a * (1 : C.A)) =
        p1 (letI := Y.rmodule; op ((psIncl1 k).toAlgebraHom a) • x) (1 : C.A) from
        tensorPure_balance_total k (psIncl1 k) Y x a (1 : C.A),
      show (psIncl1 k).toAlgebraHom a = el from ha,
      show (letI := Y.rmodule; op el • x) = 0 from psGraphMod_act_eq_zero_of_d0 k i el rfl x,
      map_zero p1, LinearMap.zero_apply]
  have hkill_j2 : ∀ (x : Y.M) (t : aaSub k false true),
      p2 x (⟨0, 0, t, 0, 0⟩ : PSAlg k) = 0 := by
    intro x t
    have hsurj : ∃ a : C2.A, (psIncl2 k).toAlgebraHom a = (⟨0, 0, t, 0, 0⟩ : PSAlg k) := by
      let gAA : (p1AA k).A →ₗ[k] C2.A :=
        (GradedTensorProduct.of k (p1DiagFD k).toDGA.grading (p1PinFD k).toDGA.grading).toLinearMap.comp
          ((TensorProduct.map ((p1ForgetEquiv k).symm.toLinearMap.comp
            ((pinProj k false).codRestrict _ fun y ↦ ⟨y, rfl⟩)) (pinProj k true)).comp (aaOf k).symm.toLinearMap)
      have hg : ∀ w : (p1AA k).A,
          (tensorHomPair (p1ForgetHom k) (p1PinFD k).toDGA.idHom).toAlgebraHom (gAA w) = aaProj k false true w :=
        aa_induction' k (P := fun w ↦ _)
          (fun u v hu hv ↦ by
            let m2 := (tensorHomPair (p1ForgetHom k) (p1PinFD k).toDGA.idHom).toAlgebraHom.toLinearMap
            let u' : C2.A := gAA u; let v' : C2.A := gAA v
            change m2 (gAA (u + v)) = aaProj k false true (u + v)
            rw [show gAA (u + v) = u' + v' from gAA.map_add u v,
              show m2 (u' + v') = m2 u' + m2 v' from m2.map_add u' v',
              map_add (aaProj k false true)]
            exact congrArg₂ (· + ·) hu hv)
          (fun u v ↦ by
            have hinv : (p1ForgetHom k).toAlgebraHom ((p1ForgetEquiv k).symm ⟨pinProj k false u, ⟨u, rfl⟩⟩) = pinProj k false u :=
              congrArg Subtype.val ((p1ForgetEquiv k).apply_symm_apply _)
            change (tensorHomPair (p1ForgetHom k) (p1PinFD k).toDGA.idHom).toAlgebraHom
              ((p1ForgetEquiv k).symm ⟨pinProj k false u, ⟨u, rfl⟩⟩ ᵍ⊗ₜ[k] pinProj k true v :
                (p1DiagFD k).toDGA.grading ᵍ⊗[k] (p1PinFD k).toDGA.grading) = aaProj k false true (aaOf k (u ⊗ₜ[k] v))
            rw [tensorHomPair_tmul]
            change aaOf k ((p1ForgetHom k).toAlgebraHom _ ⊗ₜ[k] pinProj k true v) = aaProj k false true (aaOf k (u ⊗ₜ[k] v))
            rw [hinv, aaProj_tmul])
      refine ⟨gAA t.1, PSAlg.ext_val (x := (psIncl2 k).toAlgebraHom (gAA t.1)) (y := (⟨0, 0, t, 0, 0⟩ : PSAlg k)) ?_ rfl ?_ rfl rfl⟩
      · change aaProj k false false _ = 0
        rw [hg, show aaProj k false true t.1 = t.1 from @aaProj_eq_self_of_mem k _ false true _ t.2,
          @aaProj_eq_zero_of_ne k _ false false false true (by decide) _ t.2]
      · change aaProj k false true ((tensorHomPair (p1ForgetHom k) (p1PinFD k).toDGA.idHom).toAlgebraHom (gAA t.1)) = t.1
        rw [hg]
        have ht1 : aaProj k false true t.1 = t.1 := @aaProj_eq_self_of_mem k _ false true _ t.2
        rw [ht1, ht1]
    obtain ⟨a, ha⟩ := hsurj
    let el : C.A := (⟨0, 0, t, 0, 0⟩ : PSAlg k)
    change p2 x el = 0
    rw [← mul_one el, show el = (psIncl2 k).toAlgebraHom a from ha.symm,
      show p2 x ((psIncl2 k).toAlgebraHom a * (1 : C.A)) =
        p2 (letI := Y.rmodule; op ((psIncl2 k).toAlgebraHom a) • x) (1 : C.A) from
        tensorPure_balance_total k (psIncl2 k) Y x a (1 : C.A),
      show (psIncl2 k).toAlgebraHom a = el from ha,
      show (letI := Y.rmodule; op el • x) = 0 from psGraphMod_act_eq_zero_of_d0 k i el rfl x,
      map_zero p2, LinearMap.zero_apply]
  have hkill_u12 : ∀ (x : Y.M) (t : aaSub k true true),
      p1 x (⟨0, 0, 0, t, 0⟩ : PSAlg k) = 0 := by
    intro x t
    obtain ⟨w, rfl⟩ := (aaSubTT_mul_bijective k).2 t
    induction w using TensorProduct.inductionOn with
    | add w₁ w₂ h₁ h₂ =>
      let s₁ : C.A := (⟨0, 0, 0, aaSubTTMul k w₁, 0⟩ : PSAlg k)
      let s₂ : C.A := (⟨0, 0, 0, aaSubTTMul k w₂, 0⟩ : PSAlg k)
      have hadd : ((⟨0, 0, 0, aaSubTTMul k (w₁ + w₂), 0⟩ : PSAlg k) : C.A) = s₁ + s₂ := by
        rw [map_add (aaSubTTMul k)]; rfl
      exact (congrArg (p1 x) hadd).trans (((p1 x).map_add s₁ s₂).trans (by rw [h₁, h₂, add_zero]))
    | tmul u v =>
      let eta1C : C1.A := (p1Eta k ᵍ⊗ₜ[k] (1 : (p1DiagFD k).toDGA.A) :
        (p1PinFD k).toDGA.grading ᵍ⊗[k] (p1DiagFD k).toDGA.grading)
      let a1 : C1.A := inclD1.toAlgebraHom u.1 * eta1C
      let mapD := (tensorHomPair (p1ForgetHom k) (p1ForgetHom k)).toAlgebraHom
      have ha1_eq : (psIncl1 k).toAlgebraHom a1 =
          (⟨0, PSAlg.aaSubMk k true false (mapD u.1 * aaOf k (p1Eta k ⊗ₜ[k] 1)), 0, 0, 0⟩ : PSAlg k) := by
        dsimp only [a1]
        rw [map_mul, show (psIncl1 k).toAlgebraHom (inclD1.toAlgebraHom u.1) = (psInclD k).toAlgebraHom u.1 from
          congrArg (fun g : D.Hom C ↦ g.toAlgebraHom u.1) hcomp1,
          show (psIncl1 k).toAlgebraHom eta1C = psEta1 k from psIncl1_eta k]
        refine PSAlg.ext_val (x := (psInclD k).toAlgebraHom u.1 * psEta1 k) (y := _) ?_ ?_ ?_ ?_ ?_
        · change mapD u.1 * 0 = 0; exact mul_zero _
        · have hmem : aaOf k (p1Eta k ⊗ₜ[k] 1) ∈ aaSub k true false := by
            rw [mem_aaSub_iff]; change aaProj k true false (p1Eta k ᵍ⊗ₜ[k] 1) = _
            rw [aaProj_tmul, p1Eta_pinProj, pinProj_one]; rfl
          have hprod := aaSub_mul_ff_tf k (mapD_mem_aaSubFF k u.1) hmem
          change mapD u.1 * (psEta1 k).j1.1 + 0 * 0 = aaProj k true false (mapD u.1 * aaOf k (p1Eta k ⊗ₜ[k] 1))
          rw [zero_mul, add_zero, @aaProj_eq_self_of_mem k _ true false _ hprod]; rfl
        · change mapD u.1 * 0 + 0 * 0 = 0; simp
        · change mapD u.1 * 0 + 0 * 0 + 0 * 0 = 0; simp
        · change mapD u.1 * 0 + 0 * 0 + 0 * (psEta1 k).j1.1 = 0; simp
      let r1 : C.A := (⟨0, 0, PSAlg.aaSubMk k false true (aaOf k (1 ⊗ₜ[k] p1Eta k) * mapD v.1), 0, 0⟩ : PSAlg k)
      have hfac : ((⟨0, 0, 0, aaSubTTMul k (u ⊗ₜ[k] v), 0⟩ : PSAlg k) : C.A) =
          (psIncl1 k).toAlgebraHom a1 * r1 := by
        rw [ha1_eq]
        refine PSAlg.ext_val (x := _) (y := _) ?_ ?_ ?_ ?_ ?_
        · change (0 : (p1AA k).A) = 0 * 0; exact (mul_zero _).symm
        · change (0 : (p1AA k).A) = 0 * 0 + _ * 0; simp
        · change (0 : (p1AA k).A) = 0 * _ + 0 * 0; simp
        · have hm1 : mapD u.1 * aaOf k (p1Eta k ⊗ₜ[k] 1) ∈ aaSub k true false :=
            aaSub_mul_ff_tf k (mapD_mem_aaSubFF k u.1) (by
              rw [mem_aaSub_iff]; change aaProj k true false (p1Eta k ᵍ⊗ₜ[k] 1) = _
              rw [aaProj_tmul, p1Eta_pinProj, pinProj_one]; rfl)
          have hm2 : aaOf k (1 ⊗ₜ[k] p1Eta k) * mapD v.1 ∈ aaSub k false true :=
            aaSub_mul_ft_ff k (by
              rw [mem_aaSub_iff]; change aaProj k false true (1 ᵍ⊗ₜ[k] p1Eta k) = _
              rw [aaProj_tmul, p1Eta_pinProj, pinProj_one]; rfl) (mapD_mem_aaSubFF k v.1)
          change mapD u.1 * p1EtaEta k * mapD v.1 =
            0 * 0 + 0 * 0 + aaProj k true false _ * aaProj k false true _
          rw [zero_mul, zero_add, zero_add, @aaProj_eq_self_of_mem k _ true false _ hm1,
            @aaProj_eq_self_of_mem k _ false true _ hm2]
          have hee : aaOf k (p1Eta k ⊗ₜ[k] 1) * aaOf k (1 ⊗ₜ[k] p1Eta k) = p1EtaEta k := by
            rw [gradedTensor_tmul_mul_tmul k _ ⟨1, SetLike.GradedOne.one_mem⟩ ⟨1, SetLike.GradedOne.one_mem⟩ _,
              mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul, mul_one, one_mul]; rfl
          rw [← hee]; simp only [mul_assoc]
        · change (0 : (p1AA k).A) = 0 * 0 + 0 * 0 + 0 * 0; simp
      let l1 : C.A := (psIncl1 k).toAlgebraHom a1
      rw [hfac, show p1 x (l1 * r1) = p1 (letI := Y.rmodule; op l1 • x) r1 from
          tensorPure_balance_total k (psIncl1 k) Y x a1 r1,
        show (letI := Y.rmodule; op l1 • x) = 0 from
          psGraphMod_act_eq_zero_of_d0 k i l1 (congrArg (fun z : PSAlg k ↦ z.d0) ha1_eq) x,
        map_zero p1, LinearMap.zero_apply]
  have hkill_u21 : ∀ (x : Y.M) (t : aaSub k true true),
      p2 x (⟨0, 0, 0, 0, t⟩ : PSAlg k) = 0 := by
    intro x t
    obtain ⟨w, rfl⟩ := (aaSubTT_mul_bijective k).2 t
    induction w using TensorProduct.inductionOn with
    | add w₁ w₂ h₁ h₂ =>
      let s₁ : C.A := (⟨0, 0, 0, 0, aaSubTTMul k w₁⟩ : PSAlg k)
      let s₂ : C.A := (⟨0, 0, 0, 0, aaSubTTMul k w₂⟩ : PSAlg k)
      have hadd : ((⟨0, 0, 0, 0, aaSubTTMul k (w₁ + w₂)⟩ : PSAlg k) : C.A) = s₁ + s₂ := by
        rw [map_add (aaSubTTMul k)]; rfl
      exact (congrArg (p2 x) hadd).trans (((p2 x).map_add s₁ s₂).trans (by rw [h₁, h₂, add_zero]))
    | tmul u v =>
      let eta2C : C2.A := ((1 : (p1DiagFD k).toDGA.A) ᵍ⊗ₜ[k] p1Eta k :
        (p1DiagFD k).toDGA.grading ᵍ⊗[k] (p1PinFD k).toDGA.grading)
      let a2 : C2.A := inclD2.toAlgebraHom u.1 * eta2C
      let mapD := (tensorHomPair (p1ForgetHom k) (p1ForgetHom k)).toAlgebraHom
      have ha2_eq : (psIncl2 k).toAlgebraHom a2 =
          (⟨0, 0, PSAlg.aaSubMk k false true (mapD u.1 * aaOf k (1 ⊗ₜ[k] p1Eta k)), 0, 0⟩ : PSAlg k) := by
        dsimp only [a2]
        rw [map_mul, show (psIncl2 k).toAlgebraHom (inclD2.toAlgebraHom u.1) = (psInclD k).toAlgebraHom u.1 from
          congrArg (fun g : D.Hom C ↦ g.toAlgebraHom u.1) hcomp2,
          show (psIncl2 k).toAlgebraHom eta2C = psEta2 k from psIncl2_eta k]
        refine PSAlg.ext_val (x := (psInclD k).toAlgebraHom u.1 * psEta2 k) (y := _) ?_ ?_ ?_ ?_ ?_
        · change mapD u.1 * 0 = 0; exact mul_zero _
        · change mapD u.1 * 0 + 0 * 0 = 0; simp
        · have hmem : aaOf k (1 ⊗ₜ[k] p1Eta k) ∈ aaSub k false true := by
            rw [mem_aaSub_iff]; change aaProj k false true (1 ᵍ⊗ₜ[k] p1Eta k) = _
            rw [aaProj_tmul, p1Eta_pinProj, pinProj_one]; rfl
          have hprod := aaSub_mul_ff_ft k (mapD_mem_aaSubFF k u.1) hmem
          change mapD u.1 * (psEta2 k).j2.1 + 0 * 0 = aaProj k false true (mapD u.1 * aaOf k (1 ⊗ₜ[k] p1Eta k))
          rw [zero_mul, add_zero, @aaProj_eq_self_of_mem k _ false true _ hprod]; rfl
        · change mapD u.1 * 0 + 0 * 0 + 0 * (psEta2 k).j2.1 = 0; simp
        · change mapD u.1 * 0 + 0 * 0 + 0 * 0 = 0; simp
      let r2 : C.A := (⟨0, PSAlg.aaSubMk k true false (-(aaOf k (p1Eta k ⊗ₜ[k] 1) * mapD v.1)), 0, 0, 0⟩ : PSAlg k)
      have hfac : ((⟨0, 0, 0, 0, aaSubTTMul k (u ⊗ₜ[k] v)⟩ : PSAlg k) : C.A) =
          (psIncl2 k).toAlgebraHom a2 * r2 := by
        rw [ha2_eq]
        refine PSAlg.ext_val (x := _) (y := _) ?_ ?_ ?_ ?_ ?_
        · change (0 : (p1AA k).A) = 0 * 0; exact (mul_zero _).symm
        · change (0 : (p1AA k).A) = 0 * _ + 0 * 0; simp
        · change (0 : (p1AA k).A) = 0 * 0 + _ * 0; simp
        · change (0 : (p1AA k).A) = 0 * 0 + 0 * 0 + 0 * 0; simp
        · have hm1 : mapD u.1 * aaOf k (1 ⊗ₜ[k] p1Eta k) ∈ aaSub k false true :=
            aaSub_mul_ff_ft k (mapD_mem_aaSubFF k u.1) (by
              rw [mem_aaSub_iff]; change aaProj k false true (1 ᵍ⊗ₜ[k] p1Eta k) = _
              rw [aaProj_tmul, p1Eta_pinProj, pinProj_one]; rfl)
          have hm2 : -(aaOf k (p1Eta k ⊗ₜ[k] 1) * mapD v.1) ∈ aaSub k true false :=
            neg_mem (aaSub_mul_tf_ff k (by
              rw [mem_aaSub_iff]; change aaProj k true false (p1Eta k ᵍ⊗ₜ[k] 1) = _
              rw [aaProj_tmul, p1Eta_pinProj, pinProj_one]; rfl) (mapD_mem_aaSubFF k v.1))
          change mapD u.1 * p1EtaEta k * mapD v.1 =
            0 * 0 + 0 * 0 + aaProj k false true _ * aaProj k true false _
          rw [zero_mul, zero_add, zero_add, @aaProj_eq_self_of_mem k _ false true _ hm1,
            @aaProj_eq_self_of_mem k _ true false _ hm2]
          have hee : aaOf k (1 ⊗ₜ[k] p1Eta k) * aaOf k (p1Eta k ⊗ₜ[k] 1) = -p1EtaEta k := by
            rw [gradedTensor_tmul_mul_tmul k _ ⟨p1Eta k, p1Eta_mem_grading k⟩ ⟨p1Eta k, p1Eta_mem_grading k⟩ _,
              show ((-1 : ℤ) * -1).negOnePow = -1 by decide, Units.val_neg, Units.val_one, neg_one_zsmul,
              mul_one, one_mul]; rfl
          rw [show p1EtaEta k = -(aaOf k (1 ⊗ₜ[k] p1Eta k) * aaOf k (p1Eta k ⊗ₜ[k] 1)) by rw [hee, neg_neg]]
          simp only [mul_neg, neg_mul, mul_assoc]
      let l2 : C.A := (psIncl2 k).toAlgebraHom a2
      rw [hfac, show p2 x (l2 * r2) = p2 (letI := Y.rmodule; op l2 • x) r2 from
          tensorPure_balance_total k (psIncl2 k) Y x a2 r2,
        show (letI := Y.rmodule; op l2 • x) = 0 from
          psGraphMod_act_eq_zero_of_d0 k i l2 (congrArg (fun z : PSAlg k ↦ z.d0) ha2_eq) x,
        map_zero p2, LinearMap.zero_apply]
  have hpB_M1 : ∀ (x : Y.M) (c : C.A),
      p1 (letI := Y.rmodule; op c • x) oneC = p1 x (pB c) := by
    intro x c
    let c' : PSAlg k := c
    let d0 : D.A := (aaMapDEquivFF k).symm c'.d0
    have hd0 : (psInclD k).toAlgebraHom d0 = (⟨c'.d0, 0, 0, 0, 0⟩ : PSAlg k) :=
      PSAlg.ext_val ((aaMapDEquivFF_apply k d0).symm.trans (congrArg Subtype.val ((aaMapDEquivFF k).apply_symm_apply _)))
        rfl rfl rfl rfl
    let e0 : C.A := (⟨c'.d0, 0, 0, 0, 0⟩ : PSAlg k)
    let e1 : C.A := (⟨0, c'.j1, 0, 0, 0⟩ : PSAlg k)
    let e2 : C.A := (⟨0, 0, 0, c'.u12, 0⟩ : PSAlg k)
    have hsplit : pB c = e0 + e1 + e2 :=
      PSAlg.ext_val (x := pB c) (y := e0 + e1 + e2)
        (by change c'.d0.1 = c'.d0.1 + 0 + 0; simp)
        (by change c'.j1.1 = 0 + c'.j1.1 + 0; simp)
        (by change (0 : (p1AA k).A) = 0 + 0 + 0; simp)
        (by change c'.u12.1 = 0 + 0 + c'.u12.1; simp)
        (by change (0 : (p1AA k).A) = 0 + 0 + 0; simp)
    rw [hsplit, (p1 x).map_add, (p1 x).map_add, hkill_j1, hkill_u12, add_zero, add_zero,
      show e0 = (psInclD k).toAlgebraHom d0 from hd0.symm,
      show (psInclD k).toAlgebraHom d0 = (psIncl1 k).toAlgebraHom (inclD1.toAlgebraHom d0) * oneC from by
        rw [show oneC = 1 from rfl, mul_one]; exact (congrArg (fun g : D.Hom C ↦ g.toAlgebraHom d0) hcomp1).symm,
      show p1 x ((psIncl1 k).toAlgebraHom (inclD1.toAlgebraHom d0) * oneC) =
        p1 (letI := Y.rmodule; op ((psIncl1 k).toAlgebraHom (inclD1.toAlgebraHom d0)) • x) oneC from
        tensorPure_balance_total k (psIncl1 k) Y x (inclD1.toAlgebraHom d0) oneC,
      show (psIncl1 k).toAlgebraHom (inclD1.toAlgebraHom d0) = (psInclD k).toAlgebraHom d0 from
        congrArg (fun g : D.Hom C ↦ g.toAlgebraHom d0) hcomp1,
      show (psInclD k).toAlgebraHom d0 = e0 from hd0]
    exact congrArg (fun z : Y.M ↦ p1 z oneC)
      ((psGraphMod_act_eq_d0 k i c x).trans (psGraphMod_act_eq_d0 k i e0 x).symm)
  have hpA_M2 : ∀ (x : Y.M) (c : C.A), p2 x (pA c) = 0 := by
    intro x c
    let c' : PSAlg k := c
    let f1 : C.A := (⟨0, 0, c'.j2, 0, 0⟩ : PSAlg k)
    let f2 : C.A := (⟨0, 0, 0, 0, c'.u21⟩ : PSAlg k)
    have hsplit : pA c = f1 + f2 :=
      PSAlg.ext_val (x := pA c) (y := f1 + f2)
        (by change (0 : (p1AA k).A) = 0 + 0; simp)
        (by change (0 : (p1AA k).A) = 0 + 0; simp)
        (by change c'.j2.1 = c'.j2.1 + 0; simp)
        (by change (0 : (p1AA k).A) = 0 + 0; simp)
        (by change c'.u21.1 = 0 + c'.u21.1; simp)
    rw [hsplit, (p2 x).map_add, hkill_j2, hkill_u21, add_zero]
  have hsum : ∀ p : (dgProdMod k M1 M2).M, σ (π.toFun p) + ι.toFun (ρ p) = p := by
    let F := (σ.comp π.toFun + ι.toFun.comp ρ)
    have hL : F.comp (LinearMap.inl k M1.M M2.M) = LinearMap.inl k M1.M M2.M :=
      tensorObj_linearMap_ext _ _ _ _ fun x c ↦ by
        let x' : Y.M := x; let c' : C.A := c
        exact Prod.ext (by
          change p1 (q1.toFun (p1 x' c') + q2.toFun 0) oneC + i1.toFun (ρ1 (p1 x' c') - ρ2 0) = p1 x' c'
          rw [map_zero q2.toFun, map_zero ρ2, add_zero, sub_zero, hq1_p, hρ1_p, hi1_p, hpB_M1, ← (p1 x').map_add, hpAB]) (by
          change 0 + -i2.toFun (ρ1 (p1 x' c') - ρ2 0) = 0
          rw [map_zero ρ2, sub_zero, zero_add, hρ1_p, hi2_p, hpA_M2, neg_zero])
    have hR : F.comp (LinearMap.inr k M1.M M2.M) = LinearMap.inr k M1.M M2.M :=
      tensorObj_linearMap_ext _ _ _ _ fun x c ↦ by
        let x' : Y.M := x; let c' : C.A := c
        exact Prod.ext (by
          change p1 (q1.toFun 0 + q2.toFun (p2 x' c')) oneC + i1.toFun (ρ1 0 - ρ2 (p2 x' c')) = 0
          rw [map_zero q1.toFun, map_zero ρ1, zero_add, zero_sub, map_neg i1.toFun, hq2_p, hρ2_p, hi1_p, hpB_M1, add_neg_cancel]) (by
          change 0 + -i2.toFun (ρ1 0 - ρ2 (p2 x' c')) = p2 x' c'
          rw [map_zero ρ1, zero_sub, zero_add, map_neg i2.toFun, neg_neg, hρ2_p, hi2_p,
            ← add_zero (p2 x' (pB c')), ← hpA_M2 x' c', ← (p2 x').map_add, hpAB])
    intro p
    rw [show p = (p.1, 0) + (0, p.2) from Prod.ext (add_zero _).symm (zero_add _).symm]
    exact (map_add F (p.1, 0) (0, p.2)).trans (congrArg₂ (· + ·) (LinearMap.congr_fun hL p.1) (LinearMap.congr_fun hR p.2))
  obtain ⟨δ, hT⟩ := exists_distTriang_of_shortExact ι π hπι
    (fun z₁ z₂ h ↦ by rw [← hρ_ι z₁, ← hρ_ι z₂, h])
    (fun n y hy ↦ ⟨σ y, ⟨(by
      have h1C : oneC ∈ (Bimodule.regular (psIncl1 k)).rightModule.grading 0 :=
        (SetLike.GradedOne.one_mem : (1 : C.A) ∈ C.grading 0)
      have h := (tensorPure (Bimodule.regular (psIncl1 k)) (restrictScalars (psIncl1 k) Y)).map_grading n 0 ⟨y, hy⟩ ⟨oneC, h1C⟩
      rwa [add_zero] at h), zero_mem _⟩, hπ_σ y⟩)
    (fun n p hp hπp ↦ ⟨ρ p, sub_mem (hρ1_gr n p.1 hp.1) (hρ2_gr n p.2 hp.2),
      by have := hsum p; rw [hπp, map_zero, zero_add] at this; exact this⟩)
  -- Vanishing on `MD` (in degree `l + 1`) and `M1, M2` (in degree `l`) via Künneth.
  have hvanD : ∀ s : ℤ, Subsingleton ((toD k C).obj MD ⟶ ((toD k C).obj Yj)⟦s⟧) := fun s ↦ by
    have hcompD : (psProjAA k).comp (psInclD k) = tensorHomPair (p1ForgetHom k) (p1ForgetHom k) := by
      apply hDGA_ext; apply AlgHom.toLinearMap_injective
      exact LinearMap.ext fun z ↦ by
        change (tensorHomPair _ _).toAlgebraHom z + 0 + 0 + 0 + 0 = _; simp only [add_zero]; rfl
    let eI : restrictScalars (psInclD k) Y ≅ dgExtModule (graphModDiag k i) (graphModDiag k i) :=
      eqToIso (by change restrictScalars ((psProjAA k).comp (psInclD k)) _ = _; rw [hcompD]; rfl) ≪≫
        restrictPairDgExtIso k (p1ForgetHom k) (p1ForgetHom k) (graphModPin k i) (graphModPin k i) ≪≫
        dgExtModuleIso (restrictForgetGraphModIso k i) (restrictForgetGraphModIso k i)
    let eJ : restrictScalars (psInclD k) Yj ≅ dgExtModule (graphModDiag k j) (graphModDiag k j) :=
      eqToIso (by change restrictScalars ((psProjAA k).comp (psInclD k)) _ = _; rw [hcompD]; rfl) ≪≫
        restrictPairDgExtIso k (p1ForgetHom k) (p1ForgetHom k) (graphModPin k j) (graphModPin k j) ≪≫
        dgExtModuleIso (restrictForgetGraphModIso k j) (restrictForgetGraphModIso k j)
    have hK := extHom_subsingleton_of_left k (p1DiagFD k) (p1DiagFD k)
      (fun q hq ↦ (instP1DiagFDSupported k).grading_eq_bot q (Or.inr hq))
      (fun q hq ↦ (instP1DiagFDSupported k).grading_eq_bot q (Or.inr hq))
      (graphModDiag k i) (graphModDiag k j) (graphModDiag k i) (graphModDiag k j)
      ⟨0, 1, fun q hq ↦ graphModDiag_grading_eq_bot k i (by omega) (by omega)⟩
      ⟨0, 1, fun q hq ↦ graphModDiag_grading_eq_bot k i (by omega) (by omega)⟩
      ⟨0, 1, fun q hq ↦ graphModDiag_grading_eq_bot k j (by omega) (by omega)⟩
      (fun m ↦ graphModDiag_hom_subsingleton_ne k hij m) s
    let eBC := derivedBaseChangeHomEquiv k (psInclD k) (tensorPreservesQuasiIso_psInclD k)
      (restrictScalars (psInclD k) Y) Yj s
    refine ⟨fun a b ↦ eBC.symm.injective ?_⟩
    have h : (toD k D).map eI.inv ≫ eBC.symm a ≫ (CategoryTheory.shiftFunctor _ s).map ((toD k D).map eJ.hom) =
        (toD k D).map eI.inv ≫ eBC.symm b ≫ (CategoryTheory.shiftFunctor _ s).map ((toD k D).map eJ.hom) := hK.elim _ _
    exact (cancel_mono ((CategoryTheory.shiftFunctor _ s).mapIso ((toD k D).mapIso eJ)).hom).mp
      ((cancel_epi ((toD k D).mapIso eI).inv).mp h)
  have hvan1 : Subsingleton ((toD k C).obj M1 ⟶ ((toD k C).obj Yj)⟦l⟧) := by
    have hcomp1' : (psProjAA k).comp (psIncl1 k) = tensorHomPair (p1PinFD k).toDGA.idHom (p1ForgetHom k) := by
      apply hDGA_ext; apply AlgHom.toLinearMap_injective
      exact LinearMap.ext fun z ↦ by
        change aaProj k false false _ + aaProj k true false _ + 0 + 0 + 0 = _
        rw [add_zero, add_zero, add_zero]
        have hs := aaProj_sum k ((tensorHomPair (p1PinFD k).toDGA.idHom (p1ForgetHom k)).toAlgebraHom z)
        rw [map1_zero_right k z false, map1_zero_right k z true, add_zero, add_zero] at hs
        exact hs
    let eI : restrictScalars (psIncl1 k) Y ≅ dgExtModule (graphModPin k i) (graphModDiag k i) :=
      eqToIso (by change restrictScalars ((psProjAA k).comp (psIncl1 k)) _ = _; rw [hcomp1']; rfl) ≪≫
        restrictPairDgExtIso k (p1PinFD k).toDGA.idHom (p1ForgetHom k) (graphModPin k i) (graphModPin k i) ≪≫
        dgExtModuleIso (Iso.refl _) (restrictForgetGraphModIso k i)
    let eJ : restrictScalars (psIncl1 k) Yj ≅ dgExtModule (graphModPin k j) (graphModDiag k j) :=
      eqToIso (by change restrictScalars ((psProjAA k).comp (psIncl1 k)) _ = _; rw [hcomp1']; rfl) ≪≫
        restrictPairDgExtIso k (p1PinFD k).toDGA.idHom (p1ForgetHom k) (graphModPin k j) (graphModPin k j) ≪≫
        dgExtModuleIso (Iso.refl _) (restrictForgetGraphModIso k j)
    have hK := extHom_subsingleton_of_right k (p1PinFD k) (p1DiagFD k)
      (fun q hq ↦ (instP1PinFDSupported k).grading_eq_bot q (Or.inr hq))
      (fun q hq ↦ (instP1DiagFDSupported k).grading_eq_bot q (Or.inr hq))
      (graphModPin k i) (graphModPin k j) (graphModDiag k i) (graphModDiag k j)
      ⟨0, 1, fun q hq ↦ graphModPin_grading_eq_bot k i (by omega) (by omega)⟩
      ⟨0, 1, fun q hq ↦ graphModDiag_grading_eq_bot k i (by omega) (by omega)⟩
      ⟨0, 1, fun q hq ↦ graphModPin_grading_eq_bot k j (by omega) (by omega)⟩
      (fun m ↦ graphModDiag_hom_subsingleton_ne k hij m) l
    let eBC := derivedBaseChangeHomEquiv k (psIncl1 k) (tensorPreservesQuasiIso_psIncl1 k)
      (restrictScalars (psIncl1 k) Y) Yj l
    refine ⟨fun a b ↦ eBC.symm.injective ?_⟩
    have h : (toD k C1).map eI.inv ≫ eBC.symm a ≫ (CategoryTheory.shiftFunctor _ l).map ((toD k C1).map eJ.hom) =
        (toD k C1).map eI.inv ≫ eBC.symm b ≫ (CategoryTheory.shiftFunctor _ l).map ((toD k C1).map eJ.hom) := hK.elim _ _
    exact (cancel_mono ((CategoryTheory.shiftFunctor _ l).mapIso ((toD k C1).mapIso eJ)).hom).mp
      ((cancel_epi ((toD k C1).mapIso eI).inv).mp h)
  have hvan2 : Subsingleton ((toD k C).obj M2 ⟶ ((toD k C).obj Yj)⟦l⟧) := by
    have hcomp2' : (psProjAA k).comp (psIncl2 k) = tensorHomPair (p1ForgetHom k) (p1PinFD k).toDGA.idHom := by
      apply hDGA_ext; apply AlgHom.toLinearMap_injective
      exact LinearMap.ext fun z ↦ by
        change aaProj k false false _ + 0 + aaProj k false true _ + 0 + 0 = _
        rw [add_zero, add_zero, add_zero]
        have hs := aaProj_sum k ((tensorHomPair (p1ForgetHom k) (p1PinFD k).toDGA.idHom).toAlgebraHom z)
        rw [map2_zero_left k z false, map2_zero_left k z true, add_zero, add_zero] at hs
        exact hs
    let eI : restrictScalars (psIncl2 k) Y ≅ dgExtModule (graphModDiag k i) (graphModPin k i) :=
      eqToIso (by change restrictScalars ((psProjAA k).comp (psIncl2 k)) _ = _; rw [hcomp2']; rfl) ≪≫
        restrictPairDgExtIso k (p1ForgetHom k) (p1PinFD k).toDGA.idHom (graphModPin k i) (graphModPin k i) ≪≫
        dgExtModuleIso (restrictForgetGraphModIso k i) (Iso.refl _)
    let eJ : restrictScalars (psIncl2 k) Yj ≅ dgExtModule (graphModDiag k j) (graphModPin k j) :=
      eqToIso (by change restrictScalars ((psProjAA k).comp (psIncl2 k)) _ = _; rw [hcomp2']; rfl) ≪≫
        restrictPairDgExtIso k (p1ForgetHom k) (p1PinFD k).toDGA.idHom (graphModPin k j) (graphModPin k j) ≪≫
        dgExtModuleIso (restrictForgetGraphModIso k j) (Iso.refl _)
    have hK := extHom_subsingleton_of_left k (p1DiagFD k) (p1PinFD k)
      (fun q hq ↦ (instP1DiagFDSupported k).grading_eq_bot q (Or.inr hq))
      (fun q hq ↦ (instP1PinFDSupported k).grading_eq_bot q (Or.inr hq))
      (graphModDiag k i) (graphModDiag k j) (graphModPin k i) (graphModPin k j)
      ⟨0, 1, fun q hq ↦ graphModDiag_grading_eq_bot k i (by omega) (by omega)⟩
      ⟨0, 1, fun q hq ↦ graphModPin_grading_eq_bot k i (by omega) (by omega)⟩
      ⟨0, 1, fun q hq ↦ graphModPin_grading_eq_bot k j (by omega) (by omega)⟩
      (fun m ↦ graphModDiag_hom_subsingleton_ne k hij m) l
    let eBC := derivedBaseChangeHomEquiv k (psIncl2 k) (tensorPreservesQuasiIso_psIncl2 k)
      (restrictScalars (psIncl2 k) Y) Yj l
    refine ⟨fun a b ↦ eBC.symm.injective ?_⟩
    have h : (toD k C2).map eI.inv ≫ eBC.symm a ≫ (CategoryTheory.shiftFunctor _ l).map ((toD k C2).map eJ.hom) =
        (toD k C2).map eI.inv ≫ eBC.symm b ≫ (CategoryTheory.shiftFunctor _ l).map ((toD k C2).map eJ.hom) := hK.elim _ _
    exact (cancel_mono ((CategoryTheory.shiftFunctor _ l).mapIso ((toD k C2).mapIso eJ)).hom).mp
      ((cancel_epi ((toD k C2).mapIso eI).inv).mp h)
  have hvan12 : Subsingleton ((toD k C).obj (dgProdMod k M1 M2) ⟶ ((toD k C).obj Yj)⟦l⟧) := by
    let inl : M1 ⟶ dgProdMod k M1 M2 :=
      { toFun := LinearMap.inl k M1.M M2.M
        map_smul := fun _ c ↦ Prod.ext rfl (by let := M2.rmodule; exact (smul_zero (op c)).symm)
        map_grading := fun _ _ h ↦ ⟨h, zero_mem _⟩
        map_d := LinearMap.ext fun _ ↦ Prod.ext rfl (map_zero M2.d).symm }
    let inr : M2 ⟶ dgProdMod k M1 M2 :=
      { toFun := LinearMap.inr k M1.M M2.M
        map_smul := fun _ c ↦ Prod.ext (by let := M1.rmodule; exact (smul_zero (op c)).symm) rfl
        map_grading := fun _ _ h ↦ ⟨zero_mem _, h⟩
        map_d := LinearMap.ext fun _ ↦ Prod.ext (map_zero M1.d).symm rfl }
    let fst : dgProdMod k M1 M2 ⟶ M1 :=
      { toFun := LinearMap.fst k M1.M M2.M, map_smul := fun _ _ ↦ rfl,
        map_grading := fun _ _ h ↦ h.1, map_d := rfl }
    let snd : dgProdMod k M1 M2 ⟶ M2 :=
      { toFun := LinearMap.snd k M1.M M2.M, map_smul := fun _ _ ↦ rfl,
        map_grading := fun _ _ h ↦ h.2, map_d := rfl }
    have hid : fst ≫ inl + snd ≫ inr = 𝟙 _ := DifferentialGradedModule.Hom.ext (LinearMap.ext fun p ↦
      Prod.ext (add_zero _) (zero_add _))
    refine ⟨fun a b ↦ ?_⟩
    suffices h0 : ∀ u : (toD k C).obj (dgProdMod k M1 M2) ⟶ ((toD k C).obj Yj)⟦l⟧, u = 0 from
      (h0 a).trans (h0 b).symm
    intro u
    calc u = (toD k C).map (fst ≫ inl + snd ≫ inr) ≫ u := by
          rw [hid, CategoryTheory.Functor.map_id, Category.id_comp]
      _ = (toD k C).map fst ≫ ((toD k C).map inl ≫ u) + (toD k C).map snd ≫ ((toD k C).map inr ≫ u) := by
          rw [toD_map_add, Preadditive.add_comp, CategoryTheory.Functor.map_comp,
            CategoryTheory.Functor.map_comp, Category.assoc, Category.assoc]
      _ = 0 := by rw [hvan1.elim ((toD k C).map inl ≫ u) 0, hvan2.elim ((toD k C).map inr ≫ u) 0,
          Limits.comp_zero, Limits.comp_zero, add_zero]
  refine ⟨fun a b ↦ ?_⟩
  have hcomp : (toD k C).map π ≫ (a - b) = 0 := hvan12.elim _ _
  obtain ⟨h, hh⟩ := Triangle.yoneda_exact₂ _ (rot_of_distTriang _ hT) (a - b) hcomp
  have hh0 : h = 0 := by
    let eSh := (shiftFunctorAdd' (derivedCategory' C) l (-1 : ℤ) (l - 1) (by omega)).app ((toD k C).obj Yj)
    apply (CategoryTheory.shiftFunctor (derivedCategory' C) (-1)).map_injective
    rw [Functor.map_zero]
    let u := (shiftFunctorAdd' (derivedCategory' C) (1 : ℤ) (-1 : ℤ) (0 : ℤ) (by omega)).symm.app ((toD k C).obj MD) ≪≫
      (shiftFunctorZero (derivedCategory' C) ℤ).app ((toD k C).obj MD)
    exact (cancel_epi u.inv).mp ((cancel_mono eSh.inv).mp ((hvanD (l - 1)).elim _ _))
  rw [hh0, Limits.comp_zero] at hh
  exact sub_eq_zero.mp hh

end OffDiagonal

end IntegralARC.PuncturedSquare
