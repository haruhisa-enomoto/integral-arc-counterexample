/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Crossing.DiagRes
public import IntegralARC.PuncturedSquare.Pushout

/-! # The crossing DG algebra `B` (Constructions 4.4 and 4.6)

Over any commutative ring `R : Type`, let `A = p1PinFD R` (8 vertices) and `C = puncturedSquareFD R`
(64 vertices). This file formalizes Constructions 4.4 (`\label{alternate}`) and 4.6
(`\label{attach}`) of `paper/integral-arc-counterexample/main.tex`:

1. **Alternating 6-term bimodule and cone (Construction 4.4)**: using the small diagonal resolution
   `P_Δ = p1DiagResData R` and its swapped projective dual `P_Δ^∨ = p1DiagResDualData R` from
   `IntegralARC.Crossing.DiagRes`, constructs the twisted complex `p1AltData R` representing the
   6-term complex `𝒯` (eq. 4.4) and `p1ConeData R` representing the cone `𝒯₁` (eq. 4.5) over
   `Env.E A.toDGA`, indexed by `CrossingKIdx`.
2. **Slice extension to `C`**: pushes `p1ConeData R` forward along `p1SliceEnv R : Env.E A → Env.E C`
   (fixing the second coordinate at `x = 4` on the left and `y = 5` on the right) to obtain the
   finite cell DG `(C, C)`-bimodule `K` (`crossingKData R`, `crossingKMod R`, `crossingKBim R`),
   together with its finite vertex-cell proof `crossingKMod_hasFiniteVertexCell R` and the
   canonical projection `crossingKProj R` onto the degree-`-3` generator `P_{(4,4),(5,5)}[3]`
   (eq. 4.6).
3. **Twisted square-zero extension `B = C ⊕ K` (Construction 4.6)**: because every generator of `K`
   has second coordinates `4` on the left and `5` on the right, and `C` has no paths from `5` to
   `4` in the second coordinate, the tensor category over `C` on `K` automatically satisfies
   `K * K = 0`. Thus `B` is realized on `SquareZeroExtCarrier C.toDGA (crossingKBim R)` with
   twisted differential `d(c, k) = (d_C c + ωMap k, d_K k)`, where `ωMap` (`crossingOmegaMap R`)
   composes `crossingKProj R` with `c₁ ⊗ c₂ ↦ c₁ * psOmega R * c₂`.
4. **Finite directed structure and graph modules `U_n`**: orders the 64 vertices by the second
   coordinate first (`crossingToPS : Fin 64 ≃ Fin 64`) to build `crossingFD R : FiniteDirectedDGA R`,
   exports `crossingInclC R : C → B` and `crossingProjAA R : B → A ⊗ A` (using
   `psProjAA_psOmega R`), defines `crossingGraphMod R n` (`U_n`), and proves boundedness,
   finite generation, nonpositivity of `shift (crossingGraphMod R n) 2`, and existence of a finite
   vertex-cell resolution `exists_crossingGraphRes n` over `ℤ`.
-/

@[expose] public noncomputable section

namespace IntegralARC.Crossing

open CategoryTheory TauCeti TauCeti.PathAlgebra MulOpposite
open DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule
  DifferentialGraded.Bimodule
open IntegralARC.Lift IntegralARC.Line IntegralARC.Kernel IntegralARC.Kernel.TwistCol
  IntegralARC.Kernel.Env IntegralARC.ProjectiveLine IntegralARC.PuncturedSquare
open scoped TensorProduct DirectSum GradedTensorProduct

set_option backward.isDefEq.respectTransparency false

local instance (priority := high) crBAlgModHigh {R : Type 0} [CommRing R]
    (A : DifferentialGradedAlgebra.{0, 0} R) : Module R A.A := A.isAlg.toModule

local instance (priority := high) crBModModHigh {R : Type 0} [CommRing R]
    {A : DifferentialGradedAlgebra.{0, 0} R} (M : DifferentialGradedModule.{0, 0, 0} A) :
    Module R M.M := M.module

/-! ## Section 1: Arrow `t : 5 ⟶ 4` and slice inclusions `A → C` -/

section Slice

variable (R : Type) [CommRing R]

/-- The arrow `t : 5 ⟶ 4` in `A = (p1PinFD R).toDGA.A`. -/
def p1T : (p1PinFD R).toDGA.A :=
  at_ (withPin := true) R

lemma p1T_mem_grading : p1T R ∈ (p1PinFD R).toDGA.grading 0 :=
  (HasSpec.ofLabel (withPin := true) R .t rfl).deg

lemma p1T_idem_left :
    (p1PinFD R).idem ((4 : Fin 8) : Fin (p1PinFD R).numVertices) * p1T R = p1T R :=
  (HasSpec.ofLabel (withPin := true) R .t rfl).left

lemma p1T_idem_right :
    p1T R * (p1PinFD R).idem ((5 : Fin 8) : Fin (p1PinFD R).numVertices) = p1T R :=
  (HasSpec.ofLabel (withPin := true) R .t rfl).right

lemma p1T_d : (p1PinFD R).toDGA.d (p1T R) = 0 := by
  have hd := liftDerivation_ofArrow R (p1DiagDeg (withPin := true)) (p1DiagBoundary R)
    (p1DiagBoundary_right R) (mkA (withPin := true) .t rfl)
  change liftDerivation R (p1DiagDeg (withPin := true)) (p1DiagBoundary R)
      (ofArrow (k := R) (mkA (withPin := true) .t rfl)) = 0
  rw [hd]
  rfl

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

/-- Non-unital DG algebra inclusion `A → C` in the first coordinate with second coordinate fixed
at `j₀ : Fin 8`: `a ↦ psIncl1 (a ⊗ e_{j₀})`. -/
def p1Slice (j₀ : Fin 8) : NonUnitalDGAHom (p1PinFD R).toDGA (puncturedSquareFD R).toDGA where
  toLinearMap :=
    { toFun := fun a ↦ (psIncl1 R).toAlgebraHom
        (a ᵍ⊗ₜ[R] (p1DiagFD R).idem (j₀ : Fin (p1DiagFD R).numVertices) :
          (p1PinFD R).toDGA.grading ᵍ⊗[R] (p1DiagFD R).toDGA.grading)
      map_add' := fun a₁ a₂ ↦ by
        simp only [GradedTensorProduct.tmul, TensorProduct.add_tmul, map_add]
      map_smul' := fun c a ↦ by
        simp only [GradedTensorProduct.tmul, ← TensorProduct.smul_tmul', map_smul, RingHom.id_apply] }
  map_mul a₁ a₂ := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, ← map_mul]
    congr 1
    rw [gtmul_mul_deg0 R a₁ a₂ _ _ ((p1DiagFD R).idem_deg0 _), (p1DiagFD R).idem_self]
  map_grading n a ha := by
    apply (psIncl1 R).map_grading n
    have h := DifferentialGradedAlgebra.tmul_mem_grading (p1PinFD R).toDGA (p1DiagFD R).toDGA n 0
      a ((p1DiagFD R).idem (j₀ : Fin (p1DiagFD R).numVertices)) ha ((p1DiagFD R).idem_deg0 _)
    rw [add_zero] at h
    exact h
  map_d a := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, ← (psIncl1 R).map_d]
    congr 1
    induction a using DirectSum.Decomposition.inductionOn (p1PinFD R).toDGA.grading with
    | zero => simp [GradedTensorProduct.tmul, map_zero]
    | add x y hx hy =>
      simp only [map_add, GradedTensorProduct.tmul, TensorProduct.add_tmul] at hx hy ⊢
      rw [hx, hy]
    | @homogeneous p a =>
      have hd := tensorProductDifferential_tmul (p1PinFD R).toDGA (p1DiagFD R).toDGA p a
        ((p1DiagFD R).idem (j₀ : Fin (p1DiagFD R).numVertices))
      have hd0 : (p1DiagFD R).toDGA.d ((p1DiagFD R).idem (j₀ : Fin (p1DiagFD R).numVertices)) = 0 :=
        (p1DiagFD R).idem_d _
      change ((p1PinFD R).toDGA.d a.1 ᵍ⊗ₜ[R] _) =
        ((p1PinFD R).toDGA.tensorProduct (p1DiagFD R).toDGA).d
          (a.1 ᵍ⊗ₜ[R] (p1DiagFD R).idem (j₀ : Fin (p1DiagFD R).numVertices))
      rw [hd, hd0]
      simp [GradedTensorProduct.tmul]

lemma p1Slice_idem (j₀ i : Fin 8) :
    (p1Slice R j₀).toLinearMap ((p1PinFD R).idem (i : Fin (p1PinFD R).numVertices)) =
      (puncturedSquareFD R).idem
        (finProdFinEquiv (i, j₀) : Fin (puncturedSquareFD R).numVertices) := by
  have hf : (p1ForgetHom R).toAlgebraHom ((p1DiagFD R).idem (j₀ : Fin (p1DiagFD R).numVertices)) =
      (p1PinFD R).idem (j₀ : Fin (p1PinFD R).numVertices) :=
    p1ForgetAlgHom_vertexIdempotent R (P1V.of false j₀)
  change (psIncl1Aux R).toAlgebraHom _ = psIdem R (finProdFinEquiv (i, j₀))
  apply PSAlg.ext_val
  · change aaProj R false false ((tensorHomPair (p1PinFD R).toDGA.idHom (p1ForgetHom R)).toAlgebraHom
        ((p1PinFD R).idem (i : Fin (p1PinFD R).numVertices) ᵍ⊗ₜ[R]
          (p1DiagFD R).idem (j₀ : Fin (p1DiagFD R).numVertices) :
          (p1PinFD R).toDGA.grading ᵍ⊗[R] (p1DiagFD R).toDGA.grading)) =
      (psIdem R (finProdFinEquiv (i, j₀))).d0.1
    rw [tensorHomPair_tmul, aaProj_tmul,
      show (p1PinFD R).toDGA.idHom.toAlgebraHom = AlgHom.id R _ from rfl, AlgHom.id_apply, hf,
      pinProj_idem, pinProj_idem]
    simp [psIdem]
  · change aaProj R true false ((tensorHomPair (p1PinFD R).toDGA.idHom (p1ForgetHom R)).toAlgebraHom
        ((p1PinFD R).idem (i : Fin (p1PinFD R).numVertices) ᵍ⊗ₜ[R]
          (p1DiagFD R).idem (j₀ : Fin (p1DiagFD R).numVertices) :
          (p1PinFD R).toDGA.grading ᵍ⊗[R] (p1DiagFD R).toDGA.grading)) = 0
    rw [tensorHomPair_tmul, aaProj_tmul,
      show (p1PinFD R).toDGA.idHom.toAlgebraHom = AlgHom.id R _ from rfl, AlgHom.id_apply, hf,
      pinProj_idem]
    simp [GradedTensorProduct.tmul]
  · rfl
  · rfl
  · rfl

/-- Combine two non-unital DG algebra maps `φ₁, φ₂ : S₁ → S₂` into a non-unital DG algebra map
`Env.E S₁ → Env.E S₂` sending `pt r s ↦ pt (φ₁ r) (φ₂ s)`. -/
def envPairMap {S₁ S₂ : DifferentialGradedAlgebra.{0, 0} R}
    (φ₁ φ₂ : NonUnitalDGAHom S₁ S₂) : NonUnitalDGAHom (E S₁) (E S₂) where
  toLinearMap := liftE S₁ ((ptL S₂).compl₁₂ φ₁.toLinearMap φ₂.toLinearMap)
  map_mul u v := by
    induction u using induction_pt S₁ generalizing v with
    | h0 => simp [map_zero, zero_mul]
    | hadd u₁ u₂ h₁ h₂ => simp only [add_mul, map_add, h₁, h₂]
    | hpt p₁ q₁ r₁ s₁ hr₁ hs₁ =>
    induction v using induction_pt S₁ with
    | h0 => simp [map_zero, mul_zero]
    | hadd v₁ v₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]
    | hpt p₂ q₂ r₂ s₂ hr₂ hs₂ =>
      rw [pt_mul S₁ hr₁ hs₁ hr₂ hs₂, Units.smul_def, map_zsmul, liftE_pt, liftE_pt, liftE_pt]
      change ((q₁ * p₂ + p₁ * p₂).negOnePow : ℤ) •
          pt S₂ (φ₁.toLinearMap (r₂ * r₁)) (φ₂.toLinearMap (s₁ * s₂)) =
        pt S₂ (φ₁.toLinearMap r₁) (φ₂.toLinearMap s₁) *
          pt S₂ (φ₁.toLinearMap r₂) (φ₂.toLinearMap s₂)
      rw [φ₁.map_mul, φ₂.map_mul, pt_mul S₂ (φ₁.map_grading _ _ hr₁) (φ₂.map_grading _ _ hs₁)
        (φ₁.map_grading _ _ hr₂) (φ₂.map_grading _ _ hs₂), Units.smul_def]
  map_grading n u hu := by
    change u ∈ DifferentialGradedAlgebra.tensorProductGrading (oppAlgebra S₁) S₁ n at hu
    refine Submodule.span_induction
      (p := fun z _ ↦ liftE S₁ ((ptL S₂).compl₁₂ φ₁.toLinearMap φ₂.toLinearMap) z ∈ (E S₂).grading n)
      ?_ (by simp)
      (fun z₁ z₂ _ _ h₁ h₂ ↦ by rw [map_add]; exact add_mem h₁ h₂)
      (fun c z _ hz ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hz) hu
    rintro _ ⟨p, q, r', s, hr', hs, rfl, rfl⟩
    obtain ⟨r, rfl⟩ := (lo S₁).surjective r'
    have hr : r ∈ S₁.grading p := by
      have := ((opposite R S₁).mem_grading_iff p (lo S₁ r)).mp hr'
      rwa [equiv_lo] at this
    change liftE S₁ ((ptL S₂).compl₁₂ φ₁.toLinearMap φ₂.toLinearMap) (pt S₁ r s) ∈ _
    rw [liftE_pt]
    exact pt_mem S₂ (φ₁.map_grading _ _ hr) (φ₂.map_grading _ _ hs)
  map_d u := by
    induction u using induction_pt S₁ with
    | h0 => simp [map_zero]
    | hadd u₁ u₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | hpt p q r s hr hs =>
      rw [pt_d S₁ hr s, map_add, map_zsmul, liftE_pt, liftE_pt, liftE_pt]
      change pt S₂ (φ₁.toLinearMap (S₁.d r)) (φ₂.toLinearMap s) +
          (p.negOnePow : ℤ) • pt S₂ (φ₁.toLinearMap r) (φ₂.toLinearMap (S₁.d s)) =
        (E S₂).d (pt S₂ (φ₁.toLinearMap r) (φ₂.toLinearMap s))
      rw [φ₁.map_d, φ₂.map_d, pt_d S₂ (φ₁.map_grading _ _ hr)]

/-- The slice embedding `Env.E A → Env.E C` sending `pt r s ↦ pt (r ⊗ e_4) (s ⊗ e_5)`. -/
def p1SliceEnv : NonUnitalDGAHom (E (p1PinFD R).toDGA) (E (puncturedSquareFD R).toDGA) :=
  envPairMap R (p1Slice R 4) (p1Slice R 5)

lemma p1SliceEnv_pt_idem (i j : Fin 8) :
    (p1SliceEnv R).toLinearMap
        (pt (p1PinFD R).toDGA
          ((p1PinFD R).idem (i : Fin (p1PinFD R).numVertices))
          ((p1PinFD R).idem (j : Fin (p1PinFD R).numVertices))) =
      pt (puncturedSquareFD R).toDGA
        ((puncturedSquareFD R).idem
          (finProdFinEquiv (i, (4 : Fin 8)) : Fin (puncturedSquareFD R).numVertices))
        ((puncturedSquareFD R).idem
          (finProdFinEquiv (j, (5 : Fin 8)) : Fin (puncturedSquareFD R).numVertices)) := by
  dsimp only [p1SliceEnv, envPairMap]
  rw [liftE_pt]
  change pt (puncturedSquareFD R).toDGA
      ((p1Slice R 4).toLinearMap ((p1PinFD R).idem (i : Fin (p1PinFD R).numVertices)))
      ((p1Slice R 5).toLinearMap ((p1PinFD R).idem (j : Fin (p1PinFD R).numVertices))) = _
  rw [p1Slice_idem, p1Slice_idem]

end Slice

/-! ## Section 2: Construction 4.4 (`𝒯`, `𝒯₁`, and the `(C, C)`-bimodule `K`) -/

section Alternating

/-- Generator index type for the 6-term complex `𝒯` plus the cone `𝒯₁` (Construction 4.4). -/
inductive CrossingKIdx : Type
  /-- `P_{4,5}[3]` (deg `-3`), corresponding to `V_{xy}[-3]` and projecting to `ω`. -/
  | xy
  /-- `P_{5,5}[2]` (deg `-2`), corresponding to `(V_{yy}[-3])[1] = V_{yy}[-2]`. -/
  | yy
  /-- Term `0` of `𝒯`: `P_Δ^∨[3]`, corresponding to `ℳ^∨[-3]`. -/
  | b0 (i : P1DiagIdx)
  /-- Term `1` of `𝒯`: `P_Δ[0]`, corresponding to `ℳ`. -/
  | b1 (i : P1DiagIdx)
  /-- Term `2` of `𝒯`: `P_Δ^∨[1]`, corresponding to `ℳ^∨[-1]`. -/
  | b2 (i : P1DiagIdx)
  /-- Term `3` of `𝒯`: `P_Δ[-2]`, corresponding to `ℳ[2]`. -/
  | b3 (i : P1DiagIdx)
  /-- Term `4` of `𝒯`: `P_Δ^∨[-1]`, corresponding to `ℳ^∨[1]`. -/
  | b4 (i : P1DiagIdx)
  /-- Term `5` of `𝒯`: `P_{5,4}[-2]` (deg `2`), corresponding to `V_{yx}[2]`. -/
  | b5
  deriving DecidableEq

/-- Explicit equivalence identifying `CrossingKIdx` with a finite sum of `PUnit` and `P1DiagIdx`. -/
def crossingKIdxEquiv :
    CrossingKIdx ≃
      (PUnit.{1} ⊕ PUnit.{1}) ⊕
        ((P1DiagIdx ⊕ P1DiagIdx) ⊕ ((P1DiagIdx ⊕ P1DiagIdx) ⊕ (P1DiagIdx ⊕ PUnit.{1}))) where
  toFun
    | .xy => .inl (.inl .unit)
    | .yy => .inl (.inr .unit)
    | .b0 i => .inr (.inl (.inl i))
    | .b1 i => .inr (.inl (.inr i))
    | .b2 i => .inr (.inr (.inl (.inl i)))
    | .b3 i => .inr (.inr (.inl (.inr i)))
    | .b4 i => .inr (.inr (.inr (.inl i)))
    | .b5 => .inr (.inr (.inr (.inr .unit)))
  invFun
    | .inl (.inl _) => .xy
    | .inl (.inr _) => .yy
    | .inr (.inl (.inl i)) => .b0 i
    | .inr (.inl (.inr i)) => .b1 i
    | .inr (.inr (.inl (.inl i))) => .b2 i
    | .inr (.inr (.inl (.inr i))) => .b3 i
    | .inr (.inr (.inr (.inl i))) => .b4 i
    | .inr (.inr (.inr (.inr _))) => .b5
  left_inv x := by cases x <;> rfl
  right_inv y := by
    rcases y with (u | u) | ((i | i) | ((i | i) | (i | u))) <;> rfl

instance instFintypeCrossingKIdx : Fintype CrossingKIdx :=
  Fintype.ofEquiv _ crossingKIdxEquiv.symm

lemma sum_crossingKIdx {M : Type*} [AddCommMonoid M] (f : CrossingKIdx → M) :
    ∑ x : CrossingKIdx, f x =
      (f .xy + f .yy) +
        (((∑ i, f (.b0 i)) + (∑ i, f (.b1 i))) +
          (((∑ i, f (.b2 i)) + (∑ i, f (.b3 i))) +
            ((∑ i, f (.b4 i)) + f .b5))) := by
  rw [← crossingKIdxEquiv.symm.sum_comp]
  simp [Fintype.sum_sum_type, crossingKIdxEquiv]

/-- Left first-coordinate vertex (in `Fin 8`) of a generator of `K`. -/
def crossingKLeft1 : CrossingKIdx → Fin 8
  | .xy => 4
  | .yy => 5
  | .b0 i => p1DiagRightV i
  | .b1 i => p1DiagLeftV i
  | .b2 i => p1DiagRightV i
  | .b3 i => p1DiagLeftV i
  | .b4 i => p1DiagRightV i
  | .b5 => 5

/-- Right first-coordinate vertex (in `Fin 8`) of a generator of `K`. -/
def crossingKRight1 : CrossingKIdx → Fin 8
  | .xy => 5
  | .yy => 5
  | .b0 i => p1DiagLeftV i
  | .b1 i => p1DiagRightV i
  | .b2 i => p1DiagLeftV i
  | .b3 i => p1DiagRightV i
  | .b4 i => p1DiagLeftV i
  | .b5 => 4

/-- Topological rank on `CrossingKIdx` for proving `HasFiniteVertexCell`. -/
def crossingKRank : CrossingKIdx → ℕ
  | .yy => 0
  | .xy => 1
  | .b0 i => 2 + (4 - p1DiagRank i)
  | .b1 i => 10 + p1DiagRank i
  | .b2 i => 20 + (4 - p1DiagRank i)
  | .b3 i => 30 + p1DiagRank i
  | .b4 i => 40 + (4 - p1DiagRank i)
  | .b5 => 50

variable (R : Type) [CommRing R]

/-- The element `pt t e_5` in `Env.E A` representing the map `P_{4,5} → P_{5,5}` (dual to
`λ ↦ λ X(t)`). -/
abbrev p1PtTE5 : (E (p1PinFD R).toDGA).A :=
  pt (p1PinFD R).toDGA (p1T R) ((p1PinFD R).idem ((5 : Fin 8) : Fin (p1PinFD R).numVertices))

/-- The element `pt t t` in `Env.E A` representing the map `P_{4,5} → P_{5,4}` (dual to
`λ ↦ Z(t) λ X(t)`). -/
abbrev p1PtTT : (E (p1PinFD R).toDGA).A :=
  pt (p1PinFD R).toDGA (p1T R) (p1T R)

private lemma p1PtTE5_props :
    p1PtTE5 R ∈ (E (p1PinFD R).toDGA).grading 0 ∧
    (p1PtData R 5 5 0).f .unit * p1PtTE5 R = p1PtTE5 R ∧
    p1PtTE5 R * (p1PtData R 4 5 0).f .unit = p1PtTE5 R ∧
    (E (p1PinFD R).toDGA).d (p1PtTE5 R) = 0 := by
  refine ⟨by simpa using pt_mem _ (p1T_mem_grading R) ((p1PinFD R).idem_deg0 _), ?_, ?_, ?_⟩
  · rw [show (p1PtData R 5 5 0).f .unit = pt _ _ _ from rfl,
      pt_mul_of_zero _ ((p1PinFD R).idem_deg0 _) ((p1PinFD R).idem_deg0 _),
      p1T_idem_right, (p1PinFD R).idem_self]
  · rw [show (p1PtData R 4 5 0).f .unit = pt _ _ _ from rfl,
      pt_mul_pt_zero _ _ _ ((p1PinFD R).idem_deg0 _) ((p1PinFD R).idem_deg0 _),
      p1T_idem_left, (p1PinFD R).idem_self]
  · rw [pt_d _ (p1T_mem_grading R), p1T_d, (p1PinFD R).idem_d, pt_zero_left, pt_zero_right,
      smul_zero, add_zero]

private lemma p1PtTT_props :
    p1PtTT R ∈ (E (p1PinFD R).toDGA).grading 0 ∧
    (p1PtData R 5 4 0).f .unit * p1PtTT R = p1PtTT R ∧
    p1PtTT R * (p1PtData R 4 5 0).f .unit = p1PtTT R ∧
    (E (p1PinFD R).toDGA).d (p1PtTT R) = 0 := by
  refine ⟨by simpa using pt_mem _ (p1T_mem_grading R) (p1T_mem_grading R), ?_, ?_, ?_⟩
  · rw [show (p1PtData R 5 4 0).f .unit = pt _ _ _ from rfl,
      pt_mul_of_zero _ ((p1PinFD R).idem_deg0 _) ((p1PinFD R).idem_deg0 _),
      p1T_idem_right, p1T_idem_left]
  · rw [show (p1PtData R 4 5 0).f .unit = pt _ _ _ from rfl,
      pt_mul_pt_zero _ _ _ ((p1PinFD R).idem_deg0 _) ((p1PinFD R).idem_deg0 _),
      p1T_idem_left, p1T_idem_right]
  · rw [pt_d _ (p1T_mem_grading R), p1T_d, pt_zero_left, pt_zero_right, smul_zero, add_zero]

set_option maxHeartbeats 400000 in
/-- The cone bimodule `𝒯₁` (Construction 4.4, eqs. 4.4–4.5) over `Env.E A`, indexed by
`CrossingKIdx`, before pushing forward along `p1SliceEnv R`. -/
def p1ConeData : TwistCol.Data (E (p1PinFD R).toDGA) CrossingKIdx where
  deg
    | .xy => -3
    | .yy => -2
    | .b0 i => (shiftTwistData (p1DiagResDualData R) 3).deg i
    | .b1 i => (shiftTwistData (p1DiagResData R) 0).deg i
    | .b2 i => (shiftTwistData (p1DiagResDualData R) 1).deg i
    | .b3 i => (shiftTwistData (p1DiagResData R) (-2)).deg i
    | .b4 i => (shiftTwistData (p1DiagResDualData R) (-1)).deg i
    | .b5 => 2
  f x := pt (p1PinFD R).toDGA
    ((p1PinFD R).idem (crossingKLeft1 x : Fin (p1PinFD R).numVertices))
    ((p1PinFD R).idem (crossingKRight1 x : Fin (p1PinFD R).numVertices))
  f_mem x := by simpa using pt_mem _ ((p1PinFD R).idem_deg0 _) ((p1PinFD R).idem_deg0 _)
  f_idem x := by
    rw [pt_mul_of_zero _ ((p1PinFD R).idem_deg0 _) ((p1PinFD R).idem_deg0 _),
      (p1PinFD R).idem_self, (p1PinFD R).idem_self]
  f_d x := by
    rw [pt_d _ ((p1PinFD R).idem_deg0 _), (p1PinFD R).idem_d, (p1PinFD R).idem_d,
      pt_zero_left, pt_zero_right, smul_zero, add_zero]
  δ
    | .yy, .xy => p1PtTE5 R
    | .yy, .b0 i => if i = .inl 5 then -((p1PtData R 5 5 0).f .unit) else 0
    | .b0 j, .b0 i => (shiftTwistData (p1DiagResDualData R) 3).δ j i
    | .b0 j, .b1 i => if j = .inr p1PinIdx ∧ i = .inr p1PinIdx then p1PtTT R else 0
    | .b1 j, .b1 i => (shiftTwistData (p1DiagResData R) 0).δ j i
    | .b1 j, .b2 i => if j = .inl 5 ∧ i = .inl 5 then (p1PtData R 5 5 0).f .unit else 0
    | .b2 j, .b2 i => (shiftTwistData (p1DiagResDualData R) 1).δ j i
    | .b2 j, .b3 i => if j = .inr p1PinIdx ∧ i = .inr p1PinIdx then p1PtTT R else 0
    | .b3 j, .b3 i => (shiftTwistData (p1DiagResData R) (-2)).δ j i
    | .b3 j, .b4 i => if j = .inl 5 ∧ i = .inl 5 then (p1PtData R 5 5 0).f .unit else 0
    | .b4 j, .b4 i => (shiftTwistData (p1DiagResDualData R) (-1)).δ j i
    | .b4 j, .b5 => if j = .inr p1PinIdx then (p1PtData R 5 4 0).f .unit else 0
    | _, _ => 0
  δ_mem s t := by
    cases s <;> cases t <;> dsimp only <;> try exact Submodule.zero_mem _
    · simpa using (p1PtTE5_props R).1
    · rename_i i
      split_ifs with h
      · subst h
        have h0 := (p1PtData R 5 5 0).f_mem .unit
        exact Submodule.neg_mem _ (by simpa [shiftTwistData, p1DiagResDualData_deg_vert] using h0)
      · exact Submodule.zero_mem _
    · exact (shiftTwistData (p1DiagResDualData R) 3).δ_mem _ _
    · rename_i j i
      split_ifs with h
      · rcases h with ⟨rfl, rfl⟩
        simpa [shiftTwistData, p1DiagResDualData_deg_eta, p1DiagResData_deg_eta] using
          (p1PtTT_props R).1
      · exact Submodule.zero_mem _
    · exact (shiftTwistData (p1DiagResData R) 0).δ_mem _ _
    · rename_i j i
      split_ifs with h
      · rcases h with ⟨rfl, rfl⟩
        simpa [shiftTwistData, p1DiagResDualData_deg_vert, p1DiagResData_deg_vert] using
          (p1PtData R 5 5 0).f_mem .unit
      · exact Submodule.zero_mem _
    · exact (shiftTwistData (p1DiagResDualData R) 1).δ_mem _ _
    · rename_i j i
      split_ifs with h
      · rcases h with ⟨rfl, rfl⟩
        simpa [shiftTwistData, p1DiagResDualData_deg_eta, p1DiagResData_deg_eta] using
          (p1PtTT_props R).1
      · exact Submodule.zero_mem _
    · exact (shiftTwistData (p1DiagResData R) (-2)).δ_mem _ _
    · rename_i j i
      split_ifs with h
      · rcases h with ⟨rfl, rfl⟩
        simpa [shiftTwistData, p1DiagResDualData_deg_vert, p1DiagResData_deg_vert] using
          (p1PtData R 5 5 0).f_mem .unit
      · exact Submodule.zero_mem _
    · exact (shiftTwistData (p1DiagResDualData R) (-1)).δ_mem _ _
    · rename_i j
      split_ifs with h
      · subst h
        simpa [shiftTwistData, p1DiagResDualData_deg_eta] using (p1PtData R 5 4 0).f_mem .unit
      · exact Submodule.zero_mem _
  δ_left s t := by
    cases s <;> cases t <;> dsimp only [crossingKLeft1, crossingKRight1] <;> try exact mul_zero _
    · exact (p1PtTE5_props R).2.1
    · rename_i i
      split_ifs
      · rw [mul_neg]; exact congrArg Neg.neg ((p1PtData R 5 5 0).f_idem .unit)
      · exact mul_zero _
    · rw [← p1DiagResDualData_f]; exact (shiftTwistData (p1DiagResDualData R) 3).δ_left _ _
    · rename_i j i
      split_ifs with h
      · rcases h with ⟨rfl, rfl⟩; exact (p1PtTT_props R).2.1
      · exact mul_zero _
    · rw [← p1DiagResData_f]; exact (shiftTwistData (p1DiagResData R) 0).δ_left _ _
    · rename_i j i
      split_ifs with h
      · rcases h with ⟨rfl, rfl⟩; exact (p1PtData R 5 5 0).f_idem .unit
      · exact mul_zero _
    · rw [← p1DiagResDualData_f]; exact (shiftTwistData (p1DiagResDualData R) 1).δ_left _ _
    · rename_i j i
      split_ifs with h
      · rcases h with ⟨rfl, rfl⟩; exact (p1PtTT_props R).2.1
      · exact mul_zero _
    · rw [← p1DiagResData_f]; exact (shiftTwistData (p1DiagResData R) (-2)).δ_left _ _
    · rename_i j i
      split_ifs with h
      · rcases h with ⟨rfl, rfl⟩; exact (p1PtData R 5 5 0).f_idem .unit
      · exact mul_zero _
    · rw [← p1DiagResDualData_f]; exact (shiftTwistData (p1DiagResDualData R) (-1)).δ_left _ _
    · rename_i j
      split_ifs with h
      · subst h; exact (p1PtData R 5 4 0).f_idem .unit
      · exact mul_zero _
  δ_right s t := by
    cases s <;> cases t <;> dsimp only [crossingKLeft1, crossingKRight1] <;> try exact zero_mul _
    · exact (p1PtTE5_props R).2.2.1
    · rename_i i
      split_ifs with h
      · subst h; rw [neg_mul]; exact congrArg Neg.neg ((p1PtData R 5 5 0).f_idem .unit)
      · exact zero_mul _
    · rw [← p1DiagResDualData_f]; exact (shiftTwistData (p1DiagResDualData R) 3).δ_right _ _
    · rename_i j i
      split_ifs with h
      · rcases h with ⟨rfl, rfl⟩; exact (p1PtTT_props R).2.2.1
      · exact zero_mul _
    · rw [← p1DiagResData_f]; exact (shiftTwistData (p1DiagResData R) 0).δ_right _ _
    · rename_i j i
      split_ifs with h
      · rcases h with ⟨rfl, rfl⟩; exact (p1PtData R 5 5 0).f_idem .unit
      · exact zero_mul _
    · rw [← p1DiagResDualData_f]; exact (shiftTwistData (p1DiagResDualData R) 1).δ_right _ _
    · rename_i j i
      split_ifs with h
      · rcases h with ⟨rfl, rfl⟩; exact (p1PtTT_props R).2.2.1
      · exact zero_mul _
    · rw [← p1DiagResData_f]; exact (shiftTwistData (p1DiagResData R) (-2)).δ_right _ _
    · rename_i j i
      split_ifs with h
      · rcases h with ⟨rfl, rfl⟩; exact (p1PtData R 5 5 0).f_idem .unit
      · exact zero_mul _
    · rw [← p1DiagResDualData_f]; exact (shiftTwistData (p1DiagResDualData R) (-1)).δ_right _ _
    · rename_i j
      split_ifs with h
      · subst h; exact (p1PtData R 5 4 0).f_idem .unit
      · exact zero_mul _
  mc s t := by
    have hd_te5 := (p1PtTE5_props R).2.2.2
    have hd_tt := (p1PtTT_props R).2.2.2
    have hd_55 := (p1PtData R 5 5 0).f_d .unit
    have hd_54 := (p1PtData R 5 4 0).f_d .unit
    have hdv : ∀ (m : ℤ) (s : P1DiagIdx) (v : Fin 8),
        (shiftTwistData (p1DiagResData R) m).δ s (.inl v) = 0 := fun m s v ↦ by
      simp [shiftTwistData, p1DiagResData_delta_vert]
    have hde : ∀ (m : ℤ) (s : P1DiagIdx),
        (shiftTwistData (p1DiagResData R) m).δ (.inr p1PinIdx) s = 0 := fun m s ↦ by
      simp [shiftTwistData, p1DiagResData_delta_eta_zero]
    have hdv' : ∀ (m : ℤ) (v : Fin 8) (s : P1DiagIdx),
        (shiftTwistData (p1DiagResDualData R) m).δ (.inl v) s = 0 := fun m v s ↦ by
      simp [shiftTwistData, p1DiagResDualData_delta_vert_zero]
    have hde' : ∀ (m : ℤ) (s : P1DiagIdx),
        (shiftTwistData (p1DiagResDualData R) m).δ s (.inr p1PinIdx) = 0 := fun m s ↦ by
      simp [shiftTwistData, p1DiagResDualData_delta_eta_zero]
    rw [sum_crossingKIdx]
    cases s <;> cases t <;> dsimp only <;>
      simp only [ite_mul, mul_ite, zero_mul, mul_zero, ite_self, Finset.sum_const_zero,
        add_zero, zero_add, map_zero, smul_zero, smul_neg, hd_te5, hd_tt, hd_55, hd_54]
    · simp only [neg_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hdv', neg_zero, zero_add]
      split_ifs <;> simp [hd_55]
    · exact Finset.sum_eq_zero fun x _ ↦ by split_ifs <;> simp_all
    · exact (shiftTwistData (p1DiagResDualData R) 3).mc _ _
    · rename_i j l
      by_cases hj : j = .inr p1PinIdx <;> by_cases hl : l = .inr p1PinIdx <;>
        simp [hj, hl, hde', hde, hd_tt]
    · exact Finset.sum_eq_zero fun x _ ↦ by split_ifs <;> simp_all
    · exact (shiftTwistData (p1DiagResData R) 0).mc _ _
    · rename_i j l
      by_cases hj : j = .inl 5 <;> by_cases hl : l = .inl 5 <;>
        simp [hj, hl, hdv, hdv', hd_55]
    · exact Finset.sum_eq_zero fun x _ ↦ by split_ifs <;> simp_all
    · exact (shiftTwistData (p1DiagResDualData R) 1).mc _ _
    · rename_i j l
      by_cases hj : j = .inr p1PinIdx <;> by_cases hl : l = .inr p1PinIdx <;>
        simp [hj, hl, hde', hde, hd_tt]
    · exact Finset.sum_eq_zero fun x _ ↦ by split_ifs <;> simp_all
    · exact (shiftTwistData (p1DiagResData R) (-2)).mc _ _
    · rename_i j l
      by_cases hj : j = .inl 5 <;> by_cases hl : l = .inl 5 <;>
        simp [hj, hl, hdv, hdv', hd_55]
    · exact Finset.sum_eq_zero fun x _ ↦ by split_ifs <;> simp_all
    · exact (shiftTwistData (p1DiagResDualData R) (-1)).mc _ _
    · rename_i j
      by_cases hj : j = .inr p1PinIdx <;> simp [hj, hde', hd_54]

lemma p1ConeData_delta_xy_zero (t : CrossingKIdx) :
    (p1ConeData R).δ .xy t = 0 := by
  cases t <;> rfl

lemma p1ConeData_delta_rank (s t : CrossingKIdx) (h : (p1ConeData R).δ s t ≠ 0) :
    crossingKRank s < crossingKRank t := by
  cases s <;> cases t <;> simp only [p1ConeData, crossingKRank] at h ⊢ <;>
    try exact absurd rfl h
  · omega
  · omega
  · rename_i i j
    have h' : (p1DiagResData R).δ j i ≠ 0 := fun h0 ↦ h (by
      simp [shiftTwistData, p1DiagResDualData, bimDualData, mapTwistData, TwistCol.dualData, h0])
    have := p1DiagResData_delta_rank R j i h'
    have := p1DiagRank_le_four i
    have := p1DiagRank_le_four j
    omega
  · omega
  · rename_i i j
    have h' : (p1DiagResData R).δ i j ≠ 0 := fun h0 ↦ h (by simp [shiftTwistData, h0])
    have := p1DiagResData_delta_rank R i j h'
    omega
  · rename_i i j
    have := p1DiagRank_le_four i
    have := p1DiagRank_le_four j
    omega
  · rename_i i j
    have h' : (p1DiagResData R).δ j i ≠ 0 := fun h0 ↦ h (by
      simp [shiftTwistData, p1DiagResDualData, bimDualData, mapTwistData, TwistCol.dualData, h0])
    have := p1DiagResData_delta_rank R j i h'
    have := p1DiagRank_le_four i
    have := p1DiagRank_le_four j
    omega
  · omega
  · rename_i i j
    have h' : (p1DiagResData R).δ i j ≠ 0 := fun h0 ↦ h (by simp [shiftTwistData, h0])
    have := p1DiagResData_delta_rank R i j h'
    omega
  · rename_i i j
    have := p1DiagRank_le_four i
    have := p1DiagRank_le_four j
    omega
  · rename_i i j
    have h' : (p1DiagResData R).δ j i ≠ 0 := fun h0 ↦ h (by
      simp [shiftTwistData, p1DiagResDualData, bimDualData, mapTwistData, TwistCol.dualData, h0])
    have := p1DiagResData_delta_rank R j i h'
    have := p1DiagRank_le_four i
    have := p1DiagRank_le_four j
    omega
  · omega

/-- The `(C, C)`-bimodule `K` as `TwistCol.Data` over `Env.E C`, obtained by pushing `p1ConeData R`
forward along `p1SliceEnv R`. -/
def crossingKData : TwistCol.Data (E (puncturedSquareFD R).toDGA) CrossingKIdx :=
  mapTwistData (p1SliceEnv R) (p1ConeData R)

/-- `K` as a right DG module over `Env.E C = (puncturedSquareFD R).envelopingFD.toDGA`. -/
abbrev crossingKMod : DifferentialGradedModule.{0, 0, 0} (E (puncturedSquareFD R).toDGA) :=
  TwistCol.module (crossingKData R)

/-- `K` as a DG `(C, C)`-bimodule. -/
abbrev crossingKBim :
    DifferentialGraded.Bimodule (puncturedSquareFD R).toDGA (puncturedSquareFD R).toDGA :=
  bimOf (crossingKMod R)

/-- Enveloping-algebra vertex index of a generator of `K` in `(puncturedSquareFD R).envelopingFD`. -/
def crossingKEnvVert (x : CrossingKIdx) : Fin (puncturedSquareFD R).envelopingFD.numVertices :=
  finProdFinEquiv
    (((finProdFinEquiv (crossingKLeft1 x, (4 : Fin 8)) : Fin (puncturedSquareFD R).numVertices)).rev,
      (finProdFinEquiv (crossingKRight1 x, (5 : Fin 8)) : Fin (puncturedSquareFD R).numVertices))

lemma crossingKData_f (x : CrossingKIdx) :
    (crossingKData R).f x = (puncturedSquareFD R).envelopingFD.idem (crossingKEnvVert R x) := by
  exact (p1SliceEnv_pt_idem R (crossingKLeft1 x) (crossingKRight1 x)).trans
    (pt_idem_eq_enveloping (puncturedSquareFD R) _ _)

lemma crossingKData_delta_xy_zero (t : CrossingKIdx) :
    (crossingKData R).δ .xy t = 0 := by
  change (p1SliceEnv R).toLinearMap ((p1ConeData R).δ .xy t) = 0
  rw [p1ConeData_delta_xy_zero, map_zero]

/-- `K` has a finite vertex-projective cell structure over `(puncturedSquareFD R).envelopingFD`. -/
theorem crossingKMod_hasFiniteVertexCell :
    (puncturedSquareFD R).envelopingFD.HasFiniteVertexCell (crossingKMod R) :=
  hasFiniteVertexCell_of_rank (puncturedSquareFD R).envelopingFD (Fintype.card CrossingKIdx)
    (crossingKData R) (crossingKEnvVert R) (crossingKData_f R) crossingKRank
    (fun s t h ↦ p1ConeData_delta_rank R s t fun h0 ↦ h (by
      change (p1SliceEnv R).toLinearMap ((p1ConeData R).δ s t) = 0
      rw [h0, map_zero]))
    rfl

/-- Single-generator bimodule `P_{(4,4),(5,5)}[3]` (deg `-3`) over `Env.E C`. -/
abbrev crossingXYData : TwistCol.Data (E (puncturedSquareFD R).toDGA) PUnit :=
  ptTwistData (puncturedSquareFD R).toDGA
    ((puncturedSquareFD R).idem (finProdFinEquiv ((4 : Fin 8), (4 : Fin 8)) : Fin 64))
    ((puncturedSquareFD R).idem (finProdFinEquiv ((5 : Fin 8), (5 : Fin 8)) : Fin 64))
    ((puncturedSquareFD R).idem_deg0 _) ((puncturedSquareFD R).idem_deg0 _)
    ((puncturedSquareFD R).idem_self _) ((puncturedSquareFD R).idem_self _)
    ((puncturedSquareFD R).idem_d _) ((puncturedSquareFD R).idem_d _) (-3)

/-- The canonical projection `K → (C e_{(4,4)} ⊗ e_{(5,5)} C)[3]` (eq. 4.6, `\label{projection}`). -/
def crossingKProj : TwistCol.MapData (crossingKData R) (crossingXYData R) where
  φ _ s := if s = .xy then (crossingXYData R).f .unit else 0
  mem _ s := by
    split_ifs with h
    · subst h; exact (crossingXYData R).f_mem .unit
    · exact Submodule.zero_mem _
  left _ s := by
    split_ifs
    · exact (crossingXYData R).f_idem .unit
    · exact mul_zero _
  right _ s := by
    split_ifs with h
    · subst h
      rw [show (crossingKData R).f .xy = (crossingXYData R).f .unit from
        p1SliceEnv_pt_idem R 4 5]
      exact (crossingXYData R).f_idem .unit
    · exact zero_mul _
  chain _ l := by
    have hd_pt : ∀ u v, (crossingXYData R).δ u v = 0 := fun _ _ ↦ rfl
    simp only [hd_pt, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      crossingKData_delta_xy_zero, mul_zero, Finset.sum_const_zero, zero_add]
    split_ifs
    · rw [show (E (puncturedSquareFD R).toDGA).d _ = 0 from (crossingXYData R).f_d .unit, smul_zero]
    · simp

end Alternating

/-! ## Section 3: The twisting map `ωMap : K → C` and `crossingDGA` (Construction 4.6) -/

section TwistingMap

variable (R : Type) [CommRing R]

/-- Sandwich map `Env.E S →ₗ[R] S` sending `pt c₁ c₂ ↦ c₁ * w * c₂`. -/
def envSandwich (S : DifferentialGradedAlgebra.{0, 0} R) (w : S.A) : (E S).A →ₗ[R] S.A :=
  liftE S
    { toFun := fun c₁ ↦
        { toFun := fun c₂ ↦ c₁ * w * c₂
          map_add' := fun _ _ ↦ mul_add _ _ _
          map_smul' := fun _ _ ↦ mul_smul_comm _ _ _ }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [add_mul]
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [smul_mul_assoc] }

lemma envSandwich_pt (S : DifferentialGradedAlgebra.{0, 0} R) (w c₁ c₂ : S.A) :
    envSandwich R S w (pt S c₁ c₂) = c₁ * w * c₂ := by
  simp [envSandwich, liftE_pt]

/-- The degree-`+1` twisting map `ωMap : K →ₗ[R] C` sending the `xy` coordinate `pt c₁ c₂` to
`c₁ * psOmega R * c₂` (and killing all other coordinates). -/
def crossingOmegaMap :
    (crossingKBim R).rightModule.M →ₗ[R] (puncturedSquareFD R).toDGA.A :=
  (envSandwich R (puncturedSquareFD R).toDGA (psOmega R)).comp
    (TwistCol.coord (crossingKData R) .xy)

lemma crossingOmegaMap_mem (n : ℤ) (x : (crossingKBim R).rightModule.M)
    (hx : x ∈ (crossingKBim R).rightModule.grading n) :
    crossingOmegaMap R x ∈ (puncturedSquareFD R).toDGA.grading (n + 1) := by
  let C := (puncturedSquareFD R).toDGA
  have hu : ent (crossingKData R) x .xy ∈ (E C).grading (n - (-3)) := hx .xy
  change ent (crossingKData R) x .xy ∈ DifferentialGradedAlgebra.tensorProductGrading
    (oppAlgebra C) C (n - (-3)) at hu
  change envSandwich R C (psOmega R) (ent (crossingKData R) x .xy) ∈ C.grading (n + 1)
  refine Submodule.span_induction
    (p := fun z _ ↦ envSandwich R C (psOmega R) z ∈ C.grading (n + 1))
    ?_ (by simp)
    (fun z₁ z₂ _ _ h₁ h₂ ↦ by rw [map_add]; exact add_mem h₁ h₂)
    (fun c z _ hz ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hz) hu
  rintro _ ⟨p, q, r', s, hr', hs, hpq, rfl⟩
  obtain ⟨r, rfl⟩ := (lo C).surjective r'
  have hr : r ∈ C.grading p := by
    have := ((opposite R C).mem_grading_iff p (lo C r)).mp hr'
    rwa [equiv_lo] at this
  change envSandwich R C (psOmega R) (pt C r s) ∈ C.grading (n + 1)
  rw [envSandwich_pt]
  have hm := SetLike.mul_mem_graded (SetLike.mul_mem_graded hr (psOmega_mem_grading R)) hs
  convert hm using 2; omega

lemma crossingOmegaMap_d (x : (crossingKBim R).rightModule.M) :
    (puncturedSquareFD R).toDGA.d (crossingOmegaMap R x) +
      crossingOmegaMap R ((crossingKBim R).rightModule.d x) = 0 := by
  let C := (puncturedSquareFD R).toDGA
  have hkd : ent (crossingKData R) ((crossingKMod R).d x) .xy =
      -((E C).d (ent (crossingKData R) x .xy)) := by
    rw [ent_d, show (∑ i, (crossingKData R).δ .xy i * ent (crossingKData R) x i) = 0 from
      Finset.sum_eq_zero fun i _ ↦ by rw [crossingKData_delta_xy_zero, zero_mul], zero_add,
      show TwistCol.sgn (crossingKData R) .xy = -1 from by
        change ((-3 : ℤ).negOnePow : ℤ) = -1; rfl, neg_one_smul]
  change C.d (envSandwich R C (psOmega R) (ent (crossingKData R) x .xy)) +
      envSandwich R C (psOmega R) (ent (crossingKData R) ((crossingKMod R).d x) .xy) = 0
  rw [hkd, map_neg, add_neg_eq_zero]
  generalize ent (crossingKData R) x .xy = u
  induction u using induction_pt C with
  | h0 => simp [map_zero]
  | hadd u₁ u₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | hpt p q r s hr hs =>
    rw [envSandwich_pt, pt_d C hr s, map_add, map_zsmul, envSandwich_pt, envSandwich_pt,
      C.leibniz (p + -2) q _ s (SetLike.mul_mem_graded hr (psOmega_mem_grading R)) hs,
      C.leibniz p (-2) r _ hr (psOmega_mem_grading R), psOmega_d, mul_zero, smul_zero, add_zero]
    congr 1
    congr 1
    exact negOnePow_val_eq_of_even_sub ⟨-1, by ring⟩

lemma crossingOmegaMap_right (x : (crossingKBim R).rightModule.M)
    (c : (puncturedSquareFD R).toDGA.A) :
    let _ := (crossingKBim R).rightModule.rmodule
    crossingOmegaMap R (op c • x) = crossingOmegaMap R x * c := by
  let C := (puncturedSquareFD R).toDGA
  dsimp only
  change envSandwich R C (psOmega R)
      (ent (crossingKData R) (rightMulLin (bimOf (crossingKMod R)).rightModule c x) .xy) =
    envSandwich R C (psOmega R) (ent (crossingKData R) x .xy) * c
  rw [bimOf_rightMul (crossingKMod R) c x]
  change envSandwich R C (psOmega R) (ent (crossingKData R) x .xy * pt C 1 c) = _
  generalize ent (crossingKData R) x .xy = u
  induction u using induction_pt C with
  | h0 => simp [zero_mul, map_zero]
  | hadd u₁ u₂ h₁ h₂ => simp only [add_mul, map_add, h₁, h₂]
  | hpt p q r s hr hs =>
    rw [pt_mul_pt_one, envSandwich_pt, envSandwich_pt]
    simp only [mul_assoc]

lemma crossingOmegaMap_left {n : ℤ} {c : (puncturedSquareFD R).toDGA.A}
    (hc : c ∈ (puncturedSquareFD R).toDGA.grading n) (x : (crossingKBim R).rightModule.M) :
    crossingOmegaMap R (SquareZeroExtCarrier.leftAct (J := crossingKBim R) c x) =
      (n.negOnePow : ℤ) • (c * crossingOmegaMap R x) := by
  let C := (puncturedSquareFD R).toDGA
  have hs_left : ∀ (m : ℤ) (u : (E C).A), u ∈ (E C).grading m →
      envSandwich R C (psOmega R) (u * pt C c 1) =
        ((m * n).negOnePow : ℤ) • (c * envSandwich R C (psOmega R) u) := by
    intro m u hu
    change u ∈ DifferentialGradedAlgebra.tensorProductGrading (oppAlgebra C) C m at hu
    refine Submodule.span_induction
      (p := fun z _ ↦ envSandwich R C (psOmega R) (z * pt C c 1) =
        ((m * n).negOnePow : ℤ) • (c * envSandwich R C (psOmega R) z))
      ?_ (by simp)
      (fun z₁ z₂ _ _ h₁ h₂ ↦ by simp only [add_mul, map_add, mul_add, smul_add, h₁, h₂])
      (fun a z _ hz ↦ by simp only [smul_mul_assoc, map_smul, mul_smul_comm, smul_comm a, hz]) hu
    rintro _ ⟨q₁, q₂, r', s, hr', hs, hq, rfl⟩
    obtain ⟨r, rfl⟩ := (lo C).surjective r'
    have hr : r ∈ C.grading q₁ := by
      have := ((opposite R C).mem_grading_iff q₁ (lo C r)).mp hr'
      rwa [equiv_lo] at this
    change envSandwich R C (psOmega R) (pt C r s * pt C c 1) =
      ((m * n).negOnePow : ℤ) • (c * envSandwich R C (psOmega R) (pt C r s))
    rw [pt_mul C hr hs hc SetLike.GradedOne.one_mem, Units.smul_def, map_zsmul,
      envSandwich_pt, envSandwich_pt, mul_one]
    simp only [mul_assoc]
    congr 1
    exact negOnePow_val_eq_of_even_sub ⟨0, by rw [← hq]; ring⟩
  induction x using DirectSum.Decomposition.inductionOn (crossingKBim R).rightModule.grading with
  | zero => simp [SquareZeroExtCarrier.leftAct_zero_right, map_zero, mul_zero, smul_zero]
  | add x₁ x₂ h₁ h₂ =>
    rw [show SquareZeroExtCarrier.leftAct (J := crossingKBim R) c (x₁ + x₂) =
        SquareZeroExtCarrier.leftAct (J := crossingKBim R) c x₁ +
        SquareZeroExtCarrier.leftAct (J := crossingKBim R) c x₂ from
      SquareZeroExtCarrier.leftAct_add_right c x₁ x₂, map_add, h₁, h₂, map_add, mul_add, smul_add]
  | @homogeneous p x =>
    rw [show SquareZeroExtCarrier.leftAct (J := crossingKBim R) c x.1 =
        leftActionTotal C C (bimOf (crossingKMod R)).rightModule
          (bimOf (crossingKMod R)).leftAction.val c x.1 from rfl,
      bimOf_leftAction (crossingKMod R) ⟨c, hc⟩ x.2, map_zsmul]
    change ((n * p).negOnePow : ℤ) •
        envSandwich R C (psOmega R) (ent (crossingKData R) x.1 .xy * pt C c 1) =
      (n.negOnePow : ℤ) • (c * envSandwich R C (psOmega R) (ent (crossingKData R) x.1 .xy))
    have hxm : ent (crossingKData R) x.1 .xy ∈ (E C).grading (p - (-3)) := x.2 .xy
    rw [hs_left (p - (-3)) (ent (crossingKData R) x.1 .xy) hxm, smul_smul]
    congr 1
    rw [← Units.val_mul, ← Int.negOnePow_add]
    exact negOnePow_val_eq_of_even_sub ⟨n * p + n, by ring⟩

lemma psProjAA_crossingOmegaMap (x : (crossingKBim R).rightModule.M) :
    (psProjAA R).toAlgebraHom (crossingOmegaMap R x) = 0 := by
  let C := (puncturedSquareFD R).toDGA
  change (psProjAA R).toAlgebraHom (envSandwich R C (psOmega R) (ent (crossingKData R) x .xy)) = 0
  generalize ent (crossingKData R) x .xy = u
  induction u using induction_pt C with
  | h0 => simp [map_zero]
  | hadd u₁ u₂ h₁ h₂ => simp only [map_add, h₁, h₂, add_zero]
  | hpt p q r s hr hs =>
    rw [envSandwich_pt, map_mul, map_mul, psProjAA_psOmega, mul_zero, zero_mul]

private lemma aa_directed_coord (i₁ j₁ i₂ j₂ : Fin 8) (h : i₂ < i₁ ∨ j₂ < j₁) (z : (p1AA R).A) :
    (psIdem R (finProdFinEquiv (i₁, j₁))).d0.1 * z *
      (psIdem R (finProdFinEquiv (i₂, j₂))).d0.1 = 0 := by
  let e (x : Fin 8) := (p1PinFD R).idem (x : Fin (p1PinFD R).numVertices)
  obtain ⟨t, rfl⟩ := (aaOf R).surjective z
  induction t using TensorProduct.inductionOn with
  | add t₁ t₂ h₁ h₂ => simp only [map_add, mul_add, add_mul, h₁, h₂, add_zero]
  | tmul a b =>
    have he : ∀ u v : Fin 8, (psIdem R (finProdFinEquiv (u, v))).d0.1 =
        aaOf R (e u ⊗ₜ[R] e v) := fun u v ↦ by
      dsimp only [psIdem]
      rw [Equiv.symm_apply_apply]
      rfl
    rw [he i₁ j₁, he i₂ j₂]
    have h1 := gtmul_mul_deg0 R (e i₁) a (e j₁) b ((p1PinFD R).idem_deg0 _)
    have h2 := gtmul_mul_deg0_right R (e i₁ * a) (e i₂) (e j₁ * b) (e j₂)
      ((p1PinFD R).idem_deg0 _)
    have hmul : aaOf R (e i₁ ⊗ₜ[R] e j₁) * aaOf R (a ⊗ₜ[R] b) * aaOf R (e i₂ ⊗ₜ[R] e j₂) =
        aaOf R ((e i₁ * a * e i₂) ⊗ₜ[R] (e j₁ * b * e j₂)) :=
      (congrArg (· * aaOf R (e i₂ ⊗ₜ[R] e j₂)) h1).trans h2
    rw [hmul]
    rcases h with hi | hj
    · rw [(p1PinFD R).directed (i₁ : Fin (p1PinFD R).numVertices) (i₂ : Fin (p1PinFD R).numVertices)
        hi a, TensorProduct.zero_tmul, map_zero]
    · rw [(p1PinFD R).directed (j₁ : Fin (p1PinFD R).numVertices) (j₂ : Fin (p1PinFD R).numVertices)
        hj b, TensorProduct.tmul_zero, map_zero]

lemma ps_directed_coord (i₁ j₁ i₂ j₂ : Fin 8) (h : i₂ < i₁ ∨ j₂ < j₁)
    (c : (puncturedSquareFD R).toDGA.A) :
    (puncturedSquareFD R).idem (finProdFinEquiv (i₁, j₁) : Fin 64) * c *
      (puncturedSquareFD R).idem (finProdFinEquiv (i₂, j₂) : Fin 64) = 0 := by
  have hz : ∀ k : Fin 64, (psIdem R k).j1.1 = 0 ∧ (psIdem R k).j2.1 = 0 ∧
      (psIdem R k).u12.1 = 0 ∧ (psIdem R k).u21.1 = 0 := fun _ ↦ ⟨rfl, rfl, rfl, rfl⟩
  let k₁ : Fin 64 := finProdFinEquiv (i₁, j₁)
  let k₂ : Fin 64 := finProdFinEquiv (i₂, j₂)
  let c' : PSAlg R := c
  change psIdem R k₁ * c' * psIdem R k₂ = 0
  apply PSAlg.ext_val <;>
    simp only [PSAlg.mul_d0_val, PSAlg.mul_j1_val, PSAlg.mul_j2_val, PSAlg.mul_u12_val,
      PSAlg.mul_u21_val, PSAlg.zero_d0, PSAlg.zero_j1, PSAlg.zero_j2, PSAlg.zero_u12,
      PSAlg.zero_u21, ZeroMemClass.coe_zero, (hz k₁).1, (hz k₁).2.1, (hz k₁).2.2.1,
      (hz k₁).2.2.2, (hz k₂).1, (hz k₂).2.1, (hz k₂).2.2.1, (hz k₂).2.2.2,
      zero_mul, mul_zero, add_zero, zero_add] <;>
    exact aa_directed_coord R i₁ j₁ i₂ j₂ h _

private lemma psOmega_mul_left_idem_zero (c : (puncturedSquareFD R).toDGA.A) (l : Fin 8) :
    psOmega R * c * (puncturedSquareFD R).idem (finProdFinEquiv (l, (4 : Fin 8)) : Fin 64) = 0 := by
  let C := puncturedSquareFD R
  let e44 := C.idem (finProdFinEquiv ((4 : Fin 8), (4 : Fin 8)) : Fin 64)
  let e55 := C.idem (finProdFinEquiv ((5 : Fin 8), (5 : Fin 8)) : Fin 64)
  let el4 := C.idem (finProdFinEquiv (l, (4 : Fin 8)) : Fin 64)
  have hω : e44 * psOmega R * e55 = psOmega R := psOmega_idem R
  have hd : e55 * c * el4 = 0 := ps_directed_coord R 5 5 l 4 (Or.inr (by decide)) c
  calc psOmega R * c * el4 = (e44 * psOmega R * e55) * c * el4 := by rw [hω]
    _ = (e44 * psOmega R) * (e55 * c * el4) := by simp only [mul_assoc]
    _ = 0 := by rw [hd, mul_zero]

private lemma idem_mul_psOmega_zero (r : Fin 8) (c : (puncturedSquareFD R).toDGA.A) :
    (puncturedSquareFD R).idem (finProdFinEquiv (r, (5 : Fin 8)) : Fin 64) * c * psOmega R = 0 := by
  let C := puncturedSquareFD R
  let e44 := C.idem (finProdFinEquiv ((4 : Fin 8), (4 : Fin 8)) : Fin 64)
  let e55 := C.idem (finProdFinEquiv ((5 : Fin 8), (5 : Fin 8)) : Fin 64)
  let er5 := C.idem (finProdFinEquiv (r, (5 : Fin 8)) : Fin 64)
  have hω : e44 * psOmega R * e55 = psOmega R := psOmega_idem R
  have hd : er5 * c * e44 = 0 := ps_directed_coord R r 5 4 4 (Or.inr (by decide)) c
  calc er5 * c * psOmega R = er5 * c * (e44 * psOmega R * e55) := by rw [hω]
    _ = (er5 * c * e44) * (psOmega R * e55) := by simp only [mul_assoc]
    _ = 0 := by rw [hd, zero_mul]

lemma crossingOmegaMap_leftAct_zero {m : ℤ} {k₁ : (crossingKBim R).rightModule.M}
    (hk₁ : k₁ ∈ (crossingKBim R).rightModule.grading m) (k₂ : (crossingKBim R).rightModule.M) :
    SquareZeroExtCarrier.leftAct (J := crossingKBim R) (crossingOmegaMap R k₁) k₂ = 0 := by
  let C := puncturedSquareFD R
  have hωm := crossingOmegaMap_mem R m k₁ hk₁
  induction k₂ using DirectSum.Decomposition.inductionOn (crossingKBim R).rightModule.grading with
  | zero => exact SquareZeroExtCarrier.leftAct_zero_right _
  | add a b ha hb => rw [SquareZeroExtCarrier.leftAct_add_right, ha, hb, add_zero]
  | @homogeneous p k₂ =>
    rw [show SquareZeroExtCarrier.leftAct (J := crossingKBim R) (crossingOmegaMap R k₁) k₂.1 =
        leftActionTotal C.toDGA C.toDGA (bimOf (crossingKMod R)).rightModule
          (bimOf (crossingKMod R)).leftAction.val (crossingOmegaMap R k₁) k₂.1 from rfl,
      bimOf_leftAction (crossingKMod R) ⟨_, hωm⟩ k₂.2]
    apply ent_ext; funext γ
    change (((m + 1) * p).negOnePow : ℤ) •
        (ent (crossingKData R) k₂.1 γ * pt C.toDGA (crossingOmegaMap R k₁) 1) = 0
    rw [← f_ent (crossingKData R) k₂.1 γ,
      show (crossingKData R).f γ = pt C.toDGA
        (C.idem (finProdFinEquiv (crossingKLeft1 γ, (4 : Fin 8)) : Fin 64))
        (C.idem (finProdFinEquiv (crossingKRight1 γ, (5 : Fin 8)) : Fin 64)) from
          p1SliceEnv_pt_idem R (crossingKLeft1 γ) (crossingKRight1 γ)]
    suffices ∀ u : (E C.toDGA).A,
        pt C.toDGA (C.idem (finProdFinEquiv (crossingKLeft1 γ, (4 : Fin 8)) : Fin 64))
          (C.idem (finProdFinEquiv (crossingKRight1 γ, (5 : Fin 8)) : Fin 64)) *
        u * pt C.toDGA (crossingOmegaMap R k₁) 1 = 0 by
      rw [this, smul_zero]
    intro u
    induction u using induction_pt C.toDGA with
    | h0 => simp [mul_zero, zero_mul]
    | hadd u₁ u₂ h₁ h₂ => simp only [mul_add, add_mul, h₁, h₂, add_zero]
    | hpt q₁ q₂ c₁ c₂ hc₁ hc₂ =>
      rw [pt_mul_of_zero C.toDGA (C.idem_deg0 _) (C.idem_deg0 _),
        pt_mul C.toDGA
          (by simpa using SetLike.mul_mem_graded hc₁ (C.idem_deg0 _))
          (by simpa using SetLike.mul_mem_graded (C.idem_deg0 _) hc₂)
          hωm SetLike.GradedOne.one_mem]
      suffices ∀ v : (E C.toDGA).A,
          envSandwich R C.toDGA (psOmega R) v *
            (c₁ * C.idem (finProdFinEquiv (crossingKLeft1 γ, (4 : Fin 8)) : Fin 64)) = 0 by
        rw [show crossingOmegaMap R k₁ = envSandwich R C.toDGA (psOmega R)
          (ent (crossingKData R) k₁ .xy) from rfl, this, pt_zero_left, smul_zero]
      intro v
      induction v using induction_pt C.toDGA with
      | h0 => simp [map_zero, zero_mul]
      | hadd v₁ v₂ h₁ h₂ => simp only [map_add, add_mul, h₁, h₂, add_zero]
      | hpt _ _ r s _ _ =>
        let el4 := C.idem (finProdFinEquiv (crossingKLeft1 γ, (4 : Fin 8)) : Fin 64)
        rw [envSandwich_pt]
        calc r * psOmega R * s * (c₁ * el4) = r * (psOmega R * (s * c₁) * el4) := by
              simp only [mul_assoc]
          _ = 0 := by rw [psOmega_mul_left_idem_zero R (s * c₁) (crossingKLeft1 γ), mul_zero]

lemma crossingOmegaMap_rightAct_zero (k₁ k₂ : (crossingKBim R).rightModule.M) :
    let _ := (crossingKBim R).rightModule.rmodule
    op (crossingOmegaMap R k₂) • k₁ = 0 := by
  let C := puncturedSquareFD R
  dsimp only
  change rightMulLin (bimOf (crossingKMod R)).rightModule (crossingOmegaMap R k₂) k₁ = 0
  rw [bimOf_rightMul (crossingKMod R) (crossingOmegaMap R k₂) k₁]
  apply ent_ext; funext γ
  change ent (crossingKData R) k₁ γ * pt C.toDGA 1 (crossingOmegaMap R k₂) = 0
  rw [← f_ent (crossingKData R) k₁ γ,
    show (crossingKData R).f γ = pt C.toDGA
      (C.idem (finProdFinEquiv (crossingKLeft1 γ, (4 : Fin 8)) : Fin 64))
      (C.idem (finProdFinEquiv (crossingKRight1 γ, (5 : Fin 8)) : Fin 64)) from
        p1SliceEnv_pt_idem R (crossingKLeft1 γ) (crossingKRight1 γ)]
  generalize ent (crossingKData R) k₁ γ = u
  induction u using induction_pt C.toDGA with
  | h0 => simp [mul_zero, zero_mul]
  | hadd u₁ u₂ h₁ h₂ => simp only [mul_add, add_mul, h₁, h₂, add_zero]
  | hpt _ _ c₁ c₂ _ _ =>
    rw [pt_mul_of_zero C.toDGA (C.idem_deg0 _) (C.idem_deg0 _), pt_mul_pt_one]
    suffices ∀ v : (E C.toDGA).A,
        (C.idem (finProdFinEquiv (crossingKRight1 γ, (5 : Fin 8)) : Fin 64) * c₂) *
          envSandwich R C.toDGA (psOmega R) v = 0 by
      rw [show crossingOmegaMap R k₂ = envSandwich R C.toDGA (psOmega R)
        (ent (crossingKData R) k₂ .xy) from rfl, this, pt_zero_right]
    intro v
    induction v using induction_pt C.toDGA with
    | h0 => simp [map_zero, mul_zero]
    | hadd v₁ v₂ h₁ h₂ => simp only [map_add, mul_add, h₁, h₂, add_zero]
    | hpt _ _ r s _ _ =>
      let er5 := C.idem (finProdFinEquiv (crossingKRight1 γ, (5 : Fin 8)) : Fin 64)
      rw [envSandwich_pt]
      calc er5 * c₂ * (r * psOmega R * s) = (er5 * (c₂ * r) * psOmega R) * s := by
            simp only [mul_assoc]
        _ = 0 := by rw [idem_mul_psOmega_zero R (crossingKRight1 γ) (c₂ * r), zero_mul]

/-- Twisted differential `d(c, k) = (d_C c + ωMap k, d_K k)` on `SquareZeroExtCarrier C K`. -/
def crossingDiff :
    SquareZeroExtCarrier (puncturedSquareFD R).toDGA (crossingKBim R) →ₗ[R]
      SquareZeroExtCarrier (puncturedSquareFD R).toDGA (crossingKBim R) where
  toFun x := ⟨(puncturedSquareFD R).toDGA.d x.fst + crossingOmegaMap R x.snd,
    (crossingKBim R).rightModule.d x.snd⟩
  map_add' x y := by
    ext
    · simp only [SquareZeroExtCarrier.add_fst, SquareZeroExtCarrier.add_snd, map_add]; abel
    · exact map_add _ _ _
  map_smul' r x := by
    ext
    · simp only [SquareZeroExtCarrier.smul_fst, SquareZeroExtCarrier.smul_snd, map_smul,
        RingHom.id_apply, smul_add]
    · exact map_smul _ _ _

/-- The crossing DG algebra `B = C ⊕ K` (Construction 4.6) as a `DifferentialGradedAlgebra R`. -/
def crossingDGA : DifferentialGradedAlgebra.{0, 0} R where
  A := SquareZeroExtCarrier (puncturedSquareFD R).toDGA (crossingKBim R)
  grading := SquareZeroExtCarrier.grading (puncturedSquareFD R).toDGA (crossingKBim R)
  d := crossingDiff R
  d_comp_d := LinearMap.ext fun x ↦ by
    ext
    · change (puncturedSquareFD R).toDGA.d
          ((puncturedSquareFD R).toDGA.d x.fst + crossingOmegaMap R x.snd) +
          crossingOmegaMap R ((crossingKBim R).rightModule.d x.snd) = 0
      rw [map_add, show (puncturedSquareFD R).toDGA.d ((puncturedSquareFD R).toDGA.d x.fst) = 0 from
          LinearMap.congr_fun (puncturedSquareFD R).toDGA.d_comp_d x.fst,
        zero_add, crossingOmegaMap_d]
    · exact LinearMap.congr_fun (crossingKBim R).rightModule.d_comp_d x.snd
  d_mem n x hx :=
    ⟨add_mem ((puncturedSquareFD R).toDGA.d_mem n x.fst hx.1) (crossingOmegaMap_mem R n x.snd hx.2),
      (crossingKBim R).rightModule.d_mem n x.snd hx.2⟩
  leibniz n m x y hx hy := by
    let _ := (crossingKBim R).rightModule.rmodule
    ext
    · change (puncturedSquareFD R).toDGA.d (x.fst * y.fst) +
          crossingOmegaMap R (SquareZeroExtCarrier.leftAct (J := crossingKBim R) x.fst y.snd +
            op y.fst • x.snd) =
        ((puncturedSquareFD R).toDGA.d x.fst + crossingOmegaMap R x.snd) * y.fst +
          (n.negOnePow : ℤ) • (x.fst *
            ((puncturedSquareFD R).toDGA.d y.fst + crossingOmegaMap R y.snd))
      rw [(puncturedSquareFD R).toDGA.leibniz n m x.fst y.fst hx.1 hy.1, map_add,
        crossingOmegaMap_left R hx.1 y.snd, crossingOmegaMap_right R x.snd y.fst,
        add_mul, mul_add, smul_add]
      abel
    · have hl := congrArg SquareZeroExtCarrier.snd
        ((squareZeroExt (puncturedSquareFD R).toDGA (crossingKBim R)).leibniz n m x y hx hy)
      have h1 : SquareZeroExtCarrier.leftAct (J := crossingKBim R)
          ((puncturedSquareFD R).toDGA.d x.fst + crossingOmegaMap R x.snd) y.snd =
          SquareZeroExtCarrier.leftAct (J := crossingKBim R)
            ((puncturedSquareFD R).toDGA.d x.fst) y.snd := by
        rw [SquareZeroExtCarrier.leftAct_add_left, crossingOmegaMap_leftAct_zero R hx.2 y.snd,
          add_zero]
      have h2 : op ((puncturedSquareFD R).toDGA.d y.fst + crossingOmegaMap R y.snd) • x.snd =
          op ((puncturedSquareFD R).toDGA.d y.fst) • x.snd := by
        rw [MulOpposite.op_add, add_smul, crossingOmegaMap_rightAct_zero R x.snd y.snd, add_zero]
      change (crossingKBim R).rightModule.d
          (SquareZeroExtCarrier.leftAct (J := crossingKBim R) x.fst y.snd + op y.fst • x.snd) =
        SquareZeroExtCarrier.leftAct (J := crossingKBim R)
            ((puncturedSquareFD R).toDGA.d x.fst + crossingOmegaMap R x.snd) y.snd +
          op y.fst • (crossingKBim R).rightModule.d x.snd +
          (n.negOnePow : ℤ) • (SquareZeroExtCarrier.leftAct (J := crossingKBim R) x.fst
              ((crossingKBim R).rightModule.d y.snd) +
            op ((puncturedSquareFD R).toDGA.d y.fst + crossingOmegaMap R y.snd) • x.snd)
      rw [h1, h2]
      exact hl

end TwistingMap

/-! ## Section 4: `FiniteDirectedDGA` structure (ordered first by second coordinate) -/

section FiniteDirected

/-- Permutation `Fin 64 ≃ Fin 64` converting second-coordinate-first order `(j, i)` (in `B`) to
first-coordinate-first order `(i, j)` (in `C = puncturedSquareFD R`). -/
def crossingToPS : Fin 64 ≃ Fin 64 :=
  finProdFinEquiv.symm.trans ((Equiv.prodComm (Fin 8) (Fin 8)).trans finProdFinEquiv)

lemma finProdFinEquiv_symm_swap_val (k : Fin 64) :
    k.val = ((finProdFinEquiv (m := 8) (n := 8)).symm k).1.val * 8 +
      ((finProdFinEquiv (m := 8) (n := 8)).symm k).2.val := by
  change k.val = (k.val / 8) * 8 + k.val % 8
  omega

lemma snd_le_of_lt_fin64 {k₁ k₂ : Fin 64} (hlt : k₂ < k₁) :
    ((finProdFinEquiv (m := 8) (n := 8)).symm k₂).1 ≤
      ((finProdFinEquiv (m := 8) (n := 8)).symm k₁).1 ∧
    (((finProdFinEquiv (m := 8) (n := 8)).symm k₂).1 <
        ((finProdFinEquiv (m := 8) (n := 8)).symm k₁).1 ∨
      ((finProdFinEquiv (m := 8) (n := 8)).symm k₂).2 <
        ((finProdFinEquiv (m := 8) (n := 8)).symm k₁).2) := by
  have h1 := finProdFinEquiv_symm_swap_val k₁
  have h2 := finProdFinEquiv_symm_swap_val k₂
  have hb1 := ((finProdFinEquiv (m := 8) (n := 8)).symm k₁).2.isLt
  have hb2 := ((finProdFinEquiv (m := 8) (n := 8)).symm k₂).2.isLt
  have hlt' : k₂.val < k₁.val := hlt
  constructor <;> omega

variable (R : Type) [CommRing R]

private lemma bimOf_leftAct_idem (c : (puncturedSquareFD R).toDGA.A)
    (hc : c ∈ (puncturedSquareFD R).toDGA.grading 0) (k : (crossingKMod R).M) :
    SquareZeroExtCarrier.leftAct (J := crossingKBim R) c k =
      rightMulLin (crossingKMod R) (pt (puncturedSquareFD R).toDGA c 1) k := by
  induction k using DirectSum.Decomposition.inductionOn (crossingKMod R).grading with
  | zero =>
    rw [SquareZeroExtCarrier.leftAct_zero_right, map_zero]
  | add k₁ k₂ h₁ h₂ =>
    rw [SquareZeroExtCarrier.leftAct_add_right, h₁, h₂, map_add]
  | @homogeneous p k =>
    have hL := bimOf_leftAction (crossingKMod R) ⟨c, hc⟩ k.2
    rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul] at hL
    exact hL

lemma crossingK_idem_mul_eq (a b : (puncturedSquareFD R).toDGA.A)
    (ha : a ∈ (puncturedSquareFD R).toDGA.grading 0) (k : (crossingKBim R).rightModule.M)
    (γ : CrossingKIdx) :
    let _ := (crossingKBim R).rightModule.rmodule
    ent (crossingKData R)
        (SquareZeroExtCarrier.leftAct (J := crossingKBim R) a (op b • k)) γ =
      ent (crossingKData R) k γ * pt (puncturedSquareFD R).toDGA a b := by
  dsimp only
  rw [bimOf_leftAct_idem R a ha]
  change ent (crossingKData R)
      (rightMulLin (bimOf (crossingKMod R)).rightModule b k) γ *
      pt (puncturedSquareFD R).toDGA a 1 = _
  rw [bimOf_rightMul (crossingKMod R) b k]
  change (ent (crossingKData R) k γ * pt (puncturedSquareFD R).toDGA 1 b) *
      pt (puncturedSquareFD R).toDGA a 1 = _
  rw [mul_assoc]
  congr 1
  induction b using DirectSum.Decomposition.inductionOn (puncturedSquareFD R).toDGA.grading with
  | zero => simp [pt_zero_right, zero_mul]
  | add b₁ b₂ h₁ h₂ => simp only [pt_add_right, add_mul, h₁, h₂]
  | @homogeneous q b =>
    rw [pt_mul _ SetLike.GradedOne.one_mem b.2 ha SetLike.GradedOne.one_mem]
    simp

lemma crossingK_directed_snd (i₁ j₁ i₂ j₂ : Fin 8) (hle : j₂ ≤ j₁)
    (k : (crossingKBim R).rightModule.M) :
    let C := puncturedSquareFD R
    let _ := (crossingKBim R).rightModule.rmodule
    SquareZeroExtCarrier.leftAct (J := crossingKBim R)
      (C.idem (finProdFinEquiv (i₁, j₁) : Fin 64))
      (op (C.idem (finProdFinEquiv (i₂, j₂) : Fin 64)) • k) = 0 := by
  let C := puncturedSquareFD R
  apply ent_ext; funext γ
  rw [show ent (crossingKData R) (0 : (crossingKMod R).M) γ = 0 from rfl,
    crossingK_idem_mul_eq R _ _ (C.idem_deg0 _), ← f_ent (crossingKData R) k γ,
    show (crossingKData R).f γ = pt C.toDGA
      (C.idem (finProdFinEquiv (crossingKLeft1 γ, (4 : Fin 8)) : Fin 64))
      (C.idem (finProdFinEquiv (crossingKRight1 γ, (5 : Fin 8)) : Fin 64)) from
        p1SliceEnv_pt_idem R (crossingKLeft1 γ) (crossingKRight1 γ)]
  generalize ent (crossingKData R) k γ = u
  induction u using induction_pt C.toDGA with
  | h0 => simp [mul_zero, zero_mul]
  | hadd u₁ u₂ h₁ h₂ => simp only [mul_add, add_mul, h₁, h₂, add_zero]
  | hpt p q c₁ c₂ _ _ =>
    rw [pt_mul_of_zero C.toDGA (C.idem_deg0 _) (C.idem_deg0 _),
      pt_mul_pt_zero C.toDGA _ _ (C.idem_deg0 _) (C.idem_deg0 _)]
    by_cases h4 : (4 : Fin 8) < j₁
    · rw [← mul_assoc, ps_directed_coord R i₁ j₁ (crossingKLeft1 γ) 4 (Or.inr h4) c₁, pt_zero_left]
    · have h5 : j₂ < (5 : Fin 8) := by omega
      rw [ps_directed_coord R (crossingKRight1 γ) 5 i₂ j₂ (Or.inr h5) c₂, pt_zero_right]

/-- Vertex idempotents of `crossingFD R` (indexed second-coordinate-first via `crossingToPS`). -/
def crossingIdem (k : Fin 64) : (crossingDGA R).A :=
  ⟨(puncturedSquareFD R).idem (crossingToPS k), 0⟩

/-- Basis index type of `crossingFD R`: basis of `C` plus basis of `K` (from `C.envelopingFD`). -/
abbrev CrossingBasisIdx (R : Type) [CommRing R] : Type :=
  Fin (puncturedSquareFD R).dim ⊕
    (Σ γ : CrossingKIdx,
      { α : Fin (puncturedSquareFD R).envelopingFD.dim //
        (puncturedSquareFD R).envelopingFD.basisSrc α = crossingKEnvVert R γ })

/-- Finite homogeneous, vertex-bi-homogeneous `R`-basis of `crossingDGA R`. -/
def crossingRawBasis : Module.Basis (CrossingBasisIdx R) R (crossingDGA R).A := by
  let C := puncturedSquareFD R
  let CE := C.envelopingFD
  let kEquiv : ((γ : CrossingKIdx) → CE.vertexProjSubmodule (crossingKEnvVert R γ)) ≃ₗ[R]
      (crossingKMod R).M :=
    { toFun := fun f ↦ (⟨fun γ ↦ (f γ).1, fun γ ↦ by
        rw [crossingKData_f]; exact (f γ).2⟩ : sub (crossingKData R))
      invFun := fun k γ ↦ ⟨ent (crossingKData R) k γ, by
        have h := f_ent (crossingKData R) k γ
        rwa [crossingKData_f] at h⟩
      left_inv := fun _ ↦ funext fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ ent_ext _ (funext fun _ ↦ rfl)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let kBasis : Module.Basis
      (Σ γ : CrossingKIdx, { α : Fin CE.dim // CE.basisSrc α = crossingKEnvVert R γ })
      R (crossingKMod R).M :=
    (Pi.basis fun γ ↦ CE.vertexProjBasis (crossingKEnvVert R γ)).map kEquiv
  let prodEquiv : (C.toDGA.A × (crossingKMod R).M) ≃ₗ[R] (crossingDGA R).A :=
    { toFun := fun p ↦ ⟨p.1, p.2⟩
      invFun := fun x ↦ (x.fst, x.snd)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact (C.basis.prod kBasis).map prodEquiv

lemma crossingRawBasis_inr_ent (i : CrossingKIdx)
    (α : { α : Fin (puncturedSquareFD R).envelopingFD.dim //
      (puncturedSquareFD R).envelopingFD.basisSrc α = crossingKEnvVert R i })
    (j : CrossingKIdx) :
    ent (crossingKData R) (crossingRawBasis R (.inr ⟨i, α⟩)).snd j =
      if j = i then (puncturedSquareFD R).envelopingFD.basis α.1 else 0 := by
  simp only [crossingRawBasis, Module.Basis.map_apply, Module.Basis.prod_apply,
    LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inr,
    Function.comp_apply, LinearMap.inr_apply, Pi.basis_apply, ent]
  by_cases hji : j = i
  · subst hji
    simp [FiniteDirectedDGA.vertexProjBasis]
  · simp [hji, Pi.single_eq_of_ne]

/-- The 64-vertex crossing DG algebra `B` (Construction 4.6) as a `FiniteDirectedDGA R`,
with vertices ordered first by the second coordinate (`crossingToPS`). -/
def crossingFD : FiniteDirectedDGA R := by
  classical
  let C := puncturedSquareFD R
  let CE := C.envelopingFD
  letI : Fintype (CrossingBasisIdx R) := Fintype.ofFinite (CrossingBasisIdx R)
  let e : CrossingBasisIdx R ≃ Fin (Fintype.card (CrossingBasisIdx R)) :=
    Fintype.equivFin (CrossingBasisIdx R)
  refine
    { toDGA := crossingDGA R
      numVertices := 64
      idem := crossingIdem R
      idem_mul := fun k₁ k₂ ↦ ?_
      sum_idem := ?_
      idem_deg0 := fun k ↦ ⟨C.idem_deg0 _, Submodule.zero_mem _⟩
      idem_d := fun k ↦ ?_
      directed := fun k₁ k₂ hlt x ↦ ?_
      diag_eq := fun k x ↦ ?_
      diag_inj := fun k r hr ↦ C.diag_inj (crossingToPS k) r
        (congrArg SquareZeroExtCarrier.fst hr)
      dim := Fintype.card (CrossingBasisIdx R)
      basis := (crossingRawBasis R).reindex e
      basisDeg := fun γ ↦ match e.symm γ with
        | .inl α => C.basisDeg α
        | .inr ⟨i, α⟩ => CE.basisDeg α.1 + (crossingKData R).deg i
      basis_mem := fun γ ↦ ?_
      basisSrc := fun γ ↦ match e.symm γ with
        | .inl α => crossingToPS.symm (C.basisSrc α)
        | .inr ⟨_, α⟩ =>
          let p : Fin C.oppFD.numVertices × Fin C.numVertices :=
            finProdFinEquiv.symm (CE.basisTgt α.1)
          crossingToPS.symm (p.1.rev : Fin 64)
      basisTgt := fun γ ↦ match e.symm γ with
        | .inl α => crossingToPS.symm (C.basisTgt α)
        | .inr ⟨_, α⟩ =>
          let p : Fin C.oppFD.numVertices × Fin C.numVertices :=
            finProdFinEquiv.symm (CE.basisTgt α.1)
          crossingToPS.symm (p.2 : Fin 64)
      basis_idem := fun γ ↦ ?_ }
  · apply SquareZeroExtCarrier.ext
    · change C.idem (crossingToPS k₁) * C.idem (crossingToPS k₂) = _
      rw [C.idem_mul]
      by_cases h : k₁ = k₂
      · subst h; simp only [↓reduceIte]; rfl
      · simp only [h, crossingToPS.injective.ne h, ↓reduceIte]; rfl
    · dsimp only [crossingDGA, crossingIdem]
      by_cases h : k₁ = k₂
      · subst h; simp [SquareZeroExtCarrier.leftAct_zero_right]
      · simp [h, SquareZeroExtCarrier.leftAct_zero_right]
  · let p1 : (crossingDGA R).A →ₗ[R] C.toDGA.A :=
      { toFun := fun x ↦ x.fst, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let p2 : (crossingDGA R).A →ₗ[R] (crossingKBim R).rightModule.M :=
      { toFun := fun x ↦ x.snd, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    apply SquareZeroExtCarrier.ext
    · change p1 (∑ k : Fin 64, crossingIdem R k) = 1
      rw [map_sum]
      exact (crossingToPS.sum_comp C.idem).trans C.sum_idem
    · change p2 (∑ k : Fin 64, crossingIdem R k) = 0
      rw [map_sum]; simp [p2, crossingIdem]
  · apply SquareZeroExtCarrier.ext
    · change C.toDGA.d (C.idem (crossingToPS k)) + crossingOmegaMap R 0 = 0
      rw [C.idem_d, map_zero, add_zero]
    · change (crossingKBim R).rightModule.d 0 = 0; exact map_zero _
  · obtain ⟨hle, hlt'⟩ := snd_le_of_lt_fin64 hlt
    let p₁ := (finProdFinEquiv (m := 8) (n := 8)).symm k₁
    let p₂ := (finProdFinEquiv (m := 8) (n := 8)).symm k₂
    have hk₁ : crossingToPS k₁ = finProdFinEquiv (p₁.2, p₁.1) := rfl
    have hk₂ : crossingToPS k₂ = finProdFinEquiv (p₂.2, p₂.1) := rfl
    have hcoord : p₂.2 < p₁.2 ∨ p₂.1 < p₁.1 := hlt'.symm
    apply SquareZeroExtCarrier.ext
    · change C.idem (crossingToPS k₁) * x.fst * C.idem (crossingToPS k₂) = 0
      rw [hk₁, hk₂]; exact ps_directed_coord R p₁.2 p₁.1 p₂.2 p₂.1 hcoord x.fst
    · dsimp only [crossingDGA, crossingIdem]
      simp only [SquareZeroExtCarrier.mul_snd, SquareZeroExtCarrier.mul_fst,
        SquareZeroExtCarrier.leftAct_zero_right, zero_add, add_zero, smul_zero,
        SquareZeroExtCarrier.zero_snd, hk₁, hk₂]
      rw [← SquareZeroExtCarrier.leftAct_commutes_right]
      exact crossingK_directed_snd R p₁.2 p₁.1 p₂.2 p₂.1 hle x.snd
  · obtain ⟨r, hr⟩ := C.diag_eq (crossingToPS k) x.fst
    let p := (finProdFinEquiv (m := 8) (n := 8)).symm k
    have hk : crossingToPS k = finProdFinEquiv (p.2, p.1) := rfl
    refine ⟨r, ?_⟩
    apply SquareZeroExtCarrier.ext
    · exact hr
    · dsimp only [crossingDGA, crossingIdem]
      simp only [SquareZeroExtCarrier.mul_snd, SquareZeroExtCarrier.mul_fst,
        SquareZeroExtCarrier.leftAct_zero_right, zero_add, add_zero, smul_zero,
        SquareZeroExtCarrier.smul_snd, hk]
      rw [← SquareZeroExtCarrier.leftAct_commutes_right]
      exact crossingK_directed_snd R p.2 p.1 p.2 p.1 le_rfl x.snd
  · rw [Module.Basis.reindex_apply]
    rcases e.symm γ with α | ⟨i, α⟩
    · simp only [crossingRawBasis, Module.Basis.map_apply, Module.Basis.prod_apply,
        LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl]
      exact ⟨C.basis_mem α, Submodule.zero_mem _⟩
    · refine ⟨?_, fun j ↦ ?_⟩
      · simp only [crossingRawBasis, Module.Basis.map_apply, Module.Basis.prod_apply,
          LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inr]
        exact Submodule.zero_mem _
      change ent (crossingKData R) (crossingRawBasis R (.inr ⟨i, α⟩)).snd j ∈ _
      rw [crossingRawBasis_inr_ent]
      split_ifs with hji
      · subst hji
        dsimp only
        rw [add_sub_cancel_right]
        exact CE.basis_mem α.1
      · exact Submodule.zero_mem _
  · rw [Module.Basis.reindex_apply]
    rcases e.symm γ with α | ⟨i, α⟩
    · apply SquareZeroExtCarrier.ext
      · simp only [crossingRawBasis, Module.Basis.map_apply, Module.Basis.prod_apply,
          LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl,
          SquareZeroExtCarrier.mul_fst, crossingIdem, Equiv.apply_symm_apply]
        exact C.basis_idem α
      · dsimp only [crossingDGA, crossingRawBasis, crossingIdem]
        simp [SquareZeroExtCarrier.leftAct_zero_right]
    · let p : Fin C.oppFD.numVertices × Fin C.numVertices :=
        finProdFinEquiv.symm (CE.basisTgt α.1)
      have hid : pt C.toDGA (C.idem (p.1.rev : Fin 64)) (C.idem (p.2 : Fin 64)) =
          CE.idem (CE.basisTgt α.1) := by
        rw [pt_idem_eq_enveloping]
        congr 1
        simp only [p, Fin.rev_rev, Prod.mk.eta, Equiv.apply_symm_apply]
      have htgt : CE.basis α.1 * CE.idem (CE.basisTgt α.1) = CE.basis α.1 := by
        conv_lhs => rw [← CE.basis_idem α.1]
        rw [mul_assoc, CE.idem_self, CE.basis_idem α.1]
      apply SquareZeroExtCarrier.ext
      · dsimp only [crossingDGA, crossingRawBasis, crossingIdem]
        simp
      · dsimp only [crossingDGA, crossingIdem]
        simp only [SquareZeroExtCarrier.mul_snd, SquareZeroExtCarrier.mul_fst,
          SquareZeroExtCarrier.leftAct_zero_right, zero_add, add_zero, smul_zero,
          SquareZeroExtCarrier.leftAct_commutes_right, Equiv.apply_symm_apply]
        apply ent_ext; funext j
        rw [← SquareZeroExtCarrier.leftAct_commutes_right,
          crossingK_idem_mul_eq R _ _ (C.idem_deg0 _), hid]
        let v : CE.toDGA.A := ent (crossingKData R) (crossingRawBasis R (.inr ⟨i, α⟩)).snd j
        have hv : v = if j = i then CE.basis α.1 else 0 := crossingRawBasis_inr_ent R i α j
        change v * CE.idem (CE.basisTgt α.1) = v
        rw [hv]
        split_ifs
        · exact htgt
        · exact zero_mul _

end FiniteDirected

/-! ## Section 5: Canonical DG algebra maps and graph modules `U_n` -/

section MapsAndModules

variable (R : Type) [CommRing R]

/-- Canonical DG algebra inclusion `C → B` sending `c ↦ (c, 0)`. -/
def crossingInclC : (puncturedSquareFD R).toDGA.Hom (crossingFD R).toDGA where
  toAlgebraHom :=
    { toFun := fun c ↦ ⟨c, 0⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ by
        dsimp only [crossingFD, crossingDGA]
        apply SquareZeroExtCarrier.ext <;> simp [SquareZeroExtCarrier.leftAct_zero_right]
      map_zero' := rfl
      map_add' := fun _ _ ↦ by
        dsimp only [crossingFD, crossingDGA]
        apply SquareZeroExtCarrier.ext <;> simp
      commutes' := fun _ ↦ by
        dsimp only [crossingFD, crossingDGA]
        apply SquareZeroExtCarrier.ext <;> simp }
  map_grading _ _ hc := ⟨hc, Submodule.zero_mem _⟩
  map_d c := by
    apply SquareZeroExtCarrier.ext
    · change (puncturedSquareFD R).toDGA.d c =
        (puncturedSquareFD R).toDGA.d c + crossingOmegaMap R 0
      rw [map_zero, add_zero]
    · change (0 : (crossingKBim R).rightModule.M) = (crossingKBim R).rightModule.d 0
      exact (map_zero _).symm

/-- Canonical DG algebra projection `B → A ⊗ A` sending `(c, k) ↦ psProjAA R c`. -/
def crossingProjAA :
    (crossingFD R).toDGA.Hom ((p1PinFD R).tensorFD (p1PinFD R)).toDGA where
  toAlgebraHom :=
    { toFun := fun x ↦ (psProjAA R).toAlgebraHom x.fst
      map_one' := map_one _
      map_mul' := fun _ _ ↦ map_mul _ _ _
      map_zero' := map_zero _
      map_add' := fun _ _ ↦ map_add _ _ _
      commutes' := fun r ↦ by
        change (psProjAA R).toAlgebraHom (algebraMap R _ r) = _
        exact AlgHom.commutes _ r }
  map_grading n x hx := (psProjAA R).map_grading n x.fst hx.1
  map_d x := by
    change (psProjAA R).toAlgebraHom
        ((puncturedSquareFD R).toDGA.d x.fst + crossingOmegaMap R x.snd) =
      ((p1PinFD R).tensorFD (p1PinFD R)).toDGA.d ((psProjAA R).toAlgebraHom x.fst)
    rw [map_add, psProjAA_crossingOmegaMap, add_zero]
    exact (psProjAA R).map_d x.fst

lemma crossingProjAA_comp_inclC :
    (crossingProjAA R).comp (crossingInclC R) = psProjAA R := by
  apply dgaHom_ext; intro _; rfl

/-- The crossing graph module `U_n` over `B` (Construction 4.6): `Y_n` with `K` acting by `0`,
defined as the restriction of `L_n ⊠ L_n` along `crossingProjAA R : B → A ⊗ A`. -/
def crossingGraphMod (n : ℕ) : DifferentialGradedModule.{0, 0, 0} (crossingFD R).toDGA :=
  DifferentialGradedModule.restrictScalars (crossingProjAA R)
    (dgExtModule (graphModPin R n) (graphModPin R n))

lemma crossingGraphMod_grading_eq_bot (n : ℕ) {q : ℤ} (hq : q < 0 ∨ 2 < q) :
    (crossingGraphMod R n).grading q = ⊥ :=
  psGraphMod_grading_eq_bot R n hq

instance instModuleFiniteCrossingGraphMod (n : ℕ) :
    Module.Finite R (crossingGraphMod R n).M :=
  instModuleFinitePsGraphMod R n

/-- Shifting `crossingGraphMod R n` by `2` places it in nonpositive cohomological degrees. -/
lemma crossingGraphMod_shift2_isNonposMod (n : ℕ) :
    (crossingFD R).IsNonposMod (DifferentialGradedModule.shift (crossingGraphMod R n) 2) :=
  fun q hq ↦ crossingGraphMod_grading_eq_bot R n (by omega)

/-- Finite vertex-cell resolution of `crossingGraphMod ℤ n` (`U_n`) over `crossingFD ℤ`. -/
theorem exists_crossingGraphRes (n : ℕ) :
    ∃ (P : DifferentialGradedModule.{0, 0, 0} (crossingFD ℤ).toDGA)
      (q : P ⟶ crossingGraphMod ℤ n),
      (crossingFD ℤ).HasFiniteVertexCell P ∧
      QuasiIso ((forgetToCochainComplex (crossingFD ℤ).toDGA).map q) := by
  have hfg : (crossingFD ℤ).HasBoundedFGCohomology (crossingGraphMod ℤ n) := by
    let _ := (crossingGraphMod ℤ n).rmodule
    refine ⟨⟨0, 2, fun i m hm ↦ ⟨fun a b ↦ ?_⟩⟩, fun i m ↦ ?_⟩
    · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
      congr 1; apply Subtype.ext
      have hbot := crossingGraphMod_grading_eq_bot ℤ n hm
      have hx := x.2.1; rw [hbot] at hx
      have hy := y.2.1; rw [hbot] at hy
      exact hx.trans hy.symm
    · have : IsNoetherian ℤ (crossingGraphMod ℤ n).M :=
        isNoetherian_of_isNoetherianRing_of_finite ℤ _
      have : Module.Finite ℤ ((crossingFD ℤ).vertexCocycles (crossingGraphMod ℤ n) i m) :=
        Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
      exact Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.Quotient.mk_surjective _)
  exact (crossingFD ℤ).exists_finiteVertexCell_qiso_of_boundedFGCohomology
    (crossingGraphMod ℤ n) hfg

end MapsAndModules

end IntegralARC.Crossing
