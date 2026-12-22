/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Crossing.ShuffleExt
public import IntegralARC.Crossing.DiagRes
public import IntegralARC.ProjectiveLine.Successor

/-! # Twisted bimodule matrices, `P1DiagLift`, and gluing into `CrossingP1Lift` (Prop. 4.8)

Over an arbitrary commutative ring `(R : Type) [CommRing R]`, builds the cohomological lifting
toolkit and gluing step for Proposition 4.8:

1. **`DGMQuasiIso`, `exists_lift_of_quasiIso`, `TwistBim`, and `P1TwistLift`:**
   - `exists_lift_of_quasiIso`: lifts a cocycle `α` of degree `m + 1` whose image under a
     quasi-isomorphism `g` equals `d β` to `α'` of degree `m` and `h` of degree `m - 1` with
     `d α' = α` and `β - g α' = d h`.
   - `TwistBim data M m`: degree-`m` twisted `α × α` matrices over a right DG `Env.E U`-module
     `M`, cut on the left by `data.f j` and on the right by `data.f i`, with differential
     `TwistBim.d` (`TwistBim.d_d`), degree-`0` left/right actions `TwistBim.lmul0` /
     `TwistBim.rmul0`, signed enveloping action `TwistBim.envActEntry`, strict identification
     `TwistBim.regEquiv` when `M = regΔ U`, functoriality `TwistBim.map`, and quasi-isomorphism
     preservation `TwistBim.map_quasiIso` whenever `data` carries a strict weight `w : α → ℕ`.
   - `P1TwistLift`: lifting data for a finite twisted `Env.E A`-complex `T` along a DG map
     `ρ : A → TwistEnd.dga data` into `TwistBim data M`.
2. **`P1DiagLift R` and `P1DiagDualLift R`:**
   - Specializations to `p1DiagResData R` (strictly fixing `a` at `.inl 5`, `.inl 4`, and `b` at
     `.inr p1PinIdx`) and `p1DiagResDualData R` (strictly fixing `bDual` at `.inr p1PinIdx` and
     `aDual` at `.inl 5`) over `p1SuccDataU R true`.
3. **`crossingP1LiftOfDiag : P1DiagLift R → P1DiagDualLift R → CrossingP1Lift R`:**
   - Glues `P1DiagLift R` (into `.b1` and `.b3`) and `P1DiagDualLift R` (into `.b0`, `.b2`, `.b4`)
     together with the explicit single-entry matrices for `.xy`, `.yy`, `.b5` into a full
     `CrossingP1Lift R` (feeding directly into `crossingKLiftOfP1` from `ShuffleExt.lean`).
-/

@[expose] public noncomputable section

namespace IntegralARC.Crossing

open CategoryTheory TauCeti TauCeti.PathAlgebra MulOpposite
open DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule
  DifferentialGraded.Bimodule
open IntegralARC.Lift IntegralARC.Line IntegralARC.Kernel IntegralARC.Kernel.Env
  IntegralARC.ProjectiveLine IntegralARC.PuncturedSquare
open scoped TensorProduct DirectSum GradedTensorProduct BigOperators

set_option backward.isDefEq.respectTransparency false

local instance (priority := high) dlAlgModHigh {R : Type 0} [CommRing R]
    (A : DifferentialGradedAlgebra.{0, 0} R) : Module R A.A := A.isAlg.toModule

local instance (priority := high) dlModModHigh {R : Type 0} [CommRing R]
    {A : DifferentialGradedAlgebra.{0, 0} R} (M : DifferentialGradedModule.{0, 0, 0} A) :
    Module R M.M := M.module

local instance (priority := high) dlModRModHigh {R : Type 0} [CommRing R]
    {A : DifferentialGradedAlgebra.{0, 0} R} (M : DifferentialGradedModule.{0, 0, 0} A) :
    Module A.Aᵐᵒᵖ M.M := M.rmodule

/-! ## Section 1: Elementary quasi-isomorphism lifting -/

section QILift

variable {R : Type} [CommRing R]

/-- Elementary degreewise quasi-isomorphism predicate for a morphism of DG modules. -/
def DGMQuasiIso {A : DifferentialGradedAlgebra.{0, 0} R}
    {M N : DifferentialGradedModule.{0, 0, 0} A} (g : M ⟶ N) : Prop :=
  (∀ (m : ℤ) (y : N.M), y ∈ N.grading m → N.d y = 0 →
    ∃ (x : M.M) (h : N.M), x ∈ M.grading m ∧ M.d x = 0 ∧
      h ∈ N.grading (m - 1) ∧ N.d h = g.toFun x - y) ∧
  (∀ (m : ℤ) (x : M.M), x ∈ M.grading (m + 1) → M.d x = 0 →
    (∃ y : N.M, y ∈ N.grading m ∧ N.d y = g.toFun x) →
    ∃ u : M.M, u ∈ M.grading m ∧ M.d u = x)

/-- Lifting a relative cocycle across a quasi-isomorphism of degreewise `R`-modules: if
`dX α = 0` and `dY β = g α`, there exist `α'` of degree `m` and `h` of degree `m - 1` with
`dX α' = α` and `β - g α' = dY h`. -/
lemma exists_lift_of_quasiIso {X Y : ℤ → Type}
    [∀ m, AddCommGroup (X m)] [∀ m, Module R (X m)]
    [∀ m, AddCommGroup (Y m)] [∀ m, Module R (Y m)]
    (dX : ∀ m, X m →ₗ[R] X (m + 1)) (dY : ∀ m, Y m →ₗ[R] Y (m + 1))
    (g : ∀ m, X m →ₗ[R] Y m)
    (hcomm : ∀ m x, dY m (g m x) = g (m + 1) (dX m x))
    (hsurj : ∀ (m : ℤ) (y : Y m), dY m y = 0 →
      ∃ (x : X m) (h : Y (m - 1)), dX m x = 0 ∧
        cast (congrArg Y (sub_add_cancel m 1)) (dY (m - 1) h) = g m x - y)
    (hinj : ∀ (m : ℤ) (x : X (m + 1)) (y : Y m), dX (m + 1) x = 0 →
      dY m y = g (m + 1) x → ∃ u : X m, dX m u = x)
    (m : ℤ) (α : X (m + 1)) (β : Y m)
    (hα : dX (m + 1) α = 0) (hβ : dY m β = g (m + 1) α) :
    ∃ (α' : X m) (h : Y (m - 1)), dX m α' = α ∧
      β - g m α' = cast (congrArg Y (sub_add_cancel m 1)) (dY (m - 1) h) := by
  obtain ⟨u, hu⟩ := hinj m α β hα hβ
  have hz : dY m (β - g m u) = 0 := by
    rw [map_sub, hβ, hcomm, hu, sub_self]
  obtain ⟨c, h, hc, hh⟩ := hsurj m (β - g m u) hz
  refine ⟨u + c, -h, by rw [map_add, hu, hc, add_zero], ?_⟩
  have hcast : ∀ {a b : ℤ} (hab : a = b) (z : Y a),
      cast (congrArg Y hab) (-z) = -(cast (congrArg Y hab) z) := by
    rintro a _ rfl z; rfl
  rw [map_neg, hcast (sub_add_cancel m 1), hh, map_add]
  abel

end QILift

/-! ## Section 2: Bimodule left/right actions and twisted matrix bimodules `TwistBim` -/

section TwistBimSec

variable {R : Type} [CommRing R]

private lemma dl_negOnePow_eq {a b : ℤ} (h : Even (a - b)) :
    (a.negOnePow : ℤ) = (b.negOnePow : ℤ) :=
  negOnePow_val_eq_of_even_sub h

private lemma dl_negOnePow_sq (n : ℤ) : (n.negOnePow : ℤ) * (n.negOnePow : ℤ) = 1 := by
  rw [← Units.val_mul, Int.units_mul_self, Units.val_one]

private lemma op_zsmul_smul {A : DifferentialGradedAlgebra.{0, 0} R}
    (M : DifferentialGradedModule.{0, 0, 0} A) (c : ℤ) (a : A.A) (x : M.M) :
    op (c • a) • x = c • (op a • x) := by
  change (c • op a) • x = c • (op a • x)
  exact smul_assoc c (op a) x

/-- Left action of `u : U.A` on a homogeneous element `x : M.M` of degree `q` in a right DG
`Env.E U`-module `M`, matching `r * a` on `regΔ U`. -/
def bimLMul {U : DifferentialGradedAlgebra.{0, 0} R}
    (M : DifferentialGradedModule.{0, 0, 0} (E U)) (q : ℤ) (u : U.A) (x : M.M) : M.M :=
  op (Env.pt U (Env.tw U q u) 1) • x

/-- Right action of `v : U.A` on an element `x : M.M` in a right DG `Env.E U`-module `M`,
matching `a * s` on `regΔ U`. -/
def bimRMul {U : DifferentialGradedAlgebra.{0, 0} R}
    (M : DifferentialGradedModule.{0, 0, 0} (E U)) (x : M.M) (v : U.A) : M.M :=
  op (Env.pt U 1 v) • x

section BimMulLemmas

variable {U : DifferentialGradedAlgebra.{0, 0} R}
  (M : DifferentialGradedModule.{0, 0, 0} (E U))

lemma bimLMul_of_mem {p q : ℤ} {u : U.A} (hu : u ∈ U.grading p) (x : M.M) :
    bimLMul M q u x = ((q * p).negOnePow : ℤ) • (op (Env.pt U u 1) • x) := by
  rw [bimLMul, Env.tw_of_mem U q hu, Env.pt_zsmul_left, op_zsmul_smul, mul_comm p q]

lemma bimLMul_deg0 (q : ℤ) {u : U.A} (hu : u ∈ U.grading 0) (x : M.M) :
    bimLMul M q u x = op (Env.pt U u 1) • x := by
  rw [bimLMul_of_mem M hu, mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul]

lemma bimLMul_zero_left (q : ℤ) (x : M.M) : bimLMul M q 0 x = 0 := by
  rw [bimLMul, map_zero, Env.pt_zero_left, op_zero, zero_smul]

lemma bimLMul_zero_right (q : ℤ) (u : U.A) : bimLMul M q u 0 = 0 :=
  smul_zero _

lemma bimLMul_add_left (q : ℤ) (u₁ u₂ : U.A) (x : M.M) :
    bimLMul M q (u₁ + u₂) x = bimLMul M q u₁ x + bimLMul M q u₂ x := by
  rw [bimLMul, map_add, Env.pt_add_left]
  change (op (Env.pt U (Env.tw U q u₁) 1) + op (Env.pt U (Env.tw U q u₂) 1)) • x = _
  exact add_smul _ _ _

lemma bimLMul_add_right (q : ℤ) (u : U.A) (x₁ x₂ : M.M) :
    bimLMul M q u (x₁ + x₂) = bimLMul M q u x₁ + bimLMul M q u x₂ :=
  smul_add _ _ _

lemma bimLMul_neg_right (q : ℤ) (u : U.A) (x : M.M) :
    bimLMul M q u (-x) = -bimLMul M q u x :=
  smul_neg _ _

lemma bimLMul_smul_left (q : ℤ) (c : R) (u : U.A) (x : M.M) :
    bimLMul M q (c • u) x = c • bimLMul M q u x := by
  rw [bimLMul, map_smul, Env.pt_smul_left, op_smul, smul_assoc]; rfl

lemma bimLMul_smul_right (q : ℤ) (c : R) (u : U.A) (x : M.M) :
    bimLMul M q u (c • x) = c • bimLMul M q u x :=
  smul_comm _ _ _

lemma bimLMul_zsmul_left (q : ℤ) (c : ℤ) (u : U.A) (x : M.M) :
    bimLMul M q (c • u) x = c • bimLMul M q u x := by
  rw [bimLMul, map_zsmul, Env.pt_zsmul_left, op_zsmul_smul]; rfl

lemma bimLMul_zsmul_right (q : ℤ) (c : ℤ) (u : U.A) (x : M.M) :
    bimLMul M q u (c • x) = c • bimLMul M q u x :=
  smul_comm _ _ _

lemma bimRMul_zero_left (v : U.A) : bimRMul M 0 v = 0 := smul_zero _

lemma bimRMul_zero_right (x : M.M) : bimRMul M x 0 = 0 := by
  rw [bimRMul, Env.pt_zero_right, op_zero, zero_smul]

lemma bimRMul_add_left (x₁ x₂ : M.M) (v : U.A) :
    bimRMul M (x₁ + x₂) v = bimRMul M x₁ v + bimRMul M x₂ v :=
  smul_add _ _ _

lemma bimRMul_add_right (x : M.M) (v₁ v₂ : U.A) :
    bimRMul M x (v₁ + v₂) = bimRMul M x v₁ + bimRMul M x v₂ := by
  rw [bimRMul, Env.pt_add_right]
  change (op (Env.pt U 1 v₁) + op (Env.pt U 1 v₂)) • x = _
  exact add_smul _ _ _

lemma bimRMul_neg_left (x : M.M) (v : U.A) : bimRMul M (-x) v = -bimRMul M x v :=
  smul_neg _ _

lemma bimRMul_smul_left (c : R) (x : M.M) (v : U.A) :
    bimRMul M (c • x) v = c • bimRMul M x v :=
  smul_comm _ _ _

lemma bimRMul_smul_right (c : R) (x : M.M) (v : U.A) :
    bimRMul M x (c • v) = c • bimRMul M x v := by
  rw [bimRMul, Env.pt_smul_right, op_smul, smul_assoc]; rfl

lemma bimRMul_zsmul_left (c : ℤ) (x : M.M) (v : U.A) :
    bimRMul M (c • x) v = c • bimRMul M x v :=
  smul_comm _ _ _

lemma bimRMul_zsmul_right (c : ℤ) (x : M.M) (v : U.A) :
    bimRMul M x (c • v) = c • bimRMul M x v := by
  rw [bimRMul, Env.pt_zsmul_right, op_zsmul_smul]; rfl

lemma bimLMul_sum_left {ι : Type*} (s : Finset ι) (q : ℤ) (u : ι → U.A) (x : M.M) :
    bimLMul M q (∑ i ∈ s, u i) x = ∑ i ∈ s, bimLMul M q (u i) x := by
  let _ := M.rmodule
  simp [bimLMul, map_sum, Env.pt_sum_left, Finset.op_sum, Finset.sum_smul]

lemma bimLMul_sum_right {ι : Type*} (s : Finset ι) (q : ℤ) (u : U.A) (x : ι → M.M) :
    bimLMul M q u (∑ i ∈ s, x i) = ∑ i ∈ s, bimLMul M q u (x i) := by
  let _ := M.rmodule; simp [bimLMul, Finset.smul_sum]

lemma bimRMul_sum_left {ι : Type*} (s : Finset ι) (x : ι → M.M) (v : U.A) :
    bimRMul M (∑ i ∈ s, x i) v = ∑ i ∈ s, bimRMul M (x i) v := by
  let _ := M.rmodule; simp [bimRMul, Finset.smul_sum]

lemma bimRMul_sum_right {ι : Type*} (s : Finset ι) (x : M.M) (v : ι → U.A) :
    bimRMul M x (∑ i ∈ s, v i) = ∑ i ∈ s, bimRMul M x (v i) := by
  let _ := M.rmodule
  simp [bimRMul, Env.pt_sum_right, Finset.op_sum, Finset.sum_smul]

lemma bimLMul_mem {p q : ℤ} {u : U.A} {x : M.M} (hu : u ∈ U.grading p) (hx : x ∈ M.grading q) :
    bimLMul M q u x ∈ M.grading (p + q) := by
  let _ := M.rmodule
  rw [bimLMul_of_mem M hu]
  have h1 : (1 : U.A) ∈ U.grading 0 := SetLike.one_mem_graded U.grading
  have hpt : Env.pt U u 1 ∈ (E U).grading p := by simpa using Env.pt_mem U hu h1
  exact zsmul_mem ((show q + p = p + q by ring) ▸ M.smul_mem q p x (Env.pt U u 1) hx hpt) _

lemma bimRMul_mem {q r : ℤ} {x : M.M} {v : U.A} (hx : x ∈ M.grading q) (hv : v ∈ U.grading r) :
    bimRMul M x v ∈ M.grading (q + r) := by
  let _ := M.rmodule
  have h1 : (1 : U.A) ∈ U.grading 0 := SetLike.one_mem_graded U.grading
  have hpt : Env.pt U 1 v ∈ (E U).grading r := by simpa using Env.pt_mem U h1 hv
  exact M.smul_mem q r x (Env.pt U 1 v) hx hpt

lemma bimLMul_assoc {p₁ p₂ q : ℤ} {u₁ u₂ : U.A} (hu₁ : u₁ ∈ U.grading p₁)
    (hu₂ : u₂ ∈ U.grading p₂) (x : M.M) :
    bimLMul M (p₂ + q) u₁ (bimLMul M q u₂ x) = bimLMul M q (u₁ * u₂) x := by
  let _ := M.rmodule
  rw [bimLMul_of_mem M hu₂, bimLMul_zsmul_right, bimLMul_of_mem M hu₁,
    bimLMul_of_mem M (SetLike.mul_mem_graded hu₁ hu₂), smul_smul, ← mul_smul, ← op_mul]
  have h1 : (1 : U.A) ∈ U.grading 0 := SetLike.one_mem_graded U.grading
  rw [Env.pt_mul U hu₂ h1 hu₁ h1, mul_one, Units.smul_def, op_zsmul_smul, smul_smul]
  congr 1
  rw [← Units.val_mul, ← Units.val_mul, ← Int.negOnePow_add, ← Int.negOnePow_add]
  exact dl_negOnePow_eq ⟨p₁ * p₂, by ring⟩

lemma bimLMul_assoc_deg0_left (q : ℤ) {e : U.A} (he : e ∈ U.grading 0) (u : U.A) (x : M.M) :
    bimLMul M q e (bimLMul M q u x) = bimLMul M q (e * u) x := by
  let _ := M.rmodule
  rw [bimLMul_deg0 M q he, bimLMul, bimLMul, ← mul_smul, ← op_mul]
  have h1 : (1 : U.A) ∈ U.grading 0 := SetLike.one_mem_graded U.grading
  have hpt : Env.pt U (Env.tw U q u) 1 * Env.pt U e 1 = Env.pt U (Env.tw U q (e * u)) 1 := by
    induction u using DirectSum.Decomposition.inductionOn U.grading with
    | zero => simp [Env.pt_zero_left]
    | add a b ha hb => simp only [map_add, Env.pt_add_left, add_mul, mul_add, ha, hb]
    | @homogeneous p u =>
      have heu : e * u.1 ∈ U.grading p := by simpa using SetLike.mul_mem_graded he u.2
      rw [Env.tw_of_mem U q u.2, Env.tw_of_mem U q heu, Env.pt_zsmul_left, smul_mul_assoc,
        Env.pt_mul U u.2 h1 he h1, mul_zero, mul_zero, add_zero, Int.negOnePow_zero, one_smul,
        mul_one, Env.pt_zsmul_left]
  rw [hpt]

lemma bimRMul_assoc (x : M.M) (v₁ v₂ : U.A) :
    bimRMul M (bimRMul M x v₁) v₂ = bimRMul M x (v₁ * v₂) := by
  let _ := M.rmodule
  simp only [bimRMul, ← mul_smul, ← op_mul, Env.pt_mul_pt_one]

lemma bimLMul_rmul {p q r : ℤ} {u v : U.A} (hu : u ∈ U.grading p) (hv : v ∈ U.grading r)
    (x : M.M) :
    bimLMul M (q + r) u (bimRMul M x v) = bimRMul M (bimLMul M q u x) v := by
  have h1 : (1 : U.A) ∈ U.grading 0 := SetLike.one_mem_graded U.grading
  rw [bimLMul_of_mem M hu, bimLMul_of_mem M hu, bimRMul, bimRMul,
    smul_comm (op (Env.pt U 1 v)), ← mul_smul, ← mul_smul, ← op_mul, ← op_mul,
    Env.pt_mul U h1 hv hu h1, Env.pt_mul_pt_one, mul_one, mul_one, one_mul, Units.smul_def,
    op_zsmul_smul, smul_smul]
  congr 1
  rw [← Units.val_mul, ← Int.negOnePow_add]
  exact dl_negOnePow_eq ⟨r * p, by ring⟩

lemma bimLMul_rmul_deg0_left (q : ℤ) {e : U.A} (he : e ∈ U.grading 0) (x : M.M) (v : U.A) :
    bimLMul M q e (bimRMul M x v) = bimRMul M (bimLMul M q e x) v := by
  rw [bimLMul_deg0 M q he, bimLMul_deg0 M q he, bimRMul, bimRMul, ← mul_smul, ← mul_smul,
    ← op_mul, ← op_mul, Env.pt_mul_pt_one, one_mul]
  have h1 : (1 : U.A) ∈ U.grading 0 := SetLike.one_mem_graded U.grading
  rw [pt_mul_pt_zero U 1 v he h1, mul_one, mul_one]

lemma bimLMul_rmul_deg0_right (q : ℤ) (u : U.A) {e : U.A} (he : e ∈ U.grading 0) (x : M.M) :
    bimLMul M q u (bimRMul M x e) = bimRMul M (bimLMul M q u x) e := by
  rw [bimLMul, bimLMul, bimRMul, bimRMul, ← mul_smul, ← mul_smul, ← op_mul, ← op_mul,
    Env.pt_mul_pt_one, one_mul]
  have h1 : (1 : U.A) ∈ U.grading 0 := SetLike.one_mem_graded U.grading
  rw [Env.pt_mul_of_zero U h1 he, mul_one, mul_one]

lemma pt_deg0_smul_eq (q : ℤ) {e₁ e₂ : U.A} (he₁ : e₁ ∈ U.grading 0) (x : M.M) :
    op (Env.pt U e₁ e₂) • x = bimRMul M (bimLMul M q e₁ x) e₂ := by
  rw [bimLMul_deg0 M q he₁, bimRMul, ← mul_smul, ← op_mul, Env.pt_mul_pt_one, one_mul]

lemma bimLMul_d {p q : ℤ} {u : U.A} {x : M.M} (hu : u ∈ U.grading p) (hx : x ∈ M.grading q) :
    M.d (bimLMul M q u x) = bimLMul M q (U.d u) x + (p.negOnePow : ℤ) • bimLMul M (q + 1) u (M.d x) := by
  have h1 : (1 : U.A) ∈ U.grading 0 := SetLike.one_mem_graded U.grading
  have hpt : Env.pt U u 1 ∈ (E U).grading p := by simpa using Env.pt_mem U hu h1
  rw [bimLMul_of_mem M hu, map_zsmul, M.leibniz q p x (Env.pt U u 1) hx hpt,
    Env.pt_d U hu 1, U.d_one, Env.pt_zero_right, smul_zero, add_zero,
    bimLMul_of_mem M (U.d_mem p u hu), bimLMul_of_mem M hu, smul_add, smul_smul, smul_smul,
    add_comm]
  congr 1
  · congr 1
    rw [← Units.val_mul, ← Int.negOnePow_add]
    exact dl_negOnePow_eq ⟨0, by ring⟩
  · congr 1
    rw [← Units.val_mul, ← Int.negOnePow_add]
    exact dl_negOnePow_eq ⟨-p, by ring⟩

lemma bimRMul_d {q r : ℤ} {x : M.M} {v : U.A} (hx : x ∈ M.grading q) (hv : v ∈ U.grading r) :
    M.d (bimRMul M x v) = bimRMul M (M.d x) v + (q.negOnePow : ℤ) • bimRMul M x (U.d v) := by
  let _ := M.rmodule
  have h1 : (1 : U.A) ∈ U.grading 0 := SetLike.one_mem_graded U.grading
  have hpt : Env.pt U 1 v ∈ (E U).grading r := by simpa using Env.pt_mem U h1 hv
  rw [bimRMul, bimRMul, bimRMul, M.leibniz q r x (Env.pt U 1 v) hx hpt,
    Env.pt_d U h1 v, U.d_one, Env.pt_zero_left, zero_add, Int.negOnePow_zero, Units.val_one,
    one_zsmul]

lemma bimLMul_map {N : DifferentialGradedModule.{0, 0, 0} (E U)} (g : M ⟶ N)
    (q : ℤ) (u : U.A) (x : M.M) :
    g.toFun (bimLMul M q u x) = bimLMul N q u (g.toFun x) :=
  g.map_smul x (Env.pt U (Env.tw U q u) 1)

lemma bimRMul_map {N : DifferentialGradedModule.{0, 0, 0} (E U)} (g : M ⟶ N)
    (x : M.M) (v : U.A) :
    g.toFun (bimRMul M x v) = bimRMul N (g.toFun x) v :=
  g.map_smul x (Env.pt U 1 v)

end BimMulLemmas

/-- Degree-`m` twisted `α × α` matrices over a right DG `Env.E U`-module `M`, cut on the left by
`data.f j` and on the right by `data.f i`. -/
structure TwistBim {U : DifferentialGradedAlgebra.{0, 0} R}
    {α : Type} [Fintype α] [DecidableEq α]
    (data : TwistCol.Data U α) (M : DifferentialGradedModule.{0, 0, 0} (E U)) (m : ℤ) where
  val : α → α → M.M
  mem : ∀ j i, val j i ∈ M.grading (m + data.deg i - data.deg j)
  cut : ∀ j i, op (Env.pt U (data.f j) (data.f i)) • val j i = val j i

namespace TwistBim

variable {U : DifferentialGradedAlgebra.{0, 0} R}
  {α : Type} [Fintype α] [DecidableEq α]
  {data : TwistCol.Data U α} {M : DifferentialGradedModule.{0, 0, 0} (E U)}

lemma ext {m : ℤ} {X Y : TwistBim data M m} (h : ∀ j i, X.val j i = Y.val j i) : X = Y := by
  cases X; cases Y; congr; funext j i; exact h j i

lemma cut_left {m : ℤ} (X : TwistBim data M m) (q : ℤ) (j i : α) :
    bimLMul M q (data.f j) (X.val j i) = X.val j i := by
  let _ := M.rmodule
  rw [bimLMul_deg0 M q (data.f_mem j)]
  conv_lhs => rw [← X.cut j i]
  rw [← mul_smul, ← op_mul, Env.pt_mul_of_zero U (data.f_mem j) (data.f_mem i),
    data.f_idem, mul_one, X.cut j i]

lemma cut_right {m : ℤ} (X : TwistBim data M m) (j i : α) :
    bimRMul M (X.val j i) (data.f i) = X.val j i := by
  let _ := M.rmodule
  rw [bimRMul]
  conv_lhs => rw [← X.cut j i]
  rw [← mul_smul, ← op_mul, Env.pt_mul_pt_one, data.f_idem, X.cut j i]

instance (m : ℤ) : Zero (TwistBim data M m) :=
  ⟨⟨fun _ _ ↦ 0, fun _ _ ↦ Submodule.zero_mem _, fun _ _ ↦ by
    let _ := M.rmodule; exact smul_zero _⟩⟩

instance (m : ℤ) : Add (TwistBim data M m) :=
  ⟨fun X Y ↦ ⟨fun j i ↦ X.val j i + Y.val j i, fun j i ↦ add_mem (X.mem j i) (Y.mem j i),
    fun j i ↦ by let _ := M.rmodule; rw [smul_add, X.cut, Y.cut]⟩⟩

instance (m : ℤ) : Neg (TwistBim data M m) :=
  ⟨fun X ↦ ⟨fun j i ↦ -X.val j i, fun j i ↦ neg_mem (X.mem j i),
    fun j i ↦ by let _ := M.rmodule; rw [smul_neg, X.cut]⟩⟩

instance (m : ℤ) : Sub (TwistBim data M m) :=
  ⟨fun X Y ↦ ⟨fun j i ↦ X.val j i - Y.val j i, fun j i ↦ sub_mem (X.mem j i) (Y.mem j i),
    fun j i ↦ by let _ := M.rmodule; rw [smul_sub, X.cut, Y.cut]⟩⟩

instance (m : ℤ) : SMul ℕ (TwistBim data M m) :=
  ⟨fun c X ↦ ⟨fun j i ↦ c • X.val j i, fun j i ↦ nsmul_mem (X.mem j i) c,
    fun j i ↦ by let _ := M.rmodule; rw [smul_comm, X.cut]⟩⟩

instance (m : ℤ) : SMul ℤ (TwistBim data M m) :=
  ⟨fun c X ↦ ⟨fun j i ↦ c • X.val j i, fun j i ↦ zsmul_mem (X.mem j i) c,
    fun j i ↦ by let _ := M.rmodule; rw [smul_comm, X.cut]⟩⟩

instance (m : ℤ) : SMul R (TwistBim data M m) :=
  ⟨fun c X ↦ ⟨fun j i ↦ c • X.val j i, fun j i ↦ Submodule.smul_mem _ c (X.mem j i),
    fun j i ↦ by let _ := M.rmodule; rw [smul_comm, X.cut]⟩⟩

lemma val_injective (m : ℤ) :
    Function.Injective (TwistBim.val : TwistBim data M m → α → α → M.M) :=
  fun _ _ h ↦ ext fun j i ↦ congrFun (congrFun h j) i

instance (m : ℤ) : AddCommGroup (TwistBim data M m) :=
  (val_injective m).addCommGroup TwistBim.val rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance (m : ℤ) : Module R (TwistBim data M m) :=
  (val_injective m).module R
    { toFun := TwistBim.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } (fun _ _ ↦ rfl)

@[simp] lemma val_zero (m : ℤ) (j i : α) : (0 : TwistBim data M m).val j i = 0 := rfl
@[simp] lemma val_add {m : ℤ} (X Y : TwistBim data M m) (j i : α) :
    (X + Y).val j i = X.val j i + Y.val j i := rfl
@[simp] lemma val_neg {m : ℤ} (X : TwistBim data M m) (j i : α) :
    (-X).val j i = -X.val j i := rfl
@[simp] lemma val_sub {m : ℤ} (X Y : TwistBim data M m) (j i : α) :
    (X - Y).val j i = X.val j i - Y.val j i := rfl
@[simp] lemma val_smul {m : ℤ} (c : R) (X : TwistBim data M m) (j i : α) :
    (c • X).val j i = c • X.val j i := rfl
@[simp] lemma val_zsmul {m : ℤ} (c : ℤ) (X : TwistBim data M m) (j i : α) :
    (c • X).val j i = c • X.val j i := rfl

/-- Reindex a `TwistBim` along an equality of degrees (leaving `.val` definitionally unchanged). -/
def castDeg {m₁ m₂ : ℤ} (h : m₁ = m₂) (X : TwistBim data M m₁) : TwistBim data M m₂ where
  val := X.val
  mem j i := h ▸ X.mem j i
  cut := X.cut

/-- Single-entry matrix in `TwistBim data M m`, cut by `data.f a` and `data.f b`. -/
def single (data : TwistCol.Data U α) (M : DifferentialGradedModule.{0, 0, 0} (E U))
    (a b : α) {m : ℤ} (x : M.M) (hx : x ∈ M.grading (m + data.deg b - data.deg a)) :
    TwistBim data M m where
  val j i :=
    if j = a ∧ i = b then op (Env.pt U (data.f a) (data.f b)) • x else 0
  mem j i := by
    let _ := M.rmodule
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩
      have hpt : Env.pt U (data.f j) (data.f i) ∈ (E U).grading 0 := by
        simpa using Env.pt_mem U (data.f_mem j) (data.f_mem i)
      simpa using M.smul_mem _ 0 x _ hx hpt
    · exact Submodule.zero_mem _
  cut j i := by
    let _ := M.rmodule
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩
      rw [← mul_smul, ← op_mul, Env.pt_mul_of_zero U (data.f_mem j) (data.f_mem i),
        data.f_idem, data.f_idem]
    · exact smul_zero _

/-- Differential `TwistBim data M m → TwistBim data M (m + 1)`. -/
def d {m : ℤ} (X : TwistBim data M m) : TwistBim data M (m + 1) where
  val j l :=
    ∑ i, bimLMul M (m + data.deg l - data.deg i) (data.δ j i) (X.val i l)
    + TwistCol.sgn data j • M.d (X.val j l)
    - (m.negOnePow : ℤ) • ∑ i, bimRMul M (X.val j i) (data.δ i l)
  mem j l := by
    refine sub_mem (add_mem (Submodule.sum_mem _ fun i _ ↦ ?_) (zsmul_mem ?_ _))
      (zsmul_mem (Submodule.sum_mem _ fun i _ ↦ ?_) _)
    · have hm := bimLMul_mem M (data.δ_mem j i) (X.mem i l)
      convert hm using 2; ring
    · have hm := M.d_mem _ _ (X.mem j l)
      convert hm using 2; ring
    · have hm := bimRMul_mem M (X.mem j i) (data.δ_mem i l)
      convert hm using 2; ring
  cut j l := by
    let _ := M.rmodule
    have hpt0 : Env.pt U (data.f j) (data.f l) ∈ (E U).grading 0 := by
      simpa using Env.pt_mem U (data.f_mem j) (data.f_mem l)
    have hptd : (E U).d (Env.pt U (data.f j) (data.f l)) = 0 := by
      rw [Env.pt_d U (data.f_mem j), data.f_d, data.f_d, Env.pt_zero_left, Env.pt_zero_right,
        smul_zero, add_zero]
    rw [smul_sub, smul_add, Finset.smul_sum, smul_comm _ (TwistCol.sgn data j),
      smul_comm _ (m.negOnePow : ℤ), Finset.smul_sum]
    refine congrArg₂ (· - ·) (congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun i _ ↦ ?_) (congrArg _ ?_))
      (congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_))
    · rw [pt_deg0_smul_eq M (m + data.deg l - data.deg i) (data.f_mem j),
        bimLMul_assoc_deg0_left M _ (data.f_mem j), data.δ_left,
        ← bimLMul_rmul_deg0_right M _ _ (data.f_mem l), X.cut_right]
    · have hl := M.leibniz _ 0 (X.val j l) (Env.pt U (data.f j) (data.f l)) (X.mem j l) hpt0
      rw [X.cut, hptd, op_zero, zero_smul, smul_zero, add_zero] at hl
      exact hl.symm
    · rw [pt_deg0_smul_eq M 0 (data.f_mem j), bimLMul_rmul_deg0_left M 0 (data.f_mem j),
        X.cut_left, bimRMul_assoc, data.δ_right]

/-- `TwistBim.d` as an `R`-linear map. -/
def dLin (m : ℤ) : TwistBim data M m →ₗ[R] TwistBim data M (m + 1) where
  toFun := d
  map_add' X Y := ext fun j l ↦ by
    simp only [d, val_add, bimLMul_add_right, Finset.sum_add_distrib, map_add, smul_add,
      bimRMul_add_left]
    abel
  map_smul' c X := ext fun j l ↦ by
    simp only [RingHom.id_apply, d, val_smul, bimLMul_smul_right, ← Finset.smul_sum, map_smul,
      smul_comm _ c, bimRMul_smul_left, smul_add, smul_sub]

lemma d_d {m : ℤ} (X : TwistBim data M m) : d (d X) = 0 := by
  refine ext fun j l ↦ ?_
  change (∑ i, bimLMul M (m + 1 + data.deg l - data.deg i) (data.δ j i)
      (∑ k, bimLMul M (m + data.deg l - data.deg k) (data.δ i k) (X.val k l)
        + TwistCol.sgn data i • M.d (X.val i l)
        - (m.negOnePow : ℤ) • ∑ k, bimRMul M (X.val i k) (data.δ k l)))
    + TwistCol.sgn data j • M.d
      (∑ k, bimLMul M (m + data.deg l - data.deg k) (data.δ j k) (X.val k l)
        + TwistCol.sgn data j • M.d (X.val j l)
        - (m.negOnePow : ℤ) • ∑ k, bimRMul M (X.val j k) (data.δ k l))
    - ((m + 1).negOnePow : ℤ) • ∑ k, bimRMul M
      (∑ i, bimLMul M (m + data.deg k - data.deg i) (data.δ j i) (X.val i k)
        + TwistCol.sgn data j • M.d (X.val j k)
        - (m.negOnePow : ℤ) • ∑ i, bimRMul M (X.val j i) (data.δ i k)) (data.δ k l) = 0
  have h1 : ∀ i, bimLMul M (m + 1 + data.deg l - data.deg i) (data.δ j i)
      (∑ k, bimLMul M (m + data.deg l - data.deg k) (data.δ i k) (X.val k l)) =
      ∑ k, bimLMul M (m + data.deg l - data.deg k) (data.δ j i * data.δ i k) (X.val k l) := fun i ↦ by
    rw [bimLMul_sum_right]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hdeg : (data.deg k - data.deg i + 1) + (m + data.deg l - data.deg k) =
        m + 1 + data.deg l - data.deg i := by ring
    rw [← hdeg]
    exact bimLMul_assoc M (data.δ_mem j i) (data.δ_mem i k) (X.val k l)
  have h3 : ∀ i, bimLMul M (m + 1 + data.deg l - data.deg i) (data.δ j i)
      (∑ k, bimRMul M (X.val i k) (data.δ k l)) =
      ∑ k, bimRMul M (bimLMul M (m + data.deg k - data.deg i) (data.δ j i) (X.val i k)) (data.δ k l) := fun i ↦ by
    rw [bimLMul_sum_right]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hdeg : (m + data.deg k - data.deg i) + (data.deg l - data.deg k + 1) =
        m + 1 + data.deg l - data.deg i := by ring
    rw [← hdeg]
    exact bimLMul_rmul M (data.δ_mem j i) (data.δ_mem k l) (X.val i k)
  have h4 : ∀ k, TwistCol.sgn data j • M.d (bimLMul M (m + data.deg l - data.deg k) (data.δ j k) (X.val k l)) =
      bimLMul M (m + data.deg l - data.deg k) (TwistCol.sgn data j • U.d (data.δ j k)) (X.val k l) -
      TwistCol.sgn data k • bimLMul M (m + 1 + data.deg l - data.deg k) (data.δ j k) (M.d (X.val k l)) := fun k ↦ by
    rw [bimLMul_d M (data.δ_mem j k) (X.mem k l), smul_add, bimLMul_zsmul_left, smul_smul,
      show (m + data.deg l - data.deg k) + 1 = m + 1 + data.deg l - data.deg k by ring]
    rw [show TwistCol.sgn data j * ((data.deg k - data.deg j + 1).negOnePow : ℤ) =
        -TwistCol.sgn data k from by
      simp only [TwistCol.sgn, ← Units.val_mul, ← Int.negOnePow_add, ← Units.val_neg,
        ← Int.negOnePow_succ]
      exact dl_negOnePow_eq ⟨0, by ring⟩, neg_smul, ← sub_eq_add_neg]
  have hdd : M.d (M.d (X.val j l)) = 0 := LinearMap.congr_fun M.d_comp_d (X.val j l)
  have h6 : ∀ k, TwistCol.sgn data j • ((m.negOnePow : ℤ) • M.d (bimRMul M (X.val j k) (data.δ k l))) =
      (m.negOnePow : ℤ) • (TwistCol.sgn data j • bimRMul M (M.d (X.val j k)) (data.δ k l)) +
      bimRMul M (X.val j k) (TwistCol.sgn data k • U.d (data.δ k l)) := fun k ↦ by
    rw [bimRMul_d M (X.mem j k) (data.δ_mem k l), smul_add, smul_add, bimRMul_zsmul_right,
      smul_comm (TwistCol.sgn data j) (m.negOnePow : ℤ), smul_smul, smul_smul]
    congr 1
    rw [show TwistCol.sgn data k = ((m.negOnePow : ℤ) * TwistCol.sgn data j) *
        ((m + data.deg k - data.deg j).negOnePow : ℤ) from by
      simp only [TwistCol.sgn, ← Units.val_mul, ← Int.negOnePow_add]
      exact dl_negOnePow_eq ⟨-m, by ring⟩, smul_smul, mul_comm (TwistCol.sgn data j) (m.negOnePow : ℤ)]
  have hsm1 : ((m + 1).negOnePow : ℤ) = -(m.negOnePow : ℤ) := by
    rw [Int.negOnePow_succ, Units.val_neg]
  have hmcL : ∑ i, ∑ k, bimLMul M (m + data.deg l - data.deg k) (data.δ j i * data.δ i k) (X.val k l) +
      ∑ k, bimLMul M (m + data.deg l - data.deg k) (TwistCol.sgn data j • U.d (data.δ j k)) (X.val k l) = 0 := by
    rw [Finset.sum_comm (f := fun i k ↦ bimLMul M (m + data.deg l - data.deg k) (data.δ j i * data.δ i k) (X.val k l)),
      ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [← bimLMul_sum_left, ← bimLMul_add_left, data.mc j k, bimLMul_zero_left]
  have hmcR : ∑ k, ∑ i, bimRMul M (X.val j i) (data.δ i k * data.δ k l) +
      ∑ k, bimRMul M (X.val j k) (TwistCol.sgn data k • U.d (data.δ k l)) = 0 := by
    rw [Finset.sum_comm (f := fun k i ↦ bimRMul M (X.val j i) (data.δ i k * data.δ k l)),
      ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← bimRMul_sum_right, ← bimRMul_add_right, data.mc i l, bimRMul_zero_right]
  have hA : ∑ i, bimLMul M (m + 1 + data.deg l - data.deg i) (data.δ j i)
      (∑ k, bimLMul M (m + data.deg l - data.deg k) (data.δ i k) (X.val k l)
        + TwistCol.sgn data i • M.d (X.val i l)
        - (m.negOnePow : ℤ) • ∑ k, bimRMul M (X.val i k) (data.δ k l)) =
      (∑ i, ∑ k, bimLMul M (m + data.deg l - data.deg k) (data.δ j i * data.δ i k) (X.val k l)) +
      (∑ i, TwistCol.sgn data i • bimLMul M (m + 1 + data.deg l - data.deg i) (data.δ j i) (M.d (X.val i l))) -
      (m.negOnePow : ℤ) • ∑ i, ∑ k, bimRMul M (bimLMul M (m + data.deg k - data.deg i) (data.δ j i) (X.val i k)) (data.δ k l) := by
    have he : ∀ i, bimLMul M (m + 1 + data.deg l - data.deg i) (data.δ j i)
        (∑ k, bimLMul M (m + data.deg l - data.deg k) (data.δ i k) (X.val k l)
          + TwistCol.sgn data i • M.d (X.val i l)
          - (m.negOnePow : ℤ) • ∑ k, bimRMul M (X.val i k) (data.δ k l)) =
        (∑ k, bimLMul M (m + data.deg l - data.deg k) (data.δ j i * data.δ i k) (X.val k l)) +
        TwistCol.sgn data i • bimLMul M (m + 1 + data.deg l - data.deg i) (data.δ j i) (M.d (X.val i l)) -
        (m.negOnePow : ℤ) • ∑ k, bimRMul M (bimLMul M (m + data.deg k - data.deg i) (data.δ j i) (X.val i k)) (data.δ k l) := fun i ↦ by
      rw [sub_eq_add_neg (∑ k, _ + _)]
      rw [bimLMul_add_right, bimLMul_add_right, bimLMul_neg_right,
        bimLMul_zsmul_right, bimLMul_zsmul_right, h1, h3, ← sub_eq_add_neg]
    simp_rw [he, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.smul_sum]
  have hB : TwistCol.sgn data j • M.d
      (∑ k, bimLMul M (m + data.deg l - data.deg k) (data.δ j k) (X.val k l)
        + TwistCol.sgn data j • M.d (X.val j l)
        - (m.negOnePow : ℤ) • ∑ k, bimRMul M (X.val j k) (data.δ k l)) =
      (∑ k, bimLMul M (m + data.deg l - data.deg k) (TwistCol.sgn data j • U.d (data.δ j k)) (X.val k l)) -
      (∑ k, TwistCol.sgn data k • bimLMul M (m + 1 + data.deg l - data.deg k) (data.δ j k) (M.d (X.val k l))) -
      (m.negOnePow : ℤ) • (∑ k, TwistCol.sgn data j • bimRMul M (M.d (X.val j k)) (data.δ k l)) -
      ∑ k, bimRMul M (X.val j k) (TwistCol.sgn data k • U.d (data.δ k l)) := by
    simp only [map_sub, map_add, map_sum, map_zsmul, hdd, smul_zero, add_zero, smul_sub,
      Finset.smul_sum, h4, h6, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    abel
  have hC : -(((m + 1).negOnePow : ℤ) • ∑ k, bimRMul M
      (∑ i, bimLMul M (m + data.deg k - data.deg i) (data.δ j i) (X.val i k)
        + TwistCol.sgn data j • M.d (X.val j k)
        - (m.negOnePow : ℤ) • ∑ i, bimRMul M (X.val j i) (data.δ i k)) (data.δ k l)) =
      (m.negOnePow : ℤ) • (∑ i, ∑ k, bimRMul M (bimLMul M (m + data.deg k - data.deg i) (data.δ j i) (X.val i k)) (data.δ k l)) +
      (m.negOnePow : ℤ) • (∑ k, TwistCol.sgn data j • bimRMul M (M.d (X.val j k)) (data.δ k l)) -
      ∑ k, ∑ i, bimRMul M (X.val j i) (data.δ i k * data.δ k l) := by
    have he : ∀ k, bimRMul M
        (∑ i, bimLMul M (m + data.deg k - data.deg i) (data.δ j i) (X.val i k)
          + TwistCol.sgn data j • M.d (X.val j k)
          - (m.negOnePow : ℤ) • ∑ i, bimRMul M (X.val j i) (data.δ i k)) (data.δ k l) =
        (∑ i, bimRMul M (bimLMul M (m + data.deg k - data.deg i) (data.δ j i) (X.val i k)) (data.δ k l)) +
        TwistCol.sgn data j • bimRMul M (M.d (X.val j k)) (data.δ k l) -
        (m.negOnePow : ℤ) • ∑ i, bimRMul M (X.val j i) (data.δ i k * data.δ k l) := fun k ↦ by
      rw [sub_eq_add_neg, bimRMul_add_left, bimRMul_add_left, bimRMul_neg_left,
        bimRMul_zsmul_left, bimRMul_zsmul_left, bimRMul_sum_left, bimRMul_sum_left, ← sub_eq_add_neg]
      simp_rw [bimRMul_assoc]
    rw [hsm1, neg_smul, neg_neg]
    simp_rw [he, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.smul_sum, smul_sub,
      smul_add, smul_smul, dl_negOnePow_sq, one_zsmul]
    rw [Finset.sum_comm (f := fun k i ↦ bimRMul M (bimLMul M (m + data.deg k - data.deg i) (data.δ j i) (X.val i k)) (data.δ k l))]
  rw [hA, hB]
  rw [show ∀ a b c : M.M, a - b = c ↔ a + -b = c from fun _ _ _ ↦ by rw [sub_eq_add_neg], hC]
  calc _ = (∑ i, ∑ k, bimLMul M (m + data.deg l - data.deg k) (data.δ j i * data.δ i k) (X.val k l) +
              ∑ k, bimLMul M (m + data.deg l - data.deg k) (TwistCol.sgn data j • U.d (data.δ j k)) (X.val k l)) -
            (∑ k, ∑ i, bimRMul M (X.val j i) (data.δ i k * data.δ k l) +
              ∑ k, bimRMul M (X.val j k) (TwistCol.sgn data k • U.d (data.δ k l))) := by abel
    _ = 0 := by rw [hmcL, hmcR, sub_self]

/-- Left action of a degree-`0` matrix `P` in `TwistEnd.dga data` on `TwistBim data M m`. -/
def lmul0 (data : TwistCol.Data U α) (M : DifferentialGradedModule.{0, 0, 0} (E U))
    {P : (TwistEnd.dga data).A} (hP : P ∈ (TwistEnd.dga data).grading 0)
    {m : ℤ} (X : TwistBim data M m) : TwistBim data M m where
  val j l := ∑ i, bimLMul M (m + data.deg l - data.deg i) (TwistEnd.val data P j i) (X.val i l)
  mem j l := Submodule.sum_mem _ fun i _ ↦ by
    have hm := bimLMul_mem M (hP j i) (X.mem i l)
    convert hm using 2; ring
  cut j l := by
    let _ := M.rmodule
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pt_deg0_smul_eq M (m + data.deg l - data.deg i) (data.f_mem j),
      bimLMul_assoc_deg0_left M _ (data.f_mem j), (P.cut j i).1,
      ← bimLMul_rmul_deg0_right M _ _ (data.f_mem l), X.cut_right]

/-- Right action of a degree-`0` matrix `Q` in `TwistEnd.dga data` on `TwistBim data M m`. -/
def rmul0 (data : TwistCol.Data U α) (M : DifferentialGradedModule.{0, 0, 0} (E U))
    {m : ℤ} (X : TwistBim data M m)
    {Q : (TwistEnd.dga data).A} (hQ : Q ∈ (TwistEnd.dga data).grading 0) : TwistBim data M m where
  val j l := ∑ i, bimRMul M (X.val j i) (TwistEnd.val data Q i l)
  mem j l := Submodule.sum_mem _ fun i _ ↦ by
    have hm := bimRMul_mem M (X.mem j i) (hQ i l)
    convert hm using 2; ring
  cut j l := by
    let _ := M.rmodule
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pt_deg0_smul_eq M 0 (data.f_mem j), bimLMul_rmul_deg0_left M 0 (data.f_mem j),
      X.cut_left, bimRMul_assoc, (Q.cut i l).2]

/-- Entry `(j, l)` of the signed enveloping action of `Env.E (TwistEnd.dga data)` on
`X : TwistBim data M m`, sending `pt P Q` (with `P` of degree `p`) to `(-1)^{p * m} (P * X * Q)_{j,l}`. -/
def envActEntry (data : TwistCol.Data U α) (M : DifferentialGradedModule.{0, 0, 0} (E U))
    {m : ℤ} (X : TwistBim data M m) (j l : α) : (E (TwistEnd.dga data)).A →ₗ[R] M.M :=
  Env.liftE (TwistEnd.dga data)
    { toFun := fun P ↦
        { toFun := fun Q ↦
            ∑ a : α, ∑ b : α,
              bimRMul M
                (bimLMul M (m + data.deg b - data.deg a)
                  (TwistEnd.val data (Env.tw (TwistEnd.dga data) m P) j a) (X.val a b))
                (TwistEnd.val data Q b l)
          map_add' := fun Q₁ Q₂ ↦ by
            have h : ∀ b, TwistEnd.val data (Q₁ + Q₂) b l = TwistEnd.val data Q₁ b l + TwistEnd.val data Q₂ b l := fun _ ↦ rfl
            simp_rw [h, bimRMul_add_right, Finset.sum_add_distrib]
          map_smul' := fun c Q ↦ by
            have h : ∀ b, TwistEnd.val data (c • Q) b l = c • TwistEnd.val data Q b l := fun _ ↦ rfl
            simp_rw [RingHom.id_apply, h, bimRMul_smul_right, ← Finset.smul_sum] }
      map_add' := fun P₁ P₂ ↦ LinearMap.ext fun Q ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]
        have h : ∀ a, TwistEnd.val data (Env.tw (TwistEnd.dga data) m P₁ + Env.tw (TwistEnd.dga data) m P₂) j a =
            TwistEnd.val data (Env.tw (TwistEnd.dga data) m P₁) j a + TwistEnd.val data (Env.tw (TwistEnd.dga data) m P₂) j a := fun _ ↦ rfl
        simp_rw [h, bimLMul_add_left, bimRMul_add_left, Finset.sum_add_distrib]
      map_smul' := fun c P ↦ LinearMap.ext fun Q ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply, map_smul]
        have h : ∀ a, TwistEnd.val data (c • Env.tw (TwistEnd.dga data) m P) j a =
            c • TwistEnd.val data (Env.tw (TwistEnd.dga data) m P) j a := fun _ ↦ rfl
        simp_rw [h, bimLMul_smul_left, bimRMul_smul_left, ← Finset.smul_sum] }

lemma envActEntry_pt (data : TwistCol.Data U α) (M : DifferentialGradedModule.{0, 0, 0} (E U))
    {m : ℤ} (X : TwistBim data M m) (j l : α) (P Q : (TwistEnd.dga data).A) :
    envActEntry data M X j l (Env.pt (TwistEnd.dga data) P Q) =
      ∑ a : α, ∑ b : α,
        bimRMul M
          (bimLMul M (m + data.deg b - data.deg a)
            (TwistEnd.val data (Env.tw (TwistEnd.dga data) m P) j a) (X.val a b))
          (TwistEnd.val data Q b l) := by
  simp [envActEntry, Env.liftE_pt]

/-- Functoriality of `TwistBim` in a morphism `g : M ⟶ N` of right DG `Env.E U`-modules. -/
def map {N : DifferentialGradedModule.{0, 0, 0} (E U)} (g : M ⟶ N)
    {m : ℤ} (X : TwistBim data M m) : TwistBim data N m where
  val j i := g.toFun (X.val j i)
  mem j i := g.map_grading _ _ (X.mem j i)
  cut j i := by rw [← g.map_smul, X.cut]

/-- `TwistBim.map` as an `R`-linear map. -/
def mapLin {N : DifferentialGradedModule.{0, 0, 0} (E U)} (g : M ⟶ N) (m : ℤ) :
    TwistBim data M m →ₗ[R] TwistBim data N m where
  toFun := map g
  map_add' _ _ := ext fun _ _ ↦ g.toFun.map_add _ _
  map_smul' _ _ := ext fun _ _ ↦ g.toFun.map_smul _ _

lemma map_d {N : DifferentialGradedModule.{0, 0, 0} (E U)} (g : M ⟶ N)
    {m : ℤ} (X : TwistBim data M m) :
    d (map g X) = map g (d X) := by
  refine ext fun j l ↦ ?_
  change _ = g.toFun _
  simp only [d, map, map_sub, map_add, map_sum, map_zsmul, bimLMul_map, bimRMul_map]
  have hd := LinearMap.congr_fun g.map_d (X.val j l)
  simp only [LinearMap.comp_apply] at hd
  rw [hd]

/-- Identification of `TwistBim data (regΔ U) m` with degree-`m` elements of `TwistEnd.dga data`. -/
def regEquiv (data : TwistCol.Data U α) (m : ℤ) :
    TwistBim data (regΔ U) m ≃ₗ[R] (TwistEnd.dga data).grading m where
  toFun X :=
    ⟨⟨Matrix.of fun j i ↦ regToTensorEquiv U (X.val j i), fun j i ↦ by
      dsimp only [Matrix.of_apply]
      constructor
      · have h := congrArg (regToTensorEquiv U) (X.cut_left (m + data.deg i - data.deg j) j i)
        have h1 : (1 : U.A) ∈ U.grading 0 := SetLike.one_mem_graded U.grading
        let _ := (regΔ U).rmodule
        rw [bimLMul_deg0 (regΔ U) _ (data.f_mem j)] at h
        have hL := regToTensor_left_smul U ⟨data.f j, data.f_mem j⟩ ⟨X.val j i, X.mem j i⟩
        have hL' : op (Env.pt U (data.f j) 1) • X.val j i =
            (regToTensorEquiv U).symm (data.f j * regToTensorEquiv U (X.val j i)) := by
          have : op (Env.pt U (data.f j) 1) • X.val j i =
              (0 * (m + data.deg i - data.deg j)).negOnePow •
                (regToTensorEquiv U).symm (data.f j * regToTensorEquiv U (X.val j i)) := by
            simpa [Env.pt_def, Env.lo, GradedTensorProduct.tmul] using hL
          simpa using this
        rw [hL', LinearEquiv.apply_symm_apply] at h; exact h
      · have h := congrArg (regToTensorEquiv U) (X.cut_right j i)
        rw [bimRMul] at h
        have hR := congrArg (regToTensorEquiv U) (regToTensor_right_smul U (data.f i) (X.val j i))
        rw [LinearEquiv.apply_symm_apply] at hR
        have hR' : regToTensorEquiv U
            ((op (Env.pt U 1 (data.f i)) : (tensorAlgebra U U).Aᵐᵒᵖ) • X.val j i) =
            regToTensorEquiv U (X.val j i) * data.f i := by
          simpa [Env.pt_def, Env.lo_one, GradedTensorProduct.tmul] using hR
        exact hR'.symm.trans h⟩,
      fun j i ↦ (regToTensorEquiv_mem U).mp (X.mem j i)⟩
  invFun P :=
    ⟨fun j i ↦ (regToTensorEquiv U).symm (TwistEnd.val data P.1 j i),
      fun j i ↦ regToTensorEquiv_symm_mem U (P.2 j i),
      fun j i ↦ by
        let _ := (regΔ U).rmodule
        apply (regToTensorEquiv U).injective
        rw [pt_deg0_smul_eq (regΔ U) (m + data.deg i - data.deg j) (data.f_mem j)]
        rw [bimLMul_deg0 (regΔ U) _ (data.f_mem j), bimRMul]
        have hL := regToTensor_left_smul U ⟨data.f j, data.f_mem j⟩
          ⟨(regToTensorEquiv U).symm (TwistEnd.val data P.1 j i),
            regToTensorEquiv_symm_mem U (P.2 j i)⟩
        have hL' : op (Env.pt U (data.f j) 1) • (regToTensorEquiv U).symm (TwistEnd.val data P.1 j i) =
            (regToTensorEquiv U).symm (data.f j * TwistEnd.val data P.1 j i) := by
          simpa [Env.pt_def, Env.lo, GradedTensorProduct.tmul] using hL
        rw [hL', (P.1.cut j i).1]
        have hR := congrArg (regToTensorEquiv U) (regToTensor_right_smul U (data.f i)
          ((regToTensorEquiv U).symm (TwistEnd.val data P.1 j i)))
        rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at hR
        have hR' : regToTensorEquiv U
            (op (Env.pt U 1 (data.f i)) • (regToTensorEquiv U).symm (TwistEnd.val data P.1 j i)) =
            TwistEnd.val data P.1 j i * data.f i := by
          simpa [Env.pt_def, Env.lo_one, GradedTensorProduct.tmul] using hR
        rw [hR', (P.1.cut j i).2, LinearEquiv.apply_symm_apply]⟩
  map_add' X Y := Subtype.ext (TwistEnd.ext data fun j i ↦ by
    change regToTensorEquiv U (X.val j i + Y.val j i) = regToTensorEquiv U (X.val j i) + regToTensorEquiv U (Y.val j i)
    exact map_add _ _ _)
  map_smul' c X := Subtype.ext (TwistEnd.ext data fun j i ↦ by
    change regToTensorEquiv U (c • X.val j i) = c • regToTensorEquiv U (X.val j i)
    exact map_smul _ _ _)
  left_inv X := ext fun j i ↦ LinearEquiv.symm_apply_apply _ _
  right_inv P := Subtype.ext (TwistEnd.ext data fun j i ↦ by
    change regToTensorEquiv U ((regToTensorEquiv U).symm (TwistEnd.val data P.1 j i)) = _
    exact LinearEquiv.apply_symm_apply _ _)

lemma regEquiv_symm_d (data : TwistCol.Data U α) {m : ℤ}
    (P : (TwistEnd.dga data).grading m) :
    d ((regEquiv data m).symm P) =
      (regEquiv data (m + 1)).symm ⟨(TwistEnd.dga data).d P.1, (TwistEnd.dga data).d_mem m P.1 P.2⟩ := by
  refine ext fun j l ↦ ?_
  apply (regToTensorEquiv U).injective
  have hsymm : ∀ a : U.A, regToTensorEquiv U ((regToTensorEquiv U).symm a) = a :=
    LinearEquiv.apply_symm_apply _
  have hL : ∀ {p q : ℤ} (u a : U.A) (hu : u ∈ U.grading p) (ha : a ∈ U.grading q),
      regToTensorEquiv U (bimLMul (regΔ U) q u ((regToTensorEquiv U).symm a)) = u * a := by
    intro p q u a hu ha
    let _ := (regΔ U).rmodule
    rw [bimLMul_of_mem (regΔ U) hu, map_zsmul]
    have hl := regToTensor_left_smul U ⟨u, hu⟩
      ⟨(regToTensorEquiv U).symm a, regToTensorEquiv_symm_mem U ha⟩
    have hl' : op (Env.pt U u 1) • (regToTensorEquiv U).symm a =
        ((p * q).negOnePow : ℤ) • (regToTensorEquiv U).symm (u * a) := by
      simpa [Env.pt_def, Env.lo, GradedTensorProduct.tmul, Units.smul_def] using hl
    rw [hl', map_zsmul, hsymm, smul_smul, mul_comm p q, dl_negOnePow_sq, one_zsmul]
  have hR : ∀ (a v : U.A),
      regToTensorEquiv U (bimRMul (regΔ U) ((regToTensorEquiv U).symm a) v) = a * v := by
    intro a v
    have hr := congrArg (regToTensorEquiv U) (regToTensor_right_smul U v ((regToTensorEquiv U).symm a))
    rw [hsymm, hsymm] at hr
    simpa [bimRMul, Env.pt_def, Env.lo_one, GradedTensorProduct.tmul] using hr
  have hrhs : ((regEquiv data (m + 1)).symm ⟨(TwistEnd.dga data).d P.1, (TwistEnd.dga data).d_mem m P.1 P.2⟩).val j l =
      (regToTensorEquiv U).symm (TwistEnd.val data ((TwistEnd.dga data).d P.1) j l) := rfl
  rw [hrhs, hsymm, show (TwistEnd.dga data).d P.1 = TwistEnd.dLin data P.1 from rfl,
    TwistEnd.val_dLin_homog data P.2 j l]
  dsimp only [d, regEquiv, LinearEquiv.coe_symm_mk]
  rw [map_sub, map_add, map_sum, map_zsmul, map_zsmul, map_sum,
    show regToTensorEquiv U ((regΔ U).d ((regToTensorEquiv U).symm (TwistEnd.val data P.1 j l))) =
      U.d (TwistEnd.val data P.1 j l) from by rw [regToTensorEquiv_d, hsymm]]
  refine congrArg₂ (· - ·) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_) rfl)
    (congrArg _ (Finset.sum_congr rfl fun i _ ↦ hR _ _))
  exact hL _ _ (data.δ_mem j i) (P.2 i l)

/-- Helper: cut an element of `M` by the closed degree-`0` idempotent `pt (f j) (f i)`. -/
private def cutEntry (data : TwistCol.Data U α) (M : DifferentialGradedModule.{0, 0, 0} (E U))
    (j i : α) (x : M.M) : M.M :=
  op (Env.pt U (data.f j) (data.f i)) • x

private lemma cutEntry_mem (data : TwistCol.Data U α) (M : DifferentialGradedModule.{0, 0, 0} (E U))
    (j i : α) {q : ℤ} {x : M.M} (hx : x ∈ M.grading q) : cutEntry data M j i x ∈ M.grading q := by
  have hpt : Env.pt U (data.f j) (data.f i) ∈ (E U).grading 0 := by
    simpa using Env.pt_mem U (data.f_mem j) (data.f_mem i)
  simpa [cutEntry] using M.smul_mem q 0 x _ hx hpt

private lemma cutEntry_d (data : TwistCol.Data U α) (M : DifferentialGradedModule.{0, 0, 0} (E U))
    (j i : α) {q : ℤ} {x : M.M} (hx : x ∈ M.grading q) :
    M.d (cutEntry data M j i x) = cutEntry data M j i (M.d x) := by
  have hpt : Env.pt U (data.f j) (data.f i) ∈ (E U).grading 0 := by
    simpa using Env.pt_mem U (data.f_mem j) (data.f_mem i)
  have hd : (E U).d (Env.pt U (data.f j) (data.f i)) = 0 := by
    rw [Env.pt_d U (data.f_mem j), data.f_d, data.f_d, Env.pt_zero_left, Env.pt_zero_right,
      smul_zero, add_zero]
  rw [cutEntry, M.leibniz q 0 x _ hx hpt, hd, op_zero, zero_smul, smul_zero, add_zero]; rfl

private lemma cutEntry_cut (data : TwistCol.Data U α) (M : DifferentialGradedModule.{0, 0, 0} (E U))
    (j i : α) (x : M.M) :
    op (Env.pt U (data.f j) (data.f i)) • cutEntry data M j i x = cutEntry data M j i x := by
  rw [cutEntry, ← mul_smul, ← op_mul, Env.pt_mul_of_zero U (data.f_mem j) (data.f_mem i),
    data.f_idem, data.f_idem]

/-- Build a `TwistBim` supported on a weight layer `p j i` from raw cut entries. -/
private def mkLayer (data : TwistCol.Data U α) (M : DifferentialGradedModule.{0, 0, 0} (E U))
    (p : α → α → Prop) [DecidableRel p] (m : ℤ) (f : ∀ j i, p j i → M.M)
    (hf_mem : ∀ j i (h : p j i), f j i h ∈ M.grading (m + data.deg i - data.deg j)) :
    TwistBim data M m where
  val j i := if h : p j i then cutEntry data M j i (f j i h) else 0
  mem j i := by
    split_ifs with h
    · exact cutEntry_mem data M j i (hf_mem j i h)
    · exact Submodule.zero_mem _
  cut j i := by
    let _ := M.rmodule
    split_ifs with h
    · exact cutEntry_cut data M j i (f j i h)
    · exact smul_zero _

/-- Filtered subcomplex `wt(j, i) ≥ K` inside `TwistBim data M m`. -/
private abbrev Filt (data : TwistCol.Data U α) (M : DifferentialGradedModule.{0, 0, 0} (E U))
    (wt : α → α → ℕ) (K : ℕ) (m : ℤ) : Type :=
  { X : TwistBim data M m // ∀ j i, wt j i < K → X.val j i = 0 }

/-- **Quasi-isomorphism preservation for `TwistBim`.** If `data` carries a strict weight `w : α → ℕ`
(`data.δ j i ≠ 0 → w j < w i`), then `TwistBim.map` preserves quasi-isomorphisms of right DG
`Env.E U`-modules. -/
theorem map_quasiIso {N : DifferentialGradedModule.{0, 0, 0} (E U)} (g : M ⟶ N)
    (hg : DGMQuasiIso g) (w : α → ℕ) (hw : ∀ j i, data.δ j i ≠ 0 → w j < w i) :
    (∀ (m : ℤ) (Y : TwistBim data N m), d Y = 0 →
      ∃ (X : TwistBim data M m) (H : TwistBim data N (m - 1)), d X = 0 ∧
        (∀ j i, (d H).val j i = (map g X).val j i - Y.val j i)) ∧
    (∀ (m : ℤ) (X : TwistBim data M (m + 1)) (Y : TwistBim data N m), d X = 0 →
      d Y = map g X → ∃ U₀ : TwistBim data M m, d U₀ = X) := by
  let W : ℕ := Finset.univ.sup w
  have hwW : ∀ i : α, w i ≤ W := fun i ↦ Finset.le_sup (f := w) (Finset.mem_univ i)
  let wt : α → α → ℕ := fun j i ↦ w i + (W - w j)
  have hwt_ltL : ∀ {j k l}, data.δ j k ≠ 0 → wt k l < wt j l := fun {j k l} hδ ↦ by
    have := hw j k hδ; have := hwW k; dsimp only [wt]; omega
  have hwt_ltR : ∀ {j k l}, data.δ k l ≠ 0 → wt j k < wt j l := fun {j k l} hδ ↦ by
    have := hw k l hδ; dsimp only [wt]; omega
  have hd_filt : ∀ {P : DifferentialGradedModule.{0, 0, 0} (E U)} {K : ℕ} {m : ℤ}
      (X : TwistBim data P m), (∀ j i, wt j i < K → X.val j i = 0) →
      ∀ j l, wt j l < K → (d X).val j l = 0 := by
    intro P K m X hX j l hjl
    dsimp only [d]
    have hs1 : ∑ i, bimLMul P (m + data.deg l - data.deg i) (data.δ j i) (X.val i l) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        by_cases hδ : data.δ j i = 0
        · rw [hδ, bimLMul_zero_left]
        · rw [hX i l (lt_trans (hwt_ltL hδ) hjl), bimLMul_zero_right]
    have hs2 : ∑ i, bimRMul P (X.val j i) (data.δ i l) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        by_cases hδ : data.δ i l = 0
        · rw [hδ, bimRMul_zero_right]
        · rw [hX j i (lt_trans (hwt_ltR hδ) hjl), bimRMul_zero_left]
    rw [hs1, hs2, hX j l hjl, map_zero, smul_zero, add_zero, smul_zero, sub_zero]
  have hd_eq_diag : ∀ {P : DifferentialGradedModule.{0, 0, 0} (E U)} {K : ℕ} {m : ℤ}
      (X : TwistBim data P m), (∀ j i, wt j i < K → X.val j i = 0) →
      ∀ j l, wt j l = K → (d X).val j l = TwistCol.sgn data j • P.d (X.val j l) := by
    intro P K m X hX j l hjl
    dsimp only [d]
    have hs1 : ∑ i, bimLMul P (m + data.deg l - data.deg i) (data.δ j i) (X.val i l) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        by_cases hδ : data.δ j i = 0
        · rw [hδ, bimLMul_zero_left]
        · rw [hX i l (by have := hwt_ltL (l := l) hδ; omega), bimLMul_zero_right]
    have hs2 : ∑ i, bimRMul P (X.val j i) (data.δ i l) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        by_cases hδ : data.δ i l = 0
        · rw [hδ, bimRMul_zero_right]
        · rw [hX j i (by have := hwt_ltR (j := j) hδ; omega), bimRMul_zero_left]
    rw [hs1, hs2, zero_add, smul_zero, sub_zero]
  let PProp (K : ℕ) : Prop :=
    (∀ (m : ℤ) (Y : TwistBim data N m), (∀ j i, wt j i < K → Y.val j i = 0) → d Y = 0 →
      ∃ (X : TwistBim data M m) (H : TwistBim data N (m - 1)),
        (∀ j i, wt j i < K → X.val j i = 0) ∧ (∀ j i, wt j i < K → H.val j i = 0) ∧
        d X = 0 ∧ (∀ j i, (d H).val j i = (map g X).val j i - Y.val j i)) ∧
    (∀ (m : ℤ) (X : TwistBim data M (m + 1)) (Y : TwistBim data N m),
      (∀ j i, wt j i < K → X.val j i = 0) → (∀ j i, wt j i < K → Y.val j i = 0) →
      d X = 0 → d Y = map g X →
      ∃ U₀ : TwistBim data M m, (∀ j i, wt j i < K → U₀.val j i = 0) ∧ d U₀ = X)
  have hind : ∀ r : ℕ, PProp (2 * W + 1 - r) := by
    intro r
    induction r with
    | zero =>
      have hwt_bound : ∀ a b : α, wt a b < 2 * W + 1 - 0 := fun a b ↦ by
        have := hwW a; have := hwW b; dsimp [wt]; omega
      refine ⟨fun m Y hY _ ↦ ⟨0, 0, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, ext fun j l ↦ ?_,
        fun j i ↦ ?_⟩, fun m X Y hX _ _ _ ↦ ⟨0, fun _ _ _ ↦ rfl, ext fun j l ↦ ?_⟩⟩
      · exact hd_filt (0 : TwistBim data M m) (fun _ _ _ ↦ rfl) j l (hwt_bound j l)
      · rw [hd_filt (0 : TwistBim data N (m - 1)) (fun _ _ _ ↦ rfl) j i (hwt_bound j i),
          hY j i (hwt_bound j i)]
        change 0 = g.toFun 0 - 0; simp
      · rw [hd_filt (0 : TwistBim data M m) (fun _ _ _ ↦ rfl) j l (hwt_bound j l),
          hX j l (hwt_bound j l)]
    | succ r ih =>
      by_cases hr : r + 1 ≤ 2 * W + 1
      · set K := 2 * W + 1 - (r + 1)
        have hK1 : 2 * W + 1 - r = K + 1 := by omega
        rw [hK1] at ih
        have hlift : ∀ (m : ℤ) (A : TwistBim data M (m + 1)) (B : TwistBim data N m),
            (∀ j i, wt j i < K + 1 → A.val j i = 0) →
            (∀ j i, wt j i < K + 1 → B.val j i = 0) →
            d A = 0 → d B = map g A →
            ∃ (A' : TwistBim data M m) (H : TwistBim data N (m - 1)),
              (∀ j i, wt j i < K + 1 → A'.val j i = 0) ∧
              (∀ j i, wt j i < K + 1 → H.val j i = 0) ∧
              d A' = A ∧ ∀ j i, B.val j i - (map g A').val j i = (d H).val j i := by
          intro m A B hA hB hdA hdB
          obtain ⟨u, huF, hdu⟩ := ih.2 m A B hA hB hdA hdB
          have hBF : ∀ j i, wt j i < K + 1 → (B - map g u).val j i = 0 := fun j i h ↦ by
            simp [hB j i h, map, huF j i h]
          have hdBu : d (B - map g u) = 0 := by
            rw [show d (B - map g u) = dLin m (B - map g u) from rfl, map_sub]
            change d B - d (map g u) = 0
            rw [hdB, map_d, hdu, sub_self]
          obtain ⟨c, h, hcF, hhF, hdc, hdh⟩ := ih.1 m (B - map g u) hBF hdBu
          refine ⟨u + c, -h, fun j i hij ↦ by simp [huF j i hij, hcF j i hij],
            fun j i hij ↦ by simp [hhF j i hij], ?_, fun j i ↦ ?_⟩
          · change dLin m (u + c) = A; rw [map_add]; change d u + d c = A; rw [hdu, hdc, add_zero]
          · have h1 := hdh j i
            change (d h).val j i = g.toFun (c.val j i) - (B.val j i - g.toFun (u.val j i)) at h1
            change B.val j i - g.toFun (u.val j i + c.val j i) = (dLin (m - 1) (-h)).val j i
            rw [map_neg, val_neg, map_add]
            change B.val j i - (g.toFun (u.val j i) + g.toFun (c.val j i)) = -(d h).val j i
            rw [h1]; abel
        constructor
        · -- surj for K
          intro m Y hY hdY
          have hsurj_entry : ∀ j i, wt j i = K →
              ∃ p : M.M × N.M, p.1 ∈ M.grading (m + data.deg i - data.deg j) ∧ M.d p.1 = 0 ∧
                p.2 ∈ N.grading (m - 1 + data.deg i - data.deg j) ∧
                N.d p.2 = g.toFun p.1 - Y.val j i := by
            intro j i hji
            have hdy0 : N.d (Y.val j i) = 0 := by
              have h0 := congrArg (fun Z ↦ Z.val j i) hdY
              rw [hd_eq_diag Y hY j i hji, val_zero] at h0
              have := congrArg (TwistCol.sgn data j • ·) h0
              rwa [smul_smul, TwistCol.sgn, dl_negOnePow_sq, one_zsmul, smul_zero] at this
            obtain ⟨x, h, hxm, hdx, hhm, hdh⟩ := hg.1 _ (Y.val j i) (Y.mem j i) hdy0
            exact ⟨(x, h), hxm, hdx, (show m + data.deg i - data.deg j - 1 = m - 1 + data.deg i - data.deg j by ring) ▸ hhm, hdh⟩
          classical
          choose p hp using hsurj_entry
          let X₀ : TwistBim data M m := mkLayer data M (fun j i ↦ wt j i = K) m
            (fun j i h ↦ (p j i h).1) (fun j i h ↦ (hp j i h).1)
          let H₀ : TwistBim data N (m - 1) := mkLayer data N (fun j i ↦ wt j i = K) (m - 1)
            (fun j i h ↦ TwistCol.sgn data j • (p j i h).2)
            (fun j i h ↦ zsmul_mem (hp j i h).2.2.1 _)
          have hX₀F : ∀ j i, wt j i < K → X₀.val j i = 0 := fun j i h ↦ dif_neg (by omega)
          have hH₀F : ∀ j i, wt j i < K → H₀.val j i = 0 := fun j i h ↦ dif_neg (by omega)
          have hdX₀F : ∀ j i, wt j i < K + 1 → (d X₀).val j i = 0 := fun j i h ↦ by
            rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | heq
            · exact hd_filt X₀ hX₀F j i hlt
            · rw [hd_eq_diag X₀ hX₀F j i heq]
              change TwistCol.sgn data j • M.d (if h' : wt j i = K then cutEntry data M j i (p j i h').1 else 0) = 0
              rw [dite_eq_left heq, cutEntry_d data M j i (hp j i heq).1, (hp j i heq).2.1]
              let _ := M.rmodule; simp [cutEntry]
          let H₀d : TwistBim data N m := castDeg (sub_add_cancel m 1) (d H₀)
          let Y₁ : TwistBim data N m := Y - map g X₀ + H₀d
          have hY₁F : ∀ j i, wt j i < K + 1 → Y₁.val j i = 0 := fun j i h ↦ by
            rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | heq
            · change Y.val j i - g.toFun (X₀.val j i) + (d H₀).val j i = 0
              rw [hY j i hlt, hX₀F j i hlt, map_zero, sub_zero, zero_add]
              exact hd_filt H₀ hH₀F j i hlt
            · change Y.val j i - g.toFun (X₀.val j i) + (d H₀).val j i = 0
              rw [hd_eq_diag H₀ hH₀F j i heq]
              change Y.val j i - g.toFun (if h' : wt j i = K then cutEntry data M j i (p j i h').1 else 0) +
                TwistCol.sgn data j • N.d (if h' : wt j i = K then cutEntry data N j i (TwistCol.sgn data j • (p j i h').2) else 0) = 0
              rw [dite_eq_left heq, dite_eq_left heq, cutEntry_d data N j i (zsmul_mem (hp j i heq).2.2.1 _),
                map_zsmul, show cutEntry data N j i (TwistCol.sgn data j • N.d (p j i heq).2) =
                  TwistCol.sgn data j • cutEntry data N j i (N.d (p j i heq).2) from by
                    let _ := N.rmodule; exact smul_comm _ _ _,
                smul_smul, TwistCol.sgn, dl_negOnePow_sq, one_zsmul, (hp j i heq).2.2.2]
              have hgcut : g.toFun (cutEntry data M j i (p j i heq).1) =
                  cutEntry data N j i (g.toFun (p j i heq).1) := g.map_smul _ _
              have hsub : cutEntry data N j i (g.toFun (p j i heq).1 - Y.val j i) =
                  cutEntry data N j i (g.toFun (p j i heq).1) - Y.val j i := by
                let _ := N.rmodule; simp only [cutEntry, smul_sub, Y.cut]
              rw [hgcut, hsub]; abel
          have hdH₀d : d H₀d = 0 := ext fun j l ↦ by
            have h0 : ∀ {a b : ℤ} (hab : a = b) (Z : TwistBim data N a),
                (d (castDeg hab Z)).val j l = (d Z).val j l := by rintro a _ rfl Z; rfl
            rw [h0 (sub_add_cancel m 1) (d H₀), d_d]; rfl
          have hdY₁ : d Y₁ = map g (-d X₀) := by
            change dLin m (Y - map g X₀ + H₀d) = mapLin g (m + 1) (-d X₀)
            rw [map_add, map_sub, map_neg]
            change d Y - d (map g X₀) + d H₀d = -map g (d X₀)
            rw [hdY, map_d, hdH₀d, zero_sub, add_zero]
          have hddX₀ : d (-d X₀) = 0 := by
            change dLin (m + 1) (-d X₀) = 0; rw [map_neg]; change -d (d X₀) = 0; rw [d_d, neg_zero]
          obtain ⟨X₁, H₁, hX₁F, hH₁F, hdX₁, hY₁H₁⟩ :=
            hlift m (-d X₀) Y₁ (fun j i h ↦ by simp [hdX₀F j i h]) hY₁F hddX₀ hdY₁
          refine ⟨X₀ + X₁, H₀ - H₁, fun j i h ↦ by simp [hX₀F j i h, hX₁F j i (by omega)],
            fun j i h ↦ by simp [hH₀F j i h, hH₁F j i (by omega)], ?_, fun j i ↦ ?_⟩
          · change dLin m (X₀ + X₁) = 0; rw [map_add]; change d X₀ + d X₁ = 0; rw [hdX₁, add_neg_cancel]
          · have h1 := hY₁H₁ j i
            change (Y.val j i - g.toFun (X₀.val j i) + (d H₀).val j i) - g.toFun (X₁.val j i) = (d H₁).val j i at h1
            change (dLin (m - 1) (H₀ - H₁)).val j i = g.toFun (X₀.val j i + X₁.val j i) - Y.val j i
            rw [map_sub, val_sub, map_add]
            change (d H₀).val j i - (d H₁).val j i = g.toFun (X₀.val j i) + g.toFun (X₁.val j i) - Y.val j i
            rw [← h1]; abel
        · -- inj for K
          intro m X Y hX hY hdX hdY
          have hinj_entry : ∀ j i, wt j i = K →
              ∃ u : M.M, u ∈ M.grading (m + data.deg i - data.deg j) ∧ M.d u = X.val j i := by
            intro j i hji
            have hdx0 : M.d (X.val j i) = 0 := by
              have h0 := congrArg (fun Z ↦ Z.val j i) hdX
              rw [hd_eq_diag X hX j i hji, val_zero] at h0
              have := congrArg (TwistCol.sgn data j • ·) h0
              rwa [smul_smul, TwistCol.sgn, dl_negOnePow_sq, one_zsmul, smul_zero] at this
            have hdy_eq : N.d (TwistCol.sgn data j • Y.val j i) = g.toFun (X.val j i) := by
              rw [map_zsmul, ← hd_eq_diag Y hY j i hji, hdY]; rfl
            exact hg.2 _ (X.val j i)
              ((show m + 1 + data.deg i - data.deg j = m + data.deg i - data.deg j + 1 by ring) ▸ X.mem j i)
              hdx0 ⟨TwistCol.sgn data j • Y.val j i, zsmul_mem (Y.mem j i) _, hdy_eq⟩
          classical
          choose u hu using hinj_entry
          let U₀ : TwistBim data M m := mkLayer data M (fun j i ↦ wt j i = K) m
            (fun j i h ↦ TwistCol.sgn data j • u j i h)
            (fun j i h ↦ zsmul_mem (hu j i h).1 _)
          have hU₀F : ∀ j i, wt j i < K → U₀.val j i = 0 := fun j i h ↦ dif_neg (by omega)
          let X₁ : TwistBim data M (m + 1) := X - d U₀
          have hX₁F : ∀ j i, wt j i < K + 1 → X₁.val j i = 0 := fun j i h ↦ by
            rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | heq
            · simp [X₁, hX j i hlt, hd_filt U₀ hU₀F j i hlt]
            · simp only [X₁, val_sub]
              rw [hd_eq_diag U₀ hU₀F j i heq]
              change X.val j i - TwistCol.sgn data j • M.d (if h' : wt j i = K then cutEntry data M j i (TwistCol.sgn data j • u j i h') else 0) = 0
              rw [dite_eq_left heq, cutEntry_d data M j i (zsmul_mem (hu j i heq).1 _), map_zsmul,
                show cutEntry data M j i (TwistCol.sgn data j • M.d (u j i heq)) =
                  TwistCol.sgn data j • cutEntry data M j i (M.d (u j i heq)) from by
                    let _ := M.rmodule; exact smul_comm _ _ _,
                smul_smul, TwistCol.sgn, dl_negOnePow_sq, one_zsmul, (hu j i heq).2,
                show cutEntry data M j i (X.val j i) = X.val j i from X.cut j i, sub_self]
          let Y₁ : TwistBim data N m := Y - map g U₀
          have hY₁F : ∀ j i, wt j i < K → Y₁.val j i = 0 := fun j i h ↦ by
            simp [Y₁, hY j i h, map, hU₀F j i h]
          have hdY₁ : d Y₁ = map g X₁ := by
            change dLin m (Y - map g U₀) = mapLin g (m + 1) (X - d U₀)
            rw [map_sub, map_sub]; change d Y - d (map g U₀) = map g X - map g (d U₀)
            rw [hdY, map_d]
          have hsurj_y : ∀ j i, wt j i = K →
              ∃ q : M.M × N.M, q.1 ∈ M.grading (m + data.deg i - data.deg j) ∧ M.d q.1 = 0 ∧
                q.2 ∈ N.grading (m - 1 + data.deg i - data.deg j) ∧
                N.d q.2 = g.toFun q.1 - Y₁.val j i := by
            intro j i hji
            have hdy0 : N.d (Y₁.val j i) = 0 := by
              have h0 := congrArg (fun Z ↦ Z.val j i) hdY₁
              rw [hd_eq_diag Y₁ hY₁F j i hji] at h0
              change TwistCol.sgn data j • N.d (Y₁.val j i) = g.toFun (X₁.val j i) at h0
              rw [hX₁F j i (by omega), map_zero] at h0
              have := congrArg (TwistCol.sgn data j • ·) h0
              rwa [smul_smul, TwistCol.sgn, dl_negOnePow_sq, one_zsmul, smul_zero] at this
            obtain ⟨c, z, hcm, hdc, hzm, hdz⟩ := hg.1 _ (Y₁.val j i) (Y₁.mem j i) hdy0
            exact ⟨(c, z), hcm, hdc, (show m + data.deg i - data.deg j - 1 = m - 1 + data.deg i - data.deg j by ring) ▸ hzm, hdz⟩
          choose q hq using hsurj_y
          let C₀ : TwistBim data M m := mkLayer data M (fun j i ↦ wt j i = K) m
            (fun j i h ↦ (q j i h).1) (fun j i h ↦ (hq j i h).1)
          let Z₀ : TwistBim data N (m - 1) := mkLayer data N (fun j i ↦ wt j i = K) (m - 1)
            (fun j i h ↦ TwistCol.sgn data j • (q j i h).2)
            (fun j i h ↦ zsmul_mem (hq j i h).2.2.1 _)
          have hC₀F : ∀ j i, wt j i < K → C₀.val j i = 0 := fun j i h ↦ dif_neg (by omega)
          have hZ₀F : ∀ j i, wt j i < K → Z₀.val j i = 0 := fun j i h ↦ dif_neg (by omega)
          have hdC₀F : ∀ j i, wt j i < K + 1 → (d C₀).val j i = 0 := fun j i h ↦ by
            rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | heq
            · exact hd_filt C₀ hC₀F j i hlt
            · rw [hd_eq_diag C₀ hC₀F j i heq]
              change TwistCol.sgn data j • M.d (if h' : wt j i = K then cutEntry data M j i (q j i h').1 else 0) = 0
              rw [dite_eq_left heq, cutEntry_d data M j i (hq j i heq).1, (hq j i heq).2.1]
              let _ := M.rmodule; simp [cutEntry]
          let Z₀d : TwistBim data N m := castDeg (sub_add_cancel m 1) (d Z₀)
          let X₂ : TwistBim data M (m + 1) := X₁ - d C₀
          let Y₂ : TwistBim data N m := Y₁ - map g C₀ + Z₀d
          have hX₂F : ∀ j i, wt j i < K + 1 → X₂.val j i = 0 := fun j i h ↦ by
            simp [X₂, hX₁F j i h, hdC₀F j i h]
          have hY₂F : ∀ j i, wt j i < K + 1 → Y₂.val j i = 0 := fun j i h ↦ by
            rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | heq
            · change Y₁.val j i - g.toFun (C₀.val j i) + (d Z₀).val j i = 0
              rw [hY₁F j i hlt, hC₀F j i hlt, map_zero, sub_zero, zero_add]
              exact hd_filt Z₀ hZ₀F j i hlt
            · change Y₁.val j i - g.toFun (C₀.val j i) + (d Z₀).val j i = 0
              rw [hd_eq_diag Z₀ hZ₀F j i heq]
              change Y₁.val j i - g.toFun (if h' : wt j i = K then cutEntry data M j i (q j i h').1 else 0) +
                TwistCol.sgn data j • N.d (if h' : wt j i = K then cutEntry data N j i (TwistCol.sgn data j • (q j i h').2) else 0) = 0
              rw [dite_eq_left heq, dite_eq_left heq, cutEntry_d data N j i (zsmul_mem (hq j i heq).2.2.1 _),
                map_zsmul, show cutEntry data N j i (TwistCol.sgn data j • N.d (q j i heq).2) =
                  TwistCol.sgn data j • cutEntry data N j i (N.d (q j i heq).2) from by
                    let _ := N.rmodule; exact smul_comm _ _ _,
                smul_smul, TwistCol.sgn, dl_negOnePow_sq, one_zsmul, (hq j i heq).2.2.2]
              have hgcut : g.toFun (cutEntry data M j i (q j i heq).1) =
                  cutEntry data N j i (g.toFun (q j i heq).1) := g.map_smul _ _
              have hsub : cutEntry data N j i (g.toFun (q j i heq).1 - Y₁.val j i) =
                  cutEntry data N j i (g.toFun (q j i heq).1) - Y₁.val j i := by
                let _ := N.rmodule; simp only [cutEntry, smul_sub, Y₁.cut]
              rw [hgcut, hsub]; abel
          have hdZ₀d : d Z₀d = 0 := ext fun j l ↦ by
            have hc : ∀ {a b : ℤ} (hab : a = b) (Z : TwistBim data N a),
                (d (castDeg hab Z)).val j l = (d Z).val j l := by rintro a _ rfl Z; rfl
            rw [hc (sub_add_cancel m 1) (d Z₀), d_d]; rfl
          have hdX₂ : d X₂ = 0 := by
            change dLin (m + 1) (X - d U₀ - d C₀) = 0
            rw [map_sub, map_sub]; change d X - d (d U₀) - d (d C₀) = 0
            rw [hdX, d_d, d_d, sub_self, sub_zero]
          have hdY₂ : d Y₂ = map g X₂ := by
            have h1 : d Y₂ = d Y₁ - d (map g C₀) + d Z₀d := by
              change dLin m ((Y₁ - map g C₀) + Z₀d) = _
              rw [map_add, map_sub]; rfl
            have h2 : map g X₂ = map g X₁ - map g (d C₀) := by
              change mapLin g (m + 1) (X₁ - d C₀) = _; rw [map_sub]; rfl
            rw [h1, h2, hdY₁, map_d, hdZ₀d, add_zero]
          obtain ⟨U₁, hU₁F, hdU₁⟩ := ih.2 m X₂ Y₂ hX₂F hY₂F hdX₂ hdY₂
          refine ⟨U₀ + C₀ + U₁, fun j i h ↦ by simp [hU₀F j i h, hC₀F j i h, hU₁F j i (by omega)], ?_⟩
          change dLin m (U₀ + C₀ + U₁) = X
          rw [map_add, map_add]
          change d U₀ + d C₀ + d U₁ = X
          rw [hdU₁]; simp only [X₂, X₁]; abel
      · have heq : 2 * W + 1 - (r + 1) = 2 * W + 1 - r := by omega
        rwa [heq]
  have h0 := hind (2 * W + 1)
  rw [Nat.sub_self] at h0
  exact ⟨fun m Y hdY ↦ by
      obtain ⟨X, H, _, _, hdX, hh⟩ := h0.1 m Y (fun _ _ h ↦ (Nat.not_lt_zero _ h).elim) hdY
      exact ⟨X, H, hdX, hh⟩,
    fun m X Y hdX hdY ↦ by
      obtain ⟨U₀, _, hdU₀⟩ := h0.2 m X Y (fun _ _ h ↦ (Nat.not_lt_zero _ h).elim)
        (fun _ _ h ↦ (Nat.not_lt_zero _ h).elim) hdX hdY
      exact ⟨U₀, hdU₀⟩⟩

end TwistBim

/-- Generic lift of a finite twisted `Env.E A`-complex `T` along a DG map
`ρ : A → TwistEnd.dga data` into `TwistBim data M`. -/
structure P1TwistLift {U A : DifferentialGradedAlgebra.{0, 0} R}
    {α : Type} [Fintype α] [DecidableEq α]
    (data : TwistCol.Data U α) (ρ : A.Hom (TwistEnd.dga data))
    (M : DifferentialGradedModule.{0, 0, 0} (E U))
    {ι : Type} [Fintype ι] (T : TwistCol.Data (E A) ι)
    (vL vR : ι → A.A) (hvL : ∀ i, vL i ∈ A.grading 0) (hvR : ∀ i, vR i ∈ A.grading 0) where
  κ : ∀ i : ι, TwistBim data M (T.deg i)
  κ_left : ∀ i, TwistBim.lmul0 data M (ρ.map_grading 0 _ (hvL i)) (κ i) = κ i
  κ_right : ∀ i, TwistBim.rmul0 data M (κ i) (ρ.map_grading 0 _ (hvR i)) = κ i
  κ_d : ∀ i j l, (TwistBim.d (κ i)).val j l =
    ∑ r : ι, TwistBim.envActEntry data M (κ r) j l ((envMap ρ).toAlgebraHom (T.δ r i))

end TwistBimSec

/-! ## Section 3: `P1DiagLift R` and `P1DiagDualLift R` -/

section P1DiagLiftDefs

variable (R : Type) [CommRing R]

/-- Pushforward of `p1DiagResData R` along `envMap (p1LocUHom R true)`. -/
abbrev p1DiagResDataUT : TwistCol.Data (E (p1LocU R true)) P1DiagIdx :=
  TwistCol.push (envMap (p1LocUHom R true)) (p1DiagResData R)

/-- Pushforward of `p1DiagResDualData R` along `envMap (p1LocUHom R true)`. -/
abbrev p1DiagResDualDataUT : TwistCol.Data (E (p1LocU R true)) P1DiagIdx :=
  TwistCol.push (envMap (p1LocUHom R true)) (p1DiagResDualData R)

/-- The 1-coordinate successor action `p1PinFD R → TwistEnd.dga (p1SuccDataU R true)`. -/
abbrev p1SuccRho (withPin : Bool) :
    (p1Alg R withPin).Hom (TwistEnd.dga (p1SuccDataU R withPin)) :=
  (p1SuccHom R withPin).comp (p1LocVHom R withPin)

/-- Lift of the diagonal resolution `P_Δ` (`p1DiagResData R`) across `p1SuccHom R true` into
`TwistBim (p1SuccDataU R true) (TwistCol.module (p1DiagResDataUT R))`, strictly preserving `a`
(at `.inl 5`), `.inl 4`, and `b` (projection onto `.inr p1PinIdx`). -/
structure P1DiagLift where
  toLift : P1TwistLift (p1SuccDataU R true)
    ((p1SuccHom R true).comp (p1LocVHom R true) : (p1PinFD R).toDGA.Hom (TwistEnd.dga (p1SuccDataU R true)))
    (TwistCol.module (p1DiagResDataUT R))
    (p1DiagResData R)
    (fun s ↦ (p1PinFD R).idem (p1DiagLeftV s))
    (fun s ↦ (p1PinFD R).idem (p1DiagRightV s))
    (fun s ↦ (p1PinFD R).idem_deg0 (p1DiagLeftV s))
    (fun s ↦ (p1PinFD R).idem_deg0 (p1DiagRightV s))
  κ_vert5 : toLift.κ (.inl 5) =
    TwistBim.single (p1SuccDataU R true) (TwistCol.module (p1DiagResDataUT R)) .h .h
      (TwistCol.gen (p1DiagResDataUT R) (.inl 5))
      (by
        change TwistCol.gen (p1DiagResDataUT R) (.inl 5) ∈
          (TwistCol.module (p1DiagResDataUT R)).grading (0 + 0 - 0)
        rw [add_zero, sub_zero]
        exact (TwistCol.basis (p1DiagResDataUT R)).gen_mem (.inl 5))
  κ_vert4 : toLift.κ (.inl 4) =
    TwistBim.single (p1SuccDataU R true) (TwistCol.module (p1DiagResDataUT R)) .e .e
      (TwistCol.gen (p1DiagResDataUT R) (.inl 4))
      (by
        change TwistCol.gen (p1DiagResDataUT R) (.inl 4) ∈
          (TwistCol.module (p1DiagResDataUT R)).grading (0 + 0 - 0)
        rw [add_zero, sub_zero]
        exact (TwistCol.basis (p1DiagResDataUT R)).gen_mem (.inl 4))
  κ_eta_proj : ∀ s j l,
    TwistCol.ent (p1DiagResDataUT R) ((toLift.κ s).val j l) (.inr p1PinIdx) =
      if s = .inr p1PinIdx ∧ j = .e ∧ l = .h then (p1DiagResDataUT R).f (.inr p1PinIdx) else 0

/-- Lift of the swapped dual diagonal resolution `P_Δ^∨` (`p1DiagResDualData R`) across
`p1SuccHom R true` into `TwistBim (p1SuccDataU R true) (TwistCol.module (p1DiagResDualDataUT R))`,
strictly preserving `bDual` (at `.inr p1PinIdx`) and `aDual` (projection onto `.inl 5`). -/
structure P1DiagDualLift where
  toLift : P1TwistLift (p1SuccDataU R true)
    ((p1SuccHom R true).comp (p1LocVHom R true) : (p1PinFD R).toDGA.Hom (TwistEnd.dga (p1SuccDataU R true)))
    (TwistCol.module (p1DiagResDualDataUT R))
    (p1DiagResDualData R)
    (fun s ↦ (p1PinFD R).idem (p1DiagRightV s))
    (fun s ↦ (p1PinFD R).idem (p1DiagLeftV s))
    (fun s ↦ (p1PinFD R).idem_deg0 (p1DiagRightV s))
    (fun s ↦ (p1PinFD R).idem_deg0 (p1DiagLeftV s))
  κ_eta : toLift.κ (.inr p1PinIdx) =
    TwistBim.single (p1SuccDataU R true) (TwistCol.module (p1DiagResDualDataUT R)) .h .e
      (TwistCol.gen (p1DiagResDualDataUT R) (.inr p1PinIdx))
      (by
        change TwistCol.gen (p1DiagResDualDataUT R) (.inr p1PinIdx) ∈
          (TwistCol.module (p1DiagResDualDataUT R)).grading ((p1DiagResDualData R).deg (.inr p1PinIdx) + 0 - 0)
        rw [add_zero, sub_zero]
        exact (TwistCol.basis (p1DiagResDualDataUT R)).gen_mem (.inr p1PinIdx))
  κ_vert5_proj : ∀ s j l,
    TwistCol.ent (p1DiagResDualDataUT R) ((toLift.κ s).val j l) (.inl 5) =
      if s = .inl 5 ∧ j = .h ∧ l = .h then (p1DiagResDualDataUT R).f (.inl 5) else 0

end P1DiagLiftDefs

/-! ## Section 4: Gluing `P1DiagLift` and `P1DiagDualLift` into `CrossingP1Lift` -/

section GlueCrossingP1

variable (R : Type) [CommRing R]

private lemma dl_te_val_mul {A : DifferentialGradedAlgebra.{0, 0} R} {α : Type}
    [Fintype α] [DecidableEq α] (T : TwistCol.Data A α)
    (M₁ M₂ : (TwistEnd.dga T).A) (j i : α) :
    TwistEnd.val T (M₁ * M₂) j i = ∑ l, TwistEnd.val T M₁ j l * TwistEnd.val T M₂ l i := rfl

private lemma crossingSuccInclUL_comm_re (x : (p1LocU R true).A) :
    (crossingSuccInclUL R).toAlgebraHom x * crossingIdemRE R =
      crossingIdemRE R * (crossingSuccInclUL R).toAlgebraHom x := by
  induction x using DirectSum.Decomposition.inductionOn (p1LocU R true).grading with
  | zero => simp
  | add a b ha hb => simp only [map_add, add_mul, mul_add, ha, hb]
  | homogeneous a => exact (crossingIdemR_comm_inclUL R .e a.2).symm

private lemma crossingSuccInclUL_comm_rh (x : (p1LocU R true).A) :
    (crossingSuccInclUL R).toAlgebraHom x * crossingIdemRH R =
      crossingIdemRH R * (crossingSuccInclUL R).toAlgebraHom x := by
  induction x using DirectSum.Decomposition.inductionOn (p1LocU R true).grading with
  | zero => simp
  | add a b ha hb => simp only [map_add, add_mul, mul_add, ha, hb]
  | homogeneous a => exact (crossingIdemR_comm_inclUL R .h a.2).symm

private lemma crossingSuccInclUL_comm_slice_idem (i₀ : Fin 8) (j₀ : Fin 8) :
    (crossingShuffleUInclC R).toAlgebraHom
        ((psShuffleUHom R).toAlgebraHom ((puncturedSquareFD R).idem (finProdFinEquiv (i₀, j₀)))) =
      (crossingSuccInclUL R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom (eP1 (withPin := true) R i₀)) *
      (crossingShuffleUInclC R).toAlgebraHom
        ((psShuffleUInclR R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom (eP1 (withPin := true) R j₀))) := by
  rw [show (puncturedSquareFD R).idem (finProdFinEquiv (i₀, j₀)) = psIdem R (finProdFinEquiv (i₀, j₀)) from rfl,
    psShuffleUHom_idem R i₀ j₀]
  refine (congrArg (crossingShuffleUInclC R).toAlgebraHom ?_).trans
    ((crossingShuffleUInclC R).toAlgebraHom.map_mul _ _)
  refine (@shuffleInclL_idem_mul_inclR_idem R _ 8
    (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true))
    (p1DrinUData R) (p1DrinUIsPin R) (p1DrinU_pinFree R) i₀ j₀).symm.trans ?_
  exact congrArg₂ (· * ·)
    (congrArg (psShuffleUInclL R).toAlgebraHom
      (@drinInclAlg_vertexIdempotent R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true) i₀).symm)
    (congrArg (psShuffleUInclR R).toAlgebraHom
      (@drinInclAlg_vertexIdempotent R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true) j₀).symm)

private lemma crossingGenU_cut_ul_left (y : CrossingKIdx) :
    (crossingSuccInclUL R).toAlgebraHom
        ((p1LocUHom R true).toAlgebraHom (eP1 (withPin := true) R (crossingKLeft1 y))) *
      crossingGenU R y = crossingGenU R y := by
  have hl : (crossingShuffleUInclC R).toAlgebraHom ((psShuffleUBasis R).idem (crossingKVertL y)) *
      crossingGenU R y = crossingGenU R y :=
    freeExtGen_left (psShuffleUBasis R) (crossingFreeExtDataU R) y
  have hid := congrArg (crossingShuffleUInclC R).toAlgebraHom (psShuffleUBasis_idem R (crossingKVertL y))
  rw [crossingSuccInclUL_comm_slice_idem R (crossingKLeft1 y) 4] at hid
  calc _ = (crossingSuccInclUL R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom (eP1 (withPin := true) R (crossingKLeft1 y))) *
        ((crossingShuffleUInclC R).toAlgebraHom ((psShuffleUBasis R).idem (crossingKVertL y)) * crossingGenU R y) :=
          congrArg _ hl.symm
    _ = _ := by
      rw [hid, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, eP1_idem, ← hid, hl]

private lemma crossingGenU_cut_ul_right (y : CrossingKIdx) :
    crossingGenU R y *
      (crossingSuccInclUL R).toAlgebraHom
        ((p1LocUHom R true).toAlgebraHom (eP1 (withPin := true) R (crossingKRight1 y))) =
      crossingGenU R y := by
  have hr : crossingGenU R y *
      (crossingShuffleUInclC R).toAlgebraHom ((psShuffleUBasis R).idem (crossingKVertR y)) =
      crossingGenU R y :=
    freeExtGen_right (psShuffleUBasis R) (crossingFreeExtDataU R) y
  have hid := congrArg (crossingShuffleUInclC R).toAlgebraHom (psShuffleUBasis_idem R (crossingKVertR y))
  rw [crossingSuccInclUL_comm_slice_idem R (crossingKRight1 y) 5] at hid
  have h5 : (crossingShuffleUInclC R).toAlgebraHom
      ((psShuffleUInclR R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom (eP1 (withPin := true) R 5))) =
      crossingIdemRH R := rfl
  rw [h5] at hid
  calc _ = (crossingGenU R y * crossingIdemRH R) *
        (crossingSuccInclUL R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom (eP1 (withPin := true) R (crossingKRight1 y))) :=
          congrArg (· * _) (crossingGenU_cut_re_rh R y).2.symm
    _ = crossingGenU R y * ((crossingSuccInclUL R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom (eP1 (withPin := true) R (crossingKRight1 y))) *
        crossingIdemRH R) := by rw [mul_assoc, (crossingSuccInclUL_comm_rh R _).symm]
    _ = crossingGenU R y := by rw [← hid, hr]

private lemma p1LocUHom_envMap_pt (r s : (p1PinFD R).toDGA.A) :
    (envMap (p1LocUHom R true : (p1PinFD R).toDGA.Hom (p1LocU R true))).toAlgebraHom
      (Env.pt (p1PinFD R).toDGA r s) =
    Env.pt (p1LocU R true) ((p1LocUHom R true).toAlgebraHom r) ((p1LocUHom R true).toAlgebraHom s) :=
  envMap_pt (p1LocUHom R true : (p1PinFD R).toDGA.Hom (p1LocU R true)) r s

private lemma envAct_crossingGenU_slice (y : CrossingKIdx) (u : (E (p1PinFD R).toDGA).A) :
    envAct (crossingShuffleU R) ((p1ConeData R).deg y) (crossingGenU R y)
      ((envMap (crossingShuffleUInclC R)).toAlgebraHom
        ((envMap (psShuffleUHom R)).toAlgebraHom ((p1SliceEnv R).toLinearMap u))) =
    envAct (crossingShuffleU R) ((p1ConeData R).deg y) (crossingGenU R y)
      ((envMap (crossingSuccInclUL R)).toAlgebraHom
        ((envMap (p1LocUHom R true)).toAlgebraHom u)) := by
  induction u using Env.induction_pt (p1PinFD R).toDGA with
  | h0 => simp [map_zero]
  | hadd u₁ u₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | hpt p q r s hr hs =>
    have hps : ∀ (a : (p1PinFD R).toDGA.A) (j₀ : Fin 8),
        (crossingShuffleUInclC R).toAlgebraHom
            ((psShuffleUHom R).toAlgebraHom ((p1Slice R j₀).toLinearMap a)) =
          (crossingSuccInclUL R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom a) *
          (crossingShuffleUInclC R).toAlgebraHom
            ((psShuffleUInclR R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom (eP1 (withPin := true) R j₀))) := by
      intro a j₀
      change (crossingShuffleUInclC R).toAlgebraHom ((psShuffleUHom R).toAlgebraHom ((psIncl1 R).toAlgebraHom _)) = _
      rw [psShuffleUHom_incl1_tmul R a _, map_mul]
      refine congrArg₂ (· * ·) rfl (congrArg (crossingShuffleUInclC R).toAlgebraHom
        (congrArg (psShuffleUInclR R).toAlgebraHom ?_))
      exact congrArg (p1LocUHom R true).toAlgebraHom (p1ForgetAlgHom_eP1 R j₀)
    have hpt_s : (p1SliceEnv R).toLinearMap (Env.pt (p1PinFD R).toDGA r s) =
        Env.pt (puncturedSquareFD R).toDGA ((p1Slice R 4).toLinearMap r) ((p1Slice R 5).toLinearMap s) := by
      dsimp only [p1SliceEnv, envPairMap]; rw [Env.liftE_pt]; rfl
    have h4 : (crossingShuffleUInclC R).toAlgebraHom
        ((psShuffleUInclR R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom (eP1 (withPin := true) R 4))) =
        crossingIdemRE R := rfl
    have h5 : (crossingShuffleUInclC R).toAlgebraHom
        ((psShuffleUInclR R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom (eP1 (withPin := true) R 5))) =
        crossingIdemRH R := rfl
    have hr0 : (crossingSuccInclUL R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom r) ∈
        (crossingShuffleU R).grading p :=
      (crossingSuccInclUL R).map_grading p _ ((p1LocUHom R true).map_grading p _ hr)
    have hre0 : crossingIdemRE R ∈ (crossingShuffleU R).grading 0 :=
      (crossingShuffleUInclC R).map_grading 0 _ ((psShuffleUInclR R).map_grading 0 _ ((p1SuccDataU R true).f_mem .e))
    rw [hpt_s, envMap_pt, envMap_pt,
      show (envMap (p1LocUHom R true)).toAlgebraHom (Env.pt (p1PinFD R).toDGA r s) =
        Env.pt (p1LocU R true) ((p1LocUHom R true).toAlgebraHom r) ((p1LocUHom R true).toAlgebraHom s) from
          p1LocUHom_envMap_pt R r s,
      envMap_pt, hps r 4, hps s 5, h4, h5,
      envAct_pt_of_mem _ _ _ (SetLike.mul_mem_graded hr0 hre0) _,
      envAct_pt_of_mem _ _ _ hr0 _]
    refine congrArg₂ (· • ·) (dl_negOnePow_eq ⟨0, by ring⟩) ?_
    simp only [mul_assoc, (crossingGenU_cut_re_rh R y).1]
    rw [← mul_assoc (crossingGenU R y) _ (crossingIdemRH R),
      mul_assoc (crossingGenU R y), crossingSuccInclUL_comm_rh R _,
      ← mul_assoc (crossingGenU R y), (crossingGenU_cut_re_rh R y).2]

/-- Evaluate an element of `TwistCol.module (TwistCol.push (envMap (p1LocUHom R true)) T)` into
`(crossingShuffleU R).A` along a generator embedding `emb : P1DiagIdx → CrossingKIdx` shifted by
`shift : ℤ`. -/
def evalP1Emb (T : TwistCol.Data (E (p1PinFD R).toDGA) P1DiagIdx)
    (emb : P1DiagIdx → CrossingKIdx) (shift : ℤ)
    (x : (TwistCol.module (TwistCol.push (envMap (p1LocUHom R true)) T)).M) :
    (crossingShuffleU R).A :=
  ∑ t : P1DiagIdx,
    envAct (crossingShuffleU R) (T.deg t - shift) (crossingGenU R (emb t))
      ((envMap (crossingSuccInclUL R)).toAlgebraHom
        (TwistCol.ent (TwistCol.push (envMap (p1LocUHom R true)) T) x t))

private lemma evalP1Emb_zero (T : TwistCol.Data (E (p1PinFD R).toDGA) P1DiagIdx)
    (emb : P1DiagIdx → CrossingKIdx) (shift : ℤ) :
    evalP1Emb R T emb shift 0 = 0 := by
  simp [evalP1Emb, TwistCol.ent, map_zero]

private lemma evalP1Emb_add (T : TwistCol.Data (E (p1PinFD R).toDGA) P1DiagIdx)
    (emb : P1DiagIdx → CrossingKIdx) (shift : ℤ) (x y) :
    evalP1Emb R T emb shift (x + y) = evalP1Emb R T emb shift x + evalP1Emb R T emb shift y := by
  simp only [evalP1Emb, TwistCol.ent_add, Pi.add_apply, map_add, Finset.sum_add_distrib]

private lemma evalP1Emb_neg (T : TwistCol.Data (E (p1PinFD R).toDGA) P1DiagIdx)
    (emb : P1DiagIdx → CrossingKIdx) (shift : ℤ) (x) :
    evalP1Emb R T emb shift (-x) = -evalP1Emb R T emb shift x := by
  simp only [evalP1Emb, show TwistCol.ent _ (-x) = -TwistCol.ent _ x from rfl, Pi.neg_apply,
    map_neg, Finset.sum_neg_distrib]

private lemma evalP1Emb_zsmul (T : TwistCol.Data (E (p1PinFD R).toDGA) P1DiagIdx)
    (emb : P1DiagIdx → CrossingKIdx) (shift : ℤ) (c : ℤ) (x) :
    evalP1Emb R T emb shift (c • x) = c • evalP1Emb R T emb shift x := by
  simp only [evalP1Emb, TwistCol.ent_zsmul, Pi.smul_apply, map_zsmul, Finset.smul_sum]

private lemma evalP1Emb_sum {ι : Type*} (s : Finset ι)
    (T : TwistCol.Data (E (p1PinFD R).toDGA) P1DiagIdx)
    (emb : P1DiagIdx → CrossingKIdx) (shift : ℤ) (f : ι → _) :
    evalP1Emb R T emb shift (∑ i ∈ s, f i) = ∑ i ∈ s, evalP1Emb R T emb shift (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [evalP1Emb_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, evalP1Emb_add, ih]

private lemma evalP1Emb_cut_e (T : TwistCol.Data (E (p1PinFD R).toDGA) P1DiagIdx)
    (emb : P1DiagIdx → CrossingKIdx) (shift : ℤ) (x) :
    crossingIdemRE R * evalP1Emb R T emb shift x = evalP1Emb R T emb shift x := by
  simp only [evalP1Emb, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  generalize TwistCol.ent _ x t = u
  induction u using Env.induction_pt (p1LocU R true) with
  | h0 => simp [map_zero]
  | hadd u₁ u₂ h₁ h₂ => simp only [map_add, mul_add, h₁, h₂]
  | hpt p q r s hr _ =>
    rw [envMap_pt, envAct_pt_of_mem _ _ _ ((crossingSuccInclUL R).map_grading p _ hr),
      mul_smul_comm, ← mul_assoc, ← mul_assoc, ← crossingSuccInclUL_comm_re R _,
      mul_assoc ((crossingSuccInclUL R).toAlgebraHom r),
      mul_assoc ((crossingSuccInclUL R).toAlgebraHom r), (crossingGenU_cut_re_rh R (emb t)).1,
      ← mul_assoc ((crossingSuccInclUL R).toAlgebraHom r)]

private lemma evalP1Emb_cut_h (T : TwistCol.Data (E (p1PinFD R).toDGA) P1DiagIdx)
    (emb : P1DiagIdx → CrossingKIdx) (shift : ℤ) (x) :
    evalP1Emb R T emb shift x * crossingIdemRH R = evalP1Emb R T emb shift x := by
  simp only [evalP1Emb, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  generalize TwistCol.ent _ x t = u
  induction u using Env.induction_pt (p1LocU R true) with
  | h0 => simp [map_zero]
  | hadd u₁ u₂ h₁ h₂ => simp only [map_add, add_mul, h₁, h₂]
  | hpt p q r s hr _ =>
    rw [envMap_pt, envAct_pt_of_mem _ _ _ ((crossingSuccInclUL R).map_grading p _ hr),
      smul_mul_assoc, mul_assoc ((crossingSuccInclUL R).toAlgebraHom r * crossingGenU R (emb t)),
      crossingSuccInclUL_comm_rh R _,
      ← mul_assoc ((crossingSuccInclUL R).toAlgebraHom r * crossingGenU R (emb t)),
      mul_assoc ((crossingSuccInclUL R).toAlgebraHom r), (crossingGenU_cut_re_rh R (emb t)).2,
      mul_assoc]

private lemma evalP1Emb_envSmul (T : TwistCol.Data (E (p1PinFD R).toDGA) P1DiagIdx)
    (emb : P1DiagIdx → CrossingKIdx) (shift : ℤ)
    {q : ℤ} (x : (TwistCol.module (TwistCol.push (envMap (p1LocUHom R true)) T)).M)
    (hx : x ∈ (TwistCol.module (TwistCol.push (envMap (p1LocUHom R true)) T)).grading q)
    (v : (E (p1LocU R true)).A) :
    let _ := (TwistCol.module (TwistCol.push (envMap (p1LocUHom R true)) T)).rmodule
    evalP1Emb R T emb shift (op v • x) =
      envAct (crossingShuffleU R) (q - shift) (evalP1Emb R T emb shift x)
        ((envMap (crossingSuccInclUL R)).toAlgebraHom v) := by
  simp only [evalP1Emb, TwistCol.ent_smul, map_mul, envAct_sum_w]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hxt := (envMap (crossingSuccInclUL R)).map_grading _ _ (hx t)
  have hm := envAct_mul (crossingShuffleU R) (T.deg t - shift) (crossingGenU R (emb t)) hxt
    ((envMap (crossingSuccInclUL R)).toAlgebraHom v)
  refine hm.trans ?_
  congr 1; congr 1; change T.deg t - shift + (q - T.deg t) = q - shift; ring

private lemma evalP1Emb_mem (T : TwistCol.Data (E (p1PinFD R).toDGA) P1DiagIdx)
    (emb : P1DiagIdx → CrossingKIdx) (shift : ℤ)
    (hdeg : ∀ t, (p1ConeData R).deg (emb t) = T.deg t - shift)
    {q : ℤ} (x : (TwistCol.module (TwistCol.push (envMap (p1LocUHom R true)) T)).M)
    (hx : x ∈ (TwistCol.module (TwistCol.push (envMap (p1LocUHom R true)) T)).grading q) :
    evalP1Emb R T emb shift x ∈ (crossingShuffleU R).grading (q - shift) := by
  refine Submodule.sum_mem _ fun t _ ↦ ?_
  have hgm : crossingGenU R (emb t) ∈ (crossingShuffleU R).grading (T.deg t - shift) := by
    rw [← hdeg t]; exact freeExtGen_mem (psShuffleUBasis R) (crossingFreeExtDataU R) (emb t)
  have hxt := (envMap (crossingSuccInclUL R)).map_grading _ _ (hx t)
  have hm := envAct_mem (crossingShuffleU R) hgm hxt
  exact (show (T.deg t - shift) + (q - T.deg t) = q - shift by ring) ▸ hm

private lemma evalP1Emb_bimLMul (T : TwistCol.Data (E (p1PinFD R).toDGA) P1DiagIdx)
    (emb : P1DiagIdx → CrossingKIdx) (shift : ℤ)
    {p q : ℤ} {u : (p1LocU R true).A} (hu : u ∈ (p1LocU R true).grading p)
    (x : (TwistCol.module (TwistCol.push (envMap (p1LocUHom R true)) T)).M)
    (hx : x ∈ (TwistCol.module (TwistCol.push (envMap (p1LocUHom R true)) T)).grading q) :
    (crossingSuccInclUL R).toAlgebraHom u * evalP1Emb R T emb shift x =
      ((shift * p).negOnePow : ℤ) • evalP1Emb R T emb shift (bimLMul _ q u x) := by
  rw [bimLMul_of_mem _ hu, evalP1Emb_zsmul, evalP1Emb_envSmul R T emb shift x hx, envMap_pt,
    envAct_pt_of_mem _ _ _ ((crossingSuccInclUL R).map_grading p _ hu), map_one, mul_one,
    smul_smul, smul_smul]
  have hs : ((shift * p).negOnePow : ℤ) * (((q * p).negOnePow : ℤ) * ((p * (q - shift)).negOnePow : ℤ)) = 1 := by
    rw [← Units.val_mul, ← Units.val_mul, ← Int.negOnePow_add, ← Int.negOnePow_add,
      show shift * p + (q * p + p * (q - shift)) = (q * p) + (q * p) by ring,
      Int.negOnePow_even _ ⟨q * p, rfl⟩, Units.val_one]
  rw [mul_assoc, hs, one_zsmul]

private lemma evalP1Emb_bimRMul (T : TwistCol.Data (E (p1PinFD R).toDGA) P1DiagIdx)
    (emb : P1DiagIdx → CrossingKIdx) (shift : ℤ)
    {q : ℤ} (x : (TwistCol.module (TwistCol.push (envMap (p1LocUHom R true)) T)).M)
    (hx : x ∈ (TwistCol.module (TwistCol.push (envMap (p1LocUHom R true)) T)).grading q)
    (v : (p1LocU R true).A) :
    evalP1Emb R T emb shift x * (crossingSuccInclUL R).toAlgebraHom v =
      evalP1Emb R T emb shift (bimRMul _ x v) := by
  rw [bimRMul, evalP1Emb_envSmul R T emb shift x hx, envMap_pt,
    envAct_pt_of_mem _ _ _ ((crossingSuccInclUL R).map_grading 0 _ (SetLike.one_mem_graded _)),
    map_one, one_mul, zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul]

private lemma evalP1Emb_d (T : TwistCol.Data (E (p1PinFD R).toDGA) P1DiagIdx)
    (emb : P1DiagIdx → CrossingKIdx) (shift : ℤ)
    (hdeg : ∀ t, (p1ConeData R).deg (emb t) = T.deg t - shift)
    (bdry : P1DiagIdx → (crossingShuffleU R).A)
    (hgen_d : ∀ t, (crossingShuffleU R).d (crossingGenU R (emb t)) =
      bdry t + (shift.negOnePow : ℤ) • ∑ r : P1DiagIdx,
        envAct (crossingShuffleU R) (T.deg r - shift) (crossingGenU R (emb r))
          ((envMap (crossingSuccInclUL R)).toAlgebraHom
            ((envMap (p1LocUHom R true)).toAlgebraHom (T.δ r t))))
    (x : (TwistCol.module (TwistCol.push (envMap (p1LocUHom R true)) T)).M) :
    (crossingShuffleU R).d (evalP1Emb R T emb shift x) =
      (shift.negOnePow : ℤ) • evalP1Emb R T emb shift ((TwistCol.module _).d x) +
      ∑ t : P1DiagIdx, envAct (crossingShuffleU R) (T.deg t - shift + 1) (bdry t)
        ((envMap (crossingSuccInclUL R)).toAlgebraHom
          (TwistCol.ent (TwistCol.push (envMap (p1LocUHom R true)) T) x t)) := by
  simp only [evalP1Emb, map_sum, Finset.smul_sum]
  rw [← Finset.sum_add_distrib]
  have hterm : ∀ t : P1DiagIdx,
      (crossingShuffleU R).d (envAct (crossingShuffleU R) (T.deg t - shift) (crossingGenU R (emb t))
        ((envMap (crossingSuccInclUL R)).toAlgebraHom (TwistCol.ent _ x t))) =
      envAct (crossingShuffleU R) (T.deg t - shift + 1) (bdry t)
        ((envMap (crossingSuccInclUL R)).toAlgebraHom (TwistCol.ent _ x t)) +
      (shift.negOnePow : ℤ) • (∑ r : P1DiagIdx,
        envAct (crossingShuffleU R) (T.deg r - shift) (crossingGenU R (emb r))
          ((envMap (crossingSuccInclUL R)).toAlgebraHom
            ((TwistCol.push (envMap (p1LocUHom R true)) T).δ r t * TwistCol.ent _ x t))) +
      (shift.negOnePow : ℤ) • (TwistCol.sgn T t •
        envAct (crossingShuffleU R) (T.deg t - shift) (crossingGenU R (emb t))
          ((envMap (crossingSuccInclUL R)).toAlgebraHom ((E (p1LocU R true)).d (TwistCol.ent _ x t)))) := by
    intro t
    have hgm : crossingGenU R (emb t) ∈ (crossingShuffleU R).grading (T.deg t - shift) := by
      rw [← hdeg t]; exact freeExtGen_mem (psShuffleUBasis R) (crossingFreeExtDataU R) (emb t)
    rw [envAct_d (crossingShuffleU R) hgm, hgen_d t, envAct_add_w, envAct_zsmul_w, envAct_sum_w,
      ← (envMap (crossingSuccInclUL R)).map_d]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (congrArg _ (Finset.sum_congr rfl fun r _ ↦ ?_))) ?_
    · rw [map_mul]
      have hδm := (envMap (crossingSuccInclUL R)).map_grading _ _
        ((envMap (p1LocUHom R true)).map_grading _ _ (T.δ_mem r t))
      have hm := envAct_mul (crossingShuffleU R) (T.deg r - shift) (crossingGenU R (emb r)) hδm
        ((envMap (crossingSuccInclUL R)).toAlgebraHom (TwistCol.ent _ x t))
      refine (?_ : _ = _).trans hm.symm
      congr 1; congr 1; ring
    · rw [smul_smul]
      congr 1
      simp only [TwistCol.sgn, ← Units.val_mul, ← Int.negOnePow_add]
      exact dl_negOnePow_eq ⟨-shift, by ring⟩
  have hA1 : ∑ t : P1DiagIdx, (crossingShuffleU R).d
      (envAct (crossingShuffleU R) (T.deg t - shift) (crossingGenU R (emb t))
        ((envMap (crossingSuccInclUL R)).toAlgebraHom (TwistCol.ent _ x t))) =
    (∑ t : P1DiagIdx, envAct (crossingShuffleU R) (T.deg t - shift + 1) (bdry t)
        ((envMap (crossingSuccInclUL R)).toAlgebraHom (TwistCol.ent _ x t))) +
    (shift.negOnePow : ℤ) • ∑ r : P1DiagIdx, ∑ t : P1DiagIdx,
      envAct (crossingShuffleU R) (T.deg r - shift) (crossingGenU R (emb r))
        ((envMap (crossingSuccInclUL R)).toAlgebraHom
          ((TwistCol.push (envMap (p1LocUHom R true)) T).δ r t * TwistCol.ent _ x t)) +
    (shift.negOnePow : ℤ) • ∑ t : P1DiagIdx, TwistCol.sgn T t •
      envAct (crossingShuffleU R) (T.deg t - shift) (crossingGenU R (emb t))
        ((envMap (crossingSuccInclUL R)).toAlgebraHom ((E (p1LocU R true)).d (TwistCol.ent _ x t))) := by
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.smul_sum]
    rw [Finset.sum_comm (f := fun t r ↦ envAct (crossingShuffleU R) (T.deg r - shift) (crossingGenU R (emb r))
      ((envMap (crossingSuccInclUL R)).toAlgebraHom
        ((TwistCol.push (envMap (p1LocUHom R true)) T).δ r t * TwistCol.ent _ x t)))]
  rw [Finset.sum_add_distrib, hA1]
  have hRHS : ∑ t : P1DiagIdx, (shift.negOnePow : ℤ) •
      envAct (crossingShuffleU R) (T.deg t - shift) (crossingGenU R (emb t))
        ((envMap (crossingSuccInclUL R)).toAlgebraHom (TwistCol.ent _ ((TwistCol.module _).d x) t)) =
    (shift.negOnePow : ℤ) • ∑ r : P1DiagIdx, ∑ t : P1DiagIdx,
      envAct (crossingShuffleU R) (T.deg r - shift) (crossingGenU R (emb r))
        ((envMap (crossingSuccInclUL R)).toAlgebraHom
          ((TwistCol.push (envMap (p1LocUHom R true)) T).δ r t * TwistCol.ent _ x t)) +
    (shift.negOnePow : ℤ) • ∑ t : P1DiagIdx, TwistCol.sgn T t •
      envAct (crossingShuffleU R) (T.deg t - shift) (crossingGenU R (emb t))
        ((envMap (crossingSuccInclUL R)).toAlgebraHom ((E (p1LocU R true)).d (TwistCol.ent _ x t))) := by
    simp_rw [TwistCol.ent_d, map_add, map_sum, map_zsmul, smul_add, Finset.sum_add_distrib,
      ← Finset.smul_sum]
    rfl
  rw [hRHS]; abel

/-- Embed a `TwistBim` matrix `X` over `p1SuccDataU R true` into `(TwistEnd.dga (p1SuccDataCU R)).A`
with the Koszul row sign `(-1)^{shift * j.deg}`. -/
def embedP1BimMat (T : TwistCol.Data (E (p1PinFD R).toDGA) P1DiagIdx)
    (emb : P1DiagIdx → CrossingKIdx) (shift : ℤ) {m : ℤ}
    (X : TwistBim (p1SuccDataU R true) (TwistCol.module (TwistCol.push (envMap (p1LocUHom R true)) T)) m) :
    (TwistEnd.dga (p1SuccDataCU R)).A :=
  ⟨Matrix.of fun j l ↦ ((shift * j.deg).negOnePow : ℤ) • evalP1Emb R T emb shift (X.val j l),
    fun j l ↦ by
      dsimp only [Matrix.of_apply]
      constructor
      · rw [mul_smul_comm]
        change ((shift * j.deg).negOnePow : ℤ) •
          ((crossingSuccInclUL R).toAlgebraHom ((p1SuccDataU R true).f j) *
            evalP1Emb R T emb shift (X.val j l)) = _
        rw [evalP1Emb_bimLMul R T emb shift ((p1SuccDataU R true).f_mem j) (X.val j l) (X.mem j l),
          mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul, X.cut_left]
      · rw [smul_mul_assoc]
        change ((shift * j.deg).negOnePow : ℤ) •
          (evalP1Emb R T emb shift (X.val j l) *
            (crossingSuccInclUL R).toAlgebraHom ((p1SuccDataU R true).f l)) = _
        rw [evalP1Emb_bimRMul R T emb shift (X.val j l) (X.mem j l), X.cut_right]⟩

private lemma embedP1BimMat_mem (T : TwistCol.Data (E (p1PinFD R).toDGA) P1DiagIdx)
    (emb : P1DiagIdx → CrossingKIdx) (shift : ℤ)
    (hdeg : ∀ t, (p1ConeData R).deg (emb t) = T.deg t - shift) {m : ℤ}
    (X : TwistBim (p1SuccDataU R true) (TwistCol.module (TwistCol.push (envMap (p1LocUHom R true)) T)) m) :
    embedP1BimMat R T emb shift X ∈ (TwistEnd.dga (p1SuccDataCU R)).grading (m - shift) := fun j l ↦ by
  refine zsmul_mem ?_ _
  have hm := evalP1Emb_mem R T emb shift hdeg (X.val j l) (X.mem j l)
  exact (show m + l.deg - j.deg - shift = (m - shift) + l.deg - j.deg by ring) ▸ hm

private lemma embedP1BimMat_envAct (T : TwistCol.Data (E (p1PinFD R).toDGA) P1DiagIdx)
    (emb : P1DiagIdx → CrossingKIdx) (shift : ℤ) {m : ℤ}
    (X : TwistBim (p1SuccDataU R true) (TwistCol.module (TwistCol.push (envMap (p1LocUHom R true)) T)) m)
    (u : (E (p1PinFD R).toDGA).A) (j l : SuccIdx) :
    TwistEnd.val (p1SuccDataCU R)
      (envAct (TwistEnd.dga (p1SuccDataCU R)) (m - shift) (embedP1BimMat R T emb shift X)
        ((envMap (crossingSuccRhoA R)).toAlgebraHom u)) j l =
    ((shift * j.deg).negOnePow : ℤ) • evalP1Emb R T emb shift
      (TwistBim.envActEntry (p1SuccDataU R true) _ X j l
        ((envMap ((p1SuccHom R true).comp (p1LocVHom R true) :
          (p1PinFD R).toDGA.Hom (TwistEnd.dga (p1SuccDataU R true)))).toAlgebraHom u)) := by
  let ρ0 : (p1PinFD R).toDGA.Hom (TwistEnd.dga (p1SuccDataU R true)) :=
    (p1SuccHom R true).comp (p1LocVHom R true)
  induction u using Env.induction_pt (p1PinFD R).toDGA with
  | h0 => simp [map_zero, evalP1Emb_zero]; rfl
  | hadd u₁ u₂ h₁ h₂ =>
    simp only [map_add, evalP1Emb_add, smul_add]
    exact (congrArg₂ (· + ·) h₁ h₂)
  | hpt p q r s hr hs =>
    rw [envMap_pt, envMap_pt,
      envAct_pt_of_mem _ _ _ ((crossingSuccRhoA R).map_grading p _ hr),
      TwistBim.envActEntry_pt,
      Env.tw_of_mem (TwistEnd.dga (p1SuccDataU R true)) m (ρ0.map_grading p _ hr)]
    have hsm : ∀ (c : ℤ) (M : (TwistEnd.dga (p1SuccDataU R true)).A) (u v),
        TwistEnd.val (p1SuccDataU R true) (c • M) u v = c • TwistEnd.val (p1SuccDataU R true) M u v :=
      fun _ _ _ _ ↦ rfl
    have hsm2 : ∀ (c : ℤ) (M : (TwistEnd.dga (p1SuccDataCU R)).A),
        TwistEnd.val (p1SuccDataCU R) (c • M) j l = c • TwistEnd.val (p1SuccDataCU R) M j l :=
      fun _ _ ↦ rfl
    rw [hsm2, dl_te_val_mul, Finset.smul_sum]
    simp_rw [dl_te_val_mul, Finset.sum_mul, Finset.smul_sum, evalP1Emb_sum, hsm]
    refine Finset.sum_comm.trans ((Finset.sum_congr rfl fun a _ ↦
      Finset.sum_congr rfl fun b _ ↦ ?_).trans (by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.smul_sum]))
    change ((p * (m - shift)).negOnePow : ℤ) •
      ((crossingSuccInclUL R).toAlgebraHom (TwistEnd.val (p1SuccDataU R true) (ρ0.toAlgebraHom r) j a) *
        (((shift * a.deg).negOnePow : ℤ) • evalP1Emb R T emb shift (X.val a b)) *
        (crossingSuccInclUL R).toAlgebraHom (TwistEnd.val (p1SuccDataU R true) (ρ0.toAlgebraHom s) b l)) = _
    rw [mul_smul_comm, smul_mul_assoc,
      evalP1Emb_bimLMul R T emb shift (ρ0.map_grading p _ hr j a) (X.val a b) (X.mem a b),
      smul_mul_assoc, evalP1Emb_bimRMul R T emb shift _ (bimLMul_mem _ (ρ0.map_grading p _ hr j a) (X.mem a b)),
      bimLMul_zsmul_left, bimRMul_zsmul_left, evalP1Emb_zsmul,
      smul_smul, smul_smul, smul_smul]
    congr 1
    rw [← Units.val_mul, ← Units.val_mul, ← Units.val_mul, ← Int.negOnePow_add, ← Int.negOnePow_add,
      ← Int.negOnePow_add]
    exact dl_negOnePow_eq ⟨shift * (a.deg - j.deg), by
      change p * (m - shift) + shift * a.deg + shift * (p + a.deg - j.deg) - (shift * j.deg + p * m) = _
      ring⟩

private lemma embedP1BimMat_d (T : TwistCol.Data (E (p1PinFD R).toDGA) P1DiagIdx)
    (emb : P1DiagIdx → CrossingKIdx) (shift : ℤ)
    (hdeg : ∀ t, (p1ConeData R).deg (emb t) = T.deg t - shift)
    (bdry : P1DiagIdx → (crossingShuffleU R).A)
    (hgen_d : ∀ t, (crossingShuffleU R).d (crossingGenU R (emb t)) =
      bdry t + (shift.negOnePow : ℤ) • ∑ r : P1DiagIdx,
        envAct (crossingShuffleU R) (T.deg r - shift) (crossingGenU R (emb r))
          ((envMap (crossingSuccInclUL R)).toAlgebraHom
            ((envMap (p1LocUHom R true)).toAlgebraHom (T.δ r t))))
    {m : ℤ}
    (X : TwistBim (p1SuccDataU R true) (TwistCol.module (TwistCol.push (envMap (p1LocUHom R true)) T)) m)
    (j l : SuccIdx) :
    TwistEnd.val (p1SuccDataCU R) ((TwistEnd.dga (p1SuccDataCU R)).d (embedP1BimMat R T emb shift X)) j l =
      ((shift.negOnePow : ℤ) * ((shift * j.deg).negOnePow : ℤ)) •
        evalP1Emb R T emb shift ((TwistBim.d X).val j l) +
      ((j.deg + shift * j.deg).negOnePow : ℤ) • ∑ t : P1DiagIdx,
        envAct (crossingShuffleU R) (T.deg t - shift + 1) (bdry t)
          ((envMap (crossingSuccInclUL R)).toAlgebraHom (TwistCol.ent _ (X.val j l) t)) := by
  rw [show (TwistEnd.dga (p1SuccDataCU R)).d (embedP1BimMat R T emb shift X) =
      TwistEnd.dLin (p1SuccDataCU R) (embedP1BimMat R T emb shift X) from rfl,
    TwistEnd.val_dLin_homog (p1SuccDataCU R) (embedP1BimMat_mem R T emb shift hdeg X) j l]
  have hL : ∀ i : SuccIdx, TwistCol.sgn (p1SuccDataCU R) j = TwistCol.sgn (p1SuccDataU R true) j := fun _ ↦ rfl
  change ∑ i, (crossingSuccInclUL R).toAlgebraHom ((p1SuccDataU R true).δ j i) *
      (((shift * i.deg).negOnePow : ℤ) • evalP1Emb R T emb shift (X.val i l)) +
    TwistCol.sgn (p1SuccDataU R true) j •
      (crossingShuffleU R).d (((shift * j.deg).negOnePow : ℤ) • evalP1Emb R T emb shift (X.val j l)) -
    ((m - shift).negOnePow : ℤ) • ∑ i,
      (((shift * j.deg).negOnePow : ℤ) • evalP1Emb R T emb shift (X.val j i)) *
        (crossingSuccInclUL R).toAlgebraHom ((p1SuccDataU R true).δ i l) = _
  simp only [TwistBim.d, sub_eq_add_neg, evalP1Emb_add, evalP1Emb_sum, evalP1Emb_neg,
    evalP1Emb_zsmul, mul_smul_comm, smul_mul_assoc, map_zsmul, evalP1Emb_d R T emb shift hdeg bdry hgen_d,
    smul_add, smul_neg, smul_smul, Finset.smul_sum]
  have hA : ∀ i, ((shift * i.deg).negOnePow : ℤ) •
      ((crossingSuccInclUL R).toAlgebraHom ((p1SuccDataU R true).δ j i) *
        evalP1Emb R T emb shift (X.val i l)) =
      ((shift.negOnePow : ℤ) * ((shift * j.deg).negOnePow : ℤ)) •
        evalP1Emb R T emb shift (bimLMul _ (m + l.deg - i.deg) ((p1SuccDataU R true).δ j i) (X.val i l)) := fun i ↦ by
    rw [evalP1Emb_bimLMul R T emb shift ((p1SuccDataU R true).δ_mem j i) (X.val i l) (X.mem i l),
      smul_smul]
    congr 1
    rw [← Units.val_mul, ← Units.val_mul, ← Int.negOnePow_add, ← Int.negOnePow_add]
    exact dl_negOnePow_eq ⟨shift * (i.deg - j.deg), by change shift * i.deg + shift * (i.deg - j.deg + 1) - (shift + shift * j.deg) = _; ring⟩
  have hC : ∀ i, (((m - shift).negOnePow : ℤ) * ((shift * j.deg).negOnePow : ℤ)) •
      (evalP1Emb R T emb shift (X.val j i) *
        (crossingSuccInclUL R).toAlgebraHom ((p1SuccDataU R true).δ i l)) =
      ((shift.negOnePow : ℤ) * ((shift * j.deg).negOnePow : ℤ) * (m.negOnePow : ℤ)) •
        evalP1Emb R T emb shift (bimRMul _ (X.val j i) ((p1SuccDataU R true).δ i l)) := fun i ↦ by
    rw [evalP1Emb_bimRMul R T emb shift (X.val j i) (X.mem j i)]
    congr 1
    rw [← Units.val_mul, ← Units.val_mul, ← Units.val_mul, ← Int.negOnePow_add,
      ← Int.negOnePow_add, ← Int.negOnePow_add]
    exact dl_negOnePow_eq ⟨-shift, by ring⟩
  have hB1 : (TwistCol.sgn (p1SuccDataU R true) j) * (((shift * j.deg).negOnePow : ℤ) * (shift.negOnePow : ℤ)) =
      (shift.negOnePow : ℤ) * ((shift * j.deg).negOnePow : ℤ) * (TwistCol.sgn (p1SuccDataU R true) j) := by ring
  have hB2 : (TwistCol.sgn (p1SuccDataU R true) j) * ((shift * j.deg).negOnePow : ℤ) =
      ((j.deg + shift * j.deg).negOnePow : ℤ) := by
    simp only [TwistCol.sgn, ← Units.val_mul, ← Int.negOnePow_add]; rfl
  rw [← sub_eq_add_neg m shift, Finset.sum_congr rfl fun i _ ↦ hA i,
    Finset.sum_congr rfl fun i _ ↦ hC i, hB1, hB2]
  have hre : ∀ a b c d : (crossingShuffleU R).A, (a + (b + d)) + -c = (a + b + -c) + d :=
    fun _ _ _ _ ↦ by abel
  exact hre _ _ _ _

private lemma embedP1BimMat_gen (T : TwistCol.Data (E (p1PinFD R).toDGA) P1DiagIdx)
    (emb : P1DiagIdx → CrossingKIdx) (shift : ℤ) (a b : SuccIdx) (s₀ : P1DiagIdx)
    (hda : a.deg = 0)
    (hx : TwistCol.gen (TwistCol.push (envMap (p1LocUHom R true)) T) s₀ ∈
      (TwistCol.module _).grading (T.deg s₀ + b.deg - a.deg))
    (hf : T.f s₀ = Env.pt (p1PinFD R).toDGA ((p1PinFD R).idem (crossingKLeft1 (emb s₀)))
      ((p1PinFD R).idem (crossingKRight1 (emb s₀)))) :
    embedP1BimMat R T emb shift
      (TwistBim.single (p1SuccDataU R true) _ a b (TwistCol.gen _ s₀) hx) =
      crossingSuccGenMat R a b (crossingGenU R (emb s₀)) := by
  refine TwistEnd.ext (p1SuccDataCU R) fun j l ↦ ?_
  change ((shift * j.deg).negOnePow : ℤ) • evalP1Emb R T emb shift
      (if j = a ∧ l = b then _ else 0) =
    if j = a ∧ l = b then (p1SuccDataCU R).f a * crossingGenU R (emb s₀) * (p1SuccDataCU R).f b else 0
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    rw [hda, mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul]
    simp only [evalP1Emb, TwistCol.ent_smul, TwistCol.ent_gen]
    rw [Finset.sum_eq_single s₀ (fun t _ ht ↦ by simp [Pi.single_eq_of_ne ht]) (by simp),
      Pi.single_eq_same]
    have htf : (envMap (p1LocUHom R true)).toAlgebraHom (T.f s₀) =
        Env.pt (p1LocU R true)
          ((p1LocUHom R true).toAlgebraHom (eP1 (withPin := true) R (crossingKLeft1 (emb s₀))))
          ((p1LocUHom R true).toAlgebraHom (eP1 (withPin := true) R (crossingKRight1 (emb s₀)))) := by
      rw [hf]; exact p1LocUHom_envMap_pt R _ _
    have heL : (p1LocUHom R true).toAlgebraHom (eP1 (withPin := true) R (crossingKLeft1 (emb s₀))) ∈
        (p1LocU R true).grading 0 := (p1LocUHom R true).map_grading 0 _ (eP1_mem R _)
    have heR : (p1LocUHom R true).toAlgebraHom (eP1 (withPin := true) R (crossingKRight1 (emb s₀))) ∈
        (p1LocU R true).grading 0 := (p1LocUHom R true).map_grading 0 _ (eP1_mem R _)
    have hmul0 : (crossingSuccInclUL R).toAlgebraHom
        ((p1SuccDataU R true).f j * (p1LocUHom R true).toAlgebraHom (eP1 (withPin := true) R (crossingKLeft1 (emb s₀)))) ∈
        (crossingShuffleU R).grading 0 :=
      (crossingSuccInclUL R).map_grading 0 _ (by simpa using SetLike.mul_mem_graded ((p1SuccDataU R true).f_mem j) heL)
    change envAct (crossingShuffleU R) (T.deg s₀ - shift) (crossingGenU R (emb s₀))
      ((envMap (crossingSuccInclUL R)).toAlgebraHom
        ((envMap (p1LocUHom R true)).toAlgebraHom (T.f s₀) *
          Env.pt (p1LocU R true) ((p1SuccDataU R true).f j) ((p1SuccDataU R true).f l))) = _
    rw [htf, Env.pt_mul_of_zero _ heL heR, envMap_pt, envAct_pt_of_mem _ _ _ hmul0,
      zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul, map_mul, map_mul,
      mul_assoc ((crossingSuccInclUL R).toAlgebraHom ((p1SuccDataU R true).f j)),
      mul_assoc ((crossingSuccInclUL R).toAlgebraHom ((p1SuccDataU R true).f j)),
      crossingGenU_cut_ul_left R (emb s₀),
      ← mul_assoc (crossingGenU R (emb s₀)),
      crossingGenU_cut_ul_right R (emb s₀), ← mul_assoc]
    rfl
  · rw [evalP1Emb_zero, smul_zero]

private lemma p1SuccDelta_e_left (l : SuccIdx) : (p1SuccDataCU R).δ .e l = 0 := by
  change (crossingSuccInclUL R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom (p1SuccDelta R true .e l)) = 0
  have h : p1SuccDelta R true .e l = 0 := by cases l <;> rfl
  rw [h, map_zero, map_zero]

private lemma p1SuccDelta_h_right (j : SuccIdx) : (p1SuccDataCU R).δ j .h = 0 := by
  change (crossingSuccInclUL R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom (p1SuccDelta R true j .h)) = 0
  have h : p1SuccDelta R true j .h = 0 := by cases j <;> rfl
  rw [h, map_zero, map_zero]

private lemma p1SuccDelta_h_left (l : SuccIdx) : (p1SuccDataCU R).δ .h l = 0 := by
  change (crossingSuccInclUL R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom (p1SuccDelta R true .h l)) = 0
  have h : p1SuccDelta R true .h l = 0 := by cases l <;> rfl
  rw [h, map_zero, map_zero]

private lemma p1SuccDelta_e_right (j : SuccIdx) : (p1SuccDataCU R).δ j .e = 0 := by
  change (crossingSuccInclUL R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom (p1SuccDelta R true j .e)) = 0
  have h : p1SuccDelta R true j .e = 0 := by cases j <;> rfl
  rw [h, map_zero, map_zero]

private lemma crossingSuccRhoA_idem (k : Fin 8) (j i : SuccIdx) :
    TwistEnd.val (p1SuccDataCU R) ((crossingSuccRhoA R).toAlgebraHom ((p1PinFD R).idem k)) j i =
      if j = i ∧ j.vert = k then (p1SuccDataCU R).f j else 0 := by
  change (crossingSuccInclUL R).toAlgebraHom
    (TwistEnd.val (p1SuccDataU R true) ((p1SuccHom R true).toAlgebraHom
      ((p1LocVHom R true).toAlgebraHom (eP1 (withPin := true) R k))) j i) = _
  rw [show TwistEnd.val (p1SuccDataU R true) ((p1SuccHom R true).toAlgebraHom
      ((p1LocVHom R true).toAlgebraHom (eP1 (withPin := true) R k))) j i =
      if j = i ∧ j.vert = k then (p1SuccDataU R true).f j else 0 from p1SuccHom_idem R true k j i]
  split_ifs
  · rfl
  · exact map_zero _

private lemma crossingSuccRhoA_t (j i : SuccIdx) :
    TwistEnd.val (p1SuccDataCU R) ((crossingSuccRhoA R).toAlgebraHom (p1T R)) j i =
      if j = .e ∧ i = .h then (crossingSuccInclUL R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom (p1T R)) else 0 := by
  change (crossingSuccInclUL R).toAlgebraHom
    (TwistEnd.val (p1SuccDataU R true) ((p1SuccHom R true).toAlgebraHom
      ((p1LocVHom R true).toAlgebraHom (at_ R))) j i) = _
  rw [p1SuccHom_t R true]
  change (crossingSuccInclUL R).toAlgebraHom
    ((p1LocUHom R true).toAlgebraHom (sVal R (sSingle R .e .h (at_ R)) j i)) = _
  rw [val_sSingle_spec (a := .e) (b := .h) R (c0_t (withPin := true) R).spec]
  split_ifs
  · rfl
  · simp

private lemma crossingGenU_d_cone (x : CrossingKIdx) :
    (crossingShuffleU R).d (crossingGenU R x) =
      (if x = .xy then (crossingShuffleUInclC R).toAlgebraHom ((psShuffleUHom R).toAlgebraHom (psOmega R)) else 0) +
      ∑ y : CrossingKIdx, envAct (crossingShuffleU R) ((p1ConeData R).deg y) (crossingGenU R y)
        ((envMap (crossingSuccInclUL R)).toAlgebraHom
          ((envMap (p1LocUHom R true)).toAlgebraHom ((p1ConeData R).δ y x))) := by
  refine (freeExtGen_d (psShuffleUBasis R) (crossingFreeExtDataU R) x).trans ?_
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun y _ ↦ envAct_crossingGenU_slice R y _)
  change (crossingShuffleUInclC R).toAlgebraHom ((psShuffleUHom R).toAlgebraHom (crossingKOmega R x)) = _
  simp only [crossingKOmega]; split_ifs <;> simp

private lemma envAct_crossingGenU_idem (y : CrossingKIdx) :
    envAct (crossingShuffleU R) ((p1ConeData R).deg y) (crossingGenU R y)
      ((envMap (crossingSuccInclUL R)).toAlgebraHom
        ((envMap (p1LocUHom R true)).toAlgebraHom
          (Env.pt (p1PinFD R).toDGA ((p1PinFD R).idem (crossingKLeft1 y))
            ((p1PinFD R).idem (crossingKRight1 y))))) = crossingGenU R y := by
  have hpt : (envMap (crossingSuccInclUL R)).toAlgebraHom
      ((envMap (p1LocUHom R true)).toAlgebraHom
        (Env.pt (p1PinFD R).toDGA ((p1PinFD R).idem (crossingKLeft1 y))
          ((p1PinFD R).idem (crossingKRight1 y)))) =
      Env.pt (crossingShuffleU R)
        ((crossingSuccInclUL R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom (eP1 (withPin := true) R (crossingKLeft1 y))))
        ((crossingSuccInclUL R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom (eP1 (withPin := true) R (crossingKRight1 y)))) := by
          rw [p1LocUHom_envMap_pt R]; exact envMap_pt (crossingSuccInclUL R) _ _
  rw [hpt, envAct_pt_of_mem _ _ _
      ((crossingSuccInclUL R).map_grading 0 _ ((p1LocUHom R true).map_grading 0 _ (eP1_mem R _))),
    zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul,
    crossingGenU_cut_ul_left R y, crossingGenU_cut_ul_right R y]

private lemma single_gen_mem (y : CrossingKIdx) (a b : SuccIdx)
    (hda : a.deg = 0) (hdb : b.deg = 0) :
    crossingSuccGenMat R a b (crossingGenU R y) ∈
      (TwistEnd.dga (p1SuccDataCU R)).grading ((p1ConeData R).deg y) := by
  intro j' i'
  change (if j' = a ∧ i' = b then _ else 0) ∈ _
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    have hgm := freeExtGen_mem (psShuffleUBasis R) (crossingFreeExtDataU R) y
    have hdeg : 0 + (p1ConeData R).deg y + 0 = (p1ConeData R).deg y + (p1SuccDataCU R).deg i' - (p1SuccDataCU R).deg j' := by
      change 0 + _ + 0 = _ + i'.deg - j'.deg; omega
    exact hdeg ▸ SetLike.mul_mem_graded (SetLike.mul_mem_graded ((p1SuccDataCU R).f_mem j') hgm) ((p1SuccDataCU R).f_mem i')
  · exact Submodule.zero_mem _

private lemma single_gen_d (y : CrossingKIdx) (a b : SuccIdx)
    (hda : a.deg = 0) (hdb : b.deg = 0)
    (hδ_in_a : ∀ j, (p1SuccDataCU R).δ j a = 0) (hδ_out_b : ∀ l, (p1SuccDataCU R).δ b l = 0)
    (j l : SuccIdx) :
    TwistEnd.val (p1SuccDataCU R)
      ((TwistEnd.dga (p1SuccDataCU R)).d (crossingSuccGenMat R a b (crossingGenU R y))) j l =
    if j = a ∧ l = b then
      (p1SuccDataCU R).f a * (crossingShuffleU R).d (crossingGenU R y) * (p1SuccDataCU R).f b
    else 0 := by
  have hm := single_gen_mem R y a b hda hdb
  rw [show (TwistEnd.dga (p1SuccDataCU R)).d _ = TwistEnd.dLin (p1SuccDataCU R) _ from rfl,
    TwistEnd.val_dLin_homog (p1SuccDataCU R) hm j l]
  have hs1 : ∑ i, (p1SuccDataCU R).δ j i *
      TwistEnd.val (p1SuccDataCU R) (crossingSuccGenMat R a b (crossingGenU R y)) i l = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      by_cases hi : i = a ∧ l = b
      · rw [hi.1, hδ_in_a j, zero_mul]
      · change _ * (if i = a ∧ l = b then _ else 0) = 0; rw [ite_eq_right hi, mul_zero]
  have hs2 : ∑ i, TwistEnd.val (p1SuccDataCU R) (crossingSuccGenMat R a b (crossingGenU R y)) j i *
      (p1SuccDataCU R).δ i l = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      by_cases hi : j = a ∧ i = b
      · rw [hi.2, hδ_out_b l, mul_zero]
      · change (if j = a ∧ i = b then _ else 0) * _ = 0; rw [ite_eq_right hi, zero_mul]
  rw [hs1, hs2, zero_add, smul_zero, sub_zero]
  change TwistCol.sgn (p1SuccDataCU R) j •
    (crossingShuffleU R).d (if j = a ∧ l = b then (p1SuccDataCU R).f a * crossingGenU R y * (p1SuccDataCU R).f b else 0) = _
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    rw [show TwistCol.sgn (p1SuccDataCU R) j = 1 from by change ((j.deg).negOnePow : ℤ) = 1; rw [hda]; rfl,
      one_zsmul]
    have hgm := freeExtGen_mem (psShuffleUBasis R) (crossingFreeExtDataU R) y
    have hfl := (p1SuccDataCU R).f_mem j
    have hfr := (p1SuccDataCU R).f_mem l
    rw [(crossingShuffleU R).leibniz _ 0 _ _ (SetLike.mul_mem_graded hfl hgm) hfr,
      (crossingShuffleU R).leibniz 0 _ _ _ hfl hgm,
      (p1SuccDataCU R).f_d j, (p1SuccDataCU R).f_d l, zero_mul, zero_add, mul_zero, smul_zero,
      add_zero, Int.negOnePow_zero, Units.val_one, one_zsmul]
  · rw [map_zero, smul_zero]

private lemma single_gen_cut_e_h (y : CrossingKIdx) (a b : SuccIdx)
    (j₁ i₁ : SuccIdx) :
    crossingIdemRE R * TwistEnd.val (p1SuccDataCU R) (crossingSuccGenMat R a b (crossingGenU R y)) j₁ i₁ =
      TwistEnd.val (p1SuccDataCU R) (crossingSuccGenMat R a b (crossingGenU R y)) j₁ i₁ ∧
    TwistEnd.val (p1SuccDataCU R) (crossingSuccGenMat R a b (crossingGenU R y)) j₁ i₁ * crossingIdemRH R =
      TwistEnd.val (p1SuccDataCU R) (crossingSuccGenMat R a b (crossingGenU R y)) j₁ i₁ := by
  change crossingIdemRE R * (if j₁ = a ∧ i₁ = b then _ else 0) = _ ∧
    (if j₁ = a ∧ i₁ = b then _ else 0) * crossingIdemRH R = _
  split_ifs
  · refine ⟨?_, ?_⟩
    · change crossingIdemRE R * ((p1SuccDataCU R).f a * crossingGenU R y * (p1SuccDataCU R).f b) =
        if j₁ = a ∧ i₁ = b then (p1SuccDataCU R).f a * crossingGenU R y * (p1SuccDataCU R).f b else 0
      rw [ite_eq_left ‹_›,
        show (p1SuccDataCU R).f a = (crossingSuccInclUL R).toAlgebraHom ((p1SuccDataU R true).f a) from rfl,
        ← mul_assoc, ← mul_assoc, ← crossingSuccInclUL_comm_re R _,
        mul_assoc ((crossingSuccInclUL R).toAlgebraHom _),
        mul_assoc ((crossingSuccInclUL R).toAlgebraHom _), (crossingGenU_cut_re_rh R y).1,
        ← mul_assoc ((crossingSuccInclUL R).toAlgebraHom _)]
    · change ((p1SuccDataCU R).f a * crossingGenU R y * (p1SuccDataCU R).f b) * crossingIdemRH R =
        if j₁ = a ∧ i₁ = b then (p1SuccDataCU R).f a * crossingGenU R y * (p1SuccDataCU R).f b else 0
      rw [ite_eq_left ‹_›,
        show (p1SuccDataCU R).f b = (crossingSuccInclUL R).toAlgebraHom ((p1SuccDataU R true).f b) from rfl,
        mul_assoc, crossingSuccInclUL_comm_rh R _,
        ← mul_assoc ((p1SuccDataCU R).f a * crossingGenU R y),
        mul_assoc ((p1SuccDataCU R).f a), (crossingGenU_cut_re_rh R y).2, mul_assoc]
  · refine ⟨?_, ?_⟩
    · change crossingIdemRE R * 0 = if j₁ = a ∧ i₁ = b then _ else 0; rw [ite_eq_right ‹_›, mul_zero]
    · change 0 * crossingIdemRH R = if j₁ = a ∧ i₁ = b then _ else 0; rw [ite_eq_right ‹_›, zero_mul]

set_option maxHeartbeats 1200000 in
private lemma embedP1BimMat_cut_e (T : TwistCol.Data (E (p1PinFD R).toDGA) P1DiagIdx)
    (emb : P1DiagIdx → CrossingKIdx) (shift : ℤ) {m : ℤ}
    (X : TwistBim (p1SuccDataU R true) (TwistCol.module (TwistCol.push (envMap (p1LocUHom R true)) T)) m)
    (j₁ i₁ : SuccIdx) :
    crossingIdemRE R * TwistEnd.val (p1SuccDataCU R) (embedP1BimMat R T emb shift X) j₁ i₁ =
      TwistEnd.val (p1SuccDataCU R) (embedP1BimMat R T emb shift X) j₁ i₁ :=
  (mul_smul_comm ((shift * j₁.deg).negOnePow : ℤ) _ _).trans (congrArg _ (evalP1Emb_cut_e R T emb shift _))

private lemma embedP1BimMat_cut_h (T : TwistCol.Data (E (p1PinFD R).toDGA) P1DiagIdx)
    (emb : P1DiagIdx → CrossingKIdx) (shift : ℤ) {m : ℤ}
    (X : TwistBim (p1SuccDataU R true) (TwistCol.module (TwistCol.push (envMap (p1LocUHom R true)) T)) m)
    (j₁ i₁ : SuccIdx) :
    TwistEnd.val (p1SuccDataCU R) (embedP1BimMat R T emb shift X) j₁ i₁ * crossingIdemRH R =
      TwistEnd.val (p1SuccDataCU R) (embedP1BimMat R T emb shift X) j₁ i₁ :=
  (smul_mul_assoc ((shift * j₁.deg).negOnePow : ℤ) _ _).trans (congrArg _ (evalP1Emb_cut_h R T emb shift _))

/-- Generator assignment for `crossingP1LiftOfDiag`. -/
def crossingP1LiftN (L : P1DiagLift R) (LD : P1DiagDualLift R) :
    CrossingKIdx → (TwistEnd.dga (p1SuccDataCU R)).A
  | .xy => crossingSuccGenMat R .e .h (crossingGenU R .xy)
  | .yy => crossingSuccGenMat R .h .h (crossingGenU R .yy)
  | .b0 s => embedP1BimMat R (p1DiagResDualData R) .b0 3 (LD.toLift.κ s)
  | .b1 s => embedP1BimMat R (p1DiagResData R) .b1 0 (L.toLift.κ s)
  | .b2 s => embedP1BimMat R (p1DiagResDualData R) .b2 1 (LD.toLift.κ s)
  | .b3 s => embedP1BimMat R (p1DiagResData R) .b3 (-2) (L.toLift.κ s)
  | .b4 s => embedP1BimMat R (p1DiagResDualData R) .b4 (-1) (LD.toLift.κ s)
  | .b5 => crossingSuccGenMat R .h .e (crossingGenU R .b5)

set_option maxHeartbeats 1200000 in
lemma crossingP1LiftOfDiag_aux (L : P1DiagLift R) (LD : P1DiagDualLift R) :
    (∀ i, crossingP1LiftN R L LD i ∈ (TwistEnd.dga (p1SuccDataCU R)).grading ((p1ConeData R).deg i)) ∧
    (∀ i j₁ i₁, crossingIdemRE R * TwistEnd.val (p1SuccDataCU R) (crossingP1LiftN R L LD i) j₁ i₁ =
      TwistEnd.val (p1SuccDataCU R) (crossingP1LiftN R L LD i) j₁ i₁) ∧
    (∀ i j₁ i₁, TwistEnd.val (p1SuccDataCU R) (crossingP1LiftN R L LD i) j₁ i₁ * crossingIdemRH R =
      TwistEnd.val (p1SuccDataCU R) (crossingP1LiftN R L LD i) j₁ i₁) ∧
    (∀ i, (crossingSuccRhoA R).toAlgebraHom ((p1PinFD R).idem (crossingKLeft1 i : Fin 8)) *
      crossingP1LiftN R L LD i = crossingP1LiftN R L LD i) ∧
    (∀ i, crossingP1LiftN R L LD i *
      (crossingSuccRhoA R).toAlgebraHom ((p1PinFD R).idem (crossingKRight1 i : Fin 8)) =
      crossingP1LiftN R L LD i) ∧
    (∀ i, (TwistEnd.dga (p1SuccDataCU R)).d (crossingP1LiftN R L LD i) =
      ((if i = .xy then
        TwistEnd.single (p1SuccDataCU R) .e .h
          ((crossingShuffleUInclC R).toAlgebraHom ((psShuffleUHom R).toAlgebraHom (psOmega R)))
      else 0) : (TwistEnd.dga (p1SuccDataCU R)).A) +
      ∑ j, envAct (TwistEnd.dga (p1SuccDataCU R)) ((p1ConeData R).deg j) (crossingP1LiftN R L LD j)
        ((envMap (crossingSuccRhoA R)).toAlgebraHom ((p1ConeData R).δ j i))) := by
  let N := crossingP1LiftN R L LD
  have hρ_single : ∀ (a b : SuccIdx) (x : (crossingShuffleU R).A) (r s : (p1PinFD R).toDGA.A),
      envAct (TwistEnd.dga (p1SuccDataCU R)) 0 (crossingSuccGenMat R a b x)
        ((envMap (crossingSuccRhoA R)).toAlgebraHom (Env.pt (p1PinFD R).toDGA r s)) =
      (crossingSuccRhoA R).toAlgebraHom r * crossingSuccGenMat R a b x * (crossingSuccRhoA R).toAlgebraHom s := by
    intro a b x r s; rw [envMap_pt, envAct_pt_of_even _ ⟨0, by ring⟩]
  have hsingle_env_tt : ∀ (d : ℤ) (y : CrossingKIdx) (j l : SuccIdx),
      TwistEnd.val (p1SuccDataCU R)
        (envAct (TwistEnd.dga (p1SuccDataCU R)) d (crossingSuccGenMat R .h .e (crossingGenU R y))
          ((envMap (crossingSuccRhoA R)).toAlgebraHom (p1PtTT R))) j l =
      if j = .e ∧ l = .h then
        (crossingSuccInclUL R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom (p1T R)) *
          ((p1SuccDataCU R).f .h * crossingGenU R y * (p1SuccDataCU R).f .e) *
          (crossingSuccInclUL R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom (p1T R))
      else 0 := by
    intro d y j l
    rw [envMap_pt, envAct_pt_of_mem _ _ _ ((crossingSuccRhoA R).map_grading 0 _ (p1T_mem_grading R)),
      zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul, dl_te_val_mul,
      Finset.sum_eq_single .e (fun r _ hr ↦ by rw [crossingSuccRhoA_t R r l, ite_eq_right (fun h ↦ hr h.1), mul_zero]) (by simp),
      dl_te_val_mul,
      Finset.sum_eq_single .h (fun r _ hr ↦ by rw [crossingSuccRhoA_t R j r, ite_eq_right (fun h ↦ hr h.2), zero_mul]) (by simp),
      crossingSuccRhoA_t R j .h, crossingSuccRhoA_t R .e l]
    change (if j = .e ∧ SuccIdx.h = .h then _ else 0) *
      (if SuccIdx.h = .h ∧ SuccIdx.e = .e then _ else 0) *
      (if SuccIdx.e = .e ∧ l = .h then _ else 0) = _
    by_cases h : j = .e ∧ l = .h
    · simp only [h.1, h.2, and_self, ite_true]
      refine congrArg (· * _) (congrArg (_ * ·) ?_)
      change (if SuccIdx.h = .h ∧ SuccIdx.e = .e then _ else 0) = _
      exact ite_eq_left ⟨rfl, rfl⟩
    · by_cases hj : j = .e
      · simp [hj, show l ≠ .h from fun hl ↦ h ⟨hj, hl⟩, ite_eq_right h]
      · simp [hj, ite_eq_right h]
  have hsingle_env_idem : ∀ (d : ℤ) (y : CrossingKIdx) (a b : SuccIdx)
      (hva : a.vert = crossingKLeft1 y) (hvb : b.vert = crossingKRight1 y) (j l : SuccIdx),
      TwistEnd.val (p1SuccDataCU R)
        (envAct (TwistEnd.dga (p1SuccDataCU R)) d (crossingSuccGenMat R a b (crossingGenU R y))
          ((envMap (crossingSuccRhoA R)).toAlgebraHom
            (Env.pt (p1PinFD R).toDGA ((p1PinFD R).idem (crossingKLeft1 y))
              ((p1PinFD R).idem (crossingKRight1 y))))) j l =
      TwistEnd.val (p1SuccDataCU R) (crossingSuccGenMat R a b (crossingGenU R y)) j l := by
    intro d y a b hva hvb j l
    rw [envMap_pt, envAct_pt_of_mem _ _ _ ((crossingSuccRhoA R).map_grading 0 _ ((p1PinFD R).idem_deg0 _)),
      zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul, dl_te_val_mul,
      Finset.sum_eq_single l (fun r _ hr ↦ by rw [crossingSuccRhoA_idem R _ r l, ite_eq_right (fun h ↦ hr h.1), mul_zero]) (by simp),
      dl_te_val_mul,
      Finset.sum_eq_single j (fun r _ hr ↦ by rw [crossingSuccRhoA_idem R _ j r, ite_eq_right (fun h ↦ hr h.1.symm), zero_mul]) (by simp),
      crossingSuccRhoA_idem R _ j j, crossingSuccRhoA_idem R _ l l]
    change (if j = j ∧ j.vert = _ then _ else 0) * (if j = a ∧ l = b then _ else 0) *
      (if l = l ∧ l.vert = _ then _ else 0) = if j = a ∧ l = b then _ else 0
    by_cases h2 : j = a ∧ l = b
    · rcases h2 with ⟨rfl, rfl⟩
      simp only [hva, hvb, and_self, ↓reduceIte, mul_assoc, (p1SuccDataCU R).f_idem]
      rw [← mul_assoc ((p1SuccDataCU R).f j), (p1SuccDataCU R).f_idem]
    · simp only [ite_eq_right h2, mul_zero, zero_mul]
  have hsingle_left : ∀ (y : CrossingKIdx) (a b : SuccIdx) (hva : a.vert = crossingKLeft1 y),
      (crossingSuccRhoA R).toAlgebraHom ((p1PinFD R).idem (crossingKLeft1 y)) *
        crossingSuccGenMat R a b (crossingGenU R y) = crossingSuccGenMat R a b (crossingGenU R y) := by
    intro y a b hva
    refine TwistEnd.ext (p1SuccDataCU R) fun j l ↦ ?_
    rw [dl_te_val_mul, Finset.sum_eq_single j (fun r _ hr ↦ by rw [crossingSuccRhoA_idem R _ j r, ite_eq_right (fun h ↦ hr h.1.symm), zero_mul]) (by simp),
      crossingSuccRhoA_idem R _ j j]
    change (if j = j ∧ j.vert = _ then _ else 0) * (if j = a ∧ l = b then _ else 0) = if j = a ∧ l = b then _ else 0
    by_cases h : j = a ∧ l = b
    · rcases h with ⟨rfl, rfl⟩; simp only [hva, and_self, ↓reduceIte, ← mul_assoc, (p1SuccDataCU R).f_idem]
    · rw [ite_eq_right h, mul_zero]
  have hsingle_right : ∀ (y : CrossingKIdx) (a b : SuccIdx) (hvb : b.vert = crossingKRight1 y),
      crossingSuccGenMat R a b (crossingGenU R y) *
        (crossingSuccRhoA R).toAlgebraHom ((p1PinFD R).idem (crossingKRight1 y)) =
        crossingSuccGenMat R a b (crossingGenU R y) := by
    intro y a b hvb
    refine TwistEnd.ext (p1SuccDataCU R) fun j l ↦ ?_
    rw [dl_te_val_mul, Finset.sum_eq_single l (fun r _ hr ↦ by rw [crossingSuccRhoA_idem R _ r l, ite_eq_right (fun h ↦ hr h.1), mul_zero]) (by simp),
      crossingSuccRhoA_idem R _ l l]
    change (if j = a ∧ l = b then _ else 0) * (if l = l ∧ l.vert = _ then _ else 0) = if j = a ∧ l = b then _ else 0
    by_cases h : j = a ∧ l = b
    · rcases h with ⟨rfl, rfl⟩; simp only [hvb, and_self, ↓reduceIte, mul_assoc, (p1SuccDataCU R).f_idem]
    · rw [ite_eq_right h, zero_mul]
  have hblock_left : ∀ (T : TwistCol.Data (E (p1PinFD R).toDGA) P1DiagIdx)
      (emb : P1DiagIdx → CrossingKIdx) (shift : ℤ) (vL vR : P1DiagIdx → (p1PinFD R).toDGA.A)
      (hvL hvR) (K : P1TwistLift (p1SuccDataU R true) ((p1SuccHom R true).comp (p1LocVHom R true) : _) _ T vL vR hvL hvR)
      (s : P1DiagIdx),
      (crossingSuccRhoA R).toAlgebraHom (vL s) * embedP1BimMat R T emb shift (K.κ s) =
        embedP1BimMat R T emb shift (K.κ s) := by
    intro T emb shift vL vR hvL hvR K s
    let ρ0 : (p1PinFD R).toDGA.Hom (TwistEnd.dga (p1SuccDataU R true)) :=
      (p1SuccHom R true).comp (p1LocVHom R true)
    refine TwistEnd.ext (p1SuccDataCU R) fun j l ↦ ?_
    have hkl := congrArg (fun Z ↦ Z.val j l) (K.κ_left s)
    rw [dl_te_val_mul]
    change ∑ i, _ = ((shift * j.deg).negOnePow : ℤ) • evalP1Emb R T emb shift ((K.κ s).val j l)
    rw [← hkl]
    simp only [TwistBim.lmul0, evalP1Emb_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (crossingSuccInclUL R).toAlgebraHom (TwistEnd.val (p1SuccDataU R true) (ρ0.toAlgebraHom (vL s)) j i) *
        (((shift * i.deg).negOnePow : ℤ) • evalP1Emb R T emb shift ((K.κ s).val i l)) = _
    rw [mul_smul_comm, evalP1Emb_bimLMul R T emb shift (ρ0.map_grading 0 _ (hvL s) j i) _ ((K.κ s).mem i l),
      smul_smul]
    congr 1
    rw [← Units.val_mul, ← Int.negOnePow_add]
    exact dl_negOnePow_eq ⟨shift * (i.deg - j.deg), by change shift * i.deg + shift * (0 + i.deg - j.deg) - shift * j.deg = _; ring⟩
  have hblock_right : ∀ (T : TwistCol.Data (E (p1PinFD R).toDGA) P1DiagIdx)
      (emb : P1DiagIdx → CrossingKIdx) (shift : ℤ) (vL vR : P1DiagIdx → (p1PinFD R).toDGA.A)
      (hvL hvR) (K : P1TwistLift (p1SuccDataU R true) ((p1SuccHom R true).comp (p1LocVHom R true) : _) _ T vL vR hvL hvR)
      (s : P1DiagIdx),
      embedP1BimMat R T emb shift (K.κ s) * (crossingSuccRhoA R).toAlgebraHom (vR s) =
        embedP1BimMat R T emb shift (K.κ s) := by
    intro T emb shift vL vR hvL hvR K s
    let ρ0 : (p1PinFD R).toDGA.Hom (TwistEnd.dga (p1SuccDataU R true)) :=
      (p1SuccHom R true).comp (p1LocVHom R true)
    refine TwistEnd.ext (p1SuccDataCU R) fun j l ↦ ?_
    have hkr := congrArg (fun Z ↦ Z.val j l) (K.κ_right s)
    rw [dl_te_val_mul]
    change ∑ i, _ = ((shift * j.deg).negOnePow : ℤ) • evalP1Emb R T emb shift ((K.κ s).val j l)
    rw [← hkr]
    simp only [TwistBim.rmul0, evalP1Emb_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (((shift * j.deg).negOnePow : ℤ) • evalP1Emb R T emb shift ((K.κ s).val j i)) *
        (crossingSuccInclUL R).toAlgebraHom (TwistEnd.val (p1SuccDataU R true) (ρ0.toAlgebraHom (vR s)) i l) = _
    rw [smul_mul_assoc, evalP1Emb_bimRMul R T emb shift _ ((K.κ s).mem j i)]; rfl
  have hN_b1_5 : N (.b1 (.inl 5)) = crossingSuccGenMat R .h .h (crossingGenU R (.b1 (.inl 5))) := by
    change embedP1BimMat R (p1DiagResData R) .b1 0 (L.toLift.κ (.inl 5)) = _; rw [L.κ_vert5]
    exact embedP1BimMat_gen R (p1DiagResData R) .b1 0 .h .h (.inl 5) rfl _ (p1DiagResData_f R (.inl 5))
  have hN_b3_5 : N (.b3 (.inl 5)) = crossingSuccGenMat R .h .h (crossingGenU R (.b3 (.inl 5))) := by
    change embedP1BimMat R (p1DiagResData R) .b3 (-2) (L.toLift.κ (.inl 5)) = _; rw [L.κ_vert5]
    exact embedP1BimMat_gen R (p1DiagResData R) .b3 (-2) .h .h (.inl 5) rfl _ (p1DiagResData_f R (.inl 5))
  have hN_b0_eta : N (.b0 (.inr p1PinIdx)) = crossingSuccGenMat R .h .e (crossingGenU R (.b0 (.inr p1PinIdx))) := by
    change embedP1BimMat R (p1DiagResDualData R) .b0 3 (LD.toLift.κ (.inr p1PinIdx)) = _; rw [LD.κ_eta]
    exact embedP1BimMat_gen R (p1DiagResDualData R) .b0 3 .h .e (.inr p1PinIdx) rfl _ (p1DiagResDualData_f R (.inr p1PinIdx))
  have hN_b2_eta : N (.b2 (.inr p1PinIdx)) = crossingSuccGenMat R .h .e (crossingGenU R (.b2 (.inr p1PinIdx))) := by
    change embedP1BimMat R (p1DiagResDualData R) .b2 1 (LD.toLift.κ (.inr p1PinIdx)) = _; rw [LD.κ_eta]
    exact embedP1BimMat_gen R (p1DiagResDualData R) .b2 1 .h .e (.inr p1PinIdx) rfl _ (p1DiagResDualData_f R (.inr p1PinIdx))
  have hN_b4_eta : N (.b4 (.inr p1PinIdx)) = crossingSuccGenMat R .h .e (crossingGenU R (.b4 (.inr p1PinIdx))) := by
    change embedP1BimMat R (p1DiagResDualData R) .b4 (-1) (LD.toLift.κ (.inr p1PinIdx)) = _; rw [LD.κ_eta]
    exact embedP1BimMat_gen R (p1DiagResDualData R) .b4 (-1) .h .e (.inr p1PinIdx) rfl _ (p1DiagResDualData_f R (.inr p1PinIdx))
  have hdual_d : ∀ (emb : P1DiagIdx → CrossingKIdx) (shift : ℤ) (hdeg : ∀ t, (p1ConeData R).deg (emb t) = (p1DiagResDualData R).deg t - shift)
      (prev : CrossingKIdx) (a₅ : (crossingShuffleU R).A)
      (ha₅ : ∀ t, (crossingShuffleU R).d (crossingGenU R (emb t)) =
        (if t = .inl 5 then a₅ else 0) + (shift.negOnePow : ℤ) • ∑ r,
          envAct (crossingShuffleU R) ((p1DiagResDualData R).deg r - shift) (crossingGenU R (emb r))
            ((envMap (crossingSuccInclUL R)).toAlgebraHom ((envMap (p1LocUHom R true)).toAlgebraHom ((p1DiagResDualData R).δ r t))))
      (ha₅_l : (p1SuccDataCU R).f .h * a₅ = a₅) (ha₅_r : a₅ * (p1SuccDataCU R).f .h = a₅)
      (s : P1DiagIdx) (j l : SuccIdx),
      TwistEnd.val (p1SuccDataCU R)
        ((TwistEnd.dga (p1SuccDataCU R)).d (embedP1BimMat R (p1DiagResDualData R) emb shift (LD.toLift.κ s))) j l =
      (if s = .inl 5 ∧ j = .h ∧ l = .h then a₅ else 0) +
      (shift.negOnePow : ℤ) • ∑ r, TwistEnd.val (p1SuccDataCU R)
        (envAct (TwistEnd.dga (p1SuccDataCU R)) ((p1DiagResDualData R).deg r - shift)
          (embedP1BimMat R (p1DiagResDualData R) emb shift (LD.toLift.κ r))
          ((envMap (crossingSuccRhoA R)).toAlgebraHom ((p1DiagResDualData R).δ r s))) j l := by
    intro emb shift hdeg _ a₅ ha₅ ha₅_l ha₅_r s j l
    rw [embedP1BimMat_d R (p1DiagResDualData R) emb shift hdeg (fun t ↦ if t = .inl 5 then a₅ else 0) ha₅ (LD.toLift.κ s) j l,
      LD.toLift.κ_d s j l, evalP1Emb_sum, add_comm]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [Finset.sum_eq_single (.inl 5) (fun t _ ht ↦ by simp [ite_eq_right ht, envAct_zero_w]) (by simp),
        ite_eq_left rfl, LD.κ_vert5_proj s j l]
      split_ifs with h
      · rcases h with ⟨rfl, rfl, rfl⟩
        have hpt5 : (envMap (crossingSuccInclUL R)).toAlgebraHom
            ((envMap (p1LocUHom R true)).toAlgebraHom (p1DiagResDualData R |>.f (.inl 5))) =
            Env.pt (crossingShuffleU R) ((p1SuccDataCU R).f .h) ((p1SuccDataCU R).f .h) := by
          rw [p1DiagResDualData_f, p1LocUHom_envMap_pt R]; exact envMap_pt (crossingSuccInclUL R) _ _
        change ((0 + shift * 0 : ℤ).negOnePow : ℤ) • envAct _ _ a₅
          ((envMap (crossingSuccInclUL R)).toAlgebraHom
            ((envMap (p1LocUHom R true)).toAlgebraHom ((p1DiagResDualData R).f (.inl 5)))) = a₅
        rw [hpt5, envAct_pt_of_mem _ _ _ ((p1SuccDataCU R).f_mem .h)]
        simp only [mul_zero, add_zero, zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul]
        exact (congrArg (· * _) ha₅_l).trans ha₅_r
      · rw [map_zero, map_zero, smul_zero]
    · simp only [mul_smul, Finset.smul_sum, embedP1BimMat_envAct]
  have hprim_d : ∀ (emb prev : P1DiagIdx → CrossingKIdx) (shift : ℤ)
      (hdeg : ∀ t, (p1ConeData R).deg (emb t) = (p1DiagResData R).deg t - shift)
      (hgen : ∀ t, (crossingShuffleU R).d (crossingGenU R (emb t)) =
        (if t = .inr p1PinIdx then
          (crossingSuccInclUL R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom (p1T R)) *
            crossingGenU R (prev (.inr p1PinIdx)) *
            (crossingSuccInclUL R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom (p1T R))
        else 0) + (shift.negOnePow : ℤ) • ∑ r,
          envAct (crossingShuffleU R) ((p1DiagResData R).deg r - shift) (crossingGenU R (emb r))
            ((envMap (crossingSuccInclUL R)).toAlgebraHom ((envMap (p1LocUHom R true)).toAlgebraHom ((p1DiagResData R).δ r t))))
      (s : P1DiagIdx) (j l : SuccIdx),
      TwistEnd.val (p1SuccDataCU R)
        ((TwistEnd.dga (p1SuccDataCU R)).d (embedP1BimMat R (p1DiagResData R) emb shift (L.toLift.κ s))) j l =
      (if s = .inr p1PinIdx ∧ j = .e ∧ l = .h then
        (crossingSuccInclUL R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom (p1T R)) *
          ((p1SuccDataCU R).f .h * crossingGenU R (prev (.inr p1PinIdx)) * (p1SuccDataCU R).f .e) *
          (crossingSuccInclUL R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom (p1T R))
      else 0) +
      (shift.negOnePow : ℤ) • ∑ r, TwistEnd.val (p1SuccDataCU R)
        (envAct (TwistEnd.dga (p1SuccDataCU R)) ((p1DiagResData R).deg r - shift)
          (embedP1BimMat R (p1DiagResData R) emb shift (L.toLift.κ r))
          ((envMap (crossingSuccRhoA R)).toAlgebraHom ((p1DiagResData R).δ r s))) j l := by
    intro emb prev shift hdeg hgen s j l
    rw [embedP1BimMat_d R (p1DiagResData R) emb shift hdeg _ hgen (L.toLift.κ s) j l,
      L.toLift.κ_d s j l, evalP1Emb_sum, add_comm]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [Finset.sum_eq_single (.inr p1PinIdx) (fun t _ ht ↦ by simp [ite_eq_right ht, envAct_zero_w]) (by simp),
        ite_eq_left rfl, L.κ_eta_proj s j l]
      split_ifs with h
      · rcases h with ⟨rfl, rfl, rfl⟩
        have hpt45 : (envMap (crossingSuccInclUL R)).toAlgebraHom
            ((envMap (p1LocUHom R true)).toAlgebraHom ((p1DiagResData R).f (.inr p1PinIdx))) =
            Env.pt (crossingShuffleU R) ((p1SuccDataCU R).f .e) ((p1SuccDataCU R).f .h) := by
          rw [p1DiagResData_f, p1LocUHom_envMap_pt R]; exact envMap_pt (crossingSuccInclUL R) _ _
        change ((0 + shift * 0 : ℤ).negOnePow : ℤ) • envAct _ _ _
          ((envMap (crossingSuccInclUL R)).toAlgebraHom
            ((envMap (p1LocUHom R true)).toAlgebraHom ((p1DiagResData R).f (.inr p1PinIdx)))) = _
        rw [hpt45, envAct_pt_of_mem _ _ _ ((p1SuccDataCU R).f_mem .e)]
        simp only [mul_zero, add_zero, zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul]
        have hfe : (p1SuccDataCU R).f .e *
            (crossingSuccInclUL R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom (p1T R)) =
            (crossingSuccInclUL R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom (p1T R)) :=
          ((crossingSuccInclUL R).toAlgebraHom.map_mul _ _).symm.trans
            (congrArg (crossingSuccInclUL R).toAlgebraHom
              (((p1LocUHom R true).toAlgebraHom.map_mul _ _).symm.trans
                (congrArg (p1LocUHom R true).toAlgebraHom (p1T_idem_left R))))
        have hfh : (crossingSuccInclUL R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom (p1T R)) *
            (p1SuccDataCU R).f .h =
            (crossingSuccInclUL R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom (p1T R)) :=
          ((crossingSuccInclUL R).toAlgebraHom.map_mul _ _).symm.trans
            (congrArg (crossingSuccInclUL R).toAlgebraHom
              (((p1LocUHom R true).toAlgebraHom.map_mul _ _).symm.trans
                (congrArg (p1LocUHom R true).toAlgebraHom (p1T_idem_right R))))
        have htL : (p1SuccDataCU R).f .e * ((crossingSuccInclUL R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom (p1T R)) *
            (crossingGenU R (prev (.inr p1PinIdx)) * (crossingSuccInclUL R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom (p1T R)))) *
            (p1SuccDataCU R).f .h =
            (crossingSuccInclUL R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom (p1T R)) *
            crossingGenU R (prev (.inr p1PinIdx)) *
            (crossingSuccInclUL R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom (p1T R)) := by
          simp only [← mul_assoc]; rw [hfe]; simp only [mul_assoc, hfh]
        have htR : (crossingSuccInclUL R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom (p1T R)) *
            ((p1SuccDataCU R).f .h * crossingGenU R (prev (.inr p1PinIdx)) * (p1SuccDataCU R).f .e) *
            (crossingSuccInclUL R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom (p1T R)) =
            (crossingSuccInclUL R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom (p1T R)) *
            crossingGenU R (prev (.inr p1PinIdx)) *
            (crossingSuccInclUL R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom (p1T R)) := by
          simp only [← mul_assoc, hfh]; simp only [mul_assoc, hfe]
        simp only [mul_assoc] at htL htR ⊢
        exact htL.trans htR.symm
      · rw [map_zero, map_zero, smul_zero]
    · simp only [mul_smul, Finset.smul_sum, embedP1BimMat_envAct]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    cases i with
      | xy => exact single_gen_mem R .xy .e .h rfl rfl
      | yy => exact single_gen_mem R .yy .h .h rfl rfl
      | b0 s => exact embedP1BimMat_mem R _ .b0 3 (fun _ ↦ rfl) _
      | b1 s => exact embedP1BimMat_mem R _ .b1 0 (fun _ ↦ rfl) _
      | b2 s => exact embedP1BimMat_mem R _ .b2 1 (fun _ ↦ rfl) _
      | b3 s => exact embedP1BimMat_mem R _ .b3 (-2) (fun _ ↦ rfl) _
      | b4 s => exact embedP1BimMat_mem R _ .b4 (-1) (fun _ ↦ rfl) _
      | b5 => exact single_gen_mem R .b5 .h .e rfl rfl
  · intro i j₁ i₁
    cases i with
      | xy => exact (single_gen_cut_e_h R .xy .e .h j₁ i₁).1
      | yy => exact (single_gen_cut_e_h R .yy .h .h j₁ i₁).1
      | b0 s => exact embedP1BimMat_cut_e R (p1DiagResDualData R) .b0 3 _ j₁ i₁
      | b1 s => exact embedP1BimMat_cut_e R (p1DiagResData R) .b1 0 _ j₁ i₁
      | b2 s => exact embedP1BimMat_cut_e R (p1DiagResDualData R) .b2 1 _ j₁ i₁
      | b3 s => exact embedP1BimMat_cut_e R (p1DiagResData R) .b3 (-2) _ j₁ i₁
      | b4 s => exact embedP1BimMat_cut_e R (p1DiagResDualData R) .b4 (-1) _ j₁ i₁
      | b5 => exact (single_gen_cut_e_h R .b5 .h .e j₁ i₁).1
  · intro i j₁ i₁
    cases i with
      | xy => exact (single_gen_cut_e_h R .xy .e .h j₁ i₁).2
      | yy => exact (single_gen_cut_e_h R .yy .h .h j₁ i₁).2
      | b0 s => exact embedP1BimMat_cut_h R (p1DiagResDualData R) .b0 3 _ j₁ i₁
      | b1 s => exact embedP1BimMat_cut_h R (p1DiagResData R) .b1 0 _ j₁ i₁
      | b2 s => exact embedP1BimMat_cut_h R (p1DiagResDualData R) .b2 1 _ j₁ i₁
      | b3 s => exact embedP1BimMat_cut_h R (p1DiagResData R) .b3 (-2) _ j₁ i₁
      | b4 s => exact embedP1BimMat_cut_h R (p1DiagResDualData R) .b4 (-1) _ j₁ i₁
      | b5 => exact (single_gen_cut_e_h R .b5 .h .e j₁ i₁).2
  · intro i
    cases i with
      | xy => exact hsingle_left .xy .e .h rfl
      | yy => exact hsingle_left .yy .h .h rfl
      | b0 s => exact hblock_left _ .b0 3 _ _ _ _ LD.toLift s
      | b1 s => exact hblock_left _ .b1 0 _ _ _ _ L.toLift s
      | b2 s => exact hblock_left _ .b2 1 _ _ _ _ LD.toLift s
      | b3 s => exact hblock_left _ .b3 (-2) _ _ _ _ L.toLift s
      | b4 s => exact hblock_left _ .b4 (-1) _ _ _ _ LD.toLift s
      | b5 => exact hsingle_left .b5 .h .e rfl
  · intro i
    cases i with
      | xy => exact hsingle_right .xy .e .h rfl
      | yy => exact hsingle_right .yy .h .h rfl
      | b0 s => exact hblock_right _ .b0 3 _ _ _ _ LD.toLift s
      | b1 s => exact hblock_right _ .b1 0 _ _ _ _ L.toLift s
      | b2 s => exact hblock_right _ .b2 1 _ _ _ _ LD.toLift s
      | b3 s => exact hblock_right _ .b3 (-2) _ _ _ _ L.toLift s
      | b4 s => exact hblock_right _ .b4 (-1) _ _ _ _ LD.toLift s
      | b5 => exact hsingle_right .b5 .h .e rfl
  · intro i
    refine TwistEnd.ext (p1SuccDataCU R) fun j l ↦ ?_
    have hz0 : TwistEnd.val (p1SuccDataCU R) 0 j l = 0 := rfl
    have hzU : (envMap (p1LocUHom R true)).toAlgebraHom (0 : (E (p1PinFD R).toDGA).A) = 0 := map_zero _
    have hsmU : ∀ (c : ℤ) (u : (E (p1PinFD R).toDGA).A),
        (envMap (p1LocUHom R true)).toAlgebraHom (c • u) = c • (envMap (p1LocUHom R true)).toAlgebraHom u := map_zsmul _
    have hval_zsmul : ∀ (c : ℤ) (M : (TwistEnd.dga (p1SuccDataCU R)).A),
        TwistEnd.val (p1SuccDataCU R) (c • M) j l = c • TwistEnd.val (p1SuccDataCU R) M j l := fun _ _ ↦ rfl
    have hval_neg : ∀ (M : (TwistEnd.dga (p1SuccDataCU R)).A),
        TwistEnd.val (p1SuccDataCU R) (-M) j l = -TwistEnd.val (p1SuccDataCU R) M j l := fun _ ↦ rfl
    rw [TwistEnd.val_add, TwistEnd.val_sum, sum_crossingKIdx]
    cases i with
      | xy =>
        change TwistEnd.val (p1SuccDataCU R)
          ((TwistEnd.dga (p1SuccDataCU R)).d (crossingSuccGenMat R .e .h (crossingGenU R .xy))) j l = _
        rw [single_gen_d R .xy .e .h rfl rfl (p1SuccDelta_e_right R) (p1SuccDelta_h_left R) j l,
          crossingGenU_d_cone R .xy, sum_crossingKIdx]
        simp only [p1ConeData, map_zero, hzU, hz0, Finset.sum_const_zero, add_zero, zero_add, ite_true,
          mul_add, add_mul]
        change (if j = .e ∧ l = .h then _ else 0) =
          (if j = .e ∧ l = .h then _ else 0) +
            TwistEnd.val (p1SuccDataCU R) (envAct (TwistEnd.dga (p1SuccDataCU R)) (-2) (N .yy)
              ((envMap (crossingSuccRhoA R)).toAlgebraHom (p1PtTE5 R))) j l
        have hact : TwistEnd.val (p1SuccDataCU R) (envAct (TwistEnd.dga (p1SuccDataCU R)) (-2) (N .yy)
            ((envMap (crossingSuccRhoA R)).toAlgebraHom (p1PtTE5 R))) j l =
            if j = .e ∧ l = .h then
              (p1SuccDataCU R).f .e * (crossingSuccInclUL R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom (p1T R)) *
                crossingGenU R .yy * (p1SuccDataCU R).f .h
            else 0 := by
          rw [envMap_pt, envAct_pt_of_even _ ⟨-1, by ring⟩, dl_te_val_mul,
            Finset.sum_eq_single l (fun r _ hr ↦ by rw [crossingSuccRhoA_idem R 5 r l, ite_eq_right (fun h ↦ hr h.1), mul_zero]) (by simp),
            dl_te_val_mul,
            Finset.sum_eq_single .h (fun r _ hr ↦ by rw [crossingSuccRhoA_t R j r, ite_eq_right (fun h ↦ hr h.2), zero_mul]) (by simp),
            crossingSuccRhoA_t R j .h, crossingSuccRhoA_idem R 5 l l]
          change (if j = .e ∧ SuccIdx.h = .h then _ else 0) *
            (if SuccIdx.h = .h ∧ l = .h then _ else 0) *
            (if l = l ∧ l.vert = 5 then _ else 0) = _
          by_cases h : j = .e ∧ l = .h
          · rcases h with ⟨rfl, rfl⟩
            simp only [SuccIdx.vert, and_self, ↓reduceIte, mul_assoc, (p1SuccDataCU R).f_idem]
            rw [← mul_assoc ((crossingSuccInclUL R).toAlgebraHom _),
              show (crossingSuccInclUL R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom (p1T R)) * (p1SuccDataCU R).f .h =
                (crossingSuccInclUL R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom (p1T R)) from
                  ((crossingSuccInclUL R).toAlgebraHom.map_mul _ _).symm.trans
                    (congrArg (crossingSuccInclUL R).toAlgebraHom
                      (((p1LocUHom R true).toAlgebraHom.map_mul _ _).symm.trans
                        (congrArg (p1LocUHom R true).toAlgebraHom (p1T_idem_right R)))),
              ← mul_assoc ((p1SuccDataCU R).f .e),
              show (p1SuccDataCU R).f .e * (crossingSuccInclUL R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom (p1T R)) =
                (crossingSuccInclUL R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom (p1T R)) from
                  ((crossingSuccInclUL R).toAlgebraHom.map_mul _ _).symm.trans
                    (congrArg (crossingSuccInclUL R).toAlgebraHom
                      (((p1LocUHom R true).toAlgebraHom.map_mul _ _).symm.trans
                        (congrArg (p1LocUHom R true).toAlgebraHom (p1T_idem_left R))))]
          · by_cases hj : j = .e
            · have hl : l ≠ .h := fun hh ↦ h ⟨hj, hh⟩; simp [hj, hl]
            · simp [hj]
        rw [hact, show (envMap (p1LocUHom R true)).toAlgebraHom (p1PtTE5 R) = _ from p1LocUHom_envMap_pt R _ _,
          envMap_pt, envAct_pt_of_even _ ⟨-1, by ring⟩]
        split_ifs
        · refine congrArg₂ (· + ·) rfl ?_
          have h5e : (crossingSuccInclUL R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom ((p1PinFD R).idem (5 : Fin 8))) =
              (p1SuccDataCU R).f .h := rfl
          simp only [mul_assoc, h5e, (p1SuccDataCU R).f_idem]
        · exact (add_zero 0).symm
      | yy =>
        change TwistEnd.val (p1SuccDataCU R)
          ((TwistEnd.dga (p1SuccDataCU R)).d (crossingSuccGenMat R .h .h (crossingGenU R .yy))) j l = _
        rw [single_gen_d R .yy .h .h rfl rfl (p1SuccDelta_h_right R) (p1SuccDelta_h_left R) j l,
          crossingGenU_d_cone R .yy, sum_crossingKIdx]
        simp only [p1ConeData, reduceCtorEq, ite_false, map_zero, hzU, hz0, Finset.sum_const_zero, add_zero,
          zero_add, mul_zero, zero_mul, ite_self]
      | b0 s =>
        have hgen : ∀ t, (crossingShuffleU R).d (crossingGenU R (.b0 t)) =
            (if t = .inl 5 then -crossingGenU R .yy else 0) + ((3 : ℤ).negOnePow : ℤ) • ∑ r,
              envAct (crossingShuffleU R) ((p1DiagResDualData R).deg r - 3) (crossingGenU R (.b0 r))
                ((envMap (crossingSuccInclUL R)).toAlgebraHom ((envMap (p1LocUHom R true)).toAlgebraHom ((p1DiagResDualData R).δ r t))) := fun t ↦ by
          rw [crossingGenU_d_cone R (.b0 t), sum_crossingKIdx]
          simp only [p1ConeData, reduceCtorEq, ite_false, map_zero, hzU, Finset.sum_const_zero, add_zero, zero_add,
            shiftTwistData, map_zsmul, hsmU, ← Finset.smul_sum]
          refine congrArg₂ (· + ·) ?_ rfl
          by_cases ht : t = .inl 5
          · rw [ite_eq_left ht, ite_eq_left ht,
              show (envMap (p1LocUHom R true)).toAlgebraHom (-((p1PtData R 5 5 0).f .unit)) =
                -(envMap (p1LocUHom R true)).toAlgebraHom ((p1PtData R 5 5 0).f .unit) from map_neg _ _,
              map_neg, map_neg]
            exact congrArg Neg.neg (envAct_crossingGenU_idem R .yy)
          · rw [ite_eq_right ht, ite_eq_right ht,
              show (envMap (p1LocUHom R true)).toAlgebraHom (0 : (E (p1PinFD R).toDGA).A) = 0 from map_zero _,
              map_zero, map_zero]
        rw [ite_eq_right (by intro h; cases h), hz0, zero_add]
        simp only [p1ConeData, map_zero, hz0, Finset.sum_const_zero, add_zero, zero_add, shiftTwistData,
          map_zsmul, hval_zsmul, ← Finset.smul_sum]
        change TwistEnd.val (p1SuccDataCU R)
          ((TwistEnd.dga (p1SuccDataCU R)).d (embedP1BimMat R (p1DiagResDualData R) .b0 3 (LD.toLift.κ s))) j l = _
        rw [hdual_d .b0 3 (fun _ ↦ rfl) .yy (-crossingGenU R .yy) hgen
          (by rw [mul_neg, show (p1SuccDataCU R).f .h * crossingGenU R .yy = crossingGenU R .yy from crossingGenU_cut_ul_left R .yy])
          (by rw [neg_mul, show crossingGenU R .yy * (p1SuccDataCU R).f .h = crossingGenU R .yy from crossingGenU_cut_ul_right R .yy])
          s j l]
        refine congrArg₂ (· + ·) ?_ rfl
        by_cases hs : s = .inl 5
        · subst hs; simp only [true_and, ite_true, map_neg, hval_neg]
          rw [show crossingP1LiftN R L LD .yy = crossingSuccGenMat R .h .h (crossingGenU R .yy) from rfl,
            show (p1PtData R 5 5 0).f .unit = Env.pt (p1PinFD R).toDGA ((p1PinFD R).idem (crossingKLeft1 .yy))
              ((p1PinFD R).idem (crossingKRight1 .yy)) from rfl,
            hsingle_env_idem (-2) .yy .h .h rfl rfl j l]
          change (if j = .h ∧ l = .h then -crossingGenU R .yy else 0) =
            -(if j = .h ∧ l = .h then (p1SuccDataCU R).f .h * crossingGenU R .yy * (p1SuccDataCU R).f .h else 0)
          split_ifs
          · rw [show (p1SuccDataCU R).f .h * crossingGenU R .yy = crossingGenU R .yy from crossingGenU_cut_ul_left R .yy,
              show crossingGenU R .yy * (p1SuccDataCU R).f .h = crossingGenU R .yy from crossingGenU_cut_ul_right R .yy]
          · simp
        · rw [ite_eq_right (fun h ↦ hs h.1), ite_eq_right hs, map_zero, map_zero, hz0]
      | b1 s =>
        have hgen : ∀ t, (crossingShuffleU R).d (crossingGenU R (.b1 t)) =
            (if t = .inr p1PinIdx then
              (crossingSuccInclUL R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom (p1T R)) *
                crossingGenU R (.b0 (.inr p1PinIdx)) *
                (crossingSuccInclUL R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom (p1T R))
            else 0) + ((0 : ℤ).negOnePow : ℤ) • ∑ r,
              envAct (crossingShuffleU R) ((p1DiagResData R).deg r - 0) (crossingGenU R (.b1 r))
                ((envMap (crossingSuccInclUL R)).toAlgebraHom ((envMap (p1LocUHom R true)).toAlgebraHom ((p1DiagResData R).δ r t))) := fun t ↦ by
          rw [crossingGenU_d_cone R (.b1 t), sum_crossingKIdx]
          simp only [p1ConeData, reduceCtorEq, ite_false, map_zero, hzU, Finset.sum_const_zero, add_zero, zero_add,
            shiftTwistData, map_zsmul, hsmU, ← Finset.smul_sum]
          refine congrArg₂ (· + ·) ?_ rfl
          rw [Finset.sum_eq_single (.inr p1PinIdx)
            (fun r _ hr ↦ by
              rw [ite_eq_right (fun h ↦ hr h.1),
                show (envMap (p1LocUHom R true)).toAlgebraHom (0 : (E (p1PinFD R).toDGA).A) = 0 from map_zero _,
                map_zero, map_zero]) (by simp)]
          by_cases ht : t = .inr p1PinIdx
          · rw [ite_eq_left ⟨rfl, ht⟩, ite_eq_left ht,
              show (envMap (p1LocUHom R true)).toAlgebraHom (p1PtTT R) = _ from p1LocUHom_envMap_pt R _ _,
              envMap_pt,
              envAct_pt_of_mem _ _ _ ((crossingSuccInclUL R).map_grading 0 _ ((p1LocUHom R true).map_grading 0 _ (p1T_mem_grading R))),
              zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul]
          · rw [ite_eq_right (fun h ↦ ht h.2), ite_eq_right ht,
              show (envMap (p1LocUHom R true)).toAlgebraHom (0 : (E (p1PinFD R).toDGA).A) = 0 from map_zero _,
              map_zero, map_zero]
        rw [ite_eq_right (by intro h; cases h), hz0, zero_add]
        simp only [p1ConeData, map_zero, hz0,
          Finset.sum_const_zero, add_zero, zero_add, shiftTwistData, map_zsmul, hval_zsmul,
          ← Finset.smul_sum]
        change TwistEnd.val (p1SuccDataCU R)
          ((TwistEnd.dga (p1SuccDataCU R)).d (embedP1BimMat R (p1DiagResData R) .b1 0 (L.toLift.κ s))) j l = _
        rw [hprim_d .b1 .b0 0 (fun _ ↦ rfl) hgen s j l]
        refine congrArg₂ (· + ·) ?_ rfl
        rw [Finset.sum_eq_single (.inr p1PinIdx) (fun r _ hr ↦ by rw [ite_eq_right (fun h ↦ hr h.1), map_zero, map_zero, hz0]) (by simp)]
        by_cases hs : s = .inr p1PinIdx
        · subst hs
          simp only [true_and, and_self, ite_true]
          rw [show crossingP1LiftN R L LD (.b0 (.inr p1PinIdx)) = N (.b0 (.inr p1PinIdx)) from rfl, hN_b0_eta]
          exact (hsingle_env_tt _ (.b0 (.inr p1PinIdx)) j l).symm
        · rw [ite_eq_right (fun h ↦ hs h.1), ite_eq_right (fun h ↦ hs h.2), map_zero, map_zero, hz0]
      | b2 s =>
        have hgen : ∀ t, (crossingShuffleU R).d (crossingGenU R (.b2 t)) =
            (if t = .inl 5 then crossingGenU R (.b1 (.inl 5)) else 0) + ((1 : ℤ).negOnePow : ℤ) • ∑ r,
              envAct (crossingShuffleU R) ((p1DiagResDualData R).deg r - 1) (crossingGenU R (.b2 r))
                ((envMap (crossingSuccInclUL R)).toAlgebraHom ((envMap (p1LocUHom R true)).toAlgebraHom ((p1DiagResDualData R).δ r t))) := fun t ↦ by
          rw [crossingGenU_d_cone R (.b2 t), sum_crossingKIdx]
          simp only [p1ConeData, reduceCtorEq, ite_false, map_zero, hzU, Finset.sum_const_zero, add_zero, zero_add,
            shiftTwistData, map_zsmul, hsmU, ← Finset.smul_sum]
          refine congrArg₂ (· + ·) ?_ rfl
          rw [Finset.sum_eq_single (.inl 5)
            (fun r _ hr ↦ by
              rw [ite_eq_right (fun h ↦ hr h.1),
                show (envMap (p1LocUHom R true)).toAlgebraHom (0 : (E (p1PinFD R).toDGA).A) = 0 from map_zero _,
                map_zero, map_zero]) (by simp)]
          by_cases ht : t = .inl 5
          · rw [ite_eq_left ⟨rfl, ht⟩, ite_eq_left ht]; exact envAct_crossingGenU_idem R (.b1 (.inl 5))
          · rw [ite_eq_right (fun h ↦ ht h.2), ite_eq_right ht,
              show (envMap (p1LocUHom R true)).toAlgebraHom (0 : (E (p1PinFD R).toDGA).A) = 0 from map_zero _,
              map_zero, map_zero]
        rw [ite_eq_right (by intro h; cases h), hz0, zero_add]
        simp only [p1ConeData, map_zero, hz0,
          Finset.sum_const_zero, add_zero, zero_add, shiftTwistData, map_zsmul, hval_zsmul,
          ← Finset.smul_sum]
        change TwistEnd.val (p1SuccDataCU R)
          ((TwistEnd.dga (p1SuccDataCU R)).d (embedP1BimMat R (p1DiagResDualData R) .b2 1 (LD.toLift.κ s))) j l = _
        rw [hdual_d .b2 1 (fun _ ↦ rfl) (.b1 (.inl 5)) (crossingGenU R (.b1 (.inl 5))) hgen
          (crossingGenU_cut_ul_left R (.b1 (.inl 5))) (crossingGenU_cut_ul_right R (.b1 (.inl 5))) s j l]
        refine congrArg₂ (· + ·) ?_ rfl
        rw [Finset.sum_eq_single (.inl 5) (fun r _ hr ↦ by rw [ite_eq_right (fun h ↦ hr h.1), map_zero, map_zero, hz0]) (by simp)]
        by_cases hs : s = .inl 5
        · subst hs
          simp only [true_and, and_self, ite_true]
          rw [show crossingP1LiftN R L LD (.b1 (.inl 5)) = N (.b1 (.inl 5)) from rfl, hN_b1_5]
          refine (?_ : _ = _).trans (hsingle_env_idem _ (.b1 (.inl 5)) .h .h rfl rfl j l).symm
          change (if j = .h ∧ l = .h then crossingGenU R (.b1 (.inl 5)) else 0) =
            if j = .h ∧ l = .h then (p1SuccDataCU R).f .h * crossingGenU R (.b1 (.inl 5)) * (p1SuccDataCU R).f .h else 0
          split_ifs
          · rw [show (p1SuccDataCU R).f .h * crossingGenU R (.b1 (.inl 5)) = crossingGenU R (.b1 (.inl 5)) from crossingGenU_cut_ul_left R (.b1 (.inl 5)),
              show crossingGenU R (.b1 (.inl 5)) * (p1SuccDataCU R).f .h = crossingGenU R (.b1 (.inl 5)) from crossingGenU_cut_ul_right R (.b1 (.inl 5))]
          · rfl
        · rw [ite_eq_right (fun h ↦ hs h.1), ite_eq_right (fun h ↦ hs h.2), map_zero, map_zero, hz0]
      | b3 s =>
        have hgen : ∀ t, (crossingShuffleU R).d (crossingGenU R (.b3 t)) =
            (if t = .inr p1PinIdx then
              (crossingSuccInclUL R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom (p1T R)) *
                crossingGenU R (.b2 (.inr p1PinIdx)) *
                (crossingSuccInclUL R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom (p1T R))
            else 0) + ((-2 : ℤ).negOnePow : ℤ) • ∑ r,
              envAct (crossingShuffleU R) ((p1DiagResData R).deg r - (-2)) (crossingGenU R (.b3 r))
                ((envMap (crossingSuccInclUL R)).toAlgebraHom ((envMap (p1LocUHom R true)).toAlgebraHom ((p1DiagResData R).δ r t))) := fun t ↦ by
          rw [crossingGenU_d_cone R (.b3 t), sum_crossingKIdx]
          simp only [p1ConeData, reduceCtorEq, ite_false, map_zero, hzU, Finset.sum_const_zero, add_zero, zero_add,
            shiftTwistData, map_zsmul, hsmU, ← Finset.smul_sum]
          refine congrArg₂ (· + ·) ?_ rfl
          rw [Finset.sum_eq_single (.inr p1PinIdx)
            (fun r _ hr ↦ by
              rw [ite_eq_right (fun h ↦ hr h.1),
                show (envMap (p1LocUHom R true)).toAlgebraHom (0 : (E (p1PinFD R).toDGA).A) = 0 from map_zero _,
                map_zero, map_zero]) (by simp)]
          by_cases ht : t = .inr p1PinIdx
          · rw [ite_eq_left ⟨rfl, ht⟩, ite_eq_left ht,
              show (envMap (p1LocUHom R true)).toAlgebraHom (p1PtTT R) = _ from p1LocUHom_envMap_pt R _ _,
              envMap_pt,
              envAct_pt_of_mem _ _ _ ((crossingSuccInclUL R).map_grading 0 _ ((p1LocUHom R true).map_grading 0 _ (p1T_mem_grading R))),
              zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul]
          · rw [ite_eq_right (fun h ↦ ht h.2), ite_eq_right ht,
              show (envMap (p1LocUHom R true)).toAlgebraHom (0 : (E (p1PinFD R).toDGA).A) = 0 from map_zero _,
              map_zero, map_zero]
        rw [ite_eq_right (by intro h; cases h), hz0, zero_add]
        simp only [p1ConeData, map_zero, hz0,
          Finset.sum_const_zero, add_zero, zero_add, shiftTwistData, map_zsmul, hval_zsmul,
          ← Finset.smul_sum]
        change TwistEnd.val (p1SuccDataCU R)
          ((TwistEnd.dga (p1SuccDataCU R)).d (embedP1BimMat R (p1DiagResData R) .b3 (-2) (L.toLift.κ s))) j l = _
        rw [hprim_d .b3 .b2 (-2) (fun _ ↦ rfl) hgen s j l]
        refine congrArg₂ (· + ·) ?_ rfl
        rw [Finset.sum_eq_single (.inr p1PinIdx) (fun r _ hr ↦ by rw [ite_eq_right (fun h ↦ hr h.1), map_zero, map_zero, hz0]) (by simp)]
        by_cases hs : s = .inr p1PinIdx
        · subst hs
          simp only [true_and, and_self, ite_true]
          rw [show crossingP1LiftN R L LD (.b2 (.inr p1PinIdx)) = N (.b2 (.inr p1PinIdx)) from rfl, hN_b2_eta]
          exact (hsingle_env_tt _ (.b2 (.inr p1PinIdx)) j l).symm
        · rw [ite_eq_right (fun h ↦ hs h.1), ite_eq_right (fun h ↦ hs h.2), map_zero, map_zero, hz0]
      | b4 s =>
        have hgen : ∀ t, (crossingShuffleU R).d (crossingGenU R (.b4 t)) =
            (if t = .inl 5 then crossingGenU R (.b3 (.inl 5)) else 0) + ((-1 : ℤ).negOnePow : ℤ) • ∑ r,
              envAct (crossingShuffleU R) ((p1DiagResDualData R).deg r - (-1)) (crossingGenU R (.b4 r))
                ((envMap (crossingSuccInclUL R)).toAlgebraHom ((envMap (p1LocUHom R true)).toAlgebraHom ((p1DiagResDualData R).δ r t))) := fun t ↦ by
          rw [crossingGenU_d_cone R (.b4 t), sum_crossingKIdx]
          simp only [p1ConeData, reduceCtorEq, ite_false, map_zero, hzU, Finset.sum_const_zero, add_zero, zero_add,
            shiftTwistData, map_zsmul, hsmU, ← Finset.smul_sum]
          refine congrArg₂ (· + ·) ?_ rfl
          rw [Finset.sum_eq_single (.inl 5)
            (fun r _ hr ↦ by
              rw [ite_eq_right (fun h ↦ hr h.1),
                show (envMap (p1LocUHom R true)).toAlgebraHom (0 : (E (p1PinFD R).toDGA).A) = 0 from map_zero _,
                map_zero, map_zero]) (by simp)]
          by_cases ht : t = .inl 5
          · rw [ite_eq_left ⟨rfl, ht⟩, ite_eq_left ht]; exact envAct_crossingGenU_idem R (.b3 (.inl 5))
          · rw [ite_eq_right (fun h ↦ ht h.2), ite_eq_right ht,
              show (envMap (p1LocUHom R true)).toAlgebraHom (0 : (E (p1PinFD R).toDGA).A) = 0 from map_zero _,
              map_zero, map_zero]
        rw [ite_eq_right (by intro h; cases h), hz0, zero_add]
        simp only [p1ConeData, map_zero, hz0,
          Finset.sum_const_zero, add_zero, zero_add, shiftTwistData, map_zsmul, hval_zsmul,
          ← Finset.smul_sum]
        change TwistEnd.val (p1SuccDataCU R)
          ((TwistEnd.dga (p1SuccDataCU R)).d (embedP1BimMat R (p1DiagResDualData R) .b4 (-1) (LD.toLift.κ s))) j l = _
        rw [hdual_d .b4 (-1) (fun _ ↦ rfl) (.b3 (.inl 5)) (crossingGenU R (.b3 (.inl 5))) hgen
          (crossingGenU_cut_ul_left R (.b3 (.inl 5))) (crossingGenU_cut_ul_right R (.b3 (.inl 5))) s j l]
        refine congrArg₂ (· + ·) ?_ rfl
        rw [Finset.sum_eq_single (.inl 5) (fun r _ hr ↦ by rw [ite_eq_right (fun h ↦ hr h.1), map_zero, map_zero, hz0]) (by simp)]
        by_cases hs : s = .inl 5
        · subst hs
          simp only [true_and, and_self, ite_true]
          rw [show crossingP1LiftN R L LD (.b3 (.inl 5)) = N (.b3 (.inl 5)) from rfl, hN_b3_5]
          refine (?_ : _ = _).trans (hsingle_env_idem _ (.b3 (.inl 5)) .h .h rfl rfl j l).symm
          change (if j = .h ∧ l = .h then crossingGenU R (.b3 (.inl 5)) else 0) =
            if j = .h ∧ l = .h then (p1SuccDataCU R).f .h * crossingGenU R (.b3 (.inl 5)) * (p1SuccDataCU R).f .h else 0
          split_ifs
          · rw [show (p1SuccDataCU R).f .h * crossingGenU R (.b3 (.inl 5)) = crossingGenU R (.b3 (.inl 5)) from crossingGenU_cut_ul_left R (.b3 (.inl 5)),
              show crossingGenU R (.b3 (.inl 5)) * (p1SuccDataCU R).f .h = crossingGenU R (.b3 (.inl 5)) from crossingGenU_cut_ul_right R (.b3 (.inl 5))]
          · rfl
        · rw [ite_eq_right (fun h ↦ hs h.1), ite_eq_right (fun h ↦ hs h.2), map_zero, map_zero, hz0]
      | b5 =>
        change TwistEnd.val (p1SuccDataCU R)
          ((TwistEnd.dga (p1SuccDataCU R)).d (crossingSuccGenMat R .h .e (crossingGenU R .b5))) j l = _
        rw [single_gen_d R .b5 .h .e rfl rfl (p1SuccDelta_h_right R) (p1SuccDelta_e_left R) j l,
          crossingGenU_d_cone R .b5, sum_crossingKIdx]
        simp only [p1ConeData, reduceCtorEq, ite_false, map_zero, hzU, hz0,
          Finset.sum_const_zero, add_zero, zero_add]
        rw [Finset.sum_eq_single (.inr p1PinIdx)
          (fun r _ hr ↦ by rw [ite_eq_right hr, hzU, map_zero, map_zero]) (by simp),
          Finset.sum_eq_single (.inr p1PinIdx) (fun r _ hr ↦ by simp [hr, hz0]) (by simp),
          ite_eq_left (rfl : (Sum.inr p1PinIdx : P1DiagIdx) = .inr p1PinIdx),
          show (p1PtData R 5 4 0).f .unit = Env.pt (p1PinFD R).toDGA ((p1PinFD R).idem (crossingKLeft1 (.b4 (.inr p1PinIdx))))
            ((p1PinFD R).idem (crossingKRight1 (.b4 (.inr p1PinIdx)))) from rfl,
          show (shiftTwistData (p1DiagResDualData R) (-1)).deg (.inr p1PinIdx) =
            (p1ConeData R).deg (.b4 (.inr p1PinIdx)) from rfl,
          envAct_crossingGenU_idem R (.b4 (.inr p1PinIdx)),
          show crossingP1LiftN R L LD (.b4 (.inr p1PinIdx)) = N (.b4 (.inr p1PinIdx)) from rfl, hN_b4_eta]
        exact (hsingle_env_idem _ (.b4 (.inr p1PinIdx)) .h .e rfl rfl j l).symm

/-- **Gluing theorem:** assemble a `P1DiagLift R` and a `P1DiagDualLift R` together with the
explicit single-entry lifts of `.xy`, `.yy`, `.b5` into a full `CrossingP1Lift R`. -/
def crossingP1LiftOfDiag (L : P1DiagLift R) (LD : P1DiagDualLift R) : CrossingP1Lift R where
  N := crossingP1LiftN R L LD
  N_mem := (crossingP1LiftOfDiag_aux R L LD).1
  N_cut_e := (crossingP1LiftOfDiag_aux R L LD).2.1
  N_cut_h := (crossingP1LiftOfDiag_aux R L LD).2.2.1
  N_left := (crossingP1LiftOfDiag_aux R L LD).2.2.2.1
  N_right := (crossingP1LiftOfDiag_aux R L LD).2.2.2.2.1
  N_d := (crossingP1LiftOfDiag_aux R L LD).2.2.2.2.2

end GlueCrossingP1

end IntegralARC.Crossing
