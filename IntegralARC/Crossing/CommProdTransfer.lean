/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Crossing.ExtendHull

/-! # Tensoring two one-coordinate successor bimodules

An abstract form of the statement that the two-coordinate twisted complex built from one twisted
complex `T` is the tensor product of its two one-coordinate pushes. Everything is stated for
arbitrary DG algebras, so that no concrete quiver algebra has to be unfolded in the proofs.
-/

@[expose] public noncomputable section

namespace IntegralARC.Crossing

open CategoryTheory DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule
  DifferentialGraded.Bimodule MulOpposite IntegralARC.Kernel IntegralARC.Kernel.Env
open scoped BigOperators TensorProduct DirectSum GradedTensorProduct

set_option backward.isDefEq.respectTransparency false

section ValHelpers

variable {R : Type} [CommRing R] {A : DifferentialGradedAlgebra.{0, 0} R} {ι : Type} [Fintype ι]
  [DecidableEq ι] (T : TwistCol.Data A ι)

lemma cp_val0 (j i : ι) : TwistEnd.val T (0 : (TwistEnd.dga T).A) j i = 0 := rfl
lemma cp_val_add (x y : (TwistEnd.dga T).A) (j i : ι) :
    TwistEnd.val T (x + y) j i = TwistEnd.val T x j i + TwistEnd.val T y j i := rfl
lemma cp_val_sub (x y : (TwistEnd.dga T).A) (j i : ι) :
    TwistEnd.val T (x - y) j i = TwistEnd.val T x j i - TwistEnd.val T y j i := rfl
lemma cp_val_smul (c : R) (x : (TwistEnd.dga T).A) (j i : ι) :
    TwistEnd.val T (c • x) j i = c • TwistEnd.val T x j i := rfl
lemma cp_val_zsmul (c : ℤ) (x : (TwistEnd.dga T).A) (j i : ι) :
    TwistEnd.val T (c • x) j i = c • TwistEnd.val T x j i := rfl
lemma cp_val_mul (x y : (TwistEnd.dga T).A) (j i : ι) :
    TwistEnd.val T (x * y) j i = ∑ c, TwistEnd.val T x j c * TwistEnd.val T y c i := rfl
lemma cp_val_one (j i : ι) : TwistEnd.val T (1 : (TwistEnd.dga T).A) j i = if j = i then T.f j else 0 := rfl
lemma cp_val_sum {κ : Type} (s : Finset κ) (g : κ → (TwistEnd.dga T).A) (j i : ι) :
    TwistEnd.val T (∑ k ∈ s, g k) j i = ∑ k ∈ s, TwistEnd.val T (g k) j i := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, cp_val_add, ih]

/-- The left action on a twisted-column bimodule, read on entries. -/
lemma cp_bim_smul {B : DifferentialGradedAlgebra.{0, 0} R} (ρ : B.Hom (TwistEnd.dga T)) {r p : ℤ}
    (s : (oppAlgebra B).grading r) (y : (TwistEnd.bimodule T ρ).rightModule.grading p) (j : ι) :
    TwistCol.ent T (tensorActionApply B A (TwistEnd.bimodule T ρ)
        (GradedTensorProduct.includeLeft (oppAlgebra B).grading A.grading s.1) y.1) j =
      ((r * p).negOnePow : ℤ) • ∑ i, TwistEnd.val T (ρ.toAlgebraHom ((rev B).symm s.1)) j i * TwistCol.ent T y.1 i := by
  have hs' : (rev B).symm s.1 ∈ B.grading r := ((opposite R B).mem_grading_iff r s.1).1 s.2
  have h1 := tensorActionApply_includeLeft B A (TwistEnd.bimodule T ρ) s y
  have h2 := (LinearMap.congr_fun (leftActionTotal_apply B A _ (TwistEnd.bimodule T ρ).leftAction.val r ⟨(rev B).symm s.1, hs'⟩) y.1).trans
    (totalizeCochain_apply_of_eq A _ r p (p + r) (by omega) _ y)
  exact (congrArg (fun w ↦ TwistCol.ent T w j) (h1.trans (congrArg ((r * p).negOnePow • ·) h2))).trans
    (by rw [Units.smul_def]; rfl)

end ValHelpers

section Glue

variable {R : Type} [CommRing R] {MY MX MZ : Type} [AddCommGroup MY] [Module R MY] [AddCommGroup MX]
  [Module R MX] [AddCommGroup MZ] [Module R MZ] (GY : ℤ → Submodule R MY) (GX : ℤ → Submodule R MX)
  [DirectSum.Decomposition GY] [DirectSum.Decomposition GX] (μ : ℤ → ℤ → (MY →ₗ[R] MX →ₗ[R] MZ))

/-- Glue a family of bilinear maps along two gradings. -/
def cpGlue : MY →ₗ[R] MX →ₗ[R] MZ :=
  (DirectSum.toModule R ℤ (MX →ₗ[R] MZ) fun p ↦
    ((DirectSum.toModule R ℤ (MY →ₗ[R] MZ) fun q ↦ (μ p q).flip.comp (GX q).subtype).comp
      (DirectSum.decomposeLinearEquiv GX).toLinearMap).flip.comp (GY p).subtype).comp
    (DirectSum.decomposeLinearEquiv GY).toLinearMap

lemma cpGlue_homog {p q : ℤ} {y : MY} {x : MX} (hy : y ∈ GY p) (hx : x ∈ GX q) :
    cpGlue GY GX μ y x = μ p q y x := by
  have e1 : DirectSum.decompose GY y = DirectSum.lof R ℤ (fun p ↦ GY p) p ⟨y, hy⟩ := DirectSum.decompose_of_mem _ hy
  have e2 : DirectSum.decompose GX x = DirectSum.lof R ℤ (fun q ↦ GX q) q ⟨x, hx⟩ := DirectSum.decompose_of_mem _ hx
  simp only [cpGlue, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, DirectSum.decomposeLinearEquiv_apply, e1,
    DirectSum.toModule_lof, LinearMap.flip_apply, e2, Submodule.subtype_apply]

end Glue

/-- The input of the transfer: one twisted complex `T` over `E`, its two coordinate pushes with
their left actions `ρL`, `ρR`, and the two-coordinate twisted complex `P` over `D ≅ UU`. -/
structure CPData (R : Type) [CommRing R] (E VV VU UU D : DifferentialGradedAlgebra.{0, 0} R)
    (ι : Type) [Fintype ι] [DecidableEq ι] where
  T : TwistCol.Data E ι
  iL : E.Hom UU
  iR : E.Hom UU
  iRV : E.Hom VU
  t : UU.Hom D
  t' : D.Hom UU
  t't : ∀ x, t'.toAlgebraHom (t.toAlgebraHom x) = x
  tt' : ∀ x, t.toAlgebraHom (t'.toAlgebraHom x) = x
  ρL : VU.Hom (TwistEnd.dga (TwistCol.push iL T))
  ρR : VV.Hom (TwistEnd.dga (TwistCol.push iRV T))
  P : TwistCol.Data D (ι × ι)
  ρL_iRV : ∀ {m : ℤ} {b : E.A}, b ∈ E.grading m → ∀ j i,
    TwistEnd.val (TwistCol.push iL T) (ρL.toAlgebraHom (iRV.toAlgebraHom b)) j i =
      if j = i then ((T.deg j * m).negOnePow : ℤ) • (iL.toAlgebraHom (T.f j) * iR.toAlgebraHom b) else 0
  comm_f : ∀ j₂ j₁, iL.toAlgebraHom (T.f j₁) * iR.toAlgebraHom (T.f j₂) =
    iR.toAlgebraHom (T.f j₂) * iL.toAlgebraHom (T.f j₁)
  comm_δ : ∀ i l j, iL.toAlgebraHom (T.δ i l) * iR.toAlgebraHom (T.f j) =
    iR.toAlgebraHom (T.f j) * iL.toAlgebraHom (T.δ i l)
  P_deg : ∀ j, P.deg j = T.deg j.1 + T.deg j.2
  P_f : ∀ j, P.f j = t.toAlgebraHom (iL.toAlgebraHom (T.f j.1) * iR.toAlgebraHom (T.f j.2))
  P_δ : ∀ j i, P.δ j i =
    (if j.2 = i.2 then ((T.deg j.2 * (T.deg i.1 - T.deg j.1 + 1)).negOnePow : ℤ) •
      t.toAlgebraHom (iL.toAlgebraHom (T.δ j.1 i.1) * iR.toAlgebraHom (T.f j.2)) else 0) +
    (if j.1 = i.1 then ((T.deg j.1).negOnePow : ℤ) •
      t.toAlgebraHom (iL.toAlgebraHom (T.f j.1) * iR.toAlgebraHom (T.δ j.2 i.2)) else 0)

namespace CPData

variable {R : Type} [CommRing R] {E VV VU UU D : DifferentialGradedAlgebra.{0, 0} R}
  {ι : Type} [Fintype ι] [DecidableEq ι] (C : CPData R E VV VU UU D ι)

/-- The first-coordinate push. -/
abbrev TL : TwistCol.Data UU ι := TwistCol.push C.iL C.T
/-- The second-coordinate push. -/
abbrev TR : TwistCol.Data VU ι := TwistCol.push C.iRV C.T

/-- Signs agree when the exponents differ by an even number. -/
lemma sgn_eq {a b : ℤ} (c : ℤ) (h : a - b = 2 * c) : (a.negOnePow : ℤ) = (b.negOnePow : ℤ) := by
  have : Even (a - b) := ⟨c, by omega⟩
  rw [(Int.negOnePow_eq_iff a b).2 this]

lemma sgn_mul (a b : ℤ) : ((a.negOnePow : ℤ) * (b.negOnePow : ℤ)) = ((a + b).negOnePow : ℤ) := by
  rw [Int.negOnePow_add, Units.val_mul]

lemma smul_sgn {M : Type} [AddCommGroup M] (a b : ℤ) (x : M) :
    (a.negOnePow : ℤ) • (b.negOnePow : ℤ) • x = ((a + b).negOnePow : ℤ) • x := by
  rw [smul_smul, sgn_mul]

lemma sgn_zero : ((0 : ℤ).negOnePow : ℤ) = 1 := by simp

lemma sgn_TL (j : ι) : TwistCol.sgn C.TL j = ((C.T.deg j).negOnePow : ℤ) := rfl
lemma sgn_TR (j : ι) : TwistCol.sgn C.TR j = ((C.T.deg j).negOnePow : ℤ) := rfl
lemma sgn_P (j : ι × ι) : TwistCol.sgn C.P j = ((C.T.deg j.1 + C.T.deg j.2).negOnePow : ℤ) := by
  change ((C.P.deg j).negOnePow : ℤ) = _; rw [C.P_deg]

/-- Entries of `ρL (f₂ a)`. -/
lemma ρL_fR (j₂ : ι) (a : VU.A) (ha : C.TR.f j₂ * a = a) (j₁ i₁ : ι) :
    C.iR.toAlgebraHom (C.T.f j₂) * TwistEnd.val C.TL (C.ρL.toAlgebraHom a) j₁ i₁ =
      TwistEnd.val C.TL (C.ρL.toAlgebraHom a) j₁ i₁ := by
  have h : TwistEnd.val C.TL (C.ρL.toAlgebraHom a) j₁ i₁ =
      TwistEnd.val C.TL (C.ρL.toAlgebraHom (C.iRV.toAlgebraHom (C.T.f j₂)) * C.ρL.toAlgebraHom a) j₁ i₁ := by
    rw [← map_mul]; exact (congrArg (fun w ↦ TwistEnd.val C.TL (C.ρL.toAlgebraHom w) j₁ i₁) ha).symm
  rw [cp_val_mul, Finset.sum_eq_single j₁ (fun k _ hk ↦ by
      rw [C.ρL_iRV (C.T.f_mem j₂), ite_eq_right hk.symm, zero_mul]) (by simp),
    C.ρL_iRV (C.T.f_mem j₂), ite_eq_left rfl, mul_zero, sgn_zero, one_smul, C.comm_f, mul_assoc] at h
  rw [h, ← mul_assoc, ← map_mul, C.T.f_idem]

lemma ρL_fR_right (l₂ : ι) (a : VU.A) (ha : a * C.TR.f l₂ = a) (j₁ i₁ : ι) :
    TwistEnd.val C.TL (C.ρL.toAlgebraHom a) j₁ i₁ * C.iR.toAlgebraHom (C.T.f l₂) =
      TwistEnd.val C.TL (C.ρL.toAlgebraHom a) j₁ i₁ := by
  have h : TwistEnd.val C.TL (C.ρL.toAlgebraHom a) j₁ i₁ =
      TwistEnd.val C.TL (C.ρL.toAlgebraHom a * C.ρL.toAlgebraHom (C.iRV.toAlgebraHom (C.T.f l₂))) j₁ i₁ := by
    rw [← map_mul]; exact (congrArg (fun w ↦ TwistEnd.val C.TL (C.ρL.toAlgebraHom w) j₁ i₁) ha).symm
  rw [cp_val_mul, Finset.sum_eq_single i₁ (fun k _ hk ↦ by
      rw [C.ρL_iRV (C.T.f_mem l₂), ite_eq_right hk, mul_zero]) (by simp),
    C.ρL_iRV (C.T.f_mem l₂), ite_eq_left rfl, mul_zero, sgn_zero, one_smul, ← mul_assoc] at h
  rw [h, mul_assoc, ← map_mul, C.T.f_idem]

/-- The twice-iterated entry of `s`. -/
def W (s : VV.A) (j₂ l₂ j₁ l₁ : ι) : UU.A :=
  TwistEnd.val C.TL (C.ρL.toAlgebraHom (TwistEnd.val C.TR (C.ρR.toAlgebraHom s) j₂ l₂)) j₁ l₁

lemma W_fR (s : VV.A) (j₂ l₂ j₁ l₁ : ι) : C.iR.toAlgebraHom (C.T.f j₂) * C.W s j₂ l₂ j₁ l₁ = C.W s j₂ l₂ j₁ l₁ :=
  C.ρL_fR j₂ _ ((C.ρR.toAlgebraHom s).cut j₂ l₂).1 j₁ l₁
lemma W_fR_right (s : VV.A) (j₂ l₂ j₁ l₁ : ι) : C.W s j₂ l₂ j₁ l₁ * C.iR.toAlgebraHom (C.T.f l₂) = C.W s j₂ l₂ j₁ l₁ :=
  C.ρL_fR_right l₂ _ ((C.ρR.toAlgebraHom s).cut j₂ l₂).2 j₁ l₁
lemma W_fL (s : VV.A) (j₂ l₂ j₁ l₁ : ι) : C.iL.toAlgebraHom (C.T.f j₁) * C.W s j₂ l₂ j₁ l₁ = C.W s j₂ l₂ j₁ l₁ :=
  ((C.ρL.toAlgebraHom _).cut j₁ l₁).1
lemma W_fL_right (s : VV.A) (j₂ l₂ j₁ l₁ : ι) : C.W s j₂ l₂ j₁ l₁ * C.iL.toAlgebraHom (C.T.f l₁) = C.W s j₂ l₂ j₁ l₁ :=
  ((C.ρL.toAlgebraHom _).cut j₁ l₁).2
lemma W_mem {m : ℤ} {s : VV.A} (hs : s ∈ VV.grading m) (j₂ l₂ j₁ l₁ : ι) :
    C.W s j₂ l₂ j₁ l₁ ∈ UU.grading (m + C.T.deg l₂ - C.T.deg j₂ + C.T.deg l₁ - C.T.deg j₁) :=
  C.ρL.map_grading _ _ (C.ρR.map_grading m s hs j₂ l₂) j₁ l₁

/-- The matrix entries of the composite action. -/
def phiVal (s : VV.A) (j l : ι × ι) : D.A :=
  ((C.T.deg j.1 * C.T.deg j.2 + C.T.deg l.1 * C.T.deg l.2).negOnePow : ℤ) • C.t.toAlgebraHom (C.W s j.2 l.2 j.1 l.1)

lemma phiVal_cut (s : VV.A) (j l : ι × ι) :
    C.P.f j * C.phiVal s j l = C.phiVal s j l ∧ C.phiVal s j l * C.P.f l = C.phiVal s j l := by
  constructor
  · rw [phiVal, C.P_f, mul_smul_comm, ← map_mul, C.comm_f, mul_assoc, W_fL, W_fR]
  · rw [phiVal, C.P_f, smul_mul_assoc, ← map_mul, ← mul_assoc, W_fL_right, W_fR_right]

lemma phiVal_mem {m : ℤ} {s : VV.A} (hs : s ∈ VV.grading m) (j l : ι × ι) :
    C.phiVal s j l ∈ D.grading (m + C.P.deg l - C.P.deg j) := by
  rw [show m + C.P.deg l - C.P.deg j = m + C.T.deg l.2 - C.T.deg j.2 + C.T.deg l.1 - C.T.deg j.1 by
    rw [C.P_deg, C.P_deg]; ring]
  exact zsmul_mem (C.t.map_grading _ _ (C.W_mem hs _ _ _ _)) _

/-- The matrix of the composite action. -/
def phiMat (s : VV.A) : (TwistEnd.dga C.P).A := ⟨Matrix.of (C.phiVal s), C.phiVal_cut s⟩

lemma val_phiMat (s : VV.A) (j l : ι × ι) : TwistEnd.val C.P (C.phiMat s) j l = C.phiVal s j l := rfl

lemma W_add (s s' : VV.A) (j₂ l₂ j₁ l₁ : ι) : C.W (s + s') j₂ l₂ j₁ l₁ = C.W s j₂ l₂ j₁ l₁ + C.W s' j₂ l₂ j₁ l₁ := by
  simp only [W, map_add, cp_val_add]
lemma W_smul (r : R) (s : VV.A) (j₂ l₂ j₁ l₁ : ι) : C.W (r • s) j₂ l₂ j₁ l₁ = r • C.W s j₂ l₂ j₁ l₁ := by
  simp only [W, map_smul, cp_val_smul]
lemma W_mul (s s' : VV.A) (j₂ l₂ j₁ l₁ : ι) :
    C.W (s * s') j₂ l₂ j₁ l₁ = ∑ i₂, ∑ i₁, C.W s j₂ i₂ j₁ i₁ * C.W s' i₂ l₂ i₁ l₁ := by
  rw [W, map_mul, cp_val_mul, map_sum, cp_val_sum]
  exact Finset.sum_congr rfl fun i₂ _ ↦ by rw [map_mul, cp_val_mul]; rfl
lemma W_one (j₂ l₂ j₁ l₁ : ι) : C.W 1 j₂ l₂ j₁ l₁ =
    if j₂ = l₂ then (if j₁ = l₁ then C.iL.toAlgebraHom (C.T.f j₁) * C.iR.toAlgebraHom (C.T.f j₂) else 0) else 0 := by
  rw [W, map_one, cp_val_one]
  split_ifs with h2 h1
  · refine (C.ρL_iRV (C.T.f_mem j₂) j₁ l₁).trans ?_
    rw [ite_eq_left h1, mul_zero, sgn_zero, one_smul]
  · refine (C.ρL_iRV (C.T.f_mem j₂) j₁ l₁).trans ?_
    rw [ite_eq_right h1]
  · rw [map_zero]; rfl

lemma phiMat_one : C.phiMat 1 = 1 := TwistEnd.ext _ fun ⟨j₁, j₂⟩ ⟨l₁, l₂⟩ ↦ by
  rw [val_phiMat, cp_val_one, phiVal]; dsimp only; rw [W_one]
  by_cases h2 : j₂ = l₂
  · subst h2
    by_cases h1 : j₁ = l₁
    · subst h1
      rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, C.P_f, sgn_eq (b := 0) (C.T.deg j₁ * C.T.deg j₂) (by ring),
        sgn_zero, one_smul]
    · rw [ite_eq_left rfl, ite_eq_right h1, ite_eq_right (fun h ↦ h1 (Prod.mk.inj h).1), map_zero, smul_zero]
  · rw [ite_eq_right h2, ite_eq_right (fun h ↦ h2 (Prod.mk.inj h).2), map_zero, smul_zero]

lemma phiMat_mul (s s' : VV.A) : C.phiMat (s * s') = C.phiMat s * C.phiMat s' := TwistEnd.ext _ fun ⟨j₁, j₂⟩ ⟨l₁, l₂⟩ ↦ by
  rw [cp_val_mul, val_phiMat, phiVal, W_mul, map_sum, Finset.smul_sum, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [val_phiMat, val_phiMat, phiVal, phiVal, smul_mul_assoc, mul_smul_comm, smul_sgn, ← map_mul]
  exact congrArg (· • _) (sgn_eq (-(C.T.deg i₁ * C.T.deg i₂)) (by ring))

lemma phiMat_add (s s' : VV.A) : C.phiMat (s + s') = C.phiMat s + C.phiMat s' := TwistEnd.ext _ fun _ _ ↦ by
  rw [cp_val_add, val_phiMat, val_phiMat, val_phiMat, phiVal, W_add, map_add, smul_add]; rfl

lemma phiMat_smul (r : R) (s : VV.A) : C.phiMat (r • s) = r • C.phiMat s := TwistEnd.ext _ fun _ _ ↦ by
  rw [cp_val_smul, val_phiMat, val_phiMat, phiVal, W_smul, map_smul, smul_comm _ r]; rfl

lemma W_d {m : ℤ} {s : VV.A} (hs : s ∈ VV.grading m) (j₂ l₂ j₁ l₁ : ι) :
    C.W (VV.d s) j₂ l₂ j₁ l₁ =
      (((C.T.deg j₁).negOnePow : ℤ) • ∑ i₂, ((C.T.deg j₁ * (C.T.deg i₂ - C.T.deg j₂)).negOnePow : ℤ) •
        (C.iL.toAlgebraHom (C.T.f j₁) * C.iR.toAlgebraHom (C.T.δ j₂ i₂) * C.W s i₂ l₂ j₁ l₁)) +
      (((C.T.deg j₂).negOnePow : ℤ) • (∑ i₁, C.iL.toAlgebraHom (C.T.δ j₁ i₁) * C.W s j₂ l₂ i₁ l₁ +
        ((C.T.deg j₁).negOnePow : ℤ) • UU.d (C.W s j₂ l₂ j₁ l₁) -
        ((m + C.T.deg l₂ - C.T.deg j₂).negOnePow : ℤ) • ∑ i₁, C.W s j₂ l₂ j₁ i₁ * C.iL.toAlgebraHom (C.T.δ i₁ l₁))) -
      ((m.negOnePow : ℤ) • ∑ i₂, ((C.T.deg l₁ * (C.T.deg l₂ - C.T.deg i₂ + 1)).negOnePow : ℤ) •
        (C.W s j₂ i₂ j₁ l₁ * (C.iL.toAlgebraHom (C.T.f l₁) * C.iR.toAlgebraHom (C.T.δ i₂ l₂)))) := by
  have hR := C.ρR.map_grading m s hs
  have hL := C.ρL.map_grading _ _ (hR j₂ l₂)
  have e1 : TwistEnd.val C.TR (C.ρR.toAlgebraHom (VV.d s)) j₂ l₂ = _ :=
    (congrArg (fun w ↦ TwistEnd.val C.TR w j₂ l₂) (C.ρR.map_d s)).trans (TwistEnd.val_dLin_homog C.TR hR j₂ l₂)
  have e2 : TwistEnd.val C.TL (C.ρL.toAlgebraHom (VU.d (TwistEnd.val C.TR (C.ρR.toAlgebraHom s) j₂ l₂))) j₁ l₁ = _ :=
    (congrArg (fun w ↦ TwistEnd.val C.TL w j₁ l₁) (C.ρL.map_d _)).trans (TwistEnd.val_dLin_homog C.TL hL j₁ l₁)
  rw [W, e1, map_sub, map_add, map_sum, map_zsmul, map_zsmul, map_sum, cp_val_sub, cp_val_add, cp_val_sum,
    cp_val_zsmul, cp_val_zsmul, cp_val_sum, e2]
  refine congrArg₂ (· - ·) (congrArg₂ (· + ·) ?_ rfl) (congrArg (_ • ·) ?_)
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    rw [map_mul, cp_val_mul, Finset.sum_eq_single j₁ (fun k _ hk ↦ by
      rw [show C.TR.δ j₂ i₂ = C.iRV.toAlgebraHom (C.T.δ j₂ i₂) from rfl, C.ρL_iRV (C.T.δ_mem j₂ i₂),
        ite_eq_right hk.symm, zero_mul]) (by simp),
      show C.TR.δ j₂ i₂ = C.iRV.toAlgebraHom (C.T.δ j₂ i₂) from rfl, C.ρL_iRV (C.T.δ_mem j₂ i₂), ite_eq_left rfl,
      smul_mul_assoc, smul_sgn]
    exact congrArg (· • _) (sgn_eq 0 (by ring))
  · refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    rw [map_mul, cp_val_mul, Finset.sum_eq_single l₁ (fun k _ hk ↦ by
      rw [show C.TR.δ i₂ l₂ = C.iRV.toAlgebraHom (C.T.δ i₂ l₂) from rfl, C.ρL_iRV (C.T.δ_mem i₂ l₂),
        ite_eq_right hk, mul_zero]) (by simp),
      show C.TR.δ i₂ l₂ = C.iRV.toAlgebraHom (C.T.δ i₂ l₂) from rfl, C.ρL_iRV (C.T.δ_mem i₂ l₂), ite_eq_left rfl,
      mul_smul_comm]
    rfl

/-- Sums against the first-coordinate part of `P.δ`. -/
lemma sum_Pδ_left (j : ι × ι) (g : ι × ι → D.A) (hg : ∀ i, C.t.toAlgebraHom (C.iR.toAlgebraHom (C.T.f i.2)) * g i = g i) :
    ∑ i, C.P.δ j i * g i =
      (∑ i₁, ((C.T.deg j.2 * (C.T.deg i₁ - C.T.deg j.1 + 1)).negOnePow : ℤ) •
        (C.t.toAlgebraHom (C.iL.toAlgebraHom (C.T.δ j.1 i₁)) * g (i₁, j.2))) +
      ∑ i₂, ((C.T.deg j.1).negOnePow : ℤ) •
        (C.t.toAlgebraHom (C.iL.toAlgebraHom (C.T.f j.1) * C.iR.toAlgebraHom (C.T.δ j.2 i₂)) * g (j.1, i₂)) := by
  simp only [C.P_δ, add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [Finset.sum_eq_single j.2 (fun k _ hk ↦ by rw [ite_eq_right (fun h ↦ hk h.symm), zero_mul]) (by simp),
      ite_eq_left rfl, smul_mul_assoc, map_mul, mul_assoc, hg (i₁, j.2)]
  · rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    rw [Finset.sum_eq_single j.1 (fun k _ hk ↦ by rw [ite_eq_right (fun h ↦ hk h.symm), zero_mul]) (by simp),
      ite_eq_left rfl, smul_mul_assoc]

lemma sum_Pδ_right (l : ι × ι) (g : ι × ι → D.A) (hg : ∀ i, g i * C.t.toAlgebraHom (C.iR.toAlgebraHom (C.T.f i.2)) = g i) :
    ∑ i, g i * C.P.δ i l =
      (∑ i₁, ((C.T.deg l.2 * (C.T.deg l.1 - C.T.deg i₁ + 1)).negOnePow : ℤ) •
        (g (i₁, l.2) * C.t.toAlgebraHom (C.iL.toAlgebraHom (C.T.δ i₁ l.1)))) +
      ∑ i₂, ((C.T.deg l.1).negOnePow : ℤ) •
        (g (l.1, i₂) * C.t.toAlgebraHom (C.iL.toAlgebraHom (C.T.f l.1) * C.iR.toAlgebraHom (C.T.δ i₂ l.2))) := by
  simp only [C.P_δ, mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [Finset.sum_eq_single l.2 (fun k _ hk ↦ by rw [ite_eq_right hk, mul_zero]) (by simp),
      ite_eq_left rfl, mul_smul_comm, C.comm_δ, map_mul, ← mul_assoc, hg (i₁, l.2)]
  · rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    rw [Finset.sum_eq_single l.1 (fun k _ hk ↦ by rw [ite_eq_right hk, mul_zero]) (by simp),
      ite_eq_left rfl, mul_smul_comm]

lemma phiVal_fR (s : VV.A) (j l : ι × ι) : C.t.toAlgebraHom (C.iR.toAlgebraHom (C.T.f j.2)) * C.phiVal s j l = C.phiVal s j l := by
  rw [phiVal, mul_smul_comm, ← map_mul, W_fR]
lemma phiVal_fR_right (s : VV.A) (j l : ι × ι) : C.phiVal s j l * C.t.toAlgebraHom (C.iR.toAlgebraHom (C.T.f l.2)) = C.phiVal s j l := by
  rw [phiVal, smul_mul_assoc, ← map_mul, W_fR_right]

lemma phiMat_d_homog {m : ℤ} {s : VV.A} (hs : s ∈ VV.grading m) :
    C.phiMat (VV.d s) = (TwistEnd.dga C.P).d (C.phiMat s) := TwistEnd.ext _ fun ⟨j₁, j₂⟩ ⟨l₁, l₂⟩ ↦ by
  refine Eq.trans ?_ (TwistEnd.val_dLin_homog C.P (m := m) (fun j l ↦ C.phiVal_mem hs j l) (j₁, j₂) (l₁, l₂)).symm
  change C.phiVal (VV.d s) (j₁, j₂) (l₁, l₂) = ∑ i, C.P.δ (j₁, j₂) i * C.phiVal s i (l₁, l₂) +
    TwistCol.sgn C.P (j₁, j₂) • D.d (C.phiVal s (j₁, j₂) (l₁, l₂)) -
    (m.negOnePow : ℤ) • ∑ i, C.phiVal s (j₁, j₂) i * C.P.δ i (l₁, l₂)
  rw [C.sum_Pδ_left (j₁, j₂) (fun i ↦ C.phiVal s i (l₁, l₂)) (fun i ↦ C.phiVal_fR s i _),
    C.sum_Pδ_right (l₁, l₂) (fun i ↦ C.phiVal s (j₁, j₂) i) (fun i ↦ C.phiVal_fR_right s _ i), C.sgn_P,
    phiVal, C.W_d hs]
  simp only [phiVal, map_add, map_sub, map_sum, map_zsmul, map_mul, C.t.map_d, Finset.smul_sum, smul_add, smul_sub,
    smul_sgn, mul_smul_comm, smul_mul_assoc, mul_assoc]
  have k1 : ∀ i₂, (C.T.deg j₁ * C.T.deg j₂ + C.T.deg l₁ * C.T.deg l₂ + (C.T.deg j₁ + C.T.deg j₁ * (C.T.deg i₂ - C.T.deg j₂))).negOnePow =
      (C.T.deg j₁ + (C.T.deg j₁ * C.T.deg i₂ + C.T.deg l₁ * C.T.deg l₂)).negOnePow := fun i₂ ↦ congrArg _ (by ring)
  have k2 : ∀ i₁, ((C.T.deg j₁ * C.T.deg j₂ + C.T.deg l₁ * C.T.deg l₂ + C.T.deg j₂).negOnePow : ℤ) =
      ((C.T.deg j₂ * (C.T.deg i₁ - C.T.deg j₁ + 1) + (C.T.deg i₁ * C.T.deg j₂ + C.T.deg l₁ * C.T.deg l₂)).negOnePow : ℤ) :=
    fun i₁ ↦ sgn_eq (C.T.deg j₁ * C.T.deg j₂ - C.T.deg i₁ * C.T.deg j₂) (by ring)
  have k3 : ((C.T.deg j₁ * C.T.deg j₂ + C.T.deg l₁ * C.T.deg l₂ + (C.T.deg j₂ + C.T.deg j₁)).negOnePow : ℤ) =
      ((C.T.deg j₁ + C.T.deg j₂ + (C.T.deg j₁ * C.T.deg j₂ + C.T.deg l₁ * C.T.deg l₂)).negOnePow : ℤ) := sgn_eq 0 (by ring)
  have k4 : ∀ i₁, ((C.T.deg j₁ * C.T.deg j₂ + C.T.deg l₁ * C.T.deg l₂ + (C.T.deg j₂ + (m + C.T.deg l₂ - C.T.deg j₂))).negOnePow : ℤ) =
      ((m + (C.T.deg l₂ * (C.T.deg l₁ - C.T.deg i₁ + 1) + (C.T.deg j₁ * C.T.deg j₂ + C.T.deg i₁ * C.T.deg l₂))).negOnePow : ℤ) :=
    fun i₁ ↦ sgn_eq 0 (by ring)
  have k5 : ∀ i₂, ((C.T.deg j₁ * C.T.deg j₂ + C.T.deg l₁ * C.T.deg l₂ + (m + C.T.deg l₁ * (C.T.deg l₂ - C.T.deg i₂ + 1))).negOnePow : ℤ) =
      ((m + (C.T.deg l₁ + (C.T.deg j₁ * C.T.deg j₂ + C.T.deg l₁ * C.T.deg i₂))).negOnePow : ℤ) :=
    fun i₂ ↦ sgn_eq (C.T.deg l₁ * C.T.deg l₂ - C.T.deg l₁ * C.T.deg i₂) (by ring)
  rw [k3]
  simp only [k1, ← k2, ← k4, k5]
  abel

/-- The composite left action of `VV` on the two-coordinate twisted complex. -/
def phi : VV.Hom (TwistEnd.dga C.P) where
  toAlgebraHom := AlgHom.ofLinearMap
    { toFun := C.phiMat, map_add' := C.phiMat_add, map_smul' := C.phiMat_smul } C.phiMat_one C.phiMat_mul
  map_grading _ _ hs j l := C.phiVal_mem hs j l
  map_d s := by
    change C.phiMat (VV.d s) = (TwistEnd.dga C.P).d (C.phiMat s)
    induction s using DirectSum.Decomposition.inductionOn VV.grading with
    | zero =>
      have h0 : C.phiMat 0 = 0 := by simpa using C.phiMat_smul 0 0
      rw [map_zero, h0, map_zero]
    | add u v hu hv => rw [map_add, phiMat_add, phiMat_add, hu, hv, map_add]
    | homogeneous s => exact C.phiMat_d_homog s.2

lemma val_phi (s : VV.A) (j l : ι × ι) : TwistEnd.val C.P (C.phi.toAlgebraHom s) j l = C.phiVal s j l := rfl

/-! ### The balanced pairing -/

/-- The unsigned pairing of a column `x` over `TR` with a column `y` over `TL`. -/
def raw (x : (TwistCol.module C.TR).M) (y : (TwistCol.module C.TL).M) (j₂ j₁ : ι) : UU.A :=
  ∑ i₁, TwistEnd.val C.TL (C.ρL.toAlgebraHom (TwistCol.ent C.TR x j₂)) j₁ i₁ * TwistCol.ent C.TL y i₁

variable (x x' : (TwistCol.module C.TR).M) (y y' : (TwistCol.module C.TL).M) (j₂ j₁ : ι)

lemma raw_fR : C.iR.toAlgebraHom (C.T.f j₂) * C.raw x y j₂ j₁ = C.raw x y j₂ j₁ := by
  rw [raw, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i₁ _ ↦ by rw [← mul_assoc, C.ρL_fR j₂ _ (TwistCol.f_ent C.TR x j₂)]
lemma raw_fL : C.iL.toAlgebraHom (C.T.f j₁) * C.raw x y j₂ j₁ = C.raw x y j₂ j₁ := by
  rw [raw, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i₁ _ ↦ by
    rw [← mul_assoc]; exact congrArg (· * _) ((C.ρL.toAlgebraHom _).cut j₁ i₁).1
lemma raw_add_left : C.raw (x + x') y j₂ j₁ = C.raw x y j₂ j₁ + C.raw x' y j₂ j₁ := by
  rw [raw, raw, raw, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [TwistCol.ent_add, Pi.add_apply, map_add, cp_val_add, add_mul]
lemma raw_add_right : C.raw x (y + y') j₂ j₁ = C.raw x y j₂ j₁ + C.raw x y' j₂ j₁ := by
  rw [raw, raw, raw, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i₁ _ ↦ by rw [TwistCol.ent_add, Pi.add_apply, mul_add]
lemma raw_smul_left (r : R) : C.raw (r • x) y j₂ j₁ = r • C.raw x y j₂ j₁ := by
  rw [raw, raw, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [show TwistCol.ent C.TR (r • x) j₂ = r • TwistCol.ent C.TR x j₂ from rfl, map_smul, cp_val_smul, smul_mul_assoc]
lemma raw_smul_right (r : R) : C.raw x (r • y) j₂ j₁ = r • C.raw x y j₂ j₁ := by
  rw [raw, raw, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [show TwistCol.ent C.TL (r • y) i₁ = r • TwistCol.ent C.TL y i₁ from rfl, mul_smul_comm]
lemma raw_mem {p q : ℤ} (hx : x ∈ (TwistCol.module C.TR).grading q) (hy : y ∈ (TwistCol.module C.TL).grading p) :
    C.raw x y j₂ j₁ ∈ UU.grading (p + q - (C.T.deg j₁ + C.T.deg j₂)) :=
  Submodule.sum_mem _ fun i₁ _ ↦
    (show q - C.T.deg j₂ + C.T.deg i₁ - C.T.deg j₁ + (p - C.T.deg i₁) = p + q - (C.T.deg j₁ + C.T.deg j₂) by ring) ▸
      SetLike.mul_mem_graded (C.ρL.map_grading _ _ (hx j₂) j₁ i₁) (hy i₁)

lemma raw_d {p q : ℤ} (hx : x ∈ (TwistCol.module C.TR).grading q) (hy : y ∈ (TwistCol.module C.TL).grading p) :
    C.raw ((TwistCol.module C.TR).d x) y j₂ j₁ =
      (∑ i₂, ((C.T.deg j₁ * (C.T.deg i₂ - C.T.deg j₂ + 1)).negOnePow : ℤ) •
        (C.iL.toAlgebraHom (C.T.f j₁) * C.iR.toAlgebraHom (C.T.δ j₂ i₂) * C.raw x y i₂ j₁)) +
      ((C.T.deg j₂).negOnePow : ℤ) • (∑ k, C.iL.toAlgebraHom (C.T.δ j₁ k) * C.raw x y j₂ k) +
      ((C.T.deg j₁ + C.T.deg j₂).negOnePow : ℤ) • UU.d (C.raw x y j₂ j₁) -
      (q.negOnePow : ℤ) • C.raw x ((TwistCol.module C.TL).d y) j₂ j₁ := by
  have hL := C.ρL.map_grading _ _ (hx j₂)
  have e1 := TwistCol.ent_d C.TR x j₂
  have e2 : ∀ i₁, TwistEnd.val C.TL (C.ρL.toAlgebraHom (VU.d (TwistCol.ent C.TR x j₂))) j₁ i₁ = _ := fun i₁ ↦
    (congrArg (fun w ↦ TwistEnd.val C.TL w j₁ i₁) (C.ρL.map_d _)).trans (TwistEnd.val_dLin_homog C.TL hL j₁ i₁)
  have e3 : ∀ i₂ i₁, TwistEnd.val C.TL (C.ρL.toAlgebraHom (C.TR.δ j₂ i₂ * TwistCol.ent C.TR x i₂)) j₁ i₁ =
      ((C.T.deg j₁ * (C.T.deg i₂ - C.T.deg j₂ + 1)).negOnePow : ℤ) • (C.iL.toAlgebraHom (C.T.f j₁) *
        C.iR.toAlgebraHom (C.T.δ j₂ i₂) * TwistEnd.val C.TL (C.ρL.toAlgebraHom (TwistCol.ent C.TR x i₂)) j₁ i₁) := fun i₂ i₁ ↦ by
    rw [map_mul, cp_val_mul, Finset.sum_eq_single j₁ (fun k _ hk ↦ by
      rw [show C.TR.δ j₂ i₂ = C.iRV.toAlgebraHom (C.T.δ j₂ i₂) from rfl, C.ρL_iRV (C.T.δ_mem j₂ i₂),
        ite_eq_right hk.symm, zero_mul]) (by simp),
      show C.TR.δ j₂ i₂ = C.iRV.toAlgebraHom (C.T.δ j₂ i₂) from rfl, C.ρL_iRV (C.T.δ_mem j₂ i₂), ite_eq_left rfl,
      smul_mul_assoc]
  have e4 : ∀ i₁, TwistCol.ent C.TL ((TwistCol.module C.TL).d y) i₁ = _ := fun i₁ ↦ TwistCol.ent_d C.TL y i₁
  have e5 : UU.d (C.raw x y j₂ j₁) = ∑ i₁, (UU.d (TwistEnd.val C.TL (C.ρL.toAlgebraHom (TwistCol.ent C.TR x j₂)) j₁ i₁) *
        TwistCol.ent C.TL y i₁ + ((q - C.T.deg j₂ + C.T.deg i₁ - C.T.deg j₁).negOnePow : ℤ) •
        (TwistEnd.val C.TL (C.ρL.toAlgebraHom (TwistCol.ent C.TR x j₂)) j₁ i₁ * UU.d (TwistCol.ent C.TL y i₁))) := by
    rw [raw, map_sum]
    exact Finset.sum_congr rfl fun i₁ _ ↦ UU.leibniz _ _ _ _ (hL j₁ i₁) (hy i₁)
  have lhs : C.raw ((TwistCol.module C.TR).d x) y j₂ j₁ =
      (∑ i₁, ∑ i₂, ((C.T.deg j₁ * (C.T.deg i₂ - C.T.deg j₂ + 1)).negOnePow : ℤ) • (C.iL.toAlgebraHom (C.T.f j₁) *
        C.iR.toAlgebraHom (C.T.δ j₂ i₂) * (TwistEnd.val C.TL (C.ρL.toAlgebraHom (TwistCol.ent C.TR x i₂)) j₁ i₁ * TwistCol.ent C.TL y i₁))) +
      ((C.T.deg j₂).negOnePow : ℤ) • ((∑ i₁, ∑ k, C.iL.toAlgebraHom (C.T.δ j₁ k) *
          (TwistEnd.val C.TL (C.ρL.toAlgebraHom (TwistCol.ent C.TR x j₂)) k i₁ * TwistCol.ent C.TL y i₁)) +
        ((C.T.deg j₁).negOnePow : ℤ) • (∑ i₁, UU.d (TwistEnd.val C.TL (C.ρL.toAlgebraHom (TwistCol.ent C.TR x j₂)) j₁ i₁) * TwistCol.ent C.TL y i₁) -
        ((q - C.T.deg j₂).negOnePow : ℤ) • ∑ i₁, ∑ k, TwistEnd.val C.TL (C.ρL.toAlgebraHom (TwistCol.ent C.TR x j₂)) j₁ k *
          (C.iL.toAlgebraHom (C.T.δ k i₁) * TwistCol.ent C.TL y i₁)) := by
    have hX : ∀ i₁, TwistEnd.val C.TL (C.ρL.toAlgebraHom (TwistCol.ent C.TR ((TwistCol.module C.TR).d x) j₂)) j₁ i₁ =
        (∑ i₂, ((C.T.deg j₁ * (C.T.deg i₂ - C.T.deg j₂ + 1)).negOnePow : ℤ) • (C.iL.toAlgebraHom (C.T.f j₁) *
          C.iR.toAlgebraHom (C.T.δ j₂ i₂) * TwistEnd.val C.TL (C.ρL.toAlgebraHom (TwistCol.ent C.TR x i₂)) j₁ i₁)) +
        ((C.T.deg j₂).negOnePow : ℤ) • (∑ k, C.iL.toAlgebraHom (C.T.δ j₁ k) *
            TwistEnd.val C.TL (C.ρL.toAlgebraHom (TwistCol.ent C.TR x j₂)) k i₁ +
          ((C.T.deg j₁).negOnePow : ℤ) • UU.d (TwistEnd.val C.TL (C.ρL.toAlgebraHom (TwistCol.ent C.TR x j₂)) j₁ i₁) -
          ((q - C.T.deg j₂).negOnePow : ℤ) • ∑ k, TwistEnd.val C.TL (C.ρL.toAlgebraHom (TwistCol.ent C.TR x j₂)) j₁ k *
            C.iL.toAlgebraHom (C.T.δ k i₁)) := fun i₁ ↦ by
      rw [e1, map_add, map_sum, map_zsmul, cp_val_add, cp_val_sum, cp_val_zsmul, e2]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i₂ _ ↦ e3 i₂ i₁) rfl
    rw [raw]
    simp only [hX, add_mul, sub_mul, Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, smul_mul_assoc, mul_assoc,
      Finset.smul_sum, smul_add, smul_sub]
  have rhs : C.raw x ((TwistCol.module C.TL).d y) j₂ j₁ =
      (∑ i₁, ∑ k, TwistEnd.val C.TL (C.ρL.toAlgebraHom (TwistCol.ent C.TR x j₂)) j₁ k *
          (C.iL.toAlgebraHom (C.T.δ k i₁) * TwistCol.ent C.TL y i₁)) +
      ∑ i₁, ((C.T.deg i₁).negOnePow : ℤ) • (TwistEnd.val C.TL (C.ρL.toAlgebraHom (TwistCol.ent C.TR x j₂)) j₁ i₁ *
        UU.d (TwistCol.ent C.TL y i₁)) := by
    rw [raw, Finset.sum_comm]
    simp only [e4, sgn_TL, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_smul_comm]
    rfl
  have c1 : ∑ i₂, ((C.T.deg j₁ * (C.T.deg i₂ - C.T.deg j₂ + 1)).negOnePow : ℤ) •
        (C.iL.toAlgebraHom (C.T.f j₁) * C.iR.toAlgebraHom (C.T.δ j₂ i₂) * C.raw x y i₂ j₁) =
      ∑ i₁, ∑ i₂, ((C.T.deg j₁ * (C.T.deg i₂ - C.T.deg j₂ + 1)).negOnePow : ℤ) • (C.iL.toAlgebraHom (C.T.f j₁) *
        C.iR.toAlgebraHom (C.T.δ j₂ i₂) * (TwistEnd.val C.TL (C.ρL.toAlgebraHom (TwistCol.ent C.TR x i₂)) j₁ i₁ * TwistCol.ent C.TL y i₁)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i₂ _ ↦ by rw [raw, Finset.mul_sum, Finset.smul_sum]
  have c2 : ∑ k, C.iL.toAlgebraHom (C.T.δ j₁ k) * C.raw x y j₂ k = ∑ i₁, ∑ k, C.iL.toAlgebraHom (C.T.δ j₁ k) *
          (TwistEnd.val C.TL (C.ρL.toAlgebraHom (TwistCol.ent C.TR x j₂)) k i₁ * TwistCol.ent C.TL y i₁) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i₂ _ ↦ by rw [raw, Finset.mul_sum]
  have s1 : ∀ i₁, ((C.T.deg j₁ + C.T.deg j₂ + (q - C.T.deg j₂ + C.T.deg i₁ - C.T.deg j₁)).negOnePow : ℤ) =
      ((q + C.T.deg i₁).negOnePow : ℤ) := fun i₁ ↦ sgn_eq 0 (by ring)
  have s2 : ((C.T.deg j₂ + (q - C.T.deg j₂)).negOnePow : ℤ) = (q.negOnePow : ℤ) := sgn_eq 0 (by ring)
  have s3 : ((C.T.deg j₂ + C.T.deg j₁).negOnePow : ℤ) = ((C.T.deg j₁ + C.T.deg j₂).negOnePow : ℤ) := sgn_eq 0 (by ring)
  rw [lhs, rhs, c1, c2, e5]
  simp only [smul_add, smul_sub, smul_sgn, Finset.sum_add_distrib, Finset.smul_sum, s1, s2, s3]
  abel

lemma raw_mul_right (s : VU.A) (xs : (TwistCol.module C.TR).M) (ys : (TwistCol.module C.TL).M)
    (hxs : TwistCol.ent C.TR xs j₂ = TwistCol.ent C.TR x j₂ * s)
    (hys : ∀ k, TwistCol.ent C.TL ys k = ∑ i, TwistEnd.val C.TL (C.ρL.toAlgebraHom s) k i * TwistCol.ent C.TL y i) :
    C.raw xs y j₂ j₁ = C.raw x ys j₂ j₁ := by
  simp only [raw, hxs, hys, map_mul, cp_val_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

lemma raw_act (s : VV.A) (xs : (TwistCol.module C.TR).M)
    (hxs : TwistCol.ent C.TR xs j₂ = ∑ i, TwistEnd.val C.TR (C.ρR.toAlgebraHom s) j₂ i * TwistCol.ent C.TR x i) :
    C.raw xs y j₂ j₁ = ∑ i₂, ∑ k, C.W s j₂ i₂ j₁ k * C.raw x y i₂ k := by
  have hX : ∀ i₁, TwistEnd.val C.TL (C.ρL.toAlgebraHom (TwistCol.ent C.TR xs j₂)) j₁ i₁ =
      ∑ i₂, ∑ k, C.W s j₂ i₂ j₁ k * TwistEnd.val C.TL (C.ρL.toAlgebraHom (TwistCol.ent C.TR x i₂)) k i₁ := fun i₁ ↦ by
    rw [hxs, map_sum, cp_val_sum]
    exact Finset.sum_congr rfl fun i₂ _ ↦ by rw [map_mul, cp_val_mul]; rfl
  simp only [raw, hX, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i₂ _ ↦ Finset.sum_comm

lemma raw_zsmul_left (n : ℤ) : C.raw (n • x) y j₂ j₁ = n • C.raw x y j₂ j₁ := by
  rw [← Int.cast_smul_eq_zsmul R, raw_smul_left, Int.cast_smul_eq_zsmul]
lemma raw_zsmul_right (n : ℤ) : C.raw x (n • y) j₂ j₁ = n • C.raw x y j₂ j₁ := by
  rw [← Int.cast_smul_eq_zsmul R, raw_smul_right, Int.cast_smul_eq_zsmul]

/-- Right multiplication on columns over `TR`. -/
def opR (s : VU.A) (x : (TwistCol.module C.TR).M) : (TwistCol.module C.TR).M :=
  let _ := (TwistCol.module C.TR).rmodule; op s • x
lemma ent_opR (s : VU.A) (j : ι) : TwistCol.ent C.TR (C.opR s x) j = TwistCol.ent C.TR x j * s := rfl
/-- Matrix action on columns over `TL`. -/
def actL (s : VU.A) (y : (TwistCol.module C.TL).M) : (TwistCol.module C.TL).M :=
  TwistEnd.mulVec C.TL (C.ρL.toAlgebraHom s) y
/-- Matrix action on columns over `TR`. -/
def actR (s : VV.A) (x : (TwistCol.module C.TR).M) : (TwistCol.module C.TR).M :=
  TwistEnd.mulVec C.TR (C.ρR.toAlgebraHom s) x
lemma raw_opR (s : VU.A) : C.raw (C.opR s x) y j₂ j₁ = C.raw x (C.actL s y) j₂ j₁ :=
  C.raw_mul_right x y j₂ j₁ s _ _ rfl fun _ ↦ rfl
lemma raw_actR (s : VV.A) : C.raw (C.actR s x) y j₂ j₁ = ∑ i₂, ∑ k, C.W s j₂ i₂ j₁ k * C.raw x y i₂ k :=
  C.raw_act x y j₂ j₁ s _ rfl

section Beta

variable {V : DifferentialGradedAlgebra.{0, 0} R} (σ : VV.Hom V) (Ψ : V.Hom (TwistEnd.dga C.P))
  (hΨ : C.phi = Ψ.comp σ)
  (e : UU.A) (he0 : e ∈ UU.grading 0) (hei : e * e = e) (hed : UU.d e = 0)
  (hp0 : C.t.toAlgebraHom e ∈ D.grading 0) (hpi : C.t.toAlgebraHom e * C.t.toAlgebraHom e = C.t.toAlgebraHom e)
  (hpd : D.d (C.t.toAlgebraHom e) = 0)

/-- The cut of the first-coordinate bimodule. -/
abbrev Y : DifferentialGradedModule.{0, 0, 0} (oppAlgebra VU) :=
  leftIdemCut (TwistEnd.bimodule C.TL C.ρL) e he0 hei hed
/-- The second-coordinate bimodule, with both sides reversed. -/
abbrev N : Bimodule (oppAlgebra VU) (oppAlgebra VV) := oppBim (TwistEnd.bimodule C.TR C.ρR)
/-- The cut of the two-coordinate bimodule. -/
abbrev Z : DifferentialGradedModule.{0, 0, 0} (oppAlgebra VV) :=
  restrictScalars (oppHom σ) (leftIdemCut (TwistEnd.bimodule C.P Ψ) (C.t.toAlgebraHom e) hp0 hpi hpd)

/-- The signed pairing in bidegree `(p, q)`. -/
def mkZ (p q : ℤ) (y : (C.Y e he0 hei hed).M) (x : C.N.rightModule.M) : (C.Z σ Ψ e hp0 hpi hpd).M :=
  ⟨⟨fun j ↦ ((C.T.deg j.1 * C.T.deg j.2 + p * q).negOnePow : ℤ) • C.t.toAlgebraHom (C.raw x y.1 j.2 j.1), fun j ↦ by
      dsimp only
      rw [C.P_f, mul_smul_comm, ← map_mul, C.comm_f, mul_assoc, raw_fL, raw_fR]⟩,
    TwistCol.ent_ext _ (funext fun j ↦ by
      change (((C.T.deg j.1 * C.T.deg j.2 + p * q).negOnePow : ℤ) • C.t.toAlgebraHom (C.raw x y.1 j.2 j.1)) * C.t.toAlgebraHom e = _
      rw [smul_mul_assoc, ← map_mul, raw, Finset.sum_mul]
      refine congrArg _ (congrArg C.t.toAlgebraHom (Finset.sum_congr rfl fun i₁ _ ↦ ?_))
      rw [mul_assoc]
      exact congrArg (_ * ·) (congrArg (fun w ↦ TwistCol.ent C.TL w i₁) y.2))⟩

lemma ent_mkZ (p q : ℤ) (y : (C.Y e he0 hei hed).M) (x : C.N.rightModule.M) (j : ι × ι) :
    TwistCol.ent C.P (C.mkZ σ Ψ e he0 hei hed hp0 hpi hpd p q y x).1 j =
      ((C.T.deg j.1 * C.T.deg j.2 + p * q).negOnePow : ℤ) • C.t.toAlgebraHom (C.raw x y.1 j.2 j.1) := rfl

lemma Z_ext {z z' : (C.Z σ Ψ e hp0 hpi hpd).M} (h : ∀ j, TwistCol.ent C.P z.1 j = TwistCol.ent C.P z'.1 j) : z = z' :=
  Subtype.ext (TwistCol.ent_ext _ (funext h))

/-- The pairing as a bilinear map. -/
def betaLin : (C.Y e he0 hei hed).M →ₗ[R] C.N.rightModule.M →ₗ[R] (C.Z σ Ψ e hp0 hpi hpd).M :=
  cpGlue (C.Y e he0 hei hed).grading C.N.rightModule.grading fun p q ↦
    LinearMap.mk₂ R (C.mkZ σ Ψ e he0 hei hed hp0 hpi hpd p q)
      (fun a b x ↦ C.Z_ext σ Ψ e hp0 hpi hpd fun j ↦ by
        refine (congrArg (fun w ↦ _ • C.t.toAlgebraHom w) (C.raw_add_right x a.1 b.1 j.2 j.1)).trans ?_
        rw [map_add, smul_add]; rfl)
      (fun r a x ↦ C.Z_ext σ Ψ e hp0 hpi hpd fun j ↦ by
        refine (congrArg (fun w ↦ _ • C.t.toAlgebraHom w) (C.raw_smul_right x a.1 j.2 j.1 r)).trans ?_
        rw [map_smul, smul_comm _ r]; rfl)
      (fun y a b ↦ C.Z_ext σ Ψ e hp0 hpi hpd fun j ↦ by
        refine (congrArg (fun w ↦ _ • C.t.toAlgebraHom w) (C.raw_add_left a b y.1 j.2 j.1)).trans ?_
        rw [map_add, smul_add]; rfl)
      (fun r y a ↦ C.Z_ext σ Ψ e hp0 hpi hpd fun j ↦ by
        refine (congrArg (fun w ↦ _ • C.t.toAlgebraHom w) (C.raw_smul_left a y.1 j.2 j.1 r)).trans ?_
        rw [map_smul, smul_comm _ r]; rfl)

lemma betaLin_homog {p q : ℤ} {y : (C.Y e he0 hei hed).M} {x : C.N.rightModule.M}
    (hy : y ∈ (C.Y e he0 hei hed).grading p) (hx : x ∈ C.N.rightModule.grading q) :
    C.betaLin σ Ψ e he0 hei hed hp0 hpi hpd y x = C.mkZ σ Ψ e he0 hei hed hp0 hpi hpd p q y x :=
  cpGlue_homog _ _ _ hy hx

lemma mkZ_mem {p q : ℤ} {y : (C.Y e he0 hei hed).M} {x : C.N.rightModule.M}
    (hy : y ∈ (C.Y e he0 hei hed).grading p) (hx : x ∈ C.N.rightModule.grading q) :
    C.mkZ σ Ψ e he0 hei hed hp0 hpi hpd p q y x ∈ (C.Z σ Ψ e hp0 hpi hpd).grading (p + q) := fun j ↦ by
  change ((C.T.deg j.1 * C.T.deg j.2 + p * q).negOnePow : ℤ) • C.t.toAlgebraHom (C.raw x y.1 j.2 j.1) ∈
    D.grading (p + q - C.P.deg j)
  rw [C.P_deg]
  exact zsmul_mem (C.t.map_grading _ _ (C.raw_mem x y.1 j.2 j.1 hx hy)) _

lemma mkZ_d {p q : ℤ} {y : (C.Y e he0 hei hed).M} {x : C.N.rightModule.M}
    (hy : y ∈ (C.Y e he0 hei hed).grading p) (hx : x ∈ C.N.rightModule.grading q) :
    (C.Z σ Ψ e hp0 hpi hpd).d (C.mkZ σ Ψ e he0 hei hed hp0 hpi hpd p q y x) =
      C.mkZ σ Ψ e he0 hei hed hp0 hpi hpd (p + 1) q ((C.Y e he0 hei hed).d y) x +
        (p.negOnePow : ℤ) • C.mkZ σ Ψ e he0 hei hed hp0 hpi hpd p (q + 1) y (C.N.rightModule.d x) :=
  C.Z_ext σ Ψ e hp0 hpi hpd fun ⟨j₁, j₂⟩ ↦ by
    refine (TwistCol.ent_d C.P _ (j₁, j₂)).trans ?_
    change ∑ i, C.P.δ (j₁, j₂) i * (((C.T.deg i.1 * C.T.deg i.2 + p * q).negOnePow : ℤ) • C.t.toAlgebraHom (C.raw x y.1 i.2 i.1)) +
        TwistCol.sgn C.P (j₁, j₂) • D.d (((C.T.deg j₁ * C.T.deg j₂ + p * q).negOnePow : ℤ) • C.t.toAlgebraHom (C.raw x y.1 j₂ j₁)) =
      ((C.T.deg j₁ * C.T.deg j₂ + (p + 1) * q).negOnePow : ℤ) • C.t.toAlgebraHom (C.raw x ((TwistCol.module C.TL).d y.1) j₂ j₁) +
      (p.negOnePow : ℤ) • (((C.T.deg j₁ * C.T.deg j₂ + p * (q + 1)).negOnePow : ℤ) •
        C.t.toAlgebraHom (C.raw ((TwistCol.module C.TR).d x) y.1 j₂ j₁))
    rw [C.sum_Pδ_left (j₁, j₂)
        (fun i ↦ ((C.T.deg i.1 * C.T.deg i.2 + p * q).negOnePow : ℤ) • C.t.toAlgebraHom (C.raw x y.1 i.2 i.1))
        (fun i ↦ by rw [mul_smul_comm, ← map_mul, raw_fR]), C.raw_d x y.1 j₂ j₁ hx hy, C.sgn_P]
    simp only [map_add, map_sub, map_sum, map_zsmul, map_mul, C.t.map_d, Finset.smul_sum, smul_add, smul_sub,
      smul_sgn, mul_smul_comm, mul_assoc]
    have k1 : ∀ i₁, ((p + (C.T.deg j₁ * C.T.deg j₂ + p * (q + 1) + C.T.deg j₂)).negOnePow : ℤ) =
        ((C.T.deg j₂ * (C.T.deg i₁ - C.T.deg j₁ + 1) + (C.T.deg i₁ * C.T.deg j₂ + p * q)).negOnePow : ℤ) :=
      fun i₁ ↦ sgn_eq (p + C.T.deg j₁ * C.T.deg j₂ - C.T.deg i₁ * C.T.deg j₂) (by ring)
    have k2 : ∀ i₂, ((p + (C.T.deg j₁ * C.T.deg j₂ + p * (q + 1) + C.T.deg j₁ * (C.T.deg i₂ - C.T.deg j₂ + 1))).negOnePow : ℤ) =
        ((C.T.deg j₁ + (C.T.deg j₁ * C.T.deg i₂ + p * q)).negOnePow : ℤ) := fun i₂ ↦ sgn_eq p (by ring)
    have k3 : ((p + (C.T.deg j₁ * C.T.deg j₂ + p * (q + 1) + (C.T.deg j₁ + C.T.deg j₂))).negOnePow : ℤ) =
        ((C.T.deg j₁ + C.T.deg j₂ + (C.T.deg j₁ * C.T.deg j₂ + p * q)).negOnePow : ℤ) := sgn_eq p (by ring)
    have k4 : ((p + (C.T.deg j₁ * C.T.deg j₂ + p * (q + 1) + q)).negOnePow : ℤ) =
        ((C.T.deg j₁ * C.T.deg j₂ + (p + 1) * q).negOnePow : ℤ) := sgn_eq p (by ring)
    rw [k3, k4]
    simp only [k2, ← k1]
    abel

lemma Y_smul {p r : ℤ} (s : (oppAlgebra VU).grading r) (y : (C.Y e he0 hei hed).grading p) :
    (op s.1 • y.1 : (C.Y e he0 hei hed).M).1 = ((r * p).negOnePow : ℤ) • C.actL ((rev VU).symm s.1) y.1.1 :=
  TwistCol.ent_ext C.TL (funext fun j ↦ cp_bim_smul C.TL C.ρL s ⟨y.1.1, y.2⟩ j)

lemma N_smul {q r : ℤ} (s : (oppAlgebra VV).grading r) (x : C.N.rightModule.grading q) :
    (op s.1 • x.1 : C.N.rightModule.M) = ((r * q).negOnePow : ℤ) • C.actR ((rev VV).symm s.1) x.1 :=
  TwistCol.ent_ext C.TR (funext fun j ↦ cp_bim_smul C.TR C.ρR s x j)

lemma N_left {q r : ℤ} (s : (oppAlgebra VU).grading r) (x : C.N.rightModule.grading q) :
    leftActionTotal (oppAlgebra VU) (oppAlgebra VV) C.N.rightModule C.N.leftAction.val s.1 x.1 =
      ((r * q).negOnePow : ℤ) • C.opR ((rev VU).symm s.1) x.1 := by
  have h1 := oppBim_leftAction_eq' (TwistEnd.bimodule C.TR C.ρR) s x
  rw [oppLeftActionRingHom_apply_mem (TwistEnd.bimodule C.TR C.ρR).rightModule s.2 x.2] at h1
  exact h1.trans (by rw [← Int.cast_smul_eq_zsmul R]; rfl)

lemma N_left_coe {q r n : ℤ} (hn : q + r = n) (s : (oppAlgebra VU).grading r) (x : C.N.rightModule.grading q) :
    ((show C.N.rightModule.grading n from (C.N.leftAction.val.action r s).v q n hn x) : C.N.rightModule.M) =
      ((r * q).negOnePow : ℤ) • C.opR ((rev VU).symm s.1) x.1 :=
  ((LinearMap.congr_fun (leftActionTotal_apply _ _ C.N.rightModule C.N.leftAction.val r s) x.1).trans
    (totalizeCochain_apply_of_eq _ _ r q n hn _ x)).symm.trans (C.N_left s x)

lemma Z_smul {m r : ℤ} (s : (oppAlgebra VV).grading r) (z : (C.Z σ Ψ e hp0 hpi hpd).grading m) (j : ι × ι) :
    TwistCol.ent C.P (op s.1 • z.1 : (C.Z σ Ψ e hp0 hpi hpd).M).1 j =
      ((r * m).negOnePow : ℤ) • ∑ i, TwistEnd.val C.P (Ψ.toAlgebraHom (σ.toAlgebraHom ((rev VV).symm s.1))) j i *
        TwistCol.ent C.P z.1.1 i := by
  have hσ : (rev V).symm ((oppHom σ).toAlgebraHom s.1) = σ.toAlgebraHom ((rev VV).symm s.1) :=
    (rev V).symm_apply_apply _
  rw [← hσ]
  exact cp_bim_smul C.P Ψ ⟨(oppHom σ).toAlgebraHom s.1, (oppHom σ).map_grading r s.1 s.2⟩ ⟨z.1.1, z.2⟩ j

include hΨ in
lemma mkZ_right {p q r : ℤ} (y : (C.Y e he0 hei hed).grading p) (x : C.N.rightModule.grading q)
    (s : (oppAlgebra VV).grading r) :
    C.mkZ σ Ψ e he0 hei hed hp0 hpi hpd p (q + r) y.1 (op s.1 • x.1) =
      op s.1 • C.mkZ σ Ψ e he0 hei hed hp0 hpi hpd p q y.1 x.1 :=
  C.Z_ext σ Ψ e hp0 hpi hpd fun ⟨j₁, j₂⟩ ↦ by
    refine Eq.trans ?_ (C.Z_smul σ Ψ e hp0 hpi hpd s ⟨_, C.mkZ_mem σ Ψ e he0 hei hed hp0 hpi hpd y.2 x.2⟩ (j₁, j₂)).symm
    have hv : ∀ i, TwistEnd.val C.P (Ψ.toAlgebraHom (σ.toAlgebraHom ((rev VV).symm s.1))) (j₁, j₂) i =
        C.phiVal ((rev VV).symm s.1) (j₁, j₂) i := fun i ↦
      (congrArg (fun g ↦ TwistEnd.val C.P (g.toAlgebraHom ((rev VV).symm s.1)) (j₁, j₂) i) hΨ).symm
    simp only [hv, ent_mkZ]
    rw [N_smul, raw_zsmul_left, raw_actR, Fintype.sum_prod_type_right]
    simp only [phiVal, map_zsmul, map_sum, map_mul, smul_mul_assoc, mul_smul_comm, smul_sgn, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i₂ _ ↦ Finset.sum_congr rfl fun k _ ↦ congrArg (· • _) ?_
    exact sgn_eq (-(C.T.deg k * C.T.deg i₂)) (by ring)

lemma mkZ_balance {p q r : ℤ} (y : (C.Y e he0 hei hed).grading p) (x : C.N.rightModule.grading q)
    (s : (oppAlgebra VU).grading r) :
    C.mkZ σ Ψ e he0 hei hed hp0 hpi hpd (p + r) q (op s.1 • y.1) x.1 =
      C.mkZ σ Ψ e he0 hei hed hp0 hpi hpd p (q + r) y.1 (((r * q).negOnePow : ℤ) • C.opR ((rev VU).symm s.1) x.1) :=
  C.Z_ext σ Ψ e hp0 hpi hpd fun ⟨j₁, j₂⟩ ↦ by
    rw [ent_mkZ, ent_mkZ, Y_smul, raw_zsmul_right]
    refine Eq.trans ?_ (congrArg (fun w ↦ _ • C.t.toAlgebraHom w) (C.raw_zsmul_left (C.opR ((rev VU).symm s.1) x.1) y.1.1 j₂ j₁ _)).symm
    rw [raw_opR, map_zsmul, map_zsmul, smul_sgn, smul_sgn]
    exact congrArg (· • _) (sgn_eq 0 (by ring))

/-- The balanced bilinear map of the transfer. -/
def beta : BalancedBilinearMap (C.Y e he0 hei hed) C.N (C.Z σ Ψ e hp0 hpi hpd) where
  toLinearMap := C.betaLin σ Ψ e he0 hei hed hp0 hpi hpd
  map_grading p q y x := by
    rw [C.betaLin_homog σ Ψ e he0 hei hed hp0 hpi hpd y.2 x.2]
    exact C.mkZ_mem σ Ψ e he0 hei hed hp0 hpi hpd y.2 x.2
  map_d p y x := by
    induction x using DirectSum.Decomposition.inductionOn C.N.rightModule.grading with
    | zero => simp only [map_zero, smul_zero, add_zero]
    | add u v hu hv => simp only [map_add, hu, hv, smul_add]; abel
    | @homogeneous q x =>
      rw [C.betaLin_homog σ Ψ e he0 hei hed hp0 hpi hpd y.2 x.2,
        C.betaLin_homog σ Ψ e he0 hei hed hp0 hpi hpd ((C.Y e he0 hei hed).d_mem p y.1 y.2) x.2,
        C.betaLin_homog σ Ψ e he0 hei hed hp0 hpi hpd y.2 (C.N.rightModule.d_mem q x.1 x.2)]
      exact C.mkZ_d σ Ψ e he0 hei hed hp0 hpi hpd y.2 x.2
  balance p q r y x s := by
    rw [C.betaLin_homog σ Ψ e he0 hei hed hp0 hpi hpd ((C.Y e he0 hei hed).smul_mem p r y.1 s.1 y.2 s.2) x.2,
      C.betaLin_homog σ Ψ e he0 hei hed hp0 hpi hpd y.2 (Submodule.coe_mem _), C.N_left_coe rfl s x]
    exact C.mkZ_balance σ Ψ e he0 hei hed hp0 hpi hpd y x s
  map_right y x s := by
    induction s using DirectSum.Decomposition.inductionOn (oppAlgebra VV).grading with
    | zero => simp only [MulOpposite.op_zero, zero_smul, map_zero]
    | add u v hu hv => simp only [MulOpposite.op_add, add_smul, map_add, hu, hv]
    | @homogeneous r s =>
      induction y using DirectSum.Decomposition.inductionOn (C.Y e he0 hei hed).grading with
      | zero => simp only [map_zero, LinearMap.zero_apply, smul_zero]
      | add u v hu hv => simp only [map_add, LinearMap.add_apply, smul_add, hu, hv]
      | @homogeneous p y =>
        induction x using DirectSum.Decomposition.inductionOn C.N.rightModule.grading with
        | zero => simp only [smul_zero, map_zero]
        | add u v hu hv => simp only [smul_add, map_add, hu, hv]
        | @homogeneous q x =>
          rw [C.betaLin_homog σ Ψ e he0 hei hed hp0 hpi hpd y.2 (C.N.rightModule.smul_mem q r x.1 s.1 x.2 s.2),
            C.betaLin_homog σ Ψ e he0 hei hed hp0 hpi hpd y.2 x.2]
          exact C.mkZ_right σ Ψ hΨ e he0 hei hed hp0 hpi hpd y x s

/-- The generator of `N` at the index `j₂`. -/
def single (j₂ : ι) : C.N.rightModule.M :=
  (⟨fun i ↦ if i = j₂ then C.TR.f j₂ else 0, fun i ↦ by
    dsimp only; split_ifs with h
    · subst h; exact C.TR.f_idem i
    · exact mul_zero _⟩ : (TwistCol.module C.TR).M)
lemma ent_single (j₂ i : ι) : TwistCol.ent C.TR (C.single j₂) i = if i = j₂ then C.TR.f j₂ else 0 := rfl
lemma single_mem (j₂ : ι) : C.single j₂ ∈ C.N.rightModule.grading (C.T.deg j₂) := fun i ↦ by
  change (if i = j₂ then C.TR.f j₂ else 0) ∈ _
  split_ifs with h
  · subst h; exact (show (0 : ℤ) = C.T.deg i - C.T.deg i by ring) ▸ C.TR.f_mem i
  · exact zero_mem _

lemma raw_single (j₂ k₂ k₁ : ι) (y : (TwistCol.module C.TL).M) :
    C.raw (C.single j₂) y k₂ k₁ =
      if k₂ = j₂ then C.iR.toAlgebraHom (C.T.f j₂) * TwistCol.ent C.TL y k₁ else 0 := by
  rw [raw, show TwistCol.ent C.TR (C.single j₂) k₂ = _ from rfl]
  split_ifs with h
  · have e : ∀ i, TwistEnd.val C.TL (C.ρL.toAlgebraHom (C.TR.f j₂)) k₁ i =
        if k₁ = i then C.iL.toAlgebraHom (C.T.f k₁) * C.iR.toAlgebraHom (C.T.f j₂) else 0 := fun i ↦ by
      refine (C.ρL_iRV (C.T.f_mem j₂) k₁ i).trans ?_
      rw [mul_zero, sgn_zero, one_smul]
    rw [Finset.sum_eq_single k₁ (fun i _ hi ↦ by
      rw [show TwistCol.ent C.TR (C.single j₂) k₂ = if k₂ = j₂ then C.TR.f j₂ else 0 from rfl, ite_eq_left h, e,
        ite_eq_right hi.symm, zero_mul]) (by simp),
      show TwistCol.ent C.TR (C.single j₂) k₂ = if k₂ = j₂ then C.TR.f j₂ else 0 from rfl, ite_eq_left h, e,
      ite_eq_left rfl, C.comm_f, mul_assoc]
    exact congrArg (_ * ·) (TwistCol.f_ent C.TL y k₁)
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [show TwistCol.ent C.TR (C.single j₂) k₂ = if k₂ = j₂ then C.TR.f j₂ else 0 from rfl, ite_eq_right h, map_zero,
      cp_val0, zero_mul]

/-- The `j₂`-th column of an element of `Z`, carried back to `UU`. -/
def yOf (z : (C.Z σ Ψ e hp0 hpi hpd).M) (j₂ : ι) : (C.Y e he0 hei hed).M :=
  ⟨⟨fun j₁ ↦ ((C.T.deg j₁ * C.T.deg j₂).negOnePow : ℤ) • C.t'.toAlgebraHom (TwistCol.ent C.P z.1 (j₁, j₂)), fun j₁ ↦ by
      dsimp only
      have h := congrArg C.t'.toAlgebraHom (TwistCol.f_ent C.P z.1 (j₁, j₂))
      rw [map_mul, C.P_f, C.t't] at h
      change C.iL.toAlgebraHom (C.T.f j₁) * _ = _
      rw [mul_smul_comm]
      refine congrArg _ ?_
      rw [← h, ← mul_assoc, ← mul_assoc, ← map_mul, C.T.f_idem]⟩,
    TwistCol.ent_ext _ (funext fun j₁ ↦ by
      change (((C.T.deg j₁ * C.T.deg j₂).negOnePow : ℤ) • C.t'.toAlgebraHom (TwistCol.ent C.P z.1 (j₁, j₂))) * e = _
      have h := congrArg C.t'.toAlgebraHom (congrArg (fun w ↦ TwistCol.ent C.P w (j₁, j₂)) z.2)
      change C.t'.toAlgebraHom (TwistCol.ent C.P z.1 (j₁, j₂) * C.t.toAlgebraHom e) = _ at h
      rw [map_mul, C.t't] at h
      rw [smul_mul_assoc]; exact congrArg _ h)⟩

lemma ent_yOf (z : (C.Z σ Ψ e hp0 hpi hpd).M) (j₂ j₁ : ι) :
    TwistCol.ent C.TL (C.yOf σ Ψ e he0 hei hed hp0 hpi hpd z j₂).1 j₁ =
      ((C.T.deg j₁ * C.T.deg j₂).negOnePow : ℤ) • C.t'.toAlgebraHom (TwistCol.ent C.P z.1 (j₁, j₂)) := rfl

lemma yOf_mem {m : ℤ} {z : (C.Z σ Ψ e hp0 hpi hpd).M} (hz : z ∈ (C.Z σ Ψ e hp0 hpi hpd).grading m) (j₂ : ι) :
    C.yOf σ Ψ e he0 hei hed hp0 hpi hpd z j₂ ∈ (C.Y e he0 hei hed).grading (m - C.T.deg j₂) := fun j₁ ↦ by
  have h := C.t'.map_grading _ _ (hz (j₁, j₂))
  rw [show m - C.P.deg (j₁, j₂) = m - C.T.deg j₂ - C.T.deg j₁ by rw [C.P_deg]; ring] at h
  exact zsmul_mem h _

/-- `yOf` as a linear map. -/
def yOfLin (j₂ : ι) : (C.Z σ Ψ e hp0 hpi hpd).M →ₗ[R] (C.Y e he0 hei hed).M where
  toFun z := C.yOf σ Ψ e he0 hei hed hp0 hpi hpd z j₂
  map_add' a b := Subtype.ext (TwistCol.ent_ext _ (funext fun j₁ ↦ by
    exact (congrArg (((C.T.deg j₁ * C.T.deg j₂).negOnePow : ℤ) • ·)
      (map_add C.t'.toAlgebraHom (TwistCol.ent C.P a.1 (j₁, j₂)) (TwistCol.ent C.P b.1 (j₁, j₂)))).trans (smul_add _ _ _)))
  map_smul' r a := Subtype.ext (TwistCol.ent_ext _ (funext fun j₁ ↦ by
    exact (congrArg (((C.T.deg j₁ * C.T.deg j₂).negOnePow : ℤ) • ·)
      (map_smul C.t'.toAlgebraHom r (TwistCol.ent C.P a.1 (j₁, j₂)))).trans (smul_comm _ r _)))

/-- The pure tensor pairing. -/
abbrev pureT : (C.Y e he0 hei hed).M →ₗ[R] C.N.rightModule.M →ₗ[R] (tensorObj C.N (C.Y e he0 hei hed)).M :=
  ((tensorDGFunctor C.N).pure (C.Y e he0 hei hed)).toLinearMap

/-- The candidate inverse, in degree `m`. -/
def invHomog (m : ℤ) : (C.Z σ Ψ e hp0 hpi hpd).M →ₗ[R] (tensorObj C.N (C.Y e he0 hei hed)).M :=
  ∑ j₂, ((m * C.T.deg j₂ + C.T.deg j₂).negOnePow : ℤ) •
    ((C.pureT e he0 hei hed).flip (C.single j₂)).comp (C.yOfLin σ Ψ e he0 hei hed hp0 hpi hpd j₂)

lemma invHomog_apply (m : ℤ) (z : (C.Z σ Ψ e hp0 hpi hpd).M) :
    C.invHomog σ Ψ e he0 hei hed hp0 hpi hpd m z = ∑ j₂, ((m * C.T.deg j₂ + C.T.deg j₂).negOnePow : ℤ) •
      C.pureT e he0 hei hed (C.yOf σ Ψ e he0 hei hed hp0 hpi hpd z j₂) (C.single j₂) := by
  rw [invHomog, LinearMap.sum_apply]; rfl

/-- The candidate inverse. -/
def invLin : (C.Z σ Ψ e hp0 hpi hpd).M →ₗ[R] (tensorObj C.N (C.Y e he0 hei hed)).M :=
  (DirectSum.toModule R ℤ _ fun m ↦ (C.invHomog σ Ψ e he0 hei hed hp0 hpi hpd m).comp
    ((C.Z σ Ψ e hp0 hpi hpd).grading m).subtype).comp
    (DirectSum.decomposeLinearEquiv (C.Z σ Ψ e hp0 hpi hpd).grading).toLinearMap

lemma invLin_homog {m : ℤ} {z : (C.Z σ Ψ e hp0 hpi hpd).M} (hz : z ∈ (C.Z σ Ψ e hp0 hpi hpd).grading m) :
    C.invLin σ Ψ e he0 hei hed hp0 hpi hpd z = C.invHomog σ Ψ e he0 hei hed hp0 hpi hpd m z := by
  have e1 : DirectSum.decompose (C.Z σ Ψ e hp0 hpi hpd).grading z =
      DirectSum.lof R ℤ (fun p ↦ (C.Z σ Ψ e hp0 hpi hpd).grading p) m ⟨z, hz⟩ := DirectSum.decompose_of_mem _ hz
  simp only [invLin, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, DirectSum.decomposeLinearEquiv_apply, e1,
    DirectSum.toModule_lof, Submodule.subtype_apply]

/-- Every homogeneous column over `TR` is a signed combination of generators. -/
lemma N_decomp {q : ℤ} (x : C.N.rightModule.grading q) : x.1 = ∑ j₂, C.opR (TwistCol.ent C.TR x.1 j₂) (C.single j₂) :=
  TwistCol.ent_ext C.TR (funext fun i ↦ by
    have hs : ∀ (s : Finset ι) (g : ι → (TwistCol.module C.TR).M), TwistCol.ent C.TR (∑ k ∈ s, g k) i =
        ∑ k ∈ s, TwistCol.ent C.TR (g k) i := fun s g ↦ by
      induction s using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, TwistCol.ent_add, Pi.add_apply, ih]
    refine Eq.trans ?_ (hs Finset.univ _).symm
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by
      change (if i = j then C.TR.f j else 0) * _ = 0
      rw [ite_eq_right hj.symm, zero_mul]) (by simp)]
    change _ = (if i = i then C.TR.f i else 0) * TwistCol.ent C.TR x.1 i
    rw [ite_eq_left rfl]; exact (TwistCol.f_ent C.TR x.1 i).symm)

lemma even_self (a : ℤ) : ∃ k, a * (a + 1) = 2 * k := by
  obtain ⟨k, hk⟩ := Int.even_mul_succ_self a; exact ⟨k, by rw [hk]; ring⟩

/-- `y ⊗ x` is recovered from its image in `Z`. -/
lemma inv_beta {p q : ℤ} (y : (C.Y e he0 hei hed).grading p) (x : C.N.rightModule.grading q) :
    C.invHomog σ Ψ e he0 hei hed hp0 hpi hpd (p + q) (C.mkZ σ Ψ e he0 hei hed hp0 hpi hpd p q y.1 x.1) =
      C.pureT e he0 hei hed y.1 x.1 := by
  rw [invHomog_apply]
  refine Eq.trans ?_ (congrArg (C.pureT e he0 hei hed y.1) (C.N_decomp x)).symm
  rw [map_sum]
  refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
  let s : (oppAlgebra VU).grading (q - C.T.deg j₂) :=
    ⟨rev VU (TwistCol.ent C.TR x.1 j₂), (rev_mem VU _ _).mpr (x.2 j₂)⟩
  have hs : (rev VU).symm s.1 = TwistCol.ent C.TR x.1 j₂ := (rev VU).symm_apply_apply _
  have hb := ((tensorDGFunctor C.N).pure (C.Y e he0 hei hed)).balance p (C.T.deg j₂) (q - C.T.deg j₂) y
    ⟨C.single j₂, C.single_mem j₂⟩ s
  rw [C.N_left_coe rfl s ⟨C.single j₂, C.single_mem j₂⟩, hs] at hb
  have hy : (op s.1 • y.1 : (C.Y e he0 hei hed).M) = (((q - C.T.deg j₂) * p + p * q).negOnePow : ℤ) •
      C.yOf σ Ψ e he0 hei hed hp0 hpi hpd (C.mkZ σ Ψ e he0 hei hed hp0 hpi hpd p q y.1 x.1) j₂ :=
    Subtype.ext (TwistCol.ent_ext _ (funext fun j₁ ↦ by
      refine (congrArg (fun w ↦ TwistCol.ent C.TL w j₁) (C.Y_smul e he0 hei hed s y)).trans ?_
      rw [hs]
      change (((q - C.T.deg j₂) * p).negOnePow : ℤ) • C.raw x.1 y.1.1 j₂ j₁ =
        (((q - C.T.deg j₂) * p + p * q).negOnePow : ℤ) • (((C.T.deg j₁ * C.T.deg j₂).negOnePow : ℤ) • C.t'.toAlgebraHom
          (((C.T.deg j₁ * C.T.deg j₂ + p * q).negOnePow : ℤ) • C.t.toAlgebraHom (C.raw x.1 y.1.1 j₂ j₁)))
      rw [map_zsmul, C.t't, smul_sgn, smul_sgn]
      exact congrArg (· • _) (sgn_eq (-(C.T.deg j₁ * C.T.deg j₂ + p * q)) (by ring))))
  have hb' : C.pureT e he0 hei hed (op s.1 • y.1) (C.single j₂) =
      C.pureT e he0 hei hed y.1 ((((q - C.T.deg j₂) * C.T.deg j₂).negOnePow : ℤ) • C.opR (TwistCol.ent C.TR x.1 j₂) (C.single j₂)) := hb
  rw [hy, map_zsmul, map_zsmul, LinearMap.smul_apply] at hb'
  have hb2 := congrArg ((((q - C.T.deg j₂) * C.T.deg j₂).negOnePow : ℤ) • ·) hb'
  simp only [smul_sgn] at hb2
  rw [sgn_eq (a := (q - C.T.deg j₂) * C.T.deg j₂ + (q - C.T.deg j₂) * C.T.deg j₂) (b := 0)
    ((q - C.T.deg j₂) * C.T.deg j₂) (by ring), sgn_zero, one_smul] at hb2
  refine Eq.trans ?_ hb2
  obtain ⟨k, hk⟩ := even_self (C.T.deg j₂)
  exact congrArg (· • _) (sgn_eq (k + p * C.T.deg j₂ - p * q) (by linear_combination hk))

/-- The image in `Z` of the candidate inverse. -/
lemma beta_inv {m : ℤ} {z : (C.Z σ Ψ e hp0 hpi hpd).M} (hz : z ∈ (C.Z σ Ψ e hp0 hpi hpd).grading m) :
    ∑ j₂, ((m * C.T.deg j₂ + C.T.deg j₂).negOnePow : ℤ) • C.betaLin σ Ψ e he0 hei hed hp0 hpi hpd
      (C.yOf σ Ψ e he0 hei hed hp0 hpi hpd z j₂) (C.single j₂) = z :=
  C.Z_ext σ Ψ e hp0 hpi hpd fun ⟨k₁, k₂⟩ ↦ by
    have hs : ∀ (s : Finset ι) (g : ι → (C.Z σ Ψ e hp0 hpi hpd).M), TwistCol.ent C.P (∑ k ∈ s, g k).1 (k₁, k₂) =
        ∑ k ∈ s, TwistCol.ent C.P (g k).1 (k₁, k₂) := fun s g ↦ by
      induction s using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
    have hterm : ∀ j₂, TwistCol.ent C.P (((m * C.T.deg j₂ + C.T.deg j₂).negOnePow : ℤ) •
        C.betaLin σ Ψ e he0 hei hed hp0 hpi hpd (C.yOf σ Ψ e he0 hei hed hp0 hpi hpd z j₂) (C.single j₂)).1 (k₁, k₂) =
        if k₂ = j₂ then TwistCol.ent C.P z.1 (k₁, k₂) else 0 := fun j₂ ↦ by
      rw [C.betaLin_homog σ Ψ e he0 hei hed hp0 hpi hpd (C.yOf_mem σ Ψ e he0 hei hed hp0 hpi hpd hz j₂) (C.single_mem j₂)]
      change ((m * C.T.deg j₂ + C.T.deg j₂).negOnePow : ℤ) • (((C.T.deg k₁ * C.T.deg k₂ + (m - C.T.deg j₂) * C.T.deg j₂).negOnePow : ℤ) •
        C.t.toAlgebraHom (C.raw (C.single j₂) (C.yOf σ Ψ e he0 hei hed hp0 hpi hpd z j₂).1 k₂ k₁)) = _
      rw [raw_single]
      split_ifs with h
      · subst h
        rw [ent_yOf, mul_smul_comm, map_zsmul, smul_sgn, smul_sgn, map_mul, C.tt']
        obtain ⟨k, hk⟩ := even_self (C.T.deg k₂)
        rw [sgn_eq (b := 0) (m * C.T.deg k₂ + C.T.deg k₂ - k + C.T.deg k₁ * C.T.deg k₂) (by linear_combination (-1 : ℤ) * hk),
          sgn_zero, one_smul]
        have h := TwistCol.f_ent C.P z.1 (k₁, k₂)
        rw [C.P_f, C.comm_f, map_mul] at h
        dsimp only at h
        rw [← h, ← mul_assoc, ← mul_assoc, ← map_mul C.t.toAlgebraHom, ← map_mul C.iR.toAlgebraHom, C.T.f_idem]
      · rw [map_zero, smul_zero, smul_zero]
    rw [hs]
    simp only [hterm]
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]

/-- **The transfer isomorphism.** -/
def iso : tensorObj C.N (C.Y e he0 hei hed) ≅ C.Z σ Ψ e hp0 hpi hpd := by
  let β := C.beta σ Ψ hΨ e he0 hei hed hp0 hpi hpd
  let hom := ((tensorDGFunctor C.N).universal (C.Y e he0 hei hed) (C.Z σ Ψ e hp0 hpi hpd) β).choose
  have hpure : ∀ y x, hom.toFun (C.pureT e he0 hei hed y x) = C.betaLin σ Ψ e he0 hei hed hp0 hpi hpd y x :=
    ((tensorDGFunctor C.N).universal (C.Y e he0 hei hed) (C.Z σ Ψ e hp0 hpi hpd) β).choose_spec.1
  refine dgmIsoOfInv hom (C.invLin σ Ψ e he0 hei hed hp0 hpi hpd) (fun w ↦ ?_) (fun z ↦ ?_) (fun m z hz ↦ ?_)
  · exact LinearMap.congr_fun (tensorObj_linearMap_ext C.N (C.Y e he0 hei hed)
      ((C.invLin σ Ψ e he0 hei hed hp0 hpi hpd).comp hom.toFun) LinearMap.id fun y x ↦ by
      change C.invLin σ Ψ e he0 hei hed hp0 hpi hpd (hom.toFun (C.pureT e he0 hei hed y x)) = C.pureT e he0 hei hed y x
      induction y using DirectSum.Decomposition.inductionOn (C.Y e he0 hei hed).grading with
      | zero => simp only [map_zero, LinearMap.zero_apply]
      | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]
      | @homogeneous p y =>
        induction x using DirectSum.Decomposition.inductionOn C.N.rightModule.grading with
        | zero => simp only [map_zero]
        | add u v hu hv => simp only [map_add, hu, hv]
        | @homogeneous q x =>
          rw [hpure, C.betaLin_homog σ Ψ e he0 hei hed hp0 hpi hpd y.2 x.2,
            C.invLin_homog σ Ψ e he0 hei hed hp0 hpi hpd (C.mkZ_mem σ Ψ e he0 hei hed hp0 hpi hpd y.2 x.2)]
          exact C.inv_beta σ Ψ e he0 hei hed hp0 hpi hpd y x) w
  · induction z using DirectSum.Decomposition.inductionOn (C.Z σ Ψ e hp0 hpi hpd).grading with
    | zero => simp only [map_zero]
    | add u v hu hv => simp only [map_add, hu, hv]
    | @homogeneous m z =>
      rw [C.invLin_homog σ Ψ e he0 hei hed hp0 hpi hpd z.2, invHomog_apply, map_sum]
      refine Eq.trans (Finset.sum_congr rfl fun j₂ _ ↦ ?_) (C.beta_inv σ Ψ e he0 hei hed hp0 hpi hpd z.2)
      rw [map_zsmul, hpure]
  · rw [C.invLin_homog σ Ψ e he0 hei hed hp0 hpi hpd hz, invHomog_apply]
    refine Submodule.sum_mem _ fun j₂ _ ↦ zsmul_mem ?_ _
    exact (show m - C.T.deg j₂ + C.T.deg j₂ = m by ring) ▸
      ((tensorDGFunctor C.N).pure (C.Y e he0 hei hed)).map_grading (m - C.T.deg j₂) (C.T.deg j₂)
        ⟨_, C.yOf_mem σ Ψ e he0 hei hed hp0 hpi hpd hz j₂⟩ ⟨C.single j₂, C.single_mem j₂⟩

end Beta

end CPData

end IntegralARC.Crossing
