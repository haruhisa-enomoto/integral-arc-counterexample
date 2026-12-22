module

public import IntegralARC.Kernel.GradedLift
public import IntegralARC.Kernel.EvaluationBimodule
public import IntegralARC.Lift.BimoduleTwoSidedLift
public import StacksFrontier.Algebra.DifferentialGraded.Module.Shift
public import Mathlib.LinearAlgebra.TensorProduct.Graded.External

/-! # Künneth isomorphism for relative tensor products of exterior products

For right DG modules `U` over `A₁` and `P` over `A₂`, and DG bimodules `N₁ = K₁` over
`(A₁, C₁)` and `N₂ = K₂` over `(A₂, C₂)`, the exterior products satisfy

    (U ⊠ P) ⊗_{A₁ ⊗ A₂} (N₁ ⊠ N₂) ≅ (U ⊗_{A₁} N₁) ⊠ (P ⊗_{A₂} N₂),

sending `(u ⊗ p) ⊗ (k₁ ⊗ k₂)` to `(-1)^{|p| |k₁|} (u ⊗ k₁) ⊗ (p ⊗ k₂)`. -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory MulOpposite IntegralARC.Lift
open DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule DifferentialGraded.Bimodule
open scoped TensorProduct DirectSum

variable {R : Type} [CommRing R]

section Braid

variable {A B : DifferentialGradedAlgebra.{0, 0} R} (M : DifferentialGradedModule.{0, 0, 0} A)
  (N : DifferentialGradedModule.{0, 0, 0} B)

/-- The Koszul braiding `m ⊗ n ↦ (-1)^{|m| |n|} n ⊗ m` of two DG modules over `R`. -/
def braid : M.M ⊗[R] N.M ≃ₗ[R] N.M ⊗[R] M.M :=
  (TensorProduct.congr (DirectSum.decomposeLinearEquiv M.grading)
      (DirectSum.decomposeLinearEquiv N.grading)) ≪≫ₗ
    TensorProduct.gradedComm R (fun i ↦ M.grading i) (fun i ↦ N.grading i) ≪≫ₗ
    (TensorProduct.congr (DirectSum.decomposeLinearEquiv N.grading)
      (DirectSum.decomposeLinearEquiv M.grading)).symm

theorem braid_tmul {i j : ℤ} (m : M.grading i) (n : N.grading j) :
    braid M N ((m : M.M) ⊗ₜ (n : N.M)) = ((i * j).negOnePow : ℤ) • ((n : N.M) ⊗ₜ (m : M.M)) := by
  simp only [braid, LinearEquiv.trans_apply, TensorProduct.congr_tmul]
  rw [DirectSum.decomposeLinearEquiv_apply, DirectSum.decomposeLinearEquiv_apply,
    DirectSum.decompose_coe, DirectSum.decompose_coe]
  erw [TensorProduct.gradedComm_of_tmul_of]
  rw [Units.smul_def, map_zsmul, TensorProduct.congr_symm_tmul, mul_comm j i]
  erw [DirectSum.decomposeLinearEquiv_symm_apply, DirectSum.decomposeLinearEquiv_symm_apply,
    DirectSum.decompose_symm_of, DirectSum.decompose_symm_of]
  rfl

end Braid

section Forward

variable {A₁ A₂ C₁ C₂ : DifferentialGradedAlgebra.{0, 0} R}
  (U : DifferentialGradedModule.{0, 0, 0} A₁) (P : DifferentialGradedModule.{0, 0, 0} A₂)
  (K₁ : DifferentialGradedModule.{0, 0, 0} (tensorAlgebra A₁ C₁))
  (K₂ : DifferentialGradedModule.{0, 0, 0} (tensorAlgebra A₂ C₂))

/-- The bimodule read from a module over the enveloping algebra. -/
abbrev bimG {A C : DifferentialGradedAlgebra.{0, 0} R}
    (K : DifferentialGradedModule.{0, 0, 0} (tensorAlgebra A C)) : Bimodule A C :=
  ofTensorModule A C K

/-- The exterior product of two bimodules, as a module over the enveloping algebra. -/
abbrev extK : DifferentialGradedModule.{0, 0, 0}
    (tensorAlgebra (tensorProduct A₁ A₂) (tensorProduct C₁ C₂)) :=
  restrictScalars (envelopingTensorToProdHom A₁ A₂ C₁ C₂) (dgExtModule K₁ K₂)

/-- The middle interchange `(u ⊗ p) ⊗ (k₁ ⊗ k₂) ↦ (-1)^{|p| |k₁|} (u ⊗ k₁) ⊗ (p ⊗ k₂)`. -/
def midSwap : (U.M ⊗[R] P.M) ⊗[R] (K₁.M ⊗[R] K₂.M) ≃ₗ[R] (U.M ⊗[R] K₁.M) ⊗[R] (P.M ⊗[R] K₂.M) :=
  TensorProduct.assoc R U.M P.M (K₁.M ⊗[R] K₂.M) ≪≫ₗ
    TensorProduct.congr (LinearEquiv.refl R U.M) (TensorProduct.assoc R P.M K₁.M K₂.M).symm ≪≫ₗ
    TensorProduct.congr (LinearEquiv.refl R U.M)
      (TensorProduct.congr (braid P K₁) (LinearEquiv.refl R K₂.M)) ≪≫ₗ
    TensorProduct.congr (LinearEquiv.refl R U.M) (TensorProduct.assoc R K₁.M P.M K₂.M) ≪≫ₗ
    (TensorProduct.assoc R U.M K₁.M (P.M ⊗[R] K₂.M)).symm

theorem midSwap_tmul (u : U.M) {i j : ℤ} (v : P.grading i) (k₁ : K₁.grading j) (k₂ : K₂.M) :
    midSwap U P K₁ K₂ ((u ⊗ₜ (v : P.M)) ⊗ₜ ((k₁ : K₁.M) ⊗ₜ k₂)) =
      ((i * j).negOnePow : ℤ) • ((u ⊗ₜ (k₁ : K₁.M)) ⊗ₜ ((v : P.M) ⊗ₜ k₂)) := by
  simp only [midSwap, LinearEquiv.trans_apply, TensorProduct.assoc_tmul, TensorProduct.congr_tmul,
    LinearEquiv.refl_apply, TensorProduct.assoc_symm_tmul]
  rw [braid_tmul]
  simp only [← Int.cast_smul_eq_zsmul R, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
    LinearEquiv.map_smul, TensorProduct.assoc_tmul, TensorProduct.assoc_symm_tmul]

/-- The pure tensors of `U ⊗ K₁`. -/
abbrev pure₁ := (tensorPure (bimG K₁) U).toLinearMap

/-- The pure tensors of `P ⊗ K₂`. -/
abbrev pure₂ := (tensorPure (bimG K₂) P).toLinearMap

/-- The forward map on the underlying modules. -/
def fwdK : (U.M ⊗[R] P.M) →ₗ[R] (K₁.M ⊗[R] K₂.M) →ₗ[R]
    ((tensorObj (bimG K₁) U).M ⊗[R] (tensorObj (bimG K₂) P).M) :=
  TensorProduct.curry
    (TensorProduct.map (TensorProduct.lift (pure₁ U K₁)) (TensorProduct.lift (pure₂ P K₂)) ∘ₗ
      (midSwap U P K₁ K₂).toLinearMap)

theorem fwdK_tmul (u : U.M) {i j : ℤ} (v : P.grading i) (k₁ : K₁.grading j) (k₂ : K₂.M) :
    fwdK U P K₁ K₂ (u ⊗ₜ (v : P.M)) ((k₁ : K₁.M) ⊗ₜ k₂) =
      ((i * j).negOnePow : ℤ) • (pure₁ U K₁ u (k₁ : K₁.M) ⊗ₜ pure₂ P K₂ (v : P.M) k₂) := by
  simp only [fwdK, TensorProduct.curry_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [midSwap_tmul, map_zsmul, TensorProduct.map_tmul, TensorProduct.lift.tmul,
    TensorProduct.lift.tmul]

end Forward

section Actions

variable {A₁ A₂ C₁ C₂ : DifferentialGradedAlgebra.{0, 0} R}
  (K₁ : DifferentialGradedModule.{0, 0, 0} (tensorAlgebra A₁ C₁))
  (K₂ : DifferentialGradedModule.{0, 0, 0} (tensorAlgebra A₂ C₂))

/-- A pure element `a° ⊗ c` of an enveloping algebra. -/
abbrev envG {A C : DifferentialGradedAlgebra.{0, 0} R} (a : A.A) (c : C.A) : (tensorAlgebra A C).A :=
  GradedTensorProduct.of R (oppAlgebra A).grading C.grading ((opposite R A).equiv.symm a ⊗ₜ[R] c)

/-- A pure element `x ⊗ y` of a tensor algebra. -/
abbrev tens {A B : DifferentialGradedAlgebra.{0, 0} R} (x : A.A) (y : B.A) : (tensorProduct A B).A :=
  GradedTensorProduct.of R A.grading B.grading (x ⊗ₜ[R] y)

theorem tens_one {A B : DifferentialGradedAlgebra.{0, 0} R} : tens (A := A) (B := B) 1 1 = 1 := by
  rw [tens, ← Algebra.TensorProduct.one_def]; rfl

theorem envG_mem {A C : DifferentialGradedAlgebra.{0, 0} R} {r t : ℤ} {a : A.A} {c : C.A}
    (ha : a ∈ A.grading r) (hc : c ∈ C.grading t) : envG a c ∈ (tensorAlgebra A C).grading (r + t) :=
  tmul_mem_grading (oppAlgebra A) C r t _ _ (opp_symm_mem ha) hc

theorem extK_smul {r s t l : ℤ} (a₁ : A₁.grading r) (a₂ : A₂.grading s) (c₁ : C₁.grading t)
    (c₂ : C₂.A) (k₁ : K₁.M) (k₂ : K₂.grading l) :
    letI := (extK K₁ K₂).rmodule
    @Eq (K₁.M ⊗[R] K₂.M)
      (op (envG (tens a₁.1 a₂.1) (tens c₁.1 c₂)) • (show (extK K₁ K₂).M from k₁ ⊗ₜ[R] k₂.1))
      (((s * t + (r + t) * l).negOnePow : ℤ) •
          ((op (envG a₁.1 c₁.1) • k₁) ⊗ₜ[R] (op (envG a₂.1 c₂) • k₂.1))) := by
  let _ := (dgExtModule K₁ K₂).rmodule
  change op ((envelopingTensorToProdHom A₁ A₂ C₁ C₂).toAlgebraHom (envG (tens a₁.1 a₂.1) (tens c₁.1 c₂))) •
    (show (dgExtModule K₁ K₂).M from k₁ ⊗ₜ[R] k₂.1) = _
  rw [envelopingTensorToProdHom_tmul A₁ A₂ C₁ C₂ a₁.1 a₂ c₁ c₂, MulOpposite.op_smul, smul_assoc]
  have h := dgExtModule_smul_tmul K₁ K₂ (⟨_, envG_mem a₁.2 c₁.2⟩ : (tensorAlgebra A₁ C₁).grading (r + t))
    (envG a₂.1 c₂) k₁ k₂
  erw [h]
  rw [smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
  rfl

/-- The left action on the bimodule of a module over an enveloping algebra. -/
abbrev actG {A C : DifferentialGradedAlgebra.{0, 0} R}
    (K : DifferentialGradedModule.{0, 0, 0} (tensorAlgebra A C)) (a : A.A) : K.M →ₗ[R] K.M :=
  leftActionTotal A C (bimG K).rightModule (bimG K).leftAction.val a

theorem actG_apply {A C : DifferentialGradedAlgebra.{0, 0} R}
    (K : DifferentialGradedModule.{0, 0, 0} (tensorAlgebra A C)) {r p : ℤ} (a : A.grading r)
    {m : K.M} (hm : m ∈ K.grading p) :
    actG K a.1 m = ((r * p).negOnePow : ℤ) • op (envG (C := C) a.1 1) • m := by
  have h := ofTensorModule_leftAction_apply A C K a ⟨m, hm⟩
  rw [GradedTensorProduct.includeLeft_apply] at h
  exact h

theorem rightG_apply {A C : DifferentialGradedAlgebra.{0, 0} R}
    (K : DifferentialGradedModule.{0, 0, 0} (tensorAlgebra A C)) (c : C.A) (m : K.M) :
    letI := (bimG K).rightModule.rmodule
    (op c • (show (bimG K).rightModule.M from m)) = op (envG (A := A) 1 c) • m := by
  rw [envG, opp_symm_one]; rfl

theorem actG_extK {r s j l : ℤ} (a₁ : A₁.grading r) (a₂ : A₂.grading s) {k₁ : K₁.M}
    (hk₁ : k₁ ∈ K₁.grading j) {k₂ : K₂.M} (hk₂ : k₂ ∈ K₂.grading l) :
    @Eq (K₁.M ⊗[R] K₂.M) (actG (extK K₁ K₂) (tens a₁.1 a₂.1) (k₁ ⊗ₜ[R] k₂))
      (((s * j).negOnePow : ℤ) • (actG K₁ a₁.1 k₁ ⊗ₜ[R] actG K₂ a₂.1 k₂)) := by
  have hm : (show (extK K₁ K₂).M from k₁ ⊗ₜ[R] k₂) ∈ (extK K₁ K₂).grading (j + l) :=
    dgExtTmul_mem K₁ K₂ hk₁ hk₂
  have ha : tens a₁.1 a₂.1 ∈ (tensorProduct A₁ A₂).grading (r + s) :=
    tmul_mem_grading A₁ A₂ r s _ _ a₁.2 a₂.2
  rw [actG_apply (extK K₁ K₂) ⟨_, ha⟩ hm, actG_apply K₁ a₁ hk₁, actG_apply K₂ a₂ hk₂]
  have h1 : envG (C := tensorProduct C₁ C₂) (tens a₁.1 a₂.1) 1 =
      envG (tens a₁.1 a₂.1) (tens (1 : C₁.A) (1 : C₂.A)) := by rw [tens_one]
  rw [h1]
  erw [extK_smul K₁ K₂ a₁ a₂ (⟨1, SetLike.GradedOne.one_mem⟩ : C₁.grading 0) 1 k₁ ⟨k₂, hk₂⟩]
  change ((_ : ℤ) • (_ : ℤ) • (_ : K₁.M ⊗[R] K₂.M) : K₁.M ⊗[R] K₂.M) = _
  simp only [← Int.cast_smul_eq_zsmul R, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
  simp only [← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add]
  rw [(Int.negOnePow_eq_iff ((r + s) * (j + l) + (s * 0 + (r + 0) * l))
    (s * j + (s * l + r * j))).mpr ⟨r * l, by ring⟩]

/-- The left action on the exterior product bimodule, on the plain tensor product. -/
def actE : (tensorProduct A₁ A₂).A →ₗ[R] (K₁.M ⊗[R] K₂.M) →ₗ[R] (K₁.M ⊗[R] K₂.M) :=
  leftActionTotal (tensorProduct A₁ A₂) (tensorProduct C₁ C₂) (bimG (extK K₁ K₂)).rightModule
    (bimG (extK K₁ K₂)).leftAction.val

theorem actE_tmul {r s j l : ℤ} (a₁ : A₁.grading r) (a₂ : A₂.grading s) {k₁ : K₁.M}
    (hk₁ : k₁ ∈ K₁.grading j) {k₂ : K₂.M} (hk₂ : k₂ ∈ K₂.grading l) :
    actE K₁ K₂ (tens a₁.1 a₂.1) (k₁ ⊗ₜ[R] k₂) =
      ((s * j).negOnePow : ℤ) • (actG K₁ a₁.1 k₁ ⊗ₜ[R] actG K₂ a₂.1 k₂) :=
  actG_extK K₁ K₂ a₁ a₂ hk₁ hk₂

end Actions

section Induction

/-- Induction on a tensor product of two DG modules through homogeneous pure tensors. -/
theorem tmul_induction {A B : DifferentialGradedAlgebra.{0, 0} R}
    (M : DifferentialGradedModule.{0, 0, 0} A) (N : DifferentialGradedModule.{0, 0, 0} B)
    {P : M.M ⊗[R] N.M → Prop} (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (htmul : ∀ (i j : ℤ) (m : M.grading i) (n : N.grading j), P ((m : M.M) ⊗ₜ[R] (n : N.M)))
    (x : M.M ⊗[R] N.M) : P x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => exact hadd x y hx hy
  | tmul m n =>
    induction m using DirectSum.Decomposition.inductionOn M.grading with
    | zero => simpa using h0
    | add x y hx hy => rw [TensorProduct.add_tmul]; exact hadd _ _ hx hy
    | @homogeneous i m =>
      induction n using DirectSum.Decomposition.inductionOn N.grading with
      | zero => simpa using h0
      | add x y hx hy => rw [TensorProduct.tmul_add]; exact hadd _ _ hx hy
      | @homogeneous j n => exact htmul i j m n

end Induction

section ForwardBalanced

variable {A₁ A₂ C₁ C₂ : DifferentialGradedAlgebra.{0, 0} R}
  (U : DifferentialGradedModule.{0, 0, 0} A₁) (P : DifferentialGradedModule.{0, 0, 0} A₂)
  (K₁ : DifferentialGradedModule.{0, 0, 0} (tensorAlgebra A₁ C₁))
  (K₂ : DifferentialGradedModule.{0, 0, 0} (tensorAlgebra A₂ C₂))

theorem pure_balance {A C : DifferentialGradedAlgebra.{0, 0} R} (N : Bimodule A C)
    (Y : DifferentialGradedModule.{0, 0, 0} A) {p q n : ℤ} {y : Y.M} (hy : y ∈ Y.grading p)
    {m : N.rightModule.M} (hm : m ∈ N.rightModule.grading q) (a : A.grading n) :
    (tensorPure N Y).toLinearMap (op a.1 • y) m =
      (tensorPure N Y).toLinearMap y (leftActionTotal A C N.rightModule N.leftAction.val a.1 m) := by
  have hb := (tensorPure N Y).balance p q n ⟨y, hy⟩ ⟨m, hm⟩ a
  rw [leftAction_val A C N n q a ⟨m, hm⟩] at hb
  exact hb

theorem actG_mem {A C : DifferentialGradedAlgebra.{0, 0} R}
    (K : DifferentialGradedModule.{0, 0, 0} (tensorAlgebra A C)) {r p : ℤ} (a : A.grading r)
    {m : K.M} (hm : m ∈ K.grading p) : actG K a.1 m ∈ K.grading (p + r) := by
  rw [actG_apply K a hm]
  have := K.smul_mem p (r + 0) m _ hm (envG_mem a.2 (SetLike.GradedOne.one_mem (A := C.grading)))
  rw [add_zero] at this
  exact Submodule.smul_of_tower_mem _ _ this

/-- Right multiplication on the exterior product module, on the plain tensor product. -/
def rmulE : (tensorProduct A₁ A₂).A →ₗ[R] (U.M ⊗[R] P.M) →ₗ[R] (U.M ⊗[R] P.M) :=
  rmulBil (dgExtModule U P)

theorem fwdK_balance_tmul {r s : ℤ} (a₁ : A₁.grading r) (a₂ : A₂.grading s) {h i j l : ℤ}
    (u : U.grading h) (v : P.grading i) (k₁ : K₁.grading j) (k₂ : K₂.grading l) :
    fwdK U P K₁ K₂ (rmulE U P (tens a₁.1 a₂.1) (u.1 ⊗ₜ[R] v.1)) (k₁.1 ⊗ₜ[R] k₂.1) =
      fwdK U P K₁ K₂ (u.1 ⊗ₜ[R] v.1) (actE K₁ K₂ (tens a₁.1 a₂.1) (k₁.1 ⊗ₜ[R] k₂.1)) := by
  have h1 : rmulE U P (tens a₁.1 a₂.1) (u.1 ⊗ₜ[R] v.1) =
      (((r * i).negOnePow : ℤ) • ((op a₁.1 • u.1) ⊗ₜ[R] (op a₂.1 • v.1))) :=
    dgExtModule_smul_tmul U P a₁ a₂ u.1 v
  rw [h1, actE_tmul K₁ K₂ a₁ a₂ k₁.2 k₂.2]
  have hv : op a₂.1 • v.1 ∈ P.grading (i + s) := P.smul_mem i s v.1 a₂.1 v.2 a₂.2
  have hk : actG K₁ a₁.1 k₁.1 ∈ K₁.grading (j + r) := actG_mem K₁ a₁ k₁.2
  rw [map_zsmul, map_zsmul, LinearMap.smul_apply, fwdK_tmul U P K₁ K₂ (op a₁.1 • u.1) ⟨_, hv⟩ k₁,
    fwdK_tmul U P K₁ K₂ u.1 v ⟨_, hk⟩]
  dsimp only
  rw [pure_balance (bimG K₁) U u.2 k₁.2 a₁, pure_balance (bimG K₂) P v.2 k₂.2 a₂]
  simp only [smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
  exact zsmul_sign1 ⟨0, by ring⟩ _

theorem fwdK_balance (a : (tensorProduct A₁ A₂).A) (x : U.M ⊗[R] P.M) (y : K₁.M ⊗[R] K₂.M) :
    fwdK U P K₁ K₂ (rmulE U P a x) y = fwdK U P K₁ K₂ x (actE K₁ K₂ a y) := by
  induction a using dgaTensor_induction A₁ A₂ with
  | hzero => simp only [map_zero, LinearMap.zero_apply]
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | htmul r s a₁ a₂ =>
    induction x using tmul_induction U P with
    | h0 => simp only [map_zero, LinearMap.zero_apply]
    | hadd x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
    | htmul h i u v =>
      induction y using tmul_induction K₁ K₂ with
      | h0 => simp only [map_zero]
      | hadd y y' hy hy' => simp only [map_add, hy, hy']
      | htmul j l k₁ k₂ => exact fwdK_balance_tmul U P K₁ K₂ a₁ a₂ u v k₁ k₂

end ForwardBalanced

section ForwardRight

variable {A₁ A₂ C₁ C₂ : DifferentialGradedAlgebra.{0, 0} R}
  (U : DifferentialGradedModule.{0, 0, 0} A₁) (P : DifferentialGradedModule.{0, 0, 0} A₂)
  (K₁ : DifferentialGradedModule.{0, 0, 0} (tensorAlgebra A₁ C₁))
  (K₂ : DifferentialGradedModule.{0, 0, 0} (tensorAlgebra A₂ C₂))

/-- Right multiplication on the exterior product bimodule, on the plain tensor product. -/
def rmulK : (tensorProduct C₁ C₂).A →ₗ[R] (K₁.M ⊗[R] K₂.M) →ₗ[R] (K₁.M ⊗[R] K₂.M) :=
  rmulBil (bimG (extK K₁ K₂)).rightModule

/-- Right multiplication on the target exterior product, on the plain tensor product. -/
def rmulT : (tensorProduct C₁ C₂).A →ₗ[R]
    ((tensorObj (bimG K₁) U).M ⊗[R] (tensorObj (bimG K₂) P).M) →ₗ[R]
      ((tensorObj (bimG K₁) U).M ⊗[R] (tensorObj (bimG K₂) P).M) :=
  rmulBil (dgExtModule (tensorObj (bimG K₁) U) (tensorObj (bimG K₂) P))

/-- Right multiplication on the bimodule of a module over an enveloping algebra. -/
abbrev rmulG {A C : DifferentialGradedAlgebra.{0, 0} R}
    (K : DifferentialGradedModule.{0, 0, 0} (tensorAlgebra A C)) (c : C.A) : K.M →ₗ[R] K.M :=
  rightMulLin (bimG K).rightModule c

theorem rmulG_eq {A C : DifferentialGradedAlgebra.{0, 0} R}
    (K : DifferentialGradedModule.{0, 0, 0} (tensorAlgebra A C)) (c : C.A) (k : K.M) :
    rmulG K c k = op (envG (A := A) 1 c) • k := by
  rw [envG, opp_symm_one]; rfl

theorem rmulG_mem {A C : DifferentialGradedAlgebra.{0, 0} R}
    (K : DifferentialGradedModule.{0, 0, 0} (tensorAlgebra A C)) {t p : ℤ} (c : C.grading t)
    {k : K.M} (hk : k ∈ K.grading p) : rmulG K c.1 k ∈ K.grading (p + t) := by
  rw [rmulG_eq]
  have := K.smul_mem p (0 + t) k _ hk (envG_mem (SetLike.GradedOne.one_mem (A := A.grading)) c.2)
  rwa [zero_add] at this

theorem rmulK_tmul {t l : ℤ} (c₁ : C₁.grading t) (c₂ : C₂.A) (k₁ : K₁.M) {k₂ : K₂.M}
    (hk₂ : k₂ ∈ K₂.grading l) :
    rmulK K₁ K₂ (tens c₁.1 c₂) (k₁ ⊗ₜ[R] k₂) =
      ((t * l).negOnePow : ℤ) • (rmulG K₁ c₁.1 k₁ ⊗ₜ[R] rmulG K₂ c₂ k₂) := by
  have h1 : envG (A := tensorProduct A₁ A₂) 1 (tens c₁.1 c₂) =
      envG (tens (1 : A₁.A) (1 : A₂.A)) (tens c₁.1 c₂) := by rw [tens_one]
  have h2 : rmulK K₁ K₂ (tens c₁.1 c₂) (k₁ ⊗ₜ[R] k₂) =
      op (envG (A := tensorProduct A₁ A₂) 1 (tens c₁.1 c₂)) •
        (show (extK K₁ K₂).M from k₁ ⊗ₜ[R] k₂) := by
    rw [envG, opp_symm_one]; rfl
  rw [h2, h1]
  erw [extK_smul K₁ K₂ (⟨1, SetLike.GradedOne.one_mem⟩ : A₁.grading 0)
    (⟨1, SetLike.GradedOne.one_mem⟩ : A₂.grading 0) c₁ c₂ k₁ ⟨k₂, hk₂⟩]
  rw [rmulG_eq, rmulG_eq, show 0 * t + (0 + t) * l = t * l by ring]

theorem rmulT_tmul {t q : ℤ} (c₁ : C₁.grading t) (c₂ : C₂.A) (z₁ : (tensorObj (bimG K₁) U).M)
    {z₂ : (tensorObj (bimG K₂) P).M} (hz₂ : z₂ ∈ (tensorObj (bimG K₂) P).grading q) :
    rmulT U P K₁ K₂ (tens c₁.1 c₂) (z₁ ⊗ₜ[R] z₂) =
      ((t * q).negOnePow : ℤ) • ((op c₁.1 • z₁) ⊗ₜ[R] (op c₂ • z₂)) :=
  dgExtModule_smul_tmul (tensorObj (bimG K₁) U) (tensorObj (bimG K₂) P) c₁ c₂ z₁ ⟨z₂, hz₂⟩

theorem pure_mem {A C : DifferentialGradedAlgebra.{0, 0} R} (N : Bimodule A C)
    (Y : DifferentialGradedModule.{0, 0, 0} A) {p q : ℤ} {y : Y.M} (hy : y ∈ Y.grading p)
    {m : N.rightModule.M} (hm : m ∈ N.rightModule.grading q) :
    (tensorPure N Y).toLinearMap y m ∈ (tensorObj N Y).grading (p + q) :=
  (tensorPure N Y).map_grading p q ⟨y, hy⟩ ⟨m, hm⟩

theorem pure_right {A C : DifferentialGradedAlgebra.{0, 0} R}
    (K : DifferentialGradedModule.{0, 0, 0} (tensorAlgebra A C))
    (Y : DifferentialGradedModule.{0, 0, 0} A) (y : Y.M) (c : C.A) (k : K.M) :
    (tensorPure (bimG K) Y).toLinearMap y (rmulG K c k) =
      op c • (tensorPure (bimG K) Y).toLinearMap y k :=
  (tensorPure (bimG K) Y).map_right y k c

theorem fwdK_right_tmul {t t' : ℤ} (c₁ : C₁.grading t) (c₂ : C₂.grading t') {h i j l : ℤ}
    (u : U.grading h) (v : P.grading i) (k₁ : K₁.grading j) (k₂ : K₂.grading l) :
    fwdK U P K₁ K₂ (u.1 ⊗ₜ[R] v.1) (rmulK K₁ K₂ (tens c₁.1 c₂.1) (k₁.1 ⊗ₜ[R] k₂.1)) =
      rmulT U P K₁ K₂ (tens c₁.1 c₂.1) (fwdK U P K₁ K₂ (u.1 ⊗ₜ[R] v.1) (k₁.1 ⊗ₜ[R] k₂.1)) := by
  rw [rmulK_tmul K₁ K₂ c₁ c₂.1 k₁.1 k₂.2, map_zsmul,
    fwdK_tmul U P K₁ K₂ u.1 v ⟨_, rmulG_mem K₁ c₁ k₁.2⟩, fwdK_tmul U P K₁ K₂ u.1 v k₁, map_zsmul]
  dsimp only
  rw [rmulT_tmul U P K₁ K₂ c₁ c₂.1 _ (pure_mem (bimG K₂) P v.2 k₂.2), pure_right, pure_right]
  simp only [smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
  exact zsmul_sign1 ⟨0, by ring⟩ _

theorem fwdK_right (c : (tensorProduct C₁ C₂).A) (x : U.M ⊗[R] P.M) (y : K₁.M ⊗[R] K₂.M) :
    fwdK U P K₁ K₂ x (rmulK K₁ K₂ c y) = rmulT U P K₁ K₂ c (fwdK U P K₁ K₂ x y) := by
  induction c using dgaTensor_induction C₁ C₂ with
  | hzero => simp only [map_zero, LinearMap.zero_apply]
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | htmul t t' c₁ c₂ =>
    induction x using tmul_induction U P with
    | h0 => simp only [map_zero, LinearMap.zero_apply]
    | hadd x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
    | htmul h i u v =>
      induction y using tmul_induction K₁ K₂ with
      | h0 => simp only [map_zero]
      | hadd y y' hy hy' => simp only [map_add, hy, hy']
      | htmul j l k₁ k₂ => exact fwdK_right_tmul U P K₁ K₂ c₁ c₂ u v k₁ k₂

end ForwardRight

section ForwardDiff

variable {A₁ A₂ C₁ C₂ : DifferentialGradedAlgebra.{0, 0} R}
  (U : DifferentialGradedModule.{0, 0, 0} A₁) (P : DifferentialGradedModule.{0, 0, 0} A₂)
  (K₁ : DifferentialGradedModule.{0, 0, 0} (tensorAlgebra A₁ C₁))
  (K₂ : DifferentialGradedModule.{0, 0, 0} (tensorAlgebra A₂ C₂))

theorem fwdK_mem {p q : ℤ} {x : U.M ⊗[R] P.M} (hx : x ∈ dgExtGrading U P p)
    {y : K₁.M ⊗[R] K₂.M} (hy : y ∈ dgExtGrading K₁ K₂ q) :
    fwdK U P K₁ K₂ x y ∈ dgExtGrading (tensorObj (bimG K₁) U) (tensorObj (bimG K₂) P) (p + q) := by
  refine Submodule.span_induction (p := fun z _ ↦ fwdK U P K₁ K₂ z y ∈
      dgExtGrading (tensorObj (bimG K₁) U) (tensorObj (bimG K₂) P) (p + q))
    ?_ (by simp) (fun u v _ _ hu hv ↦ by rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ hu hv)
    (fun c u _ hu ↦ by rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ c hu) hx
  rintro _ ⟨h, i, u, v, hu, hv, rfl, rfl⟩
  refine Submodule.span_induction (p := fun z _ ↦ fwdK U P K₁ K₂ (u ⊗ₜ[R] v) z ∈
      dgExtGrading (tensorObj (bimG K₁) U) (tensorObj (bimG K₂) P) (h + i + q))
    ?_ (by simp) (fun u v _ _ hu hv ↦ by rw [map_add]; exact Submodule.add_mem _ hu hv)
    (fun c u _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hu) hy
  rintro _ ⟨j, l, k₁, k₂, hk₁, hk₂, rfl, rfl⟩
  rw [fwdK_tmul U P K₁ K₂ u ⟨v, hv⟩ ⟨k₁, hk₁⟩]
  refine Submodule.smul_of_tower_mem _ _ ?_
  have := dgExtTmul_mem (tensorObj (bimG K₁) U) (tensorObj (bimG K₂) P)
    (pure_mem (bimG K₁) U hu hk₁) (pure_mem (bimG K₂) P hv hk₂)
  rwa [show h + j + (i + l) = h + i + (j + l) by ring] at this

theorem pure_d {A C : DifferentialGradedAlgebra.{0, 0} R}
    (K : DifferentialGradedModule.{0, 0, 0} (tensorAlgebra A C))
    (Y : DifferentialGradedModule.{0, 0, 0} A) {p : ℤ} {y : Y.M} (hy : y ∈ Y.grading p) (k : K.M) :
    (tensorObj (bimG K) Y).d ((tensorPure (bimG K) Y).toLinearMap y k) =
      (tensorPure (bimG K) Y).toLinearMap (Y.d y) k +
        (p.negOnePow : ℤ) • (tensorPure (bimG K) Y).toLinearMap y (K.d k) :=
  (tensorPure (bimG K) Y).map_d p ⟨y, hy⟩ k

theorem fwdK_d_tmul {h i j l : ℤ} (u : U.grading h) (v : P.grading i) (k₁ : K₁.grading j)
    (k₂ : K₂.grading l) :
    dgExtDifferential (tensorObj (bimG K₁) U) (tensorObj (bimG K₂) P)
        (fwdK U P K₁ K₂ (u.1 ⊗ₜ[R] v.1) (k₁.1 ⊗ₜ[R] k₂.1)) =
      fwdK U P K₁ K₂ (dgExtDifferential U P (u.1 ⊗ₜ[R] v.1)) (k₁.1 ⊗ₜ[R] k₂.1) +
        ((h + i).negOnePow : ℤ) •
          fwdK U P K₁ K₂ (u.1 ⊗ₜ[R] v.1) (dgExtDifferential K₁ K₂ (k₁.1 ⊗ₜ[R] k₂.1)) := by
  have hu' := pure_mem (bimG K₁) U u.2 k₁.2
  rw [fwdK_tmul U P K₁ K₂ u.1 v k₁, map_zsmul,
    dgExtDifferential_tmul _ _ (h + j) ⟨_, hu'⟩, pure_d K₁ U u.2, pure_d K₂ P v.2,
    dgExtDifferential_tmul U P h u v.1, dgExtDifferential_tmul K₁ K₂ j k₁ k₂.1]
  simp only [map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply]
  rw [fwdK_tmul U P K₁ K₂ (U.d u.1) v k₁, fwdK_tmul U P K₁ K₂ u.1 ⟨_, P.d_mem i v.1 v.2⟩ k₁,
    fwdK_tmul U P K₁ K₂ u.1 v ⟨_, K₁.d_mem j k₁.1 k₁.2⟩, fwdK_tmul U P K₁ K₂ u.1 v k₁]
  dsimp only
  simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, ← Int.cast_smul_eq_zsmul R,
    TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_add]
  simp only [Int.cast_smul_eq_zsmul, smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
  rw [zsmul_sign1 (a := i * j + h) (b := h + i + i * (j + 1)) ⟨-i, by ring⟩,
    zsmul_sign1 (a := i * j + (h + j)) (b := h + (i + 1) * j) ⟨0, by ring⟩,
    zsmul_sign1 (a := i * j + (h + j + i)) (b := h + i + (j + i * j)) ⟨0, by ring⟩]
  abel

theorem fwdK_d {p : ℤ} {x : U.M ⊗[R] P.M} (hx : x ∈ dgExtGrading U P p) (y : K₁.M ⊗[R] K₂.M) :
    dgExtDifferential (tensorObj (bimG K₁) U) (tensorObj (bimG K₂) P) (fwdK U P K₁ K₂ x y) =
      fwdK U P K₁ K₂ (dgExtDifferential U P x) y +
        (p.negOnePow : ℤ) • fwdK U P K₁ K₂ x (dgExtDifferential K₁ K₂ y) := by
  refine Submodule.span_induction (p := fun z _ ↦
      dgExtDifferential (tensorObj (bimG K₁) U) (tensorObj (bimG K₂) P) (fwdK U P K₁ K₂ z y) =
      fwdK U P K₁ K₂ (dgExtDifferential U P z) y +
        (p.negOnePow : ℤ) • fwdK U P K₁ K₂ z (dgExtDifferential K₁ K₂ y))
    ?_ (by simp) (fun u v _ _ hu hv ↦ by
      simp only [map_add, LinearMap.add_apply, smul_add, hu, hv]; abel)
    (fun c u _ hu ↦ by
      simp only [map_smul, LinearMap.smul_apply, hu, smul_add]
      rw [smul_comm c (p.negOnePow : ℤ)]) hx
  rintro _ ⟨h, i, u, v, hu, hv, rfl, rfl⟩
  induction y using tmul_induction K₁ K₂ with
  | h0 => simp
  | hadd y y' hy hy' => simp only [map_add, smul_add, hy, hy']; abel
  | htmul j l k₁ k₂ => exact fwdK_d_tmul U P K₁ K₂ ⟨u, hu⟩ ⟨v, hv⟩ k₁ k₂

/-- The forward balanced map. -/
def fwdBalK : BalancedBilinearMap (dgExtModule U P) (bimG (extK K₁ K₂))
    (dgExtModule (tensorObj (bimG K₁) U) (tensorObj (bimG K₂) P)) where
  toLinearMap := fwdK U P K₁ K₂
  map_grading p q x y := fwdK_mem U P K₁ K₂ x.2 y.2
  map_d p x y := fwdK_d U P K₁ K₂ x.2 y
  balance p q n x y a := by
    rw [leftAction_val _ _ (bimG (extK K₁ K₂)) n q a y]
    exact fwdK_balance U P K₁ K₂ a.1 x.1 y.1
  map_right x y b := fwdK_right U P K₁ K₂ b x y

/-- The Künneth map `(U ⊠ P) ⊗ (K₁ ⊠ K₂) ⟶ (U ⊗ K₁) ⊠ (P ⊗ K₂)`. -/
def kunnethHom : tensorObj (bimG (extK K₁ K₂)) (dgExtModule U P) ⟶
    dgExtModule (tensorObj (bimG K₁) U) (tensorObj (bimG K₂) P) :=
  ((tensorDGFunctor (bimG (extK K₁ K₂))).universal (dgExtModule U P) _ (fwdBalK U P K₁ K₂)).choose

theorem kunnethHom_pure (x : U.M ⊗[R] P.M) (y : K₁.M ⊗[R] K₂.M) :
    (kunnethHom U P K₁ K₂).toFun ((tensorPure (bimG (extK K₁ K₂)) (dgExtModule U P)).toLinearMap x y) =
      fwdK U P K₁ K₂ x y :=
  ((tensorDGFunctor (bimG (extK K₁ K₂))).universal (dgExtModule U P) _
    (fwdBalK U P K₁ K₂)).choose_spec.1 x y

end ForwardDiff

section InclLeft

/-- Canonical left DGA inclusion `A₁ ⟶ A₁ ⊗_R A₂`, `a₁ ↦ a₁ ⊗ 1`. -/
def inclLeftDGA (A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R) :
    A₁.Hom (tensorProduct A₁ A₂) where
  toAlgebraHom := GradedTensorProduct.includeLeft A₁.grading A₂.grading
  map_grading n a ha := by
    change GradedTensorProduct.of R A₁.grading A₂.grading (a ⊗ₜ[R] (1 : A₂.A)) ∈
      (tensorProduct A₁ A₂).grading n
    simpa [add_zero] using tmul_mem_grading A₁ A₂ n 0 a 1 ha SetLike.GradedOne.one_mem
  map_d := fun a ↦ by
    change GradedTensorProduct.of R A₁.grading A₂.grading (A₁.d a ⊗ₜ[R] (1 : A₂.A)) =
      (tensorProduct A₁ A₂).d (GradedTensorProduct.of R A₁.grading A₂.grading (a ⊗ₜ[R] (1 : A₂.A)))
    induction a using DirectSum.Decomposition.inductionOn A₁.grading with
    | zero => simp
    | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]
    | @homogeneous n a =>
      have hd1 : A₂.d 1 = 0 := dga_d_one A₂
      have h := tensorProductDifferential_tmul A₁ A₂ n a 1
      simpa [GradedTensorProduct.tmul, hd1, TensorProduct.tmul_zero] using h.symm

theorem inclLeftDGA_apply (A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R) (a : A₁.A) :
    (inclLeftDGA A₁ A₂).toAlgebraHom a = tens a 1 := rfl

theorem inclRightDGA_apply (A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R) (a : A₂.A) :
    (inclRightDGA A₁ A₂).toAlgebraHom a = tens 1 a := rfl

end InclLeft

/-- **Extensionality for linear maps out of a relative tensor product**, on pure tensors of
homogeneous elements. -/
theorem tensorObj_ext_bihom {A B : DifferentialGradedAlgebra.{0, 0} R} (N : Bimodule A B)
    (M : DifferentialGradedModule.{0, 0, 0} A) {W : Type} [AddCommGroup W] [Module R W]
    (f g : (tensorObj N M).M →ₗ[R] W)
    (h : ∀ (p q : ℤ) (x : M.grading p) (y : N.rightModule.grading q),
      f ((tensorPure N M).toLinearMap (x : M.M) (y : N.rightModule.M)) =
        g ((tensorPure N M).toLinearMap (x : M.M) (y : N.rightModule.M))) : f = g := by
  refine tensorObj_linearMap_ext N M f g fun x y ↦ ?_
  induction x using DirectSum.Decomposition.inductionOn M.grading with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | @homogeneous p x =>
    induction y using DirectSum.Decomposition.inductionOn N.rightModule.grading with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | @homogeneous q y => exact h p q x y

section InverseA

variable {A₁ A₂ C₁ C₂ : DifferentialGradedAlgebra.{0, 0} R}
  (U : DifferentialGradedModule.{0, 0, 0} A₁) (P : DifferentialGradedModule.{0, 0, 0} A₂)
  (K₁ : DifferentialGradedModule.{0, 0, 0} (tensorAlgebra A₁ C₁))
  (K₂ : DifferentialGradedModule.{0, 0, 0} (tensorAlgebra A₂ C₂))

/-- The source `(U ⊠ P) ⊗ (K₁ ⊠ K₂)` of the Künneth map. -/
abbrev ZK := tensorObj (bimG (extK K₁ K₂)) (dgExtModule U P)

/-- The pure tensors of the source. -/
def pureZ : (U.M ⊗[R] P.M) →ₗ[R] (K₁.M ⊗[R] K₂.M) →ₗ[R] (ZK U P K₁ K₂).M :=
  (tensorPure (bimG (extK K₁ K₂)) (dgExtModule U P)).toLinearMap

theorem pureZ_mem {h i j l : ℤ} {u : U.M} (hu : u ∈ U.grading h) {v : P.M} (hv : v ∈ P.grading i)
    {k₁ : K₁.M} (hk₁ : k₁ ∈ K₁.grading j) {k₂ : K₂.M} (hk₂ : k₂ ∈ K₂.grading l) :
    pureZ U P K₁ K₂ (u ⊗ₜ[R] v) (k₁ ⊗ₜ[R] k₂) ∈ (ZK U P K₁ K₂).grading (h + i + (j + l)) :=
  (tensorPure (bimG (extK K₁ K₂)) (dgExtModule U P)).map_grading (h + i) (j + l)
    ⟨_, dgExtTmul_mem U P hu hv⟩ ⟨_, dgExtTmul_mem K₁ K₂ hk₁ hk₂⟩

theorem pureZ_balance {r s : ℤ} (a₁ : A₁.grading r) (a₂ : A₂.grading s) (x : U.M ⊗[R] P.M)
    (y : K₁.M ⊗[R] K₂.M) :
    pureZ U P K₁ K₂ (rmulE U P (tens a₁.1 a₂.1) x) y = pureZ U P K₁ K₂ x (actE K₁ K₂ (tens a₁.1 a₂.1) y) := by
  induction x using tmul_induction U P with
  | h0 => simp
  | hadd x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | htmul h i u v =>
    induction y using tmul_induction K₁ K₂ with
    | h0 => simp
    | hadd y y' hy hy' => simp only [map_add, hy, hy']
    | htmul j l k₁ k₂ =>
      have hb := (tensorPure (bimG (extK K₁ K₂)) (dgExtModule U P)).balance (h + i) (j + l) (r + s)
        ⟨_, dgExtTmul_mem U P u.2 v.2⟩ ⟨_, dgExtTmul_mem K₁ K₂ k₁.2 k₂.2⟩
        ⟨_, tmul_mem_grading A₁ A₂ r s _ _ a₁.2 a₂.2⟩
      rw [leftAction_val _ _ (bimG (extK K₁ K₂)) (r + s) (j + l)] at hb
      exact hb

theorem pureZ_right (c : (tensorProduct C₁ C₂).A) (x : U.M ⊗[R] P.M) (y : K₁.M ⊗[R] K₂.M) :
    pureZ U P K₁ K₂ x (rmulK K₁ K₂ c y) = op c • pureZ U P K₁ K₂ x y :=
  (tensorPure (bimG (extK K₁ K₂)) (dgExtModule U P)).map_right x y c

/-- The pure tensors of the target, written through the source: `(u ⊗ k₁) ⊗ (p ⊗ k₂) ↦
(-1)^{|p| |k₁|} (u ⊗ p) ⊗ (k₁ ⊗ k₂)`. -/
def phiK : ((U.M ⊗[R] K₁.M) ⊗[R] (P.M ⊗[R] K₂.M)) →ₗ[R] (ZK U P K₁ K₂).M :=
  TensorProduct.lift (pureZ U P K₁ K₂) ∘ₗ (midSwap U P K₁ K₂).symm.toLinearMap

theorem negOnePow_smul_smul {M : Type*} [AddCommGroup M] (n : ℤ) (m : M) :
    (n.negOnePow : ℤ) • (n.negOnePow : ℤ) • m = m := by
  rw [smul_smul, ← Units.val_mul, ← Int.negOnePow_add, ← two_mul,
    Int.negOnePow_even _ ⟨n, by ring⟩, Units.val_one, one_smul]

theorem phiK_tmul (u : U.M) {i j : ℤ} (v : P.grading i) (k₁ : K₁.grading j) (k₂ : K₂.M) :
    phiK U P K₁ K₂ ((u ⊗ₜ[R] (k₁ : K₁.M)) ⊗ₜ[R] ((v : P.M) ⊗ₜ[R] k₂)) =
      ((i * j).negOnePow : ℤ) • pureZ U P K₁ K₂ (u ⊗ₜ[R] (v : P.M)) ((k₁ : K₁.M) ⊗ₜ[R] k₂) := by
  have h : (midSwap U P K₁ K₂).symm ((u ⊗ₜ[R] (k₁ : K₁.M)) ⊗ₜ[R] ((v : P.M) ⊗ₜ[R] k₂)) =
      ((i * j).negOnePow : ℤ) • ((u ⊗ₜ[R] (v : P.M)) ⊗ₜ[R] ((k₁ : K₁.M) ⊗ₜ[R] k₂)) := by
    rw [LinearEquiv.symm_apply_eq, map_zsmul, midSwap_tmul, negOnePow_smul_smul]
  simp only [phiK, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, h, map_zsmul,
    TensorProduct.lift.tmul]

theorem rmulE_one_left (u : U.M) {s i : ℤ} (a : A₂.grading s) (v : P.grading i) :
    rmulE U P (tens (1 : A₁.A) a.1) (u ⊗ₜ[R] v.1) = u ⊗ₜ[R] (op a.1 • v.1) := by
  have h : rmulE U P (tens (1 : A₁.A) a.1) (u ⊗ₜ[R] v.1) =
      (((0 : ℤ) * i).negOnePow : ℤ) • ((op (1 : A₁.A) • u) ⊗ₜ[R] (op a.1 • v.1)) :=
    dgExtModule_smul_tmul U P (⟨1, SetLike.GradedOne.one_mem⟩ : A₁.grading 0) a.1 u v
  rw [h, zero_mul, Int.negOnePow_zero, Units.val_one, one_smul, MulOpposite.op_one, one_smul]

theorem rmulE_one_right {r i : ℤ} (a : A₁.grading r) (u : U.M) (v : P.grading i) :
    rmulE U P (tens a.1 (1 : A₂.A)) (u ⊗ₜ[R] v.1) =
      ((r * i).negOnePow : ℤ) • ((op a.1 • u) ⊗ₜ[R] v.1) := by
  have h : rmulE U P (tens a.1 (1 : A₂.A)) (u ⊗ₜ[R] v.1) =
      ((r * i).negOnePow : ℤ) • ((op a.1 • u) ⊗ₜ[R] (op (1 : A₂.A) • v.1)) :=
    dgExtModule_smul_tmul U P a 1 u v
  rw [h, MulOpposite.op_one, one_smul]

theorem actG_one {A C : DifferentialGradedAlgebra.{0, 0} R}
    (K : DifferentialGradedModule.{0, 0, 0} (tensorAlgebra A C)) (k : K.M) : actG K 1 k = k := by
  rw [actG, leftActionTotal_one]; rfl

theorem rmulG_one {A C : DifferentialGradedAlgebra.{0, 0} R}
    (K : DifferentialGradedModule.{0, 0, 0} (tensorAlgebra A C)) (k : K.M) : rmulG K 1 k = k := by
  rw [rmulG, rightMulLin_apply, MulOpposite.op_one, one_smul]

end InverseA

section StepA

variable {A₁ A₂ C₁ C₂ : DifferentialGradedAlgebra.{0, 0} R}
  (U : DifferentialGradedModule.{0, 0, 0} A₁) (P : DifferentialGradedModule.{0, 0, 0} A₂)
  (K₁ : DifferentialGradedModule.{0, 0, 0} (tensorAlgebra A₁ C₁))
  (K₂ : DifferentialGradedModule.{0, 0, 0} (tensorAlgebra A₂ C₂))

/-- The source, restricted to `C₂` and shifted by `e`. -/
abbrev Z₂ (e : ℤ) : DifferentialGradedModule.{0, 0, 0} C₂ :=
  shift (restrictScalars (inclRightDGA C₁ C₂) (ZK U P K₁ K₂)) e

/-- The first graded balanced map, for fixed homogeneous `u` and `k₁`. -/
def tA {h j : ℤ} (u : U.grading h) (k₁ : K₁.grading j) :
    GradedBalancedMap (bimG K₂) P (Z₂ U P K₁ K₂ (h + j)) where
  toLinearMap := (TensorProduct.mk R P.M K₂.M).compr₂
    (phiK U P K₁ K₂ ∘ₗ TensorProduct.mk R _ _ (u.1 ⊗ₜ[R] k₁.1))
  map_grading p q x y := by
    change phiK U P K₁ K₂ ((u.1 ⊗ₜ[R] k₁.1) ⊗ₜ[R] (x.1 ⊗ₜ[R] y.1)) ∈
      (ZK U P K₁ K₂).grading (p + q + (h + j))
    rw [phiK_tmul U P K₁ K₂ u.1 x k₁ y.1]
    refine Submodule.smul_of_tower_mem _ _ ?_
    have := pureZ_mem U P K₁ K₂ u.2 x.2 k₁.2 y.2
    rwa [show h + p + (j + q) = p + q + (h + j) by ring] at this
  balance p q n x y a := by
    have hv : leftActV (bimG K₂) a y = actG K₂ a.1 y.1 := leftAction_val _ _ (bimG K₂) n q a y
    rw [hv]
    change phiK U P K₁ K₂ ((u.1 ⊗ₜ[R] k₁.1) ⊗ₜ[R] ((op a.1 • x.1) ⊗ₜ[R] y.1)) =
      phiK U P K₁ K₂ ((u.1 ⊗ₜ[R] k₁.1) ⊗ₜ[R] (x.1 ⊗ₜ[R] actG K₂ a.1 y.1))
    have hax : op a.1 • x.1 ∈ P.grading (p + n) := P.smul_mem p n x.1 a.1 x.2 a.2
    rw [phiK_tmul U P K₁ K₂ u.1 ⟨_, hax⟩ k₁ y.1, phiK_tmul U P K₁ K₂ u.1 x k₁]
    dsimp only
    rw [← rmulE_one_left U P u.1 a x, pureZ_balance U P K₁ K₂ ⟨1, SetLike.GradedOne.one_mem⟩ a,
      actE_tmul K₁ K₂ ⟨1, SetLike.GradedOne.one_mem⟩ a k₁.2 y.2, actG_one, map_zsmul, smul_smul,
      ← Units.val_mul, ← Int.negOnePow_add]
    exact zsmul_sign1 ⟨n * j, by ring⟩ _
  map_right x y b := by
    change phiK U P K₁ K₂ ((u.1 ⊗ₜ[R] k₁.1) ⊗ₜ[R] (x ⊗ₜ[R] rmulG K₂ b y)) =
      op (tens (1 : C₁.A) b) • phiK U P K₁ K₂ ((u.1 ⊗ₜ[R] k₁.1) ⊗ₜ[R] (x ⊗ₜ[R] y))
    induction x using DirectSum.Decomposition.inductionOn P.grading with
    | zero => simp
    | add x x' hx hx' => simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, hx, hx',
        smul_add]
    | @homogeneous i x =>
      induction y using DirectSum.Decomposition.inductionOn K₂.grading with
      | zero => simp
      | add y y' hy hy' => simp only [map_add, TensorProduct.tmul_add, hy, hy', smul_add]
      | @homogeneous l y =>
        rw [phiK_tmul U P K₁ K₂ u.1 x k₁, phiK_tmul U P K₁ K₂ u.1 x k₁]
        have hr := rmulK_tmul K₁ K₂ (⟨1, SetLike.GradedOne.one_mem⟩ : C₁.grading 0) b k₁.1 y.2
        rw [rmulG_one, zero_mul, Int.negOnePow_zero, Units.val_one, one_smul] at hr
        dsimp only at hr
        rw [← hr, pureZ_right, smul_comm]

/-- The first lift, for fixed homogeneous `u` and `k₁`. -/
def liftA {h j : ℤ} (u : U.grading h) (k₁ : K₁.grading j) :
    (tensorObj (bimG K₂) P).M →ₗ[R] (ZK U P K₁ K₂).M :=
  (tA U P K₁ K₂ u k₁).lift

theorem liftA_pure {h j : ℤ} (u : U.grading h) (k₁ : K₁.grading j) (v : P.M) (k₂ : K₂.M) :
    liftA U P K₁ K₂ u k₁ ((tensorPure (bimG K₂) P).toLinearMap v k₂) =
      phiK U P K₁ K₂ ((u.1 ⊗ₜ[R] k₁.1) ⊗ₜ[R] (v ⊗ₜ[R] k₂)) :=
  (tA U P K₁ K₂ u k₁).lift_pure v k₂

/-- The first lift, bilinear on homogeneous pieces. -/
def liftAB (h j : ℤ) : U.grading h →ₗ[R] K₁.grading j →ₗ[R]
    ((tensorObj (bimG K₂) P).M →ₗ[R] (ZK U P K₁ K₂).M) :=
  LinearMap.mk₂ R (fun u k ↦ liftA U P K₁ K₂ u k)
    (fun u u' k ↦ ((tA U P K₁ K₂ (u + u') k).lift_unique (liftA U P K₁ K₂ u k + liftA U P K₁ K₂ u' k)
      (fun x y ↦ by
        rw [LinearMap.add_apply, liftA_pure, liftA_pure]
        change _ = phiK U P K₁ K₂ (((u + u' : U.grading h).1 ⊗ₜ[R] k.1) ⊗ₜ[R] (x ⊗ₜ[R] y))
        rw [Submodule.coe_add, TensorProduct.add_tmul, TensorProduct.add_tmul, map_add])).symm)
    (fun c u k ↦ ((tA U P K₁ K₂ (c • u) k).lift_unique (c • liftA U P K₁ K₂ u k)
      (fun x y ↦ by
        rw [LinearMap.smul_apply, liftA_pure]
        change _ = phiK U P K₁ K₂ (((c • u : U.grading h).1 ⊗ₜ[R] k.1) ⊗ₜ[R] (x ⊗ₜ[R] y))
        rw [Submodule.coe_smul, ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul', map_smul])).symm)
    (fun u k k' ↦ ((tA U P K₁ K₂ u (k + k')).lift_unique (liftA U P K₁ K₂ u k + liftA U P K₁ K₂ u k')
      (fun x y ↦ by
        rw [LinearMap.add_apply, liftA_pure, liftA_pure]
        change _ = phiK U P K₁ K₂ ((u.1 ⊗ₜ[R] (k + k' : K₁.grading j).1) ⊗ₜ[R] (x ⊗ₜ[R] y))
        rw [Submodule.coe_add, TensorProduct.tmul_add, TensorProduct.add_tmul, map_add])).symm)
    (fun c u k ↦ ((tA U P K₁ K₂ u (c • k)).lift_unique (c • liftA U P K₁ K₂ u k)
      (fun x y ↦ by
        rw [LinearMap.smul_apply, liftA_pure]
        change _ = phiK U P K₁ K₂ ((u.1 ⊗ₜ[R] (c • k : K₁.grading j).1) ⊗ₜ[R] (x ⊗ₜ[R] y))
        rw [Submodule.coe_smul, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', map_smul])).symm)

/-- The first lift, bilinear in `u` and `k₁`. -/
def lamA : U.M →ₗ[R] K₁.M →ₗ[R] ((tensorObj (bimG K₂) P).M →ₗ[R] (ZK U P K₁ K₂).M) :=
  DirectSum.toModule R ℤ _ (fun h ↦ LinearMap.flip
      (DirectSum.toModule R ℤ _ (fun j ↦ (liftAB U P K₁ K₂ h j).flip) ∘ₗ
        (DirectSum.decomposeLinearEquiv K₁.grading).toLinearMap)) ∘ₗ
    (DirectSum.decomposeLinearEquiv U.grading).toLinearMap

theorem lamA_of_mem {h j : ℤ} {u : U.M} (hu : u ∈ U.grading h) {k : K₁.M} (hk : k ∈ K₁.grading j) :
    lamA U P K₁ K₂ u k = liftA U P K₁ K₂ ⟨u, hu⟩ ⟨k, hk⟩ := by
  have e1 : (DirectSum.decomposeLinearEquiv U.grading) u =
      DirectSum.lof R ℤ (fun i ↦ U.grading i) h ⟨u, hu⟩ := by
    rw [DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem U.grading hu]; rfl
  have e2 : (DirectSum.decomposeLinearEquiv K₁.grading) k =
      DirectSum.lof R ℤ (fun i ↦ K₁.grading i) j ⟨k, hk⟩ := by
    rw [DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem K₁.grading hk]; rfl
  simp only [lamA, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, e1, DirectSum.toModule_lof,
    LinearMap.flip_apply, e2]
  rfl

theorem lamA_pure (u : U.M) (k : K₁.M) (v : P.M) (k₂ : K₂.M) :
    lamA U P K₁ K₂ u k ((tensorPure (bimG K₂) P).toLinearMap v k₂) =
      phiK U P K₁ K₂ ((u ⊗ₜ[R] k) ⊗ₜ[R] (v ⊗ₜ[R] k₂)) := by
  induction u using DirectSum.Decomposition.inductionOn U.grading with
  | zero => simp
  | add u u' hu hu' => simp only [map_add, LinearMap.add_apply, hu, hu', TensorProduct.add_tmul]
  | @homogeneous h u =>
    induction k using DirectSum.Decomposition.inductionOn K₁.grading with
    | zero => simp
    | add k k' hk hk' => simp only [map_add, LinearMap.add_apply, hk, hk', TensorProduct.tmul_add,
        TensorProduct.add_tmul]
    | @homogeneous j k => rw [lamA_of_mem U P K₁ K₂ u.2 k.2, liftA_pure]

end StepA

section StepB

variable {A₁ A₂ C₁ C₂ : DifferentialGradedAlgebra.{0, 0} R}
  (U : DifferentialGradedModule.{0, 0, 0} A₁) (P : DifferentialGradedModule.{0, 0, 0} A₂)
  (K₁ : DifferentialGradedModule.{0, 0, 0} (tensorAlgebra A₁ C₁))
  (K₂ : DifferentialGradedModule.{0, 0, 0} (tensorAlgebra A₂ C₂))

/-- The source, restricted to `C₁` and shifted by `f`. -/
abbrev Z₁ (f : ℤ) : DifferentialGradedModule.{0, 0, 0} C₁ :=
  shift (restrictScalars (inclLeftDGA C₁ C₂) (ZK U P K₁ K₂)) f

/-- The sign `(-1)^{f (n - f)}` on the degree-`n` part of the source. -/
abbrev kap (f : ℤ) : (ZK U P K₁ K₂).M →ₗ[R] (ZK U P K₁ K₂).M := koszulPower (Z₁ U P K₁ K₂ f) f

theorem kap_of_mem (f : ℤ) {d : ℤ} {m : (ZK U P K₁ K₂).M} (hm : m ∈ (ZK U P K₁ K₂).grading d) :
    kap U P K₁ K₂ f m = ((f * (d - f)).negOnePow : ℤ) • m := by
  have hm' : m ∈ (Z₁ U P K₁ K₂ f).grading (d - f) := by
    change m ∈ (ZK U P K₁ K₂).grading (d - f + f); rwa [sub_add_cancel]
  exact koszulPower_apply_coe (Z₁ U P K₁ K₂ f) f (d - f) ⟨m, hm'⟩

theorem kap_kap (f : ℤ) (m : (ZK U P K₁ K₂).M) : kap U P K₁ K₂ f (kap U P K₁ K₂ f m) = m := by
  induction m using DirectSum.Decomposition.inductionOn (ZK U P K₁ K₂).grading with
  | zero => simp
  | add m m' hm hm' => simp only [map_add, hm, hm']
  | @homogeneous d m =>
    rw [kap_of_mem U P K₁ K₂ f m.2, map_zsmul, kap_of_mem U P K₁ K₂ f m.2, negOnePow_smul_smul]

theorem pure₂_mem {i l : ℤ} {v : P.M} (hv : v ∈ P.grading i) {k₂ : K₂.M} (hk₂ : k₂ ∈ K₂.grading l) :
    (tensorPure (bimG K₂) P).toLinearMap v k₂ ∈ (tensorObj (bimG K₂) P).grading (i + l) :=
  pure_mem (bimG K₂) P hv hk₂

theorem lamA_right (u : U.M) {q t : ℤ} (k : K₁.grading q) (c : C₁.grading t)
    (z : (tensorObj (bimG K₂) P).M) :
    lamA U P K₁ K₂ u (rmulG K₁ c.1 k.1) z =
      op (tens c.1 (1 : C₂.A)) • lamA U P K₁ K₂ u k.1 (koszulPower (tensorObj (bimG K₂) P) t z) := by
  have key : lamA U P K₁ K₂ u (rmulG K₁ c.1 k.1) =
      rightMulLin (ZK U P K₁ K₂) (tens c.1 (1 : C₂.A)) ∘ₗ lamA U P K₁ K₂ u k.1 ∘ₗ
        koszulPower (tensorObj (bimG K₂) P) t := by
    refine tensorObj_ext_bihom (bimG K₂) P _ _ fun i l v k₂ ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply,
      koszulPower_apply_coe (tensorObj (bimG K₂) P) t (i + l) ⟨_, pure₂_mem P K₂ v.2 k₂.2⟩]
    dsimp only
    rw [map_zsmul, map_zsmul, lamA_pure, lamA_pure,
      phiK_tmul U P K₁ K₂ u v ⟨_, rmulG_mem K₁ c k.2⟩, phiK_tmul U P K₁ K₂ u v k]
    dsimp only
    have hr := rmulK_tmul K₁ K₂ c 1 k.1 k₂.2
    rw [rmulG_one] at hr
    have hr' : rmulG K₁ c.1 k.1 ⊗ₜ[R] k₂.1 = ((t * l).negOnePow : ℤ) • rmulK K₁ K₂ (tens c.1 1) (k.1 ⊗ₜ[R] k₂.1) := by
      rw [hr, negOnePow_smul_smul]
    rw [hr', map_zsmul, pureZ_right, rightMulLin_apply, smul_smul,
      smul_comm (op (tens c.1 (1 : C₂.A))) (_ : ℤ), smul_smul,
      ← Units.val_mul, ← Units.val_mul, ← Int.negOnePow_add, ← Int.negOnePow_add]
    rw [zsmul_sign1 (a := i * (q + t) + t * l) (b := t * (i + l) + i * q) ⟨0, by ring⟩]
  rw [key]; rfl

/-- The second graded balanced map, for a fixed homogeneous `z`. -/
def tB {f : ℤ} (z : (tensorObj (bimG K₂) P).grading f) :
    GradedBalancedMap (bimG K₁) U (Z₁ U P K₁ K₂ f) where
  toLinearMap := ((lamA U P K₁ K₂).compr₂ (LinearMap.applyₗ z.1)).compr₂ (kap U P K₁ K₂ f)
  map_grading p q u k := by
    change kap U P K₁ K₂ f (lamA U P K₁ K₂ u.1 k.1 z.1) ∈ (ZK U P K₁ K₂).grading (p + q + f)
    rw [lamA_of_mem U P K₁ K₂ u.2 k.2]
    have hm : liftA U P K₁ K₂ ⟨u.1, u.2⟩ ⟨k.1, k.2⟩ z.1 ∈ (ZK U P K₁ K₂).grading (f + (p + q)) :=
      (tA U P K₁ K₂ ⟨u.1, u.2⟩ ⟨k.1, k.2⟩).lift_mem z.2
    rw [kap_of_mem U P K₁ K₂ f hm]
    refine Submodule.smul_of_tower_mem _ _ ?_
    rwa [show p + q + f = f + (p + q) by ring]
  balance p q n u k a := by
    have hv : leftActV (bimG K₁) a k = actG K₁ a.1 k.1 := leftAction_val _ _ (bimG K₁) n q a k
    rw [hv]
    change kap U P K₁ K₂ f (lamA U P K₁ K₂ (op a.1 • u.1) k.1 z.1) =
      kap U P K₁ K₂ f (lamA U P K₁ K₂ u.1 (actG K₁ a.1 k.1) z.1)
    congr 1
    have key : lamA U P K₁ K₂ (op a.1 • u.1) k.1 = lamA U P K₁ K₂ u.1 (actG K₁ a.1 k.1) := by
      refine tensorObj_ext_bihom (bimG K₂) P _ _ fun i l v k₂ ↦ ?_
      rw [lamA_pure, lamA_pure, phiK_tmul U P K₁ K₂ _ v ⟨k.1, k.2⟩,
        phiK_tmul U P K₁ K₂ _ v ⟨_, actG_mem K₁ a k.2⟩]
      dsimp only
      have h1 := rmulE_one_right U P a u.1 v
      have h1' : (op a.1 • u.1) ⊗ₜ[R] v.1 = ((n * i).negOnePow : ℤ) • rmulE U P (tens a.1 1) (u.1 ⊗ₜ[R] v.1) := by
        rw [h1, negOnePow_smul_smul]
      rw [h1', map_zsmul, LinearMap.smul_apply,
        pureZ_balance U P K₁ K₂ a ⟨1, SetLike.GradedOne.one_mem⟩,
        actE_tmul K₁ K₂ a ⟨1, SetLike.GradedOne.one_mem⟩ k.2 k₂.2, actG_one, map_zsmul, smul_smul,
        smul_smul, ← Units.val_mul, ← Units.val_mul, ← Int.negOnePow_add, ← Int.negOnePow_add]
      exact zsmul_sign1 ⟨0, by ring⟩ _
    rw [key]
  map_right u k b := by
    change kap U P K₁ K₂ f (lamA U P K₁ K₂ u (rmulG K₁ b k) z.1) =
      op (tens b (1 : C₂.A)) • kap U P K₁ K₂ f (lamA U P K₁ K₂ u k z.1)
    induction u using DirectSum.Decomposition.inductionOn U.grading with
    | zero => simp
    | add u u' hu hu' => simp only [map_add, LinearMap.add_apply, hu, hu', smul_add]
    | @homogeneous p u =>
      induction k using DirectSum.Decomposition.inductionOn K₁.grading with
      | zero => simp
      | add k k' hk hk' => simp only [map_add, LinearMap.add_apply, hk, hk', smul_add]
      | @homogeneous q k =>
        induction b using DirectSum.Decomposition.inductionOn C₁.grading with
        | zero =>
          rw [show rmulG K₁ 0 = 0 from map_zero (rmulBil (bimG K₁).rightModule),
            show tens (0 : C₁.A) (1 : C₂.A) = 0 by simp [tens], MulOpposite.op_zero, zero_smul]
          simp
        | add b b' hb hb' =>
          rw [show rmulG K₁ (b + b') = rmulG K₁ b + rmulG K₁ b' from
              map_add (rmulBil (bimG K₁).rightModule) b b',
            show tens (b + b') (1 : C₂.A) = tens b 1 + tens b' 1 by simp [tens, TensorProduct.add_tmul],
            MulOpposite.op_add, add_smul, LinearMap.add_apply, map_add, LinearMap.add_apply, map_add,
            hb, hb']
        | @homogeneous t b =>
          rw [lamA_right U P K₁ K₂ u.1 k b,
            koszulPower_apply_coe (tensorObj (bimG K₂) P) t f z, map_zsmul]
          have hm : lamA U P K₁ K₂ u.1 k.1 z.1 ∈ (ZK U P K₁ K₂).grading (f + (p + q)) := by
            rw [lamA_of_mem U P K₁ K₂ u.2 k.2]
            exact (tA U P K₁ K₂ ⟨u.1, u.2⟩ ⟨k.1, k.2⟩).lift_mem z.2
          have hbm : op (tens b.1 (1 : C₂.A)) • lamA U P K₁ K₂ u.1 k.1 z.1 ∈
              (ZK U P K₁ K₂).grading (f + (p + q) + (t + 0)) :=
            (ZK U P K₁ K₂).smul_mem _ _ _ _ hm (tmul_mem_grading C₁ C₂ t 0 _ _ b.2
              SetLike.GradedOne.one_mem)
          rw [smul_comm (op (tens b.1 (1 : C₂.A))), map_zsmul, kap_of_mem U P K₁ K₂ f hbm,
            kap_of_mem U P K₁ K₂ f hm, smul_comm (op (tens b.1 (1 : C₂.A))), smul_smul,
            ← Units.val_mul, ← Int.negOnePow_add]
          exact zsmul_sign1 ⟨f * t, by ring⟩ _

end StepB

section Iso

variable {A₁ A₂ C₁ C₂ : DifferentialGradedAlgebra.{0, 0} R}
  (U : DifferentialGradedModule.{0, 0, 0} A₁) (P : DifferentialGradedModule.{0, 0, 0} A₂)
  (K₁ : DifferentialGradedModule.{0, 0, 0} (tensorAlgebra A₁ C₁))
  (K₂ : DifferentialGradedModule.{0, 0, 0} (tensorAlgebra A₂ C₂))

/-- The second lift, for a fixed homogeneous `z`, with the sign removed. -/
def liftB {f : ℤ} (z : (tensorObj (bimG K₂) P).grading f) :
    (tensorObj (bimG K₁) U).M →ₗ[R] (ZK U P K₁ K₂).M :=
  kap U P K₁ K₂ f ∘ₗ (tB U P K₁ K₂ z).lift

theorem liftB_pure {f : ℤ} (z : (tensorObj (bimG K₂) P).grading f) (u : U.M) (k : K₁.M) :
    liftB U P K₁ K₂ z ((tensorPure (bimG K₁) U).toLinearMap u k) = lamA U P K₁ K₂ u k z.1 := by
  rw [liftB, LinearMap.comp_apply, (tB U P K₁ K₂ z).lift_pure]
  exact kap_kap U P K₁ K₂ f _

/-- The second lift, linear in the homogeneous `z`. -/
def liftBL (f : ℤ) : (tensorObj (bimG K₂) P).grading f →ₗ[R]
    ((tensorObj (bimG K₁) U).M →ₗ[R] (ZK U P K₁ K₂).M) where
  toFun z := liftB U P K₁ K₂ z
  map_add' z z' := tensorObj_linearMap_ext (bimG K₁) U _ _ fun u k ↦ by
    rw [LinearMap.add_apply, liftB_pure, liftB_pure, liftB_pure, Submodule.coe_add, map_add]
  map_smul' c z := tensorObj_linearMap_ext (bimG K₁) U _ _ fun u k ↦ by
    rw [LinearMap.smul_apply, liftB_pure, liftB_pure, Submodule.coe_smul, map_smul, RingHom.id_apply]

/-- The inverse of the Künneth map, as a bilinear map. -/
def psiBil : (tensorObj (bimG K₁) U).M →ₗ[R] (tensorObj (bimG K₂) P).M →ₗ[R] (ZK U P K₁ K₂).M :=
  (DirectSum.toModule R ℤ _ (fun f ↦ liftBL U P K₁ K₂ f) ∘ₗ
    (DirectSum.decomposeLinearEquiv (tensorObj (bimG K₂) P).grading).toLinearMap).flip

theorem psiBil_pure (u : U.M) (k : K₁.M) (z : (tensorObj (bimG K₂) P).M) :
    psiBil U P K₁ K₂ ((tensorPure (bimG K₁) U).toLinearMap u k) z = lamA U P K₁ K₂ u k z := by
  induction z using DirectSum.Decomposition.inductionOn (tensorObj (bimG K₂) P).grading with
  | zero => simp
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | @homogeneous f z =>
    have e : (DirectSum.decomposeLinearEquiv (tensorObj (bimG K₂) P).grading) z.1 =
        DirectSum.lof R ℤ (fun i ↦ (tensorObj (bimG K₂) P).grading i) f z := by
      rw [DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_coe]; rfl
    simp only [psiBil, LinearMap.flip_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, e,
      DirectSum.toModule_lof]
    exact liftB_pure U P K₁ K₂ z u k

/-- The inverse of the Künneth map, as a linear map. -/
def psiK : ((tensorObj (bimG K₁) U).M ⊗[R] (tensorObj (bimG K₂) P).M) →ₗ[R] (ZK U P K₁ K₂).M :=
  TensorProduct.lift (psiBil U P K₁ K₂)

theorem psiK_pure (u : U.M) (k₁ : K₁.M) (v : P.M) (k₂ : K₂.M) :
    psiK U P K₁ K₂ ((tensorPure (bimG K₁) U).toLinearMap u k₁ ⊗ₜ[R]
        (tensorPure (bimG K₂) P).toLinearMap v k₂) =
      phiK U P K₁ K₂ ((u ⊗ₜ[R] k₁) ⊗ₜ[R] (v ⊗ₜ[R] k₂)) := by
  rw [psiK, TensorProduct.lift.tmul, psiBil_pure, lamA_pure]

/-- The Künneth map on the plain tensor product. -/
def kunK : (ZK U P K₁ K₂).M →ₗ[R] (tensorObj (bimG K₁) U).M ⊗[R] (tensorObj (bimG K₂) P).M :=
  (kunnethHom U P K₁ K₂).toFun

theorem kunK_pure (x : U.M ⊗[R] P.M) (y : K₁.M ⊗[R] K₂.M) :
    kunK U P K₁ K₂ (pureZ U P K₁ K₂ x y) = fwdK U P K₁ K₂ x y :=
  kunnethHom_pure U P K₁ K₂ x y

theorem psiK_kunK_pure (x : U.M ⊗[R] P.M) (y : K₁.M ⊗[R] K₂.M) :
    psiK U P K₁ K₂ (kunK U P K₁ K₂ (pureZ U P K₁ K₂ x y)) = pureZ U P K₁ K₂ x y := by
  induction x using tmul_induction U P with
  | h0 => simp
  | hadd x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | htmul h i u v =>
    induction y using tmul_induction K₁ K₂ with
    | h0 => simp
    | hadd y y' hy hy' => simp only [map_add, hy, hy']
    | htmul j l k₁ k₂ =>
      rw [kunK_pure, fwdK_tmul U P K₁ K₂ u.1 v k₁, map_zsmul, psiK_pure,
        phiK_tmul U P K₁ K₂ u.1 v k₁, negOnePow_smul_smul]

theorem psiK_kunneth (z : (ZK U P K₁ K₂).M) : psiK U P K₁ K₂ ((kunnethHom U P K₁ K₂).toFun z) = z := by
  have key : psiK U P K₁ K₂ ∘ₗ kunK U P K₁ K₂ = LinearMap.id :=
    tensorObj_linearMap_ext (bimG (extK K₁ K₂)) (dgExtModule U P) _ _ fun x y ↦
      psiK_kunK_pure U P K₁ K₂ x y
  exact LinearMap.congr_fun key z

theorem kunK_psiK_pure {h j i l : ℤ} (u : U.grading h) (k₁ : K₁.grading j) (v : P.grading i)
    (k₂ : K₂.grading l) :
    kunK U P K₁ K₂ (psiK U P K₁ K₂ ((tensorPure (bimG K₁) U).toLinearMap u.1 k₁.1 ⊗ₜ[R]
        (tensorPure (bimG K₂) P).toLinearMap v.1 k₂.1)) =
      (tensorPure (bimG K₁) U).toLinearMap u.1 k₁.1 ⊗ₜ[R] (tensorPure (bimG K₂) P).toLinearMap v.1 k₂.1 := by
  rw [psiK_pure, phiK_tmul U P K₁ K₂ u.1 v k₁, map_zsmul, kunK_pure, fwdK_tmul U P K₁ K₂ u.1 v k₁,
    negOnePow_smul_smul]

theorem kunneth_psiK (w : (tensorObj (bimG K₁) U).M ⊗[R] (tensorObj (bimG K₂) P).M) :
    (kunnethHom U P K₁ K₂).toFun (psiK U P K₁ K₂ w) = w := by
  have key : kunK U P K₁ K₂ ∘ₗ psiK U P K₁ K₂ = LinearMap.id := by
    refine TensorProduct.ext' fun z₁ z₂ ↦ ?_
    have h1 : (kunK U P K₁ K₂ ∘ₗ psiK U P K₁ K₂) ∘ₗ (TensorProduct.mk R _ _).flip z₂ =
        (TensorProduct.mk R _ _).flip z₂ := by
      refine tensorObj_ext_bihom (bimG K₁) U _ _ fun h j u k₁ ↦ ?_
      have h2 : (kunK U P K₁ K₂ ∘ₗ psiK U P K₁ K₂) ∘ₗ
          TensorProduct.mk R _ _ ((tensorPure (bimG K₁) U).toLinearMap u.1 k₁.1) =
          TensorProduct.mk R _ _ ((tensorPure (bimG K₁) U).toLinearMap u.1 k₁.1) :=
        tensorObj_ext_bihom (bimG K₂) P _ _ fun i l v k₂ ↦
          kunK_psiK_pure U P K₁ K₂ u ⟨k₁.1, k₁.2⟩ v ⟨k₂.1, k₂.2⟩
      exact LinearMap.congr_fun h2 z₂
    exact LinearMap.congr_fun h1 z₁
  exact LinearMap.congr_fun key w

theorem kunnethHom_bijective : Function.Bijective (kunnethHom U P K₁ K₂).toFun :=
  ⟨Function.LeftInverse.injective (g := psiK U P K₁ K₂) (psiK_kunneth U P K₁ K₂),
    Function.RightInverse.surjective (g := psiK U P K₁ K₂) (kunneth_psiK U P K₁ K₂)⟩

instance : IsIso (kunnethHom U P K₁ K₂) :=
  isIso_of_bijective _ (kunnethHom_bijective U P K₁ K₂)

/-- **Künneth isomorphism** `(U ⊠ P) ⊗ (K₁ ⊠ K₂) ≅ (U ⊗ K₁) ⊠ (P ⊗ K₂)`. -/
def kunnethIso : tensorObj (bimG (extK K₁ K₂)) (dgExtModule U P) ≅
    dgExtModule (tensorObj (bimG K₁) U) (tensorObj (bimG K₂) P) :=
  asIso (kunnethHom U P K₁ K₂)

end Iso

end IntegralARC.Kernel
