module

public import IntegralARC.Lift.ExteriorProduct
public import IntegralARC.Lift.Triangulated.LocalizeIsoConsequences
public import StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorBimoduleShift
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorBimoduleMap

/-! # Tensor product as a functor of the bimodule variable

For a right DG `D`-module `Y`, the functor `N ↦ Y ⊗_D N` on `D`-bimodules is the tensor product
with the evaluation bimodule `Y ⊠ D`, a `(Dᵉ, D)`-bimodule with
`(a° ⊗ b) · (y ⊗ x) = (-1)^{(|a|+|b|)|y|} (y a) ⊗ (b x)`. This file builds that bimodule and the
strict isomorphism `K ⊗_{Dᵉ} (Y ⊠ D) ≅ Y ⊗_D K` for every right `Dᵉ`-module `K`. -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory MulOpposite IntegralARC.Lift
open DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule DifferentialGraded.Bimodule
open scoped TensorProduct DirectSum

variable {R : Type} [CommRing R]

section OppOpp

variable (A : DifferentialGradedAlgebra.{0, 0} R)

/-- The identification of the double graded opposite with `A`. -/
def oppOppInvLinear : (oppAlgebra (oppAlgebra A)).A →ₗ[R] A.A :=
  (opposite R A).equiv.toLinearMap ∘ₗ (opposite R (oppAlgebra A)).equiv.toLinearMap

theorem oppOppInvLinear_mem {n : ℤ} {a : (oppAlgebra (oppAlgebra A)).A}
    (ha : a ∈ (oppAlgebra (oppAlgebra A)).grading n) : oppOppInvLinear A a ∈ A.grading n := by
  have h1 : (opposite R (oppAlgebra A)).equiv a ∈ (oppAlgebra A).grading n :=
    ((opposite R (oppAlgebra A)).mem_grading_iff n a).mp ha
  exact ((opposite R A).mem_grading_iff n _).mp h1

theorem oppOppInvLinear_mul_of_mem {n m : ℤ} {a b : (oppAlgebra (oppAlgebra A)).A}
    (ha : a ∈ (oppAlgebra (oppAlgebra A)).grading n)
    (hb : b ∈ (oppAlgebra (oppAlgebra A)).grading m) :
    oppOppInvLinear A (a * b) = oppOppInvLinear A a * oppOppInvLinear A b := by
  have ha' : (opposite R (oppAlgebra A)).equiv a ∈ (oppAlgebra A).grading n :=
    ((opposite R (oppAlgebra A)).mem_grading_iff n a).mp ha
  have hb' : (opposite R (oppAlgebra A)).equiv b ∈ (oppAlgebra A).grading m :=
    ((opposite R (oppAlgebra A)).mem_grading_iff m b).mp hb
  change (opposite R A).equiv ((opposite R (oppAlgebra A)).equiv (a * b)) =
    (opposite R A).equiv ((opposite R (oppAlgebra A)).equiv a) *
      (opposite R A).equiv ((opposite R (oppAlgebra A)).equiv b)
  rw [(opposite R (oppAlgebra A)).map_mul_of_mem n m _ _ ha hb, Units.smul_def, map_zsmul,
    (opposite R A).map_mul_of_mem m n _ _ hb' ha', Units.smul_def, smul_smul,
    show m * n = n * m from mul_comm m n, ← Units.val_mul, ← Int.negOnePow_add,
    show n * m + n * m = 2 * (n * m) by ring, Int.negOnePow_two_mul, Units.val_one, one_smul]

theorem oppOppInvLinear_mul (a b : (oppAlgebra (oppAlgebra A)).A) :
    oppOppInvLinear A (a * b) = oppOppInvLinear A a * oppOppInvLinear A b := by
  induction a using DirectSum.Decomposition.inductionOn (oppAlgebra (oppAlgebra A)).grading with
  | zero => simp
  | add a a' ha ha' => simp only [add_mul, map_add, ha, ha']
  | @homogeneous n a =>
    induction b using DirectSum.Decomposition.inductionOn (oppAlgebra (oppAlgebra A)).grading with
    | zero => simp
    | add b b' hb hb' => simp only [mul_add, map_add, hb, hb']
    | @homogeneous m b => exact oppOppInvLinear_mul_of_mem A a.property b.property

theorem oppOppInvLinear_one : oppOppInvLinear A 1 = 1 := by
  change (opposite R A).equiv ((opposite R (oppAlgebra A)).equiv 1) = 1
  rw [(opposite R (oppAlgebra A)).map_one, (opposite R A).map_one]

/-- The double graded opposite maps back to `A`. -/
def oppOppInv : (oppAlgebra (oppAlgebra A)).Hom A where
  toAlgebraHom := AlgHom.ofLinearMap (oppOppInvLinear A) (oppOppInvLinear_one A)
    (oppOppInvLinear_mul A)
  map_grading n a ha := oppOppInvLinear_mem A ha
  map_d a := by
    change (opposite R A).equiv ((opposite R (oppAlgebra A)).equiv ((oppAlgebra (oppAlgebra A)).d a)) =
      A.d ((opposite R A).equiv ((opposite R (oppAlgebra A)).equiv a))
    rw [(opposite R (oppAlgebra A)).map_d, (opposite R A).map_d]

theorem oppOppInv_apply (a : A.A) :
    (oppOppInv A).toAlgebraHom
      ((opposite R (oppAlgebra A)).equiv.symm ((opposite R A).equiv.symm a)) = a := by
  change (opposite R A).equiv ((opposite R (oppAlgebra A)).equiv
    ((opposite R (oppAlgebra A)).equiv.symm ((opposite R A).equiv.symm a))) = a
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

end OppOpp

section EvalBimodule

variable (D : DifferentialGradedAlgebra.{0, 0} R)

/-- The algebra map `(Dᵉ)ᵒᵖ ⊗ D → D ⊗ Dᵉ`, `(a° ⊗ b)° ⊗ c ↦ a ⊗ (b° ⊗ c)`. -/
def evalHom : (tensorAlgebra (tensorAlgebra D D) D).Hom (tensorProduct D (tensorAlgebra D D)) :=
  (dgTensorAssoc D (oppAlgebra D) D).comp
    ((tensorHomPair (tensorHomPair (oppOppInv D) (oppAlgebra D).idHom) D.idHom).comp
      (tensorHomPair (oppTensorInv (oppAlgebra D) D) D.idHom))

theorem evalHom_tmul (a b c : D.A) :
    (evalHom D).toAlgebraHom
      (GradedTensorProduct.of R (oppAlgebra (tensorAlgebra D D)).grading D.grading
        ((opposite R (tensorAlgebra D D)).equiv.symm
          (GradedTensorProduct.of R (oppAlgebra D).grading D.grading
            ((opposite R D).equiv.symm a ⊗ₜ[R] b)) ⊗ₜ[R] c)) =
      GradedTensorProduct.of R D.grading (tensorAlgebra D D).grading
        (a ⊗ₜ[R] GradedTensorProduct.of R (oppAlgebra D).grading D.grading
          ((opposite R D).equiv.symm b ⊗ₜ[R] c)) := by
  unfold evalHom
  simp only [DifferentialGradedAlgebra.Hom.comp_toAlgebraHom, AlgHom.comp_apply]
  rw [tensorHomPair_tmul, oppTensorInv_tmul, tensorHomPair_tmul, tensorHomPair_tmul,
    oppOppInv_apply]
  exact dgTensorAssoc_tmul D (oppAlgebra D) D a _ c

/-- The regular `D`-bimodule as a right `Dᵉ`-module. -/
abbrev regΔ : DifferentialGradedModule.{0, 0, 0} (tensorAlgebra D D) :=
  toTensorModule D D (Bimodule.regular D.idHom)

variable {D}

/-- **The evaluation bimodule** `Y ⊠ D`, a `(Dᵉ, D)`-bimodule. -/
def evalBimodule (Y : DifferentialGradedModule.{0, 0, 0} D) : Bimodule (tensorAlgebra D D) D :=
  ofTensorModule (tensorAlgebra D D) D (restrictScalars (evalHom D) (dgExtModule Y (regΔ D)))

/-- The carrier of the evaluation bimodule is `Y ⊗ D`. -/
abbrev evalK (Y : DifferentialGradedModule.{0, 0, 0} D) :
    DifferentialGradedModule.{0, 0, 0} (tensorAlgebra (tensorAlgebra D D) D) :=
  restrictScalars (evalHom D) (dgExtModule Y (regΔ D))

/-- The left `Dᵉ`-action on the evaluation bimodule, on the tensor carrier. -/
abbrev leftE (Y : DifferentialGradedModule.{0, 0, 0} D) (ε : (tensorAlgebra D D).A) :
    Y.M ⊗[R] (regΔ D).M →ₗ[R] Y.M ⊗[R] (regΔ D).M :=
  leftActionTotal (tensorAlgebra D D) D (evalBimodule Y).rightModule (evalBimodule Y).leftAction.val ε

/-- The right `D`-action on the evaluation bimodule, on the tensor carrier. -/
abbrev rightE (Y : DifferentialGradedModule.{0, 0, 0} D) (c : D.A) :
    Y.M ⊗[R] (regΔ D).M →ₗ[R] Y.M ⊗[R] (regΔ D).M :=
  rightMulLin (evalBimodule Y).rightModule c

theorem leftE_zero (Y : DifferentialGradedModule.{0, 0, 0} D) : leftE Y 0 = 0 := map_zero _

theorem leftE_add (Y : DifferentialGradedModule.{0, 0, 0} D) (ε ε' : (tensorAlgebra D D).A) :
    leftE Y (ε + ε') = leftE Y ε + leftE Y ε' := map_add _ _ _

theorem opp_symm_one (X : DifferentialGradedAlgebra.{0, 0} R) :
    (opposite R X).equiv.symm 1 = 1 := by
  rw [LinearEquiv.symm_apply_eq, (opposite R X).map_one]

theorem opp_symm_mem {X : DifferentialGradedAlgebra.{0, 0} R} {n : ℤ} {a : X.A}
    (ha : a ∈ X.grading n) : (opposite R X).equiv.symm a ∈ (oppAlgebra X).grading n := by
  rw [(opposite R X).mem_grading_iff, LinearEquiv.apply_symm_apply]; exact ha

/-- The left `Dᵉ`-action on the evaluation bimodule:
`(a° ⊗ b) · (y ⊗ x) = (-1)^{(|a|+|b|)|y|} (y a) ⊗ (b x)`. -/
theorem evalBimodule_leftAction (Y : DifferentialGradedModule.{0, 0, 0} D) {m₁ m₂ p q : ℤ}
    (a : D.grading m₁) (b : D.grading m₂) (y : Y.grading p) (x : (regΔ D).grading q) :
    leftE Y (GradedTensorProduct.of R (oppAlgebra D).grading D.grading
          ((opposite R D).equiv.symm a.1 ⊗ₜ[R] b.1)) (y.1 ⊗ₜ[R] x.1) =
      (((m₁ + m₂) * p).negOnePow : ℤ) • ((op a.1 • y.1) ⊗ₜ[R]
        (regToTensorEquiv D).symm (b.1 * regToTensorEquiv D x.1) : Y.M ⊗[R] (regΔ D).M) := by
  let K := evalK Y
  have hε : GradedTensorProduct.of R (oppAlgebra D).grading D.grading
      ((opposite R D).equiv.symm a.1 ⊗ₜ[R] b.1) ∈ (tensorAlgebra D D).grading (m₁ + m₂) :=
    tmul_mem_grading (oppAlgebra D) D m₁ m₂ _ _ (opp_symm_mem a.2) b.2
  have hz : (y.1 ⊗ₜ[R] x.1 : Y.M ⊗[R] (regΔ D).M) ∈
      (ofTensorRightModule (tensorAlgebra D D) D K).grading (p + q) :=
    dgExtTmul_mem Y (regΔ D) y.2 x.2
  have h1 := ofTensorModule_leftAction_apply (tensorAlgebra D D) D K ⟨_, hε⟩ ⟨_, hz⟩
  change leftActionTotal (tensorAlgebra D D) D (ofTensorRightModule (tensorAlgebra D D) D K)
    (ofTensorAction (tensorAlgebra D D) D K) _ (⟨_, hz⟩ : (ofTensorRightModule _ _ K).grading (p + q)).1 = _
  rw [h1]
  rw [GradedTensorProduct.includeLeft_apply]
  change ((m₁ + m₂) * (p + q)).negOnePow • dgExtAct Y (regΔ D)
    ((evalHom D).toAlgebraHom (GradedTensorProduct.of R _ _ (_ ⊗ₜ[R] (1 : D.A))))
    (y.1 ⊗ₜ[R] x.1) = _
  rw [evalHom_tmul]
  have hb1 : GradedTensorProduct.of R (oppAlgebra D).grading D.grading
      ((opposite R D).equiv.symm b.1 ⊗ₜ[R] (1 : D.A)) ∈ (tensorAlgebra D D).grading m₂ := by
    simpa [add_zero] using tmul_mem_grading (oppAlgebra D) D m₂ 0 _ _ (opp_symm_mem b.2)
      SetLike.GradedOne.one_mem
  rw [dgExtAct_tmul Y (regΔ D) a _ y.1 x, regToTensor_left_smul D b x]
  change ((m₁ + m₂) * (p + q)).negOnePow • ((m₁ * q).negOnePow : ℤ) •
      (op a.1 • y.1) ⊗ₜ[R] ((m₂ * q).negOnePow • (regToTensorEquiv D).symm (b.1 * regToTensorEquiv D x.1)) = _
  rw [Units.smul_def, Units.smul_def, ← Int.cast_smul_eq_zsmul R, TensorProduct.tmul_smul,
    Int.cast_smul_eq_zsmul, smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul,
    ← Int.negOnePow_add, ← Int.negOnePow_add]
  congr 2
  rw [Int.negOnePow_eq_iff]
  exact ⟨m₁ * q + m₂ * q, by ring⟩

/-- The right `D`-action on the evaluation bimodule: `(y ⊗ x) · c = y ⊗ (x c)`. -/
theorem evalBimodule_rightAct (Y : DifferentialGradedModule.{0, 0, 0} D) (c : D.A) (y : Y.M)
    {q : ℤ} (x : (regΔ D).grading q) :
    rightE Y c (y ⊗ₜ[R] x.1) =
      (y ⊗ₜ[R] (regToTensorEquiv D).symm (regToTensorEquiv D x.1 * c) : Y.M ⊗[R] (regΔ D).M) := by
  have h := ofTensorRightModule_restrictScalars_smul (evalHom D) (dgExtModule Y (regΔ D)) c
    (y ⊗ₜ[R] x.1)
  refine h.trans ?_
  have h1 : (1 : (oppAlgebra (tensorAlgebra D D)).A) =
      (opposite R (tensorAlgebra D D)).equiv.symm
        (GradedTensorProduct.of R (oppAlgebra D).grading D.grading
          ((opposite R D).equiv.symm 1 ⊗ₜ[R] 1)) := by
    rw [opp_symm_one]; exact (opp_symm_one _).symm
  rw [h1, evalHom_tmul, dgExtModule_rightMulLin_eq, opp_symm_one,
    dgExtAct_tmul Y (regΔ D) (⟨1, SetLike.GradedOne.one_mem⟩ : D.grading 0) _ y x,
    regToTensor_right_smul D c x.1]
  simp only [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul, op_one]
  rfl

end EvalBimodule

section EvalIso

variable {D : DifferentialGradedAlgebra.{0, 0} R} (Y : DifferentialGradedModule.{0, 0, 0} D)
  (K : DifferentialGradedModule.{0, 0, 0} (tensorAlgebra D D))

/-- The bimodule of a right `Dᵉ`-module. -/
abbrev bimOf : Bimodule D D := ofTensorModule D D K

theorem negOnePow_congr {a b : ℤ} (h : a = b) : a.negOnePow = b.negOnePow := by rw [h]

/-- Right multiplication as a bilinear map. -/
def rmulBil (M : DifferentialGradedModule.{0, 0, 0} D) : D.A →ₗ[R] M.M →ₗ[R] M.M where
  toFun x := rightMulLin M x
  map_add' x x' := LinearMap.ext fun m ↦ by
    change op (x + x') • m = op x • m + op x' • m
    rw [MulOpposite.op_add, add_smul]
  map_smul' r x := LinearMap.ext fun m ↦ by
    simp only [rightMulLin_apply, RingHom.id_apply, LinearMap.smul_apply, op_smul,
      M.isScalarTower.smul_assoc]

/-- The forward map on the degree-`s` part of `K`. -/
def fwdPiece (s : ℤ) : K.M →ₗ[R] (Y.M ⊗[R] (regΔ D).M) →ₗ[R] (tensorObj (bimOf K) Y).M :=
  TensorProduct.uncurry (RingHom.id R) Y.M (regΔ D).M (tensorObj (bimOf K) Y).M ∘ₗ
    ((((LinearMap.llcomp R (regΔ D).M (bimOf K).rightModule.M (tensorObj (bimOf K) Y).M) ∘ₗ
      ((tensorPure (bimOf K) Y).toLinearMap ∘ₗ koszulPower Y s)).compl₂
        (rmulBil (bimOf K).rightModule ∘ₗ (regToTensorEquiv D).toLinearMap).flip).flip)

theorem fwdPiece_tmul (s : ℤ) (k : K.M) (y : Y.M) (x : (regΔ D).M) :
    fwdPiece Y K s k (y ⊗ₜ[R] x) =
      (tensorPure (bimOf K) Y).toLinearMap (koszulPower Y s y)
        (rightMulLin (bimOf K).rightModule (regToTensorEquiv D x) k) := rfl

/-- The forward bilinear map `K × (Y ⊗ D) → Y ⊗_D K`, `k ⊗ (y ⊗ x) ↦ (-1)^{|k||y|} y ⊗ k x`. -/
def fwdLin : K.M →ₗ[R] (Y.M ⊗[R] (regΔ D).M) →ₗ[R] (tensorObj (bimOf K) Y).M :=
  (DirectSum.toModule R ℤ _ fun s ↦ fwdPiece Y K s ∘ₗ (K.grading s).subtype) ∘ₗ
    (DirectSum.decomposeLinearEquiv K.grading).toLinearMap

theorem fwdLin_of_mem {s : ℤ} {k : K.M} (hk : k ∈ K.grading s) (w : Y.M ⊗[R] (regΔ D).M) :
    fwdLin Y K k w = fwdPiece Y K s k w := by
  have : (DirectSum.decomposeLinearEquiv K.grading) k = DirectSum.lof R ℤ (fun i ↦ K.grading i) s ⟨k, hk⟩ := by
    rw [DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem K.grading hk]; rfl
  simp only [fwdLin, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, this, DirectSum.toModule_lof,
    Submodule.subtype_apply]

theorem fwdLin_tmul {s p : ℤ} {k : K.M} (hk : k ∈ K.grading s) (y : Y.grading p) (x : (regΔ D).M) :
    fwdLin Y K k ((y : Y.M) ⊗ₜ[R] x) =
      ((s * p).negOnePow : ℤ) • (tensorPure (bimOf K) Y).toLinearMap y
        (rightMulLin (bimOf K).rightModule (regToTensorEquiv D x) k) := by
  rw [fwdLin_of_mem Y K hk, fwdPiece_tmul, koszulPower_apply_coe, map_zsmul, LinearMap.smul_apply]

theorem fwdLin_tmul' {s p : ℤ} {k : K.M} (hk : k ∈ K.grading s) {y : Y.M} (hy : y ∈ Y.grading p)
    (x : (regΔ D).M) :
    fwdLin Y K k (y ⊗ₜ[R] x) =
      ((s * p).negOnePow : ℤ) • (tensorPure (bimOf K) Y).toLinearMap y
        (rightMulLin (bimOf K).rightModule (regToTensorEquiv D x) k) :=
  fwdLin_tmul Y K hk ⟨y, hy⟩ x

theorem zsmul_sign {M : Type*} [AddCommGroup M] {a b c : ℤ} (h : Even (a - (b + c))) (m : M) :
    (a.negOnePow : ℤ) • m = (b.negOnePow : ℤ) • (c.negOnePow : ℤ) • m := by
  rw [smul_smul, ← Units.val_mul, ← Int.negOnePow_add, (Int.negOnePow_eq_iff _ _).mpr h]

theorem zsmul_sign1 {M : Type*} [AddCommGroup M] {a b : ℤ} (h : Even (a - b)) (m : M) :
    (a.negOnePow : ℤ) • m = (b.negOnePow : ℤ) • m := by
  rw [(Int.negOnePow_eq_iff _ _).mpr h]

theorem fwdLin_mem (p q : ℤ) (k : K.grading p) (w : (evalBimodule Y).rightModule.grading q) :
    fwdLin Y K k (show Y.M ⊗[R] (regΔ D).M from w.1) ∈ (tensorObj (bimOf K) Y).grading (p + q) := by
  have hw : (w.1 : Y.M ⊗[R] (regΔ D).M) ∈ dgExtGrading Y (regΔ D) q := w.2
  refine Submodule.span_induction (p := fun z _ ↦ fwdLin Y K k z ∈ (tensorObj (bimOf K) Y).grading (p + q))
    ?_ (by simp) (fun u v _ _ hu hv ↦ by rw [map_add]; exact Submodule.add_mem _ hu hv)
    (fun c u _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hu) hw
  rintro _ ⟨q₁, q₂, y, x, hy, hx, hq, rfl⟩
  rw [fwdLin_tmul' Y K k.2 hy]
  refine Submodule.smul_of_tower_mem _ _ ?_
  have hkx : rightMulLin (bimOf K).rightModule (regToTensorEquiv D x) (k.1 : K.M) ∈
      (bimOf K).rightModule.grading (p + q₂) :=
    (bimOf K).rightModule.smul_mem p q₂ k.1 x k.2 hx
  have := (tensorPure (bimOf K) Y).map_grading q₁ (p + q₂) ⟨y, hy⟩ ⟨_, hkx⟩
  rwa [show q₁ + (p + q₂) = p + q by omega] at this

theorem fwdLin_d (p : ℤ) (k : K.grading p) (w : Y.M ⊗[R] (regΔ D).M) :
    (tensorObj (bimOf K) Y).d (fwdLin Y K k w) =
      fwdLin Y K (K.d k) w + (p.negOnePow : ℤ) • fwdLin Y K k (dgExtDifferential Y (regΔ D) w) := by
  induction w using TensorProduct.inductionOn with
  | add u v hu hv => simp only [map_add, smul_add, hu, hv]; abel
  | tmul y x =>
    induction y using DirectSum.Decomposition.inductionOn Y.grading with
    | zero => simp only [TensorProduct.zero_tmul, map_zero, smul_zero, add_zero]
    | add u v hu hv =>
      simp only [TensorProduct.add_tmul, map_add, smul_add, hu, hv]; abel
    | @homogeneous a y =>
      induction x using DirectSum.Decomposition.inductionOn (regΔ D).grading with
      | zero => simp only [TensorProduct.tmul_zero, map_zero, smul_zero, add_zero]
      | add u v hu hv =>
        simp only [TensorProduct.tmul_add, map_add, smul_add, hu, hv]; abel
      | @homogeneous b x =>
        have hdk := K.d_mem p k.1 k.2
        have hdy := Y.d_mem a y.1 y.2
        let P := (tensorPure (bimOf K) Y).toLinearMap
        let Nr := (bimOf K).rightModule
        let e := regToTensorEquiv D
        rw [fwdLin_tmul' Y K k.2 y.2, fwdLin_tmul' Y K hdk y.2,
          dgExtDifferential_tmul Y (regΔ D) a y x.1, map_add (fwdLin Y K k.1),
          map_zsmul (fwdLin Y K k.1), fwdLin_tmul' Y K k.2 hdy, fwdLin_tmul' Y K k.2 y.2,
          map_zsmul (tensorObj (bimOf K) Y).d, (tensorPure (bimOf K) Y).map_d a y,
          regToTensorEquiv_d]
        have hl : Nr.d (rightMulLin Nr (e x.1) k.1) =
            rightMulLin Nr (e x.1) (K.d k.1) + (p.negOnePow : ℤ) • rightMulLin Nr (D.d (e x.1)) k.1 :=
          Nr.leibniz p b k.1 (e x.1) k.2 x.2
        change _ • (P (Y.d y.1) (rightMulLin Nr (e x.1) k.1) +
          _ • P y.1 (Nr.d (rightMulLin Nr (e x.1) k.1))) = _
        rw [hl, map_add, map_zsmul]
        change _ = _ + _ • (_ • P (Y.d y.1) (rightMulLin Nr (e x.1) k.1) +
          _ • _ • P y.1 (rightMulLin Nr (D.d (e x.1)) k.1))
        change _ = (((p + 1) * a).negOnePow : ℤ) • P y.1 (rightMulLin Nr (e x.1) (K.d k.1)) + _
        simp only [smul_add, smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
        rw [zsmul_sign1 (a := (p + 1) * a) (b := p * a + a) ⟨0, by ring⟩,
          zsmul_sign1 (a := p + p * (a + 1)) (b := p * a) ⟨p, by ring⟩,
          zsmul_sign1 (a := p + (a + p * a)) (b := p * a + (a + p)) ⟨0, by ring⟩]
        abel

section KActions

/-- Shorthand for the pure tensor `a° ⊗ b` in `Dᵉ`. -/
abbrev envT (a b : D.A) : (tensorAlgebra D D).A :=
  GradedTensorProduct.of R (oppAlgebra D).grading D.grading ((opposite R D).equiv.symm a ⊗ₜ[R] b)

theorem envT_one_smul_envT (a : D.A) {j : ℤ} (b : D.grading j) (x : D.A) (k : K.M) :
    op (envT (D := D) 1 x) • op (envT a b.1) • k = op (envT a (b.1 * x)) • k := by
  rw [← mul_smul, ← op_mul]
  congr 2
  simp only [envT, opp_symm_one]
  exact GradedTensorProduct.tmul_coe_mul_one_tmul (oppAlgebra D).grading D.grading _ b x

theorem envT_smul_one_envT {r j : ℤ} (a : D.grading r) (c : D.grading j) (k : K.M) :
    op (envT (D := D) a.1 1) • op (envT 1 c.1) • k =
      ((j * r).negOnePow : ℤ) • op (envT a.1 c.1) • k := by
  rw [← mul_smul, ← op_mul]
  have h := GradedTensorProduct.tmul_coe_mul_coe_tmul (oppAlgebra D).grading D.grading
    (1 : (oppAlgebra D).A) c ⟨_, opp_symm_mem a.2⟩ (1 : D.A)
  rw [one_mul, mul_one] at h
  change op (GradedTensorProduct.of R _ _ ((opposite R D).equiv.symm 1 ⊗ₜ[R] c.1) *
    GradedTensorProduct.of R _ _ ((opposite R D).equiv.symm a.1 ⊗ₜ[R] 1)) • k = _
  rw [opp_symm_one]
  erw [h]
  rw [op_smul, smul_assoc]
  rfl

theorem bimOf_leftAction {r p : ℤ} (a : D.grading r) {m : K.M} (hm : m ∈ K.grading p) :
    leftActionTotal D D (bimOf K).rightModule (bimOf K).leftAction.val a.1 m =
      ((r * p).negOnePow : ℤ) • op (envT (D := D) a.1 1) • m := by
  have h := ofTensorModule_leftAction_apply D D K a ⟨m, hm⟩
  rw [GradedTensorProduct.includeLeft_apply] at h
  exact h

theorem bimOf_rightMul (c : D.A) (m : K.M) :
    rightMulLin (bimOf K).rightModule c m = op (envT (D := D) 1 c) • m := by
  rw [envT, opp_symm_one]; rfl

/-- Balance of the universal map, with the left action written out. -/
theorem tensorPure_balance' (N : Bimodule D D) {p q n : ℤ} {y : Y.M} (hy : y ∈ Y.grading p)
    {m : N.rightModule.M} (hm : m ∈ N.rightModule.grading q) (a : D.grading n) :
    (tensorPure N Y).toLinearMap (op a.1 • y) m =
      (tensorPure N Y).toLinearMap y (leftActionTotal D D N.rightModule N.leftAction.val a.1 m) := by
  have hb := (tensorPure N Y).balance p q n ⟨y, hy⟩ ⟨m, hm⟩ a
  rw [leftAction_val D D N n q a ⟨m, hm⟩] at hb
  exact hb

theorem envT_mem {r s : ℤ} {a b : D.A} (ha : a ∈ D.grading r) (hb : b ∈ D.grading s) :
    envT a b ∈ (tensorAlgebra D D).grading (r + s) :=
  tmul_mem_grading (oppAlgebra D) D r s _ _ (opp_symm_mem ha) hb

theorem fwd_balance_tmul {r s p t q : ℤ} (a : D.grading r) (b : D.grading s) {k : K.M}
    (hk : k ∈ K.grading p) (y : Y.grading t) (x : (regΔ D).grading q) :
    fwdLin Y K (op (envT a.1 b.1) • k) (y.1 ⊗ₜ[R] x.1) =
      fwdLin Y K k (leftE Y (envT a.1 b.1) (y.1 ⊗ₜ[R] x.1)) := by
  let e := regToTensorEquiv D
  let P := (tensorPure (bimOf K) Y).toLinearMap
  have hεk : op (envT a.1 b.1) • k ∈ K.grading (p + (r + s)) :=
    K.smul_mem p (r + s) k _ hk (envT_mem a.2 b.2)
  have hc : b.1 * e x.1 ∈ D.grading (s + q) := SetLike.GradedMul.mul_mem b.2 x.2
  have hya : op a.1 • y.1 ∈ Y.grading (t + r) := Y.smul_mem t r y.1 a.1 y.2 a.2
  have hck : op (envT (D := D) 1 (b.1 * e x.1)) • k ∈ K.grading (p + (s + q)) := by
    have := K.smul_mem p (0 + (s + q)) k _ hk (envT_mem SetLike.GradedOne.one_mem hc)
    rwa [zero_add] at this
  rw [fwdLin_tmul' Y K hεk y.2, evalBimodule_leftAction Y a b y x, map_zsmul (fwdLin Y K k),
    fwdLin_tmul' Y K hk hya, bimOf_rightMul, envT_one_smul_envT K a.1 b (e x.1) k,
    LinearEquiv.apply_symm_apply, bimOf_rightMul,
    tensorPure_balance' Y (bimOf K) y.2 hck a, bimOf_leftAction K a hck,
    envT_smul_one_envT K a ⟨_, hc⟩ k, map_zsmul (P y.1), map_zsmul (P y.1)]
  simp only [smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
  exact zsmul_sign1 ⟨-(p * r) - r * (s + q), by ring⟩ _

theorem fwd_balance (ε : (tensorAlgebra D D).A) (k : K.M) (w : Y.M ⊗[R] (regΔ D).M) :
    fwdLin Y K (op ε • k) w = fwdLin Y K k (leftE Y ε w) := by
  induction ε using dgaTensor_induction (oppAlgebra D) D with
  | hzero =>
    rw [MulOpposite.op_zero, zero_smul, map_zero, leftE_zero, LinearMap.zero_apply,
      LinearMap.zero_apply, map_zero]
  | hadd ε ε' h h' =>
    rw [MulOpposite.op_add, add_smul, map_add, LinearMap.add_apply, h, h', leftE_add,
      LinearMap.add_apply, map_add]
  | htmul m n c₁ c₂ =>
    have ha : (opposite R D).equiv c₁.1 ∈ D.grading m := ((opposite R D).mem_grading_iff m _).mp c₁.2
    have hc : c₁.1 = (opposite R D).equiv.symm ((opposite R D).equiv c₁.1) := by simp
    rw [hc]
    change fwdLin Y K (op (envT (⟨_, ha⟩ : D.grading m).1 c₂.1) • k) w =
      fwdLin Y K k (leftE Y (envT (⟨_, ha⟩ : D.grading m).1 c₂.1) w)
    induction k using DirectSum.Decomposition.inductionOn K.grading with
    | zero => simp only [smul_zero, map_zero, LinearMap.zero_apply]
    | add u v hu hv => simp only [smul_add, map_add, LinearMap.add_apply, hu, hv]
    | @homogeneous p k =>
      induction w using TensorProduct.inductionOn with
      | add u v hu hv => simp only [map_add, hu, hv]
      | tmul y x =>
        induction y using DirectSum.Decomposition.inductionOn Y.grading with
        | zero => simp only [TensorProduct.zero_tmul, map_zero]
        | add u v hu hv => simp only [TensorProduct.add_tmul, map_add, hu, hv]
        | @homogeneous t y =>
          induction x using DirectSum.Decomposition.inductionOn (regΔ D).grading with
          | zero => simp only [TensorProduct.tmul_zero, map_zero]
          | add u v hu hv => simp only [TensorProduct.tmul_add, map_add, hu, hv]
          | @homogeneous q x => exact fwd_balance_tmul Y K ⟨_, ha⟩ c₂ k.2 y x

theorem fwd_map_right (k : K.M) (w : Y.M ⊗[R] (regΔ D).M) (c : D.A) :
    fwdLin Y K k (rightE Y c w) =
      rightMulLin (tensorObj (bimOf K) Y) c (fwdLin Y K k w) := by
  induction k using DirectSum.Decomposition.inductionOn K.grading with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]
  | @homogeneous p k =>
    induction w using TensorProduct.inductionOn with
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul y x =>
      induction y using DirectSum.Decomposition.inductionOn Y.grading with
      | zero => simp only [TensorProduct.zero_tmul, map_zero]
      | add u v hu hv => simp only [TensorProduct.add_tmul, map_add, hu, hv]
      | @homogeneous t y =>
        induction x using DirectSum.Decomposition.inductionOn (regΔ D).grading with
        | zero => simp only [TensorProduct.tmul_zero, map_zero]
        | add u v hu hv => simp only [TensorProduct.tmul_add, map_add, hu, hv]
        | @homogeneous q x =>
          rw [evalBimodule_rightAct Y c y.1 x, fwdLin_tmul' Y K k.2 y.2, fwdLin_tmul' Y K k.2 y.2,
            map_zsmul, LinearEquiv.apply_symm_apply]
          congr 1
          rw [rightMulLin_apply (tensorObj (bimOf K) Y) c, ← (tensorPure (bimOf K) Y).map_right]
          congr 1
          rw [rightMulLin_apply, MulOpposite.op_mul, mul_smul]
          rfl

end KActions
/-- The forward balanced map. -/
def fwdBal : BalancedBilinearMap K (evalBimodule Y) (tensorObj (bimOf K) Y) where
  toLinearMap := fwdLin Y K
  map_grading p q x y := fwdLin_mem Y K p q x y
  map_d p x y := fwdLin_d Y K p x y
  balance p q n x y a := by
    rw [leftAction_val (tensorAlgebra D D) D (evalBimodule Y) n q a y]
    exact fwd_balance Y K a.1 x.1 y.1
  map_right x y b := fwd_map_right Y K x y b

/-- The forward map `K ⊗_{Dᵉ} (Y ⊠ D) → Y ⊗_D K`. -/
def fwdHom : tensorObj (evalBimodule Y) K ⟶ tensorObj (bimOf K) Y :=
  ((tensorDGFunctor (evalBimodule Y)).universal K _ (fwdBal Y K)).choose

theorem fwdHom_pure (k : K.M) (w : (evalBimodule Y).rightModule.M) :
    (fwdHom Y K).toFun ((tensorPure (evalBimodule Y) K).toLinearMap k w) = fwdLin Y K k w :=
  ((tensorDGFunctor (evalBimodule Y)).universal K _ (fwdBal Y K)).choose_spec.1 k w


/-- The unit of the regular bimodule. -/
abbrev oneΔ : (regΔ D).M := (regToTensorEquiv D).symm 1

theorem oneΔ_mem : oneΔ (D := D) ∈ (regΔ D).grading 0 :=
  regToTensorEquiv_symm_mem D SetLike.GradedOne.one_mem

/-- The universal map into `K ⊗_{Dᵉ} (Y ⊠ D)`, on the tensor carrier. -/
abbrev pureE : K.M →ₗ[R] Y.M ⊗[R] (regΔ D).M →ₗ[R] (tensorObj (evalBimodule Y) K).M :=
  (tensorPure (evalBimodule Y) K).toLinearMap

theorem pureE_balance {p q n : ℤ} {k : K.M} (hk : k ∈ K.grading p) {w : Y.M ⊗[R] (regΔ D).M}
    (hw : w ∈ dgExtGrading Y (regΔ D) q) (ε : (tensorAlgebra D D).grading n) :
    pureE Y K (op ε.1 • k) w = pureE Y K k (leftE Y ε.1 w) := by
  have hb := (tensorPure (evalBimodule Y) K).balance p q n ⟨k, hk⟩ ⟨w, hw⟩ ε
  rw [leftAction_val (tensorAlgebra D D) D (evalBimodule Y) n q ε ⟨w, hw⟩] at hb
  exact hb

/-- The backward map on the degree-`p` part of `Y`. -/
def bwdPiece (p : ℤ) : Y.M →ₗ[R] (bimOf K).rightModule.M →ₗ[R] (tensorObj (evalBimodule Y) K).M :=
  (pureE Y K ∘ₗ koszulPower K p).flip ∘ₗ (TensorProduct.mk R Y.M (regΔ D).M).flip oneΔ

/-- The backward bilinear map `Y × K → K ⊗_{Dᵉ} (Y ⊠ D)`, `(y, k) ↦ (-1)^{|y||k|} k ⊗ (y ⊗ 1)`. -/
def bwdLin : Y.M →ₗ[R] (bimOf K).rightModule.M →ₗ[R] (tensorObj (evalBimodule Y) K).M :=
  (DirectSum.toModule R ℤ _ fun p ↦ bwdPiece Y K p ∘ₗ (Y.grading p).subtype) ∘ₗ
    (DirectSum.decomposeLinearEquiv Y.grading).toLinearMap

theorem bwdLin_of_mem {p s : ℤ} {y : Y.M} (hy : y ∈ Y.grading p) {k : K.M} (hk : k ∈ K.grading s) :
    bwdLin Y K y k = ((p * s).negOnePow : ℤ) • pureE Y K k (y ⊗ₜ[R] oneΔ) := by
  have : (DirectSum.decomposeLinearEquiv Y.grading) y =
      DirectSum.lof R ℤ (fun i ↦ Y.grading i) p ⟨y, hy⟩ := by
    rw [DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem Y.grading hy]; rfl
  simp only [bwdLin, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, this, DirectSum.toModule_lof,
    Submodule.subtype_apply]
  change pureE Y K (koszulPower K p k) (y ⊗ₜ[R] oneΔ) = _
  rw [koszulPower_apply_coe K p s ⟨k, hk⟩, map_zsmul, LinearMap.smul_apply]

theorem bwdLin_mem (p q : ℤ) (y : Y.grading p) (k : (bimOf K).rightModule.grading q) :
    bwdLin Y K y k ∈ (tensorObj (evalBimodule Y) K).grading (p + q) := by
  rw [bwdLin_of_mem Y K y.2 k.2]
  refine Submodule.smul_of_tower_mem _ _ ?_
  have hw : (y.1 ⊗ₜ[R] oneΔ : Y.M ⊗[R] (regΔ D).M) ∈ (evalBimodule Y).rightModule.grading (p + 0) :=
    dgExtTmul_mem Y (regΔ D) y.2 oneΔ_mem
  have := (tensorPure (evalBimodule Y) K).map_grading q (p + 0) k ⟨_, hw⟩
  rwa [show q + (p + 0) = p + q by omega] at this

theorem dOneΔ : (regΔ D).d (oneΔ (D := D)) = 0 :=
  (regToTensorEquiv D).injective (by
    rw [regToTensorEquiv_d, LinearEquiv.apply_symm_apply, map_zero]; exact dga_d_one D)

theorem bwdLin_d (p : ℤ) (y : Y.grading p) (k : (bimOf K).rightModule.M) :
    (tensorObj (evalBimodule Y) K).d (bwdLin Y K y k) =
      bwdLin Y K (Y.d y) k + (p.negOnePow : ℤ) • bwdLin Y K y ((bimOf K).rightModule.d k) := by
  induction k using DirectSum.Decomposition.inductionOn K.grading with
  | zero => simp only [map_zero, smul_zero, add_zero]
  | add u v hu hv => simp only [map_add, smul_add, hu, hv]; abel
  | @homogeneous s k =>
    have hdk := K.d_mem s k.1 k.2
    have hdy := Y.d_mem p y.1 y.2
    rw [bwdLin_of_mem Y K y.2 k.2, bwdLin_of_mem Y K hdy k.2]
    change _ = _ + _ • bwdLin Y K y.1 (K.d k.1)
    have hd : (tensorObj (evalBimodule Y) K).d (pureE Y K k.1 (y.1 ⊗ₜ[R] oneΔ)) =
        pureE Y K (K.d k.1) (y.1 ⊗ₜ[R] oneΔ) +
          (s.negOnePow : ℤ) • pureE Y K k.1 (dgExtDifferential Y (regΔ D) (y.1 ⊗ₜ[R] oneΔ)) :=
      (tensorPure (evalBimodule Y) K).map_d s k _
    rw [bwdLin_of_mem Y K y.2 hdk, map_zsmul, hd]
    rw [dgExtDifferential_tmul Y (regΔ D) p y oneΔ, dOneΔ, TensorProduct.tmul_zero, smul_zero,
      add_zero]
    simp only [smul_add, smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
    rw [zsmul_sign1 (a := p + p * (s + 1)) (b := p * s) ⟨p, by ring⟩,
      zsmul_sign1 (a := (p + 1) * s) (b := p * s + s) ⟨0, by ring⟩]
    abel

theorem envT_oneΔ_leftE {t n : ℤ} (a : D.grading n) (c : D.grading t) {p : ℤ} (y : Y.grading p) :
    leftE Y (envT a.1 c.1) (y.1 ⊗ₜ[R] oneΔ) =
      (((n + t) * p).negOnePow : ℤ) • ((op a.1 • y.1) ⊗ₜ[R] (regToTensorEquiv D).symm c.1) := by
  rw [evalBimodule_leftAction Y a c y ⟨oneΔ, oneΔ_mem⟩]
  simp only [oneΔ, LinearEquiv.apply_symm_apply, mul_one]

theorem bwd_balance (p q n : ℤ) (y : Y.grading p) (k : (bimOf K).rightModule.grading q)
    (a : D.grading n) :
    bwdLin Y K (op a.1 • y.1) k =
      bwdLin Y K y (leftActionTotal D D (bimOf K).rightModule (bimOf K).leftAction.val a.1 k) := by
  have hya := Y.smul_mem p n y.1 a.1 y.2 a.2
  have hε : envT (D := D) a.1 1 ∈ (tensorAlgebra D D).grading n := by
    simpa using envT_mem (D := D) a.2 SetLike.GradedOne.one_mem
  have hak : op (envT (D := D) a.1 1) • (show K.M from k.1) ∈ K.grading (q + n) :=
    K.smul_mem q n k.1 _ k.2 hε
  have hw : (y.1 ⊗ₜ[R] oneΔ : Y.M ⊗[R] (regΔ D).M) ∈ dgExtGrading Y (regΔ D) (p + 0) :=
    dgExtTmul_mem Y (regΔ D) y.2 oneΔ_mem
  rw [bwdLin_of_mem Y K hya k.2, bimOf_leftAction K a k.2, map_zsmul, bwdLin_of_mem Y K y.2 hak,
    pureE_balance Y K k.2 hw ⟨_, hε⟩, envT_oneΔ_leftE Y a ⟨1, SetLike.GradedOne.one_mem⟩ y, map_zsmul]
  simp only [smul_smul, ← Units.val_mul, ← Int.negOnePow_add, oneΔ]
  exact zsmul_sign1 ⟨-(p * n), by ring⟩ _

theorem bwd_map_right (y : Y.M) (k : (bimOf K).rightModule.M) (c : D.A) :
    bwdLin Y K y (rightMulLin (bimOf K).rightModule c k) =
      rightMulLin (tensorObj (evalBimodule Y) K) c (bwdLin Y K y k) := by
  induction y using DirectSum.Decomposition.inductionOn Y.grading with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]
  | @homogeneous p y =>
    induction k using DirectSum.Decomposition.inductionOn K.grading with
    | zero => simp only [map_zero]
    | add u v hu hv => simp only [map_add, hu, hv]
    | @homogeneous s k =>
      induction c using DirectSum.Decomposition.inductionOn D.grading with
      | zero =>
        rw [show rightMulLin (bimOf K).rightModule 0 = 0 from map_zero (rmulBil _),
          show rightMulLin (tensorObj (evalBimodule Y) K) 0 = 0 from map_zero (rmulBil _)]
        simp only [map_zero, LinearMap.zero_apply]
      | add u v hu hv =>
        rw [show rightMulLin (bimOf K).rightModule (u + v) = rightMulLin _ u + rightMulLin _ v from
            map_add (rmulBil _) u v,
          show rightMulLin (tensorObj (evalBimodule Y) K) (u + v) = rightMulLin _ u + rightMulLin _ v
            from map_add (rmulBil _) u v]
        simp only [map_add, LinearMap.add_apply, hu, hv]
      | @homogeneous j c =>
        have hck : rightMulLin (bimOf K).rightModule c.1 k.1 ∈ K.grading (s + j) :=
          (bimOf K).rightModule.smul_mem s j k.1 c.1 k.2 c.2
        have hε : envT (D := D) 1 c.1 ∈ (tensorAlgebra D D).grading j := by
          simpa using envT_mem (D := D) SetLike.GradedOne.one_mem c.2
        have hw : (y.1 ⊗ₜ[R] oneΔ : Y.M ⊗[R] (regΔ D).M) ∈ dgExtGrading Y (regΔ D) (p + 0) :=
          dgExtTmul_mem Y (regΔ D) y.2 oneΔ_mem
        rw [bwdLin_of_mem Y K y.2 hck, bwdLin_of_mem Y K y.2 k.2, bimOf_rightMul,
          pureE_balance Y K k.2 hw ⟨_, hε⟩,
          envT_oneΔ_leftE Y ⟨1, SetLike.GradedOne.one_mem⟩ c y, map_zsmul, rightMulLin_apply]
        have hr : op c.1 • pureE Y K k.1 (y.1 ⊗ₜ[R] oneΔ) = pureE Y K k.1 (rightE Y c.1 (y.1 ⊗ₜ[R] oneΔ)) :=
          ((tensorPure (evalBimodule Y) K).map_right k.1 (y.1 ⊗ₜ[R] oneΔ) c.1).symm
        rw [smul_comm (op c.1), hr, evalBimodule_rightAct Y c.1 y.1 ⟨oneΔ, oneΔ_mem⟩]
        simp only [oneΔ, LinearEquiv.apply_symm_apply, one_mul, op_one, one_smul, smul_smul,
          ← Units.val_mul, ← Int.negOnePow_add]
        exact zsmul_sign1 ⟨p * j, by ring⟩ _

/-- The backward balanced map. -/
def bwdBal : BalancedBilinearMap Y (bimOf K) (tensorObj (evalBimodule Y) K) where
  toLinearMap := bwdLin Y K
  map_grading p q x y := bwdLin_mem Y K p q x y
  map_d p x y := bwdLin_d Y K p x y
  balance p q n x y a := by
    rw [leftAction_val D D (bimOf K) n q a y]
    exact bwd_balance Y K p q n x y a
  map_right x y b := bwd_map_right Y K x y b

/-- The backward map `Y ⊗_D K → K ⊗_{Dᵉ} (Y ⊠ D)`. -/
def bwdHom : tensorObj (bimOf K) Y ⟶ tensorObj (evalBimodule Y) K :=
  ((tensorDGFunctor (bimOf K)).universal Y _ (bwdBal Y K)).choose

theorem bwdHom_pure (y : Y.M) (k : (bimOf K).rightModule.M) :
    (bwdHom Y K).toFun ((tensorPure (bimOf K) Y).toLinearMap y k) = bwdLin Y K y k :=
  ((tensorDGFunctor (bimOf K)).universal Y _ (bwdBal Y K)).choose_spec.1 y k

theorem fwdHom_pureE (k : K.M) (w : Y.M ⊗[R] (regΔ D).M) :
    (fwdHom Y K).toFun (pureE Y K k w) = fwdLin Y K k w := fwdHom_pure Y K k w

theorem bwd_fwd_pure (k : K.M) (w : Y.M ⊗[R] (regΔ D).M) :
    (bwdHom Y K).toFun (fwdLin Y K k w) = pureE Y K k w := by
  induction k using DirectSum.Decomposition.inductionOn K.grading with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]
  | @homogeneous s k =>
    induction w using TensorProduct.inductionOn with
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul y x =>
      induction y using DirectSum.Decomposition.inductionOn Y.grading with
      | zero => simp only [TensorProduct.zero_tmul, map_zero]
      | add u v hu hv => simp only [TensorProduct.add_tmul, map_add, hu, hv]
      | @homogeneous t y =>
        induction x using DirectSum.Decomposition.inductionOn (regΔ D).grading with
        | zero => simp only [TensorProduct.tmul_zero, map_zero]
        | add u v hu hv => simp only [TensorProduct.tmul_add, map_add, hu, hv]
        | @homogeneous q x =>
          have hxk : rightMulLin (bimOf K).rightModule (regToTensorEquiv D x.1) k.1 ∈
              K.grading (s + q) :=
            (bimOf K).rightModule.smul_mem s q k.1 _ k.2 x.2
          have hx : regToTensorEquiv D x.1 ∈ D.grading q := (regToTensorEquiv_mem D).mp x.2
          have hε : envT (D := D) 1 (regToTensorEquiv D x.1) ∈ (tensorAlgebra D D).grading q := by
            simpa using envT_mem (D := D) SetLike.GradedOne.one_mem hx
          have hw : (y.1 ⊗ₜ[R] oneΔ : Y.M ⊗[R] (regΔ D).M) ∈ dgExtGrading Y (regΔ D) (t + 0) :=
            dgExtTmul_mem Y (regΔ D) y.2 oneΔ_mem
          rw [fwdLin_tmul' Y K k.2 y.2, map_zsmul, bwdHom_pure, bwdLin_of_mem Y K y.2 hxk,
            bimOf_rightMul, pureE_balance Y K k.2 hw ⟨_, hε⟩,
            envT_oneΔ_leftE Y ⟨1, SetLike.GradedOne.one_mem⟩ ⟨_, hx⟩ y, map_zsmul]
          simp only [op_one, one_smul, LinearEquiv.symm_apply_apply, smul_smul, ← Units.val_mul,
            ← Int.negOnePow_add]
          rw [zsmul_sign1 (b := 0) ⟨s * t + t * q, by ring⟩, Int.negOnePow_zero, Units.val_one,
            one_smul]

theorem fwd_bwd_pure (y : Y.M) (k : (bimOf K).rightModule.M) :
    (fwdHom Y K).toFun (bwdLin Y K y k) = (tensorPure (bimOf K) Y).toLinearMap y k := by
  induction y using DirectSum.Decomposition.inductionOn Y.grading with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]
  | @homogeneous p y =>
    induction k using DirectSum.Decomposition.inductionOn K.grading with
    | zero => simp only [map_zero]
    | add u v hu hv => simp only [map_add, hu, hv]
    | @homogeneous s k =>
      rw [bwdLin_of_mem Y K y.2 k.2, map_zsmul, fwdHom_pureE, fwdLin_tmul' Y K k.2 y.2, smul_smul,
        ← Units.val_mul, ← Int.negOnePow_add, zsmul_sign1 (b := 0) ⟨p * s, by ring⟩,
        Int.negOnePow_zero, Units.val_one, one_smul]
      simp only [oneΔ, LinearEquiv.apply_symm_apply, rightMulLin_apply, op_one, one_smul]

/-- **Tensor with the evaluation bimodule is evaluation**: `K ⊗_{Dᵉ} (Y ⊠ D) ≅ Y ⊗_D K`. -/
def evalTensorIso : tensorObj (evalBimodule Y) K ≅ tensorObj (bimOf K) Y where
  hom := fwdHom Y K
  inv := bwdHom Y K
  hom_inv_id := by
    have hun := ((tensorDGFunctor (evalBimodule Y)).universal K _ (tensorPure (evalBimodule Y) K)).choose_spec.2
    have h1 := hun (fwdHom Y K ≫ bwdHom Y K) fun k w ↦ by
      change (bwdHom Y K).toFun ((fwdHom Y K).toFun _) = _
      rw [fwdHom_pure]; exact bwd_fwd_pure Y K k w
    have h2 := hun (𝟙 (tensorObj (evalBimodule Y) K)) fun _ _ ↦ rfl
    exact h1.trans h2.symm
  inv_hom_id := by
    have hun := ((tensorDGFunctor (bimOf K)).universal Y _ (tensorPure (bimOf K) Y)).choose_spec.2
    have h1 := hun (bwdHom Y K ≫ fwdHom Y K) fun y k ↦ by
      change (fwdHom Y K).toFun ((bwdHom Y K).toFun _) = _
      rw [bwdHom_pure]; exact fwd_bwd_pure Y K y k
    have h2 := hun (𝟙 (tensorObj (bimOf K) Y)) fun _ _ ↦ rfl
    exact h1.trans h2.symm

end EvalIso

section Naturality

variable {D : DifferentialGradedAlgebra.{0, 0} R}
  (K : DifferentialGradedModule.{0, 0, 0} (tensorAlgebra D D))

/-- Functoriality of the evaluation bimodule. -/
def evalBimoduleMap {Y Y' : DifferentialGradedModule.{0, 0, 0} D} (f : Y ⟶ Y') :
    evalBimodule Y ⟶ evalBimodule Y' :=
  ofTensorHom (tensorAlgebra D D) D
    ((restrictScalarsFunctor (evalHom D)).map (dgExtMap f (𝟙 (regΔ D))))

theorem evalBimoduleMap_toFun {Y Y' : DifferentialGradedModule.{0, 0, 0} D} (f : Y ⟶ Y') :
    (evalBimoduleMap f).rightHom.toFun = TensorProduct.map f.toFun LinearMap.id := rfl

theorem evalBimoduleMap_id (Y : DifferentialGradedModule.{0, 0, 0} D) : evalBimoduleMap (𝟙 Y) = 𝟙 _ := by
  apply Bimodule.Hom.ext
  apply DifferentialGradedModule.Hom.ext
  change TensorProduct.map (LinearMap.id : Y.M →ₗ[R] Y.M) (LinearMap.id : (regΔ D).M →ₗ[R] _) =
    LinearMap.id
  exact TensorProduct.ext' fun _ _ ↦ rfl

theorem evalBimoduleMap_comp {Y Y' Y'' : DifferentialGradedModule.{0, 0, 0} D} (f : Y ⟶ Y')
    (g : Y' ⟶ Y'') : evalBimoduleMap (f ≫ g) = evalBimoduleMap f ≫ evalBimoduleMap g := by
  apply Bimodule.Hom.ext
  apply DifferentialGradedModule.Hom.ext
  change TensorProduct.map (g.toFun.comp f.toFun) (LinearMap.id : (regΔ D).M →ₗ[R] _) =
    (TensorProduct.map g.toFun LinearMap.id).comp (TensorProduct.map f.toFun LinearMap.id)
  exact TensorProduct.ext' fun _ _ ↦ rfl

theorem fwdLin_natural {Y Y' : DifferentialGradedModule.{0, 0, 0} D} (f : Y ⟶ Y') (k : K.M)
    (w : Y.M ⊗[R] (regΔ D).M) :
    fwdLin Y' K k (TensorProduct.map f.toFun LinearMap.id w) =
      (tensorModuleHom D D (bimOf K) f).toFun (fwdLin Y K k w) := by
  induction k using DirectSum.Decomposition.inductionOn K.grading with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]
  | @homogeneous s k =>
    induction w using TensorProduct.inductionOn with
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul y x =>
      induction y using DirectSum.Decomposition.inductionOn Y.grading with
      | zero => simp only [TensorProduct.zero_tmul, map_zero]
      | add u v hu hv => simp only [TensorProduct.add_tmul, map_add, hu, hv]
      | @homogeneous t y =>
        rw [TensorProduct.map_tmul, LinearMap.id_apply,
          fwdLin_tmul' Y' K k.2 (f.map_grading t y.1 y.2), fwdLin_tmul' Y K k.2 y.2, map_zsmul,
          tensorModuleHom_pure]

theorem fwdHom_natural {Y Y' : DifferentialGradedModule.{0, 0, 0} D} (f : Y ⟶ Y') :
    tensorHomOfBimoduleHom (evalBimoduleMap f) K ≫ fwdHom Y' K =
      fwdHom Y K ≫ tensorModuleHom D D (bimOf K) f := by
  refine tensorObj_hom_ext' (evalBimodule Y) K _ _ fun k w ↦ ?_
  change (fwdHom Y' K).toFun ((tensorHomOfBimoduleHom (evalBimoduleMap f) K).toFun _) =
    (tensorModuleHom D D (bimOf K) f).toFun ((fwdHom Y K).toFun _)
  rw [tensorHomOfBimoduleHom_pure]
  erw [fwdHom_pure, fwdHom_pure]
  exact fwdLin_natural K f k w

end Naturality

section Derived

variable {D : DifferentialGradedAlgebra.{0, 0} R} (Y : DifferentialGradedModule.{0, 0, 0} D)

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

open CategoryTheory.Limits

/-- The derived tensor with the evaluation bimodule at a K-projective module is the plain tensor
product in the module variable. -/
def evalDerivedIso {K : DifferentialGradedModule.{0, 0, 0} (tensorAlgebra D D)}
    (hK : (acyclic' (tensorAlgebra D D)).leftOrthogonal ((toHomotopyCategory _).obj K)) :
    (derivedTensorFunctor (evalBimodule Y)).obj ((toDerivedCategory' _).obj K) ≅
      (toDerivedCategory' D).obj (tensorObj (bimOf K) Y) :=
  haveI : IsIso ((derivedTensorFunctorCounit (evalBimodule Y)).app ((toHomotopyCategory _).obj K)) :=
    isIso_derivedTensorFunctorCounit_app_of_leftOrthogonal (evalBimodule Y) _ hK
  asIso ((derivedTensorFunctorCounit (evalBimodule Y)).app ((toHomotopyCategory _).obj K)) ≪≫
    (quasiIsomorphisms' D).Q.mapIso ((tensorCompFunctor_quotient (evalBimodule Y)).symm.app K) ≪≫
    (toDerivedCategory' D).mapIso (evalTensorIso Y K)

/-- **Returning transfer.** If the derived tensor with `Y ⊠ D` kills every shift of the tests,
then K-projective bimodules with isomorphic localizations give isomorphic tensor products
`Y ⊗_D -`. -/
theorem nonempty_tensor_iso_of_localize_iso {ι : Type}
    (T : ι → derivedCategory' (tensorAlgebra D D)) [∀ i, IsCompactObject.{0} (T i)]
    (hY : ∀ i (n : ℤ), IsZero ((derivedTensorFunctor (evalBimodule Y)).obj ((T i)⟦n⟧)))
    {K₁ K₂ : DifferentialGradedModule.{0, 0, 0} (tensorAlgebra D D)}
    (h₁ : (acyclic' (tensorAlgebra D D)).leftOrthogonal ((toHomotopyCategory _).obj K₁))
    (h₂ : (acyclic' (tensorAlgebra D D)).leftOrthogonal ((toHomotopyCategory _).obj K₂))
    (e : (IntegralARC.WindowLift.localize T).obj ((toDerivedCategory' _).obj K₁) ≅
      (IntegralARC.WindowLift.localize T).obj ((toDerivedCategory' _).obj K₂)) :
    Nonempty ((toDerivedCategory' D).obj (tensorObj (bimOf K₁) Y) ≅
      (toDerivedCategory' D).obj (tensorObj (bimOf K₂) Y)) := by
  let adj := DifferentialGraded.Bimodule.derivedTensorFunctor_adj_derivedHomFunctor (evalBimodule Y)
  have hR : ∀ W, IntegralARC.WindowLift.localObjects T ((derivedHomData (tensorAlgebra D D) D (evalBimodule Y).rightModule
      (evalBimodule Y).leftAction).functor.obj W) := by
    intro W
    refine (IntegralARC.WindowLift.localObjects_iff T _).mpr fun i n f ↦ ?_
    apply (adj.homEquiv _ _).symm.injective
    exact (hY i n).eq_of_src _ _
  exact ⟨(evalDerivedIso Y h₁).symm ≪≫ IntegralARC.WindowLift.isoOfLocalizeIso adj hR e ≪≫
    evalDerivedIso Y h₂⟩

end Derived

end IntegralARC.Kernel
