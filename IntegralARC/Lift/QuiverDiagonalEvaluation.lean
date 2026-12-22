module

public import IntegralARC.Lift.QuiverDiagonalGenerators

/-! # Evaluating a map on a tensor with an enveloping-algebra coefficient -/

@[expose] public noncomputable section

namespace IntegralARC.Lift

open TauCeti MulOpposite
open scoped TensorProduct

variable {R A : Type} [CommRing R] [Ring A] [Algebra R A]
  {X Y : Type} [AddCommGroup X] [Module R X] [Module Aᵐᵒᵖ X] [IsScalarTower R Aᵐᵒᵖ X]
  [AddCommGroup Y] [Module R Y] [Module Aᵐᵒᵖ Y] [IsScalarTower R Aᵐᵒᵖ Y]

local notation "E" => A ⊗[R] Aᵐᵒᵖ

private def envelopeEvalBilinear (f : X →ₗ[R] Y) : A →ₗ[R] Aᵐᵒᵖ →ₗ[R] X →ₗ[R] Y where
  toFun a :=
    { toFun b := (DistribSMul.toLinearMap R Y b).comp (f.comp (DistribSMul.toLinearMap R X (op a)))
      map_add' b c := by ext x; exact add_smul b c _
      map_smul' r b := by ext x; exact smul_assoc r b _ }
  map_add' a c := by
    ext b x
    change b • f (op (a + c) • x) = b • f (op a • x) + b • f (op c • x)
    rw [op_add, add_smul, map_add, smul_add]
  map_smul' r a := by
    ext b x
    change b • f (op (r • a) • x) = r • (b • f (op a • x))
    rw [op_smul, smul_assoc, map_smul, smul_comm]

/-- The balanced use of the two coefficient actions on a rectangular map. -/
@[no_expose] def envelopeEval (f : X →ₗ[R] Y) : E →ₗ[R] X →ₗ[R] Y :=
  TensorProduct.lift (envelopeEvalBilinear f)

@[simp] theorem envelopeEval_tmul (f : X →ₗ[R] Y) (a : A) (b : Aᵐᵒᵖ) (x : X) :
    envelopeEval f (a ⊗ₜ[R] b) x = b • f (op a • x) :=
  congrArg (fun g : X →ₗ[R] Y ↦ g x) (TensorProduct.lift.tmul (f' := envelopeEvalBilinear f) a b)

theorem envelopeEval_left (f : X →ₗ[R] Y) (a : A) (u : E) (x : X) :
    envelopeEval f ((a ⊗ₜ[R] 1) * u) x = envelopeEval f u (op a • x) := by
  induction u using TensorProduct.inductionOn with
  | tmul a' b =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, envelopeEval_tmul, envelopeEval_tmul, op_mul, mul_smul]
  | add u v hu hv =>
    simp only [mul_add, map_add, LinearMap.add_apply, hu, hv]

theorem envelopeEval_right (f : X →ₗ[R] Y) (b : Aᵐᵒᵖ) (u : E) (x : X) :
    envelopeEval f ((1 ⊗ₜ[R] b) * u) x = b • envelopeEval f u x := by
  induction u using TensorProduct.inductionOn with
  | tmul a b' =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, envelopeEval_tmul, envelopeEval_tmul, mul_smul]
  | add u v hu hv =>
    simp only [mul_add, map_add, LinearMap.add_apply, hu, hv, smul_add]

section BalancedEvaluation

open BalancedTensorProduct

variable {P : Type} [AddCommGroup P] [Module R P] [Module A P] [Module Aᵐᵒᵖ P]
  [IsScalarTower R Aᵐᵒᵖ P] [SMulCommClass A Aᵐᵒᵖ P]

/-- The right-linear map obtained by evaluating a family of linear maps on
a balanced tensor. -/
@[no_expose] def balancedEval (F : P →ₗ[R] X →ₗ[R] Y)
    (hleft : ∀ (a : A) (p : P) (x : X), F (a • p) x = F p (op a • x)) :
    BalancedTensorProduct R A X P →ₗ[R] Y :=
  lift F.flip (fun a x p ↦ (hleft a p x).symm)

omit [Algebra R A] [IsScalarTower R Aᵐᵒᵖ X] [Module Aᵐᵒᵖ Y] [IsScalarTower R Aᵐᵒᵖ Y]
  [Module Aᵐᵒᵖ P] [IsScalarTower R Aᵐᵒᵖ P] [SMulCommClass A Aᵐᵒᵖ P] in
@[simp] theorem balancedEval_tmul (F : P →ₗ[R] X →ₗ[R] Y)
    (hleft : ∀ (a : A) (p : P) (x : X), F (a • p) x = F p (op a • x))
    (x : X) (p : P) :
    balancedEval F hleft (tmul R A x p) = F p x :=
  lift_tmul _ _ x p

omit [IsScalarTower R Aᵐᵒᵖ X] [IsScalarTower R Aᵐᵒᵖ Y] in
theorem balancedEval_smul (F : P →ₗ[R] X →ₗ[R] Y)
    (hleft : ∀ (a : A) (p : P) (x : X), F (a • p) x = F p (op a • x))
    (hright : ∀ (b : Aᵐᵒᵖ) (p : P) (x : X), F (b • p) x = b • F p x)
    (b : Aᵐᵒᵖ) (t : BalancedTensorProduct R A X P) :
    balancedEval F hleft ((rightModule (k := R) (A := A) (M := X) (N := P) Aᵐᵒᵖ).smul b t) =
      b • balancedEval F hleft t :=
  lift_smul_right Aᵐᵒᵖ F.flip (fun a x p ↦ (hleft a p x).symm)
    (fun c x p ↦ hright c p x) b t

/-- Extend a coefficient map along a bimodule map to the envelope. -/
@[no_expose] def balancedEnvelopeEval (f : X →ₗ[R] Y) (incl : P →ₗ[R] E)
    (hleft : ∀ (a : A) (p : P), incl (a • p) = (a ⊗ₜ[R] 1) * incl p) :
    BalancedTensorProduct R A X P →ₗ[R] Y :=
  balancedEval ((envelopeEval f).comp incl) (by
    intro a p x
    change envelopeEval f (incl (a • p)) x = _
    rw [hleft, envelopeEval_left]
    rfl)

omit [Module Aᵐᵒᵖ P] [IsScalarTower R Aᵐᵒᵖ P] [SMulCommClass A Aᵐᵒᵖ P] in
theorem balancedEnvelopeEval_tmul (f : X →ₗ[R] Y) (incl : P →ₗ[R] E)
    (hleft : ∀ (a : A) (p : P), incl (a • p) = (a ⊗ₜ[R] 1) * incl p) (x : X) (p : P) :
    balancedEnvelopeEval f incl hleft (tmul R A x p) = envelopeEval f (incl p) x :=
  balancedEval_tmul _ _ x p

theorem balancedEnvelopeEval_smul (f : X →ₗ[R] Y) (incl : P →ₗ[R] E)
    (hleft : ∀ (a : A) (p : P), incl (a • p) = (a ⊗ₜ[R] 1) * incl p)
    (hright : ∀ (b : Aᵐᵒᵖ) (p : P), incl (b • p) = (1 ⊗ₜ[R] b) * incl p)
    (b : Aᵐᵒᵖ) (t : BalancedTensorProduct R A X P) :
    balancedEnvelopeEval f incl hleft ((rightModule (k := R) (A := A) (M := X) (N := P) Aᵐᵒᵖ).smul b t) =
      b • balancedEnvelopeEval f incl hleft t := by
  apply balancedEval_smul
  intro c p x
  change envelopeEval f (incl (c • p)) x = _
  rw [hright, envelopeEval_right]
  rfl

end BalancedEvaluation

end IntegralARC.Lift

namespace IntegralARC.Lift.QuiverDGData

open TauCeti TauCeti.PathAlgebra MulOpposite DGBimoduleCat BalancedTensorProduct
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false

variable {R : Type} [CommRing R] {n : ℕ} [Quiver (Fin n)]
  (D : QuiverDGData R (n := n))

local notation "A" => pathAlgebra R (Fin n)
local notation "E" => A ⊗[R] Aᵐᵒᵖ

variable {S : Type} [Ring S] [Algebra R S] {g : ℤ → Submodule R S} [GradedAlgebra g]
  {d : S →ₗ[R] S} {hS : IsDGAlgebra g d}
  (X : DGBimoduleCat.{0,0,0,0} hS D.pathIsDG)
  {Y : Type} [AddCommGroup Y] [Module R Y] [Module (pathAlgebra R (Fin n))ᵐᵒᵖ Y]
  [IsScalarTower R (pathAlgebra R (Fin n))ᵐᵒᵖ Y]

private abbrev vertexIntoEnvelope : D.diagonalVertex →ₗ[R] E :=
  (vertexTensorBimodule R (Fin n)).subtype.restrictScalars R

private theorem vertexIntoEnvelope_left (a : A) (v : D.diagonalVertex) :
    D.vertexIntoEnvelope (a • v) = (a ⊗ₜ[R] (1 : Aᵐᵒᵖ)) * D.vertexIntoEnvelope v := rfl

private theorem vertexIntoEnvelope_right (b : Aᵐᵒᵖ) (v : D.diagonalVertex) :
    D.vertexIntoEnvelope (D.diagonalVertex.moduleOp.smul b v) =
      ((1 : A) ⊗ₜ[R] b) * D.vertexIntoEnvelope v := rfl

/-- Extend a rectangular map from the sum of the vertex tensors. -/
@[no_expose] def extendTensorVertex (f : X →ₗ[R] Y) : tensorObj X D.diagonalVertex →ₗ[R] Y :=
  balancedEnvelopeEval f D.vertexIntoEnvelope D.vertexIntoEnvelope_left

theorem extendTensorVertex_tmul (f : X →ₗ[R] Y) (x : X) (v : D.diagonalVertex) :
    D.extendTensorVertex X f (tmul R A x v) =
      envelopeEval f (show E from (show vertexTensorBimodule R (Fin n) from v).val) x :=
  balancedEnvelopeEval_tmul f D.vertexIntoEnvelope D.vertexIntoEnvelope_left x v

theorem extendTensorVertex_right (f : X →ₗ[R] Y) (b : Aᵐᵒᵖ) (v : tensorObj X D.diagonalVertex) :
    D.extendTensorVertex X f (D.tensorRightAction X D.diagonalVertex b v) =
      b • D.extendTensorVertex X f v :=
  balancedEnvelopeEval_smul f D.vertexIntoEnvelope D.vertexIntoEnvelope_left
    D.vertexIntoEnvelope_right b v

theorem extendTensorVertex_generator (f : X →ₗ[R] Y) (x : X) :
    D.extendTensorVertex X f (tmul R A x
      (spanSingletonGenerator (vertexTensorIdempotent R (Fin n)) : D.diagonalVertex)) =
      ∑ i : Fin n, op (vertexIdempotent R i) • f (op (vertexIdempotent R i) • x) := by
  unfold extendTensorVertex
  rw [balancedEnvelopeEval_tmul]
  change envelopeEval f
    ((spanSingletonGenerator (vertexTensorIdempotent R (Fin n)) : vertexTensorBimodule R (Fin n)) : E)
    x = _
  rw [coe_spanSingletonGenerator, vertexTensorIdempotent_def, map_sum, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact envelopeEval_tmul f _ _ x

/-- If a rectangular map intertwines the vertex projectors, the extension
evaluates back to the given map on the generator. -/
theorem extendTensorVertex_generator_of_intertwines (f : X →ₗ[R] Y)
    (hf : ∀ (i : Fin n) x, op (vertexIdempotent R i) • f x = f (op (vertexIdempotent R i) • x))
    (x : X) :
    D.extendTensorVertex X f (tmul R A x
      (spanSingletonGenerator (vertexTensorIdempotent R (Fin n)) : D.diagonalVertex)) = f x := by
  rw [D.extendTensorVertex_generator]
  simp only [hf, smul_smul, ← op_mul, vertexIdempotent_mul_self, ← map_sum, ← Finset.sum_smul]
  have h := map_sum (opLinearEquiv R : A ≃ₗ[R] Aᵐᵒᵖ) (vertexIdempotent R) Finset.univ
  change op (∑ i : Fin n, vertexIdempotent R i) = ∑ i : Fin n, op (vertexIdempotent R i) at h
  rw [← h, ← one_def, op_one, one_smul]

variable [∀ i j : Fin n, DecidableEq (i ⟶ j)]

local notation "B" => (Σ i j : Fin n, i ⟶ j)

private abbrev arrowSummand (b : B) : Ideal E :=
  Ideal.span {arrowTensorIdempotent R (Fin n) b}

private def arrowFamilyEval (f : B → X →ₗ[R] Y) : D.diagonalArrow →ₗ[R] X →ₗ[R] Y :=
  DirectSum.toModule R B _ (fun b ↦ (envelopeEval (f b)).comp
    ((arrowSummand b).subtype.restrictScalars R))

private theorem arrowFamilyEval_of (f : B → X →ₗ[R] Y) (b : B) (u : arrowSummand b) :
    D.arrowFamilyEval X f (DirectSum.of (fun j ↦ ↥(arrowSummand j)) b u) = envelopeEval (f b) u.val := by
  unfold arrowFamilyEval
  exact DirectSum.toModule_lof R
    (φ := fun b ↦ (envelopeEval (f b)).comp ((arrowSummand b).subtype.restrictScalars R)) b u

private theorem arrowFamilyEval_left (f : B → X →ₗ[R] Y)
    (a : A) (p : D.diagonalArrow) (x : X) :
    D.arrowFamilyEval X f (D.diagonalArrow.moduleLeft.smul a p) x =
      D.arrowFamilyEval X f p (op a • x) := by
  change arrowTensorBimodule R (Fin n) at p
  change D.arrowFamilyEval X f ((a ⊗ₜ[R] (1 : Aᵐᵒᵖ)) • p) x = _
  induction p using DirectSum.induction_on with
  | zero => simp
  | add p q hp hq =>
    simp only [smul_add, map_add, LinearMap.add_apply, hp, hq]
  | of b u =>
    rw [← DirectSum.of_smul E, D.arrowFamilyEval_of, D.arrowFamilyEval_of]
    exact envelopeEval_left (f b) a u.val x

private theorem arrowFamilyEval_right (f : B → X →ₗ[R] Y)
    (a : Aᵐᵒᵖ) (p : D.diagonalArrow) (x : X) :
    D.arrowFamilyEval X f (D.diagonalArrow.moduleOp.smul a p) x =
      a • D.arrowFamilyEval X f p x := by
  change arrowTensorBimodule R (Fin n) at p
  change D.arrowFamilyEval X f (((1 : A) ⊗ₜ[R] a) • p) x = _
  induction p using DirectSum.induction_on with
  | zero => simp
  | add p q hp hq =>
    simp only [smul_add, map_add, LinearMap.add_apply, hp, hq]
  | of b u =>
    rw [← DirectSum.of_smul E, D.arrowFamilyEval_of, D.arrowFamilyEval_of]
    exact envelopeEval_right (f b) a u.val x

/-- Extend a family of rectangular maps from the universal derivatives of the arrows. -/
@[no_expose] def extendTensorArrow (f : B → X →ₗ[R] Y) : tensorObj X D.diagonalArrow →ₗ[R] Y :=
  balancedEval (D.arrowFamilyEval X f) (D.arrowFamilyEval_left X f)

theorem extendTensorArrow_tmul_of (f : B → X →ₗ[R] Y) (x : X) (b : B)
    (u : (Ideal.span {arrowTensorIdempotent R (Fin n) b} : Ideal E)) :
    D.extendTensorArrow X f (tmul R A x (show D.diagonalArrow from
      DirectSum.of (fun j ↦ ↥(Ideal.span {arrowTensorIdempotent R (Fin n) j} : Ideal E)) b u)) = envelopeEval (f b) u.val x := by
  unfold extendTensorArrow
  rw [balancedEval_tmul]
  exact LinearMap.congr_fun (D.arrowFamilyEval_of X f b u) x

theorem extendTensorArrow_right (f : B → X →ₗ[R] Y) (b : Aᵐᵒᵖ) (v : tensorObj X D.diagonalArrow) :
    D.extendTensorArrow X f (D.tensorRightAction X D.diagonalArrow b v) =
      b • D.extendTensorArrow X f v :=
  balancedEval_smul (D.arrowFamilyEval X f) (D.arrowFamilyEval_left X f)
    (D.arrowFamilyEval_right X f) b v

theorem extendTensorArrow_generator (f : B → X →ₗ[R] Y) {i j : Fin n} (b : i ⟶ j) (x : X) :
    D.extendTensorArrow X f (tmul R A x
      (arrowTensorDerivation R (Fin n) (ofArrow b) : D.diagonalArrow)) =
      op (vertexIdempotent R i) • f ⟨i, j, b⟩ (op (vertexIdempotent R j) • x) := by
  unfold extendTensorArrow
  rw [balancedEval_tmul]
  change D.arrowFamilyEval X f (arrowTensorDerivation R (Fin n) (ofArrow b)) x = _
  rw [arrowTensorDerivation_ofArrow, DirectSum.lof_eq_of, D.arrowFamilyEval_of,
    coe_spanSingletonGenerator, arrowTensorIdempotent_def, envelopeEval_tmul]

end IntegralARC.Lift.QuiverDGData
