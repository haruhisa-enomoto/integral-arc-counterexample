/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Kernel.TwistedPairKernel

/-! # Forward-direction pair kernels for finite twisted complexes

Provides the forward-direction counterpart of `IntegralARC.Kernel.pairKernel_of_twisted_equiv`,
swapping `I` and `F` in `pairKernel_of_graph` so that `I = TwistEnd.bimodule data (ρ.comp ψ)` and
`F = regular φ`:
1. `regularDualBasis`: the one-element `Lift.GradedDualBasis` for `regular φ`.
2. `leftIdemCut`: the right DG `Tᵒᵖ`-module `M e = { x ∈ M | x · e = x }` cut out of a
   `(T, S)`-bimodule `M` by a closed degree-zero idempotent `e ∈ S`, with inclusion and
   splitting projection.
3. `pairKernel_of_twisted_equiv_fwd`: reduces `PairKernel` for the forward graph
   `columnGraph (TwistEnd.bimodule data (ρ.comp ψ)) (regular φ)` to the left-corner local compact
   image condition at `M · φ(e_k)`, proving the right-corner condition automatically from
   `localCompactImage_restrict_twistCol`.
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated ObjectProperty
open DifferentialGraded DifferentialGradedModule DifferentialGradedAlgebra
  DifferentialGraded.Bimodule MulOpposite IntegralARC.Lift IntegralARC.WindowLift

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

variable {R : Type} [CommRing R]

private def dgIsoOfInvFwd {A : DifferentialGradedAlgebra.{0, 0} R}
    {X Y : DifferentialGradedModule.{0, 0, 0} A} (f : X ⟶ Y) (g : Y.M →ₗ[R] X.M)
    (hfg : ∀ x, g (f.toFun x) = x) (hgf : ∀ y, f.toFun (g y) = y)
    (hgr : ∀ n y, y ∈ Y.grading n → g y ∈ X.grading n) : X ≅ Y :=
  { hom := f
    inv :=
      { toFun := g
        map_smul := fun y a ↦ by
          have h := f.map_smul (g y) a
          rw [hgf] at h
          rw [← hfg (op a • g y), h]
        map_grading := hgr
        map_d := LinearMap.ext fun y ↦ by
          change g (Y.d y) = X.d (g y)
          have hd := LinearMap.congr_fun f.map_d (g y)
          simp only [LinearMap.comp_apply, hgf] at hd
          rw [← hfg (X.d (g y)), hd] }
    hom_inv_id := DifferentialGradedModule.Hom.ext (LinearMap.ext hfg)
    inv_hom_id := DifferentialGradedModule.Hom.ext (LinearMap.ext hgf) }

section RegularDualBasis

/-- The canonical one-element graded dual basis of the regular bimodule `regular φ`. -/
def regularDualBasis {A S : DifferentialGradedAlgebra.{0, 0} R} (φ : A.Hom S) :
    Lift.GradedDualBasis (regular φ) where
  m := 1
  sh _ := 0
  δ _ := (1 : S.A)
  δ_mem _ := by
    rw [neg_zero]
    exact SetLike.one_mem_graded S.grading
  φ _ := ⟨LinearMap.id, fun i x hx ↦ by rwa [add_zero], fun _ _ ↦ rfl⟩
  recon t := by
    rw [Finset.sum_eq_single (0 : Fin 1) (fun i _ hi ↦ (hi (Fin.eq_zero i)).elim) (by simp)]
    let t' : S.A := t
    change t' = (1 : S.A) * t'
    exact (one_mul t').symm

/-- Canonical strict isomorphism of right DG `B`-modules
`(columnGraph I (regular φ)).rightModule ≅ restrictScalars φ I.rightModule`. -/
private def columnGraphRegularRightIso {A S : DifferentialGradedAlgebra.{0, 0} R}
    (I : Bimodule A S) (φ : A.Hom S) :
    (columnGraph I (regular φ)).rightModule ≅ restrictScalars φ I.rightModule :=
  (regularDualBasis φ).evalIso I.rightModule ≪≫ homModuleRegularIso φ I.rightModule

private lemma columnGraphRegularRightIso_hom_pure {A S : DifferentialGradedAlgebra.{0, 0} R}
    (I : Bimodule A S) (φ : A.Hom S) {q p : ℤ}
    (y : I.rightModule.grading q) (f : (homDualModule (regular φ)).grading p) :
    (columnGraphRegularRightIso I φ).hom.toFun
        ((tensorPure (homDualBimodule (regular φ)) I.rightModule).toLinearMap y.1 f.1) =
      op ((((homDualPresentation (regular φ)).homogeneousEquiv p f).val (1 : S.A) : S.A)) • y.1 := by
  change (homModuleRegularIso φ I.rightModule).hom.toFun
      (((regularDualBasis φ).evalIso I.rightModule).hom.toFun
        ((tensorPure (homDualBimodule (regular φ)) I.rightModule).toLinearMap y.1 f.1)) = _
  rw [GradedDualBasis.evalIso_hom]
  change (homModuleRegularIso φ I.rightModule).hom.toFun
      ((DifferentialGraded.Bimodule.evalHom (regular φ) I.rightModule).toFun
        ((tensorPure (homDualBimodule (regular φ)) I.rightModule).toLinearMap y.1 f.1)) = _
  rw [evalHom_pure (regular φ) I.rightModule y.1 f.1,
    evalTotal_apply (regular φ) I.rightModule q p y f]
  have h := homModuleRegularIso_hom_apply φ I.rightModule (q + p)
    (((regularHomPresentation φ I.rightModule).homogeneousEquiv (q + p)).symm
      (evalPair (regular φ) y f))
  refine h.symm.trans ?_
  erw [LinearEquiv.apply_symm_apply]
  rfl

private lemma columnGraphRegularRightIso_hom_lact {A S : DifferentialGradedAlgebra.{0, 0} R}
    (I : Bimodule A S) (φ : A.Hom S) (a : A.A)
    (z : (columnGraph I (regular φ)).rightModule.M) :
    (columnGraphRegularRightIso I φ).hom.toFun (lact (columnGraph I (regular φ)) a z) =
      lact I a ((columnGraphRegularRightIso I φ).hom.toFun z) := by
  induction a using DirectSum.Decomposition.inductionOn A.grading with
  | zero =>
    simp only [lact, map_zero, LinearMap.zero_apply]
  | add a₁ a₂ h₁ h₂ =>
    simp only [lact, map_add, LinearMap.add_apply] at h₁ h₂ ⊢
    exact congrArg₂ (· + ·) h₁ h₂
  | @homogeneous n a =>
    let lhs : (tensorObj (homDualBimodule (regular φ)) I.rightModule).M →ₗ[R]
        (restrictScalars φ I.rightModule).M :=
      (columnGraphRegularRightIso I φ).hom.toFun ∘ₗ lact (columnGraph I (regular φ)) a.1
    let rhs : (tensorObj (homDualBimodule (regular φ)) I.rightModule).M →ₗ[R]
        (restrictScalars φ I.rightModule).M :=
      { toFun := fun w ↦ lact I a.1 ((columnGraphRegularRightIso I φ).hom.toFun w)
        map_add' := fun w₁ w₂ ↦ by erw [map_add, map_add]
        map_smul' := fun r w ↦ by erw [map_smul, map_smul]; rfl }
    suffices lhs = rhs from LinearMap.congr_fun this z
    refine tensorObj_linearMap_ext (homDualBimodule (regular φ)) I.rightModule _ _ fun y f ↦ ?_
    let pureM := (tensorPure (homDualBimodule (regular φ)) I.rightModule).toLinearMap
    induction y using DirectSum.Decomposition.inductionOn I.rightModule.grading with
    | zero =>
      change lhs (pureM 0 f) = rhs (pureM 0 f)
      rw [map_zero, LinearMap.zero_apply, map_zero, map_zero]
    | add y₁ y₂ h₁ h₂ =>
      change lhs (pureM (y₁ + y₂) f) = rhs (pureM (y₁ + y₂) f)
      rw [map_add, LinearMap.add_apply, map_add, map_add]
      exact congrArg₂ (· + ·) h₁ h₂
    | @homogeneous q y =>
      induction f using DirectSum.Decomposition.inductionOn (homDualBimodule (regular φ)).rightModule.grading with
      | zero =>
        change lhs (pureM y.1 0) = rhs (pureM y.1 0)
        rw [map_zero, map_zero, map_zero]
      | add f₁ f₂ h₁ h₂ =>
        change lhs (pureM y.1 (f₁ + f₂)) = rhs (pureM y.1 (f₁ + f₂))
        rw [map_add, map_add, map_add]
        exact congrArg₂ (· + ·) h₁ h₂
      | @homogeneous p f =>
        change (columnGraphRegularRightIso I φ).hom.toFun
            (leftActionTotal A A (columnGraph I (regular φ)).rightModule
              (columnGraph I (regular φ)).leftAction.val a.1
              ((tensorPure (homDualBimodule (regular φ)) I.rightModule).toLinearMap y.1 f.1)) =
          lact I a.1 ((columnGraphRegularRightIso I φ).hom.toFun
            ((tensorPure (homDualBimodule (regular φ)) I.rightModule).toLinearMap y.1 f.1))
        let f' : (homDualModule (regular φ)).grading p := f
        rw [compTensor_leftActionTotal_tensorPure I (homDualBimodule (regular φ)) a y.1 f'.1,
          columnGraphRegularRightIso_hom_pure I φ y f']
        have hy_mem : leftActionTotal A S I.rightModule I.leftAction.val a.1 y.1 ∈
            I.rightModule.grading (q + n) := by
          rw [leftActionTotal_apply A S I.rightModule I.leftAction.val n a,
            DifferentialGradedModule.totalizeCochain_apply]
          exact ((I.leftAction.val.action n a).v q (q + n) rfl y).2
        rw [columnGraphRegularRightIso_hom_pure I φ ⟨_, hy_mem⟩ f']
        have hs_mem : ((((homDualPresentation (regular φ)).homogeneousEquiv p f').val (1 : S.A) : S.A)) ∈
            S.grading (0 + p) :=
          ((homDualPresentation (regular φ)).homogeneousEquiv p f').property.1 0 (1 : S.A)
            (SetLike.one_mem_graded S.grading)
        exact (DifferentialGraded.leftActionTotal_commutes A S I.rightModule I.leftAction.val
          I.leftAction.property a ⟨_, hs_mem⟩ y.1).symm

end RegularDualBasis

section LeftIdemCut

variable {T S : DifferentialGradedAlgebra.{0, 0} R} (M : Bimodule T S)
  (e : S.A) (he0 : e ∈ S.grading 0) (hei : e * e = e) (hed : S.d e = 0)

/-- The underlying `R`-submodule `{ x ∈ M | x · e = x }` of `leftIdemCut`. -/
def leftIdemCutCarrier : Submodule R M.rightModule.M where
  carrier := { x | op e • x = x }
  zero_mem' := smul_zero _
  add_mem' {x y} hx hy := by
    change op e • (x + y) = x + y
    rw [smul_add, hx, hy]
  smul_mem' r x hx := by
    change op e • (r • x) = r • x
    rw [smul_comm, hx]

include he0 in
lemma leftIdemCut_smul_e_comm (a : (oppAlgebra T).A) (x : M.rightModule.M) :
    op e • tensorActionApply T S M
        (GradedTensorProduct.includeLeft (oppAlgebra T).grading S.grading a) x =
      tensorActionApply T S M
        (GradedTensorProduct.includeLeft (oppAlgebra T).grading S.grading a) (op e • x) := by
  induction a using DirectSum.Decomposition.inductionOn (oppAlgebra T).grading with
  | zero =>
    rw [map_zero, tensorActionApply_zero, tensorActionApply_zero, smul_zero]
  | add a₁ a₂ h₁ h₂ =>
    rw [map_add, tensorActionApply_add, tensorActionApply_add, smul_add, h₁, h₂]
  | @homogeneous n a =>
    induction x using DirectSum.Decomposition.inductionOn M.rightModule.grading with
    | zero =>
      rw [smul_zero, tensorActionApply_zero_right, smul_zero]
    | add x₁ x₂ h₁ h₂ =>
      rw [tensorActionApply_add_right, smul_add, smul_add, tensorActionApply_add_right, h₁, h₂]
    | @homogeneous p x =>
      have hxe : op e • x.1 ∈ M.rightModule.grading (p + 0) :=
        M.rightModule.smul_mem p 0 x.1 e x.2 he0
      rw [tensorActionApply_includeLeft T S M a x,
        tensorActionApply_includeLeft T S M a ⟨op e • x.1, hxe⟩,
        show (n * (p + 0)).negOnePow = (n * p).negOnePow by rw [add_zero],
        Units.smul_def, Units.smul_def, smul_comm]
      congr 1
      exact (DifferentialGraded.leftActionTotal_commutes T S M.rightModule M.leftAction.val
        M.leftAction.property ⟨(rev T).symm a.1, ((opposite R T).mem_grading_iff n a.1).mp a.2⟩
        ⟨e, he0⟩ x.1).symm

include he0 hed in
lemma leftIdemCut_d_comm (x : M.rightModule.M) :
    op e • M.rightModule.d x = M.rightModule.d (op e • x) := by
  induction x using DirectSum.Decomposition.inductionOn M.rightModule.grading with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => rw [smul_add, map_add, map_add, smul_add, h₁, h₂]
  | @homogeneous p x =>
    rw [M.rightModule.leibniz p 0 x.1 e x.2 he0, hed, MulOpposite.op_zero, zero_smul, smul_zero,
      add_zero]

/-- The grading on `leftIdemCutCarrier`. -/
def leftIdemCutGrading (n : ℤ) : Submodule R (leftIdemCutCarrier M e) :=
  (M.rightModule.grading n).comap (leftIdemCutCarrier M e).subtype

include he0 hei in
/-- The degree-`n` projection followed by right multiplication by `e`. -/
def leftIdemCutPiece (n : ℤ) : M.rightModule.grading n →+ leftIdemCutGrading M e n where
  toFun y := ⟨⟨op e • y.1, by
    change op e • (op e • y.1) = op e • y.1
    rw [smul_smul, ← op_mul, hei]⟩, by
    change op e • y.1 ∈ M.rightModule.grading n
    have h := M.rightModule.smul_mem n 0 y.1 e y.2 he0
    rwa [add_zero] at h⟩
  map_zero' := Subtype.ext (Subtype.ext (smul_zero _))
  map_add' _ _ := Subtype.ext (Subtype.ext (smul_add _ _ _))

include he0 hei in
lemma coe_map_leftIdemCutPiece (d : DirectSum ℤ fun n ↦ M.rightModule.grading n) :
    (DirectSum.coeAddMonoidHom (leftIdemCutGrading M e)
      (DirectSum.map (leftIdemCutPiece M e he0 hei) d) : leftIdemCutCarrier M e).1 =
      op e • DirectSum.coeAddMonoidHom M.rightModule.grading d := by
  induction d using DirectSum.induction_on with
  | zero => simp
  | of n y => simp [leftIdemCutPiece]
  | add d₁ d₂ h₁ h₂ => rw [map_add, map_add, Submodule.coe_add, h₁, h₂, map_add, smul_add]

/-- **The right DG `Tᵒᵖ`-module `M e = { x ∈ M | x · e = x }`** cut out of a `(T, S)`-bimodule `M`
by a closed degree-zero idempotent `e ∈ S`. -/
def leftIdemCut : DifferentialGradedModule.{0, 0, 0} (oppAlgebra T) :=
  let MT := restrictScalars (tensorInclLeft (oppAlgebra T) S) (toTensorModule T S M)
  let act := MT.rmodule
  let rmod : Module (oppAlgebra T).Aᵐᵒᵖ (leftIdemCutCarrier M e) :=
    { smul := fun b x ↦ ⟨act.smul b x.1, by
        change op e • tensorActionApply T S M
          (GradedTensorProduct.includeLeft (oppAlgebra T).grading S.grading b.unop) x.1 = _
        rw [leftIdemCut_smul_e_comm M e he0 b.unop x.1, x.2]; rfl⟩
      one_smul := fun x ↦ Subtype.ext (act.one_smul x.1)
      mul_smul := fun b₁ b₂ x ↦ Subtype.ext (act.mul_smul b₁ b₂ x.1)
      smul_zero := fun b ↦ Subtype.ext (act.smul_zero b)
      smul_add := fun b x y ↦ Subtype.ext (act.smul_add b x.1 y.1)
      add_smul := fun b₁ b₂ x ↦ Subtype.ext (act.add_smul b₁ b₂ x.1)
      zero_smul := fun x ↦ Subtype.ext (act.zero_smul x.1) }
  letI : Module (oppAlgebra T).Aᵐᵒᵖ (leftIdemCutCarrier M e) := rmod
  { M := leftIdemCutCarrier M e
    rmodule := rmod
    isScalarTower := ⟨fun r b x ↦ Subtype.ext (MT.isScalarTower.smul_assoc r b x.1)⟩
    grading := leftIdemCutGrading M e
    decomposition :=
      { decompose' := fun x ↦
          DirectSum.map (leftIdemCutPiece M e he0 hei) (DirectSum.decompose M.rightModule.grading x.1)
        left_inv := fun x ↦ Subtype.ext (by
          rw [coe_map_leftIdemCutPiece M e he0 hei]
          have hL : DirectSum.coeAddMonoidHom M.rightModule.grading
              (DirectSum.decompose M.rightModule.grading x.1) = x.1 :=
            DirectSum.Decomposition.left_inv x.1
          rw [hL, x.2])
        right_inv := fun d ↦ by
          induction d using DirectSum.induction_on with
          | zero =>
            change DirectSum.map _ (DirectSum.decompose M.rightModule.grading (0 : M.rightModule.M)) = 0
            simp
          | add d₁ d₂ h₁ h₂ =>
            change DirectSum.map _ (DirectSum.decompose M.rightModule.grading
              (DirectSum.coeAddMonoidHom (leftIdemCutGrading M e) (d₁ + d₂)).1) = d₁ + d₂
            rw [map_add, Submodule.coe_add, DirectSum.decompose_add, map_add]
            exact congrArg₂ (· + ·) h₁ h₂
          | of n y =>
            change DirectSum.map _ (DirectSum.decompose M.rightModule.grading
              (DirectSum.coeAddMonoidHom (leftIdemCutGrading M e) (DirectSum.of _ n y)).1) = _
            rw [DirectSum.coeAddMonoidHom_of]
            have hy : DirectSum.decompose M.rightModule.grading y.1.1 =
                DirectSum.of (fun m : ℤ ↦ M.rightModule.grading m) n ⟨y.1.1, y.2⟩ :=
              DirectSum.decompose_of_mem M.rightModule.grading y.2
            rw [hy, DirectSum.map_of]
            congr 1; exact Subtype.ext (Subtype.ext y.1.2) }
    smul_mem := fun n m x a hx ha ↦ MT.smul_mem n m x.1 a hx ha
    d :=
      { toFun := fun x ↦ ⟨M.rightModule.d x.1, by
          change op e • M.rightModule.d x.1 = M.rightModule.d x.1
          rw [leftIdemCut_d_comm M e he0 hed x.1, x.2]⟩
        map_add' := fun x y ↦ Subtype.ext (map_add M.rightModule.d x.1 y.1)
        map_smul' := fun r x ↦ Subtype.ext (map_smul M.rightModule.d r x.1) }
    d_comp_d := LinearMap.ext fun x ↦ Subtype.ext (LinearMap.congr_fun M.rightModule.d_comp_d x.1)
    d_mem := fun n x hx ↦ M.rightModule.d_mem n x.1 hx
    leibniz := fun n m x a hx ha ↦ Subtype.ext (MT.leibniz n m x.1 a hx ha) }

/-- Canonical inclusion of `leftIdemCut M e` into `M` viewed as a right DG `Tᵒᵖ`-module. -/
def leftIdemCutIncl :
    leftIdemCut M e he0 hei hed ⟶
      restrictScalars (tensorInclLeft (oppAlgebra T) S) (toTensorModule T S M) where
  toFun := (leftIdemCutCarrier M e).subtype
  map_smul _ _ := rfl
  map_grading _ _ hx := hx
  map_d := rfl

/-- Canonical splitting projection from `M` viewed as a right DG `Tᵒᵖ`-module onto
`leftIdemCut M e`. -/
def leftIdemCutProj :
    restrictScalars (tensorInclLeft (oppAlgebra T) S) (toTensorModule T S M) ⟶
      leftIdemCut M e he0 hei hed where
  toFun :=
    { toFun := fun x ↦
        let x' : M.rightModule.M := x
        ⟨op e • x', by
          change op e • (op e • x') = op e • x'
          rw [smul_smul, ← op_mul, hei]⟩
      map_add' := fun x y ↦ Subtype.ext (by
        let x' : M.rightModule.M := x; let y' : M.rightModule.M := y
        exact smul_add (op e) x' y')
      map_smul' := fun r x ↦ Subtype.ext (by
        let x' : M.rightModule.M := x
        exact smul_comm (op e) r x') }
  map_smul x a := Subtype.ext (leftIdemCut_smul_e_comm M e he0 a x)
  map_grading n x hx := by
    let x' : M.rightModule.M := x
    change op e • x' ∈ M.rightModule.grading n
    have h := M.rightModule.smul_mem n 0 x' e hx he0
    rwa [add_zero] at h
  map_d := LinearMap.ext fun x ↦ Subtype.ext (leftIdemCut_d_comm M e he0 hed x)

theorem leftIdemCut_incl_comp_proj :
    leftIdemCutIncl M e he0 hei hed ≫ leftIdemCutProj M e he0 hei hed = 𝟙 _ :=
  DifferentialGradedModule.Hom.ext (LinearMap.ext fun x ↦ Subtype.ext x.2)

end LeftIdemCut

section CornerIsos

private lemma twistEnd_delta_eq_zero_of_ne_v_fwd
    (B : FiniteDirectedDGA R) {S : DifferentialGradedAlgebra.{0, 0} R}
    {α : Type} [Fintype α] [DecidableEq α] (data : TwistCol.Data S α)
    (η : B.toDGA.Hom (TwistEnd.dga data)) (v : α → Fin B.numVertices)
    (hv : ∀ k j i, TwistEnd.val data (η.toAlgebraHom (B.idem k)) j i =
      if j = i ∧ v j = k then data.f j else 0)
    {j i : α} (hne : v j ≠ v i) : data.δ j i = 0 := by
  have hd := congrArg (fun M : TwistEnd.Mat data ↦ TwistEnd.val data M j i)
    (show TwistEnd.dLin data (η.toAlgebraHom (B.idem (v i))) =
      η.toAlgebraHom (B.toDGA.d (B.idem (v i))) from (η.map_d _).symm)
  rw [TwistEnd.val_dLin_homog data (η.map_grading 0 _ (B.idem_deg0 _)),
    Int.negOnePow_zero, Units.val_one, one_smul, hv (v i) j i,
    ite_eq_right (by rintro ⟨rfl, _⟩; exact hne rfl), map_zero, smul_zero, add_zero] at hd
  have h1 : ∑ l, data.δ j l * TwistEnd.val data (η.toAlgebraHom (B.idem (v i))) l i = data.δ j i := by
    rw [Finset.sum_eq_single i (fun l _ hl ↦ by
          rw [hv, ite_eq_right (by rintro ⟨h, _⟩; exact hl h), mul_zero]) (by simp),
      hv, ite_eq_left ⟨rfl, rfl⟩, data.δ_right]
  have h2 : ∑ l, TwistEnd.val data (η.toAlgebraHom (B.idem (v i))) j l * data.δ l i = 0 :=
    Finset.sum_eq_zero fun l _ ↦ by
      rw [hv, ite_eq_right (by rintro ⟨_, h⟩; exact hne h), zero_mul]
  rw [h1, h2, sub_zero, B.idem_d, map_zero] at hd; exact hd

set_option backward.isDefEq.respectTransparency false in
private lemma rightCorner_iso_subData (B : FiniteDirectedDGA R)
    {S : DifferentialGradedAlgebra.{0, 0} R} (φ : B.toDGA.Hom S)
    {α : Type} [Fintype α] [DecidableEq α] (data : TwistCol.Data S α)
    (η : B.toDGA.Hom (TwistEnd.dga data)) (v : α → Fin B.numVertices)
    (hv : ∀ k j i, TwistEnd.val data (η.toAlgebraHom (B.idem k)) j i =
      if j = i ∧ v j = k then data.f j else 0)
    (j : Fin B.numVertices) :
    let I := TwistEnd.bimodule data η
    let G := columnGraph I (regular φ)
    let E := ((FiniteDirectedDGA'.directedIdems B.oppFD).tensorLeft B.toDGA).vertexIdem j
    let Dj : TwistCol.Data S { i : α // v i = j.rev } :=
      TwistCol.subData data (fun i ↦ v i = j.rev) (fun a b ha hb ↦
        twistEnd_delta_eq_zero_of_ne_v_fwd B data η v hv (by rw [ha]; exact Ne.symm hb))
    Nonempty (restrictScalars (tensorInclRight B.oppFD.toDGA B.toDGA)
        (E.corner (toTensorModule B.toDGA B.toDGA G)) ≅
      restrictScalars φ (TwistCol.module Dj)) := by
  intro I G E Dj
  let ν : G.rightModule ≅ restrictScalars φ I.rightModule := columnGraphRegularRightIso I φ
  have hν_inv_hom : ∀ y, ν.hom.toFun (ν.inv.toFun y) = y := fun y ↦
    LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun ν.inv_hom_id) y
  have hν_inj : Function.Injective ν.hom.toFun := fun a b h ↦ by
    have hi : ∀ x, ν.inv.toFun (ν.hom.toFun x) = x := fun x ↦
      LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun ν.hom_inv_id) x
    rw [← hi a, ← hi b, h]
  have hE_f : ∀ x : G.rightModule.M,
      E.p (toTensorModule B.toDGA B.toDGA G) x = lact G (B.idem j.rev) x := fun x ↦ by
    rw [CornerIdem.p_apply, DirectedIdems.vertexIdem_f]
    induction x using DirectSum.Decomposition.inductionOn G.rightModule.grading with
    | zero =>
      change tensorActionApply B.toDGA B.toDGA G _ 0 = lact G _ 0
      rw [tensorActionApply_zero_right, map_zero]
    | add _ _ h₁ h₂ =>
      change tensorActionApply B.toDGA B.toDGA G _ (_ + _) = lact G _ (_ + _)
      rw [tensorActionApply_add_right, map_add]; exact congrArg₂ (· + ·) h₁ h₂
    | @homogeneous p x =>
      change tensorActionApply B.toDGA B.toDGA G
        (GradedTensorProduct.includeLeft (oppAlgebra B.toDGA).grading B.toDGA.grading
          (rev B.toDGA (B.idem j.rev))) x.1 = _
      rw [tensorActionApply_includeLeft B.toDGA B.toDGA G
        ⟨rev B.toDGA (B.idem j.rev), (rev_mem B.toDGA _ _).mpr (B.idem_deg0 j.rev)⟩ x]
      simp [rev]
  have hlact_idem : ∀ (y : (TwistCol.module data).M) (a : α),
      TwistCol.ent data (lact I (B.idem j.rev) y) a =
        if v a = j.rev then TwistCol.ent data y a else 0 := fun y a ↦ by
    induction y using DirectSum.Decomposition.inductionOn I.rightModule.grading with
    | zero => rw [map_zero]; change 0 = if v a = j.rev then 0 else 0; split_ifs <;> rfl
    | add y₁ y₂ h₁ h₂ =>
      let z₁ : (TwistCol.module data).M := y₁
      let z₂ : (TwistCol.module data).M := y₂
      have hma : lact I (B.idem j.rev) (y₁ + y₂) = lact I (B.idem j.rev) y₁ + lact I (B.idem j.rev) y₂ :=
        map_add _ _ _
      change TwistCol.ent data (show (TwistCol.module data).M from lact I (B.idem j.rev) (y₁ + y₂)) a =
        if v a = j.rev then TwistCol.ent data (z₁ + z₂) a else 0
      rw [hma]
      change TwistCol.ent data ((show (TwistCol.module data).M from lact I (B.idem j.rev) y₁) +
        (show (TwistCol.module data).M from lact I (B.idem j.rev) y₂)) a = _
      rw [TwistCol.ent_add, TwistCol.ent_add, Pi.add_apply, Pi.add_apply]
      change TwistCol.ent data (show (TwistCol.module data).M from lact I (B.idem j.rev) z₁) a +
        TwistCol.ent data (show (TwistCol.module data).M from lact I (B.idem j.rev) z₂) a = _
      rw [h₁, h₂]; split_ifs
      · rfl
      · exact add_zero 0
    | @homogeneous p y =>
      have hl : (show I.rightModule.M from lact I (B.idem j.rev) y.1) =
          TwistEnd.mulVec data (η.toAlgebraHom (B.idem j.rev)) y.1 := by
        change leftActionTotal B.toDGA S I.rightModule I.leftAction.val (B.idem j.rev) y.1 = _
        rw [leftActionTotal_apply B.toDGA S I.rightModule I.leftAction.val 0
              ⟨B.idem j.rev, B.idem_deg0 j.rev⟩,
            DifferentialGradedModule.totalizeCochain_apply]
        change ((show I.rightModule.grading (p + 0) from
            (I.leftAction.val.action 0 ⟨B.idem j.rev, B.idem_deg0 j.rev⟩).v p (p + 0) rfl y).1) = _
        dsimp only [I, TwistEnd.bimodule]; rw [bimoduleOfAction_action]; rfl
      change TwistCol.ent data (show (TwistCol.module data).M from lact I (B.idem j.rev) y.1) a = _
      rw [hl]
      change ∑ l, TwistEnd.val data (η.toAlgebraHom (B.idem j.rev)) a l * TwistCol.ent data y.1 l = _
      rw [Finset.sum_eq_single a (fun l _ hl' ↦ by
            rw [hv, ite_eq_right (fun h ↦ hl' h.1.symm), zero_mul]) (by simp), hv]
      by_cases hva : v a = j.rev
      · rw [ite_eq_left ⟨rfl, hva⟩, ite_eq_left hva, TwistCol.f_ent]
      · rw [ite_eq_right (fun h ↦ hva h.2), ite_eq_right hva, zero_mul]
  let C := restrictScalars (tensorInclRight B.oppFD.toDGA B.toDGA)
    (E.corner (toTensorModule B.toDGA B.toDGA G))
  let RMod := restrictScalars φ (TwistCol.module Dj)
  let fwd : C ⟶ RMod :=
    { toFun :=
        { toFun := fun x ↦ (⟨fun i ↦ TwistCol.ent data (ν.hom.toFun (E.val _ x)) i.1,
            fun i ↦ TwistCol.f_ent data _ i.1⟩ : TwistCol.sub Dj)
          map_add' := fun x₁ x₂ ↦ TwistCol.ent_ext Dj (funext fun i ↦ by
            have h1 : E.val _ (x₁ + x₂) = E.val _ x₁ + E.val _ x₂ := E.val_add _ x₁ x₂
            have h2 : ν.hom.toFun (E.val _ (x₁ + x₂)) =
                ν.hom.toFun (E.val _ x₁) + ν.hom.toFun (E.val _ x₂) := by
              rw [h1, map_add]
            change TwistCol.ent data (show (TwistCol.module data).M from ν.hom.toFun (E.val _ (x₁ + x₂))) i.1 = _
            rw [h2]; rfl)
          map_smul' := fun c x ↦ TwistCol.ent_ext Dj (funext fun i ↦ by
            change TwistCol.ent data (ν.hom.toFun (c • E.val _ x)) i.1 =
              c • TwistCol.ent data (ν.hom.toFun (E.val _ x)) i.1
            simp only [map_smul]; rfl) }
      map_smul := fun x b ↦ TwistCol.ent_ext Dj (funext fun i ↦ by
        change TwistCol.ent data (ν.hom.toFun (E.p (toTensorModule B.toDGA B.toDGA G)
          (tensorActionApply B.toDGA B.toDGA G
            (GradedTensorProduct.includeRight (oppAlgebra B.toDGA).grading B.toDGA.grading b)
            (E.val _ x)))) i.1 =
          TwistCol.ent data (ν.hom.toFun (E.val _ x)) i.1 * φ.toAlgebraHom b
        rw [tensorActionApply_includeRight, hE_f,
          columnGraphRegularRightIso_hom_lact I φ (B.idem j.rev),
          hlact_idem, ite_eq_left i.2]
        exact congrArg (fun z ↦ TwistCol.ent data z i.1) (ν.hom.map_smul (E.val _ x) b))
      map_grading := fun n _ hx i ↦ (ν.hom.map_grading n _ hx) i.1
      map_d := LinearMap.ext fun x ↦ TwistCol.ent_ext Dj (funext fun i ↦ by
        change TwistCol.ent data (ν.hom.toFun (G.rightModule.d (E.val _ x))) i.1 =
          ∑ l : { l // v l = j.rev }, data.δ i.1 l.1 *
              TwistCol.ent data (ν.hom.toFun (E.val _ x)) l.1 +
            TwistCol.sgn Dj i • S.d _
        have hd : ν.hom.toFun (G.rightModule.d (E.val _ x)) =
            (TwistCol.module data).d (ν.hom.toFun (E.val _ x)) := LinearMap.congr_fun ν.hom.map_d _
        rw [hd, TwistCol.ent_d]
        congr 1; symm
        refine (Finset.sum_subtype (Finset.univ.filter fun l : α ↦ v l = j.rev)
          (p := fun l ↦ v l = j.rev) (fun _ ↦ by simp)
          (fun l ↦ data.δ i.1 l * TwistCol.ent data _ l)).symm.trans ?_
        refine Finset.sum_subset (Finset.filter_subset _ _) fun l _ hl ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
        rw [twistEnd_delta_eq_zero_of_ne_v_fwd B data η v hv (by rw [i.2]; exact Ne.symm hl), zero_mul]) }
  let liftY (y : (TwistCol.module Dj).M) : (TwistCol.module data).M :=
    (⟨fun i ↦ if h : v i = j.rev then TwistCol.ent Dj y ⟨i, h⟩ else 0, fun i ↦ by
      dsimp only; split_ifs with h; exact TwistCol.f_ent Dj y ⟨i, h⟩; exact mul_zero _⟩ :
      TwistCol.sub data)
  let bwdLin : RMod.M →ₗ[R] C.M :=
    { toFun := fun y ↦ ⟨ν.inv.toFun (liftY y), by
        change E.p (toTensorModule B.toDGA B.toDGA G) (ν.inv.toFun (liftY y)) = _
        rw [hE_f]; apply hν_inj
        rw [columnGraphRegularRightIso_hom_lact I φ (B.idem j.rev), hν_inv_hom]
        refine TwistCol.ent_ext data (funext fun i ↦ ?_)
        rw [hlact_idem]
        change (if v i = j.rev then if h : v i = j.rev then _ else 0 else 0) =
          if h : v i = j.rev then _ else 0
        split_ifs <;> rfl⟩
      map_add' := fun y₁ y₂ ↦ Subtype.ext (by
        have h : liftY (y₁ + y₂) = liftY y₁ + liftY y₂ := TwistCol.ent_ext data (funext fun i ↦ by
          change (if h : v i = j.rev then TwistCol.ent Dj y₁ ⟨i, h⟩ + TwistCol.ent Dj y₂ ⟨i, h⟩ else 0) =
            (if h : v i = j.rev then TwistCol.ent Dj y₁ ⟨i, h⟩ else 0) +
              (if h : v i = j.rev then TwistCol.ent Dj y₂ ⟨i, h⟩ else 0)
          split_ifs <;> simp)
        change ν.inv.toFun (liftY (y₁ + y₂)) = ν.inv.toFun (liftY y₁) + ν.inv.toFun (liftY y₂)
        rw [h, map_add])
      map_smul' := fun c y ↦ Subtype.ext (by
        have h : liftY (c • y) = c • liftY y := TwistCol.ent_ext data (funext fun i ↦ by
          change (if h : v i = j.rev then c • TwistCol.ent Dj y ⟨i, h⟩ else 0) =
            c • (if h : v i = j.rev then TwistCol.ent Dj y ⟨i, h⟩ else 0)
          split_ifs <;> simp)
        change ν.inv.toFun (liftY (c • y)) = c • ν.inv.toFun (liftY y)
        rw [h, map_smul]) }
  refine ⟨dgIsoOfInvFwd fwd bwdLin (fun x ↦ ?_) (fun y ↦ ?_) (fun n y hy ↦ ?_)⟩
  · apply E.val_injective; apply hν_inj
    change ν.hom.toFun (ν.inv.toFun (liftY (fwd.toFun x))) = _
    rw [hν_inv_hom]
    refine TwistCol.ent_ext data (funext fun i ↦ ?_)
    have hmem : E.p (toTensorModule B.toDGA B.toDGA G) (E.val _ x) = E.val _ x := E.val_mem _ x
    rw [hE_f] at hmem
    conv_rhs => rw [← hmem, columnGraphRegularRightIso_hom_lact I φ (B.idem j.rev), hlact_idem]
    change (if h : v i = j.rev then TwistCol.ent data _ i else 0) = _; split_ifs <;> rfl
  · refine TwistCol.ent_ext Dj (funext fun i ↦ ?_)
    change TwistCol.ent data (ν.hom.toFun (ν.inv.toFun (liftY y))) i.1 = _
    rw [hν_inv_hom]; exact dite_eq_left i.2
  · refine ν.inv.map_grading n _ fun i ↦ ?_
    change (if h : v i = j.rev then TwistCol.ent Dj y ⟨i, h⟩ else 0) ∈ _
    split_ifs with h; exact hy ⟨i, h⟩; exact Submodule.zero_mem _

set_option backward.isDefEq.respectTransparency false in
private lemma leftCorner_iso_leftIdemCut (B : FiniteDirectedDGA R)
    {S T : DifferentialGradedAlgebra.{0, 0} R} (φ : B.toDGA.Hom S) (ψ : B.toDGA.Hom T)
    (M : Bimodule T S) (I : Bimodule B.toDGA S) (ε : I.rightModule ≅ M.rightModule)
    (hlact_eq : ∀ (a : B.toDGA.A) (y : I.rightModule.M),
      ε.hom.toFun (lact I a y) = lact M (ψ.toAlgebraHom a) (ε.hom.toFun y))
    (k : Fin B.numVertices) :
    let G := columnGraph I (regular φ)
    let E := ((FiniteDirectedDGA'.directedIdems B).tensorRight B.oppFD.toDGA).vertexIdem k
    let e : S.A := φ.toAlgebraHom (B.idem k)
    Nonempty (restrictScalars (tensorInclLeft B.oppFD.toDGA B.toDGA)
        (E.corner (toTensorModule B.toDGA B.toDGA G)) ≅
      restrictScalars (DifferentialGradedAlgebra.oppHom ψ)
        (leftIdemCut M e (φ.map_grading 0 _ (B.idem_deg0 k))
          (by rw [← map_mul, B.idem_self]) (by rw [← φ.map_d, B.idem_d, map_zero]))) := by
  intro G E e
  have he0 : e ∈ S.grading 0 := φ.map_grading 0 _ (B.idem_deg0 k)
  have hei : e * e = e := by simp only [e, ← map_mul, B.idem_self]
  have hed : S.d e = 0 := by simp only [e, ← φ.map_d, B.idem_d, map_zero]
  let ν : G.rightModule ≅ restrictScalars φ I.rightModule := columnGraphRegularRightIso I φ
  have hε_inv_hom : ∀ y, ε.hom.toFun (ε.inv.toFun y) = y := fun y ↦
    LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun ε.inv_hom_id) y
  have hε_hom_inv : ∀ y, ε.inv.toFun (ε.hom.toFun y) = y := fun y ↦
    LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun ε.hom_inv_id) y
  have hν_inv_hom : ∀ y, ν.hom.toFun (ν.inv.toFun y) = y := fun y ↦
    LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun ν.inv_hom_id) y
  have hν_hom_inv : ∀ x, ν.inv.toFun (ν.hom.toFun x) = x := fun x ↦
    LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun ν.hom_inv_id) x
  have hE_f : ∀ x : G.rightModule.M,
      E.p (toTensorModule B.toDGA B.toDGA G) x = op (B.idem k) • x := fun x ↦ by
    rw [CornerIdem.p_apply, DirectedIdems.vertexIdem_f]
    exact tensorActionApply_includeRight B.toDGA B.toDGA G (B.idem k) x
  let C := restrictScalars (tensorInclLeft B.oppFD.toDGA B.toDGA)
    (E.corner (toTensorModule B.toDGA B.toDGA G))
  let LMod := restrictScalars (DifferentialGradedAlgebra.oppHom ψ)
    (leftIdemCut M e he0 hei hed)
  have hE_e : ∀ x : G.rightModule.M,
      ε.hom.toFun (ν.hom.toFun (op (B.idem k) • x)) = op e • ε.hom.toFun (ν.hom.toFun x) := fun x ↦ by
    rw [ν.hom.map_smul x (B.idem k)]
    exact ε.hom.map_smul (ν.hom.toFun x) e
  have hact : ∀ (b : B.toDGA.A) (z : G.rightModule.M),
      ε.hom.toFun (ν.hom.toFun (lact G b z)) =
        lact M (ψ.toAlgebraHom b) (ε.hom.toFun (ν.hom.toFun z)) := fun b z ↦ by
    rw [columnGraphRegularRightIso_hom_lact I φ b z, hlact_eq b]
  let fwd : C ⟶ LMod :=
    { toFun :=
        { toFun := fun x ↦ ⟨ε.hom.toFun (ν.hom.toFun (E.val _ x)), by
            change op e • ε.hom.toFun (ν.hom.toFun (E.val _ x)) = _
            rw [← hE_e, ← hE_f, CornerIdem.p_apply, E.val_mem]⟩
          map_add' := fun _ _ ↦ Subtype.ext (by simp only [E.val_add, map_add]; rfl)
          map_smul' := fun c x ↦ Subtype.ext (by
            change ε.hom.toFun (ν.hom.toFun (c • E.val _ x)) =
              c • ε.hom.toFun (ν.hom.toFun (E.val _ x))
            simp only [map_smul]) }
      map_smul := fun x a ↦ Subtype.ext (by
        obtain ⟨b, rfl⟩ := (rev B.toDGA).surjective a
        have hop : (DifferentialGradedAlgebra.oppHom ψ).toAlgebraHom (rev B.toDGA b) =
            rev T (ψ.toAlgebraHom b) := by
          change rev T (ψ.toAlgebraHom ((rev B.toDGA).symm (rev B.toDGA b))) = _
          rw [LinearEquiv.symm_apply_apply]
        change ε.hom.toFun (ν.hom.toFun (E.p (toTensorModule B.toDGA B.toDGA G)
          (tensorActionApply B.toDGA B.toDGA G
            (GradedTensorProduct.includeLeft (oppAlgebra B.toDGA).grading B.toDGA.grading
              (rev B.toDGA b)) (E.val _ x)))) =
          tensorActionApply T S M
            (GradedTensorProduct.includeLeft (oppAlgebra T).grading S.grading
              ((DifferentialGradedAlgebra.oppHom ψ).toAlgebraHom (rev B.toDGA b)))
            (ε.hom.toFun (ν.hom.toFun (E.val _ x)))
        rw [hop, hE_f, hE_e]
        have hstep : ∀ (y : G.rightModule.M) (c : B.toDGA.A),
            ε.hom.toFun (ν.hom.toFun (tensorActionApply B.toDGA B.toDGA G
              (GradedTensorProduct.includeLeft (oppAlgebra B.toDGA).grading B.toDGA.grading
                (rev B.toDGA c)) y)) =
            tensorActionApply T S M
              (GradedTensorProduct.includeLeft (oppAlgebra T).grading S.grading
                (rev T (ψ.toAlgebraHom c))) (ε.hom.toFun (ν.hom.toFun y)) := fun y c ↦ by
          induction c using DirectSum.Decomposition.inductionOn B.toDGA.grading with
          | zero => simp only [map_zero, tensorActionApply_zero]
          | add c₁ c₂ h₁ h₂ =>
            rw [map_add, map_add, tensorActionApply_add, map_add, map_add,
              map_add, map_add, map_add, tensorActionApply_add, h₁, h₂]
          | @homogeneous m c =>
            induction y using DirectSum.Decomposition.inductionOn G.rightModule.grading with
            | zero => simp [tensorActionApply_zero_right]
            | add y₁ y₂ h₁ h₂ =>
              rw [tensorActionApply_add_right, map_add, map_add,
                map_add, map_add, tensorActionApply_add_right, h₁, h₂]
            | @homogeneous p y =>
              rw [tensorActionApply_includeLeft B.toDGA B.toDGA G
                    ⟨rev B.toDGA c.1, (rev_mem B.toDGA _ _).mpr c.2⟩ y,
                  tensorActionApply_includeLeft T S M
                    ⟨rev T (ψ.toAlgebraHom c.1), (rev_mem T _ _).mpr (ψ.map_grading m _ c.2)⟩
                    ⟨ε.hom.toFun (ν.hom.toFun y.1),
                      ε.hom.map_grading p _ (ν.hom.map_grading p _ y.2)⟩]
              simp only [rev, LinearEquiv.apply_symm_apply, Units.smul_def, map_zsmul]
              congr 1; exact hact c.1 y.1
        rw [hstep]
        have hx_mem : op e • ε.hom.toFun (ν.hom.toFun (E.val _ x)) =
            ε.hom.toFun (ν.hom.toFun (E.val _ x)) := by
          rw [← hE_e, ← hE_f, CornerIdem.p_apply, E.val_mem]
        exact (leftIdemCut_smul_e_comm M e he0 (rev T (ψ.toAlgebraHom b))
          (ε.hom.toFun (ν.hom.toFun (E.val _ x)))).trans (by rw [hx_mem]))
      map_grading := fun n _ hx ↦ ε.hom.map_grading n _ (ν.hom.map_grading n _ hx)
      map_d := LinearMap.ext fun x ↦ Subtype.ext (by
        change ε.hom.toFun (ν.hom.toFun (G.rightModule.d (E.val _ x))) =
          M.rightModule.d (ε.hom.toFun (ν.hom.toFun (E.val _ x)))
        have hd1 : ν.hom.toFun (G.rightModule.d (E.val _ x)) =
            I.rightModule.d (ν.hom.toFun (E.val _ x)) := LinearMap.congr_fun ν.hom.map_d _
        have hd2 : ε.hom.toFun (I.rightModule.d (ν.hom.toFun (E.val _ x))) =
            M.rightModule.d (ε.hom.toFun (ν.hom.toFun (E.val _ x))) :=
          LinearMap.congr_fun ε.hom.map_d _
        rw [hd1, hd2]) }
  let bwdLin : LMod.M →ₗ[R] C.M :=
    { toFun := fun y ↦ ⟨ν.inv.toFun (ε.inv.toFun y.1), by
        change E.p (toTensorModule B.toDGA B.toDGA G) (ν.inv.toFun (ε.inv.toFun y.1)) = _
        rw [hE_f, ← ν.inv.map_smul]
        congr 1
        change op e • ε.inv.toFun y.1 = ε.inv.toFun y.1
        rw [← ε.inv.map_smul, y.2]⟩
      map_add' := fun _ _ ↦ Subtype.ext (by
        change ν.inv.toFun (ε.inv.toFun (_ + _)) = _
        rw [map_add, map_add]; rfl)
      map_smul' := fun _ _ ↦ Subtype.ext (by
        change ν.inv.toFun (ε.inv.toFun (_ • _)) = _
        rw [map_smul, map_smul]; rfl) }
  refine ⟨dgIsoOfInvFwd fwd bwdLin (fun x ↦ ?_) (fun y ↦ ?_) (fun n y hy ↦ ?_)⟩
  · apply E.val_injective
    change ν.inv.toFun (ε.inv.toFun (ε.hom.toFun (ν.hom.toFun (E.val _ x)))) = E.val _ x
    rw [hε_hom_inv, hν_hom_inv]
  · apply Subtype.ext
    change ε.hom.toFun (ν.hom.toFun (ν.inv.toFun (ε.inv.toFun y.1))) = y.1
    rw [hν_inv_hom, hε_inv_hom]
  · exact ν.inv.map_grading n _ (ε.inv.map_grading n _ hy)

end CornerIsos

section TwistedPairKernelFwd

/-- **Stabilize a forward-direction twisted-complex equivalence between two compact
localizations.** Swaps `I` and `F` relative to `pairKernel_of_twisted_equiv` so that
`rHomD M` advances `U n` to `V n`. The right-corner condition is discharged automatically from
`localCompactImage_restrict_twistCol`; only the left-corner condition at `M · φ(e_k)` remains. -/
theorem pairKernel_of_twisted_equiv_fwd [IsDomain R] [IsPrincipalIdealRing R]
    (B : FiniteDirectedDGA R) {S T : DifferentialGradedAlgebra.{0, 0} R}
    (φ : B.toDGA.Hom S) (ψ : B.toDGA.Hom T)
    (hψ : IsHomologicalEpi ψ)
    (hl : CompactLocalization (DifferentialGradedAlgebra.oppHom ψ))
    (hr : CompactLocalization φ)
    {α : Type} [Fintype α] [DecidableEq α]
    (data : TwistCol.Data S α)
    (w : α → ℕ) (hw : ∀ j i, data.δ j i ≠ 0 → w j < w i)
    (u : α → Fin B.numVertices) (hu : ∀ i, data.f i = φ.toAlgebraHom (B.idem (u i)))
    (ρ : T.Hom (TwistEnd.dga data))
    [IsIso (adjD (TwistEnd.bimodule data ρ)).counit]
    (v : α → Fin B.numVertices)
    (hv : ∀ k j i, TwistEnd.val data ((ρ.comp ψ).toAlgebraHom (B.idem k)) j i =
      if j = i ∧ v j = k then data.f j else 0)
    (hLeftCorner : ∀ (k : Fin B.numVertices) {ιL : Type}
      (Ls : ιL → DifferentialGradedModule.{0, 0, 0} B.oppFD.toDGA)
      (hL : ∀ i, B.oppFD.HasFiniteVertexCell (Ls i)),
      let _ : ∀ i, IsCompactObject.{0} ((toDerivedCategory' B.oppFD.toDGA).obj (Ls i)) :=
        fun i ↦ (hL i).isCompactObject
      (∀ Y, localObjects (fun i ↦ (toDerivedCategory' B.oppFD.toDGA).obj (Ls i)) Y →
        ∃ Z, Nonempty ((derivedRestriction (DifferentialGradedAlgebra.oppHom ψ)).obj Z ≅ Y)) →
      localCompactImage (fun i ↦ (toDerivedCategory' B.oppFD.toDGA).obj (Ls i))
        ((derivedRestriction (DifferentialGradedAlgebra.oppHom ψ)).obj
          ((toDerivedCategory' (oppAlgebra T)).obj
            (leftIdemCut (TwistEnd.bimodule data ρ) (φ.toAlgebraHom (B.idem k))
              (φ.map_grading 0 _ (B.idem_deg0 k))
              (by rw [← map_mul, B.idem_self]) (by rw [← φ.map_d, B.idem_d, map_zero])))))
    (U V : ℕ → DifferentialGradedModule.{0, 0, 0} B.toDGA)
    (hU : ∀ n, B.HasFiniteVertexCell (U n)) (hV : ∀ n, B.HasFiniteVertexCell (V n))
    (X : ℕ → derivedCategory' S)
    (ef : ∀ n, (derivedRestriction φ).obj (X n) ≅ (toDerivedCategory' B.toDGA).obj (U n))
    (ei : ∀ n, (derivedRestriction ψ).obj ((rHomD (TwistEnd.bimodule data ρ)).obj (X n)) ≅
      (toDerivedCategory' B.toDGA).obj (V n)) :
    PairKernel (B.tensorFD (kroneckerDGA R))
      (fun n ↦ dgExtModule (U n) (kroneckerMarkRes R))
      (fun n ↦ dgExtModule (V n) (kroneckerMarkRes R)) := by
  let M := TwistEnd.bimodule data ρ
  let I := TwistEnd.bimodule data (ρ.comp ψ)
  have hI : kProj S I.rightModule := TwistCol.leftOrthogonal data w hw
  have hF : kProj S (regular φ).rightModule :=
    leftOrthogonal_acyclic_toHomotopyCategory_regularModule S
  let adjφ := derivedTensorFunctor_adj_derivedRestriction φ
  have : IsIso adjφ.counit := hr.epi
  let eReg : rHomD (regular φ) ≅ derivedRestriction φ := (adjD (regular φ)).rightAdjointUniq adjφ
  have : IsIso (adjD (regular φ)).counit := by
    let t := adjφ.fullyFaithfulROfIsIsoCounit.ofIso eReg.symm
    have := t.full; have := t.faithful
    exact (adjD (regular φ)).counit_isIso_of_R_fully_faithful
  have hIM_lact : ∀ (a : B.toDGA.A) (y : M.rightModule.M),
      (Iso.refl M.rightModule).hom.toFun (lact M (ψ.toAlgebraHom a) y) =
        lact I a ((Iso.refl M.rightModule).hom.toFun y) := fun a y ↦ by
    change leftActionTotal T S M.rightModule M.leftAction.val (ψ.toAlgebraHom a) y =
      leftActionTotal B.toDGA S I.rightModule I.leftAction.val a y
    induction a using DirectSum.Decomposition.inductionOn B.toDGA.grading with
    | zero => simp only [map_zero, LinearMap.zero_apply]; rfl
    | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply]; exact congrArg₂ (· + ·) h₁ h₂
    | @homogeneous m a =>
      rw [leftActionTotal_apply T S M.rightModule M.leftAction.val m
            ⟨ψ.toAlgebraHom a.1, ψ.map_grading m _ a.2⟩,
          leftActionTotal_apply B.toDGA S I.rightModule I.leftAction.val m a]
      induction y using DirectSum.Decomposition.inductionOn M.rightModule.grading with
      | zero => rw [map_zero]; exact (map_zero _).symm
      | add y₁ y₂ h₁ h₂ => rw [map_add, h₁, h₂]; exact (map_add _ y₁ y₂).symm
      | @homogeneous p y =>
        rw [DifferentialGradedModule.totalizeCochain_apply]
        have hR : (totalizeCochain S I.rightModule m (I.leftAction.val.action m a)) y.1 =
            (I.rightModule.grading (p + m)).subtype
              (((I.leftAction.val.action m a).v p (p + m) rfl).hom y) := by
          erw [DifferentialGradedModule.totalizeCochain_apply]
        rw [hR]
        have h1 : ((show M.rightModule.grading (p + m) from
            (M.leftAction.val.action m ⟨ψ.toAlgebraHom a.1, ψ.map_grading m _ a.2⟩).v p (p + m) rfl y) :
            M.rightModule.M) = TwistEnd.mulVec data ((ρ.comp ψ).toAlgebraHom a.1) y.1 := by
          dsimp only [M, TwistEnd.bimodule]; erw [bimoduleOfAction_action]; rfl
        have h2 : ((show I.rightModule.grading (p + m) from
            (I.leftAction.val.action m a).v p (p + m) rfl y) :
            I.rightModule.M) = TwistEnd.mulVec data ((ρ.comp ψ).toAlgebraHom a.1) y.1 := by
          dsimp only [I, TwistEnd.bimodule]; erw [bimoduleOfAction_action]; rfl
        exact h1.trans h2.symm
  let eHom : rHomD I ≅ rHomD M ⋙ derivedRestriction ψ :=
    colHomRestrictIso ψ I M (Iso.refl M.rightModule) hIM_lact
  have : IsIso (adjD I).counit := by
    obtain ⟨_, _⟩ := (isHomologicalEpi_iff_fullyFaithful ψ).mp hψ
    let t := ((adjD M).fullyFaithfulROfIsIsoCounit.comp
      (Functor.FullyFaithful.ofFullyFaithful (derivedRestriction ψ))).ofIso eHom.symm
    have := t.full; have := t.faithful
    exact (adjD I).counit_isIso_of_R_fully_faithful
  obtain ⟨ιL, Ls, hL, hL_loc, hL_kill⟩ := hl.exists_cells_local (D := B.oppFD)
  obtain ⟨ιR, Rs, hR, hR_loc, hR_kill⟩ := hr.exists_cells_local (D := B)
  have hLeft : letI := bimodK1_isCompact B.oppFD B Ls hL
      localCompactImage (bimodK1 B.oppFD B Ls)
        ((toDerivedCategory' B.envelopingFD.toDGA).obj
          (toTensorModule B.toDGA B.toDGA (columnGraph I (regular φ)))) := by
    refine localCompactImage_bimodK1 B.oppFD B Ls hL _ fun k ↦ ?_
    let _ : ∀ i, IsCompactObject.{0} ((toDerivedCategory' B.oppFD.toDGA).obj (Ls i)) :=
      fun i ↦ (hL i).isCompactObject
    obtain ⟨ec⟩ := leftCorner_iso_leftIdemCut B φ ψ M I (Iso.refl _)
      (fun a y ↦ (hIM_lact a y).symm) k
    exact localCompactImage_of_iso
      (derivedRestrictionObjIso (DifferentialGradedAlgebra.oppHom ψ) _ ≪≫
        (toDerivedCategory' B.oppFD.toDGA).mapIso ec.symm)
      (hLeftCorner k Ls hL hL_loc)
  have hRight : letI := bimodK2_isCompact B.oppFD B Rs hR
      localCompactImage (bimodK2 B.oppFD B Rs)
        ((toDerivedCategory' B.envelopingFD.toDGA).obj
          (toTensorModule B.toDGA B.toDGA (columnGraph I (regular φ)))) := by
    refine localCompactImage_bimodK2 B.oppFD B Rs hR _ fun j ↦ ?_
    let _ : ∀ i, IsCompactObject.{0} ((toDerivedCategory' B.toDGA).obj (Rs i)) :=
      fun i ↦ (hR i).isCompactObject
    let j₀ : Fin B.numVertices := j
    obtain ⟨ec⟩ := rightCorner_iso_subData B φ data (ρ.comp ψ) v hv j₀
    let Dj : TwistCol.Data S { i : α // v i = j₀.rev } :=
      TwistCol.subData data (fun i ↦ v i = j₀.rev) (fun a b ha hb ↦
        twistEnd_delta_eq_zero_of_ne_v_fwd B data (ρ.comp ψ) v hv (by rw [ha]; exact Ne.symm hb))
    exact localCompactImage_of_iso
      (derivedRestrictionObjIso φ _ ≪≫
        (toDerivedCategory' B.toDGA).mapIso ec.symm)
      (localCompactImage_restrict_twistCol B φ hr.epi
        (fun i ↦ (toDerivedCategory' B.toDGA).obj (Rs i)) hR_loc Dj
        (fun i ↦ w i.1) (fun a b hne ↦ hw a.1 b.1 hne) (fun i ↦ u i.1) (fun i ↦ hu i.1))
  exact pairKernel_of_graph B I (regular φ) hI hF (regularDualBasis φ) Ls Rs hL hR
    hLeft hRight U V hU hV
    (fun n i ↦ leftTest_vanish ψ (hL i) (hL_kill i) (hV n) (ei n))
    (fun n j ↦ rightTest_vanish φ (hR_kill j) (ef n))
    X (fun n ↦ eHom.app (X n) ≪≫ ei n) (fun n ↦ eReg.app (X n) ≪≫ ef n)

end TwistedPairKernelFwd

end IntegralARC.Kernel
