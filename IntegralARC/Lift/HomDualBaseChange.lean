module

public import IntegralARC.Lift.CellBaseChange
public import IntegralARC.Lift.BimoduleTwoSidedLift
public import IntegralARC.Lift.Triangulated.ReturningCounit
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorBimoduleMap
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorHomAdjunction

/-! # Scalar extension of the Hom dual

The comparison on each grade extends right-linear maps by tensoring their evaluations.
A finite vertex dual basis reconstructs an inverse on each grade. The total map
commutes with the differential and the two actions, so it gives a strict bimodule
isomorphism over every commutative base ring.
-/

public noncomputable section

namespace IntegralARC.Lift

open CategoryTheory CategoryTheory.Limits
open DifferentialGraded DifferentialGradedModule DifferentialGradedAlgebra DifferentialGraded.Bimodule
open IntegralARC.Line
open scoped TensorProduct DirectSum BigOperators

local instance (priority := high) dgModModuleHighDual {R : Type 0} [CommRing R]
    {A : DifferentialGradedAlgebra.{0, 0} R} (M : DifferentialGradedModule.{0, 0, 0} A) :
    Module R M.M := M.module

local instance (priority := high) dgaModuleHighDual {R : Type 0} [CommRing R]
    (A : DifferentialGradedAlgebra.{0, 0} R) :
    Module R A.A := A.isAlg.toModule

section HomDualBaseChange

variable (k : Type 0) [CommRing k]

/-- Functoriality of `derivedTensorFunctor` on a strict isomorphism of DG bimodules. -/
def derivedTensorIsoOfBimoduleIso {R : Type 0} [CommRing R]
    {A B : DifferentialGradedAlgebra.{0, 0} R}
    {N N' : DifferentialGraded.Bimodule A B} (e : N ≅ N') :
    derivedTensorFunctor N ≅ derivedTensorFunctor N' where
  hom := derivedTensorNatTrans e.hom
  inv := derivedTensorNatTrans e.inv
  hom_inv_id := by rw [← derivedTensorNatTrans_comp, e.hom_inv_id, derivedTensorNatTrans_id]
  inv_hom_id := by rw [← derivedTensorNatTrans_comp, e.inv_hom_id, derivedTensorNatTrans_id]

/-- The graded comparison between the integral Hom dual after scalar extension and the
Hom dual of the extended bimodule. Its evaluation identity determines the map on pure tensors. -/
private structure HomDualComparison {B : DifferentialGradedAlgebra.{0, 0} ℤ}
    (T : Bimodule B B) where
  map : (baseChangeBimodule k (homDualBimodule T)).rightModule.M →ₗ[k]
    (homDualModule (baseChangeBimodule k T)).M
  map_grading : ∀ (p : ℤ) (f : (baseChangeBimodule k (homDualBimodule T)).rightModule.M),
    f ∈ (baseChangeBimodule k (homDualBimodule T)).rightModule.grading p →
      map f ∈ (homDualModule (baseChangeBimodule k T)).grading p
  eval_tmul : ∀ (p : ℤ) (r : k) (f : (homDualModule T).grading p) (s : k) (t : T.rightModule.M),
    let hf : (⟨r ⊗ₜ[ℤ] ⟨f.1⟩⟩ : (baseChangeBimodule k (homDualBimodule T)).rightModule.M) ∈
        (baseChangeBimodule k (homDualBimodule T)).rightModule.grading p :=
      BaseDGModCarrier.tmul_mem_grading r f.2
    (((homDualPresentation (baseChangeBimodule k T)).homogeneousEquiv p
      ⟨map ⟨r ⊗ₜ[ℤ] ⟨f.1⟩⟩, map_grading p _ hf⟩).val ⟨s ⊗ₜ[ℤ] ⟨t⟩⟩ :
      (baseChangeDGA k B).A) =
      (r * s) ⊗ₜ[ℤ] ⟨((homDualPresentation T).homogeneousEquiv p f).val t⟩

set_option backward.isDefEq.respectTransparency false in
/-- Scalar extension of homogeneous right-linear maps to the regular DG module. -/
private def HomDualComparison.of {B : DifferentialGradedAlgebra.{0, 0} ℤ} (T : Bimodule B B) :
    HomDualComparison k T := by
  let Bk := Line.baseChangeDGA k B
  let Tk := baseChangeBimodule k T
  let S := homDualBimodule T
  let Sk := baseChangeBimodule k S
  let HTk := homDualBimodule Tk
  let _ : Module (MulOpposite B.A) T.rightModule.M := T.rightModule.rmodule
  let _ : Module (MulOpposite B.A) (homDualModule T).M := (homDualModule T).rmodule
  let _ : Module (MulOpposite Bk.A) Tk.rightModule.M := Tk.rightModule.rmodule
  let _ : Module (MulOpposite Bk.A) Sk.rightModule.M := Sk.rightModule.rmodule
  let _ : Module (MulOpposite Bk.A) HTk.rightModule.M := HTk.rightModule.rmodule
  -- Extend the degree-p maps and then assemble them using the direct sum grading.
  let extMap1 {p : ℤ} (f : (homDualModule T).grading p) :
      Tk.rightModule.M →ₗ[k] Bk.A :=
    let g := (homDualPresentation T).homogeneousEquiv p f
    let gZ : AsAb T.rightModule.M →ₗ[ℤ] AsRing B.A :=
      ({ toFun := fun t ↦ ⟨g.val t.val⟩
         map_zero' := AsRing.ext (map_zero g.val)
         map_add' := fun t₁ t₂ ↦ AsRing.ext (map_add g.val t₁.val t₂.val) } :
        AsAb T.rightModule.M →+ AsRing B.A).toIntLinearMap
    (gZ.baseChange k).comp BaseDGModCarrier.toTensorEquiv.toLinearMap
  have hextMap1_tmul : ∀ {p : ℤ} (f : (homDualModule T).grading p) (s : k) (t : T.rightModule.M),
      extMap1 f ⟨s ⊗ₜ[ℤ] ⟨t⟩⟩ = s ⊗ₜ[ℤ] ⟨((homDualPresentation T).homogeneousEquiv p f).val t⟩ := by
    intro p f s t
    change (LinearMap.baseChange k _) (s ⊗ₜ[ℤ] (⟨t⟩ : AsAb T.rightModule.M)) = _
    rw [LinearMap.baseChange_tmul]; rfl
  have hextMap1_gr : ∀ {p : ℤ} (f : (homDualModule T).grading p) (q : ℤ)
      (x : Tk.rightModule.M), x ∈ Tk.rightModule.grading q → extMap1 f x ∈ Bk.grading (q + p) := by
    intro p f q x hx
    rcases hx with ⟨ux, rfl⟩
    induction ux using TensorProduct.inductionOn with
    | add u₁ u₂ h₁ h₂ =>
      change extMap1 f (BaseDGModCarrier.modInclR k T.rightModule q (u₁ + u₂)) ∈
        Bk.grading (q + p)
      rw [map_add, map_add]
      exact (Bk.grading (q + p)).add_mem h₁ h₂
    | tmul s t =>
      change extMap1 f ⟨s ⊗ₜ[ℤ] ⟨t.val.1⟩⟩ ∈ Bk.grading (q + p)
      rw [hextMap1_tmul]
      exact ⟨s ⊗ₜ[ℤ] ⟨⟨((homDualPresentation T).homogeneousEquiv p f).val t.val.1,
        ((homDualPresentation T).homogeneousEquiv p f).property.1 q t.val.1 t.val.2⟩⟩, rfl⟩
  have hextMap1_right : ∀ {p : ℤ} (f : (homDualModule T).grading p) (a : Bk.A)
      (x : Tk.rightModule.M), extMap1 f (MulOpposite.op a • x) = MulOpposite.op a • extMap1 f x := by
    intro p f a x
    rcases x with ⟨zx⟩
    induction a using TensorProduct.inductionOn with
    | add a₁ a₂ h₁ h₂ =>
      change extMap1 f (MulOpposite.op (a₁ + a₂) • ⟨zx⟩) = MulOpposite.op (a₁ + a₂) • extMap1 f ⟨zx⟩
      rw [MulOpposite.op_add, add_smul, add_smul, map_add, h₁, h₂]
    | tmul c b =>
      induction zx using TensorProduct.inductionOn with
      | add z₁ z₂ h₁ h₂ =>
        change extMap1 f (MulOpposite.op (c ⊗ₜ[ℤ] b) • (⟨z₁⟩ + ⟨z₂⟩)) =
          MulOpposite.op (c ⊗ₜ[ℤ] b) • extMap1 f (⟨z₁⟩ + ⟨z₂⟩)
        rw [smul_add, map_add, map_add, smul_add, h₁, h₂]
      | tmul s t =>
        change extMap1 f (MulOpposite.op (c ⊗ₜ[ℤ] b) •
            (⟨s ⊗ₜ[ℤ] t⟩ : BaseDGModCarrier k T.rightModule)) =
          extMap1 f ⟨s ⊗ₜ[ℤ] t⟩ * (c ⊗ₜ[ℤ] b)
        rw [BaseDGModCarrier.op_tmul_smul_tmul c s b.val t.val,
          hextMap1_tmul, hextMap1_tmul, Algebra.TensorProduct.tmul_mul_tmul]
        have hrf := ((homDualPresentation T).homogeneousEquiv p f).property.2 b.val t.val
        change ((homDualPresentation T).homogeneousEquiv p f).val (MulOpposite.op b.val • t.val) =
          ((homDualPresentation T).homogeneousEquiv p f).val t.val * b.val at hrf
        rw [hrf, mul_comm c s]; rfl
  let extHom1 (p : ℤ) (f : (homDualModule T).grading p) :
      HomogeneousMap Bk Tk.rightModule (regularModule Bk) p :=
    ⟨extMap1 f, hextMap1_gr f, hextMap1_right f⟩
  let extMod1 (p : ℤ) : (homDualModule T).grading p →+ HTk.rightModule.M :=
    { toFun := fun f ↦ (((homDualPresentation Tk).homogeneousEquiv p).symm (extHom1 p f)).1
      map_zero' := by
        have hzero : extHom1 p 0 = 0 := by
          apply Subtype.ext
          apply LinearMap.ext
          intro x
          rcases x with ⟨z⟩
          change extMap1 (0 : (homDualModule T).grading p) ⟨z⟩ = 0
          induction z using TensorProduct.inductionOn with
          | add z₁ z₂ h₁ h₂ => rw [show (⟨z₁ + z₂⟩ : Tk.rightModule.M) =
                ⟨z₁⟩ + ⟨z₂⟩ from rfl, map_add, h₁, h₂, add_zero]
          | tmul s t =>
            rw [hextMap1_tmul, map_zero]
            change s ⊗ₜ[ℤ] (0 : AsRing B.A) = 0
            exact TensorProduct.tmul_zero _ _
        rw [hzero, map_zero]
        rfl
      map_add' := fun f₁ f₂ ↦ by
        have hadd : extHom1 p (f₁ + f₂) = extHom1 p f₁ + extHom1 p f₂ := by
          apply Subtype.ext
          apply LinearMap.ext
          intro x
          rcases x with ⟨zx⟩
          change extMap1 (f₁ + f₂) ⟨zx⟩ = extMap1 f₁ ⟨zx⟩ + extMap1 f₂ ⟨zx⟩
          induction zx using TensorProduct.inductionOn with
          | add z₁ z₂ h₁ h₂ =>
            rw [show (⟨z₁ + z₂⟩ : Tk.rightModule.M) = ⟨z₁⟩ + ⟨z₂⟩ from rfl,
              map_add, map_add, map_add, h₁, h₂]
            exact add_add_add_comm _ _ _ _
          | tmul s t =>
            rw [hextMap1_tmul, hextMap1_tmul, hextMap1_tmul, map_add]
            change s ⊗ₜ[ℤ] ((⟨((homDualPresentation T).homogeneousEquiv p f₁).val t.val⟩ :
              AsRing B.A) + ⟨((homDualPresentation T).homogeneousEquiv p f₂).val t.val⟩) = _
            rw [TensorProduct.tmul_add]
        rw [hadd, map_add]
        rfl }
  let liftZ : (homDualModule T).M →+ HTk.rightModule.M :=
    ((DirectSum.toAddMonoid extMod1).comp
      (DirectSum.decomposeAddEquiv (homDualModule T).grading).toAddMonoidHom)
  have hliftZ_hom : ∀ (p : ℤ) (f : (homDualModule T).grading p),
      liftZ f.1 = (((homDualPresentation Tk).homogeneousEquiv p).symm (extHom1 p f)).1 := by
    intro p f
    change DirectSum.toAddMonoid extMod1 (DirectSum.decompose (homDualModule T).grading f.1) = _
    rw [DirectSum.decompose_coe, DirectSum.toAddMonoid_of]
    rfl
  let fwdBil : k →ₗ[k] AsAb S.rightModule.M →ₗ[ℤ] HTk.rightModule.M :=
    { toFun := fun r ↦
        ({ toFun := fun f ↦ r • liftZ f.val
           map_zero' := by change r • liftZ 0 = 0; rw [map_zero, smul_zero]
           map_add' := fun f₁ f₂ ↦ by
             change r • liftZ (f₁.val + f₂.val) = r • liftZ f₁.val + r • liftZ f₂.val
             rw [map_add, smul_add] } : AsAb S.rightModule.M →+ HTk.rightModule.M).toIntLinearMap
      map_add' := fun r₁ r₂ ↦ LinearMap.ext fun f ↦ by
        change (r₁ + r₂) • liftZ f.val = r₁ • liftZ f.val + r₂ • liftZ f.val
        rw [add_smul]
      map_smul' := fun n r ↦ LinearMap.ext fun f ↦ by
        change (n * r) • liftZ f.val = n • (r • liftZ f.val)
        rw [mul_smul] }
  let fwdLin : Sk.rightModule.M →ₗ[k] HTk.rightModule.M :=
    (TensorProduct.AlgebraTensorModule.lift fwdBil).comp BaseDGModCarrier.toTensorEquiv.toLinearMap
  have hfwd_tmul : ∀ (r : k) (x : (homDualModule T).M),
      fwdLin ⟨r ⊗ₜ[ℤ] ⟨x⟩⟩ = r • liftZ x := fun r x ↦ by
    change TensorProduct.AlgebraTensorModule.lift fwdBil (r ⊗ₜ[ℤ] ⟨x⟩) = r • liftZ x
    rfl
  have hfwd_hom_mem : ∀ (p : ℤ) (r : k) (f : (homDualModule T).grading p),
      fwdLin ⟨r ⊗ₜ[ℤ] ⟨f.1⟩⟩ ∈ HTk.rightModule.grading p := fun p r f ↦ by
    rw [hfwd_tmul, hliftZ_hom]
    exact (HTk.rightModule.grading p).smul_mem r
      (((homDualPresentation Tk).homogeneousEquiv p).symm (extHom1 p f)).2
  have hfwd_hom_eval : ∀ (p : ℤ) (r : k) (f : (homDualModule T).grading p) (s : k) (t : T.rightModule.M),
      (((homDualPresentation Tk).homogeneousEquiv p
        ⟨fwdLin ⟨r ⊗ₜ[ℤ] ⟨f.1⟩⟩, hfwd_hom_mem p r f⟩).val ⟨s ⊗ₜ[ℤ] ⟨t⟩⟩ : Bk.A) =
      (r * s) ⊗ₜ[ℤ] ⟨((homDualPresentation T).homogeneousEquiv p f).val t⟩ := by
    intro p r f s t
    have hsub : (⟨fwdLin ⟨r ⊗ₜ[ℤ] ⟨f.1⟩⟩, hfwd_hom_mem p r f⟩ : HTk.rightModule.grading p) =
        r • ((homDualPresentation Tk).homogeneousEquiv p).symm (extHom1 p f) := by
      apply Subtype.ext
      change fwdLin ⟨r ⊗ₜ[ℤ] ⟨f.1⟩⟩ =
        r • (((homDualPresentation Tk).homogeneousEquiv p).symm (extHom1 p f)).1
      rw [hfwd_tmul, hliftZ_hom]
    rw [hsub, map_smul, LinearEquiv.apply_symm_apply]
    change r • extMap1 f ⟨s ⊗ₜ[ℤ] ⟨t⟩⟩ = _
    rw [hextMap1_tmul, TensorProduct.smul_tmul', smul_eq_mul]
  -- Check grading preservation on tensors of homogeneous elements.
  have hfwd_gr : ∀ (p : ℤ) (x : Sk.rightModule.M),
      x ∈ Sk.rightModule.grading p → fwdLin x ∈ HTk.rightModule.grading p := by
    intro p x hx
    rcases hx with ⟨ux, rfl⟩
    induction ux using TensorProduct.inductionOn with
    | add u₁ u₂ h₁ h₂ =>
      change fwdLin (BaseDGModCarrier.modInclR k (homDualModule T) p (u₁ + u₂)) ∈
        HTk.rightModule.grading p
      rw [map_add, map_add]
      exact (HTk.rightModule.grading p).add_mem h₁ h₂
    | tmul r f =>
      exact hfwd_hom_mem p r f.val
  exact ⟨fwdLin, hfwd_gr, hfwd_hom_eval⟩

section Evaluation

variable {R : Type} [CommRing R]
variable {A : DifferentialGradedAlgebra.{0, 0} R} (T : Bimodule A A)

/-- Evaluate a homogeneous dual element as a right-linear map to the regular module. -/
private abbrev dualEval {p : ℤ} (f : (homDualModule T).grading p) : T.rightModule.M →ₗ[R] A.A :=
  ((homDualPresentation T).homogeneousEquiv p f).val

/-- The right action on a homogeneous dual element, viewed in its new degree. -/
private def dualRightSmul {p n : ℤ} (a : A.grading n) (f : (homDualModule T).grading p) :
    (homDualModule T).grading (p + n) :=
  ⟨MulOpposite.op a.1 • f.1, (homDualModule T).smul_mem p n f.1 a.1 f.2 a.2⟩

private theorem dualEval_right {p n : ℤ} (a : A.grading n) (f : (homDualModule T).grading p)
    (x : T.rightModule.M) :
    dualEval T (dualRightSmul T a f) x =
      dualEval T f (SquareZeroExtCarrier.leftAct a.1 x) := by
  induction x using DirectSum.Decomposition.inductionOn T.rightModule.grading with
  | zero => simp [SquareZeroExtCarrier.leftAct_zero_right]
  | add x y hx hy => rw [SquareZeroExtCarrier.leftAct_add_right, map_add, map_add, hx, hy]
  | @homogeneous q x =>
    exact ((homDualPresentation T).map_smul p n q f a x).trans
      (congrArg (dualEval T f) (SquareZeroExtCarrier.leftAct_homogeneous_eq a x).symm)

private theorem dualEval_left {p n : ℤ} (a : A.grading n) (f : (homDualModule T).grading p)
    (x : T.rightModule.M) :
    dualEval T (homDualSmul T a f) x = a.1 * dualEval T f x := by
  induction x using DirectSum.Decomposition.inductionOn T.rightModule.grading with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, mul_add, hx, hy]
  | @homogeneous q x => exact homDualBimodule_action_apply T n p q a f x

/-- Evaluating the differential in the dual gives the usual Hom differential. -/
private theorem dualEval_d {p : ℤ} (f : (homDualModule T).grading p) (x : T.rightModule.M) :
    dualEval T ((homDualModule T).gradedDifferential p f) x =
      A.d (dualEval T f x) - gradedSign R p • dualEval T f (T.rightModule.d x) := by
  have h := congrArg (fun g : HomogeneousMap A T.rightModule (regularModule A) (p + 1) ↦
    g.val x) ((homDualPresentation T).map_d p f)
  exact h

end Evaluation

variable {B : DifferentialGradedAlgebra.{0, 0} ℤ} {T : Bimodule B B}

local notation "Tₖ" => baseChangeBimodule k T
local notation "S" => homDualModule T
local notation "Sₖ" => homDualModule Tₖ
local notation "Bₖ" => baseChangeDGA k B

set_option backward.isDefEq.respectTransparency false in
private lemma dualEval_ext_on_tmul {p : ℤ} {f g : (Sₖ).grading p}
    (h : ∀ (s : k) (t : T.rightModule.M),
      dualEval Tₖ f ⟨s ⊗ₜ[ℤ] ⟨t⟩⟩ = dualEval Tₖ g ⟨s ⊗ₜ[ℤ] ⟨t⟩⟩) : f.1 = g.1 := by
  apply congrArg Subtype.val
  apply ((homDualPresentation Tₖ).homogeneousEquiv p).injective
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  rcases x with ⟨x⟩
  change dualEval Tₖ f ⟨x⟩ = dualEval Tₖ g ⟨x⟩
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    have hsum : (⟨x + y⟩ : (Tₖ).rightModule.M) = ⟨x⟩ + ⟨y⟩ := rfl
    rw [hsum, map_add, map_add, hx, hy]
  | tmul s t => exact h s t.val

local notation "Eₖ" => baseChangeDGMod k (homDualModule T)

local instance homDualSourceAction : Module (MulOpposite (Bₖ).A) (Eₖ).M := (Eₖ).rmodule
local instance homDualTargetAction : Module (MulOpposite (Bₖ).A) (Sₖ).M := (Sₖ).rmodule

private def pureDual (r : k) (f : (S).M) : (Eₖ).M := ⟨r ⊗ₜ[ℤ] ⟨f⟩⟩

private def scaledDual (C : HomDualComparison k T) {p : ℤ} (r : k) (f : (S).grading p) :
    (Sₖ).grading p :=
  ⟨C.map (pureDual k r f.1), C.map_grading _ _ (BaseDGModCarrier.tmul_mem_grading r f.2)⟩

private def scaledCoeff {n : ℤ} (c : k) (b : B.grading n) : (Bₖ).grading n :=
  ⟨c ⊗ₜ[ℤ] ⟨b.1⟩, BaseDGACarrier.tmul_mem_grading c b.2⟩

private lemma scaledDual_eval (C : HomDualComparison k T) {p : ℤ}
    (r : k) (f : (S).grading p) (s : k) (t : T.rightModule.M) :
    dualEval Tₖ (scaledDual k C r f) ⟨s ⊗ₜ[ℤ] ⟨t⟩⟩ = (r * s) ⊗ₜ[ℤ] ⟨dualEval T f t⟩ :=
  C.eval_tmul p r f s t

set_option backward.isDefEq.respectTransparency false in
private lemma HomDualComparison.map_right_pure (C : HomDualComparison k T) {n p : ℤ}
    (c r : k) (b : B.grading n) (f : (S).grading p) :
    C.map (MulOpposite.op (scaledCoeff k c b).1 • pureDual k r f.1) =
      MulOpposite.op (scaledCoeff k c b).1 • C.map (pureDual k r f.1) := by
  have hsource : MulOpposite.op (scaledCoeff k c b).1 • pureDual k r f.1 =
      pureDual k (c * r) (dualRightSmul T b f).1 :=
    BaseDGModCarrier.op_tmul_smul_tmul c r b.1 f.1
  rw [hsource]
  change (scaledDual k C (c * r) (dualRightSmul T b f)).1 =
    (dualRightSmul Tₖ (scaledCoeff k c b) (scaledDual k C r f)).1
  apply dualEval_ext_on_tmul k
  intro s t
  rw [scaledDual_eval, dualEval_right, dualEval_right]
  have hact : SquareZeroExtCarrier.leftAct (J := Tₖ) (scaledCoeff k c b).1 ⟨s ⊗ₜ[ℤ] ⟨t⟩⟩ =
      ⟨(c * s) ⊗ₜ[ℤ] ⟨SquareZeroExtCarrier.leftAct (J := T) b.1 t⟩⟩ :=
    (baseChangeBimodule_leftActionTotal k T _ _).trans (baseChangeLeftAct_tmul k T c s b.1 t)
  rw [hact, scaledDual_eval]
  rw [mul_left_comm r c s, ← mul_assoc]

set_option backward.isDefEq.respectTransparency false in
private lemma HomDualComparison.map_left_pure (C : HomDualComparison k T) {n p : ℤ}
    (c r : k) (b : B.grading n) (f : (S).grading p) :
    C.map (SquareZeroExtCarrier.leftAct (J := baseChangeBimodule k (homDualBimodule T))
        (scaledCoeff k c b).1 (pureDual k r f.1)) =
      SquareZeroExtCarrier.leftAct (J := homDualBimodule Tₖ)
        (scaledCoeff k c b).1 (C.map (pureDual k r f.1)) := by
  have hsource : SquareZeroExtCarrier.leftAct (J := baseChangeBimodule k (homDualBimodule T))
        (scaledCoeff k c b).1 (pureDual k r f.1) =
      pureDual k (c * r) (homDualSmul T b f).1 := by
    refine (baseChangeBimodule_leftActionTotal k (homDualBimodule T) _ _).trans ?_
    refine (baseChangeLeftAct_tmul k (homDualBimodule T) c r b.1 f.1).trans ?_
    have hact : SquareZeroExtCarrier.leftAct (J := homDualBimodule T) b.1 f.1 =
        (homDualSmul T b f).1 :=
      SquareZeroExtCarrier.leftAct_homogeneous_eq (J := homDualBimodule T) b f
    exact congrArg (pureDual k (c * r)) hact
  rw [hsource]
  have htarget : SquareZeroExtCarrier.leftAct (J := homDualBimodule Tₖ)
      (scaledCoeff k c b).1 (C.map (pureDual k r f.1)) =
      (homDualSmul Tₖ (scaledCoeff k c b) (scaledDual k C r f)).1 :=
    SquareZeroExtCarrier.leftAct_homogeneous_eq (J := homDualBimodule Tₖ)
      (scaledCoeff k c b) (scaledDual k C r f)
  refine Eq.trans ?_ htarget.symm
  change (scaledDual k C (c * r) (homDualSmul T b f)).1 =
    (homDualSmul Tₖ (scaledCoeff k c b) (scaledDual k C r f)).1
  apply dualEval_ext_on_tmul k
  intro s t
  rw [scaledDual_eval, dualEval_left, dualEval_left, scaledDual_eval]
  change (c * r * s) ⊗ₜ[ℤ] (⟨b.1 * dualEval T f t⟩ : AsRing B.A) =
    (c ⊗ₜ[ℤ] (⟨b.1⟩ : AsRing B.A)) * ((r * s) ⊗ₜ[ℤ] ⟨dualEval T f t⟩)
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
private lemma HomDualComparison.map_d_pure (C : HomDualComparison k T) {p : ℤ}
    (r : k) (f : (S).grading p) :
    C.map ((Eₖ).d (pureDual k r f.1)) = (Sₖ).d (C.map (pureDual k r f.1)) := by
  have hsource : (Eₖ).d (pureDual k r f.1) = pureDual k r ((S).gradedDifferential p f).1 :=
    BaseDGModCarrier.diff_tmul r f.1
  rw [hsource]
  change (scaledDual k C r ((S).gradedDifferential p f)).1 =
    ((Sₖ).gradedDifferential p (scaledDual k C r f)).1
  apply dualEval_ext_on_tmul k
  intro s t
  rw [scaledDual_eval, dualEval_d, dualEval_d, scaledDual_eval, dga_int_smul_eq_zsmul]
  change (r * s) ⊗ₜ[ℤ] (⟨B.d (dualEval T f t) - gradedSign ℤ p • dualEval T f (T.rightModule.d t)⟩ :
        AsRing B.A) =
    BaseDGACarrier.diff k B ((r * s) ⊗ₜ[ℤ] ⟨dualEval T f t⟩) -
      gradedSign k p •
        (dualEval Tₖ (scaledDual k C r f) (BaseDGModCarrier.diff k T.rightModule ⟨s ⊗ₜ[ℤ] ⟨t⟩⟩))
  rw [BaseDGACarrier.diff_tmul, BaseDGModCarrier.diff_tmul, scaledDual_eval]
  have hsign : ((gradedSign ℤ p : ℤ) : k) = gradedSign k p := by simp [gradedSign]
  let y : AsRing B.A := ⟨dualEval T f (T.rightModule.d t)⟩
  have hwrap : (⟨B.d (dualEval T f t) - gradedSign ℤ p • dualEval T f (T.rightModule.d t)⟩ :
      AsRing B.A) = ⟨B.d (dualEval T f t)⟩ - gradedSign ℤ p • y := by
    apply AsRing.ext
    change B.d (dualEval T f t) - gradedSign ℤ p • dualEval T f (T.rightModule.d t) =
      B.d (dualEval T f t) - (gradedSign ℤ p) • y.val
    rfl
  rw [hwrap, TensorProduct.tmul_sub, TensorProduct.tmul_smul, ← Int.cast_smul_eq_zsmul k, hsign]

/-- Induction over the scalar extension, using pure tensors with a homogeneous
integral second factor. -/
private theorem baseChangeAlgebra_induction
    (Q : (Bₖ).A → Prop) (q0 : Q 0)
    (qadd : ∀ a b, Q a → Q b → Q (a + b))
    (qtmul : ∀ (n : ℤ) (r : k) (a : B.grading n), Q (r ⊗ₜ[ℤ] ⟨a.1⟩))
    (a : (Bₖ).A) : Q a := by
  induction a using DirectSum.Decomposition.inductionOn (Bₖ).grading with
  | zero => exact q0
  | add a b ha hb => exact qadd a b ha hb
  | @homogeneous n a =>
    rcases a.2 with ⟨w, hw⟩
    rw [← hw]
    clear a hw
    induction w using TensorProduct.inductionOn with
    | tmul r a => exact qtmul n r a.val
    | add x y hx hy =>
      rw [map_add]
      exact qadd _ _ hx hy

private theorem baseChangeModule_induction (M : DifferentialGradedModule.{0, 0, 0} B)
    (Q : BaseDGModCarrier k M → Prop) (q0 : Q 0)
    (qadd : ∀ x y, Q x → Q y → Q (x + y))
    (qtmul : ∀ (n : ℤ) (r : k) (x : M.grading n), Q ⟨r ⊗ₜ[ℤ] ⟨x.1⟩⟩)
    (x : BaseDGModCarrier k M) : Q x := by
  induction x using DirectSum.Decomposition.inductionOn (BaseDGModCarrier.grading k M) with
  | zero => exact q0
  | add x y hx hy => exact qadd x y hx hy
  | @homogeneous n x =>
    rcases x.2 with ⟨w, hw⟩
    rw [← hw]
    clear x hw
    induction w using TensorProduct.inductionOn with
    | tmul r x => exact qtmul n r x.val
    | add x y hx hy =>
      rw [map_add]
      exact qadd _ _ hx hy

set_option backward.isDefEq.respectTransparency false in
private theorem HomDualComparison.map_right (C : HomDualComparison k T)
    (a : (Bₖ).A) (f : (Eₖ).M) :
    C.map (MulOpposite.op a • f) = MulOpposite.op a • C.map f := by
  refine baseChangeAlgebra_induction k (fun a ↦
    C.map (MulOpposite.op a • f) = MulOpposite.op a • C.map f) ?_ ?_ ?_ a
  · simp
  · intro a b ha hb
    simp only [MulOpposite.op_add, add_smul, map_add, ha, hb]
  · intro n c b
    refine baseChangeModule_induction k (S) (fun f ↦
      C.map (MulOpposite.op (scaledCoeff k c b).1 • f) =
        MulOpposite.op (scaledCoeff k c b).1 • C.map f) ?_ ?_ ?_ f
    · simp
    · intro x y hx hy
      simp only [smul_add, map_add, hx, hy]
    · intro p r f
      exact C.map_right_pure k c r b f

set_option backward.isDefEq.respectTransparency false in
private theorem HomDualComparison.map_left (C : HomDualComparison k T)
    (a : (Bₖ).A) (f : (Eₖ).M) :
    C.map (SquareZeroExtCarrier.leftAct (J := baseChangeBimodule k (homDualBimodule T)) a f) =
      SquareZeroExtCarrier.leftAct (J := homDualBimodule Tₖ) a (C.map f) := by
  refine baseChangeAlgebra_induction k (fun a ↦
    C.map (SquareZeroExtCarrier.leftAct (J := baseChangeBimodule k (homDualBimodule T)) a f) =
      SquareZeroExtCarrier.leftAct (J := homDualBimodule Tₖ) a (C.map f)) ?_ ?_ ?_ a
  · simp only [SquareZeroExtCarrier.leftAct_zero_left, map_zero]
  · intro a b ha hb
    rw [SquareZeroExtCarrier.leftAct_add_left (J := baseChangeBimodule k (homDualBimodule T)),
      SquareZeroExtCarrier.leftAct_add_left (J := homDualBimodule Tₖ), map_add, ha, hb]
  · intro n c b
    refine baseChangeModule_induction k (S) (fun f ↦
      C.map (SquareZeroExtCarrier.leftAct (J := baseChangeBimodule k (homDualBimodule T))
        (scaledCoeff k c b).1 f) =
        SquareZeroExtCarrier.leftAct (J := homDualBimodule Tₖ) (scaledCoeff k c b).1
          (C.map f)) ?_ ?_ ?_ f
    · simp only [SquareZeroExtCarrier.leftAct_zero_right, map_zero]
    · intro x y hx hy
      rw [SquareZeroExtCarrier.leftAct_add_right (J := baseChangeBimodule k (homDualBimodule T)),
        map_add, map_add, SquareZeroExtCarrier.leftAct_add_right (J := homDualBimodule Tₖ), hx, hy]
    · intro p r f
      exact C.map_left_pure k c r b f

set_option backward.isDefEq.respectTransparency false in
private theorem HomDualComparison.map_d (C : HomDualComparison k T) (f : (Eₖ).M) :
    C.map ((Eₖ).d f) = (Sₖ).d (C.map f) := by
  refine baseChangeModule_induction k (S) (fun f ↦
    C.map ((Eₖ).d f) = (Sₖ).d (C.map f)) ?_ ?_ ?_ f
  · simp
  · intro x y hx hy
    simp only [map_add, hx, hy]
  · intro p r f
    exact C.map_d_pure k r f

private def HomDualComparison.degreeMap (C : HomDualComparison k T) (p : ℤ) :
    (Eₖ).grading p →ₗ[k] (Sₖ).grading p :=
  (C.map.comp ((Eₖ).grading p).subtype).codRestrict _ fun f ↦ C.map_grading p f.1 f.2

section FiniteBasis

variable {D : FiniteDirectedDGA ℤ} {T : Bimodule D.toDGA D.toDGA}
variable (db : FiniteVertexDualBasis D T)

private def dualGenerator (i : Fin db.m) : (homDualModule T).grading (db.sh i) :=
  ((homDualPresentation T).homogeneousEquiv (db.sh i)).symm (db.φ i)

private theorem dualGenerator_eval (i : Fin db.m) (t : T.rightModule.M) :
    dualEval T (dualGenerator db i) t = (db.φ i).val t :=
  congrArg (fun f : HomogeneousMap D.toDGA T.rightModule (regularModule D.toDGA) (db.sh i) ↦
    f.val t) (((homDualPresentation T).homogeneousEquiv (db.sh i)).apply_symm_apply _)

private def degreeEvaluation (p : ℤ) (x : (baseChangeBimodule k T).rightModule.M) :
    (homDualModule (baseChangeBimodule k T)).grading p →ₗ[k] (baseChangeDGA k D.toDGA).A :=
  { toFun := fun f ↦ dualEval (baseChangeBimodule k T) f x
    map_add' := fun f g ↦ congrArg (fun h ↦ h.val x)
      (map_add ((homDualPresentation (baseChangeBimodule k T)).homogeneousEquiv p) f g)
    map_smul' := fun c f ↦ congrArg (fun h ↦ h.val x)
      (map_smul ((homDualPresentation (baseChangeBimodule k T)).homogeneousEquiv p) c f) }

private def leftAt {R : Type} [CommRing R]
    {A : DifferentialGradedAlgebra.{0, 0} R} (J : Bimodule A A) (x : J.rightModule.M) :
    A.A →ₗ[R] J.rightModule.M :=
  (leftActionTotal _ _ _ J.leftAction.val).flip x

private def dualInverse (p : ℤ) :
    (homDualModule (baseChangeBimodule k T)).grading p →ₗ[k]
      (baseChangeDGMod k (homDualModule T)).M :=
  ∑ i : Fin db.m,
    (leftAt (baseChangeBimodule k (homDualBimodule T))
      (pureDual k 1 (dualGenerator db i).1)).comp
        (degreeEvaluation k p ⟨1 ⊗ₜ[ℤ] ⟨db.δ i⟩⟩)

set_option backward.isDefEq.respectTransparency false in
private theorem dualInverse_apply (p : ℤ) (f : (homDualModule (baseChangeBimodule k T)).grading p) :
    dualInverse k db p f =
      ∑ i : Fin db.m, SquareZeroExtCarrier.leftAct (J := baseChangeBimodule k (homDualBimodule T))
        (dualEval (baseChangeBimodule k T) f ⟨1 ⊗ₜ[ℤ] ⟨db.δ i⟩⟩)
        (pureDual k 1 (dualGenerator db i).1) := by
  unfold dualInverse
  exact LinearMap.sum_apply _ _ _

set_option backward.isDefEq.respectTransparency false in
private theorem HomDualComparison.leftInverse_degree (C : HomDualComparison k T) (p : ℤ)
    (f : (baseChangeDGMod k (homDualModule T)).grading p) :
    dualInverse k db p (C.degreeMap k p f) = f.1 := by
  let e := BaseDGModCarrier.gradingEquiv (R := k) (M := homDualModule T) p
  obtain ⟨x, rfl⟩ := e.surjective f
  let F := ((dualInverse k db p).comp (C.degreeMap k p)).comp e.toLinearMap
  let G := ((baseChangeDGMod k (homDualModule T)).grading p).subtype.comp e.toLinearMap
  have hFG : F = G := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro r h
    let g := h.val
    change dualInverse k db p (scaledDual k C r g) = pureDual k r g.1
    rw [dualInverse_apply]
    have hrow (i : Fin db.m) :
        SquareZeroExtCarrier.leftAct (J := baseChangeBimodule k (homDualBimodule T))
          (dualEval (baseChangeBimodule k T) (scaledDual k C r g) ⟨1 ⊗ₜ[ℤ] ⟨db.δ i⟩⟩)
          (pureDual k 1 (dualGenerator db i).1) =
        pureDual k r (SquareZeroExtCarrier.leftAct (J := homDualBimodule T)
          (dualEval T g (db.δ i)) (dualGenerator db i).1) := by
      have h := (scaledDual_eval k C r g 1 (db.δ i)).trans
        (congrArg (fun c : k ↦ c ⊗ₜ[ℤ] (⟨dualEval T g (db.δ i)⟩ : AsRing D.toDGA.A)) (mul_one r))
      rw [h]
      refine (baseChangeBimodule_leftActionTotal k (homDualBimodule T) _ _).trans ?_
      change baseChangeLeftAct k (homDualBimodule T)
        (r ⊗ₜ[ℤ] ⟨dualEval T g (db.δ i)⟩) ⟨1 ⊗ₜ[ℤ] ⟨(dualGenerator db i).1⟩⟩ =
        ⟨r ⊗ₜ[ℤ] ⟨SquareZeroExtCarrier.leftAct (J := homDualBimodule T)
          (dualEval T g (db.δ i)) (dualGenerator db i).1⟩⟩
      rw [baseChangeLeftAct_tmul, mul_one]
    refine (Finset.sum_congr rfl (fun i _ ↦ hrow i)).trans ?_
    let ψ : (homDualModule T).M →+ (baseChangeDGMod k (homDualModule T)).M :=
      { toFun := pureDual k r
        map_zero' := by change (⟨r ⊗ₜ[ℤ] (0 : AsAb (homDualModule T).M)⟩ :
            BaseDGModCarrier k (homDualModule T)) = 0
                        exact BaseDGModCarrier.ext (TensorProduct.tmul_zero _ _)
        map_add' := fun x y ↦ BaseDGModCarrier.ext (TensorProduct.tmul_add _ _ _) }
    change ∑ i : Fin db.m, ψ (SquareZeroExtCarrier.leftAct (J := homDualBimodule T)
      (dualEval T g (db.δ i)) (dualGenerator db i).1) = ψ g.1
    rw [← map_sum]
    congr 1
    have hact (i : Fin db.m) :
        SquareZeroExtCarrier.leftAct (J := homDualBimodule T)
            (dualEval T g (db.δ i)) (dualGenerator db i).1 =
          (homDualSmul T
            (⟨dualEval T g (db.δ i), by
              simpa only [add_comm (-db.sh i) p] using
                ((homDualPresentation T).homogeneousEquiv p g).property.1 (-db.sh i)
                  (db.δ i) (db.δ_mem i)⟩ : D.toDGA.grading (p + -db.sh i))
            (dualGenerator db i)).1 :=
      SquareZeroExtCarrier.leftAct_homogeneous_eq (J := homDualBimodule T)
        (⟨dualEval T g (db.δ i), by
          simpa only [add_comm (-db.sh i) p] using
            ((homDualPresentation T).homogeneousEquiv p g).property.1 (-db.sh i)
              (db.δ i) (db.δ_mem i)⟩ : D.toDGA.grading (p + -db.sh i)) (dualGenerator db i)
    exact (Finset.sum_congr rfl (fun i _ ↦ hact i)).trans (homDual_expand_of_dualBasis db g).symm
  exact LinearMap.congr_fun hFG x

private def coefficient (p : ℤ) (f : (homDualModule (baseChangeBimodule k T)).grading p)
    (i : Fin db.m) : (baseChangeDGA k D.toDGA).grading (p + -db.sh i) :=
  ⟨dualEval (baseChangeBimodule k T) f ⟨1 ⊗ₜ[ℤ] ⟨db.δ i⟩⟩, by
    simpa only [add_comm (-db.sh i) p] using
      ((homDualPresentation (baseChangeBimodule k T)).homogeneousEquiv p f).property.1
        (-db.sh i) _ (BaseDGModCarrier.tmul_mem_grading (1 : k) (db.δ_mem i))⟩

set_option backward.isDefEq.respectTransparency false in
private lemma dualInverse_mem (p : ℤ) (f : (homDualModule (baseChangeBimodule k T)).grading p) :
    dualInverse k db p f ∈ (baseChangeDGMod k (homDualModule T)).grading p := by
  rw [dualInverse_apply]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  have h := SquareZeroExtCarrier.leftAct_mem_grading
    (J := baseChangeBimodule k (homDualBimodule T)) (coefficient k db p f i).2
    (BaseDGModCarrier.tmul_mem_grading (1 : k) (dualGenerator db i).2)
  have hp : p + -db.sh i + db.sh i = p := by omega
  rw [hp] at h
  exact h

private def pureModuleAddHom {A : DifferentialGradedAlgebra.{0, 0} ℤ}
    (M : DifferentialGradedModule.{0, 0, 0} A) (s : k) :
    M.M →+ BaseDGModCarrier k M where
  toFun t := ⟨s ⊗ₜ[ℤ] ⟨t⟩⟩
  map_zero' := BaseDGModCarrier.ext (TensorProduct.tmul_zero _ _)
  map_add' _ _ := BaseDGModCarrier.ext (TensorProduct.tmul_add _ _ _)

set_option backward.isDefEq.respectTransparency false in
private lemma eval_scaledBasis (p : ℤ) (f : (homDualModule (baseChangeBimodule k T)).grading p)
    (s : k) (t : T.rightModule.M) :
    dualEval (baseChangeBimodule k T) f ⟨s ⊗ₜ[ℤ] ⟨t⟩⟩ =
      ∑ i : Fin db.m, (coefficient k db p f i).1 * (s ⊗ₜ[ℤ] ⟨(db.φ i).val t⟩) := by
  let N := (baseChangeBimodule k T).rightModule
  let _ : Module (MulOpposite (baseChangeDGA k D.toDGA).A) N.M := N.rmodule
  let a (i : Fin db.m) : (baseChangeDGA k D.toDGA).A := s ⊗ₜ[ℤ] ⟨(db.φ i).val t⟩
  let x (i : Fin db.m) : N.M := ⟨1 ⊗ₜ[ℤ] ⟨db.δ i⟩⟩
  let ψ : T.rightModule.M →+ N.M := pureModuleAddHom k T.rightModule s
  have hs : ψ t = ∑ i : Fin db.m, MulOpposite.op (a i) • x i := by
    refine (congrArg ψ (db.recon t)).trans ((map_sum ψ _ _).trans ?_)
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ψ (rightMulLin T.rightModule ((db.φ i).val t) (db.δ i)) =
      MulOpposite.op (s ⊗ₜ[ℤ] (⟨(db.φ i).val t⟩ : AsRing D.toDGA.A)) •
        (⟨1 ⊗ₜ[ℤ] ⟨db.δ i⟩⟩ : BaseDGModCarrier k T.rightModule)
    rw [BaseDGModCarrier.op_tmul_smul_tmul, mul_one]
    rfl
  let e := dualEval (baseChangeBimodule k T) f
  change e (ψ t) = _
  rw [hs, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact ((homDualPresentation (baseChangeBimodule k T)).homogeneousEquiv p f).property.2 (a i) (x i)

set_option backward.isDefEq.respectTransparency false in
private lemma dualEval_congr_degree {R : Type} [CommRing R]
    {A : DifferentialGradedAlgebra.{0, 0} R} (V : Bimodule A A)
    {p q : ℤ} (hpq : p = q)
    (g : (homDualModule V).grading p) (h : (homDualModule V).grading q)
    (hval : g.1 = h.1) (x : V.rightModule.M) :
    dualEval V g x = dualEval V h x := by
  subst q
  rw [Subtype.ext hval]

set_option backward.isDefEq.respectTransparency false in
private lemma HomDualComparison.rightInverse_degree (C : HomDualComparison k T)
    (p : ℤ) (f : (homDualModule (baseChangeBimodule k T)).grading p) :
    C.degreeMap k p ⟨dualInverse k db p f, dualInverse_mem k db p f⟩ = f := by
  let a := coefficient k db p f
  let g (i : Fin db.m) := scaledDual k C 1 (dualGenerator db i)
  let y (i : Fin db.m) := homDualSmul (baseChangeBimodule k T) (a i) (g i)
  let z (i : Fin db.m) : (homDualModule (baseChangeBimodule k T)).grading p :=
    ⟨(y i).1, by simpa only [show db.sh i + (p + -db.sh i) = p by omega] using (y i).2⟩
  have hsum : C.degreeMap k p ⟨dualInverse k db p f, dualInverse_mem k db p f⟩ =
      ∑ i : Fin db.m, z i := by
    apply Subtype.ext
    change C.map (dualInverse k db p f) = _
    rw [dualInverse_apply, map_sum, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (C.map_left k (a i).1 (pureDual k 1 (dualGenerator db i).1)).trans
      (SquareZeroExtCarrier.leftAct_homogeneous_eq
        (J := homDualBimodule (baseChangeBimodule k T)) (a i) (g i))
  rw [hsum]
  apply Subtype.ext
  apply dualEval_ext_on_tmul k
  intro s t
  let x : (baseChangeBimodule k T).rightModule.M := ⟨s ⊗ₜ[ℤ] ⟨t⟩⟩
  change degreeEvaluation k p x (∑ i : Fin db.m, z i) = dualEval (baseChangeBimodule k T) f x
  rw [map_sum]
  refine (Finset.sum_congr rfl (fun i _ ↦ ?_)).trans (eval_scaledBasis k db p f s t).symm
  change dualEval (baseChangeBimodule k T) (z i) x = _
  refine (dualEval_congr_degree (baseChangeBimodule k T) (by omega) (z i) (y i) rfl x).trans ?_
  refine (dualEval_left (baseChangeBimodule k T) (a i) (g i) x).trans ?_
  congr 1
  have he := scaledDual_eval k C 1 (dualGenerator db i) s t
  rw [one_mul, dualGenerator_eval] at he
  exact he


set_option backward.isDefEq.respectTransparency false in
private lemma HomDualComparison.bijective_of_basis (C : HomDualComparison k T)
    (db : FiniteVertexDualBasis D T) :
    Function.Bijective C.map := by
  classical
  let E := baseChangeDGMod k (homDualModule T)
  let F := homDualModule (baseChangeBimodule k T)
  let e (p : ℤ) : E.grading p ≃ₗ[k] F.grading p :=
    LinearEquiv.ofBijective (C.degreeMap k p)
      ⟨fun f g h ↦ Subtype.ext
        ((C.leftInverse_degree k db p f).symm.trans
          ((congrArg (dualInverse k db p) h).trans (C.leftInverse_degree k db p g))),
        fun f ↦ ⟨⟨dualInverse k db p f, dualInverse_mem k db p f⟩,
          C.rightInverse_degree k db p f⟩⟩
  let eE := DirectSum.decomposeLinearEquiv E.grading
  let eF := DirectSum.decomposeLinearEquiv F.grading
  let d := DirectSum.congrLinearEquiv e
  let iso := (eE.trans d).trans eF.symm
  have heq (f : E.M) : C.map f = iso f := by
    apply eF.injective
    have h (x : E.M) : eF (iso x) = d (eE x) := eF.apply_symm_apply _
    rw [h]
    induction f using DirectSum.Decomposition.inductionOn E.grading with
    | zero => rw [C.map.map_zero, eF.map_zero, eE.map_zero, d.map_zero]
    | add x y hx hy => rw [C.map.map_add, eF.map_add, eE.map_add, d.map_add, hx, hy]
    | @homogeneous p f =>
      change eF ((e p f).1) = DirectSum.congrLinearEquiv e (eE f.1)
      dsimp only [eF, eE]
      rw [DirectSum.decomposeLinearEquiv_apply_coe, DirectSum.decomposeLinearEquiv_apply_coe,
        DirectSum.coe_congrLinearEquiv, DirectSum.lmap_lof]
      rfl
  have hc : (C.map : E.M → F.M) = iso := funext heq
  rw [hc]
  exact iso.bijective

end FiniteBasis

set_option backward.isDefEq.respectTransparency false in
private def HomDualComparison.rightHom (C : HomDualComparison k T) : (Eₖ) ⟶ (Sₖ) where
  toFun := C.map
  map_smul := fun f a ↦ C.map_right k a f
  map_grading := C.map_grading
  map_d := LinearMap.ext (C.map_d k)

set_option backward.isDefEq.respectTransparency false in
/-- For a finite vertex-cell right module, scalar extension of the Hom dual is strictly
isomorphic to the Hom dual after scalar extension, as a DG bimodule. -/
def baseChangeBimodule_homDual_iso (D : FiniteDirectedDGA ℤ) (T : Bimodule D.toDGA D.toDGA)
    (hT : D.HasFiniteVertexCell T.rightModule) :
    baseChangeBimodule k (homDualBimodule T) ≅ homDualBimodule (baseChangeBimodule k T) := by
  let C := HomDualComparison.of k T
  have hb : Function.Bijective (C.rightHom k).toFun := by
    obtain ⟨db⟩ := mkFiniteVertexDualBasis D T hT
    exact C.bijective_of_basis k db
  exact isoOfRightIso _ _ (dgModIsoOfBijective (C.rightHom k) hb) (C.map_left k)

/-- Derived tensor with the scalar extension of the integral Hom dual computes derived Hom
out of the extended bimodule. -/
def derivedTensor_baseChangeHomDual_iso_derivedHom (D : FiniteDirectedDGA ℤ)
    (T : Bimodule D.toDGA D.toDGA) (hT : D.HasFiniteVertexCell T.rightModule) :
    derivedTensorFunctor (baseChangeBimodule k (homDualBimodule T)) ≅
      (derivedHomData (baseChangeDGA k D.toDGA) (baseChangeDGA k D.toDGA)
        (baseChangeBimodule k T).rightModule (baseChangeBimodule k T).leftAction).functor :=
  derivedTensorIsoOfBimoduleIso (baseChangeBimodule_homDual_iso k D T hT) ≪≫
    derivedTensor_homDualBimodule_iso_derivedHom (baseChangeFD k D) (baseChangeBimodule k T)
      (baseChangeDGMod_hasFiniteVertexCell k D hT)

/-- Scalar extension of the integral Hom dual advances the fiberwise orbit, with
tensor by the extended finite-cell kernel as its left adjoint. -/
def baseChangeHomDualAdjunction (D : FiniteDirectedDGA ℤ)
    (T : Bimodule D.toDGA D.toDGA) (hT : D.HasFiniteVertexCell T.rightModule) :
    derivedTensorFunctor (baseChangeBimodule k T) ⊣
      derivedTensorFunctor (baseChangeBimodule k (homDualBimodule T)) :=
  (derivedTensorFunctor_adj_derivedHomFunctor (baseChangeBimodule k T)).ofNatIsoRight
    (derivedTensor_baseChangeHomDual_iso_derivedHom k D T hT).symm

/-- A forward identification with derived Hom and a backward identification with
derived tensor give an invertible returning counit on a mark with directly finite
endomorphisms. -/
theorem baseChangeHomDualAdjunction_counit_isIso (D : FiniteDirectedDGA ℤ)
    (T : Bimodule D.toDGA D.toDGA) (hT : D.HasFiniteVertexCell T.rightModule)
    {X Y : derivedCategory' (baseChangeDGA k D.toDGA)} [IsDedekindFiniteMonoid (End X)]
    (advance : (derivedHomData (baseChangeDGA k D.toDGA) (baseChangeDGA k D.toDGA)
      (baseChangeBimodule k T).rightModule (baseChangeBimodule k T).leftAction).functor.obj X ≅ Y)
    (back : (derivedTensorFunctor (baseChangeBimodule k T)).obj Y ≅ X) :
    IsIso ((baseChangeHomDualAdjunction k D T hT).counit.app X) :=
  counit_isIso_of_object_return (baseChangeHomDualAdjunction k D T hT) X
    ((derivedTensorFunctor (baseChangeBimodule k T)).mapIso
      ((derivedTensor_baseChangeHomDual_iso_derivedHom k D T hT).app X ≪≫ advance) ≪≫ back)

end HomDualBaseChange

end IntegralARC.Lift
