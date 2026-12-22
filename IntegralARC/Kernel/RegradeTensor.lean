module

public import IntegralARC.Kernel.RegradeBimodule
public import StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorBimoduleShift

/-! # Tensoring with the regraded regular bimodule -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory IntegralARC.Lift
open DifferentialGraded DifferentialGradedModule DifferentialGradedAlgebra DifferentialGraded.Bimodule

variable {R : Type} [CommRing R] (A : FiniteDirectedDGA R) (s : Fin A.numVertices → ℤ)

local notation "D" => A.toDGA
local notation "E" => FiniteDirectedDGA.toDGA (A.regradeEven s)
local notation "P" => regradeBimodule A s

variable (M : DifferentialGradedModule.{0, 0, 0} A.toDGA)

theorem regradeBimodule_total (a y : (D).A) :
    leftActionTotal (D) (E) (P).rightModule (P).leftAction.val a y = a * y := by
  induction a using DirectSum.Decomposition.inductionOn (D).grading with
  | zero => rw [map_zero, zero_mul]; rfl
  | add a b ha hb => rw [map_add, add_mul, ← ha, ← hb]; rfl
  | @homogeneous m a =>
    rw [leftActionTotal_apply (D) (E) _ _ m a]
    suffices ∀ z : (P).rightModule.M,
        totalizeCochain (E) (P).rightModule m ((P).leftAction.val.action m a) z =
          a.val * (show (D).A from z) from this y
    intro z
    induction z using DirectSum.Decomposition.inductionOn (P).rightModule.grading with
    | zero => exact (map_zero _).trans (mul_zero a.val).symm
    | add u v hu hv =>
      rw [map_add, hu, hv]
      exact (mul_add a.val (show (D).A from u) v).symm
    | @homogeneous n z =>
      exact (totalizeCochain_apply_of_eq (E) (P).rightModule m n (n + m) rfl
        ((P).leftAction.val.action m a) z).trans (regradeBimodule_action A s m n a z)

theorem regradeTensor_leibniz (p : ℤ) (x : M.grading p) (y : (D).A) :
    M.d (MulOpposite.op y • x.val) =
      MulOpposite.op y • M.d x.val +
        (p.negOnePow : ℤ) • (MulOpposite.op ((D).d y) • x.val) := by
  induction y using DirectSum.Decomposition.inductionOn (D).grading with
  | zero => simp
  | add u v hu hv =>
    simp only [MulOpposite.op_add, add_smul, map_add, hu, hv, smul_add]
    abel
  | @homogeneous q y => exact M.leibniz p q x.val y.val x.property y.property

/-- The right action respects the regraded degrees. -/
def regradeTensorPair : BalancedBilinearMap M (P) (A.regradeEvenMod s M) where
  toLinearMap := DifferentialGradedModule.rightActionBilinear M
  map_grading p q x y := by
    intro i
    let y' : (D).A := y.val
    change MulOpposite.op (A.idem i) • (MulOpposite.op y' • x.val) ∈ M.grading (p + q - 2 * s i)
    rw [← mul_smul, ← MulOpposite.op_mul, add_sub_assoc]
    exact M.smul_mem p (q - 2 * s i) x.val (y' * A.idem i) x.property (y.property i)
  map_d p x y := regradeTensor_leibniz A M p x y
  balance p q n x y a := by
    let y' : (D).A := y.val
    change MulOpposite.op y' • (MulOpposite.op a.val • x.val) = _
    rw [← mul_smul, ← MulOpposite.op_mul]
    exact congrArg (fun w : (D).A ↦ MulOpposite.op w • x.val)
      (regradeBimodule_action A s n q a y).symm
  map_right x y b := by
    let y' : (D).A := y
    let b' : (D).A := b
    change MulOpposite.op (y' * b') • x = MulOpposite.op b' • (MulOpposite.op y' • x)
    rw [MulOpposite.op_mul, mul_smul]

/-- Multiplication on pure tensors. -/
def regradeTensorHom : tensorObj (P) M ⟶ A.regradeEvenMod s M :=
  ((tensorDGFunctor (P)).universal M _ (regradeTensorPair A s M)).choose

theorem regradeTensorHom_pure (x : M.M) (y : (D).A) :
    (regradeTensorHom A s M).toFun ((tensorPure (P) M).toLinearMap x y) =
      MulOpposite.op y • x :=
  ((tensorDGFunctor (P)).universal M _ (regradeTensorPair A s M)).choose_spec.1 x y

theorem regradeTensor_balance (x : M.M) (y : (D).A) :
    (tensorPure (P) M).toLinearMap (MulOpposite.op y • x) (1 : (D).A) =
      (tensorPure (P) M).toLinearMap x y := by
  induction y using DirectSum.Decomposition.inductionOn (D).grading with
  | zero => rw [MulOpposite.op_zero, zero_smul, map_zero]; exact (map_zero ((tensorPure (P) M).toLinearMap x)).symm
  | add u v hu hv =>
    erw [MulOpposite.op_add, add_smul, map_add, LinearMap.add_apply, hu, hv]
    exact (map_add ((tensorPure (P) M).toLinearMap x) u v).symm
  | @homogeneous n a =>
    refine (tensorPure_balance_total (P) M a x (1 : (D).A)).trans ?_
    exact congrArg ((tensorPure (P) M).toLinearMap x)
      ((regradeBimodule_total A s a.val 1).trans (mul_one a.val))

theorem regradeTensorHom_bijective : Function.Bijective (regradeTensorHom A s M).toFun := by
  let g : (A.regradeEvenMod s M).M →ₗ[R] (tensorObj (P) M).M :=
    LinearMap.flip (tensorPure (P) M).toLinearMap (1 : (D).A)
  have h : g.comp (regradeTensorHom A s M).toFun = LinearMap.id := by
    apply tensorObj_linearMap_ext (P) M
    intro x y
    change g ((regradeTensorHom A s M).toFun ((tensorPure (P) M).toLinearMap x y)) = _
    erw [regradeTensorHom_pure]
    exact regradeTensor_balance A s M x y
  refine ⟨Function.LeftInverse.injective (g := g) (fun z ↦ LinearMap.congr_fun h z),
    fun z ↦ ⟨g z, ?_⟩⟩
  exact (regradeTensorHom_pure A s M z 1).trans (one_smul (D).Aᵐᵒᵖ (show M.M from z))

/-- Even regrading as a tensor functor. -/
def regradeTensorIso : tensorObj (P) M ≅ A.regradeEvenMod s M :=
  dgModIsoOfBijective (regradeTensorHom A s M) (regradeTensorHom_bijective A s M)

theorem regradeTensor_natural {X Y : DifferentialGradedModule.{0, 0, 0} (D)} (f : X ⟶ Y) :
    tensorModuleHom (D) (E) (P) f ≫ (regradeTensorIso A s Y).hom =
      (regradeTensorIso A s X).hom ≫ (A.regradeEvenFunctor s).map f := by
  refine tensorObj_hom_ext' (P) X _ _ fun x y ↦ ?_
  suffices ∀ z : (D).A, (regradeTensorHom A s Y).toFun
      (((tensorCompFunctor (P)).map f).toFun (((tensorDGFunctor (P)).pure X).toLinearMap x z)) =
      f.toFun ((regradeTensorHom A s X).toFun (((tensorDGFunctor (P)).pure X).toLinearMap x z))
      from this y
  intro z
  erw [tensorCompFunctor_map_pure']
  exact (regradeTensorHom_pure A s Y (f.toFun x) z).trans
    ((f.map_smul x z).symm.trans (congrArg f.toFun (regradeTensorHom_pure A s X x z).symm))

end IntegralARC.Kernel
