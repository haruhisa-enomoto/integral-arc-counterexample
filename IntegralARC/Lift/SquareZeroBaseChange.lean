module

public import IntegralARC.Lift.CellBaseChange
public import IntegralARC.Line.LineMap
public import Mathlib.LinearAlgebra.TensorProduct.Prod

/-! # Base change of the square-zero extension -/

@[expose] public noncomputable section

open DifferentialGraded DifferentialGradedModule IntegralARC.Line
open TensorProduct

namespace IntegralARC.Lift

variable (R : Type) [CommRing R]
variable (B : DifferentialGradedAlgebra.{0, 0} ℤ) (J : Bimodule B B)

def integralSquareZeroCoordinates :
    AsRing (squareZeroExt B J).A ≃ₗ[ℤ] AsRing B.A × AsAb J.rightModule.M :=
  AddEquiv.toIntLinearEquiv
    { toFun := fun x ↦ (⟨x.val.fst⟩, ⟨x.val.snd⟩)
      invFun := fun x ↦ ⟨⟨x.1.val, x.2.val⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }

/-- The two summands of a square-zero extension specialize independently. -/
def baseChangeSquareZeroLinearEquiv :
    (baseChangeDGA R (squareZeroExt B J)).A ≃ₗ[R]
      (squareZeroExt (baseChangeDGA R B) (baseChangeBimodule R J)).A :=
  let coordinateEquiv :
      (BaseDGACarrier R B × BaseDGModCarrier R J.rightModule) ≃ₗ[R]
        SquareZeroExtCarrier (baseChangeDGA R B) (baseChangeBimodule R J) :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun x ↦ (x.fst, x.snd)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  (AlgebraTensorModule.congr (LinearEquiv.refl R R) (integralSquareZeroCoordinates B J)).trans
    ((TensorProduct.prodRight ℤ R R (AsRing B.A) (AsAb J.rightModule.M)).trans
      (((LinearEquiv.refl R _).prodCongr
        (BaseDGModCarrier.toTensorEquiv (R := R) (M := J.rightModule)).symm).trans coordinateEquiv))

@[simp]
theorem baseChangeSquareZeroLinearEquiv_tmul (r : R) (b : B.A) (j : J.rightModule.M) :
    baseChangeSquareZeroLinearEquiv R B J (r ⊗ₜ[ℤ] ⟨⟨b, j⟩⟩) =
      ⟨r ⊗ₜ[ℤ] ⟨b⟩, ⟨r ⊗ₜ[ℤ] ⟨j⟩⟩⟩ := by
  simp [baseChangeSquareZeroLinearEquiv, integralSquareZeroCoordinates]
  rfl

/-- Specializing the coefficient ring commutes with the square-zero multiplication. -/
def baseChangeSquareZeroAlgEquiv :
    (baseChangeDGA R (squareZeroExt B J)).A ≃ₐ[R]
      (squareZeroExt (baseChangeDGA R B) (baseChangeBimodule R J)).A :=
  AlgEquiv.ofLinearEquiv (baseChangeSquareZeroLinearEquiv R B J) (by
    intro x y
    induction x using TensorProduct.inductionOn with
    | add x₁ x₂ h₁ h₂ => rw [add_mul, map_add, map_add, add_mul, h₁, h₂]
    | tmul r x =>
      induction y using TensorProduct.inductionOn with
      | add y₁ y₂ h₁ h₂ => rw [mul_add, map_add, map_add, mul_add, h₁, h₂]
      | tmul s y =>
        rcases x with ⟨⟨b, j⟩⟩
        rcases y with ⟨⟨b', j'⟩⟩
        rw [Algebra.TensorProduct.tmul_mul_tmul]
        change baseChangeSquareZeroLinearEquiv R B J
            ((r * s) ⊗ₜ[ℤ] ⟨⟨b * b', SquareZeroExtCarrier.leftAct b j' + MulOpposite.op b' • j⟩⟩) = _
        rw [baseChangeSquareZeroLinearEquiv_tmul, baseChangeSquareZeroLinearEquiv_tmul,
          baseChangeSquareZeroLinearEquiv_tmul]
        apply SquareZeroExtCarrier.ext
        · change (r * s) ⊗ₜ[ℤ] (⟨b * b'⟩ : AsRing B.A) =
            (r ⊗ₜ[ℤ] (⟨b⟩ : AsRing B.A)) * (s ⊗ₜ[ℤ] ⟨b'⟩)
          rw [Algebra.TensorProduct.tmul_mul_tmul]
          rfl
        · let left : BaseDGModCarrier R J.rightModule :=
            SquareZeroExtCarrier.leftAct (J := baseChangeBimodule R J) (r ⊗ₜ[ℤ] ⟨b⟩) ⟨s ⊗ₜ[ℤ] ⟨j'⟩⟩
          have hleft : left = ⟨(r * s) ⊗ₜ[ℤ] ⟨SquareZeroExtCarrier.leftAct b j'⟩⟩ :=
            (baseChangeBimodule_leftActionTotal R J _ _).trans (baseChangeLeftAct_tmul R J r s b j')
          change (⟨(r * s) ⊗ₜ[ℤ]
              ⟨SquareZeroExtCarrier.leftAct (J := J) b j' + MulOpposite.op b' • j⟩⟩ :
              BaseDGModCarrier R J.rightModule) =
            left + MulOpposite.op (s ⊗ₜ[ℤ] (⟨b'⟩ : AsRing B.A)) • (⟨r ⊗ₜ[ℤ] ⟨j⟩⟩ : BaseDGModCarrier R J.rightModule)
          rw [hleft]
          have hright := BaseDGModCarrier.op_tmul_smul_tmul (M := J.rightModule) s r b' j
          rw [show s * r = r * s from mul_comm s r] at hright
          rw [hright]
          apply BaseDGModCarrier.ext
          exact TensorProduct.tmul_add _ _ _)

@[simp]
theorem baseChangeSquareZeroAlgEquiv_tmul (r : R) (b : B.A) (j : J.rightModule.M) :
    baseChangeSquareZeroAlgEquiv R B J (r ⊗ₜ[ℤ] ⟨⟨b, j⟩⟩) =
      ⟨r ⊗ₜ[ℤ] ⟨b⟩, ⟨r ⊗ₜ[ℤ] ⟨j⟩⟩⟩ :=
  baseChangeSquareZeroLinearEquiv_tmul R B J r b j

/-- The base-change equivalence intertwines the componentwise differentials. -/
theorem baseChangeSquareZeroAlgEquiv_d (x : (baseChangeDGA R (squareZeroExt B J)).A) :
    baseChangeSquareZeroAlgEquiv R B J ((baseChangeDGA R (squareZeroExt B J)).d x) =
      (squareZeroExt (baseChangeDGA R B) (baseChangeBimodule R J)).d
        (baseChangeSquareZeroAlgEquiv R B J x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r x =>
    rcases x with ⟨⟨b, j⟩⟩
    change baseChangeSquareZeroAlgEquiv R B J (BaseDGACarrier.diff R (squareZeroExt B J)
        (r ⊗ₜ[ℤ] ⟨⟨b, j⟩⟩)) = _
    rw [BaseDGACarrier.diff_tmul]
    change baseChangeSquareZeroAlgEquiv R B J (r ⊗ₜ[ℤ] ⟨⟨B.d b, J.rightModule.d j⟩⟩) = _
    rw [baseChangeSquareZeroAlgEquiv_tmul, baseChangeSquareZeroAlgEquiv_tmul]
    apply SquareZeroExtCarrier.ext
    · exact (BaseDGACarrier.diff_tmul r b).symm
    · exact (BaseDGModCarrier.diff_tmul r j).symm

/-- The fieldwise square-zero grading is the scalar extension of the integral grading. -/
theorem baseChangeSquareZeroAlgEquiv_grading (n : ℤ)
    (x : (baseChangeDGA R (squareZeroExt B J)).A) :
    baseChangeSquareZeroAlgEquiv R B J x ∈
      (squareZeroExt (baseChangeDGA R B) (baseChangeBimodule R J)).grading n ↔
      x ∈ (baseChangeDGA R (squareZeroExt B J)).grading n := by
  let A := baseChangeDGA R (squareZeroExt B J)
  let C := squareZeroExt (baseChangeDGA R B) (baseChangeBimodule R J)
  let e : A.A ≃ₐ[R] C.A := baseChangeSquareZeroAlgEquiv R B J
  let : DirectSum.Decomposition A.grading := A.gradedAlg.toDecomposition
  let : DirectSum.Decomposition C.grading := C.gradedAlg.toDecomposition
  have forward (m : ℤ) (y : A.A) (hy : y ∈ A.grading m) : e y ∈ C.grading m := by
    rcases hy with ⟨z, rfl⟩
    change e (BaseDGACarrier.inclR R (squareZeroExt B J) m z) ∈ C.grading m
    induction z using TensorProduct.inductionOn with
    | add z w hz hw =>
      rw [map_add, map_add]
      exact add_mem hz hw
    | tmul r a =>
      rcases a with ⟨⟨⟨b, j⟩, ha⟩⟩
      change baseChangeSquareZeroAlgEquiv R B J (r ⊗ₜ[ℤ] ⟨⟨b, j⟩⟩) ∈ C.grading m
      rw [baseChangeSquareZeroAlgEquiv_tmul]
      exact ⟨BaseDGACarrier.tmul_mem_grading r ha.1, BaseDGModCarrier.tmul_mem_grading r ha.2⟩
  have project (y : A.A) :
      e ((DirectSum.decompose A.grading y n : A.grading n) : A.A) =
        ((DirectSum.decompose C.grading (e y) n : C.grading n) : C.A) := by
    induction y using DirectSum.Decomposition.inductionOn A.grading with
    | zero => simp
    | add y z hy hz =>
      simp only [map_add, DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, hy, hz]
    | @homogeneous m y =>
      by_cases hm : m = n
      · subst m
        rw [DirectSum.decompose_of_mem_same A.grading y.2,
          DirectSum.decompose_of_mem_same C.grading (forward n y.1 y.2)]
      · rw [DirectSum.decompose_of_mem_ne A.grading y.2 hm,
          DirectSum.decompose_of_mem_ne C.grading (forward m y.1 y.2) hm, map_zero]
  change e x ∈ C.grading n ↔ x ∈ A.grading n
  refine ⟨fun h ↦ ?_, forward n x⟩
  have hx := project x
  rw [DirectSum.decompose_of_mem_same C.grading h] at hx
  exact e.injective hx ▸ (DirectSum.decompose A.grading x n).2

variable (P : DifferentialGradedModule.{0, 0, 0} B)

/-- Inflation and base change give the same underlying complex of coefficient modules. -/
def baseChangeInflateAddEquiv :
    (baseChangeDGMod R (SquareZeroExt.inflate B J P)).M ≃+
      (SquareZeroExt.inflate (baseChangeDGA R B) (baseChangeBimodule R J) (baseChangeDGMod R P)).M where
  toFun x := ⟨x.val⟩
  invFun x := ⟨x.val⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem baseChangeInflateAddEquiv_grading (n : ℤ)
    (x : (baseChangeDGMod R (SquareZeroExt.inflate B J P)).M)
    (hx : x ∈ (baseChangeDGMod R (SquareZeroExt.inflate B J P)).grading n) :
    baseChangeInflateAddEquiv R B J P x ∈
      (SquareZeroExt.inflate (baseChangeDGA R B) (baseChangeBimodule R J) (baseChangeDGMod R P)).grading n := by
  rcases hx with ⟨z, hz⟩
  exact ⟨z, BaseDGModCarrier.ext (congrArg
    (fun w : BaseDGModCarrier R (SquareZeroExt.inflate B J P) ↦ w.val) hz)⟩

theorem baseChangeInflateAddEquiv_d (x : (baseChangeDGMod R (SquareZeroExt.inflate B J P)).M) :
    baseChangeInflateAddEquiv R B J P ((baseChangeDGMod R (SquareZeroExt.inflate B J P)).d x) =
      (SquareZeroExt.inflate (baseChangeDGA R B) (baseChangeBimodule R J) (baseChangeDGMod R P)).d
        (baseChangeInflateAddEquiv R B J P x) := rfl

local instance sourceAction : Module (MulOpposite (baseChangeDGA R (squareZeroExt B J)).A)
    (baseChangeDGMod R (SquareZeroExt.inflate B J P)).M :=
  (baseChangeDGMod R (SquareZeroExt.inflate B J P)).rmodule

local instance targetAction :
    Module (MulOpposite (squareZeroExt (baseChangeDGA R B) (baseChangeBimodule R J)).A)
      (SquareZeroExt.inflate (baseChangeDGA R B) (baseChangeBimodule R J) (baseChangeDGMod R P)).M :=
  (SquareZeroExt.inflate (baseChangeDGA R B) (baseChangeBimodule R J) (baseChangeDGMod R P)).rmodule

theorem baseChangeInflateAddEquiv_smul (a : (baseChangeDGA R (squareZeroExt B J)).A)
    (x : (baseChangeDGMod R (SquareZeroExt.inflate B J P)).M) :
    baseChangeInflateAddEquiv R B J P (MulOpposite.op a • x) =
      MulOpposite.op (baseChangeSquareZeroAlgEquiv R B J a) • baseChangeInflateAddEquiv R B J P x := by
  induction a using TensorProduct.inductionOn with
  | add a b ha hb => rw [MulOpposite.op_add, add_smul, map_add, map_add, MulOpposite.op_add, add_smul, ha, hb]
  | tmul r a =>
    rcases a with ⟨⟨b, j⟩⟩
    rcases x with ⟨x⟩
    induction x using TensorProduct.inductionOn with
    | add x y hx hy =>
      rw [show (⟨x + y⟩ : (baseChangeDGMod R (SquareZeroExt.inflate B J P)).M) = ⟨x⟩ + ⟨y⟩ from rfl,
        smul_add, map_add, map_add, smul_add, hx, hy]
    | tmul s x =>
      rw [baseChangeSquareZeroAlgEquiv_tmul]
      have hsource := BaseDGModCarrier.op_tmul_smul_tmul (M := SquareZeroExt.inflate B J P)
        r s ⟨b, j⟩ x.val
      have htarget := BaseDGModCarrier.op_tmul_smul_tmul (M := P) r s b x.val
      rw [hsource]
      exact htarget.symm

/-- The base-change comparison as a map of differential graded algebras. -/
def baseChangeSquareZeroHom :
    (baseChangeDGA R (squareZeroExt B J)).Hom
      (squareZeroExt (baseChangeDGA R B) (baseChangeBimodule R J)) where
  toAlgebraHom := (baseChangeSquareZeroAlgEquiv R B J).toAlgHom
  map_grading n x := (baseChangeSquareZeroAlgEquiv_grading R B J n x).mpr
  map_d := baseChangeSquareZeroAlgEquiv_d R B J

section FiniteLine

variable {d : ℕ}
variable [IsSupportedIn (baseChangeDGA R (squareZeroExt B J)) d]
variable [IsSupportedIn (squareZeroExt (baseChangeDGA R B) (baseChangeBimodule R J)) d]

/-- The ordinary line algebra of the scalar extension is isomorphic to the ordinary
line algebra formed after specializing the base and square-zero coefficient separately. -/
def baseChangeSquareZeroLineEquiv :
    LineAlg (baseChangeDGA R (squareZeroExt B J)) d ≃ₐ[R]
      LineAlg (squareZeroExt (baseChangeDGA R B) (baseChangeBimodule R J)) d :=
  LineAlg.congr (baseChangeSquareZeroAlgEquiv R B J)
    (baseChangeSquareZeroAlgEquiv_grading R B J) (baseChangeSquareZeroAlgEquiv_d R B J)

/-- The ordinary line modules on the two sides of the comparison have the same action,
transported along the isomorphism of line algebras. -/
theorem baseChangeInflateLineAddEquiv_map_smul
    [LineAlg.IsSupportedInMod (baseChangeDGMod R (SquareZeroExt.inflate B J P)) d]
    [LineAlg.IsSupportedInMod
      (SquareZeroExt.inflate (baseChangeDGA R B) (baseChangeBimodule R J) (baseChangeDGMod R P)) d]
    (a : LineAlg (baseChangeDGA R (squareZeroExt B J)) d)
    (x : LineAlg.OfDG d (baseChangeDGMod R (SquareZeroExt.inflate B J P))) :
    LineAlg.ofDGAddEquiv (baseChangeInflateAddEquiv R B J P) (a • x) =
      baseChangeSquareZeroLineEquiv R B J a •
        LineAlg.ofDGAddEquiv (baseChangeInflateAddEquiv R B J P) x :=
  LineAlg.ofDGAddEquiv_map_smul (baseChangeSquareZeroHom R B J) (baseChangeInflateAddEquiv R B J P)
    (baseChangeInflateAddEquiv_grading R B J P) (baseChangeInflateAddEquiv_smul R B J P)
    (baseChangeInflateAddEquiv_d R B J P) a x

end FiniteLine

end IntegralARC.Lift
