module

public import IntegralARC.Kernel.GraphCoordinates

/-! # Left multiplication on the entries of a rectangular graph -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel.ColRep

open CategoryTheory DifferentialGraded DifferentialGradedModule DifferentialGraded.Bimodule
  IntegralARC.Lift MulOpposite

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {k : Type} [CommRing k] {A B R : DifferentialGradedAlgebra.{0,0} k}
  {P Q : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
  (I : ColRep A R P) (F : ColRep B R Q)

local notation "G" => graph I F
local notation "M" => mat I F
local notation "pureM" => (tensorPure (homDualBimodule F.bim) I.modR).toLinearMap

theorem mat_pure_left {n : ℤ} (x : I.modR.M) (f : (homDualModule F.bim).grading n)
    (p : P) (q : Q) :
    M (pureM x f.val) p q = I.cv x p *
      ((homDualPresentation F.bim).homogeneousEquiv n f).val (colGen R F.deg F.idem F.closed q) := by
  induction x using DirectSum.Decomposition.inductionOn I.modR.grading with
  | zero => rw [map_zero]; change M 0 p q = 0 * _; rw [map_zero, Matrix.zero_apply, zero_mul]
  | add x y hx hy =>
    rw [map_add, LinearMap.add_apply, map_add, Matrix.add_apply, hx, hy]
    exact (add_mul _ _ _).symm
  | homogeneous x => exact mat_pure I F x f p q

theorem cv_lact (a : A.A) (x : I.modR.M) (p : P) :
    I.cv (lact I.bim a x) p = ∑ r, I.val a p r * I.cv x r := by
  have he : I.cv (lact I.bim a x) = Matrix.mulVec (I.ρ a) (I.cv x) :=
    colV_action I.deg I.idem I.closed I.ρ I.cut I.gr I.d a x
  rw [he]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [I.val_apply', mul_assoc, show I.ε r * I.cv x r = I.cv x r from colV_mem _ _ _ _ _ _]

theorem mat_lact_pure (a : A.A) (x : I.modR.M) (f : (homDualModule F.bim).M) :
    M (pureM (lact I.bim a x) f) = I.val a * M (pureM x f) := by
  induction f using DirectSum.Decomposition.inductionOn (homDualModule F.bim).grading with
  | zero => rw [map_zero, map_zero, map_zero, map_zero, Matrix.mul_zero]
  | add f g hf hg => rw [map_add, map_add, map_add, map_add, hf, hg, Matrix.mul_add]
  | homogeneous f =>
    ext p q
    rw [mat_pure_left, cv_lact, Finset.sum_mul, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [mul_assoc, mat_pure_left]

theorem mat_lact (a : A.A) (z : (G).rightModule.M) : M (lact (G) a z) = I.val a * M z := by
  induction a using DirectSum.Decomposition.inductionOn A.grading with
  | zero => simp [lact]
  | add a b ha hb =>
    simp only [lact, map_add, LinearMap.add_apply, Matrix.add_mul] at *
    rw [ha, hb]
  | @homogeneous n a =>
    let left : Matrix P Q R.A →ₗ[k] Matrix P Q R.A :=
      { toFun := fun y ↦ I.val a * y
        map_add' := fun _ _ ↦ Matrix.mul_add _ _ _
        map_smul' := fun _ _ ↦ Matrix.mul_smul _ _ _ }
    suffices M ∘ₗ lact (G) a.val = left ∘ₗ M from LinearMap.congr_fun this z
    refine tensorObj_linearMap_ext (homDualBimodule F.bim) I.modR _ _ ?_
    intro x f
    change M (lact (G) a.val (pureM x f)) = I.val a * M (pureM x f)
    have h : lact (G) a.val (pureM x f) = pureM (lact I.bim a.val x) f :=
      compTensor_leftActionTotal_tensorPure I.bim (homDualBimodule F.bim) a x f
    rw [h]
    exact mat_lact_pure I F _ _ _

end IntegralARC.Kernel.ColRep
