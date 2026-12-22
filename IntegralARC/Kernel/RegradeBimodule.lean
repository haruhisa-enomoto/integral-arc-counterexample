module

public import IntegralARC.Kernel.LeftActionBimodule
public import IntegralARC.Lift.GradedDualBasis
public import IntegralARC.Lift.RegradeCells
public import StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorAssocInverse
public import StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorRegularRight

/-! # The bimodule implementing an even change of vertex degrees

As a right module this is the regraded regular module. The left action still has
the original degrees. Its graded dual basis consists of the projections onto the
vertex summands, with their new shifts.
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory IntegralARC.Lift
open DifferentialGraded DifferentialGradedModule DifferentialGradedAlgebra DifferentialGraded.Bimodule

variable {R : Type} [CommRing R] (A : FiniteDirectedDGA R) (s : Fin A.numVertices → ℤ)

local notation "D" => A.toDGA
local notation "E" => FiniteDirectedDGA.toDGA (A.regradeEven s)
local notation "N" => A.regradeEvenMod s (regularModule (D))

theorem regradeLeftLeibniz (m : ℤ) (x y : (D).A) (hx : x ∈ (D).grading m) :
    (D).d (x * y) = (D).d x * y + (m.negOnePow : ℤ) • (x * (D).d y) := by
  induction y using DirectSum.Decomposition.inductionOn (D).grading with
  | zero => simp
  | add y z hy hz => simp only [mul_add, map_add, hy, hz, smul_add]; abel
  | @homogeneous q y => exact (D).leibniz m q x y.val hx y.property

local instance : Module (D).A (N).M := inferInstanceAs (Module (D).A (D).A)
local instance : IsScalarTower R (D).A (N).M := inferInstanceAs (IsScalarTower R (D).A (D).A)

theorem regradeLeftGrading (m n : ℤ) (x : (D).A) (y : (N).M)
    (hx : x ∈ (D).grading m) (hy : y ∈ (N).grading n) :
    x • y ∈ (N).grading (m + n) := by
  intro i
  change x * (show (D).A from y) * A.idem i ∈ (D).grading (m + n - 2 * s i)
  rw [mul_assoc, add_sub_assoc]
  exact SetLike.mul_mem_graded hx (hy i)

theorem regradeLeftDeriv (m n : ℤ) (x : (D).A) (y : (N).M)
    (hx : x ∈ (D).grading m) (_ : y ∈ (N).grading n) :
    (N).d (x • y) = (D).d x • y + (m.negOnePow : ℤ) • (x • (N).d y) :=
  regradeLeftLeibniz A m x y hx

theorem regradeLeftComm (a : (D).A) (b : (E).A) (x : (N).M) :
    a • (MulOpposite.op b • x) = MulOpposite.op b • (a • x) :=
  (mul_assoc a (x : (D).A) (b : (D).A)).symm

/-- Regrade on the right only. -/
def regradeBimodule : Bimodule (D) (E) :=
  bimoduleOfAction (N) (regradeLeftGrading A s) (regradeLeftDeriv A s) (regradeLeftComm A s)

local notation "P" => regradeBimodule A s

theorem regradeBimodule_cell : (A.regradeEven s).HasFiniteVertexCell (P).rightModule :=
  FiniteDirectedDGA.HasFiniteVertexCell.regrade A s (hasFiniteVertexCell_regularModule A)

theorem regradeBimodule_action (m n : ℤ) (x : (D).grading m) (y : (N).grading n) :
    ((show (N).grading (n + m) from
      ((P).leftAction.val.action m x).v n (n + m) (by omega) y) : (N).M) =
        (x : (D).A) * (show (D).A from y.val) :=
  bimoduleOfAction_action (N) (regradeLeftGrading A s) (regradeLeftDeriv A s) (regradeLeftComm A s) m n x y

theorem regradeProj_mem (i : Fin A.numVertices) (n : ℤ) (x : (D).A)
    (hx : x ∈ (N).grading n) : A.idem i * x ∈ A.regradeEvenGrading s (n + -(2 * s i)) := by
  rw [← mul_one (A.idem i * x), ← A.sum_idem, Finset.mul_sum]
  apply Submodule.sum_mem
  intro j _
  rw [A.mem_regradeEvenGrading_iff]
  intro α hα
  have h := A.basisSrc_tgt_of_idem_mul_idem (i := i) (j := j)
    (by simp only [← mul_assoc, A.idem_self]; rw [mul_assoc _ (A.idem j), A.idem_self]) hα
  have hj : A.idem i * x * A.idem j ∈ (D).grading (n - 2 * s j) := by
    rw [mul_assoc]
    simpa only [zero_add] using (SetLike.mul_mem_graded (A.idem_deg0 i)
      (show x * A.idem j ∈ (D).grading (n - 2 * s j) from hx j))
  have hd := (A.mem_grading_iff_basis _ _).mp hj α hα
  simp only [FiniteDirectedDGA.shiftedBasisDeg, h.1, h.2]
  omega

/-- Finite graded dual basis of the implementing bimodule. -/
def regradeDualBasis : GradedDualBasis (P) where
  m := A.numVertices
  sh i := -(2 * s i)
  δ := A.idem
  δ_mem i := by
    rw [neg_neg]
    have h := FiniteDirectedDGA.op_idem_smul_mem_regrade (A := A) (s := s) (M := regularModule (D))
      (show (1 : (D).A) ∈ (regularModule (D)).grading 0 from SetLike.one_mem_graded (D).grading) i
    change (1 : (D).A) * A.idem i ∈ (N).grading (0 + 2 * s i) at h
    rw [zero_add, one_mul] at h
    exact h
  φ i := ⟨LinearMap.mul R (D).A (A.idem i),
    (regradeProj_mem A s i), fun b x ↦ (mul_assoc (A.idem i) x b).symm⟩
  recon x := by
    suffices ∀ y : (D).A, y = ∑ i, A.idem i * (A.idem i * y) from this x
    intro y
    simp only [← mul_assoc, A.idem_self, ← Finset.sum_mul, A.sum_idem, one_mul]

end IntegralARC.Kernel
