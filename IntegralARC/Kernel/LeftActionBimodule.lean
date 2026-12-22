module

public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedRestriction

/-! # A bimodule from a commuting left action

Let `N` be a right DG `B`-module and let `A` act on the left of its underlying module, with
homogeneous elements raising degrees, the Leibniz rule for the differential of `N`, and
commuting with the right action. Then `N` is a DG `(A, B)`-bimodule (`bimoduleOfAction`), whose
left action on homogeneous elements is the given one (`bimoduleOfAction_action`).
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory DifferentialGraded DifferentialGradedModule

variable {R : Type} [CommRing R] {A B : DifferentialGradedAlgebra.{0, 0} R}
  (N : DifferentialGradedModule.{0, 0, 0} B) [Module A.A N.M] [IsScalarTower R A.A N.M]
  (smul_mem : ∀ (m n : ℤ) (a : A.A) (x : N.M), a ∈ A.grading m → x ∈ N.grading n →
    a • x ∈ N.grading (m + n))
  (leibniz : ∀ (m n : ℤ) (a : A.A) (x : N.M), a ∈ A.grading m → x ∈ N.grading n →
    N.d (a • x) = A.d a • x + (m.negOnePow : ℤ) • (a • N.d x))
  (comm : ∀ (a : A.A) (b : B.A) (x : N.M),
    a • (MulOpposite.op b • x) = MulOpposite.op b • (a • x))

/-- The left module on the underlying complex of `N`. -/
def leftModuleOfAction : LeftModule A where
  M := N.M
  grading := N.grading
  smul_mem := smul_mem
  d := N.d
  d_comp_d := N.d_comp_d
  d_mem := N.d_mem
  leibniz := leibniz

/-- Left multiplication by an element, as an `R`-linear map. -/
def leftMulₗ (a : A.A) : N.M →ₗ[R] N.M where
  toFun x := a • x
  map_add' x y := smul_add a x y
  map_smul' r x := smul_comm a r x

include smul_mem comm in
theorem leftMulₗ_mem {n : ℤ} (a : A.grading n) :
    leftMulₗ N (a : A.A) ∈ HomogeneousMap B N N n := by
  rw [mem_homogeneousMapSubmodule]
  refine ⟨fun i x hx ↦ ?_, fun b x ↦ comm (a : A.A) b x⟩
  rw [add_comm i n]
  exact smul_mem n i _ x a.property hx

/-- The bimodule with the given left action. -/
def bimoduleOfAction : Bimodule A B where
  rightModule := N
  leftAction :=
    ⟨LeftModule.leftAction A (leftModuleOfAction N smul_mem leibniz) N.toCochainComplex
        (Iso.refl _),
      fun n a ↦ ⟨⟨leftMulₗ N (a : A.A), leftMulₗ_mem N smul_mem comm a⟩, fun p x ↦ by
        have := LeftModule.leftAction_apply A (leftModuleOfAction N smul_mem leibniz)
          N.toCochainComplex (Iso.refl _) n p a x
        exact congrArg Subtype.val this⟩⟩

theorem bimoduleOfAction_rightModule :
    (bimoduleOfAction N smul_mem leibniz comm).rightModule = N := rfl

/-- The left action on homogeneous elements is the given one. -/
theorem bimoduleOfAction_action (n p : ℤ) (a : A.grading n) (x : N.grading p) :
    ((show N.grading (p + n) from
      ((bimoduleOfAction N smul_mem leibniz comm).leftAction.val.action n a).v p (p + n)
        (by omega) x) : N.M) = (a : A.A) • (x : N.M) :=
  congrArg Subtype.val (LeftModule.leftAction_apply A (leftModuleOfAction N smul_mem leibniz)
    N.toCochainComplex (Iso.refl _) n p a x)

end IntegralARC.Kernel
