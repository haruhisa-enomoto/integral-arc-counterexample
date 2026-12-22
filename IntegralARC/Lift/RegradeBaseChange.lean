module

public import IntegralARC.Lift.RegradeDerived
public import IntegralARC.Lift.TensorBaseChange
public import IntegralARC.Lift.BimoduleTwoSidedLift

/-! # Scalar extension commutes with even regrading

For an integral finite directed DG algebra `A`, an even vertex shift `s` and a DG `A`-module `N`,
the scalar extension of the regraded module, regarded over the regraded algebra, is the regrading
of the scalar extension regarded over `A`. Both have the underlying group `k ⊗ N`.
-/

@[expose] public noncomputable section

namespace IntegralARC.Lift.FiniteDirectedDGA

open CategoryTheory DifferentialGradedModule IntegralARC.Line
open scoped TensorProduct

variable (k : Type) [CommRing k] (A : FiniteDirectedDGA ℤ) (s : Fin A.numVertices → ℤ)
variable (N : DifferentialGradedModule.{0, 0, 0} A.toDGA)

/-- The identity of `k ⊗ N`, from the scalar extension of the regrading. -/
def regradeBCFun : (restrictBC k (baseChangeDGMod k (A.regradeEvenMod s N))).M →+
    (A.regradeEvenMod s (restrictBC k (baseChangeDGMod k N))).M where
  toFun x := (⟨(show BaseDGModCarrier k (A.regradeEvenMod s N) from x).val⟩ :
    BaseDGModCarrier k N)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem regradeBCFun_bijective : Function.Bijective (regradeBCFun k A s N) := by
  refine ⟨fun x y h ↦ ?_, fun y ↦ ⟨(⟨(show BaseDGModCarrier k N from y).val⟩ :
    BaseDGModCarrier k (A.regradeEvenMod s N)), rfl⟩⟩
  have := congrArg BaseDGModCarrier.val h
  exact BaseDGModCarrier.ext this

theorem regradeBCFun_grading (n : ℤ) (x : (restrictBC k (baseChangeDGMod k (A.regradeEvenMod s N))).M)
    (hx : x ∈ (restrictBC k (baseChangeDGMod k (A.regradeEvenMod s N))).grading n) :
    regradeBCFun k A s N x ∈ (A.regradeEvenMod s (restrictBC k (baseChangeDGMod k N))).grading n := by
  obtain ⟨t, rfl⟩ := hx
  induction t using TensorProduct.inductionOn with
  | tmul r m =>
    intro i
    obtain ⟨⟨m, hm'⟩⟩ := m
    have h := BaseDGModCarrier.op_tmul_smul_tmul (M := N) (1 : k) r (A.idem i) m
    rw [one_mul] at h
    change MulOpposite.op ((1 : k) ⊗ₜ[ℤ] (⟨A.idem i⟩ : AsRing A.toDGA.A)) •
      (⟨r ⊗ₜ[ℤ] ⟨m⟩⟩ : BaseDGModCarrier k N) ∈ BaseDGModCarrier.grading k N (n - 2 * s i)
    rw [h]
    exact BaseDGModCarrier.tmul_mem_grading r (hm' i)
  | add t₁ t₂ h₁ h₂ =>
    rw [LinearMap.map_add]
    convert Submodule.add_mem _ h₁ h₂ using 1
    exact (regradeBCFun k A s N).map_add _ _

/-- **Scalar extension commutes with even regrading**, regarded over the integral algebra. -/
def regradeBCIso : restrictBC k (baseChangeDGMod k (A.regradeEvenMod s N)) ≅
    A.regradeEvenMod s (restrictBC k (baseChangeDGMod k N)) :=
  dgModIsoOfBijective
    { toFun := (regradeBCFun k A s N).toIntLinearMap
      map_smul := fun _ _ ↦ rfl
      map_grading := regradeBCFun_grading k A s N
      map_d := rfl }
    (regradeBCFun_bijective k A s N)

end IntegralARC.Lift.FiniteDirectedDGA
