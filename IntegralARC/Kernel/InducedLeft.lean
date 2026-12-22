module

public import IntegralARC.Kernel.RightTestStab
public import IntegralARC.Kernel.CompactLocalization

/-! # Extending a test along the first factor -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory CategoryTheory.Limits IntegralARC.Lift DifferentialGraded
  DifferentialGradedModule DifferentialGradedAlgebra DifferentialGraded.Bimodule
open scoped TensorProduct

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

variable {k : Type} [CommRing k] (A B : DifferentialGradedAlgebra.{0,0} k)

theorem swap_right_left :
    (tensorSwap B A).comp (inclRightDGA B A) = tensorInclLeft A B := by
  apply dgaHom_ext; intro a
  change (tensorSwap B A).toAlgebraHom
    (GradedTensorProduct.of k B.grading A.grading ((1 : B.A) ⊗ₜ[k] a)) = _
  rw [tensorSwap_tmul, map_one, one_mul]

def extendLeftIso :
    derivedTensorFunctor (regular (tensorInclLeft A B)) ≅
    derivedTensorFunctor (regular (inclRightDGA B A)) ⋙ derivedRestriction (tensorSwap A B) := by
  let e := swapEquiv A B
  let adj := (derivedTensorFunctor_adj_derivedRestriction (inclRightDGA B A)).comp e.toAdjunction
  let i : e.inverse ⋙ derivedRestriction (inclRightDGA B A) ≅ derivedRestriction (tensorInclLeft A B) :=
    derivedRestrictionComp (inclRightDGA B A) (tensorSwap B A) ≪≫
      eqToIso (congrArg derivedRestriction (swap_right_left A B))
  exact (derivedTensorFunctor_adj_derivedRestriction _).leftAdjointUniq (adj.ofNatIsoRight i)

variable {A}

def inducedLeftIso {X : DifferentialGradedModule.{0,0,0} A} (hX : kProj A X) :
    (derivedTensorFunctor (regular (tensorInclLeft A B))).obj
        ((toDerivedCategory' A).obj X) ≅
      (toDerivedCategory' (tensorProduct A B)).obj (dgExtModule X (regularModule B)) :=
  (extendLeftIso A B).app _ ≪≫
    (derivedRestriction (tensorSwap A B)).mapIso (inducedIso hX) ≪≫
    derivedRestrictionObjIso _ _ ≪≫
    (toDerivedCategory' _).mapIso (dgExtModule_swap_iso X (regularModule B)).symm

end IntegralARC.Kernel
