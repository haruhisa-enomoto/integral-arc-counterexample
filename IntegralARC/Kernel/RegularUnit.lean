module

public import IntegralARC.Kernel.StrictUnit
public import IntegralARC.Kernel.QuotientAdjHom
public import StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorUnit

/-! # The regular-module unit and its coordinates -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory DifferentialGraded DifferentialGradedModule
  DifferentialGraded.Bimodule IntegralARC.Line

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

variable {R : Type} [CommRing R] {A B : DifferentialGradedAlgebra.{0,0} R}
  (P : Bimodule A B)

/-- The adjoint of the left unitor. -/
def regularUnit : regularModule A ⟶ (homPresentation P P.rightModule).module :=
  tensorHomEquiv P (regularModule A) P.rightModule (tensorRegularIso P).val.hom

theorem regularUnit_apply (n : ℤ) (a : (regularModule A).grading n) (y : P.rightModule.M) :
    ((homPresentation P P.rightModule).homogeneousEquiv n
      ⟨(regularUnit P).toFun a.1, (regularUnit P).map_grading n _ a.2⟩).val y =
      leftActionTotal A B P.rightModule P.leftAction.val a.1 y := by
  erw [← tensorHomEquiv_symm_pure P (regularModule A) (regularUnit P) n a y,
    regularUnit, Equiv.symm_apply_apply]
  exact (tensorRegularIso P).property a.1 y

def unitDescent {Z : DifferentialGradedModule.{0,0,0} A}
    (e : Z ≅ (homPresentation P P.rightModule).module) :
    (toHomotopyCategory A).obj Z ≅ (homK P).obj ((toHomotopyCategory B).obj P.rightModule) :=
  (toHomotopyCategory A).mapIso e ≪≫
    (homHomotopyDescent P.rightModule P.leftAction).symm.app P.rightModule

theorem unitDescent_adj {Z : DifferentialGradedModule.{0,0,0} A}
    (e : Z ≅ (homPresentation P P.rightModule).module) :
    ((adjK P).homEquiv _ _).symm
      ((toHomotopyCategory A).map (regularUnit P ≫ e.inv) ≫ (unitDescent P e).hom) =
    (tensorCompFunctor_quotient P).inv.app (regularModule A) ≫
      (toHomotopyCategory B).map (tensorRegularIso P).val.hom := by
  have he : (toHomotopyCategory A).map (regularUnit P ≫ e.inv) ≫ (unitDescent P e).hom =
      (toHomotopyCategory A).map (regularUnit P) ≫
        (homHomotopyDescent P.rightModule P.leftAction).inv.app P.rightModule := by
    change (toHomotopyCategory A).map (regularUnit P ≫ e.inv) ≫
      (toHomotopyCategory A).map e.hom ≫ _ = _
    erw [← Functor.map_comp_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl
  rw [he]
  let r : regularModule A ⟶ (homModuleFunctor A B P.rightModule P.leftAction).obj P.rightModule :=
    regularUnit P
  have ht : ((tensorCompFunctor_adj_homModuleFunctor P).homEquiv _ _).symm r =
      (tensorRegularIso P).val.hom :=
    (tensorHomEquiv P (regularModule A) P.rightModule).symm_apply_apply _
  have hh := Quotient.adjunctionOfSquares_homEquiv_symm (homotopyRel A) (homotopyRel B)
    (tensorCompFunctor_adj_homModuleFunctor P) (tensorCompFunctor_quotient P)
    (homHomotopyDescent P.rightModule P.leftAction).symm r
  rw [ht] at hh
  exact hh

theorem regularUnit_quasiIso [IsIso (adjD P).counit]
    (hp : (acyclic' B).leftOrthogonal ((toHomotopyCategory B).obj P.rightModule))
    (ha : IsNonpositiveDGA A)
    (hdens : ∀ H : DifferentialGradedModule.{0,0,0} A, (∀ n : ℤ, n ≠ 0 → H.grading n = ⊥) →
      ∃ N : derivedCategory' B, Nonempty ((toDerivedCategory' A).obj H ≅ (rHomD P).obj N))
    {Z : DifferentialGradedModule.{0,0,0} A} (hz : ∀ n : ℤ, 0 < n → Z.grading n = ⊥)
    (e : Z ≅ (homPresentation P P.rightModule).module) :
    QuasiIso ((forgetToCochainComplex A).map (regularUnit P ≫ e.inv)) := by
  apply strict_unit_quasiIso P hp ha hdens hz _ (unitDescent P e)
  rw [unitDescent_adj]
  exact ((tensorCompFunctor_quotient P).symm.app (regularModule A) ≪≫
    (toHomotopyCategory B).mapIso (tensorRegularIso P).val).isIso_hom

end IntegralARC.Kernel
