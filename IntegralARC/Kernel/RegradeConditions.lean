module

public import IntegralARC.Kernel.StabEndpoint
public import IntegralARC.Kernel.BaseChangeAdj
public import IntegralARC.Lift.RegradeBaseChange

/-! # The fieldwise mark conditions survive even regrading

Derived maps between scalar extensions of finite cells are integral derived maps into the
restriction of a scalar extension (`subsingleton_fMark_shift_iff`). Scalar extension commutes with
regrading (`regradeBCIso`), and regrading identifies derived maps out of homotopically projective
modules (`regradeDerivedHomEquiv`).
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory CategoryTheory.Limits IntegralARC.Lift IntegralARC.Line
open DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

variable (k : Type) [Field k] {D : FiniteDirectedDGA ℤ} (s : Fin D.numVertices → ℤ)

/-- Vanishing of shifted derived maps between scalar extended finite cells is unchanged by
regrading. -/
theorem subsingleton_fMark_regrade_iff {X Y : DifferentialGradedModule.{0, 0, 0} D.toDGA}
    (hX : D.HasFiniteVertexCell X) (hX' : (D.regradeEven s).HasFiniteVertexCell (D.regradeEvenMod s X))
    (j : ℤ) :
    Subsingleton (fMark k (D.regradeEven s) (D.regradeEvenMod s X) ⟶
        (fMark k (D.regradeEven s) (D.regradeEvenMod s Y))⟦j⟧) ↔
      Subsingleton (fMark k D X ⟶ (fMark k D Y)⟦j⟧) := by
  rw [← subsingleton_fMark_shift_iff k _ hX', ← subsingleton_fMark_shift_iff k _ hX]
  let e : ((toDerivedCategory' (D.regradeEven s).toDGA).obj
      (restrictBC k (baseChangeDGMod k (D.regradeEvenMod s Y))))⟦j⟧ ≅
      ((toDerivedCategory' (D.regradeEven s).toDGA).obj
        (D.regradeEvenMod s (restrictBC k (baseChangeDGMod k Y))))⟦j⟧ :=
    (CategoryTheory.shiftFunctor _ j).mapIso
      ((toDerivedCategory' (D.regradeEven s).toDGA).mapIso (D.regradeBCIso k s Y))
  let E := D.regradeDerivedHomEquiv (s := s)
    (FiniteDirectedDGA.HasFiniteVertexCell.leftOrthogonal_acyclic D hX)
    (restrictBC k (baseChangeDGMod k Y)) j
  exact ((Iso.homCongr (Iso.refl _) e).trans E.symm).subsingleton_congr

/-- **The fieldwise mark conditions survive even regrading.** -/
theorem FieldMarkConditions.regrade {Y : ℕ → DifferentialGradedModule.{0, 0, 0} D.toDGA}
    (h : FieldMarkConditions k D Y) (hY : ∀ n, D.HasFiniteVertexCell (Y n))
    (hY' : ∀ n, (D.regradeEven s).HasFiniteVertexCell (D.regradeEvenMod s (Y n))) :
    FieldMarkConditions k (D.regradeEven s) (fun n ↦ D.regradeEvenMod s (Y n)) where
  nonzero hz := by
    apply h.nonzero
    have h0 : Subsingleton (fMark k D (Y 0) ⟶ (fMark k D (Y 0))⟦(0 : ℤ)⟧) :=
      (subsingleton_fMark_regrade_iff k s (hY 0) (hY' 0) 0).mp
        ⟨fun f g ↦ hz.eq_of_src f g⟩
    rw [IsZero.iff_id_eq_zero]
    let e := (CategoryTheory.shiftFunctorZero (derivedCategory' (baseChangeDGA k D.toDGA)) ℤ).app
      (fMark k D (Y 0))
    have := h0.elim (𝟙 _ ≫ e.inv) (0 ≫ e.inv)
    have h2 := congrArg (· ≫ e.hom) this
    simpa using h2
  self j hj := (subsingleton_fMark_regrade_iff k s (hY 0) (hY' 0) j).mpr (h.self j hj)
  laterToFirst n hn j :=
    (subsingleton_fMark_regrade_iff k s (hY n) (hY' n) j).mpr (h.laterToFirst n hn j)

end IntegralARC.Kernel
