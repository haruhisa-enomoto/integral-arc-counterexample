module

public import IntegralARC.Kernel.GraphCorners
public import IntegralARC.Kernel.BlockLists
public import StacksFrontier.Algebra.DifferentialGraded.HomotopyRetractDerived

/-! # Compact lifts of the two self-comparisons -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel.ColRep

open CategoryTheory DifferentialGraded DifferentialGradedModule DifferentialGraded.Bimodule
  DifferentialGradedAlgebra WindowLift Lift

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

variable {k : Type} [CommRing k] {A : FiniteDirectedDGA k}
  {B R : DifferentialGradedAlgebra.{0,0} k} {P : Type} [Fintype P] [DecidableEq P]
  (F : ColRep B R P) (φ : A.toDGA.Hom B) {u : P → Fin A.numVertices}

set_option quotPrecheck false
local notation "F₀" => F.restrict φ

theorem self_right {ι : Type} (K : ι → derivedCategory' A.toDGA)
    [∀ i, IsCompactObject.{0} (K i)] (hl : PathLocal K φ)
    (hF : F.Full) (hu : AtVertices A (F₀) u) (i : Fin A.numVertices) :
    Lifts K (rightCorner (F₀) (F₀) i) :=
  F.pathMatrix.lift φ K hl hF (rightChart (F₀) (F₀)) (fun p ↦ u p = i)
    (rightCornerChart (F₀) (F₀) hu i) i (hu i)

theorem rev_spec :
    (F.pathMatrix.oppositeMatrix F.deg).spec (DifferentialGradedAlgebra.oppHom φ) =
    matrixSpec A.oppFD.toDGA (oppAlgebra R) (rev R ∘ (F₀).ε)
      (reverseMap A.toDGA R (F₀).val) := by
  have he : (F.pathMatrix.oppositeMatrix F.deg).f ∘
      (DifferentialGradedAlgebra.oppHom φ).toAlgebraHom = reverseMap A.toDGA R (F₀).val := by
    funext x
    change tr R (F.val ((rev B).symm (rev B (φ.toAlgebraHom ((rev A.toDGA).symm x))))) =
      tr R (F.val _)
    rw [LinearEquiv.symm_apply_apply]
    rfl
  unfold PathMatrix.spec
  rw [he]
  rfl

theorem rev_at (hu : AtVertices A (F₀) u) (i : Fin A.numVertices) :
    (F.pathMatrix.oppositeMatrix F.deg).f
      ((DifferentialGradedAlgebra.oppHom φ).toAlgebraHom (A.oppFD.idem i.rev)) =
    Matrix.diagonal fun p ↦ if u p = i then rev R (F.ε p) else 0 := by
  change tr R (F.val ((rev B).symm (rev B (φ.toAlgebraHom
    ((rev A.toDGA).symm (rev A.toDGA (A.idem i.rev.rev))))))) = _
  rw [Fin.rev_rev, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  change tr R ((F₀).val (A.idem i)) = _
  rw [hu]
  ext p q
  by_cases hpq : p = q
  · subst q
    rw [tr_apply, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
    split
    · rfl
    · exact map_zero _
  · rw [tr_apply, Matrix.diagonal_apply_ne _ (Ne.symm hpq), Matrix.diagonal_apply_ne _ hpq, map_zero]

theorem self_left {ι : Type} (K : ι → derivedCategory' A.oppFD.toDGA)
    [∀ i, IsCompactObject.{0} (K i)]
    (hl : PathLocal K (DifferentialGradedAlgebra.oppHom φ))
    (hF : F.Full) (hu : AtVertices A (F₀) u) (i : Fin A.numVertices) :
    Lifts K (leftCorner (F₀) (F₀) i) := by
  refine (F.pathMatrix.oppositeMatrix F.deg).lift (A := A.oppFD)
    (DifferentialGradedAlgebra.oppHom φ) K hl (MatrixQI.opposite hF F.deg)
    (X := leftPart (F₀) (F₀)) ?_ (fun p ↦ u p = i) ?_ i.rev (F.rev_at φ hu i)
  · erw [F.rev_spec φ]
    exact leftChart (F₀) (F₀)
  · erw [F.rev_spec φ]
    exact leftCornerChart (F₀) (F₀) hu i

end IntegralARC.Kernel.ColRep
