module

public import IntegralARC.Kernel.PairKernel

/-! # Composing finite kernels

The strict composite is finite over the base ring. A finite vertex cell resolution
therefore represents its derived transform. Uniqueness of adjoints identifies the
transform in the opposite direction as well.
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory CategoryTheory.Limits IntegralARC.Lift
open DifferentialGraded DifferentialGradedModule DifferentialGradedAlgebra DifferentialGraded.Bimodule

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

variable {R : Type} [CommRing R]

/-- The ordinary relative tensor is a quotient of the tensor over the base ring. -/
theorem finite_tensorObj {A B : DifferentialGradedAlgebra.{0, 0} R}
    (P : Bimodule A B) (X : DifferentialGradedModule.{0, 0, 0} A)
    [Module.Finite R P.rightModule.M] [Module.Finite R X.M] :
    Module.Finite R (tensorObj P X).M := by
  let u := TensorProduct.lift (tensorPure P X).toLinearMap
  apply Module.Finite.of_surjective u
  rw [← LinearMap.range_eq_top, eq_top_iff, ← pureSpan_eq_top P X]
  refine Submodule.span_le.mpr fun z hz ↦ ?_
  obtain ⟨i, j, x, y, rfl⟩ := hz
  exact ⟨TensorProduct.tmul R x.val y.val, rfl⟩

variable [IsDomain R] [IsPrincipalIdealRing R] {B : FiniteDirectedDGA R}

/-- Any finite bimodule has a finite cell model inducing the same tensor functor. -/
theorem exists_tensor_cell (B : FiniteDirectedDGA R) (P : Bimodule B.toDGA B.toDGA)
    [Module.Finite R P.rightModule.M] :
    ∃ K : DifferentialGradedModule.{0, 0, 0} B.envelopingFD.toDGA,
      B.envelopingFD.HasFiniteVertexCell K ∧
      Nonempty (derivedTensorFunctor (bimOf K) ≅ derivedTensorFunctor P) := by
  let N := toTensorModule B.toDGA B.toDGA P
  have : Module.Finite R N.M := inferInstanceAs (Module.Finite R P.rightModule.M)
  obtain ⟨K, q, hK, hq⟩ := exists_cell_of_finite B.envelopingFD N
  exact ⟨K, hK, ⟨tensorIsoResolution P q hq⟩⟩

theorem exists_composite_cell {K L : DifferentialGradedModule.{0, 0, 0} B.envelopingFD.toDGA}
    (hK : B.envelopingFD.HasFiniteVertexCell K) (hL : B.envelopingFD.HasFiniteVertexCell L) :
    ∃ P : DifferentialGradedModule.{0, 0, 0} B.envelopingFD.toDGA,
      B.envelopingFD.HasFiniteVertexCell P ∧
      Nonempty (derivedTensorFunctor (bimOf P) ≅
        derivedTensorFunctor (bimOf K) ⋙ derivedTensorFunctor (bimOf L)) := by
  have k := hasFiniteVertexCell_ofTensorModule_right B hK
  have l := hasFiniteVertexCell_ofTensorModule_right B hL
  have : Module.Finite R (bimOf K).rightModule.M := k.free_finite.2
  have : Module.Finite R (bimOf L).rightModule.M := l.free_finite.2
  have : Module.Finite R (compTensor (bimOf K) (bimOf L)).rightModule.M :=
    finite_tensorObj (bimOf L) (bimOf K).rightModule
  obtain ⟨P, hP, ⟨e⟩⟩ := exists_tensor_cell B (compTensor (bimOf K) (bimOf L))
  exact ⟨P, hP, ⟨e ≪≫ projectiveCompIso _ _ k.leftOrthogonal_acyclic⟩⟩

/-- Composition of the two steps on three families of marks. -/
theorem PairKernel.trans {U V W : ℕ → DifferentialGradedModule.{0, 0, 0} B.toDGA}
    (h : PairKernel B U V) (h' : PairKernel B V W) : PairKernel B U W := by
  obtain ⟨K, hK, a⟩ := h
  obtain ⟨L, hL, b⟩ := h'
  obtain ⟨P, hP, ⟨e⟩⟩ := exists_composite_cell hL hK
  let r : rHomOf P ≅ rHomOf K ⋙ rHomOf L :=
    ((adjD (bimOf P)).ofNatIsoLeft e).rightAdjointUniq
      ((adjD (bimOf L)).comp (adjD (bimOf K)))
  refine ⟨P, hP, fun n ↦ ?_⟩
  obtain ⟨⟨a₁⟩, ⟨a₂⟩⟩ := a n
  obtain ⟨⟨b₁⟩, ⟨b₂⟩⟩ := b n
  exact ⟨⟨e.app _ ≪≫ (derivedTensorFunctor (bimOf K)).mapIso b₁ ≪≫ a₁⟩,
    ⟨r.app _ ≪≫ (rHomOf L).mapIso a₂ ≪≫ b₂⟩⟩

end IntegralARC.Kernel
