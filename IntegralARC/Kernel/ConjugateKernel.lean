module

public import IntegralARC.Kernel.PairComposition
public import IntegralARC.Kernel.HomDualBounds

/-! # Transport of finite kernels by tensor equivalences

The inverse transform is represented by a finite right-projective resolution of
the Hom dual. This lets us conjugate an arbitrary finite kernel, including one
whose transform is only invertible on the prescribed marks.
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory IntegralARC.Lift
open DifferentialGraded DifferentialGradedModule DifferentialGradedAlgebra DifferentialGraded.Bimodule

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

variable {R : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
  {A B : FiniteDirectedDGA R}

theorem finite_homDual_of_cell {P : Bimodule A.toDGA B.toDGA}
    (hP : B.HasFiniteVertexCell P.rightModule) :
    Module.Finite R (homDualBimodule P).rightModule.M := by
  have : Module.Free R P.rightModule.M := hP.free_finite.1
  have : Module.Finite R P.rightModule.M := hP.free_finite.2
  have : Module.Free R B.toDGA.A := Module.Free.of_basis B.basis
  have : Module.Finite R B.toDGA.A := Module.Finite.of_basis B.basis
  obtain ⟨u, v, hu⟩ := hP.bounded
  obtain ⟨l, m, hl⟩ := (hasFiniteVertexCell_regularModule B).bounded
  refine (homDual_free_finite P (Finset.Icc (l - v) (m - u)) ?_).2
  intro n hn
  rw [Finset.mem_Icc] at hn
  refine homDual_grading_eq_bot P n fun p ↦ ?_
  by_cases hp : p < u ∨ v < p
  · exact Or.inl (hu p hp)
  · exact Or.inr (hl (p + n) (by omega))

/-- A finite bimodule model for the right adjoint. -/
theorem exists_rightAdjoint_tensor {P : Bimodule A.toDGA B.toDGA}
    (hP : B.HasFiniteVertexCell P.rightModule) (db : GradedDualBasis P) :
    ∃ Q : Bimodule B.toDGA A.toDGA,
      Module.Finite R Q.rightModule.M ∧ kProj A.toDGA Q.rightModule ∧
      Nonempty (derivedTensorFunctor Q ≅ rHomD P) := by
  let N := toTensorModule B.toDGA A.toDGA (homDualBimodule P)
  have : Module.Finite R N.M := finite_homDual_of_cell hP
  obtain ⟨M, q, hm, hq⟩ := exists_cell_of_finite (B.oppFD.tensorFD A) N
  exact ⟨ofTensorModule B.toDGA A.toDGA M, hm.free_finite.2,
    kProj_restrict_tensor (A := A.toDGA) B.oppFD hm.leftOrthogonal_acyclic,
    ⟨tensorIsoResolution (homDualBimodule P) q hq ≪≫ db.derivedIso hP.leftOrthogonal_acyclic⟩⟩

/-- The conjugate of a finite kernel has a finite cell model. -/
theorem exists_conjugate_cell {P : Bimodule A.toDGA B.toDGA}
    (hP : B.HasFiniteVertexCell P.rightModule) (db : GradedDualBasis P)
    (e : derivedCategory' A.toDGA ≌ derivedCategory' B.toDGA)
    (t : derivedTensorFunctor P ≅ e.functor)
    {K : DifferentialGradedModule.{0, 0, 0} A.envelopingFD.toDGA}
    (hK : A.envelopingFD.HasFiniteVertexCell K) :
    ∃ M : DifferentialGradedModule.{0, 0, 0} B.envelopingFD.toDGA,
      B.envelopingFD.HasFiniteVertexCell M ∧
      Nonempty (derivedTensorFunctor (bimOf M) ≅ e.inverse ⋙ derivedTensorFunctor (bimOf K) ⋙
        e.functor) := by
  obtain ⟨Q, hQ, hQp, ⟨q⟩⟩ := exists_rightAdjoint_tensor hP db
  let i := q ≪≫ ((adjD P).ofNatIsoLeft t).rightAdjointUniq e.toAdjunction
  have k := hasFiniteVertexCell_ofTensorModule_right A hK
  have : Module.Finite R P.rightModule.M := hP.free_finite.2
  have : Module.Finite R (bimOf K).rightModule.M := k.free_finite.2
  let L := compTensor (bimOf K) P
  have : Module.Finite R L.rightModule.M := finite_tensorObj P (bimOf K).rightModule
  have : Module.Finite R (compTensor Q L).rightModule.M := finite_tensorObj L Q.rightModule
  obtain ⟨M, hM, ⟨m⟩⟩ := exists_tensor_cell B (compTensor Q L)
  exact ⟨M, hM, ⟨m ≪≫ projectiveCompIso Q L hQp ≪≫ CategoryTheory.Functor.isoWhiskerRight i _ ≪≫
    CategoryTheory.Functor.isoWhiskerLeft e.inverse (projectiveCompIso (bimOf K) P k.leftOrthogonal_acyclic ≪≫
      CategoryTheory.Functor.isoWhiskerLeft _ t)⟩⟩

/-- Transport a pair of marked families along a tensor equivalence. -/
theorem PairKernel.conjugate {P : Bimodule A.toDGA B.toDGA}
    (hP : B.HasFiniteVertexCell P.rightModule) (db : GradedDualBasis P)
    (he : (derivedTensorFunctor P).IsEquivalence)
    {U V : ℕ → DifferentialGradedModule.{0,0,0} A.toDGA}
    {U' V' : ℕ → DifferentialGradedModule.{0,0,0} B.toDGA}
    (h : PairKernel A U V)
    (a : ∀ n, (derivedTensorFunctor P).obj ((toDerivedCategory' A.toDGA).obj (U n)) ≅
      (toDerivedCategory' B.toDGA).obj (U' n))
    (b : ∀ n, (derivedTensorFunctor P).obj ((toDerivedCategory' A.toDGA).obj (V n)) ≅
      (toDerivedCategory' B.toDGA).obj (V' n)) :
    PairKernel B U' V' := by
  let e := (derivedTensorFunctor P).asEquivalence
  obtain ⟨K, hK, f⟩ := h
  obtain ⟨M, hM, ⟨m⟩⟩ := exists_conjugate_cell hP db e (Iso.refl _) hK
  let r : rHomOf M ≅ (e.inverse ⋙ rHomOf K) ⋙ e.functor :=
    ((adjD (bimOf M)).ofNatIsoLeft m).rightAdjointUniq
      (e.symm.toAdjunction.comp ((adjD (bimOf K)).comp e.toAdjunction))
  refine ⟨M, hM, fun n ↦ ?_⟩
  obtain ⟨⟨x⟩, ⟨y⟩⟩ := f n
  let u := e.inverse.mapIso (a n).symm ≪≫ (e.unitIso.app _).symm
  let v := e.inverse.mapIso (b n).symm ≪≫ (e.unitIso.app _).symm
  exact ⟨⟨m.app _ ≪≫ e.functor.mapIso ((derivedTensorFunctor (bimOf K)).mapIso v ≪≫ x) ≪≫ a n⟩,
    ⟨r.app _ ≪≫ e.functor.mapIso ((rHomOf K).mapIso u ≪≫ y) ≪≫ b n⟩⟩

end IntegralARC.Kernel
