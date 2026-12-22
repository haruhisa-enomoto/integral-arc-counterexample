module

public import IntegralARC.Kernel.StabOrbit
public import IntegralARC.Kernel.GraphBimodule
public import StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorBimoduleShift

/-! # Shifting the kernel

For a right `Dᵉ`-module `K`, tensoring with the bimodule of `K[s]` is tensoring with that of `K`
followed by the shift `[s]`, and derived Hom out of `K[s]` is the shift `[-s]` followed by derived
Hom out of `K`. -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory CategoryTheory.Limits IntegralARC.Lift
open DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule DifferentialGraded.Bimodule

variable {R : Type} [CommRing R] {D : DifferentialGradedAlgebra.{0, 0} R}

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

variable (K : DifferentialGradedModule.{0, 0, 0} (tensorAlgebra D D)) (s : ℤ)

/-- Tensoring with a shifted kernel, on DG modules. -/
def tensorCompShiftIso :
    tensorCompFunctor (bimOf (DifferentialGradedModule.shift K s)) ≅
      tensorCompFunctor (bimOf K) ⋙ DifferentialGradedModule.shiftFunctor D s :=
  NatIso.ofComponents (fun W ↦ tensorBimoduleShiftIso D D W K s)
    (fun ρ ↦ tensorBimoduleShiftIso_naturality D D ρ K s)

/-- The DG shift and the homotopy shift agree under the quotient. -/
def toHomotopyShiftIso :
    DifferentialGradedModule.shiftFunctor D s ⋙ toHomotopyCategory D ≅
      toHomotopyCategory D ⋙ shiftFunctor (HomotopyCategory D) s :=
  (toHomotopyCategory D).commShiftIso s

/-- Tensoring with a shifted kernel, on homotopy categories. -/
def tensorHomotopyShiftIso :
    tensorHomotopyFunctor (bimOf (DifferentialGradedModule.shift K s)) ≅
      tensorHomotopyFunctor (bimOf K) ⋙ shiftFunctor (HomotopyCategory D) s :=
  CategoryTheory.Quotient.natIsoLift _
    ((tensorCompFunctor_quotient (bimOf (DifferentialGradedModule.shift K s))).symm ≪≫
      Functor.isoWhiskerRight (tensorCompShiftIso K s) (toHomotopyCategory D) ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (tensorCompFunctor (bimOf K)) (toHomotopyShiftIso s) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (tensorCompFunctor_quotient (bimOf K))
        (shiftFunctor (HomotopyCategory D) s) ≪≫
      Functor.associator _ _ _)

/-- The two functors being derived agree. -/
def tensorToDerivedShiftIso :
    tensorFunctorToDerivedCategory (bimOf (DifferentialGradedModule.shift K s)) ≅
      tensorFunctorToDerivedCategory (bimOf K) ⋙ shiftFunctor (derivedCategory' D) s :=
  Functor.isoWhiskerRight (tensorHomotopyShiftIso K s) (quasiIsomorphisms' D).Q ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (tensorHomotopyFunctor (bimOf K))
      ((quasiIsomorphisms' D).Q.commShiftIso s) ≪≫
    (Functor.associator _ _ _).symm

theorem derivedTensor_comp_shift_isLeftDerivedFunctor :
    (derivedTensorFunctor (bimOf K) ⋙ shiftFunctor (derivedCategory' D) s).IsLeftDerivedFunctor
      ((Functor.associator (quasiIsomorphisms' D).Q (derivedTensorFunctor (bimOf K))
          (shiftFunctor (derivedCategory' D) s)).inv ≫
        Functor.whiskerRight (derivedTensorFunctorCounit (bimOf K))
          (shiftFunctor (derivedCategory' D) s))
      (quasiIsomorphisms' D) :=
  LeftDerivedByResolutions.isLeftDerivedFunctor_postcomp_of_resolutions
    (quasiIsomorphisms' D) (acyclic' D).leftOrthogonal
    (exists_quasiIso_leftOrthogonal_acyclic_homotopy D)
    (tensorFunctorToDerivedCategory (bimOf K))
    (fun t ht hX hY =>
      isIso_tensorFunctorToDerivedCategory_map_of_leftOrthogonal (bimOf K) t ht hX hY)
    (quasiIsomorphisms' D).Q (derivedTensorFunctor (bimOf K)) (derivedTensorFunctorCounit (bimOf K))
    (shiftFunctor (derivedCategory' D) s)

/-- `- ⊗ᴸ K[s] ≅ (- ⊗ᴸ K)[s]`. -/
def derivedTensorShiftIso :
    derivedTensorFunctor (bimOf (DifferentialGradedModule.shift K s)) ≅
      derivedTensorFunctor (bimOf K) ⋙ shiftFunctor (derivedCategory' D) s :=
  have := derivedTensor_comp_shift_isLeftDerivedFunctor K s
  Functor.leftDerivedNatIso (derivedTensorFunctor (bimOf (DifferentialGradedModule.shift K s)))
    (derivedTensorFunctor (bimOf K) ⋙ shiftFunctor (derivedCategory' D) s)
    (derivedTensorFunctorCounit (bimOf (DifferentialGradedModule.shift K s)))
    ((Functor.associator (quasiIsomorphisms' D).Q (derivedTensorFunctor (bimOf K))
        (shiftFunctor (derivedCategory' D) s)).inv ≫
      Functor.whiskerRight (derivedTensorFunctorCounit (bimOf K))
        (shiftFunctor (derivedCategory' D) s))
    (quasiIsomorphisms' D) (tensorToDerivedShiftIso K s)

/-- `RHom(K[s], -) ≅ RHom(K, -[-s])`. -/
def rHomShiftIso :
    rHomOf (DifferentialGradedModule.shift K s) ≅
      shiftFunctor (derivedCategory' D) (-s) ⋙ rHomOf K :=
  ((derivedTensorFunctor_adj_derivedHomFunctor (bimOf (DifferentialGradedModule.shift K s)))).rightAdjointUniq
    ((derivedTensorFunctor_adj_derivedHomFunctor (bimOf K)).comp
      (shiftEquiv (derivedCategory' D) s).toAdjunction |>.ofNatIsoLeft (derivedTensorShiftIso K s).symm)

/-- `Q(X[n]) ≅ Q(X)[n]`. -/
def qShiftIso {B : DifferentialGradedAlgebra.{0, 0} R} (X : DifferentialGradedModule.{0, 0, 0} B)
    (n : ℤ) : (toDerivedCategory' B).obj (DifferentialGradedModule.shift X n) ≅
      ((toDerivedCategory' B).obj X)⟦n⟧ :=
  dQShiftIso X n

section Orbit

variable {D : FiniteDirectedDGA R}

/-- **Shifting an orbit.** If the finite cell kernel `K` returns and advances the finite cells
`Y n`, then `K[s]` returns and advances `Y n [m - n s]`. -/
theorem nonempty_shift_orbit (K : DifferentialGradedModule.{0, 0, 0} D.envelopingFD.toDGA)
    (hK : D.envelopingFD.HasFiniteVertexCell K) (Y : ℕ → DifferentialGradedModule.{0, 0, 0} D.toDGA)
    (hY : ∀ n, D.HasFiniteVertexCell (Y n))
    (eA : ∀ n, Nonempty ((toDerivedCategory' D.toDGA).obj
      (tensorObj' (homDualBimodule (bimOf K)) (Y n)) ≅ (toDerivedCategory' D.toDGA).obj (Y (n + 1))))
    (eB : ∀ n, Nonempty ((toDerivedCategory' D.toDGA).obj (tensorObj' (bimOf K) (Y (n + 1))) ≅
      (toDerivedCategory' D.toDGA).obj (Y n)))
    (s m : ℤ) (n : ℕ) :
    Nonempty ((toDerivedCategory' D.toDGA).obj
      (tensorObj' (homDualBimodule (bimOf (DifferentialGradedModule.shift K s)))
        (DifferentialGradedModule.shift (Y n) (m - n * s))) ≅
        (toDerivedCategory' D.toDGA).obj
          (DifferentialGradedModule.shift (Y (n + 1)) (m - (n + 1 : ℕ) * s))) ∧
    Nonempty ((toDerivedCategory' D.toDGA).obj
      (tensorObj' (bimOf (DifferentialGradedModule.shift K s))
        (DifferentialGradedModule.shift (Y (n + 1)) (m - (n + 1 : ℕ) * s))) ≅
        (toDerivedCategory' D.toDGA).obj (DifferentialGradedModule.shift (Y n) (m - n * s))) := by
  let C := derivedCategory' D.toDGA
  let _ : (rHomOf K).CommShift ℤ :=
    (derivedTensorFunctor_adj_derivedHomFunctor (bimOf K)).rightAdjointCommShift ℤ
  have hK' : D.envelopingFD.HasFiniteVertexCell (DifferentialGradedModule.shift K s) := hK.shift s
  obtain ⟨a⟩ := eA n
  obtain ⟨b⟩ := eB n
  constructor
  · refine ⟨homDualTensorIso _ hK' ((hY n).shift _) ≪≫ (rHomShiftIso K s).app _ ≪≫
      (rHomOf K).mapIso ((shiftFunctor C (-s)).mapIso (qShiftIso (Y n) _) ≪≫
        (shiftFunctorAdd' C _ (-s) (m - (n + 1 : ℕ) * s) (by push_cast; ring)).symm.app _) ≪≫
      ((rHomOf K).commShiftIso (m - (n + 1 : ℕ) * s)).app _ ≪≫
      (shiftFunctor C _).mapIso ((homDualTensorIso K hK (hY n)).symm ≪≫ a) ≪≫
      (qShiftIso (Y (n + 1)) _).symm⟩
  · refine ⟨(tensorDerivedIso _ ((hY (n + 1)).shift _).leftOrthogonal_acyclic).symm ≪≫
      (derivedTensorShiftIso K s).app _ ≪≫
      (shiftFunctor C s).mapIso ((derivedTensorFunctor (bimOf K)).mapIso (qShiftIso (Y (n + 1)) _) ≪≫
        ((derivedTensorFunctor (bimOf K)).commShiftIso _).app _ ≪≫
        (shiftFunctor C _).mapIso (tensorDerivedIso _ (hY (n + 1)).leftOrthogonal_acyclic ≪≫ b)) ≪≫
      (shiftFunctorAdd' C _ s (m - n * s) (by push_cast; ring)).symm.app _ ≪≫
      (qShiftIso (Y n) _).symm⟩

end Orbit

end IntegralARC.Kernel
