module

public import IntegralARC.Kernel.EvaluationLeft
public import IntegralARC.Kernel.GraphLift
public import IntegralARC.Kernel.BaseChangeAdj
public import IntegralARC.Kernel.TensorQuasiIso

/-! # Local marks automatically annihilate the compact graph tests -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory CategoryTheory.Limits DifferentialGraded DifferentialGradedModule
  DifferentialGraded.Bimodule DifferentialGradedAlgebra WindowLift Lift

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

variable {k : Type} [CommRing k] {B : FiniteDirectedDGA k}
  {S T R : DifferentialGradedAlgebra.{0,0} k}

set_option quotPrecheck false
local notation "QB" => toDerivedCategory' B.toDGA
local notation "QL" => toDerivedCategory' B.oppFD.toDGA
local notation "QE" => toDerivedCategory' B.envelopingFD.toDGA

theorem eval_inverts {X Y : DifferentialGradedModule.{0,0,0} B.toDGA} (f : X ⟶ Y)
    (hf : IsIso ((QB).map f)) : IsIso (derivedTensorNatTrans (evalBimoduleMap f)) := by
  let Δ := regΔ B.toDGA
  have : Module.Projective k Δ.M :=
    letI := Module.Free.of_basis B.basis
    inferInstanceAs (Module.Projective k B.toDGA.A)
  obtain ⟨lo, hi, hb⟩ := (hasFiniteVertexCell_regularModule B).bounded
  have h := isIso_Q_map_dgExtMap_left f hf Δ lo hi hb
  have hh := (isIso_q_map_toHomotopyCategory_map_iff _ _).mp h
  exact tensor_inverts_quasiIso _ _ (evalBimoduleMap f) hh

theorem leftTest_vanish (φ : B.toDGA.Hom S)
    {L : DifferentialGradedModule.{0,0,0} B.oppFD.toDGA}
    (hl : B.oppFD.HasFiniteVertexCell L)
    (h : IsZero ((derivedTensorFunctor (regular (DifferentialGradedAlgebra.oppHom φ))).obj
      ((QL).obj L)))
    {V : DifferentialGradedModule.{0,0,0} B.toDGA} (hv : B.HasFiniteVertexCell V)
    {Z : derivedCategory' S} (e : (derivedRestriction φ).obj Z ≅ (QB).obj V) :
    IsZero (UpperIdem.dQ (tensorObj (bimG (dgExtModule L (regularModule B.toDGA))) V)) := by
  obtain ⟨Y, ⟨i⟩⟩ := exists_toDerivedCategory_iso Z
  let d := e.symm ≪≫ (derivedRestriction φ).mapIso i.symm ≪≫ derivedRestrictionObjIso φ Y
  obtain ⟨f, hf⟩ := exists_map_eq hv.leftOrthogonal_acyclic d.hom
  have hi := eval_inverts (B := B) f (hf.symm ▸ d.isIso_hom)
  have hp := leftOrthogonal_dgExt_cell_left B.oppFD hl
    (leftOrthogonal_acyclic_toHomotopyCategory_regularModule (A := B.toDGA))
  let t := asIso (derivedTensorNatTrans (evalBimoduleMap f))
  exact ((derivedTensorFunctor (evalLeft B.toDGA Y)).map_isZero h).of_iso
    ((evalDerivedIso V hp).symm ≪≫ t.app _ ≪≫
      (derivedTensorFunctor (evalBimodule (restrictScalars φ Y))).mapIso
        (inducedLeftIso B.toDGA hl.leftOrthogonal_acyclic).symm ≪≫
      (evalLeftDerivedIso Y φ).app _)

theorem rightTest_vanish {A : DifferentialGradedAlgebra.{0,0} k} (ψ : A.Hom T)
    {L : derivedCategory' A} (h : IsZero ((derivedTensorFunctor (regular ψ)).obj L))
    {V : DifferentialGradedModule.{0,0,0} A} {Z : derivedCategory' T}
    (e : (derivedRestriction ψ).obj Z ≅ (toDerivedCategory' A).obj V) :
    HomInZero L V :=
  ((shiftOrthogonal_adj (derivedTensorFunctor_adj_derivedRestriction ψ) L Z).mpr
    ((shiftOrthogonal_all_iff _).mpr h Z)).iso (Iso.refl _) e

namespace ColRep

variable {P Q : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
  {u : P → Fin B.numVertices} {v : Q → Fin B.numVertices}

def homRestrictIso {A : DifferentialGradedAlgebra.{0,0} k}
    (F : ColRep S R P) (φ : A.Hom S) :
    rHomD (F.restrict φ).bim ≅ rHomD F.bim ⋙ derivedRestriction φ := by
  refine colHomRestrictIso φ _ _ (Iso.refl F.modR) ?_
  intro a y
  apply colV_ext R F.deg F.idem F.closed
  change F.cv (lact F.bim (φ.toAlgebraHom a) y) = F.cv (lact (F.restrict φ).bim a y)
  exact (colV_action F.deg F.idem F.closed F.ρ F.cut F.gr F.d _ _).trans
    (colV_action F.deg F.idem F.closed (F.restrict φ).ρ (F.restrict φ).cut
      (F.restrict φ).gr (F.restrict φ).d a y).symm

/-- No choice of a resolution of the tests, nor any separate calculation on
the marks, is needed after checking the two compact localizations. -/
theorem pairKernel_of_localizations [IsDomain k] [IsPrincipalIdealRing k]
    (I : ColRep S R P) (F : ColRep T R Q) (φ : B.toDGA.Hom S) (ψ : B.toDGA.Hom T)
    (hφ : IsHomologicalEpi φ)
    (hl : CompactLocalization (DifferentialGradedAlgebra.oppHom φ))
    (hr : CompactLocalization ψ)
    (hi : I.Covers) (hf : F.Covers) (hI : I.Full) (hF : F.Full)
    (hu : AtVertices B (I.restrict φ) u) (hv : AtVertices B (F.restrict ψ) v)
    (hu' : BlockLists u I.ε v F.ε) (hv' : BlockLists v F.ε u I.ε)
    (U V : ℕ → DifferentialGradedModule.{0,0,0} B.toDGA)
    (hU : ∀ n, B.HasFiniteVertexCell (U n)) (hV : ∀ n, B.HasFiniteVertexCell (V n))
    (X : ℕ → derivedCategory' R)
    (ei : ∀ n, (rHomD (I.restrict φ).bim).obj (X n) ≅ (QB).obj (V n))
    (ef : ∀ n, (rHomD (F.restrict ψ).bim).obj (X n) ≅ (QB).obj (U n)) :
    PairKernel (B.tensorFD (kroneckerDGA k)) (fun n ↦ dgExtModule (U n) (kroneckerMarkRes k))
      (fun n ↦ dgExtModule (V n) (kroneckerMarkRes k)) := by
  obtain ⟨_, Ls, hL, a, b⟩ := hl.cells (D := B.oppFD)
  obtain ⟨_, Rs, hR, c, d⟩ := hr.cells (D := B)
  exact I.pairKernel F φ ψ hφ hr.epi hi hf hI hF hu hv hu' hv' Ls Rs hL hR a c U V hU hV
    (fun n i ↦ leftTest_vanish φ (hL i) (b i) (hV n)
      (((I.homRestrictIso φ).app (X n)).symm ≪≫ ei n))
    (fun n i ↦ rightTest_vanish ψ (d i) (((F.homRestrictIso ψ).app (X n)).symm ≪≫ ef n))
    X ei ef

end ColRep
end IntegralARC.Kernel
