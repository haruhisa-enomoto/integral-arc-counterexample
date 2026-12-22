module

public import IntegralARC.Kernel.SelfCorner
public import IntegralARC.Kernel.PairKernel

/-! # Honest compact lifts of graphs of list substitutions

The path comparisons are only needed over the two localizations. The
lists at a vertex may change by adding or deleting a known list.
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel.ColRep

open CategoryTheory CategoryTheory.Limits DifferentialGraded DifferentialGradedModule
  DifferentialGraded.Bimodule DifferentialGradedAlgebra WindowLift Lift

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

variable {k : Type} [CommRing k] [IsDomain k] [IsPrincipalIdealRing k]
  {B : FiniteDirectedDGA k} {S T R : DifferentialGradedAlgebra.{0,0} k}
  {P Q : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
  {u : P → Fin B.numVertices} {v : Q → Fin B.numVertices}

set_option quotPrecheck false
local notation "QB" => toDerivedCategory' B.toDGA
local notation "QL" => toDerivedCategory' B.oppFD.toDGA
local notation "QE" => toDerivedCategory' B.envelopingFD.toDGA

theorem lift_right (I : ColRep B.toDGA R P) (F : ColRep T R Q) (ψ : B.toDGA.Hom T)
    (hu : AtVertices B I u) (hv : AtVertices B (F.restrict ψ) v)
    (hv' : BlockLists v F.ε u I.ε) (hF : F.Full)
    {ι : Type} (Rs : ι → DifferentialGradedModule.{0,0,0} B.toDGA)
    (hR : ∀ i, B.HasFiniteVertexCell (Rs i))
    (hr : letI : ∀ i, IsCompactObject.{0} ((QB).obj (Rs i)) := fun i ↦ (hR i).isCompactObject
      PathLocal (fun i ↦ (QB).obj (Rs i)) ψ) :
    letI := bimodK2_isCompact B.oppFD B Rs hR
    localCompactImage (bimodK2 B.oppFD B Rs) ((QE).obj (gTensor I (F.restrict ψ))) := by
  let F₀ := F.restrict ψ
  let K := fun i ↦ (QB).obj (Rs i)
  have : ∀ i, IsCompactObject.{0} (K i) := fun i ↦ (hR i).isCompactObject
  refine localCompactImage_bimodK2 B.oppFD B Rs hR (gTensor I F₀) fun i ↦ ?_
  have h := BlockList.lift K (X := rightCorner F₀ F₀)
    (fun j ↦ rightCornerChart F₀ F₀ hv j) (rightCornerChart I F₀ hu i.rev)
    (hv' i.rev) (F.self_right ψ K hr hF hv)
  change Lifts K (restrictScalars _ ((rowIdem B B i.rev).corner _)) at h
  unfold rowIdem at h
  erw [Fin.rev_rev] at h
  exact h

theorem lift_left (I : ColRep S R P) (φ : B.toDGA.Hom S) (F : ColRep B.toDGA R Q)
    (hu : AtVertices B (I.restrict φ) u) (hv : AtVertices B F v)
    (hu' : BlockLists u I.ε v F.ε) (hI : I.Full)
    {ι : Type} (Ls : ι → DifferentialGradedModule.{0,0,0} B.oppFD.toDGA)
    (hL : ∀ i, B.oppFD.HasFiniteVertexCell (Ls i))
    (hl : letI : ∀ i, IsCompactObject.{0} ((QL).obj (Ls i)) := fun i ↦ (hL i).isCompactObject
      PathLocal (fun i ↦ (QL).obj (Ls i)) (DifferentialGradedAlgebra.oppHom φ)) :
    letI := bimodK1_isCompact B.oppFD B Ls hL
    localCompactImage (bimodK1 B.oppFD B Ls) ((QE).obj (gTensor (I.restrict φ) F)) := by
  let I₀ := I.restrict φ
  let K := fun i ↦ (QL).obj (Ls i)
  have : ∀ i, IsCompactObject.{0} (K i) := fun i ↦ (hL i).isCompactObject
  refine localCompactImage_bimodK1 B.oppFD B Ls hL (gTensor I₀ F) fun i ↦ ?_
  exact BlockList.lift K (X := leftCorner I₀ I₀)
    (fun j ↦ leftCornerChart I₀ I₀ hu j) (leftCornerChart I₀ F hv i)
    (hu'.map (rev R) i) (I.self_left φ K hl hI hu)

/-- The path comparisons and the two list decompositions suffice for the
entire graph step. -/
theorem pairKernel (I : ColRep S R P) (F : ColRep T R Q)
    (φ : B.toDGA.Hom S) (ψ : B.toDGA.Hom T)
    (hφ : IsHomologicalEpi φ) (hψ : IsHomologicalEpi ψ)
    (hi : I.Covers) (hf : F.Covers) (hI : I.Full) (hF : F.Full)
    (hu : AtVertices B (I.restrict φ) u) (hv : AtVertices B (F.restrict ψ) v)
    (hu' : BlockLists u I.ε v F.ε) (hv' : BlockLists v F.ε u I.ε)
    {ιL ιR : Type} (Ls : ιL → DifferentialGradedModule.{0,0,0} B.oppFD.toDGA)
    (Rs : ιR → DifferentialGradedModule.{0,0,0} B.toDGA)
    (hL : ∀ i, B.oppFD.HasFiniteVertexCell (Ls i)) (hR : ∀ i, B.HasFiniteVertexCell (Rs i))
    (hl : letI : ∀ i, IsCompactObject.{0} ((QL).obj (Ls i)) := fun i ↦ (hL i).isCompactObject
      PathLocal (fun i ↦ (QL).obj (Ls i)) (DifferentialGradedAlgebra.oppHom φ))
    (hr : letI : ∀ i, IsCompactObject.{0} ((QB).obj (Rs i)) := fun i ↦ (hR i).isCompactObject
      PathLocal (fun i ↦ (QB).obj (Rs i)) ψ)
    (U V : ℕ → DifferentialGradedModule.{0,0,0} B.toDGA)
    (hU : ∀ n, B.HasFiniteVertexCell (U n)) (hV : ∀ n, B.HasFiniteVertexCell (V n))
    (hVL : ∀ n i, IsZero (UpperIdem.dQ
      (tensorObj (bimG (dgExtModule (Ls i) (regularModule B.toDGA))) (V n))))
    (hUR : ∀ n j, HomInZero ((QB).obj (Rs j)) (U n))
    (X : ℕ → derivedCategory' R)
    (ei : ∀ n, (rHomD (I.restrict φ).bim).obj (X n) ≅ (QB).obj (V n))
    (ef : ∀ n, (rHomD (F.restrict ψ).bim).obj (X n) ≅ (QB).obj (U n)) :
    PairKernel (B.tensorFD (kroneckerDGA k)) (fun n ↦ dgExtModule (U n) (kroneckerMarkRes k))
      (fun n ↦ dgExtModule (V n) (kroneckerMarkRes k)) := by
  have := I.restrict_counit φ hφ hi hI
  have := F.restrict_counit ψ hψ hf hF
  exact pairKernel_of_graph B (I.restrict φ).bim (F.restrict ψ).bim
    (I.restrict φ).projective (F.restrict ψ).projective (F.restrict ψ).db Ls Rs hL hR
    (I.lift_left φ (F.restrict ψ) hu hv hu' hI Ls hL hl)
    ((I.restrict φ).lift_right F ψ hu hv hv' hF Rs hR hr) U V hU hV hVL hUR X ei ef

end IntegralARC.Kernel.ColRep
