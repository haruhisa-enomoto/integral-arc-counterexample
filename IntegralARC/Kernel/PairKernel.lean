module

public import IntegralARC.Kernel.BimoduleResolution

/-! # Finite kernels on families of pairs

A single kernel may act between two different families, for instance when only one of
two coordinates changes. Work with derived tensors and their right adjoints so that
the specification is invariant under replacing a kernel by a resolution.
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory CategoryTheory.Limits IntegralARC.Lift
open DifferentialGraded DifferentialGradedModule DifferentialGradedAlgebra DifferentialGraded.Bimodule

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

variable {R : Type} [CommRing R]

/-- A common finite cell kernel relating the right family to the left family by
tensor, and the left to the right by derived Hom. -/
def PairKernel (B : FiniteDirectedDGA R)
    (U V : ℕ → DifferentialGradedModule.{0, 0, 0} B.toDGA) : Prop :=
  ∃ K : DifferentialGradedModule.{0, 0, 0} B.envelopingFD.toDGA,
    B.envelopingFD.HasFiniteVertexCell K ∧
    ∀ n, Nonempty ((derivedTensorFunctor (bimOf K)).obj ((toDerivedCategory' B.toDGA).obj (V n)) ≅
      (toDerivedCategory' B.toDGA).obj (U n)) ∧
      Nonempty ((rHomOf K).obj ((toDerivedCategory' B.toDGA).obj (U n)) ≅
        (toDerivedCategory' B.toDGA).obj (V n))

variable [IsDomain R] [IsPrincipalIdealRing R] (B : FiniteDirectedDGA R)

local notation "Q" => toDerivedCategory' B.toDGA
local notation "QE" => toDerivedCategory' B.envelopingFD.toDGA
local notation "W" => kroneckerDGA R

/-- **Stabilize a graph of two substitutions.** All the hypotheses on the graph are
about the explicit bimodule, before choosing any projective replacement. -/
theorem pairKernel_of_graph {D : DifferentialGradedAlgebra.{0, 0} R}
    (I F : Bimodule B.toDGA D) (hI : kProj D I.rightModule) (hF : kProj D F.rightModule)
    (db : Lift.GradedDualBasis F) [IsIso (adjD I).counit] [IsIso (adjD F).counit]
    {ιL ιR : Type}
    (Ls : ιL → DifferentialGradedModule.{0, 0, 0} B.oppFD.toDGA)
    (Rs : ιR → DifferentialGradedModule.{0, 0, 0} B.toDGA)
    (hL : ∀ i, B.oppFD.HasFiniteVertexCell (Ls i)) (hR : ∀ j, B.HasFiniteVertexCell (Rs j))
    (hLeft : letI := bimodK1_isCompact B.oppFD B Ls hL
      WindowLift.localCompactImage (bimodK1 B.oppFD B Ls)
        ((QE).obj (toTensorModule B.toDGA B.toDGA (columnGraph I F))))
    (hRight : letI := bimodK2_isCompact B.oppFD B Rs hR
      WindowLift.localCompactImage (bimodK2 B.oppFD B Rs)
        ((QE).obj (toTensorModule B.toDGA B.toDGA (columnGraph I F))))
    (U V : ℕ → DifferentialGradedModule.{0, 0, 0} B.toDGA)
    (hU : ∀ n, B.HasFiniteVertexCell (U n)) (hV : ∀ n, B.HasFiniteVertexCell (V n))
    (hVL : ∀ n i, IsZero (UpperIdem.dQ
      (tensorObj (bimG (dgExtModule (Ls i) (regularModule B.toDGA))) (V n))))
    (hUR : ∀ n j, HomInZero ((Q).obj (Rs j)) (U n))
    (X : ℕ → derivedCategory' D)
    (ei : ∀ n, (rHomD I).obj (X n) ≅ (Q).obj (V n))
    (ef : ∀ n, (rHomD F).obj (X n) ≅ (Q).obj (U n)) :
    PairKernel (B.tensorFD (W)) (fun n ↦ dgExtModule (U n) (kroneckerMarkRes R))
      (fun n ↦ dgExtModule (V n) (kroneckerMarkRes R)) := by
  obtain ⟨M, hM, hMr, ⟨e⟩, ⟨t⟩⟩ := exists_graph_resolution B (columnGraph I F)
  have h1 := bimodK1_isCompact B.oppFD B Ls hL
  have h2 := bimodK2_isCompact B.oppFD B Rs hR
  obtain ⟨ML, hML, ⟨l⟩⟩ := hLeft
  let hlocL := Nonempty.intro (l ≪≫ (WindowLift.localize (bimodK1 B.oppFD B Ls)).mapIso e.symm)
  obtain ⟨MR, hMR, ⟨r⟩⟩ := hRight
  let hlocR := Nonempty.intro (r ≪≫ (WindowLift.localize (bimodK2 B.oppFD B Rs)).mapIso e.symm)
  let back (n : ℕ) : (Q).obj (tensorObj (bimOf M) (V n)) ≅ (Q).obj (U n) :=
    (tensorDerivedIso (bimOf M) (hV n).leftOrthogonal_acyclic).symm ≪≫ t.app _ ≪≫
      (derivedTensorFunctor (columnGraph I F)).mapIso (ei n).symm ≪≫
      columnGraphBack I F hI hF db (X n) ≪≫ ef n
  let adv (n : ℕ) : (rHomOf M).obj ((Q).obj (U n)) ≅ (Q).obj (V n) :=
    (homIsoTensorIso t).app _ ≪≫ (rHomD (columnGraph I F)).mapIso (ef n).symm ≪≫
      columnGraphAdv I F hI hF db (X n) ≪≫ ei n
  obtain ⟨K, hK, h⟩ := exists_stab_pair_kernel B Ls Rs hL hR M hM hMr ML MR hML hMR
    hlocL hlocR U V hU hV hVL hUR back adv
  refine ⟨K, hK, fun n ↦ ?_⟩
  obtain ⟨⟨a⟩, ⟨b⟩⟩ := h n
  have u := hasFiniteVertexCell_dgExtModule B (W) (hU n) (kroneckerMarkRes_cell R)
  have v := hasFiniteVertexCell_dgExtModule B (W) (hV n) (kroneckerMarkRes_cell R)
  exact ⟨⟨tensorDerivedIso _ v.leftOrthogonal_acyclic ≪≫ b⟩,
    ⟨(homDualTensorIso K hK u).symm ≪≫ a⟩⟩

end IntegralARC.Kernel
