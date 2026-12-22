module

public import IntegralARC.Kernel.RowModule
public import IntegralARC.Kernel.ProjectiveComposition
public import IntegralARC.Lift.GradedDualBasis

/-! # The graph through two column bimodules

The coordinate projections and column generators form a graded dual basis, also over a
target DG algebra infinite over the ground ring. Thus we can use tensor with the dual
column in place of derived Hom. The two counits give the two orbit identities separately.
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory DifferentialGraded DifferentialGradedModule MulOpposite
open DifferentialGraded.Bimodule

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

variable {k : Type} [CommRing k] {B : DifferentialGradedAlgebra.{0, 0} k}
  (R : DifferentialGradedAlgebra.{0, 0} k)

section Column

variable {Pos : Type} [Fintype Pos] [DecidableEq Pos] {ε : Pos → R.A}
  (hε0 : ∀ p, ε p ∈ R.grading 0) (hεi : ∀ p, ε p * ε p = ε p) (hεd : ∀ p, R.d (ε p) = 0)

/-- Projection to one column coordinate. -/
def colCoord (p : Pos) : HomogeneousMap R (colModule R hε0 hεi hεd) (regularModule R) 0 :=
  ⟨{ toFun := fun x ↦ colV R hε0 hεi hεd x p
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl },
   fun i x hx ↦ by
     simp only [add_zero]
     exact (show ∀ q, colV R hε0 hεi hεd x q ∈ R.grading i from hx) p,
   fun _ _ ↦ rfl⟩

/-- The dual basis requires neither finiteness of the coefficient algebra nor freeness
of its idempotent summands. -/
def colDualBasis (ρ : B.A →ₐ[k] Matrix Pos Pos R.A)
    (hcut : ∀ a, Matrix.diagonal ε * ρ a * Matrix.diagonal ε = ρ a * Matrix.diagonal ε)
    (hgr : ∀ m a, a ∈ B.grading m → ρ a ∈ mxGr R m)
    (hd : CutD R (ε := ε) ρ) :
    Lift.GradedDualBasis (colBimodule R hε0 hεi hεd ρ hcut hgr hd) where
  m := Fintype.card Pos
  sh _ := 0
  δ s := colGen R hε0 hεi hεd ((Fintype.equivFin Pos).symm s)
  δ_mem s := by rw [neg_zero]; exact colGen_mem R hε0 hεi hεd _
  φ s := colCoord R hε0 hεi hεd ((Fintype.equivFin Pos).symm s)
  recon x := by
    let f := fun p ↦ op (colV R hε0 hεi hεd x p) • colGen R hε0 hεi hεd p
    exact (sum_colGen R hε0 hεi hεd x).symm.trans
      (Fintype.sum_equiv (Fintype.equivFin Pos).symm
        (f ∘ (Fintype.equivFin Pos).symm) f (fun _ ↦ rfl)).symm

end Column

variable {R} (I F : Bimodule B R)

/-- The graph from the insertion image to the folding image. -/
abbrev columnGraph := compTensor I (homDualBimodule F)

variable (hI : kProj R I.rightModule) (hF : kProj R F.rightModule)
  (db : Lift.GradedDualBasis F)

include hI hF db in
def columnGraphIso : derivedTensorFunctor (columnGraph I F) ≅
    derivedTensorFunctor I ⋙ rHomD F :=
  projectiveCompIso I (homDualBimodule F) hI ≪≫
    Functor.isoWhiskerLeft _ (db.derivedIso hF)

include hI hF db in
def columnGraphBack [IsIso (adjD I).counit] (X : derivedCategory' R) :
    (derivedTensorFunctor (columnGraph I F)).obj ((rHomD I).obj X) ≅ (rHomD F).obj X :=
  ListKernel.backIso (adjD I) (columnGraphIso I F hI hF db) X

include hI hF db in
def columnGraphAdv [IsIso (adjD F).counit] (X : derivedCategory' R) :
    (rHomD (columnGraph I F)).obj ((rHomD F).obj X) ≅ (rHomD I).obj X :=
  ListKernel.advIso (adjD I) (adjD F).fullyFaithfulROfIsIsoCounit (adjD (columnGraph I F))
    (columnGraphIso I F hI hF db) X

end IntegralARC.Kernel
