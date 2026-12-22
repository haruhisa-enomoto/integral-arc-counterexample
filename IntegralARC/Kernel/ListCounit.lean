module

public import IntegralARC.Kernel.RowNullHom
public import IntegralARC.Kernel.CounitCriterion
public import IntegralARC.Kernel.QuotientAdjHom
public import StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorHom
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorCounitDevissage

/-! # The counit of a column bimodule from its pairing map

Let `P` be the column bimodule of a matrix representation `ρ` of a ranked source `B` over a
target path algebra `R`, with vertex idempotents whose paths have bounded degrees. Take for `S`
the small cone of the row module and for `s` its augmentation into the rows, which present
`Hom_R(P, R)`. Then the adjoint of `s` is the strict pairing map `ψ : S ⊗_B P → R`,
`ψ (z ⊗ y) = ∑ p, (aug z) p * y p` (`pairing_pure`), and the counit of
`- ⊗ᴸ_B P ⊣ RHom_R(P, -)` is invertible as soon as `ψ` is a quasi-isomorphism
(`isIso_counit_of_pairing`).
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory DifferentialGradedModule DifferentialGraded DifferentialGraded.Bimodule
  MulOpposite TauCeti TauCeti.PathAlgebra IntegralARC.Lift

variable {k : Type} [CommRing k] {n : ℕ} [Quiver.{0} (Fin n)] (D : QuiverDGData k (n := n))
  {Pos : Type} [Fintype Pos] [DecidableEq Pos] {ε : Pos → D.algebra.A}
  (hε0 : ∀ p, ε p ∈ D.algebra.grading 0) (hεi : ∀ p, ε p * ε p = ε p)
  (hεd : ∀ p, D.algebra.d (ε p) = 0)
  {ns : ℕ} [Quiver.{0} (Fin ns)] [∀ i j : Fin ns, DecidableEq (i ⟶ j)]
  (Ds : QuiverDGData k (n := ns))
  (ρ : Ds.algebra.A →ₐ[k] Matrix Pos Pos D.algebra.A)
  (hcut : ∀ a, Matrix.diagonal ε * ρ a * Matrix.diagonal ε = ρ a * Matrix.diagonal ε)
  (hcut' : ∀ a, Matrix.diagonal ε * ρ a * Matrix.diagonal ε = Matrix.diagonal ε * ρ a)
  (hgr : ∀ m a, a ∈ Ds.algebra.grading m → ρ a ∈ mxGr D.algebra m)
  (hd : CutD D.algebra (ε := ε) ρ)

local notation "Nb" => colBim D.algebra hε0 hεi hεd ρ hgr hd hcut
local notation "Row" => rowModule D.algebra hε0 hεi hεd ρ hcut' hgr hd
local notation "Sres" => Ds.rightDiagonalResolution (Row)

/-- The augmentation of the row resolution, read in the rows presenting `Hom_R(P, R)`. -/
def rowAug : Sres ⟶ (homPresentation (Nb) (regularModule D.algebra)).module :=
  Ds.rightDiagonalAugmentation (Row) ≫
    (rowHomIso D.algebra hε0 hεi hεd ρ hcut' hgr hd hcut).hom

/-- The strict pairing `S ⊗_B P → R`: the adjoint of the augmentation. -/
def pairing : (tensorCompFunctor (Nb)).obj (Sres) ⟶ regularModule D.algebra :=
  (tensorHomEquiv (Nb) (Sres) (regularModule D.algebra)).symm
    (rowAug D hε0 hεi hεd Ds ρ hcut hcut' hgr hd)

/-- **The pairing on pure tensors.** -/
theorem pairing_pure (p : ℤ) (z : (Sres).grading p) (y : (Nb).rightModule.M) :
    (pairing D hε0 hεi hεd Ds ρ hcut hcut' hgr hd).toFun
        ((tensorPure (Nb) (Sres)).toLinearMap (z : (Sres).M) y) =
      rowV D.algebra hε0 hεi hεd ρ hcut' hgr hd
          ((Ds.rightDiagonalAugmentation (Row)).toFun (z : (Sres).M)) ⬝ᵥ
        colV D.algebra hε0 hεi hεd y := by
  rw [pairing, tensorHomEquiv_symm_pure]
  have h := HomModuleData.compare_homogeneousEquiv
    (rowHomModuleData D.algebra hε0 hεi hεd ρ hcut' hgr hd hcut)
    (homPresentation (Nb) (regularModule D.algebra)) p
    ⟨(Ds.rightDiagonalAugmentation (Row)).toFun (z : (Sres).M),
      (Ds.rightDiagonalAugmentation (Row)).map_grading p _ z.2⟩
  exact congrArg (fun f ↦ f.val y) h

/-- The augmentation into the internal Hom functor. -/
def rowAugF : Sres ⟶ (homModuleFunctor Ds.algebra D.algebra (Nb).rightModule (Nb).leftAction).obj
    (regularModule D.algebra) :=
  rowAug D hε0 hεi hεd Ds ρ hcut hcut' hgr hd

/-- The resolution map `S → Hom_R(P, R)` in the homotopy category. -/
def rowResMap : (toHomotopyCategory Ds.algebra).obj (Sres) ⟶ (homK (Nb)).obj (regK D.algebra) :=
  (toHomotopyCategory Ds.algebra).map (rowAugF D hε0 hεi hεd Ds ρ hcut hcut' hgr hd) ≫
    (homHomotopyDescent (Nb).rightModule (Nb).leftAction).inv.app (regularModule D.algebra)

theorem isIso_Q_rowResMap :
    IsIso ((quasiIsomorphisms' Ds.algebra).Q.map (rowResMap D hε0 hεi hεd Ds ρ hcut hcut' hgr hd)) := by
  have h1 : IsIso ((quasiIsomorphisms' Ds.algebra).Q.map ((toHomotopyCategory Ds.algebra).map
      (Ds.rightDiagonalAugmentation (Row)))) :=
    (isIso_q_map_toHomotopyCategory_map_iff _ _).mpr (Ds.rightDiagonalAugmentation_quasiIso _)
  have h2 : rowAugF D hε0 hεi hεd Ds ρ hcut hcut' hgr hd = Ds.rightDiagonalAugmentation (Row) ≫
      (rowHomIso D.algebra hε0 hεi hεd ρ hcut' hgr hd hcut).hom := rfl
  rw [rowResMap, Functor.map_comp, h2]
  erw [Functor.map_comp, Functor.map_comp]
  exact IsIso.comp_isIso' (IsIso.comp_isIso' h1 (Iso.isIso_hom ((quasiIsomorphisms' Ds.algebra).Q.mapIso
    ((toHomotopyCategory Ds.algebra).mapIso (rowHomIso D.algebra hε0 hεi hεd ρ hcut' hgr hd hcut)))))
    (Functor.map_isIso _ _)

theorem rowResMap_adjoint :
    ((adjK (Nb)).homEquiv _ _).symm (rowResMap D hε0 hεi hεd Ds ρ hcut hcut' hgr hd) =
      (tensorCompFunctor_quotient (Nb)).inv.app (Sres) ≫
        (toHomotopyCategory D.algebra).map (pairing D hε0 hεi hεd Ds ρ hcut hcut' hgr hd) :=
  Quotient.adjunctionOfSquares_homEquiv_symm (homotopyRel Ds.algebra) (homotopyRel D.algebra)
    (tensorCompFunctor_adj_homModuleFunctor (Nb)) (tensorCompFunctor_quotient (Nb))
    (homHomotopyDescent (Nb).rightModule (Nb).leftAction).symm
    (rowAugF D hε0 hεi hεd Ds ρ hcut hcut' hgr hd)

/-- **The counit criterion for a column bimodule.** If the strict pairing
`S ⊗_B P → R` is a quasi-isomorphism, the counit of `- ⊗ᴸ_B P ⊣ RHom_R(P, -)` is invertible. -/
theorem isIso_counit_of_pairing (w : Pos → Fin n) (hw : ∀ p, ε p = vertexIdempotent k (w p))
    (hbound : ∀ p, ∃ top : ℤ, ∀ x : Quiver.TotalPath (Fin n), x.1 = w p → pathWt D x ≤ top)
    (μ : (Σ i j : Fin ns, i ⟶ j) → ℕ)
    (hμ : ∀ b : (Σ i j : Fin ns, i ⟶ j), Ds.algebra.d (ofArrow b.2.2) ∈
      QuiverDGData.rankSpan k (fun c ↦ μ c < μ b))
    (N : ℕ) (hN : ∀ b, μ b < N)
    (hψ : QuasiIso ((forgetToCochainComplex D.algebra).map
      (pairing D hε0 hεi hεd Ds ρ hcut hcut' hgr hd))) :
    IsIso (adjD (Nb)).counit := by
  have hS := rowResolution_leftOrthogonal D hε0 hεi hεd Ds ρ hcut' hgr hd w hw hbound μ hμ N hN
  have := isIso_Q_rowResMap D hε0 hεi hεd Ds ρ hcut hcut' hgr hd
  have : IsIso ((quasiIsomorphisms' D.algebra).Q.map
      (((adjK (Nb)).homEquiv _ _).symm (rowResMap D hε0 hεi hεd Ds ρ hcut hcut' hgr hd))) := by
    rw [rowResMap_adjoint, Functor.map_comp]
    have : IsIso ((quasiIsomorphisms' D.algebra).Q.map ((toHomotopyCategory D.algebra).map
        (pairing D hε0 hεi hεd Ds ρ hcut hcut' hgr hd))) :=
      (isIso_q_map_toHomotopyCategory_map_iff _ _).mpr hψ
    infer_instance
  exact isIso_counit_of_resolution (Nb) (colModule_leftOrthogonal D.algebra hε0 hεi hεd)
    (colModule_isCompact D.algebra hε0 hεi hεd) hS
    (rowResMap D hε0 hεi hεd Ds ρ hcut hcut' hgr hd)

end IntegralARC.Kernel
