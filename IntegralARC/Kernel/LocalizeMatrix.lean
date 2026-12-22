module

public import IntegralARC.Kernel.RestrictLocal
public import IntegralARC.Kernel.LocalizeUniversal
public import IntegralARC.Kernel.GraphBimodule
public import IntegralARC.Lift.Triangulated.CompactKernelRecognition
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedRestrictionTriangulated
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorTriangulated
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedCategoryCoproducts

/-! # Localizing at the matrix test cones is restriction of the extension

Let `φ : B → S` adjoin matrix inverse blocks to an ordered quiver presentation and suppose `φ` is
a homological epimorphism. The localization of `D(B)` at the shifts of the matrix test cones is
`M ↦ φ^* (M ⊗ᴸ_B S)` (`nonempty_localize_iso`): derived restrictions are exactly the local
objects (`restrict_local`, `exists_restrict_iso_of_local`). -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated ObjectProperty
  DifferentialGraded DifferentialGradedModule DifferentialGraded.Bimodule TauCeti
  TauCeti.PathAlgebra IntegralARC.Lift IntegralARC.WindowLift

attribute [local instance 10000] instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

variable {R : Type} [CommRing R] {n : ℕ} [Quiver.{0} (Fin n)] [∀ i j : Fin n, Finite (i ⟶ j)]

section

variable (D : OrderedQuiverDGData R (n := n)) {ι : Type} {p q : ι → ℕ}
  (xs : ∀ k, Fin (p k) → Fin n) (ys : ∀ k, Fin (q k) → Fin n)
  (σ : ∀ k, Fin (q k) → Fin (p k) → pathAlgebra R (Fin n))
  (hl : ∀ k b a, vertexIdempotent R (ys k b) * σ k b a = σ k b a)
  (hr : ∀ k b a, σ k b a * vertexIdempotent R (xs k a) = σ k b a)
  (hdeg : ∀ k b a, σ k b a ∈ gradeBy R D.degree 0)
  (hclosed : ∀ k b a, liftDerivation R D.degree D.boundary (σ k b a) = 0)

/-- The matrix test cones in the derived category. -/
abbrev matTests (k : ι) : derivedCategory' D.finiteDirectedDGA.toDGA :=
  (toDerivedCategory' D.finiteDirectedDGA.toDGA).obj
    (testCone (A := D.finiteDirectedDGA) (xs k) (ys k) (σ k) (hl k) (hdeg k) (hclosed k))

theorem testCone_hasFiniteVertexCell (k : ι) :
    D.finiteDirectedDGA.HasFiniteVertexCell
      (testCone (A := D.finiteDirectedDGA) (xs k) (ys k) (σ k) (hl k) (hdeg k) (hclosed k)) :=
  FiniteDirectedDGA.HasFiniteVertexCell.cone _
    (FiniteDirectedDGA.HasFiniteVertexCell.directSumFin fun _ ↦
      FiniteDirectedDGA.HasFiniteVertexCell.vertexProj _)
    (FiniteDirectedDGA.HasFiniteVertexCell.directSumFin fun _ ↦
      FiniteDirectedDGA.HasFiniteVertexCell.vertexProj _)

instance matTests_isCompact (k : ι) :
    IsCompactObject.{0} (matTests D xs ys σ hl hdeg hclosed k) :=
  (testCone_hasFiniteVertexCell D xs ys σ hl hdeg hclosed k).isCompactObject

end

/-- Every object of the derived category is a DG module. -/
theorem exists_toDerivedCategory_iso {A : DifferentialGradedAlgebra.{0, 0} R}
    (Z : derivedCategory' A) :
    ∃ X : DifferentialGradedModule.{0, 0, 0} A, Nonempty ((toDerivedCategory' A).obj X ≅ Z) := by
  obtain ⟨M, rfl⟩ := (Localization.Construction.objEquiv (quasiIsomorphisms' A)).surjective Z
  rw [Localization.Construction.objEquiv_apply]
  exact ⟨M.as, ⟨Iso.refl _⟩⟩

/-- Derived restriction of a DG module is its restriction. -/
def derivedRestrictionObjIso {A S : DifferentialGradedAlgebra.{0, 0} R} (φ : A.Hom S)
    (X : DifferentialGradedModule.{0, 0, 0} S) :
    (derivedRestriction φ).obj ((toDerivedCategory' S).obj X) ≅
      (toDerivedCategory' A).obj (restrictScalars φ X) :=
  (derivedRestrictionFactorization φ).app ((toHomotopyCategory S).obj X) ≪≫
    (quasiIsomorphisms' A).Q.mapIso ((restrictScalarsHomotopyFunctorIso φ).app X)

theorem localObjects_of_iso {D : Type*} [Category D] [Preadditive D] [HasZeroObject D]
    [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
    [LocallySmall.{0} D] [HasCoproducts.{0} D] {ι : Type} (K : ι → D)
    [∀ i, IsCompactObject.{0} (K i)] {Y Y' : D} (e : Y ≅ Y') (h : localObjects K Y) :
    localObjects K Y' :=
  (localObjects_iff K Y').mpr fun i n f ↦ by
    have := (localObjects_iff K Y).mp h i n (f ≫ e.inv)
    exact (cancel_mono e.inv).mp (by rw [this, Limits.zero_comp])

section

variable (D : OrderedQuiverDGData R (n := n)) {ι : Type} {p q : ι → ℕ}
  (xs : ∀ k, Fin (p k) → Fin n) (ys : ∀ k, Fin (q k) → Fin n)
  (σ : ∀ k, Fin (q k) → Fin (p k) → pathAlgebra R (Fin n))
  (hl : ∀ k b a, vertexIdempotent R (ys k b) * σ k b a = σ k b a)
  (hr : ∀ k b a, σ k b a * vertexIdempotent R (xs k a) = σ k b a)
  (hdeg : ∀ k b a, σ k b a ∈ gradeBy R D.degree 0)
  (hclosed : ∀ k b a, liftDerivation R D.degree D.boundary (σ k b a) = 0)

/-- **Derived restrictions are local.** -/
theorem derivedRestriction_local
    (Z : derivedCategory' (matAlgebra xs ys D.toQuiverDGData σ hl hr hdeg hclosed)) :
    localObjects (matTests D xs ys σ hl hdeg hclosed)
      ((derivedRestriction (matHom xs ys D.toQuiverDGData σ hl hr hdeg hclosed)).obj Z) := by
  obtain ⟨X, ⟨e⟩⟩ := exists_toDerivedCategory_iso Z
  refine localObjects_of_iso _ (((derivedRestriction _).mapIso e).symm.trans
    (derivedRestrictionObjIso _ X)).symm ((localObjects_iff _ _).mpr fun k m f ↦ ?_)
  exact restrict_local D xs ys σ hl hr hdeg hclosed X k m f

/-- **Local objects are derived restrictions.** -/
theorem exists_derivedRestriction_iso (Y : derivedCategory' D.finiteDirectedDGA.toDGA)
    (hY : localObjects (matTests D xs ys σ hl hdeg hclosed) Y) :
    ∃ Z, Nonempty
      ((derivedRestriction (matHom xs ys D.toQuiverDGData σ hl hr hdeg hclosed)).obj Z ≅ Y) := by
  obtain ⟨X, ⟨e⟩⟩ := exists_toDerivedCategory_iso Y
  obtain ⟨P, f, hf, hP⟩ := exists_quasiIso_leftOrthogonal_acyclic D.finiteDirectedDGA.toDGA X
  have : IsIso ((toDerivedCategory' D.finiteDirectedDGA.toDGA).map f) :=
    (isIso_q_map_toHomotopyCategory_map_iff _ f).mpr hf
  let eP := asIso ((toDerivedCategory' D.finiteDirectedDGA.toDGA).map f) ≪≫ e
  have hPl := localObjects_of_iso _ eP.symm hY
  obtain ⟨Z, ⟨g⟩⟩ := exists_restrict_iso_of_local D xs ys σ hl hr hdeg hclosed P hP
    fun k m u ↦ (localObjects_iff _ _).mp hPl k m u
  exact ⟨(toDerivedCategory' _).obj Z, ⟨derivedRestrictionObjIso _ Z ≪≫
    (toDerivedCategory' _).mapIso g ≪≫ eP⟩⟩

/-- **The localization at the matrix test cones is restriction of the extension**, when adjoining
the inverse blocks is a homological epimorphism. -/
theorem nonempty_localize_iso
    (hEpi : IsHomologicalEpi (matHom xs ys D.toQuiverDGData σ hl hr hdeg hclosed))
    (M : derivedCategory' D.finiteDirectedDGA.toDGA) :
    Nonempty (((localize (matTests D xs ys σ hl hdeg hclosed)).obj M).obj ≅
      (derivedRestriction (matHom xs ys D.toQuiverDGData σ hl hr hdeg hclosed)).obj
        ((derivedTensorFunctor
          (Bimodule.regular (matHom xs ys D.toQuiverDGData σ hl hr hdeg hclosed))).obj M)) := by
  have : IsIso (derivedTensorFunctor_adj_derivedRestriction
    (matHom xs ys D.toQuiverDGData σ hl hr hdeg hclosed)).counit := hEpi
  exact ⟨@localizeIsoOfAdjunction.{0, 1, 1, 1, 1} (derivedCategory' D.finiteDirectedDGA.toDGA) _
    inferInstance _ _ _ _ _ _ _ _ (matTests D xs ys σ hl hdeg hclosed) _ _ _ _ _
    (derivedTensorFunctor_adj_derivedRestriction
      (matHom xs ys D.toQuiverDGData σ hl hr hdeg hclosed)) this
    (derivedRestriction_local D xs ys σ hl hr hdeg hclosed)
    (exists_derivedRestriction_iso D xs ys σ hl hr hdeg hclosed) M⟩

end

end IntegralARC.Kernel
