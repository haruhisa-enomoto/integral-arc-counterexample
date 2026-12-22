module

public import IntegralARC.Lift.QuiverMarkCochains
public import StacksFrontier.Algebra.DifferentialGraded.Module.HomComplexExtGeneral
public import StacksFrontier.Algebra.DifferentialGraded.Module.CanonicalDeltaFunctorStacksSign
import Mathlib.Algebra.Category.Grp.Zero

/-! # Derived maps between dual marks of an ordered quiver

When the small cone of a dual mark is homotopically projective, the cohomology of
its Hom complex into a second mark computes derived maps between the two marks.
-/

@[expose] public noncomputable section

namespace IntegralARC.Lift.QuiverDGData

open CategoryTheory DifferentialGradedModule TauCeti TauCeti.PathAlgebra

variable {R : Type} [CommRing R] {n : ℕ} [Quiver (Fin n)] [∀ i j : Fin n, DecidableEq (i ⟶ j)]
variable (D : QuiverDGData R (n := n))
variable {S T : Type} [AddCommGroup S] [Module R S] [AddCommGroup T] [Module R T]
variable (ρS : D.algebra.Hom (DifferentialGradedAlgebra.degreeZero R (Module.End R S)))
  (ρT : D.algebra.Hom (DifferentialGradedAlgebra.degreeZero R (Module.End R T)))

/-- A dual mark in the derived category. -/
abbrev derivedMarkOf : derivedCategory' D.algebra :=
  (toDerivedCategory' D.algebra).obj (rightMarkOf ρS)

/-- The small cone represents the dual mark in the derived category. -/
def derivedMarkOfResolutionIso :
    (toDerivedCategory' D.algebra).obj (D.rightDiagonalResolution (rightMarkOf ρS)) ≅
      D.derivedMarkOf ρS := by
  letI : IsIso ((toDerivedCategory' D.algebra).map
      (D.rightDiagonalAugmentation (rightMarkOf ρS))) :=
    isIso_q_map_toHomotopyCategory_map (D.rightDiagonalAugmentation (rightMarkOf ρS))
      (D.rightDiagonalAugmentation_quasiIso (rightMarkOf ρS))
  exact asIso ((toDerivedCategory' D.algebra).map (D.rightDiagonalAugmentation (rightMarkOf ρS)))

/-- With a homotopically projective small cone, Hom cohomology computes derived maps. -/
def derivedMarkOf_homComplexEquiv
    (hP : (acyclic' D.algebra).leftOrthogonal
      ((toHomotopyCategory D.algebra).obj (D.rightDiagonalResolution (rightMarkOf ρS))))
    (j : ℤ) :
    ↥((General.homComplex D.algebra (D.rightDiagonalResolution (rightMarkOf ρS))
        (rightMarkOf ρT)).homology j) ≃
      (D.derivedMarkOf ρS ⟶ (D.derivedMarkOf ρT)⟦j⟧) := by
  let H := toHomotopyCategory D.algebra
  let Q := (quasiIsomorphisms' D.algebra).Q
  let P := H.obj (D.rightDiagonalResolution (rightMarkOf ρS))
  let N := H.obj (rightMarkOf ρT)
  have h := bijective_q_map_of_leftOrthogonal hP (N⟦j⟧)
  exact (General.homComplexHomologyEquiv D.algebra (D.rightDiagonalResolution (rightMarkOf ρS))
      (rightMarkOf ρT) j).toEquiv.trans
    ((Equiv.ofBijective (Q.map : (P ⟶ N⟦j⟧) → _) h).trans
      (Iso.homCongr (D.derivedMarkOfResolutionIso ρS) ((Q.commShiftIso j).app N)))

end IntegralARC.Lift.QuiverDGData

namespace IntegralARC.Lift.QuiverDGData

open CategoryTheory DifferentialGradedModule TauCeti TauCeti.PathAlgebra

variable {R : Type} [CommRing R] {n : ℕ} [Quiver (Fin n)] [∀ i j : Fin n, DecidableEq (i ⟶ j)]
variable (D : QuiverDGData R (n := n))
variable {S T : Type} [AddCommGroup S] [Module R S] [AddCommGroup T] [Module R T]
variable (ρS : D.algebra.Hom (DifferentialGradedAlgebra.degreeZero R (Module.End R S)))
  (ρT : D.algebra.Hom (DifferentialGradedAlgebra.degreeZero R (Module.End R T)))

/-- If every degree-`j` cycle of the cone Hom complex is a boundary, the derived maps
in degree `j` vanish. -/
theorem derivedMarkOf_hom_subsingleton
    (hP : (acyclic' D.algebra).leftOrthogonal
      ((toHomotopyCategory D.algebra).obj (D.rightDiagonalResolution (rightMarkOf ρS))))
    (j : ℤ)
    (hex : ∀ f : D.MarkMap ρS ρT j, homogeneousMapDifferential D.algebra f = 0 →
      ∃ g : D.MarkMap ρS ρT (j - 1),
        (homogeneousMapDifferential D.algebra g : D.MarkMap ρS ρT (j - 1 + 1)).val = f.val) :
    Subsingleton (D.derivedMarkOf ρS ⟶ (D.derivedMarkOf ρT)⟦j⟧) := by
  let L := D.rightDiagonalResolution (rightMarkOf ρS)
  let M := rightMarkOf ρT
  suffices h : Subsingleton ↥((General.homComplex D.algebra L M).homology j) from
    (D.derivedMarkOf_homComplexEquiv ρS ρT hP j).symm.injective.subsingleton
  suffices h : Subsingleton (↥(AddCommGrpCat.Hom.hom (General.homSc D.algebra L M j).g).ker ⧸
      (General.homSc D.algebra L M j).abToCycles.range) from
    (General.homScHomologyEquiv D.algebra L M j).injective.subsingleton
  refine ⟨fun x y ↦ ?_⟩
  induction x using QuotientAddGroup.induction_on with | H x => ?_
  induction y using QuotientAddGroup.induction_on with | H y => ?_
  have hmem (c : ↥(AddCommGrpCat.Hom.hom (General.homSc D.algebra L M j).g).ker) :
      c ∈ (General.homSc D.algebra L M j).abToCycles.range := by
    have hc : homogeneousMapDifferential D.algebra (General.scX₂ D.algebra L M j c.1) = 0 :=
      (General.homSc_g_eq_zero_iff D.algebra L M j c.1).mp c.2
    obtain ⟨g, hg⟩ := hex _ hc
    refine ⟨(General.scX₁ D.algebra L M j).symm g, ?_⟩
    apply Subtype.ext
    apply (General.scX₂ D.algebra L M j).injective
    apply Subtype.ext
    have h := General.homSc_f_val D.algebra L M j ((General.scX₁ D.algebra L M j).symm g)
    rw [AddEquiv.apply_symm_apply] at h
    exact h.trans hg
  rw [QuotientAddGroup.eq_iff_sub_mem]
  exact hmem _

end IntegralARC.Lift.QuiverDGData
