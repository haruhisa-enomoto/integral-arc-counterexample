module

public import IntegralARC.Kernel.CompactLocalization
public import IntegralARC.Kernel.Transpose
public import IntegralARC.Kernel.OppositePresentation
public import StacksFrontier.Algebra.DifferentialGraded.HomotopyRetractDerived

/-! # Transporting compact localizations across graded anti-isomorphisms -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory DifferentialGradedModule DifferentialGraded.Bimodule DifferentialGradedAlgebra
  TauCeti TauCeti.PathAlgebra IntegralARC.Lift

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

variable {R : Type} [CommRing R] {A B C D : DifferentialGradedAlgebra.{0,0} R}

theorem CompactLocalization.of_inverse (f : A.Hom B) (g : B.Hom A)
    (h : g.comp f = A.idHom) (h' : f.comp g = B.idHom) : CompactLocalization f := by
  let e : derivedCategory' B ≌ derivedCategory' A :=
    CategoryTheory.Equivalence.mk (derivedRestriction f) (derivedRestriction g)
      ((derivedRestrictionIdIso B).symm ≪≫ eqToIso (by rw [h']) ≪≫
        (derivedRestrictionComp g f).symm)
      (derivedRestrictionComp f g ≪≫ eqToIso (by rw [h]) ≪≫ derivedRestrictionIdIso A)
  refine ⟨(isHomologicalEpi_iff_fullyFaithful _).mpr ⟨inferInstanceAs e.functor.Full, inferInstanceAs e.functor.Faithful⟩,
    Empty, Empty.elim, fun i ↦ i.elim, fun Y ↦ ⟨fun _ ↦ ?_, fun _ i ↦ i.elim⟩⟩
  exact ⟨e.inverse.obj Y, ⟨e.counitIso.app Y⟩⟩

structure AntiHom (A B : DifferentialGradedAlgebra.{0,0} R) where
  hom : A.Hom (oppAlgebra B)

namespace AntiHom

variable (a : AntiHom A B)

abbrev val : A.A →ₗ[R] B.A := (rev B).symm.toLinearMap.comp a.hom.toAlgebraHom.toLinearMap
abbrev read : (oppAlgebra A).Hom B := (oppOppInv B).comp (DifferentialGradedAlgebra.oppHom a.hom)

theorem apply (x : A.A) : a.hom.toAlgebraHom x = rev B (a.val x) :=
  ((rev B).apply_symm_apply _).symm

theorem read_rev (x : A.A) : a.read.toAlgebraHom (rev A x) = a.val x := by
  change (oppOppInv B).toAlgebraHom (rev (oppAlgebra B)
    (a.hom.toAlgebraHom ((rev A).symm (rev A x)))) = _
  rw [LinearEquiv.symm_apply_apply, a.apply]
  exact oppOppInv_apply B _

def doubleRev (A : DifferentialGradedAlgebra.{0,0} R) : A.Hom (oppAlgebra (oppAlgebra A)) := by
  let e := (rev A).trans (rev (oppAlgebra A))
  have hin : Function.Injective (oppOppInv A).toAlgebraHom := e.symm.injective
  have hl (x : A.A) : (oppOppInv A).toAlgebraHom (e.toLinearMap x) = x := oppOppInv_apply A x
  refine ⟨AlgHom.ofLinearMap e.toLinearMap (hin (by rw [hl, map_one]))
    (fun x y ↦ hin (by rw [hl, map_mul, hl, hl])), ?_, ?_⟩
  · intro m x hx
    exact (rev_mem _ _ _).mpr ((rev_mem _ _ _).mpr hx)
  · intro x
    change rev _ (rev A (A.d x)) = _
    rw [rev_d A, rev_d]
    rfl

def ofRead (g : (oppAlgebra A).Hom B) : AntiHom A B :=
  ⟨(DifferentialGradedAlgebra.oppHom g).comp (doubleRev A)⟩

theorem ofRead_val (g : (oppAlgebra A).Hom B) (x : A.A) :
    (ofRead g).val x = g.toAlgebraHom (rev A x) := by
  change (rev B).symm (rev B (g.toAlgebraHom ((opposite R (oppAlgebra A)).equiv
    ((doubleRev A).toAlgebraHom x)))) = _
  rw [LinearEquiv.symm_apply_apply]
  change g.toAlgebraHom ((rev _).symm (rev _ (rev A x))) = _
  rw [LinearEquiv.symm_apply_apply]

theorem gr {m : ℤ} {x : A.A} (hx : x ∈ A.grading m) : a.val x ∈ B.grading m := by
  rw [← rev_mem, ← a.apply]
  exact a.hom.map_grading _ _ hx

theorem d (x : A.A) : a.val (A.d x) = B.d (a.val x) := by
  apply (rev B).injective
  rw [rev_d, ← a.apply, ← a.apply, a.hom.map_d]

theorem mul_left {x : A.A} (hx : x ∈ A.grading 0) (y : A.A) :
    a.val (x*y) = a.val y * a.val x := by
  apply (rev B).injective
  rw [← rev_mul_right _ (a.gr hx), ← a.apply, ← a.apply, ← a.apply, map_mul]

theorem mul_right {x : A.A} (hx : x ∈ A.grading 0) (y : A.A) :
    a.val (y*x) = a.val x * a.val y := by
  apply (rev B).injective
  rw [← rev_mul_left _ (a.gr hx), ← a.apply, ← a.apply, ← a.apply, map_mul]

variable {a}
def Inverse (a : AntiHom A B) (b : AntiHom B A) :=
  (∀ x, b.val (a.val x) = x) ∧ ∀ y, a.val (b.val y) = y

namespace Inverse
variable {b : AntiHom B A} (h : Inverse a b)
include h

theorem symm : Inverse b a := ⟨h.2, h.1⟩

theorem one : b.read.comp a.hom = A.idHom := by
  apply dgaHom_ext
  intro x
  change b.read.toAlgebraHom (a.hom.toAlgebraHom x) = x
  rw [a.apply, read_rev, h.1]

theorem two : a.hom.comp b.read = (oppAlgebra B).idHom := by
  apply dgaHom_ext
  intro x
  obtain ⟨y, rfl⟩ := (rev B).surjective x
  change a.hom.toAlgebraHom (b.read.toAlgebraHom (rev B y)) = rev B y
  rw [read_rev, a.apply, h.2]

theorem localization {c : AntiHom C D} {d : AntiHom D C} (k : Inverse c d)
    (f : A.Hom C) (g : B.Hom D) (sq : ∀ x, g.toAlgebraHom (a.val x) = c.val (f.toAlgebraHom x))
    (hg : CompactLocalization g) : CompactLocalization (DifferentialGradedAlgebra.oppHom f) := by
  have he : DifferentialGradedAlgebra.oppHom f = d.hom.comp (g.comp a.read) := by
    apply dgaHom_ext
    intro x
    obtain ⟨y, rfl⟩ := (rev A).surjective x
    change rev C (f.toAlgebraHom ((rev A).symm (rev A y))) =
      d.hom.toAlgebraHom (g.toAlgebraHom (a.read.toAlgebraHom (rev A y)))
    rw [LinearEquiv.symm_apply_apply, read_rev, sq, d.apply, k.1]
  rw [he]
  exact ((CompactLocalization.of_inverse _ b.hom h.symm.two h.symm.one).comp hg).comp
    (CompactLocalization.of_inverse _ c.read k.symm.one k.symm.two)

end Inverse
end AntiHom
end IntegralARC.Kernel
