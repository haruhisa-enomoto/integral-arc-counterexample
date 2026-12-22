module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.HomCongr
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
public import Mathlib.GroupTheory.DedekindFinite

/-! # Maps out of a mark with invertible returning counit

When the return functor applied to the advance functor recovers a mark by the
adjunction counit, advance induces a bijection on maps from that mark to
each target. Taking the targets to be shifts of the regular DG module gives
the comparison used for the regular coefficient in the square-zero extension.
-/

public section

open CategoryTheory

namespace IntegralARC.Lift

/-- A return isomorphism gives a section of the adjunction counit. Direct finiteness
of the endomorphism monoid makes this section an inverse. -/
theorem counit_isIso_of_object_return
    {C D : Type*} [Category* C] [Category* D] {L : C ⥤ D} {F : D ⥤ C}
    (adj : L ⊣ F) (X : D) [IsDedekindFiniteMonoid (End X)]
    (e : L.obj (F.obj X) ≅ X) : IsIso (adj.counit.app X) := by
  let c := adj.counit.app X
  let s := e.inv ≫ L.map (adj.unit.app (F.obj X)) ≫ L.map (F.map e.hom)
  have hs : s ≫ c = 𝟙 X := by
    dsimp only [s, c]
    simp only [Category.assoc]
    rw [show L.map (F.map e.hom) ≫ adj.counit.app X =
      adj.counit.app (L.obj (F.obj X)) ≫ e.hom from adj.counit.naturality e.hom]
    simp
  let x : End X := .of (e.inv ≫ c)
  let y : End X := .of (s ≫ e.hom)
  have hxy : x * y = 1 := by
    apply End.ext
    change (s ≫ e.hom) ≫ e.inv ≫ c = 𝟙 X
    simpa only [Category.assoc, Iso.hom_inv_id_assoc] using hs
  have hx : IsIso (e.inv ≫ c) := (isUnit_iff_isIso x).mp (IsUnit.of_mul_eq_one y hxy)
  exact IsIso.of_isIso_fac_left (show e.inv ≫ c = e.inv ≫ c from rfl)

/-- A right adjoint preserves the Hom sets out of an object where its counit is invertible. -/
theorem bijective_map_of_returning_counit
    {C D : Type*} [Category* C] [Category* D] {L : C ⥤ D} {F : D ⥤ C}
    (adj : L ⊣ F) (X Y : D) [IsIso (adj.counit.app X)] :
    Function.Bijective (fun f : X ⟶ Y ↦ F.map f) := by
  let e := ((asIso (adj.counit.app X)).symm.homCongr (Iso.refl Y)).trans
    (adj.homEquiv (F.obj X) Y)
  have h (f : X ⟶ Y) : e f = F.map f := by
    have hc : adj.homEquiv (F.obj X) X (adj.counit.app X) = 𝟙 (F.obj X) := by
      apply (adj.homEquiv (F.obj X) X).symm.injective
      rw [Equiv.symm_apply_apply, adj.homEquiv_counit, L.map_id, Category.id_comp]
    change adj.homEquiv (F.obj X) Y (adj.counit.app X ≫ f ≫ 𝟙 Y) = _
    rw [Category.comp_id]
    exact (adj.homEquiv_naturality_right (adj.counit.app X) f).trans
      (by
        change adj.homEquiv (F.obj X) X (adj.counit.app X) ≫ F.map f = F.map f
        rw [hc, Category.id_comp])
  rw [show (fun f : X ⟶ Y ↦ F.map f) = e from funext fun f ↦ (h f).symm]
  exact e.bijective

/-- A nonzero mark with invertible returning counit has nonzero image under advance. -/
theorem not_isZero_obj_of_returning_counit
    {C D : Type*} [Category* C] [Category* D] [Limits.HasZeroMorphisms D]
    {L : C ⥤ D} {F : D ⥤ C} (adj : L ⊣ F) (X : D) [IsIso (adj.counit.app X)]
    (hX : ¬ Limits.IsZero X) : ¬ Limits.IsZero (F.obj X) := by
  intro h
  apply hX
  apply (Limits.IsZero.iff_id_eq_zero X).mpr
  exact (bijective_map_of_returning_counit adj X X).injective
    (h.eq_of_src (F.map (𝟙 X)) (F.map (0 : X ⟶ X)))

end IntegralARC.Lift
