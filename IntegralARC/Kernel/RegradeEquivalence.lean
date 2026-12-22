module

public import IntegralARC.Kernel.RegradeTensor
public import IntegralARC.Kernel.ExtKunneth
public import IntegralARC.Kernel.HomTransfer

/-! # Even regrading as a derived tensor equivalence -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory IntegralARC.Lift
open DifferentialGraded DifferentialGradedModule DifferentialGradedAlgebra DifferentialGraded.Bimodule

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

section Transfer

variable {R : Type 0} [CommRing R] {A : FiniteDirectedDGA R} {s : Fin A.numVertices → ℤ}

/-- **Even regrading preserves quasi-isomorphisms.** -/
theorem isIso_Q_regrade {K L : DifferentialGradedModule.{0, 0, 0} A.toDGA} (f : K ⟶ L)
    (hf : IsIso ((quasiIsomorphisms' A.toDGA).Q.map ((toHomotopyCategory A.toDGA).map f))) :
    IsIso ((quasiIsomorphisms' (A.regradeEven s).toDGA).Q.map
      ((toHomotopyCategory (A.regradeEven s).toDGA).map ((A.regradeEvenFunctor s).map f))) := by
  rw [isIso_Q_map_iff_isZero_cone]
  have h1 : (coneModule f).toCochainComplex.Acyclic :=
    (isZero_dQ_iff _).mp ((isIso_Q_map_iff_isZero_cone f).mp hf)
  have h2 := (isZero_dQ_iff _).mpr (FiniteDirectedDGA.acyclic_regradeEvenMod (s := s) h1)
  exact h2.of_iso ((quasiIsomorphisms' (A.regradeEven s).toDGA).Q.mapIso
    ((toHomotopyCategory (A.regradeEven s).toDGA).mapIso (FiniteDirectedDGA.regradeConeIso f))).symm

end Transfer

variable {R : Type} [CommRing R] (A : FiniteDirectedDGA R) (s : Fin A.numVertices → ℤ)

local notation "D" => A.toDGA
local notation "E" => FiniteDirectedDGA.toDGA (A.regradeEven s)
local notation "P" => regradeBimodule A s
local notation "F" => derivedTensorFunctor (P)
local notation "Q" => toDerivedCategory' (D)
local notation "Q'" => toDerivedCategory' (E)

def regradeAtProj {X : DifferentialGradedModule.{0,0,0} A.toDGA} (hX : kProj (D) X) :
    (F).obj ((Q).obj X) ≅ (Q').obj (A.regradeEvenMod s X) :=
  tensorDerivedIso (P) hX ≪≫ (Q').mapIso (regradeTensorIso A s X)

theorem regradeAtProj_natural {X Y : DifferentialGradedModule.{0,0,0} A.toDGA}
    (hX : kProj (D) X) (hY : kProj (D) Y) (f : X ⟶ Y) :
    (F).map ((Q).map f) ≫ (regradeAtProj A s hY).hom =
      (regradeAtProj A s hX).hom ≫ (Q').map ((A.regradeEvenFunctor s).map f) := by
  simp only [regradeAtProj, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  erw [← Category.assoc, tensorDerivedIso_natural (P) hX hY, Category.assoc,
    ← Functor.map_comp, regradeTensor_natural, Functor.map_comp]
  rfl

theorem regradeAtProj_bijective {X Y : DifferentialGradedModule.{0,0,0} A.toDGA}
    (hX : kProj (D) X) (hY : kProj (D) Y) :
    Function.Bijective ((F).map (X := (Q).obj X) (Y := (Q).obj Y)) := by
  let q := (quasiIsomorphisms' (D)).Q
  let q' := (quasiIsomorphisms' (E)).Q
  let e₁ := Equiv.ofBijective q.map (bijective_q_map_of_leftOrthogonal hX
    ((toHomotopyCategory (D)).obj Y))
  let e₂ := Equiv.ofBijective q'.map (bijective_q_map_of_leftOrthogonal
    (FiniteDirectedDGA.leftOrthogonal_regrade (s := s) hX)
    ((toHomotopyCategory (E)).obj (A.regradeEvenMod s Y)))
  let r := FiniteDirectedDGA.regradeHomotopyHomEquiv (A := A) (s := s) X Y
  let t := Iso.homCongr (regradeAtProj A s hX) (regradeAtProj A s hY)
  suffices t ∘ (F).map ∘ e₁ = e₂ ∘ r by
    have he : (F).map (X := (Q).obj X) (Y := (Q).obj Y) = t.symm ∘ (e₂ ∘ r) ∘ e₁.symm := by
      rw [← this]
      funext f
      simp
    rw [he]
    exact t.symm.bijective.comp ((e₂.bijective.comp r.bijective).comp e₁.symm.bijective)
  funext f
  obtain ⟨g, rfl⟩ := (toHomotopyCategory (D)).map_surjective f
  change (regradeAtProj A s hX).inv ≫ (F).map ((Q).map g) ≫ (regradeAtProj A s hY).hom =
    (Q').map ((A.regradeEvenFunctor s).map g)
  erw [regradeAtProj_natural A s hX hY, Iso.inv_hom_id_assoc]
  rfl

theorem bijective_on_essImage {C D' : Type*} [Category* C] [Category* D'] (G : C ⥤ D')
    {X Y X' Y' : C} (x : X' ≅ X) (y : Y' ≅ Y)
    (h : Function.Bijective (G.map (X := X') (Y := Y'))) :
    Function.Bijective (G.map (X := X) (Y := Y)) := by
  have he : G.map (X := X) (Y := Y) = (Iso.homCongr (G.mapIso x) (G.mapIso y)) ∘
      G.map ∘ (Iso.homCongr x y).symm := by
    funext f
    simp
  rw [he]
  exact Equiv.bijective _ |>.comp (h.comp (Equiv.bijective _))

/-- The implementing bimodule induces an equivalence on the whole derived category. -/
theorem regrade_isEquivalence : (F).IsEquivalence := by
  have hb (X Y : derivedCategory' (D)) : Function.Bijective ((F).map (X := X) (Y := Y)) :=
    bijective_on_essImage (F) ((kProjQ (D)).objObjPreimageIso X)
      ((kProjQ (D)).objObjPreimageIso Y)
      (regradeAtProj_bijective A s ((kProjQ (D)).objPreimage X).property
        ((kProjQ (D)).objPreimage Y).property)
  refine ⟨⟨fun {X Y} ↦ (hb X Y).1⟩, ⟨fun {X Y} ↦ (hb X Y).2⟩, ⟨fun Z ↦ ?_⟩⟩
  obtain ⟨⟨M⟩, ⟨e⟩⟩ := Localization.essSurj (quasiIsomorphisms' (E)).Q (quasiIsomorphisms' (E))
    |>.mem_essImage Z
  obtain ⟨X, f, hf, hX⟩ := exists_quasiIso_leftOrthogonal_acyclic (D) (A.regradeEvenInvMod s M)
  have hi : IsIso ((Q').map ((A.regradeEvenFunctor s).map f)) :=
    isIso_Q_regrade _ ((isIso_q_map_toHomotopyCategory_map_iff _ _).mpr hf)
  exact ⟨(Q).obj X, ⟨regradeAtProj A s hX ≪≫ @asIso _ _ _ _ _ hi ≪≫
    (Q').mapIso (FiniteDirectedDGA.regradeInvIso M).symm ≪≫ e⟩⟩

end IntegralARC.Kernel
