module

public import IntegralARC.Line.IntegralCellOrbitTF

/-! # Derived endomorphisms of finite cells over a field are directly finite

Over a field, the derived endomorphisms of a finite cell form a finite-dimensional space, so
a one-sided inverse is two-sided. -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory CategoryTheory.Limits IntegralARC.Lift IntegralARC.Line
open DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule

/-- In a `k`-linear category, an object with finite-dimensional endomorphisms has directly
finite endomorphisms. -/
theorem isDedekindFinite_of_finite {k : Type} [Field k] {C : Type*} [Category C] [Preadditive C]
    [Linear k C] (X : C) [Module.Finite k (X ⟶ X)] : IsDedekindFiniteMonoid (End X) := by
  refine ⟨fun {a b} hab ↦ ?_⟩
  have hab' : b.asHom ≫ a.asHom = 𝟙 X := by
    have := congrArg End.asHom hab
    simpa using this
  let ψ : (X ⟶ X) →ₗ[k] (X ⟶ X) := Linear.leftComp k X b.asHom
  have hsurj : Function.Surjective ψ := fun h ↦ ⟨a.asHom ≫ h, by
    change b.asHom ≫ a.asHom ≫ h = h
    rw [← Category.assoc, hab', Category.id_comp]⟩
  have hinj : Function.Injective ψ := LinearMap.injective_iff_surjective.mpr hsurj
  have h1 : ψ (a.asHom ≫ b.asHom) = ψ (𝟙 X) := by
    change b.asHom ≫ a.asHom ≫ b.asHom = b.asHom ≫ 𝟙 X
    rw [← Category.assoc, hab', Category.id_comp, Category.comp_id]
  ext
  simpa using hinj h1

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

/-- The scalar extension of an integral module, in the derived category over the field. -/
abbrev fMark (k : Type) [Field k] (D : FiniteDirectedDGA ℤ)
    (X : DifferentialGradedModule.{0, 0, 0} D.toDGA) :
    derivedCategory' (baseChangeDGA k D.toDGA) :=
  (toDerivedCategory' (baseChangeDGA k D.toDGA)).obj (baseChangeDGMod k X)

/-- Derived maps out of a finite cell over a field into a finite-dimensional module form a
finite-dimensional space. -/
theorem finite_derived_hom_of_cell {k : Type} [Field k] (A : FiniteDirectedDGA k)
    {X Y : DifferentialGradedModule.{0, 0, 0} A.toDGA} (hX : A.HasFiniteVertexCell X)
    (hY : Module.Finite k Y.M) :
    Module.Finite k ((toDerivedCategory' A.toDGA).obj X ⟶ (toDerivedCategory' A.toDGA).obj Y) := by
  have hXf := hX.free_finite.2
  let ι : (X ⟶ Y) →ₗ[k] (X.M →ₗ[k] Y.M) :=
    { toFun := fun f ↦ f.toFun
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hι : Function.Injective ι := fun f g h ↦ DifferentialGradedModule.Hom.ext h
  have h1 : Module.Finite k (X ⟶ Y) := Module.Finite.of_injective ι hι
  let Φ : (X ⟶ Y) →ₗ[k] ((toDerivedCategory' A.toDGA).obj X ⟶ (toDerivedCategory' A.toDGA).obj Y) :=
    Functor.mapLinearMap k (toDerivedCategory' A.toDGA)
  refine Module.Finite.of_surjective Φ fun g ↦ ?_
  obtain ⟨g', rfl⟩ := (bijective_q_map_of_leftOrthogonal hX.leftOrthogonal_acyclic
    ((toHomotopyCategory A.toDGA).obj Y)).2 g
  obtain ⟨f, rfl⟩ := (toHomotopyCategory A.toDGA).map_surjective g'
  exact ⟨f, rfl⟩

/-- **Derived endomorphisms of a finite cell over a field are directly finite.** -/
theorem isDedekindFinite_end_of_cell {k : Type} [Field k] (A : FiniteDirectedDGA k)
    {X : DifferentialGradedModule.{0, 0, 0} A.toDGA} (hX : A.HasFiniteVertexCell X) :
    IsDedekindFiniteMonoid (End ((toDerivedCategory' A.toDGA).obj X)) := by
  have := finite_derived_hom_of_cell A hX hX.free_finite.2
  exact isDedekindFinite_of_finite (k := k) _

/-- The scalar extension of an integral finite cell has directly finite derived endomorphisms
over any field. -/
theorem isDedekindFinite_fMark (k : Type) [Field k] (D : FiniteDirectedDGA ℤ)
    {X : DifferentialGradedModule.{0, 0, 0} D.toDGA} (hX : D.HasFiniteVertexCell X) :
    IsDedekindFiniteMonoid (End (fMark k D X)) :=
  isDedekindFinite_end_of_cell (baseChangeFD k D) (baseChangeDGMod_hasFiniteVertexCell k D hX)

end IntegralARC.Kernel
