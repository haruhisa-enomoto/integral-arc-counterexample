module

public import IntegralARC.Lift.BaseChangeHomotopy
public import StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorCoproduct

/-! # Tensoring a finite cell module with a bimodule

If the right module of a DG bimodule `J` is homotopically projective, then so is `K ⊗ J` for
every finite vertex cell module `K`. A vertex projective is a retract of the regular module, and
the regular module tensors to `J`; shifts, finite direct sums and cones are carried along by the
tensor functor.
-/

@[expose] public noncomputable section

namespace IntegralARC.Lift

open CategoryTheory CategoryTheory.Limits
open DifferentialGraded DifferentialGradedModule DifferentialGradedAlgebra DifferentialGraded.Bimodule
open CategoryTheory.Pretriangulated

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

section TensorCell

variable {R : Type 0} [CommRing R] (A : FiniteDirectedDGA R) {B : DifferentialGradedAlgebra.{0, 0} R}

private lemma mappingConeTriangle_mem_distTriang' {C : DifferentialGradedAlgebra.{0, 0} R}
    {K L : DifferentialGradedModule.{0, 0, 0} C} (f : K ⟶ L) :
    mappingConeTriangle f ∈ distTriang (HomotopyCategory C) := by
  obtain ⟨L', M', f', g', hfg', _, _, e_cone, _, _⟩ :=
    exists_associatedTriangle_iso_mappingConeTriangle f
  exact isomorphic_distinguished _ (associatedTriangle_mem_distTriang C f' g' hfg') _ e_cone.symm

/-- **A finite cell module tensored with a bimodule whose right module is homotopically
projective is homotopically projective.** -/
theorem leftOrthogonal_tensorObj_of_cell (J : Bimodule A.toDGA B)
    (hJ : (acyclic' B).leftOrthogonal ((toHomotopyCategory B).obj J.rightModule))
    {K : DifferentialGradedModule.{0, 0, 0} A.toDGA} (hK : A.HasFiniteVertexCell K) :
    (acyclic' B).leftOrthogonal ((toHomotopyCategory B).obj (tensorObj' J K)) := by
  let H := toHomotopyCategory B
  let P := (acyclic' B).leftOrthogonal
  let F := tensorHomotopyFunctor J
  have key : ∀ X : DifferentialGradedModule.{0, 0, 0} A.toDGA,
      P (H.obj (tensorObj' J X)) ↔ P (F.obj ((toHomotopyCategory A.toDGA).obj X)) := fun X ↦
    P.prop_iff_of_iso ((tensorCompFunctor_quotient J).app X)
  induction hK with
  | @of_subsingleton K h =>
    intro Z f _
    have h1 : 𝟙 (tensorObj' J K) = 0 := by
      refine tensorObj_hom_ext' J K _ _ fun x y ↦ ?_
      rw [@Subsingleton.elim _ h x 0]
      change ((tensorDGFunctor J).pure K).toLinearMap 0 y = (0 : tensorObj' J K ⟶ _).toFun _
      rw [map_zero, LinearMap.zero_apply]
      rfl
    calc f = H.map (𝟙 (tensorObj' J K)) ≫ f := by rw [H.map_id, Category.id_comp]
      _ = 0 := by rw [h1, Functor.map_zero, zero_comp]
  | vertexProj i =>
    have hreg : P (H.obj (tensorObj' J (regularModule A.toDGA))) :=
      P.prop_of_iso (H.mapIso (tensorRegularIso J).val.symm) hJ
    intro Z f hZ
    change H.obj ((tensorCompFunctor J).obj (A.vertexProj i)) ⟶ Z at f
    have hf : f = H.map ((tensorCompFunctor J).map (A.vertexProjIncl i)) ≫
        (H.map ((tensorCompFunctor J).map (A.vertexProjProj i)) ≫ f) := by
      rw [← Category.assoc, ← H.map_comp, ← (tensorCompFunctor J).map_comp,
        A.vertexProjIncl_comp_proj, (tensorCompFunctor J).map_id, H.map_id, Category.id_comp]
    rw [hf]
    have h0 : H.map ((tensorCompFunctor J).map (A.vertexProjProj i)) ≫ f = 0 := hreg _ hZ
    rw [h0, comp_zero]
    rfl
  | @shift K _ n ih =>
    have hshift : ((H.obj (tensorObj' J K))⟦n⟧) =
        H.obj (DifferentialGradedModule.shift (tensorObj' J K) n) :=
      CategoryTheory.Quotient.functor_obj_shift (homotopyRel B) ℤ (tensorObj' J K) n
    have h1 : P (H.obj (DifferentialGradedModule.shift (tensorObj' J K) n)) := by
      rw [← hshift]
      exact ObjectProperty.le_shift P n _ ih
    exact P.prop_of_iso (H.mapIso (tensorShiftIso J K n).val) h1
  | @directSumFin m G _ ih =>
    let e : tensorObj' J (directSumObj G) ≅ directSumObj (fun k ↦ tensorObj' J (G k)) :=
      IsColimit.coconePointUniqueUpToIso (isColimit_tensorCompFunctor_directSumCofan J G)
        (isColimit_directSumObj (fun k ↦ tensorObj' J (G k)))
    have h1 : P (H.obj (directSumObj (fun k ↦ tensorObj' J (G k)))) :=
      leftOrthogonal_acyclic_of_directSum (directSumInj (fun k ↦ tensorObj' J (G k)))
        (LinearEquiv.refl (MulOpposite B.A) (DirectSum (Fin m) fun k ↦ (tensorObj' J (G k)).M))
        (fun _ _ ↦ rfl) (fun _ _ hz k ↦ hz k) ih
    exact P.prop_of_iso (H.mapIso e.symm) h1
  | @cone K L f _ _ ihK ihL =>
    have hT := F.map_distinguished _ (mappingConeTriangle_mem_distTriang' f)
    have hR := Pretriangulated.rot_of_distTriang _ hT
    refine (key (coneModule f)).2 ?_
    refine P.ext_of_isTriangulatedClosed₂ _ hR ?_ ?_
    · exact (key L).1 ihL
    · exact ObjectProperty.le_shift P 1 _ ((key K).1 ihK)
  | @iso K L e _ ih =>
    exact P.prop_of_iso (H.mapIso ((tensorCompFunctor J).mapIso e)) ih

end TensorCell

end IntegralARC.Lift
