module

public import IntegralARC.Kernel.ExtKunneth
public import IntegralARC.Kernel.EvaluationBimodule
public import IntegralARC.Lift.TensorCellProjective

/-! # Tensoring a finite cell with a bimodule is exact

A finite cell module tensored with an acyclic bimodule is acyclic
(`acyclic_tensorObj_of_cell`). Hence the evaluation tensor of a finite cell preserves
quasi-isomorphisms of bimodules, and its derived functor is the underived one on every
bimodule (`evalDerivedIsoOfCell`). -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGraded DifferentialGradedModule DifferentialGradedAlgebra DifferentialGraded.Bimodule
open IntegralARC.Lift
open scoped DirectSum

variable {R : Type} [CommRing R]

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

/-- A finite direct sum of acyclic modules is acyclic. -/
theorem acyclic_directSumObj {A : DifferentialGradedAlgebra.{0, 0} R} {m : ℕ}
    (F : Fin m → DifferentialGradedModule.{0, 0, 0} A) (h : ∀ k, (F k).toCochainComplex.Acyclic) :
    (directSumObj F).toCochainComplex.Acyclic := by
  classical
  rw [FiniteDirectedDGA.acyclic_iff_exists_d_eq]
  intro n x hx hdx
  change ⨁ k, (F k).M at x
  have hk : ∀ k, ∃ y ∈ (F k).grading n, (F k).d y = x k := fun k ↦ by
    refine (FiniteDirectedDGA.acyclic_iff_exists_d_eq _).mp (h k) n (x k) (hx k) ?_
    have := congrArg (fun z : ⨁ k, (F k).M ↦ z k) (show directSumD F x = 0 from hdx)
    simpa only [directSumD_apply, DirectSum.zero_apply] using this
  choose y hy hdy using hk
  have hs : ∀ k, (∑ j, DirectSum.of (fun k ↦ (F k).M) j (y j) : ⨁ k, (F k).M) k = y k := fun k ↦ by
    rw [DirectSum.sum_apply]
    simp [DirectSum.of_apply]
  refine ⟨(∑ k, DirectSum.of (fun k ↦ (F k).M) k (y k) : ⨁ k, (F k).M), fun k ↦ ?_, ?_⟩
  · change (∑ k, DirectSum.of (fun k ↦ (F k).M) k (y k) : ⨁ k, (F k).M) k ∈ (F k).grading n
    rw [hs]
    exact hy k
  · change directSumD F (∑ k, DirectSum.of (fun k ↦ (F k).M) k (y k)) = x
    ext k
    rw [directSumD_apply, hs, hdy]

section TensorCell

variable (A : FiniteDirectedDGA R) {B : DifferentialGradedAlgebra.{0, 0} R}

private lemma mappingConeTriangle_mem' {C : DifferentialGradedAlgebra.{0, 0} R}
    {K L : DifferentialGradedModule.{0, 0, 0} C} (f : K ⟶ L) :
    mappingConeTriangle f ∈ distTriang (HomotopyCategory C) := by
  obtain ⟨L', M', f', g', hfg', _, _, e_cone, _, _⟩ :=
    exists_associatedTriangle_iso_mappingConeTriangle f
  exact isomorphic_distinguished _ (associatedTriangle_mem_distTriang C f' g' hfg') _ e_cone.symm

/-- **A finite cell module tensored with an acyclic bimodule is acyclic.** -/
theorem acyclic_tensorObj_of_cell (J : Bimodule A.toDGA B)
    (hJ : J.rightModule.toCochainComplex.Acyclic)
    {K : DifferentialGradedModule.{0, 0, 0} A.toDGA} (hK : A.HasFiniteVertexCell K) :
    (tensorObj' J K).toCochainComplex.Acyclic := by
  let H := toHomotopyCategory B
  let P := acyclic' B
  let F := tensorHomotopyFunctor J
  have key : ∀ X : DifferentialGradedModule.{0, 0, 0} A.toDGA,
      P (H.obj (tensorObj' J X)) ↔ P (F.obj ((toHomotopyCategory A.toDGA).obj X)) := fun X ↦
    P.prop_iff_of_iso ((tensorCompFunctor_quotient J).app X)
  change P (H.obj (tensorObj' J K))
  induction hK with
  | @of_subsingleton K h =>
    have h1 : 𝟙 (tensorObj' J K) = 0 := by
      refine tensorObj_hom_ext' J K _ _ fun x y ↦ ?_
      rw [@Subsingleton.elim _ h x 0]
      change ((tensorDGFunctor J).pure K).toLinearMap 0 y = (0 : tensorObj' J K ⟶ _).toFun _
      rw [map_zero, LinearMap.zero_apply]
      rfl
    let QH := H ⋙ (quasiIsomorphisms' B).Q
    have hz : IsZero (QH.obj (tensorObj' J K)) := by
      rw [IsZero.iff_id_eq_zero, ← QH.map_id, h1, QH.map_zero]
    exact (isZero_dQ_iff _).mp hz
  | vertexProj i =>
    have hreg : P (H.obj (tensorObj' J (regularModule A.toDGA))) :=
      P.prop_of_iso (H.mapIso (tensorRegularIso J).val.symm) hJ
    let QH := H ⋙ (quasiIsomorphisms' B).Q
    have hz : IsZero (QH.obj ((tensorCompFunctor J).obj (regularModule A.toDGA))) :=
      (isZero_dQ_iff _).mpr hreg
    have hz' : IsZero (QH.obj ((tensorCompFunctor J).obj (A.vertexProj i))) := by
      rw [IsZero.iff_id_eq_zero, ← QH.map_id, ← (tensorCompFunctor J).map_id,
        ← A.vertexProjIncl_comp_proj, Functor.map_comp, Functor.map_comp,
        hz.eq_of_src (QH.map ((tensorCompFunctor J).map (A.vertexProjProj i))) 0, comp_zero]
    exact (isZero_dQ_iff _).mp hz'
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
      acyclic_directSumObj _ ih
    exact P.prop_of_iso (H.mapIso e.symm) h1
  | @cone K L f _ _ ihK ihL =>
    have hT := F.map_distinguished _ (mappingConeTriangle_mem' f)
    have hR := Pretriangulated.rot_of_distTriang _ hT
    refine (key (coneModule f)).2 ?_
    refine P.ext_of_isTriangulatedClosed₂ _ hR ?_ ?_
    · exact (key L).1 ihL
    · exact ObjectProperty.le_shift P 1 _ ((key K).1 ihK)
  | @iso K L e _ ih =>
    exact P.prop_of_iso (H.mapIso ((tensorCompFunctor J).mapIso e)) ih

end TensorCell

section EvalCell

attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

variable (A : FiniteDirectedDGA R) {Y : DifferentialGradedModule.{0, 0, 0} A.toDGA}
  (hY : A.HasFiniteVertexCell Y)

include hY in
/-- The evaluation tensor of a finite cell inverts quasi-isomorphisms of bimodules. -/
theorem isInvertedBy_evalTensor :
    (quasiIsomorphisms' (tensorAlgebra A.toDGA A.toDGA)).IsInvertedBy
      (tensorFunctorToDerivedCategory (evalBimodule Y)) := by
  intro X X' s hs
  rw [← acyclic_trW_eq_quasiIsomorphisms'] at hs
  obtain ⟨Z, g, h, hT, hZ⟩ := hs
  let F := tensorHomotopyFunctor (evalBimodule Y)
  let Q := (quasiIsomorphisms' A.toDGA).Q
  have hT' := Q.map_distinguished _ (F.map_distinguished _ hT)
  refine (Triangle.isZero₃_iff_isIso₁ _ hT').mp ?_
  change IsZero (Q.obj (F.obj Z))
  obtain ⟨Z⟩ := Z
  have hZ' : Z.toCochainComplex.Acyclic := hZ
  have h1 : (tensorObj' (bimOf Z) Y).toCochainComplex.Acyclic :=
    acyclic_tensorObj_of_cell A (bimOf Z) hZ' hY
  have h2 := (isZero_dQ_iff _).mpr h1
  refine h2.of_iso ?_
  exact Q.mapIso ((tensorCompFunctor_quotient (evalBimodule Y)).app Z).symm ≪≫
    (toDerivedCategory' A.toDGA).mapIso (evalTensorIso Y Z)

include hY in
theorem isIso_evalCounit (X : HomotopyCategory (tensorAlgebra A.toDGA A.toDGA)) :
    IsIso ((derivedTensorFunctorCounit (evalBimodule Y)).app X) := by
  let D := tensorAlgebra A.toDGA A.toDGA
  obtain ⟨P, s, hs, hP⟩ := exists_trW_leftOrthogonal_of_exists_quasiIso_leftOrthogonal D
    (exists_quasiIso_leftOrthogonal_acyclic D) X
  have hs' : quasiIsomorphisms' D s := by
    rwa [← acyclic_trW_eq_quasiIsomorphisms']
  have hTs : IsIso ((tensorFunctorToDerivedCategory (evalBimodule Y)).map s) :=
    isInvertedBy_evalTensor A hY s hs'
  have hP_orth : (acyclic' D).leftOrthogonal P := by
    intro Z f hZ; exact hP f (by simpa [acyclic_trW_eq_quasiIsomorphisms'] using hZ)
  have hCounitP : IsIso ((derivedTensorFunctorCounit (evalBimodule Y)).app P) :=
    isIso_derivedTensorFunctorCounit_app_of_leftOrthogonal (evalBimodule Y) P hP_orth
  have hnat := (derivedTensorFunctorCounit (evalBimodule Y)).naturality s
  have : IsIso (((quasiIsomorphisms' D).Q ⋙ derivedTensorFunctor (evalBimodule Y)).map s) := by
    have hQs : IsIso ((quasiIsomorphisms' D).Q.map s) :=
      Localization.inverts (quasiIsomorphisms' D).Q (quasiIsomorphisms' D) s hs'
    change IsIso ((derivedTensorFunctor (evalBimodule Y)).map ((quasiIsomorphisms' D).Q.map s))
    infer_instance
  have hcomp : IsIso (((quasiIsomorphisms' D).Q ⋙ derivedTensorFunctor (evalBimodule Y)).map s ≫
      (derivedTensorFunctorCounit (evalBimodule Y)).app X) := by
    rw [hnat]; infer_instance
  exact IsIso.of_isIso_comp_left (((quasiIsomorphisms' D).Q ⋙
    derivedTensorFunctor (evalBimodule Y)).map s) _

/-- **The derived evaluation tensor of a finite cell is the underived one** on every bimodule. -/
def evalDerivedIsoOfCell (K : DifferentialGradedModule.{0, 0, 0} (tensorAlgebra A.toDGA A.toDGA)) :
    (derivedTensorFunctor (evalBimodule Y)).obj ((toDerivedCategory' _).obj K) ≅
      (toDerivedCategory' A.toDGA).obj (tensorObj (bimOf K) Y) :=
  have := isIso_evalCounit A hY ((toHomotopyCategory _).obj K)
  asIso ((derivedTensorFunctorCounit (evalBimodule Y)).app ((toHomotopyCategory _).obj K)) ≪≫
    (quasiIsomorphisms' A.toDGA).Q.mapIso ((tensorCompFunctor_quotient (evalBimodule Y)).symm.app K) ≪≫
    (toDerivedCategory' A.toDGA).mapIso (evalTensorIso Y K)

end EvalCell

end IntegralARC.Kernel
