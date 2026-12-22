module

public import IntegralARC.Lift.TensorBaseChange
public import IntegralARC.Lift.RegradeDerived

/-! # Scalar extension of homotopies

Scalar extension `M ↦ k ⊗ M` from DG modules over a DG `ℤ`-algebra `B` to DG modules over
`k ⊗ B` is a functor, and it carries homotopies to homotopies. So it descends to the homotopy
categories. An isomorphism in the derived category between homotopically projective modules is
an isomorphism in the homotopy category, so it survives scalar extension.
-/

@[expose] public noncomputable section

namespace IntegralARC.Lift

open CategoryTheory CategoryTheory.Limits
open DifferentialGraded DifferentialGradedModule DifferentialGradedAlgebra DifferentialGraded.Bimodule
open IntegralARC.Line
open scoped TensorProduct

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

section BaseChangeHomotopy

variable (k : Type 0) [CommRing k] {B : DifferentialGradedAlgebra.{0, 0} ℤ}

lemma baseChangeDGModMap_id (M : DifferentialGradedModule.{0, 0, 0} B) :
    baseChangeDGModMap k (𝟙 M) = 𝟙 (Line.baseChangeDGMod k M) := by
  apply DifferentialGradedModule.Hom.ext
  apply LinearMap.ext
  intro z
  induction z using bcMod_induction k M with
  | hadd u v hu hv => rw [map_add, map_add, hu, hv]
  | htmul r x => rw [baseChangeDGModMap_tmul]; rfl

lemma baseChangeDGModMap_comp {M N P : DifferentialGradedModule.{0, 0, 0} B} (f : M ⟶ N)
    (g : N ⟶ P) :
    baseChangeDGModMap k (f ≫ g) = baseChangeDGModMap k f ≫ baseChangeDGModMap k g := by
  apply DifferentialGradedModule.Hom.ext
  apply LinearMap.ext
  intro z
  induction z using bcMod_induction k M with
  | hadd u v hu hv => rw [map_add, map_add, hu, hv]
  | htmul r x =>
    change _ = (baseChangeDGModMap k g).toFun ((baseChangeDGModMap k f).toFun _)
    rw [baseChangeDGModMap_tmul, baseChangeDGModMap_tmul, baseChangeDGModMap_tmul]
    rfl

/-- Scalar extension as a functor. -/
@[simps]
def bcFunctor : DifferentialGradedModule.{0, 0, 0} B ⥤
    DifferentialGradedModule.{0, 0, 0} (Line.baseChangeDGA k B) where
  obj M := Line.baseChangeDGMod k M
  map f := baseChangeDGModMap k f
  map_id M := baseChangeDGModMap_id k M
  map_comp f g := baseChangeDGModMap_comp k f g

variable {k}

/-- The underlying linear map of the scalar extension of a homotopy. -/
def baseChangeHomotopyLin {M N : DifferentialGradedModule.{0, 0, 0} B} {f g : M ⟶ N}
    (h : Homotopy f g) : (Line.baseChangeDGMod k M).M →ₗ[k] (Line.baseChangeDGMod k N).M :=
  BaseDGModCarrier.toTensorEquiv.symm.toLinearMap.comp
    (((({ toFun := fun x ↦ ⟨h.toLinearMap x.val⟩
          map_zero' := AsAb.ext (map_zero h.toLinearMap)
          map_add' := fun x y ↦ AsAb.ext (map_add h.toLinearMap x.val y.val) } :
        AsAb M.M →+ AsAb N.M).toIntLinearMap).baseChange k).comp
      BaseDGModCarrier.toTensorEquiv.toLinearMap)

lemma baseChangeHomotopyLin_tmul {M N : DifferentialGradedModule.{0, 0, 0} B} {f g : M ⟶ N}
    (h : Homotopy f g) (r : k) (x : M.M) :
    baseChangeHomotopyLin h ⟨r ⊗ₜ[ℤ] (⟨x⟩ : AsAb M.M)⟩ =
      ⟨r ⊗ₜ[ℤ] (⟨h.toLinearMap x⟩ : AsAb N.M)⟩ :=
  BaseDGModCarrier.ext (LinearMap.baseChange_tmul _ _ _)

/-- Scalar extension of a homotopy. -/
def baseChangeHomotopy {M N : DifferentialGradedModule.{0, 0, 0} B} {f g : M ⟶ N}
    (h : Homotopy f g) : Homotopy (baseChangeDGModMap k f) (baseChangeDGModMap k g) where
  toLinearMap :=
    { toFun := baseChangeHomotopyLin h
      map_add' := map_add _
      map_smul' := fun c x ↦ by
        induction c using MulOpposite.rec' with
        | h a =>
        rw [RingHom.id_apply]
        induction x using bcMod_induction k M with
        | hadd u v hu hv => rw [smul_add, map_add, map_add, smul_add, hu, hv]
        | htmul s x =>
          induction a using bcAlg_induction k with
          | hadd a a' ha ha' => rw [MulOpposite.op_add, add_smul, map_add, add_smul, ha, ha']
          | htmul r b =>
            rw [BaseDGModCarrier.op_tmul_smul_tmul, baseChangeHomotopyLin_tmul,
              baseChangeHomotopyLin_tmul, BaseDGModCarrier.op_tmul_smul_tmul,
              LinearMap.map_smul_of_tower] }
  map_grading n x hx := by
    refine bcMod_grading_induction (P := fun x ↦
      baseChangeHomotopyLin h x ∈ (Line.baseChangeDGMod k N).grading (n - 1)) k M ?_ ?_ hx
    · intro u v hu hv
      rw [map_add]
      exact add_mem hu hv
    · intro r x hx
      rw [baseChangeHomotopyLin_tmul]
      exact BaseDGModCarrier.tmul_mem_grading r (h.map_grading n x hx)
  homotopy_eq x := by
    change (baseChangeDGModMap k f).toFun x - (baseChangeDGModMap k g).toFun x =
      BaseDGModCarrier.diff k N (baseChangeHomotopyLin h x) +
        baseChangeHomotopyLin h (BaseDGModCarrier.diff k M x)
    induction x using bcMod_induction k M with
    | hadd u v hu hv =>
      rw [map_add, map_add, map_add, map_add, map_add, map_add, add_sub_add_comm, hu, hv]
      abel
    | htmul r x =>
      rw [baseChangeDGModMap_tmul, baseChangeDGModMap_tmul, baseChangeHomotopyLin_tmul,
        BaseDGModCarrier.diff_tmul, BaseDGModCarrier.diff_tmul, baseChangeHomotopyLin_tmul]
      apply BaseDGModCarrier.ext
      change r ⊗ₜ[ℤ] (⟨f.toFun x⟩ : AsAb N.M) - r ⊗ₜ[ℤ] ⟨g.toFun x⟩ =
        r ⊗ₜ[ℤ] (⟨N.d (h.toLinearMap x)⟩ : AsAb N.M) + r ⊗ₜ[ℤ] ⟨h.toLinearMap (M.d x)⟩
      rw [← TensorProduct.tmul_sub, ← TensorProduct.tmul_add]
      congr 1
      exact AsAb.ext (h.homotopy_eq x)

variable (k)

/-- Scalar extension on the homotopy categories. -/
def bcHomotopyFunctor :
    HomotopyCategory B ⥤ HomotopyCategory (Line.baseChangeDGA k B) :=
  CategoryTheory.Quotient.lift (homotopyRel B)
    (bcFunctor k ⋙ toHomotopyCategory (Line.baseChangeDGA k B))
    (fun _ _ _ _ ⟨h⟩ ↦ CategoryTheory.Quotient.sound _ ⟨baseChangeHomotopy h⟩)

variable {k}

/-- A derived isomorphism between homotopically projective modules is a homotopy
isomorphism. -/
def homotopyIsoOfDerivedIso {A : DifferentialGradedAlgebra.{0, 0} ℤ}
    {P P' : DifferentialGradedModule.{0, 0, 0} A}
    (hP : (acyclic' A).leftOrthogonal ((toHomotopyCategory A).obj P))
    (hP' : (acyclic' A).leftOrthogonal ((toHomotopyCategory A).obj P'))
    (e : (toDerivedCategory' A).obj P ≅ (toDerivedCategory' A).obj P') :
    (toHomotopyCategory A).obj P ≅ (toHomotopyCategory A).obj P' := by
  let Q := (quasiIsomorphisms' A).Q
  let H := toHomotopyCategory A
  let f := (Equiv.ofBijective (Q.map : (H.obj P ⟶ H.obj P') → _)
    (bijective_q_map_of_leftOrthogonal hP _)).symm e.hom
  let g := (Equiv.ofBijective (Q.map : (H.obj P' ⟶ H.obj P) → _)
    (bijective_q_map_of_leftOrthogonal hP' _)).symm e.inv
  have hf : Q.map f = e.hom := (Equiv.ofBijective _ (bijective_q_map_of_leftOrthogonal hP _)).apply_symm_apply _
  have hg : Q.map g = e.inv := (Equiv.ofBijective _ (bijective_q_map_of_leftOrthogonal hP' _)).apply_symm_apply _
  refine ⟨f, g, ?_, ?_⟩
  · apply (bijective_q_map_of_leftOrthogonal hP _).1
    change Q.map (f ≫ g) = Q.map (𝟙 _)
    rw [Q.map_comp, hf, hg, Q.map_id]
    exact e.hom_inv_id
  · apply (bijective_q_map_of_leftOrthogonal hP' _).1
    change Q.map (g ≫ f) = Q.map (𝟙 _)
    rw [Q.map_comp, hf, hg, Q.map_id]
    exact e.inv_hom_id

variable (k)

/-- **Derived isomorphisms of homotopically projective modules survive scalar extension.** -/
def baseChangeDerivedIso {P P' : DifferentialGradedModule.{0, 0, 0} B}
    (hP : (acyclic' B).leftOrthogonal ((toHomotopyCategory B).obj P))
    (hP' : (acyclic' B).leftOrthogonal ((toHomotopyCategory B).obj P'))
    (e : (toDerivedCategory' B).obj P ≅ (toDerivedCategory' B).obj P') :
    (toDerivedCategory' (Line.baseChangeDGA k B)).obj (Line.baseChangeDGMod k P) ≅
      (toDerivedCategory' (Line.baseChangeDGA k B)).obj (Line.baseChangeDGMod k P') :=
  (quasiIsomorphisms' (Line.baseChangeDGA k B)).Q.mapIso
    ((bcHomotopyFunctor k).mapIso (homotopyIsoOfDerivedIso hP hP' e))

end BaseChangeHomotopy

end IntegralARC.Lift
