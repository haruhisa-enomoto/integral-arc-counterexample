/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Kernel.ShuffleDrinCompact
public import IntegralARC.Kernel.MoritaUnit
public import IntegralARC.Kernel.ColumnRestrict
public import IntegralARC.Kernel.TensorTwist
public import IntegralARC.ProjectiveLine.Successor
public import IntegralARC.PuncturedSquare.SquareAdvance
public import StacksFrontier.Algebra.DifferentialGraded.Module.DgaResolutionDerivedEquivalence

/-! # Single-coordinate shuffle Morita equivalence (Lemma 4.3, core step)

Proves the building blocks for Lemma 4.3 (`\label{move}`):

1. **`TwistEnd` unit-regular characterization & push-tensor isomorphism:**
   - `twistEndHomIso`: strict isomorphism `restrictScalars φ (regularModule (TwistEnd.dga T)) ≅
     (homPresentation (TwistEnd.bimodule T φ) (TwistCol.module T)).module`.
   - `twistEnd_unit_regular_iff_quasiIso`: for strictly weighted `T`, invertibility of
     `(adjD (TwistEnd.bimodule T φ)).unit.app (Q (regularModule B))` is equivalent to `φ` being
     a quasi-isomorphism (equivalently, inducing bijections on all cohomology groups).
   - `isIso_unit_of_regular`: unit invertibility at `regularModule B` extends to all of
     `derivedCategory' B` when `B ⊗ᴸ P` is compact.
   - `twistColPushTensorIso`: strict isomorphism `tensorObj (regular φ) (TwistCol.module T) ≅
     TwistCol.module (TwistCol.push φ T)`.
2. **Weighted filtration K-flatness:**
   - `quasiIso_tensor_right_of_isWeighted`: tensoring a quasi-isomorphism of `R`-complexes
     on the right with a weighted quiver DGA preserves quasi-isomorphisms.
3. **Coefficient-extension equivalence `D(U₁ ⊗ D₂₀) ≃ D(V₁ ⊗ D₂₀)`:**
   - `tensorLeftBim_equiv`: lifts `hEquiv1` (`D(p1LocU R true) ≃ D(p1LocV R true)`) to
     `D(p1LocU R true ⊗ D₂₀) ≃ D(p1LocV R true ⊗ D₂₀)` for any weighted quiver DGA `D₂₀`.
-/

@[expose] public noncomputable section

namespace IntegralARC.PuncturedSquare

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open MulOpposite TauCeti TauCeti.PathAlgebra
open DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule
  DifferentialGraded.Bimodule
open IntegralARC.Lift IntegralARC.Kernel IntegralARC.ProjectiveLine
open scoped TensorProduct GradedTensorProduct BigOperators

set_option backward.isDefEq.respectTransparency false

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

local instance (priority := high) smStepAlgModHigh {R : Type 0} [CommRing R]
    (A : DifferentialGradedAlgebra.{0, 0} R) : Module R A.A := A.isAlg.toModule

local instance (priority := high) smStepModHigh {R : Type 0} [CommRing R]
    {A : DifferentialGradedAlgebra.{0, 0} R} (M : DifferentialGradedModule.{0, 0, 0} A) :
    Module R M.M := M.module

/-! ## Section 1: `TwistEnd` unit-regular characterization and push-tensor isomorphism -/

section TwistEndUnit

variable {R : Type} [CommRing R]

/-- The unit is invertible at a direct sum when the right adjoint preserves the direct sum. -/
theorem isIso_unit_app_sigma {C D : Type*} [Category C] [Category D]
    {F : D ⥤ C} {G : C ⥤ D} (adj : F ⊣ G) {ι : Type*} (K : ι → D)
    [HasCoproductsOfShape ι C] [HasCoproductsOfShape ι D] [PreservesColimitsOfShape (Discrete ι) G]
    (h : ∀ i, IsIso (adj.unit.app (K i))) : IsIso (adj.unit.app (∐ K)) := by
  have : PreservesColimitsOfShape (Discrete ι) F :=
    adj.leftAdjoint_preservesColimits.preservesColimitsOfShape
  have hcomp : Limits.Sigma.map (fun i ↦ adj.unit.app (K i)) ≫ sigmaComparison (F ⋙ G) K =
      adj.unit.app (∐ K) := by
    refine Sigma.hom_ext _ _ fun i ↦ ?_
    rw [Limits.Sigma.ι_map_assoc, ι_comp_sigmaComparison]
    exact (adj.unit.naturality (Sigma.ι K i)).symm
  rw [← hcomp]; infer_instance

/-- The unit, read on a triangle. -/
def unitMapTriangle {C D : Type*} [Category C] [Category D]
    [HasZeroObject C] [HasZeroObject D] [Preadditive C] [Preadditive D]
    [HasShift C ℤ] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated C] [Pretriangulated D]
    {F : D ⥤ C} {G : C ⥤ D} (adj : F ⊣ G) [F.CommShift ℤ] [G.CommShift ℤ] [adj.CommShift ℤ]
    (Δ : Triangle D) : Δ ⟶ (F ⋙ G).mapTriangle.obj Δ :=
  Triangle.homMk _ _ (adj.unit.app Δ.obj₁) (adj.unit.app Δ.obj₂) (adj.unit.app Δ.obj₃)
    (adj.unit.naturality Δ.mor₁) (adj.unit.naturality Δ.mor₂) (by
      change Δ.mor₃ ≫ (shiftFunctor D (1 : ℤ)).map (adj.unit.app Δ.obj₁) =
        adj.unit.app Δ.obj₃ ≫ (F ⋙ G).map Δ.mor₃ ≫ ((F ⋙ G).commShiftIso (1 : ℤ)).hom.app Δ.obj₁
      rw [← Category.assoc, ← adj.unit.naturality Δ.mor₃, Category.assoc]
      congr 1
      exact (adj.unit_app_commShiftIso_hom_app ℤ (1 : ℤ) Δ.obj₁).symm)

/-- Two out of three for the invertibility of the unit on a distinguished triangle. -/
theorem isIso_unit_app_of_mem_distTriang {C D : Type*} [Category C] [Category D]
    [HasZeroObject C] [HasZeroObject D] [Preadditive C] [Preadditive D]
    [HasShift C ℤ] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated C] [Pretriangulated D]
    {F : D ⥤ C} {G : C ⥤ D} (adj : F ⊣ G) [F.CommShift ℤ] [G.CommShift ℤ]
    [adj.CommShift ℤ] [F.IsTriangulated] [G.IsTriangulated] (Δ : Triangle D)
    (hΔ : Δ ∈ distTriang D) :
    (IsIso (adj.unit.app Δ.obj₁) → IsIso (adj.unit.app Δ.obj₂) →
        IsIso (adj.unit.app Δ.obj₃)) ∧
      (IsIso (adj.unit.app Δ.obj₁) → IsIso (adj.unit.app Δ.obj₃) →
        IsIso (adj.unit.app Δ.obj₂)) ∧
      (IsIso (adj.unit.app Δ.obj₂) → IsIso (adj.unit.app Δ.obj₃) →
        IsIso (adj.unit.app Δ.obj₁)) := by
  have hΔ' : (F ⋙ G).mapTriangle.obj Δ ∈ distTriang D := (F ⋙ G).map_distinguished Δ hΔ
  exact ⟨fun h₁ h₂ ↦ isIso₃_of_isIso₁₂ (unitMapTriangle adj Δ) hΔ hΔ' h₁ h₂,
    fun h₁ h₃ ↦ isIso₂_of_isIso₁₃ (unitMapTriangle adj Δ) hΔ hΔ' h₁ h₃,
    fun h₂ h₃ ↦ isIso₁_of_isIso₂₃ (unitMapTriangle adj Δ) hΔ hΔ' h₂ h₃⟩

/-- The unit is invertible at every shift of an object at which it is invertible. -/
theorem isIso_unit_app_shift {C D : Type*} [Category C] [Category D]
    [HasShift C ℤ] [HasShift D ℤ]
    {F : D ⥤ C} {G : C ⥤ D} (adj : F ⊣ G) [F.CommShift ℤ] [G.CommShift ℤ]
    [adj.CommShift ℤ] (X : D) (h : IsIso (adj.unit.app X)) (k : ℤ) :
    IsIso (adj.unit.app (X⟦k⟧)) := by
  rw [← adj.unit_app_shift_commShiftIso_inv_app ℤ k X]; infer_instance

/-- **The unit is invertible everywhere** once it is at the regular module, when `A ⊗ᴸ_A N` is
compact. -/
theorem isIso_unit_of_regular {A C : DifferentialGradedAlgebra.{0, 0} R} (N : Bimodule A C)
    [IsCompactObject.{0} ((derivedTensorFunctor N).obj
      ((toHomotopyCategory A ⋙ (quasiIsomorphisms' A).Q).obj (regularModule A)))]
    (h : IsIso ((adjD N).unit.app ((quasiIsomorphisms' A).Q.obj (regK A)))) :
    IsIso (adjD N).unit := by
  let adj := adjD N
  have : (rHomD N).Additive := adj.right_adjoint_additive
  let _ : (rHomD N).CommShift ℤ := adj.rightAdjointCommShift ℤ
  have : adj.CommShift ℤ := adj.commShift_of_leftAdjoint ℤ
  have : (rHomD N).IsTriangulated := adj.isTriangulated_rightAdjoint
  have : IsCompactObject.{0}
      ((toHomotopyCategory A ⋙ (quasiIsomorphisms' A).Q).obj (regularModule A)) :=
    isCompactObject_q_regularModule A
  have hcop := preservesColimitsOfShape_discrete_derivedHomFunctor N
  have key : ∀ X, IsIso (adj.unit.app X) := by
    refine property_of_coproducts_of_two_out_of_three_of_shifts A
      (fun X ↦ IsIso (adj.unit.app X)) (fun {ι} K hK ↦ ?_) (fun Δ hΔ ↦ ?_) (fun k ↦ ?_)
    · have := hcop ι
      exact isIso_unit_app_sigma adj K hK
    · exact isIso_unit_app_of_mem_distTriang adj Δ hΔ
    · exact isIso_unit_app_shift adj _ h k
  exact NatIso.isIso_of_isIso_app _

/-- A DG algebra homomorphism `φ : B → C` viewed as a strict morphism of right DG `B`-modules
`regularModule B ⟶ restrictScalars φ (regularModule C)`. -/
def dgaHomToModHom {B C : DifferentialGradedAlgebra.{0, 0} R} (φ : B.Hom C) :
    regularModule B ⟶ restrictScalars φ (regularModule C) where
  toFun := φ.toAlgebraHom.toLinearMap
  map_smul x a := by
    change φ.toAlgebraHom (x * a) = φ.toAlgebraHom x * φ.toAlgebraHom a
    exact map_mul φ.toAlgebraHom x a
  map_grading n x hx := φ.map_grading n x hx
  map_d := LinearMap.ext fun x ↦ by
    change φ.toAlgebraHom (B.d x) = C.d (φ.toAlgebraHom x)
    exact φ.map_d x

/-- `restrictScalars φ (regularModule (TwistEnd.dga T))` presents
`Hom^•_S(TwistEnd.bimodule T φ, TwistCol.module T)`. -/
def twistEndHomData {S B : DifferentialGradedAlgebra.{0, 0} R}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : TwistCol.Data S ι) (φ : B.Hom (TwistEnd.dga T)) :
    HomModuleData B S (TwistEnd.bimodule T φ).rightModule (TwistCol.module T)
      (TwistEnd.bimodule T φ).leftAction where
  module := restrictScalars φ (regularModule (TwistEnd.dga T))
  homogeneousEquiv p :=
    { toFun := fun M ↦
        ⟨{ toFun := fun y ↦ TwistEnd.mulVec T M.1 y
           map_add' := fun a b ↦ TwistCol.ent_ext T (funext fun j ↦ by
             change ∑ i, TwistEnd.val T M.1 j i * (TwistCol.ent T a i + TwistCol.ent T b i) =
               (∑ i, TwistEnd.val T M.1 j i * TwistCol.ent T a i) +
                 ∑ i, TwistEnd.val T M.1 j i * TwistCol.ent T b i
             simp only [mul_add, Finset.sum_add_distrib])
           map_smul' := fun c a ↦ TwistCol.ent_ext T (funext fun j ↦ by
             change ∑ i, TwistEnd.val T M.1 j i * (c • TwistCol.ent T a i) =
               c • ∑ i, TwistEnd.val T M.1 j i * TwistCol.ent T a i
             simp only [mul_smul_comm, Finset.smul_sum]) },
         fun q y hy j ↦ Submodule.sum_mem _ fun i _ ↦ by
           have hm := SetLike.mul_mem_graded (M.2 j i) (hy i)
           have hd : p + T.deg i - T.deg j + (q - T.deg i) = q + p - T.deg j := by ring
           exact hd ▸ hm,
         fun s y ↦ TwistCol.ent_ext T (funext fun j ↦ by
           change ∑ i, TwistEnd.val T M.1 j i * (TwistCol.ent T y i * s) =
             (∑ i, TwistEnd.val T M.1 j i * TwistCol.ent T y i) * s
           rw [Finset.sum_mul]
           exact Finset.sum_congr rfl fun i _ ↦ (mul_assoc _ _ _).symm)⟩
      invFun := fun f ↦
        ⟨⟨fun j i ↦ TwistCol.ent T (f.val (TwistCol.gen T i)) j, fun j i ↦
            ⟨TwistCol.f_ent T _ j, by
              have hg : (TwistCol.module T).rmodule.smul (op (T.f i)) (TwistCol.gen T i) =
                  TwistCol.gen T i := (TwistCol.basis T).gen_f i
              have hf : (TwistCol.module T).rmodule.smul (op (T.f i)) (f.val (TwistCol.gen T i)) =
                  f.val ((TwistCol.module T).rmodule.smul (op (T.f i)) (TwistCol.gen T i)) :=
                (f.property.2 (T.f i) (TwistCol.gen T i)).symm
              change TwistCol.ent T ((TwistCol.module T).rmodule.smul (op (T.f i))
                  (f.val (TwistCol.gen T i))) j = _
              rw [hf, hg]⟩⟩,
         fun j i ↦ by
           have hg : TwistCol.gen T i ∈ (TwistCol.module T).grading (T.deg i) :=
             (TwistCol.basis T).gen_mem i
           have h := f.property.1 (T.deg i) (TwistCol.gen T i) hg j
           have hd : T.deg i + p - T.deg j = p + T.deg i - T.deg j := by ring
           exact hd ▸ h⟩
      left_inv := fun M ↦ Subtype.ext (TwistEnd.ext T fun j i ↦ TwistEnd.mulVec_gen T M.1 j i)
      right_inv := fun f ↦ Subtype.ext (LinearMap.ext fun y ↦ by
        conv_rhs => rw [← (TwistCol.basis T).expand y]
        rw [map_sum]
        refine TwistCol.ent_ext T (funext fun j ↦ ?_)
        rw [TwistCol.ent_sum, Finset.sum_apply]
        change ∑ i, TwistCol.ent T (f.val (TwistCol.gen T i)) j * TwistCol.ent T y i =
          ∑ i, TwistCol.ent T (f.val ((TwistCol.module T).rmodule.smul
            (op (TwistCol.ent T y i)) (TwistCol.gen T i))) j
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        erw [f.property.2]; rfl)
      map_add' := fun M N ↦ Subtype.ext (LinearMap.ext fun y ↦ TwistEnd.mulVec_add T M.1 N.1 y)
      map_smul' := fun c M ↦ Subtype.ext (LinearMap.ext fun y ↦ TwistCol.ent_ext T (funext fun j ↦ by
        change ∑ i, (c • TwistEnd.val T M.1 j i) * TwistCol.ent T y i =
          c • ∑ i, TwistEnd.val T M.1 j i * TwistCol.ent T y i
        simp only [smul_mul_assoc, Finset.smul_sum])) }
  map_d p M := Subtype.ext (LinearMap.ext fun y ↦ by
    change TwistEnd.mulVec T (TwistEnd.dLin T M.1) y =
      (TwistCol.module T).d (TwistEnd.mulVec T M.1 y) -
        gradedSign R p • TwistEnd.mulVec T M.1 ((TwistCol.module T).d y)
    rw [← DifferentialGraded.intCast_negOnePow, Int.cast_smul_eq_zsmul, TwistEnd.mulVec_d T M.2 y])
  map_smul p m q M a y := by
    have hact : (((TwistEnd.bimodule T φ).leftAction.val.action m a).v q (q + m) (by omega) y :
        (TwistEnd.bimodule T φ).rightModule.grading (q + m)).1 =
        TwistEnd.mulVec T (φ.toAlgebraHom a.1) y.1 := by
      dsimp only [TwistEnd.bimodule]; erw [bimoduleOfAction_action]; rfl
    refine (TwistEnd.mulVec_mul T M.1 (φ.toAlgebraHom a.1) y.1).trans ?_
    exact congrArg (TwistEnd.mulVec T M.1) hact.symm

/-- Canonical isomorphism `(twistEndHomData T φ).module ≅
(homPresentation (TwistEnd.bimodule T φ) (TwistCol.module T)).module`. -/
def twistEndHomIso {S B : DifferentialGradedAlgebra.{0, 0} R}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : TwistCol.Data S ι) (φ : B.Hom (TwistEnd.dga T)) :
    restrictScalars φ (regularModule (TwistEnd.dga T)) ≅
      (homPresentation (TwistEnd.bimodule T φ) (TwistCol.module T)).module :=
  let e := HomModuleData.compare (twistEndHomData T φ)
    (homPresentation (TwistEnd.bimodule T φ) (TwistCol.module T))
  { hom := e.hom, inv := e.inv, hom_inv_id := e.hom_inv_id, inv_hom_id := e.inv_hom_id }

lemma twistEnd_regularUnit_comp_inv {S B : DifferentialGradedAlgebra.{0, 0} R}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : TwistCol.Data S ι) (φ : B.Hom (TwistEnd.dga T)) :
    regularUnit (TwistEnd.bimodule T φ) ≫ (twistEndHomIso T φ).inv = dgaHomToModHom φ := by
  let P := TwistEnd.bimodule T φ
  apply DifferentialGradedModule.Hom.ext; apply LinearMap.ext; intro b
  induction b using DirectSum.Decomposition.inductionOn B.grading with
  | zero => simp
  | add x y hx hy =>
    change ((regularUnit P ≫ (twistEndHomIso T φ).inv).toFun (x + y)) =
      (dgaHomToModHom φ).toFun (x + y)
    rw [map_add, map_add, hx, hy]
  | @homogeneous n b =>
    let Z := (twistEndHomData T φ).module
    let H := homPresentation P (TwistCol.module T)
    let lhs : Z.grading n :=
      ⟨(twistEndHomIso T φ).inv.toFun ((regularUnit P).toFun b.1),
        (twistEndHomIso T φ).inv.map_grading n _ ((regularUnit P).map_grading n b.1 b.2)⟩
    let rhs : Z.grading n := ⟨φ.toAlgebraHom b.1, φ.map_grading n b.1 b.2⟩
    suffices lhs = rhs from congrArg Subtype.val this
    apply ((twistEndHomData T φ).homogeneousEquiv n).injective
    apply Subtype.ext; apply LinearMap.ext; intro y
    have hcomp : ((twistEndHomData T φ).homogeneousEquiv n lhs) =
        H.homogeneousEquiv n ⟨(regularUnit P).toFun b.1, (regularUnit P).map_grading n b.1 b.2⟩ := by
      have hc := (HomModuleData.compare_homogeneousEquiv (twistEndHomData T φ) H n lhs).symm
      dsimp only [twistEndHomIso, lhs] at hc ⊢
      have heq : (HomModuleData.compare (twistEndHomData T φ) H).hom.toFun
          ((HomModuleData.compare (twistEndHomData T φ) H).inv.toFun ((regularUnit P).toFun b.1)) =
          (regularUnit P).toFun b.1 :=
        LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun
          (HomModuleData.compare (twistEndHomData T φ) H).inv_hom_id) _
      exact hc.trans (congrArg (H.homogeneousEquiv n) (Subtype.ext heq))
    rw [hcomp]
    have hru := regularUnit_apply P n b y
    refine hru.trans ?_
    clear hru
    change (leftActionTotal B S (TwistCol.module T) P.leftAction.val) b.1 y =
      TwistEnd.mulVec T (φ.toAlgebraHom b.1) y
    rw [leftActionTotal_apply _ _ _ _ n b]
    induction y using DirectSum.Decomposition.inductionOn (TwistCol.module T).grading with
    | zero =>
      rw [map_zero]
      exact (TwistCol.ent_ext T (funext fun j ↦ by
        change TwistCol.ent T (TwistEnd.mulVec T (φ.toAlgebraHom b.1) 0) j = 0
        rw [TwistEnd.ent_mulVec]; exact Finset.sum_eq_zero fun i _ ↦ mul_zero _)).symm
    | add u v hu hv =>
      change (totalizeCochain S (TwistCol.module T) n (P.leftAction.val.action n b)) (u + v) = _
      rw [map_add]
      refine (congrArg₂ (· + ·) hu hv).trans ?_
      exact (TwistCol.ent_ext T (funext fun j ↦ by
        change TwistCol.ent T (TwistEnd.mulVec T (φ.toAlgebraHom b.1) (u + v)) j =
          TwistCol.ent T (TwistEnd.mulVec T (φ.toAlgebraHom b.1) u) j +
            TwistCol.ent T (TwistEnd.mulVec T (φ.toAlgebraHom b.1) v) j
        rw [TwistEnd.ent_mulVec, TwistEnd.ent_mulVec, TwistEnd.ent_mulVec,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [TwistCol.ent_add, Pi.add_apply, mul_add])).symm
    | @homogeneous q y =>
      rw [totalizeCochain_apply_of_eq _ _ n q (q + n) rfl _ y]
      dsimp only [P, TwistEnd.bimodule, Submodule.coe_subtype]
      erw [bimoduleOfAction_action]; rfl

/-- For a finite strictly weighted `T : TwistCol.Data S ι` and `φ : B.Hom (TwistEnd.dga T)`,
invertibility of `(adjD (TwistEnd.bimodule T φ)).unit` at `regularModule B` is equivalent to `φ`
being a quasi-isomorphism. -/
theorem twistEnd_unit_regular_iff_quasiIso {S B : DifferentialGradedAlgebra.{0, 0} R}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : TwistCol.Data S ι) (w : ι → ℕ) (hw : ∀ j i, T.δ j i ≠ 0 → w j < w i)
    (φ : B.Hom (TwistEnd.dga T)) :
    IsIso ((adjD (TwistEnd.bimodule T φ)).unit.app ((quasiIsomorphisms' B).Q.obj (regK B))) ↔
      QuasiIso ((forgetToCochainComplex B).map (dgaHomToModHom φ)) := by
  let P := TwistEnd.bimodule T φ
  have hp : (acyclic' S).leftOrthogonal ((toHomotopyCategory S).obj P.rightModule) :=
    TwistCol.leftOrthogonal T w hw
  let e := twistEndHomIso T φ
  constructor
  · intro hu
    let X := regK B
    let Y := (toHomotopyCategory S).obj P.rightModule
    let s : X ⟶ (homK P).obj Y :=
      (toHomotopyCategory B).map (regularUnit P ≫ e.inv) ≫ (unitDescent P e).hom
    have ht : IsIso (((adjK P).homEquiv X Y).symm s) := by
      dsimp only [s]; rw [unitDescent_adj]
      exact ((tensorCompFunctor_quotient P).symm.app (regularModule B) ≪≫
        (toHomotopyCategory S).mapIso (tensorRegularIso P).val).isIso_hom
    have : IsIso (derivedHomData B S P.rightModule P.leftAction).comparison :=
      DerivedHomData.isIso_comparison_of_bijective_q_map B S P.rightModule P.leftAction
        (derivedHomData B S P.rightModule P.leftAction)
        (fun Z ↦ bijective_q_map_of_leftOrthogonal hp Z)
    have : IsIso ((derivedTensorFunctorCounit P).app X) :=
      isIso_derivedTensorFunctorCounit_app_of_leftOrthogonal P _
        (leftOrthogonal_acyclic_toHomotopyCategory_regularModule (A := B))
    have hfac := derived_adj_fac P X Y s
    have hhs : IsIso ((quasiIsomorphisms' B).Q.map s ≫
        (derivedHomData B S P.rightModule P.leftAction).comparison.app Y) := by
      rw [← hfac]
      exact IsIso.comp_isIso
    have hs : IsIso ((quasiIsomorphisms' B).Q.map s) :=
      IsIso.of_isIso_comp_right _
        ((derivedHomData B S P.rightModule P.leftAction).comparison.app Y)
    have hmap : IsIso ((quasiIsomorphisms' B).Q.map
        ((toHomotopyCategory B).map (regularUnit P ≫ e.inv))) := by
      dsimp only [s] at hs
      rw [Functor.map_comp] at hs
      exact IsIso.of_isIso_comp_right _ ((quasiIsomorphisms' B).Q.map (unitDescent P e).hom)
    rw [twistEnd_regularUnit_comp_inv T φ] at hmap
    exact (isIso_q_map_toHomotopyCategory_map_iff _ _).mp hmap
  · intro hq
    refine unit_regular_of_strict P hp e ?_
    rwa [twistEnd_regularUnit_comp_inv T φ]

/-- `IsIso (adjD (TwistEnd.bimodule T φ)).unit` follows from `φ` being a quasi-isomorphism when
`T` is strictly weighted. -/
theorem twistEnd_isIso_unit_of_quasiIso {S B : DifferentialGradedAlgebra.{0, 0} R}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : TwistCol.Data S ι) (w : ι → ℕ) (hw : ∀ j i, T.δ j i ≠ 0 → w j < w i)
    (φ : B.Hom (TwistEnd.dga T))
    (hq : QuasiIso ((forgetToCochainComplex B).map (dgaHomToModHom φ))) :
    IsIso (adjD (TwistEnd.bimodule T φ)).unit := by
  have : IsCompactObject.{0} ((derivedTensorFunctor (TwistEnd.bimodule T φ)).obj
      ((toHomotopyCategory B ⋙ (quasiIsomorphisms' B).Q).obj (regularModule B))) :=
    isCompactObject_of_iso (derivedTensorRegularIso (TwistEnd.bimodule T φ))
      (TwistCol.isCompact T w hw)
  exact isIso_unit_of_regular _ ((twistEnd_unit_regular_iff_quasiIso T w hw φ).mpr hq)

/-- If `dgaHomToModHom φ` is a quasi-isomorphism, then `φ.cohomologyMap m` is bijective for all `m`. -/
lemma bijective_cohomologyMap_of_quasiIso_dgaHom {B C : DifferentialGradedAlgebra.{0, 0} R}
    (φ : B.Hom C) (h : QuasiIso ((forgetToCochainComplex B).map (dgaHomToModHom φ))) (m : ℤ) :
    Function.Bijective (φ.cohomologyMap m) :=
  φ.bijective_cohomologyMap_of_quasiIso h m

/-- Universal lift of a `BalancedBilinearMap` to a morphism out of `tensorObj N M`. -/
def bimTensorLift {A B : DifferentialGradedAlgebra.{0, 0} R}
    (N : Bimodule A B) (M : DifferentialGradedModule.{0, 0, 0} A)
    (P : DifferentialGradedModule.{0, 0, 0} B) (t : BalancedBilinearMap M N P) :
    tensorObj N M ⟶ P :=
  Classical.choose ((tensorDGFunctor N).universal M P t)

lemma bimTensorLift_pure {A B : DifferentialGradedAlgebra.{0, 0} R}
    (N : Bimodule A B) (M : DifferentialGradedModule.{0, 0, 0} A)
    (P : DifferentialGradedModule.{0, 0, 0} B) (t : BalancedBilinearMap M N P)
    (x : M.M) (y : N.rightModule.M) :
    (bimTensorLift N M P t).toFun ((tensorPure N M).toLinearMap x y) = t.toLinearMap x y :=
  (Classical.choose_spec ((tensorDGFunctor N).universal M P t)).1 x y

/-- Strict isomorphism `tensorObj (regular φ) (TwistCol.module T) ≅
TwistCol.module (TwistCol.push φ T)`. -/
def twistColPushTensorIso {A B : DifferentialGradedAlgebra.{0, 0} R}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (φ : A.Hom B) (T : TwistCol.Data A ι) :
    tensorObj (regular φ) (TwistCol.module T) ≅ TwistCol.module (TwistCol.push φ T) := by
  let P := regular φ
  let L := TwistCol.module T
  let Tp := TwistCol.push φ T
  let M := TwistCol.module Tp
  let toB : P.rightModule.M → B.A := fun b ↦ b
  let t : BalancedBilinearMap L P M :=
    { toLinearMap :=
        { toFun := fun x ↦
            { toFun := fun b ↦
                ⟨fun i ↦ φ.toAlgebraHom (TwistCol.ent T x i) * toB b, fun i ↦ by
                  change φ.toAlgebraHom (T.f i) * (φ.toAlgebraHom (TwistCol.ent T x i) * toB b) = _
                  rw [← mul_assoc, ← map_mul, TwistCol.f_ent]⟩
              map_add' := fun b₁ b₂ ↦ TwistCol.ent_ext Tp (funext fun i ↦ by
                change φ.toAlgebraHom _ * (toB b₁ + toB b₂) = _ + _; exact mul_add _ _ _)
              map_smul' := fun r b ↦ TwistCol.ent_ext Tp (funext fun i ↦ by
                change φ.toAlgebraHom _ * (r • toB b) = r • _; exact mul_smul_comm _ _ _) }
          map_add' := fun x₁ x₂ ↦ LinearMap.ext fun b ↦ TwistCol.ent_ext Tp (funext fun i ↦ by
            change φ.toAlgebraHom (TwistCol.ent T x₁ i + TwistCol.ent T x₂ i) * toB b =
              φ.toAlgebraHom (TwistCol.ent T x₁ i) * toB b + φ.toAlgebraHom (TwistCol.ent T x₂ i) * toB b
            rw [map_add, add_mul])
          map_smul' := fun r x ↦ LinearMap.ext fun b ↦ TwistCol.ent_ext Tp (funext fun i ↦ by
            change φ.toAlgebraHom (r • TwistCol.ent T x i) * toB b =
              r • (φ.toAlgebraHom (TwistCol.ent T x i) * toB b)
            rw [map_smul, smul_mul_assoc]) }
      map_grading := fun p q x b i ↦ by
        have hm := SetLike.mul_mem_graded (φ.map_grading (p - T.deg i) _ (x.2 i)) (show toB b.1 ∈ B.grading q from b.2)
        have hd : p - T.deg i + q = p + q - T.deg i := by ring
        exact hd ▸ hm
      map_d := fun p x b ↦ TwistCol.ent_ext Tp (funext fun i ↦ by
        have hx : φ.toAlgebraHom (TwistCol.ent T x.1 i) ∈ B.grading (p - T.deg i) :=
          φ.map_grading (p - T.deg i) _ (x.2 i)
        change ∑ j, φ.toAlgebraHom (T.δ i j) * (φ.toAlgebraHom (TwistCol.ent T x.1 j) * toB b) +
            ((T.deg i).negOnePow : ℤ) • B.d (φ.toAlgebraHom (TwistCol.ent T x.1 i) * toB b) =
          φ.toAlgebraHom (∑ j, T.δ i j * TwistCol.ent T x.1 j +
            ((T.deg i).negOnePow : ℤ) • A.d (TwistCol.ent T x.1 i)) * toB b +
          (p.negOnePow : ℤ) • (φ.toAlgebraHom (TwistCol.ent T x.1 i) * B.d (toB b))
        rw [DGA.leibniz_left B hx, smul_add, smul_smul, ← Units.val_mul, ← Int.negOnePow_add,
          show T.deg i + (p - T.deg i) = p by ring, map_add, map_sum, map_zsmul, φ.map_d,
          add_mul, Finset.sum_mul, smul_mul_assoc, ← add_assoc]
        congr 2; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, mul_assoc])
      balance := fun p q n x b a ↦ TwistCol.ent_ext Tp (funext fun i ↦ by
        change φ.toAlgebraHom (TwistCol.ent T x.1 i * a.1) * toB b.1 =
          φ.toAlgebraHom (TwistCol.ent T x.1 i) * toB (((P.leftAction.val.action n a).v q (q + n) (by omega) b).1)
        have hact : toB (((P.leftAction.val.action n a).v q (q + n) (by omega) b).1) =
            φ.toAlgebraHom a.1 * toB b.1 := regularBimoduleStructure_action φ n q a b
        rw [hact, map_mul, mul_assoc])
      map_right := fun x b c ↦ TwistCol.ent_ext Tp (funext fun i ↦ by
        change φ.toAlgebraHom (TwistCol.ent T x i) * (toB b * c) =
          (φ.toAlgebraHom (TwistCol.ent T x i) * toB b) * c
        exact (mul_assoc _ _ _).symm) }
  let fwdHom : tensorObj P L ⟶ M := bimTensorLift P L M t
  let invHom : M ⟶ tensorObj P L :=
    { toFun :=
        { toFun := fun y ↦ ∑ i : ι, (tensorPure P L).toLinearMap (TwistCol.gen T i) (TwistCol.ent Tp y i)
          map_add' := fun y₁ y₂ ↦ by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ (tensorPure P L).toLinearMap (TwistCol.gen T i) |>.map_add _ _
          map_smul' := fun r y ↦ by
            rw [Finset.smul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ (tensorPure P L).toLinearMap (TwistCol.gen T i) |>.map_smul r _ }
      map_smul := fun y b ↦ by
        change ∑ i : ι, (tensorPure P L).toLinearMap (TwistCol.gen T i)
            (P.rightModule.rmodule.smul (op b) (TwistCol.ent Tp y i)) =
          (tensorObj P L).rmodule.smul (op b)
            (∑ i : ι, (tensorPure P L).toLinearMap (TwistCol.gen T i) (TwistCol.ent Tp y i))
        let _ := (tensorObj P L).rmodule
        let f : ι → (tensorObj P L).M := fun i ↦ (tensorPure P L).toLinearMap (TwistCol.gen T i) (TwistCol.ent Tp y i)
        change _ = op b • ∑ i : ι, f i
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ ↦
          (tensorPure P L).map_right (TwistCol.gen T i) (TwistCol.ent Tp y i) b
      map_grading := fun n y hy ↦ Submodule.sum_mem _ fun i _ ↦ by
        have hm := (tensorPure P L).map_grading (T.deg i) (n - T.deg i)
          ⟨TwistCol.gen T i, (TwistCol.basis T).gen_mem i⟩ ⟨TwistCol.ent Tp y i, hy i⟩
        have hd : T.deg i + (n - T.deg i) = n := by ring
        exact hd ▸ hm
      map_d := LinearMap.ext fun y ↦ by
        change ∑ i : ι, (tensorPure P L).toLinearMap (TwistCol.gen T i) (TwistCol.ent Tp (M.d y) i) =
          (tensorObj P L).d (∑ i : ι, (tensorPure P L).toLinearMap (TwistCol.gen T i) (TwistCol.ent Tp y i))
        rw [map_sum]
        have hbal : ∀ (j : ι) {q n : ℤ} (a : A.grading n) (b : P.rightModule.grading q),
            (tensorPure P L).toLinearMap (TwistCol.gen T j) (φ.toAlgebraHom a.1 * toB b.1) =
              (tensorPure P L).toLinearMap (L.rmodule.smul (op a.1) (TwistCol.gen T j)) b.1 := by
          intro j q n a b
          have h := (tensorPure P L).balance (T.deg j) q n
            ⟨TwistCol.gen T j, (TwistCol.basis T).gen_mem j⟩ b a
          refine Eq.trans ?_ h.symm
          exact congrArg ((tensorPure P L).toLinearMap (TwistCol.gen T j))
            (regularBimoduleStructure_action φ n q a b).symm
        have hbal' : ∀ (j : ι) {n : ℤ} (a : A.grading n) (b : B.A),
            (tensorPure P L).toLinearMap (TwistCol.gen T j) (φ.toAlgebraHom a.1 * b) =
              (tensorPure P L).toLinearMap (L.rmodule.smul (op a.1) (TwistCol.gen T j)) b := by
          intro j n a b
          induction b using DirectSum.Decomposition.inductionOn B.grading with
          | zero => simp
          | add u v hu hv => rw [mul_add, map_add, map_add, hu, hv]
          | @homogeneous q b => exact hbal j a b
        have hd1 : ∀ i, (tensorObj P L).d
            ((tensorPure P L).toLinearMap (TwistCol.gen T i) (TwistCol.ent Tp y i)) =
            (tensorPure P L).toLinearMap (L.d (TwistCol.gen T i)) (TwistCol.ent Tp y i) +
              ((T.deg i).negOnePow : ℤ) • (tensorPure P L).toLinearMap (TwistCol.gen T i)
                (B.d (TwistCol.ent Tp y i)) := fun i ↦
          (tensorPure P L).map_d (T.deg i) ⟨TwistCol.gen T i, (TwistCol.basis T).gen_mem i⟩ _
        simp_rw [hd1, Finset.sum_add_distrib]
        conv_rhs =>
          arg 1; arg 2; ext i
          rw [TwistCol.d_gen, map_sum, LinearMap.sum_apply]
        rw [Finset.sum_comm (s := Finset.univ)]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        change (tensorPure P L).toLinearMap (TwistCol.gen T j)
            (∑ i, φ.toAlgebraHom (T.δ j i) * TwistCol.ent Tp y i +
              ((T.deg j).negOnePow : ℤ) • B.d (TwistCol.ent Tp y j)) = _
        rw [map_add, map_sum, map_zsmul]
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ hbal' j ⟨T.δ j i, T.δ_mem j i⟩ _ }
  refine { hom := fwdHom, inv := invHom, hom_inv_id := ?_, inv_hom_id := ?_ }
  · apply DifferentialGradedModule.Hom.ext
    apply tensorObj_linearMap_ext P L
    intro x b
    change invHom.toFun (fwdHom.toFun ((tensorPure P L).toLinearMap x b)) = _
    rw [show fwdHom.toFun ((tensorPure P L).toLinearMap x b) = t.toLinearMap x b from
      bimTensorLift_pure P L M t x b]
    change ∑ i, (tensorPure P L).toLinearMap (TwistCol.gen T i)
        (φ.toAlgebraHom (TwistCol.ent T x i) * toB b) = _
    have hbal : ∀ (i : ι) (a : A.A) (c : B.A),
        (tensorPure P L).toLinearMap (TwistCol.gen T i) (φ.toAlgebraHom a * c) =
          (tensorPure P L).toLinearMap (L.rmodule.smul (op a) (TwistCol.gen T i)) c := by
      intro i a c
      induction a using DirectSum.Decomposition.inductionOn A.grading with
      | zero =>
        rw [map_zero, zero_mul, map_zero]
        have hz : L.rmodule.smul (op (0 : A.A)) (TwistCol.gen T i) = 0 := by
          let _ := L.rmodule; rw [MulOpposite.op_zero]; exact zero_smul _ _
        rw [hz, map_zero, LinearMap.zero_apply]
      | add u v hu hv =>
        rw [map_add, add_mul, map_add, hu, hv]
        have ha : L.rmodule.smul (op (u + v)) (TwistCol.gen T i) =
            L.rmodule.smul (op u) (TwistCol.gen T i) + L.rmodule.smul (op v) (TwistCol.gen T i) := by
          let _ := L.rmodule; rw [MulOpposite.op_add]; exact add_smul _ _ _
        rw [ha, map_add, LinearMap.add_apply]
      | @homogeneous n a =>
        induction c using DirectSum.Decomposition.inductionOn B.grading with
        | zero => simp
        | add u v hu hv => rw [mul_add, map_add, map_add, hu, hv]
        | @homogeneous q c =>
          have h := (tensorPure P L).balance (T.deg i) q n
            ⟨TwistCol.gen T i, (TwistCol.basis T).gen_mem i⟩ c a
          refine Eq.trans ?_ h.symm
          exact congrArg ((tensorPure P L).toLinearMap (TwistCol.gen T i))
            (regularBimoduleStructure_action φ n q a c).symm
    conv_rhs => rw [← (TwistCol.basis T).expand x, map_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ hbal i _ _
  · apply DifferentialGradedModule.Hom.ext; apply LinearMap.ext; intro y
    change fwdHom.toFun (∑ i, (tensorPure P L).toLinearMap (TwistCol.gen T i) (TwistCol.ent Tp y i)) = y
    rw [map_sum]
    refine TwistCol.ent_ext Tp (funext fun j ↦ ?_)
    rw [TwistCol.ent_sum, Finset.sum_apply]
    have hf : ∀ i, TwistCol.ent Tp (fwdHom.toFun
        ((tensorPure P L).toLinearMap (TwistCol.gen T i) (TwistCol.ent Tp y i))) j =
        if j = i then TwistCol.ent Tp y i else 0 := by
      intro i
      rw [show fwdHom.toFun ((tensorPure P L).toLinearMap (TwistCol.gen T i) (TwistCol.ent Tp y i)) =
        t.toLinearMap (TwistCol.gen T i) (TwistCol.ent Tp y i) from bimTensorLift_pure P L M t _ _]
      change φ.toAlgebraHom (TwistCol.ent T (TwistCol.gen T i) j) * TwistCol.ent Tp y i = _
      rw [TwistCol.ent_gen]
      by_cases hji : j = i
      · subst hji; rw [Pi.single_eq_same, if_pos rfl]; exact TwistCol.f_ent Tp y j
      · rw [Pi.single_eq_of_ne hji, if_neg hji, map_zero, zero_mul]
    simp_rw [hf, Finset.sum_ite_eq Finset.univ j, if_pos (Finset.mem_univ j)]

end TwistEndUnit

/-! ## Section 2: Diagonal embedding into `TwistEnd` and weighted K-flatness -/

section DiagAndFlat

variable {R : Type} [CommRing R]

private lemma negOnePow_sq' (a : ℤ) : (a.negOnePow : ℤ) * (a.negOnePow : ℤ) = 1 := by
  rw [← Units.val_mul, Int.units_mul_self, Units.val_one]

/-- Diagonal matrix in `TwistEnd.dga T` associated to a degree-`m` element `s ∈ S`. -/
def twistEndDiagMat {S : DifferentialGradedAlgebra.{0, 0} R}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : TwistCol.Data S ι) (m : ℤ) (s : S.A)
    (hcomm : ∀ i, s * T.f i = T.f i * s) : TwistEnd.Mat T where
  mat j i := if j = i then ((T.deg i * m).negOnePow : ℤ) • (T.f i * s) else 0
  cut j i := by
    split_ifs with h
    · subst h
      rw [mul_smul_comm, smul_mul_assoc, ← mul_assoc, T.f_idem, mul_assoc, hcomm j,
        ← mul_assoc, T.f_idem]
      exact ⟨rfl, rfl⟩
    · exact ⟨mul_zero _, zero_mul _⟩

/-- Embed a DG algebra `E` into `TwistEnd.dga T` via Koszul-signed diagonal matrices along
`ψ : E.Hom S`, whenever `ψ` graded-commutes with `T.f` and `T.δ`. -/
def twistEndDiagHom {S E : DifferentialGradedAlgebra.{0, 0} R}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : TwistCol.Data S ι) (ψ : E.Hom S)
    (hcf : ∀ (b : E.A) (i : ι), ψ.toAlgebraHom b * T.f i = T.f i * ψ.toAlgebraHom b)
    (hcd : ∀ (m : ℤ) (b : E.A), b ∈ E.grading m → ∀ j i : ι,
      ψ.toAlgebraHom b * T.δ j i =
        (((T.deg i - T.deg j + 1) * m).negOnePow : ℤ) • (T.δ j i * ψ.toAlgebraHom b)) :
    E.Hom (TwistEnd.dga T) := by
  let piece (m : ℤ) : E.grading m →ₗ[R] (TwistEnd.dga T).A :=
    { toFun := fun b ↦ twistEndDiagMat T m (ψ.toAlgebraHom b.1) (hcf b.1)
      map_add' := fun b₁ b₂ ↦ TwistEnd.ext T fun j i ↦ by
        rw [TwistEnd.val_add]
        change (if j = i then ((T.deg i * m).negOnePow : ℤ) • (T.f i * ψ.toAlgebraHom (b₁.1 + b₂.1)) else 0) =
          (if j = i then ((T.deg i * m).negOnePow : ℤ) • (T.f i * ψ.toAlgebraHom b₁.1) else 0) +
            (if j = i then ((T.deg i * m).negOnePow : ℤ) • (T.f i * ψ.toAlgebraHom b₂.1) else 0)
        split_ifs
        · rw [map_add, mul_add, smul_add]
        · rw [add_zero]
      map_smul' := fun r b ↦ TwistEnd.ext T fun j i ↦ by
        rw [RingHom.id_apply, TwistEnd.val_smul]
        change (if j = i then ((T.deg i * m).negOnePow : ℤ) • (T.f i * ψ.toAlgebraHom (r • b.1)) else 0) =
          r • (if j = i then ((T.deg i * m).negOnePow : ℤ) • (T.f i * ψ.toAlgebraHom b.1) else 0)
        split_ifs
        · rw [map_smul, mul_smul_comm, smul_comm]
        · rw [smul_zero] }
  let toLin : E.A →ₗ[R] (TwistEnd.dga T).A :=
    (DirectSum.toModule R ℤ (TwistEnd.dga T).A piece).comp
      (DirectSum.decomposeLinearEquiv E.grading).toLinearMap
  have htoLin_hom : ∀ {m : ℤ} {b : E.A} (hb : b ∈ E.grading m),
      toLin b = twistEndDiagMat T m (ψ.toAlgebraHom b) (hcf b) := fun {m b} hb ↦ by
    dsimp only [toLin, LinearMap.comp_apply]
    change DirectSum.toModule R ℤ (TwistEnd.dga T).A piece (DirectSum.decompose E.grading b) = _
    rw [DirectSum.decompose_of_mem E.grading hb, ← DirectSum.lof_eq_of R, DirectSum.toModule_lof]
    rfl
  let toAlg : E.A →ₐ[R] (TwistEnd.dga T).A :=
    { toFun := toLin
      map_zero' := map_zero toLin
      map_add' := map_add toLin
      map_one' := by
        change toLin 1 = 1
        rw [htoLin_hom (SetLike.one_mem_graded _)]
        refine TwistEnd.ext T fun j i ↦ ?_
        change (if j = i then _ else 0) = Matrix.diagonal T.f j i
        split_ifs with h
        · subst h; rw [mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul, map_one, mul_one,
            Matrix.diagonal_apply_eq]
        · rw [Matrix.diagonal_apply_ne _ h]
      map_mul' := fun x y ↦ by
        change toLin (x * y) = toLin x * toLin y
        induction x using DirectSum.Decomposition.inductionOn E.grading with
        | zero => rw [zero_mul, map_zero, zero_mul]
        | add a b ha hb => rw [add_mul, map_add, map_add, add_mul, ha, hb]
        | @homogeneous m a =>
          induction y using DirectSum.Decomposition.inductionOn E.grading with
          | zero => rw [mul_zero, map_zero, mul_zero]
          | add u v hu hv => rw [mul_add, map_add, map_add, mul_add, hu, hv]
          | @homogeneous k b =>
            rw [htoLin_hom (SetLike.mul_mem_graded a.2 b.2), htoLin_hom a.2, htoLin_hom b.2]
            refine TwistEnd.ext T fun j i ↦ ?_
            change (if j = i then ((T.deg i * (m + k)).negOnePow : ℤ) • (T.f i * ψ.toAlgebraHom (a.1 * b.1)) else 0) =
              ∑ l, (if j = l then ((T.deg l * m).negOnePow : ℤ) • (T.f l * ψ.toAlgebraHom a.1) else 0) *
                (if l = i then ((T.deg i * k).negOnePow : ℤ) • (T.f i * ψ.toAlgebraHom b.1) else 0)
            rw [Finset.sum_eq_single i (fun l _ hl ↦ by rw [if_neg hl, mul_zero]) (by simp),
              if_pos rfl]
            split_ifs with h
            · subst h
              rw [smul_mul_smul_comm, ← Units.val_mul, ← Int.negOnePow_add,
                show T.deg j * m + T.deg j * k = T.deg j * (m + k) by ring, map_mul,
                mul_assoc (T.f j), ← mul_assoc (ψ.toAlgebraHom a.1), hcf a.1 j,
                ← mul_assoc (T.f j) (T.f j * ψ.toAlgebraHom a.1), ← mul_assoc (T.f j) (T.f j),
                T.f_idem, ← mul_assoc]
            · rw [zero_mul]
      commutes' := fun r ↦ by
        change toLin (algebraMap R E.A r) = algebraMap R (TwistEnd.dga T).A r
        rw [Algebra.algebraMap_eq_smul_one, map_smul, htoLin_hom (SetLike.one_mem_graded _),
          Algebra.algebraMap_eq_smul_one]
        congr 1
        refine TwistEnd.ext T fun j i ↦ ?_
        change (if j = i then _ else 0) = Matrix.diagonal T.f j i
        split_ifs with h
        · subst h; rw [mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul, map_one, mul_one,
            Matrix.diagonal_apply_eq]
        · rw [Matrix.diagonal_apply_ne _ h] }
  refine
    { toAlgebraHom := toAlg
      map_grading := fun m b hb j i ↦ by
        change TwistEnd.val T (toLin b) j i ∈ S.grading (m + T.deg i - T.deg j)
        rw [htoLin_hom hb]
        change (if j = i then _ else 0) ∈ S.grading (m + T.deg i - T.deg j)
        split_ifs with h
        · subst h; rw [add_sub_cancel_right]
          exact zsmul_mem (zero_add m ▸ SetLike.mul_mem_graded (T.f_mem j) (ψ.map_grading m b hb)) _
        · exact Submodule.zero_mem _
      map_d := fun b ↦ by
        induction b using DirectSum.Decomposition.inductionOn E.grading with
        | zero => simp
        | add u v hu hv =>
          change toAlg (E.d (u + v)) = TwistEnd.dLin T (toAlg (u + v))
          rw [map_add, map_add, map_add, map_add]
          exact congrArg₂ (· + ·) hu hv
        | @homogeneous m b =>
          change toLin (E.d b.1) = TwistEnd.dLin T (toLin b.1)
          have hmem : toLin b.1 ∈ TwistEnd.gr T m := fun j i ↦ by
            rw [htoLin_hom b.2]; change (if j = i then _ else 0) ∈ S.grading (m + T.deg i - T.deg j)
            split_ifs with h
            · subst h; rw [add_sub_cancel_right]
              have hm := SetLike.mul_mem_graded (T.f_mem j) (ψ.map_grading m b.1 b.2)
              rw [zero_add] at hm
              exact zsmul_mem hm _
            · exact Submodule.zero_mem _
          rw [htoLin_hom (E.d_mem m b.1 b.2)]
          refine TwistEnd.ext T fun j i ↦ ?_
          rw [TwistEnd.val_dLin_homog T hmem j i]
          simp only [htoLin_hom b.2]
          change (if j = i then ((T.deg i * (m + 1)).negOnePow : ℤ) • (T.f i * ψ.toAlgebraHom (E.d b.1)) else 0) =
            (∑ l, T.δ j l * (if l = i then ((T.deg i * m).negOnePow : ℤ) • (T.f i * ψ.toAlgebraHom b.1) else 0)) +
            ((T.deg j).negOnePow : ℤ) • S.d (if j = i then ((T.deg i * m).negOnePow : ℤ) • (T.f i * ψ.toAlgebraHom b.1) else 0) -
            (m.negOnePow : ℤ) • ∑ l, (if j = l then ((T.deg l * m).negOnePow : ℤ) • (T.f l * ψ.toAlgebraHom b.1) else 0) * T.δ l i
          rw [Finset.sum_eq_single i (fun l _ hl ↦ by rw [if_neg hl, mul_zero]) (by simp),
            if_pos rfl,
            Finset.sum_eq_single j (fun l _ hl ↦ by rw [if_neg hl.symm, zero_mul]) (by simp),
            if_pos rfl, mul_smul_comm, smul_mul_assoc, ← mul_assoc, T.δ_right,
            mul_assoc (T.f j), hcd m b.1 b.2 j i, mul_smul_comm, ← mul_assoc, T.δ_left,
            smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul,
            ← Int.negOnePow_add, ← Int.negOnePow_add]
          have hsgn : (m + T.deg j * m + (T.deg i - T.deg j + 1) * m).negOnePow =
              (T.deg i * m).negOnePow := by
            rw [show m + T.deg j * m + (T.deg i - T.deg j + 1) * m = T.deg i * m + (m + m) by ring,
              Int.negOnePow_add, Int.negOnePow_even (m + m) ⟨m, rfl⟩, mul_one]
          rw [hsgn, add_sub_cancel_left]
          split_ifs with h
          · subst h
            rw [map_zsmul, DGA.leibniz_left S (T.f_mem j), T.f_d, zero_mul, zero_add,
              Int.negOnePow_zero, Units.val_one, one_zsmul, smul_smul, ← Units.val_mul,
              ← Int.negOnePow_add, show T.deg j + T.deg j * m = T.deg j * (m + 1) by ring, ψ.map_d]
          · rw [map_zero, smul_zero] }

lemma twistEndDiagHom_apply_homog {S E : DifferentialGradedAlgebra.{0, 0} R}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : TwistCol.Data S ι) (ψ : E.Hom S) (hcf) (hcd)
    {m : ℤ} {b : E.A} (hb : b ∈ E.grading m) (j i : ι) :
    TwistEnd.val T ((twistEndDiagHom T ψ hcf hcd).toAlgebraHom b) j i =
      if j = i then ((T.deg i * m).negOnePow : ℤ) • (T.f i * ψ.toAlgebraHom b) else 0 := by
  dsimp only [twistEndDiagHom]
  change TwistEnd.val T (DirectSum.toModule R ℤ _ _ (DirectSum.decompose E.grading b)) j i = _
  rw [DirectSum.decompose_of_mem E.grading hb, ← DirectSum.lof_eq_of R, DirectSum.toModule_lof]
  rfl

/-- A `pushHom` map on `T` and a `twistEndDiagHom` map graded-commute when the underlying
algebra maps graded-commute on entries. -/
lemma pushHom_twistEndDiagHom_anticommutes
    {S₀ S B E : DifferentialGradedAlgebra.{0, 0} R}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : TwistCol.Data S₀ ι) (ιL : S₀.Hom S) (ρ : B.Hom (TwistEnd.dga T))
    (ψ : E.Hom S) (hcf) (hcd)
    (hcomm : ∀ (m k : ℤ) (a : S₀.A), a ∈ S₀.grading m → ∀ (b : E.A), b ∈ E.grading k →
      ψ.toAlgebraHom b * ιL.toAlgebraHom a =
        ((m * k).negOnePow : ℤ) • (ιL.toAlgebraHom a * ψ.toAlgebraHom b)) :
    AnticommutesAlong B E (TwistEnd.dga (TwistCol.push ιL T))
      ((TwistEnd.pushHom ιL T).comp ρ)
      (twistEndDiagHom (TwistCol.push ιL T) ψ hcf hcd) := by
  intro m k a b
  refine TwistEnd.ext (TwistCol.push ιL T) fun j i ↦ ?_
  change ∑ l, TwistEnd.val _ (((TwistEnd.pushHom ιL T).comp ρ).toAlgebraHom a.1) j l *
      TwistEnd.val _ ((twistEndDiagHom _ ψ hcf hcd).toAlgebraHom b.1) l i =
    ((-1 : ℤˣ) ^ (k * m)) • ∑ l,
      TwistEnd.val _ ((twistEndDiagHom _ ψ hcf hcd).toAlgebraHom b.1) j l *
        TwistEnd.val _ (((TwistEnd.pushHom ιL T).comp ρ).toAlgebraHom a.1) l i
  simp_rw [twistEndDiagHom_apply_homog _ ψ hcf hcd b.2]
  rw [Finset.sum_eq_single i (fun l _ hl ↦ by rw [if_neg hl, mul_zero]) (by simp), if_pos rfl,
    Finset.sum_eq_single j (fun l _ hl ↦ by rw [if_neg hl.symm, zero_mul]) (by simp), if_pos rfl]
  change ιL.toAlgebraHom (TwistEnd.val T (ρ.toAlgebraHom a.1) j i) *
      (((T.deg i * k).negOnePow : ℤ) • (ιL.toAlgebraHom (T.f i) * ψ.toAlgebraHom b.1)) =
    ((-1 : ℤˣ) ^ (k * m)) • ((((T.deg j * k).negOnePow : ℤ) • (ιL.toAlgebraHom (T.f j) * ψ.toAlgebraHom b.1)) *
      ιL.toAlgebraHom (TwistEnd.val T (ρ.toAlgebraHom a.1) j i))
  have hcut : T.f j * TwistEnd.val T (ρ.toAlgebraHom a.1) j i = TwistEnd.val T (ρ.toAlgebraHom a.1) j i ∧
      TwistEnd.val T (ρ.toAlgebraHom a.1) j i * T.f i = TwistEnd.val T (ρ.toAlgebraHom a.1) j i :=
    (show TwistEnd.Mat T from ρ.toAlgebraHom a.1).cut j i
  rw [smul_mul_assoc, mul_smul_comm, mul_assoc (ιL.toAlgebraHom (T.f j)),
    hcomm _ k _ (ρ.map_grading m a.1 a.2 j i) b.1 b.2, mul_smul_comm, ← mul_assoc,
    ← mul_assoc (ιL.toAlgebraHom (T.f j)), ← map_mul ιL.toAlgebraHom (T.f j), hcut.1,
    ← map_mul ιL.toAlgebraHom (TwistEnd.val T (ρ.toAlgebraHom a.1) j i), hcut.2,
    Units.smul_def, smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul,
    show (((-1 : ℤˣ) ^ (k * m) : ℤˣ)) = (k * m).negOnePow from rfl,
    ← Int.negOnePow_add, ← Int.negOnePow_add]
  congr 1
  rw [show k * m + T.deg j * k + (m + T.deg i - T.deg j) * k =
      T.deg i * k + (k * m + k * m) by ring,
    Int.negOnePow_add, Int.negOnePow_even (k * m + k * m) ⟨k * m, rfl⟩, mul_one]

/-- Any weighted quiver DGA `D` is `ExtFlat` on the right over `R` (via the path-weight filtration). -/
theorem extFlat_of_isWeighted (A₁ : DifferentialGradedAlgebra.{0, 0} R)
    {n : ℕ} [Q : Quiver.{0} (Fin n)] {wt : ∀ {a b : Fin n}, Q.Hom a b → ℕ}
    (D : QuiverDGData R (n := n)) (hw : IsWeighted R wt D) :
    ExtFlat A₁ (regularModule D.algebra) := by
  intro X hX
  classical
  let P := TauCeti.Quiver.TotalPath (Fin n)
  let B := pathAlgebraBasis R (Fin n)
  let E := dgExtModule X (regularModule D.algebra)
  let wSpan (K : ℕ) : Submodule R E.M :=
    Submodule.span R { z | ∃ (x : X.M) (p : P), p.2.2.addWeight wt < K ∧ z = x ⊗ₜ[R] ofPath p }
  let coord (p : P) : E.M →ₗ[R] X.M :=
    (TensorProduct.rid R X.M).toLinearMap.comp (LinearMap.lTensor X.M (B.coord p))
  have hcoord_tmul : ∀ (p q : P) (x : X.M),
      coord p (x ⊗ₜ[R] ofPath q) = if p = q then x else 0 := fun p q x ↦ by
    change TensorProduct.rid R X.M (LinearMap.lTensor X.M (B.coord p) (x ⊗ₜ[R] ofPath q)) = _
    rw [LinearMap.lTensor_tmul, show ofPath q = B q from (congrFun (coe_pathAlgebraBasis R (Fin n)) q).symm,
      Module.Basis.coord_apply]
    by_cases h : p = q
    · subst h; rw [Module.Basis.repr_self, Finsupp.single_eq_same, TensorProduct.rid_tmul, one_smul, if_pos rfl]
    · rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne h, TensorProduct.tmul_zero, map_zero, if_neg h]
  have hcoord_d_lt : ∀ (K : ℕ) (z : E.M), z ∈ wSpan K → ∀ (p : P), p.2.2.addWeight wt = K →
      coord p (E.d z) = 0 := fun K z hz p hp ↦ by
    have hd_mem : E.d z ∈ wSpan K := by
      refine Submodule.span_induction ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
        (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
        (fun r _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ r ha) hz
      rintro _ ⟨x, q, hq, rfl⟩
      induction x using DirectSum.Decomposition.inductionOn X.grading with
      | zero => rw [TensorProduct.zero_tmul, map_zero]; exact Submodule.zero_mem _
      | add u v hu hv => rw [TensorProduct.add_tmul, map_add]; exact Submodule.add_mem _ hu hv
      | @homogeneous m x =>
        rw [show E.d (x.1 ⊗ₜ[R] ofPath q) =
          X.d x.1 ⊗ₜ[R] ofPath q + (m.negOnePow : ℤ) • (x.1 ⊗ₜ[R] liftDerivation R D.degree D.boundary (ofPath q)) from
          dgExtDifferential_tmul X (regularModule D.algebra) m x (ofPath q)]
        refine Submodule.add_mem _ (Submodule.subset_span ⟨X.d x.1, q, hq, rfl⟩)
          (zsmul_mem ?_ _)
        have hdq := d_ofPath_mem_ltSpan wt hw q.2.2
        refine Submodule.span_induction ?_ (by rw [TensorProduct.tmul_zero]; exact Submodule.zero_mem _)
          (fun _ _ _ _ ha hb ↦ by rw [TensorProduct.tmul_add]; exact Submodule.add_mem _ ha hb)
          (fun r _ _ ha ↦ by rw [TensorProduct.tmul_smul]; exact Submodule.smul_mem _ r ha) hdq
        rintro _ ⟨q', hq', rfl⟩
        change q'.2.2.addWeight wt < q.2.2.addWeight wt at hq'
        exact Submodule.subset_span ⟨x.1, q', by omega, rfl⟩
    refine Submodule.span_induction ?_ (map_zero _) (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
      (fun r _ _ ha ↦ by rw [map_smul, ha, smul_zero]) hd_mem
    rintro _ ⟨x, q, hq, rfl⟩
    rw [hcoord_tmul, if_neg (by rintro rfl; omega)]
  have hmem_coord : ∀ (m : ℤ) (z : E.M), z ∈ E.grading m → ∀ p : P,
      coord p z ∈ X.grading (m - p.2.2.addWeight D.degree) := fun m z hz p ↦ by
    refine Submodule.span_induction ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
      (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
      (fun r _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ r ha) hz
    rintro _ ⟨m₁, m₂, x, y, hx, hy, hm, rfl⟩
    rw [pathAlgebra_eq_sum y, TensorProduct.tmul_sum, map_sum]
    refine Submodule.sum_mem _ fun q hq ↦ ?_
    rw [TensorProduct.tmul_smul, map_smul, hcoord_tmul]
    split_ifs with h
    · subst h
      rw [mem_gradeBy_iff] at hy
      have hd : m₁ = m - p.2.2.addWeight D.degree := by
        have hp' := hy p hq
        change p.2.2.addWeight D.degree = m₂ at hp'
        omega
      exact Submodule.smul_mem _ _ (hd ▸ hx)
    · rw [smul_zero]; exact Submodule.zero_mem _
  have hcoord_supp : ∀ (z : E.M), ∃ s : Finset P,
      z = ∑ p ∈ s, coord p z ⊗ₜ[R] ofPath p := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | add a b ha hb =>
      classical
      obtain ⟨sa, hsa⟩ := ha; obtain ⟨sb, hsb⟩ := hb
      refine ⟨sa ∪ sb, ?_⟩
      simp_rw [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib]
      have ha' : a = ∑ p ∈ sa ∪ sb, coord p a ⊗ₜ[R] ofPath p := by
        conv_lhs => rw [hsa]
        exact Finset.sum_subset Finset.subset_union_left fun p _ hp ↦ by
          rw [hsa, map_sum, Finset.sum_eq_zero fun q hq ↦ by rw [hcoord_tmul, if_neg (by rintro rfl; exact hp hq)],
            TensorProduct.zero_tmul]
      have hb' : b = ∑ p ∈ sa ∪ sb, coord p b ⊗ₜ[R] ofPath p := by
        conv_lhs => rw [hsb]
        exact Finset.sum_subset Finset.subset_union_right fun p _ hp ↦ by
          rw [hsb, map_sum, Finset.sum_eq_zero fun q hq ↦ by rw [hcoord_tmul, if_neg (by rintro rfl; exact hp hq)],
            TensorProduct.zero_tmul]
      rw [← ha', ← hb']
    | tmul x y =>
      classical
      refine ⟨((pathAlgebraBasis R (Fin n)).repr y).support, ?_⟩
      conv_lhs => rw [pathAlgebra_eq_sum y, TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hcp : coord p (x ⊗ₜ[R] y) = ((pathAlgebraBasis R (Fin n)).repr y) p • x := by
        change TensorProduct.rid R X.M (x ⊗ₜ[R] (B.coord p y)) = _
        rw [TensorProduct.rid_tmul, Module.Basis.coord_apply]
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', hcp]
  have hind : ∀ (K : ℕ) (m : ℤ) (z : E.M), z ∈ wSpan K → z ∈ E.grading m → E.d z = 0 →
      ∃ w ∈ E.grading (m - 1), E.d w = z := by
    intro K
    induction K with
    | zero =>
      intro m z hz _ _
      have h0 : z = 0 := by
        have hbot : wSpan 0 = ⊥ := by
          rw [Submodule.span_eq_bot]; rintro _ ⟨_, _, h, _⟩; exact absurd h (Nat.not_lt_zero _)
        rwa [hbot, Submodule.mem_bot] at hz
      exact ⟨0, Submodule.zero_mem _, by rw [map_zero, h0]⟩
    | succ K ih =>
      intro m z hz hzm hdz
      classical
      obtain ⟨s, hs⟩ := hcoord_supp z
      have hle : ∀ p ∈ s, coord p z ≠ 0 → p.2.2.addWeight wt ≤ K := fun p _ hne ↦ by
        by_contra hgt
        apply hne
        refine Submodule.span_induction ?_ (map_zero _)
          (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
          (fun r _ _ ha ↦ by rw [map_smul, ha, smul_zero]) hz
        rintro _ ⟨x, q, hq, rfl⟩
        rw [hcoord_tmul, if_neg (by rintro rfl; omega)]
      let sTop := s.filter (fun p ↦ p.2.2.addWeight wt = K)
      let sLo := s.filter (fun p ↦ p.2.2.addWeight wt ≠ K)
      have hz_split : z = (∑ p ∈ sTop, coord p z ⊗ₜ[R] ofPath p) +
          ∑ p ∈ sLo, coord p z ⊗ₜ[R] ofPath p := by
        conv_lhs => rw [hs]
        exact (Finset.sum_filter_add_sum_filter_not s _ _).symm
      have hLo_mem : (∑ p ∈ sLo, coord p z ⊗ₜ[R] ofPath p) ∈ wSpan K :=
        Submodule.sum_mem _ fun p hp ↦ by
          by_cases h0 : coord p z = 0
          · rw [h0, TensorProduct.zero_tmul]; exact Submodule.zero_mem _
          · simp only [sLo, Finset.mem_filter] at hp
            have := hle p hp.1 h0
            exact Submodule.subset_span ⟨coord p z, p, by omega, rfl⟩
      have htop_d : ∀ p ∈ sTop, X.d (coord p z) = 0 := fun p hp ↦ by
        have hpK : p.2.2.addWeight wt = K := (Finset.mem_filter.mp hp).2
        have hcp : coord p (E.d z) = 0 := by rw [hdz, map_zero]
        rw [hz_split, map_add, map_add, hcoord_d_lt K _ hLo_mem p hpK, add_zero, map_sum, map_sum] at hcp
        rw [Finset.sum_eq_single p _ (fun h ↦ (h hp).elim)] at hcp
        · have hxp := hmem_coord m z hzm p
          rw [show E.d (coord p z ⊗ₜ[R] ofPath p) =
            X.d (coord p z) ⊗ₜ[R] ofPath p + ((m - p.2.2.addWeight D.degree).negOnePow : ℤ) •
              (coord p z ⊗ₜ[R] D.algebra.d (ofPath p)) from
            dgExtDifferential_tmul X (regularModule D.algebra) _ ⟨_, hxp⟩ (ofPath p),
            map_add, map_zsmul, hcoord_tmul, if_pos rfl] at hcp
          have hd0 : coord p (coord p z ⊗ₜ[R] D.algebra.d (ofPath p)) = 0 := by
            refine Submodule.span_induction (p := fun y _ ↦ coord p (coord p z ⊗ₜ[R] y) = 0)
              ?_ (by rw [TensorProduct.tmul_zero, map_zero])
              (fun _ _ _ _ ha hb ↦ by rw [TensorProduct.tmul_add, map_add, ha, hb, add_zero])
              (fun r _ _ ha ↦ by rw [TensorProduct.tmul_smul, map_smul, ha, smul_zero])
              (d_ofPath_mem_ltSpan wt hw p.2.2)
            rintro _ ⟨q', hq', rfl⟩
            change q'.2.2.addWeight wt < p.2.2.addWeight wt at hq'
            rw [hcoord_tmul, if_neg (by rintro rfl; omega)]
          rwa [hd0, smul_zero, add_zero] at hcp
        · intro q hq hqp
          have hqK : q.2.2.addWeight wt = K := (Finset.mem_filter.mp hq).2
          rw [show E.d (coord q z ⊗ₜ[R] ofPath q) =
            X.d (coord q z) ⊗ₜ[R] ofPath q + ((m - q.2.2.addWeight D.degree).negOnePow : ℤ) •
              (coord q z ⊗ₜ[R] D.algebra.d (ofPath q)) from
            dgExtDifferential_tmul X (regularModule D.algebra) _ ⟨_, hmem_coord m z hzm q⟩ (ofPath q),
            map_add, map_zsmul, hcoord_tmul, if_neg hqp.symm, zero_add]
          have hd0 : coord p (coord q z ⊗ₜ[R] D.algebra.d (ofPath q)) = 0 := by
            refine Submodule.span_induction (p := fun y _ ↦ coord p (coord q z ⊗ₜ[R] y) = 0)
              ?_ (by rw [TensorProduct.tmul_zero, map_zero])
              (fun _ _ _ _ ha hb ↦ by rw [TensorProduct.tmul_add, map_add, ha, hb, add_zero])
              (fun r _ _ ha ↦ by rw [TensorProduct.tmul_smul, map_smul, ha, smul_zero])
              (d_ofPath_mem_ltSpan wt hw q.2.2)
            rintro _ ⟨q', hq', rfl⟩
            change q'.2.2.addWeight wt < q.2.2.addWeight wt at hq'
            rw [hcoord_tmul, if_neg (by rintro rfl; omega)]
          rw [hd0, smul_zero]
      have hex : ∀ p : P, ∃ y : X.M, y ∈ X.grading (m - p.2.2.addWeight D.degree - 1) ∧
          (p ∈ sTop → X.d y = coord p z) := fun p ↦ by
        by_cases hp : p ∈ sTop
        · obtain ⟨y, hy, hdy⟩ := exists_d_eq_of_isZero_homology X _ ((hX _).isZero_homology)
            (coord p z) (hmem_coord m z hzm p) (htop_d p hp)
          exact ⟨y, hy, fun _ ↦ hdy⟩
        · exact ⟨0, Submodule.zero_mem _, fun h ↦ (hp h).elim⟩
      choose y hy hdy using hex
      let w₀ : E.M := ∑ p ∈ sTop, y p ⊗ₜ[R] ofPath p
      have hw₀_mem : w₀ ∈ E.grading (m - 1) := Submodule.sum_mem _ fun p _ ↦ by
        have hm := dgExtTmul_mem X (regularModule D.algebra) (hy p)
          (ofPath_mem_gradeBy (k := R) (Q := Fin n) D.degree p)
        have hd : m - p.2.2.addWeight D.degree - 1 + p.2.2.addWeight D.degree = m - 1 := by ring
        exact hd ▸ hm
      have hdiff_mem : z - E.d w₀ ∈ wSpan K := by
        rw [hz_split]
        have hdw₀ : E.d w₀ = (∑ p ∈ sTop, coord p z ⊗ₜ[R] ofPath p) +
            ∑ p ∈ sTop, ((m - p.2.2.addWeight D.degree - 1).negOnePow : ℤ) •
              (y p ⊗ₜ[R] D.algebra.d (ofPath p)) := by
          dsimp only [w₀]; rw [map_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          rw [show E.d (y p ⊗ₜ[R] ofPath p) =
            X.d (y p) ⊗ₜ[R] ofPath p + ((m - p.2.2.addWeight D.degree - 1).negOnePow : ℤ) •
              (y p ⊗ₜ[R] D.algebra.d (ofPath p)) from
            dgExtDifferential_tmul X (regularModule D.algebra) _ ⟨_, hy p⟩ (ofPath p), hdy p hp]
        rw [hdw₀, add_sub_add_left_eq_sub]
        refine Submodule.sub_mem _ hLo_mem (Submodule.sum_mem _ fun p hp ↦
          zsmul_mem ?_ _)
        have hpK : p.2.2.addWeight wt = K := (Finset.mem_filter.mp hp).2
        refine Submodule.span_induction (p := fun v _ ↦ y p ⊗ₜ[R] v ∈ wSpan K)
          ?_ (by rw [TensorProduct.tmul_zero]; exact Submodule.zero_mem _)
          (fun _ _ _ _ ha hb ↦ by rw [TensorProduct.tmul_add]; exact Submodule.add_mem _ ha hb)
          (fun r _ _ ha ↦ by rw [TensorProduct.tmul_smul]; exact Submodule.smul_mem _ r ha)
          (d_ofPath_mem_ltSpan wt hw p.2.2)
        rintro _ ⟨q', hq', rfl⟩
        change q'.2.2.addWeight wt < p.2.2.addWeight wt at hq'
        exact Submodule.subset_span ⟨y p, q', by omega, rfl⟩
      have hdiff_gr : z - E.d w₀ ∈ E.grading m :=
        Submodule.sub_mem _ hzm (by simpa [sub_add_cancel] using E.d_mem (m - 1) w₀ hw₀_mem)
      have hdiff_d : E.d (z - E.d w₀) = 0 := by
        rw [map_sub, hdz, show E.d (E.d w₀) = 0 from LinearMap.congr_fun E.d_comp_d w₀, sub_self]
      obtain ⟨w₁, hw₁_mem, hdw₁⟩ := ih m (z - E.d w₀) hdiff_mem hdiff_gr hdiff_d
      exact ⟨w₀ + w₁, Submodule.add_mem _ hw₀_mem hw₁_mem, by rw [map_add, hdw₁, add_sub_cancel]⟩
  have hexK : ∀ z : E.M, ∃ K, z ∈ wSpan K := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | add a b ha hb =>
      obtain ⟨Ka, hKa⟩ := ha; obtain ⟨Kb, hKb⟩ := hb
      refine ⟨max Ka Kb, Submodule.add_mem _
        (Submodule.span_mono (fun _ h ↦ by rcases h with ⟨x, p, hp, rfl⟩; exact ⟨x, p, lt_of_lt_of_le hp (le_max_left _ _), rfl⟩) hKa)
        (Submodule.span_mono (fun _ h ↦ by rcases h with ⟨x, p, hp, rfl⟩; exact ⟨x, p, lt_of_lt_of_le hp (le_max_right _ _), rfl⟩) hKb)⟩
    | tmul x y =>
      let Ky := ((pathAlgebraBasis R (Fin n)).repr y).support.sup (fun p : P ↦ p.2.2.addWeight wt + 1)
      refine ⟨Ky, ?_⟩
      have hy := pathAlgebra_eq_sum y
      refine hy.symm ▸ ?_
      rw [TensorProduct.tmul_sum]
      refine Submodule.sum_mem _ fun p hp ↦ ?_
      rw [TensorProduct.tmul_smul]
      have hlt : p.2.2.addWeight wt < Ky :=
        lt_of_lt_of_le (Nat.lt_succ_self _)
          (Finset.le_sup (f := fun q : P ↦ q.2.2.addWeight wt + 1) hp)
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, p, hlt, rfl⟩)
  refine (FiniteDirectedDGA.acyclic_iff_exists_d_eq E).mpr fun m z hzm hdz ↦ ?_
  obtain ⟨K, hK⟩ := hexK z
  simpa [add_sub_cancel_right] using hind K (m + 1) z hK hzm hdz

end DiagAndFlat

/-! ## Section 3: Coefficient-extension equivalence `D(U₁ ⊗ D₂₀) ≃ D(V₁ ⊗ D₂₀)` -/

section CoeffExtension

variable (R : Type) [CommRing R] {n₂ : ℕ} [Q₂ : Quiver.{0} (Fin n₂)]
  (D₂₀ : QuiverDGData R (n := n₂))

/-- First-coordinate successor twisted complex over `p1LocU R true ⊗ D₂₀.algebra`. -/
abbrev tensorLeftData :
    TwistCol.Data (tensorProduct (p1LocU R true) D₂₀.algebra) SuccIdx :=
  TwistCol.push (tensorInclLeft (p1LocU R true) D₂₀.algebra) (p1SuccDataU R true)

lemma tensorLeftData_wt (j i : SuccIdx) (h : (tensorLeftData R D₂₀).δ j i ≠ 0) :
    j.wt < i.wt :=
  p1SuccDataU_wt R true j i fun h0 ↦ h (by
    change (tensorInclLeft (p1LocU R true) D₂₀.algebra).toAlgebraHom ((p1SuccDataU R true).δ j i) = 0
    rw [h0, map_zero])

lemma tensorInclRight_mul_left_comm' {A B : DifferentialGradedAlgebra.{0, 0} R}
    {m k : ℤ} {a : A.A} (ha : a ∈ A.grading m) {b : B.A} (hb : b ∈ B.grading k) :
    (tensorInclRight A B).toAlgebraHom b * (tensorInclLeft A B).toAlgebraHom a =
      ((m * k).negOnePow : ℤ) • ((tensorInclLeft A B).toAlgebraHom a * (tensorInclRight A B).toAlgebraHom b) := by
  have h := anticommutesAlong_tensorIncl A B m k ⟨a, ha⟩ ⟨b, hb⟩
  have h1 := congrArg (((m * k).negOnePow : ℤ) • ·) h
  dsimp only at h1
  rw [Units.smul_def, smul_smul, show (((-1 : ℤˣ) ^ (k * m) : ℤˣ) : ℤ) = ((m * k).negOnePow : ℤ) from by
    rw [mul_comm k m]; rfl, negOnePow_sq', one_zsmul] at h1
  exact h1.symm

lemma tensorLeft_hcf (b : D₂₀.algebra.A) (i : SuccIdx) :
    (tensorInclRight (p1LocU R true) D₂₀.algebra).toAlgebraHom b * (tensorLeftData R D₂₀).f i =
      (tensorLeftData R D₂₀).f i * (tensorInclRight (p1LocU R true) D₂₀.algebra).toAlgebraHom b := by
  induction b using DirectSum.Decomposition.inductionOn D₂₀.algebra.grading with
  | zero => rw [map_zero, zero_mul, mul_zero]
  | add x y hx hy => rw [map_add, add_mul, mul_add, hx, hy]
  | @homogeneous m b =>
    have h := tensorInclRight_mul_left_comm' R ((p1SuccDataU R true).f_mem i) b.2
    rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul] at h
    exact h

lemma tensorLeft_hcd (m : ℤ) (b : D₂₀.algebra.A) (hb : b ∈ D₂₀.algebra.grading m) (j i : SuccIdx) :
    (tensorInclRight (p1LocU R true) D₂₀.algebra).toAlgebraHom b * (tensorLeftData R D₂₀).δ j i =
      ((((tensorLeftData R D₂₀).deg i - (tensorLeftData R D₂₀).deg j + 1) * m).negOnePow : ℤ) •
        ((tensorLeftData R D₂₀).δ j i * (tensorInclRight (p1LocU R true) D₂₀.algebra).toAlgebraHom b) :=
  tensorInclRight_mul_left_comm' R ((p1SuccDataU R true).δ_mem j i) hb

/-- DG algebra homomorphism `p1LocV R true ⊗ D₂₀ → TwistEnd.dga (tensorLeftData R D₂₀)`. -/
def tensorLeftHom :
    (tensorProduct (p1LocV R true) D₂₀.algebra).Hom (TwistEnd.dga (tensorLeftData R D₂₀)) :=
  DifferentialGradedAlgebra.tensorLift (pushHom_twistEndDiagHom_anticommutes
    (p1SuccDataU R true) (tensorInclLeft (p1LocU R true) D₂₀.algebra) (p1SuccHom R true)
    (tensorInclRight (p1LocU R true) D₂₀.algebra) (tensorLeft_hcf R D₂₀) (tensorLeft_hcd R D₂₀)
    (fun _ _ _ ha _ hb ↦ tensorInclRight_mul_left_comm' R ha hb))

private lemma tensorLeftHom_tmul (a : (p1LocV R true).A) (b : D₂₀.algebra.A) :
    (tensorLeftHom R D₂₀).toAlgebraHom
        (GradedTensorProduct.of R (p1LocV R true).grading D₂₀.algebra.grading (a ⊗ₜ[R] b)) =
      (TwistEnd.pushHom (tensorInclLeft (p1LocU R true) D₂₀.algebra) (p1SuccDataU R true)).toAlgebraHom
          ((p1SuccHom R true).toAlgebraHom a) *
        (twistEndDiagHom (tensorLeftData R D₂₀) (tensorInclRight (p1LocU R true) D₂₀.algebra)
          (tensorLeft_hcf R D₂₀) (tensorLeft_hcd R D₂₀)).toAlgebraHom b := by
  rw [tensorLeftHom, tensorLift_toAlgebraHom]
  exact tensorLiftAlgebraHom_tmul _ a b

/-- The `(p1LocV R true ⊗ D₂₀, p1LocU R true ⊗ D₂₀)`-bimodule extending `p1SuccBim R true`. -/
def tensorLeftBim :
    Bimodule (tensorProduct (p1LocV R true) D₂₀.algebra)
      (tensorProduct (p1LocU R true) D₂₀.algebra) :=
  TwistEnd.bimodule (tensorLeftData R D₂₀) (tensorLeftHom R D₂₀)

/-- Strict isomorphism of right DG `(V₁ ⊗ D₂₀)`-modules:
`TwistEnd.dga (p1SuccDataU R true) ⊠ D₂₀ ≅ TwistEnd.dga (tensorLeftData R D₂₀)`. -/
def twistEndTensorIso :
    dgExtModule (restrictScalars (p1SuccHom R true) (regularModule (TwistEnd.dga (p1SuccDataU R true))))
        (regularModule D₂₀.algebra) ≅
      restrictScalars (tensorLeftHom R D₂₀) (regularModule (TwistEnd.dga (tensorLeftData R D₂₀))) := by
  let U₁ := p1LocU R true
  let T := p1SuccDataU R true
  let TA := tensorLeftData R D₂₀
  let E := TwistEnd.dga T
  let EA := TwistEnd.dga TA
  let L := dgExtModule (restrictScalars (p1SuccHom R true) (regularModule E)) (regularModule D₂₀.algebra)
  let M := restrictScalars (tensorLeftHom R D₂₀) (regularModule EA)
  let iL := TwistEnd.pushHom (tensorInclLeft U₁ D₂₀.algebra) T
  let iR := twistEndDiagHom TA (tensorInclRight U₁ D₂₀.algebra) (tensorLeft_hcf R D₂₀) (tensorLeft_hcd R D₂₀)
  let fwdBil : E.A →ₗ[R] D₂₀.algebra.A →ₗ[R] EA.A :=
    { toFun := fun X ↦
        { toFun := fun b ↦ iL.toAlgebraHom X * iR.toAlgebraHom b
          map_add' := fun b₁ b₂ ↦ by rw [map_add, mul_add]
          map_smul' := fun r b ↦ by rw [map_smul, mul_smul_comm]; rfl }
      map_add' := fun X₁ X₂ ↦ LinearMap.ext fun b ↦
        (congrArg (· * iR.toAlgebraHom b) (map_add iL.toAlgebraHom X₁ X₂)).trans (add_mul _ _ _)
      map_smul' := fun r X ↦ LinearMap.ext fun b ↦
        (congrArg (· * iR.toAlgebraHom b) (map_smul iL.toAlgebraHom r X)).trans (smul_mul_assoc _ _ _) }
  let fwd : E.A ⊗[R] D₂₀.algebra.A →ₗ[R] EA.A := TensorProduct.lift fwdBil
  let ofU : U₁.A ⊗[R] D₂₀.algebra.A ≃ₗ[R] (U₁.tensorProduct D₂₀.algebra).A :=
    GradedTensorProduct.of R U₁.grading D₂₀.algebra.grading
  let sgnU (i : SuccIdx) : U₁.A ⊗[R] D₂₀.algebra.A →ₗ[R] U₁.A ⊗[R] D₂₀.algebra.A :=
    LinearMap.lTensor U₁.A (koszulPower (regularModule D₂₀.algebra) (T.deg i))
  let singleLM (j i : SuccIdx) : U₁.A →ₗ[R] E.A :=
    { toFun := fun u ↦ TwistEnd.single T j i u
      map_add' := fun a b ↦ TwistEnd.ext T fun r c ↦ by
        change (if r = j ∧ c = i then T.f j * (a + b) * T.f i else 0) =
          (if r = j ∧ c = i then T.f j * a * T.f i else 0) +
            (if r = j ∧ c = i then T.f j * b * T.f i else 0)
        split_ifs <;> simp [mul_add, add_mul]
      map_smul' := fun r a ↦ TwistEnd.ext T fun s c ↦ by
        change (if s = j ∧ c = i then T.f j * (r • a) * T.f i else 0) =
          r • (if s = j ∧ c = i then T.f j * a * T.f i else 0)
        split_ifs <;> simp [mul_smul_comm, smul_mul_assoc] }
  let invEntry (j i : SuccIdx) : EA.A →ₗ[R] E.A ⊗[R] D₂₀.algebra.A :=
    (TensorProduct.map (singleLM j i)
        (koszulPower (regularModule D₂₀.algebra) (T.deg i))).comp
      (ofU.symm.toLinearMap.comp
        ({ toFun := fun Z : EA.A ↦ TwistEnd.val TA Z j i
           map_add' := fun _ _ ↦ rfl
           map_smul' := fun _ _ ↦ rfl } : EA.A →ₗ[R] (tensorProduct U₁ D₂₀.algebra).A))
  let inv : EA.A →ₗ[R] E.A ⊗[R] D₂₀.algebra.A := ∑ j : SuccIdx, ∑ i : SuccIdx, invEntry j i
  have hfwd_val : ∀ (X : E.A) {k : ℤ} {b : D₂₀.algebra.A} (hb : b ∈ D₂₀.algebra.grading k) (j i : SuccIdx),
      TwistEnd.val TA (fwd (X ⊗ₜ[R] b)) j i =
        ((T.deg i * k).negOnePow : ℤ) •
          GradedTensorProduct.of R U₁.grading D₂₀.algebra.grading (TwistEnd.val T X j i ⊗ₜ[R] b) := by
    intro X k b hb j i
    change ∑ l, TwistEnd.val TA (iL.toAlgebraHom X) j l * TwistEnd.val TA (iR.toAlgebraHom b) l i = _
    have hdiag : ∀ l, TwistEnd.val TA (iR.toAlgebraHom b) l i =
        if l = i then ((T.deg i * k).negOnePow : ℤ) • ((tensorInclLeft U₁ D₂₀.algebra).toAlgebraHom (T.f i) *
          (tensorInclRight U₁ D₂₀.algebra).toAlgebraHom b) else 0 := fun l ↦
      twistEndDiagHom_apply_homog TA (tensorInclRight U₁ D₂₀.algebra)
        (tensorLeft_hcf R D₂₀) (tensorLeft_hcd R D₂₀) hb l i
    simp_rw [hdiag]
    rw [Finset.sum_eq_single i (fun l _ hl ↦ by rw [if_neg hl, mul_zero]) (by simp), if_pos rfl]
    change (tensorInclLeft U₁ D₂₀.algebra).toAlgebraHom (TwistEnd.val T X j i) *
      (((T.deg i * k).negOnePow : ℤ) • ((tensorInclLeft U₁ D₂₀.algebra).toAlgebraHom (T.f i) *
        (tensorInclRight U₁ D₂₀.algebra).toAlgebraHom b)) = _
    rw [mul_smul_comm, ← mul_assoc, ← map_mul, (X.cut j i).2]
    congr 1
    change GradedTensorProduct.includeLeft U₁.grading D₂₀.algebra.grading (TwistEnd.val T X j i) *
      GradedTensorProduct.includeRight U₁.grading D₂₀.algebra.grading b = _
    rw [GradedTensorProduct.includeLeft_apply, GradedTensorProduct.includeRight_apply]
    exact (GradedTensorProduct.tmul_zero_coe_mul_coe_tmul U₁.grading D₂₀.algebra.grading _
      ⟨1, SetLike.one_mem_graded _⟩ ⟨1, SetLike.one_mem_graded _⟩ b).trans (by rw [mul_one, one_mul])
  have hbij : Function.Bijective fwd := by
    refine Function.bijective_iff_has_inverse.mpr ⟨inv, ?_, ?_⟩
    · intro z
      induction z using TensorProduct.inductionOn with
      | add a b ha hb => rw [map_add, map_add, ha, hb]
      | tmul X b =>
        induction b using DirectSum.Decomposition.inductionOn D₂₀.algebra.grading with
        | zero => simp
        | add u v hu hv => rw [TensorProduct.tmul_add, map_add, map_add, hu, hv]
        | @homogeneous k b =>
          dsimp only [inv]; simp only [LinearMap.sum_apply, invEntry, LinearMap.comp_apply,
            LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.coe_coe]
          have hterm : ∀ j i : SuccIdx,
              (TensorProduct.map (singleLM j i) (koszulPower (regularModule D₂₀.algebra) (T.deg i)))
                ((GradedTensorProduct.of R U₁.grading D₂₀.algebra.grading).symm
                  (TwistEnd.val TA (fwd (X ⊗ₜ[R] b.1)) j i)) =
                TwistEnd.single T j i (TwistEnd.val T X j i) ⊗ₜ[R] b.1 := fun j i ↦ by
            rw [hfwd_val X b.2 j i, map_zsmul, LinearEquiv.symm_apply_apply, map_zsmul,
              TensorProduct.map_tmul]
            change ((T.deg i * k).negOnePow : ℤ) •
              (TwistEnd.single T j i (TwistEnd.val T X j i) ⊗ₜ[R]
                koszulPower (regularModule D₂₀.algebra) (T.deg i) b.1) = _
            rw [koszulPower_apply_coe (regularModule D₂₀.algebra) _ k b,
              ← Int.cast_smul_eq_zsmul R, ← Int.cast_smul_eq_zsmul R,
              TensorProduct.tmul_smul, smul_smul, ← Int.cast_mul, negOnePow_sq',
              Int.cast_one, one_smul]
          change ∑ j : SuccIdx, ∑ i : SuccIdx,
              (TensorProduct.map (singleLM j i) (koszulPower (regularModule D₂₀.algebra) (T.deg i)))
                ((GradedTensorProduct.of R U₁.grading D₂₀.algebra.grading).symm
                  (TwistEnd.val TA (fwd (X ⊗ₜ[R] b.1)) j i)) = X ⊗ₜ[R] b.1
          have hsum : ∀ (f : SuccIdx → E.A),
              ∑ i : SuccIdx, (f i ⊗ₜ[R] b.1) = (∑ i : SuccIdx, f i) ⊗ₜ[R] b.1 := fun f ↦
            (TensorProduct.sum_tmul Finset.univ f b.1).symm
          simp_rw [hterm]
          rw [Finset.sum_congr rfl fun j _ ↦ hsum (fun i ↦ TwistEnd.single T j i (TwistEnd.val T X j i)),
            hsum]
          congr 1; refine TwistEnd.ext T fun j i ↦ ?_
          rw [TwistEnd.val_sum, Finset.sum_eq_single j (fun r _ hr ↦ by
            rw [TwistEnd.val_sum]; exact Finset.sum_eq_zero fun c _ ↦ by
              change (if j = r ∧ i = c then _ else 0) = 0; rw [if_neg (by intro ⟨h1, _⟩; exact hr h1.symm)]) (by simp),
            TwistEnd.val_sum, Finset.sum_eq_single i (fun c _ hc ↦ by
              change (if j = j ∧ i = c then _ else 0) = 0; rw [if_neg (by intro ⟨_, h2⟩; exact hc h2.symm)]) (by simp)]
          change (if j = j ∧ i = i then T.f j * TwistEnd.val T X j i * T.f i else 0) = _
          rw [if_pos ⟨rfl, rfl⟩, (X.cut j i).1, (X.cut j i).2]
    · intro Z
      refine TwistEnd.ext TA fun j i ↦ ?_
      dsimp only [inv]; simp only [LinearMap.sum_apply, map_sum, TwistEnd.val_sum]
      have hent : ∀ (r c : SuccIdx) (s : U₁.A ⊗[R] D₂₀.algebra.A),
          TwistEnd.val TA (fwd (TensorProduct.map (singleLM r c)
            (koszulPower (regularModule D₂₀.algebra) (T.deg c)) s)) j i =
          if r = j ∧ c = i then
            (tensorInclLeft U₁ D₂₀.algebra).toAlgebraHom (T.f j) * ofU s *
              (tensorInclLeft U₁ D₂₀.algebra).toAlgebraHom (T.f i)
          else 0 := fun r c s ↦ by
        induction s using TensorProduct.inductionOn with
        | add a b ha hb =>
          rw [map_add, map_add, TwistEnd.val_add, ha, hb]
          split_ifs <;> simp [mul_add, add_mul]
        | tmul u b =>
          induction b using DirectSum.Decomposition.inductionOn D₂₀.algebra.grading with
          | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero]; change 0 = _; split_ifs <;> simp
          | add v₁ v₂ h₁ h₂ =>
            rw [TensorProduct.tmul_add, map_add, map_add, TwistEnd.val_add, h₁, h₂]
            split_ifs <;> simp [mul_add, add_mul]
          | @homogeneous k b =>
            rw [TensorProduct.map_tmul]
            change TwistEnd.val TA (fwd (TwistEnd.single T r c u ⊗ₜ[R]
              koszulPower (regularModule D₂₀.algebra) (T.deg c) b.1)) j i = _
            have hkp : koszulPower (regularModule D₂₀.algebra) (T.deg c) b.1 =
                ((T.deg c * k).negOnePow : ℤ) • b.1 :=
              koszulPower_apply_coe (regularModule D₂₀.algebra) _ k b
            rw [hkp, ← Int.cast_smul_eq_zsmul R, TensorProduct.tmul_smul, map_smul,
              TwistEnd.val_smul, Int.cast_smul_eq_zsmul, hfwd_val _ b.2 j i, smul_smul]
            change ((T.deg c * k).negOnePow * (T.deg i * k).negOnePow : ℤ) •
              ofU ((if j = r ∧ i = c then T.f r * u * T.f c else 0) ⊗ₜ[R] b.1) = _
            split_ifs with h1 h2 h2
            · rcases h1 with ⟨rfl, rfl⟩
              have hofU : ∀ w : U₁.A, ofU (w ⊗ₜ[R] b.1) =
                  (tensorInclLeft U₁ D₂₀.algebra).toAlgebraHom w *
                    (tensorInclRight U₁ D₂₀.algebra).toAlgebraHom b.1 := fun w ↦ by
                change _ = GradedTensorProduct.includeLeft U₁.grading D₂₀.algebra.grading w *
                  GradedTensorProduct.includeRight U₁.grading D₂₀.algebra.grading b.1
                rw [GradedTensorProduct.includeLeft_apply, GradedTensorProduct.includeRight_apply]
                exact ((GradedTensorProduct.tmul_zero_coe_mul_coe_tmul U₁.grading D₂₀.algebra.grading w
                  ⟨1, SetLike.one_mem_graded _⟩ ⟨1, SetLike.one_mem_graded _⟩ b.1).trans
                  (by rw [mul_one, one_mul]; rfl)).symm
              rw [negOnePow_sq', one_zsmul, hofU, hofU, map_mul, map_mul]
              have hcf' : (tensorInclRight U₁ D₂₀.algebra).toAlgebraHom b.1 *
                  (tensorInclLeft U₁ D₂₀.algebra).toAlgebraHom (T.f i) =
                  (tensorInclLeft U₁ D₂₀.algebra).toAlgebraHom (T.f i) *
                    (tensorInclRight U₁ D₂₀.algebra).toAlgebraHom b.1 :=
                tensorLeft_hcf R D₂₀ b.1 i
              simp only [mul_assoc, hcf']
            · exact (h2 ⟨h1.1.symm, h1.2.symm⟩).elim
            · exact (h1 ⟨h2.1.symm, h2.2.symm⟩).elim
            · rw [TensorProduct.zero_tmul, map_zero, smul_zero]
      have hent' : ∀ r c : SuccIdx,
          TwistEnd.val TA (fwd (invEntry r c Z)) j i =
            if r = j ∧ c = i then TwistEnd.val TA Z j i else 0 := fun r c ↦ by
        have h := hent r c (ofU.symm (TwistEnd.val TA Z r c))
        rw [ofU.apply_symm_apply] at h
        refine h.trans ?_
        split_ifs with hr
        · rcases hr with ⟨rfl, rfl⟩
          have hc := Z.cut r c
          change (tensorInclLeft U₁ D₂₀.algebra).toAlgebraHom (T.f r) * TwistEnd.val TA Z r c =
            TwistEnd.val TA Z r c ∧
            TwistEnd.val TA Z r c * (tensorInclLeft U₁ D₂₀.algebra).toAlgebraHom (T.f c) =
            TwistEnd.val TA Z r c at hc
          rw [hc.1, hc.2]
        · rfl
      have hstep : TwistEnd.val TA (∑ r : SuccIdx, ∑ c : SuccIdx, fwd (invEntry r c Z)) j i =
          ∑ r : SuccIdx, ∑ c : SuccIdx, TwistEnd.val TA (fwd (invEntry r c Z)) j i := by
        rw [TwistEnd.val_sum]
        exact Finset.sum_congr rfl fun r _ ↦ TwistEnd.val_sum TA _ _ j i
      exact hstep.trans ((Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ hent' r c).trans
        ((Finset.sum_eq_single j (fun r _ hr ↦ Finset.sum_eq_zero fun c _ ↦
          if_neg (fun ⟨h1, _⟩ ↦ hr h1)) (by simp)).trans
        ((Finset.sum_eq_single i (fun c _ hc ↦
          if_neg (fun ⟨_, h2⟩ ↦ hc h2)) (by simp)).trans (if_pos ⟨rfl, rfl⟩))))
  have hfwd_d : ∀ z : L.M, fwd (L.d z) = M.d (fwd z) := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
    | tmul X b =>
      induction X using DirectSum.Decomposition.inductionOn E.grading with
      | zero => simp
      | add u v hu hv => rw [TensorProduct.add_tmul, map_add, map_add, map_add, map_add, hu, hv]
      | @homogeneous m X =>
        change fwd (dgExtDifferential (restrictScalars (p1SuccHom R true) (regularModule E))
            (regularModule D₂₀.algebra) (X.1 ⊗ₜ[R] b)) =
          EA.d (iL.toAlgebraHom X.1 * iR.toAlgebraHom b)
        rw [dgExtDifferential_tmul (restrictScalars (p1SuccHom R true) (regularModule E))
            (regularModule D₂₀.algebra) m X b, map_add, map_zsmul,
          DGA.leibniz_left EA (iL.map_grading m X.1 X.2)]
        change iL.toAlgebraHom (E.d X.1) * iR.toAlgebraHom b +
            (m.negOnePow : ℤ) • (iL.toAlgebraHom X.1 * iR.toAlgebraHom (D₂₀.algebra.d b)) = _
        rw [iL.map_d, iR.map_d]
  refine dgModIsoOfBijective
    ({ toFun := fwd
       map_grading := fun p z hz ↦ by
         refine Submodule.span_induction ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
           (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
           (fun r _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ r ha) hz
         rintro _ ⟨m, k, X, b, hX, hb, hp, rfl⟩
         rw [← hp]
         exact SetLike.mul_mem_graded (iL.map_grading m X hX) (iR.map_grading k b hb)
       map_d := LinearMap.ext hfwd_d
       map_smul := fun z c ↦ by
         have htmul_c : ∀ (r : ℤ) (a : (p1LocV R true).grading r) (b : D₂₀.algebra.A),
             fwd (L.rmodule.smul (op (GradedTensorProduct.of R (p1LocV R true).grading D₂₀.algebra.grading
                 (a.1 ⊗ₜ[R] b))) z) =
               (fwd z : EA.A) * (tensorLeftHom R D₂₀).toAlgebraHom
                 (GradedTensorProduct.of R (p1LocV R true).grading D₂₀.algebra.grading (a.1 ⊗ₜ[R] b)) := by
           intro r a b
           have htl : (tensorLeftHom R D₂₀).toAlgebraHom
                 (GradedTensorProduct.of R (p1LocV R true).grading D₂₀.algebra.grading (a.1 ⊗ₜ[R] b)) =
               iL.toAlgebraHom ((p1SuccHom R true).toAlgebraHom a.1) * iR.toAlgebraHom b := by
             rw [tensorLeftHom, tensorLift_toAlgebraHom]
             exact tensorLiftAlgebraHom_tmul _ a.1 b
           rw [htl]
           induction z using TensorProduct.inductionOn with
           | add u v hu hv =>
             have h1 : L.rmodule.smul (op (GradedTensorProduct.of R (p1LocV R true).grading
                 D₂₀.algebra.grading (a.1 ⊗ₜ[R] b))) (u + v) =
               L.rmodule.smul (op (GradedTensorProduct.of R (p1LocV R true).grading D₂₀.algebra.grading (a.1 ⊗ₜ[R] b))) u + L.rmodule.smul (op (GradedTensorProduct.of R (p1LocV R true).grading D₂₀.algebra.grading (a.1 ⊗ₜ[R] b))) v :=
               L.rmodule.smul_add _ u v
             rw [h1, map_add, map_add, add_mul, hu, hv]
           | tmul X d =>
             induction d using DirectSum.Decomposition.inductionOn D₂₀.algebra.grading with
             | zero =>
               rw [TensorProduct.tmul_zero, map_zero, zero_mul]
               have h0 : L.rmodule.smul (op (GradedTensorProduct.of R (p1LocV R true).grading
                   D₂₀.algebra.grading (a.1 ⊗ₜ[R] b))) 0 = 0 := by
                 exact L.rmodule.smul_zero _
               rw [h0, map_zero]
             | add d₁ d₂ h₁ h₂ =>
               rw [TensorProduct.tmul_add]
               have ha : L.rmodule.smul (op (GradedTensorProduct.of R (p1LocV R true).grading
                   D₂₀.algebra.grading (a.1 ⊗ₜ[R] b))) (X ⊗ₜ[R] d₁ + X ⊗ₜ[R] d₂) =
                 L.rmodule.smul (op (GradedTensorProduct.of R (p1LocV R true).grading D₂₀.algebra.grading (a.1 ⊗ₜ[R] b))) (X ⊗ₜ[R] d₁) + L.rmodule.smul (op (GradedTensorProduct.of R (p1LocV R true).grading D₂₀.algebra.grading (a.1 ⊗ₜ[R] b))) (X ⊗ₜ[R] d₂) := by
                 exact L.rmodule.smul_add _ _ _
               rw [ha, map_add, map_add, add_mul, h₁, h₂]
             | @homogeneous k d =>
               refine (congrArg fwd (dgExtModule_smul_tmul (restrictScalars (p1SuccHom R true) (regularModule E)) (regularModule D₂₀.algebra) a b X ⟨d.1, d.2⟩)).trans ?_
               rw [map_zsmul]
               let X' : E.A := X
               change ((r * k).negOnePow : ℤ) • (iL.toAlgebraHom (X' * (p1SuccHom R true).toAlgebraHom a.1) *
                   iR.toAlgebraHom (d.1 * b)) =
                 (iL.toAlgebraHom X' * iR.toAlgebraHom d.1) *
                   (iL.toAlgebraHom ((p1SuccHom R true).toAlgebraHom a.1) * iR.toAlgebraHom b)
               have hanti := pushHom_twistEndDiagHom_anticommutes T (tensorInclLeft U₁ D₂₀.algebra)
                 (p1SuccHom R true) (tensorInclRight U₁ D₂₀.algebra) (tensorLeft_hcf R D₂₀) (tensorLeft_hcd R D₂₀)
                 (fun _ _ _ hx₁ _ hy₁ ↦ tensorInclRight_mul_left_comm' R hx₁ hy₁)
                 r k a d
               have hanti' : iR.toAlgebraHom d.1 * iL.toAlgebraHom ((p1SuccHom R true).toAlgebraHom a.1) =
                   ((r * k).negOnePow : ℤ) • (iL.toAlgebraHom ((p1SuccHom R true).toAlgebraHom a.1) *
                     iR.toAlgebraHom d.1) := by
                 have h1 := congrArg (((r * k).negOnePow : ℤ) • ·) hanti
                 dsimp only at h1
                 rw [Units.smul_def, smul_smul, show (((-1 : ℤˣ) ^ (k * r) : ℤˣ) : ℤ) = ((r * k).negOnePow : ℤ) from by
                   rw [mul_comm k r]; rfl, negOnePow_sq', one_zsmul] at h1
                 exact h1.symm
               rw [map_mul, map_mul, mul_assoc (iL.toAlgebraHom X'), mul_assoc (iL.toAlgebraHom X'),
                 ← mul_assoc (iR.toAlgebraHom d.1),
                 hanti', smul_mul_assoc, mul_smul_comm, mul_assoc]
         refine tensorProduct_induction (p1LocV R true) D₂₀.algebra
           (P := fun c ↦ fwd (L.rmodule.smul (op c) z) = fwd z * (tensorLeftHom R D₂₀).toAlgebraHom c)
           (by
             have h0 : L.rmodule.smul (op (0 : (tensorProduct (p1LocV R true) D₂₀.algebra).A)) z = 0 := by
               rw [MulOpposite.op_zero]; exact L.rmodule.zero_smul z
             rw [h0, map_zero, map_zero, mul_zero])
           (fun u v hu hv ↦ by
             have ha : L.rmodule.smul (op (u + v)) z = L.rmodule.smul (op u) z + L.rmodule.smul (op v) z := by
               rw [MulOpposite.op_add]; exact L.rmodule.add_smul _ _ z
             rw [ha, map_add, map_add, mul_add, hu, hv])
           (fun r _ a b ↦ htmul_c r a b.1) c } : L ⟶ M) hbij

/-- **Coefficient-extension equivalence:** if `p1SuccBim R true` induces a derived equivalence
`D(p1LocU R true) ≃ D(p1LocV R true)`, then for any weighted quiver DGA `D₂₀`, `tensorLeftBim R D₂₀`
induces a derived equivalence `D(p1LocU R true ⊗ D₂₀) ≃ D(p1LocV R true ⊗ D₂₀)`. -/
theorem tensorLeftBim_equiv
    {wt₂₀ : ∀ {a b : Fin n₂}, Q₂.Hom a b → ℕ} (hw₂₀ : IsWeighted R wt₂₀ D₂₀)
    (hEquiv1 : IsIso (adjD (p1SuccBim R true)).counit ∧ IsIso (adjD (p1SuccBim R true)).unit) :
    IsIso (adjD (tensorLeftBim R D₂₀)).counit ∧ IsIso (adjD (tensorLeftBim R D₂₀)).unit := by
  let U₁ := p1LocU R true
  let V₁ := p1LocV R true
  let AU := tensorProduct U₁ D₂₀.algebra
  let AV := tensorProduct V₁ D₂₀.algebra
  let P₁ := p1SuccBim R true
  let PA := tensorLeftBim R D₂₀
  have h1c : IsIso (adjD P₁).counit := hEquiv1.1
  have h1u : IsIso (adjD P₁).unit := hEquiv1.2
  have hqi1 : QuasiIso ((forgetToCochainComplex V₁).map (dgaHomToModHom (p1SuccHom R true))) :=
    (twistEnd_unit_regular_iff_quasiIso (p1SuccDataU R true) SuccIdx.wt
      (p1SuccDataU_wt R true) (p1SuccHom R true)).mp
      (@NatIso.isIso_app_of_isIso _ _ _ _ _ _ (adjD P₁).unit h1u _)
  have hqi_ext : IsIso ((toDerivedCategory' AV).map
      (dgExtMap (dgaHomToModHom (p1SuccHom R true)) (𝟙 (regularModule D₂₀.algebra)))) :=
    isIso_Q_map_dgExtMap_left_of_flat (dgaHomToModHom (p1SuccHom R true))
      ((isIso_q_map_toHomotopyCategory_map_iff _ _).mpr hqi1)
      (regularModule D₂₀.algebra) (extFlat_of_isWeighted V₁ D₂₀ hw₂₀)
  let ofV : V₁.A ⊗[R] D₂₀.algebra.A ≃ₗ[R] AV.A :=
    GradedTensorProduct.of R V₁.grading D₂₀.algebra.grading
  let eRegFwd : dgExtModule (regularModule V₁) (regularModule D₂₀.algebra) ≅ regularModule AV :=
    dgModIsoOfBijective
      ({ toFun := ofV.toLinearMap
         map_grading := fun p x hx ↦ by
           refine Submodule.span_induction ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
             (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
             (fun r _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ r ha) hx
           rintro _ ⟨m, k, a, b, ha, hb, hp, rfl⟩
           rw [← hp]
           have hm : (ofV (a ⊗ₜ[R] b) : AV.A) = (tensorInclLeft V₁ D₂₀.algebra).toAlgebraHom a *
               (tensorInclRight V₁ D₂₀.algebra).toAlgebraHom b := by
             change _ = GradedTensorProduct.includeLeft V₁.grading D₂₀.algebra.grading a *
               GradedTensorProduct.includeRight V₁.grading D₂₀.algebra.grading b
             rw [GradedTensorProduct.includeLeft_apply, GradedTensorProduct.includeRight_apply]
             exact ((GradedTensorProduct.tmul_zero_coe_mul_coe_tmul V₁.grading D₂₀.algebra.grading a
               ⟨1, SetLike.one_mem_graded _⟩ ⟨1, SetLike.one_mem_graded _⟩ b).trans
               (by rw [mul_one, one_mul]; rfl)).symm
           change (ofV (a ⊗ₜ[R] b) : (tensorProduct V₁ D₂₀.algebra).A) ∈
             (tensorProduct V₁ D₂₀.algebra).grading (m + k)
           rw [hm]
           exact SetLike.mul_mem_graded ((tensorInclLeft V₁ D₂₀.algebra).map_grading m a ha)
             ((tensorInclRight V₁ D₂₀.algebra).map_grading k b hb)
         map_d := LinearMap.ext fun x ↦ by
           induction x using TensorProduct.inductionOn with
           | add u v hu hv =>
             change ofV ((dgExtModule (regularModule V₁) (regularModule D₂₀.algebra)).d (u + v)) = AV.d (ofV (u + v))
             rw [map_add, map_add, map_add, map_add]; exact congrArg₂ (· + ·) hu hv
           | tmul a b =>
             induction a using DirectSum.Decomposition.inductionOn V₁.grading with
             | zero =>
               change ofV ((dgExtModule (regularModule V₁) (regularModule D₂₀.algebra)).d (0 ⊗ₜ[R] b)) = AV.d (ofV (0 ⊗ₜ[R] b))
               rw [TensorProduct.zero_tmul, map_zero, map_zero, map_zero]
             | add u v hu hv =>
               change ofV ((dgExtModule (regularModule V₁) (regularModule D₂₀.algebra)).d ((u + v) ⊗ₜ[R] b)) = AV.d (ofV ((u + v) ⊗ₜ[R] b))
               rw [TensorProduct.add_tmul, map_add, map_add, map_add, map_add]; exact congrArg₂ (· + ·) hu hv
             | @homogeneous m a =>
               have hmul : ∀ (u : V₁.A) (v : D₂₀.algebra.A),
                   ofV (u ⊗ₜ[R] v) = (tensorInclLeft V₁ D₂₀.algebra).toAlgebraHom u *
                     (tensorInclRight V₁ D₂₀.algebra).toAlgebraHom v := fun u v ↦ by
                 change _ = GradedTensorProduct.includeLeft V₁.grading D₂₀.algebra.grading u *
                   GradedTensorProduct.includeRight V₁.grading D₂₀.algebra.grading v
                 rw [GradedTensorProduct.includeLeft_apply, GradedTensorProduct.includeRight_apply]
                 exact ((GradedTensorProduct.tmul_zero_coe_mul_coe_tmul V₁.grading D₂₀.algebra.grading u
                   ⟨1, SetLike.one_mem_graded _⟩ ⟨1, SetLike.one_mem_graded _⟩ v).trans
                   (by rw [mul_one, one_mul]; rfl)).symm
               change ofV (dgExtDifferential (regularModule V₁) (regularModule D₂₀.algebra) (a.1 ⊗ₜ[R] b)) =
                 AV.d (ofV (a.1 ⊗ₜ[R] b))
               rw [dgExtDifferential_tmul (regularModule V₁) (regularModule D₂₀.algebra) m a b,
                 map_add, map_zsmul, hmul, hmul, hmul,
                 DGA.leibniz_left AV ((tensorInclLeft V₁ D₂₀.algebra).map_grading m a.1 a.2),
                 (tensorInclLeft V₁ D₂₀.algebra).map_d, (tensorInclRight V₁ D₂₀.algebra).map_d]
         map_smul := fun x c ↦ by
           let Rext := dgExtModule (regularModule V₁) (regularModule D₂₀.algebra)
           refine tensorProduct_induction V₁ D₂₀.algebra
             (P := fun c ↦ ofV (Rext.rmodule.smul (op c) x) = ofV x * c)
             (by
               have h0 : Rext.rmodule.smul (op (0 : AV.A)) x = 0 := by
                 rw [MulOpposite.op_zero]; exact Rext.rmodule.zero_smul x
               rw [h0, map_zero, mul_zero])
             (fun u v hu hv ↦ by
               have ha : Rext.rmodule.smul (op (u + v)) x =
                   Rext.rmodule.smul (op u) x + Rext.rmodule.smul (op v) x := by
                 rw [MulOpposite.op_add]; exact Rext.rmodule.add_smul _ _ x
               rw [ha, map_add, mul_add, hu, hv])
             (fun r _ a b ↦ by
               induction x using TensorProduct.inductionOn with
               | add u v hu hv =>
                 have ha : Rext.rmodule.smul (op (ofV (a.1 ⊗ₜ[R] b.1))) (u + v) =
                     Rext.rmodule.smul (op (ofV (a.1 ⊗ₜ[R] b.1))) u +
                       Rext.rmodule.smul (op (ofV (a.1 ⊗ₜ[R] b.1))) v :=
                   Rext.rmodule.smul_add _ u v
                 change ofV (Rext.rmodule.smul (op (ofV (a.1 ⊗ₜ[R] b.1))) (u + v)) =
                   ofV (u + v) * ofV (a.1 ⊗ₜ[R] b.1)
                 exact (congrArg ofV ha).trans ((map_add ofV _ _).trans ((congrArg₂ (· + ·) hu hv).trans
                   ((add_mul _ _ _).symm.trans (congrArg (· * (ofV (a.1 ⊗ₜ[R] b.1) : AV.A)) (map_add ofV u v).symm))))
               | tmul y d =>
                 induction d using DirectSum.Decomposition.inductionOn D₂₀.algebra.grading with
                 | zero =>
                   have h0 : Rext.rmodule.smul (op (ofV (a.1 ⊗ₜ[R] b.1))) (0 : Rext.M) = 0 :=
                     Rext.rmodule.smul_zero _
                   change ofV (Rext.rmodule.smul (op (ofV (a.1 ⊗ₜ[R] b.1))) (y ⊗ₜ[R] 0)) =
                     ofV (y ⊗ₜ[R] 0) * ofV (a.1 ⊗ₜ[R] b.1)
                   rw [TensorProduct.tmul_zero, map_zero, zero_mul]
                   exact (congrArg ofV h0).trans (map_zero ofV)
                 | add d₁ d₂ h₁ h₂ =>
                   have ha : Rext.rmodule.smul (op (ofV (a.1 ⊗ₜ[R] b.1))) (y ⊗ₜ[R] d₁ + y ⊗ₜ[R] d₂) =
                       Rext.rmodule.smul (op (ofV (a.1 ⊗ₜ[R] b.1))) (y ⊗ₜ[R] d₁) +
                         Rext.rmodule.smul (op (ofV (a.1 ⊗ₜ[R] b.1))) (y ⊗ₜ[R] d₂) :=
                     Rext.rmodule.smul_add _ _ _
                   change ofV (Rext.rmodule.smul (op (ofV (a.1 ⊗ₜ[R] b.1))) (y ⊗ₜ[R] (d₁ + d₂))) =
                     ofV (y ⊗ₜ[R] (d₁ + d₂)) * ofV (a.1 ⊗ₜ[R] b.1)
                   rw [TensorProduct.tmul_add]
                   exact (congrArg ofV ha).trans ((map_add ofV _ _).trans ((congrArg₂ (· + ·) h₁ h₂).trans
                     ((add_mul _ _ _).symm.trans (congrArg (· * (ofV (a.1 ⊗ₜ[R] b.1) : AV.A)) (map_add ofV _ _).symm))))
                 | @homogeneous k d =>
                   refine (congrArg ofV (dgExtModule_smul_tmul (regularModule V₁)
                     (regularModule D₂₀.algebra) a b.1 y ⟨d.1, d.2⟩)).trans ?_
                   rw [map_zsmul]
                   change ((r * k).negOnePow : ℤ) • (ofV ((y * a.1) ⊗ₜ[R] (d.1 * b.1)) : AV.A) =
                     (ofV (y ⊗ₜ[R] d.1) : AV.A) * (ofV (a.1 ⊗ₜ[R] b.1) : AV.A)
                   have hmul : ∀ (u : V₁.A) (v : D₂₀.algebra.A),
                       (ofV (u ⊗ₜ[R] v) : AV.A) = (tensorInclLeft V₁ D₂₀.algebra).toAlgebraHom u *
                         (tensorInclRight V₁ D₂₀.algebra).toAlgebraHom v := fun u v ↦ by
                     change _ = GradedTensorProduct.includeLeft V₁.grading D₂₀.algebra.grading u *
                       GradedTensorProduct.includeRight V₁.grading D₂₀.algebra.grading v
                     rw [GradedTensorProduct.includeLeft_apply, GradedTensorProduct.includeRight_apply]
                     exact ((GradedTensorProduct.tmul_zero_coe_mul_coe_tmul V₁.grading D₂₀.algebra.grading u
                       ⟨1, SetLike.one_mem_graded _⟩ ⟨1, SetLike.one_mem_graded _⟩ v).trans
                       (by rw [mul_one, one_mul]; rfl)).symm
                   rw [hmul, hmul, hmul, map_mul, map_mul,
                     mul_assoc ((tensorInclLeft V₁ D₂₀.algebra).toAlgebraHom y),
                     mul_assoc ((tensorInclLeft V₁ D₂₀.algebra).toAlgebraHom y),
                     ← mul_assoc ((tensorInclRight V₁ D₂₀.algebra).toAlgebraHom d.1) ((tensorInclLeft V₁ D₂₀.algebra).toAlgebraHom a.1),
                     tensorInclRight_mul_left_comm' R a.2 d.2,
                     smul_mul_assoc, mul_smul_comm, mul_assoc]) c } :
        dgExtModule (regularModule V₁) (regularModule D₂₀.algebra) ⟶ regularModule AV)
      ofV.bijective
  let eReg := eRegFwd.symm
  have hqiA : QuasiIso ((forgetToCochainComplex AV).map (dgaHomToModHom (tensorLeftHom R D₂₀))) := by
    have hfac : eRegFwd.hom ≫ dgaHomToModHom (tensorLeftHom R D₂₀) =
        dgExtMap (dgaHomToModHom (p1SuccHom R true)) (𝟙 (regularModule D₂₀.algebra)) ≫
          (twistEndTensorIso R D₂₀).hom := by
      apply DifferentialGradedModule.Hom.ext; apply TensorProduct.ext'
      intro a b
      change (tensorLeftHom R D₂₀).toAlgebraHom (ofV (a ⊗ₜ[R] b)) =
        (TwistEnd.pushHom (tensorInclLeft U₁ D₂₀.algebra) (p1SuccDataU R true)).toAlgebraHom
          ((p1SuccHom R true).toAlgebraHom a) *
        (twistEndDiagHom (tensorLeftData R D₂₀) (tensorInclRight U₁ D₂₀.algebra)
          (tensorLeft_hcf R D₂₀) (tensorLeft_hcd R D₂₀)).toAlgebraHom b
      exact tensorLeftHom_tmul R D₂₀ a b
    refine (isIso_q_map_toHomotopyCategory_map_iff _ _).mp ?_
    have h1 : IsIso ((toDerivedCategory' AV).map
        (eRegFwd.hom ≫ dgaHomToModHom (tensorLeftHom R D₂₀))) := by
      rw [hfac, Functor.map_comp]; infer_instance
    rw [Functor.map_comp] at h1
    exact @IsIso.of_isIso_comp_left _ _ _ _ _ ((toDerivedCategory' AV).map eRegFwd.hom) _ _ h1
  have hPA_unit : IsIso (adjD PA).unit :=
    twistEnd_isIso_unit_of_quasiIso (tensorLeftData R D₂₀) SuccIdx.wt (tensorLeftData_wt R D₂₀)
      (tensorLeftHom R D₂₀) hqiA
  -- Counit: `counit` is an iso on `PA.rightModule ≅ L (F₁ (reg V₁))`, so by devissage on `D(V₁)`
  -- it is an iso on `L (F₁ (G₁ (reg U₁))) ≅ L (reg U₁) ≅ reg AU`, hence everywhere!
  let L := derivedTensorFunctor (regular (tensorInclLeft U₁ D₂₀.algebra))
  let adjA := adjD PA
  have hcomp_PA : IsCompactObject.{0} ((derivedTensorFunctor PA).obj
      ((toHomotopyCategory AV ⋙ (quasiIsomorphisms' AV).Q).obj (regularModule AV))) :=
    isCompactObject_of_iso (derivedTensorRegularIso PA)
      (TwistCol.isCompact (tensorLeftData R D₂₀) SuccIdx.wt (tensorLeftData_wt R D₂₀))
  have : (rHomD PA).Additive := adjA.right_adjoint_additive
  let : (rHomD PA).CommShift ℤ := adjA.rightAdjointCommShift ℤ
  have : adjA.CommShift ℤ := adjA.commShift_of_leftAdjoint ℤ
  have : (rHomD PA).IsTriangulated := adjA.isTriangulated_rightAdjoint
  have hcopA := preservesColimitsOfShape_discrete_derivedHomFunctor PA
  have hcounit_iso : ∀ {X Y : derivedCategory' AU} (_ : X ≅ Y),
      IsIso (adjA.counit.app X) → IsIso (adjA.counit.app Y) := by
    intro X Y e hX
    have hnat := adjA.counit.naturality e.hom
    have hcomp : IsIso ((rHomD PA ⋙ derivedTensorFunctor PA).map e.hom ≫ adjA.counit.app Y) := by
      rw [hnat]; infer_instance
    exact IsIso.of_isIso_comp_left ((rHomD PA ⋙ derivedTensorFunctor PA).map e.hom) _
  have hcounit_PA : IsIso (adjA.counit.app ((toDerivedCategory' AU).obj (TwistCol.module (tensorLeftData R D₂₀)))) := by
    let rAV : derivedCategory' AV := (toDerivedCategory' AV).obj (regularModule AV)
    have htri : IsIso ((derivedTensorFunctor PA).map (adjA.unit.app rAV) ≫
        adjA.counit.app ((derivedTensorFunctor PA).obj rAV)) := by
      rw [adjA.left_triangle_components rAV]; exact IsIso.id _
    have hF : IsIso (adjA.counit.app ((derivedTensorFunctor PA).obj rAV)) :=
      @IsIso.of_isIso_comp_left _ _ _ _ _ ((derivedTensorFunctor PA).map (adjA.unit.app rAV)) _ inferInstance htri
    exact hcounit_iso (derivedTensorRegularIso PA) hF
  have hcounit_all_V : ∀ Y : derivedCategory' V₁,
      IsIso (adjA.counit.app (L.obj ((derivedTensorFunctor P₁).obj Y))) := by
    refine property_of_coproducts_of_two_out_of_three_of_shifts V₁
      (fun Y ↦ IsIso (adjA.counit.app (L.obj ((derivedTensorFunctor P₁).obj Y))))
      (fun {ι} K hK ↦ ?_) (fun Δ hΔ ↦ ?_) (fun k ↦ ?_)
    · have := hcopA ι
      have : PreservesColimitsOfShape (Discrete ι) (derivedTensorFunctor P₁) :=
        (adjD P₁).leftAdjoint_preservesColimits.preservesColimitsOfShape
      have : PreservesColimitsOfShape (Discrete ι) L :=
        (derivedTensorFunctor_adj_derivedRestriction (tensorInclLeft U₁ D₂₀.algebra)).leftAdjoint_preservesColimits.preservesColimitsOfShape
      have e : (∐ fun i ↦ L.obj ((derivedTensorFunctor P₁).obj (K i))) ≅
          L.obj ((derivedTensorFunctor P₁).obj (∐ K)) :=
        asIso (sigmaComparison (derivedTensorFunctor P₁ ⋙ L) K)
      exact hcounit_iso e
        (isIso_counit_app_sigma adjA (fun i ↦ L.obj ((derivedTensorFunctor P₁).obj (K i))) hK)
    · have hΔ' := (derivedTensorFunctor P₁ ⋙ L).map_distinguished Δ hΔ
      exact isIso_counit_app_of_mem_distTriang adjA _ hΔ'
    · have e : L.obj ((derivedTensorFunctor P₁).obj ((toDerivedCategory' V₁).obj (regularModule V₁))) ≅
          (toDerivedCategory' AU).obj (TwistCol.module (tensorLeftData R D₂₀)) :=
        L.mapIso (derivedTensorRegularIso P₁) ≪≫
        tensorDerivedIso (regular (tensorInclLeft U₁ D₂₀.algebra))
          (TwistCol.leftOrthogonal (p1SuccDataU R true) SuccIdx.wt (p1SuccDataU_wt R true)) ≪≫
        (toDerivedCategory' AU).mapIso (twistColPushTensorIso (tensorInclLeft U₁ D₂₀.algebra) (p1SuccDataU R true))
      have h0 : IsIso (adjA.counit.app (L.obj ((derivedTensorFunctor P₁).obj
          ((toDerivedCategory' V₁).obj (regularModule V₁))))) :=
        hcounit_iso e.symm hcounit_PA
      have ek : L.obj ((derivedTensorFunctor P₁).obj (((toDerivedCategory' V₁).obj (regularModule V₁))⟦k⟧)) ≅
          (L.obj ((derivedTensorFunctor P₁).obj ((toDerivedCategory' V₁).obj (regularModule V₁))))⟦k⟧ :=
        ((derivedTensorFunctor P₁ ⋙ L).commShiftIso k).app _
      exact hcounit_iso ek.symm (isIso_counit_app_shift adjA _ h0 k)
  have hcounit_AU : IsIso (adjA.counit.app ((toDerivedCategory' AU).obj (regularModule AU))) := by
    have hreg := hcounit_all_V ((rHomD P₁).obj ((toDerivedCategory' U₁).obj (regularModule U₁)))
    have eU : L.obj ((derivedTensorFunctor P₁).obj ((rHomD P₁).obj ((toDerivedCategory' U₁).obj (regularModule U₁)))) ≅
        (toDerivedCategory' AU).obj (regularModule AU) :=
      L.mapIso (asIso ((adjD P₁).counit.app ((toDerivedCategory' U₁).obj (regularModule U₁)))) ≪≫
      derivedTensorRegularIso (regular (tensorInclLeft U₁ D₂₀.algebra))
    exact hcounit_iso eU hreg
  exact ⟨isIso_counit_of_regular PA hcounit_AU, hPA_unit⟩

end CoeffExtension

end IntegralARC.PuncturedSquare
