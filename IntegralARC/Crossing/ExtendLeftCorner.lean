/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Crossing.ExtendCore
public import IntegralARC.Crossing.DiagLift
public import IntegralARC.Kernel.ShuffleDrinCompact

/-! # Left-corner vertex-cell hull and graded cochain complexes

Over an arbitrary commutative ring `R`, provides:

1. `InVertexCellHull`: the smallest triangulated subcategory of `derivedCategory' S` closed under
   isomorphisms, integer shifts, and distinguished triangles containing `{e_i S | i : Fin n}`.
2. `crossingSucc_hLeftCorner_of_psHull`: discharges the exact `hLeftCorner` hypothesis of
   `pairKernel_of_twisted_equiv_fwd` for `TwistEnd.bimodule (crossingSuccDataU R) (crossingSuccHomOf L)`
   assuming every vertex left corner of `psSuccBim R` lies in `InVertexCellHull` of
   `oppAlgebra (psShuffleV R)`.
3. `GrCpx`: a lightweight graded-cochain-complex interface (`IsQI`, `PreservesQI`, five-lemma,
   exhaustive `ℕ`-filtrations, weighted free bases, and bridges to `DGMQuasiIso` / `QuasiIso` /
   `cohomologyMap`).
-/

@[expose] public noncomputable section

namespace IntegralARC.Crossing

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule
  DifferentialGraded.Bimodule MulOpposite IntegralARC.Kernel IntegralARC.Lift
  IntegralARC.Line IntegralARC.ProjectiveLine IntegralARC.PuncturedSquare
  IntegralARC.WindowLift
open TauCeti TauCeti.PathAlgebra
open scoped BigOperators TensorProduct DirectSum

set_option backward.isDefEq.respectTransparency false

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

local instance (priority := high) elcAlgModHigh {R : Type 0} [CommRing R]
    (A : DifferentialGradedAlgebra.{0, 0} R) : Module R A.A := A.isAlg.toModule

/-! ## Section 1: `InVertexCellHull` and `crossingSucc_hLeftCorner_of_psHull` -/

section VertexCellHull

variable {R : Type} [CommRing R]

/-- The smallest `ObjectProperty (derivedCategory' S)` closed under isomorphisms, all integer
shifts, and distinguished triangles containing `{idemProj S (idem i) | i : Fin n}`. -/
def InVertexCellHull {S : DifferentialGradedAlgebra.{0, 0} R} {n : ℕ}
    (idem : Fin n → S.A) (hid0 : ∀ i, idem i ∈ S.grading 0)
    (hidi : ∀ i, idem i * idem i = idem i) (hidd : ∀ i, S.d (idem i) = 0)
    (X : derivedCategory' S) : Prop :=
  ∀ P : ObjectProperty (derivedCategory' S),
    (∀ i : Fin n, P ((toDerivedCategory' S).obj (idemProj S (idem i) (hid0 i) (hidi i) (hidd i)))) →
    (∀ {A B : derivedCategory' S}, (A ≅ B) → P A → P B) →
    (∀ (A : derivedCategory' S) (m : ℤ), P A → P (A⟦m⟧)) →
    (∀ (T : Triangle (derivedCategory' S)), T ∈ distTriang (derivedCategory' S) →
      P T.obj₁ → P T.obj₂ → P T.obj₃) →
    P X

namespace InVertexCellHull

lemma gen {S : DifferentialGradedAlgebra.{0, 0} R} {n : ℕ}
    {idem : Fin n → S.A} {hid0 : ∀ i, idem i ∈ S.grading 0}
    {hidi : ∀ i, idem i * idem i = idem i} {hidd : ∀ i, S.d (idem i) = 0} (i : Fin n) :
    InVertexCellHull idem hid0 hidi hidd
      ((toDerivedCategory' S).obj (idemProj S (idem i) (hid0 i) (hidi i) (hidd i))) :=
  fun _ hgen _ _ _ ↦ hgen i

lemma of_iso {S : DifferentialGradedAlgebra.{0, 0} R} {n : ℕ}
    {idem : Fin n → S.A} {hid0 : ∀ i, idem i ∈ S.grading 0}
    {hidi : ∀ i, idem i * idem i = idem i} {hidd : ∀ i, S.d (idem i) = 0}
    {A B : derivedCategory' S} (e : A ≅ B)
    (hA : InVertexCellHull idem hid0 hidi hidd A) :
    InVertexCellHull idem hid0 hidi hidd B :=
  fun P hgen hiso hsh htri ↦ hiso e (hA P hgen hiso hsh htri)

lemma shift {S : DifferentialGradedAlgebra.{0, 0} R} {n : ℕ}
    {idem : Fin n → S.A} {hid0 : ∀ i, idem i ∈ S.grading 0}
    {hidi : ∀ i, idem i * idem i = idem i} {hidd : ∀ i, S.d (idem i) = 0}
    {A : derivedCategory' S} (hA : InVertexCellHull idem hid0 hidi hidd A) (m : ℤ) :
    InVertexCellHull idem hid0 hidi hidd (A⟦m⟧) :=
  fun P hgen hiso hsh htri ↦ hsh A m (hA P hgen hiso hsh htri)

lemma ext₃ {S : DifferentialGradedAlgebra.{0, 0} R} {n : ℕ}
    {idem : Fin n → S.A} {hid0 : ∀ i, idem i ∈ S.grading 0}
    {hidi : ∀ i, idem i * idem i = idem i} {hidd : ∀ i, S.d (idem i) = 0}
    (T : Triangle (derivedCategory' S)) (hT : T ∈ distTriang (derivedCategory' S))
    (h₁ : InVertexCellHull idem hid0 hidi hidd T.obj₁)
    (h₂ : InVertexCellHull idem hid0 hidi hidd T.obj₂) :
    InVertexCellHull idem hid0 hidi hidd T.obj₃ :=
  fun P hgen hiso hsh htri ↦ htri T hT (h₁ P hgen hiso hsh htri) (h₂ P hgen hiso hsh htri)

/-- Any triangulated functor sending each vertex-idempotent projective into a property `P`
closed under isomorphisms, shifts, and distinguished triangles maps the entire `InVertexCellHull`
into `P`. -/
lemma map_triangulated_prop {S₁ S₂ : DifferentialGradedAlgebra.{0, 0} R} {n : ℕ}
    {idem : Fin n → S₁.A} {hid0 : ∀ i, idem i ∈ S₁.grading 0}
    {hidi : ∀ i, idem i * idem i = idem i} {hidd : ∀ i, S₁.d (idem i) = 0}
    (F : derivedCategory' S₁ ⥤ derivedCategory' S₂) [F.CommShift ℤ] [F.IsTriangulated]
    (P : ObjectProperty (derivedCategory' S₂))
    (hgen : ∀ i : Fin n,
      P (F.obj ((toDerivedCategory' S₁).obj (idemProj S₁ (idem i) (hid0 i) (hidi i) (hidd i)))))
    (hiso : ∀ {A B : derivedCategory' S₂}, (A ≅ B) → P A → P B)
    (hsh : ∀ (A : derivedCategory' S₂) (m : ℤ), P A → P (A⟦m⟧))
    (htri : ∀ (T : Triangle (derivedCategory' S₂)), T ∈ distTriang (derivedCategory' S₂) →
      P T.obj₁ → P T.obj₂ → P T.obj₃)
    {X : derivedCategory' S₁} (hX : InVertexCellHull idem hid0 hidi hidd X) :
    P (F.obj X) :=
  hX (fun Y ↦ P (F.obj Y)) hgen
    (fun e hA ↦ hiso (F.mapIso e) hA)
    (fun A m hA ↦ hiso ((F.commShiftIso m).app A).symm (hsh (F.obj A) m hA))
    (fun T hT h₁ h₂ ↦ htri ((F.mapTriangle).obj T) (F.map_distinguished T hT) h₁ h₂)

/-- Any triangulated functor sending generators of `InVertexCellHull` into another
`InVertexCellHull` preserves `InVertexCellHull`. -/
lemma map_triangulated {S₁ S₂ : DifferentialGradedAlgebra.{0, 0} R} {n₁ n₂ : ℕ}
    {idem₁ : Fin n₁ → S₁.A} {hid0₁ : ∀ i, idem₁ i ∈ S₁.grading 0}
    {hidi₁ : ∀ i, idem₁ i * idem₁ i = idem₁ i} {hidd₁ : ∀ i, S₁.d (idem₁ i) = 0}
    {idem₂ : Fin n₂ → S₂.A} {hid0₂ : ∀ i, idem₂ i ∈ S₂.grading 0}
    {hidi₂ : ∀ i, idem₂ i * idem₂ i = idem₂ i} {hidd₂ : ∀ i, S₂.d (idem₂ i) = 0}
    (F : derivedCategory' S₁ ⥤ derivedCategory' S₂) [F.CommShift ℤ] [F.IsTriangulated]
    (hgen : ∀ i : Fin n₁, InVertexCellHull idem₂ hid0₂ hidi₂ hidd₂
      (F.obj ((toDerivedCategory' S₁).obj (idemProj S₁ (idem₁ i) (hid0₁ i) (hidi₁ i) (hidd₁ i)))))
    {X : derivedCategory' S₁} (hX : InVertexCellHull idem₁ hid0₁ hidi₁ hidd₁ X) :
    InVertexCellHull idem₂ hid0₂ hidi₂ hidd₂ (F.obj X) :=
  map_triangulated_prop F (InVertexCellHull idem₂ hid0₂ hidi₂ hidd₂) hgen
    (fun e ↦ of_iso e) (fun _ m h ↦ shift h m) (fun T hT ↦ ext₃ T hT) hX

end InVertexCellHull

/-- Right multiplication by a closed degree-`0` element commutes with `A.d`. -/
lemma dga_d_mul_right_deg0 {A : DifferentialGradedAlgebra.{0, 0} R} {e : A.A}
    (he0 : e ∈ A.grading 0) (hed : A.d e = 0) (a : A.A) :
    A.d (a * e) = A.d a * e := by
  induction a using DirectSum.Decomposition.inductionOn A.grading with
  | zero => simp
  | add x y hx hy => rw [add_mul, map_add, map_add, add_mul, hx, hy]
  | @homogeneous n x =>
    rw [A.leibniz n 0 x.1 e x.2 he0, hed, mul_zero, smul_zero, add_zero]

/-- `idemProj A e` is strictly isomorphic to `TwistCol.module` on `PUnit`. -/
def idemProjTwistData (A : DifferentialGradedAlgebra.{0, 0} R) (e : A.A)
    (he0 : e ∈ A.grading 0) (hei : e * e = e) (hed : A.d e = 0) :
    TwistCol.Data A PUnit where
  deg _ := 0
  f _ := e
  f_mem _ := he0
  f_idem _ := hei
  f_d _ := hed
  δ _ _ := 0
  δ_mem _ _ := Submodule.zero_mem _
  δ_left _ _ := mul_zero _
  δ_right _ _ := zero_mul _
  mc _ _ := by simp

/-- Every `idemProj A e` is a strict direct summand of `regularModule A`, hence homotopically
projective over `A`. -/
lemma kProj_idemProj (A : DifferentialGradedAlgebra.{0, 0} R) (e : A.A)
    (he0 : e ∈ A.grading 0) (hei : e * e = e) (hed : A.d e = 0) :
    (acyclic' A).leftOrthogonal
      ((toHomotopyCategory A).obj (idemProj A e he0 hei hed)) := by
  let T := idemProjTwistData A e he0 hei hed
  let iso : TwistCol.module T ≅ idemProj A e he0 hei hed :=
    { hom :=
        { toFun :=
            { toFun := fun x ↦ ⟨fun u ↦ TwistCol.ent T x u, fun u ↦ TwistCol.f_ent T x u⟩
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl }
          map_smul := fun _ _ ↦ rfl
          map_grading := fun n x hx u ↦ by
            have h := hx u; change x.1 u ∈ A.grading (n - 0) at h; rwa [sub_zero] at h
          map_d := LinearMap.ext fun x ↦ Subtype.ext (funext fun u ↦ by
            change ∑ i : PUnit, (0 : A.A) * TwistCol.ent T x i +
              ((0 : ℤ).negOnePow : ℤ) • A.d (TwistCol.ent T x u) = A.d (TwistCol.ent T x u)
            simp) }
      inv :=
        { toFun :=
            { toFun := fun y ↦ ⟨fun u ↦ y.1 u, fun u ↦ y.2 u⟩
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl }
          map_smul := fun _ _ ↦ rfl
          map_grading := fun n y hy u ↦ by
            change y.1 u ∈ A.grading (n - 0); rw [sub_zero]; exact hy u
          map_d := LinearMap.ext fun y ↦ Subtype.ext (funext fun u ↦ by
            change A.d (y.1 u) = ∑ i : PUnit, (0 : A.A) * y.1 i +
              ((0 : ℤ).negOnePow : ℤ) • A.d (y.1 u)
            simp) }
      hom_inv_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun _ ↦ rfl)
      inv_hom_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun _ ↦ rfl) }
  exact kProj_of_iso iso (TwistCol.leftOrthogonal T (fun _ ↦ 0) (fun _ _ h ↦ (h rfl).elim))

/-- Strict isomorphism `idemProj A e ⊗_A B ≅ idemProj B (φ e)` for any DG algebra map `φ : A → B`
and closed degree-`0` idempotent `e ∈ A`. -/
def idemProjTensor_strictIso {A B : DifferentialGradedAlgebra.{0, 0} R} (φ : A.Hom B)
    (e : A.A) (he0 : e ∈ A.grading 0) (hei : e * e = e) (hed : A.d e = 0) :
    tensorObj (regular φ) (idemProj A e he0 hei hed) ≅
      idemProj B (φ.toAlgebraHom e) (φ.map_grading 0 e he0)
        (by rw [← map_mul, hei]) (by rw [← φ.map_d, hed, map_zero]) := by
  let P := idemProj A e he0 hei hed
  let Q := idemProj B (φ.toAlgebraHom e) (φ.map_grading 0 e he0)
    (by rw [← map_mul, hei]) (by rw [← φ.map_d, hed, map_zero])
  let pure := (tensorPure (regular φ) P).toLinearMap
  let η : P ⟶ restrictScalars φ Q :=
    { toFun :=
        { toFun := fun x ↦ ⟨fun _ ↦ φ.toAlgebraHom (x.1 PUnit.unit), fun _ ↦ by
            change φ.toAlgebraHom e * φ.toAlgebraHom (x.1 PUnit.unit) = _
            rw [← map_mul, x.2 PUnit.unit]⟩
          map_add' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ map_add _ _ _)
          map_smul' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ map_smul _ _ _) }
      map_smul := fun _ _ ↦ Subtype.ext (funext fun _ ↦ map_mul _ _ _)
      map_grading := fun n x hx _ ↦ φ.map_grading n _ (hx PUnit.unit)
      map_d := LinearMap.ext fun x ↦ Subtype.ext (funext fun _ ↦ φ.map_d (x.1 PUnit.unit)) }
  let hom : tensorObj (regular φ) P ⟶ Q :=
    (tensorHomEquiv (regular φ) P Q).symm (η ≫ (homModuleRegularIso φ Q).inv)
  let genE : P.M := ⟨fun _ ↦ e, fun _ ↦ hei⟩
  let inv : Q ⟶ tensorObj (regular φ) P :=
    { toFun :=
        { toFun := fun y ↦ pure genE (y.1 PUnit.unit)
          map_add' := fun _ _ ↦ map_add _ _ _
          map_smul' := fun _ _ ↦ map_smul _ _ _ }
      map_smul := fun y b ↦ (tensorPure (regular φ) P).map_right genE (y.1 PUnit.unit) b
      map_grading := fun n y hy ↦
        (tensorObj (regular φ) P).mem_grading_congr (zero_add n)
          ((tensorPure (regular φ) P).map_grading 0 n ⟨genE, fun _ ↦ he0⟩
            ⟨y.1 PUnit.unit, hy PUnit.unit⟩)
      map_d := LinearMap.ext fun y ↦ by
        change pure genE (B.d (y.1 PUnit.unit)) =
          (tensorObj (regular φ) P).d (pure genE (y.1 PUnit.unit))
        rw [show (tensorObj (regular φ) P).d (pure genE (y.1 PUnit.unit)) =
            pure (P.d genE) (y.1 PUnit.unit) +
              ((0 : ℤ).negOnePow : ℤ) • pure genE (B.d (y.1 PUnit.unit)) from
          (tensorPure (regular φ) P).map_d 0 ⟨genE, fun _ ↦ he0⟩ (y.1 PUnit.unit),
          show P.d genE = 0 from Subtype.ext (funext fun _ ↦ hed),
          map_zero, LinearMap.zero_apply, zero_add,
          Int.negOnePow_zero, Units.val_one, one_zsmul] }
  have hhom_pure : ∀ (x : P.M) (b : B.A),
      hom.toFun (pure x b) = op b • (show Q.M from η.toFun x) := fun x b ↦ by
    induction x using DirectSum.Decomposition.inductionOn P.grading with
    | zero => simp only [map_zero, LinearMap.zero_apply, smul_zero]
    | add _ _ h1 h2 => simp only [map_add, LinearMap.add_apply, smul_add, h1, h2]
    | @homogeneous n x =>
      erw [tensorHomEquiv_symm_pure (regular φ) P _ n x b]
      let g := (homModuleRegularIso φ Q).inv.toFun (η.toFun x.1)
      have hg : g ∈ (homPresentation (regular φ) Q).module.grading n :=
        (homModuleRegularIso φ Q).inv.map_grading n _ (η.map_grading n x.1 x.2)
      have h1 := homModuleRegularIso_hom_apply φ Q n ⟨g, hg⟩
      have h2 := ((homPresentation (regular φ) Q).homogeneousEquiv n ⟨g, hg⟩).2.2 b (1 : B.A)
      have h1b : (show Q.M from η.toFun x.1) =
          (homModuleRegularIso φ Q).hom.toFun g := by
        exact (LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun
          (homModuleRegularIso φ Q).inv_hom_id) (η.toFun x.1)).symm
      rw [h1b]
      change (((homPresentation (regular φ) Q).homogeneousEquiv n ⟨g, hg⟩).1) b =
        op b • (show Q.M from (homModuleRegularIso φ Q).hom.toFun g)
      rw [← show (((homPresentation (regular φ) Q).homogeneousEquiv n ⟨g, hg⟩).1) (1 : B.A) =
          (homModuleRegularIso φ Q).hom.toFun g from h1, ← h2]
      exact congrArg (((homPresentation (regular φ) Q).homogeneousEquiv n ⟨g, hg⟩).1)
        (one_mul b).symm
  exact
    { hom := hom
      inv := inv
      hom_inv_id := DifferentialGradedModule.Hom.ext (tensorObj_linearMap_ext (regular φ) P _ _ fun x b ↦ by
        change pure genE ((hom.toFun (pure x b)).1 PUnit.unit) = pure x b
        let bB : B.A := b
        have h1 : hom.toFun (pure x bB) = op bB • (show Q.M from η.toFun x) := hhom_pure x bB
        change pure genE ((hom.toFun (pure x bB)).1 PUnit.unit) = pure x bB
        rw [h1]
        change pure genE (φ.toAlgebraHom (x.1 PUnit.unit) * bB) = pure x bB
        have hx : x = op (x.1 PUnit.unit) • genE := Subtype.ext (funext fun u ↦ by
          match u with | .unit => exact (x.2 PUnit.unit).symm)
        conv_rhs => rw [hx]
        have hm : ∀ (a : A.A), pure (op a • genE) bB = pure genE (φ.toAlgebraHom a * bB) := fun a ↦ by
          have hl : lact (regular φ) a bB = (φ.toAlgebraHom a * bB : B.A) := by
            induction a using DirectSum.Decomposition.inductionOn A.grading with
            | zero => simp only [lact, map_zero, zero_mul]; rfl
            | add x y hx hy =>
              simp only [lact, map_add, add_mul] at hx hy ⊢; exact congrArg₂ (· + ·) hx hy
            | homogeneous x => exact lact_regular φ x bB
          rw [← hl]; clear hl
          induction a using DirectSum.Decomposition.inductionOn A.grading with
          | zero => simp only [MulOpposite.op_zero, zero_smul, map_zero, LinearMap.zero_apply, lact]
          | add _ _ h1 h2 =>
            simp only [MulOpposite.op_add, add_smul, map_add, LinearMap.add_apply]
            exact congrArg₂ (· + ·) h1 h2
          | @homogeneous m a =>
            induction bB using DirectSum.Decomposition.inductionOn (regular φ).rightModule.grading with
            | zero => simp only [map_zero, lact]
            | add _ _ h1 h2 => simp only [map_add, h1, h2]
            | @homogeneous q y =>
              have hly : lact (regular φ) (a : A.A) (y : (regular φ).rightModule.M) =
                  ((show (regular φ).rightModule.grading (q + m) from
                    (((regular φ).leftAction.val.action m a).v q (q + m) (by omega)) y) :
                    (regular φ).rightModule.M) := by
                rw [lact, leftActionTotal_apply]
                exact totalizeCochain_apply_of_eq _ _ m q (q + m) rfl _ y
              rw [hly]
              exact (tensorPure (regular φ) P).balance 0 q m ⟨genE, fun _ ↦ he0⟩ y a
        exact (hm (x.1 PUnit.unit)).symm)
      inv_hom_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun y ↦ Subtype.ext (funext fun u ↦ by
        match u with
        | .unit =>
          change (hom.toFun (pure genE (y.1 PUnit.unit))).1 PUnit.unit = _
          rw [hhom_pure]
          exact y.2 PUnit.unit)) }

/-- Derived extension of an `idemProj` along a DG algebra map `φ : A → B`. -/
def idemProjTensorIso {A B : DifferentialGradedAlgebra.{0, 0} R} (φ : A.Hom B)
    (e : A.A) (he0 : e ∈ A.grading 0) (hei : e * e = e) (hed : A.d e = 0) :
    (derivedTensorFunctor (regular φ)).obj
        ((toDerivedCategory' A).obj (idemProj A e he0 hei hed)) ≅
      (toDerivedCategory' B).obj
        (idemProj B (φ.toAlgebraHom e) (φ.map_grading 0 e he0)
          (by rw [← map_mul, hei]) (by rw [← φ.map_d, hed, map_zero])) :=
  tensorDerivedIso (regular φ) (kProj_idemProj A e he0 hei hed) ≪≫
    (toDerivedCategory' B).mapIso (idemProjTensor_strictIso φ e he0 hei hed)

/-- **`hLeftCorner` lift from `InVertexCellHull` on `psSuccBim R`**: if every vertex left corner of
`psSuccBim R` lies in `InVertexCellHull` of `oppAlgebra (psShuffleV R)`, then
`TwistEnd.bimodule (crossingSuccDataU R) (crossingSuccHomOf L)` satisfies the exact `hLeftCorner`
hypothesis of `pairKernel_of_twisted_equiv_fwd`. -/
theorem crossingSucc_hLeftCorner_of_psHull (L : CrossingKLift R)
    (hL1 : IsLen1Lift L)
    (hLqi : QuasiIso ((forgetToCochainComplex (psShuffleV R)).map (crossingSuccGr1Map L hL1)))
    [IsIso (adjD (psSuccBim R)).counit]
    (hC_left : ∀ j : Fin 64,
      InVertexCellHull
        (fun i : Fin (puncturedSquareFD R).oppFD.numVertices ↦
          (oppHom (psShuffleVHom R)).toAlgebraHom ((puncturedSquareFD R).oppFD.idem i))
        (fun i ↦ (oppHom (psShuffleVHom R)).map_grading 0 _ ((puncturedSquareFD R).oppFD.idem_deg0 i))
        (fun i ↦ by rw [← map_mul, (puncturedSquareFD R).oppFD.idem_self])
        (fun i ↦ by
          rw [← (oppHom (psShuffleVHom R)).map_d]
          exact (congrArg (oppHom (psShuffleVHom R)).toAlgebraHom
            ((puncturedSquareFD R).oppFD.idem_d i)).trans (map_zero _))
        ((toDerivedCategory' (oppAlgebra (psShuffleV R))).obj
          (leftIdemCut (psSuccBim R)
            ((psShuffleUHom R).toAlgebraHom ((puncturedSquareFD R).idem (j : Fin (puncturedSquareFD R).numVertices)))
            ((psShuffleUHom R).map_grading 0 _ ((puncturedSquareFD R).idem_deg0 _))
            (by rw [← map_mul, (puncturedSquareFD R).idem_self])
            (by rw [← (psShuffleUHom R).map_d, (puncturedSquareFD R).idem_d, map_zero])))) :
    ∀ (k : Fin (crossingFD R).numVertices) {ιL : Type}
      (Ls : ιL → DifferentialGradedModule.{0, 0, 0} (crossingFD R).oppFD.toDGA)
      (hL : ∀ i, (crossingFD R).oppFD.HasFiniteVertexCell (Ls i)),
      let _ : ∀ i, IsCompactObject.{0} ((toDerivedCategory' (crossingFD R).oppFD.toDGA).obj (Ls i)) :=
        fun i ↦ (hL i).isCompactObject
      (∀ Y, localObjects (fun i ↦ (toDerivedCategory' (crossingFD R).oppFD.toDGA).obj (Ls i)) Y →
        ∃ Z, Nonempty ((derivedRestriction (oppHom (crossingShuffleVHom R))).obj Z ≅ Y)) →
      localCompactImage (fun i ↦ (toDerivedCategory' (crossingFD R).oppFD.toDGA).obj (Ls i))
        ((derivedRestriction (oppHom (crossingShuffleVHom R))).obj
          ((toDerivedCategory' (oppAlgebra (crossingShuffleV R))).obj
            (leftIdemCut (TwistEnd.bimodule (crossingSuccDataU R) (crossingSuccHomOf L))
              ((crossingShuffleUHom R).toAlgebraHom ((crossingFD R).idem k))
              ((crossingShuffleUHom R).map_grading 0 _ ((crossingFD R).idem_deg0 k))
              (by rw [← map_mul, (crossingFD R).idem_self])
              (by rw [← (crossingShuffleUHom R).map_d, (crossingFD R).idem_d, map_zero])))) := by
  intro k ιL Ls hL _ hLoc
  letI : ∀ i, IsCompactObject.{0} ((toDerivedCategory' (crossingFD R).oppFD.toDGA).obj (Ls i)) :=
    fun i ↦ (hL i).isCompactObject
  let ι_V' := oppHom (crossingShuffleVInclC R)
  let ψ_opp := oppHom (crossingShuffleVHom R)
  let idemB : Fin (crossingFD R).oppFD.numVertices → (oppAlgebra (crossingShuffleV R)).A :=
    fun i ↦ ψ_opp.toAlgebraHom ((crossingFD R).oppFD.idem i)
  have hB0 : ∀ i, idemB i ∈ (oppAlgebra (crossingShuffleV R)).grading 0 :=
    fun i ↦ ψ_opp.map_grading 0 _ ((crossingFD R).oppFD.idem_deg0 i)
  have hBi : ∀ i, idemB i * idemB i = idemB i :=
    fun i ↦ by dsimp only [idemB]; rw [← map_mul, (crossingFD R).oppFD.idem_self]
  have hBd : ∀ i, (oppAlgebra (crossingShuffleV R)).d (idemB i) = 0 := fun i ↦ by
    dsimp only [idemB]; rw [← ψ_opp.map_d]
    exact (congrArg ψ_opp.toAlgebraHom ((crossingFD R).oppFD.idem_d i)).trans (map_zero _)
  have hinHull : InVertexCellHull idemB hB0 hBi hBd
      ((derivedTensorFunctor (regular ι_V')).obj
        ((toDerivedCategory' (oppAlgebra (psShuffleV R))).obj
          (leftIdemCut (psSuccBim R)
            ((psShuffleUHom R).toAlgebraHom ((puncturedSquareFD R).idem (crossingToPS k)))
            ((psShuffleUHom R).map_grading 0 _ ((puncturedSquareFD R).idem_deg0 _))
            (by rw [← map_mul, (puncturedSquareFD R).idem_self])
            (by rw [← (psShuffleUHom R).map_d, (puncturedSquareFD R).idem_d, map_zero])))) := by
    refine InVertexCellHull.map_triangulated (derivedTensorFunctor (regular ι_V')) (fun i ↦ ?_)
      (hC_left (crossingToPS k))
    let u : Fin (crossingFD R).oppFD.numVertices := (crossingToPS.symm i.rev).rev
    have hu : ι_V'.toAlgebraHom
        ((oppHom (psShuffleVHom R)).toAlgebraHom ((puncturedSquareFD R).oppFD.idem i)) = idemB u := by
      have h1 := crossingShuffleVHom_idem R (crossingToPS.symm i.rev)
      rw [Equiv.apply_symm_apply, psShuffleVBasis_idem R i.rev] at h1
      change (opposite R (crossingShuffleV R)).equiv.symm ((crossingShuffleVInclC R).toAlgebraHom
          ((opposite R (psShuffleV R)).equiv ((opposite R (psShuffleV R)).equiv.symm
            ((psShuffleVHom R).toAlgebraHom ((opposite R (puncturedSquareFD R).toDGA).equiv
              ((opposite R (puncturedSquareFD R).toDGA).equiv.symm ((puncturedSquareFD R).idem i.rev))))))) =
        (opposite R (crossingShuffleV R)).equiv.symm ((crossingShuffleVHom R).toAlgebraHom
          ((opposite R (crossingFD R).toDGA).equiv
            ((opposite R (crossingFD R).toDGA).equiv.symm ((crossingFD R).idem u.rev))))
      simp only [LinearEquiv.apply_symm_apply]
      rw [show u.rev = crossingToPS.symm i.rev from Fin.rev_rev _, h1]
    exact InVertexCellHull.of_iso (idemProjTensorIso ι_V' _ _ _ _).symm
      (InVertexCellHull.of_iso ((toDerivedCategory' _).mapIso (eqToIso (by congr 1; exact hu.symm)))
        (InVertexCellHull.gen u))
  obtain ⟨eCut⟩ := crossingSucc_leftIdemCut_iso L hL1 hLqi k
  have hinHull' := InVertexCellHull.of_iso eCut hinHull
  exact InVertexCellHull.map_triangulated_prop (derivedRestriction ψ_opp)
    (localCompactImage (fun i ↦ (toDerivedCategory' (crossingFD R).oppFD.toDGA).obj (Ls i)))
    (fun i ↦ localCompactImage_restrict_vertex (crossingFD R).oppFD ψ_opp
      (crossingShuffleVHom_compactLocalization_opp R).epi
      (fun j ↦ (toDerivedCategory' (crossingFD R).oppFD.toDGA).obj (Ls j)) hLoc i)
    (fun e h ↦ localCompactImage_of_iso e h)
    (fun _ m h ↦ localCompactImage_shift h m)
    (fun T hT ↦ localCompactImage_ext₃ T hT)
    hinHull'

end VertexCellHull

/-! ## Section 2: Lightweight graded cochain complexes (`GrCpx`), `IsQI`, and `PreservesQI` -/

section GrCpxSec

/-- Lightweight `ℤ`-graded cochain complex over `R` for elementary quasi-isomorphism arguments
without category-theoretic or `DirectSum.Decomposition` friction. -/
structure GrCpx (R : Type) [CommRing R] where
  M : Type
  [add : AddCommGroup M]
  [mod : Module R M]
  gr : ℤ → Submodule R M
  d : M →ₗ[R] M
  d_mem : ∀ m x, x ∈ gr m → d x ∈ gr (m + 1)
  d_d : ∀ x, d (d x) = 0

attribute [instance] GrCpx.add GrCpx.mod

namespace GrCpx

variable {R : Type} [CommRing R]

lemma mem_gr_congr {X : GrCpx R} {m n : ℤ} (h : m = n) {x : X.M} (hx : x ∈ X.gr m) :
    x ∈ X.gr n := h ▸ hx

/-- Degree-preserving cochain map between `GrCpx R` objects. -/
structure Hom (X Y : GrCpx R) where
  toFun : X.M →ₗ[R] Y.M
  map_gr : ∀ m x, x ∈ X.gr m → toFun x ∈ Y.gr m
  map_d : ∀ x, toFun (X.d x) = Y.d (toFun x)

/-- Identity map of `GrCpx R`. -/
def Hom.id (X : GrCpx R) : Hom X X where
  toFun := LinearMap.id
  map_gr _ _ hx := hx
  map_d _ := rfl

/-- Composition of `GrCpx R` maps. -/
def Hom.comp {X Y Z : GrCpx R} (g : Hom Y Z) (f : Hom X Y) : Hom X Z where
  toFun := g.toFun.comp f.toFun
  map_gr m x hx := g.map_gr m _ (f.map_gr m x hx)
  map_d x := by simp [f.map_d, g.map_d]

/-- Isomorphism of `GrCpx R` objects. -/
structure Iso (X Y : GrCpx R) where
  hom : Hom X Y
  inv : Hom Y X
  hom_inv : ∀ x, inv.toFun (hom.toFun x) = x
  inv_hom : ∀ y, hom.toFun (inv.toFun y) = y

def Iso.symm {X Y : GrCpx R} (e : Iso X Y) : Iso Y X :=
  ⟨e.inv, e.hom, e.inv_hom, e.hom_inv⟩

def Iso.trans {X Y Z : GrCpx R} (e₁ : Iso X Y) (e₂ : Iso Y Z) : Iso X Z :=
  ⟨e₂.hom.comp e₁.hom, e₁.inv.comp e₂.inv,
    fun x ↦ by simp [Hom.comp, e₂.hom_inv, e₁.hom_inv],
    fun z ↦ by simp [Hom.comp, e₁.inv_hom, e₂.inv_hom]⟩

/-- Elementary degreewise quasi-isomorphism predicate for `GrCpx.Hom`. -/
def IsQI {X Y : GrCpx R} (f : Hom X Y) : Prop :=
  (∀ (m : ℤ) (y : Y.M), y ∈ Y.gr m → Y.d y = 0 →
    ∃ (x : X.M) (h : Y.M), x ∈ X.gr m ∧ X.d x = 0 ∧
      h ∈ Y.gr (m - 1) ∧ Y.d h = f.toFun x - y) ∧
  (∀ (m : ℤ) (x : X.M), x ∈ X.gr (m + 1) → X.d x = 0 →
    (∃ y : Y.M, y ∈ Y.gr m ∧ Y.d y = f.toFun x) →
    ∃ u : X.M, u ∈ X.gr m ∧ X.d u = x)

lemma isQI_of_iso {X Y : GrCpx R} (e : Iso X Y) : IsQI e.hom := by
  refine ⟨fun m y hy hdy ↦ ⟨e.inv.toFun y, 0, e.inv.map_gr m y hy, ?_, Submodule.zero_mem _, ?_⟩,
    fun m x hx _ ⟨y, hy, hdy⟩ ↦ ⟨e.inv.toFun y, e.inv.map_gr m y hy, ?_⟩⟩
  · rw [← e.inv.map_d, hdy, map_zero]
  · rw [map_zero, e.inv_hom, sub_self]
  · rw [← e.inv.map_d, hdy, e.hom_inv]

lemma isQI_of_comp_left {X Y Z : GrCpx R} {f : Hom X Y} {g : Hom Y Z}
    (h : IsQI (g.comp f)) (hf : IsQI f) : IsQI g := by
  refine ⟨fun m z hz hdz ↦ ?_, fun m y hy hdy ⟨z, hz, hdz⟩ ↦ ?_⟩
  · obtain ⟨x, k, hx, hdx, hk, heq⟩ := h.1 m z hz hdz
    exact ⟨f.toFun x, k, f.map_gr m x hx, by rw [← f.map_d, hdx, map_zero], hk, heq⟩
  · obtain ⟨x, k, hx, hdx, hk, heq⟩ := hf.1 (m + 1) y hy hdy
    have hbd : Z.d (z + g.toFun k) = (g.comp f).toFun x := by
      have hk' : k ∈ Y.gr m := mem_gr_congr (by omega) hk
      rw [map_add, ← g.map_d, hdz, heq, map_sub]; dsimp [Hom.comp]; abel
    obtain ⟨u, hu, hdu⟩ := h.2 m x hx hdx
      ⟨z + g.toFun k, add_mem hz (g.map_gr m k (mem_gr_congr (by omega) hk)), hbd⟩
    refine ⟨f.toFun u - k, sub_mem (f.map_gr m u hu) (mem_gr_congr (by omega) hk), ?_⟩
    rw [map_sub, ← f.map_d, hdu, heq]; abel

lemma isQI_of_retract {X Y X' Y' : GrCpx R}
    {f : Hom X Y} {f' : Hom X' Y'}
    (iX : Hom X X') (rX : Hom X' X) (hX : ∀ x, rX.toFun (iX.toFun x) = x)
    (iY : Hom Y Y') (rY : Hom Y' Y) (hY : ∀ y, rY.toFun (iY.toFun y) = y)
    (hi : ∀ x, f'.toFun (iX.toFun x) = iY.toFun (f.toFun x))
    (hr : ∀ x', f.toFun (rX.toFun x') = rY.toFun (f'.toFun x'))
    (hf' : IsQI f') : IsQI f := by
  refine ⟨fun m y hy hdy ↦ ?_, fun m x hx hdx ⟨y, hy, hdy⟩ ↦ ?_⟩
  · obtain ⟨x', k', hx', hdx', hk', heq⟩ :=
      hf'.1 m (iY.toFun y) (iY.map_gr m y hy) (by rw [← iY.map_d, hdy, map_zero])
    refine ⟨rX.toFun x', rY.toFun k', rX.map_gr m x' hx',
      by rw [← rX.map_d, hdx', map_zero], rY.map_gr _ k' hk', ?_⟩
    rw [← rY.map_d, heq, map_sub, hY, hr]
  · obtain ⟨u', hu', hdu'⟩ := hf'.2 m (iX.toFun x) (iX.map_gr _ x hx)
      (by rw [← iX.map_d, hdx, map_zero])
      ⟨iY.toFun y, iY.map_gr m y hy, by rw [← iY.map_d, hdy, hi]⟩
    exact ⟨rX.toFun u', rX.map_gr m u' hu', by rw [← rX.map_d, hdu', hX]⟩

/-- Bridge a `DifferentialGradedModule` to `GrCpx R`. -/
def ofDGM {A : DifferentialGradedAlgebra.{0, 0} R}
    (M : DifferentialGradedModule.{0, 0, 0} A) : GrCpx R where
  M := M.M
  gr := M.grading
  d := M.d
  d_mem := M.d_mem
  d_d x := LinearMap.congr_fun M.d_comp_d x

lemma isQI_of_dgmHom {A : DifferentialGradedAlgebra.{0, 0} R}
    {M N : DifferentialGradedModule.{0, 0, 0} A} (g : M ⟶ N) :
    IsQI (X := ofDGM M) (Y := ofDGM N)
      ⟨g.toFun, g.map_grading, fun x ↦ LinearMap.congr_fun g.map_d x⟩ ↔ DGMQuasiIso g := Iff.rfl

/-- Convert `DGMQuasiIso g` into categorical `QuasiIso ((forgetToCochainComplex A).map g)`. -/
lemma quasiIso_of_dgmQuasiIso {A : DifferentialGradedAlgebra.{0, 0} R}
    {M N : DifferentialGradedModule.{0, 0, 0} A} (g : M ⟶ N) (hg : DGMQuasiIso g) :
    QuasiIso ((forgetToCochainComplex A).map g) := by
  refine DifferentialGradedModule.quasiIso_of_isQuasiIsomorphism g fun m ↦ ⟨?_, ?_⟩
  · intro y hy hdy
    obtain ⟨x, h, hx, hdx, hh, heq⟩ := hg.1 m y hy hdy
    exact ⟨x, hx, hdx, -h, neg_mem hh, by rw [map_neg, heq, neg_sub]⟩
  · intro x hx hdx ⟨y, hy, hdy⟩
    exact hg.2 (m - 1) x (mem_gr_congr (X := ofDGM M) (by omega) hx) hdx ⟨y, hy, hdy⟩

/-- Signed `GrCpx R`: a `GrCpx R` equipped with a grading-involution `(-1)^m` and spanning grading
so that graded tensor products over `R` can be formed cleanly. -/
structure SignedCpx (R : Type) [CommRing R] extends GrCpx R where
  sign : M →ₗ[R] M
  sign_mem : ∀ m x, x ∈ gr m → sign x = (m.negOnePow : ℤ) • x
  gr_span : ⨆ m : ℤ, gr m = ⊤

namespace SignedCpx

lemma induction_gr {X : SignedCpx R} {P : X.M → Prop} (x : X.M)
    (h0 : P 0) (hadd : ∀ a b, P a → P b → P (a + b))
    (hsmul : ∀ (r : R) a, P a → P (r • a))
    (hgr : ∀ m a, a ∈ X.gr m → P a) : P x := by
  have hx : x ∈ ⨆ m : ℤ, X.gr m := X.gr_span ▸ trivial
  rw [Submodule.iSup_eq_span] at hx
  refine Submodule.span_induction (p := fun a _ ↦ P a) ?_ h0 (fun a b _ _ ↦ hadd a b)
    (fun r a _ ↦ hsmul r a) hx
  rintro a ha
  rw [Set.mem_iUnion] at ha
  obtain ⟨m, hm⟩ := ha; exact hgr m a hm

lemma induction_tensor_gr {X Y : SignedCpx R} {m : ℤ} {P : X.M ⊗[R] Y.M → Prop}
    (z : X.M ⊗[R] Y.M)
    (hz : z ∈ ⨆ p : ℤ, Submodule.map₂ (TensorProduct.mk R X.M Y.M) (X.gr p) (Y.gr (m - p)))
    (h0 : P 0) (hadd : ∀ a b, P a → P b → P (a + b))
    (hsmul : ∀ (r : R) a, P a → P (r • a))
    (htmul : ∀ p x y, x ∈ X.gr p → y ∈ Y.gr (m - p) → P (x ⊗ₜ[R] y)) : P z := by
  have hle : (⨆ p : ℤ, Submodule.map₂ (TensorProduct.mk R X.M Y.M) (X.gr p) (Y.gr (m - p))) ≤
      Submodule.span R {w | ∃ p x y, x ∈ X.gr p ∧ y ∈ Y.gr (m - p) ∧ x ⊗ₜ[R] y = w} := by
    refine iSup_le fun p ↦ ?_
    rw [Submodule.map₂_eq_span_image2]
    refine Submodule.span_mono ?_
    rintro w ⟨x, hx, y, hy, rfl⟩
    exact ⟨p, x, y, hx, hy, rfl⟩
  refine Submodule.span_induction (p := fun w _ ↦ P w) ?_ h0 (fun a b _ _ ↦ hadd a b)
    (fun r a _ ↦ hsmul r a) (hle hz)
  rintro w ⟨p, x, y, hx, hy, rfl⟩
  exact htmul p x y hx hy

lemma sign_gr {X : SignedCpx R} {m : ℤ} {x : X.M} (hx : x ∈ X.gr m) : X.sign x ∈ X.gr m := by
  rw [X.sign_mem m x hx]; exact zsmul_mem hx _

lemma sign_d {X : SignedCpx R} (x : X.M) : X.sign (X.d x) = -X.d (X.sign x) := by
  refine induction_gr (P := fun x ↦ X.sign (X.d x) = -X.d (X.sign x)) x
    (by rw [map_zero, map_zero, map_zero, neg_zero])
    (fun a b ha hb ↦ by rw [map_add, map_add, map_add, map_add, ha, hb]; abel)
    (fun r a ha ↦ by rw [map_smul, map_smul, map_smul, map_smul, ha, smul_neg]) fun m a ha ↦ ?_
  rw [X.sign_mem (m + 1) _ (X.d_mem m a ha), X.sign_mem m a ha, map_zsmul,
    Int.negOnePow_add, Int.negOnePow_one, Units.val_mul, Units.val_neg, Units.val_one,
    mul_neg_one, neg_smul]

lemma map_sign {X Y : SignedCpx R} (f : GrCpx.Hom X.toGrCpx Y.toGrCpx) (x : X.M) :
    f.toFun (X.sign x) = Y.sign (f.toFun x) := by
  refine induction_gr (P := fun x ↦ f.toFun (X.sign x) = Y.sign (f.toFun x)) x
    (by rw [map_zero, map_zero, map_zero])
    (fun a b ha hb ↦ by rw [map_add, map_add, map_add, map_add, ha, hb])
    (fun r a ha ↦ by rw [map_smul, map_smul, map_smul, map_smul, ha]) fun m a ha ↦ ?_
  rw [X.sign_mem m a ha, map_zsmul, Y.sign_mem m _ (f.map_gr m a ha)]

/-- Build a `SignedCpx R` from a `GrCpx R` with `DirectSum.Decomposition X.gr`. -/
def ofDecomp (X : GrCpx R) [DirectSum.Decomposition X.gr] : SignedCpx R where
  toGrCpx := X
  sign :=
    { toFun := fun x ↦ DirectSum.coeAddMonoidHom X.gr
        (DirectSum.map (fun m ↦ {
          toFun := fun y ↦ (m.negOnePow : ℤ) • y
          map_zero' := smul_zero _
          map_add' := fun _ _ ↦ smul_add _ _ _ }) (DirectSum.decompose X.gr x))
      map_add' := fun a b ↦ by simp [DirectSum.decompose_add, map_add]
      map_smul' := fun r a ↦ by
        simp only [RingHom.id_apply]
        have hdecomp : DirectSum.decompose X.gr (r • a) = r • DirectSum.decompose X.gr a :=
          (DirectSum.decomposeLinearEquiv X.gr).map_smul r a
        rw [hdecomp]
        induction DirectSum.decompose X.gr a using DirectSum.induction_on with
        | zero => simp
        | add u v hu hv => simp [smul_add, map_add, hu, hv]
        | of m y =>
          rw [← DirectSum.of_smul, DirectSum.map_of, DirectSum.map_of,
            DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of]
          exact smul_comm (m.negOnePow : ℤ) r y.1 }
  sign_mem m x hx := by
    change DirectSum.coeAddMonoidHom X.gr _ = _
    rw [DirectSum.decompose_of_mem X.gr hx, DirectSum.map_of, DirectSum.coeAddMonoidHom_of]; rfl
  gr_span := by
    rw [eq_top_iff]; intro x htop
    clear htop
    induction x using DirectSum.Decomposition.inductionOn X.gr with
    | zero => exact Submodule.zero_mem _
    | add a b ha hb => exact Submodule.add_mem _ ha hb
    | homogeneous y => exact Submodule.mem_iSup_of_mem _ y.2

def ofDGM {A : DifferentialGradedAlgebra.{0, 0} R} (M : DifferentialGradedModule.{0, 0, 0} A) :
    SignedCpx R :=
  @ofDecomp R _ (GrCpx.ofDGM M) M.decomposition

/-- Graded shift `X[k]` (with `X[k]^m = X^{m + k}` and `d_{X[k]} = (-1)^k d_X`). -/
abbrev shift (X : SignedCpx R) (k : ℤ) : SignedCpx R where
  M := X.M
  gr m := X.gr (m + k)
  d := (k.negOnePow : ℤ) • X.d
  d_mem m x hx := by
    change (k.negOnePow : ℤ) • X.d x ∈ X.gr (m + 1 + k)
    exact zsmul_mem (mem_gr_congr (X := X.toGrCpx) (by omega) (X.d_mem (m + k) x hx)) _
  d_d x := by
    change (k.negOnePow : ℤ) • X.d ((k.negOnePow : ℤ) • X.d x) = 0
    rw [map_zsmul, X.d_d, smul_zero, smul_zero]
  sign := (k.negOnePow : ℤ) • X.sign
  sign_mem m x hx := by
    change (k.negOnePow : ℤ) • X.sign x = (m.negOnePow : ℤ) • x
    rw [X.sign_mem (m + k) x hx, smul_smul, Int.negOnePow_add, Units.val_mul]
    have hmul : (k.negOnePow : ℤ) * ((m.negOnePow : ℤ) * (k.negOnePow : ℤ)) = (m.negOnePow : ℤ) := by
      rw [mul_left_comm, ← Units.val_mul, Int.units_mul_self, Units.val_one, mul_one]
    rw [hmul]
  gr_span := by
    rw [eq_top_iff]; intro x _
    refine induction_gr (P := fun x ↦ x ∈ ⨆ m : ℤ, X.gr (m + k)) x (Submodule.zero_mem _)
      (fun _ _ ↦ Submodule.add_mem _) (fun r _ ↦ Submodule.smul_mem _ r) fun m a ha ↦ ?_
    exact Submodule.mem_iSup_of_mem (m - k) (by show a ∈ X.gr (m - k + k); rwa [sub_add_cancel])

/-- Graded tensor product `X ⊗_R Y` of two `SignedCpx R`s with Koszul sign `d(x ⊗ y) = dx ⊗ y + (-1)^{|x|} x ⊗ dy`. -/
def tensor (X Y : SignedCpx R) : SignedCpx R where
  M := X.M ⊗[R] Y.M
  gr m := ⨆ p : ℤ, Submodule.map₂ (TensorProduct.mk R X.M Y.M) (X.gr p) (Y.gr (m - p))
  d := X.d.rTensor Y.M + TensorProduct.map X.sign Y.d
  d_mem m z hz := by
    let D : X.M ⊗[R] Y.M →ₗ[R] X.M ⊗[R] Y.M := X.d.rTensor Y.M + TensorProduct.map X.sign Y.d
    refine induction_tensor_gr (P := fun z ↦ D z ∈ _) z hz
      (by rw [map_zero]; exact Submodule.zero_mem _)
      (fun a b ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
      (fun r a ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ r ha)
      fun p x y hx hy ↦ ?_
    change X.d x ⊗ₜ[R] y + X.sign x ⊗ₜ[R] Y.d y ∈ _
    refine Submodule.add_mem _ ?_ ?_
    · refine Submodule.mem_iSup_of_mem (p + 1) ?_
      exact Submodule.apply_mem_map₂ _ (X.d_mem p x hx) (mem_gr_congr (X := Y.toGrCpx) (by omega) hy)
    · refine Submodule.mem_iSup_of_mem p ?_
      exact Submodule.apply_mem_map₂ _ (sign_gr hx) (mem_gr_congr (X := Y.toGrCpx) (by omega) (Y.d_mem _ y hy))
  d_d z := by
    let D : X.M ⊗[R] Y.M →ₗ[R] X.M ⊗[R] Y.M := X.d.rTensor Y.M + TensorProduct.map X.sign Y.d
    change D (D z) = 0
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
    | tmul x y =>
      have h1 : D (x ⊗ₜ[R] y) = X.d x ⊗ₜ[R] y + X.sign x ⊗ₜ[R] Y.d y := rfl
      rw [h1, map_add]
      change (X.d (X.d x) ⊗ₜ[R] y + X.sign (X.d x) ⊗ₜ[R] Y.d y) +
        (X.d (X.sign x) ⊗ₜ[R] Y.d y + X.sign (X.sign x) ⊗ₜ[R] Y.d (Y.d y)) = 0
      rw [X.d_d, Y.d_d, TensorProduct.zero_tmul, TensorProduct.tmul_zero, zero_add, add_zero,
        sign_d, TensorProduct.neg_tmul, neg_add_cancel]
  sign := TensorProduct.map X.sign Y.sign
  sign_mem m z hz := by
    refine induction_tensor_gr (P := fun z ↦ TensorProduct.map X.sign Y.sign z = (m.negOnePow : ℤ) • z)
      z hz (by rw [map_zero, smul_zero])
      (fun a b ha hb ↦ by rw [map_add, smul_add, ha, hb])
      (fun r a ha ↦ by rw [map_smul, smul_comm, ha])
      fun p x y hx hy ↦ ?_
    change X.sign x ⊗ₜ[R] Y.sign y = (m.negOnePow : ℤ) • (x ⊗ₜ[R] y)
    rw [X.sign_mem p x hx, Y.sign_mem (m - p) y hy, TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_smul, mul_comm,
      ← Units.val_mul, ← Int.negOnePow_add, show p + (m - p) = m by omega]
  gr_span := by
    let G : Submodule R (X.M ⊗[R] Y.M) :=
      ⨆ m : ℤ, ⨆ p : ℤ, Submodule.map₂ (TensorProduct.mk R X.M Y.M) (X.gr p) (Y.gr (m - p))
    change G = ⊤
    rw [eq_top_iff]; intro z htop; clear htop
    refine TensorProduct.inductionOn (motive := fun z ↦ z ∈ G) z
      (fun x y ↦ ?_) (fun _ _ ha hb ↦ Submodule.add_mem G ha hb)
    refine induction_gr (P := fun x ↦ x ⊗ₜ[R] y ∈ G) x
      (by rw [TensorProduct.zero_tmul]; exact Submodule.zero_mem G)
      (fun a b ha hb ↦ by rw [TensorProduct.add_tmul]; exact Submodule.add_mem G ha hb)
      (fun r a ha ↦ by rw [← TensorProduct.smul_tmul']; exact Submodule.smul_mem G r ha)
      fun p a ha ↦ ?_
    refine induction_gr (P := fun y ↦ a ⊗ₜ[R] y ∈ G) y
      (by rw [TensorProduct.tmul_zero]; exact Submodule.zero_mem G)
      (fun c d hc hd ↦ by rw [TensorProduct.tmul_add]; exact Submodule.add_mem G hc hd)
      (fun r c hc ↦ by rw [TensorProduct.tmul_smul]; exact Submodule.smul_mem G r hc)
      fun q c hc ↦ Submodule.mem_iSup_of_mem (p + q)
        (Submodule.mem_iSup_of_mem p (Submodule.apply_mem_map₂ _ ha
          (mem_gr_congr (X := Y.toGrCpx) (by omega) hc)))

/-- Tensor product of two `GrCpx.Hom`s. -/
def tensorMap {X X' Y Y' : SignedCpx R}
    (f : GrCpx.Hom X.toGrCpx X'.toGrCpx) (g : GrCpx.Hom Y.toGrCpx Y'.toGrCpx) :
    GrCpx.Hom (tensor X Y).toGrCpx (tensor X' Y').toGrCpx where
  toFun := TensorProduct.map f.toFun g.toFun
  map_gr m z hz :=
    induction_tensor_gr (X := X) (Y := Y) (m := m)
      (P := fun z ↦ TensorProduct.map f.toFun g.toFun z ∈ (tensor X' Y').gr m) z hz
      (by rw [map_zero]; exact Submodule.zero_mem _)
      (fun a b ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
      (fun r a ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ r ha)
      fun p x y hx hy ↦
        Submodule.mem_iSup_of_mem p (Submodule.apply_mem_map₂ _ (f.map_gr p x hx) (g.map_gr _ y hy))
  map_d z := by
    let F := TensorProduct.map f.toFun g.toFun
    change F ((tensor X Y).d z) = (tensor X' Y').d (F z)
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, map_zero]
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
    | tmul x y =>
      rw [show (tensor X Y).d (x ⊗ₜ[R] y) = X.d x ⊗ₜ[R] y + X.sign x ⊗ₜ[R] Y.d y from rfl, map_add]
      change f.toFun (X.d x) ⊗ₜ[R] g.toFun y + f.toFun (X.sign x) ⊗ₜ[R] g.toFun (Y.d y) =
        X'.d (f.toFun x) ⊗ₜ[R] g.toFun y + X'.sign (f.toFun x) ⊗ₜ[R] Y'.d (g.toFun y)
      rw [f.map_d, g.map_d, map_sign]

/-- K-flatness over `R`: tensoring on the left or right with `X` preserves all quasi-isomorphisms. -/
def KFlat (X : SignedCpx R) : Prop :=
  (∀ (Y Z : SignedCpx R) (g : GrCpx.Hom Y.toGrCpx Z.toGrCpx),
    GrCpx.IsQI g → GrCpx.IsQI (tensorMap (GrCpx.Hom.id X.toGrCpx) g)) ∧
  (∀ (Y Z : SignedCpx R) (f : GrCpx.Hom Y.toGrCpx Z.toGrCpx),
    GrCpx.IsQI f → GrCpx.IsQI (tensorMap f (GrCpx.Hom.id X.toGrCpx)))

/-- `GrCpx.Hom` induced by `SignedCpx.shift`. -/
def shiftMap {A B : SignedCpx R} (k : ℤ) (f : GrCpx.Hom A.toGrCpx B.toGrCpx) :
    GrCpx.Hom (shift A k).toGrCpx (shift B k).toGrCpx where
  toFun := f.toFun
  map_gr m x hx := f.map_gr (m + k) x hx
  map_d x := by
    change f.toFun ((k.negOnePow : ℤ) • A.d x) = (k.negOnePow : ℤ) • B.d (f.toFun x)
    rw [map_zsmul, f.map_d]

end SignedCpx

/-! ### DGA idempotent cuts, `keepData`, and `KFlat` for weighted path DGAs -/

section DGACuts

variable {R : Type} [CommRing R]

/-- `QuiverDGData` on the same quiver with pin-preserving differential `dKeep D isPin`. -/
def keepData {n : ℕ} [Q : Quiver.{0} (Fin n)] (D : QuiverDGData R (n := n))
    (isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool)
    (hpf : ∀ {i j : Fin n} (e : Q.Hom i j), IsPinFree isPin (D.boundary e)) :
    QuiverDGData R (n := n) where
  degree := D.degree
  boundary := keepBoundary D isPin
  boundary_left := keepBoundary_left D isPin
  boundary_right := keepBoundary_right D isPin
  boundary_degree := keepBoundary_degree D isPin
  boundary_closed e := by
    have h := dKeep_dKeep D isPin hpf (ofArrow e)
    rwa [dKeep_ofArrow] at h

end DGACuts

end GrCpx

end GrCpxSec

/-! ## Section 3: Unique-pin path splitting, and word splits -/

section UniquePinSec

open GrCpx

variable {R : Type} [CommRing R]

lemma hasPinCount_induction' {n : ℕ} [Q : Quiver.{0} (Fin n)]
    {isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool} {m : ℕ}
    (P : pathAlgebra R (Fin n) → Prop) (h0 : P 0)
    (hadd : ∀ x y, P x → P y → P (x + y)) (hsmul : ∀ (r : R) x, P x → P (r • x))
    (hpath : ∀ p : TauCeti.Quiver.TotalPath (Fin n), pinCount isPin p.2.2 = m → P (ofPath p))
    {x : pathAlgebra R (Fin n)} (hx : HasPinCount isPin m x) : P x := by
  rw [pathAlgebra_eq_sum x]
  exact Finset.sum_induction _ _ hadd h0 fun p hp ↦ hsmul _ _ (hpath p (hx p hp))

/-- Specification of a unique pin arrow `η : sPin ⟶ tPin` in a quiver. -/
structure UniquePin {n : ℕ} [Q : Quiver.{0} (Fin n)]
    (isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool) where
  sPin : Fin n
  tPin : Fin n
  η : Q.Hom sPin tPin
  hpin : isPin η = true
  uniq : ∀ {a b : Fin n} (e : Q.Hom a b), isPin e = true →
    ∃ (ha : a = sPin) (hb : b = tPin), HEq e η

/-- Unique split of a path `p : a ⟶ b` with `m < pinCount isPin p` at its `(m + 1)`-th leftmost pin:
`p = (tail.cons η).comp head` with `pinCount isPin head = m` and `pinCount isPin tail = pinCount p - m - 1`. -/
structure UniquePinSplit {n : ℕ} [Q : Quiver.{0} (Fin n)]
    {isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool} (U : UniquePin isPin)
    (m : ℕ) {a b : Fin n} (p : Quiver.Path a b) where
  head : Quiver.Path U.tPin b
  tail : Quiver.Path a U.sPin
  hhead : pinCount isPin head = m
  heq : (tail.cons U.η).comp head = p

lemma UniquePinSplit.pinCount_tail {n : ℕ} [Q : Quiver.{0} (Fin n)]
    {isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool} {U : UniquePin isPin}
    {m : ℕ} {a b : Fin n} {p : Quiver.Path a b} (r : UniquePinSplit U m p) :
    pinCount isPin r.tail = pinCount isPin p - (m + 1) := by
  have h := congrArg (pinCount isPin) r.heq
  rw [pinCount_comp, pinCount_cons, U.hpin, r.hhead] at h
  simp only [↓reduceIte] at h; omega

/-- `ofPath (split)` multiplication identity. -/
lemma UniquePinSplit.ofPath_eq {n : ℕ} [Q : Quiver.{0} (Fin n)]
    {isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool} {U : UniquePin isPin}
    {m : ℕ} {a b : Fin n} {p : Quiver.Path a b} (r : UniquePinSplit U m p) :
    (ofPath ⟨a, b, p⟩ : pathAlgebra R (Fin n)) =
      ofPath ⟨U.tPin, b, r.head⟩ * ofArrow U.η * ofPath ⟨a, U.sPin, r.tail⟩ := by
  have hp : (⟨a, b, p⟩ : TauCeti.Quiver.TotalPath (Fin n)) = ⟨a, b, (r.tail.cons U.η).comp r.head⟩ :=
    congrArg (fun q ↦ (⟨a, b, q⟩ : TauCeti.Quiver.TotalPath (Fin n))) r.heq.symm
  rw [hp, ofArrow_eq_ofPath, ofPath_mul_ofPath_of_comp, ofPath_mul_ofPath_of_comp,
    ← Quiver.Path.comp_assoc]; rfl

end UniquePinSec

/-! ### Pin-free parts of the successor map -/

section P1SuccPinSec

open GrCpx

variable {R : Type} [CommRing R]

/-- Unique pin arrow `η : 5 ⟶ 4` in any Drinfeld extension of `p1DiagQuiver true`. -/
def p1DrinUniquePin {ι : Type}
    (T : ι → @DrinfeldTest R _ 8 (p1DiagQuiver true) (p1QD R true)) :
    @UniquePin 8 (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T) (p1DrinIsPin R T) :=
  @UniquePin.mk 8 (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T) (p1DrinIsPin R T)
    5 4 (Sum.inl ⟨.eta, Or.inl rfl, rfl, rfl⟩) rfl fun {a b} e he ↦ by
      cases e with
      | inl e' =>
        rcases e' with ⟨l, hl, hs, ht⟩
        have hle : l = .eta := by cases l <;> simp [p1DrinIsPin, P1Label.isPin] at he ⊢
        subst hle; subst hs; subst ht
        exact ⟨rfl, rfl, HEq.rfl⟩
      | inr e' => simp [p1DrinIsPin] at he

/-- Existence of a strict `IsWeighted` witness for any Drinfeld extension of `p1DiagQuiver withPin`. -/
lemma p1Drin_exists_weighted (withPin : Bool) {ι : Type}
    (T : ι → @DrinfeldTest R _ 8 (p1DiagQuiver withPin) (p1QD R withPin)) :
    ∃ wt : ∀ {i j : Fin 8}, (@drinQuiver R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) ι T).Hom i j → ℕ,
      @IsWeighted R _ 8 (@drinQuiver R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) ι T) wt
        (@drinData R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) ι T) := by
  letI : Quiver.{0} (Fin 8) := p1DiagQuiver withPin
  haveI : ∀ i j : Fin 8, Finite ((p1DiagQuiver withPin).Hom i j) := fun _ _ ↦ Subtype.finite
  obtain ⟨wt₀, hwt₀⟩ := ordered_weights (p1Data R withPin)
  choose M hM using @exists_drin_weight_bound R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) ι T wt₀
  exact ⟨@drinWt R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) ι T wt₀ M,
    @isWeighted_drinData R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) ι T wt₀ M hwt₀ hM⟩

/-- `p1LocV R true` with pin-preserving differential `dKeep`. -/
abbrev p1LocVKeep (R : Type) [CommRing R] : DifferentialGradedAlgebra.{0, 0} R :=
  letI : Quiver.{0} (Fin 8) :=
    @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)
  (keepData (p1DrinVData R) (p1DrinVIsPin R) (p1DrinV_pinFree R)).algebra

abbrev p1QU (R : Type) [CommRing R] : Quiver.{0} (Fin 8) :=
  @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)

abbrev p1QV (R : Type) [CommRing R] : Quiver.{0} (Fin 8) :=
  @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)

/-- `p1SuccHom R true` preserves `HasPinCount k`. -/
lemma p1SuccHom_hasPinCount (R : Type) [CommRing R] :
    ∀ {k : ℕ} {x : (p1LocV R true).A},
      HasPinCount (Q := p1QV R) (p1DrinVIsPin R) k x →
      ∀ j l, HasPinCount (Q := p1QU R) (p1DrinUIsPin R) k
        (TwistEnd.val (p1SuccDataU R true) ((p1SuccHom R true).toAlgebraHom x) j l) := by
  letI : Quiver.{0} (Fin 8) := p1QU R
  have hmul : ∀ {k₁ k₂} (M₁ M₂ : (TwistEnd.dga (p1SuccDataU R true)).A),
      (∀ j l, HasPinCount (p1DrinUIsPin R) k₁ (TwistEnd.val _ M₁ j l)) →
      (∀ j l, HasPinCount (p1DrinUIsPin R) k₂ (TwistEnd.val _ M₂ j l)) →
      ∀ j l, HasPinCount (p1DrinUIsPin R) (k₁ + k₂) (TwistEnd.val _ (M₁ * M₂) j l) :=
    fun M₁ M₂ h₁ h₂ j l ↦ HasPinCount.sum (s := Finset.univ) fun i _ ↦ (h₁ j i).mul (h₂ i l)
  have hη : ∀ j l, HasPinCount (p1DrinUIsPin R) 1
      (TwistEnd.val (p1SuccDataU R true)
        ((p1SuccHom R true).toAlgebraHom
          (@ofArrow R (Fin 8) _ (p1QV R) 5 4 (Sum.inl ⟨.eta, Or.inl rfl, rfl, rfl⟩))) j l) := by
    intro j l
    have heq := congrArg (fun M ↦ TwistEnd.val (p1SuccDataU R true) M j l) (p1SuccHom_eta R)
    have hV : (p1LocVHom R true).toAlgebraHom (aEta R) =
        @ofArrow R (Fin 8) _ (p1QV R) 5 4 (Sum.inl ⟨.eta, Or.inl rfl, rfl, rfl⟩) :=
      @drinInclAlg_ofArrow R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)
        5 4 ⟨.eta, Or.inl rfl, rfl, rfl⟩
    rw [hV] at heq; rw [heq]
    change HasPinCount (p1DrinUIsPin R) 1
      ((p1LocUHom R true).toAlgebraHom (sVal R (sSingle R .e .h (aEta R)) j l))
    rw [val_sSingle]; split_ifs
    · rw [map_mul, map_mul]
      have h4 : IsPinFree (R := R) (p1DrinUIsPin R) (vertexIdempotent R 4) :=
        HasPinCount.vertexIdempotent (p1DrinUIsPin R) 4
      have h5 : IsPinFree (R := R) (p1DrinUIsPin R) (vertexIdempotent R 5) :=
        HasPinCount.vertexIdempotent (p1DrinUIsPin R) 5
      have h1 : HasPinCount (R := R) (p1DrinUIsPin R) 1
          (@ofArrow R (Fin 8) _ (p1QU R) 5 4 (Sum.inl ⟨.eta, Or.inl rfl, rfl, rfl⟩)) := by
        rw [ofArrow_eq_ofPath]; exact HasPinCount.ofPath _ (by simp [p1DrinUIsPin, p1DrinIsPin])
      have hU4 : (p1LocUHom R true).toAlgebraHom (eP1 (withPin := true) R 4) = vertexIdempotent R 4 :=
        @drinInclAlg_vertexIdempotent R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true) 4
      have hU5 : (p1LocUHom R true).toAlgebraHom (eP1 (withPin := true) R 5) = vertexIdempotent R 5 :=
        @drinInclAlg_vertexIdempotent R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true) 5
      have hUη : (p1LocUHom R true).toAlgebraHom (aEta R) =
          @ofArrow R (Fin 8) _ (p1QU R) 5 4 (Sum.inl ⟨.eta, Or.inl rfl, rfl, rfl⟩) :=
        @drinInclAlg_ofArrow R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)
          5 4 ⟨.eta, Or.inl rfl, rfl, rfl⟩
      rw [hU4, hU5, hUη]
      exact (Nat.add_zero 1) ▸ ((Nat.zero_add 1) ▸ h4.mul h1).mul h5
    · rw [map_zero]; exact HasPinCount.zero (p1DrinUIsPin R) 1
  have hpath : ∀ {a b : Fin 8} (p : @Quiver.Path (Fin 8) (p1QV R) a b) (j l : SuccIdx),
      HasPinCount (p1DrinUIsPin R) (pinCount (Q := p1QV R) (p1DrinVIsPin R) p)
        (TwistEnd.val (p1SuccDataU R true) ((p1SuccHom R true).toAlgebraHom
          (@ofPath R (Fin 8) _ (p1QV R) ⟨a, b, p⟩)) j l) := fun {a} ↦
    @Quiver.Path.rec (Fin 8) (p1QV R) a
      (fun b p ↦ ∀ j l, HasPinCount (p1DrinUIsPin R) (pinCount (Q := p1QV R) (p1DrinVIsPin R) p)
        (TwistEnd.val (p1SuccDataU R true) ((p1SuccHom R true).toAlgebraHom
          (@ofPath R (Fin 8) _ (p1QV R) ⟨a, b, p⟩)) j l))
      (fun j l ↦ by
        rw [← @vertexIdempotent_eq_ofPath R (Fin 8) _ (p1QV R)]
        exact p1SuccHom_idem_isPinFree R a j l)
      (fun {c b} q arr ih j l ↦ by
        have hsp : @ofPath R (Fin 8) _ (p1QV R) ⟨a, b, @Quiver.Path.cons (Fin 8) (p1QV R) a c b q arr⟩ =
            @ofArrow R (Fin 8) _ (p1QV R) c b arr * @ofPath R (Fin 8) _ (p1QV R) ⟨a, c, q⟩ := by
          rw [@ofArrow_eq_ofPath R (Fin 8) _ (p1QV R), @ofPath_mul_ofPath_of_comp R (Fin 8) _ (p1QV R)]; rfl
        rw [hsp, map_mul, @pinCount_cons 8 (p1QV R)]
        by_cases he : p1DrinVIsPin R arr = true
        · rw [ite_eq_left he]
          obtain ⟨hc, hb, hheq⟩ := @UniquePin.uniq 8 (p1QV R) (p1DrinVIsPin R)
            (p1DrinUniquePin (R := R) (p1TestsV R true)) _ _ arr he
          subst hc; subst hb; cases hheq
          exact hmul _ _ hη ih j l
        · have hef : p1DrinVIsPin R arr = false := Bool.eq_false_iff.mpr he
          rw [ite_eq_right he]
          exact hmul _ _ (p1SuccHom_arrow_isPinFree R arr hef) ih j l)
  intro k x hx j l
  refine hasPinCount_induction' (Q := p1QV R) (m := k)
    (fun u ↦ HasPinCount (p1DrinUIsPin R) k
      (TwistEnd.val (p1SuccDataU R true) ((p1SuccHom R true).toAlgebraHom u) j l))
    (by rw [map_zero]; exact HasPinCount.zero (p1DrinUIsPin R) k)
    (fun _ _ ha hb ↦ by rw [map_add]; exact ha.add hb)
    (fun r _ ha ↦ by rw [map_smul]; exact ha.smul r)
    (fun ⟨a, b, p⟩ hp ↦ hp ▸ hpath p j l) hx

/-- Scale the differential of a `SignedCpx R` by `ε : ℤˣ` (preserving `KFlat`). -/
def SignedCpx.scaleD {R : Type} [CommRing R] (X : SignedCpx R) (ε : ℤˣ) : SignedCpx R where
  M := X.M
  gr := X.gr
  d := (ε : ℤ) • X.d
  d_mem m x hx := zsmul_mem (X.d_mem m x hx) _
  d_d x := by
    change (ε : ℤ) • X.d ((ε : ℤ) • X.d x) = 0
    rw [map_zsmul, X.d_d, smul_zero, smul_zero]
  sign := X.sign
  sign_mem := X.sign_mem
  gr_span := X.gr_span

/-- Vertex idempotent `e_v` in `p1LocVKeep R`. -/
abbrev p1Ve (R : Type) [CommRing R] (v : Fin 8) : (p1LocVKeep R).A :=
  @vertexIdempotent R (Fin 8) _ (p1QV R) v

lemma p1Ve_mem (R : Type) [CommRing R] (v : Fin 8) : p1Ve R v ∈ (p1LocVKeep R).grading 0 :=
  @vertexIdempotent_mem_gradeBy_zero R _ (Fin 8) (p1QV R) ℤ _ _ v

lemma p1Ve_idem (R : Type) [CommRing R] (v : Fin 8) : p1Ve R v * p1Ve R v = p1Ve R v :=
  @vertexIdempotent_mul_self R (Fin 8) _ (p1QV R) v

lemma p1Ve_d (R : Type) [CommRing R] (v : Fin 8) : (p1LocVKeep R).d (p1Ve R v) = 0 :=
  @dKeep_vertexIdempotent R _ 8 (p1QV R) (p1DrinVData R) (p1DrinVIsPin R) v

end P1SuccPinSec

end IntegralARC.Crossing
