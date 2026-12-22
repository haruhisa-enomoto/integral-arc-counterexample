/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Kernel.TwistedEnd
public import IntegralARC.Kernel.PairKernel
public import IntegralARC.Kernel.GraphLocalMarks
public import IntegralARC.Kernel.CompactSplit
public import IntegralARC.Kernel.CompactLocalization
public import IntegralARC.Kernel.LocalizeUnit
public import IntegralARC.Kernel.ColumnRestrict
public import IntegralARC.Kernel.Transpose
public import IntegralARC.Kernel.MatrixMorita

/-! # Pair kernels and compact localization lifts for finite twisted complexes

Provides the reusable `PairKernel` and `localCompactImage` bridge for finite strictly weighted
twisted-complex bimodules:
1. `WindowLift.localCompactImage_shift` and `WindowLift.localCompactImage_ext₃`.
2. `idemProj`, `vertexProjTensorIso`, `localCompactImage_restrict_vertex`,
   `localCompactImage_restrict_vertex_of_compactLoc`, `CompactLocalization.exists_cells_local`,
   and `localCompactImage_restrict_twistCol`.
3. `TwistCol.subData` and the graded-opposite dual twisted complex `TwistCol.dualData`.
4. `pairKernel_of_twisted_equiv`, reducing `PairKernel` for a twisted-complex equivalence to the
   right-corner local compact image condition at `φ(e_j) S`.
-/

@[expose] public noncomputable section

namespace IntegralARC.WindowLift

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated ObjectProperty
universe w v u

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D] [LocallySmall.{w} D]
  [HasCoproducts.{w} D] {ι : Type w} {K : ι → D} [∀ i, IsCompactObject.{w} (K i)]

/-- **Local compact images are closed under shifts.** -/
theorem localCompactImage_shift {Y : D} (h : localCompactImage K Y) (n : ℤ) :
    localCompactImage K (Y⟦n⟧) := by
  obtain ⟨F, adj, _, _⟩ := (localObjects K).exists_isTriangulated_leftAdjoint_ι
  let u : F ≅ localize K := Adjunction.leftAdjointUniq adj (Adjunction.ofIsRightAdjoint _)
  obtain ⟨X, hX, ⟨e⟩⟩ := h
  exact ⟨X⟦n⟧, isCompactObject_shift hX n,
    ⟨(u.app (X⟦n⟧)).symm ≪≫ (F.commShiftIso n).app X ≪≫
      (shiftFunctor _ n).mapIso (u.app X ≪≫ e ≪≫ (u.app Y).symm) ≪≫
      ((F.commShiftIso n).app Y).symm ≪≫ u.app (Y⟦n⟧)⟩⟩

/-- **Local compact images are closed under cones.** -/
theorem localCompactImage_ext₃ (T : Triangle D) (hT : T ∈ distTriang D)
    (h₁ : localCompactImage K T.obj₁) (h₂ : localCompactImage K T.obj₂) :
    localCompactImage K T.obj₃ :=
  localCompactImage_ext₂ _ (rot_of_distTriang T hT) h₂ (localCompactImage_shift h₁ 1)

end IntegralARC.WindowLift

namespace IntegralARC.Kernel

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated ObjectProperty
open DifferentialGraded DifferentialGradedModule DifferentialGradedAlgebra
  DifferentialGraded.Bimodule MulOpposite IntegralARC.Lift IntegralARC.WindowLift

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

private lemma negOnePow_eq_of_even_sub {a b : ℤ} (h : Even (a - b)) :
    a.negOnePow = b.negOnePow := by
  rw [show a = (a - b) + b by ring, Int.negOnePow_add, Int.negOnePow_even _ h, one_mul]

private lemma even_mul_sub_one (n : ℤ) : Even (n * (n - 1)) := by
  rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (2 * k - 1), by ring⟩
  · exact ⟨(2 * k + 1) * k, by ring⟩

private lemma negOnePow_sq_val (n : ℤ) : (n.negOnePow : ℤ) * (n.negOnePow : ℤ) = 1 := by
  rw [← Units.val_mul, Int.units_mul_self, Units.val_one]

private def dgIsoOfInv {R : Type} [CommRing R] {A : DifferentialGradedAlgebra.{0, 0} R}
    {X Y : DifferentialGradedModule.{0, 0, 0} A} (f : X ⟶ Y) (g : Y.M →ₗ[R] X.M)
    (hfg : ∀ x, g (f.toFun x) = x) (hgf : ∀ y, f.toFun (g y) = y)
    (hgr : ∀ n y, y ∈ Y.grading n → g y ∈ X.grading n) : X ≅ Y :=
  { hom := f
    inv :=
      { toFun := g
        map_smul := fun y a ↦ by
          have h := f.map_smul (g y) a
          rw [hgf] at h
          rw [← hfg (op a • g y), h]
        map_grading := hgr
        map_d := LinearMap.ext fun y ↦ by
          change g (Y.d y) = X.d (g y)
          have hd := LinearMap.congr_fun f.map_d (g y)
          simp only [LinearMap.comp_apply, hgf] at hd
          rw [← hfg (X.d (g y)), hd] }
    hom_inv_id := DifferentialGradedModule.Hom.ext (LinearMap.ext hfg)
    inv_hom_id := DifferentialGradedModule.Hom.ext (LinearMap.ext hgf) }

section IdemProj

variable {R : Type} [CommRing R]

/-- The right DG `S`-module `e S` cut out by a closed degree-zero idempotent `e ∈ S`. -/
def idemProj (S : DifferentialGradedAlgebra.{0, 0} R) (e : S.A)
    (he0 : e ∈ S.grading 0) (hei : e * e = e) (hed : S.d e = 0) :
    DifferentialGradedModule.{0, 0, 0} S :=
  colModule S (Pos := PUnit) (ε := fun _ ↦ e) (fun _ ↦ he0) (fun _ ↦ hei) (fun _ ↦ hed)

private lemma lact_regular_any {A S : DifferentialGradedAlgebra.{0, 0} R} (φ : A.Hom S)
    (a : A.A) (s : S.A) : lact (regular φ) a s = (φ.toAlgebraHom a * s : S.A) := by
  induction a using DirectSum.Decomposition.inductionOn A.grading with
  | zero => simp only [lact, map_zero, zero_mul]; rfl
  | add x y hx hy =>
    simp only [lact, map_add, add_mul] at hx hy ⊢; exact congrArg₂ (· + ·) hx hy
  | homogeneous x => exact lact_regular φ x s

private lemma vertexProjTensor_mem (B : FiniteDirectedDGA R)
    {S : DifferentialGradedAlgebra.{0, 0} R} (φ : B.toDGA.Hom S) (j : Fin B.numVertices)
    (z : (tensorObj (regular φ) (B.vertexProj j)).M) :
    φ.toAlgebraHom (B.idem j) * (show S.A from (tensorRegularIso (regular φ)).val.hom.toFun
        (((tensorCompFunctor (regular φ)).map (B.vertexProjIncl j)).toFun z)) =
      (show S.A from (tensorRegularIso (regular φ)).val.hom.toFun
        (((tensorCompFunctor (regular φ)).map (B.vertexProjIncl j)).toFun z)) := by
  let u : (tensorObj (regular φ) (B.vertexProj j)).M →ₗ[R] S.A :=
    (tensorRegularIso (regular φ)).val.hom.toFun ∘ₗ
      ((tensorCompFunctor (regular φ)).map (B.vertexProjIncl j)).toFun
  suffices LinearMap.mulLeft R (φ.toAlgebraHom (B.idem j)) ∘ₗ u = u from LinearMap.congr_fun this z
  refine tensorObj_linearMap_ext (regular φ) (B.vertexProj j) _ _ fun x (s : S.A) ↦ ?_
  have hmp : ((tensorCompFunctor (regular φ)).map (B.vertexProjIncl j)).toFun (pureT (J := regular φ) _ x s) =
      pureT (J := regular φ) (regularModule B.toDGA) x.1 s :=
    tensorMap_pure (J := regular φ) (B.vertexProjIncl j) x s
  have hp : (show S.A from (tensorRegularIso (regular φ)).val.hom.toFun (pureT _ x.1 s)) =
      lact (regular φ) x.1 s := (tensorRegularIso (regular φ)).property x.1 s
  change φ.toAlgebraHom (B.idem j) * (show S.A from (tensorRegularIso (regular φ)).val.hom.toFun
      (((tensorCompFunctor (regular φ)).map (B.vertexProjIncl j)).toFun (pureT _ x s))) =
    (show S.A from (tensorRegularIso (regular φ)).val.hom.toFun
      (((tensorCompFunctor (regular φ)).map (B.vertexProjIncl j)).toFun (pureT _ x s)))
  rw [hmp, hp, lact_regular_any φ x.1 s, ← mul_assoc, ← map_mul, x.2]

/-- Strict isomorphism `(e_j B) ⊗_B S ≅ φ(e_j) S`. -/
theorem vertexProjTensor_strictIso (B : FiniteDirectedDGA R)
    {S : DifferentialGradedAlgebra.{0, 0} R} (φ : B.toDGA.Hom S) (j : Fin B.numVertices) :
    Nonempty (tensorObj (regular φ) (B.vertexProj j) ≅
      idemProj S (φ.toAlgebraHom (B.idem j)) (φ.map_grading 0 _ (B.idem_deg0 j))
        (by rw [← map_mul, B.idem_self]) (by rw [← φ.map_d, B.idem_d, map_zero])) := by
  let e : S.A := φ.toAlgebraHom (B.idem j)
  have he0 : e ∈ S.grading 0 := φ.map_grading 0 _ (B.idem_deg0 j)
  have hei : e * e = e := by simp only [e, ← map_mul, B.idem_self]
  have hed : S.d e = 0 := by simp only [e, ← φ.map_d, B.idem_d, map_zero]
  let P := idemProj S e he0 hei hed
  let cv := colV S (fun _ : PUnit ↦ he0) (fun _ : PUnit ↦ hei) (fun _ : PUnit ↦ hed)
  let base : tensorObj (regular φ) (B.vertexProj j) ⟶ regularModule S :=
    ((tensorCompFunctor (regular φ)).map (B.vertexProjIncl j)) ≫
      (tensorRegularIso (regular φ)).val.hom
  let fwd : tensorObj (regular φ) (B.vertexProj j) ⟶ P :=
    { toFun :=
        { toFun := fun z ↦ (⟨fun _ ↦ (show S.A from base.toFun z),
            fun _ ↦ vertexProjTensor_mem B φ j z⟩ : colSub S (fun _ : PUnit ↦ e))
          map_add' := fun x y ↦ colV_ext S _ _ _ (funext fun _ ↦ map_add base.toFun x y)
          map_smul' := fun c x ↦ colV_ext S _ _ _ (funext fun _ ↦ map_smul base.toFun c x) }
      map_smul := fun z s ↦ colV_ext S _ _ _ (funext fun _ ↦ base.map_smul z s)
      map_grading := fun n z hz _ ↦ base.map_grading n z hz
      map_d := LinearMap.ext fun z ↦ colV_ext S _ _ _ (funext fun _ ↦
        LinearMap.congr_fun base.map_d z) }
  let incl : P ⟶ regularModule S :=
    { toFun := ⟨⟨fun y ↦ cv y PUnit.unit, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
      map_smul := fun _ _ ↦ rfl
      map_grading := fun _ _ hy ↦ hy PUnit.unit
      map_d := rfl }
  let bwd : P ⟶ tensorObj (regular φ) (B.vertexProj j) :=
    incl ≫ (tensorRegularIso (regular φ)).val.inv ≫
      (tensorCompFunctor (regular φ)).map (B.vertexProjProj j)
  refine ⟨⟨fwd, bwd, ?_, ?_⟩⟩
  · have hfi : fwd ≫ incl = base := rfl
    have hcomp : fwd ≫ bwd =
        (tensorCompFunctor (regular φ)).map (B.vertexProjIncl j ≫ B.vertexProjProj j) := by
      dsimp only [bwd, base]
      erw [← Category.assoc, hfi, Category.assoc, Iso.hom_inv_id_assoc]
      exact (Functor.map_comp (tensorCompFunctor (regular φ)) (B.vertexProjIncl j) (B.vertexProjProj j)).symm
    erw [hcomp, B.vertexProjIncl_comp_proj]
    exact (tensorCompFunctor (regular φ)).map_id (B.vertexProj j)
  · apply DifferentialGradedModule.Hom.ext; apply LinearMap.ext; intro y
    apply colV_ext; funext p
    have hact : ∀ w : (tensorObj (regular φ) (regularModule B.toDGA)).M,
        (show S.A from base.toFun
          (((tensorCompFunctor (regular φ)).map (B.vertexProjProj j)).toFun w)) =
          e * (show S.A from (tensorRegularIso (regular φ)).val.hom.toFun w) := fun w ↦ by
      let lhs : (tensorObj (regular φ) (regularModule B.toDGA)).M →ₗ[R] S.A :=
        base.toFun ∘ₗ ((tensorCompFunctor (regular φ)).map (B.vertexProjProj j)).toFun
      let rhs : (tensorObj (regular φ) (regularModule B.toDGA)).M →ₗ[R] S.A :=
        LinearMap.mulLeft R e ∘ₗ (tensorRegularIso (regular φ)).val.hom.toFun
      suffices lhs = rhs from LinearMap.congr_fun this w
      refine tensorObj_linearMap_ext (regular φ) (regularModule B.toDGA) _ _ fun a (s : S.A) ↦ ?_
      let px : (B.vertexProj j).M := ⟨B.idem j * a, by change B.idem j * (B.idem j * a) = _; rw [← mul_assoc, B.idem_self]⟩
      have hmp1 : ((tensorCompFunctor (regular φ)).map (B.vertexProjProj j)).toFun
          (pureT (J := regular φ) (regularModule B.toDGA) a s) =
          pureT (J := regular φ) (B.vertexProj j) px s :=
        tensorMap_pure (J := regular φ) (B.vertexProjProj j) a s
      have hmp2 : ((tensorCompFunctor (regular φ)).map (B.vertexProjIncl j)).toFun
          (pureT (J := regular φ) (B.vertexProj j) px s) =
          pureT (J := regular φ) (regularModule B.toDGA) (B.idem j * a) s :=
        tensorMap_pure (J := regular φ) (B.vertexProjIncl j) px s
      have h1 : (show S.A from (tensorRegularIso (regular φ)).val.hom.toFun
          (pureT _ (B.idem j * a) s)) = lact (regular φ) (B.idem j * a) s :=
        (tensorRegularIso (regular φ)).property (B.idem j * a) s
      have h2 : (show S.A from (tensorRegularIso (regular φ)).val.hom.toFun (pureT _ a s)) =
          lact (regular φ) a s := (tensorRegularIso (regular φ)).property a s
      change (show S.A from (tensorRegularIso (regular φ)).val.hom.toFun
          (((tensorCompFunctor (regular φ)).map (B.vertexProjIncl j)).toFun
            (((tensorCompFunctor (regular φ)).map (B.vertexProjProj j)).toFun (pureT _ a s)))) =
        e * (show S.A from (tensorRegularIso (regular φ)).val.hom.toFun (pureT _ a s))
      rw [hmp1, hmp2, h1, h2, lact_regular_any φ (B.idem j * a) s, lact_regular_any φ a s,
        map_mul, mul_assoc]
    change (show S.A from base.toFun (((tensorCompFunctor (regular φ)).map (B.vertexProjProj j)).toFun
      ((tensorRegularIso (regular φ)).val.inv.toFun (cv y PUnit.unit)))) = cv y p
    rw [hact]
    have hinv : (show S.A from (tensorRegularIso (regular φ)).val.hom.toFun
        ((tensorRegularIso (regular φ)).val.inv.toFun (cv y PUnit.unit))) = cv y PUnit.unit :=
      LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun
        (tensorRegularIso (regular φ)).val.inv_hom_id) _
    rw [hinv, show p = PUnit.unit from rfl]
    exact colV_mem S _ _ _ y PUnit.unit

/-- **Derived extension of a vertex projective along a DG algebra map.** -/
def vertexProjTensorIso (B : FiniteDirectedDGA R) {S : DifferentialGradedAlgebra.{0, 0} R}
    (φ : B.toDGA.Hom S) (j : Fin B.numVertices) :
    (derivedTensorFunctor (regular φ)).obj ((toDerivedCategory' B.toDGA).obj (B.vertexProj j)) ≅
      (toDerivedCategory' S).obj (idemProj S (φ.toAlgebraHom (B.idem j))
        (φ.map_grading 0 _ (B.idem_deg0 j))
        (by rw [← map_mul, B.idem_self]) (by rw [← φ.map_d, B.idem_d, map_zero])) :=
  tensorDerivedIso (regular φ)
      (FiniteDirectedDGA.HasFiniteVertexCell.vertexProj j).leftOrthogonal_acyclic ≪≫
    (toDerivedCategory' S).mapIso (vertexProjTensor_strictIso B φ j).some

/-- **Restriction of a vertex idempotent projective lies in the local compact image.** -/
theorem localCompactImage_restrict_vertex (B : FiniteDirectedDGA R)
    {S : DifferentialGradedAlgebra.{0, 0} R} (φ : B.toDGA.Hom S) (hφ : IsHomologicalEpi φ)
    {ι : Type} (K : ι → derivedCategory' B.toDGA) [∀ i, IsCompactObject.{0} (K i)]
    (hL : ∀ Y, localObjects K Y → ∃ Z, Nonempty ((derivedRestriction φ).obj Z ≅ Y))
    (j : Fin B.numVertices) :
    localCompactImage K ((derivedRestriction φ).obj
      ((toDerivedCategory' S).obj (idemProj S (φ.toAlgebraHom (B.idem j))
        (φ.map_grading 0 _ (B.idem_deg0 j))
        (by rw [← map_mul, B.idem_self]) (by rw [← φ.map_d, B.idem_d, map_zero])))) := by
  let adj := derivedTensorFunctor_adj_derivedRestriction φ
  have : IsIso adj.counit := hφ
  let P := (toDerivedCategory' B.toDGA).obj (B.vertexProj j)
  have hP : IsCompactObject.{0} P :=
    (FiniteDirectedDGA.HasFiniteVertexCell.vertexProj j).isCompactObject
  have : IsIso ((localize K).map (adj.unit.app P)) := isIso_localize_unit K adj hL P
  exact localCompactImage_of_iso ((derivedRestriction φ).mapIso (vertexProjTensorIso B φ j))
    ⟨P, hP, ⟨asIso ((localize K).map (adj.unit.app P))⟩⟩

/-- Extract finite cell test representatives together with the local-object characterization and
vanishing of their derived extensions from a `CompactLocalization`. -/
theorem CompactLocalization.exists_cells_local [IsDomain R] [IsPrincipalIdealRing R]
    {D : FiniteDirectedDGA R} {S : DifferentialGradedAlgebra.{0, 0} R}
    {f : D.toDGA.Hom S} (h : CompactLocalization f) :
    ∃ (ι : Type) (T : ι → DifferentialGradedModule.{0, 0, 0} D.toDGA)
      (hc : ∀ i, D.HasFiniteVertexCell (T i)),
      letI : ∀ i, IsCompactObject.{0} ((toDerivedCategory' D.toDGA).obj (T i)) :=
        fun i ↦ (hc i).isCompactObject
      let K := fun i ↦ (toDerivedCategory' D.toDGA).obj (T i)
      (∀ Y, localObjects K Y → ∃ Z, Nonempty ((derivedRestriction f).obj Z ≅ Y)) ∧
      ∀ i, IsZero ((derivedTensorFunctor (regular f)).obj (K i)) := by
  obtain ⟨ι, U, hu, H⟩ := h.family
  choose T hc e using fun i ↦ D.exists_finiteVertexCell_of_compact (U i) (hu i)
  refine ⟨ι, T, hc, ?_⟩
  let K := fun i ↦ (toDerivedCategory' D.toDGA).obj (T i)
  have : ∀ i, IsCompactObject.{0} (K i) := fun i ↦ (hc i).isCompactObject
  have hK (Y) : (∀ i, ShiftOrthogonal (K i) Y) ↔
      ∃ Z, Nonempty ((derivedRestriction f).obj Z ≅ Y) :=
    (show (∀ i, ShiftOrthogonal (K i) Y) ↔ ∀ i, ShiftOrthogonal (U i) Y from
      ⟨fun a i ↦ (a i).iso (e i).some (Iso.refl _),
       fun a i ↦ (a i).iso (e i).some.symm (Iso.refl _)⟩).trans (H Y)
  exact ⟨fun Y hY ↦ (hK Y).mp ((localObjects_iff K Y).mp hY), (kernels h.epi this hK).killed⟩

/-- `localCompactImage_restrict_vertex` phrased with a `CompactLocalization` witness. -/
theorem localCompactImage_restrict_vertex_of_compactLoc (B : FiniteDirectedDGA R)
    {S : DifferentialGradedAlgebra.{0, 0} R} (φ : B.toDGA.Hom S) (hφ : CompactLocalization φ)
    {ι : Type} (K : ι → derivedCategory' B.toDGA) [∀ i, IsCompactObject.{0} (K i)]
    (hL : ∀ Y, localObjects K Y → ∃ Z, Nonempty ((derivedRestriction φ).obj Z ≅ Y))
    (j : Fin B.numVertices) :
    localCompactImage K ((derivedRestriction φ).obj
      ((toDerivedCategory' S).obj (idemProj S (φ.toAlgebraHom (B.idem j))
        (φ.map_grading 0 _ (B.idem_deg0 j))
        (by rw [← map_mul, B.idem_self]) (by rw [← φ.map_d, B.idem_d, map_zero])))) :=
  localCompactImage_restrict_vertex B φ hφ.epi K hL j

end IdemProj

section DualAndSubData

variable {R : Type} [CommRing R]

namespace TwistCol

/-- Restrict `TwistCol.Data` to a subtype with no incoming differentials from outside. -/
def subData {S : DifferentialGradedAlgebra.{0, 0} R} {α : Type} [Fintype α]
    (T : Data S α) (P : α → Prop) [DecidablePred P]
    (hP : ∀ j i, P j → ¬P i → T.δ j i = 0) : Data S (Subtype P) where
  deg j := T.deg j.1
  f j := T.f j.1
  f_mem j := T.f_mem j.1
  f_idem j := T.f_idem j.1
  f_d j := T.f_d j.1
  δ j i := T.δ j.1 i.1
  δ_mem j i := T.δ_mem j.1 i.1
  δ_left j i := T.δ_left j.1 i.1
  δ_right j i := T.δ_right j.1 i.1
  mc j l := by
    rw [← T.mc j.1 l.1]; congr 1
    refine (Finset.sum_subtype (Finset.univ.filter P) (p := P) (fun _ ↦ by simp)
      (fun q ↦ T.δ j.1 q * T.δ q l.1)).symm.trans ?_
    refine Finset.sum_subset (Finset.filter_subset _ _) fun q _ hq ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    rw [hP j.1 q j.2 hq, zero_mul]

/-- The graded-opposite dual twisted complex data of `T : TwistCol.Data S α`, over
`oppAlgebra S`. -/
def dualData {S : DifferentialGradedAlgebra.{0, 0} R} {α : Type} [Fintype α]
    (T : Data S α) : Data (oppAlgebra S) α where
  deg i := -T.deg i
  f i := rev S (T.f i)
  f_mem i := (rev_mem S 0 _).mpr (T.f_mem i)
  f_idem i := by rw [rev_mul_right S (T.f_mem i), T.f_idem]
  f_d i := by rw [← rev_d, T.f_d, map_zero]
  δ i j := -(((T.deg i * (1 + T.deg j)).negOnePow : ℤ) • rev S (T.δ j i))
  δ_mem i j := Submodule.neg_mem _ (zsmul_mem ((rev_mem S _ _).mpr
    (by have h := T.δ_mem j i; convert h using 2; ring)) _)
  δ_left i j := by rw [mul_neg, mul_smul_comm, rev_mul_right S (T.f_mem i), T.δ_right]
  δ_right i j := by rw [neg_mul, smul_mul_assoc, rev_mul_left S (T.f_mem j), T.δ_left]
  mc i l := by
    have hterm : ∀ j,
        (-(((T.deg i * (1 + T.deg j)).negOnePow : ℤ) • rev S (T.δ j i))) *
        (-(((T.deg j * (1 + T.deg l)).negOnePow : ℤ) • rev S (T.δ l j))) =
        (((1 + T.deg i * T.deg l + T.deg l).negOnePow : ℤ)) • rev S (T.δ l j * T.δ j i) := by
      intro j
      rw [neg_mul_neg, smul_mul_assoc, mul_smul_comm, smul_smul,
        rev_mul S (T.δ_mem l j) (T.δ_mem j i), Units.smul_def, smul_smul]
      congr 1; simp only [← Units.val_mul, ← Int.negOnePow_add]; congr 1
      obtain ⟨k, hk⟩ := even_mul_sub_one (T.deg j)
      exact negOnePow_eq_of_even_sub
        ⟨T.deg i + T.deg i * T.deg j + T.deg j * T.deg l - T.deg i * T.deg l - T.deg l - k,
          by linarith⟩
    have hdiff : ((-T.deg i).negOnePow : ℤ) • (oppAlgebra S).d
        (-(((T.deg i * (1 + T.deg l)).negOnePow : ℤ) • rev S (T.δ l i))) =
        (((1 + T.deg i * T.deg l + T.deg l).negOnePow : ℤ)) •
          rev S (((T.deg l).negOnePow : ℤ) • S.d (T.δ l i)) := by
      rw [map_neg, map_zsmul, ← rev_d, smul_neg, smul_smul, map_zsmul, smul_smul, ← neg_smul]
      congr 1
      have hl : (1 + T.deg i * T.deg l + T.deg l).negOnePow * (T.deg l).negOnePow =
          (1 + T.deg i * T.deg l).negOnePow := by
        rw [← Int.negOnePow_add]; exact negOnePow_eq_of_even_sub ⟨T.deg l, by ring⟩
      have hr : -((-T.deg i).negOnePow * (T.deg i * (1 + T.deg l)).negOnePow) =
          (1 + T.deg i * T.deg l).negOnePow := by
        rw [← neg_one_mul, ← Int.negOnePow_one, ← Int.negOnePow_add, ← Int.negOnePow_add]
        exact negOnePow_eq_of_even_sub ⟨0, by ring⟩
      exact_mod_cast (congrArg Units.val (hr.trans hl.symm))
    simp_rw [hterm]
    rw [hdiff, ← Finset.smul_sum, ← map_sum, ← smul_add, ← map_add, T.mc l i, map_zero, smul_zero]

end TwistCol

end DualAndSubData

section TwistColLift

variable {R : Type} [CommRing R]

/-- **Induction over finite strictly weighted twisted complexes.** A property of objects of the
derived category which holds for zero objects and is closed under isomorphisms, shifts and
extensions holds for a twisted complex as soon as it holds for its vertex projectives. -/
theorem twistCol_property_of_idem {S : DifferentialGradedAlgebra.{0, 0} R}
    (P : ObjectProperty (derivedCategory' S))
    (hzero : ∀ {X : derivedCategory' S}, IsZero X → P X)
    (hiso : ∀ {X Y : derivedCategory' S}, (X ≅ Y) → P X → P Y)
    (hsh : ∀ (X : derivedCategory' S) (n : ℤ), P X → P (X⟦n⟧))
    (hext : ∀ T : Triangle (derivedCategory' S), T ∈ distTriang (derivedCategory' S) →
      P T.obj₁ → P T.obj₃ → P T.obj₂)
    {m : ℕ} :
    ∀ {α : Type} [Fintype α] [DecidableEq α] (_ : Fintype.card α = m)
      (T : TwistCol.Data S α) (w : α → ℕ) (_ : ∀ j i, T.δ j i ≠ 0 → w j < w i)
      (_ : ∀ i, P ((toDerivedCategory' S).obj
        (idemProj S (T.f i) (T.f_mem i) (T.f_idem i) (T.f_d i)))),
      P ((toDerivedCategory' S).obj (TwistCol.module T)) := by
  induction m with
  | zero =>
    intro α _ _ hcard T _ _ _
    have : IsEmpty α := Fintype.card_eq_zero_iff.mp hcard
    refine hzero ((toDerivedCategory' S).map_isZero ?_)
    rw [IsZero.iff_id_eq_zero]
    exact DifferentialGradedModule.Hom.ext (LinearMap.ext fun _ ↦
      TwistCol.ent_ext T (funext fun i ↦ IsEmpty.elim' inferInstance i))
  | succ m ih =>
    intro α _ _ hcard T w hw hvert
    have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ w Finset.univ_nonempty
    have htop : ∀ j : α, T.δ i₀ j = 0 := fun j ↦ by
      by_contra hne; have := hw i₀ j hne; have := hi₀ j (Finset.mem_univ j); omega
    have hcard' : Fintype.card { j : α // j ≠ i₀ } = m := by
      rw [Fintype.card_subtype_compl, show Fintype.card { x // x = i₀ } = 1 from Fintype.card_unique,
        hcard]; omega
    let T'' : TwistCol.Data S { j : α // j ≠ i₀ } :=
        { deg := fun j ↦ T.deg j.1, f := fun j ↦ T.f j.1, f_mem := fun j ↦ T.f_mem j.1,
          f_idem := fun j ↦ T.f_idem j.1, f_d := fun j ↦ T.f_d j.1,
          δ := fun j i ↦ T.δ j.1 i.1, δ_mem := fun j i ↦ T.δ_mem j.1 i.1,
          δ_left := fun j i ↦ T.δ_left j.1 i.1, δ_right := fun j i ↦ T.δ_right j.1 i.1,
          mc := fun j l ↦ by
            rw [← T.mc j.1 l.1]; congr 1
            refine (Finset.sum_subtype (Finset.univ.filter fun q : α ↦ q ≠ i₀)
              (p := fun q ↦ q ≠ i₀) (fun _ ↦ by simp) (fun q ↦ T.δ j.1 q * T.δ q l.1)).symm.trans ?_
            refine Finset.sum_subset (Finset.filter_subset _ _) fun q _ hq ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hq
            subst hq; rw [htop, mul_zero] }
    let ih_res := ih hcard' T'' (fun j ↦ w j.1) (fun j i h ↦ hw j.1 i.1 h) (fun j ↦ hvert j.1)
    let Q₀ := idemProj S (T.f i₀) (T.f_mem i₀) (T.f_idem i₀) (T.f_d i₀)
    let Q := DifferentialGradedModule.shift Q₀ (-T.deg i₀)
    let fMap : TwistCol.module T'' ⟶ TwistCol.module T :=
      { toFun :=
          { toFun := fun x ↦ (⟨fun j ↦ if h : j = i₀ then 0 else TwistCol.ent T'' x ⟨j, h⟩,
              fun j ↦ by dsimp only; split_ifs with h; exact mul_zero _; exact TwistCol.f_ent T'' x ⟨j, h⟩⟩ :
              TwistCol.sub T)
            map_add' := fun x y ↦ TwistCol.ent_ext T (funext fun j ↦ by
              change (if h : j = i₀ then (0 : S.A) else TwistCol.ent T'' x ⟨j, h⟩ + TwistCol.ent T'' y ⟨j, h⟩) =
                (if h : j = i₀ then 0 else TwistCol.ent T'' x ⟨j, h⟩) +
                  (if h : j = i₀ then 0 else TwistCol.ent T'' y ⟨j, h⟩)
              split_ifs <;> simp)
            map_smul' := fun c x ↦ TwistCol.ent_ext T (funext fun j ↦ by
              change (if h : j = i₀ then (0 : S.A) else c • TwistCol.ent T'' x ⟨j, h⟩) =
                c • (if h : j = i₀ then 0 else TwistCol.ent T'' x ⟨j, h⟩)
              split_ifs <;> simp) }
        map_smul := fun x s ↦ TwistCol.ent_ext T (funext fun j ↦ by
          change (if h : j = i₀ then (0 : S.A) else TwistCol.ent T'' x ⟨j, h⟩ * s) =
            (if h : j = i₀ then 0 else TwistCol.ent T'' x ⟨j, h⟩) * s
          split_ifs <;> simp)
        map_grading := fun n x hx j ↦ by
          change (if h : j = i₀ then (0 : S.A) else TwistCol.ent T'' x ⟨j, h⟩) ∈ _
          split_ifs with h; exact Submodule.zero_mem _; exact hx ⟨j, h⟩
        map_d := LinearMap.ext fun x ↦ TwistCol.ent_ext T (funext fun j ↦ by
          change (if h : j = i₀ then (0 : S.A) else TwistCol.ent T'' ((TwistCol.module T'').d x) ⟨j, h⟩) =
            ∑ i, T.δ j i * (if h : i = i₀ then 0 else TwistCol.ent T'' x ⟨i, h⟩) +
              TwistCol.sgn T j • S.d (if h : j = i₀ then 0 else TwistCol.ent T'' x ⟨j, h⟩)
          have hsum : ∑ i, T.δ j i * (if h : i = i₀ then 0 else TwistCol.ent T'' x ⟨i, h⟩) =
              ∑ i : { i : α // i ≠ i₀ }, T.δ j i.1 * TwistCol.ent T'' x i := by
            rw [← Finset.sum_subset (Finset.filter_subset (fun i : α ↦ i ≠ i₀) Finset.univ)]
            · rw [Finset.sum_subtype (Finset.univ.filter fun i : α ↦ i ≠ i₀) (p := fun i ↦ i ≠ i₀)
                (fun _ ↦ by simp) (fun i ↦ T.δ j i * if h : i = i₀ then 0 else TwistCol.ent T'' x ⟨i, h⟩)]
              exact Finset.sum_congr rfl fun i _ ↦ by rw [dite_eq_right i.2]
            · intro i _ hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
              rw [dite_eq_left hi, mul_zero]
          split_ifs with hj
          · subst hj; simp only [htop, zero_mul, Finset.sum_const_zero, map_zero, smul_zero, add_zero]
          · rw [hsum, TwistCol.ent_d] ) }
    let hfm : ∀ _ : PUnit, T.f i₀ ∈ S.grading 0 := fun _ ↦ T.f_mem i₀
    let hfi' : ∀ _ : PUnit, T.f i₀ * T.f i₀ = T.f i₀ := fun _ ↦ T.f_idem i₀
    let hfd : ∀ _ : PUnit, S.d (T.f i₀) = 0 := fun _ ↦ T.f_d i₀
    let gMap : TwistCol.module T ⟶ Q :=
      { toFun := ⟨⟨fun x ↦ (⟨fun _ ↦ TwistCol.ent T x i₀, fun _ ↦ TwistCol.f_ent T x i₀⟩ :
            colSub S (fun _ : PUnit ↦ T.f i₀)),
          fun _ _ ↦ colV_ext S hfm hfi' hfd (funext fun _ ↦ rfl)⟩,
          fun _ _ ↦ colV_ext S hfm hfi' hfd (funext fun _ ↦ rfl)⟩
        map_smul := fun _ _ ↦ colV_ext S hfm hfi' hfd (funext fun _ ↦ rfl)
        map_grading := fun n x hx _ ↦ by
          change TwistCol.ent T x i₀ ∈ S.grading (n + -T.deg i₀)
          rw [← sub_eq_add_neg]; exact hx i₀
        map_d := LinearMap.ext fun x ↦ colV_ext S hfm hfi' hfd (funext fun _ ↦ by
          change ∑ i, T.δ i₀ i * TwistCol.ent T x i + TwistCol.sgn T i₀ • S.d (TwistCol.ent T x i₀) =
            ((-T.deg i₀).negOnePow : ℤ) • S.d (TwistCol.ent T x i₀)
          simp only [htop, zero_mul, Finset.sum_const_zero, zero_add, TwistCol.sgn, Int.negOnePow_neg]) }
    let rMap : GradedHom (TwistCol.module T) (TwistCol.module T'') :=
      { toFun := ⟨⟨fun x ↦ (⟨fun j ↦ TwistCol.ent T x j.1, fun j ↦ TwistCol.f_ent T x j.1⟩ :
            TwistCol.sub T''), fun _ _ ↦ TwistCol.ent_ext T'' rfl⟩, fun _ _ ↦ TwistCol.ent_ext T'' rfl⟩
        map_smul := fun _ _ ↦ TwistCol.ent_ext T'' rfl
        map_grading := fun _ _ hx j ↦ hx j.1 }
    let sMap : GradedHom Q (TwistCol.module T) :=
      { toFun :=
          { toFun := fun y ↦ (⟨fun j ↦ if j = i₀ then colV S hfm hfi' hfd y PUnit.unit else 0,
              fun j ↦ by dsimp only; split_ifs with h; subst h; exact colV_mem S hfm hfi' hfd y PUnit.unit; exact mul_zero _⟩ :
              TwistCol.sub T)
            map_add' := fun y₁ y₂ ↦ TwistCol.ent_ext T (funext fun j ↦ by
              change (if j = i₀ then colV S hfm hfi' hfd y₁ PUnit.unit + colV S hfm hfi' hfd y₂ PUnit.unit else 0) =
                (if j = i₀ then colV S hfm hfi' hfd y₁ PUnit.unit else 0) +
                  (if j = i₀ then colV S hfm hfi' hfd y₂ PUnit.unit else 0)
              split_ifs <;> simp)
            map_smul' := fun c y ↦ TwistCol.ent_ext T (funext fun j ↦ by
              change (if j = i₀ then c • colV S hfm hfi' hfd y PUnit.unit else 0) =
                c • (if j = i₀ then colV S hfm hfi' hfd y PUnit.unit else 0)
              split_ifs <;> simp) }
        map_smul := fun y s ↦ TwistCol.ent_ext T (funext fun j ↦ by
          change (if j = i₀ then colV S hfm hfi' hfd y PUnit.unit * s else 0) =
            (if j = i₀ then colV S hfm hfi' hfd y PUnit.unit else 0) * s
          split_ifs <;> simp)
        map_grading := fun n y hy j ↦ by
          change (if j = i₀ then colV S hfm hfi' hfd y PUnit.unit else 0) ∈ _
          split_ifs with h
          · subst h; have h' : colV S hfm hfi' hfd y PUnit.unit ∈ S.grading (n + -T.deg j) := hy PUnit.unit
            rwa [← sub_eq_add_neg] at h'
          · exact Submodule.zero_mem _ }
    have hrf : ∀ x, rMap.toFun (fMap.toFun x) = x := fun x ↦
      TwistCol.ent_ext T'' (funext fun j ↦ dite_eq_right j.2)
    have hgs : ∀ y, gMap.toFun (sMap.toFun y) = y := fun y ↦
      colV_ext S hfm hfi' hfd (funext fun p ↦ by
        rw [show p = PUnit.unit from rfl]
        change (if i₀ = i₀ then colV S hfm hfi' hfd y PUnit.unit else 0) = _; rw [ite_eq_left rfl])
    have hses : IsAdmissibleShortExact fMap gMap :=
      { injective := fun x₁ x₂ h ↦ by rw [← hrf x₁, ← hrf x₂, h]
        surjective := fun y ↦ ⟨sMap.toFun y, hgs y⟩
        exact := by
          ext x; simp only [LinearMap.mem_range, LinearMap.mem_ker]; constructor
          · rintro ⟨z, rfl⟩; exact colV_ext S hfm hfi' hfd (funext fun _ ↦ dite_eq_left rfl)
          · intro hx; refine ⟨rMap.toFun x, TwistCol.ent_ext T (funext fun j ↦ ?_)⟩
            change (if h : j = i₀ then 0 else TwistCol.ent T x j) = TwistCol.ent T x j
            split_ifs with h
            · subst h; exact (congrArg (fun z ↦ colV S hfm hfi' hfd z PUnit.unit) hx).symm
            · rfl
        admissibleMono := ⟨rMap, hrf⟩
        admissibleEpi := ⟨sMap, hgs⟩ }
    have hQ : P ((toDerivedCategory' S).obj Q) :=
      hiso (((toDerivedCategory' S).commShiftIso (-T.deg i₀)).app Q₀).symm (hsh _ (-T.deg i₀) (hvert i₀))
    exact hext _ ((quasiIsomorphisms' S).Q.map_distinguished _
      (associatedTriangle_mem_distTriang S fMap gMap hses)) ih_res hQ

private lemma localCompactImage_restrict_twistCol_of_idem
    {A S : DifferentialGradedAlgebra.{0, 0} R} (φ : A.Hom S)
    {ι : Type} (K : ι → derivedCategory' A) [∀ i, IsCompactObject.{0} (K i)]
    {α : Type} [Fintype α] [DecidableEq α]
    (T : TwistCol.Data S α) (w : α → ℕ) (hw : ∀ j i, T.δ j i ≠ 0 → w j < w i)
    (hvert : ∀ i, localCompactImage K ((derivedRestriction φ).obj
      ((toDerivedCategory' S).obj (idemProj S (T.f i) (T.f_mem i) (T.f_idem i) (T.f_d i))))) :
    localCompactImage K ((derivedRestriction φ).obj
      ((toDerivedCategory' S).obj (TwistCol.module T))) :=
  twistCol_property_of_idem (fun X ↦ localCompactImage K ((derivedRestriction φ).obj X))
    (fun hX ↦ localCompactImage_of_isZero ((derivedRestriction φ).map_isZero hX))
    (fun e hX ↦ localCompactImage_of_iso ((derivedRestriction φ).mapIso e) hX)
    (fun X n hX ↦ localCompactImage_of_iso (((derivedRestriction φ).commShiftIso n).app X).symm
      (localCompactImage_shift hX n))
    (fun T hT h₁ h₃ ↦ localCompactImage_ext₂ _ ((derivedRestriction φ).map_distinguished T hT) h₁ h₃)
    rfl T w hw hvert

/-- **Restriction of a strictly weighted finite twisted complex at vertex idempotents lies in the
local compact image.** -/
theorem localCompactImage_restrict_twistCol (B : FiniteDirectedDGA R)
    {S : DifferentialGradedAlgebra.{0, 0} R} (φ : B.toDGA.Hom S) (hφ : IsHomologicalEpi φ)
    {ι : Type} (K : ι → derivedCategory' B.toDGA) [∀ i, IsCompactObject.{0} (K i)]
    (hL : ∀ Y, localObjects K Y → ∃ Z, Nonempty ((derivedRestriction φ).obj Z ≅ Y))
    {α : Type} [Fintype α] [DecidableEq α] (T : TwistCol.Data S α)
    (w : α → ℕ) (hw : ∀ j i, T.δ j i ≠ 0 → w j < w i)
    (u : α → Fin B.numVertices) (hu : ∀ i, T.f i = φ.toAlgebraHom (B.idem (u i))) :
    localCompactImage K ((derivedRestriction φ).obj
      ((toDerivedCategory' S).obj (TwistCol.module T))) := by
  refine localCompactImage_restrict_twistCol_of_idem φ K T w hw fun i ↦ ?_
  exact localCompactImage_of_iso
    ((derivedRestriction φ).mapIso ((toDerivedCategory' S).mapIso
      (eqToIso (by congr 1; exact (hu i).symm))))
    (localCompactImage_restrict_vertex B φ hφ K hL (u i))

end TwistColLift

section CornerIsos

variable {R : Type} [CommRing R]

private lemma lact_compTensor_regular {A S C : DifferentialGradedAlgebra.{0, 0} R}
    (φ : A.Hom S) (P' : Bimodule S C) (a : A.A)
    (x : (compTensor (regular φ) P').rightModule.M) :
    (tensorRegularIso P').val.hom.toFun (lact (compTensor (regular φ) P') a x) =
      lact P' (φ.toAlgebraHom a) ((tensorRegularIso P').val.hom.toFun x) := by
  induction a using DirectSum.Decomposition.inductionOn A.grading with
  | zero =>
    simp only [lact, map_zero, LinearMap.zero_apply]
    change (tensorRegularIso P').val.hom.toFun 0 = 0
    exact map_zero _
  | add a b ha hb =>
    simp only [lact, map_add, LinearMap.add_apply] at ha hb ⊢
    exact ((tensorRegularIso P').val.hom.toFun.map_add _ _).trans (congrArg₂ (· + ·) ha hb)
  | @homogeneous n a =>
    let lhs := (tensorRegularIso P').val.hom.toFun ∘ₗ lact (compTensor (regular φ) P') a.1
    let rhs := lact P' (φ.toAlgebraHom a.1) ∘ₗ (tensorRegularIso P').val.hom.toFun
    suffices lhs = rhs from LinearMap.congr_fun this x
    refine tensorObj_linearMap_ext P' (regularModule S) _ _ fun s y ↦ ?_
    change (tensorRegularIso P').val.hom.toFun
        (leftActionTotal A C (compTensor (regular φ) P').rightModule
          (compTensor (regular φ) P').leftAction.val a.1 ((tensorPure P' _).toLinearMap s y)) =
      lact P' (φ.toAlgebraHom a.1)
        ((tensorRegularIso P').val.hom.toFun ((tensorPure P' _).toLinearMap s y))
    erw [compTensor_leftActionTotal_tensorPure (regular φ) P' a s y,
      (tensorRegularIso P').property, (tensorRegularIso P').property]
    have hlr : (show S.A from lact (regular φ) a.1 s) = φ.toAlgebraHom a.1 * (show S.A from s) :=
      lact_regular_any φ a.1 s
    rw [← lact_mul]; exact congrArg (fun b ↦ lact P' b y) hlr

private lemma lact_homDual_mem {A S : DifferentialGradedAlgebra.{0, 0} R}
    (P : Bimodule A S) {m p : ℤ} (s : S.grading m) (f : (homDualModule P).grading p) :
    (show (homDualModule P).M from lact (homDualBimodule P) s.1 f.1) ∈
      (homDualModule P).grading (p + m) := by
  change leftActionTotal S A (homDualModule P) (homDualLeftAction P) s.1 f.1 ∈ _
  rw [leftActionTotal_apply S A (homDualModule P) (homDualLeftAction P) m s,
    DifferentialGradedModule.totalizeCochain_apply]
  exact (((homDualLeftAction P).action m s).v p (p + m) rfl f).2

private lemma lact_homDual_apply {A S : DifferentialGradedAlgebra.{0, 0} R}
    (P : Bimodule A S) {m p q : ℤ} (s : S.grading m)
    (f : (homDualModule P).grading p) (x : P.rightModule.grading q) :
    ((homDualPresentation P).homogeneousEquiv (p + m)
      ⟨lact (homDualBimodule P) s.1 f.1, lact_homDual_mem P s f⟩).val x.1 =
      s.1 * ((homDualPresentation P).homogeneousEquiv p f).val x.1 := by
  have h := homDualBimodule_action_apply P m p q s f x
  refine (congrArg (fun g : HomogeneousMap S P.rightModule (regularModule S) (p + m) ↦
    (g.val x.1 : S.A)) (congrArg ((homDualPresentation P).homogeneousEquiv (p + m)) (Subtype.ext ?_))).trans h
  change leftActionTotal S A (homDualModule P) (homDualLeftAction P) s.1 f.1 = _
  rw [leftActionTotal_apply S A (homDualModule P) (homDualLeftAction P) m s,
    DifferentialGradedModule.totalizeCochain_apply]; rfl

private lemma twistEnd_delta_eq_zero_of_ne_v
    (B : FiniteDirectedDGA R) {S : DifferentialGradedAlgebra.{0, 0} R}
    {α : Type} [Fintype α] [DecidableEq α] (data : TwistCol.Data S α)
    (η : B.toDGA.Hom (TwistEnd.dga data)) (v : α → Fin B.numVertices)
    (hv : ∀ k j i, TwistEnd.val data (η.toAlgebraHom (B.idem k)) j i =
      if j = i ∧ v j = k then data.f j else 0)
    {j i : α} (hne : v j ≠ v i) : data.δ j i = 0 := by
  have hd := congrArg (fun M : TwistEnd.Mat data ↦ TwistEnd.val data M j i)
    (show TwistEnd.dLin data (η.toAlgebraHom (B.idem (v i))) =
      η.toAlgebraHom (B.toDGA.d (B.idem (v i))) from (η.map_d _).symm)
  rw [TwistEnd.val_dLin_homog data (η.map_grading 0 _ (B.idem_deg0 _)),
    Int.negOnePow_zero, Units.val_one, one_smul, hv (v i) j i,
    ite_eq_right (by rintro ⟨rfl, _⟩; exact hne rfl), map_zero, smul_zero, add_zero] at hd
  have h1 : ∑ l, data.δ j l * TwistEnd.val data (η.toAlgebraHom (B.idem (v i))) l i = data.δ j i := by
    rw [Finset.sum_eq_single i (fun l _ hl ↦ by
          rw [hv, ite_eq_right (by rintro ⟨h, _⟩; exact hl h), mul_zero]) (by simp),
      hv, ite_eq_left ⟨rfl, rfl⟩, data.δ_right]
  have h2 : ∑ l, TwistEnd.val data (η.toAlgebraHom (B.idem (v i))) j l * data.δ l i = 0 :=
    Finset.sum_eq_zero fun l _ ↦ by
      rw [hv, ite_eq_right (by rintro ⟨_, h⟩; exact hne h), zero_mul]
  rw [h1, h2, sub_zero, B.idem_d, map_zero] at hd; exact hd

set_option backward.isDefEq.respectTransparency false in
/-- Identify `homDualModule F` (viewed as a right `Sᵒᵖ`-module) with
`TwistCol.module (TwistCol.dualData data)`. -/
private def homDualTwistIso {A S : DifferentialGradedAlgebra.{0, 0} R}
    {α : Type} [Fintype α] [DecidableEq α] (data : TwistCol.Data S α)
    (η : A.Hom (TwistEnd.dga data)) :
    let F := TwistEnd.bimodule data η
    restrictScalars (tensorInclLeft (oppAlgebra S) A) (toTensorModule S A (homDualBimodule F)) ≅
      TwistCol.module (TwistCol.dualData data) := by
  intro F
  let D := TwistCol.dualData data
  let L := restrictScalars (tensorInclLeft (oppAlgebra S) A) (toTensorModule S A (homDualBimodule F))
  have hdeg_gen : ∀ i : α, TwistCol.gen data i ∈ F.rightModule.grading (data.deg i) :=
    (TwistCol.basis data).gen_mem
  let toGr (p : ℤ) : (homDualModule F).grading p →ₗ[R] (TwistCol.module D).grading p :=
    { toFun := fun f ↦
        ⟨(⟨fun i ↦ ((p * data.deg i).negOnePow : ℤ) •
              rev S (((homDualPresentation F).homogeneousEquiv p f).val (TwistCol.gen data i)),
            fun i ↦ by
              change rev S (data.f i) * (((p * data.deg i).negOnePow : ℤ) •
                rev S (((homDualPresentation F).homogeneousEquiv p f).val (TwistCol.gen data i))) = _
              rw [mul_smul_comm, rev_mul_right S (data.f_mem i)]
              congr 2
              have hg := ((homDualPresentation F).homogeneousEquiv p f).property.2
                (data.f i) (TwistCol.gen data i)
              have hgf : op (data.f i) • TwistCol.gen data i = TwistCol.gen data i :=
                (TwistCol.basis data).gen_f i
              change ((homDualPresentation F).homogeneousEquiv p f).val
                (op (data.f i) • TwistCol.gen data i) = _ * data.f i at hg
              rw [← hg, hgf]⟩ : TwistCol.sub D),
          fun i ↦ zsmul_mem ((rev_mem S _ _).mpr (by
            have hm := ((homDualPresentation F).homogeneousEquiv p f).property.1
              (data.deg i) _ (hdeg_gen i)
            change _ ∈ S.grading (p - -data.deg i); convert hm using 2; ring)) _⟩
      map_add' := fun f₁ f₂ ↦ Subtype.ext (TwistCol.ent_ext D (funext fun i ↦ by
        change ((p * data.deg i).negOnePow : ℤ) • rev S (((homDualPresentation F).homogeneousEquiv p (f₁ + f₂)).val _) =
          ((p * data.deg i).negOnePow : ℤ) • rev S (((homDualPresentation F).homogeneousEquiv p f₁).val _) +
          ((p * data.deg i).negOnePow : ℤ) • rev S (((homDualPresentation F).homogeneousEquiv p f₂).val _)
        rw [map_add]; change _ • rev S (_ + _) = _; rw [map_add, smul_add]))
      map_smul' := fun c f ↦ Subtype.ext (TwistCol.ent_ext D (funext fun i ↦ by
        change ((p * data.deg i).negOnePow : ℤ) • rev S (((homDualPresentation F).homogeneousEquiv p (c • f)).val _) =
          c • (((p * data.deg i).negOnePow : ℤ) • rev S (((homDualPresentation F).homogeneousEquiv p f).val _))
        rw [map_smul]; change _ • rev S (c • _) = _; rw [map_smul, smul_comm])) }
  let fromGr (p : ℤ) : (TwistCol.module D).grading p →ₗ[R] (homDualModule F).grading p :=
    { toFun := fun y ↦
        let g : HomogeneousMap S F.rightModule (regularModule S) p :=
          ⟨{ toFun := fun x ↦ ∑ i,
                (rev S).symm (((p * data.deg i).negOnePow : ℤ) • TwistCol.ent D y.1 i) *
                  TwistCol.ent data x i
             map_add' := fun x₁ x₂ ↦ by
               change ∑ i, _ * (TwistCol.ent data x₁ i + TwistCol.ent data x₂ i) =
                 (∑ i, _ * TwistCol.ent data x₁ i) + (∑ i, _ * TwistCol.ent data x₂ i)
               rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ mul_add _ _ _
             map_smul' := fun c x ↦ by
               change ∑ i, _ * (c • TwistCol.ent data x i) = c • ∑ i, _ * TwistCol.ent data x i
               rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ mul_smul_comm c _ _ },
           fun q x hx ↦ Submodule.sum_mem _ fun i _ ↦ by
             have hri : (rev S).symm (((p * data.deg i).negOnePow : ℤ) • TwistCol.ent D y.1 i) ∈
                 S.grading (p + data.deg i) := by
               rw [map_zsmul]; refine zsmul_mem ((rev_mem S _ _).mp ?_) _
               rw [LinearEquiv.apply_symm_apply]
               have hyi : TwistCol.ent D y.1 i ∈ (oppAlgebra S).grading (p - -data.deg i) := y.2 i
               rwa [sub_neg_eq_add] at hyi
             have hm := SetLike.mul_mem_graded hri (hx i)
             change (rev S).symm _ * TwistCol.ent data x i ∈ S.grading (q + p)
             have hdeg : p + data.deg i + (q - data.deg i) = q + p := by ring
             exact hdeg ▸ hm,
           fun s x ↦ (Finset.sum_congr rfl fun i _ ↦ (mul_assoc _ _ _).symm).trans
             (Finset.sum_mul _ _ _).symm⟩
        ((homDualPresentation F).homogeneousEquiv p).symm g
      map_add' := fun y₁ y₂ ↦ by
        dsimp only; erw [← map_add]; congr 1
        refine Subtype.ext (LinearMap.ext fun x ↦ ?_)
        change ∑ i, (rev S).symm (_ • (TwistCol.ent D y₁.1 i + TwistCol.ent D y₂.1 i)) * _ =
          (∑ i, _ * _) + (∑ i, _ * _)
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_add, map_add, add_mul]
      map_smul' := fun c y ↦ by
        dsimp only; erw [← map_smul]; congr 1
        refine Subtype.ext (LinearMap.ext fun x ↦ ?_)
        change ∑ i, (rev S).symm (_ • (c • TwistCol.ent D y.1 i)) * _ = c • ∑ i, _ * _
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_comm, map_smul, smul_mul_assoc] }
  let fwdLin : L.M →ₗ[R] (TwistCol.module D).M :=
    (DirectSum.toModule R ℤ (TwistCol.module D).M
      (fun p ↦ ((TwistCol.module D).grading p).subtype ∘ₗ toGr p)).comp
      (DirectSum.decomposeLinearEquiv (homDualModule F).grading).toLinearMap
  let bwdLin : (TwistCol.module D).M →ₗ[R] L.M :=
    (DirectSum.toModule R ℤ (homDualModule F).M
      (fun p ↦ ((homDualModule F).grading p).subtype ∘ₗ fromGr p)).comp
      (DirectSum.decomposeLinearEquiv (TwistCol.module D).grading).toLinearMap
  have hfwd_h : ∀ (p : ℤ) (f : (homDualModule F).grading p), fwdLin f.1 = (toGr p f).1 := fun p f ↦ by
    change DirectSum.toModule R ℤ (TwistCol.module D).M _
      (DirectSum.decompose (homDualModule F).grading f.1) = _
    rw [DirectSum.decompose_coe, ← DirectSum.lof_eq_of R, DirectSum.toModule_lof]; rfl
  have hbwd_h : ∀ (p : ℤ) (y : (TwistCol.module D).grading p), bwdLin y.1 = (fromGr p y).1 := fun p y ↦ by
    change DirectSum.toModule R ℤ (homDualModule F).M _
      (DirectSum.decompose (TwistCol.module D).grading y.1) = _
    rw [DirectSum.decompose_coe, ← DirectSum.lof_eq_of R, DirectSum.toModule_lof]; rfl
  refine dgIsoOfInv { toFun := fwdLin, map_smul := ?_, map_grading := ?_, map_d := ?_ } bwdLin ?_ ?_ ?_
  · intro x a
    induction x using DirectSum.Decomposition.inductionOn (homDualModule F).grading with
    | zero => simp
    | add x₁ x₂ h₁ h₂ => simp only [smul_add, map_add, h₁, h₂]
    | @homogeneous p f =>
      obtain ⟨s, rfl⟩ := (rev S).surjective a
      induction s using DirectSum.Decomposition.inductionOn S.grading with
      | zero => simp
      | add s₁ s₂ h₁ h₂ => simp only [map_add, MulOpposite.op_add, add_smul, h₁, h₂]
      | @homogeneous m s =>
        let fl : L.M := f.1
        have hact : (op (rev S s.1) • fl) =
            (m * p).negOnePow • lact (homDualBimodule F) s.1 f.1 := by
          change tensorActionApply S A (homDualBimodule F)
            (GradedTensorProduct.includeLeft (oppAlgebra S).grading A.grading (rev S s.1)) f.1 = _
          rw [tensorActionApply_includeLeft S A (homDualBimodule F)
            ⟨rev S s.1, (rev_mem S _ _).mpr s.2⟩ f]; simp [rev]
        change fwdLin (op (rev S s.1) • fl) = op (rev S s.1) • fwdLin f.1
        rw [hact, Units.smul_def, map_zsmul, hfwd_h (p + m) ⟨_, lact_homDual_mem F s f⟩, hfwd_h p f]
        refine TwistCol.ent_ext D (funext fun i ↦ ?_)
        rw [TwistCol.ent_zsmul, Pi.smul_apply, TwistCol.ent_smul]
        change ((m * p).negOnePow : ℤ) • (((p + m) * data.deg i).negOnePow : ℤ) •
            rev S (((homDualPresentation F).homogeneousEquiv (p + m) _).val (TwistCol.gen data i)) =
          (((p * data.deg i).negOnePow : ℤ) •
            rev S (((homDualPresentation F).homogeneousEquiv p f).val (TwistCol.gen data i))) *
            rev S s.1
        rw [lact_homDual_apply F s f ⟨TwistCol.gen data i, hdeg_gen i⟩, smul_mul_assoc,
          rev_mul S s.2 (((homDualPresentation F).homogeneousEquiv p f).property.1 _ _ (hdeg_gen i)),
          Units.smul_def, smul_smul, smul_smul]
        congr 1; simp only [← Units.val_mul, ← Int.negOnePow_add]; congr 2; ring
  · intro p x hx
    rw [show x = (⟨x, hx⟩ : (homDualModule F).grading p).1 from rfl, hfwd_h]; exact (toGr p ⟨x, hx⟩).2
  · refine LinearMap.ext fun x ↦ ?_
    induction x using DirectSum.Decomposition.inductionOn (homDualModule F).grading with
    | zero => simp
    | add x₁ x₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | @homogeneous p f =>
      change fwdLin ((homDualModule F).gradedDifferential p f).1 = (TwistCol.module D).d (fwdLin f.1)
      rw [hfwd_h (p + 1) _, hfwd_h p f]; refine TwistCol.ent_ext D (funext fun i ↦ ?_)
      rw [TwistCol.ent_d]
      change (((p + 1) * data.deg i).negOnePow : ℤ) •
          rev S (((homDualPresentation F).homogeneousEquiv (p + 1) _).val (TwistCol.gen data i)) =
        ∑ j, D.δ i j * (((p * data.deg j).negOnePow : ℤ) •
            rev S (((homDualPresentation F).homogeneousEquiv p f).val (TwistCol.gen data j))) +
          TwistCol.sgn D i • (oppAlgebra S).d (((p * data.deg i).negOnePow : ℤ) •
            rev S (((homDualPresentation F).homogeneousEquiv p f).val (TwistCol.gen data i)))
      erw [(homDualPresentation F).map_d p f]
      set g := (homDualPresentation F).homogeneousEquiv p f
      have hdg : (homogeneousMapDifferential S g).val (TwistCol.gen data i) =
          S.d (g.val (TwistCol.gen data i)) -
            (p.negOnePow : ℤ) • ∑ j, g.val (TwistCol.gen data j) * data.δ j i := by
        change S.d _ - DifferentialGraded.gradedSign R p • g.val ((TwistCol.module data).d _) = _
        rw [TwistCol.d_gen, map_sum, ← DifferentialGraded.intCast_negOnePow (R := R),
          Int.cast_smul_eq_zsmul R]
        congr 2; exact Finset.sum_congr rfl fun j _ ↦ g.property.2 (data.δ j i) (TwistCol.gen data j)
      rw [hdg, map_sub, map_zsmul, map_sum, smul_sub, smul_smul, Finset.smul_sum, rev_d,
        sub_eq_add_neg, ← Finset.sum_neg_distrib, add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← neg_smul]
        change _ = (-(((data.deg i * (1 + data.deg j)).negOnePow : ℤ) • rev S (data.δ j i))) *
          (((p * data.deg j).negOnePow : ℤ) • rev S (g.val (TwistCol.gen data j)))
        rw [neg_mul, smul_mul_assoc, mul_smul_comm, smul_smul,
          rev_mul S (g.property.1 (data.deg j) _ (hdeg_gen j)) (data.δ_mem j i),
          Units.smul_def, smul_smul, ← neg_smul]
        congr 1; congr 1; simp only [← Units.val_mul, ← Int.negOnePow_add]; congr 1
        obtain ⟨k, hk⟩ := even_mul_sub_one (data.deg j)
        exact negOnePow_eq_of_even_sub ⟨k - data.deg i * data.deg j, by linarith⟩
      · rw [map_zsmul, smul_smul]; congr 1
        simp only [TwistCol.sgn, D, TwistCol.dualData, Int.negOnePow_neg, ← Units.val_mul,
          ← Int.negOnePow_add]; congr 2; ring
  · intro x
    induction x using DirectSum.Decomposition.inductionOn (homDualModule F).grading with
    | zero => simp
    | add x₁ x₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | @homogeneous p f =>
      rw [hfwd_h, hbwd_h]; congr 1
      apply ((homDualPresentation F).homogeneousEquiv p).injective
      change ((homDualPresentation F).homogeneousEquiv p)
        (((homDualPresentation F).homogeneousEquiv p).symm _) = _
      rw [LinearEquiv.apply_symm_apply]; refine Subtype.ext (LinearMap.ext fun x ↦ ?_)
      conv_rhs => rw [← (TwistCol.basis data).expand x]
      rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (rev S).symm (((p * data.deg i).negOnePow : ℤ) • (((p * data.deg i).negOnePow : ℤ) •
          rev S (((homDualPresentation F).homogeneousEquiv p f).val (TwistCol.gen data i)))) * _ = _
      rw [smul_smul, negOnePow_sq_val, one_smul, LinearEquiv.symm_apply_apply]
      exact (((homDualPresentation F).homogeneousEquiv p f).property.2 _ _).symm
  · intro y
    induction y using DirectSum.Decomposition.inductionOn (TwistCol.module D).grading with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | @homogeneous p y =>
      rw [hbwd_h, hfwd_h]; refine TwistCol.ent_ext D (funext fun i ↦ ?_)
      change ((p * data.deg i).negOnePow : ℤ) • rev S
        (((homDualPresentation F).homogeneousEquiv p
          (((homDualPresentation F).homogeneousEquiv p).symm _)).val (TwistCol.gen data i)) = _
      rw [LinearEquiv.apply_symm_apply]
      change ((p * data.deg i).negOnePow : ℤ) • rev S (∑ l,
        (rev S).symm (((p * data.deg l).negOnePow : ℤ) • TwistCol.ent D y.1 l) *
          TwistCol.ent data (TwistCol.gen data i) l) = _
      rw [TwistCol.ent_gen, Finset.sum_eq_single i
        (fun l _ hl ↦ by rw [Pi.single_eq_of_ne hl, mul_zero]) (by simp), Pi.single_eq_same,
        ← rev_mul_right S (data.f_mem i), LinearEquiv.apply_symm_apply, mul_smul_comm,
        smul_smul, negOnePow_sq_val, one_smul]
      exact TwistCol.f_ent D y.1 i
  · intro p y hy
    rw [show y = (⟨y, hy⟩ : (TwistCol.module D).grading p).1 from rfl, hbwd_h]; exact (fromGr p ⟨y, hy⟩).2

private def derivedHomObjIso {A S : DifferentialGradedAlgebra.{0, 0} R} (P : Bimodule A S)
    (hp : kProj S P.rightModule) (N : DifferentialGradedModule.{0, 0, 0} S) :
    (toDerivedCategory' A).obj (homPresentation P N).module ≅
      (rHomD P).obj ((toDerivedCategory' S).obj N) :=
  (quasiIsomorphisms' A).Q.mapIso
      ((homHomotopyDescent P.rightModule P.leftAction).symm.app N) ≪≫
    (DerivedHomData.comparisonNatIso A S P.rightModule P.leftAction
      (derivedHomData A S P.rightModule P.leftAction)
      (fun X ↦ bijective_q_map_of_leftOrthogonal hp X)).app ((toHomotopyCategory S).obj N)

end CornerIsos

section TwistedPairKernel

variable {R : Type} [CommRing R]

set_option backward.isDefEq.respectTransparency false in
private lemma leftCorner_iso_dualSub (B : FiniteDirectedDGA R)
    {S : DifferentialGradedAlgebra.{0, 0} R} (φ : B.toDGA.Hom S)
    {α : Type} [Fintype α] [DecidableEq α] (data : TwistCol.Data S α)
    (η : B.toDGA.Hom (TwistEnd.dga data)) (v : α → Fin B.numVertices)
    (hv : ∀ k j i, TwistEnd.val data (η.toAlgebraHom (B.idem k)) j i =
      if j = i ∧ v j = k then data.f j else 0)
    (k : Fin B.numVertices) :
    let F := TwistEnd.bimodule data η
    let G := columnGraph (regular φ) F
    let E := ((FiniteDirectedDGA'.directedIdems B).tensorRight B.oppFD.toDGA).vertexIdem k
    let Dk : TwistCol.Data (oppAlgebra S) { i : α // v i = k } :=
      TwistCol.subData (TwistCol.dualData data) (fun i ↦ v i = k) (fun j i hj hi ↦ by
        change -(((data.deg j * (1 + data.deg i)).negOnePow : ℤ) • rev S (data.δ i j)) = 0
        rw [twistEnd_delta_eq_zero_of_ne_v B data η v hv (by rw [hj]; exact hi), map_zero,
          smul_zero, neg_zero])
    Nonempty (restrictScalars (tensorInclLeft B.oppFD.toDGA B.toDGA)
        (E.corner (toTensorModule B.toDGA B.toDGA G)) ≅
      restrictScalars (DifferentialGradedAlgebra.oppHom φ) (TwistCol.module Dk)) := by
  intro F G E Dk
  let μ : G.rightModule ≅ homDualModule F := (tensorRegularIso (homDualBimodule F)).val
  let eDual := homDualTwistIso data η
  let D := TwistCol.dualData data
  have hE_f : ∀ x : G.rightModule.M,
      E.p (toTensorModule B.toDGA B.toDGA G) x = op (B.idem k) • x := fun x ↦ by
    rw [CornerIdem.p_apply, DirectedIdems.vertexIdem_f]
    exact tensorActionApply_includeRight B.toDGA B.toDGA G (B.idem k) x
  have heDual_idem : ∀ (f : (homDualModule F).M) (i : α),
      TwistCol.ent D (eDual.hom.toFun (op (B.idem k) • f)) i =
        if v i = k then TwistCol.ent D (eDual.hom.toFun f) i else 0 := fun f i ↦ by
    induction f using DirectSum.Decomposition.inductionOn (homDualModule F).grading with
    | zero => rw [smul_zero, map_zero, show TwistCol.ent D 0 i = 0 from rfl]; split_ifs <;> rfl
    | add f₁ f₂ h₁ h₂ => simp only [smul_add, map_add, TwistCol.ent_add, Pi.add_apply, h₁, h₂]; split_ifs <;> simp
    | @homogeneous p f =>
      have hlact : ((show F.rightModule.grading (data.deg i + 0) from
          (F.leftAction.val.action 0 ⟨B.idem k, B.idem_deg0 k⟩).v (data.deg i)
            (data.deg i + 0) (by omega) ⟨TwistCol.gen data i, (TwistCol.basis data).gen_mem i⟩) :
          F.rightModule.M) = if v i = k then TwistCol.gen data i else 0 := by
        dsimp only [F, TwistEnd.bimodule]; rw [bimoduleOfAction_action]
        refine TwistCol.ent_ext data (funext fun j ↦ ?_)
        have hmv := TwistEnd.mulVec_gen data (η.toAlgebraHom (B.idem k)) j i
        change TwistCol.ent data (TwistEnd.mulVec data (η.toAlgebraHom (B.idem k)) (TwistCol.gen data i)) j = _
        rw [hmv, hv k j i]
        by_cases hji : j = i
        · subst hji
          by_cases hvk : v j = k
          · simp [hvk, TwistCol.ent_gen]
          · simp [hvk]; rfl
        · rw [ite_eq_right (fun h ↦ hji h.1)]
          split_ifs
          · rw [TwistCol.ent_gen, Pi.single_eq_of_ne hji]
          · rfl
      have hms := (homDualPresentation F).map_smul p 0 (data.deg i) f
        ⟨B.idem k, B.idem_deg0 k⟩ ⟨TwistCol.gen data i, (TwistCol.basis data).gen_mem i⟩
      rw [hlact] at hms
      have hf' := (homDualModule F).smul_mem p 0 f.1 (B.idem k) f.2 (B.idem_deg0 k)
      change TwistCol.ent D (eDual.hom.toFun (⟨op (B.idem k) • f.1, hf'⟩ :
        (homDualModule F).grading (p + 0)).1) i = _
      have heval : ∀ (q : ℤ) (g : (homDualModule F).grading q),
          TwistCol.ent D (eDual.hom.toFun g.1) i = ((q * data.deg i).negOnePow : ℤ) •
            rev S (((homDualPresentation F).homogeneousEquiv q g).val (TwistCol.gen data i)) :=
        fun q g ↦ by
          change TwistCol.ent D ((DirectSum.toModule R ℤ (TwistCol.module D).M _).comp
            (DirectSum.decomposeLinearEquiv (homDualModule F).grading).toLinearMap g.1) i = _
          rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, DirectSum.decomposeLinearEquiv_apply,
            DirectSum.decompose_coe, ← DirectSum.lof_eq_of R, DirectSum.toModule_lof]; rfl
      rw [heval (p + 0) ⟨_, hf'⟩, heval p f, hms, add_zero]; split_ifs <;> simp
  have hinv_hom : ∀ y, eDual.hom.toFun (eDual.inv.toFun y) = y := fun y ↦
    LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun eDual.inv_hom_id) y
  have hhom_inv : ∀ f, eDual.inv.toFun (eDual.hom.toFun f) = f := fun f ↦
    LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun eDual.hom_inv_id) f
  have hμ_inv_hom : ∀ f, μ.hom.toFun (μ.inv.toFun f) = f := fun f ↦
    LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun μ.inv_hom_id) f
  have hμ_inj : Function.Injective μ.hom.toFun := fun a b h ↦ by
    have hi : ∀ x, μ.inv.toFun (μ.hom.toFun x) = x := fun x ↦
      LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun μ.hom_inv_id) x
    rw [← hi a, ← hi b, h]
  have he_inj : Function.Injective eDual.hom.toFun := fun a b h ↦ by
    rw [← hhom_inv a, ← hhom_inv b, h]
  let C := restrictScalars (tensorInclLeft B.oppFD.toDGA B.toDGA)
    (E.corner (toTensorModule B.toDGA B.toDGA G))
  let RMod := restrictScalars (DifferentialGradedAlgebra.oppHom φ) (TwistCol.module Dk)
  let fwd : C ⟶ RMod :=
    { toFun :=
        { toFun := fun x ↦ (⟨fun i ↦ TwistCol.ent D (eDual.hom.toFun (μ.hom.toFun (E.val _ x))) i.1,
            fun i ↦ TwistCol.f_ent D _ i.1⟩ : TwistCol.sub Dk)
          map_add' := fun _ _ ↦ TwistCol.ent_ext Dk (funext fun _ ↦ by
            simp only [E.val_add, map_add, TwistCol.ent_add, Pi.add_apply]; rfl)
          map_smul' := fun c x ↦ TwistCol.ent_ext Dk (funext fun i ↦ by
            change TwistCol.ent D (eDual.hom.toFun (μ.hom.toFun (c • E.val _ x))) i.1 =
              c • TwistCol.ent D (eDual.hom.toFun (μ.hom.toFun (E.val _ x))) i.1
            simp only [map_smul]; rfl) }
      map_smul := fun x a ↦ TwistCol.ent_ext Dk (funext fun i ↦ by
        obtain ⟨b, rfl⟩ := (rev B.toDGA).surjective a
        have hop : (DifferentialGradedAlgebra.oppHom φ).toAlgebraHom (rev B.toDGA b) =
            rev S (φ.toAlgebraHom b) := by
          change rev S (φ.toAlgebraHom ((rev B.toDGA).symm (rev B.toDGA b))) = _
          rw [LinearEquiv.symm_apply_apply]
        change TwistCol.ent D (eDual.hom.toFun (μ.hom.toFun
          (E.p (toTensorModule B.toDGA B.toDGA G)
            (tensorActionApply B.toDGA B.toDGA G
              (GradedTensorProduct.includeLeft (oppAlgebra B.toDGA).grading B.toDGA.grading
                (rev B.toDGA b)) (E.val _ x))))) i.1 =
          TwistCol.ent D (eDual.hom.toFun (μ.hom.toFun (E.val _ x))) i.1 *
            (DifferentialGradedAlgebra.oppHom φ).toAlgebraHom (rev B.toDGA b)
        rw [hop, hE_f, μ.hom.map_smul, heDual_idem, ite_eq_left i.2]
        have hsm : ∀ (y : G.rightModule.M) (c : B.toDGA.A),
            μ.hom.toFun (tensorActionApply B.toDGA B.toDGA G
              (GradedTensorProduct.includeLeft (oppAlgebra B.toDGA).grading B.toDGA.grading
                (rev B.toDGA c)) y) =
            tensorActionApply S B.toDGA (homDualBimodule F)
              (GradedTensorProduct.includeLeft (oppAlgebra S).grading B.toDGA.grading
                (rev S (φ.toAlgebraHom c))) (μ.hom.toFun y) := fun y c ↦ by
          induction c using DirectSum.Decomposition.inductionOn B.toDGA.grading with
          | zero => simp only [map_zero, tensorActionApply_zero]
          | add _ _ h₁ h₂ =>
            rw [map_add, map_add, map_add, map_add, map_add, tensorActionApply_add,
              tensorActionApply_add, map_add, h₁, h₂]
          | @homogeneous m c =>
            induction y using DirectSum.Decomposition.inductionOn G.rightModule.grading with
            | zero => simp [tensorActionApply_zero_right]
            | add _ _ h₁ h₂ =>
              rw [tensorActionApply_add_right, map_add, map_add, tensorActionApply_add_right, h₁, h₂]
            | @homogeneous p y =>
              rw [tensorActionApply_includeLeft B.toDGA B.toDGA G
                    ⟨rev B.toDGA c.1, (rev_mem B.toDGA _ _).mpr c.2⟩ y,
                  tensorActionApply_includeLeft S B.toDGA (homDualBimodule F)
                    ⟨rev S (φ.toAlgebraHom c.1), (rev_mem S _ _).mpr (φ.map_grading m _ c.2)⟩
                    ⟨μ.hom.toFun y.1, μ.hom.map_grading p _ y.2⟩]
              simp only [rev, LinearEquiv.apply_symm_apply, Units.smul_def, map_zsmul]
              congr 1; exact lact_compTensor_regular φ (homDualBimodule F) c.1 y.1
        rw [hsm]
        exact congrArg (fun z ↦ TwistCol.ent D z i.1)
          (eDual.hom.map_smul (μ.hom.toFun (E.val _ x)) (rev S (φ.toAlgebraHom b))))
      map_grading := fun n _ hx i ↦ (eDual.hom.map_grading n _ (μ.hom.map_grading n _ hx)) i.1
      map_d := LinearMap.ext fun x ↦ TwistCol.ent_ext Dk (funext fun i ↦ by
        change TwistCol.ent D (eDual.hom.toFun (μ.hom.toFun (G.rightModule.d (E.val _ x)))) i.1 =
          ∑ j : { j // v j = k }, D.δ i.1 j.1 *
              TwistCol.ent D (eDual.hom.toFun (μ.hom.toFun (E.val _ x))) j.1 +
            TwistCol.sgn Dk i • (oppAlgebra S).d _
        have hd1 : μ.hom.toFun (G.rightModule.d (E.val _ x)) =
            (homDualModule F).d (μ.hom.toFun (E.val _ x)) := LinearMap.congr_fun μ.hom.map_d _
        have hd2 : eDual.hom.toFun ((homDualModule F).d (μ.hom.toFun (E.val _ x))) =
            (TwistCol.module D).d (eDual.hom.toFun (μ.hom.toFun (E.val _ x))) :=
          LinearMap.congr_fun eDual.hom.map_d _
        rw [hd1, hd2, TwistCol.ent_d]
        congr 1; symm
        refine (Finset.sum_subtype (Finset.univ.filter fun j : α ↦ v j = k) (p := fun j ↦ v j = k)
          (fun _ ↦ by simp) (fun j ↦ D.δ i.1 j * TwistCol.ent D _ j)).symm.trans ?_
        refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        change (-(((data.deg i.1 * (1 + data.deg j)).negOnePow : ℤ) • rev S (data.δ j i.1))) * _ = 0
        rw [twistEnd_delta_eq_zero_of_ne_v B data η v hv (by rw [i.2]; exact hj), map_zero,
          smul_zero, neg_zero, zero_mul]) }
  let liftY (y : (TwistCol.module Dk).M) : (TwistCol.module D).M :=
    (⟨fun i ↦ if h : v i = k then TwistCol.ent Dk y ⟨i, h⟩ else 0, fun i ↦ by
      dsimp only; split_ifs with h; exact TwistCol.f_ent Dk y ⟨i, h⟩; exact mul_zero _⟩ :
      TwistCol.sub D)
  let bwdLin : RMod.M →ₗ[R] C.M :=
    { toFun := fun y ↦ ⟨μ.inv.toFun (eDual.inv.toFun (liftY y)), by
        change E.p (toTensorModule B.toDGA B.toDGA G) (μ.inv.toFun (eDual.inv.toFun (liftY y))) = _
        rw [hE_f, ← μ.inv.map_smul]; congr 1
        apply he_inj; refine TwistCol.ent_ext D (funext fun i ↦ ?_)
        rw [heDual_idem, hinv_hom]
        change (if v i = k then if h : v i = k then _ else 0 else 0) = if h : v i = k then _ else 0
        split_ifs <;> rfl⟩
      map_add' := fun y₁ y₂ ↦ Subtype.ext (by
        have h : liftY (y₁ + y₂) = liftY y₁ + liftY y₂ := TwistCol.ent_ext D (funext fun i ↦ by
          change (if h : v i = k then TwistCol.ent Dk y₁ ⟨i, h⟩ + TwistCol.ent Dk y₂ ⟨i, h⟩ else 0) =
            (if h : v i = k then TwistCol.ent Dk y₁ ⟨i, h⟩ else 0) +
              (if h : v i = k then TwistCol.ent Dk y₂ ⟨i, h⟩ else 0)
          split_ifs <;> simp)
        change μ.inv.toFun (eDual.inv.toFun (liftY (y₁ + y₂))) =
          μ.inv.toFun (eDual.inv.toFun (liftY y₁)) + μ.inv.toFun (eDual.inv.toFun (liftY y₂))
        rw [h, map_add, map_add])
      map_smul' := fun c y ↦ Subtype.ext (by
        have h : liftY (c • y) = c • liftY y := TwistCol.ent_ext D (funext fun i ↦ by
          change (if h : v i = k then c • TwistCol.ent Dk y ⟨i, h⟩ else 0) =
            c • (if h : v i = k then TwistCol.ent Dk y ⟨i, h⟩ else 0)
          split_ifs <;> simp)
        change μ.inv.toFun (eDual.inv.toFun (liftY (c • y))) =
          c • μ.inv.toFun (eDual.inv.toFun (liftY y))
        rw [h, map_smul, map_smul]) }
  refine ⟨dgIsoOfInv fwd bwdLin (fun x ↦ ?_) (fun y ↦ ?_) (fun n y hy ↦ ?_)⟩
  · apply E.val_injective; apply hμ_inj
    change μ.hom.toFun (μ.inv.toFun (eDual.inv.toFun (liftY (fwd.toFun x)))) = _
    rw [hμ_inv_hom]; apply he_inj; rw [hinv_hom]
    refine TwistCol.ent_ext D (funext fun i ↦ ?_)
    have hmem : E.p (toTensorModule B.toDGA B.toDGA G) (E.val _ x) = E.val _ x := E.val_mem _ x
    rw [hE_f] at hmem
    conv_rhs => rw [← hmem, μ.hom.map_smul, heDual_idem]
    change (if h : v i = k then TwistCol.ent D _ i else 0) = _; split_ifs <;> rfl
  · refine TwistCol.ent_ext Dk (funext fun i ↦ ?_)
    change TwistCol.ent D (eDual.hom.toFun (μ.hom.toFun (μ.inv.toFun (eDual.inv.toFun (liftY y))))) i.1 = _
    rw [hμ_inv_hom, hinv_hom]; exact dite_eq_left i.2
  · change μ.inv.toFun (eDual.inv.toFun (liftY y)) ∈ G.rightModule.grading n
    refine μ.inv.map_grading n _ (eDual.inv.map_grading n _ fun i ↦ ?_)
    change (if h : v i = k then TwistCol.ent Dk y ⟨i, h⟩ else 0) ∈ _
    split_ifs with h; exact hy ⟨i, h⟩; exact Submodule.zero_mem _

set_option backward.isDefEq.respectTransparency false in
private lemma rightCorner_iso_hom (B : FiniteDirectedDGA R)
    {S T : DifferentialGradedAlgebra.{0, 0} R} (φ : B.toDGA.Hom S) (ψ : B.toDGA.Hom T)
    {α : Type} [Fintype α] [DecidableEq α] (data : TwistCol.Data S α)
    (ρ : T.Hom (TwistEnd.dga data)) (j : Fin B.numVertices) :
    let M := TwistEnd.bimodule data ρ
    let F := TwistEnd.bimodule data (ρ.comp ψ)
    let G := columnGraph (regular φ) F
    let E := ((FiniteDirectedDGA'.directedIdems B.oppFD).tensorLeft B.toDGA).vertexIdem j
    let N := idemProj S (φ.toAlgebraHom (B.idem j.rev))
      (φ.map_grading 0 _ (B.idem_deg0 j.rev))
      (by rw [← map_mul, B.idem_self]) (by rw [← φ.map_d, B.idem_d, map_zero])
    Nonempty (restrictScalars (tensorInclRight B.oppFD.toDGA B.toDGA)
        (E.corner (toTensorModule B.toDGA B.toDGA G)) ≅
      restrictScalars ψ (homPresentation M N).module) := by
  intro M F G E N
  let μ : G.rightModule ≅ homDualModule F := (tensorRegularIso (homDualBimodule F)).val
  let e : S.A := φ.toAlgebraHom (B.idem j.rev)
  have he0 : e ∈ S.grading 0 := φ.map_grading 0 _ (B.idem_deg0 j.rev)
  have hE_f : ∀ x : G.rightModule.M,
      E.p (toTensorModule B.toDGA B.toDGA G) x = lact G (B.idem j.rev) x := fun x ↦ by
    rw [CornerIdem.p_apply, DirectedIdems.vertexIdem_f]
    induction x using DirectSum.Decomposition.inductionOn G.rightModule.grading with
    | zero =>
      change tensorActionApply B.toDGA B.toDGA G _ 0 = lact G _ 0
      rw [tensorActionApply_zero_right, map_zero]
    | add _ _ h₁ h₂ =>
      change tensorActionApply B.toDGA B.toDGA G _ (_ + _) = lact G _ (_ + _)
      rw [tensorActionApply_add_right, map_add]; exact congrArg₂ (· + ·) h₁ h₂
    | @homogeneous p x =>
      change tensorActionApply B.toDGA B.toDGA G
        (GradedTensorProduct.includeLeft (oppAlgebra B.toDGA).grading B.toDGA.grading
          (rev B.toDGA (B.idem j.rev))) x.1 = _
      rw [tensorActionApply_includeLeft B.toDGA B.toDGA G
        ⟨rev B.toDGA (B.idem j.rev), (rev_mem B.toDGA _ _).mpr (B.idem_deg0 j.rev)⟩ x]
      simp [rev]
  have hμ_inv_hom : ∀ f, μ.hom.toFun (μ.inv.toFun f) = f := fun f ↦
    LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun μ.inv_hom_id) f
  have hμ_inj : Function.Injective μ.hom.toFun := fun a b h ↦ by
    have hi : ∀ x, μ.inv.toFun (μ.hom.toFun x) = x := fun x ↦
      LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun μ.hom_inv_id) x
    rw [← hi a, ← hi b, h]
  have hμ_lact : ∀ x : G.rightModule.M,
      μ.hom.toFun (lact G (B.idem j.rev) x) = lact (homDualBimodule F) e (μ.hom.toFun x) :=
    fun x ↦ lact_compTensor_regular φ (homDualBimodule F) (B.idem j.rev) x
  have hlact_cut : ∀ (p : ℤ) (f : (homDualModule F).grading p) (y : F.rightModule.M),
      (show (homDualModule F).M from lact (homDualBimodule F) e f.1) = f.1 →
      e * ((homDualPresentation F).homogeneousEquiv p f).val y =
        ((homDualPresentation F).homogeneousEquiv p f).val y := fun p f y hf ↦ by
    induction y using DirectSum.Decomposition.inductionOn F.rightModule.grading with
    | zero => simp
    | add _ _ h₁ h₂ => simp only [map_add, mul_add, h₁, h₂]
    | @homogeneous q y =>
      rw [← lact_homDual_apply F ⟨e, he0⟩ f y]
      have hcast : (⟨lact (homDualBimodule F) e f.1, lact_homDual_mem F ⟨e, he0⟩ f⟩ :
          (homDualModule F).grading (p + 0)) = ⟨f.1, (add_zero p).symm ▸ f.2⟩ := Subtype.ext hf
      rw [hcast]
      exact homogeneousEquiv_val_apply_congr (homDualPresentation F) (add_zero p) _ f rfl y
  let C := restrictScalars (tensorInclRight B.oppFD.toDGA B.toDGA)
    (E.corner (toTensorModule B.toDGA B.toDGA G))
  let HC : HomModuleData B.toDGA S F.rightModule N F.leftAction :=
    { module := C
      homogeneousEquiv := fun p ↦
        { toFun := fun x ↦
            let f : (homDualModule F).grading p := ⟨μ.hom.toFun (E.val _ x.1), μ.hom.map_grading p _ x.2⟩
            have hfx : (show (homDualModule F).M from lact (homDualBimodule F) e f.1) = f.1 := by
              change lact (homDualBimodule F) e (μ.hom.toFun (E.val _ x.1)) = μ.hom.toFun (E.val _ x.1)
              rw [← hμ_lact, ← hE_f, E.p_apply, E.val_mem _ x.1]
            let g := (homDualPresentation F).homogeneousEquiv p f
            ⟨⟨⟨fun y ↦ (⟨fun _ ↦ g.val y, fun _ ↦ hlact_cut p f y hfx⟩ : colSub S (fun _ : PUnit ↦ e)),
                fun _ _ ↦ colV_ext S _ _ _ (funext fun _ ↦ map_add g.val _ _)⟩,
                fun _ _ ↦ colV_ext S _ _ _ (funext fun _ ↦ map_smul g.val _ _)⟩,
             fun q y hy _ ↦ g.property.1 q y hy,
             fun s y ↦ colV_ext S _ _ _ (funext fun _ ↦ g.property.2 s y)⟩
          invFun := fun h ↦
            let g : HomogeneousMap S F.rightModule (regularModule S) p :=
              ⟨⟨⟨fun y ↦ colV S _ _ _ (h.val y) PUnit.unit, fun _ _ ↦ by rw [map_add]; rfl⟩,
                fun c y ↦ by change colV S _ _ _ (h.val (c • y)) PUnit.unit = c • _; rw [map_smul]; rfl⟩,
               fun q y hy ↦ (h.property.1 q y hy) PUnit.unit,
               fun s y ↦ by change colV S _ _ _ (h.val (op s • y)) PUnit.unit = _; rw [h.property.2 s y]; rfl⟩
            let f := ((homDualPresentation F).homogeneousEquiv p).symm g
            have hfx : (show (homDualModule F).M from lact (homDualBimodule F) e f.1) = f.1 := by
              let lhs : (homDualModule F).grading p :=
                ⟨lact (homDualBimodule F) e f.1, by have := lact_homDual_mem F ⟨e, he0⟩ f; rwa [add_zero] at this⟩
              have h0 : lhs = f := ((homDualPresentation F).homogeneousEquiv p).injective
                (homogeneousMap_ext fun q y ↦
                  (homogeneousEquiv_val_apply_congr (homDualPresentation F) (add_zero p).symm
                    lhs ⟨lact (homDualBimodule F) e f.1, lact_homDual_mem F ⟨e, he0⟩ f⟩ rfl y).trans
                    (by rw [lact_homDual_apply F ⟨e, he0⟩ f y, LinearEquiv.apply_symm_apply]
                        exact colV_mem S _ _ _ (h.val y.1) PUnit.unit))
              exact congrArg Subtype.val h0
            have hmem : E.p (toTensorModule B.toDGA B.toDGA G) (μ.inv.toFun f.1) = μ.inv.toFun f.1 := by
              rw [hE_f]; apply hμ_inj; rw [hμ_lact, hμ_inv_hom]; exact hfx
            ⟨⟨μ.inv.toFun f.1, hmem⟩, μ.inv.map_grading p _ f.2⟩
          left_inv := fun x ↦ by
            apply Subtype.ext; apply E.val_injective; apply hμ_inj
            change μ.hom.toFun (μ.inv.toFun _) = μ.hom.toFun (E.val _ x.1)
            rw [hμ_inv_hom]
            exact congrArg Subtype.val (((homDualPresentation F).homogeneousEquiv p).symm_apply_apply
              ⟨μ.hom.toFun (E.val _ x.1), μ.hom.map_grading p _ x.2⟩)
          right_inv := fun h ↦ by
            refine Subtype.ext (LinearMap.ext fun y ↦ colV_ext S _ _ _ (funext fun q ↦ ?_))
            rw [show q = PUnit.unit from rfl]
            let g : HomogeneousMap S F.rightModule (regularModule S) p :=
              ⟨⟨⟨fun y ↦ colV S _ _ _ (h.val y) PUnit.unit, fun _ _ ↦ by rw [map_add]; rfl⟩,
                fun c y ↦ by change colV S _ _ _ (h.val (c • y)) PUnit.unit = c • _; rw [map_smul]; rfl⟩,
               fun q y hy ↦ (h.property.1 q y hy) PUnit.unit,
               fun s y ↦ by change colV S _ _ _ (h.val (op s • y)) PUnit.unit = _; rw [h.property.2 s y]; rfl⟩
            set f := ((homDualPresentation F).homogeneousEquiv p).symm g
            have hsub : (⟨μ.hom.toFun (μ.inv.toFun f.1), μ.hom.map_grading p _ (μ.inv.map_grading p _ f.2)⟩ :
                (homDualModule F).grading p) = f := Subtype.ext (hμ_inv_hom f.1)
            exact congrArg (fun k : HomogeneousMap S F.rightModule (regularModule S) p ↦ (k.val y : S.A))
              ((congrArg ((homDualPresentation F).homogeneousEquiv p) hsub).trans
                (LinearEquiv.apply_symm_apply _ _))
          map_add' := fun x₁ x₂ ↦ Subtype.ext (LinearMap.ext fun y ↦ colV_ext S _ _ _ (funext fun _ ↦ by
            have hadd : (⟨μ.hom.toFun (E.val _ (x₁.1 + x₂.1)), μ.hom.map_grading p _ (x₁ + x₂).2⟩ :
                (homDualModule F).grading p) =
                ⟨μ.hom.toFun (E.val _ x₁.1), μ.hom.map_grading p _ x₁.2⟩ +
                  ⟨μ.hom.toFun (E.val _ x₂.1), μ.hom.map_grading p _ x₂.2⟩ :=
              Subtype.ext (map_add μ.hom.toFun _ _)
            exact congrArg (fun k : HomogeneousMap S F.rightModule (regularModule S) p ↦ (k.val y : S.A))
              ((congrArg ((homDualPresentation F).homogeneousEquiv p) hadd).trans (map_add _ _ _))))
          map_smul' := fun c x ↦ Subtype.ext (LinearMap.ext fun y ↦ colV_ext S _ _ _ (funext fun _ ↦ by
            have hsm : (⟨μ.hom.toFun (E.val _ (c • x.1)), μ.hom.map_grading p _ (c • x).2⟩ :
                (homDualModule F).grading p) =
                c • ⟨μ.hom.toFun (E.val _ x.1), μ.hom.map_grading p _ x.2⟩ :=
              Subtype.ext (map_smul μ.hom.toFun c _)
            exact congrArg (fun k : HomogeneousMap S F.rightModule (regularModule S) p ↦ (k.val y : S.A))
              ((congrArg ((homDualPresentation F).homogeneousEquiv p) hsm).trans (map_smul _ c _)))) }
      map_d := fun p x ↦ by
        refine Subtype.ext (LinearMap.ext fun y ↦ colV_ext S _ _ _ (funext fun _ ↦ ?_))
        have hd : (⟨μ.hom.toFun (G.rightModule.d (E.val _ x.1)),
              μ.hom.map_grading (p + 1) _ (G.rightModule.d_mem p _ x.2)⟩ :
            (homDualModule F).grading (p + 1)) =
            (homDualModule F).gradedDifferential p
              ⟨μ.hom.toFun (E.val _ x.1), μ.hom.map_grading p _ x.2⟩ :=
          Subtype.ext (LinearMap.congr_fun μ.hom.map_d _)
        exact congrArg (fun k : HomogeneousMap S F.rightModule (regularModule S) (p + 1) ↦ (k.val y : S.A))
          ((congrArg ((homDualPresentation F).homogeneousEquiv (p + 1)) hd).trans
            ((homDualPresentation F).map_d p _))
      map_smul := fun n m p x b y ↦ by
        refine colV_ext S _ _ _ (funext fun _ ↦ ?_)
        have hsm_act : E.p (toTensorModule B.toDGA B.toDGA G)
            (tensorActionApply B.toDGA B.toDGA G
              (GradedTensorProduct.includeRight (oppAlgebra B.toDGA).grading B.toDGA.grading b.1)
              (E.val _ x.1)) = op b.1 • E.val _ x.1 := by
          rw [tensorActionApply_includeRight, hE_f]; apply hμ_inj
          have hcomm := DifferentialGraded.leftActionTotal_commutes S B.toDGA (homDualModule F)
            (homDualBimodule F).leftAction.val (homDualBimodule F).leftAction.property
            ⟨e, he0⟩ b (μ.hom.toFun (E.val _ x.1))
          rw [hμ_lact, μ.hom.map_smul]
          change leftActionTotal S B.toDGA (homDualModule F) (homDualBimodule F).leftAction.val e _ = _
          erw [hcomm]; congr 1
          change lact (homDualBimodule F) e _ = _; rw [← hμ_lact, ← hE_f, E.p_apply, E.val_mem _ x.1]
        have hmem := (homDualModule F).smul_mem n m _ b.1 (μ.hom.map_grading n _ x.2) b.2
        have hsm : (⟨μ.hom.toFun (E.val _ (op b.1 • x.1)),
              μ.hom.map_grading (n + m) _ (C.smul_mem n m x.1 b.1 x.2 b.2)⟩ :
            (homDualModule F).grading (n + m)) = ⟨op b.1 • μ.hom.toFun (E.val _ x.1), hmem⟩ :=
          Subtype.ext ((congrArg μ.hom.toFun hsm_act).trans (μ.hom.map_smul _ _))
        exact (congrArg (fun k : HomogeneousMap S F.rightModule (regularModule S) (n + m) ↦ (k.val y.1 : S.A))
          (congrArg ((homDualPresentation F).homogeneousEquiv (n + m)) hsm)).trans
          ((homDualPresentation F).map_smul n m p
            ⟨μ.hom.toFun (E.val _ x.1), μ.hom.map_grading n _ x.2⟩ b y) }
  let HM : HomModuleData B.toDGA S F.rightModule N F.leftAction :=
    { module := restrictScalars ψ (homPresentation M N).module
      homogeneousEquiv := (homPresentation M N).homogeneousEquiv
      map_d := (homPresentation M N).map_d
      map_smul := fun n m p f b y ↦ by
        refine ((homPresentation M N).map_smul n m p f
          ⟨ψ.toAlgebraHom b.1, ψ.map_grading m _ b.2⟩ y).trans ?_
        congr 1 }
  exact ⟨HomModuleData.compare HC HM⟩

/-- **Stabilize a twisted-complex equivalence between two compact localizations.** -/
theorem pairKernel_of_twisted_equiv [IsDomain R] [IsPrincipalIdealRing R]
    (B : FiniteDirectedDGA R) {S T : DifferentialGradedAlgebra.{0, 0} R}
    (φ : B.toDGA.Hom S) (ψ : B.toDGA.Hom T)
    (hφ : IsHomologicalEpi φ)
    (hl : CompactLocalization (DifferentialGradedAlgebra.oppHom φ))
    (hr : CompactLocalization ψ)
    {α : Type} [Fintype α] [DecidableEq α]
    (data : TwistCol.Data S α)
    (w : α → ℕ) (hw : ∀ j i, data.δ j i ≠ 0 → w j < w i)
    (u : α → Fin B.numVertices) (hu : ∀ i, data.f i = φ.toAlgebraHom (B.idem (u i)))
    (ρ : T.Hom (TwistEnd.dga data))
    [IsIso (adjD (TwistEnd.bimodule data ρ)).counit]
    (v : α → Fin B.numVertices)
    (hv : ∀ k j i, TwistEnd.val data ((ρ.comp ψ).toAlgebraHom (B.idem k)) j i =
      if j = i ∧ v j = k then data.f j else 0)
    (hRightCorner : ∀ (j : Fin B.numVertices) {ιR : Type}
      (Rs : ιR → DifferentialGradedModule.{0, 0, 0} B.toDGA)
      (hR : ∀ i, B.HasFiniteVertexCell (Rs i)),
      let _ : ∀ i, IsCompactObject.{0} ((toDerivedCategory' B.toDGA).obj (Rs i)) :=
        fun i ↦ (hR i).isCompactObject
      (∀ Y, localObjects (fun i ↦ (toDerivedCategory' B.toDGA).obj (Rs i)) Y →
        ∃ Z, Nonempty ((derivedRestriction ψ).obj Z ≅ Y)) →
      localCompactImage (fun i ↦ (toDerivedCategory' B.toDGA).obj (Rs i))
        ((derivedRestriction ψ).obj ((rHomD (TwistEnd.bimodule data ρ)).obj
          ((toDerivedCategory' S).obj (idemProj S (φ.toAlgebraHom (B.idem j))
            (φ.map_grading 0 _ (B.idem_deg0 j))
            (by rw [← map_mul, B.idem_self]) (by rw [← φ.map_d, B.idem_d, map_zero]))))))
    (U V : ℕ → DifferentialGradedModule.{0, 0, 0} B.toDGA)
    (hU : ∀ n, B.HasFiniteVertexCell (U n)) (hV : ∀ n, B.HasFiniteVertexCell (V n))
    (X : ℕ → derivedCategory' S)
    (ei : ∀ n, (derivedRestriction φ).obj (X n) ≅ (toDerivedCategory' B.toDGA).obj (V n))
    (ef : ∀ n, (derivedRestriction ψ).obj ((rHomD (TwistEnd.bimodule data ρ)).obj (X n)) ≅
      (toDerivedCategory' B.toDGA).obj (U n)) :
    PairKernel (B.tensorFD (kroneckerDGA R))
      (fun n ↦ dgExtModule (U n) (kroneckerMarkRes R))
      (fun n ↦ dgExtModule (V n) (kroneckerMarkRes R)) := by
  let M := TwistEnd.bimodule data ρ
  let F := TwistEnd.bimodule data (ρ.comp ψ)
  have hI : kProj S (regular φ).rightModule :=
    leftOrthogonal_acyclic_toHomotopyCategory_regularModule S
  have hF : kProj S F.rightModule := TwistCol.leftOrthogonal data w hw
  have hM : kProj S M.rightModule := TwistCol.leftOrthogonal data w hw
  let adjφ := derivedTensorFunctor_adj_derivedRestriction φ
  have : IsIso adjφ.counit := hφ
  let eReg : rHomD (regular φ) ≅ derivedRestriction φ := (adjD (regular φ)).rightAdjointUniq adjφ
  have : IsIso (adjD (regular φ)).counit := by
    let t := adjφ.fullyFaithfulROfIsIsoCounit.ofIso eReg.symm
    have := t.full; have := t.faithful
    exact (adjD (regular φ)).counit_isIso_of_R_fully_faithful
  have hFM_lact : ∀ (a : B.toDGA.A) (y : M.rightModule.M),
      (Iso.refl M.rightModule).hom.toFun (lact M (ψ.toAlgebraHom a) y) =
        lact F a ((Iso.refl M.rightModule).hom.toFun y) := fun a y ↦ by
    change leftActionTotal T S M.rightModule M.leftAction.val (ψ.toAlgebraHom a) y =
      leftActionTotal B.toDGA S F.rightModule F.leftAction.val a y
    induction a using DirectSum.Decomposition.inductionOn B.toDGA.grading with
    | zero => simp only [map_zero, LinearMap.zero_apply]; rfl
    | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply]; exact congrArg₂ (· + ·) h₁ h₂
    | @homogeneous m a =>
      rw [leftActionTotal_apply T S M.rightModule M.leftAction.val m
            ⟨ψ.toAlgebraHom a.1, ψ.map_grading m _ a.2⟩,
          leftActionTotal_apply B.toDGA S F.rightModule F.leftAction.val m a]
      induction y using DirectSum.Decomposition.inductionOn M.rightModule.grading with
      | zero => rw [map_zero]; exact (map_zero _).symm
      | add y₁ y₂ h₁ h₂ => rw [map_add, h₁, h₂]; exact (map_add _ y₁ y₂).symm
      | @homogeneous p y =>
        rw [DifferentialGradedModule.totalizeCochain_apply]
        have hR : (totalizeCochain S F.rightModule m (F.leftAction.val.action m a)) y.1 =
            (F.rightModule.grading (p + m)).subtype
              (((F.leftAction.val.action m a).v p (p + m) rfl).hom y) := by
          erw [DifferentialGradedModule.totalizeCochain_apply]
        rw [hR]
        have h1 : ((show M.rightModule.grading (p + m) from
            (M.leftAction.val.action m ⟨ψ.toAlgebraHom a.1, ψ.map_grading m _ a.2⟩).v p (p + m) rfl y) :
            M.rightModule.M) = TwistEnd.mulVec data ((ρ.comp ψ).toAlgebraHom a.1) y.1 := by
          dsimp only [M, TwistEnd.bimodule]; erw [bimoduleOfAction_action]; rfl
        have h2 : ((show F.rightModule.grading (p + m) from
            (F.leftAction.val.action m a).v p (p + m) rfl y) :
            F.rightModule.M) = TwistEnd.mulVec data ((ρ.comp ψ).toAlgebraHom a.1) y.1 := by
          dsimp only [F, TwistEnd.bimodule]; erw [bimoduleOfAction_action]; rfl
        exact h1.trans h2.symm
  let eHom : rHomD F ≅ rHomD M ⋙ derivedRestriction ψ :=
    colHomRestrictIso ψ F M (Iso.refl M.rightModule) hFM_lact
  have : IsIso (adjD F).counit := by
    obtain ⟨_, _⟩ := (isHomologicalEpi_iff_fullyFaithful ψ).mp hr.epi
    let t := ((adjD M).fullyFaithfulROfIsIsoCounit.comp
      (Functor.FullyFaithful.ofFullyFaithful (derivedRestriction ψ))).ofIso eHom.symm
    have := t.full; have := t.faithful
    exact (adjD F).counit_isIso_of_R_fully_faithful
  obtain ⟨ιL, Ls, hL, hL_loc, hL_kill⟩ := hl.exists_cells_local (D := B.oppFD)
  obtain ⟨ιR, Rs, hR, hR_loc, hR_kill⟩ := hr.exists_cells_local (D := B)
  have hLeft : letI := bimodK1_isCompact B.oppFD B Ls hL
      localCompactImage (bimodK1 B.oppFD B Ls)
        ((toDerivedCategory' B.envelopingFD.toDGA).obj
          (toTensorModule B.toDGA B.toDGA (columnGraph (regular φ) F))) := by
    refine localCompactImage_bimodK1 B.oppFD B Ls hL _ fun k ↦ ?_
    let _ : ∀ i, IsCompactObject.{0} ((toDerivedCategory' B.oppFD.toDGA).obj (Ls i)) :=
      fun i ↦ (hL i).isCompactObject
    obtain ⟨ec⟩ := leftCorner_iso_dualSub B φ data (ρ.comp ψ) v hv k
    let Dk : TwistCol.Data (oppAlgebra S) { i : α // v i = k } :=
      TwistCol.subData (TwistCol.dualData data) (fun i ↦ v i = k) (fun a b ha hb ↦ by
        change -(((data.deg a * (1 + data.deg b)).negOnePow : ℤ) • rev S (data.δ b a)) = 0
        rw [twistEnd_delta_eq_zero_of_ne_v B data (ρ.comp ψ) v hv (by rw [ha]; exact hb),
          map_zero, smul_zero, neg_zero])
    have hw' : ∀ j i : { i // v i = k }, Dk.δ j i ≠ 0 →
        Finset.univ.sup w - w j.1 < Finset.univ.sup w - w i.1 := fun j i hne ↦ by
      have hδ : data.δ i.1 j.1 ≠ 0 := fun h ↦ hne (by
        change -(((data.deg j.1 * (1 + data.deg i.1)).negOnePow : ℤ) • rev S (data.δ i.1 j.1)) = 0
        rw [h, map_zero, smul_zero, neg_zero])
      have := hw i.1 j.1 hδ; have := Finset.le_sup (Finset.mem_univ j.1) (f := w); omega
    have hu' : ∀ i : { i // v i = k },
        Dk.f i = (DifferentialGradedAlgebra.oppHom φ).toAlgebraHom (B.oppFD.idem (u i.1).rev) :=
      fun i ↦ by
        change rev S (data.f i.1) = _
        rw [hu i.1]
        change rev S (φ.toAlgebraHom (B.idem (u i.1))) =
          rev S (φ.toAlgebraHom ((rev B.toDGA).symm (rev B.toDGA (B.idem (u i.1).rev.rev))))
        rw [Fin.rev_rev, LinearEquiv.symm_apply_apply]
    exact localCompactImage_of_iso
      ((derivedRestrictionObjIso (DifferentialGradedAlgebra.oppHom φ) _) ≪≫
        (toDerivedCategory' B.oppFD.toDGA).mapIso ec.symm)
      (localCompactImage_restrict_twistCol B.oppFD (DifferentialGradedAlgebra.oppHom φ) hl.epi
        (fun i ↦ (toDerivedCategory' B.oppFD.toDGA).obj (Ls i)) hL_loc Dk
        (fun i ↦ Finset.univ.sup w - w i.1) hw' (fun i ↦ (u i.1).rev) hu')
  have hRight : letI := bimodK2_isCompact B.oppFD B Rs hR
      localCompactImage (bimodK2 B.oppFD B Rs)
        ((toDerivedCategory' B.envelopingFD.toDGA).obj
          (toTensorModule B.toDGA B.toDGA (columnGraph (regular φ) F))) := by
    refine localCompactImage_bimodK2 B.oppFD B Rs hR _ fun j ↦ ?_
    let _ : ∀ i, IsCompactObject.{0} ((toDerivedCategory' B.toDGA).obj (Rs i)) :=
      fun i ↦ (hR i).isCompactObject
    let j₀ : Fin B.numVertices := j
    obtain ⟨ec⟩ := rightCorner_iso_hom B φ ψ data ρ j₀
    let N := idemProj S (φ.toAlgebraHom (B.idem j₀.rev))
      (φ.map_grading 0 _ (B.idem_deg0 j₀.rev))
      (by rw [← map_mul, B.idem_self]) (by rw [← φ.map_d, B.idem_d, map_zero])
    exact localCompactImage_of_iso
      ((derivedRestriction ψ).mapIso (derivedHomObjIso M hM N).symm ≪≫
        derivedRestrictionObjIso ψ (homPresentation M N).module ≪≫
        (toDerivedCategory' B.toDGA).mapIso ec.symm)
      (hRightCorner j₀.rev Rs hR hR_loc)
  exact pairKernel_of_graph B (regular φ) F hI hF (TwistCol.dualBasis data F rfl) Ls Rs hL hR
    hLeft hRight U V hU hV
    (fun n i ↦ leftTest_vanish φ (hL i) (hL_kill i) (hV n) (ei n))
    (fun n j ↦ rightTest_vanish ψ (hR_kill j) (ef n))
    X (fun n ↦ eReg.app (X n) ≪≫ ei n) (fun n ↦ eHom.app (X n) ≪≫ ef n)

end TwistedPairKernel

end IntegralARC.Kernel
