module

public import IntegralARC.Lift.ExteriorProduct
public import StacksFrontier.CategoryTheory.Triangulated.CompactGenerationAdjunction
public import StacksFrontier.Algebra.DifferentialGraded.Module.InternalHomBimodule
public import StacksFrontier.Algebra.DifferentialGraded.Module.InternalHomTensorComparison
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorHomAdjunction
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedHomLeftOrthogonal
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedHomCoproducts
public import StacksFrontier.Algebra.DifferentialGraded.Module.RegularModuleCompact
public import StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorPureSpan
public import StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorUnit
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedRestrictionComposite
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedRestrictionShift

/-! # Finite graded dual bases over arbitrary DG algebras

The evaluation isomorphism needs a finite homogeneous expansion of the identity on the
right module. It applies to finite vertex cells over a directed algebra and to columns
over a possibly infinite path algebra. Passing to derived functors uses homotopical
projectivity of the right module.
-/

@[expose] public noncomputable section

universe u v w

namespace IntegralARC.Lift

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGraded DifferentialGradedModule DifferentialGradedAlgebra DifferentialGraded.Bimodule
open scoped TensorProduct DirectSum GradedTensorProduct

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

local instance (priority := high) dgModModuleBasis {R : Type u} [CommRing R]
    {A : DifferentialGradedAlgebra.{u, v} R} (M : DifferentialGradedModule.{u, v, w} A) :
    Module R M.M := M.module

local instance (priority := high) dgaModuleBasis {R : Type u} [CommRing R]
    (A : DifferentialGradedAlgebra.{u, v} R) :
    Module R A.A := A.isAlg.toModule

section HomDualIso

variable {R : Type 0} [CommRing R]

/-- A DG module morphism whose underlying `R`-linear map is bijective is an isomorphism in
`DifferentialGradedModule A`. -/
def dgModIsoOfBijective {A : DifferentialGradedAlgebra.{0, 0} R}
    {M N : DifferentialGradedModule.{0, 0, 0} A}
    (f : M ⟶ N) (hbij : Function.Bijective f.toFun) : M ≅ N := by
  let eqv : M.M ≃ₗ[R] N.M := LinearEquiv.ofBijective f.toFun hbij
  let invHom : N ⟶ M :=
    { toFun := eqv.symm.toLinearMap
      map_smul := fun y a ↦ by
        let _ := M.rmodule
        let _ := N.rmodule
        apply eqv.injective
        change f.toFun (eqv.symm (MulOpposite.op a • y)) = f.toFun (MulOpposite.op a • eqv.symm y)
        rw [f.map_smul]
        change eqv (eqv.symm (MulOpposite.op a • y)) = MulOpposite.op a • eqv (eqv.symm y)
        rw [eqv.apply_symm_apply, eqv.apply_symm_apply]
      map_grading := fun n y hy ↦ by
        classical
        let x : M.M := eqv.symm y
        let d := DirectSum.decomposeLinearEquiv M.grading x
        have hdecomp : x = ∑ k ∈ d.support, (d k : M.M) :=
          (DirectSum.sum_support_decompose M.grading x).symm
        have hfy : y = ∑ k ∈ d.support, f.toFun (d k : M.M) := by
          calc y = eqv x := (eqv.apply_symm_apply y).symm
            _ = f.toFun (∑ k ∈ d.support, (d k : M.M)) := by rw [← hdecomp]; rfl
            _ = ∑ k ∈ d.support, f.toFun (d k : M.M) := map_sum f.toFun _ _
        have hzero : ∀ k ∈ d.support, k ≠ n → (d k : M.M) = 0 := by
          intro k hk hkn
          have hcomp : DirectSum.decomposeLinearEquiv N.grading y k = 0 := by
            change DirectSum.decomposeLinearEquiv N.grading (⟨y, hy⟩ : N.grading n).1 k = 0
            rw [DirectSum.decomposeLinearEquiv_apply_coe, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hkn]
          have hcomp2 : DirectSum.decomposeLinearEquiv N.grading y k =
              ⟨f.toFun (d k : M.M), f.map_grading k _ (d k).2⟩ := by
            rw [hfy, map_sum, DirectSum.sum_apply, Finset.sum_eq_single k]
            · change DirectSum.decomposeLinearEquiv N.grading
                (⟨f.toFun (d k : M.M), f.map_grading k _ (d k).2⟩ : N.grading k).1 k = _
              rw [DirectSum.decomposeLinearEquiv_apply_coe, DirectSum.lof_eq_of, DirectSum.of_eq_same]
            · intro j _ hjk
              change DirectSum.decomposeLinearEquiv N.grading
                (⟨f.toFun (d j : M.M), f.map_grading j _ (d j).2⟩ : N.grading j).1 k = 0
              rw [DirectSum.decomposeLinearEquiv_apply_coe, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hjk)]
            · intro hnot; exact absurd hk hnot
          have hfk0 : f.toFun (d k : M.M) = 0 := congrArg Subtype.val (hcomp2.symm.trans hcomp)
          exact hbij.1 (hfk0.trans (map_zero f.toFun).symm)
        have hx_eq : x = (d n : M.M) := by
          rw [hdecomp]
          by_cases hn : n ∈ d.support
          · rw [Finset.sum_eq_single n]
            · intro k hk hkn; exact hzero k hk hkn
            · intro hnot; exact absurd hn hnot
          · have hdn0 : (d n : M.M) = 0 := by
              have : d n = 0 := DFinsupp.notMem_support_iff.mp hn
              rw [this]; rfl
            rw [hdn0, Finset.sum_eq_zero]
            intro k hk; exact hzero k hk (fun h ↦ hn (h ▸ hk))
        change x ∈ M.grading n
        rw [hx_eq]
        exact (d n).2
      map_d := LinearMap.ext fun y ↦ by
        apply eqv.injective
        change f.toFun (eqv.symm (N.d y)) = f.toFun (M.d (eqv.symm y))
        rw [show f.toFun (M.d (eqv.symm y)) = N.d (f.toFun (eqv.symm y)) from
          LinearMap.congr_fun f.map_d (eqv.symm y)]
        change eqv (eqv.symm (N.d y)) = N.d (eqv (eqv.symm y))
        rw [eqv.apply_symm_apply, eqv.apply_symm_apply] }
  exact
    { hom := f
      inv := invHom
      hom_inv_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun x ↦ eqv.symm_apply_apply x)
      inv_hom_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun y ↦ eqv.apply_symm_apply y) }

/-- Homogeneous generators and coefficient maps with a finite reconstruction formula. -/
structure GradedDualBasis {A B : DifferentialGradedAlgebra.{0, 0} R}
    (T : Bimodule A B) where
  m : ℕ
  sh : Fin m → ℤ
  δ : Fin m → T.rightModule.M
  δ_mem : ∀ s, δ s ∈ T.rightModule.grading (-sh s)
  φ : ∀ s, HomogeneousMap B T.rightModule (regularModule B) (sh s)
  recon : ∀ t : T.rightModule.M,
    t = ∑ s : Fin m, rightMulLin T.rightModule ((φ s).val t) (δ s)

/-- Every homogeneous element `f ∈ Hom_B(T, B)^p` expands along the finite dual basis `φ_s`. -/
lemma GradedDualBasis.expand {A : DifferentialGradedAlgebra.{0, 0} R}
    {B : DifferentialGradedAlgebra.{0, 0} R} {T : Bimodule A B}
    (db : GradedDualBasis T) {p : ℤ} (f : (homDualModule T).grading p) :
    (f : (homDualModule T).M) =
      ∑ s : Fin db.m,
        (homDualSmul T
          (⟨((homDualPresentation T).homogeneousEquiv p f).val (db.δ s),
            by simpa only [add_comm (-db.sh s) p] using
              ((homDualPresentation T).homogeneousEquiv p f).property.1 (-db.sh s) (db.δ s)
                (db.δ_mem s)⟩ : B.grading (p + (-db.sh s)))
          (((homDualPresentation T).homogeneousEquiv (db.sh s)).symm (db.φ s)) :
          (homDualModule T).M) := by
  let φmod (s : Fin db.m) : (homDualModule T).grading (db.sh s) :=
    ((homDualPresentation T).homogeneousEquiv (db.sh s)).symm (db.φ s)
  let b (s : Fin db.m) : B.grading (p + (-db.sh s)) :=
    ⟨((homDualPresentation T).homogeneousEquiv p f).val (db.δ s),
      by simpa only [add_comm (-db.sh s) p] using
        ((homDualPresentation T).homogeneousEquiv p f).property.1 (-db.sh s) (db.δ s)
          (db.δ_mem s)⟩
  let term (s : Fin db.m) : (homDualModule T).grading p :=
    ⟨(homDualSmul T (b s) (φmod s) : (homDualModule T).M),
      mem_grading_congr (show db.sh s + (p + -db.sh s) = p by omega)
        (homDualSmul T (b s) (φmod s)).2⟩
  have hsum : ∑ s : Fin db.m, (homDualSmul T (b s) (φmod s) : (homDualModule T).M) =
      ((∑ s : Fin db.m, term s : (homDualModule T).grading p) : (homDualModule T).M) := by
    rw [Submodule.coe_sum]
  rw [hsum]
  refine homModule_val_ext T (regularModule B) (rfl : p = p) f
    (∑ s : Fin db.m, term s) fun k t ↦ ?_
  let eH : (homDualModule T).grading p ≃ₗ[R]
      HomogeneousMap B T.rightModule (regularModule B) p :=
    (homDualPresentation T).homogeneousEquiv p
  change (eH f).val t.1 = (eH (∑ s : Fin db.m, term s)).val t.1
  rw [map_sum, Submodule.coe_sum, LinearMap.sum_apply]
  have hterm : ∀ s : Fin db.m,
      ((eH (term s)).val t.1 : B.A) =
        (b s : B.A) * ((db.φ s).val t.1 : B.A) := fun s ↦ by
    have hcongr := homogeneousEquiv_val_apply_congr (homDualPresentation T)
      (show p = db.sh s + (p + -db.sh s) by omega) (term s) (homDualSmul T (b s) (φmod s)) rfl t
    refine hcongr.trans ?_
    have hact := homDualBimodule_action_apply T (p + -db.sh s) (db.sh s) k (b s) (φmod s) t
    refine hact.trans ?_
    congr 1
    exact congrArg (fun g : HomogeneousMap B T.rightModule (regularModule B) (db.sh s) ↦
      g.val t.1) (((homDualPresentation T).homogeneousEquiv (db.sh s)).apply_symm_apply (db.φ s))
  simp_rw [hterm]
  have hlin : ∑ s : Fin db.m, (b s : B.A) * ((db.φ s).val t.1 : B.A) =
      ((homDualPresentation T).homogeneousEquiv p f).val
        (∑ s : Fin db.m, rightMulLin T.rightModule ((db.φ s).val t.1) (db.δ s)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    exact (((homDualPresentation T).homogeneousEquiv p f).property.2 ((db.φ s).val t.1) (db.δ s)).symm
  rw [hlin, ← db.recon t.1]
  rfl

/-- **Strict Hom-dual isomorphism**: for `B : DifferentialGradedAlgebra.{0, 0} R` and `T : Bimodule A B`
with a finite graded dual basis, the canonical evaluation map
`evalHom T N : N ⊗_B Hom_B(T, B) ⟶ Hom_B(T, N)` is a strict isomorphism of right DG `A`-modules
for every `N : DifferentialGradedModule B`. -/
@[no_expose] def GradedDualBasis.evalIso {A : DifferentialGradedAlgebra.{0, 0} R}
    {B : DifferentialGradedAlgebra.{0, 0} R} {T : Bimodule A B}
    (db : GradedDualBasis T)
    (N : DifferentialGradedModule.{0, 0, 0} B) :
    tensorObj (homDualBimodule T) N ≅ (homPresentation T N).module := by
  let φmod (s : Fin db.m) : (homDualModule T).grading (db.sh s) :=
    ((homDualPresentation T).homogeneousEquiv (db.sh s)).symm (db.φ s)
  let pureM : N.M →ₗ[R] (homDualModule T).M →ₗ[R] (tensorObj (homDualBimodule T) N).M :=
    (tensorPure (homDualBimodule T) N).toLinearMap
  let invPiece (p : ℤ) :
      (homPresentation T N).module.grading p →ₗ[R] (tensorObj (homDualBimodule T) N).M :=
    { toFun := fun g ↦
        ∑ s : Fin db.m,
          pureM (((homPresentation T N).homogeneousEquiv p g).val (db.δ s)) (φmod s).1
      map_add' := fun g₁ g₂ ↦ by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hadd : (((homPresentation T N).homogeneousEquiv p (g₁ + g₂)).val (db.δ s) : N.M) =
            ((homPresentation T N).homogeneousEquiv p g₁).val (db.δ s) +
            ((homPresentation T N).homogeneousEquiv p g₂).val (db.δ s) :=
          congrArg (fun z : HomogeneousMap B T.rightModule N p ↦ z.val (db.δ s))
            (((homPresentation T N).homogeneousEquiv p).map_add g₁ g₂)
        rw [hadd, map_add, LinearMap.add_apply]
      map_smul' := fun r g ↦ by
        rw [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hsm : (((homPresentation T N).homogeneousEquiv p (r • g)).val (db.δ s) : N.M) =
            r • ((homPresentation T N).homogeneousEquiv p g).val (db.δ s) :=
          congrArg (fun z : HomogeneousMap B T.rightModule N p ↦ z.val (db.δ s))
            (((homPresentation T N).homogeneousEquiv p).map_smul r g)
        rw [hsm, map_smul, LinearMap.smul_apply] }
  let invLin : (homPresentation T N).module.M →ₗ[R] (tensorObj (homDualBimodule T) N).M :=
    (DirectSum.toModule R ℤ _ invPiece).comp
      (DirectSum.decomposeLinearEquiv (homPresentation T N).module.grading).toLinearMap
  have hinv_apply : ∀ (p : ℤ) (g : (homPresentation T N).module.grading p),
      invLin g.1 = ∑ s : Fin db.m,
        pureM (((homPresentation T N).homogeneousEquiv p g).val (db.δ s)) (φmod s).1 := fun p g ↦ by
    change (DirectSum.toModule R ℤ _ invPiece)
      ((DirectSum.decomposeLinearEquiv (homPresentation T N).module.grading) g.1) = _
    rw [DirectSum.decomposeLinearEquiv_apply_coe, DirectSum.toModule_lof]; rfl
  have hright : ∀ w : (homPresentation T N).module.M, (evalHom T N).toFun (invLin w) = w := by
    intro w
    induction w using DirectSum.Decomposition.inductionOn (homPresentation T N).module.grading with
    | zero => rw [map_zero, map_zero]
    | add u v hu hv => rw [map_add, map_add, hu, hv]
    | @homogeneous p g =>
      rw [hinv_apply p g, map_sum]
      let gMap := (homPresentation T N).homogeneousEquiv p g
      let y (s : Fin db.m) : N.grading (p + (-db.sh s)) :=
        ⟨gMap.val (db.δ s), by
          simpa only [add_comm (-db.sh s) p] using gMap.property.1 (-db.sh s) (db.δ s) (db.δ_mem s)⟩
      let term (s : Fin db.m) : (homPresentation T N).module.grading p :=
        ⟨(evalGraded T (y s) (φmod s) : (homPresentation T N).module.M),
          mem_grading_congr (show (p + -db.sh s) + db.sh s = p by omega)
            (evalGraded T (y s) (φmod s)).2⟩
      have hsum_eq : ∑ s : Fin db.m,
            (evalHom T N).toFun (pureM (gMap.val (db.δ s)) (φmod s).1) =
          ((∑ s : Fin db.m, term s : (homPresentation T N).module.grading p) :
            (homPresentation T N).module.M) := by
        rw [Submodule.coe_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        exact (evalHom_pure T N (y s).1 (φmod s).1).trans (evalTotal_eq_evalGraded T N (y s) (φmod s))
      rw [hsum_eq]
      refine homModule_val_ext T N (rfl : p = p) (∑ s : Fin db.m, term s) g fun k t ↦ ?_
      rw [map_sum, Submodule.coe_sum, LinearMap.sum_apply]
      have hterm : ∀ s : Fin db.m,
          (((homPresentation T N).homogeneousEquiv p (term s)).val t.1 : N.M) =
            rightMulLin N ((db.φ s).val t.1) (gMap.val (db.δ s)) := fun s ↦ by
        have hcongr := homogeneousEquiv_val_apply_congr (homPresentation T N)
          (show p = (p + -db.sh s) + db.sh s by omega) (term s) (evalGraded T (y s) (φmod s)) rfl t
        refine hcongr.trans ?_
        rw [homogeneousEquiv_evalGraded, evalPair_apply]
        have hφs : (((homDualPresentation T).homogeneousEquiv (db.sh s)) (φmod s)).val t.1 =
            (db.φ s).val t.1 :=
          congrArg (fun z : HomogeneousMap B T.rightModule (regularModule B) (db.sh s) ↦
            z.val t.1) (((homDualPresentation T).homogeneousEquiv (db.sh s)).apply_symm_apply (db.φ s))
        rw [hφs]; rfl
      simp_rw [hterm]
      have hlin : ∑ s : Fin db.m, rightMulLin N ((db.φ s).val t.1) (gMap.val (db.δ s)) =
          gMap.val (∑ s : Fin db.m, rightMulLin T.rightModule ((db.φ s).val t.1) (db.δ s)) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun s _ ↦ (gMap.property.2 ((db.φ s).val t.1) (db.δ s)).symm
      rw [hlin, ← db.recon t.1]
  have hleft : ∀ z : (tensorObj (homDualBimodule T) N).M, invLin ((evalHom T N).toFun z) = z := by
    let compEnd : (tensorObj (homDualBimodule T) N).M →ₗ[R] (tensorObj (homDualBimodule T) N).M :=
      invLin.comp (evalHom T N).toFun
    have hbal : ∀ (y : N.M) (f : (homDualBimodule T).rightModule.M),
        compEnd ((tensorPure (homDualBimodule T) N).toLinearMap y f) =
          (tensorPure (homDualBimodule T) N).toLinearMap y f := by
      intro y f
      let f' : (homDualModule T).M := f
      change compEnd (pureM y f') = pureM y f'
      induction y using DirectSum.Decomposition.inductionOn N.grading with
      | zero => rw [map_zero, LinearMap.zero_apply, map_zero]
      | add y₁ y₂ hy₁ hy₂ => rw [map_add, LinearMap.add_apply, map_add, hy₁, hy₂]
      | @homogeneous q y =>
        induction f' using DirectSum.Decomposition.inductionOn (homDualModule T).grading with
        | zero => rw [map_zero, map_zero]
        | add f₁ f₂ hf₁ hf₂ => rw [map_add, map_add, hf₁, hf₂]
        | @homogeneous p f =>
          change invLin ((evalHom T N).toFun ((tensorPure (homDualBimodule T) N).toLinearMap y.1 f.1)) =
            pureM y.1 f.1
          rw [evalHom_pure T N y.1 f.1, evalTotal_eq_evalGraded T N y f,
            hinv_apply (q + p) (evalGraded T y f)]
          have hterm : ∀ s : Fin db.m,
              pureM (((homPresentation T N).homogeneousEquiv (q + p) (evalGraded T y f)).val (db.δ s))
                (φmod s).1 =
              pureM y.1
                (homDualSmul T
                  (⟨((homDualPresentation T).homogeneousEquiv p f).val (db.δ s),
                    by simpa only [add_comm (-db.sh s) p] using
                      ((homDualPresentation T).homogeneousEquiv p f).property.1 (-db.sh s)
                        (db.δ s) (db.δ_mem s)⟩ : B.grading (p + (-db.sh s)))
                  (φmod s)).1 := fun s ↦ by
            rw [homogeneousEquiv_evalGraded, evalPair_apply]
            let bs : B.grading (p + (-db.sh s)) :=
              ⟨((homDualPresentation T).homogeneousEquiv p f).val (db.δ s),
                by simpa only [add_comm (-db.sh s) p] using
                  ((homDualPresentation T).homogeneousEquiv p f).property.1 (-db.sh s)
                    (db.δ s) (db.δ_mem s)⟩
            exact (tensorPure (homDualBimodule T) N).balance q (db.sh s) (p + -db.sh s)
              y (φmod s) bs
          simp_rw [hterm]
          rw [← map_sum (pureM y.1)]
          exact congrArg (pureM y.1) (GradedDualBasis.expand db f).symm
    intro z
    exact LinearMap.congr_fun (tensorObj_linearMap_ext (homDualBimodule T) N compEnd LinearMap.id hbal) z
  exact dgModIsoOfBijective (evalHom T N) (Function.bijective_iff_has_inverse.mpr ⟨invLin, hleft, hright⟩)

lemma GradedDualBasis.evalIso_hom {A : DifferentialGradedAlgebra.{0, 0} R}
    {B : DifferentialGradedAlgebra.{0, 0} R} {T : Bimodule A B}
    (db : GradedDualBasis T) (N : DifferentialGradedModule B) :
    (GradedDualBasis.evalIso db N).hom = (evalModuleNatTrans T).app N := by
  unfold GradedDualBasis.evalIso
  rfl

/-- **Derived Hom-dual isomorphism**: for `B : DifferentialGradedAlgebra.{0, 0} R` and `T : Bimodule A B`
with a finite graded dual basis, we have a natural isomorphism of functors
`- ⊗_B^L Hom_B(T, B) ≅ RHom_B(T, -) : D(B) ⥤ D(A)`. -/
def GradedDualBasis.derivedIso {A : DifferentialGradedAlgebra.{0, 0} R}
    {B : DifferentialGradedAlgebra.{0, 0} R} {T : Bimodule A B}
    (db : GradedDualBasis T)
    (hT : (acyclic' B).leftOrthogonal ((toHomotopyCategory B).obj T.rightModule)) :
    derivedTensorFunctor (homDualBimodule T) ≅
      (derivedHomData A B T.rightModule T.leftAction).functor := by
  haveI : ∀ N : DifferentialGradedModule.{0, 0, 0} B,
      IsIso ((evalModuleNatTrans T).app N) := fun N ↦ by
    rw [← GradedDualBasis.evalIso_hom db N]
    exact (GradedDualBasis.evalIso db N).isIso_hom
  haveI : IsIso (evalModuleNatTrans T) := NatIso.isIso_of_isIso_app _
  haveI : ∀ X : HomotopyCategory B, IsIso ((evalHomotopyNatTrans T).app X) := by
    rintro ⟨N⟩
    change IsIso ((evalHomotopyNatTrans T).app ((toHomotopyCategory B).obj N))
    rw [evalHomotopyNatTrans_app T N]
    infer_instance
  haveI : IsIso (evalHomotopyNatTrans T) := NatIso.isIso_of_isIso_app _
  haveI : ∀ X : HomotopyCategory B, IsIso ((evalToDerivedCategoryNatTrans T).app X) := fun X ↦ by
    rw [evalToDerivedCategoryNatTrans_app]
    exact Functor.map_isIso (quasiIsomorphisms' A).Q ((evalHomotopyNatTrans T).app X)
  haveI : IsIso (evalToDerivedCategoryNatTrans T) := NatIso.isIso_of_isIso_app _
  have hQbij : ∀ P : HomotopyCategory B,
      Function.Bijective ((quasiIsomorphisms' B).Q.map :
        ((toHomotopyCategory B).obj T.rightModule ⟶ P) → _) :=
    fun P ↦ bijective_q_map_of_leftOrthogonal hT P
  have hInvHom : (quasiIsomorphisms' B).IsInvertedBy
      (homToDerivedCategory A B T.rightModule T.leftAction) :=
    isInvertedBy_homToDerivedCategory_of_bijective_q_map A B T.rightModule T.leftAction hQbij
  have hInvTensor : (quasiIsomorphisms' B).IsInvertedBy
      (tensorFunctorToDerivedCategory (homDualBimodule T)) := by
    intro X Y s hs
    have h1 : IsIso ((homToDerivedCategory A B T.rightModule T.leftAction).map s) :=
      hInvHom s hs
    have hnat := (evalToDerivedCategoryNatTrans T).naturality s
    -- `(tensorFunctorToDerivedCategory.map s) ≫ (eval.app Y) = (eval.app X) ≫ (hom.map s)`
    have hcomp : IsIso ((tensorFunctorToDerivedCategory (homDualBimodule T)).map s ≫
        (evalToDerivedCategoryNatTrans T).app Y) := by
      rw [hnat]; infer_instance
    exact IsIso.of_isIso_comp_right _ ((evalToDerivedCategoryNatTrans T).app Y)
  haveI : ∀ X : HomotopyCategory B,
      IsIso ((derivedTensorFunctorCounit (homDualBimodule T)).app X) := fun X ↦ by
    obtain ⟨P, s, hs, hP⟩ := exists_trW_leftOrthogonal_of_exists_quasiIso_leftOrthogonal B
      (exists_quasiIso_leftOrthogonal_acyclic B) X
    have hs' : quasiIsomorphisms' B s := by
      rwa [← acyclic_trW_eq_quasiIsomorphisms']
    have hQs : IsIso ((quasiIsomorphisms' B).Q.map s) :=
      Localization.inverts (quasiIsomorphisms' B).Q (quasiIsomorphisms' B) s hs'
    have hTs : IsIso ((tensorFunctorToDerivedCategory (homDualBimodule T)).map s) :=
      hInvTensor s hs'
    have hP_orth : (acyclic' B).leftOrthogonal P := by
      intro Z f hZ; exact hP f (by simpa [acyclic_trW_eq_quasiIsomorphisms'] using hZ)
    have hCounitP : IsIso ((derivedTensorFunctorCounit (homDualBimodule T)).app P) :=
      isIso_derivedTensorFunctorCounit_app_of_leftOrthogonal (homDualBimodule T) P hP_orth
    have hnat := (derivedTensorFunctorCounit (homDualBimodule T)).naturality s
    have : IsIso (((quasiIsomorphisms' B).Q ⋙
        derivedTensorFunctor (homDualBimodule T)).map s) := by
      change IsIso ((derivedTensorFunctor (homDualBimodule T)).map ((quasiIsomorphisms' B).Q.map s))
      infer_instance
    have hcomp : IsIso (((quasiIsomorphisms' B).Q ⋙
        derivedTensorFunctor (homDualBimodule T)).map s ≫
        (derivedTensorFunctorCounit (homDualBimodule T)).app X) := by
      rw [hnat]; infer_instance
    exact IsIso.of_isIso_comp_left (((quasiIsomorphisms' B).Q ⋙
        derivedTensorFunctor (homDualBimodule T)).map s) _
  haveI : IsIso (derivedTensorFunctorCounit (homDualBimodule T)) := NatIso.isIso_of_isIso_app _
  let e : (quasiIsomorphisms' B).Q ⋙ derivedTensorFunctor (homDualBimodule T) ≅
      homToDerivedCategory A B T.rightModule T.leftAction :=
    asIso (derivedTensorFunctorCounit (homDualBimodule T)) ≪≫
      asIso (evalToDerivedCategoryNatTrans T)
  exact (DerivedHomData.functorIsoOfFactorization A B T.rightModule T.leftAction
    (derivedHomData A B T.rightModule T.leftAction) e).symm

end HomDualIso

end IntegralARC.Lift
