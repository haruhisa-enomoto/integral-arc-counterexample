/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Crossing.CutBaseChange
public import IntegralARC.Crossing.ExtendHullBase

/-! # Idempotent cuts of the extended evaluation map

The evaluation map of a Morita bimodule extended along a pair of algebra maps stays a
quasi-isomorphism after cutting by compatible idempotents on both sides, since the cut map is a
retract of the uncut one.
-/

@[expose] public noncomputable section

namespace IntegralARC.Crossing

open CategoryTheory DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule
  DifferentialGraded.Bimodule MulOpposite IntegralARC.Kernel IntegralARC.Lift
  IntegralARC.PuncturedSquare IntegralARC.ProjectiveLine IntegralARC.Line

set_option backward.isDefEq.respectTransparency false

variable {R : Type} [CommRing R] {A B A' B' : DifferentialGradedAlgebra.{0, 0} R}
  {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The evaluation map cut by compatible idempotents is a quasi-isomorphism. -/
theorem cutEval_isQI (T : TwistCol.Data B ι) (φ : A.Hom (TwistEnd.dga T)) (a : A.Hom A')
    (b : B.Hom B') (ρ : A'.Hom (TwistEnd.dga (TwistCol.push b T)))
    (hρ : ∀ x j i, TwistEnd.val (TwistCol.push b T) (ρ.toAlgebraHom (a.toAlgebraHom x)) j i =
      b.toAlgebraHom (TwistEnd.val T (φ.toAlgebraHom x) j i))
    (w : ι → ℕ) (hw : ∀ j i, T.δ j i ≠ 0 → w j < w i)
    (hc : IsIso (adjD (TwistEnd.bimodule T φ)).counit)
    (hun : IsIso (adjD (TwistEnd.bimodule T φ)).unit)
    (hA' : kProj A (restrictScalars a (regularModule A')))
    (hq : QuasiIso ((forgetToCochainComplex A').map (dgaHomToModHom ρ)))
    (e : B.A) (he0 : e ∈ B.grading 0) (hei : e * e = e) (hed : B.d e = 0)
    (eA : A'.A) (hA0 : eA ∈ A'.grading 0) (hAi : eA * eA = eA) (hAd : A'.d eA = 0)
    (hAcomm : ∀ x : A.A, a.toAlgebraHom x * eA = eA * a.toAlgebraHom x)
    (e₂ : B'.A) (h20 : e₂ ∈ B'.grading 0) (h2i : e₂ * e₂ = e₂) (h2d : B'.d e₂ = 0)
    (eB : B'.A) (he₂ : e₂ = b.toAlgebraHom e * eB)
    (hBcomm : ∀ x : B.A, b.toAlgebraHom x * eB = eB * b.toAlgebraHom x)
    (hcut : ∀ j i, TwistEnd.val (TwistCol.push b T) (ρ.toAlgebraHom eA) j i =
      if j = i then b.toAlgebraHom (T.f i) * eB else 0)
    (Φ : GrCpx.Hom
      (GrCpx.ofDGM (tensorObj (oppBim_unflip (leftIdemCut (TwistEnd.bimodule T φ) e he0 hei hed))
        (rightCutRegBim a eA hA0 hAi hAd hAcomm).rightModule))
      (GrCpx.ofDGM (leftIdemCut (TwistEnd.bimodule (TwistCol.push b T) ρ) e₂ h20 h2i h2d)))
    (hΦ : ∀ (s : (rightCutRegBim a eA hA0 hAi hAd hAcomm).rightModule.M)
      (y : (leftIdemCut (TwistEnd.bimodule T φ) e he0 hei hed).M) (j : ι),
      TwistCol.ent (TwistCol.push b T) (Φ.toFun ((tensorPure
        (oppBim_unflip (leftIdemCut (TwistEnd.bimodule T φ) e he0 hei hed)) _).toLinearMap s y)).1 j =
      ∑ l, TwistEnd.val (TwistCol.push b T) (ρ.toAlgebraHom s.1) j l *
        b.toAlgebraHom (TwistCol.ent T y.1 l)) :
    GrCpx.IsQI Φ := by
  let P := TwistEnd.bimodule T φ
  let Tp := TwistCol.push b T
  let YC := leftIdemCut P e he0 hei hed
  let uY := oppBim_unflip YC
  let N := restrictScalars a (regularModule A')
  let W := (rightCutRegBim a eA hA0 hAi hAd hAcomm).rightModule
  let Z := leftIdemCut (TwistEnd.bimodule Tp ρ) e₂ h20 h2i h2d
  let inc : W ⟶ N :=
    { toFun := Submodule.subtype _
      map_smul := fun _ _ ↦ rfl
      map_grading := fun _ _ h ↦ h
      map_d := LinearMap.ext fun _ ↦ rfl }
  let prj : N ⟶ W :=
    { toFun :=
        { toFun := fun x ↦
            let x' : A'.A := x
            ⟨x' * eA, by change x' * eA * eA = x' * eA; rw [mul_assoc, hAi]⟩
          map_add' := fun u v ↦ Subtype.ext (by
            let u' : A'.A := u; let v' : A'.A := v; exact add_mul u' v' eA)
          map_smul' := fun c u ↦ Subtype.ext (by
            let u' : A'.A := u; exact smul_mul_assoc c u' eA) }
      map_smul := fun x r ↦ Subtype.ext (by
        let x' : A'.A := x
        change x' * a.toAlgebraHom r * eA = x' * eA * a.toAlgebraHom r
        rw [mul_assoc, hAcomm, ← mul_assoc])
      map_grading := fun m x hx ↦ by
        let x' : A'.A := x
        change x' * eA ∈ A'.grading m
        have h := SetLike.mul_mem_graded (show x' ∈ A'.grading m from hx) hA0
        rwa [add_zero] at h
      map_d := LinearMap.ext fun x ↦ Subtype.ext (by
        let x' : A'.A := x
        change A'.d x' * eA = A'.d (x' * eA)
        exact (dga_d_mul_right_deg0 hA0 hAd x').symm) }
  have hip : inc ≫ prj = 𝟙 W :=
    DifferentialGradedModule.Hom.ext (LinearMap.ext fun x ↦ Subtype.ext (by
      change x.1 * eA = x.1; exact x.2))
  obtain ⟨i, hi⟩ := exists_tensorCutIso W P e he0 hei hed
  have hi1 : ∀ x, i.inv.toFun (i.hom.toFun x) = x :=
    LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun i.hom_inv_id)
  let Fi := (tensorCompFunctor P).map inc
  let Fp := (tensorCompFunctor P).map prj
  have hFip : ∀ x, Fp.toFun (Fi.toFun x) = x := by
    have h : Fi ≫ Fp = 𝟙 _ := by
      rw [← Functor.map_comp, hip]; exact (tensorCompFunctor P).map_id W
    exact LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun h)
  let corner : (tensorObj P W).M →ₗ[R] (idemCorner (tensorObj P W) e he0 hed).M :=
    { toFun := fun x ↦ (⟨op e • x, by
        change op e • op e • x = _; rw [← mul_smul, ← op_mul, hei]⟩ : idemCornerSub (tensorObj P W) e)
      map_add' := fun _ _ ↦ Subtype.ext (smul_add _ _ _)
      map_smul' := fun c _ ↦ Subtype.ext (smul_comm _ c _) }
  let iX : GrCpx.Hom (GrCpx.ofDGM (tensorObj uY W)) (GrCpx.ofDGM (tensorObj P N)) :=
    { toFun := Fi.toFun.comp ((idemCornerSub (tensorObj P W) e).subtype.comp i.hom.toFun)
      map_gr := fun m x hx ↦ Fi.map_grading m _ (i.hom.map_grading m x hx)
      map_d := fun x ↦ by
        have h1 := congrArg Subtype.val (LinearMap.congr_fun i.hom.map_d x)
        exact (congrArg Fi.toFun h1).trans (LinearMap.congr_fun Fi.map_d _) }
  let rX : GrCpx.Hom (GrCpx.ofDGM (tensorObj P N)) (GrCpx.ofDGM (tensorObj uY W)) :=
    { toFun := i.inv.toFun.comp (corner.comp Fp.toFun)
      map_gr := fun m x hx ↦ i.inv.map_grading m _ (by
        change op e • Fp.toFun x ∈ (tensorObj P W).grading m
        simpa using (tensorObj P W).smul_mem m 0 _ e (Fp.map_grading m x hx) he0)
      map_d := fun x ↦ by
        have h1 : corner (Fp.toFun ((tensorObj P N).d x)) =
            (idemCorner (tensorObj P W) e he0 hed).d (corner (Fp.toFun x)) := Subtype.ext (by
          change op e • Fp.toFun ((tensorObj P N).d x) = (tensorObj P W).d (op e • Fp.toFun x)
          rw [d_op_idem_smul _ he0 hed]
          exact congrArg (op e • ·) (LinearMap.congr_fun Fp.map_d x))
        exact (congrArg i.inv.toFun h1).trans (LinearMap.congr_fun i.inv.map_d _) }
  let M := restrictScalars b (TwistCol.module Tp)
  let iY : GrCpx.Hom (GrCpx.ofDGM Z) (GrCpx.ofDGM M) :=
    { toFun := { toFun := fun z ↦ z.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      map_gr := fun _ _ h ↦ h
      map_d := fun _ ↦ rfl }
  let rY : GrCpx.Hom (GrCpx.ofDGM M) (GrCpx.ofDGM Z) :=
    { toFun :=
        { toFun := fun z ↦
            let z' : (TwistCol.module Tp).M := z
            ⟨op e₂ • z', by change op e₂ • op e₂ • z' = _; rw [← mul_smul, ← op_mul, h2i]⟩
          map_add' := fun u v ↦ Subtype.ext (by
            let u' : (TwistCol.module Tp).M := u; let v' : (TwistCol.module Tp).M := v
            exact smul_add (op e₂) u' v')
          map_smul' := fun c u ↦ Subtype.ext (by
            let u' : (TwistCol.module Tp).M := u
            exact smul_comm (op e₂) c u') }
      map_gr := fun m z hz ↦ by
        let z' : (TwistCol.module Tp).M := z
        change op e₂ • z' ∈ (TwistCol.module Tp).grading m
        simpa using (TwistCol.module Tp).smul_mem m 0 z' e₂ hz h20
      map_d := fun z ↦ Subtype.ext (by
        let z' : (TwistCol.module Tp).M := z
        exact (d_op_idem_smul (TwistCol.module Tp) h20 h2d z').symm) }
  let t := pushEval T φ a b ρ hρ
  let f' : GrCpx.Hom (GrCpx.ofDGM (tensorObj P N)) (GrCpx.ofDGM M) := dgmHomToGrCpx t
  have hf' : GrCpx.IsQI f' := by
    have h := isQuasiIsomorphism_of_quasiIso t (pushEval_quasiIso T φ a b ρ hρ w hw hc hun hA' hq)
    refine ⟨fun m y hy hdy ↦ ?_, fun m x hx hdx ⟨y, hy, hdy⟩ ↦ ?_⟩
    · obtain ⟨x, hx, hdx, z, hz, hdz⟩ := (h m).1 y hy hdy
      exact ⟨x, -z, hx, hdx, neg_mem hz, by rw [map_neg]; exact (congrArg Neg.neg hdz).trans (neg_sub _ _)⟩
    · obtain ⟨z, hz, hdz⟩ := (h (m + 1)).2 x hx hdx ⟨y, by rwa [add_sub_cancel_right], hdy⟩
      exact ⟨z, by rwa [add_sub_cancel_right] at hz, hdz⟩
  have hρcut : ∀ (x : A'.A) (j l : ι), TwistEnd.val Tp (ρ.toAlgebraHom (x * eA)) j l =
      TwistEnd.val Tp (ρ.toAlgebraHom x) j l * eB := fun x j l ↦ by
    rw [map_mul]
    change ∑ k, TwistEnd.val Tp (ρ.toAlgebraHom x) j k * TwistEnd.val Tp (ρ.toAlgebraHom eA) k l = _
    rw [Finset.sum_eq_single l (fun k _ hk ↦ by rw [hcut, if_neg hk, mul_zero]) (by simp), hcut,
      if_pos rfl, ← mul_assoc]
    exact congrArg (· * eB) ((ρ.toAlgebraHom x).cut j l).2
  refine GrCpx.isQI_of_retract iX rX (fun x ↦ ?_) iY rY (fun y ↦ Subtype.ext y.2) ?_ ?_ hf'
  · change i.inv.toFun (corner (Fp.toFun (Fi.toFun (i.hom.toFun x).1))) = x
    rw [hFip]
    have h1 : corner (i.hom.toFun x).1 = i.hom.toFun x := Subtype.ext (i.hom.toFun x).2
    rw [h1, hi1]
  · exact LinearMap.congr_fun (tensorObj_linearMap_ext uY W (f'.toFun.comp iX.toFun)
      (iY.toFun.comp Φ.toFun) fun s y ↦ by
        change t.toFun (Fi.toFun (i.hom.toFun (pureT (J := uY) W s y)).1) =
          (Φ.toFun (pureT (J := uY) W s y)).1
        rw [show (i.hom.toFun (pureT (J := uY) W s y)).1 = pureT (J := P) W s y.1 from hi s y,
          tensorCompFunctor_map_pure' P inc s y.1]
        refine (pushEval_pure T φ a b ρ hρ s.1 y.1).trans ?_
        exact TwistCol.ent_ext Tp (funext fun j ↦ (hΦ s y j).symm))
  · exact LinearMap.congr_fun (tensorObj_linearMap_ext P N (Φ.toFun.comp rX.toFun)
      (rY.toFun.comp f'.toFun) fun s y ↦ by
        let s' : A'.A := s
        let yc : YC.M := ⟨op e • y, by
          change op e • op e • y = _; rw [← mul_smul, ← op_mul, hei]⟩
        change Φ.toFun (i.inv.toFun (corner (Fp.toFun (pureT (J := P) N s y)))) =
          rY.toFun (t.toFun (pureT (J := P) N s y))
        have h1 : corner (Fp.toFun (pureT (J := P) N s y)) =
            i.hom.toFun (pureT (J := uY) W (prj.toFun s) yc) := Subtype.ext (by
          change op e • Fp.toFun (pureT (J := P) N s y) = _
          rw [tensorCompFunctor_map_pure' P prj s y, hi]
          exact ((tensorPure P W).map_right (prj.toFun s) y e).symm)
        rw [h1, hi1]
        refine Subtype.ext (TwistCol.ent_ext Tp (funext fun j ↦ (hΦ (prj.toFun s) yc j).trans ?_))
        have h2 : t.toFun (pureT (J := P) N s y) =
            TwistEnd.mulVec Tp (ρ.toAlgebraHom s') (twistPushLin b T y) :=
          pushEval_pure T φ a b ρ hρ s' y
        change ∑ l, TwistEnd.val Tp (ρ.toAlgebraHom (s' * eA)) j l *
            b.toAlgebraHom (TwistCol.ent T y l * e) =
          TwistCol.ent Tp (t.toFun (pureT (J := P) N s y)) j * e₂
        rw [h2]
        change _ = (∑ l, TwistEnd.val Tp (ρ.toAlgebraHom s') j l *
          b.toAlgebraHom (TwistCol.ent T y l)) * e₂
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [hρcut, he₂, map_mul, mul_assoc, mul_assoc, ← mul_assoc eB, ← hBcomm, mul_assoc,
          hBcomm e])

end IntegralARC.Crossing
