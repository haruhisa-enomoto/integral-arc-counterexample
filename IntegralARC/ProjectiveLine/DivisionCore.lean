/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.DivisionStep5
public import IntegralARC.ProjectiveLine.SuccTriBasic
public import IntegralARC.Crossing.DiagRes
public import IntegralARC.Kernel.BimoduleResolution
public import IntegralARC.Kernel.ColumnRestrict
public import IntegralARC.Kernel.TwistColOps
public import IntegralARC.Kernel.ProjectiveRestriction
public import IntegralARC.Kernel.FreeTwistedExtProj
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedCategoryProducts

/-! # Composition and comparison with the diagonal

For a pair of twisted complexes with compatible vertex actions, compress the
tensor product using their diagonal idempotents. The isomorphism
`rHom_comp_twistEnd_iso` computes the composite of the two derived functors
by this smaller complex.

To compare the result to the identity, restrict the left action along the
localization. A map from the diagonal resolution then amounts to eight
closed vertex elements and an arrow homotopy for each generator.
`p1Comp_rHom_iso_id_of_idBimMap` shows that acyclicity on the eight vertices
suffices. The two applications are in `Crossing.SuccEquiv`.
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open MulOpposite TauCeti TauCeti.PathAlgebra
open DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule
  DifferentialGraded.Bimodule
open IntegralARC.Lift IntegralARC.Lift.FiniteDirectedDGA IntegralARC.Kernel
  IntegralARC.Kernel.TwistCol IntegralARC.Kernel.Env IntegralARC.Crossing
  IntegralARC.PuncturedSquare
open scoped TensorProduct GradedTensorProduct BigOperators

set_option backward.isDefEq.respectTransparency false

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

local instance (priority := high) dcAlgModHigh {R : Type 0} [CommRing R]
    (A : DifferentialGradedAlgebra.{0, 0} R) : Module R A.A := A.isAlg.toModule

local instance (priority := high) dcModModHigh {R : Type 0} [CommRing R]
    {A : DifferentialGradedAlgebra.{0, 0} R} (M : DifferentialGradedModule.{0, 0, 0} A) :
    Module R M.M := M.module

/-! ## Section 0: Small shared helpers -/

section Helpers

variable {R : Type} [CommRing R]

def dgIsoOfInv_dc {A : DifferentialGradedAlgebra.{0, 0} R}
    {X Y : DifferentialGradedModule.{0, 0, 0} A} (f : X ⟶ Y) (g : Y.M →ₗ[R] X.M)
    (hfg : ∀ x, g (f.toFun x) = x) (hgf : ∀ y, f.toFun (g y) = y)
    (hgr : ∀ n y, y ∈ Y.grading n → g y ∈ X.grading n) : X ≅ Y :=
  let gHom : Y ⟶ X :=
    { toFun := g
      map_smul := fun y a ↦ Function.LeftInverse.injective hfg (by rw [hgf, f.map_smul, hgf])
      map_grading := hgr
      map_d := LinearMap.ext fun y ↦ by
        change g (Y.d y) = X.d (g y)
        apply Function.LeftInverse.injective hfg
        rw [hgf]
        have hd := LinearMap.congr_fun f.map_d (g y)
        change f.toFun (X.d (g y)) = Y.d (f.toFun (g y)) at hd
        rw [hgf] at hd; exact hd.symm }
  { hom := f
    inv := gHom
    hom_inv_id := DifferentialGradedModule.Hom.ext (LinearMap.ext hfg)
    inv_hom_id := DifferentialGradedModule.Hom.ext (LinearMap.ext hgf) }

private lemma lact_twistEnd {A S : DifferentialGradedAlgebra.{0, 0} R}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : TwistCol.Data S ι) (ρ : A.Hom (TwistEnd.dga T))
    (a : A.A) (y : (TwistCol.module T).M) :
    lact (TwistEnd.bimodule T ρ) a y = TwistEnd.mulVec T (ρ.toAlgebraHom a) y := by
  induction a using DirectSum.Decomposition.inductionOn A.grading with
  | zero =>
    refine TwistCol.ent_ext T (funext fun j ↦ ?_)
    have h0 : lact (TwistEnd.bimodule T ρ) 0 y = 0 := by
      simp only [lact, map_zero, LinearMap.zero_apply]
    change TwistCol.ent T (lact (TwistEnd.bimodule T ρ) 0 y) j =
      ∑ i, TwistEnd.val T (ρ.toAlgebraHom 0) j i * TwistCol.ent T y i
    rw [h0, map_zero]
    exact (Finset.sum_eq_zero fun i _ ↦ by
      change (0 : S.A) * _ = 0; exact zero_mul _).symm
  | add a₁ a₂ h₁ h₂ =>
    refine TwistCol.ent_ext T (funext fun j ↦ ?_)
    have ha : lact (TwistEnd.bimodule T ρ) (a₁ + a₂) y =
        lact (TwistEnd.bimodule T ρ) a₁ y + lact (TwistEnd.bimodule T ρ) a₂ y := by
      simp only [lact, map_add, LinearMap.add_apply]
    change TwistCol.ent T (lact (TwistEnd.bimodule T ρ) (a₁ + a₂) y) j =
      ∑ i, TwistEnd.val T (ρ.toAlgebraHom (a₁ + a₂)) j i * TwistCol.ent T y i
    rw [ha, TwistCol.ent_add, Pi.add_apply, h₁, h₂, map_add]
    change (∑ i, TwistEnd.val T (ρ.toAlgebraHom a₁) j i * TwistCol.ent T y i) +
        (∑ i, TwistEnd.val T (ρ.toAlgebraHom a₂) j i * TwistCol.ent T y i) =
      ∑ i, (TwistEnd.val T (ρ.toAlgebraHom a₁) j i + TwistEnd.val T (ρ.toAlgebraHom a₂) j i) *
        TwistCol.ent T y i
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (add_mul _ _ _).symm
  | @homogeneous n a =>
    change leftActionTotal A S (TwistCol.module T) (TwistEnd.bimodule T ρ).leftAction.val a.1 y = _
    rw [leftActionTotal_apply A S (TwistCol.module T) (TwistEnd.bimodule T ρ).leftAction.val n a]
    induction y using DirectSum.Decomposition.inductionOn (TwistCol.module T).grading with
    | zero =>
      rw [map_zero]
      refine (TwistCol.ent_ext T (funext fun j ↦ ?_)).symm
      change ∑ i, TwistEnd.val T _ j i * 0 = 0
      exact Finset.sum_eq_zero fun i _ ↦ mul_zero _
    | add y₁ y₂ h₁ h₂ =>
      change totalizeCochain S (TwistCol.module T) n ((TwistEnd.bimodule T ρ).leftAction.val.action n a)
        (y₁ + y₂) = _
      rw [map_add]
      refine TwistCol.ent_ext T (funext fun j ↦ ?_)
      rw [TwistCol.ent_add, Pi.add_apply]
      have h1 : TwistCol.ent T (totalizeCochain S (TwistCol.module T) n ((TwistEnd.bimodule T ρ).leftAction.val.action n a) y₁) j +
          TwistCol.ent T (totalizeCochain S (TwistCol.module T) n ((TwistEnd.bimodule T ρ).leftAction.val.action n a) y₂) j =
          TwistCol.ent T (TwistEnd.mulVec T (ρ.toAlgebraHom a.1) y₁) j +
          TwistCol.ent T (TwistEnd.mulVec T (ρ.toAlgebraHom a.1) y₂) j :=
        congrArg₂ (· + ·) (congrArg (fun z ↦ TwistCol.ent T z j) h₁) (congrArg (fun z ↦ TwistCol.ent T z j) h₂)
      refine h1.trans ?_
      change (∑ i, TwistEnd.val T _ j i * TwistCol.ent T y₁ i) +
          (∑ i, TwistEnd.val T _ j i * TwistCol.ent T y₂ i) =
        ∑ i, TwistEnd.val T _ j i * (TwistCol.ent T y₁ i + TwistCol.ent T y₂ i)
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ (mul_add _ _ _).symm
    | @homogeneous q y =>
      rw [totalizeCochain_apply_of_eq S (TwistCol.module T) n q (q + n) rfl _ y]
      dsimp only [TwistEnd.bimodule, Submodule.coe_subtype]
      erw [bimoduleOfAction_action]; rfl

private lemma isIso_toD_of_restrict_right {A B : DifferentialGradedAlgebra.{0, 0} R}
    {X Y : DifferentialGradedModule.{0, 0, 0} (tensorAlgebra A B)} (f : X ⟶ Y)
    (hf : IsIso ((toD' B).map ((restrictScalarsFunctor (tensorIncludeRightHom (oppAlgebra A) B)).map f))) :
    IsIso ((toD' (tensorAlgebra A B)).map f) := by
  change IsIso ((quasiIsomorphisms' B).Q.map ((toHomotopyCategory B).map _)) at hf
  change IsIso ((quasiIsomorphisms' (tensorAlgebra A B)).Q.map ((toHomotopyCategory (tensorAlgebra A B)).map f))
  rw [isIso_Q_map_iff_isZero_cone, isZero_dQ_iff] at hf ⊢
  exact hf

private lemma isIso_restrict_right_of_toD {A B : DifferentialGradedAlgebra.{0, 0} R}
    {X Y : DifferentialGradedModule.{0, 0, 0} (tensorAlgebra A B)} (f : X ⟶ Y)
    (hf : IsIso ((toD' (tensorAlgebra A B)).map f)) :
    IsIso ((toD' B).map ((restrictScalarsFunctor (tensorIncludeRightHom (oppAlgebra A) B)).map f)) := by
  change IsIso ((quasiIsomorphisms' (tensorAlgebra A B)).Q.map ((toHomotopyCategory (tensorAlgebra A B)).map f)) at hf
  change IsIso ((quasiIsomorphisms' B).Q.map ((toHomotopyCategory B).map _))
  rw [isIso_Q_map_iff_isZero_cone, isZero_dQ_iff] at hf ⊢
  exact hf

private lemma sum_eP1_eq_one (R : Type) [CommRing R] :
    ∑ v : Fin 8, eP1 (withPin := true) R v = (1 : (p1Alg R true).A) := by
  let : Quiver.{0} (Fin 8) := p1DiagQuiver true
  exact (one_def (k := R) (Q := Fin 8)).symm

private lemma eP1_mul_of_ne (R : Type) [CommRing R] {v w : Fin 8} (h : v ≠ w) :
    eP1 (withPin := true) R v * eP1 (withPin := true) R w = 0 := by
  letI : Quiver.{0} (Fin 8) := p1DiagQuiver true
  exact vertexIdempotent_mul_vertexIdempotent_of_ne h

end Helpers

/-! ## Section 1: Sequential composition of `TwistEnd` bimodules -/

section CompTwist

variable {R : Type} [CommRing R]

/-- Compressed index type for composing two twisted complexes with compatibility predicate `keep`. -/
abbrev CompIdx {β α : Type} (keep : β → α → Prop) : Type :=
  { p : β × α // keep p.1 p.2 }

private lemma compTwist_deltaM_eq_zero_of_ne {U V : DifferentialGradedAlgebra.{0, 0} R}
    {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (dataM : TwistCol.Data U α) (ρM : V.Hom (TwistEnd.dga dataM))
    (dataN : TwistCol.Data V β)
    (keep : β → α → Prop) [∀ b a, Decidable (keep b a)]
    (hdiag : ∀ b a' a, TwistEnd.val dataM (ρM.toAlgebraHom (dataN.f b)) a' a =
      if a' = a ∧ keep b a' then dataM.f a' else 0)
    (b : β) {a' a : α} (hne : keep b a' ≠ keep b a) : dataM.δ a' a = 0 := by
  by_cases ha : keep b a
  · have ha' : ¬ keep b a' := fun h ↦ hne (propext ⟨fun _ ↦ ha, fun _ ↦ h⟩)
    have hd := congrArg (fun M : TwistEnd.Mat dataM ↦ TwistEnd.val dataM M a' a)
      (show TwistEnd.dLin dataM (ρM.toAlgebraHom (dataN.f b)) =
        ρM.toAlgebraHom (V.d (dataN.f b)) from (ρM.map_d _).symm)
    rw [TwistEnd.val_dLin_homog dataM (ρM.map_grading 0 _ (dataN.f_mem b)),
      Int.negOnePow_zero, Units.val_one, one_zsmul, hdiag b a' a,
      ite_eq_right (fun h ↦ ha' h.2), map_zero, smul_zero, add_zero] at hd
    have h1 : ∑ c, dataM.δ a' c * TwistEnd.val dataM (ρM.toAlgebraHom (dataN.f b)) c a =
        dataM.δ a' a := by
      rw [Finset.sum_eq_single a (fun c _ hc ↦ by
            rw [hdiag, ite_eq_right (fun h ↦ hc h.1), mul_zero]) (by simp),
        hdiag, ite_eq_left ⟨rfl, ha⟩, dataM.δ_right]
    have h2 : ∑ c, TwistEnd.val dataM (ρM.toAlgebraHom (dataN.f b)) a' c * dataM.δ c a = 0 :=
      Finset.sum_eq_zero fun c _ ↦ by
        rw [hdiag, ite_eq_right (fun h ↦ ha' h.2), zero_mul]
    rw [h1, h2, sub_zero, dataN.f_d, map_zero] at hd; exact hd
  · have ha' : keep b a' := by
      by_contra h; exact hne (propext ⟨fun x ↦ (h x).elim, fun x ↦ (ha x).elim⟩)
    have hd := congrArg (fun M : TwistEnd.Mat dataM ↦ TwistEnd.val dataM M a' a)
      (show TwistEnd.dLin dataM (ρM.toAlgebraHom (dataN.f b)) =
        ρM.toAlgebraHom (V.d (dataN.f b)) from (ρM.map_d _).symm)
    rw [TwistEnd.val_dLin_homog dataM (ρM.map_grading 0 _ (dataN.f_mem b)),
      Int.negOnePow_zero, Units.val_one, one_zsmul, hdiag b a' a,
      ite_eq_right (fun (h : a' = a ∧ keep b a') ↦ ha (h.1 ▸ h.2)), map_zero, smul_zero, add_zero] at hd
    have h1 : ∑ c, dataM.δ a' c * TwistEnd.val dataM (ρM.toAlgebraHom (dataN.f b)) c a = 0 :=
      Finset.sum_eq_zero fun c _ ↦ by
        rw [hdiag, ite_eq_right (fun (h : c = a ∧ keep b c) ↦ ha (h.1 ▸ h.2)), mul_zero]
    have h2 : ∑ c, TwistEnd.val dataM (ρM.toAlgebraHom (dataN.f b)) a' c * dataM.δ c a =
        dataM.δ a' a := by
      rw [Finset.sum_eq_single a' (fun c _ hc ↦ by
            rw [hdiag, ite_eq_right (fun h ↦ hc h.1.symm), zero_mul]) (by simp),
        hdiag, ite_eq_left ⟨rfl, ha'⟩, dataM.δ_left]
    rw [h1, h2, zero_sub, dataN.f_d, map_zero] at hd
    exact neg_eq_zero.mp (hd.trans rfl)

lemma compTwist_entry_eq_zero_of_not_keep_left {U V : DifferentialGradedAlgebra.{0, 0} R}
    {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (dataM : TwistCol.Data U α) (ρM : V.Hom (TwistEnd.dga dataM))
    (dataN : TwistCol.Data V β)
    (keep : β → α → Prop) [∀ b a, Decidable (keep b a)]
    (hdiag : ∀ b a' a, TwistEnd.val dataM (ρM.toAlgebraHom (dataN.f b)) a' a =
      if a' = a ∧ keep b a' then dataM.f a' else 0)
    {b : β} {x : V.A} (hfx : dataN.f b * x = x) {a' a : α} (h : ¬ keep b a') :
    TwistEnd.val dataM (ρM.toAlgebraHom x) a' a = 0 := by
  rw [← hfx, map_mul]
  change ∑ c, TwistEnd.val dataM (ρM.toAlgebraHom (dataN.f b)) a' c *
    TwistEnd.val dataM (ρM.toAlgebraHom x) c a = 0
  exact Finset.sum_eq_zero fun c _ ↦ by
    rw [hdiag, ite_eq_right (fun hc ↦ h hc.2), zero_mul]

/-- Compressed composite twisted complex `dataN ∘_{ρM} dataM` on `CompIdx keep`. -/
def compTwistData {U V : DifferentialGradedAlgebra.{0, 0} R}
    {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (dataM : TwistCol.Data U α) (ρM : V.Hom (TwistEnd.dga dataM))
    (dataN : TwistCol.Data V β)
    (keep : β → α → Prop) [∀ b a, Decidable (keep b a)]
    (hdiag : ∀ b a' a, TwistEnd.val dataM (ρM.toAlgebraHom (dataN.f b)) a' a =
      if a' = a ∧ keep b a' then dataM.f a' else 0) :
    TwistCol.Data U (CompIdx keep) where
  deg p := dataN.deg p.1.1 + dataM.deg p.1.2
  f p := dataM.f p.1.2
  f_mem p := dataM.f_mem p.1.2
  f_idem p := dataM.f_idem p.1.2
  f_d p := dataM.f_d p.1.2
  δ j i :=
    TwistEnd.val dataM (ρM.toAlgebraHom (dataN.δ j.1.1 i.1.1)) j.1.2 i.1.2 +
      if j.1.1 = i.1.1 then TwistCol.sgn dataN i.1.1 • dataM.δ j.1.2 i.1.2 else 0
  δ_mem j i := by
    refine add_mem ?_ ?_
    · have h := ρM.map_grading _ _ (dataN.δ_mem j.1.1 i.1.1) j.1.2 i.1.2
      convert h using 2; ring
    · split_ifs with hb
      · rw [hb]; refine zsmul_mem ?_ _
        have h := dataM.δ_mem j.1.2 i.1.2
        convert h using 2; ring
      · exact Submodule.zero_mem _
  δ_left j i := by
    rw [mul_add, (ρM.toAlgebraHom (dataN.δ j.1.1 i.1.1) |>.cut j.1.2 i.1.2).1]
    congr 1; split_ifs
    · rw [mul_smul_comm, dataM.δ_left]
    · exact mul_zero _
  δ_right j i := by
    rw [add_mul, (ρM.toAlgebraHom (dataN.δ j.1.1 i.1.1) |>.cut j.1.2 i.1.2).2]
    congr 1; split_ifs
    · rw [smul_mul_assoc, dataM.δ_right]
    · exact zero_mul _
  mc j i := by
    rcases j with ⟨⟨b', a'⟩, hj⟩
    rcases i with ⟨⟨b, a⟩, hi⟩
    let d1 (x y : β × α) : U.A :=
      TwistEnd.val dataM (ρM.toAlgebraHom (dataN.δ x.1 y.1)) x.2 y.2
    let d2 (x y : β × α) : U.A :=
      if x.1 = y.1 then TwistCol.sgn dataN y.1 • dataM.δ x.2 y.2 else 0
    have hd1_zero : ∀ b1 b2 a1 a2, ¬ keep b1 a1 → d1 (b1, a1) (b2, a2) = 0 := fun b1 b2 a1 a2 h ↦
      compTwist_entry_eq_zero_of_not_keep_left dataM ρM dataN keep hdiag (dataN.δ_left b1 b2) h
    have hdM_keep : ∀ b0 a1 a2, keep b0 a1 ≠ keep b0 a2 → dataM.δ a1 a2 = 0 :=
      compTwist_deltaM_eq_zero_of_ne dataM ρM dataN keep hdiag
    have hsum_d11 : ∑ m : CompIdx keep, d1 (b', a') m.1 * d1 m.1 (b, a) =
        ∑ bm : β, TwistEnd.val dataM (ρM.toAlgebraHom (dataN.δ b' bm * dataN.δ bm b)) a' a := by
      have hsub : ∑ m : CompIdx keep, d1 (b', a') m.1 * d1 m.1 (b, a) =
          ∑ m : β × α, d1 (b', a') m * d1 m (b, a) :=
        (sum_subtype_of_zero (fun m : β × α ↦ keep m.1 m.2) (fun m ↦ d1 (b', a') m * d1 m (b, a))
          fun m hm ↦ by rw [hd1_zero m.1 b m.2 a hm, mul_zero]).symm
      rw [hsub, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun bm _ ↦ ?_
      rw [map_mul]; rfl
    have hsum_d12 : ∑ m : CompIdx keep, d1 (b', a') m.1 * d2 m.1 (b, a) =
        TwistCol.sgn dataN b • ∑ c : α, d1 (b', a') (b, c) * dataM.δ c a := by
      have hsub : ∑ m : CompIdx keep, d1 (b', a') m.1 * d2 m.1 (b, a) =
          ∑ m : β × α, d1 (b', a') m * d2 m (b, a) :=
        (sum_subtype_of_zero (fun m : β × α ↦ keep m.1 m.2) (fun m ↦ d1 (b', a') m * d2 m (b, a))
          fun m hm ↦ by
          dsimp only [d2]; split_ifs with hb
          · rw [hb] at hm
            rw [hdM_keep b m.2 a (fun heq ↦ hm (heq ▸ hi)), smul_zero, mul_zero]
          · exact mul_zero _).symm
      rw [hsub, Fintype.sum_prod_type, Finset.sum_eq_single b (fun bm _ hbm ↦
            Finset.sum_eq_zero fun c _ ↦ by dsimp only [d2]; rw [ite_eq_right hbm, mul_zero]) (by simp),
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ by
        dsimp only [d2]; rw [ite_eq_left rfl, mul_smul_comm]
    have hsum_d21 : ∑ m : CompIdx keep, d2 (b', a') m.1 * d1 m.1 (b, a) =
        TwistCol.sgn dataN b' • ∑ c : α, dataM.δ a' c * d1 (b', c) (b, a) := by
      have hsub : ∑ m : CompIdx keep, d2 (b', a') m.1 * d1 m.1 (b, a) =
          ∑ m : β × α, d2 (b', a') m * d1 m (b, a) :=
        (sum_subtype_of_zero (fun m : β × α ↦ keep m.1 m.2) (fun m ↦ d2 (b', a') m * d1 m (b, a))
          fun m hm ↦ by rw [hd1_zero m.1 b m.2 a hm, mul_zero]).symm
      rw [hsub, Fintype.sum_prod_type, Finset.sum_eq_single b' (fun bm _ hbm ↦
            Finset.sum_eq_zero fun c _ ↦ by
              dsimp only [d2]; rw [ite_eq_right (Ne.symm hbm), zero_mul]) (by simp),
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ by
        dsimp only [d2]; rw [ite_eq_left rfl, smul_mul_assoc]
    have hsum_d22 : ∑ m : CompIdx keep, d2 (b', a') m.1 * d2 m.1 (b, a) =
        if b' = b then ∑ c : α, dataM.δ a' c * dataM.δ c a else 0 := by
      have hsub : ∑ m : CompIdx keep, d2 (b', a') m.1 * d2 m.1 (b, a) =
          ∑ m : β × α, d2 (b', a') m * d2 m (b, a) :=
        (sum_subtype_of_zero (fun m : β × α ↦ keep m.1 m.2) (fun m ↦ d2 (b', a') m * d2 m (b, a))
          fun m hm ↦ by
          dsimp only [d2]; split_ifs with h1 h2
          · rw [h2] at hm; rw [hdM_keep b m.2 a (fun heq ↦ hm (heq ▸ hi)), smul_zero, mul_zero]
          · exact mul_zero _
          · exact zero_mul _
          · exact mul_zero _).symm
      rw [hsub, Fintype.sum_prod_type]
      by_cases hb : b' = b
      · subst hb; rw [ite_eq_left rfl, Finset.sum_eq_single b' (fun bm _ hbm ↦
          Finset.sum_eq_zero fun c _ ↦ by dsimp only [d2]; rw [ite_eq_right hbm, mul_zero]) (by simp)]
        refine Finset.sum_congr rfl fun c _ ↦ by
          dsimp only [d2]
          rw [ite_eq_left rfl, ite_eq_left rfl, smul_mul_assoc, mul_smul_comm, smul_smul, TwistCol.sgn,
            ← Units.val_mul, Int.units_mul_self, Units.val_one, one_zsmul]
      · rw [ite_eq_right hb]
        refine Finset.sum_eq_zero fun bm _ ↦ Finset.sum_eq_zero fun c _ ↦ by
          dsimp only [d2]; split_ifs with h1 h2
          · exact (hb (h1.trans h2)).elim
          · exact mul_zero _
          · exact zero_mul _
          · exact mul_zero _
    have hd_d1 : TwistCol.sgn dataM a' • U.d (d1 (b', a') (b, a)) =
        TwistEnd.val dataM (ρM.toAlgebraHom (V.d (dataN.δ b' b))) a' a -
          ∑ c : α, dataM.δ a' c * d1 (b', c) (b, a) +
          (((dataN.deg b - dataN.deg b' + 1).negOnePow : ℤ) • ∑ c : α, d1 (b', a') (b, c) * dataM.δ c a) := by
      have h := congrArg (fun M : TwistEnd.Mat dataM ↦ TwistEnd.val dataM M a' a)
        (show TwistEnd.dLin dataM (ρM.toAlgebraHom (dataN.δ b' b)) =
          ρM.toAlgebraHom (V.d (dataN.δ b' b)) from (ρM.map_d _).symm)
      rw [TwistEnd.val_dLin_homog dataM (ρM.map_grading _ _ (dataN.δ_mem b' b))] at h
      have h2 : TwistCol.sgn dataM a' • U.d (d1 (b', a') (b, a)) =
          TwistEnd.val dataM (ρM.toAlgebraHom (V.d (dataN.δ b' b))) a' a +
            ((dataN.deg b - dataN.deg b' + 1).negOnePow : ℤ) • ∑ c : α, d1 (b', a') (b, c) * dataM.δ c a -
            ∑ c : α, dataM.δ a' c * d1 (b', c) (b, a) :=
        eq_sub_of_add_eq' (eq_add_of_sub_eq h)
      rw [h2]; abel
    have hmcN : (∑ bm : β, TwistEnd.val dataM (ρM.toAlgebraHom (dataN.δ b' bm * dataN.δ bm b)) a' a) +
        TwistCol.sgn dataN b' • TwistEnd.val dataM (ρM.toAlgebraHom (V.d (dataN.δ b' b))) a' a = 0 := by
      have h := congrArg (fun x ↦ TwistEnd.val dataM (ρM.toAlgebraHom x) a' a) (dataN.mc b' b)
      have hval_sum : ∀ s : Finset β, TwistEnd.val dataM (ρM.toAlgebraHom (∑ bm ∈ s, dataN.δ b' bm * dataN.δ bm b)) a' a =
          ∑ bm ∈ s, TwistEnd.val dataM (ρM.toAlgebraHom (dataN.δ b' bm * dataN.δ bm b)) a' a :=
        fun s ↦ Finset.induction_on s (by rw [Finset.sum_empty, Finset.sum_empty, map_zero]; rfl)
          fun bm s' hbm ih ↦ by
            rw [Finset.sum_insert hbm, Finset.sum_insert hbm, map_add]
            exact congrArg (_ + ·) ih
      rw [map_add, map_zsmul, map_zero] at h
      change TwistEnd.val dataM (ρM.toAlgebraHom _) a' a +
        TwistCol.sgn dataN b' • TwistEnd.val dataM (ρM.toAlgebraHom (V.d (dataN.δ b' b))) a' a = 0 at h
      rwa [hval_sum Finset.univ] at h
    have hsgn_split : ((dataN.deg b' + dataM.deg a').negOnePow : ℤ) =
        TwistCol.sgn dataN b' * TwistCol.sgn dataM a' := by
      simp only [TwistCol.sgn, Int.negOnePow_add, Units.val_mul]
    have hsgn_cross : TwistCol.sgn dataN b' * ((dataN.deg b - dataN.deg b' + 1).negOnePow : ℤ) =
        -TwistCol.sgn dataN b := by
      simp only [TwistCol.sgn, ← Units.val_mul, ← Units.val_neg, ← Int.negOnePow_add,
        ← Int.negOnePow_succ]; congr 2; ring
    change ∑ m : CompIdx keep, (d1 (b', a') m.1 + d2 (b', a') m.1) * (d1 m.1 (b, a) + d2 m.1 (b, a)) +
        ((dataN.deg b' + dataM.deg a').negOnePow : ℤ) • U.d (d1 (b', a') (b, a) + d2 (b', a') (b, a)) = 0
    simp_rw [add_mul, mul_add, Finset.sum_add_distrib]
    rw [hsum_d11, hsum_d12, hsum_d21, hsum_d22, map_add, smul_add, hsgn_split, mul_zsmul, hd_d1,
      smul_add, smul_sub, smul_smul, hsgn_cross, neg_zsmul]
    have hpart2 : (if b' = b then ∑ c : α, dataM.δ a' c * dataM.δ c a else 0) +
        TwistCol.sgn dataN b' • TwistCol.sgn dataM a' • U.d (d2 (b', a') (b, a)) = 0 := by
      by_cases hb : b' = b
      · subst hb; dsimp only [d2]
        rw [ite_eq_left rfl, ite_eq_left rfl, map_zsmul, ← mul_zsmul, ← mul_zsmul]
        have hs : (TwistCol.sgn dataN b' * TwistCol.sgn dataM a') * TwistCol.sgn dataN b' =
            TwistCol.sgn dataM a' := by
          rw [mul_right_comm, TwistCol.sgn, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]
        rw [hs]; exact dataM.mc a' a
      · dsimp only [d2]; rw [ite_eq_right hb, ite_eq_right hb, map_zero, smul_zero, smul_zero, add_zero]
    have hrearr : (∑ bm : β, TwistEnd.val dataM (ρM.toAlgebraHom (dataN.δ b' bm * dataN.δ bm b)) a' a) +
        TwistCol.sgn dataN b • ∑ c : α, d1 (b', a') (b, c) * dataM.δ c a +
        (TwistCol.sgn dataN b' • ∑ c : α, dataM.δ a' c * d1 (b', c) (b, a) +
          if b' = b then ∑ c : α, dataM.δ a' c * dataM.δ c a else 0) +
        (TwistCol.sgn dataN b' • TwistEnd.val dataM (ρM.toAlgebraHom (V.d (dataN.δ b' b))) a' a -
            TwistCol.sgn dataN b' • ∑ c : α, dataM.δ a' c * d1 (b', c) (b, a) +
          -(TwistCol.sgn dataN b • ∑ c : α, d1 (b', a') (b, c) * dataM.δ c a) +
          (TwistCol.sgn dataN b' * TwistCol.sgn dataM a') • U.d (d2 (b', a') (b, a))) =
        ((∑ bm : β, TwistEnd.val dataM (ρM.toAlgebraHom (dataN.δ b' bm * dataN.δ bm b)) a' a) +
          TwistCol.sgn dataN b' • TwistEnd.val dataM (ρM.toAlgebraHom (V.d (dataN.δ b' b))) a' a) +
        ((if b' = b then ∑ c : α, dataM.δ a' c * dataM.δ c a else 0) +
          TwistCol.sgn dataN b' • TwistCol.sgn dataM a' • U.d (d2 (b', a') (b, a))) := by
      rw [mul_zsmul]; abel
    exact hrearr.trans (by rw [hmcN, hpart2, add_zero])

/-- Strict lexicographic weight function for `compTwistData`. -/
def compTwistWeight {α β : Type} [Fintype α] {keep : β → α → Prop}
    (wM : α → ℕ) (wN : β → ℕ) (p : CompIdx keep) : ℕ :=
  (1 + Finset.univ.sup wM) * wN p.1.1 + wM p.1.2

lemma compTwistData_wt {U V : DifferentialGradedAlgebra.{0, 0} R}
    {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (dataM : TwistCol.Data U α) (wM : α → ℕ) (hwM : ∀ j i, dataM.δ j i ≠ 0 → wM j < wM i)
    (ρM : V.Hom (TwistEnd.dga dataM))
    (dataN : TwistCol.Data V β) (wN : β → ℕ) (hwN : ∀ j i, dataN.δ j i ≠ 0 → wN j < wN i)
    (keep : β → α → Prop) [∀ b a, Decidable (keep b a)]
    (hdiag : ∀ b a' a, TwistEnd.val dataM (ρM.toAlgebraHom (dataN.f b)) a' a =
      if a' = a ∧ keep b a' then dataM.f a' else 0)
    (j i : CompIdx keep)
    (hne : (compTwistData dataM ρM dataN keep hdiag).δ j i ≠ 0) :
    compTwistWeight wM wN j < compTwistWeight wM wN i := by
  dsimp only [compTwistWeight]
  set B := 1 + Finset.univ.sup wM
  by_cases hb : j.1.1 = i.1.1
  · have hdn : dataN.δ j.1.1 i.1.1 = 0 := by
      by_contra h0; have := hwN j.1.1 i.1.1 h0; rw [hb] at this; exact lt_irrefl _ this
    have hdm : dataM.δ j.1.2 i.1.2 ≠ 0 := by
      intro h0; apply hne
      change TwistEnd.val dataM (ρM.toAlgebraHom (dataN.δ j.1.1 i.1.1)) j.1.2 i.1.2 +
        (if j.1.1 = i.1.1 then TwistCol.sgn dataN i.1.1 • dataM.δ j.1.2 i.1.2 else 0) = 0
      rw [hdn, map_zero, h0, smul_zero, ite_self]; exact add_zero 0
    have hlt := hwM j.1.2 i.1.2 hdm
    rw [hb]; omega
  · have hdn : dataN.δ j.1.1 i.1.1 ≠ 0 := by
      intro h0; apply hne
      change TwistEnd.val dataM (ρM.toAlgebraHom (dataN.δ j.1.1 i.1.1)) j.1.2 i.1.2 +
        (if j.1.1 = i.1.1 then TwistCol.sgn dataN i.1.1 • dataM.δ j.1.2 i.1.2 else 0) = 0
      rw [h0, map_zero, ite_eq_right hb]; exact add_zero 0
    have hlt := hwN j.1.1 i.1.1 hdn
    have hle : wM j.1.2 < B := by
      have : wM j.1.2 ≤ Finset.univ.sup wM := Finset.le_sup (f := wM) (Finset.mem_univ j.1.2)
      omega
    nlinarith

/-- Left action homomorphism `W → TwistEnd.dga (compTwistData ...)` induced by `ρN` and `ρM`. -/
def compTwistHom {U V W : DifferentialGradedAlgebra.{0, 0} R}
    {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (dataM : TwistCol.Data U α) (ρM : V.Hom (TwistEnd.dga dataM))
    (dataN : TwistCol.Data V β)
    (keep : β → α → Prop) [∀ b a, Decidable (keep b a)]
    (hdiag : ∀ b a' a, TwistEnd.val dataM (ρM.toAlgebraHom (dataN.f b)) a' a =
      if a' = a ∧ keep b a' then dataM.f a' else 0)
    (ρN : W.Hom (TwistEnd.dga dataN)) :
    W.Hom (TwistEnd.dga (compTwistData dataM ρM dataN keep hdiag)) :=
  let C := compTwistData dataM ρM dataN keep hdiag
  let mk (x : W.A) : TwistEnd.Mat C :=
    ⟨Matrix.of fun j i ↦
      TwistEnd.val dataM (ρM.toAlgebraHom (TwistEnd.val dataN (ρN.toAlgebraHom x) j.1.1 i.1.1)) j.1.2 i.1.2,
     fun j i ↦ (ρM.toAlgebraHom _).cut j.1.2 i.1.2⟩
  { toAlgebraHom :=
      { toFun := mk
        map_one' := TwistEnd.ext C fun j i ↦ by
          change TwistEnd.val dataM (ρM.toAlgebraHom (TwistEnd.val dataN (ρN.toAlgebraHom 1) j.1.1 i.1.1)) j.1.2 i.1.2 =
            Matrix.diagonal C.f j i
          rw [map_one]
          by_cases hb : j.1.1 = i.1.1
          · rw [show TwistEnd.val dataN (1 : TwistEnd.Mat dataN) j.1.1 i.1.1 = dataN.f j.1.1 from
              hb ▸ Matrix.diagonal_apply_eq dataN.f j.1.1, hdiag]
            by_cases ha : j.1.2 = i.1.2
            · have hji : j = i := Subtype.ext (Prod.ext hb ha)
              rw [ite_eq_left ⟨ha, j.2⟩, hji, Matrix.diagonal_apply_eq]; rfl
            · have hji : j ≠ i := fun h ↦ ha (congrArg (fun p : CompIdx keep ↦ p.1.2) h)
              rw [ite_eq_right (fun h ↦ ha h.1), Matrix.diagonal_apply_ne C.f hji]
          · have hji : j ≠ i := fun h ↦ hb (congrArg (fun p : CompIdx keep ↦ p.1.1) h)
            rw [show TwistEnd.val dataN (1 : TwistEnd.Mat dataN) j.1.1 i.1.1 = 0 from
              Matrix.diagonal_apply_ne dataN.f hb, map_zero, Matrix.diagonal_apply_ne C.f hji]; rfl
        map_mul' := fun x y ↦ TwistEnd.ext C fun j i ↦ by
          change TwistEnd.val dataM (ρM.toAlgebraHom (TwistEnd.val dataN (ρN.toAlgebraHom (x * y)) j.1.1 i.1.1)) j.1.2 i.1.2 =
            ∑ m : CompIdx keep,
              TwistEnd.val dataM (ρM.toAlgebraHom (TwistEnd.val dataN (ρN.toAlgebraHom x) j.1.1 m.1.1)) j.1.2 m.1.2 *
              TwistEnd.val dataM (ρM.toAlgebraHom (TwistEnd.val dataN (ρN.toAlgebraHom y) m.1.1 i.1.1)) m.1.2 i.1.2
          rw [map_mul]
          have hsub : (∑ m : CompIdx keep,
              TwistEnd.val dataM (ρM.toAlgebraHom (TwistEnd.val dataN (ρN.toAlgebraHom x) j.1.1 m.1.1)) j.1.2 m.1.2 *
              TwistEnd.val dataM (ρM.toAlgebraHom (TwistEnd.val dataN (ρN.toAlgebraHom y) m.1.1 i.1.1)) m.1.2 i.1.2) =
              ∑ m : β × α,
                TwistEnd.val dataM (ρM.toAlgebraHom (TwistEnd.val dataN (ρN.toAlgebraHom x) j.1.1 m.1)) j.1.2 m.2 *
                TwistEnd.val dataM (ρM.toAlgebraHom (TwistEnd.val dataN (ρN.toAlgebraHom y) m.1 i.1.1)) m.2 i.1.2 :=
            (sum_subtype_of_zero (fun m : β × α ↦ keep m.1 m.2)
              (fun m ↦ TwistEnd.val dataM (ρM.toAlgebraHom (TwistEnd.val dataN (ρN.toAlgebraHom x) j.1.1 m.1)) j.1.2 m.2 *
                TwistEnd.val dataM (ρM.toAlgebraHom (TwistEnd.val dataN (ρN.toAlgebraHom y) m.1 i.1.1)) m.2 i.1.2)
              fun m hm ↦ by
                rw [show TwistEnd.val dataM (ρM.toAlgebraHom (TwistEnd.val dataN (ρN.toAlgebraHom y) m.1 i.1.1)) m.2 i.1.2 = 0 from
                  compTwist_entry_eq_zero_of_not_keep_left dataM ρM dataN keep hdiag
                    ((ρN.toAlgebraHom y).cut m.1 i.1.1).1 hm, mul_zero]).symm
          rw [hsub, Fintype.sum_prod_type]
          change TwistEnd.val dataM (ρM.toAlgebraHom (∑ bm : β,
            TwistEnd.val dataN (ρN.toAlgebraHom x) j.1.1 bm * TwistEnd.val dataN (ρN.toAlgebraHom y) bm i.1.1)) j.1.2 i.1.2 = _
          have hval_sum : ∀ s : Finset β, TwistEnd.val dataM (ρM.toAlgebraHom (∑ bm ∈ s,
              TwistEnd.val dataN (ρN.toAlgebraHom x) j.1.1 bm * TwistEnd.val dataN (ρN.toAlgebraHom y) bm i.1.1)) j.1.2 i.1.2 =
              ∑ bm ∈ s, TwistEnd.val dataM (ρM.toAlgebraHom (TwistEnd.val dataN (ρN.toAlgebraHom x) j.1.1 bm *
                TwistEnd.val dataN (ρN.toAlgebraHom y) bm i.1.1)) j.1.2 i.1.2 :=
            fun s ↦ Finset.induction_on s (by rw [Finset.sum_empty, Finset.sum_empty, map_zero]; rfl)
              fun bm s' hbm ih ↦ by
                rw [Finset.sum_insert hbm, Finset.sum_insert hbm, map_add]
                exact congrArg (_ + ·) ih
          rw [hval_sum Finset.univ]
          exact Finset.sum_congr rfl fun bm _ ↦ by rw [map_mul]; rfl
        map_zero' := TwistEnd.ext C fun j i ↦ by
          change TwistEnd.val dataM (ρM.toAlgebraHom (TwistEnd.val dataN (ρN.toAlgebraHom 0) j.1.1 i.1.1)) j.1.2 i.1.2 = 0
          rw [map_zero, show TwistEnd.val dataN (0 : TwistEnd.Mat dataN) j.1.1 i.1.1 = 0 from rfl, map_zero]; rfl
        map_add' := fun x y ↦ TwistEnd.ext C fun j i ↦ by
          change TwistEnd.val dataM (ρM.toAlgebraHom (TwistEnd.val dataN (ρN.toAlgebraHom (x + y)) j.1.1 i.1.1)) j.1.2 i.1.2 = _
          rw [map_add, show TwistEnd.val dataN (ρN.toAlgebraHom x + ρN.toAlgebraHom y) j.1.1 i.1.1 =
            TwistEnd.val dataN (ρN.toAlgebraHom x) j.1.1 i.1.1 + TwistEnd.val dataN (ρN.toAlgebraHom y) j.1.1 i.1.1 from rfl,
            map_add]; rfl
        commutes' := fun c ↦ TwistEnd.ext C fun j i ↦ by
          rw [Algebra.algebraMap_eq_smul_one c, Algebra.algebraMap_eq_smul_one c]
          change TwistEnd.val dataM (ρM.toAlgebraHom (TwistEnd.val dataN (ρN.toAlgebraHom (c • 1)) j.1.1 i.1.1)) j.1.2 i.1.2 =
            c • Matrix.diagonal C.f j i
          rw [map_smul, map_one]
          by_cases hb : j.1.1 = i.1.1
          · rw [show TwistEnd.val dataN (c • (1 : TwistEnd.Mat dataN)) j.1.1 i.1.1 = c • dataN.f j.1.1 from by
              change c • Matrix.diagonal dataN.f j.1.1 i.1.1 = _; rw [hb, Matrix.diagonal_apply_eq],
              map_smul]
            change c • TwistEnd.val dataM (ρM.toAlgebraHom (dataN.f j.1.1)) j.1.2 i.1.2 = c • Matrix.diagonal C.f j i
            rw [hdiag]; congr 1
            by_cases ha : j.1.2 = i.1.2
            · have hji : j = i := Subtype.ext (Prod.ext hb ha)
              rw [ite_eq_left ⟨ha, j.2⟩, hji, Matrix.diagonal_apply_eq]; rfl
            · have hji : j ≠ i := fun h ↦ ha (congrArg (fun p : CompIdx keep ↦ p.1.2) h)
              rw [ite_eq_right (fun h ↦ ha h.1), Matrix.diagonal_apply_ne C.f hji]
          · have hji : j ≠ i := fun h ↦ hb (congrArg (fun p : CompIdx keep ↦ p.1.1) h)
            rw [show TwistEnd.val dataN (c • (1 : TwistEnd.Mat dataN)) j.1.1 i.1.1 = 0 from by
              change c • Matrix.diagonal dataN.f j.1.1 i.1.1 = _; rw [Matrix.diagonal_apply_ne dataN.f hb, smul_zero],
              map_zero, Matrix.diagonal_apply_ne C.f hji, smul_zero]; rfl }
    map_grading := fun p x hx j i ↦ by
      have h := ρM.map_grading _ _ (ρN.map_grading p x hx j.1.1 i.1.1) j.1.2 i.1.2
      change TwistEnd.val dataM (ρM.toAlgebraHom (TwistEnd.val dataN (ρN.toAlgebraHom x) j.1.1 i.1.1)) j.1.2 i.1.2 ∈
        U.grading (p + (dataN.deg i.1.1 + dataM.deg i.1.2) - (dataN.deg j.1.1 + dataM.deg j.1.2))
      have hd : p + dataN.deg i.1.1 - dataN.deg j.1.1 + dataM.deg i.1.2 - dataM.deg j.1.2 =
          p + (dataN.deg i.1.1 + dataM.deg i.1.2) - (dataN.deg j.1.1 + dataM.deg j.1.2) := by ring
      exact hd ▸ h
    map_d := fun x ↦ by
      induction x using DirectSum.Decomposition.inductionOn W.grading with
      | zero =>
        refine TwistEnd.ext C fun j i ↦ ?_
        change TwistEnd.val dataM (ρM.toAlgebraHom (TwistEnd.val dataN (ρN.toAlgebraHom (W.d 0)) j.1.1 i.1.1)) j.1.2 i.1.2 =
          TwistEnd.val C (TwistEnd.dLin C (mk 0)) j i
        have hmk0 : mk 0 = 0 := TwistEnd.ext C fun _ _ ↦ by
          change TwistEnd.val dataM (ρM.toAlgebraHom (TwistEnd.val dataN (ρN.toAlgebraHom 0) _ _)) _ _ = 0
          rw [map_zero, show TwistEnd.val dataN (0 : TwistEnd.Mat dataN) _ _ = 0 from rfl, map_zero]; rfl
        rw [map_zero, map_zero, show TwistEnd.val dataN (0 : TwistEnd.Mat dataN) _ _ = 0 from rfl,
          map_zero, hmk0, map_zero]; rfl
      | add x₁ x₂ h₁ h₂ =>
        refine TwistEnd.ext C fun j i ↦ ?_
        have hmk : mk (x₁ + x₂) = mk x₁ + mk x₂ := TwistEnd.ext C fun _ _ ↦ by
          change TwistEnd.val dataM (ρM.toAlgebraHom (TwistEnd.val dataN (ρN.toAlgebraHom (x₁ + x₂)) _ _)) _ _ = _
          rw [map_add, show TwistEnd.val dataN (_ + _) _ _ = _ + _ from rfl, map_add]; rfl
        have hmka : mk (W.d (x₁ + x₂)) = mk (W.d x₁) + mk (W.d x₂) := TwistEnd.ext C fun _ _ ↦ by
          change TwistEnd.val dataM (ρM.toAlgebraHom (TwistEnd.val dataN (ρN.toAlgebraHom (W.d (x₁ + x₂))) _ _)) _ _ = _
          rw [map_add, map_add, show TwistEnd.val dataN (_ + _) _ _ = _ + _ from rfl, map_add]; rfl
        have e1 := congrArg (fun M : TwistEnd.Mat C ↦ TwistEnd.val C M j i) h₁
        have e2 := congrArg (fun M : TwistEnd.Mat C ↦ TwistEnd.val C M j i) h₂
        change TwistEnd.val C (mk (W.d (x₁ + x₂))) j i = TwistEnd.val C (TwistEnd.dLin C (mk (x₁ + x₂))) j i
        rw [hmk, hmka, map_add]
        exact congrArg₂ (· + ·) e1 e2
      | @homogeneous p x =>
        refine TwistEnd.ext C fun ⟨⟨b', a'⟩, hj⟩ ⟨⟨b, a⟩, hi⟩ ↦ ?_
        have hmk_mem : mk x.1 ∈ (TwistEnd.dga C).grading p := fun j' i' ↦ by
          have h := ρM.map_grading _ _ (ρN.map_grading p x.1 x.2 j'.1.1 i'.1.1) j'.1.2 i'.1.2
          change TwistEnd.val dataM (ρM.toAlgebraHom (TwistEnd.val dataN (ρN.toAlgebraHom x.1) j'.1.1 i'.1.1)) j'.1.2 i'.1.2 ∈
            U.grading (p + (dataN.deg i'.1.1 + dataM.deg i'.1.2) - (dataN.deg j'.1.1 + dataM.deg j'.1.2))
          have hd : p + dataN.deg i'.1.1 - dataN.deg j'.1.1 + dataM.deg i'.1.2 - dataM.deg j'.1.2 =
              p + (dataN.deg i'.1.1 + dataM.deg i'.1.2) - (dataN.deg j'.1.1 + dataM.deg j'.1.2) := by ring
          exact hd ▸ h
        have hdn : TwistEnd.val dataN (ρN.toAlgebraHom (W.d x.1)) b' b =
            ∑ bm : β, dataN.δ b' bm * TwistEnd.val dataN (ρN.toAlgebraHom x.1) bm b +
              TwistCol.sgn dataN b' • V.d (TwistEnd.val dataN (ρN.toAlgebraHom x.1) b' b) -
              (p.negOnePow : ℤ) • ∑ bm : β, TwistEnd.val dataN (ρN.toAlgebraHom x.1) b' bm * dataN.δ bm b := by
          rw [ρN.map_d x.1]; exact TwistEnd.val_dLin_homog dataN (ρN.map_grading p x.1 x.2) b' b
        have hdm : TwistEnd.val dataM (ρM.toAlgebraHom (V.d (TwistEnd.val dataN (ρN.toAlgebraHom x.1) b' b))) a' a =
            ∑ c : α, dataM.δ a' c * TwistEnd.val dataM (ρM.toAlgebraHom (TwistEnd.val dataN (ρN.toAlgebraHom x.1) b' b)) c a +
              TwistCol.sgn dataM a' • U.d (TwistEnd.val dataM (ρM.toAlgebraHom (TwistEnd.val dataN (ρN.toAlgebraHom x.1) b' b)) a' a) -
              ((p + dataN.deg b - dataN.deg b').negOnePow : ℤ) •
                ∑ c : α, TwistEnd.val dataM (ρM.toAlgebraHom (TwistEnd.val dataN (ρN.toAlgebraHom x.1) b' b)) a' c * dataM.δ c a := by
          rw [ρM.map_d]; exact TwistEnd.val_dLin_homog dataM (ρM.map_grading _ _ (ρN.map_grading p x.1 x.2 b' b)) a' a
        have hval_sum : ∀ (s : Finset β) (f : β → V.A),
            TwistEnd.val dataM (ρM.toAlgebraHom (∑ bm ∈ s, f bm)) a' a =
              ∑ bm ∈ s, TwistEnd.val dataM (ρM.toAlgebraHom (f bm)) a' a :=
          fun s f ↦ Finset.induction_on s (by rw [Finset.sum_empty, Finset.sum_empty, map_zero]; rfl)
            fun bm s' hbm ih ↦ by
              rw [Finset.sum_insert hbm, Finset.sum_insert hbm, map_add]
              exact congrArg (_ + ·) ih
        let X (x1 y1 : β × α) : U.A :=
          TwistEnd.val dataM (ρM.toAlgebraHom (TwistEnd.val dataN (ρN.toAlgebraHom x.1) x1.1 y1.1)) x1.2 y1.2
        have hX0 : ∀ b1 b2 a1 a2, ¬ keep b1 a1 → X (b1, a1) (b2, a2) = 0 := fun b1 b2 a1 a2 h ↦
          compTwist_entry_eq_zero_of_not_keep_left dataM ρM dataN keep hdiag ((ρN.toAlgebraHom x.1).cut b1 b2).1 h
        have hdM_keep := compTwist_deltaM_eq_zero_of_ne dataM ρM dataN keep hdiag
        have hd1_zero : ∀ b1 b2 a1 a2, ¬ keep b1 a1 →
            TwistEnd.val dataM (ρM.toAlgebraHom (dataN.δ b1 b2)) a1 a2 = 0 := fun b1 b2 a1 a2 h ↦
          compTwist_entry_eq_zero_of_not_keep_left dataM ρM dataN keep hdiag (dataN.δ_left b1 b2) h
        have hlhs_expand : TwistEnd.val dataM (ρM.toAlgebraHom (TwistEnd.val dataN (ρN.toAlgebraHom (W.d x.1)) b' b)) a' a =
            (∑ m : CompIdx keep, C.δ ⟨(b', a'), hj⟩ m * X m.1 (b, a)) +
              TwistCol.sgn C ⟨(b', a'), hj⟩ • U.d (X (b', a') (b, a)) -
              (p.negOnePow : ℤ) • ∑ m : CompIdx keep, X (b', a') m.1 * C.δ m ⟨(b, a), hi⟩ := by
          rw [hdn, map_sub, map_add, map_zsmul, map_zsmul]
          change TwistEnd.val dataM (ρM.toAlgebraHom _) a' a +
              TwistCol.sgn dataN b' • TwistEnd.val dataM (ρM.toAlgebraHom (V.d (TwistEnd.val dataN (ρN.toAlgebraHom x.1) b' b))) a' a -
              (p.negOnePow : ℤ) • TwistEnd.val dataM (ρM.toAlgebraHom _) a' a = _
          rw [hval_sum, hval_sum, hdm]
          have hL1 : ∑ m : CompIdx keep, TwistEnd.val dataM (ρM.toAlgebraHom (dataN.δ b' m.1.1)) a' m.1.2 * X m.1 (b, a) =
              ∑ bm : β, TwistEnd.val dataM (ρM.toAlgebraHom (dataN.δ b' bm * TwistEnd.val dataN (ρN.toAlgebraHom x.1) bm b)) a' a := by
            have hs := (sum_subtype_of_zero (fun m : β × α ↦ keep m.1 m.2)
              (fun m ↦ TwistEnd.val dataM (ρM.toAlgebraHom (dataN.δ b' m.1)) a' m.2 * X m (b, a))
              fun m hm ↦ by rw [hX0 m.1 b m.2 a hm, mul_zero]).symm
            exact hs.trans (by
              rw [Fintype.sum_prod_type]
              exact Finset.sum_congr rfl fun bm _ ↦ by rw [map_mul]; rfl)
          have hL2 : ∑ m : CompIdx keep, (if b' = m.1.1 then TwistCol.sgn dataN m.1.1 • dataM.δ a' m.1.2 else 0) * X m.1 (b, a) =
              TwistCol.sgn dataN b' • ∑ c : α, dataM.δ a' c * X (b', c) (b, a) := by
            have hs := (sum_subtype_of_zero (fun m : β × α ↦ keep m.1 m.2)
              (fun m ↦ (if b' = m.1 then TwistCol.sgn dataN m.1 • dataM.δ a' m.2 else 0) * X m (b, a))
              fun m hm ↦ by rw [hX0 m.1 b m.2 a hm, mul_zero]).symm
            exact hs.trans (by
              rw [Fintype.sum_prod_type, Finset.sum_eq_single b' (fun bm _ hbm ↦
                Finset.sum_eq_zero fun c _ ↦ by rw [ite_eq_right (Ne.symm hbm), zero_mul]) (by simp),
                Finset.smul_sum]
              exact Finset.sum_congr rfl fun c _ ↦ by rw [ite_eq_left rfl, smul_mul_assoc])
          have hR1 : ∑ m : CompIdx keep, X (b', a') m.1 * TwistEnd.val dataM (ρM.toAlgebraHom (dataN.δ m.1.1 b)) m.1.2 a =
              ∑ bm : β, TwistEnd.val dataM (ρM.toAlgebraHom (TwistEnd.val dataN (ρN.toAlgebraHom x.1) b' bm * dataN.δ bm b)) a' a := by
            have hs := (sum_subtype_of_zero (fun m : β × α ↦ keep m.1 m.2)
              (fun m ↦ X (b', a') m * TwistEnd.val dataM (ρM.toAlgebraHom (dataN.δ m.1 b)) m.2 a)
              fun m hm ↦ by rw [hd1_zero m.1 b m.2 a hm, mul_zero]).symm
            exact hs.trans (by
              rw [Fintype.sum_prod_type]
              exact Finset.sum_congr rfl fun bm _ ↦ by rw [map_mul]; rfl)
          have hR2 : ∑ m : CompIdx keep, X (b', a') m.1 * (if m.1.1 = b then TwistCol.sgn dataN b • dataM.δ m.1.2 a else 0) =
              TwistCol.sgn dataN b • ∑ c : α, X (b', a') (b, c) * dataM.δ c a := by
            have hs := (sum_subtype_of_zero (fun m : β × α ↦ keep m.1 m.2)
              (fun m ↦ X (b', a') m * (if m.1 = b then TwistCol.sgn dataN b • dataM.δ m.2 a else 0))
              fun m hm ↦ by
                split_ifs with hb
                · rw [hb] at hm; rw [hdM_keep b (a' := m.2) (a := a) (fun heq ↦ hm (heq ▸ hi)), smul_zero, mul_zero]
                · exact mul_zero _).symm
            exact hs.trans (by
              rw [Fintype.sum_prod_type, Finset.sum_eq_single b (fun bm _ hbm ↦
                Finset.sum_eq_zero fun c _ ↦ by rw [ite_eq_right hbm, mul_zero]) (by simp),
                Finset.smul_sum]
              exact Finset.sum_congr rfl fun c _ ↦ by rw [ite_eq_left rfl, mul_smul_comm])
          have hsumL : ∑ m : CompIdx keep, C.δ ⟨(b', a'), hj⟩ m * X m.1 (b, a) = _ :=
            (Finset.sum_congr rfl fun m _ ↦ add_mul _ _ _).trans (Finset.sum_add_distrib.trans (congrArg₂ (· + ·) hL1 hL2))
          have hsumR : ∑ m : CompIdx keep, X (b', a') m.1 * C.δ m ⟨(b, a), hi⟩ = _ :=
            (Finset.sum_congr rfl fun m _ ↦ mul_add _ _ _).trans (Finset.sum_add_distrib.trans (congrArg₂ (· + ·) hR1 hR2))
          rw [hsumL, hsumR, smul_sub, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
          have hs1 : TwistCol.sgn dataN b' * TwistCol.sgn dataM a' = TwistCol.sgn C ⟨(b', a'), hj⟩ := by
            simp only [TwistCol.sgn, C, compTwistData, Int.negOnePow_add, Units.val_mul]
          have hs2 : TwistCol.sgn dataN b' * ((p + dataN.deg b - dataN.deg b').negOnePow : ℤ) =
              (p.negOnePow : ℤ) * TwistCol.sgn dataN b := by
            simp only [TwistCol.sgn, ← Units.val_mul, ← Int.negOnePow_add]; congr 2; ring
          rw [hs1, hs2]; abel
        change TwistEnd.val dataM (ρM.toAlgebraHom (TwistEnd.val dataN (ρN.toAlgebraHom (W.d x.1)) b' b)) a' a =
          TwistEnd.val C (TwistEnd.dLin C (mk x.1)) ⟨(b', a'), hj⟩ ⟨(b, a), hi⟩
        rw [TwistEnd.val_dLin_homog C hmk_mem]
        exact hlhs_expand }

lemma compTwistHom_val {U V W : DifferentialGradedAlgebra.{0, 0} R}
    {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (dataM : TwistCol.Data U α) (ρM : V.Hom (TwistEnd.dga dataM))
    (dataN : TwistCol.Data V β)
    (keep : β → α → Prop) [∀ b a, Decidable (keep b a)]
    (hdiag : ∀ b a' a, TwistEnd.val dataM (ρM.toAlgebraHom (dataN.f b)) a' a =
      if a' = a ∧ keep b a' then dataM.f a' else 0)
    (ρN : W.Hom (TwistEnd.dga dataN)) (x : W.A) (j i : CompIdx keep) :
    TwistEnd.val (compTwistData dataM ρM dataN keep hdiag)
      ((compTwistHom dataM ρM dataN keep hdiag ρN).toAlgebraHom x) j i =
      TwistEnd.val dataM (ρM.toAlgebraHom (TwistEnd.val dataN (ρN.toAlgebraHom x) j.1.1 i.1.1)) j.1.2 i.1.2 := rfl

lemma compTwistHom_comp {U V W A : DifferentialGradedAlgebra.{0, 0} R}
    {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (dataM : TwistCol.Data U α) (ρM : V.Hom (TwistEnd.dga dataM))
    (dataN : TwistCol.Data V β)
    (keep : β → α → Prop) [∀ b a, Decidable (keep b a)]
    (hdiag : ∀ b a' a, TwistEnd.val dataM (ρM.toAlgebraHom (dataN.f b)) a' a =
      if a' = a ∧ keep b a' then dataM.f a' else 0)
    (ρN : W.Hom (TwistEnd.dga dataN)) (φ : A.Hom W) :
    (compTwistHom dataM ρM dataN keep hdiag ρN).comp φ =
      compTwistHom dataM ρM dataN keep hdiag (ρN.comp φ) :=
  rfl

lemma compTwistHom_idem {U V W : DifferentialGradedAlgebra.{0, 0} R}
    {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (dataM : TwistCol.Data U α) (ρM : V.Hom (TwistEnd.dga dataM))
    (dataN : TwistCol.Data V β)
    (keep : β → α → Prop) [∀ b a, Decidable (keep b a)]
    (hdiag : ∀ b a' a, TwistEnd.val dataM (ρM.toAlgebraHom (dataN.f b)) a' a =
      if a' = a ∧ keep b a' then dataM.f a' else 0)
    (ρN : W.Hom (TwistEnd.dga dataN))
    {ι : Type*} [DecidableEq ι] (vN : β → ι) (e : ι → W.A)
    (hvN : ∀ k b' b, TwistEnd.val dataN (ρN.toAlgebraHom (e k)) b' b =
      if b' = b ∧ vN b' = k then dataN.f b' else 0)
    (k : ι) (j i : CompIdx keep) :
    TwistEnd.val (compTwistData dataM ρM dataN keep hdiag)
      ((compTwistHom dataM ρM dataN keep hdiag ρN).toAlgebraHom (e k)) j i =
      if j = i ∧ vN j.1.1 = k then (compTwistData dataM ρM dataN keep hdiag).f j else 0 := by
  rw [compTwistHom_val, hvN]
  by_cases h1 : j.1.1 = i.1.1 ∧ vN j.1.1 = k
  · rw [ite_eq_left h1, hdiag]
    by_cases ha : j.1.2 = i.1.2
    · have hji : j = i := Subtype.ext (Prod.ext h1.1 ha)
      rw [ite_eq_left ⟨ha, j.2⟩, ite_eq_left ⟨hji, h1.2⟩]; rfl
    · have hji : j ≠ i := fun h ↦ ha (congrArg (fun p : CompIdx keep ↦ p.1.2) h)
      rw [ite_eq_right (fun h ↦ ha h.1), ite_eq_right (fun h ↦ hji h.1)]
  · rw [ite_eq_right h1, map_zero,
      ite_eq_right (fun h ↦ h1 ⟨congrArg (fun p : CompIdx keep ↦ p.1.1) h.1, h.2⟩)]; rfl

/-- Strict `(W, U)`-bimodule isomorphism `compTensor N M ≅ TwistEnd.bimodule compTwistData compTwistHom`. -/
def compTwistBimIso {U V W : DifferentialGradedAlgebra.{0, 0} R}
    {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (dataM : TwistCol.Data U α) (ρM : V.Hom (TwistEnd.dga dataM))
    (dataN : TwistCol.Data V β)
    (keep : β → α → Prop) [∀ b a, Decidable (keep b a)]
    (hdiag : ∀ b a' a, TwistEnd.val dataM (ρM.toAlgebraHom (dataN.f b)) a' a =
      if a' = a ∧ keep b a' then dataM.f a' else 0)
    (ρN : W.Hom (TwistEnd.dga dataN)) :
    compTensor (TwistEnd.bimodule dataN ρN) (TwistEnd.bimodule dataM ρM) ≅
      TwistEnd.bimodule (compTwistData dataM ρM dataN keep hdiag)
        (compTwistHom dataM ρM dataN keep hdiag ρN) := by
  let M := TwistEnd.bimodule dataM ρM
  let N := TwistEnd.bimodule dataN ρN
  let C := compTwistData dataM ρM dataN keep hdiag
  let ρC := compTwistHom dataM ρM dataN keep hdiag ρN
  let P := TwistEnd.bimodule C ρC
  let t : BalancedBilinearMap N.rightModule M P.rightModule :=
    { toLinearMap :=
        { toFun := fun x ↦
            { toFun := fun y ↦
                (⟨fun p ↦ TwistCol.ent dataM
                    (TwistEnd.mulVec dataM (ρM.toAlgebraHom (TwistCol.ent dataN x p.1.1)) y) p.1.2,
                  fun p ↦ TwistCol.f_ent dataM _ p.1.2⟩ : TwistCol.sub C)
              map_add' := fun y₁ y₂ ↦ TwistCol.ent_ext C (funext fun p ↦ by
                change ∑ a, TwistEnd.val dataM _ p.1.2 a * TwistCol.ent dataM (y₁ + y₂) a =
                  (∑ a, TwistEnd.val dataM _ p.1.2 a * TwistCol.ent dataM y₁ a) +
                  ∑ a, TwistEnd.val dataM _ p.1.2 a * TwistCol.ent dataM y₂ a
                exact (Finset.sum_congr rfl fun a _ ↦ by
                  change _ * (TwistCol.ent dataM y₁ a + TwistCol.ent dataM y₂ a) = _; exact mul_add _ _ _).trans
                  Finset.sum_add_distrib)
              map_smul' := fun r y ↦ TwistCol.ent_ext C (funext fun p ↦ by
                change ∑ a, TwistEnd.val dataM _ p.1.2 a * TwistCol.ent dataM (r • y) a =
                  r • ∑ a, TwistEnd.val dataM _ p.1.2 a * TwistCol.ent dataM y a
                exact (Finset.sum_congr rfl fun a _ ↦ by
                  change _ * (r • TwistCol.ent dataM y a) = _; exact mul_smul_comm r _ _).trans
                  Finset.smul_sum.symm) }
          map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ TwistCol.ent_ext C (funext fun p ↦ by
            change ∑ a, TwistEnd.val dataM (ρM.toAlgebraHom (TwistCol.ent dataN x₁ p.1.1 + TwistCol.ent dataN x₂ p.1.1)) p.1.2 a * TwistCol.ent dataM y a =
              (∑ a, TwistEnd.val dataM (ρM.toAlgebraHom (TwistCol.ent dataN x₁ p.1.1)) p.1.2 a * TwistCol.ent dataM y a) +
              ∑ a, TwistEnd.val dataM (ρM.toAlgebraHom (TwistCol.ent dataN x₂ p.1.1)) p.1.2 a * TwistCol.ent dataM y a
            rw [map_add]
            exact (Finset.sum_congr rfl fun a _ ↦ add_mul _ _ _).trans Finset.sum_add_distrib)
          map_smul' := fun r x ↦ LinearMap.ext fun y ↦ TwistCol.ent_ext C (funext fun p ↦ by
            change ∑ a, TwistEnd.val dataM (ρM.toAlgebraHom (r • TwistCol.ent dataN x p.1.1)) p.1.2 a * TwistCol.ent dataM y a =
              r • ∑ a, TwistEnd.val dataM (ρM.toAlgebraHom (TwistCol.ent dataN x p.1.1)) p.1.2 a * TwistCol.ent dataM y a
            rw [map_smul]
            exact (Finset.sum_congr rfl fun a _ ↦ smul_mul_assoc r _ _).trans Finset.smul_sum.symm) }
      map_grading := fun p q x y ⟨⟨b, a⟩, _⟩ ↦ Submodule.sum_mem _ fun c _ ↦ by
        have hm := SetLike.mul_mem_graded (ρM.map_grading _ _ (x.2 b) a c) (y.2 c)
        change TwistEnd.val dataM _ a c * TwistCol.ent dataM y.1 c ∈ U.grading (p + q - (dataN.deg b + dataM.deg a))
        have hd : p - dataN.deg b + dataM.deg c - dataM.deg a + (q - dataM.deg c) =
            p + q - (dataN.deg b + dataM.deg a) := by ring
        exact hd ▸ hm
      map_d := fun p x y ↦ TwistCol.ent_ext C (funext fun ⟨⟨b, a⟩, hp⟩ ↦ by
        let wb (b' : β) : (TwistCol.module dataM).M :=
          TwistEnd.mulVec dataM (ρM.toAlgebraHom (TwistCol.ent dataN x.1 b')) y
        let wsub : TwistCol.sub C := ⟨fun q ↦ TwistCol.ent dataM (wb q.1.1) q.1.2, fun q ↦ TwistCol.f_ent dataM _ q.1.2⟩
        have hwb0 : ∀ b' a', ¬ keep b' a' → TwistCol.ent dataM (wb b') a' = 0 := fun b' a' h ↦
          Finset.sum_eq_zero fun c _ ↦ by
            rw [compTwist_entry_eq_zero_of_not_keep_left dataM ρM dataN keep hdiag (TwistCol.f_ent dataN x.1 b') h, zero_mul]
        have hval_sum : ∀ s : Finset β, TwistEnd.val dataM (ρM.toAlgebraHom (∑ b' ∈ s, dataN.δ b b' * TwistCol.ent dataN x.1 b')) a =
            fun c ↦ ∑ b' ∈ s, TwistEnd.val dataM (ρM.toAlgebraHom (dataN.δ b b' * TwistCol.ent dataN x.1 b')) a c :=
          fun s ↦ Finset.induction_on s (funext fun _ ↦ by rw [Finset.sum_empty, map_zero]; rfl)
            fun b' s' hb' ih ↦ funext fun c ↦ by
              rw [Finset.sum_insert hb', Finset.sum_insert hb', map_add]
              exact congrArg (_ + ·) (congrFun ih c)
        have hmv := congrArg (fun z ↦ TwistCol.ent dataM z a)
          (TwistEnd.mulVec_d dataM (ρM.map_grading _ _ (x.2 b)) y)
        change TwistCol.ent dataM (TwistEnd.mulVec dataM ((TwistEnd.dga dataM).d (ρM.toAlgebraHom (TwistCol.ent dataN x.1 b))) y) a = _ at hmv
        rw [(ρM.map_d _).symm] at hmv
        have hsum1 : ∑ q : CompIdx keep, TwistEnd.val dataM (ρM.toAlgebraHom (dataN.δ b q.1.1)) a q.1.2 * TwistCol.ent dataM (wb q.1.1) q.1.2 =
            ∑ c : α, TwistEnd.val dataM (ρM.toAlgebraHom (∑ b' : β, dataN.δ b b' * TwistCol.ent dataN x.1 b')) a c * TwistCol.ent dataM y c := by
          have hs := (sum_subtype_of_zero (fun q : β × α ↦ keep q.1 q.2)
            (fun q ↦ TwistEnd.val dataM (ρM.toAlgebraHom (dataN.δ b q.1)) a q.2 * TwistCol.ent dataM (wb q.1) q.2)
            fun q hq ↦ by rw [hwb0 q.1 q.2 hq, mul_zero]).symm
          rw [hs, Fintype.sum_prod_type]
          have h1 : ∀ b' : β, ∑ a' : α, TwistEnd.val dataM (ρM.toAlgebraHom (dataN.δ b b')) a a' * TwistCol.ent dataM (wb b') a' =
              ∑ c : α, TwistEnd.val dataM (ρM.toAlgebraHom (dataN.δ b b' * TwistCol.ent dataN x.1 b')) a c * TwistCol.ent dataM y c := fun b' ↦ by
            have hmv' := congrArg (fun z ↦ TwistCol.ent dataM z a)
              (TwistEnd.mulVec_mul dataM (ρM.toAlgebraHom (dataN.δ b b')) (ρM.toAlgebraHom (TwistCol.ent dataN x.1 b')) y)
            have hmm : ρM.toAlgebraHom (dataN.δ b b' * TwistCol.ent dataN x.1 b') =
                ρM.toAlgebraHom (dataN.δ b b') * ρM.toAlgebraHom (TwistCol.ent dataN x.1 b') := map_mul _ _ _
            rw [← hmm] at hmv'; exact hmv'.symm
          simp_rw [h1]
          have h2 := hval_sum Finset.univ
          rw [show (∑ c : α, TwistEnd.val dataM (ρM.toAlgebraHom (∑ b' : β, dataN.δ b b' * TwistCol.ent dataN x.1 b')) a c * TwistCol.ent dataM y c) =
            ∑ c : α, (∑ b' : β, TwistEnd.val dataM (ρM.toAlgebraHom (dataN.δ b b' * TwistCol.ent dataN x.1 b')) a c) * TwistCol.ent dataM y c from
            Finset.sum_congr rfl fun c _ ↦ by rw [congrFun h2 c]]
          simp_rw [Finset.sum_mul]
          exact Finset.sum_comm
        have hsum2 : ∑ q : CompIdx keep, (if b = q.1.1 then TwistCol.sgn dataN q.1.1 • dataM.δ a q.1.2 else 0) * TwistCol.ent dataM (wb q.1.1) q.1.2 =
            TwistCol.sgn dataN b • ∑ a' : α, dataM.δ a a' * TwistCol.ent dataM (wb b) a' := by
          have hs := (sum_subtype_of_zero (fun q : β × α ↦ keep q.1 q.2)
            (fun q ↦ (if b = q.1 then TwistCol.sgn dataN q.1 • dataM.δ a q.2 else 0) * TwistCol.ent dataM (wb q.1) q.2)
            fun q hq ↦ by rw [hwb0 q.1 q.2 hq, mul_zero]).symm
          rw [hs, Fintype.sum_prod_type, Finset.sum_eq_single b (fun b' _ hb' ↦
              Finset.sum_eq_zero fun a' _ ↦ by rw [ite_eq_right (Ne.symm hb'), zero_mul]) (by simp),
            Finset.smul_sum]
          exact Finset.sum_congr rfl fun a' _ ↦ by rw [ite_eq_left rfl, smul_mul_assoc]
        change TwistCol.ent C ((TwistCol.module C).d wsub) ⟨(b, a), hp⟩ =
          TwistCol.ent dataM (TwistEnd.mulVec dataM (ρM.toAlgebraHom (TwistCol.ent dataN ((TwistCol.module dataN).d x.1) b)) y) a +
          (p.negOnePow : ℤ) • TwistCol.ent dataM (TwistEnd.mulVec dataM (ρM.toAlgebraHom (TwistCol.ent dataN x.1 b)) ((TwistCol.module dataM).d y)) a
        rw [TwistCol.ent_d C wsub ⟨(b, a), hp⟩, TwistCol.ent_d dataN x.1 b, map_add, map_zsmul]
        have hsumC : ∑ q : CompIdx keep, C.δ ⟨(b, a), hp⟩ q * TwistCol.ent dataM (wb q.1.1) q.1.2 = _ :=
          (Finset.sum_congr rfl fun q _ ↦ add_mul _ _ _).trans (Finset.sum_add_distrib.trans (congrArg₂ (· + ·) hsum1 hsum2))
        change (∑ q : CompIdx keep, C.δ ⟨(b, a), hp⟩ q * TwistCol.ent dataM (wb q.1.1) q.1.2) +
            TwistCol.sgn C ⟨(b, a), hp⟩ • U.d (TwistCol.ent dataM (wb b) a) =
          (∑ c : α, (TwistEnd.val dataM (ρM.toAlgebraHom _) a c +
              TwistCol.sgn dataN b • TwistEnd.val dataM (ρM.toAlgebraHom (V.d (TwistCol.ent dataN x.1 b))) a c) * TwistCol.ent dataM y c) +
            (p.negOnePow : ℤ) • TwistCol.ent dataM (TwistEnd.mulVec dataM (ρM.toAlgebraHom (TwistCol.ent dataN x.1 b)) ((TwistCol.module dataM).d y)) a
        simp_rw [add_mul, Finset.sum_add_distrib, smul_mul_assoc, ← Finset.smul_sum]
        rw [hsumC]
        change _ + TwistCol.sgn C ⟨(b, a), hp⟩ • U.d (TwistCol.ent dataM (wb b) a) =
          _ + TwistCol.sgn dataN b • TwistCol.ent dataM (TwistEnd.mulVec dataM (ρM.toAlgebraHom (V.d (TwistCol.ent dataN x.1 b))) y) a + _
        rw [hmv]
        change _ = _ + TwistCol.sgn dataN b • (TwistCol.ent dataM ((TwistCol.module dataM).d (wb b)) a -
          ((p - dataN.deg b).negOnePow : ℤ) • TwistCol.ent dataM (TwistEnd.mulVec dataM (ρM.toAlgebraHom (TwistCol.ent dataN x.1 b)) ((TwistCol.module dataM).d y)) a) + _
        rw [TwistCol.ent_d dataM (wb b) a, smul_sub, smul_add, smul_smul, smul_smul]
        have hs1 : TwistCol.sgn C ⟨(b, a), hp⟩ = TwistCol.sgn dataN b * TwistCol.sgn dataM a := by
          simp only [TwistCol.sgn, C, compTwistData, Int.negOnePow_add, Units.val_mul]
        have hs2 : TwistCol.sgn dataN b * ((p - dataN.deg b).negOnePow : ℤ) = (p.negOnePow : ℤ) := by
          simp only [TwistCol.sgn, ← Units.val_mul, ← Int.negOnePow_add]; congr 2; ring
        rw [hs1, hs2]; abel)
      balance := fun _ _ m x y v ↦ TwistCol.ent_ext C (funext fun ⟨⟨b, a⟩, _⟩ ↦ by
        have hact : ((M.leftAction.val.action m v).v _ _ rfl y).1 =
            TwistEnd.mulVec dataM (ρM.toAlgebraHom v.1) y.1 := by
          dsimp only [M, TwistEnd.bimodule]; erw [bimoduleOfAction_action]; rfl
        have hxv : TwistCol.ent dataN (N.rightModule.rmodule.smul (op v.1) x.1) b =
            TwistCol.ent dataN x.1 b * v.1 := TwistCol.ent_smul dataN v.1 x.1 b
        change TwistCol.ent dataM (TwistEnd.mulVec dataM (ρM.toAlgebraHom (TwistCol.ent dataN (N.rightModule.rmodule.smul (op v.1) x.1) b)) y.1) a =
          TwistCol.ent dataM (TwistEnd.mulVec dataM (ρM.toAlgebraHom (TwistCol.ent dataN x.1 b)) ((M.leftAction.val.action m v).v _ _ rfl y).1) a
        rw [hxv, hact, map_mul, TwistEnd.mulVec_mul])
      map_right := fun x y u ↦ TwistCol.ent_ext C (funext fun p ↦ by
        rcases p with ⟨⟨b, a⟩, hp⟩
        change ∑ c, TwistEnd.val dataM (ρM.toAlgebraHom (TwistCol.ent dataN x b)) a c * (TwistCol.ent dataM y c * u) =
          (∑ c, TwistEnd.val dataM (ρM.toAlgebraHom (TwistCol.ent dataN x b)) a c * TwistCol.ent dataM y c) * u
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun c _ ↦ (mul_assoc _ _ _).symm) }
  let fwd : tensorObj M N.rightModule ⟶ P.rightModule := bimTensorLift M N.rightModule P.rightModule t
  let bwdLin : P.rightModule.M →ₗ[R] (tensorObj M N.rightModule).M :=
    { toFun := fun z ↦ ∑ p : CompIdx keep,
        (tensorObj M N.rightModule).rmodule.smul (op (TwistCol.ent C z p))
          ((tensorPure M N.rightModule).toLinearMap (TwistCol.gen dataN p.1.1) (TwistCol.gen dataM p.1.2))
      map_add' := fun z₁ z₂ ↦ by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p _ ↦ by
          change (tensorObj M N.rightModule).rmodule.smul (op (TwistCol.ent C z₁ p + TwistCol.ent C z₂ p)) _ = _
          rw [MulOpposite.op_add]; exact (tensorObj M N.rightModule).rmodule.add_smul _ _ _
      map_smul' := fun r z ↦ by
        rw [RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun p _ ↦ by
          change (tensorObj M N.rightModule).rmodule.smul (op (r • TwistCol.ent C z p)) _ = _
          rw [MulOpposite.op_smul]; exact (tensorObj M N.rightModule).isScalarTower.smul_assoc _ _ _ }
  let rightIso : tensorObj M N.rightModule ≅ P.rightModule :=
    dgIsoOfInv_dc fwd bwdLin
      (fun z ↦ bimTensor_induction M N.rightModule (P := fun z ↦ bwdLin (fwd.toFun z) = z)
        (by simp) (fun a b ha hb ↦ by rw [map_add, map_add, ha, hb])
        (fun r a ha ↦ by rw [map_smul, map_smul, ha]) (fun x y ↦ by
          induction x using DirectSum.Decomposition.inductionOn N.rightModule.grading with
          | zero => simp
          | add x₁ x₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
          | @homogeneous p x =>
            induction y using DirectSum.Decomposition.inductionOn M.rightModule.grading with
            | zero => simp
            | add y₁ y₂ h₁ h₂ => simp only [map_add, h₁, h₂]
            | @homogeneous q y =>
              rw [bimTensorLift_pure]
              have hstep : ∀ b : β,
                  (tensorPure M N.rightModule).toLinearMap
                    (N.rightModule.rmodule.smul (op (TwistCol.ent dataN x.1 b)) (TwistCol.gen dataN b)) y.1 =
                  ∑ a : α, (tensorObj M N.rightModule).rmodule.smul
                    (op (TwistCol.ent dataM (TwistEnd.mulVec dataM (ρM.toAlgebraHom (TwistCol.ent dataN x.1 b)) y.1) a))
                    ((tensorPure M N.rightModule).toLinearMap (TwistCol.gen dataN b) (TwistCol.gen dataM a)) := fun b ↦ by
                let w := TwistEnd.mulVec dataM (ρM.toAlgebraHom (TwistCol.ent dataN x.1 b)) y.1
                have hbal : (tensorPure M N.rightModule).toLinearMap
                    (N.rightModule.rmodule.smul (op (TwistCol.ent dataN x.1 b)) (TwistCol.gen dataN b)) y.1 =
                    (tensorPure M N.rightModule).toLinearMap (TwistCol.gen dataN b) w := by
                  have hb := (tensorPure M N.rightModule).balance (dataN.deg b) q (p - dataN.deg b)
                    ⟨TwistCol.gen dataN b, (TwistCol.basis dataN).gen_mem b⟩ y ⟨TwistCol.ent dataN x.1 b, x.2 b⟩
                  refine hb.trans (congrArg _ ?_)
                  dsimp only [M, TwistEnd.bimodule, w]; erw [bimoduleOfAction_action]; rfl
                rw [hbal]
                conv_lhs => rw [← (TwistCol.basis dataM).expand w]
                rw [map_sum]
                exact Finset.sum_congr rfl fun a _ ↦ (tensorPure M N.rightModule).map_right _ _ _
              have hx_exp : (tensorPure M N.rightModule).toLinearMap x.1 y.1 =
                  ∑ b : β, ∑ a : α, (tensorObj M N.rightModule).rmodule.smul
                    (op (TwistCol.ent dataM (TwistEnd.mulVec dataM (ρM.toAlgebraHom (TwistCol.ent dataN x.1 b)) y.1) a))
                    ((tensorPure M N.rightModule).toLinearMap (TwistCol.gen dataN b) (TwistCol.gen dataM a)) := by
                conv_lhs => rw [← (TwistCol.basis dataN).expand x.1]
                rw [map_sum, LinearMap.sum_apply]
                exact Finset.sum_congr rfl fun b _ ↦ hstep b
              rw [hx_exp]
              have hs := (sum_subtype_of_zero (fun r : β × α ↦ keep r.1 r.2)
                (fun r ↦ (tensorObj M N.rightModule).rmodule.smul
                  (op (TwistCol.ent dataM (TwistEnd.mulVec dataM (ρM.toAlgebraHom (TwistCol.ent dataN x.1 r.1)) y.1) r.2))
                  ((tensorPure M N.rightModule).toLinearMap (TwistCol.gen dataN r.1) (TwistCol.gen dataM r.2)))
                fun r hr ↦ by
                  have hz : TwistCol.ent dataM (TwistEnd.mulVec dataM (ρM.toAlgebraHom (TwistCol.ent dataN x.1 r.1)) y.1) r.2 = 0 :=
                    Finset.sum_eq_zero fun c _ ↦ by
                      rw [compTwist_entry_eq_zero_of_not_keep_left dataM ρM dataN keep hdiag (TwistCol.f_ent dataN x.1 r.1) hr, zero_mul]
                  rw [hz, MulOpposite.op_zero]; exact (tensorObj M N.rightModule).rmodule.zero_smul _).symm
              exact hs.trans (Fintype.sum_prod_type _)) z)
      (fun z ↦ by
        dsimp only [bwdLin, LinearMap.coe_mk, AddHom.coe_mk]
        rw [map_sum]
        refine TwistCol.ent_ext C (funext fun p ↦ ?_)
        rw [TwistCol.ent_sum, Finset.sum_apply]
        refine (Finset.sum_eq_single p (fun q _ hqp ↦ ?_) (by simp)).trans ?_
        · letI := (tensorObj M N.rightModule).rmodule
          letI := P.rightModule.rmodule
          have hfs := fwd.map_smul ((tensorPure M N.rightModule).toLinearMap (TwistCol.gen dataN q.1.1) (TwistCol.gen dataM q.1.2)) (TwistCol.ent C z q)
          change TwistCol.ent C (fwd.toFun (op (TwistCol.ent C z q) • _)) p = 0
          rw [hfs, bimTensorLift_pure, TwistCol.ent_smul]
          change (∑ c, TwistEnd.val dataM (ρM.toAlgebraHom (TwistCol.ent dataN (TwistCol.gen dataN q.1.1) p.1.1)) p.1.2 c *
            TwistCol.ent dataM (TwistCol.gen dataM q.1.2) c) * _ = 0
          rw [Finset.sum_eq_single q.1.2 (fun c _ hc ↦ by rw [TwistCol.ent_gen dataM, Pi.single_eq_of_ne hc, mul_zero]) (by simp),
            TwistCol.ent_gen dataM, Pi.single_eq_same, TwistCol.ent_gen dataN]
          by_cases hb : p.1.1 = q.1.1
          · rw [hb, Pi.single_eq_same, hdiag,
              ite_eq_right (fun h ↦ hqp (Subtype.ext (Prod.ext hb.symm h.1.symm))), zero_mul, zero_mul]
          · rw [Pi.single_eq_of_ne hb, map_zero]
            change ((0 : U.A) * _) * _ = 0; rw [zero_mul, zero_mul]
        · letI := (tensorObj M N.rightModule).rmodule
          letI := P.rightModule.rmodule
          have hfs := fwd.map_smul ((tensorPure M N.rightModule).toLinearMap (TwistCol.gen dataN p.1.1) (TwistCol.gen dataM p.1.2)) (TwistCol.ent C z p)
          change TwistCol.ent C (fwd.toFun (op (TwistCol.ent C z p) • _)) p = TwistCol.ent C z p
          rw [hfs, bimTensorLift_pure, TwistCol.ent_smul]
          change (∑ c, TwistEnd.val dataM (ρM.toAlgebraHom (TwistCol.ent dataN (TwistCol.gen dataN p.1.1) p.1.1)) p.1.2 c *
            TwistCol.ent dataM (TwistCol.gen dataM p.1.2) c) * TwistCol.ent C z p = TwistCol.ent C z p
          rw [Finset.sum_eq_single p.1.2 (fun c _ hc ↦ by rw [TwistCol.ent_gen dataM, Pi.single_eq_of_ne hc, mul_zero]) (by simp),
            TwistCol.ent_gen dataM, Pi.single_eq_same, TwistCol.ent_gen dataN, Pi.single_eq_same,
            hdiag, ite_eq_left ⟨rfl, p.2⟩, dataM.f_idem]
          exact TwistCol.f_ent C z p)
      (fun n z hz ↦ Submodule.sum_mem _ fun p _ ↦ by
        have hgen := (tensorPure M N.rightModule).map_grading (dataN.deg p.1.1) (dataM.deg p.1.2)
          ⟨TwistCol.gen dataN p.1.1, (TwistCol.basis dataN).gen_mem p.1.1⟩
          ⟨TwistCol.gen dataM p.1.2, (TwistCol.basis dataM).gen_mem p.1.2⟩
        have hm := (tensorObj M N.rightModule).smul_mem (dataN.deg p.1.1 + dataM.deg p.1.2)
          (n - (dataN.deg p.1.1 + dataM.deg p.1.2)) _ _ hgen (hz p)
        have hd : dataN.deg p.1.1 + dataM.deg p.1.2 + (n - (dataN.deg p.1.1 + dataM.deg p.1.2)) = n := by ring
        exact hd ▸ hm)
  refine isoOfRightIso W U rightIso fun w z ↦ ?_
  induction w using DirectSum.Decomposition.inductionOn W.grading with
  | zero =>
    simp only [lact, map_zero, LinearMap.zero_apply]
  | add w₁ w₂ h₁ h₂ =>
    simp only [lact, map_add, LinearMap.add_apply] at h₁ h₂ ⊢
    exact congrArg₂ (· + ·) h₁ h₂
  | @homogeneous n w =>
    refine bimTensor_induction M N.rightModule
      (P := fun z ↦ rightIso.hom.toFun (lact (compTensor N M) w.1 z) = lact P w.1 (rightIso.hom.toFun z))
      (by simp only [lact, map_zero])
      (fun z₁ z₂ h₁ h₂ ↦ by simp only [lact, map_add]; rw [h₁, h₂])
      (fun r z₁ h₁ ↦ by simp only [lact, map_smul]; rw [h₁])
      (fun x y ↦ by
        change fwd.toFun (lact (compTensor N M) w.1 ((tensorPure M N.rightModule).toLinearMap x y)) =
          lact P w.1 (fwd.toFun ((tensorPure M N.rightModule).toLinearMap x y))
        rw [show lact (compTensor N M) w.1 ((tensorPure M N.rightModule).toLinearMap x y) =
            (tensorPure M N.rightModule).toLinearMap (lact N w.1 x) y from
          compTensor_leftActionTotal_tensorPure N M w x y,
          bimTensorLift_pure, bimTensorLift_pure, lact_twistEnd, lact_twistEnd]
        refine TwistCol.ent_ext C (funext fun ⟨⟨b, a⟩, hp⟩ ↦ ?_)
        change ∑ c : α, TwistEnd.val dataM (ρM.toAlgebraHom (∑ b' : β,
            TwistEnd.val dataN (ρN.toAlgebraHom w.1) b b' * TwistCol.ent dataN x b')) a c * TwistCol.ent dataM y c =
          ∑ q : CompIdx keep, TwistEnd.val dataM (ρM.toAlgebraHom (TwistEnd.val dataN (ρN.toAlgebraHom w.1) b q.1.1)) a q.1.2 *
            TwistCol.ent dataM (TwistEnd.mulVec dataM (ρM.toAlgebraHom (TwistCol.ent dataN x q.1.1)) y) q.1.2
        have hval_sum : ∀ s : Finset β, TwistEnd.val dataM (ρM.toAlgebraHom (∑ b' ∈ s,
            TwistEnd.val dataN (ρN.toAlgebraHom w.1) b b' * TwistCol.ent dataN x b')) a =
            fun c ↦ ∑ b' ∈ s, TwistEnd.val dataM (ρM.toAlgebraHom
              (TwistEnd.val dataN (ρN.toAlgebraHom w.1) b b' * TwistCol.ent dataN x b')) a c :=
          fun s ↦ Finset.induction_on s (funext fun _ ↦ by rw [Finset.sum_empty, map_zero]; rfl)
            fun b' s' hb' ih ↦ funext fun c ↦ by
              rw [Finset.sum_insert hb', Finset.sum_insert hb', map_add]
              exact congrArg (_ + ·) (congrFun ih c)
        have hs := (sum_subtype_of_zero (fun q : β × α ↦ keep q.1 q.2)
          (fun q ↦ TwistEnd.val dataM (ρM.toAlgebraHom (TwistEnd.val dataN (ρN.toAlgebraHom w.1) b q.1)) a q.2 *
            TwistCol.ent dataM (TwistEnd.mulVec dataM (ρM.toAlgebraHom (TwistCol.ent dataN x q.1)) y) q.2)
          fun q hq ↦ by
            have hz : TwistCol.ent dataM (TwistEnd.mulVec dataM (ρM.toAlgebraHom (TwistCol.ent dataN x q.1)) y) q.2 = 0 :=
              Finset.sum_eq_zero fun c _ ↦ by
                rw [compTwist_entry_eq_zero_of_not_keep_left dataM ρM dataN keep hdiag (TwistCol.f_ent dataN x q.1) hq, zero_mul]
            rw [hz, mul_zero]).symm
        rw [hval_sum Finset.univ, hs, Fintype.sum_prod_type]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b' _ ↦ ?_
        have hmv' := congrArg (fun z ↦ TwistCol.ent dataM z a)
          (TwistEnd.mulVec_mul dataM (ρM.toAlgebraHom (TwistEnd.val dataN (ρN.toAlgebraHom w.1) b b'))
            (ρM.toAlgebraHom (TwistCol.ent dataN x b')) y)
        have hmm : ρM.toAlgebraHom (TwistEnd.val dataN (ρN.toAlgebraHom w.1) b b' * TwistCol.ent dataN x b') =
            ρM.toAlgebraHom (TwistEnd.val dataN (ρN.toAlgebraHom w.1) b b') * ρM.toAlgebraHom (TwistCol.ent dataN x b') := map_mul _ _ _
        rw [← hmm] at hmv'; exact hmv') z

/-- Derived-Hom composition isomorphism for two finite strictly weighted `TwistEnd` bimodules. -/
theorem rHom_comp_twistEnd_iso {U V W : DifferentialGradedAlgebra.{0, 0} R}
    {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (dataM : TwistCol.Data U α) (ρM : V.Hom (TwistEnd.dga dataM))
    (dataN : TwistCol.Data V β) (wN : β → ℕ) (hwN : ∀ j i, dataN.δ j i ≠ 0 → wN j < wN i)
    (keep : β → α → Prop) [∀ b a, Decidable (keep b a)]
    (hdiag : ∀ b a' a, TwistEnd.val dataM (ρM.toAlgebraHom (dataN.f b)) a' a =
      if a' = a ∧ keep b a' then dataM.f a' else 0)
    (ρN : W.Hom (TwistEnd.dga dataN)) :
    Nonempty (rHomD (TwistEnd.bimodule dataM ρM) ⋙ rHomD (TwistEnd.bimodule dataN ρN) ≅
      rHomD (TwistEnd.bimodule (compTwistData dataM ρM dataN keep hdiag)
        (compTwistHom dataM ρM dataN keep hdiag ρN))) := by
  let M := TwistEnd.bimodule dataM ρM
  let N := TwistEnd.bimodule dataN ρN
  let P := TwistEnd.bimodule (compTwistData dataM ρM dataN keep hdiag)
    (compTwistHom dataM ρM dataN keep hdiag ρN)
  have hN : kProj V N.rightModule := TwistCol.leftOrthogonal dataN wN hwN
  let eL : derivedTensorFunctor N ⋙ derivedTensorFunctor M ≅ derivedTensorFunctor P :=
    (projectiveCompIso N M hN).symm ≪≫ tensorIsoStrict (compTwistBimIso dataM ρM dataN keep hdiag ρN)
  exact ⟨(((adjD N).comp (adjD M)).ofNatIsoLeft eL).rightAdjointUniq (adjD P)⟩

end CompTwist

/-! ## Section 2: Homological-epimorphism restriction criterion -/

section HomologicalEpiCriterion

variable {R : Type} [CommRing R]

/-- If `φ : A → U` is a homological epimorphism and `F ⋙ derivedRestriction φ ≅ derivedRestriction φ`,
then `F ≅ 𝟭 (derivedCategory' U)`. -/
private def natIso_id_of_whiskerRight_ff {C D : Type*} [Category C] [Category D]
    (F : C ⥤ C) (G : C ⥤ D) [G.Full] [G.Faithful] (e : F ⋙ G ≅ G) : F ≅ 𝟭 C :=
  NatIso.ofComponents (fun X ↦ G.preimageIso (e.app X)) fun {X Y} f ↦ G.map_injective (by
    simp only [Functor.map_comp, Functor.preimageIso_hom, Functor.map_preimage, Functor.id_map]
    exact e.hom.naturality f)

/-- If `φ : A → U` is a homological epimorphism and `rHomD (compData, compHom ∘ φ) ≅ derivedRestriction φ`,
then `rHomD (compData, compHom) ≅ 𝟭 (derivedCategory' U)`. -/
theorem rHom_iso_id_of_restrictLeft_iso {A U : DifferentialGradedAlgebra.{0, 0} R}
    (φ : A.Hom U) (hφ : IsHomologicalEpi φ)
    {γ : Type} [Fintype γ] [DecidableEq γ]
    (compData : TwistCol.Data U γ) (compHom : U.Hom (TwistEnd.dga compData))
    (e : rHomD (TwistEnd.bimodule compData (compHom.comp φ)) ≅ derivedRestriction φ) :
    Nonempty (rHomD (TwistEnd.bimodule compData compHom) ≅ 𝟭 (derivedCategory' U)) := by
  obtain ⟨_, _⟩ := (isHomologicalEpi_iff_fullyFaithful φ).mp hφ
  let P := TwistEnd.bimodule compData (compHom.comp φ)
  let P' := TwistEnd.bimodule compData compHom
  let eRes : rHomD P ≅ rHomD P' ⋙ derivedRestriction φ :=
    colHomRestrictIso φ P P' (Iso.refl (TwistCol.module compData)) fun a y ↦ by
      change lact P' (φ.toAlgebraHom a) y = lact P a y
      rw [lact_twistEnd, lact_twistEnd]; rfl
  exact ⟨natIso_id_of_whiskerRight_ff (rHomD P') (derivedRestriction φ) (eRes.symm ≪≫ e)⟩

/-- Given a homological epimorphism `φ : A → U` and a strict `(A, U)`-bimodule `P` with
quasi-isomorphisms `q₁ : P ⟶ regular φ` and `q₂ : P ⟶ TwistEnd.bimodule compData (compHom.comp φ)`,
we have `rHomD (TwistEnd.bimodule compData compHom) ≅ 𝟭 (derivedCategory' U)`. -/
theorem rHom_iso_id_of_bimodule_zigzag {A U : DifferentialGradedAlgebra.{0, 0} R}
    (φ : A.Hom U) (hφ : IsHomologicalEpi φ)
    {γ : Type} [Fintype γ] [DecidableEq γ]
    (compData : TwistCol.Data U γ) (compHom : U.Hom (TwistEnd.dga compData))
    (P : Bimodule A U)
    (q₁ : P ⟶ regular φ) (hq₁ : QuasiIso ((forgetToCochainComplex U).map q₁.rightHom))
    (q₂ : P ⟶ TwistEnd.bimodule compData (compHom.comp φ))
    (hq₂ : QuasiIso ((forgetToCochainComplex U).map q₂.rightHom)) :
    Nonempty (rHomD (TwistEnd.bimodule compData compHom) ≅ 𝟭 (derivedCategory' U)) := by
  let eL : derivedTensorFunctor (TwistEnd.bimodule compData (compHom.comp φ)) ≅
      derivedTensorFunctor (regular φ) :=
    (tensorIsoQI q₂ hq₂).symm ≪≫ tensorIsoQI q₁ hq₁
  let eR : rHomD (TwistEnd.bimodule compData (compHom.comp φ)) ≅ derivedRestriction φ :=
    homIsoTensorIso eL ≪≫ (adjD (regular φ)).rightAdjointUniq (derivedTensorFunctor_adj_derivedRestriction φ)
  exact rHom_iso_id_of_restrictLeft_iso φ hφ compData compHom eR

end HomologicalEpiCriterion

/-! ## Section 3: `P_Δ`-based `(p1Alg R true, S)`-bimodule QI criterion -/

section DiagBimCriterion

variable {R : Type} [CommRing R]

/-- The enveloping-algebra pushforward `id ⊗ φ : (p1PinFD R)ᵉ → (p1Alg R true)ᵒᵖ ⊗ S`. -/
def p1EnvPush {S : DifferentialGradedAlgebra.{0, 0} R} (φ : (p1Alg R true).Hom S) :
    (Env.E (p1PinFD R).toDGA).Hom (tensorAlgebra (p1Alg R true) S) :=
  tensorHomPair (oppAlgebra (p1Alg R true)).idHom φ

/-- Action of `u : (p1PinFD R)ᵉ` on `TwistCol.module compData` via `toTensorModule` and `p1EnvPush φ`. -/
def p1EnvAct {S : DifferentialGradedAlgebra.{0, 0} R} (φ : (p1Alg R true).Hom S)
    {γ : Type} [Fintype γ] [DecidableEq γ]
    (compData : TwistCol.Data S γ) (ρ : (p1Alg R true).Hom (TwistEnd.dga compData))
    (u : (Env.E (p1PinFD R).toDGA).A) (x : (TwistCol.module compData).M) :
    (TwistCol.module compData).M :=
  (toTensorModule (p1Alg R true) S (TwistEnd.bimodule compData ρ)).rmodule.smul
    (op ((p1EnvPush φ).toAlgebraHom u)) x

lemma p1EnvAct_zero_left {S : DifferentialGradedAlgebra.{0, 0} R} (φ : (p1Alg R true).Hom S)
    {γ : Type} [Fintype γ] [DecidableEq γ]
    (compData : TwistCol.Data S γ) (ρ : (p1Alg R true).Hom (TwistEnd.dga compData))
    (x : (TwistCol.module compData).M) : p1EnvAct φ compData ρ 0 x = 0 := by
  dsimp only [p1EnvAct]; rw [map_zero, MulOpposite.op_zero]
  exact (toTensorModule (p1Alg R true) S (TwistEnd.bimodule compData ρ)).rmodule.zero_smul x

lemma p1EnvAct_add_left {S : DifferentialGradedAlgebra.{0, 0} R} (φ : (p1Alg R true).Hom S)
    {γ : Type} [Fintype γ] [DecidableEq γ]
    (compData : TwistCol.Data S γ) (ρ : (p1Alg R true).Hom (TwistEnd.dga compData))
    (u₁ u₂ : (Env.E (p1PinFD R).toDGA).A) (x : (TwistCol.module compData).M) :
    p1EnvAct φ compData ρ (u₁ + u₂) x =
      p1EnvAct φ compData ρ u₁ x + p1EnvAct φ compData ρ u₂ x := by
  dsimp only [p1EnvAct]; rw [map_add, MulOpposite.op_add]
  exact (toTensorModule (p1Alg R true) S (TwistEnd.bimodule compData ρ)).rmodule.add_smul _ _ x

lemma p1EnvAct_neg_left {S : DifferentialGradedAlgebra.{0, 0} R} (φ : (p1Alg R true).Hom S)
    {γ : Type} [Fintype γ] [DecidableEq γ]
    (compData : TwistCol.Data S γ) (ρ : (p1Alg R true).Hom (TwistEnd.dga compData))
    (u : (Env.E (p1PinFD R).toDGA).A) (x : (TwistCol.module compData).M) :
    p1EnvAct φ compData ρ (-u) x = -p1EnvAct φ compData ρ u x := by
  dsimp only [p1EnvAct]; rw [map_neg, MulOpposite.op_neg]
  let MT := toTensorModule (p1Alg R true) S (TwistEnd.bimodule compData ρ)
  have hneg : MT.rmodule.smul (-op ((p1EnvPush φ).toAlgebraHom u)) x +
      MT.rmodule.smul (op ((p1EnvPush φ).toAlgebraHom u)) x = 0 := by
    rw [show MT.rmodule.smul (-_) x + MT.rmodule.smul _ x = MT.rmodule.smul (-_ + _) x from (MT.rmodule.add_smul _ _ _).symm,
      neg_add_cancel]; exact MT.rmodule.zero_smul x
  exact eq_neg_of_add_eq_zero_left hneg

lemma p1EnvAct_sub_left {S : DifferentialGradedAlgebra.{0, 0} R} (φ : (p1Alg R true).Hom S)
    {γ : Type} [Fintype γ] [DecidableEq γ]
    (compData : TwistCol.Data S γ) (ρ : (p1Alg R true).Hom (TwistEnd.dga compData))
    (u₁ u₂ : (Env.E (p1PinFD R).toDGA).A) (x : (TwistCol.module compData).M) :
    p1EnvAct φ compData ρ (u₁ - u₂) x =
      p1EnvAct φ compData ρ u₁ x - p1EnvAct φ compData ρ u₂ x := by
  rw [sub_eq_add_neg, p1EnvAct_add_left, p1EnvAct_neg_left, ← sub_eq_add_neg]

/-- Explicit formula for `p1EnvAct` on a pure tensor `Env.pt r s` and homogeneous `x`. -/
lemma p1EnvAct_pt {S : DifferentialGradedAlgebra.{0, 0} R} (φ : (p1Alg R true).Hom S)
    {γ : Type} [Fintype γ] [DecidableEq γ]
    (compData : TwistCol.Data S γ) (ρ : (p1Alg R true).Hom (TwistEnd.dga compData))
    {m q p : ℤ} {r s : (p1Alg R true).A} (hr : r ∈ (p1Alg R true).grading m)
    (hs : s ∈ (p1Alg R true).grading q)
    {x : (TwistCol.module compData).M} (hx : x ∈ (TwistCol.module compData).grading p) :
    p1EnvAct φ compData ρ (Env.pt (p1PinFD R).toDGA r s) x =
      ((m * p).negOnePow : ℤ) • (TwistCol.module compData).rmodule.smul (op (φ.toAlgebraHom s))
        (TwistEnd.mulVec compData (ρ.toAlgebraHom r) x) := by
  let A := p1Alg R true
  let B := TwistEnd.bimodule compData ρ
  let MT := toTensorModule A S B
  have hpush : (p1EnvPush φ).toAlgebraHom (Env.pt (p1PinFD R).toDGA r s) =
      (tensorInclLeft (oppAlgebra A) S).toAlgebraHom (Env.lo A r) *
        (tensorInclRight (oppAlgebra A) S).toAlgebraHom (φ.toAlgebraHom s) := by
    rw [p1EnvPush, Env.pt_def, DifferentialGradedAlgebra.tensorHomPair_tmul]
    change GradedTensorProduct.of R (oppAlgebra A).grading S.grading (Env.lo A r ⊗ₜ[R] φ.toAlgebraHom s) =
      GradedTensorProduct.includeLeft (oppAlgebra A).grading S.grading (Env.lo A r) *
        GradedTensorProduct.includeRight (oppAlgebra A).grading S.grading (φ.toAlgebraHom s)
    rw [GradedTensorProduct.includeLeft_apply, GradedTensorProduct.includeRight_apply]
    exact ((GradedTensorProduct.tmul_zero_coe_mul_coe_tmul (oppAlgebra A).grading S.grading (Env.lo A r)
      ⟨1, SetLike.one_mem_graded _⟩ ⟨1, SetLike.one_mem_graded _⟩ (φ.toAlgebraHom s)).trans
      (by rw [mul_one, one_mul])).symm
  dsimp only [p1EnvAct]
  rw [hpush, MulOpposite.op_mul,
    show MT.rmodule.smul (_ * _) x = MT.rmodule.smul _ (MT.rmodule.smul _ x) from MT.rmodule.mul_smul _ _ x]
  have hL : MT.rmodule.smul (op ((tensorInclLeft (oppAlgebra A) S).toAlgebraHom (Env.lo A r))) x =
      ((m * p).negOnePow : ℤ) • TwistEnd.mulVec compData (ρ.toAlgebraHom r) x := by
    change tensorActionApply A S B
      (GradedTensorProduct.includeLeft (oppAlgebra A).grading S.grading (Env.lo A r)) x = _
    rw [tensorActionApply_includeLeft A S B ⟨Env.lo A r, Env.lo_mem A hr⟩ ⟨x, hx⟩,
      Env.equiv_lo, Units.smul_def]
    congr 1; exact lact_twistEnd compData ρ r x
  have hR : ∀ (y : (TwistCol.module compData).M),
      MT.rmodule.smul (op ((tensorInclRight (oppAlgebra A) S).toAlgebraHom (φ.toAlgebraHom s))) y =
        (TwistCol.module compData).rmodule.smul (op (φ.toAlgebraHom s)) y := fun y ↦ by
    change tensorActionApply A S B
      (GradedTensorProduct.includeRight (oppAlgebra A).grading S.grading (φ.toAlgebraHom s)) y = _
    exact tensorActionApply_includeRight A S B (φ.toAlgebraHom s) y
  rw [hL, hR]
  letI := (TwistCol.module compData).rmodule
  exact smul_comm _ _ _

/-- Equivalence between `P1Label` and `Crossing.P1Arrow` (the arrows of `p1DiagQuiver true`). -/
def p1LabelEquivArrow : P1Label ≃ Crossing.P1Arrow where
  toFun l := ⟨l.src, l.tgt, ⟨l, Or.inl rfl, rfl, rfl⟩⟩
  invFun α := α.2.2.1
  left_inv _ := rfl
  right_inv := fun ⟨i, j, ⟨l, _, hsrc, htgt⟩⟩ ↦ by subst hsrc; subst htgt; rfl

/-- The path-algebra arrow element `ofArrow` of any `l : P1Label` in `p1Alg R true`. -/
def p1ArrowElem (R : Type) [CommRing R] (l : P1Label) : (p1Alg R true).A :=
  @ofArrow R (Fin 8) _ (p1DiagQuiver true) l.src l.tgt ⟨l, Or.inl rfl, rfl, rfl⟩

/-- Concrete data for a strict `(p1Alg R true, S)`-bimodule morphism
`p1DiagRes ⊗_A S ⟶ TwistEnd.bimodule compData ρ`. -/
structure P1IdBimMap {S : DifferentialGradedAlgebra.{0, 0} R} (φ : (p1Alg R true).Hom S)
    {γ : Type} [Fintype γ] [DecidableEq γ]
    (compData : TwistCol.Data S γ) (ρ : (p1Alg R true).Hom (TwistEnd.dga compData))
    (vert : γ → Fin 8) where
  ηVert : Fin 8 → (TwistCol.module compData).M
  ηVert_mem : ∀ v, ηVert v ∈ (TwistCol.module compData).grading 0
  ηVert_left : ∀ v g, vert g ≠ v → TwistCol.ent compData (ηVert v) g = 0
  ηVert_right : ∀ v, (TwistCol.module compData).rmodule.smul (op (φ.toAlgebraHom (eP1 (withPin := true) R v))) (ηVert v) = ηVert v
  ηVert_d : ∀ v, (TwistCol.module compData).d (ηVert v) = 0
  ηArr : Crossing.P1Arrow → (TwistCol.module compData).M
  ηArr_mem : ∀ α : Crossing.P1Arrow, ηArr α ∈ (TwistCol.module compData).grading (α.2.2.1.deg - 1)
  ηArr_left : ∀ (α : Crossing.P1Arrow) g, vert g ≠ α.2.1 → TwistCol.ent compData (ηArr α) g = 0
  ηArr_right : ∀ α : Crossing.P1Arrow,
    (TwistCol.module compData).rmodule.smul (op (φ.toAlgebraHom (eP1 (withPin := true) R α.1))) (ηArr α) = ηArr α
  ηArr_d : ∀ α : Crossing.P1Arrow,
    (TwistCol.module compData).d (ηArr α) =
      (TwistCol.module compData).rmodule.smul (op (φ.toAlgebraHom (@ofArrow R (Fin 8) _ (p1DiagQuiver true) α.1 α.2.1 α.2.2))) (ηVert α.2.1) -
      TwistEnd.mulVec compData (ρ.toAlgebraHom (@ofArrow R (Fin 8) _ (p1DiagQuiver true) α.1 α.2.1 α.2.2)) (ηVert α.1) -
      ∑ β : Crossing.P1Arrow, p1EnvAct φ compData ρ
        (letI : Quiver.{0} (Fin 8) := p1DiagQuiver true
         letI : ∀ i j : Fin 8, DecidableEq (i ⟶ j) := fun i j ↦ inferInstanceAs (DecidableEq (P1DiagHom true i j))
         foxDeriv (p1QD R true) β ((p1Alg R true).d (@ofArrow R (Fin 8) _ (p1DiagQuiver true) α.1 α.2.1 α.2.2)))
        (ηArr β)

/-- Construct a `P1IdBimMap` indexing arrow homotopies directly by `P1Label`. -/
def P1IdBimMap.ofLabels {S : DifferentialGradedAlgebra.{0, 0} R} (φ : (p1Alg R true).Hom S)
    {γ : Type} [Fintype γ] [DecidableEq γ]
    (compData : TwistCol.Data S γ) (ρ : (p1Alg R true).Hom (TwistEnd.dga compData))
    (vert : γ → Fin 8)
    (ηVert : Fin 8 → (TwistCol.module compData).M)
    (ηVert_mem : ∀ v, ηVert v ∈ (TwistCol.module compData).grading 0)
    (ηVert_left : ∀ v g, vert g ≠ v → TwistCol.ent compData (ηVert v) g = 0)
    (ηVert_right : ∀ v, (TwistCol.module compData).rmodule.smul (op (φ.toAlgebraHom (eP1 (withPin := true) R v))) (ηVert v) = ηVert v)
    (ηVert_d : ∀ v, (TwistCol.module compData).d (ηVert v) = 0)
    (ηLab : P1Label → (TwistCol.module compData).M)
    (ηLab_mem : ∀ l : P1Label, ηLab l ∈ (TwistCol.module compData).grading (l.deg - 1))
    (ηLab_left : ∀ (l : P1Label) g, vert g ≠ l.tgt → TwistCol.ent compData (ηLab l) g = 0)
    (ηLab_right : ∀ l : P1Label,
      (TwistCol.module compData).rmodule.smul (op (φ.toAlgebraHom (eP1 (withPin := true) R l.src))) (ηLab l) = ηLab l)
    (ηLab_d : ∀ l : P1Label,
      (TwistCol.module compData).d (ηLab l) =
        (TwistCol.module compData).rmodule.smul (op (φ.toAlgebraHom (p1ArrowElem R l))) (ηVert l.tgt) -
        TwistEnd.mulVec compData (ρ.toAlgebraHom (p1ArrowElem R l)) (ηVert l.src) -
        ∑ β : Crossing.P1Arrow, p1EnvAct φ compData ρ
          (letI : Quiver.{0} (Fin 8) := p1DiagQuiver true
           letI : ∀ i j : Fin 8, DecidableEq (i ⟶ j) := fun i j ↦ inferInstanceAs (DecidableEq (P1DiagHom true i j))
           foxDeriv (p1QD R true) β ((p1Alg R true).d (p1ArrowElem R l)))
          (ηLab (p1LabelEquivArrow.symm β))) :
    P1IdBimMap φ compData ρ vert where
  ηVert := ηVert
  ηVert_mem := ηVert_mem
  ηVert_left := ηVert_left
  ηVert_right := ηVert_right
  ηVert_d := ηVert_d
  ηArr α := ηLab (p1LabelEquivArrow.symm α)
  ηArr_mem α := ηLab_mem α.2.2.1
  ηArr_left α g hg := by
    rcases α with ⟨i, j, ⟨l, _, hsrc, htgt⟩⟩; subst hsrc; subst htgt; exact ηLab_left l g hg
  ηArr_right α := by
    rcases α with ⟨i, j, ⟨l, _, hsrc, htgt⟩⟩; subst hsrc; subst htgt; exact ηLab_right l
  ηArr_d α := by
    rcases α with ⟨i, j, ⟨l, _, hsrc, htgt⟩⟩; subst hsrc; subst htgt; exact ηLab_d l

/-- Helper for `compData.δ g' g = 0` when `vert g' ≠ vert g` and `ρ` is a `DiagVertexMap`. -/
lemma p1Diag_delta_eq_zero_of_ne_vert {S : DifferentialGradedAlgebra.{0, 0} R}
    {γ : Type} [Fintype γ] [DecidableEq γ]
    (compData : TwistCol.Data S γ) (ρ : (p1Alg R true).Hom (TwistEnd.dga compData))
    (vert : γ → Fin 8)
    (hρ : ∀ k j i, TwistEnd.val compData (ρ.toAlgebraHom (eP1 (withPin := true) R k)) j i =
      if j = i ∧ vert j = k then compData.f j else 0)
    {g' g : γ} (hne : vert g' ≠ vert g) : compData.δ g' g = 0 := by
  have hd := congrArg (fun M : TwistEnd.Mat compData ↦ TwistEnd.val compData M g' g)
    (show TwistEnd.dLin compData (ρ.toAlgebraHom (eP1 (withPin := true) R (vert g))) =
      ρ.toAlgebraHom ((p1Alg R true).d (eP1 (withPin := true) R (vert g))) from (ρ.map_d _).symm)
  rw [TwistEnd.val_dLin_homog compData (ρ.map_grading 0 _ (eP1_mem R (vert g))),
    Int.negOnePow_zero, Units.val_one, one_zsmul, hρ (vert g) g' g,
    ite_eq_right (by rintro ⟨rfl, _⟩; exact hne rfl), map_zero, smul_zero, add_zero] at hd
  have h1 : ∑ l, compData.δ g' l * TwistEnd.val compData (ρ.toAlgebraHom (eP1 (withPin := true) R (vert g))) l g =
      compData.δ g' g := by
    rw [Finset.sum_eq_single g (fun l _ hl ↦ by
          rw [hρ, ite_eq_right (by rintro ⟨h, _⟩; exact hl h), mul_zero]) (by simp),
      hρ, ite_eq_left ⟨rfl, rfl⟩, compData.δ_right]
  have h2 : ∑ l, TwistEnd.val compData (ρ.toAlgebraHom (eP1 (withPin := true) R (vert g))) g' l * compData.δ l g = 0 :=
    Finset.sum_eq_zero fun l _ ↦ by
      rw [hρ, ite_eq_right (by rintro ⟨_, h⟩; exact hne h), zero_mul]
  rw [h1, h2, sub_zero, show (p1Alg R true).d (eP1 (withPin := true) R (vert g)) = dP1 R (eP1 R (vert g)) from rfl,
    eP1_d, map_zero] at hd; exact hd

/-- The vertex-`v` summand `TwistCol.subData compData (fun g ↦ vert g = v)`. -/
def p1VertexSubData {S : DifferentialGradedAlgebra.{0, 0} R}
    {γ : Type} [Fintype γ] [DecidableEq γ]
    (compData : TwistCol.Data S γ) (ρ : (p1Alg R true).Hom (TwistEnd.dga compData))
    (vert : γ → Fin 8)
    (hρ : ∀ k j i, TwistEnd.val compData (ρ.toAlgebraHom (eP1 (withPin := true) R k)) j i =
      if j = i ∧ vert j = k then compData.f j else 0)
    (v : Fin 8) : TwistCol.Data S { g : γ // vert g = v } :=
  TwistCol.subData compData (fun g ↦ vert g = v)
    (fun j i hj hi ↦ p1Diag_delta_eq_zero_of_ne_vert compData ρ vert hρ (fun h ↦ hi (h ▸ hj)))

/-- The degree-0 `TwistCol.MapData` `e_v S ⟶ p1VertexSubData ... v` sending `e_v ↦ ηVert v`. -/
def P1IdBimMap.vertexMapData {S : DifferentialGradedAlgebra.{0, 0} R} {φ : (p1Alg R true).Hom S}
    {γ : Type} [Fintype γ] [DecidableEq γ]
    {compData : TwistCol.Data S γ} {ρ : (p1Alg R true).Hom (TwistEnd.dga compData)}
    {vert : γ → Fin 8} (B : P1IdBimMap φ compData ρ vert)
    (hρ : ∀ k j i, TwistEnd.val compData (ρ.toAlgebraHom (eP1 (withPin := true) R k)) j i =
      if j = i ∧ vert j = k then compData.f j else 0)
    (v : Fin 8) :
    TwistCol.MapData
      (idemLeftData (φ.toAlgebraHom (eP1 (withPin := true) R v))
        (φ.map_grading 0 _ (eP1_mem R v))
        (by rw [← map_mul, eP1_idem])
        ((φ.map_d _).symm.trans (by rw [show (p1Alg R true).d _ = dP1 R _ from rfl, eP1_d, map_zero])))
      (p1VertexSubData compData ρ vert hρ v) where
  φ g _ := TwistCol.ent compData (B.ηVert v) g.1
  mem g _ := B.ηVert_mem v g.1
  left g _ := TwistCol.f_ent compData (B.ηVert v) g.1
  right g _ := by
    have h := congrArg (fun z ↦ TwistCol.ent compData z g.1) (B.ηVert_right v)
    exact (TwistCol.ent_smul compData _ (B.ηVert v) g.1).symm.trans h
  chain g _ := by
    have hd := congrArg (fun z ↦ TwistCol.ent compData z g.1) (B.ηVert_d v)
    rw [TwistCol.ent_d] at hd
    change (∑ i : { i : γ // vert i = v }, compData.δ g.1 i.1 * TwistCol.ent compData (B.ηVert v) i.1) +
      TwistCol.sgn compData g.1 • S.d (TwistCol.ent compData (B.ηVert v) g.1) = ∑ _ : Unit, _ * (0 : S.A)
    have hsub := (sum_subtype_of_zero (fun i : γ ↦ vert i = v)
      (fun i ↦ compData.δ g.1 i * TwistCol.ent compData (B.ηVert v) i)
      fun i hi ↦ by rw [B.ηVert_left v i hi, mul_zero]).symm
    have hrhs : ∑ _ : Unit, TwistCol.ent compData (B.ηVert v) g.1 * (0 : S.A) = 0 := by
      rw [Fintype.sum_unique, mul_zero]
    exact (congrArg (· + _) hsub).trans (hd.trans hrhs.symm)

/-- The mapping cone `TwistCol.Data` of `B.vertexMapData v`. -/
abbrev P1IdBimMap.vertexCone {S : DifferentialGradedAlgebra.{0, 0} R} {φ : (p1Alg R true).Hom S}
    {γ : Type} [Fintype γ] [DecidableEq γ]
    {compData : TwistCol.Data S γ} {ρ : (p1Alg R true).Hom (TwistEnd.dga compData)}
    {vert : γ → Fin 8} (B : P1IdBimMap φ compData ρ vert)
    (hρ : ∀ k j i, TwistEnd.val compData (ρ.toAlgebraHom (eP1 (withPin := true) R k)) j i =
      if j = i ∧ vert j = k then compData.f j else 0)
    (v : Fin 8) :=
  TwistCol.cone (B.vertexMapData hρ v)

/-- A `TwistCol.MapData` with acyclic cone induces an isomorphism in `derivedCategory'`. -/
lemma vertexQI_of_isAcyclic_cone {S : DifferentialGradedAlgebra.{0, 0} R}
    {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    {T : TwistCol.Data S ι} {T' : TwistCol.Data S ι'}
    (F : TwistCol.MapData T T') (h : TwistCol.IsAcyclic (TwistCol.cone F)) :
    IsIso ((toD' S).map (TwistCol.map F)) :=
  (isIso_q_map_toHomotopyCategory_map_iff S (TwistCol.map F)).mpr
    (DifferentialGradedModule.General.quasiIso_of_isQuasiIsomorphism (TwistCol.map F)
      (TwistCol.isQuasiIsomorphism_map F h))

/-- Helper for lifting an arrow homotopy `ηArr α` when the target `p1VertexSubData` is acyclic. -/
lemma p1IdBimMap_exists_arr {S : DifferentialGradedAlgebra.{0, 0} R} (φ : (p1Alg R true).Hom S)
    {γ : Type} [Fintype γ] [DecidableEq γ]
    (compData : TwistCol.Data S γ) (ρ : (p1Alg R true).Hom (TwistEnd.dga compData))
    (vert : γ → Fin 8)
    (hρ : ∀ k j i, TwistEnd.val compData (ρ.toAlgebraHom (eP1 (withPin := true) R k)) j i =
      if j = i ∧ vert j = k then compData.f j else 0)
    (i j : Fin 8) (hacyc : TwistCol.IsAcyclic (p1VertexSubData compData ρ vert hρ j))
    {m : ℤ} {x : (TwistCol.module compData).M}
    (hx_mem : x ∈ (TwistCol.module compData).grading (m + 1))
    (hx_left : ∀ g, vert g ≠ j → TwistCol.ent compData x g = 0)
    (hx_right : (TwistCol.module compData).rmodule.smul (op (φ.toAlgebraHom (eP1 (withPin := true) R i))) x = x)
    (hx_d : (TwistCol.module compData).d x = 0) :
    ∃ y ∈ (TwistCol.module compData).grading m,
      (∀ g, vert g ≠ j → TwistCol.ent compData y g = 0) ∧
      (TwistCol.module compData).rmodule.smul (op (φ.toAlgebraHom (eP1 (withPin := true) R i))) y = y ∧
      (TwistCol.module compData).d y = x := by
  let Ts := p1VertexSubData compData ρ vert hρ j
  let xs : (TwistCol.module Ts).M := (⟨fun g ↦ TwistCol.ent compData x g.1, fun g ↦ TwistCol.f_ent compData x g.1⟩ : TwistCol.sub Ts)
  have hxs_mem : xs ∈ (TwistCol.module Ts).grading (m + 1) := fun g ↦ hx_mem g.1
  have hxs_d : (TwistCol.module Ts).d xs = 0 := TwistCol.ent_ext Ts (funext fun g ↦ by
    rw [TwistCol.ent_d]
    have h := congrArg (fun z ↦ TwistCol.ent compData z g.1) hx_d
    rw [TwistCol.ent_d] at h
    change (∑ l : { l : γ // vert l = j }, compData.δ g.1 l.1 * TwistCol.ent compData x l.1) + _ = 0
    have hsub := (sum_subtype_of_zero (fun l : γ ↦ vert l = j)
      (fun l ↦ compData.δ g.1 l * TwistCol.ent compData x l)
      fun l hl ↦ by rw [hx_left l hl, mul_zero]).symm
    exact (congrArg (· + _) hsub).trans h)
  have hxs_r : ∀ g, TwistCol.ent Ts xs g * φ.toAlgebraHom (eP1 (withPin := true) R i) = TwistCol.ent Ts xs g := fun g ↦
    (TwistCol.ent_smul compData _ x g.1).symm.trans (congrArg (fun z ↦ TwistCol.ent compData z g.1) hx_right)
  obtain ⟨ys, hys_mem, hys_d, hys_r⟩ := TwistCol.exists_d_eq_right hacyc
    (φ.map_grading 0 _ (eP1_mem R i)) (by rw [← map_mul, eP1_idem])
    ((φ.map_d _).symm.trans (by rw [show (p1Alg R true).d _ = dP1 R _ from rfl, eP1_d, map_zero]))
    hxs_mem hxs_d hxs_r
  let y : (TwistCol.module compData).M :=
    (⟨fun g ↦ if hg : vert g = j then TwistCol.ent Ts ys ⟨g, hg⟩ else 0, fun g ↦ by
      dsimp only; split_ifs with hg
      · exact TwistCol.f_ent Ts ys ⟨g, hg⟩
      · exact mul_zero _⟩ : TwistCol.sub compData)
  refine ⟨y, fun g ↦ ?_, fun g hg ↦ dif_neg hg, ?_, ?_⟩
  · change (if hg : vert g = j then _ else 0) ∈ _
    split_ifs with hg; · exact hys_mem ⟨g, hg⟩
    · exact Submodule.zero_mem _
  · refine TwistCol.ent_ext compData (funext fun g ↦ ?_)
    change TwistCol.ent compData y g * _ = TwistCol.ent compData y g
    change (if hg : vert g = j then _ else 0) * _ = if hg : vert g = j then _ else 0
    split_ifs with hg; · exact hys_r ⟨g, hg⟩
    · exact zero_mul _
  · refine TwistCol.ent_ext compData (funext fun g ↦ ?_)
    rw [TwistCol.ent_d]
    have hsum : ∑ l : γ, compData.δ g l * TwistCol.ent compData y l =
        ∑ l : { l : γ // vert l = j }, compData.δ g l.1 * TwistCol.ent Ts ys l :=
      (sum_subtype_of_zero (fun l : γ ↦ vert l = j) _ fun l hl ↦ by
        change compData.δ g l * (if h : vert l = j then _ else 0) = 0; rw [dif_neg hl, mul_zero]).trans
        (Finset.sum_congr rfl fun l _ ↦ by
          change compData.δ g l.1 * (if h : vert l.1 = j then _ else 0) = _; rw [dif_pos l.2])
    rw [hsum]
    by_cases hg : vert g = j
    · have h := congrArg (fun z ↦ TwistCol.ent Ts z ⟨g, hg⟩) hys_d
      rw [TwistCol.ent_d] at h
      rw [show TwistCol.ent compData y g = TwistCol.ent Ts ys ⟨g, hg⟩ from dif_pos hg]; exact h
    · rw [Finset.sum_eq_zero fun l _ ↦ by
            rw [p1Diag_delta_eq_zero_of_ne_vert compData ρ vert hρ (fun heq ↦ hg (heq.trans l.2)), zero_mul],
        show TwistCol.ent compData y g = 0 from dif_neg hg, map_zero, smul_zero, add_zero, hx_left g hg]

/-- Strict `tensorAlgebra A S`-module map `TwistCol.module (push (p1EnvPush φ) (p1DiagResData R)) ⟶
toTensorModule A S (TwistEnd.bimodule compData ρ)` induced by a `P1IdBimMap`. -/
private def p1IdBimMapToModHom {S : DifferentialGradedAlgebra.{0, 0} R} (φ : (p1Alg R true).Hom S)
    {γ : Type} [Fintype γ] [DecidableEq γ]
    (compData : TwistCol.Data S γ) (ρ : (p1Alg R true).Hom (TwistEnd.dga compData))
    (vert : γ → Fin 8) (B : P1IdBimMap φ compData ρ vert)
    (hρ : ∀ k j i, TwistEnd.val compData (ρ.toAlgebraHom (eP1 (withPin := true) R k)) j i =
      if j = i ∧ vert j = k then compData.f j else 0) :
    let A := p1Alg R true
    let Ps := TwistCol.push (p1EnvPush φ) (p1DiagResData R)
    TwistCol.module Ps ⟶ toTensorModule A S (TwistEnd.bimodule compData ρ) := by
  intro A Ps
  let AE := Env.E (p1PinFD R).toDGA
  let AS := tensorAlgebra A S
  let MT := toTensorModule A S (TwistEnd.bimodule compData ρ)
  let η : P1DiagIdx → (TwistCol.module compData).M
    | .inl v => B.ηVert v
    | .inr α => B.ηArr α
  have hη_mem : ∀ s : P1DiagIdx, η s ∈ (TwistCol.module compData).grading ((p1DiagResData R).deg s) := by
    rintro (v | α); · exact B.ηVert_mem v
    · exact B.ηArr_mem α
  have hη_idem : ∀ s : P1DiagIdx, p1EnvAct φ compData ρ ((p1DiagResData R).f s) (η s) = η s := by
    rintro (v | α)
    · rw [p1DiagResData_f, p1DiagLeftV, p1DiagRightV]
      change p1EnvAct φ compData ρ (Env.pt (p1PinFD R).toDGA (eP1 (withPin := true) R v) (eP1 (withPin := true) R v)) (B.ηVert v) = B.ηVert v
      rw [p1EnvAct_pt φ compData ρ (eP1_mem R v) (eP1_mem R v) (B.ηVert_mem v),
        zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul]
      have hl : TwistEnd.mulVec compData (ρ.toAlgebraHom (eP1 (withPin := true) R v)) (B.ηVert v) = B.ηVert v :=
        TwistCol.ent_ext compData (funext fun g ↦ by
          change ∑ l, TwistEnd.val compData (ρ.toAlgebraHom (eP1 (withPin := true) R v)) g l * TwistCol.ent compData (B.ηVert v) l = _
          rw [Finset.sum_eq_single g (fun l _ hl' ↦ by rw [hρ, ite_eq_right (fun h ↦ hl' h.1.symm), zero_mul]) (by simp), hρ]
          by_cases hv : vert g = v
          · rw [ite_eq_left ⟨rfl, hv⟩, TwistCol.f_ent]
          · rw [ite_eq_right (fun h ↦ hv h.2), zero_mul, B.ηVert_left v g hv])
      rw [hl]; exact B.ηVert_right v
    · rw [p1DiagResData_f, p1DiagLeftV, p1DiagRightV]
      change p1EnvAct φ compData ρ (Env.pt (p1PinFD R).toDGA (eP1 (withPin := true) R α.2.1) (eP1 (withPin := true) R α.1)) (B.ηArr α) = B.ηArr α
      rw [p1EnvAct_pt φ compData ρ (eP1_mem R α.2.1) (eP1_mem R α.1) (B.ηArr_mem α),
        zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul]
      have hl : TwistEnd.mulVec compData (ρ.toAlgebraHom (eP1 (withPin := true) R α.2.1)) (B.ηArr α) = B.ηArr α :=
        TwistCol.ent_ext compData (funext fun g ↦ by
          change ∑ l, TwistEnd.val compData (ρ.toAlgebraHom (eP1 (withPin := true) R α.2.1)) g l * TwistCol.ent compData (B.ηArr α) l = _
          rw [Finset.sum_eq_single g (fun l _ hl' ↦ by rw [hρ, ite_eq_right (fun h ↦ hl' h.1.symm), zero_mul]) (by simp), hρ]
          by_cases hv : vert g = α.2.1
          · rw [ite_eq_left ⟨rfl, hv⟩, TwistCol.f_ent]
          · rw [ite_eq_right (fun h ↦ hv h.2), zero_mul, B.ηArr_left α g hv])
      rw [hl]; exact B.ηArr_right α
  have hη_d : ∀ s : P1DiagIdx, (TwistCol.module compData).d (η s) =
      ∑ t : P1DiagIdx, p1EnvAct φ compData ρ ((p1DiagResData R).δ t s) (η t) := by
    rintro (v | α)
    · rw [Finset.sum_eq_zero fun t _ ↦ by rw [p1DiagResData_delta_vert, p1EnvAct_zero_left]]
      exact B.ηVert_d v
    · rw [Fintype.sum_sum_type]
      let eα : (p1Alg R true).A := @ofArrow R (Fin 8) _ (p1DiagQuiver true) α.1 α.2.1 α.2.2
      have heα_mem : eα ∈ (p1Alg R true).grading α.2.2.1.deg := by
        letI : Quiver.{0} (Fin 8) := p1DiagQuiver true
        exact ofArrow_mem_gradeBy (p1DiagDeg (withPin := true)) α.2.2
      have hv_sum : ∑ v : Fin 8, p1EnvAct φ compData ρ ((p1DiagResData R).δ (.inl v) (.inr α)) (B.ηVert v) =
          (TwistCol.module compData).rmodule.smul (op (φ.toAlgebraHom eα)) (B.ηVert α.2.1) -
            TwistEnd.mulVec compData (ρ.toAlgebraHom eα) (B.ηVert α.1) := by
        have hterm : ∀ v : Fin 8,
            p1EnvAct φ compData ρ ((p1DiagResData R).δ (.inl v) (.inr α)) (B.ηVert v) =
              (if v = α.2.1 then (TwistCol.module compData).rmodule.smul (op (φ.toAlgebraHom eα)) (B.ηVert α.2.1) else 0) -
              (if v = α.1 then TwistEnd.mulVec compData (ρ.toAlgebraHom eα) (B.ηVert α.1) else 0) := fun v ↦ by
          change p1EnvAct φ compData ρ ((if v = α.2.1 then Env.pt (p1PinFD R).toDGA (eP1 (withPin := true) R v) eα else 0) -
            (if v = α.1 then Env.pt (p1PinFD R).toDGA eα (eP1 (withPin := true) R v) else 0)) (B.ηVert v) = _
          rw [p1EnvAct_sub_left]
          congr 1
          · split_ifs with h
            · rw [h]
              rw [p1EnvAct_pt φ compData ρ (eP1_mem R α.2.1) heα_mem (B.ηVert_mem α.2.1),
                zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul]
              congr 1
              exact TwistCol.ent_ext compData (funext fun g ↦ by
                change ∑ l, TwistEnd.val compData (ρ.toAlgebraHom (eP1 (withPin := true) R α.2.1)) g l * TwistCol.ent compData (B.ηVert α.2.1) l = _
                rw [Finset.sum_eq_single g (fun l _ hl' ↦ by rw [hρ, ite_eq_right (fun h' ↦ hl' h'.1.symm), zero_mul]) (by simp), hρ]
                by_cases hv : vert g = α.2.1
                · rw [ite_eq_left ⟨rfl, hv⟩, TwistCol.f_ent]
                · rw [ite_eq_right (fun h' ↦ hv h'.2), zero_mul, B.ηVert_left α.2.1 g hv])
            · exact p1EnvAct_zero_left _ _ _ _
          · split_ifs with h
            · rw [h]
              rw [p1EnvAct_pt φ compData ρ heα_mem (eP1_mem R α.1) (B.ηVert_mem α.1),
                mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul]
              exact TwistCol.ent_ext compData (funext fun g ↦ by
                change (∑ l, TwistEnd.val compData (ρ.toAlgebraHom eα) g l * TwistCol.ent compData (B.ηVert α.1) l) *
                  φ.toAlgebraHom (eP1 (withPin := true) R α.1) = _
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun l _ ↦ by
                  rw [mul_assoc]
                  congr 1
                  exact (TwistCol.ent_smul compData _ (B.ηVert α.1) l).symm.trans
                    (congrArg (fun z ↦ TwistCol.ent compData z l) (B.ηVert_right α.1)))
            · exact p1EnvAct_zero_left _ _ _ _
        simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [B.ηArr_d α, hv_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      change -p1EnvAct φ compData ρ _ (B.ηArr β) = p1EnvAct φ compData ρ (-_) (B.ηArr β)
      exact (p1EnvAct_neg_left _ _ _ _ _).symm
  exact
    { toFun :=
        { toFun := fun x ↦ ∑ s : P1DiagIdx, MT.rmodule.smul (op (TwistCol.ent Ps x s)) (η s)
          map_add' := fun x₁ x₂ ↦ by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun s _ ↦ by
              change MT.rmodule.smul (op (TwistCol.ent Ps x₁ s + TwistCol.ent Ps x₂ s)) (η s) = _
              rw [MulOpposite.op_add]; exact MT.rmodule.add_smul _ _ _
          map_smul' := fun c x ↦ by
            rw [RingHom.id_apply, Finset.smul_sum]
            exact Finset.sum_congr rfl fun s _ ↦ by
              change MT.rmodule.smul (op (c • TwistCol.ent Ps x s)) (η s) = _
              rw [MulOpposite.op_smul]; exact MT.isScalarTower.smul_assoc _ _ _ }
      map_smul := fun x u ↦ by
        letI : Module AS.Aᵐᵒᵖ MT.M := MT.rmodule
        let η' : P1DiagIdx → MT.M := η
        change ∑ s : P1DiagIdx, op (TwistCol.ent Ps x s * u) • η' s = op u • ∑ s : P1DiagIdx, op (TwistCol.ent Ps x s) • η' s
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun s _ ↦ by rw [MulOpposite.op_mul, mul_smul]
      map_grading := fun p x hx ↦ Submodule.sum_mem _ fun s _ ↦ by
        have hm := MT.smul_mem (Ps.deg s) (p - Ps.deg s) (η s) (TwistCol.ent Ps x s) (hη_mem s) (hx s)
        have hd : Ps.deg s + (p - Ps.deg s) = p := by ring
        exact hd ▸ hm
      map_d := LinearMap.ext fun x ↦ by
        induction x using DirectSum.Decomposition.inductionOn (TwistCol.module Ps).grading with
        | zero =>
          change ∑ s, MT.rmodule.smul (op (TwistCol.ent Ps ((TwistCol.module Ps).d 0) s)) (η s) =
            MT.d (∑ s, MT.rmodule.smul (op (TwistCol.ent Ps 0 s)) (η s))
          simp only [map_zero, show ∀ s, TwistCol.ent Ps 0 s = 0 from fun _ ↦ rfl, MulOpposite.op_zero]
          simp only [show ∀ s, MT.rmodule.smul (0 : AS.Aᵐᵒᵖ) (η s) = 0 from fun s ↦ MT.rmodule.zero_smul _,
            Finset.sum_const_zero, map_zero]
        | add x₁ x₂ h₁ h₂ =>
          have hadd : ∀ u v : (TwistCol.module Ps).M,
              ∑ s, MT.rmodule.smul (op (TwistCol.ent Ps (u + v) s)) (η s) =
                (∑ s, MT.rmodule.smul (op (TwistCol.ent Ps u s)) (η s)) + ∑ s, MT.rmodule.smul (op (TwistCol.ent Ps v s)) (η s) := fun u v ↦ by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun s _ ↦ by
              change MT.rmodule.smul (op (TwistCol.ent Ps u s + TwistCol.ent Ps v s)) (η s) = _
              rw [MulOpposite.op_add]; exact MT.rmodule.add_smul _ _ _
          change ∑ s, MT.rmodule.smul (op (TwistCol.ent Ps ((TwistCol.module Ps).d (x₁ + x₂)) s)) (η s) =
            MT.d (∑ s, MT.rmodule.smul (op (TwistCol.ent Ps (x₁ + x₂) s)) (η s))
          have e1 : ∑ s, MT.rmodule.smul (op (TwistCol.ent Ps ((TwistCol.module Ps).d x₁) s)) (η s) =
            MT.d (∑ s, MT.rmodule.smul (op (TwistCol.ent Ps x₁ s)) (η s)) := h₁
          have e2 : ∑ s, MT.rmodule.smul (op (TwistCol.ent Ps ((TwistCol.module Ps).d x₂) s)) (η s) =
            MT.d (∑ s, MT.rmodule.smul (op (TwistCol.ent Ps x₂ s)) (η s)) := h₂
          rw [map_add, hadd, hadd, map_add, e1, e2]
        | @homogeneous p x =>
          letI : Module AS.Aᵐᵒᵖ MT.M := MT.rmodule
          let η' : P1DiagIdx → MT.M := η
          change ∑ t, op (TwistCol.ent Ps ((TwistCol.module Ps).d x.1) t) • η' t =
            MT.d (∑ s, op (TwistCol.ent Ps x.1 s) • η' s)
          rw [map_sum]
          simp_rw [TwistCol.ent_d]
          have hrhs : ∑ s, MT.d (op (TwistCol.ent Ps x.1 s) • η' s) =
              ∑ s, (∑ t, op (Ps.δ t s * TwistCol.ent Ps x.1 s) • η' t) +
                ∑ s, op (TwistCol.sgn Ps s • AS.d (TwistCol.ent Ps x.1 s)) • η' s := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun s _ ↦ by
              have hleib := MT.leibniz (Ps.deg s) (p - Ps.deg s) (η' s) (TwistCol.ent Ps x.1 s) (hη_mem s) (x.2 s)
              change MT.d (op (TwistCol.ent Ps x.1 s) • η' s) =
                op (TwistCol.ent Ps x.1 s) • MT.d (η' s) + TwistCol.sgn Ps s • (op (AS.d (TwistCol.ent Ps x.1 s)) • η' s) at hleib
              rw [hleib, show MT.d (η' s) = ∑ t, op (Ps.δ t s) • η' t from hη_d s, Finset.smul_sum]
              congr 1
              · exact Finset.sum_congr rfl fun t _ ↦ by rw [MulOpposite.op_mul, mul_smul]
              · rw [MulOpposite.op_smul, ← smul_assoc]
          rw [hrhs, Finset.sum_comm (s := Finset.univ) (t := Finset.univ), ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun t _ ↦ by rw [MulOpposite.op_add, Finset.op_sum, add_smul, Finset.sum_smul] }

/-- Strict `(A, S)`-bimodule isomorphism `compTensor (bimOf (p1DiagRes R)) (regular φ) ≅
ofTensorModule A S (TwistCol.module (push (p1EnvPush φ) (p1DiagResData R)))`. -/
private def p1DiagResPushBimIso {S : DifferentialGradedAlgebra.{0, 0} R} (φ : (p1Alg R true).Hom S) :
    compTensor (ofTensorModule (p1Alg R true) (p1Alg R true) (p1DiagRes R)) (regular φ) ≅
      ofTensorModule (p1Alg R true) S (TwistCol.module (TwistCol.push (p1EnvPush φ) (p1DiagResData R))) := by
  let A := p1Alg R true
  let AE := Env.E (p1PinFD R).toDGA
  let AS := tensorAlgebra A S
  let Da := p1DiagResData R
  let Pa := p1DiagRes R
  let Ps := TwistCol.push (p1EnvPush φ) Da
  let Ms := TwistCol.module Ps
  let Ba := ofTensorModule A A Pa
  let Bs := ofTensorModule A S Ms
  let iR := tensorIncludeRightHom (oppAlgebra A) S
  let iL := tensorIncludeLeftHom (oppAlgebra A) S
  let t : BalancedBilinearMap Ba.rightModule (regular φ) Bs.rightModule :=
    { toLinearMap :=
        { toFun := fun x ↦
            { toFun := fun s ↦
                (⟨fun idx ↦ (p1EnvPush φ).toAlgebraHom (TwistCol.ent Da x idx) * iR.toAlgebraHom s,
                  fun idx ↦ by
                    rw [← mul_assoc]
                    change (p1EnvPush φ).toAlgebraHom (Da.f idx) * (p1EnvPush φ).toAlgebraHom (TwistCol.ent Da x idx) * _ = _
                    rw [← map_mul, TwistCol.f_ent]⟩ : TwistCol.sub Ps)
              map_add' := fun s₁ s₂ ↦ TwistCol.ent_ext Ps (funext fun idx ↦ by
                change _ * iR.toAlgebraHom (s₁ + s₂) = _
                rw [map_add, mul_add]; rfl)
              map_smul' := fun c s ↦ TwistCol.ent_ext Ps (funext fun idx ↦ by
                change _ * iR.toAlgebraHom (c • s) = _
                rw [map_smul, mul_smul_comm]; rfl) }
          map_add' := fun x₁ x₂ ↦ LinearMap.ext fun s ↦ TwistCol.ent_ext Ps (funext fun idx ↦ by
            change (p1EnvPush φ).toAlgebraHom (TwistCol.ent Da (x₁ + x₂) idx) * _ = _
            rw [TwistCol.ent_add, Pi.add_apply, map_add, add_mul]; rfl)
          map_smul' := fun c x ↦ LinearMap.ext fun s ↦ TwistCol.ent_ext Ps (funext fun idx ↦ by
            change (p1EnvPush φ).toAlgebraHom (c • TwistCol.ent Da x idx) * _ = _
            rw [map_smul, smul_mul_assoc]; rfl) }
      map_grading := fun p q x s idx ↦ by
        have hm := SetLike.mul_mem_graded ((p1EnvPush φ).map_grading _ _ (x.2 idx)) (iR.map_grading q s.1 s.2)
        have hd : p - Da.deg idx + q = p + q - Da.deg idx := by ring
        exact hd ▸ hm
      map_d := fun p x s ↦ TwistCol.ent_ext Ps (funext fun idx ↦ by
        have hxi := (p1EnvPush φ).map_grading _ _ (x.2 idx)
        change ∑ idx', (p1EnvPush φ).toAlgebraHom (Da.δ idx idx') *
            ((p1EnvPush φ).toAlgebraHom (TwistCol.ent Da x.1 idx') * iR.toAlgebraHom s) +
          TwistCol.sgn Da idx • AS.d ((p1EnvPush φ).toAlgebraHom (TwistCol.ent Da x.1 idx) * iR.toAlgebraHom s) =
          (p1EnvPush φ).toAlgebraHom (TwistCol.ent Da (Pa.d x.1) idx) * iR.toAlgebraHom s +
          (p.negOnePow : ℤ) • ((p1EnvPush φ).toAlgebraHom (TwistCol.ent Da x.1 idx) * iR.toAlgebraHom (S.d s))
        let s' : S.A := s
        have hleib := DGA.leibniz_left AS ((p1EnvPush φ).map_grading _ _ (x.2 idx)) (iR.toAlgebraHom s')
        change AS.d ((p1EnvPush φ).toAlgebraHom (TwistCol.ent Da x.1 idx) * iR.toAlgebraHom s') = _ at hleib
        change ∑ idx', (p1EnvPush φ).toAlgebraHom (Da.δ idx idx') *
            ((p1EnvPush φ).toAlgebraHom (TwistCol.ent Da x.1 idx') * iR.toAlgebraHom s') +
          TwistCol.sgn Da idx • AS.d ((p1EnvPush φ).toAlgebraHom (TwistCol.ent Da x.1 idx) * iR.toAlgebraHom s') =
          (p1EnvPush φ).toAlgebraHom (TwistCol.ent Da (Pa.d x.1) idx) * iR.toAlgebraHom s' +
          (p.negOnePow : ℤ) • ((p1EnvPush φ).toAlgebraHom (TwistCol.ent Da x.1 idx) * iR.toAlgebraHom (S.d s'))
        rw [hleib, ← (p1EnvPush φ).map_d, ← iR.map_d,
          smul_add, smul_smul, TwistCol.ent_d Da x.1 idx, map_add, map_zsmul, add_mul, smul_mul_assoc]
        have hs1 : TwistCol.sgn Da idx * ((p - Da.deg idx).negOnePow : ℤ) = (p.negOnePow : ℤ) := by
          simp only [TwistCol.sgn, ← Units.val_mul, ← Int.negOnePow_add]; congr 2; ring
        have hsum : (p1EnvPush φ).toAlgebraHom (∑ idx', Da.δ idx idx' * TwistCol.ent Da x.1 idx') * iR.toAlgebraHom s' =
            ∑ idx', (p1EnvPush φ).toAlgebraHom (Da.δ idx idx') *
              ((p1EnvPush φ).toAlgebraHom (TwistCol.ent Da x.1 idx') * iR.toAlgebraHom s') := by
          rw [map_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun idx' _ ↦ by rw [map_mul, mul_assoc]
        rw [hs1, hsum, add_assoc]; rfl)
      balance := fun _ _ m x s a ↦ TwistCol.ent_ext Ps (funext fun idx ↦ by
        let s' : S.A := s.1
        have hact : ((((regular φ).leftAction.val.action m a).v _ _ rfl) s).1 = φ.toAlgebraHom a.1 * s' := rfl
        have hpt : (tensorIncludeRightHom (oppAlgebra (p1PinFD R).toDGA) (p1PinFD R).toDGA).toAlgebraHom a.1 =
            Env.pt (p1PinFD R).toDGA 1 a.1 := Env.includeRight_eq (p1PinFD R).toDGA a.1
        have hxr : TwistCol.ent Da (Ba.rightModule.rmodule.smul (op a.1) x.1) idx =
            TwistCol.ent Da x.1 idx * Env.pt (p1PinFD R).toDGA 1 a.1 := by
          change TwistCol.ent Da x.1 idx * (tensorIncludeRightHom (oppAlgebra (p1PinFD R).toDGA) (p1PinFD R).toDGA).toAlgebraHom a.1 = _
          exact congrArg (TwistCol.ent Da x.1 idx * ·) hpt
        change (p1EnvPush φ).toAlgebraHom (TwistCol.ent Da (Ba.rightModule.rmodule.smul (op a.1) x.1) idx) * iR.toAlgebraHom s' =
          (p1EnvPush φ).toAlgebraHom (TwistCol.ent Da x.1 idx) * iR.toAlgebraHom ((((regular φ).leftAction.val.action m a).v _ _ rfl) s).1
        rw [hxr, hact, map_mul, map_mul, mul_assoc]
        congr 2
        rw [p1EnvPush, Env.pt_def, Env.lo_one, DifferentialGradedAlgebra.tensorHomPair_tmul]; rfl)
      map_right := fun x s s' ↦ TwistCol.ent_ext Ps (funext fun idx ↦ by
        let s₀ : S.A := s
        change (p1EnvPush φ).toAlgebraHom (TwistCol.ent Da x idx) * iR.toAlgebraHom (s₀ * s') =
          ((p1EnvPush φ).toAlgebraHom (TwistCol.ent Da x idx) * iR.toAlgebraHom s₀) * iR.toAlgebraHom s'
        rw [map_mul, mul_assoc]) }
  let fwd : tensorObj (regular φ) Ba.rightModule ⟶ Bs.rightModule :=
    bimTensorLift (regular φ) Ba.rightModule Bs.rightModule t
  let bwdEntry (idx : P1DiagIdx) : AS.A →ₗ[R] (tensorObj (regular φ) Ba.rightModule).M :=
    (TensorProduct.lift (R := R) (M := (oppAlgebra A).A) (N := S.A)
      { toFun := fun u ↦
          { toFun := fun (s : S.A) ↦ (tensorPure (regular φ) Ba.rightModule).toLinearMap
              (Pa.rmodule.smul (op (Env.pt (p1PinFD R).toDGA ((opposite R A).equiv u) 1)) (TwistCol.gen Da idx)) s
            map_add' := fun s₁ s₂ ↦ map_add _ s₁ s₂
            map_smul' := fun c s ↦ map_smul _ c s }
        map_add' := fun u₁ u₂ ↦ LinearMap.ext fun (s : S.A) ↦ by
          change (tensorPure (regular φ) Ba.rightModule).toLinearMap
            (Pa.rmodule.smul (op (Env.pt (p1PinFD R).toDGA ((opposite R A).equiv (u₁ + u₂)) 1)) _) s = _
          rw [map_add, Env.pt_add_left, MulOpposite.op_add,
            show Pa.rmodule.smul (_ + _) _ = _ + _ from Pa.rmodule.add_smul _ _ _, map_add, LinearMap.add_apply]; rfl
        map_smul' := fun c u ↦ LinearMap.ext fun s ↦ by
          change (tensorPure (regular φ) Ba.rightModule).toLinearMap
            (Pa.rmodule.smul (op (Env.pt (p1PinFD R).toDGA ((opposite R A).equiv (c • u)) 1)) _) s = _
          rw [map_smul, Env.pt_smul_left, MulOpposite.op_smul,
            show Pa.rmodule.smul (c • _) _ = c • _ from Pa.isScalarTower.smul_assoc _ _ _, map_smul, LinearMap.smul_apply]; rfl }).comp
      (GradedTensorProduct.of R (oppAlgebra A).grading S.grading).symm.toLinearMap
  have hbwdEntry_tmul : ∀ (idx : P1DiagIdx) (r : A.A) (s : S.A),
      bwdEntry idx (GradedTensorProduct.of R (oppAlgebra A).grading S.grading (Env.lo A r ⊗ₜ[R] s)) =
        (tensorPure (regular φ) Ba.rightModule).toLinearMap
          (Pa.rmodule.smul (op (Env.pt (p1PinFD R).toDGA r 1)) (TwistCol.gen Da idx)) s := fun idx r s ↦ by
    have hsymm := (GradedTensorProduct.of R (oppAlgebra A).grading S.grading).symm_apply_apply (Env.lo A r ⊗ₜ[R] s)
    dsimp only [bwdEntry]
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    exact (congrArg _ hsymm).trans (by
      rw [TensorProduct.lift.tmul]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Env.equiv_lo])
  have hbwdEntry_zero : ∀ idx, bwdEntry idx 0 = 0 := fun idx ↦ map_zero _
  let bwdLin : Bs.rightModule.M →ₗ[R] (tensorObj (regular φ) Ba.rightModule).M :=
    { toFun := fun z ↦ ∑ idx : P1DiagIdx, bwdEntry idx (TwistCol.ent Ps z idx)
      map_add' := fun z₁ z₂ ↦ by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun idx _ ↦ by
          change bwdEntry idx (TwistCol.ent Ps z₁ idx + TwistCol.ent Ps z₂ idx) = _; rw [map_add]
      map_smul' := fun c z ↦ by
        rw [RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun idx _ ↦ by
          change bwdEntry idx (c • TwistCol.ent Ps z idx) = _; rw [map_smul] }
  let rightIso : tensorObj (regular φ) Ba.rightModule ≅ Bs.rightModule :=
    dgIsoOfInv_dc fwd bwdLin
      (fun z ↦ bimTensor_induction (regular φ) Ba.rightModule (P := fun z ↦ bwdLin (fwd.toFun z) = z)
        (by simp) (fun a b ha hb ↦ by rw [map_add, map_add, ha, hb])
        (fun r a ha ↦ by rw [map_smul, map_smul, ha]) (fun x s ↦ by
          induction s using DirectSum.Decomposition.inductionOn S.grading with
          | zero => simp
          | add s₁ s₂ h₁ h₂ => simp only [map_add, h₁, h₂]
          | @homogeneous q s =>
            rw [bimTensorLift_pure]
            have hstep : ∀ (idx : P1DiagIdx) (u : AE.A),
                bwdEntry idx ((p1EnvPush φ).toAlgebraHom u * iR.toAlgebraHom s.1) =
                  (tensorPure (regular φ) Ba.rightModule).toLinearMap
                    (Pa.rmodule.smul (op u) (TwistCol.gen Da idx)) s.1 := fun idx u ↦ by
              induction u using Env.induction_pt (p1PinFD R).toDGA with
              | h0 =>
                rw [map_zero, zero_mul, map_zero, MulOpposite.op_zero,
                  show Pa.rmodule.smul (0 : AE.Aᵐᵒᵖ) _ = 0 from Pa.rmodule.zero_smul _, map_zero, LinearMap.zero_apply]
              | hadd u₁ u₂ h₁ h₂ =>
                rw [map_add, add_mul, map_add, MulOpposite.op_add,
                  show Pa.rmodule.smul (_ + _) _ = _ + _ from Pa.rmodule.add_smul _ _ _, map_add, LinearMap.add_apply, h₁, h₂]; rfl
              | hpt m k r a hr ha =>
                have hprod : (p1EnvPush φ).toAlgebraHom (Env.pt (p1PinFD R).toDGA r a) * iR.toAlgebraHom s.1 =
                    GradedTensorProduct.of R (oppAlgebra A).grading S.grading (Env.lo A r ⊗ₜ[R] (φ.toAlgebraHom a * s.1)) := by
                  rw [p1EnvPush, Env.pt_def, DifferentialGradedAlgebra.tensorHomPair_tmul]
                  change (GradedTensorProduct.of R (oppAlgebra A).grading S.grading (Env.lo A r ⊗ₜ[R] φ.toAlgebraHom a)) *
                    GradedTensorProduct.includeRight (oppAlgebra A).grading S.grading s.1 = _
                  rw [GradedTensorProduct.includeRight_apply]
                  have ht := DifferentialGradedAlgebra.tmul_mul (oppAlgebra A) S m k 0 q
                    ⟨Env.lo A r, Env.lo_mem A hr⟩ ⟨φ.toAlgebraHom a, φ.map_grading k a ha⟩
                    ⟨1, SetLike.one_mem_graded _⟩ s
                  rw [mul_zero, Int.negOnePow_zero, one_smul, mul_one] at ht; exact ht
                rw [hprod, hbwdEntry_tmul]
                have hbal := (tensorPure (regular φ) Ba.rightModule).balance (Da.deg idx + m) q k
                  ⟨Pa.rmodule.smul (op (Env.pt (p1PinFD R).toDGA r 1)) (TwistCol.gen Da idx),
                    Pa.smul_mem (Da.deg idx) m _ _ ((TwistCol.basis Da).gen_mem idx)
                      (by have := Env.pt_mem (p1PinFD R).toDGA hr (SetLike.one_mem_graded A.grading); rwa [add_zero] at this)⟩
                  s ⟨a, ha⟩
                change _ = (tensorPure (regular φ) Ba.rightModule).toLinearMap _ (φ.toAlgebraHom a * s.1) at hbal
                rw [← hbal]
                refine congrArg (fun z ↦ (tensorPure (regular φ) Ba.rightModule).toLinearMap z s.1) ?_
                have hpt : (tensorIncludeRightHom (oppAlgebra A) A).toAlgebraHom a = Env.pt (p1PinFD R).toDGA 1 a :=
                  Env.includeRight_eq (p1PinFD R).toDGA a
                change Pa.rmodule.smul (op ((tensorIncludeRightHom (oppAlgebra A) A).toAlgebraHom a))
                    (Pa.rmodule.smul (op (Env.pt (p1PinFD R).toDGA r 1)) (TwistCol.gen Da idx)) = _
                rw [hpt, show Pa.rmodule.smul _ (Pa.rmodule.smul _ _) = Pa.rmodule.smul (_ * _) _ from (Pa.rmodule.mul_smul _ _ _).symm,
                  ← MulOpposite.op_mul, Env.pt_mul_pt_one (p1PinFD R).toDGA r 1 a, one_mul]
            change ∑ idx, bwdEntry idx ((p1EnvPush φ).toAlgebraHom (TwistCol.ent Da x idx) * iR.toAlgebraHom s.1) = _
            simp_rw [hstep]
            rw [← LinearMap.sum_apply, ← map_sum]
            exact congrArg (fun z ↦ (tensorPure (regular φ) Ba.rightModule).toLinearMap z s.1) ((TwistCol.basis Da).expand x)) z)
      (fun z ↦ by
        dsimp only [bwdLin, LinearMap.coe_mk, AddHom.coe_mk]
        rw [map_sum]
        refine TwistCol.ent_ext Ps (funext fun idx ↦ ?_)
        rw [TwistCol.ent_sum, Finset.sum_apply]
        have hstep : ∀ (idx' : P1DiagIdx) (w : AS.A),
            TwistCol.ent Ps (fwd.toFun (bwdEntry idx' w)) idx =
              if idx = idx' then Ps.f idx * w else 0 := fun idx' w ↦ by
          obtain ⟨u, rfl⟩ := (GradedTensorProduct.of R (oppAlgebra A).grading S.grading).surjective w
          let ofu (u : (oppAlgebra A).A ⊗[R] S.A) : AS.A :=
            GradedTensorProduct.of R (oppAlgebra A).grading S.grading u
          refine TensorProduct.inductionOn (motive := fun u ↦
              TwistCol.ent Ps (fwd.toFun (bwdEntry idx' (ofu u))) idx =
                if idx = idx' then Ps.f idx * ofu u else 0) u ?_ ?_
          · intro v s
            obtain ⟨r, rfl⟩ := (Env.lo A).surjective v
            rw [hbwdEntry_tmul, bimTensorLift_pure]
            change (p1EnvPush φ).toAlgebraHom (TwistCol.ent Da (TwistCol.gen Da idx') idx * Env.pt (p1PinFD R).toDGA r 1) * iR.toAlgebraHom s = _
            rw [TwistCol.ent_gen]
            by_cases h : idx = idx'
            · rw [h, Pi.single_eq_same, ite_eq_left rfl, map_mul, mul_assoc]
              congr 1
              rw [p1EnvPush, Env.pt_def, DifferentialGradedAlgebra.tensorHomPair_tmul, map_one]
              change (GradedTensorProduct.of R (oppAlgebra A).grading S.grading (Env.lo A r ⊗ₜ[R] 1)) *
                GradedTensorProduct.includeRight (oppAlgebra A).grading S.grading s = _
              rw [GradedTensorProduct.includeRight_apply]
              exact (GradedTensorProduct.tmul_zero_coe_mul_coe_tmul (oppAlgebra A).grading S.grading (Env.lo A r)
                ⟨1, SetLike.one_mem_graded _⟩ ⟨1, SetLike.one_mem_graded _⟩ s).trans (by rw [mul_one, one_mul])
            · rw [Pi.single_eq_of_ne h, ite_eq_right h, zero_mul, map_zero, zero_mul]
          · intro u₁ u₂ h₁ h₂
            dsimp only [ofu] at h₁ h₂ ⊢
            rw [map_add, map_add, map_add, TwistCol.ent_add, Pi.add_apply, h₁, h₂, mul_add]
            split_ifs <;> simp
        simp_rw [hstep, Finset.sum_ite_eq, Finset.mem_univ, ite_true, TwistCol.f_ent])
      (fun n z hz ↦ Submodule.sum_mem _ fun idx _ ↦ by
        have hmem : ∀ (p : ℤ) (w : AS.A), w ∈ AS.grading p →
            bwdEntry idx w ∈ (tensorObj (regular φ) Ba.rightModule).grading (Da.deg idx + p) := fun p w hw ↦ by
          change w ∈ DifferentialGradedAlgebra.tensorProductGrading (oppAlgebra A) S p at hw
          refine Submodule.span_induction (p := fun w _ ↦ bwdEntry idx w ∈ (tensorObj (regular φ) Ba.rightModule).grading (Da.deg idx + p))
            ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
            (fun w₁ w₂ _ _ h₁ h₂ ↦ by rw [map_add]; exact add_mem h₁ h₂)
            (fun c w _ hw' ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hw') hw
          rintro _ ⟨m, q, v, s, hv, hs, rfl, rfl⟩
          obtain ⟨r, rfl⟩ := (Env.lo A).surjective v
          have hr : r ∈ A.grading m := by
            have := ((opposite R A).mem_grading_iff m (Env.lo A r)).mp hv; rwa [Env.equiv_lo] at this
          rw [hbwdEntry_tmul]
          have hm := (tensorPure (regular φ) Ba.rightModule).map_grading (Da.deg idx + m) q
            ⟨Pa.rmodule.smul (op (Env.pt (p1PinFD R).toDGA r 1)) (TwistCol.gen Da idx),
              Pa.smul_mem (Da.deg idx) m _ _ ((TwistCol.basis Da).gen_mem idx)
                (by have := Env.pt_mem (p1PinFD R).toDGA hr (SetLike.one_mem_graded A.grading); rwa [add_zero] at this)⟩
            ⟨s, hs⟩
          have hd : Da.deg idx + m + q = Da.deg idx + (m + q) := by omega
          exact hd ▸ hm
        have hm := hmem (n - Da.deg idx) (TwistCol.ent Ps z idx) (hz idx)
        have hd : Da.deg idx + (n - Da.deg idx) = n := by ring
        exact hd ▸ hm)
  refine isoOfRightIso A S rightIso fun a z ↦ ?_
  induction a using DirectSum.Decomposition.inductionOn A.grading with
  | zero => simp only [lact, map_zero, LinearMap.zero_apply]
  | add a₁ a₂ h₁ h₂ =>
    simp only [lact, map_add, LinearMap.add_apply] at h₁ h₂ ⊢
    exact congrArg₂ (· + ·) h₁ h₂
  | @homogeneous n a =>
    refine bimTensor_induction (regular φ) Ba.rightModule
      (P := fun z ↦ rightIso.hom.toFun (lact (compTensor Ba (regular φ)) a.1 z) = lact Bs a.1 (rightIso.hom.toFun z))
      (by simp only [lact, map_zero])
      (fun z₁ z₂ h₁ h₂ ↦ by simp only [lact, map_add]; rw [h₁, h₂])
      (fun r z₁ h₁ ↦ by simp only [lact, map_smul]; rw [h₁])
      (fun x s ↦ by
        induction x using DirectSum.Decomposition.inductionOn Pa.grading with
        | zero => simp only [lact, map_zero, LinearMap.zero_apply]
        | add x₁ x₂ h₁ h₂ => simp only [lact, map_add, LinearMap.add_apply]; exact congrArg₂ (· + ·) h₁ h₂
        | @homogeneous p x =>
          induction s using DirectSum.Decomposition.inductionOn S.grading with
          | zero => simp only [lact, map_zero]
          | add s₁ s₂ h₁ h₂ => simp only [lact, map_add]; exact congrArg₂ (· + ·) h₁ h₂
          | @homogeneous q s =>
            change fwd.toFun (lact (compTensor Ba (regular φ)) a.1 ((tensorPure (regular φ) Ba.rightModule).toLinearMap x.1 s.1)) =
              lact Bs a.1 (fwd.toFun ((tensorPure (regular φ) Ba.rightModule).toLinearMap x.1 s.1))
            rw [show lact (compTensor Ba (regular φ)) a.1 ((tensorPure (regular φ) Ba.rightModule).toLinearMap x.1 s.1) =
                (tensorPure (regular φ) Ba.rightModule).toLinearMap (lact Ba a.1 x.1) s.1 from
              compTensor_leftActionTotal_tensorPure Ba (regular φ) a x.1 s.1]
            have hBa : lact Ba a.1 x.1 = ((n * p).negOnePow : ℤ) • Pa.rmodule.smul (op (Env.pt (p1PinFD R).toDGA a.1 1)) x.1 := by
              have h := ofTensorModule_leftAction_apply A A Pa a x
              rw [Units.smul_def] at h
              exact h
            have hBs_mem : fwd.toFun ((tensorPure (regular φ) Ba.rightModule).toLinearMap x.1 s.1) ∈ Ms.grading (p + q) :=
              fwd.map_grading (p + q) _ ((tensorPure (regular φ) Ba.rightModule).map_grading p q x s)
            have hBs : lact Bs a.1 (fwd.toFun ((tensorPure (regular φ) Ba.rightModule).toLinearMap x.1 s.1)) =
                ((n * (p + q)).negOnePow : ℤ) • Ms.rmodule.smul (op (iL.toAlgebraHom (Env.lo A a.1)))
                  (fwd.toFun ((tensorPure (regular φ) Ba.rightModule).toLinearMap x.1 s.1)) := by
              have h := ofTensorModule_leftAction_apply A S Ms a ⟨_, hBs_mem⟩
              rw [Units.smul_def] at h
              exact h
            rw [hBa, map_zsmul, LinearMap.smul_apply, map_zsmul, hBs, bimTensorLift_pure, bimTensorLift_pure]
            refine TwistCol.ent_ext Ps (funext fun idx ↦ ?_)
            change ((n * p).negOnePow : ℤ) • ((p1EnvPush φ).toAlgebraHom
                (TwistCol.ent Da x.1 idx * Env.pt (p1PinFD R).toDGA a.1 1) * iR.toAlgebraHom s.1) =
              ((n * (p + q)).negOnePow : ℤ) • (((p1EnvPush φ).toAlgebraHom (TwistCol.ent Da x.1 idx) * iR.toAlgebraHom s.1) *
                iL.toAlgebraHom (Env.lo A a.1))
            rw [map_mul, mul_assoc, mul_assoc]
            have hcomm : iR.toAlgebraHom s.1 * iL.toAlgebraHom (Env.lo A a.1) =
                ((n * q).negOnePow : ℤ) • (iL.toAlgebraHom (Env.lo A a.1) * iR.toAlgebraHom s.1) := by
              have hc := anticommutesAlong_tensorIncl (oppAlgebra A) S n q ⟨Env.lo A a.1, Env.lo_mem A a.2⟩ s
              rw [mul_comm q n] at hc
              change iL.toAlgebraHom (Env.lo A a.1) * iR.toAlgebraHom s.1 =
                ((n * q).negOnePow : ℤ) • (iR.toAlgebraHom s.1 * iL.toAlgebraHom (Env.lo A a.1)) at hc
              rw [hc, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_zsmul]
            have hpushL : (p1EnvPush φ).toAlgebraHom (Env.pt (p1PinFD R).toDGA a.1 1) =
                iL.toAlgebraHom (Env.lo A a.1) := by
              rw [p1EnvPush, Env.pt_def, DifferentialGradedAlgebra.tensorHomPair_tmul, map_one]; rfl
            rw [hcomm, hpushL, mul_smul_comm, smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
            congr 1; exact congrArg Units.val (IntegralARC.Kernel.negOnePow_eq_of_even_sub ⟨-(n * q), by ring⟩)) z

/-- Core criterion: given a homological epimorphism `φ : p1Alg R true → S`, a `P1IdBimMap` into
`TwistEnd.bimodule compData (compHom.comp φ)`, and quasi-isomorphism at each of the 8 vertices,
`rHomD (TwistEnd.bimodule compData compHom) ≅ 𝟭 (derivedCategory' S)`. -/
theorem p1Comp_rHom_iso_id_of_vertexQI {S : DifferentialGradedAlgebra.{0, 0} R}
    (φ : (p1Alg R true).Hom S) (hφ : IsHomologicalEpi φ)
    {γ : Type} [Fintype γ] [DecidableEq γ]
    (compData : TwistCol.Data S γ) (compHom : S.Hom (TwistEnd.dga compData))
    (vert : γ → Fin 8)
    (hρ : ∀ k j i, TwistEnd.val compData ((compHom.comp φ).toAlgebraHom (eP1 (withPin := true) R k)) j i =
      if j = i ∧ vert j = k then compData.f j else 0)
    (B : P1IdBimMap φ compData (compHom.comp φ) vert)
    (hqi : ∀ v : Fin 8, IsIso ((toD' S).map (TwistCol.map (B.vertexMapData hρ v)))) :
    Nonempty (rHomD (TwistEnd.bimodule compData compHom) ≅ 𝟭 (derivedCategory' S)) := by
  let A := p1Alg R true
  let Da := p1DiagResData R
  let Pa := p1DiagRes R
  let Ps := TwistCol.push (p1EnvPush φ) Da
  let Ms := TwistCol.module Ps
  let Ba := ofTensorModule A A Pa
  let Bs := ofTensorModule A S Ms
  let iR := tensorIncludeRightHom (oppAlgebra A) S
  let compMod := TwistEnd.bimodule compData (compHom.comp φ)
  -- Step 1: `augR : Bs.rightModule ⟶ regularModule S` is a QI via `p1DiagResAug R`
  let eBim : compTensor Ba (regular φ) ≅ Bs := p1DiagResPushBimIso φ
  let eRegA : (ofTensorModule A A (regΔ (p1PinFD R).toDGA)).rightModule ≅ regularModule A :=
    rightIsoOfBimodIso (bimRoundTrip (regular A.idHom))
  let augA : Ba.rightModule ⟶ regularModule A :=
    (restrictScalarsFunctor (tensorIncludeRightHom (oppAlgebra A) A)).map (p1DiagResAug R) ≫ eRegA.hom
  have haugA_qi : IsIso ((toD' A).map augA) := by
    haveI : IsIso ((toD' (Env.E (p1PinFD R).toDGA)).map (p1DiagResAug R)) :=
      (isIso_q_map_toHomotopyCategory_map_iff _ _).mpr (p1DiagResAug_quasiIso R)
    haveI : IsIso ((toD' A).map ((restrictScalarsFunctor (tensorIncludeRightHom (oppAlgebra A) A)).map (p1DiagResAug R))) :=
      isIso_restrict_right_of_toD (p1DiagResAug R) inferInstance
    rw [CategoryTheory.Functor.map_comp]; infer_instance
  have hBa_kP : kProj A Ba.rightModule := by
    let E := (p1PinFD R).oppFD
    have hE : kProj A (restrictScalars (inclRightDGA E.toDGA A) (regularModule (tensorProduct E.toDGA A))) := by
      let e := (restrictExtIso (baseHom E.toDGA) (regularModule E.toDGA) (regularModule A)).symm ≪≫
        (restrictScalarsFunctor (inclRightDGA E.toDGA A)).mapIso (dgExtModule_regular_iso E.toDGA A)
      exact (acyclic' A).leftOrthogonal.prop_of_iso ((toHomotopyCategory A).mapIso e)
        (kProj_extG (kProj_ground_of_fd E) (leftOrthogonal_acyclic_toHomotopyCategory_regularModule A))
    exact kProj_restrict (inclRightDGA E.toDGA A) hE (p1DiagRes_hasFiniteVertexCell R).leftOrthogonal_acyclic
  have haugA_kIso : IsIso ((toHomotopyCategory A).map augA) := by
    have h1 := bijective_q_map_of_leftOrthogonal hBa_kP ((toHomotopyCategory A).obj Ba.rightModule)
    have h2 := bijective_q_map_of_leftOrthogonal
      (leftOrthogonal_acyclic_toHomotopyCategory_regularModule (A := A)) ((toHomotopyCategory A).obj Ba.rightModule)
    have h3 := bijective_q_map_of_leftOrthogonal
      (leftOrthogonal_acyclic_toHomotopyCategory_regularModule (A := A)) ((toHomotopyCategory A).obj (regularModule A))
    obtain ⟨g, hg⟩ := h2.2 (inv ((toD' A).map augA))
    refine ⟨⟨g, h1.1 ?_, h3.1 ?_⟩⟩
    · rw [CategoryTheory.Functor.map_comp, hg, CategoryTheory.Functor.map_id]
      exact IsIso.hom_inv_id ((toD' A).map augA)
    · rw [CategoryTheory.Functor.map_comp, hg, CategoryTheory.Functor.map_id]
      exact IsIso.inv_hom_id ((toD' A).map augA)
  let augR : Bs.rightModule ⟶ regularModule S :=
    (rightIsoOfBimodIso eBim).inv ≫
      tensorModuleHom A S (regular φ) augA ≫
      (tensorRegularIso (regular φ)).val.hom
  have haugR_qi : IsIso ((toD' S).map augR) := by
    have ht_kIso : IsIso ((toHomotopyCategory S).map (tensorModuleHom A S (regular φ) augA)) := by
      have hnat := ((tensorCompFunctor_quotient (regular φ)).hom.naturality augA)
      have : IsIso ((tensorHomotopyFunctor (regular φ)).map ((toHomotopyCategory A).map augA)) := inferInstance
      let eIso := asIso ((tensorCompFunctor_quotient (regular φ)).hom.app _) ≪≫
        asIso ((tensorHomotopyFunctor (regular φ)).map ((toHomotopyCategory A).map augA)) ≪≫
        asIso ((tensorCompFunctor_quotient (regular φ)).inv.app _)
      have heq : (toHomotopyCategory S).map (tensorModuleHom A S (regular φ) augA) = eIso.hom := by
        dsimp only [eIso, Iso.trans_hom, asIso_hom]
        have hnat' : (regular φ).tensorCompFunctor_quotient.hom.app Ba.rightModule ≫
            (regular φ).tensorHomotopyFunctor.map ((toHomotopyCategory A).map augA) =
            (toHomotopyCategory S).map (tensorModuleHom A S (regular φ) augA) ≫
            (regular φ).tensorCompFunctor_quotient.hom.app (regularModule A) := hnat.symm
        rw [← Category.assoc, hnat', Category.assoc, Iso.hom_inv_id_app]
        exact (Category.comp_id _).symm
      rw [heq]; infer_instance
    haveI : IsIso ((toD' S).map (tensorModuleHom A S (regular φ) augA)) :=
      (quasiIsomorphisms' S).Q.map_isIso _
    simp only [augR, CategoryTheory.Functor.map_comp]; infer_instance
  -- Step 2: `ι : regularModule S ⟶ Bs.rightModule` sending `s ↦ ∑ v, op (1 ⊗ φ(e_v) s) • gen (.inl v)`
  let ι : regularModule S ⟶ Bs.rightModule :=
    { toFun :=
        { toFun := fun s ↦ ∑ v : Fin 8,
            Ms.rmodule.smul (op (iR.toAlgebraHom (φ.toAlgebraHom (eP1 (withPin := true) R v) * s)))
              (TwistCol.gen Ps (.inl v))
          map_add' := fun s₁ s₂ ↦ by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun v _ ↦ by
              rw [mul_add, map_add, MulOpposite.op_add]; exact Ms.rmodule.add_smul _ _ _
          map_smul' := fun c s ↦ by
            rw [RingHom.id_apply, Finset.smul_sum]
            exact Finset.sum_congr rfl fun v _ ↦ by
              rw [mul_smul_comm, map_smul, MulOpposite.op_smul]; exact Ms.isScalarTower.smul_assoc _ _ _ }
      map_smul := fun s s' ↦ by
        letI := Ms.rmodule
        change ∑ v : Fin 8, op (iR.toAlgebraHom (φ.toAlgebraHom (eP1 (withPin := true) R v) * (s * s'))) • TwistCol.gen Ps (.inl v) =
          op (iR.toAlgebraHom s') • ∑ v : Fin 8, op (iR.toAlgebraHom (φ.toAlgebraHom (eP1 (withPin := true) R v) * s)) • TwistCol.gen Ps (.inl v)
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun v _ ↦ by rw [← mul_assoc, map_mul, MulOpposite.op_mul, mul_smul]
      map_grading := fun p s hs ↦ by
        change ∑ v : Fin 8, Ms.rmodule.smul (op (iR.toAlgebraHom (φ.toAlgebraHom (eP1 (withPin := true) R v) * s)))
          (TwistCol.gen Ps (.inl v)) ∈ Ms.grading p
        refine Submodule.sum_mem _ fun v _ ↦ ?_
        have hm := SetLike.mul_mem_graded (φ.map_grading 0 _ (eP1_mem R v)) hs
        rw [zero_add] at hm
        have h := Ms.smul_mem 0 p (TwistCol.gen Ps (.inl v)) (iR.toAlgebraHom (φ.toAlgebraHom (eP1 (withPin := true) R v) * s))
          ((TwistCol.basis Ps).gen_mem (.inl v)) (iR.map_grading p _ hm)
        rwa [zero_add] at h
      map_d := LinearMap.ext fun s ↦ by
        induction s using DirectSum.Decomposition.inductionOn S.grading with
        | zero =>
          change ∑ v : Fin 8, Ms.rmodule.smul (op (iR.toAlgebraHom (φ.toAlgebraHom (eP1 (withPin := true) R v) * S.d 0))) (TwistCol.gen Ps (.inl v)) =
            Ms.d (∑ v : Fin 8, Ms.rmodule.smul (op (iR.toAlgebraHom (φ.toAlgebraHom (eP1 (withPin := true) R v) * 0))) (TwistCol.gen Ps (.inl v)))
          simp only [map_zero, mul_zero, MulOpposite.op_zero]
          simp only [show ∀ v, Ms.rmodule.smul (0 : (tensorAlgebra A S).Aᵐᵒᵖ) (TwistCol.gen Ps (.inl v)) = 0 from fun _ ↦ Ms.rmodule.zero_smul _,
            Finset.sum_const_zero, map_zero]
        | add s₁ s₂ h₁ h₂ =>
          letI := Ms.rmodule
          have hadd : ∀ u₁ u₂ : S.A, ∑ v : Fin 8, op (iR.toAlgebraHom (φ.toAlgebraHom (eP1 (withPin := true) R v) * (u₁ + u₂))) • TwistCol.gen Ps (.inl v) =
              (∑ v : Fin 8, op (iR.toAlgebraHom (φ.toAlgebraHom (eP1 (withPin := true) R v) * u₁)) • TwistCol.gen Ps (.inl v)) +
                ∑ v : Fin 8, op (iR.toAlgebraHom (φ.toAlgebraHom (eP1 (withPin := true) R v) * u₂)) • TwistCol.gen Ps (.inl v) := fun u₁ u₂ ↦ by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun v _ ↦ by rw [mul_add, map_add, MulOpposite.op_add, add_smul]
          change ∑ v, op (iR.toAlgebraHom (_ * S.d (s₁ + s₂))) • TwistCol.gen Ps (.inl v) =
            Ms.d (∑ v, op (iR.toAlgebraHom (_ * (s₁ + s₂))) • TwistCol.gen Ps (.inl v))
          have e1 : ∑ v, op (iR.toAlgebraHom (_ * S.d s₁)) • TwistCol.gen Ps (.inl v) =
            Ms.d (∑ v, op (iR.toAlgebraHom (_ * s₁)) • TwistCol.gen Ps (.inl v)) := h₁
          have e2 : ∑ v, op (iR.toAlgebraHom (_ * S.d s₂)) • TwistCol.gen Ps (.inl v) =
            Ms.d (∑ v, op (iR.toAlgebraHom (_ * s₂)) • TwistCol.gen Ps (.inl v)) := h₂
          rw [map_add, hadd, hadd, map_add, e1, e2]
        | @homogeneous p s =>
          letI := Ms.rmodule
          change ∑ v : Fin 8, op (iR.toAlgebraHom (φ.toAlgebraHom (eP1 (withPin := true) R v) * S.d s.1)) • TwistCol.gen Ps (.inl v) =
            Ms.d (∑ v : Fin 8, op (iR.toAlgebraHom (φ.toAlgebraHom (eP1 (withPin := true) R v) * s.1)) • TwistCol.gen Ps (.inl v))
          rw [map_sum]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          have hmem : φ.toAlgebraHom (eP1 (withPin := true) R v) * s.1 ∈ S.grading p := by
            have := SetLike.mul_mem_graded (φ.map_grading 0 _ (eP1_mem R v)) s.2; rwa [zero_add] at this
          have hdg : Ms.d (TwistCol.gen Ps (.inl v)) = 0 := by
            rw [TwistCol.d_gen]
            exact Finset.sum_eq_zero fun t _ ↦ by
              change op ((p1EnvPush φ).toAlgebraHom ((p1DiagResData R).δ t (.inl v))) • TwistCol.gen Ps t = 0
              rw [p1DiagResData_delta_vert, map_zero, MulOpposite.op_zero, zero_smul]
          have hde : S.d (φ.toAlgebraHom (eP1 (withPin := true) R v)) = 0 :=
            (φ.map_d _).symm.trans (by rw [show (p1Alg R true).d _ = dP1 R _ from rfl, eP1_d, map_zero])
          have hleib := Ms.leibniz 0 p (TwistCol.gen Ps (.inl v)) (iR.toAlgebraHom (φ.toAlgebraHom (eP1 (withPin := true) R v) * s.1))
            ((TwistCol.basis Ps).gen_mem (.inl v)) (iR.map_grading p _ hmem)
          rw [hleib, hdg, smul_zero, zero_add, Int.negOnePow_zero, Units.val_one, one_zsmul, ← iR.map_d,
            DGA.leibniz_left S (φ.map_grading 0 _ (eP1_mem R v)) s.1, hde, zero_mul, zero_add,
            Int.negOnePow_zero, Units.val_one, one_zsmul] }
  have hι_sec : ι ≫ augR = 𝟙 (regularModule S) := by
    refine DifferentialGradedModule.Hom.ext (LinearMap.ext fun s ↦ ?_)
    have hgen : ∀ v : Fin 8, (rightIsoOfBimodIso eBim).inv.toFun
        (Ms.rmodule.smul (op (iR.toAlgebraHom (φ.toAlgebraHom (eP1 (withPin := true) R v) * s)))
          (TwistCol.gen Ps (.inl v))) =
        (tensorPure (regular φ) Ba.rightModule).toLinearMap (TwistCol.gen Da (.inl v))
          (φ.toAlgebraHom (eP1 (withPin := true) R v) * s) := fun v ↦ by
      apply (rightIsoOfBimodIso eBim).hom.toFun |> fun f ↦
        Function.LeftInverse.injective (g := (rightIsoOfBimodIso eBim).inv.toFun)
          (fun y ↦ LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun (rightIsoOfBimodIso eBim).hom_inv_id) y)
      have hih : (rightIsoOfBimodIso eBim).hom.toFun ((rightIsoOfBimodIso eBim).inv.toFun
          (Ms.rmodule.smul (op (iR.toAlgebraHom (φ.toAlgebraHom (eP1 (withPin := true) R v) * s)))
            (TwistCol.gen Ps (.inl v)))) =
          Ms.rmodule.smul (op (iR.toAlgebraHom (φ.toAlgebraHom (eP1 (withPin := true) R v) * s)))
            (TwistCol.gen Ps (.inl v)) :=
        LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun (rightIsoOfBimodIso eBim).inv_hom_id) _
      refine hih.trans ?_
      change _ = (bimTensorLift (regular φ) Ba.rightModule Bs.rightModule _).toFun _
      rw [bimTensorLift_pure]
      refine TwistCol.ent_ext Ps (funext fun idx ↦ ?_)
      change TwistCol.ent Ps (TwistCol.gen Ps (.inl v)) idx * iR.toAlgebraHom (φ.toAlgebraHom (eP1 (withPin := true) R v) * s) =
        (p1EnvPush φ).toAlgebraHom (TwistCol.ent Da (TwistCol.gen Da (.inl v)) idx) * iR.toAlgebraHom (φ.toAlgebraHom (eP1 (withPin := true) R v) * s)
      rw [TwistCol.ent_gen Ps, TwistCol.ent_gen Da]
      by_cases h : idx = .inl v
      · subst h; rw [Pi.single_eq_same, Pi.single_eq_same]; rfl
      · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, zero_mul, map_zero, zero_mul]
    change (tensorRegularIso (regular φ)).val.hom.toFun ((tensorModuleHom A S (regular φ) augA).toFun
      ((rightIsoOfBimodIso eBim).inv.toFun (∑ v : Fin 8, _))) = s
    rw [map_sum, map_sum, map_sum]
    simp_rw [hgen]
    have hterm : ∀ v : Fin 8, (tensorRegularIso (regular φ)).val.hom.toFun
        ((tensorModuleHom A S (regular φ) augA).toFun
          ((tensorPure (regular φ) Ba.rightModule).toLinearMap (TwistCol.gen Da (.inl v))
            (φ.toAlgebraHom (eP1 (withPin := true) R v) * s))) =
        φ.toAlgebraHom (eP1 (withPin := true) R v) * s := fun v ↦ by
      rw [show (tensorModuleHom A S (regular φ) augA).toFun ((tensorPure (regular φ) Ba.rightModule).toLinearMap _ _) =
        (tensorPure (regular φ) (regularModule A)).toLinearMap (augA.toFun (TwistCol.gen Da (.inl v))) _ from
        tensorModuleHom_pure A S (regular φ) augA _ _,
        (tensorRegularIso (regular φ)).property]
      have haug_v : augA.toFun (TwistCol.gen Da (.inl v)) = eP1 (withPin := true) R v := by
        change (regToTensorEquiv A) ((regToTensorEquiv A).symm (∑ w : Fin 8,
          envMult (p1PinFD R).toDGA (TwistCol.ent Da (TwistCol.gen Da (.inl v)) (.inl w)))) = _
        rw [LinearEquiv.apply_symm_apply]
        simp_rw [TwistCol.ent_gen]
        rw [Finset.sum_eq_single v (fun w _ hw ↦ by
              rw [Pi.single_eq_of_ne (fun h ↦ hw (Sum.inl.inj h)), map_zero]) (by simp),
          Pi.single_eq_same]
        change envMult (p1PinFD R).toDGA (Env.pt (p1PinFD R).toDGA (eP1 (withPin := true) R v) (eP1 (withPin := true) R v)) = _
        simp only [envMult, liftE_pt]
        exact eP1_idem R v
      rw [haug_v]
      have hlr := lact_regular (φ := φ) ⟨eP1 (withPin := true) R v, eP1_mem R v⟩ (φ.toAlgebraHom (eP1 (withPin := true) R v) * s)
      rw [hlr, ← mul_assoc, ← map_mul, eP1_idem]
    change ∑ v : Fin 8, _ = (s : S.A)
    simp_rw [hterm]
    rw [← Finset.sum_mul, ← map_sum, sum_eP1_eq_one, map_one, one_mul]
  have hι_qi : IsIso ((toD' S).map ι) := by
    have hcomp : (toD' S).map ι ≫ (toD' S).map augR = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp, hι_sec, CategoryTheory.Functor.map_id]
    have hinv : (toD' S).map ι = inv ((toD' S).map augR) :=
      (cancel_mono ((toD' S).map augR)).1 (hcomp.trans (IsIso.inv_hom_id _).symm)
    rw [hinv]; infer_instance
  -- Step 3: `F := p1IdBimMapToModHom ...` has `ι ≫ F_right` a QI (sum of the 8 vertex QIs)
  let F : Ms ⟶ toTensorModule A S compMod := p1IdBimMapToModHom φ compData (compHom.comp φ) vert B hρ
  let eCompR : (restrictScalarsFunctor iR).obj (toTensorModule A S compMod) ≅ TwistCol.module compData :=
    { hom :=
        { toFun := LinearMap.id
          map_smul := fun x s ↦ tensorActionApply_includeRight A S compMod s x
          map_grading := fun _ _ h ↦ h
          map_d := rfl }
      inv :=
        { toFun := LinearMap.id
          map_smul := fun x s ↦ (tensorActionApply_includeRight A S compMod s x).symm
          map_grading := fun _ _ h ↦ h
          map_d := rfl }
      hom_inv_id := rfl
      inv_hom_id := rfl }
  let FR : Bs.rightModule ⟶ TwistCol.module compData :=
    (restrictScalarsFunctor iR).map F ≫ eCompR.hom
  have hcomp_qi : IsIso ((toD' S).map (ι ≫ FR)) := by
    refine (isIso_q_map_toHomotopyCategory_map_iff S (ι ≫ FR)).mpr
      (DifferentialGradedModule.quasiIso_of_isQuasiIsomorphism (ι ≫ FR) fun n ↦ ?_)
    have hv_qi : ∀ v : Fin 8, DifferentialGradedModule.IsQuasiIsomorphism (TwistCol.map (B.vertexMapData hρ v)) :=
      fun v ↦ DifferentialGradedModule.isQuasiIsomorphism_of_quasiIso _
        ((isIso_q_map_toHomotopyCategory_map_iff S _).mp (hqi v))
    have hιFR_apply : ∀ (s : S.A) (g : γ),
        TwistCol.ent compData ((ι ≫ FR).toFun s) g =
          TwistCol.ent compData (B.ηVert (vert g)) g * (φ.toAlgebraHom (eP1 (withPin := true) R (vert g)) * s) := fun s g ↦ by
      let ev (v : Fin 8) := φ.toAlgebraHom (eP1 (withPin := true) R v)
      change TwistCol.ent compData (F.toFun (∑ v : Fin 8,
        Ms.rmodule.smul (op (iR.toAlgebraHom (ev v * s))) (TwistCol.gen Ps (.inl v)))) g = _
      rw [map_sum, TwistCol.ent_sum, Finset.sum_apply]
      have hterm : ∀ v : Fin 8, TwistCol.ent compData (F.toFun (Ms.rmodule.smul (op (iR.toAlgebraHom (ev v * s)))
          (TwistCol.gen Ps (.inl v)))) g =
          if vert g = v then TwistCol.ent compData (B.ηVert v) g * (ev v * s) else 0 := fun v ↦ by
        have hFsmul : F.toFun (Ms.rmodule.smul (op (iR.toAlgebraHom (ev v * s))) (TwistCol.gen Ps (.inl v))) =
            (toTensorModule A S compMod).rmodule.smul (op (iR.toAlgebraHom (ev v * s))) (F.toFun (TwistCol.gen Ps (.inl v))) :=
          F.map_smul (TwistCol.gen Ps (.inl v)) (iR.toAlgebraHom (ev v * s))
        rw [hFsmul]
        change TwistCol.ent compData ((toTensorModule A S compMod).rmodule.smul
          (op (iR.toAlgebraHom (ev v * s))) (F.toFun (TwistCol.gen Ps (.inl v)))) g = _
        have hactR : (toTensorModule A S compMod).rmodule.smul
            (op (iR.toAlgebraHom (ev v * s))) (F.toFun (TwistCol.gen Ps (.inl v))) =
            (TwistCol.module compData).rmodule.smul (op (ev v * s)) (F.toFun (TwistCol.gen Ps (.inl v))) :=
          tensorActionApply_includeRight A S compMod (ev v * s) (F.toFun (TwistCol.gen Ps (.inl v)))
        rw [hactR]
        change TwistCol.ent compData (F.toFun (TwistCol.gen Ps (.inl v))) g * (ev v * s) = _
        have hFgen : F.toFun (TwistCol.gen Ps (.inl v)) = B.ηVert v := by
          change ∑ t : P1DiagIdx, (toTensorModule A S compMod).rmodule.smul
            (op (TwistCol.ent Ps (TwistCol.gen Ps (.inl v)) t)) _ = B.ηVert v
          simp_rw [TwistCol.ent_gen]
          rw [Finset.sum_eq_single (.inl v) (fun t _ ht ↦ by
                rw [Pi.single_eq_of_ne ht, MulOpposite.op_zero]
                exact (toTensorModule A S compMod).rmodule.zero_smul _) (by simp),
            Pi.single_eq_same]
          change p1EnvAct φ compData (compHom.comp φ) ((p1DiagResData R).f (.inl v)) (B.ηVert v) = B.ηVert v
          rw [p1DiagResData_f, p1DiagLeftV, p1DiagRightV]
          change p1EnvAct φ compData (compHom.comp φ) (Env.pt (p1PinFD R).toDGA (eP1 (withPin := true) R v) (eP1 (withPin := true) R v)) (B.ηVert v) = B.ηVert v
          rw [p1EnvAct_pt φ compData (compHom.comp φ) (eP1_mem R v) (eP1_mem R v) (B.ηVert_mem v),
            zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul]
          have hl : TwistEnd.mulVec compData ((compHom.comp φ).toAlgebraHom (eP1 (withPin := true) R v)) (B.ηVert v) = B.ηVert v :=
            TwistCol.ent_ext compData (funext fun l ↦ by
              change ∑ m, TwistEnd.val compData _ l m * TwistCol.ent compData (B.ηVert v) m = _
              rw [Finset.sum_eq_single l (fun m _ hm ↦ by rw [hρ, ite_eq_right (fun h ↦ hm h.1.symm), zero_mul]) (by simp), hρ]
              by_cases hv : vert l = v
              · rw [ite_eq_left ⟨rfl, hv⟩, TwistCol.f_ent]
              · rw [ite_eq_right (fun h ↦ hv h.2), zero_mul, B.ηVert_left v l hv])
          rw [hl]; exact B.ηVert_right v
        rw [hFgen]
        by_cases hv : vert g = v
        · rw [ite_eq_left hv]
        · rw [ite_eq_right hv, B.ηVert_left v g hv, zero_mul]
      simp_rw [hterm, Finset.sum_ite_eq, Finset.mem_univ, ite_true]; rfl
    have hde : ∀ v : Fin 8, S.d (φ.toAlgebraHom (eP1 (withPin := true) R v)) = 0 := fun v ↦
      (φ.map_d _).symm.trans (by rw [show (p1Alg R true).d _ = dP1 R _ from rfl, eP1_d, map_zero])
    constructor
    · intro y hy hdy
      have hpiece : ∀ v : Fin 8, ∃ xv ∈ S.grading n, ∃ zv : (TwistCol.module (p1VertexSubData compData (compHom.comp φ) vert hρ v)).M,
          zv ∈ (TwistCol.module (p1VertexSubData compData (compHom.comp φ) vert hρ v)).grading (n - 1) ∧
          S.d xv = 0 ∧ φ.toAlgebraHom (eP1 (withPin := true) R v) * xv = xv ∧
          ∀ g : { g : γ // vert g = v },
            TwistCol.ent compData y g.1 - TwistCol.ent compData (B.ηVert v) g.1 * xv =
              TwistCol.ent (p1VertexSubData compData (compHom.comp φ) vert hρ v) ((TwistCol.module _).d zv) g := fun v ↦ by
        let Ts := p1VertexSubData compData (compHom.comp φ) vert hρ v
        let yv : (TwistCol.module Ts).M := (⟨fun g ↦ TwistCol.ent compData y g.1, fun g ↦ TwistCol.f_ent compData y g.1⟩ : TwistCol.sub Ts)
        have hyv_d : (TwistCol.module Ts).d yv = 0 := TwistCol.ent_ext Ts (funext fun g ↦ by
          rw [TwistCol.ent_d]
          have h := congrArg (fun z ↦ TwistCol.ent compData z g.1) hdy
          rw [TwistCol.ent_d] at h
          have hsub := (sum_subtype_of_zero (fun l : γ ↦ vert l = v)
            (fun l ↦ compData.δ g.1 l * TwistCol.ent compData y l)
            fun l hl ↦ by
              rw [p1Diag_delta_eq_zero_of_ne_vert compData (compHom.comp φ) vert hρ (fun heq ↦ hl (heq.symm.trans g.2)), zero_mul]).symm
          exact (congrArg (· + _) hsub).trans h)
        obtain ⟨xs, hxs_mem, hxs_d, zs, hzs_mem, hzs_eq⟩ := (hv_qi v n).1 yv (fun g ↦ hy g.1) hyv_d
        refine ⟨TwistCol.ent _ xs (), by
            have h := hxs_mem (); change _ ∈ S.grading (n - 0) at h; rwa [sub_zero] at h,
          zs, hzs_mem, ?_, TwistCol.f_ent _ xs (), ?_⟩
        · have h := congrArg (fun z ↦ TwistCol.ent _ z ()) hxs_d
          rw [TwistCol.ent_d, Finset.sum_eq_zero (fun _ _ ↦ zero_mul _), zero_add] at h
          change (1 : ℤ) • S.d (TwistCol.ent _ xs ()) = 0 at h
          rwa [one_zsmul] at h
        · intro g
          have h := (congrArg (fun z ↦ TwistCol.ent Ts z g) hzs_eq).symm
          refine (congrArg (TwistCol.ent compData y g.1 - ·) ?_).trans h
          change _ = TwistCol.ent Ts ((TwistCol.map (B.vertexMapData hρ v)).toFun xs) g
          rw [TwistCol.ent_map, Fintype.sum_unique]; rfl
      choose xv hxv_mem zv hzv_mem hxv_d hxv_cut hxv_eq using hpiece
      refine ⟨∑ v : Fin 8, xv v, Submodule.sum_mem _ fun v _ ↦ hxv_mem v,
        by rw [show (regularModule S).d _ = S.d _ from rfl, map_sum]; exact Finset.sum_eq_zero fun v _ ↦ hxv_d v,
        (⟨fun g ↦ TwistCol.ent _ (zv (vert g)) ⟨g, rfl⟩,
          fun g ↦ TwistCol.f_ent (p1VertexSubData compData (compHom.comp φ) vert hρ (vert g)) (zv (vert g)) ⟨g, rfl⟩⟩ : TwistCol.sub compData),
        fun g ↦ hzv_mem (vert g) ⟨g, rfl⟩, TwistCol.ent_ext compData (funext fun g ↦ ?_)⟩
      change TwistCol.ent compData ((TwistCol.module compData).d _) g =
        TwistCol.ent compData y g - TwistCol.ent compData ((ι ≫ FR).toFun (∑ v, xv v)) g
      rw [hιFR_apply, Finset.mul_sum, Finset.sum_eq_single (vert g) (fun w _ hw ↦ by
            rw [← hxv_cut w, ← mul_assoc, ← map_mul, eP1_mul_of_ne R (Ne.symm hw), map_zero, zero_mul]) (by simp),
        hxv_cut (vert g), hxv_eq (vert g) ⟨g, rfl⟩, TwistCol.ent_d, TwistCol.ent_d]
      congr 1
      refine (sum_subtype_of_zero (fun l : γ ↦ vert l = vert g) _ fun l hl ↦ by
        rw [p1Diag_delta_eq_zero_of_ne_vert compData (compHom.comp φ) vert hρ (Ne.symm hl), zero_mul]).trans ?_
      exact Finset.sum_congr rfl fun l _ ↦ by
        rcases l with ⟨l, hl⟩
        have hzv_eq : ∀ (k₁ k₂ : Fin 8) (hk : k₁ = k₂) (h1 : vert l = k₁) (h2 : vert l = k₂),
            TwistCol.ent _ (zv k₁) ⟨l, h1⟩ = TwistCol.ent _ (zv k₂) ⟨l, h2⟩ := by
          rintro k _ rfl _ _; rfl
        exact congrArg (compData.δ g l * ·) (hzv_eq (vert l) (vert g) hl rfl hl)
    · rintro x hx hdx ⟨z, hz_mem, hz_eq⟩
      have hpiece : ∀ v : Fin 8, ∃ yv ∈ S.grading (n - 1),
          S.d yv = φ.toAlgebraHom (eP1 (withPin := true) R v) * x := fun v ↦ by
        let Tev := idemLeftData (φ.toAlgebraHom (eP1 (withPin := true) R v))
          (φ.map_grading 0 _ (eP1_mem R v)) (by rw [← map_mul, eP1_idem]) (hde v)
        let Ts := p1VertexSubData compData (compHom.comp φ) vert hρ v
        let xv : (TwistCol.module Tev).M := (⟨fun _ ↦ φ.toAlgebraHom (eP1 (withPin := true) R v) * x, fun _ ↦ by
          rw [← mul_assoc]; exact congrArg (· * (x : S.A)) (by
            change φ.toAlgebraHom (eP1 (withPin := true) R v) * φ.toAlgebraHom (eP1 (withPin := true) R v) = _
            rw [← map_mul, eP1_idem])⟩ : TwistCol.sub Tev)
        let zv : (TwistCol.module Ts).M := (⟨fun g ↦ TwistCol.ent compData z g.1, fun g ↦ TwistCol.f_ent compData z g.1⟩ : TwistCol.sub Ts)
        obtain ⟨yv, hyv_mem, hyv_d⟩ := (hv_qi v n).2 xv
          (fun _ ↦ by change _ ∈ S.grading (n - 0); rw [sub_zero]; have := SetLike.mul_mem_graded (φ.map_grading 0 _ (eP1_mem R v)) hx; rwa [zero_add] at this)
          (TwistCol.ent_ext Tev (funext fun () ↦ by
            rw [TwistCol.ent_d, Finset.sum_eq_zero (fun _ _ ↦ zero_mul _), zero_add]
            change TwistCol.sgn Tev () • S.d (_ * x) = 0
            rw [DGA.leibniz_left S (φ.map_grading 0 _ (eP1_mem R v)) x, hde v, zero_mul, zero_add,
              show S.d x = 0 from hdx, mul_zero, smul_zero, smul_zero]))
          ⟨zv, fun g ↦ hz_mem g.1, TwistCol.ent_ext Ts (funext fun g ↦ by
            rw [TwistCol.ent_map, Fintype.sum_unique]
            have h := congrArg (fun u ↦ TwistCol.ent compData u g.1) hz_eq
            rw [hιFR_apply] at h
            rw [g.2] at h
            refine Eq.trans ?_ h
            rw [TwistCol.ent_d, TwistCol.ent_d]
            congr 1
            exact (sum_subtype_of_zero (fun l : γ ↦ vert l = v)
              (fun l ↦ compData.δ g.1 l * TwistCol.ent compData z l) fun l hl ↦ by
              rw [p1Diag_delta_eq_zero_of_ne_vert compData (compHom.comp φ) vert hρ (fun heq ↦ hl (heq.symm.trans g.2)), zero_mul]).symm)⟩
        refine ⟨TwistCol.ent Tev yv (), by
          have h := hyv_mem (); change _ ∈ S.grading (n - 1 - 0) at h; rwa [sub_zero] at h, ?_⟩
        have h := congrArg (fun u ↦ TwistCol.ent Tev u ()) hyv_d
        rw [TwistCol.ent_d, Finset.sum_eq_zero (fun _ _ ↦ zero_mul _), zero_add] at h
        change (1 : ℤ) • S.d (TwistCol.ent Tev yv ()) = φ.toAlgebraHom (eP1 (withPin := true) R v) * (x : S.A) at h
        rwa [one_zsmul] at h
      choose yv hyv_mem hyv_d using hpiece
      refine ⟨∑ v : Fin 8, yv v, Submodule.sum_mem _ fun v _ ↦ hyv_mem v, ?_⟩
      change S.d (∑ v : Fin 8, yv v) = x
      rw [map_sum]
      simp_rw [hyv_d]
      rw [← Finset.sum_mul, ← map_sum, sum_eP1_eq_one, map_one, one_mul]
  have hFR_qi : IsIso ((toD' S).map FR) := by
    rw [CategoryTheory.Functor.map_comp] at hcomp_qi
    exact IsIso.of_isIso_comp_left ((toD' S).map ι) ((toD' S).map FR)
  have hF_rest_qi : IsIso ((toD' S).map ((restrictScalarsFunctor iR).map F)) := by
    have hhom_iso : IsIso ((toD' S).map eCompR.hom) :=
      ⟨⟨(toD' S).map eCompR.inv,
        (CategoryTheory.Functor.map_comp _ _ _).symm.trans (by rw [eCompR.hom_inv_id, CategoryTheory.Functor.map_id]),
        (CategoryTheory.Functor.map_comp _ _ _).symm.trans (by rw [eCompR.inv_hom_id, CategoryTheory.Functor.map_id])⟩⟩
    have hcomp_iso : IsIso ((toD' S).map ((restrictScalarsFunctor iR).map F) ≫ (toD' S).map eCompR.hom) := by
      rw [← CategoryTheory.Functor.map_comp]; exact hFR_qi
    exact IsIso.of_isIso_comp_right ((toD' S).map ((restrictScalarsFunctor iR).map F)) ((toD' S).map eCompR.hom)
  have hF_qi : QuasiIso ((forgetToCochainComplex (tensorAlgebra A S)).map F) :=
    (isIso_q_map_toHomotopyCategory_map_iff _ F).mp (isIso_toD_of_restrict_right F hF_rest_qi)
  -- Step 4: Conclude via `rHom_iso_id_of_restrictLeft_iso`
  let eL_Ba : derivedTensorFunctor Ba ≅ derivedTensorFunctor (regular A.idHom) :=
    tensorIsoResolution (regular A.idHom)
      (p1DiagResAug R ≫ (toTensorModule A A (regular A.idHom) |> fun _ ↦ 𝟙 _))
      (p1DiagResAug_quasiIso R)
  let eL_comp : derivedTensorFunctor Bs ≅ derivedTensorFunctor compMod :=
    tensorIsoResolution compMod F hF_qi
  let eL_reg : derivedTensorFunctor Bs ≅ derivedTensorFunctor (regular φ) :=
    (tensorIsoStrict eBim).symm ≪≫
      projectiveCompIso Ba (regular φ) hBa_kP ≪≫
      Functor.isoWhiskerRight (eL_Ba ≪≫ IntegralARC.Kernel.derivedTensorRegularIdIso A) (derivedTensorFunctor (regular φ)) ≪≫
      Functor.leftUnitor (derivedTensorFunctor (regular φ))
  let eR : rHomD compMod ≅ derivedRestriction φ :=
    homIsoTensorIso (eL_comp.symm ≪≫ eL_reg) ≪≫
      (adjD (regular φ)).rightAdjointUniq (derivedTensorFunctor_adj_derivedRestriction φ)
  exact rHom_iso_id_of_restrictLeft_iso φ hφ compData compHom eR

/-- Cone-acyclicity variant of `p1Comp_rHom_iso_id_of_vertexQI`. -/
theorem p1Comp_rHom_iso_id_of_idBimMap {S : DifferentialGradedAlgebra.{0, 0} R}
    (φ : (p1Alg R true).Hom S) (hφ : IsHomologicalEpi φ)
    {γ : Type} [Fintype γ] [DecidableEq γ]
    (compData : TwistCol.Data S γ) (compHom : S.Hom (TwistEnd.dga compData))
    (vert : γ → Fin 8)
    (hρ : ∀ k j i, TwistEnd.val compData ((compHom.comp φ).toAlgebraHom (eP1 (withPin := true) R k)) j i =
      if j = i ∧ vert j = k then compData.f j else 0)
    (B : P1IdBimMap φ compData (compHom.comp φ) vert)
    (hacyc : ∀ v : Fin 8, TwistCol.IsAcyclic (B.vertexCone hρ v)) :
    Nonempty (rHomD (TwistEnd.bimodule compData compHom) ≅ 𝟭 (derivedCategory' S)) :=
  p1Comp_rHom_iso_id_of_vertexQI φ hφ compData compHom vert hρ B
    fun v ↦ vertexQI_of_isAcyclic_cone (B.vertexMapData hρ v) (hacyc v)

end DiagBimCriterion

/-! ## The two compressed composites for Proposition 3.9 -/

section Composites

variable (R : Type) [CommRing R]

lemma p1SuccHom_idem_val (k : Fin 8) (j i : SuccIdx) :
    TwistEnd.val (p1SuccDataU R true)
      (((p1SuccHom R true).comp (p1LocVHom R true)).toAlgebraHom (eP1 (withPin := true) R k)) j i =
      if j = i ∧ j.vert = k then (p1SuccDataU R true).f j else 0 :=
  p1SuccHom_idem R true k j i

/-- Diagonal-idempotent hypothesis for composing `predData` with `p1SuccDataU R true`. -/
lemma p1CompPS_hdiag {β : Type} [Fintype β] [DecidableEq β]
    (predData : TwistCol.Data (p1LocV R true) β)
    (u : β → Fin 8)
    (hu : ∀ b, predData.f b = (p1LocVHom R true).toAlgebraHom (eP1 (withPin := true) R (u b)))
    (b : β) (a' a : SuccIdx) :
    TwistEnd.val (p1SuccDataU R true) ((p1SuccHom R true).toAlgebraHom (predData.f b)) a' a =
      if a' = a ∧ a'.vert = u b then (p1SuccDataU R true).f a' else 0 := by
  rw [hu b]; exact p1SuccHom_idem_val R (u b) a' a

/-- Diagonal-idempotent hypothesis for composing `p1SuccDataU R true` with `predData`. -/
lemma p1CompSP_hdiag {β : Type} [Fintype β] [DecidableEq β]
    (predData : TwistCol.Data (p1LocV R true) β)
    (σ : (p1LocU R true).Hom (TwistEnd.dga predData))
    (v : β → Fin 8)
    (hv : ∀ k j i, TwistEnd.val predData ((σ.comp (p1LocUHom R true)).toAlgebraHom (eP1 (withPin := true) R k)) j i =
      if j = i ∧ v j = k then predData.f j else 0)
    (a : SuccIdx) (b' b : β) :
    TwistEnd.val predData (σ.toAlgebraHom ((p1SuccDataU R true).f a)) b' b =
      if b' = b ∧ v b' = a.base then predData.f b' else 0 := by
  rw [show (p1SuccDataU R true).f a = (p1LocUHom R true).toAlgebraHom (eP1 (withPin := true) R a.base) from rfl]
  exact hv a.base b' b

/-- Compressed composite twisted complex `Pred ∘ Succ` over `p1LocU R true`. -/
abbrev p1CompPSData {β : Type} [Fintype β] [DecidableEq β]
    (predData : TwistCol.Data (p1LocV R true) β)
    (u : β → Fin 8)
    (hu : ∀ b, predData.f b = (p1LocVHom R true).toAlgebraHom (eP1 (withPin := true) R (u b))) :
    TwistCol.Data (p1LocU R true) (CompIdx fun (b : β) (a : SuccIdx) ↦ a.vert = u b) :=
  compTwistData (p1SuccDataU R true) (p1SuccHom R true) predData
    (fun b a ↦ a.vert = u b) (p1CompPS_hdiag R predData u hu)

/-- Left `p1LocU R true`-action on `p1CompPSData`. -/
abbrev p1CompPSHom {β : Type} [Fintype β] [DecidableEq β]
    (predData : TwistCol.Data (p1LocV R true) β)
    (u : β → Fin 8)
    (hu : ∀ b, predData.f b = (p1LocVHom R true).toAlgebraHom (eP1 (withPin := true) R (u b)))
    (σ : (p1LocU R true).Hom (TwistEnd.dga predData)) :=
  compTwistHom (p1SuccDataU R true) (p1SuccHom R true) predData
    (fun b a ↦ a.vert = u b) (p1CompPS_hdiag R predData u hu) σ

/-- Compressed composite twisted complex `Succ ∘ Pred` over `p1LocV R true`. -/
abbrev p1CompSPData {β : Type} [Fintype β] [DecidableEq β]
    (predData : TwistCol.Data (p1LocV R true) β)
    (σ : (p1LocU R true).Hom (TwistEnd.dga predData))
    (v : β → Fin 8)
    (hv : ∀ k j i, TwistEnd.val predData ((σ.comp (p1LocUHom R true)).toAlgebraHom (eP1 (withPin := true) R k)) j i =
      if j = i ∧ v j = k then predData.f j else 0) :
    TwistCol.Data (p1LocV R true) (CompIdx fun (a : SuccIdx) (b : β) ↦ v b = a.base) :=
  compTwistData predData σ (p1SuccDataU R true)
    (fun a b ↦ v b = a.base) (p1CompSP_hdiag R predData σ v hv)

/-- Left `p1LocV R true`-action on `p1CompSPData`. -/
abbrev p1CompSPHom {β : Type} [Fintype β] [DecidableEq β]
    (predData : TwistCol.Data (p1LocV R true) β)
    (σ : (p1LocU R true).Hom (TwistEnd.dga predData))
    (v : β → Fin 8)
    (hv : ∀ k j i, TwistEnd.val predData ((σ.comp (p1LocUHom R true)).toAlgebraHom (eP1 (withPin := true) R k)) j i =
      if j = i ∧ v j = k then predData.f j else 0) :=
  compTwistHom predData σ (p1SuccDataU R true)
    (fun a b ↦ v b = a.base) (p1CompSP_hdiag R predData σ v hv) (p1SuccHom R true)

end Composites

end IntegralARC.ProjectiveLine
