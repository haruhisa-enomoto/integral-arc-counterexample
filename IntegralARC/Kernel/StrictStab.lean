/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Kernel.StabConditions
public import IntegralARC.Line.StrictOrbit

/-! # Scalar endomorphisms under stabilization

Extends `StabOrbitData` with scalar derived endomorphisms `End_{D(B_k)}(baseChangeDGMod k (U 0)) ≃ k`
over `ℚ` and every prime field `ZMod p`. This module proves:

1. `scalarEnd_shift`: scalar derived endomorphisms survive shifting `X ↦ X[m]`.
2. `stabMark_scalarEnd`: scalar derived endomorphisms (together with vanishing `Ext¹` and `Ext²`
   on `U 0`) survive stabilization `U 0 ↦ stabMark B (U 0) = U 0 ⊠ Z'_W`, using the cone
   `U 0 ⊠ P₁[1] → U 0 ⊠ P₀ → U 0 ⊠ Z'_W` and the corner/base-change adjunctions.
3. `StrictStabOrbitData.exists_strictIntegralReturningOrbit`: upgrades `StabOrbitData` + scalar
   endomorphisms to `StrictIntegralReturningOrbit` (observing that `StabEndpoint`'s shift choice
   already gives strict separation `supJ < infP`).
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open IntegralARC IntegralARC.Lift IntegralARC.Line
open DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule DifferentialGraded.Bimodule

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

/-! ## Section 1: Exact adjunction bijections and scalar derived endomorphisms -/

section AdjBijections

/-- The base-change adjunction `Hom_{D(B_k)}(k ⊗ X, N) ≃ Hom_{D(B)}(X, N|_B)` for a finite cell `X`. -/
def restrictBCHomEquiv (k : Type) [Field k] (D : FiniteDirectedDGA ℤ)
    {X : DifferentialGradedModule.{0, 0, 0} D.toDGA} (hX : D.HasFiniteVertexCell X)
    (N : DifferentialGradedModule.{0, 0, 0} (baseChangeDGA k D.toDGA)) :
    (fMark k D X ⟶ (toDerivedCategory' (baseChangeDGA k D.toDGA)).obj N) ≃
      ((toDerivedCategory' D.toDGA).obj X ⟶ (toDerivedCategory' D.toDGA).obj (restrictBC k N)) := by
  have hbc : (acyclic' (baseChangeDGA k D.toDGA)).leftOrthogonal
      ((toHomotopyCategory (baseChangeDGA k D.toDGA)).obj (baseChangeDGMod k X)) :=
    (baseChangeDGMod_hasFiniteVertexCell k D hX).leftOrthogonal_acyclic
  have hXo := hX.leftOrthogonal_acyclic
  let toFun : (fMark k D X ⟶ (toDerivedCategory' (baseChangeDGA k D.toDGA)).obj N) →
      ((toDerivedCategory' D.toDGA).obj X ⟶ (toDerivedCategory' D.toDGA).obj (restrictBC k N)) :=
    fun f ↦
      let φ := Classical.choose (exists_map_eq hbc f)
      (toDerivedCategory' D.toDGA).map (unitBC k X ≫ restrictBCMap k φ)
  let invFun : ((toDerivedCategory' D.toDGA).obj X ⟶
        (toDerivedCategory' D.toDGA).obj (restrictBC k N)) →
      (fMark k D X ⟶ (toDerivedCategory' (baseChangeDGA k D.toDGA)).obj N) :=
    fun g ↦
      let ψ := Classical.choose (exists_map_eq hXo g)
      (toDerivedCategory' (baseChangeDGA k D.toDGA)).map (liftBC k X N ψ)
  have hto_map : ∀ φ : baseChangeDGMod k X ⟶ N,
      toFun ((toDerivedCategory' (baseChangeDGA k D.toDGA)).map φ) =
        (toDerivedCategory' D.toDGA).map (unitBC k X ≫ restrictBCMap k φ) := fun φ ↦ by
    dsimp only [toFun]
    set φ' := Classical.choose (exists_map_eq hbc ((toDerivedCategory' (baseChangeDGA k D.toDGA)).map φ))
    have hφ' : (toDerivedCategory' (baseChangeDGA k D.toDGA)).map φ' =
        (toDerivedCategory' (baseChangeDGA k D.toDGA)).map φ :=
      Classical.choose_spec (exists_map_eq hbc _)
    obtain ⟨H⟩ := homotopic_of_map_eq hbc hφ'
    exact map_eq_of_homotopic ⟨restrictBCHomotopy H⟩
  have hinv_map : ∀ ψ : X ⟶ restrictBC k N,
      invFun ((toDerivedCategory' D.toDGA).map ψ) =
        (toDerivedCategory' (baseChangeDGA k D.toDGA)).map (liftBC k X N ψ) := fun ψ ↦ by
    dsimp only [invFun]
    set ψ' := Classical.choose (exists_map_eq hXo ((toDerivedCategory' D.toDGA).map ψ))
    have hψ' : (toDerivedCategory' D.toDGA).map ψ' = (toDerivedCategory' D.toDGA).map ψ :=
      Classical.choose_spec (exists_map_eq hXo _)
    obtain ⟨H⟩ := homotopic_of_map_eq hXo hψ'
    exact map_eq_of_homotopic ⟨liftBCHomotopy H⟩
  refine ⟨toFun, invFun, ?_, ?_⟩
  · intro f
    obtain ⟨φ, rfl⟩ := exists_map_eq hbc f
    rw [hto_map, hinv_map, liftBC_unique]
  · intro g
    obtain ⟨ψ, rfl⟩ := exists_map_eq hXo g
    rw [hinv_map, hto_map]
    have e : unitBC k X ≫ restrictBCMap k (liftBC k X N ψ) = ψ :=
      DifferentialGradedModule.Hom.ext (DFunLike.ext _ _ fun x ↦ liftBC_incBC k X N ψ x)
    rw [e]

theorem restrictBCHomEquiv_map (k : Type) [Field k] (D : FiniteDirectedDGA ℤ)
    {X : DifferentialGradedModule.{0, 0, 0} D.toDGA} (hX : D.HasFiniteVertexCell X)
    (N : DifferentialGradedModule.{0, 0, 0} (baseChangeDGA k D.toDGA))
    (φ : baseChangeDGMod k X ⟶ N) :
    restrictBCHomEquiv k D hX N ((toDerivedCategory' (baseChangeDGA k D.toDGA)).map φ) =
      (toDerivedCategory' D.toDGA).map (unitBC k X ≫ restrictBCMap k φ) := by
  have hbc : (acyclic' (baseChangeDGA k D.toDGA)).leftOrthogonal
      ((toHomotopyCategory (baseChangeDGA k D.toDGA)).obj (baseChangeDGMod k X)) :=
    (baseChangeDGMod_hasFiniteVertexCell k D hX).leftOrthogonal_acyclic
  dsimp only [restrictBCHomEquiv, Equiv.coe_fn_mk]
  set φ' := Classical.choose (exists_map_eq hbc ((toDerivedCategory' (baseChangeDGA k D.toDGA)).map φ))
  have hφ' : (toDerivedCategory' (baseChangeDGA k D.toDGA)).map φ' =
      (toDerivedCategory' (baseChangeDGA k D.toDGA)).map φ :=
    Classical.choose_spec (exists_map_eq hbc _)
  obtain ⟨H⟩ := homotopic_of_map_eq hbc hφ'
  exact map_eq_of_homotopic ⟨restrictBCHomotopy H⟩

/-- The corner adjunction `Hom_{D(B ⊗ W)}(U ⊠ e_w W, Y) ≃ Hom_{D(B)}(U, cornerMod B W w Y)`. -/
def cornerHomEquiv {R : Type} [CommRing R] (W : FiniteDirectedDGA R) (w : Fin W.numVertices)
    (B : FiniteDirectedDGA R) {U : DifferentialGradedModule.{0, 0, 0} B.toDGA}
    (hU : B.HasFiniteVertexCell U)
    (Y : DifferentialGradedModule.{0, 0, 0} (tensorProduct B.toDGA W.toDGA)) :
    ((toDerivedCategory' (tensorProduct B.toDGA W.toDGA)).obj (dgExtModule U (W.vertexProj w)) ⟶
        (toDerivedCategory' (tensorProduct B.toDGA W.toDGA)).obj Y) ≃
      ((toDerivedCategory' B.toDGA).obj U ⟶
        (toDerivedCategory' B.toDGA).obj (cornerMod B.toDGA W w Y)) := by
  have hP : (acyclic' (tensorProduct B.toDGA W.toDGA)).leftOrthogonal
      ((toHomotopyCategory (tensorProduct B.toDGA W.toDGA)).obj (dgExtModule U (W.vertexProj w))) :=
    (hasFiniteVertexCell_dgExtModule B W hU
      (FiniteDirectedDGA.HasFiniteVertexCell.vertexProj w)).leftOrthogonal_acyclic
  have hUo := hU.leftOrthogonal_acyclic
  have hfwd_htpy : ∀ {φ φ' : dgExtModule U (W.vertexProj w) ⟶ Y},
      Homotopic φ φ' → Homotopic (fwdC φ) (fwdC φ') := by
    intro φ φ' ⟨H⟩
    let E := cornerW B.toDGA W w
    have hfix : ∀ u : U.M,
        MulOpposite.op E.f • H.toLinearMap (ut U u (eW W w)) =
          H.toLinearMap (ut U u (eW W w)) := fun u ↦ by
      rw [← H.toLinearMap.map_smul, f_smul_ut]
    let L : U.M →ₗ[(B.toDGA.A)ᵐᵒᵖ] (cornerMod B.toDGA W w Y).M :=
      { toFun := fun u ↦ E.elt Y (H.toLinearMap (ut U u (eW W w))) (hfix u)
        map_add' := fun u₁ u₂ ↦ E.val_injective Y (by
          rw [E.val_add]
          change H.toLinearMap (ut U (u₁ + u₂) (eW W w)) =
            H.toLinearMap (ut U u₁ (eW W w)) + H.toLinearMap (ut U u₂ (eW W w))
          dsimp only [ut]
          rw [TensorProduct.add_tmul]
          exact H.toLinearMap.map_add _ _)
        map_smul' := fun a u ↦ E.val_injective Y (by
          rcases a with ⟨a⟩
          change H.toLinearMap (ut U (MulOpposite.op a • u) (eW W w)) =
            MulOpposite.op E.f • (MulOpposite.op ((tensorInclLeft B.toDGA W.toDGA).toAlgebraHom a) •
              H.toLinearMap (ut U u (eW W w)))
          induction a using DirectSum.Decomposition.inductionOn B.toDGA.grading with
          | zero =>
            dsimp only [ut]
            rw [map_zero, MulOpposite.op_zero, zero_smul, TensorProduct.zero_tmul]
            rw [MulOpposite.op_zero, zero_smul, smul_zero]
            exact H.toLinearMap.map_zero
          | add a₁ a₂ h₁ h₂ =>
            have e : ut U (MulOpposite.op (a₁ + a₂) • u) (eW W w) =
                ut U (MulOpposite.op a₁ • u) (eW W w) + ut U (MulOpposite.op a₂ • u) (eW W w) := by
              rw [MulOpposite.op_add, add_smul]; exact TensorProduct.add_tmul _ _ _
            rw [e, H.toLinearMap.map_add, map_add, MulOpposite.op_add, add_smul, smul_add]
            exact congrArg₂ (· + ·) h₁ h₂
          | @homogeneous r a =>
            have hinc : (tensorInclLeft B.toDGA W.toDGA).toAlgebraHom (a : B.toDGA.A) = tt (a : B.toDGA.A) 1 := rfl
            rw [hinc, ← H.toLinearMap.map_smul, ← H.toLinearMap.map_smul, tt_smul_ut U a.1 a.2, f_smul_ut]) }
    exact ⟨{
      toLinearMap := L
      map_grading := fun n u hu ↦ by
        have hmem := dgExtTmul_mem U (W.vertexProj w) hu (eW_mem W w)
        rw [add_zero] at hmem
        exact H.map_grading n _ hmem
      homotopy_eq := fun u ↦ E.val_injective Y (by
        have hd_ut : (dgExtModule U (W.vertexProj w)).d (ut U u (eW W w)) = ut U (U.d u) (eW W w) := by
          induction u using DirectSum.Decomposition.inductionOn U.grading with
          | zero =>
            change dgExtDifferential U (W.vertexProj w) ((0 : U.M) ⊗ₜ[R] eW W w) = (U.d 0) ⊗ₜ[R] eW W w
            rw [map_zero, TensorProduct.zero_tmul, map_zero]
          | add u₁ u₂ h₁ h₂ =>
            change dgExtDifferential U (W.vertexProj w) ((u₁ + u₂) ⊗ₜ[R] eW W w) =
              (U.d (u₁ + u₂)) ⊗ₜ[R] eW W w
            rw [TensorProduct.add_tmul, map_add, map_add, TensorProduct.add_tmul]
            exact congrArg₂ (· + ·) h₁ h₂
          | @homogeneous p u =>
            change dgExtDifferential U (W.vertexProj w) ((u : U.M) ⊗ₜ[R] eW W w) = _
            rw [dgExtDifferential_tmul]
            have hdW : (W.vertexProj w).d (eW W w) = 0 := Subtype.ext (W.idem_d w)
            rw [hdW, TensorProduct.tmul_zero, smul_zero, add_zero]
        have hheq := H.homotopy_eq (ut U u (eW W w))
        rw [hd_ut] at hheq
        exact hheq) }⟩
  let toFun : ((toDerivedCategory' (tensorProduct B.toDGA W.toDGA)).obj
        (dgExtModule U (W.vertexProj w)) ⟶
        (toDerivedCategory' (tensorProduct B.toDGA W.toDGA)).obj Y) →
      ((toDerivedCategory' B.toDGA).obj U ⟶
        (toDerivedCategory' B.toDGA).obj (cornerMod B.toDGA W w Y)) :=
    fun f ↦
      let φ := Classical.choose (exists_map_eq hP f)
      (toDerivedCategory' B.toDGA).map (fwdC φ)
  let invFun : ((toDerivedCategory' B.toDGA).obj U ⟶
        (toDerivedCategory' B.toDGA).obj (cornerMod B.toDGA W w Y)) →
      ((toDerivedCategory' (tensorProduct B.toDGA W.toDGA)).obj
        (dgExtModule U (W.vertexProj w)) ⟶
        (toDerivedCategory' (tensorProduct B.toDGA W.toDGA)).obj Y) :=
    fun g ↦
      let ψ := Classical.choose (exists_map_eq hUo g)
      (toDerivedCategory' (tensorProduct B.toDGA W.toDGA)).map (bwdC ψ)
  have hto_map : ∀ φ : dgExtModule U (W.vertexProj w) ⟶ Y,
      toFun ((toDerivedCategory' (tensorProduct B.toDGA W.toDGA)).map φ) =
        (toDerivedCategory' B.toDGA).map (fwdC φ) := fun φ ↦ by
    dsimp only [toFun]
    set φ' := Classical.choose (exists_map_eq hP ((toDerivedCategory' _).map φ))
    have hφ' := Classical.choose_spec (exists_map_eq hP ((toDerivedCategory' _).map φ))
    exact map_eq_of_homotopic (hfwd_htpy (homotopic_of_map_eq hP hφ'))
  have hinv_map : ∀ ψ : U ⟶ cornerMod B.toDGA W w Y,
      invFun ((toDerivedCategory' B.toDGA).map ψ) =
        (toDerivedCategory' (tensorProduct B.toDGA W.toDGA)).map (bwdC ψ) := fun ψ ↦ by
    dsimp only [invFun]
    set ψ' := Classical.choose (exists_map_eq hUo ((toDerivedCategory' _).map ψ))
    have hψ' := Classical.choose_spec (exists_map_eq hUo ((toDerivedCategory' _).map ψ))
    obtain ⟨H⟩ := homotopic_of_map_eq hUo hψ'
    exact map_eq_of_homotopic ⟨bwdCHomotopy H⟩
  refine ⟨toFun, invFun, ?_, ?_⟩
  · intro f
    obtain ⟨φ, rfl⟩ := exists_map_eq hP f
    rw [hto_map, hinv_map, bwdC_fwdC]
  · intro g
    obtain ⟨ψ, rfl⟩ := exists_map_eq hUo g
    rw [hinv_map, hto_map, fwdC_bwdC]

/-- Helper: scalar derived endomorphisms survive shifting `X ↦ X[m]`. -/
theorem scalarEnd_shift (k : Type) [Field k] (D : FiniteDirectedDGA ℤ)
    (X : DifferentialGradedModule.{0, 0, 0} D.toDGA) (m : ℤ)
    (h : Function.Bijective (fun c : k ↦
      (toDerivedCategory' (baseChangeDGA k D.toDGA)).map (dgSmul c (baseChangeDGMod k X)))) :
    Function.Bijective (fun c : k ↦
      (toDerivedCategory' (baseChangeDGA k D.toDGA)).map
        (dgSmul c (baseChangeDGMod k (DifferentialGradedModule.shift X m)))) := by
  let A := baseChangeDGA k D.toDGA
  let e1 : baseChangeDGMod k (DifferentialGradedModule.shift X m) ≅
      DifferentialGradedModule.shift (baseChangeDGMod k X) m :=
    baseChangeDGMod_shift_iso k X m
  let e2 : fMark k D (DifferentialGradedModule.shift X m) ≅ (fMark k D X)⟦m⟧ :=
    fMarkShiftIso k D X m
  let conj : (fMark k D (DifferentialGradedModule.shift X m) ⟶
        fMark k D (DifferentialGradedModule.shift X m)) ≃
      (fMark k D X ⟶ fMark k D X) :=
    (Iso.homCongr e2 e2).trans
      ((CategoryTheory.shiftEquiv (derivedCategory' A) m).fullyFaithfulFunctor.homEquiv).symm
  have hconj : ∀ c : k,
      conj ((toDerivedCategory' A).map
        (dgSmul c (baseChangeDGMod k (DifferentialGradedModule.shift X m)))) =
        (toDerivedCategory' A).map (dgSmul c (baseChangeDGMod k X)) := by
    intro c
    apply (CategoryTheory.shiftEquiv (derivedCategory' A) m).fullyFaithfulFunctor.map_injective
    dsimp only [conj, Equiv.trans_apply]
    change (CategoryTheory.shiftEquiv (derivedCategory' A) m).functor.map
        ((CategoryTheory.shiftEquiv (derivedCategory' A) m).fullyFaithfulFunctor.preimage
          ((Iso.homCongr e2 e2) ((toDerivedCategory' A).map
            (dgSmul c (baseChangeDGMod k (DifferentialGradedModule.shift X m)))))) = _
    rw [Functor.FullyFaithful.map_preimage]
    change e2.inv ≫ (toDerivedCategory' A).map
        (dgSmul c (baseChangeDGMod k (DifferentialGradedModule.shift X m))) ≫ e2.hom =
      ((toDerivedCategory' A).map (dgSmul c (baseChangeDGMod k X)))⟦m⟧'
    have hsmul1 : e1.inv ≫ dgSmul c (baseChangeDGMod k (DifferentialGradedModule.shift X m)) ≫
        e1.hom = dgSmul c (DifferentialGradedModule.shift (baseChangeDGMod k X) m) := by
      refine DifferentialGradedModule.Hom.ext (LinearMap.ext_iff.mpr fun z ↦ ?_)
      induction z using bcMod_induction k X with
      | hadd u v hu hv =>
        rw [LinearMap.map_add, LinearMap.map_add, hu, hv]
      | htmul r x => rfl
    have hq_eq : (qShiftIso (baseChangeDGMod k X) m).hom =
        ((toDerivedCategory' A).commShiftIso m).hom.app (baseChangeDGMod k X) := by
      dsimp only [qShiftIso, dQShiftIso, Iso.trans_hom, toDerivedCategory']
      rw [Functor.commShiftIso_comp_hom_app, eqToIso.hom,
        ← eqToHom_map (quasiIsomorphisms' A).Q
          (DifferentialGradedModule.quotient_obj_shift (baseChangeDGMod k X) m).symm]
      exact congrArg (· ≫ _) (congrArg (quasiIsomorphisms' A).Q.map
        (DifferentialGradedModule.quotientShiftIso_hom_eq_eqToHom (baseChangeDGMod k X) m).symm)
    have hq_inv : (qShiftIso (baseChangeDGMod k X) m).inv =
        ((toDerivedCategory' A).commShiftIso m).inv.app (baseChangeDGMod k X) := by
      dsimp only [qShiftIso, dQShiftIso, Iso.trans_inv, toDerivedCategory']
      rw [Functor.commShiftIso_comp_inv_app, eqToIso.inv,
        ← eqToHom_map (quasiIsomorphisms' A).Q
          (DifferentialGradedModule.quotient_obj_shift (baseChangeDGMod k X) m)]
      exact congrArg (_ ≫ ·) (congrArg (quasiIsomorphisms' A).Q.map
        (DifferentialGradedModule.quotientShiftIso_inv_eq_eqToHom (baseChangeDGMod k X) m).symm)
    have hnat := ((toDerivedCategory' A).commShiftIso m).hom.naturality (dgSmul c (baseChangeDGMod k X))
    have hsmul2 : (qShiftIso (baseChangeDGMod k X) m).inv ≫
        (toDerivedCategory' A).map (dgSmul c (DifferentialGradedModule.shift (baseChangeDGMod k X) m)) ≫
        (qShiftIso (baseChangeDGMod k X) m).hom =
      ((toDerivedCategory' A).map (dgSmul c (baseChangeDGMod k X)))⟦m⟧' := by
      have hsh : (DifferentialGradedModule.shiftFunctor A m).map (dgSmul c (baseChangeDGMod k X)) =
          dgSmul c (DifferentialGradedModule.shift (baseChangeDGMod k X) m) := rfl
      rw [← hsh, hq_eq, hq_inv]
      change ((toDerivedCategory' A).commShiftIso m).inv.app (baseChangeDGMod k X) ≫
        ((toDerivedCategory' A).map ((dgSmul c (baseChangeDGMod k X))⟦m⟧') ≫
          ((toDerivedCategory' A).commShiftIso m).hom.app (baseChangeDGMod k X)) = _
      erw [hnat]
      simp
    dsimp only [e2, fMarkShiftIso, Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom,
      Functor.mapIso_inv]
    simp only [Category.assoc]
    rw [← Category.assoc ((toDerivedCategory' A).map e1.inv),
      ← (toDerivedCategory' A).map_comp, ← Category.assoc ((toDerivedCategory' A).map _),
      ← (toDerivedCategory' A).map_comp, Category.assoc e1.inv, hsmul1]
    exact hsmul2
  have hfun : (fun c : k ↦ (toDerivedCategory' A).map (dgSmul c (baseChangeDGMod k X))) =
      conj ∘ (fun c : k ↦ (toDerivedCategory' A).map
        (dgSmul c (baseChangeDGMod k (DifferentialGradedModule.shift X m)))) :=
    funext fun c ↦ (hconj c).symm
  rw [hfun] at h
  exact ⟨Function.Injective.of_comp h.1, fun y ↦ by
    obtain ⟨c, hc⟩ := h.2 (conj y)
    exact ⟨c, conj.injective hc⟩⟩

/-- **Scalar derived endomorphisms survive stabilization `U ↦ U ⊠ Z'_W`** when `Ext¹(U, U) = 0`
and `Ext²(U, U) = 0` over `k`. -/
theorem stabMark_scalarEnd (k : Type) [Field k] {B : FiniteDirectedDGA ℤ}
    {U : DifferentialGradedModule.{0, 0, 0} B.toDGA} (hU : B.HasFiniteVertexCell U)
    (h1 : Subsingleton (fMark k B U ⟶ (fMark k B U)⟦(1 : ℤ)⟧))
    (h2 : Subsingleton (fMark k B U ⟶ (fMark k B U)⟦(2 : ℤ)⟧))
    (hscalar : Function.Bijective (fun c : k ↦
      (toDerivedCategory' (baseChangeDGA k B.toDGA)).map (dgSmul c (baseChangeDGMod k U)))) :
    Function.Bijective (fun c : k ↦
      (toDerivedCategory' (baseChangeDGA k (stabFD B).toDGA)).map
        (dgSmul c (baseChangeDGMod k (stabMark B U)))) := by
  let BW := stabFD B
  let Z' := kroneckerMarkRes ℤ
  let Z := kroneckerMark ℤ
  let U' := restrictBC k (baseChangeDGMod k U)
  let Y : DifferentialGradedModule BW.toDGA := dgExtModule U' Z
  let hUstab := stabMark_cell hU
  -- Step 1: `End_{D((B⊗W)_k)}(k ⊗ (U ⊠ Z')) ≃ Hom_{D(B⊗W)}(U ⊠ Z', U' ⊠ Z)`
  let e1 : (fMark k BW (stabMark B U) ⟶ fMark k BW (stabMark B U)) ≃
      ((toDerivedCategory' BW.toDGA).obj (stabMark B U) ⟶ (toDerivedCategory' BW.toDGA).obj Y) :=
    (restrictBCHomEquiv k BW hUstab (baseChangeDGMod k (stabMark B U))).trans
      (Iso.homCongr (Iso.refl _) (stabTargetIso k B U))
  -- Step 2: `Hom_{D(B⊗W)}(U ⊠ Z', Y) ≃ Hom_{D(B⊗W)}(U ⊠ P₀, Y)` from the cone triangle of `U ⊠ z`.
  let eCone : (toDerivedCategory' BW.toDGA).obj (coneModule (dgExtMap (𝟙 U) (kroneckerZMap ℤ))) ≅
      (toDerivedCategory' BW.toDGA).obj (stabMark B U) :=
    (toDerivedCategory' BW.toDGA).mapIso (dgExtModule_cone_right_iso U (kroneckerZMap ℤ)).symm
  have h1' : Subsingleton ((toDerivedCategory' B.toDGA).obj U ⟶
      ((toDerivedCategory' B.toDGA).obj U')⟦(1 : ℤ)⟧) :=
    (subsingleton_fMark_shift_iff k B hU U 1).mpr h1
  have h2' : Subsingleton ((toDerivedCategory' B.toDGA).obj U ⟶
      ((toDerivedCategory' B.toDGA).obj U')⟦(2 : ℤ)⟧) :=
    (subsingleton_fMark_shift_iff k B hU U 2).mpr h2
  have hC1_zero : Subsingleton ((toDerivedCategory' BW.toDGA).obj
      (dgExtModule U ((kroneckerDGA ℤ).vertexProj (kv1 ℤ))) ⟶
      ((toDerivedCategory' BW.toDGA).obj Y)⟦(-1 : ℤ)⟧) := by
    have := stab_corner1 hU U' (-1) (by simpa using h1')
    exact this
  have hC1_one : Subsingleton ((toDerivedCategory' BW.toDGA).obj
      (dgExtModule U ((kroneckerDGA ℤ).vertexProj (kv1 ℤ))) ⟶
      ((toDerivedCategory' BW.toDGA).obj Y)⟦(0 : ℤ)⟧) := by
    have := stab_corner1 hU U' 0 (by simpa using h2')
    exact this
  have hdist : (quasiIsomorphisms' BW.toDGA).Q.mapTriangle.obj
      (mappingConeTriangle (dgExtMap (𝟙 U) (kroneckerZMap ℤ))) ∈ distTriang _ := by
    refine (quasiIsomorphisms' BW.toDGA).Q.map_distinguished _ ?_
    obtain ⟨L', M', f', g', hfg', _, _, e_cone, _, _⟩ :=
      exists_associatedTriangle_iso_mappingConeTriangle (dgExtMap (𝟙 U) (kroneckerZMap ℤ))
    exact isomorphic_distinguished _ (associatedTriangle_mem_distTriang BW.toDGA f' g' hfg') _ e_cone.symm
  let inlCone : (toDerivedCategory' BW.toDGA).obj
        (dgExtModule U ((kroneckerDGA ℤ).vertexProj (kv0 ℤ))) ⟶
      (toDerivedCategory' BW.toDGA).obj (coneModule (dgExtMap (𝟙 U) (kroneckerZMap ℤ))) :=
    (toDerivedCategory' BW.toDGA).map (coneInclusion (dgExtMap (𝟙 U) (kroneckerZMap ℤ)))
  have hcone_bij : Function.Bijective (fun f : (toDerivedCategory' BW.toDGA).obj
        (coneModule (dgExtMap (𝟙 U) (kroneckerZMap ℤ))) ⟶ (toDerivedCategory' BW.toDGA).obj Y ↦
      inlCone ≫ f) := by
    have hshift1 : Subsingleton (((toDerivedCategory' BW.toDGA).obj
        (dgExtModule U ((kroneckerDGA ℤ).vertexProj (kv1 ℤ))))⟦(1 : ℤ)⟧ ⟶
        (toDerivedCategory' BW.toDGA).obj Y) := by
      let eSh := ((shiftFunctorAdd' (derivedCategory' BW.toDGA) (-1) 1 0 (by ring)).app
          ((toDerivedCategory' BW.toDGA).obj Y)).symm ≪≫
        (shiftFunctorZero (derivedCategory' BW.toDGA) ℤ).app ((toDerivedCategory' BW.toDGA).obj Y)
      exact subsingleton_hom_of_iso (Iso.refl _) eSh (subsingleton_hom_shift _ _ 1 hC1_zero)
    have hshift0 : Subsingleton ((toDerivedCategory' BW.toDGA).obj
        (dgExtModule U ((kroneckerDGA ℤ).vertexProj (kv1 ℤ))) ⟶
        (toDerivedCategory' BW.toDGA).obj Y) :=
      subsingleton_hom_of_iso (Iso.refl _)
        ((shiftFunctorZero (derivedCategory' BW.toDGA) ℤ).app ((toDerivedCategory' BW.toDGA).obj Y))
        hC1_one
    constructor
    · intro f₁ f₂ hf
      dsimp only at hf
      have hsub : inlCone ≫ (f₁ - f₂) = 0 := by rw [Preadditive.comp_sub, hf, sub_self]
      obtain ⟨g, hg⟩ := Triangle.yoneda_exact₃ _ hdist (f₁ - f₂) hsub
      have hg0 : g = 0 := hshift1.elim g 0
      exact sub_eq_zero.mp (hg.trans (by rw [hg0, Limits.comp_zero]; rfl))
    · intro h
      have h0 : (toDerivedCategory' BW.toDGA).map (dgExtMap (𝟙 U) (kroneckerZMap ℤ)) ≫ h = 0 :=
        hshift0.elim _ 0
      obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ hdist h h0
      exact ⟨g, hg.symm⟩
  -- Step 3: Compose with `eCone`, `cornerHomEquiv`, `corner0Iso`, and `(restrictBCHomEquiv k B hU _).symm`.
  let e2 : ((toDerivedCategory' BW.toDGA).obj (stabMark B U) ⟶ (toDerivedCategory' BW.toDGA).obj Y) ≃
      ((toDerivedCategory' BW.toDGA).obj (dgExtModule U ((kroneckerDGA ℤ).vertexProj (kv0 ℤ))) ⟶
        (toDerivedCategory' BW.toDGA).obj Y) :=
    (Iso.homCongr eCone.symm (Iso.refl _)).trans (Equiv.ofBijective _ hcone_bij)
  let e3 : ((toDerivedCategory' BW.toDGA).obj (dgExtModule U ((kroneckerDGA ℤ).vertexProj (kv0 ℤ))) ⟶
        (toDerivedCategory' BW.toDGA).obj Y) ≃
      (fMark k B U ⟶ fMark k B U) :=
    (cornerHomEquiv (kroneckerDGA ℤ) (kv0 ℤ) B hU Y).trans
      ((Iso.homCongr (Iso.refl _) (corner0Iso U')).trans
        (restrictBCHomEquiv k B hU (baseChangeDGMod k U)).symm)
  let Φ : (fMark k BW (stabMark B U) ⟶ fMark k BW (stabMark B U)) ≃
      (fMark k B U ⟶ fMark k B U) :=
    e1.trans (e2.trans e3)
  -- Verify `Φ (dgSmul c (k ⊗ (U ⊠ Z'))) = dgSmul c (k ⊗ U)`.
  have hΦ : ∀ c : k,
      Φ ((toDerivedCategory' (baseChangeDGA k BW.toDGA)).map
          (dgSmul c (baseChangeDGMod k (stabMark B U)))) =
        (toDerivedCategory' (baseChangeDGA k B.toDGA)).map (dgSmul c (baseChangeDGMod k U)) := by
    intro c
    -- Track `dgSmul c` to `Hom_{D(B)}(U, U')` by applying `restrictBCHomEquiv k B hU _`.
    apply (restrictBCHomEquiv k B hU (baseChangeDGMod k U)).injective
    have hΦ_eval : (restrictBCHomEquiv k B hU (baseChangeDGMod k U))
        (Φ ((toDerivedCategory' (baseChangeDGA k BW.toDGA)).map
          (dgSmul c (baseChangeDGMod k (stabMark B U))))) =
        (cornerHomEquiv (kroneckerDGA ℤ) (kv0 ℤ) B hU Y)
          (inlCone ≫ eCone.hom ≫
            ((toDerivedCategory' BW.toDGA).map
              (unitBC k (stabMark B U) ≫
                restrictBCMap k (dgSmul c (baseChangeDGMod k (stabMark B U)))) ≫
            (stabTargetIso k B U).hom)) ≫ (corner0Iso U').hom := by
      dsimp only [Φ, e1, e2, e3]
      erw [Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply,
        Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
      simp only [Iso.homCongr_apply, Iso.refl_inv, Iso.refl_hom, Iso.symm_inv,
        Category.id_comp, Category.comp_id, Equiv.ofBijective_apply]
      rw [restrictBCHomEquiv_map k BW hUstab (baseChangeDGMod k (stabMark B U))]
      rfl
    rw [hΦ_eval, restrictBCHomEquiv_map k B hU (baseChangeDGMod k U)]
    -- Compute the morphism `U ⊠ P₀ ⟶ Y` explicitly as a DG map.
    let fDG : dgExtModule U ((kroneckerDGA ℤ).vertexProj (kv0 ℤ)) ⟶ Y :=
      coneInclusion (dgExtMap (𝟙 U) (kroneckerZMap ℤ)) ≫
        (dgExtModule_cone_right_iso U (kroneckerZMap ℤ)).inv ≫
        unitBC k (stabMark B U) ≫
        restrictBCMap k (dgSmul c (baseChangeDGMod k (stabMark B U))) ≫
        (bcExtIso k U (kroneckerMarkRes ℤ)).inv ≫
        dgExtMap (𝟙 U') (kroneckerMarkResMap ℤ)
    have hfDG : inlCone ≫ eCone.hom ≫
        ((toDerivedCategory' BW.toDGA).map
          (unitBC k (stabMark B U) ≫ restrictBCMap k (dgSmul c (baseChangeDGMod k (stabMark B U)))) ≫
        (stabTargetIso k B U).hom) = (toDerivedCategory' BW.toDGA).map fDG := by
      change (toDerivedCategory' BW.toDGA).map (coneInclusion (dgExtMap (𝟙 U) (kroneckerZMap ℤ))) ≫
        (toDerivedCategory' BW.toDGA).map (dgExtModule_cone_right_iso U (kroneckerZMap ℤ)).inv ≫
        ((toDerivedCategory' BW.toDGA).map
          (unitBC k (stabMark B U) ≫ restrictBCMap k (dgSmul c (baseChangeDGMod k (stabMark B U)))) ≫
          ((toDerivedCategory' BW.toDGA).map (bcExtIso k U (kroneckerMarkRes ℤ)).inv ≫
            (toDerivedCategory' BW.toDGA).map (dgExtMap (𝟙 U') (kroneckerMarkResMap ℤ)))) =
        (toDerivedCategory' BW.toDGA).map fDG
      dsimp only [fDG]
      repeat erw [← (toDerivedCategory' BW.toDGA).map_comp]
      congr 1
    refine Eq.trans (congrArg (fun x => (cornerHomEquiv (kroneckerDGA ℤ) (kv0 ℤ) B hU Y) x ≫
      (corner0Iso U').hom) hfDG) ?_
    have hce : (cornerHomEquiv (kroneckerDGA ℤ) (kv0 ℤ) B hU Y)
        ((toDerivedCategory' BW.toDGA).map fDG) = (toDerivedCategory' B.toDGA).map (fwdC fDG) := by
      have heq : (cornerHomEquiv (kroneckerDGA ℤ) (kv0 ℤ) B hU Y).symm
          ((toDerivedCategory' B.toDGA).map (fwdC fDG)) =
          (toDerivedCategory' BW.toDGA).map fDG := by
        dsimp only [cornerHomEquiv, Equiv.coe_fn_symm_mk]
        set ψ' := Classical.choose (exists_map_eq hU.leftOrthogonal_acyclic
          ((toDerivedCategory' B.toDGA).map (fwdC fDG)))
        have hψ' := Classical.choose_spec (exists_map_eq hU.leftOrthogonal_acyclic
          ((toDerivedCategory' B.toDGA).map (fwdC fDG)))
        obtain ⟨H⟩ := homotopic_of_map_eq hU.leftOrthogonal_acyclic hψ'
        rw [map_eq_of_homotopic ⟨bwdCHomotopy H⟩, bwdC_fwdC]
        rfl
      exact (cornerHomEquiv (kroneckerDGA ℤ) (kv0 ℤ) B hU Y).symm.injective
        ((Equiv.symm_apply_apply _ _).trans heq.symm)
    rw [hce]
    let shift0Inv : U' ⟶ DifferentialGradedModule.shift U' (-(markCorner0 ℤ).q) :=
      { toFun := LinearMap.id
        map_smul := fun _ _ ↦ rfl
        map_grading := fun _ _ hx ↦ by simpa [markCorner0] using hx
        map_d := LinearMap.ext fun _ ↦ by simp [markCorner0] }
    let gDG : U ⟶ DifferentialGradedModule.shift U' (-(markCorner0 ℤ).q) :=
      (unitBC k U ≫ restrictBCMap k (dgSmul c (baseChangeDGMod k U))) ≫ shift0Inv
    have hfwd_eq : fwdC fDG = gDG ≫ ((markCorner0 ℤ).cornerIso U').hom := by
      refine DifferentialGradedModule.Hom.ext (DFunLike.ext _ _ fun u ↦ ?_)
      apply (cornerW B.toDGA (kroneckerDGA ℤ) (kv0 ℤ)).val_injective Y
      change fDG.toFun (ut U u (eW (kroneckerDGA ℤ) (kv0 ℤ))) =
        extT U' Z (gDG.toFun u) (markCorner0 ℤ).ζ
      -- Step A: `(coneInclusion ≫ (dgExtModule_cone_right_iso).inv) (u ⊗ e₀) = u ⊗ coneInclusion e₀`.
      have hcone_comm : dgExtMap (𝟙 U) (coneInclusion (kroneckerZMap ℤ)) ≫
            (dgExtModule_cone_right_iso U (kroneckerZMap ℤ)).hom =
          coneInclusion (dgExtMap (𝟙 U) (kroneckerZMap ℤ)) := by
        have hleft : dgExtMap (coneInclusion (kroneckerZMap ℤ)) (𝟙 U) ≫
              (dgExtModule_cone_left_iso (kroneckerZMap ℤ) U).hom =
            coneInclusion (dgExtMap (kroneckerZMap ℤ) (𝟙 U)) := by
          refine DifferentialGradedModule.Hom.ext (DFunLike.ext _ _ fun z ↦ ?_)
          induction z using extInduction ((kroneckerDGA ℤ).vertexProj (kv0 ℤ)) U with
          | h0 => rw [map_zero, map_zero]
          | hadd x y hx hy => rw [map_add, map_add, hx, hy]
          | htmul p q l u' _ _ =>
            let cG := DifferentialGradedModule.cone (dgExtMap (kroneckerZMap ℤ) (𝟙 U))
            apply cG.coordinates.injective
            have h1 : cG.coordinates ((dgExtModule_cone_left_iso (kroneckerZMap ℤ) U).hom.toFun
                  ((dgExtMap (coneInclusion (kroneckerZMap ℤ)) (𝟙 U)).toFun
                    (extT ((kroneckerDGA ℤ).vertexProj (kv0 ℤ)) U l u'))) =
                (extT ((kroneckerDGA ℤ).vertexProj 0) U
                    ((DifferentialGradedModule.cone (kroneckerZMap ℤ)).coordinates
                      ((coneInclusion (kroneckerZMap ℤ)).toFun l)).1 u',
                  extT ((kroneckerDGA ℤ).vertexProj 1) U
                    ((DifferentialGradedModule.cone (kroneckerZMap ℤ)).coordinates
                      ((coneInclusion (kroneckerZMap ℤ)).toFun l)).2 u') := by
              change cG.coordinates (cG.coordinates.symm _) = _
              exact cG.coordinates.apply_symm_apply _
            have h2 : cG.coordinates ((coneInclusion (dgExtMap (kroneckerZMap ℤ) (𝟙 U))).toFun
                  (extT ((kroneckerDGA ℤ).vertexProj (kv0 ℤ)) U l u')) =
                (extT ((kroneckerDGA ℤ).vertexProj 0) U l u', 0) :=
              cG.coordinates.apply_symm_apply _
            change cG.coordinates ((dgExtModule_cone_left_iso (kroneckerZMap ℤ) U).hom.toFun
                ((dgExtMap (coneInclusion (kroneckerZMap ℤ)) (𝟙 U)).toFun
                  (extT ((kroneckerDGA ℤ).vertexProj (kv0 ℤ)) U l u'))) =
              cG.coordinates ((coneInclusion (dgExtMap (kroneckerZMap ℤ) (𝟙 U))).toFun
                (extT ((kroneckerDGA ℤ).vertexProj (kv0 ℤ)) U l u'))
            rw [h1, h2]
            have hincl : (DifferentialGradedModule.cone (kroneckerZMap ℤ)).coordinates
                ((coneInclusion (kroneckerZMap ℤ)).toFun l) = (l, 0) :=
              (DifferentialGradedModule.cone (kroneckerZMap ℤ)).coordinates.apply_symm_apply (l, 0)
            rw [hincl]
            exact Prod.ext rfl (@TensorProduct.zero_tmul ℤ _ _ _ _ _
              ((kroneckerDGA ℤ).vertexProj 1).module U.module u')
        have hrest : (restrictScalarsFunctor (tensorSwap B.toDGA (kroneckerDGA ℤ).toDGA)).map
              (coneInclusion (dgExtMap (kroneckerZMap ℤ) (𝟙 U))) ≫
            (restrictScalarsConeIso (tensorSwap B.toDGA (kroneckerDGA ℤ).toDGA)
              (dgExtMap (kroneckerZMap ℤ) (𝟙 U))).hom =
            coneInclusion ((restrictScalarsFunctor (tensorSwap B.toDGA (kroneckerDGA ℤ).toDGA)).map
              (dgExtMap (kroneckerZMap ℤ) (𝟙 U))) := by
          refine DifferentialGradedModule.Hom.ext (DFunLike.ext _ _ fun z ↦ ?_)
          let c₂ := DifferentialGradedModule.cone
            ((restrictScalarsFunctor (tensorSwap B.toDGA (kroneckerDGA ℤ).toDGA)).map
              (dgExtMap (kroneckerZMap ℤ) (𝟙 U)))
          apply c₂.coordinates.injective
          exact ((DifferentialGradedModule.cone (dgExtMap (kroneckerZMap ℤ) (𝟙 U))).coordinates.apply_symm_apply (z, 0)).trans
            (c₂.coordinates.apply_symm_apply (z, 0)).symm
        have hconeIso : ∀ hcomm,
            coneInclusion ((restrictScalarsFunctor (tensorSwap B.toDGA (kroneckerDGA ℤ).toDGA)).map
              (dgExtMap (kroneckerZMap ℤ) (𝟙 U))) ≫
            (coneModuleIso (dgExtModule_swap_iso U ((kroneckerDGA ℤ).vertexProj (kv1 ℤ))).symm
              (dgExtModule_swap_iso U ((kroneckerDGA ℤ).vertexProj (kv0 ℤ))).symm hcomm).hom =
            (dgExtModule_swap_iso U ((kroneckerDGA ℤ).vertexProj (kv0 ℤ))).inv ≫
              coneInclusion (dgExtMap (𝟙 U) (kroneckerZMap ℤ)) := by
          intro hcomm
          refine DifferentialGradedModule.Hom.ext (DFunLike.ext _ _ fun z ↦ ?_)
          let fR := (restrictScalarsFunctor (tensorSwap B.toDGA (kroneckerDGA ℤ).toDGA)).map
            (dgExtMap (kroneckerZMap ℤ) (𝟙 U))
          let c₃ := DifferentialGradedModule.cone (dgExtMap (𝟙 U) (kroneckerZMap ℤ))
          apply c₃.coordinates.injective
          have ha : c₃.coordinates ((coneModuleIso
                (dgExtModule_swap_iso U ((kroneckerDGA ℤ).vertexProj (kv1 ℤ))).symm
                (dgExtModule_swap_iso U ((kroneckerDGA ℤ).vertexProj (kv0 ℤ))).symm hcomm).hom.toFun
                ((coneInclusion fR).toFun z)) =
              ((dgExtModule_swap_iso U ((kroneckerDGA ℤ).vertexProj (kv0 ℤ))).inv.toFun
                  ((DifferentialGradedModule.cone fR).coordinates ((coneInclusion fR).toFun z)).1,
               (dgExtModule_swap_iso U ((kroneckerDGA ℤ).vertexProj (kv1 ℤ))).inv.toFun
                  ((DifferentialGradedModule.cone fR).coordinates ((coneInclusion fR).toFun z)).2) :=
            c₃.coordinates.apply_symm_apply _
          have hb : c₃.coordinates ((coneInclusion (dgExtMap (𝟙 U) (kroneckerZMap ℤ))).toFun
                ((dgExtModule_swap_iso U ((kroneckerDGA ℤ).vertexProj (kv0 ℤ))).inv.toFun z)) =
              ((dgExtModule_swap_iso U ((kroneckerDGA ℤ).vertexProj (kv0 ℤ))).inv.toFun z, 0) :=
            c₃.coordinates.apply_symm_apply _
          change c₃.coordinates ((coneModuleIso _ _ hcomm).hom.toFun ((coneInclusion fR).toFun z)) =
            c₃.coordinates ((coneInclusion (dgExtMap (𝟙 U) (kroneckerZMap ℤ))).toFun
              ((dgExtModule_swap_iso U ((kroneckerDGA ℤ).vertexProj (kv0 ℤ))).inv.toFun z))
          rw [ha, hb]
          have hincl : (DifferentialGradedModule.cone fR).coordinates ((coneInclusion fR).toFun z) =
              (z, 0) :=
            (DifferentialGradedModule.cone fR).coordinates.apply_symm_apply (z, 0)
          rw [hincl]
          exact Prod.ext rfl ((dgExtModule_swap_iso U ((kroneckerDGA ℤ).vertexProj (kv1 ℤ))).inv.toFun.toAddMonoidHom.map_zero)
        have hcomm0 : (dgExtModule_swap_iso U ((kroneckerDGA ℤ).vertexProj (kv1 ℤ))).symm.hom ≫
              dgExtMap (𝟙 U) (kroneckerZMap ℤ) =
            (restrictScalarsFunctor (tensorSwap B.toDGA (kroneckerDGA ℤ).toDGA)).map
                (dgExtMap (kroneckerZMap ℤ) (𝟙 U)) ≫
              (dgExtModule_swap_iso U ((kroneckerDGA ℤ).vertexProj (kv0 ℤ))).symm.hom := by
          have h := dgExtModule_swap_iso_natural_right U (kroneckerZMap ℤ)
          let g₁ : restrictScalars (tensorSwap B.toDGA (kroneckerDGA ℤ).toDGA)
                (dgExtModule ((kroneckerDGA ℤ).vertexProj (kv1 ℤ)) U) ⟶
              restrictScalars (tensorSwap B.toDGA (kroneckerDGA ℤ).toDGA)
                (dgExtModule ((kroneckerDGA ℤ).vertexProj (kv0 ℤ)) U) :=
            (restrictScalarsFunctor (tensorSwap B.toDGA (kroneckerDGA ℤ).toDGA)).map
              (dgExtMap (kroneckerZMap ℤ) (𝟙 U))
          change (dgExtModule_swap_iso U ((kroneckerDGA ℤ).vertexProj (kv1 ℤ))).inv ≫
              dgExtMap (𝟙 U) (kroneckerZMap ℤ) =
            g₁ ≫ (dgExtModule_swap_iso U ((kroneckerDGA ℤ).vertexProj (kv0 ℤ))).inv
          have h' : (dgExtModule_swap_iso U ((kroneckerDGA ℤ).vertexProj (kv1 ℤ))).hom ≫ g₁ =
              dgExtMap (𝟙 U) (kroneckerZMap ℤ) ≫
                (dgExtModule_swap_iso U ((kroneckerDGA ℤ).vertexProj (kv0 ℤ))).hom := h
          rw [Iso.inv_comp_eq, ← Category.assoc, h', Category.assoc, Iso.hom_inv_id, Category.comp_id]
        refine DifferentialGradedModule.Hom.ext (DFunLike.ext _ _ fun z ↦ ?_)
        have hs1 := congrArg (fun φ ↦ φ.toFun z)
          (dgExtModule_swap_iso_natural_right U (coneInclusion (kroneckerZMap ℤ))).symm
        let w := (dgExtModule_swap_iso U ((kroneckerDGA ℤ).vertexProj (kv0 ℤ))).hom.toFun z
        have hs2 := congrArg (fun φ ↦ φ.toFun w) hleft
        have hs3 := congrArg (fun φ ↦ φ.toFun w) hrest
        have hs4 := congrArg (fun φ ↦ φ.toFun w) (hconeIso hcomm0)
        have hs5 := congrArg (fun φ ↦ φ.toFun z)
          (dgExtModule_swap_iso U ((kroneckerDGA ℤ).vertexProj (kv0 ℤ))).hom_inv_id
        change (coneModuleIso (dgExtModule_swap_iso U ((kroneckerDGA ℤ).vertexProj (kv1 ℤ))).symm
              (dgExtModule_swap_iso U ((kroneckerDGA ℤ).vertexProj (kv0 ℤ))).symm hcomm0).hom.toFun
            ((restrictScalarsConeIso (tensorSwap B.toDGA (kroneckerDGA ℤ).toDGA)
                (dgExtMap (kroneckerZMap ℤ) (𝟙 U))).hom.toFun
              ((dgExtModule_cone_left_iso (kroneckerZMap ℤ) U).hom.toFun
                ((dgExtModule_swap_iso U (coneModule (kroneckerZMap ℤ))).hom.toFun
                  ((dgExtMap (𝟙 U) (coneInclusion (kroneckerZMap ℤ))).toFun z)))) =
          (coneInclusion (dgExtMap (𝟙 U) (kroneckerZMap ℤ))).toFun z
        change (dgExtModule_swap_iso U (coneModule (kroneckerZMap ℤ))).hom.toFun
            ((dgExtMap (𝟙 U) (coneInclusion (kroneckerZMap ℤ))).toFun z) =
          (dgExtMap (coneInclusion (kroneckerZMap ℤ)) (𝟙 U)).toFun w at hs1
        change (dgExtModule_cone_left_iso (kroneckerZMap ℤ) U).hom.toFun
            ((dgExtMap (coneInclusion (kroneckerZMap ℤ)) (𝟙 U)).toFun w) =
          (coneInclusion (dgExtMap (kroneckerZMap ℤ) (𝟙 U))).toFun w at hs2
        change (restrictScalarsConeIso (tensorSwap B.toDGA (kroneckerDGA ℤ).toDGA)
              (dgExtMap (kroneckerZMap ℤ) (𝟙 U))).hom.toFun
            ((coneInclusion (dgExtMap (kroneckerZMap ℤ) (𝟙 U))).toFun w) =
          (coneInclusion ((restrictScalarsFunctor (tensorSwap B.toDGA (kroneckerDGA ℤ).toDGA)).map
            (dgExtMap (kroneckerZMap ℤ) (𝟙 U)))).toFun w at hs3
        change (coneModuleIso (dgExtModule_swap_iso U ((kroneckerDGA ℤ).vertexProj (kv1 ℤ))).symm
              (dgExtModule_swap_iso U ((kroneckerDGA ℤ).vertexProj (kv0 ℤ))).symm hcomm0).hom.toFun
            ((coneInclusion ((restrictScalarsFunctor (tensorSwap B.toDGA (kroneckerDGA ℤ).toDGA)).map
              (dgExtMap (kroneckerZMap ℤ) (𝟙 U)))).toFun w) =
          (coneInclusion (dgExtMap (𝟙 U) (kroneckerZMap ℤ))).toFun
            ((dgExtModule_swap_iso U ((kroneckerDGA ℤ).vertexProj (kv0 ℤ))).inv.toFun w) at hs4
        exact (congrArg _ (congrArg _ (congrArg _ hs1))).trans
          ((congrArg _ (congrArg _ hs2)).trans
            ((congrArg _ hs3).trans
              (hs4.trans (congrArg (coneInclusion (dgExtMap (𝟙 U) (kroneckerZMap ℤ))).toFun hs5))))
      have h1 : ((dgExtModule_cone_right_iso U (kroneckerZMap ℤ)).inv.toFun
            ((coneInclusion (dgExtMap (𝟙 U) (kroneckerZMap ℤ))).toFun
              (ut U u (eW (kroneckerDGA ℤ) (kv0 ℤ))))) =
          extT U Z' u ((coneInclusion (kroneckerZMap ℤ)).toFun (eW (kroneckerDGA ℤ) (kv0 ℤ))) := by
        have hinv := congrArg (fun φ : dgExtModule U ((kroneckerDGA ℤ).vertexProj (kv0 ℤ)) ⟶ dgExtModule U Z' ↦
            φ.toFun (ut U u (eW (kroneckerDGA ℤ) (kv0 ℤ))))
          (show coneInclusion (dgExtMap (𝟙 U) (kroneckerZMap ℤ)) ≫
              (dgExtModule_cone_right_iso U (kroneckerZMap ℤ)).inv =
              dgExtMap (𝟙 U) (coneInclusion (kroneckerZMap ℤ)) by
            rw [← hcone_comm, Category.assoc, Iso.hom_inv_id, Category.comp_id])
        exact hinv
      -- Step B: `bcExtIso.inv (bcEl c (u ⊗ z)) = bcEl c u ⊗ z`.
      have h2 : ∀ z : Z'.M,
          (bcExtIso k U Z').inv.toFun
            ((restrictBCMap k (dgSmul c (baseChangeDGMod k (stabMark B U)))).toFun
              ((unitBC k (stabMark B U)).toFun (extT U Z' u z))) =
          extT U' Z' (gDG.toFun u) z := by
        intro z
        have hlhs : (restrictBCMap k (dgSmul c (baseChangeDGMod k (stabMark B U)))).toFun
              ((unitBC k (stabMark B U)).toFun (extT U Z' u z)) =
            bcEl k (stabMark B U) c (extT U Z' u z) := by
          apply BaseDGModCarrier.ext
          change c • ((1 : k) ⊗ₜ[ℤ] _) = c ⊗ₜ[ℤ] _
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        have hrhs : gDG.toFun u = bcEl k U c u := by
          apply BaseDGModCarrier.ext
          change c • ((1 : k) ⊗ₜ[ℤ] _) = c ⊗ₜ[ℤ] _
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [hlhs, hrhs]
        have hcancel := congrArg (fun φ : dgExtModule U' Z' ⟶ dgExtModule U' Z' ↦
            φ.toFun (extT U' Z' (bcEl k U c u) z)) (bcExtIso k U Z').hom_inv_id
        have hfwd : (bcExtIso k U Z').hom.toFun (extT U' Z' (bcEl k U c u) z) =
            bcEl k (stabMark B U) c (extT U Z' u z) := by
          exact bcExtLin_tmul k U Z' c u z
        rw [← hfwd]
        exact hcancel
      change (dgExtMap (𝟙 U') (kroneckerMarkResMap ℤ)).toFun
          ((bcExtIso k U Z').inv.toFun
            ((restrictBCMap k (dgSmul c (baseChangeDGMod k (stabMark B U)))).toFun
              ((unitBC k (stabMark B U)).toFun
                ((dgExtModule_cone_right_iso U (kroneckerZMap ℤ)).inv.toFun
                  ((coneInclusion (dgExtMap (𝟙 U) (kroneckerZMap ℤ))).toFun
                    (ut U u (eW (kroneckerDGA ℤ) (kv0 ℤ)))))))) = _
      rw [h1, h2]
      change extT U' Z (gDG.toFun u)
          ((kroneckerMarkResMap ℤ).toFun
            ((coneInclusion (kroneckerZMap ℤ)).toFun (eW (kroneckerDGA ℤ) (kv0 ℤ)))) = _
      rfl
    rw [hfwd_eq, (toDerivedCategory' B.toDGA).map_comp, Category.assoc]
    dsimp only [corner0Iso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
    rw [← Category.assoc ((toDerivedCategory' B.toDGA).map ((markCorner0 ℤ).cornerIso U').hom),
      ← (toDerivedCategory' B.toDGA).map_comp, Iso.hom_inv_id, (toDerivedCategory' B.toDGA).map_id,
      Category.id_comp]
    have hq0 : ∀ (q : ℤ) (hq : q = 0),
        (qShiftIso U' q).hom ≫
          ((shiftFunctorZero' (derivedCategory' B.toDGA) q hq).app
            ((toDerivedCategory' B.toDGA).obj U')).hom =
        (toDerivedCategory' B.toDGA).map
          ({ toFun := LinearMap.id
             map_smul := fun _ _ ↦ rfl
             map_grading := fun _ _ hx ↦ by simpa [hq] using hx
             map_d := LinearMap.ext fun _ ↦ by simp [hq] } :
            DifferentialGradedModule.shift U' q ⟶ U') := by
      rintro _ rfl
      have hq_eq : (qShiftIso U' 0).hom =
          ((toDerivedCategory' B.toDGA).commShiftIso 0).hom.app U' := by
        dsimp only [qShiftIso, dQShiftIso, Iso.trans_hom, toDerivedCategory']
        rw [Functor.commShiftIso_comp_hom_app, eqToIso.hom,
          ← eqToHom_map (quasiIsomorphisms' B.toDGA).Q
            (DifferentialGradedModule.quotient_obj_shift U' 0).symm]
        exact congrArg (· ≫ _) (congrArg (quasiIsomorphisms' B.toDGA).Q.map
          (DifferentialGradedModule.quotientShiftIso_hom_eq_eqToHom U' 0).symm)
      rw [hq_eq]
      simp only [shiftFunctorZero', NatIso.trans_app, Iso.trans_hom, eqToIso_refl]
      change ((toDerivedCategory' B.toDGA).commShiftIso 0).hom.app U' ≫
        𝟙 _ ≫ (shiftFunctorZero (derivedCategory' B.toDGA) ℤ).hom.app ((toDerivedCategory' B.toDGA).obj U') = _
      rw [Category.id_comp]
      have h0 := congrArg (fun e ↦ e.hom.app U') (Functor.commShiftIso_zero (toDerivedCategory' B.toDGA) ℤ)
      simp only [Functor.CommShift.isoZero_hom_app] at h0
      have h0' : ((toDerivedCategory' B.toDGA).commShiftIso 0).hom.app U' ≫
            (shiftFunctorZero (derivedCategory' B.toDGA) ℤ).hom.app ((toDerivedCategory' B.toDGA).obj U') =
          (toDerivedCategory' B.toDGA).map
            ((shiftFunctorZero (DifferentialGradedModule B.toDGA) ℤ).hom.app U') := by
        have := congrArg (fun f ↦ f ≫ (shiftFunctorZero (derivedCategory' B.toDGA) ℤ).hom.app
          ((toDerivedCategory' B.toDGA).obj U')) h0
        simpa [Category.assoc] using this
      rw [h0']
      congr 1
    rw [hq0 (-(markCorner0 ℤ).q) (by simp [markCorner0]), ← (toDerivedCategory' B.toDGA).map_comp]
    congr 1
  have hfun : (fun c : k ↦ (toDerivedCategory' (baseChangeDGA k B.toDGA)).map (dgSmul c (baseChangeDGMod k U))) =
      Φ ∘ (fun c : k ↦ (toDerivedCategory' (baseChangeDGA k BW.toDGA)).map
        (dgSmul c (baseChangeDGMod k (stabMark B U)))) :=
    funext fun c ↦ (hΦ c).symm
  rw [hfun] at hscalar
  exact ⟨Function.Injective.of_comp hscalar.1, fun y ↦ by
    obtain ⟨c, hc⟩ := hscalar.2 (Φ y)
    exact ⟨c, Φ.injective hc⟩⟩

end AdjBijections

/-! ## Scalar endomorphisms of the first mark -/

/-- Over the rationals and every prime field, the scalar map onto the
derived endomorphisms of the mark is bijective. -/
def ScalarMark (D : FiniteDirectedDGA ℤ) (Y : DifferentialGradedModule.{0, 0, 0} D.toDGA) : Prop :=
  Function.Bijective (fun c : ℚ ↦
    (toDerivedCategory' (baseChangeDGA ℚ D.toDGA)).map (dgSmul c (baseChangeDGMod ℚ Y))) ∧
  ∀ (p : ℕ) [Fact p.Prime], Function.Bijective (fun c : ZMod p ↦
    (toDerivedCategory' (baseChangeDGA (ZMod p) D.toDGA)).map
      (dgSmul c (baseChangeDGMod (ZMod p) Y)))

lemma ScalarMark.shift {D : FiniteDirectedDGA ℤ}
    {Y : DifferentialGradedModule.{0, 0, 0} D.toDGA} (h : ScalarMark D Y) (m : ℤ) :
    ScalarMark D (DifferentialGradedModule.shift Y m) :=
  ⟨scalarEnd_shift ℚ D Y m h.1, fun p _ ↦ scalarEnd_shift (ZMod p) D Y m (h.2 p)⟩

theorem strictOrbit_of_scalar
    (h : ∃ I : IntegralReturningOrbit, I.supJ < I.infP ∧ ScalarMark I.D I.P) :
    Nonempty StrictIntegralReturningOrbit := by
  obtain ⟨I, hgap, hr, hp⟩ := h
  exact ⟨⟨I, hgap, hr, hp⟩⟩

/-- `StabOrbitData` enriched with scalar derived endomorphisms of `U 0` over `ℚ` and every `ZMod p`. -/
structure StrictStabOrbitData extends StabOrbitData where
  rationalScalarEnd : Function.Bijective (fun c : ℚ ↦
    (toDerivedCategory' (baseChangeDGA ℚ B.toDGA)).map (dgSmul c (baseChangeDGMod ℚ (U 0))))
  primeScalarEnd : ∀ (p : ℕ) [Fact p.Prime], Function.Bijective (fun c : ZMod p ↦
    (toDerivedCategory' (baseChangeDGA (ZMod p) B.toDGA)).map
      (dgSmul c (baseChangeDGMod (ZMod p) (U 0))))

namespace StrictStabOrbitData

/-- Construct a `StrictIntegralReturningOrbit` from `StrictStabOrbitData`. -/
theorem exists_strictIntegralReturningOrbit (S : StrictStabOrbitData) :
    Nonempty StrictIntegralReturningOrbit := by
  refine strictOrbit_of_scalar (S.toStabOrbitData.exists_returningOrbit ScalarMark ?_)
  intro m
  apply ScalarMark.shift
  exact ⟨stabMark_scalarEnd ℚ (S.hU 0) (S.rational.self 1 (by decide))
      (S.rational.self 2 (by decide)) S.rationalScalarEnd,
    fun p _ ↦ stabMark_scalarEnd (ZMod p) (S.hU 0) ((S.prime p).self 1 (by decide))
      ((S.prime p).self 2 (by decide)) (S.primeScalarEnd p)⟩

end StrictStabOrbitData

end IntegralARC.Kernel
