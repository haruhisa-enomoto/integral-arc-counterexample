/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Kernel.PairEndpoint
public import IntegralARC.Kernel.StrictStab

/-! # Strict endpoint for a finite pair kernel (Theorem A and Corollary B)

Upgrades `PairKernel.exists_returningOrbit` (which regrades an arbitrary finite directed integral DG
algebra `A` to `A.nonposRegrade` and constructs a `ShiftOrbitData`) to produce a full
`StrictIntegralReturningOrbit` whenever `baseChangeDGMod k (X 0)` has scalar derived endomorphisms
over `k = ℚ` and every prime field `k = ZMod p`.
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory CategoryTheory.Limits IntegralARC IntegralARC.Lift IntegralARC.Line
open DifferentialGraded DifferentialGradedModule DifferentialGradedAlgebra DifferentialGraded.Bimodule

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

/-- Transport scalar derived endomorphisms along an isomorphism between finite-cell DG modules. -/
theorem scalarEnd_of_iso (k : Type) [Field k] {B : FiniteDirectedDGA ℤ}
    {X Y : DifferentialGradedModule.{0, 0, 0} B.toDGA}
    (hXcell : B.HasFiniteVertexCell X)
    (e : fMark k B X ≅ fMark k B Y)
    (hX : Function.Bijective (fun c : k ↦
      (toDerivedCategory' (baseChangeDGA k B.toDGA)).map (dgSmul c (baseChangeDGMod k X)))) :
    Function.Bijective (fun c : k ↦
      (toDerivedCategory' (baseChangeDGA k B.toDGA)).map (dgSmul c (baseChangeDGMod k Y))) := by
  let Ak := baseChangeDGA k B.toDGA
  let Q := toDerivedCategory' Ak
  have hXo : (acyclic' Ak).leftOrthogonal ((toHomotopyCategory Ak).obj (baseChangeDGMod k X)) :=
    (baseChangeDGMod_hasFiniteVertexCell k B hXcell).leftOrthogonal_acyclic
  let conj : (fMark k B Y ⟶ fMark k B Y) ≃ (fMark k B X ⟶ fMark k B X) :=
    Iso.homCongr e.symm e.symm
  have hcomm : ∀ c : k, conj (Q.map (dgSmul c (baseChangeDGMod k Y))) =
      Q.map (dgSmul c (baseChangeDGMod k X)) := by
    intro c
    change e.hom ≫ Q.map (dgSmul c (baseChangeDGMod k Y)) ≫ e.inv = _
    obtain ⟨f, hf⟩ := exists_map_eq hXo e.hom
    have hf' : Q.map f = e.hom := hf
    have hnat : f ≫ dgSmul c (baseChangeDGMod k Y) = dgSmul c (baseChangeDGMod k X) ≫ f := by
      apply DifferentialGradedModule.Hom.ext; apply LinearMap.ext; intro u
      exact (f.toFun.map_smul c u).symm
    calc e.hom ≫ Q.map (dgSmul c (baseChangeDGMod k Y)) ≫ e.inv
        = (Q.map f ≫ Q.map (dgSmul c (baseChangeDGMod k Y))) ≫ e.inv := by
          rw [hf', Category.assoc]
      _ = Q.map (f ≫ dgSmul c (baseChangeDGMod k Y)) ≫ e.inv := by rw [← Q.map_comp]
      _ = Q.map (dgSmul c (baseChangeDGMod k X) ≫ f) ≫ e.inv := by rw [hnat]
      _ = Q.map (dgSmul c (baseChangeDGMod k X)) ≫ Q.map f ≫ e.inv := by
          rw [Q.map_comp, Category.assoc]
      _ = Q.map (dgSmul c (baseChangeDGMod k X)) := by
          rw [hf', e.hom_inv_id, Category.comp_id]
  have hcomp : (fun c : k ↦ Q.map (dgSmul c (baseChangeDGMod k X))) =
      conj ∘ (fun c : k ↦ Q.map (dgSmul c (baseChangeDGMod k Y))) :=
    funext fun c ↦ (hcomm c).symm
  rw [hcomp] at hX
  exact ⟨Function.Injective.of_comp hX.1, fun y ↦ by
    obtain ⟨c, hc⟩ := hX.2 (conj y)
    exact ⟨c, conj.injective hc⟩⟩

/-- Scalar derived endomorphisms survive even vertex-shift regrading. -/
theorem scalarEnd_regrade (k : Type) [Field k] {D : FiniteDirectedDGA ℤ}
    (s : Fin D.numVertices → ℤ) {X : DifferentialGradedModule.{0, 0, 0} D.toDGA}
    (hX : D.HasFiniteVertexCell X)
    (hX' : (D.regradeEven s).HasFiniteVertexCell (D.regradeEvenMod s X))
    (hscalar : Function.Bijective (fun c : k ↦
      (toDerivedCategory' (baseChangeDGA k D.toDGA)).map (dgSmul c (baseChangeDGMod k X)))) :
    Function.Bijective (fun c : k ↦
      (toDerivedCategory' (baseChangeDGA k (D.regradeEven s).toDGA)).map
        (dgSmul c (baseChangeDGMod k (D.regradeEvenMod s X)))) := by
  let Ds := D.regradeEven s
  let Xs := D.regradeEvenMod s X
  let N := restrictBC k (baseChangeDGMod k X)
  let Ns := D.regradeEvenMod s N
  let H := toHomotopyCategory D.toDGA
  let Hs := toHomotopyCategory Ds.toDGA
  let Q := (quasiIsomorphisms' D.toDGA).Q
  let Qs := (quasiIsomorphisms' Ds.toDGA).Q
  have hXo : (acyclic' D.toDGA).leftOrthogonal (H.obj X) := hX.leftOrthogonal_acyclic
  have hXso : (acyclic' Ds.toDGA).leftOrthogonal (Hs.obj Xs) := hX'.leftOrthogonal_acyclic
  let e1 := restrictBCHomEquiv k D hX (baseChangeDGMod k X)
  let e2 := (Equiv.ofBijective Q.map (bijective_q_map_of_leftOrthogonal hXo (H.obj N))).symm
  let e3 := FiniteDirectedDGA.regradeHomotopyHomEquiv (A := D) (s := s) X N
  let e4 := Equiv.ofBijective Qs.map (bijective_q_map_of_leftOrthogonal hXso (Hs.obj Ns))
  let e5 := Iso.homCongr (Iso.refl ((toDerivedCategory' Ds.toDGA).obj Xs))
    ((toDerivedCategory' Ds.toDGA).mapIso (D.regradeBCIso k s X)).symm
  let e6 := (restrictBCHomEquiv k Ds hX' (baseChangeDGMod k Xs)).symm
  let Φ := e1.trans (e2.trans (e3.trans (e4.trans (e5.trans e6))))
  have hΦ : ∀ c : k,
      Φ ((toDerivedCategory' (baseChangeDGA k D.toDGA)).map (dgSmul c (baseChangeDGMod k X))) =
        (toDerivedCategory' (baseChangeDGA k Ds.toDGA)).map (dgSmul c (baseChangeDGMod k Xs)) := by
    intro c
    apply (restrictBCHomEquiv k Ds hX' (baseChangeDGMod k Xs)).injective
    dsimp only [Φ, e1, e2, e3, e4, e5, e6, Equiv.trans_apply]
    rw [Equiv.apply_symm_apply, restrictBCHomEquiv_map, restrictBCHomEquiv_map]
    have hq : (Equiv.ofBijective Q.map (bijective_q_map_of_leftOrthogonal hXo (H.obj N))).symm
        ((toDerivedCategory' D.toDGA).map
          (unitBC k X ≫ restrictBCMap k (dgSmul c (baseChangeDGMod k X)))) =
        H.map (unitBC k X ≫ restrictBCMap k (dgSmul c (baseChangeDGMod k X))) :=
      (Equiv.symm_apply_eq _).mpr rfl
    rw [hq]
    change 𝟙 _ ≫ Qs.map (e3 (H.map (unitBC k X ≫ restrictBCMap k (dgSmul c (baseChangeDGMod k X))))) ≫
        (toDerivedCategory' Ds.toDGA).map (D.regradeBCIso k s X).inv =
      (toDerivedCategory' Ds.toDGA).map
        (unitBC k Xs ≫ restrictBCMap k (dgSmul c (baseChangeDGMod k Xs)))
    rw [Category.id_comp]
    let f1 : Xs ⟶ Ns := (D.regradeEvenFunctor s).map
      (unitBC k X ≫ restrictBCMap k (dgSmul c (baseChangeDGMod k X)))
    let f2 : Ns ⟶ restrictBC k (baseChangeDGMod k Xs) := (D.regradeBCIso k s X).inv
    have he3 : (toDerivedCategory' Ds.toDGA).map f1 =
        Qs.map (e3 (H.map (unitBC k X ≫ restrictBCMap k (dgSmul c (baseChangeDGMod k X))))) := rfl
    refine (congrArg (· ≫ (toDerivedCategory' Ds.toDGA).map f2) he3.symm).trans ?_
    rw [← (toDerivedCategory' Ds.toDGA).map_comp]
    congr 1
    apply (cancel_mono (D.regradeBCIso k s X).hom).mp
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl
  rw [show (fun c : k ↦ (toDerivedCategory' (baseChangeDGA k Ds.toDGA)).map
      (dgSmul c (baseChangeDGMod k Xs))) =
      Φ ∘ (fun c : k ↦ (toDerivedCategory' (baseChangeDGA k D.toDGA)).map
        (dgSmul c (baseChangeDGMod k X))) from funext fun c ↦ (hΦ c).symm]
  exact Φ.bijective.comp hscalar

/-- **From a finite pair kernel with scalar derived endomorphisms to `StrictIntegralReturningOrbit`.** -/
theorem PairKernel.exists_strictIntegralReturningOrbit {A : FiniteDirectedDGA ℤ}
    {X : ℕ → DifferentialGradedModule.{0, 0, 0} A.toDGA}
    (h : PairKernel A X (fun n ↦ X (n + 1)))
    (hX : ∀ n, A.HasFiniteVertexCell (X n))
    (hn : ∀ n, ∃ (M : DifferentialGradedModule.{0, 0, 0} A.toDGA) (q : X n ⟶ M),
      Module.Finite ℤ M.M ∧ A.IsNonposMod M ∧ IsIso ((toDerivedCategory' A.toDGA).map q))
    (hr : FieldMarkConditions ℚ A X)
    (hp : ∀ p : ℕ, [Fact p.Prime] → FieldMarkConditions (ZMod p) A X)
    (hrS : Function.Bijective (fun c : ℚ ↦
      (toDerivedCategory' (baseChangeDGA ℚ A.toDGA)).map (dgSmul c (baseChangeDGMod ℚ (X 0)))))
    (hpS : ∀ p : ℕ, [Fact p.Prime] → Function.Bijective (fun c : ZMod p ↦
      (toDerivedCategory' (baseChangeDGA (ZMod p) A.toDGA)).map
        (dgSmul c (baseChangeDGMod (ZMod p) (X 0))))) :
    Nonempty StrictIntegralReturningOrbit := by
  refine strictOrbit_of_scalar (h.exists_returningOrbit hX ?_ hr hp ScalarMark ?_)
  · intro n
    obtain ⟨M, q, hf, hM, hq⟩ := hn n
    exact ⟨M, q, finite_int_congr _ _ hf, hM, hq⟩
  intro Y hY w m
  apply ScalarMark.shift
  let B := A.nonposRegrade
  let V := fun n ↦ A.regradeEvenMod A.nonposShift (X n)
  have hV (n : ℕ) : B.HasFiniteVertexCell (V n) := (hX n).regrade A _
  have hErat : fMark ℚ B (V 0) ≅ fMark ℚ B Y :=
    (bcDerivedIso ℚ bcQuasi_rat hY.leftOrthogonal_acyclic
      (torsionFreeDG_of_cell B hY) (torsionFreeDG_of_cell B (hV 0)) w).symm
  have hEp : ∀ (p : ℕ) [Fact p.Prime], fMark (ZMod p) B (V 0) ≅ fMark (ZMod p) B Y :=
    fun p _ ↦ (bcDerivedIso (ZMod p) (bcQuasi_zmod p) hY.leftOrthogonal_acyclic
      (torsionFreeDG_of_cell B hY) (torsionFreeDG_of_cell B (hV 0)) w).symm
  exact ⟨scalarEnd_of_iso ℚ (hV 0) hErat (scalarEnd_regrade ℚ A.nonposShift (hX 0) (hV 0) hrS),
    fun p _ ↦ scalarEnd_of_iso (ZMod p) (hV 0) (hEp p)
      (scalarEnd_regrade (ZMod p) A.nonposShift (hX 0) (hV 0) (hpS p))⟩

end IntegralARC.Kernel
