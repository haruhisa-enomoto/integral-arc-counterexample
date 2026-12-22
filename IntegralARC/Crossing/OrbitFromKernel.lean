/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Crossing.Fibres
public import IntegralARC.Kernel.StrictPairEndpoint

/-! # The returning orbit of the crossing pair kernel

For finite vertex-cell resolutions of the crossing graph modules, the
fieldwise Hom computation supplies the strict orbit conditions and scalar
endomorphisms. A stabilized pair kernel then gives the returning orbit.
-/

@[expose] public noncomputable section

namespace IntegralARC.Crossing

open CategoryTheory CategoryTheory.Limits IntegralARC IntegralARC.Kernel IntegralARC.Lift
  IntegralARC.Line
open DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule
  DifferentialGraded.Bimodule
open scoped TensorProduct

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

private lemma pairKernel_constShift {R : Type} [CommRing R] {A : FiniteDirectedDGA R}
    {Y : ℕ → DifferentialGradedModule.{0, 0, 0} A.toDGA} (s : ℤ)
    (h : PairKernel A Y (fun n ↦ Y (n + 1))) :
    PairKernel A (fun n ↦ DifferentialGradedModule.shift (Y n) s)
      (fun n ↦ DifferentialGradedModule.shift (Y (n + 1)) s) := by
  obtain ⟨K, hK, hKe⟩ := h
  let _ : (rHomOf K).CommShift ℤ :=
    (derivedTensorFunctor_adj_derivedHomFunctor (bimOf K)).rightAdjointCommShift ℤ
  refine ⟨K, hK, fun n ↦ ?_⟩
  obtain ⟨⟨eBack⟩, ⟨eAdv⟩⟩ := hKe n
  exact
    ⟨⟨(derivedTensorFunctor (bimOf K)).mapIso (qShiftIso (Y (n + 1)) s) ≪≫
        ((derivedTensorFunctor (bimOf K)).commShiftIso s).app _ ≪≫
        (CategoryTheory.shiftFunctor _ s).mapIso eBack ≪≫
        (qShiftIso (Y n) s).symm⟩,
     ⟨(rHomOf K).mapIso (qShiftIso (Y n) s) ≪≫
        ((rHomOf K).commShiftIso s).app _ ≪≫
        (CategoryTheory.shiftFunctor _ s).mapIso eAdv ≪≫
        (qShiftIso (Y (n + 1)) s).symm⟩⟩

private lemma isIso_map_shiftFunctor {R : Type} [CommRing R] {A : DifferentialGradedAlgebra.{0, 0} R}
    {X Y : DifferentialGradedModule.{0, 0, 0} A} (f : X ⟶ Y) (s : ℤ)
    [IsIso ((toDerivedCategory' A).map f)] :
    IsIso ((toDerivedCategory' A).map ((DifferentialGradedModule.shiftFunctor A s).map f)) := by
  let eX := ((toDerivedCategory' A).commShiftIso s).app X
  let eY := ((toDerivedCategory' A).commShiftIso s).app Y
  have hnat := ((toDerivedCategory' A).commShiftIso s).hom.naturality f
  have heq : (toDerivedCategory' A).map ((DifferentialGradedModule.shiftFunctor A s).map f) =
      eX.hom ≫ (CategoryTheory.shiftFunctor _ s).map ((toDerivedCategory' A).map f) ≫ eY.inv := by
    change _ = eX.hom ≫ _ ≫ eY.inv
    have h' : (toDerivedCategory' A).map ((DifferentialGradedModule.shiftFunctor A s).map f) ≫
        eY.hom = eX.hom ≫ (CategoryTheory.shiftFunctor _ s).map ((toDerivedCategory' A).map f) := hnat
    rw [← Category.assoc, ← h', Category.assoc, eY.hom_inv_id]
    exact (Category.comp_id _).symm
  rw [heq]
  infer_instance

private lemma fieldMarkConditions_constShift {k : Type} [Field k] {D : FiniteDirectedDGA ℤ}
    {Y : ℕ → DifferentialGradedModule.{0, 0, 0} D.toDGA} (s : ℤ)
    (h : FieldMarkConditions k D Y) :
    FieldMarkConditions k D (fun n ↦ DifferentialGradedModule.shift (Y n) s) := by
  have hs := h.shift s 0
  have heq : (fun n : ℕ ↦ DifferentialGradedModule.shift (Y n) (s - (n : ℤ) * 0)) =
      (fun n : ℕ ↦ DifferentialGradedModule.shift (Y n) s) := by
    funext n; simp
  rwa [heq] at hs

/-- Given any family of finite vertex-cell resolutions `U n ⟶ crossingGraphMod ℤ n` and a
stabilized finite `PairKernel` on `crossingFD ℤ ⊗ kroneckerDGA ℤ` relating `U n ⊠ Z'_W` to
`U (n + 1) ⊠ Z'_W`, produces a `StrictIntegralReturningOrbit`. -/
theorem exists_strictOrbit_of_crossingPairKernel
    (U : ℕ → DifferentialGradedModule.{0, 0, 0} (crossingFD ℤ).toDGA)
    (hU : ∀ n, (crossingFD ℤ).HasFiniteVertexCell (U n))
    (qU : ∀ n, U n ⟶ crossingGraphMod ℤ n)
    (hqU : ∀ n, QuasiIso ((forgetToCochainComplex (crossingFD ℤ).toDGA).map (qU n)))
    (hk : PairKernel ((crossingFD ℤ).tensorFD (kroneckerDGA ℤ))
      (fun n ↦ dgExtModule (U n) (kroneckerMarkRes ℤ))
      (fun n ↦ dgExtModule (U (n + 1)) (kroneckerMarkRes ℤ))) :
    Nonempty StrictIntegralReturningOrbit := by
  let B := crossingFD ℤ
  let A := stabFD B
  let Y : ℕ → DifferentialGradedModule.{0, 0, 0} A.toDGA := fun n ↦ stabMark B (U n)
  let X : ℕ → DifferentialGradedModule.{0, 0, 0} A.toDGA :=
    fun n ↦ DifferentialGradedModule.shift (Y n) 2
  have hYcell : ∀ n, A.HasFiniteVertexCell (Y n) :=
    fun n ↦ hasFiniteVertexCell_dgExtModule B (kroneckerDGA ℤ) (hU n) (kroneckerMarkRes_cell ℤ)
  have hXcell : ∀ n, A.HasFiniteVertexCell (X n) := fun n ↦ (hYcell n).shift 2
  have hK : PairKernel A X (fun n ↦ X (n + 1)) := pairKernel_constShift 2 hk
  have hn : ∀ n, ∃ (M : DifferentialGradedModule.{0, 0, 0} A.toDGA) (q : X n ⟶ M),
      Module.Finite ℤ M.M ∧ A.IsNonposMod M ∧ IsIso ((toDerivedCategory' A.toDGA).map q) := by
    intro n
    let M₀ : DifferentialGradedModule.{0, 0, 0} A.toDGA :=
      dgExtModule (crossingGraphMod ℤ n) (kroneckerMark ℤ)
    let M : DifferentialGradedModule.{0, 0, 0} A.toDGA := DifferentialGradedModule.shift M₀ 2
    let q₀ : Y n ⟶ M₀ := dgExtMap (qU n) (kroneckerMarkResMap ℤ)
    let q : X n ⟶ M := (DifferentialGradedModule.shiftFunctor A.toDGA 2).map q₀
    have hMfin : Module.Finite ℤ M.M := by
      let _ := (crossingGraphMod ℤ n).module
      let _ := (kroneckerMark ℤ).module
      have : Module.Finite ℤ (crossingGraphMod ℤ n).M := (crossingGraphMod_free_finite_int n).2.1
      have : Module.Finite ℤ (kroneckerMark ℤ).M := (kroneckerMark_free_finite ℤ).2
      exact Module.Finite.tensorProduct ℤ (crossingGraphMod ℤ n).M (kroneckerMark ℤ).M
    have hMnp : A.IsNonposMod M := by
      intro p hp
      exact dgExt_grading_eq_bot (a := 0) (b := 2) (c := -2) (d := 0)
        (crossingGraphMod ℤ n) (kroneckerMark ℤ)
        (fun r hr ↦ crossingGraphMod_grading_eq_bot ℤ n hr)
        kroneckerMark_bounded (p + 2) (Or.inr (by omega))
    have hq1 : IsIso ((toDerivedCategory' A.toDGA).map
        (dgExtMap (𝟙 (U n)) (kroneckerMarkResMap ℤ) :
          (Y n : DifferentialGradedModule.{0, 0, 0} A.toDGA) ⟶
            dgExtModule (U n) (kroneckerMark ℤ))) :=
      isIso_Q_map_dgExtMap_right_of_flat B (U n) (kroneckerMarkResMap ℤ)
        (inferInstanceAs (IsIso ((toDerivedCategory' (kroneckerDGA ℤ).toDGA).map
          (kroneckerMarkResMap ℤ))))
        (extFlat_of_cell (kroneckerDGA ℤ) (kroneckerMarkRes_cell ℤ))
        (extFlat_kroneckerMark _)
    have hq2 : IsIso ((toDerivedCategory' A.toDGA).map
        (dgExtMap (qU n) (𝟙 (kroneckerMark ℤ)) :
          (dgExtModule (U n) (kroneckerMark ℤ) : DifferentialGradedModule.{0, 0, 0} A.toDGA) ⟶
            M₀)) :=
      isIso_Q_map_dgExtMap_left_of_flat (qU n)
        ((isIso_q_map_toHomotopyCategory_map_iff _ _).mpr (hqU n))
        (kroneckerMark ℤ) (extFlat_kroneckerMark _)
    have hq₀_eq : q₀ =
        (dgExtMap (𝟙 (U n)) (kroneckerMarkResMap ℤ) :
          (Y n : DifferentialGradedModule.{0, 0, 0} A.toDGA) ⟶
            dgExtModule (U n) (kroneckerMark ℤ)) ≫
        (dgExtMap (qU n) (𝟙 (kroneckerMark ℤ)) :
          (dgExtModule (U n) (kroneckerMark ℤ) : DifferentialGradedModule.{0, 0, 0} A.toDGA) ⟶
            M₀) := by
      change dgExtMap (qU n) (kroneckerMarkResMap ℤ) =
        dgExtMap (𝟙 (U n)) (kroneckerMarkResMap ℤ) ≫ dgExtMap (qU n) (𝟙 (kroneckerMark ℤ))
      rw [← dgExtMap_comp, Category.id_comp, Category.comp_id]
    have hq₀ : IsIso ((toDerivedCategory' A.toDGA).map q₀) := by
      let f₁ : Y n ⟶ dgExtModule (U n) (kroneckerMark ℤ) :=
        dgExtMap (𝟙 (U n)) (kroneckerMarkResMap ℤ)
      let f₂ : (dgExtModule (U n) (kroneckerMark ℤ) : DifferentialGradedModule.{0, 0, 0} A.toDGA) ⟶
          M₀ := dgExtMap (qU n) (𝟙 (kroneckerMark ℤ))
      have heq : q₀ = f₁ ≫ f₂ := hq₀_eq
      rw [heq, (toDerivedCategory' A.toDGA).map_comp f₁ f₂]
      exact IsIso.comp_isIso
    exact ⟨M, q, hMfin, hMnp, isIso_map_shiftFunctor q₀ 2⟩
  have hFMC : ∀ (k : Type) [Field k], FieldMarkConditions k A X := fun k _ ↦
    fieldMarkConditions_constShift 2
      ((crossingGraphRes_fieldMarkConditions k U hU qU hqU).stab hU)
  have hSc : ∀ (k : Type) [Field k], Function.Bijective (fun c : k ↦
      (toDerivedCategory' (baseChangeDGA k A.toDGA)).map (dgSmul c (baseChangeDGMod k (X 0)))) :=
    fun k _ ↦ by
      have hf := crossingGraphRes_fieldMarkConditions k U hU qU hqU
      exact scalarEnd_shift k A (Y 0) 2
        (stabMark_scalarEnd k (hU 0) (hf.self 1 (by omega)) (hf.self 2 (by omega))
          (crossingGraphRes_scalarEnd_bijective k 0 (U 0) (hU 0) (qU 0) (hqU 0)))
  exact PairKernel.exists_strictIntegralReturningOrbit hK hXcell hn
    (hFMC ℚ) (fun p _ ↦ hFMC (ZMod p)) (hSc ℚ) (fun p _ ↦ hSc (ZMod p))

end IntegralARC.Crossing
