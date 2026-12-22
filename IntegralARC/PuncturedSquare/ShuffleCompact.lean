/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Kernel.ShuffleDrinCompact
public import IntegralARC.Kernel.AntiLocalization
public import IntegralARC.PuncturedSquare.ShuffleLoc
public import IntegralARC.PuncturedSquare.Localization

/-! # Compact localization and comparison for the punctured-square shuffle DG algebras

Specializes `IntegralARC.Kernel.ShuffleDGA2` and `IntegralARC.Kernel.ShuffleDrinCompact` to the
punctured square `C = puncturedSquareFD R` and the shuffle localizations `psShuffleU R` and
`psShuffleV R` over any commutative ring `R : Type`.

## Main results

1. `psShuffleUBasis`, `psShuffleVBasis`, `psShuffleUBasis_idem`, `psShuffleVBasis_idem`:
   64-vertex homogeneous graded bases of `psShuffleU R` and `psShuffleV R` matching the images of
   the vertex idempotents of `puncturedSquareFD R`.
2. `psShuffleBase`, `psToShuffleBase`, `shuffleBaseToPS`, `shuffleBaseToPS_comp`,
   `psToShuffleBase_comp`: strict DG algebra isomorphism
   `puncturedSquareFD R ≅ shuffleDGA2 (p1QD R true) (p1QD R true)`.
3. `isHomologicalEpi_psShuffleUHom`, `isHomologicalEpi_psShuffleVHom`,
   `psShuffleUHom_compactLocalization`, `psShuffleVHom_compactLocalization`,
   `exists_derivedRestriction_psShuffleU_iso_iff`, `exists_derivedRestriction_psShuffleV_iso_iff`:
   two-step factorization of `psShuffleUHom R` and `psShuffleVHom R` into compact localizations
   (and strict isomorphisms), together with the exact essential-image characterization.
4. `psLocToShuffleU`, `psLocToShuffleU_comp`, `psLocToShuffleU_bijective_cohomologyMap`,
   `psLocToShuffleU_equiv` (and the `V` counterparts), `psShuffleUHom_compactLocalization_opp`,
   `psShuffleVHom_compactLocalization_opp`, `exists_psGraphMod_shuffleU_iso`,
   `exists_psGraphMod_succ_shuffleV_iso`: comparison quasi-isomorphisms from `psLocU` / `psLocV`
   to `psShuffleU` / `psShuffleV`, opposite-side compact localization, and lifting of graph modules.
5. `psShuffleUHom_inclD_tmul`, `psShuffleVHom_inclD_tmul`, `psShuffleU_idem`, `psShuffleV_idem`:
   convenience helpers for `psInclD` pure tensors and vertex idempotents.
-/

@[expose] public noncomputable section

namespace IntegralARC.PuncturedSquare

open CategoryTheory DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule
  DifferentialGraded.Bimodule MulOpposite TauCeti TauCeti.PathAlgebra
  IntegralARC.Lift IntegralARC.Kernel IntegralARC.ProjectiveLine
open scoped BigOperators TensorProduct GradedTensorProduct DirectSum

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

set_option backward.isDefEq.respectTransparency false

local instance (priority := high) psSCAlgModHigh {R : Type 0} [CommRing R]
    (A : DifferentialGradedAlgebra.{0, 0} R) : Module R A.A := A.isAlg.toModule

local instance (priority := high) psSCModHigh {R : Type 0} [CommRing R]
    {A : DifferentialGradedAlgebra.{0, 0} R} (M : DifferentialGradedModule.{0, 0, 0} A) :
    Module R M.M := M.module

/-! ## Section 1: Graded vertex bases of `psShuffleU` and `psShuffleV` -/

section Bases

/-- Homogeneous vertex-cut `R`-basis of a single-quiver `shuffleDGA D isPin hpf`. -/
def psShuffleDiagBasis {R : Type} [CommRing R] {n : ℕ} [Q : Quiver.{0} (Fin n)]
    (D : QuiverDGData R (n := n)) (isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool)
    (hpf : ∀ {i j : Fin n} (e : Q.Hom i j), IsPinFree isPin (D.boundary e)) :
    GradedVertexBasis (shuffleDGA D isPin hpf) (n * n) (ShuffleIdx isPin) where
  idem k := Finsupp.single (shuffleNil isPin (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) 1
  idem_mem k := by
    have h := single_mem_shuffleGrading (D := D) (isPin := isPin)
      (shuffleNil isPin (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) (1 : R)
    change Finsupp.single _ 1 ∈ shuffleGrading D isPin 0
    simpa [shuffleDeg, shuffleNil] using h
  idem_mul u v := by
    change shuffleMulBil D isPin _ _ = _
    rw [shuffleMulBil_single D isPin, shuffleMulIdx]
    simp only [shuffleNil, List.nil_append, Quiver.Path.addWeight_nil, mul_zero,
      Int.negOnePow_zero, Units.val_one, one_zsmul]
    set pu := finProdFinEquiv.symm u
    set pv := finProdFinEquiv.symm v
    by_cases h1 : pv.1 = pu.1
    · by_cases h2 : pv.2 = pu.2
      · have huv : u = v := finProdFinEquiv.symm.injective (Prod.ext h1.symm h2.symm)
        subst huv
        rw [if_pos rfl, ofPath_mul_ofPath_of_comp, ofPath_mul_ofPath_of_comp,
          Quiver.Path.comp_nil, Quiver.Path.comp_nil]
        exact embedShuffle_ofPath [] _ _ ⟨rfl, rfl⟩
      · have huv : u ≠ v := fun h ↦ h2 (congrArg (fun x ↦ (finProdFinEquiv.symm x).2) h.symm)
        rw [ite_eq_right (fun h ↦ absurd h huv),
          ofPath_mul_ofPath_of_not_composable (k := R)
            (x := (⟨pu.2, pu.2, .nil⟩ : TauCeti.Quiver.TotalPath (Fin n)))
            (y := ⟨pv.2, pv.2, .nil⟩) h2, map_zero]
    · have huv : u ≠ v := fun h ↦ h1 (congrArg (fun x ↦ (finProdFinEquiv.symm x).1) h.symm)
      rw [ite_eq_right (fun h ↦ absurd h huv), ofPath_mul_ofPath_of_not_composable h1,
        map_zero, LinearMap.zero_apply]
  idem_d k := by
    change shuffleD D isPin _ = 0
    rw [shuffleD_single D isPin, shuffleDIdx]
    simp [shuffleNil, ← vertexIdempotent_eq_ofPath]
  idem_sum := by
    change ∑ k : Fin (n * n), _ = shuffleOne R isPin
    rw [shuffleOne, ← Fintype.sum_prod_type']
    exact Fintype.sum_equiv finProdFinEquiv.symm _ _ fun _ ↦ rfl
  basis := Finsupp.basisSingleOne
  bDeg := shuffleDeg D isPin
  bLeft s := finProdFinEquiv (s.1.2.1.2.1, s.1.2.2.2.1)
  bRight s := finProdFinEquiv (s.1.2.1.1, s.1.2.2.1)
  basis_mem s := single_mem_shuffleGrading s 1
  basis_left s := by
    change shuffleMulBil D isPin (Finsupp.single _ 1) (Finsupp.single s 1) = Finsupp.single s 1
    rw [shuffleMulBil_single D isPin, shuffleMulIdx]
    simp only [Equiv.symm_apply_apply, shuffleNil, List.nil_append, Quiver.Path.addWeight_nil,
      zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul, ← vertexIdempotent_eq_ofPath]
    rcases s with ⟨⟨w, ⟨i₁, j₁, p⟩, ⟨i₂, j₂, q⟩⟩, hp, hq⟩
    simp only [vertexIdempotent_mul_ofPath]
    exact embedShuffle_ofPath w ⟨i₁, j₁, p⟩ ⟨i₂, j₂, q⟩ ⟨hp, hq⟩
  basis_right s := by
    change shuffleMulBil D isPin (Finsupp.single s 1) (Finsupp.single _ 1) = Finsupp.single s 1
    rw [shuffleMulBil_single D isPin, shuffleMulIdx]
    simp only [Equiv.symm_apply_apply, shuffleNil, List.append_nil, Quiver.Path.addWeight_nil,
      mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul, ← vertexIdempotent_eq_ofPath]
    rcases s with ⟨⟨w, ⟨i₁, j₁, p⟩, ⟨i₂, j₂, q⟩⟩, hp, hq⟩
    simp only [ofPath_mul_vertexIdempotent]
    exact embedShuffle_ofPath w ⟨i₁, j₁, p⟩ ⟨i₂, j₂, q⟩ ⟨hp, hq⟩

variable (R : Type) [CommRing R]

/-- 64-vertex homogeneous graded basis of `psShuffleU R`. -/
def psShuffleUBasis :
    GradedVertexBasis (psShuffleU R) 64
      (@ShuffleIdx 8 (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true))
        (p1DrinUIsPin R)) :=
  @psShuffleDiagBasis R _ 8
    (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true))
    (p1DrinUData R) (p1DrinUIsPin R) (p1DrinU_pinFree R)

/-- 64-vertex homogeneous graded basis of `psShuffleV R`. -/
def psShuffleVBasis :
    GradedVertexBasis (psShuffleV R) 64
      (@ShuffleIdx 8
        (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true))
        (p1DrinVIsPin R)) :=
  @psShuffleDiagBasis R _ 8
    (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true))
    (p1DrinVData R) (p1DrinVIsPin R) (p1DrinV_pinFree R)

/-- The vertex idempotents of `psShuffleUBasis R` match the images of `(puncturedSquareFD R).idem`. -/
lemma psShuffleUBasis_idem (v : Fin 64) :
    (psShuffleUBasis R).idem v =
      (psShuffleUHom R).toAlgebraHom ((puncturedSquareFD R).idem (v : Fin (puncturedSquareFD R).numVertices)) := by
  let p : Fin 8 × Fin 8 := finProdFinEquiv.symm v
  have h := psShuffleUHom_idem R p.1 p.2
  rw [show finProdFinEquiv p = v from Equiv.apply_symm_apply _ v] at h
  exact h.symm

/-- The vertex idempotents of `psShuffleVBasis R` match the images of `(puncturedSquareFD R).idem`. -/
lemma psShuffleVBasis_idem (v : Fin 64) :
    (psShuffleVBasis R).idem v =
      (psShuffleVHom R).toAlgebraHom ((puncturedSquareFD R).idem (v : Fin (puncturedSquareFD R).numVertices)) := by
  let p : Fin 8 × Fin 8 := finProdFinEquiv.symm v
  have h := psShuffleVHom_idem R p.1 p.2
  rw [show finProdFinEquiv p = v from Equiv.apply_symm_apply _ v] at h
  exact h.symm

/-- Vertex idempotent `v` in `psShuffleU R`. -/
abbrev psShuffleU_idem (v : Fin 64) : (psShuffleU R).A := (psShuffleUBasis R).idem v

/-- Vertex idempotent `v` in `psShuffleV R`. -/
abbrev psShuffleV_idem (v : Fin 64) : (psShuffleV R).A := (psShuffleVBasis R).idem v

/-- Image of a diagonal pure tensor under `psShuffleUHom R`. -/
lemma psShuffleUHom_inclD_tmul (a b : (p1DiagFD R).toDGA.A) :
    (psShuffleUHom R).toAlgebraHom
        ((psInclD R).toAlgebraHom
          (a ᵍ⊗ₜ[R] b : (p1DiagFD R).toDGA.grading ᵍ⊗[R] (p1DiagFD R).toDGA.grading)) =
      (psShuffleUInclL R).toAlgebraHom
          ((p1LocUHom R true).toAlgebraHom ((p1ForgetHom R).toAlgebraHom a)) *
        (psShuffleUInclR R).toAlgebraHom
          ((p1LocUHom R true).toAlgebraHom ((p1ForgetHom R).toAlgebraHom b)) := by
  have h := congrArg (fun f ↦ f.toAlgebraHom
      (a ᵍ⊗ₜ[R] b : (p1DiagFD R).toDGA.grading ᵍ⊗[R] (p1DiagFD R).toDGA.grading))
    (psIncl1_comp_inclD R).symm
  change (psInclD R).toAlgebraHom _ = (psIncl1 R).toAlgebraHom
    ((tensorHomPair (p1ForgetHom R) (p1DiagFD R).toDGA.idHom).toAlgebraHom _) at h
  rw [tensorHomPair_tmul] at h
  rw [h, psShuffleUHom_incl1_tmul]; rfl

/-- Image of a diagonal pure tensor under `psShuffleVHom R`. -/
lemma psShuffleVHom_inclD_tmul (a b : (p1DiagFD R).toDGA.A) :
    (psShuffleVHom R).toAlgebraHom
        ((psInclD R).toAlgebraHom
          (a ᵍ⊗ₜ[R] b : (p1DiagFD R).toDGA.grading ᵍ⊗[R] (p1DiagFD R).toDGA.grading)) =
      (psShuffleVInclL R).toAlgebraHom
          ((p1LocVHom R true).toAlgebraHom ((p1ForgetHom R).toAlgebraHom a)) *
        (psShuffleVInclR R).toAlgebraHom
          ((p1LocVHom R true).toAlgebraHom ((p1ForgetHom R).toAlgebraHom b)) := by
  have h := congrArg (fun f ↦ f.toAlgebraHom
      (a ᵍ⊗ₜ[R] b : (p1DiagFD R).toDGA.grading ᵍ⊗[R] (p1DiagFD R).toDGA.grading))
    (psIncl1_comp_inclD R).symm
  change (psInclD R).toAlgebraHom _ = (psIncl1 R).toAlgebraHom
    ((tensorHomPair (p1ForgetHom R) (p1DiagFD R).toDGA.idHom).toAlgebraHom _) at h
  rw [tensorHomPair_tmul] at h
  rw [h, psShuffleVHom_incl1_tmul]; rfl

end Bases

/-! ## Section 2: Strict DGA isomorphism `puncturedSquareFD R ≅ shuffleDGA2 A₁ A₁` -/

section BaseIso

variable (R : Type) [CommRing R]

/-- Pin predicate on `p1DiagQuiver true`: only `η` is marked as a pin. -/
def p1PinIsPin {i j : Fin 8} (e : (p1DiagQuiver true).Hom i j) : Bool := e.1.isPin

lemma p1Forget_isPinFree (x : pathAlgebra R (P1V false)) :
    IsPinFree (Q := p1DiagQuiver true) p1PinIsPin (p1ForgetAlgHom R x) := by
  have hpath : ∀ {i j : P1V false} (p : Quiver.Path i j),
      IsPinFree (Q := p1DiagQuiver true) p1PinIsPin
        (p1ForgetAlgHom R (ofPath ⟨i, j, p⟩)) := by
    intro i j p
    induction p with
    | nil =>
      rw [← vertexIdempotent_eq_ofPath, p1ForgetAlgHom_vertexIdempotent]
      exact HasPinCount.vertexIdempotent (Q := p1DiagQuiver true) p1PinIsPin _
    | @cons j k p e ih =>
      have hsplit : (ofPath ⟨i, k, p.cons e⟩ : pathAlgebra R (P1V false)) =
          ofArrow (k := R) e * ofPath ⟨i, j, p⟩ := by
        rw [ofArrow_eq_ofPath, ofPath_mul_ofPath_of_comp]; rfl
      have he : e.1.isPin = false := e.2.1.resolve_left (by decide)
      rw [hsplit, map_mul, p1ForgetAlgHom_ofArrow]
      have ha : IsPinFree (Q := p1DiagQuiver true) p1PinIsPin
          (@ofArrow R (Fin 8) _ (p1DiagQuiver true) _ _ (p1ForgetArrow e)) :=
        HasPinCount.ofArrow_false (Q := p1DiagQuiver true) (isPin := p1PinIsPin) (p1ForgetArrow e) he
      simpa using HasPinCount.mul (Q := p1DiagQuiver true) ha ih
  rw [pathAlgebra_eq_sum (Q := p1DiagQuiver false) x, map_sum]
  exact HasPinCount.sum (Q := p1DiagQuiver true) fun ⟨i, j, p⟩ _ ↦ by
    rw [map_smul]; exact HasPinCount.smul (Q := p1DiagQuiver true) _ (hpath p)

lemma p1QD_pinFree {i j : Fin 8} (e : (p1DiagQuiver true).Hom i j) :
    IsPinFree (Q := p1DiagQuiver true) p1PinIsPin
      (@QuiverDGData.boundary R _ 8 (p1DiagQuiver true) (p1QD R true) i j e) := by
  letI : Quiver.{0} (Fin 8) := p1DiagQuiver true
  cases he : e.1.isPin
  · let e0 : P1V.of false (P1V.of true i).toFin ⟶ P1V.of false (P1V.of true j).toFin :=
      ⟨e.1, Or.inr he, e.2.2.1, e.2.2.2⟩
    have hd := (p1ForgetHom R).map_d (ofArrow (k := R) (Q := P1V false) e0)
    change p1ForgetAlgHom R
        (liftDerivation R (p1DiagDeg (withPin := false)) (p1DiagBoundary R) (ofArrow e0)) =
      liftDerivation R (p1DiagDeg (withPin := true)) (p1DiagBoundary R)
        (p1ForgetAlgHom R (ofArrow e0)) at hd
    rw [liftDerivation_ofArrow R _ _ (p1DiagBoundary_right R) e0,
      p1ForgetAlgHom_ofArrow,
      liftDerivation_ofArrow R _ _ (p1DiagBoundary_right R) (p1ForgetArrow e0)] at hd
    change IsPinFree (Q := p1DiagQuiver true) p1PinIsPin (p1DiagBoundary R e)
    rw [← show p1ForgetArrow e0 = e from rfl, ← hd]
    exact p1Forget_isPinFree R _
  · have heta : e.1 = .eta := by cases h : e.1 <;> simp [h, P1Label.isPin] at he ⊢
    have hfg : p1ForgetAlgHom R (ag (withPin := false) R - at_ (withPin := false) R) =
        p1DiagBoundary R e := by
      rw [map_sub, show ag (withPin := false) R = pA R .g rfl from rfl,
        show at_ (withPin := false) R = pA R .t rfl from rfl, p1ForgetAlgHom_pA, p1ForgetAlgHom_pA]
      change ag (withPin := true) R - at_ (withPin := true) R = p1LabelBoundary R e.1
      rw [heta]; rfl
    change IsPinFree (Q := p1DiagQuiver true) p1PinIsPin (p1DiagBoundary R e)
    rw [← hfg]
    exact p1Forget_isPinFree R _

private lemma pinCount_eq_zero_iff_pathHasPin {i j : P1V true} (p : Quiver.Path i j) :
    @pinCount 8 (p1DiagQuiver true) p1PinIsPin i j p = 0 ↔ pathHasPin p = false := by
  induction p with
  | nil => simp [pinCount]
  | @cons j k q e ih =>
    rw [@pinCount_cons 8 (p1DiagQuiver true), pathHasPin_cons, Bool.or_eq_false_iff, ← ih]
    change (if e.1.isPin = true then 1 else 0) + _ = 0 ↔ _
    cases e.1.isPin <;> simp

private lemma addWeight_liftPinFreePath {i j : P1V true} (p : Quiver.Path i j)
    (h : pathHasPin p = false) :
    (liftPinFreePath p h).addWeight (p1DiagDeg (withPin := false)) =
      p.addWeight (p1DiagDeg (withPin := true)) := by
  induction p with
  | nil => simp [liftPinFreePath]
  | @cons a b r e ih =>
    have hr : pathHasPin r = false := (Bool.or_eq_false_iff.mp h).1
    simp only [liftPinFreePath, Quiver.Path.addWeight_cons, ih hr, p1DiagDeg]

/-- Base two-quiver shuffle DG algebra `shuffleDGA2 (p1QD R true) (p1QD R true)`. -/
def psShuffleBase : DifferentialGradedAlgebra.{0, 0} R :=
  @shuffleDGA2 R _ 8 8 (p1DiagQuiver true) (p1DiagQuiver true)
    (p1QD R true) (p1QD R true) p1PinIsPin p1PinIsPin (p1QD_pinFree R) (p1QD_pinFree R)

lemma psToShuffleBase_commL (n m : ℤ) (a : (p1DiagFD R).toDGA.A) (b : (p1PinFD R).toDGA.A)
    (ha : a ∈ (p1DiagFD R).toDGA.grading n) (hb : b ∈ (p1PinFD R).toDGA.grading m) :
    (@shuffleInclR2 R _ 8 8 (p1DiagQuiver true) (p1DiagQuiver true)
        (p1QD R true) (p1QD R true) p1PinIsPin p1PinIsPin (p1QD_pinFree R) (p1QD_pinFree R)).toAlgebraHom b *
      (@shuffleInclL2 R _ 8 8 (p1DiagQuiver true) (p1DiagQuiver true)
        (p1QD R true) (p1QD R true) p1PinIsPin p1PinIsPin (p1QD_pinFree R) (p1QD_pinFree R)).toAlgebraHom
        ((p1ForgetHom R).toAlgebraHom a) =
      ((n * m).negOnePow : ℤ) •
        ((@shuffleInclL2 R _ 8 8 (p1DiagQuiver true) (p1DiagQuiver true)
          (p1QD R true) (p1QD R true) p1PinIsPin p1PinIsPin (p1QD_pinFree R) (p1QD_pinFree R)).toAlgebraHom
          ((p1ForgetHom R).toAlgebraHom a) *
        (@shuffleInclR2 R _ 8 8 (p1DiagQuiver true) (p1DiagQuiver true)
          (p1QD R true) (p1QD R true) p1PinIsPin p1PinIsPin (p1QD_pinFree R) (p1QD_pinFree R)).toAlgebraHom b) :=
  @shuffleInclL2_comm_R2 R _ 8 8 (p1DiagQuiver true) (p1DiagQuiver true)
    (p1QD R true) (p1QD R true) p1PinIsPin p1PinIsPin (p1QD_pinFree R) (p1QD_pinFree R)
    n m _ _ ((p1ForgetHom R).map_grading n a ha) hb (Or.inl (p1Forget_isPinFree R a))

lemma psToShuffleBase_commR (n m : ℤ) (a : (p1PinFD R).toDGA.A) (b : (p1DiagFD R).toDGA.A)
    (ha : a ∈ (p1PinFD R).toDGA.grading n) (hb : b ∈ (p1DiagFD R).toDGA.grading m) :
    (@shuffleInclR2 R _ 8 8 (p1DiagQuiver true) (p1DiagQuiver true)
        (p1QD R true) (p1QD R true) p1PinIsPin p1PinIsPin (p1QD_pinFree R) (p1QD_pinFree R)).toAlgebraHom
        ((p1ForgetHom R).toAlgebraHom b) *
      (@shuffleInclL2 R _ 8 8 (p1DiagQuiver true) (p1DiagQuiver true)
        (p1QD R true) (p1QD R true) p1PinIsPin p1PinIsPin (p1QD_pinFree R) (p1QD_pinFree R)).toAlgebraHom a =
      ((n * m).negOnePow : ℤ) •
        ((@shuffleInclL2 R _ 8 8 (p1DiagQuiver true) (p1DiagQuiver true)
          (p1QD R true) (p1QD R true) p1PinIsPin p1PinIsPin (p1QD_pinFree R) (p1QD_pinFree R)).toAlgebraHom a *
        (@shuffleInclR2 R _ 8 8 (p1DiagQuiver true) (p1DiagQuiver true)
          (p1QD R true) (p1QD R true) p1PinIsPin p1PinIsPin (p1QD_pinFree R) (p1QD_pinFree R)).toAlgebraHom
          ((p1ForgetHom R).toAlgebraHom b)) :=
  @shuffleInclL2_comm_R2 R _ 8 8 (p1DiagQuiver true) (p1DiagQuiver true)
    (p1QD R true) (p1QD R true) p1PinIsPin p1PinIsPin (p1QD_pinFree R) (p1QD_pinFree R)
    n m _ _ ha ((p1ForgetHom R).map_grading m b hb) (Or.inr (p1Forget_isPinFree R b))

/-- Canonical strict DG algebra map `puncturedSquareFD R → psShuffleBase R`. -/
def psToShuffleBase : (puncturedSquareFD R).toDGA.Hom (psShuffleBase R) :=
  psLiftPair (E := psShuffleBase R)
    (@shuffleInclL2 R _ 8 8 (p1DiagQuiver true) (p1DiagQuiver true)
      (p1QD R true) (p1QD R true) p1PinIsPin p1PinIsPin (p1QD_pinFree R) (p1QD_pinFree R))
    (@shuffleInclR2 R _ 8 8 (p1DiagQuiver true) (p1DiagQuiver true)
      (p1QD R true) (p1QD R true) p1PinIsPin p1PinIsPin (p1QD_pinFree R) (p1QD_pinFree R))
    (psToShuffleBase_commL R) (psToShuffleBase_commR R)

/-- Left inclusion `p1PinFD R → puncturedSquareFD R` sending `a ↦ psIncl1 (a ⊗ 1)`. -/
def psBaseInclL : (p1PinFD R).toDGA.Hom (puncturedSquareFD R).toDGA :=
  (psIncl1 R).comp (tensorInclLeft (p1PinFD R).toDGA (p1DiagFD R).toDGA)

/-- Right inclusion `p1PinFD R → puncturedSquareFD R` sending `b ↦ psIncl2 (1 ⊗ b)`. -/
def psBaseInclR : (p1PinFD R).toDGA.Hom (puncturedSquareFD R).toDGA :=
  (psIncl2 R).comp (tensorInclRight (p1DiagFD R).toDGA (p1PinFD R).toDGA)

lemma shuffleBaseToPS_comm :
    letI : Quiver.{0} (Fin 8) := p1DiagQuiver true
    ∀ (p q : TauCeti.Quiver.TotalPath (Fin 8)),
      pinCount p1PinIsPin p.2.2 = 0 ∨ pinCount p1PinIsPin q.2.2 = 0 →
      (psBaseInclR R).toAlgebraHom (ofPath q) * (psBaseInclL R).toAlgebraHom (ofPath p) =
      ((p.2.2.addWeight (p1QD R true).degree * q.2.2.addWeight (p1QD R true).degree).negOnePow : ℤ) •
        ((psBaseInclL R).toAlgebraHom (ofPath p) * (psBaseInclR R).toAlgebraHom (ofPath q)) := by
  letI : Quiver.{0} (Fin 8) := p1DiagQuiver true
  intro ⟨i₁, j₁, p⟩ ⟨i₂, j₂, q⟩ hpq
  rcases hpq with hp | hq
  · have hpf : pathHasPin p = false := (pinCount_eq_zero_iff_pathHasPin p).mp hp
    let p0 : pathAlgebra R (P1V false) :=
      ofPath ⟨P1V.of false (P1V.of true i₁).toFin, P1V.of false (P1V.of true j₁).toFin,
        liftPinFreePath p hpf⟩
    have hp_eq : p1ForgetAlgHom R p0 = @ofPath R (Fin 8) _ (p1DiagQuiver true) ⟨i₁, j₁, p⟩ :=
      p1ForgetAlgHom_liftPinFreePath R p hpf
    have hL : (psBaseInclL R).toAlgebraHom (@ofPath R (Fin 8) _ (p1DiagQuiver true) ⟨i₁, j₁, p⟩) =
        (psIncl2 R).toAlgebraHom
          (p0 ᵍ⊗ₜ[R] (1 : (p1PinFD R).toDGA.A) :
            (p1DiagFD R).toDGA.grading ᵍ⊗[R] (p1PinFD R).toDGA.grading) := by
      rw [← hp_eq]
      have h1 := congrArg (fun f ↦ f.toAlgebraHom
          (p0 ᵍ⊗ₜ[R] (1 : (p1DiagFD R).toDGA.A) :
            (p1DiagFD R).toDGA.grading ᵍ⊗[R] (p1DiagFD R).toDGA.grading))
        (psIncl1_comp_inclD R)
      have h2 := congrArg (fun f ↦ f.toAlgebraHom
          (p0 ᵍ⊗ₜ[R] (1 : (p1DiagFD R).toDGA.A) :
            (p1DiagFD R).toDGA.grading ᵍ⊗[R] (p1DiagFD R).toDGA.grading))
        (psIncl2_comp_inclD R)
      have h12 : (psIncl1 R).toAlgebraHom
          ((tensorHomPair (p1ForgetHom R) (p1DiagFD R).toDGA.idHom).toAlgebraHom _) =
        (psIncl2 R).toAlgebraHom
          ((tensorHomPair (p1DiagFD R).toDGA.idHom (p1ForgetHom R)).toAlgebraHom _) := h1.trans h2.symm
      rw [tensorHomPair_tmul, tensorHomPair_tmul] at h12
      change (psIncl1 R).toAlgebraHom ((p1ForgetHom R).toAlgebraHom p0 ᵍ⊗ₜ[R] (1 : (p1DiagFD R).toDGA.A)) =
        (psIncl2 R).toAlgebraHom (p0 ᵍ⊗ₜ[R] (p1ForgetHom R).toAlgebraHom 1) at h12
      rwa [map_one] at h12
    have hR : (psBaseInclR R).toAlgebraHom (@ofPath R (Fin 8) _ (p1DiagQuiver true) ⟨i₂, j₂, q⟩) =
        (psIncl2 R).toAlgebraHom
          ((1 : (p1DiagFD R).toDGA.A) ᵍ⊗ₜ[R]
            (@ofPath R (Fin 8) _ (p1DiagQuiver true) ⟨i₂, j₂, q⟩ : (p1PinFD R).toDGA.A) :
            (p1DiagFD R).toDGA.grading ᵍ⊗[R] (p1PinFD R).toDGA.grading) := rfl
    rw [hL, hR, ← map_mul, ← map_mul, ← map_zsmul]
    congr 1
    have hp0_deg : p0 ∈ (p1DiagFD R).toDGA.grading (p.addWeight (p1DiagDeg (withPin := true))) := by
      have hm := ofPath_mem_gradeBy (k := R) (p1DiagDeg (withPin := false))
        ⟨P1V.of false (P1V.of true i₁).toFin, P1V.of false (P1V.of true j₁).toFin,
          liftPinFreePath p hpf⟩
      rwa [addWeight_liftPinFreePath p hpf] at hm
    have hq_deg : (@ofPath R (Fin 8) _ (p1DiagQuiver true) ⟨i₂, j₂, q⟩ : (p1PinFD R).toDGA.A) ∈
        (p1PinFD R).toDGA.grading (q.addWeight (p1DiagDeg (withPin := true))) :=
      @ofPath_mem_gradeBy R _ (Fin 8) (p1DiagQuiver true) ℤ _ (p1QD R true).degree ⟨i₂, j₂, q⟩
    have hmul1 := GradedTensorProduct.tmul_coe_mul_coe_tmul
      (p1DiagFD R).toDGA.grading (p1PinFD R).toDGA.grading
      (1 : (p1DiagFD R).toDGA.A) ⟨_, hq_deg⟩ ⟨p0, hp0_deg⟩ (1 : (p1PinFD R).toDGA.A)
    have hmul2 := GradedTensorProduct.tmul_coe_mul_coe_tmul
      (p1DiagFD R).toDGA.grading (p1PinFD R).toDGA.grading
      p0 ⟨1, SetLike.one_mem_graded _⟩ ⟨1, SetLike.one_mem_graded _⟩
      (@ofPath R (Fin 8) _ (p1DiagQuiver true) ⟨i₂, j₂, q⟩ : (p1PinFD R).toDGA.A)
    simp only [mul_one, one_mul, zero_mul, zpow_zero, one_smul] at hmul1 hmul2
    rw [hmul1, ← hmul2, mul_comm, Units.smul_def]; rfl
  · have hqf : pathHasPin q = false := (pinCount_eq_zero_iff_pathHasPin q).mp hq
    let q0 : pathAlgebra R (P1V false) :=
      ofPath ⟨P1V.of false (P1V.of true i₂).toFin, P1V.of false (P1V.of true j₂).toFin,
        liftPinFreePath q hqf⟩
    have hq_eq : p1ForgetAlgHom R q0 = @ofPath R (Fin 8) _ (p1DiagQuiver true) ⟨i₂, j₂, q⟩ :=
      p1ForgetAlgHom_liftPinFreePath R q hqf
    have hR : (psBaseInclR R).toAlgebraHom (@ofPath R (Fin 8) _ (p1DiagQuiver true) ⟨i₂, j₂, q⟩) =
        (psIncl1 R).toAlgebraHom
          ((1 : (p1PinFD R).toDGA.A) ᵍ⊗ₜ[R] q0 :
            (p1PinFD R).toDGA.grading ᵍ⊗[R] (p1DiagFD R).toDGA.grading) := by
      rw [← hq_eq]
      have h1 := congrArg (fun f ↦ f.toAlgebraHom
          ((1 : (p1DiagFD R).toDGA.A) ᵍ⊗ₜ[R] q0 :
            (p1DiagFD R).toDGA.grading ᵍ⊗[R] (p1DiagFD R).toDGA.grading))
        (psIncl1_comp_inclD R)
      have h2 := congrArg (fun f ↦ f.toAlgebraHom
          ((1 : (p1DiagFD R).toDGA.A) ᵍ⊗ₜ[R] q0 :
            (p1DiagFD R).toDGA.grading ᵍ⊗[R] (p1DiagFD R).toDGA.grading))
        (psIncl2_comp_inclD R)
      have h21 : (psIncl2 R).toAlgebraHom
          ((tensorHomPair (p1DiagFD R).toDGA.idHom (p1ForgetHom R)).toAlgebraHom _) =
        (psIncl1 R).toAlgebraHom
          ((tensorHomPair (p1ForgetHom R) (p1DiagFD R).toDGA.idHom).toAlgebraHom _) := h2.trans h1.symm
      rw [tensorHomPair_tmul, tensorHomPair_tmul] at h21
      change (psIncl2 R).toAlgebraHom ((1 : (p1DiagFD R).toDGA.A) ᵍ⊗ₜ[R] (p1ForgetHom R).toAlgebraHom q0) =
        (psIncl1 R).toAlgebraHom ((p1ForgetHom R).toAlgebraHom 1 ᵍ⊗ₜ[R] q0) at h21
      rwa [map_one] at h21
    have hL : (psBaseInclL R).toAlgebraHom (@ofPath R (Fin 8) _ (p1DiagQuiver true) ⟨i₁, j₁, p⟩) =
        (psIncl1 R).toAlgebraHom
          ((@ofPath R (Fin 8) _ (p1DiagQuiver true) ⟨i₁, j₁, p⟩ : (p1PinFD R).toDGA.A) ᵍ⊗ₜ[R]
            (1 : (p1DiagFD R).toDGA.A) :
            (p1PinFD R).toDGA.grading ᵍ⊗[R] (p1DiagFD R).toDGA.grading) := rfl
    rw [hL, hR, ← map_mul, ← map_mul, ← map_zsmul]
    congr 1
    have hq0_deg : q0 ∈ (p1DiagFD R).toDGA.grading (q.addWeight (p1DiagDeg (withPin := true))) := by
      have hm := ofPath_mem_gradeBy (k := R) (p1DiagDeg (withPin := false))
        ⟨P1V.of false (P1V.of true i₂).toFin, P1V.of false (P1V.of true j₂).toFin,
          liftPinFreePath q hqf⟩
      rwa [addWeight_liftPinFreePath q hqf] at hm
    have hp_deg : (@ofPath R (Fin 8) _ (p1DiagQuiver true) ⟨i₁, j₁, p⟩ : (p1PinFD R).toDGA.A) ∈
        (p1PinFD R).toDGA.grading (p.addWeight (p1DiagDeg (withPin := true))) :=
      @ofPath_mem_gradeBy R _ (Fin 8) (p1DiagQuiver true) ℤ _ (p1QD R true).degree ⟨i₁, j₁, p⟩
    have hmul1 := GradedTensorProduct.tmul_coe_mul_coe_tmul
      (p1PinFD R).toDGA.grading (p1DiagFD R).toDGA.grading
      (1 : (p1PinFD R).toDGA.A) ⟨q0, hq0_deg⟩ ⟨_, hp_deg⟩ (1 : (p1DiagFD R).toDGA.A)
    have hmul2 := GradedTensorProduct.tmul_coe_mul_coe_tmul
      (p1PinFD R).toDGA.grading (p1DiagFD R).toDGA.grading
      (@ofPath R (Fin 8) _ (p1DiagQuiver true) ⟨i₁, j₁, p⟩ : (p1PinFD R).toDGA.A)
      ⟨1, SetLike.one_mem_graded _⟩ ⟨1, SetLike.one_mem_graded _⟩ q0
    simp only [mul_one, one_mul, zero_mul, zpow_zero, one_smul] at hmul1 hmul2
    rw [hmul1, ← hmul2, mul_comm, Units.smul_def]; rfl

/-- Inverse strict DG algebra map `psShuffleBase R → puncturedSquareFD R`. -/
def shuffleBaseToPS : (psShuffleBase R).Hom (puncturedSquareFD R).toDGA :=
  @shuffleLiftPair2 R _ 8 8 (p1DiagQuiver true) (p1DiagQuiver true)
    (p1QD R true) (p1QD R true) p1PinIsPin p1PinIsPin (p1QD_pinFree R) (p1QD_pinFree R)
    (puncturedSquareFD R).toDGA (psBaseInclL R) (psBaseInclR R) (shuffleBaseToPS_comm R)

/-- `psToShuffleBase R ∘ shuffleBaseToPS R = id`. -/
lemma psToShuffleBase_comp :
    (psToShuffleBase R).comp (shuffleBaseToPS R) = (psShuffleBase R).idHom := by
  refine @shuffleHom2_ext R _ 8 8 (p1DiagQuiver true) (p1DiagQuiver true)
    (p1QD R true) (p1QD R true) p1PinIsPin p1PinIsPin (p1QD_pinFree R) (p1QD_pinFree R)
    (psShuffleBase R) _ _ ?_ ?_
  · apply dgaHom_ext; intro a
    have hcL := congrArg (fun f ↦ f.toAlgebraHom a)
      (@shuffleLiftPair2_comp_inclL2 R _ 8 8 (p1DiagQuiver true) (p1DiagQuiver true)
        (p1QD R true) (p1QD R true) p1PinIsPin p1PinIsPin (p1QD_pinFree R) (p1QD_pinFree R)
        (puncturedSquareFD R).toDGA (psBaseInclL R) (psBaseInclR R) (shuffleBaseToPS_comm R))
    show (psToShuffleBase R).toAlgebraHom ((shuffleBaseToPS R).toAlgebraHom _) = _
    rw [show (shuffleBaseToPS R).toAlgebraHom _ = (psBaseInclL R).toAlgebraHom a from hcL]
    change (psToShuffleBase R).toAlgebraHom ((psIncl1 R).toAlgebraHom
        (a ᵍ⊗ₜ[R] (1 : (p1DiagFD R).toDGA.A) :
          (p1PinFD R).toDGA.grading ᵍ⊗[R] (p1DiagFD R).toDGA.grading)) = _
    dsimp only [psToShuffleBase]
    rw [psLiftPair_incl1_tmul, map_one, map_one, mul_one]; rfl
  · apply dgaHom_ext; intro b
    have hcR := congrArg (fun f ↦ f.toAlgebraHom b)
      (@shuffleLiftPair2_comp_inclR2 R _ 8 8 (p1DiagQuiver true) (p1DiagQuiver true)
        (p1QD R true) (p1QD R true) p1PinIsPin p1PinIsPin (p1QD_pinFree R) (p1QD_pinFree R)
        (puncturedSquareFD R).toDGA (psBaseInclL R) (psBaseInclR R) (shuffleBaseToPS_comm R))
    show (psToShuffleBase R).toAlgebraHom ((shuffleBaseToPS R).toAlgebraHom _) = _
    rw [show (shuffleBaseToPS R).toAlgebraHom _ = (psBaseInclR R).toAlgebraHom b from hcR]
    change (psToShuffleBase R).toAlgebraHom ((psIncl2 R).toAlgebraHom
        ((1 : (p1DiagFD R).toDGA.A) ᵍ⊗ₜ[R] b :
          (p1DiagFD R).toDGA.grading ᵍ⊗[R] (p1PinFD R).toDGA.grading)) = _
    dsimp only [psToShuffleBase]
    rw [psLiftPair_incl2_tmul, map_one, map_one, one_mul]; rfl

private lemma aaProj_mem_sub (a b : Bool) (z : (p1AA R).A) : aaProj R a b z ∈ aaSub R a b :=
  (mem_aaSub_iff R a b _).mpr (by rw [aaProj_comp]; simp)

private lemma psMul12_base (z : (p1AA R).A) :
    psMul12 (psBaseInclL R) (psBaseInclR R) z =
      (⟨⟨aaProj R false false z, aaProj_mem_sub R false false z⟩,
        ⟨aaProj R true false z, aaProj_mem_sub R true false z⟩,
        ⟨aaProj R false true z, aaProj_mem_sub R false true z⟩,
        ⟨aaProj R true true z, aaProj_mem_sub R true true z⟩, 0⟩ : PSAlg R) := by
  obtain ⟨t, rfl⟩ := (aaOf R).surjective z
  induction t using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    apply PSAlg.ext_val
    · rfl
    · rfl
    · rfl
    · rfl
    · exact (add_zero (0 : (p1AA R).A))
  | tmul a b =>
    rw [psMul12_tmul]
    have hL : (psBaseInclL R).toAlgebraHom a =
        (⟨⟨aaProj R false false (aaOf R (a ⊗ₜ[R] 1)), aaProj_mem_sub R false false _⟩,
          ⟨aaProj R true false (aaOf R (a ⊗ₜ[R] 1)), aaProj_mem_sub R true false _⟩,
          0, 0, 0⟩ : PSAlg R) := by
      have ht : (tensorHomPair (p1PinFD R).toDGA.idHom (p1ForgetHom R)).toAlgebraHom
          (a ᵍ⊗ₜ[R] (1 : (p1DiagFD R).toDGA.A) :
            (p1PinFD R).toDGA.grading ᵍ⊗[R] (p1DiagFD R).toDGA.grading) = aaOf R (a ⊗ₜ[R] 1) := by
        rw [tensorHomPair_tmul]; change a ᵍ⊗ₜ[R] (p1ForgetHom R).toAlgebraHom 1 = _; rw [map_one]; rfl
      apply PSAlg.ext_val
      · exact congrArg (aaProj R false false) ht
      · exact congrArg (aaProj R true false) ht
      · rfl
      · rfl
      · rfl
    have hR : (psBaseInclR R).toAlgebraHom b =
        (⟨⟨aaProj R false false (aaOf R (1 ⊗ₜ[R] b)), aaProj_mem_sub R false false _⟩,
          0,
          ⟨aaProj R false true (aaOf R (1 ⊗ₜ[R] b)), aaProj_mem_sub R false true _⟩,
          0, 0⟩ : PSAlg R) := by
      have ht : (tensorHomPair (p1ForgetHom R) (p1PinFD R).toDGA.idHom).toAlgebraHom
          ((1 : (p1DiagFD R).toDGA.A) ᵍ⊗ₜ[R] b :
            (p1DiagFD R).toDGA.grading ᵍ⊗[R] (p1PinFD R).toDGA.grading) = aaOf R (1 ⊗ₜ[R] b) := by
        rw [tensorHomPair_tmul]; change (p1ForgetHom R).toAlgebraHom 1 ᵍ⊗ₜ[R] b = _; rw [map_one]; rfl
      apply PSAlg.ext_val
      · exact congrArg (aaProj R false false) ht
      · rfl
      · exact congrArg (aaProj R false true) ht
      · rfl
      · rfl
    have htmul : ∀ (u v : Bool),
        aaProj R u false (aaOf R (a ⊗ₜ[R] 1)) * aaProj R false v (aaOf R (1 ⊗ₜ[R] b)) =
          aaProj R u v (aaOf R (a ⊗ₜ[R] b)) := fun u v ↦ by
      have hof : ∀ x y : (p1PinFD R).toDGA.A, aaOf R (x ⊗ₜ[R] y) =
          (x ᵍ⊗ₜ[R] y : (p1PinFD R).toDGA.grading ᵍ⊗[R] (p1PinFD R).toDGA.grading) := fun _ _ ↦ rfl
      rw [hof, hof, hof, aaProj_tmul, aaProj_tmul, aaProj_tmul, pinProj_one, if_pos rfl]
      have hmul := GradedTensorProduct.tmul_coe_mul_coe_tmul
        (p1PinFD R).toDGA.grading (p1PinFD R).toDGA.grading
        (pinProj R u a) ⟨1, SetLike.one_mem_graded _⟩ ⟨1, SetLike.one_mem_graded _⟩ (pinProj R v b)
      simpa [mul_one, one_mul, zero_mul, Int.negOnePow_zero] using hmul
    rw [hL, hR]
    apply PSAlg.ext_val
    · change aaProj R false false _ * aaProj R false false _ = _
      exact htmul false false
    · change aaProj R false false _ * 0 + aaProj R true false _ * aaProj R false false _ = _
      rw [mul_zero, zero_add]; exact htmul true false
    · change aaProj R false false _ * aaProj R false true _ + 0 * aaProj R false false _ = _
      rw [zero_mul, add_zero]; exact htmul false true
    · change aaProj R false false _ * 0 + 0 * aaProj R false false _ +
        aaProj R true false _ * aaProj R false true _ = _
      rw [mul_zero, zero_mul, add_zero, zero_add]; exact htmul true true
    · change aaProj R false false _ * 0 + 0 * aaProj R false false _ + 0 * 0 = 0
      simp only [mul_zero, zero_mul, add_zero]

private lemma psMul21_base (z : (p1AA R).A) :
    psMul21 (psBaseInclL R) (psBaseInclR R) z =
      (⟨⟨aaProj R false false z, aaProj_mem_sub R false false z⟩,
        ⟨aaProj R true false z, aaProj_mem_sub R true false z⟩,
        ⟨aaProj R false true z, aaProj_mem_sub R false true z⟩,
        0, ⟨aaProj R true true z, aaProj_mem_sub R true true z⟩⟩ : PSAlg R) := by
  let rhs : (p1AA R).A →ₗ[R] PSAlg R :=
    { toFun := fun z ↦
        ⟨⟨aaProj R false false z, aaProj_mem_sub R false false z⟩,
          ⟨aaProj R true false z, aaProj_mem_sub R true false z⟩,
          ⟨aaProj R false true z, aaProj_mem_sub R false true z⟩,
          0, ⟨aaProj R true true z, aaProj_mem_sub R true true z⟩⟩
      map_add' := fun _ _ ↦ by apply PSAlg.ext_val <;> simp
      map_smul' := fun _ _ ↦ by apply PSAlg.ext_val <;> simp }
  change psMul21 (psBaseInclL R) (psBaseInclR R) z = rhs z
  suffices hlin : (psMul21 (psBaseInclL R) (psBaseInclR R) : (p1AA R).A →ₗ[R] PSAlg R) = rhs by
    exact congrArg (fun f ↦ f z) hlin
  apply (aaPathBasis R).ext
  intro pq
  rcases pq with ⟨p, q⟩
  dsimp only [psMul21, rhs, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Module.Basis.constr_basis, aaPathBasis_apply]
  have hL : (psBaseInclL R).toAlgebraHom (pinOfPath R p) =
      (⟨⟨aaProj R false false (aaOf R (pinOfPath R p ⊗ₜ[R] 1)), aaProj_mem_sub R false false _⟩,
        ⟨aaProj R true false (aaOf R (pinOfPath R p ⊗ₜ[R] 1)), aaProj_mem_sub R true false _⟩,
        0, 0, 0⟩ : PSAlg R) := by
    have ht : (tensorHomPair (p1PinFD R).toDGA.idHom (p1ForgetHom R)).toAlgebraHom
        (pinOfPath R p ᵍ⊗ₜ[R] (1 : (p1DiagFD R).toDGA.A) :
          (p1PinFD R).toDGA.grading ᵍ⊗[R] (p1DiagFD R).toDGA.grading) = aaOf R (pinOfPath R p ⊗ₜ[R] 1) := by
      rw [tensorHomPair_tmul]; change pinOfPath R p ᵍ⊗ₜ[R] (p1ForgetHom R).toAlgebraHom 1 = _; rw [map_one]; rfl
    apply PSAlg.ext_val
    · exact congrArg (aaProj R false false) ht
    · exact congrArg (aaProj R true false) ht
    · rfl
    · rfl
    · rfl
  have hR : (psBaseInclR R).toAlgebraHom (pinOfPath R q) =
      (⟨⟨aaProj R false false (aaOf R (1 ⊗ₜ[R] pinOfPath R q)), aaProj_mem_sub R false false _⟩,
        0,
        ⟨aaProj R false true (aaOf R (1 ⊗ₜ[R] pinOfPath R q)), aaProj_mem_sub R false true _⟩,
        0, 0⟩ : PSAlg R) := by
    have ht : (tensorHomPair (p1ForgetHom R) (p1PinFD R).toDGA.idHom).toAlgebraHom
        ((1 : (p1DiagFD R).toDGA.A) ᵍ⊗ₜ[R] pinOfPath R q :
          (p1DiagFD R).toDGA.grading ᵍ⊗[R] (p1PinFD R).toDGA.grading) = aaOf R (1 ⊗ₜ[R] pinOfPath R q) := by
      rw [tensorHomPair_tmul]; change (p1ForgetHom R).toAlgebraHom 1 ᵍ⊗ₜ[R] pinOfPath R q = _; rw [map_one]; rfl
    apply PSAlg.ext_val
    · exact congrArg (aaProj R false false) ht
    · rfl
    · exact congrArg (aaProj R false true) ht
    · rfl
    · rfl
  have htmul : ∀ (u v : Bool),
      ((p.2.2.addWeight (p1DiagDeg (withPin := true)) *
          q.2.2.addWeight (p1DiagDeg (withPin := true))).negOnePow : ℤ) •
        (aaProj R false v (aaOf R (1 ⊗ₜ[R] pinOfPath R q)) *
          aaProj R u false (aaOf R (pinOfPath R p ⊗ₜ[R] 1))) =
        aaProj R u v (pinOfPath R p ᵍ⊗ₜ[R] pinOfPath R q :
          (p1PinFD R).toDGA.grading ᵍ⊗[R] (p1PinFD R).toDGA.grading) := fun u v ↦ by
    have hof : ∀ x y : (p1PinFD R).toDGA.A, aaOf R (x ⊗ₜ[R] y) =
        (x ᵍ⊗ₜ[R] y : (p1PinFD R).toDGA.grading ᵍ⊗[R] (p1PinFD R).toDGA.grading) := fun _ _ ↦ rfl
    rw [hof, hof, aaProj_tmul, aaProj_tmul, aaProj_tmul, pinProj_one, if_pos rfl]
    have hp_m := pinProj_mem_grading R u _ (pinOfPath R p) (ofPath_mem_gradeBy _ p)
    have hq_m := pinProj_mem_grading R v _ (pinOfPath R q) (ofPath_mem_gradeBy _ q)
    have hmul := GradedTensorProduct.tmul_coe_mul_coe_tmul
      (p1PinFD R).toDGA.grading (p1PinFD R).toDGA.grading
      (1 : (p1PinFD R).toDGA.A) ⟨_, hq_m⟩ ⟨_, hp_m⟩ (1 : (p1PinFD R).toDGA.A)
    simp only [one_mul, mul_one, Units.smul_def] at hmul ⊢
    rw [hmul, mul_comm (q.2.2.addWeight _), smul_smul, ← Units.val_mul]
    have hu : ∀ n : ℤ, ((n.negOnePow * (-1 : ℤˣ) ^ n : ℤˣ) : ℤ) = 1 := fun n ↦ by
      rw [← Int.negOnePow_def, Int.units_mul_self, Units.val_one]
    exact (congrArg (· • _) (hu _)).trans (one_zsmul _)
  rw [hL, hR]
  apply PSAlg.ext_val
  · exact (congrArg (fun x : PSAlg R ↦ x.d0.1) rfl).trans (htmul false false)
  · change _ • (aaProj R false false _ * aaProj R true false _ + 0 * aaProj R false false _) = _
    rw [zero_mul, add_zero]; exact htmul true false
  · change _ • (aaProj R false false _ * 0 + aaProj R false true _ * aaProj R false false _) = _
    rw [mul_zero, zero_add]; exact htmul false true
  · change _ • (aaProj R false false _ * 0 + 0 * aaProj R false false _ + 0 * 0) = 0
    simp only [mul_zero, zero_mul, add_zero, smul_zero]
  · change _ • (aaProj R false false _ * 0 + 0 * aaProj R false false _ + aaProj R false true _ * aaProj R true false _) = _
    rw [mul_zero, zero_mul, add_zero, zero_add]; exact htmul true true

/-- `shuffleBaseToPS R ∘ psToShuffleBase R = id`. -/
lemma shuffleBaseToPS_comp :
    (shuffleBaseToPS R).comp (psToShuffleBase R) = (puncturedSquareFD R).toDGA.idHom := by
  have hcL : (shuffleBaseToPS R).comp
      (@shuffleInclL2 R _ 8 8 (p1DiagQuiver true) (p1DiagQuiver true)
        (p1QD R true) (p1QD R true) p1PinIsPin p1PinIsPin (p1QD_pinFree R) (p1QD_pinFree R)) =
      psBaseInclL R :=
    @shuffleLiftPair2_comp_inclL2 R _ 8 8 (p1DiagQuiver true) (p1DiagQuiver true)
      (p1QD R true) (p1QD R true) p1PinIsPin p1PinIsPin (p1QD_pinFree R) (p1QD_pinFree R) _ _ _ _
  have hcR : (shuffleBaseToPS R).comp
      (@shuffleInclR2 R _ 8 8 (p1DiagQuiver true) (p1DiagQuiver true)
        (p1QD R true) (p1QD R true) p1PinIsPin p1PinIsPin (p1QD_pinFree R) (p1QD_pinFree R)) =
      psBaseInclR R :=
    @shuffleLiftPair2_comp_inclR2 R _ 8 8 (p1DiagQuiver true) (p1DiagQuiver true)
      (p1QD R true) (p1QD R true) p1PinIsPin p1PinIsPin (p1QD_pinFree R) (p1QD_pinFree R) _ _ _ _
  have h12 : ∀ z : (p1AA R).A,
      (shuffleBaseToPS R).toAlgebraHom (psMul12
        (@shuffleInclL2 R _ 8 8 (p1DiagQuiver true) (p1DiagQuiver true)
          (p1QD R true) (p1QD R true) p1PinIsPin p1PinIsPin (p1QD_pinFree R) (p1QD_pinFree R))
        (@shuffleInclR2 R _ 8 8 (p1DiagQuiver true) (p1DiagQuiver true)
          (p1QD R true) (p1QD R true) p1PinIsPin p1PinIsPin (p1QD_pinFree R) (p1QD_pinFree R)) z) =
      psMul12 (psBaseInclL R) (psBaseInclR R) z := by
    intro z
    obtain ⟨t, rfl⟩ := (aaOf R).surjective z
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b =>
      simp only [psMul12_tmul, map_mul]
      exact congrArg₂ (· * ·)
        (congrArg (fun f ↦ f.toAlgebraHom a) hcL) (congrArg (fun f ↦ f.toAlgebraHom b) hcR)
  have h21 : ∀ z : (p1AA R).A,
      (shuffleBaseToPS R).toAlgebraHom (psMul21
        (@shuffleInclL2 R _ 8 8 (p1DiagQuiver true) (p1DiagQuiver true)
          (p1QD R true) (p1QD R true) p1PinIsPin p1PinIsPin (p1QD_pinFree R) (p1QD_pinFree R))
        (@shuffleInclR2 R _ 8 8 (p1DiagQuiver true) (p1DiagQuiver true)
          (p1QD R true) (p1QD R true) p1PinIsPin p1PinIsPin (p1QD_pinFree R) (p1QD_pinFree R)) z) =
      psMul21 (psBaseInclL R) (psBaseInclR R) z := by
    have hlin : (shuffleBaseToPS R).toAlgebraHom.toLinearMap.comp (psMul21
        (@shuffleInclL2 R _ 8 8 (p1DiagQuiver true) (p1DiagQuiver true)
          (p1QD R true) (p1QD R true) p1PinIsPin p1PinIsPin (p1QD_pinFree R) (p1QD_pinFree R))
        (@shuffleInclR2 R _ 8 8 (p1DiagQuiver true) (p1DiagQuiver true)
          (p1QD R true) (p1QD R true) p1PinIsPin p1PinIsPin (p1QD_pinFree R) (p1QD_pinFree R))) =
      psMul21 (psBaseInclL R) (psBaseInclR R) := (aaPathBasis R).ext fun pq ↦ by
        simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, psMul21, Module.Basis.constr_basis,
          map_zsmul, map_mul]
        congr 1
        exact congrArg₂ (· * ·)
          (congrArg (fun f ↦ f.toAlgebraHom (pinOfPath R pq.2)) hcR)
          (congrArg (fun f ↦ f.toAlgebraHom (pinOfPath R pq.1)) hcL)
    exact fun z ↦ congrArg (fun f ↦ f z) hlin
  apply dgaHom_ext; intro (x : PSAlg R)
  change (shuffleBaseToPS R).toAlgebraHom ((psToShuffleBase R).toAlgebraHom x) = x
  have hlp : (psToShuffleBase R).toAlgebraHom x =
      psMul12
        (@shuffleInclL2 R _ 8 8 (p1DiagQuiver true) (p1DiagQuiver true)
          (p1QD R true) (p1QD R true) p1PinIsPin p1PinIsPin (p1QD_pinFree R) (p1QD_pinFree R))
        (@shuffleInclR2 R _ 8 8 (p1DiagQuiver true) (p1DiagQuiver true)
          (p1QD R true) (p1QD R true) p1PinIsPin p1PinIsPin (p1QD_pinFree R) (p1QD_pinFree R))
        (x.d0.1 + x.j1.1 + x.j2.1 + x.u12.1) +
      psMul21
        (@shuffleInclL2 R _ 8 8 (p1DiagQuiver true) (p1DiagQuiver true)
          (p1QD R true) (p1QD R true) p1PinIsPin p1PinIsPin (p1QD_pinFree R) (p1QD_pinFree R))
        (@shuffleInclR2 R _ 8 8 (p1DiagQuiver true) (p1DiagQuiver true)
          (p1QD R true) (p1QD R true) p1PinIsPin p1PinIsPin (p1QD_pinFree R) (p1QD_pinFree R))
        x.u21.1 :=
    psLiftPair_apply (E := psShuffleBase R) _ _ (psToShuffleBase_commL R) (psToShuffleBase_commR R) x
  rw [hlp, map_add, h12, h21, psMul12_base, psMul21_base]
  apply PSAlg.ext_val
  · change aaProj R false false (x.d0.1 + x.j1.1 + x.j2.1 + x.u12.1) + aaProj R false false x.u21.1 = x.d0.1
    simp only [map_add, aaProj_eq_self_of_mem R x.d0.2,
      aaProj_eq_zero_of_ne R (a₁ := false) (b₁ := false) (by decide) x.j1.2,
      aaProj_eq_zero_of_ne R (a₁ := false) (b₁ := false) (by decide) x.j2.2,
      aaProj_eq_zero_of_ne R (a₁ := false) (b₁ := false) (by decide) x.u12.2,
      aaProj_eq_zero_of_ne R (a₁ := false) (b₁ := false) (by decide) x.u21.2, add_zero]
  · change aaProj R true false (x.d0.1 + x.j1.1 + x.j2.1 + x.u12.1) + aaProj R true false x.u21.1 = x.j1.1
    simp only [map_add,
      aaProj_eq_zero_of_ne R (a₁ := true) (b₁ := false) (by decide) x.d0.2,
      aaProj_eq_self_of_mem R x.j1.2,
      aaProj_eq_zero_of_ne R (a₁ := true) (b₁ := false) (by decide) x.j2.2,
      aaProj_eq_zero_of_ne R (a₁ := true) (b₁ := false) (by decide) x.u12.2,
      aaProj_eq_zero_of_ne R (a₁ := true) (b₁ := false) (by decide) x.u21.2, add_zero, zero_add]
  · change aaProj R false true (x.d0.1 + x.j1.1 + x.j2.1 + x.u12.1) + aaProj R false true x.u21.1 = x.j2.1
    simp only [map_add,
      aaProj_eq_zero_of_ne R (a₁ := false) (b₁ := true) (by decide) x.d0.2,
      aaProj_eq_zero_of_ne R (a₁ := false) (b₁ := true) (by decide) x.j1.2,
      aaProj_eq_self_of_mem R x.j2.2,
      aaProj_eq_zero_of_ne R (a₁ := false) (b₁ := true) (by decide) x.u12.2,
      aaProj_eq_zero_of_ne R (a₁ := false) (b₁ := true) (by decide) x.u21.2, add_zero, zero_add]
  · change aaProj R true true (x.d0.1 + x.j1.1 + x.j2.1 + x.u12.1) + 0 = x.u12.1
    simp only [map_add,
      aaProj_eq_zero_of_ne R (a₁ := true) (b₁ := true) (by decide) x.d0.2,
      aaProj_eq_zero_of_ne R (a₁ := true) (b₁ := true) (by decide) x.j1.2,
      aaProj_eq_zero_of_ne R (a₁ := true) (b₁ := true) (by decide) x.j2.2,
      aaProj_eq_self_of_mem R x.u12.2, add_zero, zero_add]
  · change (0 : (p1AA R).A) + aaProj R true true x.u21.1 = x.u21.1
    rw [zero_add, aaProj_eq_self_of_mem R x.u21.2]

end BaseIso

/-! ## Section 3: Abstract derived-category helpers (`TwistCol.push` and quasi-isomorphisms) -/

section DerivedHelpers

variable {R : Type} [CommRing R]

private def twistColEval {A : DifferentialGradedAlgebra.{0, 0} R} {α : Type} [Fintype α]
    [DecidableEq α] (T : TwistCol.Data A α) (X : DifferentialGradedModule.{0, 0, 0} A)
    (y : α → X.M) : (TwistCol.module T).M →ₗ[R] X.M where
  toFun x := ∑ a, op (TwistCol.ent T x a) • y a
  map_add' x z := by
    simp only [TwistCol.ent_add, Pi.add_apply, MulOpposite.op_add, add_smul, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    change (r • op (TwistCol.ent T x a)) • y a = r • (op (TwistCol.ent T x a) • y a)
    exact smul_assoc r _ _

private lemma twistColEval_mem {A : DifferentialGradedAlgebra.{0, 0} R} {α : Type} [Fintype α]
    [DecidableEq α] (T : TwistCol.Data A α) (X : DifferentialGradedModule.{0, 0, 0} A)
    {p : ℤ} {y : α → X.M} (hy : ∀ a, y a ∈ X.grading (T.deg a + p)) :
    twistColEval T X y ∈ HomogeneousMap A (TwistCol.module T) X p := by
  refine ⟨fun q x hx ↦ ?_, fun r x ↦ ?_⟩
  · change ∑ a, op (TwistCol.ent T x a) • y a ∈ X.grading (q + p)
    exact Submodule.sum_mem _ fun a _ ↦
      X.mem_grading_congr (by omega) (X.smul_mem (T.deg a + p) (q - T.deg a) (y a) _ (hy a) (hx a))
  · change ∑ a, op (TwistCol.ent T (op r • x) a) • y a = op r • ∑ a, op (TwistCol.ent T x a) • y a
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [TwistCol.ent_smul, MulOpposite.op_mul, mul_smul]

private lemma twistColEval_hom_d {A : DifferentialGradedAlgebra.{0, 0} R} {α : Type} [Fintype α]
    [DecidableEq α] (T : TwistCol.Data A α) (X : DifferentialGradedModule.{0, 0, 0} A)
    {p : ℤ} {y : α → X.M} (hy : ∀ a, y a ∈ X.grading (T.deg a + p))
    {q : ℤ} {x : (TwistCol.module T).M} (hx : x ∈ (TwistCol.module T).grading q) :
    X.d (twistColEval T X y x) - (p.negOnePow : ℤ) • twistColEval T X y ((TwistCol.module T).d x) =
      ∑ b, op (TwistCol.ent T x b) • (X.d (y b) - (p.negOnePow : ℤ) • ∑ j, op (T.δ j b) • y j) := by
  simp only [twistColEval, LinearMap.coe_mk, AddHom.coe_mk, map_sum, Finset.smul_sum]
  have hleib : ∀ a, X.d (op (TwistCol.ent T x a) • y a) =
      op (TwistCol.ent T x a) • X.d (y a) +
        ((T.deg a + p).negOnePow : ℤ) • (op (A.d (TwistCol.ent T x a)) • y a) :=
    fun a ↦ X.leibniz (T.deg a + p) (q - T.deg a) (y a) _ (hy a) (hx a)
  simp_rw [hleib, TwistCol.ent_d, MulOpposite.op_add, add_smul, smul_add, TwistCol.sgn,
    Int.negOnePow_add, Units.val_mul]
  have hdbl : ∑ j, (p.negOnePow : ℤ) • op (∑ b, T.δ j b * TwistCol.ent T x b) • y j =
      ∑ b, op (TwistCol.ent T x b) • ((p.negOnePow : ℤ) • ∑ j, op (T.δ j b) • y j) := by
    simp_rw [Finset.op_sum, Finset.sum_smul, Finset.smul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [MulOpposite.op_mul, mul_smul, smul_comm]
  have hterm2 : ∀ a, (p.negOnePow : ℤ) • op ((T.deg a).negOnePow.1 • A.d (TwistCol.ent T x a)) • y a =
      (((T.deg a).negOnePow : ℤ) * (p.negOnePow : ℤ)) • op (A.d (TwistCol.ent T x a)) • y a := fun a ↦ by
    change (p.negOnePow : ℤ) • (((T.deg a).negOnePow : ℤ) • op (A.d (TwistCol.ent T x a))) • y a = _
    rw [smul_assoc, smul_smul, mul_comm]
  simp_rw [Finset.sum_add_distrib, hdbl, hterm2, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum]
  abel

private lemma twistCol_push_shiftOrthogonal_iff {A B : DifferentialGradedAlgebra.{0, 0} R}
    (φ : A.Hom B) {α : Type} [Fintype α] [DecidableEq α] (T : TwistCol.Data A α)
    (hT_kP : (acyclic' A).leftOrthogonal ((toHomotopyCategory A).obj (TwistCol.module T)))
    (hTP_kP : (acyclic' B).leftOrthogonal
      ((toHomotopyCategory B).obj (TwistCol.module (TwistCol.push φ T))))
    (Y : derivedCategory' B) :
    ShiftOrthogonal ((toDerivedCategory' A).obj (TwistCol.module T)) ((derivedRestriction φ).obj Y) ↔
      ShiftOrthogonal ((toDerivedCategory' B).obj (TwistCol.module (TwistCol.push φ T))) Y := by
  obtain ⟨X, ⟨eX⟩⟩ := exists_toDerivedCategory_iso Y
  let eR := (derivedRestrictionObjIso φ X).symm ≪≫ (derivedRestriction φ).mapIso eX
  let TP := TwistCol.push φ T
  have hev_gen : ∀ {C : DifferentialGradedAlgebra.{0, 0} R} (S : TwistCol.Data C α)
      (M : DifferentialGradedModule.{0, 0, 0} C) (y : α → M.M)
      (hyf : ∀ a, op (S.f a) • y a = y a) (a : α),
      twistColEval S M y (TwistCol.gen S a) = y a := fun S M y hyf a ↦ by
    simp only [twistColEval, LinearMap.coe_mk, AddHom.coe_mk, TwistCol.ent_gen,
      Pi.single_apply, apply_ite op, MulOpposite.op_zero, zero_smul, ite_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact hyf a
  constructor
  · intro hY
    refine (ShiftOrthogonal.iso ?_ (Iso.refl _) eX)
    refine local_of_toHomotopyCategory_map_eq_zero hTP_kP fun p F ↦ ?_
    let z : α → X.M := fun a ↦ F.toFun (TwistCol.gen TP a)
    have hz_gr : ∀ a, z a ∈ X.grading (T.deg a + p) := fun a ↦
      F.map_grading _ _ ((TwistCol.basis TP).gen_mem a)
    have hz_f : ∀ a, op (φ.toAlgebraHom (T.f a)) • z a = z a := fun a ↦
      (F.map_smul _ _).symm.trans (congrArg F.toFun ((TwistCol.basis TP).gen_f a))
    have hF_eq : F.toFun = twistColEval TP X z := LinearMap.ext fun x ↦ by
      conv_lhs => rw [← (TwistCol.basis TP).expand x]
      simp only [map_sum, F.map_smul]; rfl
    have hdz : ∀ b, X.d (z b) - (p.negOnePow : ℤ) • ∑ j, op (φ.toAlgebraHom (T.δ j b)) • z j = 0 := by
      intro b
      have hd := twistColEval_hom_d TP X hz_gr ((TwistCol.basis TP).gen_mem b)
      have hd_f : ∀ a, op (φ.toAlgebraHom (T.f a)) •
          (X.d (z a) - (p.negOnePow : ℤ) • ∑ j, op (φ.toAlgebraHom (T.δ j a)) • z j) =
          X.d (z a) - (p.negOnePow : ℤ) • ∑ j, op (φ.toAlgebraHom (T.δ j a)) • z j := fun a ↦ by
        rw [smul_sub, smul_comm (op _), Finset.smul_sum]
        congr 1
        · have hl := X.leibniz _ 0 (z a) (φ.toAlgebraHom (T.f a)) (hz_gr a) (φ.map_grading 0 _ (T.f_mem a))
          rw [← φ.map_d, T.f_d, map_zero, MulOpposite.op_zero, zero_smul, smul_zero, add_zero, hz_f a] at hl
          exact hl.symm
        · congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
            rw [← mul_smul, ← MulOpposite.op_mul, ← map_mul, T.δ_right]
      have hgen := hev_gen TP X (fun a ↦ X.d (z a) - (p.negOnePow : ℤ) • ∑ j, op (φ.toAlgebraHom (T.δ j a)) • z j) hd_f b
      have hd' : X.d (twistColEval TP X z (TwistCol.gen TP b)) -
          (p.negOnePow : ℤ) • twistColEval TP X z ((TwistCol.module TP).d (TwistCol.gen TP b)) =
          twistColEval TP X (fun a ↦ X.d (z a) - (p.negOnePow : ℤ) • ∑ j, op (φ.toAlgebraHom (T.δ j a)) • z j)
            (TwistCol.gen TP b) := hd
      rw [← hgen, ← hd', ← hF_eq, sub_eq_zero]
      have hfd := LinearMap.congr_fun F.map_d (TwistCol.gen TP b)
      simp only [LinearMap.comp_apply] at hfd
      have hfd' : F.toFun ((TwistCol.module TP).d (TwistCol.gen TP b)) =
          (p.negOnePow : ℤ) • X.d (F.toFun (TwistCol.gen TP b)) := hfd
      have hfd'' := congrArg ((p.negOnePow : ℤ) • ·) hfd'
      rw [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_zsmul] at hfd''
      exact hfd''.symm
    let XR := restrictScalars φ X
    let zR : α → XR.M := z
    have hg_mem := twistColEval_mem T XR hz_gr
    let G : TwistCol.module T ⟶ XR.shift p :=
      { toFun := twistColEval T XR zR
        map_smul := fun x a ↦ hg_mem.2 a x
        map_grading := fun q x hx ↦ hg_mem.1 q x hx
        map_d := LinearMap.ext fun x ↦ by
          induction x using DirectSum.Decomposition.inductionOn (TwistCol.module T).grading with
          | zero => simp
          | add _ _ h1 h2 =>
            simp only [LinearMap.coe_comp, Function.comp_apply, map_add] at h1 h2 ⊢
            exact congrArg₂ (· + ·) h1 h2
          | @homogeneous q x =>
            have hd := twistColEval_hom_d T XR (y := zR) hz_gr x.2
            have hz0 : ∀ b, XR.d (zR b) - (p.negOnePow : ℤ) • ∑ j, op (T.δ j b) • zR j = 0 := hdz
            simp_rw [hz0] at hd
            simp only [smul_zero, Finset.sum_const_zero] at hd
            rw [sub_eq_zero] at hd
            simp only [LinearMap.comp_apply]
            change twistColEval T XR zR ((TwistCol.module T).d x.1) =
              p.negOnePow • XR.d (twistColEval T XR zR x.1)
            rw [Units.smul_def, hd, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_zsmul] }
    have hG0 : (toHomotopyCategory A).map G = (toHomotopyCategory A).map 0 := by
      rw [toHomotopyCategory_map_eq_zero_of_local hT_kP (hY.iso (Iso.refl _) eR.symm) p G, Functor.map_zero]
    obtain ⟨c, hc⟩ := (toHomotopyCategory_map_eq_iff_exists_homogeneousMapDifferential A
      (f := ⟨twistColEval T XR zR, hg_mem⟩) (g := 0) rfl rfl).mp hG0
    let w : α → X.M := fun a ↦ c.1 (TwistCol.gen T a)
    have hw_gr : ∀ a, w a ∈ X.grading (T.deg a + (p - 1)) := fun a ↦
      c.2.1 _ _ ((TwistCol.basis T).gen_mem a)
    have hcw : c.1 = twistColEval T XR w := LinearMap.ext fun x ↦ by
      conv_lhs => rw [← (TwistCol.basis T).expand x]
      simp only [map_sum, c.2.2]; rfl
    have hdw : ∀ b, X.d (w b) - ((p - 1).negOnePow : ℤ) • ∑ j, op (φ.toAlgebraHom (T.δ j b)) • w j = z b := by
      intro b
      have hcb := LinearMap.congr_fun hc (TwistCol.gen T b)
      change XR.d (c.1 _) - DifferentialGraded.gradedSign R (p - 1) • c.1 _ =
        twistColEval T XR zR (TwistCol.gen T b) - 0 at hcb
      rw [sub_zero, ← DifferentialGraded.intCast_negOnePow, Int.cast_smul_eq_zsmul, hcw] at hcb
      let wR : α → XR.M := w
      have hdh := twistColEval_hom_d T XR (y := wR) hw_gr (x := TwistCol.gen T b) ((TwistCol.basis T).gen_mem b)
      have hcb' : twistColEval T XR (fun a ↦ XR.d (wR a) - ((p - 1).negOnePow : ℤ) • ∑ j, op (T.δ j a) • wR j)
          (TwistCol.gen T b) = zR b :=
        hdh.symm.trans (hcb.trans (hev_gen T XR zR hz_f b))
      have hwf : ∀ a, op (φ.toAlgebraHom (T.f a)) • w a = w a := fun a ↦
        (c.2.2 _ _).symm.trans (congrArg c.1 ((TwistCol.basis T).gen_f a))
      have hd_f : ∀ a, op (T.f a) •
          (XR.d (wR a) - ((p - 1).negOnePow : ℤ) • ∑ j, op (T.δ j a) • wR j) =
          XR.d (wR a) - ((p - 1).negOnePow : ℤ) • ∑ j, op (T.δ j a) • wR j := fun a ↦ by
        show op (φ.toAlgebraHom (T.f a)) • (X.d (w a) - ((p - 1).negOnePow : ℤ) • ∑ j, op (φ.toAlgebraHom (T.δ j a)) • w j) =
          X.d (w a) - ((p - 1).negOnePow : ℤ) • ∑ j, op (φ.toAlgebraHom (T.δ j a)) • w j
        rw [smul_sub, smul_comm (op _), Finset.smul_sum]
        congr 1
        · have hl := X.leibniz _ 0 (w a) (φ.toAlgebraHom (T.f a)) (hw_gr a) (φ.map_grading 0 _ (T.f_mem a))
          rw [← φ.map_d, T.f_d, map_zero, MulOpposite.op_zero, zero_smul, smul_zero, add_zero, hwf a] at hl
          exact hl.symm
        · congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
            rw [← mul_smul, ← MulOpposite.op_mul, ← map_mul, T.δ_right]
      rwa [hev_gen T XR _ hd_f b] at hcb'
    have h0 : (toHomotopyCategory B).map F = (toHomotopyCategory B).map 0 := by
      refine (toHomotopyCategory_map_eq_iff_exists_homogeneousMapDifferential B
        (f := ⟨twistColEval TP X z, twistColEval_mem TP X hz_gr⟩) (g := 0) hF_eq rfl).mpr
        ⟨⟨twistColEval TP X w, twistColEval_mem TP X hw_gr⟩, LinearMap.ext fun x ↦ ?_⟩
      induction x using DirectSum.Decomposition.inductionOn (TwistCol.module TP).grading with
      | zero => simp
      | add u v hu hv =>
        change X.d _ - _ = _ at hu hv ⊢
        simp only [map_add, smul_add, sub_zero] at hu hv ⊢
        rw [show ∀ a b c d : X.M, (a + b) - (c + d) = (a - c) + (b - d) from fun _ _ _ _ ↦ by abel, hu, hv]
      | @homogeneous q x =>
        change X.d (twistColEval TP X w x.1) - DifferentialGraded.gradedSign R (p - 1) •
            twistColEval TP X w _ = twistColEval TP X z x.1 - 0
        rw [sub_zero, ← DifferentialGraded.intCast_negOnePow, Int.cast_smul_eq_zsmul,
          twistColEval_hom_d TP X hw_gr x.2]
        exact Finset.sum_congr rfl fun b _ ↦ congrArg _ (hdw b)
    rwa [Functor.map_zero] at h0
  · intro hY
    refine (ShiftOrthogonal.iso ?_ (Iso.refl _) eR)
    refine local_of_toHomotopyCategory_map_eq_zero hT_kP fun p F ↦ ?_
    let XR := restrictScalars φ X
    let z : α → X.M := fun a ↦ F.toFun (TwistCol.gen T a)
    let zR : α → XR.M := z
    have hz_gr : ∀ a, z a ∈ X.grading (T.deg a + p) := fun a ↦
      F.map_grading _ _ ((TwistCol.basis T).gen_mem a)
    have hz_f : ∀ a, op (φ.toAlgebraHom (T.f a)) • z a = z a := fun a ↦
      (F.map_smul _ _).symm.trans (congrArg F.toFun ((TwistCol.basis T).gen_f a))
    have hF_eq : F.toFun = twistColEval T XR zR := LinearMap.ext fun x ↦ by
      conv_lhs => rw [← (TwistCol.basis T).expand x]
      simp only [map_sum, F.map_smul]; rfl
    have hdz : ∀ b, X.d (z b) - (p.negOnePow : ℤ) • ∑ j, op (φ.toAlgebraHom (T.δ j b)) • z j = 0 := by
      intro b
      have hd := twistColEval_hom_d T XR (y := zR) hz_gr ((TwistCol.basis T).gen_mem b)
      have hd_f : ∀ a, op (T.f a) •
          (XR.d (zR a) - (p.negOnePow : ℤ) • ∑ j, op (T.δ j a) • zR j) =
          XR.d (zR a) - (p.negOnePow : ℤ) • ∑ j, op (T.δ j a) • zR j := fun a ↦ by
        show op (φ.toAlgebraHom (T.f a)) • (X.d (z a) - (p.negOnePow : ℤ) • ∑ j, op (φ.toAlgebraHom (T.δ j a)) • z j) =
          X.d (z a) - (p.negOnePow : ℤ) • ∑ j, op (φ.toAlgebraHom (T.δ j a)) • z j
        rw [smul_sub, smul_comm (op _), Finset.smul_sum]
        congr 1
        · have hl := X.leibniz _ 0 (z a) (φ.toAlgebraHom (T.f a)) (hz_gr a) (φ.map_grading 0 _ (T.f_mem a))
          rw [← φ.map_d, T.f_d, map_zero, MulOpposite.op_zero, zero_smul, smul_zero, add_zero, hz_f a] at hl
          exact hl.symm
        · congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
            rw [← mul_smul, ← MulOpposite.op_mul, ← map_mul, T.δ_right]
      have hgen := hev_gen T XR (fun a ↦ XR.d (zR a) - (p.negOnePow : ℤ) • ∑ j, op (T.δ j a) • zR j) hd_f b
      have hd' : XR.d (twistColEval T XR zR (TwistCol.gen T b)) -
          (p.negOnePow : ℤ) • twistColEval T XR zR ((TwistCol.module T).d (TwistCol.gen T b)) =
          twistColEval T XR (fun a ↦ XR.d (zR a) - (p.negOnePow : ℤ) • ∑ j, op (T.δ j a) • zR j)
            (TwistCol.gen T b) := hd
      change XR.d (zR b) - (p.negOnePow : ℤ) • ∑ j, op (T.δ j b) • zR j = 0
      rw [← hgen, ← hd', ← hF_eq, sub_eq_zero]
      have hfd := LinearMap.congr_fun F.map_d (TwistCol.gen T b)
      simp only [LinearMap.comp_apply] at hfd
      have hfd' : F.toFun ((TwistCol.module T).d (TwistCol.gen T b)) =
          (p.negOnePow : ℤ) • XR.d (F.toFun (TwistCol.gen T b)) := hfd
      have hfd'' := congrArg ((p.negOnePow : ℤ) • ·) hfd'
      rw [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_zsmul] at hfd''
      exact hfd''.symm
    have hg_mem := twistColEval_mem TP X hz_gr
    let G : TwistCol.module TP ⟶ X.shift p :=
      { toFun := twistColEval TP X z
        map_smul := fun x a ↦ hg_mem.2 a x
        map_grading := fun q x hx ↦ hg_mem.1 q x hx
        map_d := LinearMap.ext fun x ↦ by
          induction x using DirectSum.Decomposition.inductionOn (TwistCol.module TP).grading with
          | zero => simp
          | add _ _ h1 h2 =>
            simp only [LinearMap.coe_comp, Function.comp_apply, map_add] at h1 h2 ⊢
            exact congrArg₂ (· + ·) h1 h2
          | @homogeneous q x =>
            have hd := twistColEval_hom_d TP X hz_gr x.2
            simp only [show ∀ b, X.d (z b) - (p.negOnePow : ℤ) • ∑ j, op (TP.δ j b) • z j = 0 from hdz,
              smul_zero, Finset.sum_const_zero, sub_eq_zero] at hd
            simp only [LinearMap.comp_apply]
            change twistColEval TP X z ((TwistCol.module TP).d x.1) = p.negOnePow • X.d (twistColEval TP X z x.1)
            rw [Units.smul_def, hd, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_zsmul] }
    have hG0 : (toHomotopyCategory B).map G = (toHomotopyCategory B).map 0 := by
      rw [toHomotopyCategory_map_eq_zero_of_local hTP_kP (hY.iso (Iso.refl _) eX.symm) p G, Functor.map_zero]
    obtain ⟨c, hc⟩ := (toHomotopyCategory_map_eq_iff_exists_homogeneousMapDifferential B
      (f := ⟨twistColEval TP X z, hg_mem⟩) (g := 0) rfl rfl).mp hG0
    let w : α → X.M := fun a ↦ c.1 (TwistCol.gen TP a)
    let wR : α → XR.M := w
    have hw_gr : ∀ a, w a ∈ X.grading (T.deg a + (p - 1)) := fun a ↦
      c.2.1 _ _ ((TwistCol.basis TP).gen_mem a)
    have hcw : c.1 = twistColEval TP X w := LinearMap.ext fun x ↦ by
      conv_lhs => rw [← (TwistCol.basis TP).expand x]
      simp only [map_sum, c.2.2]; rfl
    have hdw : ∀ b, XR.d (wR b) - ((p - 1).negOnePow : ℤ) • ∑ j, op (T.δ j b) • wR j = zR b := by
      intro b
      have hcb := LinearMap.congr_fun hc (TwistCol.gen TP b)
      change X.d (c.1 _) - DifferentialGraded.gradedSign R (p - 1) • c.1 _ =
        twistColEval TP X z (TwistCol.gen TP b) - 0 at hcb
      rw [sub_zero, ← DifferentialGraded.intCast_negOnePow, Int.cast_smul_eq_zsmul, hcw] at hcb
      have hdh := twistColEval_hom_d TP X hw_gr (x := TwistCol.gen TP b) ((TwistCol.basis TP).gen_mem b)
      have hcb' : twistColEval TP X (fun a ↦ X.d (w a) - ((p - 1).negOnePow : ℤ) • ∑ j, op (TP.δ j a) • w j)
          (TwistCol.gen TP b) = z b :=
        hdh.symm.trans (hcb.trans (hev_gen TP X z hz_f b))
      have hwf : ∀ a, op (φ.toAlgebraHom (T.f a)) • w a = w a := fun a ↦
        (c.2.2 _ _).symm.trans (congrArg c.1 ((TwistCol.basis TP).gen_f a))
      have hd_f : ∀ a, op (TP.f a) •
          (X.d (w a) - ((p - 1).negOnePow : ℤ) • ∑ j, op (TP.δ j a) • w j) =
          X.d (w a) - ((p - 1).negOnePow : ℤ) • ∑ j, op (TP.δ j a) • w j := fun a ↦ by
        show op (φ.toAlgebraHom (T.f a)) • (X.d (w a) - ((p - 1).negOnePow : ℤ) • ∑ j, op (φ.toAlgebraHom (T.δ j a)) • w j) =
          X.d (w a) - ((p - 1).negOnePow : ℤ) • ∑ j, op (φ.toAlgebraHom (T.δ j a)) • w j
        rw [smul_sub, smul_comm (op _), Finset.smul_sum]
        congr 1
        · have hl := X.leibniz _ 0 (w a) (φ.toAlgebraHom (T.f a)) (hw_gr a) (φ.map_grading 0 _ (T.f_mem a))
          rw [← φ.map_d, T.f_d, map_zero, MulOpposite.op_zero, zero_smul, smul_zero, add_zero, hwf a] at hl
          exact hl.symm
        · congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
            rw [← mul_smul, ← MulOpposite.op_mul, ← map_mul, T.δ_right]
      rwa [hev_gen TP X _ hd_f b] at hcb'
    have h0 : (toHomotopyCategory A).map F = (toHomotopyCategory A).map 0 := by
      refine (toHomotopyCategory_map_eq_iff_exists_homogeneousMapDifferential A
        (f := ⟨twistColEval T XR zR, twistColEval_mem T XR hz_gr⟩) (g := 0) hF_eq rfl).mpr
        ⟨⟨twistColEval T XR wR, twistColEval_mem T XR hw_gr⟩, LinearMap.ext fun x ↦ ?_⟩
      induction x using DirectSum.Decomposition.inductionOn (TwistCol.module T).grading with
      | zero => simp
      | add u v hu hv =>
        change XR.d _ - _ = _ at hu hv ⊢
        simp only [map_add, smul_add, sub_zero] at hu hv ⊢
        rw [show ∀ a b c d : XR.M, (a + b) - (c + d) = (a - c) + (b - d) from fun _ _ _ _ ↦ by abel, hu, hv]
      | @homogeneous q x =>
        change XR.d (twistColEval T XR wR x.1) - DifferentialGraded.gradedSign R (p - 1) •
            twistColEval T XR wR _ = twistColEval T XR zR x.1 - 0
        rw [sub_zero, ← DifferentialGraded.intCast_negOnePow, Int.cast_smul_eq_zsmul,
          twistColEval_hom_d T XR hw_gr x.2]
        exact Finset.sum_congr rfl fun b _ ↦ congrArg _ (hdw b)
    rwa [Functor.map_zero] at h0

private def twistCol_module_iso_of_data_eq {A : DifferentialGradedAlgebra.{0, 0} R}
    {m n : ℕ} (T₁ : TwistCol.Data A (Fin m)) (T₂ : TwistCol.Data A (Fin n)) (hmn : m = n)
    (hdeg : ∀ a, T₁.deg a = T₂.deg (cast (congrArg Fin hmn) a))
    (hf : ∀ a, T₁.f a = T₂.f (cast (congrArg Fin hmn) a))
    (hδ : ∀ a b, T₁.δ a b = T₂.δ (cast (congrArg Fin hmn) a) (cast (congrArg Fin hmn) b)) :
    TwistCol.module T₁ ≅ TwistCol.module T₂ := by
  subst hmn
  have hT : T₁ = T₂ := by
    cases T₁; cases T₂; congr 1
    · exact funext hdeg
    · exact funext hf
    · exact funext fun a ↦ funext fun b ↦ hδ a b
  exact eqToIso (by subst hT; rfl)

private lemma isHomologicalEpi_of_comp_right {A B C : DifferentialGradedAlgebra.{0, 0} R}
    {φ : A.Hom B} {ψ : B.Hom C} (hφ : IsHomologicalEpi φ) (hψφ : IsHomologicalEpi (ψ.comp φ)) :
    IsHomologicalEpi ψ := by
  obtain ⟨_, hφf⟩ := (isHomologicalEpi_iff_fullyFaithful φ).mp hφ
  obtain ⟨h1, h2⟩ := (isHomologicalEpi_iff_fullyFaithful (ψ.comp φ)).mp hψφ
  have hF_of_comp : (derivedRestriction ψ ⋙ derivedRestriction φ).Full :=
    Functor.Full.of_iso (derivedRestrictionComp φ ψ).symm
  have hG_of_comp : (derivedRestriction ψ ⋙ derivedRestriction φ).Faithful :=
    Functor.Faithful.of_iso (derivedRestrictionComp φ ψ).symm
  have h1' : (derivedRestriction ψ).Faithful :=
    @Functor.Faithful.of_comp _ _ _ _ _ _ (derivedRestriction ψ) (derivedRestriction φ) hG_of_comp
  have h2' : (derivedRestriction ψ).Full :=
    @Functor.Full.of_comp_faithful _ _ _ _ _ _ (derivedRestriction ψ) (derivedRestriction φ) hF_of_comp hφf
  exact (isHomologicalEpi_iff_fullyFaithful ψ).mpr ⟨h2', h1'⟩

private lemma bijective_cohomologyMap_of_lift_regular {A B : DifferentialGradedAlgebra.{0, 0} R}
    (ψ : A.Hom B) (hψ : IsHomologicalEpi ψ) (Z : derivedCategory' B)
    (e : (derivedRestriction ψ).obj Z ≅ (toDerivedCategory' A).obj (regularModule A)) (k : ℤ) :
    Function.Bijective (ψ.cohomologyMap k) := by
  rw [← bijective_cohomologyEndomorphismComparison_regular_iff ψ k,
    bijective_cohomologyEndomorphismComparison_iff_shift (Bimodule.regular ψ) k]
  let adj := derivedTensorFunctor_adj_derivedRestriction ψ
  have : IsIso adj.counit := hψ
  obtain ⟨_, _⟩ := (isHomologicalEpi_iff_fullyFaithful ψ).mp hψ
  let X := (toDerivedCategory' A).obj (regularModule A)
  have hek : (derivedRestriction ψ).obj (Z⟦k⟧) ≅ X⟦k⟧ :=
    ((derivedRestriction ψ).commShiftIso k).app Z ≪≫ (shiftFunctor (derivedCategory' A) k).mapIso e
  haveI : IsIso (adj.unit.app (X⟦k⟧)) := adj.isIso_unit_app_of_iso hek.symm
  have hfac : ∀ f : X ⟶ X⟦k⟧,
      (derivedTensorFunctor (Bimodule.regular ψ)).map f =
        (adj.homEquiv X ((derivedTensorFunctor (Bimodule.regular ψ)).obj (X⟦k⟧))).symm
          (f ≫ adj.unit.app (X⟦k⟧)) := fun f ↦ by
    rw [Adjunction.homEquiv_symm_apply, Functor.map_comp, Category.assoc,
      adj.left_triangle_components, Category.comp_id]
  have hbij1 : Function.Bijective (fun f : X ⟶ X⟦k⟧ ↦ f ≫ adj.unit.app (X⟦k⟧)) :=
    ⟨fun f g h ↦ (cancel_mono (adj.unit.app (X⟦k⟧))).mp h,
      fun g ↦ ⟨g ≫ inv (adj.unit.app (X⟦k⟧)), by simp⟩⟩
  rw [show (derivedTensorFunctor (Bimodule.regular ψ)).map =
      (adj.homEquiv X _).symm ∘ (fun f : X ⟶ X⟦k⟧ ↦ f ≫ adj.unit.app (X⟦k⟧)) from funext hfac]
  exact (adj.homEquiv X _).symm.bijective.comp hbij1

private lemma bijective_cohomologyMap_oppHom {A B : DifferentialGradedAlgebra.{0, 0} R}
    (ψ : A.Hom B) (hψ : ∀ k : ℤ, Function.Bijective (ψ.cohomologyMap k)) (k : ℤ) :
    Function.Bijective ((DifferentialGradedAlgebra.oppHom ψ).cohomologyMap k) := by
  have hopp : ∀ x : A.A, (DifferentialGradedAlgebra.oppHom ψ).toAlgebraHom (rev A x) =
      rev B (ψ.toAlgebraHom x) := fun x ↦ by
    change rev B (ψ.toAlgebraHom ((rev A).symm (rev A x))) = rev B (ψ.toAlgebraHom x)
    rw [LinearEquiv.symm_apply_apply]
  constructor
  · intro q₁ q₂ hq
    refine Quotient.inductionOn₂ q₁ q₂ (fun a₁ a₂ hq ↦ ?_) hq
    obtain ⟨x₁, hx₁⟩ := (rev A).surjective a₁.1.1
    obtain ⟨x₂, hx₂⟩ := (rev A).surjective a₂.1.1
    have hx₁m : x₁ ∈ A.grading k := (rev_mem A k x₁).mp (hx₁.symm ▸ a₁.1.2)
    have hx₂m : x₂ ∈ A.grading k := (rev_mem A k x₂).mp (hx₂.symm ▸ a₂.1.2)
    have hx₁d : A.d x₁ = 0 := (rev A).injective (by rw [rev_d, map_zero, hx₁, a₁.2])
    have hx₂d : A.d x₂ = 0 := (rev A).injective (by rw [rev_d, map_zero, hx₂, a₂.2])
    obtain ⟨c, hc⟩ := (Cohomology.mk_eq_mk_iff (oppAlgebra B) k _ _).mp hq
    obtain ⟨u, hu⟩ := (rev B).surjective c.1
    have hum : u ∈ B.grading (k - 1) := (rev_mem B (k - 1) u).mp (hu.symm ▸ c.2)
    have hbu : ψ.toAlgebraHom x₁ - ψ.toAlgebraHom x₂ = B.d u := (rev B).injective (by
      rw [map_sub, rev_d, hu, ← hopp x₁, ← hopp x₂, hx₁, hx₂]; exact hc)
    have hmk : (Quotient.mk _ (⟨⟨x₁, hx₁m⟩, hx₁d⟩ : A.Cocycle k) : A.Cohomology k) =
        Quotient.mk _ ⟨⟨x₂, hx₂m⟩, hx₂d⟩ :=
      (hψ k).1 ((Cohomology.mk_eq_mk_iff B k _ _).mpr ⟨⟨u, hum⟩, hbu⟩)
    obtain ⟨v, hv⟩ := (Cohomology.mk_eq_mk_iff A k _ _).mp hmk
    refine (Cohomology.mk_eq_mk_iff (oppAlgebra A) k a₁ a₂).mpr
      ⟨⟨rev A v.1, (rev_mem A (k - 1) v.1).mpr v.2⟩, ?_⟩
    rw [← hx₁, ← hx₂, ← map_sub, hv, rev_d]
  · intro q
    refine Quotient.inductionOn q fun b ↦ ?_
    obtain ⟨y, hy⟩ := (rev B).surjective b.1.1
    have hym : y ∈ B.grading k := (rev_mem B k y).mp (hy.symm ▸ b.1.2)
    have hyd : B.d y = 0 := (rev B).injective (by rw [rev_d, map_zero, hy, b.2])
    obtain ⟨qa, hqa⟩ := (hψ k).2 (Quotient.mk _ (⟨⟨y, hym⟩, hyd⟩ : B.Cocycle k))
    refine Quotient.inductionOn qa (fun a hqa ↦ ?_) hqa
    obtain ⟨u, hu⟩ := (Cohomology.mk_eq_mk_iff B k _ _).mp hqa
    refine ⟨Quotient.mk _ ⟨⟨rev A a.1.1, (rev_mem A k _).mpr a.1.2⟩, by rw [← rev_d, a.2, map_zero]⟩, ?_⟩
    refine (Cohomology.mk_eq_mk_iff (oppAlgebra B) k _ b).mpr
      ⟨⟨rev B u.1, (rev_mem B (k - 1) _).mpr u.2⟩, ?_⟩
    change (DifferentialGradedAlgebra.oppHom ψ).toAlgebraHom (rev A a.1.1) - b.1.1 = (oppAlgebra B).d (rev B u.1)
    have hu' : ψ.toAlgebraHom a.1.1 - y = B.d u.1 := hu
    rw [hopp, ← hy, ← map_sub, hu', rev_d]

private lemma compactLocalization_of_bijective_cohomologyMap {A B : DifferentialGradedAlgebra.{0, 0} R}
    (ψ : A.Hom B) (hψ : ∀ k : ℤ, Function.Bijective (ψ.cohomologyMap k)) :
    CompactLocalization ψ := by
  let E := derivedExtensionEquivalence ψ hψ
  refine ⟨isHomologicalEpi_of_bijective_cohomologyMap ψ hψ,
    Empty, Empty.elim, fun i ↦ i.elim, fun Y ↦ ⟨fun _ ↦ ?_, fun _ i ↦ i.elim⟩⟩
  exact ⟨E.functor.obj Y, ⟨E.unitIso.symm.app Y⟩⟩

private lemma oppHom_comp {A B C : DifferentialGradedAlgebra.{0, 0} R} (φ : A.Hom B) (ψ : B.Hom C) :
    DifferentialGradedAlgebra.oppHom (ψ.comp φ) =
      (DifferentialGradedAlgebra.oppHom ψ).comp (DifferentialGradedAlgebra.oppHom φ) := by
  apply dgaHom_ext; intro x
  obtain ⟨y, rfl⟩ := (rev A).surjective x
  change rev C (ψ.toAlgebraHom (φ.toAlgebraHom ((rev A).symm (rev A y)))) =
    rev C (ψ.toAlgebraHom ((rev B).symm (rev B (φ.toAlgebraHom ((rev A).symm (rev A y))))))
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

end DerivedHelpers

/-! ## Section 4: General two-step compact localization and comparison with `fdDrinAlg` -/

section GeneralFamily

variable {R : Type} [CommRing R]

private lemma comp_psLiftPair_eq {E F : DifferentialGradedAlgebra.{0, 0} R}
    (g : E.Hom F) (f₁ f₂ : (p1PinFD R).toDGA.Hom E)
    (hcL hcR) (k₁ k₂ : (p1PinFD R).toDGA.Hom F) (hcL' hcR')
    (h1 : g.comp f₁ = k₁) (h2 : g.comp f₂ = k₂) :
    g.comp (psLiftPair f₁ f₂ hcL hcR) = psLiftPair k₁ k₂ hcL' hcR' := by
  have hm12 : ∀ z : (p1AA R).A, g.toAlgebraHom (psMul12 f₁ f₂ z) = psMul12 k₁ k₂ z := by
    intro z; obtain ⟨t, rfl⟩ := (aaOf R).surjective z
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b =>
      simp only [psMul12_tmul, map_mul]
      exact congrArg₂ (· * ·) (congrArg (fun f ↦ f.toAlgebraHom a) h1)
        (congrArg (fun f ↦ f.toAlgebraHom b) h2)
  have hm21 : ∀ z : (p1AA R).A, g.toAlgebraHom (psMul21 f₁ f₂ z) = psMul21 k₁ k₂ z := by
    have hlin : g.toAlgebraHom.toLinearMap.comp (psMul21 f₁ f₂) = psMul21 k₁ k₂ :=
      (aaPathBasis R).ext fun pq ↦ by
        simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, psMul21, Module.Basis.constr_basis,
          map_zsmul, map_mul]
        congr 1
        exact congrArg₂ (· * ·) (congrArg (fun f ↦ f.toAlgebraHom (pinOfPath R pq.2)) h2)
          (congrArg (fun f ↦ f.toAlgebraHom (pinOfPath R pq.1)) h1)
    exact fun z ↦ congrArg (fun f ↦ f z) hlin
  apply dgaHom_ext; intro (x : PSAlg R)
  change g.toAlgebraHom ((psLiftPair f₁ f₂ hcL hcR).toAlgebraHom x) = (psLiftPair k₁ k₂ hcL' hcR').toAlgebraHom x
  rw [psLiftPair_apply, psLiftPair_apply, map_add, hm12, hm21]

private lemma psTestsOf_bundle {ι : Type}
    (T₀ : ι → P1Test R false) (T : ι → P1Test R true)
    (hsz : ∀ k, @DrinfeldTest.size R _ 8 (p1DiagQuiver false) (p1QD R false) (T₀ k) =
      @DrinfeldTest.size R _ 8 (p1DiagQuiver true) (p1QD R true) (T k))
    (hv : ∀ k a, @DrinfeldTest.v R _ 8 (p1DiagQuiver false) (p1QD R false) (T₀ k) a =
      @DrinfeldTest.v R _ 8 (p1DiagQuiver true) (p1QD R true) (T k) (cast (congrArg Fin (hsz k)) a))
    (hdeg : ∀ k a, @DrinfeldTest.deg R _ 8 (p1DiagQuiver false) (p1QD R false) (T₀ k) a =
      @DrinfeldTest.deg R _ 8 (p1DiagQuiver true) (p1QD R true) (T k) (cast (congrArg Fin (hsz k)) a))
    (hδ : ∀ k a b,
      p1ForgetAlgHom R (@DrinfeldTest.δ R _ 8 (p1DiagQuiver false) (p1QD R false) (T₀ k) a b) =
      @DrinfeldTest.δ R _ 8 (p1DiagQuiver true) (p1QD R true) (T k)
        (cast (congrArg Fin (hsz k)) a) (cast (congrArg Fin (hsz k)) b))
    (hpfT : ∀ {i j : Fin 8}
      (e : @Quiver.Hom (Fin 8) (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T) i j),
      letI : Quiver.{0} (Fin 8) := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T
      IsPinFree (p1DrinIsPin R T)
        ((@drinData R _ 8 (p1DiagQuiver true) (p1QD R true) ι T).boundary e))
    (psT : (ι × Fin 8) ⊕ (Fin 8 × ι) → FDDrinfeldTest (puncturedSquareFD R))
    (hpsT_l : ∀ k j₀, psT (.inl (k, j₀)) = fdTest1 R (T₀ k) j₀)
    (hpsT_r : ∀ i₀ k, psT (.inr (i₀, k)) = fdTest2 R i₀ (T₀ k)) :
    let S := @shuffleDGA R _ 8 (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T)
      (@drinData R _ 8 (p1DiagQuiver true) (p1QD R true) ι T) (p1DrinIsPin R T) hpfT
    let φ : (puncturedSquareFD R).toDGA.Hom S :=
      psLiftPair
        ((@shuffleInclL R _ 8 (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T)
          (@drinData R _ 8 (p1DiagQuiver true) (p1QD R true) ι T) (p1DrinIsPin R T) hpfT).comp
          (@drinHom R _ 8 (p1DiagQuiver true) (p1QD R true) ι T))
        ((@shuffleInclR R _ 8 (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T)
          (@drinData R _ 8 (p1DiagQuiver true) (p1QD R true) ι T) (p1DrinIsPin R T) hpfT).comp
          (@drinHom R _ 8 (p1DiagQuiver true) (p1QD R true) ι T))
        (psLiftPair_of_drinShuffle R T hpfT).1 (psLiftPair_of_drinShuffle R T hpfT).2
    CompactLocalization φ ∧
      ∀ Y : derivedCategory' (puncturedSquareFD R).toDGA,
        (∀ p, ShiftOrthogonal ((toDerivedCategory' (puncturedSquareFD R).toDGA).obj
            (TwistCol.module (psT p).toTwistCol)) Y) ↔
          ∃ Z, Nonempty ((derivedRestriction φ).obj Z ≅ Y) := by
  have hpsT_eq : psT = fun
      | .inl (k, j₀) => fdTest1 R (T₀ k) j₀
      | .inr (i₀, k) => fdTest2 R i₀ (T₀ k) := funext fun p ↦ by
    rcases p with ⟨k, j₀⟩ | ⟨i₀, k⟩
    · exact hpsT_l k j₀
    · exact hpsT_r i₀ k
  subst hpsT_eq
  letI : Quiver.{0} (Fin 8) := p1DiagQuiver true
  let D₀ := p1QD R true
  let Dp := @drinData R _ 8 (p1DiagQuiver true) (p1QD R true) ι T
  have hTpf : ∀ (k : ι)
      (a b : Fin (@DrinfeldTest.size R _ 8 (p1DiagQuiver true) (p1QD R true) (T k))),
      IsPinFree (Q := p1DiagQuiver true) p1PinIsPin
        (@DrinfeldTest.δ R _ 8 (p1DiagQuiver true) (p1QD R true) (T k) a b) := fun k a b ↦ by
    have h := hδ k (cast (congrArg Fin (hsz k).symm) a) (cast (congrArg Fin (hsz k).symm) b)
    simp only [cast_cast, cast_eq] at h
    rw [← h]; exact p1Forget_isPinFree R _
  haveI : ∀ i j : Fin 8, Finite ((p1DiagQuiver true).Hom i j) := fun _ _ ↦ Subtype.finite
  obtain ⟨wt₀, hwt₀⟩ := ordered_weights (p1Data R true)
  choose M hM using @exists_drin_weight_bound R _ 8 (p1DiagQuiver true) (p1QD R true) ι T wt₀
  have hwtP : @IsWeighted R _ 8 (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T)
      (@drinWt R _ 8 (p1DiagQuiver true) (p1QD R true) ι T wt₀ M) Dp :=
    @isWeighted_drinData R _ 8 (p1DiagQuiver true) (p1QD R true) ι T wt₀ M hwt₀ hM
  let Qp : Quiver.{0} (Fin 8) := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T
  let ip0 : ∀ {i j : Fin 8}, Qp.Hom i j → Bool :=
    fun {i j} e ↦ @drinIsPin R _ 8 (p1DiagQuiver true) (p1QD R true) p1PinIsPin ι T i j e
  have hpin_eq : (fun i j (e : Qp.Hom i j) ↦ @p1DrinIsPin R _ ι T i j e) =
      (fun i j (e : Qp.Hom i j) ↦ @ip0 i j e) := by
    funext i j e; cases e <;> rfl
  suffices hgen : ∀ (ip' : ∀ (i j : Fin 8), Qp.Hom i j → Bool)
      (hpfP : ∀ {i j : Fin 8} (e : Qp.Hom i j),
        letI : Quiver.{0} (Fin 8) := Qp
        IsPinFree (fun {a b} ↦ ip' a b) ((@drinData R _ 8 (p1DiagQuiver true) (p1QD R true) ι T).boundary e))
      (hcL hcR),
      ip' = (fun i j (e : Qp.Hom i j) ↦ @ip0 i j e) →
      let S := @shuffleDGA R _ 8 Qp Dp (fun {a b} ↦ ip' a b) hpfP
      let φ : (puncturedSquareFD R).toDGA.Hom S :=
        psLiftPair
          ((@shuffleInclL R _ 8 Qp Dp (fun {a b} ↦ ip' a b) hpfP).comp (@drinHom R _ 8 (p1DiagQuiver true) (p1QD R true) ι T))
          ((@shuffleInclR R _ 8 Qp Dp (fun {a b} ↦ ip' a b) hpfP).comp (@drinHom R _ 8 (p1DiagQuiver true) (p1QD R true) ι T))
          hcL hcR
      CompactLocalization φ ∧
        ∀ Y : derivedCategory' (puncturedSquareFD R).toDGA,
          (∀ q, ShiftOrthogonal ((toDerivedCategory' (puncturedSquareFD R).toDGA).obj
              (TwistCol.module ((fun | .inl (k, j₀) => fdTest1 R (T₀ k) j₀ | .inr (i₀, k) => fdTest2 R i₀ (T₀ k) :
                (ι × Fin 8) ⊕ (Fin 8 × ι) → FDDrinfeldTest (puncturedSquareFD R)) q).toTwistCol)) Y) ↔
            ∃ Z, Nonempty ((derivedRestriction φ).obj Z ≅ Y) from
    hgen (fun i j e ↦ @p1DrinIsPin R _ ι T i j e) hpfT
      (psLiftPair_of_drinShuffle R T hpfT).1 (psLiftPair_of_drinShuffle R T hpfT).2 hpin_eq
  rintro _ hpfP hcL hcR rfl
  let ip := fun {i j : Fin 8} (e : Qp.Hom i j) ↦ @ip0 i j e
  let s₁ := psToShuffleBase R
  let s₁' := shuffleBaseToPS R
  let s₂ := @shuffleDrinRHom R _ 8 8 (p1DiagQuiver true) (p1DiagQuiver true)
    D₀ D₀ p1PinIsPin p1PinIsPin (p1QD_pinFree R) (p1QD_pinFree R) ι T hTpf
  let s₃ := @shuffleSwap2 R _ 8 8 (p1DiagQuiver true)
    (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T)
    D₀ Dp p1PinIsPin ip (p1QD_pinFree R) hpfP
  let s₃' := @shuffleSwap2 R _ 8 8
    (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T) (p1DiagQuiver true)
    Dp D₀ ip p1PinIsPin hpfP (p1QD_pinFree R)
  let s₄ := @shuffleDrinRHom R _ 8 8
    (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T) (p1DiagQuiver true)
    Dp D₀ ip p1PinIsPin hpfP (p1QD_pinFree R) ι T hTpf
  let s₅ := @shuffleSwap2 R _ 8 8
    (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T)
    (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T)
    Dp Dp ip ip hpfP hpfP
  let s₆ := @shuffleDGA2ToDiag R _ 8
    (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T) Dp ip hpfP
  let s₆' := @shuffleDiagToDGA2 R _ 8
    (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T) Dp ip hpfP
  have hcl₁ : CompactLocalization s₁ :=
    CompactLocalization.of_inverse s₁ s₁' (shuffleBaseToPS_comp R) (psToShuffleBase_comp R)
  have hcl₂ : CompactLocalization s₂ :=
    @shuffleDrinR_compactLocalization R _ 8 8 (p1DiagQuiver true) (p1DiagQuiver true)
      D₀ D₀ p1PinIsPin p1PinIsPin (p1QD_pinFree R) (p1QD_pinFree R) wt₀ wt₀ ι T hTpf hwt₀ hwt₀
  have hs₃_l : s₃'.comp s₃ = _ :=
    @shuffleSwap2_comp_swap2 R _ 8 8 (p1DiagQuiver true)
      (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T)
      D₀ Dp p1PinIsPin ip (p1QD_pinFree R) hpfP
  have hs₃_r : s₃.comp s₃' = _ :=
    @shuffleSwap2_comp_swap2 R _ 8 8
      (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T) (p1DiagQuiver true)
      Dp D₀ ip p1PinIsPin hpfP (p1QD_pinFree R)
  have hcl₃ : CompactLocalization s₃ := CompactLocalization.of_inverse s₃ s₃' hs₃_l hs₃_r
  have hcl₄ : CompactLocalization s₄ :=
    @shuffleDrinR_compactLocalization R _ 8 8
      (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T) (p1DiagQuiver true)
      Dp D₀ ip p1PinIsPin hpfP (p1QD_pinFree R) _ wt₀ ι T hTpf hwtP hwt₀
  have hs₅_inv : s₅.comp s₅ = _ :=
    @shuffleSwap2_comp_swap2 R _ 8 8
      (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T)
      (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T)
      Dp Dp ip ip hpfP hpfP
  have hcl₅ : CompactLocalization s₅ := CompactLocalization.of_inverse s₅ s₅ hs₅_inv hs₅_inv
  have hs₆_l : s₆'.comp s₆ = _ :=
    @shuffleDiagToDGA2_comp_toDiag R _ 8
      (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T) Dp ip hpfP
  have hs₆_r : s₆.comp s₆' = _ :=
    @shuffleDGA2ToDiag_comp_diagTo R _ 8
      (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T) Dp ip hpfP
  have hcl₆ : CompactLocalization s₆ := CompactLocalization.of_inverse s₆ s₆' hs₆_l hs₆_r
  let s₂₆ := s₆.comp (s₅.comp (s₄.comp (s₃.comp s₂)))
  have hφ_eq : s₂₆.comp s₁ =
      psLiftPair
        ((@shuffleInclL R _ 8 (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T)
          Dp ip hpfP).comp (@drinHom R _ 8 (p1DiagQuiver true) (p1QD R true) ι T))
        ((@shuffleInclR R _ 8 (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T)
          Dp ip hpfP).comp (@drinHom R _ 8 (p1DiagQuiver true) (p1QD R true) ι T))
        hcL hcR := by
    refine comp_psLiftPair_eq s₂₆ _ _ _ _ _ _ _ _ ?_ ?_
    · apply dgaHom_ext; intro a
      have c2 := congrArg (fun f ↦ f.toAlgebraHom a)
        (@shuffleDrinRHom_comp_inclL2 R _ 8 8 (p1DiagQuiver true) (p1DiagQuiver true)
          D₀ D₀ p1PinIsPin p1PinIsPin (p1QD_pinFree R) (p1QD_pinFree R) ι T hTpf)
      have c3 := congrArg (fun f ↦ f.toAlgebraHom a)
        (@shuffleSwap2_comp_inclL2 R _ 8 8 (p1DiagQuiver true)
          (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T)
          D₀ Dp p1PinIsPin ip (p1QD_pinFree R) hpfP)
      have c4 := congrArg (fun f ↦ f.toAlgebraHom a)
        (@shuffleDrinRHom_comp_inclR2 R _ 8 8
          (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T) (p1DiagQuiver true)
          Dp D₀ ip p1PinIsPin hpfP (p1QD_pinFree R) ι T hTpf)
      let ja := (@drinHom R _ 8 (p1DiagQuiver true) (p1QD R true) ι T).toAlgebraHom a
      have c5 := congrArg (fun f ↦ f.toAlgebraHom ja)
        (@shuffleSwap2_comp_inclR2 R _ 8 8
          (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T)
          (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T)
          Dp Dp ip ip hpfP hpfP)
      have c6 := congrArg (fun f ↦ f.toAlgebraHom ja)
        (@shuffleDGA2ToDiag_comp_inclL2 R _ 8
          (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T) Dp ip hpfP)
      exact (congrArg (fun x ↦ s₆.toAlgebraHom (s₅.toAlgebraHom (s₄.toAlgebraHom (s₃.toAlgebraHom x)))) c2).trans
        ((congrArg (fun x ↦ s₆.toAlgebraHom (s₅.toAlgebraHom (s₄.toAlgebraHom x))) c3).trans
        ((congrArg (fun x ↦ s₆.toAlgebraHom (s₅.toAlgebraHom x)) c4).trans
        ((congrArg s₆.toAlgebraHom c5).trans c6)))
    · apply dgaHom_ext; intro b
      have c2 := congrArg (fun f ↦ f.toAlgebraHom b)
        (@shuffleDrinRHom_comp_inclR2 R _ 8 8 (p1DiagQuiver true) (p1DiagQuiver true)
          D₀ D₀ p1PinIsPin p1PinIsPin (p1QD_pinFree R) (p1QD_pinFree R) ι T hTpf)
      let jb := (@drinHom R _ 8 (p1DiagQuiver true) (p1QD R true) ι T).toAlgebraHom b
      have c3 := congrArg (fun f ↦ f.toAlgebraHom jb)
        (@shuffleSwap2_comp_inclR2 R _ 8 8 (p1DiagQuiver true)
          (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T)
          D₀ Dp p1PinIsPin ip (p1QD_pinFree R) hpfP)
      have c4 := congrArg (fun f ↦ f.toAlgebraHom jb)
        (@shuffleDrinRHom_comp_inclL2 R _ 8 8
          (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T) (p1DiagQuiver true)
          Dp D₀ ip p1PinIsPin hpfP (p1QD_pinFree R) ι T hTpf)
      have c5 := congrArg (fun f ↦ f.toAlgebraHom jb)
        (@shuffleSwap2_comp_inclL2 R _ 8 8
          (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T)
          (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T)
          Dp Dp ip ip hpfP hpfP)
      have c6 := congrArg (fun f ↦ f.toAlgebraHom jb)
        (@shuffleDGA2ToDiag_comp_inclR2 R _ 8
          (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T) Dp ip hpfP)
      exact (congrArg (fun x ↦ s₆.toAlgebraHom (s₅.toAlgebraHom (s₄.toAlgebraHom (s₃.toAlgebraHom x)))) c2).trans
        ((congrArg (fun x ↦ s₆.toAlgebraHom (s₅.toAlgebraHom (s₄.toAlgebraHom x))) c3).trans
        ((congrArg (fun x ↦ s₆.toAlgebraHom (s₅.toAlgebraHom x)) c4).trans
        ((congrArg s₆.toAlgebraHom c5).trans c6)))
  have hcl_comp : CompactLocalization (s₂₆.comp s₁) := by
    have : s₂₆.comp s₁ = s₆.comp (s₅.comp (s₄.comp (s₃.comp (s₂.comp s₁)))) := by
      apply dgaHom_ext; intro _; rfl
    rw [this]
    exact ((((hcl₁.comp hcl₂).comp hcl₃).comp hcl₄).comp hcl₅).comp hcl₆
  refine ⟨hφ_eq ▸ hcl_comp, fun Y ↦ ?_⟩
  let s₁₃ := s₃.comp (s₂.comp s₁)
  let s₅₆ := s₆.comp s₅
  let s₅₆' := s₅.comp s₆'
  have hs₅₆_l : s₅₆'.comp s₅₆ = DifferentialGradedAlgebra.idHom _ := by
    apply dgaHom_ext; intro x
    have h6 := congrArg (fun f ↦ f.toAlgebraHom (s₅.toAlgebraHom x)) hs₆_l
    have h5 := congrArg (fun f ↦ f.toAlgebraHom x) hs₅_inv
    exact (congrArg s₅.toAlgebraHom h6).trans h5
  have hs₅₆_r : s₅₆.comp s₅₆' = DifferentialGradedAlgebra.idHom _ := by
    apply dgaHom_ext; intro x
    have h5 := congrArg (fun f ↦ f.toAlgebraHom (s₆'.toAlgebraHom x)) hs₅_inv
    have h6 := congrArg (fun f ↦ f.toAlgebraHom x) hs₆_r
    exact (congrArg s₆.toAlgebraHom h5).trans h6
  have hfac_tot : s₂₆.comp s₁ = s₅₆.comp (s₄.comp s₁₃) := by apply dgaHom_ext; intro _; rfl
  -- Pushforward of `fdTest2 R i₀ (T₀ k)` along `s₁` matches `shuffleTestR` on `s₁`'s target.
  have hpush2 : ∀ (i₀ : Fin 8) (k : ι),
      Nonempty (TwistCol.module (TwistCol.push s₁ (fdTest2 R i₀ (T₀ k)).toTwistCol) ≅
        TwistCol.module (@shuffleTestR R _ 8 8 (p1DiagQuiver true) (p1DiagQuiver true)
          D₀ D₀ p1PinIsPin p1PinIsPin (p1QD_pinFree R) (p1QD_pinFree R) ι T k i₀)) := by
    intro i₀ k
    refine ⟨twistCol_module_iso_of_data_eq _ _ (hsz k) (fun a ↦ hdeg k a) (fun a ↦ ?_) (fun a b ↦ ?_)⟩
    · change s₁.toAlgebraHom ((puncturedSquareFD R).idem
          (finProdFinEquiv (i₀, @DrinfeldTest.v R _ 8 (p1DiagQuiver false) (p1QD R false) (T₀ k) a))) =
        Finsupp.single (@shuffleNil2 8 8 (p1DiagQuiver true) (p1DiagQuiver true) p1PinIsPin p1PinIsPin i₀ _) 1
      rw [← psInclD_idem, ← psIncl1_comp_inclD R]
      change s₁.toAlgebraHom ((psIncl1 R).toAlgebraHom
        ((tensorHomPair (p1ForgetHom R) (p1DiagFD R).toDGA.idHom).toAlgebraHom _)) = _
      rw [tensorHomPair_tmul]
      dsimp only [s₁, psToShuffleBase]
      rw [psLiftPair_incl1_tmul]
      change (@shuffleInclL2 R _ 8 8 (p1DiagQuiver true) (p1DiagQuiver true)
          D₀ D₀ p1PinIsPin p1PinIsPin (p1QD_pinFree R) (p1QD_pinFree R)).toAlgebraHom
            (p1ForgetAlgHom R (@vertexIdempotent R (P1V false) _ (p1DiagQuiver false) (P1V.of false i₀))) *
        (@shuffleInclR2 R _ 8 8 (p1DiagQuiver true) (p1DiagQuiver true)
          D₀ D₀ p1PinIsPin p1PinIsPin (p1QD_pinFree R) (p1QD_pinFree R)).toAlgebraHom
            (p1ForgetAlgHom R (@vertexIdempotent R (P1V false) _ (p1DiagQuiver false)
              (P1V.of false (@DrinfeldTest.v R _ 8 (p1DiagQuiver false) (p1QD R false) (T₀ k) a)))) = _
      rw [p1ForgetAlgHom_vertexIdempotent, p1ForgetAlgHom_vertexIdempotent, hv k a]
      exact @shuffleInclL2_idem_mul_inclR2_idem R _ 8 8 (p1DiagQuiver true) (p1DiagQuiver true)
        D₀ D₀ p1PinIsPin p1PinIsPin (p1QD_pinFree R) (p1QD_pinFree R) i₀ _
    · change s₁.toAlgebraHom (psSliceD2 R i₀
          (@DrinfeldTest.δ R _ 8 (p1DiagQuiver false) (p1QD R false) (T₀ k) a b)) = _
      rw [psSliceD2, LinearMap.coe_mk, AddHom.coe_mk, ← psIncl1_comp_inclD R]
      change s₁.toAlgebraHom ((psIncl1 R).toAlgebraHom
        ((tensorHomPair (p1ForgetHom R) (p1DiagFD R).toDGA.idHom).toAlgebraHom _)) = _
      rw [tensorHomPair_tmul]
      dsimp only [s₁, psToShuffleBase]
      rw [psLiftPair_incl1_tmul]
      change (@shuffleInclL2 R _ 8 8 (p1DiagQuiver true) (p1DiagQuiver true)
          D₀ D₀ p1PinIsPin p1PinIsPin (p1QD_pinFree R) (p1QD_pinFree R)).toAlgebraHom
            (p1ForgetAlgHom R (@vertexIdempotent R (P1V false) _ (p1DiagQuiver false) (P1V.of false i₀))) *
        (@shuffleInclR2 R _ 8 8 (p1DiagQuiver true) (p1DiagQuiver true)
          D₀ D₀ p1PinIsPin p1PinIsPin (p1QD_pinFree R) (p1QD_pinFree R)).toAlgebraHom
            (p1ForgetAlgHom R (@DrinfeldTest.δ R _ 8 (p1DiagQuiver false) (p1QD R false) (T₀ k) a b)) = _
      rw [p1ForgetAlgHom_vertexIdempotent, hδ k a b]
      have he0 : (@shuffleInclL2 R _ 8 8 (p1DiagQuiver true) (p1DiagQuiver true)
            D₀ D₀ p1PinIsPin p1PinIsPin (p1QD_pinFree R) (p1QD_pinFree R)).toAlgebraHom
              (@vertexIdempotent R (Fin 8) _ (p1DiagQuiver true) i₀) *
          (@shuffleInclR2 R _ 8 8 (p1DiagQuiver true) (p1DiagQuiver true)
            D₀ D₀ p1PinIsPin p1PinIsPin (p1QD_pinFree R) (p1QD_pinFree R)).toAlgebraHom
              (@vertexIdempotent R (Fin 8) _ (p1DiagQuiver true)
                (@DrinfeldTest.v R _ 8 (p1DiagQuiver true) D₀ (T k) (cast (congrArg Fin (hsz k)) b))) =
          (@Finsupp.single _ R _ (@shuffleNil2 8 8 (p1DiagQuiver true) (p1DiagQuiver true) p1PinIsPin p1PinIsPin i₀
            (@DrinfeldTest.v R _ 8 (p1DiagQuiver true) D₀ (T k) (cast (congrArg Fin (hsz k)) b))) 1 :
            (psShuffleBase R).A) :=
        @shuffleInclL2_idem_mul_inclR2_idem R _ 8 8 (p1DiagQuiver true) (p1DiagQuiver true)
          D₀ D₀ p1PinIsPin p1PinIsPin (p1QD_pinFree R) (p1QD_pinFree R) i₀ _
      letI : Quiver.{0} (Fin 8) := p1DiagQuiver true
      have hcomm := @shuffleInclL2_comm_R2 R _ 8 8 (p1DiagQuiver true) (p1DiagQuiver true)
        D₀ D₀ p1PinIsPin p1PinIsPin (p1QD_pinFree R) (p1QD_pinFree R)
        0 _ _ _ (@vertexIdempotent_mem_gradeBy_zero R _ (Fin 8) (p1DiagQuiver true) ℤ _ D₀.degree i₀)
        ((T k).δ_mem (cast (congrArg Fin (hsz k)) a) (cast (congrArg Fin (hsz k)) b))
        (Or.inl (HasPinCount.vertexIdempotent (Q := p1DiagQuiver true) p1PinIsPin i₀))
      simp only [zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul] at hcomm
      have hrhs : (@shuffleInclR2 R _ 8 8 (p1DiagQuiver true) (p1DiagQuiver true)
            D₀ D₀ p1PinIsPin p1PinIsPin (p1QD_pinFree R) (p1QD_pinFree R)).toAlgebraHom
              ((T k).δ (cast (congrArg Fin (hsz k)) a) (cast (congrArg Fin (hsz k)) b)) *
          ((@shuffleInclL2 R _ 8 8 (p1DiagQuiver true) (p1DiagQuiver true)
            D₀ D₀ p1PinIsPin p1PinIsPin (p1QD_pinFree R) (p1QD_pinFree R)).toAlgebraHom
              (@vertexIdempotent R (Fin 8) _ (p1DiagQuiver true) i₀) *
          (@shuffleInclR2 R _ 8 8 (p1DiagQuiver true) (p1DiagQuiver true)
            D₀ D₀ p1PinIsPin p1PinIsPin (p1QD_pinFree R) (p1QD_pinFree R)).toAlgebraHom
              (@vertexIdempotent R (Fin 8) _ (p1DiagQuiver true)
                (@DrinfeldTest.v R _ 8 (p1DiagQuiver true) D₀ (T k) (cast (congrArg Fin (hsz k)) b)))) =
          (@shuffleInclL2 R _ 8 8 (p1DiagQuiver true) (p1DiagQuiver true)
            D₀ D₀ p1PinIsPin p1PinIsPin (p1QD_pinFree R) (p1QD_pinFree R)).toAlgebraHom
              (@vertexIdempotent R (Fin 8) _ (p1DiagQuiver true) i₀) *
          (@shuffleInclR2 R _ 8 8 (p1DiagQuiver true) (p1DiagQuiver true)
            D₀ D₀ p1PinIsPin p1PinIsPin (p1QD_pinFree R) (p1QD_pinFree R)).toAlgebraHom
              ((T k).δ (cast (congrArg Fin (hsz k)) a) (cast (congrArg Fin (hsz k)) b)) := by
        rw [← mul_assoc, hcomm, mul_assoc, ← map_mul, (T k).δ_right]
      exact hrhs.symm.trans (congrArg _ he0)
  -- Pushforward of `fdTest1 R (T₀ k) j₀` along `s₁₃` matches `shuffleTestR` on `s₁₃`'s target.
  have hpush1 : ∀ (k : ι) (j₀ : Fin 8),
      Nonempty (TwistCol.module (TwistCol.push s₁₃ (fdTest1 R (T₀ k) j₀).toTwistCol) ≅
        TwistCol.module (@shuffleTestR R _ 8 8
          (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T) (p1DiagQuiver true)
          Dp D₀ ip p1PinIsPin hpfP (p1QD_pinFree R) ι T k j₀)) := by
    intro k j₀
    have hs₁₃_D : ∀ (a b : (p1DiagFD R).toDGA.A),
        s₁₃.toAlgebraHom ((psInclD R).toAlgebraHom
          (a ᵍ⊗ₜ[R] b : (p1DiagFD R).toDGA.grading ᵍ⊗[R] (p1DiagFD R).toDGA.grading)) =
        (@shuffleInclR2 R _ 8 8
          (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T) (p1DiagQuiver true)
          Dp D₀ ip p1PinIsPin hpfP (p1QD_pinFree R)).toAlgebraHom (p1ForgetAlgHom R a) *
        (@shuffleInclL2 R _ 8 8
          (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T) (p1DiagQuiver true)
          Dp D₀ ip p1PinIsPin hpfP (p1QD_pinFree R)).toAlgebraHom
          ((@drinHom R _ 8 (p1DiagQuiver true) (p1QD R true) ι T).toAlgebraHom (p1ForgetAlgHom R b)) := by
      intro a b
      rw [← psIncl1_comp_inclD R]
      change s₃.toAlgebraHom (s₂.toAlgebraHom (s₁.toAlgebraHom ((psIncl1 R).toAlgebraHom
        ((tensorHomPair (p1ForgetHom R) (p1DiagFD R).toDGA.idHom).toAlgebraHom _)))) = _
      rw [tensorHomPair_tmul]
      dsimp only [s₁, psToShuffleBase]
      rw [psLiftPair_incl1_tmul, map_mul, map_mul]
      have hL2 := congrArg (fun f ↦ f.toAlgebraHom (p1ForgetAlgHom R a))
        (@shuffleDrinRHom_comp_inclL2 R _ 8 8 (p1DiagQuiver true) (p1DiagQuiver true)
          D₀ D₀ p1PinIsPin p1PinIsPin (p1QD_pinFree R) (p1QD_pinFree R) ι T hTpf)
      have hL3 := congrArg (fun f ↦ f.toAlgebraHom (p1ForgetAlgHom R a))
        (@shuffleSwap2_comp_inclL2 R _ 8 8 (p1DiagQuiver true)
          (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T)
          D₀ Dp p1PinIsPin ip (p1QD_pinFree R) hpfP)
      have hR2 := congrArg (fun f ↦ f.toAlgebraHom (p1ForgetAlgHom R b))
        (@shuffleDrinRHom_comp_inclR2 R _ 8 8 (p1DiagQuiver true) (p1DiagQuiver true)
          D₀ D₀ p1PinIsPin p1PinIsPin (p1QD_pinFree R) (p1QD_pinFree R) ι T hTpf)
      have hR3 := congrArg (fun f ↦ f.toAlgebraHom
          ((@drinHom R _ 8 (p1DiagQuiver true) (p1QD R true) ι T).toAlgebraHom (p1ForgetAlgHom R b)))
        (@shuffleSwap2_comp_inclR2 R _ 8 8 (p1DiagQuiver true)
          (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T)
          D₀ Dp p1PinIsPin ip (p1QD_pinFree R) hpfP)
      exact congrArg₂ (· * ·) ((congrArg s₃.toAlgebraHom hL2).trans hL3)
        ((congrArg s₃.toAlgebraHom hR2).trans hR3)
    have he_comm : ∀ {d : ℤ} {x : (@QuiverDGData.algebra R _ 8 (p1DiagQuiver true) D₀).A}
        (_ : IsPinFree (Q := p1DiagQuiver true) p1PinIsPin x),
        x ∈ (@QuiverDGData.algebra R _ 8 (p1DiagQuiver true) D₀).grading d →
        (@shuffleInclR2 R _ 8 8
          (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T) (p1DiagQuiver true)
          Dp D₀ ip p1PinIsPin hpfP (p1QD_pinFree R)).toAlgebraHom x *
        (@shuffleInclL2 R _ 8 8
          (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T) (p1DiagQuiver true)
          Dp D₀ ip p1PinIsPin hpfP (p1QD_pinFree R)).toAlgebraHom
          (@vertexIdempotent R (Fin 8) _ (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T) j₀) =
        (@shuffleInclL2 R _ 8 8
          (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T) (p1DiagQuiver true)
          Dp D₀ ip p1PinIsPin hpfP (p1QD_pinFree R)).toAlgebraHom
          (@vertexIdempotent R (Fin 8) _ (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T) j₀) *
        (@shuffleInclR2 R _ 8 8
          (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T) (p1DiagQuiver true)
          Dp D₀ ip p1PinIsPin hpfP (p1QD_pinFree R)).toAlgebraHom x := fun {_ _} hpf hx ↦ by
      have hc := @shuffleInclL2_comm_R2 R _ 8 8
        (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T) (p1DiagQuiver true)
        Dp D₀ ip p1PinIsPin hpfP (p1QD_pinFree R)
        0 _ _ _ (@vertexIdempotent_mem_gradeBy_zero R _ (Fin 8)
          (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T) ℤ _ Dp.degree j₀)
        hx (Or.inr hpf)
      simpa only [zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul] using hc
    refine ⟨twistCol_module_iso_of_data_eq _ _ (hsz k) (fun a ↦ hdeg k a) (fun a ↦ ?_) (fun a b ↦ ?_)⟩
    · change s₁₃.toAlgebraHom ((puncturedSquareFD R).idem
          (finProdFinEquiv (@DrinfeldTest.v R _ 8 (p1DiagQuiver false) (p1QD R false) (T₀ k) a, j₀))) = _
      rw [← psInclD_idem, hs₁₃_D]
      change (@shuffleInclR2 R _ 8 8 Qp (p1DiagQuiver true) Dp D₀ ip p1PinIsPin hpfP (p1QD_pinFree R)).toAlgebraHom
            (p1ForgetAlgHom R (@vertexIdempotent R (P1V false) _ (p1DiagQuiver false)
              (P1V.of false (@DrinfeldTest.v R _ 8 (p1DiagQuiver false) (p1QD R false) (T₀ k) a)))) *
          (@shuffleInclL2 R _ 8 8 Qp (p1DiagQuiver true) Dp D₀ ip p1PinIsPin hpfP (p1QD_pinFree R)).toAlgebraHom
            (@drinInclAlg R _ 8 (p1DiagQuiver true) (p1QD R true) ι T
              (p1ForgetAlgHom R (@vertexIdempotent R (P1V false) _ (p1DiagQuiver false) (P1V.of false j₀)))) = _
      rw [p1ForgetAlgHom_vertexIdempotent, p1ForgetAlgHom_vertexIdempotent,
        @drinInclAlg_vertexIdempotent R _ 8 (p1DiagQuiver true) (p1QD R true) ι T, hv k a]
      refine (he_comm (HasPinCount.vertexIdempotent (Q := p1DiagQuiver true) p1PinIsPin _)
        (@vertexIdempotent_mem_gradeBy_zero R _ (Fin 8) (p1DiagQuiver true) ℤ _
          (@QuiverDGData.degree R _ 8 (p1DiagQuiver true) D₀) _)).trans ?_
      exact @shuffleInclL2_idem_mul_inclR2_idem R _ 8 8
        (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T) (p1DiagQuiver true)
        Dp D₀ ip p1PinIsPin hpfP (p1QD_pinFree R) j₀ _
    · change s₁₃.toAlgebraHom (psSliceD1 R j₀ _) =
        (@shuffleInclR2 R _ 8 8
          (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T) (p1DiagQuiver true)
          Dp D₀ ip p1PinIsPin hpfP (p1QD_pinFree R)).toAlgebraHom _ * _
      rw [psSliceD1, LinearMap.coe_mk, AddHom.coe_mk, hs₁₃_D]
      change (@shuffleInclR2 R _ 8 8 Qp (p1DiagQuiver true) Dp D₀ ip p1PinIsPin hpfP (p1QD_pinFree R)).toAlgebraHom
            (p1ForgetAlgHom R (@DrinfeldTest.δ R _ 8 (p1DiagQuiver false) (p1QD R false) (T₀ k) a b)) *
          (@shuffleInclL2 R _ 8 8 Qp (p1DiagQuiver true) Dp D₀ ip p1PinIsPin hpfP (p1QD_pinFree R)).toAlgebraHom
            (@drinInclAlg R _ 8 (p1DiagQuiver true) (p1QD R true) ι T
              (p1ForgetAlgHom R (@vertexIdempotent R (P1V false) _ (p1DiagQuiver false) (P1V.of false j₀)))) = _
      rw [p1ForgetAlgHom_vertexIdempotent,
        @drinInclAlg_vertexIdempotent R _ 8 (p1DiagQuiver true) (p1QD R true) ι T, hδ k a b,
        ← @shuffleInclL2_idem_mul_inclR2_idem R _ 8 8
          (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T) (p1DiagQuiver true)
          Dp D₀ ip p1PinIsPin hpfP (p1QD_pinFree R) j₀ _,
        ← mul_assoc, he_comm (hTpf k _ _) (@DrinfeldTest.δ_mem R _ 8 (p1DiagQuiver true) D₀ (T k) _ _),
        mul_assoc, ← map_mul, @DrinfeldTest.δ_right R _ 8 (p1DiagQuiver true) D₀ (T k)]
      exact he_comm (hTpf k _ _) (@DrinfeldTest.δ_mem R _ 8 (p1DiagQuiver true) D₀ (T k) _ _)
  have hso2 : ∀ (Y₀₀) (i₀ : Fin 8) (k : ι),
      ShiftOrthogonal ((toDerivedCategory' (puncturedSquareFD R).toDGA).obj
          (TwistCol.module (fdTest2 R i₀ (T₀ k)).toTwistCol)) ((derivedRestriction s₁).obj Y₀₀) ↔
      ShiftOrthogonal ((toDerivedCategory' _).obj (TwistCol.module
          (@shuffleTestR R _ 8 8 (p1DiagQuiver true) (p1DiagQuiver true)
            D₀ D₀ p1PinIsPin p1PinIsPin (p1QD_pinFree R) (p1QD_pinFree R) ι T k i₀))) Y₀₀ := fun Y₀₀ i₀ k ↦ by
    obtain ⟨e⟩ := hpush2 i₀ k
    have hk1 : (acyclic' (puncturedSquareFD R).toDGA).leftOrthogonal
        ((toHomotopyCategory _).obj (TwistCol.module (fdTest2 R i₀ (T₀ k)).toTwistCol)) :=
      (fdDrinTestMod_hasFiniteVertexCell (puncturedSquareFD R) _).leftOrthogonal_acyclic
    have hk2 : (acyclic' _).leftOrthogonal
        ((toHomotopyCategory _).obj (TwistCol.module (TwistCol.push s₁ (fdTest2 R i₀ (T₀ k)).toTwistCol))) :=
      (acyclic' _).leftOrthogonal.prop_of_iso ((toHomotopyCategory _).mapIso e.symm)
        (@shuffleDrinR_test_leftOrthogonal R _ 8 8 (p1DiagQuiver true) (p1DiagQuiver true)
          D₀ D₀ p1PinIsPin p1PinIsPin (p1QD_pinFree R) (p1QD_pinFree R) ι T k i₀)
    rw [twistCol_push_shiftOrthogonal_iff s₁ _ hk1 hk2]
    exact ⟨fun h ↦ h.iso ((toDerivedCategory' _).mapIso e) (Iso.refl _),
      fun h ↦ h.iso ((toDerivedCategory' _).mapIso e.symm) (Iso.refl _)⟩
  have hso1 : ∀ (Y₁₀) (k : ι) (j₀ : Fin 8),
      ShiftOrthogonal ((toDerivedCategory' (puncturedSquareFD R).toDGA).obj
          (TwistCol.module (fdTest1 R (T₀ k) j₀).toTwistCol)) ((derivedRestriction s₁₃).obj Y₁₀) ↔
      ShiftOrthogonal ((toDerivedCategory' _).obj (TwistCol.module
          (@shuffleTestR R _ 8 8
            (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T) (p1DiagQuiver true)
            Dp D₀ ip p1PinIsPin hpfP (p1QD_pinFree R) ι T k j₀))) Y₁₀ := fun Y₁₀ k j₀ ↦ by
    obtain ⟨e⟩ := hpush1 k j₀
    have hk1 : (acyclic' (puncturedSquareFD R).toDGA).leftOrthogonal
        ((toHomotopyCategory _).obj (TwistCol.module (fdTest1 R (T₀ k) j₀).toTwistCol)) :=
      (fdDrinTestMod_hasFiniteVertexCell (puncturedSquareFD R) _).leftOrthogonal_acyclic
    have hk2 : (acyclic' _).leftOrthogonal
        ((toHomotopyCategory _).obj (TwistCol.module (TwistCol.push s₁₃ (fdTest1 R (T₀ k) j₀).toTwistCol))) :=
      (acyclic' _).leftOrthogonal.prop_of_iso ((toHomotopyCategory _).mapIso e.symm)
        (@shuffleDrinR_test_leftOrthogonal R _ 8 8
          (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T) (p1DiagQuiver true)
          Dp D₀ ip p1PinIsPin hpfP (p1QD_pinFree R) ι T k j₀)
    rw [twistCol_push_shiftOrthogonal_iff s₁₃ _ hk1 hk2]
    exact ⟨fun h ↦ h.iso ((toDerivedCategory' _).mapIso e) (Iso.refl _),
      fun h ↦ h.iso ((toDerivedCategory' _).mapIso e.symm) (Iso.refl _)⟩
  rw [← hφ_eq]
  constructor
  · intro hY
    let Y₀₀ := (derivedRestriction s₁').obj Y
    let e₁ : (derivedRestriction s₁).obj Y₀₀ ≅ Y :=
      (derivedRestrictionComp s₁ s₁').app Y ≪≫
        (eqToIso (by rw [shuffleBaseToPS_comp R])).app Y ≪≫ (derivedRestrictionIdIso _).app Y
    obtain ⟨Y₀₁, ⟨e₂⟩⟩ := (@exists_derivedRestriction_shuffleDrinR_iso_iff R _ 8 8
        (p1DiagQuiver true) (p1DiagQuiver true) D₀ D₀ p1PinIsPin p1PinIsPin
        (p1QD_pinFree R) (p1QD_pinFree R) wt₀ wt₀ ι T hTpf hwt₀ hwt₀ Y₀₀).mp
      fun k i₀ ↦ (hso2 Y₀₀ i₀ k).mp ((hY (.inr (i₀, k))).iso (Iso.refl _) e₁.symm)
    let Y₁₀ := (derivedRestriction s₃').obj Y₀₁
    let e₃ : (derivedRestriction s₃).obj Y₁₀ ≅ Y₀₁ :=
      (derivedRestrictionComp s₃ s₃').app Y₀₁ ≪≫
        (eqToIso (by rw [hs₃_l])).app Y₀₁ ≪≫ (derivedRestrictionIdIso _).app Y₀₁
    let e₁₃ : (derivedRestriction s₁₃).obj Y₁₀ ≅ Y :=
      (derivedRestrictionComp (s₂.comp s₁) s₃).symm.app Y₁₀ ≪≫
        (derivedRestrictionComp s₁ s₂).symm.app _ ≪≫
        (derivedRestriction s₁).mapIso ((derivedRestriction s₂).mapIso e₃ ≪≫ e₂) ≪≫ e₁
    obtain ⟨Y₁₁, ⟨e₄⟩⟩ := (@exists_derivedRestriction_shuffleDrinR_iso_iff R _ 8 8
        (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T) (p1DiagQuiver true)
        Dp D₀ ip p1PinIsPin hpfP (p1QD_pinFree R) _ wt₀ ι T hTpf hwtP hwt₀ Y₁₀).mp
      fun k j₀ ↦ (hso1 Y₁₀ k j₀).mp ((hY (.inl (k, j₀))).iso (Iso.refl _) e₁₃.symm)
    let Z := (derivedRestriction s₅₆').obj Y₁₁
    let e₅₆ : (derivedRestriction s₅₆).obj Z ≅ Y₁₁ :=
      (derivedRestrictionComp s₅₆ s₅₆').app Y₁₁ ≪≫
        (eqToIso (by rw [hs₅₆_l])).app Y₁₁ ≪≫ (derivedRestrictionIdIso _).app Y₁₁
    refine ⟨Z, ⟨(eqToIso (by rw [hfac_tot])).app Z ≪≫
      (derivedRestrictionComp (s₄.comp s₁₃) s₅₆).symm.app Z ≪≫
      (derivedRestrictionComp s₁₃ s₄).symm.app _ ≪≫
      (derivedRestriction s₁₃).mapIso ((derivedRestriction s₄).mapIso e₅₆ ≪≫ e₄) ≪≫ e₁₃⟩⟩
  · rintro ⟨Z, ⟨eZ⟩⟩ (⟨k, j₀⟩ | ⟨i₀, k⟩)
    · let e₁₄ : (derivedRestriction (s₁₃)).obj ((derivedRestriction s₄).obj ((derivedRestriction s₅₆).obj Z)) ≅ Y :=
        (derivedRestrictionComp s₁₃ s₄).app _ ≪≫ (derivedRestrictionComp (s₄.comp s₁₃) s₅₆).app Z ≪≫
          (eqToIso (by rw [hfac_tot])).symm.app Z ≪≫ eZ
      refine ((hso1 _ k j₀).mpr ?_).iso (Iso.refl _) e₁₄
      exact (@exists_derivedRestriction_shuffleDrinR_iso_iff R _ 8 8
        (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T) (p1DiagQuiver true)
        Dp D₀ ip p1PinIsPin hpfP (p1QD_pinFree R) _ wt₀ ι T hTpf hwtP hwt₀ _).mpr
        ⟨_, ⟨Iso.refl _⟩⟩ k j₀
    · let s₃₆ := s₅₆.comp (s₄.comp s₃)
      have hfac2 : s₂₆.comp s₁ = s₃₆.comp (s₂.comp s₁) := by apply dgaHom_ext; intro _; rfl
      let e₁₂ : (derivedRestriction s₁).obj ((derivedRestriction s₂).obj ((derivedRestriction s₃₆).obj Z)) ≅ Y :=
        (derivedRestrictionComp s₁ s₂).app _ ≪≫ (derivedRestrictionComp (s₂.comp s₁) s₃₆).app Z ≪≫
          (eqToIso (by rw [hfac2])).symm.app Z ≪≫ eZ
      refine ((hso2 _ i₀ k).mpr ?_).iso (Iso.refl _) e₁₂
      exact (@exists_derivedRestriction_shuffleDrinR_iso_iff R _ 8 8
        (p1DiagQuiver true) (p1DiagQuiver true) D₀ D₀ p1PinIsPin p1PinIsPin
        (p1QD_pinFree R) (p1QD_pinFree R) wt₀ wt₀ ι T hTpf hwt₀ hwt₀ _).mpr
        ⟨_, ⟨Iso.refl _⟩⟩ k i₀

/-- Canonical `FDDrinSolution` sending `fdDrinAlg` generators into the shuffle DG algebra. -/
def fdDrinToShuffleOf {ι : Type}
    (T₀ : ι → P1Test R false) (T : ι → P1Test R true)
    (hsz : ∀ k, @DrinfeldTest.size R _ 8 (p1DiagQuiver false) (p1QD R false) (T₀ k) =
      @DrinfeldTest.size R _ 8 (p1DiagQuiver true) (p1QD R true) (T k))
    (hv : ∀ k a, @DrinfeldTest.v R _ 8 (p1DiagQuiver false) (p1QD R false) (T₀ k) a =
      @DrinfeldTest.v R _ 8 (p1DiagQuiver true) (p1QD R true) (T k) (cast (congrArg Fin (hsz k)) a))
    (hdeg : ∀ k a, @DrinfeldTest.deg R _ 8 (p1DiagQuiver false) (p1QD R false) (T₀ k) a =
      @DrinfeldTest.deg R _ 8 (p1DiagQuiver true) (p1QD R true) (T k) (cast (congrArg Fin (hsz k)) a))
    (hδ : ∀ k a b,
      p1ForgetAlgHom R (@DrinfeldTest.δ R _ 8 (p1DiagQuiver false) (p1QD R false) (T₀ k) a b) =
      @DrinfeldTest.δ R _ 8 (p1DiagQuiver true) (p1QD R true) (T k)
        (cast (congrArg Fin (hsz k)) a) (cast (congrArg Fin (hsz k)) b))
    (hpfT : ∀ {i j : Fin 8}
      (e : @Quiver.Hom (Fin 8) (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T) i j),
      letI : Quiver.{0} (Fin 8) := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T
      IsPinFree (p1DrinIsPin R T)
        ((@drinData R _ 8 (p1DiagQuiver true) (p1QD R true) ι T).boundary e))
    (psT : (ι × Fin 8) ⊕ (Fin 8 × ι) → FDDrinfeldTest (puncturedSquareFD R))
    (hpsT_l : ∀ k j₀, psT (.inl (k, j₀)) = fdTest1 R (T₀ k) j₀)
    (hpsT_r : ∀ i₀ k, psT (.inr (i₀, k)) = fdTest2 R i₀ (T₀ k)) :
    FDDrinSolution (B := puncturedSquareFD R) psT
      (psLiftPair
        ((@shuffleInclL R _ 8 (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T)
          (@drinData R _ 8 (p1DiagQuiver true) (p1QD R true) ι T) (p1DrinIsPin R T) hpfT).comp
          (@drinHom R _ 8 (p1DiagQuiver true) (p1QD R true) ι T))
        ((@shuffleInclR R _ 8 (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T)
          (@drinData R _ 8 (p1DiagQuiver true) (p1QD R true) ι T) (p1DrinIsPin R T) hpfT).comp
          (@drinHom R _ 8 (p1DiagQuiver true) (p1QD R true) ι T))
        (psLiftPair_of_drinShuffle R T hpfT).1 (psLiftPair_of_drinShuffle R T hpfT).2) := by
  let Dp := @drinData R _ 8 (p1DiagQuiver true) (p1QD R true) ι T
  let S := @shuffleDGA R _ 8 (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T)
    Dp (p1DrinIsPin R T) hpfT
  let iL := @shuffleInclL R _ 8 (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T)
    Dp (p1DrinIsPin R T) hpfT
  let iR := @shuffleInclR R _ 8 (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T)
    Dp (p1DrinIsPin R T) hpfT
  let j := @drinHom R _ 8 (p1DiagQuiver true) (p1QD R true) ι T
  let φ := psLiftPair (iL.comp j) (iR.comp j)
    (psLiftPair_of_drinShuffle R T hpfT).1 (psLiftPair_of_drinShuffle R T hpfT).2
  have hpsT_eq : psT = fun
      | .inl (k, j₀) => fdTest1 R (T₀ k) j₀
      | .inr (i₀, k) => fdTest2 R i₀ (T₀ k) := funext fun p ↦ by
    rcases p with ⟨k, j₀⟩ | ⟨i₀, k⟩
    · exact hpsT_l k j₀
    · exact hpsT_r i₀ k
  subst hpsT_eq
  letI : Quiver.{0} (Fin 8) := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T
  let DA := @QuiverDGData.algebra R _ 8 (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T) Dp
  let eP : Fin 8 → DA.A :=
    @vertexIdempotent R (Fin 8) _ (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T)
  have heP_mem : ∀ v, eP v ∈ DA.grading 0 := fun v ↦
    vertexIdempotent_mem_gradeBy_zero Dp.degree v
  have heP_d : ∀ v, DA.d (eP v) = 0 := fun v ↦
    liftDerivation_vertexIdempotent R Dp.degree Dp.boundary v
  have heP_idem : ∀ v, eP v * eP v = eP v := fun v ↦
    @vertexIdempotent_mul_self R (Fin 8) _ (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T) v
  have heP_pf : ∀ v, IsPinFree (Q := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T) (p1DrinIsPin R T) (eP v) := fun v ↦
    HasPinCount.vertexIdempotent (Q := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T) (p1DrinIsPin R T) v
  have hcommR : ∀ (v : Fin 8) (x : DA.A),
      iR.toAlgebraHom (eP v) * iL.toAlgebraHom x = iL.toAlgebraHom x * iR.toAlgebraHom (eP v) := fun v x ↦ by
    induction x using DirectSum.Decomposition.inductionOn DA.grading with
    | zero => simp
    | add _ _ h1 h2 => simp only [map_add, mul_add, add_mul, h1, h2]
    | @homogeneous dx x =>
      have hc := @shuffleInclL_comm_R R _ 8
        (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T) Dp (p1DrinIsPin R T) hpfT
        dx 0 x.1 (eP v) x.2 (heP_mem v) (Or.inr (heP_pf v))
      simpa only [mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul] using hc
  have hcommL : ∀ (v : Fin 8) (y : DA.A),
      iR.toAlgebraHom y * iL.toAlgebraHom (eP v) = iL.toAlgebraHom (eP v) * iR.toAlgebraHom y := fun v y ↦ by
    induction y using DirectSum.Decomposition.inductionOn DA.grading with
    | zero => simp
    | add _ _ h1 h2 => simp only [map_add, mul_add, add_mul, h1, h2]
    | @homogeneous dy y =>
      have hc := @shuffleInclL_comm_R R _ 8
        (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T) Dp (p1DrinIsPin R T) hpfT
        0 dy (eP v) y.1 (heP_mem v) y.2 (Or.inl (heP_pf v))
      simpa only [zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul] using hc
  have hφ_D : ∀ (a b : (p1DiagFD R).toDGA.A),
      φ.toAlgebraHom ((psInclD R).toAlgebraHom
        (a ᵍ⊗ₜ[R] b : (p1DiagFD R).toDGA.grading ᵍ⊗[R] (p1DiagFD R).toDGA.grading)) =
      iL.toAlgebraHom (j.toAlgebraHom (p1ForgetAlgHom R a)) *
        iR.toAlgebraHom (j.toAlgebraHom (p1ForgetAlgHom R b)) := fun a b ↦ by
    rw [← psIncl1_comp_inclD R]
    change φ.toAlgebraHom ((psIncl1 R).toAlgebraHom
      ((tensorHomPair (p1ForgetHom R) (p1DiagFD R).toDGA.idHom).toAlgebraHom _)) = _
    rw [tensorHomPair_tmul]
    exact psLiftPair_incl1_tmul _ _ _ _ _ _
  have hφ_e : ∀ (i₀ j₀ : Fin 8),
      φ.toAlgebraHom ((puncturedSquareFD R).idem (finProdFinEquiv (i₀, j₀))) =
        iL.toAlgebraHom (eP i₀) * iR.toAlgebraHom (eP j₀) := fun i₀ j₀ ↦ by
    rw [← psInclD_idem, hφ_D]
    change iL.toAlgebraHom (@drinInclAlg R _ 8 (p1DiagQuiver true) (p1QD R true) ι T
        (p1ForgetAlgHom R (@vertexIdempotent R (P1V false) _ (p1DiagQuiver false) (P1V.of false i₀)))) *
      iR.toAlgebraHom (@drinInclAlg R _ 8 (p1DiagQuiver true) (p1QD R true) ι T
        (p1ForgetAlgHom R (@vertexIdempotent R (P1V false) _ (p1DiagQuiver false) (P1V.of false j₀)))) = _
    rw [p1ForgetAlgHom_vertexIdempotent, p1ForgetAlgHom_vertexIdempotent,
      @drinInclAlg_vertexIdempotent R _ 8 (p1DiagQuiver true) (p1QD R true) ι T,
      @drinInclAlg_vertexIdempotent R _ 8 (p1DiagQuiver true) (p1QD R true) ι T]; rfl
  let cF : ∀ k, Fin (@DrinfeldTest.size R _ 8 (p1DiagQuiver false) (p1QD R false) (T₀ k)) →
      Fin (@DrinfeldTest.size R _ 8 (p1DiagQuiver true) (p1QD R true) (T k)) :=
    fun k a ↦ cast (congrArg Fin (hsz k)) a
  let gen : ∀ k, Fin (@DrinfeldTest.size R _ 8 (p1DiagQuiver false) (p1QD R false) (T₀ k)) →
      Fin (@DrinfeldTest.size R _ 8 (p1DiagQuiver false) (p1QD R false) (T₀ k)) → DA.A :=
    fun k a b ↦ @drinGen R _ 8 (p1DiagQuiver true) (p1QD R true) ι T k (cF k a) (cF k b)
  refine
    { H := fun p a b ↦ match p with
        | .inl (k, j₀) => iL.toAlgebraHom (gen k a b) * iR.toAlgebraHom (eP j₀)
        | .inr (i₀, k) => iL.toAlgebraHom (eP i₀) * iR.toAlgebraHom (gen k a b)
      H_mem := fun p a b ↦ by
        rcases p with ⟨k, j₀⟩ | ⟨i₀, k⟩
        · have hm := SetLike.mul_mem_graded
            (iL.map_grading _ _ (@drinGen_mem R _ 8 (p1DiagQuiver true) (p1QD R true) ι T k (cF k a) (cF k b)))
            (iR.map_grading 0 _ (heP_mem j₀))
          rwa [add_zero, ← hdeg k a, ← hdeg k b] at hm
        · have hm := SetLike.mul_mem_graded
            (iL.map_grading 0 _ (heP_mem i₀))
            (iR.map_grading _ _ (@drinGen_mem R _ 8 (p1DiagQuiver true) (p1QD R true) ι T k (cF k a) (cF k b)))
          rwa [zero_add, ← hdeg k a, ← hdeg k b] at hm
      H_left := fun p a b ↦ by
        rcases p with ⟨k, j₀⟩ | ⟨i₀, k⟩
        · change φ.toAlgebraHom ((puncturedSquareFD R).idem
              (finProdFinEquiv (@DrinfeldTest.v R _ 8 (p1DiagQuiver false) (p1QD R false) (T₀ k) a, j₀))) *
              (iL.toAlgebraHom (gen k a b) * iR.toAlgebraHom (eP j₀)) = _
          rw [hφ_e, mul_assoc, ← mul_assoc (iR.toAlgebraHom (eP j₀)), hcommR, mul_assoc,
            ← mul_assoc (iL.toAlgebraHom _), ← map_mul, ← map_mul, hv k a,
            @drinGen_l R _ 8 (p1DiagQuiver true) (p1QD R true) ι T k (cF k a) (cF k b), heP_idem]
        · change φ.toAlgebraHom ((puncturedSquareFD R).idem
              (finProdFinEquiv (i₀, @DrinfeldTest.v R _ 8 (p1DiagQuiver false) (p1QD R false) (T₀ k) a))) *
              (iL.toAlgebraHom (eP i₀) * iR.toAlgebraHom (gen k a b)) = _
          rw [hφ_e, mul_assoc, ← mul_assoc (iR.toAlgebraHom _), hcommL, mul_assoc,
            ← mul_assoc (iL.toAlgebraHom (eP i₀)), ← map_mul, ← map_mul, hv k a,
            @drinGen_l R _ 8 (p1DiagQuiver true) (p1QD R true) ι T k (cF k a) (cF k b), heP_idem]
      H_right := fun p a b ↦ by
        rcases p with ⟨k, j₀⟩ | ⟨i₀, k⟩
        · change (iL.toAlgebraHom (gen k a b) * iR.toAlgebraHom (eP j₀)) *
              φ.toAlgebraHom ((puncturedSquareFD R).idem
                (finProdFinEquiv (@DrinfeldTest.v R _ 8 (p1DiagQuiver false) (p1QD R false) (T₀ k) b, j₀))) = _
          rw [hφ_e, mul_assoc, ← mul_assoc (iR.toAlgebraHom (eP j₀)), hcommR, mul_assoc,
            ← mul_assoc (iL.toAlgebraHom _), ← map_mul, ← map_mul, hv k b,
            @drinGen_r R _ 8 (p1DiagQuiver true) (p1QD R true) ι T k (cF k a) (cF k b), heP_idem]
        · change (iL.toAlgebraHom (eP i₀) * iR.toAlgebraHom (gen k a b)) *
              φ.toAlgebraHom ((puncturedSquareFD R).idem
                (finProdFinEquiv (i₀, @DrinfeldTest.v R _ 8 (p1DiagQuiver false) (p1QD R false) (T₀ k) b))) = _
          rw [hφ_e, mul_assoc, ← mul_assoc (iR.toAlgebraHom _), hcommL, mul_assoc,
            ← mul_assoc (iL.toAlgebraHom (eP i₀)), ← map_mul, ← map_mul, hv k b,
            @drinGen_r R _ 8 (p1DiagQuiver true) (p1QD R true) ι T k (cF k a) (cF k b), heP_idem]
      H_d := fun p a b ↦ by
        rcases p with ⟨k, j₀⟩ | ⟨i₀, k⟩
        · have hleib := S.leibniz _ 0 _ _
            (iL.map_grading _ _ (@drinGen_mem R _ 8 (p1DiagQuiver true) (p1QD R true) ι T k (cF k a) (cF k b)))
            (iR.map_grading 0 _ (heP_mem j₀))
          rw [← iL.map_d, ← iR.map_d, heP_d, map_zero, mul_zero, smul_zero, add_zero] at hleib
          have hdg := @drin_d_gen R _ 8 (p1DiagQuiver true) (p1QD R true) ι T k (cF k a) (cF k b)
          dsimp only [drinGenBoundary] at hdg
          have hsum_cast : ∀ f : Fin (@DrinfeldTest.size R _ 8 (p1DiagQuiver true) (p1QD R true) (T k)) → DA.A,
              ∑ c, f c = ∑ c, f (cF k c) := fun f ↦
            (Fintype.sum_equiv (Equiv.cast (congrArg Fin (hsz k))) (fun c ↦ f (cF k c)) f fun _ ↦ rfl).symm
          have hsg : @dSign R _ 8 (p1DiagQuiver true) (p1QD R true) (T k) (cF k a) =
              fdSign (fdTest1 R (T₀ k) j₀) a := congrArg (fun z : ℤ ↦ (z.negOnePow : ℤ)) (hdeg k a).symm
          have hdel1 : ∀ x y, φ.toAlgebraHom (psSliceD1 R j₀
                (@DrinfeldTest.δ R _ 8 (p1DiagQuiver false) (p1QD R false) (T₀ k) x y)) =
              iL.toAlgebraHom (@drinDelta R _ 8 (p1DiagQuiver true) (p1QD R true) ι T k (cF k x) (cF k y)) *
                iR.toAlgebraHom (eP j₀) := fun x y ↦ by
            rw [psSliceD1, LinearMap.coe_mk, AddHom.coe_mk, hφ_D, hδ k x y]
            change iL.toAlgebraHom _ * iR.toAlgebraHom
              (@drinInclAlg R _ 8 (p1DiagQuiver true) (p1QD R true) ι T
                (p1ForgetAlgHom R (@vertexIdempotent R (P1V false) _ (p1DiagQuiver false) (P1V.of false j₀)))) = _
            rw [p1ForgetAlgHom_vertexIdempotent,
              @drinInclAlg_vertexIdempotent R _ 8 (p1DiagQuiver true) (p1QD R true) ι T]; rfl
          change S.d (iL.toAlgebraHom (gen k a b) * iR.toAlgebraHom (eP j₀)) = _
          rw [hleib, show DA.d (gen k a b) = _ from hdg, map_sub, map_sub, map_zsmul, map_zsmul,
            hsum_cast, hsum_cast, map_sum, map_sum, sub_mul, sub_mul, smul_mul_assoc, smul_mul_assoc,
            Finset.sum_mul, Finset.sum_mul, hsg]
          congr 1
          · congr 1
            · by_cases hab : a = b
              · subst hab; rw [if_pos rfl, if_pos rfl,
                  map_zsmul, smul_mul_assoc]; congr 1
                change iL.toAlgebraHom (eP _) * iR.toAlgebraHom (eP j₀) =
                  φ.toAlgebraHom ((puncturedSquareFD R).idem
                    (finProdFinEquiv (@DrinfeldTest.v R _ 8 (p1DiagQuiver false) (p1QD R false) (T₀ k) a, j₀)))
                rw [hφ_e, hv k a]
              · have hab' : cF k a ≠ cF k b := fun h ↦
                  hab (by simpa [cF] using congrArg (cast (congrArg Fin (hsz k).symm)) h)
                rw [if_neg hab', if_neg hab, map_zero, zero_mul]
            · congr 1; refine Finset.sum_congr rfl fun c _ ↦ ?_
              change iL.toAlgebraHom _ * iR.toAlgebraHom (eP j₀) =
                φ.toAlgebraHom (psSliceD1 R j₀ _) * (iL.toAlgebraHom (gen k c b) * iR.toAlgebraHom (eP j₀))
              rw [hdel1 a c, mul_assoc, ← mul_assoc (iR.toAlgebraHom (eP j₀)), hcommR, mul_assoc,
                ← mul_assoc (iL.toAlgebraHom _), ← map_mul, ← map_mul, heP_idem]
          · congr 1; refine Finset.sum_congr rfl fun c _ ↦ ?_
            change iL.toAlgebraHom _ * iR.toAlgebraHom (eP j₀) =
              (iL.toAlgebraHom (gen k a c) * iR.toAlgebraHom (eP j₀)) * φ.toAlgebraHom (psSliceD1 R j₀ _)
            rw [hdel1 c b, mul_assoc, ← mul_assoc (iR.toAlgebraHom (eP j₀)), hcommR, mul_assoc,
              ← mul_assoc (iL.toAlgebraHom _), ← map_mul, ← map_mul, heP_idem]
        · have hleib := S.leibniz 0 _ _ _
            (iL.map_grading 0 _ (heP_mem i₀))
            (iR.map_grading _ _ (@drinGen_mem R _ 8 (p1DiagQuiver true) (p1QD R true) ι T k (cF k a) (cF k b)))
          rw [← iL.map_d, ← iR.map_d, heP_d, map_zero, zero_mul, zero_add, Int.negOnePow_zero,
            Units.val_one, one_zsmul] at hleib
          have hdg := @drin_d_gen R _ 8 (p1DiagQuiver true) (p1QD R true) ι T k (cF k a) (cF k b)
          dsimp only [drinGenBoundary] at hdg
          have hsum_cast : ∀ f : Fin (@DrinfeldTest.size R _ 8 (p1DiagQuiver true) (p1QD R true) (T k)) → DA.A,
              ∑ c, f c = ∑ c, f (cF k c) := fun f ↦
            (Fintype.sum_equiv (Equiv.cast (congrArg Fin (hsz k))) (fun c ↦ f (cF k c)) f fun _ ↦ rfl).symm
          have hsg : @dSign R _ 8 (p1DiagQuiver true) (p1QD R true) (T k) (cF k a) =
              fdSign (fdTest2 R i₀ (T₀ k)) a := congrArg (fun z : ℤ ↦ (z.negOnePow : ℤ)) (hdeg k a).symm
          have hdel2 : ∀ x y, φ.toAlgebraHom (psSliceD2 R i₀
                (@DrinfeldTest.δ R _ 8 (p1DiagQuiver false) (p1QD R false) (T₀ k) x y)) =
              iL.toAlgebraHom (eP i₀) *
                iR.toAlgebraHom (@drinDelta R _ 8 (p1DiagQuiver true) (p1QD R true) ι T k (cF k x) (cF k y)) := fun x y ↦ by
            rw [psSliceD2, LinearMap.coe_mk, AddHom.coe_mk, hφ_D, hδ k x y]
            change iL.toAlgebraHom
              (@drinInclAlg R _ 8 (p1DiagQuiver true) (p1QD R true) ι T
                (p1ForgetAlgHom R (@vertexIdempotent R (P1V false) _ (p1DiagQuiver false) (P1V.of false i₀)))) *
              iR.toAlgebraHom _ = _
            rw [p1ForgetAlgHom_vertexIdempotent,
              @drinInclAlg_vertexIdempotent R _ 8 (p1DiagQuiver true) (p1QD R true) ι T]; rfl
          change S.d (iL.toAlgebraHom (eP i₀) * iR.toAlgebraHom (gen k a b)) = _
          rw [hleib, show DA.d (gen k a b) = _ from hdg, map_sub, map_sub, map_zsmul, map_zsmul,
            hsum_cast, hsum_cast, map_sum, map_sum, mul_sub, mul_sub, mul_smul_comm, mul_smul_comm,
            Finset.mul_sum, Finset.mul_sum, hsg]
          congr 1
          · congr 1
            · by_cases hab : a = b
              · subst hab; rw [if_pos rfl, if_pos rfl,
                  map_zsmul, mul_smul_comm]; congr 1
                change iL.toAlgebraHom (eP i₀) * iR.toAlgebraHom (eP _) =
                  φ.toAlgebraHom ((puncturedSquareFD R).idem
                    (finProdFinEquiv (i₀, @DrinfeldTest.v R _ 8 (p1DiagQuiver false) (p1QD R false) (T₀ k) a)))
                rw [hφ_e, hv k a]
              · have hab' : cF k a ≠ cF k b := fun h ↦
                  hab (by simpa [cF] using congrArg (cast (congrArg Fin (hsz k).symm)) h)
                rw [if_neg hab', if_neg hab, map_zero, mul_zero]
            · congr 1; refine Finset.sum_congr rfl fun c _ ↦ ?_
              change iL.toAlgebraHom (eP i₀) * iR.toAlgebraHom _ =
                φ.toAlgebraHom (psSliceD2 R i₀ _) * (iL.toAlgebraHom (eP i₀) * iR.toAlgebraHom (gen k c b))
              rw [hdel2 a c, mul_assoc, ← mul_assoc (iR.toAlgebraHom _), hcommL, mul_assoc,
                ← mul_assoc (iL.toAlgebraHom (eP i₀)), ← map_mul, ← map_mul, heP_idem]
          · congr 1; refine Finset.sum_congr rfl fun c _ ↦ ?_
            change iL.toAlgebraHom (eP i₀) * iR.toAlgebraHom _ =
              (iL.toAlgebraHom (eP i₀) * iR.toAlgebraHom (gen k a c)) * φ.toAlgebraHom (psSliceD2 R i₀ _)
            rw [hdel2 c b, mul_assoc, ← mul_assoc (iR.toAlgebraHom _), hcommL, mul_assoc,
              ← mul_assoc (iL.toAlgebraHom (eP i₀)), ← map_mul, ← map_mul, heP_idem] }

private lemma bijective_cohomologyMap_of_same_essImage {A B C : DifferentialGradedAlgebra.{0, 0} R}
    {ι : Type} (K : ι → derivedCategory' A)
    {φ₁ : A.Hom B} {φ₂ : A.Hom C} (ψ : B.Hom C) (hcomp : ψ.comp φ₁ = φ₂)
    (h1 : IsHomologicalEpi φ₁) (h2 : IsHomologicalEpi φ₂)
    (hess1 : ∀ Y, (∀ i, ShiftOrthogonal (K i) Y) ↔ ∃ Z, Nonempty ((derivedRestriction φ₁).obj Z ≅ Y))
    (hess2 : ∀ Y, (∀ i, ShiftOrthogonal (K i) Y) ↔ ∃ Z, Nonempty ((derivedRestriction φ₂).obj Z ≅ Y)) :
    ∀ k : ℤ, Function.Bijective (ψ.cohomologyMap k) := by
  have hψ : IsHomologicalEpi ψ := isHomologicalEpi_of_comp_right h1 (hcomp.symm ▸ h2)
  let regB := (toDerivedCategory' B).obj (regularModule B)
  have hloc : ∀ i, ShiftOrthogonal (K i) ((derivedRestriction φ₁).obj regB) :=
    (hess1 _).mpr ⟨regB, ⟨Iso.refl _⟩⟩
  obtain ⟨Z, ⟨eZ⟩⟩ := (hess2 _).mp hloc
  have eR : (derivedRestriction φ₁).obj ((derivedRestriction ψ).obj Z) ≅
      (derivedRestriction φ₁).obj regB :=
    (derivedRestrictionComp φ₁ ψ).app Z ≪≫ (eqToIso (by rw [hcomp])).app Z ≪≫ eZ
  obtain ⟨hfull, hfaith⟩ := (isHomologicalEpi_iff_fullyFaithful φ₁).mp h1
  let e : (derivedRestriction ψ).obj Z ≅ regB :=
    (Functor.FullyFaithful.ofFullyFaithful (derivedRestriction φ₁)).preimageIso eR
  exact bijective_cohomologyMap_of_lift_regular ψ hψ Z e

end GeneralFamily

/-! ## Section 5: Main theorems for `psShuffleU` and `psShuffleV` -/

section Main

variable (R : Type) [CommRing R]

private lemma psTestsU_bundle :
    CompactLocalization (psShuffleUHom R) ∧
      ∀ Y : derivedCategory' (puncturedSquareFD R).toDGA,
        (∀ p, ShiftOrthogonal ((toDerivedCategory' (puncturedSquareFD R).toDGA).obj
            (TwistCol.module (psTestsU R p).toTwistCol)) Y) ↔
          ∃ Z, Nonempty ((derivedRestriction (psShuffleUHom R)).obj Z ≅ Y) :=
  psTestsOf_bundle (p1TestsU R false) (p1TestsU R true)
    (p1TestsU_size R) (p1TestsU_v R) (p1TestsU_deg R) (p1ForgetAlgHom_p1TestsU_delta R)
    (p1DrinU_pinFree R) (psTestsU R) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private lemma psTestsV_bundle :
    CompactLocalization (psShuffleVHom R) ∧
      ∀ Y : derivedCategory' (puncturedSquareFD R).toDGA,
        (∀ p, ShiftOrthogonal ((toDerivedCategory' (puncturedSquareFD R).toDGA).obj
            (TwistCol.module (psTestsV R p).toTwistCol)) Y) ↔
          ∃ Z, Nonempty ((derivedRestriction (psShuffleVHom R)).obj Z ≅ Y) :=
  psTestsOf_bundle (p1TestsV R false) (p1TestsV R true)
    (p1TestsV_size R) (p1TestsV_v R) (p1TestsV_deg R) (p1ForgetAlgHom_p1TestsV_delta R)
    (p1DrinV_pinFree R) (psTestsV R) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `psShuffleUHom R` is a compact localization. -/
theorem psShuffleUHom_compactLocalization : CompactLocalization (psShuffleUHom R) :=
  (psTestsU_bundle R).1

/-- `psShuffleVHom R` is a compact localization. -/
theorem psShuffleVHom_compactLocalization : CompactLocalization (psShuffleVHom R) :=
  (psTestsV_bundle R).1

/-- `psShuffleUHom R` is a homological epimorphism. -/
theorem isHomologicalEpi_psShuffleUHom : IsHomologicalEpi (psShuffleUHom R) :=
  (psShuffleUHom_compactLocalization R).epi

/-- `psShuffleVHom R` is a homological epimorphism. -/
theorem isHomologicalEpi_psShuffleVHom : IsHomologicalEpi (psShuffleVHom R) :=
  (psShuffleVHom_compactLocalization R).epi

/-- Essential image of `derivedRestriction (psShuffleUHom R)` is cut out by `psTestsU R`. -/
theorem exists_derivedRestriction_psShuffleU_iso_iff
    (Y : derivedCategory' (puncturedSquareFD R).toDGA) :
    (∀ p, ShiftOrthogonal ((toDerivedCategory' (puncturedSquareFD R).toDGA).obj
        (TwistCol.module (psTestsU R p).toTwistCol)) Y) ↔
      ∃ Z, Nonempty ((derivedRestriction (psShuffleUHom R)).obj Z ≅ Y) :=
  (psTestsU_bundle R).2 Y

/-- Essential image of `derivedRestriction (psShuffleVHom R)` is cut out by `psTestsV R`. -/
theorem exists_derivedRestriction_psShuffleV_iso_iff
    (Y : derivedCategory' (puncturedSquareFD R).toDGA) :
    (∀ p, ShiftOrthogonal ((toDerivedCategory' (puncturedSquareFD R).toDGA).obj
        (TwistCol.module (psTestsV R p).toTwistCol)) Y) ↔
      ∃ Z, Nonempty ((derivedRestriction (psShuffleVHom R)).obj Z ≅ Y) :=
  (psTestsV_bundle R).2 Y

/-- Canonical comparison DG algebra map `psLocU R → psShuffleU R`. -/
def psLocToShuffleU : (psLocU R).Hom (psShuffleU R) :=
  (fdDrinToShuffleOf (p1TestsU R false) (p1TestsU R true)
    (p1TestsU_size R) (p1TestsU_v R) (p1TestsU_deg R) (p1ForgetAlgHom_p1TestsU_delta R)
    (p1DrinU_pinFree R) (psTestsU R) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)).dgHom

/-- Canonical comparison DG algebra map `psLocV R → psShuffleV R`. -/
def psLocToShuffleV : (psLocV R).Hom (psShuffleV R) :=
  (fdDrinToShuffleOf (p1TestsV R false) (p1TestsV R true)
    (p1TestsV_size R) (p1TestsV_v R) (p1TestsV_deg R) (p1ForgetAlgHom_p1TestsV_delta R)
    (p1DrinV_pinFree R) (psTestsV R) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)).dgHom

lemma psLocToShuffleU_comp : (psLocToShuffleU R).comp (psLocUHom R) = psShuffleUHom R :=
  FDDrinSolution.dgHom_comp _

lemma psLocToShuffleV_comp : (psLocToShuffleV R).comp (psLocVHom R) = psShuffleVHom R :=
  FDDrinSolution.dgHom_comp _

/-- `psLocToShuffleU R` is a quasi-isomorphism (induces a bijection on cohomology in every degree). -/
theorem psLocToShuffleU_bijective_cohomologyMap (k : ℤ) :
    Function.Bijective ((psLocToShuffleU R).cohomologyMap k) :=
  bijective_cohomologyMap_of_same_essImage
    (fun p ↦ (toDerivedCategory' (puncturedSquareFD R).toDGA).obj
      (TwistCol.module (psTestsU R p).toTwistCol))
    (psLocToShuffleU R) (psLocToShuffleU_comp R)
    (isHomologicalEpi_psLocUHom R) (isHomologicalEpi_psShuffleUHom R)
    (fdDrinHom_shiftOrthogonal_iff (puncturedSquareFD R) (psTestsU R))
    (exists_derivedRestriction_psShuffleU_iso_iff R) k

/-- `psLocToShuffleV R` is a quasi-isomorphism (induces a bijection on cohomology in every degree). -/
theorem psLocToShuffleV_bijective_cohomologyMap (k : ℤ) :
    Function.Bijective ((psLocToShuffleV R).cohomologyMap k) :=
  bijective_cohomologyMap_of_same_essImage
    (fun p ↦ (toDerivedCategory' (puncturedSquareFD R).toDGA).obj
      (TwistCol.module (psTestsV R p).toTwistCol))
    (psLocToShuffleV R) (psLocToShuffleV_comp R)
    (isHomologicalEpi_psLocVHom R) (isHomologicalEpi_psShuffleVHom R)
    (fdDrinHom_shiftOrthogonal_iff (puncturedSquareFD R) (psTestsV R))
    (exists_derivedRestriction_psShuffleV_iso_iff R) k

/-- Derived equivalence `D(psLocU R) ≌ D(psShuffleU R)` induced by `psLocToShuffleU R`. -/
def psLocToShuffleU_equiv : derivedCategory' (psLocU R) ≌ derivedCategory' (psShuffleU R) :=
  derivedExtensionEquivalence (psLocToShuffleU R) (psLocToShuffleU_bijective_cohomologyMap R)

/-- Derived equivalence `D(psLocV R) ≌ D(psShuffleV R)` induced by `psLocToShuffleV R`. -/
def psLocToShuffleV_equiv : derivedCategory' (psLocV R) ≌ derivedCategory' (psShuffleV R) :=
  derivedExtensionEquivalence (psLocToShuffleV R) (psLocToShuffleV_bijective_cohomologyMap R)

/-- `oppHom (psShuffleUHom R)` is a compact localization. -/
theorem psShuffleUHom_compactLocalization_opp :
    CompactLocalization (DifferentialGradedAlgebra.oppHom (psShuffleUHom R)) := by
  rw [← psLocToShuffleU_comp R, oppHom_comp]
  exact (psLocUHom_compactLocalization_opp R).comp
    (compactLocalization_of_bijective_cohomologyMap _
      (bijective_cohomologyMap_oppHom _ (psLocToShuffleU_bijective_cohomologyMap R)))

/-- `oppHom (psShuffleVHom R)` is a compact localization. -/
theorem psShuffleVHom_compactLocalization_opp :
    CompactLocalization (DifferentialGradedAlgebra.oppHom (psShuffleVHom R)) := by
  rw [← psLocToShuffleV_comp R, oppHom_comp]
  exact (psLocVHom_compactLocalization_opp R).comp
    (compactLocalization_of_bijective_cohomologyMap _
      (bijective_cohomologyMap_oppHom _ (psLocToShuffleV_bijective_cohomologyMap R)))

/-- For every `n : ℕ`, `psGraphMod R n` lifts along `derivedRestriction (psShuffleUHom R)`. -/
theorem exists_psGraphMod_shuffleU_iso (n : ℕ) :
    ∃ Z, Nonempty ((derivedRestriction (psShuffleUHom R)).obj Z ≅
      (toDerivedCategory' (puncturedSquareFD R).toDGA).obj (psGraphMod R n)) :=
  (exists_derivedRestriction_psShuffleU_iso_iff R _).mp (psGraphMod_local_U R n)

/-- For every `n : ℕ`, `psGraphMod R (n + 1)` lifts along `derivedRestriction (psShuffleVHom R)`. -/
theorem exists_psGraphMod_succ_shuffleV_iso (n : ℕ) :
    ∃ Z, Nonempty ((derivedRestriction (psShuffleVHom R)).obj Z ≅
      (toDerivedCategory' (puncturedSquareFD R).toDGA).obj (psGraphMod R (n + 1))) :=
  (exists_derivedRestriction_psShuffleV_iso_iff R _).mp (psGraphMod_succ_local_V R n)

end Main

end IntegralARC.PuncturedSquare

