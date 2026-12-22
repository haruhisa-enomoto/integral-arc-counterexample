/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Crossing.ShuffleExt
public import IntegralARC.Crossing.Localization
public import IntegralARC.Kernel.FreeTwistedExtCompact
public import IntegralARC.Kernel.FreeTwistedExtCompactOpp

/-! # Compact localization for `crossingShuffleUHom` and `crossingShuffleVHom`

Instantiates `sqzToFreeExt_isHomologicalEpi`, `sqzToFreeExt_compactLocalization`,
`sqzToFreeExt_compactLocalization_opp`, and `exists_derivedRestriction_sqzToFreeExt_iso_of_restrict`
for the crossing shuffle extensions `crossingShuffleU R` and `crossingShuffleV R` over an arbitrary
commutative ring `R`.

Homotopical projectivity of `psShuffleU R` and `psShuffleV R` over `groundDGA R` follows from the
chain of strict DG algebra maps and `shuffleDrinRHom_leftOrthogonal` steps already used to connect
`puncturedSquareFD R` to `shuffleDGA (drinData T)` in `IntegralARC.PuncturedSquare.ShuffleCompact`.

Main results:
- `isHomologicalEpi_crossingShuffleUHom`, `isHomologicalEpi_crossingShuffleVHom`
- `crossingShuffleUHom_compactLocalization`, `crossingShuffleVHom_compactLocalization`
- `crossingShuffleUHom_compactLocalization_opp`, `crossingShuffleVHom_compactLocalization_opp`
- `exists_crossingGraphMod_shuffleU_iso`, `exists_crossingGraphMod_succ_shuffleV_iso`
-/

@[expose] public noncomputable section

namespace IntegralARC.Crossing

open CategoryTheory DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule
open IntegralARC.Kernel IntegralARC.ProjectiveLine IntegralARC.PuncturedSquare

set_option backward.isDefEq.respectTransparency false

section GroundKProj

private lemma kProj_ground_of_hom {R : Type} [CommRing R]
    {A B : DifferentialGradedAlgebra.{0, 0} R} (φ : A.Hom B)
    (hA : kProj (groundDGA R) (restrictScalars (baseHom A) (regularModule A)))
    (hB : (acyclic' A).leftOrthogonal
      ((toHomotopyCategory A).obj (restrictScalars φ (regularModule B)))) :
    kProj (groundDGA R) (restrictScalars (baseHom B) (regularModule B)) := by
  let e : restrictScalars (baseHom A) (restrictScalars φ (regularModule B)) ≅
      restrictScalars (baseHom B) (regularModule B) :=
    { hom :=
        { toFun := LinearMap.id
          map_smul := fun x r ↦ by
            let xB : B.A := x
            change xB * φ.toAlgebraHom (algebraMap R A.A (show R from r)) =
              xB * algebraMap R B.A (show R from r)
            rw [AlgHom.commutes]
          map_grading := fun _ _ hx ↦ hx
          map_d := rfl }
      inv :=
        { toFun := LinearMap.id
          map_smul := fun x r ↦ by
            let xB : B.A := x
            change xB * algebraMap R B.A (show R from r) =
              xB * φ.toAlgebraHom (algebraMap R A.A (show R from r))
            rw [AlgHom.commutes]
          map_grading := fun _ _ hx ↦ hx
          map_d := rfl } }
  exact kProj_of_iso e (kProj_restrict (baseHom A) hA hB)

private lemma kProj_ground_of_iso {R : Type} [CommRing R]
    {A B : DifferentialGradedAlgebra.{0, 0} R} (f : A.Hom B) (g : B.Hom A)
    (hfg : g.comp f = A.idHom) (hgf : f.comp g = B.idHom)
    (hA : kProj (groundDGA R) (restrictScalars (baseHom A) (regularModule A))) :
    kProj (groundDGA R) (restrictScalars (baseHom B) (regularModule B)) := by
  have hL : ∀ a : A.A, g.toAlgebraHom (f.toAlgebraHom a) = a := fun a ↦
    congrArg (fun h : A.Hom A ↦ h.toAlgebraHom a) hfg
  have hR : ∀ b : B.A, f.toAlgebraHom (g.toAlgebraHom b) = b := fun b ↦
    congrArg (fun h : B.Hom B ↦ h.toAlgebraHom b) hgf
  let e : restrictScalars (baseHom A) (regularModule A) ≅
      restrictScalars (baseHom B) (regularModule B) :=
    { hom :=
        { toFun := f.toAlgebraHom.toLinearMap
          map_smul := fun a r ↦ by
            let aA : A.A := a
            change f.toAlgebraHom (aA * algebraMap R A.A (show R from r)) =
              f.toAlgebraHom aA * algebraMap R B.A (show R from r)
            rw [map_mul, AlgHom.commutes]
          map_grading := fun n a ha ↦ f.map_grading n a ha
          map_d := LinearMap.ext fun a ↦ f.map_d a }
      inv :=
        { toFun := g.toAlgebraHom.toLinearMap
          map_smul := fun b r ↦ by
            let bB : B.A := b
            change g.toAlgebraHom (bB * algebraMap R B.A (show R from r)) =
              g.toAlgebraHom bB * algebraMap R A.A (show R from r)
            rw [map_mul, AlgHom.commutes]
          map_grading := fun n b hb ↦ g.map_grading n b hb
          map_d := LinearMap.ext fun b ↦ g.map_d b }
      hom_inv_id := DifferentialGradedModule.Hom.ext (LinearMap.ext hL)
      inv_hom_id := DifferentialGradedModule.Hom.ext (LinearMap.ext hR) }
  exact kProj_of_iso e hA

private lemma kProj_ground_p1DrinShuffle (R : Type) [CommRing R] {ι : Type}
    (T₀ : ι → @DrinfeldTest R _ 8 (p1DiagQuiver false) (p1QD R false))
    (T : ι → @DrinfeldTest R _ 8 (p1DiagQuiver true) (p1QD R true))
    (hsz : ∀ k, @DrinfeldTest.size R _ 8 (p1DiagQuiver false) (p1QD R false) (T₀ k) =
      @DrinfeldTest.size R _ 8 (p1DiagQuiver true) (p1QD R true) (T k))
    (hδ : ∀ k a b,
      p1ForgetAlgHom R (@DrinfeldTest.δ R _ 8 (p1DiagQuiver false) (p1QD R false) (T₀ k) a b) =
        @DrinfeldTest.δ R _ 8 (p1DiagQuiver true) (p1QD R true) (T k)
          (cast (congrArg Fin (hsz k)) a) (cast (congrArg Fin (hsz k)) b))
    (hpfT : ∀ {i j : Fin 8}
      (e : @Quiver.Hom (Fin 8) (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T) i j),
      letI : Quiver.{0} (Fin 8) := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T
      IsPinFree (p1DrinIsPin R T)
        ((@drinData R _ 8 (p1DiagQuiver true) (p1QD R true) ι T).boundary e)) :
    let S := @shuffleDGA R _ 8 (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T)
      (@drinData R _ 8 (p1DiagQuiver true) (p1QD R true) ι T) (p1DrinIsPin R T) hpfT
    kProj (groundDGA R) (restrictScalars (baseHom S) (regularModule S)) := by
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
    fun {_ _} e ↦ @drinIsPin R _ 8 (p1DiagQuiver true) (p1QD R true) p1PinIsPin ι T _ _ e
  have hpin_eq : (fun i j (e : Qp.Hom i j) ↦ @p1DrinIsPin R _ ι T i j e) =
      (fun i j (e : Qp.Hom i j) ↦ @ip0 i j e) := by
    funext i j e; cases e <;> rfl
  suffices hgen : ∀ (ip' : ∀ (i j : Fin 8), Qp.Hom i j → Bool)
      (hpfP : ∀ {i j : Fin 8} (e : Qp.Hom i j),
        letI : Quiver.{0} (Fin 8) := Qp
        IsPinFree (fun {a b} ↦ ip' a b) (Dp.boundary e)),
      ip' = (fun i j (e : Qp.Hom i j) ↦ @ip0 i j e) →
      let S := @shuffleDGA R _ 8 Qp Dp (fun {a b} ↦ ip' a b) hpfP
      kProj (groundDGA R) (restrictScalars (baseHom S) (regularModule S)) from
    hgen (fun i j e ↦ @p1DrinIsPin R _ ι T i j e) hpfT hpin_eq
  rintro _ hpfP rfl
  let ip := fun {i j : Fin 8} (e : Qp.Hom i j) ↦ @ip0 i j e
  have h0 : kProj (groundDGA R)
      (restrictScalars (baseHom (puncturedSquareFD R).toDGA)
        (regularModule (puncturedSquareFD R).toDGA)) :=
    kProj_ground_of_fd (puncturedSquareFD R)
  have h1 := kProj_ground_of_iso (psToShuffleBase R) (shuffleBaseToPS R)
    (shuffleBaseToPS_comp R) (psToShuffleBase_comp R) h0
  have h2 := kProj_ground_of_hom
    (@shuffleDrinRHom R _ 8 8 (p1DiagQuiver true) (p1DiagQuiver true)
      D₀ D₀ p1PinIsPin p1PinIsPin (p1QD_pinFree R) (p1QD_pinFree R) ι T hTpf) h1
    (@shuffleDrinRHom_leftOrthogonal R _ 8 8 (p1DiagQuiver true) (p1DiagQuiver true)
      D₀ D₀ p1PinIsPin p1PinIsPin (p1QD_pinFree R) (p1QD_pinFree R) wt₀ wt₀ hwt₀ hwt₀ ι T hTpf)
  have h3 := kProj_ground_of_iso
    (@shuffleSwap2 R _ 8 8 (p1DiagQuiver true) Qp D₀ Dp p1PinIsPin ip (p1QD_pinFree R) hpfP)
    (@shuffleSwap2 R _ 8 8 Qp (p1DiagQuiver true) Dp D₀ ip p1PinIsPin hpfP (p1QD_pinFree R))
    (@shuffleSwap2_comp_swap2 R _ 8 8 (p1DiagQuiver true) Qp D₀ Dp p1PinIsPin ip
      (p1QD_pinFree R) hpfP)
    (@shuffleSwap2_comp_swap2 R _ 8 8 Qp (p1DiagQuiver true) Dp D₀ ip p1PinIsPin
      hpfP (p1QD_pinFree R)) h2
  have h4 := kProj_ground_of_hom
    (@shuffleDrinRHom R _ 8 8 Qp (p1DiagQuiver true)
      Dp D₀ ip p1PinIsPin hpfP (p1QD_pinFree R) ι T hTpf) h3
    (@shuffleDrinRHom_leftOrthogonal R _ 8 8 Qp (p1DiagQuiver true)
      Dp D₀ ip p1PinIsPin hpfP (p1QD_pinFree R) _ wt₀ hwtP hwt₀ ι T hTpf)
  exact kProj_ground_of_iso
    (@shuffleDGA2ToDiag R _ 8 Qp Dp ip hpfP)
    (@shuffleDiagToDGA2 R _ 8 Qp Dp ip hpfP)
    (@shuffleDiagToDGA2_comp_toDiag R _ 8 Qp Dp ip hpfP)
    (@shuffleDGA2ToDiag_comp_diagTo R _ 8 Qp Dp ip hpfP) h4

/-- `psShuffleU R` is homotopically projective over `groundDGA R`. -/
theorem kProj_ground_psShuffleU (R : Type) [CommRing R] :
    kProj (groundDGA R) (restrictScalars (baseHom (psShuffleU R)) (regularModule (psShuffleU R))) :=
  kProj_ground_p1DrinShuffle R (p1TestsU R false) (p1TestsU R true)
    (p1TestsU_size R) (p1ForgetAlgHom_p1TestsU_delta R) (p1DrinU_pinFree R)

/-- `psShuffleV R` is homotopically projective over `groundDGA R`. -/
theorem kProj_ground_psShuffleV (R : Type) [CommRing R] :
    kProj (groundDGA R) (restrictScalars (baseHom (psShuffleV R)) (regularModule (psShuffleV R))) :=
  kProj_ground_p1DrinShuffle R (p1TestsV R false) (p1TestsV R true)
    (p1TestsV_size R) (p1ForgetAlgHom_p1TestsV_delta R) (p1DrinV_pinFree R)

end GroundKProj

section Main

variable (R : Type) [CommRing R]

private lemma crossingFreeExtData_hwt (j i : CrossingKIdx)
    (h : (crossingFreeExtData R).K.δ j i ≠ 0) :
    crossingKRank j < crossingKRank i :=
  p1ConeData_delta_rank R j i fun h0 ↦ h (by
    change (p1SliceEnv R).toLinearMap ((p1ConeData R).δ j i) = 0
    rw [h0, map_zero])

/-- `crossingShuffleUHom R` is a homological epimorphism. -/
theorem isHomologicalEpi_crossingShuffleUHom : IsHomologicalEpi (crossingShuffleUHom R) :=
  sqzToFreeExt_isHomologicalEpi (puncturedSquareFD R) (psShuffleUBasis R)
    (kProj_ground_psShuffleU R) (psShuffleUHom R) (fun v ↦ (psShuffleUBasis_idem R v).symm)
    (isHomologicalEpi_psShuffleUHom R) (crossingFreeExtData R) crossingKRank
    (crossingFreeExtData_hwt R) (crossingFreeExtData_hsq R) (crossingDiff R)
    (crossingFreeExtData_hd_fst R) (crossingFreeExtData_hd_snd R) (crossingFreeExtData_hd_sq R)
    (crossingFreeExtData_hd_mem R) (crossingFreeExtData_hd_leib R)

/-- `crossingShuffleVHom R` is a homological epimorphism. -/
theorem isHomologicalEpi_crossingShuffleVHom : IsHomologicalEpi (crossingShuffleVHom R) :=
  sqzToFreeExt_isHomologicalEpi (puncturedSquareFD R) (psShuffleVBasis R)
    (kProj_ground_psShuffleV R) (psShuffleVHom R) (fun v ↦ (psShuffleVBasis_idem R v).symm)
    (isHomologicalEpi_psShuffleVHom R) (crossingFreeExtData R) crossingKRank
    (crossingFreeExtData_hwt R) (crossingFreeExtData_hsq R) (crossingDiff R)
    (crossingFreeExtData_hd_fst R) (crossingFreeExtData_hd_snd R) (crossingFreeExtData_hd_sq R)
    (crossingFreeExtData_hd_mem R) (crossingFreeExtData_hd_leib R)

/-- `crossingShuffleUHom R` is a compact localization. -/
theorem crossingShuffleUHom_compactLocalization : CompactLocalization (crossingShuffleUHom R) :=
  sqzToFreeExt_compactLocalization (puncturedSquareFD R) (psShuffleUBasis R)
    (kProj_ground_psShuffleU R) (psShuffleUHom R) (fun v ↦ (psShuffleUBasis_idem R v).symm)
    (psShuffleUHom_compactLocalization R) (crossingFreeExtData R) crossingKRank
    (crossingFreeExtData_hwt R) (crossingFreeExtData_hsq R) (crossingDiff R)
    (crossingFreeExtData_hd_fst R) (crossingFreeExtData_hd_snd R) (crossingFreeExtData_hd_sq R)
    (crossingFreeExtData_hd_mem R) (crossingFreeExtData_hd_leib R)

/-- `crossingShuffleVHom R` is a compact localization. -/
theorem crossingShuffleVHom_compactLocalization : CompactLocalization (crossingShuffleVHom R) :=
  sqzToFreeExt_compactLocalization (puncturedSquareFD R) (psShuffleVBasis R)
    (kProj_ground_psShuffleV R) (psShuffleVHom R) (fun v ↦ (psShuffleVBasis_idem R v).symm)
    (psShuffleVHom_compactLocalization R) (crossingFreeExtData R) crossingKRank
    (crossingFreeExtData_hwt R) (crossingFreeExtData_hsq R) (crossingDiff R)
    (crossingFreeExtData_hd_fst R) (crossingFreeExtData_hd_snd R) (crossingFreeExtData_hd_sq R)
    (crossingFreeExtData_hd_mem R) (crossingFreeExtData_hd_leib R)

/-- `oppHom (crossingShuffleUHom R)` is a compact localization. -/
theorem crossingShuffleUHom_compactLocalization_opp :
    CompactLocalization (DifferentialGradedAlgebra.oppHom (crossingShuffleUHom R)) :=
  sqzToFreeExt_compactLocalization_opp (puncturedSquareFD R) (psShuffleUBasis R)
    (kProj_ground_psShuffleU R) (psShuffleUHom R) (fun v ↦ (psShuffleUBasis_idem R v).symm)
    (psShuffleUHom_compactLocalization_opp R) (crossingFreeExtData R) crossingKRank
    (crossingFreeExtData_hwt R) (crossingFreeExtData_hsq R) (crossingDiff R)
    (crossingFreeExtData_hd_fst R) (crossingFreeExtData_hd_snd R) (crossingFreeExtData_hd_sq R)
    (crossingFreeExtData_hd_mem R) (crossingFreeExtData_hd_leib R)

/-- `oppHom (crossingShuffleVHom R)` is a compact localization. -/
theorem crossingShuffleVHom_compactLocalization_opp :
    CompactLocalization (DifferentialGradedAlgebra.oppHom (crossingShuffleVHom R)) :=
  sqzToFreeExt_compactLocalization_opp (puncturedSquareFD R) (psShuffleVBasis R)
    (kProj_ground_psShuffleV R) (psShuffleVHom R) (fun v ↦ (psShuffleVBasis_idem R v).symm)
    (psShuffleVHom_compactLocalization_opp R) (crossingFreeExtData R) crossingKRank
    (crossingFreeExtData_hwt R) (crossingFreeExtData_hsq R) (crossingDiff R)
    (crossingFreeExtData_hd_fst R) (crossingFreeExtData_hd_snd R) (crossingFreeExtData_hd_sq R)
    (crossingFreeExtData_hd_mem R) (crossingFreeExtData_hd_leib R)

private def crossingGraphMod_restrict_ps_iso (n : ℕ) :
    (derivedRestriction (twistedSqzIncl (crossingFreeExtData R) (crossingDiff R)
      (crossingFreeExtData_hd_fst R) (crossingFreeExtData_hd_snd R)
      (crossingFreeExtData_hd_sq R) (crossingFreeExtData_hd_mem R)
      (crossingFreeExtData_hd_leib R))).obj
        ((toDerivedCategory' (crossingFD R).toDGA).obj (crossingGraphMod R n)) ≅
      (toDerivedCategory' (puncturedSquareFD R).toDGA).obj (psGraphMod R n) := by
  let incl := twistedSqzIncl (crossingFreeExtData R) (crossingDiff R)
    (crossingFreeExtData_hd_fst R) (crossingFreeExtData_hd_snd R)
    (crossingFreeExtData_hd_sq R) (crossingFreeExtData_hd_mem R)
    (crossingFreeExtData_hd_leib R)
  let eMod : restrictScalars incl (crossingGraphMod R n) ≅ psGraphMod R n :=
    { hom :=
        { toFun := LinearMap.id
          map_smul := fun _ _ ↦ rfl
          map_grading := fun _ _ hx ↦ hx
          map_d := rfl }
      inv :=
        { toFun := LinearMap.id
          map_smul := fun _ _ ↦ rfl
          map_grading := fun _ _ hx ↦ hx
          map_d := rfl } }
  exact derivedRestrictionObjIso incl (crossingGraphMod R n) ≪≫
    (toDerivedCategory' (puncturedSquareFD R).toDGA).mapIso eMod

/-- For every `n : ℕ`, `crossingGraphMod R n` lifts along
`derivedRestriction (crossingShuffleUHom R)`. -/
theorem exists_crossingGraphMod_shuffleU_iso (n : ℕ) :
    ∃ Z, Nonempty ((derivedRestriction (crossingShuffleUHom R)).obj Z ≅
      (toDerivedCategory' (crossingFD R).toDGA).obj (crossingGraphMod R n)) := by
  obtain ⟨Z₀, ⟨eZ₀⟩⟩ := exists_psGraphMod_shuffleU_iso R n
  exact exists_derivedRestriction_sqzToFreeExt_iso_of_restrict (puncturedSquareFD R)
    (psShuffleUBasis R) (kProj_ground_psShuffleU R) (psShuffleUHom R)
    (fun v ↦ (psShuffleUBasis_idem R v).symm) (crossingFreeExtData R) crossingKRank
    (crossingFreeExtData_hwt R) (crossingFreeExtData_hsq R) (crossingDiff R)
    (crossingFreeExtData_hd_fst R) (crossingFreeExtData_hd_snd R) (crossingFreeExtData_hd_sq R)
    (crossingFreeExtData_hd_mem R) (crossingFreeExtData_hd_leib R)
    ((toDerivedCategory' (crossingFD R).toDGA).obj (crossingGraphMod R n))
    ⟨Z₀, ⟨eZ₀ ≪≫ (crossingGraphMod_restrict_ps_iso R n).symm⟩⟩

/-- For every `n : ℕ`, `crossingGraphMod R (n + 1)` lifts along
`derivedRestriction (crossingShuffleVHom R)`. -/
theorem exists_crossingGraphMod_succ_shuffleV_iso (n : ℕ) :
    ∃ Z, Nonempty ((derivedRestriction (crossingShuffleVHom R)).obj Z ≅
      (toDerivedCategory' (crossingFD R).toDGA).obj (crossingGraphMod R (n + 1))) := by
  obtain ⟨Z₀, ⟨eZ₀⟩⟩ := exists_psGraphMod_succ_shuffleV_iso R n
  exact exists_derivedRestriction_sqzToFreeExt_iso_of_restrict (puncturedSquareFD R)
    (psShuffleVBasis R) (kProj_ground_psShuffleV R) (psShuffleVHom R)
    (fun v ↦ (psShuffleVBasis_idem R v).symm) (crossingFreeExtData R) crossingKRank
    (crossingFreeExtData_hwt R) (crossingFreeExtData_hsq R) (crossingDiff R)
    (crossingFreeExtData_hd_fst R) (crossingFreeExtData_hd_snd R) (crossingFreeExtData_hd_sq R)
    (crossingFreeExtData_hd_mem R) (crossingFreeExtData_hd_leib R)
    ((toDerivedCategory' (crossingFD R).toDGA).obj (crossingGraphMod R (n + 1)))
    ⟨Z₀, ⟨eZ₀ ≪≫ (crossingGraphMod_restrict_ps_iso R (n + 1)).symm⟩⟩

end Main

end IntegralARC.Crossing
