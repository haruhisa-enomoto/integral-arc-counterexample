/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Crossing.HomBaseChange
public import IntegralARC.BaseChange.CohomologyGenerator

/-! # Descent of derived Hom from prime fields

A finite vertex-cell source permits the same computation in every fibre.
The integral complex of graded homomorphisms detects both vanishing and
the assertion that a specified morphism freely generates derived Hom.
-/

@[expose] public noncomputable section

namespace IntegralARC.Crossing

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open TauCeti TauCeti.PathAlgebra MulOpposite
open DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule
  DifferentialGraded.Bimodule
open IntegralARC.Kernel hiding GradedComplex
open IntegralARC.Lift IntegralARC.Line IntegralARC.Kernel.TwistCol
  IntegralARC.Kernel.Env IntegralARC.ProjectiveLine IntegralARC.PuncturedSquare
open IntegralARC.BaseChange
open scoped TensorProduct DirectSum GradedTensorProduct BigOperators

set_option backward.isDefEq.respectTransparency false

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

attribute [local instance 10000] altAlgModHigh altModModHigh

/-- Using a successor degree avoids transporting individual homogeneous maps. -/
private lemma coboundary_succ_iff {R : Type} [CommRing R] (C : GradedComplex R)
    (m : ℤ) (z : C.X (m + 1)) :
    C.IsCoboundary z ↔ ∃ v, C.d m v = z := by
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨C.cast (add_sub_cancel_right m 1) v, ?_⟩
    rw [C.d_cast]
    exact hv
  · rintro ⟨v, rfl⟩
    refine ⟨C.cast (add_sub_cancel_right m 1).symm v, ?_⟩
    rw [C.d_cast, C.cast_cast]
    rfl

section

variable {D : FiniteDirectedDGA ℤ} {P M : DifferentialGradedModule.{0, 0, 0} D.toDGA}
  (hP : D.HasFiniteVertexCell P)
  (hM : ∀ q : ℤ, Module.Free ℤ (AsAb (M.grading q)) ∧ Module.Finite ℤ (AsAb (M.grading q)))
  (R : Type) [CommRing R]

private abbrev homFibre (R : Type) [CommRing R] {A : DifferentialGradedAlgebra.{0, 0} ℤ}
    (P M : DifferentialGradedModule.{0, 0, 0} A) :=
  homGradedComplex (baseChangeDGA R A) (baseChangeDGMod R P) (baseChangeDGMod R M)

include hP hM in
private lemma bc_cycle_iff (s : ℤ) (u : R ⊗[ℤ] AsAb (HomogeneousMap D.toDGA P M s)) :
    (homFibre R P M).d s (bcHomMap R P M s u) = 0 ↔ (homDiffZ P M s).lTensor R u = 0 := by
  unfold homFibre
  rw [← bcHomMap_d, map_eq_zero_iff _ ((homMap_free_finite_and_bc_bijective D hP hM (s + 1)).2 R).1]

include hP hM in
private lemma bc_boundary_iff (m : ℤ)
    (u : R ⊗[ℤ] AsAb (HomogeneousMap D.toDGA P M (m + 1))) :
    (homFibre R P M).IsCoboundary (bcHomMap R P M (m + 1) u) ↔
      u ∈ LinearMap.range ((homDiffZ P M m).lTensor R) := by
  rw [coboundary_succ_iff _ m]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨w, rfl⟩ := ((homMap_free_finite_and_bc_bijective D hP hM m).2 R).2 v
    refine ⟨w, ((homMap_free_finite_and_bc_bijective D hP hM (m + 1)).2 R).1 ?_⟩
    rw [bcHomMap_d]
    exact hv
  · rintro ⟨w, rfl⟩
    exact ⟨_, (bcHomMap_d R P M m w).symm⟩

include hP hM in
private lemma bc_exact_iff (m : ℤ) :
    ExactAt (homFibre R P M) (m + 1) ↔
      LinearMap.range ((homDiffZ P M m).lTensor R) =
        LinearMap.ker ((homDiffZ P M (m + 1)).lTensor R) := by
  have hsurj := ((homMap_free_finite_and_bc_bijective D hP hM (m + 1)).2 R).2
  unfold ExactAt
  erw [hsurj.forall]
  simp only [bc_cycle_iff hP hM, bc_boundary_iff hP hM]
  refine ⟨fun h ↦ le_antisymm ?_ (fun u hu ↦ h u hu), fun h u hu ↦ ?_⟩
  · rintro _ ⟨w, rfl⟩
    rw [LinearMap.mem_ker, ← LinearMap.lTensor_comp_apply, homDiffZ_comp,
      LinearMap.lTensor_zero, LinearMap.zero_apply]
  · rw [h]
    exact hu

end
/-- Derived-Hom vanishing descends from all prime fields `ZMod p` to every commutative ring `R`
whenever `P` is a finite vertex-cell module over a `FiniteDirectedDGA ℤ` and `M` is degreewise
finite-free over `ℤ`. -/
lemma bcDerivedHom_subsingleton_of_zmod (D : FiniteDirectedDGA ℤ)
    {P M : DifferentialGradedModule.{0, 0, 0} D.toDGA}
    (hP : D.HasFiniteVertexCell P)
    (hMff : ∀ q : ℤ, Module.Free ℤ (AsAb (M.grading q)) ∧ Module.Finite ℤ (AsAb (M.grading q)))
    (l : ℤ)
    (hzmod : ∀ (p : ℕ) (hp : Nat.Prime p),
      letI : Fact p.Prime := ⟨hp⟩
      Subsingleton ((toDerivedCategory' (baseChangeDGA (ZMod p) D.toDGA)).obj
          (baseChangeDGMod (ZMod p) P) ⟶
        ((toDerivedCategory' (baseChangeDGA (ZMod p) D.toDGA)).obj
          (baseChangeDGMod (ZMod p) M))⟦l⟧))
    (R : Type 0) [CommRing R] :
    Subsingleton ((toDerivedCategory' (baseChangeDGA R D.toDGA)).obj (baseChangeDGMod R P) ⟶
      ((toDerivedCategory' (baseChangeDGA R D.toDGA)).obj (baseChangeDGMod R M))⟦l⟧) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℤ, m + 1 = l := ⟨l - 1, sub_add_cancel l 1⟩
  obtain ⟨h1, h2⟩ := (homMap_free_finite_and_bc_bijective D hP hMff (m + 1)).1
  obtain ⟨h3, h4⟩ := (homMap_free_finite_and_bc_bijective D hP hMff (m + 1 + 1)).1
  have proj (S : Type) [CommRing S] :=
    FiniteDirectedDGA.HasFiniteVertexCell.leftOrthogonal_acyclic (baseChangeFD S D)
      (baseChangeDGMod_hasFiniteVertexCell S D hP)
  apply derivedHom_subsingleton_of_exactAt (proj R)
  apply (bc_exact_iff hP hMff R m).mpr
  refine exact_lTensor_of_exact_zmod _ _ (homDiffZ_comp P M m) (fun p hp ↦ ?_) R
  have : Fact p.Prime := ⟨hp⟩
  exact (bc_exact_iff hP hMff (ZMod p) m).mp
    (exactAt_of_derivedHom_subsingleton (proj (ZMod p)) (hzmod p hp))

section

variable {D : FiniteDirectedDGA ℤ} {P M : DifferentialGradedModule.{0, 0, 0} D.toDGA}
  (hP : D.HasFiniteVertexCell P)
  (hM : ∀ q : ℤ, Module.Free ℤ (AsAb (M.grading q)) ∧ Module.Finite ℤ (AsAb (M.grading q)))
  (q : P ⟶ M) (R : Type) [CommRing R]

/-- The cycle representing the chosen integral morphism. -/
private def mapCycle {A : DifferentialGradedAlgebra.{0, 0} ℤ}
    {P M : DifferentialGradedModule.{0, 0, 0} A} (q : P ⟶ M) :
    AsAb (HomogeneousMap A P M 0) :=
  ⟨homToCocycle (q ≫ ((shiftZeroIso A).app M).inv)⟩

private def scalarMap {A : DifferentialGradedAlgebra.{0, 0} ℤ}
    {P M : DifferentialGradedModule.{0, 0, 0} A} (q : P ⟶ M)
    (R : Type) [CommRing R] (c : R) :
    baseChangeDGMod R P ⟶ DifferentialGradedModule.shift (baseChangeDGMod R M) 0 :=
  (baseChangeDGModMap R q ≫ dgSmulR R c (baseChangeDGMod R M)) ≫
    ((shiftZeroIso (baseChangeDGA R A)).app _).inv

/-- In degree `s`, the base-changed cycle freely generates cohomology. -/
private def Generates {A : DifferentialGradedAlgebra.{0, 0} ℤ}
    {P M : DifferentialGradedModule.{0, 0, 0} A} {s : ℤ}
    (z : AsAb (HomogeneousMap A P M s)) (R : Type) [CommRing R] : Prop :=
  ∀ u : HomogeneousMap (baseChangeDGA R A) (baseChangeDGMod R P) (baseChangeDGMod R M) s,
    (homFibre R P M).d s u = 0 →
      ∃! c : R, (homFibre R P M).IsCoboundary (u - bcHomMap R P M s (c ⊗ₜ[ℤ] z))

include hP hM in
private lemma generates_iff (m : ℤ) (z : AsAb (HomogeneousMap D.toDGA P M (m + 1))) :
    Generates z R ↔
      IsCohomologyGenerator (homDiffZ P M m) (homDiffZ P M (m + 1)) z R := by
  have hsurj := ((homMap_free_finite_and_bc_bijective D hP hM (m + 1)).2 R).2
  unfold Generates IsCohomologyGenerator
  rw [hsurj.forall]
  apply forall_congr'
  intro u
  refine imp_congr (bc_cycle_iff hP hM R (m + 1) u) ?_
  apply existsUnique_congr
  intro c
  rw [← map_sub]
  exact bc_boundary_iff hP hM R m _

include hP hM in
private lemma generates_of_zmod {s : ℤ} (z : AsAb (HomogeneousMap D.toDGA P M s))
    (hz : homDiffZ P M s z = 0) (h : ∀ p : ℕ, p.Prime → Generates z (ZMod p)) :
    Generates z R := by
  obtain ⟨m, rfl⟩ : ∃ m : ℤ, m + 1 = s := ⟨s - 1, sub_add_cancel s 1⟩
  obtain ⟨h1, h2⟩ := (homMap_free_finite_and_bc_bijective D hP hM (m + 1)).1
  obtain ⟨h3, h4⟩ := (homMap_free_finite_and_bc_bijective D hP hM (m + 1 + 1)).1
  apply (generates_iff hP hM R m z).mpr
  exact cohomologyGenerator_of_zmod _ _ (homDiffZ_comp P M m) z hz
    (fun p hp ↦ (generates_iff hP hM (ZMod p) m z).mp (h p hp)) R

include hP in
private lemma bc_bijective_iff_generator :
    Function.Bijective (fun c : R ↦
      (toDerivedCategory' (baseChangeDGA R D.toDGA)).map (baseChangeDGModMap R q) ≫
      (toDerivedCategory' (baseChangeDGA R D.toDGA)).map (dgSmulR R c (baseChangeDGMod R M))) ↔
    Generates (mapCycle q) R := by
  let Q := toDerivedCategory' (baseChangeDGA R D.toDGA)
  let e := Iso.homCongr (Iso.refl (Q.obj (baseChangeDGMod R P)))
    (Q.mapIso ((shiftZeroIso (baseChangeDGA R D.toDGA)).app (baseChangeDGMod R M)).symm)
  have he (c : R) : e (Q.map (baseChangeDGModMap R q) ≫
      Q.map (dgSmulR R c (baseChangeDGMod R M))) = Q.map (scalarMap q R c) := by
    rw [Iso.homCongr_apply, Iso.refl_inv, Category.id_comp, ← Functor.map_comp]
    exact (Q.map_comp _ _).symm
  rw [← Function.Bijective.of_comp_iff' e.bijective]
  rw [show e ∘ _ = (fun c : R ↦ Q.map (scalarMap q R c)) from funext he]
  have proj := FiniteDirectedDGA.HasFiniteVertexCell.leftOrthogonal_acyclic (baseChangeFD R D)
    (baseChangeDGMod_hasFiniteVertexCell R D hP)
  exact derivedHom_bijective_iff proj (scalarMap q R)

include hP hM in
/-- An integral DG morphism freely generates derived Hom after arbitrary
base change if it does so after reduction modulo every prime. -/
theorem bcDerivedHom_bijective_of_zmod
    (h : ∀ p : ℕ, p.Prime → Function.Bijective (fun c : ZMod p ↦
      (toDerivedCategory' (baseChangeDGA (ZMod p) D.toDGA)).map (baseChangeDGModMap (ZMod p) q) ≫
      (toDerivedCategory' (baseChangeDGA (ZMod p) D.toDGA)).map
        (dgSmulR (ZMod p) c (baseChangeDGMod (ZMod p) M)))) :
    Function.Bijective (fun c : R ↦
      (toDerivedCategory' (baseChangeDGA R D.toDGA)).map (baseChangeDGModMap R q) ≫
      (toDerivedCategory' (baseChangeDGA R D.toDGA)).map (dgSmulR R c (baseChangeDGMod R M))) := by
  apply (bc_bijective_iff_generator hP q R).mpr
  refine generates_of_zmod hP hM R (mapCycle q) ?_ (fun p hp ↦ ?_)
  · exact AsAb.ext (homToCocycle_d _)
  · exact (bc_bijective_iff_generator hP q (ZMod p)).mp (h p hp)

end

end IntegralARC.Crossing
