/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Crossing.ExtendHullComm
public import IntegralARC.Crossing.ExtendGraphUnique
public import IntegralARC.Crossing.OrbitFromKernel
public import IntegralARC.Crossing.WordLen1
public import IntegralARC.Kernel.TwistedPairKernelFwd
public import IntegralARC.ProjectiveLine.DivisionStep5
public import IntegralARC.ProjectiveLine.PredModel

/-! # The crossing pair kernel from the one-coordinate successor equivalence

`P1SuccEquiv R` says that a predecessor in the prescribed finite vertex model
is a two-sided inverse to the successor. The cohomology isomorphism, full
faithfulness after forgetting the pin, and the finite vertex hull condition
are consequences. Together they give a stabilized pair kernel and hence a
returning orbit over `ℤ`.
-/

@[expose] public noncomputable section

namespace IntegralARC.Crossing

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule
  DifferentialGraded.Bimodule MulOpposite IntegralARC.Kernel IntegralARC.Kernel.Env
  IntegralARC.Lift IntegralARC.Line IntegralARC.ProjectiveLine IntegralARC.PuncturedSquare
  IntegralARC.WindowLift
open scoped TensorProduct

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

set_option backward.isDefEq.respectTransparency false

/-! ## Finite twisted complexes lie in the hull of their vertices -/

/-- A finite strictly weighted twisted complex whose idempotents are the given vertex idempotents
lies in the triangulated hull of the vertex projectives. -/
theorem inVertexCellHull_twistCol {R : Type} [CommRing R] {S : DifferentialGradedAlgebra.{0, 0} R}
    {n : ℕ} {idem : Fin n → S.A} {hid0 : ∀ i, idem i ∈ S.grading 0}
    {hidi : ∀ i, idem i * idem i = idem i} {hidd : ∀ i, S.d (idem i) = 0}
    {α : Type} [Fintype α] [DecidableEq α] (T : TwistCol.Data S α) (w : α → ℕ)
    (hw : ∀ j i, T.δ j i ≠ 0 → w j < w i) (u : α → Fin n) (hu : ∀ i, T.f i = idem (u i))
    (hn : Nonempty (Fin n)) :
    InVertexCellHull idem hid0 hidi hidd ((toDerivedCategory' S).obj (TwistCol.module T)) := by
  intro P hgen hiso hsh htri
  have hzero : ∀ {X : derivedCategory' S}, IsZero X → P X := fun {X} hX ↦ by
    obtain ⟨i⟩ := hn
    exact hiso ((isZero_zero _).iso hX) (htri _ (contractible_distinguished _) (hgen i) (hgen i))
  refine twistCol_property_of_idem P hzero hiso hsh (fun T hT h₁ h₃ ↦ ?_) rfl T w hw fun i ↦
    hiso ((toDerivedCategory' S).mapIso (eqToIso (by congr 1; exact (hu i).symm))) (hgen (u i))
  exact htri _ (inv_rot_of_distTriang T hT) (hsh _ _ h₃) h₁

/-! ## The one-coordinate input -/

/-- The successor admits a two-sided inverse in the finite predecessor model.
The vertex condition records which cells occur at each vertex. -/
def P1SuccEquiv (R : Type) [CommRing R] : Prop :=
  ∃ (D : PredData R) (σ : (p1LocU R true).Hom (TwistEnd.dga (p1PredData R D))),
    P1PredDiagVertexMap R D (σ.comp (p1LocUHom R true)) ∧
    Nonempty (rHomD (p1SuccBim R true) ⋙ rHomD (TwistEnd.bimodule (p1PredData R D) σ) ≅
      𝟭 (derivedCategory' (p1LocU R true))) ∧
    Nonempty (rHomD (TwistEnd.bimodule (p1PredData R D) σ) ⋙ rHomD (p1SuccBim R true) ≅
      𝟭 (derivedCategory' (p1LocV R true)))

variable {R : Type} [CommRing R]

/-- The two comparison isomorphisms make the successor adjunction an equivalence. -/
theorem P1SuccEquiv.equiv (h : P1SuccEquiv R) :
    IsIso (adjD (p1SuccBim R true)).counit ∧ IsIso (adjD (p1SuccBim R true)).unit := by
  obtain ⟨D, σ, _, hPS, hSP⟩ := h
  exact p1Succ_equiv_of_rHom_inverse R (TwistEnd.bimodule (p1PredData R D) σ) hPS hSP

/-- The left vertex corners of the one-coordinate successor lie in the vertex hull. -/
theorem P1SuccEquiv.corner_inHull (h : P1SuccEquiv R) (i : Fin 8) :
    InVertexCellHull
      (fun a : Fin (p1PinFD R).oppFD.numVertices ↦
        (oppHom (p1LocVHom R true)).toAlgebraHom ((p1PinFD R).oppFD.idem a))
      (fun a ↦ (oppHom (p1LocVHom R true)).map_grading 0 _ ((p1PinFD R).oppFD.idem_deg0 a))
      (fun a ↦ (map_mul (oppHom (p1LocVHom R true)).toAlgebraHom _ _).symm.trans (congrArg _ ((p1PinFD R).oppFD.idem_self a)))
      (fun a ↦ ((oppHom (p1LocVHom R true)).map_d _).symm.trans
        ((congrArg (oppHom (p1LocVHom R true)).toAlgebraHom ((p1PinFD R).oppFD.idem_d a)).trans (map_zero _)))
      ((toDerivedCategory' (oppAlgebra (p1LocV R true))).obj
        (leftIdemCut (p1SuccBim R true)
          ((p1LocUHom R true).toAlgebraHom ((p1PinFD R).idem (i : Fin (p1PinFD R).numVertices)))
          ((p1LocUHom R true).map_grading 0 _ ((p1PinFD R).idem_deg0 _))
          (by rw [← map_mul]; exact congrArg _ ((p1PinFD R).idem_self (i : Fin (p1PinFD R).numVertices)))
          (by rw [← (p1LocUHom R true).map_d]; exact (congrArg _ ((p1PinFD R).idem_d (i : Fin (p1PinFD R).numVertices))).trans (map_zero _)))) := by
  have he := h.equiv
  obtain ⟨P, σ, hv, hPS, _⟩ := h
  obtain ⟨D, w, hw, hu, ⟨e⟩⟩ := p1Succ_leftIdemCut_twistCol_of_inverse R
    (p1PredData R P) PredIdx.wt (p1PredData_wt R P) PredIdx.base (fun _ ↦ rfl)
    σ PredIdx.vert hv he hPS i
  let u (b : { b : PredIdx // b.vert = i }) := b.1.base
  refine InVertexCellHull.of_iso e (inVertexCellHull_twistCol D w hw (fun b ↦ (u b).rev) (fun b ↦ ?_)
    ⟨(0 : Fin 8)⟩)
  refine (hu b).trans (congrArg (oppHom (p1LocVHom R true)).toAlgebraHom ?_)
  change rev (p1Alg R true) (eP1 (withPin := true) R (u b)) =
    rev (p1Alg R true) (eP1 (withPin := true) R (u b).rev.rev)
  rw [Fin.rev_rev]

/-! ## The crossing successor advances the graph modules -/

/-- The crossing graph modules restrict to the graph modules of the punctured square. -/
def crossingGraphMod_restrict_inclC_iso (R : Type) [CommRing R] (n : ℕ) :
    (derivedRestriction (crossingInclC R)).obj
        ((toDerivedCategory' (crossingFD R).toDGA).obj (crossingGraphMod R n)) ≅
      (toDerivedCategory' (puncturedSquareFD R).toDGA).obj (psGraphMod R n) :=
  derivedRestrictionObjIso (crossingInclC R) (crossingGraphMod R n) ≪≫
    (toDerivedCategory' (puncturedSquareFD R).toDGA).mapIso
      { hom := { toFun := LinearMap.id, map_smul := fun _ _ ↦ rfl, map_grading := fun _ _ h ↦ h, map_d := rfl }
        inv := { toFun := LinearMap.id, map_smul := fun _ _ ↦ rfl, map_grading := fun _ _ h ↦ h, map_d := rfl } }

/-- Restrictions along the two sides of a commutative square of DG algebras agree. -/
theorem derivedRestriction_square {A B C D : DifferentialGradedAlgebra.{0, 0} R}
    (f : A.Hom B) (g : B.Hom D) (f' : A.Hom C) (g' : C.Hom D) (h : g.comp f = g'.comp f')
    (N : DifferentialGradedModule.{0, 0, 0} D) :
    Nonempty ((derivedRestriction f).obj ((derivedRestriction g).obj ((toDerivedCategory' D).obj N)) ≅
      (derivedRestriction f').obj ((toDerivedCategory' C).obj (restrictScalars g' N))) :=
  ⟨(derivedRestriction f).mapIso (derivedRestrictionObjIso g N) ≪≫
    derivedRestrictionObjIso f (restrictScalars g N) ≪≫
    (toDerivedCategory' A).mapIso (eqToIso (congrArg (fun k ↦ restrictScalars k N) h)) ≪≫
    (derivedRestrictionObjIso f' (restrictScalars g' N)).symm⟩

/-- Derived `Hom` out of a pushed-forward twisted bimodule, restricted along the inclusion, is
derived `Hom` out of the original one. -/
theorem rHom_twistEnd_push_iso {SV SU TV TU : DifferentialGradedAlgebra.{0, 0} R}
    (ιU : SU.Hom TU) (ιV : SV.Hom TV) {α : Type} [Fintype α] [DecidableEq α]
    (T : TwistCol.Data SU α) (w : α → ℕ) (hw : ∀ j i, T.δ j i ≠ 0 → w j < w i)
    (hw' : ∀ j i, (TwistCol.push ιU T).δ j i ≠ 0 → w j < w i)
    (ρ₀ : SV.Hom (TwistEnd.dga T)) (ρ : TV.Hom (TwistEnd.dga (TwistCol.push ιU T)))
    (hρ : ρ.comp ιV = (TwistEnd.pushHom ιU T).comp ρ₀)
    (N : DifferentialGradedModule.{0, 0, 0} TU) :
    Nonempty ((derivedRestriction ιV).obj ((rHomD (TwistEnd.bimodule (TwistCol.push ιU T) ρ)).obj
        ((toDerivedCategory' TU).obj N)) ≅
      (rHomD (TwistEnd.bimodule T ρ₀)).obj ((toDerivedCategory' SU).obj (restrictScalars ιU N))) :=
  ⟨(derivedRestriction ιV).mapIso
      (twistRowDerivedIso (TwistCol.push ιU T) N w hw' ρ).symm ≪≫
    derivedRestrictionObjIso ιV (PuncturedSquare.twistRowMod (TwistCol.push ιU T) N ρ) ≪≫
    (toDerivedCategory' SV).mapIso
      (twistRowRestrictIso (TwistCol.push ιU T) N ρ ιV ≪≫
        eqToIso (congrArg (fun g ↦ PuncturedSquare.twistRowMod (TwistCol.push ιU T) N g) hρ) ≪≫
        twistRowPushIso T ιU ρ₀ N) ≪≫
    twistRowDerivedIso T (restrictScalars ιU N) w hw ρ₀⟩

/-- Two composites of restrictions along a commutative square agree on objects. -/
theorem derivedRestriction_square' {A B C D : DifferentialGradedAlgebra.{0, 0} R}
    (f : A.Hom B) (g : B.Hom D) (f' : A.Hom C) (g' : C.Hom D) (h : g.comp f = g'.comp f')
    (X : derivedCategory' D) :
    Nonempty ((derivedRestriction f).obj ((derivedRestriction g).obj X) ≅
      (derivedRestriction f').obj ((derivedRestriction g').obj X)) := by
  obtain ⟨N, ⟨e⟩⟩ := exists_toDerivedCategory_iso X
  obtain ⟨i⟩ := derivedRestriction_square f g f' g' h N
  exact ⟨(derivedRestriction f).mapIso ((derivedRestriction g).mapIso e.symm) ≪≫ i ≪≫
    (derivedRestriction f').mapIso ((derivedRestrictionObjIso g' N).symm ≪≫
      (derivedRestriction g').mapIso e)⟩

/-- The crossing successor sends a lift of the `n`-th graph module to a lift of the next one. -/
theorem crossingSucc_rHom_graph_iso (L : CrossingKLift R) (n : ℕ)
    (X : derivedCategory' (crossingShuffleU R))
    (hX : Nonempty ((derivedRestriction (crossingShuffleUHom R)).obj X ≅
      (toDerivedCategory' (crossingFD R).toDGA).obj (crossingGraphMod R n))) :
    Nonempty ((derivedRestriction (crossingShuffleVHom R)).obj
        ((rHomD (TwistEnd.bimodule (crossingSuccDataU R) (crossingSuccHomOf L))).obj X) ≅
      (toDerivedCategory' (crossingFD R).toDGA).obj (crossingGraphMod R (n + 1))) := by
  obtain ⟨N, ⟨eN⟩⟩ := exists_toDerivedCategory_iso X
  obtain ⟨eX⟩ := hX
  obtain ⟨i₁⟩ := derivedRestriction_square (crossingInclC R) (crossingShuffleUHom R)
    (psShuffleUHom R) (crossingShuffleUInclC R) (crossingShuffleUHom_comp_inclC R) N
  obtain ⟨i₂⟩ := psSucc_rHom_psGraph_iso R n _
    (i₁.symm ≪≫ (derivedRestriction (crossingInclC R)).mapIso
      ((derivedRestriction (crossingShuffleUHom R)).mapIso eN ≪≫ eX) ≪≫
        crossingGraphMod_restrict_inclC_iso R n)
  obtain ⟨i₃⟩ := rHom_twistEnd_push_iso (crossingShuffleUInclC R) (crossingShuffleVInclC R)
    (psSuccDataU R) psSuccWeight (psSuccDataU_weight_lt R) (crossingSuccDataU_weight_lt R)
    (psSuccHom R) (crossingSuccHomOf L) (crossingSuccHomOf_comp_inclC L) N
  obtain ⟨i₄⟩ := derivedRestriction_square' (crossingInclC R) (crossingShuffleVHom R)
    (psShuffleVHom R) (crossingShuffleVInclC R) (crossingShuffleVHom_comp_inclC R)
    ((rHomD (TwistEnd.bimodule (crossingSuccDataU R) (crossingSuccHomOf L))).obj X)
  refine crossingGraphMod_unique_of_restrict R (n + 1) _ (i₄ ≪≫ ?_)
  exact (derivedRestriction (psShuffleVHom R)).mapIso
    ((derivedRestriction (crossingShuffleVInclC R)).mapIso ((rHomD _).mapIso eN.symm) ≪≫ i₃) ≪≫ i₂

/-! ## The crossing pair kernel -/

/-- **Pair kernel of the crossing algebra.** -/
theorem P1SuccEquiv.crossingPairKernel [IsDomain R] [IsPrincipalIdealRing R] (h : P1SuccEquiv R)
    (U : ℕ → DifferentialGradedModule.{0, 0, 0} (crossingFD R).toDGA)
    (hU : ∀ n, (crossingFD R).HasFiniteVertexCell (U n))
    (eU : ∀ n, (toDerivedCategory' (crossingFD R).toDGA).obj (crossingGraphMod R n) ≅
      (toDerivedCategory' (crossingFD R).toDGA).obj (U n)) :
    PairKernel ((crossingFD R).tensorFD (kroneckerDGA R))
      (fun n ↦ dgExtModule (U n) (kroneckerMarkRes R))
      (fun n ↦ dgExtModule (U (n + 1)) (kroneckerMarkRes R)) := by
  have he := h.equiv
  have hforget := p1SuccBim_ff_of_forget R he
  have hc1 : IsIso (adjD (p1SuccBim R true)).counit := he.1
  have hcPS : IsIso (adjD (psSuccBim R)).counit := (psSuccBim_isIso_counit_and_unit R he hforget).1
  have hps := psSuccHom_bijective_cohomology R he hforget
  obtain ⟨Ld, Lv, hd, hv⟩ := exists_p1DiagLifts_of_morita R (p1SuccHom_bijective_cohomology R he)
  let L := wlDiag Ld Lv
  have hL1 : IsLen1Lift L := crossingKLiftOfDiag_isLen1 Ld Lv
  obtain ⟨hL1', hLqi⟩ := isWordLen1QI_of_diag Ld Lv hL1 hps hd hv hc1
  have hρ := crossingSuccHomOf_bijective_cohomology L hL1' hLqi hps
  have hcC : IsIso (adjD (TwistEnd.bimodule (crossingSuccDataU R) (crossingSuccHomOf L))).counit :=
    crossingSuccBim_isIso_counit L hρ
  have hcorner := psSucc_leftIdemCut_inHull_of_p1 he hforget h.corner_inHull
  choose X hX using fun n ↦ exists_crossingGraphMod_shuffleU_iso R n
  refine pairKernel_of_twisted_equiv_fwd (crossingFD R) (crossingShuffleUHom R) (crossingShuffleVHom R)
    (isHomologicalEpi_crossingShuffleVHom R) (crossingShuffleVHom_compactLocalization_opp R)
    (crossingShuffleUHom_compactLocalization R) (crossingSuccDataU R) psSuccWeight
    (crossingSuccDataU_weight_lt R) crossingSuccBase (crossingSuccDataU_f R) (crossingSuccHomOf L)
    crossingSuccVert (crossingSuccHomOf_idem L)
    (crossingSucc_hLeftCorner_of_psHull L hL1' hLqi hcorner) U (fun n ↦ U (n + 1)) hU
    (fun n ↦ hU (n + 1)) X (fun n ↦ (hX n).some ≪≫ eU n) fun n ↦
      (crossingSucc_rHom_graph_iso L n (X n) (hX n)).some ≪≫ eU (n + 1)

/-! ## The returning orbit -/

/-- The returning orbit over `ℤ`, from Proposition 3.9 over `ℤ`. -/
theorem P1SuccEquiv.exists_strictOrbit (h : P1SuccEquiv ℤ) :
    Nonempty StrictIntegralReturningOrbit := by
  choose U qU hU hqU using fun n ↦ exists_crossingGraphRes n
  have hiso : ∀ n, IsIso ((toDerivedCategory' (crossingFD ℤ).toDGA).map (qU n)) := fun n ↦
    (isIso_q_map_toHomotopyCategory_map_iff _ (qU n)).mpr (hqU n)
  exact exists_strictOrbit_of_crossingPairKernel U hU qU hqU
    (h.crossingPairKernel U hU fun n ↦
      (asIso ((toDerivedCategory' (crossingFD ℤ).toDGA).map (qU n))).symm)

end IntegralARC.Crossing
