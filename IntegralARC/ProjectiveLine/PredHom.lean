/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.DivisionSPBasic
public import IntegralARC.ProjectiveLine.PredBaseHom
public import IntegralARC.ProjectiveLine.PredInf

/-! # The predecessor homomorphism

The predecessor diagram inverts the ten tests of `𝒰`, so the base homomorphism `p1PredBaseHom`
extends to a DG homomorphism `p1LocU → TwistEnd (p1PredData R D)`. `PredPackage R` collects all
choices, and `PredPackage.spAgree` records the values on the labels.
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift IntegralARC.Kernel IntegralARC.Kernel.TwistCol
open scoped BigOperators

variable (R : Type) [CommRing R]

/-- All choices entering the predecessor. -/
structure PredPackage where
  D : PredData R
  H : PredHData R D
  R4 : PredRel4Data R D
  I : PredIotaData R D
  U : PredNuInfData R
  R6 : PredRel6Data R D I U
  N3 : PredNuRel3Data R D H
  V : PredNuDblData R U
  G : PredGammaData R D H N3 U
  GN : PredGammaNorm R D H N3 G

theorem exists_predPackage : Nonempty (PredPackage R) := by
  obtain ⟨⟨D, H, R4, I, U, R6⟩⟩ := exists_predAllData R
  obtain ⟨N3⟩ := exists_predNuRel3 R D H
  obtain ⟨V⟩ := exists_predNuDblData R U
  obtain ⟨G, ⟨GN⟩⟩ := exists_predGamma_norm R D H N3 U
  exact ⟨⟨D, H, R4, I, U, R6, N3, V, G, GN⟩⟩

namespace PredPackage

variable {R} (P : PredPackage R)

/-- The values on `ν` and its relations. -/
abbrev NF : PredNuFullData R P.D P.H P.I := mkPredNuFull R P.D P.H P.I P.U P.R6 P.N3 P.G

/-- The predecessor diagram. -/
abbrev baseHom : (p1Alg R true).Hom (TwistEnd.dga (p1PredData R P.D)) :=
  p1PredBaseHom R P.D P.H P.R4 P.I P.NF

/-- Solution of the ten tests of `𝒰` at the predecessor diagram. -/
def sol : @DrinSolution R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10)
    (p1TestsU R true) (TwistEnd.dga (p1PredData R P.D)) P.baseHom :=
  let φ := P.baseHom
  let hv := p1PredBaseHom_vertexMap R P.D P.H P.R4 P.I P.NF
  let hφ := p1PredBaseHom_basicAgree R P.D P.H P.R4 P.I P.NF
  Classical.choice <|
    @exists_drinSolution_of_acyclic R _ 8 (p1DiagQuiver true) (p1QD R true)
      (vAlg R) PredIdx _ _ (p1PredData R P.D) PredIdx.vert φ hv
      PredIdx.wt (p1PredDelta_wt R P.D) (Fin 10) (p1TestsU R true) fun k ↦
      TwistCol.isAcyclic_toHomotopy <| by
        fin_cases k
        · exact predTestTInv_acyclic R P.D P.H φ hv hφ
        · exact predTestP0Zero_acyclic R P.D P.H φ hv hφ
        · exact predTestP1Inf_acyclic R P.D P.H φ hv hφ
        · exact predTestQ1Zero_acyclic R P.D P.H φ hv hφ
        · exact predTestQ0Inf_acyclic R P.D P.H φ hv hφ
        · exact predTestTri1_0_acyclic (hv := hv) hφ
            (p1PredBaseHom_rel1 R P.D P.H P.R4 P.I P.NF)
        · exact predTestTri1_1_acyclic (hv := hv) hφ
            (p1PredBaseHom_rel1 R P.D P.H P.R4 P.I P.NF)
            (p1PredBaseHom_rel1S R P.D P.H P.R4 P.I P.NF)
        · exact predTestTri2_0_acyclic R P.D P.H φ hv hφ
        · exact predTestTri2_1_acyclic R P.D P.H φ hv hφ
        · exact predTestUInf_acyclic P.H hv P.N3 P.V P.G hφ
            (p1PredBaseHom_nu R P.D P.H P.R4 P.I P.NF 2)
            (p1PredBaseHom_nuR R P.D P.H P.R4 P.I P.NF 3)

/-- The predecessor homomorphism. -/
def hom : (p1LocU R true).Hom (TwistEnd.dga (p1PredData R P.D)) :=
  @DrinSolution.dgHom R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10)
    (p1TestsU R true) (TwistEnd.dga (p1PredData R P.D)) P.baseHom P.sol

theorem hom_apply (x : pathAlgebra R (P1V true)) :
    (P.hom.comp (p1LocUHom R true)).toAlgebraHom x = P.baseHom.toAlgebraHom x :=
  @DrinSolution.incl R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10)
    (p1TestsU R true) (TwistEnd.dga (p1PredData R P.D)) P.baseHom P.sol x

theorem hom_comp : P.hom.comp (p1LocUHom R true) = P.baseHom := by
  have h : (P.hom.comp (p1LocUHom R true)).toAlgebraHom = P.baseHom.toAlgebraHom :=
    AlgHom.ext P.hom_apply
  cases h1 : P.hom.comp (p1LocUHom R true)
  cases h2 : P.baseHom
  rw [h1, h2] at h
  dsimp only at h
  subst h
  rfl

theorem spAgree : PredSPAgree R P.D P.H P.R4 P.I P.hom := by
  have hv : P1PredDiagVertexMap R P.D (P.hom.comp (p1LocUHom R true)) :=
    P.hom_comp ▸ p1PredBaseHom_vertexMap R P.D P.H P.R4 P.I P.NF
  have hb : PredBasicAgree R P.D P.H (P.hom.comp (p1LocUHom R true)) :=
    P.hom_comp ▸ p1PredBaseHom_basicAgree R P.D P.H P.R4 P.I P.NF
  have key : ∀ (l : P1Label) (hl : l.isPin = false),
      (P.hom.comp (p1LocUHom R true)).toAlgebraHom (pA (withPin := true) R l hl) =
        p1PredLabelImg R P.D P.H P.R4 P.I P.NF l := fun l hl ↦
    (P.hom_apply _).trans (p1PredBaseHom_pA R P.D P.H P.R4 P.I P.NF l hl)
  exact
    { hv := hv
      basic := hb
      g := key .g rfl
      eta := (P.hom_apply _).trans (p1PredBaseHom_aEta R P.D P.H P.R4 P.I P.NF)
      m := key (.mn 0) rfl
      n := key (.mn 1) rfl
      mR := fun x ↦ key (.mnR 0 x) rfl
      nR := fun x ↦ key (.mnR 1 x) rfl
      iota1 := key .iota1 rfl
      iota01 := key .iota01 rfl
      iota00 := key .iota00 rfl
      iotaR0 := key .iotaR0 rfl
      iotaRX := key .iotaRX rfl
      iotaRY := key .iotaRY rfl
      rel1 := fun k ↦ key (.rel1 k) rfl
      rel1S := fun k ↦ key (.rel1S k) rfl
      rel4 := fun k ↦ key (.rel4 k) rfl
      rel4S := fun k ↦ key (.rel4S k) rfl
      rel4U := fun k ↦ key (.rel4U k) rfl
      rel4W := key .rel4W rfl
      rel5 := fun k ↦ key (.rel5 k) rfl
      rel5S := fun k ↦ key (.rel5S k) rfl
      rel7_1 := key .rel7_1 rfl
      rel7_0 := key .rel7_0 rfl
      rel7S := fun x ↦ key (.rel7S x) rfl }

end PredPackage

end IntegralARC.ProjectiveLine
