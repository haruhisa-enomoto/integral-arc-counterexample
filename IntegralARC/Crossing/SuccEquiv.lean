/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Crossing.Orbit
public import IntegralARC.ProjectiveLine.SPBim

/-! # The one-coordinate successor is an equivalence

This is Proposition 3.9 of the paper. The inverse is the predecessor, a twisted complex with 35
cells. The two composites are compared with the diagonal by the bimodule maps of `PSBim` and
`SPBim`.
-/

@[expose] public noncomputable section

namespace IntegralARC.Crossing

open CategoryTheory DifferentialGraded DifferentialGradedModule DifferentialGraded.Bimodule
open IntegralARC.ProjectiveLine IntegralARC.Kernel IntegralARC.Lift

variable {R : Type} [CommRing R]

/-- The first comparison with the diagonal gives the inverse on U. -/
theorem successor_predecessor (Q : PredStrict R) :
    Nonempty (rHomD (p1SuccBim R true) ⋙
      rHomD (TwistEnd.bimodule (p1PredData R Q.W.D) Q.W.hom) ≅
      𝟭 (derivedCategory' (p1LocU R true))) := by
  obtain ⟨B, hB⟩ := exists_psIdBimMap Q
  obtain ⟨e⟩ := p1Comp_rHom_iso_id_of_idBimMap (p1LocUHom R true)
    (p1LocUHom_compactLocalization R true).epi (psData R Q.W.D)
    (p1CompPSHom R (p1PredData R Q.W.D) PredIdx.base (fun _ ↦ rfl) Q.W.hom)
    PSIdx.vert (psTot_idem Q) B hB
  obtain ⟨i⟩ := rHom_comp_twistEnd_iso (p1SuccDataU R true) (p1SuccHom R true)
    (p1PredData R Q.W.D) PredIdx.wt (p1PredData_wt R Q.W.D) _ (psHdiag Q) Q.W.hom
  exact ⟨i ≪≫ e⟩

/-- The other comparison gives the inverse on V, using the same predecessor. -/
theorem predecessor_successor (Q : PredStrict R) :
    Nonempty (rHomD (TwistEnd.bimodule (p1PredData R Q.W.D) Q.W.hom) ⋙
      rHomD (p1SuccBim R true) ≅ 𝟭 (derivedCategory' (p1LocV R true))) := by
  obtain ⟨B, hB⟩ := exists_spIdBimMap Q
  obtain ⟨e⟩ := p1Comp_rHom_iso_id_of_idBimMap (p1LocVHom R true)
    (p1LocVHom_compactLocalization R true).epi (spD Q)
    (p1CompSPHom R (p1PredData R Q.W.D) Q.W.hom PredIdx.vert (predRho_vert Q))
    SPIdx.vert (spRho_idem R Q.W.D Q.W.hom (predRho_vert Q)) B hB
  obtain ⟨i⟩ := rHom_comp_twistEnd_iso (p1PredData R Q.W.D) Q.W.hom
    (p1SuccDataU R true) SuccIdx.wt (p1SuccDataU_wt R true) _ (spHdiag Q) (p1SuccHom R true)
  exact ⟨i ≪≫ e⟩

/-- **Proposition 3.9**, over every commutative ring. -/
theorem p1SuccEquiv (R : Type) [CommRing R] : P1SuccEquiv R := by
  obtain ⟨Q⟩ := exists_predStrict (R := R)
  exact ⟨Q.W.D, Q.W.hom, predRho_vert Q, successor_predecessor Q, predecessor_successor Q⟩

end IntegralARC.Crossing
