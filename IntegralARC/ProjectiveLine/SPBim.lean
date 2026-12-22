/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.SPRows
public import IntegralARC.ProjectiveLine.SPClimb
public import IntegralARC.ProjectiveLine.PSBim
public import IntegralARC.Tables.SPLabAll
public import IntegralARC.Tables.SPSplit2All

/-! # The bimodule map from the diagonal to `S ⊗ P` -/

@[expose] public noncomputable section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift IntegralARC.Kernel IntegralARC.Kernel.TwistCol
  IntegralARC.Kernel.LetterSys IntegralARC.Tables IntegralARC.WordPoly
open scoped BigOperators

lemma spiOK_all : ∀ v < 8, SPO.piOK v = true := fun v hv ↦ SPO.piOK.all v (Nat.zero_le _) hv
lemma slabOK_all : ∀ k < 121, SPO.labOK k = true := fun k hk ↦ SPO.labOK.all k (Nat.zero_le _) hk

variable {R : Type} [CommRing R] {Q : PredStrict R} {ρ : ℕ → (PointAlg.alg (pS Q)).A} (L : SPLetters Q ρ)

include L in
lemma slabEqn {k b : ℕ} (hk : k < 121) (hb : b < 29) : eval ρ (SPO.o.eqn SP.u SPL.S k b) = 0 := by
  have h := slabOK_all k hk
  simp only [SPO.labOK, SPO.large, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true] at h
  rcases h.2 b hb with (((h1 | h1) | h1) | h1) | h1
  · have h2 := Nat.eq_of_beq_eq_true h1
    obtain ⟨rfl, rfl⟩ : k = 111 ∧ b = 24 := by omega
    exact eval_zero_of_pieces (s := 2000) (m := 7) L.good L.val (SPR.endOK.all 0 (by decide) (by decide)) SPR.l111.all
      (SPR.endOK.all 3 (by decide) (by decide))
  · have h2 := Nat.eq_of_beq_eq_true h1
    obtain ⟨rfl, rfl⟩ : k = 112 ∧ b = 24 := by omega
    exact eval_zero_of_pieces (s := 2000) (m := 11) L.good L.val (SPQ.endOK.all 2 (by decide) (by decide)) SPQ.labOK.all
      (SPQ.endOK.all 5 (by decide) (by decide))
  · have h2 := Nat.eq_of_beq_eq_true h1
    obtain ⟨rfl, rfl⟩ : k = 113 ∧ b = 24 := by omega
    exact eval_zero_of_pieces (s := 2000) (m := 6) L.good L.val (SPR.endOK.all 1 (by decide) (by decide)) SPR.l113.all
      (SPR.endOK.all 4 (by decide) (by decide))
  · have h2 := Nat.eq_of_beq_eq_true h1
    obtain ⟨rfl, rfl⟩ : k = 115 ∧ b = 24 := by omega
    exact eval_zero_of_pieces (s := 2000) (m := 12) L.good L.val (SPR.endOK.all 2 (by decide) (by decide)) SPR.l115.all
      (SPR.endOK.all 5 (by decide) (by decide))
  · exact eval_zeroX L.good L.val h1

/-- The action of the P¹ algebra on the composite. -/
abbrev spTot (Q : PredStrict R) : (p1Alg R true).Hom (TwistEnd.dga (spD Q)) :=
  spRho R Q.W.D Q.W.hom (predRho_vert Q)

/-- The components of the bimodule map at the arrows. -/
def spAlpha (ρ : ℕ → (PointAlg.alg (pS Q)).A) (l : P1Label) (g : SPIdx) : (vAlg R).A := spRow ρ (SPO.F (labNo l)) g

lemma spAlpha_lab {k : ℕ} (hk : k < 121) (g : SPIdx) : spAlpha ρ (MP.lab k) g = spRow ρ (SPO.F k) g := by
  unfold spAlpha
  rw [lab_inj (labNo_lt _) hk (lab_labNo _)]

include L

lemma spAlpha_spec (l : P1Label) (g : SPIdx) :
    spAlpha ρ l g ∈ (vAlg R).grading (l.deg - 1 + (spD Q).deg g) ∧ eV R l.tgt * spAlpha ρ l g = spAlpha ρ l g ∧
      spAlpha ρ l g * (spD Q).f g = spAlpha ρ l g ∧ (g.vert ≠ l.src → spAlpha ρ l g = 0) := by
  have h := slabOK_all _ (labNo_lt l)
  simp only [SPO.labOK, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3⟩ := lab_rec (labNo_lt l)
  have h := h.1.1.1
  rw [show SPO.o.dgl = PSO.o.dgl from rfl, show SPO.o.src = PSO.o.src from rfl, show SPO.o.tgt = PSO.o.tgt from rfl,
    ← h1, ← h2, ← h3, lab_labNo] at h
  exact spRow_spec L h g

/-- The Fox derivative of the components. -/
abbrev spFx (ρ : ℕ → (PointAlg.alg (pS Q)).A) := spProjFox R Q.W.D Q.W.hom (predRho_vert Q) (spAlpha ρ)

omit L in
lemma spFox : OData.IsFox (OData.tot (spHdiag Q) (succRho R)) (p1LocVHom R true) (spFx ρ) where
  zero := spProjFox_zero R _ _ _ _
  add := spProjFox_add R _ _ _ _
  mul ha hb g := spProjFox_mul R _ _ _ _ ha hb g

/-- The equations of the labels. -/
def spBim : SPProjBimMap R Q.W.D Q.W.H Q.W.hom (predRho_vert Q) Q.W.spAgree.basic where
  α := spAlpha ρ
  α_mem l g := (spAlpha_spec L l g).1
  α_vert l g h := (spAlpha_spec L l g).2.2.2 h
  α_left l g := (spAlpha_spec L l g).2.1
  α_right l g := (spAlpha_spec L l g).2.2.1
  α_d l g _ := by
    obtain ⟨k, hk, rfl⟩ := lab_surj l
    have h := slabOK_all k hk
    simp only [SPO.labOK, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, -⟩ := h
    obtain ⟨r1, r2, r3⟩ := lab_rec hk
    have hp := spiOK_all (SPO.o.tgt k) (r3 ▸ (MP.lab k).tgt.2)
    simp only [SPO.piOK, OData.rowOK, Bool.and_eq_true] at hp
    have key := OData.d_label (hdiag := spHdiag Q) L.good (spEvC Q L.old) (spCellSpec Q L.old) (spLabSpec Q L.old) spFox
      (fun k hk g ↦ (spProjFox_ofLabel R _ _ _ _ (fun l g h ↦ (spAlpha_spec L l g).2.2.2 h)
        (fun l g ↦ (spAlpha_spec L l g).2.1) (fun l g ↦ (spAlpha_spec L l g).2.2.1) (MP.lab k) g).trans (spAlpha_lab hk g))
      (k := k) hk h1 hp.1.1 (labE_d hk) h2 h3 g (slabEqn L hk (sCell.symm g.1.1).2)
    rw [show SPO.o.dgl = PSO.o.dgl from rfl, show SPO.o.src = PSO.o.src from rfl, show SPO.o.tgt = PSO.o.tgt from rfl,
      ← r1, ← r2, ← r3] at key
    have e : spAlpha ρ (MP.lab k) = spRow ρ (SPO.F k) := funext (spAlpha_lab hk)
    have ep (v : Fin 8) : spRow ρ (SPO.π v) = spPi Q v := funext (spRow_pi L spiOK_all v)
    refine (congrArg (fun f : SPIdx → (vAlg R).A ↦ (vAlg R).d (f g) - (((MP.lab k).deg - 1).negOnePow : ℤ) •
      ∑ g' : SPIdx, f g' * (spD Q).δ g' g) e).trans (key.trans ?_)
    exact congrArg₂ (fun f f' : SPIdx → (vAlg R).A ↦ (∑ g' : SPIdx, f g' *
        TwistEnd.val (spD Q) ((spTot Q).toAlgebraHom (p1ArrowElem R (MP.lab k))) g' g) -
      p1V R (p1ArrowElem R (MP.lab k)) * f' g - spFx ρ ((p1Alg R true).d (p1ArrowElem R (MP.lab k))) g) (ep _) (ep _)

omit L in
/-- The second half of the division theorem: the bimodule map to `S ⊗ P`, with acyclic cones at the vertices. -/
theorem exists_spIdBimMap (Q : PredStrict R) : ∃ B : P1IdBimMap (p1LocVHom R true) (spD Q) (spTot Q) SPIdx.vert,
    ∀ v, IsAcyclic (B.vertexCone (spRho_idem R Q.W.D Q.W.hom (predRho_vert Q)) v) := by
  obtain ⟨ρ, L⟩ := spClimb Q
  obtain ⟨B, -, hB⟩ := exists_spIdBimMap_of_proj R Q.W.D Q.W.H Q.W.hom (predRho_vert Q) Q.W.spAgree.basic (spBim L)
  exact ⟨B, hB⟩

end IntegralARC.ProjectiveLine
