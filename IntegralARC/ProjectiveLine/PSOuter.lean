/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.PSTable
public import IntegralARC.Tables.PSLab
public import IntegralARC.ProjectiveLine.DivisionPSVert

/-! # The labels on the predecessor, read in the union

The matrices of the labels on the predecessor and its differential satisfy the specifications used in
`TwoSided`. -/

@[expose] public noncomputable section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift IntegralARC.Kernel IntegralARC.Kernel.TwistCol
  IntegralARC.Kernel.LetterSys IntegralARC.Tables IntegralARC.WordPoly

variable {R : Type} [CommRing R] (Q : PredStrict R)

/-- The numbering of the cells of the predecessor. -/
def pCell : Fin 35 ≃ PredIdx :=
  Equiv.ofBijective (fun a ↦ MP.cell a) (by decide +kernel)

/-! ### Labels -/

variable (R) in
/-- The identity of the P¹ algebra. -/
def p1Id : (p1Alg R true).Hom (p1Alg R true) where
  toAlgebraHom := AlgHom.id R _
  map_grading _ _ h := h
  map_d _ := rfl

variable (R) in
/-- The labels, with `η` at the end. -/
def labE (k : ℕ) : (p1Alg R true).A := p1ArrowElem R (MP.lab k)

lemma labE_eta : labE R 120 = aEta R := rfl

lemma labE_lab : ∀ k < 120, labE R k = L.rho R true (p1Alg R true) (p1Id R) (8 + k) := by
  intro k hk
  interval_cases k <;> rfl

lemma lrho_id {B : DifferentialGradedAlgebra.{0, 0} R} (f : (p1Alg R true).Hom B) :
    ∀ a < 128, f.toAlgebraHom (L.rho R true (p1Alg R true) (p1Id R) a) = L.rho R true B f a := by
  intro a ha
  interval_cases a <;> rfl

lemma labE_mem {k : ℕ} (hk : k < 121) : labE R k ∈ (p1Alg R true).grading (PSO.o.dgl k) := by
  by_cases h : k < 120
  · rw [labE_lab k h, show PSO.o.dgl k = L.deg (8 + k) from ite_eq_left h]
    exact (L.good R true _ (p1Id R)).mem (8 + k) (show 8 + k < 128 by omega)
  · obtain rfl : k = 120 := by omega
    exact (hs_aEta R).deg

lemma dlB : ((List.range 120).all fun k ↦ (L.D (8 + k)).all fun t ↦ t.2.all fun a ↦ decide (8 ≤ a ∧ a < 128)) = true := by
  decide +kernel

lemma labE_d {k : ℕ} (hk : k < 121) : (p1Alg R true).d (labE R k) = eval (labE R) (PSO.o.dl k) := by
  by_cases h : k < 120
  · rw [labE_lab k h, show PSO.o.dl k = rename (· - 8) (L.D (8 + k)) from ite_eq_left h, eval_map]
    refine ((L.good R true _ (p1Id R)).d (8 + k) (show 8 + k < 128 by omega)).trans ?_
    have h1 := List.all_eq_true.mp dlB k (List.mem_range.mpr h)
    simp only [List.all_eq_true, decide_eq_true_eq] at h1
    change eval (L.rho R true (p1Alg R true) (p1Id R)) (L.D (8 + k)) = _
    generalize L.D (8 + k) = p at h1 ⊢
    induction p with
    | nil => rfl
    | cons t p ih =>
      obtain ⟨c, w⟩ := t
      rw [eval_cons, eval_cons, ih fun t ht ↦ h1 t (by simp [ht])]
      congr 2
      have h2 := h1 (c, w) (by simp)
      clear h1 ih
      induction w with
      | nil => rfl
      | cons a w ih =>
        rw [evalW_cons, evalW_cons, ih fun b hb ↦ h2 b (by simp [hb])]
        have h3 := h2 a (by simp)
        congr 1
        rw [labE_lab (a - 8) (by omega), Nat.add_sub_cancel' h3.1]
  · obtain rfl : k = 120 := by omega
    refine (dP1_aEta R).trans ?_
    change _ = eval (labE R) [(1, [51]), (-1, [50])]
    have e1 : labE R 51 = ag R := rfl
    have e2 : labE R 50 = at_ R := rfl
    rw [eval_cons, eval_cons, eval_nil, evalW_cons, evalW_cons, evalW_nil, e1, e2, one_zsmul, neg_one_zsmul, add_zero,
      sub_eq_add_neg]
    exact congrArg₂ (fun x y ↦ x + -y) (mul_one (M := (p1Alg R true).A) _).symm (mul_one (M := (p1Alg R true).A) _).symm

lemma p1ArrowElem_spec (l : P1Label) : HasSpec (R := R) (withPin := true) l.tgt l.src l.deg (p1ArrowElem R l) := by
  by_cases h : l.isPin = false
  · exact HasSpec.ofLabel (R := R) (withPin := true) l h
  · cases l <;> first | exact absurd rfl h | exact hs_aEta R

/-! ### Matrices on the predecessor -/

/-- The predecessor homomorphism on the labels. -/
abbrev predRho : (p1Alg R true).Hom (TwistEnd.dga (p1PredData R Q.W.D)) := Q.W.hom.comp (p1LocUHom R true)

lemma predRho_vert : P1PredDiagVertexMap R Q.W.D (predRho Q) := Q.W.spAgree.hv

lemma predRho_lab : ∀ k < 121, (predRho Q).toAlgebraHom (labE R k) =
    p1PredLabelImg R Q.W.D Q.W.H Q.W.R4 Q.W.I Q.W.NF (MP.lab k) := by
  intro k hk
  by_cases h : k < 120
  · have h1 : (MP.lab k).isPin = false := by
      have : ((List.range 120).all fun k ↦ (MP.lab k).isPin == false) = true := by decide +kernel
      simpa using List.all_eq_true.mp this k (List.mem_range.mpr h)
    exact (Q.W.hom_apply _).trans (p1PredBaseHom_pA R Q.W.D Q.W.H Q.W.R4 Q.W.I Q.W.NF (MP.lab k) h1)
  · obtain rfl : k = 120 := by omega
    exact (Q.W.hom_apply _).trans (p1PredBaseHom_aEta R Q.W.D Q.W.H Q.W.R4 Q.W.I Q.W.NF)

lemma pMat_mul (M N : TwistEnd.Mat (p1PredData R Q.W.D)) (a i : PredIdx) : TwistEnd.val (p1PredData R Q.W.D) (M * N) a i =
    ∑ c : PredIdx, TwistEnd.val (p1PredData R Q.W.D) M a c * TwistEnd.val (p1PredData R Q.W.D) N c i := rfl

/-- An entry outside the vertices vanishes. -/
lemma predRho_zero {x : (p1Alg R true).A} {v w : Fin 8} (h1 : (show (p1Alg R true).A from eP1 R v) * x = x)
    (h2 : x * (show (p1Alg R true).A from eP1 R w) = x)
    {a i : PredIdx} (h : ¬ (a.vert = v ∧ i.vert = w)) :
    TwistEnd.val (p1PredData R Q.W.D) ((predRho Q).toAlgebraHom x) a i = 0 := by
  by_cases ha : a.vert = v
  · have hi : ¬ i.vert = w := fun hi ↦ h ⟨ha, hi⟩
    rw [← h2, map_mul]
    refine (pMat_mul Q _ _ _ _).trans (Finset.sum_eq_zero fun c _ ↦ ?_)
    have h3 : TwistEnd.val (p1PredData R Q.W.D) ((predRho Q).toAlgebraHom (eP1 R w)) c i = 0 :=
      (predRho_vert Q w c i).trans (ite_eq_right fun hc : c = i ∧ c.vert = w ↦ hi (hc.1 ▸ hc.2))
    rw [h3, mul_zero]
  · rw [← h1, map_mul]
    refine (pMat_mul Q _ _ _ _).trans (Finset.sum_eq_zero fun c _ ↦ ?_)
    have h3 : TwistEnd.val (p1PredData R Q.W.D) ((predRho Q).toAlgebraHom (eP1 R v)) a c = 0 :=
      (predRho_vert Q v a c).trans (ite_eq_right fun hc : a = c ∧ a.vert = v ↦ ha hc.2)
    rw [h3, zero_mul]

/-- A row vanishes outside the positions allowed by the vertices; the others are treated. -/
def posP (v w : ℕ) (p : List (ℕ × ℕ)) (M : ℕ → SRow) : Bool :=
  (List.range 35).all fun a ↦ (List.range 35).all fun i ↦
    if (MP.cell a).vert.val = v ∧ (MP.cell i).vert.val = w then p.contains (a, i) else (SRow.ent (M a) i).isEmpty

lemma posP_all : ((List.range 121).all fun k ↦ posP (MP.lab k).tgt.val (MP.lab k).src.val (MP.prs k) (PSO.o.N k)) = true := by
  decide +kernel

lemma posP_del : ((List.range 35).all fun a ↦ (List.range 35).all fun i ↦
    if (MP.cell a).vert = (MP.cell i).vert then (MPd.prs 0).contains (a, i) else (SRow.ent (MPd.tab a) i).isEmpty) = true := by
  decide +kernel

theorem predRho_lists {k : ℕ} (hk : k < 121) : OData.Lists PSO.o (rhoV Q) pCell (PSO.o.N k)
    fun b' b ↦ TwistEnd.val (p1PredData R Q.W.D) ((predRho Q).toAlgebraHom (labE R k)) b' b := fun a i ↦ by
  have h := List.all_eq_true.mp posP_all k (List.mem_range.mpr hk)
  simp only [posP, List.all_eq_true, List.mem_range] at h
  have h := h a a.2 i i.2
  split_ifs at h with h1
  · rw [predRho_lab Q k hk]
    exact MP.spec R Q.W k (Nat.zero_le _) hk (a, i) (by simpa using h)
  · rw [show SRow.ent (PSO.o.N k a) i = [] by simpa using h, eval_nil]
    exact predRho_zero Q (p1ArrowElem_spec (R := R) (MP.lab k)).left (p1ArrowElem_spec (R := R) (MP.lab k)).right fun h6 ↦
      h1 ⟨congrArg Fin.val h6.1, congrArg Fin.val h6.2⟩

theorem pred_del : OData.Lists PSO.o (rhoV Q) pCell PSO.o.δ (p1PredData R Q.W.D).δ := fun a i ↦ by
  have h := posP_del
  simp only [List.all_eq_true, List.mem_range] at h
  have h := h a a.2 i i.2
  split_ifs at h with h1
  · have := MPd.spec R Q.W 0 le_rfl Nat.zero_lt_one (a, i) (by simpa using h)
    rw [Nat.zero_mul, Nat.zero_add] at this
    exact this
  · rw [show SRow.ent (PSO.o.δ a) i = [] from List.isEmpty_iff.mp h, eval_nil]
    exact p1PredDelta_vert R Q.W.D _ _ h1

/-! ### The specifications in an extension of the union -/

lemma pbaseB : ∀ b : Fin 35, PSO.base b = evL (pCell b).base.val := by decide +kernel
lemma degPB : ∀ b : Fin 35, (pCell b).deg = PSO.dg b := by decide +kernel
lemma evL_lt : ∀ v : Fin 8, evL v < 1393 := by decide +kernel
lemma matOK_all : ((List.range 121).all fun k ↦ PSO.o.matOK PS.u (PSO.o.N k)) = true := by decide +kernel
lemma bdF_all : ((List.range 121).all fun k ↦ SRow.bd 35 (PSO.F k)) = true := by decide +kernel

variable (R) in
lemma rhoU_labE : ∀ a < 128, rhoU R a = L.rho R true (uAlg R) (p1LocUHom R true) a := by
  intro a ha
  interval_cases a <;> first
    | exact forgetU_e R _
    | exact forgetU_lab R _ rfl

/-- The composite is cut at the vertices. -/
abbrev psHdiag := p1CompPS_hdiag R (p1PredData R Q.W.D) PredIdx.base fun _ ↦ rfl

variable {ρ : ℕ → (PointAlg.alg (uS R)).A} (hρ : ∀ a < 1677, ρ a = psRho Q a)
include hρ

theorem psEvC : OData.EvC (uS R) (p1SuccHom R true) PS.u (rhoV Q) ρ := fun p hp hn ↦ by
  refine Eq.trans ?_ (UData.eval_C (u := PS.u) (T := uS R) (σ := p1SuccHom R true) (ρA := rhoU R) (ρC := rhoV Q)
    (E := sCell) p hp hn)
  refine eval_congr (n := 1677) (fun a ha ↦ hρ a ha) (p := PS.u.toC p) ?_
  simp only [UData.toC, rename, below, List.all_eq_true, List.mem_map, decide_eq_true_eq] at hp ⊢
  rintro _ ⟨t, ht, rfl⟩ a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  have := hp t ht b hb
  change b < 1393 at this
  change 255 + b < 1677
  omega

theorem psCellSpec : OData.CellSpec (uS R) (p1SuccHom R true) (p1PredData R Q.W.D) PSO.o PS.u (rhoV Q) pCell ρ where
  δ := pred_del Q
  ok := by decide +kernel
  dg := degPB
  bs b := by
    rw [show PSO.o.bs b = evL (pCell b).base.val from pbaseB b, hρ _ (by
      have := evL_lt (pCell b).base
      change 255 + _ < 1677
      omega)]
    refine (UData.rho_C' (evL_lt _)).trans ?_
    rw [rhoV_e]
    rfl

theorem psLabSpec : OData.LabSpec (uS R) (predRho Q) PSO.o PS.u (rhoV Q) pCell ρ (labE R) (p1LocUHom R true) where
  mem _ hk := labE_mem hk
  lists _ hk := predRho_lists Q hk
  ok k hk := List.all_eq_true.mp matOK_all k (List.mem_range.mpr hk)
  letter k hk := by
    by_cases h : k < 120
    · rw [show PSO.o.lc k = 8 + k from ite_eq_left h, hρ _ (by omega)]
      refine (UData.rho_A (show 8 + k < 255 by omega)).trans (congrArg _ ?_)
      rw [labE_lab k h, lrho_id (p1LocUHom R true) (8 + k) (show 8 + k < 128 by omega)]
      exact rhoU_labE R (8 + k) (by omega)
    · obtain rfl : k = 120 := by have : k < 121 := hk; omega
      rw [show PSO.o.lc 120 = 254 from rfl, hρ _ (by omega)]
      exact (UData.rho_A (show 254 < 255 by omega)).trans (congrArg _ snocV_self)
  bd k hk := List.all_eq_true.mp bdF_all k (List.mem_range.mpr hk)

end IntegralARC.ProjectiveLine
