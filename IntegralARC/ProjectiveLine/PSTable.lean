/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.SuccEntries
public import IntegralARC.Tables.PSData
public import IntegralARC.Tables.ValsU
public import IntegralARC.Tables.ValsV
public import IntegralARC.Kernel.TableHom

/-! # Union of the tables over `p1LocU R true` and `p1LocV R true` -/

@[expose] public noncomputable section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift IntegralARC.Kernel IntegralARC.Kernel.TwistCol
  IntegralARC.Kernel.LetterSys IntegralARC.Tables IntegralARC.WordPoly

variable (R : Type) [CommRing R]

/-- The letters of the successor without `η`. -/
abbrev rhoU0 : ℕ → (p1LocU R false).A :=
  U.rho R (p1SuccNuRel3 R) (succCols R) (p1SuccGamma R) (p1SuccGammaNorm R)

/-- The letters of the successor, with `η` at the end. -/
noncomputable def rhoU : ℕ → (uAlg R).A := snocV (homV (p1LocForgetU R) (rhoU0 R)) 254 (p1U R (aEta R))

/-- The records of these letters. -/
noncomputable def SU : LetterSys := U.S.snoc 254 (-1) 4 5 [(1, [59]), (-1, [58])]

lemma rhoU_lt {a : ℕ} (h : a < 254) : rhoU R a = (p1LocForgetU R).toAlgebraHom (rhoU0 R a) := snocV_lt h
lemma rhoU_eta : rhoU R 254 = p1U R (aEta R) := snocV_self

lemma forget_qU (x : pathAlgebra R (P1V false)) :
    (p1LocForgetU R).toAlgebraHom ((p1LocUHom R false).toAlgebraHom x) = p1U R (p1ForgetAlgHom R x) :=
  p1LocForgetU_apply_incl R x

lemma forgetU_e (v : Fin 8) :
    (p1LocForgetU R).toAlgebraHom ((p1LocUHom R false).toAlgebraHom (eP1 R v)) = p1U R (eP1 R v) :=
  (forget_qU R _).trans (congrArg (p1U R) (p1ForgetAlgHom_eP1 R v))

lemma forgetU_lab (l : P1Label) (hl : l.isPin = false) :
    (p1LocForgetU R).toAlgebraHom ((p1LocUHom R false).toAlgebraHom (pA R l hl)) = p1U R (pA R l hl) :=
  (forget_qU R _).trans (congrArg (p1U R) (p1ForgetAlgHom_pA R l hl))

lemma closedU : U.S.Closed 254 := (closed_zero _).step rfl (by decide +kernel)

theorem goodU : SU.Good (rhoU R) 255 := by
  refine ((U.good R _ _ _ _).hom (p1LocForgetU R)).snoc (closedU) (free_relBound _ _ _ _) (by decide) (by decide)
    (by decide +kernel) ?_ ?_ ?_ ?_
  · exact letterEta_mem (p1LocUHom R true)
  · exact (congrArg (· * _) (forgetU_e R 4)).trans (letterEta_left (p1LocUHom R true))
  · exact (congrArg (_ * ·) (forgetU_e R 5)).trans (letterEta_right (p1LocUHom R true))
  · refine (p1u_d_eta (R := R)).trans ?_
    have h1 : homV (p1LocForgetU R) (rhoU0 R) 59 = p1U R (ag R) := forgetU_lab R .g rfl
    have h2 : homV (p1LocForgetU R) (rhoU0 R) 58 = p1U R (at_ R) := forgetU_lab R .t rfl
    simp only [eval_cons, eval_nil, evalW_cons, evalW_nil, h1, h2]
    simp [sub_eq_add_neg]

theorem valsU : ValOK (rhoU R) 255 (assoc ValsU.vals) :=
  ((ValsU.valOK R (p1SuccNuRel3 R) (succCols R) (p1SuccGamma R) (p1SuccGammaNorm R) (p1SuccGamma_inf R).1
    (p1SuccGamma_inf R).2.1 (p1SuccGamma_inf R).2.2.1 (p1SuccGamma_inf R).2.2.2).hom (p1LocForgetU R)).snoc
    (by decide +kernel) _

/-- The numbering of the cells of the successor. -/
def sCell : Fin 29 ≃ SuccIdx :=
  Equiv.ofBijective (fun a ↦ MS.cell a) (by decide +kernel)

/-! ### Matrices -/

/-- The letters of the vertices in the table `V`. -/
def evL : ℕ → ℕ
  | 0 => 527
  | 1 => 525
  | 2 => 532
  | 3 => 531
  | 4 => 526
  | 5 => 528
  | 6 => 529
  | _ => 530

/-- The vertex of a cell. -/
def vn (a : ℕ) : ℕ := (MS.cell a).vert.val

/-- The positions treated by the tables. -/
def prs (k : ℕ) : List (ℕ × ℕ) :=
  if k < 120 then MS.prs k else if k = 120 then [(23, 24)] else MSinf.prs (k - 121)

/-- A row vanishes outside the positions allowed by the vertices; the others are treated. -/
def posB (v w : ℕ) (p : List (ℕ × ℕ)) (M : ℕ → SRow) : Bool :=
  (List.range 29).all fun a ↦ (List.range 29).all fun i ↦
    if vn a = v ∧ vn i = w then p.contains (a, i) else (SRow.ent (M a) i).isEmpty

def matB (k : ℕ) : Bool := (List.range 8).any fun v ↦ (List.range 8).any fun w ↦
  decide (V.l (PS.pos k) = evL v) && (decide (V.r (PS.pos k) = evL w) && posB v w (prs k) (PS.M k))

/-- Entries with letters below `254`. -/
def rowsB (m : ℕ) (M : ℕ → SRow) : Bool := (List.range m).all fun a ↦ (M a).all fun t ↦ below 254 t.2

lemma matB_all : ((List.range 126).all matB) = true := by decide +kernel
lemma actB_all : ((List.range 1393).all fun c ↦ decide (PS.act c = 0) ||
    (decide (PS.pos (PS.act c - 1) = c) && decide (PS.act c ≤ 126))) = true := by decide +kernel
lemma rowsMS : rowsB 3480 MS.tab = true := by decide +kernel
lemma rowsMSinf : rowsB 145 MSinf.tab = true := by decide +kernel
lemma rowsMSd : rowsB 29 MSd.tab = true := by decide +kernel

lemma rowsB_ent {m : ℕ} {M : ℕ → SRow} (h : rowsB m M = true) {a : ℕ} (ha : a < m) (i : ℕ) :
    below 254 (SRow.ent (M a) i) = true := by
  simp only [rowsB, below, List.all_eq_true, List.mem_range, SRow.ent, List.mem_flatMap] at h ⊢
  rintro x ⟨t, ht, hx⟩
  cases hb : (t.1 == i) <;> simp only [hb, Bool.cond_true, Bool.cond_false] at hx
  · simp at hx
  · exact h a ha t ht x hx

lemma eval_rhoU {p : Poly} (h : below 254 p = true) :
    eval (rhoU R) p = (p1LocForgetU R).toAlgebraHom (eval (rhoU0 R) p) :=
  (eval_congr (fun _ h1 ↦ rhoU_lt R h1) p h).trans (eval_hom _ p)

variable {R} (Q : PredStrict R)

/-- The letters of the predecessor. -/
abbrev rhoV : ℕ → (vAlg R).A := V.rho R Q.W

lemma rhoV_e (v : Fin 8) : rhoV Q (evL v) = p1V R (eP1 R v) := by fin_cases v <;> rfl

lemma rhoV_lab : ∀ k < 120, ∃ h : (MS.lab k).isPin = false, rhoV Q (PS.pos k) = p1V R (pA R (MS.lab k) h) := by
  intro k hk
  interval_cases k <;> exact ⟨rfl, rfl⟩

lemma rhoV_inf : ∀ j < 5, rhoV Q (PS.pos (121 + j)) = nuInfE R j := by
  intro j hj
  interval_cases j
  · exact congrArg PredNuInfData.dInf Q.hU
  · exact congrArg PredNuInfData.lam3 Q.hU
  · exact congrArg PredNuInfData.lam2 Q.hU
  · exact congrArg PredNuInfData.mu2 Q.hU
  · exact congrArg PredNuInfData.mu0 Q.hU

lemma infCol_eq : ∀ j < 5, infCol R j = infMat (succCols R) j := by
  intro j hj
  interval_cases j <;> rfl

/-- The treated positions. -/
lemma mat_prs {k : ℕ} (hk : k < 126) {a i : ℕ} (ha : a < 29) (h : (a, i) ∈ prs k) :
    TwistEnd.val (uS R) ((p1SuccHom R true).toAlgebraHom (rhoV Q (PS.pos k))) (MS.cell a) (MS.cell i) =
      eval (rhoU R) (SRow.ent (PS.M k a) i) := by
  unfold prs at h
  unfold PS.M
  by_cases h2 : k = 120
  · subst h2
    obtain ⟨rfl, rfl⟩ : a = 23 ∧ i = 24 := by simpa using h
    refine (congrArg (fun M : SMatU R true ↦ TwistEnd.val (uS R) M (MS.cell 23) (MS.cell 24)) (p1SuccHom_eta R)).trans ?_
    refine Eq.trans ?_ (by simp [SRow.ent] : eval (rhoU R) [(1, [254])] = _)
    refine Eq.trans ?_ (by simp [eval_cons, evalW_cons, rhoU_eta] : p1U R (aEta R) = _)
    have h1 : eP1 R 4 * aEta R = aEta R := (hs_aEta R).left
    have h2 : aEta R * eP1 R 5 = aEta R := (hs_aEta R).right
    refine congrArg (p1U R) ((ite_eq_left (c := (SuccIdx.e = SuccIdx.e ∧ SuccIdx.h = SuccIdx.h))
      (e := (0 : pathAlgebra R (P1V true))) ⟨rfl, rfl⟩).trans ?_)
    change eP1 R 4 * aEta R * eP1 R 5 = aEta R
    rw [h1, h2]
  split_ifs at h ⊢ with h1
  · obtain ⟨hl, e⟩ := rhoV_lab Q k h1
    rw [e, succHomT_lab, val_forgetAlg, eval_rhoU R (rowsB_ent rowsMS (by omega) i)]
    exact congrArg _ (MS.spec R (p1SuccNuRel3 R) (succCols R) (p1SuccGamma R) (p1SuccGammaNorm R) k
      (Nat.zero_le _) h1 (a, i) h)
  · obtain ⟨j, rfl⟩ : ∃ j, k = 121 + j := ⟨k - 121, by omega⟩
    have hj : j < 5 := by omega
    rw [Nat.add_sub_cancel_left] at h ⊢
    rw [rhoV_inf Q j hj, succHomT_inf, infCol_eq j hj, val_forgetAlg, eval_rhoU R (rowsB_ent rowsMSinf (by omega) i)]
    exact congrArg _ (MSinf.spec R (p1SuccNuRel3 R) (succCols R) (p1SuccGamma R) (p1SuccGammaNorm R) j
      (Nat.zero_le _) hj (a, i) h)

lemma posB_spec {v w : ℕ} {p : List (ℕ × ℕ)} {M : ℕ → SRow} (h : posB v w p M = true) {a i : ℕ} (ha : a < 29)
    (hi : i < 29) : ((a, i) ∈ p ∧ vn a = v ∧ vn i = w) ∨ (¬ (vn a = v ∧ vn i = w) ∧ SRow.ent (M a) i = []) := by
  simp only [posB, List.all_eq_true, List.mem_range] at h
  have := h a ha i hi
  split_ifs at this with h1
  · exact .inl ⟨by simpa using this, h1⟩
  · exact .inr ⟨h1, by simpa using this⟩

theorem mat_all {k : ℕ} (hk : k < 126) (a i : Fin 29) :
    TwistEnd.val (uS R) ((p1SuccHom R true).toAlgebraHom (rhoV Q (PS.pos k))) (sCell a) (sCell i) =
      eval (rhoU R) (SRow.ent (PS.M k a) i) := by
  have h := List.all_eq_true.mp matB_all k (List.mem_range.mpr hk)
  simp only [matB, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨v, hv, w, hw, h1, h2, h3⟩ := h
  rcases posB_spec h3 a.2 i.2 with h4 | ⟨h4, h5⟩
  · exact mat_prs Q hk a.2 h4.1
  · rw [h5, eval_nil]
    have hp : PS.pos k < 1393 := by
      have : ((List.range 126).all fun k ↦ decide (PS.pos k < 1393)) = true := by decide +kernel
      simpa using List.all_eq_true.mp this k (List.mem_range.mpr hk)
    refine succHomT_zero R (v := ⟨v, hv⟩) (w := ⟨w, hw⟩) ?_ ?_ fun h6 ↦
      h4 ⟨congrArg Fin.val h6.1, congrArg Fin.val h6.2⟩
    · rw [← rhoV_e Q ⟨v, hv⟩]; exact h1 ▸ (V.good R Q.W).left _ hp
    · rw [← rhoV_e Q ⟨w, hw⟩]; exact h2 ▸ (V.good R Q.W).right _ hp

lemma uDelta_zero {a i : SuccIdx} (h : a.vert ≠ i.vert) : (uS R).δ a i = 0 := by
  refine (congrArg (p1U R) (?_ : p1SuccDelta R true a i = 0)).trans p1u_zero
  unfold p1SuccDelta
  split <;> first | rfl | exact (h rfl).elim

lemma delB : ((List.range 29).all fun a ↦ (List.range 29).all fun i ↦
    if vn a = vn i then (MSd.prs 0).contains (a, i) else (SRow.ent (MSd.tab a) i).isEmpty) = true := by
  decide +kernel

theorem del_all (a i : Fin 29) : (uS R).δ (sCell a) (sCell i) = eval (rhoU R) (SRow.ent (MSd.tab a) i) := by
  have h := delB
  simp only [List.all_eq_true, List.mem_range] at h
  have h := h a a.2 i i.2
  split_ifs at h with h1
  · rw [eval_rhoU R (rowsB_ent rowsMSd a.2 i)]
    refine (p1LocForgetU_succDelta R _ _).symm.trans (congrArg _ ?_)
    have := MSd.spec R (p1SuccNuRel3 R) (succCols R) (p1SuccGamma R) (p1SuccGammaNorm R) 0 le_rfl Nat.zero_lt_one
      (a, i) (by simpa using h)
    rw [Nat.zero_mul, Nat.zero_add] at this
    exact this
  · rw [show SRow.ent (MSd.tab a) i = [] by simpa using h, eval_nil]
    exact uDelta_zero fun h2 ↦ h1 (congrArg Fin.val h2)

lemma rhoU_e (v : Fin 8) : rhoU R v = p1U R (eP1 R v) := by
  rw [rhoU_lt R (by omega)]
  refine Eq.trans (congrArg _ ?_) (forgetU_e R v)
  fin_cases v <;> rfl

lemma baseB : ∀ a : Fin 29, PS.base a = (sCell a).base.val := by decide +kernel
lemma vertB : ∀ a : Fin 29, PS.vt a = evL (sCell a).vert.val := by decide +kernel
lemma degB : ∀ a : Fin 29, (sCell a).deg = PS.dg a := by decide +kernel

theorem psSpec : PS.u.Spec (uS R) (p1SuccHom R true) SU V.S (rhoU R) (rhoV Q) sCell where
  gA := goodU R
  gC := V.good R Q.W
  M c hc k hk a i := by
    have h := List.all_eq_true.mp actB_all c (List.mem_range.mpr hc)
    have hk' : PS.act c = k + 1 := hk
    simp only [hk', Nat.succ_ne_zero, decide_false, Bool.false_or, Nat.add_sub_cancel, Bool.and_eq_true,
      decide_eq_true_eq] at h
    rw [← h.1]
    exact mat_all Q (by omega) a i
  δ a i := del_all a i
  f a := ((rhoU_e (R := R) _).symm.trans (congrArg (rhoU R) (baseB a).symm) : _)
  dg a := degB a
  vert a i := by
    change TwistEnd.val (uS R) ((p1SuccHom R true).toAlgebraHom (rhoV Q (PS.vt a))) _ _ = _
    rw [vertB a, rhoV_e, succHomT_e]
    by_cases h : a = i
    · subst h; rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left rfl]
    · rw [ite_eq_right (fun h' ↦ h (sCell.injective h'.1)), ite_eq_right h]

theorem psOk : PS.u.ok SU V.S 126 = true := by decide +kernel

/-- The letters of the union. -/
abbrev psRho : ℕ → (PointAlg.alg (uS R)).A := PS.u.rho (uS R) (p1SuccHom R true) (rhoU R) (rhoV Q) sCell

theorem psGood : (PS.u.sys SU V.S).Good (psRho Q) 1677 := UData.good (psSpec Q) psOk

/-- Explicit values in the union. -/
noncomputable def psE : Vals := PS.u.vals (assoc ValsU.vals) (assoc ValsV.vals)

theorem psVal : ValOK (psRho Q) 1677 psE :=
  UData.valOK (valsU R) (ValsV.valOK R Q) (by decide +kernel) (by decide +kernel)

end IntegralARC.ProjectiveLine
