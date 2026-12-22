/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.SPTests

/-! # Contractions of the tests for `S ⊗ P` -/

@[expose] public noncomputable section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace IntegralARC.Kernel.TwistCol

open DifferentialGraded
open scoped BigOperators

/-- Renumber the cells of a contraction. -/
def Contr.reind {k : Type} [CommRing k] {E : DifferentialGradedAlgebra.{0, 0} k} {ι κ : Type}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (C : Contr E ι) (e : κ ≃ ι) : Contr E κ where
  deg j := C.deg (e j)
  f j := C.f (e j)
  δ j i := C.δ (e j) (e i)
  H j i := C.H (e j) (e i)
  H_mem _ _ := C.H_mem _ _
  H_left _ _ := C.H_left _ _
  H_right _ _ := C.H_right _ _
  H_d a b := by
    rw [Equiv.sum_comp e (fun c ↦ C.δ (e a) c * C.H c (e b)), Equiv.sum_comp e (fun c ↦ C.H (e a) c * C.δ c (e b)),
      C.H_d]
    simp only [e.apply_eq_iff_eq]

end IntegralARC.Kernel.TwistCol

namespace IntegralARC.ProjectiveLine

open DifferentialGraded TauCeti TauCeti.PathAlgebra IntegralARC.Lift IntegralARC.Kernel IntegralARC.Kernel.TwistCol
  IntegralARC.Kernel.LetterSys IntegralARC.Tables IntegralARC.WordPoly
open scoped BigOperators

variable {R : Type} [CommRing R] (Q : PredStrict R)

/-! ### Entries of `predRelTotal` -/

section Entries

variable (D : PredData R) (H : PredHData R D)

lemma relδ_0m (a : Fin 2) (b : Fin 3) (q : PredRm1Idx) : (predRelTotal R D H).δ (relP0 a) (relM b q) =
    if a.1 = b.1 then p1V R (xP R) * eH0 R D H q else if a.1 = 1 ∧ b.1 = 2 then p1V R (yP R) * eH0 R D H q else 0 := by
  rw [predRelTotal_δ, show cmpFullDelta R D (relP0 a).1.2 (relM b q).1.2 = 0 from rfl, smul_zero, ite_self, zero_add]
  fin_cases a <;> fin_cases b <;> rfl

lemma relδ_0t (a b : Fin 2) (r : R0Idx) : (predRelTotal R D H).δ (relP0 a) (relT b r) =
    if a.1 = b.1 then (if a.1 = 0 then pVal R (predH1 R D H) .p1r r.1 else -pVal R (predH1 R D H) .p1r r.1) else 0 := by
  rw [predRelTotal_δ, show cmpFullDelta R D (relP0 a).1.2 (relT b r).1.2 = 0 from rfl, smul_zero, ite_self, zero_add]
  fin_cases a <;> fin_cases b <;> rfl

lemma relδ_00 (a b : Fin 2) : (predRelTotal R D H).δ (relP0 a) (relP0 b) = 0 := by
  rw [predRelTotal_δ, show cmpFullDelta R D (relP0 a).1.2 (relP0 b).1.2 = 0 from rfl, smul_zero, ite_self, zero_add]
  fin_cases a <;> fin_cases b <;> rfl

lemma relδ_01 (a : Fin 2) : (predRelTotal R D H).δ (relP0 a) relP1 = if a.1 = 0 then -p1V R (yP R) else -p1V R (xP R) := by
  rw [predRelTotal_δ, show cmpFullDelta R D (relP0 a).1.2 relP1.1.2 = 0 from rfl, smul_zero, ite_self, zero_add]
  fin_cases a <;> rfl

lemma relδ_10 (b : Fin 2) : (predRelTotal R D H).δ relP1 (relP0 b) = 0 := by
  rw [predRelTotal_δ, show cmpFullDelta R D relP1.1.2 (relP0 b).1.2 = 0 from rfl, smul_zero, ite_self, zero_add]
  fin_cases b <;> rfl

lemma relδ_11 : (predRelTotal R D H).δ relP1 relP1 = 0 := by
  rw [predRelTotal_δ, show cmpFullDelta R D relP1.1.2 relP1.1.2 = 0 from rfl, smul_zero, ite_self, zero_add]
  rfl

lemma relδ_1m (b : Fin 3) (q : PredRm1Idx) : (predRelTotal R D H).δ relP1 (relM b q) = 0 := by
  rw [predRelTotal_δ, show cmpFullDelta R D relP1.1.2 (relM b q).1.2 = 0 from rfl, smul_zero, ite_self, zero_add]
  fin_cases b <;> rfl

lemma relδ_1t (b : Fin 2) (r : R0Idx) : (predRelTotal R D H).δ relP1 (relT b r) =
    if b.1 = 0 then pVal R (predH1 R D H) .p1x r.1 else 0 := by
  rw [predRelTotal_δ, show cmpFullDelta R D relP1.1.2 (relT b r).1.2 = 0 from rfl, smul_zero, ite_self, zero_add]
  fin_cases b <;> rfl

lemma relδ_m0 (a : Fin 3) (p : PredRm1Idx) (b : Fin 2) : (predRelTotal R D H).δ (relM a p) (relP0 b) = 0 := by
  rw [predRelTotal_δ, show cmpFullDelta R D (relM a p).1.2 (relP0 b).1.2 = 0 from rfl, smul_zero, ite_self, zero_add]
  fin_cases a <;> fin_cases b <;> rfl

lemma relδ_m1 (a : Fin 3) (p : PredRm1Idx) : (predRelTotal R D H).δ (relM a p) relP1 = 0 := by
  rw [predRelTotal_δ, show cmpFullDelta R D (relM a p).1.2 relP1.1.2 = 0 from rfl, smul_zero, ite_self, zero_add]
  fin_cases a <;> rfl

lemma relδ_mm (a b : Fin 3) (p q : PredRm1Idx) : (predRelTotal R D H).δ (relM a p) (relM b q) =
    if a.1 = b.1 then -predRm1Delta R D p q else 0 := by
  rw [predRelTotal_δ, show predRelVal R D H (relM a p).1.1 (relM b q).1.1 (relM a p).1.2 (relM b q).1.2 = 0 from by
      fin_cases a <;> fin_cases b <;> cases p <;> rfl, add_zero,
    show ((relSlotDeg (relM a p).1.1).negOnePow : ℤ) = -1 from by fin_cases a <;> rfl, neg_one_zsmul]
  by_cases h : a = b
  · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]; rfl
  · rw [ite_eq_right (fun h' ↦ h (Fin.ext h')), ite_eq_right fun h' ↦ h (Fin.ext (by
      have := congrArg Fin.val h'; dsimp only at this; omega))]

lemma relδ_mt (a : Fin 3) (b : Fin 2) (p : PredRm1Idx) (r : R0Idx) : (predRelTotal R D H).δ (relM a p) (relT b r) =
    if b.1 = 0 then (if a.1 = 0 then (match p with | .r0y i => if i = r then eV R i.1.base else 0 | _ => 0)
        else if a.1 = 1 then (match p with | .r0x i => if i = r then eV R i.1.base else 0 | _ => 0) else 0)
      else (if a.1 = 1 then -(match p with | .r0y i => if i = r then eV R i.1.base else 0 | _ => 0)
        else if a.1 = 2 then (match p with | .r0x i => if i = r then eV R i.1.base else 0 | _ => 0) else 0) := by
  rw [predRelTotal_δ, show cmpFullDelta R D (relM a p).1.2 (relT b r).1.2 = 0 from rfl, smul_zero, ite_self, zero_add]
  fin_cases a <;> fin_cases b <;> cases p <;> first | rfl | exact (neg_zero (G := (vAlg R).A)).symm

lemma relδ_t0 (a : Fin 2) (p : R0Idx) (b : Fin 2) : (predRelTotal R D H).δ (relT a p) (relP0 b) = 0 := by
  rw [predRelTotal_δ, show cmpFullDelta R D (relT a p).1.2 (relP0 b).1.2 = 0 from rfl, smul_zero, ite_self, zero_add]
  fin_cases a <;> fin_cases b <;> rfl

lemma relδ_t1 (a : Fin 2) (p : R0Idx) : (predRelTotal R D H).δ (relT a p) relP1 = 0 := by
  rw [predRelTotal_δ, show cmpFullDelta R D (relT a p).1.2 relP1.1.2 = 0 from rfl, smul_zero, ite_self, zero_add]
  fin_cases a <;> rfl

lemma relδ_tm (a : Fin 2) (p : R0Idx) (b : Fin 3) (q : PredRm1Idx) : (predRelTotal R D H).δ (relT a p) (relM b q) = 0 := by
  rw [predRelTotal_δ, show cmpFullDelta R D (relT a p).1.2 (relM b q).1.2 = 0 from rfl, smul_zero, ite_self, zero_add]
  fin_cases a <;> fin_cases b <;> rfl

lemma relδ_tt (a b : Fin 2) (p r : R0Idx) : (predRelTotal R D H).δ (relT a p) (relT b r) =
    if a.1 = b.1 then p1PredDelta R D p.1 r.1 else 0 := by
  rw [predRelTotal_δ, show predRelVal R D H (relT a p).1.1 (relT b r).1.1 (relT a p).1.2 (relT b r).1.2 = 0 from by
      fin_cases a <;> fin_cases b <;> rfl, add_zero,
    show ((relSlotDeg (relT a p).1.1).negOnePow : ℤ) = 1 from by fin_cases a <;> rfl, one_zsmul]
  by_cases h : a = b
  · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]; rfl
  · rw [ite_eq_right (fun h' ↦ h (Fin.ext h')), ite_eq_right fun h' ↦ h (Fin.ext (by
      have := congrArg Fin.val h'; dsimp only at this; omega))]

end Entries

/-! ### The same entries in letters -/

namespace RelCode

lemma ent_eq {k : ℕ} (hk : k < 121) {a i : ℕ} (ha : a < 35) (hi : i < 35) : eval (rhoV Q) (ent k a i) =
    pVal R (p1PredLabelImg R Q.W.D Q.W.H Q.W.R4 Q.W.I Q.W.NF (MP.lab k)) (pCell ⟨a, ha⟩) (pCell ⟨i, hi⟩) :=
  ((predRho_lists Q hk ⟨a, ha⟩ ⟨i, hi⟩).symm.trans
    (congrArg (fun M ↦ TwistEnd.val (p1PredData R Q.W.D) M (pCell ⟨a, ha⟩) (pCell ⟨i, hi⟩)) (predRho_lab Q k hk)) : _)

lemma del_eq {a i : ℕ} (ha : a < 35) (hi : i < 35) :
    eval (rhoV Q) (del a i) = p1PredDelta R Q.W.D (pCell ⟨a, ha⟩) (pCell ⟨i, hi⟩) := (pred_del Q ⟨a, ha⟩ ⟨i, hi⟩).symm

lemma neg_eq (p : Poly) : eval (rhoV Q) (neg p) = -eval (rhoV Q) p := by
  unfold neg; rw [eval_scale, neg_one_zsmul]

lemma r0C_lt {r : ℕ} (h : r < 12) : (r0C r).1 = pCell ⟨4 + r, by omega⟩ := by
  unfold r0C; rw [dite_eq_left h]

lemma r1C_lt {r : ℕ} (h : r < 13) : (r1C r).1 = pCell ⟨16 + r, by omega⟩ := by
  unfold r1C; rw [dite_eq_left h]

lemma rmC_cases {p : ℕ} (hp : p < 37) : (p < 12 ∧ rmC p = .r0x (r0C p) ∧ pc p = 4 + p) ∨
    (¬ p < 12 ∧ p < 24 ∧ rmC p = .r0y (r0C (p - 12)) ∧ pc p = 4 + (p - 12)) ∨
      (¬ p < 12 ∧ ¬ p < 24 ∧ rmC p = .r0r (r1C (p - 24)) ∧ pc p = 16 + (p - 24)) := by
  unfold rmC pc
  by_cases h1 : p < 12
  · exact .inl ⟨h1, ite_eq_left h1, ite_eq_left h1⟩
  · by_cases h2 : p < 24
    · exact .inr (.inl ⟨h1, h2, (ite_eq_right h1).trans (ite_eq_left h2), (ite_eq_right h1).trans (by omega)⟩)
    · exact .inr (.inr ⟨h1, h2, (ite_eq_right h1).trans (ite_eq_right h2), (ite_eq_right h1).trans (by omega)⟩)

lemma eH_eq {p : ℕ} (hp : p < 37) : eval (rhoV Q) (eH p) = eH0 R Q.W.D Q.W.H (rmC p) := by
  unfold eH
  rcases rmC_cases hp with ⟨h1, e, e'⟩ | ⟨h1, h2, e, e'⟩ | ⟨h1, h2, e, e'⟩
  · rw [ite_eq_left h1, e, e', ent_eq Q (by omega) (by omega) (by omega)]
    exact congrArg (pVal R (predH1 R Q.W.D Q.W.H) .p1x) (r0C_lt h1).symm
  · rw [ite_eq_right h1, ite_eq_left h2, e, e', ent_eq Q (by omega) (by omega) (by omega)]
    exact congrArg (pVal R (predH1 R Q.W.D Q.W.H) .p1y) (r0C_lt (by omega)).symm
  · rw [ite_eq_right h1, ite_eq_right h2, e, e', neg_eq, ent_eq Q (by omega) (by omega) (by omega)]
    exact congrArg (fun x ↦ -pVal R (predH0 R Q.W.D) .p0 x) (r1C_lt (by omega)).symm

lemma rm_eq {p q : ℕ} (hp : p < 37) (hq : q < 37) :
    eval (rhoV Q) (rm p q) = predRm1Delta R Q.W.D (rmC p) (rmC q) := by
  unfold rm
  rcases rmC_cases hp with ⟨h1, e, e'⟩ | ⟨h1, h2, e, e'⟩ | ⟨h1, h2, e, e'⟩ <;>
    rcases rmC_cases hq with ⟨k1, f, f'⟩ | ⟨k1, k2, f, f'⟩ | ⟨k1, k2, f, f'⟩ <;> rw [e, f, e', f']
  · rw [ite_eq_left h1, ite_eq_left k1, del_eq Q (by omega) (by omega), ← r0C_lt h1, ← r0C_lt k1]; rfl
  · rw [ite_eq_left h1, ite_eq_right k1, ite_eq_left k2]; rfl
  · rw [ite_eq_left h1, ite_eq_right k1, ite_eq_right k2, ent_eq Q (by omega) (by omega) (by omega), ← r0C_lt h1,
      ← r1C_lt (by omega)]; rfl
  · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left k1]; rfl
  · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right k1, ite_eq_left k2, del_eq Q (by omega) (by omega),
      ← r0C_lt (by omega), ← r0C_lt (by omega)]; rfl
  · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right k1, ite_eq_right k2, neg_eq,
      ent_eq Q (by omega) (by omega) (by omega), ← r0C_lt (by omega), ← r1C_lt (by omega)]; rfl
  · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left (by omega)]; rfl
  · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left k2]; rfl
  · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right k2, neg_eq, del_eq Q (by omega) (by omega),
      ← r1C_lt (by omega), ← r1C_lt (by omega)]; rfl

lemma r0C_inj {r s : ℕ} (hr : r < 12) (hs : s < 12) : r0C r = r0C s ↔ r = s := by
  constructor
  · intro h
    have h1 := congrArg Subtype.val h
    rw [r0C_lt hr, r0C_lt hs] at h1
    have := congrArg Fin.val (pCell.injective h1)
    dsimp only at this; omega
  · rintro rfl; rfl

lemma base_eq {r : ℕ} (hr : r < 12) : rhoV Q (PSO.base (4 + r)) = eV R (r0C r).1.base := by
  rw [r0C_lt hr]
  exact (congrArg (rhoV Q) (pbaseB ⟨4 + r, by omega⟩)).trans (rhoV_e Q _)

lemma kr_x {p r : ℕ} (hp : p < 37) (hr : r < 12) : eval (rhoV Q) (kr 0 p r) =
    (match rmC p with | .r0x i => if i = r0C r then eV R i.1.base else 0 | _ => 0) := by
  unfold kr
  rcases rmC_cases hp with ⟨h1, e, e'⟩ | ⟨h1, h2, e, e'⟩ | ⟨h1, h2, e, e'⟩ <;> rw [e] <;> dsimp only
  · by_cases h : p = r
    · subst h
      rw [ite_eq_left (by omega), ite_eq_left rfl, eval_cons, eval_nil, evalW_cons, evalW_nil, base_eq Q h1]; simp
    · rw [ite_eq_right (by omega), ite_eq_right fun h' ↦ h ((r0C_inj h1 hr).mp h'), eval_nil]
  · rw [ite_eq_right (by omega), eval_nil]
  · rw [ite_eq_right (by omega), eval_nil]

lemma kr_y {p r : ℕ} (hp : p < 37) (hr : r < 12) : eval (rhoV Q) (kr 1 p r) =
    (match rmC p with | .r0y i => if i = r0C r then eV R i.1.base else 0 | _ => 0) := by
  unfold kr
  rcases rmC_cases hp with ⟨h1, e, e'⟩ | ⟨h1, h2, e, e'⟩ | ⟨h1, h2, e, e'⟩ <;> rw [e] <;> dsimp only
  · rw [ite_eq_right (by omega), eval_nil]
  · by_cases h : p - 12 = r
    · subst h
      rw [ite_eq_left (by omega), ite_eq_left rfl, eval_cons, eval_nil, evalW_cons, evalW_nil, base_eq Q (by omega)]; simp
    · rw [ite_eq_right (by omega), ite_eq_right fun h' ↦ h ((r0C_inj (by omega) hr).mp h'), eval_nil]
  · rw [ite_eq_right (by omega), eval_nil]

/-- Codes of cells. -/
def Ok : RelCode → Prop
  | .p0 a => a < 2
  | .p1 => True
  | .m a p => a < 3 ∧ p < 37
  | .t a r => a < 2 ∧ r < 12

lemma dec_ok {j : ℕ} (hj : j < 138) : (dec j).Ok := by
  unfold dec; split_ifs
  · assumption
  · trivial
  · exact ⟨by omega, by omega⟩
  · exact ⟨by omega, by omega⟩

lemma xP_eq : rhoV Q 405 = p1V R (xP R) := rfl
lemma yP_eq : rhoV Q 404 = p1V R (yP R) := rfl

lemma fin2 {a : ℕ} (h : a < 2) : ((if a = 0 then 0 else 1 : Fin 2)).1 = a := by interval_cases a <;> rfl
lemma fin3 {a : ℕ} (h : a < 3) : ((if a = 0 then 0 else if a = 1 then 1 else 2 : Fin 3)).1 = a := by interval_cases a <;> rfl

lemma wrap_eq (a : ℕ) (p : Poly) : eval (rhoV Q) (wrap [a] [] p) = rhoV Q a * eval (rhoV Q) p := by
  rw [eval_wrap, evalW_cons, evalW_nil, mul_one, mul_one]

theorem mat_spec : ∀ c d : RelCode, c.Ok → d.Ok → (predRelTotal R Q.W.D Q.W.H).δ c.cell d.cell = eval (rhoV Q) (c.mat d)
  | .p0 a, .p0 b, _, _ => relδ_00 _ _ _ _
  | .p0 a, .p1, ha, _ => by
    refine (relδ_01 _ _ _).trans ?_
    rw [fin2 ha]
    change _ = eval _ [(-1, [if a = 0 then 404 else 405])]
    split_ifs <;> simp [eval_cons, evalW_cons, xP_eq, yP_eq]
  | .p0 a, .m b q, ha, hb => by
    refine (relδ_0m _ _ _ _ _).trans ?_
    rw [fin2 ha, fin3 hb.1]
    change _ = eval _ (if _ then _ else _)
    split_ifs
    · rw [wrap_eq, xP_eq, eH_eq Q hb.2]
    · rw [wrap_eq, yP_eq, eH_eq Q hb.2]
    · rfl
  | .p0 a, .t b r, ha, hb => by
    refine (relδ_0t _ _ _ _ _).trans ?_
    rw [fin2 ha, fin2 hb.1]
    change _ = eval _ (if _ then _ else _)
    have e : eval (rhoV Q) (ent 6 1 (4 + r)) = pVal R (predH1 R Q.W.D Q.W.H) .p1r (r0C r).1 := by
      rw [ent_eq Q (by omega) (by omega) (by have := hb.2; omega), ← r0C_lt hb.2]; rfl
    split_ifs
    · exact e.symm
    · rw [neg_eq, e]
    · rfl
  | .p1, .p0 b, _, _ => relδ_10 _ _ _
  | .p1, .p1, _, _ => relδ_11 _ _
  | .p1, .m b q, _, _ => relδ_1m _ _ _ _
  | .p1, .t b r, _, hb => by
    refine (relδ_1t _ _ _ _).trans ?_
    rw [fin2 hb.1]
    change _ = eval _ (if _ then _ else _)
    split_ifs
    · rw [ent_eq Q (by omega) (by omega) (by have := hb.2; omega), ← r0C_lt hb.2]; rfl
    · rfl
  | .m a p, .p0 b, _, _ => relδ_m0 _ _ _ _ _
  | .m a p, .p1, _, _ => relδ_m1 _ _ _ _
  | .m a p, .m b q, ha, hb => by
    refine (relδ_mm _ _ _ _ _ _).trans ?_
    rw [fin3 ha.1, fin3 hb.1]
    change _ = eval _ (if _ then _ else _)
    split_ifs
    · rw [neg_eq, rm_eq Q ha.2 hb.2]
    · rfl
  | .m a p, .t b r, ha, hb => by
    refine (relδ_mt _ _ _ _ _ _).trans ?_
    rw [fin3 ha.1, fin2 hb.1]
    change _ = eval _ (if _ then _ else _)
    split_ifs
    · exact (kr_y Q ha.2 hb.2).symm
    · exact (kr_x Q ha.2 hb.2).symm
    · rfl
    · rw [neg_eq, kr_y Q ha.2 hb.2]
    · exact (kr_x Q ha.2 hb.2).symm
    · rfl
  | .t a p, .p0 b, _, _ => relδ_t0 _ _ _ _ _
  | .t a p, .p1, _, _ => relδ_t1 _ _ _ _
  | .t a p, .m b q, _, _ => relδ_tm _ _ _ _ _ _
  | .t a p, .t b r, ha, hb => by
    refine (relδ_tt _ _ _ _ _ _).trans ?_
    rw [fin2 ha.1, fin2 hb.1]
    change _ = eval _ (if _ then _ else _)
    split_ifs
    · rw [del_eq Q (by have := ha.2; omega) (by have := hb.2; omega), ← r0C_lt ha.2, ← r0C_lt hb.2]
    · rfl

/-- The numbering of the cells. -/
def equiv : Fin 138 ≃ PredRelIdx := Equiv.ofBijective (fun j ↦ (dec j).cell) (by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨by decide +kernel, by decide +kernel⟩)

lemma deg_all : ∀ j : Fin 138, relSlotDeg (dec j).cell.1.1 + cmpFullDeg (dec j).cell.1.2 = (dec j).deg := by decide +kernel
lemma vtx_all : ∀ j : Fin 138, (dec j).vtx = evL (cmpFullBase (dec j).cell.1.2).val := by decide +kernel

end RelCode

theorem relTest_contr : relTest.Contr (B := vAlg R) (rhoV Q) := by
  obtain ⟨C, h1, h2, h3⟩ := exists_predRelContr R Q.W.D Q.W.H
  refine ⟨C.reind RelCode.equiv, fun i ↦ ?_, fun i ↦ ?_, fun j i ↦ ?_⟩
  · exact (congrFun h1 _).trans (RelCode.deg_all i)
  · refine (congrFun h2 _).trans ?_
    exact ((congrArg (rhoV Q) (RelCode.vtx_all i)).trans (rhoV_e Q _)).symm
  · exact (congrFun (congrFun h3 _) _).trans (RelCode.mat_spec Q _ _ (RelCode.dec_ok j.2) (RelCode.dec_ok i.2))

/-! ### The tests over the union -/

lemma spContr_A {t : TestData} (h : t.Contr (B := vAlg R) (L.rho R true (vAlg R) (p1LocVHom R true))) (h1 : t.ok 128 = true)
    (h0 : (t.ren labV).ok 1393 = true) (h2 : ((t.ren labV).ren id).ok 1393 = true) (h3 : UData.testB ((t.ren labV).ren id) = true) :
    ((t.ren labV).ren id).Contr (spRhoL Q) :=
  UData.contrA (u := SP.u) ((h.ren (rhoV_labV Q) h1).ren (ψ := id) (n := 1393) (fun _ _ ↦ rfl) h0) h2 h3

lemma contr_congr {B : DifferentialGradedAlgebra.{0, 0} R} {t : TestData} {ρ ρ' : ℕ → B.A} {n : ℕ} (h : t.Contr ρ')
    (hρ : ∀ a < n, ρ a = ρ' a) (ht : t.ok n = true) : t.Contr ρ := by
  obtain ⟨C, h1, h2, h3⟩ := h
  simp only [TestData.ok, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at ht
  exact ⟨C, h1, fun i ↦ (h2 i).trans (hρ _ (ht i i.2).1).symm, fun j i ↦ (h3 j i).trans
    (eval_congr hρ _ ((ht j j.2).2 i i.2)).symm⟩

theorem spContr : ∀ t < 4, (spT t).Contr (spRhoL Q) ∧ (spT t).ok 1683 = true := by
  intro t ht
  interval_cases t
  · exact ⟨spContr_A Q (contrL (t := mkTest 5 T5.deg T5.v T5.L) _ (vContr R true (.inl 5))
      (T5.deg_eq R true _ (p1LocVHom R true)) (T5.v_eq R true _ (p1LocVHom R true)) (T5.L_eq R true _ (p1LocVHom R true)))
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel), by decide +kernel⟩
  · exact ⟨spContr_A Q (contrL (t := mkTest 8 T6.deg T6.v T6.L) _ (vContr R true (.inl 6))
      (T6.deg_eq R true _ (p1LocVHom R true)) (T6.v_eq R true _ (p1LocVHom R true)) (T6.L_eq R true _ (p1LocVHom R true)))
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel), by decide +kernel⟩
  · exact ⟨UData.contrA (u := SP.u) ((relTest_contr Q).ren (ψ := id) (n := 1393) (fun _ _ ↦ rfl) (by decide +kernel))
      (by decide +kernel) (by decide +kernel), by decide +kernel⟩
  · exact ⟨UData.contrC (u := SP.u) (t := mkTest 2 T0.deg T0.v T0.L) (contr_congr (contrL (t := mkTest 2 T0.deg T0.v T0.L) _ (uContr (R := R) 0)
      (T0.deg_eq R true _ (p1LocUHom R true)) (T0.v_eq R true _ (p1LocUHom R true)) (T0.L_eq R true _ (p1LocUHom R true)))
        (n := 128) (rhoU_lab (R := R)) (by decide +kernel))
      (by decide +kernel) (by decide +kernel), by decide +kernel⟩

end IntegralARC.ProjectiveLine
