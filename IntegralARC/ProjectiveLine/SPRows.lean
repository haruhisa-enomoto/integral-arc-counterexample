/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.SPOuter
public import IntegralARC.ProjectiveLine.DivisionSPProj
public import IntegralARC.Tables.SPLabOK

/-! # The projections for `S ⊗ P`

The rows of the tables are the projections `spPiRaw`. -/

@[expose] public noncomputable section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift IntegralARC.Kernel IntegralARC.Kernel.TwistCol
  IntegralARC.Kernel.LetterSys IntegralARC.Tables IntegralARC.WordPoly MulOpposite
open scoped BigOperators

/-- The letters of the ladder. -/
abbrev SPLetters {R : Type} [CommRing R] (Q : PredStrict R) (ρ : ℕ → (PointAlg.alg (pS Q)).A) : Prop :=
  Ladder SPL.S SPL.E (spRhoL Q) 1683 ρ 1900

/-- The composite `S ⊗ P`. -/
abbrev spD {R : Type} [CommRing R] (Q : PredStrict R) := spData R Q.W.D Q.W.hom (predRho_vert Q)

/-- The projections of `S ⊗ P`. -/
abbrev spPi {R : Type} [CommRing R] (Q : PredStrict R) := spPiRaw R Q.W.D Q.W.H Q.W.hom (predRho_vert Q) Q.W.spAgree.basic

variable {R : Type} [CommRing R] {Q : PredStrict R} {ρ : ℕ → (PointAlg.alg (pS Q)).A} (L : SPLetters Q ρ)

/-- The functional given by a row of the tables. -/
abbrev spRow (ρ : ℕ → (PointAlg.alg (pS Q)).A) (r : SRow) (g : SPIdx) : (vAlg R).A :=
  OData.rowF (pS Q) (fun (a : SuccIdx) (b : PredIdx) ↦ b.vert = a.base) SPO.o sCell ρ r g

/-- An entry of a letter. -/
abbrev srow (ρ : ℕ → (PointAlg.alg (pS Q)).A) (a : ℕ) (i : PredIdx) : (vAlg R).A := PointAlg.row (pS Q) (ρ a) i

include L

lemma ρV' {a : ℕ} (h : a < 1393) : ρ a = PointAlg.pt (pS Q) (rhoV Q a) :=
  (L.old a (by omega)).trans (UData.rho_A h)

lemma spRow_spec {m : ℤ} {lv v : Fin 8} {r : SRow} (hr : SPO.o.rowOK SP.u SPL.S 1900 m (evL lv) v r = true) (g : SPIdx) :
    spRow ρ r g ∈ (vAlg R).grading (m + (spD Q).deg g) ∧ eV R lv * spRow ρ r g = spRow ρ r g ∧
      spRow ρ r g * (spD Q).f g = spRow ρ r g ∧ (g.vert ≠ v → spRow ρ r g = 0) := by
  obtain ⟨⟨b₀, a⟩, hk⟩ := g
  obtain ⟨b, rfl⟩ := sCell.surjective b₀
  obtain ⟨h1, h2⟩ := OData.rowOK_spec ρ hr b
  obtain ⟨x1, x2, -⟩ := L.good.of_homog h1
  have e : spRow ρ r ⟨(sCell b, a), hk⟩ = PointAlg.row (pS Q) (eval ρ (SRow.ent r b)) a :=
    congrArg (fun c : Fin 29 ↦ PointAlg.row (pS Q) (eval ρ (SRow.ent r c)) a) (sCell.symm_apply_apply b)
  rw [e]
  refine ⟨?_, ?_, PointAlg.row_right _ _ _, fun h ↦ ?_⟩
  · have h := PointAlg.row_mem (pS Q) x1 a
    rw [show SPO.o.dgo b = (sCell b).deg from (degB b).symm, add_assoc] at h
    exact h
  · have hl : ρ (evL lv) = PointAlg.pt (pS Q) (eV R lv) :=
      (ρV' L (evL_lt lv)).trans (congrArg _ (rhoV_e Q lv))
    conv_rhs => rw [← x2, hl, PointAlg.row_pt_mul]
  · rw [h2 fun hv ↦ h ?_, PointAlg.row_zero]
    have h3 : ∀ b : Fin 29, SPO.vt b = (sCell b).vert.val := by decide +kernel
    exact Fin.ext ((h3 b).symm.trans hv)

lemma scell (k : Fin 35) (a : PredIdx) : srow ρ (1648 + k) a = if a = pCell k then eV R (pCell k).base else 0 := by
  rw [srow, show ρ (1648 + k) = PointAlg.cell (pS Q) (pCell k) from
    (L.old _ (by omega)).trans (UData.rho_cell (u := SP.u) k)]
  rfl

lemma scell0 (b : PredIdx) : srow ρ 1648 b = if b = .p0 then eV R 1 else 0 := scell L 0 b
lemma scell1 (b : PredIdx) : srow ρ 1649 b = if b = .p1r then eV R 0 else 0 := scell L 1 b
lemma scell29 (b : PredIdx) : srow ρ 1677 b = if b = .e then eV R 4 else 0 := scell L 29 b
lemma scell30 (b : PredIdx) : srow ρ 1678 b = if b = .h then eV R 5 else 0 := scell L 30 b
lemma scell31 (b : PredIdx) : srow ρ 1679 b = if b = .q0x then eV R 6 else 0 := scell L 31 b
lemma scell32 (b : PredIdx) : srow ρ 1680 b = if b = .q0y then eV R 6 else 0 := scell L 32 b
lemma scell33 (b : PredIdx) : srow ρ 1681 b = if b = .q0r then eV R 7 else 0 := scell L 33 b
lemma scell34 (b : PredIdx) : srow ρ 1682 b = if b = .q1 then eV R 6 else 0 := scell L 34 b

omit L in
lemma spRow_at (r : SRow) (k : Fin 29) (a : PredIdx) (h : a.vert = (sCell k).base) {p : Poly} (hp : SRow.ent r k = p) :
    spRow ρ r ⟨(sCell k, a), h⟩ = PointAlg.row (pS Q) (eval ρ p) a := by
  subst hp
  exact congrArg (fun c : Fin 29 ↦ PointAlg.row (pS Q) (eval ρ (SRow.ent r c)) a) (sCell.symm_apply_apply k)

omit L in
lemma srow_eval_cons (c : ℤ) (w : Word) (p : Poly) (a : PredIdx) : PointAlg.row (pS Q) (eval ρ ((c, w) :: p)) a =
    c • PointAlg.row (pS Q) (evalW ρ w) a + PointAlg.row (pS Q) (eval ρ p) a := rfl

omit L in
lemma srow_eval_nil (a : PredIdx) : PointAlg.row (pS Q) (eval ρ []) a = 0 := rfl

lemma srow_evalW_cons {u : ℕ} (h : u < 1393) (v : ℕ) (w : Word) (a : PredIdx) :
    PointAlg.row (pS Q) (evalW ρ (u :: v :: w)) a = rhoV Q u * PointAlg.row (pS Q) (evalW ρ (v :: w)) a := by
  rw [evalW_cons, ρV' L h, PointAlg.row_pt_mul]

omit L in
lemma srow_evalW_single (u : ℕ) (a : PredIdx) : PointAlg.row (pS Q) (evalW ρ [u]) a = srow ρ u a := by
  rw [evalW_cons, evalW_nil, mul_one]

omit L

lemma spi0_0 : SRow.ent (SPO.π 0) 0 = [(1, [405, 1648])] := by decide +kernel
lemma spi0_1 : SRow.ent (SPO.π 0) 1 = [(1, [404, 1648])] := by decide +kernel
lemma spi0_2 : SRow.ent (SPO.π 0) 2 = [(-1, [1649])] := by decide +kernel
lemma spi1_3 : SRow.ent (SPO.π 1) 3 = [(1, [1648])] := by decide +kernel
lemma spi2_4 : SRow.ent (SPO.π 2) 4 = [(1, [407, 418, 1677])] := by decide +kernel
lemma spi2_5 : SRow.ent (SPO.π 2) 5 = [(1, [407, 419, 1677])] := by decide +kernel
lemma spi2_6 : SRow.ent (SPO.π 2) 6 = [(1, [407, 421, 1677])] := by decide +kernel
lemma spi2_7 : SRow.ent (SPO.π 2) 7 = [(1, [407, 422, 1677])] := by decide +kernel
lemma spi2_8 : SRow.ent (SPO.π 2) 8 = [(1, [407, 439, 1677])] := by decide +kernel
lemma spi2_9 : SRow.ent (SPO.π 2) 9 = [(1, [407, 440, 1677])] := by decide +kernel
lemma spi2_10 : SRow.ent (SPO.π 2) 10 = [(1, [407, 441, 1677])] := by decide +kernel
lemma spi2_11 : SRow.ent (SPO.π 2) 11 = [(1, [489, 1681]), (1, [406, 488, 1680]), (1, [407, 488, 1679]), (-1, [427, 454, 457, 1680]), (1, [428, 454, 458, 1680]), (1, [429, 454, 459, 1680]), (-1, [430, 454, 459, 1679]), (-1, [431, 454, 460, 1680]), (1, [432, 454, 461, 1680]), (1, [433, 454, 462, 1680]), (-1, [434, 454, 462, 1679]), (1, [443, 454, 467, 1680]), (-1, [444, 454, 468, 1680]), (-1, [445, 454, 469, 1680]), (-1, [446, 454, 470, 1680]), (1, [447, 454, 470, 1679])] := by decide +kernel
lemma spi3_12 : SRow.ent (SPO.π 3) 12 = [(1, [418, 1677])] := by decide +kernel
lemma spi3_13 : SRow.ent (SPO.π 3) 13 = [(1, [419, 1677])] := by decide +kernel
lemma spi3_14 : SRow.ent (SPO.π 3) 14 = [(1, [420, 1677])] := by decide +kernel
lemma spi3_15 : SRow.ent (SPO.π 3) 15 = [(1, [421, 1677])] := by decide +kernel
lemma spi3_16 : SRow.ent (SPO.π 3) 16 = [(1, [422, 1677])] := by decide +kernel
lemma spi3_17 : SRow.ent (SPO.π 3) 17 = [(1, [423, 1677])] := by decide +kernel
lemma spi3_18 : SRow.ent (SPO.π 3) 18 = [(1, [439, 1677])] := by decide +kernel
lemma spi3_19 : SRow.ent (SPO.π 3) 19 = [(1, [440, 1677])] := by decide +kernel
lemma spi3_20 : SRow.ent (SPO.π 3) 20 = [(1, [441, 1677])] := by decide +kernel
lemma spi3_21 : SRow.ent (SPO.π 3) 21 = [(1, [442, 1677])] := by decide +kernel
lemma spi3_22 : SRow.ent (SPO.π 3) 22 = [(1, [488, 1682])] := by decide +kernel
lemma spi4_23 : SRow.ent (SPO.π 4) 23 = [(1, [1677])] := by decide +kernel
lemma spi5_24 : SRow.ent (SPO.π 5) 24 = [(1, [1678])] := by decide +kernel
lemma spi6_25 : SRow.ent (SPO.π 6) 25 = [(1, [1682])] := by decide +kernel
lemma spi7_26 : SRow.ent (SPO.π 7) 26 = [(-1, [1681])] := by decide +kernel
lemma spi7_27 : SRow.ent (SPO.π 7) 27 = [] := by decide +kernel
lemma spi7_28 : SRow.ent (SPO.π 7) 28 = [] := by decide +kernel

section Letters

variable (Q)
lemma rV404 : rhoV Q 404 = p1V R (yP R) := rhoV_pos Q 0 (by omega)
lemma rV405 : rhoV Q 405 = p1V R (xP R) := rhoV_pos Q 1 (by omega)
lemma rV406 : rhoV Q 406 = p1V R (yR R) := rhoV_pos Q 2 (by omega)
lemma rV407 : rhoV Q 407 = p1V R (xR R) := rhoV_pos Q 3 (by omega)
lemma rV418 : rhoV Q 418 = p1V R (aa R 0) := rhoV_pos Q 14 (by omega)
lemma rV419 : rhoV Q 419 = p1V R (aa R 1) := rhoV_pos Q 15 (by omega)
lemma rV420 : rhoV Q 420 = p1V R (aa R 2) := rhoV_pos Q 16 (by omega)
lemma rV421 : rhoV Q 421 = p1V R (ab R 0) := rhoV_pos Q 17 (by omega)
lemma rV422 : rhoV Q 422 = p1V R (ab R 1) := rhoV_pos Q 18 (by omega)
lemma rV423 : rhoV Q 423 = p1V R (ab R 2) := rhoV_pos Q 19 (by omega)
lemma rV427 : rhoV Q 427 = p1V R (aaR R 0) := rhoV_pos Q 23 (by omega)
lemma rV428 : rhoV Q 428 = p1V R (aaR R 1) := rhoV_pos Q 24 (by omega)
lemma rV429 : rhoV Q 429 = p1V R (aaR R 2) := rhoV_pos Q 25 (by omega)
lemma rV430 : rhoV Q 430 = p1V R (aaR R 3) := rhoV_pos Q 26 (by omega)
lemma rV431 : rhoV Q 431 = p1V R (abR R 0) := rhoV_pos Q 27 (by omega)
lemma rV432 : rhoV Q 432 = p1V R (abR R 1) := rhoV_pos Q 28 (by omega)
lemma rV433 : rhoV Q 433 = p1V R (abR R 2) := rhoV_pos Q 29 (by omega)
lemma rV434 : rhoV Q 434 = p1V R (abR R 3) := rhoV_pos Q 30 (by omega)
lemma rV439 : rhoV Q 439 = p1V R (ac R 0) := rhoV_pos Q 35 (by omega)
lemma rV440 : rhoV Q 440 = p1V R (ac R 1) := rhoV_pos Q 36 (by omega)
lemma rV441 : rhoV Q 441 = p1V R (ac R 2) := rhoV_pos Q 37 (by omega)
lemma rV442 : rhoV Q 442 = p1V R (ac R 3) := rhoV_pos Q 38 (by omega)
lemma rV443 : rhoV Q 443 = p1V R (acR R 0) := rhoV_pos Q 39 (by omega)
lemma rV444 : rhoV Q 444 = p1V R (acR R 1) := rhoV_pos Q 40 (by omega)
lemma rV445 : rhoV Q 445 = p1V R (acR R 2) := rhoV_pos Q 41 (by omega)
lemma rV446 : rhoV Q 446 = p1V R (acR R 3) := rhoV_pos Q 42 (by omega)
lemma rV447 : rhoV Q 447 = p1V R (acR R 4) := rhoV_pos Q 43 (by omega)
lemma rV454 : rhoV Q 454 = p1V R (at_ R) := rhoV_pos Q 50 (by omega)
lemma rV457 : rhoV Q 457 = p1V R (aq0 R 0) := rhoV_pos Q 52 (by omega)
lemma rV458 : rhoV Q 458 = p1V R (aq0 R 1) := rhoV_pos Q 53 (by omega)
lemma rV459 : rhoV Q 459 = p1V R (aq0 R 2) := rhoV_pos Q 54 (by omega)
lemma rV460 : rhoV Q 460 = p1V R (aq1 R 0) := rhoV_pos Q 55 (by omega)
lemma rV461 : rhoV Q 461 = p1V R (aq1 R 1) := rhoV_pos Q 56 (by omega)
lemma rV462 : rhoV Q 462 = p1V R (aq1 R 2) := rhoV_pos Q 57 (by omega)
lemma rV467 : rhoV Q 467 = p1V R (aV R 0) := rhoV_pos Q 62 (by omega)
lemma rV468 : rhoV Q 468 = p1V R (aV R 1) := rhoV_pos Q 63 (by omega)
lemma rV469 : rhoV Q 469 = p1V R (aV R 2) := rhoV_pos Q 64 (by omega)
lemma rV470 : rhoV Q 470 = p1V R (aV R 3) := rhoV_pos Q 65 (by omega)
lemma rV488 : rhoV Q 488 = p1V R (ar2 R) := rhoV_pos Q 83 (by omega)
lemma rV489 : rhoV Q 489 = p1V R (pA R .rel2S rfl) := rhoV_pos Q 84 (by omega)

end Letters

section Units

variable (R)
lemma vaa (k) : p1V R (aa R k) * eV R 4 = p1V R (aa R k) := (VSpec.ofC0 (c0_aa R k)).right
lemma vab (k) : p1V R (ab R k) * eV R 4 = p1V R (ab R k) := (VSpec.ofC0 (c0_ab R k)).right
lemma vac (k) : p1V R (ac R k) * eV R 4 = p1V R (ac R k) := (VSpec.ofC0 (c0_ac R k)).right
lemma var2 : p1V R (ar2 R) * eV R 6 = p1V R (ar2 R) := (VSpec.ofHS (HasSpec.ofLabel R .rel2 rfl)).right
lemma vrel2S : p1V R (pA R .rel2S rfl) * eV R 7 = p1V R (pA R .rel2S rfl) := (VSpec.ofHS (HasSpec.ofLabel R .rel2S rfl)).right
lemma vaq0 (k) : p1V R (aq0 R k) * eV R 6 = p1V R (aq0 R k) := (VSpec.ofC0 (c0_aq0 R k)).right
lemma vaq1 (k) : p1V R (aq1 R k) * eV R 6 = p1V R (aq1 R k) := (VSpec.ofC0 (c0_aq1 R k)).right
lemma vaV (k) : p1V R (aV R k) * eV R 6 = p1V R (aV R k) := (VSpec.ofC0 (c0_aV R k)).right
lemma vxP : p1V R (xP R) * eV R 1 = p1V R (xP R) := (VSpec.ofC0 (c0_xP R)).right
lemma vyP : p1V R (yP R) * eV R 1 = p1V R (yP R) := (VSpec.ofC0 (c0_yP R)).right

end Units

/-- Evaluate an explicit row at a cell. -/
macro "srow_tac" L:ident : tactic => `(tactic| simp only [srow_eval_cons, srow_eval_nil, srow_evalW_cons $L, srow_evalW_single,
    Nat.reduceLT, scell0 $L, scell1 $L, scell29 $L, scell30 $L, scell31 $L, scell32 $L, scell33 $L, scell34 $L,
    rV404, rV405, rV406, rV407, rV418, rV419, rV420, rV421, rV422, rV423, rV427, rV428, rV429, rV430, rV431, rV432, rV433, rV434, rV439, rV440, rV441, rV442, rV443, rV444, rV445, rV446, rV447, rV454, rV457, rV458, rV459, rV460, rV461, rV462, rV467, rV468, rV469, rV470, rV488, rV489,
    ite_true, ite_false, reduceCtorEq, mul_zero, smul_zero, zero_add, add_zero, vaa, vab, vac, var2, vrel2S, vaq0, vaq1, vaV, vxP, vyP,
    one_zsmul, neg_one_zsmul])

lemma spPi_two (g : SPIdx) (hg : g.vert = 2) : spPi Q 2 g = p1V R (spPi2Raw R (sp2Equiv.symm ⟨g, hg⟩)) :=
  dite_eq_left (α := (vAlg R).A) (c := g.vert = 2) hg

lemma spPi_three (g : SPIdx) (hg : g.vert = 3) : spPi Q 3 g = p1V R (spPi3Raw R g) :=
  dite_eq_left (α := (vAlg R).A) (c := g.vert = 3) hg

include L

lemma spRow_pi3 (g : SPIdx) (hg : g.vert = 3) : spRow ρ (SPO.π 3) g = p1V R (spPi3Raw R g) := by
  obtain ⟨⟨a, b⟩, hab⟩ := g
  cases a <;> try (simp [SPIdx.vert, SuccIdx.vert] at hg; done)
  all_goals cases b <;> try (simp [SuccIdx.base, PredIdx.vert] at hab; done)
  · rename_i k
    fin_cases k
    · refine (spRow_at _ 12 _ _ spi3_12).trans ?_
      srow_tac L
      exact rfl
    · refine (spRow_at _ 13 _ _ spi3_13).trans ?_
      srow_tac L
      exact rfl
    · refine (spRow_at _ 14 _ _ spi3_14).trans ?_
      srow_tac L
      exact rfl
  · rename_i k
    fin_cases k
    · refine (spRow_at _ 15 _ _ spi3_15).trans ?_
      srow_tac L
      exact rfl
    · refine (spRow_at _ 16 _ _ spi3_16).trans ?_
      srow_tac L
      exact rfl
    · refine (spRow_at _ 17 _ _ spi3_17).trans ?_
      srow_tac L
      exact rfl
  · rename_i k
    fin_cases k
    · refine (spRow_at _ 18 _ _ spi3_18).trans ?_
      srow_tac L
      exact rfl
    · refine (spRow_at _ 19 _ _ spi3_19).trans ?_
      srow_tac L
      exact rfl
    · refine (spRow_at _ 20 _ _ spi3_20).trans ?_
      srow_tac L
      exact rfl
    · refine (spRow_at _ 21 _ _ spi3_21).trans ?_
      srow_tac L
      exact rfl
  · refine (spRow_at _ 22 _ _ spi3_22).trans ?_
    srow_tac L
    exact rfl

lemma spRow_pi2 (i : SP2Idx) : spRow ρ (SPO.π 2) (sp2ToSub i).1 = p1V R (spPi2Raw R i) := by
  cases i with
  | a k =>
    fin_cases k
    · refine (spRow_at _ 4 _ _ spi2_4).trans ?_
      srow_tac L
      exact (p1V_mul R _ _).symm
    · refine (spRow_at _ 5 _ _ spi2_5).trans ?_
      srow_tac L
      exact (p1V_mul R _ _).symm
  | b k =>
    fin_cases k
    · refine (spRow_at _ 6 _ _ spi2_6).trans ?_
      srow_tac L
      exact (p1V_mul R _ _).symm
    · refine (spRow_at _ 7 _ _ spi2_7).trans ?_
      srow_tac L
      exact (p1V_mul R _ _).symm
  | c k =>
    fin_cases k
    · refine (spRow_at _ 8 _ _ spi2_8).trans ?_
      srow_tac L
      exact (p1V_mul R _ _).symm
    · refine (spRow_at _ 9 _ _ spi2_9).trans ?_
      srow_tac L
      exact (p1V_mul R _ _).symm
    · refine (spRow_at _ 10 _ _ spi2_10).trans ?_
      srow_tac L
      exact (p1V_mul R _ _).symm
  | qx =>
    refine (spRow_at _ 11 _ _ spi2_11).trans ?_
    srow_tac L
    simp only [spPi2Raw, p1V_add, p1V_sub, p1V_mul, mul_assoc, vaa, vab, vac, var2, vaq0, vaq1, vaV]
    simp only [sub_eq_add_neg]
    try ac_rfl
  | qy =>
    refine (spRow_at _ 11 _ _ spi2_11).trans ?_
    srow_tac L
    simp only [spPi2Raw, p1V_add, p1V_sub, p1V_mul, mul_assoc, vaa, vab, vac, var2, vaq0, vaq1, vaV]
    simp only [sub_eq_add_neg]
    try ac_rfl
  | qr =>
    refine (spRow_at _ 11 _ _ spi2_11).trans ?_
    srow_tac L
    exact rfl

/-- The rows of the tables are the projections. -/
theorem spRow_pi (hπ : ∀ v < 8, SPO.piOK v = true) (v : Fin 8) (g : SPIdx) : spRow ρ (SPO.π v) g = spPi Q v g := by
  by_cases hg : g.vert = v
  swap
  · have h := hπ v v.2
    simp only [SPO.piOK, Bool.and_eq_true] at h
    rw [(spRow_spec L h.1 g).2.2.2 hg]
    exact (spPiRaw_eq_zero_of_ne R _ _ _ _ _ hg).symm
  subst hg
  obtain ⟨⟨a, b⟩, hab⟩ := g
  cases a
  case p0x =>
    cases b <;> try (simp [SuccIdx.base, PredIdx.vert] at hab; done)
    all_goals
      refine (spRow_at _ 0 _ _ spi0_0).trans ?_
      srow_tac L
      change _ = spPi Q 0 _
      simp [spPi, spPiRaw, mkSP]
  case p0y =>
    cases b <;> try (simp [SuccIdx.base, PredIdx.vert] at hab; done)
    all_goals
      refine (spRow_at _ 1 _ _ spi0_1).trans ?_
      srow_tac L
      change _ = spPi Q 0 _
      simp [spPi, spPiRaw, mkSP]
  case p0r =>
    cases b <;> try (simp [SuccIdx.base, PredIdx.vert] at hab; done)
    all_goals
      refine (spRow_at _ 2 _ _ spi0_2).trans ?_
      srow_tac L
      change _ = spPi Q 0 _
      simp [spPi, spPiRaw, mkSP]
  case p1 =>
    cases b <;> try (simp [SuccIdx.base, PredIdx.vert] at hab; done)
    all_goals
      refine (spRow_at _ 3 _ _ spi1_3).trans ?_
      srow_tac L
      change _ = spPi Q 1 _
      simp [spPi, spPiRaw, mkSP]
  case e =>
    cases b <;> try (simp [SuccIdx.base, PredIdx.vert] at hab; done)
    all_goals
      refine (spRow_at _ 23 _ _ spi4_23).trans ?_
      srow_tac L
      change _ = spPi Q 4 _
      simp [spPi, spPiRaw, mkSP]
  case h =>
    cases b <;> try (simp [SuccIdx.base, PredIdx.vert] at hab; done)
    all_goals
      refine (spRow_at _ 24 _ _ spi5_24).trans ?_
      srow_tac L
      change _ = spPi Q 5 _
      simp [spPi, spPiRaw, mkSP]
  case q0 =>
    cases b <;> try (simp [SuccIdx.base, PredIdx.vert] at hab; done)
    all_goals
      refine (spRow_at _ 25 _ _ spi6_25).trans ?_
      srow_tac L
      change _ = spPi Q 6 _
      simp [spPi, spPiRaw, mkSP]
  case q1r =>
    cases b <;> try (simp [SuccIdx.base, PredIdx.vert] at hab; done)
    all_goals
      refine (spRow_at _ 26 _ _ spi7_26).trans ?_
      srow_tac L
      change _ = spPi Q 7 _
      simp [spPi, spPiRaw, mkSP]
  case q1x =>
    cases b <;> try (simp [SuccIdx.base, PredIdx.vert] at hab; done)
    refine (spRow_at _ 27 _ _ spi7_27).trans ?_
    change (0 : (vAlg R).A) = spPi Q 7 _
    simp [spPi, spPiRaw, mkSP]
  case q1y =>
    cases b <;> try (simp [SuccIdx.base, PredIdx.vert] at hab; done)
    refine (spRow_at _ 28 _ _ spi7_28).trans ?_
    change (0 : (vAlg R).A) = spPi Q 7 _
    simp [spPi, spPiRaw, mkSP]
  case r1a | r1b | r1c | r1q => exact (spRow_pi3 L _ rfl).trans (spPi_three _ rfl).symm
  case r0a | r0b | r0c | r0q =>
    all_goals
      refine Eq.trans ?_ (spPi_two _ rfl).symm
      obtain ⟨i, hi⟩ := sp2Equiv.surjective ⟨⟨⟨_, b⟩, hab⟩, rfl⟩
      have e := spRow_pi2 L i
      rw [show sp2ToSub i = sp2Equiv i from rfl, hi] at e
      refine e.trans ?_
      rw [← hi, Equiv.symm_apply_apply]

end IntegralARC.ProjectiveLine
