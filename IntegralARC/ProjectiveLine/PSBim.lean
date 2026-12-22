/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.PSVertex
public import IntegralARC.ProjectiveLine.ProjBridge
public import IntegralARC.ProjectiveLine.PSClimb
public import IntegralARC.Tables.PSLabAll
public import IntegralARC.Tables.PSSplitAll

/-! # The bimodule map from the diagonal to `P ⊗ S` -/

@[expose] public noncomputable section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift IntegralARC.Kernel IntegralARC.Kernel.TwistCol
  IntegralARC.Kernel.LetterSys IntegralARC.Tables IntegralARC.WordPoly MulOpposite IntegralARC.ProjectiveLine.Bridge
open scoped BigOperators

lemma pi0_0 : SRow.ent (PSO.π 0) 0 = [(1, [1651])] := by decide +kernel
lemma pi1_1 : SRow.ent (PSO.π 1) 1 = [(-1, [1650])] := by decide +kernel
lemma pi4_29 : SRow.ent (PSO.π 4) 29 = [(1, [1671])] := by decide +kernel
lemma pi5_30 : SRow.ent (PSO.π 5) 30 = [(1, [1672])] := by decide +kernel
lemma pi6_31 : SRow.ent (PSO.π 6) 31 = [(1, [13, 1673])] := by decide +kernel
lemma pi6_32 : SRow.ent (PSO.π 6) 32 = [(1, [12, 1673])] := by decide +kernel
lemma pi6_33 : SRow.ent (PSO.π 6) 33 = [(-1, [1674])] := by decide +kernel
lemma pi7_34 : SRow.ent (PSO.π 7) 34 = [(1, [1673])] := by decide +kernel
lemma pi1_2 : SRow.ent (PSO.π 1) 2 = [] := by decide +kernel
lemma pi1_3 : SRow.ent (PSO.π 1) 3 = [] := by decide +kernel

/-! ### Labels -/

lemma lab_surj (l : P1Label) : ∃ k < 121, MP.lab k = l := by
  have h : (P1Label.allLabels.all fun l ↦ (List.range 121).any fun k ↦ decide (MP.lab k = l)) = true := by decide +kernel
  simpa using List.all_eq_true.mp h l (P1Label.mem_allLabels l)

/-- The number of a label. -/
def labNo (l : P1Label) : ℕ := (lab_surj l).choose

lemma labNo_lt (l : P1Label) : labNo l < 121 := (lab_surj l).choose_spec.1
lemma lab_labNo (l : P1Label) : MP.lab (labNo l) = l := (lab_surj l).choose_spec.2

lemma lab_inj {k k' : ℕ} (hk : k < 121) (hk' : k' < 121) (h : MP.lab k = MP.lab k') : k = k' := by
  have h1 : ((List.range 121).all fun k ↦ (List.range 121).all fun k' ↦ decide (MP.lab k = MP.lab k' → k = k')) = true := by
    decide +kernel
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at h1
  exact h1 k hk k' hk' h

lemma labB : ((List.range 121).all fun k ↦ decide ((MP.lab k).deg = PSO.o.dgl k ∧ (MP.lab k).src.val = PSO.o.src k ∧
    (MP.lab k).tgt.val = PSO.o.tgt k)) = true := by decide +kernel

lemma lab_rec {k : ℕ} (hk : k < 121) : (MP.lab k).deg = PSO.o.dgl k ∧ (MP.lab k).src.val = PSO.o.src k ∧
    (MP.lab k).tgt.val = PSO.o.tgt k := by
  simpa using List.all_eq_true.mp labB k (List.mem_range.mpr hk)

lemma piOK_all : ∀ v < 8, PSO.piOK v = true := fun v hv ↦ PSO.piOK.all v (Nat.zero_le _) hv
lemma labOK_all : ∀ k < 121, PSO.labOK k = true := fun k hk ↦ PSO.labOK.all k (Nat.zero_le _) hk

variable {R : Type} [CommRing R]

private lemma isAcyclic_of_reindex_u {ι ι' : Type} [Fintype ι] [Fintype ι']
    [DecidableEq ι] [DecidableEq ι'] {T : Data (uAlg R) ι}
    (e : ι' ≃ ι) (h : IsAcyclic (reindex T e)) : IsAcyclic T :=
  isAcyclic_of_congr (fun i ↦ by simp [reindex]) (fun i ↦ by simp [reindex])
    (fun j i ↦ by simp [reindex]) (isAcyclic_reindex e.symm h)

variable {Q : PredStrict R} {ρ : ℕ → (PointAlg.alg (uS R)).A} (L : PSLetters Q ρ)

include L

lemma lcell2 (a : SuccIdx) : lrow ρ 1650 a = if a = .p0r then eU R 1 else 0 := lcell L 2 a
lemma lcell3 (a : SuccIdx) : lrow ρ 1651 a = if a = .p1 then eU R 0 else 0 := lcell L 3 a

variable (hπ : ∀ v < 8, PSO.piOK v = true)

/-- A vertex with one cell. -/
lemma psPiE_unit (v : Fin 8) (g0 : PSIdx) (hg0 : g0.vert = v) (huniq : ∀ g : PSIdx, g.vert = v → g = g0)
    (hdeg : (psData R Q.W.D).deg g0 = 0) (hf : (psData R Q.W.D).f g0 = eU R v) (he : psRow ρ (PSO.π v) g0 = eU R v) :
    IsAcyclic (cone (psPiE L hπ v)) := by
  let e0 : Unit ≃ { g : PSIdx // g.vert = v } :=
    { toFun := fun _ ↦ ⟨g0, hg0⟩
      invFun := fun _ ↦ ()
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨g, hg⟩ ↦ Subtype.ext (huniq g hg).symm }
  refine isAcyclic_of_reindex_u (Equiv.sumCongr (.refl _) e0) (isAcyclic_pair1_u _ 1 ?_ ?_ rfl ?_)
  · change (0 : ℤ) = (psData R Q.W.D).deg g0 - 1 + 1; rw [hdeg]; ring
  · exact hf.symm
  · change psRow ρ (PSO.π v) g0 = (1 : ℤ) • eU R v
    rw [he, one_zsmul]

lemma psPiE0_acyclic : IsAcyclic (cone (psPiE L hπ 0)) := by
  refine psPiE_unit L hπ 0 (mkPS .p0 .p1 rfl) rfl (fun ⟨⟨b, a⟩, hab⟩ hb ↦ by
      cases b <;> try (simp [PSIdx.vert, PredIdx.vert] at hb; done)
      cases a <;> simp [PredIdx.base, SuccIdx.vert] at hab ⊢) rfl rfl ?_
  refine (psRow_at _ 0 _ _ pi0_0).trans ?_
  simp only [row_eval_cons, row_eval_nil, row_evalW_single, lcell3 L, one_zsmul, add_zero, ite_true]

lemma psPiE4_acyclic : IsAcyclic (cone (psPiE L hπ 4)) := by
  refine psPiE_unit L hπ 4 (mkPS .e .e rfl) rfl (fun ⟨⟨b, a⟩, hab⟩ hb ↦ by
      cases b <;> try (simp [PSIdx.vert, PredIdx.vert] at hb; done)
      cases a <;> simp [PredIdx.base, SuccIdx.vert] at hab ⊢) rfl rfl ?_
  refine (psRow_at _ 29 _ _ pi4_29).trans ?_
  simp only [row_eval_cons, row_eval_nil, row_evalW_single, lcell23 L, one_zsmul, add_zero, ite_true]

lemma psPiE5_acyclic : IsAcyclic (cone (psPiE L hπ 5)) := by
  refine psPiE_unit L hπ 5 (mkPS .h .h rfl) rfl (fun ⟨⟨b, a⟩, hab⟩ hb ↦ by
      cases b <;> try (simp [PSIdx.vert, PredIdx.vert] at hb; done)
      cases a <;> simp [PredIdx.base, SuccIdx.vert] at hab ⊢) rfl rfl ?_
  refine (psRow_at _ 30 _ _ pi5_30).trans ?_
  simp only [row_eval_cons, row_eval_nil, row_evalW_single, lcell24 L, one_zsmul, add_zero, ite_true]

lemma psPiE7_acyclic : IsAcyclic (cone (psPiE L hπ 7)) := by
  refine psPiE_unit L hπ 7 (mkPS .q1 .q0 rfl) rfl (fun ⟨⟨b, a⟩, hab⟩ hb ↦ by
      cases b <;> try (simp [PSIdx.vert, PredIdx.vert] at hb; done)
      cases a <;> simp [PredIdx.base, SuccIdx.vert] at hab ⊢) rfl rfl ?_
  refine (psRow_at _ 34 _ _ pi7_34).trans ?_
  simp only [row_eval_cons, row_eval_nil, row_evalW_single, lcell25 L, one_zsmul, add_zero, ite_true]

lemma psRow1_r (a : SuccIdx) (h : a.vert = 0) : psRow ρ (PSO.π 1) (mkPS .p1r a (by exact h)) = if a = .p0r then -eU R 1 else 0 := by
  refine (psRow_at _ 1 _ _ pi1_1).trans ?_
  simp only [row_eval_cons, row_eval_nil, row_evalW_single, lcell2 L, neg_one_zsmul, add_zero]
  split_ifs <;> simp

lemma psRow6_r (a : SuccIdx) (h : a.vert = 7) : psRow ρ (PSO.π 6) (mkPS .q0r a (by exact h)) = if a = .q1r then -eU R 6 else 0 := by
  refine (psRow_at _ 33 _ _ pi6_33).trans ?_
  simp only [row_eval_cons, row_eval_nil, row_evalW_single, lcell26 L, neg_one_zsmul, add_zero]
  split_ifs <;> simp

/-- The cells at the vertex `1` and the target. -/
def e1Cone : (Bool ⊕ Bool) ⊕ (Unit ⊕ Unit) ≃ Unit ⊕ { g : PSIdx // g.vert = 1 } where
  toFun := fun
    | .inl (.inl false) => .inr ⟨mkPS .p1r .p0x rfl, rfl⟩
    | .inl (.inl true) => .inr ⟨mkPS .p1r .p0y rfl, rfl⟩
    | .inl (.inr false) => .inr ⟨mkPS .p1y .p1 rfl, rfl⟩
    | .inl (.inr true) => .inr ⟨mkPS .p1x .p1 rfl, rfl⟩
    | .inr (.inl ()) => .inl ()
    | .inr (.inr ()) => .inr ⟨mkPS .p1r .p0r rfl, rfl⟩
  invFun := fun
    | .inl () => .inr (.inl ())
    | .inr ⟨⟨⟨.p1r, .p0x⟩, _⟩, _⟩ => .inl (.inl false)
    | .inr ⟨⟨⟨.p1r, .p0y⟩, _⟩, _⟩ => .inl (.inl true)
    | .inr ⟨⟨⟨.p1y, .p1⟩, _⟩, _⟩ => .inl (.inr false)
    | .inr ⟨⟨⟨.p1x, .p1⟩, _⟩, _⟩ => .inl (.inr true)
    | .inr ⟨⟨⟨.p1r, .p0r⟩, _⟩, _⟩ => .inr (.inr ())
    | _ => .inr (.inl ())
  left_inv := fun
    | .inl (.inl b) => by cases b <;> rfl
    | .inl (.inr b) => by cases b <;> rfl
    | .inr (.inl ()) => rfl
    | .inr (.inr ()) => rfl
  right_inv := fun
    | .inl () => rfl
    | .inr ⟨⟨⟨b, a⟩, hab⟩, hb⟩ => by
      cases b <;> try (simp [PSIdx.vert, PredIdx.vert] at hb; done)
      all_goals cases a <;> simp [PredIdx.base, SuccIdx.vert] at hab ⊢

lemma psPiE1_acyclic : IsAcyclic (cone (psPiE L hπ 1)) := by
  have hx : psRow ρ (PSO.π 1) (mkPS .p1x .p1 rfl) = 0 := psRow_at _ 2 _ _ pi1_2
  have hy : psRow ρ (PSO.π 1) (mkPS .p1y .p1 rfl) = 0 := psRow_at _ 3 _ _ pi1_3
  refine isAcyclic_of_reindex_u e1Cone (isAcyclic_splitSum_u _ (fun j i hi hj ↦ ?_) ?_ ?_)
  · rcases j with _ | (⟨⟩ | ⟨⟩) <;> rcases i with (b | b) | _
    all_goals simp at hi
    all_goals simp at hj
    all_goals cases b
    all_goals first
      | (change -(psData R Q.W.D).δ _ _ = 0; rw [ps1_delta R Q.W.D _ _ rfl rfl]; simp [mkPS])
      | exact (psRow1_r L _ rfl).trans (ite_eq_right (by decide))
      | exact hx
      | exact hy
  · refine isAcyclic_pairMatch _ (fun | false => 1 | true => -1)
      (fun | false => rfl | true => rfl) (fun | false => rfl | true => rfl)
      (fun a b ↦ by cases a <;> cases b <;> (change -(psData R Q.W.D).δ _ _ = 0; rw [ps1_delta R Q.W.D _ _ rfl rfl]; simp [mkPS]))
      (fun a b ↦ by
        cases a <;> cases b <;>
          (change -(psData R Q.W.D).δ _ _ = _; rw [ps1_delta R Q.W.D _ _ rfl rfl]; simp [mkPS])
        all_goals rfl)
  · refine isAcyclic_pair1_u _ (-1) rfl rfl rfl ?_
    refine (psRow1_r L .p0r rfl).trans ?_
    change -eU R 1 = (-1 : ℤ) • eU R 1; simp

/-- The cells at the vertex `6` and the target. -/
def e6Cone : (Unit ⊕ Unit) ⊕ (Bool ⊕ Bool) ≃ Unit ⊕ { g : PSIdx // g.vert = 6 } where
  toFun := fun
    | .inl (.inl ()) => .inl ()
    | .inl (.inr ()) => .inr ⟨mkPS .q0r .q1r rfl, rfl⟩
    | .inr (.inl false) => .inr ⟨mkPS .q0x .q0 rfl, rfl⟩
    | .inr (.inl true) => .inr ⟨mkPS .q0y .q0 rfl, rfl⟩
    | .inr (.inr false) => .inr ⟨mkPS .q0r .q1y rfl, rfl⟩
    | .inr (.inr true) => .inr ⟨mkPS .q0r .q1x rfl, rfl⟩
  invFun := fun
    | .inl () => .inl (.inl ())
    | .inr ⟨⟨⟨.q0r, .q1r⟩, _⟩, _⟩ => .inl (.inr ())
    | .inr ⟨⟨⟨.q0x, .q0⟩, _⟩, _⟩ => .inr (.inl false)
    | .inr ⟨⟨⟨.q0y, .q0⟩, _⟩, _⟩ => .inr (.inl true)
    | .inr ⟨⟨⟨.q0r, .q1y⟩, _⟩, _⟩ => .inr (.inr false)
    | .inr ⟨⟨⟨.q0r, .q1x⟩, _⟩, _⟩ => .inr (.inr true)
    | _ => .inl (.inl ())
  left_inv := fun
    | .inl (.inl ()) => rfl
    | .inl (.inr ()) => rfl
    | .inr (.inl b) => by cases b <;> rfl
    | .inr (.inr b) => by cases b <;> rfl
  right_inv := fun
    | .inl () => rfl
    | .inr ⟨⟨⟨b, a⟩, hab⟩, hb⟩ => by
      cases b <;> try (simp [PSIdx.vert, PredIdx.vert] at hb; done)
      all_goals cases a <;> simp [PredIdx.base, SuccIdx.vert] at hab ⊢

lemma psPiE6_acyclic : IsAcyclic (cone (psPiE L hπ 6)) := by
  refine isAcyclic_of_reindex_u e6Cone (isAcyclic_splitSum_u _ (fun j i hi hj ↦ ?_) ?_ ?_)
  · rcases j with _ | (b | b) <;> rcases i with (⟨⟩ | ⟨⟩) | _
    all_goals simp at hi
    all_goals simp at hj
    all_goals cases b
    all_goals first
      | (change -(psData R Q.W.D).δ _ _ = 0; rw [ps6_delta R Q.W.D _ _ rfl rfl]; simp [mkPS])
      | rfl
  · refine isAcyclic_pair1_u _ (-1) rfl rfl rfl ?_
    refine (psRow6_r L .q1r rfl).trans ?_
    change -eU R 6 = (-1 : ℤ) • eU R 6; simp
  · refine isAcyclic_pairMatch _ (fun | false => -1 | true => 1)
      (fun | false => rfl | true => rfl) (fun | false => rfl | true => rfl)
      (fun a b ↦ by cases a <;> cases b <;> (change -(psData R Q.W.D).δ _ _ = 0; rw [ps6_delta R Q.W.D _ _ rfl rfl]; simp [mkPS]))
      (fun a b ↦ by
        cases a <;> cases b <;>
          (change -(psData R Q.W.D).δ _ _ = _; rw [ps6_delta R Q.W.D _ _ rfl rfl]; simp [mkPS])
        all_goals rfl)

theorem psPiE_acyclic (v : Fin 8) : IsAcyclic (cone (psPiE L hπ v)) := by
  fin_cases v
  exacts [psPiE0_acyclic L hπ, psPiE1_acyclic L hπ, psPiE2_acyclic L hπ, psPiE3_acyclic L hπ, psPiE4_acyclic L hπ,
    psPiE5_acyclic L hπ, psPiE6_acyclic L hπ, psPiE7_acyclic L hπ]

/-! ### The projection data -/

/-- The action of the P¹ algebra on the composite. -/
abbrev psTot (Q : PredStrict R) : (p1Alg R true).Hom (TwistEnd.dga (psData R Q.W.D)) :=
  (p1CompPSHom R (p1PredData R Q.W.D) PredIdx.base (fun _ ↦ rfl) Q.W.hom).comp (p1LocUHom R true)

omit L in
lemma psTot_idem (Q : PredStrict R) : ∀ k j i, TwistEnd.val (psData R Q.W.D) ((psTot Q).toAlgebraHom (eP1 (withPin := true) R k)) j i =
    if j = i ∧ j.vert = k then (psData R Q.W.D).f j else 0 := fun k j i ↦
  compTwistHom_idem (p1SuccDataU R true) (p1SuccHom R true) (p1PredData R Q.W.D) _ _
    (Q.W.hom.comp (p1LocUHom R true)) PredIdx.vert (fun t ↦ eP1 (withPin := true) R t) (predRho_vert Q) k j i

/-- The sections of the projections. -/
theorem psSecs (v : Fin 8) : ∃ (η : { g : PSIdx // g.vert = v } → (uAlg R).A) (s : (uAlg R).A)
      (hmem : ∀ g, η g ∈ (uAlg R).grading (0 - (psVertSub R Q.W.D v).deg g))
      (hL : ∀ g, (psVertSub R Q.W.D v).f g * η g = η g)
      (hR : ∀ g, η g * eU R v = η g)
      (hd : ∀ g, ∑ i, (psVertSub R Q.W.D v).δ g i * η i + sgn (psVertSub R Q.W.D v) g • (uAlg R).d (η g) = 0),
      s ∈ (uAlg R).grading (-1) ∧ eU R v * s = s ∧ s * eU R v = s ∧
      (∑ g, (psPiE L piOK_all v).φ () g * η g + (uAlg R).d s = eU R v) ∧
      IsAcyclic (cone (mkSecMapU η hmem hL hR hd)) := exists_section_of_acyclic_cone_u (psPiE L piOK_all v) (psPiE_acyclic L piOK_all v)

/-- The section at a vertex, extended by zero. -/
def psEta (v : Fin 8) : (module (psData R Q.W.D)).M :=
  (⟨fun g ↦ if hg : g.vert = v then (psSecs L v).choose ⟨g, hg⟩ else 0, fun g ↦ by
    dsimp only; split_ifs with hg
    · exact (psSecs L v).choose_spec.choose_spec.choose_spec.choose ⟨g, hg⟩
    · exact mul_zero _⟩ : sub (psData R Q.W.D))

lemma psEta_ent (v : Fin 8) (g : PSIdx) :
    ent (psData R Q.W.D) (psEta L v) g = if hg : g.vert = v then (psSecs L v).choose ⟨g, hg⟩ else 0 := rfl

lemma psEta_sub (v : Fin 8) (g : { g : PSIdx // g.vert = v }) :
    ent (psData R Q.W.D) (psEta L v) g.1 = (psSecs L v).choose g := dite_eq_left g.2

/-- The projections, the sections and the homotopies. -/
def psProj : ProjData R where
  S := uAlg R
  φ := p1LocUHom R true
  γ := PSIdx
  T := psData R Q.W.D
  ρ := psTot Q
  vert := PSIdx.vert
  hρ := psTot_idem Q
  π v g := psRow ρ (PSO.π v) g
  π_eq_zero {v g} h := by
    have h1 := piOK_all v v.2
    simp only [PSO.piOK, Bool.and_eq_true] at h1
    exact (psRow_spec L h1.1 g).2.2.2 h
  π_mem v g := by
    have h1 := piOK_all v v.2
    simp only [PSO.piOK, Bool.and_eq_true] at h1
    have h2 := (psRow_spec L h1.1 g).1
    rwa [zero_add] at h2
  π_left v g := by
    have h1 := piOK_all v v.2
    simp only [PSO.piOK, Bool.and_eq_true] at h1
    exact (psRow_spec L h1.1 g).2.1
  π_right v g := by
    have h1 := piOK_all v v.2
    simp only [PSO.piOK, Bool.and_eq_true] at h1
    exact (psRow_spec L h1.1 g).2.2.1
  π_chain v g := by
    have h := piOK_all v v.2
    simp only [PSO.piOK, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
    exact OData.chain_π (hdiag := psHdiag Q) L.good (psEvC Q L.old) (psCellSpec Q L.old) v v v h.1
      (fun b hb ↦ eval_zeroX L.good L.val (h.2 b hb)) g
  η := psEta L
  η_mem v g := by
    change ent (psData R Q.W.D) (psEta L v) g ∈ _
    rw [psEta_ent]; split_ifs with hg
    · exact (psSecs L v).choose_spec.choose_spec.choose ⟨g, hg⟩
    · exact Submodule.zero_mem _
  η_left v g hg := dite_eq_right hg
  η_right v := ent_ext _ (funext fun g ↦ by
    refine (ent_smul (psData R Q.W.D) _ (psEta L v) g).trans ?_
    change ent (psData R Q.W.D) (psEta L v) g * eU R v = _
    rw [psEta_ent]; split_ifs with hg
    · exact (psSecs L v).choose_spec.choose_spec.choose_spec.choose_spec.choose ⟨g, hg⟩
    · exact zero_mul _)
  η_d v := ent_ext _ (funext fun g ↦ by
    rw [ent_d]
    change _ = (0 : (uAlg R).A)
    by_cases hg : g.vert = v
    · have h := (psSecs L v).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose ⟨g, hg⟩
      rw [sum_subtype_of_zero (fun i : PSIdx ↦ i.vert = v) _ fun i hi ↦ by
        rw [show ent (psData R Q.W.D) (psEta L v) i = 0 from dite_eq_right hi, mul_zero]]
      simp only [psEta_sub]
      rw [psEta_sub L v ⟨g, hg⟩]
      exact h
    · rw [show ent (psData R Q.W.D) (psEta L v) g = 0 from dite_eq_right hg, map_zero, smul_zero, add_zero]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hi : i.vert = v
      · rw [ps_δ_eq_zero_of_ne_vert R Q.W.D (fun h ↦ hg (h.trans hi)), zero_mul]
      · rw [show ent (psData R Q.W.D) (psEta L v) i = 0 from dite_eq_right hi, mul_zero])
  h0 v := (psSecs L v).choose_spec.choose
  h0_mem v := (psSecs L v).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1
  h0_left v := (psSecs L v).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.1
  h0_right v := (psSecs L v).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2.1
  π_η v := by
    have h := (psSecs L v).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.1
    refine Eq.trans (congrArg (· + _) ?_) h
    rw [sum_subtype_of_zero (fun i : PSIdx ↦ i.vert = v) _ fun i hi ↦ by
      rw [show ent (psData R Q.W.D) (psEta L v) i = 0 from dite_eq_right hi, mul_zero]]
    exact Finset.sum_congr rfl fun g _ ↦ congrArg (_ * ·) (psEta_sub L v g)

/-! ### The rows of the labels -/

/-- The components of the bimodule map at the arrows. -/
def psAlpha (ρ : ℕ → (PointAlg.alg (uS R)).A) (l : P1Label) (g : PSIdx) : (uAlg R).A := psRow ρ (PSO.F (labNo l)) g

lemma labEqn {k b : ℕ} (hk : k < 121) (hb : b < 35) : eval ρ (PSO.o.eqn PS.u PSL.S k b) = 0 := by
  have h := labOK_all k hk
  simp only [PSO.labOK, PSO.large, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true] at h
  rcases h.2 b hb with ((h1 | h1) | h1) | h1
  · have h2 := Nat.eq_of_beq_eq_true h1
    obtain ⟨rfl, rfl⟩ : k = 112 ∧ b = 30 := by omega
    exact eval_zero_of_pieces (s := 1500) (m := 4) L.good L.val (PSQ.endOK.all 0 (by decide) (by decide)) PSQ.l112.all
      (PSQ.endOK.all 3 (by decide) (by decide))
  · have h2 := Nat.eq_of_beq_eq_true h1
    obtain ⟨rfl, rfl⟩ : k = 113 ∧ b = 30 := by omega
    exact eval_zero_of_pieces (s := 1500) (m := 6) L.good L.val (PSQ.endOK.all 1 (by decide) (by decide)) PSQ.l113.all
      (PSQ.endOK.all 4 (by decide) (by decide))
  · have h2 := Nat.eq_of_beq_eq_true h1
    obtain ⟨rfl, rfl⟩ : k = 115 ∧ b = 30 := by omega
    exact eval_zero_of_pieces (s := 1500) (m := 7) L.good L.val (PSQ.endOK.all 2 (by decide) (by decide)) PSQ.l115.all
      (PSQ.endOK.all 5 (by decide) (by decide))
  · exact eval_zeroX L.good L.val h1

omit L in
lemma psAlpha_lab {k : ℕ} (hk : k < 121) (g : PSIdx) : psAlpha ρ (MP.lab k) g = psRow ρ (PSO.F k) g := by
  unfold psAlpha
  rw [lab_inj (labNo_lt _) hk (lab_labNo _)]

lemma psAlpha_spec (l : P1Label) (g : PSIdx) :
    psAlpha ρ l g ∈ (uAlg R).grading (l.deg - 1 + (psData R Q.W.D).deg g) ∧ eU R l.tgt * psAlpha ρ l g = psAlpha ρ l g ∧
      psAlpha ρ l g * (psData R Q.W.D).f g = psAlpha ρ l g ∧ (g.vert ≠ l.src → psAlpha ρ l g = 0) := by
  have h := labOK_all _ (labNo_lt l)
  simp only [PSO.labOK, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3⟩ := lab_rec (labNo_lt l)
  have h := h.1.1.1
  rw [← h1, ← h2, ← h3, lab_labNo] at h
  exact psRow_spec L h g

lemma psFox : OData.IsFox (OData.tot (psHdiag Q) (predRho Q)) (p1LocUHom R true) (projFox (psProj L) (psAlpha ρ)) where
  zero := projFox_zero (psProj L) _
  add := projFox_add (psProj L) _
  mul ha hb g := projFox_mul (psProj L) _ ha hb g

/-- The equations of the labels. -/
def psBim : ProjBimMap (psProj L) where
  α := psAlpha ρ
  α_mem l g := (psAlpha_spec L l g).1
  α_vert l g h := (psAlpha_spec L l g).2.2.2 h
  α_left l g := (psAlpha_spec L l g).2.1
  α_right l g := (psAlpha_spec L l g).2.2.1
  α_d l g _ := by
    obtain ⟨k, hk, rfl⟩ := lab_surj l
    have h := labOK_all k hk
    simp only [PSO.labOK, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, -⟩ := h
    obtain ⟨r1, r2, r3⟩ := lab_rec hk
    have hp := piOK_all (PSO.o.tgt k) (r3 ▸ (MP.lab k).tgt.2)
    simp only [PSO.piOK, OData.rowOK, Bool.and_eq_true] at hp
    have key := OData.d_label (hdiag := psHdiag Q) L.good (psEvC Q L.old) (psCellSpec Q L.old) (psLabSpec Q L.old) (psFox L)
      (fun k hk g ↦ (projFox_ofLabel (psProj L) _ (fun l g h ↦ (psAlpha_spec L l g).2.2.2 h)
        (fun l g ↦ (psAlpha_spec L l g).2.1) (fun l g ↦ (psAlpha_spec L l g).2.2.1) (MP.lab k) g).trans (psAlpha_lab hk g))
      (k := k) hk h1 hp.1.1 (labE_d hk) h2 h3 g (labEqn L hk (pCell.symm g.1.1).2)
    rw [← r1, ← r2, ← r3] at key
    have e : psAlpha ρ (MP.lab k) = psRow ρ (PSO.F k) := funext (psAlpha_lab hk)
    refine Eq.trans ?_ key
    exact congrArg (fun f : PSIdx → (uAlg R).A ↦ (uAlg R).d (f g) - (((MP.lab k).deg - 1).negOnePow : ℤ) •
      ∑ g' : PSIdx, f g' * (psData R Q.W.D).δ g' g) e

/-! ### The bimodule map -/

omit L in
/-- The first half of the division theorem: the bimodule map to `P ⊗ S`, with acyclic cones at the vertices. -/
theorem exists_psIdBimMap (Q : PredStrict R) : ∃ B : P1IdBimMap (p1LocUHom R true) (psData R Q.W.D) (psTot Q) PSIdx.vert,
    ∀ v, IsAcyclic (B.vertexCone (psTot_idem Q) v) := by
  obtain ⟨ρ, L⟩ := psClimb Q
  obtain ⟨B, hB⟩ := exists_idBimMap_of_proj (psProj L) (fun v ↦ psPiE_acyclic L piOK_all v) (psBim L)
  refine ⟨B, fun v ↦ ?_⟩
  refine isAcyclic_of_congr (T₁ := cone (mkSecMapU _ (psSecs L v).choose_spec.choose_spec.choose
    (psSecs L v).choose_spec.choose_spec.choose_spec.choose (psSecs L v).choose_spec.choose_spec.choose_spec.choose_spec.choose
    (psSecs L v).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose))
    (T₂ := B.vertexCone (psTot_idem Q) v) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun j i ↦ ?_)
    (psSecs L v).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2
  rcases j with g | ⟨⟩ <;> rcases i with g' | ⟨⟩
  · rfl
  · change (psSecs L v).choose g = ent (psData R Q.W.D) (B.ηVert v) g.1
    rw [hB]
    exact (psEta_sub L v g).symm
  · rfl
  · rfl

end IntegralARC.ProjectiveLine
