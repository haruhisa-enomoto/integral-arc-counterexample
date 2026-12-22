/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Kernel.TwistColOps
public import IntegralARC.Lift.RegradeDerived

/-! # Cones of homotopic maps

If two maps of twisted complexes are homotopic and the cone of one is acyclic, then so is the cone
of the other. -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel.TwistCol

open TauCeti DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule DifferentialGradedModule.General
open IntegralARC.Lift IntegralARC.Lift.FiniteDirectedDGA
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false

variable {R : Type} [CommRing R] {A : DifferentialGradedAlgebra.{0, 0} R}

lemma isAcyclic_of_retract {ι ι' : Type} [Fintype ι] [Fintype ι']
    [DecidableEq ι] [DecidableEq ι'] {T : Data A ι} {T' : Data A ι'}
    (hT : IsAcyclic T) (inc : MapData T' T) (proj : MapData T T')
    (hpi : ∀ j l, ∑ m, proj.φ j m * inc.φ m l = if j = l then T'.f j else 0) :
    IsAcyclic T' := by
  refine acyclic_of_exists_d_eq fun m x hx hdx ↦ ?_
  let ix : (module T).M := (map inc).toFun x
  have hix : ix ∈ (module T).grading (m + 1) := (map inc).map_grading (m + 1) x hx
  have hdix : (module T).d ix = 0 := by
    change ((module T).d ∘ₗ (map inc).toFun) x = 0
    rw [← (map inc).map_d, LinearMap.comp_apply, hdx, map_zero]
  obtain ⟨y, hy, hdy⟩ := exists_d_eq_of_acyclic hT m ix hix hdix
  refine ⟨(map proj).toFun y, (map proj).map_grading m y hy, ?_⟩
  have h1 : (module T').d ((map proj).toFun y) = (map proj).toFun ix := by
    change ((module T').d ∘ₗ (map proj).toFun) y = _
    rw [← (map proj).map_d, LinearMap.comp_apply, hdy]
  rw [h1]; refine ent_ext T' (funext fun j ↦ ?_)
  dsimp only [ix]; rw [ent_map]
  simp_rw [ent_map, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hpi]
  rw [Finset.sum_eq_single j (fun l _ hl ↦ by rw [ite_eq_right hl.symm, zero_mul]) (by simp),
    ite_eq_left rfl, f_ent]

/-- Bipartite gauge invariance: if `inc = I + g` and `proj = I - g` with `g * g = 0` intertwine
`T1` and `T2`, and `T1` is acyclic, then `T2` is acyclic. -/
lemma isAcyclic_gauge {ι : Type} [Fintype ι] [DecidableEq ι]
    {T1 T2 : Data A ι} (hT1 : IsAcyclic T1)
    (hdeg : ∀ i, T2.deg i = T1.deg i) (hf : ∀ i, T2.f i = T1.f i)
    (g : ι → ι → A.A)
    (hg_mem : ∀ j i, g j i ∈ A.grading (T1.deg i - T1.deg j))
    (hg_L : ∀ j i, T1.f j * g j i = g j i)
    (hg_R : ∀ j i, g j i * T1.f i = g j i)
    (hg_sq : ∀ j l, ∑ i, g j i * g i l = 0)
    (h1 : ∀ j l, ∑ i, (T2.δ j i - T1.δ j i) * g i l = 0)
    (h2 : ∀ j l, ∑ i, g j i * (T2.δ i l - T1.δ i l) = 0)
    (hchain : ∀ j l, T2.δ j l - T1.δ j l =
      -(∑ i, T1.δ j i * g i l) + (∑ i, g j i * T1.δ i l) - sgn T1 j • A.d (g j l)) :
    IsAcyclic T2 := by
  have hsgn : ∀ j, sgn T2 j = sgn T1 j := fun j ↦ by simp [sgn, hdeg]
  let inc : MapData T2 T1 :=
    { φ := fun j i ↦ (if j = i then T1.f j else 0) - g j i
      mem := fun j i ↦ sub_mem (by split_ifs with h; subst h; rw [hdeg, sub_self]; exact T1.f_mem j; exact Submodule.zero_mem _)
        (by rw [hdeg]; exact hg_mem j i)
      left := fun j i ↦ by
        rw [mul_sub]
        exact congrArg₂ (· - ·) (by split_ifs; exact T1.f_idem j; exact mul_zero _) (hg_L j i)
      right := fun j i ↦ by
        rw [hf, sub_mul]
        exact congrArg₂ (· - ·) (by split_ifs with h; subst h; exact T1.f_idem j; exact zero_mul _) (hg_R j i)
      chain := fun j l ↦ by
        simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib, map_sub, smul_sub]
        have hs1 : ∑ i, T1.δ j i * (if i = l then T1.f i else 0) = T1.δ j l := by
          rw [Finset.sum_eq_single l (fun i _ hi ↦ by rw [ite_eq_right hi, mul_zero]) (by simp), ite_eq_left rfl, T1.δ_right]
        have hs2 : ∑ i, (if j = i then T1.f j else 0) * T2.δ i l = T2.δ j l := by
          rw [Finset.sum_eq_single j (fun i _ hi ↦ by rw [ite_eq_right hi.symm, zero_mul]) (by simp), ite_eq_left rfl, ← hf, T2.δ_left]
        rw [hs1, hs2]
        have hdf : A.d (if j = l then T1.f j else 0) = 0 := by
          split_ifs with hjl; exact T1.f_d j; exact map_zero _
        have hg2 : ∑ i, g j i * T2.δ i l = ∑ i, g j i * T1.δ i l := by
          have := h2 j l; simp_rw [mul_sub, Finset.sum_sub_distrib] at this; exact sub_eq_zero.mp this
        have hc := hchain j l
        rw [hdf, smul_zero, zero_sub, hg2,
          show T2.δ j l = (T2.δ j l - T1.δ j l) + T1.δ j l from (sub_add_cancel _ _).symm, hc]; abel }
  let proj : MapData T1 T2 :=
    { φ := fun j i ↦ (if j = i then T1.f j else 0) + g j i
      mem := fun j i ↦ add_mem (by split_ifs with h; subst h; rw [hdeg, sub_self]; exact T1.f_mem j; exact Submodule.zero_mem _)
        (by rw [hdeg]; exact hg_mem j i)
      left := fun j i ↦ by
        rw [hf, mul_add]
        exact congrArg₂ (· + ·) (by split_ifs; exact T1.f_idem j; exact mul_zero _) (hg_L j i)
      right := fun j i ↦ by
        rw [add_mul]
        exact congrArg₂ (· + ·) (by split_ifs with h; subst h; exact T1.f_idem j; exact zero_mul _) (hg_R j i)
      chain := fun j l ↦ by
        simp_rw [mul_add, add_mul, Finset.sum_add_distrib, map_add, smul_add, hsgn]
        have hs1 : ∑ i, T2.δ j i * (if i = l then T1.f i else 0) = T2.δ j l := by
          rw [Finset.sum_eq_single l (fun i _ hi ↦ by rw [ite_eq_right hi, mul_zero]) (by simp), ite_eq_left rfl, ← hf, T2.δ_right]
        have hs2 : ∑ i, (if j = i then T1.f j else 0) * T1.δ i l = T1.δ j l := by
          rw [Finset.sum_eq_single j (fun i _ hi ↦ by rw [ite_eq_right hi.symm, zero_mul]) (by simp), ite_eq_left rfl, T1.δ_left]
        rw [hs1, hs2]
        have hdf : A.d (if j = l then T1.f j else 0) = 0 := by
          split_ifs with hjl; exact T1.f_d j; exact map_zero _
        have hg1 : ∑ i, T2.δ j i * g i l = ∑ i, T1.δ j i * g i l := by
          have := h1 j l; simp_rw [sub_mul, Finset.sum_sub_distrib] at this; exact sub_eq_zero.mp this
        have hc := hchain j l
        rw [hdf, smul_zero, zero_add, hg1,
          show T2.δ j l = (T2.δ j l - T1.δ j l) + T1.δ j l from (sub_add_cancel _ _).symm, hc]; abel }
  refine isAcyclic_of_retract hT1 inc proj fun j l ↦ ?_
  dsimp only [inc, proj]
  simp_rw [add_mul, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single j (fun i _ hi ↦ by rw [ite_eq_right hi.symm, zero_mul]) (by simp), ite_eq_left rfl,
      Finset.sum_eq_single j (fun i _ hi ↦ by rw [ite_eq_right hi.symm, zero_mul]) (by simp), ite_eq_left rfl,
      Finset.sum_eq_single l (fun i _ hi ↦ by rw [ite_eq_right hi, mul_zero]) (by simp), ite_eq_left rfl,
      hg_L, hg_R, hg_sq, hf]
  split_ifs with hjl
  · subst hjl; rw [T1.f_idem]; abel
  · rw [mul_zero]; abel

variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {T : Data A ι} {T' : Data A ι'}

theorem isAcyclic_cone_of_homotopy (F G : MapData T T') (H : ι' → ι → A.A)
    (hm : ∀ j i, H j i ∈ A.grading (T.deg i - 1 - T'.deg j)) (hL : ∀ j i, T'.f j * H j i = H j i)
    (hR : ∀ j i, H j i * T.f i = H j i)
    (h : ∀ j l, G.φ j l - F.φ j l =
      -(∑ i, T'.δ j i * H i l) - (∑ i, H j i * T.δ i l) - sgn T' j • A.d (H j l))
    (hF : IsAcyclic (cone F)) : IsAcyclic (cone G) := by
  let g : ι' ⊕ ι → ι' ⊕ ι → A.A
    | .inl j, .inr i => H j i
    | _, _ => 0
  refine isAcyclic_gauge hF (fun _ ↦ rfl) (fun _ ↦ rfl) g (fun j i ↦ ?_) (fun j i ↦ ?_) (fun j i ↦ ?_)
    (fun j l ↦ ?_) (fun j l ↦ ?_) (fun j l ↦ ?_) (fun j l ↦ ?_)
  · rcases j with j | j <;> rcases i with i | i
    exacts [Submodule.zero_mem _, hm j i, Submodule.zero_mem _, Submodule.zero_mem _]
  · rcases j with j | j <;> rcases i with i | i
    exacts [mul_zero _, hL j i, mul_zero _, mul_zero _]
  · rcases j with j | j <;> rcases i with i | i
    exacts [zero_mul _, hR j i, zero_mul _, zero_mul _]
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    rcases j with j | j <;> rcases i with i | i <;> rcases l with l | l <;> simp [g]
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    rcases j with j | j <;> rcases i with i | i <;> rcases l with l | l <;> simp [g, cone]
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    rcases j with j | j <;> rcases i with i | i <;> rcases l with l | l <;> simp [g, cone]
  · rcases j with j | j <;> rcases l with l | l
    · simp [g, cone, Fintype.sum_sum_type]
    · refine (h j l).trans ?_
      simp only [g, cone, Fintype.sum_sum_type, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add,
        mul_neg, Finset.sum_neg_distrib]
      rw [sub_eq_add_neg (-(∑ i, T'.δ j i * H i l))]
      rfl
    · simp [g, cone]
    · simp [g, cone, Fintype.sum_sum_type]

/-- Two closed rows on `T` that differ by a homotopy `H` on the cells outside `p`, where `H` lives on `p` and
every cell of `p` is paired with a cell outside `p`, have acyclic cones together. -/
theorem isAcyclic_cone_of_tails {T' : Data A Unit} (h0 : ∀ j i, T'.δ j i = 0) (hdg : T'.deg () = 0)
    (F G : MapData T T') (p : ι → Prop) (H : ι → A.A)
    (hm : ∀ i, H i ∈ A.grading (T.deg i - 1)) (hL : ∀ i, T'.f () * H i = H i) (hR : ∀ i, H i * T.f i = H i)
    (h1 : ∀ l, ¬ p l → G.φ () l - F.φ () l = -∑ i, H i * T.δ i l)
    (h2 : ∀ i, ¬ p i → H i = 0)
    (h4 : ∀ a, p a → ∃ b, ¬ p b ∧ (∃ u, T.δ a b * u = T.f a) ∧ ∀ i, p i → i ≠ a → T.δ i b = 0)
    (hF : IsAcyclic (cone F)) : IsAcyclic (cone G) := by
  have hs : sgn T' () = 1 := by rw [sgn, hdg, Int.negOnePow_zero, Units.val_one]
  have hch : ∀ (K : MapData T T') l, A.d (K.φ () l) = ∑ i, K.φ () i * T.δ i l := fun K l ↦ by
    have h := K.chain () l
    rw [hs, one_zsmul, Finset.sum_eq_zero fun i _ ↦ by rw [h0, zero_mul], zero_add] at h
    exact h
  let E : ι → A.A := fun l ↦ G.φ () l - F.φ () l + ∑ i, H i * T.δ i l + A.d (H l)
  have hHd : ∀ l, A.d (∑ i, H i * T.δ i l) =
      ∑ i, A.d (H i) * T.δ i l + ∑ k, (∑ i, H i * T.δ i k) * T.δ k l := fun l ↦ by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmc := T.mc i l
    rw [DGA.leibniz_left A (hm i)]
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
    congr 1
    have e1 : ((T.deg i - 1).negOnePow : ℤ) = -((T.deg i).negOnePow : ℤ) := by
      rw [show T.deg i - 1 = T.deg i + (-1) by ring, Int.negOnePow_add, Int.negOnePow_neg,
        Int.negOnePow_one, Units.val_mul, Units.val_neg, Units.val_one, mul_neg_one]
    rw [e1, neg_smul, ← mul_smul_comm, eq_neg_of_add_eq_zero_left hmc, mul_neg]
  have hE : ∀ l, A.d (E l) = ∑ i, E i * T.δ i l := fun l ↦ by
    simp only [E, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, map_add, map_sub, hch, hHd,
      show A.d (A.d (H l)) = 0 from LinearMap.congr_fun A.d_comp_d _]
    abel
  have hE0 : ∀ l, ¬ p l → E l = 0 := fun l hl ↦ by
    simp only [E]
    rw [h1 l hl, h2 l hl, map_zero, add_zero, neg_add_cancel]
  have hER : ∀ l, E l * T.f l = E l := fun l ↦ by
    have h5 : A.d (H l) * T.f l = A.d (H l) := by
      have h := DGA.leibniz_left A (hm l) (T.f l)
      rw [hR, T.f_d, mul_zero, smul_zero, add_zero] at h
      exact h.symm
    simp only [E, add_mul, sub_mul, Finset.sum_mul, mul_assoc, T.δ_right, G.right, F.right, h5]
  have hEp : ∀ l, E l = 0 := fun a ↦ by
    by_cases ha : p a
    · obtain ⟨b, hb, ⟨u, hu⟩, hu'⟩ := h4 a ha
      have h6 := hE b
      rw [hE0 b hb, map_zero, Finset.sum_eq_single a (fun i _ hi ↦ by
        by_cases hp : p i
        · rw [hu' i hp hi, mul_zero]
        · rw [hE0 i hp, zero_mul]) (by simp)] at h6
      rw [← hER, ← hu, ← mul_assoc, ← h6, zero_mul]
    · exact hE0 a ha
  refine isAcyclic_cone_of_homotopy F G (fun _ i ↦ H i) (fun _ i ↦ ?_) (fun _ i ↦ hL i) (fun _ i ↦ hR i) (fun _ l ↦ ?_) hF
  · rw [hdg, sub_zero]; exact hm i
  · rw [hs, one_zsmul, Finset.sum_eq_zero fun i _ ↦ by rw [h0, zero_mul], neg_zero, zero_sub]
    have h := hEp l
    simp only [E] at h
    rw [add_assoc] at h
    rw [eq_neg_of_add_eq_zero_left h]; abel

end IntegralARC.Kernel.TwistCol
