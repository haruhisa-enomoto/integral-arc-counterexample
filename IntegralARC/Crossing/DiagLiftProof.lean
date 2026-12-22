/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Crossing.DiagLift
public import IntegralARC.Crossing.DrinDiagQI

/-! # Existence of `P1DiagLift R` (Proposition 4.8, Step 2a)

Over an arbitrary commutative ring `(R : Type) [CommRing R]`, proves
`exists_p1DiagLift : Nonempty (P1DiagLift R)`:

1. **`TwistBim` enveloping-action identities (`TwistBimOps`):**
   Associativity, graded Leibniz rule, functoriality, and `regEquiv` compatibility for
   `TwistBim.envActEntry`, `TwistBim.lmul0`, and `TwistBim.rmul0`.
2. **Inductive lift without the pin (`PinFreeLift`, `exists_p1DiagLiftF`):**
   Specializes `drinQuiverDiag_aug_quasiIso` to `(p1QD R false, p1TestsU R false)` to obtain
   `p1DiagResAugF_quasiIso R`, then inducts on `p1DiagRankF` (`0..4`) to build `(κ₀, h₀)` lifting
   `p1DiagResDataF R` across `TwistBim.map (p1DiagResAugF R)` along `p1SuccRho R false`, fixing
   `.inl 4` at `(.e, .e)`, `.inl 5` at `(.h, .h)`, and `.inr tF`, `.inr gF` at `(.e, .h)` with
   zero homotopy `h₀`.
3. **Pushforward along `p1LocForgetU R` and adjoining the pin (`PushAndPin`, `exists_p1DiagLift`):**
   Pushes `κ₀` forward along `p1LocForgetU R` (using `p1SuccHom_forget`) and sets
   `κ (.inr p1PinIdx) := TwistBim.single ... .e .h (TwistCol.gen _ (.inr p1PinIdx))`. Because
   `d η = g - t` and `κ₀` fixes `4, 5, t, g` strictly as single-entry matrices with zero homotopy,
   no correction term is needed, and `κ` satisfies `P1DiagLift R` strictly.
-/

@[expose] public noncomputable section

namespace IntegralARC.Crossing

open CategoryTheory TauCeti TauCeti.PathAlgebra MulOpposite
open DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule
  DifferentialGraded.Bimodule
open IntegralARC.Lift IntegralARC.Line IntegralARC.Kernel IntegralARC.Kernel.Env
  IntegralARC.ProjectiveLine IntegralARC.PuncturedSquare
open scoped TensorProduct DirectSum GradedTensorProduct BigOperators

set_option backward.isDefEq.respectTransparency false

local instance (priority := high) dlp2AlgModHigh {R : Type 0} [CommRing R]
    (A : DifferentialGradedAlgebra.{0, 0} R) : Module R A.A := A.isAlg.toModule

local instance (priority := high) dlp2ModModHigh {R : Type 0} [CommRing R]
    {A : DifferentialGradedAlgebra.{0, 0} R} (M : DifferentialGradedModule.{0, 0, 0} A) :
    Module R M.M := M.module

local instance (priority := high) dlp2ModRModHigh {R : Type 0} [CommRing R]
    {A : DifferentialGradedAlgebra.{0, 0} R} (M : DifferentialGradedModule.{0, 0, 0} A) :
    Module A.Aᵐᵒᵖ M.M := M.rmodule

/-! ## Section 2: `TwistBim` enveloping-action helpers -/

section TwistBimOps

variable {R : Type} [CommRing R] {U : DifferentialGradedAlgebra.{0, 0} R}
  {α : Type} [Fintype α] [DecidableEq α]
  (data : TwistCol.Data U α) (M : DifferentialGradedModule.{0, 0, 0} (E U))

/-- Homogeneous left matrix multiplication on `TwistBim data M`. -/
private def tbLMul {p m : ℤ} {P : TwistEnd.Mat data}
    (hP : P ∈ (TwistEnd.dga data).grading p) (X : TwistBim data M m) :
    TwistBim data M (p + m) where
  val j l := ∑ i, bimLMul M (m + data.deg l - data.deg i) (TwistEnd.val data P j i) (X.val i l)
  mem j l := Submodule.sum_mem _ fun i _ ↦ by
    have hm := bimLMul_mem M (hP j i) (X.mem i l)
    convert hm using 2; ring
  cut j l := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pt_deg0_smul_eq M (m + data.deg l - data.deg i) (data.f_mem j),
      bimLMul_assoc_deg0_left M _ (data.f_mem j), (P.cut j i).1,
      ← bimLMul_rmul_deg0_right M _ _ (data.f_mem l), X.cut_right]

/-- Homogeneous right matrix multiplication on `TwistBim data M`. -/
private def tbRMul {m q : ℤ} (X : TwistBim data M m)
    {Q : TwistEnd.Mat data} (hQ : Q ∈ (TwistEnd.dga data).grading q) :
    TwistBim data M (m + q) where
  val j l := ∑ i, bimRMul M (X.val j i) (TwistEnd.val data Q i l)
  mem j l := Submodule.sum_mem _ fun i _ ↦ by
    have hm := bimRMul_mem M (X.mem j i) (hQ i l)
    convert hm using 2; ring
  cut j l := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pt_deg0_smul_eq M 0 (data.f_mem j), bimLMul_rmul_deg0_left M 0 (data.f_mem j),
      X.cut_left, bimRMul_assoc, (Q.cut i l).2]

private lemma tbLMul_d {p m : ℤ} {P : TwistEnd.Mat data}
    (hP : P ∈ (TwistEnd.dga data).grading p) (X : TwistBim data M m) (j l : α) :
    (TwistBim.d (tbLMul data M hP X)).val j l =
      (tbLMul data M ((TwistEnd.dga data).d_mem p P hP) X).val j l +
      (p.negOnePow : ℤ) • (tbLMul data M hP (TwistBim.d X)).val j l := by
  let dP' : TwistEnd.Mat data := (TwistEnd.dga data).d P
  have hdP : ∀ j' l', TwistEnd.val data dP' j' l' =
      ∑ i, data.δ j' i * TwistEnd.val data P i l' + TwistCol.sgn data j' • U.d (TwistEnd.val data P j' l') -
        (p.negOnePow : ℤ) • ∑ i, TwistEnd.val data P j' i * data.δ i l' := fun j' l' ↦
    dlp_twistEnd_val_d data hP j' l'
  change (∑ i, bimLMul M (p + m + data.deg l - data.deg i) (data.δ j i)
        (∑ k, bimLMul M (m + data.deg l - data.deg k) (TwistEnd.val data P i k) (X.val k l))) +
      TwistCol.sgn data j • M.d (∑ i, bimLMul M (m + data.deg l - data.deg i) (TwistEnd.val data P j i) (X.val i l)) -
      ((p + m).negOnePow : ℤ) • ∑ i, bimRMul M
        (∑ k, bimLMul M (m + data.deg i - data.deg k) (TwistEnd.val data P j k) (X.val k i)) (data.δ i l) =
    (∑ i, bimLMul M (m + data.deg l - data.deg i) (TwistEnd.val data dP' j i) (X.val i l)) +
    (p.negOnePow : ℤ) • ∑ i, bimLMul M (m + 1 + data.deg l - data.deg i) (TwistEnd.val data P j i)
      (∑ k, bimLMul M (m + data.deg l - data.deg k) (data.δ i k) (X.val k l) +
        TwistCol.sgn data i • M.d (X.val i l) -
        (m.negOnePow : ℤ) • ∑ k, bimRMul M (X.val i k) (data.δ k l))
  simp only [hdP, bimLMul_sum_right, bimLMul_sum_left, dlp_bimLMul_sub_left, bimLMul_add_left,
    bimLMul_zsmul_left, dlp_bimLMul_sub_right, bimLMul_add_right, bimLMul_zsmul_right,
    bimRMul_sum_left, map_sum, Finset.smul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hd_entry : ∀ i : α,
      TwistCol.sgn data j • M.d (bimLMul M (m + data.deg l - data.deg i) (TwistEnd.val data P j i) (X.val i l)) =
      TwistCol.sgn data j • bimLMul M (m + data.deg l - data.deg i) (U.d (TwistEnd.val data P j i)) (X.val i l) +
      ((p.negOnePow : ℤ) * TwistCol.sgn data i) •
        bimLMul M (m + 1 + data.deg l - data.deg i) (TwistEnd.val data P j i) (M.d (X.val i l)) := fun i ↦ by
    rw [bimLMul_d M (hP j i) (X.mem i l), smul_add, smul_smul]
    refine congrArg₂ (· + ·) rfl ?_
    have hdeg : m + data.deg l - data.deg i + 1 = m + 1 + data.deg l - data.deg i := by ring
    rw [hdeg]
    congr 1
    simp only [TwistCol.sgn, ← dlp_negOnePow_add]
    exact dlp_negOnePow_eq ⟨0, by ring⟩
  have haL : ∀ k i : α,
      bimLMul M (p + m + data.deg l - data.deg k) (data.δ j k)
        (bimLMul M (m + data.deg l - data.deg i) (TwistEnd.val data P k i) (X.val i l)) =
      bimLMul M (m + data.deg l - data.deg i) (data.δ j k * TwistEnd.val data P k i) (X.val i l) := fun k i ↦ by
    have h := bimLMul_assoc M (data.δ_mem j k) (hP k i) (X.val i l) (q := m + data.deg l - data.deg i)
    have hdeg : p + data.deg i - data.deg k + (m + data.deg l - data.deg i) =
        p + m + data.deg l - data.deg k := by ring
    rw [hdeg] at h; exact h
  have haM : ∀ i k : α,
      bimLMul M (m + 1 + data.deg l - data.deg i) (TwistEnd.val data P j i)
        (bimLMul M (m + data.deg l - data.deg k) (data.δ i k) (X.val k l)) =
      bimLMul M (m + data.deg l - data.deg k) (TwistEnd.val data P j i * data.δ i k) (X.val k l) := fun i k ↦ by
    have h := bimLMul_assoc M (hP j i) (data.δ_mem i k) (X.val k l) (q := m + data.deg l - data.deg k)
    have hdeg : data.deg k - data.deg i + 1 + (m + data.deg l - data.deg k) =
        m + 1 + data.deg l - data.deg i := by ring
    rw [hdeg] at h; exact h
  have haR : ∀ i k : α,
      bimLMul M (m + 1 + data.deg l - data.deg i) (TwistEnd.val data P j i)
        (bimRMul M (X.val i k) (data.δ k l)) =
      bimRMul M (bimLMul M (m + data.deg k - data.deg i) (TwistEnd.val data P j i) (X.val i k))
        (data.δ k l) := fun i k ↦ by
    have h := bimLMul_rmul M (hP j i) (data.δ_mem k l) (X.val i k) (q := m + data.deg k - data.deg i)
    have hdeg : m + data.deg k - data.deg i + (data.deg l - data.deg k + 1) =
        m + 1 + data.deg l - data.deg i := by ring
    rw [hdeg] at h; exact h
  simp only [hd_entry, haL, haM, haR, Finset.sum_add_distrib, smul_smul, ← dlp_negOnePow_add]
  simp only [Finset.smul_sum, smul_add, smul_sub, smul_smul, ← dlp_negOnePow_add]
  have h1 : ∀ (f : α → α → M.M), ∑ k, ∑ i, f k i = ∑ i, ∑ k, f k i := fun _ ↦ Finset.sum_comm
  rw [h1 (fun k i ↦ bimLMul M (m + data.deg l - data.deg i) (data.δ j k * TwistEnd.val data P k i) (X.val i l))]
  rw [h1 (fun i k ↦ (p.negOnePow : ℤ) • bimLMul M (m + data.deg l - data.deg k) (TwistEnd.val data P j i * data.δ i k) (X.val k l))]
  rw [h1 (fun k i ↦ ((p + m).negOnePow : ℤ) • bimRMul M (bimLMul M (m + data.deg k - data.deg i) (TwistEnd.val data P j i) (X.val i k)) (data.δ k l))]
  abel

private lemma tbRMul_d {m q : ℤ} (X : TwistBim data M m)
    {Q : TwistEnd.Mat data} (hQ : Q ∈ (TwistEnd.dga data).grading q) (j l : α) :
    (TwistBim.d (tbRMul data M X hQ)).val j l =
      (tbRMul data M (TwistBim.d X) hQ).val j l +
      (m.negOnePow : ℤ) • (tbRMul data M X ((TwistEnd.dga data).d_mem q Q hQ)).val j l := by
  let dQ' : TwistEnd.Mat data := (TwistEnd.dga data).d Q
  have hdQ : ∀ j' l', TwistEnd.val data dQ' j' l' =
      ∑ i, data.δ j' i * TwistEnd.val data Q i l' + TwistCol.sgn data j' • U.d (TwistEnd.val data Q j' l') -
        (q.negOnePow : ℤ) • ∑ i, TwistEnd.val data Q j' i * data.δ i l' := fun j' l' ↦
    dlp_twistEnd_val_d data hQ j' l'
  change (∑ i, bimLMul M (m + q + data.deg l - data.deg i) (data.δ j i)
        (∑ k, bimRMul M (X.val i k) (TwistEnd.val data Q k l))) +
      TwistCol.sgn data j • M.d (∑ i, bimRMul M (X.val j i) (TwistEnd.val data Q i l)) -
      ((m + q).negOnePow : ℤ) • ∑ i, bimRMul M
        (∑ k, bimRMul M (X.val j k) (TwistEnd.val data Q k i)) (data.δ i l) =
    (∑ i, bimRMul M (∑ k, bimLMul M (m + data.deg i - data.deg k) (data.δ j k) (X.val k i) +
        TwistCol.sgn data j • M.d (X.val j i) -
        (m.negOnePow : ℤ) • ∑ k, bimRMul M (X.val j k) (data.δ k i)) (TwistEnd.val data Q i l)) +
    (m.negOnePow : ℤ) • ∑ i, bimRMul M (X.val j i) (TwistEnd.val data dQ' i l)
  simp only [hdQ, bimLMul_sum_right, bimRMul_sum_left, bimRMul_sum_right,
    dlp_bimRMul_sub_left, bimRMul_add_left, bimRMul_zsmul_left, dlp_bimRMul_sub_right, bimRMul_add_right,
    bimRMul_zsmul_right, map_sum, Finset.smul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    smul_smul, ← dlp_negOnePow_add, bimRMul_assoc]
  have hd_entry : ∀ i : α,
      TwistCol.sgn data j • M.d (bimRMul M (X.val j i) (TwistEnd.val data Q i l)) =
      TwistCol.sgn data j • bimRMul M (M.d (X.val j i)) (TwistEnd.val data Q i l) +
      (((m + data.deg i).negOnePow : ℤ)) • bimRMul M (X.val j i) (U.d (TwistEnd.val data Q i l)) := fun i ↦ by
    rw [bimRMul_d M (X.mem j i) (hQ i l), smul_add, smul_smul, TwistCol.sgn, ← dlp_negOnePow_add]
    refine congrArg₂ (· + ·) rfl ?_
    congr 1; exact dlp_negOnePow_eq ⟨0, by ring⟩
  have haL : ∀ k i : α,
      bimLMul M (m + q + data.deg l - data.deg k) (data.δ j k)
        (bimRMul M (X.val k i) (TwistEnd.val data Q i l)) =
      bimRMul M (bimLMul M (m + data.deg i - data.deg k) (data.δ j k) (X.val k i))
        (TwistEnd.val data Q i l) := fun k i ↦ by
    have h := bimLMul_rmul M (data.δ_mem j k) (hQ i l) (X.val k i) (q := m + data.deg i - data.deg k)
    have hdeg : m + data.deg i - data.deg k + (q + data.deg l - data.deg i) =
        m + q + data.deg l - data.deg k := by ring
    rw [hdeg] at h; exact h
  simp_rw [hd_entry, haL, Finset.sum_add_distrib]
  have h1 : ∀ (f : α → α → M.M), ∑ k, ∑ i, f k i = ∑ i, ∑ k, f k i := fun _ ↦ Finset.sum_comm
  rw [h1 (fun k i ↦ bimRMul M (bimLMul M (m + data.deg i - data.deg k) (data.δ j k) (X.val k i)) (TwistEnd.val data Q i l))]
  rw [h1 (fun k i ↦ ((m + q).negOnePow : ℤ) • bimRMul M (X.val j i) (TwistEnd.val data Q i k * data.δ k l))]
  rw [h1 (fun k i ↦ (m.negOnePow : ℤ) • bimRMul M (X.val j i) (data.δ i k * TwistEnd.val data Q k l))]
  simp only [TwistCol.sgn, Finset.smul_sum, smul_add, smul_sub, smul_smul, ← dlp_negOnePow_add]
  abel

private lemma tbLMul_assoc {p₁ p₂ m : ℤ} {P₁ P₂ : TwistEnd.Mat data}
    (h₁ : P₁ ∈ (TwistEnd.dga data).grading p₁) (h₂ : P₂ ∈ (TwistEnd.dga data).grading p₂)
    (h₁₂ : P₁ * P₂ ∈ (TwistEnd.dga data).grading (p₁ + p₂))
    (X : TwistBim data M m) (j l : α) :
    (tbLMul data M h₁₂ X).val j l =
      (tbLMul data M h₁ (tbLMul data M h₂ X)).val j l := by
  let P₁' : TwistEnd.Mat data := P₁
  let P₂' : TwistEnd.Mat data := P₂
  change ∑ i, bimLMul M (m + data.deg l - data.deg i)
      (∑ k, TwistEnd.val data P₁' j k * TwistEnd.val data P₂' k i) (X.val i l) =
    ∑ k, bimLMul M (p₂ + m + data.deg l - data.deg k) (TwistEnd.val data P₁' j k)
      (∑ i, bimLMul M (m + data.deg l - data.deg i) (TwistEnd.val data P₂' k i) (X.val i l))
  simp only [bimLMul_sum_left, bimLMul_sum_right]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have h := bimLMul_assoc M (h₁ j k) (h₂ k i) (X.val i l) (q := m + data.deg l - data.deg i)
  have hdeg : p₂ + data.deg i - data.deg k + (m + data.deg l - data.deg i) =
      p₂ + m + data.deg l - data.deg k := by ring
  rw [hdeg] at h; exact h.symm

private lemma tbRMul_assoc {m q₁ q₂ : ℤ} (X : TwistBim data M m)
    {Q₁ Q₂ : TwistEnd.Mat data} (h₁ : Q₁ ∈ (TwistEnd.dga data).grading q₁)
    (h₂ : Q₂ ∈ (TwistEnd.dga data).grading q₂)
    (h₁₂ : Q₁ * Q₂ ∈ (TwistEnd.dga data).grading (q₁ + q₂)) (j l : α) :
    (tbRMul data M X h₁₂).val j l =
      (tbRMul data M (tbRMul data M X h₁) h₂).val j l := by
  let Q₁' : TwistEnd.Mat data := Q₁
  let Q₂' : TwistEnd.Mat data := Q₂
  change ∑ i, bimRMul M (X.val j i) (∑ k, TwistEnd.val data Q₁' i k * TwistEnd.val data Q₂' k l) =
    ∑ k, bimRMul M (∑ i, bimRMul M (X.val j i) (TwistEnd.val data Q₁' i k)) (TwistEnd.val data Q₂' k l)
  simp only [bimRMul_sum_right, bimRMul_sum_left, bimRMul_assoc]
  exact Finset.sum_comm

private lemma tbLMul_rmul {p m q : ℤ} {P Q : (TwistEnd.dga data).A}
    (hP : P ∈ (TwistEnd.dga data).grading p) (X : TwistBim data M m)
    (hQ : Q ∈ (TwistEnd.dga data).grading q) (j l : α) :
    (tbRMul data M (tbLMul data M hP X) hQ).val j l =
      (tbLMul data M hP (tbRMul data M X hQ)).val j l := by
  dsimp only [tbLMul, tbRMul]
  simp_rw [bimRMul_sum_left, bimLMul_sum_right]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have h := (bimLMul_rmul M (hP j a) (hQ b l) (X.val a b) (q := m + data.deg b - data.deg a)).symm
  have hdeg : m + data.deg b - data.deg a + (q + data.deg l - data.deg b) =
      m + q + data.deg l - data.deg a := by ring
  rw [hdeg] at h; exact h

/-- Packaged enveloping action `TwistBim data M m → TwistBim data M (m + d)` for homogeneous `e`. -/
private def tbEnvAct {m d : ℤ} (X : TwistBim data M m) {e : (E (TwistEnd.dga data)).A}
    (he : e ∈ (E (TwistEnd.dga data)).grading d) : TwistBim data M (m + d) where
  val j l := TwistBim.envActEntry data M X j l e
  mem j l := by
    change e ∈ DifferentialGradedAlgebra.tensorProductGrading
      (oppAlgebra (TwistEnd.dga data)) (TwistEnd.dga data) d at he
    refine Submodule.span_induction (p := fun z _ ↦
        TwistBim.envActEntry data M X j l z ∈ M.grading (m + d + data.deg l - data.deg j))
      ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
      (fun z₁ z₂ _ _ h₁ h₂ ↦ by rw [map_add]; exact add_mem h₁ h₂)
      (fun c z _ hz ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hz) he
    rintro _ ⟨p, q, P', Q, hP', hQ, rfl, rfl⟩
    obtain ⟨P, rfl⟩ := (lo (TwistEnd.dga data)).surjective P'
    have hP : P ∈ (TwistEnd.dga data).grading p := by
      have := ((opposite R (TwistEnd.dga data)).mem_grading_iff p (lo _ P)).mp hP'
      rwa [equiv_lo] at this
    change TwistBim.envActEntry data M X j l (pt _ P Q) ∈ _
    rw [TwistBim.envActEntry_pt, Env.tw_of_mem _ m hP]
    refine Submodule.sum_mem _ fun a _ ↦ Submodule.sum_mem _ fun b _ ↦ ?_
    rw [dlp_twistEnd_val_zsmul, bimLMul_zsmul_left, bimRMul_zsmul_left]
    refine zsmul_mem ?_ _
    have hm := bimRMul_mem M (bimLMul_mem M (hP j a) (X.mem a b)) (hQ b l)
    convert hm using 2; ring
  cut j l := by
    clear he
    induction e using Env.induction_pt (TwistEnd.dga data) with
    | h0 => simp [map_zero, smul_zero]
    | hadd e₁ e₂ h₁ h₂ => rw [map_add, smul_add, h₁, h₂]
    | hpt p q P Q hP hQ =>
      rw [TwistBim.envActEntry_pt, Env.tw_of_mem _ m hP, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [pt_deg0_smul_eq M _ (data.f_mem j), bimLMul_rmul_deg0_left M _ (data.f_mem j),
        bimLMul_assoc_deg0_left M _ (data.f_mem j), dlp_twistEnd_val_zsmul,
        mul_smul_comm, (P.cut j a).1, bimRMul_assoc, (Q.cut b l).2]

private lemma tbEnvAct_pt_val {m p q : ℤ} (X : TwistBim data M m)
    {P Q : (TwistEnd.dga data).A} (hP : P ∈ (TwistEnd.dga data).grading p)
    (hQ : Q ∈ (TwistEnd.dga data).grading q) (j l : α) :
    TwistBim.envActEntry data M X j l (pt (TwistEnd.dga data) P Q) =
      ((p * m).negOnePow : ℤ) • (tbRMul data M (tbLMul data M hP X) hQ).val j l := by
  rw [TwistBim.envActEntry_pt, Env.tw_of_mem _ m hP]
  dsimp only [tbRMul, tbLMul]
  simp_rw [dlp_twistEnd_val_zsmul, bimLMul_zsmul_left, bimRMul_zsmul_left, bimRMul_sum_left,
    Finset.smul_sum]
  exact Finset.sum_comm

private lemma tb_envActEntry_zero_aux {m : ℤ} (j l : α) (e : (E (TwistEnd.dga data)).A) :
    TwistBim.envActEntry data M (0 : TwistBim data M m) j l e = 0 := by
  induction e using Env.induction_pt (TwistEnd.dga data) with
  | h0 => exact map_zero _
  | hadd e₁ e₂ h₁ h₂ => rw [map_add, h₁, h₂, add_zero]
  | hpt _ _ _ _ _ _ =>
    rw [TwistBim.envActEntry_pt]
    exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
      change bimRMul M (bimLMul M _ _ 0) _ = 0
      rw [bimLMul_zero_right, bimRMul_zero_left]

private lemma tb_envActEntry_add_aux {m : ℤ} (X Y : TwistBim data M m) (j l : α)
    (e : (E (TwistEnd.dga data)).A) :
    TwistBim.envActEntry data M (X + Y) j l e =
      TwistBim.envActEntry data M X j l e + TwistBim.envActEntry data M Y j l e := by
  induction e using Env.induction_pt (TwistEnd.dga data) with
  | h0 => simp [map_zero]
  | hadd e₁ e₂ h₁ h₂ => simp only [map_add, h₁, h₂]; abel
  | hpt _ _ _ _ _ _ =>
    simp_rw [TwistBim.envActEntry_pt, TwistBim.val_add, bimLMul_add_right, bimRMul_add_left,
      Finset.sum_add_distrib]

private lemma tb_envActEntry_smul_aux {m : ℤ} (c : R) (X : TwistBim data M m) (j l : α)
    (e : (E (TwistEnd.dga data)).A) :
    TwistBim.envActEntry data M (c • X) j l e = c • TwistBim.envActEntry data M X j l e := by
  induction e using Env.induction_pt (TwistEnd.dga data) with
  | h0 => simp [map_zero]
  | hadd e₁ e₂ h₁ h₂ => simp only [map_add, h₁, h₂, smul_add]
  | hpt _ _ _ _ _ _ =>
    simp_rw [TwistBim.envActEntry_pt, TwistBim.val_smul, bimLMul_smul_right, bimRMul_smul_left,
      Finset.smul_sum]

private lemma tbEnvAct_mul {m d₁ d₂ : ℤ} (X : TwistBim data M m)
    {e₁ e₂ : (E (TwistEnd.dga data)).A}
    (h₁ : e₁ ∈ (E (TwistEnd.dga data)).grading d₁)
    (h₂ : e₂ ∈ (E (TwistEnd.dga data)).grading d₂) (j l : α) :
    TwistBim.envActEntry data M (tbEnvAct data M X h₁) j l e₂ =
      TwistBim.envActEntry data M X j l (e₁ * e₂) := by
  change e₁ ∈ DifferentialGradedAlgebra.tensorProductGrading
    (oppAlgebra (TwistEnd.dga data)) (TwistEnd.dga data) d₁ at h₁
  change e₂ ∈ DifferentialGradedAlgebra.tensorProductGrading
    (oppAlgebra (TwistEnd.dga data)) (TwistEnd.dga data) d₂ at h₂

  refine Submodule.span_induction (p := fun z₁ _ ↦
      ∀ (hz₁ : z₁ ∈ (E (TwistEnd.dga data)).grading d₁)
        (hz₂ : e₂ ∈ DifferentialGradedAlgebra.tensorProductGrading
          (oppAlgebra (TwistEnd.dga data)) (TwistEnd.dga data) d₂),
        TwistBim.envActEntry data M (tbEnvAct data M X hz₁) j l e₂ =
          TwistBim.envActEntry data M X j l (z₁ * e₂))
    ?_ (fun _ _ ↦ by
      rw [zero_mul, map_zero]
      have hz : tbEnvAct data M X (Submodule.zero_mem _ : (0 : (E (TwistEnd.dga data)).A) ∈ (E (TwistEnd.dga data)).grading d₁) =
          (0 : TwistBim data M (m + d₁)) :=
        TwistBim.ext fun _ _ ↦ map_zero _
      rw [hz]; exact tb_envActEntry_zero_aux data M j l e₂)
    (fun z₁ z₂ hz₁ hz₂ ih₁ ih₂ _ he₂ ↦ by
      rw [add_mul, map_add]
      have ha : tbEnvAct data M X (add_mem hz₁ hz₂) =
          tbEnvAct data M X hz₁ + tbEnvAct data M X hz₂ :=
        TwistBim.ext fun _ _ ↦ map_add _ _ _
      rw [ha, tb_envActEntry_add_aux, ih₁ hz₁ he₂, ih₂ hz₂ he₂])
    (fun c z₁ hz₁ ih _ he₂ ↦ by
      rw [smul_mul_assoc, map_smul, ← ih hz₁ he₂]
      have hs : tbEnvAct data M X (Submodule.smul_mem _ c hz₁) =
          c • tbEnvAct data M X hz₁ := TwistBim.ext fun _ _ ↦ map_smul _ _ _
      rw [hs, tb_envActEntry_smul_aux]) h₁ h₁ h₂
  rintro _ ⟨p₁, q₁, P₁', Q₁, hP₁', hQ₁, rfl, rfl⟩ h₁' he₂
  obtain ⟨P₁, rfl⟩ := (lo (TwistEnd.dga data)).surjective P₁'
  have hP₁ : P₁ ∈ (TwistEnd.dga data).grading p₁ := by
    have := ((opposite R (TwistEnd.dga data)).mem_grading_iff p₁ (lo _ P₁)).mp hP₁'
    rwa [equiv_lo] at this
  refine Submodule.span_induction (p := fun z₂ _ ↦
      TwistBim.envActEntry data M (tbEnvAct data M X h₁') j l z₂ =
        TwistBim.envActEntry data M X j l (pt _ P₁ Q₁ * z₂))
    ?_ (by rw [mul_zero, map_zero, map_zero])
    (fun z₁ z₂ _ _ ih₁ ih₂ ↦ by rw [mul_add, map_add, map_add, ih₁, ih₂])
    (fun c z₂ _ ih ↦ by rw [mul_smul_comm, map_smul, map_smul, ih]) he₂
  rintro _ ⟨p₂, q₂, P₂', Q₂, hP₂', hQ₂, rfl, rfl⟩
  obtain ⟨P₂, rfl⟩ := (lo (TwistEnd.dga data)).surjective P₂'
  have hP₂ : P₂ ∈ (TwistEnd.dga data).grading p₂ := by
    have := ((opposite R (TwistEnd.dga data)).mem_grading_iff p₂ (lo _ P₂)).mp hP₂'
    rwa [equiv_lo] at this
  change TwistBim.envActEntry data M (tbEnvAct data M X h₁') j l (pt _ P₂ Q₂) =
    TwistBim.envActEntry data M X j l (pt _ P₁ Q₁ * pt _ P₂ Q₂)
  rw [pt_mul _ hP₁ hQ₁ hP₂ hQ₂, Units.smul_def, map_zsmul,
    tbEnvAct_pt_val data M (tbEnvAct data M X h₁') hP₂ hQ₂,
    tbEnvAct_pt_val data M X (SetLike.mul_mem_graded hP₂ hP₁) (SetLike.mul_mem_graded hQ₁ hQ₂)]
  have hX₁ : tbEnvAct data M X h₁' =
      ((p₁ * m).negOnePow : ℤ) • TwistBim.castDeg (by ring) (tbRMul data M (tbLMul data M hP₁ X) hQ₁) :=
    TwistBim.ext fun a b ↦ tbEnvAct_pt_val data M X hP₁ hQ₁ a b
  have hP₂₁ : P₂ * P₁ ∈ (TwistEnd.dga data).grading (p₂ + p₁) := SetLike.mul_mem_graded hP₂ hP₁
  have hQ₁₂ : Q₁ * Q₂ ∈ (TwistEnd.dga data).grading (q₁ + q₂) := SetLike.mul_mem_graded hQ₁ hQ₂
  have hstep : (tbRMul data M (tbLMul data M hP₂ (tbEnvAct data M X h₁')) hQ₂).val j l =
      ((p₁ * m).negOnePow : ℤ) •
        (tbRMul data M (tbLMul data M hP₂₁ X) hQ₁₂).val j l := by
    have hv : ∀ a b, (tbEnvAct data M X h₁').val a b =
        ((p₁ * m).negOnePow : ℤ) • (tbRMul data M (tbLMul data M hP₁ X) hQ₁).val a b :=
      fun a b ↦ tbEnvAct_pt_val data M X hP₁ hQ₁ a b
    have hrw : (tbRMul data M (tbLMul data M hP₂ (tbEnvAct data M X h₁')) hQ₂).val j l =
        ∑ b, bimRMul M (∑ a, bimLMul M (m + (p₁ + q₁) + data.deg b - data.deg a) (TwistEnd.val data (P₂ : TwistEnd.Mat data) j a)
          (((p₁ * m).negOnePow : ℤ) • (tbRMul data M (tbLMul data M hP₁ X) hQ₁).val a b)) (TwistEnd.val data (Q₂ : TwistEnd.Mat data) b l) :=
      Finset.sum_congr rfl fun b _ ↦ congrArg (bimRMul M · _)
        (Finset.sum_congr rfl fun a _ ↦ congrArg (bimLMul M _ _) (hv a b))
    rw [hrw]
    simp only [bimLMul_zsmul_right, bimRMul_zsmul_left, bimRMul_sum_left, ← Finset.smul_sum]
    congr 1
    have hmid : (∑ x, ∑ i, bimRMul M (bimLMul M (m + (p₁ + q₁) + data.deg x - data.deg i)
          (TwistEnd.val data (P₂ : TwistEnd.Mat data) j i)
          ((tbRMul data M (tbLMul data M hP₁ X) hQ₁).val i x))
        (TwistEnd.val data (Q₂ : TwistEnd.Mat data) x l)) =
        (tbRMul data M (tbLMul data M hP₂ (tbRMul data M (tbLMul data M hP₁ X) hQ₁)) hQ₂).val j l := by
      simp_rw [tbRMul, tbLMul, bimRMul_sum_left]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
      have hdeg : m + (p₁ + q₁) + data.deg b - data.deg a =
          p₁ + m + q₁ + data.deg b - data.deg a := by ring
      rw [hdeg]
    rw [hmid]
    have hsw : (tbRMul data M (tbLMul data M hP₂ (tbRMul data M (tbLMul data M hP₁ X) hQ₁)) hQ₂).val j l =
        (tbRMul data M (tbRMul data M (tbLMul data M hP₂ (tbLMul data M hP₁ X)) hQ₁) hQ₂).val j l := by
      dsimp only [tbRMul]
      exact Finset.sum_congr rfl fun b _ ↦ congrArg (bimRMul M · _) (tbLMul_rmul data M hP₂ _ hQ₁ j b).symm
    rw [hsw, ← tbRMul_assoc data M (tbLMul data M hP₂ (tbLMul data M hP₁ X)) hQ₁ hQ₂ hQ₁₂]
    dsimp only [tbRMul]
    refine Finset.sum_congr rfl fun b _ ↦ congrArg (bimRMul M · _) ?_
    exact (tbLMul_assoc data M hP₂ hP₁ hP₂₁ X j b).symm
  rw [hstep, smul_smul, smul_smul, ← dlp_negOnePow_add, ← dlp_negOnePow_add]
  congr 1; exact dlp_negOnePow_eq ⟨0, by ring⟩

private lemma tbEnvAct_d_pt {m p q : ℤ} (X : TwistBim data M m)
    {P Q : TwistEnd.Mat data} (hP : P ∈ (TwistEnd.dga data).grading p)
    (hQ : Q ∈ (TwistEnd.dga data).grading q)
    (he' : pt (TwistEnd.dga data) P Q ∈ (E (TwistEnd.dga data)).grading (p + q)) (j l : α) :
    (TwistBim.d (tbEnvAct data M X he')).val j l =
      TwistBim.envActEntry data M (TwistBim.d X) j l (pt (TwistEnd.dga data) P Q) +
      (m.negOnePow : ℤ) • TwistBim.envActEntry data M X j l
        ((E (TwistEnd.dga data)).d (pt (TwistEnd.dga data) P Q)) := by
  have hcast : ∀ {a b : ℤ} (h : a = b) (Y : TwistBim data M a),
      (TwistBim.d (TwistBim.castDeg h Y)).val j l = (TwistBim.d Y).val j l := by
    rintro a _ rfl Y; rfl
  have heq : tbEnvAct data M X he' =
      ((p * m).negOnePow : ℤ) • TwistBim.castDeg (by ring)
        (tbRMul data M (tbLMul data M hP X) hQ) :=
    TwistBim.ext fun a b ↦ tbEnvAct_pt_val data M X hP hQ a b
  rw [heq, show TwistBim.d (((p * m).negOnePow : ℤ) • _) =
      ((p * m).negOnePow : ℤ) • TwistBim.d _ from map_zsmul (TwistBim.dLin (data := data) (M := M) (m + (p + q))) _ _,
    TwistBim.val_zsmul, hcast, tbRMul_d data M (tbLMul data M hP X) hQ]
  change ((p * m).negOnePow : ℤ) •
      (∑ i, bimRMul M ((TwistBim.d (tbLMul data M hP X)).val j i) (TwistEnd.val data Q i l) +
        ((p + m).negOnePow : ℤ) • (tbRMul data M (tbLMul data M hP X)
          ((TwistEnd.dga data).d_mem q Q hQ)).val j l) = _
  rw [Finset.sum_congr rfl fun i _ ↦ congrArg (bimRMul M · _) (tbLMul_d data M hP X j i),
    pt_d (TwistEnd.dga data) hP Q, map_add, map_zsmul,
    tbEnvAct_pt_val data M (TwistBim.d X) hP hQ,
    tbEnvAct_pt_val data M X ((TwistEnd.dga data).d_mem p P hP) hQ,
    tbEnvAct_pt_val data M X hP ((TwistEnd.dga data).d_mem q Q hQ)]
  simp only [tbRMul, bimRMul_add_left, bimRMul_zsmul_left, Finset.sum_add_distrib, ← Finset.smul_sum,
    smul_add, smul_smul, ← dlp_negOnePow_add]
  have hs1 : ((p * m + p).negOnePow : ℤ) = ((p * (m + 1)).negOnePow : ℤ) :=
    dlp_negOnePow_eq ⟨0, by ring⟩
  have hs2 : ((m + (p + 1) * m).negOnePow : ℤ) = ((p * m).negOnePow : ℤ) :=
    dlp_negOnePow_eq ⟨m, by ring⟩
  have hs3 : ((m + (p + p * m)).negOnePow : ℤ) = ((p * m + (p + m)).negOnePow : ℤ) :=
    dlp_negOnePow_eq ⟨0, by ring⟩
  rw [hs1, hs2, hs3]; abel

private lemma tbEnvAct_d {m d : ℤ} (X : TwistBim data M m)
    {e : (E (TwistEnd.dga data)).A} (he : e ∈ (E (TwistEnd.dga data)).grading d) (j l : α) :
    (TwistBim.d (tbEnvAct data M X he)).val j l =
      TwistBim.envActEntry data M (TwistBim.d X) j l e +
      (m.negOnePow : ℤ) • TwistBim.envActEntry data M X j l ((E (TwistEnd.dga data)).d e) := by
  change e ∈ DifferentialGradedAlgebra.tensorProductGrading
    (oppAlgebra (TwistEnd.dga data)) (TwistEnd.dga data) d at he
  refine Submodule.span_induction (p := fun z _ ↦
      ∀ (hz : z ∈ (E (TwistEnd.dga data)).grading d),
        (TwistBim.d (tbEnvAct data M X hz)).val j l =
          TwistBim.envActEntry data M (TwistBim.d X) j l z +
          (m.negOnePow : ℤ) • TwistBim.envActEntry data M X j l ((E (TwistEnd.dga data)).d z))
    ?_ (fun _ ↦ by
      have hz : tbEnvAct data M X (Submodule.zero_mem _ : (0 : (E (TwistEnd.dga data)).A) ∈ (E (TwistEnd.dga data)).grading d) =
          (0 : TwistBim data M (m + d)) := TwistBim.ext fun _ _ ↦ map_zero _
      rw [hz, show TwistBim.d (0 : TwistBim data M (m + d)) = 0 from
          map_zero (TwistBim.dLin (data := data) (M := M) (m + d)),
        map_zero, map_zero, map_zero, smul_zero, add_zero]; rfl)
    (fun z₁ z₂ hz₁ hz₂ ih₁ ih₂ _ ↦ by
      have ha : tbEnvAct data M X (add_mem hz₁ hz₂) =
          tbEnvAct data M X hz₁ + tbEnvAct data M X hz₂ := TwistBim.ext fun _ _ ↦ map_add _ _ _
      rw [ha, show TwistBim.d (tbEnvAct data M X hz₁ + tbEnvAct data M X hz₂) =
          TwistBim.d (tbEnvAct data M X hz₁) + TwistBim.d (tbEnvAct data M X hz₂) from
        map_add (TwistBim.dLin (data := data) (M := M) (m + d)) _ _, TwistBim.val_add, ih₁ hz₁, ih₂ hz₂,
        map_add, map_add, map_add, smul_add]; abel)
    (fun c z hz ih _ ↦ by
      have hs : tbEnvAct data M X (Submodule.smul_mem _ c hz) = c • tbEnvAct data M X hz :=
        TwistBim.ext fun _ _ ↦ map_smul _ _ _
      rw [hs, show TwistBim.d (c • tbEnvAct data M X hz) = c • TwistBim.d (tbEnvAct data M X hz) from
        map_smul (TwistBim.dLin (data := data) (M := M) (m + d)) _ _, TwistBim.val_smul, ih hz,
        map_smul, map_smul, map_smul, smul_add, smul_comm c (m.negOnePow : ℤ)]) he he
  rintro _ ⟨p, q, P', Q, hP', hQ, rfl, rfl⟩ he'
  obtain ⟨P, rfl⟩ := (lo (TwistEnd.dga data)).surjective P'
  have hP : P ∈ (TwistEnd.dga data).grading p := by
    have := ((opposite R (TwistEnd.dga data)).mem_grading_iff p (lo _ P)).mp hP'
    rwa [equiv_lo] at this
  exact tbEnvAct_d_pt data M X hP hQ he' j l

private lemma tbEnvAct_map {N : DifferentialGradedModule.{0, 0, 0} (E U)} (g : M ⟶ N)
    {m : ℤ} (X : TwistBim data M m) (j l : α) (e : (E (TwistEnd.dga data)).A) :
    TwistBim.envActEntry data N (TwistBim.map g X) j l e =
      g.toFun (TwistBim.envActEntry data M X j l e) := by
  induction e using Env.induction_pt (TwistEnd.dga data) with
  | h0 => simp [map_zero]
  | hadd e₁ e₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | hpt _ _ P Q _ _ =>
    simp_rw [TwistBim.envActEntry_pt, map_sum, bimRMul_map, bimLMul_map]; rfl

lemma tbEnvAct_regEquiv_symm_pt {m p q : ℤ}
    (R₀ : (TwistEnd.dga data).grading m) {P Q : (TwistEnd.dga data).A}
    (hP : P ∈ (TwistEnd.dga data).grading p) (hQ : Q ∈ (TwistEnd.dga data).grading q) (j l : α) :
    regToTensorEquiv U (TwistBim.envActEntry data (regΔ U) ((TwistBim.regEquiv data m).symm R₀)
        j l (pt (TwistEnd.dga data) P Q)) =
      ((p * m).negOnePow : ℤ) • TwistEnd.val data (P * R₀.1 * Q) j l := by
  rw [tbEnvAct_pt_val data (regΔ U) _ hP hQ, map_zsmul]
  congr 1
  dsimp only [tbRMul, tbLMul]
  simp_rw [map_sum, dlp_twistEnd_val_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [show ∑ a, bimLMul (regΔ U) (m + data.deg b - data.deg a) (TwistEnd.val data P j a)
      (((TwistBim.regEquiv data m).symm R₀).val a b) =
      (regToTensorEquiv U).symm (∑ a, TwistEnd.val data P j a * TwistEnd.val data R₀.1 a b) by
    apply (regToTensorEquiv U).injective
    rw [LinearEquiv.apply_symm_apply, map_sum]
    exact Finset.sum_congr rfl fun a _ ↦
      dlp_regToTensor_left_smul_pt (hP j a) (R₀.2 a b),
    dlp_regToTensor_right_smul_pt, Finset.sum_mul]

private lemma tb_lmul0_rmul0_eq_envAct {m : ℤ} (X : TwistBim data M m)
    {P Q : (TwistEnd.dga data).A} (hP : P ∈ (TwistEnd.dga data).grading 0)
    (hQ : Q ∈ (TwistEnd.dga data).grading 0) (j l : α) :
    (TwistBim.lmul0 data M hP (TwistBim.rmul0 data M X hQ)).val j l =
      TwistBim.envActEntry data M X j l (pt (TwistEnd.dga data) P Q) := by
  rw [tbEnvAct_pt_val data M X hP hQ, zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul,
    tbLMul_rmul data M hP X hQ]
  dsimp only [TwistBim.lmul0, TwistBim.rmul0, tbLMul, tbRMul]
  simp only [add_zero]

private lemma tb_lmul0_d {m : ℤ} (X : TwistBim data M m)
    {P : (TwistEnd.dga data).A} (hP : P ∈ (TwistEnd.dga data).grading 0)
    (hdP : (TwistEnd.dga data).d P = 0) :
    TwistBim.d (TwistBim.lmul0 data M hP X) = TwistBim.lmul0 data M hP (TwistBim.d X) := by
  refine TwistBim.ext fun j l ↦ ?_
  have h := tbLMul_d data M hP X j l
  have hz : (tbLMul data M ((TwistEnd.dga data).d_mem 0 P hP) X).val j l = 0 := by
    dsimp only [tbLMul]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [show TwistEnd.val data ((TwistEnd.dga data).d P) j i = 0 from by rw [hdP]; rfl,
        bimLMul_zero_left]
  rw [hz, show (0 : M.M) + _ = _ from zero_add _, Int.negOnePow_zero, Units.val_one, one_zsmul] at h
  have hc : (TwistBim.d (tbLMul data M hP X)).val j l =
      (TwistBim.d (TwistBim.lmul0 data M hP X)).val j l := by
    dsimp only [TwistBim.d, tbLMul, TwistBim.lmul0]
    simp only [zero_add]
  have hc2 : (tbLMul data M hP (TwistBim.d X)).val j l =
      (TwistBim.lmul0 data M hP (TwistBim.d X)).val j l := rfl
  rw [← hc, ← hc2, h]

private lemma tb_rmul0_d {m : ℤ} (X : TwistBim data M m)
    {Q : (TwistEnd.dga data).A} (hQ : Q ∈ (TwistEnd.dga data).grading 0)
    (hdQ : (TwistEnd.dga data).d Q = 0) :
    TwistBim.d (TwistBim.rmul0 data M X hQ) = TwistBim.rmul0 data M (TwistBim.d X) hQ := by
  refine TwistBim.ext fun j l ↦ ?_
  have h := tbRMul_d data M X hQ j l
  have hz : (tbRMul data M X ((TwistEnd.dga data).d_mem 0 Q hQ)).val j l = 0 := by
    dsimp only [tbRMul]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [show TwistEnd.val data ((TwistEnd.dga data).d Q) i l = 0 from by rw [hdQ]; rfl,
        bimRMul_zero_right]
  rw [hz, smul_zero, show _ + (0 : M.M) = _ from add_zero _] at h
  have hc : (TwistBim.d (tbRMul data M X hQ)).val j l =
      (TwistBim.d (TwistBim.rmul0 data M X hQ)).val j l := by
    dsimp only [TwistBim.d, tbRMul, TwistBim.rmul0]
    simp only [add_zero]
  rw [← hc, h]; rfl

private lemma tb_lmul0_idem {m : ℤ} (X : TwistBim data M m)
    {P : (TwistEnd.dga data).A} (hP : P ∈ (TwistEnd.dga data).grading 0) (hid : P * P = P) :
    TwistBim.lmul0 data M hP (TwistBim.lmul0 data M hP X) = TwistBim.lmul0 data M hP X := by
  refine TwistBim.ext fun j l ↦ ?_
  have h := (tbLMul_assoc data M hP hP (by simpa [add_zero] using SetLike.mul_mem_graded hP hP) X j l).symm
  dsimp only [tbLMul, TwistBim.lmul0] at h ⊢
  simp only [zero_add] at h
  rw [h, hid]

private lemma tb_rmul0_idem {m : ℤ} (X : TwistBim data M m)
    {Q : (TwistEnd.dga data).A} (hQ : Q ∈ (TwistEnd.dga data).grading 0) (hid : Q * Q = Q) :
    TwistBim.rmul0 data M (TwistBim.rmul0 data M X hQ) hQ = TwistBim.rmul0 data M X hQ := by
  refine TwistBim.ext fun j l ↦ ?_
  have h := (tbRMul_assoc data M X hQ hQ (by simpa [add_zero] using SetLike.mul_mem_graded hQ hQ) j l).symm
  dsimp only [tbRMul, TwistBim.rmul0] at h ⊢
  rw [h, hid]

private lemma tb_lmul0_rmul0_comm {m : ℤ} (X : TwistBim data M m)
    {P Q : (TwistEnd.dga data).A} (hP : P ∈ (TwistEnd.dga data).grading 0)
    (hQ : Q ∈ (TwistEnd.dga data).grading 0) :
    TwistBim.rmul0 data M (TwistBim.lmul0 data M hP X) hQ =
      TwistBim.lmul0 data M hP (TwistBim.rmul0 data M X hQ) := by
  refine TwistBim.ext fun j l ↦ ?_
  have h := tbLMul_rmul data M hP X hQ j l
  dsimp only [tbLMul, tbRMul, TwistBim.lmul0, TwistBim.rmul0] at h ⊢
  simp only [add_zero] at h
  exact h

private lemma tb_lmul0_map {N : DifferentialGradedModule.{0, 0, 0} (E U)} (g : M ⟶ N)
    {m : ℤ} (X : TwistBim data M m) {P : (TwistEnd.dga data).A}
    (hP : P ∈ (TwistEnd.dga data).grading 0) :
    TwistBim.map g (TwistBim.lmul0 data M hP X) = TwistBim.lmul0 data N hP (TwistBim.map g X) :=
  TwistBim.ext fun j l ↦ by
    dsimp only [TwistBim.map, TwistBim.lmul0]; simp_rw [map_sum, bimLMul_map]

private lemma tb_rmul0_map {N : DifferentialGradedModule.{0, 0, 0} (E U)} (g : M ⟶ N)
    {m : ℤ} (X : TwistBim data M m) {Q : (TwistEnd.dga data).A}
    (hQ : Q ∈ (TwistEnd.dga data).grading 0) :
    TwistBim.map g (TwistBim.rmul0 data M X hQ) = TwistBim.rmul0 data N (TwistBim.map g X) hQ :=
  TwistBim.ext fun j l ↦ by
    dsimp only [TwistBim.map, TwistBim.rmul0]; simp_rw [map_sum, bimRMul_map]

private lemma tb_lmul0_rmul0_sub {m : ℤ} (X Y : TwistBim data M m)
    {P Q : (TwistEnd.dga data).A} (hP : P ∈ (TwistEnd.dga data).grading 0)
    (hQ : Q ∈ (TwistEnd.dga data).grading 0) :
    TwistBim.lmul0 data M hP (TwistBim.rmul0 data M (X - Y) hQ) =
      TwistBim.lmul0 data M hP (TwistBim.rmul0 data M X hQ) -
      TwistBim.lmul0 data M hP (TwistBim.rmul0 data M Y hQ) :=
  TwistBim.ext fun j l ↦ by
    dsimp only [TwistBim.lmul0, TwistBim.rmul0]
    simp_rw [TwistBim.val_sub, dlp_bimRMul_sub_left, bimLMul_sum_right, dlp_bimLMul_sub_right,
      Finset.sum_sub_distrib]

private lemma tb_envActEntry_zero {m : ℤ} (j l : α) (e : (E (TwistEnd.dga data)).A) :
    TwistBim.envActEntry data M (0 : TwistBim data M m) j l e = 0 := by
  induction e using Env.induction_pt (TwistEnd.dga data) with
  | h0 => exact map_zero _
  | hadd e₁ e₂ h₁ h₂ => rw [map_add, h₁, h₂, add_zero]
  | hpt _ _ _ _ _ _ =>
    rw [TwistBim.envActEntry_pt]
    exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
      change bimRMul M (bimLMul M _ _ 0) _ = 0
      rw [bimLMul_zero_right, bimRMul_zero_left]

private lemma tb_envActEntry_neg {m : ℤ} (X : TwistBim data M m) (j l : α)
    (e : (E (TwistEnd.dga data)).A) :
    TwistBim.envActEntry data M (-X) j l e = -TwistBim.envActEntry data M X j l e := by
  induction e using Env.induction_pt (TwistEnd.dga data) with
  | h0 => simp [map_zero]
  | hadd e₁ e₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, neg_add]
  | hpt _ _ _ _ _ _ =>
    simp_rw [TwistBim.envActEntry_pt, TwistBim.val_neg, bimLMul_neg_right, bimRMul_neg_left,
      Finset.sum_neg_distrib]

private lemma tb_envActEntry_sub {m : ℤ} (X Y : TwistBim data M m) (j l : α)
    (e : (E (TwistEnd.dga data)).A) :
    TwistBim.envActEntry data M (X - Y) j l e =
      TwistBim.envActEntry data M X j l e - TwistBim.envActEntry data M Y j l e := by
  induction e using Env.induction_pt (TwistEnd.dga data) with
  | h0 => simp [map_zero]
  | hadd e₁ e₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]; abel
  | hpt _ _ _ _ _ _ =>
    simp_rw [TwistBim.envActEntry_pt, TwistBim.val_sub, dlp_bimLMul_sub_right, dlp_bimRMul_sub_left,
      Finset.sum_sub_distrib]

private lemma tb_lmul0_zero {m : ℤ} {P : (TwistEnd.dga data).A}
    (hP : P ∈ (TwistEnd.dga data).grading 0) :
    TwistBim.lmul0 data M hP (0 : TwistBim data M m) = 0 :=
  TwistBim.ext fun _ _ ↦ by
    dsimp only [TwistBim.lmul0]; exact Finset.sum_eq_zero fun _ _ ↦ bimLMul_zero_right M _ _

private lemma tb_rmul0_zero {m : ℤ} {Q : (TwistEnd.dga data).A}
    (hQ : Q ∈ (TwistEnd.dga data).grading 0) :
    TwistBim.rmul0 data M (0 : TwistBim data M m) hQ = 0 :=
  TwistBim.ext fun _ _ ↦ by
    dsimp only [TwistBim.rmul0]; exact Finset.sum_eq_zero fun _ _ ↦ bimRMul_zero_left M _

private lemma tb_envActEntry_sum {ι' : Type*} (S : Finset ι') {m : ℤ}
    (G : ι' → TwistBim data M m) (j l : α) (e : (E (TwistEnd.dga data)).A) :
    TwistBim.envActEntry data M (∑ q ∈ S, G q) j l e =
      ∑ q ∈ S, TwistBim.envActEntry data M (G q) j l e := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact tb_envActEntry_zero_aux data M j l e
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, tb_envActEntry_add_aux, ih]

private lemma tb_envActEntry_castDeg {m₁ m₂ : ℤ} (h : m₁ = m₂) (X : TwistBim data M m₁)
    (j l : α) (e : (E (TwistEnd.dga data)).A) :
    TwistBim.envActEntry data M (TwistBim.castDeg h X) j l e =
      TwistBim.envActEntry data M X j l e := by
  subst h; rfl

end TwistBimOps

/-! ## Section 3: Pin-free diagonal resolution lift (`withPin = false`) -/

section PinFreeLift

/-- Arrow index type of `A₀ = p1DiagFD R` (`withPin = false`). -/
abbrev P1ArrowF : Type :=
  letI : Quiver.{0} (Fin 8) := p1DiagQuiver false
  QuiverArrow 8

/-- Generator index type of the small diagonal resolution of `A₀ = p1DiagFD R`. -/
abbrev P1DiagIdxF : Type :=
  letI : Quiver.{0} (Fin 8) := p1DiagQuiver false
  QuiverDiagIdx 8

instance instDecEqP1ArrowF : DecidableEq P1ArrowF :=
  letI : Quiver.{0} (Fin 8) := p1DiagQuiver false
  letI : ∀ i j : Fin 8, DecidableEq (i ⟶ j) :=
    fun i j ↦ inferInstanceAs (DecidableEq (P1DiagHom false i j))
  inferInstanceAs (DecidableEq (Σ i j : Fin 8, i ⟶ j))

instance instFintypeP1ArrowF : Fintype P1ArrowF :=
  letI : Quiver.{0} (Fin 8) := p1DiagQuiver false
  letI : ∀ i j : Fin 8, Finite (i ⟶ j) :=
    fun i j ↦ inferInstanceAs (Finite (P1DiagHom false i j))
  Fintype.ofFinite (Σ i j : Fin 8, i ⟶ j)

/-- The arrow `t : 5 ⟶ 4` in `P1ArrowF`. -/
def p1TIdxF : P1ArrowF := ⟨5, 4, ⟨.t, Or.inr rfl, rfl, rfl⟩⟩

/-- The arrow `g : 5 ⟶ 4` in `P1ArrowF`. -/
def p1GIdxF : P1ArrowF := ⟨5, 4, ⟨.g, Or.inr rfl, rfl, rfl⟩⟩

/-- The arrow `t : 5 ⟶ 4` in `P1Arrow`. -/
def p1TIdx : P1Arrow := ⟨5, 4, ⟨.t, Or.inl rfl, rfl, rfl⟩⟩

/-- The arrow `g : 5 ⟶ 4` in `P1Arrow`. -/
def p1GIdx : P1Arrow := ⟨5, 4, ⟨.g, Or.inl rfl, rfl, rfl⟩⟩

/-- Embed `P1ArrowF` into `P1Arrow`. -/
def p1ArrowEmb (α : P1ArrowF) : P1Arrow :=
  ⟨α.1, α.2.1, ⟨α.2.2.1, Or.inl rfl, α.2.2.2.2.1, α.2.2.2.2.2⟩⟩

/-- Embed `P1DiagIdxF` into `P1DiagIdx`. -/
def p1DiagIdxEmb : P1DiagIdxF → P1DiagIdx
  | .inl v => .inl v
  | .inr α => .inr (p1ArrowEmb α)

private lemma p1ArrowEmb_injective : Function.Injective p1ArrowEmb := by
  rintro ⟨i₁, j₁, ⟨l₁, h₁, hs₁, ht₁⟩⟩ ⟨i₂, j₂, ⟨l₂, h₂, hs₂, ht₂⟩⟩ h
  cases h; rfl

private lemma p1DiagIdxEmb_injective : Function.Injective p1DiagIdxEmb := by
  rintro (v₁ | α₁) (v₂ | α₂) h
  · cases h; rfl
  · cases h
  · cases h
  · exact congrArg Sum.inr (p1ArrowEmb_injective (Sum.inr.inj h))

private lemma p1ArrowEmb_ne_pin (α : P1ArrowF) : p1ArrowEmb α ≠ p1PinIdx := by
  intro h
  have hl : α.2.2.1 = .eta := by
    have := congrArg (fun z : P1Arrow ↦ z.2.2.1) h; exact this
  have hnp := α.2.2.2.1
  rw [hl] at hnp
  cases hnp with
  | inl hc => cases hc
  | inr hc => cases hc

/-- Rank of a generator in `P1DiagIdxF`. -/
def p1DiagRankF : P1DiagIdxF → ℕ
  | .inl _ => 0
  | .inr α => 1 + (-α.2.2.1.deg).toNat

private lemma p1DiagRankF_eq (s : P1DiagIdxF) : p1DiagRankF s = p1DiagRank (p1DiagIdxEmb s) := by
  cases s <;> rfl

/-- Left vertex of a generator in `P1DiagIdxF`. -/
def p1DiagLeftVF : P1DiagIdxF → Fin 8
  | .inl v => v
  | .inr α => α.2.1

/-- Right vertex of a generator in `P1DiagIdxF`. -/
def p1DiagRightVF : P1DiagIdxF → Fin 8
  | .inl v => v
  | .inr α => α.1

variable (R : Type) [CommRing R]

/-- Small diagonal resolution of `A₀ = p1DiagFD R` (`withPin = false`). -/
def p1DiagResDataF : TwistCol.Data (E (p1Alg R false)) P1DiagIdxF :=
  letI : Quiver.{0} (Fin 8) := p1DiagQuiver false
  letI : ∀ i j : Fin 8, DecidableEq (i ⟶ j) :=
    fun i j ↦ inferInstanceAs (DecidableEq (P1DiagHom false i j))
  quiverDiagData (p1QD R false)

/-- Pushforward of `p1DiagResDataF R` along `envMap (p1LocUHom R false)`. -/
abbrev p1DiagResDataUF : TwistCol.Data (E (p1LocU R false)) P1DiagIdxF :=
  TwistCol.push (envMap (p1LocUHom R false)) (p1DiagResDataF R)

/-- Augmentation `TwistCol.module (p1DiagResDataUF R) ⟶ regΔ (p1LocU R false)`. -/
def p1DiagResAugF :
    TwistCol.module (p1DiagResDataUF R) ⟶ regΔ (p1LocU R false) :=
  letI : Quiver.{0} (Fin 8) := p1DiagQuiver false
  letI : ∀ i j : Fin 8, DecidableEq (i ⟶ j) :=
    fun i j ↦ inferInstanceAs (DecidableEq (P1DiagHom false i j))
  drinQuiverDiagAug (p1QD R false) (p1TestsU R false)

/-- `p1DiagResAugF R` is a quasi-isomorphism. -/
theorem p1DiagResAugF_quasiIso : DGMQuasiIso (p1DiagResAugF R) :=
  letI : Quiver.{0} (Fin 8) := p1DiagQuiver false
  letI : ∀ i j : Fin 8, DecidableEq (i ⟶ j) :=
    fun i j ↦ inferInstanceAs (DecidableEq (P1DiagHom false i j))
  drinQuiverDiag_aug_quasiIso (p1QD R false) (p1TestsU R false)

private lemma p1DiagResDataF_delta_rank (s t : P1DiagIdxF)
    (h : (p1DiagResDataF R).δ s t ≠ 0) : p1DiagRankF s < p1DiagRankF t := by
  letI : Quiver.{0} (Fin 8) := p1DiagQuiver false
  letI : ∀ i j : Fin 8, DecidableEq (i ⟶ j) :=
    fun i j ↦ inferInstanceAs (DecidableEq (P1DiagHom false i j))
  cases t with
  | inl v => exact absurd rfl h
  | inr α =>
    cases s with
    | inl v => simp only [p1DiagRankF]; omega
    | inr β =>
      have hα := α.2.2.1.deg_nonpos
      have hβ := β.2.2.1.deg_nonpos
      have hlt : α.2.2.1.deg < β.2.2.1.deg := by
        by_contra hge
        have hmem := (p1DiagResDataF R).δ_mem (.inr β) (.inr α)
        change (p1DiagResDataF R).δ (.inr β) (.inr α) ∈
          (E (p1Alg R false)).grading ((α.2.2.1.deg - 1) - (β.2.2.1.deg - 1) + 1) at hmem
        have hpos : 0 < (α.2.2.1.deg - 1) - (β.2.2.1.deg - 1) + 1 := by omega
        have hbot : ∀ m : ℤ, 0 < m → (p1Alg R false).grading m = ⊥ := fun m hm ↦ by
          apply le_antisymm _ bot_le
          change gradeBy R (p1QD R false).degree m ≤ ⊥
          rw [gradeBy_eq_span_image_basis, Submodule.span_le]
          rintro _ ⟨⟨i, j, p⟩, hp, rfl⟩
          exfalso
          have hnp : ∀ {u v : Fin 8} (q : Quiver.Path u v), q.addWeight (p1QD R false).degree ≤ 0 := by
            intro u v q; induction q with
            | nil => simp
            | cons q e ih => rw [Quiver.Path.addWeight_cons]; have := e.1.deg_nonpos; change _ + e.1.deg ≤ 0; omega
          have := hnp p
          rw [show p.addWeight (p1QD R false).degree = m from hp] at this; omega
        have hEbot : (E (p1Alg R false)).grading ((α.2.2.1.deg - 1) - (β.2.2.1.deg - 1) + 1) = ⊥ := by
          apply le_antisymm _ bot_le
          change DifferentialGradedAlgebra.tensorProductGrading
            (oppAlgebra (p1Alg R false)) (p1Alg R false) _ ≤ ⊥
          refine Submodule.span_le.mpr ?_
          rintro _ ⟨p, q, r', s', hr', hs', hpq, rfl⟩
          by_cases hp : 0 < p
          · have hr : (opposite R (p1Alg R false)).equiv r' ∈ (p1Alg R false).grading p :=
              ((opposite R (p1Alg R false)).mem_grading_iff p r').mp hr'
            rw [hbot p hp] at hr
            have hr0 : r' = 0 := (opposite R (p1Alg R false)).equiv.injective (hr.trans (map_zero _).symm)
            simp [hr0, GradedTensorProduct.tmul]
          · have hq : 0 < q := by omega
            rw [hbot q hq] at hs'
            simp [show s' = 0 from hs', GradedTensorProduct.tmul]
        rw [hEbot] at hmem
        exact h hmem
      simp only [p1DiagRankF]; omega

private lemma p1SuccDeltaU_e_h {withPin : Bool} :
    (∀ j : SuccIdx, (p1SuccDataU R withPin).δ j .e = 0) ∧
    (∀ j : SuccIdx, (p1SuccDataU R withPin).δ .e j = 0) ∧
    (∀ j : SuccIdx, (p1SuccDataU R withPin).δ j .h = 0) ∧
    (∀ j : SuccIdx, (p1SuccDataU R withPin).δ .h j = 0) :=
  ⟨fun j ↦ by
    change (p1LocUHom R withPin).toAlgebraHom (p1SuccDelta R withPin j .e) = 0
    cases j <;> exact map_zero _,
   fun j ↦ by
    change (p1LocUHom R withPin).toAlgebraHom (p1SuccDelta R withPin .e j) = 0
    cases j <;> exact map_zero _,
   fun j ↦ by
    change (p1LocUHom R withPin).toAlgebraHom (p1SuccDelta R withPin j .h) = 0
    cases j <;> exact map_zero _,
   fun j ↦ by
    change (p1LocUHom R withPin).toAlgebraHom (p1SuccDelta R withPin .h j) = 0
    cases j <;> exact map_zero _⟩

private lemma succIdx_vert_eq_4 {j : SuccIdx} : j.vert = 4 ↔ j = .e := by
  cases j <;> simp [SuccIdx.vert]

private lemma succIdx_vert_eq_5 {j : SuccIdx} : j.vert = 5 ↔ j = .h := by
  cases j <;> simp [SuccIdx.vert]

private lemma p1SuccRho_e4 {withPin : Bool} (j l : SuccIdx) :
    TwistEnd.val (p1SuccDataU R withPin)
      ((p1SuccRho R withPin).toAlgebraHom (eP1 R 4)) j l =
      if j = .e ∧ l = .e then (p1SuccDataU R withPin).f .e else 0 := by
  have h := p1SuccHom_idem R withPin 4 j l
  change TwistEnd.val (p1SuccDataU R withPin)
      ((p1SuccRho R withPin).toAlgebraHom (eP1 R 4)) j l =
      if j = l ∧ j.vert = 4 then (p1SuccDataU R withPin).f j else 0 at h
  rw [h]; by_cases hje : j = .e <;> by_cases hle : l = .e
  · subst hje; subst hle; rfl
  · subst hje; rw [ite_eq_right (fun ⟨a, _⟩ ↦ hle a.symm), ite_eq_right (fun ⟨_, b⟩ ↦ hle b)]
  · rw [ite_eq_right (fun ⟨_, b⟩ ↦ hje (succIdx_vert_eq_4.mp b)), ite_eq_right (fun ⟨a, _⟩ ↦ hje a)]
  · rw [ite_eq_right (fun ⟨_, b⟩ ↦ hje (succIdx_vert_eq_4.mp b)), ite_eq_right (fun ⟨a, _⟩ ↦ hje a)]

private lemma p1SuccRho_e5 {withPin : Bool} (j l : SuccIdx) :
    TwistEnd.val (p1SuccDataU R withPin)
      ((p1SuccRho R withPin).toAlgebraHom (eP1 R 5)) j l =
      if j = .h ∧ l = .h then (p1SuccDataU R withPin).f .h else 0 := by
  have h := p1SuccHom_idem R withPin 5 j l
  change TwistEnd.val (p1SuccDataU R withPin)
      ((p1SuccRho R withPin).toAlgebraHom (eP1 R 5)) j l =
      if j = l ∧ j.vert = 5 then (p1SuccDataU R withPin).f j else 0 at h
  rw [h]; by_cases hjh : j = .h <;> by_cases hlh : l = .h
  · subst hjh; subst hlh; rfl
  · subst hjh; rw [ite_eq_right (fun ⟨a, _⟩ ↦ hlh a.symm), ite_eq_right (fun ⟨_, b⟩ ↦ hlh b)]
  · rw [ite_eq_right (fun ⟨_, b⟩ ↦ hjh (succIdx_vert_eq_5.mp b)), ite_eq_right (fun ⟨a, _⟩ ↦ hjh a)]
  · rw [ite_eq_right (fun ⟨_, b⟩ ↦ hjh (succIdx_vert_eq_5.mp b)), ite_eq_right (fun ⟨a, _⟩ ↦ hjh a)]

private lemma tb_single_eh_val_gen {withPin : Bool} {ι : Type} [Fintype ι] [DecidableEq ι]
    (D : TwistCol.Data (E (p1LocU R withPin)) ι) (a b : SuccIdx) (s : ι)
    (hf : D.f s = pt (p1LocU R withPin)
      ((p1SuccDataU R withPin).f a) ((p1SuccDataU R withPin).f b))
    {m : ℤ} (hm : TwistCol.gen D s ∈ (TwistCol.module D).grading (m + b.deg - a.deg)) (j l : SuccIdx) :
    (TwistBim.single (p1SuccDataU R withPin) (TwistCol.module D) a b (TwistCol.gen D s) hm).val j l =
      if j = a ∧ l = b then TwistCol.gen D s else 0 := by
  dsimp only [TwistBim.single]
  split_ifs with h
  · rw [← hf]; exact (TwistCol.basis D).gen_f s
  · rfl

private lemma tb_single_eh_d {withPin : Bool}
    (M : DifferentialGradedModule.{0, 0, 0} (E (p1LocU R withPin)))
    (a b : SuccIdx) {m : ℤ} (x : M.M)
    (hx : x ∈ M.grading (m + b.deg - a.deg))
    (ha_deg : a.deg = 0)
    (hδ_in : ∀ j, (p1SuccDataU R withPin).δ j a = 0)
    (hδ_out : ∀ l, (p1SuccDataU R withPin).δ b l = 0)
    (hcut : op (pt (p1LocU R withPin)
      ((p1SuccDataU R withPin).f a) ((p1SuccDataU R withPin).f b)) • x = x)
    (j l : SuccIdx) :
    (TwistBim.d (TwistBim.single (p1SuccDataU R withPin) M a b x hx)).val j l =
      if j = a ∧ l = b then M.d x else 0 := by
  dsimp only [TwistBim.d, TwistBim.single]
  have hs1 : ∑ i, bimLMul M (m + (p1SuccDataU R withPin).deg l - (p1SuccDataU R withPin).deg i)
      ((p1SuccDataU R withPin).δ j i)
      (if i = a ∧ l = b then op (pt _ ((p1SuccDataU R withPin).f a) ((p1SuccDataU R withPin).f b)) • x
        else 0) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      split_ifs with h
      · rw [h.1, hδ_in j, bimLMul_zero_left]
      · exact bimLMul_zero_right _ _ _
  have hs2 : ∑ i, bimRMul M
      (if j = a ∧ i = b then op (pt _ ((p1SuccDataU R withPin).f a) ((p1SuccDataU R withPin).f b)) • x
        else 0) ((p1SuccDataU R withPin).δ i l) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      split_ifs with h
      · rw [h.2, hδ_out l, bimRMul_zero_right]
      · exact bimRMul_zero_left _ _
  rw [hs1, hs2, zero_add, smul_zero, sub_zero]
  split_ifs with h
  · rw [h.1, hcut, show TwistCol.sgn (p1SuccDataU R withPin) a = 1 by
      change (a.deg.negOnePow : ℤ) = 1; rw [ha_deg]; rfl, one_zsmul]
  · rw [map_zero, smul_zero]

private lemma tb_envActEntry_single_pt_eh {withPin : Bool}
    (M : DifferentialGradedModule.{0, 0, 0} (E (p1LocU R withPin)))
    (a b : SuccIdx) {m : ℤ} (x : M.M)
    (X : TwistBim (p1SuccDataU R withPin) M m)
    (hX : ∀ j l, X.val j l = if j = a ∧ l = b then x else 0)
    (c d : SuccIdx) {p : ℤ} (P Q : (TwistEnd.dga (p1SuccDataU R withPin)).A)
    (hP : P ∈ (TwistEnd.dga (p1SuccDataU R withPin)).grading p)
    (u v : (p1LocU R withPin).A) (hu : u ∈ (p1LocU R withPin).grading (p + a.deg - c.deg))
    (hPv : ∀ j i, TwistEnd.val (p1SuccDataU R withPin) P j i = if j = c ∧ i = a then u else 0)
    (hQv : ∀ i l, TwistEnd.val (p1SuccDataU R withPin) Q i l = if i = b ∧ l = d then v else 0)
    (hdeg_a : a.deg = 0) (hdeg_b : b.deg = 0) (hdeg_c : c.deg = 0) (j l : SuccIdx) :
    TwistBim.envActEntry (p1SuccDataU R withPin) M X j l (pt _ P Q) =
      if j = c ∧ l = d then op (pt (p1LocU R withPin) u v) • x else 0 := by
  rw [TwistBim.envActEntry_pt, Env.tw_of_mem _ m hP]
  simp_rw [dlp_twistEnd_val_zsmul, hPv, hQv, hX]
  rw [Finset.sum_eq_single a (fun i _ hi ↦ Finset.sum_eq_zero fun k _ ↦ by
    rw [ite_eq_right (fun h ↦ hi h.2), smul_zero, bimLMul_zero_left, bimRMul_zero_left]) (by simp)]
  rw [Finset.sum_eq_single b (fun k _ hk ↦ by
    rw [ite_eq_right (show ¬(k = b ∧ l = d) from fun h ↦ hk h.1), bimRMul_zero_right]) (by simp)]
  rw [ite_eq_left (show a = a ∧ b = b from ⟨rfl, rfl⟩)]
  by_cases hcd : j = c ∧ l = d
  · rcases hcd with ⟨rfl, rfl⟩
    rw [ite_eq_left (⟨rfl, rfl⟩ : j = j ∧ a = a), ite_eq_left (⟨rfl, rfl⟩ : b = b ∧ l = l),
      ite_eq_left (⟨rfl, rfl⟩ : j = j ∧ l = l), bimLMul_zsmul_left,
      bimRMul_zsmul_left, bimLMul_of_mem M hu, bimRMul_zsmul_left, bimRMul, smul_smul]
    have hsgn : (p * m).negOnePow *
        (((m + (p1SuccDataU R withPin).deg b - (p1SuccDataU R withPin).deg a) *
          (p + a.deg - j.deg)).negOnePow : ℤ) = 1 := by
      change (p * m).negOnePow * (((m + b.deg - a.deg) * (p + a.deg - j.deg)).negOnePow : ℤ) = 1
      rw [hdeg_a, hdeg_b, hdeg_c, add_zero, sub_zero, add_zero, sub_zero, mul_comm m p]
      exact dlp_negOnePow_sq (p * m)
    rw [hsgn, one_zsmul, ← mul_smul, ← op_mul, pt_mul_pt_one, one_mul]
  · rw [ite_eq_right hcd]
    by_cases h1 : j = c
    · have h2 : l ≠ d := fun hl ↦ hcd ⟨h1, hl⟩
      rw [ite_eq_right (show ¬(b = b ∧ l = d) from fun h ↦ h2 h.2), bimRMul_zero_right]
    · rw [ite_eq_right (show ¬(j = c ∧ a = a) from fun h ↦ h1 h.1), smul_zero,
        bimLMul_zero_left, bimRMul_zero_left]

private lemma p1_e_mem {withPin : Bool} (v : Fin 8) :
    (eP1 R v : (p1Alg R withPin).A) ∈ (p1Alg R withPin).grading 0 :=
  eP1_mem R v

private lemma p1_e_d {withPin : Bool} (v : Fin 8) :
    (p1Alg R withPin).d (eP1 R v) = 0 :=
  eP1_d R v

private lemma p1_e_idem {withPin : Bool} (v : Fin 8) :
    (eP1 R v : (p1Alg R withPin).A) * eP1 R v = eP1 R v :=
  eP1_idem R v

private lemma p1SuccRho_t_val {withPin : Bool} (j l : SuccIdx) :
    TwistEnd.val (p1SuccDataU R withPin) ((p1SuccRho R withPin).toAlgebraHom (at_ R)) j l =
      if j = .e ∧ l = .h then (p1LocUHom R withPin).toAlgebraHom (at_ R) else 0 := by
  change TwistEnd.val (p1SuccDataU R withPin)
      ((p1SuccHom R withPin).toAlgebraHom ((p1LocVHom R withPin).toAlgebraHom (at_ R))) j l = _
  rw [p1SuccHom_t R withPin]
  change (p1LocUHom R withPin).toAlgebraHom (sVal R (sSingle R .e .h (at_ R)) j l) = _
  rw [val_sSingle, show eP1 R SuccIdx.e.base * at_ R = at_ R from (c0_t R).spec.left,
    show at_ R * eP1 R SuccIdx.h.base = at_ R from (c0_t R).spec.right]
  split_ifs <;> simp [map_zero]

private lemma p1SuccRho_g_val {withPin : Bool} (j l : SuccIdx) :
    TwistEnd.val (p1SuccDataU R withPin) ((p1SuccRho R withPin).toAlgebraHom (ag R)) j l =
      if j = .e ∧ l = .h then (p1LocUHom R withPin).toAlgebraHom (ag R) else 0 := by
  change TwistEnd.val (p1SuccDataU R withPin)
      ((p1SuccHom R withPin).toAlgebraHom ((p1LocVHom R withPin).toAlgebraHom (ag R))) j l = _
  rw [p1SuccHom_g R withPin]
  change (p1LocUHom R withPin).toAlgebraHom (sVal R (sSingle R .e .h (ag R)) j l) = _
  rw [val_sSingle, show eP1 R SuccIdx.e.base * ag R = ag R from (c0_g R).spec.left,
    show ag R * eP1 R SuccIdx.h.base = ag R from (c0_g R).spec.right]
  split_ifs <;> simp [map_zero]

/-- Partial lifting state for `p1DiagResDataF R` over all generators of rank `< m`. -/
private structure PartialLiftF (m : ℕ) where
  κ : ∀ s : P1DiagIdxF, TwistBim (p1SuccDataU R false) (TwistCol.module (p1DiagResDataUF R))
    ((p1DiagResDataF R).deg s)
  h : ∀ s : P1DiagIdxF, TwistBim (p1SuccDataU R false) (regΔ (p1LocU R false))
    ((p1DiagResDataF R).deg s - 1)
  κ_zero : ∀ s, m ≤ p1DiagRankF s → κ s = 0
  h_zero : ∀ s, m ≤ p1DiagRankF s → h s = 0
  κ_left : ∀ s, p1DiagRankF s < m →
    TwistBim.lmul0 _ _ ((p1SuccRho R false).map_grading 0 _ (p1_e_mem R (p1DiagLeftVF s))) (κ s) = κ s
  κ_right : ∀ s, p1DiagRankF s < m →
    TwistBim.rmul0 _ _ (κ s) ((p1SuccRho R false).map_grading 0 _ (p1_e_mem R (p1DiagRightVF s))) = κ s
  h_left : ∀ s, p1DiagRankF s < m →
    TwistBim.lmul0 _ _ ((p1SuccRho R false).map_grading 0 _ (p1_e_mem R (p1DiagLeftVF s))) (h s) = h s
  h_right : ∀ s, p1DiagRankF s < m →
    TwistBim.rmul0 _ _ (h s) ((p1SuccRho R false).map_grading 0 _ (p1_e_mem R (p1DiagRightVF s))) = h s
  κ_d : ∀ s, p1DiagRankF s < m → ∀ j l,
    (TwistBim.d (κ s)).val j l =
      ∑ r : P1DiagIdxF, TwistBim.envActEntry _ _ (κ r) j l
        ((envMap (p1SuccRho R false)).toAlgebraHom ((p1DiagResDataF R).δ r s))
  h_d : ∀ s, p1DiagRankF s < m → ∀ j l,
    (TwistBim.d (h s)).val j l =
      (match s with
        | .inl v => ((TwistBim.regEquiv _ 0).symm
            ⟨(p1SuccRho R false).toAlgebraHom (eP1 R v),
              (p1SuccRho R false).map_grading 0 _ (p1_e_mem R v)⟩).val j l
        | .inr _ => 0)
      - (TwistBim.map (p1DiagResAugF R) (κ s)).val j l
      - ∑ r : P1DiagIdxF, TwistBim.envActEntry _ _ (h r) j l
          ((envMap (p1SuccRho R false)).toAlgebraHom ((p1DiagResDataF R).δ r s))
  fix4 : 0 < m → κ (.inl 4) = TwistBim.single _ _ .e .e
    (TwistCol.gen (p1DiagResDataUF R) (.inl 4))
    (dlp_gen_mem_eq (p1DiagResDataUF R) (.inl 4) rfl) ∧ h (.inl 4) = 0
  fix5 : 0 < m → κ (.inl 5) = TwistBim.single _ _ .h .h
    (TwistCol.gen (p1DiagResDataUF R) (.inl 5))
    (dlp_gen_mem_eq (p1DiagResDataUF R) (.inl 5) rfl) ∧ h (.inl 5) = 0
  fixT : 1 < m → κ (.inr p1TIdxF) = TwistBim.single _ _ .e .h
    (TwistCol.gen (p1DiagResDataUF R) (.inr p1TIdxF))
    (dlp_gen_mem_eq (p1DiagResDataUF R) (.inr p1TIdxF) rfl) ∧ h (.inr p1TIdxF) = 0
  fixG : 1 < m → κ (.inr p1GIdxF) = TwistBim.single _ _ .e .h
    (TwistCol.gen (p1DiagResDataUF R) (.inr p1GIdxF))
    (dlp_gen_mem_eq (p1DiagResDataUF R) (.inr p1GIdxF) rfl) ∧ h (.inr p1GIdxF) = 0

private lemma exists_partialLiftF_zero : Nonempty (PartialLiftF R 0) :=
  ⟨{ κ := fun _ ↦ 0
     h := fun _ ↦ 0
     κ_zero := fun _ _ ↦ rfl
     h_zero := fun _ _ ↦ rfl
     κ_left := fun _ h ↦ absurd h (Nat.not_lt_zero _)
     κ_right := fun _ h ↦ absurd h (Nat.not_lt_zero _)
     h_left := fun _ h ↦ absurd h (Nat.not_lt_zero _)
     h_right := fun _ h ↦ absurd h (Nat.not_lt_zero _)
     κ_d := fun _ h ↦ absurd h (Nat.not_lt_zero _)
     h_d := fun _ h ↦ absurd h (Nat.not_lt_zero _)
     fix4 := fun h ↦ absurd h (Nat.not_lt_zero _)
     fix5 := fun h ↦ absurd h (Nat.not_lt_zero _)
     fixT := fun h ↦ absurd h (by omega)
     fixG := fun h ↦ absurd h (by omega) }⟩

private lemma p1DiagResAugF_gen_inl (v : Fin 8) :
    (p1DiagResAugF R).toFun (TwistCol.gen (p1DiagResDataUF R) (.inl v)) =
      (regToTensorEquiv (p1LocU R false)).symm ((p1LocUHom R false).toAlgebraHom (eP1 R v)) := by
  change (regToTensorEquiv (p1LocU R false)).symm
    (∑ w : Fin 8, envMult (p1LocU R false)
      (TwistCol.ent (p1DiagResDataUF R) (TwistCol.gen (p1DiagResDataUF R) (.inl v)) (.inl w))) = _
  congr 1
  rw [Finset.sum_eq_single v (fun w _ hw ↦ by
    rw [TwistCol.ent_gen, Pi.single_eq_of_ne (fun h ↦ hw (Sum.inl.inj h)), map_zero]) (by simp),
    TwistCol.ent_gen, Pi.single_eq_same]
  change envMult (p1LocU R false)
    ((envMap (p1LocUHom R false)).toAlgebraHom (pt (p1Alg R false) (eP1 R v) (eP1 R v))) = _
  rw [dlp_envMap_pt, dlp_envMult_pt, ← map_mul, p1_e_idem R v]

private lemma p1DiagResAugF_gen_inr (α : P1ArrowF) :
    (p1DiagResAugF R).toFun (TwistCol.gen (p1DiagResDataUF R) (.inr α)) = 0 := by
  change (regToTensorEquiv (p1LocU R false)).symm
    (∑ w : Fin 8, envMult (p1LocU R false)
      (TwistCol.ent (p1DiagResDataUF R) (TwistCol.gen (p1DiagResDataUF R) (.inr α)) (.inl w))) = 0
  rw [Finset.sum_eq_zero (fun w _ ↦ by
    rw [TwistCol.ent_gen, Pi.single_eq_of_ne (fun h ↦ by cases h), map_zero]), map_zero]

private lemma tb_d_sum_val {U : DifferentialGradedAlgebra.{0, 0} R}
    {α : Type} [Fintype α] [DecidableEq α] (data : TwistCol.Data U α)
    (M : DifferentialGradedModule.{0, 0, 0} (E U)) {ι : Type} [Fintype ι] {d : ℤ}
    (F : ι → TwistBim data M d) (j l : α) :
    (TwistBim.d (∑ r : ι, F r)).val j l = ∑ r : ι, (TwistBim.d (F r)).val j l := by
  have aux : ∀ (s : Finset ι),
      (TwistBim.dLin (data := data) (M := M) d (s.sum F)).val j l =
        s.sum fun r ↦ (TwistBim.dLin (data := data) (M := M) d (F r)).val j l := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, map_zero, Finset.sum_empty]; rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, map_add, TwistBim.val_add, ih, Finset.sum_insert ha]
  exact aux Finset.univ

private lemma p1_ofArrow_mem (withPin : Bool) {i j : Fin 8} (e : (p1DiagQuiver withPin).Hom i j) :
    (@ofArrow R (Fin 8) _ (p1DiagQuiver withPin) i j e : (p1Alg R withPin).A) ∈
      (p1Alg R withPin).grading (@(p1QD R withPin).degree i j e) := by
  letI : Quiver (Fin 8) := p1DiagQuiver withPin
  exact ofArrow_mem_gradeBy (p1QD R withPin).degree e

set_option maxHeartbeats 800000 in
private lemma exists_partialLiftF_step (m : ℕ) (L : PartialLiftF R m) :
    Nonempty (PartialLiftF R (m + 1)) := by
  let data := p1SuccDataU R false
  let UF := TwistCol.module (p1DiagResDataUF R)
  let reg := regΔ (p1LocU R false)
  let aug := p1DiagResAugF R
  let ρ := p1SuccRho R false
  let TF := p1DiagResDataF R
  let hqi := TwistBim.map_quasiIso (data := data) aug (p1DiagResAugF_quasiIso R)
    SuccIdx.wt (p1SuccDataU_wt R false)
  have hρ_d_e : ∀ v : Fin 8, (TwistEnd.dga data).d (ρ.toAlgebraHom (eP1 R v)) = 0 := fun v ↦ by
    rw [← ρ.map_d, p1_e_d R v, map_zero]
  have hρ_idem_e : ∀ v : Fin 8,
      ρ.toAlgebraHom (eP1 R v) * ρ.toAlgebraHom (eP1 R v) = ρ.toAlgebraHom (eP1 R v) := fun v ↦ by
    rw [← map_mul, p1_e_idem R v]
  have hρ_mem_e : ∀ v : Fin 8, ρ.toAlgebraHom (eP1 R v) ∈ (TwistEnd.dga data).grading 0 :=
    fun v ↦ ρ.map_grading 0 _ (p1_e_mem R v)
  have hcut_single_eh : ∀ (a b : SuccIdx) (vL vR : Fin 8)
      (hL : ∀ j l, TwistEnd.val data (ρ.toAlgebraHom (eP1 R vL)) j l = if j = a ∧ l = a then data.f a else 0)
      (hR : ∀ j l, TwistEnd.val data (ρ.toAlgebraHom (eP1 R vR)) j l = if j = b ∧ l = b then data.f b else 0)
      {d : ℤ} (X : TwistBim data UF d) (x : UF.M) (hX : ∀ j l, X.val j l = if j = a ∧ l = b then x else 0),
      TwistBim.lmul0 data UF (hρ_mem_e vL) X = X ∧
      TwistBim.rmul0 data UF X (hρ_mem_e vR) = X := by
    intro a b vL vR hL hR d X x hX
    constructor
    · refine TwistBim.ext fun j l ↦ ?_
      dsimp only [TwistBim.lmul0]
      simp_rw [hL, hX]
      rw [Finset.sum_eq_single a (fun i _ hi ↦ by
        rw [ite_eq_right (fun h ↦ hi h.2), bimLMul_zero_left]) (by simp)]
      by_cases h : j = a ∧ l = b
      · rcases h with ⟨rfl, rfl⟩
        rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left ⟨rfl, rfl⟩]
        have hc := X.cut_left (d + l.deg - j.deg) j l
        rw [hX, ite_eq_left ⟨rfl, rfl⟩] at hc; exact hc
      · rw [ite_eq_right (show ¬(j = a ∧ l = b) from h)]
        by_cases hj : j = a
        · rw [ite_eq_right (show ¬(a = a ∧ l = b) from fun hh ↦ h ⟨hj, hh.2⟩), bimLMul_zero_right]
        · rw [ite_eq_right (show ¬(j = a ∧ a = a) from fun hh ↦ hj hh.1), bimLMul_zero_left]
    · refine TwistBim.ext fun j l ↦ ?_
      dsimp only [TwistBim.rmul0]
      simp_rw [hR, hX]
      rw [Finset.sum_eq_single b (fun i _ hi ↦ by
        rw [ite_eq_right (show ¬(i = b ∧ l = b) from fun h ↦ hi h.1), bimRMul_zero_right]) (by simp)]
      by_cases h : j = a ∧ l = b
      · rcases h with ⟨rfl, rfl⟩
        rw [ite_eq_left (⟨rfl, rfl⟩ : j = j ∧ l = l), ite_eq_left (⟨rfl, rfl⟩ : l = l ∧ l = l)]
        have hc := X.cut_right j l
        rw [hX, ite_eq_left (⟨rfl, rfl⟩ : j = j ∧ l = l)] at hc; exact hc
      · rw [ite_eq_right h]
        by_cases hl : l = b
        · rw [ite_eq_right (show ¬(j = a ∧ b = b) from fun hh ↦ h ⟨hh.1, hl⟩), bimRMul_zero_left]
        · rw [ite_eq_right (show ¬(b = b ∧ l = b) from fun hh ↦ hl hh.2), bimRMul_zero_right]
  -- Construct candidate `(κs, hs)` for every `s` with `p1DiagRankF s = m`
  have hchoice : ∀ s : P1DiagIdxF,
      ∃ (κs : TwistBim data UF (TF.deg s)) (hs : TwistBim data reg (TF.deg s - 1)),
        p1DiagRankF s = m →
          (TwistBim.lmul0 data UF (hρ_mem_e (p1DiagLeftVF s)) κs = κs) ∧
          (TwistBim.rmul0 data UF κs (hρ_mem_e (p1DiagRightVF s)) = κs) ∧
          (TwistBim.lmul0 data reg (hρ_mem_e (p1DiagLeftVF s)) hs = hs) ∧
          (TwistBim.rmul0 data reg hs (hρ_mem_e (p1DiagRightVF s)) = hs) ∧
          (∀ j l, (TwistBim.d κs).val j l =
            ∑ r : P1DiagIdxF, TwistBim.envActEntry data UF (L.κ r) j l
              ((envMap ρ).toAlgebraHom (TF.δ r s))) ∧
          (∀ j l, (TwistBim.d hs).val j l =
            (match s with
              | .inl v => ((TwistBim.regEquiv data 0).symm ⟨ρ.toAlgebraHom (eP1 R v), hρ_mem_e v⟩).val j l
              | .inr _ => 0)
            - (TwistBim.map aug κs).val j l
            - ∑ r : P1DiagIdxF, TwistBim.envActEntry data reg (L.h r) j l
                ((envMap ρ).toAlgebraHom (TF.δ r s))) ∧
          (∀ h4 : s = .inl 4, κs = TwistBim.castDeg (by rw [h4]; rfl) (TwistBim.single data UF .e .e (m := 0)
            (TwistCol.gen (p1DiagResDataUF R) (.inl 4))
            (dlp_gen_mem_eq (p1DiagResDataUF R) (.inl 4) rfl)) ∧ hs = 0) ∧
          (∀ h5 : s = .inl 5, κs = TwistBim.castDeg (by rw [h5]; rfl) (TwistBim.single data UF .h .h (m := 0)
            (TwistCol.gen (p1DiagResDataUF R) (.inl 5))
            (dlp_gen_mem_eq (p1DiagResDataUF R) (.inl 5) rfl)) ∧ hs = 0) ∧
          (∀ ht : s = .inr p1TIdxF, κs = TwistBim.castDeg (by rw [ht]; rfl) (TwistBim.single data UF .e .h (m := -1)
            (TwistCol.gen (p1DiagResDataUF R) (.inr p1TIdxF))
            (dlp_gen_mem_eq (p1DiagResDataUF R) (.inr p1TIdxF) rfl)) ∧ hs = 0) ∧
          (∀ hg : s = .inr p1GIdxF, κs = TwistBim.castDeg (by rw [hg]; rfl) (TwistBim.single data UF .e .h (m := -1)
            (TwistCol.gen (p1DiagResDataUF R) (.inr p1GIdxF))
            (dlp_gen_mem_eq (p1DiagResDataUF R) (.inr p1GIdxF) rfl)) ∧ hs = 0) := by
    intro s
    by_cases hsm : p1DiagRankF s = m
    · -- Helper for `.inl 4` / `.inl 5`
      have hvert_single : ∀ (v : Fin 8) (a : SuccIdx),
          a.deg = 0 →
          (∀ j, data.δ j a = 0) → (∀ l, data.δ a l = 0) →
          (p1DiagResDataUF R).f (.inl v) = pt _ (data.f a) (data.f a) →
          (∀ j l, TwistEnd.val data (ρ.toAlgebraHom (eP1 R v)) j l = if j = a ∧ l = a then data.f a else 0) →
          let X : TwistBim data UF (TF.deg (.inl v)) := TwistBim.single data UF a a
            (TwistCol.gen (p1DiagResDataUF R) (.inl v))
            (dlp_gen_mem_eq (p1DiagResDataUF R) (.inl v) (by change (0 : ℤ) = 0 + a.deg - a.deg; ring))
          (TwistBim.lmul0 data UF (hρ_mem_e v) X = X) ∧
          (TwistBim.rmul0 data UF X (hρ_mem_e v) = X) ∧
          (∀ j l, (TwistBim.d X).val j l = 0) ∧
          (∀ j l, (TwistBim.map aug X).val j l =
            ((TwistBim.regEquiv data 0).symm ⟨ρ.toAlgebraHom (eP1 R v), hρ_mem_e v⟩).val j l) := by
        intro v a had hdin hdout hfv hρv X
        have hXv : ∀ j l, X.val j l = if j = a ∧ l = a then TwistCol.gen (p1DiagResDataUF R) (.inl v) else 0 :=
          tb_single_eh_val_gen R (withPin := false) (p1DiagResDataUF R) a a (.inl v) hfv _
        have hcut := hcut_single_eh a a v v hρv hρv X _ hXv
        have hd : ∀ j l, (TwistBim.d X).val j l = 0 := fun j l ↦ by
          rw [tb_single_eh_d R UF a a _ _ had hdin hdout (by rw [← hfv]; exact (TwistCol.basis _).gen_f _)]
          split_ifs
          · rw [TwistCol.d_gen]
            exact Finset.sum_eq_zero fun r _ ↦ by
              change op ((envMap (p1LocUHom R false)).toAlgebraHom 0) • _ = 0
              rw [map_zero, op_zero, zero_smul]
          · rfl
        have hm_eq : ∀ j l, (TwistBim.map aug X).val j l =
            ((TwistBim.regEquiv data 0).symm ⟨ρ.toAlgebraHom (eP1 R v), hρ_mem_e v⟩).val j l := fun j l ↦ by
          change aug.toFun (X.val j l) = (regToTensorEquiv _).symm (TwistEnd.val data (ρ.toAlgebraHom (eP1 R v)) j l)
          rw [hXv, hρv]
          by_cases hjl : j = a ∧ l = a
          · rw [ite_eq_left hjl, ite_eq_left hjl]
            have h1 := p1DiagResAugF_gen_inl R v
            have hf_eq : (p1LocUHom R false).toAlgebraHom (eP1 R v) = data.f a := by
              have := congrArg (envMult (p1LocU R false)) hfv
              change envMult _ ((envMap (p1LocUHom R false)).toAlgebraHom (pt (p1Alg R false) (eP1 R v) (eP1 R v))) = _ at this
              rw [dlp_envMap_pt, dlp_envMult_pt, dlp_envMult_pt, ← map_mul, p1_e_idem R v, data.f_idem] at this
              exact this
            exact h1.trans (congrArg _ hf_eq)
          · rw [ite_eq_right hjl, ite_eq_right hjl, map_zero, map_zero]
        exact ⟨hcut.1, hcut.2, hd, hm_eq⟩
      -- Helper for `.inr p1TIdxF` / `.inr p1GIdxF`
      have htg_single : ∀ (α : P1ArrowF) (a : (p1Alg R false).A),
          α.1 = 5 → α.2.1 = 4 → α.2.2.1.deg = 0 →
          (@ofArrow R (Fin 8) _ (p1DiagQuiver false) α.1 α.2.1 α.2.2 : (p1Alg R false).A) = a →
          (p1Alg R false).d a = 0 →
          (a ∈ (p1Alg R false).grading 0) →
          (∀ j l, TwistEnd.val data (ρ.toAlgebraHom a) j l =
            if j = .e ∧ l = .h then (p1LocUHom R false).toAlgebraHom a else 0) →
          (0 < m) →
          let X : TwistBim data UF (TF.deg (.inr α)) := TwistBim.single data UF .e .h
            (TwistCol.gen (p1DiagResDataUF R) (.inr α))
            (dlp_gen_mem_eq (p1DiagResDataUF R) (.inr α) (by change TF.deg (.inr α) = TF.deg (.inr α) + 0 - 0; ring))
          (TwistBim.lmul0 data UF (hρ_mem_e 4) X = X) ∧
          (TwistBim.rmul0 data UF X (hρ_mem_e 5) = X) ∧
          (∀ j l, (TwistBim.d X).val j l =
            ∑ r : P1DiagIdxF, TwistBim.envActEntry data UF (L.κ r) j l
              ((envMap ρ).toAlgebraHom (TF.δ r (.inr α)))) ∧
          (∀ j l, (TwistBim.map aug X).val j l = 0) ∧
          (∀ j l, ∑ r : P1DiagIdxF, TwistBim.envActEntry data reg (L.h r) j l
              ((envMap ρ).toAlgebraHom (TF.δ r (.inr α))) = 0) := by
        intro α a hα1 hα2 hαd hα_eq hda ham hρa hm0 X
        have hfα : (p1DiagResDataUF R).f (.inr α) = pt (p1LocU R false) (data.f .e) (data.f .h) := by
          change (envMap (p1LocUHom R false)).toAlgebraHom
            (pt (p1Alg R false) (eP1 R α.2.1) (eP1 R α.1)) = _
          rw [dlp_envMap_pt]
          exact congrArg₂ (pt (p1LocU R false))
            (congrArg (p1LocUHom R false).toAlgebraHom (congrArg (eP1 R) hα2))
            (congrArg (p1LocUHom R false).toAlgebraHom (congrArg (eP1 R) hα1))
        have hXv : ∀ j l, X.val j l = if j = .e ∧ l = .h then TwistCol.gen (p1DiagResDataUF R) (.inr α) else 0 :=
          tb_single_eh_val_gen R (withPin := false) (p1DiagResDataUF R) .e .h (.inr α) hfα _
        have hcut := hcut_single_eh .e .h 4 5 (p1SuccRho_e4 R) (p1SuccRho_e5 R) X _ hXv
        have hδ_arr : ∀ β : P1ArrowF, TF.δ (.inr β) (.inr α) = 0 := fun β ↦ by
          change -@foxDeriv R _ 8 (p1DiagQuiver false) (p1QD R false)
            (fun i j ↦ inferInstanceAs (DecidableEq (P1DiagHom false i j))) β
            ((p1Alg R false).d (@ofArrow R (Fin 8) _ (p1DiagQuiver false) _ _ α.2.2)) = 0
          rw [hα_eq, hda, map_zero, neg_zero]
        have hδ_v : ∀ v : Fin 8, TF.δ (.inl v) (.inr α) =
            (if v = 4 then pt (p1Alg R false) (eP1 R 4) a else 0) -
            (if v = 5 then pt (p1Alg R false) a (eP1 R 5) else 0) := fun v ↦ by
          have ha_pt : (@ofArrow R (Fin 8) _ (p1DiagQuiver false) α.1 α.2.1 α.2.2 : (p1Alg R false).A) = a := hα_eq
          have h0 : TF.δ (.inl v) (.inr α) = (if v = α.2.1 then pt (p1Alg R false) (eP1 R v)
              (@ofArrow R (Fin 8) _ (p1DiagQuiver false) α.1 α.2.1 α.2.2) else 0) -
            (if v = α.1 then pt (p1Alg R false)
              (@ofArrow R (Fin 8) _ (p1DiagQuiver false) α.1 α.2.1 α.2.2) (eP1 R v) else 0) := rfl
          rw [h0, ha_pt]
          refine congrArg₂ (· - ·) ?_ ?_
          · by_cases hv : v = 4
            · rw [ite_eq_left (hv.trans hα2.symm), ite_eq_left hv, hv]
            · rw [ite_eq_right (fun h ↦ hv (h.trans hα2)), ite_eq_right hv]
          · by_cases hv : v = 5
            · rw [ite_eq_left (hv.trans hα1.symm), ite_eq_left hv, hv]
            · rw [ite_eq_right (fun h ↦ hv (h.trans hα1)), ite_eq_right hv]
        have hd : ∀ j l, (TwistBim.d X).val j l =
            ∑ r : P1DiagIdxF, TwistBim.envActEntry data UF (L.κ r) j l
              ((envMap ρ).toAlgebraHom (TF.δ r (.inr α))) := fun j l ↦ by
          rw [tb_single_eh_d R UF .e .h _ _ rfl (p1SuccDeltaU_e_h R).1 (p1SuccDeltaU_e_h R).2.2.2
            (by rw [← hfα]; exact (TwistCol.basis _).gen_f _),
            TwistCol.d_gen, Fintype.sum_sum_type, Fintype.sum_sum_type]
          have h0_sum : ∀ β : P1ArrowF, op ((p1DiagResDataUF R).δ (.inr β) (.inr α)) •
              TwistCol.gen (p1DiagResDataUF R) (.inr β) = 0 := fun β ↦ by
            change op ((envMap (p1LocUHom R false)).toAlgebraHom (TF.δ (.inr β) (.inr α))) • _ = 0
            rw [hδ_arr β, map_zero, op_zero, zero_smul]
          have h0_rhs : ∀ β : P1ArrowF, TwistBim.envActEntry data UF (L.κ (.inr β)) j l
              ((envMap ρ).toAlgebraHom (TF.δ (.inr β) (.inr α))) = 0 := fun β ↦ by
            rw [hδ_arr β, map_zero, map_zero]
          have hv_lhs : ∀ v : Fin 8, op ((p1DiagResDataUF R).δ (.inl v) (.inr α)) •
              TwistCol.gen (p1DiagResDataUF R) (.inl v) =
              (if v = 4 then op (pt (p1LocU R false) (data.f .e) ((p1LocUHom R false).toAlgebraHom a)) •
                  TwistCol.gen (p1DiagResDataUF R) (.inl 4) else 0) -
              (if v = 5 then op (pt (p1LocU R false) ((p1LocUHom R false).toAlgebraHom a) (data.f .h)) •
                  TwistCol.gen (p1DiagResDataUF R) (.inl 5) else 0) := fun v ↦ by
            change op ((envMap (p1LocUHom R false)).toAlgebraHom (TF.δ (.inl v) (.inr α))) • _ = _
            rw [hδ_v v, map_sub, MulOpposite.op_sub, sub_smul]
            refine congrArg₂ (· - ·) ?_ ?_
            · by_cases h4 : v = 4
              · subst h4; rw [ite_eq_left rfl, ite_eq_left rfl, dlp_envMap_pt]; rfl
              · rw [ite_eq_right h4, ite_eq_right h4, map_zero, op_zero, zero_smul]
            · by_cases h5 : v = 5
              · subst h5; rw [ite_eq_left rfl, ite_eq_left rfl, dlp_envMap_pt]; rfl
              · rw [ite_eq_right h5, ite_eq_right h5, map_zero, op_zero, zero_smul]
          have hv_rhs : ∀ v : Fin 8, TwistBim.envActEntry data UF (L.κ (.inl v)) j l
              ((envMap ρ).toAlgebraHom (TF.δ (.inl v) (.inr α))) =
              (if v = 4 then TwistBim.envActEntry data UF (L.κ (.inl 4)) j l
                  (pt (TwistEnd.dga data) (ρ.toAlgebraHom (eP1 R 4)) (ρ.toAlgebraHom a)) else 0) -
              (if v = 5 then TwistBim.envActEntry data UF (L.κ (.inl 5)) j l
                  (pt (TwistEnd.dga data) (ρ.toAlgebraHom a) (ρ.toAlgebraHom (eP1 R 5))) else 0) := fun v ↦ by
            rw [hδ_v v, map_sub, map_sub]
            refine congrArg₂ (· - ·) ?_ ?_
            · by_cases h4 : v = 4
              · subst h4; rw [ite_eq_left rfl, ite_eq_left rfl, dlp_envMap_pt]
              · rw [ite_eq_right h4, ite_eq_right h4, map_zero, map_zero]
            · by_cases h5 : v = 5
              · subst h5; rw [ite_eq_left rfl, ite_eq_left rfl, dlp_envMap_pt]
              · rw [ite_eq_right h5, ite_eq_right h5, map_zero, map_zero]
          rw [Finset.sum_eq_zero (fun β _ ↦ h0_sum β), Finset.sum_eq_zero (fun β _ ↦ h0_rhs β),
            add_zero, add_zero, Finset.sum_congr rfl fun v _ ↦ hv_lhs v,
            Finset.sum_congr rfl fun v _ ↦ hv_rhs v, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
            Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_ite_eq',
            ite_eq_left (Finset.mem_univ _), ite_eq_left (Finset.mem_univ _),
            ite_eq_left (Finset.mem_univ _), ite_eq_left (Finset.mem_univ _)]
          have hκ4 := (L.fix4 hm0).1
          have hκ5 := (L.fix5 hm0).1
          have h4v : ∀ j' l', (L.κ (.inl 4)).val j' l' =
              if j' = .e ∧ l' = .e then TwistCol.gen _ (.inl 4) else 0 := by
            rw [hκ4]; exact tb_single_eh_val_gen R (withPin := false) (p1DiagResDataUF R) .e .e (.inl 4) (by
              change (envMap (p1LocUHom R false)).toAlgebraHom (pt _ (eP1 R 4) (eP1 R 4)) = _
              rw [dlp_envMap_pt]; rfl) _
          have h5v : ∀ j' l', (L.κ (.inl 5)).val j' l' =
              if j' = .h ∧ l' = .h then TwistCol.gen _ (.inl 5) else 0 := by
            rw [hκ5]; exact tb_single_eh_val_gen R (withPin := false) (p1DiagResDataUF R) .h .h (.inl 5) (by
              change (envMap (p1LocUHom R false)).toAlgebraHom (pt _ (eP1 R 5) (eP1 R 5)) = _
              rw [dlp_envMap_pt]; rfl) _
          rw [tb_envActEntry_single_pt_eh R UF .e .e _ (L.κ (.inl 4)) h4v .e .h
              (ρ.toAlgebraHom (eP1 R 4)) (ρ.toAlgebraHom a) (hρ_mem_e 4)
              (data.f .e) ((p1LocUHom R false).toAlgebraHom a) (by simpa using data.f_mem .e)
              (p1SuccRho_e4 R) hρa rfl rfl rfl,
            tb_envActEntry_single_pt_eh R UF .h .h _ (L.κ (.inl 5)) h5v .e .h
              (ρ.toAlgebraHom a) (ρ.toAlgebraHom (eP1 R 5)) (ρ.map_grading 0 _ ham)
              ((p1LocUHom R false).toAlgebraHom a) (data.f .h)
              (by simpa using (p1LocUHom R false).map_grading 0 _ ham)
              hρa (p1SuccRho_e5 R) rfl rfl rfl]
          split_ifs <;> simp [data, p1SuccDataU, twistColMap, p1SuccData]
        have haug0 : ∀ j l, (TwistBim.map aug X).val j l = 0 := fun j l ↦ by
          change aug.toFun (X.val j l) = 0
          rw [hXv]; by_cases hjl : j = .e ∧ l = .h
          · rw [ite_eq_left hjl]; exact p1DiagResAugF_gen_inr R α
          · rw [ite_eq_right hjl, map_zero]
        have hhsum0 : ∀ j l, ∑ r : P1DiagIdxF, TwistBim.envActEntry data reg (L.h r) j l
            ((envMap ρ).toAlgebraHom (TF.δ r (.inr α))) = 0 := fun j l ↦ by
          rw [Fintype.sum_sum_type]
          have h1 : ∑ v : Fin 8, TwistBim.envActEntry data reg (L.h (.inl v)) j l
              ((envMap ρ).toAlgebraHom (TF.δ (.inl v) (.inr α))) = 0 := by
            refine Finset.sum_eq_zero fun v _ ↦ ?_
            rw [hδ_v]
            by_cases hv4 : v = 4
            · subst hv4; rw [(L.fix4 hm0).2, tb_envActEntry_zero]
            · by_cases hv5 : v = 5
              · subst hv5; rw [(L.fix5 hm0).2, tb_envActEntry_zero]
              · rw [ite_eq_right hv4, ite_eq_right hv5, sub_self, map_zero, map_zero]
          have h2 : ∑ β : P1ArrowF, TwistBim.envActEntry data reg (L.h (.inr β)) j l
              ((envMap ρ).toAlgebraHom (TF.δ (.inr β) (.inr α))) = 0 :=
            Finset.sum_eq_zero fun β _ ↦ by rw [hδ_arr β, map_zero, map_zero]
          rw [h1, h2, add_zero]
        exact ⟨hcut.1, hcut.2, hd, haug0, hhsum0⟩
      -- Case split on `s`
      cases s with
      | inl v =>
        have hδ0 : ∀ r : P1DiagIdxF, TF.δ r (.inl v) = 0 := fun _ ↦ rfl
        by_cases hv4 : v = 4
        · subst hv4
          have hv := hvert_single 4 .e rfl (p1SuccDeltaU_e_h R).1 (p1SuccDeltaU_e_h R).2.1
            (by change (envMap (p1LocUHom R false)).toAlgebraHom (pt _ (eP1 R 4) (eP1 R 4)) = _
                rw [dlp_envMap_pt]; rfl) (p1SuccRho_e4 R)
          refine ⟨_, 0, fun _ ↦ ⟨hv.1, hv.2.1, ?_, ?_, fun j l ↦ ?_, fun j l ↦ ?_,
            (fun _ ↦ ⟨rfl, rfl⟩), (fun h ↦ by cases h), (fun h ↦ by cases h), (fun h ↦ by cases h)⟩⟩
          · exact tb_lmul0_zero data reg (hρ_mem_e _)
          · exact tb_rmul0_zero data reg (hρ_mem_e _)
          · rw [hv.2.2.1]; exact (Finset.sum_eq_zero fun _ _ ↦ by rw [hδ0, map_zero, map_zero]).symm
          · rw [hv.2.2.2, sub_self]
            have hz : ∑ r : P1DiagIdxF, TwistBim.envActEntry data reg (L.h r) j l
                ((envMap ρ).toAlgebraHom (TF.δ r (.inl 4))) = 0 :=
              Finset.sum_eq_zero fun _ _ ↦ by rw [hδ0, map_zero, map_zero]
            rw [hz, sub_zero, show TwistBim.d (0 : TwistBim data reg _) = 0 from
              map_zero (TwistBim.dLin (data := data) (M := reg) _)]; rfl
        · by_cases hv5 : v = 5
          · subst hv5
            have hv := hvert_single 5 .h rfl (p1SuccDeltaU_e_h R).2.2.1 (p1SuccDeltaU_e_h R).2.2.2
              (by change (envMap (p1LocUHom R false)).toAlgebraHom (pt _ (eP1 R 5) (eP1 R 5)) = _
                  rw [dlp_envMap_pt]; rfl) (p1SuccRho_e5 R)
            refine ⟨_, 0, fun _ ↦ ⟨hv.1, hv.2.1, ?_, ?_, fun j l ↦ ?_, fun j l ↦ ?_,
              (fun h ↦ by cases h), (fun _ ↦ ⟨rfl, rfl⟩), (fun h ↦ by cases h), (fun h ↦ by cases h)⟩⟩
            · exact tb_lmul0_zero data reg (hρ_mem_e _)
            · exact tb_rmul0_zero data reg (hρ_mem_e _)
            · rw [hv.2.2.1]; exact (Finset.sum_eq_zero fun _ _ ↦ by rw [hδ0, map_zero, map_zero]).symm
            · rw [hv.2.2.2, sub_self]
              have hz : ∑ r : P1DiagIdxF, TwistBim.envActEntry data reg (L.h r) j l
                  ((envMap ρ).toAlgebraHom (TF.δ r (.inl 5))) = 0 :=
                Finset.sum_eq_zero fun _ _ ↦ by rw [hδ0, map_zero, map_zero]
              rw [hz, sub_zero, show TwistBim.d (0 : TwistBim data reg _) = 0 from
                map_zero (TwistBim.dLin (data := data) (M := reg) _)]; rfl
          · -- General vertex `v ∉ {4, 5}`: lift `regEquiv.symm (ρ e_v)` via `hqi.1`
            let E_v : TwistBim data reg 0 :=
              (TwistBim.regEquiv data 0).symm ⟨ρ.toAlgebraHom (eP1 R v), hρ_mem_e v⟩
            have hdE : TwistBim.d E_v = 0 := by
              rw [TwistBim.regEquiv_symm_d]
              refine TwistBim.ext fun j l ↦ ?_
              change (regToTensorEquiv _).symm (TwistEnd.val data ((TwistEnd.dga data).d (ρ.toAlgebraHom (eP1 R v))) j l) = 0
              rw [hρ_d_e v]; exact map_zero _
            obtain ⟨X₀, H₀, hdX₀, hdH₀⟩ := hqi.1 0 E_v hdE
            let P := ρ.toAlgebraHom (eP1 R v)
            let X := TwistBim.lmul0 data UF (hρ_mem_e v) (TwistBim.rmul0 data UF X₀ (hρ_mem_e v))
            let H := -TwistBim.lmul0 data reg (hρ_mem_e v) (TwistBim.rmul0 data reg H₀ (hρ_mem_e v))
            have hE_cut : TwistBim.lmul0 data reg (hρ_mem_e v) (TwistBim.rmul0 data reg E_v (hρ_mem_e v)) = E_v := by
              refine TwistBim.ext fun j l ↦ (regToTensorEquiv _).injective ?_
              rw [tb_lmul0_rmul0_eq_envAct data reg E_v (hρ_mem_e v) (hρ_mem_e v),
                tbEnvAct_regEquiv_symm_pt data ⟨ρ.toAlgebraHom (eP1 R v), hρ_mem_e v⟩
                  (hρ_mem_e v) (hρ_mem_e v),
                zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul, hρ_idem_e v, hρ_idem_e v]
              exact (LinearEquiv.apply_symm_apply _ _).symm
            refine ⟨X, H, fun _ ↦ ⟨?_, ?_, ?_, ?_, fun j l ↦ ?_, fun j l ↦ ?_,
              fun h ↦ absurd (Sum.inl.inj h) hv4, fun h ↦ absurd (Sum.inl.inj h) hv5,
              (fun h ↦ by cases h), (fun h ↦ by cases h)⟩⟩
            · exact tb_lmul0_idem data UF _ (hρ_mem_e v) (hρ_idem_e v)
            · rw [tb_lmul0_rmul0_comm, tb_rmul0_idem data UF _ (hρ_mem_e v) (hρ_idem_e v)]
            · refine TwistBim.ext fun j l ↦ ?_
              change (TwistBim.lmul0 data reg (hρ_mem_e v) (-TwistBim.lmul0 data reg (hρ_mem_e v) _)).val j l = _
              have h1 := congrArg (fun z ↦ -(z.val j l))
                (tb_lmul0_idem data reg (TwistBim.rmul0 data reg H₀ (hρ_mem_e v)) (hρ_mem_e v) (hρ_idem_e v))
              dsimp only [TwistBim.lmul0] at h1 ⊢
              simp_rw [TwistBim.val_neg, bimLMul_neg_right, Finset.sum_neg_distrib]
              exact h1
            · refine TwistBim.ext fun j l ↦ ?_
              have h2 : TwistBim.rmul0 data reg (TwistBim.lmul0 data reg (hρ_mem_e v) (TwistBim.rmul0 data reg H₀ (hρ_mem_e v))) (hρ_mem_e v) =
                  TwistBim.lmul0 data reg (hρ_mem_e v) (TwistBim.rmul0 data reg H₀ (hρ_mem_e v)) := by
                rw [tb_lmul0_rmul0_comm, tb_rmul0_idem data reg _ (hρ_mem_e v) (hρ_idem_e v)]
              have h2v := congrArg (fun z ↦ -(z.val j l)) h2
              dsimp only [H, TwistBim.rmul0] at h2v ⊢
              simp only [TwistBim.val_neg, bimRMul_neg_left, Finset.sum_neg_distrib]
              exact h2v
            · rw [tb_lmul0_d data UF _ (hρ_mem_e v) (hρ_d_e v),
                tb_rmul0_d data UF _ (hρ_mem_e v) (hρ_d_e v), hdX₀, tb_rmul0_zero, tb_lmul0_zero]
              exact (Finset.sum_eq_zero fun r _ ↦ by rw [hδ0, map_zero, map_zero]).symm
            · have hz : ∑ r : P1DiagIdxF, TwistBim.envActEntry data reg (L.h r) j l
                  ((envMap ρ).toAlgebraHom (TF.δ r (.inl v))) = 0 :=
                Finset.sum_eq_zero fun _ _ ↦ by rw [hδ0, map_zero, map_zero]
              rw [hz, sub_zero, show TwistBim.d H = -TwistBim.d (TwistBim.lmul0 data reg (hρ_mem_e v)
                  (TwistBim.rmul0 data reg H₀ (hρ_mem_e v))) from map_neg (TwistBim.dLin (data := data) (M := reg) _) _,
                tb_lmul0_d data reg _ (hρ_mem_e v) (hρ_d_e v),
                tb_rmul0_d data reg _ (hρ_mem_e v) (hρ_d_e v),
                tb_lmul0_map, tb_rmul0_map]
              have hdH_eq : TwistBim.d H₀ = TwistBim.castDeg (by ring) (TwistBim.map aug X₀ - E_v) :=
                TwistBim.ext fun a b ↦ hdH₀ a b
              rw [TwistBim.val_neg]
              dsimp only
              have hval_sub : ∀ (Z : TwistBim data reg 0),
                  (TwistBim.lmul0 data reg (hρ_mem_e v) (TwistBim.rmul0 data reg
                    (TwistBim.castDeg (by ring : (0 : ℤ) = 0 - 1 + 1) Z) (hρ_mem_e v))).val j l =
                  (TwistBim.lmul0 data reg (hρ_mem_e v) (TwistBim.rmul0 data reg Z (hρ_mem_e v))).val j l := fun Z ↦ by
                dsimp only [TwistBim.lmul0, TwistBim.rmul0, TwistBim.castDeg]
                simp only [sub_add_cancel]
              rw [hdH_eq, hval_sub, tb_lmul0_rmul0_sub, TwistBim.val_sub, hE_cut]
              abel
      | inr α =>
        have hm0 : 0 < m := by simp only [p1DiagRankF] at hsm; omega
        by_cases hαt : α = p1TIdxF
        · subst hαt
          have hα_eq : (@ofArrow R (Fin 8) _ (p1DiagQuiver false) p1TIdxF.1 p1TIdxF.2.1 p1TIdxF.2.2 :
              (p1Alg R false).A) = at_ R := rfl
          have ht := htg_single p1TIdxF (at_ R) rfl rfl rfl hα_eq (c0_t R).closed (c0_t R).spec.deg
            (p1SuccRho_t_val R) hm0
          refine ⟨_, 0, fun _ ↦ ⟨ht.1, ht.2.1, ?_, ?_, ht.2.2.1, fun j l ↦ ?_,
            (fun h ↦ by cases h), (fun h ↦ by cases h), (fun _ ↦ ⟨rfl, rfl⟩),
            (fun h ↦ by
              have hc := congrArg (fun z : P1DiagIdxF ↦ match z with | .inr β => β.2.2.1 | _ => .eta) h
              cases hc)⟩⟩
          · exact tb_lmul0_zero data reg (hρ_mem_e _)
          · exact tb_rmul0_zero data reg (hρ_mem_e _)
          · rw [ht.2.2.2.1, ht.2.2.2.2, sub_zero, sub_zero,
              show TwistBim.d (0 : TwistBim data reg _) = 0 from map_zero (TwistBim.dLin (data := data) (M := reg) _)]
            rfl
        · by_cases hαg : α = p1GIdxF
          · subst hαg
            have hα_eq : (@ofArrow R (Fin 8) _ (p1DiagQuiver false) p1GIdxF.1 p1GIdxF.2.1 p1GIdxF.2.2 :
                (p1Alg R false).A) = ag R := rfl
            have hg := htg_single p1GIdxF (ag R) rfl rfl rfl hα_eq (c0_g R).closed (c0_g R).spec.deg
              (p1SuccRho_g_val R) hm0
            refine ⟨_, 0, fun _ ↦ ⟨hg.1, hg.2.1, ?_, ?_, hg.2.2.1, fun j l ↦ ?_,
              (fun h ↦ by cases h), (fun h ↦ by cases h),
              (fun h ↦ absurd (Sum.inr.inj h) hαt), (fun _ ↦ ⟨rfl, rfl⟩)⟩⟩
            · exact tb_lmul0_zero data reg (hρ_mem_e _)
            · exact tb_rmul0_zero data reg (hρ_mem_e _)
            · rw [hg.2.2.2.1, hg.2.2.2.2, sub_zero, sub_zero,
                show TwistBim.d (0 : TwistBim data reg _) = 0 from map_zero (TwistBim.dLin (data := data) (M := reg) _)]
              rfl
          · -- General arrow `α ∉ {t, g}`: use `exists_lift_of_quasiIso`
            let ds := TF.deg (.inr α)
            let hδ_mem : ∀ r, (envMap ρ).toAlgebraHom (TF.δ r (.inr α)) ∈
                (E (TwistEnd.dga data)).grading (ds - TF.deg r + 1) := fun r ↦
              (envMap ρ).map_grading _ _ (TF.δ_mem r (.inr α))
            let αTerm : P1DiagIdxF → TwistBim data UF (ds + 1) := fun r ↦
              TwistBim.castDeg (by ring) (tbEnvAct data UF (L.κ r) (hδ_mem r))
            let βTerm : P1DiagIdxF → TwistBim data reg ds := fun r ↦
              TwistBim.castDeg (by ring) (tbEnvAct data reg (L.h r) (hδ_mem r))
            let α_src : TwistBim data UF (ds + 1) := ∑ r : P1DiagIdxF, αTerm r
            let β_tgt : TwistBim data reg ds := -∑ r : P1DiagIdxF, βTerm r
            have hsum_val : ∀ {M' : DifferentialGradedModule.{0, 0, 0} (E (p1LocU R false))}
                {d' : ℤ} (F : P1DiagIdxF → TwistBim data M' d') (j l : SuccIdx),
                (∑ r : P1DiagIdxF, F r).val j l = ∑ r : P1DiagIdxF, (F r).val j l := fun F j l ↦ by
              have aux : ∀ (s : Finset P1DiagIdxF), (s.sum F).val j l = s.sum fun r ↦ (F r).val j l := fun s ↦ by
                induction s using Finset.induction_on with
                | empty => rfl
                | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, TwistBim.val_add, ih]
              exact aux Finset.univ
            have hα_val : ∀ j l, α_src.val j l = ∑ r : P1DiagIdxF,
                TwistBim.envActEntry data UF (L.κ r) j l ((envMap ρ).toAlgebraHom (TF.δ r (.inr α))) :=
              fun j l ↦ by rw [hsum_val]; rfl
            have hβ_val : ∀ j l, β_tgt.val j l = -∑ r : P1DiagIdxF,
                TwistBim.envActEntry data reg (L.h r) j l ((envMap ρ).toAlgebraHom (TF.δ r (.inr α))) :=
              fun j l ↦ by rw [TwistBim.val_neg, hsum_val]; rfl
            have hcast_d : ∀ {M' : DifferentialGradedModule.{0, 0, 0} (E (p1LocU R false))}
                {a b : ℤ} (hab : a = b) (Y : TwistBim data M' a) (j l : SuccIdx),
                (TwistBim.d (TwistBim.castDeg hab Y)).val j l = (TwistBim.d Y).val j l := by
              rintro M' a _ rfl Y j l; rfl
            have hmc_q : ∀ q : P1DiagIdxF, (∑ r : P1DiagIdxF, (envMap ρ).toAlgebraHom (TF.δ q r) *
                (envMap ρ).toAlgebraHom (TF.δ r (.inr α))) +
                ((TF.deg q).negOnePow : ℤ) • (E (TwistEnd.dga data)).d ((envMap ρ).toAlgebraHom (TF.δ q (.inr α))) = 0 := fun q ↦ by
              rw [show (∑ r : P1DiagIdxF, (envMap ρ).toAlgebraHom (TF.δ q r) *
                  (envMap ρ).toAlgebraHom (TF.δ r (.inr α))) =
                  (envMap ρ).toAlgebraHom (∑ r : P1DiagIdxF, TF.δ q r * TF.δ r (.inr α)) from by
                rw [map_sum]; exact Finset.sum_congr rfl fun r _ ↦ (map_mul _ _ _).symm,
                ← (envMap ρ).map_d, ← map_zsmul (envMap ρ).toAlgebraHom,
                ← map_add (envMap ρ).toAlgebraHom, TF.mc q (.inr α), map_zero]
            have hα_closed : TwistBim.d α_src = 0 := by
              refine TwistBim.ext fun j l ↦ ?_
              rw [show α_src = ∑ r : P1DiagIdxF, αTerm r from rfl, tb_d_sum_val]
              have hterm : ∀ r : P1DiagIdxF,
                  (TwistBim.d (αTerm r)).val j l =
                  (∑ q : P1DiagIdxF, TwistBim.envActEntry data UF (L.κ q) j l
                    ((envMap ρ).toAlgebraHom (TF.δ q r) * (envMap ρ).toAlgebraHom (TF.δ r (.inr α)))) +
                  ((TF.deg r).negOnePow : ℤ) • TwistBim.envActEntry data UF (L.κ r) j l
                    ((E (TwistEnd.dga data)).d ((envMap ρ).toAlgebraHom (TF.δ r (.inr α)))) := fun r ↦ by
                dsimp only [αTerm]
                rw [hcast_d, tbEnvAct_d data UF (L.κ r) (hδ_mem r)]
                refine congrArg₂ (· + ·) ?_ rfl
                by_cases hδr : TF.δ r (.inr α) = 0
                · rw [hδr, map_zero, map_zero]
                  exact (Finset.sum_eq_zero fun _ _ ↦ by rw [mul_zero, map_zero]).symm
                · have hrm : p1DiagRankF r < m := hsm ▸ p1DiagResDataF_delta_rank R r (.inr α) hδr
                  have hdk : TwistBim.d (L.κ r) = ∑ q : P1DiagIdxF, TwistBim.castDeg (by ring)
                      (tbEnvAct data UF (L.κ q) ((envMap ρ).map_grading _ _ (TF.δ_mem q r))) :=
                    TwistBim.ext fun a b ↦ by rw [hsum_val]; exact L.κ_d r hrm a b
                  rw [hdk, tb_envActEntry_sum]
                  refine Finset.sum_congr rfl fun q _ ↦ ?_
                  rw [tb_envActEntry_castDeg, tbEnvAct_mul data UF _ _ (hδ_mem r)]
              rw [Finset.sum_congr rfl fun r _ ↦ hterm r, Finset.sum_add_distrib]
              rw [Finset.sum_comm (f := fun r q ↦ TwistBim.envActEntry data UF (L.κ q) j l
                ((envMap ρ).toAlgebraHom (TF.δ q r) * (envMap ρ).toAlgebraHom (TF.δ r (.inr α)))),
                ← Finset.sum_add_distrib]
              refine Finset.sum_eq_zero fun q _ ↦ ?_
              rw [← map_sum, ← map_zsmul, ← map_add, hmc_q q, map_zero]
            have hβ_d : TwistBim.d β_tgt = TwistBim.map aug α_src := by
              refine TwistBim.ext fun j l ↦ ?_
              have hd_sum : (TwistBim.d β_tgt).val j l = -∑ r : P1DiagIdxF, (TwistBim.d (βTerm r)).val j l := by
                have hlin : (TwistBim.dLin (data := data) (M := reg) ds) (-∑ r : P1DiagIdxF, βTerm r) =
                    -∑ r : P1DiagIdxF, TwistBim.dLin (data := data) (M := reg) ds (βTerm r) :=
                  (map_neg _ _).trans (congrArg Neg.neg (map_sum _ _ _))
                have hlin_val := congrArg (fun Z : TwistBim data reg (ds + 1) ↦ Z.val j l) hlin
                exact hlin_val.trans ((TwistBim.val_neg _ j l).trans (congrArg Neg.neg (hsum_val _ j l)))
              rw [hd_sum]
              have hterm : ∀ r : P1DiagIdxF,
                  (TwistBim.d (βTerm r)).val j l =
                  (match r with
                    | .inl v => TwistBim.envActEntry data reg
                        ((TwistBim.regEquiv data 0).symm ⟨ρ.toAlgebraHom (eP1 R v), hρ_mem_e v⟩) j l
                        ((envMap ρ).toAlgebraHom (TF.δ (.inl v) (.inr α)))
                    | .inr _ => 0)
                  - TwistBim.envActEntry data reg (TwistBim.map aug (L.κ r)) j l
                      ((envMap ρ).toAlgebraHom (TF.δ r (.inr α)))
                  - (∑ q : P1DiagIdxF, TwistBim.envActEntry data reg (L.h q) j l
                      ((envMap ρ).toAlgebraHom (TF.δ q r) * (envMap ρ).toAlgebraHom (TF.δ r (.inr α))))
                  - ((TF.deg r).negOnePow : ℤ) • TwistBim.envActEntry data reg (L.h r) j l
                      ((E (TwistEnd.dga data)).d ((envMap ρ).toAlgebraHom (TF.δ r (.inr α)))) := fun r ↦ by
                dsimp only [βTerm]
                rw [hcast_d, tbEnvAct_d data reg (L.h r) (hδ_mem r)]
                have hsgn_r : ((TF.deg r - 1).negOnePow : ℤ) = -((TF.deg r).negOnePow : ℤ) := by
                  have h1 := dlp_negOnePow_add (TF.deg r - 1) 1
                  rw [sub_add_cancel] at h1
                  rw [h1, show ((1 : ℤ).negOnePow : ℤ) = -1 from rfl]; ring
                rw [hsgn_r, neg_smul]
                by_cases hδr : TF.δ r (.inr α) = 0
                · simp only [hδr, map_zero, mul_zero, Finset.sum_const_zero, smul_zero, neg_zero,
                    add_zero, sub_zero]
                  cases r with
                  | inl v => dsimp only; rw [hδr, map_zero, map_zero]
                  | inr _ => rfl
                · have hrm : p1DiagRankF r < m := hsm ▸ p1DiagResDataF_delta_rank R r (.inr α) hδr
                  let V_r : TwistBim data reg (TF.deg r) := match r with
                    | .inl v => (TwistBim.regEquiv data 0).symm ⟨ρ.toAlgebraHom (eP1 R v), hρ_mem_e v⟩
                    | .inr _ => 0
                  have hdh : TwistBim.d (L.h r) = TwistBim.castDeg (by ring)
                      (V_r - TwistBim.map aug (L.κ r) -
                        ∑ q : P1DiagIdxF, TwistBim.castDeg (by ring)
                          (tbEnvAct data reg (L.h q) ((envMap ρ).map_grading _ _ (TF.δ_mem q r)))) :=
                    TwistBim.ext fun a b ↦ by
                      rw [TwistBim.castDeg]; dsimp only
                      rw [TwistBim.val_sub, TwistBim.val_sub, hsum_val]
                      have hv := L.h_d r hrm a b
                      cases r <;> exact hv
                  rw [hdh, tb_envActEntry_castDeg, tb_envActEntry_sub, tb_envActEntry_sub, tb_envActEntry_sum]
                  have hV_eq : TwistBim.envActEntry data reg V_r j l
                      ((envMap ρ).toAlgebraHom (TF.δ r (.inr α))) =
                      match r with
                      | .inl v => TwistBim.envActEntry data reg
                          ((TwistBim.regEquiv data 0).symm ⟨ρ.toAlgebraHom (eP1 R v), hρ_mem_e v⟩) j l
                          ((envMap ρ).toAlgebraHom (TF.δ (.inl v) (.inr α)))
                      | .inr _ => 0 := by
                    cases r
                    · rfl
                    · exact tb_envActEntry_zero data reg j l _
                  rw [hV_eq, sub_eq_add_neg _ (((TF.deg r).negOnePow : ℤ) • _)]
                  refine congrArg₂ (· + ·) (congrArg₂ (· - ·) rfl (Finset.sum_congr rfl fun q _ ↦ ?_)) rfl
                  rw [tb_envActEntry_castDeg, tbEnvAct_mul data reg _ _ (hδ_mem r)]
              rw [Finset.sum_congr rfl fun r _ ↦ hterm r, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
                Finset.sum_sub_distrib]
              have hV_sum : ∑ r : P1DiagIdxF, (match r with
                  | .inl v => TwistBim.envActEntry data reg
                      ((TwistBim.regEquiv data 0).symm ⟨ρ.toAlgebraHom (eP1 R v), hρ_mem_e v⟩) j l
                      ((envMap ρ).toAlgebraHom (TF.δ (.inl v) (.inr α)))
                  | .inr _ => 0) = 0 := by
                rw [Fintype.sum_sum_type, Finset.sum_const_zero, add_zero]
                have hpt : ∀ v : Fin 8, TwistBim.envActEntry data reg
                    ((TwistBim.regEquiv data 0).symm ⟨ρ.toAlgebraHom (eP1 R v), hρ_mem_e v⟩) j l
                    ((envMap ρ).toAlgebraHom (TF.δ (.inl v) (.inr α))) =
                    (regToTensorEquiv _).symm (TwistEnd.val data
                      ((if v = α.2.1 then ρ.toAlgebraHom (@ofArrow R (Fin 8) _ (p1DiagQuiver false) _ _ α.2.2) else 0) -
                       (if v = α.1 then ρ.toAlgebraHom (@ofArrow R (Fin 8) _ (p1DiagQuiver false) _ _ α.2.2) else 0)) j l) := by
                  intro v
                  apply (regToTensorEquiv _).injective
                  rw [LinearEquiv.apply_symm_apply]
                  have hδ_va : TF.δ (.inl v) (.inr α) =
                      (if v = α.2.1 then pt (p1Alg R false) (eP1 R v) (@ofArrow R (Fin 8) _ (p1DiagQuiver false) _ _ α.2.2) else 0) -
                      (if v = α.1 then pt (p1Alg R false) (@ofArrow R (Fin 8) _ (p1DiagQuiver false) _ _ α.2.2) (eP1 R v) else 0) :=
                    rfl
                  rw [hδ_va, map_sub, map_sub, map_sub]
                  have hαm := p1_ofArrow_mem R false α.2.2
                  refine congrArg₂ (· - ·) ?_ ?_
                  · by_cases hv : v = α.2.1
                    · rw [hv, ite_eq_left rfl, ite_eq_left rfl, dlp_envMap_pt,
                        tbEnvAct_regEquiv_symm_pt data _ (hρ_mem_e α.2.1) (ρ.map_grading _ _ hαm),
                        zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul, hρ_idem_e α.2.1,
                        ← map_mul, show (eP1 R α.2.1 : (p1Alg R false).A) * _ = _ from
                          @vertexIdempotent_mul_ofArrow_self R (Fin 8) _ (p1DiagQuiver false) _ _ α.2.2]
                    · rw [ite_eq_right hv, ite_eq_right hv, map_zero, map_zero, map_zero]; rfl
                  · by_cases hv : v = α.1
                    · rw [hv, ite_eq_left rfl, ite_eq_left rfl, dlp_envMap_pt,
                        tbEnvAct_regEquiv_symm_pt data _ (ρ.map_grading _ _ hαm) (hρ_mem_e α.1),
                        mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul, mul_assoc,
                        hρ_idem_e α.1, ← map_mul, show _ * (eP1 R α.1 : (p1Alg R false).A) = _ from
                          @ofArrow_mul_vertexIdempotent_self R (Fin 8) _ (p1DiagQuiver false) _ _ α.2.2]
                    · rw [ite_eq_right hv, ite_eq_right hv, map_zero, map_zero, map_zero]; rfl
                rw [Finset.sum_congr rfl fun v _ ↦ hpt v, ← map_sum]
                have hz : ∑ v : Fin 8, TwistEnd.val data
                    ((if v = α.2.1 then ρ.toAlgebraHom (@ofArrow R (Fin 8) _ (p1DiagQuiver false) _ _ α.2.2) else 0) -
                     (if v = α.1 then ρ.toAlgebraHom (@ofArrow R (Fin 8) _ (p1DiagQuiver false) _ _ α.2.2) else 0)) j l = 0 := by
                  have hsub : ∀ v : Fin 8, TwistEnd.val data
                      ((if v = α.2.1 then ρ.toAlgebraHom (@ofArrow R (Fin 8) _ (p1DiagQuiver false) _ _ α.2.2) else 0) -
                       (if v = α.1 then ρ.toAlgebraHom (@ofArrow R (Fin 8) _ (p1DiagQuiver false) _ _ α.2.2) else 0) : TwistEnd.Mat data) j l =
                      (if v = α.2.1 then TwistEnd.val data (ρ.toAlgebraHom (@ofArrow R (Fin 8) _ (p1DiagQuiver false) _ _ α.2.2)) j l else 0) -
                      (if v = α.1 then TwistEnd.val data (ρ.toAlgebraHom (@ofArrow R (Fin 8) _ (p1DiagQuiver false) _ _ α.2.2)) j l else 0) :=
                    fun v ↦ by
                      change TwistEnd.val data _ j l - TwistEnd.val data _ j l = _
                      rw [apply_ite (TwistEnd.val data · j l), apply_ite (TwistEnd.val data · j l)]; rfl
                  rw [Finset.sum_congr rfl fun v _ ↦ hsub v, Finset.sum_sub_distrib,
                    Finset.sum_ite_eq', Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _),
                    ite_eq_left (Finset.mem_univ _), sub_self]
                rw [hz, map_zero]
              have hMC_sum : (∑ r : P1DiagIdxF, ∑ q : P1DiagIdxF,
                  TwistBim.envActEntry data reg (L.h q) j l
                    ((envMap ρ).toAlgebraHom (TF.δ q r) * (envMap ρ).toAlgebraHom (TF.δ r (.inr α)))) +
                  (∑ r : P1DiagIdxF, ((TF.deg r).negOnePow : ℤ) • TwistBim.envActEntry data reg (L.h r) j l
                    ((E (TwistEnd.dga data)).d ((envMap ρ).toAlgebraHom (TF.δ r (.inr α))))) = 0 := by
                rw [Finset.sum_comm (f := fun r q ↦ TwistBim.envActEntry data reg (L.h q) j l _),
                  ← Finset.sum_add_distrib]
                refine Finset.sum_eq_zero fun q _ ↦ ?_
                rw [← map_sum, ← map_zsmul, ← map_add, hmc_q q, map_zero]
              rw [hV_sum, zero_sub, show ∀ a b c : reg.M, -a - b - c = -a - (b + c) from fun _ _ _ ↦ by abel,
                hMC_sum, sub_zero, neg_neg]
              change _ = aug.toFun (α_src.val j l)
              rw [hα_val, map_sum]
              exact Finset.sum_congr rfl fun r _ ↦ tbEnvAct_map data UF aug (L.κ r) j l _
            obtain ⟨X₀, H₀, hdX₀, hdH₀⟩ := exists_lift_of_quasiIso
              (fun k ↦ TwistBim.dLin (data := data) (M := UF) k) (fun k ↦ TwistBim.dLin (data := data) (M := reg) k)
              (fun k ↦ TwistBim.mapLin (data := data) (M := UF) aug k)
              (fun _ _ ↦ TwistBim.map_d (data := data) (M := UF) aug _)
              (fun k Y hY ↦ by
                obtain ⟨X, H, hX, hH⟩ := hqi.1 k Y hY
                refine ⟨X, H, hX, TwistBim.ext fun j l ↦ ?_⟩
                have hc : ∀ {a b : ℤ} (h : a = b) (Z : TwistBim data reg a),
                    (cast (congrArg (TwistBim data reg) h) Z).val j l = Z.val j l := by rintro a _ rfl _; rfl
                exact (hc (sub_add_cancel k 1) (TwistBim.dLin (data := data) (M := reg) (k - 1) H)).trans (hH j l))
              hqi.2 ds α_src β_tgt hα_closed hβ_d
            let vL := α.2.1
            let vR := α.1
            let X := TwistBim.lmul0 data UF (hρ_mem_e vL) (TwistBim.rmul0 data UF X₀ (hρ_mem_e vR))
            let H := TwistBim.lmul0 data reg (hρ_mem_e vL) (TwistBim.rmul0 data reg H₀ (hρ_mem_e vR))
            have hcut_entry : ∀ {M' : DifferentialGradedModule.{0, 0, 0} (E (p1LocU R false))}
                {dY : ℤ} (r : P1DiagIdxF) (Y : TwistBim data M' dY),
                TwistBim.lmul0 data M' (hρ_mem_e vL)
                  (TwistBim.rmul0 data M' (tbEnvAct data M' Y (hδ_mem r)) (hρ_mem_e vR)) =
                tbEnvAct data M' Y (hδ_mem r) := fun {M'} {_} r Y ↦ TwistBim.ext fun j l ↦ by
              rw [tb_lmul0_rmul0_eq_envAct, tbEnvAct_mul data M' Y (hδ_mem r)
                (by simpa using pt_mem _ (hρ_mem_e vL) (hρ_mem_e vR)),
                ← dlp_envMap_pt ρ, ← map_mul]
              congr 2
              exact TF.δ_right r (.inr α)
            have hα_cut : TwistBim.lmul0 data UF (hρ_mem_e vL)
                (TwistBim.rmul0 data UF α_src (hρ_mem_e vR)) = α_src := TwistBim.ext fun j l ↦ by
              rw [tb_lmul0_rmul0_eq_envAct]
              rw [tb_envActEntry_sum, hsum_val]
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [tb_envActEntry_castDeg, ← tb_lmul0_rmul0_eq_envAct (hP := hρ_mem_e vL) (hQ := hρ_mem_e vR),
                hcut_entry r (L.κ r)]
              rfl
            have hβ_cut : TwistBim.lmul0 data reg (hρ_mem_e vL)
                (TwistBim.rmul0 data reg β_tgt (hρ_mem_e vR)) = β_tgt := TwistBim.ext fun j l ↦ by
              rw [tb_lmul0_rmul0_eq_envAct, tb_envActEntry_neg, TwistBim.val_neg]
              congr 1
              rw [tb_envActEntry_sum, hsum_val]
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [tb_envActEntry_castDeg, ← tb_lmul0_rmul0_eq_envAct (hP := hρ_mem_e vL) (hQ := hρ_mem_e vR),
                hcut_entry r (L.h r)]
              rfl
            refine ⟨X, H, fun _ ↦ ⟨
              tb_lmul0_idem data UF _ (hρ_mem_e vL) (hρ_idem_e vL),
              by rw [tb_lmul0_rmul0_comm, tb_rmul0_idem data UF _ (hρ_mem_e vR) (hρ_idem_e vR)],
              tb_lmul0_idem data reg _ (hρ_mem_e vL) (hρ_idem_e vL),
              by rw [tb_lmul0_rmul0_comm, tb_rmul0_idem data reg _ (hρ_mem_e vR) (hρ_idem_e vR)],
              fun j l ↦ by
                rw [tb_lmul0_d data UF _ (hρ_mem_e vL) (hρ_d_e vL),
                  tb_rmul0_d data UF _ (hρ_mem_e vR) (hρ_d_e vR),
                  show TwistBim.d X₀ = α_src from hdX₀, hα_cut, hα_val],
              fun j l ↦ by
                rw [tb_lmul0_d data reg _ (hρ_mem_e vL) (hρ_d_e vL),
                  tb_rmul0_d data reg _ (hρ_mem_e vR) (hρ_d_e vR)]
                have hval_c : (TwistBim.lmul0 data reg (hρ_mem_e vL)
                    (TwistBim.rmul0 data reg (TwistBim.d H₀) (hρ_mem_e vR))).val j l =
                    (TwistBim.lmul0 data reg (hρ_mem_e vL)
                      (TwistBim.rmul0 data reg (β_tgt - TwistBim.map aug X₀) (hρ_mem_e vR))).val j l := by
                  have h1 : ∀ a b, (TwistBim.d H₀).val a b = (β_tgt - TwistBim.map aug X₀).val a b := fun a b ↦ by
                    have hh := congrArg (fun z ↦ z.val a b) hdH₀.symm
                    have hc : ∀ {u v : ℤ} (h : u = v) (Z : TwistBim data reg u),
                        (cast (congrArg (TwistBim data reg) h) Z).val a b = Z.val a b := by
                      rintro u _ rfl _; rfl
                    exact (hc (sub_add_cancel ds 1) (TwistBim.d H₀)).symm.trans hh
                  dsimp only [TwistBim.lmul0, TwistBim.rmul0]
                  simp_rw [h1, sub_add_cancel]
                rw [hval_c, tb_lmul0_rmul0_sub, hβ_cut, tb_lmul0_map, tb_rmul0_map, TwistBim.val_sub,
                  hβ_val]
                dsimp only [reg]
                abel,
              (fun h ↦ by cases h), (fun h ↦ by cases h),
              (fun h ↦ absurd (Sum.inr.inj h) hαt), (fun h ↦ absurd (Sum.inr.inj h) hαg)⟩⟩
    · exact ⟨0, 0, fun h ↦ absurd h hsm⟩
  choose κnew hnew hspec using hchoice
  let κ' : ∀ s : P1DiagIdxF, TwistBim data UF (TF.deg s) := fun s ↦
    if p1DiagRankF s < m then L.κ s else if p1DiagRankF s = m then κnew s else 0
  let h' : ∀ s : P1DiagIdxF, TwistBim data reg (TF.deg s - 1) := fun s ↦
    if p1DiagRankF s < m then L.h s else if p1DiagRankF s = m then hnew s else 0
  have hκ'_lt : ∀ s, p1DiagRankF s < m → κ' s = L.κ s := fun s h ↦ ite_eq_left h
  have hκ'_eq : ∀ s, p1DiagRankF s = m → κ' s = κnew s := fun s h ↦ by
    dsimp only [κ']; rw [ite_eq_right (by omega), ite_eq_left h]
  have hh'_lt : ∀ s, p1DiagRankF s < m → h' s = L.h s := fun s h ↦ ite_eq_left h
  have hh'_eq : ∀ s, p1DiagRankF s = m → h' s = hnew s := fun s h ↦ by
    dsimp only [h']; rw [ite_eq_right (by omega), ite_eq_left h]
  refine ⟨{
    κ := κ'
    h := h'
    κ_zero := fun s hs ↦ by dsimp only [κ']; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    h_zero := fun s hs ↦ by dsimp only [h']; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    κ_left := fun s hs ↦ by
      by_cases hlt : p1DiagRankF s < m
      · rw [hκ'_lt s hlt]; exact L.κ_left s hlt
      · have heq : p1DiagRankF s = m := by omega
        rw [hκ'_eq s heq]; exact (hspec s heq).1
    κ_right := fun s hs ↦ by
      by_cases hlt : p1DiagRankF s < m
      · rw [hκ'_lt s hlt]; exact L.κ_right s hlt
      · have heq : p1DiagRankF s = m := by omega
        rw [hκ'_eq s heq]; exact (hspec s heq).2.1
    h_left := fun s hs ↦ by
      by_cases hlt : p1DiagRankF s < m
      · rw [hh'_lt s hlt]; exact L.h_left s hlt
      · have heq : p1DiagRankF s = m := by omega
        rw [hh'_eq s heq]; exact (hspec s heq).2.2.1
    h_right := fun s hs ↦ by
      by_cases hlt : p1DiagRankF s < m
      · rw [hh'_lt s hlt]; exact L.h_right s hlt
      · have heq : p1DiagRankF s = m := by omega
        rw [hh'_eq s heq]; exact (hspec s heq).2.2.2.1
    κ_d := fun s hs j l ↦ by
      have hsum_eq : ∑ r : P1DiagIdxF, TwistBim.envActEntry data UF (κ' r) j l
          ((envMap ρ).toAlgebraHom (TF.δ r s)) =
          ∑ r : P1DiagIdxF, TwistBim.envActEntry data UF (L.κ r) j l
            ((envMap ρ).toAlgebraHom (TF.δ r s)) :=
        Finset.sum_congr rfl fun r _ ↦ by
          by_cases hδ : TF.δ r s = 0
          · rw [hδ, map_zero, map_zero, map_zero]
          · have hlt := p1DiagResDataF_delta_rank R r s hδ
            rw [hκ'_lt r (by omega)]
      rw [hsum_eq]
      by_cases hlt : p1DiagRankF s < m
      · rw [hκ'_lt s hlt]; exact L.κ_d s hlt j l
      · have heq : p1DiagRankF s = m := by omega
        rw [hκ'_eq s heq]; exact (hspec s heq).2.2.2.2.1 j l
    h_d := fun s hs j l ↦ by
      have hsum_eq : ∑ r : P1DiagIdxF, TwistBim.envActEntry data reg (h' r) j l
          ((envMap ρ).toAlgebraHom (TF.δ r s)) =
          ∑ r : P1DiagIdxF, TwistBim.envActEntry data reg (L.h r) j l
            ((envMap ρ).toAlgebraHom (TF.δ r s)) :=
        Finset.sum_congr rfl fun r _ ↦ by
          by_cases hδ : TF.δ r s = 0
          · rw [hδ, map_zero, map_zero, map_zero]
          · have hlt := p1DiagResDataF_delta_rank R r s hδ
            rw [hh'_lt r (by omega)]
      rw [hsum_eq]
      by_cases hlt : p1DiagRankF s < m
      · rw [hh'_lt s hlt, hκ'_lt s hlt]; exact L.h_d s hlt j l
      · have heq : p1DiagRankF s = m := by omega
        rw [hh'_eq s heq, hκ'_eq s heq]; exact (hspec s heq).2.2.2.2.2.1 j l
    fix4 := fun _ ↦ by
      by_cases hm : 0 < m
      · rw [hκ'_lt (.inl 4) hm, hh'_lt (.inl 4) hm]; exact L.fix4 hm
      · have hm0 : 0 = m := by omega
        rw [hκ'_eq (.inl 4) hm0, hh'_eq (.inl 4) hm0]
        exact (hspec (.inl 4) hm0).2.2.2.2.2.2.1 rfl
    fix5 := fun _ ↦ by
      by_cases hm : 0 < m
      · rw [hκ'_lt (.inl 5) hm, hh'_lt (.inl 5) hm]; exact L.fix5 hm
      · have hm0 : 0 = m := by omega
        rw [hκ'_eq (.inl 5) hm0, hh'_eq (.inl 5) hm0]
        exact (hspec (.inl 5) hm0).2.2.2.2.2.2.2.1 rfl
    fixT := fun hm ↦ by
      have hr : p1DiagRankF (.inr p1TIdxF) = 1 := rfl
      by_cases hm1 : 1 < m
      · rw [hκ'_lt (.inr p1TIdxF) hm1, hh'_lt (.inr p1TIdxF) hm1]; exact L.fixT hm1
      · have hm1' : 1 = m := by omega
        rw [hκ'_eq (.inr p1TIdxF) hm1', hh'_eq (.inr p1TIdxF) hm1']
        exact (hspec (.inr p1TIdxF) hm1').2.2.2.2.2.2.2.2.1 rfl
    fixG := fun hm ↦ by
      have hr : p1DiagRankF (.inr p1GIdxF) = 1 := rfl
      by_cases hm1 : 1 < m
      · rw [hκ'_lt (.inr p1GIdxF) hm1, hh'_lt (.inr p1GIdxF) hm1]; exact L.fixG hm1
      · have hm1' : 1 = m := by omega
        rw [hκ'_eq (.inr p1GIdxF) hm1', hh'_eq (.inr p1GIdxF) hm1']
        exact (hspec (.inr p1GIdxF) hm1').2.2.2.2.2.2.2.2.2 rfl }⟩

private lemma exists_partialLiftF_five : Nonempty (PartialLiftF R 5) := by
  have h : ∀ m : ℕ, Nonempty (PartialLiftF R m) := fun m ↦ by
    induction m with
    | zero => exact exists_partialLiftF_zero R
    | succ m ih => exact ih.elim (exists_partialLiftF_step R m)
  exact h 5

end PinFreeLift

/-! ## Section 4: Pushforward along `p1LocForgetU R` and `exists_p1DiagLift` -/

section PushAndPin

variable (R : Type) [CommRing R]

private lemma p1AlgForget_foxDeriv_old (β : P1ArrowF) (x : (p1Alg R false).A) :
    letI : Quiver.{0} (Fin 8) := p1DiagQuiver true
    letI : ∀ i j : Fin 8, DecidableEq (i ⟶ j) :=
      fun i j ↦ inferInstanceAs (DecidableEq (P1DiagHom true i j))
    foxDeriv (p1QD R true) (p1ArrowEmb β) ((p1AlgForget R).toAlgebraHom x) =
      (envMap (p1AlgForget R)).toAlgebraHom
        (@foxDeriv R _ 8 (p1DiagQuiver false) (p1QD R false)
          (fun i j ↦ inferInstanceAs (DecidableEq (P1DiagHom false i j))) β x) := by
  exact @foxDeriv_map_arrow R _ 8 (p1DiagQuiver false) (p1DiagQuiver true)
    (fun i j ↦ inferInstanceAs (DecidableEq (P1DiagHom false i j)))
    (fun i j ↦ inferInstanceAs (DecidableEq (P1DiagHom true i j)))
    (p1QD R false) (p1QD R true) (p1AlgForget R)
    (fun e ↦ p1ForgetArrow e)
    (fun i ↦ p1ForgetAlgHom_eP1 R i)
    (fun e ↦ p1ForgetAlgHom_ofArrow R e)
    (fun {i j e₁ e₂} h ↦ by
      rcases e₁ with ⟨l₁, h₁, hs₁, ht₁⟩; rcases e₂ with ⟨l₂, h₂, hs₂, ht₂⟩
      cases h; rfl)
    β x

private lemma p1AlgForget_foxDeriv_pin (x : (p1Alg R false).A) :
    letI : Quiver.{0} (Fin 8) := p1DiagQuiver true
    letI : ∀ i j : Fin 8, DecidableEq (i ⟶ j) :=
      fun i j ↦ inferInstanceAs (DecidableEq (P1DiagHom true i j))
    foxDeriv (p1QD R true) p1PinIdx ((p1AlgForget R).toAlgebraHom x) = 0 := by
  exact @foxDeriv_map_arrow_eq_zero R _ 8 (p1DiagQuiver false) (p1DiagQuiver true)
    (fun i j ↦ inferInstanceAs (DecidableEq (P1DiagHom true i j)))
    (p1QD R false) (p1QD R true) (p1AlgForget R)
    (fun e ↦ p1ForgetArrow e)
    (fun i ↦ p1ForgetAlgHom_eP1 R i)
    (fun e ↦ p1ForgetAlgHom_ofArrow R e)
    p1PinIdx (fun i j e h ↦ p1ArrowEmb_ne_pin ⟨i, j, e⟩ h.symm) x

private lemma p1DiagRes_delta_forget (r s : P1DiagIdxF) :
    (p1DiagResData R).δ (p1DiagIdxEmb r) (p1DiagIdxEmb s) =
      (envMap (p1AlgForget R)).toAlgebraHom ((p1DiagResDataF R).δ r s) := by
  rcases r with v | β <;> rcases s with w | α
  · exact (map_zero _).symm
  · change @diagVertCoeff R _ 8 (p1DiagQuiver true) (p1QD R true) v (p1ArrowEmb α) =
      (envMap (p1AlgForget R)).toAlgebraHom
        (@diagVertCoeff R _ 8 (p1DiagQuiver false) (p1QD R false) v α)
    unfold diagVertCoeff; rw [map_sub]
    refine congrArg₂ (· - ·) ?_ ?_
    · have he1 : (p1AlgForget R).toAlgebraHom (eP1 R v) = eP1 R v := p1ForgetAlgHom_eP1 R v
      have ha1 : (p1AlgForget R).toAlgebraHom (@ofArrow R (Fin 8) _ (p1DiagQuiver false) α.1 α.2.1 α.2.2) =
          @ofArrow R (Fin 8) _ (p1DiagQuiver true) α.1 α.2.1 (p1ForgetArrow α.2.2) :=
        p1ForgetAlgHom_ofArrow R α.2.2
      by_cases hv : v = α.2.1
      · rw [ite_eq_left (show v = (p1ArrowEmb α).2.1 from hv), ite_eq_left hv, dlp_envMap_pt]
        exact congrArg₂ (pt (p1Alg R true)) he1.symm ha1.symm
      · rw [ite_eq_right (show v ≠ (p1ArrowEmb α).2.1 from hv), ite_eq_right hv, map_zero]
    · have he1 : (p1AlgForget R).toAlgebraHom (eP1 R v) = eP1 R v := p1ForgetAlgHom_eP1 R v
      have ha1 : (p1AlgForget R).toAlgebraHom (@ofArrow R (Fin 8) _ (p1DiagQuiver false) α.1 α.2.1 α.2.2) =
          @ofArrow R (Fin 8) _ (p1DiagQuiver true) α.1 α.2.1 (p1ForgetArrow α.2.2) :=
        p1ForgetAlgHom_ofArrow R α.2.2
      by_cases hv : v = α.1
      · rw [ite_eq_left (show v = (p1ArrowEmb α).1 from hv), ite_eq_left hv, dlp_envMap_pt]
        exact congrArg₂ (pt (p1Alg R true)) ha1.symm he1.symm
      · rw [ite_eq_right (show v ≠ (p1ArrowEmb α).1 from hv), ite_eq_right hv, map_zero]
  · exact (map_zero _).symm
  · change -@foxDeriv R _ 8 (p1DiagQuiver true) (p1QD R true)
        (fun i j ↦ inferInstanceAs (DecidableEq (P1DiagHom true i j))) (p1ArrowEmb β)
        ((p1Alg R true).d (@ofArrow R (Fin 8) _ (p1DiagQuiver true) _ _ (p1ArrowEmb α).2.2)) =
      (envMap (p1AlgForget R)).toAlgebraHom
        (-@foxDeriv R _ 8 (p1DiagQuiver false) (p1QD R false)
          (fun i j ↦ inferInstanceAs (DecidableEq (P1DiagHom false i j))) β
          ((p1Alg R false).d (@ofArrow R (Fin 8) _ (p1DiagQuiver false) _ _ α.2.2)))
    rw [show (@ofArrow R (Fin 8) _ (p1DiagQuiver true) _ _ (p1ArrowEmb α).2.2 : (p1Alg R true).A) =
        (p1AlgForget R).toAlgebraHom (@ofArrow R (Fin 8) _ (p1DiagQuiver false) _ _ α.2.2) from
      (p1ForgetAlgHom_ofArrow R α.2.2).symm, ← (p1AlgForget R).map_d,
      p1AlgForget_foxDeriv_old R β, map_neg]

private lemma p1DiagRes_delta_pin_of_emb (s : P1DiagIdxF) :
    (p1DiagResData R).δ (.inr p1PinIdx) (p1DiagIdxEmb s) = 0 := by
  cases s with
  | inl v => rfl
  | inr α =>
    change -@foxDeriv R _ 8 (p1DiagQuiver true) (p1QD R true)
      (fun i j ↦ inferInstanceAs (DecidableEq (P1DiagHom true i j))) p1PinIdx
      ((p1Alg R true).d (@ofArrow R (Fin 8) _ (p1DiagQuiver true) _ _ (p1ArrowEmb α).2.2)) = 0
    rw [show (@ofArrow R (Fin 8) _ (p1DiagQuiver true) _ _ (p1ArrowEmb α).2.2 : (p1Alg R true).A) =
        (p1AlgForget R).toAlgebraHom (@ofArrow R (Fin 8) _ (p1DiagQuiver false) _ _ α.2.2) from
      (p1ForgetAlgHom_ofArrow R α.2.2).symm, ← (p1AlgForget R).map_d,
      p1AlgForget_foxDeriv_pin R, neg_zero]

private lemma p1DiagRes_f_forget (s : P1DiagIdxF) :
    (p1DiagResData R).f (p1DiagIdxEmb s) =
      (envMap (p1AlgForget R)).toAlgebraHom ((p1DiagResDataF R).f s) := by
  cases s with
  | inl v =>
    change pt _ (eP1 R v) (eP1 R v) = (envMap (p1AlgForget R)).toAlgebraHom (pt _ (eP1 R v) (eP1 R v))
    rw [dlp_envMap_pt]; exact congrArg₂ (pt (p1Alg R true)) (p1ForgetAlgHom_eP1 R v).symm (p1ForgetAlgHom_eP1 R v).symm
  | inr α =>
    change pt _ (eP1 R α.2.1) (eP1 R α.1) =
      (envMap (p1AlgForget R)).toAlgebraHom (pt _ (eP1 R α.2.1) (eP1 R α.1))
    rw [dlp_envMap_pt]; exact congrArg₂ (pt (p1Alg R true)) (p1ForgetAlgHom_eP1 R α.2.1).symm (p1ForgetAlgHom_eP1 R α.1).symm

private lemma envMap_p1LocForgetU_uF (u : (E (p1Alg R false)).A) :
    (envMap (p1LocForgetU R)).toAlgebraHom ((envMap (p1LocUHom R false)).toAlgebraHom u) =
      (envMap (p1LocUHom R true)).toAlgebraHom ((envMap (p1AlgForget R)).toAlgebraHom u) := by
  induction u using Env.induction_pt (p1Alg R false) with
  | h0 => simp [map_zero]
  | hadd u₁ u₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | hpt _ _ r s _ _ =>
    simp only [dlp_envMap_pt]
    exact congrArg₂ (pt (p1LocU R true)) (p1LocForgetU_apply_incl R r) (p1LocForgetU_apply_incl R s)

private lemma p1SuccRho_forget (x : (p1Alg R false).A) :
    (p1SuccRho R true).toAlgebraHom ((p1AlgForget R).toAlgebraHom x) =
      (p1SuccForgetHom R).toAlgebraHom ((p1SuccRho R false).toAlgebraHom x) := by
  change (p1SuccHom R true).toAlgebraHom ((p1LocVHom R true).toAlgebraHom ((p1AlgForget R).toAlgebraHom x)) = _
  rw [← p1LocForgetV_apply_incl R x]
  exact congrArg (fun g ↦ g.toAlgebraHom ((p1LocVHom R false).toAlgebraHom x)) (p1SuccHom_forget R)

/-- Unpack an index `s : P1DiagIdx` as either `p1DiagIdxEmb s₀` or `.inr p1PinIdx`. -/
private def p1DiagIdxSplit : P1DiagIdx → Option P1DiagIdxF
  | .inl v => some (.inl v)
  | .inr ⟨i, j, ⟨l, _, hs, ht⟩⟩ =>
    match hl : l.isPin with
    | false => some (.inr ⟨i, j, ⟨l, Or.inr hl, hs, ht⟩⟩)
    | true => none

private lemma p1DiagIdxSplit_emb (s : P1DiagIdxF) : p1DiagIdxSplit (p1DiagIdxEmb s) = some s := by
  rcases s with v | ⟨i, j, ⟨l, h, hs, ht⟩⟩
  · rfl
  · have hnp : l.isPin = false := by cases h with | inl c => cases c | inr c => exact c
    dsimp only [p1DiagIdxSplit, p1DiagIdxEmb, p1ArrowEmb]
    split
    · rfl
    · rename_i hc; rw [hnp] at hc; cases hc

private lemma p1DiagIdx_eq_emb_of_split {s : P1DiagIdx} {s₀ : P1DiagIdxF}
    (h : p1DiagIdxSplit s = some s₀) : s = p1DiagIdxEmb s₀ := by
  rcases s with v | ⟨i, j, ⟨l, hp, hs, ht⟩⟩
  · simp only [p1DiagIdxSplit, Option.some.injEq] at h; rw [← h]; rfl
  · simp only [p1DiagIdxSplit] at h
    split at h
    · injection h with h; rw [← h]; rfl
    · cases h

private lemma p1DiagIdx_eq_pin_of_split {s : P1DiagIdx}
    (h : p1DiagIdxSplit s = none) : s = .inr p1PinIdx := by
  rcases s with v | ⟨i, j, ⟨l, hp, hs, ht⟩⟩
  · cases h
  · simp only [p1DiagIdxSplit] at h
    split at h
    · cases h
    · rename_i hl
      cases l with
      | eta =>
        simp only [P1Label.src, P1Label.tgt] at hs ht
        subst hs; subst ht; rfl
      | _ => cases hl

private lemma p1DiagIdx_sum_split {M : Type*} [AddCommMonoid M] (F : P1DiagIdx → M) :
    ∑ s : P1DiagIdx, F s = F (.inr p1PinIdx) + ∑ s₀ : P1DiagIdxF, F (p1DiagIdxEmb s₀) := by
  let e : Option P1DiagIdxF ≃ P1DiagIdx :=
    { toFun := fun o ↦ match o with | none => .inr p1PinIdx | some s₀ => p1DiagIdxEmb s₀
      invFun := p1DiagIdxSplit
      left_inv := fun o ↦ by cases o with | none => rfl | some s₀ => exact p1DiagIdxSplit_emb s₀
      right_inv := fun s ↦ by
        cases h : p1DiagIdxSplit s with
        | none => exact (p1DiagIdx_eq_pin_of_split h).symm
        | some s₀ => exact (p1DiagIdx_eq_emb_of_split h).symm }
  rw [← Equiv.sum_comp e, Fintype.sum_option]
  rfl

/-- Pushforward map `TwistCol.module (p1DiagResDataUF R) →ₗ[R] TwistCol.module (p1DiagResDataUT R)`
along `p1LocForgetU R`, setting the pin entry `.inr p1PinIdx` to `0`. -/
private def p1DiagModForget :
    (TwistCol.module (p1DiagResDataUF R)).M →ₗ[R] (TwistCol.module (p1DiagResDataUT R)).M where
  toFun x := (⟨fun s ↦ match p1DiagIdxSplit s with
      | none => 0
      | some s₀ => (envMap (p1LocForgetU R)).toAlgebraHom (TwistCol.ent (p1DiagResDataUF R) x s₀),
    fun s ↦ by
      cases h : p1DiagIdxSplit s with
      | none =>
        change (p1DiagResDataUT R).f s * (match p1DiagIdxSplit s with | none => 0 | some _ => _) =
          (match p1DiagIdxSplit s with | none => 0 | some _ => _)
        rw [h, mul_zero]
      | some s₀ =>
        have hf : (p1DiagResDataUT R).f s =
            (envMap (p1LocForgetU R)).toAlgebraHom ((p1DiagResDataUF R).f s₀) := by
          rw [p1DiagIdx_eq_emb_of_split h]
          change (envMap (p1LocUHom R true)).toAlgebraHom ((p1DiagResData R).f (p1DiagIdxEmb s₀)) =
            (envMap (p1LocForgetU R)).toAlgebraHom ((envMap (p1LocUHom R false)).toAlgebraHom ((p1DiagResDataF R).f s₀))
          rw [p1DiagRes_f_forget R s₀, ← envMap_p1LocForgetU_uF R]
        change (p1DiagResDataUT R).f s * (match p1DiagIdxSplit s with | none => 0 | some t => _) =
          (match p1DiagIdxSplit s with | none => 0 | some t => _)
        rw [h, hf, ← map_mul, TwistCol.f_ent]⟩ : TwistCol.sub (p1DiagResDataUT R))
  map_add' x y := TwistCol.ent_ext (p1DiagResDataUT R) (funext fun s ↦ by
    have hadd := congrFun (TwistCol.ent_add (p1DiagResDataUF R) x y)
    have haddT : ∀ (a b : (TwistCol.module (p1DiagResDataUT R)).M),
        TwistCol.ent (p1DiagResDataUT R) (a + b) s =
          TwistCol.ent (p1DiagResDataUT R) a s + TwistCol.ent (p1DiagResDataUT R) b s := fun _ _ ↦ rfl
    rw [haddT]
    dsimp only [TwistCol.ent]
    cases p1DiagIdxSplit s with
    | none => exact (add_zero (0 : (E (p1LocU R true)).A)).symm
    | some s₀ =>
      exact (congrArg (envMap (p1LocForgetU R)).toAlgebraHom (hadd s₀)).trans (map_add _ _ _))
  map_smul' c x := TwistCol.ent_ext (p1DiagResDataUT R) (funext fun s ↦ by
    change _ = c • TwistCol.ent (p1DiagResDataUT R) _ s
    dsimp only [TwistCol.ent]
    cases p1DiagIdxSplit s
    · exact (smul_zero c : c • (0 : (E (p1LocU R true)).A) = 0).symm
    · exact map_smul (envMap (p1LocForgetU R)).toAlgebraHom.toLinearMap c _)

private lemma p1DiagModForget_ent_emb (x : (TwistCol.module (p1DiagResDataUF R)).M)
    (s₀ : P1DiagIdxF) :
    TwistCol.ent (p1DiagResDataUT R) (p1DiagModForget R x) (p1DiagIdxEmb s₀) =
      (envMap (p1LocForgetU R)).toAlgebraHom (TwistCol.ent (p1DiagResDataUF R) x s₀) := by
  dsimp only [p1DiagModForget, TwistCol.ent, LinearMap.coe_mk, AddHom.coe_mk]
  rw [p1DiagIdxSplit_emb]

private lemma p1DiagModForget_ent_pin (x : (TwistCol.module (p1DiagResDataUF R)).M) :
    TwistCol.ent (p1DiagResDataUT R) (p1DiagModForget R x) (.inr p1PinIdx) = 0 := rfl

private lemma p1DiagModForget_smul (e : (E (p1LocU R false)).A)
    (x : (TwistCol.module (p1DiagResDataUF R)).M) :
    p1DiagModForget R (op e • x) =
      op ((envMap (p1LocForgetU R)).toAlgebraHom e) • p1DiagModForget R x := by
  apply TwistCol.ent_ext; funext s
  rw [TwistCol.ent_smul]
  cases h : p1DiagIdxSplit s with
  | none =>
    rw [p1DiagIdx_eq_pin_of_split h, p1DiagModForget_ent_pin, p1DiagModForget_ent_pin, zero_mul]
  | some s₀ =>
    rw [p1DiagIdx_eq_emb_of_split h, p1DiagModForget_ent_emb, p1DiagModForget_ent_emb,
      TwistCol.ent_smul, map_mul]

private lemma p1DiagModForget_mem {m : ℤ} {x : (TwistCol.module (p1DiagResDataUF R)).M}
    (hx : x ∈ (TwistCol.module (p1DiagResDataUF R)).grading m) :
    p1DiagModForget R x ∈ (TwistCol.module (p1DiagResDataUT R)).grading m := fun s ↦ by
  cases h : p1DiagIdxSplit s with
  | none =>
    rw [p1DiagIdx_eq_pin_of_split h]
    change TwistCol.ent (p1DiagResDataUT R) (p1DiagModForget R x) (.inr p1PinIdx) ∈ _
    rw [p1DiagModForget_ent_pin]; exact Submodule.zero_mem _
  | some s₀ =>
    rw [p1DiagIdx_eq_emb_of_split h]
    change TwistCol.ent (p1DiagResDataUT R) (p1DiagModForget R x) (p1DiagIdxEmb s₀) ∈ _
    rw [p1DiagModForget_ent_emb]
    have hdeg : (p1DiagResDataUT R).deg (p1DiagIdxEmb s₀) = (p1DiagResDataUF R).deg s₀ := by
      cases s₀ <;> rfl
    rw [hdeg]
    exact (envMap (p1LocForgetU R)).map_grading _ _ (hx s₀)

private lemma p1DiagModForget_d (x : (TwistCol.module (p1DiagResDataUF R)).M) :
    (TwistCol.module (p1DiagResDataUT R)).d (p1DiagModForget R x) =
      p1DiagModForget R ((TwistCol.module (p1DiagResDataUF R)).d x) := by
  apply TwistCol.ent_ext; funext s
  rw [TwistCol.ent_d, p1DiagIdx_sum_split, p1DiagModForget_ent_pin, mul_zero, zero_add]
  cases h : p1DiagIdxSplit s with
  | none =>
    rw [p1DiagIdx_eq_pin_of_split h, p1DiagModForget_ent_pin, p1DiagModForget_ent_pin,
      map_zero, smul_zero, add_zero]
    refine Finset.sum_eq_zero fun r₀ _ ↦ ?_
    change (envMap (p1LocUHom R true)).toAlgebraHom
      ((p1DiagResData R).δ (.inr p1PinIdx) (p1DiagIdxEmb r₀)) * _ = 0
    rw [p1DiagRes_delta_pin_of_emb R r₀, map_zero, zero_mul]
  | some s₀ =>
    rw [p1DiagIdx_eq_emb_of_split h, p1DiagModForget_ent_emb, p1DiagModForget_ent_emb,
      TwistCol.ent_d, map_add, map_sum, map_zsmul, ← (envMap (p1LocForgetU R)).map_d]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun r₀ _ ↦ ?_) (by
      have hsgn : TwistCol.sgn (p1DiagResDataUT R) (p1DiagIdxEmb s₀) =
          TwistCol.sgn (p1DiagResDataUF R) s₀ := by cases s₀ <;> rfl
      rw [hsgn])
    rw [p1DiagModForget_ent_emb, map_mul (envMap (p1LocForgetU R)).toAlgebraHom]
    congr 1
    change (envMap (p1LocUHom R true)).toAlgebraHom
      ((p1DiagResData R).δ (p1DiagIdxEmb s₀) (p1DiagIdxEmb r₀)) = _
    rw [p1DiagRes_delta_forget R s₀ r₀, ← envMap_p1LocForgetU_uF R]; rfl

private lemma p1DiagModForget_gen (s₀ : P1DiagIdxF) :
    p1DiagModForget R (TwistCol.gen (p1DiagResDataUF R) s₀) =
      TwistCol.gen (p1DiagResDataUT R) (p1DiagIdxEmb s₀) := by
  apply TwistCol.ent_ext; funext s
  rw [TwistCol.ent_gen]
  cases h : p1DiagIdxSplit s with
  | none =>
    rw [p1DiagIdx_eq_pin_of_split h, p1DiagModForget_ent_pin,
      Pi.single_eq_of_ne (fun hc ↦ by cases s₀ with | inl _ => cases hc | inr α => exact p1ArrowEmb_ne_pin α (Sum.inr.inj hc).symm)]
  | some t₀ =>
    rw [p1DiagIdx_eq_emb_of_split h, p1DiagModForget_ent_emb, TwistCol.ent_gen]
    by_cases ht : t₀ = s₀
    · subst ht; rw [Pi.single_eq_same, Pi.single_eq_same]
      change (envMap (p1LocForgetU R)).toAlgebraHom ((envMap (p1LocUHom R false)).toAlgebraHom ((p1DiagResDataF R).f t₀)) = _
      rw [envMap_p1LocForgetU_uF R, ← p1DiagRes_f_forget R t₀]; rfl
    · rw [Pi.single_eq_of_ne ht, map_zero,
        Pi.single_eq_of_ne (fun hc ↦ ht (p1DiagIdxEmb_injective hc))]

private lemma p1DiagModForget_bimLMul (q : ℤ) (u : (p1LocU R false).A)
    (x : (TwistCol.module (p1DiagResDataUF R)).M) :
    p1DiagModForget R (bimLMul _ q u x) =
      bimLMul _ q ((p1LocForgetU R).toAlgebraHom u) (p1DiagModForget R x) := by
  induction u using DirectSum.Decomposition.inductionOn (p1LocU R false).grading with
  | zero => simp [bimLMul_zero_left, map_zero]
  | add u₁ u₂ h₁ h₂ => simp only [bimLMul_add_left, map_add, h₁, h₂]
  | @homogeneous p u =>
    rw [bimLMul_of_mem _ u.2, bimLMul_of_mem _ ((p1LocForgetU R).map_grading p u.1 u.2),
      map_zsmul, p1DiagModForget_smul, dlp_envMap_pt, map_one]

private lemma p1DiagModForget_bimRMul (x : (TwistCol.module (p1DiagResDataUF R)).M)
    (v : (p1LocU R false).A) :
    p1DiagModForget R (bimRMul _ x v) =
      bimRMul _ (p1DiagModForget R x) ((p1LocForgetU R).toAlgebraHom v) := by
  rw [bimRMul, bimRMul, p1DiagModForget_smul, dlp_envMap_pt, map_one]

/-- Push a `TwistBim` over `p1DiagResDataUF R` to `p1DiagResDataUT R` entrywise along
`p1DiagModForget R`. -/
private def p1TBForget {m : ℤ}
    (X : TwistBim (p1SuccDataU R false) (TwistCol.module (p1DiagResDataUF R)) m) :
    TwistBim (p1SuccDataU R true) (TwistCol.module (p1DiagResDataUT R)) m where
  val j l := p1DiagModForget R (X.val j l)
  mem j l := p1DiagModForget_mem R (X.mem j l)
  cut j l := by
    rw [← p1LocForgetU_succF R j, ← p1LocForgetU_succF R l, ← dlp_envMap_pt,
      ← p1DiagModForget_smul, X.cut]

private lemma p1TBForget_d {m : ℤ}
    (X : TwistBim (p1SuccDataU R false) (TwistCol.module (p1DiagResDataUF R)) m) :
    TwistBim.d (p1TBForget R X) = p1TBForget R (TwistBim.d X) := by
  refine TwistBim.ext fun j l ↦ ?_
  change _ = p1DiagModForget R _
  simp only [TwistBim.d, p1TBForget, map_sub, map_add, map_sum, map_zsmul,
    p1DiagModForget_bimLMul, p1DiagModForget_bimRMul, p1DiagModForget_d,
    p1LocForgetU_succDelta]
  rfl

private lemma p1TBForget_envActEntry {m : ℤ}
    (X : TwistBim (p1SuccDataU R false) (TwistCol.module (p1DiagResDataUF R)) m)
    (j l : SuccIdx) (e : (E (TwistEnd.dga (p1SuccDataU R false))).A) :
    p1DiagModForget R (TwistBim.envActEntry _ _ X j l e) =
      TwistBim.envActEntry _ _ (p1TBForget R X) j l ((envMap (p1SuccForgetHom R)).toAlgebraHom e) := by
  induction e using Env.induction_pt (TwistEnd.dga (p1SuccDataU R false)) with
  | h0 => simp [map_zero]
  | hadd e₁ e₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | hpt p q P Q hP hQ =>
    rw [dlp_envMap_pt, TwistBim.envActEntry_pt, TwistBim.envActEntry_pt,
      Env.tw_of_mem _ m hP, Env.tw_of_mem _ m ((p1SuccForgetHom R).map_grading p P hP)]
    simp_rw [map_sum, p1DiagModForget_bimRMul, p1DiagModForget_bimLMul, dlp_twistEnd_val_zsmul,
      map_zsmul]
    rfl

private lemma p1TBForget_lmul0 {m : ℤ}
    (X : TwistBim (p1SuccDataU R false) (TwistCol.module (p1DiagResDataUF R)) m)
    {P : (TwistEnd.dga (p1SuccDataU R false)).A}
    (hP : P ∈ (TwistEnd.dga (p1SuccDataU R false)).grading 0) :
    p1TBForget R (TwistBim.lmul0 _ _ hP X) =
      TwistBim.lmul0 _ _ ((p1SuccForgetHom R).map_grading 0 P hP) (p1TBForget R X) :=
  TwistBim.ext fun j l ↦ by
    dsimp only [p1TBForget, TwistBim.lmul0]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [p1DiagModForget_bimLMul]; rfl

private lemma p1TBForget_rmul0 {m : ℤ}
    (X : TwistBim (p1SuccDataU R false) (TwistCol.module (p1DiagResDataUF R)) m)
    {Q : (TwistEnd.dga (p1SuccDataU R false)).A}
    (hQ : Q ∈ (TwistEnd.dga (p1SuccDataU R false)).grading 0) :
    p1TBForget R (TwistBim.rmul0 _ _ X hQ) =
      TwistBim.rmul0 _ _ (p1TBForget R X) ((p1SuccForgetHom R).map_grading 0 Q hQ) :=
  TwistBim.ext fun j l ↦ by
    dsimp only [p1TBForget, TwistBim.rmul0]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [p1DiagModForget_bimRMul]; rfl

private lemma p1TBForget_single_gen (a b : SuccIdx) (s₀ : P1DiagIdxF) {m : ℤ}
    (hmF : TwistCol.gen (p1DiagResDataUF R) s₀ ∈
      (TwistCol.module (p1DiagResDataUF R)).grading (m + b.deg - a.deg))
    (hmT : TwistCol.gen (p1DiagResDataUT R) (p1DiagIdxEmb s₀) ∈
      (TwistCol.module (p1DiagResDataUT R)).grading (m + b.deg - a.deg)) :
    p1TBForget R (TwistBim.single (p1SuccDataU R false) (TwistCol.module (p1DiagResDataUF R)) a b
        (TwistCol.gen (p1DiagResDataUF R) s₀) hmF) =
      TwistBim.single (p1SuccDataU R true) (TwistCol.module (p1DiagResDataUT R)) a b
        (TwistCol.gen (p1DiagResDataUT R) (p1DiagIdxEmb s₀)) hmT :=
  TwistBim.ext fun j l ↦ by
    change p1DiagModForget R (if j = a ∧ l = b then _ else 0) = if j = a ∧ l = b then _ else 0
    split_ifs
    · rw [p1DiagModForget_smul, dlp_envMap_pt, p1LocForgetU_succF, p1LocForgetU_succF,
        p1DiagModForget_gen]
    · exact map_zero _

private lemma p1SuccRho_eta_val (j l : SuccIdx) :
    TwistEnd.val (p1SuccDataU R true) ((p1SuccRho R true).toAlgebraHom (aEta R)) j l =
      if j = .e ∧ l = .h then (p1LocUHom R true).toAlgebraHom (aEta R) else 0 := by
  change TwistEnd.val (p1SuccDataU R true)
      ((p1SuccHom R true).toAlgebraHom ((p1LocVHom R true).toAlgebraHom (aEta R))) j l = _
  rw [p1SuccHom_eta R]
  change (p1LocUHom R true).toAlgebraHom (sVal R (sSingle R .e .h (aEta R)) j l) = _
  rw [val_sSingle]
  split_ifs
  · simp [SuccIdx.base, aEta, pA]
  · exact map_zero _

private lemma p1_eta_mem : (aEta R : (p1Alg R true).A) ∈ (p1Alg R true).grading (-1) :=
  letI : Quiver.{0} (Fin 8) := p1DiagQuiver true
  @ofArrow_mem_gradeBy R _ (Fin 8) (p1DiagQuiver true) ℤ _ (p1QD R true).degree 5 4 p1PinIdx.2.2

private lemma p1_eta_d : (p1Alg R true).d (aEta R) = ag R - at_ R :=
  letI : Quiver.{0} (Fin 8) := p1DiagQuiver true
  liftDerivation_ofArrow R (p1QD R true).degree (p1QD R true).boundary
    (p1QD R true).boundary_right p1PinIdx.2.2

private lemma p1DiagRes_delta_eta_arr (β : P1Arrow) :
    (p1DiagResData R).δ (.inr β) (.inr p1PinIdx) =
      (if β = p1TIdx then pt (p1PinFD R).toDGA (eP1 R 4) (eP1 R 5) else 0) -
      (if β = p1GIdx then pt (p1PinFD R).toDGA (eP1 R 4) (eP1 R 5) else 0) := by
  change -@foxDeriv R _ 8 (p1DiagQuiver true) (p1QD R true)
      (fun i j ↦ inferInstanceAs (DecidableEq (P1DiagHom true i j))) β
      ((p1Alg R true).d (aEta R)) = _
  rw [p1_eta_d R, map_sub, neg_sub]
  change @foxDeriv R _ 8 (p1DiagQuiver true) (p1QD R true)
        (fun i j ↦ inferInstanceAs (DecidableEq (P1DiagHom true i j))) β
        (@ofArrow R (Fin 8) _ (p1DiagQuiver true) 5 4 p1TIdx.2.2) -
      @foxDeriv R _ 8 (p1DiagQuiver true) (p1QD R true)
        (fun i j ↦ inferInstanceAs (DecidableEq (P1DiagHom true i j))) β
        (@ofArrow R (Fin 8) _ (p1DiagQuiver true) 5 4 p1GIdx.2.2) = _
  rw [@foxDeriv_ofArrow R _ 8 (p1DiagQuiver true) (p1QD R true)
        (fun i j ↦ inferInstanceAs (DecidableEq (P1DiagHom true i j))),
      @foxDeriv_ofArrow R _ 8 (p1DiagQuiver true) (p1QD R true)
        (fun i j ↦ inferInstanceAs (DecidableEq (P1DiagHom true i j)))]
  rfl

private lemma p1DiagRes_delta_eta_vert (v : Fin 8) :
    (p1DiagResData R).δ (.inl v) (.inr p1PinIdx) =
      (if v = 4 then pt (p1PinFD R).toDGA (eP1 R 4) (aEta R) else 0) -
      (if v = 5 then pt (p1PinFD R).toDGA (aEta R) (eP1 R 5) else 0) := by
  change (if v = (4 : Fin 8) then pt (p1PinFD R).toDGA (eP1 R v) (aEta R) else 0) -
    (if v = (5 : Fin 8) then pt (p1PinFD R).toDGA (aEta R) (eP1 R v) else 0) = _
  refine congrArg₂ (· - ·) ?_ ?_
  · by_cases hv : v = 4
    · subst hv; rfl
    · rw [ite_eq_right hv, ite_eq_right hv]
  · by_cases hv : v = 5
    · subst hv; rfl
    · rw [ite_eq_right hv, ite_eq_right hv]

set_option maxHeartbeats 800000 in
private lemma exists_p1DiagLift_from (L : PartialLiftF R 5) :
    ∃ Ld : P1DiagLift R,
      (∀ s₀ : P1DiagIdxF, Ld.toLift.κ (p1DiagIdxEmb s₀) =
        TwistBim.castDeg (by cases s₀ <;> rfl) (p1TBForget R (L.κ s₀))) ∧
      (∀ j l : SuccIdx, (Ld.toLift.κ (.inr p1PinIdx)).val j l =
        if j = .e ∧ l = .h then TwistCol.gen (p1DiagResDataUT R) (.inr p1PinIdx) else 0) := by
  have hrank_lt : ∀ s₀ : P1DiagIdxF, p1DiagRankF s₀ < 5 := fun s₀ ↦ by
    rw [p1DiagRankF_eq]; have := p1DiagRank_le_four (p1DiagIdxEmb s₀); omega
  let data := p1SuccDataU R true
  let UT := TwistCol.module (p1DiagResDataUT R)
  let ρ := (p1SuccHom R true).comp (p1LocVHom R true)
  let T := p1DiagResData R
  let hρ_mem_e : ∀ v : Fin 8, ρ.toAlgebraHom ((p1PinFD R).idem v) ∈ (TwistEnd.dga data).grading 0 :=
    fun v ↦ ρ.map_grading 0 _ ((p1PinFD R).idem_deg0 v)
  let κPin : TwistBim data UT (T.deg (.inr p1PinIdx)) :=
    TwistBim.single data UT .e .h (TwistCol.gen (p1DiagResDataUT R) (.inr p1PinIdx))
      (dlp_gen_mem_eq (p1DiagResDataUT R) (.inr p1PinIdx)
        (by change T.deg (.inr p1PinIdx) = T.deg (.inr p1PinIdx) + 0 - 0; ring))
  have hfPin : (p1DiagResDataUT R).f (.inr p1PinIdx) = pt _ (data.f .e) (data.f .h) := by
    change (envMap (p1LocUHom R true)).toAlgebraHom (pt _ (eP1 R 4) (eP1 R 5)) = _
    rw [dlp_envMap_pt]; rfl
  have hf4 : (p1DiagResDataUT R).f (.inl 4) = pt _ (data.f .e) (data.f .e) := by
    change (envMap (p1LocUHom R true)).toAlgebraHom (pt _ (eP1 R 4) (eP1 R 4)) = _
    rw [dlp_envMap_pt]; rfl
  have hf5 : (p1DiagResDataUT R).f (.inl 5) = pt _ (data.f .h) (data.f .h) := by
    change (envMap (p1LocUHom R true)).toAlgebraHom (pt _ (eP1 R 5) (eP1 R 5)) = _
    rw [dlp_envMap_pt]; rfl
  have hfT : (p1DiagResDataUT R).f (.inr p1TIdx) = pt _ (data.f .e) (data.f .h) := by
    change (envMap (p1LocUHom R true)).toAlgebraHom (pt _ (eP1 R 4) (eP1 R 5)) = _
    rw [dlp_envMap_pt]; rfl
  have hfG : (p1DiagResDataUT R).f (.inr p1GIdx) = pt _ (data.f .e) (data.f .h) := by
    change (envMap (p1LocUHom R true)).toAlgebraHom (pt _ (eP1 R 4) (eP1 R 5)) = _
    rw [dlp_envMap_pt]; rfl
  let κ : ∀ s : P1DiagIdx, TwistBim data UT (T.deg s) := fun s ↦
    match h : p1DiagIdxSplit s with
    | none => TwistBim.castDeg (by rw [p1DiagIdx_eq_pin_of_split h]) κPin
    | some s₀ => TwistBim.castDeg (by
        rw [p1DiagIdx_eq_emb_of_split h]; cases s₀ <;> rfl) (p1TBForget R (L.κ s₀))
  have hκ_emb : ∀ s₀ : P1DiagIdxF, κ (p1DiagIdxEmb s₀) =
      TwistBim.castDeg (by cases s₀ <;> rfl) (p1TBForget R (L.κ s₀)) := fun s₀ ↦ by
    dsimp only [κ]; split
    · rename_i h; rw [p1DiagIdxSplit_emb] at h; cases h
    · rename_i t₀ h; rw [p1DiagIdxSplit_emb] at h; injection h with h; subst h; rfl
  have hκ_pin : κ (.inr p1PinIdx) = κPin := by
    dsimp only [κ]; split
    · rfl
    · rename_i _ h; cases h
  have hκ4 : κ (.inl 4) = TwistBim.single data UT .e .e
      (TwistCol.gen (p1DiagResDataUT R) (.inl 4))
      (dlp_gen_mem_eq (p1DiagResDataUT R) (.inl 4) rfl) := by
    have h := hκ_emb (.inl 4)
    change κ (.inl 4) = p1TBForget R (L.κ (.inl 4)) at h
    rw [h, (L.fix4 (by omega)).1]
    exact p1TBForget_single_gen R .e .e (.inl 4) _ _
  have hκ5 : κ (.inl 5) = TwistBim.single data UT .h .h
      (TwistCol.gen (p1DiagResDataUT R) (.inl 5))
      (dlp_gen_mem_eq (p1DiagResDataUT R) (.inl 5) rfl) := by
    have h := hκ_emb (.inl 5)
    change κ (.inl 5) = p1TBForget R (L.κ (.inl 5)) at h
    rw [h, (L.fix5 (by omega)).1]
    exact p1TBForget_single_gen R .h .h (.inl 5) _ _
  have hκT : κ (.inr p1TIdx) = TwistBim.single data UT .e .h
      (TwistCol.gen (p1DiagResDataUT R) (.inr p1TIdx))
      (dlp_gen_mem_eq (p1DiagResDataUT R) (.inr p1TIdx) rfl) := by
    have h := hκ_emb (.inr p1TIdxF)
    change κ (.inr p1TIdx) = p1TBForget R (L.κ (.inr p1TIdxF)) at h
    rw [h, (L.fixT (by omega)).1]
    exact p1TBForget_single_gen R .e .h (.inr p1TIdxF) _ _
  have hκG : κ (.inr p1GIdx) = TwistBim.single data UT .e .h
      (TwistCol.gen (p1DiagResDataUT R) (.inr p1GIdx))
      (dlp_gen_mem_eq (p1DiagResDataUT R) (.inr p1GIdx) rfl) := by
    have h := hκ_emb (.inr p1GIdxF)
    change κ (.inr p1GIdx) = p1TBForget R (L.κ (.inr p1GIdxF)) at h
    rw [h, (L.fixG (by omega)).1]
    exact p1TBForget_single_gen R .e .h (.inr p1GIdxF) _ _
  have hcast_d : ∀ {a b : ℤ} (h : a = b) (X : TwistBim data UT a) (j l : SuccIdx),
      (TwistBim.d (TwistBim.castDeg h X)).val j l = (TwistBim.d X).val j l := by
    rintro a _ rfl X j l; rfl
  have hκPin_val : ∀ j l, κPin.val j l =
      if j = .e ∧ l = .h then TwistCol.gen (p1DiagResDataUT R) (.inr p1PinIdx) else 0 :=
    tb_single_eh_val_gen R (withPin := true) (p1DiagResDataUT R) .e .h (.inr p1PinIdx) hfPin _
  have hρ_idem_forget : ∀ v : Fin 8,
      ρ.toAlgebraHom ((p1PinFD R).idem v) =
        (p1SuccForgetHom R).toAlgebraHom ((p1SuccRho R false).toAlgebraHom (eP1 R v)) := fun v ↦ by
    change (p1SuccRho R true).toAlgebraHom (eP1 R v) = _
    rw [← p1ForgetAlgHom_eP1 R v]
    exact p1SuccRho_forget R (eP1 R v)
  have hκ_eta : ∀ (s : P1DiagIdx) (j l : SuccIdx),
      TwistCol.ent (p1DiagResDataUT R) ((κ s).val j l) (.inr p1PinIdx) =
        if s = .inr p1PinIdx ∧ j = .e ∧ l = .h then (p1DiagResDataUT R).f (.inr p1PinIdx) else 0 := fun s j l ↦ by
    cases h : p1DiagIdxSplit s with
    | none =>
      have hs := p1DiagIdx_eq_pin_of_split h
      subst hs
      rw [show (κ (.inr p1PinIdx)).val j l = κPin.val j l from congrArg (fun Z ↦ Z.val j l) hκ_pin,
        hκPin_val j l]
      by_cases hjl : j = .e ∧ l = .h
      · rw [ite_eq_left hjl, ite_eq_left ⟨rfl, hjl⟩, TwistCol.ent_gen, Pi.single_eq_same]
      · rw [ite_eq_right hjl, ite_eq_right (fun hh ↦ hjl hh.2)]; rfl
    | some s₀ =>
      have hs := p1DiagIdx_eq_emb_of_split h
      subst hs
      have hval : (κ (p1DiagIdxEmb s₀)).val j l = p1DiagModForget R ((L.κ s₀).val j l) := by
        rw [hκ_emb s₀]; rfl
      rw [hval, p1DiagModForget_ent_pin,
        ite_eq_right (fun hh ↦ by
          have := hh.1
          cases s₀ with
          | inl _ => cases this
          | inr α => exact p1ArrowEmb_ne_pin α (Sum.inr.inj this))]
  refine ⟨{
    toLift :=
      { κ := κ
        κ_left := fun s ↦ by
          cases h : p1DiagIdxSplit s with
          | none =>
            rw [p1DiagIdx_eq_pin_of_split h, hκ_pin]
            refine TwistBim.ext fun j l ↦ ?_
            dsimp only [TwistBim.lmul0]
            have hL : ∀ j i, TwistEnd.val data (ρ.toAlgebraHom ((p1PinFD R).idem (p1DiagLeftV (.inr p1PinIdx)))) j i =
                if j = .e ∧ i = .e then data.f .e else 0 := p1SuccRho_e4 R
            change ∑ i : SuccIdx, bimLMul UT (T.deg (.inr p1PinIdx) + data.deg l - data.deg i)
                (TwistEnd.val data (ρ.toAlgebraHom ((p1PinFD R).idem (p1DiagLeftV (.inr p1PinIdx)))) j i)
                (κPin.val i l) = κPin.val j l
            rw [Finset.sum_congr rfl fun i _ ↦ congrArg₂ (bimLMul UT _) (hL j i) (hκPin_val i l), hκPin_val]
            rw [Finset.sum_eq_single .e (fun i _ hi ↦ by
              rw [ite_eq_right (fun hh ↦ hi hh.2), bimLMul_zero_left]) (by simp)]
            by_cases hjl : j = .e ∧ l = .h
            · rcases hjl with ⟨rfl, rfl⟩
              rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left ⟨rfl, rfl⟩]
              have hc := κPin.cut_left (T.deg (.inr p1PinIdx) + 0 - 0) .e .h
              rw [hκPin_val, ite_eq_left ⟨rfl, rfl⟩] at hc; exact hc
            · rw [ite_eq_right (show ¬(j = SuccIdx.e ∧ l = SuccIdx.h) from hjl)]
              by_cases hj : j = SuccIdx.e
              · rw [ite_eq_right (show ¬(SuccIdx.e = SuccIdx.e ∧ l = SuccIdx.h) from fun hh ↦ hjl ⟨hj, hh.2⟩), bimLMul_zero_right]
              · rw [ite_eq_right (show ¬(j = SuccIdx.e ∧ SuccIdx.e = SuccIdx.e) from fun hh ↦ hj hh.1), bimLMul_zero_left]
          | some s₀ =>
            rw [p1DiagIdx_eq_emb_of_split h, hκ_emb]
            refine TwistBim.ext fun j l ↦ ?_
            have hv : p1DiagLeftV (p1DiagIdxEmb s₀) = p1DiagLeftVF s₀ := by cases s₀ <;> rfl
            have hdeg : (p1DiagResDataF R).deg s₀ = T.deg (p1DiagIdxEmb s₀) := by cases s₀ <;> rfl
            have hc := congrArg (fun z ↦ z.val j l) (p1TBForget_lmul0 R (L.κ s₀)
              ((p1SuccRho R false).map_grading 0 _ (p1_e_mem R (p1DiagLeftVF s₀))))
            rw [L.κ_left s₀ (hrank_lt s₀)] at hc
            dsimp only [TwistBim.lmul0, TwistBim.castDeg] at hc ⊢
            refine (Finset.sum_congr rfl fun i _ ↦ by
              congr 1
              · rw [hdeg]
              · exact congrArg (fun M ↦ TwistEnd.val data M j i)
                  ((congrArg (fun v ↦ ρ.toAlgebraHom ((p1PinFD R).idem v)) hv).trans (hρ_idem_forget _))).trans hc.symm
        κ_right := fun s ↦ by
          cases h : p1DiagIdxSplit s with
          | none =>
            rw [p1DiagIdx_eq_pin_of_split h, hκ_pin]
            refine TwistBim.ext fun j l ↦ ?_
            dsimp only [TwistBim.rmul0]
            have hR : ∀ i l, TwistEnd.val data (ρ.toAlgebraHom ((p1PinFD R).idem (p1DiagRightV (.inr p1PinIdx)))) i l =
                if i = .h ∧ l = .h then data.f .h else 0 := p1SuccRho_e5 R
            change ∑ i : SuccIdx, bimRMul UT (κPin.val j i)
                (TwistEnd.val data (ρ.toAlgebraHom ((p1PinFD R).idem (p1DiagRightV (.inr p1PinIdx)))) i l) = κPin.val j l
            rw [Finset.sum_congr rfl fun i _ ↦ congrArg₂ (bimRMul UT) (hκPin_val j i) (hR i l), hκPin_val]
            rw [Finset.sum_eq_single .h (fun i _ hi ↦ by
              rw [ite_eq_right (show ¬(i = .h ∧ l = .h) from fun hh ↦ hi hh.1), bimRMul_zero_right]) (by simp)]
            by_cases hjl : j = SuccIdx.e ∧ l = SuccIdx.h
            · rcases hjl with ⟨rfl, rfl⟩
              rw [ite_eq_left (⟨rfl, rfl⟩ : SuccIdx.e = SuccIdx.e ∧ SuccIdx.h = SuccIdx.h),
                ite_eq_left (⟨rfl, rfl⟩ : SuccIdx.h = SuccIdx.h ∧ SuccIdx.h = SuccIdx.h)]
              have hc := κPin.cut_right .e .h
              rw [hκPin_val, ite_eq_left (⟨rfl, rfl⟩ : SuccIdx.e = SuccIdx.e ∧ SuccIdx.h = SuccIdx.h)] at hc; exact hc
            · rw [ite_eq_right (show ¬(j = SuccIdx.e ∧ l = SuccIdx.h) from hjl)]
              by_cases hl : l = SuccIdx.h
              · rw [ite_eq_right (show ¬(j = SuccIdx.e ∧ SuccIdx.h = SuccIdx.h) from fun hh ↦ hjl ⟨hh.1, hl⟩), bimRMul_zero_left]
              · rw [ite_eq_right (show ¬(SuccIdx.h = SuccIdx.h ∧ l = SuccIdx.h) from fun hh ↦ hl hh.2), bimRMul_zero_right]
          | some s₀ =>
            rw [p1DiagIdx_eq_emb_of_split h, hκ_emb]
            refine TwistBim.ext fun j l ↦ ?_
            have hv : p1DiagRightV (p1DiagIdxEmb s₀) = p1DiagRightVF s₀ := by cases s₀ <;> rfl
            have hc := congrArg (fun z ↦ z.val j l) (p1TBForget_rmul0 R (L.κ s₀)
              ((p1SuccRho R false).map_grading 0 _ (p1_e_mem R (p1DiagRightVF s₀))))
            rw [L.κ_right s₀ (hrank_lt s₀)] at hc
            dsimp only [TwistBim.rmul0, TwistBim.castDeg] at hc ⊢
            refine (Finset.sum_congr rfl fun i _ ↦ congrArg (bimRMul UT _)
              (congrArg (fun M ↦ TwistEnd.val data M i l)
                ((congrArg (fun v ↦ ρ.toAlgebraHom ((p1PinFD R).idem v)) hv).trans (hρ_idem_forget _)))).trans hc.symm
        κ_d := fun s j l ↦ by
          cases h : p1DiagIdxSplit s with
          | none =>
            rw [p1DiagIdx_eq_pin_of_split h, hκ_pin,
              tb_single_eh_d R UT .e .h _ _ rfl (p1SuccDeltaU_e_h R).1 (p1SuccDeltaU_e_h R).2.2.2
                (by rw [← hfPin]; exact (TwistCol.basis _).gen_f _),
              TwistCol.d_gen, Fintype.sum_sum_type, Fintype.sum_sum_type]
            have hδ_v : ∀ v : Fin 8, T.δ (.inl v) (.inr p1PinIdx) =
                (if v = 4 then pt (p1PinFD R).toDGA (eP1 R 4) (aEta R) else 0) -
                (if v = 5 then pt (p1PinFD R).toDGA (aEta R) (eP1 R 5) else 0) :=
              p1DiagRes_delta_eta_vert R
            have hLHS_v : ∑ v : Fin 8, op ((p1DiagResDataUT R).δ (.inl v) (.inr p1PinIdx)) •
                TwistCol.gen (p1DiagResDataUT R) (.inl v) =
                op (pt _ (data.f .e) ((p1LocUHom R true).toAlgebraHom (aEta R))) •
                  TwistCol.gen (p1DiagResDataUT R) (.inl 4) -
                op (pt _ ((p1LocUHom R true).toAlgebraHom (aEta R)) (data.f .h)) •
                  TwistCol.gen (p1DiagResDataUT R) (.inl 5) := by
              have hv : ∀ v : Fin 8, op ((p1DiagResDataUT R).δ (.inl v) (.inr p1PinIdx)) •
                  TwistCol.gen (p1DiagResDataUT R) (.inl v) =
                  (if v = 4 then op (pt (p1LocU R true) (data.f .e) ((p1LocUHom R true).toAlgebraHom (aEta R))) •
                      TwistCol.gen (p1DiagResDataUT R) (.inl 4) else 0) -
                  (if v = 5 then op (pt (p1LocU R true) ((p1LocUHom R true).toAlgebraHom (aEta R)) (data.f .h)) •
                      TwistCol.gen (p1DiagResDataUT R) (.inl 5) else 0) := fun v ↦ by
                change op ((envMap (p1LocUHom R true)).toAlgebraHom (T.δ (.inl v) (.inr p1PinIdx))) • _ = _
                rw [hδ_v v, map_sub, MulOpposite.op_sub, sub_smul]
                refine congrArg₂ (· - ·) ?_ ?_
                · by_cases h4 : v = 4
                  · subst h4; rw [ite_eq_left rfl, ite_eq_left rfl]
                    congr 1; exact congrArg op (dlp_envMap_pt (p1LocUHom R true) _ _)
                  · rw [ite_eq_right h4, ite_eq_right h4, map_zero, op_zero, zero_smul]
                · by_cases h5 : v = 5
                  · subst h5; rw [ite_eq_left rfl, ite_eq_left rfl]
                    congr 1; exact congrArg op (dlp_envMap_pt (p1LocUHom R true) _ _)
                  · rw [ite_eq_right h5, ite_eq_right h5, map_zero, op_zero, zero_smul]
              rw [Finset.sum_congr rfl fun v _ ↦ hv v, Finset.sum_sub_distrib,
              Finset.sum_ite_eq', Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _),
              ite_eq_left (Finset.mem_univ _)]
            have hLHS_a : ∑ β : P1Arrow, op ((p1DiagResDataUT R).δ (.inr β) (.inr p1PinIdx)) •
                TwistCol.gen (p1DiagResDataUT R) (.inr β) =
                TwistCol.gen (p1DiagResDataUT R) (.inr p1TIdx) -
                TwistCol.gen (p1DiagResDataUT R) (.inr p1GIdx) := by
              have ha : ∀ β : P1Arrow, op ((p1DiagResDataUT R).δ (.inr β) (.inr p1PinIdx)) •
                  TwistCol.gen (p1DiagResDataUT R) (.inr β) =
                  (if β = p1TIdx then TwistCol.gen (p1DiagResDataUT R) (.inr p1TIdx) else 0) -
                  (if β = p1GIdx then TwistCol.gen (p1DiagResDataUT R) (.inr p1GIdx) else 0) := fun β ↦ by
                change op ((envMap (p1LocUHom R true)).toAlgebraHom (T.δ (.inr β) (.inr p1PinIdx))) • _ = _
                rw [p1DiagRes_delta_eta_arr R β, map_sub, MulOpposite.op_sub, sub_smul]
                refine congrArg₂ (· - ·) ?_ ?_
                · by_cases ht : β = p1TIdx
                  · subst ht; rw [ite_eq_left rfl, ite_eq_left rfl]
                    exact (TwistCol.basis (p1DiagResDataUT R)).gen_f (.inr p1TIdx)
                  · rw [ite_eq_right ht, ite_eq_right ht, map_zero, op_zero, zero_smul]
                · by_cases hg : β = p1GIdx
                  · subst hg; rw [ite_eq_left rfl, ite_eq_left rfl]
                    exact (TwistCol.basis (p1DiagResDataUT R)).gen_f (.inr p1GIdx)
                  · rw [ite_eq_right hg, ite_eq_right hg, map_zero, op_zero, zero_smul]
              rw [Finset.sum_congr rfl fun β _ ↦ ha β, Finset.sum_sub_distrib,
              Finset.sum_ite_eq', Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _),
              ite_eq_left (Finset.mem_univ _)]
            have h4v : ∀ j' l', (κ (.inl 4)).val j' l' =
                if j' = .e ∧ l' = .e then TwistCol.gen _ (.inl 4) else 0 := by
              rw [hκ4]; exact tb_single_eh_val_gen R (withPin := true) (p1DiagResDataUT R) .e .e (.inl 4) hf4 _
            have h5v : ∀ j' l', (κ (.inl 5)).val j' l' =
                if j' = .h ∧ l' = .h then TwistCol.gen _ (.inl 5) else 0 := by
              rw [hκ5]; exact tb_single_eh_val_gen R (withPin := true) (p1DiagResDataUT R) .h .h (.inl 5) hf5 _
            have hTv : ∀ j' l', (κ (.inr p1TIdx)).val j' l' =
                if j' = .e ∧ l' = .h then TwistCol.gen _ (.inr p1TIdx) else 0 := by
              rw [hκT]; exact tb_single_eh_val_gen R (withPin := true) (p1DiagResDataUT R) .e .h (.inr p1TIdx) hfT _
            have hGv : ∀ j' l', (κ (.inr p1GIdx)).val j' l' =
                if j' = .e ∧ l' = .h then TwistCol.gen _ (.inr p1GIdx) else 0 := by
              rw [hκG]; exact tb_single_eh_val_gen R (withPin := true) (p1DiagResDataUT R) .e .h (.inr p1GIdx) hfG _
            have hRHS_v : ∑ v : Fin 8, TwistBim.envActEntry data UT (κ (.inl v)) j l
                ((envMap ρ).toAlgebraHom (T.δ (.inl v) (.inr p1PinIdx))) =
                if j = .e ∧ l = .h then
                  op (pt _ (data.f .e) ((p1LocUHom R true).toAlgebraHom (aEta R))) •
                    TwistCol.gen (p1DiagResDataUT R) (.inl 4) -
                  op (pt _ ((p1LocUHom R true).toAlgebraHom (aEta R)) (data.f .h)) •
                    TwistCol.gen (p1DiagResDataUT R) (.inl 5)
                else 0 := by
              have hv : ∀ v : Fin 8, TwistBim.envActEntry data UT (κ (.inl v)) j l
                  ((envMap ρ).toAlgebraHom (T.δ (.inl v) (.inr p1PinIdx))) =
                  (if v = 4 then TwistBim.envActEntry data UT (κ (.inl 4)) j l
                      (pt (TwistEnd.dga data) (ρ.toAlgebraHom (eP1 R 4)) (ρ.toAlgebraHom (aEta R))) else 0) -
                  (if v = 5 then TwistBim.envActEntry data UT (κ (.inl 5)) j l
                      (pt (TwistEnd.dga data) (ρ.toAlgebraHom (aEta R)) (ρ.toAlgebraHom (eP1 R 5))) else 0) := fun v ↦ by
                rw [hδ_v v, map_sub, map_sub]
                refine congrArg₂ (· - ·) ?_ ?_
                · by_cases h4 : v = 4
                  · subst h4; rw [ite_eq_left rfl, ite_eq_left rfl]
                    exact congrArg (TwistBim.envActEntry data UT (κ (.inl 4)) j l) (dlp_envMap_pt ρ _ _)
                  · rw [ite_eq_right h4, ite_eq_right h4, map_zero, map_zero]
                · by_cases h5 : v = 5
                  · subst h5; rw [ite_eq_left rfl, ite_eq_left rfl]
                    exact congrArg (TwistBim.envActEntry data UT (κ (.inl 5)) j l) (dlp_envMap_pt ρ _ _)
                  · rw [ite_eq_right h5, ite_eq_right h5, map_zero, map_zero]
              rw [Finset.sum_congr rfl fun v _ ↦ hv v, Finset.sum_sub_distrib,
              Finset.sum_ite_eq', Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _),
              ite_eq_left (Finset.mem_univ _)]
              rw [tb_envActEntry_single_pt_eh R UT .e .e _ (κ (.inl 4)) h4v .e .h
                  (ρ.toAlgebraHom (eP1 R 4)) (ρ.toAlgebraHom (aEta R))
                  (hρ_mem_e 4) (data.f .e) ((p1LocUHom R true).toAlgebraHom (aEta R))
                  (by simpa using data.f_mem .e) (p1SuccRho_e4 R) (p1SuccRho_eta_val R) rfl rfl rfl,
                tb_envActEntry_single_pt_eh R UT .h .h _ (κ (.inl 5)) h5v .e .h
                  (ρ.toAlgebraHom (aEta R)) (ρ.toAlgebraHom (eP1 R 5))
                  (ρ.map_grading (-1) _ (p1_eta_mem R))
                  ((p1LocUHom R true).toAlgebraHom (aEta R)) (data.f .h)
                  (by simpa using (p1LocUHom R true).map_grading (-1) _ (p1_eta_mem R))
                  (p1SuccRho_eta_val R) (p1SuccRho_e5 R) rfl rfl rfl]
              split_ifs <;> simp
            have hRHS_a : ∑ β : P1Arrow, TwistBim.envActEntry data UT (κ (.inr β)) j l
                ((envMap ρ).toAlgebraHom (T.δ (.inr β) (.inr p1PinIdx))) =
                if j = .e ∧ l = .h then
                  TwistCol.gen (p1DiagResDataUT R) (.inr p1TIdx) -
                  TwistCol.gen (p1DiagResDataUT R) (.inr p1GIdx)
                else 0 := by
              have ha : ∀ β : P1Arrow, TwistBim.envActEntry data UT (κ (.inr β)) j l
                  ((envMap ρ).toAlgebraHom (T.δ (.inr β) (.inr p1PinIdx))) =
                  (if β = p1TIdx then TwistBim.envActEntry data UT (κ (.inr p1TIdx)) j l
                      (pt (TwistEnd.dga data) (ρ.toAlgebraHom (eP1 R 4)) (ρ.toAlgebraHom (eP1 R 5))) else 0) -
                  (if β = p1GIdx then TwistBim.envActEntry data UT (κ (.inr p1GIdx)) j l
                      (pt (TwistEnd.dga data) (ρ.toAlgebraHom (eP1 R 4)) (ρ.toAlgebraHom (eP1 R 5))) else 0) := fun β ↦ by
                rw [p1DiagRes_delta_eta_arr R β, map_sub, map_sub]
                refine congrArg₂ (· - ·) ?_ ?_
                · by_cases ht : β = p1TIdx
                  · subst ht; rw [ite_eq_left rfl, ite_eq_left rfl]
                    exact congrArg (TwistBim.envActEntry data UT (κ (.inr p1TIdx)) j l) (dlp_envMap_pt ρ _ _)
                  · rw [ite_eq_right ht, ite_eq_right ht, map_zero, map_zero]
                · by_cases hg : β = p1GIdx
                  · subst hg; rw [ite_eq_left rfl, ite_eq_left rfl]
                    exact congrArg (TwistBim.envActEntry data UT (κ (.inr p1GIdx)) j l) (dlp_envMap_pt ρ _ _)
                  · rw [ite_eq_right hg, ite_eq_right hg, map_zero, map_zero]
              rw [Finset.sum_congr rfl fun β _ ↦ ha β, Finset.sum_sub_distrib,
              Finset.sum_ite_eq', Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _),
              ite_eq_left (Finset.mem_univ _)]
              rw [tb_envActEntry_single_pt_eh R UT .e .h _ (κ (.inr p1TIdx)) hTv .e .h
                  (ρ.toAlgebraHom (eP1 R 4)) (ρ.toAlgebraHom (eP1 R 5))
                  (hρ_mem_e 4) (data.f .e) (data.f .h) (by simpa using data.f_mem .e)
                  (p1SuccRho_e4 R) (p1SuccRho_e5 R) rfl rfl rfl,
                tb_envActEntry_single_pt_eh R UT .e .h _ (κ (.inr p1GIdx)) hGv .e .h
                  (ρ.toAlgebraHom (eP1 R 4)) (ρ.toAlgebraHom (eP1 R 5))
                  (hρ_mem_e 4) (data.f .e) (data.f .h) (by simpa using data.f_mem .e)
                  (p1SuccRho_e4 R) (p1SuccRho_e5 R) rfl rfl rfl]
              have hgT : op (pt (p1LocU R true) (data.f .e) (data.f .h)) •
                  TwistCol.gen (p1DiagResDataUT R) (.inr p1TIdx) =
                  TwistCol.gen (p1DiagResDataUT R) (.inr p1TIdx) := by
                rw [← hfT]; exact (TwistCol.basis (p1DiagResDataUT R)).gen_f (.inr p1TIdx)
              have hgG : op (pt (p1LocU R true) (data.f .e) (data.f .h)) •
                  TwistCol.gen (p1DiagResDataUT R) (.inr p1GIdx) =
                  TwistCol.gen (p1DiagResDataUT R) (.inr p1GIdx) := by
                rw [← hfG]; exact (TwistCol.basis (p1DiagResDataUT R)).gen_f (.inr p1GIdx)
              rw [hgT, hgG]
              by_cases hjl : j = .e ∧ l = .h
              · rw [ite_eq_left hjl, ite_eq_left hjl, ite_eq_left hjl]
              · rw [ite_eq_right hjl, ite_eq_right hjl, ite_eq_right hjl, sub_self]
            rw [hLHS_v, hLHS_a]
            have hR_tot : (if j = .e ∧ l = .h then
                op (pt (p1LocU R true) (data.f .e) ((p1LocUHom R true).toAlgebraHom (aEta R))) •
                  TwistCol.gen (p1DiagResDataUT R) (.inl 4) -
                op (pt (p1LocU R true) ((p1LocUHom R true).toAlgebraHom (aEta R)) (data.f .h)) •
                  TwistCol.gen (p1DiagResDataUT R) (.inl 5) +
                (TwistCol.gen (p1DiagResDataUT R) (.inr p1TIdx) -
                  TwistCol.gen (p1DiagResDataUT R) (.inr p1GIdx))
              else 0) =
              (∑ v : Fin 8, TwistBim.envActEntry data UT (κ (.inl v)) j l
                  ((envMap ρ).toAlgebraHom (T.δ (.inl v) (.inr p1PinIdx)))) +
              (∑ β : P1Arrow, TwistBim.envActEntry data UT (κ (.inr β)) j l
                  ((envMap ρ).toAlgebraHom (T.δ (.inr β) (.inr p1PinIdx)))) := by
              rw [hRHS_v, hRHS_a]
              by_cases hjl : j = .e ∧ l = .h
              · rw [ite_eq_left hjl, ite_eq_left hjl, ite_eq_left hjl]
              · rw [ite_eq_right hjl, ite_eq_right hjl, ite_eq_right hjl, add_zero]
            refine Eq.trans hR_tot ?_
            refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun v _ ↦ ?_) (Finset.sum_congr rfl fun β _ ↦ ?_)
            · rfl
            · rfl
          | some s₀ =>
            rw [p1DiagIdx_eq_emb_of_split h, hκ_emb, hcast_d, p1TBForget_d,
              p1DiagIdx_sum_split, p1DiagRes_delta_pin_of_emb R s₀, map_zero, map_zero, zero_add]
            change p1DiagModForget R ((TwistBim.d (L.κ s₀)).val j l) = _
            rw [L.κ_d s₀ (hrank_lt s₀) j l, map_sum]
            refine Finset.sum_congr rfl fun r₀ _ ↦ ?_
            rw [hκ_emb r₀, tb_envActEntry_castDeg, p1DiagRes_delta_forget R r₀ s₀,
              p1TBForget_envActEntry]
            congr 1
            have hc : (envMap (p1SuccForgetHom R)).toAlgebraHom
                ((envMap (p1SuccRho R false)).toAlgebraHom ((p1DiagResDataF R).δ r₀ s₀)) =
                (envMap ρ).toAlgebraHom ((envMap (p1AlgForget R)).toAlgebraHom ((p1DiagResDataF R).δ r₀ s₀)) := by
              rw [← dlp_envMap_comp, ← dlp_envMap_comp]
              have hhom : (p1SuccForgetHom R).comp (p1SuccRho R false) = ρ.comp (p1AlgForget R) := by
                have halg : ((p1SuccForgetHom R).comp (p1SuccRho R false)).toAlgebraHom =
                    (ρ.comp (p1AlgForget R)).toAlgebraHom := AlgHom.ext fun x ↦ (p1SuccRho_forget R x).symm
                cases h1 : (p1SuccForgetHom R).comp (p1SuccRho R false)
                cases h2 : ρ.comp (p1AlgForget R)
                rw [h1, h2] at halg; dsimp only at halg; subst halg; rfl
              rw [hhom]
            exact hc }
    κ_vert5 := hκ5
    κ_vert4 := hκ4
    κ_eta_proj := hκ_eta }, hκ_emb, fun j l ↦ by
      rw [show (κ (.inr p1PinIdx)).val j l = κPin.val j l from congrArg (fun Z ↦ Z.val j l) hκ_pin]
      exact hκPin_val j l⟩

/-- **Existence of `P1DiagLift R`** over any commutative ring `R` (Proposition 4.8, Step 2a). -/
theorem exists_p1DiagLift : Nonempty (P1DiagLift R) :=
  let ⟨L⟩ := exists_partialLiftF_five R
  let ⟨Ld, _, _⟩ := exists_p1DiagLift_from R L
  ⟨Ld⟩

/-- Augmentation `TwistCol.module (p1DiagResDataUT R) ⟶ regΔ (p1LocU R true)`. -/
def p1DiagResAugT :
    TwistCol.module (p1DiagResDataUT R) ⟶ regΔ (p1LocU R true) :=
  letI : Quiver.{0} (Fin 8) := p1DiagQuiver true
  letI : ∀ i j : Fin 8, DecidableEq (i ⟶ j) :=
    fun i j ↦ inferInstanceAs (DecidableEq (P1DiagHom true i j))
  drinQuiverDiagAug (p1QD R true) (p1TestsU R true)

/-- `p1DiagResAugT R` is a quasi-isomorphism. -/
theorem p1DiagResAugT_quasiIso : DGMQuasiIso (p1DiagResAugT R) :=
  letI : Quiver.{0} (Fin 8) := p1DiagQuiver true
  letI : ∀ i j : Fin 8, DecidableEq (i ⟶ j) :=
    fun i j ↦ inferInstanceAs (DecidableEq (P1DiagHom true i j))
  drinQuiverDiag_aug_quasiIso (p1QD R true) (p1TestsU R true)

private def p1RegForget : (regΔ (p1LocU R false)).M →ₗ[R] (regΔ (p1LocU R true)).M where
  toFun x := (regToTensorEquiv (p1LocU R true)).symm
    ((p1LocForgetU R).toAlgebraHom (regToTensorEquiv (p1LocU R false) x))
  map_add' _ _ := by rw [map_add, map_add, map_add]
  map_smul' _ _ := by rw [map_smul, map_smul, map_smul]; rfl

private lemma p1RegForget_smul (e : (E (p1LocU R false)).A) (x : (regΔ (p1LocU R false)).M) :
    p1RegForget R (op e • x) = op ((envMap (p1LocForgetU R)).toAlgebraHom e) • p1RegForget R x := by
  induction e using Env.induction_pt (p1LocU R false) with
  | h0 =>
    rw [map_zero, MulOpposite.op_zero, zero_smul (M₀ := (E (p1LocU R false)).Aᵐᵒᵖ),
      map_zero, MulOpposite.op_zero, zero_smul (M₀ := (E (p1LocU R true)).Aᵐᵒᵖ)]
  | hadd e₁ e₂ h₁ h₂ => simp only [MulOpposite.op_add, add_smul, map_add, h₁, h₂]
  | hpt p q u v hu hv =>
    induction x using DirectSum.Decomposition.inductionOn (regΔ (p1LocU R false)).grading with
    | zero => simp [map_zero]
    | add x₁ x₂ h₁ h₂ => simp only [smul_add, map_add, h₁, h₂]
    | @homogeneous m x =>
      have hx : regToTensorEquiv (p1LocU R false) x.1 ∈ (p1LocU R false).grading m :=
        (regToTensorEquiv_mem (p1LocU R false)).mp x.2
      have hpt_act : ∀ (U : DifferentialGradedAlgebra.{0, 0} R) {u' v' : U.A}
          (hu' : u' ∈ U.grading p) (hv' : v' ∈ U.grading q) {y : (regΔ U).M} (hy : y ∈ (regΔ U).grading m),
          regToTensorEquiv U (op (pt U u' v') • y) =
            ((p * m).negOnePow : ℤ) • (u' * regToTensorEquiv U y * v') := fun U {u' v'} hu' hv' {y} hy ↦ by
        rw [show pt U u' v' = pt U u' 1 * pt U 1 v' from by
          rw [Env.pt_mul U hu' (SetLike.one_mem_graded U.grading) (SetLike.one_mem_graded U.grading) hv',
            zero_mul, zero_add, mul_zero, Int.negOnePow_zero, one_smul, one_mul, one_mul],
          op_mul, mul_smul]
        have hR := congrArg (regToTensorEquiv U) (regToTensor_right_smul U v' (op (pt U u' 1) • y))
        rw [LinearEquiv.apply_symm_apply] at hR
        have hR' : regToTensorEquiv U (op (pt U 1 v') • op (pt U u' 1) • y) =
            regToTensorEquiv U (op (pt U u' 1) • y) * v' := by
          simpa [Env.pt_def, Env.lo_one, GradedTensorProduct.tmul] using hR
        have hL := congrArg (regToTensorEquiv U) (regToTensor_left_smul U ⟨u', hu'⟩ ⟨y, hy⟩)
        rw [Units.smul_def, map_zsmul, LinearEquiv.apply_symm_apply] at hL
        have hL' : regToTensorEquiv U (op (pt U u' 1) • y) =
            ((p * m).negOnePow : ℤ) • (u' * regToTensorEquiv U y) := by
          simpa [Env.pt_def, Env.lo, GradedTensorProduct.tmul, Units.smul_def] using hL
        rw [hR', hL', smul_mul_assoc]
      apply (regToTensorEquiv (p1LocU R true)).injective
      rw [dlp_envMap_pt, hpt_act (p1LocU R true) ((p1LocForgetU R).map_grading p u hu)
        ((p1LocForgetU R).map_grading q v hv)
        (show p1RegForget R x.1 ∈ (regΔ (p1LocU R true)).grading m from
          regToTensorEquiv_symm_mem (p1LocU R true) ((p1LocForgetU R).map_grading m _ hx))]
      change (p1LocForgetU R).toAlgebraHom (regToTensorEquiv (p1LocU R false) (op (pt _ u v) • x.1)) = _
      rw [hpt_act (p1LocU R false) hu hv x.2, map_zsmul, map_mul, map_mul]
      dsimp only [p1RegForget, LinearMap.coe_mk, AddHom.coe_mk]
      rw [LinearEquiv.apply_symm_apply]

private def p1TBRegForget {m : ℤ}
    (X : TwistBim (p1SuccDataU R false) (regΔ (p1LocU R false)) m) :
    TwistBim (p1SuccDataU R true) (regΔ (p1LocU R true)) m where
  val j l := p1RegForget R (X.val j l)
  mem j l := regToTensorEquiv_symm_mem (p1LocU R true)
    ((p1LocForgetU R).map_grading _ _ ((regToTensorEquiv_mem (p1LocU R false)).mp (X.mem j l)))
  cut j l := by
    rw [← p1LocForgetU_succF R j, ← p1LocForgetU_succF R l, ← dlp_envMap_pt,
      ← p1RegForget_smul, X.cut]

private lemma p1RegForget_tw (q : ℤ) (u : (p1LocU R false).A) :
    (p1LocForgetU R).toAlgebraHom (Env.tw _ q u) = Env.tw _ q ((p1LocForgetU R).toAlgebraHom u) := by
  induction u using DirectSum.Decomposition.inductionOn (p1LocU R false).grading with
  | zero => simp [map_zero]
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | @homogeneous p u =>
    rw [Env.tw_of_mem _ q u.2, map_zsmul, Env.tw_of_mem _ q ((p1LocForgetU R).map_grading p u.1 u.2)]

private lemma p1TBRegForget_d {m : ℤ}
    (X : TwistBim (p1SuccDataU R false) (regΔ (p1LocU R false)) m) :
    TwistBim.d (p1TBRegForget R X) = p1TBRegForget R (TwistBim.d X) := by
  have hL : ∀ (q : ℤ) (u : (p1LocU R false).A) (x : (regΔ (p1LocU R false)).M),
      p1RegForget R (bimLMul _ q u x) = bimLMul _ q ((p1LocForgetU R).toAlgebraHom u) (p1RegForget R x) := fun q u x ↦ by
    rw [bimLMul, bimLMul, p1RegForget_smul, dlp_envMap_pt, map_one, p1RegForget_tw]
  have hR : ∀ (x : (regΔ (p1LocU R false)).M) (v : (p1LocU R false).A),
      p1RegForget R (bimRMul _ x v) = bimRMul _ (p1RegForget R x) ((p1LocForgetU R).toAlgebraHom v) := fun x v ↦ by
    rw [bimRMul, bimRMul, p1RegForget_smul, dlp_envMap_pt, map_one]
  have hd : ∀ (x : (regΔ (p1LocU R false)).M),
      p1RegForget R ((regΔ (p1LocU R false)).d x) = (regΔ (p1LocU R true)).d (p1RegForget R x) := fun x ↦ by
    apply (regToTensorEquiv (p1LocU R true)).injective
    dsimp only [p1RegForget, LinearMap.coe_mk, AddHom.coe_mk]
    rw [LinearEquiv.apply_symm_apply, regToTensorEquiv_d (p1LocU R false) x,
      show regToTensorEquiv (p1LocU R true) ((regΔ (p1LocU R true)).d _) = (p1LocU R true).d _ from
        (regToTensorEquiv_d (p1LocU R true) _).trans (congrArg _ (LinearEquiv.apply_symm_apply _ _)),
      (p1LocForgetU R).map_d]
  refine TwistBim.ext fun j l ↦ ?_
  change _ = p1RegForget R _
  simp only [TwistBim.d, p1TBRegForget, map_sub, map_add, map_sum, map_zsmul, hL, hR, hd,
    p1LocForgetU_succDelta]
  rfl

private lemma p1TBRegForget_envActEntry {m : ℤ}
    (X : TwistBim (p1SuccDataU R false) (regΔ (p1LocU R false)) m)
    (j l : SuccIdx) (e : (E (TwistEnd.dga (p1SuccDataU R false))).A) :
    p1RegForget R (TwistBim.envActEntry _ _ X j l e) =
      TwistBim.envActEntry _ _ (p1TBRegForget R X) j l ((envMap (p1SuccForgetHom R)).toAlgebraHom e) := by
  have hL : ∀ (q : ℤ) (u : (p1LocU R false).A) (x : (regΔ (p1LocU R false)).M),
      p1RegForget R (bimLMul _ q u x) = bimLMul _ q ((p1LocForgetU R).toAlgebraHom u) (p1RegForget R x) := fun q u x ↦ by
    rw [bimLMul, bimLMul, p1RegForget_smul, dlp_envMap_pt, map_one, p1RegForget_tw]
  have hR : ∀ (x : (regΔ (p1LocU R false)).M) (v : (p1LocU R false).A),
      p1RegForget R (bimRMul _ x v) = bimRMul _ (p1RegForget R x) ((p1LocForgetU R).toAlgebraHom v) := fun x v ↦ by
    rw [bimRMul, bimRMul, p1RegForget_smul, dlp_envMap_pt, map_one]
  induction e using Env.induction_pt (TwistEnd.dga (p1SuccDataU R false)) with
  | h0 => simp [map_zero, zero_smul]
  | hadd e₁ e₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | hpt p q P Q hP hQ =>
    rw [dlp_envMap_pt, TwistBim.envActEntry_pt, TwistBim.envActEntry_pt,
      Env.tw_of_mem _ m hP, Env.tw_of_mem _ m ((p1SuccForgetHom R).map_grading p P hP)]
    simp_rw [map_sum, hR, hL, dlp_twistEnd_val_zsmul, map_zsmul]
    rfl

private lemma p1RegForget_augF (x : (TwistCol.module (p1DiagResDataUF R)).M) :
    p1RegForget R ((p1DiagResAugF R).toFun x) = (p1DiagResAugT R).toFun (p1DiagModForget R x) := by
  apply (regToTensorEquiv (p1LocU R true)).injective
  dsimp only [p1RegForget, LinearMap.coe_mk, AddHom.coe_mk]
  rw [LinearEquiv.apply_symm_apply,
    show regToTensorEquiv (p1LocU R false) ((p1DiagResAugF R).toFun x) =
      ∑ v : Fin 8, envMult (p1LocU R false) (TwistCol.ent (p1DiagResDataUF R) x (.inl v)) from
      LinearEquiv.apply_symm_apply _ _,
    show regToTensorEquiv (p1LocU R true) ((p1DiagResAugT R).toFun (p1DiagModForget R x)) =
      ∑ v : Fin 8, envMult (p1LocU R true) (TwistCol.ent (p1DiagResDataUT R) (p1DiagModForget R x) (.inl v)) from
      LinearEquiv.apply_symm_apply _ _, map_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [show TwistCol.ent (p1DiagResDataUT R) (p1DiagModForget R x) (.inl v) =
      (envMap (p1LocForgetU R)).toAlgebraHom (TwistCol.ent (p1DiagResDataUF R) x (.inl v)) from
    p1DiagModForget_ent_emb R x (.inl v)]
  induction TwistCol.ent (p1DiagResDataUF R) x (.inl v) using Env.induction_pt (p1LocU R false) with
  | h0 => simp [map_zero, zero_smul]
  | hadd e₁ e₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | hpt _ _ a b _ _ => rw [dlp_envMap_pt, dlp_envMult_pt, dlp_envMult_pt, map_mul]

/-- **Existence of `P1DiagLift R` with its augmentation homotopy**, witnessing that
`TwistBim.map (p1DiagResAugT R) (Ld.toLift.κ s)` is homotopic to `regEquiv.symm (ρ e_v)` (and `0` on arrows). -/
theorem exists_p1DiagLift_with_homotopy :
    ∃ (Ld : P1DiagLift R)
      (h : ∀ s : P1DiagIdx, TwistBim (p1SuccDataU R true) (regΔ (p1LocU R true))
        ((p1DiagResData R).deg s - 1)),
      ∀ (s : P1DiagIdx) (j l : SuccIdx),
        (TwistBim.d (h s)).val j l =
          (match s with
            | .inl v => ((TwistBim.regEquiv (p1SuccDataU R true) 0).symm
                ⟨(p1SuccRho R true).toAlgebraHom ((p1PinFD R).idem v),
                  (p1SuccRho R true).map_grading 0 _ ((p1PinFD R).idem_deg0 v)⟩).val j l
            | .inr _ => 0)
          - (TwistBim.map (p1DiagResAugT R) (Ld.toLift.κ s)).val j l
          - ∑ r : P1DiagIdx, TwistBim.envActEntry (p1SuccDataU R true) (regΔ (p1LocU R true)) (h r) j l
              ((envMap (p1SuccRho R true)).toAlgebraHom ((p1DiagResData R).δ r s)) := by
  obtain ⟨L⟩ := exists_partialLiftF_five R
  obtain ⟨Ld, hκ_emb, hκ_pin⟩ := exists_p1DiagLift_from R L
  have hrank_lt : ∀ s₀ : P1DiagIdxF, p1DiagRankF s₀ < 5 := fun s₀ ↦ by
    rw [p1DiagRankF_eq]; have := p1DiagRank_le_four (p1DiagIdxEmb s₀); omega
  let h : ∀ s : P1DiagIdx, TwistBim (p1SuccDataU R true) (regΔ (p1LocU R true))
      ((p1DiagResData R).deg s - 1) := fun s ↦
    match hs : p1DiagIdxSplit s with
    | none => 0
    | some s₀ => TwistBim.castDeg (by rw [p1DiagIdx_eq_emb_of_split hs]; cases s₀ <;> rfl)
        (p1TBRegForget R (L.h s₀))
  have hh_emb : ∀ s₀ : P1DiagIdxF, h (p1DiagIdxEmb s₀) =
      TwistBim.castDeg (by cases s₀ <;> rfl) (p1TBRegForget R (L.h s₀)) := fun s₀ ↦ by
    dsimp only [h]; split
    · rename_i hs; rw [p1DiagIdxSplit_emb] at hs; cases hs
    · rename_i t₀ hs; rw [p1DiagIdxSplit_emb] at hs; injection hs with hs; subst hs; rfl
  have hh_pin : h (.inr p1PinIdx) = 0 := by dsimp only [h]; rfl
  have hh_val0 : ∀ (s : P1DiagIdx) (j l : SuccIdx),
      (∀ j' l', (h s).val j' l' = 0) → ∀ e,
        TwistBim.envActEntry (p1SuccDataU R true) (regΔ (p1LocU R true)) (h s) j l e = 0 := fun s j l h0 e ↦ by
    rw [show h s = 0 from TwistBim.ext h0]
    induction e using Env.induction_pt (TwistEnd.dga (p1SuccDataU R true)) with
    | h0 => simp [map_zero, zero_smul]
    | hadd e₁ e₂ h₁ h₂ => simp only [map_add, h₁, h₂, add_zero]
    | hpt _ _ _ _ _ _ =>
      rw [TwistBim.envActEntry_pt]
      exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
        change bimRMul _ (bimLMul _ _ _ 0) _ = 0
        rw [bimLMul_zero_right, bimRMul_zero_left]
  have hcast_d : ∀ {a b : ℤ} (hab : a = b) (X : TwistBim (p1SuccDataU R true) (regΔ (p1LocU R true)) a) (j l : SuccIdx),
      (TwistBim.d (TwistBim.castDeg hab X)).val j l = (TwistBim.d X).val j l := by rintro a _ rfl _ _ _; rfl
  refine ⟨Ld, h, fun s j l ↦ ?_⟩
  cases hs : p1DiagIdxSplit s with
  | none =>
    rw [p1DiagIdx_eq_pin_of_split hs, hh_pin]
    have haug_pin : (TwistBim.map (p1DiagResAugT R) (Ld.toLift.κ (.inr p1PinIdx))).val j l = 0 := by
      change (p1DiagResAugT R).toFun ((Ld.toLift.κ (.inr p1PinIdx)).val j l) = 0
      rw [hκ_pin j l]; split_ifs
      · apply (regToTensorEquiv (p1LocU R true)).injective
        rw [show regToTensorEquiv (p1LocU R true) ((p1DiagResAugT R).toFun (TwistCol.gen (p1DiagResDataUT R) (.inr p1PinIdx))) =
          ∑ v : Fin 8, envMult (p1LocU R true) (TwistCol.ent (p1DiagResDataUT R) (TwistCol.gen (p1DiagResDataUT R) (.inr p1PinIdx)) (.inl v)) from
          LinearEquiv.apply_symm_apply _ _, map_zero]
        exact Finset.sum_eq_zero fun v _ ↦ by rw [TwistCol.ent_gen, Pi.single_eq_of_ne Sum.inl_ne_inr, map_zero]
      · exact map_zero _
    have hsum_pin : ∑ r : P1DiagIdx, TwistBim.envActEntry (p1SuccDataU R true) (regΔ (p1LocU R true)) (h r) j l
        ((envMap (p1SuccRho R true)).toAlgebraHom ((p1DiagResData R).δ r (.inr p1PinIdx))) = 0 := by
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rcases r with v | β
      · by_cases h4 : v = 4
        · subst h4; exact hh_val0 (.inl 4) j l (fun j' l' ↦ by rw [show (.inl 4 : P1DiagIdx) = p1DiagIdxEmb (.inl 4) from rfl, hh_emb (.inl 4)]; dsimp only [TwistBim.castDeg, p1TBRegForget]; rw [(L.fix4 (by omega)).2]; exact map_zero _) _
        · by_cases h5 : v = 5
          · subst h5; exact hh_val0 (.inl 5) j l (fun j' l' ↦ by rw [show (.inl 5 : P1DiagIdx) = p1DiagIdxEmb (.inl 5) from rfl, hh_emb (.inl 5)]; dsimp only [TwistBim.castDeg, p1TBRegForget]; rw [(L.fix5 (by omega)).2]; exact map_zero _) _
          · rw [p1DiagRes_delta_eta_vert R v, ite_eq_right h4, ite_eq_right h5, sub_self, map_zero, map_zero]
      · by_cases ht : β = p1TIdx
        · subst ht; exact hh_val0 (.inr p1TIdx) j l (fun j' l' ↦ by rw [show (.inr p1TIdx : P1DiagIdx) = p1DiagIdxEmb (.inr p1TIdxF) from rfl, hh_emb (.inr p1TIdxF)]; dsimp only [TwistBim.castDeg, p1TBRegForget]; rw [(L.fixT (by omega)).2]; exact map_zero _) _
        · by_cases hg : β = p1GIdx
          · subst hg; exact hh_val0 (.inr p1GIdx) j l (fun j' l' ↦ by rw [show (.inr p1GIdx : P1DiagIdx) = p1DiagIdxEmb (.inr p1GIdxF) from rfl, hh_emb (.inr p1GIdxF)]; dsimp only [TwistBim.castDeg, p1TBRegForget]; rw [(L.fixG (by omega)).2]; exact map_zero _) _
          · rw [p1DiagRes_delta_eta_arr R β, ite_eq_right ht, ite_eq_right hg, sub_self, map_zero, map_zero]
    rw [haug_pin, hsum_pin, sub_zero, sub_zero]
    exact congrArg (fun Z : TwistBim (p1SuccDataU R true) (regΔ (p1LocU R true)) _ ↦ Z.val j l)
      (map_zero (TwistBim.dLin (data := p1SuccDataU R true) (M := regΔ (p1LocU R true)) _))
  | some s₀ =>
    rw [p1DiagIdx_eq_emb_of_split hs, hh_emb s₀, hcast_d, p1TBRegForget_d]
    change p1RegForget R ((TwistBim.d (L.h s₀)).val j l) = _
    rw [L.h_d s₀ (hrank_lt s₀) j l, map_sub, map_sub, map_sum]
    refine congrArg₂ (· - ·) (congrArg₂ (· - ·) ?_ ?_) ?_
    · cases s₀ with
      | inl v =>
        dsimp only [p1DiagIdxEmb, p1RegForget, TwistBim.regEquiv, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.coe_symm_mk]
        rw [LinearEquiv.apply_symm_apply]
        congr 1
        have := p1SuccRho_forget R (eP1 R v)
        rw [show (p1AlgForget R).toAlgebraHom (eP1 R v) = eP1 R v from p1ForgetAlgHom_eP1 R v] at this
        exact (congrArg (fun M ↦ TwistEnd.val (p1SuccDataU R true) M j l) this).symm
      | inr _ => exact map_zero _
    · change p1RegForget R ((p1DiagResAugF R).toFun ((L.κ s₀).val j l)) =
        (p1DiagResAugT R).toFun ((Ld.toLift.κ (p1DiagIdxEmb s₀)).val j l)
      rw [hκ_emb s₀]
      exact p1RegForget_augF R ((L.κ s₀).val j l)
    · rw [p1DiagIdx_sum_split, p1DiagRes_delta_pin_of_emb R s₀, map_zero, map_zero, zero_add]
      refine Finset.sum_congr rfl fun r₀ _ ↦ ?_
      rw [hh_emb r₀, tb_envActEntry_castDeg, p1DiagRes_delta_forget R r₀ s₀, p1TBRegForget_envActEntry]
      congr 1
      rw [← dlp_envMap_comp, ← dlp_envMap_comp]
      have hhom : (p1SuccForgetHom R).comp (p1SuccRho R false) = (p1SuccRho R true).comp (p1AlgForget R) := by
        have halg : ((p1SuccForgetHom R).comp (p1SuccRho R false)).toAlgebraHom =
            ((p1SuccRho R true).comp (p1AlgForget R)).toAlgebraHom := AlgHom.ext fun x ↦ (p1SuccRho_forget R x).symm
        cases h1 : (p1SuccForgetHom R).comp (p1SuccRho R false)
        cases h2 : (p1SuccRho R true).comp (p1AlgForget R)
        rw [h1, h2] at halg; dsimp only at halg; subst halg; rfl
      rw [hhom]

end PushAndPin

end IntegralARC.Crossing
