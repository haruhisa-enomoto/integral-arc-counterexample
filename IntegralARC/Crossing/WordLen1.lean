/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Crossing.Gr1Slice
public import IntegralARC.Crossing.Gr1Row
public import IntegralARC.Crossing.DiagLiftsQI
public import IntegralARC.Crossing.ExtendHullBase

/-! # The word-length-one part of the crossing successor is a quasi-isomorphism

The generators of the crossing bimodule are filtered by the eight blocks of the cone of
Construction 4.6. On each diagonal or dual block, the cone of the lift is a coordinate slice of the
cone of the one-coordinate lift of `ℳ` or `ℳ^∨`; on the three remaining blocks it is a single
elementary cell. All blocks are therefore acyclic.
-/

@[expose] public noncomputable section

namespace IntegralARC.Crossing

open CategoryTheory DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule
  DifferentialGraded.Bimodule MulOpposite IntegralARC.Lift IntegralARC.Kernel
  IntegralARC.Lift.FiniteDirectedDGA IntegralARC.Kernel.Env TauCeti
  IntegralARC.ProjectiveLine IntegralARC.PuncturedSquare
open scoped TensorProduct DirectSum BigOperators GradedTensorProduct

set_option backward.isDefEq.respectTransparency false

variable (R : Type) [CommRing R]

/-! ## The two coordinate slices -/

/-- The right-coordinate idempotent of `x : SuccIdx` in `psShuffleU R`. -/
def wlIdem (x : SuccIdx) : (psShuffleU R).A :=
  (psShuffleUInclR R).toAlgebraHom ((p1SuccDataU R true).f x)

lemma wlIdem_mem (x : SuccIdx) : wlIdem R x ∈ (psShuffleU R).grading 0 :=
  (psShuffleUInclR R).map_grading 0 _ ((p1SuccDataU R true).f_mem x)

lemma wlIdem_idem (x : SuccIdx) : wlIdem R x * wlIdem R x = wlIdem R x :=
  ((psShuffleUInclR R).toAlgebraHom.map_mul _ _).symm.trans
    (congrArg _ ((p1SuccDataU R true).f_idem x))

lemma wlIdem_d (x : SuccIdx) : (psShuffleU R).d (wlIdem R x) = 0 :=
  ((psShuffleUInclR R).map_d _).symm.trans
    ((congrArg _ ((p1SuccDataU R true).f_d x)).trans (map_zero _))

lemma wlIdem_comm (x : SuccIdx) (a : (p1LocU R true).A) :
    wlIdem R x * (psShuffleUInclL R).toAlgebraHom a = (psShuffleUInclL R).toAlgebraHom a * wlIdem R x := by
  induction a using DirectSum.Decomposition.inductionOn (p1LocU R true).grading with
  | zero => rw [map_zero, mul_zero, zero_mul]
  | add a b ha hb => rw [map_add, mul_add, add_mul, ha, hb]
  | @homogeneous m a =>
    have h := @shuffleInclL_comm_R R _ 8
      (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true))
      (p1DrinUData R) (p1DrinUIsPin R) (p1DrinU_pinFree R) m 0 a.1 ((p1SuccDataU R true).f x)
      a.2 ((p1SuccDataU R true).f_mem x) (Or.inr ((p1SuccDataU_pinFree R).1 x))
    rw [mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul] at h
    exact h

/-- The non-unital coordinate slice `a ↦ a ⊗ e_x`. -/
def wlSlice (x : SuccIdx) : NUHom (p1LocU R true) (psShuffleU R) :=
  NUHom.cut (psShuffleUInclL R) (wlIdem R x) (wlIdem_mem R x) (wlIdem_idem R x) (wlIdem_d R x)
    (wlIdem_comm R x)

lemma wlSlice_toLin (x : SuccIdx) (a : (p1LocU R true).A) :
    (wlSlice R x).toLin a = (psShuffleUInclL R).toAlgebraHom a * wlIdem R x := rfl

lemma succDelta_row (x : SuccIdx) (hx : x = .e ∨ x = .h) (j : SuccIdx) :
    (p1SuccDataU R true).δ x j = 0 := by
  change (p1LocUHom R true).toAlgebraHom (p1SuccDelta R true x j) = 0
  rcases hx with rfl | rfl <;> cases j <;> exact map_zero _

lemma succDelta_col (x : SuccIdx) (hx : x = .e ∨ x = .h) (j : SuccIdx) :
    (p1SuccDataU R true).δ j x = 0 := by
  change (p1LocUHom R true).toAlgebraHom (p1SuccDelta R true j x) = 0
  rcases hx with rfl | rfl <;> cases j <;> exact map_zero _

lemma psSuccData_delta (j i : SuccIdx × SuccIdx) : (psSuccDataU R).δ j i =
    (if j.2 = i.2 then ((j.2.deg * (i.1.deg - j.1.deg + 1)).negOnePow : ℤ) •
      ((psShuffleUInclL R).toAlgebraHom ((p1SuccDataU R true).δ j.1 i.1) * wlIdem R j.2) else 0) +
    (if j.1 = i.1 then ((j.1.deg).negOnePow : ℤ) •
      ((psShuffleUInclL R).toAlgebraHom ((p1SuccDataU R true).f j.1) *
        (psShuffleUInclR R).toAlgebraHom ((p1SuccDataU R true).δ j.2 i.2)) else 0) := by
  rcases j with ⟨j₁, j₂⟩; rcases i with ⟨i₁, i₂⟩
  change TwistCol.commProdDelta _ _ (j₁, j₂) (i₁, i₂) = _
  dsimp only [TwistCol.commProdDelta]
  congr 1
  · split_ifs with h <;> [subst h; rfl]; rfl
  · split_ifs with h <;> [subst h; rfl]; rfl

lemma mem_range_wl (x : SuccIdx) (a : SuccIdx × SuccIdx) :
    a ∈ Set.range (fun j : SuccIdx ↦ (j, x)) ↔ a.2 = x :=
  ⟨by rintro ⟨j, rfl⟩; rfl, fun h ↦ ⟨a.1, Prod.ext rfl h.symm⟩⟩

/-- The slice of contexts over `x ∈ {e, h}`. -/
def wlCtx (x : SuccIdx) (hx : x = .e ∨ x = .h) :
    (plusCtx (p1SuccDataU R true)).Slice (plusCtx (psSuccDataU R)) (wlSlice R x) (fun j ↦ (j, x)) :=
  have hdx : x.deg = 0 := by rcases hx with rfl | rfl <;> rfl
  MCtx.plusSlice (p1SuccDataU R true) (plusCtx (psSuccDataU R)) (plusFull (psSuccDataU R)).φq
    (plusFull (psSuccDataU R)).pφ (wlSlice R x) (fun j ↦ (j, x)) (fun _ _ h ↦ congrArg Prod.fst h)
    (fun j ↦ by change j.deg + x.deg = j.deg; rw [hdx, add_zero])
    (fun j ↦ rfl)
    (fun k j ↦ by
      rw [psSuccData_delta, succDelta_row R x hx]
      dsimp only
      rw [if_pos rfl, hdx, zero_mul, Int.negOnePow_zero, Units.val_one, one_smul, map_zero, mul_zero, smul_zero,
        ite_self, add_zero, wlSlice_toLin])
    (fun k j hk ↦ by
      rw [mem_range_wl] at hk
      rw [psSuccData_delta, succDelta_col R x hx, if_neg hk, map_zero, mul_zero, smul_zero, ite_self, add_zero])
    (fun k j hk ↦ by
      rw [mem_range_wl] at hk
      rw [psSuccData_delta, succDelta_row R x hx, if_neg (Ne.symm hk), map_zero, mul_zero, smul_zero, ite_self,
        add_zero])

/-- The slice of enveloping algebras `a ⊗ b ↦ (a ⊗ e) ⊗ (b ⊗ h)`. -/
abbrev wlEnv : NUHom (E (p1LocU R true)) (E (psShuffleU R)) := envNU (wlSlice R .e) (wlSlice R .h)

lemma p1Slice_apply (v : Fin 8) (r : (p1PinFD R).toDGA.A) : (p1Slice R v).toLinearMap r =
    (psIncl1 R).toAlgebraHom (r ᵍ⊗ₜ[R] (p1DiagFD R).idem (v : Fin (p1DiagFD R).numVertices) :
      (p1PinFD R).toDGA.grading ᵍ⊗[R] (p1DiagFD R).toDGA.grading) := rfl

lemma psShuffleUHom_slice (x : SuccIdx) (r : (p1PinFD R).toDGA.A) :
    (psShuffleUHom R).toAlgebraHom ((p1Slice R x.base).toLinearMap r) =
      (wlSlice R x).toLin ((p1LocUHom R true).toAlgebraHom r) := by
  rw [p1Slice_apply, psShuffleUHom_incl1_tmul]
  refine congrArg (_ * ·) (congrArg (psShuffleUInclR R).toAlgebraHom ?_)
  exact congrArg (p1LocUHom R true).toAlgebraHom (p1ForgetAlgHom_eP1 R x.base)

lemma p1SliceEnv_pt (r s : (p1PinFD R).toDGA.A) :
    (p1SliceEnv R).toLinearMap (pt (p1PinFD R).toDGA r s) =
      pt (puncturedSquareFD R).toDGA ((p1Slice R 4).toLinearMap r) ((p1Slice R 5).toLinearMap s) :=
  Env.liftE_pt _ _ r s

lemma wl_hψ (u : (E (p1PinFD R).toDGA).A) :
    (envMap (psShuffleUHom R)).toAlgebraHom ((p1SliceEnv R).toLinearMap u) =
      (wlEnv R).toLin ((envMap (p1DualLocU R)).toAlgebraHom u) := by
  induction u using Env.induction_pt (p1PinFD R).toDGA with
  | h0 => simp only [map_zero]
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hpt _ _ r s _ _ =>
    have h : (wlEnv R).toLin ((envMap (p1DualLocU R)).toAlgebraHom (pt (p1PinFD R).toDGA r s)) =
        pt (psShuffleU R) ((wlSlice R .e).toLin ((p1LocUHom R true).toAlgebraHom r))
          ((wlSlice R .h).toLin ((p1LocUHom R true).toAlgebraHom s)) :=
      (congrArg _ (envMap_pt (p1DualLocU R) r s)).trans (envNU_pt _ _ _ _)
    rw [p1SliceEnv_pt, envMap_pt, h]
    exact congrArg₂ (pt (psShuffleU R)) (psShuffleUHom_slice R .e r) (psShuffleUHom_slice R .h s)

lemma wl_hρ (u : (E (p1PinFD R).toDGA).A) :
    (MCtx.sliceEnv (wlCtx R .e (Or.inl rfl)) (wlCtx R .h (Or.inr rfl))).toLin
        ((plusCtx (p1SuccDataU R true)).henv.toLin ((envMap (p1DualRho R)).toAlgebraHom u)) =
      (plusCtx (psSuccDataU R)).henv.toLin
        ((envMap ((psSuccHom R).comp (psShuffleVHom R))).toAlgebraHom ((p1SliceEnv R).toLinearMap u)) := by
  induction u using Env.induction_pt (p1PinFD R).toDGA with
  | h0 => simp only [map_zero]
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hpt _ _ r s _ _ =>
    rw [p1SliceEnv_pt, envMap_pt, envMap_pt, envNU_pt, envNU_pt, envNU_pt]
    refine congrArg₂ (pt _) ?_ ?_
    · refine MCtx.Slice.hom (wlCtx R .e (Or.inl rfl)) _ _ (fun j l ↦ ?_) (fun a b h ↦ ?_)
      · exact (psSuccHom_e_h_slice R r (j, .e) (l, .e)).1.trans (if_pos ⟨rfl, rfl⟩)
      · refine (psSuccHom_e_h_slice R r a b).1.trans (if_neg fun hh ↦ ?_)
        simp only [mem_range_wl] at h
        exact h.elim (fun h ↦ h hh.1) (fun h ↦ h hh.2)
    · refine MCtx.Slice.hom (wlCtx R .h (Or.inr rfl)) _ _ (fun j l ↦ ?_) (fun a b h ↦ ?_)
      · exact (psSuccHom_e_h_slice R s (j, .h) (l, .h)).2.1.trans (if_pos ⟨rfl, rfl⟩)
      · refine (psSuccHom_e_h_slice R s a b).2.1.trans (if_neg fun hh ↦ ?_)
        simp only [mem_range_wl] at h
        exact h.elim (fun h ↦ h hh.1) (fun h ↦ h hh.2)

/-! ## The entries of the length-one lift -/

/-- The pushed-forward bimodule `K` over `psShuffleU R`. -/
abbrev wlK : TwistCol.Data (E (psShuffleU R)) CrossingKIdx :=
  TwistCol.push (envMap (psShuffleUHom R)) (crossingFreeExtData R).K

variable {R}

section Entries

variable (L : CrossingKLift R) (hL1 : IsLen1Lift L)

/-- The length-one lift attached to `L`. -/
abbrev wlLift :=
  gr1Lift (psShuffleVBasis R) (psShuffleUBasis R) (psShuffleVHom R) (fun v ↦ (psShuffleVBasis_idem R v).symm)
    (psShuffleUHom R) (fun v ↦ (psShuffleUBasis_idem R v).symm) (crossingFreeExtData R) (psSuccDataU R)
    (ρ₀ := psSuccHom R) (crossingSuccHomOf L) (crossingSuccHomOf_base L)
    (fun hx j i ↦ crossingSuccHomOf_len_le L hL1 hx j i) (fun v ↦ (puncturedSquareFD R).idem_deg0 v)

lemma wlLift_val (i : CrossingKIdx) (j l : SuccIdx × SuccIdx) (Z : (TwistCol.module (wlK R)).M)
    (hZ : genLin (psShuffleUBasis R) (crossingFreeExtDataU R) Z = TwistEnd.val (crossingSuccDataU R) (L.κ i) j l) :
    ((wlLift L hL1).κ i).val j l = Z := by
  refine genLin_injective (psShuffleUBasis R) (crossingFreeExtDataU R) ?_
  refine (genLin_gr1Gen (psShuffleVBasis R) (psShuffleUBasis R) (psShuffleVHom R) _ (psShuffleUHom R) _
    (crossingFreeExtData R) (psSuccDataU R) (crossingSuccHomOf L) i j l).trans ?_
  have h : TwistEnd.val (crossingSuccDataU R) ((crossingSuccHomOf L).toAlgebraHom (crossingGenV R i)) j l =
      genLin (psShuffleUBasis R) (crossingFreeExtDataU R) Z :=
    (congrArg (fun M ↦ TwistEnd.val (crossingSuccDataU R) M j l) (crossingSuccHomOf_gen L i)).trans hZ.symm
  exact (congrArg (proj1 (psShuffleUBasis R) (crossingFreeExtDataU R)) h).trans
    (proj1_genLin (psShuffleUBasis R) (crossingFreeExtDataU R) Z)

variable (R) in
/-- The column of `K` spanned by the entries of `x` on the block `emb`. -/
def wlCol (T : TwistCol.Data (E (p1PinFD R).toDGA) P1DiagIdx) (emb : P1DiagIdx → CrossingKIdx)
    (x : (TwistCol.module (TwistCol.push (envMap (p1DualLocU R)) T)).M) : (TwistCol.module (wlK R)).M :=
  ∑ t, colS (psShuffleUBasis R) (crossingFreeExtDataU R) (emb t)
    ((envMap (psShuffleUInclL R)).toAlgebraHom (TwistCol.ent (TwistCol.push (envMap (p1DualLocU R)) T) x t))

lemma genLin_wlCol (T : TwistCol.Data (E (p1PinFD R).toDGA) P1DiagIdx) (emb : P1DiagIdx → CrossingKIdx)
    (shift : ℤ) (hdeg : ∀ t, (p1ConeData R).deg (emb t) = T.deg t - shift)
    (x : (TwistCol.module (TwistCol.push (envMap (p1DualLocU R)) T)).M) :
    genLin (psShuffleUBasis R) (crossingFreeExtDataU R) (wlCol R T emb x) = evalP1Emb R T emb shift x := by
  refine (map_sum (genLin _ _) _ _).trans (Finset.sum_congr rfl fun t _ ↦ ?_)
  refine (genLin_single (psShuffleUBasis R) (crossingFreeExtDataU R) (emb t) _).trans ?_
  rw [← hdeg t, show crossingSuccInclUL R = (crossingShuffleUInclC R).comp (psShuffleUInclL R) from rfl,
    dlp_envMap_comp]
  rfl

lemma wlEnv_eq (u : (E (p1LocU R true)).A) : (wlEnv R).toLin u =
    pt (psShuffleU R) (wlIdem R .e) (wlIdem R .h) * (envMap (psShuffleUInclL R)).toAlgebraHom u := by
  induction u using Env.induction_pt (p1LocU R true) with
  | h0 => simp only [map_zero, mul_zero]
  | hadd a b ha hb => simp only [map_add, mul_add, ha, hb]
  | hpt _ _ r s _ _ =>
    rw [envNU_pt, envMap_pt, pt_mul_of_zero _ (wlIdem_mem R .e) (wlIdem_mem R .h), wlSlice_toLin, wlSlice_toLin,
      wlIdem_comm R .h]

/-- The entries of `wlCol` are obtained by slicing. -/
lemma ent_wlCol (T : TwistCol.Data (E (p1PinFD R).toDGA) P1DiagIdx) (emb : P1DiagIdx → CrossingKIdx)
    (hemb : Function.Injective emb) (hf : ∀ t, (p1ConeData R).f (emb t) = T.f t)
    (x : (TwistCol.module (TwistCol.push (envMap (p1DualLocU R)) T)).M) (t : P1DiagIdx) :
    TwistCol.ent (wlK R) (wlCol R T emb x) (emb t) =
      (wlEnv R).toLin (TwistCol.ent (TwistCol.push (envMap (p1DualLocU R)) T) x t) := by
  let v := TwistCol.ent (TwistCol.push (envMap (p1DualLocU R)) T) x t
  have h1 : TwistCol.ent (wlK R) (wlCol R T emb x) (emb t) =
      (wlK R).f (emb t) * (envMap (psShuffleUInclL R)).toAlgebraHom v := by
    rw [wlCol, TwistCol.ent_sum, Finset.sum_apply, Finset.sum_eq_single t]
    · exact (ent_single _ _ _).trans (if_pos rfl)
    · intro s _ hs
      exact (ent_single _ _ _).trans (if_neg (fun h ↦ hs (hemb h).symm))
    · simp
  have h2 : (wlK R).f (emb t) = (wlEnv R).toLin ((envMap (p1DualLocU R)).toAlgebraHom (T.f t)) := by
    rw [← wl_hψ, ← hf]; rfl
  have h3 : (envMap (p1DualLocU R)).toAlgebraHom (T.f t) * v = v := TwistCol.f_ent _ x t
  rw [h1, h2, wlEnv_eq, mul_assoc, ← map_mul, h3, ← wlEnv_eq]

lemma ent_wlCol_of_ne (T : TwistCol.Data (E (p1PinFD R).toDGA) P1DiagIdx) (emb : P1DiagIdx → CrossingKIdx)
    (x : (TwistCol.module (TwistCol.push (envMap (p1DualLocU R)) T)).M) (y : CrossingKIdx)
    (hy : ∀ t, emb t ≠ y) : TwistCol.ent (wlK R) (wlCol R T emb x) y = 0 := by
  rw [wlCol, TwistCol.ent_sum, Finset.sum_apply]
  exact Finset.sum_eq_zero fun t _ ↦ (ent_single _ _ _).trans (if_neg (hy t).symm)

/-- Entries of the length-one lift on a diagonal or dual block. -/
lemma wlLift_block (i : CrossingKIdx) (T : TwistCol.Data (E (p1PinFD R).toDGA) P1DiagIdx)
    (emb : P1DiagIdx → CrossingKIdx) (shift : ℤ) (hdeg : ∀ t, (p1ConeData R).deg (emb t) = T.deg t - shift)
    {m : ℤ} (X : TwistBim (p1SuccDataU R true) (TwistCol.module (TwistCol.push (envMap (p1DualLocU R)) T)) m)
    (hX : ∀ j l, TwistEnd.val (crossingSuccDataU R) (L.κ i) j l =
      if j.2 = .e ∧ l.2 = .h then
        ((shift * j.1.deg).negOnePow : ℤ) • evalP1Emb R T emb shift (X.val j.1 l.1) else 0)
    (j l : SuccIdx × SuccIdx) :
    ((wlLift L hL1).κ i).val j l =
      if j.2 = .e ∧ l.2 = .h then ((shift * j.1.deg).negOnePow : ℤ) • wlCol R T emb (X.val j.1 l.1) else 0 := by
  refine wlLift_val L hL1 i j l _ ?_
  rw [hX]
  split_ifs with h
  · rw [map_zsmul, genLin_wlCol T emb shift hdeg]
  · exact map_zero _

lemma succIdx_vert (x : SuccIdx) (hx : x = .e ∨ x = .h) (j : SuccIdx) : j.vert = x.base ↔ j = x := by
  rcases hx with rfl | rfl <;> cases j <;> simp [SuccIdx.vert, SuccIdx.base]

variable (R) in
lemma wlIdem_vert (a₁ a₂ : SuccIdx) (h₁ : a₁ = .e ∨ a₁ = .h) (h₂ : a₂ = .e ∨ a₂ = .h) (j l : SuccIdx × SuccIdx) :
    TwistEnd.val (psSuccDataU R) (((psSuccHom R).comp (psShuffleVHom R)).toAlgebraHom
        ((puncturedSquareFD R).idem (finProdFinEquiv (a₁.base, a₂.base)))) j l =
      if j = (a₁, a₂) ∧ l = (a₁, a₂) then (psSuccDataU R).f (a₁, a₂) else 0 := by
  rw [psSuccHom_idem]
  have hv : psSuccVert j = finProdFinEquiv (a₁.base, a₂.base) ↔ j = (a₁, a₂) := by
    rw [psSuccVert, finProdFinEquiv.apply_eq_iff_eq, Prod.ext_iff, Prod.ext_iff]
    exact and_congr (succIdx_vert a₁ h₁ j.1) (succIdx_vert a₂ h₂ j.2)
  by_cases h : j = (a₁, a₂)
  · subst h
    by_cases hl : l = (a₁, a₂)
    · subst hl; rw [if_pos ⟨rfl, hv.2 rfl⟩, if_pos ⟨rfl, rfl⟩]
    · rw [if_neg (fun hh ↦ hl hh.1.symm), if_neg (fun hh ↦ hl hh.2)]
  · rw [if_neg (fun hh ↦ h (hv.1 hh.2)), if_neg (fun hh ↦ h hh.1)]

variable (R) in
lemma wlK_f (y : CrossingKIdx) (a b : SuccIdx) (ha : crossingKLeft1 y = a.base) (hb : crossingKRight1 y = b.base) :
    (wlK R).f y = pt (psShuffleU R) ((psSuccDataU R).f (a, .e)) ((psSuccDataU R).f (b, .h)) := by
  change (envMap (psShuffleUHom R)).toAlgebraHom ((p1SliceEnv R).toLinearMap (pt (p1PinFD R).toDGA
    ((p1PinFD R).idem (crossingKLeft1 y)) ((p1PinFD R).idem (crossingKRight1 y)))) = _
  rw [ha, hb, p1SliceEnv_pt, envMap_pt]
  exact congrArg₂ (pt (psShuffleU R)) (psShuffleUHom_slice R .e _) (psShuffleUHom_slice R .h _)

variable (R) in
lemma crossingGenU_cut (y : CrossingKIdx) (a b : SuccIdx) (ha : crossingKLeft1 y = a.base)
    (hb : crossingKRight1 y = b.base) :
    (p1SuccDataCU R).f a * crossingGenU R y * (p1SuccDataCU R).f b = crossingGenU R y := by
  have hl := freeExtGen_left (psShuffleUBasis R) (crossingFreeExtDataU R) y
  have hr := freeExtGen_right (psShuffleUBasis R) (crossingFreeExtDataU R) y
  have hiL : (psShuffleUBasis R).idem (crossingKVertL y) = (psShuffleUInclL R).toAlgebraHom ((p1SuccDataU R true).f a) *
      wlIdem R .e := by
    rw [psShuffleUBasis_idem, crossingKVertL, ha]
    exact (congrArg _ (p1Slice_idem R 4 a.base).symm).trans (psShuffleUHom_slice R .e _)
  have hiR : (psShuffleUBasis R).idem (crossingKVertR y) = (psShuffleUInclL R).toAlgebraHom ((p1SuccDataU R true).f b) *
      wlIdem R .h := by
    rw [psShuffleUBasis_idem, crossingKVertR, hb]
    exact (congrArg _ (p1Slice_idem R 5 b.base).symm).trans (psShuffleUHom_slice R .h _)
  have hf : ∀ c, (psShuffleUInclL R).toAlgebraHom ((p1SuccDataU R true).f c) *
      (psShuffleUInclL R).toAlgebraHom ((p1SuccDataU R true).f c) =
        (psShuffleUInclL R).toAlgebraHom ((p1SuccDataU R true).f c) := fun c ↦ by
    rw [← map_mul, (p1SuccDataU R true).f_idem]
  let j := (crossingShuffleUInclC R).toAlgebraHom
  let uL := (psShuffleUInclL R).toAlgebraHom ((p1SuccDataU R true).f a)
  let uR := (psShuffleUInclL R).toAlgebraHom ((p1SuccDataU R true).f b)
  have hl' : j uL * crossingGenU R y = crossingGenU R y := by
    have h1 : j (uL * wlIdem R .e) * crossingGenU R y = crossingGenU R y := hiL ▸ hl
    calc j uL * crossingGenU R y = j uL * (j (uL * wlIdem R .e) * crossingGenU R y) := by rw [h1]
      _ = j (uL * uL * wlIdem R .e) * crossingGenU R y := by simp only [map_mul, mul_assoc]
      _ = _ := by rw [hf a, h1]
  have hr' : crossingGenU R y * j uR = crossingGenU R y := by
    have h1 : crossingGenU R y * j (uR * wlIdem R .h) = crossingGenU R y := hiR ▸ hr
    have h2 : uR * wlIdem R .h * uR = uR * wlIdem R .h := by
      rw [mul_assoc, wlIdem_comm, ← mul_assoc, hf b]
    calc crossingGenU R y * j uR = crossingGenU R y * j (uR * wlIdem R .h) * j uR := by rw [h1]
      _ = crossingGenU R y * j (uR * wlIdem R .h * uR) := by rw [map_mul j (uR * wlIdem R .h) uR, mul_assoc]
      _ = _ := by rw [h2, h1]
  exact (congrArg (· * j uR) hl').trans hr'

/-- Entries of the length-one lift on a single cell. -/
lemma wlLift_cell (y : CrossingKIdx) (a b : SuccIdx) (ha : crossingKLeft1 y = a.base)
    (hb : crossingKRight1 y = b.base)
    (hX : ∀ j l, TwistEnd.val (crossingSuccDataU R) (L.κ y) j l =
      if j.2 = .e ∧ l.2 = .h then
        TwistEnd.val (p1SuccDataCU R) (crossingSuccGenMat R a b (crossingGenU R y)) j.1 l.1 else 0)
    (j l : SuccIdx × SuccIdx) :
    ((wlLift L hL1).κ y).val j l =
      if j = (a, .e) ∧ l = (b, .h) then colS (psShuffleUBasis R) (crossingFreeExtDataU R) y 1 else 0 := by
  refine wlLift_val L hL1 y j l _ ?_
  rw [hX]
  have hgen : genLin (psShuffleUBasis R) (crossingFreeExtDataU R)
      (colS (psShuffleUBasis R) (crossingFreeExtDataU R) y 1) = crossingGenU R y := by
    refine (genLin_single (psShuffleUBasis R) (crossingFreeExtDataU R) y 1).trans ?_
    rw [map_one (envMap (freeExtIncl (psShuffleUBasis R) (crossingFreeExtDataU R))).toAlgebraHom, envAct_one]
  by_cases h : j = (a, .e) ∧ l = (b, .h)
  · obtain ⟨rfl, rfl⟩ := h
    rw [if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩, hgen]
    exact (crossingGenU_cut R y a b ha hb).symm.trans (if_pos ⟨rfl, rfl⟩).symm
  · rw [if_neg h, map_zero]
    split_ifs with h2
    · exact (if_neg (fun hh ↦ h ⟨Prod.ext hh.1 h2.1, Prod.ext hh.2 h2.2⟩)).symm
    · rfl

end Entries

/-! ## The blocks of the cone -/

/-- The block containing a generator. -/
def wlBlock : CrossingKIdx → ℕ
  | .yy => 0
  | .xy => 1
  | .b0 _ => 2
  | .b1 _ => 3
  | .b2 _ => 4
  | .b3 _ => 5
  | .b4 _ => 6
  | .b5 => 7

lemma wlBlock_le (s t : CrossingKIdx) (h : crossingKRank s < crossingKRank t) : wlBlock s ≤ wlBlock t := by
  have hr := p1DiagRank_le_four
  cases s <;> cases t <;> simp only [crossingKRank, wlBlock] at h ⊢ <;>
    first
    | omega
    | (rename_i i j; have h1 := hr i; have h2 := hr j; omega)
    | (rename_i i; have h1 := hr i; omega)

/-- The block label on the cone. -/
def wlLabel : CrossingKIdx ⊕ CrossingKIdx → ℕ := Sum.elim wlBlock wlBlock

/-- The index set of a block of the cone. -/
lemma exists_block_equiv (emb : P1DiagIdx → CrossingKIdx) (hemb : Function.Injective emb) (n : ℕ)
    (hn : ∀ i, wlBlock i = n ↔ i ∈ Set.range emb) :
    ∃ e : { i : CrossingKIdx ⊕ CrossingKIdx // wlLabel i = n } ≃ P1DiagIdx ⊕ P1DiagIdx,
      ∀ i, i.1 = Sum.map emb emb (e i) := by
  let g : P1DiagIdx ⊕ P1DiagIdx → { i : CrossingKIdx ⊕ CrossingKIdx // wlLabel i = n } :=
    fun x ↦ ⟨Sum.map emb emb x, by
      rcases x with t | t <;> exact (hn _).2 ⟨t, rfl⟩⟩
  have hg : Function.Bijective g := by
    refine ⟨fun x y h ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
    · exact Function.Injective.sumMap hemb hemb (congrArg Subtype.val h)
    · rcases i with i | i <;> obtain ⟨t, rfl⟩ := (hn i).1 hi
      · exact ⟨.inl t, rfl⟩
      · exact ⟨.inr t, rfl⟩
  exact ⟨(Equiv.ofBijective g hg).symm, fun i ↦
    (congrArg Subtype.val ((Equiv.ofBijective g hg).apply_symm_apply i)).symm⟩

/-- The lift attached to the one-coordinate lifts. -/
abbrev wlDiag (Ld : P1DiagLift R) (Lv : P1DiagDualLift R) : CrossingKLift R :=
  crossingKLiftOfP1 (crossingP1LiftOfDiag R Ld Lv)

section Assembly

variable (Ld : P1DiagLift R) (Lv : P1DiagDualLift R) (hL1 : IsLen1Lift (wlDiag Ld Lv))

/-- The cone of the length-one lift over the universal Morita context. -/
abbrev wlCone := TwistCol.cone ((plusCtx (psSuccDataU R)).liftCone (wlLift (wlDiag Ld Lv) hL1)
  (crossingFreeExtData R).f_eq)

/-- Entries of the lift outside the block vanish. -/
lemma wlLift_ent_zero (s t : CrossingKIdx) (hst : wlBlock t ≠ wlBlock s) (j l : SuccIdx × SuccIdx) :
    TwistCol.ent (wlK R) (((wlLift (wlDiag Ld Lv) hL1).κ s).val j l) t = 0 := by
  have hcell : ∀ (y : CrossingKIdx) (a b : SuccIdx), wlBlock t ≠ wlBlock y →
      (((wlLift (wlDiag Ld Lv) hL1).κ y).val j l =
        if j = (a, .e) ∧ l = (b, .h) then colS (psShuffleUBasis R) (crossingFreeExtDataU R) y 1 else 0) →
      TwistCol.ent (wlK R) (((wlLift (wlDiag Ld Lv) hL1).κ y).val j l) t = 0 := fun y a b hy h ↦ by
    rw [h]
    split_ifs
    · exact (ent_single _ _ _).trans (if_neg fun hh ↦ hy (congrArg wlBlock hh))
    · rfl
  have hblock : ∀ (i : CrossingKIdx) (T : TwistCol.Data (E (p1PinFD R).toDGA) P1DiagIdx)
      (emb : P1DiagIdx → CrossingKIdx) (c : ℤ)
      (x : (TwistCol.module (TwistCol.push (envMap (p1DualLocU R)) T)).M),
      (∀ u, emb u ≠ t) → (((wlLift (wlDiag Ld Lv) hL1).κ i).val j l =
        if j.2 = .e ∧ l.2 = .h then c • wlCol R T emb x else 0) →
      TwistCol.ent (wlK R) (((wlLift (wlDiag Ld Lv) hL1).κ i).val j l) t = 0 := fun i T emb c x hu h ↦ by
    rw [h]
    split_ifs
    · rw [TwistCol.ent_zsmul, Pi.smul_apply, ent_wlCol_of_ne T emb x t hu, smul_zero]
    · rfl
  have hne : ∀ {u : CrossingKIdx}, wlBlock u = wlBlock s → u ≠ t := fun hu h ↦ hst (h ▸ hu)
  cases s with
  | yy => exact hcell .yy .h .h hst (wlLift_cell _ hL1 .yy .h .h rfl rfl (fun _ _ ↦ rfl) j l)
  | xy => exact hcell .xy .e .h hst (wlLift_cell _ hL1 .xy .e .h rfl rfl (fun _ _ ↦ rfl) j l)
  | b5 => exact hcell .b5 .h .e hst (wlLift_cell _ hL1 .b5 .h .e rfl rfl (fun _ _ ↦ rfl) j l)
  | b0 s =>
    exact hblock _ _ .b0 _ _ (fun _ ↦ hne rfl)
      (wlLift_block _ hL1 (.b0 s) (p1DiagResDualData R) .b0 3 (fun _ ↦ rfl) (Lv.toLift.κ s) (fun _ _ ↦ rfl) j l)
  | b1 s =>
    exact hblock _ _ .b1 _ _ (fun _ ↦ hne rfl)
      (wlLift_block _ hL1 (.b1 s) (p1DiagResData R) .b1 0 (fun _ ↦ rfl) (Ld.toLift.κ s) (fun _ _ ↦ rfl) j l)
  | b2 s =>
    exact hblock _ _ .b2 _ _ (fun _ ↦ hne rfl)
      (wlLift_block _ hL1 (.b2 s) (p1DiagResDualData R) .b2 1 (fun _ ↦ rfl) (Lv.toLift.κ s) (fun _ _ ↦ rfl) j l)
  | b3 s =>
    exact hblock _ _ .b3 _ _ (fun _ ↦ hne rfl)
      (wlLift_block _ hL1 (.b3 s) (p1DiagResData R) .b3 (-2) (fun _ ↦ rfl) (Ld.toLift.κ s) (fun _ _ ↦ rfl) j l)
  | b4 s =>
    exact hblock _ _ .b4 _ _ (fun _ ↦ hne rfl)
      (wlLift_block _ hL1 (.b4 s) (p1DiagResDualData R) .b4 (-1) (fun _ ↦ rfl) (Lv.toLift.κ s) (fun _ _ ↦ rfl) j l)

variable (R) in
lemma wlData_delta {j i : CrossingKIdx} (h : (crossingFreeExtData R).K.δ j i ≠ 0) :
    crossingKRank j < crossingKRank i :=
  p1ConeData_delta_rank R j i fun h0 ↦ h (by
    change (p1SliceEnv R).toLinearMap ((p1ConeData R).δ j i) = 0
    rw [h0, map_zero])

/-- The block label is monotone along the differential of the cone. -/
lemma wlLabel_mono (j i : CrossingKIdx ⊕ CrossingKIdx) (h : (wlCone Ld Lv hL1).δ j i ≠ 0) :
    wlLabel j ≤ wlLabel i := by
  rcases j with j | j <;> rcases i with i | i
  · refine wlBlock_le j i (wlData_delta R fun h0 ↦ h ?_)
    change (plusCtx (psSuccDataU R)).env.toLin ((envMap (psShuffleUHom R)).toAlgebraHom
      ((crossingFreeExtData R).K.δ j i)) = 0
    rw [h0, map_zero, map_zero]
  · by_contra hlt
    exact h (liftCone_entry_zero (plusCtx (psSuccDataU R)) (wlLift (wlDiag Ld Lv) hL1)
      (crossingFreeExtData R).f_eq j i (wlLift_ent_zero Ld Lv hL1 i j (fun hh ↦ hlt hh.le)))
  · exact absurd rfl h
  · refine wlBlock_le j i (wlData_delta R fun h0 ↦ h ?_)
    change -(plusCtx (psSuccDataU R)).henv.toLin ((envMap ((psSuccHom R).comp (psShuffleVHom R))).toAlgebraHom
      ((crossingFreeExtData R).K.δ j i)) = 0
    rw [h0, map_zero, map_zero, neg_zero]

/-- A diagonal or dual block of the cone is acyclic. -/
lemma wl_block_acyclic (n : ℕ) (T : TwistCol.Data (E (p1PinFD R).toDGA) P1DiagIdx) (rk : P1DiagIdx → ℕ)
    (hrk : ∀ j i, T.δ j i ≠ 0 → rk j < rk i) {vL vR : P1DiagIdx → (p1PinFD R).toDGA.A}
    {hvL : ∀ i, vL i ∈ (p1PinFD R).toDGA.grading 0} {hvR : ∀ i, vR i ∈ (p1PinFD R).toDGA.grading 0}
    (L₁ : P1TwistLift (p1SuccDataU R true) (p1DualRho R)
      (TwistCol.module (TwistCol.push (envMap (p1DualLocU R)) T)) T vL vR hvL hvR)
    (hf : ∀ i, T.f i = pt (p1PinFD R).toDGA (vL i) (vR i))
    (hqi : DGMQuasiIso (twistColLiftMap (ψ := p1DualLocU R) L₁ hf))
    (hcounit : IsIso (adjD (p1SuccBim R true)).counit)
    (emb : P1DiagIdx → CrossingKIdx) (hemb : Function.Injective emb)
    (hn : ∀ i, wlBlock i = n ↔ i ∈ Set.range emb) (shift : ℤ)
    (hdeg : ∀ t, (p1ConeData R).deg (emb t) = T.deg t - shift)
    (hfT : ∀ t, (p1ConeData R).f (emb t) = T.f t)
    (hδT : ∀ t s, (p1ConeData R).δ (emb t) (emb s) = (shift.negOnePow : ℤ) • T.δ t s)
    (hκ : ∀ s j l, ((wlLift (wlDiag Ld Lv) hL1).κ (emb s)).val j l =
      if j.2 = .e ∧ l.2 = .h then ((shift * j.1.deg).negOnePow : ℤ) • wlCol R T emb ((L₁.κ s).val j.1 l.1) else 0) :
    TwistCol.IsAcyclic (pieceData (wlCone Ld Lv hL1) wlLabel (wlLabel_mono Ld Lv hL1) n) := by
  let c := plusCtx (p1SuccDataU R true)
  have hC : TwistCol.IsAcyclic (TwistCol.cone (c.liftCone (ψ := p1DualLocU R) L₁ hf)) :=
    (plusFull (p1SuccDataU R true)).cone_acyclic_of_liftMap L₁ hf SuccIdx.wt (p1SuccDataU_wt R true)
      (p1Succ_weakGen_of_counit R hcounit) hqi
  obtain ⟨w, hw⟩ := exists_cone_weight (c.liftCone (ψ := p1DualLocU R) L₁ hf) rk rk
    (fun j i h ↦ hrk j i fun h0 ↦ h (by
      change c.henv.toLin ((envMap (p1DualRho R)).toAlgebraHom (T.δ j i)) = 0
      rw [h0, map_zero, map_zero]))
    (fun j i h ↦ hrk j i fun h0 ↦ h (by
      change c.env.toLin ((envMap (p1DualLocU R)).toAlgebraHom (T.δ j i)) = 0
      rw [h0, map_zero, map_zero]))
  obtain ⟨e, he⟩ := exists_block_equiv emb hemb n hn
  refine block_acyclic (wlCtx R .e (Or.inl rfl)) (wlCtx R .h (Or.inr rfl)) L₁ hf
    (wlLift (wlDiag Ld Lv) hL1) (crossingFreeExtData R).f_eq hC w hw (fun u ↦ (p1SliceEnv R).toLinearMap u)
    (wl_hψ R) (wl_hρ R) wlLabel (wlLabel_mono Ld Lv hL1) n emb e he shift hdeg
    (fun t ↦ congrArg (p1SliceEnv R).toLinearMap (hfT t))
    (fun t s ↦ (congrArg (p1SliceEnv R).toLinearMap (hδT t s)).trans (map_zsmul _ _ _)) ?_ ?_
  · intro t s j l
    refine (congrArg (fun z ↦ TwistCol.ent (wlK R) z (emb t)) ((hκ s (j, .e) (l, .h)).trans (if_pos ⟨rfl, rfl⟩))).trans ?_
    refine (congrFun (TwistCol.ent_zsmul (T := wlK R) ((shift * j.deg).negOnePow : ℤ)
      (wlCol R T emb ((L₁.κ s).val j l))) (emb t)).trans ?_
    exact congrArg _ (ent_wlCol T emb hemb hfT _ t)
  · intro t s a b h
    refine (congrArg (fun z ↦ TwistCol.ent (wlK R) z (emb t)) ((hκ s a b).trans (if_neg fun hh ↦ ?_))).trans rfl
    simp only [mem_range_wl] at h
    exact h.elim (fun h ↦ h hh.1) (fun h ↦ h hh.2)

/-- A one-generator block of the cone is acyclic. -/
lemma wl_cell_acyclic (n : ℕ) (y : CrossingKIdx) (hn : ∀ i, wlBlock i = n ↔ i = y) (a b : SuccIdx)
    (ha' : a = .e ∨ a = .h) (hb' : b = .e ∨ b = .h) (ha : crossingKLeft1 y = a.base)
    (hb : crossingKRight1 y = b.base) (hδ : (p1ConeData R).δ y y = 0)
    (hκ : ∀ j l, ((wlLift (wlDiag Ld Lv) hL1).κ y).val j l =
      if j = (a, .e) ∧ l = (b, .h) then colS (psShuffleUBasis R) (crossingFreeExtDataU R) y 1 else 0) :
    TwistCol.IsAcyclic (pieceData (wlCone Ld Lv hL1) wlLabel (wlLabel_mono Ld Lv hL1) n) := by
  have h0 : ∀ x : SuccIdx, x = .e ∨ x = .h → x.deg = 0 := by rintro x (rfl | rfl) <;> rfl
  refine cell_acyclic (plusCtx (psSuccDataU R)) (wlLift (wlDiag Ld Lv) hL1) (crossingFreeExtData R).f_eq
    wlLabel (wlLabel_mono Ld Lv hL1) n y (fun i ↦ ?_) ?_ (a, .e) (b, .h) ?_ ?_ (wlK_f R y a b ha hb) ?_ ?_ ?_
  · rcases i with i | i
    · exact (hn i).trans (by simp)
    · exact (hn i).trans (by simp)
  · change (p1SliceEnv R).toLinearMap ((p1ConeData R).δ y y) = 0
    rw [hδ, map_zero]
  · change a.deg + 0 = 0
    rw [h0 a ha', add_zero]
  · change b.deg + 0 = 0
    rw [h0 b hb', add_zero]
  · intro j l
    have h := wlIdem_vert R a .e ha' (Or.inl rfl) j l
    rw [← ha] at h
    exact h
  · intro j l
    have h := wlIdem_vert R b .h hb' (Or.inr rfl) j l
    rw [← hb] at h
    exact h
  · intro j l
    refine (congrArg (fun z ↦ TwistCol.ent (wlK R) z y) (hκ j l)).trans ?_
    split_ifs
    · refine (ent_single _ _ _).trans ((if_pos rfl).trans ((mul_one _).trans ?_))
      exact wlK_f R y a b ha hb
    · rfl

/-- The cone of the length-one lift is acyclic. -/
theorem wlCone_acyclic (hd : DGMQuasiIso (p1DiagLiftMap R Ld)) (hv : DGMQuasiIso (p1DiagDualLiftMap R Lv))
    (hcounit : IsIso (adjD (p1SuccBim R true)).counit) :
    TwistCol.IsAcyclic (wlCone Ld Lv hL1) := by
  refine isAcyclic_of_pieces _ wlLabel (wlLabel_mono Ld Lv hL1) fun n ↦ ?_
  have hzero : ∀ t s, (p1DiagResData R).δ t s = ((0 : ℤ).negOnePow : ℤ) • (p1DiagResData R).δ t s :=
    fun t s ↦ by rw [Int.negOnePow_zero, Units.val_one, one_smul]
  have hdualrk : ∀ j i, (p1DiagResDualData R).δ j i ≠ 0 → p1DualRank j < p1DualRank i :=
    fun j i h ↦ by
      have h1 := p1ConeData_delta_rank R (.b2 j) (.b2 i) fun h0 ↦ h (by
        have h2 := congrArg (((1 : ℤ).negOnePow : ℤ) • ·) (show ((1 : ℤ).negOnePow : ℤ) • (p1DiagResDualData R).δ j i = 0 from h0)
        simpa only [smul_smul, MCtx.sgn_sq, one_smul, smul_zero] using h2)
      simp only [crossingKRank] at h1
      simp only [p1DualRank]; omega
  rcases n with _ | _ | _ | _ | _ | _ | _ | _ | n
  · exact wl_cell_acyclic Ld Lv hL1 0 .yy (fun i ↦ by cases i <;> simp [wlBlock]) .h .h (Or.inr rfl) (Or.inr rfl)
      rfl rfl rfl (wlLift_cell _ hL1 .yy .h .h rfl rfl fun _ _ ↦ rfl)
  · exact wl_cell_acyclic Ld Lv hL1 1 .xy (fun i ↦ by cases i <;> simp [wlBlock]) .e .h (Or.inl rfl) (Or.inr rfl)
      rfl rfl rfl (wlLift_cell _ hL1 .xy .e .h rfl rfl fun _ _ ↦ rfl)
  · exact wl_block_acyclic Ld Lv hL1 2 (p1DiagResDualData R) p1DualRank hdualrk Lv.toLift
      (p1DiagResDualData_f R) hv hcounit .b0 (fun _ _ h ↦ by injection h) (fun i ↦ by cases i <;> simp [wlBlock])
      3 (fun _ ↦ rfl) (fun t ↦ (p1DiagResDualData_f R t).symm) (fun _ _ ↦ rfl)
      fun s ↦ wlLift_block _ hL1 (.b0 s) (p1DiagResDualData R) .b0 3 (fun _ ↦ rfl) (Lv.toLift.κ s) fun _ _ ↦ rfl
  · exact wl_block_acyclic Ld Lv hL1 3 (p1DiagResData R) p1DiagRank (p1DiagResData_delta_rank R) Ld.toLift
      (p1DiagResData_f R) hd hcounit .b1 (fun _ _ h ↦ by injection h) (fun i ↦ by cases i <;> simp [wlBlock])
      0 (fun _ ↦ rfl) (fun t ↦ (p1DiagResData_f R t).symm) (fun _ _ ↦ rfl)
      fun s ↦ wlLift_block _ hL1 (.b1 s) (p1DiagResData R) .b1 0 (fun _ ↦ rfl) (Ld.toLift.κ s) fun _ _ ↦ rfl
  · exact wl_block_acyclic Ld Lv hL1 4 (p1DiagResDualData R) p1DualRank hdualrk Lv.toLift
      (p1DiagResDualData_f R) hv hcounit .b2 (fun _ _ h ↦ by injection h) (fun i ↦ by cases i <;> simp [wlBlock])
      1 (fun _ ↦ rfl) (fun t ↦ (p1DiagResDualData_f R t).symm) (fun _ _ ↦ rfl)
      fun s ↦ wlLift_block _ hL1 (.b2 s) (p1DiagResDualData R) .b2 1 (fun _ ↦ rfl) (Lv.toLift.κ s) fun _ _ ↦ rfl
  · exact wl_block_acyclic Ld Lv hL1 5 (p1DiagResData R) p1DiagRank (p1DiagResData_delta_rank R) Ld.toLift
      (p1DiagResData_f R) hd hcounit .b3 (fun _ _ h ↦ by injection h) (fun i ↦ by cases i <;> simp [wlBlock])
      (-2) (fun _ ↦ rfl) (fun t ↦ (p1DiagResData_f R t).symm) (fun _ _ ↦ rfl)
      fun s ↦ wlLift_block _ hL1 (.b3 s) (p1DiagResData R) .b3 (-2) (fun _ ↦ rfl) (Ld.toLift.κ s) fun _ _ ↦ rfl
  · exact wl_block_acyclic Ld Lv hL1 6 (p1DiagResDualData R) p1DualRank hdualrk Lv.toLift
      (p1DiagResDualData_f R) hv hcounit .b4 (fun _ _ h ↦ by injection h) (fun i ↦ by cases i <;> simp [wlBlock])
      (-1) (fun _ ↦ rfl) (fun t ↦ (p1DiagResDualData_f R t).symm) (fun _ _ ↦ rfl)
      fun s ↦ wlLift_block _ hL1 (.b4 s) (p1DiagResDualData R) .b4 (-1) (fun _ ↦ rfl) (Lv.toLift.κ s) fun _ _ ↦ rfl
  · exact wl_cell_acyclic Ld Lv hL1 7 .b5 (fun i ↦ by cases i <;> simp [wlBlock]) .h .e (Or.inr rfl) (Or.inl rfl)
      rfl rfl rfl (wlLift_cell _ hL1 .b5 .h .e rfl rfl fun _ _ ↦ rfl)
  · have : IsEmpty { i : CrossingKIdx ⊕ CrossingKIdx // wlLabel i = n + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 } :=
      ⟨fun ⟨i, hi⟩ ↦ by
        rcases i with i | i <;> cases i <;> simp [wlLabel, wlBlock] at hi⟩
    exact TwistCol.isAcyclic_of_isEmpty _

include hL1 in
/-- **The word-length-one part of the crossing successor is a quasi-isomorphism.** -/
theorem isWordLen1QI_of_diag (hps : ∀ m : ℤ, Function.Bijective ((psSuccHom R).cohomologyMap m))
    (hd : DGMQuasiIso (p1DiagLiftMap R Ld)) (hv : DGMQuasiIso (p1DiagDualLiftMap R Lv))
    (hcounit : IsIso (adjD (p1SuccBim R true)).counit) : IsWordLen1QI (wlDiag Ld Lv) := by
  refine ⟨hL1, quasiIso_of_dgmQuasiIso ?_⟩
  have hpush : DGMQuasiIso (twistColPushMap (envMap (psSuccHom R)) (crossingFreeExtDataV R).K) :=
    twistColPushMap_quasiIso (envMap (psSuccHom R))
      (dgmQuasiIso_envMap (psSuccHom R) (dgmQuasiIso_dgaHomGround _ hps) (kProj_ground_psShuffleV R)
        (kProj_ground_twistEnd (psSuccDataU R) psSuccWeight (psSuccDataU_weight_lt R) (kProj_ground_psShuffleU R)))
      (crossingFreeExtDataV R).K crossingKRank fun j i h ↦ wlData_delta R fun h0 ↦ h (by
        change (envMap (psShuffleVHom R)).toAlgebraHom ((crossingFreeExtData R).K.δ j i) = 0
        rw [h0, map_zero])
  exact freeExtTwistGr1_qi (psShuffleVBasis R) (psShuffleUBasis R) (psShuffleVHom R)
    (fun v ↦ (psShuffleVBasis_idem R v).symm) (psShuffleUHom R) (fun v ↦ (psShuffleUBasis_idem R v).symm)
    (crossingFreeExtData R) (psSuccDataU R) (crossingSuccHomOf (wlDiag Ld Lv))
    (crossingSuccHomOf_base (wlDiag Ld Lv)) (fun hx j i ↦ crossingSuccHomOf_len_le (wlDiag Ld Lv) hL1 hx j i)
    (fun v ↦ (puncturedSquareFD R).idem_deg0 v)
    ((plusFull (psSuccDataU R)).liftMap_quasiIso_of_cone _ _ (wlCone_acyclic Ld Lv hL1 hd hv hcounit)) hpush

end Assembly

end IntegralARC.Crossing
