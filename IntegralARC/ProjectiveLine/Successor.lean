/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.SuccInf
public import IntegralARC.ProjectiveLine.SuccBaseHom
public import IntegralARC.ProjectiveLine.SuccPin
public import IntegralARC.ProjectiveLine.SuccStrict

/-! # Localized successor DG algebra homomorphism and bimodule (Construction 3.7)

Completes Construction 3.7 of the paper over an arbitrary commutative ring `R` and for both
`withPin = false` (`𝒱₀ → End(M₀)`) and `withPin = true` (`𝒱 → End(M)`):

1. Takes `(D, G)` from `SuccStrict.lean`, where `G` has prescribed values at infinity, sets `p1SuccNuF R := mkSuccNuFull R false D G`, and
   pushes it forward along `p1SuccForgetAlg R` to `p1SuccNuT R := succNuFullForget R (p1SuccNuF R)`.
2. Proves strict compatibility of `p1SuccBaseHom` with `p1ForgetHom` and `p1SuccForgetHom`.
3. Takes the solution of the 12 tests (`p1TestsV R false`) from `SuccStrict.lean` to define
   `p1SuccSolF R` and
   `p1SuccHomF R : (p1LocV R false).Hom (TwistEnd.dga (p1SuccDataU R false))`.
4. Pushes `p1SuccSolF R` forward along `p1SuccForgetHom R` to obtain `p1SuccSolT R` and
   `p1SuccHomT R : (p1LocV R true).Hom (TwistEnd.dga (p1SuccDataU R true))`, strictly compatible
   with `p1LocForgetV R`.
5. Exports the unified API `p1SuccHom`, `p1SuccBim`, `p1SuccHom_comp_incl`, `p1SuccHom_forget`,
   `p1SuccHom_idem`, `p1SuccHom_t`, `p1SuccHom_g`, and `p1SuccHom_eta`.
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift IntegralARC.Kernel IntegralARC.Kernel.TwistCol
open scoped BigOperators

section Witness

variable (R : Type) [CommRing R]

/-- Chosen full successor `(ν', rel3', rel6')` witness for `withPin = false`. -/
def p1SuccNuF : SuccNuFullData R false :=
  mkSuccNuFull R false (p1SuccNuRel3 R) (p1SuccGamma R)

/-- Pin-compatible full successor witness for `withPin = true`, pushed forward from `p1SuccNuF R`. -/
def p1SuccNuT : SuccNuFullData R true :=
  succNuFullForget R (p1SuccNuF R)

/-- Unified full successor witness for both `withPin = false` and `withPin = true`. -/
def p1SuccNu : (withPin : Bool) → SuccNuFullData R withPin
  | false => p1SuccNuF R
  | true => p1SuccNuT R

end Witness

/-! ## Strict pin-forgetting compatibility of `p1SuccBaseHom` -/

section BaseForget

variable (R : Type) [CommRing R]

set_option maxHeartbeats 1200000 in
private lemma fg_p1SuccLabelImg (D : SuccNuFullData R false) (l : P1Label) (hl : l.isPin = false) :
    p1SuccForgetAlg R (p1SuccLabelImg R false D l) =
      p1SuccLabelImg R true (succNuFullForget R D) l := by
  have h1 : ∀ a b : SuccIdx, ∀ x y, p1ForgetAlgHom R x = y →
      p1SuccForgetAlg R (sToUMat R false (sSingle R a b x)) = sToUMat R true (sSingle R a b y) :=
    fg_single R
  have hci01 : ∀ p r, p1ForgetAlgHom R (rm1Iota01 (withPin := false) R p r) = rm1Iota01 R p r := by
    intro p r; unfold rm1Iota01; split <;> simp [p1ForgetAlgHom_pA]
  have hci00 : ∀ p r, p1ForgetAlgHom R (rm1Iota00 (withPin := false) R p r) = rm1Iota00 R p r := by
    intro p r; unfold rm1Iota00; split <;> simp [p1ForgetAlgHom_pA]
  cases l with
  | kron b isX =>
    fin_cases b <;> cases isX
    · exact h1 _ _ _ _ (p1ForgetAlgHom_eP1 R 0)
    · exact h1 _ _ _ _ (p1ForgetAlgHom_eP1 R 0)
    · unfold p1SuccLabelImg succYR
      refine fg_add R (fg_add R (fg_add R (fg_add R ?_ ?_) ?_) ?_) ?_
      · exact fg_sum R _ _ _ fun _ _ ↦ h1 _ _ _ _ (p1ForgetAlgHom_eP1 R 4)
      · exact fg_sum R _ _ _ fun _ _ ↦ h1 _ _ _ _ (p1ForgetAlgHom_eP1 R 4)
      · exact fg_sum R _ _ _ fun _ _ ↦ h1 _ _ _ _ (p1ForgetAlgHom_eP1 R 4)
      · exact h1 _ _ _ _ (p1ForgetAlgHom_pA R _ rfl)
      · exact fg_sum R _ _ _ fun _ _ ↦ h1 _ _ _ _ (by simp [p1ForgetAlgHom_pA])
    · unfold p1SuccLabelImg succXR
      refine fg_add R (fg_add R (fg_add R (fg_add R (fg_add R ?_ ?_) ?_) ?_) ?_) ?_
      · exact fg_sum R _ _ _ fun _ _ ↦ h1 _ _ _ _ (p1ForgetAlgHom_eP1 R 4)
      · exact fg_sum R _ _ _ fun _ _ ↦ h1 _ _ _ _ (p1ForgetAlgHom_eP1 R 4)
      · exact fg_sum R _ _ _ fun _ _ ↦ h1 _ _ _ _ (p1ForgetAlgHom_eP1 R 4)
      · exact h1 _ _ _ _ (p1ForgetAlgHom_pA R _ rfl)
      · exact fg_sum R _ _ _ fun _ _ ↦ h1 _ _ _ _ (by simp [p1ForgetAlgHom_pA])
      · exact fg_sum R _ _ _ fun _ _ ↦ h1 _ _ _ _ (by simp [p1ForgetAlgHom_pA])
    · exact h1 _ _ _ _ (p1ForgetAlgHom_eP1 R 7)
    · exact h1 _ _ _ _ (p1ForgetAlgHom_eP1 R 7)
  | h1 =>
    unfold p1SuccLabelImg succH1; repeat apply fg_add R
    all_goals exact h1 _ _ _ _ (by
      simp [succH1_r0q, p1ForgetAlgHom_pa0, p1ForgetAlgHom_pa1, p1ForgetAlgHom_pb0,
        p1ForgetAlgHom_pb1, p1ForgetAlgHom_spa0, p1ForgetAlgHom_spa1, p1ForgetAlgHom_pA])
  | h0 =>
    unfold p1SuccLabelImg succH0; repeat apply fg_add R
    all_goals exact h1 _ _ _ _ (by
      simp [succH0_r1q_r, succH0_r1q_y, p1ForgetAlgHom_pa0, p1ForgetAlgHom_pa1,
        p1ForgetAlgHom_pb0, p1ForgetAlgHom_pb1, p1ForgetAlgHom_spa0, p1ForgetAlgHom_spa1,
        p1ForgetAlgHom_spa2, p1ForgetAlgHom_spb0, p1ForgetAlgHom_spb1, p1ForgetAlgHom_spb2,
        p1ForgetAlgHom_pA])
  | iota1 =>
    dsimp only [p1SuccLabelImg]; rw [succIota1_eq_rm1, succIota1_eq_rm1]
    exact fg_sum R _ _ _ fun i _ ↦ h1 _ _ _ _ (by
      rw [map_mul, fg_rm1J1]; exact congrArg (· * _) (p1ForgetAlgHom_pA R _ rfl))
  | iota00 =>
    dsimp only [p1SuccLabelImg]; rw [succIota00_eq_rm1, succIota00_eq_rm1]
    exact fg_rm1CompP0 R _ _ hci00 _ _ (fg_rm1J0 R)
  | iota01 =>
    dsimp only [p1SuccLabelImg]; rw [succIota01_eq_rm1, succIota01_eq_rm1]
    exact fg_rm1CompP0 R _ _ hci01 _ _ (fg_rm1J0 R)
  | iotaR0 =>
    dsimp only [p1SuccLabelImg]; rw [succIotaR0_eq_rm1, succIotaR0_eq_rm1]
    exact fg_sub R (fg_rm1CompP0 R _ _ hci00 _ _ (fg_rm1JX R))
      (fg_rm1CompP0 R _ _ hci01 _ _ (fg_rm1JY R))
  | iotaRX =>
    dsimp only [p1SuccLabelImg]; rw [succIotaRX_eq_rm1, succIotaRX_eq_rm1]
    exact fg_rm1CompP0 R _ _ hci01 _ _ (fg_rm1JX R)
  | iotaRY =>
    dsimp only [p1SuccLabelImg]; rw [succIotaRY_eq_rm1, succIotaRY_eq_rm1]
    exact fg_rm1CompP0 R _ _ hci00 _ _ (fg_rm1JY R)
  | abv w k =>
    fin_cases w
    · exact h1 _ _ _ _ (p1ForgetAlgHom_eP1 R 4)
    · exact h1 _ _ _ _ (p1ForgetAlgHom_eP1 R 4)
    · rfl
  | abvR w k =>
    fin_cases w
    · exact map_zero _
    · exact map_zero _
    · rfl
  | c k => exact h1 _ _ _ _ (p1ForgetAlgHom_eP1 R 4)
  | cR _ => exact map_zero _
  | mn w =>
    fin_cases w <;> exact h1 _ _ _ _ (by simp [p1ForgetAlgHom_pA])
  | mnR w isX =>
    fin_cases w <;> cases isX
    · exact fg_add R (h1 _ _ _ _ (p1ForgetAlgHom_pA R _ rfl)) (h1 _ _ _ _ (by simp [p1ForgetAlgHom_pA]))
    · exact h1 _ _ _ _ (p1ForgetAlgHom_pA R _ rfl)
    · exact h1 _ _ _ _ (p1ForgetAlgHom_pA R _ rfl)
    · exact fg_add R (h1 _ _ _ _ (p1ForgetAlgHom_pA R _ rfl)) (h1 _ _ _ _ (p1ForgetAlgHom_pA R _ rfl))
  | t => exact h1 _ _ _ _ (p1ForgetAlgHom_pA R _ rfl)
  | g => exact h1 _ _ _ _ (p1ForgetAlgHom_pA R _ rfl)
  | eta => simp [P1Label.isPin] at hl
  | q w k => fin_cases w <;> exact h1 _ _ _ _ (by simp [p1ForgetAlgHom_pA])
  | qR w k =>
    fin_cases w <;>
      exact fg_add R (h1 _ _ _ _ (by simp [p1ForgetAlgHom_pA])) (h1 _ _ _ _ (p1ForgetAlgHom_pA R _ rfl))
  | vz w k => fin_cases w <;> exact h1 _ _ _ _ (by simp [p1ForgetAlgHom_pA])
  | vzR w k =>
    fin_cases w <;>
      exact fg_add R (h1 _ _ _ _ (by simp [p1ForgetAlgHom_pA])) (h1 _ _ _ _ (p1ForgetAlgHom_pA R _ rfl))
  | rel1 _ => exact map_zero _
  | rel1S _ => exact map_zero _
  | rel2 => exact h1 _ _ _ _ (p1ForgetAlgHom_eP1 R 7)
  | rel2S => exact h1 _ _ _ _ (by simp [p1ForgetAlgHom_eP1])
  | rel3 _ => rfl
  | rel3S _ => rfl
  | rel4 k =>
    exact h1 _ _ _ _ (by
      simp [r4Ent, p1ForgetAlgHom_pb0, p1ForgetAlgHom_spb0, p1ForgetAlgHom_spb1,
        p1ForgetAlgHom_spb2, p1ForgetAlgHom_pA])
  | rel4S k =>
    unfold p1SuccLabelImg succRel4S; repeat apply fg_add R
    all_goals exact h1 _ _ _ _ (by
      simp [r4SR, r4SX, r4SY, p1ForgetAlgHom_spb0, p1ForgetAlgHom_spb1,
        p1ForgetAlgHom_spb2, p1ForgetAlgHom_pA])
  | rel4U k =>
    unfold p1SuccLabelImg succRel4U; repeat apply fg_add R
    all_goals exact h1 _ _ _ _ (by
      simp [r4UR, r4UX, r4UY, p1ForgetAlgHom_pb0, p1ForgetAlgHom_pb1,
        p1ForgetAlgHom_spb0, p1ForgetAlgHom_spb1, p1ForgetAlgHom_spb2, p1ForgetAlgHom_pA])
  | rel4W =>
    unfold p1SuccLabelImg succRel4W; repeat apply fg_add R
    all_goals exact h1 _ _ _ _ (by simp [p1ForgetAlgHom_pA])
  | rel5 k =>
    exact h1 _ _ _ _ (by simp [p1ForgetAlgHom_pA])
  | rel5S k =>
    fin_cases k <;> (unfold p1SuccLabelImg succRel5S; try apply fg_add R) <;>
      exact h1 _ _ _ _ (by simp [p1ForgetAlgHom_pA])
  | rel6 _ => rfl
  | rel6S _ => rfl
  | rel7_1 =>
    exact h1 _ _ _ _ (by simp [r7_1Ent, dot3, tele3, p1ForgetAlgHom_pA])
  | rel7_0 =>
    unfold p1SuccLabelImg succRel7_0; repeat apply fg_add R
    all_goals exact h1 _ _ _ _ (by simp [r7_0R, r7_0X, r7_0Y, dot3, tele3, p1ForgetAlgHom_pb0, p1ForgetAlgHom_pA])
  | rel7S isX =>
    cases isX <;> (unfold p1SuccLabelImg succRel7S; repeat apply fg_add R) <;>
      exact h1 _ _ _ _ (by
        simp [r7St_rr, r7St_rx, r7St_ry, r7St_xr, r7St_xy, r7St_yr,
          r7Sf_rr, r7Sf_ry, r7Sf_xr, r7Sf_xy, r7Sf_yr, r7Sf_yy,
          dot3, p1ForgetAlgHom_pb0, p1ForgetAlgHom_spb1, p1ForgetAlgHom_spb2, p1ForgetAlgHom_pA])

theorem p1SuccBaseHom_forget :
    (p1SuccBaseHom R true (p1SuccNuT R)).comp (p1AlgForget R) =
      (p1SuccForgetHom R).comp (p1SuccBaseHom R false (p1SuccNuF R)) := by
  have halg : ((p1SuccBaseHom R true (p1SuccNuT R)).comp (p1AlgForget R)).toAlgebraHom =
      ((p1SuccForgetHom R).comp (p1SuccBaseHom R false (p1SuccNuF R))).toAlgebraHom := by
    refine @algHom_ext_vertexIdempotent_ofArrow R (Fin 8) _ (p1DiagQuiver false) _ _ _ _ _ _
      (fun v ↦ ?_) (fun {i j} a ↦ ?_)
    · change (p1SuccBaseHom R true (p1SuccNuT R)).toAlgebraHom (p1ForgetAlgHom R (eP1 (withPin := false) R v)) =
        p1SuccForgetAlg R ((p1SuccBaseHom R false (p1SuccNuF R)).toAlgebraHom (eP1 R v))
      rw [p1ForgetAlgHom_eP1, p1SuccBaseHom_idem, p1SuccBaseHom_idem]
      symm
      exact fg_sum R _ _ _ fun idx _ ↦ by
        split_ifs
        · exact fg_single R _ _ _ _ (p1ForgetAlgHom_eP1 R idx.base)
        · rw [map_zero, map_zero, map_zero]
    · rcases a with ⟨l, hl, hs, ht⟩
      subst hs; subst ht
      have hl' : l.isPin = false := hl.resolve_left (by decide)
      exact (congrArg (p1SuccBaseHom R true (p1SuccNuT R)).toAlgebraHom (p1ForgetAlgHom_pA R l hl')).trans <|
        (p1SuccBaseHom_pA R true (p1SuccNuT R) l hl').trans <|
          (fg_p1SuccLabelImg R (p1SuccNuF R) l hl').symm.trans <|
            congrArg (p1SuccForgetAlg R) (p1SuccBaseHom_pA R false (p1SuccNuF R) l hl').symm
  cases h1 : (p1SuccBaseHom R true (p1SuccNuT R)).comp (p1AlgForget R)
  cases h2 : (p1SuccForgetHom R).comp (p1SuccBaseHom R false (p1SuccNuF R))
  rw [h1, h2] at halg
  dsimp only at halg
  subst halg
  rfl

end BaseForget

/-! ## Localized successor homomorphism for `withPin = false` and `withPin = true` -/

section LocalizedSucc

variable (R : Type) [CommRing R]

/-- `DrinSolution` extending `p1SuccBaseHom R false (p1SuccNuF R)` across `p1LocV R false`. -/
def p1SuccSolF :
    @DrinSolution R _ 8 (p1DiagQuiver false) (p1QD R false) (Fin 10 ⊕ Fin 2)
      (p1TestsV R false) (TwistEnd.dga (p1SuccDataU R false))
      (p1SuccBaseHom R false (p1SuccNuF R)) :=
  succSolMove R (p1SuccNuRel3 R) (succGamma0 R) (p1SuccGamma R) (succSol0 R)

/-- Localized successor DG algebra homomorphism for `withPin = false`. -/
def p1SuccHomF : (p1LocV R false).Hom (TwistEnd.dga (p1SuccDataU R false)) :=
  @DrinSolution.dgHom R _ 8 (p1DiagQuiver false) (p1QD R false) (Fin 10 ⊕ Fin 2)
    (p1TestsV R false) (TwistEnd.dga (p1SuccDataU R false))
    (p1SuccBaseHom R false (p1SuccNuF R)) (p1SuccSolF R)

/-- `DrinSolution` for `withPin = true` obtained by pushing `p1SuccSolF R` forward along
`p1SuccForgetHom R`. -/
def p1SuccSolT :
    @DrinSolution R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2)
      (p1TestsV R true) (TwistEnd.dga (p1SuccDataU R true))
      (p1SuccBaseHom R true (p1SuccNuT R)) :=
  let sF := p1SuccSolF R
  let hF := @DrinSolution.H R _ 8 (p1DiagQuiver false) (p1QD R false) (Fin 10 ⊕ Fin 2)
    (p1TestsV R false) _ _ sF
  let hF_mem := @DrinSolution.H_mem R _ 8 (p1DiagQuiver false) (p1QD R false) (Fin 10 ⊕ Fin 2)
    (p1TestsV R false) _ _ sF
  let hF_left := @DrinSolution.H_left R _ 8 (p1DiagQuiver false) (p1QD R false) (Fin 10 ⊕ Fin 2)
    (p1TestsV R false) _ _ sF
  let hF_right := @DrinSolution.H_right R _ 8 (p1DiagQuiver false) (p1QD R false) (Fin 10 ⊕ Fin 2)
    (p1TestsV R false) _ _ sF
  let hF_d := @DrinSolution.H_d R _ 8 (p1DiagQuiver false) (p1QD R false) (Fin 10 ⊕ Fin 2)
    (p1TestsV R false) _ _ sF
  let F := (p1SuccForgetHom R).toAlgebraHom
  have hcomp : ∀ x : (p1Alg R false).A,
      (p1SuccBaseHom R true (p1SuccNuT R)).toAlgebraHom (p1ForgetAlgHom R x) =
        F ((p1SuccBaseHom R false (p1SuccNuF R)).toAlgebraHom x) :=
    fun x ↦ congrArg (fun g ↦ g.toAlgebraHom x) (p1SuccBaseHom_forget R)
  have hcast_gen : ∀ {n m : ℕ} (h : n = m) (a : Fin m),
      cast (congrArg Fin h) (cast (congrArg Fin h.symm) a) = a := by
    rintro n _ rfl a; rfl
  have hcast_eq : ∀ (k : Fin 10 ⊕ Fin 2) (a : Fin (dtVSizeT R k)),
      cast (congrArg Fin (p1TestsV_size R k)) (cast (congrArg Fin (p1TestsV_size R k).symm) a) = a :=
    fun k a ↦ hcast_gen (p1TestsV_size R k) a
  let cInv : ∀ k : Fin 10 ⊕ Fin 2, Fin (dtVSizeT R k) → Fin (dtVSizeF R k) :=
    fun k a ↦ cast (congrArg Fin (p1TestsV_size R k).symm) a
  have hfc : ∀ {n m : ℕ} (h : n = m) (x : Fin n), (finCongr h x : Fin m) = cast (congrArg Fin h) x := by
    rintro n _ rfl x; rfl
  have hfe : ∀ v : Fin 8,
      p1ForgetAlgHom R (@vertexIdempotent R (Fin 8) _ (p1DiagQuiver false) v) =
        @vertexIdempotent R (Fin 8) _ (p1DiagQuiver true) v := p1ForgetAlgHom_eP1 R
  @DrinSolution.mk R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2)
    (p1TestsV R true) (TwistEnd.dga (p1SuccDataU R true))
    (p1SuccBaseHom R true (p1SuccNuT R))
    (fun k a b ↦ F (hF k (cInv k a) (cInv k b)))
    (fun k a b ↦ by
      have hm := (p1SuccForgetHom R).map_grading _ _ (hF_mem k (cInv k a) (cInv k b))
      rwa [p1TestsV_deg R k (cInv k a), p1TestsV_deg R k (cInv k b), hcast_eq, hcast_eq] at hm)
    (fun k a b ↦ by
      have hl := congrArg F (hF_left k (cInv k a) (cInv k b))
      rw [map_mul, ← hcomp, hfe, p1TestsV_v R k (cInv k a), hcast_eq] at hl
      exact hl)
    (fun k a b ↦ by
      have hr := congrArg F (hF_right k (cInv k a) (cInv k b))
      rw [map_mul, ← hcomp, hfe, p1TestsV_v R k (cInv k b), hcast_eq] at hr
      exact hr)
    (fun k a b ↦ by
      have hd := ((p1SuccForgetHom R).map_d (hF k (cInv k a) (cInv k b))).symm.trans
        (congrArg F (hF_d k (cInv k a) (cInv k b)))
      rw [map_sub, map_sub, map_zsmul, map_zsmul, map_sum, map_sum] at hd
      refine hd.trans ?_
      let e : Fin (dtVSizeF R k) ≃ Fin (dtVSizeT R k) := finCongr (p1TestsV_size R k)
      have hca_eq : (cInv k a = cInv k b) ↔ (a = b) := by
        constructor
        · intro h; have := congrArg (cast (congrArg Fin (p1TestsV_size R k))) h
          rwa [hcast_eq, hcast_eq] at this
        · intro h; rw [h]
      have hdeg_a : @dSign R _ 8 (p1DiagQuiver false) (p1QD R false) (p1TestsV R false k) (cInv k a) =
          @dSign R _ 8 (p1DiagQuiver true) (p1QD R true) (p1TestsV R true k) a := by
        dsimp only [dSign]; rw [p1TestsV_deg R k (cInv k a), hcast_eq]
      have hsum_cast : ∀ (g : Fin (dtVSizeT R k) → (TwistEnd.dga (p1SuccDataU R true)).A),
          ∑ c : Fin (dtVSizeF R k), g (cast (congrArg Fin (p1TestsV_size R k)) c) =
            ∑ c : Fin (dtVSizeT R k), g c := fun g ↦ by
        rw [← Equiv.sum_comp e]; exact Finset.sum_congr rfl fun c _ ↦ by rw [← hfc]
      have hcc : ∀ c : Fin (dtVSizeF R k), cInv k (cast (congrArg Fin (p1TestsV_size R k)) c) = c :=
        fun c ↦ hcast_gen (p1TestsV_size R k).symm c
      refine congrArg₂ (· - ·) (congrArg₂ (· - ·) ?_ ?_) ?_
      · by_cases hab : a = b
        · rw [ite_eq_left (hca_eq.mpr hab), ite_eq_left hab, map_zsmul, hdeg_a, ← hcomp,
            hfe, p1TestsV_v R k (cInv k a), hcast_eq]
        · rw [ite_eq_right (fun h ↦ hab (hca_eq.mp h)), ite_eq_right hab, map_zero]
      · rw [hdeg_a]; congr 1
        refine (Finset.sum_congr rfl fun c _ ↦ ?_).trans (hsum_cast _)
        rw [map_mul, ← hcomp, p1ForgetAlgHom_p1TestsV_delta R k (cInv k a) c, hcast_eq]
        dsimp only; rw [hcc c]
      · rw [hdeg_a]; congr 1
        refine (Finset.sum_congr rfl fun c _ ↦ ?_).trans (hsum_cast _)
        rw [map_mul, ← hcomp, p1ForgetAlgHom_p1TestsV_delta R k c (cInv k b), hcast_eq]
        dsimp only; rw [hcc c])

/-- Localized successor DG algebra homomorphism for `withPin = true`. -/
def p1SuccHomT : (p1LocV R true).Hom (TwistEnd.dga (p1SuccDataU R true)) :=
  @DrinSolution.dgHom R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2)
    (p1TestsV R true) (TwistEnd.dga (p1SuccDataU R true))
    (p1SuccBaseHom R true (p1SuccNuT R)) (p1SuccSolT R)

/-- Unified localized successor DG algebra homomorphism `p1LocV → TwistEnd (p1SuccDataU)`
(Construction 3.7). -/
def p1SuccHom (withPin : Bool) : (p1LocV R withPin).Hom (TwistEnd.dga (p1SuccDataU R withPin)) :=
  match withPin with
  | false => p1SuccHomF R
  | true => p1SuccHomT R

/-- Unified localized successor DG `(p1LocV, p1LocU)`-bimodule (Construction 3.7). -/
def p1SuccBim (withPin : Bool) :
    DifferentialGraded.Bimodule (p1LocV R withPin) (p1LocU R withPin) :=
  TwistEnd.bimodule (p1SuccDataU R withPin) (p1SuccHom R withPin)

theorem p1SuccHom_comp_incl (withPin : Bool) :
    (p1SuccHom R withPin).comp (p1LocVHom R withPin) =
      p1SuccBaseHom R withPin (p1SuccNu R withPin) := by
  have h : ∀ x, ((p1SuccHom R withPin).comp (p1LocVHom R withPin)).toAlgebraHom x =
      (p1SuccBaseHom R withPin (p1SuccNu R withPin)).toAlgebraHom x := fun x ↦ by
    cases withPin with
    | false =>
      exact @DrinSolution.incl R _ 8 (p1DiagQuiver false) (p1QD R false) (Fin 10 ⊕ Fin 2)
        (p1TestsV R false) _ _ (p1SuccSolF R) x
    | true =>
      exact @DrinSolution.incl R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2)
        (p1TestsV R true) _ _ (p1SuccSolT R) x
  have halg : ((p1SuccHom R withPin).comp (p1LocVHom R withPin)).toAlgebraHom =
      (p1SuccBaseHom R withPin (p1SuccNu R withPin)).toAlgebraHom := AlgHom.ext h
  cases h1 : (p1SuccHom R withPin).comp (p1LocVHom R withPin)
  cases h2 : p1SuccBaseHom R withPin (p1SuccNu R withPin)
  rw [h1, h2] at halg; dsimp only at halg; subst halg; rfl

theorem p1SuccHom_forget :
    (p1SuccHom R true).comp (p1LocForgetV R) =
      (p1SuccForgetHom R).comp (p1SuccHom R false) := by
  have halg : ((p1SuccHomT R).comp (p1LocForgetV R)).toAlgebraHom =
      ((p1SuccForgetHom R).comp (p1SuccHomF R)).toAlgebraHom := by
    refine @drinAlg_ext R _ 8 (p1DiagQuiver false) (p1QD R false) (Fin 10 ⊕ Fin 2)
      (p1TestsV R false) _ _ _ _ _ (fun x ↦ ?_) (fun k a b ↦ ?_)
    · change (p1SuccHomT R).toAlgebraHom ((p1LocForgetV R).toAlgebraHom ((p1LocVHom R false).toAlgebraHom x)) =
        p1SuccForgetAlg R ((p1SuccHomF R).toAlgebraHom ((p1LocVHom R false).toAlgebraHom x))
      rw [p1LocForgetV_apply_incl]
      have hT := @DrinSolution.incl R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2)
        (p1TestsV R true) _ _ (p1SuccSolT R) ((p1AlgForget R).toAlgebraHom x)
      have hF := @DrinSolution.incl R _ 8 (p1DiagQuiver false) (p1QD R false) (Fin 10 ⊕ Fin 2)
        (p1TestsV R false) _ _ (p1SuccSolF R) x
      exact (hT.trans (congrArg (fun g ↦ g.toAlgebraHom x) (p1SuccBaseHom_forget R))).trans
        (congrArg (p1SuccForgetAlg R) hF.symm)
    · change (p1SuccHomT R).toAlgebraHom ((p1LocForgetV R).toAlgebraHom _) =
        p1SuccForgetAlg R ((p1SuccHomF R).toAlgebraHom _)
      rw [p1LocForgetV_apply_gen]
      have hT := @DrinSolution.gen R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2)
        (p1TestsV R true) _ _ (p1SuccSolT R) k
        (cast (congrArg Fin (p1TestsV_size R k)) a) (cast (congrArg Fin (p1TestsV_size R k)) b)
      have hF := @DrinSolution.gen R _ 8 (p1DiagQuiver false) (p1QD R false) (Fin 10 ⊕ Fin 2)
        (p1TestsV R false) _ _ (p1SuccSolF R) k a b
      have hcc : ∀ {n m : ℕ} (h : n = m) (x : Fin n),
          cast (congrArg Fin h.symm) (cast (congrArg Fin h) x) = x := by
        rintro n _ rfl x; rfl
      have hmid : (p1SuccForgetHom R).toAlgebraHom
            (@DrinSolution.H R _ 8 (p1DiagQuiver false) (p1QD R false) (Fin 10 ⊕ Fin 2)
              (p1TestsV R false) _ _ (p1SuccSolF R) k
              (cast (congrArg Fin (p1TestsV_size R k).symm) (cast (congrArg Fin (p1TestsV_size R k)) a))
              (cast (congrArg Fin (p1TestsV_size R k).symm) (cast (congrArg Fin (p1TestsV_size R k)) b))) =
          p1SuccForgetAlg R
            (@DrinSolution.H R _ 8 (p1DiagQuiver false) (p1QD R false) (Fin 10 ⊕ Fin 2)
              (p1TestsV R false) _ _ (p1SuccSolF R) k a b) := by
        rw [hcc (p1TestsV_size R k) a, hcc (p1TestsV_size R k) b]; rfl
      exact hT.trans (hmid.trans (congrArg (p1SuccForgetAlg R) hF.symm))
  cases h1 : (p1SuccHom R true).comp (p1LocForgetV R)
  cases h2 : (p1SuccForgetHom R).comp (p1SuccHom R false)
  change ((p1SuccHom R true).comp (p1LocForgetV R)).toAlgebraHom =
    ((p1SuccForgetHom R).comp (p1SuccHom R false)).toAlgebraHom at halg
  rw [h1, h2] at halg; dsimp only at halg; subst halg; rfl

theorem p1SuccHom_idem (withPin : Bool) :
    P1DiagVertexMap R withPin ((p1SuccHom R withPin).comp (p1LocVHom R withPin)) := by
  rw [p1SuccHom_comp_incl]; exact p1SuccBaseHom_vertexMap R withPin (p1SuccNu R withPin)

theorem p1SuccHom_t (withPin : Bool) :
    (p1SuccHom R withPin).toAlgebraHom ((p1LocVHom R withPin).toAlgebraHom (at_ R)) =
      sToUMat R withPin (sSingle R .e .h (at_ R)) := by
  have h := congrArg (fun g ↦ g.toAlgebraHom (at_ R)) (p1SuccHom_comp_incl R withPin)
  exact h.trans (p1SuccBaseHom_pA R withPin (p1SuccNu R withPin) .t rfl)

theorem p1SuccHom_g (withPin : Bool) :
    (p1SuccHom R withPin).toAlgebraHom ((p1LocVHom R withPin).toAlgebraHom (ag R)) =
      sToUMat R withPin (sSingle R .e .h (ag R)) := by
  have h := congrArg (fun g ↦ g.toAlgebraHom (ag R)) (p1SuccHom_comp_incl R withPin)
  exact h.trans (p1SuccBaseHom_pA R withPin (p1SuccNu R withPin) .g rfl)

theorem p1SuccHom_eta :
    (p1SuccHom R true).toAlgebraHom ((p1LocVHom R true).toAlgebraHom (aEta R)) =
      sToUMat R true (sSingle R .e .h (aEta R)) := by
  have h := congrArg (fun g ↦ g.toAlgebraHom (aEta R)) (p1SuccHom_comp_incl R true)
  exact h.trans (p1SuccBaseHom_aEta R (p1SuccNu R true))

end LocalizedSucc

end IntegralARC.ProjectiveLine
