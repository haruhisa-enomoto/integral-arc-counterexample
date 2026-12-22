/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.SuccModel
public import IntegralARC.ProjectiveLine.Graphs

/-! # Pin-forgetting maps on the localized algebras `p1LocU` and `p1LocV`

Defines the canonical DG algebra inclusions
- `p1LocForgetU R : (p1LocU R false).Hom (p1LocU R true)`
- `p1LocForgetV R : (p1LocV R false).Hom (p1LocV R true)`
and proves that they commute strictly with `p1ForgetHom`, `p1LocUHom`, `p1LocVHom`, and
`p1SuccDelta`. Choosing `(ν', ν'R, rel3', rel3'S, rel6', rel6'S)` over `p1LocU R false` and pushing
forward along `p1LocForgetU` ensures strict compatibility of the successor with forgetting the pin
(needed in Proposition 3.9 Step 5 and Lemma 4.3).
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift IntegralARC.Kernel
open scoped BigOperators

section PinForget

variable (R : Type) [CommRing R]

lemma p1ForgetAlgHom_eP1 (v : Fin 8) :
    p1ForgetAlgHom R (eP1 (withPin := false) R v) = eP1 (withPin := true) R v :=
  p1ForgetAlgHom_vertexIdempotent R (P1V.of false v)

lemma p1ForgetAlgHom_dot3 (φ φ' : Fin 3 → pathAlgebra R (P1V false))
    (ψ : Fin 3 → pathAlgebra R (P1V true)) (s : pathAlgebra R (P1V false))
    (s' : pathAlgebra R (P1V true)) (h : Fin 3 → pathAlgebra R (P1V true))
    (hφ : ∀ k, p1ForgetAlgHom R (φ k) = h k) (hs : p1ForgetAlgHom R s = s')
    (hψ : ∀ k, p1ForgetAlgHom R (φ' k) = ψ k) :
    p1ForgetAlgHom R (dot3 R φ s φ') = dot3 R h s' ψ := by
  simp only [dot3, map_add, map_mul, hφ, hs, hψ]

lemma p1ForgetAlgHom_dot4 (φ : Fin 4 → pathAlgebra R (P1V false))
    (φ' : Fin 4 → pathAlgebra R (P1V false))
    (h : Fin 4 → pathAlgebra R (P1V true)) (ψ : Fin 4 → pathAlgebra R (P1V true))
    (s : pathAlgebra R (P1V false)) (s' : pathAlgebra R (P1V true))
    (hφ : ∀ k, p1ForgetAlgHom R (φ k) = h k) (hs : p1ForgetAlgHom R s = s')
    (hψ : ∀ k, p1ForgetAlgHom R (φ' k) = ψ k) :
    p1ForgetAlgHom R (dot4 R φ s φ') = dot4 R h s' ψ := by
  simp only [dot4, map_add, map_mul, hφ, hs, hψ]

lemma p1ForgetAlgHom_pa0 : p1ForgetAlgHom R (pa0 (withPin := false) R) = pa0 (withPin := true) R := by
  simp [pa0, p1ForgetAlgHom_pA]
lemma p1ForgetAlgHom_pa1 : p1ForgetAlgHom R (pa1 (withPin := false) R) = pa1 (withPin := true) R := by
  simp [pa1, p1ForgetAlgHom_pA]
lemma p1ForgetAlgHom_pb0 : p1ForgetAlgHom R (pb0 (withPin := false) R) = pb0 (withPin := true) R := by
  simp [pb0, p1ForgetAlgHom_pA]
lemma p1ForgetAlgHom_pb1 : p1ForgetAlgHom R (pb1 (withPin := false) R) = pb1 (withPin := true) R := by
  simp [pb1, p1ForgetAlgHom_pA]
lemma p1ForgetAlgHom_spa0 : p1ForgetAlgHom R (spa0 (withPin := false) R) = spa0 (withPin := true) R := by
  simp [spa0, p1ForgetAlgHom_pA]
lemma p1ForgetAlgHom_spa1 : p1ForgetAlgHom R (spa1 (withPin := false) R) = spa1 (withPin := true) R := by
  simp [spa1, p1ForgetAlgHom_pA]
lemma p1ForgetAlgHom_spa2 : p1ForgetAlgHom R (spa2 (withPin := false) R) = spa2 (withPin := true) R := by
  simp [spa2, p1ForgetAlgHom_pA]
lemma p1ForgetAlgHom_spb0 : p1ForgetAlgHom R (spb0 (withPin := false) R) = spb0 (withPin := true) R := by
  simp [spb0, p1ForgetAlgHom_pA]
lemma p1ForgetAlgHom_spb1 : p1ForgetAlgHom R (spb1 (withPin := false) R) = spb1 (withPin := true) R := by
  simp [spb1, p1ForgetAlgHom_pA]
lemma p1ForgetAlgHom_spb2 : p1ForgetAlgHom R (spb2 (withPin := false) R) = spb2 (withPin := true) R := by
  simp [spb2, p1ForgetAlgHom_pA]

abbrev dtSizeF (k : Fin 10) : ℕ :=
  @DrinfeldTest.size R _ 8 (p1DiagQuiver false) (p1QD R false) (p1TestsU R false k)

abbrev dtSizeT (k : Fin 10) : ℕ :=
  @DrinfeldTest.size R _ 8 (p1DiagQuiver true) (p1QD R true) (p1TestsU R true k)

lemma p1TestsU_size (k : Fin 10) : dtSizeF R k = dtSizeT R k := by
  fin_cases k <;> rfl

lemma p1TestsU_v (k : Fin 10) (a : Fin (dtSizeF R k)) :
    @DrinfeldTest.v R _ 8 (p1DiagQuiver false) (p1QD R false) (p1TestsU R false k) a =
      @DrinfeldTest.v R _ 8 (p1DiagQuiver true) (p1QD R true) (p1TestsU R true k)
        (cast (congrArg Fin (p1TestsU_size R k)) a) := by
  fin_cases k <;> rfl

lemma p1TestsU_deg (k : Fin 10) (a : Fin (dtSizeF R k)) :
    @DrinfeldTest.deg R _ 8 (p1DiagQuiver false) (p1QD R false) (p1TestsU R false k) a =
      @DrinfeldTest.deg R _ 8 (p1DiagQuiver true) (p1QD R true) (p1TestsU R true k)
        (cast (congrArg Fin (p1TestsU_size R k)) a) := by
  fin_cases k <;> rfl

lemma p1ForgetAlgHom_tele3 (φ φ' : Fin 3 → pathAlgebra R (P1V false))
    (φR : Fin 4 → pathAlgebra R (P1V false)) (φ'R : Fin 2 → pathAlgebra R (P1V false))
    (ψ ψ' : Fin 3 → pathAlgebra R (P1V true))
    (ψR : Fin 4 → pathAlgebra R (P1V true)) (ψ'R : Fin 2 → pathAlgebra R (P1V true))
    (h1 : ∀ k, p1ForgetAlgHom R (φ k) = ψ k) (h2 : ∀ k, p1ForgetAlgHom R (φR k) = ψR k)
    (h3 : ∀ k, p1ForgetAlgHom R (φ' k) = ψ' k) (h4 : ∀ k, p1ForgetAlgHom R (φ'R k) = ψ'R k) :
    p1ForgetAlgHom R (tele3 R φ φR (at_ R) φ' φ'R) = tele3 R ψ ψR (at_ R) ψ' ψ'R := by
  simp only [tele3, map_sub, map_add, map_mul, h1, h2, h3, h4, at_, xQ, yQ, xR, p1ForgetAlgHom_pA]

lemma p1ForgetAlgHom_tele4 (φ φ' : Fin 4 → pathAlgebra R (P1V false))
    (φR : Fin 5 → pathAlgebra R (P1V false)) (φ'R : Fin 3 → pathAlgebra R (P1V false))
    (ψ ψ' : Fin 4 → pathAlgebra R (P1V true))
    (ψR : Fin 5 → pathAlgebra R (P1V true)) (ψ'R : Fin 3 → pathAlgebra R (P1V true))
    (h1 : ∀ k, p1ForgetAlgHom R (φ k) = ψ k) (h2 : ∀ k, p1ForgetAlgHom R (φR k) = ψR k)
    (h3 : ∀ k, p1ForgetAlgHom R (φ' k) = ψ' k) (h4 : ∀ k, p1ForgetAlgHom R (φ'R k) = ψ'R k) :
    p1ForgetAlgHom R (tele4 R φ φR (at_ R) φ' φ'R) = tele4 R ψ ψR (at_ R) ψ' ψ'R := by
  simp only [tele4, map_sub, map_add, map_mul, h1, h2, h3, h4, at_, xQ, yQ, xR, p1ForgetAlgHom_pA]

set_option maxHeartbeats 400000 in
lemma p1ForgetAlgHom_p1TestsU_delta (k : Fin 10) (a b : Fin (dtSizeF R k)) :
    p1ForgetAlgHom R (@DrinfeldTest.δ R _ 8 (p1DiagQuiver false) (p1QD R false) (p1TestsU R false k) a b) =
      @DrinfeldTest.δ R _ 8 (p1DiagQuiver true) (p1QD R true) (p1TestsU R true k)
        (cast (congrArg Fin (p1TestsU_size R k)) a) (cast (congrArg Fin (p1TestsU_size R k)) b) := by
  have hval : ∀ {n m : ℕ} (h : Fin n = Fin m) (x : Fin n), (cast h x).1 = x.1 := by
    intro n m h x
    have hnm : n = m := by have := congrArg (fun T ↦ @Nat.card T) h; simpa using this
    subst hnm; rfl
  have ha_a : ∀ i, p1ForgetAlgHom R (aa R i) = aa R i := fun i ↦ p1ForgetAlgHom_pA R _ rfl
  have ha_b : ∀ i, p1ForgetAlgHom R (ab R i) = ab R i := fun i ↦ p1ForgetAlgHom_pA R _ rfl
  have ha_c : ∀ i, p1ForgetAlgHom R (ac R i) = ac R i := fun i ↦ p1ForgetAlgHom_pA R _ rfl
  have ha_aR : ∀ i, p1ForgetAlgHom R (aaR R i) = aaR R i := fun i ↦ p1ForgetAlgHom_pA R _ rfl
  have ha_bR : ∀ i, p1ForgetAlgHom R (abR R i) = abR R i := fun i ↦ p1ForgetAlgHom_pA R _ rfl
  have ha_cR : ∀ i, p1ForgetAlgHom R (acR R i) = acR R i := fun i ↦ p1ForgetAlgHom_pA R _ rfl
  have ha_q0 : ∀ i, p1ForgetAlgHom R (aq0 R i) = aq0 R i := fun i ↦ p1ForgetAlgHom_pA R _ rfl
  have ha_q1 : ∀ i, p1ForgetAlgHom R (aq1 R i) = aq1 R i := fun i ↦ p1ForgetAlgHom_pA R _ rfl
  have ha_q0R : ∀ i, p1ForgetAlgHom R (aq0R R i) = aq0R R i := fun i ↦ p1ForgetAlgHom_pA R _ rfl
  have ha_q1R : ∀ i, p1ForgetAlgHom R (aq1R R i) = aq1R R i := fun i ↦ p1ForgetAlgHom_pA R _ rfl
  have ha_V : ∀ i, p1ForgetAlgHom R (aV R i) = aV R i := fun i ↦ p1ForgetAlgHom_pA R _ rfl
  have ha_VR : ∀ i, p1ForgetAlgHom R (aVR R i) = aVR R i := fun i ↦ p1ForgetAlgHom_pA R _ rfl
  fin_cases k
  · rw [show cast (congrArg Fin (p1TestsU_size R 0)) a = a from cast_eq _ a,
        show cast (congrArg Fin (p1TestsU_size R 0)) b = b from cast_eq _ b]
    fin_cases a <;> fin_cases b <;> simp [p1TestsU, p1TestTInv, mkP1Test, at_, p1ForgetAlgHom_pA]
  · rw [show cast (congrArg Fin (p1TestsU_size R 1)) a = a from cast_eq _ a,
        show cast (congrArg Fin (p1TestsU_size R 1)) b = b from cast_eq _ b]
    fin_cases a <;> fin_cases b <;> simp [p1TestsU, p1TestP0Zero, mkCone3, mkP1Test, yP, p1ForgetAlgHom_pa0, p1ForgetAlgHom_spa0, p1ForgetAlgHom_pA]
  · rw [show cast (congrArg Fin (p1TestsU_size R 2)) a = a from cast_eq _ a,
        show cast (congrArg Fin (p1TestsU_size R 2)) b = b from cast_eq _ b]
    fin_cases a <;> fin_cases b <;> simp [p1TestsU, p1TestP1Inf, mkCone3, mkP1Test, xP, p1ForgetAlgHom_pb1, p1ForgetAlgHom_spb2, p1ForgetAlgHom_pA]
  · rw [show cast (congrArg Fin (p1TestsU_size R 3)) a = a from cast_eq _ a,
        show cast (congrArg Fin (p1TestsU_size R 3)) b = b from cast_eq _ b]
    dsimp only [p1TestsU, p1TestQ1Zero, mkFork3, mkP1Test]
    split <;> simp [xQ, yQ, at_, aq1, aq1R, p1ForgetAlgHom_pA]
  · rw [show cast (congrArg Fin (p1TestsU_size R 4)) a = a from cast_eq _ a,
        show cast (congrArg Fin (p1TestsU_size R 4)) b = b from cast_eq _ b]
    dsimp only [p1TestsU, p1TestQ0Inf, mkFork3, mkP1Test]
    split <;> simp [xQ, yQ, at_, aq0, aq0R, p1ForgetAlgHom_pA]
  · rw [show cast (congrArg Fin (p1TestsU_size R 5)) a = a from cast_eq _ a,
        show cast (congrArg Fin (p1TestsU_size R 5)) b = b from cast_eq _ b]
    dsimp only [p1TestsU, p1TestTri1_0, mkP1Test]
    split <;> simp [p1ForgetAlgHom_pA, p1ForgetAlgHom_pa0, p1ForgetAlgHom_pa1, p1ForgetAlgHom_pb0, p1ForgetAlgHom_pb1,
      xR, yR, ah1, ac, acR, ar1, ha_c, ha_cR, ha_a, ha_b, xP, yP, ah0]
  · rw [show cast (congrArg Fin (p1TestsU_size R 6)) a = a from cast_eq _ a,
        show cast (congrArg Fin (p1TestsU_size R 6)) b = b from cast_eq _ b]
    dsimp only [p1TestsU, p1TestTri1_1, mkP1Test]
    split <;> first | exact map_zero _ | simp only [map_zero, map_neg, map_mul, map_add, map_sub,
      tri1Alpha, tri1Beta, tri1Gamma, p1ForgetAlgHom_pA, p1ForgetAlgHom_pa0, p1ForgetAlgHom_pa1,
      p1ForgetAlgHom_pb0, p1ForgetAlgHom_pb1, p1ForgetAlgHom_spa0, p1ForgetAlgHom_spa1, p1ForgetAlgHom_spa2,
      p1ForgetAlgHom_spb0, p1ForgetAlgHom_spb1, p1ForgetAlgHom_spb2, xR, yR, ah1, ac, acR, ar1, xP, yP, ah0]
  · rw [show cast (congrArg Fin (p1TestsU_size R 7)) a = a from cast_eq _ a,
        show cast (congrArg Fin (p1TestsU_size R 7)) b = b from cast_eq _ b]
    have hIn : ∀ m, p1ForgetAlgHom R (tri2_0In R m) = tri2_0In R m := fun m ↦ by
      unfold tri2_0In; split <;> simp [ha_a, ha_b, ha_c]
    have hOut : ∀ m, p1ForgetAlgHom R (tri2_0Out R m) = tri2_0Out R m := fun m ↦ by
      unfold tri2_0Out; split <;> simp [at_, ha_q0, ha_q1, ha_V, p1ForgetAlgHom_pA]
    dsimp only [p1TestsU, p1TestTri2_0, mkP1Test]
    split_ifs <;> simp only [map_zero, hIn, hOut, ar2, p1ForgetAlgHom_pA]
  · have hIn0 : ∀ m, p1ForgetAlgHom R (tri2_1In0 R m) = tri2_1In0 R m := fun m ↦ by
      unfold tri2_1In0; split <;> simp [ha_aR, ha_bR, ha_cR]
    have hIn1 : ∀ m, p1ForgetAlgHom R (tri2_1In1 R m) = tri2_1In1 R m := fun m ↦ by
      unfold tri2_1In1; split <;> simp [ha_a, ha_b, ha_c]
    have hIn2 : ∀ m, p1ForgetAlgHom R (tri2_1In2 R m) = tri2_1In2 R m := fun m ↦ by
      unfold tri2_1In2; split <;> simp [ha_a, ha_b, ha_c]
    have hOut : ∀ m, p1ForgetAlgHom R (tri2_1Out R m) = tri2_1Out R m := fun m ↦ by
      unfold tri2_1Out; split <;> simp [at_, xQ, yQ, ha_q0, ha_q1, ha_V, p1ForgetAlgHom_pA]
    have hCorr : p1ForgetAlgHom R (tri2_1Corr2 (withPin := false) R) = tri2_1Corr2 R := by
      simp [tri2_1Corr2, tele3, tele4, ha_a, ha_b, ha_c, ha_aR, ha_bR, ha_cR, ha_q0, ha_q1,
        ha_q0R, ha_q1R, ha_V, ha_VR, at_, xQ, yQ, xR, p1ForgetAlgHom_pA]
    have hr2S : p1ForgetAlgHom R (pA (withPin := false) R .rel2S rfl) = pA R .rel2S rfl :=
      p1ForgetAlgHom_pA R .rel2S rfl
    change p1ForgetAlgHom R (tri2_1Del R a b) = tri2_1Del R a b
    unfold tri2_1Del
    split_ifs <;> simp only [map_zero, map_neg, map_mul, map_add, map_sub, hIn0, hIn1, hIn2, hOut,
      hCorr, hr2S, xR, yR, xQ, yQ, ar2, p1ForgetAlgHom_pA]
  · rw [show cast (congrArg Fin (p1TestsU_size R 9)) a = a from cast_eq _ a,
        show cast (congrArg Fin (p1TestsU_size R 9)) b = b from cast_eq _ b]
    dsimp only [p1TestsU, p1TestUInf, mkInfTest, mkP1Test]
    split <;> simp only [map_zero, map_neg, map_mul, map_add, map_sub, uInfF, uInfH,
      xR, xQ, yQ, at_, ab, abR, ac, acR, av, avR, aq0, aV, p1ForgetAlgHom_pA]

/-- View `p1ForgetHom R` as a DG algebra hom `p1Alg R false → p1Alg R true`. -/
abbrev p1AlgForget : (p1Alg R false).Hom (p1Alg R true) := p1ForgetHom R

/-- Underlying `DrinSolution` defining `p1LocForgetU`. -/
def p1LocForgetUSol :
    @DrinSolution R _ 8 (p1DiagQuiver false) (p1QD R false) (Fin 10)
      (p1TestsU R false) (p1LocU R true) ((p1LocUHom R true).comp (p1AlgForget R)) :=
  let base : (p1Alg R false).Hom (p1LocU R true) := (p1LocUHom R true).comp (p1AlgForget R)
  have hidem : ∀ v : Fin 8,
      base.toAlgebraHom (@vertexIdempotent R (Fin 8) _ (p1DiagQuiver false) v) =
        @vertexIdempotent R _ _ (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)) v := fun v ↦ by
    change (p1LocUHom R true).toAlgebraHom (p1ForgetAlgHom R (eP1 (withPin := false) R v)) = _
    rw [p1ForgetAlgHom_eP1]
    exact @drinInclAlg_vertexIdempotent R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true) v
  @DrinSolution.mk R _ 8 (p1DiagQuiver false) (p1QD R false) (Fin 10)
    (p1TestsU R false) (p1LocU R true) base
    (fun k a b ↦
      @drinGen R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true) k
        (cast (congrArg Fin (p1TestsU_size R k)) a) (cast (congrArg Fin (p1TestsU_size R k)) b))
    (fun k a b ↦ by
      rw [p1TestsU_deg R k a, p1TestsU_deg R k b]
      exact @drinGen_mem R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true) k
        (cast (congrArg Fin (p1TestsU_size R k)) a) (cast (congrArg Fin (p1TestsU_size R k)) b))
    (fun k a b ↦ by
      rw [hidem, p1TestsU_v R k a]
      exact @drinGen_l R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true) k
        (cast (congrArg Fin (p1TestsU_size R k)) a) (cast (congrArg Fin (p1TestsU_size R k)) b))
    (fun k a b ↦ by
      rw [hidem, p1TestsU_v R k b]
      exact @drinGen_r R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true) k
        (cast (congrArg Fin (p1TestsU_size R k)) a) (cast (congrArg Fin (p1TestsU_size R k)) b))
    (fun k a b ↦ by
      let ca := cast (congrArg Fin (p1TestsU_size R k)) a
      let cb := cast (congrArg Fin (p1TestsU_size R k)) b
      let e : Fin (dtSizeF R k) ≃ Fin (dtSizeT R k) := finCongr (p1TestsU_size R k)
      have hfc : ∀ {n m : ℕ} (h : n = m) (x : Fin n), (finCongr h x : Fin m) = cast (congrArg Fin h) x := by
        rintro n _ rfl x; rfl
      have he : ∀ x : Fin (dtSizeF R k), e x = cast (congrArg Fin (p1TestsU_size R k)) x :=
        hfc (p1TestsU_size R k)
      refine (@drin_d_gen R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true) k ca cb).trans ?_
      dsimp only [drinGenBoundary, drinDelta, dSign]
      have hsum_cast : ∀ (g : Fin (dtSizeT R k) → (p1LocU R true).A),
          ∑ c : Fin (dtSizeT R k), g c =
            ∑ c : Fin (dtSizeF R k), g (cast (congrArg Fin (p1TestsU_size R k)) c) := fun g ↦ by
        rw [← Equiv.sum_comp e]; exact Finset.sum_congr rfl fun c _ ↦ by rw [he]
      have hca_eq : (ca = cb) ↔ (a = b) := by
        rw [show ca = e a from (he a).symm, show cb = e b from (he b).symm]; exact e.apply_eq_iff_eq
      refine congrArg₂ (· - ·) (congrArg₂ (· - ·) ?_ ?_) ?_
      · by_cases hab : a = b
        · rw [ite_eq_left (hca_eq.mpr hab), ite_eq_left hab, ← p1TestsU_deg R k a]
          congr 1; rw [← p1TestsU_v R k a, ← hidem]
        · rw [ite_eq_right (fun h ↦ hab (hca_eq.mp h)), ite_eq_right hab]; rfl
      · rw [← p1TestsU_deg R k a]; congr 1
        refine (hsum_cast _).trans (Finset.sum_congr rfl fun c _ ↦ ?_)
        congr 1
        exact congrArg (p1LocUHom R true).toAlgebraHom (p1ForgetAlgHom_p1TestsU_delta R k a c).symm
      · rw [← p1TestsU_deg R k a]; congr 1
        refine (hsum_cast _).trans (Finset.sum_congr rfl fun c _ ↦ ?_)
        congr 1
        exact congrArg (p1LocUHom R true).toAlgebraHom (p1ForgetAlgHom_p1TestsU_delta R k c b).symm)

/-- Canonical DG algebra inclusion `p1LocU R false → p1LocU R true`. -/
def p1LocForgetU : (p1LocU R false).Hom (p1LocU R true) :=
  @DrinSolution.dgHom R _ 8 (p1DiagQuiver false) (p1QD R false) (Fin 10)
    (p1TestsU R false) (p1LocU R true) ((p1LocUHom R true).comp (p1AlgForget R)) (p1LocForgetUSol R)

lemma p1LocForgetU_apply_incl (x : (p1Alg R false).A) :
    (p1LocForgetU R).toAlgebraHom ((p1LocUHom R false).toAlgebraHom x) =
      (p1LocUHom R true).toAlgebraHom ((p1AlgForget R).toAlgebraHom x) :=
  @DrinSolution.incl R _ 8 (p1DiagQuiver false) (p1QD R false) (Fin 10)
    (p1TestsU R false) (p1LocU R true) ((p1LocUHom R true).comp (p1AlgForget R)) (p1LocForgetUSol R) x

lemma p1LocForgetU_apply_gen (k : Fin 10) (a b : Fin (dtSizeF R k)) :
    (p1LocForgetU R).toAlgebraHom
      (@drinGen R _ 8 (p1DiagQuiver false) (p1QD R false) (Fin 10) (p1TestsU R false) k a b) =
      @drinGen R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true) k
        (cast (congrArg Fin (p1TestsU_size R k)) a) (cast (congrArg Fin (p1TestsU_size R k)) b) :=
  @DrinSolution.gen R _ 8 (p1DiagQuiver false) (p1QD R false) (Fin 10)
    (p1TestsU R false) (p1LocU R true) ((p1LocUHom R true).comp (p1AlgForget R)) (p1LocForgetUSol R) k a b

abbrev dtVSizeF (k : Fin 10 ⊕ Fin 2) : ℕ :=
  @DrinfeldTest.size R _ 8 (p1DiagQuiver false) (p1QD R false) (p1TestsV R false k)

abbrev dtVSizeT (k : Fin 10 ⊕ Fin 2) : ℕ :=
  @DrinfeldTest.size R _ 8 (p1DiagQuiver true) (p1QD R true) (p1TestsV R true k)

lemma p1TestsV_size (k : Fin 10 ⊕ Fin 2) : dtVSizeF R k = dtVSizeT R k := by
  rcases k with k | k
  · exact p1TestsU_size R k
  · fin_cases k <;> rfl

lemma p1TestsV_v (k : Fin 10 ⊕ Fin 2) (a : Fin (dtVSizeF R k)) :
    @DrinfeldTest.v R _ 8 (p1DiagQuiver false) (p1QD R false) (p1TestsV R false k) a =
      @DrinfeldTest.v R _ 8 (p1DiagQuiver true) (p1QD R true) (p1TestsV R true k)
        (cast (congrArg Fin (p1TestsV_size R k)) a) := by
  rcases k with k | k
  · exact p1TestsU_v R k a
  · fin_cases k <;> rfl

lemma p1TestsV_deg (k : Fin 10 ⊕ Fin 2) (a : Fin (dtVSizeF R k)) :
    @DrinfeldTest.deg R _ 8 (p1DiagQuiver false) (p1QD R false) (p1TestsV R false k) a =
      @DrinfeldTest.deg R _ 8 (p1DiagQuiver true) (p1QD R true) (p1TestsV R true k)
        (cast (congrArg Fin (p1TestsV_size R k)) a) := by
  rcases k with k | k
  · exact p1TestsU_deg R k a
  · fin_cases k <;> rfl

lemma p1ForgetAlgHom_p1TestsV_delta (k : Fin 10 ⊕ Fin 2) (a b : Fin (dtVSizeF R k)) :
    p1ForgetAlgHom R (@DrinfeldTest.δ R _ 8 (p1DiagQuiver false) (p1QD R false) (p1TestsV R false k) a b) =
      @DrinfeldTest.δ R _ 8 (p1DiagQuiver true) (p1QD R true) (p1TestsV R true k)
        (cast (congrArg Fin (p1TestsV_size R k)) a) (cast (congrArg Fin (p1TestsV_size R k)) b) := by
  rcases k with k | k
  · exact p1ForgetAlgHom_p1TestsU_delta R k a b
  · fin_cases k
    · rw [show cast (congrArg Fin (p1TestsV_size R (.inr 0))) a = a from cast_eq _ a,
          show cast (congrArg Fin (p1TestsV_size R (.inr 0))) b = b from cast_eq _ b]
      dsimp only [p1TestsV, p1TestVInf, mkInfTest, mkP1Test]
      split <;> simp only [map_zero, map_neg, map_mul, map_add, map_sub, uInfF, uInfH,
        xR, xQ, yQ, at_, ab, abR, ac, acR, av, avR, aq0, aq1, aV, p1ForgetAlgHom_pA]
    · rw [show cast (congrArg Fin (p1TestsV_size R (.inr 1))) a = a from cast_eq _ a,
          show cast (congrArg Fin (p1TestsV_size R (.inr 1))) b = b from cast_eq _ b]
      dsimp only [p1TestsV, p1TestVZero, mkCone3, mkP1Test]
      split <;> simp only [map_zero, map_neg, map_mul, map_add, map_sub, p1ForgetAlgHom_pa0,
        p1ForgetAlgHom_spa0, yP, ab, abR, aiota1, aiota00, aiotaRY, p1ForgetAlgHom_pA]

/-- Underlying `DrinSolution` defining `p1LocForgetV`. -/
def p1LocForgetVSol :
    @DrinSolution R _ 8 (p1DiagQuiver false) (p1QD R false) (Fin 10 ⊕ Fin 2)
      (p1TestsV R false) (p1LocV R true) ((p1LocVHom R true).comp (p1AlgForget R)) :=
  let base : (p1Alg R false).Hom (p1LocV R true) := (p1LocVHom R true).comp (p1AlgForget R)
  have hidem : ∀ v : Fin 8,
      base.toAlgebraHom (@vertexIdempotent R (Fin 8) _ (p1DiagQuiver false) v) =
        @vertexIdempotent R _ _ (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)) v := fun v ↦ by
    change (p1LocVHom R true).toAlgebraHom (p1ForgetAlgHom R (eP1 (withPin := false) R v)) = _
    rw [p1ForgetAlgHom_eP1]
    exact @drinInclAlg_vertexIdempotent R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true) v
  @DrinSolution.mk R _ 8 (p1DiagQuiver false) (p1QD R false) (Fin 10 ⊕ Fin 2)
    (p1TestsV R false) (p1LocV R true) base
    (fun k a b ↦
      @drinGen R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true) k
        (cast (congrArg Fin (p1TestsV_size R k)) a) (cast (congrArg Fin (p1TestsV_size R k)) b))
    (fun k a b ↦ by
      rw [p1TestsV_deg R k a, p1TestsV_deg R k b]
      exact @drinGen_mem R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true) k
        (cast (congrArg Fin (p1TestsV_size R k)) a) (cast (congrArg Fin (p1TestsV_size R k)) b))
    (fun k a b ↦ by
      rw [hidem, p1TestsV_v R k a]
      exact @drinGen_l R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true) k
        (cast (congrArg Fin (p1TestsV_size R k)) a) (cast (congrArg Fin (p1TestsV_size R k)) b))
    (fun k a b ↦ by
      rw [hidem, p1TestsV_v R k b]
      exact @drinGen_r R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true) k
        (cast (congrArg Fin (p1TestsV_size R k)) a) (cast (congrArg Fin (p1TestsV_size R k)) b))
    (fun k a b ↦ by
      let ca := cast (congrArg Fin (p1TestsV_size R k)) a
      let cb := cast (congrArg Fin (p1TestsV_size R k)) b
      let e : Fin (dtVSizeF R k) ≃ Fin (dtVSizeT R k) := finCongr (p1TestsV_size R k)
      have hfc : ∀ {n m : ℕ} (h : n = m) (x : Fin n), (finCongr h x : Fin m) = cast (congrArg Fin h) x := by
        rintro n _ rfl x; rfl
      have he : ∀ x : Fin (dtVSizeF R k), e x = cast (congrArg Fin (p1TestsV_size R k)) x :=
        hfc (p1TestsV_size R k)
      refine (@drin_d_gen R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true) k ca cb).trans ?_
      dsimp only [drinGenBoundary, drinDelta, dSign]
      have hsum_cast : ∀ (g : Fin (dtVSizeT R k) → (p1LocV R true).A),
          ∑ c : Fin (dtVSizeT R k), g c =
            ∑ c : Fin (dtVSizeF R k), g (cast (congrArg Fin (p1TestsV_size R k)) c) := fun g ↦ by
        rw [← Equiv.sum_comp e]; exact Finset.sum_congr rfl fun c _ ↦ by rw [he]
      have hca_eq : (ca = cb) ↔ (a = b) := by
        rw [show ca = e a from (he a).symm, show cb = e b from (he b).symm]; exact e.apply_eq_iff_eq
      refine congrArg₂ (· - ·) (congrArg₂ (· - ·) ?_ ?_) ?_
      · by_cases hab : a = b
        · rw [ite_eq_left (hca_eq.mpr hab), ite_eq_left hab, ← p1TestsV_deg R k a]
          congr 1; rw [← p1TestsV_v R k a, ← hidem]
        · rw [ite_eq_right (fun h ↦ hab (hca_eq.mp h)), ite_eq_right hab]; rfl
      · rw [← p1TestsV_deg R k a]; congr 1
        refine (hsum_cast _).trans (Finset.sum_congr rfl fun c _ ↦ ?_)
        congr 1
        exact congrArg (p1LocVHom R true).toAlgebraHom (p1ForgetAlgHom_p1TestsV_delta R k a c).symm
      · rw [← p1TestsV_deg R k a]; congr 1
        refine (hsum_cast _).trans (Finset.sum_congr rfl fun c _ ↦ ?_)
        congr 1
        exact congrArg (p1LocVHom R true).toAlgebraHom (p1ForgetAlgHom_p1TestsV_delta R k c b).symm)

/-- Canonical DG algebra inclusion `p1LocV R false → p1LocV R true`. -/
def p1LocForgetV : (p1LocV R false).Hom (p1LocV R true) :=
  @DrinSolution.dgHom R _ 8 (p1DiagQuiver false) (p1QD R false) (Fin 10 ⊕ Fin 2)
    (p1TestsV R false) (p1LocV R true) ((p1LocVHom R true).comp (p1AlgForget R)) (p1LocForgetVSol R)

lemma p1LocForgetV_apply_incl (x : (p1Alg R false).A) :
    (p1LocForgetV R).toAlgebraHom ((p1LocVHom R false).toAlgebraHom x) =
      (p1LocVHom R true).toAlgebraHom ((p1AlgForget R).toAlgebraHom x) :=
  @DrinSolution.incl R _ 8 (p1DiagQuiver false) (p1QD R false) (Fin 10 ⊕ Fin 2)
    (p1TestsV R false) (p1LocV R true) ((p1LocVHom R true).comp (p1AlgForget R)) (p1LocForgetVSol R) x

lemma p1LocForgetV_apply_gen (k : Fin 10 ⊕ Fin 2) (a b : Fin (dtVSizeF R k)) :
    (p1LocForgetV R).toAlgebraHom
      (@drinGen R _ 8 (p1DiagQuiver false) (p1QD R false) (Fin 10 ⊕ Fin 2) (p1TestsV R false) k a b) =
      @drinGen R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true) k
        (cast (congrArg Fin (p1TestsV_size R k)) a) (cast (congrArg Fin (p1TestsV_size R k)) b) :=
  @DrinSolution.gen R _ 8 (p1DiagQuiver false) (p1QD R false) (Fin 10 ⊕ Fin 2)
    (p1TestsV R false) (p1LocV R true) ((p1LocVHom R true).comp (p1AlgForget R)) (p1LocForgetVSol R) k a b

lemma p1ForgetAlgHom_p1SuccDelta (j i : SuccIdx) :
    p1ForgetAlgHom R (p1SuccDelta R false j i) = p1SuccDelta R true j i := by
  unfold p1SuccDelta; split <;> simp [p1ForgetAlgHom_pA]

lemma p1LocForgetU_succF (j : SuccIdx) :
    (p1LocForgetU R).toAlgebraHom ((p1SuccDataU R false).f j) = (p1SuccDataU R true).f j := by
  exact (p1LocForgetU_apply_incl R _).trans (congrArg (p1LocUHom R true).toAlgebraHom (p1ForgetAlgHom_eP1 R j.base))

lemma p1LocForgetU_succDelta (j i : SuccIdx) :
    (p1LocForgetU R).toAlgebraHom ((p1SuccDataU R false).δ j i) = (p1SuccDataU R true).δ j i := by
  exact (p1LocForgetU_apply_incl R _).trans (congrArg (p1LocUHom R true).toAlgebraHom (p1ForgetAlgHom_p1SuccDelta R j i))

/-- Push forward a matrix in `TwistEnd.Mat (p1SuccDataU R false)` along `p1LocForgetU R` into
`TwistEnd.Mat (p1SuccDataU R true)` (entrywise application of `p1LocForgetU`). -/
def p1SuccForgetAlg :
    TwistEnd.Mat (p1SuccDataU R false) →ₐ[R] TwistEnd.Mat (p1SuccDataU R true) where
  toFun M := ⟨Matrix.of fun j i ↦ (p1LocForgetU R).toAlgebraHom (TwistEnd.val (p1SuccDataU R false) M j i),
    fun j i ↦ by
      dsimp only [Matrix.of_apply]
      rw [← p1LocForgetU_succF R j, ← p1LocForgetU_succF R i, ← map_mul, ← map_mul,
        (M.cut j i).1, (M.cut j i).2]
      exact ⟨rfl, rfl⟩⟩
  map_one' := TwistEnd.ext _ fun j i ↦ by
    change (p1LocForgetU R).toAlgebraHom (Matrix.diagonal (p1SuccDataU R false).f j i) =
      Matrix.diagonal (p1SuccDataU R true).f j i
    by_cases h : j = i
    · subst h; rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, p1LocForgetU_succF]
    · rw [Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ h, map_zero]
  map_mul' M N := TwistEnd.ext _ fun j i ↦ by
    change (p1LocForgetU R).toAlgebraHom (∑ l, TwistEnd.val _ M j l * TwistEnd.val _ N l i) =
      ∑ l, (p1LocForgetU R).toAlgebraHom (TwistEnd.val _ M j l) *
        (p1LocForgetU R).toAlgebraHom (TwistEnd.val _ N l i)
    rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ map_mul _ _ _
  map_zero' := TwistEnd.ext _ fun _ _ ↦ (p1LocForgetU R).toAlgebraHom.map_zero
  map_add' M N := TwistEnd.ext _ fun j i ↦ (p1LocForgetU R).toAlgebraHom.map_add _ _
  commutes' c := TwistEnd.ext _ fun j i ↦ by
    change (p1LocForgetU R).toAlgebraHom (c • Matrix.diagonal (p1SuccDataU R false).f j i) =
      c • Matrix.diagonal (p1SuccDataU R true).f j i
    rw [map_smul]
    by_cases h : j = i
    · subst h; rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, p1LocForgetU_succF]
    · rw [Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ h, map_zero, smul_zero]

/-- DG algebra homomorphism pushing forward `TwistEnd.dga (p1SuccDataU R false)` to
`TwistEnd.dga (p1SuccDataU R true)` along `p1LocForgetU R`. -/
def p1SuccForgetHom :
    (TwistEnd.dga (p1SuccDataU R false)).Hom (TwistEnd.dga (p1SuccDataU R true)) where
  toAlgebraHom := p1SuccForgetAlg R
  map_grading m M hM j i := (p1LocForgetU R).map_grading _ _ (hM j i)
  map_d M := TwistEnd.ext _ fun j l ↦ by
    have hsign : ∀ a : (p1LocU R false).A,
        (p1LocForgetU R).toAlgebraHom (signTwist (p1LocU R false) a) =
          signTwist (p1LocU R true) ((p1LocForgetU R).toAlgebraHom a) := fun a ↦ by
      induction a using DirectSum.Decomposition.inductionOn (p1LocU R false).grading with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | homogeneous x =>
        rw [signTwist_of_mem (p1LocU R false) x.2, map_zsmul,
          signTwist_of_mem (p1LocU R true) ((p1LocForgetU R).map_grading _ _ x.2)]
    change (p1LocForgetU R).toAlgebraHom (TwistEnd.dFun (p1SuccDataU R false) M j l) =
      TwistEnd.dFun (p1SuccDataU R true) (p1SuccForgetAlg R M) j l
    simp only [TwistEnd.dFun, map_sub, map_add, map_sum, map_mul, map_zsmul,
      (p1LocForgetU R).map_d, hsign, p1LocForgetU_succDelta]
    rfl

end PinForget

end IntegralARC.ProjectiveLine
