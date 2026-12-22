/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.InfReduction
public import IntegralARC.ProjectiveLine.SuccNu
public import IntegralARC.ProjectiveLine.SuccTri1
public import IntegralARC.ProjectiveLine.SuccTriBasic

/-! # Acyclicity of `rel3C0`, `rel3C1`, and the `∞` successor tests (`p1TestUInf`, `p1TestVInf`)

1. Proves `rel3C0_acyclic` and `rel3C1_acyclic` over `p1LocU R withPin` directly from
   `succC0_acyclic` and `succC1_acyclic` via a degree shift `+1` and vertex sign change.
2. Given `D : SuccNuRel3Data R withPin` and `G : SuccGammaData R withPin D`, extracts the
   point-`∞` homotopy `D' = ν₂(r1c 3) + β · sR` satisfying `c|_∞ · D' + b|_∞ · b' ≈ ν|_∞`
   (using `p1TestQ0Inf`, `p1TestTInv`, `isAcyclic_kInf`, and `G.d_g0` at `(2, 1), (2, 2), (3, 0),
   (3, 1), (3, 2)`).
3. Reduces the 24-generator induced complexes `induceTestSub ... (p1TestUInf)` and
   `induceTestSub ... (p1TestVInf)` via 8 unit Gaussian eliminations (`isAcyclic_of_diagGauss` with
   vanishing Schur complement), a `TInv` split, and an elementary row operation (for `VInf`) to a
   6-vertex complex `tInf6`, decouples `Q0Inf` via `s = (sQ, sA, sR)` to a 3-vertex complex `tInf3`,
   and proves `tInf3` acyclic by comparing with `p1TestUInf` through `isAcyclic_kInf`.
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra
  IntegralARC.Lift IntegralARC.Lift.FiniteDirectedDGA
  IntegralARC.Kernel IntegralARC.Kernel.TwistCol
open scoped BigOperators

/-! ## Section 1: General `p1LocU` and `TwistCol` helpers -/

section Helpers

variable {R : Type} [CommRing R] {withPin : Bool}

private abbrev U (R : Type) [CommRing R] (withPin : Bool) := p1LocU R withPin

private lemma u_zero : p1U (withPin := withPin) R 0 = 0 :=
  (p1LocUHom R withPin).toAlgebraHom.map_zero

private lemma u_zeroA :
    (p1LocUHom R withPin).toAlgebraHom (0 : (p1Alg R withPin).A) = 0 :=
  (p1LocUHom R withPin).toAlgebraHom.map_zero

private lemma u_zeroP :
    (p1LocUHom R withPin).toAlgebraHom (0 : pathAlgebra R (P1V withPin)) = 0 :=
  map_zero (p1LocUHom R withPin).toAlgebraHom

private lemma u_neg (x : pathAlgebra R (P1V withPin)) : p1U R (-x) = -p1U R x :=
  (p1LocUHom R withPin).toAlgebraHom.map_neg x

private lemma u_add (x y : pathAlgebra R (P1V withPin)) : p1U R (x + y) = p1U R x + p1U R y :=
  (p1LocUHom R withPin).toAlgebraHom.map_add x y

private lemma u_sub (x y : pathAlgebra R (P1V withPin)) : p1U R (x - y) = p1U R x - p1U R y :=
  (p1LocUHom R withPin).toAlgebraHom.map_sub x y

private lemma u_mul (x y : pathAlgebra R (P1V withPin)) : p1U R (x * y) = p1U R x * p1U R y :=
  (p1LocUHom R withPin).toAlgebraHom.map_mul x y

private lemma u_d (x : pathAlgebra R (P1V withPin)) :
    (U R withPin).d (p1U R x) = p1U R (dP1 R x) :=
  ((p1LocUHom R withPin).map_d x).symm

private lemma u_c0_d {a b : P1V withPin} {x : pathAlgebra R (P1V withPin)}
    (hx : Closed0 R a b x) : (U R withPin).d (p1U R x) = 0 :=
  (u_d x).trans (by rw [hx.closed, u_zero])

private lemma u_d_mul0 {x y : (U R withPin).A} (hx : x ∈ (U R withPin).grading 0) :
    (U R withPin).d (x * y) = (U R withPin).d x * y + x * (U R withPin).d y := by
  rw [DGA.leibniz_left (U R withPin) hx, Int.negOnePow_zero, Units.val_one, one_zsmul]

private lemma u_d_mul0_closed {x y : (U R withPin).A} (hx : x ∈ (U R withPin).grading 0)
    (hdx : (U R withPin).d x = 0) :
    (U R withPin).d (x * y) = x * (U R withPin).d y := by
  rw [u_d_mul0 hx, hdx, zero_mul, zero_add]

private lemma u_d_mul_m1 {x y : (U R withPin).A} (hx : x ∈ (U R withPin).grading (-1)) :
    (U R withPin).d (x * y) = (U R withPin).d x * y - x * (U R withPin).d y := by
  rw [DGA.leibniz_left (U R withPin) hx,
    show ((-1 : ℤ).negOnePow : ℤ) = -1 by decide, neg_one_zsmul, sub_eq_add_neg]

private lemma u_d_mul_m2 {x y : (U R withPin).A} (hx : x ∈ (U R withPin).grading (-2)) :
    (U R withPin).d (x * y) = (U R withPin).d x * y + x * (U R withPin).d y := by
  rw [DGA.leibniz_left (U R withPin) hx,
    show ((-2 : ℤ).negOnePow : ℤ) = 1 by decide, one_zsmul]

private lemma u_d_mul_right0 {m : ℤ} {x y : (U R withPin).A}
    (hx : x ∈ (U R withPin).grading m) (hdy : (U R withPin).d y = 0) :
    (U R withPin).d (x * y) = (U R withPin).d x * y := by
  rw [DGA.leibniz_left (U R withPin) hx, hdy, mul_zero, smul_zero, add_zero]

private lemma u_e4_mem : p1U (withPin := withPin) R (eP1 R 4) ∈ (U R withPin).grading 0 :=
  p1U_mem R (eP1_mem R 4)

private lemma u_e4_idem :
    p1U (withPin := withPin) R (eP1 R 4) * p1U R (eP1 R 4) = p1U R (eP1 R 4) := by
  rw [← u_mul, eP1_idem]

private lemma u_e4_d : (U R withPin).d (p1U (withPin := withPin) R (eP1 R 4)) = 0 :=
  (u_d (eP1 R 4)).trans (by rw [eP1_d, u_zero])

private lemma u_left_spec {a b : P1V withPin} {d : ℤ} {x : pathAlgebra R (P1V withPin)}
    (hx : HasSpec R a b d x) (va : Fin 8) (hva : a = P1V.of withPin va) :
    p1U R (eP1 R va) * p1U R x = p1U R x := by
  rw [← u_mul]; exact congrArg (p1U R) (eP1_mul_left R (hva ▸ hx) va)

private lemma u_right_spec {a b : P1V withPin} {d : ℤ} {x : pathAlgebra R (P1V withPin)}
    (hx : HasSpec R a b d x) (vb : Fin 8) (hvb : b = P1V.of withPin vb) :
    p1U R x * p1U R (eP1 R vb) = p1U R x := by
  rw [← u_mul]; exact congrArg (p1U R) (mul_eP1_right R (hvb ▸ hx) vb)

private lemma isAcyclic_of_reindex {A : DifferentialGradedAlgebra.{0, 0} R}
    {ι ι' : Type} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']
    {T : Data A ι} (e : ι' ≃ ι) (h : IsAcyclic (reindex T e)) : IsAcyclic T :=
  isAcyclic_of_congr (fun i ↦ by simp [reindex]) (fun i ↦ by simp [reindex])
    (fun j i ↦ by simp [reindex]) (isAcyclic_reindex e.symm h)

private lemma np_0 : ((0 : ℤ).negOnePow : ℤ) = 1 := rfl
private lemma np_1 : ((1 : ℤ).negOnePow : ℤ) = -1 := rfl
private lemma np_m1 : ((-1 : ℤ).negOnePow : ℤ) = -1 := rfl
private lemma np_m2 : ((-2 : ℤ).negOnePow : ℤ) = 1 := rfl

private lemma eq_neg_of_neg_eq {G : Type} [AddGroup G] {a b : G} (h : -a = b) : a = -b := by
  rw [← neg_neg a, h]

private lemma gr_mul_eq {d1 d2 d : ℤ} {x y : (U R withPin).A}
    (hx : x ∈ (U R withPin).grading d1) (hy : y ∈ (U R withPin).grading d2) (h : d1 + d2 = d) :
    x * y ∈ (U R withPin).grading d :=
  h ▸ SetLike.mul_mem_graded hx hy

private lemma val_cut_l (M : TwistEnd.Mat (p1SuccDataU R withPin)) (j i : SuccIdx) :
    p1U R (eP1 R j.base) * TwistEnd.val (p1SuccDataU R withPin) M j i =
      TwistEnd.val (p1SuccDataU R withPin) M j i :=
  (M.cut j i).1

private lemma val_cut_r (M : TwistEnd.Mat (p1SuccDataU R withPin)) (j i : SuccIdx) :
    TwistEnd.val (p1SuccDataU R withPin) M j i * p1U R (eP1 R i.base) =
      TwistEnd.val (p1SuccDataU R withPin) M j i :=
  (M.cut j i).2

private lemma isAcyclic_of_elemRowZeroCol' {A : DifferentialGradedAlgebra.{0, 0} R}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : Data A ι) (a b : ι) (hab : a ≠ b) (hdeg : T.deg a = T.deg b)
    (hcol : ∀ j, T.δ j a = 0)
    (u : A.A) (hu_mem : u ∈ A.grading 0) (hdu : A.d u = 0) (hu_l : T.f a * u = u)
    (hE : IsAcyclic (elemRowZeroCol T a b hdeg hcol u hu_mem hdu hu_l)) :
    IsAcyclic T := by
  let E := elemRowZeroCol T a b hdeg hcol u hu_mem hdu hu_l
  have hsgn : sgn T a = sgn T b := by change ((T.deg a).negOnePow : ℤ) = _; rw [hdeg]
  have hdu' : ∀ w : A.A, A.d (u * w) = u * A.d w := fun w ↦ by
    rw [DGA.leibniz_left A hu_mem, hdu, zero_mul, zero_add, Int.negOnePow_zero, Units.val_one, one_zsmul]
  refine acyclic_of_exists_d_eq fun m x hx hdx ↦ ?_
  let x' : (module E).M := (⟨fun j ↦ ent T x j + if j = a then u * ent T x b else 0, fun j ↦ by
    dsimp only [E, elemRowZeroCol]; rw [mul_add, f_ent]; congr 1
    split_ifs with hj
    · subst hj; rw [← mul_assoc, hu_l]
    · exact mul_zero _⟩ : sub E)
  have hx' : x' ∈ (module E).grading (m + 1) := fun j ↦ by
    change ent T x j + (if j = a then u * ent T x b else 0) ∈ A.grading (m + 1 - T.deg j)
    refine Submodule.add_mem _ ((mem_grading_iff T).mp hx j) ?_
    split_ifs with hj
    · subst hj
      have hm := SetLike.mul_mem_graded hu_mem ((mem_grading_iff T).mp hx b)
      rwa [zero_add, ← hdeg] at hm
    · exact Submodule.zero_mem _
  have hdx' : (module E).d x' = 0 := ent_ext E (funext fun j ↦ by
    rw [ent_d]
    have hmul : ∀ i : ι, E.δ j i * ent E x' i =
        (T.δ j i + if j = a then u * T.δ b i else 0) * ent T x i := fun i ↦ by
      change (T.δ j i + if j = a then u * T.δ b i else 0) *
        (ent T x i + if i = a then u * ent T x b else 0) = _
      by_cases hi : i = a
      · subst hi; simp [hcol]
      · simp [hi]
    simp_rw [hmul]
    have hja := congrArg (ent T · j) hdx; rw [ent_d] at hja; change _ = 0 at hja
    have hba := congrArg (ent T · b) hdx; rw [ent_d] at hba; change _ = 0 at hba
    change ∑ i, _ + sgn T j • A.d (ent T x j + if j = a then u * ent T x b else 0) = 0
    by_cases hj : j = a
    · subst hj
      simp only [↓reduceIte, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum,
        map_add, hdu', smul_add, hsgn, ← mul_smul_comm]
      have hre : ∀ {G : Type} [AddCommGroup G] (p q r s : G), p + q + (r + s) = (p + r) + (q + s) :=
        fun _ _ _ _ ↦ by abel
      rw [hre, ← hsgn, hja, zero_add, ← mul_add, hsgn, hba, mul_zero]
    · simp only [hj, ↓reduceIte, add_zero]; exact hja)
  obtain ⟨y', hy', hdy'⟩ := DifferentialGradedModule.exists_d_eq_of_acyclic hE m x' hx' hdx'
  let y : (module T).M := (⟨fun j ↦ ent E y' j - if j = a then u * ent E y' b else 0, fun j ↦ by
    rw [mul_sub, show T.f j * ent E y' j = ent E y' j from f_ent E y' j]; congr 1
    split_ifs with hj
    · subst hj; rw [← mul_assoc, hu_l]
    · exact mul_zero _⟩ : sub T)
  refine ⟨y, fun j ↦ ?_, ent_ext T (funext fun j ↦ ?_)⟩
  · change ent E y' j - (if j = a then u * ent E y' b else 0) ∈ A.grading (m - T.deg j)
    refine Submodule.sub_mem _ ((mem_grading_iff E).mp hy' j) ?_
    split_ifs with hj
    · subst hj
      have hm := SetLike.mul_mem_graded hu_mem ((mem_grading_iff E).mp hy' b)
      change u * ent E y' b ∈ A.grading (0 + (m - T.deg b)) at hm
      rwa [zero_add, ← hdeg] at hm
    · exact Submodule.zero_mem _
  · rw [ent_d]
    have hmul : ∀ i : ι, T.δ j i * ent T y i = T.δ j i * ent E y' i := fun i ↦ by
      change T.δ j i * (ent E y' i - if i = a then u * ent E y' b else 0) = _
      by_cases hi : i = a
      · subst hi; simp [hcol]
      · simp [hi]
    simp_rw [hmul]
    have hj' := congrArg (ent E · j) hdy'; rw [ent_d] at hj'
    change ∑ i, (T.δ j i + if j = a then u * T.δ b i else 0) * ent E y' i +
      sgn T j • A.d (ent E y' j) = ent T x j + if j = a then u * ent T x b else 0 at hj'
    have hb' := congrArg (ent E · b) hdy'; rw [ent_d] at hb'
    change ∑ i, (T.δ b i + if b = a then u * T.δ b i else 0) * ent E y' i +
      sgn T b • A.d (ent E y' b) = ent T x b + if b = a then u * ent T x b else 0 at hb'
    simp only [hab.symm, ↓reduceIte, add_zero] at hb'
    change ∑ i, T.δ j i * ent E y' i +
      sgn T j • A.d (ent E y' j - if j = a then u * ent E y' b else 0) = ent T x j
    by_cases hj : j = a
    · subst hj
      simp only [↓reduceIte, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum] at hj'
      simp only [↓reduceIte, map_sub, hdu', smul_sub, ← mul_smul_comm]
      have hre : ∀ {G : Type} [AddCommGroup G] (p q r s t v : G),
          p + q + r = s + t → q + v = t → p + (r - v) = s :=
        fun p q r s t v h1 h2 ↦ by
          have : p + (r - v) = (p + q + r) - (q + v) := by abel
          rw [this, h1, h2]; abel
      rw [hsgn] at hj' ⊢
      exact hre _ _ _ _ _ _ hj' (by rw [← mul_add, hb'])
    · simp only [hj, ↓reduceIte, add_zero] at hj'
      simp only [hj, ↓reduceIte, sub_zero]; exact hj'

/-- The 3-vertex complex `r0q (6, 0), r1a 2 (4, 0) --(xQ, t * q0_2 * yQ)--> r1q (7, -1)` over `p1Alg`. -/
def q0InfT (R : Type) [CommRing R] (withPin : Bool) : Data (p1Alg R withPin) (Fin 3) :=
  mkP1Col 3 ![6, 4, 7] ![0, 0, -1]
    (fun j i ↦ match j.1, i.1 with
      | 0, 2 => xQ R
      | 1, 2 => at_ R * aq0 R 2 * yQ R
      | _, _ => 0)
    (fun j i ↦ by
      fin_cases j <;> fin_cases i <;> first
        | exact HasSpec.zero R
        | exact (c0_xQ R).spec
        | exact (((c0_t R).mul (c0_aq0 R 2)).mul (c0_yQ R)).spec)
    (fun j l ↦ by
      fin_cases j <;> fin_cases l <;>
        simp [Fin.sum_univ_three, (c0_xQ R).closed, (((c0_t R).mul (c0_aq0 R 2)).mul (c0_yQ R)).closed])

set_option maxHeartbeats 800000 in
theorem q0InfT_acyclic (R : Type) [CommRing R] (withPin : Bool) :
    IsAcyclic (push (p1LocUHom R withPin) (q0InfT R withPin)) := by
  let T3 : Data (p1Alg R withPin) (Fin 3) :=
    @DrinfeldTest.toTwistCol R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) (p1TestsU R withPin 4)
  let T' := q0InfT R withPin
  let F : MapData T3 T' :=
    { φ := fun j i ↦ match j.1, i.1 with
        | 0, 1 => eP1 R 6
        | 1, 0 => at_ R
        | 2, 2 => eP1 R 7
        | _, _ => 0
      mem := fun j i ↦ by
        fin_cases j <;> fin_cases i
        · exact Submodule.zero_mem _
        · exact (hs_eP1 R 6).deg
        · exact Submodule.zero_mem _
        · exact (c0_t R).spec.deg
        · exact Submodule.zero_mem _
        · exact Submodule.zero_mem _
        · exact Submodule.zero_mem _
        · exact Submodule.zero_mem _
        · exact (hs_eP1 R 7).deg
      left := fun j i ↦ by
        fin_cases j <;> fin_cases i <;>
          (dsimp only; first
            | exact eP1_idem R 6
            | exact eP1_idem R 7
            | exact (c0_t R).spec.left
            | exact mul_zero _)
      right := fun j i ↦ by
        fin_cases j <;> fin_cases i <;>
          (dsimp only; first
            | exact eP1_idem R 6
            | exact eP1_idem R 7
            | exact (c0_t R).spec.right
            | exact zero_mul _)
      chain := fun j l ↦ by
        let φ0 : Fin 3 → Fin 3 → pathAlgebra R (P1V withPin) := fun j i ↦
          match j.1, i.1 with | 0, 1 => eP1 R 6 | 1, 0 => at_ R | 2, 2 => eP1 R 7 | _, _ => 0
        let d' : Fin 3 → Fin 3 → pathAlgebra R (P1V withPin) := fun j i ↦
          match j.1, i.1 with | 0, 2 => xQ R | 1, 2 => at_ R * aq0 R 2 * yQ R | _, _ => 0
        let d3 : Fin 3 → Fin 3 → pathAlgebra R (P1V withPin) := fun j i ↦
          match j.1, i.1 with | 0, 2 => aq0 R 2 * yQ R | 1, 2 => xQ R | _, _ => 0
        have h : ∀ j l : Fin 3,
            ∑ k : Fin 3, d' j k * φ0 k l + ((![0, 0, -1] : Fin 3 → ℤ) j).negOnePow • dP1 R (φ0 j l) =
              ∑ k : Fin 3, φ0 j k * d3 k l := fun j l ↦ by
          fin_cases j <;> fin_cases l <;>
            simp [Fin.sum_univ_three, φ0, d', d3, eP1_d, (c0_t R).closed,
              eP1_mul_left R (c0_xQ R).spec 6, mul_eP1_right R (c0_xQ R).spec 7,
              mul_eP1_right R (c0_yQ R).spec 7, mul_assoc]
        exact h j l }
  refine isAcyclic_target_of_cone (pushMapData (p1LocUHom R withPin) F)
    (p1TestU_acyclic R withPin 4) ?_
  let C := cone (pushMapData (p1LocUHom R withPin) F)
  have hC0 : ∀ j i : Fin 3 ⊕ Fin 3, (cone F).δ j i = 0 → C.δ j i = 0 := by
    rintro (j | j) (i | i) h <;> dsimp only [C, cone, pushMapData, push] at h ⊢
    · exact (congrArg (p1LocUHom R withPin).toAlgebraHom h).trans u_zeroA
    · exact (congrArg (p1LocUHom R withPin).toAlgebraHom h).trans u_zeroA
    · rw [← map_neg (p1LocUHom R withPin).toAlgebraHom, h]; exact u_zeroA
  let p : Fin 3 ⊕ Fin 3 → Bool | .inl 1 | .inr 0 => true | _ => false
  have hp : ∀ j i : Fin 3 ⊕ Fin 3, p i = true → ¬ p j = true → C.δ j i = 0 := fun j i hi hj ↦
    hC0 j i (by
      rcases j with j | j <;> rcases i with i | i <;> fin_cases j <;> fin_cases i <;>
        first | rfl | exact neg_zero | (simp [p] at hi; done) | (simp [p] at hj; done))
  refine isAcyclic_of_split C (fun x ↦ p x = true) hp ?_ ?_
  · let eS : { x : Fin 3 ⊕ Fin 3 // p x = true } ≃ Fin 2 :=
      { toFun := fun ⟨x, _⟩ ↦ match x with | .inl _ => 0 | .inr _ => 1
        invFun := fun k ↦ match k.1 with | 0 => ⟨.inl 1, rfl⟩ | _ => ⟨.inr 0, rfl⟩
        left_inv := fun ⟨x, hx⟩ ↦ by rcases x with a | a <;> fin_cases a <;> first | rfl | (simp [p] at hx; done)
        right_inv := fun k ↦ by fin_cases k <;> rfl }
    refine isAcyclic_of_congr
      (T₁ := reindex (push (p1LocUHom R withPin)
        (@DrinfeldTest.toTwistCol R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) (p1TestsU R withPin 0))) eS)
      (fun ⟨x, hx⟩ ↦ by rcases x with a | a <;> fin_cases a <;> first | rfl | (simp [p] at hx; done))
      (fun ⟨x, hx⟩ ↦ by rcases x with a | a <;> fin_cases a <;> first | rfl | (simp [p] at hx; done))
      (fun ⟨j, hj⟩ ⟨i, hi⟩ ↦ by
        rcases j with j | j <;> rcases i with i | i <;> fin_cases j <;> fin_cases i <;>
          first | (simp [p] at hj; done) | (simp [p] at hi; done) |
            (dsimp only [subBy, reindex, push]; first
              | rfl
              | exact u_zeroA.trans (hC0 _ _ rfl).symm
              | exact u_zeroA.trans (hC0 _ _ neg_zero).symm))
      (isAcyclic_reindex eS (p1TestU_acyclic R withPin 0))
  · let eQ : Fin 2 ⊕ Fin 2 ≃ { x : Fin 3 ⊕ Fin 3 // ¬ p x = true } :=
      { toFun
          | .inl 0 => ⟨.inl 0, by simp [p]⟩ | .inl 1 => ⟨.inl 2, by simp [p]⟩
          | .inr 0 => ⟨.inr 1, by simp [p]⟩ | .inr 1 => ⟨.inr 2, by simp [p]⟩
        invFun := fun ⟨x, _⟩ ↦ match x with
          | .inl 0 => .inl 0 | .inl 2 => .inl 1 | .inr 1 => .inr 0 | .inr 2 => .inr 1 | _ => .inl 0
        left_inv := fun x ↦ by rcases x with a | a <;> fin_cases a <;> rfl
        right_inv := fun ⟨x, hx⟩ ↦ by rcases x with a | a <;> fin_cases a <;> first | rfl | (simp [p] at hx; done) }
    refine isAcyclic_of_reindex eQ (isAcyclic_pairMatch _ (fun _ ↦ 1)
      (fun a ↦ by fin_cases a <;> rfl)
      (fun a ↦ by fin_cases a <;> rfl)
      (fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl)
      (fun a b ↦ by
        fin_cases a <;> fin_cases b
        · exact (one_zsmul _).symm
        · exact u_zeroA
        · exact u_zeroA
        · exact (one_zsmul _).symm))

end Helpers

/-! ## Section 2: Acyclicity of `rel3C0` and `rel3C1` -/

section Rel3Acyclic

theorem rel3C0_acyclic (R : Type) [CommRing R] (withPin : Bool) :
    IsAcyclic (push (p1LocUHom R withPin) (rel3C0 R withPin)) := by
  let ε : Fin 6 → ℤˣ := fun i ↦ if i.1 = 0 then -1 else 1
  refine isAcyclic_of_congr
    (T₁ := changeSign (shift (push (p1LocUHom R withPin) (succC0Data R withPin)) 1) ε)
    (fun i ↦ by fin_cases i <;> rfl)
    (fun i ↦ by fin_cases i <;> rfl)
    (fun j i ↦ ?_)
    (isAcyclic_changeSign ε (isAcyclic_shift 1 (succC0_acyclic R withPin)))
  fin_cases j <;> fin_cases i <;>
    simp only [changeSign, shift, push, rel3C0, rel3C0Mat, succC0Data, mkP1Col, ε,
      Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_ofNat, Fin.val_mk,
      Nat.reduceEqDiff, ↓reduceIte, Int.negOnePow_one, Units.val_mul, Units.val_neg, Units.val_one,
      mul_one, one_mul, neg_mul, neg_neg, one_zsmul, neg_one_zsmul] <;>
    first | rfl | exact (congrArg Neg.neg (u_zero (R := R) (withPin := withPin))).trans (neg_zero.trans u_zero.symm) |
      exact (u_neg _).symm

set_option maxHeartbeats 400000 in
theorem rel3C1_acyclic (R : Type) [CommRing R] (withPin : Bool) :
    IsAcyclic (push (p1LocUHom R withPin) (rel3C1 R withPin)) := by
  let ε : Fin 8 → ℤˣ := fun i ↦ if i.1 = 0 then -1 else 1
  refine isAcyclic_of_congr
    (T₁ := changeSign (shift (push (p1LocUHom R withPin) (succC1Data R withPin)) 1) ε)
    (fun i ↦ by fin_cases i <;> rfl)
    (fun i ↦ by fin_cases i <;> rfl)
    (fun j i ↦ ?_)
    (isAcyclic_changeSign ε (isAcyclic_shift 1 (succC1_acyclic R withPin)))
  fin_cases j <;> fin_cases i <;>
    simp only [changeSign, shift, push, rel3C1, rel3C1Mat, succC1Data, mkP1Col, ε,
      Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_ofNat, Fin.val_mk,
      Nat.reduceEqDiff, ↓reduceIte, Int.negOnePow_one, Units.val_mul, Units.val_neg, Units.val_one,
      mul_one, one_mul, neg_mul, neg_neg, one_zsmul, neg_one_zsmul] <;>
    first | rfl | exact (congrArg Neg.neg (u_zero (R := R) (withPin := withPin))).trans (neg_zero.trans u_zero.symm) |
      exact (u_neg _).symm.trans (congrArg (p1U R) (neg_neg _))

end Rel3Acyclic

/-! ## Section 3: Point-`∞` homotopy `c|_∞ · D' + b|_∞ · b' ≈ ν|_∞` -/

section NuInfHomotopy

variable (R : Type) [CommRing R] {withPin : Bool}

private abbrev qInf1 : pathAlgebra R (P1V withPin) :=
  aa R 0 * at_ R * aq0 R 1 + aa R 1 * at_ R * aq0 R 2 +
  ab R 0 * at_ R * aq1 R 1 + ab R 1 * at_ R * aq1 R 2 -
  ac R 0 * at_ R * aV R 1 - ac R 1 * at_ R * aV R 2 - ac R 2 * at_ R * aV R 3

private abbrev qInfR : pathAlgebra R (P1V withPin) :=
  rm1J0_r0q_x R - abR R 0 * at_ R * aq1 R 0 + abR R 1 * at_ R * aq1 R 1 + abR R 2 * at_ R * aq1 R 2

private lemma c0_qInf1 : Closed0 (withPin := withPin) R 3 6 (qInf1 R) :=
  (((((((c0_aa R 0).mul (c0_t R)).mul (c0_aq0 R 1)).add
    (((c0_aa R 1).mul (c0_t R)).mul (c0_aq0 R 2))).add
    (((c0_ab R 0).mul (c0_t R)).mul (c0_aq1 R 1))).add
    (((c0_ab R 1).mul (c0_t R)).mul (c0_aq1 R 2))).sub
    (((c0_ac R 0).mul (c0_t R)).mul (c0_aV R 1))).sub
    (((c0_ac R 1).mul (c0_t R)).mul (c0_aV R 2)) |>.sub
    (((c0_ac R 2).mul (c0_t R)).mul (c0_aV R 3))

private lemma hs_qInfR : HasSpec (withPin := withPin) R 2 6 (-1) (qInfR R) :=
  ((((hs_rm1J0_r0q_x R).sub
    (((HasSpec.ofLabel R (.abvR 1 0) rfl).mul (c0_t R).spec).mul (c0_aq1 R 0).spec)).add
    (((HasSpec.ofLabel R (.abvR 1 1) rfl).mul (c0_t R).spec).mul (c0_aq1 R 1).spec)).add
    (((HasSpec.ofLabel R (.abvR 1 2) rfl).mul (c0_t R).spec).mul (c0_aq1 R 2).spec))

private lemma dP1_qInfR : dP1 (withPin := withPin) R (qInfR R) = xR R * qInf1 R := by
  have ht : ∀ (k : Fin 4) (l : Fin 3),
      dP1 (withPin := withPin) R (abR R k * at_ R * aq1 R l) =
        p1LabelBoundary R (.abvR 1 k) * at_ R * aq1 R l := fun k l ↦ by
    rw [dP1_mul_right_closed R ((HasSpec.ofLabel R (.abvR 1 k) rfl).mul (c0_t R).spec) (c0_aq1 R l).closed,
      dP1_mul_right_closed R (HasSpec.ofLabel R (.abvR 1 k) rfl) (c0_t R).closed, dP1_pA]
  unfold qInfR qInf1
  rw [map_add, map_add, map_sub, dP1_rm1J0_r0q_x, ht 0 0, ht 1 1, ht 2 2]
  simp only [p1LabelBoundary, sub_mul, add_mul, mul_add, mul_sub, mul_assoc]
  abel

private lemma path_sR_id :
    -(dP1 (withPin := withPin) R (pA R .rel2S rfl)) + qInfR R * xQ R + aaR R 3 * αInf R =
      acR R 4 * βInf R - abR R 3 * at_ R * aq1 R 2 * yQ R +
      xR R * (iotaW R - aa R 0 * at_ R * aq0R R 0 - aa R 1 * at_ R * aq0R R 1 +
        ac R 0 * at_ R * aVR R 0 + ac R 1 * at_ R * aVR R 1 + ac R 2 * at_ R * aVR R 2) := by
  rw [dP1_ar2S]
  unfold qInfR αInf βInf rm1J0_r0q_x tele3 tele4 iotaW
  simp only [add_mul, sub_mul, mul_add, mul_sub, mul_neg, neg_mul, neg_neg, mul_assoc]
  abel

private lemma val_sDU_e_col {m : ℤ} {M : SMatU R withPin}
    (hM : M ∈ TwistEnd.gr (p1SuccDataU R withPin) m) (j : SuccIdx) :
    TwistEnd.val (p1SuccDataU R withPin) (sDU R M) j .e =
      (∑ i : SuccIdx, p1U R (p1SuccDelta R withPin j i) * TwistEnd.val _ M i .e) +
      (j.deg.negOnePow : ℤ) • (U R withPin).d (TwistEnd.val _ M j .e) := by
  rw [TwistEnd.val_dLin_homog _ hM j .e]
  have h0 : ∑ i : SuccIdx, TwistEnd.val _ M j i * (p1SuccDataU R withPin).δ i .e = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      have : p1SuccDelta R withPin i .e = 0 := by cases i <;> rfl
      change _ * p1U R (p1SuccDelta R withPin i .e) = 0; rw [this, u_zero, mul_zero]
  rw [h0, smul_zero, sub_zero]; rfl

private lemma val_succXR_mul_e (M : SMatU R withPin) (j : SuccIdx) :
    TwistEnd.val (p1SuccDataU R withPin) (uOf R (succXR R) * M) j .e =
      match j with
      | .r0a k => TwistEnd.val _ M (.r1a k.castSucc) .e + p1U R (at_ R * aq0R R k) * TwistEnd.val _ M .r1q .e
      | .r0b k => TwistEnd.val _ M (.r1b k.castSucc) .e
      | .r0c k => TwistEnd.val _ M (.r1c k.castSucc) .e - p1U R (at_ R * aVR R k) * TwistEnd.val _ M .r1q .e
      | .r0q => p1U R (xQ R) * TwistEnd.val _ M .r1q .e
      | _ => 0 := by
  change ∑ i : SuccIdx, p1U R (sVal R (succXR R) j i) * TwistEnd.val _ M i .e = _
  have hs : ∀ (a b : SuccIdx) {d : ℤ} {x : pathAlgebra R (P1V withPin)}
      (hx : HasSpec R (P1V.of withPin a.base) (P1V.of withPin b.base) d x),
      ∑ i : SuccIdx, p1U R (sVal R (sSingle R a b x) j i) * TwistEnd.val _ M i .e =
        if j = a then p1U R x * TwistEnd.val _ M b .e else 0 := fun a b _ _ hx ↦ by
    rw [Finset.sum_eq_single b (fun i _ hi ↦ by
      rw [val_sSingle_spec R hx, ite_eq_right (fun ⟨_, h⟩ ↦ hi h), u_zero, zero_mul]) (by simp),
      val_sSingle_spec R hx]
    by_cases hja : j = a
    · subst hja; simp
    · simp [hja, u_zero]
  unfold succXR
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, Fin.isValue, Fin.reduceCastSucc,
    sVal_add, u_add, add_mul, Finset.sum_add_distrib]
  rw [hs (.r0a 0) (.r1a 0) (hs_eP1 R 4), hs (.r0a 1) (.r1a 1) (hs_eP1 R 4),
    hs (.r0b 0) (.r1b 0) (hs_eP1 R 4), hs (.r0b 1) (.r1b 1) (hs_eP1 R 4),
    hs (.r0c 0) (.r1c 0) (hs_eP1 R 4), hs (.r0c 1) (.r1c 1) (hs_eP1 R 4),
    hs (.r0c 2) (.r1c 2) (hs_eP1 R 4), hs .r0q .r1q (c0_xQ R).spec,
    hs (.r0a 0) .r1q ((c0_t R).spec.mul (HasSpec.ofLabel R (.qR 0 0) rfl)),
    hs (.r0a 1) .r1q ((c0_t R).spec.mul (HasSpec.ofLabel R (.qR 0 1) rfl)),
    hs (.r0c 0) .r1q ((c0_t R).spec.mul (HasSpec.ofLabel R (.vzR 0 0) rfl)).neg,
    hs (.r0c 1) .r1q ((c0_t R).spec.mul (HasSpec.ofLabel R (.vzR 0 1) rfl)).neg,
    hs (.r0c 2) .r1q ((c0_t R).spec.mul (HasSpec.ofLabel R (.vzR 0 2) rfl)).neg]
  cases j with
  | r0a k | r0b k | r0c k =>
    fin_cases k <;>
      simp [u_neg, neg_mul, sub_eq_add_neg,
        show p1U R (eP1 R 4) * TwistEnd.val _ M (.r1a 0) .e = _ from val_cut_l M (.r1a 0) .e,
        show p1U R (eP1 R 4) * TwistEnd.val _ M (.r1a 1) .e = _ from val_cut_l M (.r1a 1) .e,
        show p1U R (eP1 R 4) * TwistEnd.val _ M (.r1b 0) .e = _ from val_cut_l M (.r1b 0) .e,
        show p1U R (eP1 R 4) * TwistEnd.val _ M (.r1b 1) .e = _ from val_cut_l M (.r1b 1) .e,
        show p1U R (eP1 R 4) * TwistEnd.val _ M (.r1c 0) .e = _ from val_cut_l M (.r1c 0) .e,
        show p1U R (eP1 R 4) * TwistEnd.val _ M (.r1c 1) .e = _ from val_cut_l M (.r1c 1) .e,
        show p1U R (eP1 R 4) * TwistEnd.val _ M (.r1c 2) .e = _ from val_cut_l M (.r1c 2) .e]
  | r0q => simp
  | _ => simp

private lemma val_succYR_r0q_mul_e (M : SMatU R withPin) :
    TwistEnd.val (p1SuccDataU R withPin) (uOf R (succYR R) * M) .r0q .e =
      p1U R (yQ R) * TwistEnd.val _ M .r1q .e := by
  change ∑ i : SuccIdx, p1U R (sVal R (succYR R) .r0q i) * TwistEnd.val _ M i .e = _
  rw [Finset.sum_eq_single .r1q (fun i _ hi ↦ by
    unfold succYR; simp [sVal_add, sVal_sum, val_sSingle, hi, u_zero]) (by simp)]
  unfold succYR
  simp only [sVal_add, sVal_sum, val_sSingle, SuccIdx.base, reduceCtorEq, false_and, ↓reduceIte,
    Finset.sum_const_zero, add_zero, zero_add, and_self,
    show eP1 R (6 : Fin 8) * yQ R = yQ R from eP1_mul_left R (c0_yQ R).spec 6,
    show yQ R * eP1 R (7 : Fin 8) = yQ R from mul_eP1_right R (c0_yQ R).spec 7]

private lemma d_nu_entry (D : SuccNuRel3Data R withPin) (m : Fin 3) (j : SuccIdx) :
    (U R withPin).d (TwistEnd.val _ (D.nu m) j .e) =
      match j with
      | .r1a k => -(p1U R (at_ R * aq0 R k * yQ R) * TwistEnd.val _ (D.nu m) .r1q .e)
      | .r1b k => -(p1U R (at_ R * aq1 R k * xQ R) * TwistEnd.val _ (D.nu m) .r1q .e)
      | .r1c k => p1U R (at_ R * aV R k * yQ R) * TwistEnd.val _ (D.nu m) .r1q .e
      | .r1q => 0
      | _ => (U R withPin).d (TwistEnd.val _ (D.nu m) j .e) := by
  have h := congrArg (TwistEnd.val (p1SuccDataU R withPin) · j .e) (D.d_nu m)
  rw [val_sDU_e_col R (D.nu_mem m) j, val_u_zero] at h
  cases j with
  | r1a k =>
    rw [Finset.sum_eq_single .r1q (fun i _ hi ↦ by
      have : p1SuccDelta R withPin (.r1a k) i = 0 := by cases i <;> first | rfl | exact absurd rfl hi
      rw [this, u_zero, zero_mul]) (by simp),
      show p1SuccDelta R withPin (.r1a k) .r1q = at_ R * aq0 R k * yQ R from rfl,
      show ((SuccIdx.deg (.r1a k)).negOnePow : ℤ) = 1 from rfl, one_smul] at h
    exact eq_neg_of_add_eq_zero_right h
  | r1b k =>
    rw [Finset.sum_eq_single .r1q (fun i _ hi ↦ by
      have : p1SuccDelta R withPin (.r1b k) i = 0 := by cases i <;> first | rfl | exact absurd rfl hi
      rw [this, u_zero, zero_mul]) (by simp),
      show p1SuccDelta R withPin (.r1b k) .r1q = at_ R * aq1 R k * xQ R from rfl,
      show ((SuccIdx.deg (.r1b k)).negOnePow : ℤ) = 1 from rfl, one_smul] at h
    exact eq_neg_of_add_eq_zero_right h
  | r1c k =>
    rw [Finset.sum_eq_single .r1q (fun i _ hi ↦ by
      have : p1SuccDelta R withPin (.r1c k) i = 0 := by cases i <;> first | rfl | exact absurd rfl hi
      rw [this, u_zero, zero_mul]) (by simp),
      show p1SuccDelta R withPin (.r1c k) .r1q = -(at_ R * aV R k * yQ R) from rfl,
      u_neg, neg_mul, show ((SuccIdx.deg (.r1c k)).negOnePow : ℤ) = 1 from rfl, one_smul] at h
    exact eq_of_sub_eq_zero (by rwa [add_comm, ← sub_eq_add_neg] at h)
  | r1q =>
    rw [Finset.sum_eq_zero (fun i _ ↦ by
      have : p1SuccDelta R withPin .r1q i = 0 := by cases i <;> rfl
      rw [this, u_zero, zero_mul]), zero_add,
      show ((SuccIdx.deg .r1q).negOnePow : ℤ) = -1 from rfl, neg_one_zsmul, neg_eq_zero] at h
    exact h
  | _ => rfl

private lemma d_nuR3_entry (D : SuccNuRel3Data R withPin) (j : SuccIdx) :
    (j.deg.negOnePow : ℤ) • (U R withPin).d (TwistEnd.val _ (D.nuR 3) j .e) +
      p1U R (p1SuccDelta R withPin j .r0q) * TwistEnd.val _ (D.nuR 3) .r0q .e =
      TwistEnd.val _ (uOf R (succXR R) * D.nu 2) j .e := by
  have h := congrArg (TwistEnd.val (p1SuccDataU R withPin) · j .e) D.d_nuR3
  rw [val_sDU_e_col R (D.nuR_mem 3) j] at h
  by_cases hj : j.vert = 2
  · rw [Finset.sum_eq_single .r0q (fun i _ hi ↦ by
      have : p1SuccDelta R withPin j i = 0 := by
        cases j <;> cases i <;> first | rfl | exact absurd rfl hi | simp [SuccIdx.vert] at hj
      rw [this, u_zero, zero_mul]) (by simp)] at h
    rwa [add_comm] at h
  · have h1 : TwistEnd.val _ (D.nuR 3) j .e = 0 := by
      have hc := (D.nuR_cut 3).1
      rw [← hc]
      change ∑ r, p1U R (sVal R (sIdem R 2) j r) * TwistEnd.val _ (D.nuR 3) r .e = 0
      exact Finset.sum_eq_zero fun r _ ↦ by
        rw [val_sIdem, ite_eq_right (fun ⟨_, h2⟩ ↦ hj h2), u_zero, zero_mul]
    have h2 : TwistEnd.val _ (uOf R (succXR R) * D.nu 2) j .e = 0 := by
      rw [val_succXR_mul_e]; cases j <;> first | rfl | simp [SuccIdx.vert] at hj
    have h3 : p1SuccDelta R withPin j .r0q = 0 := by
      cases j <;> first | rfl | simp [SuccIdx.vert] at hj
    rw [h1, h2, h3, map_zero, smul_zero, u_zero, zero_mul, add_zero]

/-- Bundled witnesses from `q0InfT` and `G` for the `∞` reduction. -/
private structure InfSplitData (D : SuccNuRel3Data R withPin) where
  sQ : (U R withPin).A
  sA : (U R withPin).A
  sR : (U R withPin).A
  sQ_mem : sQ ∈ (U R withPin).grading (-1)
  sA_mem : sA ∈ (U R withPin).grading (-1)
  sR_mem : sR ∈ (U R withPin).grading 0
  sQ_l : p1U R (eP1 R 6) * sQ = sQ
  sA_l : p1U R (eP1 R 4) * sA = sA
  sR_l : p1U R (eP1 R 7) * sR = sR
  sR_r : sR * p1U R (eP1 R 4) = sR
  dsQ : p1U R (xQ R) * sR + (U R withPin).d sQ = TwistEnd.val _ (D.nuR 3) .r0q .e
  dsA : p1U R (αInf R) * sR + (U R withPin).d sA = TwistEnd.val _ (D.nu 2) (.r1a 2) .e
  dsR : (U R withPin).d sR = -TwistEnd.val _ (D.nu 2) .r1q .e
  b' : (U R withPin).A
  p1 : (U R withPin).A
  p0 : (U R withPin).A
  b'_mem : b' ∈ (U R withPin).grading 0
  p1_mem : p1 ∈ (U R withPin).grading (-1)
  p0_mem : p0 ∈ (U R withPin).grading (-2)
  b'_l : p1U R (eP1 R 4) * b' = b'
  p1_l : p1U R (eP1 R 3) * p1 = p1
  p0_l : p1U R (eP1 R 2) * p0 = p0
  db' : (U R withPin).d b' = 0
  dp1 : (U R withPin).d p1 =
    p1U R (ac R 3) * (TwistEnd.val _ (D.nu 2) (.r1c 3) .e + p1U R (βInf R) * sR) +
      p1U R (ab R 2) * b' - p1U R (av R 2)
  dp0 : p1U R (xR R) * p1 - (U R withPin).d p0 =
    p1U R (acR R 4) * (TwistEnd.val _ (D.nu 2) (.r1c 3) .e + p1U R (βInf R) * sR) +
      p1U R (abR R 3) * b' - p1U R (avR R 3)

set_option maxHeartbeats 1600000 in
private theorem exists_infSplitData (D : SuccNuRel3Data R withPin) (G : SuccGammaData R withPin D) :
    Nonempty (InfSplitData R D) := by
  let rQ := TwistEnd.val _ (D.nuR 3) .r0q .e
  let nQ := TwistEnd.val _ (D.nu 2) .r1q .e
  let nA : Fin 3 → (U R withPin).A := fun k ↦ TwistEnd.val _ (D.nu 2) (.r1a k) .e
  let nB : Fin 3 → (U R withPin).A := fun k ↦ TwistEnd.val _ (D.nu 2) (.r1b k) .e
  let nC : Fin 4 → (U R withPin).A := fun k ↦ TwistEnd.val _ (D.nu 2) (.r1c k) .e
  let rA : Fin 2 → (U R withPin).A := fun k ↦ TwistEnd.val _ (D.nuR 3) (.r0a k) .e
  let rB : Fin 2 → (U R withPin).A := fun k ↦ TwistEnd.val _ (D.nuR 3) (.r0b k) .e
  let rC : Fin 3 → (U R withPin).A := fun k ↦ TwistEnd.val _ (D.nuR 3) (.r0c k) .e
  have hrQ_d : (U R withPin).d rQ = -(p1U R (xQ R) * nQ) := by
    have h := d_nuR3_entry R D .r0q
    rw [val_succXR_mul_e, show p1SuccDelta R withPin .r0q .r0q = 0 from rfl, u_zero, zero_mul,
      add_zero, show ((SuccIdx.deg .r0q).negOnePow : ℤ) = -1 from rfl, neg_one_zsmul] at h
    exact eq_neg_of_neg_eq h
  have hnA_d : ∀ k, (U R withPin).d (nA k) = -(p1U R (at_ R * aq0 R k * yQ R) * nQ) := fun k ↦
    d_nu_entry R D 2 (.r1a k)
  have hnB_d : ∀ k, (U R withPin).d (nB k) = -(p1U R (at_ R * aq1 R k * xQ R) * nQ) := fun k ↦
    d_nu_entry R D 2 (.r1b k)
  have hnC_d : ∀ k, (U R withPin).d (nC k) = p1U R (at_ R * aV R k * yQ R) * nQ := fun k ↦
    d_nu_entry R D 2 (.r1c k)
  have hnQ_d : (U R withPin).d nQ = 0 := d_nu_entry R D 2 .r1q
  have hrA_eq : ∀ k : Fin 2, nA k.castSucc =
      p1U R (at_ R * aq0 R k.succ) * rQ + (U R withPin).d (rA k) - p1U R (at_ R * aq0R R k) * nQ := by
    intro k; have h := d_nuR3_entry R D (.r0a k)
    rw [val_succXR_mul_e, show p1SuccDelta R withPin (.r0a k) .r0q = at_ R * aq0 R k.succ from rfl,
      show ((SuccIdx.deg (.r0a k)).negOnePow : ℤ) = 1 from rfl, one_smul] at h
    exact eq_sub_of_add_eq (by rw [add_comm] at h; exact h.symm)
  have hrB_eq : ∀ k : Fin 2, nB k.castSucc =
      p1U R (at_ R * aq1 R k.castSucc) * rQ + (U R withPin).d (rB k) := by
    intro k; have h := d_nuR3_entry R D (.r0b k)
    rw [val_succXR_mul_e, show p1SuccDelta R withPin (.r0b k) .r0q = at_ R * aq1 R k.castSucc from rfl,
      show ((SuccIdx.deg (.r0b k)).negOnePow : ℤ) = 1 from rfl, one_smul, add_comm] at h
    exact h.symm
  have hrC_eq : ∀ k : Fin 3, nC k.castSucc =
      -(p1U R (at_ R * aV R k.succ) * rQ) + (U R withPin).d (rC k) + p1U R (at_ R * aVR R k) * nQ := by
    intro k; have h := d_nuR3_entry R D (.r0c k)
    rw [val_succXR_mul_e, show p1SuccDelta R withPin (.r0c k) .r0q = -(at_ R * aV R k.succ) from rfl,
      u_neg, neg_mul, show ((SuccIdx.deg (.r0c k)).negOnePow : ℤ) = 1 from rfl, one_smul,
      add_comm] at h
    exact eq_add_of_sub_eq h.symm
  -- Step 1: solve `d_{q0InfT} (sQ, sA, sR) = (rQ, nA 2, nQ)`.
  let TQ := push (p1LocUHom R withPin) (q0InfT R withPin)
  let zQ : (module TQ).M :=
    (⟨fun | 0 => rQ | 1 => nA 2 | 2 => nQ, fun i ↦ by
      fin_cases i
      · exact (D.nuR 3 |>.cut .r0q .e).1
      · exact (D.nu 2 |>.cut (.r1a 2) .e).1
      · exact (D.nu 2 |>.cut .r1q .e).1⟩ : sub TQ)
  obtain ⟨yQSol, hyQSol_mem, hdyQSol, hyQSol_e⟩ := exists_d_eq_right (q0InfT_acyclic R withPin)
    u_e4_mem u_e4_idem u_e4_d (m := -1) (x := zQ)
    (fun i ↦ by
      fin_cases i
      · exact D.nuR_mem 3 .r0q .e
      · exact D.nu_mem 2 (.r1a 2) .e
      · exact D.nu_mem 2 .r1q .e)
    (ent_ext TQ (funext fun i ↦ by
      rw [ent_d, Fin.sum_univ_three]
      fin_cases i
      · change p1U R 0 * rQ + p1U R 0 * nA 2 + p1U R (xQ R) * nQ + (1 : ℤ) • (U R withPin).d rQ = 0
        simp only [u_zero, zero_mul, zero_add, add_zero, one_smul, hrQ_d, add_neg_cancel]
      · change p1U R 0 * rQ + p1U R 0 * nA 2 + p1U R (αInf R) * nQ + (1 : ℤ) • (U R withPin).d (nA 2) = 0
        simp only [u_zero, zero_mul, zero_add, add_zero, one_smul, hnA_d 2, add_neg_cancel]
      · change p1U R 0 * rQ + p1U R 0 * nA 2 + p1U R 0 * nQ + (-1 : ℤ) • (U R withPin).d nQ = 0
        simp only [u_zero, zero_mul, zero_add, add_zero, hnQ_d, smul_zero]))
    (fun i ↦ by
      fin_cases i
      · exact (D.nuR 3 |>.cut .r0q .e).2
      · exact (D.nu 2 |>.cut (.r1a 2) .e).2
      · exact (D.nu 2 |>.cut .r1q .e).2)
  let sQ := ent TQ yQSol 0; let sA := ent TQ yQSol 1; let sR := ent TQ yQSol 2
  have dsQ : p1U R (xQ R) * sR + (U R withPin).d sQ = rQ := by
    have h := congrArg (ent TQ · 0) hdyQSol; rw [ent_d, Fin.sum_univ_three] at h
    change p1U R 0 * sQ + p1U R 0 * sA + p1U R (xQ R) * sR + (1 : ℤ) • (U R withPin).d sQ = rQ at h
    simpa only [u_zero, zero_mul, zero_add, add_zero, one_smul] using h
  have dsA : p1U R (αInf R) * sR + (U R withPin).d sA = nA 2 := by
    have h := congrArg (ent TQ · 1) hdyQSol; rw [ent_d, Fin.sum_univ_three] at h
    change p1U R 0 * sQ + p1U R 0 * sA + p1U R (αInf R) * sR + (1 : ℤ) • (U R withPin).d sA = nA 2 at h
    simpa only [u_zero, zero_mul, zero_add, add_zero, one_smul] using h
  have dsR : (U R withPin).d sR = -nQ := by
    have h := congrArg (ent TQ · 2) hdyQSol; rw [ent_d, Fin.sum_univ_three] at h
    change p1U R 0 * sQ + p1U R 0 * sA + p1U R 0 * sR + (-1 : ℤ) • (U R withPin).d sR = nQ at h
    simp only [u_zero, zero_mul, zero_add, add_zero, neg_one_zsmul] at h
    exact eq_neg_of_neg_eq h
  have hnQ_eq : nQ = -(U R withPin).d sR := by rw [dsR, neg_neg]
  have hsQ_mem : sQ ∈ (U R withPin).grading (-1) := (mem_grading_iff TQ).mp hyQSol_mem 0
  have hsA_mem : sA ∈ (U R withPin).grading (-1) := (mem_grading_iff TQ).mp hyQSol_mem 1
  have hsR_mem : sR ∈ (U R withPin).grading 0 := (mem_grading_iff TQ).mp hyQSol_mem 2
  -- Step 2: solve `d_{kInf} (z0, z1, sW, z3) = (-G.g0 3 1, -G.g0 3 2, w, 0)`.
  let w : (U R withPin).A := nB 2 - p1U R (at_ R * aq1 R 2) * rQ
  have hw_mem : w ∈ (U R withPin).grading 0 :=
    Submodule.sub_mem _ (D.nu_mem 2 (.r1b 2) .e)
      (gr_mul_eq (p1U_mem R ((c0_t R).mul (c0_aq1 R 2)).spec.deg)
        (show rQ ∈ (U R withPin).grading 0 from D.nuR_mem 3 .r0q .e) rfl)
  have hw_l : p1U R (eP1 R 4) * w = w := by
    dsimp only [w]; rw [mul_sub, show p1U R (eP1 R 4) * nB 2 = nB 2 from val_cut_l (D.nu 2) (.r1b 2) .e,
      ← mul_assoc, u_left_spec ((c0_t R).mul (c0_aq1 R 2)).spec 4 rfl]
  have hw_r : w * p1U R (eP1 R 4) = w := by
    dsimp only [w]; rw [sub_mul, show nB 2 * p1U R (eP1 R 4) = nB 2 from val_cut_r (D.nu 2) (.r1b 2) .e,
      mul_assoc, show rQ * p1U R (eP1 R 4) = rQ from val_cut_r (D.nuR 3) .r0q .e]
  have hw_d : (U R withPin).d w = 0 := by
    dsimp only [w]
    rw [map_sub, u_d_mul0_closed (p1U_mem R ((c0_t R).mul (c0_aq1 R 2)).spec.deg)
      (u_c0_d ((c0_t R).mul (c0_aq1 R 2))), hnB_d 2, hrQ_d, mul_neg, sub_neg_eq_add,
      ← mul_assoc, ← u_mul, neg_add_cancel]
  have hg31 : -(p1U R (xR R) * G.g0 3 2) + (U R withPin).d (G.g0 3 1) = p1U R (abR R 3) * w := by
    have h := G.d_g0 3 1
    simp only [Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      rm1Delta0, rm1Deg0, rm1XR0, Nat.reduceEqDiff, ↓reduceIte, np_0, one_smul, u_zero, u_neg,
      zero_mul, neg_mul, zero_add, add_zero, nuJ0Tot, nuJ0, nuJX, xNu0, rm1KronDiff, sub_zero] at h
    rw [Finset.sum_eq_single .r0q (fun l _ hl ↦ by
        have : rm1J0 (withPin := withPin) R 1 l = 0 := by cases l <;> first | rfl | exact absurd rfl hl
        rw [this, u_zero, zero_mul]) (by simp),
      Finset.sum_eq_single (.r1b 2) (fun l _ hl ↦ by
        have : rm1JX (withPin := withPin) R 1 l = 0 := by
          cases l with | r1b k => (fin_cases k <;> first | rfl | exact absurd rfl hl) | _ => rfl
        rw [this, u_zero, zero_mul]) (by simp)] at h
    simp only [rm1J0, rm1JX, Fin.isValue, Fin.val_one, u_neg, neg_mul, u_mul, mul_assoc,
      sub_neg_eq_add] at h
    rw [h]; dsimp only [w]; rw [mul_sub, u_mul, mul_assoc, sub_eq_add_neg, add_comm]
  have hg32 : -((U R withPin).d (G.g0 3 2)) = p1U R (ab R 2) * w := by
    have h := G.d_g0 3 2
    simp only [Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      rm1Delta0, rm1Deg0, rm1XR0, Nat.reduceEqDiff, ↓reduceIte, np_m1, neg_one_zsmul, u_zero,
      zero_mul, zero_add, add_zero, nuJ0Tot, nuJ0, nuJX, xNu0, rm1KronDiff, sub_zero] at h
    rw [Finset.sum_eq_single .r0q (fun l _ hl ↦ by
        have : rm1J0 (withPin := withPin) R 2 l = 0 := by cases l <;> first | rfl | exact absurd rfl hl
        rw [this, u_zero, zero_mul]) (by simp),
      Finset.sum_eq_single (.r1b 2) (fun l _ hl ↦ by
        have : rm1JX (withPin := withPin) R 2 l = 0 := by
          cases l with | r1b k => (fin_cases k <;> first | rfl | exact absurd rfl hl) | _ => rfl
        rw [this, u_zero, zero_mul]) (by simp)] at h
    simp only [rm1J0, rm1JX, Fin.isValue, Fin.val_two, u_neg, neg_mul, u_mul, mul_assoc,
      sub_neg_eq_add] at h
    rw [h]; dsimp only [w]; rw [mul_sub, u_mul, mul_assoc, sub_eq_add_neg, add_comm]
  let TK := push (p1LocUHom R withPin) (kInf R withPin)
  let zK : (module TK).M :=
    (⟨fun | 0 => -G.g0 3 1 | 1 => -G.g0 3 2 | 2 => w | 3 => 0, fun i ↦ by
      fin_cases i
      · exact (mul_neg _ _).trans (congrArg Neg.neg (G.g0_cut 3 1).1)
      · exact (mul_neg _ _).trans (congrArg Neg.neg (G.g0_cut 3 2).1)
      · exact hw_l
      · exact mul_zero _⟩ : sub TK)
  obtain ⟨yK, hyK_mem, hdyK, _⟩ := exists_d_eq_right (isAcyclic_kInf R withPin)
    u_e4_mem u_e4_idem u_e4_d (m := -3) (x := zK)
    (fun i ↦ by
      fin_cases i
      · exact Submodule.neg_mem _ (G.g0_mem 3 1)
      · exact Submodule.neg_mem _ (G.g0_mem 3 2)
      · exact hw_mem
      · exact Submodule.zero_mem _)
    (ent_ext TK (funext fun i ↦ by
      rw [ent_d, Fin.sum_univ_four]
      fin_cases i
      · change p1U R 0 * -G.g0 3 1 + p1U R (-xR R) * -G.g0 3 2 + p1U R (abR R 3) * w + p1U R (acR R 4) * 0 +
          (1 : ℤ) • (U R withPin).d (-G.g0 3 1) = 0
        simp only [u_zero, u_neg, zero_mul, mul_zero, zero_add, add_zero, neg_mul_neg, one_smul, map_neg]
        have h1 : ∀ {G' : Type} [AddCommGroup G'] (a b c : G'), -a + b = c → a + c + -b = 0 :=
          fun _ _ _ h ↦ by rw [← h]; abel
        exact h1 _ _ _ hg31
      · change p1U R 0 * -G.g0 3 1 + p1U R 0 * -G.g0 3 2 + p1U R (ab R 2) * w + p1U R (ac R 3) * 0 +
          (-1 : ℤ) • (U R withPin).d (-G.g0 3 2) = 0
        simp only [u_zero, zero_mul, mul_zero, zero_add, add_zero, map_neg, neg_one_zsmul, neg_neg, ← hg32, neg_add_cancel]
      · change p1U R 0 * -G.g0 3 1 + p1U R 0 * -G.g0 3 2 + p1U R 0 * w + p1U R 0 * 0 +
          (1 : ℤ) • (U R withPin).d w = 0
        simp only [u_zero, zero_mul, mul_zero, zero_add, add_zero, one_smul]; exact hw_d
      · change p1U R 0 * -G.g0 3 1 + p1U R 0 * -G.g0 3 2 + p1U R 0 * w + p1U R 0 * 0 +
          (1 : ℤ) • (U R withPin).d 0 = 0
        simp only [u_zero, zero_mul, mul_zero, zero_add, map_zero, smul_zero]))
    (fun i ↦ by
      fin_cases i
      · exact (neg_mul _ _).trans (congrArg Neg.neg (G.g0_cut 3 1).2)
      · exact (neg_mul _ _).trans (congrArg Neg.neg (G.g0_cut 3 2).2)
      · exact hw_r
      · exact zero_mul _)
  let z1 := ent TK yK 1; let sW := ent TK yK 2; let z3 := ent TK yK 3
  have hz1_mem : z1 ∈ (U R withPin).grading (-2) := (mem_grading_iff TK).mp hyK_mem 1
  have hsW_mem : sW ∈ (U R withPin).grading (-1) := (mem_grading_iff TK).mp hyK_mem 2
  have hz3_mem : z3 ∈ (U R withPin).grading (-1) := (mem_grading_iff TK).mp hyK_mem 3
  have dz1 : G.g0 3 2 = -(p1U R (ab R 2) * sW) - p1U R (ac R 3) * z3 + (U R withPin).d z1 := by
    have h := congrArg (ent TK · 1) hdyK; rw [ent_d, Fin.sum_univ_four] at h
    change p1U R 0 * ent TK yK 0 + p1U R 0 * z1 + p1U R (ab R 2) * sW + p1U R (ac R 3) * z3 +
      (-1 : ℤ) • (U R withPin).d z1 = -G.g0 3 2 at h
    simp only [u_zero, zero_mul, zero_add, add_zero, neg_one_zsmul] at h
    have h1 : ∀ {G' : Type} [AddCommGroup G'] (a b c d : G'), a + b + -c = -d → d = -a - b + c :=
      fun _ _ _ _ h ↦ by
        have := congrArg Neg.neg h; rw [neg_neg] at this; rw [← this]; abel
    exact h1 _ _ _ _ h
  have dsW : (U R withPin).d sW = w := by
    have h := congrArg (ent TK · 2) hdyK; rw [ent_d, Fin.sum_univ_four] at h
    change p1U R 0 * ent TK yK 0 + p1U R 0 * z1 + p1U R 0 * sW + p1U R 0 * z3 +
      (1 : ℤ) • (U R withPin).d sW = w at h
    simpa only [u_zero, zero_mul, zero_add, add_zero, one_smul] using h
  have dz3 : (U R withPin).d z3 = 0 := by
    have h := congrArg (ent TK · 3) hdyK; rw [ent_d, Fin.sum_univ_four] at h
    change p1U R 0 * ent TK yK 0 + p1U R 0 * z1 + p1U R 0 * sW + p1U R 0 * z3 +
      (1 : ℤ) • (U R withPin).d z3 = 0 at h
    simpa only [u_zero, zero_mul, zero_add, add_zero, one_smul] using h
  have hnB2_eq : nB 2 = p1U R (at_ R * aq1 R 2) * rQ + (U R withPin).d sW := by
    rw [dsW]; dsimp only [w]; abel
  -- Step 3: construct `b'`, `p1`, `p0` and verify their differentials.
  let b' : (U R withPin).A :=
    TwistEnd.val _ (D.nu 1) (.r1b 2) .e - p1U R (at_ R * aq1 R 2) * TwistEnd.val _ (D.nuR 2) .r0q .e -
      p1U R (at_ R * aq1 R 2 * yQ R) * sR
  have hb'_mem : b' ∈ (U R withPin).grading 0 :=
    Submodule.sub_mem _
      (Submodule.sub_mem _ (D.nu_mem 1 (.r1b 2) .e)
        (gr_mul_eq (p1U_mem R ((c0_t R).mul (c0_aq1 R 2)).spec.deg)
          (show TwistEnd.val _ (D.nuR 2) .r0q .e ∈ (U R withPin).grading 0 from D.nuR_mem 2 .r0q .e) rfl))
      (gr_mul_eq (p1U_mem R (((c0_t R).mul (c0_aq1 R 2)).mul (c0_yQ R)).spec.deg) hsR_mem rfl)
  have hb'_l : p1U R (eP1 R 4) * b' = b' := by
    dsimp only [b']; rw [mul_sub, mul_sub, val_cut_l (D.nu 1) (.r1b 2) .e,
      ← mul_assoc, u_left_spec ((c0_t R).mul (c0_aq1 R 2)).spec 4 rfl,
      ← mul_assoc, u_left_spec (((c0_t R).mul (c0_aq1 R 2)).mul (c0_yQ R)).spec 4 rfl]
  have hdb' : (U R withPin).d b' = 0 := by
    have h1 := d_nu_entry R D 1 (.r1b 2)
    have h2 := congrArg (TwistEnd.val (p1SuccDataU R withPin) · .r0q .e) D.d_nuR2
    rw [val_sDU_e_col R (D.nuR_mem 2) .r0q,
      Finset.sum_eq_zero (fun i _ ↦ by
        have : p1SuccDelta R withPin .r0q i = 0 := by cases i <;> rfl
        rw [this, u_zero, zero_mul]), zero_add,
      show ((SuccIdx.deg .r0q).negOnePow : ℤ) = -1 from rfl, neg_one_zsmul,
      val_u_sub, val_succXR_mul_e, val_succYR_r0q_mul_e] at h2
    have h2' : (U R withPin).d (TwistEnd.val _ (D.nuR 2) .r0q .e) =
        -(p1U R (xQ R) * TwistEnd.val _ (D.nu 1) .r1q .e) + p1U R (yQ R) * nQ := by
      have := congrArg Neg.neg h2; rw [neg_neg] at this; rw [this, neg_sub, sub_eq_add_neg, add_comm]
    dsimp only [b']
    rw [map_sub, map_sub,
      u_d_mul0_closed (p1U_mem R ((c0_t R).mul (c0_aq1 R 2)).spec.deg) (u_c0_d ((c0_t R).mul (c0_aq1 R 2))),
      u_d_mul0_closed (p1U_mem R (((c0_t R).mul (c0_aq1 R 2)).mul (c0_yQ R)).spec.deg)
        (u_c0_d (((c0_t R).mul (c0_aq1 R 2)).mul (c0_yQ R))),
      h1, h2', dsR]
    simp only [mul_add, mul_neg, neg_mul, neg_neg, ← mul_assoc, ← u_mul, sub_eq_add_neg, neg_add]
    abel
  let L1 : (U R withPin).A :=
    p1U R (aa R 0) * rA 0 + p1U R (aa R 1) * rA 1 + p1U R (aa R 2) * sA -
    p1U R (aa R 0 * at_ R * aq0R R 0) * sR - p1U R (aa R 1 * at_ R * aq0R R 1) * sR +
    p1U R (ac R 0) * rC 0 + p1U R (ac R 1) * rC 1 + p1U R (ac R 2) * rC 2 +
    p1U R (ac R 0 * at_ R * aVR R 0) * sR + p1U R (ac R 1 * at_ R * aVR R 1) * sR +
    p1U R (ac R 2 * at_ R * aVR R 2) * sR +
    p1U R (ab R 0) * rB 1 + p1U R (ab R 1) * sW + p1U R (iotaW R) * sR + p1U R (qInf1 R) * sQ
  let p1 : (U R withPin).A := -G.g0 2 2 - L1 - p1U R (ac R 2) * z3
  let p0 : (U R withPin).A :=
    -(G.g0 2 1 + G.g0 3 0 + p1U R (yR R) * z1 + p1U R (acR R 3) * z3 -
      p1U R (abR R 0) * rB 0 + p1U R (abR R 1) * rB 1 + p1U R (abR R 2) * sW +
      p1U R (qInfR R) * sQ + p1U R (aaR R 3) * sA - p1U R (pA R .rel2S rfl) * sR)
  have hmem_m1 : ∀ {d1 d2 : ℤ} {b : P1V withPin} {x : pathAlgebra R (P1V withPin)} {y : (U R withPin).A}
      (hx : HasSpec R 3 b d1 x) (hy : y ∈ (U R withPin).grading d2)
      (hd : d1 + d2 = -1), p1U R x * y ∈ (U R withPin).grading (-1) :=
    fun hx hy hd ↦ gr_mul_eq (p1U_mem R hx.deg) hy hd
  have hL1_mem : L1 ∈ (U R withPin).grading (-1) := by
    have hq0R : ∀ k, HasSpec (withPin := withPin) R 3 7 (-1) (aa R k.castSucc * at_ R * aq0R R k) :=
      fun k ↦ ((c0_aa R _).mul (c0_t R)).spec.mul (HasSpec.ofLabel R (.qR 0 k) rfl)
    have hVR : ∀ k, HasSpec (withPin := withPin) R 3 7 (-1) (ac R k.castSucc * at_ R * aVR R k) :=
      fun k ↦ ((c0_ac R _).mul (c0_t R)).spec.mul (HasSpec.ofLabel R (.vzR 0 k) rfl)
    have addm : ∀ {x y : (U R withPin).A}, x ∈ (U R withPin).grading (-1) →
        y ∈ (U R withPin).grading (-1) → x + y ∈ (U R withPin).grading (-1) := Submodule.add_mem _
    have subm : ∀ {x y : (U R withPin).A}, x ∈ (U R withPin).grading (-1) →
        y ∈ (U R withPin).grading (-1) → x - y ∈ (U R withPin).grading (-1) := Submodule.sub_mem _
    exact addm (addm (addm (addm (addm (addm (addm (addm (addm (addm
      (subm (subm (addm (addm
        (hmem_m1 (c0_aa R 0).spec (show rA 0 ∈ _ from D.nuR_mem 3 (.r0a 0) .e) rfl)
        (hmem_m1 (c0_aa R 1).spec (show rA 1 ∈ _ from D.nuR_mem 3 (.r0a 1) .e) rfl))
        (hmem_m1 (c0_aa R 2).spec hsA_mem rfl))
        (hmem_m1 (hq0R 0) hsR_mem rfl))
        (hmem_m1 (hq0R 1) hsR_mem rfl))
        (hmem_m1 (c0_ac R 0).spec (show rC 0 ∈ _ from D.nuR_mem 3 (.r0c 0) .e) rfl))
        (hmem_m1 (c0_ac R 1).spec (show rC 1 ∈ _ from D.nuR_mem 3 (.r0c 1) .e) rfl))
        (hmem_m1 (c0_ac R 2).spec (show rC 2 ∈ _ from D.nuR_mem 3 (.r0c 2) .e) rfl))
        (hmem_m1 (hVR 0) hsR_mem rfl))
        (hmem_m1 (hVR 1) hsR_mem rfl))
        (hmem_m1 (hVR 2) hsR_mem rfl))
        (hmem_m1 (c0_ab R 0).spec (show rB 1 ∈ _ from D.nuR_mem 3 (.r0b 1) .e) rfl))
        (hmem_m1 (c0_ab R 1).spec hsW_mem rfl))
        (hmem_m1 (hs_iotaW R) hsR_mem rfl))
        (hmem_m1 (c0_qInf1 R).spec hsQ_mem rfl)
  have hp1_mem : p1 ∈ (U R withPin).grading (-1) :=
    Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.neg_mem _ (G.g0_mem 2 2)) hL1_mem)
      (hmem_m1 (c0_ac R 2).spec hz3_mem rfl)
  have hmem_m2 : ∀ {d1 d2 : ℤ} {b : P1V withPin} {x : pathAlgebra R (P1V withPin)} {y : (U R withPin).A}
      (hx : HasSpec R 2 b d1 x) (hy : y ∈ (U R withPin).grading d2)
      (hd : d1 + d2 = -2), p1U R x * y ∈ (U R withPin).grading (-2) :=
    fun hx hy hd ↦ gr_mul_eq (p1U_mem R hx.deg) hy hd
  have hp0_mem : p0 ∈ (U R withPin).grading (-2) := by
    have addm : ∀ {x y : (U R withPin).A}, x ∈ (U R withPin).grading (-2) →
        y ∈ (U R withPin).grading (-2) → x + y ∈ (U R withPin).grading (-2) := Submodule.add_mem _
    have subm : ∀ {x y : (U R withPin).A}, x ∈ (U R withPin).grading (-2) →
        y ∈ (U R withPin).grading (-2) → x - y ∈ (U R withPin).grading (-2) := Submodule.sub_mem _
    exact Submodule.neg_mem _ (subm (addm (addm (addm (addm (subm (addm (addm (addm
      (G.g0_mem 2 1) (G.g0_mem 3 0))
      (hmem_m2 (c0_yR R).spec hz1_mem rfl))
      (hmem_m2 (HasSpec.ofLabel R (.cR 3) rfl) hz3_mem rfl))
      (hmem_m2 (HasSpec.ofLabel R (.abvR 1 0) rfl) (show rB 0 ∈ _ from D.nuR_mem 3 (.r0b 0) .e) rfl))
      (hmem_m2 (HasSpec.ofLabel R (.abvR 1 1) rfl) (show rB 1 ∈ _ from D.nuR_mem 3 (.r0b 1) .e) rfl))
      (hmem_m2 (HasSpec.ofLabel R (.abvR 1 2) rfl) hsW_mem rfl))
      (hmem_m2 (hs_qInfR R) hsQ_mem rfl))
      (hmem_m2 (HasSpec.ofLabel R (.abvR 0 3) rfl) hsA_mem rfl))
      (hmem_m2 (HasSpec.ofLabel R .rel2S rfl) hsR_mem rfl))
  have hp1_l : p1U R (eP1 R 3) * p1 = p1 := by
    have hl3 : ∀ {b : P1V withPin} {d : ℤ} {x : pathAlgebra R (P1V withPin)}
        (hx : HasSpec R 3 b d x) (y : (U R withPin).A), p1U R (eP1 R 3) * (p1U R x * y) = p1U R x * y :=
      fun hx _ ↦ by rw [← mul_assoc, u_left_spec hx 3 rfl]
    dsimp only [p1, L1]
    simp only [mul_add, mul_sub, mul_neg,
      show p1U R (eP1 R 3) * G.g0 2 2 = G.g0 2 2 from (G.g0_cut 2 2).1]
    rw [hl3 (c0_aa R 0).spec, hl3 (c0_aa R 1).spec, hl3 (c0_aa R 2).spec,
      hl3 (((c0_aa R 0).mul (c0_t R)).spec.mul (HasSpec.ofLabel R (.qR 0 0) rfl)),
      hl3 (((c0_aa R 1).mul (c0_t R)).spec.mul (HasSpec.ofLabel R (.qR 0 1) rfl)),
      hl3 (c0_ac R 0).spec, hl3 (c0_ac R 1).spec, hl3 (c0_ac R 2).spec,
      hl3 (((c0_ac R 0).mul (c0_t R)).spec.mul (HasSpec.ofLabel R (.vzR 0 0) rfl)),
      hl3 (((c0_ac R 1).mul (c0_t R)).spec.mul (HasSpec.ofLabel R (.vzR 0 1) rfl)),
      hl3 (((c0_ac R 2).mul (c0_t R)).spec.mul (HasSpec.ofLabel R (.vzR 0 2) rfl)),
      hl3 (c0_ab R 0).spec, hl3 (c0_ab R 1).spec, hl3 (hs_iotaW R), hl3 (c0_qInf1 R).spec,
      hl3 (c0_ac R 2).spec z3]
  have hp0_l : p1U R (eP1 R 2) * p0 = p0 := by
    have hl2 : ∀ {b : P1V withPin} {d : ℤ} {x : pathAlgebra R (P1V withPin)}
        (hx : HasSpec R 2 b d x) (y : (U R withPin).A), p1U R (eP1 R 2) * (p1U R x * y) = p1U R x * y :=
      fun hx _ ↦ by rw [← mul_assoc, u_left_spec hx 2 rfl]
    dsimp only [p0]
    simp only [mul_add, mul_sub, mul_neg,
      show p1U R (eP1 R 2) * G.g0 2 1 = G.g0 2 1 from (G.g0_cut 2 1).1,
      show p1U R (eP1 R 2) * G.g0 3 0 = G.g0 3 0 from (G.g0_cut 3 0).1]
    rw [hl2 (c0_yR R).spec, hl2 (HasSpec.ofLabel R (.cR 3) rfl),
      hl2 (HasSpec.ofLabel R (.abvR 1 0) rfl), hl2 (HasSpec.ofLabel R (.abvR 1 1) rfl),
      hl2 (HasSpec.ofLabel R (.abvR 1 2) rfl), hl2 (hs_qInfR R),
      hl2 (HasSpec.ofLabel R (.abvR 0 3) rfl), hl2 (HasSpec.ofLabel R .rel2S rfl)]
  -- Helper: `d (p1U x * y) = p1U (dP1 x) * y - p1U x * d y` for `x` of deg `-1`.
  have hd_m1 : ∀ {a b : P1V withPin} {x : pathAlgebra R (P1V withPin)} (hx : HasSpec R a b (-1) x)
      (y : (U R withPin).A), (U R withPin).d (p1U R x * y) = p1U R (dP1 R x) * y - p1U R x * (U R withPin).d y :=
    fun hx y ↦ by rw [u_d_mul_m1 (p1U_mem R hx.deg), u_d]
  have hd_c0 : ∀ {a b : P1V withPin} {x : pathAlgebra R (P1V withPin)} (hx : Closed0 R a b x)
      (y : (U R withPin).A), (U R withPin).d (p1U R x * y) = p1U R x * (U R withPin).d y :=
    fun hx y ↦ u_d_mul0_closed (p1U_mem R hx.spec.deg) (u_c0_d hx)
  -- `d p1` via `G.d_g0 2 2`.
  have hdp1 : (U R withPin).d p1 =
      p1U R (ac R 3) * (nC 3 + p1U R (βInf R) * sR) + p1U R (ab R 2) * b' - p1U R (av R 2) := by
    have hg22 := G.d_g0 2 2
    simp only [Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      rm1Delta0, rm1Deg0, rm1XR0, rm1YR0, Nat.reduceEqDiff, ↓reduceIte, np_m1, neg_one_zsmul,
      u_zero, zero_mul, zero_add, add_zero, nuJ0Tot, nuJ0, nuJX, nuJY, xNu0, rm1KronDiff, sub_zero] at hg22
    rw [Finset.sum_eq_single .r0q (fun l _ hl ↦ by
        have : rm1J0 (withPin := withPin) R 2 l = 0 := by cases l <;> first | rfl | exact absurd rfl hl
        rw [this, u_zero, zero_mul]) (by simp),
      Finset.sum_eq_single (.r1b 2) (fun l _ hl ↦ by
        have : rm1JX (withPin := withPin) R 2 l = 0 := by
          cases l with | r1b k => (fin_cases k <;> first | rfl | exact absurd rfl hl) | _ => rfl
        rw [this, u_zero, zero_mul]) (by simp)] at hg22
    have hsum_jy : ∑ l : SuccIdx, p1U R (rm1JY (withPin := withPin) R 2 l) * TwistEnd.val _ (D.nu 2) l .e =
        p1U R (aa R 0) * nA 0 + p1U R (aa R 1) * nA 1 + p1U R (aa R 2) * nA 2 +
        p1U R (ab R 0) * nB 1 + p1U R (ab R 1) * nB 2 +
        p1U R (ac R 0) * nC 0 + p1U R (ac R 1) * nC 1 + p1U R (ac R 2) * nC 2 + p1U R (ac R 3) * nC 3 +
        p1U R (iotaW R) * nQ := by
      rw [show (∑ l : SuccIdx, p1U R (rm1JY R 2 l) * TwistEnd.val _ (D.nu 2) l .e) =
        (SuccIdx.all.map fun l ↦ p1U R (rm1JY R 2 l) * TwistEnd.val _ (D.nu 2) l .e).sum from
        (List.sum_toFinset _ SuccIdx.nodup_all).symm]
      simp [SuccIdx.all, rm1JY, u_zero, nA, nB, nC, nQ, add_assoc]
    rw [hsum_jy] at hg22
    simp only [rm1J0, rm1JX, Fin.isValue, Fin.val_two, u_neg, neg_mul, sub_neg_eq_add] at hg22
    have hq0R_d : ∀ k : Fin 2, dP1 (withPin := withPin) R (aa R k.castSucc * at_ R * aq0R R k) =
        aa R k.castSucc * at_ R * aq0 R k.castSucc * yQ R - aa R k.castSucc * at_ R * aq0 R k.succ * xQ R :=
      fun k ↦ by
        rw [dP1_mul_deg0 R ((c0_aa R _).mul (c0_t R)).spec ((c0_aa R _).mul (c0_t R)).closed, dP1_pA]
        fin_cases k <;> simp [p1LabelBoundary, mul_sub, mul_assoc] <;> rfl
    have hVR_d : ∀ k : Fin 3, dP1 (withPin := withPin) R (ac R k.castSucc * at_ R * aVR R k) =
        ac R k.castSucc * at_ R * aV R k.castSucc * yQ R - ac R k.castSucc * at_ R * aV R k.succ * xQ R :=
      fun k ↦ by
        rw [dP1_mul_deg0 R ((c0_ac R _).mul (c0_t R)).spec ((c0_ac R _).mul (c0_t R)).closed, dP1_pA]
        fin_cases k <;> simp [p1LabelBoundary, mul_sub, mul_assoc] <;> rfl
    have hdL1 : (U R withPin).d L1 =
        p1U R (aa R 0) * (U R withPin).d (rA 0) + p1U R (aa R 1) * (U R withPin).d (rA 1) + p1U R (aa R 2) * (U R withPin).d sA -
        (p1U R (dP1 R (aa R 0 * at_ R * aq0R R 0)) * sR - p1U R (aa R 0 * at_ R * aq0R R 0) * (U R withPin).d sR) -
        (p1U R (dP1 R (aa R 1 * at_ R * aq0R R 1)) * sR - p1U R (aa R 1 * at_ R * aq0R R 1) * (U R withPin).d sR) +
        p1U R (ac R 0) * (U R withPin).d (rC 0) + p1U R (ac R 1) * (U R withPin).d (rC 1) + p1U R (ac R 2) * (U R withPin).d (rC 2) +
        (p1U R (dP1 R (ac R 0 * at_ R * aVR R 0)) * sR - p1U R (ac R 0 * at_ R * aVR R 0) * (U R withPin).d sR) +
        (p1U R (dP1 R (ac R 1 * at_ R * aVR R 1)) * sR - p1U R (ac R 1 * at_ R * aVR R 1) * (U R withPin).d sR) +
        (p1U R (dP1 R (ac R 2 * at_ R * aVR R 2)) * sR - p1U R (ac R 2 * at_ R * aVR R 2) * (U R withPin).d sR) +
        p1U R (ab R 0) * (U R withPin).d (rB 1) + p1U R (ab R 1) * (U R withPin).d sW +
        (p1U R (dP1 R (iotaW R)) * sR - p1U R (iotaW R) * (U R withPin).d sR) + p1U R (qInf1 R) * (U R withPin).d sQ := by
      dsimp only [L1]
      simp only [map_add, map_sub]
      rw [hd_c0 (c0_aa R 0), hd_c0 (c0_aa R 1), hd_c0 (c0_aa R 2),
        hd_m1 (((c0_aa R 0).mul (c0_t R)).spec.mul (HasSpec.ofLabel R (.qR 0 0) rfl)),
        hd_m1 (((c0_aa R 1).mul (c0_t R)).spec.mul (HasSpec.ofLabel R (.qR 0 1) rfl)),
        hd_c0 (c0_ac R 0), hd_c0 (c0_ac R 1), hd_c0 (c0_ac R 2),
        hd_m1 (((c0_ac R 0).mul (c0_t R)).spec.mul (HasSpec.ofLabel R (.vzR 0 0) rfl)),
        hd_m1 (((c0_ac R 1).mul (c0_t R)).spec.mul (HasSpec.ofLabel R (.vzR 0 1) rfl)),
        hd_m1 (((c0_ac R 2).mul (c0_t R)).spec.mul (HasSpec.ofLabel R (.vzR 0 2) rfl)),
        hd_c0 (c0_ab R 0), hd_c0 (c0_ab R 1), hd_m1 (hs_iotaW R), hd_c0 (c0_qInf1 R)]
    dsimp only [p1, b']
    rw [map_sub, map_sub, map_neg, hd_c0 (c0_ac R 2), dz3, mul_zero, sub_zero, hg22, hdL1]
    rw [show nA 0 = _ from hrA_eq 0, show nA 1 = _ from hrA_eq 1,
      show nA 2 = p1U R (αInf R) * sR + (U R withPin).d sA from dsA.symm,
      show nB 1 = _ from hrB_eq 1, hnB2_eq,
      show nC 0 = _ from hrC_eq 0, show nC 1 = _ from hrC_eq 1, show nC 2 = _ from hrC_eq 2,
      hnQ_eq, ← dsQ,
      show dP1 R (aa R 0 * at_ R * aq0R R 0) = _ from hq0R_d 0,
      show dP1 R (aa R 1 * at_ R * aq0R R 1) = _ from hq0R_d 1,
      show dP1 R (ac R 0 * at_ R * aVR R 0) = _ from hVR_d 0,
      show dP1 R (ac R 1 * at_ R * aVR R 1) = _ from hVR_d 1,
      show dP1 R (ac R 2 * at_ R * aVR R 2) = _ from hVR_d 2, dP1_iotaW]
    simp only [Fin.reduceCastSucc, Fin.reduceSucc, dot3, dot4,
      u_add, u_sub, u_neg, u_mul, mul_add, add_mul, mul_sub, sub_mul, mul_neg, neg_mul, neg_neg,
      mul_assoc, sub_eq_add_neg, neg_add]
    abel
  -- `xR * p1 - d p0` via `G.d_g0 2 1 + G.d_g0 3 0`.
  have hdp0 : p1U R (xR R) * p1 - (U R withPin).d p0 =
      p1U R (acR R 4) * (nC 3 + p1U R (βInf R) * sR) + p1U R (abR R 3) * b' - p1U R (avR R 3) := by
    have hg21 := G.d_g0 2 1
    simp only [Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      rm1Delta0, rm1Deg0, rm1XR0, rm1YR0, Nat.reduceEqDiff, ↓reduceIte, np_0, one_smul, u_zero,
      u_neg, zero_mul, neg_mul, zero_add, add_zero,
      nuJ0Tot, nuJ0, nuJX, nuJY, xNu0, rm1KronDiff, sub_zero, sub_neg_eq_add] at hg21
    rw [Finset.sum_eq_single .r0q (fun l _ hl ↦ by
        have : rm1J0 (withPin := withPin) R 1 l = 0 := by cases l <;> first | rfl | exact absurd rfl hl
        rw [this, u_zero, zero_mul]) (by simp),
      Finset.sum_eq_single (.r1b 2) (fun l _ hl ↦ by
        have : rm1JX (withPin := withPin) R 1 l = 0 := by
          cases l with | r1b k => (fin_cases k <;> first | rfl | exact absurd rfl hl) | _ => rfl
        rw [this, u_zero, zero_mul]) (by simp)] at hg21
    have hsum_jy21 : ∑ l : SuccIdx, p1U R (rm1JY (withPin := withPin) R 1 l) * TwistEnd.val _ (D.nu 2) l .e =
        -(p1U R (abR R 0) * nB 0) + p1U R (abR R 1) * nB 1 + p1U R (abR R 2) * nB 2 := by
      rw [show (∑ l : SuccIdx, p1U R (rm1JY R 1 l) * TwistEnd.val _ (D.nu 2) l .e) =
        (SuccIdx.all.map fun l ↦ p1U R (rm1JY R 1 l) * TwistEnd.val _ (D.nu 2) l .e).sum from
        (List.sum_toFinset _ SuccIdx.nodup_all).symm]
      simp [SuccIdx.all, rm1JY, u_zero, u_neg, neg_mul, nB, add_assoc]
    rw [hsum_jy21] at hg21
    simp only [rm1J0, rm1JX, Fin.isValue, Fin.val_one, u_neg, neg_mul, sub_neg_eq_add, zero_sub,
      show p1U R (eP1 R 2) * G.g1 2 = G.g1 2 from (G.g1_cut 2).1] at hg21
    have hg30 := G.d_g0 3 0
    simp only [Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      rm1Delta0, rm1Deg0, rm1XR0, rm1YR0, Nat.reduceEqDiff, ↓reduceIte, np_0, one_smul, u_zero,
      zero_mul, zero_add, add_zero, nuJ0Tot, nuJ0, nuJX, xNu0, rm1KronDiff, sub_zero] at hg30
    have hsum_j030 : ∑ l : SuccIdx, p1U R (rm1J0 (withPin := withPin) R 0 l) * TwistEnd.val _ (D.nuR 3) l .e =
        p1U R (xR R * aa R 0) * rA 0 + p1U R (xR R * aa R 1) * rA 1 +
        p1U R (yR R * ab R 0) * rB 0 + p1U R (yR R * ab R 1) * rB 1 +
        p1U R (xR R * ac R 0) * rC 0 + p1U R (xR R * ac R 1) * rC 1 + p1U R (xR R * ac R 2) * rC 2 +
        p1U R (rm1J0_r0q_x R) * rQ := by
      rw [show (∑ l : SuccIdx, p1U R (rm1J0 R 0 l) * TwistEnd.val _ (D.nuR 3) l .e) =
        (SuccIdx.all.map fun l ↦ p1U R (rm1J0 R 0 l) * TwistEnd.val _ (D.nuR 3) l .e).sum from
        (List.sum_toFinset _ SuccIdx.nodup_all).symm]
      simp [SuccIdx.all, rm1J0, u_zero, rA, rB, rC, rQ, add_assoc]
    have hsum_jx20 : ∑ l : SuccIdx, p1U R (rm1JX (withPin := withPin) R 0 l) * TwistEnd.val _ (D.nu 2) l .e =
        -(p1U R (aaR R 3) * nA 2) - p1U R (acR R 4) * nC 3 + p1U R (pA R .rel2S rfl) * nQ := by
      rw [show (∑ l : SuccIdx, p1U R (rm1JX R 0 l) * TwistEnd.val _ (D.nu 2) l .e) =
        (SuccIdx.all.map fun l ↦ p1U R (rm1JX R 0 l) * TwistEnd.val _ (D.nu 2) l .e).sum from
        (List.sum_toFinset _ SuccIdx.nodup_all).symm]
      simp [SuccIdx.all, rm1JX, u_zero, u_neg, neg_mul, nA, nC, nQ, sub_eq_add_neg, add_assoc]
    rw [hsum_j030, hsum_jx20, show p1U R (eP1 R 2) * G.g1 2 = G.g1 2 from (G.g1_cut 2).1] at hg30
    have hsum_g : -(p1U R (xR R) * G.g0 2 2) + p1U R (yR R) * G.g0 3 2 +
        (U R withPin).d (G.g0 2 1) + (U R withPin).d (G.g0 3 0) =
        (-(p1U R (abR R 3 * at_ R * aq1 R 2) * TwistEnd.val _ (D.nuR 2) .r0q .e) +
          p1U R (abR R 3) * TwistEnd.val _ (D.nu 1) (.r1b 2) .e +
          (-(p1U R (abR R 0) * nB 0) + p1U R (abR R 1) * nB 1 + p1U R (abR R 2) * nB 2)) +
        (p1U R (xR R * aa R 0) * rA 0 + p1U R (xR R * aa R 1) * rA 1 +
          p1U R (yR R * ab R 0) * rB 0 + p1U R (yR R * ab R 1) * rB 1 +
          p1U R (xR R * ac R 0) * rC 0 + p1U R (xR R * ac R 1) * rC 1 + p1U R (xR R * ac R 2) * rC 2 +
          p1U R (rm1J0_r0q_x R) * rQ -
          (-(p1U R (aaR R 3) * nA 2) - p1U R (acR R 4) * nC 3 + p1U R (pA R .rel2S rfl) * nQ) -
          p1U R (avR R 3)) := by
      have h1 : ∀ {G' : Type} [AddCommGroup G'] (a b c d e f g : G'),
          a + b = e + g → c + d = f - g → a + c + b + d = e + f :=
        fun a b c d e f g h1 h2 ↦ by
          have : a + c + b + d = (a + b) + (c + d) := by abel
          rw [this, h1, h2]; abel
      exact h1 _ _ _ _ _ _ (G.g1 2) hg21 hg30
    have hd_rel2S : (U R withPin).d (p1U R (pA R .rel2S rfl) * sR) =
        p1U R (dP1 R (pA R .rel2S rfl)) * sR + p1U R (pA R .rel2S rfl) * (U R withPin).d sR := by
      rw [u_d_mul_m2 (p1U_mem R (HasSpec.ofLabel R .rel2S rfl).deg), u_d]
    have hdp0_eq : -(U R withPin).d p0 =
        (U R withPin).d (G.g0 2 1) + (U R withPin).d (G.g0 3 0) + p1U R (yR R) * (U R withPin).d z1 +
        (p1U R (dP1 R (acR R 3)) * z3 - p1U R (acR R 3) * (U R withPin).d z3) -
        (p1U R (dP1 R (abR R 0)) * rB 0 - p1U R (abR R 0) * (U R withPin).d (rB 0)) +
        (p1U R (dP1 R (abR R 1)) * rB 1 - p1U R (abR R 1) * (U R withPin).d (rB 1)) +
        (p1U R (dP1 R (abR R 2)) * sW - p1U R (abR R 2) * (U R withPin).d sW) +
        (p1U R (dP1 R (qInfR R)) * sQ - p1U R (qInfR R) * (U R withPin).d sQ) +
        (p1U R (dP1 R (aaR R 3)) * sA - p1U R (aaR R 3) * (U R withPin).d sA) -
        (p1U R (dP1 R (pA R .rel2S rfl)) * sR + p1U R (pA R .rel2S rfl) * (U R withPin).d sR) := by
      dsimp only [p0]
      rw [map_neg, neg_neg, map_sub, map_add, map_add, map_add, map_add, map_sub, map_add, map_add, map_add]
      rw [hd_c0 (c0_yR R), hd_m1 (HasSpec.ofLabel R (.cR 3) rfl),
        hd_m1 (HasSpec.ofLabel R (.abvR 1 0) rfl), hd_m1 (HasSpec.ofLabel R (.abvR 1 1) rfl),
        hd_m1 (HasSpec.ofLabel R (.abvR 1 2) rfl), hd_m1 (hs_qInfR R),
        hd_m1 (HasSpec.ofLabel R (.abvR 0 3) rfl), hd_rel2S]
    have hpath := congrArg (fun x ↦ p1U R x * sR) (path_sR_id (withPin := withPin) R)
    rw [sub_eq_add_neg, hdp0_eq]
    have hg_diff : (U R withPin).d (G.g0 2 1) + (U R withPin).d (G.g0 3 0) =
        (-(p1U R (abR R 3 * at_ R * aq1 R 2) * TwistEnd.val _ (D.nuR 2) .r0q .e) +
          p1U R (abR R 3) * TwistEnd.val _ (D.nu 1) (.r1b 2) .e +
          (-(p1U R (abR R 0) * nB 0) + p1U R (abR R 1) * nB 1 + p1U R (abR R 2) * nB 2)) +
        (p1U R (xR R * aa R 0) * rA 0 + p1U R (xR R * aa R 1) * rA 1 +
          p1U R (yR R * ab R 0) * rB 0 + p1U R (yR R * ab R 1) * rB 1 +
          p1U R (xR R * ac R 0) * rC 0 + p1U R (xR R * ac R 1) * rC 1 + p1U R (xR R * ac R 2) * rC 2 +
          p1U R (rm1J0_r0q_x R) * rQ -
          (-(p1U R (aaR R 3) * nA 2) - p1U R (acR R 4) * nC 3 + p1U R (pA R .rel2S rfl) * nQ) -
          p1U R (avR R 3)) + p1U R (xR R) * G.g0 2 2 - p1U R (yR R) * G.g0 3 2 := by
      rw [← hsum_g]; abel
    have hadd_assoc_re : ∀ {G' : Type} [AddCommGroup G'] (a b : G'),
        a + b = a + b := fun _ _ ↦ rfl
    rw [hg_diff, dz1, dz3, dP1_qInfR,
      dP1_pA R (.cR 3) rfl, dP1_pA R (.abvR 1 0) rfl, dP1_pA R (.abvR 1 1) rfl,
      dP1_pA R (.abvR 1 2) rfl, dP1_pA R (.abvR 0 3) rfl,
      show nA 2 = p1U R (αInf R) * sR + (U R withPin).d sA from dsA.symm,
      show nB 0 = _ from hrB_eq 0, show nB 1 = _ from hrB_eq 1, hnB2_eq, hnQ_eq, ← dsQ]
    simp only [p1, L1, b', p1LabelBoundary, Fin.reduceCastSucc,
      u_add, u_sub, u_neg, u_mul, mul_add, add_mul, mul_sub, sub_mul, mul_neg, neg_mul, neg_neg,
      mul_zero, sub_zero, add_zero, mul_assoc, sub_eq_add_neg, neg_add] at hpath ⊢
    -- Eliminate `-p1U (dP1 rel2S) * sR` using `hpath`.
    have hgoal : -(p1U R (dP1 R (pA R .rel2S rfl)) * sR) =
        p1U R (acR R 4) * (p1U R (at_ R) * (p1U R (aV R 3) * (p1U R (yQ R) * sR))) +
        -(p1U R (abR R 3) * (p1U R (at_ R) * (p1U R (aq1 R 2) * (p1U R (yQ R) * sR)))) +
        (p1U R (xR R) * (p1U R (iotaW R) * sR) +
          -(p1U R (xR R) * (p1U R (aa R 0) * (p1U R (at_ R) * (p1U R (aq0R R 0) * sR)))) +
          -(p1U R (xR R) * (p1U R (aa R 1) * (p1U R (at_ R) * (p1U R (aq0R R 1) * sR)))) +
          p1U R (xR R) * (p1U R (ac R 0) * (p1U R (at_ R) * (p1U R (aVR R 0) * sR))) +
          p1U R (xR R) * (p1U R (ac R 1) * (p1U R (at_ R) * (p1U R (aVR R 1) * sR))) +
          p1U R (xR R) * (p1U R (ac R 2) * (p1U R (at_ R) * (p1U R (aVR R 2) * sR)))) +
        -(p1U R (rm1J0_r0q_x R) * (p1U R (xQ R) * sR)) +
        p1U R (abR R 0) * (p1U R (at_ R) * (p1U R (aq1 R 0) * (p1U R (xQ R) * sR))) +
        -(p1U R (abR R 1) * (p1U R (at_ R) * (p1U R (aq1 R 1) * (p1U R (xQ R) * sR)))) +
        -(p1U R (abR R 2) * (p1U R (at_ R) * (p1U R (aq1 R 2) * (p1U R (xQ R) * sR)))) +
        -(p1U R (aaR R 3) * (p1U R (at_ R) * (p1U R (aq0 R 2) * (p1U R (yQ R) * sR)))) := by
      rw [← hpath]; abel
    have hd_rel_pos : p1U R (dP1 R (pA R .rel2S rfl)) * sR = -(-(p1U R (dP1 R (pA R .rel2S rfl)) * sR)) :=
      (neg_neg _).symm
    rw [hgoal]
    abel
  exact ⟨{
    sQ, sA, sR, sQ_mem := hsQ_mem, sA_mem := hsA_mem, sR_mem := hsR_mem
    sQ_l := f_ent TQ yQSol 0, sA_l := f_ent TQ yQSol 1, sR_l := f_ent TQ yQSol 2, sR_r := hyQSol_e 2
    dsQ, dsA, dsR
    b', p1, p0, b'_mem := hb'_mem, p1_mem := hp1_mem, p0_mem := hp0_mem
    b'_l := hb'_l, p1_l := hp1_l, p0_l := hp0_l
    db' := hdb', dp1 := hdp1, dp0 := hdp0 }⟩

end NuInfHomotopy

/-! ## Section 4: Acyclicity of `tInf3`, `tInf6`, and `tInf8` -/

section ReducedInf

variable (R : Type) [CommRing R] {withPin : Bool}

/-- The 6-vertex reduced complex on `(r0q, r1a 2, r1c 3, q1r, r1q, q1y)` (`isV = true` adds
`t * q1_2 * xQ` at `(r1c 3, q1y)`). -/
private def tInf6 (D : SuccNuRel3Data R withPin) (isV : Bool) : Data (U R withPin) (Fin 6) :=
  let α := p1U (withPin := withPin) R (αInf R)
  let β := p1U (withPin := withPin) R (βInf R)
  let extra := if isV then p1U (withPin := withPin) R (at_ R * aq1 R 2 * xQ R) else 0
  let rQ := TwistEnd.val _ (D.nuR 3) .r0q .e
  let nA2 := TwistEnd.val _ (D.nu 2) (.r1a 2) .e
  let nC3 := TwistEnd.val _ (D.nu 2) (.r1c 3) .e
  let nQ := TwistEnd.val _ (D.nu 2) .r1q .e
  have hrQ_d : (U R withPin).d rQ = -(p1U R (xQ R) * nQ) := by
    have h := d_nuR3_entry R D .r0q
    rw [val_succXR_mul_e, show p1SuccDelta R withPin .r0q .r0q = 0 from rfl, u_zero, zero_mul,
      add_zero, show ((SuccIdx.deg .r0q).negOnePow : ℤ) = -1 from rfl, neg_one_zsmul] at h
    exact eq_neg_of_neg_eq h
  have hnA2_d : (U R withPin).d nA2 = -(α * nQ) := d_nu_entry R D 2 (.r1a 2)
  have hnC3_d : (U R withPin).d nC3 = β * nQ := d_nu_entry R D 2 (.r1c 3)
  have hnQ_d : (U R withPin).d nQ = 0 := d_nu_entry R D 2 .r1q
  have hex_mem : extra ∈ (U R withPin).grading 0 := by
    cases isV
    · exact Submodule.zero_mem _
    · exact p1U_mem R (((c0_t R).mul (c0_aq1 R 2)).mul (c0_xQ R)).spec.deg
  have hex_l : p1U R (eP1 R 4) * extra = extra := by
    cases isV
    · exact mul_zero _
    · exact u_left_spec (((c0_t R).mul (c0_aq1 R 2)).mul (c0_xQ R)).spec 4 rfl
  have hex_r : extra * p1U R (eP1 R 7) = extra := by
    cases isV
    · exact zero_mul _
    · exact u_right_spec (((c0_t R).mul (c0_aq1 R 2)).mul (c0_xQ R)).spec 7 rfl
  have hex_d : (U R withPin).d extra = 0 := by
    cases isV
    · exact map_zero _
    · exact u_c0_d (((c0_t R).mul (c0_aq1 R 2)).mul (c0_xQ R))
  mkUCol (p1LocUHom R withPin) 6 ![6, 4, 4, 6, 7, 7] ![0, 0, 0, 0, -1, -1]
    (fun j i ↦ match j.1, i.1 with
      | 0, 4 => p1U R (xQ R)
      | 1, 4 => α
      | 2, 4 => -β
      | 0, 5 => rQ * α
      | 1, 5 => nA2 * α
      | 2, 5 => nC3 * α + α - β + extra
      | 3, 5 => p1U R (xQ R)
      | 4, 5 => nQ * α
      | _, _ => 0)
    (fun j i ↦ by
      have hmα : α ∈ (U R withPin).grading 0 := p1U_mem R (c0_αInf R).spec.deg
      have hmβ : β ∈ (U R withPin).grading 0 := p1U_mem R (c0_βInf R).spec.deg
      split
      · case h_1 hj hi => rw [show j = 0 from Fin.ext hj, show i = 4 from Fin.ext hi]; exact p1U_mem R (c0_xQ R).spec.deg
      · case h_2 hj hi => rw [show j = 1 from Fin.ext hj, show i = 4 from Fin.ext hi]; exact hmα
      · case h_3 hj hi => rw [show j = 2 from Fin.ext hj, show i = 4 from Fin.ext hi]; exact Submodule.neg_mem _ hmβ
      · case h_4 hj hi => rw [show j = 0 from Fin.ext hj, show i = 5 from Fin.ext hi]; exact gr_mul_eq (show rQ ∈ (U R withPin).grading 0 from D.nuR_mem 3 .r0q .e) hmα rfl
      · case h_5 hj hi => rw [show j = 1 from Fin.ext hj, show i = 5 from Fin.ext hi]; exact gr_mul_eq (show nA2 ∈ (U R withPin).grading 0 from D.nu_mem 2 (.r1a 2) .e) hmα rfl
      · case h_6 hj hi => rw [show j = 2 from Fin.ext hj, show i = 5 from Fin.ext hi]; exact Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.add_mem _ (gr_mul_eq (show nC3 ∈ (U R withPin).grading 0 from D.nu_mem 2 (.r1c 3) .e) hmα rfl) hmα) hmβ) hex_mem
      · case h_7 hj hi => rw [show j = 3 from Fin.ext hj, show i = 5 from Fin.ext hi]; exact p1U_mem R (c0_xQ R).spec.deg
      · case h_8 hj hi => rw [show j = 4 from Fin.ext hj, show i = 5 from Fin.ext hi]; exact gr_mul_eq (show nQ ∈ (U R withPin).grading 1 from D.nu_mem 2 .r1q .e) hmα rfl
      · exact Submodule.zero_mem _)
    (fun j i ↦ by
      split
      · case h_1 hj _ => rw [show j = 0 from Fin.ext hj]; exact u_left_spec (c0_xQ R).spec 6 rfl
      · case h_2 hj _ => rw [show j = 1 from Fin.ext hj]; exact u_left_spec (c0_αInf R).spec 4 rfl
      · case h_3 hj _ => rw [show j = 2 from Fin.ext hj]; exact (mul_neg _ _).trans (congrArg Neg.neg (u_left_spec (c0_βInf R).spec 4 rfl))
      · case h_4 hj _ => rw [show j = 0 from Fin.ext hj, ← mul_assoc]; exact congrArg (· * α) (val_cut_l (D.nuR 3) .r0q .e)
      · case h_5 hj _ => rw [show j = 1 from Fin.ext hj, ← mul_assoc]; exact congrArg (· * α) (val_cut_l (D.nu 2) (.r1a 2) .e)
      · case h_6 hj _ =>
          rw [show j = 2 from Fin.ext hj]; change p1U R (eP1 R 4) * (nC3 * α + α - β + extra) = _
          rw [mul_add, mul_sub, mul_add, ← mul_assoc,
            show p1U R (eP1 R 4) * nC3 = nC3 from val_cut_l (D.nu 2) (.r1c 3) .e,
            u_left_spec (c0_αInf R).spec 4 rfl, u_left_spec (c0_βInf R).spec 4 rfl, hex_l]
      · case h_7 hj _ => rw [show j = 3 from Fin.ext hj]; exact u_left_spec (c0_xQ R).spec 6 rfl
      · case h_8 hj _ => rw [show j = 4 from Fin.ext hj, ← mul_assoc]; exact congrArg (· * α) (val_cut_l (D.nu 2) .r1q .e)
      · exact mul_zero _)
    (fun j i ↦ by
      split
      · case h_1 _ hi => rw [show i = 4 from Fin.ext hi]; exact u_right_spec (c0_xQ R).spec 7 rfl
      · case h_2 _ hi => rw [show i = 4 from Fin.ext hi]; exact u_right_spec (c0_αInf R).spec 7 rfl
      · case h_3 _ hi => rw [show i = 4 from Fin.ext hi]; exact (neg_mul _ _).trans (congrArg Neg.neg (u_right_spec (c0_βInf R).spec 7 rfl))
      · case h_4 _ hi => rw [show i = 5 from Fin.ext hi]; change rQ * α * p1U R (eP1 R 7) = _; rw [mul_assoc, u_right_spec (c0_αInf R).spec 7 rfl]
      · case h_5 _ hi => rw [show i = 5 from Fin.ext hi]; change nA2 * α * p1U R (eP1 R 7) = _; rw [mul_assoc, u_right_spec (c0_αInf R).spec 7 rfl]
      · case h_6 _ hi => rw [show i = 5 from Fin.ext hi]; change (nC3 * α + α - β + extra) * p1U R (eP1 R 7) = _; rw [add_mul, sub_mul, add_mul, mul_assoc, u_right_spec (c0_αInf R).spec 7 rfl, u_right_spec (c0_βInf R).spec 7 rfl, hex_r]
      · case h_7 _ hi => rw [show i = 5 from Fin.ext hi]; exact u_right_spec (c0_xQ R).spec 7 rfl
      · case h_8 _ hi => rw [show i = 5 from Fin.ext hi]; change nQ * α * p1U R (eP1 R 7) = _; rw [mul_assoc, u_right_spec (c0_αInf R).spec 7 rfl]
      · exact zero_mul _)
    (fun j l ↦ by
      have hdα : (U R withPin).d α = 0 := u_c0_d (c0_αInf R)
      have hdβ : (U R withPin).d β = 0 := u_c0_d (c0_βInf R)
      have hdrQα : (U R withPin).d (rQ * α) = -(p1U R (xQ R) * nQ) * α :=
        (u_d_mul_right0 (show rQ ∈ (U R withPin).grading 0 from D.nuR_mem 3 .r0q .e) hdα).trans (by rw [hrQ_d])
      have hdnAα : (U R withPin).d (nA2 * α) = -(α * nQ) * α :=
        (u_d_mul_right0 (show nA2 ∈ (U R withPin).grading 0 from D.nu_mem 2 (.r1a 2) .e) hdα).trans (by rw [hnA2_d])
      have hdnCα : (U R withPin).d (nC3 * α) = β * nQ * α :=
        (u_d_mul_right0 (show nC3 ∈ (U R withPin).grading 0 from D.nu_mem 2 (.r1c 3) .e) hdα).trans (by rw [hnC3_d])
      have hdnQα : (U R withPin).d (nQ * α) = 0 :=
        (u_d_mul_right0 (show nQ ∈ (U R withPin).grading 1 from D.nu_mem 2 .r1q .e) hdα).trans (by rw [hnQ_d, zero_mul])
      fin_cases j <;> fin_cases l <;>
        simp [Fin.sum_univ_six, u_c0_d (c0_xQ R), hdα, hdβ, hex_d,
          hdrQα, hdnAα, hdnCα, hdnQα, np_0, np_m1, mul_assoc])

set_option maxHeartbeats 800000 in
private lemma tInf6_false_acyclic (D : SuccNuRel3Data R withPin) (I : InfSplitData R D)
    (h3 : IsAcyclic (tInf3 (p1LocUHom R withPin) (TwistEnd.val _ (D.nu 2) (.r1c 3) .e + p1U R (βInf R) * I.sR)
      (Submodule.add_mem _ (D.nu_mem 2 (.r1c 3) .e)
        (by simpa using SetLike.mul_mem_graded (p1U_mem R (c0_βInf R).spec.deg) I.sR_mem))
      (by rw [mul_add, show p1U R (eP1 R 4) * TwistEnd.val _ (D.nu 2) (.r1c 3) .e = _ from val_cut_l (D.nu 2) (.r1c 3) .e,
            ← mul_assoc, u_left_spec (c0_βInf R).spec 4 rfl])
      (by rw [map_add, u_d_mul0_closed (p1U_mem R (c0_βInf R).spec.deg) (u_c0_d (c0_βInf R)),
            d_nu_entry R D 2 (.r1c 3), I.dsR, mul_neg, add_neg_cancel]))) :
    IsAcyclic (tInf6 R D false) := by
  let T6 := tInf6 R D false
  let TQ := push (p1LocUHom R withPin) (q0InfT R withPin)
  let α := p1U (withPin := withPin) R (αInf R)
  let β := p1U (withPin := withPin) R (βInf R)
  let D' := TwistEnd.val _ (D.nu 2) (.r1c 3) .e + β * I.sR
  have hD_mem : D' ∈ (U R withPin).grading 0 := Submodule.add_mem _ (D.nu_mem 2 (.r1c 3) .e)
    (by simpa using SetLike.mul_mem_graded (p1U_mem R (c0_βInf R).spec.deg) I.sR_mem)
  have hD_l : p1U R (eP1 R 4) * D' = D' := by
    rw [mul_add, show p1U R (eP1 R 4) * TwistEnd.val _ (D.nu 2) (.r1c 3) .e = _ from val_cut_l (D.nu 2) (.r1c 3) .e,
      ← mul_assoc, u_left_spec (c0_βInf R).spec 4 rfl]
  have hD_d : (U R withPin).d D' = 0 := by
    rw [map_add, u_d_mul0_closed (p1U_mem R (c0_βInf R).spec.deg) (u_c0_d (c0_βInf R)),
      d_nu_entry R D 2 (.r1c 3), I.dsR, mul_neg, add_neg_cancel]
  let T3 := tInf3 (p1LocUHom R withPin) D' hD_mem hD_l hD_d
  have hα_mem : α ∈ (U R withPin).grading 0 := p1U_mem R (c0_αInf R).spec.deg
  have hβ_mem : β ∈ (U R withPin).grading 0 := p1U_mem R (c0_βInf R).spec.deg
  have hα_d : (U R withPin).d α = 0 := u_c0_d (c0_αInf R)
  have hβ_d : (U R withPin).d β = 0 := u_c0_d (c0_βInf R)
  let aQ := I.sQ * α; let aA := I.sA * α; let aR := I.sR * α
  have haQ_mem : aQ ∈ (U R withPin).grading (-1) := by simpa using SetLike.mul_mem_graded I.sQ_mem hα_mem
  have haA_mem : aA ∈ (U R withPin).grading (-1) := by simpa using SetLike.mul_mem_graded I.sA_mem hα_mem
  have haR_mem : aR ∈ (U R withPin).grading 0 := by simpa using SetLike.mul_mem_graded I.sR_mem hα_mem
  have hdaQ : (U R withPin).d aQ = (U R withPin).d I.sQ * α := u_d_mul_right0 I.sQ_mem hα_d
  have hdaA : (U R withPin).d aA = (U R withPin).d I.sA * α := u_d_mul_right0 I.sA_mem hα_d
  have hdaR : (U R withPin).d aR = (U R withPin).d I.sR * α := u_d_mul_right0 I.sR_mem hα_d
  refine acyclic_of_exists_d_eq fun m x hx hdx ↦ ?_
  have hx5 : (U R withPin).d (ent T6 x 5) = 0 := by
    have h := congrArg (ent T6 · 5) hdx; rw [ent_d, Fin.sum_univ_six] at h
    change 0 * ent T6 x 0 + 0 * ent T6 x 1 + 0 * ent T6 x 2 + 0 * ent T6 x 3 + 0 * ent T6 x 4 +
      0 * ent T6 x 5 + (-1 : ℤ) • (U R withPin).d (ent T6 x 5) = 0 at h
    simpa only [zero_mul, zero_add, neg_one_zsmul, neg_eq_zero] using h
  -- Solve the `Q0InfT` part `(x0 + aQ*x5, x1 + aA*x5, x4 + aR*x5)`.
  let xQ' : (module TQ).M :=
    (⟨fun | 0 => ent T6 x 0 + aQ * ent T6 x 5
          | 1 => ent T6 x 1 + aA * ent T6 x 5
          | 2 => ent T6 x 4 + aR * ent T6 x 5, fun i ↦ by
      fin_cases i
      · change TQ.f 0 * (ent T6 x 0 + aQ * ent T6 x 5) = ent T6 x 0 + aQ * ent T6 x 5; dsimp only [aQ]
        rw [mul_add, show TQ.f 0 * ent T6 x 0 = ent T6 x 0 from f_ent T6 x 0,
          ← mul_assoc (TQ.f 0), ← mul_assoc (TQ.f 0), show TQ.f 0 * I.sQ = I.sQ from I.sQ_l]
      · change TQ.f 1 * (ent T6 x 1 + aA * ent T6 x 5) = ent T6 x 1 + aA * ent T6 x 5; dsimp only [aA]
        rw [mul_add, show TQ.f 1 * ent T6 x 1 = ent T6 x 1 from f_ent T6 x 1,
          ← mul_assoc (TQ.f 1), ← mul_assoc (TQ.f 1), show TQ.f 1 * I.sA = I.sA from I.sA_l]
      · change TQ.f 2 * (ent T6 x 4 + aR * ent T6 x 5) = ent T6 x 4 + aR * ent T6 x 5; dsimp only [aR]
        rw [mul_add, show TQ.f 2 * ent T6 x 4 = ent T6 x 4 from f_ent T6 x 4,
          ← mul_assoc (TQ.f 2), ← mul_assoc (TQ.f 2), show TQ.f 2 * I.sR = I.sR from I.sR_l]⟩ : sub TQ)
  obtain ⟨uQ, huQ_mem, hduQ⟩ := DifferentialGradedModule.exists_d_eq_of_acyclic (q0InfT_acyclic R withPin) m xQ'
    (fun i ↦ by
      fin_cases i
      · exact Submodule.add_mem _ ((mem_grading_iff T6).mp hx 0)
          (gr_mul_eq haQ_mem (show ent T6 x 5 ∈ (U R withPin).grading (m + 1 - -1) from (mem_grading_iff T6).mp hx 5) (by change -1 + (m + 1 - -1) = m + 1 - 0; omega))
      · exact Submodule.add_mem _ ((mem_grading_iff T6).mp hx 1)
          (gr_mul_eq haA_mem (show ent T6 x 5 ∈ (U R withPin).grading (m + 1 - -1) from (mem_grading_iff T6).mp hx 5) (by change -1 + (m + 1 - -1) = m + 1 - 0; omega))
      · exact Submodule.add_mem _ ((mem_grading_iff T6).mp hx 4)
          (gr_mul_eq haR_mem (show ent T6 x 5 ∈ (U R withPin).grading (m + 1 - -1) from (mem_grading_iff T6).mp hx 5) (by change 0 + (m + 1 - -1) = m + 1 - -1; omega)))
    (ent_ext TQ (funext fun i ↦ by
      fin_cases i
      · have h0 := congrArg (ent T6 · 0) hdx; rw [ent_d, Fin.sum_univ_six] at h0
        change 0 * ent T6 x 0 + 0 * ent T6 x 1 + 0 * ent T6 x 2 + 0 * ent T6 x 3 +
          p1U R (xQ R) * ent T6 x 4 + TwistEnd.val _ (D.nuR 3) .r0q .e * α * ent T6 x 5 +
          (1 : ℤ) • (U R withPin).d (ent T6 x 0) = 0 at h0
        simp only [zero_mul, zero_add, add_zero, one_smul] at h0
        rw [ent_d, Fin.sum_univ_three]
        change p1U R 0 * (ent T6 x 0 + aQ * ent T6 x 5) + p1U R 0 * (ent T6 x 1 + aA * ent T6 x 5) +
          p1U R (xQ R) * (ent T6 x 4 + aR * ent T6 x 5) +
          (1 : ℤ) • (U R withPin).d (ent T6 x 0 + aQ * ent T6 x 5) = 0
        simp only [u_zero, zero_mul, zero_add, one_smul]
        rw [mul_add, map_add, u_d_mul_m1 haQ_mem, hx5, mul_zero, sub_zero, hdaQ]
        have heq := congrArg (fun z ↦ z * (α * ent T6 x 5)) I.dsQ
        simp only [add_mul, mul_assoc] at heq
        dsimp only [aR]
        rw [show p1U R (xQ R) * ent T6 x 4 + p1U R (xQ R) * (I.sR * α * ent T6 x 5) +
          ((U R withPin).d (ent T6 x 0) + (U R withPin).d I.sQ * α * ent T6 x 5) =
          p1U R (xQ R) * ent T6 x 4 + (p1U R (xQ R) * (I.sR * (α * ent T6 x 5)) +
            (U R withPin).d I.sQ * (α * ent T6 x 5)) + (U R withPin).d (ent T6 x 0) by
            simp only [mul_assoc]; abel, heq]
        simpa only [mul_assoc] using h0
      · have h1 := congrArg (ent T6 · 1) hdx; rw [ent_d, Fin.sum_univ_six] at h1
        change 0 * ent T6 x 0 + 0 * ent T6 x 1 + 0 * ent T6 x 2 + 0 * ent T6 x 3 +
          α * ent T6 x 4 + TwistEnd.val _ (D.nu 2) (.r1a 2) .e * α * ent T6 x 5 +
          (1 : ℤ) • (U R withPin).d (ent T6 x 1) = 0 at h1
        simp only [zero_mul, zero_add, add_zero, one_smul] at h1
        rw [ent_d, Fin.sum_univ_three]
        change p1U R 0 * (ent T6 x 0 + aQ * ent T6 x 5) + p1U R 0 * (ent T6 x 1 + aA * ent T6 x 5) +
          α * (ent T6 x 4 + aR * ent T6 x 5) +
          (1 : ℤ) • (U R withPin).d (ent T6 x 1 + aA * ent T6 x 5) = 0
        simp only [u_zero, zero_mul, zero_add, one_smul]
        rw [mul_add, map_add, u_d_mul_m1 haA_mem, hx5, mul_zero, sub_zero, hdaA]
        have heq : α * (I.sR * (α * ent T6 x 5)) + (U R withPin).d I.sA * (α * ent T6 x 5) =
            TwistEnd.val _ (D.nu 2) (.r1a 2) .e * (α * ent T6 x 5) := by
          have := congrArg (fun z ↦ z * (α * ent T6 x 5)) I.dsA
          rwa [add_mul, mul_assoc α] at this
        dsimp only [aR]
        rw [show α * ent T6 x 4 + α * (I.sR * α * ent T6 x 5) +
          ((U R withPin).d (ent T6 x 1) + (U R withPin).d I.sA * α * ent T6 x 5) =
          α * ent T6 x 4 + (α * (I.sR * (α * ent T6 x 5)) +
            (U R withPin).d I.sA * (α * ent T6 x 5)) + (U R withPin).d (ent T6 x 1) by
            simp only [mul_assoc]; abel, heq]
        simpa only [mul_assoc] using h1
      · have h4 := congrArg (ent T6 · 4) hdx; rw [ent_d, Fin.sum_univ_six] at h4
        change 0 * ent T6 x 0 + 0 * ent T6 x 1 + 0 * ent T6 x 2 + 0 * ent T6 x 3 + 0 * ent T6 x 4 +
          TwistEnd.val _ (D.nu 2) .r1q .e * α * ent T6 x 5 +
          (-1 : ℤ) • (U R withPin).d (ent T6 x 4) = 0 at h4
        simp only [zero_mul, zero_add, neg_one_zsmul] at h4
        rw [ent_d, Fin.sum_univ_three]
        change p1U R 0 * (ent T6 x 0 + aQ * ent T6 x 5) + p1U R 0 * (ent T6 x 1 + aA * ent T6 x 5) +
          p1U R 0 * (ent T6 x 4 + aR * ent T6 x 5) +
          (-1 : ℤ) • (U R withPin).d (ent T6 x 4 + aR * ent T6 x 5) = 0
        simp only [u_zero, zero_mul, zero_add, neg_one_zsmul]
        rw [map_add, u_d_mul0 haR_mem, hx5, mul_zero, add_zero, hdaR, I.dsR]
        simp only [neg_mul, neg_add, neg_neg]; rwa [add_comm]))
  -- Solve the `T3` part `(x2 + β * uQ_2, x3, x5)`.
  have huQ2 : -((U R withPin).d (ent TQ uQ 2)) = ent T6 x 4 + aR * ent T6 x 5 := by
    have h := congrArg (ent TQ · 2) hduQ; rw [ent_d, Fin.sum_univ_three] at h
    change p1U R 0 * ent TQ uQ 0 + p1U R 0 * ent TQ uQ 1 + p1U R 0 * ent TQ uQ 2 +
      (-1 : ℤ) • (U R withPin).d (ent TQ uQ 2) = ent T6 x 4 + aR * ent T6 x 5 at h
    simpa only [u_zero, zero_mul, zero_add, neg_one_zsmul] using h
  let x3' : (module T3).M :=
    (⟨fun | 0 => ent T6 x 2 + β * ent TQ uQ 2 | 1 => ent T6 x 3 | 2 => ent T6 x 5, fun i ↦ by
      fin_cases i
      · change T3.f 0 * (ent T6 x 2 + β * ent TQ uQ 2) = ent T6 x 2 + β * ent TQ uQ 2
        rw [mul_add, show T3.f 0 * ent T6 x 2 = ent T6 x 2 from f_ent T6 x 2,
          ← mul_assoc (T3.f 0), show T3.f 0 * β = β from u_left_spec (c0_βInf R).spec 4 rfl]
      · exact f_ent T6 x 3
      · exact f_ent T6 x 5⟩ : sub T3)
  obtain ⟨u3, hu3_mem, hdu3⟩ := DifferentialGradedModule.exists_d_eq_of_acyclic h3 m x3'
    (fun i ↦ by
      fin_cases i
      · exact Submodule.add_mem _ ((mem_grading_iff T6).mp hx 2)
          (gr_mul_eq hβ_mem (show ent TQ uQ 2 ∈ (U R withPin).grading (m - -1) from (mem_grading_iff TQ).mp huQ_mem 2) (by change 0 + (m - -1) = m + 1 - 0; omega))
      · exact (mem_grading_iff T6).mp hx 3
      · exact (mem_grading_iff T6).mp hx 5)
    (ent_ext T3 (funext fun i ↦ by
      fin_cases i
      · have h2 := congrArg (ent T6 · 2) hdx; rw [ent_d, Fin.sum_univ_six] at h2
        change 0 * ent T6 x 0 + 0 * ent T6 x 1 + 0 * ent T6 x 2 + 0 * ent T6 x 3 +
          (-β) * ent T6 x 4 + (TwistEnd.val _ (D.nu 2) (.r1c 3) .e * α + α - β + 0) * ent T6 x 5 +
          (1 : ℤ) • (U R withPin).d (ent T6 x 2) = 0 at h2
        simp only [zero_mul, zero_add, add_zero, one_smul] at h2
        rw [ent_d, Fin.sum_univ_three]
        change 0 * (ent T6 x 2 + β * ent TQ uQ 2) + 0 * ent T6 x 3 +
          (D' * α + α - β) * ent T6 x 5 +
          (1 : ℤ) • (U R withPin).d (ent T6 x 2 + β * ent TQ uQ 2) = 0
        simp only [zero_mul, zero_add, one_smul]
        rw [map_add, u_d_mul0_closed hβ_mem hβ_d,
          show (U R withPin).d (ent TQ uQ 2) = -(ent T6 x 4 + aR * ent T6 x 5) from by rw [← neg_neg ((U R withPin).d _), huQ2]]
        dsimp only [D', aR]
        simp only [add_mul, sub_mul, mul_add, mul_neg, neg_mul, mul_assoc, sub_eq_add_neg, neg_add] at h2 ⊢
        rw [← h2]; abel
      · have h := congrArg (ent T6 · 3) hdx; rw [ent_d, Fin.sum_univ_six] at h
        change 0 * ent T6 x 0 + 0 * ent T6 x 1 + 0 * ent T6 x 2 + 0 * ent T6 x 3 + 0 * ent T6 x 4 +
          p1U R (xQ R) * ent T6 x 5 + (1 : ℤ) • (U R withPin).d (ent T6 x 3) = 0 at h
        rw [ent_d, Fin.sum_univ_three]
        change 0 * (ent T6 x 2 + β * ent TQ uQ 2) + 0 * ent T6 x 3 + p1U R (xQ R) * ent T6 x 5 +
          (1 : ℤ) • (U R withPin).d (ent T6 x 3) = 0
        simpa only [zero_mul, zero_add, one_smul] using h
      · rw [ent_d, Fin.sum_univ_three]
        change 0 * (ent T6 x 2 + β * ent TQ uQ 2) + 0 * ent T6 x 3 + 0 * ent T6 x 5 +
          (-1 : ℤ) • (U R withPin).d (ent T6 x 5) = 0
        simp only [zero_mul, zero_add, hx5, smul_zero]))
  have hu3_2 : (U R withPin).d (ent T3 u3 2) = -ent T6 x 5 := by
    have h := congrArg (ent T3 · 2) hdu3; rw [ent_d, Fin.sum_univ_three] at h
    change 0 * ent T3 u3 0 + 0 * ent T3 u3 1 + 0 * ent T3 u3 2 +
      (-1 : ℤ) • (U R withPin).d (ent T3 u3 2) = ent T6 x 5 at h
    simp only [zero_mul, zero_add, neg_one_zsmul] at h
    exact eq_neg_of_neg_eq h
  have huQ0 : p1U R (xQ R) * ent TQ uQ 2 + (U R withPin).d (ent TQ uQ 0) = ent T6 x 0 + aQ * ent T6 x 5 := by
    have h := congrArg (ent TQ · 0) hduQ; rw [ent_d, Fin.sum_univ_three] at h
    change p1U R 0 * ent TQ uQ 0 + p1U R 0 * ent TQ uQ 1 + p1U R (xQ R) * ent TQ uQ 2 +
      (1 : ℤ) • (U R withPin).d (ent TQ uQ 0) = ent T6 x 0 + aQ * ent T6 x 5 at h
    simpa only [u_zero, zero_mul, zero_add, one_smul] using h
  have huQ1 : α * ent TQ uQ 2 + (U R withPin).d (ent TQ uQ 1) = ent T6 x 1 + aA * ent T6 x 5 := by
    have h := congrArg (ent TQ · 1) hduQ; rw [ent_d, Fin.sum_univ_three] at h
    change p1U R 0 * ent TQ uQ 0 + p1U R 0 * ent TQ uQ 1 + α * ent TQ uQ 2 +
      (1 : ℤ) • (U R withPin).d (ent TQ uQ 1) = ent T6 x 1 + aA * ent T6 x 5 at h
    simpa only [u_zero, zero_mul, zero_add, one_smul] using h
  let y : (module T6).M :=
    (⟨fun | 0 => ent TQ uQ 0 - aQ * ent T3 u3 2
          | 1 => ent TQ uQ 1 - aA * ent T3 u3 2
          | 2 => ent T3 u3 0
          | 3 => ent T3 u3 1
          | 4 => ent TQ uQ 2 - aR * ent T3 u3 2
          | 5 => ent T3 u3 2, fun i ↦ by
      fin_cases i
      · change T6.f 0 * (ent TQ uQ 0 - aQ * ent T3 u3 2) = ent TQ uQ 0 - aQ * ent T3 u3 2; dsimp only [aQ]
        rw [mul_sub, show T6.f 0 * ent TQ uQ 0 = ent TQ uQ 0 from f_ent TQ uQ 0,
          ← mul_assoc (T6.f 0), ← mul_assoc (T6.f 0), show T6.f 0 * I.sQ = I.sQ from I.sQ_l]
      · change T6.f 1 * (ent TQ uQ 1 - aA * ent T3 u3 2) = ent TQ uQ 1 - aA * ent T3 u3 2; dsimp only [aA]
        rw [mul_sub, show T6.f 1 * ent TQ uQ 1 = ent TQ uQ 1 from f_ent TQ uQ 1,
          ← mul_assoc (T6.f 1), ← mul_assoc (T6.f 1), show T6.f 1 * I.sA = I.sA from I.sA_l]
      · exact f_ent T3 u3 0
      · exact f_ent T3 u3 1
      · change T6.f 4 * (ent TQ uQ 2 - aR * ent T3 u3 2) = ent TQ uQ 2 - aR * ent T3 u3 2; dsimp only [aR]
        rw [mul_sub, show T6.f 4 * ent TQ uQ 2 = ent TQ uQ 2 from f_ent TQ uQ 2,
          ← mul_assoc (T6.f 4), ← mul_assoc (T6.f 4), show T6.f 4 * I.sR = I.sR from I.sR_l]
      · exact f_ent T3 u3 2⟩ : sub T6)
  refine ⟨y, fun i ↦ ?_, ent_ext T6 (funext fun i ↦ ?_)⟩
  · fin_cases i
    · exact Submodule.sub_mem _ ((mem_grading_iff TQ).mp huQ_mem 0)
        (gr_mul_eq haQ_mem (show ent T3 u3 2 ∈ (U R withPin).grading (m - -1) from (mem_grading_iff T3).mp hu3_mem 2) (by change -1 + (m - -1) = m - 0; omega))
    · exact Submodule.sub_mem _ ((mem_grading_iff TQ).mp huQ_mem 1)
        (gr_mul_eq haA_mem (show ent T3 u3 2 ∈ (U R withPin).grading (m - -1) from (mem_grading_iff T3).mp hu3_mem 2) (by change -1 + (m - -1) = m - 0; omega))
    · exact (mem_grading_iff T3).mp hu3_mem 0
    · exact (mem_grading_iff T3).mp hu3_mem 1
    · exact Submodule.sub_mem _ ((mem_grading_iff TQ).mp huQ_mem 2)
        (gr_mul_eq haR_mem (show ent T3 u3 2 ∈ (U R withPin).grading (m - -1) from (mem_grading_iff T3).mp hu3_mem 2) (by change 0 + (m - -1) = m - -1; omega))
    · exact (mem_grading_iff T3).mp hu3_mem 2
  · rw [ent_d, Fin.sum_univ_six]
    fin_cases i
    · change 0 * ent T6 y 0 + 0 * ent T6 y 1 + 0 * ent T6 y 2 + 0 * ent T6 y 3 +
        p1U R (xQ R) * (ent TQ uQ 2 - aR * ent T3 u3 2) +
        TwistEnd.val _ (D.nuR 3) .r0q .e * α * ent T3 u3 2 +
        (1 : ℤ) • (U R withPin).d (ent TQ uQ 0 - aQ * ent T3 u3 2) = ent T6 x 0
      simp only [zero_mul, zero_add, one_smul]
      rw [mul_sub, map_sub, u_d_mul_m1 haQ_mem, hu3_2, hdaQ]
      have heq := congrArg (fun z ↦ z * (α * ent T3 u3 2)) I.dsQ
      simp only [add_mul, mul_assoc] at heq
      dsimp only [aQ, aR] at huQ0 ⊢
      simp only [mul_neg, mul_assoc, sub_eq_add_neg, neg_add, neg_neg] at heq huQ0 ⊢
      rw [← heq]
      rw [show p1U R (xQ R) * ent TQ uQ 2 + -(p1U R (xQ R) * (I.sR * (α * ent T3 u3 2))) +
        (p1U R (xQ R) * (I.sR * (α * ent T3 u3 2)) + (U R withPin).d I.sQ * (α * ent T3 u3 2)) +
        ((U R withPin).d (ent TQ uQ 0) + (-((U R withPin).d I.sQ * (α * ent T3 u3 2)) + -(I.sQ * (α * ent T6 x 5)))) =
        (p1U R (xQ R) * ent TQ uQ 2 + (U R withPin).d (ent TQ uQ 0)) + -(I.sQ * (α * ent T6 x 5)) by abel, huQ0]
      abel
    · change 0 * ent T6 y 0 + 0 * ent T6 y 1 + 0 * ent T6 y 2 + 0 * ent T6 y 3 +
        α * (ent TQ uQ 2 - aR * ent T3 u3 2) +
        TwistEnd.val _ (D.nu 2) (.r1a 2) .e * α * ent T3 u3 2 +
        (1 : ℤ) • (U R withPin).d (ent TQ uQ 1 - aA * ent T3 u3 2) = ent T6 x 1
      simp only [zero_mul, zero_add, one_smul]
      rw [mul_sub, map_sub, u_d_mul_m1 haA_mem, hu3_2, hdaA]
      have heq : α * (I.sR * (α * ent T3 u3 2)) + (U R withPin).d I.sA * (α * ent T3 u3 2) =
          TwistEnd.val _ (D.nu 2) (.r1a 2) .e * (α * ent T3 u3 2) := by
        have := congrArg (fun z ↦ z * (α * ent T3 u3 2)) I.dsA
        rwa [add_mul, mul_assoc α] at this
      dsimp only [aA, aR] at huQ1 ⊢
      simp only [mul_neg, sub_eq_add_neg, neg_add, neg_neg] at huQ1 ⊢
      rw [← mul_assoc, ← mul_assoc]
      rw [show α * ent TQ uQ 2 + -(α * I.sR * α * ent T3 u3 2) +
        TwistEnd.val _ (D.nu 2) (.r1a 2) .e * α * ent T3 u3 2 +
        ((U R withPin).d (ent TQ uQ 1) + (-((U R withPin).d I.sA * α * ent T3 u3 2) + -(I.sA * α * ent T6 x 5))) =
        (α * ent TQ uQ 2 + (U R withPin).d (ent TQ uQ 1)) +
        (TwistEnd.val _ (D.nu 2) (.r1a 2) .e * α * ent T3 u3 2 -
          (α * (I.sR * (α * ent T3 u3 2)) + (U R withPin).d I.sA * (α * ent T3 u3 2))) +
        -(I.sA * α * ent T6 x 5) by simp only [mul_assoc, sub_eq_add_neg, neg_add]; abel, heq, huQ1]
      simp only [mul_assoc, sub_eq_add_neg, neg_add]; abel
    · have h30 := congrArg (ent T3 · 0) hdu3; rw [ent_d, Fin.sum_univ_three] at h30
      change 0 * ent T3 u3 0 + 0 * ent T3 u3 1 + (D' * α + α - β) * ent T3 u3 2 +
        (1 : ℤ) • (U R withPin).d (ent T3 u3 0) = ent T6 x 2 + β * ent TQ uQ 2 at h30
      simp only [zero_mul, zero_add, one_smul] at h30
      change 0 * ent T6 y 0 + 0 * ent T6 y 1 + 0 * ent T6 y 2 + 0 * ent T6 y 3 +
        (-β) * (ent TQ uQ 2 - aR * ent T3 u3 2) +
        (TwistEnd.val _ (D.nu 2) (.r1c 3) .e * α + α - β + 0) * ent T3 u3 2 +
        (1 : ℤ) • (U R withPin).d (ent T3 u3 0) = ent T6 x 2
      simp only [zero_mul, zero_add, add_zero, one_smul]
      dsimp only [D', aR] at h30 ⊢
      simp only [add_mul, sub_mul, mul_add, mul_sub, mul_neg, neg_mul, mul_assoc, sub_eq_add_neg, neg_add, neg_neg] at h30 ⊢
      rw [show -(β * ent TQ uQ 2) + β * (I.sR * (α * ent T3 u3 2)) +
        (TwistEnd.val _ (D.nu 2) (.r1c 3) .e * (α * ent T3 u3 2) + α * ent T3 u3 2 + -(β * ent T3 u3 2)) +
        (U R withPin).d (ent T3 u3 0) =
        (TwistEnd.val _ (D.nu 2) (.r1c 3) .e * (α * ent T3 u3 2) + β * (I.sR * (α * ent T3 u3 2)) +
          α * ent T3 u3 2 + -(β * ent T3 u3 2) + (U R withPin).d (ent T3 u3 0)) + -(β * ent TQ uQ 2) by abel, h30]
      abel
    · have h31 := congrArg (ent T3 · 1) hdu3; rw [ent_d, Fin.sum_univ_three] at h31
      change 0 * ent T3 u3 0 + 0 * ent T3 u3 1 + p1U R (xQ R) * ent T3 u3 2 +
        (1 : ℤ) • (U R withPin).d (ent T3 u3 1) = ent T6 x 3 at h31
      change 0 * ent T6 y 0 + 0 * ent T6 y 1 + 0 * ent T6 y 2 + 0 * ent T6 y 3 + 0 * ent T6 y 4 +
        p1U R (xQ R) * ent T3 u3 2 + (1 : ℤ) • (U R withPin).d (ent T3 u3 1) = ent T6 x 3
      simpa only [zero_mul, zero_add, one_smul] using h31
    · change 0 * ent T6 y 0 + 0 * ent T6 y 1 + 0 * ent T6 y 2 + 0 * ent T6 y 3 + 0 * ent T6 y 4 +
        TwistEnd.val _ (D.nu 2) .r1q .e * α * ent T3 u3 2 +
        (-1 : ℤ) • (U R withPin).d (ent TQ uQ 2 - aR * ent T3 u3 2) = ent T6 x 4
      simp only [zero_mul, zero_add, neg_one_zsmul]
      rw [map_sub, u_d_mul0 haR_mem, hu3_2, hdaR, I.dsR]
      simp only [neg_mul, mul_neg, sub_eq_add_neg, neg_add, neg_neg]
      rw [show TwistEnd.val _ (D.nu 2) .r1q .e * α * ent T3 u3 2 +
        (-((U R withPin).d (ent TQ uQ 2)) + (-(TwistEnd.val _ (D.nu 2) .r1q .e * α * ent T3 u3 2) + -(aR * ent T6 x 5))) =
        -((U R withPin).d (ent TQ uQ 2)) + -(aR * ent T6 x 5) by abel, huQ2]
      abel
    · change 0 * ent T6 y 0 + 0 * ent T6 y 1 + 0 * ent T6 y 2 + 0 * ent T6 y 3 + 0 * ent T6 y 4 +
        0 * ent T6 y 5 + (-1 : ℤ) • (U R withPin).d (ent T3 u3 2) = ent T6 x 5
      simp only [zero_mul, zero_add, neg_one_zsmul, hu3_2, neg_neg]

private lemma tInf6_acyclic (D : SuccNuRel3Data R withPin) (G : SuccGammaData R withPin D) (isV : Bool) :
    IsAcyclic (tInf6 R D isV) := by
  obtain ⟨I⟩ := exists_infSplitData R D G
  let D' := TwistEnd.val _ (D.nu 2) (.r1c 3) .e + p1U R (βInf R) * I.sR
  have hD_mem : D' ∈ (U R withPin).grading 0 := Submodule.add_mem _ (D.nu_mem 2 (.r1c 3) .e)
    (by simpa using SetLike.mul_mem_graded (p1U_mem R (c0_βInf R).spec.deg) I.sR_mem)
  have hD_l : p1U R (eP1 R 4) * D' = D' := by
    rw [mul_add, show p1U R (eP1 R 4) * TwistEnd.val _ (D.nu 2) (.r1c 3) .e = _ from val_cut_l (D.nu 2) (.r1c 3) .e,
      ← mul_assoc, u_left_spec (c0_βInf R).spec 4 rfl]
  have hD_d : (U R withPin).d D' = 0 := by
    rw [map_add, u_d_mul0_closed (p1U_mem R (c0_βInf R).spec.deg) (u_c0_d (c0_βInf R)),
      d_nu_entry R D 2 (.r1c 3), I.dsR, mul_neg, add_neg_cancel]
  have hF : IsAcyclic (tInf6 R D false) :=
    tInf6_false_acyclic R D I (tInf3_acyclic (p1LocUHom R withPin) (p1TestU_acyclic R withPin 0) (isAcyclic_kInf R withPin) D' I.b' hD_mem hD_l hD_d I.b'_mem I.b'_l I.db'
      (uInfMod_acyclic (p1LocUHom R withPin) (p1TestU_acyclic R withPin 9) D' I.b' I.p1 I.p0 hD_mem hD_d I.b'_mem I.db' I.p1_mem I.p0_mem
        I.p1_l I.p0_l I.dp1 I.dp0))
  cases isV with
  | false => exact hF
  | true =>
    have hcol : ∀ j : Fin 6, (tInf6 R D true).δ j 2 = 0 := fun j ↦ by fin_cases j <;> rfl
    refine isAcyclic_of_elemRowZeroCol' (tInf6 R D true) 2 3 (by decide) rfl hcol
      (-(p1U R (at_ R * aq1 R 2)))
      (Submodule.neg_mem _ (p1U_mem R ((c0_t R).mul (c0_aq1 R 2)).spec.deg))
      (by rw [map_neg, u_c0_d ((c0_t R).mul (c0_aq1 R 2)), neg_zero])
      (by exact (mul_neg _ _).trans (congrArg Neg.neg (u_left_spec ((c0_t R).mul (c0_aq1 R 2)).spec 4 rfl))) ?_
    refine isAcyclic_of_congr (T₁ := tInf6 R D false) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun j i ↦ ?_) hF
    change (tInf6 R D false).δ j i =
      (tInf6 R D true).δ j i + if j = 2 then -(p1U R (at_ R * aq1 R 2)) * (tInf6 R D true).δ 3 i else 0
    by_cases hj : j = 2
    · subst hj; simp only [↓reduceIte, neg_mul]
      by_cases hi : i = 5
      · subst hi
        change _ + 0 = _ + p1U R (at_ R * aq1 R 2 * xQ R) + -(p1U R (at_ R * aq1 R 2) * p1U R (xQ R))
        rw [← u_mul, add_neg_cancel_right, add_zero]
      · have h3i : (tInf6 R D true).δ 3 i = 0 := by fin_cases i <;> first | rfl | exact absurd rfl hi
        have heq : (tInf6 R D false).δ 2 i = (tInf6 R D true).δ 2 i := by fin_cases i <;> first | rfl | exact absurd rfl hi
        rw [h3i, mul_zero, neg_zero, add_zero, heq]
    · simp only [hj, ↓reduceIte, add_zero]
      fin_cases j <;> fin_cases i <;> first | exact absurd rfl hj | rfl

end ReducedInf

/-! ## Section 5: 24 → 8 → 6 reduction for `p1TestUInf` and `p1TestVInf` -/

section InducedInf

variable (R : Type) [CommRing R] {withPin : Bool}

private def infTest (isV : Bool) : P1Test R withPin :=
  if isV then p1TestVInf R withPin else p1TestUInf R withPin

private lemma infTest_size (isV : Bool) :
    @DrinfeldTest.size R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) (infTest R isV) = 5 := by
  cases isV <;> rfl

private def infKeep : Fin 8 → Fin 5 × SuccIdx
  | 0 => (0, .r0q)
  | 1 => (1, .r1a 2)
  | 2 => (1, .r1c 3)
  | 3 => (4, .q1r)
  | 4 => (1, .r1q)
  | 5 => (4, .q1y)
  | 6 => (1, .r1b 2)
  | 7 => (2, .h)

private def infPairL : Fin 8 → Fin 5 × SuccIdx
  | 0 => (0, .r0a 0) | 1 => (0, .r0a 1)
  | 2 => (0, .r0b 0) | 3 => (0, .r0b 1)
  | 4 => (0, .r0c 0) | 5 => (0, .r0c 1) | 6 => (0, .r0c 2)
  | 7 => (3, .q0)

private def infPairR : Fin 8 → Fin 5 × SuccIdx
  | 0 => (1, .r1a 0) | 1 => (1, .r1a 1)
  | 2 => (1, .r1b 0) | 3 => (1, .r1b 1)
  | 4 => (1, .r1c 0) | 5 => (1, .r1c 1) | 6 => (1, .r1c 2)
  | 7 => (4, .q1x)

set_option maxHeartbeats 800000 in
private def infIdxEquiv (isV : Bool) :
    Fin 8 ⊕ (Fin 8 ⊕ Fin 8) ≃
      { p : Fin (@DrinfeldTest.size R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) (infTest R isV)) × SuccIdx //
        p.2.vert = @DrinfeldTest.v R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) (infTest R isV) p.1 } :=
  let toP : Fin 8 ⊕ (Fin 8 ⊕ Fin 8) → Fin 5 × SuccIdx
    | .inl k => infKeep k
    | .inr (.inl k) => infPairL k
    | .inr (.inr k) => infPairR k
  let e5 : Fin 5 ≃ Fin (@DrinfeldTest.size R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) (infTest R isV)) :=
    finCongr (infTest_size R isV).symm
  { toFun := fun x ↦ ⟨(e5 (toP x).1, (toP x).2), by
      cases isV <;> (rcases x with k | k | k <;> fin_cases k <;> rfl)⟩
    invFun := fun ⟨⟨a, s⟩, _⟩ ↦ match (e5.symm a).1, s with
      | 0, .r0q => .inl 0 | 1, .r1a 2 => .inl 1 | 1, .r1c 3 => .inl 2 | 4, .q1r => .inl 3
      | 1, .r1q => .inl 4 | 4, .q1y => .inl 5 | 1, .r1b 2 => .inl 6 | 2, .h => .inl 7
      | 0, .r0a 0 => .inr (.inl 0) | 0, .r0a 1 => .inr (.inl 1)
      | 0, .r0b 0 => .inr (.inl 2) | 0, .r0b 1 => .inr (.inl 3)
      | 0, .r0c 0 => .inr (.inl 4) | 0, .r0c 1 => .inr (.inl 5) | 0, .r0c 2 => .inr (.inl 6)
      | 3, .q0 => .inr (.inl 7)
      | 1, .r1a 0 => .inr (.inr 0) | 1, .r1a 1 => .inr (.inr 1)
      | 1, .r1b 0 => .inr (.inr 2) | 1, .r1b 1 => .inr (.inr 3)
      | 1, .r1c 0 => .inr (.inr 4) | 1, .r1c 1 => .inr (.inr 5) | 1, .r1c 2 => .inr (.inr 6)
      | 4, .q1x => .inr (.inr 7)
      | _, _ => .inl 0
    left_inv := fun x ↦ by
      cases isV <;> (rcases x with k | k | k <;> fin_cases k <;> rfl)
    right_inv := fun ⟨⟨a, s⟩, hs⟩ ↦ by
      cases isV <;> (
        fin_cases a
        · change s.vert = 2 at hs
          cases s with
          | r0q => rfl | r0a k | r0b k => fin_cases k <;> rfl | r0c k => fin_cases k <;> rfl
          | r1a k | r1b k => fin_cases k <;> exact absurd hs (by decide)
          | r1c k => fin_cases k <;> exact absurd hs (by decide)
          | _ => exact absurd hs (by decide)
        · change s.vert = 3 at hs
          cases s with
          | r1q => rfl | r1a k | r1b k => fin_cases k <;> rfl | r1c k => fin_cases k <;> rfl
          | r0a k | r0b k => fin_cases k <;> exact absurd hs (by decide)
          | r0c k => fin_cases k <;> exact absurd hs (by decide)
          | _ => exact absurd hs (by decide)
        · change s.vert = 5 at hs
          cases s with
          | h => rfl
          | r0a k | r0b k => fin_cases k <;> exact absurd hs (by decide)
          | r0c k | r1a k | r1b k => fin_cases k <;> exact absurd hs (by decide)
          | r1c k => fin_cases k <;> exact absurd hs (by decide)
          | _ => exact absurd hs (by decide)
        · change s.vert = 6 at hs
          cases s with
          | q0 => rfl
          | r0a k | r0b k => fin_cases k <;> exact absurd hs (by decide)
          | r0c k | r1a k | r1b k => fin_cases k <;> exact absurd hs (by decide)
          | r1c k => fin_cases k <;> exact absurd hs (by decide)
          | _ => exact absurd hs (by decide)
        · change s.vert = 7 at hs
          cases s with
          | q1r | q1x | q1y => rfl
          | r0a k | r0b k => fin_cases k <;> exact absurd hs (by decide)
          | r0c k | r1a k | r1b k => fin_cases k <;> exact absurd hs (by decide)
          | r1c k => fin_cases k <;> exact absurd hs (by decide)
          | _ => exact absurd hs (by decide)) }

/-- The 8-vertex reduced complex on `(r0q, r1a 2, r1c 3, q1r, r1q, q1y, r1b 2, h)`
(extending `tInf6` by the `TInv` subcomplex `{r1b 2, h}`). -/
private def tInf8 (D : SuccNuRel3Data R withPin) (isV : Bool) : Data (U R withPin) (Fin 8) :=
  let α := p1U (withPin := withPin) R (αInf R)
  let T6 := tInf6 R D isV
  let nB2 := TwistEnd.val _ (D.nu 2) (.r1b 2) .e
  let nQ := TwistEnd.val _ (D.nu 2) .r1q .e
  mkUCol (p1LocUHom R withPin) 8 ![6, 4, 4, 6, 7, 7, 4, 5] ![0, 0, 0, 0, -1, -1, 0, -1]
    (fun j i ↦
      if hj : j.1 < 6 then
        if hi : i.1 < 6 then T6.δ ⟨j.1, hj⟩ ⟨i.1, hi⟩ else 0
      else if j.1 = 6 ∧ i.1 = 4 then p1U R (at_ R * aq1 R 2 * xQ R)
      else if j.1 = 6 ∧ i.1 = 5 then nB2 * α
      else if j.1 = 6 ∧ i.1 = 7 then p1U R (at_ R)
      else 0)
    (fun j i ↦ by
      by_cases hj : j.1 < 6
      · by_cases hi : i.1 < 6
        · simp only [hj, hi, ↓reduceDIte]
          have hm := T6.δ_mem ⟨j.1, hj⟩ ⟨i.1, hi⟩
          have hd : ∀ (k : Fin 8) (hk : k.1 < 6),
              (![0, 0, 0, 0, -1, -1, 0, -1] : Fin 8 → ℤ) k = T6.deg ⟨k.1, hk⟩ := by
            rintro ⟨k, hk'⟩ hk; interval_cases k <;> rfl
          rwa [hd j hj, hd i hi]
        · simp only [hj, hi, ↓reduceDIte]; exact Submodule.zero_mem _
      · simp only [hj, ↓reduceDIte]
        have hmnB : nB2 * α ∈ (U R withPin).grading 0 :=
          gr_mul_eq (show nB2 ∈ (U R withPin).grading 0 from D.nu_mem 2 (.r1b 2) .e)
            (p1U_mem R (c0_αInf R).spec.deg) rfl
        split_ifs with h1 h2 h3
        · rw [show j = 6 from Fin.ext h1.1, show i = 4 from Fin.ext h1.2]
          exact p1U_mem R (((c0_t R).mul (c0_aq1 R 2)).mul (c0_xQ R)).spec.deg
        · rw [show j = 6 from Fin.ext h2.1, show i = 5 from Fin.ext h2.2]; exact hmnB
        · rw [show j = 6 from Fin.ext h3.1, show i = 7 from Fin.ext h3.2]; exact p1U_mem R (c0_t R).spec.deg
        · exact Submodule.zero_mem _)
    (fun j i ↦ by
      by_cases hj : j.1 < 6
      · by_cases hi : i.1 < 6
        · simp only [hj, hi, ↓reduceDIte]
          have hv : ∀ (k : Fin 8) (hk : k.1 < 6),
              (![6, 4, 4, 6, 7, 7, 4, 5] : Fin 8 → Fin 8) k =
                (![6, 4, 4, 6, 7, 7] : Fin 6 → Fin 8) ⟨k.1, hk⟩ := by
            rintro ⟨k, hk'⟩ hk; interval_cases k <;> rfl
          rw [hv j hj]; exact T6.δ_left ⟨j.1, hj⟩ ⟨i.1, hi⟩
        · simp only [hj, hi, ↓reduceDIte]; exact mul_zero _
      · simp only [hj, ↓reduceDIte]
        have hlnB : p1U R (eP1 R 4) * (nB2 * α) = nB2 * α := by
          rw [← mul_assoc]; exact congrArg (· * α) (val_cut_l (D.nu 2) (.r1b 2) .e)
        split_ifs with h1 h2 h3
        · rw [show j = 6 from Fin.ext h1.1]
          exact u_left_spec (((c0_t R).mul (c0_aq1 R 2)).mul (c0_xQ R)).spec 4 rfl
        · rw [show j = 6 from Fin.ext h2.1]; exact hlnB
        · rw [show j = 6 from Fin.ext h3.1]; exact u_left_spec (c0_t R).spec 4 rfl
        · exact mul_zero _)
    (fun j i ↦ by
      by_cases hj : j.1 < 6
      · by_cases hi : i.1 < 6
        · simp only [hj, hi, ↓reduceDIte]
          have hv : ∀ (k : Fin 8) (hk : k.1 < 6),
              (![6, 4, 4, 6, 7, 7, 4, 5] : Fin 8 → Fin 8) k =
                (![6, 4, 4, 6, 7, 7] : Fin 6 → Fin 8) ⟨k.1, hk⟩ := by
            rintro ⟨k, hk'⟩ hk; interval_cases k <;> rfl
          rw [hv i hi]; exact T6.δ_right ⟨j.1, hj⟩ ⟨i.1, hi⟩
        · simp only [hj, hi, ↓reduceDIte]; exact zero_mul _
      · simp only [hj, ↓reduceDIte]
        have hrnB : nB2 * α * p1U R (eP1 R 7) = nB2 * α := by
          rw [mul_assoc, u_right_spec (c0_αInf R).spec 7 rfl]
        split_ifs with h1 h2 h3
        · rw [show i = 4 from Fin.ext h1.2]
          exact u_right_spec (((c0_t R).mul (c0_aq1 R 2)).mul (c0_xQ R)).spec 7 rfl
        · rw [show i = 5 from Fin.ext h2.2]; exact hrnB
        · rw [show i = 7 from Fin.ext h3.2]; exact u_right_spec (c0_t R).spec 5 rfl
        · exact zero_mul _)
    (fun j l ↦ by
      by_cases hj : j.1 < 6
      · by_cases hl : l.1 < 6
        · rw [Fin.sum_univ_eight]
          simp only [hj, hl, ↓reduceDIte, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
            show (3 : Fin 8).1 = 3 from rfl, show (4 : Fin 8).1 = 4 from rfl,
            show (5 : Fin 8).1 = 5 from rfl, show (6 : Fin 8).1 = 6 from rfl,
            show (7 : Fin 8).1 = 7 from rfl,
            show (0 : ℕ) < 6 by decide, show (1 : ℕ) < 6 by decide, show (2 : ℕ) < 6 by decide,
            show (3 : ℕ) < 6 by decide, show (4 : ℕ) < 6 by decide, show (5 : ℕ) < 6 by decide,
            show ¬ ((6 : ℕ) < 6) by decide, show ¬ ((7 : ℕ) < 6) by decide, zero_mul, add_zero]
          have hd : (![0, 0, 0, 0, -1, -1, 0, -1] : Fin 8 → ℤ) j = T6.deg ⟨j.1, hj⟩ := by
            rcases j with ⟨j, hj'⟩; interval_cases j <;> rfl
          rw [hd]
          have hmc := T6.mc ⟨j.1, hj⟩ ⟨l.1, hl⟩
          rwa [Fin.sum_univ_six] at hmc
        · simp only [hj, hl, ↓reduceDIte, map_zero, smul_zero, add_zero]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          by_cases hi : i.1 < 6 <;> simp [hi]
      · have hnB2_d : (U R withPin).d nB2 = -(p1U R (at_ R * aq1 R 2 * xQ R) * nQ) :=
          d_nu_entry R D 2 (.r1b 2)
        have hdα : (U R withPin).d α = 0 := u_c0_d (c0_αInf R)
        have hdtq : (U R withPin).d (p1U R (at_ R * (aq1 R 2 * xQ R))) = 0 := by
          have := u_c0_d (withPin := withPin) (((c0_t R).mul (c0_aq1 R 2)).mul (c0_xQ R))
          rwa [mul_assoc (at_ R)] at this
        have hdnBα : (U R withPin).d (nB2 * α) = -(p1U R (at_ R * (aq1 R 2 * xQ R)) * nQ) * α := by
          have := (u_d_mul_right0 (show nB2 ∈ (U R withPin).grading 0 from D.nu_mem 2 (.r1b 2) .e) hdα).trans (by rw [hnB2_d])
          rwa [mul_assoc (at_ R)] at this
        rcases j with ⟨j, hj'⟩; interval_cases j <;> fin_cases l <;>
          simp [Fin.sum_univ_eight, T6, tInf6, mkUCol, u_c0_d (c0_t R), hdtq, hdnBα, mul_assoc]
        · dsimp only [nQ, α, αInf]; rw [mul_assoc (at_ R) (aq0 R 2)]; exact add_neg_cancel _)

private lemma tInf8_acyclic (D : SuccNuRel3Data R withPin) (G : SuccGammaData R withPin D) (isV : Bool) :
    IsAcyclic (tInf8 R D isV) := by
  let T8 := tInf8 R D isV
  let p : Fin 8 → Bool := fun i ↦ decide (6 ≤ i.1)
  have hp : ∀ j i : Fin 8, p i = true → ¬ p j = true → T8.δ j i = 0 := by
    rintro ⟨j, hj'⟩ ⟨i, hi'⟩ hi hj
    dsimp only [p] at hi hj; rw [decide_eq_true_eq] at hi hj
    interval_cases i <;> interval_cases j <;> rfl
  refine isAcyclic_of_split T8 (fun i ↦ p i = true) hp ?_ ?_
  · let eT : { i : Fin 8 // p i = true } ≃ Fin 2 :=
      { toFun := fun ⟨i, _⟩ ↦ if i.1 = 6 then 0 else 1
        invFun := fun k ↦ if k.1 = 0 then ⟨6, rfl⟩ else ⟨7, rfl⟩
        left_inv := fun ⟨⟨i, hi'⟩, hi⟩ ↦ by
          dsimp only [p] at hi; rw [decide_eq_true_eq] at hi; interval_cases i <;> rfl
        right_inv := fun k ↦ by fin_cases k <;> rfl }
    refine isAcyclic_of_congr
      (T₁ := reindex (push (p1LocUHom R withPin)
        (@DrinfeldTest.toTwistCol R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) (p1TestsU R withPin 0))) eT)
      (fun ⟨⟨i, hi'⟩, hi⟩ ↦ by dsimp only [p] at hi; rw [decide_eq_true_eq] at hi; interval_cases i <;> rfl)
      (fun ⟨⟨i, hi'⟩, hi⟩ ↦ by dsimp only [p] at hi; rw [decide_eq_true_eq] at hi; interval_cases i <;> rfl)
      (fun ⟨⟨j, hj'⟩, hj⟩ ⟨⟨i, hi'⟩, hi⟩ ↦ by
        dsimp only [p] at hj hi; rw [decide_eq_true_eq] at hj hi
        interval_cases j <;> interval_cases i
        · exact u_zeroA
        · rfl
        · exact u_zeroA
        · exact u_zeroA)
      (isAcyclic_reindex eT (p1TestU_acyclic R withPin 0))
  · let e6 : { i : Fin 8 // ¬ p i = true } ≃ Fin 6 :=
      { toFun := fun ⟨i, hi⟩ ↦ ⟨i.1, by dsimp only [p] at hi; rw [decide_eq_true_eq] at hi; omega⟩
        invFun := fun k ↦ ⟨⟨k.1, by omega⟩, by dsimp only [p]; rw [decide_eq_true_eq]; omega⟩
        left_inv := fun ⟨⟨i, hi'⟩, hi⟩ ↦ rfl
        right_inv := fun ⟨k, hk⟩ ↦ rfl }
    refine isAcyclic_of_congr
      (T₁ := reindex (tInf6 R D isV) e6)
      (fun ⟨⟨i, hi'⟩, hi⟩ ↦ by dsimp only [p] at hi; rw [decide_eq_true_eq] at hi; interval_cases i <;> rfl)
      (fun ⟨⟨i, hi'⟩, hi⟩ ↦ by dsimp only [p] at hi; rw [decide_eq_true_eq] at hi; interval_cases i <;> rfl)
      (fun ⟨⟨j, hj'⟩, hj⟩ ⟨⟨i, hi'⟩, hi⟩ ↦ by
        dsimp only [p] at hj hi; rw [decide_eq_true_eq] at hj hi
        change (tInf6 R D isV).δ ⟨j, by omega⟩ ⟨i, by omega⟩ =
          if h1 : j < 6 then if h2 : i < 6 then (tInf6 R D isV).δ ⟨j, h1⟩ ⟨i, h2⟩ else 0 else _
        simp only [show j < 6 by omega, show i < 6 by omega, ↓reduceDIte])
      (isAcyclic_reindex e6 (tInf6_acyclic R D G isV))

private lemma val_sToUMat_sSingle_mul_left (M : TwistEnd.Mat (p1SuccDataU R withPin))
    (b c : SuccIdx) {d : ℤ} {x : pathAlgebra R (P1V withPin)}
    (hx : HasSpec R (P1V.of withPin b.base) (P1V.of withPin c.base) d x) (j i : SuccIdx) :
    TwistEnd.val (p1SuccDataU R withPin) (M * sToUMat R withPin (sSingle R b c x)) j i =
      if i = c then TwistEnd.val _ M j b * p1U R x else 0 := by
  change ∑ l : SuccIdx, TwistEnd.val _ M j l * p1U R (sVal R (sSingle R b c x) l i) = _
  rw [Finset.sum_eq_single b (fun l _ hl ↦ by
    rw [val_sSingle_spec R hx, ite_eq_right (fun ⟨h, _⟩ ↦ hl h), u_zero, mul_zero]) (by simp),
    val_sSingle_spec R hx]
  by_cases hic : i = c
  · subst hic; simp
  · simp [hic, u_zero]

private lemma val_sSingle_e_q1y_mul (a : SuccIdx) {d : ℤ} {x : pathAlgebra R (P1V withPin)}
    (hx : HasSpec R 4 7 d x) (j i : SuccIdx) :
    sVal R (sSingle R a .e (eP1 R 4) * sSingle R .e .q1y x) j i =
      if j = a ∧ i = .q1y then eP1 R a.base * x else 0 := by
  rw [sSingle_mul, ite_eq_left rfl, val_sSingle, eP1_idem,
    show eP1 R (4 : Fin 8) * x = x from hx.left, mul_assoc,
    show x * eP1 R SuccIdx.q1y.base = x from hx.right]

set_option maxHeartbeats 1600000 in
/-- Acyclicity of `induceTestSub` for `p1TestUInf` (`isV = false`) and `p1TestVInf` (`isV = true`)
on `p1SuccBaseHom R withPin F` when `F = mkSuccNuFull R withPin D G`. -/
private theorem succTestInf_acyclic (D : SuccNuRel3Data R withPin) (G : SuccGammaData R withPin D)
    (isV : Bool) :
    IsAcyclic (p1InduceSub R withPin (p1SuccBaseHom R withPin (mkSuccNuFull R withPin D G))
      (p1SuccBaseHom_vertexMap R withPin (mkSuccNuFull R withPin D G)) (infTest R isV)) := by
  let F := mkSuccNuFull R withPin D G
  let φ := p1SuccBaseHom R withPin F
  let hv := p1SuccBaseHom_vertexMap R withPin F
  let hφ := p1SuccBaseHom_basicAgree R withPin F
  let toM : pathAlgebra R (P1V withPin) → TwistEnd.Mat (p1SuccDataU R withPin) :=
    fun x ↦ φ.toAlgebraHom x
  have hmul : ∀ a b, toM (a * b) = toM a * toM b := fun a b ↦ φ.toAlgebraHom.map_mul a b
  have hadd : ∀ a b, toM (a + b) = toM a + toM b := fun a b ↦ φ.toAlgebraHom.map_add a b
  have hsub : ∀ a b, toM (a - b) = toM a - toM b := fun a b ↦ φ.toAlgebraHom.map_sub a b
  have hmul3 : ∀ a b c, toM (a * b * c) = toM a * toM b * toM c :=
    fun a b c ↦ (hmul (a * b) c).trans (congrArg (· * _) (hmul a b))
  have hsm : ∀ a b : SMat (withPin := withPin) R,
      sToUMat R withPin a * sToUMat R withPin b = sToUMat R withPin (a * b) :=
    fun a b ↦ (map_mul (sToUMat R withPin) a b).symm
  have htM : toM (at_ R) = sToUMat R withPin (succT R) := hφ.t
  have hq0M : toM (aq0 R 2) = sToUMat R withPin (succQ0 R 2) := hφ.q0 2
  have hq1M : toM (aq1 R 2) = sToUMat R withPin (succQ1 R 2) := hφ.q1 2
  have hyQM : toM (yQ R) = sToUMat R withPin (succYQ R) := hφ.yQ
  have hb2M : toM (ab R 2) = sToUMat R withPin (succB R 2) := hφ.b 2
  have hc3M : toM (ac R 3) = sToUMat R withPin (succC R 3) := hφ.c 3
  have hcR4M : toM (acR R 4) = 0 := hφ.cR 4
  have hnu2 : toM (av R 2) = D.nu 2 := p1SuccBaseHom_pA R withPin F (.abv 2 2) rfl
  have hnuR3 : toM (avR R 3) = D.nuR 3 := p1SuccBaseHom_pA R withPin F (.abvR 2 3) rfl
  have hV3 : toM (aV R 3) = sToUMat R withPin (succV R 3) :=
    p1SuccBaseHom_pA R withPin F (.vz 0 3) rfl
  have hα_img : toM (αInf R) = sToUMat R withPin (sSingle R .e .q1y (αInf R)) :=
    (hmul3 (at_ R) (aq0 R 2) (yQ R)).trans <| by
      rw [htM, hq0M, hyQM, hsm, hsm]
      congr 1; unfold succT succQ0 succYQ αInf
      rw [sSingle_mul_spec R (a := .e) (b := .h) (c0_t R).spec, ite_eq_left rfl,
        sSingle_mul_spec R (a := .e) (b := .q0) ((c0_t R).mul ((c0_aq0 R 2).mul (c0_yQ R))).spec,
        ite_eq_left rfl,
        mul_eP1_right R ((c0_t R).mul ((c0_aq0 R 2).mul (c0_yQ R))).spec 7, ← mul_assoc]
  have hβ_img : toM (βInf R) = sToUMat R withPin (sSingle R .e .q1y (βInf R)) :=
    (hmul3 (at_ R) (aV R 3) (yQ R)).trans <| by
      rw [htM, hV3, hyQM, hsm, hsm]
      congr 1; unfold succT succV succYQ βInf
      rw [sSingle_mul_spec R (a := .e) (b := .h) (c0_t R).spec, ite_eq_left rfl,
        sSingle_mul_spec R (a := .e) (b := .q0) ((c0_t R).mul ((c0_aV R 3).mul (c0_yQ R))).spec,
        ite_eq_left rfl,
        mul_eP1_right R ((c0_t R).mul ((c0_aV R 3).mul (c0_yQ R))).spec 7, ← mul_assoc]
  have hγ_img : toM (at_ R * aq1 R 2 * yQ R) =
      sToUMat R withPin (sSingle R .e .q1y (at_ R * aq1 R 2 * xQ R)) :=
    (hmul3 (at_ R) (aq1 R 2) (yQ R)).trans <| by
      rw [htM, hq1M, hyQM, hsm, hsm]
      congr 1; unfold succT succQ1 succYQ
      rw [sSingle_mul_spec R (a := .e) (b := .h) (c0_t R).spec, ite_eq_left rfl,
        sSingle_mul_spec R (a := .e) (b := .q0) ((c0_t R).mul ((c0_aq1 R 2).mul (c0_xQ R))).spec,
        ite_eq_left rfl,
        mul_eP1_right R ((c0_t R).mul ((c0_aq1 R 2).mul (c0_xQ R))).spec 7, ← mul_assoc]
  have hb2t : toM (ab R 2 * at_ R) = sToUMat R withPin (sSingle R (.r1b 2) .h (at_ R)) :=
    (hmul (ab R 2) (at_ R)).trans <| by
      rw [hb2M, htM, hsm]; congr 1; unfold succB succT
      rw [sSingle_mul, ite_eq_left rfl, show (SuccIdx.e).base = 4 from rfl, eP1_idem,
        eP1_mul_left R (c0_t R).spec 4]
  have hb2t_val : ∀ j i : SuccIdx,
      TwistEnd.val (p1SuccDataU R withPin) (φ.toAlgebraHom (ab R 2 * at_ R)) j i =
        if j = .r1b 2 ∧ i = .h then p1U R (at_ R) else 0 := fun j i ↦ by
    change TwistEnd.val (p1SuccDataU R withPin) (toM (ab R 2 * at_ R)) j i = _
    rw [hb2t]; change p1U R (sVal R (sSingle R (.r1b 2) .h (at_ R)) j i) = _
    rw [val_sSingle_spec R (a := .r1b 2) (b := .h) (c0_t R).spec]
    split_ifs <;> first | rfl | exact u_zero
  have hbR3M : toM (abR R 3) = 0 := hφ.bR 3
  have hbR3t : toM (abR R 3 * at_ R) = 0 := by rw [hmul, hbR3M, zero_mul]
  have huF_val : ∀ j i : SuccIdx,
      TwistEnd.val (p1SuccDataU R withPin) (φ.toAlgebraHom (uInfF R)) j i =
        if i = .q1y then
          TwistEnd.val _ (D.nu 2) j .e * p1U R (αInf R) +
            (if j = .r1c 3 then p1U R (αInf R) - p1U R (βInf R) else 0)
        else 0 := by
    intro j i
    change TwistEnd.val (p1SuccDataU R withPin) (toM (uInfF R)) j i = _
    have h1 : toM (uInfF R) =
        sToUMat R withPin (sSingle R (.r1c 3) .e (eP1 R 4) * sSingle R .e .q1y (αInf R)) +
        D.nu 2 * sToUMat R withPin (sSingle R .e .q1y (αInf R)) -
        sToUMat R withPin (sSingle R (.r1c 3) .e (eP1 R 4) * sSingle R .e .q1y (βInf R)) := by
      have ha : uInfF (withPin := withPin) R = (ac R 3 + av R 2) * αInf R - ac R 3 * βInf R := by
        unfold uInfF αInf βInf; simp only [mul_assoc]
      have hL : toM ((ac R 3 + av R 2) * αInf R) =
          sToUMat R withPin (sSingle R (.r1c 3) .e (eP1 R 4) * sSingle R .e .q1y (αInf R)) +
          D.nu 2 * sToUMat R withPin (sSingle R .e .q1y (αInf R)) := by
        rw [hmul, hadd, hc3M, hnu2, hα_img, add_mul, hsm]; rfl
      have hR : toM (ac R 3 * βInf R) =
          sToUMat R withPin (sSingle R (.r1c 3) .e (eP1 R 4) * sSingle R .e .q1y (βInf R)) := by
        rw [hmul, hc3M, hβ_img, hsm]; rfl
      exact (congrArg toM ha).trans ((hsub _ _).trans (congrArg₂ (· - ·) hL hR))
    rw [h1, val_u_sub, TwistEnd.val_add]
    change p1U R (sVal R (sSingle R (.r1c 3) .e (eP1 R 4) * sSingle R .e .q1y (αInf R)) j i) +
      TwistEnd.val _ (D.nu 2 * sToUMat R withPin (sSingle R .e .q1y (αInf R))) j i -
      p1U R (sVal R (sSingle R (.r1c 3) .e (eP1 R 4) * sSingle R .e .q1y (βInf R)) j i) = _
    rw [val_sSingle_e_q1y_mul R (.r1c 3) (c0_αInf R).spec,
      val_sSingle_e_q1y_mul R (.r1c 3) (c0_βInf R).spec,
      val_sToUMat_sSingle_mul_left R (D.nu 2) .e .q1y (c0_αInf R).spec]
    by_cases hic : i = .q1y <;> by_cases hjc : j = .r1c 3
    · subst hic hjc
      simp only [and_self, ↓reduceIte, SuccIdx.base,
        show eP1 R (4 : Fin 8) * αInf R = αInf R from eP1_mul_left R (c0_αInf R).spec 4,
        show eP1 R (4 : Fin 8) * βInf R = βInf R from eP1_mul_left R (c0_βInf R).spec 4]
      abel
    · subst hic; simp [hjc, u_zero]
    · subst hjc; simp [hic, u_zero]
    · simp [hic, hjc, u_zero]
  have huH_val : ∀ j i : SuccIdx,
      TwistEnd.val (p1SuccDataU R withPin) (φ.toAlgebraHom (uInfH R)) j i =
        if i = .q1y then TwistEnd.val _ (D.nuR 3) j .e * p1U R (αInf R) else 0 := by
    intro j i
    change TwistEnd.val (p1SuccDataU R withPin) (toM (uInfH R)) j i = _
    have h1 : toM (uInfH R) = D.nuR 3 * sToUMat R withPin (sSingle R .e .q1y (αInf R)) := by
      have ha : uInfH (withPin := withPin) R = (acR R 4 + avR R 3) * αInf R - acR R 4 * βInf R := by
        unfold uInfH αInf βInf; simp only [mul_assoc]
      have hL : toM ((acR R 4 + avR R 3) * αInf R) =
          D.nuR 3 * sToUMat R withPin (sSingle R .e .q1y (αInf R)) := by
        rw [hmul, hadd, hcR4M, hnuR3, zero_add, hα_img]
      have hR : toM (acR R 4 * βInf R) = 0 := by rw [hmul, hcR4M, zero_mul]
      exact (congrArg toM ha).trans ((hsub _ _).trans ((congrArg₂ (· - ·) hL hR).trans (sub_zero _)))
    rw [h1, val_sToUMat_sSingle_mul_left R (D.nuR 3) .e .q1y (c0_αInf R).spec]
  have hvF_val : ∀ j i : SuccIdx,
      TwistEnd.val (p1SuccDataU R withPin) (φ.toAlgebraHom (uInfF R + ac R 3 * at_ R * aq1 R 2 * yQ R)) j i =
        if i = .q1y then
          TwistEnd.val _ (D.nu 2) j .e * p1U R (αInf R) +
            (if j = .r1c 3 then p1U R (αInf R) - p1U R (βInf R) + p1U R (at_ R * aq1 R 2 * xQ R) else 0)
        else 0 := by
    intro j i
    change TwistEnd.val (p1SuccDataU R withPin) (toM (uInfF R + ac R 3 * at_ R * aq1 R 2 * yQ R)) j i = _
    have hex : toM (ac R 3 * at_ R * aq1 R 2 * yQ R) =
        sToUMat R withPin (sSingle R (.r1c 3) .e (eP1 R 4) * sSingle R .e .q1y (at_ R * aq1 R 2 * xQ R)) := by
      have ha : ac (withPin := withPin) R 3 * at_ R * aq1 R 2 * yQ R =
          ac R 3 * (at_ R * aq1 R 2 * yQ R) := by simp only [mul_assoc]
      exact (congrArg toM ha).trans (by rw [hmul, hc3M, hγ_img, hsm]; rfl)
    rw [hadd, TwistEnd.val_add, hex]
    have hu := huF_val j i
    change TwistEnd.val (p1SuccDataU R withPin) (toM (uInfF R)) j i = _ at hu
    rw [hu]
    change _ + p1U R (sVal R (sSingle R (.r1c 3) .e (eP1 R 4) * sSingle R .e .q1y (at_ R * aq1 R 2 * xQ R)) j i) = _
    rw [val_sSingle_e_q1y_mul R (.r1c 3) (((c0_t R).mul (c0_aq1 R 2)).mul (c0_xQ R)).spec]
    by_cases hic : i = .q1y <;> by_cases hjc : j = .r1c 3
    · subst hic hjc
      simp only [and_self, ↓reduceIte, SuccIdx.base,
        show eP1 R (4 : Fin 8) * (at_ R * aq1 R 2 * xQ R) = at_ R * aq1 R 2 * xQ R from
          eP1_mul_left R (((c0_t R).mul (c0_aq1 R 2)).mul (c0_xQ R)).spec 4]
      abel
    · subst hic; simp [hjc, u_zero]
    · subst hjc; simp [hic, u_zero]
    · simp [hic, hjc, u_zero]
  have hvH_val : ∀ j i : SuccIdx,
      TwistEnd.val (p1SuccDataU R withPin) (φ.toAlgebraHom (uInfH R + acR R 4 * at_ R * aq1 R 2 * yQ R)) j i =
        if i = .q1y then TwistEnd.val _ (D.nuR 3) j .e * p1U R (αInf R) else 0 := by
    intro j i
    change TwistEnd.val (p1SuccDataU R withPin) (toM (uInfH R + acR R 4 * at_ R * aq1 R 2 * yQ R)) j i = _
    have hex : toM (acR R 4 * at_ R * aq1 R 2 * yQ R) = 0 := by
      have ha : acR (withPin := withPin) R 4 * at_ R * aq1 R 2 * yQ R =
          acR R 4 * (at_ R * aq1 R 2 * yQ R) := by simp only [mul_assoc]
      exact (congrArg toM ha).trans (by rw [hmul, hcR4M, zero_mul])
    rw [hadd, hex, add_zero]
    exact huH_val j i
  have hphi_zero : ∀ j i, TwistEnd.val (p1SuccDataU R withPin) (φ.toAlgebraHom (0 : (p1Alg R withPin).A)) j i = 0 :=
    fun j i ↦ by rw [map_zero φ.toAlgebraHom]; rfl
  have hXR_val : ∀ j i : SuccIdx,
      TwistEnd.val (p1SuccDataU R withPin) (φ.toAlgebraHom (xR R)) j i =
        match j, i with
        | .r0a k, .r1a l => if k.1 = l.1 then p1U R (eP1 R 4) else 0
        | .r0b k, .r1b l => if k.1 = l.1 then p1U R (eP1 R 4) else 0
        | .r0c k, .r1c l => if k.1 = l.1 then p1U R (eP1 R 4) else 0
        | .r0q, .r1q => p1U R (xQ R)
        | .r0a k, .r1q => p1U R (at_ R * aq0R R k)
        | .r0c k, .r1q => -p1U R (at_ R * aVR R k)
        | _, _ => 0 := by
    intro j i; rw [hφ.xR]; change p1U R (sVal R (succXR R) j i) = _
    have hs : ∀ (a b : SuccIdx) {d : ℤ} {x : pathAlgebra R (P1V withPin)}
        (hx : HasSpec R (P1V.of withPin a.base) (P1V.of withPin b.base) d x),
        p1U R (sVal R (sSingle R a b x) j i) = if j = a ∧ i = b then p1U R x else 0 :=
      fun a b _ _ hx ↦ by rw [val_sSingle_spec R hx]; split_ifs <;> first | rfl | exact u_zero
    unfold succXR
    simp only [Fin.sum_univ_two, Fin.sum_univ_three, Fin.isValue, Fin.reduceCastSucc, sVal_add, u_add]
    rw [hs (.r0a 0) (.r1a 0) (hs_eP1 R 4), hs (.r0a 1) (.r1a 1) (hs_eP1 R 4),
      hs (.r0b 0) (.r1b 0) (hs_eP1 R 4), hs (.r0b 1) (.r1b 1) (hs_eP1 R 4),
      hs (.r0c 0) (.r1c 0) (hs_eP1 R 4), hs (.r0c 1) (.r1c 1) (hs_eP1 R 4),
      hs (.r0c 2) (.r1c 2) (hs_eP1 R 4), hs .r0q .r1q (c0_xQ R).spec,
      hs (.r0a 0) .r1q ((c0_t R).spec.mul (HasSpec.ofLabel R (.qR 0 0) rfl)),
      hs (.r0a 1) .r1q ((c0_t R).spec.mul (HasSpec.ofLabel R (.qR 0 1) rfl)),
      hs (.r0c 0) .r1q ((c0_t R).spec.mul (HasSpec.ofLabel R (.vzR 0 0) rfl)).neg,
      hs (.r0c 1) .r1q ((c0_t R).spec.mul (HasSpec.ofLabel R (.vzR 0 1) rfl)).neg,
      hs (.r0c 2) .r1q ((c0_t R).spec.mul (HasSpec.ofLabel R (.vzR 0 2) rfl)).neg]
    cases j <;> cases i <;> simp [u_neg]
    all_goals first
      | (rename_i k l; fin_cases k <;> fin_cases l <;> simp)
      | (rename_i k; fin_cases k <;> simp)
  have hXQ_val : ∀ j i : SuccIdx,
      TwistEnd.val (p1SuccDataU R withPin) (φ.toAlgebraHom (xQ R)) j i =
        if j = .q0 ∧ i = .q1x then p1U R (eP1 R 7) else 0 := fun j i ↦ by
    rw [hφ.xQ]; change p1U R (sVal R (succXQ R) j i) = _; unfold succXQ
    rw [val_sSingle_spec R (a := .q0) (b := .q1x) (hs_eP1 R 7)]; split_ifs <;> first | rfl | exact u_zero
  let e := infIdxEquiv (withPin := withPin) R isV
  refine isAcyclic_of_reindex e ?_
  let T := reindex (p1InduceSub R withPin φ hv (infTest R isV)) e
  let e5 : Fin 5 ≃ Fin (@DrinfeldTest.size R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) (infTest R isV)) :=
    finCongr (infTest_size R isV).symm
  have hT_eq : ∀ (x y : Fin 8 ⊕ (Fin 8 ⊕ Fin 8)),
      T.δ x y =
        (if (e x).1.1 = (e y).1.1 then
          (((@DrinfeldTest.deg R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) (infTest R isV) (e x).1.1).negOnePow : ℤ)) •
            p1U R (p1SuccDelta R withPin (e x).1.2 (e y).1.2)
        else 0) +
        TwistEnd.val (p1SuccDataU R withPin)
          (φ.toAlgebraHom (@DrinfeldTest.δ R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) (infTest R isV) (e x).1.1 (e y).1.1))
          (e x).1.2 (e y).1.2 := fun _ _ ↦ rfl
  have htest_δ : ∀ (a b : Fin 5) (j i : SuccIdx),
      TwistEnd.val (p1SuccDataU R withPin)
        (φ.toAlgebraHom (@DrinfeldTest.δ R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) (infTest R isV) (e5 a) (e5 b))) j i =
        match a.1, b.1 with
        | 0, 1 => TwistEnd.val _ (φ.toAlgebraHom (xR R)) j i
        | 1, 2 => TwistEnd.val _ (φ.toAlgebraHom (ab R 2 * at_ R)) j i
        | 0, 2 => 0
        | 1, 4 => if i = .q1y then TwistEnd.val _ (D.nu 2) j .e * p1U R (αInf R) +
            (if j = .r1c 3 then p1U R (αInf R) - p1U R (βInf R) +
              (if isV then p1U R (at_ R * aq1 R 2 * xQ R) else 0) else 0) else 0
        | 0, 4 => if i = .q1y then TwistEnd.val _ (D.nuR 3) j .e * p1U R (αInf R) else 0
        | 3, 4 => TwistEnd.val _ (φ.toAlgebraHom (xQ R)) j i
        | _, _ => 0 := by
    intro a b j i
    cases isV <;> (
      fin_cases a <;> fin_cases b <;>
        first
          | exact hphi_zero j i
          | rfl
          | (change TwistEnd.val _ (toM (abR R 3 * at_ R)) j i = 0; rw [hbR3t]; rfl)
          | (change TwistEnd.val _ (φ.toAlgebraHom (uInfF R)) j i = _; rw [huF_val j i]; simp)
          | (change TwistEnd.val _ (φ.toAlgebraHom (uInfH R)) j i = _; exact huH_val j i)
          | (change TwistEnd.val _ (φ.toAlgebraHom (uInfF R + ac R 3 * at_ R * aq1 R 2 * yQ R)) j i = _; rw [hvF_val j i]; simp)
          | (change TwistEnd.val _ (φ.toAlgebraHom (uInfH R + acR R 4 * at_ R * aq1 R 2 * yQ R)) j i = _; exact hvH_val j i))
  have hT_z : ∀ (a b : Fin 5) (j i : SuccIdx) (x y : Fin 8 ⊕ (Fin 8 ⊕ Fin 8)),
      (e x).1 = (e5 a, j) → (e y).1 = (e5 b, i) →
      T.δ x y =
        (if a = b then ((![1, 0, -1, 0, -1] : Fin 5 → ℤ) a).negOnePow • p1U R (p1SuccDelta R withPin j i) else 0) +
        (match a.1, b.1 with
          | 0, 1 => TwistEnd.val _ (φ.toAlgebraHom (xR R)) j i
          | 1, 2 => TwistEnd.val _ (φ.toAlgebraHom (ab R 2 * at_ R)) j i
          | 1, 4 => if i = .q1y then TwistEnd.val _ (D.nu 2) j .e * p1U R (αInf R) +
              (if j = .r1c 3 then p1U R (αInf R) - p1U R (βInf R) +
                (if isV then p1U R (at_ R * aq1 R 2 * xQ R) else 0) else 0) else 0
          | 0, 4 => if i = .q1y then TwistEnd.val _ (D.nuR 3) j .e * p1U R (αInf R) else 0
          | 3, 4 => TwistEnd.val _ (φ.toAlgebraHom (xQ R)) j i
          | _, _ => 0) := by
    intro a b j i x y hx hy
    rw [hT_eq, hx, hy]; dsimp only
    rw [htest_δ a b j i]
    have hdeg : ∀ k : Fin 5,
        @DrinfeldTest.deg R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) (infTest R isV) (e5 k) =
          (![1, 0, -1, 0, -1] : Fin 5 → ℤ) k := fun k ↦ by cases isV <;> fin_cases k <;> rfl
    rw [hdeg a]
    refine congrArg₂ (· + ·) ?_ (by fin_cases a <;> fin_cases b <;> rfl)
    by_cases hab : a = b
    · subst hab; simp only [↓reduceIte]; exact (Units.smul_def _ _).symm
    · have hne : e5 a ≠ e5 b := fun h ↦ hab (e5.injective h)
      simp only [hab, hne, ↓reduceIte]
  refine isAcyclic_of_diagGauss T (tInf8 R D isV) (fun _ ↦ 1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (tInf8_acyclic R D G isV)
  · intro j; cases isV <;> fin_cases j <;> rfl
  · intro j; cases isV <;> fin_cases j <;> rfl
  · intro c; cases isV <;> fin_cases c <;> rfl
  · intro c; cases isV <;> fin_cases c <;> rfl
  · intro c₁ c₂
    rw [hT_z (infPairL c₁).1 (infPairL c₂).1 (infPairL c₁).2 (infPairL c₂).2 _ _ rfl rfl]
    fin_cases c₁ <;> fin_cases c₂ <;> simp [infPairL, p1SuccDelta, u_zero]
  · intro c₁ c₂
    rw [hT_z (infPairL c₁).1 (infPairR c₂).1 (infPairL c₁).2 (infPairR c₂).2 _ _ rfl rfl]
    rcases c₁ with ⟨c₁, hc₁⟩; rcases c₂ with ⟨c₂, hc₂⟩
    interval_cases c₁ <;> interval_cases c₂ <;>
      (simp [infPairL, infPairR, hXR_val, hXQ_val]; try (cases isV <;> rfl))
  · intro j i
    have hschur : ∀ c : Fin 8,
        ((1 : ℤˣ) : ℤ) • (T.δ (.inl j) (.inr (.inr c)) * T.δ (.inr (.inl c)) (.inl i)) = 0 := by
      rintro ⟨c, hc⟩
      have hl0 : ∀ (s : SuccIdx) (c : Fin 8), (e (.inr (.inr c))).1 = (e5 1, s) →
          s ≠ .r1q → s.vert = 3 → T.δ (.inl j) (.inr (.inr c)) = 0 := fun s c hc hq hv3 ↦ by
        rw [hT_z (infKeep j).1 1 (infKeep j).2 s _ _ rfl hc]
        cases s with
        | r1a k | r1b k | r1c k => fin_cases j <;> simp [infKeep, hXR_val, p1SuccDelta, u_zero]
        | r1q => exact absurd rfl hq
        | _ => simp [SuccIdx.vert] at hv3
      interval_cases c
      · rw [hl0 (.r1a 0) ⟨0, hc⟩ rfl (by decide) rfl, zero_mul, smul_zero]
      · rw [hl0 (.r1a 1) ⟨1, hc⟩ rfl (by decide) rfl, zero_mul, smul_zero]
      · rw [hl0 (.r1b 0) ⟨2, hc⟩ rfl (by decide) rfl, zero_mul, smul_zero]
      · rw [hl0 (.r1b 1) ⟨3, hc⟩ rfl (by decide) rfl, zero_mul, smul_zero]
      · rw [hl0 (.r1c 0) ⟨4, hc⟩ rfl (by decide) rfl, zero_mul, smul_zero]
      · rw [hl0 (.r1c 1) ⟨5, hc⟩ rfl (by decide) rfl, zero_mul, smul_zero]
      · rw [hl0 (.r1c 2) ⟨6, hc⟩ rfl (by decide) rfl, zero_mul, smul_zero]
      · have hr0 : T.δ (.inr (.inl ⟨7, hc⟩)) (.inl i) = 0 := by
          rw [hT_z 3 (infKeep i).1 .q0 (infKeep i).2 _ _ rfl rfl]
          fin_cases i <;> simp [infKeep, hXQ_val]
        rw [hr0, mul_zero, smul_zero]
    rw [Finset.sum_eq_zero (fun c _ ↦ hschur c), sub_zero,
      hT_z (infKeep j).1 (infKeep i).1 (infKeep j).2 (infKeep i).2 _ _ rfl rfl]
    fin_cases j <;> fin_cases i <;>
      simp [tInf8, tInf6, mkUCol, infKeep, p1SuccDelta, hXR_val, hb2t_val, u_zero, u_neg,
        sub_eq_add_neg, add_assoc]

theorem succTestUInf_acyclic (D : SuccNuRel3Data R withPin) (G : SuccGammaData R withPin D) :
    IsAcyclic (p1InduceSub R withPin (p1SuccBaseHom R withPin (mkSuccNuFull R withPin D G))
      (p1SuccBaseHom_vertexMap R withPin (mkSuccNuFull R withPin D G)) (p1TestUInf R withPin)) :=
  succTestInf_acyclic R D G false

theorem succTestVInf_acyclic (D : SuccNuRel3Data R withPin) (G : SuccGammaData R withPin D) :
    IsAcyclic (p1InduceSub R withPin (p1SuccBaseHom R withPin (mkSuccNuFull R withPin D G))
      (p1SuccBaseHom_vertexMap R withPin (mkSuccNuFull R withPin D G)) (p1TestVInf R withPin)) :=
  succTestInf_acyclic R D G true

end InducedInf

end IntegralARC.ProjectiveLine
