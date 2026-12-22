/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.PSTable
public import IntegralARC.ProjectiveLine.NuInf

/-! # The tests used over the union

Contractions of the tests over `p1LocU R true` and `p1LocV R true`, read in the letters of the union. -/

@[expose] public noncomputable section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift IntegralARC.Kernel IntegralARC.Kernel.TwistCol
  IntegralARC.Kernel.LetterSys IntegralARC.Tables IntegralARC.WordPoly

/-- The data of a test from its three tables. -/
def mkTest (q : ℕ) (deg : ℕ → ℤ) (v : ℕ → ℕ) (L : ℕ → Poly) : TestData := ⟨q, deg, v, fun j i ↦ L (j * q + i)⟩

/-- The letters of the labels in the table `V`. -/
def labV (a : ℕ) : ℕ := if a < 8 then evL a else PS.pos (a - 8)

/-- The tests over the union: three over `p1LocU R true`, six over `p1LocV R true`. -/
noncomputable def psT : ℕ → TestData
  | 0 => (mkTest 2 T0.deg T0.v T0.L).ren id
  | 1 => (mkTest 3 T1.deg T1.v T1.L).ren id
  | 2 => (mkTest 3 T2.deg T2.v T2.L).ren id
  | 3 => ((mkTest 3 T2.deg T2.v T2.L).ren labV).ren (255 + ·)
  | 4 => ((mkTest 3 T3.deg T3.v T3.L).ren labV).ren (255 + ·)
  | 5 => ((mkTest 3 T4.deg T4.v T4.L).ren labV).ren (255 + ·)
  | 6 => ((mkTest 12 T7.deg T7.v T7.L).ren labV).ren (255 + ·)
  | 7 => ((mkTest 17 T8.deg T8.v T8.L).ren labV).ren (255 + ·)
  | _ => ((mkTest 5 T10.deg T10.v T10.L).ren labV).ren (255 + ·)

variable {R : Type} [CommRing R] (Q : PredStrict R)

/-- The contraction of the `k`-th test by the Drinfeld generators of `p1LocU`. -/
abbrev uContr (k : Fin 10) :=
  @DrinSolution.contr R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10)
    (p1TestsU R true) (p1LocU R true) (p1LocUHom R true)
    (@drinSelf R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)) k

lemma rhoV_labV : ∀ a < 128, rhoV Q (labV a) = L.rho R true (vAlg R) (p1LocVHom R true) a := by
  intro a ha
  interval_cases a <;> rfl

lemma rhoU_lab : ∀ a < 128, rhoU R a = L.rho R true (uAlg R) (p1LocUHom R true) a := by
  intro a ha
  rw [rhoU_lt R (by omega)]
  interval_cases a
  iterate 8 exact forgetU_e R _
  all_goals exact forgetU_lab R _ rfl

lemma contrL {B : DifferentialGradedAlgebra.{0, 0} R} (f : (p1Alg R true).Hom B) {t : TestData}
    (C : TwistCol.Contr B (Fin t.q)) (h1 : ∀ i, C.deg i = t.deg i) (h2 : ∀ i, C.f i = L.rho R true B f (t.f i))
    (h3 : ∀ j i, C.δ j i = eval (L.rho R true B f) (t.δ j i)) : t.Contr (B := B) (L.rho R true B f) := ⟨C, h1, h2, h3⟩

lemma psContr_A {t : TestData} (h : t.Contr (B := uAlg R) (L.rho R true (uAlg R) (p1LocUHom R true))) (h1 : t.ok 128 = true)
    (h2 : (t.ren id).ok 255 = true) (h3 : UData.testB (t.ren id) = true) : (t.ren id).Contr (psRho Q) :=
  UData.contrA (h.ren (rhoU_lab (R := R)) h1) h2 h3

lemma psContr_C {t : TestData} (h : t.Contr (B := vAlg R) (L.rho R true (vAlg R) (p1LocVHom R true))) (h1 : t.ok 128 = true)
    (h2 : (t.ren labV).ok 1393 = true) (h3 : UData.testB (t.ren labV) = true) :
    ((t.ren labV).ren (255 + ·)).Contr (psRho Q) :=
  UData.contrC (u := PS.u) (h.ren (rhoV_labV Q) h1) h2 h3

theorem psContr : ∀ t < 9, (psT t).Contr (psRho Q) ∧ (psT t).ok 1677 = true := by
  intro t ht
  interval_cases t
  · exact ⟨psContr_A Q (contrL (t := mkTest 2 T0.deg T0.v T0.L) _ (uContr (R := R) 0)
      (T0.deg_eq R true _ (p1LocUHom R true)) (T0.v_eq R true _ (p1LocUHom R true)) (T0.L_eq R true _ (p1LocUHom R true)))
      (by decide +kernel) (by decide +kernel) (by decide +kernel), by decide +kernel⟩
  · exact ⟨psContr_A Q (contrL (t := mkTest 3 T1.deg T1.v T1.L) _ (uContr (R := R) 1)
      (T1.deg_eq R true _ (p1LocUHom R true)) (T1.v_eq R true _ (p1LocUHom R true)) (T1.L_eq R true _ (p1LocUHom R true)))
      (by decide +kernel) (by decide +kernel) (by decide +kernel), by decide +kernel⟩
  · exact ⟨psContr_A Q (contrL (t := mkTest 3 T2.deg T2.v T2.L) _ (uContr (R := R) 2)
      (T2.deg_eq R true _ (p1LocUHom R true)) (T2.v_eq R true _ (p1LocUHom R true)) (T2.L_eq R true _ (p1LocUHom R true)))
      (by decide +kernel) (by decide +kernel) (by decide +kernel), by decide +kernel⟩
  · exact ⟨psContr_C Q (contrL (t := mkTest 3 T2.deg T2.v T2.L) _ (vContr R true (.inl 2))
      (T2.deg_eq R true _ (p1LocVHom R true)) (T2.v_eq R true _ (p1LocVHom R true)) (T2.L_eq R true _ (p1LocVHom R true)))
      (by decide +kernel) (by decide +kernel) (by decide +kernel), by decide +kernel⟩
  · exact ⟨psContr_C Q (contrL (t := mkTest 3 T3.deg T3.v T3.L) _ (vContr R true (.inl 3))
      (T3.deg_eq R true _ (p1LocVHom R true)) (T3.v_eq R true _ (p1LocVHom R true)) (T3.L_eq R true _ (p1LocVHom R true)))
      (by decide +kernel) (by decide +kernel) (by decide +kernel), by decide +kernel⟩
  · exact ⟨psContr_C Q (contrL (t := mkTest 3 T4.deg T4.v T4.L) _ (vContr R true (.inl 4))
      (T4.deg_eq R true _ (p1LocVHom R true)) (T4.v_eq R true _ (p1LocVHom R true)) (T4.L_eq R true _ (p1LocVHom R true)))
      (by decide +kernel) (by decide +kernel) (by decide +kernel), by decide +kernel⟩
  · exact ⟨psContr_C Q (contrL (t := mkTest 12 T7.deg T7.v T7.L) _ (vContr R true (.inl 7))
      (T7.deg_eq R true _ (p1LocVHom R true)) (T7.v_eq R true _ (p1LocVHom R true)) (T7.L_eq R true _ (p1LocVHom R true)))
      (by decide +kernel) (by decide +kernel) (by decide +kernel), by decide +kernel⟩
  · exact ⟨psContr_C Q (contrL (t := mkTest 17 T8.deg T8.v T8.L) _ (vContr R true (.inl 8))
      (T8.deg_eq R true _ (p1LocVHom R true)) (T8.v_eq R true _ (p1LocVHom R true)) (T8.L_eq R true _ (p1LocVHom R true)))
      (by decide +kernel) (by decide +kernel) (by decide +kernel), by decide +kernel⟩
  · exact ⟨psContr_C Q (contrL (t := mkTest 5 T10.deg T10.v T10.L) _ (vContr R true (.inr 0))
      (T10.deg_eq R true _ (p1LocVHom R true)) (T10.v_eq R true _ (p1LocVHom R true)) (T10.L_eq R true _ (p1LocVHom R true)))
      (by decide +kernel) (by decide +kernel) (by decide +kernel), by decide +kernel⟩

end IntegralARC.ProjectiveLine
