/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Kernel.DrinfeldQuotientEpi
public import IntegralARC.Kernel.TwistSolve

/-! # Contractions from Drinfeld generators

The adjoined generators of a Drinfeld quotient, and the entries of a `DrinSolution`, are
contractions of the tests. -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open DifferentialGraded TauCeti TauCeti.PathAlgebra IntegralARC.Lift
open scoped BigOperators

private lemma contr_eq {G : Type*} [AddCommGroup G] {s : ℤ} (hs : s * s = 1) {a b x y : G}
    (h : y = s • x - s • a - s • b) : a + s • y + b = x := by
  rw [h, smul_sub, smul_sub, smul_smul, smul_smul, smul_smul, hs, one_smul, one_smul, one_smul]; abel

variable {R : Type} [CommRing R] {n : ℕ} [Quiver (Fin n)] {D : QuiverDGData R (n := n)}
  {ι : Type} {T : ι → DrinfeldTest D} {C : DifferentialGradedAlgebra.{0, 0} R} {f : D.algebra.Hom C}

/-- A solution of the tests contracts the image of every test. -/
def DrinSolution.contr (s : DrinSolution T f) (k : ι) : TwistCol.Contr C (Fin (T k).size) where
  deg := (T k).deg
  f a := f.toAlgebraHom (vertexIdempotent R ((T k).v a))
  δ a b := f.toAlgebraHom ((T k).δ a b)
  H := s.H k
  H_mem a b := by
    have h := s.H_mem k a b
    rwa [show (T k).deg b - (T k).deg a - 1 = -1 + (T k).deg b - (T k).deg a by ring] at h
  H_left := s.H_left k
  H_right := s.H_right k
  H_d a b := by
    refine contr_eq (by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]) ?_
    rw [s.H_d k a b]
    split_ifs
    · rfl
    · rw [smul_zero]

variable [Fintype ι] [DecidableEq ι] (T)

/-- The adjoined generators solve the tests for the canonical homomorphism. -/
def drinSelf : DrinSolution T (drinHom T) where
  H k a b := drinGen T k a b
  H_mem k a b := drinGen_mem T k a b
  H_left k a b :=
    (congrArg (· * drinGen T k a b) (drinInclAlg_vertexIdempotent T _)).trans (drinGen_l T k a b)
  H_right k a b :=
    (congrArg (drinGen T k a b * ·) (drinInclAlg_vertexIdempotent T _)).trans (drinGen_r T k a b)
  H_d k a b := by
    refine (drin_d_gen T k a b).trans ?_
    unfold drinGenBoundary drinDelta
    rw [← drinInclAlg_vertexIdempotent]; rfl

end IntegralARC.Kernel
