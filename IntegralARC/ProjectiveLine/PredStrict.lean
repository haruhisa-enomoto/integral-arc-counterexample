/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.PredInfCols
public import IntegralARC.ProjectiveLine.Successor
public import IntegralARC.Tables.V
public import IntegralARC.Meta.TableTac
public meta import IntegralARC.Meta.TableTac

/-! # The choice of the predecessor

The factorization of `ν` at infinity is the image of `nuInfF` in `p1LocV R true`, and `γ` has the
explicit values `predT1`, `predT0` at infinity. -/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift IntegralARC.Kernel IntegralARC.Tables
open scoped BigOperators

section Push

variable (R : Type) [CommRing R]

lemma forget_qV (x : pathAlgebra R (P1V false)) :
    (p1LocForgetV R).toAlgebraHom (qV R false x) = p1V R (p1ForgetAlgHom R x) := p1LocForgetV_apply_incl R x

lemma forget_lab (l : P1Label) (hl : l.isPin = false) :
    (p1LocForgetV R).toAlgebraHom (qV R false (pA R l hl)) = p1V R (pA R l hl) :=
  (forget_qV R _).trans (congrArg (p1V R) (p1ForgetAlgHom_pA R l hl))

lemma forget_spec {j i : Fin 8} {d : ℤ} {x : (p1LocV R false).A} (h : QVSpec R false j i d x) :
    VSpec R j i d ((p1LocForgetV R).toAlgebraHom x) where
  left := (congrArg (· * _) ((forget_qV R _).trans (congrArg (p1V R) (p1ForgetAlgHom_eP1 R j)))).symm.trans
    ((map_mul _ _ _).symm.trans (congrArg _ h.left))
  right := (congrArg (_ * ·) ((forget_qV R _).trans (congrArg (p1V R) (p1ForgetAlgHom_eP1 R i)))).symm.trans
    ((map_mul _ _ _).symm.trans (congrArg _ h.right))
  mem := (p1LocForgetV R).map_grading _ _ h.mem

lemma forget_d (x : (p1LocV R false).A) :
    (vAlg R).d ((p1LocForgetV R).toAlgebraHom x) = (p1LocForgetV R).toAlgebraHom ((p1LocV R false).d x) := ((p1LocForgetV R).map_d x).symm

private lemma fb3 : p1ForgetAlgHom R (tri1Beta R 3) = tri1Beta R 3 := by
  simp [tri1Beta, p1ForgetAlgHom_pA]
private lemma fr3 : p1ForgetAlgHom R (ar3 R 1 - ah1 R * avR R 2) = ar3 R 1 - ah1 R * avR R 2 := by
  simp [p1ForgetAlgHom_pA]
private lemma fhy : p1ForgetAlgHom R (ah1 R * yR R) = ah1 R * yR R := by simp [p1ForgetAlgHom_pA]
private lemma fyh : p1ForgetAlgHom R (yP R * ah1 R) = yP R * ah1 R := by simp [p1ForgetAlgHom_pA]

/-- The factorization of `ν` at infinity over `p1LocV R true`, as the image of `nuInfF`. -/
def nuInfT : PredNuInfData R where
  dInf := (p1LocForgetV R).toAlgebraHom (nuInfF R).dInf
  lam3 := (p1LocForgetV R).toAlgebraHom (nuInfF R).lam3
  lam2 := (p1LocForgetV R).toAlgebraHom (nuInfF R).lam2
  mu2 := (p1LocForgetV R).toAlgebraHom (nuInfF R).mu2
  mu0 := (p1LocForgetV R).toAlgebraHom (nuInfF R).mu0
  dInf_spec := forget_spec R (nuInfF R).dInf_spec
  lam3_spec := forget_spec R (nuInfF R).lam3_spec
  lam2_spec := forget_spec R (nuInfF R).lam2_spec
  mu2_spec := forget_spec R (nuInfF R).mu2_spec
  mu0_spec := forget_spec R (nuInfF R).mu0_spec
  d_dInf := (forget_d R _).trans ((congrArg _ (nuInfF R).d_dInf).trans (map_zero (p1LocForgetV R).toAlgebraHom))
  d_lam3 := (forget_d R _).trans ((congrArg _ (nuInfF R).d_lam3).trans
    (hom_l3 _ (forget_lab R (.abv 2 2) rfl) (forget_lab R (.c 3) rfl)))
  d_lam2 := by
    rw [forget_d, (nuInfF R).d_lam2, map_sub, map_sub, map_mul, map_mul]
    exact congrArg₂ (· - ·) (congrArg₂ (· - ·) (forget_lab R (.abvR 2 3) rfl)
      (congrArg (· * _) (forget_lab R (.cR 4) rfl))) (congrArg (· * _) (forget_lab R (.kron 1 true) rfl))
  d_mu2 := by
    rw [forget_d, (nuInfF R).d_mu2, map_sub, map_sub, map_mul, map_mul, forget_qV, forget_qV, forget_qV,
      fb3, fr3, fhy]
  d_mu0 := by
    rw [forget_d, (nuInfF R).d_mu0, map_sub, map_add, map_add, map_sub, map_mul, map_mul, map_mul, map_mul,
      forget_lab, forget_qV, forget_qV, forget_qV, forget_qV, fyh,
      p1ForgetAlgHom_pA, p1ForgetAlgHom_pA]
    exact congrArg (_ - p1V R · * _) (p1ForgetAlgHom_pA R (.rel1S 3) rfl)

end Push

variable {R : Type} [CommRing R]

lemma VSpec.ofTable {j i : Fin 8} {d : ℤ} {x : (vAlg R).A}
    (h : x ∈ (vAlg R).grading d ∧ p1V R (eP1 R j) * x = x ∧ x * p1V R (eP1 R i) = x) :
    VSpec R j i d x := ⟨h.2.1, h.2.2, h.1⟩

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem predT1_spec (W : PredPackage R) : VSpec R 1 4 (-2) (predT1 R W.D W.H W.N3 W.U) :=
  .ofTable (table_hom% (V.good R W) (predT1 R W.D W.H W.N3 W.U))

theorem predT0_spec (W : PredPackage R) : VSpec R 0 4 (-3) (predT0 R W.D W.H W.U) :=
  .ofTable (table_hom% (V.good R W) (predT0 R W.D W.H W.U))

theorem predT1_d (W : PredPackage R) : (vAlg R).d (predT1 R W.D W.H W.N3 W.U) =
    predInfC1 R W.D W.H W.N3 W.U := by table_eq V.good R W

lemma cmpGP0_two (D : PredData R) (H : PredHData R D) : cmpGP0 R D H 2 =
    p1V R (pA R (.rel3S 2) rfl) - hDiff1Row R D H ⟨.p1r, rfl⟩ 0 * p1V R (av R 2) -
      p1V R (xP R) * (hDiff0Row R D H 0 * p1V R (avR R 2) - hDiff0Row R D H 2 * p1V R (av R 1) -
        hDiff0Row R D H 1 * p1V R (av R 2)) -
      p1V R (yP R) * (hDiff0Row R D H 0 * p1V R (avR R 3) - hDiff0Row R D H 2 * p1V R (av R 2)) := rfl

theorem predT0_d (W : PredPackage R) : (vAlg R).d (predT0 R W.D W.H W.U) =
    predInfC0 R W.D W.H W.N3 W.U (predT1 R W.D W.H W.N3 W.U) := by
  rw [predInfC0, cmpGP0_two]
  table_eq V.good R W

variable (R) in
/-- A predecessor over the chosen factorization of `ν`, with prescribed `γ` at infinity. -/
structure PredStrict : Type where
  W : PredPackage R
  hU : W.U = nuInfT R
  c1 : W.GN.c1 1 = predT1 R W.D W.H W.N3 W.U + ∑ p : PredRm1Idx, eH0 R W.D W.H p * W.G.g0 2 p
  c0 : W.GN.c0 2 = predT0 R W.D W.H W.U

variable (R) in
theorem exists_predStrict : Nonempty (PredStrict R) := by
  obtain ⟨⟨D, H, R4, I, R6⟩⟩ := exists_predAllData_of R (nuInfT R)
  obtain ⟨N3⟩ := exists_predNuRel3 R D H
  obtain ⟨V⟩ := exists_predNuDblData R (nuInfT R)
  obtain ⟨G, ⟨GN⟩⟩ := exists_predGamma_norm R D H N3 (nuInfT R)
  let W : PredPackage R := ⟨D, H, R4, I, nuInfT R, R6, N3, V, G, GN⟩
  obtain ⟨G', GN', h1, h0⟩ := exists_predGamma_inf R D H N3 (nuInfT R) _ _ (predT1_spec W) (predT0_spec W)
    (predT1_d W) (predT0_d W)
  exact ⟨⟨D, H, R4, I, nuInfT R, R6, N3, V, G', GN'⟩, rfl, h1, h0⟩

end IntegralARC.ProjectiveLine
