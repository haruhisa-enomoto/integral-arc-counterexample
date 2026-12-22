/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.GraphHomTwist1
public import IntegralARC.ProjectiveLine.GraphHomTwistLam
public import IntegralARC.ProjectiveLine.GraphHomTwistC
public import IntegralARC.Kernel.BaseChangeAdj

/-! # Cohomology of maps between graph modules `L_i` and `L_j` (Proposition 3.5)

Assembles the full strong deformation retract

  `p1VarSDR R i j : SDR (p1VarComplex R i j) (smallPolyComplex R i j)`

over **every** commutative ring `R` and **all** `i, j : ℕ`, by merging the Layer-0 contraction
`fSDR R i j` with the quotient contraction `restSDR R i j` (`N ⊕ G ⊕ AB`) via `SDR.merge` and
applying the sign-flip isomorphism `(u, (C, λ, e), w) ↦ (u, (C, -λ, -e), w)`.

Combining `p1VarSDR` with `small_exact_ne`, `small_exact_diag`, and the pin fiber transfer
(`pin_cohom_off_diag`, `pin_cohom_diag`) gives the full cohomology table of Proposition 3.5
for both `A₀ = p1DiagFD R` and `A = p1PinFD R` (in `P1Var` and in `derivedCategory'`):

|       | `A₀`   | `A` |
|-------|--------|-----|
| `i=j` | `0, 1` | `0` |
| `i≠j` | `∅`    | `2` |

together with scalar degree-0 endomorphisms (`R ≃ End_D(L_i)` via `c ↦ c • 𝟙`) and the
explicit `R`-linear identifications `H¹_{A₀}(L_i, L_i) ≃ R` (via `evGT`) and
`H²_A(L_i, L_j) ≃ R` for `i ≠ j` (via `mkPinCocycle`).
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open CategoryTheory DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule
open IntegralARC.Lift IntegralARC.Lift.QuiverDGData
open TauCeti TauCeti.PathAlgebra DGBimoduleCat MulOpposite
open scoped BigOperators

section SmallPolySDR

variable (R : Type) [CommRing R]

attribute [local irreducible] fSDR restSDR

private lemma lm_sum_smul {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {ι : Type*} (S : Finset ι) (T : M →ₗ[R] N) (c : ι → R) (v : ι → M) :
    T (∑ k ∈ S, c k • v k) = ∑ k ∈ S, c k • T (v k) := by
  rw [map_sum]; exact Finset.sum_congr rfl fun k _ ↦ map_smul T (c k) (v k)

private lemma sdr_d_p_of_d_zero {C H : GradedComplex R} (S : SDR C H) {s : ℤ} {x : C.X s}
    (hx : C.d s x = 0) : H.d s (S.p s x) = 0 := by
  rw [← S.p_d, hx, map_zero]

private lemma sdr_p_sub_smul {C H : GradedComplex R} (S : SDR C H) (s : ℤ)
    (x y : C.X s) (c : R) : S.p s (x - c • y) = S.p s x - c • S.p s y := by
  rw [map_sub, map_smul]

private lemma sdr_p_smul {C H : GradedComplex R} (S : SDR C H) (s : ℤ)
    (x : C.X s) (c : R) : S.p s (c • x) = c • S.p s x :=
  map_smul (S.p s) c x

private lemma sdr_p_cast_d {C H : GradedComplex R} (S : SDR C H) {s t : ℤ} (heq : s + 1 = t)
    (g : C.X s) : S.p t (C.cast heq (C.d s g)) = H.cast heq (H.d s (S.p s g)) := by
  rw [← S.cast_p heq, S.p_d]

private lemma splitMergeIso_p_eq {C H : GradedComplex R}
    {AX BX : ℤ → Type} [∀ s, AddCommGroup (AX s)] [∀ s, Module R (AX s)]
    [∀ s, AddCommGroup (BX s)] [∀ s, Module R (BX s)]
    (sp : SDR.SplitTwist C AX BX) {H_A H_B : GradedComplex R}
    (SA : SDR ⟨AX, sp.dA, sp.hdA⟩ H_A) (SB : SDR ⟨BX, sp.dB, sp.hdB⟩ H_B)
    (iso : GradedIso (H_A.twist H_B (SDR.mergedTwist SA SB sp.δ) (SDR.mergedTwist_anti SA SB sp.δ sp.hδ)) H)
    (s : ℤ) (x : C.X s) :
    (((SDR.ofIso sp.iso).trans (SDR.merge SA SB sp.δ sp.hδ)).trans (SDR.ofIso iso)).p s x =
      iso.e s (((SDR.merge SA SB sp.δ sp.hδ).p s (sp.iso.e s x)).1, SB.p s (sp.iso.e s x).2) := by
  change iso.e s (((SDR.merge SA SB sp.δ sp.hδ).p s (sp.iso.e s x)).1,
    SB.normalize.1.p s (sp.iso.e s x).2) = _
  rw [SB.normalize.2.2.1]

/-- The 3-term small polynomial complex `R --smallD0--> SmallDeg1 --smallD1--> SmallDeg2`
concentrated in degrees `0, 1, 2`. -/
def smallPolyComplex (i j : ℕ) : GradedComplex R :=
  threeTermComplex 0 (smallD0 R i j) (smallD1 R i j)
    (fun r ↦ LinearMap.congr_fun (smallD1_comp_smallD0 R i j) r)

private lemma redRest_d1_eq_zero (i j : ℕ) (x : (redRestComplex R i j).X 1) :
    (redRestComplex R i j).d 1 x = 0 :=
  Prod.ext (funext fun h ↦ absurd h.down (by omega)) (funext fun h ↦ absurd h.down (by omega))

private lemma eval_twist_of_parts (i j : ℕ)
    (T : (redRestComplex R i j).X 1 → SmallDeg2 R i j)
    (hadd : ∀ a b, T (a + b) = T a + T b)
    (hsmul : ∀ (r : R) a, T (r • a) = r • T a)
    (C : Fin (i + j + 1) → R) (lam : Fin (i + j) → R) (e : R)
    (hCk : ∀ k : Fin (i + j + 1), T (0, fun _ ↦ (Pi.single k 1, 0, 0)) = smallD1 R i j (Pi.single k 1, 0, 0))
    (hL : T (0, fun _ ↦ (0, lam, 0)) = -(smallD1 R i j (0, lam, 0)))
    (hE : T (0, fun _ ↦ (0, 0, e)) = -(smallD1 R i j (0, 0, e))) :
    T (0, fun _ ↦ (C, lam, e)) = smallD1 R i j (C, -lam, -e) := by
  let S1 := (redRestComplex R i j).X 1
  let T' : S1 →ₗ[R] SmallDeg2 R i j := ⟨⟨T, hadd⟩, hsmul⟩
  have hC_decomp : C = ∑ k : Fin (i + j + 1), C k • Pi.single k (1 : R) := by
    funext d; rw [Finset.sum_apply, Finset.sum_eq_single d]
    · simp
    · intro k _ hk; simp [Pi.single_eq_of_ne hk.symm]
    · intro ha; exact absurd (Finset.mem_univ d) ha
  let bk (k : Fin (i + j + 1)) : S1 := (0, fun _ ↦ (Pi.single k 1, 0, 0))
  have hxC_decomp : ((0, fun _ ↦ (C, 0, 0)) : S1) = ∑ k : Fin (i + j + 1), C k • bk k := by
    refine Prod.ext (funext fun h ↦ absurd h.down (by omega)) (funext fun _ ↦ ?_)
    have hsum : ∀ (S : Finset (Fin (i + j + 1))),
        (∑ k ∈ S, C k • bk k).2 (PLift.up rfl) =
          (∑ k ∈ S, C k • Pi.single k (1 : R), 0, 0) := by
      intro S; classical
      induction S using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        change (C a • Pi.single a (1 : R), C a • (0 : Fin (i + j) → R), C a • (0 : R)) +
            (∑ k ∈ s, C k • bk k).2 (PLift.up rfl) = _
        rw [ih]; simp [smul_zero]
    change (C, 0, 0) = _; rw [hsum Finset.univ, ← hC_decomp]
  have hC : T (0, fun _ ↦ (C, 0, 0)) = smallD1 R i j (C, 0, 0) := by
    change T' (0, fun _ ↦ (C, 0, 0)) = _
    rw [hxC_decomp, lm_sum_smul R Finset.univ T' C bk]
    simp_rw [show ∀ k, T' (bk k) = smallD1 R i j (Pi.single k 1, 0, 0) from hCk]
    rw [← lm_sum_smul]
    congr 1; refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rw [Prod.fst_sum]; exact hC_decomp.symm
    · rw [Prod.snd_sum, Prod.fst_sum]; simp
    · rw [Prod.snd_sum, Prod.snd_sum]; simp
  let a1 : S1 := (0, fun _ ↦ (C, 0, 0))
  let a2 : S1 := (0, fun _ ↦ (0, lam, 0))
  let a3 : S1 := (0, fun _ ↦ (0, 0, e))
  have hx_eq : ((0, fun _ ↦ (C, lam, e)) : S1) = a1 + a2 + a3 := by
    refine Prod.ext (funext fun h ↦ absurd h.down (by omega)) (funext fun _ ↦ ?_)
    change (C, lam, e) = (C + 0 + 0, 0 + lam + 0, 0 + 0 + e); simp
  rw [congrArg T hx_eq, hadd (a1 + a2) a3, hadd a1 a2, hC, hL, hE,
    ← map_neg, ← map_neg, ← map_add, ← map_add]
  congr 1; ext <;> simp

private lemma mergedTwist_of_three (i j : ℕ)
    (fi : (redRestComplex R i j).X 1 →ₗ[R] (restComplex R i j).X 1)
    (fd : (restComplex R i j).X 1 →ₗ[R] (fComplex R i j).X 2)
    (fp : (fComplex R i j).X 2 →ₗ[R] (SDR.singleComplex (R := R) 2 (SmallDeg2 R i j)).X 2)
    (C : Fin (i + j + 1) → R) (lam : Fin (i + j) → R) (e : R)
    (hCk : ∀ k : Fin (i + j + 1), fp (fd (fi (0, fun _ ↦ (Pi.single k 1, 0, 0)))) ⟨rfl⟩ =
      smallD1 R i j (Pi.single k 1, 0, 0))
    (hL : fp (fd (fi (0, fun _ ↦ (0, lam, 0)))) ⟨rfl⟩ = -(smallD1 R i j (0, lam, 0)))
    (hE : fp (fd (fi (0, fun _ ↦ (0, 0, e)))) ⟨rfl⟩ = -(smallD1 R i j (0, 0, e))) :
    fp (fd (fi (0, fun _ ↦ (C, lam, e)))) ⟨rfl⟩ = smallD1 R i j (C, -lam, -e) :=
  eval_twist_of_parts R i j (fun z ↦ fp (fd (fi z)) ⟨rfl⟩)
    (fun a b ↦ by rw [fi.map_add, fd.map_add, fp.map_add]; rfl)
    (fun r a ↦ by rw [fi.map_smul, fd.map_smul, fp.map_smul]; rfl)
    C lam e hCk hL hE

/-- **Master Layer-F twist formula**: on `redRestComplex R i j` in degree `1`, the merged twist
`p_F ∘ δ ∘ i_Rest` sends `(C, lam, e)` to `smallD1 R i j (C, -lam, -e)`. -/
theorem mergedTwist_rest_to_F (i j : ℕ) (C : Fin (i + j + 1) → R) (lam : Fin (i + j) → R) (e : R) :
    (fSDR R i j).p 2 ((splitRest R i j).δ 1 ((restSDR R i j).i 1 (0, fun _ ↦ (C, lam, e)))) ⟨rfl⟩ =
      smallD1 R i j (C, -lam, -e) :=
  mergedTwist_of_three R i j ((restSDR R i j).i 1) ((splitRest R i j).δ 1) ((fSDR R i j).p 2)
    C lam e (twist_F_cocycleC R i j)
    ((congrFun (twist_eq_of_cocycle R (splitRest R i j) (fSDR R i j) (restSDR R i j)
      (0, fun _ ↦ (0, lam, 0)) (redRest_d1_eq_zero R i j _) (cocycleLam R i j lam)
      (cocycleLam_d_zero R i j lam) (cocycleLam_p_eq R i j lam)) ⟨rfl⟩).trans
      (twist_F_cocycleLam R i j lam))
    ((congrFun (twist_eq_of_cocycle R (splitRest R i j) (fSDR R i j) (restSDR R i j)
      (0, fun _ ↦ (0, 0, e)) (redRest_d1_eq_zero R i j _) (cocycleE R i j e)
      (cocycleE_d_zero R i j e) (cocycleE_p_eq R i j e)) ⟨rfl⟩).trans
      (twist_F_cocycleE R i j e))

def twistToSmallPolyIso (i j : ℕ)
    (δm : ∀ s, (redRestComplex R i j).X s →ₗ[R] (SDR.singleComplex (R := R) 2 (SmallDeg2 R i j)).X (s + 1))
    (hδm : ∀ s b, (SDR.singleComplex (R := R) 2 (SmallDeg2 R i j)).d (s + 1) (δm s b) +
      δm (s + 1) ((redRestComplex R i j).d s b) = 0)
    (hT : ∀ C lam e, δm 1 (0, fun _ ↦ (C, lam, e)) ⟨rfl⟩ = smallD1 R i j (C, -lam, -e)) :
    GradedIso
      ((SDR.singleComplex (R := R) 2 (SmallDeg2 R i j)).twist (redRestComplex R i j) δm hδm)
      (smallPolyComplex R i j) where
  e s :=
    { toFun := fun x ↦
        (fun h ↦ x.2.1 h,
         fun h ↦
           let p := x.2.2 h
           (p.1, -p.2.1, -p.2.2),
         fun h ↦ x.1 h)
      invFun := fun y ↦
        (fun h ↦ y.2.2 h,
         (fun h ↦ y.1 h,
          fun h ↦
            let q := y.2.1 h
            (q.1, -q.2.1, -q.2.2)))
      left_inv := fun ⟨w, ⟨u, p⟩⟩ ↦ Prod.ext rfl (Prod.ext rfl (funext fun h ↦ by
        rcases p h with ⟨C, lam, e⟩; simp))
      right_inv := fun ⟨u, ⟨q, w⟩⟩ ↦ Prod.ext rfl (Prod.ext (funext fun h ↦ by
        rcases q h with ⟨C, lam, e⟩; simp) rfl)
      map_add' := fun a b ↦ Prod.ext rfl (Prod.ext (funext fun h ↦
        Prod.ext rfl (Prod.ext (neg_add (a.2.2 h).2.1 (b.2.2 h).2.1) (neg_add (a.2.2 h).2.2 (b.2.2 h).2.2))) rfl)
      map_smul' := fun c a ↦ Prod.ext rfl (Prod.ext (funext fun h ↦
        Prod.ext rfl (Prod.ext (smul_neg c (a.2.2 h).2.1).symm (smul_neg c (a.2.2 h).2.2).symm)) rfl) }
  comm s x := by
    refine Prod.ext (funext fun h ↦ ?_) (Prod.ext (funext fun h ↦ ?_) (funext fun h ↦ ?_))
    · change (0 : R) = 0; rfl
    · have hs0 : s = 0 := by have := h.down; omega
      change (smallD0 R i j (x.2.1 ⟨by omega⟩)) =
        ((smallD0 R i j (x.2.1 ⟨by omega⟩)).1, -(smallD0 R i j (x.2.1 ⟨by omega⟩)).2.1,
          -(smallD0 R i j (x.2.1 ⟨by omega⟩)).2.2)
      simp [smallD0]
    · have hs1 : s = 1 := by have := h.down; omega
      subst hs1
      have hup : x.2 = ((0, fun _ ↦ x.2.2 ⟨rfl⟩) : (redRestComplex R i j).X 1) :=
        Prod.ext (funext fun h' ↦ absurd h'.down (by omega)) (funext fun _ ↦ rfl)
      have hev := congrFun (congrArg (δm 1) hup) ⟨rfl⟩
      exact (hT _ _ _).symm.trans (hev.symm.trans (zero_add _).symm)

/-- Graded isomorphism identifying the merged complex `(singleComplex 2 SmallDeg2).twist redRestComplex δm`
with `smallPolyComplex R i j` via the degree-1 sign flip `(C, lam, e) ↦ (C, -lam, -e)`. -/
def mergedToSmallPolyIso (i j : ℕ) :
    let δm := SDR.mergedTwist (fSDR R i j) (restSDR R i j) (splitRest R i j).δ
    let hδm := SDR.mergedTwist_anti (fSDR R i j) (restSDR R i j) (splitRest R i j).δ (splitRest R i j).hδ
    GradedIso
      ((SDR.singleComplex (R := R) 2 (SmallDeg2 R i j)).twist (redRestComplex R i j) δm hδm)
      (smallPolyComplex R i j) :=
  twistToSmallPolyIso R i j _ _ (mergedTwist_rest_to_F R i j)

/-- **Full SDR for `Var_{A₀}(L_i, L_j)`**: retracts `p1VarComplex R i j` onto the 3-term
small polynomial complex `smallPolyComplex R i j` over every commutative ring `R`. -/
def p1VarSDR (i j : ℕ) : SDR (p1VarComplex R i j) (smallPolyComplex R i j) :=
  ((SDR.ofIso (splitRest R i j).iso).trans
    (SDR.merge (fSDR R i j) (restSDR R i j) (splitRest R i j).δ (splitRest R i j).hδ)).trans
    (SDR.ofIso (twistToSmallPolyIso R i j _ _ (mergedTwist_rest_to_F R i j)))

private lemma twistToSmallPolyIso_merge_p_deg1_e (i j : ℕ)
    {C : GradedComplex R} {FX RX : ℤ → Type}
    [∀ s, AddCommGroup (FX s)] [∀ s, Module R (FX s)]
    [∀ s, AddCommGroup (RX s)] [∀ s, Module R (RX s)]
    (sp : SDR.SplitTwist C FX RX)
    (SF : SDR ⟨FX, sp.dA, sp.hdA⟩ (SDR.singleComplex (R := R) 2 (SmallDeg2 R i j)))
    (SR : SDR ⟨RX, sp.dB, sp.hdB⟩ (redRestComplex R i j))
    (hT : ∀ C_ lam e, SDR.mergedTwist SF SR sp.δ 1 (0, fun _ ↦ (C_, lam, e)) ⟨rfl⟩ = smallD1 R i j (C_, -lam, -e))
    (x : C.X 1) :
    (((((SDR.ofIso sp.iso).trans (SDR.merge SF SR sp.δ sp.hδ)).trans
      (SDR.ofIso (twistToSmallPolyIso R i j _ _ hT))).p 1 x).2.1 ⟨rfl⟩).2.2 =
      -(((SR.p 1 (sp.iso.e 1 x).2).2 ⟨rfl⟩).2.2) :=
  congrArg (fun z ↦ (z.2.1 ⟨rfl⟩).2.2)
    (splitMergeIso_p_eq R sp SF SR (twistToSmallPolyIso R i j _ _ hT) 1 x)

private lemma twistToSmallPolyIso_merge_p_deg0 (i j : ℕ)
    {C : GradedComplex R} {FX RX : ℤ → Type}
    [∀ s, AddCommGroup (FX s)] [∀ s, Module R (FX s)]
    [∀ s, AddCommGroup (RX s)] [∀ s, Module R (RX s)]
    (sp : SDR.SplitTwist C FX RX)
    (SF : SDR ⟨FX, sp.dA, sp.hdA⟩ (SDR.singleComplex (R := R) 2 (SmallDeg2 R i j)))
    (SR : SDR ⟨RX, sp.dB, sp.hdB⟩ (redRestComplex R i j))
    (hT : ∀ C_ lam e, SDR.mergedTwist SF SR sp.δ 1 (0, fun _ ↦ (C_, lam, e)) ⟨rfl⟩ = smallD1 R i j (C_, -lam, -e))
    (x : C.X 0) :
    ((((SDR.ofIso sp.iso).trans (SDR.merge SF SR sp.δ sp.hδ)).trans
      (SDR.ofIso (twistToSmallPolyIso R i j _ _ hT))).p 0 x).1 ⟨rfl⟩ =
      (SR.p 0 (sp.iso.e 0 x).2).1 ⟨rfl⟩ :=
  congrArg (fun z ↦ z.1 ⟨rfl⟩)
    (splitMergeIso_p_eq R sp SF SR (twistToSmallPolyIso R i j _ _ hT) 0 x)

/-- In degree `1`, the `e`-coordinate of `(p1VarSDR R i j).p 1 f` is `-evGT f`. -/
theorem p1VarSDR_p_deg1_e (i j : ℕ) (f : P1Var0 R i j 1) :
    (((p1VarSDR R i j).p 1 f).2.1 ⟨rfl⟩).2.2 = -evGT rfl rfl f :=
  (twistToSmallPolyIso_merge_p_deg1_e R i j (splitRest R i j) (fSDR R i j) (restSDR R i j)
    (mergedTwist_rest_to_F R i j) f).trans
    (congrArg Neg.neg ((restSDR_p_deg1_e R i j ((splitRest R i j).iso.e 1 f).2).trans (by
      have hu : singleV R (graphRaw R i) 4 (Pi.single 0 1, 0) =
          unitVec0 (graphRaw R i) 4 rfl := by
        funext v; by_cases hv : v = 4
        · subst hv; refine Prod.ext (funext fun z ↦ ?_) (funext fun z ↦ z.elim0)
          fin_cases z; simp [singleV, unitVec0]
        · simp [singleV, unitVec0, hv]
      dsimp only [layerGSplitEEquiv, gArrowEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk, LinearEquiv.trans_apply, hom2Pure0Equiv]
      change ((p1AVal f (ag R) (singleV R (graphRaw R i) 4 (Pi.single 0 1, 0))) 5).1 0 -
          ((p1AVal f (at_ R) (singleV R (graphRaw R i) 4 (Pi.single 0 1, 0))) 5).1 0 =
        evGT rfl rfl f
      rw [hu]; rfl)))

end SmallPolySDR

/-! ## Section 2: Cohomology of `P1Var` over `A₀` and `A` -/

section VarCohomology

variable (R : Type) [CommRing R]

private lemma smallPoly_isCoboundary_ne {i j : ℕ} (hij : i ≠ j) {s : ℤ}
    (y : (smallPolyComplex R i j).X s) (hy : (smallPolyComplex R i j).d s y = 0) :
    (smallPolyComplex R i j).IsCoboundary y := by
  obtain ⟨hinj, hker, hsurj⟩ := small_exact_ne R i j hij
  by_cases hs0 : s = 0
  · subst hs0
    have hd0 : smallD0 R i j (y.1 ⟨rfl⟩) = 0 := by
      have := congrArg (fun z ↦ z.2.1 ⟨rfl⟩) hy
      exact this
    have hu0 : y.1 ⟨rfl⟩ = 0 := hinj (hd0.trans (map_zero _).symm)
    refine ⟨0, Prod.ext (funext fun h ↦ ?_) (Prod.ext (funext fun h ↦ absurd h.down (by omega))
      (funext fun h ↦ absurd h.down (by omega)))⟩
    have : h = ⟨rfl⟩ := rfl
    rw [this, hu0]; rfl
  · by_cases hs1 : s = 1
    · subst hs1
      have hd1 : smallD1 R i j (y.2.1 ⟨rfl⟩) = 0 := congrArg (fun z ↦ z.2.2 ⟨rfl⟩) hy
      obtain ⟨r, hr⟩ := hker _ hd1
      refine ⟨(fun _ ↦ r, fun h ↦ absurd h.down (by omega), fun h ↦ absurd h.down (by omega)), ?_⟩
      refine Prod.ext (funext fun h ↦ absurd h.down (by omega))
        (Prod.ext (funext fun _ ↦ hr) (funext fun h ↦ absurd h.down (by omega)))
    · by_cases hs2 : s = 2
      · subst hs2
        obtain ⟨x, hx⟩ := hsurj (y.2.2 ⟨rfl⟩)
        refine ⟨(fun h ↦ absurd h.down (by omega), fun _ ↦ x, fun h ↦ absurd h.down (by omega)), ?_⟩
        refine Prod.ext (funext fun h ↦ absurd h.down (by omega))
          (Prod.ext (funext fun h ↦ absurd h.down (by omega)) (funext fun _ ↦ hx))
      · refine ⟨0, ?_⟩
        have hy0 : y = 0 := Prod.ext (funext fun h ↦ absurd h.down hs0)
          (Prod.ext (funext fun h ↦ absurd h.down (by have := h.down; omega))
            (funext fun h ↦ absurd h.down (by have := h.down; omega)))
        rw [hy0, map_zero, map_zero]

private lemma isCoboundary_to_val {i j : ℕ} {s : ℤ} {f : P1Var0 R i j s}
    (h : (p1VarComplex R i j).IsCoboundary f) :
    ∃ g : P1Var0 R i j (s - 1), (p1VarD g).val = f.val := by
  obtain ⟨g, hg⟩ := h
  refine ⟨g, ?_⟩
  have hcast : ∀ {a b : ℤ} (heq : a = b) (u : P1Var0 R i j a),
      ((p1VarComplex R i j).cast heq u).val = u.val := fun heq u ↦ by subst heq; rfl
  rw [← hcast (by omega : (s - 1) + 1 = s) (p1VarD g)]
  exact congrArg Subtype.val hg

/-- **Proposition 3.5 (`A₀`, off-diagonal)**: for `i ≠ j`, `Var_{A₀}(L_i, L_j)` is acyclic
in every degree `s : ℤ`. -/
theorem p1Var0_acyclic_ne {i j : ℕ} (hij : i ≠ j) (s : ℤ) (f : P1Var0 R i j s)
    (hf : p1VarD f = 0) :
    ∃ g : P1Var0 R i j (s - 1), (p1VarD g).val = f.val := by
  exact isCoboundary_to_val R (SDR.isCoboundary_of_sdr (p1VarSDR R i j) hf
    (smallPoly_isCoboundary_ne R hij _ (sdr_d_p_of_d_zero R (p1VarSDR R i j) hf)))

/-- **Proposition 3.5 (`A₀`, diagonal, `s ≠ 0, 1`)**: `Var_{A₀}(L_i, L_i)` is acyclic outside
degrees `0` and `1`. -/
theorem p1Var0_acyclic_diag (i : ℕ) (s : ℤ) (hs0 : s ≠ 0) (hs1 : s ≠ 1)
    (f : P1Var0 R i i s) (hf : p1VarD f = 0) :
    ∃ g : P1Var0 R i i (s - 1), (p1VarD g).val = f.val := by
  apply isCoboundary_to_val R
  apply SDR.isCoboundary_of_sdr (p1VarSDR R i i) hf
  by_cases hs2 : s = 2
  · subst hs2
    obtain ⟨x, hx⟩ := (small_exact_diag R i).2 (((p1VarSDR R i i).p 2 f).2.2 ⟨rfl⟩)
    refine ⟨(fun h ↦ absurd h.down (by omega), fun _ ↦ x, fun h ↦ absurd h.down (by omega)), ?_⟩
    refine Prod.ext (funext fun h ↦ absurd h.down (by omega))
      (Prod.ext (funext fun h ↦ absurd h.down (by omega)) (funext fun _ ↦ hx))
  · refine ⟨0, ?_⟩
    have hy0 : (p1VarSDR R i i).p s f = 0 :=
      Prod.ext (funext fun h ↦ absurd h.down hs0)
        (Prod.ext (funext fun h ↦ absurd h.down (by have := h.down; omega))
          (funext fun h ↦ absurd h.down (by have := h.down; omega)))
    rw [hy0, map_zero, map_zero]

/-- **Proposition 3.5 (`A₀`, diagonal, `H¹`)**: a degree-1 cocycle with `evGT = 0` is a
coboundary, and every scalar `c : R` is realized as `evGT` of a degree-1 cocycle. -/
theorem p1Var0_diag_H1 (i : ℕ) :
    (∀ f : P1Var0 R i i 1, p1VarD f = 0 → evGT rfl rfl f = 0 →
      ∃ g : P1Var0 R i i 0, (p1VarD g).val = f.val) ∧
    (∀ c : R, ∃ f : P1Var0 R i i 1, p1VarD f = 0 ∧ evGT rfl rfl f = c) := by
  constructor
  · intro f hf hev
    have hp_d : smallD1 R i i (((p1VarSDR R i i).p 1 f).2.1 ⟨rfl⟩) = 0 :=
      congrArg (fun z ↦ z.2.2 ⟨rfl⟩) (sdr_d_p_of_d_zero R (p1VarSDR R i i) hf)
    have hker := (small_exact_diag R i).1 _ hp_d
    have he0 : (((p1VarSDR R i i).p 1 f).2.1 ⟨rfl⟩).2.2 = 0 := by
      rw [p1VarSDR_p_deg1_e, hev, neg_zero]
    rw [he0] at hker
    have hp0 : (p1VarSDR R i i).p 1 f = 0 :=
      Prod.ext (funext fun h ↦ absurd h.down (by omega))
        (Prod.ext (funext fun _ ↦ hker) (funext fun h ↦ absurd h.down (by omega)))
    exact isCoboundary_to_val R (SDR.isCoboundary_of_sdr (p1VarSDR R i i) hf
      ⟨0, by rw [hp0, map_zero, map_zero]⟩)
  · intro c
    let u : (smallPolyComplex R i i).X 1 :=
      (fun h ↦ absurd h.down (by omega), fun _ ↦ (0, 0, -c), fun h ↦ absurd h.down (by omega))
    have hu_d : (smallPolyComplex R i i).d 1 u = 0 := by
      refine Prod.ext (funext fun h ↦ absurd h.down (by omega))
        (Prod.ext (funext fun h ↦ absurd h.down (by omega)) (funext fun _ ↦ ?_))
      exact smallD1_e_eq_zero R i (-c)
    refine ⟨(p1VarSDR R i i).i 1 u, ?_, ?_⟩
    · change (p1VarComplex R i i).d 1 ((p1VarSDR R i i).i 1 u) = 0
      rw [(p1VarSDR R i i).d_i, hu_d, map_zero]
    · have hp := p1VarSDR_p_deg1_e R i i ((p1VarSDR R i i).i 1 u)
      rw [(p1VarSDR R i i).p_i] at hp
      have hneg : -c = -evGT rfl rfl ((p1VarSDR R i i).i 1 u) := hp
      exact neg_inj.mp hneg.symm

/-- **Proposition 3.5 (`A`, off-diagonal)**: for `i ≠ j`, `Var_A(L_i, L_j)` has `H^s = 0` for
`s ≠ 2` and `H^2 ≃ R` generated by `mkPinCocycle`. -/
theorem p1VarPin_cohom_ne {i j : ℕ} (hij : i ≠ j) :
    let hX := graphRaw_closed R true i
    let hY := graphRaw_closed R true j
    (∀ (s : ℤ), s ≠ 2 → ∀ f : P1Var true (graphRaw R i) (graphRaw R j) hX hY s,
      p1VarD f = 0 → ∃ g : P1Var true (graphRaw R i) (graphRaw R j) hX hY (s - 1),
        (p1VarD g).val = f.val) ∧
    (∀ f : P1Var true (graphRaw R i) (graphRaw R j) hX hY 2, p1VarD f = 0 →
      ∃ (g : P1Var true (graphRaw R i) (graphRaw R j) hX hY 1) (c : R),
        p1VarCast (by omega : (1 : ℤ) + 1 = 2) (p1VarD g) + mkPinCocycle hX hY rfl rfl c = f) ∧
    (∀ c : R, (∃ g : P1Var true (graphRaw R i) (graphRaw R j) hX hY 1,
        p1VarCast (by omega : (1 : ℤ) + 1 = 2) (p1VarD g) = mkPinCocycle hX hY rfl rfl c) → c = 0) ∧
    (∀ c : R, p1VarD (mkPinCocycle hX hY rfl rfl c) = 0) :=
  pin_cohom_off_diag (graphRaw_closed R true i) (graphRaw_closed R true j)
    (graphRaw_closed R false i) (graphRaw_closed R false j) rfl rfl rfl rfl
    (p1Var0_acyclic_ne R hij)

/-- **Proposition 3.5 (`A`, diagonal, `s ≠ 0`)**: for every `i : ℕ`, `Var_A(L_i, L_i)` is
acyclic in every nonzero degree `s ≠ 0`. -/
theorem p1VarPin_acyclic_diag (i : ℕ) (s : ℤ) (hs : s ≠ 0) :
    let hX := graphRaw_closed R true i
    ∀ f : P1Var true (graphRaw R i) (graphRaw R i) hX hX s, p1VarD f = 0 →
      ∃ g : P1Var true (graphRaw R i) (graphRaw R i) hX hX (s - 1), (p1VarD g).val = f.val :=
  pin_cohom_diag (graphRaw_closed R true i) (graphRaw_closed R true i)
    (graphRaw_closed R false i) (graphRaw_closed R false i)
    (graphRaw_labelEnd_eq_zero_eta R i) (graphRaw_labelEnd_eq_zero_eta R i)
    rfl rfl rfl rfl
    (p1Var0_acyclic_diag R i) (p1Var0_diag_H1 R i).1 (p1Var0_diag_H1 R i).2 s hs
where
  graphRaw_labelEnd_eq_zero_eta (R : Type) [CommRing R] (n : ℕ) :
      (graphRaw R n).labelEnd .eta = 0 := by
    apply LinearMap.ext; intro x; funext w
    by_cases hw : w = P1Label.eta.src
    · subst hw; rw [(graphRaw R n).labelEnd_apply_self]; rfl
    · rw [(graphRaw R n).labelEnd_apply_ne hw]; rfl

end VarCohomology

/-! ## Section 3: Degree-0 scalar endomorphisms (`H⁰ ≃ R`) -/

section ScalarEnd

variable (R : Type) [CommRing R]

attribute [local irreducible] fSDR restSDR

/-- A DG-module morphism `f : rightDiagonalResolution X ⟶ Y` viewed as a degree-0 element
of `P1Var`. -/
def dgHomToP1Var {withPin : Bool} {X Y : P1ZeroDiffRaw R}
    {hX : X.IsClosed withPin} {hY : Y.IsClosed withPin}
    (f : (letI : Quiver.{0} (Fin 8) := p1DiagQuiver withPin
          letI : ∀ u v : Fin 8, DecidableEq (u ⟶ v) :=
            fun u v ↦ inferInstanceAs (DecidableEq (P1DiagHom withPin u v))
          (p1Data R withPin).rightDiagonalResolution (X.toDGMod withPin hX)) ⟶
        Y.toDGMod withPin hY) :
    P1Var withPin X Y hX hY 0 :=
  ⟨f.toFun, fun n x hx ↦ by
    have := f.map_grading n x hx
    rwa [add_zero], fun a x ↦ f.map_smul x a⟩

lemma p1VarD_dgHomToP1Var {withPin : Bool} {X Y : P1ZeroDiffRaw R}
    {hX : X.IsClosed withPin} {hY : Y.IsClosed withPin}
    (f : (letI : Quiver.{0} (Fin 8) := p1DiagQuiver withPin
          letI : ∀ u v : Fin 8, DecidableEq (u ⟶ v) :=
            fun u v ↦ inferInstanceAs (DecidableEq (P1DiagHom withPin u v))
          (p1Data R withPin).rightDiagonalResolution (X.toDGMod withPin hX)) ⟶
        Y.toDGMod withPin hY) :
    p1VarD (dgHomToP1Var R f) = 0 := by
  let : Quiver.{0} (Fin 8) := p1DiagQuiver withPin
  let : ∀ u v : Fin 8, DecidableEq (u ⟶ v) :=
    fun u v ↦ inferInstanceAs (DecidableEq (P1DiagHom withPin u v))
  apply Subtype.ext; apply LinearMap.ext; intro z
  dsimp only [p1VarD, dgHomToP1Var]
  rw [homogeneousMapDifferential_val]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    gradedSign, Int.natAbs_zero, pow_zero, one_smul]
  have hd := LinearMap.congr_fun f.map_d z
  simp only [LinearMap.comp_apply] at hd
  rw [hd, sub_self]; rfl

/-- The canonical degree-0 augmentation map `rightDiagonalResolution (L_i) ⟶ L_i` as a `P1Var`
element (with `vVal = id` and `aVal = 0`). -/
def augP1Var (withPin : Bool) (i : ℕ) :
    P1Var withPin (graphRaw R i) (graphRaw R i)
      (graphRaw_closed R withPin i) (graphRaw_closed R withPin i) 0 :=
  letI : Quiver.{0} (Fin 8) := p1DiagQuiver withPin
  letI : ∀ u v : Fin 8, DecidableEq (u ⟶ v) :=
    fun u v ↦ inferInstanceAs (DecidableEq (P1DiagHom withPin u v))
  dgHomToP1Var R ((p1Data R withPin).rightDiagonalAugmentation
    ((graphRaw R i).toDGMod withPin (graphRaw_closed R withPin i)))

private lemma rightDiagonalAugmentation_vertex {n : ℕ} [Quiver.{0} (Fin n)]
    [∀ u v : Fin n, DecidableEq (u ⟶ v)] (D : QuiverDGData R (n := n))
    (XM : DifferentialGradedModule.{0, 0, 0} D.algebra) (x : XM.M) :
    (D.rightDiagonalAugmentation XM).toFun
      (D.tensorVertexGenerator (D.diagonalBimoduleOfRight XM) x, 0) = x := by
  let XB := D.diagonalBimoduleOfRight XM
  have h1 : (D.rightDiagonalAugmentation XM).toFun (D.tensorVertexGenerator XB x, 0) =
      (tensorRightUnitor (isDGAlgebra_trivialGrading R) D.pathIsDG XB).hom.1
        ((D.tensorDiagonalMultiply XB) (D.tensorVertexGenerator XB x)) := by
    dsimp only [QuiverDGData.rightDiagonalAugmentation]
    exact congrArg (tensorRightUnitor (isDGAlgebra_trivialGrading R) D.pathIsDG XB).hom.1
      (coneDescShortComplex_toFun_apply (D.tensorDiagonalSequence XB) (D.tensorVertexGenerator XB x, 0))
  refine h1.trans ?_
  dsimp only [QuiverDGData.tensorDiagonalMultiply, QuiverDGData.tensorVertexGenerator]
  have hmul : D.diagonalMultiply (spanSingletonGenerator (vertexTensorIdempotent R (Fin n))) =
      ULift.up (1 : pathAlgebra R (Fin n)) := by
    apply ULift.ext
    rw [QuiverDGData.diagonalMultiply, QuiverDiagonalTerms.vertexTensorDGBimoduleMul_down]
    apply (Bimodule.of (AlgHom.id R (pathAlgebra R (Fin n)))).injective
    rw [LinearEquiv.apply_symm_apply, vertexTensorMul_apply,
      coe_spanSingletonGenerator, vertexTensorIdempotent_def, Finset.sum_smul]
    simp [← map_sum, ← one_def]
  rw [tensorMap_tmul, DGBimoduleCat.id_apply, hmul, tensorRightUnitor_hom]
  exact (tensorRightUnitorHom_tmul (isDGAlgebra_trivialGrading R) D.pathIsDG XB x (ULift.up 1)).trans
    (by let := XB.moduleOp; exact one_smul (MulOpposite (pathAlgebra R (Fin n))) (x : XB.carrier))

lemma augP1Var_vVal (withPin : Bool) (i : ℕ) (x : (graphRaw R i).Carrier) :
    p1VVal (augP1Var R withPin i) x = x := by
  let : Quiver.{0} (Fin 8) := p1DiagQuiver withPin
  let : ∀ u v : Fin 8, DecidableEq (u ⟶ v) :=
    fun u v ↦ inferInstanceAs (DecidableEq (P1DiagHom withPin u v))
  exact rightDiagonalAugmentation_vertex R (p1Data R withPin).toQuiverDGData
    ((graphRaw R i).toDGMod withPin (graphRaw_closed R withPin i)) x

lemma augP1Var_aVal (withPin : Bool) (i : ℕ) (a : pathAlgebra R (P1V withPin))
    (x : (graphRaw R i).Carrier) :
    p1AVal (augP1Var R withPin i) a x = 0 := by
  letI : Quiver.{0} (Fin 8) := p1DiagQuiver withPin
  letI : ∀ u v : Fin 8, DecidableEq (u ⟶ v) :=
    fun u v ↦ inferInstanceAs (DecidableEq (P1DiagHom withPin u v))
  let D := (p1Data R withPin).toQuiverDGData
  let XM := (graphRaw R i).toDGMod withPin (graphRaw_closed R withPin i)
  change (D.rightDiagonalAugmentation XM).toFun (0, D.tensorArrowGenerator (D.diagonalBimoduleOfRight XM) x a) = 0
  change (D.diagonalTensorRightMap (tensorRightUnitor (isDGAlgebra_trivialGrading R) D.pathIsDG
      (D.diagonalBimoduleOfRight XM)).hom).toFun
    ((coneDescShortComplex (D.tensorDiagonalSequence (D.diagonalBimoduleOfRight XM))).toFun
      (0, D.tensorArrowGenerator (D.diagonalBimoduleOfRight XM) x a)) = 0
  rw [coneDescShortComplex_toFun_apply]
  change (D.diagonalTensorRightMap _).toFun ((D.tensorDiagonalSequence _).g.toFun 0) = 0
  rw [map_zero, map_zero]

lemma forgetVarMap_augP1Var (i : ℕ) :
    forgetVarMap (graphRaw R i) (graphRaw R i)
      (graphRaw_closed R true i) (graphRaw_closed R true i)
      (graphRaw_closed R false i) (graphRaw_closed R false i) 0
      (augP1Var R true i) = augP1Var R false i := by
  apply p1Var_ext
  · apply LinearMap.ext; intro x
    rw [forgetVarMap_vVal, augP1Var_vVal, augP1Var_vVal]
  · intro u v e
    apply LinearMap.ext; intro x
    rw [forgetVarMap_aVal_ofArrow, augP1Var_aVal, augP1Var_aVal]

/-- The degree-0 projection of `p1VarSDR` sends `augP1Var R false i` to `1`. -/
theorem p1VarSDR_p_deg0_aug (i : ℕ) :
    ((p1VarSDR R i i).p 0 (augP1Var R false i)).1 ⟨rfl⟩ = 1 := by
  let r : RestX R i i 0 := (restSplitEquiv R i i 0 (augP1Var R false i)).2
  have hp : ((p1VarSDR R i i).p 0 (augP1Var R false i)).1 ⟨rfl⟩ =
      ((restSDR R i i).p 0 r).1 ⟨rfl⟩ :=
    twistToSmallPolyIso_merge_p_deg0 R i i (splitRest R i i) (fSDR R i i) (restSDR R i i)
      (mergedTwist_rest_to_F R i i) (augP1Var R false i)
  rw [hp]
  have hab0 : r.2 = 0 := by
    funext l
    apply Hom2.ext <;> funext h <;> (try (exfalso; have := h.down; omega))
    · apply LinearMap.ext; intro v; funext w
      have := augP1Var_aVal R false i (ofArrow (k := R) ⟨l.1.1, Or.inr l.1.2, rfl, rfl⟩)
        (singleV R (graphRaw R i) l.1.1.tgt (v, 0))
      exact congrArg (fun z ↦ (z l.1.1.src).1 w) this
    · apply LinearMap.ext; intro v; funext w
      have := augP1Var_aVal R false i (ofArrow (k := R) ⟨l.1.1, Or.inr l.1.2, rfl, rfl⟩)
        (singleV R (graphRaw R i) l.1.1.tgt (0, v))
      exact congrArg (fun z ↦ (z l.1.1.src).2 w) this
    · apply LinearMap.ext; intro v; funext w
      have := augP1Var_aVal R false i (ofArrow (k := R) ⟨l.1.1, Or.inr l.1.2, rfl, rfl⟩)
        (singleV R (graphRaw R i) l.1.1.tgt (v, 0))
      exact congrArg (fun z ↦ (z l.1.1.src).2 w) this
    · apply LinearMap.ext; intro v; funext w
      have := augP1Var_aVal R false i (ofArrow (k := R) ⟨l.1.1, Or.inr l.1.2, rfl, rfl⟩)
        (singleV R (graphRaw R i) l.1.1.tgt (0, v))
      exact congrArg (fun z ↦ (z l.1.1.src).1 w) this
  have hr_eq : r = ((r.1.1, r.1.2), 0) := Prod.ext rfl hab0
  rw [hr_eq, restSDR_p_deg0_ab_zero]
  let g := r.1.2
  let xCore := (layerGSplitEEquiv R i i 0 g).1
  have he0 : (layerGSplitEEquiv R i i 0 g).2 = 0 :=
    funext fun h ↦ absurd h.down (by omega)
  let xNoT := (gCoreSplitTEquiv R i i 0 xCore).1
  have hv45 : ∀ (w : Fin 8) (hw : w = 4 ∨ w = 5),
      v45Equiv R i i w hw 0 (g.1 w) ⟨rfl⟩ = 1 := by
    intro w hw
    rcases hw with rfl | rfl <;>
    · change (p1VVal (augP1Var R false i) (singleV R (graphRaw R i) _ (Pi.single 0 1, 0)) _).1 0 = 1
      rw [augP1Var_vVal, singleV_apply_self]; simp
  have hdt0 : (gCoreSplitTEquiv R i i 0 xCore).2 = 0 := by
    refine Prod.ext (funext fun _ ↦ ?_) (funext fun h ↦ absurd h.down (by omega))
    change v45Equiv R i i 4 (Or.inl rfl) 0 (g.1 4) ⟨rfl⟩ -
        v45Equiv R i i 5 (Or.inr rfl) 0 (g.1 5) ⟨rfl⟩ = 0
    rw [hv45 4 (Or.inl rfl), hv45 5 (Or.inr rfl), sub_self]
  let b := gNoTToBlocksEquiv R i i 0 xNoT
  have hg_eq : g = gBlocksELift R i i 0 b 0 := by
    have h0 : (gNoTToBlocksEquiv R i i 0).symm b = xNoT := (gNoTToBlocksEquiv R i i 0).symm_apply_apply xNoT
    have h1 : (gCoreSplitTEquiv R i i 0).symm (xNoT, (0 : DeltaTX R 0)) = xCore := by
      have hp1 : gCoreSplitTEquiv R i i 0 xCore = (xNoT, (0 : DeltaTX R 0)) := Prod.ext rfl hdt0
      rw [← hp1]; exact (gCoreSplitTEquiv R i i 0).symm_apply_apply xCore
    have h2 : (layerGSplitEEquiv R i i 0).symm (xCore, (0 : (SDR.singleComplex (R := R) 1 R).X 0)) = g := by
      have hp2 : layerGSplitEEquiv R i i 0 g = (xCore, (0 : (SDR.singleComplex (R := R) 1 R).X 0)) := Prod.ext rfl he0
      rw [← hp2]; exact (layerGSplitEEquiv R i i 0).symm_apply_apply g
    change g = (layerGSplitEEquiv R i i 0).symm ((gCoreSplitTEquiv R i i 0).symm ((gNoTToBlocksEquiv R i i 0).symm b, 0), 0)
    rw [h0, h1, h2]
  change (((gSDR R i i).p 0 g).1).1 ⟨rfl⟩ = 1
  rw [hg_eq, gSDR_p_deg0_blocksELift]
  exact hv45 4 (Or.inl rfl)

private lemma p1Var0_diag_H0_of_sdr (i : ℕ)
    (S : SDR (p1VarComplex R i i) (smallPolyComplex R i i))
    (haug : (S.p 0 (augP1Var R false i)).1 ⟨rfl⟩ = 1) :
    (∀ f : P1Var0 R i i 0, p1VarD f = 0 →
      ∃ (c : R) (g : P1Var0 R i i (-1)),
        (p1VarD g).val = (f - c • augP1Var R false i).val) ∧
    (∀ c : R, (∃ g : P1Var0 R i i (-1), (p1VarD g).val = (c • augP1Var R false i).val) → c = 0) := by
  constructor
  · intro f hf
    let c : R := (S.p 0 f).1 ⟨rfl⟩
    have hd_sub : p1VarD (f - c • augP1Var R false i) = 0 := by
      let d0 := (p1VarComplex R i i).d 0
      change d0 (f - c • augP1Var R false i) = 0
      have h1 := d0.map_sub f (c • augP1Var R false i)
      have h2 := d0.map_smul c (augP1Var R false i)
      rw [show d0 (f - c • augP1Var R false i) = d0 f - d0 (c • augP1Var R false i) from h1,
        show d0 (c • augP1Var R false i) = c • d0 (augP1Var R false i) from h2,
        show d0 f = 0 from hf, show d0 (augP1Var R false i) = 0 from p1VarD_dgHomToP1Var R _,
        smul_zero, sub_self]
    have hp_sub : S.p 0 (f - c • augP1Var R false i) = 0 := by
      refine (sdr_p_sub_smul R S 0 f (augP1Var R false i) c).trans ?_
      refine Prod.ext (funext fun _ ↦ ?_)
        (Prod.ext (funext fun h ↦ absurd h.down (by omega))
          (funext fun h ↦ absurd h.down (by omega)))
      change c - c * (S.p 0 (augP1Var R false i)).1 ⟨rfl⟩ = 0
      rw [haug, mul_one, sub_self]
    have hzero_cb : (smallPolyComplex R i i).IsCoboundary (S.p 0 (f - c • augP1Var R false i)) :=
      ⟨0, by rw [hp_sub, map_zero, map_zero]⟩
    exact ⟨c, isCoboundary_to_val R (SDR.isCoboundary_of_sdr S hd_sub hzero_cb)⟩
  · rintro c ⟨g, hg⟩
    have hdg : p1VarCast (by omega : (-1 : ℤ) + 1 = 0) (p1VarD g) = c • augP1Var R false i :=
      Subtype.ext ((p1VarCast_val _ _).trans hg)
    have hp : (S.p 0 (p1VarCast (by omega : (-1 : ℤ) + 1 = 0) (p1VarD g))).1 ⟨rfl⟩ = c := by
      rw [hdg]
      exact (congrArg (fun z ↦ z.1 ⟨rfl⟩) (sdr_p_smul R S 0 (augP1Var R false i) c)).trans (by
        change c * (S.p 0 (augP1Var R false i)).1 ⟨rfl⟩ = c
        rw [haug, mul_one])
    have hp0 : (S.p 0 (p1VarCast (by omega : (-1 : ℤ) + 1 = 0) (p1VarD g))).1 ⟨rfl⟩ = 0 := by
      have hc : p1VarCast (by omega : (-1 : ℤ) + 1 = 0) (p1VarD g) =
          (p1VarComplex R i i).cast (by omega) ((p1VarComplex R i i).d (-1) g) :=
        Subtype.ext (by
          rw [p1VarCast_val]
          have hcz : ∀ {a b : ℤ} (heq : a = b) (u : P1Var0 R i i a),
              ((p1VarComplex R i i).cast heq u).val = u.val := fun heq u ↦ by subst heq; rfl
          exact (hcz _ _).symm)
      rw [hc, sdr_p_cast_d R S (by omega) g]
      rfl
    exact hp.symm.trans hp0

/-- Every degree-0 cocycle in `P1Var0 R i i 0` differs from a unique scalar multiple of
`augP1Var R false i` by a coboundary. -/
theorem p1Var0_diag_H0 (i : ℕ) :
    (∀ f : P1Var0 R i i 0, p1VarD f = 0 →
      ∃ (c : R) (g : P1Var0 R i i (-1)),
        (p1VarD g).val = (f - c • augP1Var R false i).val) ∧
    (∀ c : R, (∃ g : P1Var0 R i i (-1), (p1VarD g).val = (c • augP1Var R false i).val) → c = 0) :=
  p1Var0_diag_H0_of_sdr R i (p1VarSDR R i i) (p1VarSDR_p_deg0_aug R i)

/-- Every degree-0 cocycle in `P1Var true (L_i) (L_i) 0` differs from a unique scalar multiple
of `augP1Var R true i` by a coboundary. -/
theorem p1VarPin_diag_H0 (i : ℕ) :
    let hX := graphRaw_closed R true i
    (∀ f : P1Var true (graphRaw R i) (graphRaw R i) hX hX 0, p1VarD f = 0 →
      ∃ (c : R) (g : P1Var true (graphRaw R i) (graphRaw R i) hX hX (-1)),
        (p1VarD g).val = (f - c • augP1Var R true i).val) ∧
    (∀ c : R, (∃ g : P1Var true (graphRaw R i) (graphRaw R i) hX hX (-1),
        (p1VarD g).val = (c • augP1Var R true i).val) → c = 0) := by
  intro hX
  let hX0 := graphRaw_closed R false i
  let F := forgetVarMap (graphRaw R i) (graphRaw R i) hX hX hX0 hX0
  constructor
  · intro f hf
    have hf0 : p1VarD (F 0 f) = 0 := by rw [← forgetVarMap_d, hf, map_zero]
    obtain ⟨c, g0, hg0⟩ := (p1Var0_diag_H0 R i).1 (F 0 f) hf0
    obtain ⟨g, hg⟩ := forgetVarMap_surjective (graphRaw R i) (graphRaw R i) hX hX hX0 hX0 (-1) g0
    refine ⟨c, g, ?_⟩
    have hdiff : F 0 (p1VarCast (by omega : (-1 : ℤ) + 1 = 0) (p1VarD g) -
        (f - c • augP1Var R true i)) = 0 := by
      rw [map_sub, map_sub, map_smul, forgetVarMap_cast, forgetVarMap_d, hg, forgetVarMap_augP1Var]
      apply sub_eq_zero.mpr; apply Subtype.ext
      rw [p1VarCast_val]; exact hg0
    have heq := sub_eq_zero.mp (forgetVarMap_ker_ne hX hX hX0 hX0 rfl rfl (by omega : (0 : ℤ) ≠ 2) hdiff)
    rw [← p1VarCast_val (by omega : (-1 : ℤ) + 1 = 0) (p1VarD g), heq]
  · rintro c ⟨g, hg⟩
    apply (p1Var0_diag_H0 R i).2 c
    refine ⟨F (-1) g, ?_⟩
    have hdg : p1VarCast (by omega : (-1 : ℤ) + 1 = 0) (p1VarD g) = c • augP1Var R true i :=
      Subtype.ext ((p1VarCast_val _ _).trans hg)
    have hfg := congrArg (F 0) hdg
    rw [forgetVarMap_cast, forgetVarMap_d, map_smul, forgetVarMap_augP1Var] at hfg
    rw [← p1VarCast_val (by omega : (-1 : ℤ) + 1 = 0) (p1VarD (F (-1) g))]
    exact congrArg Subtype.val hfg

end ScalarEnd

/-! ## Section 4: Derived-category statements (Proposition 3.5 in `derivedCategory'`) -/

section DerivedCategoryStatements

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

variable (R : Type) [CommRing R]

private lemma derivedHom_subsingleton_of_var {withPin : Bool} (i j : ℕ) (s : ℤ)
    (hex : ∀ f : P1Var withPin (graphRaw R i) (graphRaw R j)
        (graphRaw_closed R withPin i) (graphRaw_closed R withPin j) s,
      p1VarD f = 0 →
      ∃ g : P1Var withPin (graphRaw R i) (graphRaw R j)
          (graphRaw_closed R withPin i) (graphRaw_closed R withPin j) (s - 1),
        (p1VarD g).val = f.val) :
    letI : Quiver.{0} (Fin 8) := p1DiagQuiver withPin
    letI : ∀ u v : Fin 8, DecidableEq (u ⟶ v) :=
      fun u v ↦ inferInstanceAs (DecidableEq (P1DiagHom withPin u v))
    Subsingleton ((toDerivedCategory' (p1Data R withPin).algebra).obj
        ((graphRaw R i).toDGMod withPin (graphRaw_closed R withPin i)) ⟶
      ((toDerivedCategory' (p1Data R withPin).algebra).obj
        ((graphRaw R j).toDGMod withPin (graphRaw_closed R withPin j)))⟦s⟧) := by
  letI : Quiver.{0} (Fin 8) := p1DiagQuiver withPin
  letI : ∀ u v : Fin 8, DecidableEq (u ⟶ v) :=
    fun u v ↦ inferInstanceAs (DecidableEq (P1DiagHom withPin u v))
  let D := (p1Data R withPin).toQuiverDGData
  let XM := (graphRaw R i).toDGMod withPin (graphRaw_closed R withPin i)
  let YM := (graphRaw R j).toDGMod withPin (graphRaw_closed R withPin j)
  let L := D.rightDiagonalResolution XM
  suffices h : Subsingleton ↥((General.homComplex D.algebra L YM).homology s) from
    (p1DerivedHomEquiv (graphRaw R i) (graphRaw R j)
      (graphRaw_closed R withPin i) (graphRaw_closed R withPin j) s).symm.injective.subsingleton
  suffices h : Subsingleton (↥(AddCommGrpCat.Hom.hom (General.homSc D.algebra L YM s).g).ker ⧸
      (General.homSc D.algebra L YM s).abToCycles.range) from
    (General.homScHomologyEquiv D.algebra L YM s).injective.subsingleton
  refine ⟨fun x y ↦ ?_⟩
  induction x using QuotientAddGroup.induction_on with | H x => ?_
  induction y using QuotientAddGroup.induction_on with | H y => ?_
  have hmem (c : ↥(AddCommGrpCat.Hom.hom (General.homSc D.algebra L YM s).g).ker) :
      c ∈ (General.homSc D.algebra L YM s).abToCycles.range := by
    have hc : homogeneousMapDifferential D.algebra (General.scX₂ D.algebra L YM s c.1) = 0 :=
      (General.homSc_g_eq_zero_iff D.algebra L YM s c.1).mp c.2
    obtain ⟨g, hg⟩ := hex _ hc
    refine ⟨(General.scX₁ D.algebra L YM s).symm g, ?_⟩
    apply Subtype.ext
    apply (General.scX₂ D.algebra L YM s).injective
    apply Subtype.ext
    have h := General.homSc_f_val D.algebra L YM s ((General.scX₁ D.algebra L YM s).symm g)
    rw [AddEquiv.apply_symm_apply] at h
    exact h.trans hg
  rw [QuotientAddGroup.eq_iff_sub_mem]
  exact hmem _

/-- Over `A = p1PinFD R`, `Hom_{D(A)}(L_i, L_j⟦s⟧) = 0` for `i ≠ j` and `s ≠ 2`. -/
theorem graphModPin_hom_subsingleton_ne {i j : ℕ} (hij : i ≠ j) {s : ℤ} (hs : s ≠ 2) :
    Subsingleton ((toDerivedCategory' (p1PinFD R).toDGA).obj (graphModPin R i) ⟶
      ((toDerivedCategory' (p1PinFD R).toDGA).obj (graphModPin R j))⟦s⟧) :=
  derivedHom_subsingleton_of_var R (withPin := true) i j s ((p1VarPin_cohom_ne R hij).1 s hs)

/-- Over `A = p1PinFD R`, `Hom_{D(A)}(L_i, L_i⟦s⟧) = 0` for `s ≠ 0`. -/
theorem graphModPin_hom_subsingleton_diag (i : ℕ) {s : ℤ} (hs : s ≠ 0) :
    Subsingleton ((toDerivedCategory' (p1PinFD R).toDGA).obj (graphModPin R i) ⟶
      ((toDerivedCategory' (p1PinFD R).toDGA).obj (graphModPin R i))⟦s⟧) :=
  derivedHom_subsingleton_of_var R (withPin := true) i i s (p1VarPin_acyclic_diag R i s hs)

/-- Over `A₀ = p1DiagFD R`, `Hom_{D(A₀)}(L_i, L_j⟦s⟧) = 0` for `i ≠ j` and all `s : ℤ`. -/
theorem graphModDiag_hom_subsingleton_ne {i j : ℕ} (hij : i ≠ j) (s : ℤ) :
    Subsingleton ((toDerivedCategory' (p1DiagFD R).toDGA).obj (graphModDiag R i) ⟶
      ((toDerivedCategory' (p1DiagFD R).toDGA).obj (graphModDiag R j))⟦s⟧) :=
  derivedHom_subsingleton_of_var R (withPin := false) i j s (p1Var0_acyclic_ne R hij s)

/-- Over `A₀ = p1DiagFD R`, `Hom_{D(A₀)}(L_i, L_i⟦s⟧) = 0` for `s ≠ 0, 1`. -/
theorem graphModDiag_hom_subsingleton_diag (i : ℕ) {s : ℤ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    Subsingleton ((toDerivedCategory' (p1DiagFD R).toDGA).obj (graphModDiag R i) ⟶
      ((toDerivedCategory' (p1DiagFD R).toDGA).obj (graphModDiag R i))⟦s⟧) :=
  derivedHom_subsingleton_of_var R (withPin := false) i i s (p1Var0_acyclic_diag R i s hs0 hs1)

/-- Scalar multiplication by `c : R` on a right DG module `X` over a DG `R`-algebra. -/
def dgSmulR {A : DifferentialGradedAlgebra.{0, 0} R} (c : R)
    (X : DifferentialGradedModule.{0, 0, 0} A) : X ⟶ X where
  toFun :=
    letI : Module R X.M := X.module
    c • LinearMap.id
  map_smul x a := by
    let _ : Module R X.M := X.module
    let _ : Module (MulOpposite A.A) X.M := X.rmodule
    let _ : IsScalarTower R (MulOpposite A.A) X.M := X.isScalarTower
    exact smul_comm c (MulOpposite.op a) x
  map_grading n x hx :=
    letI : Module R X.M := X.module
    (X.grading n).smul_mem c hx
  map_d := by
    let _ : Module R X.M := X.module
    apply LinearMap.ext; intro x
    exact (map_smul X.d c x).symm

/-- Scalar derived endomorphisms `R ≃ End_{D(A)}(L_i)` and `R ≃ End_{D(A₀)}(L_i)` over every
commutative ring `R`. -/
theorem p1_scalarEnd_bijective (withPin : Bool) (i : ℕ) :
    letI : Quiver.{0} (Fin 8) := p1DiagQuiver withPin
    letI : ∀ u v : Fin 8, DecidableEq (u ⟶ v) :=
      fun u v ↦ inferInstanceAs (DecidableEq (P1DiagHom withPin u v))
    let A := (p1Data R withPin).algebra
    let XM := (graphRaw R i).toDGMod withPin (graphRaw_closed R withPin i)
    Function.Bijective (fun c : R ↦ (toDerivedCategory' A).map (dgSmulR R c XM)) := by
  letI : Quiver.{0} (Fin 8) := p1DiagQuiver withPin
  letI : ∀ u v : Fin 8, DecidableEq (u ⟶ v) :=
    fun u v ↦ inferInstanceAs (DecidableEq (P1DiagHom withPin u v))
  let D := (p1Data R withPin).toQuiverDGData
  let A := D.algebra
  let hX := graphRaw_closed R withPin i
  let XM := (graphRaw R i).toDGMod withPin hX
  let L := D.rightDiagonalResolution XM
  let aug : L ⟶ XM := D.rightDiagonalAugmentation XM
  let hP := p1RightDiagonal_leftOrthogonal (graphRaw R i) hX
  letI : IsIso ((toDerivedCategory' A).map aug) :=
    isIso_q_map_toHomotopyCategory_map aug (D.rightDiagonalAugmentation_quasiIso XM)
  let resIso : (toDerivedCategory' A).obj L ≅ (toDerivedCategory' A).obj XM :=
    asIso ((toDerivedCategory' A).map aug)
  let H := toHomotopyCategory A
  let Q := (quasiIsomorphisms' A).Q
  have hQ_bij : Function.Bijective (Q.map : (H.obj L ⟶ H.obj XM) → _) :=
    bijective_q_map_of_leftOrthogonal hP (H.obj XM)
  have hH0 : (∀ f : P1Var withPin (graphRaw R i) (graphRaw R i) hX hX 0, p1VarD f = 0 →
        ∃ (c : R) (g : P1Var withPin (graphRaw R i) (graphRaw R i) hX hX (-1)),
          (p1VarD g).val = (f - c • augP1Var R withPin i).val) ∧
      (∀ c : R, (∃ g : P1Var withPin (graphRaw R i) (graphRaw R i) hX hX (-1),
          (p1VarD g).val = (c • augP1Var R withPin i).val) → c = 0) := by
    cases withPin
    · exact p1Var0_diag_H0 R i
    · exact p1VarPin_diag_H0 R i
  have haug_smul (c : R) : resIso.hom ≫ (toDerivedCategory' A).map (dgSmulR R c XM) =
      (toDerivedCategory' A).map (aug ≫ dgSmulR R c XM) :=
    ((toDerivedCategory' A).map_comp aug (dgSmulR R c XM)).symm
  constructor
  · intro c₁ c₂ heq
    have h1 : (toDerivedCategory' A).map (aug ≫ dgSmulR R c₁ XM) =
        (toDerivedCategory' A).map (aug ≫ dgSmulR R c₂ XM) := by
      rw [← haug_smul, ← haug_smul]
      exact congrArg (resIso.hom ≫ ·) heq
    obtain ⟨htpy⟩ := IntegralARC.Kernel.homotopic_of_map_eq hP h1
    apply sub_eq_zero.mp
    apply hH0.2 (c₁ - c₂)
    let _ : Module R L.M := L.module
    let _ : Module R XM.M := XM.module
    let _ : Module (MulOpposite A.A) L.M := L.rmodule
    let _ : Module (MulOpposite A.A) XM.M := XM.rmodule
    let _ : IsScalarTower R (MulOpposite A.A) L.M := L.isScalarTower
    let _ : IsScalarTower R (MulOpposite A.A) XM.M := XM.isScalarTower
    let hLin : L.M →ₗ[R] XM.M :=
      { toFun := htpy.toLinearMap
        map_add' := htpy.toLinearMap.map_add'
        map_smul' := fun r x ↦ by
          change htpy.toLinearMap (r • x) = r • htpy.toLinearMap x
          rw [← algebraMap_smul (MulOpposite A.A) r x, ← algebraMap_smul (MulOpposite A.A) r (htpy.toLinearMap x)]
          exact htpy.toLinearMap.map_smul (algebraMap R (MulOpposite A.A) r) x }
    refine ⟨⟨hLin, fun n x hx ↦ htpy.map_grading n x hx, fun a x ↦ htpy.toLinearMap.map_smul (op a) x⟩, ?_⟩
    apply LinearMap.ext; intro z
    have h := htpy.homotopy_eq z
    change c₁ • aug.toFun z - c₂ • aug.toFun z = XM.d (htpy.toLinearMap z) + htpy.toLinearMap (L.d z) at h
    dsimp only [p1VarD]; rw [homogeneousMapDifferential_val]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, gradedSign,
      Int.natAbs_neg, Int.natAbs_one, pow_one, neg_one_smul, sub_neg_eq_add]
    exact h.symm.trans (sub_smul c₁ c₂ (aug.toFun z)).symm
  · intro ψ
    obtain ⟨φ, hφ⟩ := IntegralARC.Kernel.exists_map_eq hP (resIso.hom ≫ ψ)
    obtain ⟨c, g, hg⟩ := hH0.1 (dgHomToP1Var R φ) (p1VarD_dgHomToP1Var R φ)
    refine ⟨c, ?_⟩
    apply (cancel_epi resIso.hom).mp
    rw [haug_smul, ← hφ]
    apply IntegralARC.Kernel.map_eq_of_homotopic
    let _ : Module R L.M := L.module
    let _ : Module R XM.M := XM.module
    let _ : Module (MulOpposite A.A) L.M := L.rmodule
    let _ : Module (MulOpposite A.A) XM.M := XM.rmodule
    let gLin : L.M →ₗ[MulOpposite A.A] XM.M :=
      LinearMap.mk (AddMonoidHom.mk' (fun z ↦ -(g.val z)) (fun x y ↦ by rw [map_add, neg_add]))
        (fun a x ↦ MulOpposite.rec' (fun a' ↦ by
          change -(g.val (op a' • x)) = op a' • -(g.val x)
          rw [g.2.2 a' x, smul_neg]) a)
    refine ⟨⟨gLin, fun n x hx ↦ by
        rw [show n - 1 = n + -1 by omega]
        exact (XM.grading (n + -1)).neg_mem (g.2.1 n x hx), fun z ↦ by
      have hgz := LinearMap.congr_fun hg z
      dsimp only [p1VarD] at hgz; rw [homogeneousMapDifferential_val] at hgz
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, gradedSign,
        Int.natAbs_neg, Int.natAbs_one, pow_one, neg_one_smul, sub_neg_eq_add] at hgz
      change c • aug.toFun z - φ.toFun z = XM.d (-(g.val z)) + -(g.val (L.d z))
      rw [map_neg]
      have hgz' : XM.d (g.val z) + g.val (L.d z) = φ.toFun z - c • aug.toFun z := hgz
      rw [← neg_add, hgz', neg_sub]⟩⟩

/-- Over `A = p1PinFD R`, `R ≃ End_{D(A)}(L_i)` via `c ↦ dgSmulR R c (graphModPin R i)`. -/
theorem graphModPin_scalarEnd_bijective (i : ℕ) :
    Function.Bijective (fun c : R ↦ (toDerivedCategory' (p1PinFD R).toDGA).map (dgSmulR R c (graphModPin R i))) :=
  p1_scalarEnd_bijective R true i

/-- Over `A₀ = p1DiagFD R`, `R ≃ End_{D(A₀)}(L_i)` via `c ↦ dgSmulR R c (graphModDiag R i)`. -/
theorem graphModDiag_scalarEnd_bijective (i : ℕ) :
    Function.Bijective (fun c : R ↦ (toDerivedCategory' (p1DiagFD R).toDGA).map (dgSmulR R c (graphModDiag R i))) :=
  p1_scalarEnd_bijective R false i

end DerivedCategoryStatements

end IntegralARC.ProjectiveLine
