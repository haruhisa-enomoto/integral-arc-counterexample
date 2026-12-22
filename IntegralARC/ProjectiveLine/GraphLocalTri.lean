/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.GraphLocal

/-! # Triangle-test locality and derived lifting of the graph modules `L_n`

Completes the locality verification begun in `GraphLocal.lean` over an arbitrary commutative ring `R`,
for both `withPin = true` (`A`) and `withPin = false` (`A₀`):

- Proves acyclicity of `twistHomCx` for `graphRaw R n` against the four triangle tests
  `p1TestTri1_0`, `p1TestTri1_1`, `p1TestTri2_0`, `p1TestTri2_1` (tests 5–8).
- Combines all 10 tests of `p1TestsU` (`graphRaw_testsU_acyclic`) and all 12 tests of `p1TestsV` at
  `n + 1` (`graphRaw_testsV_succ_acyclic`).
- Deduces that `L_n` lies in the essential image of `derivedRestriction (p1LocUHom R withPin)` and
  `L_{n+1}` lies in the essential image of `derivedRestriction (p1LocVHom R withPin)`.
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open CategoryTheory TauCeti TauCeti.PathAlgebra DifferentialGraded DifferentialGradedModule
  MulOpposite IntegralARC.Lift IntegralARC.Kernel
open scoped BigOperators

section Helpers

variable {R : Type} [CommRing R] {withPin : Bool}

private lemma graphAct_pA_eq_zero {n : ℕ} (l : P1Label) (hl : l.isPin = false)
    (h0 : ∀ h : l.deg = 0, graphAct00 R n l h = 0 ∧ graphAct11 R n l h = 0)
    (h1 : ∀ h : l.deg = -1, graphAct10 R n l h = 0)
    (x : (graphRaw R n).Carrier) :
    actV (graphRaw R n) withPin (pA R l hl) x = 0 := by
  rw [actV_pA]
  funext w
  by_cases hw : w = l.src
  · subst hw
    rw [P1ZeroDiffRaw.labelEnd_apply_self]
    split_ifs with hd0 hd1
    · obtain ⟨ha, hb⟩ := h0 hd0
      exact Prod.ext (congrFun (congrArg DFunLike.coe ha) _)
        (congrFun (congrArg DFunLike.coe hb) _)
    · exact Prod.ext (congrFun (congrArg DFunLike.coe (h1 hd1)) _) rfl
    · rfl
  · exact P1ZeroDiffRaw.labelEnd_apply_ne _ hw x

private lemma graphAct_pA_deg_le_neg2 {n : ℕ} (l : P1Label) (hl : l.isPin = false)
    (hd0 : l.deg ≠ 0) (hd1 : l.deg ≠ -1) (x : (graphRaw R n).Carrier) :
    actV (graphRaw R n) withPin (pA R l hl) x = 0 :=
  graphAct_pA_eq_zero l hl (fun h ↦ absurd h hd0) (fun h ↦ absurd h hd1) x

private lemma graphAct_ar1 {n : ℕ} (k : Fin 3) (x : (graphRaw R n).Carrier) :
    actV (graphRaw R n) withPin (ar1 R k) x = 0 :=
  graphAct_pA_eq_zero (.rel1 k) rfl (by simp [P1Label.deg]) (fun _ ↦ rfl) x

private lemma graphAct_acR {n : ℕ} (k : Fin 5) (x : (graphRaw R n).Carrier) :
    actV (graphRaw R n) withPin (acR R k) x = 0 :=
  graphAct_pA_eq_zero (.cR k) rfl (by simp [P1Label.deg]) (fun _ ↦ rfl) x

private lemma graphAct_aV {n : ℕ} (k : Fin 4) (x : (graphRaw R n).Carrier) :
    actV (graphRaw R n) withPin (aV R k) x = 0 :=
  graphAct_pA_eq_zero (.vz 0 k) rfl (fun _ ↦ ⟨rfl, rfl⟩) (by simp [P1Label.deg]) x

private lemma graphAct_aq0R {n : ℕ} (k : Fin 2) (x : (graphRaw R n).Carrier) :
    actV (graphRaw R n) withPin (aq0R R k) x = 0 :=
  graphAct_pA_eq_zero (.qR 0 k) rfl (by simp [P1Label.deg]) (fun _ ↦ rfl) x

private lemma graphAct_aq1R {n : ℕ} (k : Fin 2) (x : (graphRaw R n).Carrier) :
    actV (graphRaw R n) withPin (aq1R R k) x = 0 :=
  graphAct_pA_eq_zero (.qR 1 k) rfl (by simp [P1Label.deg]) (fun _ ↦ rfl) x

private lemma graphAct_aVR {n : ℕ} (k : Fin 3) (x : (graphRaw R n).Carrier) :
    actV (graphRaw R n) withPin (aVR R k) x = 0 :=
  graphAct_pA_eq_zero (.vzR 0 k) rfl (by simp [P1Label.deg]) (fun _ ↦ rfl) x

private lemma graphAct_rel2S {n : ℕ} (x : (graphRaw R n).Carrier) :
    actV (graphRaw R n) withPin (pA R .rel2S rfl) x = 0 :=
  graphAct_pA_deg_le_neg2 .rel2S rfl (by simp [P1Label.deg]) (by simp [P1Label.deg]) x

private lemma graphAct_tri1Alpha {n : ℕ} (k : Fin 4) (x : (graphRaw R n).Carrier) :
    actV (graphRaw R n) withPin (tri1Alpha R k) x = 0 := by
  fin_cases k
  · exact graphAct_ar1 0 x
  · exact graphAct_ar1 1 x
  · exact graphAct_ar1 2 x
  · dsimp [tri1Alpha]; rw [actV_mul, graphAct_acR]

private lemma graphAct_tri1Beta {n : ℕ} (k : Fin 4) (x : (graphRaw R n).Carrier) :
    actV (graphRaw R n) withPin (tri1Beta R k) x = 0 := by
  fin_cases k <;> dsimp [tri1Beta]
  · rw [actV_mul, graphAct_acR]
  · rw [actV_sub, actV_mul, graphAct_ar1, graphAct_acR, sub_self]
  · rw [actV_sub, actV_mul, graphAct_ar1, graphAct_acR, sub_self]
  · rw [actV_sub, actV_mul, graphAct_ar1, graphAct_acR, sub_self]

private lemma graphAct_tri1Gamma {n : ℕ} (k : Fin 4) (x : (graphRaw R n).Carrier) :
    actV (graphRaw R n) withPin (tri1Gamma R k) x = 0 := by
  fin_cases k <;> dsimp [tri1Gamma]
  · rw [actV_neg, graphAct_pA_deg_le_neg2 (.rel1S 0) rfl (by simp [P1Label.deg])
      (by simp [P1Label.deg]), neg_zero]
  all_goals
    exact graphAct_pA_deg_le_neg2 (.rel1S _) rfl (by simp [P1Label.deg])
      (by simp [P1Label.deg]) x

private lemma graphAct_tri2_1Corr2 {n : ℕ} (x : (graphRaw R n).Carrier) :
    actV (graphRaw R n) withPin (tri2_1Corr2 R) x = 0 := by
  unfold tri2_1Corr2
  simp only [actV_add, actV_sub, actV_mul, graphAct_aq0R, graphAct_aq1R, graphAct_aVR,
    add_zero, sub_zero]

private lemma r1Dim0_3_add_lt (n k : ℕ) (hk : k < 4) : r1Dim0_3 n + k < graphDim0 n 3 := by
  rcases n with _ | _ | _ | _ <;> dsimp [r1Dim0_3, graphDim0] <;> omega

private lemma r1Dim0_2_add_lt (n k : ℕ) (hk : k < 3) : r1Dim0_2 n + k < graphDim0 n 2 := by
  rcases n with _ | _ | _ | _ <;> dsimp [r1Dim0_2, graphDim0] <;> omega

private lemma graphAct_xR_ac {n : ℕ} (k : Fin 4) (hk : k.1 < 3) (x : (graphRaw R n).Carrier) :
    actV (graphRaw R n) withPin (xR R * ac R k) x 4 =
      (fun _ ↦ (x 2).1 ⟨r1Dim0_2 n + k.1, r1Dim0_2_add_lt n k.1 hk⟩, 0) := by
  rw [actV_mul, graphAct_pA_00 (l := .c k) rfl rfl,
    graphAct_pA_00 (l := .kron 1 true) rfl rfl]
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ (Nat.not_lt_zero _ i.2).elim)
  fin_cases i
  rcases n with _ | _ | _ | m <;> fin_cases k <;> first | rfl | (dsimp at hk; omega)

private lemma graphAct_ac {n : ℕ} (k : Fin 4) (x : (graphRaw R n).Carrier) :
    actV (graphRaw R n) withPin (ac R k) x 4 =
      (fun _ ↦ (x 3).1 ⟨r1Dim0_3 n + k.1, r1Dim0_3_add_lt n k.1 k.2⟩, 0) := by
  rw [graphAct_pA_00 (l := .c k) rfl rfl]
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ (Nat.not_lt_zero _ i.2).elim)
  fin_cases i
  rfl

private lemma graphAct_t_aq0 {n : ℕ} (k : Fin 3) (x : (graphRaw R n).Carrier) :
    actV (graphRaw R n) withPin (at_ R * aq0 R k) x 6 =
      (fun j ↦ if j.1 = n + k.1 then -((x 4).1 0) else 0, 0) := by
  rw [actV_mul, graphAct_pA_00 (l := .q 0 k) rfl rfl, graphAct_pA_00 (l := .t) rfl rfl]
  exact Prod.ext rfl (funext fun i ↦ (Nat.not_lt_zero _ i.2).elim)

private lemma graphAct_t_aq1 {n : ℕ} (k : Fin 3) (x : (graphRaw R n).Carrier) :
    actV (graphRaw R n) withPin (at_ R * aq1 R k) x 6 =
      (fun j ↦ if j.1 = k.1 then (x 4).1 0 else 0, 0) := by
  rw [actV_mul, graphAct_pA_00 (l := .q 1 k) rfl rfl, graphAct_pA_00 (l := .t) rfl rfl]
  exact Prod.ext rfl (funext fun i ↦ (Nat.not_lt_zero _ i.2).elim)

private lemma graphAct_t_aq0_xQ {n : ℕ} (k : Fin 3) (x : (graphRaw R n).Carrier) :
    actV (graphRaw R n) withPin (at_ R * aq0 R k * xQ R) x 7 =
      (fun j ↦ if j.1 = n + k.1 then -((x 4).1 0) else 0, 0) := by
  rw [actV_mul, graphAct_pA_00 (l := .kron 2 true) rfl rfl, graphAct_t_aq0]
  refine Prod.ext (funext fun j ↦ ?_) (funext fun i ↦ (Nat.not_lt_zero _ i.2).elim)
  change (if h : j.1 < n + 3 then if (⟨j.1, h⟩ : Fin (n + 3)).1 = n + k.1 then -((x 4).1 0) else 0 else 0) = _
  dsimp only; have := k.2; split_ifs <;> first | rfl | omega

private lemma graphAct_t_aq0_yQ {n : ℕ} (k : Fin 3) (x : (graphRaw R n).Carrier) :
    actV (graphRaw R n) withPin (at_ R * aq0 R k * yQ R) x 7 =
      (fun j ↦ if j.1 = n + k.1 + 1 then -((x 4).1 0) else 0, 0) := by
  rw [actV_mul, graphAct_pA_00 (l := .kron 2 false) rfl rfl, graphAct_t_aq0]
  refine Prod.ext (funext fun j ↦ ?_) (funext fun i ↦ (Nat.not_lt_zero _ i.2).elim)
  change (if h : 0 < j.1 then if (⟨j.1 - 1, by have := j.2; dsimp [graphDim0] at this; omega⟩ : Fin (n + 3)).1 = n + k.1 then -((x 4).1 0) else 0 else 0) = _
  dsimp only; split_ifs <;> first | rfl | omega

private lemma graphAct_t_aq1_xQ {n : ℕ} (k : Fin 3) (x : (graphRaw R n).Carrier) :
    actV (graphRaw R n) withPin (at_ R * aq1 R k * xQ R) x 7 =
      (fun j ↦ if j.1 = k.1 then (x 4).1 0 else 0, 0) := by
  rw [actV_mul, graphAct_pA_00 (l := .kron 2 true) rfl rfl, graphAct_t_aq1]
  refine Prod.ext (funext fun j ↦ ?_) (funext fun i ↦ (Nat.not_lt_zero _ i.2).elim)
  change (if h : j.1 < n + 3 then if (⟨j.1, h⟩ : Fin (n + 3)).1 = k.1 then (x 4).1 0 else 0 else 0) = _
  dsimp only; have := k.2; split_ifs <;> first | rfl | omega

private lemma graphAct_t_aq1_yQ {n : ℕ} (k : Fin 3) (x : (graphRaw R n).Carrier) :
    actV (graphRaw R n) withPin (at_ R * aq1 R k * yQ R) x 7 =
      (fun j ↦ if j.1 = k.1 + 1 then (x 4).1 0 else 0, 0) := by
  rw [actV_mul, graphAct_pA_00 (l := .kron 2 false) rfl rfl, graphAct_t_aq1]
  refine Prod.ext (funext fun j ↦ ?_) (funext fun i ↦ (Nat.not_lt_zero _ i.2).elim)
  change (if h : 0 < j.1 then if (⟨j.1 - 1, by have := j.2; dsimp [graphDim0] at this; omega⟩ : Fin (n + 3)).1 = k.1 then (x 4).1 0 else 0 else 0) = _
  dsimp only; split_ifs <;> first | rfl | omega

private lemma graphAct_neg_ar2_xQ {n : ℕ} (x : (graphRaw R n).Carrier) :
    actV (graphRaw R n) withPin (-(ar2 R * xQ R)) x 7 =
      (fun j ↦ -(polyMulX R (n + 3) (graphAct10 R n .rel2 rfl (x 3).2) j), 0) := by
  rw [actV_neg, actV_mul, Pi.neg_apply, graphAct_pA_00 (l := .kron 2 true) rfl rfl,
    graphAct_pA_10 (l := .rel2) rfl rfl]
  exact Prod.ext rfl (funext fun i ↦ (Nat.not_lt_zero _ i.2).elim)

private lemma graphAct_neg_ar2_yQ {n : ℕ} (x : (graphRaw R n).Carrier) :
    actV (graphRaw R n) withPin (-(ar2 R * yQ R)) x 7 =
      (fun j ↦ -(polyMulY R (n + 3) (graphAct10 R n .rel2 rfl (x 3).2) j), 0) := by
  rw [actV_neg, actV_mul, Pi.neg_apply, graphAct_pA_00 (l := .kron 2 false) rfl rfl,
    graphAct_pA_10 (l := .rel2) rfl rfl]
  exact Prod.ext rfl (funext fun i ↦ (Nat.not_lt_zero _ i.2).elim)

private lemma snd_zero_of_dim1 {n : ℕ} {v : Fin 8} (hv : graphDim1 n v = 0)
    (x : Fin (graphDim1 n v) → R) : x = 0 :=
  funext fun i ↦ (Nat.not_lt_zero i.1 (hv ▸ i.2)).elim

private lemma fst_zero_of_dim0 {n : ℕ} {v : Fin 8} (hv : graphDim0 n v = 0)
    (x : Fin (graphDim0 n v) → R) : x = 0 :=
  funext fun i ↦ (Nat.not_lt_zero i.1 (hv ▸ i.2)).elim

private lemma graphRaw_deg0_eq_zero {n : ℕ} (v : Fin 8) (hv : graphDim1 n v = 0)
    {q : ℤ} (hq : q ≠ 0) {x : (graphRaw R n).Carrier}
    (hx : x ∈ (graphRaw R n).degSub q) (hp : (graphRaw R n).projV v x = x) : x = 0 := by
  by_cases hq1 : q = 1
  · subst hq1
    exact carrier_eq_of_projV hp (map_zero _)
      (Prod.ext (fst_eq_zero_of_mem_degSub_one hx v) (snd_zero_of_dim1 hv _))
  · exact eq_zero_of_mem_degSub_of_ne hx hq hq1

private lemma eq_of_neg_add_zero {α : Type} [AddGroup α] {a b : α} (h : -a + b = 0) : a = b := by
  rw [← add_zero a, ← h, ← add_assoc, add_neg_cancel, zero_add]

private lemma eq_of_sub_zero' {α : Type} [AddGroup α] {a b : α} (h : a - b = 0) : a = b :=
  eq_of_sub_eq_zero h

end Helpers

/-! ## Section 1: Acyclicity of `L_n` on the four triangle tests (tests 5–8) -/

section TriangleTests

variable (R : Type) [CommRing R] (withPin : Bool)

/-- Test 5 (`tri1_0`): `L_n` has acyclic `twistHomCx` for every `n : ℕ`. -/
theorem graphRaw_tri1_0_acyclic (n : ℕ) :
    letI : Quiver.{0} (Fin 8) := p1DiagQuiver withPin
    (twistHomCx ((graphRaw R n).toDGMod withPin (graphRaw_closed R withPin n))
      (p1TestTri1_0 R withPin)).Acyclic := by
  set D := graphRaw R n
  unfold p1TestTri1_0
  refine zeroDiff_mkP1Test_acyclic D (graphRaw_closed R withPin n) _ _ _ _ _ _ _ fun p z hz hdz ↦ ?_
  have hstep : ∀ (u : Fin 5 → D.Carrier) (b : Fin 5),
      (∑ c : Fin 5, actV D withPin (match c.1, b.1 with
        | 0, 1 => ah1 R
        | 1, 2 => xR R * ac R 0 | 1, 3 => xR R * ac R 1 | 1, 4 => xR R * ac R 2
        | 0, 2 => ar1 R 0 | 0, 3 => ar1 R 1 | 0, 4 => ar1 R 2
        | _, _ => 0) (u c)) =
        if b.1 = 1 then actV D withPin (ah1 R) (u 0)
        else if b.1 = 2 then actV D withPin (xR R * ac R 0) (u 1)
        else if b.1 = 3 then actV D withPin (xR R * ac R 1) (u 1)
        else if b.1 = 4 then actV D withPin (xR R * ac R 2) (u 1)
        else 0 := fun u b ↦ by
    fin_cases b <;> simp [Fin.sum_univ_five, actV_zero, D, graphAct_ar1]
  have hstep1 (u : Fin 5 → D.Carrier) : actV D withPin (ah1 R) (u 0) =
      ∑ c : Fin 5, actV D withPin (match c.1, (1 : Fin 5).1 with
        | 0, 1 => ah1 R
        | 1, 2 => xR R * ac R 0 | 1, 3 => xR R * ac R 1 | 1, 4 => xR R * ac R 2
        | 0, 2 => ar1 R 0 | 0, 3 => ar1 R 1 | 0, 4 => ar1 R 2
        | _, _ => 0) (u c) := by simpa using (hstep u 1).symm
  by_cases hp0 : p = -2
  · subst hp0
    have hz1 : z 1 = 0 := eq_zero_of_mem_degSub_of_ne (hz 1).1 (by simp) (by simp)
    have hz2 : z 2 = 0 := eq_zero_of_mem_degSub_of_ne (hz 2).1 (by simp) (by simp)
    have hz3 : z 3 = 0 := eq_zero_of_mem_degSub_of_ne (hz 3).1 (by simp) (by simp)
    have hz4 : z 4 = 0 := eq_zero_of_mem_degSub_of_ne (hz 4).1 (by simp) (by simp)
    have h02 : (z 0 1).2 = 0 := snd_eq_zero_of_mem_degSub_zero (by simpa using (hz 0).1) 1
    have eh1 : graphAct00 R n .h1 rfl (z 0 1).1 = 0 := by
      have := congrArg (fun c : D.Carrier ↦ (c 2).1) ((hstep1 z).trans (hdz 1))
      dsimp only [D] at this; rwa [graphAct_pA_00 (l := .h1) rfl rfl] at this
    have h01 : (z 0 1).1 = 0 := by
      rcases n with _ | _ | m
      · funext i; fin_cases i
        · exact congrFun eh1 0
        · exact congrFun eh1 1
      · funext i; fin_cases i; exact congrFun eh1 0
      · exact funext fun i ↦ (Nat.not_lt_zero i.1 i.2).elim
    have hz0 : z 0 = 0 := carrier_eq_of_projV (hz 0).2 (map_zero _) (Prod.ext h01 h02)
    refine ⟨0, fun _ ↦ ⟨zero_mem _, map_zero _⟩, fun b ↦ (hstep 0 b).trans ?_⟩
    fin_cases b <;> simp [hz0, hz1, hz2, hz3, hz4, actV]
  by_cases hp1 : p = -1
  · subst hp1
    have hz2 : z 2 = 0 := eq_zero_of_mem_degSub_of_ne (hz 2).1 (by simp) (by simp)
    have hz3 : z 3 = 0 := eq_zero_of_mem_degSub_of_ne (hz 3).1 (by simp) (by simp)
    have hz4 : z 4 = 0 := eq_zero_of_mem_degSub_of_ne (hz 4).1 (by simp) (by simp)
    have h01 : (z 0 1).1 = 0 := fst_eq_zero_of_mem_degSub_one (by simpa using (hz 0).1) 1
    have h12 : (z 1 2).2 = 0 := snd_eq_zero_of_mem_degSub_zero (by simpa using (hz 1).1) 2
    have eh1 : graphAct11 R n .h1 rfl (z 0 1).2 = 0 := by
      have := congrArg (fun c : D.Carrier ↦ (c 2).2) ((hstep1 z).trans (hdz 1))
      dsimp only [D] at this; rwa [graphAct_pA_00 (l := .h1) rfl rfl] at this
    have h02 : (z 0 1).2 = 0 := by
      rcases n with _ | _ | _ | m
      · exact funext fun i ↦ (Nat.not_lt_zero i.1 i.2).elim
      · exact funext fun i ↦ (Nat.not_lt_zero i.1 i.2).elim
      · exact funext fun i ↦ (Nat.not_lt_zero i.1 i.2).elim
      · exact eh1
    have hz0 : z 0 = 0 := carrier_eq_of_projV (hz 0).2 (map_zero _) (Prod.ext h01 h02)
    have ec (k : Fin 3) : (z 1 2).1 ⟨r1Dim0_2 n + k.1, r1Dim0_2_add_lt n k.1 k.2⟩ = 0 := by
      fin_cases k
      · have h : actV D withPin (xR R * ac R 0) (z 1) = 0 := by simpa using (hstep z 2).symm.trans (hdz 2)
        have := congrArg (fun c : D.Carrier ↦ (c 4).1 0) h
        dsimp only [D] at this; rwa [graphAct_xR_ac 0 (by decide)] at this
      · have h : actV D withPin (xR R * ac R 1) (z 1) = 0 := by simpa using (hstep z 3).symm.trans (hdz 3)
        have := congrArg (fun c : D.Carrier ↦ (c 4).1 0) h
        dsimp only [D] at this; rwa [graphAct_xR_ac 1 (by decide)] at this
      · have h : actV D withPin (xR R * ac R 2) (z 1) = 0 := by simpa using (hstep z 4).symm.trans (hdz 4)
        have := congrArg (fun c : D.Carrier ↦ (c 4).1 0) h
        dsimp only [D] at this; rwa [graphAct_xR_ac 2 (by decide)] at this
    have hw0_ex : ∃ w0 : Fin (graphDim0 n 1) → R, graphAct00 R n .h1 rfl w0 = (z 1 2).1 := by
      rcases n with _ | _ | _ | m
      · refine ⟨![(z 1 2).1 0, (z 1 2).1 1], funext fun j ↦ ?_⟩
        fin_cases j
        · rfl
        · rfl
        · exact (ec 0).symm
        · exact (ec 1).symm
        · exact (ec 2).symm
      · refine ⟨fun _ ↦ (z 1 2).1 0, funext fun j ↦ ?_⟩
        fin_cases j
        · rfl
        · exact (ec 0).symm
        · exact (ec 1).symm
        · exact (ec 2).symm
      · refine ⟨0, funext fun j ↦ ?_⟩
        fin_cases j
        · exact (ec 0).symm
        · exact (ec 1).symm
        · exact (ec 2).symm
      · refine ⟨0, funext fun j ↦ ?_⟩
        fin_cases j
        · exact (ec 0).symm
        · exact (ec 1).symm
        · exact (ec 2).symm
    obtain ⟨w0, hw0⟩ := hw0_ex
    let w : Fin 5 → D.Carrier := ![putV D 1 w0 0, 0, 0, 0, 0]
    refine ⟨w, fun a ↦ ?_, fun b ↦ (hstep w b).trans ?_⟩
    · fin_cases a
      · exact ⟨putV_mem_degSub_zero D 1 w0, projV_putV D 1 w0 0⟩
      all_goals exact ⟨zero_mem _, map_zero _⟩
    · fin_cases b
      · simpa using hz0.symm
      · simp only [Fin.val_mk, ↓reduceIte, w]
        refine carrier_eq_of_projV (v := 2) (actV_projV_of_hasSpec D (c0_h1 R).spec _) (hz 1).2 ?_
        change actV (graphRaw R n) withPin (ah1 R) (putV D 1 w0 0) 2 = z 1 2
        rw [graphAct_pA_00 (l := .h1) rfl rfl, putV_self]
        exact Prod.ext hw0 (by simp [h12])
      · simp [w, actV, hz2]
      · simp [w, actV, hz3]
      · simp [w, actV, hz4]
  by_cases hp2 : p = 0
  · subst hp2
    have hz0 : z 0 = 0 := eq_zero_of_mem_degSub_of_ne (hz 0).1 (by simp) (by simp)
    have h11 : (z 1 2).1 = 0 := fst_eq_zero_of_mem_degSub_one (by simpa using (hz 1).1) 2
    have hw0_ex : ∃ w0 : Fin (graphDim1 n 1) → R, graphAct11 R n .h1 rfl w0 = (z 1 2).2 := by
      rcases n with _ | _ | _ | m
      · exact ⟨0, by rw [map_zero]; exact (snd_zero_of_dim1 (n := 0) (v := 2) rfl _).symm⟩
      · exact ⟨0, by rw [map_zero]; exact (snd_zero_of_dim1 (n := 1) (v := 2) rfl _).symm⟩
      · exact ⟨0, by rw [map_zero]; exact (snd_zero_of_dim1 (n := 2) (v := 2) rfl _).symm⟩
      · exact ⟨(z 1 2).2, rfl⟩
    obtain ⟨w0, hw0⟩ := hw0_ex
    let w1 : Fin (graphDim0 n 2) → R := fun j ↦
      if j.1 = r1Dim0_2 n then (z 2 4).1 0
      else if j.1 = r1Dim0_2 n + 1 then (z 3 4).1 0
      else if j.1 = r1Dim0_2 n + 2 then (z 4 4).1 0
      else 0
    let w : Fin 5 → D.Carrier := ![putV D 1 0 w0, putV D 2 w1 0, 0, 0, 0]
    refine ⟨w, fun a ↦ ?_, fun b ↦ (hstep w b).trans ?_⟩
    · fin_cases a
      · exact ⟨putV_mem_degSub_one D 1 w0, projV_putV D 1 0 w0⟩
      · exact ⟨putV_mem_degSub_zero D 2 w1, projV_putV D 2 w1 0⟩
      all_goals exact ⟨zero_mem _, map_zero _⟩
    · fin_cases b
      · simpa using hz0.symm
      · simp only [Fin.val_mk, ↓reduceIte, w]
        refine carrier_eq_of_projV (v := 2) (actV_projV_of_hasSpec D (c0_h1 R).spec _) (hz 1).2 ?_
        change actV (graphRaw R n) withPin (ah1 R) (putV D 1 0 w0) 2 = z 1 2
        rw [graphAct_pA_00 (l := .h1) rfl rfl, putV_self]
        exact Prod.ext (by simp [h11]) hw0
      · simp only [Fin.val_mk, Nat.reduceEqDiff, ↓reduceIte, w]
        refine carrier_eq_of_projV (v := 4)
          (actV_projV_of_hasSpec D ((c0_xR R).mul (c0_ac R 0)).spec _) (hz 2).2 ?_
        change actV (graphRaw R n) withPin (xR R * ac R 0) (putV D 2 w1 0) 4 = z 2 4
        rw [graphAct_xR_ac 0 (by decide), putV_self]
        exact Prod.ext (funext fun i ↦ by fin_cases i; simp [w1]) (funext fun i ↦ (Nat.not_lt_zero i.1 i.2).elim)
      · simp only [Fin.val_mk, Nat.reduceEqDiff, ↓reduceIte, w]
        refine carrier_eq_of_projV (v := 4)
          (actV_projV_of_hasSpec D ((c0_xR R).mul (c0_ac R 1)).spec _) (hz 3).2 ?_
        change actV (graphRaw R n) withPin (xR R * ac R 1) (putV D 2 w1 0) 4 = z 3 4
        rw [graphAct_xR_ac 1 (by decide), putV_self]
        exact Prod.ext (funext fun i ↦ by fin_cases i; simp [w1]) (funext fun i ↦ (Nat.not_lt_zero i.1 i.2).elim)
      · simp only [Fin.val_mk, Nat.reduceEqDiff, ↓reduceIte, w]
        refine carrier_eq_of_projV (v := 4)
          (actV_projV_of_hasSpec D ((c0_xR R).mul (c0_ac R 2)).spec _) (hz 4).2 ?_
        change actV (graphRaw R n) withPin (xR R * ac R 2) (putV D 2 w1 0) 4 = z 4 4
        rw [graphAct_xR_ac 2 (by decide), putV_self]
        exact Prod.ext (funext fun i ↦ by fin_cases i; simp [w1]) (funext fun i ↦ (Nat.not_lt_zero i.1 i.2).elim)
  · have hz_all : ∀ a : Fin 5, z a = 0 := fun a ↦ by
      fin_cases a
      · exact eq_zero_of_mem_degSub_of_ne (hz 0).1 (by simp; omega) (by simp; omega)
      · exact eq_zero_of_mem_degSub_of_ne (hz 1).1 (by simp; omega) (by simp; omega)
      · exact graphRaw_deg0_eq_zero 4 rfl (by simp; omega) (hz 2).1 (hz 2).2
      · exact graphRaw_deg0_eq_zero 4 rfl (by simp; omega) (hz 3).1 (hz 3).2
      · exact graphRaw_deg0_eq_zero 4 rfl (by simp; omega) (hz 4).1 (hz 4).2
    refine ⟨0, fun _ ↦ ⟨zero_mem _, map_zero _⟩, fun b ↦ (hstep 0 b).trans ?_⟩
    fin_cases b <;> simp [hz_all, actV]

set_option maxHeartbeats 800000 in
/-- Test 6 (`tri1_1`): `L_n` has acyclic `twistHomCx` for every `n : ℕ`. -/
theorem graphRaw_tri1_1_acyclic (n : ℕ) :
    letI : Quiver.{0} (Fin 8) := p1DiagQuiver withPin
    (twistHomCx ((graphRaw R n).toDGMod withPin (graphRaw_closed R withPin n))
      (p1TestTri1_1 R withPin)).Acyclic := by
  set D := graphRaw R n
  unfold p1TestTri1_1
  refine zeroDiff_mkP1Test_acyclic D (graphRaw_closed R withPin n) _ _ _ _ _ _ _ fun p z hz hdz ↦ ?_
  let δ (c b : Fin 8) : pathAlgebra R (P1V withPin) := match c.1, b.1 with
    | 0, 1 => yP R | 0, 2 => -(xP R)
    | 1, 3 => ah1 R * xR R | 2, 3 => ah1 R * yR R | 0, 3 => ah0 R
    | 3, 4 => ac R 0 | 3, 5 => ac R 1 | 3, 6 => ac R 2 | 3, 7 => ac R 3
    | 1, 4 => -(tri1Alpha R 0) | 1, 5 => -(tri1Alpha R 1)
    | 1, 6 => -(tri1Alpha R 2) | 1, 7 => -(tri1Alpha R 3)
    | 2, 4 => -(tri1Beta R 0) | 2, 5 => -(tri1Beta R 1)
    | 2, 6 => -(tri1Beta R 2) | 2, 7 => -(tri1Beta R 3)
    | 0, 4 => tri1Gamma R 0 | 0, 5 => tri1Gamma R 1
    | 0, 6 => tri1Gamma R 2 | 0, 7 => tri1Gamma R 3
    | _, _ => 0
  have hstep : ∀ (u : Fin 8 → D.Carrier) (b : Fin 8),
      (∑ c : Fin 8, actV D withPin (δ c b) (u c)) =
        if b.1 = 1 then actV D withPin (yP R) (u 0)
        else if b.1 = 2 then -(actV D withPin (xP R) (u 0))
        else if b.1 = 3 then actV D withPin (ah0 R) (u 0) +
            actV D withPin (ah1 R * xR R) (u 1) + actV D withPin (ah1 R * yR R) (u 2)
        else if b.1 = 4 then actV D withPin (ac R 0) (u 3)
        else if b.1 = 5 then actV D withPin (ac R 1) (u 3)
        else if b.1 = 6 then actV D withPin (ac R 2) (u 3)
        else if b.1 = 7 then actV D withPin (ac R 3) (u 3)
        else 0 := fun u b ↦ by
    fin_cases b <;>
      simp [δ, Fin.sum_univ_eight, actV_zero, actV_neg, D,
        graphAct_tri1Alpha, graphAct_tri1Beta, graphAct_tri1Gamma]
  have hproj3 : ∀ (a b c : D.Carrier), D.projV 3
      (actV D withPin (ah0 R) a + actV D withPin (ah1 R * xR R) b +
        actV D withPin (ah1 R * yR R) c) =
      actV D withPin (ah0 R) a + actV D withPin (ah1 R * xR R) b +
        actV D withPin (ah1 R * yR R) c := fun a b c ↦ by
    rw [map_add, map_add]
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (actV_projV_of_hasSpec D (HasSpec.ofLabel R .h0 rfl) a)
      (actV_projV_of_hasSpec D ((c0_h1 R).mul (c0_xR R)).spec b))
      (actV_projV_of_hasSpec D ((c0_h1 R).mul (c0_yR R)).spec c)
  have heval3_0 : ∀ (a b c : D.Carrier),
      ((actV D withPin (ah0 R) a + actV D withPin (ah1 R * xR R) b +
        actV D withPin (ah1 R * yR R) c) 3).1 =
      graphAct10 R n .h0 rfl (a 0).2 +
        graphAct00 R n (.kron 1 true) rfl (graphAct00 R n .h1 rfl (b 1).1) +
        graphAct00 R n (.kron 1 false) rfl (graphAct00 R n .h1 rfl (c 1).1) := fun a b c ↦ by
    dsimp only [D]
    simp only [Pi.add_apply, Prod.fst_add, actV_mul,
      graphAct_pA_10 (l := .h0) rfl rfl, graphAct_pA_00 (l := .h1) rfl rfl,
      graphAct_pA_00 (l := .kron 1 true) rfl rfl, graphAct_pA_00 (l := .kron 1 false) rfl rfl]
  have heval3_1 : ∀ (a b c : D.Carrier),
      ((actV D withPin (ah0 R) a + actV D withPin (ah1 R * xR R) b +
        actV D withPin (ah1 R * yR R) c) 3).2 =
      graphAct11 R n (.kron 1 true) rfl (graphAct11 R n .h1 rfl (b 1).2) +
        graphAct11 R n (.kron 1 false) rfl (graphAct11 R n .h1 rfl (c 1).2) := fun a b c ↦ by
    dsimp only [D]
    simp only [Pi.add_apply, Prod.snd_add, actV_mul,
      graphAct_pA_10 (l := .h0) rfl rfl, graphAct_pA_00 (l := .h1) rfl rfl,
      graphAct_pA_00 (l := .kron 1 true) rfl rfl, graphAct_pA_00 (l := .kron 1 false) rfl rfl,
      zero_add]
  by_cases hp0 : p = -2
  · subst hp0
    have h02 : (z 0 0).2 = 0 := snd_eq_zero_of_mem_degSub_zero (by simpa using (hz 0).1) 0
    have h01 : (z 0 0).1 = 0 := by
      rcases n with _ | _
      · have h : actV D withPin (yP R) (z 0) = 0 := by simpa using (hstep z 1).symm.trans (hdz 1)
        have e1 := congrArg (fun c : D.Carrier ↦ (c 1).1 1) h
        dsimp only [D] at e1; rw [graphAct_pA_00 (l := .kron 0 false) rfl rfl] at e1
        funext i; fin_cases i; simpa [graphAct00, polyMulY] using e1
      · exact funext fun i ↦ (Nat.not_lt_zero i.1 i.2).elim
    have hz_all : ∀ a : Fin 8, z a = 0 := fun a ↦ by
      fin_cases a
      · exact carrier_eq_of_projV (hz 0).2 (map_zero _) (Prod.ext h01 h02)
      all_goals exact eq_zero_of_mem_degSub_of_ne (hz _).1 (by simp) (by simp)
    refine ⟨0, fun _ ↦ ⟨zero_mem _, map_zero _⟩, fun b ↦ (hstep 0 b).trans ?_⟩
    fin_cases b <;> simp [hz_all, actV]
  by_cases hp1 : p = -1
  · subst hp1
    have h01 : (z 0 0).1 = 0 := fst_eq_zero_of_mem_degSub_one (by simpa using (hz 0).1) 0
    have h12 : (z 1 1).2 = 0 := snd_eq_zero_of_mem_degSub_zero (by simpa using (hz 1).1) 1
    have h22 : (z 2 1).2 = 0 := snd_eq_zero_of_mem_degSub_zero (by simpa using (hz 2).1) 1
    have e1 : graphAct11 R n (.kron 0 false) rfl (z 0 0).2 = 0 := by
      have h : actV D withPin (yP R) (z 0) = 0 := by simpa using (hstep z 1).symm.trans (hdz 1)
      have := congrArg (fun c : D.Carrier ↦ (c 1).2) h
      dsimp only [D] at this; rwa [graphAct_pA_00 (l := .kron 0 false) rfl rfl] at this
    have e2 : graphAct11 R n (.kron 0 true) rfl (z 0 0).2 = 0 := by
      have h : -(actV D withPin (xP R) (z 0)) = 0 := by simpa using (hstep z 2).symm.trans (hdz 2)
      have := congrArg (fun c : D.Carrier ↦ (c 1).2) (neg_eq_zero.mp h)
      dsimp only [D] at this; rwa [graphAct_pA_00 (l := .kron 0 true) rfl rfl] at this
    have e3 : graphAct10 R n .h0 rfl (z 0 0).2 +
        graphAct00 R n (.kron 1 true) rfl (graphAct00 R n .h1 rfl (z 1 1).1) +
        graphAct00 R n (.kron 1 false) rfl (graphAct00 R n .h1 rfl (z 2 1).1) = 0 := by
      have h : actV D withPin (ah0 R) (z 0) + actV D withPin (ah1 R * xR R) (z 1) +
          actV D withPin (ah1 R * yR R) (z 2) = 0 := by simpa using (hstep z 3).symm.trans (hdz 3)
      rw [← heval3_0 (z 0) (z 1) (z 2), h]; rfl
    have hsol : (z 0 0).2 = 0 ∧ ∃ w0 : Fin (graphDim0 n 0) → R,
        graphAct00 R n (.kron 0 false) rfl w0 = (z 1 1).1 ∧
        -(graphAct00 R n (.kron 0 true) rfl w0) = (z 2 1).1 := by
      rcases n with _ | _ | _ | m
      · have c0 := congrFun e3 0; have c1 := congrFun e3 1; have c2 := congrFun e3 2
        simp [graphAct10, graphAct00, mkLM, graphDim0, r1Dim0_2, r1Dim0_3] at c0 c1 c2
        refine ⟨snd_zero_of_dim1 (n := 0) (v := 0) rfl _, fun _ ↦ (z 1 1).1 1,
          funext fun j ↦ by fin_cases j <;> simp [graphAct00, polyMulY, c0],
          funext fun j ↦ by
            fin_cases j
            · change -(z 1 1).1 1 = (z 2 1).1 0; exact (eq_neg_of_add_eq_zero_right c1).symm
            · simp [graphAct00, polyMulX, c2]⟩
      · have c0 := congrFun e3 0; have c1 := congrFun e3 1
        simp [graphAct10, graphAct00, mkLM] at c0 c1
        refine ⟨snd_zero_of_dim1 (n := 1) (v := 0) rfl _, 0,
          funext fun j ↦ by fin_cases j; simp [c0],
          funext fun j ↦ by fin_cases j; simp [c1]⟩
      · have c0 := congrFun e3 0; simp [graphAct10, graphAct00, mkLM] at c0
        refine ⟨funext fun i ↦ by fin_cases i; exact c0, 0,
          by rw [map_zero]; exact (fst_zero_of_dim0 (n := 2) (v := 1) rfl _).symm,
          by rw [map_zero, neg_zero]; exact (fst_zero_of_dim0 (n := 2) (v := 1) rfl _).symm⟩
      · refine ⟨funext fun i ↦ ?_, 0,
          by rw [map_zero]; exact (fst_zero_of_dim0 (n := m + 3) (v := 1) rfl _).symm,
          by rw [map_zero, neg_zero]; exact (fst_zero_of_dim0 (n := m + 3) (v := 1) rfl _).symm⟩
        rcases i with ⟨_ | k, hk⟩
        · exact congrFun e2 0
        · have hk' : k + 1 < m + 2 := hk
          exact congrFun e1 ⟨k, by dsimp [graphDim1]; omega⟩
    obtain ⟨h02, w0, hw0_1, hw0_2⟩ := hsol
    have hz0 : z 0 = 0 := carrier_eq_of_projV (hz 0).2 (map_zero _) (Prod.ext h01 h02)
    have hz_hi : ∀ a : Fin 8, 3 ≤ a.1 → z a = 0 := fun a ha ↦ by
      fin_cases a <;> try (dsimp at ha; omega)
      all_goals exact eq_zero_of_mem_degSub_of_ne (hz _).1 (by simp) (by simp)
    let w : Fin 8 → D.Carrier := ![putV D 0 w0 0, 0, 0, 0, 0, 0, 0, 0]
    refine ⟨w, fun a ↦ ?_, fun b ↦ (hstep w b).trans ?_⟩
    · fin_cases a
      · exact ⟨putV_mem_degSub_zero D 0 w0, projV_putV D 0 w0 0⟩
      all_goals exact ⟨zero_mem _, map_zero _⟩
    · fin_cases b
      · simpa using hz0.symm
      · simp only [Fin.val_mk, ↓reduceIte, w, Matrix.cons_val_zero]
        refine carrier_eq_of_projV (v := 1) (actV_projV_of_hasSpec D (c0_yP R).spec _) (hz 1).2 ?_
        dsimp only [D]; rw [graphAct_pA_00 (l := .kron 0 false) rfl rfl, putV_self]
        exact Prod.ext hw0_1 (by simp [h12])
      · simp only [Fin.val_mk, Nat.reduceEqDiff, ↓reduceIte, w, Matrix.cons_val_zero]
        refine carrier_eq_of_projV (v := 1)
          ((map_neg _ _).trans (congrArg (-·) (actV_projV_of_hasSpec D (c0_xP R).spec _))) (hz 2).2 ?_
        dsimp only [D]; rw [Pi.neg_apply, graphAct_pA_00 (l := .kron 0 true) rfl rfl, putV_self]
        exact Prod.ext hw0_2 (by simp [h22])
      · simp only [Fin.val_mk, Nat.reduceEqDiff, ↓reduceIte, w]
        refine carrier_eq_of_projV (v := 3) (hproj3 _ _ _) (hz 3).2 ?_
        change ((actV D withPin (ah0 R) (putV D 0 w0 0) + actV D withPin (ah1 R * xR R) 0 +
          actV D withPin (ah1 R * yR R) 0) 3) = z 3 3
        rw [hz_hi 3 (by decide)]
        refine Prod.ext ?_ ?_
        · rw [heval3_0]; simp [putV_self]
        · rw [heval3_1]; simp
      · simp [w, actV, hz_hi 4 (by decide)]
      · simp [w, actV, hz_hi 5 (by decide)]
      · simp [w, actV, hz_hi 6 (by decide)]
      · simp [w, actV, hz_hi 7 (by decide)]
  by_cases hp2 : p = 0
  · subst hp2
    have hz0 : z 0 = 0 := eq_zero_of_mem_degSub_of_ne (hz 0).1 (by simp) (by simp)
    have hz4 : z 4 = 0 := eq_zero_of_mem_degSub_of_ne (hz 4).1 (by simp) (by simp)
    have hz5 : z 5 = 0 := eq_zero_of_mem_degSub_of_ne (hz 5).1 (by simp) (by simp)
    have hz6 : z 6 = 0 := eq_zero_of_mem_degSub_of_ne (hz 6).1 (by simp) (by simp)
    have hz7 : z 7 = 0 := eq_zero_of_mem_degSub_of_ne (hz 7).1 (by simp) (by simp)
    have h11 : (z 1 1).1 = 0 := fst_eq_zero_of_mem_degSub_one (by simpa using (hz 1).1) 1
    have h21 : (z 2 1).1 = 0 := fst_eq_zero_of_mem_degSub_one (by simpa using (hz 2).1) 1
    have h32 : (z 3 3).2 = 0 := snd_eq_zero_of_mem_degSub_zero (by simpa using (hz 3).1) 3
    have e3 : graphAct11 R n (.kron 1 true) rfl (graphAct11 R n .h1 rfl (z 1 1).2) +
        graphAct11 R n (.kron 1 false) rfl (graphAct11 R n .h1 rfl (z 2 1).2) = 0 := by
      have h : actV D withPin (ah0 R) (z 0) + actV D withPin (ah1 R * xR R) (z 1) +
          actV D withPin (ah1 R * yR R) (z 2) = 0 := by simpa using (hstep z 3).symm.trans (hdz 3)
      rw [← heval3_1 (z 0) (z 1) (z 2), h]; rfl
    have ec (k : Fin 4) : (z 3 3).1 ⟨r1Dim0_3 n + k.1, r1Dim0_3_add_lt n k.1 k.2⟩ = 0 := by
      fin_cases k
      · have h : actV D withPin (ac R 0) (z 3) = 0 := by simpa using (hstep z 4).symm.trans (hdz 4)
        have := congrArg (fun c : D.Carrier ↦ (c 4).1 0) h
        dsimp only [D] at this; rwa [graphAct_ac 0] at this
      · have h : actV D withPin (ac R 1) (z 3) = 0 := by simpa using (hstep z 5).symm.trans (hdz 5)
        have := congrArg (fun c : D.Carrier ↦ (c 4).1 0) h
        dsimp only [D] at this; rwa [graphAct_ac 1] at this
      · have h : actV D withPin (ac R 2) (z 3) = 0 := by simpa using (hstep z 6).symm.trans (hdz 6)
        have := congrArg (fun c : D.Carrier ↦ (c 4).1 0) h
        dsimp only [D] at this; rwa [graphAct_ac 2] at this
      · have h : actV D withPin (ac R 3) (z 3) = 0 := by simpa using (hstep z 7).symm.trans (hdz 7)
        have := congrArg (fun c : D.Carrier ↦ (c 4).1 0) h
        dsimp only [D] at this; rwa [graphAct_ac 3] at this
    have hsol : ∃ (w0 : Fin (graphDim1 n 0) → R) (w1 w2 : Fin (graphDim0 n 1) → R),
        graphAct11 R n (.kron 0 false) rfl w0 = (z 1 1).2 ∧
        -(graphAct11 R n (.kron 0 true) rfl w0) = (z 2 1).2 ∧
        graphAct10 R n .h0 rfl w0 +
          graphAct00 R n (.kron 1 true) rfl (graphAct00 R n .h1 rfl w1) +
          graphAct00 R n (.kron 1 false) rfl (graphAct00 R n .h1 rfl w2) = (z 3 3).1 := by
      rcases n with _ | _ | _ | m
      · refine ⟨0, ![(z 3 3).1 0, (z 3 3).1 1], ![0, (z 3 3).1 2],
          funext fun i ↦ (Nat.not_lt_zero i.1 i.2).elim,
          funext fun i ↦ (Nat.not_lt_zero i.1 i.2).elim, funext fun j ↦ ?_⟩
        fin_cases j
        · simp [graphAct10, graphAct00, mkLM]
        · simp [graphAct10, graphAct00, mkLM]
        · simp [graphAct10, graphAct00, mkLM]; rfl
        · simpa [graphAct10, graphAct00, mkLM, r1Dim0_3] using (ec 0).symm
        · simpa [graphAct10, graphAct00, mkLM, r1Dim0_3] using (ec 1).symm
        · simpa [graphAct10, graphAct00, mkLM, r1Dim0_3] using (ec 2).symm
        · simpa [graphAct10, graphAct00, mkLM, r1Dim0_3] using (ec 3).symm
      · refine ⟨0, fun _ ↦ (z 3 3).1 0, fun _ ↦ (z 3 3).1 1,
          funext fun i ↦ (Nat.not_lt_zero i.1 i.2).elim,
          funext fun i ↦ (Nat.not_lt_zero i.1 i.2).elim, funext fun j ↦ ?_⟩
        fin_cases j
        · simp [graphAct10, graphAct00, mkLM]
        · simp [graphAct10, graphAct00, mkLM]
        · simpa [graphAct10, graphAct00, mkLM, r1Dim0_3] using (ec 0).symm
        · simpa [graphAct10, graphAct00, mkLM, r1Dim0_3] using (ec 1).symm
        · simpa [graphAct10, graphAct00, mkLM, r1Dim0_3] using (ec 2).symm
        · simpa [graphAct10, graphAct00, mkLM, r1Dim0_3] using (ec 3).symm
      · refine ⟨fun _ ↦ (z 3 3).1 0, 0, 0,
          funext fun i ↦ (Nat.not_lt_zero i.1 i.2).elim,
          funext fun i ↦ (Nat.not_lt_zero i.1 i.2).elim, funext fun j ↦ ?_⟩
        fin_cases j
        · simp [graphAct10, graphAct00, mkLM]
        · simpa [graphAct10, graphAct00, mkLM, r1Dim0_3] using (ec 0).symm
        · simpa [graphAct10, graphAct00, mkLM, r1Dim0_3] using (ec 1).symm
        · simpa [graphAct10, graphAct00, mkLM, r1Dim0_3] using (ec 2).symm
        · simpa [graphAct10, graphAct00, mkLM, r1Dim0_3] using (ec 3).symm
      · let w0 : Fin (m + 2) → R := fun ⟨i, hi⟩ ↦
          match i, hi with
          | 0, _ => -((z 2 1).2 0)
          | k + 1, hk => (z 1 1).2 ⟨k, by change k < m + 1; change k + 1 < m + 2 at hk; omega⟩
        refine ⟨w0, 0, 0, funext fun i ↦ rfl, funext fun i ↦ ?_, funext fun j ↦ ?_⟩
        · rcases i with ⟨_ | k, hk⟩
          · dsimp [graphAct11, dualMulX, w0]; exact neg_neg _
          · dsimp [graphAct11, dualMulX, w0]
            have := congrFun e3 ⟨k, by dsimp [graphDim1] at hk ⊢; omega⟩
            dsimp [graphAct11, dualMulX, dualMulY] at this
            exact (eq_neg_of_add_eq_zero_right this).symm
        · fin_cases j <;> simp [graphAct10, graphAct00, mkLM]
          · exact (ec 0).symm
          · exact (ec 1).symm
          · exact (ec 2).symm
          · exact (ec 3).symm
    obtain ⟨w0, w1, w2, hw0_1, hw0_2, hw3⟩ := hsol
    let w : Fin 8 → D.Carrier := ![putV D 0 0 w0, putV D 1 w1 0, putV D 1 w2 0, 0, 0, 0, 0, 0]
    refine ⟨w, fun a ↦ ?_, fun b ↦ (hstep w b).trans ?_⟩
    · fin_cases a
      · exact ⟨putV_mem_degSub_one D 0 w0, projV_putV D 0 0 w0⟩
      · exact ⟨putV_mem_degSub_zero D 1 w1, projV_putV D 1 w1 0⟩
      · exact ⟨putV_mem_degSub_zero D 1 w2, projV_putV D 1 w2 0⟩
      all_goals exact ⟨zero_mem _, map_zero _⟩
    · fin_cases b
      · simpa using hz0.symm
      · simp only [Fin.val_mk, ↓reduceIte, w, Matrix.cons_val_zero]
        refine carrier_eq_of_projV (v := 1) (actV_projV_of_hasSpec D (c0_yP R).spec _) (hz 1).2 ?_
        dsimp only [D]; rw [graphAct_pA_00 (l := .kron 0 false) rfl rfl, putV_self]
        exact Prod.ext (by simp [h11]) hw0_1
      · simp only [Fin.val_mk, Nat.reduceEqDiff, ↓reduceIte, w, Matrix.cons_val_zero]
        refine carrier_eq_of_projV (v := 1)
          ((map_neg _ _).trans (congrArg (-·) (actV_projV_of_hasSpec D (c0_xP R).spec _))) (hz 2).2 ?_
        dsimp only [D]; rw [Pi.neg_apply, graphAct_pA_00 (l := .kron 0 true) rfl rfl, putV_self]
        exact Prod.ext (by simp [h21]) hw0_2
      · simp only [Fin.val_mk, Nat.reduceEqDiff, ↓reduceIte, w]
        refine carrier_eq_of_projV (v := 3) (hproj3 _ _ _) (hz 3).2 ?_
        change ((actV D withPin (ah0 R) (putV D 0 0 w0) + actV D withPin (ah1 R * xR R) (putV D 1 w1 0) +
          actV D withPin (ah1 R * yR R) (putV D 1 w2 0)) 3) = z 3 3
        refine Prod.ext ?_ ?_
        · rw [heval3_0]; simpa [putV_self] using hw3
        · rw [heval3_1]; simp [putV_self, h32]
      · simp [w, actV, hz4]
      · simp [w, actV, hz5]
      · simp [w, actV, hz6]
      · simp [w, actV, hz7]
  by_cases hp3 : p = 1
  · subst hp3
    have hz0 : z 0 = 0 := eq_zero_of_mem_degSub_of_ne (hz 0).1 (by simp) (by simp)
    have hz1 : z 1 = 0 := eq_zero_of_mem_degSub_of_ne (hz 1).1 (by simp) (by simp)
    have hz2 : z 2 = 0 := eq_zero_of_mem_degSub_of_ne (hz 2).1 (by simp) (by simp)
    have h31 : (z 3 3).1 = 0 := fst_eq_zero_of_mem_degSub_one (by simpa using (hz 3).1) 3
    have hw1_ex : ∃ w1 : Fin (graphDim1 n 1) → R,
        graphAct11 R n (.kron 1 true) rfl (graphAct11 R n .h1 rfl w1) = (z 3 3).2 := by
      rcases n with _ | _ | _ | m
      · exact ⟨0, funext fun i ↦ (Nat.not_lt_zero i.1 i.2).elim⟩
      · exact ⟨0, funext fun i ↦ (Nat.not_lt_zero i.1 i.2).elim⟩
      · exact ⟨0, funext fun i ↦ (Nat.not_lt_zero i.1 i.2).elim⟩
      · exact ⟨fun i ↦ if h : i.1 < m then (z 3 3).2 ⟨i.1, h⟩ else 0,
          funext fun j ↦ by simp [graphAct11, dualMulX, j.2]⟩
    obtain ⟨w1, hw1⟩ := hw1_ex
    let w3 : Fin (graphDim0 n 3) → R := fun j ↦
      if j.1 = r1Dim0_3 n then (z 4 4).1 0
      else if j.1 = r1Dim0_3 n + 1 then (z 5 4).1 0
      else if j.1 = r1Dim0_3 n + 2 then (z 6 4).1 0
      else if j.1 = r1Dim0_3 n + 3 then (z 7 4).1 0
      else 0
    let w : Fin 8 → D.Carrier := ![0, putV D 1 0 w1, 0, putV D 3 w3 0, 0, 0, 0, 0]
    refine ⟨w, fun a ↦ ?_, fun b ↦ (hstep w b).trans ?_⟩
    · fin_cases a
      · exact ⟨zero_mem _, map_zero _⟩
      · exact ⟨putV_mem_degSub_one D 1 w1, projV_putV D 1 0 w1⟩
      · exact ⟨zero_mem _, map_zero _⟩
      · exact ⟨putV_mem_degSub_zero D 3 w3, projV_putV D 3 w3 0⟩
      all_goals exact ⟨zero_mem _, map_zero _⟩
    · fin_cases b
      · simpa using hz0.symm
      · simp [w, actV, hz1]
      · simp [w, actV, hz2]
      · simp only [Fin.val_mk, Nat.reduceEqDiff, ↓reduceIte, w]
        refine carrier_eq_of_projV (v := 3) (hproj3 _ _ _) (hz 3).2 ?_
        change ((actV D withPin (ah0 R) 0 + actV D withPin (ah1 R * xR R) (putV D 1 0 w1) +
          actV D withPin (ah1 R * yR R) 0) 3) = z 3 3
        refine Prod.ext ?_ ?_
        · rw [heval3_0]; simp [putV_self, h31]
        · rw [heval3_1]; simp [putV_self, hw1]
      · simp only [Fin.val_mk, Nat.reduceEqDiff, ↓reduceIte, w]
        refine carrier_eq_of_projV (v := 4) (actV_projV_of_hasSpec D (c0_ac R 0).spec _) (hz 4).2 ?_
        change actV (graphRaw R n) withPin (ac R 0) (putV D 3 w3 0) 4 = z 4 4
        rw [graphAct_ac 0, putV_self]
        exact Prod.ext (funext fun i ↦ by fin_cases i; simp [w3]) (funext fun i ↦ (Nat.not_lt_zero i.1 i.2).elim)
      · simp only [Fin.val_mk, Nat.reduceEqDiff, ↓reduceIte, w]
        refine carrier_eq_of_projV (v := 4) (actV_projV_of_hasSpec D (c0_ac R 1).spec _) (hz 5).2 ?_
        change actV (graphRaw R n) withPin (ac R 1) (putV D 3 w3 0) 4 = z 5 4
        rw [graphAct_ac 1, putV_self]
        exact Prod.ext (funext fun i ↦ by fin_cases i; simp [w3]) (funext fun i ↦ (Nat.not_lt_zero i.1 i.2).elim)
      · simp only [Fin.val_mk, Nat.reduceEqDiff, ↓reduceIte, w]
        refine carrier_eq_of_projV (v := 4) (actV_projV_of_hasSpec D (c0_ac R 2).spec _) (hz 6).2 ?_
        change actV (graphRaw R n) withPin (ac R 2) (putV D 3 w3 0) 4 = z 6 4
        rw [graphAct_ac 2, putV_self]
        exact Prod.ext (funext fun i ↦ by fin_cases i; simp [w3]) (funext fun i ↦ (Nat.not_lt_zero i.1 i.2).elim)
      · simp only [Fin.val_mk, Nat.reduceEqDiff, ↓reduceIte, w]
        refine carrier_eq_of_projV (v := 4) (actV_projV_of_hasSpec D (c0_ac R 3).spec _) (hz 7).2 ?_
        change actV (graphRaw R n) withPin (ac R 3) (putV D 3 w3 0) 4 = z 7 4
        rw [graphAct_ac 3, putV_self]
        exact Prod.ext (funext fun i ↦ by fin_cases i; simp [w3]) (funext fun i ↦ (Nat.not_lt_zero i.1 i.2).elim)
  · have hz_all : ∀ a : Fin 8, z a = 0 := fun a ↦ by
      fin_cases a
      · exact eq_zero_of_mem_degSub_of_ne (hz 0).1 (by simp; omega) (by simp; omega)
      · exact eq_zero_of_mem_degSub_of_ne (hz 1).1 (by simp; omega) (by simp; omega)
      · exact eq_zero_of_mem_degSub_of_ne (hz 2).1 (by simp; omega) (by simp; omega)
      · exact eq_zero_of_mem_degSub_of_ne (hz 3).1 (by simp; omega) (by simp; omega)
      · exact graphRaw_deg0_eq_zero 4 rfl (by simp; omega) (hz 4).1 (hz 4).2
      · exact graphRaw_deg0_eq_zero 4 rfl (by simp; omega) (hz 5).1 (hz 5).2
      · exact graphRaw_deg0_eq_zero 4 rfl (by simp; omega) (hz 6).1 (hz 6).2
      · exact graphRaw_deg0_eq_zero 4 rfl (by simp; omega) (hz 7).1 (hz 7).2
    refine ⟨0, fun _ ↦ ⟨zero_mem _, map_zero _⟩, fun b ↦ (hstep 0 b).trans ?_⟩
    fin_cases b <;> simp [hz_all, actV]

private def tri2_0OutSum {R : Type} [CommRing R] (n : ℕ) (u : Fin 12 → R) (j : Fin (n + 3)) : R :=
  (if j.1 = n then -(u 1) else 0) +
  (if j.1 = n + 1 then -(u 2) else 0) +
  (if j.1 = n + 2 then -(u 3) else 0) +
  (if j.1 = 0 then u 4 else 0) +
  (if j.1 = 1 then u 5 else 0) +
  (if j.1 = 2 then u 6 else 0)

set_option maxHeartbeats 800000 in
/-- Test 7 (`tri2_0`): `L_n` has acyclic `twistHomCx` for every `n : ℕ`. -/
theorem graphRaw_tri2_0_acyclic (n : ℕ) :
    letI : Quiver.{0} (Fin 8) := p1DiagQuiver withPin
    (twistHomCx ((graphRaw R n).toDGMod withPin (graphRaw_closed R withPin n))
      (p1TestTri2_0 R withPin)).Acyclic := by
  set D := graphRaw R n
  unfold p1TestTri2_0
  refine zeroDiff_mkP1Test_acyclic D (graphRaw_closed R withPin n) _ _ _ _ _ _ _ fun p z hz hdz ↦ ?_
  let δ (c b : Fin 12) : pathAlgebra R (P1V withPin) :=
    if c.1 = 0 ∧ b.1 = 11 then ar2 R
    else if c.1 = 0 then tri2_0In R b.1
    else if b.1 = 11 then tri2_0Out R c.1
    else 0
  have hstep0 (u : Fin 12 → D.Carrier) : (∑ c : Fin 12, actV D withPin (δ c 0) (u c)) = 0 :=
    Finset.sum_eq_zero fun c _ ↦ by
      dsimp only [δ]; by_cases hc : c.1 = 0 <;> simp [hc, tri2_0In, actV_zero]
  have hstep_mid (u : Fin 12 → D.Carrier) (b : Fin 12) (hb0 : b.1 ≠ 0) (hb11 : b.1 ≠ 11) :
      (∑ c : Fin 12, actV D withPin (δ c b) (u c)) = actV D withPin (tri2_0In R b.1) (u 0) := by
    rw [Finset.sum_eq_single 0]
    · dsimp only [δ]; simp [hb11]
    · intro c _ hc; dsimp only [δ]
      simp [hc, hb11, actV_zero]
    · intro h; exact absurd (Finset.mem_univ 0) h
  have hstep11 (u : Fin 12 → D.Carrier) :
      (∑ c : Fin 12, actV D withPin (δ c 11) (u c)) =
        actV D withPin (ar2 R) (u 0) +
        actV D withPin (tri2_0Out R 1) (u 1) +
        actV D withPin (tri2_0Out R 2) (u 2) +
        actV D withPin (tri2_0Out R 3) (u 3) +
        actV D withPin (tri2_0Out R 4) (u 4) +
        actV D withPin (tri2_0Out R 5) (u 5) +
        actV D withPin (tri2_0Out R 6) (u 6) := by
    have hcongr : ∑ c : Fin 12, actV D withPin (δ c 11) (u c) =
        ∑ c : Fin 12,
          ((if c = 0 then actV D withPin (ar2 R) (u 0) else 0) +
           (if c = 1 then actV D withPin (tri2_0Out R 1) (u 1) else 0) +
           (if c = 2 then actV D withPin (tri2_0Out R 2) (u 2) else 0) +
           (if c = 3 then actV D withPin (tri2_0Out R 3) (u 3) else 0) +
           (if c = 4 then actV D withPin (tri2_0Out R 4) (u 4) else 0) +
           (if c = 5 then actV D withPin (tri2_0Out R 5) (u 5) else 0) +
           (if c = 6 then actV D withPin (tri2_0Out R 6) (u 6) else 0)) :=
      Finset.sum_congr rfl fun c _ ↦ by
        fin_cases c <;>
          simp [δ, tri2_0Out, actV_neg, actV_mul, D, graphAct_aV, actV_zero]
    rw [hcongr]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have heval11 (u : Fin 12 → D.Carrier) :
      ((∑ c : Fin 12, actV D withPin (δ c 11) (u c)) 6).1 =
        fun j ↦ graphAct10 R n .rel2 rfl (u 0 3).2 j + tri2_0OutSum n (fun k ↦ (u k 4).1 0) j := by
    rw [hstep11]; dsimp only [D]
    funext j
    simp only [Pi.add_apply, Prod.fst_add, tri2_0Out, graphAct_pA_10 (l := .rel2) rfl rfl,
      graphAct_t_aq0, graphAct_t_aq1, tri2_0OutSum]
    dsimp [Fin.val_zero, Fin.val_one, Fin.val_two]; ring
  have hproj11 (u : Fin 12 → D.Carrier) :
      D.projV 6 (∑ c : Fin 12, actV D withPin (δ c 11) (u c)) =
        ∑ c : Fin 12, actV D withPin (δ c 11) (u c) := by
    rw [hstep11]
    simp only [map_add]
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
        (actV_projV_of_hasSpec D (HasSpec.ofLabel R .rel2 rfl) _)
        (actV_projV_of_hasSpec D (c0_tri2_0Out R 1).spec _))
        (actV_projV_of_hasSpec D (c0_tri2_0Out R 2).spec _))
        (actV_projV_of_hasSpec D (c0_tri2_0Out R 3).spec _))
        (actV_projV_of_hasSpec D (c0_tri2_0Out R 4).spec _))
        (actV_projV_of_hasSpec D (c0_tri2_0Out R 5).spec _))
        (actV_projV_of_hasSpec D (c0_tri2_0Out R 6).spec _)
  by_cases hp0 : p = -2
  · subst hp0
    have h02 : (z 0 3).2 = 0 := snd_eq_zero_of_mem_degSub_zero (by simpa using (hz 0).1) 3
    have hmid_eq (b : Fin 12) (hb0 : b.1 ≠ 0) (hb11 : b.1 ≠ 11) :
        actV D withPin (tri2_0In R b.1) (z 0) = 0 := (hstep_mid z b hb0 hb11).symm.trans (hdz b)
    have h01 : (z 0 3).1 = 0 := by
      have ec (k : Fin 4) : (z 0 3).1 ⟨r1Dim0_3 n + k.1, r1Dim0_3_add_lt n k.1 k.2⟩ = 0 := by
        fin_cases k
        · have h := hmid_eq 7 (by decide) (by decide)
          change actV (graphRaw R n) withPin (ac R 0) (z 0) = 0 at h
          have := congrArg (fun c : (graphRaw R n).Carrier ↦ (c 4).1 0) h
          rwa [graphAct_ac 0] at this
        · have h := hmid_eq 8 (by decide) (by decide)
          change actV (graphRaw R n) withPin (ac R 1) (z 0) = 0 at h
          have := congrArg (fun c : (graphRaw R n).Carrier ↦ (c 4).1 0) h
          rwa [graphAct_ac 1] at this
        · have h := hmid_eq 9 (by decide) (by decide)
          change actV (graphRaw R n) withPin (ac R 2) (z 0) = 0 at h
          have := congrArg (fun c : (graphRaw R n).Carrier ↦ (c 4).1 0) h
          rwa [graphAct_ac 2] at this
        · have h := hmid_eq 10 (by decide) (by decide)
          change actV (graphRaw R n) withPin (ac R 3) (z 0) = 0 at h
          have := congrArg (fun c : (graphRaw R n).Carrier ↦ (c 4).1 0) h
          rwa [graphAct_ac 3] at this
      have ea0 : graphAct00 R n (.abv 0 0) rfl (z 0 3).1 0 = 0 := by
        have h := hmid_eq 1 (by decide) (by decide)
        change actV (graphRaw R n) withPin (aa R 0) (z 0) = 0 at h
        have := congrArg (fun c : (graphRaw R n).Carrier ↦ (c 4).1 0) h
        rwa [graphAct_pA_00 (l := .abv 0 0) rfl rfl] at this
      have ea1 : graphAct00 R n (.abv 0 1) rfl (z 0 3).1 0 = 0 := by
        have h := hmid_eq 2 (by decide) (by decide)
        change actV (graphRaw R n) withPin (aa R 1) (z 0) = 0 at h
        have := congrArg (fun c : (graphRaw R n).Carrier ↦ (c 4).1 0) h
        rwa [graphAct_pA_00 (l := .abv 0 1) rfl rfl] at this
      have ea2 : graphAct00 R n (.abv 0 2) rfl (z 0 3).1 0 = 0 := by
        have h := hmid_eq 3 (by decide) (by decide)
        change actV (graphRaw R n) withPin (aa R 2) (z 0) = 0 at h
        have := congrArg (fun c : (graphRaw R n).Carrier ↦ (c 4).1 0) h
        rwa [graphAct_pA_00 (l := .abv 0 2) rfl rfl] at this
      rcases n with _ | _ | _ | m
      · funext j; fin_cases j
        · exact ea0
        · exact ea1
        · exact ea2
        · exact ec 0
        · exact ec 1
        · exact ec 2
        · exact ec 3
      · funext j; fin_cases j
        · exact ea0
        · exact ea1
        · exact ec 0
        · exact ec 1
        · exact ec 2
        · exact ec 3
      · funext j; fin_cases j
        · exact ea0
        · exact ec 0
        · exact ec 1
        · exact ec 2
        · exact ec 3
      · funext j; fin_cases j
        · exact ec 0
        · exact ec 1
        · exact ec 2
        · exact ec 3
    have hz_all : ∀ a : Fin 12, z a = 0 := fun a ↦ by
      by_cases ha0 : a.1 = 0
      · have : a = 0 := Fin.ext ha0; subst this
        exact carrier_eq_of_projV (hz 0).2 (map_zero _) (Prod.ext h01 h02)
      · exact eq_zero_of_mem_degSub_of_ne (hz a).1
          (by by_cases ha11 : a.1 = 11 <;> simp [ha0, ha11])
          (by by_cases ha11 : a.1 = 11 <;> simp [ha0, ha11])
    refine ⟨0, fun _ ↦ ⟨zero_mem _, map_zero _⟩, fun b ↦ ?_⟩
    rw [hz_all b]; exact Finset.sum_eq_zero fun c _ ↦ map_zero _
  by_cases hp1 : p = -1
  · subst hp1
    have h01 : (z 0 3).1 = 0 := fst_eq_zero_of_mem_degSub_one (by simpa using (hz 0).1) 3
    have hz11 : z 11 = 0 := eq_zero_of_mem_degSub_of_ne (hz 11).1 (by simp) (by simp)
    let u : Fin 12 → R := fun k ↦ (z k 4).1 0
    have e11 : ∀ j : Fin (n + 3), graphAct10 R n .rel2 rfl (z 0 3).2 j + tri2_0OutSum n u j = 0 :=
      fun j ↦ by
        have := congrFun (heval11 z) j
        rw [hdz 11] at this; exact this.symm
    have hsol : (z 0 3).2 = 0 ∧ ∃ w0 : Fin (graphDim0 n 3) → R,
        graphAct00 R n (.abv 0 0) rfl w0 0 = u 1 ∧
        graphAct00 R n (.abv 0 1) rfl w0 0 = u 2 ∧
        graphAct00 R n (.abv 0 2) rfl w0 0 = u 3 ∧
        graphAct00 R n (.abv 1 0) rfl w0 0 = u 4 ∧
        graphAct00 R n (.abv 1 1) rfl w0 0 = u 5 ∧
        graphAct00 R n (.abv 1 2) rfl w0 0 = u 6 ∧
        graphAct00 R n (.c 0) rfl w0 0 = u 7 ∧
        graphAct00 R n (.c 1) rfl w0 0 = u 8 ∧
        graphAct00 R n (.c 2) rfl w0 0 = u 9 ∧
        graphAct00 R n (.c 3) rfl w0 0 = u 10 := by
      rcases n with _ | _ | _ | m
      · have c0 := e11 0; have c1 := e11 1; have c2 := e11 2
        simp [graphAct10, tri2_0OutSum] at c0 c1 c2
        exact ⟨funext fun i ↦ (Nat.not_lt_zero i.1 i.2).elim, ![u 1, u 2, u 3, u 7, u 8, u 9, u 10],
          rfl, rfl, rfl,
          by simp [graphAct00, mkLM, eq_of_neg_add_zero c0],
          by simp [graphAct00, mkLM, eq_of_neg_add_zero c1],
          by simp [graphAct00, mkLM, eq_of_neg_add_zero c2],
          rfl, rfl, rfl, rfl⟩
      · have c0 := e11 0; have c1 := e11 1; have c2 := e11 2; have c3 := e11 3
        simp [graphAct10, tri2_0OutSum] at c0 c1 c2 c3
        exact ⟨funext fun i ↦ (Nat.not_lt_zero i.1 i.2).elim, ![u 1, u 2, u 7, u 8, u 9, u 10],
          rfl, rfl, by simp [graphAct00, mkLM, c3],
          by simp [graphAct00, mkLM, c0],
          by simp [graphAct00, mkLM, eq_of_neg_add_zero c1],
          by simp [graphAct00, mkLM, eq_of_neg_add_zero c2],
          rfl, rfl, rfl, rfl⟩
      · have c0 := e11 0; have c1 := e11 1; have c2 := e11 2; have c3 := e11 3; have c4 := e11 4
        simp [graphAct10, tri2_0OutSum] at c0 c1 c2 c3 c4
        exact ⟨funext fun i ↦ (Nat.not_lt_zero i.1 i.2).elim, ![u 1, u 7, u 8, u 9, u 10],
          rfl, by simp [graphAct00, mkLM, c3], by simp [graphAct00, mkLM, c4],
          by simp [graphAct00, mkLM, c0], by simp [graphAct00, mkLM, c1],
          by simp [graphAct00, mkLM, eq_of_neg_add_zero c2],
          rfl, rfl, rfl, rfl⟩
      · have cu4 : u 4 = 0 := by
          have := e11 ⟨0, by omega⟩; simp [graphAct10, tri2_0OutSum, mkLM] at this; exact this
        have cu5 : u 5 = 0 := by
          have := e11 ⟨1, by omega⟩; simp [graphAct10, tri2_0OutSum, mkLM] at this; exact this
        have cu6 : u 6 = 0 := by
          have := e11 ⟨2, by omega⟩; simp [graphAct10, tri2_0OutSum, mkLM] at this; exact this
        have cu1 : u 1 = 0 := by
          have := e11 ⟨m + 3, by omega⟩; simp [graphAct10, tri2_0OutSum, mkLM] at this; exact this
        have cu2 : u 2 = 0 := by
          have := e11 ⟨m + 4, by omega⟩
          simp [graphAct10, tri2_0OutSum, mkLM, show m + 4 ≠ 0 by omega, show m + 4 ≠ 1 by omega,
            show m + 4 ≠ 2 by omega, show m + 4 ≠ m + 3 by omega, show m + 4 ≠ m + 5 by omega,
            show ¬(3 ≤ m + 4 ∧ m + 4 ≤ m + 2) by omega] at this
          exact this
        have cu3 : u 3 = 0 := by
          have := e11 ⟨m + 5, by omega⟩
          simp [graphAct10, tri2_0OutSum, mkLM, show m + 5 ≠ 0 by omega, show m + 5 ≠ 1 by omega,
            show m + 5 ≠ 2 by omega, show m + 5 ≠ m + 3 by omega, show m + 5 ≠ m + 4 by omega,
            show ¬(3 ≤ m + 5 ∧ m + 5 ≤ m + 2) by omega] at this
          exact this
        refine ⟨funext fun r ↦ ?_, ![u 7, u 8, u 9, u 10],
          by simp [graphAct00, cu1], by simp [graphAct00, cu2], by simp [graphAct00, cu3],
          by simp [graphAct00, cu4], by simp [graphAct00, cu5], by simp [graphAct00, cu6],
          rfl, rfl, rfl, rfl⟩
        have hr : r.1 < m := r.2
        have := e11 ⟨m + 2 - r.1, by omega⟩
        simp only [graphAct10, tri2_0OutSum, mkLM, LinearMap.coe_mk, AddHom.coe_mk,
          show 3 ≤ m + 2 - r.1 ∧ m + 2 - r.1 ≤ m + 2 by omega, ↓reduceDIte,
          show m + 2 - r.1 ≠ 0 by omega, show m + 2 - r.1 ≠ 1 by omega, show m + 2 - r.1 ≠ 2 by omega,
          show m + 2 - r.1 ≠ m + 3 by omega, show m + 2 - r.1 ≠ m + 4 by omega,
          show m + 2 - r.1 ≠ m + 5 by omega, ↓reduceIte, add_zero] at this
        simpa [show (⟨m + 2 - (m + 2 - r.1), by omega⟩ : Fin m) = r from Fin.ext (by dsimp; omega)] using this
    obtain ⟨h02, w0, ha0, ha1, ha2, hb0, hb1, hb2, hc0, hc1, hc2, hc3⟩ := hsol
    have hz0 : z 0 = 0 := carrier_eq_of_projV (hz 0).2 (map_zero _) (Prod.ext h01 h02)
    let w : Fin 12 → D.Carrier := fun a ↦ if a.1 = 0 then putV D 3 w0 0 else 0
    refine ⟨w, fun a ↦ ?_, fun b ↦ ?_⟩
    · by_cases ha0 : a.1 = 0
      · simp only [ha0, ↓reduceIte, w]; exact ⟨putV_mem_degSub_zero D 3 w0, projV_putV D 3 w0 0⟩
      · simp only [ha0, ↓reduceIte, w]; exact ⟨zero_mem _, map_zero _⟩
    · by_cases hb0' : b.1 = 0
      · have : b = 0 := Fin.ext hb0'; subst this; exact (hstep0 w).trans hz0.symm
      by_cases hb11' : b.1 = 11
      · have : b = 11 := Fin.ext hb11'; subst this
        refine carrier_eq_of_projV (v := 6) (hproj11 w) (by rw [hz11, map_zero]) ?_
        rw [hz11]
        refine Prod.ext ?_ (funext fun i ↦ (Nat.not_lt_zero i.1 i.2).elim)
        rw [heval11 w]; funext j; simp [w, tri2_0OutSum, putV_self]
      · rw [hstep_mid w b hb0' hb11']
        have hbz : D.projV 4 (z b) = z b := by have h := (hz b).2; simp [hb0', hb11'] at h; exact h
        refine carrier_eq_of_projV (v := 4) (actV_projV_of_hasSpec D (c0_tri2_0In R b.1).spec _) hbz ?_
        refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ (Nat.not_lt_zero i.1 i.2).elim)
        fin_cases i
        dsimp only [D, w]; simp only [Fin.val_zero, ↓reduceIte]
        rcases b with ⟨bv, hbv⟩
        match bv with
        | 1 => rw [tri2_0In, graphAct_pA_00 (l := .abv 0 0) rfl rfl, putV_self]; exact ha0
        | 2 => rw [tri2_0In, graphAct_pA_00 (l := .abv 0 1) rfl rfl, putV_self]; exact ha1
        | 3 => rw [tri2_0In, graphAct_pA_00 (l := .abv 0 2) rfl rfl, putV_self]; exact ha2
        | 4 => rw [tri2_0In, graphAct_pA_00 (l := .abv 1 0) rfl rfl, putV_self]; exact hb0
        | 5 => rw [tri2_0In, graphAct_pA_00 (l := .abv 1 1) rfl rfl, putV_self]; exact hb1
        | 6 => rw [tri2_0In, graphAct_pA_00 (l := .abv 1 2) rfl rfl, putV_self]; exact hb2
        | 7 => rw [tri2_0In, graphAct_pA_00 (l := .c 0) rfl rfl, putV_self]; exact hc0
        | 8 => rw [tri2_0In, graphAct_pA_00 (l := .c 1) rfl rfl, putV_self]; exact hc1
        | 9 => rw [tri2_0In, graphAct_pA_00 (l := .c 2) rfl rfl, putV_self]; exact hc2
        | 10 => rw [tri2_0In, graphAct_pA_00 (l := .c 3) rfl rfl, putV_self]; exact hc3
        | 0 | 11 | _ + 12 => dsimp at *; omega
  by_cases hp2 : p = 0
  · subst hp2
    have hz0 : z 0 = 0 := eq_zero_of_mem_degSub_of_ne (hz 0).1 (by simp) (by simp)
    have hz_mid (b : Fin 12) (hb0 : b.1 ≠ 0) (hb11 : b.1 ≠ 11) : z b = 0 :=
      graphRaw_deg0_eq_zero 4 rfl (by simp [hb0, hb11]) (hz b).1
        (by have h := (hz b).2; simp [hb0, hb11] at h; exact h)
    let y : Fin (n + 3) → R := (z 11 6).1
    have hsol : ∃ (w0 : Fin (graphDim1 n 3) → R) (u : Fin 12 → R),
        ∀ j : Fin (n + 3), graphAct10 R n .rel2 rfl w0 j + tri2_0OutSum n u j = y j := by
      let u : Fin 12 → R := fun k ↦
        if k.1 = 4 then y ⟨0, by omega⟩
        else if k.1 = 5 then y ⟨1, by omega⟩
        else if k.1 = 6 then y ⟨2, by omega⟩
        else if h1 : k.1 = 1 ∧ 3 ≤ n then -(y ⟨n, by omega⟩)
        else if h2 : k.1 = 2 ∧ 3 ≤ n + 1 then -(y ⟨n + 1, by omega⟩)
        else if h3 : k.1 = 3 ∧ 3 ≤ n + 2 then -(y ⟨n + 2, by omega⟩)
        else 0
      rcases n with _ | _ | _ | m
      · refine ⟨0, u, fun j ↦ ?_⟩; fin_cases j <;> simp [graphAct10, tri2_0OutSum, u]
      · refine ⟨0, u, fun j ↦ ?_⟩; fin_cases j <;> simp [graphAct10, tri2_0OutSum, u]
      · refine ⟨0, u, fun j ↦ ?_⟩; fin_cases j <;> simp [graphAct10, tri2_0OutSum, u]
      · refine ⟨fun r ↦ y ⟨m + 2 - r.1, by omega⟩, u, fun j ↦ ?_⟩
        by_cases hj : j.1 < 3
        · rcases j with ⟨jv, hjv⟩
          interval_cases jv <;> simp [graphAct10, tri2_0OutSum, u, mkLM]
        by_cases hjm : j.1 ≤ m + 2
        · simp only [graphAct10, tri2_0OutSum, mkLM, LinearMap.coe_mk, AddHom.coe_mk,
            show 3 ≤ j.1 ∧ j.1 ≤ m + 2 by omega, ↓reduceDIte,
            show j.1 ≠ 0 by omega, show j.1 ≠ 1 by omega, show j.1 ≠ 2 by omega,
            show j.1 ≠ m + 3 by omega, show j.1 ≠ m + 4 by omega, show j.1 ≠ m + 5 by omega,
            ↓reduceIte, add_zero]
          exact congrArg y (Fin.ext (by dsimp; omega))
        · have hjv : j.1 = m + 3 ∨ j.1 = m + 4 ∨ j.1 = m + 5 := by omega
          rcases hjv with h | h | h
          · simp [graphAct10, tri2_0OutSum, u, mkLM, h, show ¬(3 ≤ m + 3 ∧ m + 3 ≤ m + 2) by omega]
            exact congrArg y (Fin.ext (by dsimp; omega))
          · simp [graphAct10, tri2_0OutSum, u, mkLM, h, show ¬(3 ≤ m + 4 ∧ m + 4 ≤ m + 2) by omega,
              show m + 4 ≠ m + 3 by omega, show m + 4 ≠ m + 5 by omega]
            exact congrArg y (Fin.ext (by dsimp; omega))
          · simp [graphAct10, tri2_0OutSum, u, mkLM, h, show ¬(3 ≤ m + 5 ∧ m + 5 ≤ m + 2) by omega,
              show m + 5 ≠ m + 3 by omega, show m + 5 ≠ m + 4 by omega]
            exact congrArg y (Fin.ext (by dsimp; omega))
    obtain ⟨w0, u, hu⟩ := hsol
    let w : Fin 12 → D.Carrier := fun a ↦
      if a.1 = 0 then putV D 3 0 w0
      else if a.1 = 11 then 0
      else putV D 4 (fun _ ↦ u a) 0
    refine ⟨w, fun a ↦ ?_, fun b ↦ ?_⟩
    · by_cases ha0 : a.1 = 0
      · simp only [ha0, ↓reduceIte, w]; exact ⟨putV_mem_degSub_one D 3 w0, projV_putV D 3 0 w0⟩
      by_cases ha11 : a.1 = 11
      · simp only [ha0, ha11, ↓reduceIte, w]; exact ⟨zero_mem _, map_zero _⟩
      · simp only [ha0, ha11, ↓reduceIte, w]
        exact ⟨putV_mem_degSub_zero D 4 _, projV_putV D 4 _ 0⟩
    · by_cases hb0' : b.1 = 0
      · have : b = 0 := Fin.ext hb0'; subst this; exact (hstep0 w).trans hz0.symm
      by_cases hb11' : b.1 = 11
      · have : b = 11 := Fin.ext hb11'; subst this
        refine carrier_eq_of_projV (v := 6) (hproj11 w) (by have h := (hz 11).2; simp at h; exact h) ?_
        refine Prod.ext ?_ (funext fun i ↦ (Nat.not_lt_zero i.1 i.2).elim)
        rw [heval11 w]; funext j
        have hw1 : (w 1 4).1 0 = u 1 := by simp [w, putV_self]
        have hw2 : (w 2 4).1 0 = u 2 := by simp [w, putV_self]
        have hw3 : (w 3 4).1 0 = u 3 := by simp [w, putV_self]
        have hw4 : (w 4 4).1 0 = u 4 := by simp [w, putV_self]
        have hw5 : (w 5 4).1 0 = u 5 := by simp [w, putV_self]
        have hw6 : (w 6 4).1 0 = u 6 := by simp [w, putV_self]
        have hw0' : (w 0 3).2 = w0 := by simp [w, putV_self]
        dsimp only [tri2_0OutSum]; rw [hw0', hw1, hw2, hw3, hw4, hw5, hw6]; exact hu j
      · rw [hstep_mid w b hb0' hb11', hz_mid b hb0' hb11']
        refine carrier_eq_of_projV (v := 4)
          (actV_projV_of_hasSpec D (c0_tri2_0In R b.1).spec _) (map_zero _) ?_
        dsimp only [w]; simp only [Fin.val_zero, ↓reduceIte]
        have hm := D.action_maps_deg withPin 1 0 (putV D 3 0 w0) (tri2_0In R b.1)
          (putV_mem_degSub_one D 3 w0) (c0_tri2_0In R b.1).spec.deg
        rw [show (1 : ℤ) + 0 = 1 from rfl] at hm
        exact Prod.ext (fst_eq_zero_of_mem_degSub_one hm 4) (funext fun i ↦ (Nat.not_lt_zero i.1 i.2).elim)
  · have hz_all : ∀ a : Fin 12, z a = 0 := fun a ↦ by
      by_cases ha0 : a.1 = 0
      · exact eq_zero_of_mem_degSub_of_ne (hz a).1 (by simp [ha0]; omega) (by simp [ha0]; omega)
      by_cases ha11 : a.1 = 11
      · exact graphRaw_deg0_eq_zero 6 rfl (by simp [ha0, ha11]; omega) (hz a).1
          (by have h := (hz a).2; simp [ha0, ha11] at h; exact h)
      · exact graphRaw_deg0_eq_zero 4 rfl (by simp [ha0, ha11]; omega) (hz a).1
          (by have h := (hz a).2; simp [ha0, ha11] at h; exact h)
    refine ⟨0, fun _ ↦ ⟨zero_mem _, map_zero _⟩, fun b ↦ ?_⟩
    rw [hz_all b]; exact Finset.sum_eq_zero fun c _ ↦ map_zero _

private def tri2_1OutSum {R : Type} [CommRing R] (n : ℕ) (u : Fin 17 → R) (j : Fin (n + 4)) : R :=
  (if j.1 = n then -(u 3) else 0) +
  (if j.1 = n + 1 then -(u 4) else 0) +
  (if j.1 = n + 2 then -(u 5) else 0) +
  (if j.1 = n + 3 then -(u 6) else 0) +
  (if j.1 = 0 then u 7 else 0) +
  (if j.1 = 1 then u 8 else 0) +
  (if j.1 = 2 then u 9 else 0) +
  (if j.1 = 3 then u 10 else 0)

set_option maxHeartbeats 1200000 in
/-- Test 8 (`tri2_1`): `L_n` has acyclic `twistHomCx` for every `n : ℕ`. -/
theorem graphRaw_tri2_1_acyclic (n : ℕ) :
    letI : Quiver.{0} (Fin 8) := p1DiagQuiver withPin
    (twistHomCx ((graphRaw R n).toDGMod withPin (graphRaw_closed R withPin n))
      (p1TestTri2_1 R withPin)).Acyclic := by
  set D := graphRaw R n
  unfold p1TestTri2_1
  refine zeroDiff_mkP1Test_acyclic D (graphRaw_closed R withPin n) _ _ _ _ _ _ _ fun p z hz hdz ↦ ?_
  have hstep0 (u : Fin 17 → D.Carrier) :
      (∑ c : Fin 17, actV D withPin (tri2_1Del R c 0) (u c)) = 0 :=
    Finset.sum_eq_zero fun c _ ↦ by simp [tri2_1Del, actV_zero]
  have hstep1 (u : Fin 17 → D.Carrier) :
      (∑ c : Fin 17, actV D withPin (tri2_1Del R c 1) (u c)) = actV D withPin (yR R) (u 0) := by
    rw [Finset.sum_eq_single 0]
    · simp [tri2_1Del]
    · intro c _ hc; simp [tri2_1Del, hc, actV_zero]
    · intro h; exact absurd (Finset.mem_univ 0) h
  have hstep2 (u : Fin 17 → D.Carrier) :
      (∑ c : Fin 17, actV D withPin (tri2_1Del R c 2) (u c)) = -(actV D withPin (xR R) (u 0)) := by
    rw [Finset.sum_eq_single 0]
    · simp [tri2_1Del, actV_neg]
    · intro c _ hc; simp [tri2_1Del, hc, actV_zero]
    · intro h; exact absurd (Finset.mem_univ 0) h
  have hstep_mid (u : Fin 17 → D.Carrier) (b : Fin 17) (hb : 3 ≤ b.1 ∧ b.1 ≤ 15) :
      (∑ c : Fin 17, actV D withPin (tri2_1Del R c b) (u c)) =
        actV D withPin (tri2_1In0 R b.1) (u 0) +
        actV D withPin (tri2_1In1 R b.1) (u 1) +
        actV D withPin (tri2_1In2 R b.1) (u 2) := by
    have hcongr : ∑ c : Fin 17, actV D withPin (tri2_1Del R c b) (u c) =
        ∑ c : Fin 17,
          ((if c = 0 then actV D withPin (tri2_1In0 R b.1) (u 0) else 0) +
           (if c = 1 then actV D withPin (tri2_1In1 R b.1) (u 1) else 0) +
           (if c = 2 then actV D withPin (tri2_1In2 R b.1) (u 2) else 0)) :=
      Finset.sum_congr rfl fun c _ ↦ by
        by_cases hc0 : c = 0
        · subst hc0; simp [tri2_1Del, hb.1, hb.2, show b.1 ≠ 1 by omega, show b.1 ≠ 2 by omega,
            show b.1 ≠ 16 by omega]
        by_cases hc1 : c = 1
        · subst hc1; simp [tri2_1Del, hb.1, hb.2, show b.1 ≠ 16 by omega]
        by_cases hc2 : c = 2
        · subst hc2; simp [tri2_1Del, hb.1, hb.2, show b.1 ≠ 16 by omega]
        · simp [tri2_1Del, show c.1 ≠ 0 from fun h ↦ hc0 (Fin.ext h),
            show c.1 ≠ 1 from fun h ↦ hc1 (Fin.ext h), show c.1 ≠ 2 from fun h ↦ hc2 (Fin.ext h),
            show b.1 ≠ 16 by omega, hc0, hc1, hc2, actV_zero]
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_add_distrib]; simp
  have hstep16 (u : Fin 17 → D.Carrier) :
      (∑ c : Fin 17, actV D withPin (tri2_1Del R c 16) (u c)) =
        actV D withPin (-(ar2 R * xQ R)) (u 1) +
        actV D withPin (-(ar2 R * yQ R)) (u 2) +
        actV D withPin (tri2_1Out R 3) (u 3) +
        actV D withPin (tri2_1Out R 4) (u 4) +
        actV D withPin (tri2_1Out R 5) (u 5) +
        actV D withPin (tri2_1Out R 6) (u 6) +
        actV D withPin (tri2_1Out R 7) (u 7) +
        actV D withPin (tri2_1Out R 8) (u 8) +
        actV D withPin (tri2_1Out R 9) (u 9) +
        actV D withPin (tri2_1Out R 10) (u 10) := by
    have hcongr : ∑ c : Fin 17, actV D withPin (tri2_1Del R c 16) (u c) =
        ∑ c : Fin 17,
          ((if c = 1 then actV D withPin (-(ar2 R * xQ R)) (u 1) else 0) +
           (if c = 2 then actV D withPin (-(ar2 R * yQ R)) (u 2) else 0) +
           (if c = 3 then actV D withPin (tri2_1Out R 3) (u 3) else 0) +
           (if c = 4 then actV D withPin (tri2_1Out R 4) (u 4) else 0) +
           (if c = 5 then actV D withPin (tri2_1Out R 5) (u 5) else 0) +
           (if c = 6 then actV D withPin (tri2_1Out R 6) (u 6) else 0) +
           (if c = 7 then actV D withPin (tri2_1Out R 7) (u 7) else 0) +
           (if c = 8 then actV D withPin (tri2_1Out R 8) (u 8) else 0) +
           (if c = 9 then actV D withPin (tri2_1Out R 9) (u 9) else 0) +
           (if c = 10 then actV D withPin (tri2_1Out R 10) (u 10) else 0)) :=
      Finset.sum_congr rfl fun c _ ↦ by
        fin_cases c <;>
          simp [tri2_1Del, tri2_1Out, actV_add, actV_neg, actV_mul, D,
            graphAct_rel2S, graphAct_tri2_1Corr2, graphAct_aV, actV_zero]
    rw [hcongr]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have heval16 (u : Fin 17 → D.Carrier) :
      ((∑ c : Fin 17, actV D withPin (tri2_1Del R c 16) (u c)) 7).1 =
        fun j ↦ -(polyMulX R (n + 3) (graphAct10 R n .rel2 rfl (u 1 3).2) j) -
          polyMulY R (n + 3) (graphAct10 R n .rel2 rfl (u 2 3).2) j +
          tri2_1OutSum n (fun k ↦ (u k 4).1 0) j := by
    rw [hstep16]; dsimp only [D]
    funext j
    simp only [Pi.add_apply, Prod.fst_add, tri2_1Out,
      graphAct_neg_ar2_xQ, graphAct_neg_ar2_yQ,
      graphAct_t_aq0_xQ, graphAct_t_aq0_yQ, graphAct_t_aq1_xQ, graphAct_t_aq1_yQ, tri2_1OutSum]
    dsimp [Fin.val_zero, Fin.val_one, Fin.val_two]; ring
  have hproj16 (u : Fin 17 → D.Carrier) :
      D.projV 7 (∑ c : Fin 17, actV D withPin (tri2_1Del R c 16) (u c)) =
        ∑ c : Fin 17, actV D withPin (tri2_1Del R c 16) (u c) := by
    rw [hstep16]
    simp only [map_add]
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
        (congrArg₂ (· + ·)
          (actV_projV_of_hasSpec D ((HasSpec.ofLabel R .rel2 rfl).mul (c0_xQ R).spec).neg _)
          (actV_projV_of_hasSpec D ((HasSpec.ofLabel R .rel2 rfl).mul (c0_yQ R).spec).neg _))
          (actV_projV_of_hasSpec D (c0_tri2_1Out R 3).spec _))
          (actV_projV_of_hasSpec D (c0_tri2_1Out R 4).spec _))
          (actV_projV_of_hasSpec D (c0_tri2_1Out R 5).spec _))
          (actV_projV_of_hasSpec D (c0_tri2_1Out R 6).spec _))
          (actV_projV_of_hasSpec D (c0_tri2_1Out R 7).spec _))
          (actV_projV_of_hasSpec D (c0_tri2_1Out R 8).spec _))
          (actV_projV_of_hasSpec D (c0_tri2_1Out R 9).spec _))
          (actV_projV_of_hasSpec D (c0_tri2_1Out R 10).spec _)
  have hproj_mid (u : Fin 17 → D.Carrier) (b : Fin 17) (hb : 3 ≤ b.1 ∧ b.1 ≤ 15) :
      D.projV 4 (actV D withPin (tri2_1In0 R b.1) (u 0) +
        actV D withPin (tri2_1In1 R b.1) (u 1) +
        actV D withPin (tri2_1In2 R b.1) (u 2)) =
      actV D withPin (tri2_1In0 R b.1) (u 0) +
        actV D withPin (tri2_1In1 R b.1) (u 1) +
        actV D withPin (tri2_1In2 R b.1) (u 2) := by
    rw [map_add, map_add]
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (actV_projV_of_hasSpec D (hs_tri2_1In0 R b.1 hb) _)
      (actV_projV_of_hasSpec D (c0_tri2_1In1 R b.1).spec _))
      (actV_projV_of_hasSpec D (c0_tri2_1In2 R b.1).spec _)
  by_cases hp0 : p = -2
  · subst hp0
    have h02 : (z 0 2).2 = 0 := snd_eq_zero_of_mem_degSub_zero (by simpa using (hz 0).1) 2
    have e2 : graphAct00 R n (.kron 1 true) rfl (z 0 2).1 = 0 := by
      have := congrArg (fun c : D.Carrier ↦ (c 3).1) (neg_eq_zero.mp ((hstep2 z).symm.trans (hdz 2)))
      dsimp only [D] at this; rwa [graphAct_pA_00 (l := .kron 1 true) rfl rfl] at this
    have h01 : (z 0 2).1 = 0 := by
      rcases n with _ | _ | _ | m
      · funext i; fin_cases i
        · exact congrFun e2 0
        · exact congrFun e2 1
        · exact congrFun e2 3
        · exact congrFun e2 4
        · exact congrFun e2 5
      · funext i; fin_cases i
        · exact congrFun e2 0
        · exact congrFun e2 2
        · exact congrFun e2 3
        · exact congrFun e2 4
      · funext i; fin_cases i
        · exact congrFun e2 1
        · exact congrFun e2 2
        · exact congrFun e2 3
      · funext i; fin_cases i
        · exact congrFun e2 0
        · exact congrFun e2 1
        · exact congrFun e2 2
    have hz_all : ∀ a : Fin 17, z a = 0 := fun a ↦ by
      by_cases ha0 : a.1 = 0
      · have : a = 0 := Fin.ext ha0; subst this
        exact carrier_eq_of_projV (hz 0).2 (map_zero _) (Prod.ext h01 h02)
      · exact eq_zero_of_mem_degSub_of_ne (hz a).1
          (by by_cases ha12 : a.1 = 1 ∨ a.1 = 2 <;> by_cases ha16 : a.1 = 16 <;> simp [ha0, ha12, ha16])
          (by by_cases ha12 : a.1 = 1 ∨ a.1 = 2 <;> by_cases ha16 : a.1 = 16 <;> simp [ha0, ha12, ha16])
    refine ⟨0, fun _ ↦ ⟨zero_mem _, map_zero _⟩, fun b ↦ ?_⟩
    rw [hz_all b]; exact Finset.sum_eq_zero fun c _ ↦ map_zero _
  by_cases hp1 : p = -1
  · subst hp1
    have h01 : (z 0 2).1 = 0 := fst_eq_zero_of_mem_degSub_one (by simpa using (hz 0).1) 2
    have h12 : (z 1 3).2 = 0 := snd_eq_zero_of_mem_degSub_zero (by simpa using (hz 1).1) 3
    have h22 : (z 2 3).2 = 0 := snd_eq_zero_of_mem_degSub_zero (by simpa using (hz 2).1) 3
    have e2 : graphAct11 R n (.kron 1 true) rfl (z 0 2).2 = 0 := by
      have := congrArg (fun c : D.Carrier ↦ (c 3).2) (neg_eq_zero.mp ((hstep2 z).symm.trans (hdz 2)))
      dsimp only [D] at this; rwa [graphAct_pA_00 (l := .kron 1 true) rfl rfl] at this
    have emid (b : Fin 17) (hb : 3 ≤ b.1 ∧ b.1 ≤ 15) :
        (actV D withPin (tri2_1In0 R b.1) (z 0) 4).1 0 +
        (actV D withPin (tri2_1In1 R b.1) (z 1) 4).1 0 +
        (actV D withPin (tri2_1In2 R b.1) (z 2) 4).1 0 = 0 := by
      have := congrArg (fun c : D.Carrier ↦ (c 4).1 0) ((hstep_mid z b hb).symm.trans (hdz b))
      simpa using this
    let v1 := (z 1 3).1
    let v2 := (z 2 3).1
    have hsol : (z 0 2).2 = 0 ∧ ∃ w0 : Fin (graphDim0 n 2) → R,
        graphAct00 R n (.kron 1 false) rfl w0 = v1 ∧
        -(graphAct00 R n (.kron 1 true) rfl w0) = v2 := by
      have ec0 : v1 ⟨r1Dim0_3 n + 0, r1Dim0_3_add_lt n 0 (by omega)⟩ = 0 := by
        have := emid 11 (by decide)
        dsimp only [D, tri2_1In0, tri2_1In1, tri2_1In2] at this
        simpa [graphAct_acR, graphAct_ac, actV_zero, v1] using this
      have ec1 : v1 ⟨r1Dim0_3 n + 1, r1Dim0_3_add_lt n 1 (by omega)⟩ +
          v2 ⟨r1Dim0_3 n + 0, r1Dim0_3_add_lt n 0 (by omega)⟩ = 0 := by
        have := emid 12 (by decide)
        dsimp only [D, tri2_1In0, tri2_1In1, tri2_1In2] at this
        simpa [actV_neg, graphAct_acR, graphAct_ac, v1, v2] using this
      have ec2 : v1 ⟨r1Dim0_3 n + 2, r1Dim0_3_add_lt n 2 (by omega)⟩ +
          v2 ⟨r1Dim0_3 n + 1, r1Dim0_3_add_lt n 1 (by omega)⟩ = 0 := by
        have := emid 13 (by decide)
        dsimp only [D, tri2_1In0, tri2_1In1, tri2_1In2] at this
        simpa [actV_neg, graphAct_acR, graphAct_ac, v1, v2] using this
      have ec3 : v1 ⟨r1Dim0_3 n + 3, r1Dim0_3_add_lt n 3 (by omega)⟩ +
          v2 ⟨r1Dim0_3 n + 2, r1Dim0_3_add_lt n 2 (by omega)⟩ = 0 := by
        have := emid 14 (by decide)
        dsimp only [D, tri2_1In0, tri2_1In1, tri2_1In2] at this
        simpa [actV_neg, graphAct_acR, graphAct_ac, v1, v2] using this
      have ec4 : v2 ⟨r1Dim0_3 n + 3, r1Dim0_3_add_lt n 3 (by omega)⟩ = 0 := by
        have := emid 15 (by decide)
        dsimp only [D, tri2_1In0, tri2_1In1, tri2_1In2] at this
        simpa [actV_neg, graphAct_acR, graphAct_ac, actV_zero, v2] using this
      have ea3 : (actV (graphRaw R n) withPin (pA R (.abvR 0 0) rfl) (z 0) 4).1 0 +
          (actV (graphRaw R n) withPin (pA R (.abv 0 0) rfl) (z 1) 4).1 0 + 0 = 0 := by
        simpa [D, tri2_1In0, tri2_1In1, tri2_1In2, aaR, aa, actV_zero] using emid 3 (by decide)
      have ea4 : -((actV (graphRaw R n) withPin (pA R (.abvR 0 1) rfl) (z 0) 4).1 0) +
          (actV (graphRaw R n) withPin (pA R (.abv 0 1) rfl) (z 1) 4).1 0 +
          (actV (graphRaw R n) withPin (pA R (.abv 0 0) rfl) (z 2) 4).1 0 = 0 := by
        simpa [D, tri2_1In0, tri2_1In1, tri2_1In2, aaR, aa, actV_neg] using emid 4 (by decide)
      have ea5 : -((actV (graphRaw R n) withPin (pA R (.abvR 0 2) rfl) (z 0) 4).1 0) +
          (actV (graphRaw R n) withPin (pA R (.abv 0 2) rfl) (z 1) 4).1 0 +
          (actV (graphRaw R n) withPin (pA R (.abv 0 1) rfl) (z 2) 4).1 0 = 0 := by
        simpa [D, tri2_1In0, tri2_1In1, tri2_1In2, aaR, aa, actV_neg] using emid 5 (by decide)
      have ea6 : -((actV (graphRaw R n) withPin (pA R (.abvR 0 3) rfl) (z 0) 4).1 0) + 0 +
          (actV (graphRaw R n) withPin (pA R (.abv 0 2) rfl) (z 2) 4).1 0 = 0 := by
        simpa [D, tri2_1In0, tri2_1In1, tri2_1In2, aaR, aa, actV_neg, actV_zero] using emid 6 (by decide)
      have eb10 : -((actV (graphRaw R n) withPin (pA R (.abvR 1 3) rfl) (z 0) 4).1 0) + 0 +
          (actV (graphRaw R n) withPin (pA R (.abv 1 2) rfl) (z 2) 4).1 0 = 0 := by
        simpa [D, tri2_1In0, tri2_1In1, tri2_1In2, abR, ab, actV_neg, actV_zero] using emid 10 (by decide)
      rw [show (actV (graphRaw R n) withPin (pA R (.abvR 0 0) rfl) (z 0) 4).1 0 = graphAct10 R n (.abvR 0 0) rfl (z 0 2).2 0 from
        congrArg (fun p ↦ p.1 0) (graphAct_pA_10 (l := .abvR 0 0) rfl rfl (z 0)),
        show (actV (graphRaw R n) withPin (pA R (.abv 0 0) rfl) (z 1) 4).1 0 = graphAct00 R n (.abv 0 0) rfl (z 1 3).1 0 from
        congrArg (fun p ↦ p.1 0) (graphAct_pA_00 (l := .abv 0 0) rfl rfl (z 1)), add_zero] at ea3
      rw [show (actV (graphRaw R n) withPin (pA R (.abvR 0 1) rfl) (z 0) 4).1 0 = graphAct10 R n (.abvR 0 1) rfl (z 0 2).2 0 from
        congrArg (fun p ↦ p.1 0) (graphAct_pA_10 (l := .abvR 0 1) rfl rfl (z 0)),
        show (actV (graphRaw R n) withPin (pA R (.abv 0 1) rfl) (z 1) 4).1 0 = graphAct00 R n (.abv 0 1) rfl (z 1 3).1 0 from
        congrArg (fun p ↦ p.1 0) (graphAct_pA_00 (l := .abv 0 1) rfl rfl (z 1)),
        show (actV (graphRaw R n) withPin (pA R (.abv 0 0) rfl) (z 2) 4).1 0 = graphAct00 R n (.abv 0 0) rfl (z 2 3).1 0 from
        congrArg (fun p ↦ p.1 0) (graphAct_pA_00 (l := .abv 0 0) rfl rfl (z 2))] at ea4
      rw [show (actV (graphRaw R n) withPin (pA R (.abvR 0 2) rfl) (z 0) 4).1 0 = graphAct10 R n (.abvR 0 2) rfl (z 0 2).2 0 from
        congrArg (fun p ↦ p.1 0) (graphAct_pA_10 (l := .abvR 0 2) rfl rfl (z 0)),
        show (actV (graphRaw R n) withPin (pA R (.abv 0 2) rfl) (z 1) 4).1 0 = graphAct00 R n (.abv 0 2) rfl (z 1 3).1 0 from
        congrArg (fun p ↦ p.1 0) (graphAct_pA_00 (l := .abv 0 2) rfl rfl (z 1)),
        show (actV (graphRaw R n) withPin (pA R (.abv 0 1) rfl) (z 2) 4).1 0 = graphAct00 R n (.abv 0 1) rfl (z 2 3).1 0 from
        congrArg (fun p ↦ p.1 0) (graphAct_pA_00 (l := .abv 0 1) rfl rfl (z 2))] at ea5
      rw [show (actV (graphRaw R n) withPin (pA R (.abvR 0 3) rfl) (z 0) 4).1 0 = graphAct10 R n (.abvR 0 3) rfl (z 0 2).2 0 from
        congrArg (fun p ↦ p.1 0) (graphAct_pA_10 (l := .abvR 0 3) rfl rfl (z 0)),
        show (actV (graphRaw R n) withPin (pA R (.abv 0 2) rfl) (z 2) 4).1 0 = graphAct00 R n (.abv 0 2) rfl (z 2 3).1 0 from
        congrArg (fun p ↦ p.1 0) (graphAct_pA_00 (l := .abv 0 2) rfl rfl (z 2)), add_zero] at ea6
      rw [show (actV (graphRaw R n) withPin (pA R (.abvR 1 3) rfl) (z 0) 4).1 0 = graphAct10 R n (.abvR 1 3) rfl (z 0 2).2 0 from
        congrArg (fun p ↦ p.1 0) (graphAct_pA_10 (l := .abvR 1 3) rfl rfl (z 0)),
        show (actV (graphRaw R n) withPin (pA R (.abv 1 2) rfl) (z 2) 4).1 0 = graphAct00 R n (.abv 1 2) rfl (z 2 3).1 0 from
        congrArg (fun p ↦ p.1 0) (graphAct_pA_00 (l := .abv 1 2) rfl rfl (z 2)), add_zero] at eb10
      rcases n with _ | _ | _ | m
      · simp [graphAct10, graphAct00, mkLM, r1Dim0_3] at ea3 ea4 ea5 ea6 ec0 ec1 ec2 ec3 ec4
        refine ⟨funext fun i ↦ (Nat.not_lt_zero i.1 i.2).elim, ![v1 1, v1 2, v1 4, v1 5, v1 6], funext fun j ↦ ?_, funext fun j ↦ ?_⟩
        · fin_cases j <;> simp [graphAct00, mkLM, v1, ec0] <;> first | rfl | exact ea3.symm
        · fin_cases j <;> simp [graphAct00, mkLM, v1, v2]
          · exact (eq_neg_of_add_eq_zero_right ea4).symm
          · exact (eq_neg_of_add_eq_zero_right ea5).symm
          · exact ea6.symm
          · exact (eq_neg_of_add_eq_zero_right ec1).symm
          · exact (eq_neg_of_add_eq_zero_right ec2).symm
          · exact (eq_neg_of_add_eq_zero_right ec3).symm
          · exact ec4.symm
      · simp [graphAct10, graphAct00, mkLM, r1Dim0_3] at ea3 ea4 ea5 ec0 ec1 ec2 ec3 ec4
        refine ⟨funext fun i ↦ (Nat.not_lt_zero i.1 i.2).elim, ![v1 1, v1 3, v1 4, v1 5], funext fun j ↦ ?_, funext fun j ↦ ?_⟩
        · fin_cases j <;> simp [graphAct00, mkLM, v1, ec0] <;> first | rfl | exact ea3.symm
        · fin_cases j <;> simp [graphAct00, mkLM, v1, v2]
          · exact (eq_neg_of_add_eq_zero_right ea4).symm
          · exact ea5.symm
          · exact (eq_neg_of_add_eq_zero_right ec1).symm
          · exact (eq_neg_of_add_eq_zero_right ec2).symm
          · exact (eq_neg_of_add_eq_zero_right ec3).symm
          · exact ec4.symm
      · simp [graphAct10, graphAct00, mkLM, r1Dim0_3] at ea3 ea4 ec0 ec1 ec2 ec3 ec4
        refine ⟨funext fun i ↦ (Nat.not_lt_zero i.1 i.2).elim, ![v1 2, v1 3, v1 4], funext fun j ↦ ?_, funext fun j ↦ ?_⟩
        · fin_cases j <;> simp [graphAct00, mkLM, v1, ec0] <;> first | rfl | exact ea3.symm
        · fin_cases j <;> simp [graphAct00, mkLM, v1, v2]
          · exact ea4.symm
          · exact (eq_neg_of_add_eq_zero_right ec1).symm
          · exact (eq_neg_of_add_eq_zero_right ec2).symm
          · exact (eq_neg_of_add_eq_zero_right ec3).symm
          · exact ec4.symm
      · simp [r1Dim0_3] at ec0 ec1 ec2 ec3 ec4
        simp [graphAct10, graphAct00, mkLM] at eb10
        refine ⟨funext fun i ↦ ?_, ![v1 1, v1 2, v1 3], funext fun j ↦ ?_, funext fun j ↦ ?_⟩
        · by_cases hi : i.1 < m
          · exact congrFun e2 ⟨i.1, hi⟩
          · have hi1 : i.1 < m + 1 := i.2
            have hie : i = ⟨m, by change m < m + 1; omega⟩ := Fin.ext (by dsimp; omega)
            rw [hie]; exact eb10
        · fin_cases j <;> simp [graphAct00, mkLM, r1Dim0_3, v1, ec0] <;> rfl
        · fin_cases j <;> simp [graphAct00, mkLM, r1Dim0_3, v1, v2]
          · exact (eq_neg_of_add_eq_zero_right ec1).symm
          · exact (eq_neg_of_add_eq_zero_right ec2).symm
          · exact (eq_neg_of_add_eq_zero_right ec3).symm
          · exact ec4.symm
    obtain ⟨h02, w0, hw0_1, hw0_2⟩ := hsol
    have hz0 : z 0 = 0 := carrier_eq_of_projV (hz 0).2 (map_zero _) (Prod.ext h01 h02)
    have hz_hi : ∀ a : Fin 17, 3 ≤ a.1 → z a = 0 := fun a ha ↦
      eq_zero_of_mem_degSub_of_ne (hz a).1
        (by by_cases ha16 : a.1 = 16 <;> simp [ha16, show a.1 ≠ 0 by omega, show a.1 ≠ 1 by omega, show a.1 ≠ 2 by omega])
        (by by_cases ha16 : a.1 = 16 <;> simp [ha16, show a.1 ≠ 0 by omega, show a.1 ≠ 1 by omega, show a.1 ≠ 2 by omega])
    let w : Fin 17 → D.Carrier := fun a ↦ if a.1 = 0 then putV D 2 w0 0 else 0
    refine ⟨w, fun a ↦ ?_, fun b ↦ ?_⟩
    · by_cases ha0 : a.1 = 0
      · simp only [ha0, ↓reduceIte, w]; exact ⟨putV_mem_degSub_zero D 2 w0, projV_putV D 2 w0 0⟩
      · simp only [ha0, ↓reduceIte, w]; exact ⟨zero_mem _, map_zero _⟩
    · by_cases hb0 : b.1 = 0
      · have : b = 0 := Fin.ext hb0; subst this; exact (hstep0 w).trans hz0.symm
      by_cases hb1 : b.1 = 1
      · have : b = 1 := Fin.ext hb1; subst this; rw [hstep1 w]
        refine carrier_eq_of_projV (v := 3) (actV_projV_of_hasSpec D (c0_yR R).spec _) (by have h := (hz 1).2; simp at h; exact h) ?_
        dsimp only [D, w]; simp only [Fin.val_zero, ↓reduceIte]
        rw [graphAct_pA_00 (l := .kron 1 false) rfl rfl, putV_self]
        exact Prod.ext hw0_1 (by simp [h12])
      by_cases hb2 : b.1 = 2
      · have : b = 2 := Fin.ext hb2; subst this; rw [hstep2 w]
        refine carrier_eq_of_projV (v := 3)
          ((map_neg _ _).trans (congrArg (-·) (actV_projV_of_hasSpec D (c0_xR R).spec _)))
          (by have h := (hz 2).2; simp at h; exact h) ?_
        dsimp only [D, w]; simp only [Fin.val_zero, ↓reduceIte]
        rw [Pi.neg_apply, graphAct_pA_00 (l := .kron 1 true) rfl rfl, putV_self]
        exact Prod.ext hw0_2 (by simp [h22])
      by_cases hb16 : b.1 = 16
      · have : b = 16 := Fin.ext hb16; subst this
        rw [hz_hi 16 (by decide), hstep16 w]; simp [w, actV]
      · have hbm : 3 ≤ b.1 ∧ b.1 ≤ 15 := by omega
        rw [hstep_mid w b hbm, hz_hi b hbm.1]
        dsimp only [w]; simp only [Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte,
          Nat.one_ne_zero, Nat.reduceEqDiff]
        simp only [actV, map_zero, add_zero]
        have hm := D.action_maps_deg withPin 0 (-1) (putV D 2 w0 0) (tri2_1In0 R b.1)
          (putV_mem_degSub_zero D 2 w0) (hs_tri2_1In0 R b.1 hbm).deg
        exact eq_zero_of_mem_degSub_of_ne hm (by omega) (by omega)
  by_cases hp2 : p = 0
  · subst hp2
    have hz0 : z 0 = 0 := eq_zero_of_mem_degSub_of_ne (hz 0).1 (by simp) (by simp)
    have hz16 : z 16 = 0 := eq_zero_of_mem_degSub_of_ne (hz 16).1 (by simp) (by simp)
    have hz11' : (z 1 3).1 = 0 := fst_eq_zero_of_mem_degSub_one (by simpa using (hz 1).1) 3
    have h21 : (z 2 3).1 = 0 := fst_eq_zero_of_mem_degSub_one (by simpa using (hz 2).1) 3
    let u : Fin 17 → R := fun k ↦ (z k 4).1 0
    have e16 : ∀ j : Fin (n + 4),
        -(polyMulX R (n + 3) (graphAct10 R n .rel2 rfl (z 1 3).2) j) -
        polyMulY R (n + 3) (graphAct10 R n .rel2 rfl (z 2 3).2) j +
        tri2_1OutSum n u j = 0 := fun j ↦ by
      have := congrFun (heval16 z) j; rw [hdz 16] at this; exact this.symm
    have hsol : ∃ (w0 : Fin (graphDim1 n 2) → R) (w1 w2 : Fin (graphDim0 n 3) → R),
        graphAct11 R n (.kron 1 false) rfl w0 = (z 1 3).2 ∧
        -(graphAct11 R n (.kron 1 true) rfl w0) = (z 2 3).2 ∧
        (graphAct10 R n (.abvR 0 0) rfl w0 0 + graphAct00 R n (.abv 0 0) rfl w1 0 = u 3) ∧
        (graphAct00 R n (.abv 0 1) rfl w1 0 + graphAct00 R n (.abv 0 0) rfl w2 0 = u 4) ∧
        (graphAct00 R n (.abv 0 2) rfl w1 0 + graphAct00 R n (.abv 0 1) rfl w2 0 = u 5) ∧
        (graphAct00 R n (.abv 0 2) rfl w2 0 = u 6) ∧
        (graphAct00 R n (.abv 1 0) rfl w1 0 = u 7) ∧
        (graphAct00 R n (.abv 1 1) rfl w1 0 + graphAct00 R n (.abv 1 0) rfl w2 0 = u 8) ∧
        (graphAct00 R n (.abv 1 2) rfl w1 0 + graphAct00 R n (.abv 1 1) rfl w2 0 = u 9) ∧
        (-(graphAct10 R n (.abvR 1 3) rfl w0 0) + graphAct00 R n (.abv 1 2) rfl w2 0 = u 10) ∧
        (graphAct00 R n (.c 0) rfl w1 0 = u 11) ∧
        (graphAct00 R n (.c 1) rfl w1 0 + graphAct00 R n (.c 0) rfl w2 0 = u 12) ∧
        (graphAct00 R n (.c 2) rfl w1 0 + graphAct00 R n (.c 1) rfl w2 0 = u 13) ∧
        (graphAct00 R n (.c 3) rfl w1 0 + graphAct00 R n (.c 2) rfl w2 0 = u 14) ∧
        (graphAct00 R n (.c 3) rfl w2 0 = u 15) := by
      rcases n with _ | _ | _ | m
      · have c0 := e16 0; have c1 := e16 1; have c2 := e16 2; have c3 := e16 3
        simp [graphAct10, tri2_1OutSum] at c0 c1 c2 c3
        exact ⟨0, ![u 3, u 4, u 5, u 11, u 12, u 13, u 14], ![0, 0, u 6, 0, 0, 0, u 15],
          funext fun i ↦ (Nat.not_lt_zero i.1 i.2).elim,
          funext fun i ↦ (Nat.not_lt_zero i.1 i.2).elim,
          by simp [graphAct10, graphAct00, mkLM],
          by simp [graphAct00, mkLM],
          by simp [graphAct00, mkLM],
          by simp [graphAct00, mkLM],
          by simp [graphAct00, mkLM, eq_of_neg_add_zero c0],
          by simp [graphAct00, mkLM, eq_of_neg_add_zero c1],
          by simp [graphAct00, mkLM, eq_of_neg_add_zero c2],
          by simp [graphAct10, graphAct00, mkLM, eq_of_neg_add_zero c3],
          rfl, by simp [graphAct00, mkLM, r1Dim0_3], by simp [graphAct00, mkLM, r1Dim0_3], by simp [graphAct00, mkLM, r1Dim0_3], rfl⟩
      · have c0 := e16 0; have c1 := e16 1; have c2 := e16 2; have c3 := e16 3; have c4 := e16 4
        simp [graphAct10, tri2_1OutSum] at c0 c1 c2 c3 c4
        exact ⟨0, ![u 3, u 4, u 11, u 12, u 13, u 14], ![0, u 5, 0, 0, 0, u 15],
          funext fun i ↦ (Nat.not_lt_zero i.1 i.2).elim,
          funext fun i ↦ (Nat.not_lt_zero i.1 i.2).elim,
          by simp [graphAct10, graphAct00, mkLM],
          by simp [graphAct00, mkLM],
          by simp [graphAct00, mkLM],
          by simp [graphAct00, mkLM, c4],
          by simp [graphAct00, mkLM, c0],
          by simp [graphAct00, mkLM, eq_of_neg_add_zero c1],
          by simp [graphAct00, mkLM, eq_of_neg_add_zero c2],
          by simp [graphAct10, graphAct00, mkLM, eq_of_neg_add_zero c3],
          rfl, by simp [graphAct00, mkLM, r1Dim0_3], by simp [graphAct00, mkLM, r1Dim0_3], by simp [graphAct00, mkLM, r1Dim0_3], rfl⟩
      · have c0 := e16 0; have c1 := e16 1; have c2 := e16 2
        have c3 := e16 3; have c4 := e16 4; have c5 := e16 5
        simp [graphAct10, tri2_1OutSum] at c0 c1 c2 c3 c4 c5
        exact ⟨0, ![u 3, u 11, u 12, u 13, u 14], ![u 4, 0, 0, 0, u 15],
          funext fun i ↦ (Nat.not_lt_zero i.1 i.2).elim,
          funext fun i ↦ (Nat.not_lt_zero i.1 i.2).elim,
          by simp [graphAct10, graphAct00, mkLM],
          by simp [graphAct00, mkLM],
          by simp [graphAct00, mkLM, c4],
          by simp [graphAct00, mkLM, c5],
          by simp [graphAct00, mkLM, c0],
          by simp [graphAct00, mkLM, c1],
          by simp [graphAct00, mkLM, eq_of_neg_add_zero c2],
          by simp [graphAct10, graphAct00, mkLM, eq_of_neg_add_zero c3],
          rfl, by simp [graphAct00, mkLM, r1Dim0_3], by simp [graphAct00, mkLM, r1Dim0_3], by simp [graphAct00, mkLM, r1Dim0_3], rfl⟩
      · let w0 : Fin (m + 1) → R := fun ⟨i, hi⟩ ↦
          match i, hi with
          | 0, _ => u 3
          | k + 1, hk => (z 1 3).2 ⟨k, by change k < m; change k + 1 < m + 1 at hk; omega⟩
        have cu7 : u 7 = 0 := by
          have := e16 ⟨0, by omega⟩; simp [graphAct10, tri2_1OutSum, polyMulX, polyMulY, mkLM] at this; exact this
        have cu8 : u 8 = 0 := by
          have := e16 ⟨1, by omega⟩; simp [graphAct10, tri2_1OutSum, polyMulX, polyMulY, mkLM] at this; exact this
        have cu9 : u 9 = 0 := by
          have := e16 ⟨2, by omega⟩; simp [graphAct10, tri2_1OutSum, polyMulX, polyMulY, mkLM] at this; exact this
        have cu4 : u 4 = 0 := by
          have := e16 ⟨m + 4, by omega⟩
          simp [graphAct10, tri2_1OutSum, polyMulX, polyMulY, mkLM,
            show m + 4 ≠ 0 by omega, show m + 4 ≠ 1 by omega, show m + 4 ≠ 2 by omega,
            show m + 4 ≠ 3 by omega, show m + 4 ≠ m + 3 by omega, show m + 4 ≠ m + 5 by omega,
            show m + 4 ≠ m + 6 by omega, show ¬(3 ≤ m + 4 ∧ m + 4 ≤ m + 2) by omega,
            show ¬(3 ≤ m + 3 ∧ m + 3 ≤ m + 2) by omega] at this
          exact this
        have cu5 : u 5 = 0 := by
          have := e16 ⟨m + 5, by omega⟩
          simp [graphAct10, tri2_1OutSum, polyMulX, polyMulY, mkLM,
            show m + 5 ≠ 0 by omega, show m + 5 ≠ 1 by omega, show m + 5 ≠ 2 by omega,
            show m + 5 ≠ 3 by omega, show m + 5 ≠ m + 3 by omega, show m + 5 ≠ m + 4 by omega,
            show m + 5 ≠ m + 6 by omega, show ¬(3 ≤ m + 5 ∧ m + 5 ≤ m + 2) by omega,
            show ¬(3 ≤ m + 4 ∧ m + 4 ≤ m + 2) by omega] at this
          exact this
        have cu6 : u 6 = 0 := by
          have := e16 ⟨m + 6, by omega⟩
          simp [graphAct10, tri2_1OutSum, polyMulX, polyMulY, mkLM,
            show m + 6 ≠ 0 by omega, show m + 6 ≠ 1 by omega, show m + 6 ≠ 2 by omega,
            show m + 6 ≠ 3 by omega, show m + 6 ≠ m + 3 by omega, show m + 6 ≠ m + 4 by omega,
            show m + 6 ≠ m + 5 by omega, show ¬(3 ≤ m + 6 ∧ m + 6 ≤ m + 2) by omega,
            show ¬(3 ≤ m + 5 ∧ m + 5 ≤ m + 2) by omega] at this
          exact this
        refine ⟨w0, ![u 11, u 12, u 13, u 14], ![0, 0, 0, u 15],
          funext fun i ↦ rfl, funext fun i ↦ ?_,
          by simp [graphAct10, graphAct00, mkLM, w0],
          by simp [graphAct00, cu4], by simp [graphAct00, cu5], by simp [graphAct00, cu6],
          by simp [graphAct00, cu7], by simp [graphAct00, cu8], by simp [graphAct00, cu9],
          ?_,
          rfl, by simp [graphAct00, mkLM, r1Dim0_3], by simp [graphAct00, mkLM, r1Dim0_3], by simp [graphAct00, mkLM, r1Dim0_3], rfl⟩
        · rcases i with ⟨_ | k, hk⟩
          · have hk' : 0 < m := hk
            dsimp [graphAct11, dualMulX, w0]
            have := e16 ⟨m + 3, by omega⟩
            simp only [graphAct10, tri2_1OutSum, polyMulX, polyMulY, mkLM, LinearMap.coe_mk,
              AddHom.coe_mk, show m + 3 < m + 6 by omega, show 0 < m + 3 by omega, ↓reduceDIte,
              show ¬(3 ≤ m + 3 ∧ m + 3 ≤ m + 2) by omega,
              show 3 ≤ m + 3 - 1 ∧ m + 3 - 1 ≤ m + 2 by omega,
              show m + 3 ≠ 0 by omega, show m + 3 ≠ 1 by omega, show m + 3 ≠ 2 by omega,
              show m + 3 ≠ 3 by omega, show m + 3 ≠ m + 4 by omega, show m + 3 ≠ m + 5 by omega,
              show m + 3 ≠ m + 6 by omega, ↓reduceIte, neg_zero, zero_sub, add_zero, and_self] at this
            rw [show (⟨m + 2 - (m + 3 - 1), by omega⟩ : Fin m) = ⟨0, hk'⟩ from Fin.ext (by dsimp; omega)] at this
            rw [← neg_add, neg_eq_zero] at this
            exact (eq_neg_of_add_eq_zero_left this).symm
          · have hk' : k + 1 < m := hk
            dsimp [graphAct11, dualMulX, w0]
            have := e16 ⟨m + 2 - k, by omega⟩
            simp only [graphAct10, tri2_1OutSum, polyMulX, polyMulY, mkLM, LinearMap.coe_mk,
              AddHom.coe_mk, show m + 2 - k < m + 6 by omega, show 0 < m + 2 - k by omega, ↓reduceDIte,
              show 3 ≤ m + 2 - k ∧ m + 2 - k ≤ m + 2 by omega,
              show 3 ≤ m + 2 - k - 1 ∧ m + 2 - k - 1 ≤ m + 2 by omega,
              show m + 2 - k ≠ 0 by omega, show m + 2 - k ≠ 1 by omega, show m + 2 - k ≠ 2 by omega,
              show m + 2 - k ≠ 3 by omega, show m + 2 - k ≠ m + 3 by omega,
              show m + 2 - k ≠ m + 4 by omega, show m + 2 - k ≠ m + 5 by omega,
              show m + 2 - k ≠ m + 6 by omega, ↓reduceIte, add_zero, and_self] at this
            have h1 : (⟨m + 2 - (m + 2 - k), by omega⟩ : Fin m) = ⟨k, by omega⟩ := Fin.ext (by dsimp; omega)
            have h2 : (⟨m + 2 - (m + 2 - k - 1), by omega⟩ : Fin m) = ⟨k + 1, hk'⟩ := Fin.ext (by dsimp; omega)
            rw [h1, h2] at this
            exact eq_of_sub_eq_zero this
        · simp only [graphAct10, graphAct00, Fin.val_ofNat, ↓reduceIte, mkLM, LinearMap.coe_mk,
            AddHom.coe_mk, neg_neg, LinearMap.zero_apply, Pi.zero_apply, add_zero]
          rcases m with _ | m'
          · have := e16 ⟨3, by omega⟩
            simp [graphAct10, tri2_1OutSum, polyMulX, polyMulY, mkLM] at this
            simpa [w0] using eq_of_neg_add_zero this
          · have := e16 ⟨3, by omega⟩
            simp only [graphAct10, tri2_1OutSum, polyMulX, polyMulY, mkLM, LinearMap.coe_mk,
              AddHom.coe_mk, show 3 < m' + 1 + 6 by omega, show 0 < 3 by omega, ↓reduceDIte,
              show 3 ≤ 3 ∧ 3 ≤ m' + 1 + 2 by omega, show ¬(3 ≤ 3 - 1 ∧ 3 - 1 ≤ m' + 1 + 2) by omega,
              show 3 ≠ 0 by omega, show 3 ≠ 1 by omega, show 3 ≠ 2 by omega,
              show 3 ≠ m' + 1 + 3 by omega, show 3 ≠ m' + 1 + 4 by omega,
              show 3 ≠ m' + 1 + 5 by omega, show 3 ≠ m' + 1 + 6 by omega, ↓reduceIte,
              zero_add, add_zero, sub_zero, and_self] at this
            dsimp [w0]
            rw [show (⟨m' + 1 + 2 - 3, by omega⟩ : Fin (m' + 1)) = ⟨m', by omega⟩ from Fin.ext (by dsimp; omega)] at this
            simpa using eq_of_neg_add_zero this
    obtain ⟨w0, w1, w2, hw0_1, hw0_2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := hsol
    let w : Fin 17 → D.Carrier := fun a ↦
      if a.1 = 0 then putV D 2 0 w0
      else if a.1 = 1 then putV D 3 w1 0
      else if a.1 = 2 then putV D 3 w2 0
      else 0
    refine ⟨w, fun a ↦ ?_, fun b ↦ ?_⟩
    · by_cases ha0 : a.1 = 0
      · simp only [ha0, ↓reduceIte, w]; exact ⟨putV_mem_degSub_one D 2 w0, projV_putV D 2 0 w0⟩
      by_cases ha1 : a.1 = 1
      · simp only [ha0, ha1, ↓reduceIte, w]; exact ⟨putV_mem_degSub_zero D 3 w1, projV_putV D 3 w1 0⟩
      by_cases ha2 : a.1 = 2
      · simp only [ha0, ha1, ha2, ↓reduceIte, w]; exact ⟨putV_mem_degSub_zero D 3 w2, projV_putV D 3 w2 0⟩
      · simp only [ha0, ha1, ha2, ↓reduceIte, w]; exact ⟨zero_mem _, map_zero _⟩
    · by_cases hb0 : b.1 = 0
      · have : b = 0 := Fin.ext hb0; subst this; exact (hstep0 w).trans hz0.symm
      by_cases hb1 : b.1 = 1
      · have : b = 1 := Fin.ext hb1; subst this; rw [hstep1 w]
        refine carrier_eq_of_projV (v := 3) (actV_projV_of_hasSpec D (c0_yR R).spec _) (by have h := (hz 1).2; simp at h; exact h) ?_
        dsimp only [D, w]; simp only [Fin.val_zero, ↓reduceIte]
        rw [graphAct_pA_00 (l := .kron 1 false) rfl rfl, putV_self]
        exact Prod.ext (by simp [hz11']) hw0_1
      by_cases hb2 : b.1 = 2
      · have : b = 2 := Fin.ext hb2; subst this; rw [hstep2 w]
        refine carrier_eq_of_projV (v := 3)
          ((map_neg _ _).trans (congrArg (-·) (actV_projV_of_hasSpec D (c0_xR R).spec _)))
          (by have h := (hz 2).2; simp at h; exact h) ?_
        dsimp only [D, w]; simp only [Fin.val_zero, ↓reduceIte]
        rw [Pi.neg_apply, graphAct_pA_00 (l := .kron 1 true) rfl rfl, putV_self]
        exact Prod.ext (by simp [h21]) hw0_2
      by_cases hb16 : b.1 = 16
      · have : b = 16 := Fin.ext hb16; subst this
        refine carrier_eq_of_projV (v := 7) (hproj16 w) (by rw [hz16, map_zero]) ?_
        rw [hz16]
        refine Prod.ext ?_ (funext fun i ↦ (Nat.not_lt_zero i.1 i.2).elim)
        rw [heval16 w]; funext j; simp [w, tri2_1OutSum, putV_self]
      · have hbm : 3 ≤ b.1 ∧ b.1 ≤ 15 := by omega
        rw [hstep_mid w b hbm]
        have hbz : D.projV 4 (z b) = z b := by have h := (hz b).2; simp [hb0, hb1, hb2, hb16] at h; exact h
        refine carrier_eq_of_projV (v := 4) (hproj_mid w b hbm) hbz ?_
        refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ (Nat.not_lt_zero i.1 i.2).elim)
        fin_cases i
        simp only [Pi.add_apply, Prod.fst_add, D, w, Fin.val_zero, Fin.val_one, Fin.val_two,
          ↓reduceIte, Nat.one_ne_zero, Nat.reduceEqDiff]
        rcases b with ⟨bv, hbv⟩
        match bv with
        | 3 => simp [tri2_1In0, tri2_1In1, tri2_1In2, actV_zero,
            graphAct_pA_10 (l := .abvR 0 0) rfl rfl, graphAct_pA_00 (l := .abv 0 0) rfl rfl, putV_self]; exact h3
        | 4 => simp [tri2_1In0, tri2_1In1, tri2_1In2, actV_neg,
            graphAct_pA_10 (l := .abvR 0 1) rfl rfl, graphAct_pA_00 (l := .abv 0 1) rfl rfl,
            graphAct_pA_00 (l := .abv 0 0) rfl rfl, graphAct10, putV_self]; rcases n with _ | _ | _ | _ <;> simpa using h4
        | 5 => simp [tri2_1In0, tri2_1In1, tri2_1In2, actV_neg,
            graphAct_pA_10 (l := .abvR 0 2) rfl rfl, graphAct_pA_00 (l := .abv 0 2) rfl rfl,
            graphAct_pA_00 (l := .abv 0 1) rfl rfl, graphAct10, putV_self]; rcases n with _ | _ | _ | _ <;> simpa using h5
        | 6 => simp [tri2_1In0, tri2_1In1, tri2_1In2, actV_neg, actV_zero,
            graphAct_pA_10 (l := .abvR 0 3) rfl rfl, graphAct_pA_00 (l := .abv 0 2) rfl rfl,
            graphAct10, putV_self]; rcases n with _ | _ | _ | _ <;> simpa using h6
        | 7 => simp [tri2_1In0, tri2_1In1, tri2_1In2, actV_zero,
            graphAct_pA_10 (l := .abvR 1 0) rfl rfl, graphAct_pA_00 (l := .abv 1 0) rfl rfl,
            graphAct10, putV_self]; rcases n with _ | _ | _ | _ <;> simpa using h7
        | 8 => simp [tri2_1In0, tri2_1In1, tri2_1In2, actV_neg,
            graphAct_pA_10 (l := .abvR 1 1) rfl rfl, graphAct_pA_00 (l := .abv 1 1) rfl rfl,
            graphAct_pA_00 (l := .abv 1 0) rfl rfl, graphAct10, putV_self]; rcases n with _ | _ | _ | _ <;> simpa using h8
        | 9 => simp [tri2_1In0, tri2_1In1, tri2_1In2, actV_neg,
            graphAct_pA_10 (l := .abvR 1 2) rfl rfl, graphAct_pA_00 (l := .abv 1 2) rfl rfl,
            graphAct_pA_00 (l := .abv 1 1) rfl rfl, graphAct10, putV_self]; rcases n with _ | _ | _ | _ <;> simpa using h9
        | 10 => simp [tri2_1In0, tri2_1In1, tri2_1In2, actV_neg, actV_zero,
            graphAct_pA_10 (l := .abvR 1 3) rfl rfl, graphAct_pA_00 (l := .abv 1 2) rfl rfl,
            putV_self]; exact h10
        | 11 => simp [tri2_1In0, tri2_1In1, tri2_1In2, actV_zero, graphAct_acR,
            graphAct_pA_00 (l := .c 0) rfl rfl, putV_self]; exact h11
        | 12 => simp [tri2_1In0, tri2_1In1, tri2_1In2, actV_neg, graphAct_acR,
            graphAct_pA_00 (l := .c 1) rfl rfl, graphAct_pA_00 (l := .c 0) rfl rfl, putV_self]; exact h12
        | 13 => simp [tri2_1In0, tri2_1In1, tri2_1In2, actV_neg, graphAct_acR,
            graphAct_pA_00 (l := .c 2) rfl rfl, graphAct_pA_00 (l := .c 1) rfl rfl, putV_self]; exact h13
        | 14 => simp [tri2_1In0, tri2_1In1, tri2_1In2, actV_neg, graphAct_acR,
            graphAct_pA_00 (l := .c 3) rfl rfl, graphAct_pA_00 (l := .c 2) rfl rfl, putV_self]; exact h14
        | 15 => simp [tri2_1In0, tri2_1In1, tri2_1In2, actV_neg, actV_zero, graphAct_acR,
            graphAct_pA_00 (l := .c 3) rfl rfl, putV_self]; exact h15
        | 0 | 1 | 2 | 16 | _ + 17 => dsimp at *; omega
  by_cases hp3 : p = 1
  · subst hp3
    have hz_lo : ∀ a : Fin 17, a.1 ≠ 16 → z a = 0 := fun a ha ↦ by
      by_cases ha0 : a.1 = 0
      · exact eq_zero_of_mem_degSub_of_ne (hz a).1 (by simp [ha0]) (by simp [ha0])
      by_cases ha12 : a.1 = 1 ∨ a.1 = 2
      · exact eq_zero_of_mem_degSub_of_ne (hz a).1 (by simp [ha0, ha12]) (by simp [ha0, ha12])
      · exact graphRaw_deg0_eq_zero 4 rfl (by simp [ha0, ha12, ha]) (hz a).1
          (by have h := (hz a).2; simp [ha0, ha12, ha] at h; exact h)
    let y : Fin (n + 4) → R := (z 16 7).1
    have hsol : ∃ (w2 : Fin (graphDim1 n 3) → R) (u : Fin 17 → R),
        ∀ j : Fin (n + 4),
          -(polyMulY R (n + 3) (graphAct10 R n .rel2 rfl w2) j) + tri2_1OutSum n u j = y j := by
      let u : Fin 17 → R := fun k ↦
        if k.1 = 7 then y ⟨0, by omega⟩
        else if k.1 = 8 then y ⟨1, by omega⟩
        else if k.1 = 9 then y ⟨2, by omega⟩
        else if k.1 = 10 then y ⟨3, by omega⟩
        else if k.1 = 4 ∧ 4 ≤ n + 1 then -(y ⟨n + 1, by omega⟩)
        else if k.1 = 5 ∧ 4 ≤ n + 2 then -(y ⟨n + 2, by omega⟩)
        else if k.1 = 6 ∧ 4 ≤ n + 3 then -(y ⟨n + 3, by omega⟩)
        else 0
      rcases n with _ | _ | _ | m
      · refine ⟨0, u, fun j ↦ ?_⟩; fin_cases j <;> simp [graphAct10, tri2_1OutSum, u]
      · refine ⟨0, u, fun j ↦ ?_⟩; fin_cases j <;> simp [graphAct10, tri2_1OutSum, u]
      · refine ⟨0, u, fun j ↦ ?_⟩; fin_cases j <;> simp [graphAct10, tri2_1OutSum, u]
      · refine ⟨fun r ↦ -(y ⟨m + 3 - r.1, by omega⟩), u, fun j ↦ ?_⟩
        by_cases hj : j.1 < 4
        · rcases j with ⟨jv, hjv⟩
          interval_cases jv <;> simp [graphAct10, tri2_1OutSum, polyMulY, u, mkLM]
            <;> try omega
        by_cases hjm : j.1 ≤ m + 3
        · simp only [graphAct10, tri2_1OutSum, polyMulY, mkLM, LinearMap.coe_mk, AddHom.coe_mk,
            show 0 < j.1 by omega, show 3 ≤ j.1 - 1 ∧ j.1 - 1 ≤ m + 2 by omega, ↓reduceDIte,
            show j.1 ≠ 0 by omega, show j.1 ≠ 1 by omega, show j.1 ≠ 2 by omega,
            show j.1 ≠ 3 by omega, show j.1 ≠ m + 4 by omega, show j.1 ≠ m + 5 by omega,
            show j.1 ≠ m + 6 by omega, ↓reduceIte, neg_neg, add_zero, zero_add]
          by_cases hje : j.1 = m + 3
          · simp [u, hje]; exact congrArg y (Fin.ext (by dsimp; omega))
          · simp [hje]; exact congrArg y (Fin.ext (by dsimp; omega))
        · have hjv : j.1 = m + 4 ∨ j.1 = m + 5 ∨ j.1 = m + 6 := by omega
          rcases hjv with h | h | h
          · simp [graphAct10, tri2_1OutSum, polyMulY, u, mkLM, h,
              show ¬(3 ≤ m + 3 ∧ m + 3 ≤ m + 2) by omega]
            exact congrArg y (Fin.ext (by dsimp; omega))
          · simp [graphAct10, tri2_1OutSum, polyMulY, u, mkLM, h,
              show ¬(3 ≤ m + 4 ∧ m + 4 ≤ m + 2) by omega,
              show m + 5 ≠ m + 4 by omega, show m + 5 ≠ m + 6 by omega]
            exact congrArg y (Fin.ext (by dsimp; omega))
          · simp [graphAct10, tri2_1OutSum, polyMulY, u, mkLM, h,
              show ¬(3 ≤ m + 5 ∧ m + 5 ≤ m + 2) by omega,
              show m + 6 ≠ m + 4 by omega, show m + 6 ≠ m + 5 by omega]
            exact congrArg y (Fin.ext (by dsimp; omega))
    obtain ⟨w2, u, hu⟩ := hsol
    let w : Fin 17 → D.Carrier := fun a ↦
      if a.1 = 2 then putV D 3 0 w2
      else if 3 ≤ a.1 ∧ a.1 ≤ 15 then putV D 4 (fun _ ↦ u a) 0
      else 0
    refine ⟨w, fun a ↦ ?_, fun b ↦ ?_⟩
    · by_cases ha2 : a.1 = 2
      · simp only [ha2, ↓reduceIte, w]; exact ⟨putV_mem_degSub_one D 3 w2, projV_putV D 3 0 w2⟩
      by_cases ham : 3 ≤ a.1 ∧ a.1 ≤ 15
      · simp only [ha2, ham, and_self, ↓reduceIte, w,
          show a.1 ≠ 0 by omega, show a.1 ≠ 1 by omega, show a.1 ≠ 16 by omega, or_self]
        exact ⟨putV_mem_degSub_zero D 4 _, projV_putV D 4 _ 0⟩
      · simp only [ha2, ham, ↓reduceIte, w]; exact ⟨zero_mem _, map_zero _⟩
    · by_cases hb0 : b.1 = 0
      · have : b = 0 := Fin.ext hb0; subst this; exact (hstep0 w).trans (hz_lo 0 (by decide)).symm
      by_cases hb1 : b.1 = 1
      · have : b = 1 := Fin.ext hb1; subst this; rw [hstep1 w, hz_lo 1 (by decide)]; simp [w, actV]
      by_cases hb2 : b.1 = 2
      · have : b = 2 := Fin.ext hb2; subst this; rw [hstep2 w, hz_lo 2 (by decide)]; simp [w, actV]
      by_cases hb16 : b.1 = 16
      · have : b = 16 := Fin.ext hb16; subst this
        refine carrier_eq_of_projV (v := 7) (hproj16 w) (by have h := (hz 16).2; simp at h; exact h) ?_
        refine Prod.ext ?_ (funext fun i ↦ (Nat.not_lt_zero i.1 i.2).elim)
        rw [heval16 w]; funext j
        have hw1' : (w 1 3).2 = 0 := by simp [w]
        have hw2' : (w 2 3).2 = w2 := by simp [w, putV_self]
        have hw3 : (w 3 4).1 0 = u 3 := by simp [w, putV_self]
        have hw4 : (w 4 4).1 0 = u 4 := by simp [w, putV_self]
        have hw5 : (w 5 4).1 0 = u 5 := by simp [w, putV_self]
        have hw6 : (w 6 4).1 0 = u 6 := by simp [w, putV_self]
        have hw7 : (w 7 4).1 0 = u 7 := by simp [w, putV_self]
        have hw8 : (w 8 4).1 0 = u 8 := by simp [w, putV_self]
        have hw9 : (w 9 4).1 0 = u 9 := by simp [w, putV_self]
        have hw10 : (w 10 4).1 0 = u 10 := by simp [w, putV_self]
        dsimp only [tri2_1OutSum]
        rw [hw1', hw2', hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, map_zero, map_zero,
          Pi.zero_apply, neg_zero, zero_sub]
        exact hu j
      · have hbm : 3 ≤ b.1 ∧ b.1 ≤ 15 := by omega
        rw [hstep_mid w b hbm, hz_lo b hb16]
        dsimp only [w]; simp only [Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte,
          Nat.reduceEqDiff, Nat.reduceLeDiff, false_and]
        simp only [actV, map_zero, zero_add]
        have hm := D.action_maps_deg withPin 1 0 (putV D 3 0 w2) (tri2_1In2 R b.1)
          (putV_mem_degSub_one D 3 w2) (c0_tri2_1In2 R b.1).spec.deg
        rw [show (1 : ℤ) + 0 = 1 from rfl] at hm
        exact graphRaw_deg0_eq_zero 4 rfl one_ne_zero hm
          (actV_projV_of_hasSpec D (c0_tri2_1In2 R b.1).spec _)
  · have hz_all : ∀ a : Fin 17, z a = 0 := fun a ↦ by
      by_cases ha0 : a.1 = 0
      · exact eq_zero_of_mem_degSub_of_ne (hz a).1 (by simp [ha0]; omega) (by simp [ha0]; omega)
      by_cases ha12 : a.1 = 1 ∨ a.1 = 2
      · exact eq_zero_of_mem_degSub_of_ne (hz a).1 (by simp [ha0, ha12]; omega) (by simp [ha0, ha12]; omega)
      by_cases ha16 : a.1 = 16
      · exact graphRaw_deg0_eq_zero 7 rfl (by simp [ha0, ha12, ha16]; omega) (hz a).1
          (by have h := (hz a).2; simp [ha0, ha12, ha16] at h; exact h)
      · exact graphRaw_deg0_eq_zero 4 rfl (by simp [ha0, ha12, ha16]; omega) (hz a).1
          (by have h := (hz a).2; simp [ha0, ha12, ha16] at h; exact h)
    refine ⟨0, fun _ ↦ ⟨zero_mem _, map_zero _⟩, fun b ↦ ?_⟩
    rw [hz_all b]; exact Finset.sum_eq_zero fun c _ ↦ map_zero _

end TriangleTests

/-! ## Section 2: Combined locality for `𝒰`, `𝒱` and derived restriction lifting -/

section CombinedLocality

variable (R : Type) [CommRing R] (withPin : Bool)

/-- `L_n` has acyclic `twistHomCx` against all 10 tests of `p1TestsU R withPin`. -/
theorem graphRaw_testsU_acyclic (k : Fin 10) (n : ℕ) :
    letI : Quiver.{0} (Fin 8) := p1DiagQuiver withPin
    (twistHomCx ((graphRaw R n).toDGMod withPin (graphRaw_closed R withPin n))
      (p1TestsU R withPin k)).Acyclic := by
  fin_cases k
  · exact graphRaw_tInv_acyclic R withPin n
  · exact graphRaw_p0Zero_acyclic R withPin n
  · exact graphRaw_p1Inf_acyclic R withPin n
  · exact graphRaw_q1Zero_acyclic R withPin n
  · exact graphRaw_q0Inf_acyclic R withPin n
  · exact graphRaw_tri1_0_acyclic R withPin n
  · exact graphRaw_tri1_1_acyclic R withPin n
  · exact graphRaw_tri2_0_acyclic R withPin n
  · exact graphRaw_tri2_1_acyclic R withPin n
  · exact graphRaw_uInf_acyclic R withPin n

/-- `L_{n+1}` has acyclic `twistHomCx` against all 12 tests of `p1TestsV R withPin`. -/
theorem graphRaw_testsV_succ_acyclic (k : Fin 10 ⊕ Fin 2) (n : ℕ) :
    letI : Quiver.{0} (Fin 8) := p1DiagQuiver withPin
    (twistHomCx ((graphRaw R (n + 1)).toDGMod withPin (graphRaw_closed R withPin (n + 1)))
      (p1TestsV R withPin k)).Acyclic := by
  rcases k with k | k
  · exact graphRaw_testsU_acyclic R withPin k (n + 1)
  · fin_cases k
    · exact graphRaw_vInf_succ_acyclic R withPin n
    · exact graphRaw_vZero_succ_acyclic R withPin n

private lemma exists_drin_restrict_iso_of_twistHomCx_acyclic {ι : Type}
    (T : ι → P1Test R withPin)
    (Y : DifferentialGradedModule.{0, 0, 0} (p1Alg R withPin))
    (hY : letI : Quiver.{0} (Fin 8) := p1DiagQuiver withPin
      ∀ k, (twistHomCx Y (T k)).Acyclic) :
    ∃ Z, Nonempty ((derivedRestriction
        (@drinHom R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) ι T)).obj Z ≅
      (toDerivedCategory' (p1Alg R withPin)).obj Y) := by
  let : Quiver.{0} (Fin 8) := p1DiagQuiver withPin
  have : ∀ i j : Fin 8, Finite (i ⟶ j) :=
    fun i j ↦ inferInstanceAs (Finite (P1DiagHom withPin i j))
  let D := p1Data R withPin
  have hcell : ∀ k, D.finiteDirectedDGA.HasFiniteVertexCell (TwistCol.module (T k).toTwistCol) :=
    fun k ↦ drinTestMod_hasFiniteVertexCell D (T k)
  obtain ⟨P, f, hf, hP⟩ := exists_quasiIso_leftOrthogonal_acyclic D.toQuiverDGData.algebra Y
  have : IsIso ((toDerivedCategory' D.toQuiverDGData.algebra).map f) :=
    (isIso_q_map_toHomotopyCategory_map_iff _ f).mpr hf
  let eP := asIso ((toDerivedCategory' D.toQuiverDGData.algebra).map f)
  have hYl : ∀ k, ShiftOrthogonal
      ((toDerivedCategory' D.toQuiverDGData.algebra).obj (TwistCol.module (T k).toTwistCol))
      ((toDerivedCategory' D.toQuiverDGData.algebra).obj Y) :=
    fun k m g ↦ local_of_toHomotopyCategory_map_eq_zero (hcell k).leftOrthogonal_acyclic
      (toHomotopyCategory_eq_zero_of_twistHomCx_acyclic Y (T k) (hY k)) m g
  have hPl : ∀ k, ShiftOrthogonal
      ((toDerivedCategory' D.toQuiverDGData.algebra).obj (TwistCol.module (T k).toTwistCol))
      ((toDerivedCategory' D.toQuiverDGData.algebra).obj P) :=
    fun k ↦ (hYl k).iso (Iso.refl _) eP.symm
  obtain ⟨top, htop⟩ := exists_pathWt_le D
  obtain ⟨Z, ⟨g⟩⟩ := exists_restrict_drin_iso T P
    (vertexProjective_of_bound P hP fun _ ↦ ⟨top, fun x _ ↦ htop x⟩)
    fun k ↦ twistHomCx_acyclic_of_local P (T k) fun m F ↦
      toHomotopyCategory_map_eq_zero_of_local (hcell k).leftOrthogonal_acyclic (hPl k) m F
  exact ⟨(toDerivedCategory' _).obj Z,
    ⟨derivedRestrictionObjIso _ Z ≪≫ (toDerivedCategory' _).mapIso g ≪≫ eP⟩⟩

/-- For every `n : ℕ`, `L_n` lies in the essential image of derived restriction along
`p1LocUHom R withPin`. -/
theorem exists_graphRaw_locU_iso (n : ℕ) :
    ∃ Z, Nonempty ((derivedRestriction (p1LocUHom R withPin)).obj Z ≅
      (toDerivedCategory' (p1Alg R withPin)).obj
        ((graphRaw R n).toDGMod withPin (graphRaw_closed R withPin n))) :=
  exists_drin_restrict_iso_of_twistHomCx_acyclic R withPin (p1TestsU R withPin) _
    (fun k ↦ graphRaw_testsU_acyclic R withPin k n)

/-- For every `n : ℕ`, `L_{n+1}` lies in the essential image of derived restriction along
`p1LocVHom R withPin`. -/
theorem exists_graphRaw_succ_locV_iso (n : ℕ) :
    ∃ Z, Nonempty ((derivedRestriction (p1LocVHom R withPin)).obj Z ≅
      (toDerivedCategory' (p1Alg R withPin)).obj
        ((graphRaw R (n + 1)).toDGMod withPin (graphRaw_closed R withPin (n + 1)))) :=
  exists_drin_restrict_iso_of_twistHomCx_acyclic R withPin (p1TestsV R withPin) _
    (fun k ↦ graphRaw_testsV_succ_acyclic R withPin k n)

end CombinedLocality

end IntegralARC.ProjectiveLine
